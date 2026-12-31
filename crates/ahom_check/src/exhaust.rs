//! Finds values that no pattern covers, after "Warnings for pattern matching" (Maranget, 2007).

use crate::builtins::TRIED;
use crate::tir::{Adt, Lit, Pat, PatKind, Shape};
use crate::ty::Ty;

/// A pattern with only what matters here.
#[derive(Clone, Debug)]
pub enum P {
    Wild,
    Con(Con, Vec<P>),
    Or(Vec<P>),
}

#[derive(Clone, PartialEq, Debug)]
pub enum Con {
    /// Tuples, structs and references.
    Single,
    Variant(usize),
    /// Both ends are included. Values are shifted so that they compare as unsigned.
    Range(u128, u128),
    Str(String),
    /// Floats are never covered by listing them.
    Float(u64),
    /// Exactly this many items.
    Len(usize),
    /// At least this many, seen as this many leading ones.
    AtLeast(usize),
}

const SHIFT: u128 = 1 << 127;

fn order(ty: &Ty, v: i128) -> u128 {
    match ty {
        Ty::Int(t) if t.signed() => (v as u128) ^ SHIFT,
        _ => v as u128,
    }
}

fn lit_value(ty: &Ty, l: &Lit) -> Option<u128> {
    Some(match l {
        Lit::Int(v) => order(ty, *v),
        Lit::Bool(b) => *b as u128,
        Lit::Char(c) => *c as u128,
        _ => return None,
    })
}

pub fn lower(p: &Pat) -> P {
    match &p.kind {
        PatKind::Wild | PatKind::Bind(_, _, None) => P::Wild,
        PatKind::Bind(_, _, Some(p)) => lower(p),
        PatKind::Lit(Lit::Str(s)) => P::Con(Con::Str(s.clone()), vec![]),
        PatKind::Lit(Lit::Float(f)) => P::Con(Con::Float(f.to_bits()), vec![]),
        PatKind::Lit(l) => {
            let v = lit_value(&p.ty, l).unwrap();
            P::Con(Con::Range(v, v), vec![])
        }
        PatKind::Range(a, b, inclusive) => match (lit_value(&p.ty, a), lit_value(&p.ty, b)) {
            (Some(a), Some(b)) => {
                let b = if *inclusive { b } else { b.saturating_sub(1) };
                P::Con(Con::Range(a, b), vec![])
            }
            _ => P::Con(Con::Float(u64::MAX), vec![]),
        },
        PatKind::Deref(p) => P::Con(Con::Single, vec![lower(p)]),
        PatKind::Tuple(ps) => P::Con(Con::Single, ps.iter().map(lower).collect()),
        PatKind::Variant(_, v, ps) => P::Con(Con::Variant(*v), ps.iter().map(lower).collect()),
        PatKind::Slice(ps, None) => P::Con(Con::Len(ps.len()), ps.iter().map(lower).collect()),
        PatKind::Slice(ps, Some((_, back))) => {
            let all: Vec<P> = ps.iter().chain(back).map(lower).collect();
            // `front` leading and the rest trailing.
            P::Con(Con::AtLeast(ps.len()), all)
        }
        PatKind::Or(ps) => P::Or(ps.iter().map(lower).collect()),
    }
}

pub struct Cx<'a> {
    pub adts: &'a [Adt],
}

impl Cx<'_> {
    /// Text for a value of `tys` that the rows miss, if `v` matches one.
    pub fn useful(&self, rows: &[Vec<P>], v: &[P], tys: &[Ty]) -> Option<Vec<String>> {
        let Some((head, rest)) = v.split_first() else {
            return if rows.is_empty() { Some(Vec::new()) } else { None };
        };
        if let P::Or(ps) = head {
            for p in ps {
                let mut v = vec![p.clone()];
                v.extend_from_slice(rest);
                if let Some(w) = self.useful(rows, &v, tys) {
                    return Some(w);
                }
            }
            return None;
        }
        let rows: Vec<Vec<P>> = rows.iter().flat_map(|r| expand(r)).collect();
        let cons = self.split(&rows, head, &tys[0]);
        let wild = |p: &P| matches!(p, P::Wild);
        if wild(head) && rows.iter().all(|r| wild(&r[0])) && !cons.is_empty() {
            // Nobody looks at this part, so there is no need to tell its values apart.
            let rows: Vec<Vec<P>> = rows.iter().map(|r| r[1..].to_vec()).collect();
            let mut out = self.useful(&rows, rest, &tys[1..])?;
            out.insert(0, "_".into());
            return Some(out);
        }
        let named = |c: &Con| {
            let mut all = rows.iter().map(|r| &r[0]).chain([head]);
            all.any(|p| matches!(p, P::Con(d, _) if d == c))
        };
        let mut tried = false;
        for con in cons {
            // All variants that nobody names are alike.
            if matches!(con, Con::Variant(_)) && !named(&con) {
                if tried {
                    continue;
                }
                tried = true;
            }
            let fields = self.fields(&con, &tys[0]);
            let special: Vec<Vec<P>> =
                rows.iter().filter_map(|r| specialize(r, &con, fields.len())).collect();
            let Some(v) = specialize(v, &con, fields.len()) else { continue };
            let mut inner = fields.clone();
            inner.extend_from_slice(&tys[1..]);
            if let Some(mut w) = self.useful(&special, &v, &inner) {
                let tail = w.split_off(fields.len());
                let mut out = vec![self.show(&con, &w, &tys[0])];
                out.extend(tail);
                return Some(out);
            }
        }
        None
    }

    /// Constructors that together cover the type, fine enough that each row treats all the values
    /// of one constructor alike.
    fn split(&self, rows: &[Vec<P>], head: &P, ty: &Ty) -> Vec<Con> {
        let used: Vec<&Con> = rows
            .iter()
            .map(|r| &r[0])
            .chain([head])
            .filter_map(|p| if let P::Con(c, _) = p { Some(c) } else { None })
            .collect();
        match ty {
            Ty::Adt(id, _) => {
                let all = (0..self.adts[*id].variants.len()).map(Con::Variant);
                // There is no value of type `!`, and so none of a variant that holds one.
                let real = |c: &Con| used.contains(&c) || !self.fields(c, ty).contains(&Ty::Never);
                all.filter(real).collect()
            }
            Ty::Tuple(_) => vec![Con::Single],
            Ty::Ref(_, t) if **t != Ty::Str => vec![Con::Single],
            Ty::Bool => ranges(&used, &[(0, 1)]),
            Ty::Char => ranges(&used, &[(0, 0xD7FF), (0xE000, 0x10FFFF)]),
            Ty::Int(t) => ranges(&used, &[(order(ty, t.min()), order(ty, t.max() as i128))]),
            Ty::Array(_, n) if n.len().is_some() => vec![Con::Len(n.len().unwrap() as usize)],
            Ty::Array(..) | Ty::Slice(_) => {
                let max = rows
                    .iter()
                    .map(|r| &r[0])
                    .chain([head])
                    .map(|p| match p {
                        P::Con(Con::Len(n), _) => n + 1,
                        P::Con(Con::AtLeast(_), ps) => ps.len(),
                        _ => 0,
                    })
                    .max()
                    .unwrap_or(0);
                (0..max).map(Con::Len).chain([Con::AtLeast(max)]).collect()
            }
            // Strings and floats: each one listed, and one that stands for all the others.
            _ => {
                let mut out: Vec<Con> = Vec::new();
                for c in used {
                    if !out.contains(c) {
                        out.push(c.clone());
                    }
                }
                out.push(Con::Single);
                out
            }
        }
    }

    fn fields(&self, con: &Con, ty: &Ty) -> Vec<Ty> {
        match (con, ty) {
            (Con::Variant(v), Ty::Adt(id, args)) => {
                self.adts[*id].variants[*v].fields.iter().map(|(_, t)| t.subst(args)).collect()
            }
            (Con::Single, Ty::Tuple(ts)) => ts.clone(),
            (Con::Single, Ty::Ref(_, t)) if **t != Ty::Str => vec![(**t).clone()],
            (Con::Len(n) | Con::AtLeast(n), Ty::Array(t, _) | Ty::Slice(t)) => {
                vec![(**t).clone(); *n]
            }
            _ => Vec::new(),
        }
    }

    fn show(&self, con: &Con, fields: &[String], ty: &Ty) -> String {
        match (con, ty) {
            (Con::Variant(_), Ty::Adt(TRIED, _)) if fields[0] != "_" => fields[0].clone(),
            // The kind of failure says enough.
            (Con::Variant(_), Ty::Adt(TRIED, _)) => match &self.fields(con, ty)[..] {
                [Ty::Adt(id, _)] => self.adts[*id].name.clone(),
                _ => "_".into(),
            },
            (Con::Variant(v), Ty::Adt(id, _)) => {
                let adt = &self.adts[*id];
                let v = &adt.variants[*v];
                let known = ["Option", "Result"].contains(&adt.name.as_str());
                let name = if !adt.is_enum || known {
                    v.name.clone()
                } else {
                    format!("{}::{}", adt.name, v.name)
                };
                match v.shape {
                    Shape::Unit => name,
                    Shape::Tuple => format!("{name}({})", fields.join(", ")),
                    Shape::Named if fields.iter().all(|f| f == "_") => format!("{name} {{ .. }}"),
                    Shape::Named => {
                        let fs: Vec<String> = v
                            .fields
                            .iter()
                            .zip(fields)
                            .map(|((n, _), p)| format!("{n}: {p}"))
                            .collect();
                        format!("{name} {{ {} }}", fs.join(", "))
                    }
                }
            }
            (Con::Single, Ty::Tuple(ts)) if ts.len() == 1 => format!("({},)", fields[0]),
            (Con::Single, Ty::Tuple(_)) => format!("({})", fields.join(", ")),
            (Con::Single, Ty::Ref(_, t)) if **t != Ty::Str => fields[0].clone(),
            (Con::Range(a, b), _) => {
                let (lo, hi) = (scalar(ty, *a), scalar(ty, *b));
                let whole = match ty {
                    Ty::Int(t) => *a == order(ty, t.min()) && *b == order(ty, t.max() as i128),
                    Ty::Bool => a != b,
                    Ty::Char => *a == 0 && *b >= 0xD7FF,
                    _ => false,
                };
                match (whole, a == b) {
                    (true, _) => "_".into(),
                    (_, true) => lo,
                    _ => format!("{lo}..={hi}"),
                }
            }
            (Con::Len(_), _) => format!("[{}]", fields.join(", ")),
            (Con::AtLeast(0), _) => "_".into(),
            (Con::AtLeast(_), _) => format!("[{}, ..]", fields.join(", ")),
            _ => "_".into(),
        }
    }
}

fn scalar(ty: &Ty, v: u128) -> String {
    match ty {
        Ty::Bool => (v == 1).to_string(),
        Ty::Char => char::from_u32(v as u32).map_or("_".into(), |c| format!("{c:?}")),
        Ty::Int(t) if t.signed() => ((v ^ SHIFT) as i128).to_string(),
        _ => v.to_string(),
    }
}

/// Splits the whole ranges wherever a used range starts or ends.
fn ranges(used: &[&Con], whole: &[(u128, u128)]) -> Vec<Con> {
    let mut out = Vec::new();
    for &(lo, hi) in whole {
        let mut starts = vec![lo];
        for c in used {
            if let Con::Range(a, b) = c {
                if *a > lo && *a <= hi {
                    starts.push(*a);
                }
                if *b >= lo && *b < hi {
                    starts.push(b + 1);
                }
            }
        }
        starts.sort();
        starts.dedup();
        for (i, &a) in starts.iter().enumerate() {
            let b = starts.get(i + 1).map_or(hi, |n| n - 1);
            out.push(Con::Range(a, b));
        }
    }
    out
}

fn expand(row: &[P]) -> Vec<Vec<P>> {
    let P::Or(ps) = &row[0] else { return vec![row.to_vec()] };
    ps.iter()
        .flat_map(|p| {
            let mut r = vec![p.clone()];
            r.extend_from_slice(&row[1..]);
            expand(&r)
        })
        .collect()
}

/// The row's patterns for the parts of `con`, if its first pattern can match that at all.
fn specialize(row: &[P], con: &Con, arity: usize) -> Option<Vec<P>> {
    let mut out = match &row[0] {
        P::Wild => vec![P::Wild; arity],
        P::Con(c, ps) => match (c, con) {
            (Con::Range(a, b), Con::Range(x, y)) if a <= x && y <= b => Vec::new(),
            (Con::Range(..), _) => return None,
            (Con::AtLeast(front), Con::Len(n) | Con::AtLeast(n)) if ps.len() <= *n => {
                let mut v = ps[..*front].to_vec();
                v.extend(vec![P::Wild; n - ps.len()]);
                v.extend_from_slice(&ps[*front..]);
                v
            }
            (Con::AtLeast(_), _) => return None,
            (a, b) if a == b => ps.clone(),
            _ => return None,
        },
        P::Or(_) => unreachable!("alternatives are expanded first"),
    };
    out.extend_from_slice(&row[1..]);
    Some(out)
}
