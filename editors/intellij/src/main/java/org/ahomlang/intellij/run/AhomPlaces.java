package org.ahomlang.intellij.run;

import com.intellij.psi.PsiElement;
import com.intellij.psi.PsiFile;
import com.intellij.psi.PsiWhiteSpace;
import com.intellij.psi.tree.IElementType;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.ahomlang.intellij.lang.AhomTokens;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Finds what can be run in a file, and the package that it belongs to. */
public final class AhomPlaces {
    /** The first file of a package, in the order in which {@code ahom} looks for it. */
    private static final List<String> FIRST = List.of("src/main.ah", "main.ah", "src/lib.ah");

    private static final Pattern ESCAPE =
            Pattern.compile("\\\\(?:u\\{([0-9a-fA-F]{1,6})\\}|x([0-9a-fA-F]{2})|\\n\\s*|(.))|\\{\\{|\\}\\}");

    private AhomPlaces() {}

    private static IElementType type(@Nullable PsiElement e) {
        return e == null ? null : e.getNode().getElementType();
    }

    private static @Nullable PsiElement beside(PsiElement e, boolean forward) {
        do {
            e = forward ? e.getNextSibling() : e.getPrevSibling();
        } while (e instanceof PsiWhiteSpace || AhomTokens.COMMENTS.contains(type(e)));
        return e;
    }

    private static boolean isWord(@Nullable PsiElement e, String word) {
        return type(e) == AhomTokens.WORD && e.textMatches(word);
    }

    /** Whether only spaces stand before something on its line, at most {@code most} of them. */
    private static boolean startsLine(PsiElement e, int most) {
        PsiElement before = e.getPrevSibling();
        if (before == null) return true;
        String space = before instanceof PsiWhiteSpace ? before.getText() : "";
        int line = space.lastIndexOf('\n');
        if (line < 0 && before.getPrevSibling() != null) return false;
        return space.length() - line - 1 <= most && !space.isEmpty();
    }

    /** Whether this is the word `main` of the function where a program starts. */
    public static boolean isMain(@NotNull PsiElement e) {
        if (!isWord(e, "main")) return false;
        PsiElement fn = beside(e, false);
        PsiElement next = beside(e, true);
        if (!isWord(fn, "fn") || type(next) != AhomTokens.OPEN || !next.textMatches("(")) return false;
        PsiElement before = beside(fn, false);
        return startsLine(fn, 0) || isWord(before, "pub") && startsLine(before, 0);
    }

    /** The name of the test whose word `test` this is. */
    public static @Nullable String testName(@NotNull PsiElement e) {
        if (!isWord(e, "test") || !startsLine(e, Integer.MAX_VALUE)) return null;
        PsiElement name = beside(e, true);
        return type(name) == AhomTokens.STRING ? value(name.getText()) : null;
    }

    /** What a string means. */
    static @Nullable String value(String written) {
        int from = written.indexOf('"') + 1;
        if (written.startsWith("r")) {
            int to = written.length() - from + 1;
            return to <= from ? null : written.substring(from, written.length() - from + 1);
        }
        if (!written.startsWith("\"") || written.length() < 2) return null;
        Matcher m = ESCAPE.matcher(written.substring(1, written.length() - 1));
        return m.replaceAll(r -> {
            String digits = r.group(1) != null ? r.group(1) : r.group(2);
            String all = r.group();
            String plain;
            if (digits != null) {
                int c = Integer.parseInt(digits, 16);
                plain = Character.isValidCodePoint(c) ? Character.toString(c) : "";
            } else if (r.group(3) != null) {
                plain = switch (r.group(3)) {
                    case "n" -> "\n";
                    case "r" -> "\r";
                    case "t" -> "\t";
                    case "0" -> "\0";
                    default -> r.group(3);
                };
            } else {
                plain = all.startsWith("\\") ? "" : all.substring(1);
            }
            return Matcher.quoteReplacement(plain);
        });
    }

    private static @Nullable Path first(@Nullable Path folder) {
        if (folder == null) return null;
        return FIRST.stream().map(folder::resolve).filter(Files::isRegularFile).findFirst().orElse(null);
    }

    /** The nearest folder around a file that {@code ahom} accepts as a package. */
    static @Nullable Path packageOf(Path file) {
        for (Path at = file.getParent(); at != null; at = at.getParent()) {
            Path found = first(at);
            // `src/main.ah` belongs to the folder around `src`.
            if (found != null) return found.equals(first(at.getParent())) ? at.getParent() : at;
        }
        return null;
    }

    /** A file with a `main` of its own is a program, even inside of a package, such as an example. */
    public static @NotNull Path targetOf(@NotNull PsiFile file, @NotNull Path path) {
        Path folder = packageOf(path);
        if (folder == null) return path;
        if (path.equals(first(folder))) return folder;
        for (PsiElement e = file.getFirstChild(); e != null; e = e.getNextSibling()) {
            if (isMain(e)) return path;
        }
        return folder;
    }
}
