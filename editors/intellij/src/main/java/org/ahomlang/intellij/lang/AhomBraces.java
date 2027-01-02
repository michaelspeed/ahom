package org.ahomlang.intellij.lang;

import com.intellij.codeInsight.highlighting.BraceMatcher;
import com.intellij.openapi.editor.highlighter.HighlighterIterator;
import com.intellij.openapi.fileTypes.FileType;
import com.intellij.psi.PsiFile;
import com.intellij.psi.tree.IElementType;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;
import org.jetbrains.plugins.textmate.language.syntax.lexer.TextMateElementType;
import org.jetbrains.plugins.textmate.language.syntax.lexer.TextMateScope;

/**
 * Knows which brackets belong together, by the scopes of the grammar, such as
 * {@code punctuation.brackets.round.begin.ahom}. The matcher of the TextMate plugin is only for its own files.
 */
public final class AhomBraces implements BraceMatcher {
    private static final String BEGIN = ".begin.";
    private static final String END = ".end.";

    private static @Nullable String bracket(@Nullable IElementType type) {
        if (!(type instanceof TextMateElementType t) || t.getScope().getScopeName() == null) return null;
        String name = t.getScope().getScopeName().toString();
        boolean is = name.startsWith("punctuation.brackets.") || name.startsWith("punctuation.section.interpolation.");
        return is ? name : null;
    }

    private static boolean is(@Nullable IElementType type, String side) {
        String name = bracket(type);
        return name != null && name.contains(side);
    }

    @Override
    public int getBraceTokenGroupId(@NotNull IElementType type) {
        return AhomLanguage.INSTANCE.hashCode();
    }

    @Override
    public boolean isLBraceToken(@NotNull HighlighterIterator at, @NotNull CharSequence text, @NotNull FileType file) {
        return !at.atEnd() && is(at.getTokenType(), BEGIN);
    }

    @Override
    public boolean isRBraceToken(@NotNull HighlighterIterator at, @NotNull CharSequence text, @NotNull FileType file) {
        return !at.atEnd() && is(at.getTokenType(), END);
    }

    /** What is around two brackets can differ, as with those of an insertion. */
    @Override
    public boolean isPairBraces(@NotNull IElementType a, @NotNull IElementType b) {
        String left = bracket(a);
        String right = bracket(b);
        if (left == null || right == null) return false;
        return left.contains(BEGIN) ? left.replace(BEGIN, END).equals(right) : left.replace(END, BEGIN).equals(right);
    }

    @Override
    public boolean isStructuralBrace(@NotNull HighlighterIterator at, @NotNull CharSequence text, @NotNull FileType file) {
        String name = at.atEnd() ? null : bracket(at.getTokenType());
        return name != null && name.startsWith("punctuation.brackets.curly.");
    }

    @Override
    public @Nullable IElementType getOppositeBraceTokenType(@NotNull IElementType type) {
        String name = bracket(type);
        if (name == null) return null;
        String other = name.contains(BEGIN) ? name.replace(BEGIN, END) : name.replace(END, BEGIN);
        return new TextMateElementType(new TextMateScope(other, ((TextMateElementType) type).getScope().getParent()));
    }

    /** Not in front of a name, a number or a string: there, people put brackets around what is there. */
    @Override
    public boolean isPairedBracesAllowedBeforeType(@NotNull IElementType type, @Nullable IElementType next) {
        if (!(next instanceof TextMateElementType t) || t.getScope().getScopeName() == null) return true;
        String name = t.getScope().getScopeName().toString();
        return !is(next, BEGIN)
                && (name.startsWith("source.") || name.startsWith("punctuation.") || name.startsWith("comment.")
                        || name.startsWith("meta."));
    }

    @Override
    public int getCodeConstructStart(@NotNull PsiFile file, int offset) {
        return offset;
    }
}
