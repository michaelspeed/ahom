package org.ahomlang.intellij.lang;

import com.intellij.codeInsight.editorActions.QuoteHandler;
import com.intellij.openapi.editor.Document;
import com.intellij.openapi.editor.Editor;
import com.intellij.openapi.editor.highlighter.HighlighterIterator;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.plugins.textmate.language.syntax.lexer.TextMateElementType;
import org.jetbrains.plugins.textmate.language.syntax.lexer.TextMateScope;

/** Writes the second quote of a string, and steps over it. Reads the scopes of the grammar. */
public final class AhomQuotes implements QuoteHandler {
    private static boolean has(HighlighterIterator at, String name) {
        if (at.atEnd() || !(at.getTokenType() instanceof TextMateElementType type)) return false;
        for (TextMateScope s = type.getScope(); s != null; s = s.getParent()) {
            CharSequence scope = s.getScopeName();
            if (scope != null && scope.toString().startsWith(name)) return true;
        }
        return false;
    }

    private static boolean isQuote(HighlighterIterator at, int offset) {
        return at.getDocument() != null && at.getDocument().getCharsSequence().charAt(offset) == '"';
    }

    @Override
    public boolean isClosingQuote(@NotNull HighlighterIterator at, int offset) {
        return has(at, "punctuation.definition.string.end") && isQuote(at, offset);
    }

    @Override
    public boolean isOpeningQuote(@NotNull HighlighterIterator at, int offset) {
        return has(at, "punctuation.definition.string.begin") && isQuote(at, offset);
    }

    /** A new quote turns all that follows around, so this only looks at the line. */
    @Override
    public boolean hasNonClosedLiteral(@NotNull Editor editor, @NotNull HighlighterIterator at, int offset) {
        Document document = editor.getDocument();
        int line = document.getLineNumber(offset);
        CharSequence text = document.getCharsSequence();
        int quotes = 0;
        for (int i = document.getLineStartOffset(line); i < document.getLineEndOffset(line); i++) {
            if (text.charAt(i) == '\\') i++;
            else if (text.charAt(i) == '"') quotes++;
        }
        return quotes % 2 == 1;
    }

    @Override
    public boolean isInsideLiteral(@NotNull HighlighterIterator at) {
        return has(at, "string.quoted");
    }
}
