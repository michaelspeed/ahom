package org.ahomlang.intellij.lang;

import com.intellij.lexer.LexerBase;
import com.intellij.psi.TokenType;
import com.intellij.psi.tree.IElementType;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Splits a text into the parts of {@link AhomTokens}. A string is one part, with its insertions. */
public final class AhomLexer extends LexerBase {
    private CharSequence text = "";
    private int start;
    private int end;
    private int limit;
    private IElementType type;

    @Override
    public void start(@NotNull CharSequence buffer, int startOffset, int endOffset, int initialState) {
        text = buffer;
        limit = endOffset;
        end = startOffset;
        advance();
    }

    @Override
    public int getState() {
        return 0;
    }

    @Override
    public @Nullable IElementType getTokenType() {
        return type;
    }

    @Override
    public int getTokenStart() {
        return start;
    }

    @Override
    public int getTokenEnd() {
        return end;
    }

    @Override
    public @NotNull CharSequence getBufferSequence() {
        return text;
    }

    @Override
    public int getBufferEnd() {
        return limit;
    }

    @Override
    public void advance() {
        start = end;
        type = start >= limit ? null : next();
        end = Math.min(end, limit);
    }

    /** The character at a place, or 0 behind the end. */
    private char at(int i) {
        return i < limit ? text.charAt(i) : 0;
    }

    private static boolean inWord(char c) {
        return c == '_' || Character.isLetterOrDigit(c) || Character.isSurrogate(c);
    }

    /** Sets {@code end} to the end of the part that begins there. */
    private IElementType next() {
        char c = at(end);
        if (Character.isWhitespace(c)) {
            while (end < limit && Character.isWhitespace(at(end))) end++;
            return TokenType.WHITE_SPACE;
        }
        if (c == '/' && at(end + 1) == '/') {
            while (end < limit && at(end) != '\n') end++;
            return AhomTokens.LINE_COMMENT;
        }
        if (c == '/' && at(end + 1) == '*') {
            comment();
            return AhomTokens.BLOCK_COMMENT;
        }
        if (c == '"') {
            string(true);
            return AhomTokens.STRING;
        }
        if (c == 'b' && at(end + 1) == '"') {
            end++;
            string(false);
            return AhomTokens.STRING;
        }
        if (c == 'r' && raw()) return AhomTokens.STRING;
        if (c == '\'' || c == 'b' && at(end + 1) == '\'') {
            int quote = c == 'b' ? end + 1 : end;
            int close = character(quote);
            if (close > 0) {
                end = close;
                return AhomTokens.CHAR;
            }
            if (c == '\'') {
                // A label.
                end++;
                while (inWord(at(end))) end++;
                return AhomTokens.OTHER;
            }
        }
        if (c >= '0' && c <= '9') {
            while (inWord(at(end))) end++;
            return AhomTokens.NUMBER;
        }
        if (inWord(c)) {
            if (c == 'r' && at(end + 1) == '#' && inWord(at(end + 2))) end += 2;
            while (inWord(at(end))) end++;
            return AhomTokens.WORD;
        }
        end++;
        if (c == '{' || c == '(' || c == '[') return AhomTokens.OPEN;
        if (c == '}' || c == ')' || c == ']') return AhomTokens.CLOSE;
        return AhomTokens.OTHER;
    }

    private void comment() {
        int depth = 0;
        do {
            if (at(end) == '/' && at(end + 1) == '*') {
                depth++;
                end += 2;
            } else if (at(end) == '*' && at(end + 1) == '/') {
                depth--;
                end += 2;
            } else {
                end++;
            }
        } while (depth > 0 && end < limit);
    }

    /** Goes behind a string that begins at {@code end}. */
    private void string(boolean insertions) {
        end++;
        while (end < limit) {
            char c = at(end);
            if (c == '"') {
                end++;
                return;
            }
            if (c == '\\') {
                end += 2;
            } else if (insertions && c == '{' && at(end + 1) == '{') {
                end += 2;
            } else if (insertions && c == '{') {
                end++;
                insertion();
            } else {
                end++;
            }
        }
    }

    /** Goes behind the brace that ends an insertion. */
    private void insertion() {
        int depth = 0;
        while (end < limit) {
            char c = at(end);
            if (c == '{') depth++;
            if (c == '}' && depth-- == 0) {
                end++;
                return;
            }
            next();
        }
    }

    private boolean raw() {
        int i = end + 1;
        while (at(i) == '#') i++;
        if (at(i) != '"') return false;
        int hashes = i - end - 1;
        for (i++; i < limit; i++) {
            if (at(i) != '"') continue;
            int n = 0;
            while (n < hashes && at(i + 1 + n) == '#') n++;
            if (n == hashes) {
                end = i + 1 + hashes;
                return true;
            }
        }
        end = limit;
        return true;
    }

    /** The end of a character that begins with the quote at a place, or 0 if it is a label. */
    private int character(int quote) {
        int i = quote + 1;
        if (at(i) == '\\') {
            i += 2;
            while (i < limit && at(i) != '\'' && at(i) != '\n') i++;
        } else if (i < limit && at(i) != '\'' && at(i) != '\n') {
            i += Character.isHighSurrogate(at(i)) ? 2 : 1;
        }
        return at(i) == '\'' && i > quote + 1 ? i + 1 : 0;
    }
}
