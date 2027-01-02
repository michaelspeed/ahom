package org.ahomlang.intellij.lang;

import com.intellij.codeInsight.CodeInsightSettings;
import com.intellij.codeInsight.editorActions.TypedHandlerDelegate;
import com.intellij.openapi.editor.Document;
import com.intellij.openapi.editor.Editor;
import com.intellij.openapi.fileTypes.FileType;
import com.intellij.openapi.project.Project;
import com.intellij.psi.PsiFile;
import java.util.ArrayDeque;
import java.util.Deque;
import org.jetbrains.annotations.NotNull;

/**
 * Steps over a closing bracket that is there already, and moves one that begins a line below the line where its
 * pair opens.
 */
public final class AhomClosing extends TypedHandlerDelegate {
    private static final String OPEN = "([{";
    private static final String CLOSE = ")]}";

    @Override
    public @NotNull Result beforeCharTyped(
            char c, @NotNull Project project, @NotNull Editor editor, @NotNull PsiFile file, @NotNull FileType type) {
        int kind = CLOSE.indexOf(c);
        if (kind < 0
                || !(file.getLanguage() instanceof AhomLanguage)
                || !CodeInsightSettings.getInstance().AUTOINSERT_PAIR_BRACKET) return Result.CONTINUE;
        CharSequence text = editor.getDocument().getCharsSequence();
        int caret = editor.getCaretModel().getOffset();
        if (caret >= text.length() || text.charAt(caret) != c || isMissing(text, kind, caret)) return Result.CONTINUE;
        editor.getCaretModel().moveToOffset(caret + 1);
        return Result.STOP;
    }

    /** Whether one more closing bracket is needed, or the one at a place is not code. */
    private static boolean isMissing(CharSequence text, int kind, int at) {
        int open = 0;
        boolean isCode = false;
        AhomLexer lexer = new AhomLexer();
        for (lexer.start(text); lexer.getTokenType() != null; lexer.advance()) {
            if (lexer.getTokenType() != AhomTokens.OPEN && lexer.getTokenType() != AhomTokens.CLOSE) continue;
            char c = text.charAt(lexer.getTokenStart());
            if (c == OPEN.charAt(kind)) open++;
            if (c == CLOSE.charAt(kind)) open--;
            isCode |= lexer.getTokenStart() == at;
        }
        return open > 0 || !isCode;
    }

    @Override
    public @NotNull Result charTyped(char c, @NotNull Project project, @NotNull Editor editor, @NotNull PsiFile file) {
        if (CLOSE.indexOf(c) < 0 || !(file.getLanguage() instanceof AhomLanguage)) return Result.CONTINUE;
        Document document = editor.getDocument();
        CharSequence text = document.getCharsSequence();
        int at = editor.getCaretModel().getOffset() - 1;
        if (at < 0 || text.charAt(at) != c) return Result.CONTINUE;
        int start = document.getLineStartOffset(document.getLineNumber(at));
        if (!text.subSequence(start, at).toString().isBlank()) return Result.CONTINUE;
        int opening = opening(text, at);
        if (opening < 0) return Result.CONTINUE;
        int line = document.getLineStartOffset(document.getLineNumber(opening));
        int end = line;
        while (Character.isWhitespace(text.charAt(end))) end++;
        document.replaceString(start, at, text.subSequence(line, end).toString());
        return Result.CONTINUE;
    }

    /** Where the bracket opens that the one at a place closes, or -1. */
    private static int opening(CharSequence text, int at) {
        Deque<Integer> open = new ArrayDeque<>();
        AhomLexer lexer = new AhomLexer();
        for (lexer.start(text); lexer.getTokenType() != null; lexer.advance()) {
            if (lexer.getTokenType() == AhomTokens.OPEN) {
                open.push(lexer.getTokenStart());
            } else if (lexer.getTokenType() == AhomTokens.CLOSE) {
                int found = open.isEmpty() ? -1 : open.pop();
                if (lexer.getTokenStart() == at) return found;
            }
            if (lexer.getTokenEnd() > at) return -1;
        }
        return -1;
    }
}
