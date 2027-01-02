package org.ahomlang.intellij.lang;

import com.intellij.codeInsight.editorActions.enter.EnterHandlerDelegate;
import com.intellij.openapi.actionSystem.DataContext;
import com.intellij.openapi.editor.Document;
import com.intellij.openapi.editor.Editor;
import com.intellij.psi.PsiFile;
import org.jetbrains.annotations.NotNull;

/** A comment for a declaration goes on after a new line. */
public final class AhomEnter implements EnterHandlerDelegate {
    @Override
    public Result postProcessEnter(@NotNull PsiFile file, @NotNull Editor editor, @NotNull DataContext context) {
        if (!(file.getLanguage() instanceof AhomLanguage)) return Result.Continue;
        Document document = editor.getDocument();
        int caret = editor.getCaretModel().getOffset();
        int line = document.getLineNumber(caret);
        if (line == 0) return Result.Continue;
        String above = text(document, line - 1);
        String mark = above.startsWith("///") ? "///" : above.startsWith("//!") ? "//!" : null;
        if (mark == null || text(document, line).startsWith("//")) return Result.Continue;
        document.insertString(caret, mark + " ");
        editor.getCaretModel().moveToOffset(caret + mark.length() + 1);
        return Result.Continue;
    }

    private static String text(Document document, int line) {
        return document.getCharsSequence()
                .subSequence(document.getLineStartOffset(line), document.getLineEndOffset(line))
                .toString()
                .strip();
    }
}
