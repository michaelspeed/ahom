package org.ahomlang.intellij.lang;

import com.intellij.application.options.CodeStyle;
import com.intellij.lang.Language;
import com.intellij.openapi.editor.Document;
import com.intellij.openapi.editor.Editor;
import com.intellij.openapi.project.Project;
import com.intellij.psi.codeStyle.lineIndent.LineIndentProvider;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Moves a new line in after an open bracket, and a closing one back. The server does the full layout. */
public final class AhomIndent implements LineIndentProvider {
    @Override
    public @Nullable String getLineIndent(
            @NotNull Project project, @NotNull Editor editor, @Nullable Language language, int offset) {
        Document document = editor.getDocument();
        int line = document.getLineNumber(Math.min(offset, document.getTextLength()));
        int above = line - 1;
        while (above >= 0 && text(document, above).isBlank()) above--;
        if (above < 0) return "";
        String before = text(document, above);
        String indent = before.substring(0, before.length() - before.stripLeading().length());
        boolean opens = ends(before, "{([");
        boolean closes = starts(text(document, line), "})]");
        if (opens == closes) return indent;
        int size = CodeStyle.getIndentOptions(project, document).INDENT_SIZE;
        if (opens) return indent + " ".repeat(size);
        return indent.substring(0, Math.max(0, indent.length() - size));
    }

    private static String text(Document document, int line) {
        return document.getCharsSequence()
                .subSequence(document.getLineStartOffset(line), document.getLineEndOffset(line))
                .toString();
    }

    private static boolean ends(String line, String marks) {
        int comment = line.contains("\"") ? -1 : line.indexOf("//");
        String code = (comment < 0 ? line : line.substring(0, comment)).stripTrailing();
        return !code.isEmpty() && marks.indexOf(code.charAt(code.length() - 1)) >= 0;
    }

    private static boolean starts(String line, String marks) {
        String code = line.stripLeading();
        return !code.isEmpty() && marks.indexOf(code.charAt(0)) >= 0;
    }

    @Override
    public boolean isSuitableFor(@Nullable Language language) {
        return language instanceof AhomLanguage;
    }
}
