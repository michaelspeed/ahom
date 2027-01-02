package org.ahomlang.intellij.lang;

import com.intellij.codeInsight.template.TemplateActionContext;
import com.intellij.codeInsight.template.TemplateContextType;
import com.intellij.psi.PsiElement;
import org.jetbrains.annotations.NotNull;

/** Live templates work in code, but not in comments and strings. */
public final class AhomTemplates extends TemplateContextType {
    public AhomTemplates() {
        super("Ahom");
    }

    @Override
    public boolean isInContext(@NotNull TemplateActionContext context) {
        if (!(context.getFile().getLanguage() instanceof AhomLanguage)) return false;
        PsiElement at = context.getFile().findElementAt(Math.max(0, context.getStartOffset() - 1));
        if (at == null) return true;
        var type = at.getNode().getElementType();
        return !AhomTokens.COMMENTS.contains(type) && !AhomTokens.STRINGS.contains(type);
    }
}
