package org.ahomlang.intellij.lang;

import com.intellij.lang.ASTNode;
import com.intellij.lang.folding.FoldingBuilderEx;
import com.intellij.lang.folding.FoldingDescriptor;
import com.intellij.openapi.editor.Document;
import com.intellij.openapi.project.DumbAware;
import com.intellij.openapi.util.TextRange;
import com.intellij.psi.PsiElement;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import org.jetbrains.annotations.NotNull;

/** Folds what stands between braces on more than one line, and longer comments. */
public final class AhomFolding extends FoldingBuilderEx implements DumbAware {
    @Override
    public FoldingDescriptor @NotNull [] buildFoldRegions(
            @NotNull PsiElement root, @NotNull Document document, boolean quick) {
        List<FoldingDescriptor> out = new ArrayList<>();
        Deque<ASTNode> open = new ArrayDeque<>();
        for (ASTNode n = root.getNode().getFirstChildNode(); n != null; n = n.getTreeNext()) {
            if (n.getElementType() == AhomTokens.OPEN) {
                open.push(n);
            } else if (n.getElementType() == AhomTokens.CLOSE && !open.isEmpty()) {
                ASTNode from = open.pop();
                if (from.getChars().charAt(0) == '{') {
                    add(out, document, from, new TextRange(from.getStartOffset(), n.getStartOffset() + 1));
                }
            } else if (n.getElementType() == AhomTokens.BLOCK_COMMENT) {
                add(out, document, n, n.getTextRange());
            }
        }
        return out.toArray(FoldingDescriptor.EMPTY_ARRAY);
    }

    private static void add(List<FoldingDescriptor> out, Document document, ASTNode node, TextRange range) {
        if (range.getEndOffset() > document.getTextLength()) return;
        if (document.getLineNumber(range.getStartOffset()) < document.getLineNumber(range.getEndOffset())) {
            out.add(new FoldingDescriptor(node, range));
        }
    }

    @Override
    public @NotNull String getPlaceholderText(@NotNull ASTNode node) {
        return node.getElementType() == AhomTokens.OPEN ? "{...}" : "/*...*/";
    }

    @Override
    public boolean isCollapsedByDefault(@NotNull ASTNode node) {
        return false;
    }
}
