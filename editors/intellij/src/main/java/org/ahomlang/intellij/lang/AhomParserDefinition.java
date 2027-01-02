package org.ahomlang.intellij.lang;

import com.intellij.extapi.psi.ASTWrapperPsiElement;
import com.intellij.extapi.psi.PsiFileBase;
import com.intellij.lang.ASTNode;
import com.intellij.lang.ParserDefinition;
import com.intellij.lang.PsiBuilder;
import com.intellij.lang.PsiParser;
import com.intellij.lexer.Lexer;
import com.intellij.openapi.fileTypes.FileType;
import com.intellij.openapi.project.Project;
import com.intellij.psi.FileViewProvider;
import com.intellij.psi.PsiElement;
import com.intellij.psi.PsiFile;
import com.intellij.psi.tree.IFileElementType;
import com.intellij.psi.tree.TokenSet;
import org.jetbrains.annotations.NotNull;

/** A file is a flat list of parts, as the server does the real parsing. */
public final class AhomParserDefinition implements ParserDefinition {
    private static final IFileElementType FILE = new IFileElementType("AHOM_FILE", AhomLanguage.INSTANCE);

    public static final class AhomFile extends PsiFileBase {
        AhomFile(FileViewProvider provider) {
            super(provider, AhomLanguage.INSTANCE);
        }

        @Override
        public @NotNull FileType getFileType() {
            return AhomFileType.INSTANCE;
        }
    }

    @Override
    public @NotNull Lexer createLexer(Project project) {
        return new AhomLexer();
    }

    @Override
    public @NotNull PsiParser createParser(Project project) {
        return (root, builder) -> {
            PsiBuilder.Marker all = builder.mark();
            while (!builder.eof()) builder.advanceLexer();
            all.done(root);
            return builder.getTreeBuilt();
        };
    }

    @Override
    public @NotNull IFileElementType getFileNodeType() {
        return FILE;
    }

    @Override
    public @NotNull TokenSet getCommentTokens() {
        return AhomTokens.COMMENTS;
    }

    @Override
    public @NotNull TokenSet getStringLiteralElements() {
        return AhomTokens.STRINGS;
    }

    @Override
    public @NotNull PsiElement createElement(ASTNode node) {
        return new ASTWrapperPsiElement(node);
    }

    @Override
    public @NotNull PsiFile createFile(@NotNull FileViewProvider provider) {
        return new AhomFile(provider);
    }
}
