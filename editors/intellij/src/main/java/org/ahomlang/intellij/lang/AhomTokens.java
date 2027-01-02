package org.ahomlang.intellij.lang;

import com.intellij.psi.tree.IElementType;
import com.intellij.psi.tree.TokenSet;

/** What the editor has to tell apart. The server and the grammar know the rest. */
public final class AhomTokens {
    public static final IElementType LINE_COMMENT = token("LINE_COMMENT");
    public static final IElementType BLOCK_COMMENT = token("BLOCK_COMMENT");
    public static final IElementType STRING = token("STRING");
    public static final IElementType CHAR = token("CHAR");
    public static final IElementType NUMBER = token("NUMBER");
    public static final IElementType WORD = token("WORD");
    public static final IElementType OPEN = token("OPEN");
    public static final IElementType CLOSE = token("CLOSE");
    public static final IElementType OTHER = token("OTHER");

    public static final TokenSet COMMENTS = TokenSet.create(LINE_COMMENT, BLOCK_COMMENT);
    public static final TokenSet STRINGS = TokenSet.create(STRING, CHAR);

    private AhomTokens() {}

    private static IElementType token(String name) {
        return new IElementType("AHOM_" + name, AhomLanguage.INSTANCE);
    }
}
