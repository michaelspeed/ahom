package org.ahomlang.intellij.lang;

import com.intellij.lang.Commenter;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

public final class AhomCommenter implements Commenter {
    @Override
    public @NotNull String getLineCommentPrefix() {
        return "// ";
    }

    @Override
    public @NotNull String getBlockCommentPrefix() {
        return "/*";
    }

    @Override
    public @NotNull String getBlockCommentSuffix() {
        return "*/";
    }

    /** Comments can be inside of each other, so nothing has to change in them. */
    @Override
    public @Nullable String getCommentedBlockCommentPrefix() {
        return null;
    }

    @Override
    public @Nullable String getCommentedBlockCommentSuffix() {
        return null;
    }
}
