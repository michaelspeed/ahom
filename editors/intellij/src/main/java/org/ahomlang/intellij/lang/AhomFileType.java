package org.ahomlang.intellij.lang;

import com.intellij.openapi.fileTypes.LanguageFileType;
import javax.swing.Icon;
import org.ahomlang.intellij.AhomIcons;
import org.jetbrains.annotations.NotNull;

/** `TextMateBackedFileType` would be wrong here: the editor then takes the type of TextMate instead. */
public final class AhomFileType extends LanguageFileType {
    public static final AhomFileType INSTANCE = new AhomFileType();

    private AhomFileType() {
        super(AhomLanguage.INSTANCE);
    }

    @Override
    public @NotNull String getName() {
        return "Ahom";
    }

    @Override
    public @NotNull String getDescription() {
        return "Ahom";
    }

    @Override
    public @NotNull String getDefaultExtension() {
        return "ah";
    }

    @Override
    public Icon getIcon() {
        return AhomIcons.FILE;
    }
}
