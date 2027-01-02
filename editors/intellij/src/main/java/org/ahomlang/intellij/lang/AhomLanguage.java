package org.ahomlang.intellij.lang;

import com.intellij.lang.Language;

public final class AhomLanguage extends Language {
    public static final AhomLanguage INSTANCE = new AhomLanguage();

    private AhomLanguage() {
        super("Ahom");
    }

    @Override
    public boolean isCaseSensitive() {
        return true;
    }
}
