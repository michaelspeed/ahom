package org.ahomlang.intellij;

import com.intellij.openapi.util.IconLoader;
import javax.swing.Icon;

public final class AhomIcons {
    public static final Icon AHOM = IconLoader.getIcon("/icons/ahom.svg", AhomIcons.class);
    public static final Icon FILE = IconLoader.getIcon("/icons/file.svg", AhomIcons.class);

    private AhomIcons() {}
}
