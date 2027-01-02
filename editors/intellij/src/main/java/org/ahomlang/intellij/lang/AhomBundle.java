package org.ahomlang.intellij.lang;

import com.intellij.ide.plugins.IdeaPluginDescriptor;
import com.intellij.ide.plugins.PluginManagerCore;
import com.intellij.openapi.extensions.PluginId;
import java.util.List;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.plugins.textmate.api.TextMateBundleProvider;

/** The grammar, which is the same as in VS Code. It lies beside the plugin's {@code lib}. */
public final class AhomBundle implements TextMateBundleProvider {
    public static final String PLUGIN = "org.ahom-lang.intellij";

    @Override
    public @NotNull List<PluginBundle> getBundles() {
        IdeaPluginDescriptor plugin = PluginManagerCore.getPlugin(PluginId.getId(PLUGIN));
        return plugin == null ? List.of() : List.of(new PluginBundle("Ahom", plugin.getPluginPath().resolve("textmate")));
    }
}
