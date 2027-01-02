package org.ahomlang.intellij.lang;

import com.intellij.openapi.extensions.PluginAware;
import com.intellij.openapi.extensions.PluginDescriptor;
import java.util.List;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.plugins.textmate.api.TextMateBundleProvider;

/** The grammar, which is the same as in VS Code. It lies beside the plugin's {@code lib}. */
public final class AhomBundle implements TextMateBundleProvider, PluginAware {
    private PluginDescriptor plugin;

    @Override
    public void setPluginDescriptor(@NotNull PluginDescriptor descriptor) {
        plugin = descriptor;
    }

    @Override
    public @NotNull List<PluginBundle> getBundles() {
        return plugin == null ? List.of() : List.of(new PluginBundle("Ahom", plugin.getPluginPath().resolve("textmate")));
    }
}
