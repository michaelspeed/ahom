package org.ahomlang.intellij.run;

import com.intellij.execution.actions.ConfigurationContext;
import com.intellij.execution.actions.LazyRunConfigurationProducer;
import com.intellij.execution.configuration.EnvironmentVariablesData;
import com.intellij.execution.configurations.ConfigurationFactory;
import com.intellij.execution.configurations.ConfigurationTypeUtil;
import com.intellij.openapi.project.DumbAware;
import com.intellij.openapi.util.Ref;
import com.intellij.openapi.vfs.VirtualFile;
import com.intellij.psi.PsiElement;
import com.intellij.psi.PsiFile;
import com.intellij.util.execution.ParametersListUtil;
import java.nio.file.Path;
import java.util.List;
import org.ahomlang.intellij.lang.AhomLanguage;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Makes a configuration for the test or the program around a place. */
public final class AhomProducer extends LazyRunConfigurationProducer<AhomConfiguration> implements DumbAware {
    private record Wish(String command, String path, String arguments) {}

    @Override
    public @NotNull ConfigurationFactory getConfigurationFactory() {
        return ConfigurationTypeUtil.findConfigurationType(AhomConfigurationType.class);
    }

    private static @Nullable Wish wish(ConfigurationContext context) {
        PsiElement at = context.getPsiLocation();
        PsiFile file = at == null ? null : at.getContainingFile();
        if (file == null || !(file.getLanguage() instanceof AhomLanguage)) return null;
        VirtualFile real = file.getOriginalFile().getVirtualFile();
        if (real == null || !real.isInLocalFileSystem()) return null;
        Path target = AhomPlaces.targetOf(file, Path.of(real.getPath()));
        String base = context.getProject().getBasePath();
        String path = base != null && target.startsWith(base) && !target.equals(Path.of(base))
                ? Path.of(base).relativize(target).toString()
                : target.equals(base == null ? null : Path.of(base)) ? "" : target.toString();
        String test = AhomPlaces.testName(at);
        if (test != null) return new Wish("test", path, ParametersListUtil.join(List.of("--only", test)));
        return new Wish("run", path, "");
    }

    @Override
    protected boolean setupConfigurationFromContext(
            @NotNull AhomConfiguration made, @NotNull ConfigurationContext context, @NotNull Ref<PsiElement> source) {
        Wish wish = wish(context);
        if (wish == null) return false;
        made.set(wish.command, wish.path, wish.arguments, EnvironmentVariablesData.DEFAULT);
        made.setGeneratedName();
        return true;
    }

    @Override
    public boolean isConfigurationFromContext(@NotNull AhomConfiguration old, @NotNull ConfigurationContext context) {
        Wish wish = wish(context);
        // Somebody may have added arguments for the program.
        return wish != null
                && wish.command.equals(old.command())
                && wish.path.equals(old.path())
                && (wish.command.equals("run") || wish.arguments.equals(old.arguments()));
    }
}
