package org.ahomlang.intellij.run;

import com.intellij.execution.configurations.RunConfiguration;
import com.intellij.execution.configurations.SimpleConfigurationType;
import com.intellij.openapi.project.DumbAware;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.util.NotNullLazyValue;
import org.ahomlang.intellij.AhomIcons;
import org.jetbrains.annotations.NotNull;

public final class AhomConfigurationType extends SimpleConfigurationType implements DumbAware {
    public AhomConfigurationType() {
        super("AhomRunConfiguration", "Ahom", "Runs, tests, builds or checks a program in Ahom",
                NotNullLazyValue.lazy(() -> AhomIcons.AHOM));
    }

    @Override
    public @NotNull RunConfiguration createTemplateConfiguration(@NotNull Project project) {
        return new AhomConfiguration(project, this);
    }
}
