package org.ahomlang.intellij.run;

import com.intellij.execution.lineMarker.RunLineMarkerContributor;
import com.intellij.icons.AllIcons;
import com.intellij.openapi.project.DumbAware;
import com.intellij.psi.PsiElement;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** The icons beside `fn main` and tests. */
public final class AhomMarkers extends RunLineMarkerContributor implements DumbAware {
    @Override
    public @Nullable Info getInfo(@NotNull PsiElement element) {
        if (AhomPlaces.isMain(element)) return withExecutorActions(AllIcons.RunConfigurations.TestState.Run);
        if (AhomPlaces.testName(element) != null) return withExecutorActions(AllIcons.RunConfigurations.TestState.Run);
        return null;
    }
}
