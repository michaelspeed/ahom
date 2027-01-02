package org.ahomlang.intellij;

import com.intellij.openapi.application.ApplicationManager;
import com.intellij.openapi.components.PersistentStateComponent;
import com.intellij.openapi.components.RoamingType;
import com.intellij.openapi.components.State;
import com.intellij.openapi.components.Storage;
import org.jetbrains.annotations.NotNull;

/** Where the command is. This differs from machine to machine, so it is not shared between them. */
@State(name = "Ahom", storages = @Storage(value = "ahom.xml", roamingType = RoamingType.DISABLED))
public final class AhomSettings implements PersistentStateComponent<AhomSettings.Values> {
    public static final class Values {
        /** Empty to look for it. */
        public String path = "";
    }

    private Values values = new Values();

    public static AhomSettings get() {
        return ApplicationManager.getApplication().getService(AhomSettings.class);
    }

    public @NotNull String path() {
        return values.path == null ? "" : values.path.trim();
    }

    public void setPath(@NotNull String path) {
        values.path = path.trim();
    }

    @Override
    public @NotNull Values getState() {
        return values;
    }

    @Override
    public void loadState(@NotNull Values state) {
        values = state;
    }
}
