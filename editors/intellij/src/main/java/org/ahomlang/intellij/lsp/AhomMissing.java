package org.ahomlang.intellij.lsp;

import com.intellij.ide.BrowserUtil;
import com.intellij.openapi.fileEditor.FileEditor;
import com.intellij.openapi.options.ShowSettingsUtil;
import com.intellij.openapi.project.DumbAware;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.vfs.VirtualFile;
import com.intellij.ui.EditorNotificationPanel;
import com.intellij.ui.EditorNotificationProvider;
import java.util.function.Function;
import javax.swing.JComponent;
import org.ahomlang.intellij.AhomCommand;
import org.ahomlang.intellij.AhomConfigurable;
import org.ahomlang.intellij.AhomSettings;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Says above a file that the command is missing, and what to do about it. */
public final class AhomMissing implements EditorNotificationProvider, DumbAware {
    private static final String WEBSITE = "https://www.ahom-lang.org";

    @Override
    public @Nullable Function<? super FileEditor, ? extends JComponent> collectNotificationData(
            @NotNull Project project, @NotNull VirtualFile file) {
        if (!AhomServer.isAhom(file) || AhomCommand.find() != null) return null;
        String given = AhomSettings.get().path();
        String text = given.isEmpty()
                ? "The command ahom is neither in PATH nor in ~/.ahom/bin"
                : "The settings name " + given + " as the command ahom, which is no program";
        return editor -> {
            EditorNotificationPanel panel = new EditorNotificationPanel(editor, EditorNotificationPanel.Status.Warning);
            panel.setText(text);
            panel.createActionLabel("Open settings", () ->
                    ShowSettingsUtil.getInstance().showSettingsDialog(project, AhomConfigurable.class));
            panel.createActionLabel("Get Ahom", () -> BrowserUtil.browse(WEBSITE));
            panel.createActionLabel("Look again", () -> AhomServer.restart(project));
            return panel;
        };
    }
}
