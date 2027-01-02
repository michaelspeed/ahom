package org.ahomlang.intellij.run;

import com.intellij.execution.configuration.EnvironmentVariablesComponent;
import com.intellij.openapi.fileChooser.FileChooserDescriptorFactory;
import com.intellij.openapi.options.SettingsEditor;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.ui.ComboBox;
import com.intellij.openapi.ui.TextFieldWithBrowseButton;
import com.intellij.ui.RawCommandLineEditor;
import com.intellij.util.ui.FormBuilder;
import javax.swing.JComponent;
import org.jetbrains.annotations.NotNull;

final class AhomConfigurationEditor extends SettingsEditor<AhomConfiguration> {
    private final ComboBox<String> command = new ComboBox<>(AhomConfiguration.COMMANDS.toArray(new String[0]));
    private final TextFieldWithBrowseButton path = new TextFieldWithBrowseButton();
    private final RawCommandLineEditor arguments = new RawCommandLineEditor();
    private final EnvironmentVariablesComponent environment = new EnvironmentVariablesComponent();

    AhomConfigurationEditor(Project project) {
        path.addBrowseFolderListener(
                project, FileChooserDescriptorFactory.singleFileOrDir().withTitle("File or Folder of a Package"));
        environment.getLabel().setVisible(false);
    }

    @Override
    protected void resetEditorFrom(@NotNull AhomConfiguration c) {
        command.setSelectedItem(c.command());
        path.setText(c.path());
        arguments.setText(c.arguments());
        environment.setEnvData(c.environment());
    }

    @Override
    protected void applyEditorTo(@NotNull AhomConfiguration c) {
        c.set((String) command.getSelectedItem(), path.getText(), arguments.getText(), environment.getEnvData());
    }

    @Override
    protected @NotNull JComponent createEditor() {
        return FormBuilder.createFormBuilder()
                .addLabeledComponent("Command:", command)
                .addLabeledComponent("File or package:", path)
                .addLabeledComponent("Arguments:", arguments)
                .addLabeledComponent("Environment variables:", environment)
                .getPanel();
    }
}
