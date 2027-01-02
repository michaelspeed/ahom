package org.ahomlang.intellij;

import com.intellij.openapi.fileChooser.FileChooserDescriptorFactory;
import com.intellij.openapi.options.Configurable;
import com.intellij.openapi.ui.TextFieldWithBrowseButton;
import com.intellij.ui.DocumentAdapter;
import com.intellij.ui.components.JBLabel;
import com.intellij.util.ui.FormBuilder;
import com.intellij.util.ui.UIUtil;
import javax.swing.JComponent;
import javax.swing.JPanel;
import javax.swing.event.DocumentEvent;
import org.ahomlang.intellij.lsp.AhomServer;
import org.jetbrains.annotations.NotNull;

/** Settings | Languages &amp; Frameworks | Ahom. */
public final class AhomConfigurable implements Configurable {
    private TextFieldWithBrowseButton path;
    private JBLabel found;

    @Override
    public String getDisplayName() {
        return "Ahom";
    }

    @Override
    public @NotNull JComponent createComponent() {
        path = new TextFieldWithBrowseButton();
        path.addBrowseFolderListener(
                null, FileChooserDescriptorFactory.singleFile().withTitle("The Ahom Command"));
        found = new JBLabel("", UIUtil.ComponentStyle.SMALL, UIUtil.FontColor.BRIGHTER);
        path.getTextField().getDocument().addDocumentListener(new DocumentAdapter() {
            @Override
            protected void textChanged(@NotNull DocumentEvent e) {
                look();
            }
        });
        look();
        JPanel form = FormBuilder.createFormBuilder()
                .addLabeledComponent("The ahom command:", path)
                .addComponentToRightColumn(found)
                .addComponentFillVertically(new JPanel(), 0)
                .getPanel();
        return form;
    }

    private void look() {
        String given = path.getText().trim();
        String command = AhomCommand.find(given);
        if (command == null) {
            found.setText(given.isEmpty()
                    ? "It is neither in PATH nor in ~/.ahom/bin."
                    : "There is no such program.");
        } else {
            found.setText(given.isEmpty() ? "Empty, so this one is used: " + command : command);
        }
    }

    @Override
    public boolean isModified() {
        return !path.getText().trim().equals(AhomSettings.get().path());
    }

    @Override
    public void apply() {
        AhomSettings.get().setPath(path.getText());
        AhomServer.restartAll();
    }

    @Override
    public void reset() {
        path.setText(AhomSettings.get().path());
    }

    @Override
    public void disposeUIResources() {
        path = null;
        found = null;
    }
}
