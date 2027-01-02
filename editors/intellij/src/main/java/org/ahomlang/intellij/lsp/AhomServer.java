package org.ahomlang.intellij.lsp;

import com.intellij.execution.ExecutionException;
import com.intellij.execution.configurations.GeneralCommandLine;
import com.intellij.ide.trustedProjects.TrustedProjects;
import com.intellij.openapi.editor.colors.TextAttributesKey;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.project.ProjectManager;
import com.intellij.openapi.vfs.VirtualFile;
import com.intellij.platform.lsp.api.LspClient;
import com.intellij.platform.lsp.api.LspClientManager;
import com.intellij.platform.lsp.api.LspIntegrationProvider;
import com.intellij.platform.lsp.api.ProjectWideLspClientDescriptor;
import com.intellij.platform.lsp.api.customization.LspCustomization;
import com.intellij.platform.lsp.api.customization.LspFormattingCustomizer;
import com.intellij.platform.lsp.api.customization.LspFormattingSupport;
import com.intellij.platform.lsp.api.customization.LspSemanticTokensCustomizer;
import com.intellij.platform.lsp.api.customization.LspSemanticTokensSupport;
import com.intellij.platform.lsp.api.lsWidget.LspClientWidgetItem;
import com.intellij.psi.PsiFile;
import com.intellij.ui.EditorNotifications;
import java.nio.charset.StandardCharsets;
import java.util.List;
import java.util.Set;
import org.ahomlang.intellij.AhomCommand;
import org.ahomlang.intellij.AhomConfigurable;
import org.ahomlang.intellij.AhomIcons;
import org.ahomlang.intellij.lang.AhomFileType;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Starts {@code ahom lsp} once a file of Ahom is open. */
public final class AhomServer implements LspIntegrationProvider {
    @Override
    public void fileOpened(
            @NotNull Project project, @NotNull VirtualFile file, @NotNull LspClientStarter starter) {
        // The server reads the packages that a program names, which asks for some trust.
        if (isAhom(file) && TrustedProjects.isProjectTrusted(project) && AhomCommand.find() != null) {
            starter.ensureClientStarted(new Descriptor(project));
        }
    }

    @Override
    public @NotNull LspClientWidgetItem createWidgetItem(@NotNull LspClient client, @Nullable VirtualFile file) {
        return new LspClientWidgetItem(client, file, AhomIcons.AHOM, AhomConfigurable.class);
    }

    public static boolean isAhom(@NotNull VirtualFile file) {
        return file.getFileType() == AhomFileType.INSTANCE;
    }

    public static void restart(@NotNull Project project) {
        LspClientManager.getInstance(project).stopAndRestartClientsIfNeeded(AhomServer.class);
        EditorNotifications.getInstance(project).updateAllNotifications();
    }

    public static void restartAll() {
        for (Project project : ProjectManager.getInstance().getOpenProjects()) {
            restart(project);
        }
    }

    private static final class Descriptor extends ProjectWideLspClientDescriptor {
        Descriptor(Project project) {
            super(project, "Ahom");
        }

        @Override
        public boolean isSupportedFile(@NotNull VirtualFile file) {
            return isAhom(file);
        }

        @Override
        public @NotNull String getLanguageId(@NotNull VirtualFile file) {
            return "ahom";
        }

        @Override
        public @NotNull GeneralCommandLine createCommandLine() throws ExecutionException {
            String command = AhomCommand.find();
            if (command == null) throw new ExecutionException("The command `ahom` is not found");
            return new GeneralCommandLine(command, "lsp")
                    .withCharset(StandardCharsets.UTF_8)
                    .withWorkDirectory(getProject().getBasePath());
        }

        @Override
        public @NotNull LspCustomization getLspCustomization() {
            return CUSTOM;
        }
    }

    private static final LspCustomization CUSTOM = new LspCustomization() {
        @Override
        public @NotNull LspSemanticTokensCustomizer getSemanticTokensCustomizer() {
            return COLOURS;
        }

        @Override
        public @NotNull LspFormattingCustomizer getFormattingCustomizer() {
            return LAYOUT;
        }
    };

    private static final LspSemanticTokensSupport COLOURS = new LspSemanticTokensSupport() {
        /**
         * The grammar knows more about these: it sees escapes in strings, and the server takes words
         * such as `yield` for variables.
         */
        private static final Set<String> OF_GRAMMAR = Set.of("string", "number", "comment", "variable", "operator");

        @Override
        public boolean shouldAskServerForSemanticTokens(@NotNull PsiFile file) {
            return true;
        }

        @Override
        public @Nullable TextAttributesKey getTextAttributesKey(@NotNull String type, @NotNull List<String> modifiers) {
            return OF_GRAMMAR.contains(type) ? null : super.getTextAttributesKey(type, modifiers);
        }
    };

    private static final LspFormattingSupport LAYOUT = new LspFormattingSupport() {
        @Override
        public boolean shouldFormatThisFileExclusivelyByServer(
                @NotNull VirtualFile file, boolean ideCanFormat, boolean serverWants) {
            return true;
        }
    };
}
