package org.ahomlang.check;

import com.intellij.codeInsight.daemon.impl.HighlightInfo;
import com.intellij.codeInsight.highlighting.BraceMatchingUtil;
import com.intellij.codeInsight.template.impl.TemplateSettings;
import com.intellij.execution.actions.ConfigurationContext;
import com.intellij.execution.actions.ConfigurationFromContext;
import com.intellij.execution.configurations.RunConfiguration;
import com.intellij.execution.executors.DefaultRunExecutor;
import com.intellij.execution.filters.Filter;
import com.intellij.execution.lineMarker.RunLineMarkerContributor;
import com.intellij.ide.trustedProjects.TrustedProjects;
import com.intellij.lang.Commenter;
import com.intellij.lang.LanguageCommenters;
import com.intellij.lang.folding.FoldingDescriptor;
import com.intellij.lang.folding.LanguageFolding;
import com.intellij.openapi.actionSystem.ActionManager;
import com.intellij.openapi.actionSystem.IdeActions;
import com.intellij.openapi.application.ApplicationManager;
import com.intellij.openapi.application.ApplicationStarter;
import com.intellij.openapi.application.ModalityState;
import com.intellij.openapi.application.ReadAction;
import com.intellij.openapi.command.CommandProcessor;
import com.intellij.openapi.command.WriteCommandAction;
import com.intellij.openapi.editor.Document;
import com.intellij.openapi.editor.Editor;
import com.intellij.openapi.editor.actionSystem.EditorActionManager;
import com.intellij.openapi.editor.actionSystem.TypedAction;
import com.intellij.openapi.editor.colors.EditorColorsManager;
import com.intellij.openapi.editor.ex.util.EditorUtil;
import com.intellij.openapi.editor.highlighter.EditorHighlighter;
import com.intellij.openapi.editor.highlighter.EditorHighlighterFactory;
import com.intellij.openapi.editor.highlighter.HighlighterIterator;
import com.intellij.openapi.fileEditor.FileDocumentManager;
import com.intellij.openapi.fileEditor.FileEditor;
import com.intellij.openapi.fileEditor.FileEditorManager;
import com.intellij.openapi.fileEditor.TextEditor;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.project.ex.ProjectManagerEx;
import com.intellij.openapi.util.ThrowableComputable;
import com.intellij.openapi.vfs.LocalFileSystem;
import com.intellij.openapi.vfs.VirtualFile;
import com.intellij.platform.lsp.api.LspClient;
import com.intellij.platform.lsp.api.LspClientManager;
import com.intellij.platform.lsp.api.LspServerState;
import com.intellij.psi.PsiElement;
import com.intellij.psi.PsiFile;
import com.intellij.psi.PsiManager;
import com.intellij.psi.util.PsiTreeUtil;
import java.io.File;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.Callable;
import java.util.concurrent.TimeUnit;
import org.ahomlang.intellij.AhomCommand;
import org.ahomlang.intellij.AhomSettings;
import org.ahomlang.intellij.lang.AhomFileType;
import org.ahomlang.intellij.lang.AhomLanguage;
import org.ahomlang.intellij.lsp.AhomMissing;
import org.ahomlang.intellij.lsp.AhomServer;
import org.ahomlang.intellij.run.AhomConfiguration;
import org.ahomlang.intellij.run.AhomLinks;
import org.ahomlang.intellij.run.AhomPlaces;
import org.jetbrains.annotations.NotNull;

/** Started as `ahomCheck FOLDER AHOM OUT FILES..`. Writes what it finds to OUT. */
@SuppressWarnings({"UnstableApiUsage", "deprecation"})
public final class Check implements ApplicationStarter {
    private final List<String> out = new ArrayList<>();
    private int bad = 0;

    private static final String MAIN = """
            mod util;

            /// Says hello.
            fn greeting(name: &str) -> String
                ensures result.contains(name)
            {
                "Hello, {name:>5}!\\n"
            }

            fn main() {
                println(&greeting("world"));
                println("{util::two()}");
            }

            test "greets {{by}} name" {
                assert(greeting("Ada").contains("Ada"));
            }
            """;

    @Override
    public int getRequiredModality() {
        return NOT_IN_EDT;
    }

    @Override
    public void main(@NotNull List<String> args) {
        Path to = Path.of(args.get(3));
        try {
            check(Path.of(args.get(1)), args.get(2), args.subList(4, args.size()));
        } catch (Throwable e) {
            bad++;
            out.add("FAIL stopped: " + e);
            for (StackTraceElement s : e.getStackTrace()) out.add("  " + s);
        }
        out.add(bad + " failed");
        try {
            Files.write(to, out);
        } catch (Exception e) {
            e.printStackTrace();
        }
        Runtime.getRuntime().halt(bad == 0 ? 0 : 1);
    }

    private void is(String name, boolean holds, Object shown) {
        out.add((holds ? "ok   " : "FAIL ") + name + (holds ? "" : ": " + shown));
        if (!holds) bad++;
    }

    private static <T> T read(Callable<T> f) throws Exception {
        return ReadAction.nonBlocking(f).executeSynchronously();
    }

    private static <T> T onScreen(ThrowableComputable<T, Exception> f) throws Exception {
        Object[] got = new Object[2];
        ApplicationManager.getApplication().invokeAndWait(() -> {
            try {
                got[0] = f.compute();
            } catch (Exception e) {
                got[1] = e;
            }
        }, ModalityState.nonModal());
        if (got[1] != null) throw (Exception) got[1];
        @SuppressWarnings("unchecked") T t = (T) got[0];
        return t;
    }

    private static boolean wait(Callable<Boolean> f) throws Exception {
        long end = System.nanoTime() + TimeUnit.SECONDS.toNanos(40);
        while (System.nanoTime() < end) {
            if (f.call()) return true;
            Thread.sleep(100);
        }
        return false;
    }

    private static VirtualFile write(Path at, String text) throws Exception {
        Files.createDirectories(at.getParent());
        Files.writeString(at, text);
        return LocalFileSystem.getInstance().refreshAndFindFileByNioFile(at);
    }

    private void check(Path folder, String ahom, List<String> files) throws Exception {
        AhomSettings.get().setPath(ahom);
        is("finds the command of the settings", ahom.equals(AhomCommand.find()), AhomCommand.find());
        is("says if there is none", AhomCommand.find("/no/ahom") == null, "");

        VirtualFile file = write(folder.resolve("src/main.ah"), MAIN);
        VirtualFile util = write(folder.resolve("src/util.ah"), "pub fn two() -> i32 { 2 }\n");
        VirtualFile wrong = write(folder.resolve("examples/wrong one.ah"), "fn main() { let x: i32 = y; }\n");
        is("the type of a file", file.getFileType() == AhomFileType.INSTANCE, file.getFileType());

        // A folder that is opened by hand gets this from the IDE.
        write(folder.resolve(".idea/modules.xml"), """
                <project version="4"><component name="ProjectModuleManager"><modules>
                <module fileurl="file://$PROJECT_DIR$/.idea/p.iml" filepath="$PROJECT_DIR$/.idea/p.iml"/>
                </modules></component></project>""");
        write(folder.resolve(".idea/p.iml"), """
                <module type="EMPTY_MODULE" version="4"><component name="NewModuleRootManager">
                <content url="file://$MODULE_DIR$/.."/><orderEntry type="sourceFolder" forTests="false"/>
                </component></module>""");
        TrustedProjects.setProjectTrusted(folder, true);
        Project project = ProjectManagerEx.getInstanceEx().openProject(folder, com.intellij.ide.impl.OpenProjectTask.build());
        is("opens a project", project != null, "");
        PsiFile psi = read(() -> PsiManager.getInstance(project).findFile(file));
        is("the language of a file", psi.getLanguage() == AhomLanguage.INSTANCE, psi.getLanguage());
        colours(project, file);
        brackets(project, file);
        whole(project, files);
        places(project, psi);
        folding(psi, file);
        Commenter c = LanguageCommenters.INSTANCE.forLanguage(AhomLanguage.INSTANCE);
        is("comments", c != null && "// ".equals(c.getLineCommentPrefix()), c);
        var template = TemplateSettings.getInstance().getTemplate("fnc", "Ahom");
        is("live templates", template != null && template.getVariableCount() > 3, template);
        server(project, file, util, wrong);
        typing(project, folder);
        runs(project, psi, wrong, folder);

        AhomSettings.get().setPath("/no/ahom");
        var notice = read(() -> new AhomMissing().collectNotificationData(project, file));
        is("a notice without the command", notice != null, "");
        AhomSettings.get().setPath(ahom);
        is("no notice with it", read(() -> new AhomMissing().collectNotificationData(project, file)) == null, "");
    }

    private void colours(Project project, VirtualFile file) throws Exception {
        EditorHighlighter h = EditorHighlighterFactory.getInstance()
                .createEditorHighlighter(file, EditorColorsManager.getInstance().getGlobalScheme(), project);
        h.setText(MAIN);
        String[][] all = {
            {"fn greeting", "storage.type.function"}, {"greeting", "entity.name.function"},
            {"ensures", "keyword.other.contract"}, {"Says", "comment.line.documentation"},
            {"Hello", "string.quoted.double"}, {":>5", "constant.other.format"}, {"\\n", "constant.character.escape"},
            {"test \"", "storage.type.test"}, {"{{by", "constant.character.escape"},
        };
        for (String[] one : all) {
            HighlighterIterator at = h.createIterator(MAIN.indexOf(one[0]));
            String type = String.valueOf(at.getTokenType());
            boolean plain = at.getTextAttributes() == null || at.getTextAttributes().getForegroundColor() == null;
            is("colour of " + one[0].trim(), type.contains(one[1]) && !plain, type + (plain ? ", but plain" : ""));
        }
    }

    private void brackets(Project project, VirtualFile file) throws Exception {
        String text = "fn f() { g((h[(1)]), \"{x((2))}\"); }";
        EditorHighlighter h = EditorHighlighterFactory.getInstance()
                .createEditorHighlighter(file, EditorColorsManager.getInstance().getGlobalScheme(), project);
        h.setText(text);
        int[][] pairs = {{4, 5}, {7, 34}, {10, 31}, {11, 18}, {13, 17}, {14, 16}, {22, 29}, {24, 28}, {25, 27}};
        for (int[] pair : pairs) {
            HighlighterIterator at = h.createIterator(pair[0]);
            boolean fits = BraceMatchingUtil.matchBrace(text, file.getFileType(), at, true);
            is("the bracket at " + pair[0], fits && at.getStart() == pair[1], fits + " " + at.getStart() + " " + at.getTokenType());
        }
    }

    /** All parts of a file, one after another, have to be the file. */
    private void whole(Project project, List<String> files) throws Exception {
        int count = 0;
        for (String name : files) {
            VirtualFile file = LocalFileSystem.getInstance().refreshAndFindFileByNioFile(Path.of(name));
            String text = new String(file.contentsToByteArray(), file.getCharset());
            List<String> found = read(() -> {
                PsiFile psi = PsiManager.getInstance(project).findFile(file);
                List<String> names = new ArrayList<>();
                if (!psi.getText().equals(text)) return null;
                for (PsiElement e = psi.getFirstChild(); e != null; e = PsiTreeUtil.nextLeaf(e)) {
                    if (AhomPlaces.isMain(e)) names.add("main main");
                    String test = AhomPlaces.testName(e);
                    if (test != null) names.add("test " + test);
                }
                return names;
            });
            Path want = Path.of(name + ".places");
            if (found == null || !found.equals(Files.readAllLines(want).stream().filter(l -> !l.isEmpty()).toList())) {
                is("parts of " + name, false, found);
            }
            count++;
        }
        is("splits " + count + " files, and finds the same in them as VS Code", true, "");
    }

    private PsiElement leaf(PsiFile file, String text, int into) {
        return file.findElementAt(file.getText().indexOf(text) + into);
    }

    private void places(Project project, PsiFile psi) throws Exception {
        List<Integer> lines = read(() -> {
            List<Integer> found = new ArrayList<>();
            Document document = psi.getViewProvider().getDocument();
            for (PsiElement e = psi.getFirstChild(); e != null; e = PsiTreeUtil.nextLeaf(e)) {
                for (var m : RunLineMarkerContributor.EXTENSION.allForLanguage(AhomLanguage.INSTANCE)) {
                    if (m.getInfo(e) != null) found.add(document.getLineNumber(e.getTextOffset()) + 1);
                }
            }
            return found;
        });
        is("icons in the gutter", lines.equals(List.of(10, 15)), lines);
    }

    private void folding(PsiFile psi, VirtualFile file) throws Exception {
        int count = read(() -> {
            Document d = FileDocumentManager.getInstance().getDocument(file);
            FoldingDescriptor[] all = new org.ahomlang.intellij.lang.AhomFolding().buildFoldRegions(psi, d, false);
            return all.length;
        });
        is("folds three blocks", count == 3, count);
        is("folding is registered", !LanguageFolding.INSTANCE.allForLanguage(AhomLanguage.INSTANCE).isEmpty(), "");
    }

    private static List<HighlightInfo> marks(Project project, VirtualFile file) throws Exception {
        return read(() -> {
            Document d = FileDocumentManager.getInstance().getDocument(file);
            List<HighlightInfo> all = new ArrayList<>();
            com.intellij.codeInsight.daemon.impl.DaemonCodeAnalyzerEx.processHighlights(
                    d, project, null, 0, d.getTextLength(), i -> {
                        all.add(i);
                        return true;
                    });
            return all;
        });
    }

    private void server(Project project, VirtualFile file, VirtualFile util, VirtualFile wrong) throws Exception {
        onScreen(() -> FileEditorManager.getInstance(project).openFile(file, true));
        LspClientManager manager = LspClientManager.getInstance(project);
        boolean runs = wait(() -> manager.getClients(AhomServer.class).stream()
                .anyMatch(s -> s.getState() == LspServerState.Running));
        is("the server runs", runs, manager.getClients(AhomServer.class));
        if (!runs) return;
        LspClient client = manager.getClients(AhomServer.class).iterator().next();
        is("the version of the server", client.getInitializeResult().getServerInfo().getVersion() != null, "");

        onScreen(() -> FileEditorManager.getInstance(project).openFile(wrong, true));
        boolean error = wait(() -> marks(project, wrong).stream()
                .anyMatch(i -> String.valueOf(i.getDescription()).contains("is not found")));
        is("an error of the server in the editor", error, marks(project, wrong));
        onScreen(() -> FileEditorManager.getInstance(project).openFile(file, true));
        int at = MAIN.indexOf("greeting(\"world");
        boolean coloured = wait(() -> marks(project, file).stream().anyMatch(i -> i.getStartOffset() == at));
        is("a colour of the server in the editor", coloured, marks(project, file));
        int text = MAIN.indexOf("\"Hello");
        is("strings keep the colours of the grammar",
                marks(project, file).stream().noneMatch(i -> i.getStartOffset() >= text && i.getStartOffset() < text + 7),
                marks(project, file));

        // What people see as jumping to a declaration.
        Object target = onScreen(() -> {
            Editor e = ((TextEditor) FileEditorManager.getInstance(project).getSelectedEditor(file)).getEditor();
            e.getCaretModel().moveToOffset(at + 2);
            return e;
        });
        is("an editor", target != null, "");
        onScreen(() -> WriteCommandAction.runWriteCommandAction(project, (com.intellij.openapi.util.Computable<Object>) () -> {
            FileDocumentManager.getInstance().getDocument(file).setText(MAIN.replace("    println(\"{util", "  println(  \"{util"));
            return null;
        }));
        onScreen(() -> {
            com.intellij.psi.PsiDocumentManager.getInstance(project).commitAllDocuments();
            PsiFile psi = PsiManager.getInstance(project).findFile(file);
            new com.intellij.codeInsight.actions.ReformatCodeProcessor(psi, false).run();
            return null;
        });
        boolean laid = wait(() -> read(() -> FileDocumentManager.getInstance().getDocument(file).getText()).equals(MAIN));
        is("the layout of the server", laid, read(() -> FileDocumentManager.getInstance().getDocument(file).getText()));

        AhomServer.restart(project);
        boolean again = wait(() -> manager.getClients(AhomServer.class).stream()
                .anyMatch(s -> s != client && s.getState() == LspServerState.Running));
        is("the server starts again", again, manager.getClients(AhomServer.class));
    }

    private void typing(Project project, Path folder) throws Exception {
        VirtualFile file = write(folder.resolve("examples/typed.ah"), "");
        String[][] all = {
            // What is there, with | for the caret, what is typed, and what comes out.
            {"let a = |", "\"", "let a = \"|\""},
            {"let a = \"x|\"", "\"", "let a = \"x\"|"},
            {"f|", "(", "f(|)"},
            {"f(|)", ")", "f()|"},
            {"g(f(|)", ")", "g(f()|)"},
            {"f(|x)", "(", "f((|x)"},
            {"f(|)", "[", "f([|])"},
            {"f(|)", "\b", "f|"},
            {"\"a|\"", "(", "\"a(|\""},
            {"\"|\"", "\b", "|"},
            {"fn main() |", "{", "fn main() {|}"},
            {"// a|", "\"", "// a\"|"},
            {"fn main() {|", "\n", "fn main() {\n    |\n}"},
            {"fn main() {|}", "\n", "fn main() {\n    |\n}"},
            {"fn main() {\n    let a = 1;|\n}", "\n", "fn main() {\n    let a = 1;\n    |\n}"},
            {"fn main() {\n    let a = 1;\n    |", "}", "fn main() {\n    let a = 1;\n}|"},
            {"/// One.|\nfn main() {}", "\n", "/// One.\n/// |\nfn main() {}"},
            {"    /// One.|", "\n", "    /// One.\n    /// |"},
            {"// One.|", "\n", "// One.\n|"},
            {"let a = [|];", "\n", "let a = [\n    |\n];"},
        };
        for (String[] one : all) {
            String got = onScreen(() -> {
                Editor e = null;
                for (FileEditor f : FileEditorManager.getInstance(project).openFile(file, true)) {
                    if (f instanceof TextEditor t) e = t.getEditor();
                }
                Editor editor = e;
                Document d = editor.getDocument();
                int caret = one[0].indexOf('|');
                WriteCommandAction.runWriteCommandAction(project, () -> d.setText(one[0].replace("|", "")));
                com.intellij.psi.PsiDocumentManager.getInstance(project).commitAllDocuments();
                editor.getCaretModel().moveToOffset(caret);
                var context = EditorUtil.getEditorDataContext(editor);
                CommandProcessor.getInstance().executeCommand(project, () -> {
                    if (one[1].equals("\n")) {
                        EditorActionManager.getInstance().getActionHandler(IdeActions.ACTION_EDITOR_ENTER)
                                .execute(editor, editor.getCaretModel().getCurrentCaret(), context);
                    } else if (one[1].equals("\b")) {
                        EditorActionManager.getInstance().getActionHandler(IdeActions.ACTION_EDITOR_BACKSPACE)
                                .execute(editor, editor.getCaretModel().getCurrentCaret(), context);
                    } else {
                        TypedAction.getInstance().actionPerformed(editor, one[1].charAt(0), context);
                    }
                }, "Type", null);
                com.intellij.psi.PsiDocumentManager.getInstance(project).commitAllDocuments();
                return new StringBuilder(d.getText()).insert(editor.getCaretModel().getOffset(), "|").toString();
            });
            is("typing " + one[1].replace("\n", "Enter").replace("\b", "Backspace") + " in " + one[0].replace("\n", "/"), got.equals(one[2]), got);
        }
    }

    private void runs(Project project, PsiFile psi, VirtualFile wrong, Path folder) throws Exception {
        RunConfiguration main = made(project, psi, "fn main", 3);
        is("a configuration for main", main instanceof AhomConfiguration c && c.command().equals("run") && c.path().isEmpty(), main);
        is("its output", call(project, main).contains("Hello, world!"), call(project, main));
        RunConfiguration test = made(project, psi, "test \"greets", 0);
        is("a configuration for a test", test != null && test.getName().equals("Test greets {by} name"), test);
        is("its result", call(project, test).contains("1 passed, 0 failed"), call(project, test));

        PsiFile other = read(() -> PsiManager.getInstance(project).findFile(wrong));
        RunConfiguration broken = made(project, other, "main", 0);
        String said = call(project, broken);
        AhomLinks links = new AhomLinks(project, folder);
        int count = 0;
        int total = 0;
        for (String line : said.split("(?<=\n)")) {
            total += line.length();
            Filter.Result r = read(() -> links.applyFilter(line, line.length()));
            if (r != null) count += r.getResultItems().size();
        }
        is("a link from an error, also with a space in the path", count == 1, said);
        Filter.Result r = read(() -> links.applyFilter("x panic at ./src/main.ah:3:5: no; see src/util.ah:1:1\n", 100));
        is("links from a panic", r != null && r.getResultItems().size() == 2, r);

        var element = new org.jdom.Element("configuration");
        main.writeExternal(element);
        var copy = (AhomConfiguration) main.getFactory().createTemplateConfiguration(project);
        copy.readExternal(element);
        is("keeps its settings", copy.command().equals("run") && copy.path().equals(((AhomConfiguration) main).path()), copy);
        onScreen(() -> {
            @SuppressWarnings("unchecked")
            var editor = (com.intellij.openapi.options.SettingsEditor<RunConfiguration>) test.getConfigurationEditor();
            editor.getComponent();
            editor.resetFrom(test);
            var into = (AhomConfiguration) main.getFactory().createTemplateConfiguration(project);
            editor.applyTo(into);
            is("its form", into.arguments().equals(((AhomConfiguration) test).arguments()), into.arguments());
            com.intellij.openapi.util.Disposer.dispose(editor);
            var page = new org.ahomlang.intellij.AhomConfigurable();
            page.createComponent();
            page.reset();
            is("the page of settings", !page.isModified(), "");
            page.disposeUIResources();
            return null;
        });
        is("the action", ActionManager.getInstance().getAction("Ahom.RestartServer") != null, "");
    }

    private RunConfiguration made(Project project, PsiFile psi, String text, int into) throws Exception {
        return read(() -> {
            ConfigurationContext context = new ConfigurationContext(leaf(psi, text, into));
            List<ConfigurationFromContext> all = context.getConfigurationsFromContext();
            return all == null || all.isEmpty() ? null : all.get(0).getConfiguration();
        });
    }

    private static String call(Project project, RunConfiguration c) throws Exception {
        var m = AhomConfiguration.class.getDeclaredMethod("commandLine");
        m.setAccessible(true);
        var line = (com.intellij.execution.configurations.GeneralCommandLine) m.invoke(c);
        var env = com.intellij.execution.runners.ExecutionEnvironmentBuilder
                .create(DefaultRunExecutor.getRunExecutorInstance(), c).build();
        if (c.getState(DefaultRunExecutor.getRunExecutorInstance(), env) == null) return "no state";
        return com.intellij.execution.util.ExecUtil.execAndGetOutput(line.withRedirectErrorStream(true)).getStdout();
    }
}
