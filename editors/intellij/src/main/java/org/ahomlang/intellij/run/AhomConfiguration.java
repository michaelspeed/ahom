package org.ahomlang.intellij.run;

import com.intellij.execution.ExecutionException;
import com.intellij.execution.Executor;
import com.intellij.execution.configuration.EnvironmentVariablesData;
import com.intellij.execution.configurations.CommandLineState;
import com.intellij.execution.configurations.ConfigurationFactory;
import com.intellij.execution.configurations.GeneralCommandLine;
import com.intellij.execution.configurations.LocatableConfigurationBase;
import com.intellij.execution.configurations.RunConfiguration;
import com.intellij.execution.configurations.RunConfigurationOptions;
import com.intellij.execution.configurations.RuntimeConfigurationError;
import com.intellij.execution.configurations.RuntimeConfigurationException;
import com.intellij.execution.process.KillableColoredProcessHandler;
import com.intellij.execution.process.ProcessHandler;
import com.intellij.execution.process.ProcessTerminatedListener;
import com.intellij.execution.runners.ExecutionEnvironment;
import com.intellij.openapi.options.SettingsEditor;
import com.intellij.openapi.options.ShowSettingsUtil;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.util.JDOMExternalizerUtil;
import com.intellij.util.execution.ParametersListUtil;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.util.List;
import org.ahomlang.intellij.AhomCommand;
import org.ahomlang.intellij.AhomConfigurable;
import org.jdom.Element;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** One call of {@code ahom}. */
public final class AhomConfiguration extends LocatableConfigurationBase<RunConfigurationOptions> {
    static final List<String> COMMANDS = List.of("run", "build", "check", "test", "bench", "verify");

    private String command = "run";
    private String path = "";
    private String arguments = "";
    private EnvironmentVariablesData environment = EnvironmentVariablesData.DEFAULT;

    AhomConfiguration(@NotNull Project project, @NotNull ConfigurationFactory factory) {
        super(project, factory, "Ahom");
    }

    public @NotNull String command() {
        return command;
    }

    /** A file or the folder of a package. Empty for the folder of the project. */
    public @NotNull String path() {
        return path;
    }

    public @NotNull String arguments() {
        return arguments;
    }

    public @NotNull EnvironmentVariablesData environment() {
        return environment;
    }

    public void set(String command, String path, String arguments, EnvironmentVariablesData environment) {
        this.command = COMMANDS.contains(command) ? command : "run";
        this.path = path.trim();
        this.arguments = arguments.trim();
        this.environment = environment;
    }

    private @Nullable Path base() {
        String base = getProject().getBasePath();
        return base == null ? null : Path.of(base);
    }

    private @NotNull Path target() {
        Path base = base();
        Path given = Path.of(path);
        return (base == null ? given : base.resolve(given)).normalize();
    }

    /** The name that it gets if nobody gives it another. */
    @Override
    public @NotNull String suggestedName() {
        List<String> all = ParametersListUtil.parse(arguments);
        if (command.equals("test") && all.size() == 2 && all.get(0).equals("--only")) return "Test " + all.get(1);
        String what = Character.toUpperCase(command.charAt(0)) + command.substring(1);
        Path name = path.isEmpty() ? base() : target();
        return name == null || name.getFileName() == null ? what : what + " " + name.getFileName();
    }

    @Override
    public void readExternal(@NotNull Element element) {
        super.readExternal(element);
        set(read(element, "command"), read(element, "path"), read(element, "arguments"),
                EnvironmentVariablesData.readExternal(element));
    }

    private static String read(Element element, String name) {
        String value = JDOMExternalizerUtil.readField(element, name);
        return value == null ? "" : value;
    }

    @Override
    public void writeExternal(@NotNull Element element) {
        super.writeExternal(element);
        JDOMExternalizerUtil.writeField(element, "command", command);
        JDOMExternalizerUtil.writeField(element, "path", path);
        JDOMExternalizerUtil.writeField(element, "arguments", arguments);
        environment.writeExternal(element);
    }

    @Override
    public @NotNull SettingsEditor<? extends RunConfiguration> getConfigurationEditor() {
        return new AhomConfigurationEditor(getProject());
    }

    @Override
    public void checkConfiguration() throws RuntimeConfigurationException {
        if (AhomCommand.find() == null) {
            throw new RuntimeConfigurationError("The command ahom is not found",
                    () -> ShowSettingsUtil.getInstance().showSettingsDialog(getProject(), AhomConfigurable.class));
        }
        try {
            if (!Files.exists(target())) throw new RuntimeConfigurationError("There is no " + target());
        } catch (InvalidPathException e) {
            throw new RuntimeConfigurationError("This is no path: " + path);
        }
    }

    /** The whole call. Short paths are easier to read, so they start at the folder of the project. */
    @NotNull GeneralCommandLine commandLine() throws ExecutionException {
        String found = AhomCommand.find();
        if (found == null) throw new ExecutionException("The command ahom is not found");
        Path target;
        try {
            target = target();
        } catch (InvalidPathException e) {
            throw new ExecutionException("This is no path: " + path);
        }
        Path folder = base();
        String at;
        if (folder != null && target.startsWith(folder)) {
            at = folder.relativize(target).toString();
        } else {
            folder = Files.isDirectory(target) ? target : target.getParent();
            at = target.toString();
        }
        GeneralCommandLine line = new GeneralCommandLine(found, command, at.isEmpty() ? "." : at)
                .withCharset(StandardCharsets.UTF_8);
        if (folder != null) line.withWorkingDirectory(folder);
        List<String> more = ParametersListUtil.parse(arguments);
        if (command.equals("run") && !more.isEmpty()) line.addParameter("--");
        line.addParameters(more);
        environment.configureCommandLine(line, true);
        return line;
    }

    @Override
    public @NotNull CommandLineState getState(@NotNull Executor executor, @NotNull ExecutionEnvironment environment)
            throws ExecutionException {
        GeneralCommandLine line = commandLine();
        CommandLineState state = new CommandLineState(environment) {
            @Override
            protected @NotNull ProcessHandler startProcess() throws ExecutionException {
                ProcessHandler process = new KillableColoredProcessHandler(line);
                ProcessTerminatedListener.attach(process);
                return process;
            }
        };
        state.addConsoleFilters(new AhomLinks(getProject(), line.getWorkingDirectory()));
        return state;
    }
}
