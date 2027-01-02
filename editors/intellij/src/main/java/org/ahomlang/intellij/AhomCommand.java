package org.ahomlang.intellij;

import com.intellij.execution.configurations.PathEnvironmentVariableUtil;
import com.intellij.openapi.util.SystemInfo;
import com.intellij.util.EnvironmentUtil;
import java.io.File;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Finds the {@code ahom} command. */
public final class AhomCommand {
    private static final String NAME = SystemInfo.isWindows ? "ahom.exe" : "ahom";

    private AhomCommand() {}

    /** The command that the settings name, or the one that is installed. */
    public static @Nullable String find() {
        return find(AhomSettings.get().path());
    }

    /** A plain name is looked for in PATH, and then where the installer puts it. */
    public static @Nullable String find(@NotNull String given) {
        String home = System.getProperty("user.home");
        if (given.startsWith("~/") || given.startsWith("~\\")) {
            given = home + given.substring(1);
        }
        if (given.contains("/") || given.contains("\\")) {
            return runs(given);
        }
        // The shell knows more places than a program that was started from the desktop.
        File found = PathEnvironmentVariableUtil.findInPath(given.isEmpty() || given.equals("ahom") ? NAME : given);
        if (found != null) {
            return found.getPath();
        }
        if (!given.isEmpty() && !given.equals("ahom")) {
            return null;
        }
        String own = EnvironmentUtil.getValue("AHOM_HOME");
        String there = own == null || own.isBlank() ? null : runs(own + "/bin/" + NAME);
        return there != null ? there : runs(home + "/.ahom/bin/" + NAME);
    }

    private static @Nullable String runs(String file) {
        try {
            Path path = Path.of(file);
            return path.isAbsolute() && Files.isRegularFile(path) && Files.isExecutable(path) ? path.toString() : null;
        } catch (InvalidPathException e) {
            return null;
        }
    }
}
