package org.ahomlang.intellij.run;

import com.intellij.execution.filters.Filter;
import com.intellij.execution.filters.OpenFileHyperlinkInfo;
import com.intellij.openapi.project.DumbAware;
import com.intellij.openapi.project.Project;
import com.intellij.openapi.vfs.LocalFileSystem;
import com.intellij.openapi.vfs.VirtualFile;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

/** Leads from places such as `--> src/main.ah:3:5` and `panic at src/main.ah:3:5` to the code. */
public final class AhomLinks implements Filter, DumbAware {
    /** After these words, a path can have spaces in it. */
    private static final Pattern PLACE = Pattern.compile(
            "(?:--> |panic at |required here: )(?<whole>[^\\n]+?\\.ah):(?<l>\\d+):(?<c>\\d+)"
                    + "|(?<![^\\s(`])(?<word>(?:[A-Za-z]:)?[^\\s:(`]+\\.ah):(?<m>\\d+):(?<d>\\d+)");

    private final Project project;
    private final Path folder;

    public AhomLinks(@NotNull Project project, @Nullable Path folder) {
        this.project = project;
        this.folder = folder;
    }

    @Override
    public @Nullable Result applyFilter(@NotNull String line, int entireLength) {
        int start = entireLength - line.length();
        List<ResultItem> out = new ArrayList<>();
        Matcher m = PLACE.matcher(line);
        while (m.find()) {
            String group = m.group("whole") != null ? "whole" : "word";
            VirtualFile file = file(m.group(group));
            if (file == null) continue;
            int row = number(m.group(group.equals("whole") ? "l" : "m"));
            int column = number(m.group(group.equals("whole") ? "c" : "d"));
            out.add(new ResultItem(start + m.start(group), start + m.end(),
                    new OpenFileHyperlinkInfo(project, file, row, column)));
        }
        return out.isEmpty() ? null : new Result(out);
    }

    /** The editor counts from 0. */
    private static int number(String digits) {
        try {
            return Math.max(0, Integer.parseInt(digits) - 1);
        } catch (NumberFormatException e) {
            return 0;
        }
    }

    private @Nullable VirtualFile file(String name) {
        try {
            Path path = folder == null ? Path.of(name) : folder.resolve(name);
            return LocalFileSystem.getInstance().findFileByNioFile(path.normalize());
        } catch (InvalidPathException e) {
            return null;
        }
    }
}
