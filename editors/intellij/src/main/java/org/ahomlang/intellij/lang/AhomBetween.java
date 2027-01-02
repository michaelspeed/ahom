package org.ahomlang.intellij.lang;

import com.intellij.codeInsight.editorActions.enter.EnterBetweenBracesDelegate;

/** A new line between two brackets makes two, for `[` and `]` as well. */
public final class AhomBetween extends EnterBetweenBracesDelegate {
    @Override
    protected boolean isBracePair(char open, char close) {
        return open == '[' && close == ']' || super.isBracePair(open, close);
    }
}
