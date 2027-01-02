// The usual build, for continuous integration and for publishing. It downloads Gradle plugins and an IDE.
// `build.sh` makes the same plugin from an IDE that is installed, without downloads.
import org.jetbrains.intellij.platform.gradle.tasks.PrepareSandboxTask

plugins {
    java
    id("org.jetbrains.intellij.platform") version "2.20.0"
}

group = "org.ahom-lang"
version = "0.2.1"

repositories {
    mavenCentral()
    intellijPlatform {
        defaultRepositories()
    }
}

dependencies {
    intellijPlatform {
        // The oldest version that has `LspIntegrationProvider`.
        intellijIdea("2026.1.4")
        bundledPlugin("org.jetbrains.plugins.textmate")
        pluginVerifier()
        zipSigner()
    }
}

java {
    toolchain {
        languageVersion = JavaLanguageVersion.of(21)
    }
}

intellijPlatform {
    projectName = "ahom"
    instrumentCode = false
    buildSearchableOptions = false
    pluginConfiguration {
        ideaVersion {
            sinceBuild = "261.26222"
            untilBuild = "262.*"
        }
    }
    pluginVerification {
        ides {
            recommended()
        }
    }
}

tasks.withType<PrepareSandboxTask>().configureEach {
    from(layout.projectDirectory.file("src/main/bundle/package.json")) {
        into("ahom/textmate")
    }
    from(layout.projectDirectory.file("../vscode/language-configuration.json")) {
        into("ahom/textmate")
    }
    from(layout.projectDirectory.file("../vscode/syntaxes/ahom.tmLanguage.json")) {
        into("ahom/textmate/syntaxes")
    }
}
