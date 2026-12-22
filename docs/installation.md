# Installation

## Prerequisites

- **Java and Kotlin** — Use the JDK and Maven or Gradle setup your project needs to build.
- **Go** — Make sure `go` is on `PATH` and the project builds locally. With `GOTOOLCHAIN=auto`, Go can download a newer toolchain if the project or built-in models need one.

The [Docker image](docker.md) includes both toolchains.

## Homebrew (Linux/macOS)

```bash
brew install --cask seqra/tap/opentaint
```

## npm

If you have Node.js installed, you can run any OpenTaint command with `npx` without installing the CLI globally.

```bash
npx @seqra/opentaint scan
```

For a global installation, use npm.

```bash
npm install -g @seqra/opentaint
opentaint --version
```

The npm package includes the analyzer, autobuilder, Go server, rules, and a Java runtime. It supports Linux, macOS, and Windows on x64 and arm64.

## Install Scripts

### Linux and macOS

```bash
# Latest stable release
curl -fsSL https://opentaint.org/install.sh | bash

# Specific version
curl -fsSL https://opentaint.org/install.sh | bash -s -- v0.5.0
```

### Windows PowerShell

```powershell
# Latest stable release
irm https://opentaint.org/install.ps1 | iex

# Specific version
& ([scriptblock]::Create((irm https://opentaint.org/install.ps1))) -Version v0.5.0
```

### Environment variables

| Variable | Effect |
|---|---|
| `OPENTAINT_REPOSITORY` | Override `seqra/opentaint` (for forks or mirrors) |
| `OPENTAINT_INSTALL_DIR` | Override the install destination |
| `OPENTAINT_FORCE` | Set to `1` to install side-by-side with an existing Homebrew install |

## Docker

Run a scan from the project root and save `opentaint.sarif` in the current directory.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /project/opentaint.sarif /project
```

See [Docker](docker.md) for additional options and CI examples.

## Precompiled Binaries

Each release provides three archive variants:

| Variant | Contents | Use case |
|---------|----------|----------|
| **`opentaint-full`** | CLI, JARs, rules, Go server, JRE | Recommended for most users |
| **`opentaint`** | CLI, JARs, rules, Go server | Download the analyzer runtime on first use |
| **`opentaint-cli`** | CLI only | Download components on demand or run `opentaint pull` |

Download `opentaint-full` for your platform (recommended):

| Platform | Download |
|----------|----------|
| Linux x64 | [opentaint-full_linux_amd64.tar.gz](https://github.com/seqra/opentaint/releases/latest/download/opentaint-full_linux_amd64.tar.gz) |
| Linux ARM64 | [opentaint-full_linux_arm64.tar.gz](https://github.com/seqra/opentaint/releases/latest/download/opentaint-full_linux_arm64.tar.gz) |
| macOS x64 | [opentaint-full_darwin_amd64.tar.gz](https://github.com/seqra/opentaint/releases/latest/download/opentaint-full_darwin_amd64.tar.gz) |
| macOS ARM64 (Apple Silicon) | [opentaint-full_darwin_arm64.tar.gz](https://github.com/seqra/opentaint/releases/latest/download/opentaint-full_darwin_arm64.tar.gz) |
| Windows x64 | [opentaint-full_windows_amd64.zip](https://github.com/seqra/opentaint/releases/latest/download/opentaint-full_windows_amd64.zip) |
| Windows ARM64 | [opentaint-full_windows_arm64.zip](https://github.com/seqra/opentaint/releases/latest/download/opentaint-full_windows_arm64.zip) |

Extract the archive and add the directory containing `opentaint` to your `PATH`. Keep the bundled files alongside the executable.

## Updating

```bash
opentaint update
```

For package manager installations, `opentaint update` will show the appropriate command (e.g., `brew upgrade --cask opentaint` for Homebrew, or `npm install -g @seqra/opentaint@latest` for npm).

## Cleaning Up

By default, `opentaint prune` removes old component versions and cached project models.

```bash
opentaint prune              # Interactive confirmation
opentaint prune --dry-run    # See what would be deleted
opentaint prune --yes        # Skip confirmation
```

## Build from source on Linux and macOS

- **CLI** — Make and Go 1.25 or later
- **Local analyzer and autobuilder** — JDK 21

```bash
git clone https://github.com/seqra/opentaint.git
cd opentaint
make cli
./cli/bin/opentaint --version
```

The CLI downloads released components on demand. Use `make core` to build the analyzer and autobuilder locally. To build and install both JARs with the `opentaint-dev` command, use `make install`. This setup uses the released Go server.

```bash
make install PREFIX="$HOME/.local/opentaint-dev"
"$HOME/.local/opentaint-dev/bin/opentaint-dev" --version
```
