# Installation

## Prerequisites

- **Java and Kotlin** — Use the JDK and Maven or Gradle setup your project needs to build.
- **Go** — The project must build locally with Go 1.25 or later. Make sure `go` is on `PATH`.

The [Docker image](docker.md) includes both toolchains.

## Homebrew (Linux/macOS)

```bash
brew install --cask seqra/tap/opentaint
```

## npm

With Node.js installed, run a scan directly with `npx`.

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

The scripts install the latest stable release by default. To pin a version, pass an exact release (`v0.5.0`), a minor line (`v0.5`), or a major line (`v0`). The leading `v` is optional.

### Linux and macOS

```bash
curl -fsSL https://opentaint.org/install.sh | bash
```

For a specific version, use `curl -fsSL https://opentaint.org/install.sh | bash -s -- v0.5.0`.

### Windows PowerShell

```powershell
irm https://opentaint.org/install.ps1 | iex
```

To install a specific version, pass `-Version`.

```powershell
& ([scriptblock]::Create((irm https://opentaint.org/install.ps1))) -Version v0.5.0
```

### Windows CMD

Download both files to the same directory. The CMD script calls the PowerShell installer.

```cmd
curl -fsSLO https://opentaint.org/install.cmd
curl -fsSLO https://opentaint.org/install.ps1
install.cmd
```

For a specific version, run `install.cmd v0.5.0`.

### Environment variables

| Variable | Effect |
|---|---|
| `OPENTAINT_REPOSITORY` | Override `seqra/opentaint` (for forks or mirrors) |
| `OPENTAINT_INSTALL_DIR` | Override the install destination |
| `OPENTAINT_FORCE` | Set to `1` to install side-by-side with an existing Homebrew install |

## Docker

Run a scan from the project root and save `results.sarif` in the current directory.

```bash
docker run --rm -v "$PWD:/project" ghcr.io/seqra/opentaint:latest \
  opentaint scan --output /project/results.sarif /project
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

Replace `opentaint-full` with `opentaint` or `opentaint-cli` in the URLs above for other variants.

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

## Build from Source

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
