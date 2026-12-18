# generate-poc — Go

Language reference for building and starting a Go app to reproduce against, keyed to the body's step.

## Workflow

### 1. Start the app

Build and start the app the way the project expects, then wait until the port is listening:

- from source — `go run ./cmd/<app>`, or `go run .` for a main package at the module root
- a built binary — `go build -o <app> ./cmd/<app>`, then run it
- a containerized app — `docker compose up`

Loopback bind (per the body's Constraints): a Go server takes its listen address from its own flag, environment variable, or config — set it to `127.0.0.1:<port>`, since a bare `:<port>` binds every interface. For a container, `docker run -p 127.0.0.1:8080:8080 …`, or a compose override on the port mapping.
