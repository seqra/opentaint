# Built-in Go models

Each child directory is one Go model module. The analyzer loads these modules by default.

Use one module for each dependency version line. This rule prevents dependency version
conflicts between models. The model module name must be `opentaint`. Put each model package
under the exact import path of the target package.

The `modelcontextprotocol-go-sdk-v1` module models server callbacks in MCP Go SDK 1.7.0.
It calls tool, prompt, resource, middleware, server option, and HTTP server factory handlers.
These calls let data flow analysis enter handlers that the SDK stores for a later request.
`opentaintMCPIncoming[T]()` supplies the zero value of `T` for requests and generic tool
inputs. A separate rule in the model tests marks the return value as external input.

The MCP model imports the target SDK. It uses target types in function signatures. It has
one local partial `Server` type because Go requires a local receiver type for a method
declaration. The model does not declare target fields or other target structs.

The Go model handles server setup and invokes callbacks. The
[MCP pass-through rules](../config/github.com.modelcontextprotocol.go-sdk.mcp.yaml)
copy the first argument to the result of `ResourceNotFoundError` and `URLElicitationRequiredError`.
