# Spring Boot Endpoint Extraction

OpenTaint can associate a finding with the Spring controller that handles the request. Look in the SARIF result's `relatedLocations` for the controller method and HTTP route.

## Example

A finding whose code flow passes through this controller can include the route `GET /profile/display`.

```java
@GetMapping("/profile/display")
@ResponseBody
public String displayUserProfile(
        @RequestParam(defaultValue = "Welcome") String message) {
    return renderProfile(message);
}
```

The corresponding SARIF entry includes the controller's source location.

```json
{
 "relatedLocations": [
   {
     "logicalLocations": [
       {
         "name": "org.example.UserProfileController#displayUserProfile",
         "fullyQualifiedName": "GET /profile/display",
         "kind": "function"
       }
     ],
     "physicalLocation": {
       "artifactLocation": {
         "uri": "src/main/java/org/example/UserProfileController.java",
         "uriBaseId": "%SRCROOT%"
       },
       "region": {
         "startLine": 11
       }
     }
   }
 ]
}
```


- `name` — Controller class and method.
- `fullyQualifiedName` — Route and HTTP method, when available.
- `physicalLocation` — Source file and line in the controller.

## Controller detection rule

To find controller methods in your Spring application, save this rule as `controller.yaml` in the project root.

```yaml
rules:
 - id: controller
   languages:
     - java
   severity: INFO
   message: Spring controller method detected
   metadata:
     license: MIT
     short-description: Detects Spring controller methods
   patterns:
     - pattern: |
         @$ANNOTATION(...)
         $METHOD(...) {
           ...
         }
     - metavariable-pattern:
         metavariable: $ANNOTATION
         pattern-either:
         - pattern: RequestMapping
         - pattern: DeleteMapping
         - pattern: GetMapping
         - pattern: PatchMapping
         - pattern: PostMapping
         - pattern: PutMapping
```

Run the scan with `--severity note` to include the rule's `INFO` findings.

```bash
opentaint scan . --ruleset controller.yaml --severity note -o report.sarif
```
