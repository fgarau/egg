# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

Egg is a module-based Smalltalk-80 derived environment that runs on multiple platforms (Pharo, JavaScript, C++). Each module has its own namespace (no global Smalltalk dictionary), and modules are distributed as image segments for fast loading without compilation.

## Bootstrap Chain

The central development workflow is a bootstrap pipeline:

1. **Smalltalk sources** (Tonel format in `modules/`) are the canonical source of truth
2. **Pharo** hosts a virtual Egg image as objects, enabling source-level debugging and bootstrapping
3. **EggBuilder** in Pharo generates **image segments** (`.json` for JS, `.ems` for C++) from the virtual image
4. **Target VMs** (JS, C++) load these segments to run Egg code

Pharo is the development platform — all other runtimes depend on it to generate their image segments.

## Source Format

All Smalltalk code uses **Tonel format** (one `.st` file per class):

```smalltalk
Class {
    #name : #ClassName,
    #superclass : #SuperclassName,
    #instVars : [ 'ivar1', 'ivar2' ],
    #category : #ModuleName
}

{ #category : #accessing }
ClassName >> methodName [
    "method body"
]

{ #category : #accessing }
ClassName class >> classMethodName [
    "class-side method body"
]
```

Module metadata is in `package.st` files declaring `#name`, `#requires`, and `#classes`.

## Architecture

### Modules (`modules/`)

20 modules including: **Kernel** (core classes), **Compiler** (parser + compiler), **LMR** (Live Metacircular Runtime — a full VM in Smalltalk with JIT, GC, and assembler backends for x86-64 and RISC-V), **SUnit** (testing), **ImageSegmentBuilder**, **CodeSpecs**, **PetitParser**, **STON**, **Tonel**, **JSON**, **HTTP**, **FFI**, **Filesystem**, **Webside**, **Examples**.

### Pharo Runtime (`runtime/pharo/`)

- **Powerlang-Core/** — Bootstrap infrastructure: `EggBootstrapImage`, `EggBuilder`, mirror classes, object format handling
- **Powerlang-SCompiler/** — Compiler integration: bindings, scopes, treecode encoder, message inlining
- **Powerlang-Tests/** — SUnit tests for bootstrapping and runtime (main test suite)
- **PowerlangJS-Core/** — `JSTranspiler` that auto-generates the JS interpreter from Smalltalk
- **OCompiler-Core/** — Optimizing compiler with SSA, register allocation, native codegen
- **BaselineOfPowerlang/** — Metacello baseline (groups: `base`, `devel`, `powerlangjs`, `ocompiler`)

### JavaScript Runtime (`runtime/js/`)

The JS interpreter is **auto-generated** from Smalltalk via `JSTranspiler` — do not edit files in `interpreter/` directly. Loads `.json` image segments. Entry point: `Egg.js`.

### C++ Runtime (`runtime/cpp/`)

Native VM using C++20, built with Conan + CMake. Loads `.ems` image segments. Dependencies: libffi, cxxopts.

## Development Commands

### Build & Test

```bash
make pharo                    # Bootstrap Pharo image (creates runtime/pharo/egg.image)
make js                       # Build JS runtime (requires Pharo)
make cpp                      # Build C++ runtime (requires Conan + CMake)
make test                     # Run SUnit tests (builds Pharo first if needed)
```

### Pharo Development

```bash
cd runtime/pharo
make all                      # Download Pharo VM + create egg.image
./pharo-ui egg.image          # Open GUI for development
make test                     # Run tests locally
make core-js-segments         # Generate .json segments for JS
make core-native-segments     # Generate .ems segments for C++
make webside                  # Start Webside IDE on port 9002
```

### JS/C++ Development

```bash
cd runtime/js && make all              # Build JS interpreter + segments
cd runtime/cpp && make all             # Build C++ VM
cd runtime/cpp && make core-segments   # Generate .ems segments
```

## CI

GitHub Actions runs on macOS, Windows, and Ubuntu: builds Pharo, builds C++ (with Conan), runs SUnit tests, and publishes JUnit XML reports.

## Commit Message Convention

Prefix with area tag. Common tags from recent history: `kernel`, `vm-pharo`, `vm-cpp`, `compiler`, `bootstrap`, `js`, `SUnit`, `webside`, `http-cpp`.

```
[tag] short description

Examples:
[kernel] fix method lookup for proxies
[vm-pharo] implement ensure support
[vm-cpp] add float primitives
```

## Code Style

See CONTRIBUTING.md. Key rules:
- **Short names**: Single-word temps named by usage (`done` not `tasksThatHaveBeenDone`)
- **No comments**: Except public API headers. Refactor instead of commenting
- **No nested loops**: Factor into separate methods
- **No keyword-in-keyword**: Use temps instead of `self foo: (self bar: x)`
- **All code autoformatted**
- **Simplicity over performance**: Let the runtime optimize
