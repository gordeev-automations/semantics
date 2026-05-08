# Lean 3 → Lean 4 Migration Resources

## Main tool: mathport

[`leanprover-community/mathport`](https://github.com/leanprover-community/mathport) — the official porting
tool. Two modes:

- **binport** — translates Lean 3 `.lean` → Lean 4 `.olean` (binary output, no readable source)
- **synport** — best-effort translates Lean 3 `.lean` → Lean 4 `.lean` (readable code, requires manual fixing)

> **Warning:** Lean 3 is End-of-Life. The last compatible mathport version is the `v3-eol` tag.
> To port a project, pin mathlib4 to `v3-eol`, run mathport, then manually upgrade to a modern
> mathlib4 version.

### Running on a single file (oneshot mode)

Mathport supports a "oneshot" mode for porting individual files. A template is set up in the
`Oneshot/` directory of the mathport repo. See
[`Oneshot/README.md`](https://github.com/leanprover-community/mathport/blob/master/Oneshot/README.md).

### Running on a project other than mathlib

1. Clone mathport:
   ```
   git clone https://github.com/leanprover-community/mathport.git
   ```

2. In the mathport folder:
   ```
   lake exe cache get
   make build
   make source
   ./download-release.sh
   ```

3. Ensure your project uses the same Lean 3 version as the latest mathlib3.

4. In your project:
   - `leanproject mk-all`
   - In `leanpkg.path`, point to mathport's copy of mathlib3
   - `lean --make --recursive --ast --tlean src`

5. Edit `config-project.json` in mathport to point to your project's `src/`.

6. Run port:
   ```
   ./.lake/build/bin/mathport --make config-project.json Project::all
   ```

7. Outputs appear in `Outputs/src/project/`. Move them into a fresh Lean 4 project, update
   imports from `Mathbin.*` to `Mathlib.*`, and fix remaining errors.

## Reference guides for manual migration

- **[Lean 4 survival guide for Lean 3 users](https://github.com/leanprover-community/mathlib4/wiki/Lean-4-survival-guide-for-Lean-3-users)**
  — syntax changes, tactic changes, naming conventions, pitfalls, new features.

- **[Tactic translations Lean 3 → Lean 4](https://github.com/madvorak/lean3-tactic-lean4)**
  — quick lookup table for tactic renames (e.g. Lean 3 `refine` → Lean 4 `refine'`,
  `split` → `constructor`).

## Key syntax differences at a glance

| Lean 3              | Lean 4                                      |
|---------------------|---------------------------------------------|
| `λ x, f x`          | `fun x => f x` or `λ x => f x`              |
| `f $ x`             | `f <\| x` (old syntax still works)           |
| `(+)`, `(+ n)`      | `(· + ·)`, `(· + n)`                        |
| `{ ... }` (struct)  | `{ parent with field := val }`              |
| `end` after `match` | no `end` (whitespace-delimited)             |
| `tac1, tac2`        | `tac1; tac2`                                |
| `tac1; tac2`        | `tac1 <;> tac2`                             |
| `split`             | `constructor`                               |
| `refine`            | `refine'`                                   |
| `cases`             | `cases'`                                    |
| `induction`         | `induction'`                                |
| `open_locale foo`   | `open scoped Foo`                           |
| `@` (explicit)      | named arguments: `f (x := 3) a`             |
| `#check`            | `#check` (but now prints type + definition) |

## Cache

| Lean 3              | Lean 4                            |
|---------------------|-----------------------------------|
| `leanproject get-cache` | `lake exe cache get`           |

## Pitfalls

- Lean 4 is **whitespace-sensitive**: end multi-line blocks (e.g. `by`, `do`, `match`) by
  outdenting.
- Unrecognized names in types are treated as fresh variables (use `set_option autoImplicit false`
  to disable).
- All variables are automatically included in declarations (`include`/`omit` are removed).
  Use `clear` before `induction` if the context is cluttered.
- `_` vs `?_`: `_` is for implicit arguments (elaborator fills them), `?_` creates a new
  subgoal (can name it `?myName`).

## Summary

There is no one-click "convert my entire project" tool. mathport is a semi-automated tool that
requires setup and post-processing manual fixes. For small projects, manual rewrite using the
survival guide is often faster.
