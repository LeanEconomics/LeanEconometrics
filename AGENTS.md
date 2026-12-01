# Working on LeanEconometrics

This repository formalizes Hayashi, *Econometrics* (2000), and Hansen, *Econometrics* (2022),
chapter by chapter, on top of shared foundation projects. The plan, the settled decisions and the
deferred material are in [PROPOSAL-Econometrics.md](PROPOSAL-Econometrics.md). Keep status claims
tied to the actual statements and completed verification, not declaration counts alone.

## Project structure and environment

- Each `Foundations/<Project>`, `Hayashi/<Project>` and `Hansen/<Project>` directory is an
  independent Lake project. Lean libraries are `EMF<Project>`, `HAY<Project>` and `HAN<Project>`;
  namespaces are `Econometrics.<Project>`, `Hayashi.<Project>` and `Hansen.<Project>`. Run Lake
  from the project directory. There is no root Lake package.
- Keep Lean `leanprover/lean4:v4.34.0` and Mathlib `v4.34.0` (resolved revision
  `5ed2965256430c3649e86755f9576b54eca72435`) and the committed transitive dependency revisions.
- Depend, do not copy. Projects in this repository are path requires. Material from
  LeanEconomics/DynamicProgramming is a git require of that repository, pinned at the revision in
  [PROVENANCE.md](PROVENANCE.md), with `subDir` naming the project. Do not move the pin without
  moving it in every project.
- Preserve the configured standard Mathlib linters, explicit implicit-variable settings and
  `maxSynthPendingDepth`. Do not put local toolchain, cache, PDF or machine-specific paths into
  project configuration.

## Mathematical work

- Read the source statement, proof, examples and exercises before implementing them. Hayashi's
  formulas are read from the printed page, not from extracted text. Record printed pages and
  result numbers in docstrings and in `docs/source-map.md`.
- Preserve the book's domains, quantifiers and endpoints. A theorem with the desired conclusion
  as an assumption does not complete the source result; a finite special case does not complete
  an infinite-domain statement.
- No Prop-valued hypothesis structure (an "Assumption" bundle) without a proved concrete instance.
- If the printed claim is false or ambiguous, record it in `docs/corrections.md` and prove the
  corrected statement, with a Lean counterexample where the printed one is false. Do not silently
  strengthen assumptions and report the unqualified claim as complete.
- When a result is shared by both books, prove it once in the more general setting (Hayashi's
  ergodic stationary martingale-difference setting covers Hansen's iid one) and state the other
  book's version as a corollary that cites the proof.
- Search the pinned Mathlib and the DynamicProgramming dependency first, and check the actual
  hypotheses and API names.
- No `sorry`, `admit` or new axioms. `scripts/verify.py` must pass before a project is committed.

## Documentation per project

`README.md` (library map), `docs/source-map.md` (every formalised result with its Lean name, every
other numbered result with a reason), `docs/corrections.md`, `proof-manifest.json` (modules and
theorem counts), `CONTRIBUTING.md`, `THIRD_PARTY_NOTICES.md`, and a row in the root README and a
line in the CI matrix.
