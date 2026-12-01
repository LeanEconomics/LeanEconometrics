# Econometrics in Lean

Checked econometric theory, following Fumio Hayashi, *Econometrics* (Princeton University Press,
2000), and Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022). Each folder is an
independent Lean/Mathlib project for one chapter, with precise statements, a source map to the
book's results and pages, and reproducible proof checks. Shared probability and matrix
infrastructure that both books use lives under `Foundations/`, Hayashi under `Hayashi/`, and
Hansen under `Hansen/`. Where the books state the same result, it is proved once, in the more
general setting, and the other book's statement is a corollary that points to it.

The plan, scope and conventions are in [PROPOSAL-Econometrics.md](PROPOSAL-Econometrics.md).
Projects depend on Mathlib `v4.34.0` and, where they reuse probability or estimation results, on
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming) at a
pinned revision (see [PROVENANCE.md](PROVENANCE.md)).

## Foundations

| Project | Content | Checked results | Start here |
| --- | --- | --- | --- |

## Hayashi

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |

## Hansen

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |

## Checking a project

From a project folder, with [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
python scripts/verify.py
```

`verify.py` builds the library, freshly re-elaborates every contributed theorem, and checks that
each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The same check runs
in CI for every project.

## License

Apache License 2.0; see [LICENSE](LICENSE). Nothing from either book is reproduced: statements are
the authors' results restated in Lean, cited by printed page and number.
