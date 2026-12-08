# Formalized Numerical Analysis

Machine-checked results in numerical analysis using Lean 4 and Mathlib, developed through a problem-driven learning and research workflow. The long-term focus is discrete estimates, iterative methods, and mathematical foundations of numerical PDEs.

## P1 — Discrete Grönwall inequality

For a real sequence satisfying

$$u_{n+1}\le (1+\lambda)u_n+c,\qquad \lambda,c\ge 0,$$

the formal library proves the finite-sum bound

$$u_n\le (1+\lambda)^n u_0+c\sum_{k=0}^{n-1}(1+\lambda)^k.$$

It also proves the linear estimate for $\lambda=0$ and the relaxed closed-form bound for $\lambda>0$:

$$u_n\le (1+\lambda)^n(u_0+c/\lambda).$$

The completed practice file additionally proves a more general recurrence estimate for any $q\ge 0$ and any real $c$:

$$u_{n+1}\le qu_n+c\quad\Longrightarrow\quad u_n\le q^n u_0+c\sum_{k=0}^{n-1}q^k.$$

See [P1/README.md](P1/README.md) for the proof outline and verification record.

## Repository structure

| Path | Purpose |
| --- | --- |
| `P1.lean` | Root library module |
| `P1/DiscreteGronwall.lean` | Formal library: four public theorems and two private auxiliary lemmas |
| `P1/Practice.lean` | Completed guided exercises and the general recurrence extension |
| `lean-toolchain` | Pinned Lean toolchain |
| `lakefile.toml`, `lake-manifest.json` | Pinned Lake configuration and dependency revisions |

P1 is the only released phase. Later research topics are not represented as completed results.

## Reproduce

Install [Elan](https://github.com/leanprover/elan) and Git, then:

```sh
git clone https://github.com/klw15/formalized-numerical-analysis.git
cd formalized-numerical-analysis
lean --version
lake --version
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Interval
lake build
lake env lean P1/Practice.lean
```

The pinned environment is Lean 4.36.0, Mathlib v4.36.0 and Lake 5.0.0. The manifest locks nine packages. Keep the manifest and toolchain unchanged when reproducing this release. Download only the required Mathlib cache modules; a bare cache-get command can download a much larger cache. Workstation-specific cache and proxy configuration is maintained separately in the local research workspace.

## Verification and learning scope

- The formal P1 library was built and audited on 2026-12-05.
- On 2026-12-08, the completed 201-line practice file compiled with exit code 0, without errors or warnings. Five principal practice theorems were audited: the only reported axioms were `propext`, `Classical.choice`, and `Quot.sound`.
- The formal library was developed with AI assistance. The practice file records guided learning, followed by a mostly self-constructed generalization with targeted help on the last algebraic step. It does not claim fully unaided formalization or novel mathematical results.

## License

The repository's original material is licensed under the [MIT License](LICENSE). External dependencies retain their own licenses.
