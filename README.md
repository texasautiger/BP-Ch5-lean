# Bohner–Peterson, Chapter 5: Linear Systems and Higher Order Equations — Lean 4 formalization

Lean 4 / Mathlib formalization of Chapter 5 of

> M. Bohner, A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
> Birkhäuser, Boston, 2001.

It builds on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales)
(Chapters 1–2), [`BP-Ch3-lean`](https://github.com/texasautiger/BP-Ch3-lean) (Chapter 3) and
[`BP-Ch4-lean`](https://github.com/texasautiger/BP-Ch4-lean) (Chapter 4).

| File | Book | Contents |
| --- | --- | --- |
| `BPCh5/System/IntSol.lean` | §5.1 | Auxiliary: `y^Δ = A(t) y + f(t)` in a normed space, integral form, uniqueness |
| `BPCh5/System/Picard.lean` | §5.1 | Auxiliary: Picard iteration, forward existence |
| `BPCh5/System/Existence.lean` | §5.1 | Auxiliary: existence and uniqueness on all of `T` |
| `BPCh5/System/Transition.lean` | §5.1 | Auxiliary: forward transition operator `Φ_A(t, τ)` without regressivity, cocycle property, scalar and constant systems, similar and block-diagonal systems |
| `BPCh5/System/ScalarVoC.lean` | §5.1 | Auxiliary: variation of constants for `y^Δ = λ y + g` without regressivity, decay estimates |
| `BPCh5/Matrix/Spectrum.lean` | | Auxiliary: continuity of the spectrum of complex matrices (Mathlib candidates) |
| `BPCh5/Matrix/Calculus.lean` | §5.1 | Definition 5.1, Theorems 5.2, 5.3, Exercises 5.4, 5.16 |
| `BPCh5/Matrix/Regressive.lean` | §5.1 | Definitions 5.5, 5.10, 5.14, Exercises 5.6, 5.7 (`2 × 2`), 5.11, 5.13, 5.15, 5.17, Lemma 5.12 |
| `BPCh5/Matrix/Systems.lean` | §5.1 | Theorem 5.8 (existence and uniqueness), the matrix equation (5.3) |
| `BPCh5/Matrix/Exponential.lean` | §5.1 | Definition 5.18, Theorems 5.21, 5.23–5.25, 5.27, Corollary 5.26, Exercise 5.22 |
| `BPCh5/Matrix/Liouville.lean` | §5.1 | Theorem 5.28 (Liouville's formula) |
| `BPCh5/Matrix/LiouvilleN.lean` | §5.1 | Exercise 5.29 (Liouville's formula for `n × n` matrices) |
| `BPCh5/Matrix/RegressiveExamples.lean` | §5.1 | Exercise 5.7 (`n × n`), Examples 5.9, 5.19, Exercise 5.20 |
| `BPCh5/ConstantCoeff.lean` | §5.2 | Theorems 5.30, 5.32, 5.35 (Putzer algorithm) |
| `BPCh5/ConstantCoeffExamples.lean` | §5.2 | Examples 5.31, 5.33, 5.36, Exercises 5.34, 5.37 (also on `ℝ` and `ℤ`) |
| `BPCh5/SelfAdjoint/Basic.lean` | §5.3 | Definitions 5.38, 5.39, the system (5.18), existence and uniqueness |
| `BPCh5/SelfAdjoint/Wronskian.lean` | §5.3 | Definitions 5.40, 5.43, Theorems 5.41, 5.44, Corollary 5.42, Exercise 5.45, Lemmas 5.47, 5.48 |
| `BPCh5/SelfAdjoint/Riccati.lean` | §5.3 | Theorems 5.49, 5.50 (Riccati equation) |
| `BPCh5/SelfAdjoint/Picone.lean` | §5.3 | Theorem 5.51 (Picone's identity), Lemma 5.53 (pointwise) |
| `BPCh5/SelfAdjoint/Functional.lean` | §5.3 | Definition 5.52 (quadratic functional), Picone's identity integrated |
| `BPCh5/SelfAdjoint/FocalPoints.lean` | §5.3 | Definition 5.54, Theorem 5.55 |
| `BPCh5/SelfAdjoint/Jacobi.lean` | §5.3 | Definition 5.56, Lemma 5.53, Theorem 5.57 (Jacobi's condition), Legendre's condition |
| `BPCh5/SelfAdjoint/Sturm.lean` | §5.3 | Definition 5.58, Theorems 5.59, 5.60 (Sturm's theorems) |
| `BPCh5/Matrix/Eigenvalues.lean` | §5.3 | `λ_max`, `λ_min`, Rayleigh bounds, Exercise 5.62 (Weyl's inequalities, extreme cases) |
| `BPCh5/Matrix/Weyl.lean` | §5.3 | Weyl's inequality (5.25) for every eigenvalue, and `λ_{i+j}(A + B) ≤ λ_i(A) + λ_j(B)` |
| `BPCh5/SelfAdjoint/Oscillation.lean` | §5.3 | Definition 5.61, Theorems 5.63, 5.66, 5.71, Example 5.64, Exercise 5.67, Corollaries 5.65, 5.68–5.70 |
| `BPCh5/Asymptotic/IntegralIci.lean` | §5.4 | Auxiliary: `Δ`-integrals over `[t, ∞)` |
| `BPCh5/Asymptotic/Dichotomy.lean` | §5.4 | Lemma 5.72, Theorem 5.73 (bounded solutions of perturbed systems), Remark 5.74 |
| `BPCh5/Asymptotic/Levinson.lean` | §5.4 | Exercise 5.75, Theorem 5.76 (Levinson's perturbation lemma), Remarks 5.77, 5.78 |
| `BPCh5/Asymptotic/Transform.lean` | §5.4 | Lemma 5.79, Theorems 5.80, 5.81, 5.83 (preliminary transformations; Hölder estimates) |
| `BPCh5/Asymptotic/HartmanWintner.lean` | §5.4 | Theorem 5.83 with the explicit `Q` (product rule, (5.74), `Q → 0`) |
| `BPCh5/Asymptotic/DichotomyExamples.lean` | §5.4 | Examples 5.85, 5.86 (sufficient conditions for the dichotomy condition) |
| `BPCh5/Asymptotic/QDifference.lean` | §5.4 | Example 5.87 (Jacobi's `q`-difference equation) |
| `BPCh5/Higher/Basic.lean` | §5.5 | Lemma 5.88, Definition 5.89, Corollary 5.90, Theorems 5.91, 5.97, 5.99 |
| `BPCh5/Higher/Wronskian.lean` | §5.5 | Definitions 5.100, 5.104, Theorems 5.101, 5.103, 5.105, 5.108, 5.109, Corollaries 5.107, 5.110, 5.111 |
| `BPCh5/Higher/DetExamples.lean` | §5.5 | Exercise 5.106 (derivatives of determinants) |
| `BPCh5/Higher/Cauchy.lean` | §5.5 | Theorem 5.95, Definition 5.114 (Cauchy function), Theorems 5.116, 5.119 (variation of constants) |
| `BPCh5/Higher/GeneralizedZeros.lean` | §5.5 | Definition 5.121, Lemma 5.122, Exercise 5.123 |
| `BPCh5/Higher/Leading.lean` | §5.5 | Definition 5.94, Theorem 5.95 with a leading coefficient, Corollary 5.96 |
| `BPCh5/Higher/Examples.lean` | §5.5 | Example 5.92, Exercises 5.93, 5.113 |
| `BPCh5/Higher/Exercises.lean` | §5.5 | Exercise 5.102, Example 5.115, Exercises 5.118, 5.120 |
| `BPCh5/Higher/AbelExamples.lean` | §5.5 | Exercise 5.112 (Abel's formula on `ℝ` and `ℤ`) |
| `BPCh5/Higher/Rolle.lean` | §5.5 | Lemma 5.124 (one direction), Remark 5.126 (counting GZs), Theorem 5.127 (Rolle's theorem) |
| `BPCh5/Higher/RolleLemma.lean` | §5.5 | Lemma 5.124 (both directions and the product formula) |

**Status:** every result of Chapter 5 is written in Lean and proved; there is no `sorry`, and every
theorem uses only the standard axioms, including all the examples and exercises of the chapter.
Departures from the printed text are listed in [`FORMALIZATION_NOTES.md`](FORMALIZATION_NOTES.md).

## Submission

[`submission/papers-entry.yml`](submission/papers-entry.yml) is the draft entry for the
TimeScales project registry (`AFTS-2026-004`).

## Build

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

Lean code: Apache-2.0. Blueprint prose: CC-BY-4.0.
