# Formalization notes

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 5.
Each entry names the Lean declaration that carries the decision. These notes will feed the
`notes` field of the AFTS entry.

The scaffold was written from a text extract of the book in which many displayed formulas are
lost or garbled; reconstructed formulas should be compared with the printed page.

So far this covers Sections 5.1, 5.2 and 5.3 (through Theorem 5.71). Section 5.4 (asymptotic
behavior) and Section 5.5 (higher order linear equations) will follow.

## Setting

1. **Scalars.** Matrices have entries in any `RCLike` field `𝕂` (`ℝ` or `ℂ`); `A*` is the
   conjugate transpose `Aᴴ`. Chapter 3 used `ℂ` and Chapter 4 used `ℝ`; Chapter 5 needs both
   (complex eigenvalues in §5.2, real systems in Theorem 5.32).

2. **Matrix derivatives (Definition 5.1).** `BPCh5.HasMDerivAt` is the entrywise
   `Δ`-derivative, so it does not depend on a choice of matrix norm. `BPCh5.hasMDerivAt_iff`
   identifies it with the `Δ`-derivative of `TimeScales` for the entrywise sup norm
   (`open scoped Matrix.Norms.Elementwise`), which is used wherever integrals of matrix-valued
   functions appear.

3. **Theorem 5.8** (`BPCh5.existsUnique_vSolution`, `BPCh5.existsUnique_mSolution`). The book
   cites Theorem 8.20. It is proved here directly, as in Chapter 4, for `y^Δ = A(t) y + f(t)`
   with values in a finite-dimensional normed space `E` and `A(t)` a continuous linear operator
   with `I + μ(t) A(t)` injective on `T^κ` (`BPCh5.existsUnique_isSolution`): forward and
   backward uniqueness by local estimates and induction on `T`, forward existence by Picard
   iteration with the weight `e_{2K}(t, a)`, backward existence by linear algebra (an injective
   linear map of a finite-dimensional space is onto), then gluing. The vector and matrix
   equations are the cases `E = n → 𝕂` and `E = Matrix n m 𝕂`.

4. **Initial points.** Solutions are required to satisfy the equation on `T^κ` and the
   initial point may be any `t₀ ∈ T` (Chapter 4 needed `t₀ ∈ T^κ` because the second order
   equation has a derivative condition at `t₀`; Theorem 5.8 does not).

## Section 5.1

5. **Theorem 5.3 (iv), (v)** (`BPCh5.HasMDerivAt.inv`, `.inv'`, `.mul_inv`, `.mul_inv'`).
   The book states these "if `A A^σ` is invertible" and treats differentiability of `A⁻¹` as
   given. We prove it from `A⁻¹ = (det A)⁻¹ adj A` (entries of `adj A` and `det A` are
   polynomials in the entries of `A`), and derive the formulas from the product rule and
   uniqueness of the `Δ`-derivative, so they are stated at points of `T^κ`.

6. **Exercise 5.7** is formalized for `2 × 2` matrices (`BPCh5.isMRegressive_fin_two_iff`) and
   for `n × n` matrices (`BPCh5.isMRegressive_iff_liouvilleCoeff`, note 82).

7. **`A ⊖ B` (Exercise 5.15).** `A ⊖ B = (A - B)(I + μB)⁻¹` needs `I + μ(t) B(t)` invertible
   (`BPCh5.mCircleSub_eq`); this holds on `T^κ` for regressive `B` and wherever `μ(t) = 0`.
   We also prove `⊖(A ⊕ B) = (⊖B) ⊕ (⊖A)` (`BPCh5.mCircleMinus_mCirclePlus`); the order
   matters because `⊕` is not commutative for matrices.

8. **Exercise 5.17 (iii) is false as printed.** The book asks to show `A* ⊕ B* = (A ⊕ B)*`.
   Since `(A ⊕ B)* = A* + B* + μ B* A*`, the correct identity is `A* ⊕ B* = (B ⊕ A)*`
   (`BPCh5.mCirclePlus_conjTranspose`). Counterexample to the printed version: `T = ℤ`,
   `A = E₁₂`, `B = E₂₁` (constant), where `A* B* = E₂₂` but `B* A* = E₁₁`. Parts (i) and (ii)
   are `BPCh5.IsMRegressive.conjTranspose` and `BPCh5.mCircleMinus_conjTranspose`.

9. **Definition 5.18** (`BPCh5.mExp`). `e_A(t, s)` is the solution of `Y^Δ = A(t) Y`,
   `Y(s) = I` chosen by `Classical.choose`, and `0` if no solution exists; all theorems assume
   `A` regressive and `s ∈ T`, where it is the unique solution.

10. **Invertibility of `e_A`** (`BPCh5.isUnit_mExp`). The proof of Theorem 5.21 (iii) in the
    book uses that `e_A(t, s)` is invertible without proving it. We prove (v) first, by
    uniqueness at `s`, and get `e_A(t, s) e_A(s, t) = I` from it; (iii) and (iv) then follow.

11. **Theorem 5.24 and Theorem 5.27** are split into existence (the formula solves the
    problem) and uniqueness (every solution is given by the formula). For Theorem 5.27 the
    adjoint equation `x^Δ = -A*(t) x^σ + f(t)` is rewritten pointwise as
    `x^Δ = (⊖A*)(t) x + (I + μ A*)⁻¹ f(t)` (`BPCh5.isAdjSolution_iff`), and the integral in
    (5.9) is matched to (5.6) by `e_{⊖A*}(t, σ(τ)) (I + μ(τ) A*(τ))⁻¹ = e_{⊖A*}(t, τ)`
    (`BPCh5.adjointVOC_eq`).

12. **Theorem 5.28 (Liouville's formula)** is formalized for `2 × 2` matrices, as stated in
    the book, in a complex version (`BPCh5.liouville`, using `TimeScale.deltaExp`) and a real
    version (`BPCh5.liouville_real`, using `TimeScale.deltaExpReal`). Exercise 5.29 (the
    `n × n` case) is note 81.

## Section 5.2

13. **Theorem 5.30** (`BPCh5.eigen_isVSolution`) is stated for complex matrices, with the
    regressivity of the eigenvalue `λ₀` proved from that of `A` (`BPCh5.isRegressive_of_eigen`,
    via Exercise 5.6).

14. **Theorem 5.32** (`BPCh5.IsVSolution.re`, `.im`) is stated for homogeneous systems
    `x^Δ = A(t) x` with `A` real and `x` complex, as in the book.

15. **Theorem 5.35 (Putzer)** (`BPCh5.putzer`). The eigenvalues are given as `l : Fin n → ℂ`
    with `charpoly A = ∏ (X - lᵢ)`, and indices start at `0`: `P₀ = I`,
    `P_{k+1} = (A - l_k I) P_k` (`BPCh5.putzerP`), and `e_A(t, t₀) = ∑ᵢ rᵢ(t) Pᵢ`. That
    `P_n = 0` is the Cayley–Hamilton theorem (`BPCh5.putzerP_N`). We also prove that the
    initial value problem (5.15) for `r` has a solution (`BPCh5.exists_putzer_r`): its
    coefficient matrix is lower triangular, so it is regressive when the `lᵢ` are.

16. **Examples and exercises of §5.1–5.2.** Examples 5.9, 5.19 and Exercise 5.20 are note 82;
    Examples 5.31, 5.33, 5.36 and Exercises 5.34, 5.37 are note 83.

## Section 5.3 (through Theorem 5.50)

17. **Standing hypotheses** (`BPCh5.SAHyp`). `P` and `Q` are rd-continuous and Hermitian on `T`,
    `P(t)` is invertible on `T`, and `P⁻¹` is rd-continuous. The book leaves the last condition
    implicit; it is needed for the matrix `S` of (5.18) to be rd-continuous (as in Chapter 4,
    note 28). Solutions may be `n × m`-matrix-valued for any `m` (`m = 1` is the vector
    equation).

18. **Definition 5.38** (`BPCh5.IsInMD`, `BPCh5.IsSASolution`). As in Chapter 4, `𝔻` asks that
    the quasi-derivative `P X^Δ` be continuous on `T^κ`, and that `(P X^Δ)^Δ` exist on `T^{κ²}`
    and agree there with an rd-continuous function. `X^Δ` is the entrywise derivative
    `BPCh5.mDeriv`, with junk value `0` where it does not exist.

19. **The system (5.18) and existence and uniqueness** (`BPCh5.isSASolution_of_isMSolution`,
    `BPCh5.IsSASolution.isMSolution_lift`, `BPCh5.existsUnique_isSASolution`). The book states
    the equivalence of (5.17) and (5.18) without proof and uses it implicitly for initial value
    problems. We prove that `S` is regressive (`det(I + μS) = 1`, `BPCh5.det_one_add_smul_saSystem`),
    that the first block row of a solution of (5.18) solves (5.17), and conversely that a solution
    of (5.17) gives a solution of (5.18) after redefining `P X^Δ` at a left-scattered maximum of
    `T` (`BPCh5.liftY`), where `X^Δ` is not determined. Initial conditions are given at
    `a ∈ T^κ`.

20. **Definition 5.39** (`BPCh5.principalSol`, `BPCh5.associatedSol`). Chosen by
    `Classical.choose`, as for `e_A` (note 9).

21. **Theorem 5.44** (`BPCh5.isPrepared_tfae`) assumes `T^κ ≠ ∅` for (ii) ⇒ (iii). The direction
    (iii) ⇒ (i) is `BPCh5.isPrepared_of_isHermitian` and needs no extra hypothesis.

22. **Exercise 5.45** (`BPCh5.IsPrepared.smul`). We also prove that `X C` is a (prepared)
    solution for every constant matrix `C` (`BPCh5.IsSASolution.mul_const`,
    `BPCh5.IsPrepared.mul_const`). Exercise 5.46 is not formalized.

23. **Lemma 5.48** (`BPCh5.posDef_tfae`). "`> 0`" is Mathlib's `Matrix.PosDef`, which includes
    being Hermitian. With this reading the lemma holds for every `X`, prepared or not, so the
    hypothesis is dropped. In (i) ⇒ (iii) the invertibility of `X(σ(t))`, needed for
    `X⁻¹(σ(t))` to make sense, follows from (i).

24. **Riccati solutions** (`BPCh5.IsRiccatiSol`). The book does not spell out what a solution of
    (5.21) on `T^κ` is. We ask: `Z(t)` Hermitian and `P(t) + μ(t) Z(t)` invertible for
    `t ∈ T^κ` (the latter is needed for (5.21) to make sense), `Z` continuous on `T^κ`, and
    `Z^Δ` exists and `RZ = 0` on `T^{κ²}`.

25. **Theorem 5.49** (`BPCh5.IsPrepared.isRiccatiSol`, `BPCh5.exists_isPrepared_of_isRiccatiSol`).
    The first part only needs `X(t)` and `X(σ(t))` invertible for `t ∈ T^κ`. In the converse,
    `X = e_{P⁻¹Z}(·, t₀)` is defined on all of `T`, so no extension step is needed. It is
    prepared because `X* P X^Δ = X* Z X` is Hermitian at every point of `T^κ`. The key step
    `(P X^Δ)^Δ = -Q X^σ` uses `(P + μZ) P⁻¹ Z X = Z X^σ`.

26. **Theorem 5.50** (`BPCh5.exists_isPrepared_posDef_iff`) follows from (5.23)
    `P + μ P X^Δ X⁻¹ = P X^σ X⁻¹` (`BPCh5.IsInMD.add_smul_quasi_mul_inv`) and Lemma 5.48.

## Section 5.3 (Theorem 5.51 and Lemma 5.53)

27. **Theorem 5.51 (Picone's identity)** (`BPCh5.picone`). The book takes `α ∈ ℝⁿ`, `u : T → ℝⁿ`
    and the term `2 α* X⁻¹ u`. Over `𝕂 = ℂ` this term must be `α* X⁻¹ u + u* (X⁻¹)* α` (twice the
    real part), which is what we use; for real data the two agree. The identity holds for
    `n × m`-matrix-valued `u` and `α`. It is stated at `t ∈ T^{κ²}` (the book says `T^κ`), since
    `Z^Δ` needs `(P X^Δ)^Δ`, and it only uses that `X` is prepared, `Y ∈ 𝔻`, `W(X, Y)(t) = I`
    and `X(t)`, `X(σ(t))` are invertible (the book assumes normalized conjoined bases with `X`
    invertible on `T^κ`). The proof is organized around `D = (P + μZ)⁻¹` (by (5.23)) and the
    identity `P u^Δ - Z u = (P + μZ) u^Δ - Z u^σ` (`BPCh5.picone_alg`), instead of the book's
    term-by-term computation.

28. **Lemma 5.53** is formalized in pointwise form,
    `(u* P u^Δ)^Δ = (u^Δ)* P u^Δ - (u^σ)* Q u^σ` on `T^{κ²}`
    (`BPCh5.IsSASolution.hasMDerivAt_conjTranspose_mul_quasi`). The integral form is
    `BPCh5.deltaIntegral_quad_solution` (note 31).

## Section 5.3 (Definition 5.52 through Theorem 5.60)

29. **Definition 5.52** (`BPCh5.IsPiecewiseC1rdM`, `BPCh5.IsAdmissibleM`, `BPCh5.quadFunctionalM`,
    `BPCh5.IsPosDefFunctional`). As in Chapter 4, `u ∈ C¹_prd` means: there is a partition
    `a = τ₀ ≤ … ≤ τ_N = c` of points of `T` and `C¹_rd` functions `vᵢ` with `u = vᵢ` on
    `[τᵢ, τᵢ₊₁]`; the function `u'` that enters `ℱ` is a chosen derivative with `u' = vᵢ^Δ` on
    `[τᵢ, τᵢ₊₁)`. The integrand is the real part of the `1 × 1` matrix
    `(u^Δ)* P u^Δ - (u^σ)* Q u^σ` (for Hermitian `P`, `Q` it is already real).
    "`ℱ > 0`" is stated as `ℱ(u) ≥ 0` for admissible `u`, with equality only if `u = 0` on
    `[a, b]`; this is equivalent to the book's `ℱ(u) > 0` for `u ≠ 0`.

30. **Picone's identity, integrated** (`BPCh5.picone_integral`, `BPCh5.picone_rem_zero`). For
    `u ∈ C¹_prd([c, e])` with `X` invertible on `[c, e]`,
    `ℱ_c^e(u) = G(e) - G(c) + ∫_c^e z* D z Δt`; and if `D ≥ 0` and the remainder vanishes
    a.e., then `X⁻¹ u` is constant on `[c, e]`. The latter replaces the book's appeal to
    Theorem 5.8 for `u^Δ = X^Δ X⁻¹ u` in the equality cases.

31. **Lemma 5.53** (`BPCh5.deltaIntegral_quad_solution`):
    `∫_c^e {(x^Δ)* P x^Δ - (x^σ)* Q x^σ} Δt = x* P x^Δ |_c^e` for a solution `x`, `e ∈ T^κ`.

32. **Definition 5.54** (`BPCh5.HasNoFocalPoints`). We ask `D = X (X^σ)⁻¹ P⁻¹ ≥ 0` on `[a, b)`
    instead of `[a, b]^κ`; the value at `b` never enters `ℱ`. The book replaces `X⁻¹(a)` by the
    Moore–Penrose inverse when `a` is right-dense and `X(a)` is singular. We use Lean's inverse,
    which is `0` there; then `D(a) = 0`, so the condition at `a` is automatic. Our condition is
    therefore implied by the book's, and Theorem 5.55 is at least as strong as stated.

33. **Theorem 5.55** (`BPCh5.isPosDefFunctional_of_noFocalPoints`) assumes `a < b` and
    `b ∈ T^κ`. In the right-dense case the book takes sequences `a_m ↓ a` and uses uniform
    convergence. We use the filter `𝓝[T ∩ (a, ∞)] a`. The parameter `α(c) = -(P X^Δ)*(c) u(c)`
    keeps the boundary term bounded: `G(c) = -u* (P X^Δ)(P Y^Δ)* u` at `c`
    (`BPCh5.piconeG_neg_quasi`), which uses the second symplectic identity
    `X (P Y^Δ)* - Y (P X^Δ)* = I` (`BPCh5.mul_conjTranspose_sub_eq_one`, proved by a
    block-matrix inverse argument). In the equality case we avoid uniform convergence by
    comparing Picone's identity for `α(c)` and for `α = 0` on `[d, b]`:
    `∫_d^b z₀* D z₀ Δt ≤ ℱ_c^b(u) + G_{α(c)}(c) - G_{α(c)}(d) + G₀(d) → 0` as `c → a⁺`.

34. **Definition 5.56** (`BPCh5.IsDisconjugateM`). We ask `D > 0` on `(a, b)` instead of
    `(a, b]^κ`. When `b` is left-dense and right-scattered, `D(b)` depends on `P(b)` and
    `X(σ(b))`, which `ℱ` does not see, and the book's version of Jacobi's condition fails. Example:
    `T = [0, 1] ∪ {2}`, `n = 1`, `Q = 0`, `P = 1` on `[0, 1)`, `P(1) = -2`, `a = 0`, `b = 1`.
    Then `ℱ(u) = ∫_0^1 (u^Δ)² Δt > 0`, but the principal solution has `x(1) = 1`,
    `x(2) = 1/2`, so `D(1) = x(1)/(x(2) P(1)) = -1 < 0`. When `b` is left-scattered,
    `(a, b]^κ = (a, ρ(b)] = (a, b)`, so the two conditions agree.

35. **Theorem 5.57** (`BPCh5.jacobi`), assuming `a < b`, `b ∈ T^κ`. The sufficiency half uses that
    the principal and associated solutions are normalized conjoined bases
    (`BPCh5.isNormalizedConjoinedBases_principalSol`). For necessity:
    * Case I: instead of the first singular point we cut off at any singular point `t₁`
      (`BPCh5.exists_cutoff_zero`). Then `ℱ(u) = 0` forces `X d = 0` on `[a, t₁]`, hence
      `P⁻¹(a) d = X^Δ(a) d = 0` (`BPCh5.HasMDerivAt.eq_zero_of_eq_zero_right`), so `d = 0`.
    * Case II, `t₀` right-scattered: as in the book (`BPCh5.exists_cutoff_jump`).
    * Case II, `t₀` right-dense: then `D(t₀) = P⁻¹(t₀)`, and we prove Legendre's condition
      `P(t₀) > 0` (`BPCh5.IsPosDefFunctional.posDef_P`) with one tent function supported in
      `[t₀, e]` to the right of `t₀`, instead of the book's three sequences of test functions
      (which depend on whether `t₀` is left-dense). The estimate is
      `ℱ(u) ≤ (c - t₀)(-ν/2 + M (c - t₀)(e - t₀)) < 0` for `t₀ < c < e` close to `t₀`. A
      direction with `d* P(t₀) d < 0` comes from an eigenvector (`BPCh5.exists_re_quad_neg`).
    Test functions are assembled from pieces with `BPCh5.IsPiecewiseC1rdM.single`, `.append`
    and `.zero`.

36. **Definition 5.58** (`BPCh5.IsBasisAt`) is stated with `Matrix.rank` of the stacked matrix
    `[X(a); P X^Δ(a)]`. A conjoined basis is a prepared `X` with `IsBasisAt`. In
    **Theorem 5.59** (`BPCh5.isDisconjugateM_of_conjoinedBasis`), `K = X*X + (P X^Δ)*(P X^Δ)` at
    `a` is invertible because `rank (M* M) = rank M`; `Y` is constructed as in the book.

37. **Theorem 5.60** (`BPCh5.sturm_comparison`). "`P̃ ≤ P`" and "`Q̃ ≥ Q`" mean that `P - P̃` and
    `Q̃ - Q` are positive semidefinite on `T`. The comparison of functionals is
    `BPCh5.IsPosDefFunctional.mono`.

## Section 5.3 (oscillation, Definition 5.61 through Theorem 5.71)

Throughout, `sup T = ∞` is the hypothesis `hT : ∀ t, ∃ s ∈ T, t < s`, as in Chapter 4.

38. **Extreme eigenvalues** (`BPCh5.lamMax`, `BPCh5.lamMin`, file `BPCh5/Matrix/Eigenvalues.lean`).
    They are defined for every square matrix as the extreme eigenvalues of the Hermitian part
    `(M + M*)/2` (`BPCh5.hermPart`), so `λ_max(∫ Q)` makes sense before one proves that `∫ Q` is
    Hermitian. For Hermitian `M` this is the usual definition (`BPCh5.hermPart_of_isHermitian`).
    Everything is proved through the Rayleigh bounds `λ_min |v|² ≤ Re v* M v ≤ λ_max |v|²` and
    the fact that they are attained at unit eigenvectors. The intermediate eigenvalues `λ_i` are
    not needed, and are not defined.

39. **Exercise 5.62 and Weyl's inequality (5.25).** Both displays are lost in the text extract.
    The book only uses the extreme cases, which are proved from the Rayleigh bounds (Weyl's
    inequality for every eigenvalue is note 85):
    `λ_max(A) + λ_min(B) ≤ λ_max(A + B) ≤ λ_max(A) + λ_max(B)`,
    `λ_min(A) + λ_min(B) ≤ λ_min(A + B) ≤ λ_min(A) + λ_max(B)` and
    `λ_min(A - B) ≤ λ_min(A) - λ_min(B)` (the form quoted in the proof of Corollary 5.69).

40. **Matrix integrals.** `∫_a^b A(t) Δt` is the entrywise integral `BPCh5.mIntegral`. The
    bridge to the scalar theory is `BPCh5.qf_mIntegral`:
    `Re v* (∫_a^b A Δt) v = ∫_a^b Re v* A v Δt` for rd-continuous `A` and `a ≤ b` in `T`.

41. **Definition 5.61** (`BPCh5.IsNonoscillatory`, `BPCh5.IsOscillatory`). `t₀` is taken in `T`.
    Nonoscillation gives `X*(σ(t)) P(t) X(t) > 0` only on `[t₀, ∞)`, while
    Theorem 5.50 (`BPCh5.exists_isPrepared_posDef_iff`) is stated on all of `T^κ`. The proofs
    therefore use its pointwise content, `BPCh5.riccatiZ_spec`: at such `t` the Riccati
    substitution `Z = P X^Δ X⁻¹` (`BPCh5.riccatiZ`) is Hermitian, `P + μ Z > 0`, and
    `Z^Δ = -Q - Z (P + μ Z)⁻¹ Z`.

42. **Integrating the Riccati equation.** The book integrates `Z^Δ = -Q - F` with
    `F = Z (P + μ Z)⁻¹ Z` (`BPCh5.riccatiF`). The rd-continuity of `F` is not available, so the
    integral of `F` is never formed. Instead, `v* Z v + ∫_{a₀}^t v* Q v Δs` has `Δ`-derivative
    `-v* F v ≤ 0` and is nonincreasing (`BPCh4.le_of_hasDeltaDerivAt_nonpos`). This gives
    `BPCh5.qf_riccatiZ_add_integral_le`.
    The jump at `a₀` is handled by the identity
    `μ (Z - μ Z (P + μ Z)⁻¹ Z) = P - P (P + μ Z)⁻¹ P` (`BPCh5.qf_jump_lt`). It replaces the
    diagonalization in (5.29) and the use of Lemma 5.48 in Theorem 5.66, and it works for
    general `P`. So Theorem 5.63, Exercise 5.67 and Theorem 5.66 all follow from one estimate,
    `BPCh5.posDef_of_posDef_riccati`:
    `P(a₀)/μ(a₀) + P(b₀)/μ(b₀) - ∫_{a₀}^{b₀} Q Δt > 0`.

43. **Theorem 5.63** (`BPCh5.oscillatory_of_lamMax_ge`). The case `P = I` is written
    `SAHyp T 1 Q`. Condition (5.27) is `λ_max(∫_{a₀}^{b₀} Q Δt) ≥ 1/μ(a₀) + 1/μ(b₀)`.

44. **Example 5.64** (`BPCh5.oscillatory_of_diagonal`). The time scale of the example (intervals
    `[k, k + 1/2]`) is not in the libraries, so the example is stated abstractly: `Q` is
    diagonal, and for each `t₀` there are `a₀ < b₀` with `μ(a₀) = μ(b₀) = 1/2` and
    `∫_{a₀}^{b₀} q_i Δt ≥ 4`. The book's evaluation of that integral as the left side of (5.30)
    is not formalized. The step used from the book is `λ_max(∫ Q) ≥ ∫ q_i`.

45. **Corollary 5.65** (`BPCh5.oscillatory_of_limsup_lamMax`). (5.31),
    `limsup λ_max(∫_a^{t_k} Q) = +∞`, is stated as: for all `M` and `N` there is `k ≥ N` with
    `λ_max(∫_a^{t_k} Q) ≥ M`. We assume `a ∈ T`, since the proof splits integrals at `a`.

46. **Theorem 5.66** (`BPCh5.oscillatory_of_seq_lamMin`) does not need `t_k` to be increasing.
    It only needs `t_k → ∞`. **Corollary 5.68** (`BPCh5.posDef_of_isNonoscillatory`) does need
    it. "`D_k > 0`" is positive definiteness.

47. **Corollary 5.69** (`BPCh5.oscillatory_of_seq_split`). `∫_{t_k}^{s_k} Q ≥ P(t_k)/μ(t_k)`
    is the Loewner order (the difference is positive semidefinite). The book assumes
    `σ(τ_k) > τ_k ≥ σ(s_k) > s_k ≥ σ(t_k)`. The proof only needs
    `σ(τ_k) > τ_k ≥ s_k ≥ σ(t_k)`, and the corollary is stated with this weaker hypothesis.
    This matters for Corollary 5.70.

48. **Corollary 5.70** (`BPCh5.oscillatory_of_lamMin_tendsto`). (5.32) is stated for a fixed
    `t₁ ∈ T`: for all `M` there is `R` with `λ_min(∫_{t₁}^t Q) ≥ M` for `t ∈ T`, `t ≥ R`.
    (5.33) is stated for `T₀ ∈ T`. The book's proof begins with "a strictly increasing sequence
    `t_k → ∞` with `μ(t_k) > 0`", whose existence is not among the hypotheses. It then takes
    `τ_k` from (5.33), which may equal `s_k`. The Lean proof avoids sequences: given `t₀`, it
    takes `t ≥ t₀` with `μ(t) > 0` from (5.33), then `s > max(R, σ(t))` from (5.32), then
    `τ ≥ s` from (5.33). It finishes with the pointwise version, Exercise 5.67
    (`BPCh5.oscillatory_of_lamMin_nonpos`), and the estimate of Corollary 5.69
    (`BPCh5.lamMin_le_zero_of_split`).

49. **Theorem 5.71** (`BPCh5.oscillatory_of_trace_bound`).
    * **Hypotheses.** The trace hypothesis is lost in the text extract. It is rebuilt from the
      proof as `Re tr(∫_{t₁}^{t_k} Q) ≥ M` for all `k`. The limit hypothesis is stated as a
      lower limit, `liminf λ_max(∫_{t₁}^{t_k} Q) ≥ 1/μ(t₁)` (as in Theorem 4.51). Lean indexes
      the sequence from `0`.
    * **Unused hypotheses.** The upper bound `μ(t_k) ≤ K₂` and `t_k → ∞` are not needed and are
      dropped.
    * **Bounding `Σ_j μ(t_j) tr F(t_j)`.** The book bounds this sum through (5.39), (5.40) and
      the integral of `tr F`. The Lean proof sums the one-step Riccati inequality over
      `[t_j, t_{j+1}]` (`BPCh5.qf_riccatiZ_chain`) and over the coordinate vectors. With
      `tr Z(t_k) ≥ -n/K` (from `I + μ Z > 0`) and the trace bound, this gives
      `Σ_j μ(t_j) tr F(t_j) ≤ tr Z(t₁) + n/K - M`.
    * **Limit of `Z(t_k)`.** Only `liminf λ_min(Z(t_k)) ≥ 0` is needed, not
      `λ_i(Z(t_k)) → 0`. For a unit eigenvector `v` of `Z(t_k)` with eigenvalue `d < 0`,
      `d² ≤ d²/(1 + μ d) = v* F v ≤ tr F(t_k) → 0`
      (`Matrix.PosSemidef.re_dotProduct_le_trace`).

## §5.4 Asymptotic behavior of solutions

50. **Setting.** `sup T = ∞` is `¬BddAbove T`. `∫_t^∞ g(τ) Δτ` is the Bochner integral over
    `[t, ∞)` with respect to the `Δ`-measure (`TimeScale.deltaIntegralIci`), and "`< ∞`" in
    (5.45), (5.46) and (5.60) is integrability on `[t₀, ∞)`. Norms on `𝕂ⁿ` are sup norms, and the
    matrix bounds of (5.47) are operator bounds `|M v| ≤ K |v|`. The perturbation `f` is
    rd-continuous in the sense that `t ↦ f(t, x(t))` is rd-continuous for every `x` continuous on
    `T`. The Lipschitz bound (5.46) is assumed for `τ ≥ t₀` with `γ ≥ 0`.

51. **Condition (5.47)** (`BPCh5.IsDichotomy`) is assumed for `s = t` too:
    `|e_A(t) P₁ e_A⁻¹(s)| ≤ K` for `t₀ ≤ s ≤ t` and `|e_A(t) P₂ e_A⁻¹(s)| ≤ K` for
    `t₀ ≤ t ≤ s`. The estimates in the proof of Theorem 5.73 use `s = σ(τ)`, which equals `t`
    when `τ < t` with `σ(τ) = t`, or when `τ = t` is right-dense; the book's half-open ranges
    `s ∈ [t₀, t)` and `t ∈ [t₀, s)` miss these cases. Of the relations (5.56), only
    `P₁ + P₂ = I` is used. Remark 5.74 is `BPCh5.supplementary_of_idempotent`.

52. **The operator (5.48)** (`BPCh5.dichOp`) evaluates `x` at `max(τ, t₁)`, so `T x` depends
    only on `x` on `[t₁, ∞)`. Lemma 5.72 (`BPCh5.hasDeltaDerivAt_dichOp`) then holds at every
    `t ∈ T` with right side `f(t, x(max(t, t₁)))`, which is `f(t, x(t))` for `t ≥ t₁`. Only
    boundedness and continuity of `x` on `[t₁, ∞)` are needed.

53. **Theorem 5.73** is proved on `[t₁, ∞)`, where `θ = K ∫_{t₁}^∞ γ < 1`
    (`BPCh5.PerturbationHyp.exists_t₁` finds such `t₁`). A bounded solution on `[t₁, ∞)` is a
    function that satisfies the equation at every `t ∈ T` with `t ≥ t₁` and is bounded there
    (`BPCh5.IsSolFrom`, `BPCh5.IsBddFrom`). The correspondence `y = x - T x` is split into:
    * `BPCh5.isSolFrom_sub_dichOp`: from (5.43) to (5.42);
    * `BPCh5.exists_isSolFrom_add_dichOp`: from (5.42) to (5.43), by the contraction mapping
      theorem on bounded continuous functions on `T ∩ [t₁, ∞)`;
    * `BPCh5.eqOn_of_eq_add_dichOp`: injectivity;
    * `BPCh5.norm_sub_le_of_sub_dichOp`, `BPCh5.norm_sub_dichOp_le`: bicontinuity, as the
      bounds `(1 + θ)⁻¹ ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ ≤ (1 - θ)⁻¹ ‖y₁ - y₂‖` with sup norms on
      `[t₁, ∞)`;
    * `BPCh5.tendsto_dichOp`: if `e_A(t) P₁ → 0` (along `t ∈ T`), then `x(t) - y(t) → 0`.
    The book then extends the correspondence to `[t₀, t₁]` "using (5.41)". For the linear
    equation (5.42) this works, since regressivity lets solutions be continued backwards. For
    the nonlinear equation (5.43) it needs `x ↦ x + μ(t) [A(t) x + b(t) + f(t, x)]` to be
    invertible at right-scattered points, which is not assumed, so the extension is not
    formalized.

54. **Scalar exponentials.** Chapter 2's exponential is complex-valued, while Chapter 5 works
    over a general `RCLike` field `𝕂`. `BPCh5.sExp` defines `e_p(t, s)` for `p : ℝ → 𝕂` as the
    `1 × 1` matrix exponential, and `BPCh5.mExp_diagonal` shows that the matrix exponential of a
    diagonal matrix function is diagonal with these entries.

55. **Condition (5.61)** (`BPCh5.LevinsonDichotomy`). The inequalities are lost in the text
    extract and are reconstructed from the proof (which bounds the `P₁` entries by `1/m` and the
    `P₂` entries by `K`) and from Benzaid and Lutz: each pair `i ≠ j` satisfies either
    (a) `w_ij(t) → 0` and `|w_ij(s) / w_ij(t)| ≥ m` for `t₀ ≤ s ≤ t`, or
    (b) `|w_ij(s) / w_ij(t)| ≤ K` for `t₀ ≤ s ≤ t`. The growth condition (5.60)
    (`BPCh5.GrowthCondition`) is stated entrywise, which is equivalent for any matrix norm.

56. **Theorem 5.76** (`BPCh5.levinson`). The conclusion is a matrix `X = V e_Λ(·, t₀)` with
    `V(t) → I` that solves `X^Δ = [Λ(t) + R(t)] X` and is invertible for all large `t ∈ T`.
    The book calls `X` a fundamental matrix on all of `T`, but `Λ + R` is not assumed
    regressive, so solutions need not continue backwards to `t₀`.
    The dichotomy constant used in Theorem 5.73 is `max(K, 1/m, 1)`: the diagonal entry
    `w_ii = 1` needs `K ≥ 1`.

57. **Remark 5.77** (`BPCh5.levinson_column`) assumes all `λ_k` regressive (needed for
    `w_ij = e_{λ_j ⊖ λ_i}` and for `Λ_i` to be regressive), the `i`-th part of (5.60), and
    (5.61) for the pairs `(i, j)`.

58. **Lemma 5.79** (`BPCh5.exists_asymp_of_transform`). The book writes
    `P = Λ + R̃` in (5.68) with `R̃` satisfying the growth condition. The inverse
    `(I + Q^σ)⁻¹` exists only for large `t`, so the Lean statement asks instead for a matrix
    `S` with `(I + Q^σ) Λ + S = B (I + Q) - Q^Δ` for large `t`, where `S = (I + Q^σ) R̃` there,
    and for the growth condition on `S`; since `Q^σ → 0`, the two growth conditions are
    equivalent. The system matrix `B` is general (the book takes `B = Λ + V`). In the proof the
    inverse is replaced by `BPCh5.clampInv`, which is continuous on all matrices and equals
    `(I + M)⁻¹` when the entries of `M` are small, and Levinson's lemma is applied from a large
    base point `t₁` (`BPCh5.LevinsonDichotomy.mono`). The solution is therefore asserted only for
    large `t`, as in note 56.

59. **Theorem 5.80** (`BPCh5.exists_asymp_of_integral`). `Q(t) = -∫_t^∞ V(τ) Δτ` is taken
    entrywise (`BPCh5.tailInt`), and the integrability of `V` on `[t₀, ∞)` is an explicit
    hypothesis. The book's growth condition on `ΛQ - Q^σ Λ + VQ` is assumed as stated.

60. **Theorem 5.81** (`BPCh5.exists_asymp_of_diagonalizing`) is formalized in the form of
    Remark 5.82: `Q` is a hypothesis, with `Q → 0` and `(A + V)(I + Q) = (I + Q) Λ` for large `t`.
    The book's hypotheses (`V^Δ (I + μΛ)` satisfies the growth condition and `Q^Δ = O(|V^Δ|)`)
    serve only to show that `Q^Δ (I + μΛ)` satisfies the growth condition, so that is assumed
    directly.

61. **Theorem 5.83** is split into two parts.
    * `BPCh5.exists_asymp_of_holder` is the reduction to Lemma 5.79: any `Q` with `Q → 0` that
      solves (5.74), `Q^Δ = V - diag V + ΛQ - Q^σ Λ`, gives a solution
      `X(t) = [I + o(1)] e_{Λ + diag V}(t, t₀)` of `X^Δ = (Λ + V + R) X`, using
      `S = VQ - Q^σ diag V` in Lemma 5.79.
    * `BPCh5.tendsto_holder_Ico` and `BPCh5.tendsto_holder_Ici` are the Hölder estimates
      (Theorem 6.13, from Mathlib) that give `q_ij → 0` under (5.70) with (5.71), resp. (5.72),
      for a general kernel `K(t, τ)` in place of `w_ji(t) / w_ji(σ(τ))`.
    The product-rule computation showing that the explicit `q_ij` solve (5.74) is
    `BPCh5.hasMDerivAt_qMat`, and the full theorem with the book's explicit `Q` is
    `BPCh5.hartmanWintner` (note 77). In case (5.72) the book's estimate also uses
    a bound on `∫_t^∞ |w_ji(t) / w_ji(σ(τ))|^q Δτ` that is uniform in `t`; (5.72) only says each of
    these integrals is finite, so `tendsto_holder_Ici` assumes a uniform bound `C`.

62. **Examples 5.85 and 5.86** are formalized in a form that covers every time scale (note 76).
    **Example 5.87** is note 86.

## §5.5 Higher order linear dynamic equations

63. **Conventions.** The coefficients are over a general `RCLike` field `𝕂`, not just `ℝ`, and
    are indexed by the order of the derivative they multiply: `a_j = p_{n-j}` in (5.85) and
    `b_j = q_{n-j}` in (5.89). A function is carried together with its derivatives as a sequence
    `D : ℕ → ℝ → 𝕂` with `D (k+1) = (D k)^Δ` (`BPCh5.IsDeltaChain`). Each derivative and the
    equation are required on `T^κ`, where the book uses `T^{κ^k}`; the two agree unless `T` has a
    left-scattered maximum. Theorems 5.97, 5.99, 5.108–5.110 are stated for order `n + 1 ≥ 1`.

64. **Theorem 5.91** (`BPCh5.det_one_add_smul_companion`) proves the determinant formula
    `det(I + μA) = 1 + ∑_{i=1}^n (-μ)^i p_i` from the proof. With rd-continuous coefficients this
    gives an "iff" (`BPCh5.isHRegressive_iff`), not just the "if" stated in the book.

65. **Theorem 5.99** (`BPCh5.qOfP`) writes `∑_{i=k}^n (-μ)^{i-k} p_i` through the recursion
    `B_0 = a_0`, `B_{j+1} = a_{j+1} - μ B_j` (`BPCh5.bRec`), and the identity
    `1 + ∑_{i=1}^n (-μ)^i p_i = 1 - μ B_{n-1}` (`BPCh5.regSum_eq_bRec`).

66. **Fundamental systems.** Theorem 5.103, Definition 5.104 and Corollary 5.111 use base points
    `t₀ ∈ T` (the book uses `T^{κ^{n-1}}`). Corollary 5.111 is proved from
    `V(t) = e_A(t, t₀) V(t₀)` for the Wronski matrix rather than from Abel's formula, so it does not
    need the form (5.89).

67. **Abel's formula.** Theorem 5.109 (`BPCh5.abel_qform`) proves `W^Δ = (⊖q₁) W` and
    `W(t) = e_{⊖q₁}(t, t₀) W(t₀)` on `T` (the book writes `W(t₀) e_{⊖q₁}(t, t₀)`).
    Corollary 5.110 (`BPCh5.abel`) gives `W^Δ = -(∑_{i=1}^n (-μ)^{i-1} p_i) W`; the exponent is
    regressive because `1 + μ` times it is (5.87).

68. **§5.5 is fully formalized.** Exercise 5.106 is note 87 and Lemma 5.124 is note 84.
    Exercises 5.93 (iv) and 5.113 are formalized under our reading of their garbled equations
    (note 78); see also notes 72–80.

69. **Theorem 5.95** (`BPCh5.IsHRegressive.deriv`) is stated for the monic equation (5.85). The
    coefficients of `(L y)^Δ` are `â_k = a_k^Δ + a_{k-1}^σ` (`BPCh5.derivCoeff`), and the
    computation `1 + ∑ (-μ)^k â_k = 1 + ∑ (-μ)^k a_k` is `BPCh5.regSum_derivCoeff`.

70. **Cauchy function.** `BPCh5.cauchyChain` defines `y(t, s)` (with its `t`-derivatives) as the
    last column of `e_A(t, σ(s))`, so it exists for every `s ∈ T` without choice.
    Theorem 5.116 (`BPCh5.cauchyChain_eq`) is proved for every derivative order: the formula is a
    linear combination of the `y_j` with the right initial values at `σ(s)`.
    Theorem 5.119 (`BPCh5.variationOfConstants_higher`) is derived from the variation of constants
    formula for systems (Theorem 5.24) with forcing `(0, …, 0, f)`, rather than by
    differentiating under the integral.

71. **Generalized zeros** (`BPCh5.HasGZ`) are for real-valued functions. Lemma 5.122 and
    Exercise 5.123 together are `BPCh5.gz_rho_iff`; the case `ρ(t) = t` is handled separately (both
    conditions then fail, except when `k = 1`, where they coincide).

72. **Rolle's theorem** (`BPCh5.rolle`).
    * *Counting.* Remark 5.126 is made precise as a list `[(t₁, k₁), …, (t_r, k_r)]` with GZs of
      order at least `k_i ≥ 1` at `t_i ∈ T` and `σ^{k_i - 1}(t_i) < t_{i+1}`
      (`BPCh5.IsGZList`); `y` has at least `N` GZs on `[a, b]` if such a list with points in
      `[a, b]` has `k₁ + ⋯ + k_r ≥ N` (`BPCh5.HasGZsOn`). The orders are bounded by the number `n`
      of derivatives available, and `T` is any time scale containing the points (the book takes
      `T = [a, b]`).
    * *Hypotheses.* We assume `y` is twice `Δ`-differentiable (`n ≥ 2`), so that `y^Δ` is
      continuous. The book's proof uses that `y^Δ` has constant sign on an interval without GZs
      of `y^Δ` (`BPCh5.pos_mul_of_not_hasGZ`, proved by the induction principle), which needs this.
    * *A gap in step (ii).* The book reduces step (ii) to steps (iii) and (iv) on `[r, s)` with
      `r = σ^{m-1}(t)`. When `σ^{m-2}(t)` is right-dense, `r = σ^{m-2}(t)`, so a GZ of `y^Δ` found
      at `r` would repeat the order `m - 1` GZ of `y^Δ` at `t` (for example, `T = ℝ`, `m = 2`:
      the book's argument allows the zero of `y'` to be `t` itself). We prove instead that if
      `y(L) = 0`, `σ(L) < s` and `y` has a GZ at `s`, then `y^Δ` has a GZ in the open interval
      `(L, s)` (`BPCh5.exists_gz_deriv_of_zero`), applied with `L = σ^{m-2}(t)`; this uses only
      `y(σ^{m-2}(t)) = 0` from Lemma 5.124 (`BPCh5.chain_iterate_sigma_eq_zero`). For `m = 1`,
      steps (iii) and (iv) give a GZ of `y^Δ` in `[t, s)` (`BPCh5.exists_gz_deriv_of_gz_one`);
      the book's condition `r < ρ(s)` is not needed.

73. **Definition 5.94** (`BPCh5.IsPRegressive`) requires the leading coefficient `p₀ ≠ 0` on all of
    `T` (the book says `T^κ`), so that the leading coefficient `p₀^σ` of `(L y)^Δ` is nonzero on
    `T` as well. Theorem 5.95 is proved for equations with a leading coefficient
    (`BPCh5.IsPRegressive.deriv`); the book's proof only treats `p₀ = 1`. The key identity is
    `∑_{k=0}^{n+1} (-μ)^{n+1-k} ĉ_k = ∑_{j=0}^n (-μ)^{n-j} c_j` (`BPCh5.pSum_derivCoeff`).
    Corollary 5.96 (`BPCh5.isPRegressive_iterate`) only needs `u_i ≠ 0` on `T`; multiplying an
    equation by a nonvanishing function does not change regressivity, whatever its regularity.

74. **Exercises with explicit answers.** Exercise 5.93: (i) `y^{ΔΔ} = y` is not regressive on `ℤ`
    (`1 + (-1)^2 (-1) = 0`); (ii) `y^{ΔΔ} = y^σ` is regressive on every time scale (the
    expression in (5.87) equals `1`); (iii) on `2^ℕ₀`, `∑_{k=0}^n t^k y^{Δ^{n-k}} = 0` is
    regressive iff `n` is even (at `t = 1`, (5.87) is `∑_{i=0}^n (-1)^i`). Exercise 5.102 (i) is
    proved for any number `m` of exponentials, `W = ∏ e_{λ_k} ∏_{i<j} (λ_j - λ_i)`; (ii)
    `W(h₀, …, h_{m-1}) = 1`. Example 5.115 and Exercise 5.120 (i) are proved for every order.
    These use complex-valued functions, like `e_λ` and `h_k` in TimeScales and BPCh3.

75. **Lemma 5.124.** The forward direction used by Rolle's theorem is
    `BPCh5.chain_iterate_sigma_eq_zero`. The full lemma is note 84.

76. **Examples 5.85 and 5.86.** `BPCh5.levinsonDichotomy_of_sep` proves that the separation
    condition (5.75), with `f_k = ξ_μ(λ_k)` the cylinder transformation, implies the dichotomy
    condition (5.61) on every time scale. This covers `ℝ` (`f_k = λ_k`), `ℤ` (`f_k = log(1 + λ_k)`)
    and isolated time scales (`f_k = log(1 + μ λ_k) / μ`) at once. The separation constant may
    depend on the pair `(i, j)`. The key facts are `|e_p(t, s)| = exp ∫_s^t Re ξ_μ(p)`
    (`BPCh5.norm_deltaExp`) and `Re ξ_μ(p ⊖ q) = Re ξ_μ(p) - Re ξ_μ(q)`. Condition (5.76) is
    proved on `ℤ` (`BPCh5.exists_levinsonDichotomy_integers_of_tendsto`); since (5.76) is a
    statement about limits, it gives (5.61) only from some `t₁ ≥ t₀` on. We do not formalize
    (5.76) on general isolated time scales: there the separation `(log|a_i| - log|a_j|) / μ` can
    tend to `0` if `μ` is unbounded, so an extra bound on `μ` would be needed.

77. **Theorem 5.83 in full** (`BPCh5.hartmanWintner`). The pairs satisfying (5.71) are given by a
    predicate `A`. For pairs satisfying (5.72), we assume that `g_ij` is integrable on `[t₀, ∞)`, so
    that `q_ij(t) = -w_ji(t) ∫_t^∞ g_ij` is defined. We also keep the uniform bound of note 61.

78. **Garbled exercises, reconstructed.** Exercise 5.93 (iv) reads in our copy roughly as
    "`y^{Δ³} - ?y^{Δ²} + ?y^Δ - y = 0`"; we take it to be `y^{Δ³} - 3y^{Δ²} + 3y^Δ - y = 0`, which
    is regressive on every time scale since (5.87) is `(1 + μ)³` (`BPCh5.isHRegressive_ex93_iv`).
    Exercise 5.113 we read as `h² / (2 (cosh h - 1)) y^{ΔΔ} = y + h y^Δ` on `hℤ`. This is the
    equation that `cosh` and `sinh` actually satisfy there, since
    `f(t + 2h) + f(t) = 2 cosh h · f(t + h)` for both. The Wronskian of `{cosh, sinh}` is
    `sinh h / h` (`BPCh5.isFundamentalSystem_ex113`). If John's copy shows a different equation,
    these two results should be revisited.

79. **Exercises 5.118 (ii) and 5.120 (ii).** `y^{ΔΔΔ} - y^Δ = 0` is regressive iff `μ ≠ 1` on
    `T^κ` ((5.87) is `1 - μ²`), and the same condition makes `-1` regressive, so `e₋₁` exists. We
    assume it. Then the Cauchy function is `y(t, s) = cosh₁(t, σ(s)) - 1`
    (`BPCh5.cauchyChain_ex118_ii_apply`), and the solution of `y^{ΔΔΔ} - y^Δ = 2` with zero initial
    values is `2 sinh₁(t, t₀) - 2(t - t₀)` (`BPCh5.eq_sinhChain_of_isHSolutionF`). We prove these
    by checking the candidates and using uniqueness, not by evaluating the integral in
    Theorem 5.119. On `ℤ` (`μ = 1`) the equation is not regressive.

80. **Exercise 5.112.** On `ℝ` we take the coefficients complex-valued, so the solution of
    `W' = -p₁ W` can be written with `Complex.exp` (`BPCh5.abel_reals`). On `ℤ`,
    `W(t + 1) = (1 + ∑_{i=1}^n (-1)^i p_i(t)) W(t)` holds for any `RCLike` field
    (`BPCh5.abel_integers`, `BPCh5.abel_integers_prod`); the factor is the regressivity expression
    (5.87) at `μ = 1`.

81. **Exercise 5.29 (Liouville's formula for `n × n`)** (`BPCh5.liouville_n`,
    `BPCh5.liouville_n_complex`). The book asks for `n = 3, 4` and then general `n` by
    induction; we prove general `n` directly. For a solution of `X^Δ = A(t) X`,
    `(det X)^Δ = p det X` with `p = ∑_k det M_k`, where `M_k` has rows `i < k` from `I + μA`,
    row `k` from `A`, and rows `i > k` from `I`. This follows from Theorem 5.105: the `k`-th matrix
    there is `M_k X`, because `X^σ = (I + μA) X` (`BPCh5.hasDeltaDerivAt_det_of_isMSolution`).
    Telescoping over the rows gives `1 + μ p = det(I + μA)`, so `p` is regressive when `A` is,
    `p = tr A` where `μ = 0`, and `p = (det(I + μA) - 1)/μ` where `μ > 0`. Since `p` is a sum of
    determinants of rd-continuous matrices, it is rd-continuous, so no case split on `μ` is
    needed. For `n = 2`, `p = tr A + μ det A` (`BPCh5.liouvilleCoeff_fin_two`), which is
    Theorem 5.28.

82. **§5.1 examples** (`BPCh5/Matrix/RegressiveExamples.lean`).
    * *Exercise 5.7, `n × n`.* An rd-continuous `A` is regressive iff the scalar function `p` of
      Liouville's formula (note 81) is regressive, because `1 + μ p = det(I + μ A)`. The book asks
      for characterizations case by case; `p = ∑_k det M_k` gives all of them at once, and for
      `n = 2` it is `tr A + μ det A`.
    * *Example 5.9.* On `ℤ` the condition is stated as "`A(t) v = -v` implies `v = 0`", which is
      "`-1` is not an eigenvalue". We also prove that every function is rd-continuous on `ℤ`.
    * *Example 5.19.* On `ℝ`, `e_A(t, t₀) = exp(A (t - t₀))` with Mathlib's `NormedSpace.exp`. The
      derivative of `exp` is taken in the `L^∞` operator norm, then read off entrywise. On `ℤ`,
      `e_A(t₀ + k, t₀) = (I + A)^k` for `k ∈ ℕ`.
    * *Exercise 5.20.* We prove it for any `q > 1` (the book has `q = 2`):
      `e_A(q^k, 1) = (I + (q - 1) q^{k-1} A) ⋯ (I + (q - 1) A)` (`BPCh5.qProdMat`), with the
      factors in this order. They commute, since all are polynomials in `A`.

83. **§5.2 examples** (`BPCh5/ConstantCoeffExamples.lean`).
    * *Tools.* Putzer's algorithm for `2 × 2` matrices, stated for any `n` whenever
      `(A - λ₁)(A - λ₂) = 0` (`BPCh5.mExp_of_distinct`) or `(A - λ)² = 0`
      (`BPCh5.mExp_of_double`), and "independent eigenvectors give all solutions"
      (`BPCh5.eq_sum_eigen`).
    * *Regressivity.* Each example assumes exactly what the book's argument needs: for a negative
      real eigenvalue `λ`, that `λ` is regressive (`1 + λμ ≠ 0`). Nonnegative and purely
      imaginary eigenvalues are regressive on every time scale.
    * *Reconstructed matrices.* The matrices of (5.13) and (5.16) are lost in our copy. We use
      `(3, 1; -13, -3)` for (5.13), which has eigenvalues `±2i` and eigenvector `(1, -3 + 2i)`, and
      `(2, 1; -1, 4)` for (5.16), which has `A - 3I = (-1, 1; -1, 1)`. Both match the eigendata the
      text gives.
    * *Example 5.33* is stated for real solutions, with `cos₂ = Re e_{2i}(·, t₀)` and
      `sin₂ = Im e_{2i}(·, t₀)`. In Example 5.31 and Exercise 5.34 the solutions are complex,
      which covers the real ones.
    * *Example 5.36* on `ℝ` and `ℤ`: `f(t, t₀) = t - t₀` (`BPCh5.putzerF_reals`) and
      `f(t, t₀) = (t - t₀)/4` (`BPCh5.putzerF_integers`). Exercise 5.37 is proved on any time scale
      and then on `ℝ` (`e_λ(t, t₀) = exp(λ(t - t₀))`) and `ℤ` (`e_λ(t, t₀) = (1 + λ)^{t - t₀}`,
      `f(t, t₀) = (t - t₀)/(1 + λ)`), for example `BPCh5.ex537_ii_integers`; so is (5.16)
      (`BPCh5.ex536_reals`, `BPCh5.ex536_integers`).

84. **Lemma 5.124** (`BPCh5/Higher/RolleLemma.lean`). The second condition is garbled in our copy.
    An earlier reading ("`y(σ^i(t)) = 0` for `i ≤ j`") makes the converse false at right-dense
    points. We read it as the anti-diagonal `y^{Δ^{j-i}}(σ^i(t)) = 0` for `0 ≤ i ≤ j`, which fits
    the product formula the book states "in this case". With this reading both directions hold at
    every point of `T` (`BPCh5.chain_eq_zero_iff_antidiag`), and so does the product formula
    `y^{Δ^{j+1-l}}(σ^l(t)) = ∏_{i<l} μ(σ^i(t)) y^{Δ^{j+1}}(t)`
    (`BPCh5.chain_iterate_sigma_eq_prod`).
    We state it for `t ∈ T` rather than `T^{κ^j}`. At the maximum of `T`, `σ(t) = t` and `μ(t) = 0`,
    and `f(σ(t)) = f(t) + μ(t) f^Δ(t)` still holds (`BPCh5.chain_sigma_eq`).

85. **Weyl's inequality (5.25)** (`BPCh5/Matrix/Weyl.lean`). Weyl's theorem is not in Mathlib.
    We read (5.25) as the cited [Horn–Johnson, Theorem 4.3.1]:
    `λ_k(A) + λ_min(B) ≤ λ_k(A + B) ≤ λ_k(A) + λ_max(B)` (`BPCh5.lamK_add_lamMin_le`,
    `BPCh5.lamK_add_le_lamMax`). We also prove the general form
    `λ_{i+j}(A + B) ≤ λ_i(A) + λ_j(B)` (`BPCh5.lamK_add_le_add`). Here `λ_k(M)` (`BPCh5.lamK`) is
    the `k`-th largest eigenvalue of the Hermitian part of `M`, counted from `0`, using Mathlib's
    sorted `Matrix.IsHermitian.eigenvalues₀`. It agrees with `λ_max` and `λ_min` at the ends
    (`BPCh5.lamK_zero`, `BPCh5.lamK_last`). The proofs replace Courant–Fischer with one dimension
    count: fewer than `n` linear conditions on `v ∈ 𝕂ⁿ` have a nonzero solution.

86. **Example 5.87** (`BPCh5/Asymptotic/QDifference.lean`), read from page images of the book.
    All the computations of the example are checked: `x = q/t`, the second order equation,
    (5.81), `P⁻¹ Ã P = A*`, `A = Λ + V`, `h^Δ` for `h = 1/t²`, the scalar equations of
    `w^Δ = Λ w`, `w₁`, and `w̃` with (5.83).
    For (5.84) we do not go through Theorems 5.81 and 5.76 (which need the growth condition on
    `V^Δ(I + μΛ̂)` and `o(1)` bookkeeping for `W`). Instead we use the recursion
    `y(qt) = (1 + y(t))/t`: every solution is bounded, then tends to `0`, so
    `(t/q) y(t) = 1 + y(t/q) → 1` (`BPCh5.ex87_asymptotic`). This proves more than the book:
    *every* solution of (5.80) satisfies (5.84), not only some solution. The asymptotics of `w₂`
    are an intermediate step of the book's route and are not stated separately.

87. **Exercise 5.106** (`BPCh5/Higher/DetExamples.lean`), read from page images of the book. The
    matrices are `(y₁, y₂; y₁^{ΔΔ}, y₂^{ΔΔ})`, `V(y₁, y₂)`, `(1, t, t²; t, 1, t; t², t, 1)` and
    `V(y₁, y₂, y₃)`. The first two are done both by Theorem 5.105 (Corollary 5.107) and by the
    product rule. The third has determinant `(1 - t²)²` and `Δ`-derivative
    `(t + σ(t))(t² + σ(t)² - 2)` on any time scale. The fourth is Corollary 5.107 with `m = 3`.
