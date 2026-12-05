/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.Higher.Cauchy
import BPCh3.TaylorMonomials

/-!
# Wronskians and Cauchy functions of model equations (Bohner & Peterson, §5.5,
Exercise 5.102, Example 5.115, Exercises 5.118 (i) and 5.120 (i))

The model functions are complex-valued, like the exponential `e_λ(t, t₀)` (`TimeScale.deltaExp`)
and the Taylor monomials `h_k(t, s)` (`BPCh3.taylorMono`).

## Main statements

* Exercise 5.102 (i), for any number of exponentials:
  `W(e_{λ₁}, …, e_{λ_m}) = e_{λ₁} ⋯ e_{λ_m} ∏_{i < j} (λ_j - λ_i)` (`BPCh5.wronskian_expChain`).
* Exercise 5.102 (ii): `W(h₀, …, h_{m-1}) = 1` (`BPCh5.wronskian_taylorChain`).
* Example 5.115: the Cauchy function of `y^{Δ^{n+1}} = 0` is `h_n(t, σ(s))`
  (`BPCh5.cauchyChain_zero`); Exercise 5.118 (i) is the case `n = 2`.
* Exercise 5.120 (i), for any order: the solution of `y^{Δ^{n+1}} = 1` with zero initial values
  at `t₀` is `h_{n+1}(t, t₀)` (`BPCh5.eq_taylorMono_of_isHSolutionF_one`).
-/

open Set Filter Topology BPCh3

namespace BPCh5

open TimeScale

variable {T : TimeScale}

/-! ### Exponentials (Exercise 5.102 (i)) -/

/-- The chain of `e_λ(·, t₀)`: `y^{Δ^i} = λ^i e_λ(·, t₀)`. -/
noncomputable def expChain (T : TimeScale) (l : ℂ) (t₀ : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  l ^ i * T.deltaExp (fun _ ↦ l) t t₀

theorem isDeltaChain_expChain {l : ℂ} (hl : T.IsRegressive fun _ ↦ l) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (m : ℕ) : IsDeltaChain T (expChain T l t₀) m := by
  intro k _ t ht
  have h := (T.hasDeltaDerivAt_deltaExp hl ht₀ (T.kappa_subset ht)).const_mul (l ^ k)
  have e : expChain T l t₀ (k + 1) t = l ^ k * (l * T.deltaExp (fun _ ↦ l) t t₀) := by
    simp only [expChain, pow_succ]; ring
  rw [e]
  exact h

/-- **Exercise 5.102 (i).** `W(e_{λ₁}, …, e_{λ_m}) = e_{λ₁} ⋯ e_{λ_m} ∏_{i < j} (λ_j - λ_i)`,
a Vandermonde determinant. -/
theorem wronskian_expChain {m : ℕ} (l : Fin m → ℂ) (t₀ t : ℝ) :
    wronskian m (fun j ↦ expChain T (l j) t₀) t =
      (∏ j, T.deltaExp (fun _ ↦ l j) t t₀) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (l j - l i) := by
  have hM : wronskMat m (fun j ↦ expChain T (l j) t₀) t =
      Matrix.transpose (Matrix.vandermonde l) * Matrix.diagonal fun j ↦ T.deltaExp (fun _ ↦ l j) t t₀ := by
    ext i j
    simp [wronskMat, expChain, Matrix.vandermonde, Matrix.mul_diagonal]
  rw [wronskian, hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde,
    Matrix.det_diagonal, mul_comm]

/-! ### Taylor monomials (Exercise 5.102 (ii), Example 5.115, Exercises 5.118 (i), 5.120 (i)) -/

/-- The chain of `h_j(·, s)`: `y^{Δ^i} = h_{j-i}(·, s)` for `i ≤ j` and `0` for `i > j`. -/
noncomputable def taylorChain (T : TimeScale) (j : ℕ) (s : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  if i ≤ j then taylorMono T (j - i) t s else 0

theorem isDeltaChain_taylorChain (j : ℕ) {s : ℝ} (hs : s ∈ T) (m : ℕ) :
    IsDeltaChain T (taylorChain T j s) m := by
  intro i _ t ht
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h := hasDeltaDerivAt_taylorMono (T := T) (j - i - 1) hs ht
    rw [show j - i - 1 + 1 = j - i by omega] at h
    have e : taylorChain T j s (i + 1) t = taylorMono T (j - i - 1) t s := by
      simp [taylorChain, show i + 1 ≤ j by omega, show j - (i + 1) = j - i - 1 by omega]
    rw [e]
    exact h.congr (T.kappa_subset ht) fun u _ ↦ by simp [taylorChain, hij.le]
  · have e : taylorChain T i s (i + 1) t = 0 := by simp [taylorChain]
    rw [e]
    exact (hasDeltaDerivAt_const T (1 : ℂ) t).congr (T.kappa_subset ht) fun u _ ↦ by
      simp [taylorChain, taylorMono_zero_apply]
  · have e : taylorChain T j s (i + 1) t = 0 := by simp [taylorChain, show ¬i + 1 ≤ j by omega]
    rw [e]
    exact (hasDeltaDerivAt_const T (0 : ℂ) t).congr (T.kappa_subset ht) fun u _ ↦ by
      simp [taylorChain, show ¬i ≤ j by omega]

/-- **Exercise 5.102 (ii).** `W(h₀(·, s), …, h_{m-1}(·, s)) = 1` everywhere: the Wronski matrix
is upper triangular with `h₀ = 1` on the diagonal. -/
theorem wronskian_taylorChain (m : ℕ) (s t : ℝ) :
    wronskian m (fun j ↦ taylorChain T j s) t = 1 := by
  rw [wronskian, Matrix.det_of_isUpperTriangular]
  · simp [wronskMat, taylorChain, taylorMono_zero_apply]
  · intro i j hji
    simp only [wronskMat, Matrix.of_apply, taylorChain]
    have : ¬(i : ℕ) ≤ j := not_le.mpr hji
    simp [this]

/-- `y^{Δ^{n+1}} = 0` (all coefficients zero) is regressive. -/
theorem isHRegressive_zero_coeff (n : ℕ) : IsHRegressive T n (fun _ _ ↦ (0 : ℂ)) :=
  (isHRegressive_iff fun _ ↦ isRdContinuous_const T _).mpr fun t _ ↦ by simp [regSum]

/-- `h_n(·, s)` solves `y^{Δ^{n+1}} = 0`. -/
theorem isHSolution_taylorChain (n : ℕ) {s : ℝ} (hs : s ∈ T) :
    IsHSolution T (n + 1) (fun _ _ ↦ (0 : ℂ)) (taylorChain T n s) :=
  ⟨isDeltaChain_taylorChain n hs _, fun t _ ↦ by simp [lOp, taylorChain]⟩

/-- **Example 5.115.** The Cauchy function of `y^{Δ^{n+1}} = 0` is `y(t, s) = h_n(t, σ(s))`
(with its derivatives). -/
theorem cauchyChain_zero (n : ℕ) {s : ℝ} (hs : s ∈ T) :
    ∀ k < n + 1, ∀ t ∈ T,
      cauchyChain T n (fun _ _ ↦ (0 : ℂ)) s k t = taylorChain T n (T.σ s) k t := by
  have hσ := T.sigma_mem hs
  obtain ⟨hY, hY0⟩ := isCauchyChain (isHRegressive_zero_coeff (T := T) (n + 1)) hs
  refine IsHSolution.eq_of_eq (isHRegressive_zero_coeff (n + 1)) hY
    (isHSolution_taylorChain n hσ) hσ fun k hk ↦ ?_
  rw [hY0 k hk]
  by_cases h : k = n
  · subst h; simp [taylorChain, taylorMono_zero_apply]
  · have e : n - k = (n - k - 1) + 1 := by omega
    simp only [h, ↓reduceIte, taylorChain, show k ≤ n by omega]
    rw [e, taylorMono_succ_self]

/-- **Exercise 5.118 (i).** The Cauchy function of `y^{ΔΔΔ} = 0` is `h₂(t, σ(s))`. -/
theorem cauchyChain_ex118_i {s : ℝ} (hs : s ∈ T) {t : ℝ} (ht : t ∈ T) :
    cauchyChain T 2 (fun _ _ ↦ (0 : ℂ)) s 0 t = taylorMono T 2 t (T.σ s) := by
  rw [cauchyChain_zero 2 hs 0 (by norm_num) t ht]
  simp [taylorChain]

/-- **Exercise 5.120 (i)** (any order). If `y^{Δ^{n+1}} = 1` and `y^{Δ^k}(t₀) = 0` for
`k ≤ n`, then `y = h_{n+1}(·, t₀)` (with its derivatives). For `n = 2` this is the book's
`y^{ΔΔΔ} = 1`, `y(t₀) = y^Δ(t₀) = y^{ΔΔ}(t₀) = 0`. -/
theorem eq_taylorMono_of_isHSolutionF_one (n : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {D : ℕ → ℝ → ℂ}
    (hD : IsHSolutionF T (n + 1) (fun _ _ ↦ 0) (fun _ ↦ 1) D) (h0 : ∀ k < n + 1, D k t₀ = 0) :
    ∀ k < n + 1, ∀ t ∈ T, D k t = taylorChain T (n + 1) t₀ k t := by
  have hE : IsHSolutionF T (n + 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (taylorChain T (n + 1) t₀) :=
    ⟨isDeltaChain_taylorChain _ ht₀ _, fun t _ ↦ by
      simp [lOp, taylorChain, taylorMono_zero_apply]⟩
  refine IsHSolutionF.eq_of_eq (isHRegressive_zero_coeff (n + 1)) (isRdContinuous_const T 1) hD
    hE ht₀ fun k hk ↦ ?_
  rw [h0 k hk]
  have e : n + 1 - k = (n - k) + 1 := by omega
  simp only [taylorChain, show k ≤ n + 1 by omega, ↓reduceIte]
  rw [e, taylorMono_succ_self]

end BPCh5
