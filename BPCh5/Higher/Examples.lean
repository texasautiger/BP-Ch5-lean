/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.Higher.Leading
import TimeScales.Examples

/-!
# Examples of regressivity (Bohner & Peterson, §5.5, Example 5.92 and Exercise 5.93)

## Main statements

* Example 5.92: `BPCh5.isHRegressive_reals` and `BPCh5.isHRegressive_integers_iff`.
* Exercise 5.93 (i): `y^{ΔΔ} = y` on `ℤ` is not regressive (`BPCh5.not_isHRegressive_ex93_i`).
* Exercise 5.93 (ii): `y^{ΔΔ} = y^σ` is regressive on every time scale
  (`BPCh5.isHRegressive_ex93_ii`).
* Exercise 5.93 (iii): `∑_{k=0}^n t^k y^{Δ^{n-k}} = 0` on `2^ℕ₀` is regressive iff `n` is even
  (`BPCh5.isHRegressive_ex93_iii_iff`).

Exercise 5.93 (iv) is not formalized: its equation is unreadable in our copy of the text.
-/

open Set Filter Topology

namespace BPCh5

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}

/-- **Example 5.92** (`T = ℝ`). Every equation (5.85) with rd-continuous coefficients is
regressive on `ℝ`, since `μ = 0`. -/
theorem isHRegressive_reals {a : ℕ → ℝ → 𝕂} (ha : ∀ j, reals.IsRdContinuous (a j)) :
    IsHRegressive reals n a := by
  refine (isHRegressive_iff ha).mpr fun t _ ↦ ?_
  rw [regSum, mu_reals, Finset.sum_eq_zero fun j hj ↦ by
    rw [RCLike.ofReal_zero, neg_zero, zero_pow (by have := Finset.mem_range.mp hj; omega),
      zero_mul], add_zero]
  exact one_ne_zero

/-- **Example 5.92** (`T = ℤ`). On `ℤ`, `μ = 1` and (5.87) reads `1 + ∑_{i=1}^n (-1)^i p_i ≠ 0`. -/
theorem isHRegressive_integers_iff {a : ℕ → ℝ → 𝕂} (ha : ∀ j, integers.IsRdContinuous (a j)) :
    IsHRegressive integers n a ↔
      ∀ m : ℤ, 1 + ∑ j ∈ Finset.range n, (-1 : 𝕂) ^ (n - j) * a j m ≠ 0 := by
  rw [isHRegressive_iff ha, kappa_integers]
  constructor
  · intro h m
    have := h m (intCast_mem_integers m)
    rwa [regSum, mu_integers, RCLike.ofReal_one] at this
  · rintro h _ ⟨m, rfl⟩
    rw [regSum, mu_integers, RCLike.ofReal_one]
    exact h m

/-- **Exercise 5.93 (i).** `y^{ΔΔ} = y` (coefficients `a₀ = -1`, `a₁ = 0`) is not regressive
on `ℤ`. -/
theorem not_isHRegressive_ex93_i :
    ¬IsHRegressive integers 2 (fun j _ ↦ if j = 0 then (-1 : ℝ) else 0) := by
  rw [isHRegressive_integers_iff fun j ↦ isRdContinuous_const _ _]
  intro h
  exact h 0 (by norm_num [Finset.sum_range_succ])

/-- The equation of Exercise 5.93 (ii): with `a₀ = -1`, `a₁ = -μ`, `L y = y^{ΔΔ} - y^σ`. -/
theorem lOp_ex93_ii (T : TimeScale) (D : ℕ → ℝ → ℝ) (t : ℝ) :
    lOp 2 (fun j t ↦ if j = 0 then -1 else -T.μ t) D t = D 2 t - (D 0 t + T.μ t * D 1 t) := by
  simp [lOp, Finset.sum_range_succ]
  ring

/-- **Exercise 5.93 (ii).** `y^{ΔΔ} = y^σ` is regressive on every time scale: here
`1 + ∑ (-μ)^i p_i = 1 - μ^2 + μ^2 = 1`. -/
theorem isHRegressive_ex93_ii (T : TimeScale) :
    IsHRegressive T 2 (fun j t ↦ if j = 0 then (-1 : ℝ) else -T.μ t) := by
  refine (isHRegressive_iff fun j ↦ ?_).mpr fun t _ ↦ ?_
  · by_cases hj : j = 0
    · simpa [hj] using isRdContinuous_const T (-1 : ℝ)
    · simpa [hj] using T.isRdContinuous_mu.neg
  · simp [regSum, Finset.sum_range_succ]
    ring_nf
    norm_num

/-- `1 + ∑_{j<n} x^{n-j} = ∑_{i=0}^n x^i`. -/
theorem one_add_sum_pow_sub (x : ℝ) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, x ^ (n - j) = ∑ i ∈ Finset.range (n + 1), x ^ i := by
  rw [Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [← Finset.sum_range_reflect (fun i ↦ x ^ (i + 1)) n]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have := Finset.mem_range.mp hj
    rw [show n - 1 - j + 1 = n - j by omega]

/-- **Exercise 5.93 (iii).** On `T = 2^ℕ₀`, `∑_{k=0}^n t^k y^{Δ^{n-k}} = 0`
(coefficients `a_j(t) = t^{n-j}`) is regressive iff `n` is even. Here `μ(t) = t`, so (5.87) reads
`∑_{i=0}^n (-t^2)^i ≠ 0`, which fails at `t = 1` exactly when `n` is odd. -/
theorem isHRegressive_ex93_iii_iff :
    IsHRegressive (qNumbers 2 one_lt_two) n (fun j t ↦ t ^ (n - j)) ↔ Even n := by
  set T := qNumbers 2 one_lt_two
  have hκ : T.kappa = (T : Set ℝ) := T.kappa_eq_self_of_no_max (by
    rintro _ ⟨k, rfl⟩
    exact ⟨2 ^ (k + 1), pow_mem_qNumbers _ _, pow_lt_pow_right₀ one_lt_two k.lt_succ_self⟩)
  -- the regressivity expression at `t = 2^k`
  have hreg : ∀ k : ℕ, regSum n (T.μ (2 ^ k)) (fun j ↦ ((2 : ℝ) ^ k) ^ (n - j)) =
      ∑ i ∈ Finset.range (n + 1), (-((2 : ℝ) ^ k) ^ 2) ^ i := by
    intro k
    rw [regSum, mu_qNumbers, ← one_add_sum_pow_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.ofReal_real_eq_id, id, ← mul_pow]
    ring_nf
  -- `∑_{i ≤ n} x^i ≠ 0 ↔ x^{n+1} ≠ 1` for `x = -s`, `s > 0`
  have hgeom : ∀ s : ℝ, 0 < s →
      (∑ i ∈ Finset.range (n + 1), (-s) ^ i ≠ 0 ↔ (-s) ^ (n + 1) ≠ 1) := by
    intro s hs
    have h := geom_sum_mul (-s) (n + 1)
    have hne : -s - 1 ≠ 0 := by linarith
    constructor
    · intro hsum h1
      rw [h1, sub_self] at h
      exact hsum ((mul_eq_zero.mp h).resolve_right hne)
    · intro h1 hsum
      rw [hsum, zero_mul] at h
      exact h1 (sub_eq_zero.mp h.symm)
  rw [isHRegressive_iff fun j ↦ .of_continuous (continuous_pow _), hκ]
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have := h 1 ⟨0, pow_zero 2⟩
    rw [show (1 : ℝ) = 2 ^ 0 from (pow_zero 2).symm, hreg 0, pow_zero, one_pow,
      hgeom 1 one_pos] at this
    exact this ((hodd.add_one).neg_one_pow)
  · rintro he _ ⟨k, rfl⟩
    have hs : 0 < ((2 : ℝ) ^ k) ^ 2 := by positivity
    simp only
    rw [hreg k, hgeom _ hs, (he.add_one).neg_pow]
    have : 0 < (((2 : ℝ) ^ k) ^ 2) ^ (n + 1) := by positivity
    linarith
