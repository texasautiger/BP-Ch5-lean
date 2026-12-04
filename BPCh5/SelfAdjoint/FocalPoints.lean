/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.SelfAdjoint.Functional

/-!
# Focal points and positive definiteness (Bohner & Peterson, §5.3, 5.54–5.55)

## Main definitions

* `BPCh5.HasNoFocalPoints T P X a b` (Definition 5.54).

## Main statements

* `BPCh5.isPosDefFunctional_of_noFocalPoints` (Theorem 5.55).

## Implementation notes

* Definition 5.54 asks for `D = X (X^σ)⁻¹ P⁻¹ ≥ 0` on `[a, b]^κ`. We ask it on `[a, b)`: the value
  at `b` never enters `ℱ`. At a right-dense `a` with `X(a)` singular the book replaces `X⁻¹(a)` by
  the Moore–Penrose inverse; there `D(a)` does not enter `ℱ` either (`{a}` is a null set), and
  with Lean's `X⁻¹(a) = 0` the condition at `a` is vacuous. So our condition is weaker than the
  book's, and Theorem 5.55 is correspondingly stronger.
* Theorem 5.55 assumes `a < b` and `b ∈ T^κ`.
-/

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace BPCh5

open TimeScale BPCh3 BPCh4

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

/-- **Definition 5.54.** `X` has no focal points in `(a, b]`: `X` is invertible on `(a, b]` and
`D = X (X^σ)⁻¹ P⁻¹ ≥ 0` on `[a, b)`. -/
def HasNoFocalPoints (T : TimeScale) (P X : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop :=
  (∀ t ∈ T, a < t → t ≤ b → IsUnit (X t)) ∧
    ∀ t ∈ T, a ≤ t → t < b → (X t * (X (T.σ t))⁻¹ * (P t)⁻¹).PosSemidef

/-! ### Local behavior of `C¹_prd` functions -/

section Local

theorem exists_piece_lt {N : ℕ} {τ : ℕ → ℝ} (hmono : ∀ i < N, τ i ≤ τ (i + 1))
    {t : ℝ} (h0 : τ 0 ≤ t) (h1 : t < τ N) : ∃ i < N, τ i ≤ t ∧ t < τ (i + 1) := by
  classical
  have hex : ∃ k, t < τ k ∧ k ≤ N := ⟨N, h1, le_rfl⟩
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
  have hkpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hk1
      exact absurd h0 (not_le.mpr hk1)
    · exact h
  refine ⟨Nat.find hex - 1, by omega, ?_, by rw [Nat.sub_add_cancel hkpos]; exact hk1⟩
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simp only [not_and_or, not_lt] at hmin
  rcases hmin with h | h
  · exact h
  · omega

theorem mem_kappa_of_lt_mem {s e : ℝ} (hs : s ∈ T) (he : e ∈ T) (h : s < e) : s ∈ T.kappa :=
  ⟨hs, fun hg ↦ absurd (hg.1.2 he) (not_le.mpr h)⟩

/-- Near a point `t ∈ [a, c)`, a `C¹_prd` function agrees on `[t, e']` (`t < e'`) with a `C¹_rd`
function whose derivative at `t` is `u'(t)`. -/
theorem IsPiecewiseC1rdM.local {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (hu : IsPiecewiseC1rdM T u u' a c) (ht : t ∈ T) (h1 : a ≤ t) (h2 : t < c) :
    ∃ (v v' : ℝ → Matrix n Unit 𝕂) (e' : ℝ), t < e' ∧ e' ∈ T ∧ T.IsRdContinuous v' ∧
      (∀ s ∈ T.kappa, HasMDerivAt T v (v' s) s) ∧ (∀ s ∈ T, t ≤ s → s ≤ e' → u s = v s) ∧
      u' t = v' t := by
  obtain ⟨N, τ, v, v', h0, hN, hT, hmono, hI, hp⟩ := hu.data T
  obtain ⟨i, hi, hi1, hi2⟩ := exists_piece_lt hmono (h0 ▸ h1) (hN ▸ h2)
  obtain ⟨hrd, hd, huv, hu'v⟩ := hp i hi
  exact ⟨v i, v' i, τ (i + 1), hi2, hT _ hi, hrd, hd,
    fun s hs hs1 hs2 ↦ huv s hs (hi1.trans hs1) hs2, hu'v t ht hi1 hi2⟩

/-- At a right-scattered point, the derivative of a `C¹_prd` function is the difference
quotient. -/
theorem IsPiecewiseC1rdM.deriv_of_isRightScattered {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (hu : IsPiecewiseC1rdM T u u' a c) (ht : t ∈ T) (h1 : a ≤ t) (h2 : t < c)
    (hrs : T.IsRightScattered t) : u' t = (T.μ t)⁻¹ • (u (T.σ t) - u t) := by
  obtain ⟨v, v', e', hte, he', -, hd, huv, hu't⟩ := hu.local ht h1 h2
  have hκ := mem_kappa_of_lt_mem ht he' hte
  have hc := (continuousOn_of_hasMDerivAt_kappa hd) t ht
  rw [hu't, ← (hd t hκ).mDeriv_eq hκ, (hasMDerivAt_of_isRightScattered hrs hc).mDeriv_eq hκ,
    huv t ht le_rfl hte.le, huv _ (T.sigma_mem ht) (T.le_sigma t) (T.sigma_le_of_lt he' hte)]

/-- A `C¹_prd` function is right-continuous at points of `[a, c)`. -/
theorem IsPiecewiseC1rdM.tendsto_right {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (hu : IsPiecewiseC1rdM T u u' a c) (ht : t ∈ T) (h1 : a ≤ t) (h2 : t < c) :
    Tendsto u (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 (u t)) := by
  obtain ⟨v, v', e', hte, he', -, hd, huv, -⟩ := hu.local ht h1 h2
  have hc := ((continuousOn_of_hasMDerivAt_kappa hd) t ht).tendsto.mono_left
    (nhdsWithin_mono t (inter_subset_left (t := Ioi t)))
  rw [huv t ht le_rfl hte.le]
  refine hc.congr' ?_
  have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi t] t, s < e' :=
    nhdsWithin_le_nhds (Iio_mem_nhds hte)
  filter_upwards [hev, self_mem_nhdsWithin] with s hs1 hs2
  exact (huv s hs2.1 (le_of_lt hs2.2) hs1.le).symm

end Local

end BPCh5
