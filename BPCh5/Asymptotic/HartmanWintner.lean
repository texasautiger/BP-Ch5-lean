/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.Asymptotic.Transform

/-!
# The explicit `Q` of Theorem 5.83 solves (5.74) (Bohner & Peterson, §5.4)

For `i ≠ j` let `w_ji = e_{λ_i ⊖ λ_j}(·, t₀)` (`BPCh5.levW T lam t₀ j i`) and
`g_ij(τ) = v_ij(τ) / ((1 + μ(τ) λ_j(τ)) w_ji(σ(τ)))`. The book defines
`q_ij(t) = w_ji(t) ∫_{t₀}^t g_ij(τ) Δτ` in case (5.71) and
`q_ij(t) = -w_ji(t) ∫_t^∞ g_ij(τ) Δτ` in case (5.72), and `q_ii = 0`.

## Main statements

* `BPCh5.hasDeltaDerivAt_levW_mul`: the product-rule computation in the proof of Theorem 5.83,
  `(w_ji F)^Δ = v_ij + λ_i q_ij - λ_j q_ij^σ` whenever `F^Δ = g_ij`.
* `BPCh5.hasDeltaDerivAt_qEntry_Ico`, `BPCh5.hasDeltaDerivAt_qEntry_Ici`: the two cases.
* `BPCh5.hasMDerivAt_qMat`: `Q` solves (5.74), `Q^Δ = V - diag V + Λ Q - Q^σ Λ`.
-/

open Set Filter Topology MeasureTheory Matrix

namespace BPCh5

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale} {lam : n → ℝ → 𝕂} {t₀ : ℝ}

/-- The integrand `g_ij(τ) = v_ij(τ) / ((1 + μ(τ) λ_j(τ)) w_ji(σ(τ)))` of Theorem 5.83. -/
noncomputable def qKernel (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) (V : ℝ → Matrix n n 𝕂)
    (i j : n) (τ : ℝ) : 𝕂 :=
  V τ i j / ((1 + T.μ τ • lam j τ) * levW T lam t₀ j i (T.σ τ))

omit [Fintype n] [DecidableEq n] in
theorem levW_ne_zero (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T) (i j : n) {t : ℝ}
    (ht : t ∈ T) : levW T lam t₀ j i t ≠ 0 :=
  sExp_ne_zero ((hlam i).circleSub (hlam j)) ht₀ ht

omit [Fintype n] [DecidableEq n] in
theorem continuousOn_levW (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T) (i j : n) :
    ContinuousOn (levW T lam t₀ j i) T :=
  T.continuousOn_of_hasDeltaDerivAt fun _ ht ↦
    hasDeltaDerivAt_sExp ((hlam i).circleSub (hlam j)) ht₀ ht

omit [DecidableEq n] in
theorem isRdContinuous_qKernel (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (i j : n) :
    T.IsRdContinuous (qKernel T lam t₀ V i j) := by
  have hw : T.IsRdContinuous fun τ ↦ (levW T lam t₀ j i τ)⁻¹ :=
    .of_continuousOn ((continuousOn_levW hlam ht₀ i j).inv₀ fun t ht ↦
      levW_ne_zero hlam ht₀ i j ht)
  refine (((isRdContinuous_matrix_iff.mp hV i j).mul (rd_inv_one_add_mu (hlam j))).mul
    hw.sigmaComp).congr fun τ hτ ↦ ?_
  simp only [qKernel, TimeScale.sigmaComp, div_eq_mul_inv, mul_inv, mul_assoc]

omit [Fintype n] [DecidableEq n] in
/-- **The product-rule step of Theorem 5.83.** If `F^Δ(t) = g_ij(t)`, then `q = w_ji F` satisfies
`q^Δ(t) = v_ij(t) + λ_i(t) q(t) - λ_j(t) q(σ(t))`. -/
theorem hasDeltaDerivAt_levW_mul (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (i j : n) {F : ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (hF : T.HasDeltaDerivAt F (qKernel T lam t₀ V i j t) t) :
    T.HasDeltaDerivAt (fun s ↦ levW T lam t₀ j i s * F s)
      (V t i j + lam i t * (levW T lam t₀ j i t * F t) -
        lam j t * (levW T lam t₀ j i (T.σ t) * F (T.σ t))) t := by
  have htT := T.kappa_subset ht
  have hp := (hlam i).circleSub (hlam j)
  have hw := hasDeltaDerivAt_sExp hp ht₀ ht
  have hq := hw.mul hF htT
  have hb := (hlam j).one_add_mu_smul_ne_zero htT
  have hwσ := levW_ne_zero hlam ht₀ i j (T.sigma_mem htT)
  have hFσ := hF.apply_sigma htT
  have hwσ' := sExp_sigma hp ht₀ htT
  suffices hD : V t i j + lam i t * (levW T lam t₀ j i t * F t) -
      lam j t * (levW T lam t₀ j i (T.σ t) * F (T.σ t)) =
      T.circleSub (lam i) (lam j) t * sExp T (T.circleSub (lam i) (lam j)) t t₀ * F t +
        sExp T (T.circleSub (lam i) (lam j)) (T.σ t) t₀ * qKernel T lam t₀ V i j t by
    rw [hD]; exact hq
  change sExp T (T.circleSub (lam i) (lam j)) (T.σ t) t₀ ≠ 0 at hwσ
  simp only [levW]
  rw [hFσ]
  simp only [qKernel, levW]
  rw [hwσ'] at hwσ ⊢
  rw [T.circleSub_apply _ _ hb] at hwσ ⊢
  generalize sExp T (T.circleSub (lam i) (lam j)) t t₀ = W at hwσ ⊢
  simp only [RCLike.real_smul_eq_coe_mul] at hb hwσ ⊢
  rw [show 1 + (T.μ t : 𝕂) * ((lam i t - lam j t) / (1 + (T.μ t : 𝕂) * lam j t)) =
    (1 + (T.μ t : 𝕂) * lam i t) / (1 + (T.μ t : 𝕂) * lam j t) by field_simp; ring] at hwσ ⊢
  have hW : W ≠ 0 := right_ne_zero_of_mul hwσ
  have hd : 1 + (T.μ t : 𝕂) * lam i t ≠ 0 := by
    intro h; apply hwσ; rw [h, zero_div, zero_mul]
  generalize (T.μ t : 𝕂) = m at *
  generalize lam i t = a at *
  generalize lam j t = b at *
  generalize V t i j = v
  generalize F t = f
  rw [div_mul_eq_mul_div, mul_div_assoc] at *
  have hd' : 1 + a * m ≠ 0 := by rwa [mul_comm]
  have hb' : 1 + b * m ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

omit [DecidableEq n] in
/-- **Theorem 5.83, case (5.71).** `q_ij(t) = w_ji(t) ∫_{t₀}^t g_ij(τ) Δτ` satisfies
`q_ij^Δ = v_ij + λ_i q_ij - λ_j q_ij^σ`. -/
theorem hasDeltaDerivAt_qEntry_Ico (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (i j : n) {t : ℝ} (ht : t ∈ T.kappa) :
    let q := fun s ↦ levW T lam t₀ j i s * T.deltaIntegral (qKernel T lam t₀ V i j) t₀ s
    T.HasDeltaDerivAt q (V t i j + lam i t * q t - lam j t * q (T.σ t)) t :=
  hasDeltaDerivAt_levW_mul hlam ht₀ i j ht
    (T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_qKernel hlam ht₀ hV i j) ht₀
      (T.kappa_subset ht))

omit [DecidableEq n] in
/-- **Theorem 5.83, case (5.72).** If `g_ij` is integrable on `[t₀, ∞)`, then
`q_ij(t) = -w_ji(t) ∫_t^∞ g_ij(τ) Δτ` satisfies `q_ij^Δ = v_ij + λ_i q_ij - λ_j q_ij^σ`. -/
theorem hasDeltaDerivAt_qEntry_Ici (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (i j : n)
    (hi : IntegrableOn (qKernel T lam t₀ V i j) (Ici t₀) T.deltaMeasure) {t : ℝ}
    (ht : t ∈ T.kappa) :
    let q := fun s ↦ levW T lam t₀ j i s * -T.deltaIntegralIci (qKernel T lam t₀ V i j) s
    T.HasDeltaDerivAt q (V t i j + lam i t * q t - lam j t * q (T.σ t)) t := by
  have h := (hasDeltaDerivAt_deltaIntegralIci (isRdContinuous_qKernel hlam ht₀ hV i j) ht₀
    (T.kappa_subset ht) hi).neg
  rw [neg_neg] at h
  exact hasDeltaDerivAt_levW_mul hlam ht₀ i j ht h

/-- The matrix `Q` with `q_ii = 0` and `q_ij = w_ji F_ij` for `i ≠ j`. -/
noncomputable def qMat (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) (F : n → n → ℝ → 𝕂)
    (t : ℝ) : Matrix n n 𝕂 :=
  Matrix.of fun i j ↦ if i = j then 0 else levW T lam t₀ j i t * F i j t

/-- **(5.74) for the explicit `Q` of Theorem 5.83.** If `F_ij^Δ = g_ij` for every `i ≠ j` (with
`F_ij = ∫_{t₀}^t g_ij` in case (5.71) and `F_ij = -∫_t^∞ g_ij` in case (5.72)), then
`Q^Δ = V - diag V + Λ Q - Q^σ Λ`. -/
theorem hasMDerivAt_qMat (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} {F : n → n → ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (hF : ∀ i j, i ≠ j → T.HasDeltaDerivAt (F i j) (qKernel T lam t₀ V i j t) t) :
    HasMDerivAt T (qMat T lam t₀ F) (V t - diagonal (fun k ↦ V t k k) +
      diagonal (fun k ↦ lam k t) * qMat T lam t₀ F t -
      qMat T lam t₀ F (T.σ t) * diagonal (fun k ↦ lam k t)) t := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa [qMat] using T.hasDeltaDerivAt_const (0 : 𝕂) t
  · simpa [qMat, hij, diagonal_mul, mul_diagonal, diagonal_apply_ne _ hij, mul_comm] using
      hasDeltaDerivAt_levW_mul hlam ht₀ i j ht (hF i j hij)

end BPCh5
