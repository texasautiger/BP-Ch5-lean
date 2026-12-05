/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.Asymptotic.Levinson

/-!
# Preliminary transformations (Bohner & Peterson, §5.4, third part)

We study `X^Δ = [B(t) + R(t)] X` (5.66), where `B = Λ + V` in the book, through the
transformation `x = [I + Q(t)] w` with `Q(t) → 0`.

## Main statements

* Lemma 5.79: `BPCh5.exists_asymp_of_transform`.
* Theorem 5.80: `BPCh5.exists_asymp_of_integral`.
* Theorem 5.81: `BPCh5.exists_asymp_of_diagonalizing`.

## Implementation notes

The inverse `(I + Q^σ(t))⁻¹` only exists for large `t`. To apply Levinson's lemma, which needs an
rd-continuous perturbation on all of `T`, we replace the inverse by `BPCh5.clampInv`, a continuous
function that agrees with `M ↦ (I + M)⁻¹` near `0`.
-/

open Set Filter Topology MeasureTheory Matrix

namespace BPCh5

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale}

/-! ### A continuous substitute for `(I + M)⁻¹` -/

section Clamp

omit [DecidableEq n] in
/-- The entrywise `ℓ¹` norm `∑ⱼ ∑ₖ |M_jk|`. -/
def entrySum (M : Matrix n n 𝕂) : ℝ := ∑ j, ∑ k, ‖M j k‖

omit [DecidableEq n] in
theorem entrySum_nonneg (M : Matrix n n 𝕂) : 0 ≤ entrySum M := by
  unfold entrySum; positivity

omit [DecidableEq n] in
theorem continuous_entrySum : Continuous (entrySum : Matrix n n 𝕂 → ℝ) :=
  continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp (continuous_apply j)).norm

omit [DecidableEq n] in
theorem entrySum_smul (c : ℝ) (M : Matrix n n 𝕂) : entrySum (c • M) = |c| * entrySum M := by
  simp only [entrySum, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

/-- If `∑ |N_jk| < 1`, then `I + N` is invertible. -/
theorem isUnit_one_add_of_entrySum_lt {N : Matrix n n 𝕂} (h : entrySum N < 1) :
    IsUnit (1 + N) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [add_mulVec, one_mulVec] at h0
  have hv' : v = -(N *ᵥ v) := eq_neg_of_add_eq_zero_left h0
  have hle : ‖v‖ ≤ entrySum N * ‖v‖ := by
    calc ‖v‖ = ‖N *ᵥ v‖ := by conv_lhs => rw [hv', norm_neg]
      _ ≤ _ := norm_mulVec_le_sum N v
  have h0' : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact hv (norm_eq_zero.mp h0')

/-- If `∑ |N_jk| ≤ 1/2`, then every entry of `(I + N)⁻¹` has absolute value at most `2`. -/
theorem norm_inv_one_add_apply_le {N : Matrix n n 𝕂} (h : entrySum N ≤ 1 / 2) (j k : n) :
    ‖(1 + N)⁻¹ j k‖ ≤ 2 := by
  have hu := isUnit_one_add_of_entrySum_lt (N := N) (by linarith)
  set u := (1 + N)⁻¹ *ᵥ Pi.single k 1 with hudef
  have h1 : u + N *ᵥ u = Pi.single k 1 := by
    have h2 : (1 + N) *ᵥ u = Pi.single k 1 := by
      rw [hudef, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), one_mulVec]
    rwa [add_mulVec, one_mulVec] at h2
  have hk : ‖(Pi.single k (1 : 𝕂) : n → 𝕂)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    by_cases h : i = k <;> simp [h]
  have hNu : ‖N *ᵥ u‖ ≤ 1 / 2 * ‖u‖ :=
    (norm_mulVec_le_sum N u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hu2 : ‖u‖ ≤ 2 := by
    have : ‖u‖ ≤ ‖(Pi.single k (1 : 𝕂) : n → 𝕂)‖ + ‖N *ᵥ u‖ := by
      calc ‖u‖ = ‖(Pi.single k (1 : 𝕂) : n → 𝕂) - N *ᵥ u‖ := by rw [← h1, add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have he : (1 + N)⁻¹ j k = u j := by simp [hudef]
  rw [he]
  exact (norm_le_pi_norm u j).trans hu2

/-- A continuous function that equals `(I + M)⁻¹` when `∑ |M_jk| ≤ 1/2`. -/
noncomputable def clampInv (M : Matrix n n 𝕂) : Matrix n n 𝕂 :=
  (1 + ((1 / 2) / max (1 / 2) (entrySum M)) • M)⁻¹

theorem clampInv_eq {M : Matrix n n 𝕂} (h : entrySum M ≤ 1 / 2) : clampInv M = (1 + M)⁻¹ := by
  rw [clampInv, max_eq_left h, div_self (by norm_num), one_smul]

theorem continuous_clampInv : Continuous (clampInv : Matrix n n 𝕂 → Matrix n n 𝕂) := by
  have hc : Continuous fun M : Matrix n n 𝕂 ↦ (1 / 2 : ℝ) / max (1 / 2) (entrySum M) :=
    continuous_const.div ((continuous_const.max continuous_entrySum :
      Continuous fun M : Matrix n n 𝕂 ↦ max (1 / 2 : ℝ) (entrySum M))) fun M ↦
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne'
  have hg : Continuous fun M : Matrix n n 𝕂 ↦ 1 + ((1 / 2) / max (1 / 2) (entrySum M)) • M :=
    continuous_const.add (hc.smul continuous_id)
  refine continuous_iff_continuousAt.mpr fun M ↦ ?_
  have hsmall : entrySum (((1 / 2 : ℝ) / max (1 / 2) (entrySum M)) • M) < 1 := by
    rw [entrySum_smul, abs_of_nonneg (by positivity)]
    have hmax : 0 < max (1 / 2 : ℝ) (entrySum M) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
    rw [div_mul_eq_mul_div, div_lt_one hmax]
    calc 1 / 2 * entrySum M ≤ 1 / 2 * max (1 / 2) (entrySum M) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
      _ < max (1 / 2) (entrySum M) := by linarith
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_entrySum_lt hsmall)
  refine (continuousAt_matrix_inv _ ?_).comp hg.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hdet)

end Clamp

/-! ### Growth conditions -/

section Growth

variable {lam : n → ℝ → 𝕂} {t₀ : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem rd_inv_one_add_mu {p : ℝ → 𝕂} (hp : T.IsRegressive p) :
    T.IsRdContinuous (fun τ ↦ (1 + T.μ τ • p τ)⁻¹) :=
  ((isRdContinuous_const T 1).add (T.isRdContinuous_mu.smul hp.circleMinus.rdContinuous)).congr
    fun _ hτ ↦ T.one_add_mu_smul_circleMinus _ (hp.one_add_mu_smul_ne_zero hτ)

omit [DecidableEq n] in
/-- The growth integrand `|M_jk| / |1 + μ λ_i|` is integrable on `[a, ∞)` as soon as it is
dominated there by an integrable function. -/
theorem integrableOn_growth_of_le (hlam : ∀ k, T.IsRegressive (lam k)) {M : ℝ → Matrix n n 𝕂}
    (hM : T.IsRdContinuous M) (i j k : n) {a : ℝ} {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ici a) T.deltaMeasure)
    (hle : ∀ τ ∈ T, a ≤ τ → ‖M τ j k / (1 + T.μ τ • lam i τ)‖ ≤ b τ) :
    IntegrableOn (fun τ ↦ ‖M τ j k / (1 + T.μ τ • lam i τ)‖) (Ici a) T.deltaMeasure := by
  let : MeasurableSpace 𝕂 := borel _
  have : BorelSpace 𝕂 := ⟨rfl⟩
  have hg : T.IsRdContinuous (fun τ ↦ M τ j k / (1 + T.μ τ • lam i τ)) := by
    simp only [div_eq_mul_inv]
    exact (isRdContinuous_matrix_iff.mp hM j k).mul (rd_inv_one_add_mu (hlam i))
  exact (integrableOn_Ici_of_norm_le hg hb hle).norm

omit [DecidableEq n] in
theorem norm_mul_apply_div_le (A B : Matrix n n 𝕂) (c : 𝕂) {α : ℝ}
    (hA : ∀ j a, ‖A j a‖ ≤ α) (j k : n) :
    ‖(A * B) j k / c‖ ≤ α * ∑ a, ‖B a k / c‖ := by
  rw [Matrix.mul_apply, Finset.sum_div, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA j a) (norm_nonneg _)

omit [DecidableEq n] in
theorem norm_mul_apply_div_le' (B A : Matrix n n 𝕂) (c : 𝕂) {α : ℝ}
    (hA : ∀ a k, ‖A a k‖ ≤ α) (j k : n) :
    ‖(B * A) j k / c‖ ≤ α * ∑ a, ‖B j a / c‖ := by
  rw [Matrix.mul_apply, Finset.sum_div, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [mul_div_right_comm, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hA a k) (norm_nonneg _)

omit [Fintype n] [DecidableEq n] in
/-- The dichotomy condition (5.61) is inherited by any later initial point. -/
theorem LevinsonDichotomy.mono (hlam : ∀ k, T.IsRegressive (lam k)) (h : LevinsonDichotomy T lam t₀)
    (ht₀ : t₀ ∈ T) {t₁ : ℝ} (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁) : LevinsonDichotomy T lam t₁ := by
  obtain ⟨K, m, hm, hd⟩ := h
  have hw : ∀ i j, ∀ t ∈ T, levW T lam t₁ i j t =
      levW T lam t₀ i j t * sExp T (T.circleSub (lam j) (lam i)) t₀ t₁ := fun i j t ht ↦
    (sExp_mul_sExp ((hlam j).circleSub (hlam i)) ht₁ ht₀ ht).symm
  have hc : ∀ i j, sExp T (T.circleSub (lam j) (lam i)) t₀ t₁ ≠ 0 := fun i j ↦
    sExp_ne_zero ((hlam j).circleSub (hlam i)) ht₁ ht₀
  have hratio : ∀ i j, ∀ s ∈ T, ∀ t ∈ T,
      levW T lam t₁ i j s / levW T lam t₁ i j t = levW T lam t₀ i j s / levW T lam t₀ i j t :=
    fun i j s hs t ht ↦ by rw [hw i j s hs, hw i j t ht, mul_div_mul_right _ _ (hc i j)]
  refine ⟨K, m, hm, fun i j hij ↦ ?_⟩
  rcases hd i j hij with ha | hb
  · refine Or.inl ⟨?_, fun s hs t ht h₁s hst ↦ ?_⟩
    · have h := ha.1.mul_const (sExp T (T.circleSub (lam j) (lam i)) t₀ t₁)
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self (T : Set ℝ))] with t ht
      exact (hw i j t ht).symm
    · rw [hratio i j s hs t ht]
      exact ha.2 s hs t ht (h₀₁.trans h₁s) hst
  · refine Or.inr fun s hs t ht h₁s hst ↦ ?_
    rw [hratio i j s hs t ht]
    exact hb s hs t ht (h₀₁.trans h₁s) hst

end Growth

/-! ### Lemma 5.79 -/

section Transform

variable {lam : n → ℝ → 𝕂} {t₀ : ℝ}

/-- **Lemma 5.79.** Let `Q` be differentiable with `Q(t) → 0`, and suppose that for large `t`
`(I + Q^σ) Λ + S = B (I + Q) - Q^Δ`, i.e. `P = Λ + (I + Q^σ)⁻¹ S` in (5.68) (with `B = Λ + V`
in the book). If `Λ = diag{λ_k}` satisfies the dichotomy condition and `S` and `R` satisfy the
growth condition, then `X^Δ = [B(t) + R(t)] X` has a solution `X(t) = [I + o(1)] e_Λ(t, t₀)`. -/
theorem exists_asymp_of_transform (hlam : ∀ k, T.IsRegressive (lam k))
    {B R S Q Q' : ℝ → Matrix n n 𝕂} (hR : T.IsRdContinuous R) (hS : T.IsRdContinuous S)
    (ht₀ : t₀ ∈ T) (hT : ¬BddAbove (T : Set ℝ)) (hQ : ∀ t ∈ T, HasMDerivAt T Q (Q' t) t)
    (hQ0 : Tendsto Q (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0))
    (hP : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
      (1 + Q (T.σ t)) * diagonal (fun k ↦ lam k t) + S t = B t * (1 + Q t) - Q' t)
    (hdich : LevinsonDichotomy T lam t₀) (hSg : GrowthCondition T lam S t₀)
    (hRg : GrowthCondition T lam R t₀) :
    ∃ W : ℝ → Matrix n n 𝕂,
      (∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
        HasMDerivAt T (fun r ↦ W r * mExp T (fun r ↦ diagonal fun k ↦ lam k r) r t₀)
          ((B t + R t) * (W t * mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀)) t) ∧
      Tendsto W (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) := by
  classical
  set F := atTop ⊓ 𝓟 (T : Set ℝ) with hF
  set Λ : ℝ → Matrix n n 𝕂 := fun r ↦ diagonal fun k ↦ lam k r with hΛdef
  have hΛ : IsMRegressive T Λ := isMRegressive_diagonal hlam
  have hFT : ∀ᶠ t in F, t ∈ T := mem_inf_of_right (mem_principal_self _)
  have hQc : ContinuousOn Q (T : Set ℝ) := fun t ht ↦ (hQ t ht).continuousWithinAt ht
  have hQrd : T.IsRdContinuous Q := IsRdContinuous.of_continuousOn hQc
  have hQσ : T.IsRdContinuous (fun t ↦ Q (T.σ t)) := hQrd.sigmaComp
  have hσF : Tendsto T.σ F F := tendsto_inf.mpr
    ⟨(tendsto_atTop_mono T.le_sigma tendsto_id).mono_left inf_le_left,
      tendsto_principal.mpr (hFT.mono fun t ht ↦ T.sigma_mem ht)⟩
  have hQσ0 : Tendsto (fun t ↦ Q (T.σ t)) F (𝓝 0) := hQ0.comp hσF
  have hsmall : ∀ᶠ t in F, entrySum (Q (T.σ t)) ≤ 1 / 2 ∧ ∀ j k, ‖Q t j k‖ ≤ 1 := by
    have h1 : Tendsto (fun t ↦ entrySum (Q (T.σ t))) F (𝓝 0) := by
      have := (continuous_entrySum.tendsto (0 : Matrix n n 𝕂)).comp hQσ0
      simpa [entrySum, Function.comp_def] using this
    have h2 : ∀ j k, Tendsto (fun t ↦ ‖Q t j k‖) F (𝓝 0) := fun j k ↦ by
      have := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ0 j) k
      simpa using this.norm
    filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun k ↦
        (h2 j k).eventually (ge_mem_nhds one_pos)] with t h1 h2 using ⟨h1, h2⟩
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_inf_principal.mp hsmall)
  obtain ⟨t₁, ht₁, ht₁'⟩ := not_bddAbove_iff.mp hT (max a t₀)
  have h₀₁ : t₀ ≤ t₁ := (le_max_right _ _).trans ht₁'.le
  have hsm : ∀ t ∈ T, t₁ ≤ t → entrySum (Q (T.σ t)) ≤ 1 / 2 ∧ ∀ j k, ‖Q t j k‖ ≤ 1 :=
    fun t ht h ↦ ha t ((le_max_left _ _).trans (ht₁'.le.trans h)) ht
  -- the transformed perturbation
  set Rh : ℝ → Matrix n n 𝕂 := fun t ↦ clampInv (Q (T.σ t)) * (S t + R t * (1 + Q t)) with hRh
  have hRhrd : T.IsRdContinuous Rh :=
    (hQσ.comp_continuous continuous_clampInv).mul
      (hS.add (hR.mul ((isRdContinuous_const T 1).add hQrd)))
  have hRhg : GrowthCondition T lam Rh t₁ := by
    intro i j k
    set c : ℝ → 𝕂 := fun τ ↦ 1 + T.μ τ • lam i τ
    refine integrableOn_growth_of_le hlam hRhrd i j k (b := fun τ ↦
      2 * ∑ a, (‖S τ a k / c τ‖ + 2 * ∑ b, ‖R τ a b / c τ‖)) ?_ fun τ hτ h₁τ ↦ ?_
    · exact IntegrableOn.mono_set ((integrable_finsetSum _ fun a _ ↦ ((hSg i a k).add
        ((integrable_finsetSum _ fun b _ ↦ hRg i a b).const_mul 2))).const_mul 2)
        (Ici_subset_Ici.mpr h₀₁)
    · obtain ⟨hs1, hs2⟩ := hsm τ hτ h₁τ
      have hH : ∀ j a, ‖clampInv (Q (T.σ τ)) j a‖ ≤ 2 := fun j a ↦ by
        rw [clampInv_eq hs1]; exact norm_inv_one_add_apply_le hs1 j a
      have hI : ∀ b k, ‖(1 + Q τ) b k‖ ≤ 2 := fun b k ↦ by
        rw [Matrix.add_apply]
        refine (norm_add_le _ _).trans ?_
        have : ‖(1 : Matrix n n 𝕂) b k‖ ≤ 1 := by
          by_cases h : b = k
          · subst h; simp
          · simp [one_apply_ne h]
        linarith [hs2 b k]
      refine (norm_mul_apply_div_le _ _ _ hH j k).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) zero_le_two)
      rw [Matrix.add_apply, add_div]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_apply_div_le' _ _ _ hI a k))
  obtain ⟨V, hVd, hV1, -⟩ := levinson hlam hRhrd ht₁ hT hRhg (hdich.mono hlam ht₀ ht₁ h₀₁)
  refine ⟨fun t ↦ (1 + Q t) * V t, ?_, ?_⟩
  · filter_upwards [hVd, hP, hFT, (eventually_ge_atTop t₁).filter_mono inf_le_left]
      with t hY hPt ht h₁t
    obtain ⟨hs1, -⟩ := hsm t ht h₁t
    set C := mExp T Λ t₁ t₀
    have h := (((hasMDerivAt_const (T := T) (t := t) (1 : Matrix n n 𝕂)).add (hQ t ht)).mul hY
      ht).mul_const C ht
    have heq : ∀ s ∈ T, (1 + Q s) * (V s * mExp T Λ s t₁) * C =
        (1 + Q s) * V s * mExp T Λ s t₀ := fun s hs ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, mExp_mul_mExp hΛ ht₀ ht₁ hs]
    have hinv : (1 + Q (T.σ t)) * Rh t = S t + R t * (1 + Q t) := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_one_add_of_entrySum_lt (N := Q (T.σ t)) (by linarith))
      simp only [hRh]
      rw [clampInv_eq hs1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul]
    have hval : ((0 + Q' t) * (V t * mExp T Λ t t₁) +
        (1 + Q (T.σ t)) * ((Λ t + Rh t) * (V t * mExp T Λ t t₁))) * C =
        (B t + R t) * ((1 + Q t) * V t * mExp T Λ t t₀) := by
      rw [← heq t ht]
      set Y := V t * mExp T Λ t t₁
      calc ((0 + Q' t) * Y + (1 + Q (T.σ t)) * ((Λ t + Rh t) * Y)) * C =
            (Q' t + (1 + Q (T.σ t)) * Λ t + (1 + Q (T.σ t)) * Rh t) * Y * C := by noncomm_ring
        _ = (Q' t + ((1 + Q (T.σ t)) * Λ t + S t) + R t * (1 + Q t)) * Y * C := by
            rw [hinv]; noncomm_ring
        _ = (Q' t + (B t * (1 + Q t) - Q' t) + R t * (1 + Q t)) * Y * C := by rw [hPt]
        _ = (B t + R t) * ((1 + Q t) * Y * C) := by noncomm_ring
    rw [hval] at h
    exact fun i j ↦ (h i j).congr ht fun s hs ↦ congrArg (fun M ↦ M i j) (heq s hs)
  · simpa using (tendsto_const_nhds.add hQ0).mul hV1

/-- `Q(t) = -∫_t^∞ V(τ) Δτ`, entrywise. -/
noncomputable def tailInt (T : TimeScale) (V : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 :=
  Matrix.of fun i j ↦ -T.deltaIntegralIci (fun τ ↦ V τ i j) t

/-- **Theorem 5.80.** If `Q(t) = -∫_t^∞ V(τ) Δτ` exists, `Λ = diag{λ_k}` satisfies the
dichotomy condition, and `Λ Q - Q^σ Λ + V Q` and `R` satisfy the growth condition, then
`X^Δ = [Λ(t) + V(t) + R(t)] X` has a solution `X(t) = [I + o(1)] e_Λ(t, t₀)`. -/
theorem exists_asymp_of_integral (hlam : ∀ k, T.IsRegressive (lam k))
    {V R : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (hR : T.IsRdContinuous R)
    (ht₀ : t₀ ∈ T) (hT : ¬BddAbove (T : Set ℝ))
    (hVi : ∀ i j, IntegrableOn (fun τ ↦ V τ i j) (Ici t₀) T.deltaMeasure)
    (hdich : LevinsonDichotomy T lam t₀)
    (hSg : GrowthCondition T lam (fun t ↦ diagonal (fun k ↦ lam k t) * tailInt T V t -
      tailInt T V (T.σ t) * diagonal (fun k ↦ lam k t) + V t * tailInt T V t) t₀)
    (hRg : GrowthCondition T lam R t₀) :
    ∃ W : ℝ → Matrix n n 𝕂,
      (∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
        HasMDerivAt T (fun r ↦ W r * mExp T (fun r ↦ diagonal fun k ↦ lam k r) r t₀)
          ((diagonal (fun k ↦ lam k t) + V t + R t) *
            (W t * mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀)) t) ∧
      Tendsto W (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) := by
  let : MeasurableSpace 𝕂 := borel _
  have : BorelSpace 𝕂 := ⟨rfl⟩
  set Q := tailInt T V with hQdef
  have hVe : ∀ i j, T.IsRdContinuous (fun τ ↦ V τ i j) := isRdContinuous_matrix_iff.mp hV
  have hQ : ∀ t ∈ T, HasMDerivAt T Q (V t) t := fun t ht i j ↦ by
    have h := (hasDeltaDerivAt_deltaIntegralIci (hVe i j) ht₀ ht (hVi i j)).neg
    rw [neg_neg] at h
    exact h
  have hQ0 : Tendsto Q (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have h := ((tendsto_deltaIntegralIci (hVi i j)).neg).mono_left
      (inf_le_left : atTop ⊓ 𝓟 (T : Set ℝ) ≤ atTop)
    rw [neg_zero] at h
    exact h
  have hQrd : T.IsRdContinuous Q :=
    IsRdContinuous.of_continuousOn fun t ht ↦ (hQ t ht).continuousWithinAt ht
  have hΛ : T.IsRdContinuous (fun t ↦ diagonal fun k ↦ lam k t) :=
    (isMRegressive_diagonal hlam).rdContinuous
  have hS : T.IsRdContinuous (fun t ↦ diagonal (fun k ↦ lam k t) * Q t -
      Q (T.σ t) * diagonal (fun k ↦ lam k t) + V t * Q t) :=
    ((hΛ.mul hQrd).sub (hQrd.sigmaComp.mul hΛ)).add (hV.mul hQrd)
  refine exists_asymp_of_transform hlam hR hS ht₀ hT hQ hQ0 (Eventually.of_forall fun t ↦ ?_)
    hdich hSg hRg
  noncomm_ring

/-- **Theorem 5.81** (in the form of Remark 5.82). Suppose `Q` is differentiable, `Q(t) → 0`, and
`Λ = diag{λ_k}` diagonalizes `A + V` for large `t`: `(A + V)(I + Q) = (I + Q) Λ` (5.69). If `Λ`
satisfies the dichotomy condition and `Q^Δ (I + μ Λ)` and `R` satisfy the growth condition, then
`X^Δ = [A(t) + V(t) + R(t)] X` has a solution `X(t) = [I + o(1)] e_Λ(t, t₀)`. -/
theorem exists_asymp_of_diagonalizing (hlam : ∀ k, T.IsRegressive (lam k))
    {A V R Q Q' : ℝ → Matrix n n 𝕂} (hR : T.IsRdContinuous R) (hQ' : T.IsRdContinuous Q')
    (ht₀ : t₀ ∈ T) (hT : ¬BddAbove (T : Set ℝ)) (hQ : ∀ t ∈ T, HasMDerivAt T Q (Q' t) t)
    (hQ0 : Tendsto Q (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0))
    (hdiag : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
      (A t + V t) * (1 + Q t) = (1 + Q t) * diagonal (fun k ↦ lam k t))
    (hdich : LevinsonDichotomy T lam t₀)
    (hSg : GrowthCondition T lam (fun t ↦ Q' t * (1 + T.μ t • diagonal (fun k ↦ lam k t))) t₀)
    (hRg : GrowthCondition T lam R t₀) :
    ∃ W : ℝ → Matrix n n 𝕂,
      (∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
        HasMDerivAt T (fun r ↦ W r * mExp T (fun r ↦ diagonal fun k ↦ lam k r) r t₀)
          ((A t + V t + R t) * (W t * mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀)) t) ∧
      Tendsto W (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) := by
  have hΛ : T.IsRdContinuous (fun t ↦ diagonal fun k ↦ lam k t) :=
    (isMRegressive_diagonal hlam).rdContinuous
  have hS : T.IsRdContinuous (fun t ↦ -(Q' t * (1 + T.μ t • diagonal (fun k ↦ lam k t)))) :=
    (hQ'.mul ((isRdContinuous_const T 1).add (T.isRdContinuous_mu.smul hΛ))).neg
  have hSg' : GrowthCondition T lam
      (fun t ↦ -(Q' t * (1 + T.μ t • diagonal (fun k ↦ lam k t)))) t₀ := fun i j k ↦ by
    simpa [neg_div] using hSg i j k
  refine exists_asymp_of_transform hlam hR hS ht₀ hT hQ hQ0 ?_ hdich hSg' hRg
  filter_upwards [hdiag, mem_inf_of_right (mem_principal_self (T : Set ℝ))] with t hdt ht
  rw [(hQ t ht).sigma ht, hdt]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul]
  abel

end Transform

end BPCh5
