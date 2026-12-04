/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.SelfAdjoint.FocalPoints

/-!
# Jacobi's condition (Bohner & Peterson, §5.3, 5.56–5.57)

## Main definitions

* `BPCh5.IsDisconjugateM T P Q a b` (Definition 5.56).

## Main statements

* `BPCh5.jacobi` (Theorem 5.57): `ℱ > 0` iff (5.17) is disconjugate on `[a, b]`.
-/

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace BPCh5

open TimeScale BPCh3 BPCh4

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

/-! ### Building `C¹_prd` functions -/

section Build

variable {m k : Type*} [Fintype m] [Fintype k]

theorem hasMDerivAt_affine (W C : Matrix m k 𝕂) : HasMDerivAt T (fun s ↦ s • W + C) W t :=
  fun i j ↦ by
    intro ε hε
    refine Eventually.of_forall fun s ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, add_sub_add_right_eq_sub, ← sub_smul,
      sub_self, norm_zero]
    positivity

/-- The `Δ`-derivative of a function in `𝔻` is rd-continuous. -/
theorem IsInMD.isRdContinuous_mDeriv (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂}
    (hX : IsInMD T P X) : T.IsRdContinuous (mDeriv T X) :=
  (hyp.rdContinuous_inv_P.matrix_mul (IsRdContinuous.of_continuousOn fun _ ht ↦
    continuousWithinAt_of_continuousOn_kappa hX.continuousOn_quasi ht)).congr
    (fun _ ht ↦ inv_mul_quasi hyp ht)

/-- A single smooth piece. -/
theorem IsPiecewiseC1rdM.single {u u' v v' : ℝ → Matrix n Unit 𝕂} {c e : ℝ} (hc : c ∈ T)
    (he : e ∈ T) (hce : c ≤ e) (hrd : T.IsRdContinuous v')
    (hd : ∀ s ∈ T.kappa, HasMDerivAt T v (v' s) s) (huv : ∀ s ∈ T, c ≤ s → s ≤ e → u s = v s)
    (hu'v : ∀ s ∈ T, c ≤ s → s < e → u' s = v' s) : IsPiecewiseC1rdM T u u' c e := by
  refine ⟨1, fun i ↦ if i = 0 then c else e, fun _ ↦ v, fun _ ↦ v', by simp, by simp,
    fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> simp [hc, he]
  · obtain rfl : i = 0 := by omega
    simpa using hce
  · obtain rfl : i = 0 := by omega
    exact ⟨hrd, hd, by simpa using huv, by simpa using hu'v⟩

/-- Concatenation of `C¹_prd` functions. -/
theorem IsPiecewiseC1rdM.append {u u' : ℝ → Matrix n Unit 𝕂} {a c e : ℝ}
    (h₁ : IsPiecewiseC1rdM T u u' a c) (h₂ : IsPiecewiseC1rdM T u u' c e) :
    IsPiecewiseC1rdM T u u' a e := by
  classical
  obtain ⟨N₁, τ₁, v₁, w₁, h0₁, hN₁, hT₁, hm₁, hp₁⟩ := h₁
  obtain ⟨N₂, τ₂, v₂, w₂, h0₂, hN₂, hT₂, hm₂, hp₂⟩ := h₂
  set τ : ℕ → ℝ := fun i ↦ if i ≤ N₁ then τ₁ i else τ₂ (i - N₁) with hτ
  have hτ1 : ∀ i ≤ N₁, τ i = τ₁ i := fun i hi ↦ by simp [hτ, hi]
  have hτ2 : ∀ i, N₁ ≤ i → τ i = τ₂ (i - N₁) := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi
    · simp [hτ, hN₁, h0₂]
    · simp [hτ, not_le.mpr hi]
  refine ⟨N₁ + N₂, τ, fun i ↦ if i < N₁ then v₁ i else v₂ (i - N₁),
    fun i ↦ if i < N₁ then w₁ i else w₂ (i - N₁), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hτ1 0 (Nat.zero_le _), h0₁]
  · rw [hτ2 _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hN₂]
  · intro i hi
    rcases le_or_gt i N₁ with h | h
    · rw [hτ1 i h]; exact hT₁ i h
    · rw [hτ2 i h.le]; exact hT₂ _ (by omega)
  · intro i hi
    rcases lt_or_ge i N₁ with h | h
    · rw [hτ1 i h.le, hτ1 (i + 1) h]; exact hm₁ i h
    · rw [hτ2 i h, hτ2 (i + 1) (by omega), show i + 1 - N₁ = i - N₁ + 1 by omega]
      exact hm₂ _ (by omega)
  · intro i hi
    rcases lt_or_ge i N₁ with h | h
    · simp only [h, ite_true]
      rw [hτ1 i h.le, hτ1 (i + 1) h]
      exact hp₁ i h
    · simp only [not_lt.mpr h, ite_false]
      rw [hτ2 i h, hτ2 (i + 1) (by omega), show i + 1 - N₁ = i - N₁ + 1 by omega]
      exact hp₂ _ (by omega)

/-- The zero piece. -/
theorem IsPiecewiseC1rdM.zero {u u' : ℝ → Matrix n Unit 𝕂} {c e : ℝ} (hc : c ∈ T) (he : e ∈ T)
    (hce : c ≤ e) (hu : ∀ s ∈ T, c ≤ s → s ≤ e → u s = 0)
    (hu' : ∀ s ∈ T, c ≤ s → s < e → u' s = 0) : IsPiecewiseC1rdM T u u' c e :=
  IsPiecewiseC1rdM.single hc he hce (isRdContinuous_const T 0) (fun _ _ ↦ hasMDerivAt_const 0) hu
    hu'

end Build

/-! ### Lemma 5.53, integrated -/

theorem IsInMD.isRdContinuous_quad (hyp : SAHyp T P Q) {x : ℝ → Matrix n Unit 𝕂}
    (hx : IsInMD T P x) : T.IsRdContinuous (quadIntegrand T P Q x (mDeriv T x)) := by
  have hrd := hx.isRdContinuous_mDeriv hyp
  have hx_rd := IsRdContinuous.of_continuousOn hx.continuousOn
  exact (((hrd.conjTranspose'.matrix_mul hyp.rdContinuous_P).matrix_mul hrd).sub
    ((hx_rd.sigmaComp.conjTranspose'.matrix_mul hyp.rdContinuous_Q).matrix_mul
      hx_rd.sigmaComp)).reEntry

/-- **Lemma 5.53.** For a solution `x` of (5.17), `∫_c^e {(x^Δ)* P x^Δ - (x^σ)* Q x^σ} Δt =
x* P x^Δ |_c^e`. -/
theorem deltaIntegral_quad_solution (hyp : SAHyp T P Q) {x : ℝ → Matrix n Unit 𝕂}
    (hx : IsSASolution T P Q x) {c e : ℝ} (hc : c ∈ T) (he : e ∈ T.kappa) (hce : c ≤ e) :
    T.deltaIntegral (quadIntegrand T P Q x (mDeriv T x)) c e =
      RCLike.re (((x e)ᴴ * quasi T P x e) () ()) - RCLike.re (((x c)ᴴ * quasi T P x c) () ()) := by
  have heT := T.kappa_subset he
  have hxc := hx.1.continuousOn
  have hF := hx.1.isRdContinuous_quad hyp
  refine deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico
    (F := fun s ↦ RCLike.re (((x s)ᴴ * quasi T P x s) () ())) hF hc heT hce (fun r hr h1 h2 ↦ ?_) ?_
  · have hrκ : r ∈ T.kappa := mem_kappa_of_le' hr he h2.le
    have hr2 : r ∈ kappa2 T :=
      ⟨hrκ, mem_kappa_of_le' (T.sigma_mem hr) he (T.sigma_le_of_lt heT h2)⟩
    have h := (hx.hasMDerivAt_conjTranspose_mul_quasi hyp hr2).re_entry
    convert h using 1
    simp only [quadIntegrand, Matrix.sub_apply, map_sub]
  · refine continuous_reEntry.continuousAt.comp_continuousWithinAt ?_
    exact (hxc e heT).conjTranspose'.matrix_mul'
      (continuousWithinAt_of_continuousOn_kappa hx.1.continuousOn_quasi heT)

/-! ### Disconjugacy and the sufficiency half of Jacobi's condition -/

/-- **Definition 5.56.** Equation (5.17) is disconjugate on `[a, b]` if the principal solution
`X` at `a` is invertible on `(a, b]` and `D = X (X^σ)⁻¹ P⁻¹ > 0` on `(a, b)`. -/
def IsDisconjugateM (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop :=
  (∀ t ∈ T, a < t → t ≤ b → IsUnit (principalSol T P Q a t)) ∧
    ∀ t ∈ T, a < t → t < b →
      (principalSol T P Q a t * (principalSol T P Q a (T.σ t))⁻¹ * (P t)⁻¹).PosDef

/-- The principal and associated solutions at `a` are normalized conjoined bases. -/
theorem isNormalizedConjoinedBases_principalSol (hyp : SAHyp T P Q) {a : ℝ} (ha : a ∈ T.kappa) :
    IsNormalizedConjoinedBases T P Q (principalSol T P Q a) (associatedSol T P Q a) := by
  obtain ⟨hX, hX0, hX1⟩ := principalSol_spec hyp ha
  obtain ⟨hY, hY0, hY1⟩ := associatedSol_spec hyp ha
  have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P a (T.kappa_subset ha))
  have hW : wronskianM T P (principalSol T P Q a) (associatedSol T P Q a) a = 1 := by
    simp only [wronskianM, quasi, hX0, hX1, hY0, hY1, Matrix.mul_nonsing_inv _ hPu]
    simp
  refine ⟨isPrepared_of_isHermitian hyp hX ha (by simp [hX0]),
    isPrepared_of_isHermitian hyp hY ha (by simp [quasi, hY1]), fun t ht ↦ ?_⟩
  rw [wronskianM_eq hyp hX hY ht ha, hW]

/-- **Theorem 5.57**, first half: disconjugacy implies `ℱ > 0`. -/
theorem isPosDefFunctional_of_isDisconjugateM (hyp : SAHyp T P Q) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T.kappa) (hab : a < b) (h : IsDisconjugateM T P Q a b) :
    IsPosDefFunctional T P Q a b := by
  have haκ : a ∈ T.kappa := mem_kappa_of_lt_mem ha (T.kappa_subset hb) hab
  refine isPosDefFunctional_of_noFocalPoints hyp (isNormalizedConjoinedBases_principalSol hyp haκ)
    ha hb hab ⟨h.1, fun t ht h1 h2 ↦ ?_⟩
  rcases h1.eq_or_lt with rfl | h1
  · rw [(principalSol_spec hyp haκ).2.1, Matrix.zero_mul, Matrix.zero_mul]
    exact PosSemidef.zero
  · exact (h.2 t ht h1 h2).posSemidef

/-! ### Tools for the necessity half -/

section Necessity

/-- A function vanishing on `[t, s]` (`t < s`) has `Δ`-derivative `0` at `t`. -/
theorem HasMDerivAt.eq_zero_of_eq_zero_right {m k : Type*} [Fintype m] [Fintype k]
    {x : ℝ → Matrix m k 𝕂} {x' : Matrix m k 𝕂} (h : HasMDerivAt T x x' t) (ht : t ∈ T) {s : ℝ}
    (hs : s ∈ T) (hts : t < s) (h0 : ∀ r ∈ T, t ≤ r → r ≤ s → x r = 0) : x' = 0 := by
  have htκ := mem_kappa_of_lt_mem ht hs hts
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · have hrd : T.IsRightDense t := ⟨ht, hσ, s, hs, hts⟩
    have hne := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
    ext i j
    have hd := ((T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ).mp (h i j))
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have hd' := hd.mono_left (nhdsWithin_mono t (fun r hr ↦ ⟨hr.1, ne_of_gt hr.2⟩) :
      𝓝[(T : Set ℝ) ∩ Ioi t] t ≤ 𝓝[(T : Set ℝ) \ {t}] t)
    have hev : ∀ᶠ r in 𝓝[(T : Set ℝ) ∩ Ioi t] t, slope (fun r ↦ x r i j) t r = 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds (Iio_mem_nhds hts) : ∀ᶠ r in 𝓝[(T : Set ℝ) ∩ Ioi t] t, r < s)]
        with r hr hrs
      simp [slope, h0 r hr.1 (le_of_lt hr.2) hrs.le, h0 t ht le_rfl hts.le]
    exact tendsto_nhds_unique hd' (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  · have hc := h.continuousWithinAt ht
    rw [h.unique (hasMDerivAt_of_isRightScattered hrs hc) htκ,
      h0 _ (T.sigma_mem ht) (T.le_sigma t) (T.sigma_le_of_lt hs hts), h0 t ht le_rfl hts.le,
      sub_zero, smul_zero]

/-- `D = X (X^σ)⁻¹ P⁻¹` is Hermitian for a prepared `X` with `X^σ(t)` invertible. -/
theorem IsPrepared.isHermitian_D (hyp : SAHyp T P Q) {X : ℝ → Matrix n n 𝕂}
    (hX : IsPrepared T P Q X) (ht : t ∈ T.kappa) (hU₂ : IsUnit (X (T.σ t))) :
    (X t * (X (T.σ t))⁻¹ * (P t)⁻¹).IsHermitian := by
  have htT := T.kappa_subset ht
  have hP : (P t)ᴴ = P t := hyp.hermitian_P t htT
  have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t htT)
  have hM : (P t * X t * (X (T.σ t))⁻¹).IsHermitian := by
    refine isHermitian_mul_inv_of hU₂ ?_
    rw [← Matrix.mul_assoc]
    exact hX.isHermitian_sigma hyp ht
  have e : X t * (X (T.σ t))⁻¹ * (P t)⁻¹ =
      ((P t)⁻¹)ᴴ * (P t * X t * (X (T.σ t))⁻¹) * (P t)⁻¹ := by
    rw [conjTranspose_nonsing_inv, hP]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left (h := hPu)]
  rw [e]
  exact isHermitian_conjTranspose_mul_mul _ hM

theorem deltaIntegral_zero' (c e : ℝ) (hce : c ≤ e) : T.deltaIntegral (fun _ ↦ (0 : ℝ)) c e = 0 := by
  rw [T.deltaIntegral_of_le _ hce]
  simp

theorem quadIntegrand_eq_zero {u u' : ℝ → Matrix n Unit 𝕂} {s : ℝ} (h1 : u' s = 0)
    (h2 : u (T.σ s) = 0) : quadIntegrand T P Q u u' s = 0 := by
  simp [quadIntegrand, h1, h2]

/-- Cutting off a solution with `x(a) = 0` at a zero `c` of `x` gives an admissible function with
`ℱ = 0`. -/
theorem exists_cutoff_zero (hyp : SAHyp T P Q) {x : ℝ → Matrix n Unit 𝕂}
    (hx : IsSASolution T P Q x) {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T.kappa) (hc : c ∈ T)
    (hac : a ≤ c) (hcb : c ≤ b) (hxa : x a = 0) (hxc : x c = 0) :
    ∃ u u', IsAdmissibleM T a b u u' ∧ quadFunctionalM T P Q a b u u' = 0 ∧
      ∀ s, s ≤ c → u s = x s := by
  classical
  have hbT := T.kappa_subset hb
  have hcκ : c ∈ T.kappa := mem_kappa_of_le' hc hb hcb
  set u : ℝ → Matrix n Unit 𝕂 := fun s ↦ if s ≤ c then x s else 0 with hu
  set u' : ℝ → Matrix n Unit 𝕂 := fun s ↦ if s < c then mDeriv T x s else 0 with hu'
  have hux : ∀ s, s ≤ c → u s = x s := fun s h ↦ by simp [hu, h]
  have hu0 : ∀ s, c ≤ s → u s = 0 := fun s h ↦ by
    rcases h.eq_or_lt with h | h
    · rw [← h, hux c le_rfl, hxc]
    · simp [hu, not_le.mpr h]
  have hu'x : ∀ s, s < c → u' s = mDeriv T x s := fun s h ↦ by simp [hu', h]
  have hu'0 : ∀ s, c ≤ s → u' s = 0 := fun s h ↦ by simp [hu', not_lt.mpr h]
  have hpw : IsPiecewiseC1rdM T u u' a b :=
    (IsPiecewiseC1rdM.single ha hc hac (hx.1.isRdContinuous_mDeriv hyp)
      (fun s hs ↦ hx.1.hasMDerivAt hs) (fun s _ _ h2 ↦ hux s h2)
      (fun s _ _ h2 ↦ hu'x s h2)).append
    (IsPiecewiseC1rdM.zero hc hbT hcb (fun s _ h1 _ ↦ hu0 s h1) (fun s _ h1 _ ↦ hu'0 s h1))
  refine ⟨u, u', ⟨hpw, by rw [hux a hac, hxa], hu0 b hcb⟩, ?_, hux⟩
  have hfi := hpw.integrableOn_quad hyp
  obtain ⟨-, e1⟩ := deltaIntegral_congr_Ico_ae (f := quadIntegrand T P Q u u') ha hc hac
    (hx.1.isRdContinuous_quad hyp) measure_empty (fun s hs h1 h2 _ ↦ by
      simp only [quadIntegrand]
      rw [hu'x s h2, hux _ (T.sigma_le_of_lt hc h2)])
  obtain ⟨-, e2⟩ := deltaIntegral_congr_Ico_ae (f := quadIntegrand T P Q u u') hc hbT hcb
    (isRdContinuous_const T (0 : ℝ)) measure_empty (fun s hs h1 h2 _ ↦
      quadIntegrand_eq_zero (hu'0 s h1) (hu0 _ (h1.trans (T.le_sigma s))))
  have hadd := (deltaIntegral_add_adjacent_of_integrableOn hac hcb
    (hfi.mono_set (Ico_subset_Ico_right hcb)) (hfi.mono_set (Ico_subset_Ico_left hac))).2
  rw [quadFunctionalM, ← hadd, e1, e2, deltaIntegral_zero' c b hcb,
    deltaIntegral_quad_solution hyp hx ha hcκ hac, hxa, hxc]
  simp

/-- Cutting off a solution with `x(a) = 0` at a right-scattered `c` (jumping to `0` at `σ(c)`)
gives an admissible function with `ℱ = μ(c)⁻¹ x*(c) P(c) x(σ(c))`. -/
theorem exists_cutoff_jump (hyp : SAHyp T P Q) {x : ℝ → Matrix n Unit 𝕂}
    (hx : IsSASolution T P Q x) {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T.kappa) (hc : c ∈ T)
    (hac : a ≤ c) (hrs : T.IsRightScattered c) (hcb : T.σ c ≤ b) (hxa : x a = 0) :
    ∃ u u', IsAdmissibleM T a b u u' ∧
      quadFunctionalM T P Q a b u u' =
        (T.μ c)⁻¹ * RCLike.re (((x c)ᴴ * P c * x (T.σ c)) () ()) ∧
      ∀ s, s ≤ c → u s = x s := by
  classical
  have hbT := T.kappa_subset hb
  have hσT := T.sigma_mem hc
  have hcσ : c < T.σ c := hrs.2
  have hcκ : c ∈ T.kappa := mem_kappa_of_lt_mem hc hσT hcσ
  have hμ : T.μ c ≠ 0 := ((T.mu_pos_iff c).mpr hcσ).ne'
  set W : Matrix n Unit 𝕂 := -((T.μ c)⁻¹ • x c) with hW
  set u : ℝ → Matrix n Unit 𝕂 := fun s ↦ if s ≤ c then x s else 0 with hu
  set u' : ℝ → Matrix n Unit 𝕂 := fun s ↦
    if s < c then mDeriv T x s else if s = c then W else 0 with hu'
  have hux : ∀ s, s ≤ c → u s = x s := fun s h ↦ by simp [hu, h]
  have hu0 : ∀ s, c < s → u s = 0 := fun s h ↦ by simp [hu, not_le.mpr h]
  have hu'x : ∀ s, s < c → u' s = mDeriv T x s := fun s h ↦ by simp [hu', h]
  have hu'c : u' c = W := by simp [hu']
  have hu'0 : ∀ s, c < s → u' s = 0 := fun s h ↦ by
    simp [hu', not_lt.mpr h.le, h.ne']
  have hgap : ∀ s ∈ T, c ≤ s → s < T.σ c → s = c := fun s hs h1 h2 ↦ by
    rcases h1.eq_or_lt with rfl | h1
    · rfl
    · exact absurd hs (T.not_mem_of_lt_of_lt_sigma h1 h2)
  have hv : ∀ s, s = c ∨ s = T.σ c → u s = s • W + (x c - c • W) := by
    rintro s (rfl | rfl)
    · rw [hux s le_rfl]; abel
    · have e : T.σ c • W - c • W = -x c := by
        rw [← sub_smul, hW, smul_neg, smul_smul, show T.σ c - c = T.μ c from rfl,
          mul_inv_cancel₀ hμ, one_smul]
      rw [hu0 _ hcσ]
      calc (0 : Matrix n Unit 𝕂) = (T.σ c • W - c • W) + x c := by rw [e, neg_add_cancel]
        _ = _ := by abel
  have hpw : IsPiecewiseC1rdM T u u' a b :=
    ((IsPiecewiseC1rdM.single ha hc hac (hx.1.isRdContinuous_mDeriv hyp)
      (fun s hs ↦ hx.1.hasMDerivAt hs) (fun s _ _ h2 ↦ hux s h2)
      (fun s _ _ h2 ↦ hu'x s h2)).append
    (IsPiecewiseC1rdM.single hc hσT hcσ.le (isRdContinuous_const T W)
      (fun s _ ↦ hasMDerivAt_affine W (x c - c • W))
      (fun s hs h1 h2 ↦ hv s (by
        rcases h2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact Or.inl (hgap s hs h1 h2)))
      (fun s hs h1 h2 ↦ by rw [hgap s hs h1 h2, hu'c]))).append
    (IsPiecewiseC1rdM.zero hσT hbT hcb (fun s _ h1 _ ↦ hu0 s (hcσ.trans_le h1))
      (fun s _ h1 _ ↦ hu'0 s (hcσ.trans_le h1)))
  refine ⟨u, u', ⟨hpw, by rw [hux a hac, hxa], hu0 b (hcσ.trans_le hcb)⟩, ?_, hux⟩
  have hfi := hpw.integrableOn_quad hyp
  obtain ⟨-, e1⟩ := deltaIntegral_congr_Ico_ae (f := quadIntegrand T P Q u u') ha hc hac
    (hx.1.isRdContinuous_quad hyp) measure_empty (fun s hs h1 h2 _ ↦ by
      simp only [quadIntegrand]
      rw [hu'x s h2, hux _ (T.sigma_le_of_lt hc h2)])
  obtain ⟨-, e3⟩ := deltaIntegral_congr_Ico_ae (f := quadIntegrand T P Q u u') hσT hbT hcb
    (isRdContinuous_const T (0 : ℝ)) measure_empty (fun s hs h1 h2 _ ↦
      quadIntegrand_eq_zero (hu'0 s (hcσ.trans_le h1))
        (hu0 _ (hcσ.trans_le (h1.trans (T.le_sigma s)))))
  have e2 := T.deltaIntegral_sigma (quadIntegrand T P Q u u') hc
  have hcb' : c ≤ b := hcσ.le.trans hcb
  have hadd1 := (deltaIntegral_add_adjacent_of_integrableOn hcσ.le hcb
    (hfi.mono_set (Ico_subset_Ico hac hcb)) (hfi.mono_set (Ico_subset_Ico (hac.trans hcσ.le)
      le_rfl))).2
  have hadd0 := (deltaIntegral_add_adjacent_of_integrableOn hac hcb'
    (hfi.mono_set (Ico_subset_Ico_right hcb')) (hfi.mono_set (Ico_subset_Ico_left hac))).2
  have hq : quadIntegrand T P Q u u' c = RCLike.re ((Wᴴ * P c * W) () ()) := by
    simp [quadIntegrand, hu'c, hu0 _ hcσ]
  have hσx := hx.1.sigma hcκ
  rw [quadFunctionalM, ← hadd0, ← hadd1, e1, e2, e3, deltaIntegral_zero' _ _ hcb,
    deltaIntegral_quad_solution hyp hx ha hcκ hac, hxa, smul_eq_mul, hq, hσx, hW]
  simp only [quasi, conjTranspose_neg, conjTranspose_smul, star_trivial, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_apply,
    smul_neg, Matrix.neg_apply, map_neg, Matrix.smul_apply, map_add, RCLike.smul_re, conjTranspose_zero, Matrix.zero_mul,
    Matrix.zero_apply, map_zero, sub_zero, Matrix.mul_assoc]
  field_simp
  ring

theorem exists_ne_zero_mul_eq_zero {M : Matrix n n 𝕂} (h : ¬IsUnit M) :
    ∃ d : Matrix n Unit 𝕂, d ≠ 0 ∧ M * d = 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine ⟨Matrix.of fun i _ ↦ v i, fun h0 ↦ hv (funext fun i ↦ ?_), ?_⟩
  · simpa using congrFun (congrFun h0 i) ()
  · ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun hMv i

theorem eq_zero_of_isUnit_mul_eq_zero {M : Matrix n n 𝕂} (hM : IsUnit M) {d : Matrix n Unit 𝕂}
    (h : M * d = 0) : d = 0 := by
  have hM' := (isUnit_iff_isUnit_det _).mp hM
  calc d = M⁻¹ * (M * d) := (Matrix.nonsing_inv_mul_cancel_left (A := M) d hM').symm
    _ = 0 := by rw [h, Matrix.mul_zero]

/-- A Hermitian matrix that is not positive definite has a nonpositive quadratic form value at
some nonzero vector. -/
theorem exists_re_quad_nonpos {D : Matrix n n 𝕂} (hH : D.IsHermitian) (h : ¬D.PosDef) :
    ∃ w : Matrix n Unit 𝕂, w ≠ 0 ∧ RCLike.re ((wᴴ * D * w) () ()) ≤ 0 := by
  by_contra hc
  simp only [not_exists, not_and, not_le] at hc
  refine h (PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_)
  have hw : (Matrix.of fun i (_ : Unit) ↦ v i) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ by simpa using congrFun (congrFun h0 i) ())
  have h1 := hc _ hw
  rw [quad_entry_eq] at h1
  have him : RCLike.im (star v ⬝ᵥ D *ᵥ v) = 0 :=
    RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm v v)
  exact RCLike.pos_iff.mpr ⟨h1, him⟩

/-- **Legendre's condition**: if `ℱ > 0`, then `P(t₀) > 0` at every right-dense `t₀ ∈ [a, b)`. -/
theorem IsPosDefFunctional.posDef_P (hyp : SAHyp T P Q) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T.kappa) (hF : IsPosDefFunctional T P Q a b) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hσ : T.σ t₀ = t₀) (h1 : a ≤ t₀) (h2 : t₀ < b) : (P t₀).PosDef := by
  sorry

/-- **Theorem 5.57**, second half: `ℱ > 0` implies disconjugacy. -/
theorem isDisconjugateM_of_isPosDefFunctional (hyp : SAHyp T P Q) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T.kappa) (hab : a < b) (hF : IsPosDefFunctional T P Q a b) :
    IsDisconjugateM T P Q a b := by
  have hbT := T.kappa_subset hb
  have haκ : a ∈ T.kappa := mem_kappa_of_lt_mem ha hbT hab
  obtain ⟨hXs, hX0, hX1⟩ := principalSol_spec hyp haκ
  have hXp := (isNormalizedConjoinedBases_principalSol hyp haκ).1
  set X := principalSol T P Q a with hXdef
  -- invertibility on `(a, b]`
  have hU : ∀ t ∈ T, a < t → t ≤ b → IsUnit (X t) := by
    intro t₁ ht₁ hat h1b
    by_contra hnu
    obtain ⟨d, hd, hXd⟩ := exists_ne_zero_mul_eq_zero hnu
    have hx := hXs.mul_const d
    have hxa : X a * d = 0 := by rw [hX0, Matrix.zero_mul]
    obtain ⟨u, u', hadm, hF0, hux⟩ :=
      exists_cutoff_zero hyp hx ha hb ht₁ hat.le h1b hxa hXd
    have hz := (hF u u' hadm).2 hF0
    have h0 : ∀ r ∈ T, a ≤ r → r ≤ t₁ → X r * d = 0 := fun r hr h1 h2 ↦ by
      rw [← hux r h2]
      exact hz r hr h1 (h2.trans h1b)
    have hder := ((hXs.1.hasMDerivAt haκ).mul_const d ha).eq_zero_of_eq_zero_right ha ht₁ hat h0
    rw [hX1] at hder
    exact hd (eq_zero_of_isUnit_mul_eq_zero
      ((isUnit_nonsing_inv_iff).mpr (hyp.isUnit_P a ha)) hder)
  refine ⟨hU, fun t₀ ht₀ hat h2 ↦ ?_⟩
  have ht₀κ := mem_kappa_of_lt_mem ht₀ hbT h2
  have hσb : T.σ t₀ ≤ b := T.sigma_le_of_lt hbT h2
  have hU₁ := hU t₀ ht₀ hat h2.le
  have hU₂ := hU _ (T.sigma_mem ht₀) (hat.trans_le (T.le_sigma t₀)) hσb
  rcases T.sigma_eq_self_or_isRightScattered ht₀ with hσ | hrs
  · -- right-dense: `D(t₀) = P(t₀)⁻¹`
    have hU₁' := (isUnit_iff_isUnit_det _).mp hU₁
    rw [hσ, Matrix.mul_nonsing_inv _ hU₁', Matrix.one_mul]
    exact (hF.posDef_P hyp ha hb ht₀ hσ hat.le h2).inv
  · -- right-scattered: cut off with a jump at `t₀`
    by_contra hnpd
    obtain ⟨w, hw, hwD⟩ := exists_re_quad_nonpos (hXp.isHermitian_D hyp ht₀κ hU₂) hnpd
    set d := (X (T.σ t₀))⁻¹ * ((P t₀)⁻¹ * w) with hd
    have hx := hXs.mul_const d
    have hxa : X a * d = 0 := by rw [hX0, Matrix.zero_mul]
    obtain ⟨u, u', hadm, hFu, hux⟩ :=
      exists_cutoff_jump hyp hx ha hb ht₀ hat.le hrs hσb hxa
    have hU₂' := (isUnit_iff_isUnit_det _).mp hU₂
    have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t₀ ht₀)
    have hxσ : X (T.σ t₀) * d = (P t₀)⁻¹ * w := by
      rw [hd, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU₂', Matrix.one_mul]
    have hxt : X t₀ * d = X t₀ * (X (T.σ t₀))⁻¹ * (P t₀)⁻¹ * w := by
      simp only [hd, Matrix.mul_assoc]
    have hval : RCLike.re (((X t₀ * d)ᴴ * P t₀ * (X (T.σ t₀) * d)) () ()) =
        RCLike.re ((wᴴ * (X t₀ * (X (T.σ t₀))⁻¹ * (P t₀)⁻¹) * w) () ()) := by
      have hH := hXp.isHermitian_D hyp ht₀κ hU₂
      rw [hxσ, hxt, Matrix.mul_assoc _ (P t₀), Matrix.mul_nonsing_inv_cancel_left (h := hPu),
        conjTranspose_mul, hH.eq]
    have hle : quadFunctionalM T P Q a b u u' ≤ 0 := by
      rw [hFu, hval]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (T.mu_nonneg t₀)) hwD
    have hF0 := le_antisymm hle (hF u u' hadm).1
    have hz := (hF u u' hadm).2 hF0 t₀ ht₀ hat.le h2.le
    rw [hux t₀ le_rfl, hxt] at hz
    have hDu : IsUnit (X t₀ * (X (T.σ t₀))⁻¹ * (P t₀)⁻¹) :=
      (hU₁.mul ((isUnit_nonsing_inv_iff).mpr hU₂)).mul
        ((isUnit_nonsing_inv_iff).mpr (hyp.isUnit_P t₀ ht₀))
    exact hw (eq_zero_of_isUnit_mul_eq_zero hDu hz)

end Necessity

end BPCh5
