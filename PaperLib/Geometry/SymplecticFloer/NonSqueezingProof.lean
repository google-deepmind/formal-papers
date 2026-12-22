module

public import PaperLib.Geometry.SymplecticFloer.CylinderOrbits
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Proof of `TauCeti.gromov_nonSqueezing` via Hofer-Zehnder periodic orbits. -/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace

section ComplexSymplecticEquiv

private noncomputable def toComplexLinearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun u := WithLp.toLp 2 (fun j : Fin n ↦ (⟨u.1 j, u.2 j⟩ : ℂ))
  invFun z :=
    (WithLp.toLp 2 (fun j : Fin n ↦ (z j).re), WithLp.toLp 2 (fun j : Fin n ↦ (z j).im))
  map_add' u v := by
    ext j
    exact Complex.ext (by simp) (by simp)
  map_smul' a u := by
    ext j
    exact Complex.ext (by simp) (by simp)
  left_inv u := by
    ext j <;> simp
  right_inv z := by
    ext j
    exact Complex.ext (by simp) (by simp)

private noncomputable def toComplexEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (toComplexLinearEquiv n).toContinuousLinearEquiv

private lemma toComplexEquiv_apply {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    toComplexEquiv n u j = ⟨u.1 j, u.2 j⟩ := rfl

private lemma norm_sq_toComplexEquiv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖toComplexEquiv n u‖ ^ 2 = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, toComplexEquiv_apply, Complex.sq_norm, Complex.normSq_mk,
    Real.norm_eq_abs, sq_abs, ← sq, Finset.sum_add_distrib]

private lemma firstSq_toComplexEquiv {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    firstSq (toComplexEquiv n u) = (u.1 0) ^ 2 + (u.2 0) ^ 2 := by
  rw [firstSq_def, toComplexEquiv_apply, Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]

private lemma realInnerC_I_smul_toComplexEquiv {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    realInnerC (Complex.I • toComplexEquiv n u) (toComplexEquiv n v) =
      stdSymplecticForm u v := by
  rw [realInnerC_eq_sum, stdSymplecticForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, toComplexEquiv_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Pi.star_apply, star_trivial]
  ring

private lemma realInnerC_I_smul_nondegenerate {n : ℕ} {u : EuclideanSpace ℂ (Fin n)}
    (h : ∀ v, realInnerC (Complex.I • u) v = 0) : u = 0 := by
  have h0 := h (Complex.I • u)
  rw [realInnerC_self, norm_smul, Complex.norm_I, one_mul] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma exists_cle_of_preserves_omega {n : ℕ}
    {L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}
    (hL : ∀ u v, realInnerC (Complex.I • L u) (L v) = realInnerC (Complex.I • u) v) :
    ∃ e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n),
      e.toContinuousLinearMap = L := by
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine realInnerC_I_smul_nondegenerate fun v ↦ ?_
    have h := hL u v
    have hLu : L u = 0 := hu
    rw [hLu, smul_zero, realInnerC_zero_left] at h
    exact h.symm
  let eL : EuclideanSpace ℂ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
  exact ⟨eL.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma symplectic_pushforward_ham_vec {n : ℕ}
    {L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}
    (hL : ∀ u v, realInnerC (Complex.I • L u) (L v) = realInnerC (Complex.I • u) v)
    {a b : EuclideanSpace ℂ (Fin n)}
    (hgrad : ∀ v, realInnerC a v = realInnerC b (L v)) :
    L (-(Complex.I • a)) = -(Complex.I • b) := by
  obtain ⟨e, he⟩ := exists_cle_of_preserves_omega hL
  have hI_neg_I : ∀ z : EuclideanSpace ℂ (Fin n), Complex.I • (-(Complex.I • z)) = z := fun z ↦ by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  suffices hdiff : L (-(Complex.I • a)) - (-(Complex.I • b)) = 0 from sub_eq_zero.mp hdiff
  refine realInnerC_I_smul_nondegenerate fun w ↦ ?_
  let v : EuclideanSpace ℂ (Fin n) := e.symm w
  have hLv : L v = w := by
    rw [← he]
    exact e.apply_symm_apply w
  rw [smul_sub, realInnerC_sub_left, ← hLv, hL, hI_neg_I, hI_neg_I, hgrad v, sub_self]

end ComplexSymplecticEquiv

section RadialBumpProfile

private lemma exists_radial_bump_profile {R₁ m : ℝ} (hm_pos : 0 < m)
    (hm_lt : m < Real.pi * R₁ ^ 2) :
    ∃ a b : ℝ, ∃ g : ℝ → ℝ,
      0 < a ∧ a < b ∧ b < R₁ ^ 2 ∧
      ContDiff ℝ ∞ g ∧
      (∀ s ≤ a, g s = m) ∧
      (∀ s, b ≤ s → g s = 0) ∧
      (∀ s, 0 ≤ g s ∧ g s ≤ m) ∧
      (∀ s, -Real.pi < deriv g s ∧ deriv g s ≤ 0) := by
  let δ : ℝ := (Real.pi * R₁ ^ 2 - m) / (4 * Real.pi)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let a : ℝ := δ
  let b : ℝ := R₁ ^ 2 - δ
  have hba_eq : b - a = (R₁ ^ 2 + m / Real.pi) / 2 := by
    dsimp [a, b, δ]
    field_simp [Real.pi_ne_zero]
    ring
  have hm_div_lt : m / Real.pi < b - a := by
    rw [hba_eq]
    have hlt : m / Real.pi < R₁ ^ 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
    linarith
  have hab : a < b := by
    have : 0 < b - a := lt_trans (div_pos hm_pos Real.pi_pos) hm_div_lt
    linarith
  have hb_lt : b < R₁ ^ 2 := by dsimp [b]; linarith
  let c : ℝ := (a + b) / 2
  let rOut : ℝ := (b - a) / 2
  let rIn : ℝ := (m / Real.pi + (b - a)) / 4
  have hrIn_pos : 0 < rIn := by
    dsimp [rIn]
    have : 0 < m / Real.pi := div_pos hm_pos Real.pi_pos
    linarith
  have hrIn_lt : rIn < rOut := by dsimp [rIn, rOut]; linarith
  have hm_lt_2rIn : m < Real.pi * (2 * rIn) := by
    have hlt : m / Real.pi < 2 * rIn := by dsimp [rIn]; linarith
    have hmul := mul_lt_mul_of_pos_left hlt Real.pi_pos
    rwa [mul_div_cancel₀ m Real.pi_ne_zero] at hmul
  let ψ : ContDiffBump c :=
    { rIn := rIn
      rOut := rOut
      rIn_pos := hrIn_pos
      rIn_lt_rOut := hrIn_lt }
  have ha_le_lo : a ≤ c - rIn := by
    have hlt := hrIn_lt; dsimp [c, rOut] at hlt ⊢; linarith
  have hlo_le_hi : c - rIn ≤ c + rIn := by linarith
  have hhi_le_b : c + rIn ≤ b := by
    have hlt := hrIn_lt; dsimp [c, rOut] at hlt ⊢; linarith
  have hI_ge : 2 * rIn ≤ ∫ t in a..b, ψ t := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (ψ.continuous.intervalIntegrable (μ := volume) a (c - rIn))
      (ψ.continuous.intervalIntegrable (μ := volume) (c - rIn) (c + rIn))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (ψ.continuous.intervalIntegrable (μ := volume) a (c + rIn))
      (ψ.continuous.intervalIntegrable (μ := volume) (c + rIn) b)
    have h1_nn : 0 ≤ ∫ t in a..(c - rIn), ψ t :=
      intervalIntegral.integral_nonneg ha_le_lo fun _ _ ↦ ψ.nonneg
    have h3_nn : 0 ≤ ∫ t in (c + rIn)..b, ψ t :=
      intervalIntegral.integral_nonneg hhi_le_b fun _ _ ↦ ψ.nonneg
    have h2_eq : ∫ t in (c - rIn)..(c + rIn), ψ t = 2 * rIn := by
      have hcongr : ∫ t in (c - rIn)..(c + rIn), ψ t = ∫ _ in (c - rIn)..(c + rIn), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hlo_le_hi] at ht
        refine ψ.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hcongr]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith
  have hI_pos : 0 < ∫ t in a..b, ψ t := lt_of_lt_of_le (by linarith) hI_ge
  let ρ : ℝ → ℝ := fun t ↦ (m / ∫ u in a..b, ψ u) * ψ t
  have hρ_smooth : ContDiff ℝ ∞ ρ := contDiff_const.mul ψ.contDiff
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_nn : ∀ t, 0 ≤ ρ t := fun t ↦ mul_nonneg (div_nonneg hm_pos.le hI_pos.le) ψ.nonneg
  have hρ_lt_pi : ∀ t, ρ t < Real.pi := by
    intro t
    have h1 : ρ t ≤ m / ∫ u in a..b, ψ u := by
      dsimp [ρ]
      calc (m / ∫ u in a..b, ψ u) * ψ t ≤ (m / ∫ u in a..b, ψ u) * 1 :=
            mul_le_mul_of_nonneg_left ψ.le_one (div_nonneg hm_pos.le hI_pos.le)
        _ = m / ∫ u in a..b, ψ u := mul_one _
    have h2 : m / ∫ u in a..b, ψ u ≤ m / (2 * rIn) :=
      div_le_div_of_nonneg_left hm_pos.le (by linarith) hI_ge
    have h3 : m / (2 * rIn) < Real.pi := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hρ_le_a : ∀ t ≤ a, ρ t = 0 := by
    intro t ht
    have hdist : ψ.rOut ≤ dist t c := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by dsimp [c, rOut]; linarith)]
      dsimp [ψ, c, rOut]; linarith
    simp [ρ, ψ.zero_of_le_dist hdist]
  have hρ_ge_b : ∀ t, b ≤ t → ρ t = 0 := by
    intro t ht
    have hdist : ψ.rOut ≤ dist t c := by
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [c, rOut]; linarith)]
      dsimp [ψ, c, rOut]; linarith
    simp [ρ, ψ.zero_of_le_dist hdist]
  have hρ_int : ∫ t in a..b, ρ t = m := by
    change ∫ t in a..b, (m / ∫ u in a..b, ψ u) * ψ t = m
    rw [intervalIntegral.integral_const_mul, div_mul_cancel₀ _ hI_pos.ne']
  let g : ℝ → ℝ := fun s ↦ m - ∫ u in a..s, ρ u
  have hg_hasDeriv : ∀ s, HasDerivAt g (-ρ s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ ∫ u in a..x, ρ u) (ρ s) s :=
      intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable a s)
        (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hρ_cont.continuousAt
    exact h1.const_sub m
  have hg_deriv : deriv g = fun s ↦ -ρ s := funext fun s ↦ (hg_hasDeriv s).deriv
  have hg_smooth : ContDiff ℝ ∞ g :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hg_hasDeriv s).differentiableAt,
      hg_deriv.symm ▸ hρ_smooth.neg⟩
  have hg_le_a : ∀ s ≤ a, g s = m := by
    intro s hs
    have hz : ∫ u in a..s, ρ u = 0 := by
      calc ∫ u in a..s, ρ u = ∫ _ in a..s, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_ge hs] at hu
            exact hρ_le_a u hu.2
        _ = 0 := intervalIntegral.integral_zero
    simp [g, hz]
  have hg_ge_b : ∀ s, b ≤ s → g s = 0 := by
    intro s hs
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hρ_cont.intervalIntegrable (μ := volume) a b)
      (hρ_cont.intervalIntegrable (μ := volume) b s)
    have hz : ∫ u in b..s, ρ u = 0 := by
      calc ∫ u in b..s, ρ u = ∫ _ in b..s, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_le hs] at hu
            exact hρ_ge_b u hu.1
        _ = 0 := intervalIntegral.integral_zero
    dsimp [g]
    linarith
  have hg_anti : Antitone g :=
    antitone_of_deriv_nonpos (hg_smooth.differentiable (by simp)) fun s ↦ by
      rw [hg_deriv]; linarith [hρ_nn s]
  refine ⟨a, b, g, hδ_pos, hab, hb_lt, hg_smooth, hg_le_a, hg_ge_b, fun s ↦ ?_, fun s ↦ ?_⟩
  · constructor
    · by_cases hs : s ≤ b
      · rw [← hg_ge_b b le_rfl]; exact hg_anti hs
      · rw [hg_ge_b s (le_of_not_ge hs)]
    · by_cases hs : a ≤ s
      · rw [← hg_le_a a le_rfl]; exact hg_anti hs
      · rw [hg_le_a s (le_of_not_ge hs)]
  · rw [hg_deriv]
    exact ⟨by linarith [hρ_lt_pi s], by linarith [hρ_nn s]⟩

end RadialBumpProfile

section MainProof

private lemma hasDerivAt_radial_rot {n : ℕ} (θ t₀ : ℝ) (w₀ : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((θ * (s - t₀) : ℝ) : ℂ)) • w₀)
      (Complex.I • (θ • (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • w₀))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ θ * (s - t₀)) θ t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul θ
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((θ * (s - t₀) : ℝ) : ℂ))
      (Complex.I * (θ : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul Complex.I
  have h3 := h2.cexp.smul_const w₀
  convert h3 using 1
  have hreal : θ • (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • w₀) =
      (θ : ℂ) • (Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • w₀) :=
    (Complex.coe_smul _ _).symm
  rw [hreal, smul_smul, smul_smul]
  congr 1
  ring

private lemma exp_I_real_eq_one_iff {θ : ℝ} :
    Complex.exp (Complex.I * (θ : ℂ)) = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I * (θ : ℂ) = Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI)
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- **Pure-proof under standard Lean axioms of Gromov's Symplectic Non-Squeezing Theorem:** if a
smooth. -/
theorem gromov_nonSqueezing_proof {n : ℕ} [NeZero n] {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hf_smooth : ContDiffOn ℝ ∞ f {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2})
    (hf_maps : ∀ x, ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2 → ((f x).1 0) ^ 2 + ((f x).2 0) ^ 2 < r ^ 2)
    (hf_inj : Set.InjOn f {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2})
    (hf_symp : ∀ x, ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2 → ∀ u v,
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (fderiv ℝ f x u) (fderiv ℝ f x v) =
        stdSymplecticForm u v) :
    R ≤ r := by
  by_contra hlt_not
  push Not at hlt_not
  let eC := toComplexEquiv n
  let fC : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ eC (f (eC.symm w))
  let B : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R
  let U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < R ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hsymm_mem : ∀ w ∈ B, eC.symm w ∈ U := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    change ‖(eC.symm w).1‖ ^ 2 + ‖(eC.symm w).2‖ ^ 2 < R ^ 2
    have hnorm : ‖eC (eC.symm w)‖ ^ 2 = ‖(eC.symm w).1‖ ^ 2 + ‖(eC.symm w).2‖ ^ 2 :=
      norm_sq_toComplexEquiv (eC.symm w)
    rw [eC.apply_symm_apply] at hnorm
    rw [← hnorm]
    exact sq_lt_sq' (by linarith [norm_nonneg w]) hw
  have hfC_smooth : ContDiffOn ℝ ∞ fC B := by
    have h1 : ContDiffOn ℝ ∞ (fun w ↦ f (eC.symm w)) B :=
      hf_smooth.comp eC.symm.toContinuousLinearMap.contDiff.contDiffOn (fun w hw ↦ hsymm_mem w hw)
    exact eC.toContinuousLinearMap.contDiff.contDiffOn.comp h1 (Set.mapsTo_univ _ _)
  have hfC_maps : ∀ w ∈ B, firstSq (fC w) < r ^ 2 := by
    intro w hw
    dsimp [fC]
    rw [firstSq_toComplexEquiv]
    exact hf_maps _ (hsymm_mem w hw)
  have hfC_inj : Set.InjOn fC B := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hf_eq : f (eC.symm w₁) = f (eC.symm w₂) := eC.injective heq
    exact eC.symm.injective (hf_inj (hsymm_mem w₁ hw₁) (hsymm_mem w₂ hw₂) hf_eq)
  have hfC_fderiv : ∀ w ∈ B, fderiv ℝ fC w =
      eC.toContinuousLinearMap.comp
        ((fderiv ℝ f (eC.symm w)).comp eC.symm.toContinuousLinearMap) := by
    intro w hw
    have hf_diff : DifferentiableAt ℝ f (eC.symm w) :=
      (hf_smooth.contDiffAt (hU_open.mem_nhds (hsymm_mem w hw))).differentiableAt (by simp)
    have hcomp1 : HasFDerivAt (fun z ↦ f (eC.symm z))
        ((fderiv ℝ f (eC.symm w)).comp eC.symm.toContinuousLinearMap) w :=
      hf_diff.hasFDerivAt.comp w eC.symm.toContinuousLinearMap.hasFDerivAt
    exact (eC.toContinuousLinearMap.hasFDerivAt.comp w hcomp1).fderiv
  have hfC_symp : ∀ w ∈ B, ∀ u v,
      realInnerC (Complex.I • fderiv ℝ fC w u) (fderiv ℝ fC w v) =
        realInnerC (Complex.I • u) v := by
    intro w hw u v
    rw [hfC_fderiv w hw]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [realInnerC_I_smul_toComplexEquiv, hf_symp _ (hsymm_mem w hw),
      ← realInnerC_I_smul_toComplexEquiv, eC.apply_symm_apply, eC.apply_symm_apply]
  let R₁ : ℝ := (r + R) / 2
  have hr_lt_R₁ : r < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt_R : R₁ < R := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := hr.trans hr_lt_R₁
  let K : Set (EuclideanSpace ℂ (Fin n)) := Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁
  have hK_sub_B : K ⊆ B := Metric.closedBall_subset_ball hR₁_lt_R
  have hK_compact : IsCompact K := isCompact_closedBall 0 R₁
  have hK_nonempty : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR₁_pos.le⟩
  have hfC_cont_K : ContinuousOn fC K := (hfC_smooth.continuousOn).mono hK_sub_B
  obtain ⟨w₁, hw₁K, hw₁_max⟩ := hK_compact.exists_isMaxOn hK_nonempty
    (contDiff_firstSq.continuous.comp_continuousOn hfC_cont_K)
  obtain ⟨w₂, hw₂K, hw₂_max⟩ := hK_compact.exists_isMaxOn hK_nonempty
    (contDiff_restSq.continuous.comp_continuousOn hfC_cont_K)
  have hfs_w₁_lt : firstSq (fC w₁) < r ^ 2 := hfC_maps w₁ (hK_sub_B hw₁K)
  let r₁ : ℝ := Real.sqrt ((firstSq (fC w₁) + r ^ 2) / 2)
  have hr₁_sq_pos : 0 < (firstSq (fC w₁) + r ^ 2) / 2 := by
    have := firstSq_nonneg (fC w₁); positivity
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hr₁_sq_pos
  have hr₁_sq : r₁ ^ 2 = (firstSq (fC w₁) + r ^ 2) / 2 := Real.sq_sqrt hr₁_sq_pos.le
  have hr₁_lt_r : r₁ < r := by
    have hsq : r₁ ^ 2 < r ^ 2 := by linarith
    nlinarith [hr₁_pos, hr]
  have hK_firstSq : ∀ w ∈ K, firstSq (fC w) ≤ r₁ ^ 2 := fun w hw ↦ by
    have hle : firstSq (fC w) ≤ firstSq (fC w₁) := hw₁_max hw
    linarith
  let M : ℝ := Real.sqrt (restSq (fC w₂) + 1)
  have hM_sq_pos : 0 < restSq (fC w₂) + 1 := by
    have := restSq_nonneg (fC w₂); linarith
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hM_sq_pos
  have hM_sq : M ^ 2 = restSq (fC w₂) + 1 := Real.sq_sqrt hM_sq_pos.le
  have hK_restSq : ∀ w ∈ K, restSq (fC w) ≤ M ^ 2 := fun w hw ↦ by
    have hle : restSq (fC w) ≤ restSq (fC w₂) := hw₂_max hw
    linarith
  let m : ℝ := Real.pi * ((r + R₁) / 2) ^ 2
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_gt : Real.pi * r₁ ^ 2 < m := by
    dsimp [m]
    have h1 : r₁ < (r + R₁) / 2 := by linarith
    have h2 : r₁ ^ 2 < ((r + R₁) / 2) ^ 2 := sq_lt_sq' (by linarith) h1
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos
  have hm_lt : m < Real.pi * R₁ ^ 2 := by
    dsimp [m]
    have h1 : (r + R₁) / 2 < R₁ := by linarith
    have h2 : ((r + R₁) / 2) ^ 2 < R₁ ^ 2 := sq_lt_sq' (by linarith) h1
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos
  obtain ⟨a, b, g, ha_pos, hab, hb_lt, hg_smooth, hg_le_a, hg_ge_b, hg_bounds, hg_deriv⟩ :=
    exists_radial_bump_profile hm_pos hm_lt
  let G : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ g (‖w‖ ^ 2)
  have hG_smooth : ContDiff ℝ ∞ G := hg_smooth.comp contDiff_norm_sq_complex
  have hG_hasFDeriv : ∀ w : EuclideanSpace ℂ (Fin n),
      HasFDerivAt G (realInnerCLM ((2 * deriv g (‖w‖ ^ 2)) • w)) w := by
    intro w
    have hg_fd : HasDerivAt g (deriv g (‖w‖ ^ 2)) (‖w‖ ^ 2) :=
      (hg_smooth.differentiable (by simp) (‖w‖ ^ 2)).hasDerivAt
    have hcomp := hg_fd.comp_hasFDerivAt w (hasFDerivAt_norm_sq_complex w)
    have hclm : deriv g (‖w‖ ^ 2) • realInnerCLM ((2 : ℝ) • w) =
        realInnerCLM ((2 * deriv g (‖w‖ ^ 2)) • w) := by
      ext v
      simp only [smul_apply, realInnerCLM_apply, realInnerC_real_smul_left, smul_eq_mul]
      ring
    rwa [hclm] at hcomp
  have hG_grad : ∀ w : EuclideanSpace ℂ (Fin n),
      gradC G w = (2 * deriv g (‖w‖ ^ 2)) • w := fun w ↦
    gradC_eq_of_hasFDerivAt (hG_hasFDeriv w)
  let ι : B → EuclideanSpace ℂ (Fin n) := fun w ↦ fC w.val
  have hι_inj : Function.Injective ι := fun w₁ w₂ heq ↦
    Subtype.ext (hfC_inj w₁.property w₂.property heq)
  let H : EuclideanSpace ℂ (Fin n) → ℝ := Function.extend ι (fun w ↦ G w.val) (fun _ ↦ 0)
  have hH_comp : ∀ w ∈ B, H (fC w) = G w := fun w hw ↦
    hι_inj.extend_apply (fun x : B ↦ G x.val) (fun _ ↦ 0) ⟨w, hw⟩
  have hH_zero_out : ∀ z, z ∉ fC '' B → H z = 0 := by
    intro z hz
    have hnot : z ∉ Set.range ι := by
      rintro ⟨⟨w, hw⟩, rfl⟩
      exact hz ⟨w, hw, rfl⟩
    exact Function.extend_apply' (fun x : B ↦ G x.val) (fun _ ↦ 0) z hnot
  let Kb : Set (EuclideanSpace ℂ (Fin n)) :=
    Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (Real.sqrt b)
  have hsqrtb_lt_R₁ : Real.sqrt b < R₁ := by
    rw [Real.sqrt_lt' hR₁_pos]
    exact hb_lt
  have hKb_sub_K : Kb ⊆ K := Metric.closedBall_subset_closedBall hsqrtb_lt_R₁.le
  have hKb_sub_B : Kb ⊆ B := hKb_sub_K.trans hK_sub_B
  have hfKb_compact : IsCompact (fC '' Kb) :=
    (isCompact_closedBall 0 (Real.sqrt b)).image_of_continuousOn
      ((hfC_smooth.continuousOn).mono hKb_sub_B)
  have hfKb_closed : IsClosed (fC '' Kb) := hfKb_compact.isClosed
  have hH_zero_outside_Kb : ∀ z, z ∉ fC '' Kb → H z = 0 := by
    intro z hz
    by_cases hmem : z ∈ fC '' B
    · rcases hmem with ⟨w, hwB, rfl⟩
      have hw_not : w ∉ Kb := fun hwKb ↦ hz ⟨w, hwKb, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw_not
      have hb_le : b ≤ ‖w‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg b) hw_not.le 2
        rwa [Real.sq_sqrt (ha_pos.trans hab).le] at hsq
      rw [hH_comp w hwB]
      exact hg_ge_b (‖w‖ ^ 2) hb_le
    · exact hH_zero_out z hmem
  have hH_smooth : ContDiff ℝ (2 : ℕ∞) H := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hmem : z ∈ fC '' B
    · rcases hmem with ⟨w, hwB, rfl⟩
      have hfC_at : ContDiffAt ℝ ∞ fC w := hfC_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hwB)
      obtain ⟨e, he⟩ := exists_cle_of_preserves_omega (hfC_symp w hwB)
      have hfC_fd : HasFDerivAt fC
          (e : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) w := by
        rw [he]
        exact (hfC_at.differentiableAt (by simp)).hasFDerivAt
      let φ := hfC_at.localInverse hfC_fd (by simp)
      have hstrict : HasStrictFDerivAt fC
          (e : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) w :=
        hfC_at.hasStrictFDerivAt hfC_fd (by simp)
      have hφ_smooth : ContDiffAt ℝ ∞ φ (fC w) := hfC_at.to_localInverse hfC_fd (by simp)
      have hφ_tend : Tendsto φ (𝓝 (fC w)) (𝓝 w) := hstrict.localInverse_tendsto
      have hφ_mem : ∀ᶠ y in 𝓝 (fC w), φ y ∈ B := hφ_tend (Metric.isOpen_ball.mem_nhds hwB)
      have hφ_rinv : ∀ᶠ y in 𝓝 (fC w), fC (φ y) = y := hstrict.eventually_right_inverse
      have hev : H =ᶠ[𝓝 (fC w)] (fun y ↦ G (φ y)) := by
        filter_upwards [hφ_mem, hφ_rinv] with y hyB hyinv
        calc H y = H (fC (φ y)) := congrArg H hyinv.symm
          _ = G (φ y) := hH_comp (φ y) hyB
      have hcomp_smooth : ContDiffAt ℝ ∞ (fun y ↦ G (φ y)) (fC w) :=
        hG_smooth.contDiffAt.comp (fC w) hφ_smooth
      exact (hcomp_smooth.congr_of_eventuallyEq hev).of_le (by simp)
    · have hz_out : z ∈ (fC '' Kb)ᶜ := fun hzKb ↦ hmem (Set.image_mono hKb_sub_B hzKb)
      have hev : H =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hfKb_closed.isOpen_compl.mem_nhds hz_out] with y hy
        exact hH_zero_outside_Kb y hy
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hH_bounds : ∀ z, 0 ≤ H z ∧ H z ≤ m := by
    intro z
    by_cases hmem : z ∈ fC '' B
    · rcases hmem with ⟨w, hwB, rfl⟩
      rw [hH_comp w hwB]
      exact hg_bounds (‖w‖ ^ 2)
    · rw [hH_zero_out z hmem]
      exact ⟨le_rfl, hm_pos.le⟩
  have hH_supp : ∀ z, r₁ ^ 2 < firstSq z ∨ M ^ 2 < restSq z → H z = 0 := by
    intro z hfar
    refine hH_zero_outside_Kb z fun hzKb ↦ ?_
    rcases hzKb with ⟨w, hwKb, rfl⟩
    have hwK : w ∈ K := hKb_sub_K hwKb
    rcases hfar with h1 | h2
    · linarith [hK_firstSq w hwK]
    · linarith [hK_restSq w hwK]
  have hH_peak : ∃ δ₀ > 0, ∀ z, ‖z - fC 0‖ < δ₀ → H z = m := by
    have h0B : (0 : EuclideanSpace ℂ (Fin n)) ∈ B := Metric.mem_ball_self hR
    have hfC_at : ContDiffAt ℝ ∞ fC 0 := hfC_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds h0B)
    obtain ⟨e, he⟩ := exists_cle_of_preserves_omega (hfC_symp 0 h0B)
    have hfC_fd : HasFDerivAt fC
        (e : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) 0 := by
      rw [he]
      exact (hfC_at.differentiableAt (by simp)).hasFDerivAt
    let φ₀ := hfC_at.localInverse hfC_fd (by simp)
    have hstrict : HasStrictFDerivAt fC
        (e : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) 0 :=
      hfC_at.hasStrictFDerivAt hfC_fd (by simp)
    have hφ₀_tend : Tendsto φ₀ (𝓝 (fC 0)) (𝓝 0) := hstrict.localInverse_tendsto
    have hρ_pos : 0 < min R (Real.sqrt a) := lt_min hR (Real.sqrt_pos.mpr ha_pos)
    have hφ₀_small : ∀ᶠ y in 𝓝 (fC 0), φ₀ y ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n))
        (min R (Real.sqrt a)) :=
      hφ₀_tend (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
    have hφ₀_rinv : ∀ᶠ y in 𝓝 (fC 0), fC (φ₀ y) = y := hstrict.eventually_right_inverse
    have hev : ∀ᶠ y in 𝓝 (fC 0), H y = m := by
      filter_upwards [hφ₀_small, hφ₀_rinv] with y hysmall hyinv
      rw [Metric.mem_ball, dist_zero_right] at hysmall
      have hyB : φ₀ y ∈ B := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hysmall.trans_le (min_le_left _ _)
      have hya : ‖φ₀ y‖ ^ 2 ≤ a := by
        have hlt : ‖φ₀ y‖ < Real.sqrt a := hysmall.trans_le (min_le_right _ _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
        rwa [Real.sq_sqrt ha_pos.le] at hsq
      rw [← hyinv, hH_comp (φ₀ y) hyB]
      exact hg_le_a (‖φ₀ y‖ ^ 2) hya
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ₀, hδ₀_pos, hδ₀⟩
    exact ⟨δ₀, hδ₀_pos, fun z hz ↦ hδ₀ (by simpa [dist_eq_norm] using hz)⟩
  obtain ⟨δ₀, hδ₀_pos, hpeak⟩ := hH_peak
  obtain ⟨x, hx_ode, hx_per, hx_nc⟩ := exists_nonconst_periodic_orbit_cylinder
    hr₁_pos hM_pos hm_gt hδ₀_pos hH_smooth hH_bounds hH_supp hpeak
  have hgradH_zero_out : ∀ z, z ∉ fC '' Kb → gradC H z = 0 := by
    intro z hz
    have hev : H =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hfKb_closed.isOpen_compl.mem_nhds hz] with y hy
      exact hH_zero_outside_Kb y hy
    have hf0 : HasFDerivAt H (realInnerCLM (0 : EuclideanSpace ℂ (Fin n))) z := by
      have h0 : realInnerCLM (0 : EuclideanSpace ℂ (Fin n)) = 0 := by ext v; simp
      rw [h0]
      exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hev
    exact gradC_eq_of_hasFDerivAt hf0
  have hex_hit : ∃ t₀ : ℝ, x t₀ ∈ fC '' Kb := by
    by_contra hnone
    push Not at hnone
    have hderiv0 : ∀ t : ℝ, deriv x t = 0 := by
      intro t
      have h := hx_ode t
      rw [hgradH_zero_out (x t) (hnone t), smul_zero, neg_zero] at h
      exact h.deriv
    have hdiff : Differentiable ℝ x := fun t ↦ (hx_ode t).differentiableAt
    rcases hx_nc with ⟨t₁, t₂, hne⟩
    exact hne (is_const_of_deriv_eq_zero hdiff hderiv0 t₁ t₂)
  obtain ⟨t₀, w₀, hw₀Kb, hw₀_eq⟩ := hex_hit
  let s₀ : ℝ := ‖w₀‖ ^ 2
  let θ : ℝ := -(2 * deriv g s₀)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith [(hg_deriv s₀).2]
  have hθ_lt : θ < 2 * Real.pi := by dsimp [θ]; linarith [(hg_deriv s₀).1]
  let w : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
    Complex.exp (Complex.I * ((θ * (t - t₀) : ℝ) : ℂ)) • w₀
  have hw_norm : ∀ t, ‖w t‖ = ‖w₀‖ := fun t ↦ by
    dsimp [w]
    rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hw_mem_B : ∀ t, w t ∈ B := fun t ↦ by
    have hw₀B : w₀ ∈ B := hKb_sub_B hw₀Kb
    rw [Metric.mem_ball, dist_zero_right] at hw₀B ⊢
    rwa [hw_norm t]
  have hw_ode : ∀ t, HasDerivAt w (-(Complex.I • gradC G (w t))) t := by
    intro t
    have hrot := hasDerivAt_radial_rot θ t₀ w₀ t
    have hgrad_eq : -(Complex.I • gradC G (w t)) = Complex.I • (θ • w t) := by
      rw [hG_grad (w t), hw_norm t]
      have hneg : (2 * deriv g s₀) • w t = -(θ • w t) := by
        dsimp [θ, s₀]
        rw [neg_smul, neg_neg]
      rw [hneg, smul_neg, neg_neg]
    rw [hgrad_eq]
    exact hrot
  let y : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ fC (w t)
  have hy_t0 : y t₀ = x t₀ := by
    simp [y, w, hw₀_eq]
  have hy_ode : ∀ t, HasDerivAt y (-(Complex.I • gradC H (y t))) t := by
    intro t
    have hwtB : w t ∈ B := hw_mem_B t
    have hfC_diff : DifferentiableAt ℝ fC (w t) :=
      (hfC_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hwtB)).differentiableAt (by simp)
    have hchain : HasDerivAt y (fderiv ℝ fC (w t) (-(Complex.I • gradC G (w t)))) t :=
      hfC_diff.hasFDerivAt.comp_hasDerivAt t (hw_ode t)
    have hgrad_rel : ∀ v, realInnerC (gradC G (w t)) v =
        realInnerC (gradC H (fC (w t))) (fderiv ℝ fC (w t) v) := by
      intro v
      have hH_fd : HasFDerivAt H (realInnerCLM (gradC H (fC (w t)))) (fC (w t)) :=
        hasFDerivAt_gradC ((hH_smooth.differentiable (by simp)) (fC (w t)))
      have hcomp_fd : HasFDerivAt (fun u ↦ H (fC u))
          ((realInnerCLM (gradC H (fC (w t)))).comp (fderiv ℝ fC (w t))) (w t) :=
        hH_fd.comp (w t) hfC_diff.hasFDerivAt
      have hev : (fun u ↦ H (fC u)) =ᶠ[𝓝 (w t)] G := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hwtB] with u huB
        exact hH_comp u huB
      have hG_fd1 : HasFDerivAt G
          ((realInnerCLM (gradC H (fC (w t)))).comp (fderiv ℝ fC (w t))) (w t) :=
        hcomp_fd.congr_of_eventuallyEq hev.symm
      have hG_fd2 : HasFDerivAt G (realInnerCLM (gradC G (w t))) (w t) :=
        hasFDerivAt_gradC (hG_smooth.differentiable (by simp) (w t))
      have heq_clm := hG_fd2.unique hG_fd1
      have hv := congrArg (fun L ↦ L v) heq_clm
      simpa [realInnerCLM_apply] using hv
    have hpush := symplectic_pushforward_ham_vec (hfC_symp (w t) hwtB) hgrad_rel
    rwa [hpush] at hchain
  have hgradH_c1 : ContDiff ℝ (1 : ℕ∞) (gradC H) := contDiff_gradC (k := (1 : ℕ∞)) hH_smooth
  have hgradH_diff : Differentiable ℝ (gradC H) := hgradH_c1.differentiable (by simp)
  have hfderiv_cont : Continuous (fun z ↦ ‖fderiv ℝ (gradC H) z‖) :=
    continuous_norm.comp (hgradH_c1.continuous_fderiv (by simp))
  obtain ⟨L₀, hL₀⟩ := hfKb_compact.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hfderiv_le : ∀ z, ‖fderiv ℝ (gradC H) z‖ ≤ L := by
    intro z
    by_cases hz : z ∈ fC '' Kb
    · have h1 := hL₀ z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · have hev : gradC H =ᶠ[𝓝 z] (fun _ ↦ (0 : EuclideanSpace ℂ (Fin n))) := by
        filter_upwards [hfKb_closed.isOpen_compl.mem_nhds hz] with q hq
        exact hgradH_zero_out q hq
      have hfd0 : fderiv ℝ (gradC H) z = 0 :=
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℂ (Fin n)) z).congr_of_eventuallyEq
          hev).fderiv
      rw [hfd0, norm_zero]
      exact hL_nn
  let negSmulI : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ -(Complex.I • v)
        map_add' := fun u v ↦ by rw [smul_add, neg_add]
        map_smul' := fun c v ↦ by
          change -(Complex.I • (c • v)) = c • (-(Complex.I • v))
          rw [smul_neg, smul_comm c Complex.I v] }
      1
      fun v ↦ by
        change ‖-(Complex.I • v)‖ ≤ 1 * ‖v‖
        rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hnegSmulI_norm : ‖negSmulI‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hvf_lip : LipschitzWith L.toNNReal (fun z ↦ -(Complex.I • gradC H z)) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (negSmulI.differentiable.comp hgradH_diff) fun z ↦ ?_
    have hfd : fderiv ℝ (fun q ↦ -(Complex.I • gradC H q)) z =
        negSmulI.comp (fderiv ℝ (gradC H) z) :=
      (negSmulI.hasFDerivAt.comp z (hgradH_diff z).hasFDerivAt).fderiv
    rw [hfd, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nn]
    calc
      ‖negSmulI.comp (fderiv ℝ (gradC H) z)‖
        ≤ ‖negSmulI‖ * ‖fderiv ℝ (gradC H) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * L := mul_le_mul hnegSmulI_norm (hfderiv_le z) (norm_nonneg _) zero_le_one
      _ = L := one_mul _
  have hx_eq_y : x = y :=
    ODE_solution_unique_univ
      (v := fun _ z ↦ -(Complex.I • gradC H z))
      (s := fun _ ↦ Set.univ)
      (K := L.toNNReal)
      (fun _ ↦ hvf_lip.lipschitzOnWith)
      (fun t ↦ ⟨hx_ode t, trivial⟩)
      (fun t ↦ ⟨hy_ode t, trivial⟩)
      hy_t0.symm
  have hw_per : w (t₀ + 1) = w t₀ := by
    have h1 : fC (w (t₀ + 1)) = fC (w t₀) := by
      change y (t₀ + 1) = y t₀
      rw [← hx_eq_y]
      exact hx_per t₀
    exact hfC_inj (hw_mem_B (t₀ + 1)) (hw_mem_B t₀) h1
  have hrot_eq : Complex.exp (Complex.I * (θ : ℂ)) • w₀ = w₀ := by
    simpa [w, add_sub_cancel_left] using hw_per
  by_cases hw0 : w₀ = 0
  · rcases hx_nc with ⟨t₁, t₂, hne⟩
    exact hne (by simp [hx_eq_y, y, w, hw0])
  · have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      have hsub : (Complex.exp (Complex.I * (θ : ℂ)) - 1) • w₀ = 0 := by
        rw [sub_smul, one_smul, hrot_eq, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hw0
    obtain ⟨k, hk⟩ := exp_I_real_eq_one_iff.mp hexp1
    have hk0 : k = 0 := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
      have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h0' : (0 : ℤ) ≤ k := by exact_mod_cast h0
      have h1' : k < 1 := by exact_mod_cast h1
      omega
    have hθ0 : θ = 0 := by rw [hk, hk0]; simp
    rcases hx_nc with ⟨t₁, t₂, hne⟩
    exact hne (by simp [hx_eq_y, y, w, hθ0])

end MainProof

end TauCeti
