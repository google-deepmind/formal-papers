/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LSeries.SelbergZeta.GaussBonnet
public import PaperLib.NumberTheory.LSeries.SelbergZeta.OrbitCounting
public import PaperLib.NumberTheory.LSeries.SelbergZeta.ResolventIdentity
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Complex.Fuchsian.Covolume
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Automorphic Green Kernel and Hilbert–Schmidt Resolvent Operator

For a cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` with Dirichlet fundamental domain
`F := dirichletDomain Γ UpperHalfPlane.I` and restricted hyperbolic measure
`dirichletMeasure Γ := volume.restrict F`, this module constructs:

1. The automorphic Green kernel
   `automorphicKernel Γ s z w := ∑' γ : Γ, greenKernel s (dist z (γ • w))` (`s > 1`),
   proving absolute convergence, symmetry, `Γ`-bi-invariance, row/column integral
   `(s(s - 1))⁻¹`, and a uniform `L²(F)` slice bound via the positive systole of `Γ`.
2. The automorphic kernel convolution identity:
   `∫ ζ, K_s(z, ζ) * K_a(ζ, w) ∂μF = (∑' γ : Γ, greenDiff s a (d(z, γ • w))) /`
   `(a(a - 1) - s(s - 1))`.
3. The bounded, self-adjoint, Hilbert–Schmidt (hence compact) resolvent operator
   `resolventOp Γ s : Lp ℂ 2 (dirichletMeasure Γ) →L[ℂ] Lp ℂ 2 (dirichletMeasure Γ)`
   with operator norm `‖resolventOp Γ s‖ ≤ (s * (s - 1))⁻¹`, finite Hilbert–Schmidt
   energy, and the Hilbert resolvent identity
   `resolventOp Γ s - resolventOp Γ a = (a(a-1) - s(s-1)) • (R_s ∘L R_a)`.

## Main Declarations

* `PaperLib.NumberTheory.SelbergZeta.dirichletMeasure`
* `PaperLib.NumberTheory.SelbergZeta.automorphicKernel`
* `PaperLib.NumberTheory.SelbergZeta.automorphicKernel_symm`
* `PaperLib.NumberTheory.SelbergZeta.lintegral_automorphicKernel_eq`
* `PaperLib.NumberTheory.SelbergZeta.exists_lintegral_automorphicKernel_sq_le`
* `PaperLib.NumberTheory.SelbergZeta.lintegral_automorphicKernel_mul_automorphicKernel`
* `PaperLib.NumberTheory.SelbergZeta.resolventFun`
* `PaperLib.NumberTheory.SelbergZeta.resolventOp`
* `PaperLib.NumberTheory.SelbergZeta.norm_resolventOp_le`
* `PaperLib.NumberTheory.SelbergZeta.isSymmetric_resolventOp`
* `PaperLib.NumberTheory.SelbergZeta.hilbertSchmidtEnergy_resolventOp_ne_top`
* `PaperLib.NumberTheory.SelbergZeta.isCompactOperator_resolventOp`
* `PaperLib.NumberTheory.SelbergZeta.resolventOp_sub_resolventOp`

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87.
* D. A. Hejhal, *The Selberg Trace Formula for `PSL(2, ℝ)`*, Vol. 1, LNM **548**, Springer (1976),
  Ch. 1–2.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., GSM **53**, AMS (2002), Ch. 1–4.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real Set UpperHalfPlane TauCeti TauCeti.Fuchsian
open scoped MatrixGroups ENNReal InnerProductSpace

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Dirichlet Domain Measure -/

/-- The hyperbolic area measure restricted to the Dirichlet fundamental domain
`dirichletDomain Γ I` of a Fuchsian group `Γ ≤ PSL(2, ℝ)`. -/
def dirichletMeasure (Γ : Subgroup PSL(2, ℝ)) : Measure ℍ :=
  (volume : Measure ℍ).restrict (dirichletDomain Γ UpperHalfPlane.I)

/-- Definitional unfolding of `dirichletMeasure`. -/
theorem dirichletMeasure_def (Γ : Subgroup PSL(2, ℝ)) :
    dirichletMeasure Γ = (volume : Measure ℍ).restrict (dirichletDomain Γ UpperHalfPlane.I) := by
  rfl

/-- `dirichletDomain Γ I` has hyperbolic area `4π(g - 1) > 0` and `< ∞`. -/
theorem volume_dirichletDomain_eq_covolume (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    (volume : Measure ℍ) (dirichletDomain Γ UpperHalfPlane.I) = MeasureTheory.covolume Γ ℍ :=
  ((isFundamentalDomain_dirichletDomain_I Γ).covolume_eq_volume (volume : Measure ℍ)).symm

/-- `dirichletMeasure Γ` is a finite measure for every cocompact torsion-free `Γ`. -/
instance isFiniteMeasure_dirichletMeasure (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    IsFiniteMeasure (dirichletMeasure Γ) := by
  refine ⟨?_⟩
  rw [dirichletMeasure, Measure.restrict_apply_univ, volume_dirichletDomain_eq_covolume,
    covolume_eq_four_pi_mul_surfaceGenus_sub_one]
  exact ENNReal.ofReal_lt_top

/-- The Dirichlet fundamental domain has strictly positive hyperbolic area. -/
theorem dirichletMeasure_univ_pos (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    0 < dirichletMeasure Γ univ := by
  rw [dirichletMeasure, Measure.restrict_apply_univ, volume_dirichletDomain_eq_covolume,
    covolume_eq_four_pi_mul_surfaceGenus_sub_one]
  have hg : (2 : ℝ) ≤ (Fuchsian.surfaceGenus Γ : ℝ) := by
    exact_mod_cast two_le_surfaceGenus_of_isCocompactTorsionFree Γ
  exact ENNReal.ofReal_pos.2 (by nlinarith [Real.pi_pos])

/-! ### 2. The Automorphic Green Kernel -/

/-- The automorphic Green kernel on `ℍ × ℍ` for `Γ ≤ PSL(2, ℝ)` and `s > 1`:
`K_s(z, w) = ∑' γ : Γ, G_s(d(z, γ • w))`. -/
def automorphicKernel (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) (z w : ℍ) : ℝ :=
  ∑' γ : Γ, greenKernel s (dist z (γ • w))

/-- Definitional unfolding of `automorphicKernel`. -/
theorem automorphicKernel_def (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) (z w : ℍ) :
    automorphicKernel Γ s z w = ∑' γ : Γ, greenKernel s (dist z (γ • w)) := by
  rfl

/-- At most one `γ ∈ Γ` brings `γ • w` within half the systole of `z`. -/
private theorem eq_of_dist_lt_half_systole {Γ : Subgroup PSL(2, ℝ)} {δ : ℝ}
    (hsyst : ∀ γ : Γ, γ ≠ 1 → ∀ z : ℍ, δ ≤ dist z (γ • z))
    {z w : ℍ} {γ₁ γ₂ : Γ}
    (h1 : dist z (γ₁ • w) < δ / 2) (h2 : dist z (γ₂ • w) < δ / 2) :
    γ₁ = γ₂ := by
  by_contra hne
  have hne' : γ₁⁻¹ * γ₂ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.1 h)
  have hsep := hsyst (γ₁⁻¹ * γ₂) hne' w
  have hdist : dist (γ₁ • w) (γ₂ • w) = dist w ((γ₁⁻¹ * γ₂) • w) := by
    have hd := (isometry_smul ℍ (γ₁ : PSL(2, ℝ))).dist_eq w ((γ₁⁻¹ * γ₂) • w)
    change dist (γ₁ • w) (γ₁ • ((γ₁⁻¹ * γ₂) • w)) = _ at hd
    rw [← mul_smul, mul_inv_cancel_left] at hd
    exact hd
  have htri := dist_triangle (γ₁ • w) z (γ₂ • w)
  rw [dist_comm (γ₁ • w) z] at htri
  linarith

/-- For every `s > 1` and `z, w ∈ ℍ`, the orbital series
`∑' γ : Γ, G_s(d(z, γ • w))` converges. -/
theorem summable_greenKernel_orbit (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z w : ℍ) :
    Summable fun γ : Γ ↦ greenKernel s (dist z (γ • w)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  obtain ⟨Cs, hCs, hG⟩ := exists_greenKernel_exp_le hs0 (half_pos hδ)
  obtain ⟨M, _, hexp⟩ := exists_tsum_exp_neg_mul_dist_le Γ hs
  have hsum_exp : Summable fun γ : Γ ↦ Cs * Real.exp (-s * dist z (γ • w)) :=
    (hexp z w).1.mul_left Cs
  have hfin : ({γ : Γ | dist z (γ • w) < δ / 2}).Finite :=
    Set.Subsingleton.finite fun γ₁ h1 γ₂ h2 ↦ eq_of_dist_lt_half_systole hsyst h1 h2
  refine Summable.of_nonneg_of_le (fun _ ↦ greenKernel_nonneg hs0) (f := fun γ : Γ ↦
      (if dist z (γ • w) < δ / 2 then greenKernel s (dist z (γ • w)) else 0) +
        Cs * Real.exp (-s * dist z (γ • w))) (fun γ ↦ ?_) ?_
  · by_cases h : dist z (γ • w) < δ / 2
    · simp only [h, ite_true]
      linarith [mul_nonneg hCs.le (Real.exp_nonneg (-s * dist z (γ • w)))]
    · simp only [h, ite_false, zero_add]
      exact hG _ (not_lt.1 h)
  · refine Summable.add ?_ hsum_exp
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun γ hγ ↦ by
      have hnot : ¬dist z (γ • w) < δ / 2 := by simpa [Set.Finite.mem_toFinset] using hγ
      simp [hnot]

/-- `automorphicKernel Γ s z w ≥ 0` for `s > 0`. -/
theorem automorphicKernel_nonneg (Γ : Subgroup PSL(2, ℝ)) {s : ℝ} (hs : 0 < s) (z w : ℍ) :
    0 ≤ automorphicKernel Γ s z w :=
  tsum_nonneg fun _ ↦ greenKernel_nonneg hs

/-- Symmetry of the automorphic Green kernel: `K_s(z, w) = K_s(w, z)`. -/
theorem automorphicKernel_symm (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) (z w : ℍ) :
    automorphicKernel Γ s z w = automorphicKernel Γ s w z := by
  unfold automorphicKernel
  rw [← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  congr 1
  rw [Equiv.inv_apply]
  have h := (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq z (γ⁻¹ • w)
  change dist (γ • z) (γ • (γ⁻¹ • w)) = dist z (γ⁻¹ • w) at h
  rw [smul_inv_smul] at h
  rw [← h, dist_comm]

/-- Left `Γ`-invariance of `automorphicKernel`. -/
theorem automorphicKernel_smul_left (Γ : Subgroup PSL(2, ℝ)) (s : ℝ) (γ₀ : Γ) (z w : ℍ) :
    automorphicKernel Γ s (γ₀ • z) w = automorphicKernel Γ s z w := by
  unfold automorphicKernel
  rw [← (Equiv.mulLeft γ₀).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  congr 1
  rw [Equiv.coe_mulLeft, mul_smul]
  exact (isometry_smul ℍ (γ₀ : PSL(2, ℝ))).dist_eq z (γ • w)

/-- Right `Γ`-invariance of `automorphicKernel`. -/
theorem automorphicKernel_smul_right (Γ : Subgroup PSL(2, ℝ)) (s : ℝ)
    (γ₀ : Γ) (z w : ℍ) :
    automorphicKernel Γ s z (γ₀ • w) = automorphicKernel Γ s z w := by
  rw [automorphicKernel_symm, automorphicKernel_smul_left, automorphicKernel_symm]

/-- Joint measurability of `(z, w) ↦ automorphicKernel Γ s z w`. -/
@[fun_prop]
theorem measurable_automorphicKernel (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) :
    Measurable (Function.uncurry (automorphicKernel Γ s)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hterm : ∀ γ : Γ, Measurable fun p : ℍ × ℍ ↦
      greenKernel s (dist p.1 (γ • p.2)) := fun γ ↦
    (measurable_greenKernel hs0).comp
      (continuous_fst.dist ((continuous_const_smul γ).comp continuous_snd)).measurable
  have hmeas_enn : Measurable fun p : ℍ × ℍ ↦
      ∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist p.1 (γ • p.2))) :=
    Measurable.tsum fun γ ↦ ENNReal.measurable_ofReal.comp (hterm γ)
  have heq : Function.uncurry (automorphicKernel Γ s) =
      fun p : ℍ × ℍ ↦
        (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist p.1 (γ • p.2)))).toReal := by
    ext ⟨z, w⟩
    simp only [Function.uncurry_apply_pair]
    have hnn := automorphicKernel_nonneg Γ hs0 z w
    unfold automorphicKernel at hnn ⊢
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ greenKernel_nonneg hs0)
      (summable_greenKernel_orbit Γ hs z w),
      ENNReal.toReal_ofReal hnn]
  rw [heq]
  exact ENNReal.measurable_toReal.comp hmeas_enn

/-- Measurability of `w ↦ automorphicKernel Γ s z w` for fixed `z ∈ ℍ`. -/
@[fun_prop]
theorem measurable_automorphicKernel_right (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Measurable fun w : ℍ ↦ automorphicKernel Γ s z w := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hterm : ∀ γ : Γ, Measurable fun w : ℍ ↦
      ENNReal.ofReal (greenKernel s (dist z (γ • w))) := fun γ ↦
    ENNReal.measurable_ofReal.comp
      ((measurable_greenKernel hs0).comp
        (continuous_const.dist (continuous_const_smul γ)).measurable)
  have heq : (fun w : ℍ ↦ automorphicKernel Γ s z w) =
      fun w : ℍ ↦
        (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)))).toReal := by
    ext w
    have hnn := automorphicKernel_nonneg Γ hs0 z w
    unfold automorphicKernel at hnn ⊢
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ greenKernel_nonneg hs0)
      (summable_greenKernel_orbit Γ hs z w),
      ENNReal.toReal_ofReal hnn]
  rw [heq]
  exact ENNReal.measurable_toReal.comp (Measurable.tsum hterm)

/-- Measurability of `z ↦ automorphicKernel Γ s z w` for fixed `w ∈ ℍ`. -/
@[fun_prop]
theorem measurable_automorphicKernel_left (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (w : ℍ) :
    Measurable fun z : ℍ ↦ automorphicKernel Γ s z w := by
  have heq : (fun z : ℍ ↦ automorphicKernel Γ s z w) =
      fun z : ℍ ↦ automorphicKernel Γ s w z :=
    funext fun z ↦ automorphicKernel_symm Γ s z w
  rw [heq]
  exact measurable_automorphicKernel_right Γ hs w

/-- `ENNReal.ofReal (K_s(z, w)) = ∑' γ : Γ, ENNReal.ofReal (G_s(d(z, γ • w)))`. -/
theorem ofReal_automorphicKernel (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z w : ℍ) :
    ENNReal.ofReal (automorphicKernel Γ s z w) =
      ∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w))) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ greenKernel_nonneg (lt_trans zero_lt_one hs))
    (summable_greenKernel_orbit Γ hs z w)

/-- `∫⁻ w, ENNReal.ofReal (K_s(z, w)) ∂μF = ENNReal.ofReal (s * (s - 1))⁻¹`. -/
theorem lintegral_automorphicKernel_eq (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) ∂(dirichletMeasure Γ) =
      ENNReal.ofReal (s * (s - 1))⁻¹ := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  simp_rw [ofReal_automorphicKernel Γ hs]
  have hmeas_γ : ∀ γ : Γ, Measurable fun w : ℍ ↦
      ENNReal.ofReal (greenKernel s (dist z (γ • w))) := fun γ ↦
    ENNReal.measurable_ofReal.comp
      ((measurable_greenKernel hs0).comp
        (continuous_const.dist (continuous_const_smul γ)).measurable)
  rw [lintegral_tsum fun γ ↦ (hmeas_γ γ).aemeasurable]
  rw [dirichletMeasure, ← (isFundamentalDomain_dirichletDomain_I Γ).lintegral_eq_tsum''
    (fun ζ ↦ ENNReal.ofReal (greenKernel s (dist z ζ))),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_greenKernel_dist hs z)
      (.of_forall fun _ ↦ greenKernel_nonneg hs0),
    integral_greenKernel_dist hs z]

/-- For every `z ∈ ℍ`, `w ↦ K_s(z, w)` is integrable on `dirichletMeasure Γ` with integral
`(s * (s - 1))⁻¹`. -/
theorem integrable_automorphicKernel (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Integrable (fun w : ℍ ↦ automorphicKernel Γ s z w) (dirichletMeasure Γ) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  refine ⟨(measurable_automorphicKernel_right Γ hs z).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ automorphicKernel_nonneg Γ hs0 _ _),
    lintegral_automorphicKernel_eq Γ hs z]
  exact ENNReal.ofReal_lt_top

/-- `∫ w, K_s(z, w) ∂μF = (s * (s - 1))⁻¹`. -/
theorem integral_automorphicKernel_eq (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    ∫ w, automorphicKernel Γ s z w ∂(dirichletMeasure Γ) = (s * (s - 1))⁻¹ := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ automorphicKernel_nonneg Γ hs0 _ _)
      (measurable_automorphicKernel_right Γ hs z).aestronglyMeasurable,
    lintegral_automorphicKernel_eq Γ hs z,
    ENNReal.toReal_ofReal (by have : 0 < s * (s - 1) := mul_pos hs0 (sub_pos.2 hs); positivity)]

/-- **Uniform `L²` slice bound for the automorphic Green kernel.** For every `s > 1`, there
exists `B ≥ 0` such that `∫⁻ w, ENNReal.ofReal (K_s(z, w)^2) ∂μF ≤ ENNReal.ofReal B`
for all `z ∈ ℍ`. -/
theorem exists_lintegral_automorphicKernel_sq_le (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ,
      ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ∂(dirichletMeasure Γ) ≤
        ENNReal.ofReal B := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  obtain ⟨Cs, hCs, hG⟩ := exists_greenKernel_exp_le hs0 (half_pos hδ)
  obtain ⟨M, hM, hexp⟩ := exists_tsum_exp_neg_mul_dist_le Γ hs
  have hF_fin : (volume : Measure ℍ) (dirichletDomain Γ UpperHalfPlane.I) < ⊤ := by
    have := isFiniteMeasure_dirichletMeasure Γ
    simpa [dirichletMeasure, Measure.restrict_apply_univ] using
      measure_lt_top (dirichletMeasure Γ) univ
  set A : ℝ := ∫ ζ : ℍ, greenKernel s (dist UpperHalfPlane.I ζ) ^ 2
  have hA_nonneg : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  set V : ℝ := ((volume : Measure ℍ) (dirichletDomain Γ UpperHalfPlane.I)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2 * A + 2 * (Cs * M) ^ 2 * V, by positivity, fun z ↦ ?_⟩
  have hpw : ∀ w : ℍ,
      ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ≤
        2 * (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2)) +
          ENNReal.ofReal (2 * (Cs * M) ^ 2) := by
    intro w
    set S₁ : ℝ := ∑' γ : Γ,
      if dist z (γ • w) < δ / 2 then greenKernel s (dist z (γ • w)) else 0
    have hfin : ({γ : Γ | dist z (γ • w) < δ / 2}).Finite :=
      Set.Subsingleton.finite fun γ₁ h1 γ₂ h2 ↦ eq_of_dist_lt_half_systole hsyst h1 h2
    have hsum1 : Summable fun γ : Γ ↦
        if dist z (γ • w) < δ / 2 then greenKernel s (dist z (γ • w)) else 0 :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun γ hγ ↦ by
        have hnot : ¬dist z (γ • w) < δ / 2 := by simpa [Set.Finite.mem_toFinset] using hγ
        simp [hnot]
    have hsum2 : Summable fun γ : Γ ↦ Cs * Real.exp (-s * dist z (γ • w)) :=
      (hexp z w).1.mul_left Cs
    have hK_le : automorphicKernel Γ s z w ≤ S₁ + Cs * M := by
      have h1 : automorphicKernel Γ s z w ≤
          S₁ + ∑' γ : Γ, Cs * Real.exp (-s * dist z (γ • w)) := by
        rw [automorphicKernel, ← hsum1.tsum_add hsum2]
        refine (summable_greenKernel_orbit Γ hs z w).tsum_le_tsum (fun γ ↦ ?_)
          (hsum1.add hsum2)
        by_cases h : dist z (γ • w) < δ / 2
        · simp only [h, ite_true]
          linarith [mul_nonneg hCs.le (Real.exp_nonneg (-s * dist z (γ • w)))]
        · simp only [h, ite_false, zero_add]
          exact hG _ (not_lt.1 h)
      have h2 : ∑' γ : Γ, Cs * Real.exp (-s * dist z (γ • w)) ≤ Cs * M := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hexp z w).2 hCs.le
      linarith
    have hS1_sq : ENNReal.ofReal (S₁ ^ 2) ≤
        ∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2) := by
      by_cases hex : ∃ γ₀ : Γ, dist z (γ₀ • w) < δ / 2
      · obtain ⟨γ₀, hγ₀⟩ := hex
        have hS1_eq : S₁ = greenKernel s (dist z (γ₀ • w)) := by
          dsimp only [S₁]
          rw [tsum_eq_single γ₀]
          · simp [hγ₀]
          · intro γ hne
            have hnot : ¬dist z (γ • w) < δ / 2 := fun h ↦
              hne (eq_of_dist_lt_half_systole hsyst h hγ₀)
            simp [hnot]
        rw [hS1_eq]
        exact (CompleteLattice.summable (f := fun γ : Γ ↦
          ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2))).le_tsum γ₀ fun _ _ ↦ bot_le
      · push Not at hex
        have hS1_eq : S₁ = 0 := by
          have h0 : S₁ = ∑' _ : Γ, (0 : ℝ) :=
            tsum_congr fun γ ↦ by simp [not_lt.2 (hex γ)]
          rw [h0, tsum_zero]
        rw [hS1_eq, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        exact bot_le
    have hK_sq : automorphicKernel Γ s z w ^ 2 ≤ 2 * S₁ ^ 2 + 2 * (Cs * M) ^ 2 := by
      have hK_nn : 0 ≤ automorphicKernel Γ s z w := automorphicKernel_nonneg Γ hs0 z w
      have hsq : automorphicKernel Γ s z w ^ 2 ≤ (S₁ + Cs * M) ^ 2 :=
        pow_le_pow_left₀ hK_nn hK_le 2
      nlinarith [sq_nonneg (S₁ - Cs * M)]
    calc ENNReal.ofReal (automorphicKernel Γ s z w ^ 2)
        ≤ ENNReal.ofReal (2 * S₁ ^ 2 + 2 * (Cs * M) ^ 2) := ENNReal.ofReal_le_ofReal hK_sq
      _ = ENNReal.ofReal (2 * S₁ ^ 2) + ENNReal.ofReal (2 * (Cs * M) ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = 2 * ENNReal.ofReal (S₁ ^ 2) + ENNReal.ofReal (2 * (Cs * M) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
      _ ≤ 2 * (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2)) +
            ENNReal.ofReal (2 * (Cs * M) ^ 2) := by
          gcongr
  have hmeas_sq : ∀ γ : Γ, Measurable fun w : ℍ ↦
      ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2) := fun γ ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_greenKernel hs0).comp
        (continuous_const.dist (continuous_const_smul γ)).measurable).pow_const 2)
  have hsum_meas : Measurable fun w : ℍ ↦
      ∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2) :=
    Measurable.tsum hmeas_sq
  have hunfold :
      ∫⁻ w, (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2))
        ∂(dirichletMeasure Γ) = ENNReal.ofReal A := by
    rw [lintegral_tsum fun γ ↦ (hmeas_sq γ).aemeasurable,
      dirichletMeasure, ← (isFundamentalDomain_dirichletDomain_I Γ).lintegral_eq_tsum''
        (fun ζ ↦ ENNReal.ofReal (greenKernel s (dist z ζ) ^ 2))]
    obtain ⟨g, hg⟩ := exists_psl_smul_I_eq z
    have hmp := MeasureTheory.measurePreserving_smul g (volume : Measure ℍ)
    have hmz : Measurable fun ζ : ℍ ↦ ENNReal.ofReal (greenKernel s (dist z ζ) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_greenKernel hs0).comp
          (continuous_const.dist continuous_id).measurable).pow_const 2)
    rw [← hmp.lintegral_comp hmz]
    have hcongr : ∀ ζ : ℍ, ENNReal.ofReal (greenKernel s (dist z (g • ζ)) ^ 2) =
        ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I ζ) ^ 2) := by
      intro ζ
      have hd := (isometry_smul ℍ g).dist_eq UpperHalfPlane.I ζ
      rw [hg] at hd
      rw [hd]
    simp_rw [hcongr]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_greenKernel_dist_sq hs UpperHalfPlane.I)
      (.of_forall fun _ ↦ sq_nonneg _)]
  calc ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ∂(dirichletMeasure Γ)
      ≤ ∫⁻ w, (2 * (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2)) +
          ENNReal.ofReal (2 * (Cs * M) ^ 2)) ∂(dirichletMeasure Γ) := lintegral_mono hpw
    _ = 2 * (∫⁻ w, (∑' γ : Γ, ENNReal.ofReal (greenKernel s (dist z (γ • w)) ^ 2))
          ∂(dirichletMeasure Γ)) +
          ENNReal.ofReal (2 * (Cs * M) ^ 2) * dirichletMeasure Γ univ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ hsum_meas, lintegral_const]
    _ = 2 * ENNReal.ofReal A + ENNReal.ofReal (2 * (Cs * M) ^ 2) * ENNReal.ofReal V := by
        rw [hunfold, dirichletMeasure, Measure.restrict_apply_univ,
          ENNReal.ofReal_toReal hF_fin.ne]
    _ = ENNReal.ofReal (2 * A + 2 * (Cs * M) ^ 2 * V) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The Hilbert–Schmidt double integral
`∫⁻ z, ∫⁻ w, ENNReal.ofReal (K_s(z, w)^2) ∂μF ∂μF` is finite for every `s > 1`. -/
theorem lintegral_lintegral_automorphicKernel_sq_lt_top (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s) :
    ∫⁻ z, ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ∂(dirichletMeasure Γ)
      ∂(dirichletMeasure Γ) < ⊤ := by
  obtain ⟨B, _, hB⟩ := exists_lintegral_automorphicKernel_sq_le Γ hs
  calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ∂(dirichletMeasure Γ)
        ∂(dirichletMeasure Γ)
      ≤ ∫⁻ _, ENNReal.ofReal B ∂(dirichletMeasure Γ) := lintegral_mono hB
    _ = ENNReal.ofReal B * dirichletMeasure Γ univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-! ### 3. Automorphic Kernel Convolution Identity -/

/-- **Automorphic kernel convolution identity** (for `1 < s < a`, where `greenDiff s a ≥ 0` and
`a(a - 1) - s(s - 1) > 0`). -/
theorem lintegral_automorphicKernel_mul_automorphicKernel (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (hsa : s < a) (z w : ℍ) :
    ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ w)
        ∂(dirichletMeasure Γ) =
      ∑' δ : Γ, ENNReal.ofReal
        (greenDiff s a (dist z (δ • w)) / (a * (a - 1) - s * (s - 1))) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hden : 0 < a * (a - 1) - s * (s - 1) := by nlinarith
  have hprod : ∀ ζ : ℍ,
      ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ w) =
        ∑' δ : Γ, ∑' γ : Γ, ENNReal.ofReal
          (greenKernel s (dist z (γ • ζ)) * greenKernel a (dist (γ • ζ) (δ • w))) := by
    intro ζ
    rw [ENNReal.ofReal_mul (automorphicKernel_nonneg Γ hs0 z ζ),
      ofReal_automorphicKernel Γ hs, ofReal_automorphicKernel Γ ha,
      ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    have hshift :
        (∑' γ₁ : Γ, ∑' γ₂ : Γ,
          ENNReal.ofReal (greenKernel s (dist z (γ₁ • ζ))) *
            ENNReal.ofReal (greenKernel a (dist ζ (γ₂ • w)))) =
        ∑' γ₁ : Γ, ∑' δ : Γ,
          ENNReal.ofReal (greenKernel s (dist z (γ₁ • ζ))) *
            ENNReal.ofReal (greenKernel a (dist (γ₁ • ζ) (δ • w))) := by
      refine tsum_congr fun γ₁ ↦ ?_
      symm
      rw [← (Equiv.mulLeft γ₁).tsum_eq]
      refine tsum_congr fun γ₂ ↦ ?_
      congr 3
      rw [Equiv.coe_mulLeft, mul_smul]
      exact (isometry_smul ℍ (γ₁ : PSL(2, ℝ))).dist_eq ζ (γ₂ • w)
    rw [hshift, tsum_comm]
    refine tsum_congr fun δ ↦ tsum_congr fun γ ↦ ?_
    exact (ENNReal.ofReal_mul (greenKernel_nonneg hs0)).symm
  simp_rw [hprod]
  have hmeas_term : ∀ δ γ : Γ, Measurable fun ζ : ℍ ↦
      ENNReal.ofReal
        (greenKernel s (dist z (γ • ζ)) * greenKernel a (dist (γ • ζ) (δ • w))) :=
    fun δ γ ↦ ENNReal.measurable_ofReal.comp
      (((measurable_greenKernel hs0).comp
        (continuous_const.dist (continuous_const_smul γ)).measurable).mul
        ((measurable_greenKernel ha0).comp
          ((continuous_const_smul γ).dist continuous_const).measurable))
  have hmeas_inner : ∀ δ : Γ, Measurable fun ζ : ℍ ↦
      ∑' γ : Γ, ENNReal.ofReal
        (greenKernel s (dist z (γ • ζ)) * greenKernel a (dist (γ • ζ) (δ • w))) :=
    fun δ ↦ Measurable.tsum (hmeas_term δ)
  rw [lintegral_tsum fun δ ↦ (hmeas_inner δ).aemeasurable]
  refine tsum_congr fun δ ↦ ?_
  rw [lintegral_tsum fun γ ↦ (hmeas_term δ γ).aemeasurable,
    dirichletMeasure, ← (isFundamentalDomain_dirichletDomain_I Γ).lintegral_eq_tsum''
      (fun u ↦ ENNReal.ofReal (greenKernel s (dist z u) * greenKernel a (dist u (δ • w)))),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_greenKernel_mul_greenKernel hs ha z (δ • w))
      (.of_forall fun _ ↦ mul_nonneg (greenKernel_nonneg hs0) (greenKernel_nonneg ha0)),
    integral_greenKernel_mul_greenKernel hs ha hsa.ne z (δ • w)]

/-! ### 4. The Resolvent Integral Operator on `L²(dirichletMeasure Γ)` -/

/-- Pointwise integral formula for the automorphic resolvent operator on
`L²(dirichletMeasure Γ)`. -/
def resolventFun (Γ : Subgroup PSL(2, ℝ)) (s : ℝ)
    (f : Lp ℂ 2 (dirichletMeasure Γ)) (z : ℍ) : ℂ :=
  ∫ w, (automorphicKernel Γ s z w : ℂ) * f w ∂(dirichletMeasure Γ)

/-- Definitional unfolding of `resolventFun`. -/
theorem resolventFun_def (Γ : Subgroup PSL(2, ℝ)) (s : ℝ)
    (f : Lp ℂ 2 (dirichletMeasure Γ)) (z : ℍ) :
    resolventFun Γ s f z =
      ∫ w, (automorphicKernel Γ s z w : ℂ) * f w ∂(dirichletMeasure Γ) := by
  rfl

/-- For every `s > 1` and `z ∈ ℍ`, `w ↦ (K_s(z, w) : ℂ)` lies in
`L²(dirichletMeasure Γ)`. -/
theorem memLp_automorphicKernel_right (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    MemLp (fun w : ℍ ↦ (automorphicKernel Γ s z w : ℂ)) 2 (dirichletMeasure Γ) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  obtain ⟨B, _, hB⟩ := exists_lintegral_automorphicKernel_sq_le Γ hs
  have hmeas : Measurable fun w : ℍ ↦ (automorphicKernel Γ s z w : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_automorphicKernel_right Γ hs z)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas.aestronglyMeasurable,
    eLpNorm']
  have hfin :
      ∫⁻ w, ‖(automorphicKernel Γ s z w : ℂ)‖ₑ ^ (2 : ℝ)
        ∂(dirichletMeasure Γ) < ⊤ := by
    have hrew : ∀ w : ℍ,
        ‖(automorphicKernel Γ s z w : ℂ)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) := by
      intro w
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (automorphicKernel_nonneg Γ hs0 z w),
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (automorphicKernel_nonneg Γ hs0 z w)]
    simp_rw [hrew]
    exact (hB z).trans_lt ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- For every `f ∈ L²(μF)` and `z ∈ ℍ`, `w ↦ (K_s(z, w) : ℂ) * f w` is integrable on
`μF`. -/
theorem integrable_automorphicKernel_mul (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (f : Lp ℂ 2 (dirichletMeasure Γ)) (z : ℍ) :
    Integrable (fun w : ℍ ↦ (automorphicKernel Γ s z w : ℂ) * f w) (dirichletMeasure Γ) :=
  (memLp_automorphicKernel_right Γ hs z).integrable_mul (Lp.memLp f)

/-- **Schur's test** for `resolventFun Γ s f`. -/
private theorem lintegral_enorm_resolventFun_sq_le (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s) (f : Lp ℂ 2 (dirichletMeasure Γ)) :
    ∫⁻ z, ‖resolventFun Γ s f z‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) ≤
      ENNReal.ofReal ((s * (s - 1))⁻¹ ^ 2) *
        ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hss : 0 < s * (s - 1) := mul_pos hs0 (sub_pos.2 hs)
  have hinv_pos : 0 < (s * (s - 1))⁻¹ := inv_pos.2 hss
  have hpw : ∀ z : ℍ,
      ‖resolventFun Γ s f z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (s * (s - 1))⁻¹ *
          ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ)
            ∂(dirichletMeasure Γ) := by
    intro z
    have hnorm_le : ‖resolventFun Γ s f z‖ ≤
        ∫ w, automorphicKernel Γ s z w * ‖f w‖ ∂(dirichletMeasure Γ) := by
      calc ‖resolventFun Γ s f z‖
          ≤ ∫ w, ‖(automorphicKernel Γ s z w : ℂ) * f w‖ ∂(dirichletMeasure Γ) :=
            norm_integral_le_integral_norm _
        _ = ∫ w, automorphicKernel Γ s z w * ‖f w‖ ∂(dirichletMeasure Γ) := by
            refine integral_congr_ae (.of_forall fun w ↦ ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (automorphicKernel_nonneg Γ hs0 z w)]
    have hofReal : ‖resolventFun Γ s f z‖ₑ ≤
        ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ
          ∂(dirichletMeasure Γ) := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
      have hint_abs : Integrable (fun w ↦ automorphicKernel Γ s z w * ‖f w‖)
          (dirichletMeasure Γ) := by
        simpa [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (automorphicKernel_nonneg Γ hs0 z _)] using
          (integrable_automorphicKernel_mul Γ hs f z).norm
      rw [ofReal_integral_eq_lintegral_ofReal hint_abs
        (.of_forall fun _ ↦ mul_nonneg (automorphicKernel_nonneg Γ hs0 _ _) (norm_nonneg _))]
      refine lintegral_mono fun w ↦ ?_
      rw [ENNReal.ofReal_mul (automorphicKernel_nonneg Γ hs0 z w), ofReal_norm]
    have hA_eq : ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) ∂(dirichletMeasure Γ) =
        ENNReal.ofReal (s * (s - 1))⁻¹ := lintegral_automorphicKernel_eq Γ hs z
    set I1 : ℝ≥0∞ :=
      ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ∂(dirichletMeasure Γ)
    set I2 : ℝ≥0∞ :=
      ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ)
        ∂(dirichletMeasure Γ)
    have hcs : I1 ^ (2 : ℝ) ≤ ENNReal.ofReal (s * (s - 1))⁻¹ * I2 := by
      have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
        constructor <;> norm_num
      have hmeas_k : AEMeasurable
          (fun w : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ s z w) ^ (1 / 2 : ℝ))
          (dirichletMeasure Γ) :=
        ((ENNReal.measurable_ofReal.comp
          (measurable_automorphicKernel_right Γ hs z)).pow_const _).aemeasurable
      have hmeas_kf : AEMeasurable
          (fun w : ℍ ↦
            ENNReal.ofReal (automorphicKernel Γ s z w) ^ (1 / 2 : ℝ) * ‖f w‖ₑ)
          (dirichletMeasure Γ) :=
        hmeas_k.mul (Lp.aestronglyMeasurable f).eNorm
      have hI1_eq : I1 = ∫⁻ w,
          (ENNReal.ofReal (automorphicKernel Γ s z w) ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (automorphicKernel Γ s z w) ^ (1 / 2 : ℝ) * ‖f w‖ₑ)
          ∂(dirichletMeasure Γ) := by
        refine lintegral_congr fun w ↦ ?_
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        norm_num
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (dirichletMeasure Γ) hpq hmeas_k hmeas_kf
      dsimp only [Pi.mul_apply] at hholder
      rw [← hI1_eq] at hholder
      have hpow1 :
          (∫⁻ w, (ENNReal.ofReal (automorphicKernel Γ s z w) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
            ∂(dirichletMeasure Γ)) = ENNReal.ofReal (s * (s - 1))⁻¹ := by
        rw [← hA_eq]
        refine lintegral_congr fun w ↦ ?_
        rw [← ENNReal.rpow_mul]
        norm_num
      have hpow2 :
          (∫⁻ w,
            (ENNReal.ofReal (automorphicKernel Γ s z w) ^ (1 / 2 : ℝ) * ‖f w‖ₑ) ^ (2 : ℝ)
            ∂(dirichletMeasure Γ)) = I2 := by
        refine lintegral_congr fun w ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]
        norm_num
      rw [hpow1, hpow2] at hholder
      calc I1 ^ (2 : ℝ)
          ≤ (ENNReal.ofReal (s * (s - 1))⁻¹ ^ (1 / 2 : ℝ) *
              I2 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hholder zero_le_two
        _ = ENNReal.ofReal (s * (s - 1))⁻¹ * I2 := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
    exact (ENNReal.rpow_le_rpow hofReal zero_le_two).trans hcs
  have hmeas_prod : AEMeasurable (Function.uncurry fun z w : ℍ ↦
      ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ))
      ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
    ((ENNReal.measurable_ofReal.comp (measurable_automorphicKernel Γ hs)).aemeasurable).mul
      (((Lp.aestronglyMeasurable f).eNorm.pow_const (2 : ℝ)).comp_snd)
  have hswap :
      ∫⁻ z, (∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ)
        ∂(dirichletMeasure Γ)) ∂(dirichletMeasure Γ) =
      ENNReal.ofReal (s * (s - 1))⁻¹ *
        ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) := by
    rw [lintegral_lintegral_swap hmeas_prod]
    have hinner : ∀ w : ℍ,
        ∫⁻ z, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ)
          ∂(dirichletMeasure Γ) =
        ENNReal.ofReal (s * (s - 1))⁻¹ * ‖f w‖ₑ ^ (2 : ℝ) := by
      intro w
      have hml : Measurable fun z : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ s z w) :=
        ENNReal.measurable_ofReal.comp (measurable_automorphicKernel_left Γ hs w)
      rw [lintegral_mul_const _ hml]
      have hsym : (fun z : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ s z w)) =
          fun z : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ s w z) :=
        funext fun z ↦ congrArg ENNReal.ofReal (automorphicKernel_symm Γ s z w)
      rw [hsym, lintegral_automorphicKernel_eq Γ hs w]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ z, ‖resolventFun Γ s f z‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ)
      ≤ ∫⁻ z, ENNReal.ofReal (s * (s - 1))⁻¹ *
          (∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ)
            ∂(dirichletMeasure Γ)) ∂(dirichletMeasure Γ) := lintegral_mono hpw
    _ = ENNReal.ofReal (s * (s - 1))⁻¹ *
          ∫⁻ z, (∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) *
              ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ)) ∂(dirichletMeasure Γ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (s * (s - 1))⁻¹ *
          (ENNReal.ofReal (s * (s - 1))⁻¹ *
            ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ)) := by
        rw [hswap]
    _ = ENNReal.ofReal ((s * (s - 1))⁻¹ ^ 2) *
          ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) := by
        rw [← mul_assoc, sq, ENNReal.ofReal_mul hinv_pos.le]

private lemma lintegral_enorm_sq_lt_top (Γ : Subgroup PSL(2, ℝ))
    (f : Lp ℂ 2 (dirichletMeasure Γ)) :
    ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) < ⊤ := by
  have h := (Lp.memLp f).eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    eLpNorm'] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h

/-- `resolventFun Γ s f` belongs to `L²(dirichletMeasure Γ)`. -/
theorem memLp_resolventFun (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (f : Lp ℂ 2 (dirichletMeasure Γ)) :
    MemLp (resolventFun Γ s f) 2 (dirichletMeasure Γ) := by
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun z w : ℍ ↦
      (automorphicKernel Γ s z w : ℂ) * f w)
      ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_automorphicKernel Γ hs)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_snd
  have hmeas : AEStronglyMeasurable (resolventFun Γ s f) (dirichletMeasure Γ) :=
    hmeas_prod.integral_prod_right'
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas, eLpNorm']
  have hf2 : ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) < ⊤ :=
    lintegral_enorm_sq_lt_top Γ f
  have hlt : ∫⁻ z, ‖resolventFun Γ s f z‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) < ⊤ :=
    (lintegral_enorm_resolventFun_sq_le Γ hs f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- The bounded linear automorphic resolvent operator on `L²(dirichletMeasure Γ)`. -/
def resolventOp (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) :
    Lp ℂ 2 (dirichletMeasure Γ) →L[ℂ] Lp ℂ 2 (dirichletMeasure Γ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_resolventFun Γ hs f).toLp (resolventFun Γ s f)
      map_add' := fun f g ↦ by
        apply Lp.ext_iff.2
        filter_upwards [(memLp_resolventFun Γ hs (f + g)).coeFn_toLp,
          (memLp_resolventFun Γ hs f).coeFn_toLp, (memLp_resolventFun Γ hs g).coeFn_toLp,
          Lp.coeFn_add ((memLp_resolventFun Γ hs f).toLp _)
            ((memLp_resolventFun Γ hs g).toLp _)] with z hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg, resolventFun, resolventFun, resolventFun,
          ← integral_add (integrable_automorphicKernel_mul Γ hs f z)
            (integrable_automorphicKernel_mul Γ hs g z)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with w hw
        rw [hw, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext_iff.2
        filter_upwards [(memLp_resolventFun Γ hs (c • f)).coeFn_toLp,
          (memLp_resolventFun Γ hs f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_resolventFun Γ hs f).toLp _)] with z hcf hf hsmul
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, resolventFun, resolventFun,
          ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with w hw
        rw [hw, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    (s * (s - 1))⁻¹
    (fun f ↦ by
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      have hinv : 0 ≤ (s * (s - 1))⁻¹ := by
        have : 0 < s * (s - 1) := mul_pos hs0 (sub_pos.2 hs)
        positivity
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_resolventFun Γ hs f).coeFn_toLp]
      have h1 : eLpNorm (resolventFun Γ s f) 2 (dirichletMeasure Γ) ≤
          ENNReal.ofReal (s * (s - 1))⁻¹ * eLpNorm f 2 (dirichletMeasure Γ) := by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
              (memLp_resolventFun Γ hs f).aestronglyMeasurable,
          eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
          eLpNorm', eLpNorm']
        have hle := ENNReal.rpow_le_rpow (lintegral_enorm_resolventFun_sq_le Γ hs f)
          (by positivity : (0 : ℝ) ≤ 1 / 2)
        refine hle.trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_pow hinv, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hinv] at h2
      simpa only [ENNReal.toReal_ofNat] using h2)

/-- Almost-everywhere evaluation of `resolventOp Γ hs f` equals `resolventFun Γ s f`. -/
theorem resolventOp_ae_eq (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (f : Lp ℂ 2 (dirichletMeasure Γ)) :
    (resolventOp Γ hs f : ℍ → ℂ) =ᵐ[dirichletMeasure Γ] resolventFun Γ s f :=
  (memLp_resolventFun Γ hs f).coeFn_toLp

/-- Sharp operator norm bound `‖resolventOp Γ hs‖ ≤ (s * (s - 1))⁻¹`. -/
theorem norm_resolventOp_le (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) :
    ‖resolventOp Γ hs‖ ≤ (s * (s - 1))⁻¹ := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hinv : 0 ≤ (s * (s - 1))⁻¹ := by
    have : 0 < s * (s - 1) := mul_pos hs0 (sub_pos.2 hs)
    positivity
  exact LinearMap.mkContinuous_norm_le _ hinv _

/-- Direct inner-product symmetry
`⟪resolventOp Γ hs f, g⟫_ℂ = ⟪f, resolventOp Γ hs g⟫_ℂ`. -/
theorem inner_resolventOp_left (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (f g : Lp ℂ 2 (dirichletMeasure Γ)) :
    ⟪resolventOp Γ hs f, g⟫_ℂ = ⟪f, resolventOp Γ hs g⟫_ℂ := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ z, ⟪(resolventOp Γ hs f : ℍ → ℂ) z, g z⟫_ℂ ∂(dirichletMeasure Γ) =
      ∫ z, ∫ w, (starRingEnd ℂ (f w)) * (automorphicKernel Γ s z w : ℂ) * g z
        ∂(dirichletMeasure Γ) ∂(dirichletMeasure Γ) := by
    refine integral_congr_ae ?_
    filter_upwards [resolventOp_ae_eq Γ hs f] with z hz
    rw [hz, resolventFun, RCLike.inner_apply', ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal]
    ring
  have h2 : ∫ z, ⟪f z, (resolventOp Γ hs g : ℍ → ℂ) z⟫_ℂ ∂(dirichletMeasure Γ) =
      ∫ w, ∫ z, (starRingEnd ℂ (f w)) * (automorphicKernel Γ s z w : ℂ) * g z
        ∂(dirichletMeasure Γ) ∂(dirichletMeasure Γ) := by
    refine integral_congr_ae ?_
    filter_upwards [resolventOp_ae_eq Γ hs g] with w hw
    rw [hw, resolventFun, RCLike.inner_apply', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [automorphicKernel_symm Γ s w z]
    ring
  have hprod_int : Integrable (Function.uncurry fun z w : ℍ ↦
      (starRingEnd ℂ (f w)) * (automorphicKernel Γ s z w : ℂ) * g z)
      ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun z w : ℍ ↦
        (starRingEnd ℂ (f w)) * (automorphicKernel Γ s z w : ℂ) * g z)
        ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)).comp_snd.mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_automorphicKernel Γ hs)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable g).comp_fst
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hdom : ∀ p : ℍ × ℍ,
        ‖Function.uncurry (fun z w : ℍ ↦
          (starRingEnd ℂ (f w)) * (automorphicKernel Γ s z w : ℂ) * g z) p‖ₑ ≤
        ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) *
          (‖f p.2‖ₑ ^ (2 : ℝ) + ‖g p.1‖ₑ ^ (2 : ℝ)) := by
      intro ⟨z, w⟩
      simp only [Function.uncurry_apply_pair, eNorm_mul]
      have hconj : ‖(starRingEnd ℂ) (f w)‖ₑ = ‖f w‖ₑ := by
        rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
      have hker : ‖(automorphicKernel Γ s z w : ℂ)‖ₑ =
          ENNReal.ofReal (automorphicKernel Γ s z w) := by
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (automorphicKernel_nonneg Γ hs0 z w)]
      rw [hconj, hker]
      have ham :
          ‖f w‖ₑ * ‖g z‖ₑ ≤ ‖f w‖ₑ ^ (2 : ℝ) + ‖g z‖ₑ ^ (2 : ℝ) := by
        rcases le_total ‖f w‖ₑ ‖g z‖ₑ with h | h
        · calc ‖f w‖ₑ * ‖g z‖ₑ ≤ ‖g z‖ₑ * ‖g z‖ₑ := by gcongr
            _ = ‖g z‖ₑ ^ (2 : ℝ) := by rw [← sq, ENNReal.rpow_two]
            _ ≤ ‖f w‖ₑ ^ (2 : ℝ) + ‖g z‖ₑ ^ (2 : ℝ) := le_add_self
        · calc ‖f w‖ₑ * ‖g z‖ₑ ≤ ‖f w‖ₑ * ‖f w‖ₑ := by gcongr
            _ = ‖f w‖ₑ ^ (2 : ℝ) := by rw [← sq, ENNReal.rpow_two]
            _ ≤ ‖f w‖ₑ ^ (2 : ℝ) + ‖g z‖ₑ ^ (2 : ℝ) := le_self_add
      calc ‖f w‖ₑ * ENNReal.ofReal (automorphicKernel Γ s z w) * ‖g z‖ₑ
          = ENNReal.ofReal (automorphicKernel Γ s z w) * (‖f w‖ₑ * ‖g z‖ₑ) := by ring
        _ ≤ ENNReal.ofReal (automorphicKernel Γ s z w) *
            (‖f w‖ₑ ^ (2 : ℝ) + ‖g z‖ₑ ^ (2 : ℝ)) := by gcongr
    have hmeas1 : AEMeasurable (fun p : ℍ × ℍ ↦
        ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖f p.2‖ₑ ^ (2 : ℝ))
        ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
      (ENNReal.measurable_ofReal.comp (measurable_automorphicKernel Γ hs)).aemeasurable.mul
        ((Lp.aestronglyMeasurable f).eNorm.pow_const (2 : ℝ)).comp_snd
    have hmeas2 : AEMeasurable (fun p : ℍ × ℍ ↦
        ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖g p.1‖ₑ ^ (2 : ℝ))
        ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
      (ENNReal.measurable_ofReal.comp (measurable_automorphicKernel Γ hs)).aemeasurable.mul
        ((Lp.aestronglyMeasurable g).eNorm.pow_const (2 : ℝ)).comp_fst
    have hf2 : ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) < ⊤ :=
      lintegral_enorm_sq_lt_top Γ f
    have hg2 : ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) < ⊤ :=
      lintegral_enorm_sq_lt_top Γ g
    have hI1 :
        ∫⁻ p, ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖f p.2‖ₑ ^ (2 : ℝ)
          ∂((dirichletMeasure Γ).prod (dirichletMeasure Γ)) < ⊤ := by
      rw [lintegral_prod_symm _ hmeas1]
      have hin : ∀ w : ℍ,
          ∫⁻ z, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖f w‖ₑ ^ (2 : ℝ)
            ∂(dirichletMeasure Γ) =
          ENNReal.ofReal (s * (s - 1))⁻¹ * ‖f w‖ₑ ^ (2 : ℝ) := by
        intro w
        have hml : Measurable fun z : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ s z w) :=
          ENNReal.measurable_ofReal.comp (measurable_automorphicKernel_left Γ hs w)
        rw [lintegral_mul_const _ hml]
        have hsym : (fun z ↦ ENNReal.ofReal (automorphicKernel Γ s z w)) =
            fun z ↦ ENNReal.ofReal (automorphicKernel Γ s w z) :=
          funext fun z ↦ congrArg ENNReal.ofReal (automorphicKernel_symm Γ s z w)
        rw [hsym, lintegral_automorphicKernel_eq Γ hs w]
      simp_rw [hin]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2
    have hI2 :
        ∫⁻ p, ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖g p.1‖ₑ ^ (2 : ℝ)
          ∂((dirichletMeasure Γ).prod (dirichletMeasure Γ)) < ⊤ := by
      rw [lintegral_prod _ hmeas2]
      have hin : ∀ z : ℍ,
          ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w) * ‖g z‖ₑ ^ (2 : ℝ)
            ∂(dirichletMeasure Γ) =
          ENNReal.ofReal (s * (s - 1))⁻¹ * ‖g z‖ₑ ^ (2 : ℝ) := by
        intro z
        have hmr : Measurable fun w : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ s z w) :=
          ENNReal.measurable_ofReal.comp (measurable_automorphicKernel_right Γ hs z)
        rw [lintegral_mul_const _ hmr, lintegral_automorphicKernel_eq Γ hs z]
      simp_rw [hin]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2
    calc ∫⁻ p, ‖Function.uncurry (fun z w : ℍ ↦
          (starRingEnd ℂ (f w)) * (automorphicKernel Γ s z w : ℂ) * g z) p‖ₑ
          ∂((dirichletMeasure Γ).prod (dirichletMeasure Γ))
        ≤ ∫⁻ p,
            (ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖f p.2‖ₑ ^ (2 : ℝ) +
              ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖g p.1‖ₑ ^ (2 : ℝ))
          ∂((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
          lintegral_mono fun p ↦ (hdom p).trans_eq (mul_add _ _ _)
      _ = (∫⁻ p, ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖f p.2‖ₑ ^ (2 : ℝ)
            ∂((dirichletMeasure Γ).prod (dirichletMeasure Γ))) +
          (∫⁻ p, ENNReal.ofReal (automorphicKernel Γ s p.1 p.2) * ‖g p.1‖ₑ ^ (2 : ℝ)
            ∂((dirichletMeasure Γ).prod (dirichletMeasure Γ))) :=
          lintegral_add_left' hmeas1 _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩
  rw [h1, h2, integral_integral_swap hprod_int]

/-- `resolventOp Γ hs` is symmetric (self-adjoint) on `L²(dirichletMeasure Γ)`. -/
theorem isSymmetric_resolventOp (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) :
    (resolventOp Γ hs : Lp ℂ 2 (dirichletMeasure Γ) →ₗ[ℂ]
      Lp ℂ 2 (dirichletMeasure Γ)).IsSymmetric :=
  fun f g ↦ inner_resolventOp_left Γ hs f g

/-! ### 5. Finite Hilbert–Schmidt Energy and Compactness -/

/-- The `L²(μF)` slice `w ↦ (K_s(z, w) : ℂ)` at a fixed `z ∈ ℍ`. -/
def automorphicKernelSlice (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) : Lp ℂ 2 (dirichletMeasure Γ) :=
  (memLp_automorphicKernel_right Γ hs z).toLp (fun w : ℍ ↦ (automorphicKernel Γ s z w : ℂ))

/-- Almost-everywhere representative of `automorphicKernelSlice Γ hs z`. -/
theorem automorphicKernelSlice_ae_eq (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    automorphicKernelSlice Γ hs z =ᵐ[dirichletMeasure Γ]
      fun w : ℍ ↦ (automorphicKernel Γ s z w : ℂ) :=
  (memLp_automorphicKernel_right Γ hs z).coeFn_toLp

/-- Inner product with `automorphicKernelSlice Γ hs z` evaluates `resolventFun Γ s f z`. -/
theorem inner_automorphicKernelSlice (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) (f : Lp ℂ 2 (dirichletMeasure Γ)) :
    ⟪automorphicKernelSlice Γ hs z, f⟫_ℂ = resolventFun Γ s f z := by
  rw [L2.inner_def, resolventFun]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_automorphicKernel_right Γ hs z).coeFn_toLp] with w hw
  dsimp only [automorphicKernelSlice]
  rw [hw, RCLike.inner_apply', Complex.conj_ofReal]

/-- The squared norm of `automorphicKernelSlice Γ hs z` equals the slice integral of `K_s^2`. -/
theorem enorm_sq_automorphicKernelSlice (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) (z : ℍ) :
    ‖automorphicKernelSlice Γ hs z‖ₑ ^ 2 =
      ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ∂(dirichletMeasure Γ) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  rw [← ofReal_norm, Lp.norm_def, automorphicKernelSlice,
    eLpNorm_congr_ae (memLp_automorphicKernel_right Γ hs z).coeFn_toLp]
  have hmeas : Measurable fun w : ℍ ↦ (automorphicKernel Γ s z w : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_automorphicKernel_right Γ hs z)
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas.aestronglyMeasurable, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hrew : ∀ w : ℍ,
      ‖(automorphicKernel Γ s z w : ℂ)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) := by
    intro w
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (automorphicKernel_nonneg Γ hs0 z w),
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (automorphicKernel_nonneg Γ hs0 z w)]
  simp_rw [hrew]
  obtain ⟨B, _, hB⟩ := exists_lintegral_automorphicKernel_sq_le Γ hs
  have hfin :
      (∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2)
        ∂(dirichletMeasure Γ)) ≠ ⊤ :=
    ((hB z).trans_lt ENNReal.ofReal_lt_top).ne
  have hfin_rpow : (∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2)
      ∂(dirichletMeasure Γ)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin).ne
  simp only [ENNReal.ofReal_toReal hfin_rpow]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- For every Hilbert basis `b` of `L²(dirichletMeasure Γ)`, the Hilbert–Schmidt energy of
`resolventOp Γ hs` is bounded by the double integral of `K_s^2`. -/
theorem hilbertSchmidtEnergy_resolventOp_le (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (dirichletMeasure Γ))) :
    (resolventOp Γ hs).hilbertSchmidtEnergy b ≤
      ∫⁻ z, ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ s z w ^ 2) ∂(dirichletMeasure Γ)
        ∂(dirichletMeasure Γ) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  have hterm : ∀ i : ι,
      ‖resolventOp Γ hs (b i)‖ₑ ^ 2 =
        ∫⁻ z, ‖⟪automorphicKernelSlice Γ hs z, b i⟫_ℂ‖ₑ ^ 2
          ∂(dirichletMeasure Γ) := by
    intro i
    rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [resolventOp_ae_eq Γ hs (b i)] with z hz
    rw [hz, inner_automorphicKernelSlice]
  simp_rw [hterm]
  rw [← lintegral_finsetSum' _ (fun i _ ↦ by
    have h := (memLp_resolventFun Γ hs (b i)).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
    refine h.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_automorphicKernelSlice, ENNReal.rpow_two])]
  refine lintegral_mono fun z ↦ ?_
  rw [← enorm_sq_automorphicKernelSlice Γ hs z]
  set x : Lp ℂ 2 (dirichletMeasure Γ) := automorphicKernelSlice Γ hs z
  have hsum := b.hasSum_inner_mul_inner x x
  have hre : HasSum (fun i : ι ↦ ‖⟪x, b i⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have hmap := Complex.reCLM.hasSum hsum
    convert hmap using 1
    · ext i
      rw [Complex.reCLM_apply, ← inner_conj_symm (b i) x, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      change ‖x‖ ^ 2 = ((‖x‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hle_real : ∑ i ∈ t, ‖⟪x, b i⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    sum_le_hasSum t (fun _ _ ↦ sq_nonneg _) hre
  have hof := ENNReal.ofReal_le_ofReal hle_real
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hof
  refine le_trans ?_ hof
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `resolventOp Γ hs` has finite Hilbert–Schmidt energy in any Hilbert basis. -/
theorem hilbertSchmidtEnergy_resolventOp_ne_top (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (dirichletMeasure Γ))) :
    (resolventOp Γ hs).hilbertSchmidtEnergy b ≠ ⊤ :=
  ((hilbertSchmidtEnergy_resolventOp_le Γ hs b).trans_lt
    (lintegral_lintegral_automorphicKernel_sq_lt_top Γ hs)).ne

/-- `resolventOp Γ hs` is a compact operator on `L²(dirichletMeasure Γ)` for every `s > 1`. -/
theorem isCompactOperator_resolventOp (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℝ} (hs : 1 < s) :
    IsCompactOperator (resolventOp Γ hs) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (dirichletMeasure Γ))
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hilbertSchmidtEnergy_resolventOp_ne_top Γ hs b)

/-! ### 6. Hilbert Resolvent Identity -/

/-- For `1 < s < a`, the automorphic Green difference series satisfies
`K_s(z, w) - K_a(z, w) = ∑' δ : Γ, greenDiff s a (d(z, δ • w))` for all `w` outside the
`Γ`-orbit of `z`. -/
private theorem automorphicKernel_sub_eq_tsum_greenDiff (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s a : ℝ} (hs : 1 < s) (ha : 1 < a) {z w : ℍ}
    (hne : ∀ δ : Γ, z ≠ δ • w) :
    automorphicKernel Γ s z w - automorphicKernel Γ a z w =
      ∑' δ : Γ, greenDiff s a (dist z (δ • w)) := by
  rw [automorphicKernel, automorphicKernel,
    ← (summable_greenKernel_orbit Γ hs z w).tsum_sub (summable_greenKernel_orbit Γ ha z w)]
  refine tsum_congr fun δ ↦ ?_
  exact (greenDiff_of_ne_zero (dist_pos.2 (hne δ)).ne').symm

/-- For every `z ∈ ℍ`, almost every `w ∈ ℍ` lies outside the countable `Γ`-orbit of `z`. -/
private theorem ae_forall_ne_smul (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (z : ℍ) :
    ∀ᵐ w : ℍ ∂(dirichletMeasure Γ), ∀ δ : Γ, z ≠ δ • w := by
  rw [ae_all_iff]
  intro δ
  have hsing : (volume : Measure ℍ) {δ⁻¹ • z} = 0 := by
    have h0 : (volume : Measure ℍ) {UpperHalfPlane.I} = 0 := by
      have h1 : (volume : Measure ℍ) {UpperHalfPlane.I} =
          ∫⁻ u : ℍ, Set.indicator {UpperHalfPlane.I} (fun _ ↦ (1 : ℝ≥0∞)) u :=
        (lintegral_indicator_one (measurableSet_singleton _)).symm
      rw [h1, lintegral_upperHalfPlane (measurable_const.indicator (measurableSet_singleton _))]
      have h0y : (fun y : ℝ ↦ ∫⁻ x : ℝ,
          Set.indicator {UpperHalfPlane.I} (fun _ ↦ (1 : ℝ≥0∞))
            (upperHalfPlaneOfProd (x, y)) * ENNReal.ofReal (y ^ 2)⁻¹) =ᵐ[volume.restrict
            (Ioi 0)] 0 := by
        refine (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦ ?_
        dsimp only [Pi.zero_apply]
        have h0x : (fun x : ℝ ↦
            Set.indicator {UpperHalfPlane.I} (fun _ ↦ (1 : ℝ≥0∞))
              (upperHalfPlaneOfProd (x, y)) * ENNReal.ofReal (y ^ 2)⁻¹) =ᵐ[volume] 0 := by
          have hae : ∀ᵐ x : ℝ, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hae] with x hx
          have hne : upperHalfPlaneOfProd (x, y) ≠ UpperHalfPlane.I := fun heq ↦
            hx (by simpa [upperHalfPlaneOfProd_re hy] using congrArg UpperHalfPlane.re heq)
          simp [Set.indicator_of_notMem
            (show upperHalfPlaneOfProd (x, y) ∉ ({UpperHalfPlane.I} : Set ℍ) from hne)]
        rw [lintegral_congr_ae h0x]; simp
      rw [lintegral_congr_ae h0y]; simp
    obtain ⟨g, hg⟩ := exists_psl_smul_I_eq (δ⁻¹ • z)
    have hmp := MeasureTheory.measurePreserving_smul g⁻¹ (volume : Measure ℍ)
    have hpre : (fun u : ℍ ↦ g⁻¹ • u) ⁻¹' {UpperHalfPlane.I} = {δ⁻¹ • z} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hu; rw [← hg, ← hu, smul_inv_smul]
      · intro hu; rw [hu, ← hg, inv_smul_smul]
    rw [← hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet, h0]
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hsub : {w : ℍ | ¬z ≠ δ • w} ⊆ {δ⁻¹ • z} := by
    intro w hw
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at hw ⊢
    rw [hw, inv_smul_smul]
  exact measure_mono_null hsub hsing

/-- For `1 < s < a`, the automorphic kernel convolution satisfies
`∫ ζ, K_s(z, ζ) * K_a(ζ, w) ∂μF = (K_s(z, w) - K_a(z, w)) / (a(a - 1) - s(s - 1))`
for every `w` outside the `Γ`-orbit of `z`. -/
theorem integral_automorphicKernel_mul_automorphicKernel (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (hsa : s < a)
    {z w : ℍ} (hne : ∀ δ : Γ, z ≠ δ • w) :
    ∫ ζ, automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ w ∂(dirichletMeasure Γ) =
      (automorphicKernel Γ s z w - automorphicKernel Γ a z w) /
        (a * (a - 1) - s * (s - 1)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hden : 0 < a * (a - 1) - s * (s - 1) := by nlinarith
  have hmeas : Measurable fun ζ : ℍ ↦
      automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ w :=
    (measurable_automorphicKernel_right Γ hs z).mul (measurable_automorphicKernel_left Γ ha w)
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ mul_nonneg (automorphicKernel_nonneg Γ hs0 _ _)
        (automorphicKernel_nonneg Γ ha0 _ _)) hmeas.aestronglyMeasurable,
    lintegral_automorphicKernel_mul_automorphicKernel Γ hs ha hsa z w]
  have hgd_nn : ∀ δ : Γ,
      0 ≤ greenDiff s a (dist z (δ • w)) / (a * (a - 1) - s * (s - 1)) := by
    intro δ
    have hpos : 0 < dist z (δ • w) := dist_pos.2 (hne δ)
    have hdiff : greenDiff s a (dist z (δ • w)) =
        greenKernel s (dist z (δ • w)) - greenKernel a (dist z (δ • w)) :=
      greenDiff_of_ne_zero hpos.ne'
    rw [hdiff]
    have hle : greenKernel a (dist z (δ • w)) ≤ greenKernel s (dist z (δ • w)) := by
      have h1 := greenKernel_le_exp_mul_greenKernel hs0 hsa.le hpos
      have hexp : Real.exp (-(a - s) * dist z (δ • w)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      have h2 := mul_le_mul_of_nonneg_right hexp (greenKernel_nonneg hs0 (ρ := dist z (δ • w)))
      linarith
    exact div_nonneg (sub_nonneg.2 hle) hden.le
  have hsum : Summable fun δ : Γ ↦
      greenDiff s a (dist z (δ • w)) / (a * (a - 1) - s * (s - 1)) := by
    have h1 : (fun δ : Γ ↦ greenDiff s a (dist z (δ • w)) / (a * (a - 1) - s * (s - 1))) =
        fun δ : Γ ↦ (greenKernel s (dist z (δ • w)) - greenKernel a (dist z (δ • w))) /
          (a * (a - 1) - s * (s - 1)) :=
      funext fun δ ↦ by rw [greenDiff_of_ne_zero (dist_pos.2 (hne δ)).ne']
    rw [h1]
    exact ((summable_greenKernel_orbit Γ hs z w).sub
      (summable_greenKernel_orbit Γ ha z w)).div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg hgd_nn hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hgd_nn), tsum_div_const,
    ← automorphicKernel_sub_eq_tsum_greenDiff Γ hs ha hne]

/-- **Hilbert Resolvent Identity** for the automorphic resolvent operators on
`L²(dirichletMeasure Γ)`:
`R_s - R_a = (a(a - 1) - s(s - 1)) • (R_s ∘L R_a)` for all `s, a > 1`. -/
theorem resolventOp_sub_resolventOp (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s a : ℝ} (hs : 1 < s) (ha : 1 < a) :
    resolventOp Γ hs - resolventOp Γ ha =
      ((a * (a - 1) - s * (s - 1) : ℝ) : ℂ) • (resolventOp Γ hs ∘L resolventOp Γ ha) := by
  have hlt_case : ∀ {u v : ℝ} (hu : 1 < u) (hv : 1 < v) (huv : u < v),
      resolventOp Γ hu - resolventOp Γ hv =
        ((v * (v - 1) - u * (u - 1) : ℝ) : ℂ) •
          (resolventOp Γ hu ∘L resolventOp Γ hv) := by
    intro u v hu hv huv
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hv0 : 0 < v := lt_trans zero_lt_one hv
    have hden : 0 < v * (v - 1) - u * (u - 1) := by nlinarith
    ext1 f
    apply Lp.ext_iff.2
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_sub (resolventOp Γ hu f) (resolventOp Γ hv f),
      Lp.coeFn_smul ((v * (v - 1) - u * (u - 1) : ℝ) : ℂ)
        (resolventOp Γ hu (resolventOp Γ hv f)),
      resolventOp_ae_eq Γ hu f, resolventOp_ae_eq Γ hv f,
      resolventOp_ae_eq Γ hu (resolventOp Γ hv f)] with z hsub hsmul hfu hfv hfuv
    rw [hsub, Pi.sub_apply, hfu, hfv, hsmul, Pi.smul_apply, smul_eq_mul, hfuv]
    have hcomp : resolventFun Γ u (resolventOp Γ hv f) z =
        ∫ w, ((∫ ζ, automorphicKernel Γ u z ζ * automorphicKernel Γ v ζ w
            ∂(dirichletMeasure Γ) : ℝ) : ℂ) * f w ∂(dirichletMeasure Γ) := by
      rw [resolventFun]
      have hstep1 :
          ∫ ζ, (automorphicKernel Γ u z ζ : ℂ) * (resolventOp Γ hv f : ℍ → ℂ) ζ
            ∂(dirichletMeasure Γ) =
          ∫ ζ, ∫ w, (automorphicKernel Γ u z ζ : ℂ) *
            ((automorphicKernel Γ v ζ w : ℂ) * f w) ∂(dirichletMeasure Γ)
            ∂(dirichletMeasure Γ) := by
        refine integral_congr_ae ?_
        filter_upwards [resolventOp_ae_eq Γ hv f] with ζ hζ
        rw [hζ, resolventFun, ← integral_const_mul]
      have hprod_int : Integrable (Function.uncurry fun ζ w : ℍ ↦
          (automorphicKernel Γ u z ζ : ℂ) * ((automorphicKernel Γ v ζ w : ℂ) * f w))
          ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) := by
        have hmeas : AEStronglyMeasurable (Function.uncurry fun ζ w : ℍ ↦
            (automorphicKernel Γ u z ζ : ℂ) * ((automorphicKernel Γ v ζ w : ℂ) * f w))
            ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) :=
          ((Complex.continuous_ofReal.measurable.comp
            ((measurable_automorphicKernel_right Γ hu z).comp
              measurable_fst)).aestronglyMeasurable).mul
            (((Complex.continuous_ofReal.measurable.comp
              (measurable_automorphicKernel Γ hv)).aestronglyMeasurable).mul
              (Lp.aestronglyMeasurable f).comp_snd)
        refine ⟨hmeas, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hmeas_norm : AEMeasurable (fun p : ℍ × ℍ ↦
            ‖Function.uncurry (fun ζ w : ℍ ↦
              (automorphicKernel Γ u z ζ : ℂ) *
                ((automorphicKernel Γ v ζ w : ℂ) * f w)) p‖ₑ)
            ((dirichletMeasure Γ).prod (dirichletMeasure Γ)) := hmeas.eNorm
        rw [lintegral_prod _ hmeas_norm]
        have hrew : ∀ ζ : ℍ,
            ∫⁻ w, ‖(automorphicKernel Γ u z ζ : ℂ) *
                ((automorphicKernel Γ v ζ w : ℂ) * f w)‖ₑ
              ∂(dirichletMeasure Γ) =
            ENNReal.ofReal (automorphicKernel Γ u z ζ) *
              ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ v ζ w) * ‖f w‖ₑ
                ∂(dirichletMeasure Γ) := by
          intro ζ
          have h1 : ∀ w : ℍ,
              ‖(automorphicKernel Γ u z ζ : ℂ) *
                ((automorphicKernel Γ v ζ w : ℂ) * f w)‖ₑ =
              ENNReal.ofReal (automorphicKernel Γ u z ζ) *
                (ENNReal.ofReal (automorphicKernel Γ v ζ w) * ‖f w‖ₑ) := by
            intro w
            rw [eNorm_mul, eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg (automorphicKernel_nonneg Γ hu0 z ζ),
              Real.norm_of_nonneg (automorphicKernel_nonneg Γ hv0 ζ w)]
          simp_rw [h1]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [Function.uncurry_apply_pair, hrew]
        obtain ⟨Bv, hBv_nn, hBv⟩ := exists_lintegral_automorphicKernel_sq_le Γ hv
        have hf2 : ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ) < ⊤ :=
          lintegral_enorm_sq_lt_top Γ f
        have hinner_le : ∀ ζ : ℍ,
            ∫⁻ w, ENNReal.ofReal (automorphicKernel Γ v ζ w) * ‖f w‖ₑ
              ∂(dirichletMeasure Γ) ≤
              ENNReal.ofReal Bv ^ (1 / 2 : ℝ) *
                (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ)) ^ (1 / 2 : ℝ) := by
          intro ζ
          have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
          have hmr : Measurable fun w : ℍ ↦ ENNReal.ofReal (automorphicKernel Γ v ζ w) :=
            ENNReal.measurable_ofReal.comp (measurable_automorphicKernel_right Γ hv ζ)
          have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (dirichletMeasure Γ) hpq
            hmr.aemeasurable (Lp.aestronglyMeasurable f).eNorm
          refine hhold.trans ?_
          gcongr
          have hsq : ∀ w : ℍ,
              ENNReal.ofReal (automorphicKernel Γ v ζ w) ^ (2 : ℝ) =
                ENNReal.ofReal (automorphicKernel Γ v ζ w ^ 2) := by
            intro w
            rw [ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (automorphicKernel_nonneg Γ hv0 ζ w)]
          simp_rw [hsq]
          exact hBv ζ
        set C : ℝ≥0∞ := ENNReal.ofReal Bv ^ (1 / 2 : ℝ) *
          (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂(dirichletMeasure Γ)) ^ (1 / 2 : ℝ)
        have hC_lt : C < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf2.ne)
        calc ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ u z ζ) *
              (∫⁻ w, ENNReal.ofReal (automorphicKernel Γ v ζ w) * ‖f w‖ₑ
                ∂(dirichletMeasure Γ))
              ∂(dirichletMeasure Γ)
            ≤ ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ u z ζ) * C
                ∂(dirichletMeasure Γ) :=
              lintegral_mono fun ζ ↦ by gcongr; exact hinner_le ζ
          _ = (∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ u z ζ)
                ∂(dirichletMeasure Γ)) * C :=
              lintegral_mul_const' _ _ hC_lt.ne
          _ = ENNReal.ofReal (u * (u - 1))⁻¹ * C := by
              rw [lintegral_automorphicKernel_eq Γ hu z]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_lt
      rw [hstep1, integral_integral_swap hprod_int]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      have hrew : (fun ζ : ℍ ↦ (automorphicKernel Γ u z ζ : ℂ) *
          ((automorphicKernel Γ v ζ w : ℂ) * f w)) =
          fun ζ : ℍ ↦
            ((automorphicKernel Γ u z ζ * automorphicKernel Γ v ζ w : ℝ) : ℂ) * f w := by
        ext ζ; push_cast; ring
      rw [hrew, integral_mul_const]
      congr 1
      by_cases hint : Integrable
          (fun ζ : ℍ ↦ automorphicKernel Γ u z ζ * automorphicKernel Γ v ζ w)
          (dirichletMeasure Γ)
      · exact Complex.ofRealCLM.integral_comp_comm hint
      · have hintC : ¬Integrable
            (fun ζ : ℍ ↦
              ((automorphicKernel Γ u z ζ * automorphicKernel Γ v ζ w : ℝ) : ℂ))
            (dirichletMeasure Γ) := fun hC ↦
          hint (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hC.re)
        rw [integral_undef hint, integral_undef hintC, Complex.ofReal_zero]
    rw [hcomp, resolventFun, resolventFun,
      ← integral_sub (integrable_automorphicKernel_mul Γ hu f z)
        (integrable_automorphicKernel_mul Γ hv f z),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_forall_ne_smul Γ z] with w hw
    rw [integral_automorphicKernel_mul_automorphicKernel Γ hu hv huv hw]
    have hdenC : ((v * (v - 1) - u * (u - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hden.ne'
    rw [← mul_assoc, Complex.ofReal_div, mul_div_cancel₀ _ hdenC]
    push_cast
    ring
  rcases lt_trichotomy s a with hlt | rfl | hgt
  · exact hlt_case hs ha hlt
  · simp
  · have hsym := hlt_case ha hs hgt
    have hc_ne : ((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by nlinarith)
    have hcomm : resolventOp Γ hs ∘L resolventOp Γ ha =
        resolventOp Γ ha ∘L resolventOp Γ hs := by
      ext1 f
      apply ext_inner_right ℂ
      intro g
      apply mul_left_cancel₀ hc_ne
      have h1 : ((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) *
          ⟪(resolventOp Γ hs ∘L resolventOp Γ ha) f, g⟫_ℂ =
          ⟪f, ((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) •
            (resolventOp Γ ha ∘L resolventOp Γ hs) g⟫_ℂ := by
        rw [inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          inner_resolventOp_left Γ hs, inner_resolventOp_left Γ ha]
      have h2 : ((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) *
          ⟪(resolventOp Γ ha ∘L resolventOp Γ hs) f, g⟫_ℂ =
          ⟪((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) •
            (resolventOp Γ ha ∘L resolventOp Γ hs) f, g⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      rw [h1, h2]
      have h3 : ((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) •
            (resolventOp Γ ha ∘L resolventOp Γ hs) g =
          resolventOp Γ ha g - resolventOp Γ hs g := by
        rw [← smul_apply, ← hsym, sub_apply]
      have h4 : ((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) •
            (resolventOp Γ ha ∘L resolventOp Γ hs) f =
          resolventOp Γ ha f - resolventOp Γ hs f := by
        rw [← smul_apply, ← hsym, sub_apply]
      rw [h3, h4, inner_sub_right, inner_sub_left,
        inner_resolventOp_left Γ ha, inner_resolventOp_left Γ hs]
    rw [hcomm]
    have hneg : -(resolventOp Γ ha - resolventOp Γ hs) =
        -(((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) •
          (resolventOp Γ ha ∘L resolventOp Γ hs)) :=
      congrArg Neg.neg hsym
    have hneg_c : -((s * (s - 1) - a * (a - 1) : ℝ) : ℂ) =
        ((a * (a - 1) - s * (s - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [neg_sub, ← _root_.neg_smul, hneg_c] at hneg
    exact hneg

end PaperLib.NumberTheory.SelbergZeta
