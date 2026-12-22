module

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Holomorphic Spectral Projections and Kato Transformation Matrices

Holomorphic perturbation theory for projection-valued maps and matrix families on convex open
subsets $\Omega \subset \mathbb{C}$, together with real-analytic Gram–Schmidt orthonormalization.

## Main declarations

* `Complex.radialPrimitive`, `Complex.hasDerivAt_radialPrimitive`: radial antiderivative.
* `Complex.eq_of_hasDerivAt_linearODE`, `Complex.exists_hasDerivAt_linearODE`: global uniqueness
  and radial Picard existence for linear holomorphic ODEs $Y'(p) = L(p)(Y(p))$.
* `Complex.kato_deriv_projection_identities`, `Complex.exists_kato_transformation`: Kato's
  holomorphic transformation operators $U, V$ in a complete complex Banach algebra.
* `ContinuousLinearMap.exists_holomorphic_frame_range`,
  `ContinuousLinearMap.exists_continuousOn_closure_holomorphic_frame_range`: interior and
  boundary-continuous global holomorphic frames via Kato's intertwiner and radial dilation.
* `ContinuousLinearMap.circleRieszProjection`,
  `ContinuousLinearMap.continuousWithinAt_circleRieszProjection`,
  `ContinuousLinearMap.differentiableAt_circleRieszProjection`: parameterized circle Riesz
  projections and their continuity and holomorphicity.
* `Matrix.differentiableOn_iff_entrywise`, `Matrix.circleRieszProjection_simple_eigenvalue`,
  `Matrix.finrank_range_circleRieszProjection_eq_card_roots`,
  `Matrix.exists_holomorphic_rieszProjection_of_circle_resolvent`,
  `Matrix.exists_holomorphic_eigenvector_of_simple_root`,
  `Matrix.exists_holomorphic_invariant_frame`: matrix Riesz rank formulas and global frames.
* `analyticOnNhd_gramSchmidt`, `analyticOnNhd_gramSchmidtNormed`: real-analytic Gram–Schmidt.
* `Matrix.holoShearFin2`, `Matrix.branchPointFin2`: positive and negative `Fin 2` witnesses.

## References

* Francesco Hrobat, Yuji Nakatsukasa, *Solving a sequence of eigenvalue problems using snapshot
  and row subsampling*, arXiv:2610.19326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped Interval Real InnerProductSpace

namespace Complex

section RadialPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Explicit radial primitive `p ↦ ∫ t in (0 : ℝ)..1, (p - p₀) • F (p₀ + t * (p - p₀))`. -/
def radialPrimitive (F : ℂ → E) (p₀ p : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, (p - p₀) • F (p₀ + (t : ℂ) * (p - p₀))

/-- Unfolding lemma for `Complex.radialPrimitive`. -/
theorem radialPrimitive_def (F : ℂ → E) (p₀ p : ℂ) :
    radialPrimitive F p₀ p = ∫ t in (0 : ℝ)..1, (p - p₀) • F (p₀ + (t : ℂ) * (p - p₀)) := by
  rw [radialPrimitive]

@[simp]
theorem radialPrimitive_self (F : ℂ → E) (p₀ : ℂ) : radialPrimitive F p₀ p₀ = 0 := by
  simp [radialPrimitive_def]

private lemma segment_mem_of_convex {Ω : Set ℂ} (hconv : Convex ℝ Ω) {p₀ q : ℂ}
    (hp₀ : p₀ ∈ Ω) (hq : q ∈ Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p₀ + (t : ℂ) * (q - p₀) ∈ Ω := by
  have heq : p₀ + (t : ℂ) * (q - p₀) = (1 - t) • p₀ + t • q := by
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  exact heq ▸ hconv hp₀ hq (sub_nonneg.mpr ht.2) ht.1 (by ring)

variable [CompleteSpace E]

/-- **Radial Primitive Lemma.** On convex open `Ω`, `radialPrimitive F p₀` has derivative `F p`. -/
theorem hasDerivAt_radialPrimitive {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Ω) {F : ℂ → E} (hF : DifferentiableOn ℂ F Ω) {p : ℂ} (hp : p ∈ Ω) :
    HasDerivAt (radialPrimitive F p₀) (F p) p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  have hcb : Metric.closedBall p (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hmem : ∀ q ∈ Metric.closedBall p (r / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      p₀ + (t : ℂ) * (q - p₀) ∈ Ω := fun q hq t ht ↦ segment_mem_of_convex hconv hp₀ (hcb hq) ht
  let Φ : ℂ → ℝ → E := fun q t ↦ (q - p₀) • F (p₀ + (t : ℂ) * (q - p₀))
  let Φ' : ℂ → ℝ → E := fun q t ↦
    F (p₀ + (t : ℂ) * (q - p₀)) + ((t : ℂ) * (q - p₀)) • deriv F (p₀ + (t : ℂ) * (q - p₀))
  let Kset := Metric.closedBall p (r / 2) ×ˢ Icc (0 : ℝ) 1
  have hseg : Continuous (fun z : ℂ × ℝ ↦ p₀ + (z.2 : ℂ) * (z.1 - p₀)) := by fun_prop
  have hmapK : MapsTo (fun z : ℂ × ℝ ↦ p₀ + (z.2 : ℂ) * (z.1 - p₀)) Kset Ω :=
    fun z hz ↦ hmem z.1 hz.1 z.2 hz.2
  have hΦ'_cont : ContinuousOn (fun z : ℂ × ℝ ↦ Φ' z.1 z.2) Kset :=
    (hF.continuousOn.comp hseg.continuousOn hmapK).add
      ((by fun_prop : ContinuousOn (fun z : ℂ × ℝ ↦ (z.2 : ℂ) * (z.1 - p₀)) Kset).smul
        ((hF.deriv hΩ).continuousOn.comp hseg.continuousOn hmapK))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall p (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hΦ'_cont
  have hΦ_cont_t : ∀ q ∈ Metric.closedBall p (r / 2), ContinuousOn (Φ q) (Icc (0 : ℝ) 1) :=
    fun q hq ↦ (continuousOn_const.sub continuousOn_const).smul (hF.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦ p₀ + (t : ℂ) * (q - p₀)).continuousOn (hmem q hq))
  have hp_self : p ∈ Metric.closedBall p (r / 2) := Metric.mem_closedBall_self (half_pos hr).le
  have hΦ'_cont_t : ContinuousOn (Φ' p) (Icc (0 : ℝ) 1) :=
    hΦ'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hp_self, ht⟩
  have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    (Set.uIoc_of_le zero_le_one).trans_subset Set.Ioc_subset_Icc_self
  have hderiv_int : HasDerivAt (radialPrimitive F p₀) (∫ t in (0 : ℝ)..1, Φ' p t) p := by
    rw [funext fun q ↦ radialPrimitive_def F p₀ q]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 1) (F := Φ) (F' := Φ') (bound := fun _ ↦ C)
      (Metric.closedBall_mem_nhds p (half_pos hr)) ?_
      ((hΦ_cont_t p hp_self).intervalIntegrable_of_Icc zero_le_one)
      ((hΦ'_cont_t.mono hsub).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun t ht q hq ↦ hC (q, t) ⟨hq, hsub ht⟩)
      intervalIntegrable_const ?_).2
    · filter_upwards [Metric.closedBall_mem_nhds p (half_pos hr)] with q hq
      exact ((hΦ_cont_t q hq).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun t ht q hq ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ p₀ + (t : ℂ) * (w - p₀)) (t : ℂ) q := by
        simpa using (((hasDerivAt_id q).sub_const p₀).const_mul (t : ℂ)).const_add p₀
      have hFq := (hF.differentiableAt (hΩ.mem_nhds (hmem q hq t (hsub ht)))).hasDerivAt
      have hcomp : HasDerivAt (fun w ↦ F (p₀ + (t : ℂ) * (w - p₀)))
          ((t : ℂ) • deriv F (p₀ + (t : ℂ) * (q - p₀))) q := by
        simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
          hFq.hasFDerivAt.comp_hasDerivAt q hlin
      refine (((hasDerivAt_id q).sub_const p₀).smul hcomp).congr_deriv ?_
      simp only [Φ', id_eq, one_smul, smul_smul]; rw [mul_comm (q - p₀) (t : ℂ), add_comm]
  have hftc : ∫ t in (0 : ℝ)..1, Φ' p t = F p := by
    let ψ : ℝ → E := fun t ↦ (t : ℂ) • F (p₀ + (t : ℂ) * (p - p₀))
    have hψ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (Φ' p t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hofR : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hlin_r : HasDerivAt (fun s : ℝ ↦ p₀ + (s : ℂ) * (p - p₀)) (p - p₀) t := by
        simpa using (hofR.mul_const (p - p₀)).const_add p₀
      have hFt := (hF.differentiableAt (hΩ.mem_nhds (hmem p hp_self t ht))).hasDerivAt
      have hcomp_r : HasDerivAt (fun s : ℝ ↦ F (p₀ + (s : ℂ) * (p - p₀)))
          ((p - p₀) • deriv F (p₀ + (t : ℂ) * (p - p₀))) t := by
        simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
          (hFt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin_r
      exact (hofR.smul hcomp_r).congr_deriv (by simp only [Φ', one_smul, smul_smul]; rw [add_comm])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ
      (hΦ'_cont_t.intervalIntegrable_of_Icc zero_le_one)]; simp [ψ]
  rwa [hftc] at hderiv_int

end RadialPrimitive

section LinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Uniqueness for linear holomorphic ODEs on convex sets.** -/
theorem eq_of_hasDerivAt_linearODE {Ω : Set ℂ} (hconv : Convex ℝ Ω)
    {p₀ : ℂ} (hp₀ : p₀ ∈ Ω) {L : ℂ → (E →L[ℂ] E)} (hL : ContinuousOn L Ω)
    {Y₁ Y₂ : ℂ → E} (hY₁ : ∀ p ∈ Ω, HasDerivAt Y₁ (L p (Y₁ p)) p)
    (hY₂ : ∀ p ∈ Ω, HasDerivAt Y₂ (L p (Y₂ p)) p) (h0 : Y₁ p₀ = Y₂ p₀) :
    ∀ p ∈ Ω, Y₁ p = Y₂ p := fun p hp ↦ by
  let D : ℂ → E := fun z ↦ Y₁ z - Y₂ z
  have hD : ∀ z ∈ Ω, HasDerivAt D (L z (D z)) z := fun z hz ↦ by
    have hsub := (hY₁ z hz).sub (hY₂ z hz)
    change HasDerivAt (fun z ↦ Y₁ z - Y₂ z) (L z (Y₁ z) - L z (Y₂ z)) z at hsub
    simpa only [D, map_sub] using hsub
  let g : ℝ → E := fun t ↦ D (p₀ + (t : ℂ) * (p - p₀))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p₀ + (t : ℂ) * (p - p₀) ∈ Ω :=
    fun _ ht ↦ segment_mem_of_convex hconv hp₀ hp ht
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((p - p₀) • L (p₀ + (t : ℂ) * (p - p₀)) (g t)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ p₀ + (s : ℂ) * (p - p₀)) (p - p₀) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (p - p₀)).const_add p₀
    simpa [g, Function.comp_def, ContinuousLinearMap.smulRight_apply] using
      ((hD _ (hseg t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hL_cont : ContinuousOn (fun t : ℝ ↦ L (p₀ + (t : ℂ) * (p - p₀))) (Icc (0 : ℝ) 1) :=
    hL.comp (by fun_prop : Continuous fun t : ℝ ↦ p₀ + (t : ℂ) * (p - p₀)).continuousOn hseg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  set K : ℝ := ‖p - p₀‖ * M
  have hg'_cont :
      ContinuousOn (fun t : ℝ ↦ (p - p₀) • L (p₀ + (t : ℂ) * (p - p₀)) (g t)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.smul (hL_cont.clm_apply hg_cont)
  have hbound : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g t‖ ≤ C * (K * t) ^ k / (k.factorial : ℝ) := by
    intro k; induction k with
    | zero => exact fun t ht ↦ by simpa using hC t ht
    | succ k ih =>
      intro t ht
      have hsub : Set.uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
        (Set.uIcc_of_le ht.1).trans_subset (Set.Icc_subset_Icc_right ht.2)
      have hftc : g t = ∫ s in (0 : ℝ)..t, (p - p₀) • L (p₀ + (s : ℂ) * (p - p₀)) (g s) := by
        simpa [g, D, sub_eq_zero.mpr h0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hg_deriv s (hsub hs)) (hg'_cont.mono hsub).intervalIntegrable).symm
      rw [hftc]
      have hint1 : IntervalIntegrable
          (fun s ↦ ‖(p - p₀) • L (p₀ + (s : ℂ) * (p - p₀)) (g s)‖) volume 0 t :=
        (hg'_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm.intervalIntegrable_of_Icc ht.1
      calc ‖∫ s in (0 : ℝ)..t, (p - p₀) • L (p₀ + (s : ℂ) * (p - p₀)) (g s)‖
          ≤ ∫ s in (0 : ℝ)..t, C * K ^ (k + 1) / (k.factorial : ℝ) * s ^ k :=
            (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
              (intervalIntegral.integral_mono_on ht.1 hint1
                ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 t) fun s hs ↦ by
                  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
                  calc ‖(p - p₀) • L (p₀ + (s : ℂ) * (p - p₀)) (g s)‖
                      ≤ ‖p - p₀‖ * (M * (C * (K * s) ^ k / (k.factorial : ℝ))) := by
                        rw [norm_smul]; exact mul_le_mul_of_nonneg_left
                          ((ContinuousLinearMap.le_opNorm _ _).trans
                            (mul_le_mul (hM s hs1) (ih s hs1) (norm_nonneg _) hM0)) (norm_nonneg _)
                    _ = C * K ^ (k + 1) / (k.factorial : ℝ) * s ^ k := by
                        simp only [K, mul_pow, pow_succ]; ring)
        _ = C * (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
              sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
            field_simp; ring
  have htend : Filter.Tendsto (fun k : ℕ ↦ C * (K ^ k / (k.factorial : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial K).tendsto_atTop_zero.const_mul C
  have hnorm0 : ‖g 1‖ ≤ 0 := ge_of_tendsto htend <| Filter.Eventually.of_forall fun k ↦ by
    simpa [mul_div_assoc] using hbound k 1 (right_mem_Icc.mpr zero_le_one)
  exact sub_eq_zero.mp (by simpa [g, D] using norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))

private def picardTerm (L : ℂ → (E →L[ℂ] E)) (y₀ : E) (p₀ : ℂ) : ℕ → ℂ → E
  | 0, _ => y₀
  | k + 1, p => radialPrimitive (fun z ↦ L z (picardTerm L y₀ p₀ k z)) p₀ p

private lemma picardTerm_hasDerivAt {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Ω) {L : ℂ → (E →L[ℂ] E)} (hL : DifferentiableOn ℂ L Ω) (y₀ : E) :
    ∀ k : ℕ, DifferentiableOn ℂ (picardTerm L y₀ p₀ k) Ω ∧
      ∀ p ∈ Ω, HasDerivAt (picardTerm L y₀ p₀ (k + 1)) (L p (picardTerm L y₀ p₀ k p)) p
  | 0 => ⟨differentiableOn_const y₀, fun _ hp ↦
      hasDerivAt_radialPrimitive hΩ hconv hp₀ (hL.clm_apply (differentiableOn_const y₀)) hp⟩
  | k + 1 =>
    let ih := picardTerm_hasDerivAt hΩ hconv hp₀ hL y₀ k
    let hdiff : DifferentiableOn ℂ (picardTerm L y₀ p₀ (k + 1)) Ω :=
      fun p hp ↦ (ih.2 p hp).differentiableAt.differentiableWithinAt
    ⟨hdiff, fun _ hp ↦ hasDerivAt_radialPrimitive hΩ hconv hp₀ (hL.clm_apply hdiff) hp⟩

private lemma picardTerm_norm_le {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Ω) {L : ℂ → (E →L[ℂ] E)} (hL : DifferentiableOn ℂ L Ω) (y₀ : E) {S : Set ℂ}
    (hSΩ : S ⊆ Ω) (hstar : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, p₀ + (t : ℂ) * (z - p₀) ∈ S)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ S, ‖L z‖ ≤ M) :
    ∀ k : ℕ, ∀ z ∈ S,
      ‖picardTerm L y₀ p₀ k z‖ ≤ ‖y₀‖ * (M * ‖z - p₀‖) ^ k / (k.factorial : ℝ) := by
  intro k; induction k with
  | zero => intro z _; simp [picardTerm]
  | succ k ih =>
    intro z hz; simp only [picardTerm, radialPrimitive_def]
    have hseg : Continuous (fun t : ℝ ↦ p₀ + (t : ℂ) * (z - p₀)) := by fun_prop
    have hmem : MapsTo (fun t : ℝ ↦ p₀ + (t : ℂ) * (z - p₀)) (Icc (0 : ℝ) 1) Ω :=
      fun t ht ↦ hSΩ (hstar z hz t ht)
    have hpk := (picardTerm_hasDerivAt hΩ hconv hp₀ hL y₀ k).1.continuousOn
    have hcont_int : ContinuousOn (fun t : ℝ ↦ (z - p₀) • L (p₀ + (t : ℂ) * (z - p₀))
        (picardTerm L y₀ p₀ k (p₀ + (t : ℂ) * (z - p₀)))) (Icc (0 : ℝ) 1) :=
      continuousOn_const.smul ((hL.continuousOn.comp hseg.continuousOn hmem).clm_apply
        (hpk.comp hseg.continuousOn hmem))
    set Ck : ℝ := ‖y₀‖ * (M * ‖z - p₀‖) ^ (k + 1) / (k.factorial : ℝ)
    calc ‖∫ t in (0 : ℝ)..1, (z - p₀) • L (p₀ + (t : ℂ) * (z - p₀))
            (picardTerm L y₀ p₀ k (p₀ + (t : ℂ) * (z - p₀)))‖
        ≤ ∫ t in (0 : ℝ)..1, Ck * t ^ k :=
          (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
            (intervalIntegral.integral_mono_on zero_le_one
              (hcont_int.norm.intervalIntegrable_of_Icc zero_le_one)
              ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1) fun t ht ↦ by
                have hwt := hstar z hz t ht
                have hdist : ‖p₀ + (t : ℂ) * (z - p₀) - p₀‖ = t * ‖z - p₀‖ := by
                  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
                calc ‖(z - p₀) • L (p₀ + (t : ℂ) * (z - p₀))
                        (picardTerm L y₀ p₀ k (p₀ + (t : ℂ) * (z - p₀)))‖
                    ≤ ‖z - p₀‖ * (M * (‖y₀‖ * (M * (t * ‖z - p₀‖)) ^ k /
                        (k.factorial : ℝ))) := by
                      rw [norm_smul]; exact mul_le_mul_of_nonneg_left
                        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM _ hwt)
                          (by simpa only [hdist] using ih _ hwt) (norm_nonneg _) hM0))
                        (norm_nonneg _)
                  _ = Ck * t ^ k := by simp only [Ck, mul_pow, pow_succ]; ring)
      _ = ‖y₀‖ * (M * ‖z - p₀‖) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
            sub_zero, one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          simp only [Ck]; field_simp

/-- **Global existence for linear holomorphic ODEs on convex open sets.** -/
theorem exists_hasDerivAt_linearODE {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Ω) {L : ℂ → (E →L[ℂ] E)} (hL : DifferentiableOn ℂ L Ω) (y₀ : E) :
    ∃ Y : ℂ → E, DifferentiableOn ℂ Y Ω ∧ Y p₀ = y₀ ∧
      ∀ p ∈ Ω, HasDerivAt Y (L p (Y p)) p := by
  let Y : ℂ → E := fun p ↦ ∑' k : ℕ, picardTerm L y₀ p₀ k p
  have hY0 : Y p₀ = y₀ := by
    simp only [Y]; rw [tsum_eq_single 0]; · rfl
    rintro (_ | k) hk; · exact (hk rfl).elim
    exact radialPrimitive_self _ p₀
  have hYderiv : ∀ p ∈ Ω, HasDerivAt Y (L p (Y p)) p := fun p hp ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
    have hcb : Metric.closedBall p (r / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    let S : Set ℂ := (fun z : ℝ × ℂ ↦ p₀ + (z.1 : ℂ) * (z.2 - p₀)) ''
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall p (r / 2))
    have hS_compact : IsCompact S :=
      (isCompact_Icc.prod (isCompact_closedBall p (r / 2))).image (by fun_prop)
    have hSΩ : S ⊆ Ω := by
      rintro _ ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩; exact segment_mem_of_convex hconv hp₀ (hcb hq) ht
    have hstar : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, p₀ + (t : ℂ) * (z - p₀) ∈ S := by
      rintro _ ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩ t ht
      exact ⟨(t * s, q), ⟨⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩,
        hq⟩, by push_cast; ring⟩
    have hball_S : Metric.ball p (r / 2) ⊆ S := fun q hq ↦
      ⟨(1, q), ⟨right_mem_Icc.mpr zero_le_one, Metric.ball_subset_closedBall hq⟩, by simp⟩
    obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn (hL.continuousOn.mono hSΩ)
    obtain ⟨R, hR⟩ := hS_compact.exists_bound_of_continuousOn
      ((continuous_id.sub continuous_const).continuousOn : ContinuousOn (fun z ↦ z - p₀) S)
    have hp_ball : p ∈ Metric.ball p (r / 2) := Metric.mem_ball_self (half_pos hr)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p (hball_S hp_ball))
    have hterm_bound : ∀ k : ℕ, ∀ z ∈ S,
        ‖picardTerm L y₀ p₀ k z‖ ≤ ‖y₀‖ * (M * R) ^ k / (k.factorial : ℝ) :=
      fun k z hz ↦ (picardTerm_norm_le hΩ hconv hp₀ hL y₀ hSΩ hstar hM0 hM k z hz).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hM0 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hR z hz) hM0) k) (norm_nonneg _)) (Nat.cast_nonneg _))
    let g' : ℕ → ℂ → E := fun | 0, _ => 0 | k + 1, z => L z (picardTerm L y₀ p₀ k z)
    let u : ℕ → ℝ := fun | 0 => 0 | k + 1 => M * (‖y₀‖ * (M * R) ^ k / (k.factorial : ℝ))
    have hu : Summable u := (summable_nat_add_iff 1).mp <| by
      simpa [u, mul_div_assoc] using
        ((Real.summable_pow_div_factorial (M * R)).mul_left ‖y₀‖).mul_left M
    have hg : ∀ k : ℕ, ∀ z ∈ Metric.ball p (r / 2),
        HasDerivAt (picardTerm L y₀ p₀ k) (g' k z) z := by
      rintro (_ | k) z hz
      exacts [hasDerivAt_const z y₀,
        (picardTerm_hasDerivAt hΩ hconv hp₀ hL y₀ k).2 z (hSΩ (hball_S hz))]
    have hg' : ∀ k : ℕ, ∀ z ∈ Metric.ball p (r / 2), ‖g' k z‖ ≤ u k := by
      rintro (_ | k) z hz
      · simp [g', u]
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hM z (hball_S hz)) (hterm_bound k z (hball_S hz)) (norm_nonneg _) hM0)
    have hsum_p : Summable fun k : ℕ ↦ picardTerm L y₀ p₀ k p :=
      .of_norm_bounded ((Real.summable_pow_div_factorial (M * R)).mul_left ‖y₀‖)
        fun k ↦ by simpa [mul_div_assoc] using hterm_bound k p (hball_S hp_ball)
    have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball p (r / 2)).isPreconnected hg hg' hp_ball hsum_p hp_ball
    have hsum_g' : Summable fun k : ℕ ↦ g' k p := .of_norm_bounded hu fun k ↦ hg' k p hp_ball
    have heq_deriv : (∑' k : ℕ, g' k p) = L p (Y p) := by
      rw [hsum_g'.tsum_eq_zero_add]; simp only [g', zero_add, Y]; exact ((L p).map_tsum hsum_p).symm
    exact heq_deriv ▸ htsum
  exact ⟨Y, fun p hp ↦ (hYderiv p hp).differentiableAt.differentiableWithinAt, hY0, hYderiv⟩

end LinearODE

section KatoTransformation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Kato algebraic identities** for a holomorphic idempotent family `P(p)^2 = P(p)`. -/
theorem kato_deriv_projection_identities {Ω : Set ℂ} (hΩ : IsOpen Ω) {P : ℂ → A}
    (hP : DifferentiableOn ℂ P Ω) (hidem : ∀ p ∈ Ω, P p * P p = P p) {p : ℂ} (hp : p ∈ Ω) :
    P p * deriv P p * P p = 0 ∧
      deriv P p = (deriv P p * P p - P p * deriv P p) * P p -
        P p * (deriv P p * P p - P p * deriv P p) := by
  have hPp : HasDerivAt P (deriv P p) p := (hP.differentiableAt (hΩ.mem_nhds hp)).hasDerivAt
  have hprod : deriv P p * P p + P p * deriv P p = deriv P p :=
    ((hPp.mul hPp).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm (Filter.eventually_of_mem (hΩ.mem_nhds hp) hidem))).unique hPp
  have hidem_p := hidem p hp
  have hzero : P p * deriv P p * P p = 0 := by
    have h1 := congrArg (fun x ↦ P p * x * P p) hprod
    simp only [mul_add, add_mul, mul_assoc, hidem_p] at h1
    simpa [mul_assoc] using add_left_cancel (a := P p * (deriv P p * P p))
      (by simpa only [← mul_assoc, hidem_p, add_zero] using h1)
  refine ⟨hzero, ?_⟩
  calc deriv P p = deriv P p * P p + P p * deriv P p := hprod.symm
    _ = deriv P p * (P p * P p) - P p * deriv P p * P p -
          (P p * deriv P p * P p - (P p * P p) * deriv P p) := by rw [hidem_p, hzero]; abel
    _ = (deriv P p * P p - P p * deriv P p) * P p -
          P p * (deriv P p * P p - P p * deriv P p) := by simp only [sub_mul, mul_sub, mul_assoc]

variable [CompleteSpace A]

/-- **Kato's Holomorphic Transformation Matrix Theorem.** -/
theorem exists_kato_transformation {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    {p₀ : ℂ} (hp₀ : p₀ ∈ Ω) {P : ℂ → A} (hP : DifferentiableOn ℂ P Ω)
    (hidem : ∀ p ∈ Ω, P p * P p = P p) :
    ∃ U V : ℂ → A, DifferentiableOn ℂ U Ω ∧ DifferentiableOn ℂ V Ω ∧ U p₀ = 1 ∧ V p₀ = 1 ∧
      ∀ p ∈ Ω, HasDerivAt U ((deriv P p * P p - P p * deriv P p) * U p) p ∧
        HasDerivAt V (-(V p * (deriv P p * P p - P p * deriv P p))) p ∧
        U p * V p = 1 ∧ V p * U p = 1 ∧ P p = U p * P p₀ * V p := by
  let Q : ℂ → A := fun p ↦ deriv P p * P p - P p * deriv P p
  have hQ : DifferentiableOn ℂ Q Ω := ((hP.deriv hΩ).mul hP).sub (hP.mul (hP.deriv hΩ))
  obtain ⟨U, hU_diff, hU0, hU_ode⟩ := exists_hasDerivAt_linearODE hΩ hconv hp₀
    ((ContinuousLinearMap.mul ℂ A).differentiable.comp_differentiableOn hQ) 1
  obtain ⟨V, hV_diff, hV0, hV_ode⟩ := exists_hasDerivAt_linearODE hΩ hconv hp₀
    ((ContinuousLinearMap.mul ℂ A).flip.differentiable.comp_differentiableOn hQ.neg) 1
  have hU' : ∀ p ∈ Ω, HasDerivAt U (Q p * U p) p := fun p hp ↦ by simpa using hU_ode p hp
  have hV' : ∀ p ∈ Ω, HasDerivAt V (-(V p * Q p)) p := fun p hp ↦ by
    simpa [mul_neg] using hV_ode p hp
  have hVU : ∀ p ∈ Ω, V p * U p = 1 := fun p hp ↦ by
    have hc : V p * U p = V p₀ * U p₀ := hΩ.is_const_of_deriv_eq_zero hconv.isPreconnected
      (hV_diff.mul hU_diff) (fun q hq ↦ by
        rw [((hV' q hq).mul (hU' q hq)).deriv]
        change -(V q * Q q) * U q + V q * (Q q * U q) = 0; simp [mul_assoc]) hp hp₀
    rw [hc, hV0, hU0, mul_one]
  have hVPU : ∀ p ∈ Ω, V p * P p * U p = P p₀ := fun p hp ↦ by
    have hc : V p * P p * U p = V p₀ * P p₀ * U p₀ := hΩ.is_const_of_deriv_eq_zero
      hconv.isPreconnected ((hV_diff.mul hP).mul hU_diff) (fun q hq ↦ by
        rw [(((hV' q hq).mul (hP.differentiableAt (hΩ.mem_nhds hq)).hasDerivAt).mul
          (hU' q hq)).deriv]
        have hid := (kato_deriv_projection_identities hΩ hP hidem hq).2
        change (-(V q * Q q) * P q + V q * deriv P q) * U q + (V q * P q) * (Q q * U q) = 0
        have hcalc : (-(V q * Q q) * P q + V q * deriv P q) * U q + V q * P q * (Q q * U q) =
            V q * (deriv P q - (Q q * P q - P q * Q q)) * U q := by
          simp only [neg_mul, add_mul, mul_sub, sub_mul, mul_assoc]; abel
        rw [hcalc, ← hid, sub_self, mul_zero, zero_mul]) hp hp₀
    rw [hc, hV0, hU0, one_mul, mul_one]
  have hUV : ∀ p ∈ Ω, U p * V p = 1 := by
    let L₃ : ℂ → (A →L[ℂ] A) :=
      fun p ↦ ContinuousLinearMap.mul ℂ A (Q p) - (ContinuousLinearMap.mul ℂ A).flip (Q p)
    refine eq_of_hasDerivAt_linearODE hconv hp₀ (L := L₃)
      (((ContinuousLinearMap.mul ℂ A).continuous.comp_continuousOn hQ.continuousOn).sub
        ((ContinuousLinearMap.mul ℂ A).flip.continuous.comp_continuousOn hQ.continuousOn))
      (Y₁ := fun p ↦ U p * V p) (Y₂ := fun _ ↦ 1)
      (fun p hp ↦ ((hU' p hp).mul (hV' p hp)).congr_deriv
        (by simp [L₃, mul_assoc, sub_eq_add_neg]))
      (fun p _ ↦ by simpa [L₃] using hasDerivAt_const p (1 : A)) (by simp [hU0, hV0])
  refine ⟨U, V, hU_diff, hV_diff, hU0, hV0, fun p hp ↦ ⟨hU' p hp, hV' p hp, hUV p hp, hVU p hp, ?_⟩⟩
  calc P p = (U p * V p) * P p * (U p * V p) := by rw [hUV p hp, one_mul, mul_one]
    _ = U p * (V p * P p * U p) * V p := by simp only [mul_assoc]
    _ = U p * P p₀ * V p := by rw [hVPU p hp]

end KatoTransformation

end Complex

namespace ContinuousLinearMap

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem idempotent_range_iso {P₁ P₀ : E →L[ℂ] E}
    (h₁ : P₁ * P₁ = P₁) (h₀ : P₀ * P₀ = P₀) (hnorm : ‖P₁ - P₀‖ < 1) :
    ∃ Uinv : E →L[ℂ] E, Uinv = Ring.inverse (1 - (P₁ - P₀) * (P₁ - P₀)) ∧ Uinv * P₀ = P₀ * Uinv ∧
      (∀ y ∈ LinearMap.range P₀.toLinearMap, Uinv (P₀ (P₁ y)) = y) ∧
      (∀ w ∈ LinearMap.range P₁.toLinearMap, P₁ (P₀ (Uinv w)) = w) := by
  have hid : ∀ {A B : E →L[ℂ] E}, A * A = A → B * B = B →
      A * ((A - B) * (A - B)) = A - A * B * A ∧ ((A - B) * (A - B)) * A = A - A * B * A :=
    fun {A B} hA hB ↦
      ⟨by simp only [mul_sub, sub_mul, ← mul_assoc, hA]; simp only [mul_assoc, hB]; abel,
       by simp only [mul_sub, sub_mul, hA]; simp only [mul_assoc, hA, hB]; abel⟩
  set D : E →L[ℂ] E := P₁ - P₀
  have hD2_norm : ‖D * D‖ < 1 := (norm_mul_le D D).trans_lt (by nlinarith [norm_nonneg D])
  let u : (E →L[ℂ] E)ˣ := Units.oneSub (D * D) hD2_norm
  have hu_val : (u : E →L[ℂ] E) = 1 - D * D := Units.val_oneSub (D * D) hD2_norm
  obtain ⟨hP₁_D2, hD2_P₁⟩ := hid h₁ h₀
  have hD_symm : (P₀ - P₁) * (P₀ - P₁) = D * D := by
    rw [show P₀ - P₁ = -D by simp [D], neg_mul_neg]
  obtain ⟨hP₀_D2, hD2_P₀⟩ := hD_symm ▸ hid h₀ h₁
  have hu_P₁ : (u : E →L[ℂ] E) * P₁ = P₁ * (u : E →L[ℂ] E) := by
    rw [hu_val, sub_mul, one_mul, hD2_P₁, ← hP₁_D2, mul_sub P₁, mul_one]
  have hu_P₀ : (u : E →L[ℂ] E) * P₀ = P₀ * (u : E →L[ℂ] E) := by
    rw [hu_val, sub_mul, one_mul, hD2_P₀, ← hP₀_D2, mul_sub P₀, mul_one]
  let ui : E →L[ℂ] E := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
  have hcomm : ∀ Q : E →L[ℂ] E,
      (u : E →L[ℂ] E) * Q = Q * (u : E →L[ℂ] E) → ui * Q = Q * ui := fun Q hQ ↦
    by simpa [ui, Units.inv_mul] using (show ui * (u : E →L[ℂ] E) * Q * ui = ui * Q by
      simpa only [ui, mul_assoc, Units.mul_inv, mul_one] using
        congrArg (fun x ↦ ui * x * ui) hQ).symm
  refine ⟨ui, (NormedRing.inverse_one_sub (D * D) hD2_norm).symm, hcomm P₀ hu_P₀, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩; change (ui * P₀ * P₁ * P₀) z = P₀ z
    have hP₀_u : P₀ * (u : E →L[ℂ] E) = P₀ * P₁ * P₀ := by
      rw [hu_val, mul_sub, mul_one, hP₀_D2, sub_sub_cancel]
    rw [show ui * P₀ * P₁ * P₀ = ui * (P₀ * P₁ * P₀) by simp only [mul_assoc],
      ← hP₀_u, ← hu_P₀, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro _ ⟨z, rfl⟩; change (P₁ * P₀ * ui * P₁) z = P₁ z
    have hP₁_u : P₁ * (u : E →L[ℂ] E) = P₁ * P₀ * P₁ := by
      rw [hu_val, mul_sub, mul_one, hP₁_D2, sub_sub_cancel]
    rw [mul_assoc (P₁ * P₀), hcomm P₁ hu_P₁, ← mul_assoc (P₁ * P₀),
      ← hP₁_u, mul_assoc, Units.mul_inv, mul_one]

omit [CompleteSpace E] in
private lemma kato_intertwiner_mem_range {P P₀ U V : E →L[ℂ] E} {v : E}
    (hVU : V * U = 1) (hP : P = U * P₀ * V) (hidem₀ : P₀ * P₀ = P₀)
    (hv : v ∈ LinearMap.range P₀.toLinearMap) : U v ∈ LinearMap.range P.toLinearMap := by
  obtain ⟨w, rfl⟩ := hv; refine ⟨U (P₀ w), ?_⟩; change P (U (P₀ w)) = U (P₀ w)
  have h1 : V (U (P₀ w)) = P₀ w := by
    simpa [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hVU (P₀ w)
  have h2 : P₀ (P₀ w) = P₀ w := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hidem₀ w
  rw [hP]; change U (P₀ (V (U (P₀ w)))) = U (P₀ w); rw [h1, h2]

/-- **Interior global holomorphic frame.** -/
theorem exists_holomorphic_frame_range {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Ω) {P : ℂ → (E →L[ℂ] E)} (hP : DifferentiableOn ℂ P Ω)
    (hidem : ∀ p ∈ Ω, P p * P p = P p) {ι : Type*} {v : ι → E}
    (hv_mem : ∀ j, v j ∈ LinearMap.range (P p₀).toLinearMap) (hv_li : LinearIndependent ℂ v) :
    ∃ x : ι → ℂ → E,
      (∀ j, DifferentiableOn ℂ (x j) Ω) ∧ (∀ j, x j p₀ = v j) ∧
      (∀ p ∈ Ω, ∀ j, x j p ∈ LinearMap.range (P p).toLinearMap) ∧
      (∀ p ∈ Ω, LinearIndependent ℂ (fun j ↦ x j p)) ∧
      (Submodule.span ℂ (Set.range v) = LinearMap.range (P p₀).toLinearMap →
        ∀ p ∈ Ω, Submodule.span ℂ (Set.range (fun j ↦ x j p)) =
          LinearMap.range (P p).toLinearMap) := by
  obtain ⟨U, V, hU, _, hU0, _, hUV⟩ := Complex.exists_kato_transformation hΩ hconv hp₀ hP hidem
  have hmem_U : ∀ p ∈ Ω, ∀ j, U p (v j) ∈ LinearMap.range (P p).toLinearMap := fun p hp j ↦
    kato_intertwiner_mem_range (hUV p hp).2.2.2.1 (hUV p hp).2.2.2.2 (hidem p₀ hp₀) (hv_mem j)
  refine ⟨fun j p ↦ U p (v j), fun j ↦ hU.clm_apply (differentiableOn_const (v j)),
    fun j ↦ by simp [hU0], hmem_U, fun p hp ↦ ?_, fun hspan p hp ↦ ?_⟩
  · refine hv_li.map' (U p).toLinearMap (LinearMap.ker_eq_bot.mpr fun a b hab ↦ ?_)
    have hleft : ∀ c, V p (U p c) = c := fun c ↦ by
      simpa [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun (hUV p hp).2.2.2.1 c
    exact (hleft a).symm.trans ((congrArg (V p) (hab : U p a = U p b)).trans (hleft b))
  · refine le_antisymm (Submodule.span_le.mpr <| by rintro _ ⟨j, rfl⟩; exact hmem_U p hp j) ?_
    rintro _ ⟨z, rfl⟩; change P p z ∈ Submodule.span ℂ (Set.range fun j ↦ U p (v j))
    rw [(hUV p hp).2.2.2.2]
    have hm : P p₀ (V p z) ∈ Submodule.span ℂ (Set.range v) := by rw [hspan]; exact ⟨V p z, rfl⟩
    have hmap := Submodule.mem_map_of_mem (f := (U p).toLinearMap) hm
    rwa [Submodule.map_span, ← Set.range_comp] at hmap

private lemma smul_mem_of_mem_closure_convex_zero {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (h0 : (0 : ℂ) ∈ Ω) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ closure Ω) : (r : ℂ) * z ∈ Ω := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  obtain ⟨w, hwΩ, hdist⟩ := Metric.mem_closure_iff.mp hz ((1 - r) / r * δ) (by positivity)
  let u : ℂ := ((r / (1 - r) : ℝ) : ℂ) * (z - w)
  have hu_mem : u ∈ Ω := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / (1 - r)), ← dist_eq_norm]
    exact (mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
      (by field_simp [hr0.ne', (sub_pos.mpr hr1).ne'])
  have heq : (r : ℂ) * z = (1 - r) • u + r • w := by
    simp only [u, Complex.real_smul]
    have h1r : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr1).ne'
    push_cast at h1r ⊢; field_simp [h1r]; ring
  exact heq ▸ hconv hu_mem hwΩ (sub_nonneg.mpr hr1.le) hr0.le (by ring)

/-- **Boundary-continuous global holomorphic frame via radial dilation.** -/
theorem exists_continuousOn_closure_holomorphic_frame_range {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (h0 : (0 : ℂ) ∈ Ω)
    {P : ℂ → (E →L[ℂ] E)} (hP_cont : ContinuousOn P (closure Ω))
    (hP_diff : DifferentiableOn ℂ P Ω) (hidem : ∀ p ∈ closure Ω, P p * P p = P p)
    {ι : Type*} {v : ι → E} (hv_mem : ∀ j, v j ∈ LinearMap.range (P 0).toLinearMap)
    (hv_li : LinearIndependent ℂ v) :
    ∃ (x : ι → ℂ → E) (L : ℂ → (E →L[ℂ] E)),
      (∀ j, ContinuousOn (x j) (closure Ω) ∧ DifferentiableOn ℂ (x j) Ω) ∧
      (ContinuousOn L (closure Ω) ∧ DifferentiableOn ℂ L Ω) ∧
      (∀ p ∈ closure Ω, ∀ j, x j p ∈ LinearMap.range (P p).toLinearMap) ∧
      (∀ p ∈ closure Ω, ∀ j, L p (x j p) = v j) ∧
      (∀ p ∈ closure Ω, ∀ w ∈ LinearMap.range (P p).toLinearMap,
        L p w ∈ LinearMap.range (P 0).toLinearMap) ∧
      (∀ p ∈ closure Ω, LinearIndependent ℂ (fun j ↦ x j p)) ∧
      (Submodule.span ℂ (Set.range v) = LinearMap.range (P 0).toLinearMap →
        ∀ p ∈ closure Ω, Submodule.span ℂ (Set.range (fun j ↦ x j p)) =
          LinearMap.range (P p).toLinearMap) := by
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hbdd.isCompact_closure.uniformContinuousOn_of_continuous hP_cont) (1 / 2) (by norm_num)
  obtain ⟨B, hB⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn continuous_id.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg (0 : ℂ)).trans (hB 0 (subset_closure h0))
  let ε : ℝ := min (1 / 2) (δ / (2 * (B + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  let r : ℝ := 1 - ε
  have hr0 : 0 < r := by linarith [min_le_left (1 / 2) (δ / (2 * (B + 1)))]
  have hr1 : r < 1 := by linarith
  have hdist_r : ∀ p ∈ closure Ω, dist p ((r : ℂ) * p) < δ := fun p hp ↦ by
    rw [dist_eq_norm, show p - (r : ℂ) * p = (ε : ℂ) * p by simp only [r]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    exact (mul_le_mul (min_le_right _ _) (hB p hp) (norm_nonneg _) (by positivity)).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  let Ωr : Set ℂ := (fun z : ℂ ↦ (r : ℂ) * z) ⁻¹' Ω
  have hΩr_conv : Convex ℝ Ωr := fun a ha b hb s t hs ht hst ↦ by
    change (r : ℂ) * (s • a + t • b) ∈ Ω
    rw [show (r : ℂ) * (s • a + t • b) = s • ((r : ℂ) * a) + t • ((r : ℂ) * b) by
      simp only [Complex.real_smul]; ring]
    exact hconv ha hb hs ht hst
  have hcl_sub_Ωr : closure Ω ⊆ Ωr := fun _ ↦
    smul_mem_of_mem_closure_convex_zero hΩ hconv h0 hr0 hr1
  let Pr : ℂ → (E →L[ℂ] E) := fun p ↦ P ((r : ℂ) * p)
  have hPr0 : Pr 0 = P 0 := by simp [Pr]
  have hPr_diff : DifferentiableOn ℂ Pr Ωr :=
    hP_diff.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun _ hz ↦ hz
  have hPr_idem : ∀ p ∈ Ωr, Pr p * Pr p = Pr p := fun p hp ↦ hidem _ (subset_closure hp)
  obtain ⟨U, V, hU, hV, _, _, hUV⟩ := Complex.exists_kato_transformation
    (hΩ.preimage (continuous_const.mul continuous_id)) hΩr_conv
    (by simpa [Ωr] using h0 : (0 : ℂ) ∈ Ωr) hPr_diff hPr_idem
  have hnorm_lt : ∀ p ∈ closure Ω, ‖P p - Pr p‖ < 1 / 2 := fun p hp ↦ by
    simpa [Pr, dist_eq_norm] using
      hδ_unif p hp ((r : ℂ) * p) (subset_closure (hcl_sub_Ωr hp)) (hdist_r p hp)
  have hunit : ∀ p ∈ closure Ω, IsUnit (1 - (P p - Pr p) * (P p - Pr p)) := fun p hp ↦ by
    have hD2 : ‖(P p - Pr p) * (P p - Pr p)‖ < 1 :=
      (norm_mul_le _ _).trans_lt (by nlinarith [hnorm_lt p hp, norm_nonneg (P p - Pr p)])
    simpa [Units.val_oneSub] using (Units.oneSub ((P p - Pr p) * (P p - Pr p)) hD2).isUnit
  let x : ι → ℂ → E := fun j p ↦ P p (U p (v j))
  let L : ℂ → (E →L[ℂ] E) :=
    fun p ↦ V p * Ring.inverse (1 - (P p - Pr p) * (P p - Pr p)) * Pr p
  have hPr_cont_cl : ContinuousOn Pr (closure Ω) := hPr_diff.continuousOn.mono hcl_sub_Ωr
  have hPr_diff_Ω : DifferentiableOn ℂ Pr Ω := hPr_diff.mono (subset_closure.trans hcl_sub_Ωr)
  have hD_cont : ContinuousOn (fun p ↦ 1 - (P p - Pr p) * (P p - Pr p)) (closure Ω) :=
    continuousOn_const.sub ((hP_cont.sub hPr_cont_cl).mul (hP_cont.sub hPr_cont_cl))
  have hD_diff : DifferentiableOn ℂ (fun p ↦ 1 - (P p - Pr p) * (P p - Pr p)) Ω :=
    (differentiableOn_const 1).sub ((hP_diff.sub hPr_diff_Ω).mul (hP_diff.sub hPr_diff_Ω))
  have hinv_cont : ContinuousOn (fun p ↦ Ring.inverse (1 - (P p - Pr p) * (P p - Pr p)))
      (closure Ω) := fun p hp ↦ by
    have hca : ContinuousAt Ring.inverse (1 - (P p - Pr p) * (P p - Pr p)) := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt (hunit p hp).unit
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hca (hD_cont p hp)
  have hinv_diff : DifferentiableOn ℂ (fun p ↦ Ring.inverse (1 - (P p - Pr p) * (P p - Pr p)))
      Ω := hD_diff.inverse fun p hp ↦ hunit p (subset_closure hp)
  have hL_x : ∀ p ∈ closure Ω, ∀ j, L p (x j p) = v j := fun p hp j ↦ by
    obtain ⟨Uinv, hUinv_eq, _, hleft, _⟩ := idempotent_range_iso (hidem p hp)
      (hPr_idem p (hcl_sub_Ωr hp)) ((hnorm_lt p hp).trans (by norm_num))
    obtain ⟨_, _, _, hVUp, hPrp⟩ := hUV p (hcl_sub_Ωr hp)
    have hUv_mem := kato_intertwiner_mem_range hVUp hPrp
      (hPr_idem 0 (hcl_sub_Ωr (subset_closure h0))) (hPr0.symm ▸ hv_mem j)
    change V p (Ring.inverse (1 - (P p - Pr p) * (P p - Pr p)) (Pr p (P p (U p (v j))))) = v j
    rw [← hUinv_eq, hleft _ hUv_mem]
    simpa [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hVUp (v j)
  have hL_range : ∀ p ∈ closure Ω, ∀ w ∈ LinearMap.range (P p).toLinearMap,
      L p w ∈ LinearMap.range (P 0).toLinearMap := fun p hp w _ ↦ by
    obtain ⟨Uinv, hUinv_eq, hcomm, _, _⟩ := idempotent_range_iso (hidem p hp)
      (hPr_idem p (hcl_sub_Ωr hp)) ((hnorm_lt p hp).trans (by norm_num))
    obtain ⟨_, _, _, hVUp, hPrp⟩ := hUV p (hcl_sub_Ωr hp)
    have hL_eq : L p = P 0 * (V p * Uinv) := by
      change V p * Ring.inverse (1 - (P p - Pr p) * (P p - Pr p)) * Pr p = _
      rw [← hUinv_eq, mul_assoc (V p), hcomm, ← mul_assoc (V p),
        show V p * Pr p = P 0 * V p by rw [hPrp, hPr0, ← mul_assoc, ← mul_assoc, hVUp, one_mul],
        mul_assoc]
    exact hL_eq ▸ ⟨(V p * Uinv) w, rfl⟩
  refine ⟨x, L, fun j ↦ ⟨hP_cont.clm_apply ((hU.continuousOn.mono hcl_sub_Ωr).clm_apply
      continuousOn_const),
      hP_diff.clm_apply ((hU.mono (subset_closure.trans hcl_sub_Ωr)).clm_apply
        (differentiableOn_const (v j)))⟩,
    ⟨((hV.continuousOn.mono hcl_sub_Ωr).mul hinv_cont).mul hPr_cont_cl,
      ((hV.mono (subset_closure.trans hcl_sub_Ωr)).mul hinv_diff).mul hPr_diff_Ω⟩,
    fun p _ j ↦ ⟨U p (v j), rfl⟩, hL_x, hL_range, fun p hp ↦ ?_, fun hspan p hp ↦ ?_⟩
  · have hli : LinearIndependent ℂ ((L p).toLinearMap ∘ (fun j ↦ x j p)) := by
      rw [show (L p).toLinearMap ∘ (fun j ↦ x j p) = v from funext (hL_x p hp)]; exact hv_li
    exact hli.of_comp (L p).toLinearMap
  · refine le_antisymm
      (Submodule.span_le.mpr <| by rintro _ ⟨j, rfl⟩; exact ⟨U p (v j), rfl⟩) ?_
    intro w hw
    obtain ⟨Uinv, _, _, _, hright⟩ := idempotent_range_iso (hidem p hp)
      (hPr_idem p (hcl_sub_Ωr hp)) ((hnorm_lt p hp).trans (by norm_num))
    obtain ⟨_, _, _, _, hPrp⟩ := hUV p (hcl_sub_Ωr hp)
    have hm : P 0 (V p (Uinv w)) ∈ Submodule.span ℂ (Set.range v) := by
      rw [hspan]; exact ⟨V p (Uinv w), rfl⟩
    have hmap := Submodule.mem_map_of_mem (f := (P p * U p).toLinearMap) hm
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have heq : P p (U p (P 0 (V p (Uinv w)))) = w := by
      rw [show U p (P 0 (V p (Uinv w))) = Pr p (Uinv w) by rw [hPrp, hPr0]; rfl, hright w hw]
    simpa only [heq, Function.comp_def, coe_coe, mul_apply_eq_comp] using hmap

end Frames

section CircleRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **circle Riesz projection** `(2πi)⁻¹ ∮_{C(c, R)} (z • I - T)⁻¹ dz`. -/
def circleRieszProjection (T : E →L[ℂ] E) (c : ℂ) (R : ℝ) : E →L[ℂ] E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), _root_.resolvent T z

/-- Unfolding lemma for `ContinuousLinearMap.circleRieszProjection`. -/
theorem circleRieszProjection_def (T : E →L[ℂ] E) (c : ℂ) (R : ℝ) :
    circleRieszProjection T c R =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), _root_.resolvent T z := by
  rw [circleRieszProjection]

@[simp]
theorem circleRieszProjection_zero_radius (T : E →L[ℂ] E) (c : ℂ) :
    circleRieszProjection T c 0 = 0 := by simp [circleRieszProjection_def]

/-- Identification of `circleRieszProjection T c R` with the Dunford–Riesz cycle projection. -/
theorem circleRieszProjection_eq_rieszProjection {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ T) :
    circleRieszProjection T c R =
      (T.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle c R) := by
  rw [circleRieszProjection_def, LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def,
    TauCeti.Contour.Cycle.integral_circleCycle]
  exact congrArg _ (circleIntegral.integral_congr hR fun z hz ↦ by
    simpa only [one_smul] using (ContinuousLinearMap.resolvent_toPMap_top T (hres hz)).symm)

variable [CompleteSpace E]

private lemma isSpectralCycle_toPMap_circleCycle {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle
      (_root_.spectrum ℂ T ∩ Metric.ball c R) (TauCeti.Contour.circleCycle c R) := by
  have hcl : Metric.closedBall c R ∩ _root_.spectrum ℂ T =
      _root_.spectrum ℂ T ∩ Metric.ball c R := by
    ext z; refine ⟨fun ⟨hcb, hsp⟩ ↦ ⟨hsp, Metric.mem_ball.mpr
      (lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) fun heq ↦
        (_root_.spectrum.mem_iff.mp hsp) (hres (Metric.mem_sphere.mpr heq)))⟩,
      fun ⟨hsp, hb⟩ ↦ ⟨Metric.ball_subset_closedBall hb, hsp⟩⟩
  have hspec_closed : IsClosed (_root_.spectrum ℂ T) := _root_.spectrum.isClosed ℂ T
  have hsdiff : _root_.spectrum ℂ T \ (_root_.spectrum ℂ T ∩ Metric.ball c R) =
      _root_.spectrum ℂ T ∩ (Metric.ball c R)ᶜ := by ext z; simp [and_comm]
  refine ⟨?_, ?_, hcl ▸ (isCompact_closedBall c R).inter_right hspec_closed, ?_,
    fun w hw ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp hw.2), ?_⟩
  · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR]
    exact fun z hz ↦
      (ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff _ _).mpr (hres hz)
  · rw [ContinuousLinearMap.spectrum_toPMap_top]; exact inter_subset_left
  · rw [ContinuousLinearMap.spectrum_toPMap_top, hsdiff]
    exact hspec_closed.inter Metric.isOpen_ball.isClosed_compl
  · intro w hw
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hw
    have hnot : w ∉ Metric.closedBall c R := fun hcb ↦ hw.2 (hcl ▸ ⟨hcb, hw.1⟩)
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using hnot))

/-- Idempotence of the circle Riesz projection when `sphere c R ⊆ resolventSet ℂ T`. -/
theorem circleRieszProjection_mul_self {T : E →L[ℂ] E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ T) :
    circleRieszProjection T c R * circleRieszProjection T c R = circleRieszProjection T c R := by
  rw [circleRieszProjection_eq_rieszProjection hR.le hres]
  exact LinearPMap.rieszProjection_mul_self (isSpectralCycle_toPMap_circleCycle hR hres)

/-- Commutation of the circle Riesz projection with `T`: `P * T = T * P`. -/
theorem circleRieszProjection_mul_comm {T : E →L[ℂ] E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ T) :
    circleRieszProjection T c R * T = T * circleRieszProjection T c R := by
  rw [circleRieszProjection_eq_rieszProjection hR.le hres]; ext x
  simpa [mul_apply_eq_comp] using LinearPMap.rieszProjection_apply_comm
    (isSpectralCycle_toPMap_circleCycle hR hres).isIn_resolventSet ⟨x, trivial⟩

private lemma continuousOn_resolvent_of_subset {T : E →L[ℂ] E} {S : Set ℂ}
    (hres : S ⊆ _root_.resolventSet ℂ T) :
    ContinuousOn (fun z : ℂ ↦ _root_.resolvent T z) S := fun z hz ↦ by
  have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T) := hres hz
  have hca : ContinuousAt Ring.inverse (algebraMap ℂ (E →L[ℂ] E) z - T) := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hca
    (((algebraMapCLM ℂ (E →L[ℂ] E)).continuous.sub continuous_const).continuousWithinAt)

private lemma eventually_resolvent_circle_bound {s : Set ℂ} {T : ℂ → (E →L[ℂ] E)}
    {p₀ c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hT : ContinuousWithinAt T s p₀)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ (T p₀)) :
    ∃ (δ M₀ : ℝ), 0 < δ ∧ 0 ≤ M₀ ∧
      (∀ z ∈ Metric.sphere c R, ‖_root_.resolvent (T p₀) z‖ ≤ M₀) ∧
      ∀ p ∈ s ∩ Metric.ball p₀ δ, ∀ z ∈ Metric.sphere c R,
        z ∈ _root_.resolventSet ℂ (T p) ∧ ‖_root_.resolvent (T p) z‖ ≤ 2 * M₀ := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_sphere c R).exists_bound_of_continuousOn (continuousOn_resolvent_of_subset hres)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (c + R) (by simp [abs_of_nonneg hR]))
  let ε : ℝ := 1 / (2 * (M₀ + 1))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hT ε (by positivity)
  refine ⟨δ, M₀, hδ, hM₀_nn, hM₀, fun p hp z hz ↦ ?_⟩
  have hTdiff : ‖T p - T p₀‖ < ε := by
    simpa [dist_eq_norm] using hball hp.1 (Metric.mem_ball.mp hp.2)
  have hres0 : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T p₀) := hres hz
  let R₀ := _root_.resolvent (T p₀) z
  have hR₀_eq : R₀ = ((hres0.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) :=
    _root_.spectrum.resolvent_eq (hres hz)
  have hpert : ‖(T p - T p₀) * R₀‖ < 1 / 2 := by
    refine ((norm_mul_le _ _).trans
      (mul_le_mul hTdiff.le (hM₀ z hz) (norm_nonneg _) (by positivity))).trans_lt ?_
    simp only [ε]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let u1 := Units.oneSub ((T p - T p₀) * R₀) (hpert.trans (by norm_num))
  have hfac : algebraMap ℂ (E →L[ℂ] E) z - T p =
      (u1 : E →L[ℂ] E) * (algebraMap ℂ (E →L[ℂ] E) z - T p₀) := by
    rw [Units.val_oneSub, sub_mul, one_mul, mul_assoc, hR₀_eq,
      show ((hres0.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
          (algebraMap ℂ (E →L[ℂ] E) z - T p₀) = 1 by
        simpa only [IsUnit.unit_spec] using hres0.unit.inv_mul, mul_one]; abel
  have hunit_p : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T p) := hfac ▸ u1.isUnit.mul hres0
  let ui : E →L[ℂ] E := ((u1⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
  have hinv_eq : _root_.resolvent (T p) z = R₀ * ui := by
    rw [_root_.spectrum.resolvent_eq hunit_p]
    refine (hunit_p.unit.eq_inv_of_mul_eq_one_left ?_).symm
    rw [IsUnit.unit_spec, hfac, mul_assoc (u1 : E →L[ℂ] E), ← mul_assoc _ R₀, hR₀_eq,
      show (algebraMap ℂ (E →L[ℂ] E) z - T p₀) *
          ((hres0.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 by
        simpa only [IsUnit.unit_spec] using hres0.unit.mul_inv,
      one_mul, Units.mul_inv]
  have hu1_norm : ‖ui‖ ≤ 2 := by
    have h1 : (1 - (T p - T p₀) * R₀) * ui = 1 := by simp [u1, Units.val_oneSub, ui]
    have h2 : ui = 1 + ((T p - T p₀) * R₀) * ui := by
      rw [sub_mul, one_mul] at h1; exact eq_add_of_sub_eq h1
    have h3 := (congrArg norm h2).le.trans ((norm_add_le _ _).trans (add_le_add norm_id_le
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hpert.le (norm_nonneg _)))))
    linarith
  exact ⟨hunit_p, hinv_eq ▸ (norm_mul_le _ _).trans
    ((mul_le_mul (hM₀ z hz) hu1_norm (norm_nonneg _) hM₀_nn).trans_eq (mul_comm _ _))⟩

/-- **Continuity of the circle Riesz projection in parameter.** -/
theorem continuousWithinAt_circleRieszProjection {s : Set ℂ} {T : ℂ → (E →L[ℂ] E)}
    {p₀ c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hT : ContinuousWithinAt T s p₀)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ (T p₀)) :
    ContinuousWithinAt (fun p ↦ circleRieszProjection (T p) c R) s p₀ := by
  obtain ⟨δ, M₀, hδ, hM₀_nn, hM₀, hbound⟩ := eventually_resolvent_circle_bound hR hT hres
  have hcont_p0 := continuousOn_resolvent_of_subset hres
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  let C : ℝ := (R + 1) * (2 * M₀ * M₀ + 1)
  have hC : 0 < C := by positivity
  obtain ⟨δ', hδ', hTδ'⟩ := Metric.continuousWithinAt_iff.mp hT (ε / (2 * C)) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun p hp hdist ↦ ?_⟩
  have hp_ball : p ∈ s ∩ Metric.ball p₀ δ :=
    ⟨hp, Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _))⟩
  have hTdiff : ‖T p - T p₀‖ < ε / (2 * C) := by
    simpa [dist_eq_norm] using hTδ' hp (hdist.trans_le (min_le_right _ _))
  have hcont_p := continuousOn_resolvent_of_subset fun z hz ↦ (hbound p hp_ball z hz).1
  rw [dist_eq_norm, circleRieszProjection_def, circleRieszProjection_def, ← smul_sub,
    ← circleIntegral.integral_sub (hcont_p.circleIntegrable hR) (hcont_p0.circleIntegrable hR)]
  have hdiff_bound : ∀ z ∈ Metric.sphere c R,
      ‖_root_.resolvent (T p) z - _root_.resolvent (T p₀) z‖ ≤
        2 * M₀ * M₀ * ‖T p - T p₀‖ := fun z hz ↦ by
    rw [_root_.spectrum.resolvent_sub_resolvent (hbound p hp_ball z hz).1 (hres hz)]
    calc ‖_root_.resolvent (T p) z * (T p - T p₀) * _root_.resolvent (T p₀) z‖
        ≤ (2 * M₀) * ‖T p - T p₀‖ * M₀ :=
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_right
              (hbound p hp_ball z hz).2 (norm_nonneg _)) (hM₀ z hz) (norm_nonneg _) (by positivity))
      _ = 2 * M₀ * M₀ * ‖T p - T p₀‖ := by ring
  have hle : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ z in C(c, R), (_root_.resolvent (T p) z - _root_.resolvent (T p₀) z)‖ ≤
      R * (2 * M₀ * M₀ * ‖T p - T p₀‖) := by
    simpa [mul_assoc] using
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hdiff_bound
  have hRC : R * (2 * M₀ * M₀) ≤ C := by simp only [C]; nlinarith [mul_nonneg hM₀_nn hM₀_nn]
  exact hle.trans_lt (calc
    R * (2 * M₀ * M₀ * ‖T p - T p₀‖) ≤ C * ‖T p - T p₀‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRC (norm_nonneg _)
    _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hTdiff hC
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε)

/-- **Holomorphicity of the circle Riesz projection in parameter.** -/
theorem differentiableAt_circleRieszProjection {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {T : ℂ → (E →L[ℂ] E)} (hT : DifferentiableOn ℂ T Ω) {p₀ c : ℂ}
    (hp₀ : p₀ ∈ Ω) {R : ℝ} (hR : 0 ≤ R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ (T p₀)) :
    DifferentiableAt ℂ (fun p ↦ circleRieszProjection (T p) c R) p₀ := by
  have hT_cont : ContinuousWithinAt T univ p₀ :=
    (hT.differentiableAt (hΩ.mem_nhds hp₀)).continuousAt.continuousWithinAt
  obtain ⟨δ₁, M₀, hδ₁, hM₀_nn, _, hbound⟩ := eventually_resolvent_circle_bound hR hT_cont hres
  obtain ⟨δ₂, hδ₂, hballΩ⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  set δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hcb_Ω : Metric.closedBall p₀ δ ⊆ Ω :=
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ₂))).trans hballΩ
  have hcb_δ₁ : Metric.closedBall p₀ δ ⊆ Metric.ball p₀ δ₁ :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
  obtain ⟨D, hD⟩ := (isCompact_closedBall p₀ δ).exists_bound_of_continuousOn
    ((hT.deriv hΩ).continuousOn.mono hcb_Ω)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD p₀ (Metric.mem_closedBall_self hδ.le))
  let F : ℂ → ℂ → (E →L[ℂ] E) := fun p z ↦ _root_.resolvent (T p) z
  let F' : ℂ → ℂ → (E →L[ℂ] E) := fun p z ↦
    _root_.resolvent (T p) z * deriv T p * _root_.resolvent (T p) z
  have hF_cont : ∀ p ∈ Metric.closedBall p₀ δ, ContinuousOn (F p) (Metric.sphere c R) :=
    fun p hp ↦ continuousOn_resolvent_of_subset fun z hz ↦ (hbound p ⟨trivial, hcb_δ₁ hp⟩ z hz).1
  have hp₀_cb : p₀ ∈ Metric.closedBall p₀ δ := Metric.mem_closedBall_self hδ.le
  have hF'_cont0 : ContinuousOn (F' p₀) (Metric.sphere c R) :=
    ((hF_cont p₀ hp₀_cb).mul continuousOn_const).mul (hF_cont p₀ hp₀_cb)
  have hd_cont : Continuous (fun θ : ℝ ↦ deriv (circleMap c R) θ) := by
    simp_rw [deriv_circleMap]; exact (continuous_circleMap 0 R).mul continuous_const
  let G : ℂ → ℝ → (E →L[ℂ] E) := fun p θ ↦ deriv (circleMap c R) θ • F p (circleMap c R θ)
  let G' : ℂ → ℝ → (E →L[ℂ] E) := fun p θ ↦ deriv (circleMap c R) θ • F' p (circleMap c R θ)
  have hG_cont : ∀ p ∈ Metric.closedBall p₀ δ, Continuous (G p) := fun p hp ↦
    hd_cont.smul <| continuousOn_univ.mp <| (hF_cont p hp).comp
      (continuous_circleMap c R).continuousOn fun θ _ ↦ circleMap_mem_sphere c hR θ
  have hG'_cont0 : Continuous (G' p₀) := hd_cont.smul <| continuousOn_univ.mp <|
    hF'_cont0.comp (continuous_circleMap c R).continuousOn fun θ _ ↦ circleMap_mem_sphere c hR θ
  have hG_diff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ∀ p ∈ Metric.ball p₀ δ,
      HasDerivAt (fun q ↦ G q θ) (G' p θ) p := Filter.Eventually.of_forall fun θ _ p hp ↦ by
    have hp_cb := Metric.ball_subset_closedBall hp
    have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) (circleMap c R θ) - T p) :=
      (hbound p ⟨trivial, hcb_δ₁ hp_cb⟩ _ (circleMap_mem_sphere c hR θ)).1
    have hsub : HasDerivAt (fun q ↦ algebraMap ℂ (E →L[ℂ] E) (circleMap c R θ) - T q)
        (-deriv T p) p := by
      have h := (hasDerivAt_const p (algebraMap ℂ (E →L[ℂ] E) (circleMap c R θ))).sub
        (hT.differentiableAt (hΩ.mem_nhds (hcb_Ω hp_cb))).hasDerivAt
      change HasDerivAt (fun q ↦ algebraMap ℂ (E →L[ℂ] E) (circleMap c R θ) - T q)
        (0 - deriv T p) p at h
      simpa only [zero_sub] using h
    refine (((hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit).comp_hasDerivAt p hsub).congr_deriv ?_
      ).const_smul (deriv (circleMap c R) θ)
    simp only [F', neg_apply, mulLeftRight_apply, neg_mul, mul_neg, neg_neg]
    rw [_root_.spectrum.resolvent_eq hu]
  have hG_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ∀ p ∈ Metric.ball p₀ δ,
      ‖G' p θ‖ ≤ R * ((2 * M₀) * D * (2 * M₀)) := Filter.Eventually.of_forall fun θ _ p hp ↦ by
    have hp_cb := Metric.ball_subset_closedBall hp
    have hM1 := (hbound p ⟨trivial, hcb_δ₁ hp_cb⟩ _ (circleMap_mem_sphere c hR θ)).2
    simp only [G', deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_of_nonneg hR,
      norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_mul_le _ _) (norm_nonneg _))).trans (mul_le_mul (mul_le_mul hM1 (hD p hp_cb)
        (norm_nonneg _) (mul_nonneg zero_le_two hM₀_nn)) hM1 (norm_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two hM₀_nn) hD0))) hR
  have hderiv_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := G) (F' := G') (bound := fun _ ↦ R * ((2 * M₀) * D * (2 * M₀)))
    (Metric.ball_mem_nhds p₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hδ) fun p hp ↦
      (hG_cont p (Metric.ball_subset_closedBall hp)).aestronglyMeasurable)
    ((hG_cont p₀ hp₀_cb).intervalIntegrable 0 (2 * Real.pi)) hG'_cont0.aestronglyMeasurable
    hG_bound intervalIntegrable_const hG_diff
  exact (hderiv_int.2.differentiableAt.const_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
      circleRieszProjection_def (T p) c R)

end CircleRiesz

end ContinuousLinearMap

namespace Matrix

section SpectralFrames

private lemma differentiableWithinAt_pi_tvs {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, TopologicalSpace (V i)]
    [∀ i, ContinuousSMul ℂ (V i)] {Ω : Set ℂ} {Φ : ℂ → ∀ i, V i} {p : ℂ} :
    DifferentiableWithinAt ℂ Φ Ω p ↔ ∀ i, DifferentiableWithinAt ℂ (fun q ↦ Φ q i) Ω p :=
  ⟨fun ⟨f', hf'⟩ i ↦ ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := V) i).comp f',
      HasFDerivAtFilter.of_isLittleOTVS (HasFDerivAtFilter.isLittleOTVS hf' |>.proj i)⟩,
   fun h ↦ by
    choose φ' hφ' using h
    exact ⟨ContinuousLinearMap.pi φ', HasFDerivAtFilter.of_isLittleOTVS
      (Asymptotics.IsLittleOTVS.pi fun i ↦ HasFDerivAtFilter.isLittleOTVS (hφ' i))⟩⟩

/-- Entrywise characterization of `DifferentiableOn ℂ` for matrix-valued maps. -/
theorem differentiableOn_iff_entrywise {n : Type*} {Ω : Set ℂ} {A : ℂ → Matrix n n ℂ} :
    DifferentiableOn ℂ A Ω ↔ ∀ i j : n, DifferentiableOn ℂ (fun p ↦ A p i j) Ω := by
  have hpt : ∀ p : ℂ, DifferentiableWithinAt ℂ A Ω p ↔
      ∀ i j : n, DifferentiableWithinAt ℂ (fun q ↦ A q i j) Ω p := fun p ↦
    differentiableWithinAt_pi_tvs.trans (forall_congr' fun _ ↦ differentiableWithinAt_pi_tvs)
  exact ⟨fun h i j p hp ↦ (hpt p).mp (h p hp) i j, fun h p hp ↦ (hpt p).mpr fun i j ↦ h i j p hp⟩

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private def toEuclideanCLMEquiv :
    Matrix n n ℂ ≃L[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private lemma spectrum_toEuclideanCLM_eq (A : Matrix n n ℂ) :
    _root_.spectrum ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) = _root_.spectrum ℂ A :=
  AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv A

/-- The characteristic polynomial of `Matrix.toEuclideanCLM A` equals `A.charpoly`. -/
theorem charpoly_toEuclideanCLM_eq (A : Matrix n n ℂ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).toLinearMap.charpoly = A.charpoly := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.charpoly_toLin A (EuclideanSpace.basisFun n ℂ).toBasis

/-- **Spectral rank formula for matrix Riesz circle projections.** -/
theorem finrank_range_circleRieszProjection_eq_card_roots (A : Matrix n n ℂ) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ (toEuclideanCLM (𝕜 := ℂ) A))
    [DecidablePred (· ∈ Metric.ball c R)] :
    Module.finrank ℂ (LinearMap.range (ContinuousLinearMap.circleRieszProjection
      (toEuclideanCLM (𝕜 := ℂ) A) c R).toLinearMap) =
      (A.charpoly.roots.filter (· ∈ Metric.ball c R)).card := by
  let T := toEuclideanCLM (𝕜 := ℂ) A
  let P := ContinuousLinearMap.circleRieszProjection T c R
  let C := TauCeti.Contour.circleCycle c R
  have hC := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle hR hres
  have hP_eq : P = (T.toLinearMap.toPMap ⊤).rieszProjection C :=
    ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR.le hres
  let M := LinearMap.range P.toLinearMap
  let N := LinearMap.ker P.toLinearMap
  have hcompl : IsCompl M N := by
    simpa only [M, N, hP_eq] using LinearPMap.isCompl_range_ker_rieszProjection hC
  have hPT : P * T = T * P := ContinuousLinearMap.circleRieszProjection_mul_comm hR hres
  have hM_inv : ∀ x ∈ M, T.toLinearMap x ∈ M := by
    rintro _ ⟨y, rfl⟩; exact ⟨T y, by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hPT y⟩
  have hN_inv : ∀ x ∈ N, T.toLinearMap x ∈ N := fun x hx ↦ by
    change P (T x) = 0
    rw [show P (T x) = T (P x) by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hPT x,
      show P x = 0 from hx, map_zero]
  let TM : Module.End ℂ M := T.toLinearMap.restrict hM_inv
  let TN : Module.End ℂ N := T.toLinearMap.restrict hN_inv
  have hchar_mul : A.charpoly = TM.charpoly * TN.charpoly := by
    rw [← charpoly_toEuclideanCLM_eq A]
    let e : (M × N) ≃ₗ[ℂ] EuclideanSpace ℂ n := Submodule.prodEquivOfIsCompl M N hcompl
    have hconj : LinearEquiv.conj e (LinearMap.prodMap TM TN) = T.toLinearMap :=
      LinearMap.ext fun x ↦ by
        rw [← e.apply_symm_apply x, LinearEquiv.conj_apply]
        obtain ⟨m, k⟩ := e.symm x; simp [e, TM, TN, map_add]
    rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
  have hroots_M : ∀ μ ∈ TM.charpoly.roots, μ ∈ Metric.ball c R := fun μ hμ ↦ by
    obtain ⟨v, hv_eig⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly TM μ).mpr
      ((Polynomial.mem_roots TM.charpoly_monic.ne_zero).mp hμ)).exists_hasEigenvector
    have hTv : T v.val = μ • v.val := by simpa [TM] using congrArg Subtype.val hv_eig.apply_eq_smul
    let v' : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap :=
      ⟨v.val, hP_eq ▸ v.property⟩
    have hspecM : μ ∈ _root_.spectrum ℂ (LinearPMap.spectralPartOnRange hC) := by
      rw [_root_.spectrum.mem_iff]; intro hu
      have h0 : (algebraMap ℂ _ μ - LinearPMap.spectralPartOnRange hC) v' = 0 := Subtype.ext <| by
        change μ • v.val - (LinearPMap.spectralPartOnRange hC v' : EuclideanSpace ℂ n) = 0
        rw [LinearPMap.coe_spectralPartOnRange_apply]
        change μ • v.val - T v.val = 0; rw [hTv, sub_self]
      let ui : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap →L[ℂ]
          LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap :=
        ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _)
      have h1 := congrArg ui h0; rw [map_zero, ← mul_apply_eq_comp] at h1
      have h2 : ui * (algebraMap ℂ _ μ - LinearPMap.spectralPartOnRange hC) = 1 := by
        simpa only [ui, IsUnit.unit_spec] using hu.unit.inv_mul
      rw [h2, one_apply_eq_self] at h1; exact hv_eig.2 (Subtype.ext (congrArg (·.val) h1))
    exact (LinearPMap.spectrum_spectralPartOnRange hC ▸ hspecM).2
  have hroots_N : ∀ μ ∈ TN.charpoly.roots, μ ∉ Metric.ball c R := fun μ hμ hball ↦ by
    have hroot := (Polynomial.mem_roots TN.charpoly_monic.ne_zero).mp hμ
    obtain ⟨v, hv_eig⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly TN μ).mpr
      hroot).exists_hasEigenvector
    let y : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain :=
      ⟨⟨v.val, hP_eq ▸ v.property⟩,
        (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial⟩
    have hAy : LinearPMap.spectralPartOnKer hC.isIn_resolventSet y = μ • (y : _) := by
      apply Subtype.ext; rw [LinearPMap.coe_spectralPartOnKer_apply]
      exact (by simpa [TN] using congrArg Subtype.val hv_eig.apply_eq_smul : T v.val = μ • v.val)
    have hμ_spec : μ ∈ _root_.spectrum ℂ T := by
      rw [spectrum_toEuclideanCLM_eq, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_mul,
        Polynomial.IsRoot, Polynomial.eval_mul, show TN.charpoly.eval μ = 0 from hroot, mul_zero]
    have hμ_res :
        μ ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
      by_contra hnot
      have hsp := (LinearPMap.mem_spectrum_iff _ _).mpr hnot
      rw [LinearPMap.spectrum_spectralPartOnKer hC] at hsp; exact hsp.2 ⟨hμ_spec, hball⟩
    exact hv_eig.2 (Subtype.ext (congrArg (fun u ↦ (u.val : EuclideanSpace ℂ n))
      (LinearPMap.eq_zero_of_apply_eq_smul hμ_res y hAy)))
  have hfilt : A.charpoly.roots.filter (· ∈ Metric.ball c R) = TM.charpoly.roots := by
    classical
    rw [hchar_mul, Polynomial.roots_mul
      (mul_ne_zero TM.charpoly_monic.ne_zero TN.charpoly_monic.ne_zero),
      Multiset.filter_add, Multiset.filter_eq_self.mpr hroots_M,
      Multiset.filter_eq_nil.mpr hroots_N, add_zero]
  rw [hfilt, IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]

/-- **Simple isolated eigenvalue property of the circle Riesz projection.** -/
theorem circleRieszProjection_simple_eigenvalue (A : Matrix n n ℂ) {c μ₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ (toEuclideanCLM (𝕜 := ℂ) A))
    (hμ₀_ball : μ₀ ∈ Metric.ball c R)
    (huniq : ∀ μ ∈ _root_.spectrum ℂ A, μ ∈ Metric.ball c R → μ = μ₀)
    (hsimple : A.charpoly.rootMultiplicity μ₀ = 1) :
    let P := ContinuousLinearMap.circleRieszProjection (toEuclideanCLM (𝕜 := ℂ) A) c R
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 ∧
      ∀ v ∈ LinearMap.range P.toLinearMap, A *ᵥ v.ofLp = μ₀ • v.ofLp := by
  classical
  intro P
  have hcard : (A.charpoly.roots.filter (· ∈ Metric.ball c R)).card = 1 := by
    have hfilt : A.charpoly.roots.filter (· ∈ Metric.ball c R) =
        Multiset.replicate (A.charpoly.roots.count μ₀) μ₀ := Multiset.ext.mpr fun μ ↦ by
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hμμ₀ : μ = μ₀
      · subst hμμ₀; simp [hμ₀_ball]
      · simp only [Ne.symm hμμ₀, ↓reduceIte]
        split_ifs with hmb
        · by_contra hne
          exact hμμ₀ (huniq μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
            ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp
              (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))) hmb)
        · rfl
    rw [hfilt, Multiset.card_replicate, Polynomial.count_roots, hsimple]
  have hdim : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 :=
    (finrank_range_circleRieszProjection_eq_card_roots A hR hres).trans hcard
  refine ⟨hdim, fun v hv ↦ ?_⟩
  have hμ₀_spec : μ₀ ∈ _root_.spectrum ℂ A := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero, hsimple]
    exact zero_lt_one
  have hroot_clm : Polynomial.IsRoot (toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.charpoly μ₀ := by
    rw [charpoly_toEuclideanCLM_eq]; exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ₀_spec
  obtain ⟨u, hu_eig⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly
    (toEuclideanCLM (𝕜 := ℂ) A).toLinearMap μ₀).mpr hroot_clm).exists_hasEigenvector
  have hiso : ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀ := by
    rw [LinearPMap.isIsolatedSpectralPoint_iff]
    refine ⟨R - dist μ₀ c, sub_pos.mpr (Metric.mem_ball.mp hμ₀_ball), ?_⟩
    rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum_toEuclideanCLM_eq]
    ext μ; simp only [mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ⟨hmb, hsp⟩ ↦ huniq μ hsp (Metric.mem_ball.mpr (by
        linarith [Metric.mem_ball.mp hmb, dist_triangle μ μ₀ c])),
      fun h ↦ by
        subst h; exact ⟨Metric.mem_ball_self (sub_pos.mpr (Metric.mem_ball.mp hμ₀_ball)), hμ₀_spec⟩⟩
  have hC_sing : ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀}
      (TauCeti.Contour.circleCycle c R) := by
    have hC := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle hR hres
    have hset : _root_.spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) A) ∩ Metric.ball c R = {μ₀} := by
      rw [spectrum_toEuclideanCLM_eq]; ext μ; simp only [mem_inter_iff, mem_singleton_iff]
      exact ⟨fun ⟨hsp, hmb⟩ ↦ huniq μ hsp hmb, fun h ↦ by subst h; exact ⟨hμ₀_spec, hμ₀_ball⟩⟩
    rwa [hset] at hC
  have hu_mem : u ∈ LinearMap.range P.toLinearMap := by
    rw [show P = ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).rieszProjection
        (TauCeti.Contour.circleCycle c R) from
      ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR.le hres,
      ← LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC_sing]
    exact LinearPMap.eigenspace_subset_range_pointRieszProjection hiso
      (x := ⟨u, trivial⟩) (by simpa using hu_eig.apply_eq_smul)
  have hspan_u : Submodule.span ℂ {u} = LinearMap.range P.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hu_mem))
      (by rw [finrank_span_singleton hu_eig.2, hdim])
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_u.symm ▸ hv)
  have hAu : A *ᵥ u.ofLp = μ₀ • u.ofLp := by
    simpa [Matrix.toEuclideanCLM_apply] using congrArg WithLp.ofLp hu_eig.apply_eq_smul
  change A *ᵥ (α • u.ofLp) = μ₀ • (α • u.ofLp); rw [Matrix.mulVec_smul, hAu, smul_comm]

/-- **Global simple separated eigenvalue theorem.** -/
theorem exists_holomorphic_eigenvector_of_simple_root {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (h0 : (0 : ℂ) ∈ Ω)
    {A : ℂ → Matrix n n ℂ} (hA_cont : ContinuousOn A (closure Ω))
    (hA_diff : DifferentiableOn ℂ A Ω) {eig : ℂ → ℂ} (heig_cont : ContinuousOn eig (closure Ω))
    {γ : ℝ} (hγ : 0 < γ) (hsimple : ∀ p ∈ closure Ω, (A p).charpoly.rootMultiplicity (eig p) = 1)
    (hgap : ∀ p ∈ closure Ω, ∀ μ ∈ _root_.spectrum ℂ (A p), μ ≠ eig p → γ ≤ dist μ (eig p)) :
    ∃ x : ℂ → EuclideanSpace ℂ n, ContinuousOn x (closure Ω) ∧ DifferentiableOn ℂ x Ω ∧
      ∀ p ∈ closure Ω, x p ≠ 0 ∧ A p *ᵥ (x p).ofLp = eig p • (x p).ofLp := by
  let T : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := fun p ↦ toEuclideanCLM (𝕜 := ℂ) (A p)
  have hT_cont : ContinuousOn T (closure Ω) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn hA_cont
  have hT_diff : DifferentiableOn ℂ T Ω :=
    (toEuclideanCLMEquiv (n := n)).differentiable.comp_differentiableOn hA_diff
  let P : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun p ↦ ContinuousLinearMap.circleRieszProjection (T p) (eig p) (γ / 2)
  have hγ4 : ∀ z : ℂ, dist z z < γ / 4 := fun z ↦ by rw [dist_self]; positivity
  have hdisk : ∀ p ∈ closure Ω, ∀ c : ℂ, dist (eig p) c < γ / 4 →
      Metric.sphere c (γ / 2) ⊆ _root_.resolventSet ℂ (T p) ∧
      _root_.spectrum ℂ (T p) ∩ Metric.ball c (γ / 2) = {eig p} := fun p hp c hdc ↦ by
    have heig_sp : eig p ∈ _root_.spectrum ℂ (A p) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
        ← Polynomial.rootMultiplicity_pos (A p).charpoly_monic.ne_zero, hsimple p hp]
      exact zero_lt_one
    refine ⟨fun z hz ↦ by
        rw [Metric.mem_sphere] at hz; by_contra hnot
        have hsp : z ∈ _root_.spectrum ℂ (A p) :=
          spectrum_toEuclideanCLM_eq (A p) ▸ _root_.spectrum.mem_iff.mpr hnot
        by_cases hzeq : z = eig p
        · subst hzeq; linarith
        · linarith [hgap p hp z hsp hzeq, dist_triangle z c (eig p), dist_comm c (eig p)],
      by
        rw [spectrum_toEuclideanCLM_eq]; ext μ; simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨hsp, hmb⟩ ↦ by_contra fun hne ↦ by
            linarith [hgap p hp μ hsp hne, Metric.mem_ball.mp hmb,
              dist_triangle μ c (eig p), dist_comm c (eig p)],
          fun h ↦ by subst h; exact ⟨heig_sp, Metric.mem_ball.mpr (by linarith)⟩⟩⟩
  have hres_local : ∀ p₀ ∈ closure Ω, ∃ δ > 0, ∀ p ∈ closure Ω ∩ Metric.ball p₀ δ,
      Metric.sphere (eig p₀) (γ / 2) ⊆ _root_.resolventSet ℂ (T p) ∧
      P p = ContinuousLinearMap.circleRieszProjection (T p) (eig p₀) (γ / 2) := fun p₀ hp₀ ↦ by
    obtain ⟨δ, hδ, hδ_eig⟩ :=
      Metric.continuousWithinAt_iff.mp (heig_cont p₀ hp₀) (γ / 4) (by positivity)
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have hd0 := hdisk p hp.1 (eig p₀) (hδ_eig hp.1 (Metric.mem_ball.mp hp.2))
    have hdp := hdisk p hp.1 (eig p) (hγ4 _)
    refine ⟨hd0.1, ?_⟩
    change ContinuousLinearMap.circleRieszProjection (T p) (eig p) (γ / 2) = _
    rw [ContinuousLinearMap.circleRieszProjection_eq_rieszProjection (half_pos hγ).le hdp.1,
      ContinuousLinearMap.circleRieszProjection_eq_rieszProjection (half_pos hγ).le hd0.1]
    have hC1 := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle (half_pos hγ) hdp.1
    have hC2 := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle (half_pos hγ) hd0.1
    rw [hdp.2] at hC1; rw [hd0.2] at hC2
    exact LinearPMap.rieszProjection_eq_of_isSpectralCycle hC1 hC2
  have hP_cont : ContinuousOn P (closure Ω) := fun p₀ hp₀ ↦ by
    obtain ⟨δ, hδ, hloc⟩ := hres_local p₀ hp₀
    have hp₀_loc := hloc p₀ ⟨hp₀, Metric.mem_ball_self hδ⟩
    refine (ContinuousLinearMap.continuousWithinAt_circleRieszProjection (half_pos hγ).le
      (hT_cont p₀ hp₀) hp₀_loc.1).congr_of_eventuallyEq ?_ hp₀_loc.2
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ hδ)]
      with p hp_cl hp_b using (hloc p ⟨hp_cl, hp_b⟩).2
  have hP_diff : DifferentiableOn ℂ P Ω := fun p₀ hp₀ ↦ by
    obtain ⟨δ, hδ, hloc⟩ := hres_local p₀ (subset_closure hp₀)
    have hd := ContinuousLinearMap.differentiableAt_circleRieszProjection hΩ hT_diff hp₀
      (half_pos hγ).le (hloc p₀ ⟨subset_closure hp₀, Metric.mem_ball_self hδ⟩).1
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [Filter.inter_mem (hΩ.mem_nhds hp₀) (Metric.ball_mem_nhds p₀ hδ)] with p hp
      using (hloc p ⟨subset_closure hp.1, hp.2⟩).2
  have hP_idem : ∀ p ∈ closure Ω, P p * P p = P p := fun p hp ↦
    ContinuousLinearMap.circleRieszProjection_mul_self (half_pos hγ) (hdisk p hp (eig p) (hγ4 _)).1
  have hP_eig : ∀ p ∈ closure Ω, Module.finrank ℂ (LinearMap.range (P p).toLinearMap) = 1 ∧
      ∀ v ∈ LinearMap.range (P p).toLinearMap, A p *ᵥ v.ofLp = eig p • v.ofLp := fun p hp ↦
    circleRieszProjection_simple_eigenvalue (A p) (half_pos hγ) (hdisk p hp (eig p) (hγ4 _)).1
      (Metric.mem_ball_self (half_pos hγ))
      (fun μ hsp hmb ↦ by_contra fun hne ↦ by linarith [hgap p hp μ hsp hne, mem_ball.mp hmb])
      (hsimple p hp)
  have hdim0 := (hP_eig 0 (subset_closure h0)).1
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot : LinearMap.range (P 0).toLinearMap = ⊥ ↦ by rw [hbot, finrank_bot] at hdim0; omega)
  obtain ⟨x, _, hx_reg, _, hx_mem, _, _, hx_li, _⟩ :=
    ContinuousLinearMap.exists_continuousOn_closure_holomorphic_frame_range hΩ hbdd hconv h0
      hP_cont hP_diff hP_idem (v := fun _ : Fin 1 ↦ v₀) (fun _ ↦ hv₀_mem)
      (linearIndependent_unique_iff.mpr hv₀_ne)
  exact ⟨x 0, (hx_reg 0).1, (hx_reg 0).2, fun p hp ↦
    ⟨(hx_li p hp).ne_zero 0, (hP_eig p hp).2 (x 0 p) (hx_mem p hp 0)⟩⟩

/-- **Global separated invariant subspace frame theorem.** -/
theorem exists_holomorphic_invariant_frame {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (h0 : (0 : ℂ) ∈ Ω)
    {A P : ℂ → Matrix n n ℂ}
    (hA_cont : ContinuousOn A (closure Ω)) (hA_diff : DifferentiableOn ℂ A Ω)
    (hP_cont : ContinuousOn P (closure Ω)) (hP_diff : DifferentiableOn ℂ P Ω)
    (hidem : ∀ p ∈ closure Ω, P p * P p = P p)
    (hcomm : ∀ p ∈ closure Ω, A p * P p = P p * A p) :
    ∃ (x : Fin (P 0).rank → ℂ → EuclideanSpace ℂ n)
      (M : ℂ → Matrix (Fin (P 0).rank) (Fin (P 0).rank) ℂ),
      (∀ j, ContinuousOn (x j) (closure Ω) ∧ DifferentiableOn ℂ (x j) Ω) ∧
      (ContinuousOn M (closure Ω) ∧ DifferentiableOn ℂ M Ω) ∧
      (∀ p ∈ closure Ω, LinearIndependent ℂ (fun j ↦ x j p) ∧
        Submodule.span ℂ (Set.range (fun j ↦ x j p)) =
          LinearMap.range (toEuclideanCLM (𝕜 := ℂ) (P p)).toLinearMap) ∧
      (∀ p ∈ closure Ω, ∀ j, A p *ᵥ (x j p).ofLp = ∑ i, M p i j • (x i p).ofLp) := by
  let Pe : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun p ↦ toEuclideanCLM (𝕜 := ℂ) (P p)
  let Ae : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun p ↦ toEuclideanCLM (𝕜 := ℂ) (A p)
  have hPe_idem : ∀ p ∈ closure Ω, Pe p * Pe p = Pe p := fun p hp ↦ by
    simp only [Pe, ← map_mul, hidem p hp]
  have hfin : Module.finrank ℂ (LinearMap.range (Pe 0).toLinearMap) = (P 0).rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℂ),
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  let b : Module.Basis (Fin (P 0).rank) ℂ (LinearMap.range (Pe 0).toLinearMap) :=
    (Module.finBasis ℂ (LinearMap.range (Pe 0).toLinearMap)).reindex (finCongr hfin)
  let v : Fin (P 0).rank → EuclideanSpace ℂ n := fun j ↦ (b j : EuclideanSpace ℂ n)
  have hv_li : LinearIndependent ℂ v :=
    b.linearIndependent.map' (LinearMap.range (Pe 0).toLinearMap).subtype (Submodule.ker_subtype _)
  have hv_span : Submodule.span ℂ (Set.range v) = LinearMap.range (Pe 0).toLinearMap := by
    have h := congrArg (Submodule.map (LinearMap.range (Pe 0).toLinearMap).subtype) b.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  obtain ⟨x, L, hx_reg, hL_reg, hx_mem, hLx, _, hx_li, hx_span⟩ :=
    ContinuousLinearMap.exists_continuousOn_closure_holomorphic_frame_range hΩ hbdd hconv h0
      (Matrix.continuous_toEuclideanCLM.comp_continuousOn hP_cont)
      ((toEuclideanCLMEquiv (n := n)).differentiable.comp_differentiableOn hP_diff)
      hPe_idem (v := v) (fun j ↦ (b j).property) hv_li
  let coord : Fin (P 0).rank → (EuclideanSpace ℂ n →L[ℂ] ℂ) := fun i ↦
    ((b.coord i).comp ((Pe 0).toLinearMap.rangeRestrict)).toContinuousLinearMap
  have hcoord_v : ∀ i j, coord i (v j) = if i = j then 1 else 0 := fun i j ↦ by
    have hPe0_v : Pe 0 (v j) = v j := by
      obtain ⟨w, hw⟩ := (b j).property; change Pe 0 (b j : EuclideanSpace ℂ n) = b j; rw [← hw]
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hPe_idem 0 (subset_closure h0)) w
    change b.coord i ((Pe 0).toLinearMap.rangeRestrict (v j)) = _
    rw [show (Pe 0).toLinearMap.rangeRestrict (v j) = b j from Subtype.ext hPe0_v,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let M : ℂ → Matrix (Fin (P 0).rank) (Fin (P 0).rank) ℂ := fun p i j ↦ coord i (L p (Ae p (x j p)))
  have hM_cont : ContinuousOn M (closure Ω) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (coord i).continuous.comp_continuousOn
      (hL_reg.1.clm_apply ((Matrix.continuous_toEuclideanCLM.comp_continuousOn hA_cont).clm_apply
        (hx_reg j).1))
  refine ⟨x, M, hx_reg, ⟨hM_cont,
      differentiableOn_iff_entrywise.mpr fun i j ↦ (coord i).differentiable.comp_differentiableOn
        (hL_reg.2.clm_apply
          (((toEuclideanCLMEquiv (n := n)).differentiable.comp_differentiableOn hA_diff).clm_apply
            (hx_reg j).2))⟩,
    fun p hp ↦ ⟨hx_li p hp, hx_span hv_span p hp⟩, fun p hp j ↦ ?_⟩
  have hAx_mem : Ae p (x j p) ∈ LinearMap.range (Pe p).toLinearMap := by
    obtain ⟨w, hw⟩ := hx_mem p hp j
    have hcomm_e : Ae p * Pe p = Pe p * Ae p := by simp only [Ae, Pe, ← map_mul, hcomm p hp]
    refine ⟨Ae p w, ?_⟩; change Pe p (Ae p w) = Ae p (x j p)
    rw [show Pe p (Ae p w) = Ae p (Pe p w) by
      simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hcomm_e w).symm,
      show Pe p w = x j p from hw]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((hx_span hv_span p hp).symm ▸ hAx_mem)
  have hc_eq : ∀ i, c i = M p i j := fun i ↦ by
    simpa only [map_sum, map_smul, hLx p hp, hcoord_v, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using congrArg (fun w ↦ coord i (L p w)) hc
  have hvec : Ae p (x j p) = ∑ i, M p i j • x i p :=
    hc.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i])
  simpa [Ae, Matrix.toEuclideanCLM_apply] using congrArg WithLp.ofLp hvec

/-- **Bridge from spectral circle separation to a global holomorphic Riesz projection.** -/
theorem exists_holomorphic_rieszProjection_of_circle_resolvent {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {A : ℂ → Matrix n n ℂ} (hA_cont : ContinuousOn A (closure Ω))
    (hA_diff : DifferentiableOn ℂ A Ω) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hgap : ∀ p ∈ closure Ω, ∀ μ ∈ _root_.spectrum ℂ (A p), dist μ c ≠ R)
    [DecidablePred (· ∈ Metric.ball c R)] :
    ∃ P : ℂ → Matrix n n ℂ, ContinuousOn P (closure Ω) ∧ DifferentiableOn ℂ P Ω ∧
      (∀ p ∈ closure Ω, P p * P p = P p) ∧ (∀ p ∈ closure Ω, A p * P p = P p * A p) ∧
      (∀ p ∈ closure Ω,
        (P p).rank = ((A p).charpoly.roots.filter (· ∈ Metric.ball c R)).card) := by
  let e := toEuclideanCLM (n := n) (𝕜 := ℂ)
  let T : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := fun p ↦ e (A p)
  have hT_cont : ContinuousOn T (closure Ω) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn hA_cont
  have hT_diff : DifferentiableOn ℂ T Ω :=
    (toEuclideanCLMEquiv (n := n)).differentiable.comp_differentiableOn hA_diff
  have hres : ∀ p ∈ closure Ω, Metric.sphere c R ⊆ _root_.resolventSet ℂ (T p) := fun p hp z hz ↦ by
    by_contra hnot
    exact hgap p hp z (spectrum_toEuclideanCLM_eq (A p) ▸ _root_.spectrum.mem_iff.mpr hnot)
      (Metric.mem_sphere.mp hz)
  let Pe : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun p ↦ ContinuousLinearMap.circleRieszProjection (T p) c R
  let P : ℂ → Matrix n n ℂ := fun p ↦ e.symm (Pe p)
  refine ⟨P,
    Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn fun p hp ↦
      ContinuousLinearMap.continuousWithinAt_circleRieszProjection hR.le (hT_cont p hp) (hres p hp),
    (toEuclideanCLMEquiv (n := n)).symm.differentiable.comp_differentiableOn fun p hp ↦
      (ContinuousLinearMap.differentiableAt_circleRieszProjection hΩ hT_diff hp hR.le
        (hres p (subset_closure hp))).differentiableWithinAt,
    fun p hp ↦ by
      change e.symm (Pe p) * e.symm (Pe p) = e.symm (Pe p)
      rw [← map_mul, ContinuousLinearMap.circleRieszProjection_mul_self hR (hres p hp)],
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · calc A p * P p = e.symm (T p * Pe p) := by
          change A p * e.symm (Pe p) = e.symm (e (A p) * Pe p); rw [map_mul, e.symm_apply_apply]
      _ = e.symm (Pe p * T p) := by
          rw [ContinuousLinearMap.circleRieszProjection_mul_comm hR (hres p hp)]
      _ = P p * A p := by
          change e.symm (Pe p * e (A p)) = e.symm (Pe p) * A p; rw [map_mul, e.symm_apply_apply]
  · rw [Matrix.rank_eq_finrank_range_toEuclideanLin (𝕜 := ℂ),
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      show toEuclideanCLM (n := n) (𝕜 := ℂ) (P p) = Pe p from e.apply_symm_apply (Pe p)]
    exact finrank_range_circleRieszProjection_eq_card_roots (A p) hR (hres p hp)

end SpectralFrames

end Matrix

section RealAnalyticGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma analyticAt_inner_real {u v : ℝ → E} {p : ℝ}
    (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) : AnalyticAt ℝ (fun t ↦ ⟪u t, v t⟫_ℝ) p :=
  ((innerSL ℝ (E := E)).analyticAt_bilinear (u p, v p)).comp₂ hu hv

private lemma analyticAt_norm_of_ne_zero {u : ℝ → E} {p : ℝ}
    (hu : AnalyticAt ℝ u p) (hne : u p ≠ 0) : AnalyticAt ℝ (fun t ↦ ‖u t‖) p := by
  have hx : 0 < ⟪u p, u p⟫_ℝ := real_inner_self_pos.mpr hne
  have hsqrt : AnalyticAt ℝ Real.sqrt ⟪u p, u p⟫_ℝ :=
    (((analyticAt_log hx).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr <| by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      dsimp only [Pi.mul_apply]; rw [← Real.rpow_def_of_pos hs, ← Real.sqrt_eq_rpow]
  refine (hsqrt.comp_of_eq (analyticAt_inner_real hu hu) rfl).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  change Real.sqrt ⟪u t, u t⟫_ℝ = ‖u t‖
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Real-analytic Gram–Schmidt orthogonalization.** -/
theorem analyticOnNhd_gramSchmidt {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {I : Set ℝ} {x : ι → ℝ → E} (hx : ∀ i, AnalyticOnNhd ℝ (x i) I)
    (hli : ∀ p ∈ I, LinearIndependent ℝ (fun i ↦ x i p)) :
    ∀ k : ι, AnalyticOnNhd ℝ (fun p ↦ InnerProductSpace.gramSchmidt ℝ (fun i ↦ x i p) k) I := by
  intro k
  refine WellFounded.induction (C := fun k ↦
      AnalyticOnNhd ℝ (fun p ↦ InnerProductSpace.gramSchmidt ℝ (fun i ↦ x i p) k) I)
    (IsWellOrder.wf (r := (· < · : ι → ι → Prop))) k fun k ih p hp ↦ ?_
  have hsum : AnalyticAt ℝ (fun t ↦ ∑ i ∈ Finset.Iio k,
      (⟪InnerProductSpace.gramSchmidt ℝ (fun j ↦ x j t) i, x k t⟫_ℝ /
        ⟪InnerProductSpace.gramSchmidt ℝ (fun j ↦ x j t) i,
          InnerProductSpace.gramSchmidt ℝ (fun j ↦ x j t) i⟫_ℝ) •
        InnerProductSpace.gramSchmidt ℝ (fun j ↦ x j t) i) p :=
    Finset.analyticAt_fun_sum (Finset.Iio k) fun i hi ↦ by
      have hi_an := ih i (Finset.mem_Iio.mp hi) p hp
      have hi_ne := InnerProductSpace.gramSchmidt_ne_zero i (hli p hp)
      exact ((analyticAt_inner_real hi_an (hx k p hp)).div (analyticAt_inner_real hi_an hi_an)
        (real_inner_self_pos.mpr hi_ne).ne').smul hi_an
  refine ((hx k p hp).sub hsum).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  change x k t - _ = InnerProductSpace.gramSchmidt ℝ (fun i ↦ x i t) k
  rw [InnerProductSpace.gramSchmidt_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq]; simp

/-- **Real-analytic Gram–Schmidt orthonormalization.** -/
theorem analyticOnNhd_gramSchmidtNormed {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {I : Set ℝ} {x : ι → ℝ → E} (hx : ∀ i, AnalyticOnNhd ℝ (x i) I)
    (hli : ∀ p ∈ I, LinearIndependent ℝ (fun i ↦ x i p)) :
    (∀ k : ι, AnalyticOnNhd ℝ
      (fun p ↦ InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ x i p) k) I) ∧
    (∀ p ∈ I, Orthonormal ℝ (fun k ↦ InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ x i p) k)) ∧
    (∀ p ∈ I, Submodule.span ℝ (Set.range fun k ↦
        InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ x i p) k) =
      Submodule.span ℝ (Set.range fun k ↦ x k p)) := by
  have hgs := analyticOnNhd_gramSchmidt hx hli
  refine ⟨fun k p hp ↦ ?_,
    fun p hp ↦ InnerProductSpace.gramSchmidtNormed_orthonormal (hli p hp),
    fun p hp ↦ (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℝ)
      (fun i ↦ x i p)).trans (InnerProductSpace.span_gramSchmidt ℝ (fun i ↦ x i p))⟩
  have hk_ne := InnerProductSpace.gramSchmidt_ne_zero k (hli p hp)
  exact ((analyticAt_norm_of_ne_zero (hgs k p hp) hk_ne).inv
    (norm_ne_zero_iff.mpr hk_ne)).smul (hgs k p hp)

end RealAnalyticGramSchmidt

namespace Matrix

section Witnesses

open scoped Matrix Matrix.Norms.L2Operator

/-- Non-constant holomorphic `2 × 2` shear family `p ↦ !![1, p; 0, 2]`. -/
def holoShearFin2 (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, p; 0, 2]

/-- Unfolding lemma for `Matrix.holoShearFin2`. -/
theorem holoShearFin2_def (p : ℂ) : holoShearFin2 p = !![1, p; 0, 2] := by rw [holoShearFin2]

/-- Positive witness: `Matrix.holoShearFin2` has global non-constant eigenvector `p ↦ ![p, 1]`. -/
theorem holoShearFin2_witness :
    DifferentiableOn ℂ holoShearFin2 univ ∧
    (∀ p : ℂ, (holoShearFin2 p).charpoly = (Polynomial.X - Polynomial.C 1) *
      (Polynomial.X - Polynomial.C 2)) ∧
    (∀ p : ℂ, (holoShearFin2 p).charpoly.rootMultiplicity 2 = 1) ∧
    (∀ p : ℂ, (WithLp.toLp 2 (![p, 1] : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2)) ≠ 0 ∧
      holoShearFin2 p *ᵥ ![p, 1] = (2 : ℂ) • ![p, 1]) := by
  have hdiff : DifferentiableOn ℂ holoShearFin2 univ := by
    rw [differentiableOn_iff_entrywise]; intro i j
    fin_cases i <;> fin_cases j <;> simp only [holoShearFin2_def, Matrix.of_apply]
    exacts [differentiableOn_const _, differentiableOn_id,
      differentiableOn_const _, differentiableOn_const _]
  have hchar : ∀ p : ℂ, (holoShearFin2 p).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) := fun p ↦ by
    rw [holoShearFin2_def, Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix]
  refine ⟨hdiff, hchar, fun p ↦ by
      rw [hchar p, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (Polynomial.X_sub_C_ne_zero 2)), Polynomial.rootMultiplicity_X_sub_C,
        Polynomial.rootMultiplicity_X_sub_C]; norm_num,
    fun p ↦ ⟨fun h0 ↦ by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0,
      by ext i; fin_cases i <;> simp [holoShearFin2_def, Matrix.mulVec, dotProduct]; ring⟩⟩

/-- Negative branch-point `2 × 2` companion family `p ↦ !![0, 1; p, 0]`. -/
def branchPointFin2 (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; p, 0]

/-- Unfolding lemma for `Matrix.branchPointFin2`. -/
theorem branchPointFin2_def (p : ℂ) : branchPointFin2 p = !![0, 1; p, 0] := by
  rw [branchPointFin2]

/-- Negative witness: `Matrix.branchPointFin2` admits no continuous eigenbranch on `ball 0 1`. -/
theorem branchPointFin2_coalescing_witness :
    DifferentiableOn ℂ branchPointFin2 univ ∧
    (∀ p : ℂ, (branchPointFin2 p).charpoly = Polynomial.X ^ 2 - Polynomial.C p) ∧
    (branchPointFin2 0).charpoly.rootMultiplicity 0 = 2 ∧
    (¬ ∃ (eig : ℂ → ℂ) (x : ℂ → Fin 2 → ℂ), ContinuousOn eig (Metric.ball 0 1) ∧
      ∀ p ∈ Metric.ball 0 1, x p ≠ 0 ∧ branchPointFin2 p *ᵥ x p = eig p • x p) := by
  have hdiff : DifferentiableOn ℂ branchPointFin2 univ := by
    rw [differentiableOn_iff_entrywise]; intro i j
    fin_cases i <;> fin_cases j <;> simp only [branchPointFin2_def, Matrix.of_apply]
    exacts [differentiableOn_const _, differentiableOn_const _,
      differentiableOn_id, differentiableOn_const _]
  have hchar : ∀ p : ℂ, (branchPointFin2 p).charpoly = Polynomial.X ^ 2 - Polynomial.C p :=
    fun p ↦ by
      rw [branchPointFin2_def, Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, sq]
  refine ⟨hdiff, hchar, by
    rw [hchar 0, map_zero, sub_zero,
      show (Polynomial.X : Polynomial ℂ) ^ 2 = (Polynomial.X - Polynomial.C 0) ^ 2 by simp,
      Polynomial.rootMultiplicity_X_sub_C_pow], ?_⟩
  rintro ⟨eig, x, heig_cont, heig⟩
  have hsq : ∀ p ∈ Metric.ball (0 : ℂ) 1, eig p ^ 2 = p := fun p hp ↦ by
    obtain ⟨hx_ne, hx_eq⟩ := heig p hp
    have h0 : x p 1 = eig p * x p 0 := by
      simpa [branchPointFin2_def, Matrix.mulVec, dotProduct] using congrFun hx_eq 0
    have h1 : p * x p 0 = eig p * x p 1 := by
      simpa [branchPointFin2_def, Matrix.mulVec, dotProduct] using congrFun hx_eq 1
    have hx0_ne : x p 0 ≠ 0 := fun hz ↦ hx_ne <| by ext i; fin_cases i <;> simp [h0, hz]
    rw [h0] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1 :
      (eig p ^ 2 - p) * x p 0 = 0)).resolve_right hx0_ne)
  let γ : ℝ → ℂ := fun θ ↦ (1 / 2 : ℂ) * Complex.exp (Complex.I * θ)
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_exp_I_mul_ofReal, mul_one]; norm_num
  let g : ℝ → ℂ := fun θ ↦ eig (γ θ) * ((Real.sqrt 2 : ℂ) * Complex.exp (-(Complex.I * (θ / 2))))
  have hg_cont : Continuous g := (heig_cont.comp_continuous (by fun_prop) hγ_mem).mul (by fun_prop)
  have hg_sq : ∀ θ : ℝ, g θ ^ 2 = 1 := fun θ ↦ by
    rw [show g θ ^ 2 = eig (γ θ) ^ 2 * ((Real.sqrt 2 : ℂ) ^ 2 *
        (Complex.exp (-(Complex.I * (θ / 2))) * Complex.exp (-(Complex.I * (θ / 2))))) by
        simp only [g]; ring,
      hsq _ (hγ_mem θ), ← Complex.exp_add,
      show -(Complex.I * ((θ : ℂ) / 2)) + -(Complex.I * ((θ : ℂ) / 2)) = -(Complex.I * θ) by ring,
      show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
    simp only [γ]
    calc (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) * (2 * Complex.exp (-(Complex.I * θ)))
        = (1 / 2 * 2) * (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) := by ring
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; norm_num
  have hg_const : g (2 * Real.pi) = g 0 := by
    have heq : {θ : ℝ | g θ = g 0} = g ⁻¹' Metric.ball (g 0) 1 := by
      ext θ; simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_eq_norm]
      refine ⟨fun h ↦ by rw [h, sub_self, norm_zero]; norm_num, fun hlt ↦ ?_⟩
      rcases sq_eq_one_iff.mp (hg_sq θ) with h1 | h1 <;>
        rcases sq_eq_one_iff.mp (hg_sq 0) with h0 | h0 <;> simp [h1, h0] at hlt ⊢
      all_goals norm_num at hlt
    have hclopen : IsClopen {θ : ℝ | g θ = g 0} :=
      ⟨isClosed_eq hg_cont continuous_const, heq ▸ Metric.isOpen_ball.preimage hg_cont⟩
    exact (Set.ext_iff.mp (hclopen.eq_univ ⟨0, rfl⟩) (2 * Real.pi)).mpr trivial
  have hγ_2pi : γ (2 * Real.pi) = γ 0 := by
    simp only [γ, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have h2pi_neg : g (2 * Real.pi) = -g 0 := by
    simp only [g, hγ_2pi, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
      zero_div, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [show -(Complex.I * (2 * (Real.pi : ℂ) / 2)) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
  have hg0_zero : g 0 = 0 := (mul_eq_zero.mp (by linear_combination hg_const.symm.trans h2pi_neg :
    (2 : ℂ) * g 0 = 0)).resolve_left (by norm_num)
  have h01 := hg_sq 0; rw [hg0_zero] at h01; norm_num at h01

end Witnesses
end Matrix
