module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Spectral Variation of Normal Operators in Hausdorff Distance

This module proves approximate-eigenvalue characterization for normal Hilbert-space operators,
pointwise spectral distance bounds, directed and undirected Hausdorff-distance perturbation bounds
for normal operators (with and without commutativity), and concrete `WithLp 2 (ℂ × ℂ)` equality
and non-normal counterexample witnesses.

## Main declarations

- `ContinuousLinearMap.exists_norm_sub_smul_lt_of_mem_spectrum_isStarNormal`: every spectral point
  of a normal bounded operator `A : H →L[ℂ] H` is an approximate eigenvalue.
- `ContinuousLinearMap.infDist_spectrum_le_norm_sub_of_isStarNormal`: for normal operators `A, B`
  on a nontrivial complex Hilbert space and `μ ∈ spectrum ℂ A`,
  `Metric.infDist μ (spectrum ℂ B) ≤ ‖A - B‖`.
- `ContinuousLinearMap.directedHausdorffDist_spectrum_le_norm_sub_of_isStarNormal`: directed
  Hausdorff spectral bound `Metric.directedHausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖`.
- `ContinuousLinearMap.hausdorffDist_spectrum_le_norm_sub_of_isStarNormal`: Hausdorff spectral
  variation theorem `Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖` for normal
  operators.
- `ContinuousLinearMap.hausdorffDist_spectrum_le_norm_sub_of_isStarNormal_commute`: commuting
  normal operator version via Fuglede's theorem, spectral permanence, and Gelfand duality.
- `ContinuousLinearMap.diag2Op`, `ContinuousLinearMap.hausdorffDist_spectrum_diag2Op_eq`,
  `ContinuousLinearMap.hausdorffDist_spectrum_shift2Op_perturbation_witness`: diagonal equality
  witness and non-normal perturbation counterexample on `WithLp 2 (ℂ × ℂ)`.

## References

* A. R. Mirotin, *On the spectra of multidimensional normal discrete Hausdorff operators*,
  arXiv:2307.03271 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace ContinuousLinearMap

section SpectralVariation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma nontrivial_clm_of_nontrivial [Nontrivial H] : Nontrivial (H →L[ℂ] H) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact nontrivial_of_ne 1 0 fun h ↦ hx <| by
    simpa using congrArg (fun f : H →L[ℂ] H ↦ f x) h

private lemma isStarNormal_sub_smul_one {A : H →L[ℂ] H} (hA : IsStarNormal A) (μ : ℂ) :
    IsStarNormal (A - μ • (1 : H →L[ℂ] H)) := by
  have : IsStarNormal A := hA
  have hcomm : Commute A (star (μ • (1 : H →L[ℂ] H))) := by
    rw [star_smul, star_one]
    exact (Commute.one_right A).smul_right (star μ)
  exact hcomm.isStarNormal_sub

/-- Every element `μ ∈ spectrum ℂ A` of a normal operator `A : H →L[ℂ] H` is an approximate
eigenvalue: for every `ε > 0` there exists a unit vector `x : H` with `‖(A - μ • 1) x‖ < ε`. -/
theorem exists_norm_sub_smul_lt_of_mem_spectrum_isStarNormal
    {A : H →L[ℂ] H} (hA : IsStarNormal A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧ ‖(A - μ • (1 : H →L[ℂ] H)) x‖ < ε := by
  by_contra hnot
  push Not at hnot
  let T : H →L[ℂ] H := A - μ • (1 : H →L[ℂ] H)
  have hT_bound : ∀ x : H, ε * ‖x‖ ≤ ‖T x‖ := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : H := ((‖x‖ : ℂ)⁻¹) • x
      have hy : ‖y‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ hnx.ne']
      have hTy := hnot y hy
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hTy
      calc
        ε * ‖x‖ ≤ (‖x‖⁻¹ * ‖T x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hTy hnx.le
        _ = ‖T x‖ := by rw [mul_comm ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ hnx.ne', mul_one]
  let c : ℝ≥0 := ⟨ε, hε.le⟩
  have hc : 0 < c := hε
  have hanti : AntilipschitzWith c⁻¹ T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h1 := hT_bound (x - y)
    calc
      ‖x - y‖ = (c : ℝ)⁻¹ * ((c : ℝ) * ‖x - y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.mpr hc).ne', one_mul]
      _ ≤ (c : ℝ)⁻¹ * ‖T (x - y)‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      _ = (c⁻¹ : ℝ≥0) * ‖T (x - y)‖ := by rw [NNReal.coe_inv]
  have hT_norm : IsStarNormal T := isStarNormal_sub_smul_one hA μ
  have hrange_closed : IsClosed (T.range : Set H) :=
    hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hrange_closed.completeSpace_coe
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  have horth : T.rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.IsStarNormal.orthogonal_range hT_norm, hker]
  have hrange : T.range = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
  have hbij : Function.Bijective T := ⟨hanti.injective, LinearMap.range_eq_top.mp hrange⟩
  have hunit : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr hbij
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ (by simpa [T, neg_sub] using hunit.neg)

/-- Pointwise spectral distance bound for normal operators: if `A, B : H →L[ℂ] H` are normal on a
nontrivial complex Hilbert space and `μ ∈ spectrum ℂ A`, then
`Metric.infDist μ (spectrum ℂ B) ≤ ‖A - B‖`. -/
theorem infDist_spectrum_le_norm_sub_of_isStarNormal [Nontrivial H]
    {A B : H →L[ℂ] H} (hA : IsStarNormal A) (hB : IsStarNormal B)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    Metric.infDist μ (spectrum ℂ B) ≤ ‖A - B‖ := by
  have : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  by_cases hμB : μ ∈ spectrum ℂ B
  · rw [Metric.infDist_zero_of_mem hμB]
    exact norm_nonneg _
  · set d : ℝ := Metric.infDist μ (spectrum ℂ B)
    have hd_pos : 0 < d :=
      (spectrum.isClosed ℂ B).notMem_iff_infDist_pos (spectrum.nonempty B) |>.mp hμB
    have hunit : IsUnit (B - μ • (1 : H →L[ℂ] H)) := by
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμB
      simpa [neg_sub] using hμB.neg
    obtain ⟨u, hu⟩ := hunit
    have hu_norm : IsStarNormal (u : H →L[ℂ] H) := by
      simpa [hu] using isStarNormal_sub_smul_one hB μ
    let Rinv : H →L[ℂ] H := ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
    have hRinv_norm : IsStarNormal Rinv := IsStarNormal.val_inv
    have hRinv_normaloid : Rinv.IsNormaloid :=
      (hRinv_norm.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid
    have hnorm_eq_sr : ‖Rinv‖ = (spectralRadius ℂ Rinv).toReal :=
      ((isNormaloid_iff_spectralRadius_toReal_eq_norm Rinv).mp hRinv_normaloid).symm
    have hsr_le : spectralRadius ℂ Rinv ≤ ENNReal.ofReal d⁻¹ := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun w hw ↦ ?_
      have hw_ne : w ≠ 0 := spectrum.ne_zero_of_mem_of_unit hw
      have hw_inv : w⁻¹ ∈ spectrum ℂ (u : H →L[ℂ] H) := spectrum.inv₀_mem_iff.mpr hw
      rw [hu] at hw_inv
      have hz_mem : w⁻¹ + μ ∈ spectrum ℂ B := by
        rw [← spectrum.add_mem_add_iff (a := B) (r := w⁻¹ + μ) (s := -μ)]
        simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm] using hw_inv
      have hd_le : d ≤ ‖w⁻¹‖ := by
        have h1 : d ≤ dist μ (w⁻¹ + μ) := Metric.infDist_le_dist_of_mem hz_mem
        simpa [Complex.dist_eq, norm_sub_rev] using h1
      have hnorm_w : ‖w‖ ≤ d⁻¹ := by
        rw [← inv_inv ‖w‖, ← norm_inv]
        exact inv_anti₀ hd_pos hd_le
      calc
        (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖w‖ := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal d⁻¹ := ENNReal.ofReal_le_ofReal hnorm_w
    have hRinv_le : ‖Rinv‖ ≤ d⁻¹ := by
      rw [hnorm_eq_sr]
      exact ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr hd_pos.le) hsr_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx_norm, hx_lt⟩ := exists_norm_sub_smul_lt_of_mem_spectrum_isStarNormal hA hμ hε
    have hB_bound : ‖(B - μ • (1 : H →L[ℂ] H)) x‖ ≤ ‖A - B‖ + ε := by
      have hdecomp : (B - μ • (1 : H →L[ℂ] H)) x =
          (A - μ • (1 : H →L[ℂ] H)) x - (A - B) x := by
        simp only [sub_apply, smul_apply]
        abel
      rw [hdecomp]
      calc
        ‖(A - μ • (1 : H →L[ℂ] H)) x - (A - B) x‖
            ≤ ‖(A - μ • (1 : H →L[ℂ] H)) x‖ + ‖(A - B) x‖ := norm_sub_le _ _
        _ ≤ ε + ‖A - B‖ * ‖x‖ := add_le_add hx_lt.le ((A - B).le_opNorm x)
        _ = ‖A - B‖ + ε := by rw [hx_norm, mul_one, add_comm]
    have hx_rec : Rinv ((B - μ • (1 : H →L[ℂ] H)) x) = x := by
      rw [← hu]
      change (Rinv * (u : H →L[ℂ] H)) x = x
      rw [Units.inv_mul]
      rfl
    have h1 : 1 ≤ d⁻¹ * (‖A - B‖ + ε) := calc
      (1 : ℝ) = ‖x‖ := hx_norm.symm
      _ = ‖Rinv ((B - μ • (1 : H →L[ℂ] H)) x)‖ := by rw [hx_rec]
      _ ≤ ‖Rinv‖ * ‖(B - μ • (1 : H →L[ℂ] H)) x‖ := Rinv.le_opNorm _
      _ ≤ d⁻¹ * (‖A - B‖ + ε) :=
          mul_le_mul hRinv_le hB_bound (norm_nonneg _) (inv_nonneg.mpr hd_pos.le)
    calc
      d = d * 1 := (mul_one d).symm
      _ ≤ d * (d⁻¹ * (‖A - B‖ + ε)) := mul_le_mul_of_nonneg_left h1 hd_pos.le
      _ = ‖A - B‖ + ε := by rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]

/-- Directed Hausdorff spectral bound for normal operators:
`Metric.directedHausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖`. -/
theorem directedHausdorffDist_spectrum_le_norm_sub_of_isStarNormal [Nontrivial H]
    {A B : H →L[ℂ] H} (hA : IsStarNormal A) (hB : IsStarNormal B) :
    Metric.directedHausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖ := by
  have : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  exact (Metric.directedHausdorffDist_le_iff (spectrum.isCompact ℂ A)
    (spectrum.nonempty A)).mpr fun _ hμ ↦
      infDist_spectrum_le_norm_sub_of_isStarNormal hA hB hμ

/-- Hausdorff spectral variation theorem for normal operators:
`Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖`. -/
theorem hausdorffDist_spectrum_le_norm_sub_of_isStarNormal [Nontrivial H]
    {A B : H →L[ℂ] H} (hA : IsStarNormal A) (hB : IsStarNormal B) :
    Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖ := by
  have : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist (spectrum.isCompact ℂ A)
    (spectrum.nonempty A) (spectrum.isCompact ℂ B) (spectrum.nonempty B)]
  exact max_le (directedHausdorffDist_spectrum_le_norm_sub_of_isStarNormal hA hB)
    ((directedHausdorffDist_spectrum_le_norm_sub_of_isStarNormal hB hA).trans_eq
      (norm_sub_rev B A))

section Commuting

open scoped IsMulCommutative

/-- Hausdorff spectral variation for commuting normal operators via Fuglede's theorem,
spectral permanence, and Gelfand duality on the commutative C*-subalgebra generated by `A` and
`B`. -/
theorem hausdorffDist_spectrum_le_norm_sub_of_isStarNormal_commute [Nontrivial H]
    {A B : H →L[ℂ] H} (hA : IsStarNormal A) (hB : IsStarNormal B) (hcomm : Commute A B) :
    Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ ‖A - B‖ := by
  have : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  let T0 : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ ({A, B} : Set (H →L[ℂ] H))
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := T0.topologicalClosure
  have hS_closed : IsClosed (S : Set (H →L[ℂ] H)) := T0.isClosed_topologicalClosure
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hT0_comm : IsMulCommutative T0 := CStarAlgebra.isMulCommutative_adjoin_pair hcomm hA hB
  have : IsMulCommutative S := by
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
    have hxy : ∀ u ∈ (T0 : Set (H →L[ℂ] H)), ∀ v ∈ (T0 : Set (H →L[ℂ] H)), u * v = v * u :=
      fun u hu v hv ↦ congrArg Subtype.val (hT0_comm.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    have hright : ∀ u ∈ (T0 : Set (H →L[ℂ] H)), ∀ v ∈ (S : Set (H →L[ℂ] H)), u * v = v * u :=
      fun u hu v hv ↦
        (isClosed_eq (continuous_const_mul u) (continuous_mul_const u)).closure_subset_iff.mpr
          (fun v' hv' ↦ hxy u hu v' hv') hv
    exact (isClosed_eq (continuous_mul_const y) (continuous_const_mul y)).closure_subset_iff.mpr
      (fun u' hu' ↦ hright u' hu' y hy) hx
  have haT : A ∈ T0 := StarAlgebra.subset_adjoin ℂ ({A, B} : Set (H →L[ℂ] H)) (by simp)
  have hbT : B ∈ T0 := StarAlgebra.subset_adjoin ℂ ({A, B} : Set (H →L[ℂ] H)) (by simp)
  let a : S := ⟨A, StarSubalgebra.le_topologicalClosure T0 haT⟩
  let b : S := ⟨B, StarSubalgebra.le_topologicalClosure T0 hbT⟩
  have hspecA : spectrum ℂ a = spectrum ℂ A := StarSubalgebra.spectrum_eq S (hS := hS_closed)
  have hspecB : spectrum ℂ b = spectrum ℂ B := StarSubalgebra.spectrum_eq S (hS := hS_closed)
  refine Metric.hausdorffDist_le_of_infDist (norm_nonneg (A - B)) ?_ ?_
  · intro μ hμ
    rw [← hspecA] at hμ
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hμ
    have hφb : φ b ∈ spectrum ℂ B :=
      hspecB ▸ WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨φ, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hφb).trans ?_
    rw [← hφ, Complex.dist_eq, ← map_sub]
    calc
      ‖φ (a - b)‖ ≤ ‖a - b‖ := NonUnitalAlgHom.norm_apply_le_self φ (a - b)
      _ = ‖A - B‖ := rfl
  · intro μ hμ
    rw [← hspecB] at hμ
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hμ
    have hφa : φ a ∈ spectrum ℂ A :=
      hspecA ▸ WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨φ, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hφa).trans ?_
    rw [← hφ, Complex.dist_eq, ← map_sub]
    calc
      ‖φ (b - a)‖ ≤ ‖b - a‖ := NonUnitalAlgHom.norm_apply_le_self φ (b - a)
      _ = ‖A - B‖ := norm_sub_rev B A

end Commuting

end SpectralVariation

section Witnesses

private noncomputable def e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)

private noncomputable def e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)

private lemma e1_ne_zero : e1 ≠ 0 := fun h ↦ by
  simpa [e1] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h

private lemma e2_ne_zero : e2 ≠ 0 := fun h ↦ by
  simpa [e2] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) h

private lemma norm_e1 : ‖e1‖ = 1 := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [e1]

private lemma norm_e2 : ‖e2‖ = 1 := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [e2]

/-- The 2D diagonal operator `(z₁, z₂) ↦ (a * z₁, b * z₂)` on `WithLp 2 (ℂ × ℂ)`. -/
@[expose] noncomputable def diag2Op (a b : ℂ) : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (a * (WithLp.ofLp x).1, b * (WithLp.ofLp x).2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp; ring) (by simp; ring)) }

/-- Action formula for `ContinuousLinearMap.diag2Op`. -/
@[simp]
theorem diag2Op_apply (a b : ℂ) (x : WithLp 2 (ℂ × ℂ)) :
    diag2Op a b x = WithLp.toLp 2 (a * (WithLp.ofLp x).1, b * (WithLp.ofLp x).2) := by
  simp [diag2Op]

private lemma diag2Op_mul (a₁ b₁ a₂ b₂ : ℂ) :
    diag2Op a₁ b₁ * diag2Op a₂ b₂ = diag2Op (a₁ * a₂) (b₁ * b₂) := by
  ext x
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [mul_assoc]

private lemma diag2Op_sub (a₁ b₁ a₂ b₂ : ℂ) :
    diag2Op a₁ b₁ - diag2Op a₂ b₂ = diag2Op (a₁ - a₂) (b₁ - b₂) := by
  ext x
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [sub_mul]

private lemma diag2Op_adjoint (a b : ℂ) :
    (diag2Op a b).adjoint = diag2Op (star a) (star b) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp [diag2Op_apply]
  ring

/-- Every diagonal operator `diag2Op a b` on `WithLp 2 (ℂ × ℂ)` is normal. -/
theorem isStarNormal_diag2Op (a b : ℂ) : IsStarNormal (diag2Op a b) := by
  rw [isStarNormal_iff, Commute, SemiconjBy, star_eq_adjoint, diag2Op_adjoint, diag2Op_mul,
    diag2Op_mul, mul_comm a, mul_comm b]

/-- Operator norm of `diag2Op a b` on `WithLp 2 (ℂ × ℂ)` equals `max ‖a‖ ‖b‖`. -/
theorem norm_diag2Op (a b : ℂ) : ‖diag2Op a b‖ = max ‖a‖ ‖b‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine opNorm_le_bound _ (le_max_of_le_left (norm_nonneg a)) fun x ↦ ?_
    set m : ℝ := max ‖a‖ ‖b‖
    have hm : 0 ≤ m := le_max_of_le_left (norm_nonneg a)
    have hsq : ‖diag2Op a b x‖ ^ 2 ≤ (m * ‖x‖) ^ 2 := by
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2,
        Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      simp only [diag2Op_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_mul, mul_pow, mul_add]
      change ‖a‖ ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 + ‖b‖ ^ 2 * ‖(WithLp.ofLp x).2‖ ^ 2 ≤
        m ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 + m ^ 2 * ‖(WithLp.ofLp x).2‖ ^ 2
      nlinarith [sq_nonneg ‖(WithLp.ofLp x).1‖, sq_nonneg ‖(WithLp.ofLp x).2‖,
        (sq_le_sq₀ (norm_nonneg a) hm).mpr (le_max_left ‖a‖ ‖b‖),
        (sq_le_sq₀ (norm_nonneg b) hm).mpr (le_max_right ‖a‖ ‖b‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg x))).mp hsq
  · have h := (diag2Op a b).le_opNorm e1
    simpa [e1, norm_e1] using h
  · have h := (diag2Op a b).le_opNorm e2
    simpa [e2, norm_e2] using h

/-- The spectrum of `diag2Op a b` on `WithLp 2 (ℂ × ℂ)` equals `{a, b}`. -/
theorem spectrum_diag2Op (a b : ℂ) : spectrum ℂ (diag2Op a b) = {a, b} := by
  ext μ
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hna, hnb⟩ := hne
    have ha0 : μ - a ≠ 0 := sub_ne_zero.mpr hna
    have hb0 : μ - b ≠ 0 := sub_ne_zero.mpr hnb
    let invOp := diag2Op (μ - a)⁻¹ (μ - b)⁻¹
    have hL : invOp * (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - diag2Op a b) = 1 := by
      ext x
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
        simp [invOp] <;> field_simp [ha0, hb0]
    have hR : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - diag2Op a b) * invOp = 1 := by
      ext x
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
        simp [invOp] <;> field_simp [ha0, hb0]
    exact hμ (Units.isUnit ⟨_, invOp, hR, hL⟩)
  · rintro (rfl | rfl)
    · intro hu
      have hinj := (isUnit_iff_bijective.mp hu).1
      have h0 : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - diag2Op μ b) e1 = 0 := by
        apply WithLp.ofLp_injective 2
        simp [e1]
      exact e1_ne_zero (hinj (h0.trans (map_zero _).symm))
    · intro hu
      have hinj := (isUnit_iff_bijective.mp hu).1
      have h0 : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - diag2Op a μ) e2 = 0 := by
        apply WithLp.ofLp_injective 2
        simp [e2]
      exact e2_ne_zero (hinj (h0.trans (map_zero _).symm))

/-- Diagonal normal equality witness on `WithLp 2 (ℂ × ℂ)`: for `A = diag2Op 0 1` and
`B = diag2Op 0 2`, equality holds in the Hausdorff spectral variation inequality:
`Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) = ‖A - B‖ = 1`. -/
theorem hausdorffDist_spectrum_diag2Op_eq :
    let A := diag2Op 0 1
    let B := diag2Op 0 2
    IsStarNormal A ∧ IsStarNormal B ∧
      Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) = 1 ∧
      ‖A - B‖ = 1 ∧
      Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) = ‖A - B‖ := by
  intro A B
  have hA := isStarNormal_diag2Op 0 1
  have hB := isStarNormal_diag2Op 0 2
  have hnorm : ‖A - B‖ = 1 := by
    change ‖diag2Op 0 1 - diag2Op 0 2‖ = 1
    rw [diag2Op_sub, norm_diag2Op]
    norm_num
  have hle : Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) ≤ 1 :=
    hnorm ▸ hausdorffDist_spectrum_le_norm_sub_of_isStarNormal hA hB
  have hge : 1 ≤ Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) := by
    have hfin : Metric.hausdorffEDist (spectrum ℂ A) (spectrum ℂ B) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (spectrum.nonempty A) (spectrum.nonempty B)
        (spectrum.isBounded ℂ A) (spectrum.isBounded ℂ B)
    have h1A : (1 : ℂ) ∈ spectrum ℂ A := by simp [A, spectrum_diag2Op]
    have hinf : Metric.infDist (1 : ℂ) (spectrum ℂ B) ≤
        Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) :=
      Metric.infDist_le_hausdorffDist_of_mem h1A hfin
    have h1le : 1 ≤ Metric.infDist (1 : ℂ) (spectrum ℂ B) := by
      refine (Metric.le_infDist (spectrum.nonempty B)).mpr fun y hy ↦ ?_
      simp only [B, spectrum_diag2Op, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> norm_num [Complex.dist_eq]
    exact h1le.trans hinf
  have heq : Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) = 1 := le_antisymm hle hge
  exact ⟨hA, hB, heq, hnorm, heq.trans hnorm.symm⟩

private lemma not_isStarNormal_shift2Op : ¬ IsStarNormal shift2Op := fun h ↦
  not_isNormaloid_shift2Op
    (h.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid

private lemma spectrum_shift2Op : spectrum ℂ shift2Op = {0} := by
  ext μ
  rw [Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_contra hne
    let invOp : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
      μ⁻¹ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) + (μ ^ 2)⁻¹ • shift2Op
    have hR : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - shift2Op) * invOp = 1 := by
      ext x
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [invOp, shift2Op_apply]
      · field_simp [hne]; ring
      · field_simp [hne]
    have hL : invOp * (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - shift2Op) = 1 := by
      ext x
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [invOp, shift2Op_apply]
      · field_simp [hne]; ring
      · field_simp [hne]
    exact hμ (Units.isUnit ⟨_, invOp, hR, hL⟩)
  · rintro rfl hu
    have hinj := (isUnit_iff_bijective.mp hu).1
    have h0 : ((0 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - shift2Op) e1 = 0 := by
      apply WithLp.ofLp_injective 2
      simp [e1]
    exact e1_ne_zero (hinj (h0.trans (map_zero _).symm))

private lemma shift2Op_adjoint_apply (x : WithLp 2 (ℂ × ℂ)) :
    shift2Op.adjoint x = WithLp.toLp 2 (0, (WithLp.ofLp x).1) := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp [shift2Op_apply]

private lemma norm_shift2Op : ‖shift2Op‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    simp only [shift2Op_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]
    change ‖(WithLp.ofLp x).2‖ ^ 2 + 0 ^ 2 ≤ ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2
    nlinarith [sq_nonneg ‖(WithLp.ofLp x).1‖]
  · have h := shift2Op.le_opNorm e2
    simpa [e2, norm_e2, e1, norm_e1] using h

/-- Non-normal perturbation counterexample on `WithLp 2 (ℂ × ℂ)`: perturbing `A = shift2Op`
by `(1 / 4) • shift2Op.adjoint` yields `B = shift2Op + (1 / 4 : ℂ) • shift2Op.adjoint` with
`‖A - B‖ = 1 / 4 < 1 / 2 = Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B)`, showing
normality cannot be dropped from the spectral variation bound. -/
theorem hausdorffDist_spectrum_shift2Op_perturbation_witness :
    let A := shift2Op
    let B := shift2Op + ((1 / 4 : ℂ) • shift2Op.adjoint)
    ¬ IsStarNormal A ∧ ¬ IsStarNormal B ∧
      spectrum ℂ A = {0} ∧ spectrum ℂ B = {1 / 2, -1 / 2} ∧
      Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) = 1 / 2 ∧
      ‖A - B‖ = 1 / 4 ∧
      ‖A - B‖ < Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) := by
  intro A B
  have hB_apply : ∀ x : WithLp 2 (ℂ × ℂ),
      B x = WithLp.toLp 2 ((WithLp.ofLp x).2, (1 / 4 : ℂ) * (WithLp.ofLp x).1) := fun x ↦ by
    apply WithLp.ofLp_injective 2
    simp [B, shift2Op_apply, shift2Op_adjoint_apply]
  have hnotB : ¬ IsStarNormal B := by
    intro hN
    have hnorm := isStarNormal_iff_norm_eq_adjoint.mp hN e1
    have hBe1 : ‖B e1‖ = 1 / 4 := by
      rw [hB_apply, WithLp.prod_norm_eq_of_L2]
      simp [e1]
    have hB_adj : B.adjoint e1 = e2 := by
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [adjoint_inner_left, hB_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [e1, e2]
    have hB_adj_norm : ‖B.adjoint e1‖ = 1 := by rw [hB_adj, norm_e2]
    linarith
  have hspecB : spectrum ℂ B = {1 / 2, -1 / 2} := by
    ext μ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hμ
      by_contra hne
      rw [not_or] at hne
      obtain ⟨h1, h2⟩ := hne
      have hsq_ne : μ ^ 2 - 1 / 4 ≠ 0 := by
        intro h0
        have hfac : (μ - 1 / 2) * (μ + 1 / 2) = 0 := by linear_combination h0
        rcases mul_eq_zero.mp hfac with hm | hp
        · exact h1 (sub_eq_zero.mp hm)
        · exact h2 (by linear_combination hp)
      let c : ℂ := (μ ^ 2 - 1 / 4)⁻¹
      have hc : (μ ^ 2 - 1 / 4 : ℂ) * c = 1 := mul_inv_cancel₀ hsq_ne
      let invOp : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
        c • (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) + B)
      have hR : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - B) * invOp = 1 := by
        ext x
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [invOp, hB_apply]
        · linear_combination x.fst * hc
        · linear_combination x.snd * hc
      have hL : invOp * (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - B) = 1 := by
        ext x
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [invOp, hB_apply]
        · linear_combination x.fst * hc
        · linear_combination x.snd * hc
      exact hμ (Units.isUnit ⟨_, invOp, hR, hL⟩)
    · rintro (rfl | rfl)
      · intro hu
        have hinj := (isUnit_iff_bijective.mp hu).1
        let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 1 / 2)
        have hv_ne : v ≠ 0 := fun h ↦ by
          simpa [v] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h
        have hv0 : ((1 / 2 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - B) v = 0 := by
          apply WithLp.ofLp_injective 2
          simp [v, hB_apply]
          norm_num
        exact hv_ne (hinj (hv0.trans (map_zero _).symm))
      · intro hu
        have hinj := (isUnit_iff_bijective.mp hu).1
        let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, -1 / 2)
        have hv_ne : v ≠ 0 := fun h ↦ by
          simpa [v] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h
        have hv0 : ((-1 / 2 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - B) v = 0 := by
          apply WithLp.ofLp_injective 2
          simp [v, hB_apply]
          norm_num
        exact hv_ne (hinj (hv0.trans (map_zero _).symm))
  have hnorm_diff : ‖A - B‖ = 1 / 4 := by
    have hsub : A - B = -((1 / 4 : ℂ) • shift2Op.adjoint) := by simp [A, B]
    rw [hsub, norm_neg, norm_smul, LinearIsometryEquiv.norm_map, norm_shift2Op, mul_one]
    norm_num
  have hhd : Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ B) = 1 / 2 := by
    rw [spectrum_shift2Op, hspecB]
    refine le_antisymm ?_ ?_
    · refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
      · rintro x rfl
        exact ⟨1 / 2, Or.inl rfl, by norm_num [Complex.dist_eq]⟩
      · rintro y (rfl | rfl)
        · exact ⟨0, rfl, by norm_num [Complex.dist_eq]⟩
        · exact ⟨0, rfl, by norm_num [Complex.dist_eq]⟩
    · have hfin : Metric.hausdorffEDist ({(0 : ℂ)} : Set ℂ) {1 / 2, -1 / 2} ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (Set.singleton_nonempty 0) ⟨1 / 2, Or.inl rfl⟩
          (Set.Finite.isBounded (Set.finite_singleton 0))
          (Set.Finite.isBounded (by simp))
      have hinf : Metric.infDist (0 : ℂ) {1 / 2, -1 / 2} ≤
          Metric.hausdorffDist ({(0 : ℂ)} : Set ℂ) {1 / 2, -1 / 2} :=
        Metric.infDist_le_hausdorffDist_of_mem (Set.mem_singleton 0) hfin
      have hhalf : 1 / 2 ≤ Metric.infDist (0 : ℂ) {1 / 2, -1 / 2} := by
        refine (Metric.le_infDist ⟨1 / 2, Or.inl rfl⟩).mpr fun y hy ↦ ?_
        rcases hy with rfl | rfl <;> norm_num [Complex.dist_eq]
      exact hhalf.trans hinf
  exact ⟨not_isStarNormal_shift2Op, hnotB, spectrum_shift2Op, hspecB, hhd, hnorm_diff,
    by linarith⟩

end Witnesses

end ContinuousLinearMap
