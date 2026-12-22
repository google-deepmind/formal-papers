module

public import PaperLib.Probability.HermiteProjectionGames.MatrixGrothendieck
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.Indicator

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Operator Grothendieck Values on Measure Spaces

This file defines the classical `±1` value `MeasureTheory.operatorVal` and coordinatewise
Hilbert-space SDP value `MeasureTheory.operatorSdp` for bounded linear operators
`A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ` on an arbitrary measure space `(Ω, μ)`, proves the operator
Grothendieck inequality `MeasureTheory.operatorSdp_le_grothendieckConstant_mul_operatorVal`,
and proves sharpness `Real.grothendieckConstant_le_of_forall_operatorSdp_le` across all measure
spaces and bounded operators `L∞(μ) →L[ℝ] L¹(μ)`.

## Main declarations

* `MeasureTheory.boundedMeasurableToLpTop`: embedding of bounded measurable functions into
  `Lp ℝ ⊤ μ`.
* `MeasureTheory.operatorBilin`, `MeasureTheory.operatorVal`, `MeasureTheory.operatorSdp`:
  classical `±1` value and Hilbert-space SDP value of `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ`.
* `MeasureTheory.summable_and_tsum_operatorBilin_le`: absolute/unconditional summability and
  `K_G * operatorVal A` bound for the coordinatewise Hilbert series.
* `MeasureTheory.operatorSdp_le_grothendieckConstant_mul_operatorVal`:
  `operatorSdp A ≤ Real.grothendieckConstant * operatorVal A`.
* `Real.grothendieckConstant_le_of_forall_operatorSdp_le`: sharpness of `Real.grothendieckConstant`.

## References

* Chris Jones, Giulio Malavolta, *The Grothendieck Constant is Strictly Larger than Davie-Reeds'
  Bound*, arXiv:2603.30039 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section OperatorValues

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Embed a bounded measurable function `f : Ω → ℝ` into `Lp ℝ ⊤ μ`. -/
noncomputable def boundedMeasurableToLpTop (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Lp ℝ ⊤ μ :=
  MemLp.toLp f (memLp_top_of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x))

@[simp]
theorem coeFn_boundedMeasurableToLpTop (f : Ω → ℝ) (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    boundedMeasurableToLpTop μ f hf hC =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

theorem norm_boundedMeasurableToLpTop_le (f : Ω → ℝ) (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hfC : ∀ x, |f x| ≤ C) :
    ‖boundedMeasurableToLpTop μ f hf hfC‖ ≤ C := by
  rw [boundedMeasurableToLpTop, Lp.norm_toLp, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC
    (eLpNormEssSup_le_of_ae_bound
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfC x))

/-- The bilinear pairing `∫ x, (A f) x * g x ∂μ` of `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ` on bounded
measurable functions `f, g : Ω → ℝ`. -/
noncomputable def operatorBilin (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) (f g : Ω → ℝ)
    (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf) : ℝ :=
  ∫ x, (A (boundedMeasurableToLpTop μ f hf hfC)) x * g x ∂μ

theorem operatorBilin_def (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) (f g : Ω → ℝ)
    (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf) :
    operatorBilin A f g hf hfC =
      ∫ x, (A (boundedMeasurableToLpTop μ f hf hfC)) x * g x ∂μ :=
  rfl

theorem integrable_operatorBilin (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) (f g : Ω → ℝ)
    (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hgC : ∀ x, |g x| ≤ Cg) :
    Integrable (fun x ↦ (A (boundedMeasurableToLpTop μ f hf hfC)) x * g x) μ := by
  have h1 : Integrable (A (boundedMeasurableToLpTop μ f hf hfC)) μ := L1.integrable_coeFn _
  have h2 := h1.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs] using hgC x)
  exact h2.congr (ae_of_all _ fun x ↦ mul_comm _ _)

theorem abs_operatorBilin_le (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) (f g : Ω → ℝ)
    (hf : Measurable f) {Cf : ℝ} (hCf : 0 ≤ Cf) (hfC : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hCg : 0 ≤ Cg) (hgC : ∀ x, |g x| ≤ Cg) :
    |operatorBilin A f g hf hfC| ≤ ‖A‖ * Cf * Cg := by
  have hint := integrable_operatorBilin A f g hf hfC hg hgC
  rw [operatorBilin, ← Real.norm_eq_abs]
  calc ‖∫ x, (A (boundedMeasurableToLpTop μ f hf hfC)) x * g x ∂μ‖
      ≤ ∫ x, ‖(A (boundedMeasurableToLpTop μ f hf hfC)) x * g x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, Cg * ‖(A (boundedMeasurableToLpTop μ f hf hfC)) x‖ ∂μ := by
        refine integral_mono hint.norm ((L1.integrable_coeFn _).norm.const_mul Cg) fun x ↦ ?_
        rw [norm_mul, Real.norm_eq_abs (g x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hgC x) (norm_nonneg _)
    _ = Cg * ‖A (boundedMeasurableToLpTop μ f hf hfC)‖ := by
        rw [integral_const_mul, L1.norm_eq_integral_norm]
    _ ≤ Cg * (‖A‖ * ‖boundedMeasurableToLpTop μ f hf hfC‖) := by
        gcongr
        exact A.le_opNorm _
    _ ≤ Cg * (‖A‖ * Cf) := by
        gcongr
        exact norm_boundedMeasurableToLpTop_le f hf hCf hfC
    _ = ‖A‖ * Cf * Cg := by ring

theorem operatorBilin_congr_ae (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) {f f' g g' : Ω → ℝ}
    (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf)
    (hf' : Measurable f') {Cf' : ℝ} (hf'C : ∀ x, |f' x| ≤ Cf')
    (hff' : f =ᵐ[μ] f') (hgg' : g =ᵐ[μ] g') :
    operatorBilin A f g hf hfC = operatorBilin A f' g' hf' hf'C := by
  have htop : boundedMeasurableToLpTop μ f hf hfC = boundedMeasurableToLpTop μ f' hf' hf'C := by
    refine Lp.ext ?_
    filter_upwards [coeFn_boundedMeasurableToLpTop f hf hfC,
      coeFn_boundedMeasurableToLpTop f' hf' hf'C, hff'] with x h1 h2 h3
    rw [h1, h2, h3]
  rw [operatorBilin, operatorBilin, htop]
  exact integral_congr_ae (hgg'.mono fun x hx ↦ by dsimp only; rw [hx])

omit [MeasurableSpace Ω] in
/-- Any `±1`-valued function is bounded in absolute value by `1`. -/
theorem abs_le_one_of_pm_one {f : Ω → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (x : Ω) :
    |f x| ≤ 1 := by
  rcases hf x with h | h <;> simp [h]

/-- The classical `±1` value of a bounded linear operator `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ`:
`sup { ∫ x, (A f) x * g x ∂μ | f, g : Ω → {±1} measurable }`. -/
noncomputable def operatorVal (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) : ℝ :=
  sSup { r : ℝ | ∃ (f g : Ω → ℝ) (hf : Measurable f) (_hg : Measurable g)
    (hf1 : ∀ x, f x = 1 ∨ f x = -1) (_hg1 : ∀ x, g x = 1 ∨ g x = -1),
    operatorBilin A f g hf (abs_le_one_of_pm_one hf1) = r }

theorem operatorVal_set_nonempty (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) :
    { r : ℝ | ∃ (f g : Ω → ℝ) (hf : Measurable f) (_hg : Measurable g)
      (hf1 : ∀ x, f x = 1 ∨ f x = -1) (_hg1 : ∀ x, g x = 1 ∨ g x = -1),
      operatorBilin A f g hf (abs_le_one_of_pm_one hf1) = r }.Nonempty :=
  ⟨_, fun _ ↦ 1, fun _ ↦ 1, measurable_const, measurable_const,
    fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, rfl⟩

private theorem bddAbove_operatorVal_set (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) :
    BddAbove { r : ℝ | ∃ (f g : Ω → ℝ) (hf : Measurable f) (_hg : Measurable g)
      (hf1 : ∀ x, f x = 1 ∨ f x = -1) (_hg1 : ∀ x, g x = 1 ∨ g x = -1),
      operatorBilin A f g hf (abs_le_one_of_pm_one hf1) = r } := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨f, g, hf, hg, hf1, hg1, rfl⟩
  have h1 := abs_operatorBilin_le A f g hf zero_le_one (abs_le_one_of_pm_one hf1)
    hg zero_le_one (abs_le_one_of_pm_one hg1)
  simpa using (le_abs_self _).trans h1

/-- Every measurable `±1` pair achieves at most `operatorVal A`. -/
theorem operatorBilin_le_operatorVal (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, f x = 1 ∨ f x = -1) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    operatorBilin A f g hf (abs_le_one_of_pm_one hf1) ≤ operatorVal A :=
  le_csSup (bddAbove_operatorVal_set A) ⟨f, g, hf, hg, hf1, hg1, rfl⟩

/-- `operatorVal A` is always nonnegative. -/
theorem operatorVal_nonneg (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) : 0 ≤ operatorVal A := by
  have hpos := operatorBilin_le_operatorVal A measurable_const measurable_const
    (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
  have hneg := operatorBilin_le_operatorVal A measurable_const measurable_const
    (fun _ ↦ Or.inr rfl) (fun _ ↦ Or.inl rfl)
  have h1 : ∀ x : Ω, |(-1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have h2 : ∀ x : Ω, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hsum : boundedMeasurableToLpTop μ (fun _ : Ω ↦ (-1 : ℝ)) measurable_const h1 =
      -boundedMeasurableToLpTop μ (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_boundedMeasurableToLpTop (fun _ : Ω ↦ (-1 : ℝ)) measurable_const h1,
      Lp.coeFn_neg (boundedMeasurableToLpTop μ (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2),
      coeFn_boundedMeasurableToLpTop (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2] with x ha hb hc
    rw [ha, hb, Pi.neg_apply, hc]
  have hopp : operatorBilin A (fun _ ↦ -1) (fun _ ↦ 1) measurable_const h1 =
      -operatorBilin A (fun _ ↦ 1) (fun _ ↦ 1) measurable_const h2 := by
    simp only [operatorBilin, hsum, map_neg]
    have hcoe : (-(A (boundedMeasurableToLpTop μ (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2)) :
        Lp ℝ 1 μ) =ᵐ[μ]
        fun x ↦ -(A (boundedMeasurableToLpTop μ (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2)) x :=
      Lp.coeFn_neg _
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    change (-(A (boundedMeasurableToLpTop μ (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2)) :
      Lp ℝ 1 μ) x * 1 =
      -((A (boundedMeasurableToLpTop μ (fun _ : Ω ↦ (1 : ℝ)) measurable_const h2)) x * 1)
    rw [hx, neg_mul]
  linarith

omit [MeasurableSpace Ω] in
/-- Every coordinate of a unit-ball vector with respect to an orthonormal family is bounded in
absolute value by `1`. -/
theorem abs_inner_orthonormal_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b)
    {f : Ω → H} (hf1 : ∀ x, ‖f x‖ ≤ 1) (i : ι) (x : Ω) :
    |⟪b i, f x⟫| ≤ 1 :=
  (abs_real_inner_le_norm (b i) (f x)).trans
    ((mul_le_mul (hb.norm_eq_one i).le (hf1 x) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))

/-- Finite-dimensional Hilbert-space approximation bound: for any finite family of coordinates in a
real Hilbert space `H`, the coordinatewise bilinear sum on unit-ball maps `u, v : Ω → H` with
measurable coordinates is bounded by `Real.grothendieckConstant * operatorVal A`. -/
private theorem sum_operatorBilin_le_grothendieckConstant_mul_operatorVal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b) (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ)
    (s : Finset ι) {u v : Ω → H} (hu1 : ∀ x, ‖u x‖ ≤ 1) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (huMeas : ∀ i, Measurable fun x ↦ ⟪b i, u x⟫)
    (hvMeas : ∀ i, Measurable fun x ↦ ⟪b i, v x⟫) :
    ∑ i ∈ s, operatorBilin A (fun x ↦ ⟪b i, u x⟫) (fun x ↦ ⟪b i, v x⟫)
      (huMeas i) (abs_inner_orthonormal_le_one hb hu1 i) ≤
      Real.grothendieckConstant * operatorVal A := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp only [Finset.sum_empty]
    exact mul_nonneg (zero_le_one.trans Real.one_le_grothendieckConstant) (operatorVal_nonneg A)
  let d := s.card
  have hd : 0 < d := Finset.card_pos.mpr hs_ne
  let e : Fin d ≃ s := s.equivFin.symm
  let U : Ω → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 fun j ↦ ⟪b (e j), u x⟫
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 fun j ↦ ⟪b (e j), v x⟫
  have hU1 : ∀ x, ‖U x‖ ≤ 1 := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.2 ?_
    have hsum : ∑ j : Fin d, ‖U x j‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, u x⟫‖ ^ 2 := by
      rw [← Finset.sum_coe_sort s]
      exact Fintype.sum_equiv e _ (fun i : s ↦ ‖⟪b i.val, u x⟫‖ ^ 2) (fun _ ↦ rfl)
    rw [hsum]
    exact (hb.sum_inner_products_le (u x)).trans
      ((sq_le_one_iff₀ (norm_nonneg _)).2 (hu1 x))
  have hV1 : ∀ x, ‖V x‖ ≤ 1 := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.2 ?_
    have hsum : ∑ j : Fin d, ‖V x j‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, v x⟫‖ ^ 2 := by
      rw [← Finset.sum_coe_sort s]
      exact Fintype.sum_equiv e _ (fun i : s ↦ ‖⟪b i.val, v x⟫‖ ^ 2) (fun _ ↦ rfl)
    rw [hsum]
    exact (hb.sum_inner_products_le (v x)).trans
      ((sq_le_one_iff₀ (norm_nonneg _)).2 (hv1 x))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * (d : ℝ) * (‖A‖ + 1))
  have hδ : 0 < δ := by positivity
  have htb : TotallyBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).totallyBounded
  obtain ⟨tu, htu_fin, htu_cov⟩ := (Metric.totallyBounded_iff.1 htb) δ hδ
  obtain ⟨tv, htv_fin, htv_cov⟩ := (Metric.totallyBounded_iff.1 htb) δ hδ
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ if ‖w‖ ≤ 1 then w else (‖w‖⁻¹) • w
  have hproj_norm : ∀ w, ‖proj w‖ ≤ 1 := fun w ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · simp [proj, hw]
    · have hw0 : 0 < ‖w‖ := lt_trans zero_lt_one (not_le.1 hw)
      simp [proj, hw, norm_smul_of_nonneg (inv_nonneg.2 hw0.le), inv_mul_cancel₀ hw0.ne']
  have hproj_dist : ∀ u w, ‖u‖ ≤ 1 → dist u (proj w) ≤ dist u w := fun u w hu ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · simp [proj, hw]
    · have hr : 1 < ‖w‖ := not_le.1 hw
      have hr0 : 0 < ‖w‖ := lt_trans zero_lt_one hr
      simp only [proj, hw, ↓reduceIte, dist_eq_norm]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
        norm_smul_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_cancel₀ hr0.ne', one_pow,
        real_inner_smul_right]
      have hin : ⟪u, w⟫ ≤ ‖w‖ :=
        (real_inner_le_norm u w).trans ((mul_le_mul_of_nonneg_right hu hr0.le).trans_eq (one_mul _))
      have hdiff : 0 ≤ (‖w‖ - 1) * ((‖w‖ + 1) - 2 * ‖w‖⁻¹ * ⟪u, w⟫) := by
        refine mul_nonneg (sub_nonneg.2 hr.le) (sub_nonneg.2 ?_)
        calc 2 * ‖w‖⁻¹ * ⟪u, w⟫ ≤ 2 * ‖w‖⁻¹ * ‖w‖ :=
              mul_le_mul_of_nonneg_left hin (by positivity)
          _ = 2 := by field_simp
          _ ≤ ‖w‖ + 1 := by linarith
      have hid : ‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 - (‖u‖ ^ 2 - 2 * (‖w‖⁻¹ * ⟪u, w⟫) + 1) =
          (‖w‖ - 1) * ((‖w‖ + 1) - 2 * ‖w‖⁻¹ * ⟪u, w⟫) := by
        field_simp
        ring
      linarith
  let fu := htu_fin.toFinset
  let fv := htv_fin.toFinset
  let m := fu.card
  let r := fv.card
  let eu : Fin m ≃ fu := fu.equivFin.symm
  let ev : Fin r ≃ fv := fv.equivFin.symm
  let cu : Fin m → EuclideanSpace ℝ (Fin d) := fun p ↦ proj (eu p).val
  let cv : Fin r → EuclideanSpace ℝ (Fin d) := fun q ↦ proj (ev q).val
  have hU_ex : ∀ x, ∃ p : Fin m, dist (U x) (cu p) < δ := fun x ↦ by
    have hx : U x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hU1 x
    obtain ⟨w, hw, hwx⟩ := Set.mem_iUnion₂.1 (htu_cov hx)
    refine ⟨eu.symm ⟨w, htu_fin.mem_toFinset.2 hw⟩, ?_⟩
    have hcu : cu (eu.symm ⟨w, htu_fin.mem_toFinset.2 hw⟩) = proj w := by simp [cu]
    rw [hcu]
    exact (hproj_dist (U x) w (hU1 x)).trans_lt (by simpa [Metric.mem_ball] using hwx)
  have hV_ex : ∀ x, ∃ q : Fin r, dist (V x) (cv q) < δ := fun x ↦ by
    have hx : V x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hV1 x
    obtain ⟨w, hw, hwx⟩ := Set.mem_iUnion₂.1 (htv_cov hx)
    refine ⟨ev.symm ⟨w, htv_fin.mem_toFinset.2 hw⟩, ?_⟩
    have hcv : cv (ev.symm ⟨w, htv_fin.mem_toFinset.2 hw⟩) = proj w := by simp [cv]
    rw [hcv]
    exact (hproj_dist (V x) w (hV1 x)).trans_lt (by simpa [Metric.mem_ball] using hwx)
  have hexU : ∀ x, ∃ k : ℕ, ∃ hk : k < m, dist (U x) (cu ⟨k, hk⟩) < δ := fun x ↦ by
    obtain ⟨p, hp⟩ := hU_ex x
    exact ⟨p.val, p.isLt, hp⟩
  have hexV : ∀ x, ∃ k : ℕ, ∃ hk : k < r, dist (V x) (cv ⟨k, hk⟩) < δ := fun x ↦ by
    obtain ⟨q, hq⟩ := hV_ex x
    exact ⟨q.val, q.isLt, hq⟩
  let pu : Ω → Fin m := fun x ↦ ⟨Nat.find (hexU x), (Nat.find_spec (hexU x)).1⟩
  let qv : Ω → Fin r := fun x ↦ ⟨Nat.find (hexV x), (Nat.find_spec (hexV x)).1⟩
  have hpu_dist : ∀ x, dist (U x) (cu (pu x)) < δ := fun x ↦ (Nat.find_spec (hexU x)).2
  have hqv_dist : ∀ x, dist (V x) (cv (qv x)) < δ := fun x ↦ (Nat.find_spec (hexV x)).2
  have hU_meas : Measurable U :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ huMeas (e j))
  have hV_meas : Measurable V :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ hvMeas (e j))
  have hpu_meas : Measurable pu := by
    refine measurable_to_countable' fun p ↦ ?_
    have heq : pu ⁻¹' {p} = {x | dist (U x) (cu p) < δ} ∩
        ⋂ (k : Fin m), if k.val < p.val then {x | ¬ dist (U x) (cu k) < δ} else Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        pu, Fin.ext_iff]
      rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨⟨_, hp⟩, hmin⟩
        refine ⟨hp, fun k ↦ ?_⟩
        by_cases hk : k.val < p.val
        · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq]
          exact fun hkd ↦ hmin k.val hk ⟨k.isLt, hkd⟩
        · simp [hk]
      · rintro ⟨hp, hmin⟩
        refine ⟨⟨p.isLt, hp⟩, fun k hk ⟨hkm, hkd⟩ ↦ ?_⟩
        have h := hmin ⟨k, hkm⟩
        simp only [hk, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h hkd
    rw [heq]
    refine (measurableSet_lt (hU_meas.dist measurable_const) measurable_const).inter ?_
    refine MeasurableSet.iInter fun k ↦ ?_
    by_cases hk : k.val < p.val
    · simp only [hk, ↓reduceIte]
      exact (measurableSet_lt (hU_meas.dist measurable_const) measurable_const).compl
    · simp [hk]
  have hqv_meas : Measurable qv := by
    refine measurable_to_countable' fun q ↦ ?_
    have heq : qv ⁻¹' {q} = {x | dist (V x) (cv q) < δ} ∩
        ⋂ (k : Fin r), if k.val < q.val then {x | ¬ dist (V x) (cv k) < δ} else Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        qv, Fin.ext_iff]
      rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨⟨_, hq⟩, hmin⟩
        refine ⟨hq, fun k ↦ ?_⟩
        by_cases hk : k.val < q.val
        · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq]
          exact fun hkd ↦ hmin k.val hk ⟨k.isLt, hkd⟩
        · simp [hk]
      · rintro ⟨hq, hmin⟩
        refine ⟨⟨q.isLt, hq⟩, fun k hk ⟨hkr, hkd⟩ ↦ ?_⟩
        have h := hmin ⟨k, hkr⟩
        simp only [hk, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h hkd
    rw [heq]
    refine (measurableSet_lt (hV_meas.dist measurable_const) measurable_const).inter ?_
    refine MeasurableSet.iInter fun k ↦ ?_
    by_cases hk : k.val < q.val
    · simp only [hk, ↓reduceIte]
      exact (measurableSet_lt (hV_meas.dist measurable_const) measurable_const).compl
    · simp [hk]
  let Ep : Fin m → Set Ω := fun p ↦ pu ⁻¹' {p}
  let Fq : Fin r → Set Ω := fun q ↦ qv ⁻¹' {q}
  have hEp : ∀ p, MeasurableSet (Ep p) := fun p ↦ hpu_meas (measurableSet_singleton p)
  have hFq : ∀ q, MeasurableSet (Fq q) := fun q ↦ hqv_meas (measurableSet_singleton q)
  let M : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun p q ↦
    ∫ x, (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x * (Fq q).indicator 1 x ∂μ
  have hM_cut : M.cutVal ≤ operatorVal A := by
    refine csSup_le (Matrix.cutVal_set_nonempty M) ?_
    rintro t ⟨σ, τ, hσ, hτ, rfl⟩
    let φ : Ω → ℝ := fun x ↦ ∑ p : Fin m, σ p * (Ep p).indicator 1 x
    let ψ : Ω → ℝ := fun x ↦ ∑ q : Fin r, τ q * (Fq q).indicator 1 x
    have hφ_meas : Measurable φ := Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul (measurable_one.indicator (hEp p))
    have hψ_meas : Measurable ψ := Finset.measurable_sum Finset.univ fun q _ ↦
      measurable_const.mul (measurable_one.indicator (hFq q))
    have hφ_eq : ∀ x, φ x = σ (pu x) := fun x ↦ by
      simp only [φ]
      rw [Finset.sum_eq_single (pu x)]
      · simp [Ep]
      · intro p _ hp
        simp [show x ∉ Ep p from fun h ↦ hp h.symm]
      · simp
    have hψ_eq : ∀ x, ψ x = τ (qv x) := fun x ↦ by
      simp only [ψ]
      rw [Finset.sum_eq_single (qv x)]
      · simp [Fq]
      · intro q _ hq
        simp [show x ∉ Fq q from fun h ↦ hq h.symm]
      · simp
    have hφ1 : ∀ x, φ x = 1 ∨ φ x = -1 := fun x ↦ by rw [hφ_eq]; exact hσ (pu x)
    have hψ1 : ∀ x, ψ x = 1 ∨ ψ x = -1 := fun x ↦ by rw [hψ_eq]; exact hτ (qv x)
    have hφLp : boundedMeasurableToLpTop μ φ hφ_meas (abs_le_one_of_pm_one hφ1) =
        ∑ p : Fin m, σ p • TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_boundedMeasurableToLpTop φ hφ_meas (abs_le_one_of_pm_one hφ1),
        Lp.coeFn_fun_finsetSum Finset.univ
          (fun p : Fin m ↦ σ p • TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)),
        ae_all_iff.2 fun p : Fin m ↦
          Lp.coeFn_smul (σ p) (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)),
        ae_all_iff.2 fun p : Fin m ↦
          TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) (hEp p)] with x h1 h2 h3 h4
      rw [h1, h2]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [h3 p, Pi.smul_apply, smul_eq_mul, h4 p]
    have hsum_eq : ∑ p : Fin m, ∑ q : Fin r, M p q * σ p * τ q =
        operatorBilin A φ ψ hφ_meas (abs_le_one_of_pm_one hφ1) := by
      rw [operatorBilin, hφLp, map_sum]
      simp_rw [map_smul]
      have hcoe :
          (∑ p : Fin m, σ p • A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)) : Lp ℝ 1 μ) =ᵐ[μ]
          fun x ↦ ∑ p : Fin m, σ p * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x := by
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
            (fun p : Fin m ↦ σ p • A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))),
          ae_all_iff.2 fun p : Fin m ↦
            Lp.coeFn_smul (σ p) (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)))] with x h1 h2
        rw [h1]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [h2 p, Pi.smul_apply, smul_eq_mul]
      have hint_pq : ∀ (p : Fin m) (q : Fin r),
          Integrable (fun x ↦ σ p * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
            (τ q * (Fq q).indicator 1 x)) μ := fun p q ↦ by
        have h1 : Integrable (fun x ↦ (Fq q).indicator 1 x *
            (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x) μ :=
          (L1.integrable_coeFn _).bdd_mul (c := 1)
            (measurable_one.indicator (hFq q)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Fq q <;> simp [hx])
        exact (h1.const_mul (σ p * τ q)).congr (ae_of_all _ fun x ↦ by ring)
      have hfactor : ∀ x, (∑ p : Fin m, σ p * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x) *
          ψ x = ∑ p : Fin m, ∑ q : Fin r,
            σ p * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
              (τ q * (Fq q).indicator 1 x) := fun x ↦ by
        simp only [ψ, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      have hae : (fun x ↦
          (∑ p : Fin m, σ p • A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)) : Lp ℝ 1 μ) x * ψ x)
          =ᵐ[μ] fun x ↦ ∑ p : Fin m, ∑ q : Fin r,
            σ p * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
              (τ q * (Fq q).indicator 1 x) :=
        Filter.EventuallyEq.trans (hcoe.mono fun x hx ↦ congrArg (· * ψ x) hx)
          (ae_of_all _ hfactor)
      rw [integral_congr_ae hae]
      rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum _ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hring : (fun x ↦ σ p * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
          (τ q * (Fq q).indicator 1 x)) =
          fun x ↦ (σ p * τ q) * ((A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
            (Fq q).indicator 1 x) := by
        ext x; ring
      rw [hring, integral_const_mul]
      simp only [M, Matrix.of_apply]
      ring
    rw [hsum_eq]
    exact operatorBilin_le_operatorVal A hφ_meas hψ_meas hφ1 hψ1
  let Utilde : Fin d → Ω → ℝ := fun j x ↦ ∑ p : Fin m, cu p j * (Ep p).indicator 1 x
  let Vtilde : Fin d → Ω → ℝ := fun j x ↦ ∑ q : Fin r, cv q j * (Fq q).indicator 1 x
  have hUtilde_meas : ∀ j, Measurable (Utilde j) := fun j ↦
    Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul (measurable_one.indicator (hEp p))
  have hVtilde_meas : ∀ j, Measurable (Vtilde j) := fun j ↦
    Finset.measurable_sum Finset.univ fun q _ ↦
      measurable_const.mul (measurable_one.indicator (hFq q))
  have hUtilde_eq : ∀ j x, Utilde j x = cu (pu x) j := fun j x ↦ by
    simp only [Utilde]
    rw [Finset.sum_eq_single (pu x)]
    · simp [Ep]
    · intro p _ hp; simp [show x ∉ Ep p from fun h ↦ hp h.symm]
    · simp
  have hVtilde_eq : ∀ j x, Vtilde j x = cv (qv x) j := fun j x ↦ by
    simp only [Vtilde]
    rw [Finset.sum_eq_single (qv x)]
    · simp [Fq]
    · intro q _ hq; simp [show x ∉ Fq q from fun h ↦ hq h.symm]
    · simp
  have hUtilde_bdd : ∀ j x, |Utilde j x| ≤ 1 := fun j x ↦ by
    rw [hUtilde_eq]
    exact (PiLp.norm_apply_le (cu (pu x)) j).trans (hproj_norm (eu (pu x)).val)
  have hVtilde_bdd : ∀ j x, |Vtilde j x| ≤ 1 := fun j x ↦ by
    rw [hVtilde_eq]
    exact (PiLp.norm_apply_le (cv (qv x)) j).trans (hproj_norm (ev (qv x)).val)
  have hU_diff : ∀ j x, |U x j - Utilde j x| ≤ δ := fun j x ↦ by
    rw [hUtilde_eq]
    have h1 : |U x j - cu (pu x) j| = ‖(U x - cu (pu x)) j‖ := by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact h1 ▸ (PiLp.norm_apply_le (U x - cu (pu x)) j).trans (hpu_dist x).le
  have hV_diff : ∀ j x, |V x j - Vtilde j x| ≤ δ := fun j x ↦ by
    rw [hVtilde_eq]
    have h1 : |V x j - cv (qv x) j| = ‖(V x - cv (qv x)) j‖ := by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact h1 ▸ (PiLp.norm_apply_le (V x - cv (qv x)) j).trans (hqv_dist x).le
  have hmatrix_eq : ∑ j : Fin d, operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j)
      (hUtilde_bdd j) = ∑ p : Fin m, ∑ q : Fin r, M p q * ⟪cu p, cv q⟫ := by
    have hterm : ∀ j : Fin d,
        operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j) =
        ∑ p : Fin m, ∑ q : Fin r, M p q * (cu p j * cv q j) := by
      intro j
      have hLp : boundedMeasurableToLpTop μ (Utilde j) (hUtilde_meas j) (hUtilde_bdd j) =
          ∑ p : Fin m, cu p j • TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p) := by
        refine Lp.ext ?_
        filter_upwards [coeFn_boundedMeasurableToLpTop (Utilde j) (hUtilde_meas j) (hUtilde_bdd j),
          Lp.coeFn_fun_finsetSum Finset.univ
            (fun p : Fin m ↦ cu p j • TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)),
          ae_all_iff.2 fun p : Fin m ↦
            Lp.coeFn_smul (cu p j) (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)),
          ae_all_iff.2 fun p : Fin m ↦
            TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) (hEp p)] with x h1 h2 h3 h4
        rw [h1, h2]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [h3 p, Pi.smul_apply, smul_eq_mul, h4 p]
      rw [operatorBilin, hLp, map_sum]
      simp_rw [map_smul]
      have hcoe :
          (∑ p : Fin m, cu p j • A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)) : Lp ℝ 1 μ) =ᵐ[μ]
          fun x ↦ ∑ p : Fin m, cu p j * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x := by
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
            (fun p : Fin m ↦ cu p j • A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))),
          ae_all_iff.2 fun p : Fin m ↦
            Lp.coeFn_smul (cu p j) (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)))] with x h1 h2
        rw [h1]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [h2 p, Pi.smul_apply, smul_eq_mul]
      have hint_pq : ∀ (p : Fin m) (q : Fin r),
          Integrable (fun x ↦ cu p j * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
            (cv q j * (Fq q).indicator 1 x)) μ := fun p q ↦ by
        have h1 : Integrable (fun x ↦ (Fq q).indicator 1 x *
            (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x) μ :=
          (L1.integrable_coeFn _).bdd_mul (c := 1)
            (measurable_one.indicator (hFq q)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Fq q <;> simp [hx])
        exact (h1.const_mul (cu p j * cv q j)).congr (ae_of_all _ fun x ↦ by ring)
      have hfactor : ∀ x,
          (∑ p : Fin m, cu p j * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x) *
          Vtilde j x = ∑ p : Fin m, ∑ q : Fin r,
            cu p j * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
              (cv q j * (Fq q).indicator 1 x) := fun x ↦ by
        simp only [Vtilde, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      have hae : (fun x ↦
          (∑ p : Fin m, cu p j • A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p)) : Lp ℝ 1 μ) x *
            Vtilde j x) =ᵐ[μ] fun x ↦ ∑ p : Fin m, ∑ q : Fin r,
            cu p j * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
              (cv q j * (Fq q).indicator 1 x) :=
        Filter.EventuallyEq.trans (hcoe.mono fun x hx ↦ congrArg (· * Vtilde j x) hx)
          (ae_of_all _ hfactor)
      rw [integral_congr_ae hae]
      rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum _ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hring : (fun x ↦ cu p j * (A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
          (cv q j * (Fq q).indicator 1 x)) =
          fun x ↦ (cu p j * cv q j) * ((A (TauCeti.linftyIndicator μ ℝ (Ep p) (hEp p))) x *
            (Fq q).indicator 1 x) := by
        ext x; ring
      rw [hring, integral_const_mul]
      simp only [M, Matrix.of_apply]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    exact congrArg (M p q * ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have hmatrix_bound : ∑ p : Fin m, ∑ q : Fin r, M p q * ⟪cu p, cv q⟫ ≤
      Real.grothendieckConstant * operatorVal A := by
    let padU : Fin m → EuclideanSpace ℝ (Fin (d + 2)) := fun p ↦ WithLp.toLp 2 fun k : Fin (d + 2) ↦
      if hk : k.val < d then cu p ⟨k.val, hk⟩
      else if k.val = d then √(1 - ‖cu p‖ ^ 2)
      else 0
    let padV : Fin r → EuclideanSpace ℝ (Fin (d + 2)) := fun q ↦ WithLp.toLp 2 fun k : Fin (d + 2) ↦
      if hk : k.val < d then cv q ⟨k.val, hk⟩
      else if k.val = d + 1 then √(1 - ‖cv q‖ ^ 2)
      else 0
    have hsplit : ∀ f : Fin (d + 2) → ℝ,
        ∑ k : Fin (d + 2), f k = (∑ k : Fin d, f k.castSucc.castSucc) +
          f ⟨d, by omega⟩ + f ⟨d + 1, by omega⟩ := fun f ↦ by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    have hcu_norm : ∀ p, ‖cu p‖ ≤ 1 := fun p ↦ hproj_norm (eu p).val
    have hcv_norm : ∀ q, ‖cv q‖ ≤ 1 := fun q ↦ hproj_norm (ev q).val
    have hpadU : ∀ p, ‖padU p‖ = 1 := fun p ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ k : Fin (d + 2), ‖padU p k‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs]
        rw [hsplit]
        have h0 : ∑ k : Fin d, (padU p k.castSucc.castSucc) ^ 2 = ‖cu p‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [padU, k.isLt]
        have hk1 : (padU p ⟨d, by omega⟩) ^ 2 = 1 - ‖cu p‖ ^ 2 := by
          simp only [padU, Nat.lt_irrefl, ↓reduceDIte]
          exact Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (hcu_norm p)))
        have hk2 : (padU p ⟨d + 1, by omega⟩) ^ 2 = 0 := by
          simp [padU, show ¬(d + 1 < d) by omega]
        rw [h0, hk1, hk2]
        ring
      rw [hsq, Real.sqrt_one]
    have hpadV : ∀ q, ‖padV q‖ = 1 := fun q ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ k : Fin (d + 2), ‖padV q k‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs]
        rw [hsplit]
        have h0 : ∑ k : Fin d, (padV q k.castSucc.castSucc) ^ 2 = ‖cv q‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [padV, k.isLt]
        have hk1 : (padV q ⟨d, by omega⟩) ^ 2 = 0 := by
          simp [padV]
        have hk2 : (padV q ⟨d + 1, by omega⟩) ^ 2 = 1 - ‖cv q‖ ^ 2 := by
          simp only [padV, show ¬(d + 1 < d) by omega, ↓reduceDIte]
          exact Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (hcv_norm q)))
        rw [h0, hk1, hk2]
        ring
      rw [hsq, Real.sqrt_one]
    have hinner : ∀ p q, ⟪padU p, padV q⟫ = ⟪cu p, cv q⟫ := fun p q ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsplit]
      have h0 : ∑ k : Fin d, padV q k.castSucc.castSucc * padU p k.castSucc.castSucc =
          ∑ k : Fin d, cv q k * cu p k :=
        Finset.sum_congr rfl fun k _ ↦ by simp [padU, padV, k.isLt]
      have hk1 : padV q ⟨d, by omega⟩ * padU p ⟨d, by omega⟩ = 0 := by
        simp [padV]
      have hk2 : padV q ⟨d + 1, by omega⟩ * padU p ⟨d + 1, by omega⟩ = 0 := by
        simp [padU, show ¬(d + 1 < d) by omega]
      rw [h0, hk1, hk2, add_zero, add_zero]
    have hsdp : ∑ p : Fin m, ∑ q : Fin r, M p q * ⟪cu p, cv q⟫ ≤ M.sdpVal := by
      have hsum : ∑ p : Fin m, ∑ q : Fin r, M p q * ⟪cu p, cv q⟫ =
          ∑ p : Fin m, ∑ q : Fin r, M p q * ⟪padU p, padV q⟫ :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hinner p q]
      rw [hsum]
      exact le_csSup (Matrix.bddAbove_sdpVal_set M) ⟨d + 2, padU, padV, hpadU, hpadV, rfl⟩
    exact hsdp.trans ((Real.rect_matrix_sdpVal_le_grothendieckConstant_mul_cutVal M).trans
      (mul_le_mul_of_nonneg_left hM_cut (zero_le_one.trans Real.one_le_grothendieckConstant)))
  have herr : ∀ j : Fin d,
      operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j) (huMeas (e j))
        (abs_inner_orthonormal_le_one hb hu1 (e j)) -
      operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j) ≤
      2 * (‖A‖ + 1) * δ := by
    intro j
    have hUj_meas : Measurable fun x ↦ U x j := huMeas (e j)
    have hVj_meas : Measurable fun x ↦ V x j := hvMeas (e j)
    have hUj_bdd : ∀ x, |U x j| ≤ 1 := abs_inner_orthonormal_le_one hb hu1 (e j)
    have hVj_bdd : ∀ x, |V x j| ≤ 1 := abs_inner_orthonormal_le_one hb hv1 (e j)
    have hsubLp : boundedMeasurableToLpTop μ (fun x ↦ U x j) hUj_meas hUj_bdd -
        boundedMeasurableToLpTop μ (Utilde j) (hUtilde_meas j) (hUtilde_bdd j) =
        boundedMeasurableToLpTop μ (fun x ↦ U x j - Utilde j x)
          (hUj_meas.sub (hUtilde_meas j)) (hU_diff j) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub
          (boundedMeasurableToLpTop μ (fun x ↦ U x j) hUj_meas hUj_bdd)
          (boundedMeasurableToLpTop μ (Utilde j) (hUtilde_meas j) (hUtilde_bdd j)),
        coeFn_boundedMeasurableToLpTop (fun x ↦ U x j) hUj_meas hUj_bdd,
        coeFn_boundedMeasurableToLpTop (Utilde j) (hUtilde_meas j) (hUtilde_bdd j),
        coeFn_boundedMeasurableToLpTop (fun x ↦ U x j - Utilde j x)
          (hUj_meas.sub (hUtilde_meas j)) (hU_diff j)] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    have h1 : |operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j) hUj_meas hUj_bdd -
        operatorBilin A (Utilde j) (fun x ↦ V x j) (hUtilde_meas j) (hUtilde_bdd j)| ≤
        ‖A‖ * δ * 1 := by
      have heq : operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j) hUj_meas hUj_bdd -
          operatorBilin A (Utilde j) (fun x ↦ V x j) (hUtilde_meas j) (hUtilde_bdd j) =
          operatorBilin A (fun x ↦ U x j - Utilde j x) (fun x ↦ V x j)
            (hUj_meas.sub (hUtilde_meas j)) (hU_diff j) := by
        simp only [operatorBilin, ← hsubLp, map_sub]
        have hcoe : ((A (boundedMeasurableToLpTop μ (fun x ↦ U x j) hUj_meas hUj_bdd) -
            A (boundedMeasurableToLpTop μ (Utilde j) (hUtilde_meas j) (hUtilde_bdd j)) : Lp ℝ 1 μ) :
            Ω → ℝ) =ᵐ[μ] fun x ↦
            (A (boundedMeasurableToLpTop μ (fun x ↦ U x j) hUj_meas hUj_bdd)) x -
            (A (boundedMeasurableToLpTop μ (Utilde j) (hUtilde_meas j) (hUtilde_bdd j))) x :=
          Lp.coeFn_sub _ _
        have hint1 := integrable_operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j)
          hUj_meas hUj_bdd hVj_meas hVj_bdd
        have hint2 := integrable_operatorBilin A (Utilde j) (fun x ↦ V x j)
          (hUtilde_meas j) (hUtilde_bdd j) hVj_meas hVj_bdd
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae ?_
        filter_upwards [hcoe] with x hx
        rw [hx, sub_mul]
      rw [heq]
      exact abs_operatorBilin_le A (fun x ↦ U x j - Utilde j x) (fun x ↦ V x j)
        (hUj_meas.sub (hUtilde_meas j)) hδ.le (hU_diff j) hVj_meas zero_le_one hVj_bdd
    have h2 : |operatorBilin A (Utilde j) (fun x ↦ V x j) (hUtilde_meas j) (hUtilde_bdd j) -
        operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j)| ≤
        ‖A‖ * 1 * δ := by
      have heq : operatorBilin A (Utilde j) (fun x ↦ V x j) (hUtilde_meas j) (hUtilde_bdd j) -
          operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j) =
          operatorBilin A (Utilde j) (fun x ↦ V x j - Vtilde j x)
            (hUtilde_meas j) (hUtilde_bdd j) := by
        simp only [operatorBilin]
        have hint1 := integrable_operatorBilin A (Utilde j) (fun x ↦ V x j)
          (hUtilde_meas j) (hUtilde_bdd j) hVj_meas hVj_bdd
        have hint2 := integrable_operatorBilin A (Utilde j) (Vtilde j)
          (hUtilde_meas j) (hUtilde_bdd j) (hVtilde_meas j) (hVtilde_bdd j)
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [heq]
      exact abs_operatorBilin_le A (Utilde j) (fun x ↦ V x j - Vtilde j x)
        (hUtilde_meas j) zero_le_one (hUtilde_bdd j)
        (hVj_meas.sub (hVtilde_meas j)) hδ.le (hV_diff j)
    have htri := (le_abs_self _).trans (abs_sub_le
      (operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j) hUj_meas hUj_bdd)
      (operatorBilin A (Utilde j) (fun x ↦ V x j) (hUtilde_meas j) (hUtilde_bdd j))
      (operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j)))
    nlinarith [norm_nonneg A, hδ]
  have hsum_orig :
      ∑ i ∈ s, operatorBilin A (fun x ↦ ⟪b i, u x⟫) (fun x ↦ ⟪b i, v x⟫)
        (huMeas i) (abs_inner_orthonormal_le_one hb hu1 i) =
      ∑ j : Fin d, operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j)
        (huMeas (e j)) (abs_inner_orthonormal_le_one hb hu1 (e j)) := by
    rw [← Finset.sum_coe_sort s]
    exact (Fintype.sum_equiv e _ (fun i : s ↦ operatorBilin A (fun x ↦ ⟪b i.val, u x⟫)
      (fun x ↦ ⟪b i.val, v x⟫) (huMeas i.val) (abs_inner_orthonormal_le_one hb hu1 i.val)) fun j ↦
      operatorBilin_congr_ae A (huMeas (e j)) (abs_inner_orthonormal_le_one hb hu1 (e j))
        (huMeas (e j)) (abs_inner_orthonormal_le_one hb hu1 (e j))
        (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)).symm
  rw [hsum_orig]
  calc ∑ j : Fin d, operatorBilin A (fun x ↦ U x j) (fun x ↦ V x j)
          (huMeas (e j)) (abs_inner_orthonormal_le_one hb hu1 (e j))
      ≤ ∑ j : Fin d, (operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j) +
          2 * (‖A‖ + 1) * δ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        linarith [herr j]
    _ = (∑ j : Fin d, operatorBilin A (Utilde j) (Vtilde j) (hUtilde_meas j) (hUtilde_bdd j)) +
          (d : ℝ) * (2 * (‖A‖ + 1) * δ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ Real.grothendieckConstant * operatorVal A + ε := by
        have hδeq : (d : ℝ) * (2 * (‖A‖ + 1) * δ) = ε := by
          simp only [δ]
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
          have hA0 : ‖A‖ + 1 ≠ 0 := by positivity
          field_simp
        rw [hmatrix_eq, hδeq]
        linarith

/-- Coordinate projection `x ↦ ⟪v, f x⟫` of a measurable Hilbert-space-valued function into a
Borel space is measurable. -/
theorem measurable_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] (v : H)
    {f : Ω → H} (hf : Measurable f) :
    Measurable fun x ↦ ⟪v, f x⟫ :=
  (Continuous.inner continuous_const continuous_id).measurable.comp hf

/-- For any real Hilbert space `H` with Hilbert basis `b : HilbertBasis ι ℝ H` and measurable
unit-ball maps `f, g : Ω → H`, the coordinatewise bilinear series
`∑' i : ι, operatorBilin A (fun x ↦ ⟪b i, f x⟫) (fun x ↦ ⟪b i, g x⟫)` is summable and
bounded by `Real.grothendieckConstant * operatorVal A`. -/
theorem summable_and_tsum_operatorBilin_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} (b : HilbertBasis ι ℝ H) (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ)
    {f g : Ω → H} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    Summable (fun i ↦ operatorBilin A (fun x ↦ ⟪b i, f x⟫) (fun x ↦ ⟪b i, g x⟫)
      (measurable_inner_const (b i) hf)
      (abs_inner_orthonormal_le_one b.orthonormal hf1 i)) ∧
      ∑' i, operatorBilin A (fun x ↦ ⟪b i, f x⟫) (fun x ↦ ⟪b i, g x⟫)
        (measurable_inner_const (b i) hf)
        (abs_inner_orthonormal_le_one b.orthonormal hf1 i) ≤
        Real.grothendieckConstant * operatorVal A := by
  classical
  let fCoord : ι → Ω → ℝ := fun i x ↦ ⟪b i, f x⟫
  let gCoord : ι → Ω → ℝ := fun i x ↦ ⟪b i, g x⟫
  have hfMeas : ∀ i, Measurable (fCoord i) := fun i ↦ measurable_inner_const (b i) hf
  have hgMeas : ∀ i, Measurable (gCoord i) := fun i ↦ measurable_inner_const (b i) hg
  have hfBdd : ∀ i x, |fCoord i x| ≤ 1 := fun i x ↦
    abs_inner_orthonormal_le_one b.orthonormal hf1 i x
  let term : ι → ℝ := fun i ↦ operatorBilin A (fCoord i) (gCoord i) (hfMeas i) (hfBdd i)
  have habs_sum : ∀ s : Finset ι,
      ∑ i ∈ s, |term i| ≤ Real.grothendieckConstant * operatorVal A := by
    intro s
    let v : Ω → H := fun x ↦ g x -
      ∑ i ∈ s, (if term i < 0 then (2 * ⟪b i, g x⟫) else 0) • b i
    have hv_coord : ∀ i x, ⟪b i, v x⟫ =
        if i ∈ s ∧ term i < 0 then -⟪b i, g x⟫ else ⟪b i, g x⟫ := by
      intro i x
      simp only [v, inner_sub_right, inner_sum, real_inner_smul_right]
      have hsum : ∑ j ∈ s, (if term j < 0 then 2 * ⟪b j, g x⟫ else 0) * ⟪b i, b j⟫ =
          if i ∈ s ∧ term i < 0 then 2 * ⟪b i, g x⟫ else 0 := by
        by_cases his : i ∈ s
        · rw [Finset.sum_eq_single i]
          · simp [b.orthonormal.norm_eq_one i, his]
          · intro j _ hji
            simp [b.orthonormal.inner_eq_zero hji.symm]
          · intro hni; exact absurd his hni
        · have hzero : ∀ j ∈ s, (if term j < 0 then 2 * ⟪b j, g x⟫ else 0) * ⟪b i, b j⟫ = 0 := by
            intro j hj
            have hij : i ≠ j := fun h ↦ his (h ▸ hj)
            simp [b.orthonormal.inner_eq_zero hij]
          rw [Finset.sum_eq_zero hzero]
          simp [his]
      rw [hsum]
      split_ifs <;> ring
    have hvMeas : ∀ i, Measurable fun x ↦ ⟪b i, v x⟫ := fun i ↦ by
      simp_rw [hv_coord]
      by_cases hi : i ∈ s ∧ term i < 0
      · simp only [hi]
        exact (hgMeas i).neg
      · simp only [hi]
        exact hgMeas i
    have hv1 : ∀ x, ‖v x‖ ≤ 1 := fun x ↦ by
      have hsq : ‖v x‖ ^ 2 = ‖g x‖ ^ 2 := by
        let w : H := ∑ i ∈ s, (if term i < 0 then (2 * ⟪b i, g x⟫) else 0) • b i
        change ‖g x - w‖ ^ 2 = ‖g x‖ ^ 2
        rw [norm_sub_sq_real]
        have hgw : ⟪g x, w⟫ = ∑ i ∈ s, if term i < 0 then 2 * ⟪b i, g x⟫ ^ 2 else 0 := by
          simp only [w, inner_sum, real_inner_smul_right]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : term i < 0
          · simp only [hi, ↓reduceIte, real_inner_comm (g x) (b i)]
            ring
          · simp [hi]
        have hww : ‖w‖ ^ 2 = ∑ i ∈ s, if term i < 0 then 4 * ⟪b i, g x⟫ ^ 2 else 0 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
          refine Finset.sum_congr rfl fun i his ↦ ?_
          rw [Finset.sum_eq_single i]
          · by_cases hi : term i < 0
            · simp only [hi, ↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
              ring
            · simp [hi]
          · intro j _ hji
            simp [b.orthonormal.inner_eq_zero hji]
          · intro hni; exact absurd his hni
        rw [hgw, hww]
        have hcancel : -2 * (∑ i ∈ s, if term i < 0 then 2 * ⟪b i, g x⟫ ^ 2 else 0) +
            ∑ i ∈ s, (if term i < 0 then 4 * ⟪b i, g x⟫ ^ 2 else 0) = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : term i < 0
          · simp [hi]; ring
          · simp [hi]
        linarith
      rw [← sq_le_one_iff₀ (norm_nonneg _), hsq]
      exact (sq_le_one_iff₀ (norm_nonneg _)).2 (hg1 x)
    have hbound := sum_operatorBilin_le_grothendieckConstant_mul_operatorVal b.orthonormal A s
      hf1 hv1 hfMeas hvMeas
    have hsum_abs : ∑ i ∈ s, |term i| =
        ∑ i ∈ s, operatorBilin A (fCoord i) (fun x ↦ ⟪b i, v x⟫) (hfMeas i) (hfBdd i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hv_fun : (fun x ↦ ⟪b i, v x⟫) =
          if term i < 0 then fun x ↦ -gCoord i x else gCoord i := by
        ext x
        rw [hv_coord]
        by_cases h : term i < 0 <;> simp [hi, gCoord, h]
      by_cases hneg : term i < 0
      · simp only [hv_fun, hneg, ↓reduceIte]
        rw [abs_of_neg hneg]
        simp only [operatorBilin, mul_neg]
        exact (integral_neg _).symm
      · simp only [hv_fun, hneg, ↓reduceIte]
        exact abs_of_nonneg (not_lt.mp hneg)
    exact hsum_abs ▸ hbound
  have hsumm : Summable term := (summable_of_sum_le (fun _ ↦ abs_nonneg _) habs_sum).of_abs
  refine ⟨hsumm, ?_⟩
  exact hsumm.tsum_le_of_sum_le fun s ↦ (Finset.sum_le_sum fun i _ ↦ le_abs_self (term i)).trans
    (habs_sum s)

/-- The set of achievable Hilbert-space SDP objective values for `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ`. -/
def operatorSdpSet (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) : Set ℝ :=
  { r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
    (ι : Type) (b : HilbertBasis ι ℝ H) (f g : Ω → H)
    (hf : Measurable f) (_hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ = 1) (_hg1 : ∀ x, ‖g x‖ = 1),
    (∑' i : ι, operatorBilin A (fun x ↦ ⟪b i, f x⟫) (fun x ↦ ⟪b i, g x⟫)
      (measurable_inner_const (b i) hf)
      (abs_inner_orthonormal_le_one b.orthonormal (fun x ↦ (hf1 x).le) i)) = r }

/-- The Hilbert-space SDP value of a bounded linear operator `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ`,
defined as the supremum over all real Hilbert spaces `H : Type`, Hilbert bases
`b : HilbertBasis ι ℝ H` (`ι : Type`), and measurable unit-sphere maps `f, g : Ω → H` of
`∑' i : ι, operatorBilin A (fun x ↦ ⟪b i, f x⟫) (fun x ↦ ⟪b i, g x⟫)`. -/
noncomputable def operatorSdp (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) : ℝ :=
  sSup (operatorSdpSet A)

private theorem operatorSdpSet_nonempty (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) :
    (operatorSdpSet A).Nonempty := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ
  let b : HilbertBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := e.toHilbertBasis
  have he : ‖e 0‖ = 1 := e.norm_eq_one 0
  exact ⟨_, EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Fin 1, b,
    fun _ ↦ e 0, fun _ ↦ e 0, measurable_const, measurable_const,
    fun _ ↦ he, fun _ ↦ he, rfl⟩

private theorem bddAbove_operatorSdpSet (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) :
    BddAbove (operatorSdpSet A) := by
  refine ⟨Real.grothendieckConstant * operatorVal A, ?_⟩
  rintro _ ⟨_, _, _, _, _, _, _, b₀, f₀, g₀, hf₀, hg₀, hf₀1, hg₀1, rfl⟩
  exact (summable_and_tsum_operatorBilin_le b₀ A hf₀ hg₀ (fun x ↦ (hf₀1 x).le)
    (fun x ↦ (hg₀1 x).le)).2

/-- Any unit-ball pair `‖f x‖ ≤ 1, ‖g x‖ ≤ 1` in `EuclideanSpace ℝ (Fin d)` achieves at most
`operatorSdp A` (by padding with two orthogonal coordinates to achieve norm `1`). -/
theorem sum_operatorBilin_euclidean_le_operatorSdp (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ)
    (d : ℕ) {f g : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ∑ j : Fin d, operatorBilin A (fun x ↦ f x j) (fun x ↦ g x j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hf)
      (fun x ↦ (PiLp.norm_apply_le (f x) j).trans (hf1 x)) ≤ operatorSdp A := by
  let f' : Ω → EuclideanSpace ℝ (Fin (d + 2)) := fun x ↦ WithLp.toLp 2 fun k : Fin (d + 2) ↦
    if hk : k.val < d then f x ⟨k.val, hk⟩
    else if k.val = d then √(1 - ‖f x‖ ^ 2)
    else 0
  let g' : Ω → EuclideanSpace ℝ (Fin (d + 2)) := fun x ↦ WithLp.toLp 2 fun k : Fin (d + 2) ↦
    if hk : k.val < d then g x ⟨k.val, hk⟩
    else if k.val = d + 1 then √(1 - ‖g x‖ ^ 2)
    else 0
  have hf'_meas : Measurable f' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun k ↦ ?_)
    by_cases hk : k.val < d
    · have hfn : (fun x ↦ f' x k) = fun x ↦ f x ⟨k.val, hk⟩ := funext fun x ↦ by simp [f', hk]
      rw [hfn]
      exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨k.val, hk⟩).continuous.measurable.comp hf
    · by_cases hkd : k.val = d
      · have hfn : (fun x ↦ f' x k) = fun x ↦ √(1 - ‖f x‖ ^ 2) :=
          funext fun x ↦ by simp [f', hkd]
        rw [hfn]
        exact (continuous_const.sub (continuous_norm.pow 2)).sqrt.measurable.comp hf
      · have hfn : (fun x ↦ f' x k) = fun _ ↦ 0 := funext fun x ↦ by simp [f', hk, hkd]
        rw [hfn]
        exact measurable_const
  have hg'_meas : Measurable g' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun k ↦ ?_)
    by_cases hk : k.val < d
    · have hfn : (fun x ↦ g' x k) = fun x ↦ g x ⟨k.val, hk⟩ := funext fun x ↦ by simp [g', hk]
      rw [hfn]
      exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨k.val, hk⟩).continuous.measurable.comp hg
    · by_cases hkd : k.val = d + 1
      · have hfn : (fun x ↦ g' x k) = fun x ↦ √(1 - ‖g x‖ ^ 2) :=
          funext fun x ↦ by simp [g', hkd]
        rw [hfn]
        exact (continuous_const.sub (continuous_norm.pow 2)).sqrt.measurable.comp hg
      · have hfn : (fun x ↦ g' x k) = fun _ ↦ 0 := funext fun x ↦ by simp [g', hk, hkd]
        rw [hfn]
        exact measurable_const
  have hsplit : ∀ w : Fin (d + 2) → ℝ,
      ∑ k : Fin (d + 2), w k = (∑ k : Fin d, w k.castSucc.castSucc) +
        w ⟨d, by omega⟩ + w ⟨d + 1, by omega⟩ := fun w ↦ by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  have hf'_norm : ∀ x, ‖f' x‖ = 1 := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin (d + 2), ‖f' x k‖ ^ 2 = 1 := by
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hsplit]
      have h0 : ∑ k : Fin d, (f' x k.castSucc.castSucc) ^ 2 = ‖f x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [f', k.isLt]
      have hk1 : (f' x ⟨d, by omega⟩) ^ 2 = 1 - ‖f x‖ ^ 2 := by
        simp only [f', Nat.lt_irrefl, ↓reduceDIte]
        exact Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (hf1 x)))
      have hk2 : (f' x ⟨d + 1, by omega⟩) ^ 2 = 0 := by
        simp [f', show ¬(d + 1 < d) by omega]
      rw [h0, hk1, hk2]
      ring
    rw [hsq, Real.sqrt_one]
  have hg'_norm : ∀ x, ‖g' x‖ = 1 := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin (d + 2), ‖g' x k‖ ^ 2 = 1 := by
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hsplit]
      have h0 : ∑ k : Fin d, (g' x k.castSucc.castSucc) ^ 2 = ‖g x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [g', k.isLt]
      have hk1 : (g' x ⟨d, by omega⟩) ^ 2 = 0 := by
        simp [g']
      have hk2 : (g' x ⟨d + 1, by omega⟩) ^ 2 = 1 - ‖g x‖ ^ 2 := by
        simp only [g', show ¬(d + 1 < d) by omega, ↓reduceDIte]
        exact Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (hg1 x)))
      rw [h0, hk1, hk2]
      ring
    rw [hsq, Real.sqrt_one]
  let b : HilbertBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
    (EuclideanSpace.basisFun (Fin (d + 2)) ℝ).toHilbertBasis
  have hb_inner : ∀ (k : Fin (d + 2)) (w : EuclideanSpace ℝ (Fin (d + 2))),
      ⟪b k, w⟫ = w k := fun k w ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hb_bdd : ∀ (k : Fin (d + 2)) (x : Ω), |⟪b k, f' x⟫| ≤ 1 :=
    abs_inner_orthonormal_le_one b.orthonormal (fun x ↦ (hf'_norm x).le)
  have hmem := le_csSup (bddAbove_operatorSdpSet A)
    ⟨EuclideanSpace ℝ (Fin (d + 2)), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, Fin (d + 2),
      b, f', g', hf'_meas, hg'_meas, hf'_norm, hg'_norm, rfl⟩
  rw [tsum_fintype, hsplit] at hmem
  have h0 : (∑ k : Fin d, operatorBilin A (fun x ↦ ⟪b k.castSucc.castSucc, f' x⟫)
      (fun x ↦ ⟪b k.castSucc.castSucc, g' x⟫)
      (measurable_inner_const (b k.castSucc.castSucc) hf'_meas)
      (hb_bdd k.castSucc.castSucc)) =
      ∑ j : Fin d, operatorBilin A (fun x ↦ f x j) (fun x ↦ g x j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hf)
        (fun x ↦ (PiLp.norm_apply_le (f x) j).trans (hf1 x)) := by
    refine Finset.sum_congr rfl fun k _ ↦ operatorBilin_congr_ae A _ _ _ _
      (ae_of_all _ fun x ↦ by simp [hb_inner, f', k.isLt])
      (ae_of_all _ fun x ↦ by simp [hb_inner, g', k.isLt])
  have hk1 : operatorBilin A (fun x ↦ ⟪b ⟨d, by omega⟩, f' x⟫)
      (fun x ↦ ⟪b ⟨d, by omega⟩, g' x⟫)
      (measurable_inner_const (b ⟨d, by omega⟩) hf'_meas)
      (hb_bdd ⟨d, by omega⟩) = 0 := by
    have hg0 : (fun x ↦ ⟪b ⟨d, by omega⟩, g' x⟫) =ᵐ[μ] fun _ ↦ 0 :=
      ae_of_all _ fun x ↦ by simp [hb_inner, g']
    rw [operatorBilin_congr_ae A (measurable_inner_const (b ⟨d, by omega⟩) hf'_meas)
      (hb_bdd ⟨d, by omega⟩) (measurable_inner_const (b ⟨d, by omega⟩) hf'_meas)
      (hb_bdd ⟨d, by omega⟩) (ae_of_all _ fun _ ↦ rfl) hg0]
    simp [operatorBilin]
  have hk2 : operatorBilin A (fun x ↦ ⟪b ⟨d + 1, by omega⟩, f' x⟫)
      (fun x ↦ ⟪b ⟨d + 1, by omega⟩, g' x⟫)
      (measurable_inner_const (b ⟨d + 1, by omega⟩) hf'_meas)
      (hb_bdd ⟨d + 1, by omega⟩) = 0 := by
    have hf0 : (fun x ↦ ⟪b ⟨d + 1, by omega⟩, f' x⟫) =ᵐ[μ] fun _ ↦ 0 :=
      ae_of_all _ fun x ↦ by simp [hb_inner, f', show ¬(d + 1 < d) by omega]
    have hz : ∀ x : Ω, |(0 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
    rw [operatorBilin_congr_ae A (measurable_inner_const (b ⟨d + 1, by omega⟩) hf'_meas)
      (hb_bdd ⟨d + 1, by omega⟩) measurable_const hz hf0 (ae_of_all _ fun _ ↦ rfl)]
    have htop0 : boundedMeasurableToLpTop μ (fun _ : Ω ↦ (0 : ℝ)) measurable_const hz = 0 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_boundedMeasurableToLpTop (fun _ : Ω ↦ (0 : ℝ)) measurable_const hz,
        Lp.coeFn_zero ℝ ⊤ μ] with x h1 h2
      rw [h1, h2]
      rfl
    rw [operatorBilin, htop0, map_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    change (0 : Lp ℝ 1 μ) x * _ = 0
    have hx0 : (0 : Lp ℝ 1 μ) x = 0 := hx
    rw [hx0, zero_mul]
  change _ ≤ operatorSdp A at hmem
  linarith

/-- **Operator Grothendieck Inequality**: for every measure space `(Ω, μ)` and every bounded
linear operator `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ`,
`operatorSdp A ≤ Real.grothendieckConstant * operatorVal A`. -/
theorem operatorSdp_le_grothendieckConstant_mul_operatorVal (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) :
    operatorSdp A ≤ Real.grothendieckConstant * operatorVal A :=
  csSup_le (operatorSdpSet_nonempty A)
    fun _ ⟨_, _, _, _, _, _, _, b, f, g, hf, hg, hf1, hg1, hr⟩ ↦
      hr ▸ (summable_and_tsum_operatorBilin_le b A (f := f) (g := g) hf hg
        (fun x ↦ (hf1 x).le) (fun x ↦ (hg1 x).le)).2

end OperatorValues

end MeasureTheory

namespace Real

open MeasureTheory

private theorem eq_of_ae_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {u v : α → ℝ} (h : u =ᵐ[Measure.count] v) (i : α) : u i = v i := by
  by_contra hne
  have hle : (Measure.count : Measure α) {i} ≤ Measure.count {x | ¬ u x = v x} :=
    measure_mono (Set.singleton_subset_iff.2 hne)
  rw [ae_iff.1 h, nonpos_iff_eq_zero, Measure.count_singleton] at hle
  exact one_ne_zero hle

/-- Sharpness of `Real.grothendieckConstant`: if `K ≥ 0` satisfies
`MeasureTheory.operatorSdp A ≤ K * MeasureTheory.operatorVal A` for every finite counting-measure
space `Fin n` and every bounded linear operator `A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ`, then
`grothendieckConstant ≤ K`. -/
theorem grothendieckConstant_le_of_forall_operatorSdp_le {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (n : ℕ) (A : Lp ℝ ⊤ (Measure.count : Measure (Fin n)) →L[ℝ]
      Lp ℝ 1 (Measure.count : Measure (Fin n))),
      operatorSdp A ≤ K * operatorVal A) :
    grothendieckConstant ≤ K := by
  refine csSup_le grothendieckConstant_set_nonempty ?_
  rintro _ ⟨n, M, hcut, rfl⟩
  rw [div_le_iff₀ hcut]
  let μ : Measure (Fin n) := Measure.count
  have hmem1 : ∀ v : Fin n → ℝ, MemLp v 1 μ := fun v ↦
    MemLp.of_bound (Measurable.of_discrete (f := v)).aestronglyMeasurable (‖v‖)
      (ae_of_all _ fun i ↦ norm_le_pi_norm v i)
  let toL1 : (Fin n → ℝ) →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun v ↦ MemLp.toLp v (hmem1 v)
      map_add' := fun u v ↦ Lp.ext (Filter.Eventually.of_forall fun i ↦ by
        have h1 := eq_of_ae_count (MemLp.coeFn_toLp (hmem1 (u + v))) i
        have h2 := eq_of_ae_count (Lp.coeFn_add (MemLp.toLp u (hmem1 u)) (MemLp.toLp v (hmem1 v))) i
        have h3 := eq_of_ae_count (MemLp.coeFn_toLp (hmem1 u)) i
        have h4 := eq_of_ae_count (MemLp.coeFn_toLp (hmem1 v)) i
        change (MemLp.toLp (u + v) (hmem1 (u + v))) i =
          (MemLp.toLp u (hmem1 u) + MemLp.toLp v (hmem1 v) : Lp ℝ 1 μ) i
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4])
      map_smul' := fun c v ↦ Lp.ext (Filter.Eventually.of_forall fun i ↦ by
        have h1 := eq_of_ae_count (MemLp.coeFn_toLp (hmem1 (c • v))) i
        have h2 := eq_of_ae_count (Lp.coeFn_smul c (MemLp.toLp v (hmem1 v))) i
        have h3 := eq_of_ae_count (MemLp.coeFn_toLp (hmem1 v)) i
        change (MemLp.toLp (c • v) (hmem1 (c • v))) i =
          (c • MemLp.toLp v (hmem1 v) : Lp ℝ 1 μ) i
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]) }
  have htoL1_norm : ∀ v : Fin n → ℝ, ‖toL1 v‖ ≤ ∑ i : Fin n, ‖v i‖ := fun v ↦ by
    rw [L1.norm_eq_integral_norm]
    have hcoe : (fun i ↦ ‖(toL1 v) i‖) =ᵐ[μ] fun i ↦ ‖v i‖ :=
      (MemLp.coeFn_toLp (hmem1 v)).mono fun i hi ↦ by
        change ‖(MemLp.toLp v (hmem1 v)) i‖ = ‖v i‖
        rw [hi]
    rw [integral_congr_ae hcoe, integral_countable (hf := Integrable.of_finite), tsum_fintype]
    simp [μ]
  let mulVecCLM : (Fin n → ℝ) →L[ℝ] Lp ℝ 1 μ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ toL1 (M.mulVec u)
        map_add' := fun u v ↦ by simp [Matrix.mulVec_add, map_add]
        map_smul' := fun c u ↦ by simp [Matrix.mulVec_smul, map_smul] }
      (∑ i : Fin n, ∑ j : Fin n, |M i j|)
      fun u ↦ by
        refine (htoL1_norm (M.mulVec u)).trans ?_
        calc ∑ i : Fin n, ‖M.mulVec u i‖
            = ∑ i : Fin n, |∑ j : Fin n, M i j * u j| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * |u j| := by
              refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
              exact Finset.sum_le_sum fun j _ ↦ by rw [abs_mul]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * ‖u‖ := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
          _ = (∑ i : Fin n, ∑ j : Fin n, |M i j|) * ‖u‖ := by
              simp_rw [← Finset.sum_mul]
  let coeTopCLM : Lp ℝ ⊤ μ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f i ↦ f i
        map_add' := fun f g ↦ by ext i; exact eq_of_ae_count (Lp.coeFn_add f g) i
        map_smul' := fun c f ↦ by ext i; exact eq_of_ae_count (Lp.coeFn_smul c f) i }
      1
      fun f ↦ by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg f)]
        intro i
        have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
          filter_upwards [ae_le_eLpNormEssSup (f := (⇑f)) (μ := μ)] with x hx
          have hle : ‖f x‖ₑ ≤ eLpNorm (⇑f) ⊤ μ := by
            simpa [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] using hx
          exact (toReal_eNorm (f x)).symm.trans_le
            ((ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne hle).trans_eq
              (by rw [← MeasureTheory.Lp.eNorm_def, toReal_eNorm]))
        have hpt : (fun x ↦ if ‖f x‖ ≤ ‖f‖ then (1 : ℝ) else 0) =ᵐ[μ] fun _ ↦ 1 :=
          hae.mono fun x hx ↦ ite_eq_left hx
        have hi := eq_of_ae_count hpt i
        by_contra hlt
        change ¬ (‖f i‖ ≤ ‖f‖) at hlt
        rw [ite_eq_right hlt] at hi
        exact zero_ne_one hi
  let A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ := mulVecCLM.comp coeTopCLM
  have hBilin : ∀ (f g : Fin n → ℝ) (hf : Measurable f) (hf1 : ∀ i, |f i| ≤ 1),
      operatorBilin A f g hf hf1 = ∑ i : Fin n, ∑ j : Fin n, M i j * f j * g i := by
    intro f g hf hf1
    rw [operatorBilin]
    have hAf : (A (boundedMeasurableToLpTop μ f hf hf1) : Fin n → ℝ) =ᵐ[μ] M.mulVec f := by
      have h1 : coeTopCLM (boundedMeasurableToLpTop μ f hf hf1) = f := by
        ext j
        exact eq_of_ae_count (coeFn_boundedMeasurableToLpTop (μ := μ) f hf hf1) j
      simp only [A, ContinuousLinearMap.comp_apply, h1, mulVecCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, toL1]
      exact MemLp.coeFn_toLp (hmem1 (M.mulVec f))
    refine (integral_congr_ae (g := fun i ↦ M.mulVec f i * g i)
      (hAf.mono fun i hi ↦ ?_)).trans ?_
    · change (A (boundedMeasurableToLpTop Measure.count f hf hf1)) i * g i = M.mulVec f i * g i
      rw [hi]
    rw [integral_countable (hf := Integrable.of_finite), tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [μ, Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hval : operatorVal A ≤ M.cutVal := by
    refine csSup_le (operatorVal_set_nonempty A) ?_
    rintro t ⟨f, g, hf, hg, hf1, hg1, rfl⟩
    rw [hBilin f g hf (fun i ↦ by rcases hf1 i with h | h <;> simp [h])]
    have hsum : ∑ i : Fin n, ∑ j : Fin n, M i j * f j * g i =
        ∑ i : Fin n, ∑ j : Fin n, M i j * g i * f j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact M.sum_sum_mul_mul_le_cutVal hg1 hf1
  have hsdp : M.sdpVal ≤ operatorSdp A := by
    refine csSup_le (Matrix.sdpVal_set_nonempty M) ?_
    rintro t ⟨d, u, v, hu, hv, rfl⟩
    let f : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ v j
    let g : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ u i
    have hsum : ∑ i : Fin n, ∑ j : Fin n, M i j * ⟪u i, v j⟫ =
        ∑ k : Fin d, operatorBilin A (fun j ↦ f j k) (fun i ↦ g i k)
          Measurable.of_discrete (fun j ↦ (PiLp.norm_apply_le (f j) k).trans (hv j).le) := by
      have hterm : ∀ k : Fin d,
          operatorBilin A (fun j ↦ f j k) (fun i ↦ g i k)
            Measurable.of_discrete (fun j ↦ (PiLp.norm_apply_le (f j) k).trans (hv j).le) =
          ∑ i : Fin n, ∑ j : Fin n, M i j * (u i k * v j k) := by
        intro k
        rw [hBilin]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [f, g]; ring
      simp_rw [hterm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact congrArg (M i j * ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    rw [hsum]
    exact sum_operatorBilin_euclidean_le_operatorSdp A d Measurable.of_discrete
      Measurable.of_discrete (fun j ↦ (hv j).le) (fun i ↦ (hu i).le)
  exact hsdp.trans ((h n A).trans (mul_le_mul_of_nonneg_left hval hK))

end Real
