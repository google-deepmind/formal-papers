module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.Coercivity
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.Mollifier
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import PaperLib.Analysis.SeveralComplexVariablesDbar.GlobalDolbeault
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hörmander's Global Weighted `L²` Existence Theorem for `∂̄` on `ℂ^ι`

Global weighted `L²` solvability and Kohn canonical uniqueness for the `(0, 1)` Cauchy--Riemann
operator `∂̄` on `ι → ℂ` under a continuous positive lower bound `c z ≥ c₀ > 0` on the Levi form
of a `C²` weight `φ`, together with the smooth classical upgrade, unconditional Bargmann--Fock `L²`
`∂̄`-solvability, and unconditional Ohsawa--Takegoshi / Berndtsson weighted `L²` holomorphic
extension from a complex hyperplane `{0} × (ι → ℂ)`.

## Main declarations

* `Complex.exists_hasWeakDelBarOn_hormander_l2`: distributional Hörmander `L²` `∂̄`-existence and
  Kohn canonical solution orthogonal in `L²(expWeightMeasure μ φ)` to all entire `L²` functions.
* `Complex.ae_eq_of_hasWeakDelBarOn_hormander_l2_orthogonal`: almost-everywhere uniqueness of the
  distributional Kohn canonical `L²` `∂̄`-solution.
* `Complex.exists_contDiff_hormander_l2`, `Complex.exists_contDiff_hormander_l2_const`,
  `Complex.eq_of_contDiff_hormander_l2_orthogonal`: smooth `C^∞` upgrade, constant-curvature
  specialization, and pointwise uniqueness of the smooth Kohn canonical `L²` `∂̄`-solution.
* `Complex.exists_contDiff_conjWirtingerDeriv_eq_bargmannFock`: unconditional smooth Bargmann--Fock
  `L²` `∂̄`-solvability with sharp constant `κ⁻¹` and Kohn orthogonality.
* `Complex.exists_differentiable_hyperplane_extension`: unconditional weighted `L²` holomorphic
  extension from `{0} × (ι → ℂ)` to `ℂ × (ι → ℂ)` with constant `C(r, c₀) > 0`.
* `Complex.exists_contDiff_hormander_l2_ne_zero_fin_two`,
  `Complex.exists_differentiable_hyperplane_extension_fin_one`: domain-authentic active witnesses on
  `Fin 2 → ℂ` and `ℂ × (Fin 1 → ℂ)`.

## References

* Siarhei Finski, *Semiclassical Ohsawa-Takegoshi extension theorem and asymptotics of the
  orthogonal Bergman kernel*, arXiv:2109.06851 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

section Helpers

private def c2CompactOneForms (ι : Type*) [Fintype ι] :
    Submodule ℂ (ι → (ι → ℂ) → ℂ) where
  carrier := {ψ | ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j)}
  zero_mem' := fun _ ↦ ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun h₁ h₂ j ↦ ⟨(h₁ j).1.add (h₂ j).1, (h₁ j).2.add (h₂ j).2⟩
  smul_mem' := fun c ψ h j ↦
    ⟨(h j).1.const_smul c, HasCompactSupport.smul_left (R := ℂ) (M := ℂ) (f' := ψ j) (h j).2⟩

variable {ι : Type*} [Fintype ι]

private lemma memLp_c2CompactOneForm [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) (ψ : c2CompactOneForms ι) (j : ι) :
    MemLp (ψ.val j) 2 (expWeightMeasure μ φ) :=
  memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
    (ψ.property j).1.continuous (ψ.property j).2

section PointwiseTestAdj
variable [DecidableEq ι]

private lemma weightedDelBarAdjOne_single_exp_mul_conj
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) {η : (ι → ℂ) → ℂ} (hη : ContDiff ℝ ∞ η)
    (j₀ : ι) (z : ι → ℂ) :
    conj (weightedDelBarAdjOne φ
      (fun j y ↦ if j = j₀ then (Real.exp (φ y) : ℂ) * conj (η y) else 0) z) *
        Real.exp (-φ z) = -conjWirtingerDeriv η z (Pi.single j₀ 1) := by
  rw [weightedDelBarAdjOne_def, map_neg, neg_mul, neg_inj]
  have hsum : ∑ j : ι, twistedWirtingerDeriv φ j
      (fun y ↦ if j = j₀ then (Real.exp (φ y) : ℂ) * conj (η y) else 0) z =
      twistedWirtingerDeriv φ j₀ (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z := by
    rw [sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    · simp
    · simp only [hj, ↓reduceIte]; exact twistedWirtingerDeriv_zero_right φ j z
  rw [hsum]
  have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ) (w := fun y ↦ conj (η y))
    (hφ.differentiable (by norm_num) z).neg
    ((conjCLE.contDiff.comp hη).differentiable (by simp) z) j₀
  simp only [Pi.neg_apply, neg_neg] at htw
  have hd_negφ : wirtingerDeriv (fun t ↦ ((-φ t : ℝ) : ℂ)) z (Pi.single j₀ 1) =
      -wirtingerDeriv (fun t ↦ (φ t : ℂ)) z (Pi.single j₀ 1) := by
    rw [show (fun t ↦ ((-φ t : ℝ) : ℂ)) = -(fun t ↦ (φ t : ℂ)) by ext; simp,
      wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
    simp only [neg_apply, smul_eq_mul]; ring
  have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have hmul : (Real.exp (φ z) : ℂ) * ((Real.exp (-φ z) : ℂ) *
        wirtingerDeriv (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z (Pi.single j₀ 1)) =
      (Real.exp (φ z) : ℂ) * twistedWirtingerDeriv (-φ) j₀ (fun y ↦ conj (η y)) z :=
    congrArg ((Real.exp (φ z) : ℂ) * ·) htw
  rw [← mul_assoc, hexp, one_mul, twistedWirtingerDeriv_def] at hmul
  dsimp only [Pi.neg_apply] at hmul
  rw [hd_negφ] at hmul
  have hdiff : twistedWirtingerDeriv φ j₀ (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z =
      (Real.exp (φ z) : ℂ) * wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j₀ 1) := by
    rw [twistedWirtingerDeriv_def, hmul]; ring
  have hw_conj : wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j₀ 1) =
      conj (conjWirtingerDeriv η z (Pi.single j₀ 1)) := by
    have hc : HasFDerivAt (fun y ↦ conj (η y)) _ z :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hη.differentiable (by simp) z).hasFDerivAt
    apply Complex.ext <;>
      simp [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hc.fderiv] <;> ring
  rw [hdiff, hw_conj, map_mul, conj_ofReal, conj_conj]
  linear_combination conjWirtingerDeriv η z (Pi.single j₀ 1) * hexp

end PointwiseTestAdj

section HormanderRiesz
variable [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

private noncomputable def adjToLpLinearMap (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    c2CompactOneForms ι →ₗ[ℂ] Lp ℂ 2 (expWeightMeasure μ φ) where
  toFun ψ := (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ.property).toLp _
  map_add' ψ₁ ψ₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_weightedDelBarAdjOne_of_c2Compact μ hφ (ψ₁ + ψ₂).property).coeFn_toLp,
      Lp.coeFn_add (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ₁.property |>.toLp _)
        (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ₂.property |>.toLp _),
      (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ₁.property).coeFn_toLp,
      (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ₂.property).coeFn_toLp] with z hz had h₁ h₂
    rw [hz, had, Pi.add_apply, h₁, h₂]
    exact weightedDelBarAdjOne_add (fun j ↦ (ψ₁.property j).1.differentiable (by norm_num) z)
      (fun j ↦ (ψ₂.property j).1.differentiable (by norm_num) z)
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_weightedDelBarAdjOne_of_c2Compact μ hφ (c • ψ).property).coeFn_toLp,
      Lp.coeFn_smul c (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ.property |>.toLp _),
      (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ.property).coeFn_toLp] with z hcz hsm hz
    rw [hcz, RingHom.id_apply, hsm, Pi.smul_apply, hz]
    exact weightedDelBarAdjOne_const_smul φ c ψ.val z

private noncomputable def pairingLinearMap (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) {f : ι → (ι → ℂ) → ℂ}
    (hf_mem : ∀ j, MemLp (f j) 2 (expWeightMeasure μ φ)) :
    c2CompactOneForms ι →ₗ[ℂ] ℂ where
  toFun ψ := ∑ j : ι, ⟪(hf_mem j).toLp (f j), (memLp_c2CompactOneForm hφ ψ j).toLp (ψ.val j)⟫_ℂ
  map_add' ψ₁ ψ₂ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← inner_add_right]
    refine congrArg _ (Lp.ext ?_)
    filter_upwards [(memLp_c2CompactOneForm (μ := μ) hφ (ψ₁ + ψ₂) j).coeFn_toLp,
      Lp.coeFn_add ((memLp_c2CompactOneForm (μ := μ) hφ ψ₁ j).toLp (ψ₁.val j))
        ((memLp_c2CompactOneForm (μ := μ) hφ ψ₂ j).toLp (ψ₂.val j)),
      (memLp_c2CompactOneForm (μ := μ) hφ ψ₁ j).coeFn_toLp,
      (memLp_c2CompactOneForm (μ := μ) hφ ψ₂ j).coeFn_toLp] with z h12 had h1 h2
    rw [h12, had, Pi.add_apply, h1, h2]; rfl
  map_smul' c ψ := by
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    change ⟪(hf_mem j).toLp (f j), (memLp_c2CompactOneForm hφ (c • ψ) j).toLp ((c • ψ).val j)⟫_ℂ =
      c * ⟪(hf_mem j).toLp (f j), (memLp_c2CompactOneForm hφ ψ j).toLp (ψ.val j)⟫_ℂ
    rw [← inner_smul_right]
    refine congrArg _ (Lp.ext ?_)
    filter_upwards [(memLp_c2CompactOneForm (μ := μ) hφ (c • ψ) j).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_c2CompactOneForm (μ := μ) hφ ψ j).toLp (ψ.val j)),
      (memLp_c2CompactOneForm (μ := μ) hφ ψ j).coeFn_toLp] with z hcz hsm hz
    rw [hcz, hsm, Pi.smul_apply, hz]; rfl

private lemma integral_conj_entire_mul_weightedDelBarAdjOne_eq_zero
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {h : (ι → ℂ) → ℂ} (hh : Differentiable ℂ h) (ψ : c2CompactOneForms ι) :
    ∫ z, conj (h z) * weightedDelBarAdjOne φ ψ.val z * Real.exp (-φ z) ∂μ = 0 := by
  have hh_sm : ContDiff ℝ ∞ h := (hh.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  rw [← sum_integral_conj_conjWirtingerDeriv_eq_weightedDelBarAdjOne (μ := μ) isOpen_univ
    (hφ.contDiffOn.of_le (by norm_num)) (hh_sm.contDiffOn.of_le (by simp))
    (fun j ↦ ((ψ.property j).1.of_le (by norm_num)).contDiffOn)
    (Or.inr fun j ↦ ⟨(ψ.property j).2, subset_univ _⟩)]
  refine sum_eq_zero fun j _ ↦ ?_
  have h0 (z : ι → ℂ) : conjWirtingerDeriv h z (Pi.single j 1) = 0 := by
    rw [(hh z).conjWirtingerDeriv_eq_zero, zero_apply]
  simp [h0]

private lemma inner_entire_eq_zero_on_closure
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {h : (ι → ℂ) → ℂ} (hh : Differentiable ℂ h)
    (hh_int : Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ) :
    ∀ w ∈ (LinearMap.range (adjToLpLinearMap μ hφ)).topologicalClosure,
      ⟪((memLp_two_expWeightMeasure_iff hφ.continuous.measurable).2
        ⟨hh.continuous.aestronglyMeasurable, hh_int⟩).toLp h, w⟫_ℂ = 0 := by
  let hh_mem : MemLp h 2 (expWeightMeasure μ φ) :=
    (memLp_two_expWeightMeasure_iff hφ.continuous.measurable).2
      ⟨hh.continuous.aestronglyMeasurable, hh_int⟩
  have hker : (LinearMap.range (adjToLpLinearMap μ hφ) : Set (Lp ℂ 2 (expWeightMeasure μ φ))) ⊆
      (innerSL ℂ (hh_mem.toLp h)).ker := by
    rintro _ ⟨ψ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, innerSL_apply_apply]
    change ⟪hh_mem.toLp h, (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ.property).toLp _⟫_ℂ = 0
    rw [inner_toLp_expWeightMeasure hφ.continuous.measurable]
    exact integral_conj_entire_mul_weightedDelBarAdjOne_eq_zero hφ hh ψ
  exact fun _ hw ↦ closure_minimal hker (innerSL ℂ (hh_mem.toLp h)).isClosed_ker hw

end HormanderRiesz
end Helpers

section HormanderTheorem
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-- **Hörmander's Global Weighted `L²` Existence Theorem for `∂̄` on `ℂ^ι` (distributional `L²`
solvability and Kohn canonical solution).** Let `μ` be an additive Haar measure
on `ι → ℂ`, `φ : (ι → ℂ) → ℝ` be `C²`, and `c : (ι → ℂ) → ℝ` be continuous with `c z ≥ c₀ > 0`
and `c z * ∑ j, ‖v j‖² ≤ (TauCeti.leviForm φ z v v).re` for all `z, v : ι → ℂ`. Every
distributionally `∂̄`-closed family `f : ι → (ι → ℂ) → ℂ` with finite weighted `L²` norm admits an
a.e. strongly measurable distributional `∂̄`-primitive `u` on `Set.univ` that is orthogonal in
`L²(expWeightMeasure μ φ)` to all entire `L²(expWeightMeasure μ φ)` functions and satisfies both
the variable-curvature bound `∫ ‖u z‖² e^{-φ z} dμ ≤ ∫ (∑ j, ‖f j z‖²) / c z * e^{-φ z} dμ` and
the uniform `c₀⁻¹` bound. -/
theorem exists_hasWeakDelBarOn_hormander_l2 {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {φ c : (ι → ℂ) → ℝ} {c₀ : ℝ} (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc₀ : 0 < c₀)
    (hc_ge : ∀ z, c₀ ≤ c z)
    (hlevi : ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_closed : IsWeakDelBarClosedOn μ Set.univ f)
    (hf_int : ∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) μ) :
    ∃ u : (ι → ℂ) → ℂ,
      AEStronglyMeasurable u μ ∧ HasWeakDelBarOn μ Set.univ u f ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) μ ∧
      (∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
        Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
        ∫ z, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ ∧
      ∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ ≤
        c₀⁻¹ * ∑ j : ι, ∫ z, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hc_pos : ∀ z, 0 < c z := fun z ↦ hc₀.trans_le (hc_ge z)
  have hf_meas : ∀ j, AEStronglyMeasurable (f j) μ := fun j ↦
    (locallyIntegrableOn_univ.1 (hf_closed.locallyIntegrableOn j)).aestronglyMeasurable
  have hf_mem : ∀ j, MemLp (f j) 2 (expWeightMeasure μ φ) := fun j ↦
    (memLp_two_expWeightMeasure_iff hφ_meas).2 ⟨hf_meas j, hf_int j⟩
  obtain ⟨hvar_int, hvar_le⟩ :=
    integrable_sum_norm_sq_div_mul_exp_neg hφ_cont hc hc₀ hc_ge hf_meas hf_int
  let Iφ : ℝ := ∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun z ↦
    mul_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (hc_pos z).le) (Real.exp_nonneg _)
  let T := adjToLpLinearMap μ hφ
  let V := LinearMap.range T
  let Vbar := V.topologicalClosure
  let e : c2CompactOneForms ι →ₗ[ℂ] Vbar :=
    T.codRestrict Vbar fun ψ ↦ V.le_topologicalClosure (LinearMap.mem_range_self T ψ)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun U hU ↦ by
    rw [nhds_induced] at hU
    obtain ⟨W, hW_nhds, hWU⟩ := hU
    obtain ⟨_, hw_W, ψ, rfl⟩ := mem_closure_iff_nhds.1 y.property W hW_nhds
    exact ⟨e ψ, hWU hw_W, ⟨ψ, rfl⟩⟩
  let L := pairingLinearMap μ hφ hf_mem
  have hL_bound (ψ : c2CompactOneForms ι) : ‖L ψ‖ ≤ √Iφ * ‖e ψ‖ := by
    have hL_eq : L ψ = ∑ j : ι, ∫ z, conj (f j z) * ψ.val j z * Real.exp (-φ z) ∂μ :=
      sum_congr rfl fun j _ ↦ inner_toLp_expWeightMeasure hφ_meas (hf_mem j)
        (memLp_c2CompactOneForm hφ ψ j)
    have he_norm : ‖e ψ‖ = √(∫ z, ‖weightedDelBarAdjOne φ ψ.val z‖ ^ 2 * Real.exp (-φ z) ∂μ) := by
      have hsq : ‖(e ψ : Lp ℂ 2 (expWeightMeasure μ φ))‖ ^ 2 =
          ∫ z, ‖weightedDelBarAdjOne φ ψ.val z‖ ^ 2 * Real.exp (-φ z) ∂μ :=
        norm_toLp_expWeightMeasure_sq hφ_meas
            (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ.property)
      rw [← Real.sqrt_sq (norm_nonneg (e ψ)),
        show ‖e ψ‖ = ‖(e ψ : Lp ℂ 2 (expWeightMeasure μ φ))‖ from rfl, hsq]
    rw [hL_eq, he_norm]
    exact norm_sum_integral_le_sqrt_mul_sqrt_weightedDelBarAdjOne hφ hc hc_pos hlevi hf_mem
      hvar_int hf_closed ψ.property
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ √Iφ :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg Iφ) hL_bound
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let U_lp : Lp ℂ 2 (expWeightMeasure μ φ) := U_sub.val
  let u : (ι → ℂ) → ℂ := (U_lp : (ι → ℂ) → ℂ)
  have hu_mem : MemLp u 2 (expWeightMeasure μ φ) := Lp.memLp U_lp
  obtain ⟨hu_meas, hu_int⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).1 hu_mem
  have hU_eq_toLp : U_lp = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
  have hU_norm_sq : ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤ Iφ := by
    rw [← norm_toLp_expWeightMeasure_sq hφ_meas hu_mem, ← hU_eq_toLp]
    have hnorm : ‖U_lp‖ ≤ √Iφ :=
      (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hIφ_nn)
  have hpair_id (ψ : c2CompactOneForms ι) :
      ∫ z, conj (u z) * weightedDelBarAdjOne φ ψ.val z * Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z, conj (f j z) * ψ.val j z * Real.exp (-φ z) ∂μ := by
    have h1 : ⟪U_sub, e ψ⟫_ℂ = L ψ :=
      (InnerProductSpace.toDual_symm_apply.trans
        (LinearMap.extendOfNorm_eq he_dense ⟨√Iφ, hL_bound⟩ ψ))
    have hLHS : ⟪U_sub, e ψ⟫_ℂ =
        ∫ z, conj (u z) * weightedDelBarAdjOne φ ψ.val z * Real.exp (-φ z) ∂μ := by
      change ⟪U_lp, (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ ψ.property).toLp _⟫_ℂ = _
      rw [hU_eq_toLp, inner_toLp_expWeightMeasure hφ_meas]
    have hRHS : L ψ = ∑ j : ι, ∫ z, conj (f j z) * ψ.val j z * Real.exp (-φ z) ∂μ :=
      sum_congr rfl fun j _ ↦ inner_toLp_expWeightMeasure hφ_meas (hf_mem j)
        (memLp_c2CompactOneForm hφ ψ j)
    exact hLHS.symm.trans (h1.trans hRHS)
  have hu_weak : HasWeakDelBarOn μ Set.univ u f := by
    refine ⟨locallyIntegrableOn_univ.2 (locallyIntegrable_of_integrable_norm_sq_exp_neg hφ_cont
      hu_meas hu_int), hf_closed.locallyIntegrableOn, fun η hη hηc _ j₀ ↦ ?_⟩
    let ψ_fn : ι → (ι → ℂ) → ℂ := fun j z ↦
      if j = j₀ then (Real.exp (φ z) : ℂ) * conj (η z) else 0
    have hψ_mem : ψ_fn ∈ c2CompactOneForms ι := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [ψ_fn, ↓reduceIte]
        exact ⟨(ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)).mul
          ((conjCLE.contDiff.comp hη).of_le (by simp)), (hηc.comp_left (map_zero _)).mul_left⟩
      · simp only [ψ_fn, hj, ↓reduceIte]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
    have hid := congrArg conj (hpair_id ⟨ψ_fn, hψ_mem⟩)
    have hL_conj : conj (∫ z, conj (u z) * weightedDelBarAdjOne φ ψ_fn z * Real.exp (-φ z) ∂μ) =
        -∫ z, u z * conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ := by
      rw [← integral_conj, ← integral_neg]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hpt := weightedDelBarAdjOne_single_exp_mul_conj hφ hη j₀ z
      simp only [ψ_fn, map_mul, conj_conj, conj_ofReal]
      linear_combination u z * hpt
    have hR_conj : conj (∑ j : ι, ∫ z, conj (f j z) * ψ_fn j z * Real.exp (-φ z) ∂μ) =
        ∫ z, f j₀ z * η z ∂μ := by
      rw [sum_eq_single j₀ (fun j _ hj ↦ by simp [ψ_fn, hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h), ← integral_conj]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [ψ_fn, ↓reduceIte, map_mul, conj_conj, conj_ofReal]
      have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      linear_combination f j₀ z * η z * hexp
    rw [hL_conj, hR_conj] at hid
    exact neg_eq_iff_eq_neg.1 hid
  have hu_orth : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
      Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
      ∫ z, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0 := fun h hh hh_int ↦ by
    let hh_mem : MemLp h 2 (expWeightMeasure μ φ) :=
      (memLp_two_expWeightMeasure_iff hφ_meas).2 ⟨hh.continuous.aestronglyMeasurable, hh_int⟩
    rw [← inner_toLp_expWeightMeasure hφ_meas hu_mem hh_mem, ← hU_eq_toLp,
      ← inner_conj_symm, inner_entire_eq_zero_on_closure hφ hh hh_int U_lp U_sub.property, map_zero]
  exact ⟨u, hu_meas, hu_weak, hu_int, hu_orth, hU_norm_sq, hvar_le⟩

/-- **Almost-everywhere uniqueness of the Kohn canonical `L²` `∂̄`-solution.** If `φ` is continuous
and `u₁, u₂` both solve distributional `∂̄ u_i = f` on `Set.univ`, have finite weighted `L²` norm,
and are orthogonal in `L²(expWeightMeasure μ φ)` to every entire function in
`L²(expWeightMeasure μ φ)`, then `u₁ =ᵐ[μ] u₂`. -/
theorem ae_eq_of_hasWeakDelBarOn_hormander_l2_orthogonal {μ : Measure (ι → ℂ)}
    [μ.IsAddHaarMeasure] {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) {f : ι → (ι → ℂ) → ℂ}
    {u₁ u₂ : (ι → ℂ) → ℂ} (hu₁ : HasWeakDelBarOn μ Set.univ u₁ f)
    (hu₁_int : Integrable (fun z ↦ ‖u₁ z‖ ^ 2 * Real.exp (-φ z)) μ)
    (hu₁_orth : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
      Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
      ∫ z, conj (u₁ z) * h z * Real.exp (-φ z) ∂μ = 0)
    (hu₂ : HasWeakDelBarOn μ Set.univ u₂ f)
    (hu₂_int : Integrable (fun z ↦ ‖u₂ z‖ ^ 2 * Real.exp (-φ z)) μ)
    (hu₂_orth : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
      Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
      ∫ z, conj (u₂ z) * h z * Real.exp (-φ z) ∂μ = 0) :
    u₁ =ᵐ[μ] u₂ := by
  have hφ_meas : Measurable φ := hφ.measurable
  have hdiff_weak : HasWeakDelBarOn μ Set.univ (u₁ - u₂) 0 := by
    simpa only [sub_self] using hu₁.sub hu₂
  obtain ⟨h, hh_diffOn, hh_ae_res⟩ := hdiff_weak.exists_differentiableOn_ae_eq isOpen_univ
  have hh_diff : Differentiable ℂ h := differentiableOn_univ.1 hh_diffOn
  have hh_ae : u₁ - u₂ =ᵐ[μ] h := by rwa [Measure.restrict_univ] at hh_ae_res
  have hm₁ : MemLp u₁ 2 (expWeightMeasure μ φ) := (memLp_two_expWeightMeasure_iff hφ_meas).2
    ⟨(locallyIntegrableOn_univ.1 hu₁.locallyIntegrableOn).aestronglyMeasurable, hu₁_int⟩
  have hm₂ : MemLp u₂ 2 (expWeightMeasure μ φ) := (memLp_two_expWeightMeasure_iff hφ_meas).2
    ⟨(locallyIntegrableOn_univ.1 hu₂.locallyIntegrableOn).aestronglyMeasurable, hu₂_int⟩
  have hmh : MemLp h 2 (expWeightMeasure μ φ) :=
    (hm₁.sub hm₂).ae_eq ((ae_expWeightMeasure_iff hφ_meas).2 hh_ae)
  have hh_int : Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ :=
    ((memLp_two_expWeightMeasure_iff hφ_meas).1 hmh).2
  have heq_lp : hmh.toLp h = hm₁.toLp u₁ - hm₂.toLp u₂ := by
    refine Lp.ext ?_
    filter_upwards [hmh.coeFn_toLp, Lp.coeFn_sub (hm₁.toLp u₁) (hm₂.toLp u₂), hm₁.coeFn_toLp,
      hm₂.coeFn_toLp, (ae_expWeightMeasure_iff hφ_meas).2 hh_ae] with z hzh hzsub hz1 hz2 hdiff
    rw [hzh, hzsub, Pi.sub_apply, hz1, hz2, ← hdiff, Pi.sub_apply]
  have hinner0 : ⟪hmh.toLp h, hmh.toLp h⟫_ℂ = 0 := by
    rw [show ⟪hmh.toLp h, hmh.toLp h⟫_ℂ = ⟪hm₁.toLp u₁ - hm₂.toLp u₂, hmh.toLp h⟫_ℂ by
        rw [← heq_lp],
      inner_sub_left, inner_toLp_expWeightMeasure hφ_meas hm₁ hmh,
      inner_toLp_expWeightMeasure hφ_meas hm₂ hmh, hu₁_orth h hh_diff hh_int,
      hu₂_orth h hh_diff hh_int, sub_zero]
  have hlp0 : hmh.toLp h = 0 := inner_self_eq_zero.1 hinner0
  have hh0 : h =ᵐ[μ] 0 := (ae_expWeightMeasure_iff hφ_meas).1 <| by
    filter_upwards [hmh.coeFn_toLp, Lp.coeFn_zero ℂ 2 (expWeightMeasure μ φ)] with z hz hz0
    rw [← hz, hlp0, hz0]
  filter_upwards [hh_ae, hh0] with z hz hz0
  exact sub_eq_zero.1 (hz.trans hz0)

/-- **Hörmander's Global Weighted `L²` Existence Theorem for `∂̄` on `ℂ^ι` (smooth classical
upgrade).** When each `f j` is `C^∞` on `ι → ℂ`, satisfies `IsDelBarClosedOn f
Set.univ`, and has finite weighted `L²` norm, there exists a `C^∞` function `u : (ι → ℂ) → ℂ`
solving `∂u / ∂(conj z_j) = f j` everywhere on `ι → ℂ`, orthogonal in `L²(expWeightMeasure μ φ)`
to every entire function in `L²(expWeightMeasure μ φ)`, and obeying the same variable-curvature and
`c₀⁻¹` weighted `L²` bounds. -/
theorem exists_contDiff_hormander_l2 {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {φ c : (ι → ℂ) → ℝ} {c₀ : ℝ} (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc₀ : 0 < c₀)
    (hc_ge : ∀ z, c₀ ≤ c z)
    (hlevi : ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_smooth : ∀ j, ContDiff ℝ ∞ (f j))
    (hf_closed : IsDelBarClosedOn f Set.univ)
    (hf_int : ∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) μ) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiff ℝ ∞ u ∧ (∀ z j, conjWirtingerDeriv u z (Pi.single j 1) = f j z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) μ ∧
      (∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
        Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
        ∫ z, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ ∧
      ∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ ≤
        c₀⁻¹ * ∑ j : ι, ∫ z, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  have hf_weak : IsWeakDelBarClosedOn μ Set.univ f :=
    hf_closed.isWeakDelBarClosedOn isOpen_univ fun j ↦ ((hf_smooth j).of_le (by simp)).contDiffOn
  obtain ⟨u₀, -, hu₀_weak, hu₀_int, hu₀_orth, hu₀_var, hvar_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2 hφ hc hc₀ hc_ge hlevi hf_weak hf_int
  obtain ⟨v_sm, hv_sm, hv_dbar⟩ := exists_contDiff_conjWirtingerDeriv_apply_single_eq hf_smooth
    fun z i j ↦ isDelBarClosedOn_iff.1 hf_closed z (Set.mem_univ z) i j
  have hv_weak : HasWeakDelBarOn μ Set.univ v_sm f :=
    (hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_univ
      (hv_sm.of_le (by simp)).contDiffOn).congr_ae_deriv isOpen_univ
      fun j ↦ .of_forall fun z ↦ hv_dbar z j
  have hdiff_weak : HasWeakDelBarOn μ Set.univ (u₀ - v_sm) 0 := by
    simpa only [sub_self] using hu₀_weak.sub hv_weak
  obtain ⟨h₀, hh₀_diffOn, hh₀_ae_res⟩ := hdiff_weak.exists_differentiableOn_ae_eq isOpen_univ
  have hh₀_diff : Differentiable ℂ h₀ := differentiableOn_univ.1 hh₀_diffOn
  have hh₀_sm : ContDiff ℝ ∞ h₀ :=
    (hh₀_diff.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  have hh₀_ae : u₀ - v_sm =ᵐ[μ] h₀ := by rwa [Measure.restrict_univ] at hh₀_ae_res
  let u : (ι → ℂ) → ℂ := v_sm + h₀
  have hu_ae : u₀ =ᵐ[μ] u := hh₀_ae.mono fun z hz ↦ by
    dsimp only [u, Pi.add_apply]; dsimp only [Pi.sub_apply] at hz; linear_combination hz
  have hsq_ae : (fun z ↦ ‖u₀ z‖ ^ 2 * Real.exp (-φ z)) =ᵐ[μ]
      fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z) := hu_ae.mono fun z hz ↦ by simp [hz]
  refine ⟨u, hv_sm.add hh₀_sm, fun z j ↦ ?_, hu₀_int.congr hsq_ae, fun h hh hh_int ↦ ?_,
    (integral_congr_ae hsq_ae).symm.trans_le hu₀_var, hvar_le⟩
  · dsimp only [u]
    rw [conjWirtingerDeriv_add (hv_sm.differentiable (by simp) z)
      (hh₀_sm.differentiable (by simp) z), (hh₀_diff z).conjWirtingerDeriv_eq_zero,
      add_zero, hv_dbar z j]
  · rw [← hu₀_orth h hh hh_int]
    exact integral_congr_ae (hu_ae.symm.mono fun z hz ↦ by simp [hz])

/-- **Constant-curvature specialization of smooth Hörmander `L²` `∂̄`-solvability.** When
`(TauCeti.leviForm φ z v v).re ≥ c₀ * ∑ j, ‖v j‖²` with constant `c₀ > 0`, every smooth
`∂̄`-closed `(0, 1)`-family in `L²(expWeightMeasure μ φ)` admits a smooth Kohn canonical primitive
`u` with `∫ ‖u z‖² e^{-φ z} dμ ≤ c₀⁻¹ * ∑ j, ∫ ‖f j z‖² e^{-φ z} dμ`. -/
theorem exists_contDiff_hormander_l2_const {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {φ : (ι → ℂ) → ℝ} {c₀ : ℝ} (hφ : ContDiff ℝ 2 φ) (hc₀ : 0 < c₀)
    (hlevi : ∀ z v : ι → ℂ, c₀ * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_smooth : ∀ j, ContDiff ℝ ∞ (f j))
    (hf_closed : IsDelBarClosedOn f Set.univ)
    (hf_int : ∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) μ) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiff ℝ ∞ u ∧ (∀ z j, conjWirtingerDeriv u z (Pi.single j 1) = f j z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) μ ∧
      (∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
        Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
        ∫ z, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        c₀⁻¹ * ∑ j : ι, ∫ z, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  obtain ⟨u, hu_sm, hu_dbar, hu_int, hu_orth, hu_var, hvar_le⟩ :=
    exists_contDiff_hormander_l2 hφ continuous_const hc₀ (fun _ ↦ le_rfl) hlevi
      hf_smooth hf_closed hf_int
  exact ⟨u, hu_sm, hu_dbar, hu_int, hu_orth, hu_var.trans hvar_le⟩

/-- **Pointwise uniqueness of the smooth Kohn canonical `L²` `∂̄`-solution.** Any two `C^∞`
solutions `u₁, u₂` of `∂u_i / ∂(conj z_j) = f j` in `L²(expWeightMeasure μ φ)` that are orthogonal
in `L²(expWeightMeasure μ φ)` to all entire `L²(expWeightMeasure μ φ)` functions are equal
everywhere on `ι → ℂ`. -/
theorem eq_of_contDiff_hormander_l2_orthogonal {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) {f : ι → (ι → ℂ) → ℂ} {u₁ u₂ : (ι → ℂ) → ℂ}
    (hu₁_sm : ContDiff ℝ ∞ u₁)
    (hu₁_dbar : ∀ z j, conjWirtingerDeriv u₁ z (Pi.single j 1) = f j z)
    (hu₁_int : Integrable (fun z ↦ ‖u₁ z‖ ^ 2 * Real.exp (-φ z)) μ)
    (hu₁_orth : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
      Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
      ∫ z, conj (u₁ z) * h z * Real.exp (-φ z) ∂μ = 0)
    (hu₂_sm : ContDiff ℝ ∞ u₂)
    (hu₂_dbar : ∀ z j, conjWirtingerDeriv u₂ z (Pi.single j 1) = f j z)
    (hu₂_int : Integrable (fun z ↦ ‖u₂ z‖ ^ 2 * Real.exp (-φ z)) μ)
    (hu₂_orth : ∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
      Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) μ →
      ∫ z, conj (u₂ z) * h z * Real.exp (-φ z) ∂μ = 0) :
    u₁ = u₂ := by
  have hw₁ : HasWeakDelBarOn μ Set.univ u₁ f :=
    (hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_univ
      (hu₁_sm.of_le (by simp)).contDiffOn).congr_ae_deriv isOpen_univ
      fun j ↦ .of_forall fun z ↦ hu₁_dbar z j
  have hw₂ : HasWeakDelBarOn μ Set.univ u₂ f :=
    (hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_univ
      (hu₂_sm.of_le (by simp)).contDiffOn).congr_ae_deriv isOpen_univ
      fun j ↦ .of_forall fun z ↦ hu₂_dbar z j
  exact (Continuous.ae_eq_iff_eq μ hu₁_sm.continuous hu₂_sm.continuous).1
    (ae_eq_of_hasWeakDelBarOn_hormander_l2_orthogonal hφ hw₁ hu₁_int hu₁_orth hw₂ hu₂_int hu₂_orth)

/-- **Unconditional Smooth Bargmann--Fock `L²` `∂̄`-solvability.** For any `0 < κ` and additive Haar
measure `μ` on `ι → ℂ`, every smooth `∂̄`-closed `(0, 1)`-family `f` in
`L²(expWeightMeasure μ (bargmannFockWeight κ))` admits a smooth Kohn canonical primitive `u`
solving `∂u / ∂(conj z_j) = f j` everywhere with sharp constant `κ⁻¹`. -/
theorem exists_contDiff_conjWirtingerDeriv_eq_bargmannFock {μ : Measure (ι → ℂ)}
    [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) {f : ι → (ι → ℂ) → ℂ}
    (hf_smooth : ∀ j, ContDiff ℝ ∞ (f j)) (hf_closed : IsDelBarClosedOn f Set.univ)
    (hf_int : ∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiff ℝ ∞ u ∧ (∀ z j, conjWirtingerDeriv u z (Pi.single j 1) = f j z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ ∧
      (∀ h : (ι → ℂ) → ℂ, Differentiable ℂ h →
        Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z)) μ →
        ∫ z, conj (u z) * h z * Real.exp (-bargmannFockWeight κ z) ∂μ = 0) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ ≤
        κ⁻¹ * ∑ j : ι, ∫ z, ‖f j z‖ ^ 2 * Real.exp (-bargmannFockWeight κ z) ∂μ :=
  exists_contDiff_hormander_l2_const (contDiff_bargmannFockWeight κ) hκ
    (fun z v ↦ (re_leviForm_bargmannFockWeight_self κ z v).ge) hf_smooth hf_closed hf_int

end HormanderTheorem

/-- **Unconditional Weighted `L²` Holomorphic Extension from a Complex Hyperplane.** Let `μ'` be an
additive Haar measure on `ι → ℂ`, `c₀ > 0`, and `r > 0`. There exists a constant `C > 0`
(depending only on `r` and `c₀`) such that for every `C²` weight `φ : ℂ × (ι → ℂ) → ℝ` satisfying
`c₀ * (‖v.1‖² + ∑ j, ‖v.2 j‖²) ≤ (TauCeti.leviForm φ p v v).re` everywhere and every entire
function `g : (ι → ℂ) → ℂ` with `∫_{B(0, r) × ℂ^ι} ‖g z'‖² e^{-φ(z₀, z')} < ∞`, there exists an
entire function `F : ℂ × (ι → ℂ) → ℂ` extending `g` (`F (0, z') = g z'`) and satisfying
`∫ ‖F p‖² / (1 + ‖p.1‖²) * e^{-φ p} ≤ C * ∫_{B(0, r) × ℂ^ι} ‖g p.2‖² e^{-φ p}`. -/
theorem exists_differentiable_hyperplane_extension {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ' : Measure (ι → ℂ)} [μ'.IsAddHaarMeasure]
    {c₀ : ℝ} (hc₀ : 0 < c₀) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℂ × (ι → ℂ) → ℝ}, ContDiff ℝ 2 φ →
      (∀ p v : ℂ × (ι → ℂ), c₀ * (‖v.1‖ ^ 2 + ∑ j : ι, ‖v.2 j‖ ^ 2) ≤ (leviForm φ p v v).re) →
      ∀ {g : (ι → ℂ) → ℂ}, Differentiable ℂ g →
        IntegrableOn (fun p : ℂ × (ι → ℂ) ↦ ‖g p.2‖ ^ 2 * Real.exp (-φ p))
          (Metric.ball (0 : ℂ) r ×ˢ Set.univ) ((volume : Measure ℂ).prod μ') →
        ∃ F : ℂ × (ι → ℂ) → ℂ, Differentiable ℂ F ∧ (∀ z' : ι → ℂ, F (0, z') = g z') ∧
          Integrable (fun p : ℂ × (ι → ℂ) ↦ ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p))
            ((volume : Measure ℂ).prod μ') ∧
          ∫ p : ℂ × (ι → ℂ), ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) * Real.exp (-φ p)
              ∂((volume : Measure ℂ).prod μ') ≤ C * ∫ p in Metric.ball (0 : ℂ) r ×ˢ Set.univ,
              ‖g p.2‖ ^ 2 * Real.exp (-φ p) ∂((volume : Measure ℂ).prod μ') := by
  classical
  refine exists_differentiable_hyperplane_extension_of_dbar_solver (μ' := μ')
    (fun hφ_opt hc hlevi_opt α hα_sm hα_cl hα_int ↦ ?_) hc₀ hr
  obtain ⟨u, hu_sm, hu_dbar, hu_int, -, hu_est⟩ :=
    exists_contDiff_hormander_l2_const (μ := optionPiHaarMeasure μ') hφ_opt hc hlevi_opt
      hα_sm hα_cl hα_int
  exact ⟨u, hu_sm, hu_dbar, hu_int, hu_est⟩

section Witnesses

/-- **Active non-vacuity witness on `Fin 2 → ℂ`** for `Complex.exists_contDiff_hormander_l2`: with
Lebesgue measure `volume`, quadratic weight `bargmannFockWeight 1`, and the nonzero smooth
`∂̄`-closed `(0, 1)`-family `f = fun j _ ↦ if j = 0 then 1 else 0`, the Kohn canonical `C^∞`
solution `u` is nonzero, solves `∂u / ∂(conj z_j) = f j` everywhere, is orthogonal to all entire
Gaussian-square-integrable functions, and satisfies `∫ ‖u z‖² e^{-φ₁ z} ≤ ∫ e^{-φ₁ z}`. -/
theorem exists_contDiff_hormander_l2_ne_zero_fin_two :
    ∃ (f : Fin 2 → (Fin 2 → ℂ) → ℂ) (u : (Fin 2 → ℂ) → ℂ),
      f ≠ 0 ∧ u ≠ 0 ∧ ContDiff ℝ ∞ u ∧
      (∀ z j, conjWirtingerDeriv u z (Pi.single j 1) = f j z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z)) volume ∧
      (∀ h : (Fin 2 → ℂ) → ℂ, Differentiable ℂ h →
        Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z)) volume →
        ∫ z, conj (u z) * h z * Real.exp (-bargmannFockWeight 1 z) = 0) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z) ≤
        ∫ z : Fin 2 → ℂ, Real.exp (-bargmannFockWeight 1 z) := by
  let f : Fin 2 → (Fin 2 → ℂ) → ℂ := fun j _ ↦ if j = 0 then 1 else 0
  have hf_ne : f ≠ 0 := fun hf0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [f] using congr_fun (congr_fun hf0 (0 : Fin 2)) 0)
  have hf_sm : ∀ j, ContDiff ℝ ∞ (f j) := fun j ↦ by
    by_cases hj : j = 0 <;> simp [f, hj, contDiff_const]
  have hf_cl : IsDelBarClosedOn f Set.univ := isDelBarClosedOn_iff.2 fun z _ i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [f, hi, hj]
  have hexp_int : Integrable (fun z : Fin 2 → ℂ ↦ Real.exp (-bargmannFockWeight 1 z)) volume :=
    integrable_exp_neg_bargmannFockWeight one_pos
  have hf_int : ∀ j,
      Integrable (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z)) volume := fun j ↦ by
    by_cases hj : j = 0
    · simpa [f, hj] using hexp_int
    · simp [f, hj]
  obtain ⟨u, hu_sm, hu_dbar, hu_int, hu_orth, hu_est⟩ :=
    exists_contDiff_conjWirtingerDeriv_eq_bargmannFock (μ := volume) one_pos hf_sm hf_cl hf_int
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h1 := hu_dbar 0 (0 : Fin 2)
    rw [hu0, conjWirtingerDeriv_apply] at h1
    simp [f] at h1
  have hsum_eq : (1 : ℝ)⁻¹ *
      ∑ j : Fin 2, ∫ z, ‖f j z‖ ^ 2 * Real.exp (-bargmannFockWeight 1 z) =
      ∫ z : Fin 2 → ℂ, Real.exp (-bargmannFockWeight 1 z) := by
    rw [inv_one, one_mul, Finset.sum_eq_single (0 : Fin 2)
      (fun j _ hj ↦ by simp [f, hj]) (fun h ↦ absurd (Finset.mem_univ (0 : Fin 2)) h)]
    have hf0 : f 0 = fun _ ↦ (1 : ℂ) := rfl
    simp [hf0]
  exact ⟨f, u, hf_ne, hu_ne, hu_sm, hu_dbar, hu_int, hu_orth, hu_est.trans_eq hsum_eq⟩

/-- **Active non-vacuity witness on `ℂ × (Fin 1 → ℂ)`** for
`Complex.exists_differentiable_hyperplane_extension`: extending the constant entire function
`g = 1` from `{0} × (Fin 1 → ℂ)` with respect to the Gaussian weight
`p ↦ ‖p.1‖ ^ 2 + ∑ j : Fin 1, ‖p.2 j‖ ^ 2` produces an entire function `F` satisfying
`F (0, 0) = 1` and finite weighted `L²` integral on `ℂ × (Fin 1 → ℂ)`. -/
theorem exists_differentiable_hyperplane_extension_fin_one :
    ∃ F : ℂ × (Fin 1 → ℂ) → ℂ,
      Differentiable ℂ F ∧ F (0, 0) = 1 ∧
      Integrable (fun p ↦ ‖F p‖ ^ 2 / (1 + ‖p.1‖ ^ 2) *
        Real.exp (-(‖p.1‖ ^ 2 + ∑ j : Fin 1, ‖p.2 j‖ ^ 2)))
        ((volume : Measure ℂ).prod (volume : Measure (Fin 1 → ℂ))) := by
  let φ : ℂ × (Fin 1 → ℂ) → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ∑ j : Fin 1, ‖p.2 j‖ ^ 2
  obtain ⟨C, -, hExt⟩ := exists_differentiable_hyperplane_extension
    (μ' := (volume : Measure (Fin 1 → ℂ))) (c₀ := 1) one_pos (r := 1) one_pos
  have hφ_eq : φ = bargmannFockWeight 1 ∘ (optionPiCLE (Fin 1)).symm := by
    ext p; simp [φ, bargmannFockWeight_def, Fintype.sum_option]
  have hφ_c2 : ContDiff ℝ 2 φ :=
    hφ_eq ▸ (contDiff_bargmannFockWeight 1).comp
      (((optionPiCLE (Fin 1)).symm.contDiff (n := 2)).restrict_scalars ℝ)
  have hφ_levi : ∀ p v : ℂ × (Fin 1 → ℂ),
      1 * (‖v.1‖ ^ 2 + ∑ j : Fin 1, ‖v.2 j‖ ^ 2) ≤ (leviForm φ p v v).re := fun p v ↦ by
    let e := (optionPiCLE (Fin 1)).symm
    have hcomp : leviForm φ p v v = leviForm (bargmannFockWeight 1) (e p) (e v) (e v) := by
      rw [hφ_eq, leviForm_comp_apply (contDiff_bargmannFockWeight 1).contDiffAt
        (e.contDiff (n := 2)).contDiffAt, e.fderiv]; rfl
    rw [hcomp, re_leviForm_bargmannFockWeight_self]; simp [e, Fintype.sum_option]
  have hg_int_all : Integrable (fun p : ℂ × (Fin 1 → ℂ) ↦ ‖(1 : ℂ)‖ ^ 2 * Real.exp (-φ p))
      ((volume : Measure ℂ).prod (volume : Measure (Fin 1 → ℂ))) :=
    ((integrable_optionPiHaarMeasure_iff (volume : Measure (Fin 1 → ℂ))).1
      (integrable_exp_neg_bargmannFockWeight (μ := optionPiHaarMeasure volume)
        (ι := Option (Fin 1)) one_pos)).congr (.of_forall fun p ↦ by simp [hφ_eq])
  obtain ⟨F, hF_diff, hF_ext, hF_int, -⟩ :=
    hExt hφ_c2 hφ_levi (differentiable_const (1 : ℂ)) hg_int_all.integrableOn
  exact ⟨F, hF_diff, hF_ext 0, hF_int⟩

end Witnesses

end Complex
