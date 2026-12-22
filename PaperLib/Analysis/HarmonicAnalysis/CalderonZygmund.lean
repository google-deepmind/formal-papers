module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.CoifmanFefferman
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Doubling
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Dyadic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.HagelsteinParissis
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.LogBMO
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import TauCeti.Analysis.Fourier.RieszTransform.Kernel
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import PaperLib.Analysis.HarmonicAnalysis.Extrapolation
import PaperLib.Analysis.HarmonicAnalysis.SparseDominationA2
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.CalderonZygmund.BoundedMeanOscillation

/-!
# Calderón–Zygmund Operators, Unweighted Theory, Hytönen's $A_2$ Theorem, and Hilbert Sharpness

This module formalizes standard Calderón–Zygmund kernels and operators on finite-dimensional real
inner product spaces, proves the (under standard Lean axioms) unweighted Calderón–Zygmund theory
(weak-$(1,1)$,
strong-$(p,p)$ for $1 < p < \infty$, full $L^p$ extension, and $L^\infty \to \mathrm{BMO}$),
proves Hytönen's sharp $A_2$ weighted theorem under standard Lean axioms via sparse domination,
derives the
Coifman–Fefferman $A_p$ weighted theorem ($1 < p < \infty$) via Rubio de Francia extrapolation,
and provides witnesses under standard Lean axioms (zero operator, Riesz transforms, Hilbert
transform, constant
weights) together with sharp endpoint ($p = 1$, $p = \infty$) and non-$A_2$
($w(x) = \lvert x \rvert$) unboundedness counterexamples for the Hilbert transform.

## Main declarations

* `MeasureTheory.IsStandardCZKernel`, `MeasureTheory.HasCZKernelRep`,
  `MeasureTheory.IsCalderonZygmundOperator`: standard kernels, off-support kernel representations,
  and Calderón–Zygmund operators with full API (`_def`, `_iff`, `.swap`, `.adjoint`, `.smul_id`,
  `_zero`).
* `MeasureTheory.IsCalderonZygmundOperator.exists_weakType_one_one`,
  `MeasureTheory.IsCalderonZygmundOperator.exists_eLpNorm_le`,
  `MeasureTheory.IsCalderonZygmundOperator.exists_strongTypeExtension`,
  `MeasureTheory.IsCalderonZygmundOperator.exists_bmoSeminorm_le`: proved in Lean with standard
  axioms, unweighted
  Calderón–Zygmund weak-$(1,1)$, strong-$(p,p)$, $L^p$ extension, and $L^\infty \to \mathrm{BMO}$
  theorems.
* `MeasureTheory.weighted_L2_bound_const_weight`,
  `MeasureTheory.IsCalderonZygmundOperator.exists_weighted_Lp_bound_const_weight`,
  `MeasureTheory.isCalderonZygmundOperator_rieszTransform`, `MeasureTheory.hilbertTransform`,
  `MeasureTheory.isCalderonZygmundOperator_hilbertTransform`,
  `MeasureTheory.hilbertTransform_comp_hilbertTransform`,
  `MeasureTheory.norm_hilbertTransform_apply`, `MeasureTheory.ae_hilbertTransform_eq_integral`:
  proved under standard Lean axioms, base-case witnesses, Riesz transforms, and canonical Hilbert
  transform on `ℝ`.
* `MeasureTheory.hytonen_sharp_A2_calderonZygmund`: pure-proof under standard Lean axioms of
  Hytönen's sharp
  linear-$[w]_{A_2}$ weighted Calderón–Zygmund theorem.
* `MeasureTheory.IsCalderonZygmundOperator.exists_weighted_Lp_bound`,
  `MeasureTheory.IsCalderonZygmundOperator.exists_weighted_Lp_bound_of_isMuckenhouptWeight`,
  `MeasureTheory.hilbertTransform_weighted_A2_bound`,
  `MeasureTheory.hilbertTransform_weighted_Lp_bound`: proved under standard Lean axioms, weighted
  $A_p$
  Calderón–Zygmund and Hunt–Muckenhoupt–Wheeden theorems via Rubio de Francia extrapolation.
* `MeasureTheory.unitIntervalIndicatorL2`,
  `MeasureTheory.ae_hilbertTransform_unitIntervalIndicator_eq_of_one_lt`,
  `MeasureTheory.not_exists_eLpNorm_one_hilbertTransform_le`,
  `MeasureTheory.not_exists_eLpNorm_top_hilbertTransform_le`,
  `MeasureTheory.not_exists_weighted_L2_hilbertTransform_realPowerWeight_one`: proved in Lean with
  standard axioms, endpoint
  and non-$A_2$ sharpness counterexamples.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Standard Calderón–Zygmund Kernels and Operators -/

section StandardKernel

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [SeminormedAddGroup G]

/-- A kernel `K : V → V → G` on a finite-dimensional real inner product space `V` is a
**standard Calderón–Zygmund kernel** with constants `C₀, C : ℝ≥0` and Hölder exponent
`δ > 0` if `V` is finite-dimensional over `ℝ`, `Function.uncurry K` is strongly measurable,
and `K` satisfies the size estimate `‖K x y‖ ≤ C₀ * dist x y ^ (-n)` (`x ≠ y`,
`n = finrank ℝ V`) together with the two-variable smoothness estimates of exponent `δ`. -/
@[expose] def IsStandardCZKernel (K : V → V → G) (C₀ C : ℝ≥0) (δ : ℝ) : Prop :=
  FiniteDimensional ℝ V ∧ StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧
    (∀ x y, x ≠ y → ‖K x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
    (∀ x y y', 2 * dist y y' < dist x y' →
      ‖K x y - K x y'‖ ≤
        C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ)))) ∧
    (∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K x y - K x' y‖ ≤ C * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))))

/-- Definitional unfolding of `MeasureTheory.IsStandardCZKernel`. -/
theorem isStandardCZKernel_def (K : V → V → G) (C₀ C : ℝ≥0) (δ : ℝ) :
    IsStandardCZKernel K C₀ C δ =
      (FiniteDimensional ℝ V ∧ StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧
        (∀ x y, x ≠ y → ‖K x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
        (∀ x y y', 2 * dist y y' < dist x y' →
          ‖K x y - K x y'‖ ≤
            C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ)))) ∧
        (∀ x x' y, 2 * dist x x' < dist x' y →
          ‖K x y - K x' y‖ ≤
            C * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))))) :=
  rfl

@[simp, grind =]
theorem isStandardCZKernel_iff {K : V → V → G} {C₀ C : ℝ≥0} {δ : ℝ} :
    IsStandardCZKernel K C₀ C δ ↔
      FiniteDimensional ℝ V ∧ StronglyMeasurable (Function.uncurry K) ∧ 0 < δ ∧
        (∀ x y, x ≠ y → ‖K x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ))) ∧
        (∀ x y y', 2 * dist y y' < dist x y' →
          ‖K x y - K x y'‖ ≤
            C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ)))) ∧
        (∀ x x' y, 2 * dist x x' < dist x' y →
          ‖K x y - K x' y‖ ≤
            C * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ)))) :=
  Iff.rfl

/-- The zero kernel is a standard Calderón–Zygmund kernel on any finite-dimensional real inner
product space `V`, for any constants and `δ > 0`. -/
theorem isStandardCZKernel_zero [FiniteDimensional ℝ V] (C₀ C : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) :
    IsStandardCZKernel (0 : V → V → G) C₀ C δ :=
  ⟨inferInstance, stronglyMeasurable_const, hδ,
    fun _ _ _ ↦ by simp only [Pi.zero_apply, norm_zero]; positivity,
    fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity,
    fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩

/-- Monotonicity of `IsStandardCZKernel` in the size and smoothness constants. -/
theorem IsStandardCZKernel.mono {K : V → V → G} {C₀ C C₀' C' : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hC₀ : C₀ ≤ C₀') (hC : C ≤ C') :
    IsStandardCZKernel K C₀' C' δ := by
  rcases hK with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  refine ⟨hfin, hm, hδ,
    fun x y hxy ↦ (hsize x y hxy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC₀) (by positivity)),
    fun x y y' h ↦ (hs₂ x y y' h).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC) (by positivity)),
    fun x x' y h ↦ (hs₁ x x' y h).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC) (by positivity))⟩

/-- Swapping the spatial variables of a standard Calderón–Zygmund kernel preserves all estimates
with identical constants. -/
theorem IsStandardCZKernel.swap {K : V → V → G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) :
    IsStandardCZKernel (fun x y ↦ K y x) C₀ C δ := by
  rcases hK with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  exact ⟨hfin, hm.comp_measurable measurable_swap, hδ,
    fun x y hxy ↦ by simpa only [dist_comm] using hsize y x hxy.symm,
    fun x y y' h ↦ by rw [dist_comm x y'] at h ⊢; exact hs₁ y y' x h,
    fun x x' y h ↦ by rw [dist_comm x' y] at h ⊢; exact hs₂ y x x' h⟩

end StandardKernel

section StandardKernelOps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- Passing to the transposed adjoint kernel `(x, y) ↦ (K y x)†` preserves standard kernel
estimates with identical constants. -/
theorem IsStandardCZKernel.adjoint {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {K : V → V → H →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) :
    IsStandardCZKernel (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) C₀ C δ := by
  rcases hK.swap with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  exact ⟨hfin, ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hm, hδ,
    fun x y hxy ↦ by simpa only [LinearIsometryEquiv.norm_map] using hsize x y hxy,
    fun x y y' h ↦ by simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hs₂ x y y' h,
    fun x x' y h ↦ by
      simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hs₁ x x' y h⟩

/-- Lifting a scalar standard kernel `K : V → V → 𝕜` to `(x, y) ↦ K x y • id_F` preserves
all standard kernel estimates with identical constants. -/
theorem IsStandardCZKernel.smul_id {𝕜 F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {K : V → V → 𝕜} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ) :
    IsStandardCZKernel (fun x y ↦ K x y • ContinuousLinearMap.id ℝ F) C₀ C δ := by
  rcases hK with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  have hle : ∀ c : 𝕜, ‖c • ContinuousLinearMap.id ℝ F‖ ≤ ‖c‖ := fun c ↦ by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le
  exact ⟨hfin, hm.smul_const (ContinuousLinearMap.id ℝ F), hδ,
    fun x y hxy ↦ (hle (K x y)).trans (hsize x y hxy),
    fun x y y' h ↦ by rw [← sub_smul]; exact (hle (K x y - K x y')).trans (hs₂ x y y' h),
    fun x x' y h ↦ by rw [← sub_smul]; exact (hle (K x y - K x' y)).trans (hs₁ x x' y h)⟩

/-- Negative witness: on any nontrivial real inner product space `V` (finite- or
infinite-dimensional), a nonzero constant kernel is never a standard Calderón–Zygmund kernel. -/
theorem not_isStandardCZKernel_const_of_ne_zero [Nontrivial V]
    {G : Type*} [NormedAddCommGroup G] {c : G} (hc : c ≠ 0) (C₀ C : ℝ≥0) (δ : ℝ) :
    ¬ IsStandardCZKernel (fun _ _ : V ↦ c) C₀ C δ := by
  rintro ⟨hfin, _, _, hsize, _, _⟩
  have : FiniteDimensional ℝ V := hfin
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hn_pos : (1 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ)
  let t : ℝ := max (1 / ‖e‖) ((C₀ + 1) / (‖c‖ * ‖e‖))
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h1 : 1 ≤ t * ‖e‖ := (div_le_iff₀ he_pos).mp (le_max_left _ _)
  have h2 : (C₀ : ℝ) + 1 ≤ ‖c‖ * (t * ‖e‖) := by
    have := (div_le_iff₀ (mul_pos hc_pos he_pos)).mp (le_max_right _ _ : _ ≤ t); linarith
  have hbound := hsize (t • e) 0 (smul_ne_zero ht_pos.ne' he)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hbound
  have hle : ‖c‖ ≤ (C₀ : ℝ) * (t * ‖e‖)⁻¹ :=
    hbound.trans (mul_le_mul_of_nonneg_left
      (by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      C₀.coe_nonneg)
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)] at hle; linarith

end StandardKernelOps

section KernelRep

variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An operator `T` on `L²(V; H) → L²(V; G)` has off-support **Calderón–Zygmund kernel
representation** `K` if whenever `f ∈ L²` vanishes a.e. outside a compact set `s`, one has
`T f x = ∫ z, K x z (f z)` for almost every `x ∉ s`. -/
@[expose] def HasCZKernelRep (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    (K : V → V → H →L[ℝ] G) : Prop :=
  ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
    (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z)

/-- Definitional unfolding of `MeasureTheory.HasCZKernelRep`. -/
theorem hasCZKernelRep_def
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    (K : V → V → H →L[ℝ] G) :
    HasCZKernelRep T K =
      (∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
        (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z)) :=
  rfl

@[simp, grind =]
theorem hasCZKernelRep_iff
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} :
    HasCZKernelRep T K ↔
      ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
        (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z) :=
  Iff.rfl

/-- The zero operator has off-support kernel representation by the zero kernel. -/
theorem hasCZKernelRep_zero :
    HasCZKernelRep (0 : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
      (0 : V → V → H →L[ℝ] G) := fun _ _ _ _ ↦ by
  filter_upwards [Lp.coeFn_zero G 2 (volume : Measure V)] with x hx _
  rw [zero_apply, hx]; simp

/-- Negation preserves off-support kernel representations. -/
theorem HasCZKernelRep.neg {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : HasCZKernelRep T K) :
    HasCZKernelRep (-T) (-K) := fun f s hs hf ↦ by
  filter_upwards [hT f s hs hf, Lp.coeFn_neg (T f)] with x hx hneg hxs
  rw [FunLike.coe_neg, Pi.neg_apply, hneg, Pi.neg_apply, hx hxs, ← integral_neg]; rfl

end KernelRep

section CZOperator

variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- A bounded real-linear operator `T : L²(V; H) → L²(V; G)` between Hilbert-space-valued `L²`
spaces is a **Calderón–Zygmund operator** with kernel `K` if `K` is a standard kernel, `T` is
represented off compact supports by `K`, and `T†` is represented off compact supports by
`(x, y) ↦ (K y x)†`. -/
@[expose] def IsCalderonZygmundOperator
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    (K : V → V → H →L[ℝ] G) : Prop :=
  (∃ C₀ C δ, IsStandardCZKernel K C₀ C δ) ∧
    HasCZKernelRep T K ∧
    HasCZKernelRep (ContinuousLinearMap.adjoint T)
      (fun x y ↦ ContinuousLinearMap.adjoint (K y x))

/-- Definitional unfolding of `MeasureTheory.IsCalderonZygmundOperator`. -/
theorem isCalderonZygmundOperator_def
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    (K : V → V → H →L[ℝ] G) :
    IsCalderonZygmundOperator T K =
      ((∃ C₀ C δ, IsStandardCZKernel K C₀ C δ) ∧ HasCZKernelRep T K ∧
        HasCZKernelRep (ContinuousLinearMap.adjoint T)
          (fun x y ↦ ContinuousLinearMap.adjoint (K y x))) :=
  rfl

@[simp, grind =]
theorem isCalderonZygmundOperator_iff
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} :
    IsCalderonZygmundOperator T K ↔
      (∃ C₀ C δ, IsStandardCZKernel K C₀ C δ) ∧ HasCZKernelRep T K ∧
        HasCZKernelRep (ContinuousLinearMap.adjoint T)
          (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) :=
  Iff.rfl

/-- The adjoint of a Calderón–Zygmund operator is a Calderón–Zygmund operator with the
transposed adjoint kernel. -/
theorem IsCalderonZygmundOperator.adjoint
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) :
    IsCalderonZygmundOperator (ContinuousLinearMap.adjoint T)
      (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) := by
  rcases hT with ⟨⟨C₀, C, δ, hK⟩, hrep, hrep'⟩
  exact ⟨⟨C₀, C, δ, hK.adjoint⟩, hrep',
    by simpa only [ContinuousLinearMap.adjoint_adjoint] using hrep⟩

/-- Under standard Lean axioms, witness: the zero operator with the zero kernel is a
Calderón–Zygmund operator. -/
theorem isCalderonZygmundOperator_zero :
    IsCalderonZygmundOperator
      (0 : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
      (0 : V → V → H →L[ℝ] G) := by
  refine ⟨⟨0, 0, 1, isStandardCZKernel_zero 0 0 one_pos⟩, hasCZKernelRep_zero, ?_⟩
  simp only [Pi.zero_apply, map_zero]
  exact hasCZKernelRep_zero (V := V) (H := G) (G := H)

end CZOperator

/-! ### 2. standard Lean axioms Unweighted Calderón–Zygmund Theory -/

section UnweightedCZHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma tendsto_annulus_indicator_Lp {H : Type*} [NormedAddCommGroup H]
    (b : Lp H 2 (volume : Measure V)) (y : V) {ρ : ℝ}
    (hρ : 0 < ρ) (hb : ∀ᵐ z, z ∈ ball y ρ → b z = 0) :
    Tendsto (fun k : ℕ ↦ ((Lp.memLp b).indicator
      (measurableSet_closedBall.diff measurableSet_ball :
        MeasurableSet (closedBall y (ρ + k + 1) \ ball y ρ)).nullMeasurableSet).toLp
      ((closedBall y (ρ + k + 1) \ ball y ρ).indicator b)) atTop (𝓝 b) := by
  let S : ℕ → Set V := fun k ↦ closedBall y (ρ + k + 1) \ ball y ρ
  have hS_m : ∀ k, MeasurableSet (S k) :=
    fun k ↦ measurableSet_closedBall.diff measurableSet_ball
  let bSeq : ℕ → Lp H 2 (volume : Measure V) := fun k ↦
    ((Lp.memLp b).indicator (hS_m k).nullMeasurableSet).toLp ((S k).indicator b)
  have hbSeq_ae : ∀ k, (bSeq k : V → H) =ᵐ[volume] (S k).indicator b := fun k ↦
    ((Lp.memLp b).indicator (hS_m k).nullMeasurableSet).coeFn_toLp
  change Tendsto bSeq atTop (𝓝 b); rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ∫ z, ‖(bSeq k - b : Lp H 2 (volume : Measure V)) z‖ ^ 2)
      atTop (𝓝 0) := by
    have heq : ∀ k, ∫ z, ‖(bSeq k - b : Lp H 2 (volume : Measure V)) z‖ ^ 2 =
        ∫ z, ‖(S k).indicator (b : V → H) z - b z‖ ^ 2 := fun k ↦ integral_congr_ae <| by
      filter_upwards [Lp.coeFn_sub (bSeq k) b, hbSeq_ae k] with z h1 h2
      simp only [h1, Pi.sub_apply, h2]
    simp_rw [heq]; rw [show (0 : ℝ) = ∫ _ : V, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖b z‖ ^ 2)
      (fun k ↦ (((Lp.aestronglyMeasurable b).indicator (hS_m k)).sub
        (Lp.aestronglyMeasurable b)).norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b))
      (fun k ↦ .of_forall fun z ↦ by by_cases hz : z ∈ S k <;> simp [hz]) ?_
    filter_upwards [hb] with z hbz
    by_cases hz : z ∈ ball y ρ
    · simp [show ∀ k, ‖(S k).indicator (b : V → H) z - b z‖ ^ 2 = 0 from fun k ↦ by
        simp [S, hz, hbz hz]]
    · obtain ⟨N, hN⟩ := exists_nat_gt (dist z y)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hmem : z ∈ S k := ⟨by
        rw [mem_closedBall]
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith, hz⟩
      simp [hmem]
  have hnorm_sq : ∀ k, ‖bSeq k - b‖ ^ 2 =
      ∫ z, ‖(bSeq k - b : Lp H 2 (volume : Measure V)) z‖ ^ 2 := fun k ↦ by
    set d : Lp H 2 (volume : Measure V) := bSeq k - b
    rw [Lp.norm_def, ← ENNReal.toReal_pow,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable d), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, Nat.cast_ofNat, one_div, inv_mul_cancel₀ two_ne_zero,
      ENNReal.rpow_one,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable d)).mp
          (Lp.memLp d)).aestronglyMeasurable]
    congr 1; exact lintegral_congr fun z ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
  exact hsqrt.congr fun k ↦ by rw [← hnorm_sq k, Real.sqrt_sq (norm_nonneg _)]

private lemma memLp_two_indicator_compl_ball_kernel [Nontrivial V] {H G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : V → V → H →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {y x : V} {ρ : ℝ} (hx : x ∈ ball y ρ) :
    MemLp ((ball y ρ)ᶜ.indicator (fun z ↦ ‖K x z‖)) 2 (volume : Measure V) := by
  rcases hK with ⟨_, hm, _, hsize, _, _⟩
  have hdx : 0 < ρ - dist x y := sub_pos.mpr (mem_ball.mp hx)
  set d : ℝ := (ρ - dist x y) / 2
  have hd : 0 < d := by positivity
  have hmeas_dom : AEStronglyMeasurable ((ball y ρ)ᶜ.indicator (fun z ↦ ‖K x z‖)) volume :=
    (hm.comp_measurable (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable.indicator
      measurableSet_ball.compl
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_dom]
  have hsub : (ball y ρ)ᶜ ⊆ {z : V | d < dist z x} := fun z hz ↦ by
    simp only [mem_compl_iff, mem_ball, not_lt] at hz
    simp only [mem_ofPred_eq, d]; linarith [dist_triangle z x y, dist_comm z x]
  have hn : (Module.finrank ℝ V : ℝ) < (2 * Module.finrank ℝ V : ℝ) := by
    have : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast Module.finrank_pos (R := ℝ)
    linarith
  have htail : ∫⁻ z in {z : V | d < dist z x},
      ENNReal.ofReal (dist z x ^ (-((2 * Module.finrank ℝ V : ℕ) : ℝ))) < ∞ :=
    (TauCeti.setLIntegral_ofReal_dist_rpow_neg_le
      (fun r hr ↦ by rw [Measure.addHaar_ball volume x (hd.trans hr).le, Real.rpow_natCast,
        mul_comm]) (by push_cast; exact hn) hd).trans_lt
      (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top)
  have hint2 :
      ∫⁻ z, ‖(ball y ρ)ᶜ.indicator (fun w ↦ ‖K x w‖) z‖ₑ ^ (2 : ℝ) < ∞ := by
    have hS_m : MeasurableSet {z : V | d < dist z x} :=
      measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
    refine (?_ : _ ≤ ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∫⁻ z in {z : V | d < dist z x},
        ENNReal.ofReal (dist z x ^ (-((2 * Module.finrank ℝ V : ℕ) : ℝ)))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS_m]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ (ball y ρ)ᶜ
    · have hzd : d < dist z x := hsub hz
      rw [indicator_of_mem hz, indicator_of_mem hzd, Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsz := hsize x z fun h ↦ by subst h; linarith [dist_self x]
      rw [dist_comm] at hsz
      have hsq := mul_le_mul hsz hsz (norm_nonneg _) (by positivity)
      rw [← sq, mul_mul_mul_comm, ← sq, ← Real.rpow_add (hd.trans hzd),
        show -(Module.finrank ℝ V : ℝ) + -(Module.finrank ℝ V : ℝ) =
          -((2 * Module.finrank ℝ V : ℕ) : ℝ) by push_cast; ring] at hsq
      rwa [Real.rpow_two]
    · simp [hz]
  simpa only [ENNReal.toReal_ofNat] using
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hint2.ne

private lemma hasCZKernelRep_on_ball_of_isStandardCZKernel [Nontrivial V] {H G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasCZKernelRep T K)
    (b : Lp H 2 (volume : Measure V)) (y : V) (ρ : ℝ)
    (hb : ∀ᵐ z, z ∈ ball y ρ → b z = 0) :
    ∀ᵐ x, x ∈ ball y ρ → T b x = ∫ z, K x z (b z) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact .of_forall fun x hx ↦ absurd ((ball_eq_empty (x := y)).mpr hρ ▸ hx) (notMem_empty x)
  let S : ℕ → Set V := fun k ↦ closedBall y (ρ + k + 1) \ ball y ρ
  have hS_m : ∀ k, MeasurableSet (S k) :=
    fun k ↦ measurableSet_closedBall.diff measurableSet_ball
  let bSeq : ℕ → Lp H 2 (volume : Measure V) := fun k ↦
    ((Lp.memLp b).indicator (hS_m k).nullMeasurableSet).toLp ((S k).indicator b)
  have hbSeq_ae : ∀ k, (bSeq k : V → H) =ᵐ[volume] (S k).indicator b := fun k ↦
    ((Lp.memLp b).indicator (hS_m k).nullMeasurableSet).coeFn_toLp
  have hT_tend : Tendsto (fun k ↦ T (bSeq k)) atTop (𝓝 (T b)) :=
    (T.continuous.tendsto b).comp (tendsto_annulus_indicator_Lp b y hρ hb)
  obtain ⟨ns, hns, hT_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_tend).exists_seq_tendsto_ae
  have hrep_k : ∀ k, ∀ᵐ x, x ∉ S k → T (bSeq k) x = ∫ z, K x z ((S k).indicator b z) :=
    fun k ↦ by
      have hvan : ∀ᵐ z, z ∉ S k → bSeq k z = 0 := by
        filter_upwards [hbSeq_ae k] with z hz hzk; rw [hz, indicator_of_notMem hzk]
      filter_upwards [hrep (bSeq k) (S k) ((isCompact_closedBall y _).diff isOpen_ball) hvan]
        with x hx hxk
      rw [hx hxk]
      exact integral_congr_ae ((hbSeq_ae k).mono fun z hz ↦ by dsimp only; rw [hz])
  have hint_conv : ∀ x ∈ ball y ρ,
      Tendsto (fun m ↦ ∫ z, K x z ((S (ns m)).indicator b z)) atTop
        (𝓝 (∫ z, K x z (b z))) := by
    intro x hx
    have hK_x_m : StronglyMeasurable (K x) :=
      hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ (ball y ρ)ᶜ.indicator (fun w ↦ ‖K x w‖) z * ‖b z‖)
      (fun m ↦ (ContinuousLinearMap.apply ℝ G).aestronglyMeasurable_comp₂
        ((Lp.aestronglyMeasurable b).indicator (hS_m (ns m))) hK_x_m.aestronglyMeasurable)
      ((memLp_two_indicator_compl_ball_kernel hK hx).integrable_mul (Lp.memLp b).norm)
      (fun m ↦ .of_forall fun z ↦ ?_) ?_
    · by_cases hz : z ∈ S (ns m)
      · rw [indicator_of_mem hz, indicator_of_mem hz.2]
        exact ContinuousLinearMap.le_opNorm (K x z) (b z)
      · rw [indicator_of_notMem hz, map_zero, norm_zero]
        exact mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) z) (norm_nonneg _)
    · filter_upwards [hb] with z hbz
      by_cases hz : z ∈ ball y ρ
      · have h0 : ∀ m, K x z ((S (ns m)).indicator b z) = K x z (b z) := fun m ↦ by
          simp [S, hz, hbz hz]
        simp [h0]
      · obtain ⟨N, hN⟩ := exists_nat_gt (dist z y)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
        have hmem : z ∈ S (ns m) := ⟨by
          rw [mem_closedBall]
          have hnm : (N : ℝ) ≤ ns m := by exact_mod_cast hm.trans (hns.id_le m)
          linarith, hz⟩
        simp [hmem]
  filter_upwards [hT_ae, ae_all_iff.mpr hrep_k] with x hxT hxrep hxball
  have hseq_eq : ∀ m, T (bSeq (ns m)) x = ∫ z, K x z ((S (ns m)).indicator b z) := fun m ↦
    hxrep (ns m) (fun hmem ↦ hmem.2 hxball)
  simp_rw [hseq_eq] at hxT
  exact tendsto_nhds_unique hxT (hint_conv x hxball)

end UnweightedCZHelpers

section UnweightedCZ

/-- **Unweighted Calderón–Zygmund Weak-$(1, 1)$ Theorem** (under standard Lean axioms): every
Calderón–Zygmund
operator `T` on a nontrivial finite-dimensional real inner product space `V` satisfies
`t * volume {x | t < ‖T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ` uniformly for all
`f ∈ L²(V; H)` and `t : ℝ≥0∞`. -/
theorem IsCalderonZygmundOperator.exists_weakType_one_one
    {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) :
    ∃ A : ℝ≥0, ∀ (f : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ := by
  have _ := ‹Nontrivial V›
  rcases hT with ⟨⟨_, _, _, _, hm, hδ, hsize, hs₂, _⟩, hrep, _⟩
  exact T.exists_mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow hm hδ hsize hs₂ hrep

/-- **Unweighted Calderón–Zygmund Strong-$(p, p)$ Theorem** (under standard Lean axioms): for
every `1 < p < ∞`,
every Calderón–Zygmund operator `T` satisfies `eLpNorm (T f) p volume ≤ C * eLpNorm f p volume`
for all `f ∈ L²(V; H)`. -/
theorem IsCalderonZygmundOperator.exists_eLpNorm_le
    {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H 2 (volume : Measure V),
      eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := by
  have _ := ‹Nontrivial V›
  rcases hT with ⟨⟨C₀, C, δ, hK⟩, hrep, hrep'⟩
  rcases hK with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  rcases (IsStandardCZKernel.adjoint
    (⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩ : IsStandardCZKernel K C₀ C δ)) with
    ⟨_, hm', hδ', hsize', hs₂', _⟩
  exact T.exists_eLpNorm_le_of_norm_sub_le_mul_rpow hm hm' hδ hδ' hsize hsize' hs₂ hs₂'
    hrep hrep' hp hp_top

variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Unweighted Calderón–Zygmund Full $L^p$ Extension Theorem** (under standard Lean axioms):
for every `1 < p < ∞`, every Calderón–Zygmund operator `T` extends uniquely to a bounded
real-linear operator `S : Lp H p volume →L[ℝ] Lp G p volume` agreeing a.e. with `T` on
`L² ∩ L^p`. -/
theorem IsCalderonZygmundOperator.exists_strongTypeExtension
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (C : ℝ≥0) (S : Lp H p (volume : Measure V) →L[ℝ] Lp G p (volume : Measure V)),
      ‖S‖ ≤ C ∧ ∀ (f : Lp H 2 (volume : Measure V)) (hf : MemLp f p volume),
        (S (hf.toLp f) : V → G) =ᵐ[volume] T f := by
  obtain ⟨C, hC⟩ := hT.exists_eLpNorm_le hp hp_top
  have hC' : ∀ f : Lp H 2 (volume : Measure V), MemLp f p volume →
      eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := fun f _ ↦ hC f
  exact ⟨C, T.strongTypeExtension C hC', T.norm_strongTypeExtension_le C hC',
    fun f hf ↦ T.strongTypeExtension_apply_of_memLp C hC' hp_top f hf⟩

/-- **Unweighted Calderón–Zygmund $L^\infty \to \mathrm{BMO}$ Theorem** (in Lean with standard
axioms): every
Calderón–Zygmund operator `T` maps `L² ∩ L^∞` into `BMO` with
`TauCeti.bmoSeminorm (T f) volume ≤ C * eLpNorm f ∞ volume`. -/
theorem IsCalderonZygmundOperator.exists_bmoSeminorm_le
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) :
    ∃ C : ℝ≥0, ∀ f : Lp H 2 (volume : Measure V),
      TauCeti.bmoSeminorm (T f) volume ≤ C * eLpNorm f ∞ volume := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, hrep, _⟩
  rcases hK with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  let A : ℝ≥0∞ := volume (ball (0 : V) 1)
  let B : ℝ≥0∞ := C₁ * A * ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))
  have hB_fin : B ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top
  have hHorm :
      ∀ x x' : V, ∫⁻ y in {y | 2 * dist x x' < dist y x'}, ‖K x y - K x' y‖ₑ ≤ B :=
    fun x x' ↦ TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow (K := fun y u ↦ K u y)
      (fun r hr ↦ by rw [Measure.addHaar_closedBall volume x' hr.le, Real.rpow_natCast, mul_comm])
      hδ (fun y hy ↦ by rw [dist_comm y x'] at hy ⊢; exact hs₁ x x' y hy)
  have hK_meas : ∀ x : V, AEStronglyMeasurable (K x) volume := fun x ↦
    (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hrep_ball :=
    hasCZKernelRep_on_ball_of_isStandardCZKernel ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩ hrep
  let M : ℝ≥0∞ :=
    2 * ((5 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + B)
  have hM_fin : M ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)) eNorm_ne_top, hB_fin⟩)
  refine ⟨M.toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM_fin]
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  have hball_ae : (ball c r : Set V) =ᵐ[volume] closedBall c r := by
    rcases le_or_gt r 0 with hr | hr
    · rcases eq_or_lt_of_le hr with rfl | hr_lt
      · rw [ball_zero, closedBall_zero]; exact (ae_eq_empty.mpr (measure_singleton c)).symm
      · rw [ball_eq_empty.mpr hr, closedBall_eq_empty.mpr hr_lt]
    · exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty],
        by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume c r⟩
  rw [Measure.restrict_congr_set hball_ae]
  exact T.setLAverage_enorm_sub_setAverage_le_of_hormander hK_meas hHorm hrep_ball f c r

end UnweightedCZ

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses, Riesz Transforms, and Hilbert Transform
-/

section BaseCaseWitnesses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma isDoublingMeasureWith_volume :
    IsDoublingMeasureWith (2 ^ Module.finrank ℝ V) (volume : Measure V) := fun x r hr ↦ by
  rw [Measure.addHaar_closedBall_mul volume x zero_le_two hr.le,
    Measure.addHaar_closedBall_center volume x, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]
  exact le_of_eq (by push_cast; rfl)

private lemma volume_ball_pos_lt_top (x : V) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure V) (ball x r) ∧ (volume : Measure V) (ball x r) < ∞ :=
  ⟨isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩, measure_ball_lt_top⟩

private lemma rpow_lintegral_rpow_mul_const {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc_top : c < ∞) (g : Lp E 2 (volume : Measure V)) :
    (∫⁻ x, ‖g x‖ₑ ^ p * c) ^ (1 / p) =
      eLpNorm g (ENNReal.ofReal p) volume * c ^ (1 / p) := by
  rw [lintegral_mul_const' _ _ hc_top.ne,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable g), ENNReal.toReal_ofReal hp.le]

/-- The Muckenhoupt $A_p$ characteristic of a positive finite constant weight on a
finite-dimensional real inner product space equals `1`. -/
theorem muckenhouptConst_const_volume {p : ℝ} (hp : 1 < p) {c : ℝ≥0∞} (hc₀ : 0 < c)
    (hc_top : c < ∞) :
    muckenhouptConst (volume : Measure V) p (fun _ ↦ c) = 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine le_antisymm
    ((muckenhouptConst_le_of_isMuckenhouptOneWith (isMuckenhouptOneWith_one_const volume c)
      (.of_forall fun _ ↦ ⟨hc₀, hc_top⟩) hp).trans_eq ENNReal.coe_one) ?_
  have hle := mul_rpow_setLAverage_le_muckenhouptConst (volume : Measure V) p (fun _ ↦ c)
    (0 : V) zero_lt_one
  obtain ⟨hpos, hlt⟩ := volume_ball_pos_lt_top (0 : V) zero_lt_one
  have havg : ∀ a : ℝ≥0∞, ⨍⁻ _ in ball (0 : V) 1, a ∂volume = a := fun a ↦ by
    rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hpos.ne' hlt.ne]
  rw [havg c, havg (c ^ (-(1 / (p - 1)))), ← ENNReal.rpow_mul,
    show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'], ENNReal.rpow_neg_one,
    ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne] at hle
  exact hle

/-- Base case (under standard Lean axioms) of Hytönen's sharp $A_2$ inequality at any constant
weight `w ≡ c` (`0 < c < ∞`), proved directly from `T.le_opENorm` with constant `‖T‖ₑ`. -/
theorem weighted_L2_bound_const_weight {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) (f : Lp H 2 (volume : Measure V)) :
    (∫⁻ x, ‖T f x‖ₑ ^ (2 : ℝ) * c) ^ ((1 : ℝ) / 2) ≤
      ‖T‖ₑ * muckenhouptConst (volume : Measure V) 2 (fun _ ↦ c) *
        (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * c) ^ ((1 : ℝ) / 2) := by
  rw [muckenhouptConst_const_volume one_lt_two hc₀ hc_top, mul_one,
    rpow_lintegral_rpow_mul_const two_pos hc_top (T f),
    rpow_lintegral_rpow_mul_const two_pos hc_top f, ENNReal.ofReal_ofNat,
    ← Lp.eNorm_def, ← Lp.eNorm_def, ← mul_assoc]
  exact mul_le_mul_left (T.le_opENorm f) _

/-- Base case (under standard Lean axioms) of the Coifman–Fefferman $A_p$ weighted
Calderón–Zygmund bound at constant weights `w ≡ c` (`0 < c < ∞`) for every `1 < p < ∞`. -/
theorem IsCalderonZygmundOperator.exists_weighted_Lp_bound_const_weight [Nontrivial V]
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (c : ℝ≥0∞), 0 < c → c < ∞ →
      ∀ f : Lp H 2 (volume : Measure V),
        (∫⁻ x, ‖T f x‖ₑ ^ p * c) ^ (1 / p) ≤
          (C : ℝ≥0∞) * muckenhouptConst (volume : Measure V) p (fun _ ↦ c) *
            (∫⁻ x, ‖f x‖ₑ ^ p * c) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC⟩ := hT.exists_eLpNorm_le
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp)
    ENNReal.ofReal_ne_top
  refine ⟨C, fun c hc₀ hc_top f ↦ ?_⟩
  rw [muckenhouptConst_const_volume hp hc₀ hc_top, mul_one,
    rpow_lintegral_rpow_mul_const hp_pos hc_top (T f),
    rpow_lintegral_rpow_mul_const hp_pos hc_top f, ← mul_assoc]
  exact mul_le_mul_left (hC f) _

/-- The Riesz kernel `(x, y) ↦ TauCeti.rieszKernel v (x - y)` is a standard scalar
Calderón–Zygmund kernel with exponent `δ = 1`. -/
theorem isStandardCZKernel_rieszKernel (v : V) :
    IsStandardCZKernel (fun x y : V ↦ TauCeti.rieszKernel v (x - y))
      (TauCeti.rieszConst V * ‖v‖).toNNReal
      (TauCeti.rieszConst V * ((Module.finrank ℝ V + 2) * 4 ^ (Module.finrank ℝ V + 1)) *
        ‖v‖).toNNReal 1 := by
  set n := Module.finrank ℝ V
  set c := TauCeti.rieszConst V
  have hc : 0 ≤ c := TauCeti.rieszConst_nonneg V
  have hodd : ∀ z : V, TauCeti.rieszKernel v (-z) = -TauCeti.rieszKernel v z := fun z ↦ by
    simp only [TauCeti.rieszKernel_apply, inner_neg_left, norm_neg]; ring
  have hs₂ : ∀ x y y' : V, 2 * dist y y' < dist x y' →
      ‖TauCeti.rieszKernel v (x - y) - TauCeti.rieszKernel v (x - y')‖ ≤
        (c * ((n + 2) * 4 ^ (n + 1)) * ‖v‖).toNNReal *
          (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((n : ℝ) + 1))) := fun x y y' h ↦ by
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity), Real.rpow_one,
      Real.rpow_neg dist_nonneg, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, dist_eq_norm, dist_eq_norm]
    have hab : (x - y) - (x - y') = y' - y := by abel
    have h' : 2 * ‖(x - y) - (x - y')‖ < ‖x - y'‖ := by
      rwa [hab, norm_sub_rev, ← dist_eq_norm, ← dist_eq_norm]
    refine (TauCeti.abs_rieszKernel_sub_le v h').trans_eq ?_
    rw [hab, norm_sub_rev, div_eq_mul_inv]; ring
  refine ⟨inferInstance, ((TauCeti.measurable_rieszKernel v).comp
      (measurable_fst.sub measurable_snd)).stronglyMeasurable, one_pos, fun x y _ ↦ ?_, hs₂,
    fun x x' y h ↦ ?_⟩
  · rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity), Real.rpow_neg dist_nonneg,
      Real.rpow_natCast, dist_eq_norm, ← div_eq_mul_inv]
    exact TauCeti.abs_rieszKernel_le v (x - y)
  · dsimp only
    rw [← neg_sub y x, ← neg_sub y x', hodd, hodd, neg_sub_neg, norm_sub_rev, dist_comm x' y]
    exact hs₂ y x x' (by rwa [dist_comm y x'])

/-- Under standard Lean axioms, witness: on any finite-dimensional real inner product space `V`
and complex Hilbert
space `F`, `(TauCeti.rieszTransform F v).restrictScalars ℝ` is a Calderón–Zygmund operator with
kernel `(x, y) ↦ TauCeti.rieszKernel v (x - y) • id_F`. -/
theorem isCalderonZygmundOperator_rieszTransform {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (v : V) :
    let := InnerProductSpace.rclikeToReal ℂ F
    IsCalderonZygmundOperator ((TauCeti.rieszTransform F v).restrictScalars ℝ)
      (fun x y ↦ TauCeti.rieszKernel v (x - y) • ContinuousLinearMap.id ℝ F) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have hrep : HasCZKernelRep ((TauCeti.rieszTransform F v).restrictScalars ℝ)
      (fun x y ↦ TauCeti.rieszKernel v (x - y) • ContinuousLinearMap.id ℝ F) :=
    fun f s hs hf ↦ by
      filter_upwards [TauCeti.ae_rieszTransform_eq_integral v f hs hf] with x hx hxs
      simpa only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
        ContinuousLinearMap.id_apply] using hx hxs
  have hadj_T : ContinuousLinearMap.adjoint ((TauCeti.rieszTransform F v).restrictScalars ℝ) =
      -((TauCeti.rieszTransform F v).restrictScalars ℝ) := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hre : ∀ u w : Lp F 2 (volume : Measure V),
        inner ℝ u w = Complex.re (inner ℂ u w) := fun u w ↦ by
      rw [L2.inner_def, L2.inner_def]
      exact Complex.reCLM.integral_comp_comm (L2.integrable_inner u w)
    rw [hre, hre, ContinuousLinearMap.coe_restrictScalars', FunLike.coe_neg, Pi.neg_apply,
      ContinuousLinearMap.coe_restrictScalars',
      ← ContinuousLinearMap.adjoint_inner_left (TauCeti.rieszTransform F v),
      TauCeti.adjoint_rieszTransform, FunLike.coe_neg, Pi.neg_apply]
  have hadj_K : (fun x y : V ↦ ContinuousLinearMap.adjoint
      (TauCeti.rieszKernel v (y - x) • ContinuousLinearMap.id ℝ F)) =
      -(fun x y : V ↦ TauCeti.rieszKernel v (x - y) • ContinuousLinearMap.id ℝ F) := by
    ext x y z
    have hodd : TauCeti.rieszKernel v (y - x) = -TauCeti.rieszKernel v (x - y) := by
      simp only [TauCeti.rieszKernel_apply, ← neg_sub x y, inner_neg_left, norm_neg]; ring
    rw [map_smul, ContinuousLinearMap.adjoint_id, hodd, neg_smul]; rfl
  exact ⟨⟨_, _, _, (isStandardCZKernel_rieszKernel v).smul_id⟩, hrep,
    by rw [hadj_T, hadj_K]; exact hrep.neg⟩

end BaseCaseWitnesses

section HilbertTransform

/-- The canonical **Hilbert transform** on `L²(ℝ; ℂ)`, defined as the one-dimensional Riesz
transform in the unit direction `1 : ℝ`. -/
@[expose] noncomputable def hilbertTransform :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.rieszTransform ℂ (1 : ℝ)

/-- Definitional unfolding of `MeasureTheory.hilbertTransform`. -/
theorem hilbertTransform_def : hilbertTransform = TauCeti.rieszTransform ℂ (1 : ℝ) := rfl

/-- The one-dimensional Riesz kernel in direction `1` is `(π * z)⁻¹`. -/
theorem rieszKernel_real_one (z : ℝ) : TauCeti.rieszKernel (1 : ℝ) z = (Real.pi * z)⁻¹ := by
  rw [TauCeti.rieszKernel_real, one_div]

/-- Under standard Lean axioms, witness: `hilbertTransform.restrictScalars ℝ` is a
Calderón–Zygmund operator with
kernel `(x, y) ↦ (π * (x - y))⁻¹ • id_ℂ`. -/
theorem isCalderonZygmundOperator_hilbertTransform :
    IsCalderonZygmundOperator (hilbertTransform.restrictScalars ℝ)
      (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
  simpa only [hilbertTransform_def, rieszKernel_real_one] using
    isCalderonZygmundOperator_rieszTransform (V := ℝ) (F := ℂ) (1 : ℝ)

/-- The Hilbert transform satisfies `H ∘ H = -id` on `L²(ℝ; ℂ)`. -/
theorem hilbertTransform_comp_hilbertTransform :
    hilbertTransform ∘L hilbertTransform =
      -ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  simpa [hilbertTransform_def] using
    TauCeti.sum_rieszTransform_compL_rieszTransform (F := ℂ) (OrthonormalBasis.singleton Unit ℝ)

/-- The Hilbert transform is an `L²`-isometry: `‖hilbertTransform f‖ = ‖f‖`. -/
theorem norm_hilbertTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖hilbertTransform f‖ = ‖f‖ := by
  simp [hilbertTransform_def]

/-- Off-support singular integral formula for the Hilbert transform: if `f ∈ L²(ℝ; ℂ)`
vanishes a.e. outside a compact set `s`, then `H f x = ∫ y, (π * (x - y))⁻¹ • f y` for a.e.
`x ∉ s`. -/
theorem ae_hilbertTransform_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) {s : Set ℝ}
    (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s →
      hilbertTransform f x = ∫ y, ((Real.pi * (x - y))⁻¹ : ℝ) • f y := by
  filter_upwards [TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) f hs hf] with x hx hxs
  simpa only [hilbertTransform_def, rieszKernel_real_one] using hx hxs

/-- Weak-$(1, 1)$ inequality for the Hilbert transform (under standard Lean axioms). -/
theorem exists_weakType_one_one_hilbertTransform :
    ∃ A : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ≥0∞),
      t * volume {x | t < ‖hilbertTransform f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ :=
  isCalderonZygmundOperator_hilbertTransform.exists_weakType_one_one

/-- M. Riesz strong-$(p, p)$ inequality for the Hilbert transform on `L² ∩ L^p` (`1 < p < ∞`,
in standard Lean axioms). -/
theorem exists_eLpNorm_hilbertTransform_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (hilbertTransform f) p volume ≤ C * eLpNorm f p volume :=
  isCalderonZygmundOperator_hilbertTransform.exists_eLpNorm_le hp hp_top

/-- Full $L^p$ extension of the Hilbert transform for `1 < p < ∞` (under standard Lean axioms). -/
theorem exists_strongTypeExtension_hilbertTransform {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (C : ℝ≥0)
      (S : Lp ℂ p (volume : Measure ℝ) →L[ℝ] Lp ℂ p (volume : Measure ℝ)),
      ‖S‖ ≤ C ∧ ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : MemLp f p volume),
        (S (hf.toLp f) : ℝ → ℂ) =ᵐ[volume] hilbertTransform f :=
  isCalderonZygmundOperator_hilbertTransform.exists_strongTypeExtension hp hp_top

/-- $L^\infty \to \mathrm{BMO}$ bound for the Hilbert transform (under standard Lean axioms). -/
theorem exists_bmoSeminorm_hilbertTransform_le :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      TauCeti.bmoSeminorm (hilbertTransform f) volume ≤ C * eLpNorm f ∞ volume :=
  isCalderonZygmundOperator_hilbertTransform.exists_bmoSeminorm_le

end HilbertTransform

/-! ### 4. Hytönen's Sharp $A_2$ Theorem and Coifman–Fefferman $A_p$ Extrapolation -/

section HytonenSharpA2

/-- **Hytönen's Sharp $A_2$ Weighted Calderón–Zygmund Theorem** (Hytönen 2012, Ann. of Math.
175, 1473–1506; cf. Coifman–Fefferman 1974): for every Calderón–Zygmund operator `T` on a
nontrivial finite-dimensional real inner product space `V`, there exists a constant `C : ℝ≥0`
depending only on `T` and `K` such that for every Muckenhoupt $A_2$ weight `w` and every
`f ∈ L²(V)`, the weighted $L²(w)$ norm satisfies the linear-$[w]_{A_2}$ bound
`(∫⁻ x, ‖T f x‖ₑ ^ 2 * w x) ^ (1 / 2) ≤`
`C * [w]_{A_2} * (∫⁻ x, ‖f x‖ₑ ^ 2 * w x) ^ (1 / 2)`. -/
theorem hytonen_sharp_A2_calderonZygmund
    {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) :
    ∃ C : ℝ≥0, ∀ (w : V → ℝ≥0∞), IsMuckenhouptWeight (volume : Measure V) 2 w →
      ∀ f : Lp H 2 (volume : Measure V),
        (∫⁻ x, ‖T f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) * muckenhouptConst (volume : Measure V) 2 w *
            (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  obtain ⟨A_T, hweak⟩ := hT.exists_weakType_one_one
  rcases hT with ⟨⟨_, _, _, _, hm, hδ, hsize, _, hs₁⟩, hrep, _⟩
  exact hytonen_sharp_A2_of_standardKernel T hm hδ hsize hs₁ hrep hweak

end HytonenSharpA2

section WeightedCorollaries

variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Coifman–Fefferman Weighted $A_p$ Calderón–Zygmund Theorem** (`1 < p < ∞`, monotone
bound-function form): proved from Hytönen's sharp $A_2$ theorem via Rubio de Francia universal
extrapolation (`MeasureTheory.rubio_de_francia_extrapolation`). -/
theorem IsCalderonZygmundOperator.exists_weighted_Lp_bound
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) {p : ℝ} (hp : 1 < p) :
    ∃ N : ℝ≥0 → ℝ≥0, Monotone N ∧
      ∀ (w : V → ℝ≥0∞) (κ : ℝ≥0), IsMuckenhouptWeight (volume : Measure V) p w →
        muckenhouptConst (volume : Measure V) p w ≤ κ →
        ∀ f : Lp H 2 (volume : Measure V),
          (∫⁻ x, ‖T f x‖ₑ ^ p * w x) ^ (1 / p) ≤
            (N κ : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := by
  obtain ⟨C, hC⟩ := hytonen_sharp_A2_calderonZygmund T hT
  let N₀ : ℝ≥0 → ℝ≥0 := fun κ ↦ C * κ
  refine ⟨extrapolationBound (2 ^ Module.finrank ℝ V) 2 p N₀,
    extrapolationBound_mono _ 2 p (fun _ _ h ↦ mul_le_mul_right h C), fun w κ hw hκ f ↦ ?_⟩
  refine rubio_de_francia_extrapolation isDoublingMeasureWith_volume volume_ball_pos_lt_top
    one_lt_two hp N₀ (Lp.aestronglyMeasurable (T f)).eNorm (Lp.aestronglyMeasurable f).eNorm
    (fun w₀ κ₀ hw₀ hκ₀ ↦ (hC w₀ hw₀ f).trans ?_) hw hκ
  dsimp [N₀]
  exact mul_le_mul_left (mul_le_mul_right hκ₀ (C : ℝ≥0∞)) _

/-- **Coifman–Fefferman Weighted $A_p$ Calderón–Zygmund Theorem** for a fixed $A_p$ weight
`w`. -/
theorem IsCalderonZygmundOperator.exists_weighted_Lp_bound_of_isMuckenhouptWeight
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    {p : ℝ} (hp : 1 < p)
    {w : V → ℝ≥0∞} (hw : IsMuckenhouptWeight (volume : Measure V) p w) :
    ∃ C : ℝ≥0, ∀ f : Lp H 2 (volume : Measure V),
      (∫⁻ x, ‖T f x‖ₑ ^ p * w x) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := by
  obtain ⟨N, _, hN⟩ := hT.exists_weighted_Lp_bound hp
  set κ : ℝ≥0 := (muckenhouptConst (volume : Measure V) p w).toNNReal
  exact ⟨N κ, hN w κ hw (ENNReal.coe_toNNReal (isMuckenhouptWeight_iff.mp hw).2.2.ne).symm.le⟩

end WeightedCorollaries

/-- **Hunt–Muckenhoupt–Wheeden Sharp $A_2$ Bound for the Hilbert Transform**: linear-$[w]_{A_2}$
weighted $L^2(w)$ estimate for `hilbertTransform`. -/
theorem hilbertTransform_weighted_A2_bound :
    ∃ C : ℝ≥0, ∀ (w : ℝ → ℝ≥0∞),
      IsMuckenhouptWeight (volume : Measure ℝ) 2 w →
      ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) * muckenhouptConst (volume : Measure ℝ) 2 w *
            (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) :=
  hytonen_sharp_A2_calderonZygmund (hilbertTransform.restrictScalars ℝ)
    isCalderonZygmundOperator_hilbertTransform

/-- **Hunt–Muckenhoupt–Wheeden Weighted $A_p$ Bound for the Hilbert Transform**
(`1 < p < ∞`). -/
theorem hilbertTransform_weighted_Lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ N : ℝ≥0 → ℝ≥0, Monotone N ∧
      ∀ (w : ℝ → ℝ≥0∞) (κ : ℝ≥0),
        IsMuckenhouptWeight (volume : Measure ℝ) p w →
        muckenhouptConst (volume : Measure ℝ) p w ≤ κ →
        ∀ f : Lp ℂ 2 (volume : Measure ℝ),
          (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ p * w x) ^ (1 / p) ≤
            (N κ : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) :=
  isCalderonZygmundOperator_hilbertTransform.exists_weighted_Lp_bound hp

/-! ### 5. Sharpness Counterexamples (under standard Lean axioms) for the Hilbert Transform -/

section HilbertSharpness

/-- The indicator function `1_{[0, 1]}` as an element of `L²(ℝ; ℂ)`, witnessing endpoint
(`p = 1`, `p = ∞`) and non-$A_2$ (`w(x) = \lvert x \rvert`) unboundedness of
`hilbertTransform`. -/
@[expose] noncomputable def unitIntervalIndicatorL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)).toLp ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ))

/-- Definitional unfolding of `MeasureTheory.unitIntervalIndicatorL2`. -/
theorem unitIntervalIndicatorL2_def :
    unitIntervalIndicatorL2 =
      (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet (1 : ℂ)
        (Or.inr measure_Icc_lt_top.ne)).toLp
          ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)) :=
  rfl

/-- Almost-everywhere representative of `unitIntervalIndicatorL2`. -/
theorem coeFn_unitIntervalIndicatorL2 :
    (unitIntervalIndicatorL2 : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) :=
  (memLp_indicator_const (μ := (volume : Measure ℝ)) 2
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)).coeFn_toLp

/-- Exact formula for `hilbertTransform unitIntervalIndicatorL2` on `(1, ∞)`: for almost every
`x > 1`, `H(1_{[0, 1]})(x) = π⁻¹ * log (x / (x - 1))`. -/
theorem ae_hilbertTransform_unitIntervalIndicator_eq_of_one_lt :
    ∀ᵐ x : ℝ, 1 < x →
      hilbertTransform unitIntervalIndicatorL2 x =
        ((Real.pi⁻¹ * Real.log (x / (x - 1)) : ℝ) : ℂ) := by
  have h : unitIntervalIndicatorL2 =
      indicatorConstLp (s := Set.Icc (0 : ℝ) 1) 2 measurableSet_Icc measure_Icc_lt_top.ne (1 : ℂ) :=
    rfl
  filter_upwards [TauCeti.ae_rieszTransform_indicatorConstLp_eq_log_smul (F := ℂ) 1
    (zero_le_one : (0 : ℝ) ≤ 1) 1] with x hx hx1
  rw [hilbertTransform_def, h]
  simpa [one_div, Complex.real_smul] using hx (fun h ↦ by linarith [h.2])

private lemma setLIntegral_Ioi_one_inv_eq_top :
    ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal x⁻¹ = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let R : ℝ := Real.exp ((M : ℝ) + 1)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.uIcc 1 R) := by
    rw [Set.uIcc_of_le hR_gt.le]
    exact continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx.1).ne'
  calc (M : ℝ≥0∞) ≤ ENNReal.ofReal ((M : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (∫ x in Set.Ioc 1 R, x⁻¹) := by
        rw [← intervalIntegral.integral_of_le hR_gt.le,
          integral_inv_of_pos zero_lt_one (zero_lt_one.trans hR_gt), div_one, Real.log_exp]
    _ = ∫⁻ x in Set.Ioc 1 R, ENNReal.ofReal x⁻¹ :=
        ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable).1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            inv_nonneg.mpr (by linarith [hx.1]))
    _ ≤ ∫⁻ x in Set.Ioi 1, ENNReal.ofReal x⁻¹ := lintegral_mono_set Set.Ioc_subset_Ioi_self

private lemma enorm_ofReal_complex (r : ℝ) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal |r| := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

private lemma ae_inv_le_enorm_hilbertTransform_unitIntervalIndicator :
    ∀ᵐ x : ℝ, x ∈ Set.Ioi (1 : ℝ) →
      ENNReal.ofReal (Real.pi⁻¹ * x⁻¹) ≤
        ‖hilbertTransform unitIntervalIndicatorL2 x‖ₑ := by
  filter_upwards [ae_hilbertTransform_unitIntervalIndicator_eq_of_one_lt] with x hx hx1
  have hx1' : 1 < x := mem_Ioi.mp hx1
  have hlog : x⁻¹ ≤ Real.log (x / (x - 1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (sub_pos.mpr hx1'))
    rwa [show 1 - (x / (x - 1))⁻¹ = x⁻¹ by
      rw [inv_div]; field_simp [(by linarith : x ≠ 0)]; ring] at h
  have hle : Real.pi⁻¹ * x⁻¹ ≤ Real.pi⁻¹ * Real.log (x / (x - 1)) :=
    mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr Real.pi_pos.le)
  rw [hx hx1', enorm_ofReal_complex, abs_of_nonneg (le_trans (by positivity) hle)]
  exact ENNReal.ofReal_le_ofReal hle

/-- The Hilbert transform of `1_{[0, 1]}` does not lie in `L¹(ℝ)`: its `L¹` seminorm is
`∞`. -/
theorem eLpNorm_one_hilbertTransform_unitIntervalIndicator_eq_top :
    eLpNorm (hilbertTransform unitIntervalIndicatorL2) 1 volume = ∞ :=
  not_lt_top_iff.1 fun h ↦
    TauCeti.not_integrable_rieszTransform_indicatorConstLp (F := ℂ) one_ne_zero
      (zero_lt_one : (0 : ℝ) < 1) (one_ne_zero : (1 : ℂ) ≠ 0)
      (memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 h))

/-- **Endpoint sharpness (`p = 1`)**: the Hilbert transform is NOT bounded from `L¹` to `L¹`
on `L²(ℝ; ℂ)`. -/
theorem not_exists_eLpNorm_one_hilbertTransform_le :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (hilbertTransform f) 1 volume ≤ C * eLpNorm f 1 volume :=
  TauCeti.not_exists_eLpNorm_one_rieszTransform_real_le one_ne_zero

/-- The Hilbert transform of `1_{[0, 1]}` is essentially unbounded: its `L^∞` seminorm is
`∞`. -/
theorem eLpNorm_top_hilbertTransform_unitIntervalIndicator_eq_top :
    eLpNorm (hilbertTransform unitIntervalIndicatorL2) ∞ volume = ∞ :=
  TauCeti.eLpNorm_top_rieszTransform_indicatorConstLp_eq_top one_ne_zero
    (zero_lt_one : (0 : ℝ) < 1) one_ne_zero

/-- **Endpoint sharpness (`p = ∞`)**: the Hilbert transform is NOT bounded from `L^∞` to `L^∞`
on `L²(ℝ; ℂ)`. -/
theorem not_exists_eLpNorm_top_hilbertTransform_le :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (hilbertTransform f) ∞ volume ≤ C * eLpNorm f ∞ volume :=
  TauCeti.not_exists_eLpNorm_top_rieszTransform_real_le one_ne_zero

/-- For the non-$A_2$ power weight `realPowerWeight 1` (`w(x) = \lvert x \rvert`), the weighted
`L²(w)` integral of `hilbertTransform unitIntervalIndicatorL2` diverges to `∞`. -/
theorem lintegral_sq_hilbertTransform_mul_realPowerWeight_one_eq_top :
    ∫⁻ x, ‖hilbertTransform unitIntervalIndicatorL2 x‖ₑ ^ (2 : ℝ) *
        realPowerWeight 1 x = ∞ := by
  refine top_le_iff.mp ?_
  calc ∞ = ENNReal.ofReal (Real.pi⁻¹ ^ 2) *
          ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal x⁻¹ := by
        rw [setLIntegral_Ioi_one_inv_eq_top,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr Real.pi_pos))).ne']
    _ = ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (Real.pi⁻¹ ^ 2 * x⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
          (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ ≤ ∫⁻ x in Set.Ioi (1 : ℝ),
          ‖hilbertTransform unitIntervalIndicatorL2 x‖ₑ ^ (2 : ℝ) *
            realPowerWeight 1 x := by
        refine setLIntegral_mono_ae' measurableSet_Ioi ?_
        filter_upwards [ae_inv_le_enorm_hilbertTransform_unitIntervalIndicator] with x hx hx1
        have hx0 : (0 : ℝ) < x := zero_lt_one.trans (mem_Ioi.mp hx1)
        rw [realPowerWeight_apply, ENNReal.rpow_one, Real.eNorm_eq_ofReal_abs, abs_of_pos hx0]
        refine (?_ :
            _ ≤ ENNReal.ofReal (Real.pi⁻¹ * x⁻¹) ^ (2 : ℝ) * ENNReal.ofReal x).trans
          (mul_le_mul_left (ENNReal.rpow_le_rpow (hx hx1) (by norm_num)) _)
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_two, mul_pow]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hx0.ne']))
    _ ≤ ∫⁻ x,
          ‖hilbertTransform unitIntervalIndicatorL2 x‖ₑ ^ (2 : ℝ) * realPowerWeight 1 x :=
        setLIntegral_le_lintegral _ _

/-- **$A_2$-weight sharpness**: `realPowerWeight 1` (`w(x) = \lvert x \rvert`) does not belong to
$A_2(\mathbb{R})$, and the Hilbert transform fails to satisfy any weighted $L^2(w)$ bound for
it. -/
theorem not_exists_weighted_L2_hilbertTransform_realPowerWeight_one :
    ¬ IsMuckenhouptWeight (volume : Measure ℝ) 2 (realPowerWeight 1) ∧
      ¬ ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        (∫⁻ x, ‖hilbertTransform f x‖ₑ ^ (2 : ℝ) * realPowerWeight 1 x) ^
            ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) *
            (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * realPowerWeight 1 x) ^ ((1 : ℝ) / 2) := by
  refine ⟨not_isMuckenhouptWeight_realPowerWeight_of_ge one_lt_two (by norm_num), ?_⟩
  rintro ⟨C, hC⟩
  have hrhs_le :
      ∫⁻ x, ‖unitIntervalIndicatorL2 x‖ₑ ^ (2 : ℝ) * realPowerWeight 1 x ≤ 1 := by
    have hae :
        (fun x : ℝ ↦ ‖unitIntervalIndicatorL2 x‖ₑ ^ (2 : ℝ) *
            realPowerWeight 1 x) =ᵐ[volume]
          (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ realPowerWeight 1 x) := by
      filter_upwards [coeFn_unitIntervalIndicatorL2] with x hx
      rw [hx]; by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hmem]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Icc]
    calc ∫⁻ x in Set.Icc (0 : ℝ) 1, realPowerWeight 1 x
        ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
          refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
          rw [realPowerWeight_apply, ENNReal.rpow_one, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg hx.1, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hx.2
      _ = 1 := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; norm_num
  have hle := hC unitIntervalIndicatorL2
  rw [lintegral_sq_hilbertTransform_mul_realPowerWeight_one_eq_top,
    ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
  have hrhs_fin : (C : ℝ≥0∞) *
      (∫⁻ x, ‖unitIntervalIndicatorL2 x‖ₑ ^ (2 : ℝ) * realPowerWeight 1 x) ^
        ((1 : ℝ) / 2) ≤ C :=
    (mul_le_mul_right (ENNReal.rpow_le_rpow hrhs_le (by norm_num)) _).trans_eq (by simp)
  exact ENNReal.coe_ne_top (top_le_iff.mp (hle.trans hrhs_fin))

end HilbertSharpness

end MeasureTheory

end
