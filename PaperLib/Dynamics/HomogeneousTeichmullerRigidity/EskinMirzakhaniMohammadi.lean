module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Meta.Megatheorem

import PaperLib.Dynamics.Teichmuller.ParabolicEquidistribution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Eskin–Mirzakhani–Mohammadi $\mathrm{SL}_2(\mathbb{R})$ Measure and Orbit-Closure Rigidity

This module deduces both the Eskin–Mirzakhani measure-classification theorem (Eskin–Mirzakhani
2018, Theorem 1.4) and the Eskin–Mirzakhani–Mohammadi orbit-closure rigidity theorem
(Eskin–Mirzakhani–Mohammadi 2015, Theorems 2.1 and 2.2) on canonical
`Dynamics.TranslationStructure`-modeled strata of Abelian differentials
(`Dynamics.IsAbelianStratum`) from the single strictly more general parabolic Cesàro
equidistribution pillar `PaperLib.Dynamics.eskinMirzakhaniMohammadi_parabolicEquidistribution`,
and derives their standard `@[megatheorem_corollary]` consequences:

1. **Reduced rigidity theorems** (`Dynamics.eskinMirzakhani_measureClassification`,
   `Dynamics.eskinMirzakhaniMohammadi_orbitClosure`):
   - Every $P$-invariant, $P$-ergodic Borel probability measure on the unit-area locus
     `Dynamics.unitAreaLocus A` of an Abelian differential stratum is an affine invariant measure
     (`Dynamics.IsAffineInvariantMeasure`, locally a finite positive linear combination of
     subspace Haar measures in period charts).
   - Every $P$-orbit closure coincides with the full $\mathrm{SL}_2(\mathbb{R})$-orbit closure, is
     an immersed finite-union affine invariant submanifold
     (`Dynamics.IsAffineInvariantSubmanifold`), and is the topological support of an affine
     invariant probability measure.
2. **Standard `@[megatheorem_corollary]` corollaries**:
   - $\mathrm{SL}_2(\mathbb{R})$-invariance and affine-submanifold support of $P$-ergodic
     probability measures;
   - classification of $\mathrm{SL}_2(\mathbb{R})$-ergodic probability measures via the
     (under standard Lean axioms) Mautner bridge
     `Dynamics.ergodicSMul_upperParabolicSubgroup_of_ergodicSMul_sl2` and automatic
     inner regularity on second-countable locally compact Hausdorff strata;
   - closed-orbit (Teichmüller/Veech curve) rigidity and the dense-or-proper-affine dichotomy;
   - affinity and orbit-closure support containment of $P$-ergodic weak-$*$ cluster points of
     parabolic Følner averages `Dynamics.parabolicOrbitAverage`.

## Main results

- `Dynamics.eskinMirzakhani_measureClassification`: `@[megatheorem_corollary]` deducing
  Eskin–Mirzakhani measure classification from parabolic equidistribution.
- `Dynamics.eskinMirzakhaniMohammadi_orbitClosure`: `@[megatheorem_corollary]` deducing
  Eskin–Mirzakhani–Mohammadi orbit-closure rigidity from parabolic equidistribution.
- `Dynamics.eskinMirzakhaniMohammadi_rigidity_corollaries`: cohesive `@[megatheorem_corollary]`
  exporting $\mathrm{SL}_2(\mathbb{R})$-invariance and affine-submanifold support of $P$-ergodic
  measures, $\mathrm{SL}_2(\mathbb{R})$-ergodic measure classification and support affinity via
  Mautner, $P$- vs. $\mathrm{SL}_2(\mathbb{R})$-orbit-closure equality and affinity, closed-orbit
  (Veech/Teichmüller curve) rigidity, the dense-or-proper-affine dichotomy, and Følner
  cluster-point rigidity.

## References

- A. Eskin and M. Mirzakhani, *Invariant and stationary measures for the
  $\mathrm{SL}(2, \mathbb{R})$ action on Moduli space*, Publ. Math. Inst. Hautes Études Sci.
  **127** (2018), 95–324, `doi:10.1007/s10240-018-0099-2`.
- A. Eskin, M. Mirzakhani, and A. Mohammadi, *Isolation, equidistribution, and orbit closures for
  the $\mathrm{SL}(2, \mathbb{R})$ action on moduli space*, Ann. of Math. (2) **182** (2015),
  no. 2, 673–721, `doi:10.4007/annals.2015.182.2.7`.
- A. Wright, *Translation surfaces and their orbit closures: An introduction for a broad audience*,
  EMS Surv. Math. Sci. **2** (2015), no. 1, 63–108, `doi:10.4171/emss/9`.
- A. Zorich, *Flat surfaces*, in *Frontiers in Number Theory, Physics, and Geometry I*,
  Springer-Verlag, Berlin, 2006, 437–583, `doi:10.1007/978-3-540-31347-2_13`.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Math. Ser. **49**,
  Princeton Univ. Press, Princeton, NJ, 2012, `doi:10.1515/9781400839049`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal MatrixGroups

namespace Dynamics

/-! ### 1. Under standard Lean axioms, topological, averaging, and ergodic helpers -/

section StratumHelpers

private lemma continuousSMul_unitAreaLocus (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ContinuousSMul SL(2, ℝ) (unitAreaLocus A) := by
  have _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  exact ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

private lemma locallyCompactSpace_unitAreaLocus (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] :
    LocallyCompactSpace (unitAreaLocus A) := by
  have _ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  exact (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace

private lemma innerRegularCompactLTTop_unitAreaLocus (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A]
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] :
    ν.InnerRegularCompactLTTop := by
  have _ : LocallyCompactSpace (unitAreaLocus A) := locallyCompactSpace_unitAreaLocus g κ A
  have _ : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  infer_instance

private lemma shift_intervalIntegral_sub_le {f : ℝ → ℝ} {M : ℝ}
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hf_bdd : ∀ x : ℝ, |f x| ≤ M) {a b d : ℝ} :
    |(∫ x in a..b, f (x + d)) - ∫ x in a..b, f x| ≤ 2 * |d| * M := by
  rw [intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hf_int _ _) (hf_int _ _) (hf_int _ _)]
  have hb (c : ℝ) : |∫ x in c..(c + d), f x| ≤ M * |d| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + d)
      (C := M) (f := f) fun x _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd x
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h
  linarith [abs_sub (∫ x in b..(b + d), f x) (∫ x in a..(a + d), f x), hb b, hb a]

private lemma continuous_parabolicHorocycleAvg {Y : Type*} [TopologicalSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y] (S : ℝ) (ψ : Y →ᵇ ℝ) :
    Continuous fun p : Y × ℝ ↦
      (2 * S)⁻¹ * ∫ s in (-S)..S, ψ ((sl2Geodesic p.2 * sl2UpperHorocycle s) • p.1) := by
  have hcont_g : Continuous fun q : (Y × ℝ) × ℝ ↦
      ψ ((sl2Geodesic q.1.2 * sl2UpperHorocycle q.2) • q.1.1) := by
    refine ψ.continuous.comp ?_
    exact ((continuous_sl2Geodesic.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_sl2UpperHorocycle.comp continuous_snd)).smul
      (continuous_fst.comp continuous_fst)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_g (-S) S)

private lemma continuous_parabolicOrbitAverage {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    (S T : ℝ) (ψ : Y →ᵇ ℝ) :
    Continuous fun x : Y ↦ parabolicOrbitAverage x S T ψ := by
  have heq : (fun x : Y ↦ parabolicOrbitAverage x S T ψ) =
      fun x : Y ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (2 * S)⁻¹ * ∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x) :=
    funext fun x ↦ parabolicOrbitAverage_eq x S T ψ
  rw [heq]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_parabolicHorocycleAvg S ψ) 0 T)

private lemma abs_parabolicOrbitAverage_le {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (ψ : Y →ᵇ ℝ) (x : Y) :
    |parabolicOrbitAverage x S T ψ| ≤ ‖ψ‖ := by
  rw [parabolicOrbitAverage_eq]
  have hinner (t : ℝ) :
      |(2 * S)⁻¹ * ∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x)| ≤ ‖ψ‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * S))]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S) (C := ‖ψ‖)
      (f := fun s : ℝ ↦ ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x))
      fun s _ ↦ ψ.norm_coe_le_norm _
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
      at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * S))
    have h2S : 2 * S ≠ 0 := by positivity
    refine h2.trans_eq ?_
    field_simp [h2S]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (C := ‖ψ‖)
    (f := fun t : ℝ ↦
      (2 * S)⁻¹ * ∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x))
    fun t _ ↦ by simpa only [Real.norm_eq_abs] using hinner t
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at houter
  have h3 := mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hT.le)
  refine h3.trans_eq ?_
  have hT0 : T ≠ 0 := hT.ne'
  field_simp [hT0]

private lemma abs_parabolicOrbitAverage_smul_horocycle_sub_le {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (r : ℝ)
    (ψ : Y →ᵇ ℝ) (x : Y) :
    |parabolicOrbitAverage (sl2UpperHorocycle r • x) S T ψ - parabolicOrbitAverage x S T ψ| ≤
      |r| * ‖ψ‖ / S := by
  rw [parabolicOrbitAverage_eq, parabolicOrbitAverage_eq, ← mul_sub]
  have hG1 : Continuous fun t : ℝ ↦
      (2 * S)⁻¹ * ∫ s in (-S)..S,
        ψ ((sl2Geodesic t * sl2UpperHorocycle s) • (sl2UpperHorocycle r • x)) :=
    (continuous_parabolicHorocycleAvg S ψ).comp (continuous_const.prodMk continuous_id)
  have hG0 : Continuous fun t : ℝ ↦
      (2 * S)⁻¹ * ∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x) :=
    (continuous_parabolicHorocycleAvg S ψ).comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub (hG1.intervalIntegrable 0 T) (hG0.intervalIntegrable 0 T)]
  have hpt (t : ℝ) :
      |(2 * S)⁻¹ * (∫ s in (-S)..S,
          ψ ((sl2Geodesic t * sl2UpperHorocycle s) • (sl2UpperHorocycle r • x))) -
        (2 * S)⁻¹ * (∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x))| ≤
        |r| * ‖ψ‖ / S := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * S))]
    have hshift : (fun s : ℝ ↦
        ψ ((sl2Geodesic t * sl2UpperHorocycle s) • (sl2UpperHorocycle r • x))) =
        fun s : ℝ ↦ ψ ((sl2Geodesic t * sl2UpperHorocycle (s + r)) • x) := funext fun s ↦ by
      rw [smul_smul, mul_assoc, sl2UpperHorocycle_add]
    rw [hshift]
    have hf_cont : Continuous fun s : ℝ ↦ ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x) :=
      ψ.continuous.comp ((continuous_const.mul continuous_sl2UpperHorocycle).smul continuous_const)
    have hbd := shift_intervalIntegral_sub_le (a := -S) (b := S) (d := r)
      (fun a b ↦ hf_cont.intervalIntegrable a b)
      (fun s ↦ by simpa only [Real.norm_eq_abs] using ψ.norm_coe_le_norm _)
    have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * S))
    refine hmul.trans_eq ?_
    have hS0 : S ≠ 0 := hS.ne'
    field_simp [hS0]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (C := |r| * ‖ψ‖ / S)
    (f := fun t : ℝ ↦
      (2 * S)⁻¹ * (∫ s in (-S)..S,
        ψ ((sl2Geodesic t * sl2UpperHorocycle s) • (sl2UpperHorocycle r • x))) -
      (2 * S)⁻¹ * (∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x)))
    fun t _ ↦ by simpa only [Real.norm_eq_abs] using hpt t
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at houter
  have hres := mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hT.le)
  refine hres.trans_eq ?_
  have hT0 : T ≠ 0 := hT.ne'
  field_simp [hT0]

private lemma abs_parabolicOrbitAverage_smul_geodesic_sub_le {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] {S₀ T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (τ : ℝ)
    (ψ : Y →ᵇ ℝ) (x : Y) :
    |parabolicOrbitAverage (sl2Geodesic τ • x) S₀ T ψ -
      parabolicOrbitAverage x (Real.exp (-2 * τ) * S₀) T ψ| ≤ 2 * |τ| * ‖ψ‖ / T := by
  set S₁ : ℝ := Real.exp (-2 * τ) * S₀
  have hexp_pos : 0 < Real.exp (-2 * τ) := Real.exp_pos (-2 * τ)
  have hS₁ : 0 < S₁ := mul_pos hexp_pos hS₀
  let G : ℝ → ℝ := fun t ↦
    (2 * S₁)⁻¹ * ∫ s in (-S₁)..S₁, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x)
  have hG_cont : Continuous G :=
    (continuous_parabolicHorocycleAvg S₁ ψ).comp (continuous_const.prodMk continuous_id)
  have hG_bdd (t : ℝ) : |G t| ≤ ‖ψ‖ := by
    dsimp only [G]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * S₁))]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S₁) (b := S₁) (C := ‖ψ‖)
      (f := fun s : ℝ ↦ ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x))
      fun s _ ↦ ψ.norm_coe_le_norm _
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * S₁)]
      at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * S₁))
    have h2S₁ : 2 * S₁ ≠ 0 := by positivity
    refine h2.trans_eq ?_
    field_simp [h2S₁]
  have hinner_eq (t : ℝ) :
      (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
        ψ ((sl2Geodesic t * sl2UpperHorocycle s) • (sl2Geodesic τ • x)) = G (t + τ) := by
    have hact : (fun s : ℝ ↦
        ψ ((sl2Geodesic t * sl2UpperHorocycle s) • (sl2Geodesic τ • x))) =
        fun s : ℝ ↦
          ψ ((sl2Geodesic (t + τ) * sl2UpperHorocycle (Real.exp (-2 * τ) * s)) • x) :=
      funext fun s ↦ by
        rw [smul_smul, mul_assoc, sl2UpperHorocycle_mul_sl2Geodesic, ← mul_assoc,
          ← sl2Geodesic_add]
    rw [hact]
    have hchg := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ ψ ((sl2Geodesic (t + τ) * sl2UpperHorocycle u) • x))
      (a := -S₀) (b := S₀) (c := Real.exp (-2 * τ))
    rw [smul_eq_mul, mul_neg] at hchg
    rw [hchg hexp_pos.ne']
    dsimp only [G]
    rw [show -S₁ = -(Real.exp (-2 * τ) * S₀) from rfl, ← mul_assoc]
    congr 1
    have hS₀_ne : S₀ ≠ 0 := hS₀.ne'
    have hexp_ne : Real.exp (-2 * τ) ≠ 0 := hexp_pos.ne'
    dsimp only [S₁]
    field_simp [hS₀_ne, hexp_ne]
  rw [parabolicOrbitAverage_eq, parabolicOrbitAverage_eq]
  simp_rw [hinner_eq]
  change |T⁻¹ * (∫ t in (0 : ℝ)..T, G (t + τ)) - T⁻¹ * (∫ t in (0 : ℝ)..T, G t)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hT)]
  have hbd := shift_intervalIntegral_sub_le (a := (0 : ℝ)) (b := T) (d := τ)
    (fun a b ↦ hG_cont.intervalIntegrable a b) hG_bdd
  have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hT.le)
  refine hmul.trans_eq ?_
  rw [div_eq_inv_mul]

private lemma integral_parabolicOrbitAverage_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure upperParabolicSubgroup Y ν]
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (ψ : Y →ᵇ ℝ) :
    ∫ x, parabolicOrbitAverage x S T ψ ∂ν = ∫ y, ψ y ∂ν := by
  simp_rw [parabolicOrbitAverage_eq]
  rw [integral_const_mul]
  let H : Y → ℝ → ℝ := fun x t ↦
    (2 * S)⁻¹ * ∫ s in (-S)..S, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x)
  have hH_cont : Continuous (Function.uncurry H) := continuous_parabolicHorocycleAvg S ψ
  have hH_bdd (x : Y) (t : ℝ) : ‖H x t‖ ≤ ‖ψ‖ := by
    rw [Real.norm_eq_abs]
    dsimp only [H]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * S))]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S) (C := ‖ψ‖)
      (f := fun s : ℝ ↦ ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x))
      fun s _ ↦ ψ.norm_coe_le_norm _
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
      at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * S))
    have h2S : 2 * S ≠ 0 := by positivity
    refine h2.trans_eq ?_
    field_simp [h2S]
  have hswap_t : (∫ x, (∫ t in (0 : ℝ)..T, H x t) ∂ν) = ∫ t in (0 : ℝ)..T, ∫ x, H x t ∂ν := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    have hint_prod : Integrable (Function.uncurry H) (ν.prod (volume.restrict (Ioc 0 T))) := by
      have _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      exact Integrable.of_bound hH_cont.aestronglyMeasurable ‖ψ‖
        (Eventually.of_forall fun p ↦ hH_bdd p.1 p.2)
    exact integral_integral_swap hint_prod
  have hinner_eq (t : ℝ) : ∫ x, H x t ∂ν = ∫ y, ψ y ∂ν := by
    dsimp only [H]
    rw [integral_const_mul]
    let K : Y → ℝ → ℝ := fun x s ↦ ψ ((sl2Geodesic t * sl2UpperHorocycle s) • x)
    have hK_cont : Continuous (Function.uncurry K) :=
      ψ.continuous.comp
        ((continuous_const.mul (continuous_sl2UpperHorocycle.comp continuous_snd)).smul
          continuous_fst)
    have hswap_s : (∫ x, (∫ s in (-S)..S, K x s) ∂ν) = ∫ s in (-S)..S, ∫ x, K x s ∂ν := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -S ≤ S)]
      have hint_prod : Integrable (Function.uncurry K) (ν.prod (volume.restrict (Ioc (-S) S))) := by
        have _ : IsFiniteMeasure (volume.restrict (Ioc (-S) S)) :=
          ⟨by simp [Real.volume_Ioc]⟩
        exact Integrable.of_bound hK_cont.aestronglyMeasurable ‖ψ‖
          (Eventually.of_forall fun p ↦ ψ.norm_coe_le_norm _)
      exact integral_integral_swap hint_prod
    have hinv_s (s : ℝ) : ∫ x, K x s ∂ν = ∫ y, ψ y ∂ν := by
      let p : upperParabolicSubgroup :=
        ⟨sl2Geodesic t * sl2UpperHorocycle s,
          Subgroup.mul_mem _ (sl2Geodesic_mem_upperParabolicSubgroup t)
            (sl2UpperHorocycle_mem_upperParabolicSubgroup s)⟩
      have hmp : MeasurePreserving (fun x : Y ↦ p • x) ν ν := measurePreserving_smul p ν
      simpa [K, p] using (hmp.integral_comp (MeasurableEquiv.smul p).measurableEmbedding ψ)
    rw [hswap_s]
    simp_rw [hinv_s]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, ← two_mul]
    have h2S : 2 * S ≠ 0 := by positivity
    field_simp [h2S]
  rw [hswap_t]
  simp_rw [hinner_eq]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hT.ne']

private lemma ae_eq_integral_of_ergodic_invariant {G Y : Type*} [Group G] [MulAction G Y]
    [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (herg : ErgodicSMul G Y ν) {f : Y → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_inv : ∀ (g : G) (x : Y), f (g • x) = f x) :
    ∀ᵐ x ∂ν, f x = ∫ y, f y ∂ν := by
  let S : Set ℝ := {q : ℝ | ν {x | f x ≤ q} = 1}
  have hM_mem : M ∈ S := by
    have huniv : {x : Y | f x ≤ M} = univ :=
      eq_univ_of_forall fun x ↦ (le_abs_self _).trans (hf_bdd x)
    simp [S, huniv]
  have hS_bdd : BddBelow S := ⟨-M, fun q hq ↦ by
    by_contra hlt
    push Not at hlt
    have hempty : {x : Y | f x ≤ q} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hx' : f x ≤ q := hx
      have hle := neg_le_of_abs_le (hf_bdd x)
      linarith
    simp [S, hempty] at hq⟩
  let c : ℝ := sInf S
  have hdich (q : ℝ) : ν {x | f x ≤ q} = 1 ∨ ν {x | f x ≤ q} = 0 := by
    have hmeas : MeasurableSet {x : Y | f x ≤ q} := measurableSet_le hf_meas measurable_const
    have hinv : ∀ g : G, (g • ·) ⁻¹' {x : Y | f x ≤ q} =ᵐ[ν] {x : Y | f x ≤ q} := fun g ↦
      Eventually.of_forall fun x ↦ by
        simp only [mem_preimage, mem_ofPred_eq, hf_inv g x]
    rcases eventuallyEmptyOrUniv_iff.mp (herg.aeconst_of_forall_preimage_smul_ae_eq hmeas hinv) with
      huniv | hempty
    · left
      have hadd := measure_add_measure_compl (μ := ν) hmeas
      rw [show ν {x : Y | f x ≤ q}ᶜ = 0 from ae_iff.mp huniv, add_zero, measure_univ] at hadd
      exact hadd
    · right
      simpa [ae_iff] using hempty
  have hle_q : ∀ q : ℚ, c < (q : ℝ) → ∀ᵐ x ∂ν, f x ≤ (q : ℝ) := fun q hq ↦ by
    obtain ⟨r, hrS, hrq⟩ := exists_lt_of_csInf_lt ⟨M, hM_mem⟩ hq
    have hsub : {x : Y | f x ≤ r} ⊆ {x : Y | f x ≤ (q : ℝ)} := fun x hx ↦ hx.trans hrq.le
    have h1 : ν {x : Y | f x ≤ (q : ℝ)} = 1 :=
      le_antisymm prob_le_one (hrS ▸ measure_mono hsub)
    have hcompl0 : ν {x : Y | f x ≤ (q : ℝ)}ᶜ = 0 := by
      have hm : MeasurableSet {x : Y | f x ≤ (q : ℝ)} := measurableSet_le hf_meas measurable_const
      simpa [h1] using measure_compl hm (measure_ne_top ν _)
    exact ae_iff.mpr hcompl0
  have hgt_q : ∀ q : ℚ, (q : ℝ) < c → ∀ᵐ x ∂ν, (q : ℝ) < f x := fun q hq ↦ by
    have hnot : (q : ℝ) ∉ S := fun hmem ↦ (csInf_le hS_bdd hmem).not_gt hq
    have h0 : ν {x : Y | f x ≤ (q : ℝ)} = 0 := (hdich q).resolve_left hnot
    have heq : {x : Y | ¬ ((q : ℝ) < f x)} = {x : Y | f x ≤ (q : ℝ)} := by
      ext x; simp
    exact ae_iff.mpr (heq ▸ h0)
  have hae_le : ∀ᵐ x ∂ν, ∀ q : ℚ, c < (q : ℝ) → f x ≤ (q : ℝ) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : c < (q : ℝ)
      · exact (hle_q q hq).mono fun x hx _ ↦ hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hq
  have hae_gt : ∀ᵐ x ∂ν, ∀ q : ℚ, (q : ℝ) < c → (q : ℝ) < f x :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : (q : ℝ) < c
      · exact (hgt_q q hq).mono fun x hx _ ↦ hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hq
  have hae_c : ∀ᵐ x ∂ν, f x = c := by
    filter_upwards [hae_le, hae_gt] with x h1 h2
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      obtain ⟨q, hcq, hqf⟩ := exists_rat_btwn hgt
      exact (h1 q hcq).not_gt hqf
    · by_contra hlt
      push Not at hlt
      obtain ⟨q, hfq, hqc⟩ := exists_rat_btwn hlt
      exact (h2 q hqc).not_gt hfq
  have hint_eq : ∫ y, f y ∂ν = c := by
    rw [integral_congr_ae hae_c, integral_const]
    simp [Measure.real_def]
  simpa only [hint_eq] using hae_c

private lemma exists_measure_eq_of_ae_integral_eq_metric {Y : Type*} [MetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (μ : Y → Measure Y)
    (hprob : ∀ x, IsProbabilityMeasure (μ x))
    (hmatch : ∀ ψ : Y →ᵇ ℝ, ∀ᵐ x ∂ν, ∫ y, ψ y ∂(μ x) = ∫ y, ψ y ∂ν) :
    ∃ x₀ : Y, μ x₀ = ν := by
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  have _ : Countable B := hB_cnt.to_subtype
  let fam : Finset B → Set Y := fun F ↦ ⋂ U ∈ F, (U : Set Y)
  let C : Set (Set Y) := Set.range fam
  have hC_open : ∀ U ∈ C, IsOpen U := by
    rintro _ ⟨F, rfl⟩
    exact isOpen_biInter_finset fun U _ ↦ hB_basis.isOpen U.property
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
    classical
    refine ⟨F₁ ∪ F₂, ?_⟩
    ext y
    simp only [fam, mem_inter_iff, mem_iInter, Finset.mem_union]
    exact ⟨fun h ↦ ⟨fun U hU ↦ h U (Or.inl hU), fun U hU ↦ h U (Or.inr hU)⟩,
      fun ⟨h1, h2⟩ U hU ↦ hU.elim (h1 U) (h2 U)⟩
  have hC_gen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := Y),
      borel_eq_generateFrom_of_subbasis hB_basis.eq_generateFrom]
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_mono fun U hUB ↦ ?_
      refine ⟨{⟨U, hUB⟩}, ?_⟩
      ext y
      simp only [fam, Finset.mem_singleton, iInter_iInter_eq_left]
    · refine MeasurableSpace.generateFrom_le fun U hUC ↦ ?_
      rw [← borel_eq_generateFrom_of_subbasis hB_basis.eq_generateFrom,
        ← BorelSpace.measurable_eq (α := Y)]
      exact (hC_open U hUC).measurableSet
  let approx (F : Finset B) (k : ℕ) : Y →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ if fam F = univ then 1 else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ), by
        by_cases hu : fam F = univ
        · simp only [hu, ↓reduceIte]; exact continuous_const
        · simp only [hu, ↓reduceIte]
          exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))⟩ 2
      fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        have h01 (y : Y) :
            0 ≤ (if fam F = univ then (1 : ℝ)
              else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ)) ∧
            (if fam F = univ then (1 : ℝ)
              else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ)) ≤ 1 := by
          split_ifs
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg),
              min_le_left _ _⟩
        change |(if fam F = univ then (1 : ℝ)
            else min 1 (((k : ℝ) + 1) * Metric.infDist y₁ (fam F)ᶜ)) -
          (if fam F = univ then (1 : ℝ)
            else min 1 (((k : ℝ) + 1) * Metric.infDist y₂ (fam F)ᶜ))| ≤ 2
        exact abs_sub_le_iff.mpr ⟨by linarith [(h01 y₁).2, (h01 y₂).1],
          by linarith [(h01 y₂).2, (h01 y₁).1]⟩
  have happrox_norm (F : Finset B) (k : ℕ) (y : Y) : ‖approx F k y‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    change |if fam F = univ then (1 : ℝ)
      else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ)| ≤ 1
    split_ifs
    · simp
    · rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
      exact min_le_left _ _
  have happrox_lim (F : Finset B) (y : Y) :
      Tendsto (fun k : ℕ ↦ approx F k y) atTop (𝓝 ((fam F).indicator (1 : Y → ℝ) y)) := by
    by_cases hu : fam F = univ
    · have hfun : (fun k : ℕ ↦ approx F k y) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by
        change (if fam F = univ then (1 : ℝ)
          else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ)) = 1
        simp only [hu, ↓reduceIte]
      rw [hfun, hu, indicator_univ, Pi.one_apply]
      exact tendsto_const_nhds
    · have hne : (fam F)ᶜ.Nonempty := nonempty_compl.mpr hu
      by_cases hy : y ∈ fam F
      · rw [indicator_of_mem hy, Pi.one_apply]
        have hpos : 0 < Metric.infDist y (fam F)ᶜ :=
          ((hC_open (fam F) ⟨F, rfl⟩).isClosed_compl.notMem_iff_infDist_pos hne).mp
            (by simpa using hy)
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist y (fam F)ᶜ)⁻¹
        filter_upwards [eventually_ge_atTop N] with k hk
        change (1 : ℝ) = if fam F = univ then 1
          else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ)
        simp only [hu, ↓reduceIte]
        rw [min_eq_left]
        have h1 : (Metric.infDist y (fam F)ᶜ)⁻¹ < (k : ℝ) + 1 := by
          have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1.le hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at h2
      · rw [indicator_of_notMem hy]
        have hzero : Metric.infDist y (fam F)ᶜ = 0 := Metric.infDist_zero_of_mem (by simpa using hy)
        have hfun : (fun k : ℕ ↦ approx F k y) = fun _ ↦ 0 := funext fun k ↦ by
          change (if fam F = univ then (1 : ℝ)
            else min 1 (((k : ℝ) + 1) * Metric.infDist y (fam F)ᶜ)) = 0
          simp only [hu, ↓reduceIte, hzero, mul_zero, min_eq_right zero_le_one]
        rw [hfun]
        exact tendsto_const_nhds
  have hall : ∀ᵐ x ∂ν, ∀ p : Finset B × ℕ,
      ∫ y, approx p.1 p.2 y ∂(μ x) = ∫ y, approx p.1 p.2 y ∂ν :=
    ae_all_iff.mpr fun p ↦ hmatch (approx p.1 p.2)
  obtain ⟨x₀, hx₀⟩ := hall.exists
  have _ : IsProbabilityMeasure (μ x₀) := hprob x₀
  refine ⟨x₀, MeasureTheory.ext_of_generate_finite C hC_gen hC_pi (fun U hUC ↦ ?_) (by simp)⟩
  rcases hUC with ⟨F, rfl⟩
  have hlim_x₀ : Tendsto (fun k : ℕ ↦ ∫ y, approx F k y ∂(μ x₀)) atTop
      (𝓝 (∫ y, (fam F).indicator (1 : Y → ℝ) y ∂(μ x₀))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (approx F k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun y ↦ happrox_norm F k y)
      (Eventually.of_forall fun y ↦ happrox_lim F y)
  have hlim_ν : Tendsto (fun k : ℕ ↦ ∫ y, approx F k y ∂ν) atTop
      (𝓝 (∫ y, (fam F).indicator (1 : Y → ℝ) y ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (approx F k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun y ↦ happrox_norm F k y)
      (Eventually.of_forall fun y ↦ happrox_lim F y)
  have hfun_eq : (fun k : ℕ ↦ ∫ y, approx F k y ∂(μ x₀)) =
      fun k : ℕ ↦ ∫ y, approx F k y ∂ν := funext fun k ↦ hx₀ (F, k)
  rw [hfun_eq] at hlim_x₀
  have hint_eq := tendsto_nhds_unique hlim_x₀ hlim_ν
  rw [integral_indicator_one (hC_open (fam F) ⟨F, rfl⟩).measurableSet,
    integral_indicator_one (hC_open (fam F) ⟨F, rfl⟩).measurableSet,
    Measure.real_def, Measure.real_def] at hint_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hint_eq

end StratumHelpers

/-! ### 2. Eskin–Mirzakhani measure classification and EMM orbit-closure rigidity -/

section ReducedRigidityTheorems

/-- **Eskin–Mirzakhani Measure Classification Theorem** (Eskin–Mirzakhani 2018, *Invariant and
stationary measures for the $\mathrm{SL}(2, \mathbb{R})$ action on Moduli space*, Publ. Math.
Inst. Hautes Études Sci. **127** (2018), 95–324, `doi:10.1007/s10240-018-0099-2`, Theorem 1.4): on
any canonical `TranslationStructure`-modeled Abelian differential stratum `X`
(`IsAbelianStratum g κ A`), every $P$-invariant, $P$-ergodic Borel probability measure `ν` on
`unitAreaLocus A` is an affine invariant measure (`IsAffineInvariantMeasure`, locally a finite
positive linear combination of complexified-subspace Haar measures). Proved here from
`PaperLib.Dynamics.eskinMirzakhaniMohammadi_parabolicEquidistribution`. -/
@[megatheorem_corollary]
theorem eskinMirzakhani_measureClassification (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A]
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ErgodicSMul upperParabolicSubgroup (unitAreaLocus A) ν →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A ν := by
  dsimp only
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  intro hP
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) := continuousSMul_unitAreaLocus g κ A
  have _ : LocallyCompactSpace (unitAreaLocus A) := locallyCompactSpace_unitAreaLocus g κ A
  have _ : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  have _ : SMulInvariantMeasure upperParabolicSubgroup (unitAreaLocus A) ν :=
    hP.toSMulInvariantMeasure
  have hex : ∀ x : unitAreaLocus A, ∃ μ : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
        μ.support = closure (MulAction.orbit upperParabolicSubgroup x) ∧
        ∀ {S₀ : ℝ}, 0 < S₀ → ∀ ψ : unitAreaLocus A →ᵇ ℝ,
          Tendsto (fun T : ℝ ↦ parabolicOrbitAverage x S₀ T ψ) atTop (𝓝 (∫ y, ψ y ∂μ)) :=
    fun x ↦ PaperLib.Dynamics.eskinMirzakhaniMohammadi_parabolicEquidistribution g κ A x
  choose μ hμ_aff _ hμ_equid using hex
  have hmatch : ∀ ψ : unitAreaLocus A →ᵇ ℝ,
      ∀ᵐ x ∂ν, ∫ y, ψ y ∂(μ x) = ∫ y, ψ y ∂ν := by
    intro ψ
    let f : unitAreaLocus A → ℝ := fun x ↦ ∫ y, ψ y ∂(μ x)
    have hFn_lim (x : unitAreaLocus A) :
        Tendsto (fun n : ℕ ↦ parabolicOrbitAverage x 1 ((n : ℝ) + 1) ψ) atTop (𝓝 (f x)) :=
      (hμ_equid x zero_lt_one ψ).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hf_meas : Measurable f :=
      measurable_of_tendsto_metrizable
        (fun n ↦ (continuous_parabolicOrbitAverage 1 ((n : ℝ) + 1) ψ).measurable)
        (tendsto_pi_nhds.mpr hFn_lim)
    have hf_bdd (x : unitAreaLocus A) : |f x| ≤ ‖ψ‖ := by
      have _ : IsProbabilityMeasure (μ x) := (hμ_aff x).isProbabilityMeasure
      have h1 := norm_integral_le_of_norm_le_const (μ := μ x) (f := ψ) (C := ‖ψ‖)
        (Eventually.of_forall fun y ↦ ψ.norm_coe_le_norm y)
      simpa only [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one,
        mul_one] using h1
    have hf_u (r : ℝ) (x : unitAreaLocus A) : f (sl2UpperHorocycle r • x) = f x := by
      have hdiff_le (S : ℝ) (hS_pos : 0 < S) :
          |f (sl2UpperHorocycle r • x) - f x| ≤ |r| * ‖ψ‖ / S :=
        le_of_tendsto (((hμ_equid (sl2UpperHorocycle r • x) hS_pos ψ).sub
            (hμ_equid x hS_pos ψ)).abs) <| by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          exact abs_parabolicOrbitAverage_smul_horocycle_sub_le hS_pos hT r ψ x
      have h0 : |f (sl2UpperHorocycle r • x) - f x| ≤ 0 := by
        by_contra hpos
        push Not at hpos
        let S : ℝ := max 1 (|r| * ‖ψ‖ / |f (sl2UpperHorocycle r • x) - f x| + 1)
        have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hbd := hdiff_le S hS_pos
        have hle_S : |r| * ‖ψ‖ / |f (sl2UpperHorocycle r • x) - f x| + 1 ≤ S := le_max_right _ _
        have hmul := (le_div_iff₀ hS_pos).mp hbd
        have hmul2 := mul_le_mul_of_nonneg_left hle_S hpos.le
        rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at hmul2
        linarith
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have hf_g (τ : ℝ) (x : unitAreaLocus A) : f (sl2Geodesic τ • x) = f x := by
      have hS₁ : 0 < Real.exp (-2 * τ) * 1 := mul_pos (Real.exp_pos _) zero_lt_one
      have hlim_sub : Tendsto (fun T : ℝ ↦
          |parabolicOrbitAverage (sl2Geodesic τ • x) 1 T ψ -
            parabolicOrbitAverage x (Real.exp (-2 * τ) * 1) T ψ|)
          atTop (𝓝 |f (sl2Geodesic τ • x) - f x|) :=
        ((hμ_equid (sl2Geodesic τ • x) zero_lt_one ψ).sub (hμ_equid x hS₁ ψ)).abs
      have hlim_zero : Tendsto (fun T : ℝ ↦
          |parabolicOrbitAverage (sl2Geodesic τ • x) 1 T ψ -
            parabolicOrbitAverage x (Real.exp (-2 * τ) * 1) T ψ|)
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          (by simpa only [mul_zero] using
            (tendsto_inv_atTop_zero.const_mul (2 * |τ| * ‖ψ‖)))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        simpa only [div_eq_mul_inv] using
          abs_parabolicOrbitAverage_smul_geodesic_sub_le zero_lt_one hT τ ψ x
      exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlim_sub hlim_zero))
    have hf_inv (p : upperParabolicSubgroup) (x : unitAreaLocus A) : f (p • x) = f x := by
      have hp : p.val.val 1 0 = 0 ∧ 0 < p.val.val 0 0 :=
          mem_upperParabolicSubgroup_iff.mp p.property
      have hfac : (p : SL(2, ℝ)) = sl2Geodesic (Real.log (p.val.val 0 0)) *
          sl2UpperHorocycle ((p.val.val 0 0)⁻¹ * p.val.val 0 1) := by
        rw [eq_sl2Geodesic_mul_sl2UpperHorocycle_iff p.property]
        exact ⟨Real.exp_log hp.2, by rw [Real.exp_log hp.2, mul_inv_cancel_left₀ hp.2.ne']⟩
      change f ((p : SL(2, ℝ)) • x) = f x
      rw [hfac, mul_smul, hf_g, hf_u]
    have hae_int : ∀ᵐ x ∂ν, f x = ∫ z, f z ∂ν :=
      ae_eq_integral_of_ergodic_invariant hP hf_meas hf_bdd hf_inv
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x, parabolicOrbitAverage x 1 ((n : ℝ) + 1) ψ ∂ν)
        atTop (𝓝 (∫ x, f x ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ψ‖)
        (fun n ↦ (continuous_parabolicOrbitAverage 1 ((n : ℝ) + 1) ψ).aestronglyMeasurable)
        (integrable_const ‖ψ‖)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact abs_parabolicOrbitAverage_le zero_lt_one (by positivity) ψ x)
        (Eventually.of_forall hFn_lim)
    have hint_const : (fun n : ℕ ↦ ∫ x, parabolicOrbitAverage x 1 ((n : ℝ) + 1) ψ ∂ν) =
        fun _ ↦ ∫ y, ψ y ∂ν :=
      funext fun n ↦ integral_parabolicOrbitAverage_eq zero_lt_one (by positivity) ψ
    rw [hint_const] at hint_lim
    have hf_int_eq : ∫ x, f x ∂ν = ∫ y, ψ y ∂ν := tendsto_nhds_unique hint_lim tendsto_const_nhds
    simpa only [hf_int_eq] using hae_int
  obtain ⟨x₀, hx₀⟩ :=
    @exists_measure_eq_of_ae_integral_eq_metric (unitAreaLocus A)
      (TopologicalSpace.metrizableSpaceMetric (unitAreaLocus A)) _ _ _ ν _ μ
      (fun x ↦ (hμ_aff x).isProbabilityMeasure) hmatch
  exact hx₀ ▸ hμ_aff x₀

/-- **Eskin–Mirzakhani–Mohammadi Orbit-Closure Rigidity Theorem** (Eskin–Mirzakhani–Mohammadi 2015,
*Isolation, equidistribution, and orbit closures for the $\mathrm{SL}(2, \mathbb{R})$ action on
moduli space*, Ann. of Math. (2) **182** (2015), no. 2, 673–721, `doi:10.4007/annals.2015.182.2.7`,
Theorems 2.1 and 2.2): on any canonical `TranslationStructure`-modeled Abelian differential stratum
`X` (`IsAbelianStratum g κ A`), for every `x : unitAreaLocus A`:
1. the $P$-orbit closure equals the $\mathrm{SL}_2(\mathbb{R})$-orbit closure;
2. `closure (MulAction.orbit SL(2, ℝ) x)` is an immersed finite-union affine invariant submanifold;
   and
3. there exists an affine invariant probability measure `ν` with
   `ν.support = closure (MulAction.orbit SL(2, ℝ) x)`.
Proved here from `PaperLib.Dynamics.eskinMirzakhaniMohammadi_parabolicEquidistribution`. -/
@[megatheorem_corollary]
theorem eskinMirzakhaniMohammadi_orbitClosure (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x : unitAreaLocus A) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    closure (MulAction.orbit upperParabolicSubgroup x) = closure (MulAction.orbit SL(2, ℝ) x) ∧
      IsAffineInvariantSubmanifold (abelianPeriodDim g m) A (closure (MulAction.orbit SL(2, ℝ) x)) ∧
      ∃ ν : Measure (unitAreaLocus A),
        IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
          ν.support = closure (MulAction.orbit SL(2, ℝ) x) := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  obtain ⟨ν, hν_aff, hν_supp, -⟩ :=
    PaperLib.Dynamics.eskinMirzakhaniMohammadi_parabolicEquidistribution g κ A x
  have hsub : IsAffineInvariantSubmanifold (abelianPeriodDim g m) A ν.support :=
    hν_aff.isAffineInvariantSubmanifold_support
  have hx_mem : x ∈ ν.support := by
    rw [hν_supp]
    exact subset_closure ⟨1, one_smul _ x⟩
  have hPeq : closure (MulAction.orbit upperParabolicSubgroup x) =
      closure (MulAction.orbit SL(2, ℝ) x) := by
    refine Subset.antisymm ?_ ?_
    · exact closure_mono fun _ ⟨p, hp⟩ ↦ ⟨p.val, hp⟩
    · rw [← hν_supp]
      refine closure_minimal ?_ hsub.2.1
      rintro _ ⟨h, rfl⟩
      exact hsub.2.2.1 h x hx_mem _
  refine ⟨hPeq, ?_, ν, hν_aff, hν_supp.trans hPeq⟩
  rw [← hPeq, ← hν_supp]
  exact hsub

end ReducedRigidityTheorems

/-! ### 3. Standard `@[megatheorem_corollary]` consequences -/

section StandardCorollaries

variable (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
  (A : X → ℝ) [hS : IsAbelianStratum g κ A]

/-- **Standard corollaries of the Eskin–Mirzakhani–Mohammadi rigidity theorems** on an Abelian
differential stratum `(X, A)` of genus `g` and zero orders `κ`:
1. **Measure rigidity consequences**: every $P$-ergodic Borel probability measure on
   `unitAreaLocus A` is $\mathrm{SL}_2(\mathbb{R})$-invariant with affine-invariant-submanifold
   support; via the (under standard Lean axioms) Mautner bridge
   `Dynamics.ergodicSMul_upperParabolicSubgroup_of_ergodicSMul_sl2`, every
   $\mathrm{SL}_2(\mathbb{R})$-ergodic probability measure is an affine invariant measure whose
   support is an affine invariant submanifold.
2. **Orbit-closure consequences**: for every `x : unitAreaLocus A`, the $P$-orbit closure equals
   the $\mathrm{SL}_2(\mathbb{R})$-orbit closure and is an affine invariant submanifold; any
   closed $\mathrm{SL}_2(\mathbb{R})$-orbit (Veech / Teichmüller curve) is an affine invariant
   submanifold carrying a full-support affine invariant probability measure; either
   `MulAction.orbit SL(2, ℝ) x` is dense or its closure is a proper affine invariant submanifold;
   and every $P$-ergodic weak-$*$ cluster point of parabolic Følner orbit averages
   `parabolicOrbitAverage x S₀ (Tseq k)` is an affine invariant probability measure supported in
   `closure (MulAction.orbit SL(2, ℝ) x)`. -/
@[megatheorem_corollary]
theorem eskinMirzakhaniMohammadi_rigidity_corollaries :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    (∀ (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν],
      (ErgodicSMul upperParabolicSubgroup (unitAreaLocus A) ν →
        SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν ∧
        IsAffineInvariantSubmanifold (abelianPeriodDim g m) A ν.support) ∧
      (ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν →
        IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
        IsAffineInvariantSubmanifold (abelianPeriodDim g m) A ν.support)) ∧
    (∀ x : unitAreaLocus A,
      closure (MulAction.orbit upperParabolicSubgroup x) = closure (MulAction.orbit SL(2, ℝ) x) ∧
      IsAffineInvariantSubmanifold (abelianPeriodDim g m) A
        (closure (MulAction.orbit SL(2, ℝ) x)) ∧
      (IsClosed (MulAction.orbit SL(2, ℝ) x) →
        IsAffineInvariantSubmanifold (abelianPeriodDim g m) A (MulAction.orbit SL(2, ℝ) x) ∧
        ∃ ν : Measure (unitAreaLocus A),
          IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
            ν.support = MulAction.orbit SL(2, ℝ) x) ∧
      (Dense (MulAction.orbit SL(2, ℝ) x) ∨
        (IsAffineInvariantSubmanifold (abelianPeriodDim g m) A
            (closure (MulAction.orbit SL(2, ℝ) x)) ∧
          closure (MulAction.orbit SL(2, ℝ) x) ⊂ Set.univ)) ∧
      (∀ {S₀ : ℝ}, 0 < S₀ → ∀ {Tseq : ℕ → ℝ}, (∀ k, 0 < Tseq k) → Tendsto Tseq atTop atTop →
        ∀ ν : Measure (unitAreaLocus A),
          (∀ ψ : unitAreaLocus A →ᵇ ℝ,
            Tendsto (fun k ↦ parabolicOrbitAverage x S₀ (Tseq k) ψ) atTop (𝓝 (∫ y, ψ y ∂ν))) →
          (∀ {s : Set (unitAreaLocus A)}, MeasurableSet s →
            (∀ p : upperParabolicSubgroup, (p • ·) ⁻¹' s =ᵐ[ν] s) →
            EventuallyEmptyOrUniv s (ae ν)) →
          IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
            ν.support ⊆ closure (MulAction.orbit SL(2, ℝ) x))) := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) := continuousSMul_unitAreaLocus g κ A
  have _ : LocallyCompactSpace (unitAreaLocus A) := locallyCompactSpace_unitAreaLocus g κ A
  refine ⟨fun ν _ ↦ ⟨fun hP ↦ ?_, fun hSL ↦ ?_⟩, fun x ↦ ?_⟩
  · have haff := eskinMirzakhani_measureClassification g κ A ν hP
    exact ⟨haff.smulInvariantMeasure_sl2, haff.isAffineInvariantSubmanifold_support⟩
  · have _ : ν.InnerRegularCompactLTTop := innerRegularCompactLTTop_unitAreaLocus g κ A ν
    have hP : ErgodicSMul upperParabolicSubgroup (unitAreaLocus A) ν :=
      ergodicSMul_upperParabolicSubgroup_of_ergodicSMul_sl2
    have haff := eskinMirzakhani_measureClassification g κ A ν hP
    exact ⟨haff, haff.isAffineInvariantSubmanifold_support⟩
  · obtain ⟨hPeq, haff_cl, ν₀, hν₀, hsupp₀⟩ := eskinMirzakhaniMohammadi_orbitClosure g κ A x
    refine ⟨hPeq, haff_cl, fun hclosed ↦ ?_, ?_, ?_⟩
    · rw [hclosed.closure_eq] at haff_cl hsupp₀
      exact ⟨haff_cl, ν₀, hν₀, hsupp₀⟩
    · by_cases h : closure (MulAction.orbit SL(2, ℝ) x) = Set.univ
      · exact Or.inl (dense_iff_closure_eq.mpr h)
      · exact Or.inr ⟨haff_cl, ssubset_univ_iff.mpr h⟩
    · intro S₀ hS₀ Tseq hT_pos hT_lim ν hlim herg
      have hlimF : ∀ ψ : unitAreaLocus A →ᵇ ℝ,
          Tendsto (fun k ↦ parabolicFolnerAverage (Measure.dirac x) S₀ (Tseq k) ψ)
            atTop (𝓝 (∫ y, ψ y ∂ν)) := fun ψ ↦ by
        simpa only [parabolicOrbitAverage_def] using hlim ψ
      have _ : IsProbabilityMeasure ν :=
        isProbabilityMeasure_of_tendsto_parabolicFolnerAverage hS₀ hT_pos hlimF
      have hmap := map_smul_eq_self_of_tendsto_parabolicFolnerAverage_locallyCompact
        hS₀ hT_pos hT_lim hlimF
      have hP_inv : SMulInvariantMeasure upperParabolicSubgroup (unitAreaLocus A) ν :=
        ⟨fun p s hs ↦ by
          have hp : Measurable (fun y : unitAreaLocus A ↦ (p : SL(2, ℝ)) • y) :=
            (continuous_const_smul (p : SL(2, ℝ))).measurable
          have hmap_s := congrArg (fun μ : Measure (unitAreaLocus A) ↦ μ s) (hmap p.val p.property)
          rw [Measure.map_apply hp hs] at hmap_s
          exact hmap_s⟩
      have hP_erg : ErgodicSMul upperParabolicSubgroup (unitAreaLocus A) ν :=
        ⟨fun hs hinv ↦ herg hs hinv⟩
      have hsupp : ν.support ⊆ closure (MulAction.orbit upperParabolicSubgroup x) :=
        support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage_locallyCompact hlim
      rw [hPeq] at hsupp
      exact ⟨eskinMirzakhani_measureClassification g κ A ν hP_erg, hsupp⟩

end StandardCorollaries

end Dynamics
end
