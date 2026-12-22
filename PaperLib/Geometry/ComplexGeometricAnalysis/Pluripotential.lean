module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Pluriharmonicity, Pluripolar Nullity, and Kawamata Log Terminal Integrability

This module develops pluriharmonicity on subsets of complex normed spaces and on smooth
boundaryless complex manifolds, canonical extended-real potential cutoffs and polar-locus nullity
for integrable potentials, and sharp polar-coordinate and `L^p` integrability for Kawamata log
terminal monomial singularities on complex disks:

1. **Pluriharmonic functions on complex normed spaces**: defines `Complex.IsPluriharmonicOn u U` as
   simultaneous plurisubharmonicity of `z ↦ (u z : EReal)` and `z ↦ (-u z : EReal)` on `U`, forms
   the `ℝ`-linear subspace `Complex.pluriharmonicSubmodule V U`, proves closure under constants,
   negation, addition, subtraction, real scalar multiplication, and continuous `ℂ`-linear
   precomposition, establishes the `C²` Levi-form vanishing criterion
   `Complex.isPluriharmonicOn_iff_re_leviForm_eq_zero`, proves pluriharmonicity of `z ↦ (ℓ z).re`
   for `ℓ : V →L[ℂ] ℂ`, separates plurisubharmonicity from pluriharmonicity on nontrivial complex
   inner product spaces via `z ↦ ‖z‖ ^ 2`, and derives the strong maximum and minimum principles on
   connected open subsets.
2. **Manifold pluriharmonicity**: defines `TauCeti.IsManifoldPluriharmonic E φ` via
   `TauCeti.realIDelDelBar E φ = 0` on smooth boundaryless complex manifolds, constructs the
   `ℝ`-linear subspace `TauCeti.manifoldPluriharmonicSubmodule E M`, proves constant membership, and
   exhibits `[Nontrivial]` positive (`z ↦ z.re`) and negative (`z ↦ -‖z‖ ^ 2`) witnesses on `ℂ`.
3. **Extended-real potential cutoffs and polar loci**: defines `EReal.potentialCutoff v c`
   (`x ↦ max (v x) (-c : ℝ)`) and `EReal.polarLocus v` (`{x | v x = ⊥}`), proves Borel measurability
   of `EReal.abs`, proves Markov nullity `MeasureTheory.measure_polarLocus_eq_zero` and
   `MeasureTheory.measure_eq_top_eq_zero` whenever `AEMeasurable (fun x ↦ (v x).abs) μ` (or
   `Measurable v`) and `∫⁻ x, (v x).abs ∂μ < ⊤`, and establishes uniform real upper bounds and
   two-sided cutoff bounds for upper semicontinuous potentials `< ⊤` on nonempty compact spaces.
4. **Kawamata log terminal disk integrability**: evaluates the planar Lebesgue integral
   `∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (-2 * β))` in polar coordinates to
   `ENNReal.ofReal (Real.pi * R ^ (2 - 2 * β) / (1 - β)) < ⊤` for `0 < R` and `β < 1`, deduces
   `MemLp (fun z : ℂ ↦ ‖z‖ ^ (-2 * a)) p (volume.restrict (ball 0 R))` whenever `0 < R`, `1 < p`,
   `p ≠ ⊤`, and `p.toReal * a < 1`, and proves divergence to `⊤` for `1 ≤ β` and `0 < R`.

## Main declarations

* `Complex.IsPluriharmonicOn`, `Complex.isPluriharmonicOn_def`, `Complex.isPluriharmonicOn_iff`,
  `Complex.pluriharmonicSubmodule`: pluriharmonicity on `U : Set V` and its `ℝ`-linear submodule,
  with closure under constants, `ℝ`-linear operations, and continuous `ℂ`-linear pullbacks.
* `Complex.isPluriharmonicOn_iff_re_leviForm_eq_zero`, `Complex.isPluriharmonicOn_re_clm`,
  `Complex.isPlurisubharmonicOn_norm_sq`, `Complex.not_isPluriharmonicOn_norm_sq`,
  `Complex.IsPluriharmonicOn.eq_of_le_of_isConnected`,
  `Complex.IsPluriharmonicOn.eq_of_ge_of_isConnected`: `C²` Levi vanishing equivalence, continuous
  linear functional real parts, `[Nontrivial]` squared-norm separation witness, and strong
  maximum/minimum principles.
* `TauCeti.IsManifoldPluriharmonic`, `TauCeti.isManifoldPluriharmonic_def`,
  `TauCeti.isManifoldPluriharmonic_iff`, `TauCeti.manifoldPluriharmonicSubmodule`,
  `TauCeti.complexPlaneRe`, `TauCeti.isManifoldPluriharmonic_complexPlaneRe`,
  `TauCeti.not_isManifoldPluriharmonic_complexPlaneNegNormSq`: smooth manifold pluriharmonicity,
  its `ℝ`-submodule, and `[Nontrivial]` witnesses on `ℂ`.
* `EReal.potentialCutoff`, `EReal.polarLocus`, `EReal.measurable_abs`,
  `MeasureTheory.measure_polarLocus_eq_zero`, `MeasureTheory.measure_eq_top_eq_zero`,
  `EReal.exists_forall_le_coe_of_upperSemicontinuous`,
  `EReal.exists_forall_potentialCutoff_mem_Icc_of_upperSemicontinuous`: canonical potential cutoffs,
  polar loci, `L^1` polar-locus measure vanishing, and compact upper semicontinuous boundedness.
* `Complex.setLIntegral_ball_norm_rpow_neg_two_mul`,
  `Complex.setLIntegral_ball_norm_rpow_neg_two_mul_lt_top`,
  `Complex.memLp_ball_norm_rpow_neg_two_mul`,
  `Complex.setLIntegral_ball_norm_rpow_neg_two_mul_eq_top`: exact polar-coordinate evaluation,
  Kawamata log terminal `L^p` disk integrability, and log-canonical/non-klt divergence `= ⊤`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Manifold ContDiff

namespace Complex

/-! ### Pluriharmonic functions on subsets of complex normed spaces -/

section PluriharmonicNormed

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A real-valued function `u : V → ℝ` on a subset `U` of a complex normed space `V` is
**pluriharmonic on `U`** if both `z ↦ (u z : EReal)` and `z ↦ (-u z : EReal)` are
plurisubharmonic on `U`. -/
def IsPluriharmonicOn (u : V → ℝ) (U : Set V) : Prop :=
  IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U ∧
    IsPlurisubharmonicOn (fun z ↦ (-u z : EReal)) U

/-- Explicit unfolding of `Complex.IsPluriharmonicOn`. -/
theorem isPluriharmonicOn_def (u : V → ℝ) (U : Set V) :
    IsPluriharmonicOn u U =
      (IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U ∧
        IsPlurisubharmonicOn (fun z ↦ (-u z : EReal)) U) :=
  rfl

/-- Equivalence characterization of `Complex.IsPluriharmonicOn`. -/
@[simp, grind =]
theorem isPluriharmonicOn_iff {u : V → ℝ} {U : Set V} :
    IsPluriharmonicOn u U ↔
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U ∧
        IsPlurisubharmonicOn (fun z ↦ (-u z : EReal)) U :=
  Iff.rfl

/-- A function pluriharmonic on `U` is plurisubharmonic on `U` when coerced to `EReal`. -/
theorem IsPluriharmonicOn.isPlurisubharmonicOn {u : V → ℝ} {U : Set V}
    (hu : IsPluriharmonicOn u U) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U :=
  hu.1

/-- If `u` is pluriharmonic on `U`, then `z ↦ (-u z : EReal)` is plurisubharmonic on `U`. -/
theorem IsPluriharmonicOn.isPlurisubharmonicOn_neg {u : V → ℝ} {U : Set V}
    (hu : IsPluriharmonicOn u U) :
    IsPlurisubharmonicOn (fun z ↦ (-u z : EReal)) U :=
  hu.2

/-- A function pluriharmonic on `U` is continuous within `U`. -/
theorem IsPluriharmonicOn.continuousOn {u : V → ℝ} {U : Set V}
    (hu : IsPluriharmonicOn u U) :
    ContinuousOn u U := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.2 ⟨fun z hz r hr ↦ ?_, fun z hz r hr ↦ ?_⟩
  · filter_upwards [hu.2.upperSemicontinuousOn z hz ((-r : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.2 (neg_lt_neg hr))] with w hw
    exact neg_lt_neg_iff.1 (EReal.coe_lt_coe_iff.1 hw)
  · filter_upwards [hu.1.upperSemicontinuousOn z hz (r : EReal)
      (EReal.coe_lt_coe_iff.2 hr)] with w hw
    exact EReal.coe_lt_coe_iff.1 hw

/-- Restriction of a pluriharmonic function to a subset `U' ⊆ U` remains pluriharmonic. -/
theorem IsPluriharmonicOn.mono {u : V → ℝ} {U U' : Set V}
    (hu : IsPluriharmonicOn u U) (hsub : U' ⊆ U) :
    IsPluriharmonicOn u U' :=
  ⟨hu.1.mono hsub, hu.2.mono hsub⟩

/-- Pluriharmonicity on `U` depends only on the values of `u` on `U`. -/
theorem IsPluriharmonicOn.congr {u₁ u₂ : V → ℝ} {U : Set V}
    (hu : IsPluriharmonicOn u₁ U) (h : EqOn u₁ u₂ U) :
    IsPluriharmonicOn u₂ U :=
  ⟨hu.1.congr fun _ hz ↦ congrArg Real.toEReal (h hz),
    hu.2.congr fun _ hz ↦ congrArg (fun t : ℝ ↦ (-t : EReal)) (h hz)⟩

/-- Every real constant function `z ↦ c` is pluriharmonic on `U`. -/
theorem isPluriharmonicOn_const (c : ℝ) (U : Set V) :
    IsPluriharmonicOn (fun _ : V ↦ c) U :=
  ⟨isPlurisubharmonicOn_coe_const c U, isPlurisubharmonicOn_coe_const (-c) U⟩

/-- The zero function is pluriharmonic on `U`. -/
theorem isPluriharmonicOn_zero (U : Set V) :
    IsPluriharmonicOn (0 : V → ℝ) U :=
  isPluriharmonicOn_const 0 U

/-- Negation preserves pluriharmonicity on `U`. -/
theorem IsPluriharmonicOn.neg {u : V → ℝ} {U : Set V}
    (hu : IsPluriharmonicOn u U) :
    IsPluriharmonicOn (-u) U :=
  ⟨hu.2, hu.1.congr fun z _ ↦ by simp [Pi.neg_apply]⟩

/-- Negation preserves and reflects pluriharmonicity on `U`. -/
@[grind =]
theorem isPluriharmonicOn_neg_iff {u : V → ℝ} {U : Set V} :
    IsPluriharmonicOn (-u) U ↔ IsPluriharmonicOn u U :=
  ⟨fun h ↦ neg_neg u ▸ h.neg, IsPluriharmonicOn.neg⟩

/-- Pointwise sums of pluriharmonic functions on `U` are pluriharmonic on `U`. -/
theorem IsPluriharmonicOn.add {u₁ u₂ : V → ℝ} {U : Set V}
    (hu₁ : IsPluriharmonicOn u₁ U) (hu₂ : IsPluriharmonicOn u₂ U) :
    IsPluriharmonicOn (u₁ + u₂) U := by
  refine ⟨?_, ?_⟩
  · refine (hu₁.1.add hu₂.1).congr fun z _ ↦ ?_
    exact (EReal.coe_add (u₁ z) (u₂ z)).symm
  · refine (hu₁.2.add hu₂.2).congr fun z _ ↦ ?_
    have hneg : -(u₁ z) + -(u₂ z) = -(u₁ z + u₂ z) := by ring
    exact (EReal.coe_add (-(u₁ z)) (-(u₂ z))).symm.trans
      (congrArg Real.toEReal hneg)

/-- Real scalar multiples of pluriharmonic functions on `U` are pluriharmonic on `U`. -/
theorem IsPluriharmonicOn.smul {u : V → ℝ} {U : Set V}
    (c : ℝ) (hu : IsPluriharmonicOn u U) :
    IsPluriharmonicOn (c • u) U := by
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨?_, ?_⟩
    · refine (hu.1.const_mul hc).congr fun z _ ↦ ?_
      exact (EReal.coe_mul c (u z)).symm
    · refine (hu.2.const_mul hc).congr fun z _ ↦ ?_
      have hmul : c * -(u z) = -(c * u z) := by ring
      exact (EReal.coe_mul c (-(u z))).symm.trans (congrArg Real.toEReal hmul)
  · have hnc : 0 ≤ -c := neg_nonneg.2 hc.le
    refine ⟨?_, ?_⟩
    · refine (hu.2.const_mul hnc).congr fun z _ ↦ ?_
      have hmul : (-c) * -(u z) = c * u z := by ring
      exact (EReal.coe_mul (-c) (-(u z))).symm.trans (congrArg Real.toEReal hmul)
    · refine (hu.1.const_mul hnc).congr fun z _ ↦ ?_
      have hmul : (-c) * u z = -(c * u z) := by ring
      exact (EReal.coe_mul (-c) (u z)).symm.trans (congrArg Real.toEReal hmul)

/-- Pointwise differences of pluriharmonic functions on `U` are pluriharmonic on `U`. -/
theorem IsPluriharmonicOn.sub {u₁ u₂ : V → ℝ} {U : Set V}
    (hu₁ : IsPluriharmonicOn u₁ U) (hu₂ : IsPluriharmonicOn u₂ U) :
    IsPluriharmonicOn (u₁ - u₂) U :=
  sub_eq_add_neg u₁ u₂ ▸ hu₁.add hu₂.neg

variable (V) in
/-- The `ℝ`-linear subspace of functions `V → ℝ` that are pluriharmonic on `U`. -/
def pluriharmonicSubmodule (U : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {u | IsPluriharmonicOn u U}
  zero_mem' := isPluriharmonicOn_zero U
  add_mem' hu₁ hu₂ := hu₁.add hu₂
  smul_mem' c _ hu := hu.smul c

variable (V) in
/-- Explicit unfolding of `Complex.pluriharmonicSubmodule`. -/
theorem pluriharmonicSubmodule_def (U : Set V) :
    pluriharmonicSubmodule V U =
      { carrier := {u | IsPluriharmonicOn u U}
        zero_mem' := isPluriharmonicOn_zero U
        add_mem' := fun hu₁ hu₂ ↦ hu₁.add hu₂
        smul_mem' := fun c _ hu ↦ hu.smul c } :=
  rfl

/-- Membership characterization for `Complex.pluriharmonicSubmodule`. -/
@[simp, grind =]
theorem mem_pluriharmonicSubmodule_iff {U : Set V} {u : V → ℝ} :
    u ∈ pluriharmonicSubmodule V U ↔ IsPluriharmonicOn u U :=
  Iff.rfl

/-- Every constant real function belongs to `Complex.pluriharmonicSubmodule V U`. -/
theorem const_mem_pluriharmonicSubmodule (c : ℝ) (U : Set V) :
    (fun _ : V ↦ c) ∈ pluriharmonicSubmodule V U :=
  isPluriharmonicOn_const c U

/-- Precomposition with a continuous `ℂ`-linear map `L : W →L[ℂ] V` preserves pluriharmonicity on
`L ⁻¹' U`. -/
theorem IsPluriharmonicOn.comp_continuousLinearMap {u : V → ℝ} {U : Set V}
    (hu : IsPluriharmonicOn u U) (L : W →L[ℂ] V) :
    IsPluriharmonicOn (u ∘ L) (L ⁻¹' U) :=
  ⟨hu.1.comp_continuousLinearMap L, hu.2.comp_continuousLinearMap L⟩

/-- Precomposition with a continuous `ℂ`-linear map `L : W →L[ℂ] V` satisfying `MapsTo L W' U`
preserves pluriharmonicity on `W'`. -/
theorem IsPluriharmonicOn.comp_continuousLinearMap_mapsTo {u : V → ℝ} {U : Set V} {W' : Set W}
    (hu : IsPluriharmonicOn u U) (L : W →L[ℂ] V) (hL : MapsTo L W' U) :
    IsPluriharmonicOn (u ∘ L) W' :=
  (hu.comp_continuousLinearMap L).mono hL

/-- **`C²` Levi-form characterization of pluriharmonicity.** For an open set `U ⊆ V` and a function
`u : V → ℝ` of class `C²` on `U`, `u` is pluriharmonic on `U` if and only if
`(TauCeti.leviForm u z v v).re = 0` for every `z ∈ U` and every `v ∈ V`. -/
theorem isPluriharmonicOn_iff_re_leviForm_eq_zero {u : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    IsPluriharmonicOn u U ↔ ∀ z ∈ U, ∀ v : V, (TauCeti.leviForm u z v v).re = 0 := by
  have hu_neg : ContDiffOn ℝ 2 (-u) U := hu.neg
  have h1 := isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hu
  have h2 := isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hu_neg
  rw [isPluriharmonicOn_iff, h1]
  change (∀ z ∈ U, ∀ v : V, 0 ≤ (TauCeti.leviForm u z v v).re) ∧
      IsPlurisubharmonicOn (fun z ↦ ((-u) z : EReal)) U ↔ _
  rw [h2]
  simp only [TauCeti.leviForm_neg, LinearMap.neg_apply, Complex.neg_re, Left.nonneg_neg_iff]
  exact ⟨fun ⟨hge, hle⟩ z hz v ↦ le_antisymm (hle z hz v) (hge z hz v),
    fun heq ↦ ⟨fun z hz v ↦ (heq z hz v).symm.le, fun z hz v ↦ (heq z hz v).le⟩⟩

/-- For every continuous `ℂ`-linear functional `ℓ : V →L[ℂ] ℂ`, the real part `z ↦ (ℓ z).re` is
pluriharmonic on every subset `U ⊆ V`. -/
theorem isPluriharmonicOn_re_clm (ℓ : V →L[ℂ] ℂ) (U : Set V) :
    IsPluriharmonicOn (fun z ↦ (ℓ z).re) U := by
  have huniv : IsPluriharmonicOn (fun z ↦ (ℓ z).re) univ := by
    have hc2 : ContDiffOn ℝ 2 (fun z ↦ (ℓ z).re) univ :=
      (reCLM.contDiff.comp (ℓ.contDiff.restrict_scalars ℝ)).contDiffOn
    refine (isPluriharmonicOn_iff_re_leviForm_eq_zero isOpen_univ hc2).2 fun z _ v ↦ ?_
    rw [TauCeti.leviForm_re_eq_zero ℓ.contDiff.contDiffAt]
    simp
  exact huniv.mono (subset_univ U)

/-- **Strong maximum principle for pluriharmonic functions.** If `U ⊆ V` is connected and open,
`u : V → ℝ` is pluriharmonic on `U`, and `z₀ ∈ U` satisfies `u z ≤ u z₀` for all `z ∈ U`, then
`u z = u z₀` for every `z ∈ U`. -/
theorem IsPluriharmonicOn.eq_of_le_of_isConnected {u : V → ℝ} {U : Set V}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hu : IsPluriharmonicOn u U)
    {z₀ : V} (hz₀ : z₀ ∈ U) (hmax : ∀ z ∈ U, u z ≤ u z₀) :
    ∀ z ∈ U, u z = u z₀ := fun z hz ↦
  EReal.coe_eq_coe_iff.1 <|
    hu.1.eq_of_le_of_isConnected hU_open hU_conn hz₀
      (fun w hw ↦ EReal.coe_le_coe_iff.2 (hmax w hw)) z hz

/-- **Strong minimum principle for pluriharmonic functions.** If `U ⊆ V` is connected and open,
`u : V → ℝ` is pluriharmonic on `U`, and `z₀ ∈ U` satisfies `u z₀ ≤ u z` for all `z ∈ U`, then
`u z = u z₀` for every `z ∈ U`. -/
theorem IsPluriharmonicOn.eq_of_ge_of_isConnected {u : V → ℝ} {U : Set V}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hu : IsPluriharmonicOn u U)
    {z₀ : V} (hz₀ : z₀ ∈ U) (hmin : ∀ z ∈ U, u z₀ ≤ u z) :
    ∀ z ∈ U, u z = u z₀ := fun z hz ↦
  neg_inj.1 <| hu.neg.eq_of_le_of_isConnected hU_open hU_conn hz₀
    (fun w hw ↦ neg_le_neg (hmin w hw)) z hz

end PluriharmonicNormed

/-! ### Squared-norm separation of plurisubharmonicity and pluriharmonicity -/

section InnerProductWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On any complex inner product space `E`, `z ↦ ‖z‖ ^ 2` is plurisubharmonic on `univ` (and hence
on every subset `U ⊆ E`). -/
theorem isPlurisubharmonicOn_norm_sq :
    IsPlurisubharmonicOn (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) univ := by
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    (contDiff_norm_sq ℂ).contDiffOn).2 fun z _ v ↦ ?_
  have hneg := re_leviForm_neg_norm_sq z v
  change (TauCeti.leviForm (-(fun w : E ↦ ‖w‖ ^ 2)) z v v).re = -‖v‖ ^ 2 at hneg
  rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re,
    neg_inj] at hneg
  rw [hneg]
  exact sq_nonneg ‖v‖

/-- On any nontrivial complex inner product space `E`, `z ↦ ‖z‖ ^ 2` is not pluriharmonic on any
nonempty open subset `U ⊆ E`. -/
theorem not_isPluriharmonicOn_norm_sq [Nontrivial E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsPluriharmonicOn (fun z : E ↦ ‖z‖ ^ 2) U :=
  fun h ↦ not_isPlurisubharmonicOn_neg_norm_sq hU hne h.2

/-- Non-vacuity and separation witness on any nontrivial complex inner product space `E`: there
exists a nonconstant globally pluriharmonic function on `U` (`z ↦ (⟪v, z⟫_ℂ).re`), while
`z ↦ ‖z‖ ^ 2` is globally plurisubharmonic on `univ` yet fails to be pluriharmonic on every
nonempty open subset `U ⊆ E`. -/
theorem exists_isPluriharmonicOn_and_norm_sq_not_isPluriharmonicOn [Nontrivial E]
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    (∃ u : E → ℝ, (∃ z₁ z₂, u z₁ ≠ u z₂) ∧ IsPluriharmonicOn u U) ∧
      (IsPlurisubharmonicOn (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) univ ∧
        ¬ IsPluriharmonicOn (fun z : E ↦ ‖z‖ ^ 2) U) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let ℓ : E →L[ℂ] ℂ := innerSL ℂ v
  refine ⟨⟨fun z ↦ (ℓ z).re, ⟨0, v, ?_⟩, isPluriharmonicOn_re_clm ℓ U⟩,
    isPlurisubharmonicOn_norm_sq, not_isPluriharmonicOn_norm_sq hU hne⟩
  dsimp only
  have h0 : (ℓ 0).re = 0 := by simp [ℓ]
  have hv_re : (ℓ v).re = ‖v‖ ^ 2 := by
    rw [innerSL_apply_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rw [h0, hv_re]
  exact (sq_pos_of_pos (norm_pos_iff.2 hv)).ne

end InnerProductWitness

end Complex

namespace TauCeti

/-! ### Manifold pluriharmonicity via `realIDelDelBar` -/

section ManifoldPluriharmonic

open scoped TauCeti.ComplexManifold

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real-valued function `φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` on a boundaryless complex
manifold `M` modelled on `E` is **manifold pluriharmonic** if its real `(1, 1)`-form
`TauCeti.realIDelDelBar E φ` vanishes identically on `M`. -/
def IsManifoldPluriharmonic (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  realIDelDelBar E φ = 0

variable {E}

/-- Explicit unfolding of `TauCeti.IsManifoldPluriharmonic`. -/
theorem isManifoldPluriharmonic_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsManifoldPluriharmonic E φ = (realIDelDelBar E φ = 0) :=
  rfl

/-- Equivalence characterization of `TauCeti.IsManifoldPluriharmonic`. -/
@[simp, grind =]
theorem isManifoldPluriharmonic_iff {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    IsManifoldPluriharmonic E φ ↔ realIDelDelBar E φ = 0 :=
  Iff.rfl

/-- Every smooth constant real function on `M` is manifold pluriharmonic. -/
theorem isManifoldPluriharmonic_const (c : ℝ) :
    IsManifoldPluriharmonic E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :=
  realIDelDelBar_const c

/-- The zero smooth function on `M` is manifold pluriharmonic. -/
theorem isManifoldPluriharmonic_zero :
    IsManifoldPluriharmonic E (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :=
  map_zero (realIDelDelBar E)

/-- Sums of manifold pluriharmonic functions are manifold pluriharmonic. -/
theorem IsManifoldPluriharmonic.add {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : IsManifoldPluriharmonic E φ) (hψ : IsManifoldPluriharmonic E ψ) :
    IsManifoldPluriharmonic E (φ + ψ) := by
  rw [isManifoldPluriharmonic_iff, map_add, hφ, hψ, add_zero]

/-- Negation preserves manifold pluriharmonicity. -/
theorem IsManifoldPluriharmonic.neg {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : IsManifoldPluriharmonic E φ) :
    IsManifoldPluriharmonic E (-φ) := by
  rw [isManifoldPluriharmonic_iff, map_neg, hφ, neg_zero]

/-- Real scalar multiplication preserves manifold pluriharmonicity. -/
theorem IsManifoldPluriharmonic.smul (c : ℝ) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : IsManifoldPluriharmonic E φ) :
    IsManifoldPluriharmonic E (c • φ) := by
  rw [isManifoldPluriharmonic_iff, map_smul, hφ, smul_zero]

/-- Differences of manifold pluriharmonic functions are manifold pluriharmonic. -/
theorem IsManifoldPluriharmonic.sub {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : IsManifoldPluriharmonic E φ) (hψ : IsManifoldPluriharmonic E ψ) :
    IsManifoldPluriharmonic E (φ - ψ) := by
  rw [isManifoldPluriharmonic_iff, map_sub, hφ, hψ, sub_zero]

variable (E M) in
/-- The `ℝ`-linear subspace of manifold pluriharmonic smooth functions
`ker (TauCeti.realIDelDelBar E)` in `C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯`. -/
def manifoldPluriharmonicSubmodule : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  LinearMap.ker (realIDelDelBar (M := M) E)

variable (E M) in
/-- Explicit unfolding of `TauCeti.manifoldPluriharmonicSubmodule`. -/
theorem manifoldPluriharmonicSubmodule_def :
    manifoldPluriharmonicSubmodule E M = LinearMap.ker (realIDelDelBar (M := M) E) :=
  rfl

/-- Membership characterization for `TauCeti.manifoldPluriharmonicSubmodule`. -/
@[simp, grind =]
theorem mem_manifoldPluriharmonicSubmodule_iff {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    φ ∈ manifoldPluriharmonicSubmodule E M ↔ IsManifoldPluriharmonic E φ :=
  Iff.rfl

/-- Every smooth constant real function belongs to `TauCeti.manifoldPluriharmonicSubmodule E M`. -/
theorem const_mem_manifoldPluriharmonicSubmodule (c : ℝ) :
    (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ manifoldPluriharmonicSubmodule E M :=
  isManifoldPluriharmonic_const c

/-- Adding a manifold pluriharmonic function leaves `SmoothTwoForm.perturbedForm` unchanged. -/
theorem IsManifoldPluriharmonic.perturbedForm_add_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hψ : IsManifoldPluriharmonic E ψ) :
    σ.perturbedForm (φ + ψ) = σ.perturbedForm φ := by
  rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def, map_add,
    isManifoldPluriharmonic_iff.1 hψ, add_zero]

end ManifoldPluriharmonic

section ManifoldPluriharmonicWitnesses

open scoped TauCeti.ComplexManifold

/-- The smooth real coordinate `z ↦ z.re` on `ℂ`, bundled in `C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯`. -/
def complexPlaneRe : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z : ℂ ↦ z.re, Complex.reCLM.contDiff.contMDiff⟩

/-- Explicit unfolding of `TauCeti.complexPlaneRe`. -/
theorem complexPlaneRe_def :
    complexPlaneRe = ⟨fun z : ℂ ↦ z.re, Complex.reCLM.contDiff.contMDiff⟩ :=
  rfl

/-- Pointwise evaluation of `TauCeti.complexPlaneRe`. -/
@[simp, grind =]
theorem complexPlaneRe_apply (z : ℂ) : complexPlaneRe z = z.re :=
  rfl

/-- **Positive manifold pluriharmonic witness on `ℂ`**: `complexPlaneRe` (`z ↦ z.re`) is manifold
pluriharmonic on `ℂ`. -/
theorem isManifoldPluriharmonic_complexPlaneRe :
    IsManifoldPluriharmonic ℂ complexPlaneRe := by
  rw [isManifoldPluriharmonic_iff]
  have hfn : (complexPlaneRe : ℂ → ℝ) = Complex.reCLM := rfl
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ complexPlaneRe).val
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC ℂ complexPlaneRe).isSmoothForm).differentiable
      (by simp)
  have hη (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      (realHalfDC ℂ complexPlaneRe).val z ![v] =
        (2⁻¹ : ℝ) * (NormedSpace.fromTangentSpace z v).im := by
    rw [realHalfDC_apply, mvfderiv_eq_fderiv_apply, hfn]
    have hvI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v : ℂ) =
        Complex.I * NormedSpace.fromTangentSpace z v :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z _).symm.trans
        ((NormedSpace.fromTangentSpace_apply z _).trans
          ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v).trans
            (smul_eq_mul Complex.I (NormedSpace.fromTangentSpace z v))))
    rw [hvI, (Complex.reCLM.hasFDerivAt (x := z)).fderiv]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    ring
  have hconst_Θ (u y : ℂ) : Θ y (fun _ ↦ u) = (2⁻¹ : ℝ) * u.im := by
    have hv : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ) y)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u] := by
      ext i
      fin_cases i
      exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) y u).symm
    change (realHalfDC ℂ complexPlaneRe).val y (fun _ ↦ u) = _
    rw [hv, hη, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply]
  have hΘ_eq : Θ = fun _ ↦ Θ 0 := by
    funext y
    ext v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv, hconst_Θ, hconst_Θ]
  ext z w
  have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
  let u₀ : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z (w 0)
  let u₁ : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z (w 1)
  have hvec : ![w 0, w 1] = (![u₀, u₁] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) z) := by
    ext i
    fin_cases i <;> exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z _).symm
  have hzero : (0 : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ).val z w = 0 := rfl
  rw [hzero, hw, coe_realIDelDelBar, hvec]
  refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u₀, u₁])
    (mextDeriv_eq_extDeriv (realHalfDC ℂ complexPlaneRe).val z)).trans
    (extDeriv_apply_pair_of_differentiableAt (hdΘ z) u₀ u₁)).trans ?_
  have hc1 : (fun y : ℂ ↦ Θ y fun _ ↦ u₁) = Function.const ℂ (Θ 0 fun _ ↦ u₁) := by
    funext y; exact congrArg (fun F : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ ↦ F y fun _ ↦ u₁) hΘ_eq
  have hc0 : (fun y : ℂ ↦ Θ y fun _ ↦ u₀) = Function.const ℂ (Θ 0 fun _ ↦ u₀) := by
    funext y; exact congrArg (fun F : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ ↦ F y fun _ ↦ u₀) hΘ_eq
  rw [hc1, hc0, fderiv_const, fderiv_const]
  simp

/-- **Negative manifold pluriharmonic witness on `ℂ`**: `complexPlaneNegNormSq` (`z ↦ -|z|²`) is
not manifold pluriharmonic on `ℂ`. -/
theorem not_isManifoldPluriharmonic_complexPlaneNegNormSq :
    ¬ IsManifoldPluriharmonic ℂ complexPlaneNegNormSq := by
  intro hph
  apply complexPlaneNegNormSq_notMem_kahlerPotentials
  have hpert : complexPlaneKahlerForm.perturbedForm complexPlaneNegNormSq =
      complexPlaneKahlerForm := by
    simpa only [zero_add, SmoothTwoForm.perturbedForm_zero] using
      IsManifoldPluriharmonic.perturbedForm_add_eq (σ := complexPlaneKahlerForm) 0 hph
  rw [SmoothTwoForm.mem_kahlerPotentials_iff, hpert]
  exact isKahler_complexPlaneKahlerForm.tames

/-- Non-vacuity and non-tautology witness for `TauCeti.IsManifoldPluriharmonic` on `ℂ`: `ℂ` is
nontrivial, `complexPlaneRe` is nonconstant and manifold pluriharmonic, and
`complexPlaneNegNormSq` is smooth yet not manifold pluriharmonic. -/
theorem exists_nontrivial_isManifoldPluriharmonic_witnesses :
    Nontrivial ℂ ∧
      (∃ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
        (∃ z₁ z₂ : ℂ, φ z₁ ≠ φ z₂) ∧ IsManifoldPluriharmonic ℂ φ) ∧
      (∃ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯, ¬ IsManifoldPluriharmonic ℂ ψ) :=
  ⟨inferInstance,
    ⟨complexPlaneRe, ⟨0, 1, by simp⟩, isManifoldPluriharmonic_complexPlaneRe⟩,
    ⟨complexPlaneNegNormSq, not_isManifoldPluriharmonic_complexPlaneNegNormSq⟩⟩

end ManifoldPluriharmonicWitnesses

end TauCeti

/-! ### Canonical `EReal` potential cutoffs, polar loci, and compact USC bounds -/

namespace EReal

/-- `EReal.abs` is Borel measurable from `EReal` to `ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_abs : Measurable EReal.abs :=
  measurable_of_measurable_real <| by
    have hm : Measurable fun p : ℝ ↦ ENNReal.ofReal |p| :=
      continuous_abs.measurable.ennreal_ofReal
    simpa only [EReal.abs_def] using hm

section CutoffAndPolarLocus

variable {X : Type*}

/-- Canonical extended-real potential cutoff `v_{(-c)}(x) = max (v x) (-c : ℝ)` of `v : X → EReal`
at real floor `-c`. -/
def potentialCutoff (v : X → EReal) (c : ℝ) (x : X) : EReal :=
  max (v x) ((-c : ℝ) : EReal)

/-- Explicit unfolding of `EReal.potentialCutoff`. -/
theorem potentialCutoff_def (v : X → EReal) (c : ℝ) :
    potentialCutoff v c = fun x ↦ max (v x) ((-c : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `EReal.potentialCutoff`. -/
@[simp, grind =]
theorem potentialCutoff_apply (v : X → EReal) (c : ℝ) (x : X) :
    potentialCutoff v c x = max (v x) ((-c : ℝ) : EReal) :=
  rfl

/-- Every value `EReal.potentialCutoff v c x` is bounded below by `(-c : ℝ)`. -/
theorem neg_coe_le_potentialCutoff (v : X → EReal) (c : ℝ) (x : X) :
    ((-c : ℝ) : EReal) ≤ potentialCutoff v c x :=
  le_max_right _ _

/-- Every potential `v` is pointwise bounded above by `EReal.potentialCutoff v c`. -/
theorem le_potentialCutoff (v : X → EReal) (c : ℝ) (x : X) :
    v x ≤ potentialCutoff v c x :=
  le_max_left _ _

/-- `EReal.potentialCutoff v c x` never equals `⊥`. -/
theorem potentialCutoff_ne_bot (v : X → EReal) (c : ℝ) (x : X) :
    potentialCutoff v c x ≠ ⊥ :=
  ((EReal.bot_lt_coe (-c)).trans_le (neg_coe_le_potentialCutoff v c x)).ne'

/-- If `v x < ⊤`, then `EReal.potentialCutoff v c x < ⊤`. -/
theorem potentialCutoff_lt_top {v : X → EReal} (c : ℝ) {x : X} (hx : v x < ⊤) :
    potentialCutoff v c x < ⊤ :=
  max_lt hx (EReal.coe_lt_top (-c))

/-- `EReal.potentialCutoff v c` is antitone in the cutoff parameter `c`: larger `c` lowers the
floor `-c`. -/
theorem potentialCutoff_antitone (v : X → EReal) :
    Antitone (potentialCutoff v) := fun _ _ hcd x ↦
  max_le_max_left (v x) (EReal.coe_le_coe_iff.2 (neg_le_neg hcd))

/-- The **polar locus** `P(v) = {x : X | v x = ⊥}` where an extended-real potential `v` takes the
value `-∞`. -/
def polarLocus (v : X → EReal) : Set X :=
  {x | v x = ⊥}

/-- Explicit unfolding of `EReal.polarLocus`. -/
theorem polarLocus_def (v : X → EReal) :
    polarLocus v = {x | v x = ⊥} :=
  rfl

/-- Membership characterization for `EReal.polarLocus`. -/
@[simp, grind =]
theorem mem_polarLocus_iff {v : X → EReal} {x : X} :
    x ∈ polarLocus v ↔ v x = ⊥ :=
  Iff.rfl

/-- The polar locus of any canonical cutoff `EReal.potentialCutoff v c` is empty. -/
@[simp]
theorem polarLocus_potentialCutoff (v : X → EReal) (c : ℝ) :
    polarLocus (potentialCutoff v c) = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ potentialCutoff_ne_bot v c x hx

/-- Non-vacuity and non-tautology witness for `EReal.polarLocus` and `EReal.potentialCutoff` on a
nontrivial carrier: `polarLocus` can be nonempty while its canonical cutoff has empty polar locus.
-/
theorem exists_polarLocus_nonempty_and_empty [Nontrivial X] :
    (∃ v : X → EReal, (polarLocus v).Nonempty ∧ (polarLocus v)ᶜ.Nonempty) ∧
      ∀ (v : X → EReal) (c : ℝ), polarLocus (potentialCutoff v c) = ∅ := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let v : X → EReal := fun x ↦ if x = x₀ then ⊥ else 0
  refine ⟨⟨v, ⟨x₀, by simp [v]⟩, ⟨x₁, by simp [v, hne.symm]⟩⟩, polarLocus_potentialCutoff⟩

/-- On a nonempty compact topological space `X`, any upper semicontinuous function `v : X → EReal`
with `v x < ⊤` everywhere is uniformly bounded above by a real constant `M : ℝ`. -/
theorem exists_forall_le_coe_of_upperSemicontinuous [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {v : X → EReal} (hv_usc : UpperSemicontinuous v) (hv_top : ∀ x, v x < ⊤) :
    ∃ M : ℝ, ∀ x : X, v x ≤ (M : EReal) := by
  obtain ⟨x₀, -, hmax⟩ :=
    (hv_usc.upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
  have hle : ∀ x : X, v x ≤ v x₀ := fun x ↦ isMaxOn_iff.1 hmax x (mem_univ x)
  rcases eq_bot_or_bot_lt (v x₀) with hbot | hbot
  · exact ⟨0, fun x ↦ (hle x).trans (hbot.trans_le (EReal.bot_lt_coe 0).le)⟩
  · lift v x₀ to ℝ using ⟨(hv_top x₀).ne, hbot.ne'⟩ with M
    exact ⟨M, hle⟩

/-- On a nonempty compact topological space `X`, if `v : X → EReal` is upper semicontinuous with
`v x < ⊤` everywhere, then there exists `M : ℝ` such that for every real cutoff parameter `c : ℝ`
and every `x : X`, `EReal.potentialCutoff v c x` lies in `[(-c : EReal), (max M (-c) : EReal)]`. -/
theorem exists_forall_potentialCutoff_mem_Icc_of_upperSemicontinuous [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {v : X → EReal} (hv_usc : UpperSemicontinuous v)
    (hv_top : ∀ x, v x < ⊤) :
    ∃ M : ℝ, (∀ x : X, v x ≤ (M : EReal)) ∧
      ∀ (c : ℝ) (x : X),
        potentialCutoff v c x ∈ Icc ((-c : ℝ) : EReal) ((max M (-c) : ℝ) : EReal) := by
  obtain ⟨M, hM⟩ := exists_forall_le_coe_of_upperSemicontinuous hv_usc hv_top
  refine ⟨M, hM, fun c x ↦ ⟨neg_coe_le_potentialCutoff v c x, ?_⟩⟩
  rw [potentialCutoff_apply]
  exact max_le
    ((hM x).trans (EReal.coe_le_coe_iff.2 (le_max_left M (-c))))
    (EReal.coe_le_coe_iff.2 (le_max_right M (-c)))

end CutoffAndPolarLocus

end EReal

/-! ### Measure vanishing of polar and `+∞` loci for `L^1`-bounded `EReal` potentials -/

namespace MeasureTheory

section PolarNullity

variable {X : Type*} [MeasurableSpace X]

/-- Any measurable set `E` on which `v x = ⊥` (or `v x = ⊤`, so `(v x).abs = ⊤`) has measure zero
whenever `∫⁻ x, (v x).abs ∂μ < ⊤`, without any measurability assumption on `v`. -/
theorem measure_eq_zero_of_lintegral_abs_lt_top {μ : Measure X} {v : X → EReal}
    (habs : ∫⁻ x, (v x).abs ∂μ < ⊤) {E : Set X} (hE : MeasurableSet E)
    (htop : ∀ x ∈ E, (v x).abs = ⊤) :
    μ E = 0 := by
  by_contra hne
  have hle : (⊤ : ℝ≥0∞) ≤ ∫⁻ x, (v x).abs ∂μ := by
    calc (⊤ : ℝ≥0∞) = ⊤ * μ E := (ENNReal.top_mul hne).symm
      _ = ∫⁻ _ in E, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const E ⊤).symm
      _ = ∫⁻ x in E, (v x).abs ∂μ :=
          setLIntegral_congr_fun hE fun x hx ↦ (htop x hx).symm
      _ ≤ ∫⁻ x, (v x).abs ∂μ := setLIntegral_le_lintegral E _
  exact habs.not_ge hle

/-- **Polar-locus measure vanishing.** If `v : X → EReal` has `AEMeasurable (fun x ↦ (v x).abs) μ`
and `∫⁻ x, (v x).abs ∂μ < ⊤`, then `μ (EReal.polarLocus v) = 0`. -/
theorem measure_polarLocus_eq_zero {μ : Measure X} {v : X → EReal}
    (hv : AEMeasurable (fun x ↦ (v x).abs) μ) (habs : ∫⁻ x, (v x).abs ∂μ < ⊤) :
    μ (EReal.polarLocus v) = 0 :=
  measure_mono_null (fun _ hx ↦ by simp [EReal.mem_polarLocus_iff.1 hx])
    (measure_eq_top_of_lintegral_ne_top hv habs.ne)

/-- Measurable specialization of `MeasureTheory.measure_polarLocus_eq_zero`: if `v : X → EReal` is
measurable and `∫⁻ x, (v x).abs ∂μ < ⊤`, then `μ (EReal.polarLocus v) = 0`. -/
theorem measure_polarLocus_eq_zero_of_measurable {μ : Measure X} {v : X → EReal}
    (hv : Measurable v) (habs : ∫⁻ x, (v x).abs ∂μ < ⊤) :
    μ (EReal.polarLocus v) = 0 :=
  measure_polarLocus_eq_zero (EReal.measurable_abs.comp hv).aemeasurable habs

/-- **`+∞`-locus measure vanishing.** If `v : X → EReal` has `AEMeasurable (fun x ↦ (v x).abs) μ`
and `∫⁻ x, (v x).abs ∂μ < ⊤`, then `μ {x | v x = ⊤} = 0`. -/
theorem measure_eq_top_eq_zero {μ : Measure X} {v : X → EReal}
    (hv : AEMeasurable (fun x ↦ (v x).abs) μ) (habs : ∫⁻ x, (v x).abs ∂μ < ⊤) :
    μ {x | v x = ⊤} = 0 :=
  measure_mono_null (fun _ hx ↦ by
    have htop : v _ = ⊤ := hx
    simp [htop])
    (measure_eq_top_of_lintegral_ne_top hv habs.ne)

/-- Measurable specialization of `MeasureTheory.measure_eq_top_eq_zero`: if `v : X → EReal` is
measurable and `∫⁻ x, (v x).abs ∂μ < ⊤`, then `μ {x | v x = ⊤} = 0`. -/
theorem measure_eq_top_eq_zero_of_measurable {μ : Measure X} {v : X → EReal}
    (hv : Measurable v) (habs : ∫⁻ x, (v x).abs ∂μ < ⊤) :
    μ {x | v x = ⊤} = 0 :=
  measure_eq_top_eq_zero (EReal.measurable_abs.comp hv).aemeasurable habs

end PolarNullity

end MeasureTheory

/-! ### Kawamata log terminal disk integrability and polar-coordinate evaluation on `ℂ` -/

namespace Complex

section KltDiskIntegrability

private lemma setLIntegral_ball_norm_fn (R : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in ball (0 : ℂ) R, g ‖z‖) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r * g r := by
  let f : ℂ → ℝ≥0∞ := (ball (0 : ℂ) R).indicator fun z ↦ g ‖z‖
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm f]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  let F : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) R).indicator fun r ↦ ENNReal.ofReal r * g r
  let G : ℝ → ℝ≥0∞ := (Ioo (-Real.pi) Real.pi).indicator fun _ ↦ (1 : ℝ≥0∞)
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p) = F p.1 * G p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) R ↔ r < R := by
      simp [abs_of_pos hr]
    by_cases hrR : r < R
    · have hr_ioo : r ∈ Ioo (0 : ℝ) R := ⟨hr, hrR⟩
      simp only [f, F, G, smul_eq_mul, indicator_of_mem (hmem.2 hrR), indicator_of_mem hr_ioo,
        indicator_of_mem hθ, Complex.norm_polarCoord_symm, abs_of_pos hr, mul_one]
    · have hr_not : r ∉ Ioo (0 : ℝ) R := fun h ↦ hrR h.2
      simp only [f, F, G, smul_eq_mul, indicator_of_notMem (mt hmem.1 hrR),
        indicator_of_notMem hr_not, mul_zero, zero_mul]
  have hzero_compl : ∀ p ∉ polarCoord.target, F p.1 * G p.2 = 0 := by
    rintro ⟨r, θ⟩ hp
    rw [htarget, mem_prod] at hp
    by_cases hr : r ∈ Ioo (0 : ℝ) R
    · have hθ : θ ∉ Ioo (-Real.pi) Real.pi := fun h ↦ hp ⟨hr.1, h⟩
      simp only [G, indicator_of_notMem hθ, mul_zero]
    · simp only [F, indicator_of_notMem hr, zero_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    ← lintegral_indicator polarCoord.open_target.measurableSet]
  have hind_eq : polarCoord.target.indicator (fun p : ℝ × ℝ ↦ F p.1 * G p.2) =
      fun p : ℝ × ℝ ↦ F p.1 * G p.2 := by
    funext p
    by_cases hp : p ∈ polarCoord.target
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp, hzero_compl p hp]
  have hF_meas : Measurable F :=
    (measurable_id.ennreal_ofReal.mul hg).indicator measurableSet_Ioo
  have hG_meas : Measurable G := measurable_const.indicator measurableSet_Ioo
  rw [hind_eq, Measure.volume_eq_prod, lintegral_prod_mul hF_meas.aemeasurable hG_meas.aemeasurable,
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
    setLIntegral_one, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]

/-- **Polar-coordinate evaluation of singular monomial weights on a complex disk.** For `0 < R` and
`β < 1`, the planar Lebesgue integral of `z ↦ ‖z‖ ^ (-2 * β)` on `ball (0 : ℂ) R` equals
`ENNReal.ofReal (Real.pi * R ^ (2 - 2 * β) / (1 - β))`. -/
theorem setLIntegral_ball_norm_rpow_neg_two_mul {R β : ℝ} (hR : 0 < R) (hβ : β < 1) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (-2 * β))) =
      ENNReal.ofReal (Real.pi * R ^ (2 - 2 * β) / (1 - β)) := by
  have hg : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-2 * β)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [setLIntegral_ball_norm_fn R (g := fun r ↦ ENNReal.ofReal (r ^ (-2 * β))) hg]
  have hpoint : ∀ r ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal r * ENNReal.ofReal (r ^ (-2 * β)) =
        ENNReal.ofReal (r ^ (1 - 2 * β)) := fun r hr ↦ by
    rw [← ENNReal.ofReal_mul hr.1.le, sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_one, neg_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpoint,
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hR.le,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 1
  have h1 : 1 - 2 * β + 1 = 2 - 2 * β := by ring
  rw [h1]
  field_simp [(sub_pos.2 hβ).ne']

/-- For `0 < R` and `β < 1`, the planar Lebesgue integral of `z ↦ ‖z‖ ^ (-2 * β)` on
`ball (0 : ℂ) R` is finite. -/
theorem setLIntegral_ball_norm_rpow_neg_two_mul_lt_top {R β : ℝ} (hR : 0 < R) (hβ : β < 1) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (-2 * β))) < ⊤ := by
  rw [setLIntegral_ball_norm_rpow_neg_two_mul hR hβ]
  exact ENNReal.ofReal_lt_top

/-- **Kawamata log terminal `L^p` disk integrability.** For `0 < R`, `1 < p`, `p ≠ ⊤`, and
`p.toReal * a < 1`, the singular monomial weight `z ↦ ‖z‖ ^ (-2 * a)` belongs to
`MemLp · p (volume.restrict (ball (0 : ℂ) R))`. -/
theorem memLp_ball_norm_rpow_neg_two_mul {R a : ℝ} {p : ℝ≥0∞} (hR : 0 < R)
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (hpa : p.toReal * a < 1) :
    MemLp (fun z : ℂ ↦ ‖z‖ ^ (-2 * a)) p (volume.restrict (ball (0 : ℂ) R)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ (-2 * a))
      (volume.restrict (ball (0 : ℂ) R)) :=
    (measurable_norm.pow_const _).aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hptop hm]
  have hcongr : ∀ z : ℂ, ‖‖z‖ ^ (-2 * a)‖ₑ ^ p.toReal =
      ENNReal.ofReal (‖z‖ ^ (-2 * (p.toReal * a))) := fun z ↦ by
    have hnn : 0 ≤ ‖z‖ ^ (-2 * a) := Real.rpow_nonneg (norm_nonneg z) _
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hpr_pos.le,
      ← Real.rpow_mul (norm_nonneg z)]
    ring_nf
  simp_rw [hcongr]
  exact setLIntegral_ball_norm_rpow_neg_two_mul_lt_top hR hpa

/-- **Log-canonical and non-klt disk divergence.** For `0 < R` and `1 ≤ β`, the planar Lebesgue
integral of `z ↦ ‖z‖ ^ (-2 * β)` on `ball (0 : ℂ) R` diverges to `⊤`. -/
theorem setLIntegral_ball_norm_rpow_neg_two_mul_eq_top {R β : ℝ} (hR : 0 < R) (hβ : 1 ≤ β) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (-2 * β))) = ⊤ := by
  have hg : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-2 * β)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [setLIntegral_ball_norm_fn R (g := fun r ↦ ENNReal.ofReal (r ^ (-2 * β))) hg]
  have hpoint : ∀ r ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal r * ENNReal.ofReal (r ^ (-2 * β)) =
        ENNReal.ofReal (r ^ (1 - 2 * β)) := fun r hr ↦ by
    rw [← ENNReal.ofReal_mul hr.1.le, sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_one, neg_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpoint]
  have hrad_top : (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (1 - 2 * β))) = ⊤ := by
    by_contra hne
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun r : ℝ ↦ r ^ (1 - 2 * β) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact Real.rpow_nonneg hr.1.le _
    have hm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (1 - 2 * β))
        (volume.restrict (Ioo (0 : ℝ) R)) :=
      (measurable_id.pow_const _).aestronglyMeasurable
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ (1 - 2 * β)) (Ioo (0 : ℝ) R) :=
      (lintegral_ofReal_ne_top_iff_integrable hm hnn).1 hne
    have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).1 hint
    linarith
  rw [hrad_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne']

end KltDiskIntegrability

end Complex

end

end
