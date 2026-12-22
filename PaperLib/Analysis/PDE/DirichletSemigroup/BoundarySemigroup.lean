module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.DirichletSemigroup.Domination
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
import PaperLib.Analysis.EllipticPDE.NonDivergence
import PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.Semigroups.Dissipative.Basic
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The $C_0(\overline{\Omega})$ Dirichlet Semigroup, Instantaneous Smoothing, and Duhamel Regularity

Constructs `DirichletC0Space Ω` of bounded continuous functions on `closure Ω` vanishing on
`frontier Ω`, proves test-function density and injectivity of the $L^1$/$L^2$ embeddings, builds the
classical $C^{2,\alpha}$ Dirichlet resolvent and $C_0(\overline{\Omega})$ contraction semigroup
`dirichletSemigroupC0` on any bounded $C^{2,\alpha}$ domain $\Omega \subset \mathbb{R}^n$, and
establishes instantaneous $L^1(\Omega) \to C_0(\overline{\Omega})$ smoothing
`dirichletSemigroupL1ToC0` and $C((0, T]; C_0(\overline{\Omega}))$ Duhamel regularity.

## Main declarations

* `TauCeti.PDE.dirichletC0Submodule`, `TauCeti.PDE.DirichletC0Space`,
  `TauCeti.PDE.nontrivial_dirichletC0Space`, `TauCeti.PDE.ofTestFunctionC0`,
  `TauCeti.PDE.denseRange_ofTestFunctionC0`, `TauCeti.PDE.dirichletC0ToL2`,
  `TauCeti.PDE.dirichletC0ToL1`, `TauCeti.PDE.dirichletC0ToL2_injective`,
  `TauCeti.PDE.dirichletC0ToL1_injective`, `TauCeti.PDE.denseRange_dirichletC0ToL1`
* `TauCeti.PDE.dirichletResolventC0`, `TauCeti.PDE.dirichletLaplacianC0`,
  `TauCeti.PDE.isMDissipative_dirichletLaplacianC0`, `TauCeti.PDE.dirichletSemigroupC0`,
  `TauCeti.PDE.dirichletC0ToL2_dirichletSemigroupC0`,
  `TauCeti.PDE.dirichletC0ToL1_dirichletSemigroupC0`
* `TauCeti.PDE.dirichletSemigroupL1ToC0`, `TauCeti.PDE.opNorm_dirichletSemigroupL1ToC0_le`,
  `TauCeti.PDE.dirichletC0ToL1_dirichletSemigroupL1ToC0`,
  `TauCeti.PDE.continuousOn_dirichletSemigroupL1ToC0`,
  `TauCeti.PDE.exists_dirichletC0_duhamel_representative`

## References

* Maciej Tadej, Ricardo Martinez-Garcia, Michael Hecht, *Extinction and persistence criteria in
  non-local Klausmeier model of vegetation dynamics on flat landscapes*, arXiv:2601.06681 (2026)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric NormedSpace Set TopologicalSpace TauCeti.Semigroups
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient InnerProductSpace
  Laplacian NNReal Real Topology

/-! ### Section 1: `DirichletC0Space`, $L^p$ embeddings, and test-function density -/

section DirichletC0Space
variable {E : Type*} [TopologicalSpace E]

/-- The closed subspace of bounded continuous real-valued functions on `closure Ω` vanishing on
`frontier Ω`. On any domain with compact closure this is `C₀(closure Ω)`. -/
def dirichletC0Submodule (Ω : Set E) : Submodule ℝ (closure Ω →ᵇ ℝ) where
  carrier := {f | ∀ x (hx : x ∈ frontier Ω), f ⟨x, frontier_subset_closure hx⟩ = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by rw [FunLike.coe_add, Pi.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' c f hf x hx := by
    change c * f ⟨x, frontier_subset_closure hx⟩ = 0; rw [hf x hx, mul_zero]

@[simp, grind =]
theorem mem_dirichletC0Submodule_iff {Ω : Set E} {f : closure Ω →ᵇ ℝ} :
    f ∈ dirichletC0Submodule Ω ↔
      ∀ x (hx : x ∈ frontier Ω), f ⟨x, frontier_subset_closure hx⟩ = 0 := by rfl

/-- `dirichletC0Submodule Ω` is closed in `closure Ω →ᵇ ℝ`. -/
theorem isClosed_dirichletC0Submodule (Ω : Set E) :
    IsClosed (dirichletC0Submodule Ω : Set (closure Ω →ᵇ ℝ)) := by
  have heq : (dirichletC0Submodule Ω : Set (closure Ω →ᵇ ℝ)) =
      ⋂ x : frontier Ω, (BoundedContinuousFunction.evalCLM ℝ
        (⟨x.val, frontier_subset_closure x.property⟩ : closure Ω)) ⁻¹' {0} := by
    ext f; simp only [SetLike.mem_coe, mem_dirichletC0Submodule_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, BoundedContinuousFunction.evalCLM_apply,
      Subtype.forall]
  rw [heq]; exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (BoundedContinuousFunction.evalCLM ℝ _).continuous

/-- The Banach space `C₀(closure Ω)` of bounded continuous functions on `closure Ω` vanishing on
`frontier Ω`, equipped with the supremum norm inherited from `closure Ω →ᵇ ℝ`. -/
@[expose] def DirichletC0Space (Ω : Set E) : Type _ := dirichletC0Submodule Ω

namespace DirichletC0Space
variable {Ω : Set E}

instance instNormedAddCommGroup : NormedAddCommGroup (DirichletC0Space Ω) := by
  unfold DirichletC0Space; infer_instance

instance instNormedSpace : NormedSpace ℝ (DirichletC0Space Ω) := by
  unfold DirichletC0Space; infer_instance

instance instCompleteSpace : CompleteSpace (DirichletC0Space Ω) :=
  (isClosed_dirichletC0Submodule Ω).completeSpace_coe

instance instFunLike : FunLike (DirichletC0Space Ω) (closure Ω) ℝ where
  coe f := (f.val : closure Ω → ℝ)
  coe_injective _ _ h := Subtype.ext (BoundedContinuousFunction.ext (congrFun h))

/-- Underlying bounded continuous function on `closure Ω`. -/
def toBoundedContinuousFunction (f : DirichletC0Space Ω) : closure Ω →ᵇ ℝ := f.val

@[ext] theorem ext {f g : DirichletC0Space Ω} (h : ∀ x : closure Ω, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem zero_apply (x : closure Ω) : (0 : DirichletC0Space Ω) x = 0 := by rfl

@[simp, grind =] theorem add_apply (f g : DirichletC0Space Ω) (x : closure Ω) :
    (f + g) x = f x + g x := by rfl

@[simp, grind =] theorem sub_apply (f g : DirichletC0Space Ω) (x : closure Ω) :
    (f - g) x = f x - g x := by rfl

@[simp, grind =] theorem neg_apply (f : DirichletC0Space Ω) (x : closure Ω) :
    (-f) x = -f x := by rfl

@[simp, grind =] theorem smul_apply (c : ℝ) (f : DirichletC0Space Ω) (x : closure Ω) :
    (c • f) x = c * f x := by rfl

@[simp] theorem eq_zero_of_mem_frontier (f : DirichletC0Space Ω) {x : E} (hx : x ∈ frontier Ω) :
    f ⟨x, frontier_subset_closure hx⟩ = 0 := f.property x hx

/-- The norm on `DirichletC0Space Ω` is the supremum norm on `closure Ω →ᵇ ℝ`. -/
theorem norm_def (f : DirichletC0Space Ω) : ‖f‖ = ‖f.toBoundedContinuousFunction‖ := by rfl

theorem abs_apply_le (f : DirichletC0Space Ω) (x : closure Ω) : |f x| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs, norm_def]; exact f.toBoundedContinuousFunction.norm_coe_le_norm x

theorem norm_le_iff (f : DirichletC0Space Ω) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : closure Ω, |f x| ≤ C := by
  rw [norm_def, BoundedContinuousFunction.norm_le hC]; simp only [Real.norm_eq_abs]; rfl

/-- Construct an element of `DirichletC0Space Ω` from a function continuous on compact `closure Ω`
and vanishing on `frontier Ω`. -/
def ofContinuousOn {Ω : Set E} (hK : IsCompact (closure Ω)) {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hbdy : ∀ z ∈ frontier Ω, u z = 0) : DirichletC0Space Ω :=
  let hbdd := hK.exists_bound_of_continuousOn hu
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x : closure Ω ↦ u x.val) hu.domRestrict
    hbdd.choose fun x ↦ hbdd.choose_spec x.val x.property, fun x hx ↦ hbdy x hx⟩

@[simp, grind =] theorem ofContinuousOn_apply {Ω : Set E} (hK : IsCompact (closure Ω))
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) (hbdy : ∀ z ∈ frontier Ω, u z = 0)
    (x : closure Ω) : ofContinuousOn hK hu hbdy x = u x.val := by rfl

/-- Zero extension of `f ∈ DirichletC0Space Ω` from `closure Ω` to the ambient space `E`. -/
def extendZero (f : DirichletC0Space Ω) : E → ℝ := TauCeti.PDE.extendZero (closure Ω) f

theorem extendZero_of_mem_closure (f : DirichletC0Space Ω) {x : E} (hx : x ∈ closure Ω) :
    f.extendZero x = f ⟨x, hx⟩ := TauCeti.PDE.extendZero_of_mem f hx

theorem extendZero_of_notMem_closure (f : DirichletC0Space Ω) {x : E} (hx : x ∉ closure Ω) :
    f.extendZero x = 0 := TauCeti.PDE.extendZero_of_notMem f hx

theorem extendZero_of_notMem_interior (f : DirichletC0Space Ω) {x : E} (hx : x ∉ interior Ω) :
    f.extendZero x = 0 := by
  by_cases hcl : x ∈ closure Ω
  · rw [f.extendZero_of_mem_closure hcl]; exact f.eq_zero_of_mem_frontier ⟨hcl, hx⟩
  · exact f.extendZero_of_notMem_closure hcl

/-- The zero extension of `f ∈ DirichletC0Space Ω` is globally continuous on `E`. -/
theorem continuous_extendZero (f : DirichletC0Space Ω) : Continuous f.extendZero := by
  have huniv : closure Ω ∪ (interior Ω)ᶜ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact (em (x ∈ interior Ω)).imp (fun h ↦ subset_closure (interior_subset h)) id
  rw [← continuousOn_univ, ← huniv]
  refine ContinuousOn.union_of_isClosed ?_
    (continuousOn_const.congr fun _ hx ↦ f.extendZero_of_notMem_interior hx)
    isClosed_closure isOpen_interior.isClosed_compl
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.toBoundedContinuousFunction.continuous.congr fun x ↦
    (f.extendZero_of_mem_closure x.property).symm

theorem abs_extendZero_le (f : DirichletC0Space Ω) (x : E) : |f.extendZero x| ≤ ‖f‖ := by
  by_cases hx : x ∈ closure Ω
  · rw [f.extendZero_of_mem_closure hx]; exact f.abs_apply_le ⟨x, hx⟩
  · rw [f.extendZero_of_notMem_closure hx, abs_zero]; exact norm_nonneg f

end DirichletC0Space
end DirichletC0Space

section TestFunctionDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical embedding of smooth compactly supported test functions `𝓓(Ω, ℝ)` into
`DirichletC0Space Ω`. -/
def ofTestFunctionC0 (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] DirichletC0Space (Ω : Set E) where
  toFun φ :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : closure (Ω : Set E) ↦ (φ : E → ℝ) x.val)
      (φ.contDiff.continuous.comp continuous_subtypeVal)
      (φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous).choose
      fun x ↦ (φ.hasCompactSupport.exists_bound_of_continuous
        φ.contDiff.continuous).choose_spec x.val,
      fun _ hx ↦ φ.zero_on_compl fun hxΩ ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸ hxΩ)⟩
  map_add' _ _ := DirichletC0Space.ext fun _ ↦ rfl
  map_smul' _ _ := DirichletC0Space.ext fun _ ↦ rfl

@[simp, grind =]
theorem ofTestFunctionC0_apply (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) (x : closure (Ω : Set E)) :
    ofTestFunctionC0 Ω φ x = φ x.val := by rfl

@[simp] theorem extendZero_ofTestFunctionC0 (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) :
    (ofTestFunctionC0 Ω φ).extendZero = (φ : E → ℝ) := by
  ext x; by_cases hx : x ∈ closure (Ω : Set E)
  · rw [(ofTestFunctionC0 Ω φ).extendZero_of_mem_closure hx, ofTestFunctionC0_apply]
  · rw [(ofTestFunctionC0 Ω φ).extendZero_of_notMem_closure hx]
    exact (φ.zero_on_compl fun hxΩ ↦ hx (subset_closure hxΩ)).symm

variable [FiniteDimensional ℝ E]

/-- Positive non-vacuity witness: `DirichletC0Space Ω` is nontrivial whenever `Ω` is open and
nonempty. -/
theorem nontrivial_dirichletC0Space {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    Nontrivial (DirichletC0Space Ω) := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : DirichletC0Space Ω :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x : closure Ω ↦ b x.val)
      (b.continuous.comp continuous_subtypeVal) 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one,
      fun x hx ↦ b.zero_of_le_dist (not_lt.mp fun hlt ↦
        hx.2 (hΩ.interior_eq.symm ▸ hball (Metric.mem_ball.mpr hlt)))⟩
  refine ⟨⟨f, 0, fun h ↦ one_ne_zero (α := ℝ) ?_⟩⟩
  have h1 : b x₀ = 0 := congrArg (fun g : DirichletC0Space Ω ↦ g ⟨x₀, subset_closure hx₀⟩) h
  rwa [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)] at h1

/-- **Density of test functions in `DirichletC0Space Ω`** for any bounded open set `Ω`. -/
theorem denseRange_ofTestFunctionC0 {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    DenseRange (ofTestFunctionC0 Ω) := by
  rw [Metric.denseRange_iff]; intro f ε hε
  set δ₀ : ℝ := ε / 3 with hδ₀_def; have hδ₀ : 0 < δ₀ := by positivity
  let g : E → ℝ := f.extendZero
  let g_tr : E → ℝ := fun x ↦ max (g x - δ₀) 0 - max (-g x - δ₀) 0
  have hg_cont : Continuous g := f.continuous_extendZero
  have hg_tr_cont : Continuous g_tr :=
    ((hg_cont.sub continuous_const).max continuous_const).sub
      ((hg_cont.neg.sub continuous_const).max continuous_const)
  have hg_tr_approx : ∀ x : E, |g_tr x - g x| ≤ δ₀ := fun x ↦ by
    dsimp only [g_tr]; rcases le_total (g x) (-δ₀) with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_le]; constructor <;> linarith
    · rcases le_total (g x) δ₀ with h2 | h2
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_sub, abs_neg]
        exact abs_le.mpr ⟨h1, h2⟩
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero, abs_le]
        constructor <;> linarith
  let K : Set E := closure (Ω : Set E) ∩ {x : E | δ₀ ≤ |g x|}
  have hK_closed : IsClosed K := isClosed_closure.inter (isClosed_Ici.preimage hg_cont.abs)
  have hK_compact : IsCompact K :=
    hΩ.isCompact_closure.of_isClosed_subset hK_closed inter_subset_left
  have hK_sub : K ⊆ (Ω : Set E) := fun x ⟨hxcl, hgx⟩ ↦ by
    by_contra hxΩ
    have h0 : g x = 0 := by
      dsimp only [g]; rw [f.extendZero_of_mem_closure hxcl]
      exact f.eq_zero_of_mem_frontier ⟨hxcl, by rwa [Ω.isOpen.interior_eq]⟩
    rw [Set.mem_ofPred_eq, h0, abs_zero] at hgx; linarith
  have hsupp : tsupport g_tr ⊆ K := closure_minimal (fun x hx ↦ by
    rw [Function.mem_support] at hx
    have habs : δ₀ < |g x| := by
      by_contra hle; have hle' := abs_le.mp (not_lt.mp hle)
      exact hx (by simp only [g_tr, max_eq_right (show g x - δ₀ ≤ 0 by linarith),
        max_eq_right (show -g x - δ₀ ≤ 0 by linarith), sub_self])
    refine ⟨?_, habs.le⟩
    by_contra hnc; dsimp only [g] at habs
    rw [f.extendZero_of_notMem_closure hnc, abs_zero] at habs; linarith) hK_closed
  obtain ⟨δ, hδ, hKδ⟩ := hK_compact.exists_cthickening_subset_open Ω.isOpen hK_sub
  obtain ⟨φ, -, hφ_dist⟩ := hg_tr_cont.exists_testFunction_dist_le hK_compact hsupp hδ hKδ hδ₀
  refine ⟨φ, ?_⟩; rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖ofTestFunctionC0 Ω φ - f‖ ≤ 2 * δ₀ := by
    rw [DirichletC0Space.norm_le_iff _ (by positivity)]; intro x
    rw [DirichletC0Space.sub_apply, ofTestFunctionC0_apply, ← f.extendZero_of_mem_closure
        x.property]
    have h1 : |(φ : E → ℝ) x.val - g_tr x.val| ≤ δ₀ := by
        simpa only [Real.dist_eq] using hφ_dist x.val
    linarith [abs_sub_le ((φ : E → ℝ) x.val) (g_tr x.val) (g x.val), hg_tr_approx x.val]
  linarith [hδ₀_def]

end TestFunctionDensity

section LpEmbeddings
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any `f ∈ DirichletC0Space Ω` on a bounded set `Ω` belongs to `L^p(Ω)` for every `p`. -/
theorem memLp_extendZero {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞)
    (f : DirichletC0Space Ω) : MemLp f.extendZero p (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact MemLp.of_bound f.continuous_extendZero.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_extendZero_le x)

private theorem norm_Lp_le_of_ae_bound {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    {f : Lp ℝ p (volume.restrict Ω)} {g : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfg : (f : E → ℝ) =ᵐ[volume.restrict Ω] g) (hbdd : ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ M) :
    ‖f‖ ≤ (volume Ω).toReal ^ p.toReal⁻¹ * M := by
  rw [Lp.norm_def, eLpNorm_congr_ae hfg]
  have h1 := eLpNorm_le_of_ae_bound (p := p) (C := M) ((Lp.aestronglyMeasurable f).congr hfg)
    (hbdd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hfin : (volume.restrict Ω Set.univ) ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        hΩ.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM] at h2

/-- Continuous linear embedding `DirichletC0Space Ω →L[ℝ] L^p(Ω)` for any bounded `Ω` and
`1 ≤ p`. -/
def dirichletC0ToLp {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DirichletC0Space Ω →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_extendZero hΩ p f).toLp f.extendZero
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_extendZero hΩ p (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendZero hΩ p f).toLp f.extendZero)
            ((memLp_extendZero hΩ p g).toLp g.extendZero),
          (memLp_extendZero hΩ p f).coeFn_toLp, (memLp_extendZero hΩ p g).coeFn_toLp] with
          x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ closure Ω <;>
          simp [DirichletC0Space.extendZero_of_mem_closure,
            DirichletC0Space.extendZero_of_notMem_closure, hx]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_extendZero hΩ p (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendZero hΩ p f).toLp f.extendZero),
          (memLp_extendZero hΩ p f).coeFn_toLp] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hx : x ∈ closure Ω <;>
          simp [DirichletC0Space.extendZero_of_mem_closure,
            DirichletC0Space.extendZero_of_notMem_closure, hx] }
    ((volume Ω).toReal ^ p.toReal⁻¹)
    fun f ↦ norm_Lp_le_of_ae_bound hΩ (norm_nonneg f) (memLp_extendZero hΩ p f).coeFn_toLp
      (ae_of_all _ f.abs_extendZero_le)

theorem coeFn_dirichletC0ToLp {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : DirichletC0Space Ω) :
    (dirichletC0ToLp hΩ p f : E → ℝ) =ᵐ[volume.restrict Ω] f.extendZero :=
  (memLp_extendZero hΩ p f).coeFn_toLp

/-- Continuous embedding `DirichletC0Space Ω →L[ℝ] L²(Ω)`. -/
def dirichletC0ToL2 {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    DirichletC0Space Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := dirichletC0ToLp hΩ 2

/-- Continuous embedding `DirichletC0Space Ω →L[ℝ] L¹(Ω)`. -/
def dirichletC0ToL1 {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    DirichletC0Space Ω →L[ℝ] Lp ℝ 1 (volume.restrict Ω) := dirichletC0ToLp hΩ 1

theorem coeFn_dirichletC0ToL2 {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (f : DirichletC0Space Ω) :
    (dirichletC0ToL2 hΩ f : E → ℝ) =ᵐ[volume.restrict Ω] f.extendZero :=
  coeFn_dirichletC0ToLp hΩ 2 f

theorem coeFn_dirichletC0ToL1 {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (f : DirichletC0Space Ω) :
    (dirichletC0ToL1 hΩ f : E → ℝ) =ᵐ[volume.restrict Ω] f.extendZero :=
  coeFn_dirichletC0ToLp hΩ 1 f

/-- `dirichletC0ToLp hΩ p` is injective on any bounded open set `Ω`. -/
theorem dirichletC0ToLp_injective {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (dirichletC0ToLp hΩb p) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hae : f.extendZero =ᵐ[volume.restrict Ω] (0 : E → ℝ) :=
    (coeFn_dirichletC0ToLp hΩb p f).symm.trans (hf ▸ Lp.coeFn_zero ℝ p (volume.restrict Ω))
  have heq_cl := (Measure.eqOn_open_of_ae_eq hae hΩo f.continuous_extendZero.continuousOn
    continuousOn_const).closure f.continuous_extendZero continuous_const
  ext x; simpa [f.extendZero_of_mem_closure x.property] using heq_cl x.property

theorem dirichletC0ToL2_injective {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    Function.Injective (dirichletC0ToL2 hΩb) := dirichletC0ToLp_injective hΩo hΩb 2

theorem dirichletC0ToL1_injective {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    Function.Injective (dirichletC0ToL1 hΩb) := dirichletC0ToLp_injective hΩo hΩb 1

/-- The supremum norm in `DirichletC0Space Ω` is controlled by the `L^∞(Ω)` essential supremum
of its `L¹(Ω)` image whenever `Ω` is open and bounded. -/
theorem norm_le_of_eLpNorm_top_dirichletC0ToL1_le {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (f : DirichletC0Space Ω) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm (dirichletC0ToL1 hΩb f : E → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
      ENNReal.ofReal M) : ‖f‖ ≤ M := by
  have hae : ∀ᵐ x ∂volume.restrict Ω, |f.extendZero x| ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := (dirichletC0ToL1 hΩb f : E → ℝ)) (μ := volume.restrict Ω)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h1
    filter_upwards [h1, coeFn_dirichletC0ToL1 hΩb f] with x hx hfx
    rw [← hfx]; have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans h)
    rwa [ENNReal.toReal_ofReal hM, toReal_eNorm, Real.norm_eq_abs] at hto
  have hopen : ∀ x ∈ Ω, |f.extendZero x| ≤ M := fun x hx ↦ by
    by_contra hlt
    have hU : IsOpen (Ω ∩ {y : E | M < |f.extendZero y|}) :=
      hΩo.inter (isOpen_lt continuous_const f.continuous_extendZero.abs)
    have hpos : 0 < volume.restrict Ω (Ω ∩ {y : E | M < |f.extendZero y|}) := by
      rw [Measure.restrict_apply hU.measurableSet, Set.inter_eq_left.mpr inter_subset_left]
      exact hU.measure_pos volume ⟨x, hx, not_le.mp hlt⟩
    exact hpos.ne' (measure_mono_null (fun _ hy ↦ not_le.mpr hy.2) (ae_iff.mp hae))
  rw [DirichletC0Space.norm_le_iff _ hM]; intro x
  have hmem := closure_mono (show Ω ⊆ {z : E | |f.extendZero z| ≤ M} from hopen) x.property
  rw [(isClosed_le f.continuous_extendZero.abs continuous_const).closure_eq] at hmem
  simpa [f.extendZero_of_mem_closure x.property] using hmem

/-- Continuous embedding `L²(Ω) →L[ℝ] L¹(Ω)` on any bounded set `Ω`. -/
def lpTwoToOne {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 1 (volume.restrict Ω) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  Lp.ofExponentLEL ℝ ℝ one_le_two

theorem coeFn_lpTwoToOne {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    (lpTwoToOne hΩ f : E → ℝ) =ᵐ[volume.restrict Ω] (f : E → ℝ) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  Filter.EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL one_le_two f)

@[simp] theorem lpTwoToOne_dirichletC0ToL2 {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (f : DirichletC0Space Ω) : lpTwoToOne hΩ (dirichletC0ToL2 hΩ f) = dirichletC0ToL1 hΩ f :=
  Lp.ext <| (coeFn_lpTwoToOne hΩ _).trans
    ((coeFn_dirichletC0ToL2 hΩ f).trans (coeFn_dirichletC0ToL1 hΩ f).symm)

/-- The image of `DirichletC0Space Ω` is dense in `L²(Ω)` for any bounded open set `Ω`. -/
theorem denseRange_dirichletC0ToL2 {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    DenseRange (dirichletC0ToL2 hΩ) := by
  have hsub : Set.range (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ⊆
      closure (Set.range (dirichletC0ToL2 hΩ)) := by
    rintro _ ⟨w, rfl⟩
    have hclosed : IsClosed {u : W1p volume Ω 2 |
        W1p.value u ∈ closure (Set.range (dirichletC0ToL2 hΩ))} :=
      isClosed_closure.preimage (W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous
    simpa only [Set.mem_ofPred_eq, W1p0.valueL_apply] using
      w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ subset_closure ⟨ofTestFunctionC0 Ω φ,
        Lp.ext <| (coeFn_dirichletC0ToL2 hΩ _).trans <| by
          rw [extendZero_ofTestFunctionC0]
          exact (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).symm⟩) w.property
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]; intro f
  exact (closure_mono hsub).trans_eq isClosed_closure.closure_eq
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω) f)

/-- The image of `DirichletC0Space Ω` is dense in `L¹(Ω)` for any bounded open set `Ω`. -/
theorem denseRange_dirichletC0ToL1 {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    DenseRange (dirichletC0ToL1 hΩ) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]; intro f
  have hsub : {g : Lp ℝ 1 (volume.restrict (Ω : Set E)) |
      MemLp (g : E → ℝ) 2 (volume.restrict (Ω : Set E))} ⊆
      closure (Set.range (dirichletC0ToL1 hΩ)) := by
    intro g hg2
    rw [← Lp.ext ((coeFn_lpTwoToOne hΩ (hg2.toLp g)).trans hg2.coeFn_toLp)]
    refine closure_mono ?_ (image_closure_subset_closure_image (lpTwoToOne hΩ).continuous
      ⟨_, (denseRange_dirichletC0ToL2 hΩ) (hg2.toLp g), rfl⟩)
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, (lpTwoToOne_dirichletC0ToL2 hΩ u).symm⟩
  exact (closure_mono hsub).trans_eq isClosed_closure.closure_eq
    (Lp.dense_setOf_memLp (E := ℝ) (p := 1) (μ := volume.restrict (Ω : Set E))
      ENNReal.one_ne_top 2 f)

private theorem inner_gradient_eq_neg_inner_laplacian_of_contDiffOn {Ω : Opens E}
    {u : E → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω) {uW : W1p volume Ω 2}
    (hu_grad : W1p.gradient uW =ᵐ[volume.restrict (Ω : Set E)] ∇ u)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : (f : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Δ u) (v : W1p0 volume Ω 2) :
    ⟪W1p.gradient uW, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      -⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  have hweak := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
    (hu_cd.of_le one_le_two)
  have hclosed : IsClosed {w : W1p volume Ω 2 |
      ⟪W1p.gradient uW, W1p.gradient w⟫_ℝ = -⟪f, W1p.value w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner W1p.gradient.continuous)
      (continuous_const.inner W1p.value.continuous).neg
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) v.property
  · simpa only [Set.mem_ofPred_eq] using hmem
  · simp only [Set.mem_ofPred_eq, L2.inner_def]
    have hL : ∫ x in (Ω : Set E), ⟪W1p.gradient uW x,
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
        ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ := by
      rw [integral_congr_ae (by
          filter_upwards [hu_grad,
            W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) ψ ▸
              gradientTestFunctionLp_apply_ae 2 ψ] with x h1 h2
          rw [h1, h2, real_inner_comm]), ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hx]
      · have hev : (ψ : _ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (ψ.tsupport_subset h)
        simp [Set.indicator_of_notMem hx, gradient, hev.fderiv_eq, fderiv_const_apply]
    have hR : ∫ x in (Ω : Set E),
        ⟪f x, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
        ∫ x, (ψ : _ → ℝ) x * Δ u x := by
      rw [integral_congr_ae (by
          filter_upwards [hf, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with
            x h1 h2
          rw [RCLike.inner_apply, conj_trivial, h1, h2]),
        ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, ψ.zero_on_compl hx]
    have h3 := hweak.integral_laplacian_smul_eq_neg_integral_inner ψ
    have h4 := hu_cd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    rw [hL, hR]; simp only [smul_eq_mul] at h3 h4; linarith

end LpEmbeddings

/-! ### Section 2: Classical $C^{2,\alpha}$ resolvent and `dirichletSemigroupC0` -/

section ClassicalResolventAndC0Semigroup

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Classical elliptic maximum principle for `λ u - Δ u = h` on a bounded open set `Ω` with
homogeneous Dirichlet boundary condition `u = 0` on `frontier Ω`. -/
private theorem abs_le_of_mul_sub_laplacian_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {u h : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_bdy : ∀ z ∈ frontier Ω, u z = 0)
    (hpde : ∀ x ∈ Ω, lam * u x - Δ u x = h x) (hM_bdd : ∀ x ∈ Ω, |h x| ≤ M) :
    ∀ x ∈ closure Ω, |u x| ≤ lam⁻¹ * M := by
  have hupper : ∀ {v g : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn v (closure Ω) →
      ContDiffOn ℝ 2 v Ω → (∀ z ∈ frontier Ω, v z = 0) → (∀ x ∈ Ω, lam * v x - Δ v x = g x) →
      (∀ x ∈ Ω, g x ≤ M) → ∀ x ∈ closure Ω, v x ≤ lam⁻¹ * M := by
    intro v g hv_cont hv_cd hv_bdy hvpde hg_le x hx
    obtain ⟨x₀, hx₀, hmax⟩ := hΩb.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ hv_cont
    refine (hmax hx).trans ?_
    by_cases hfr : x₀ ∈ frontier Ω
    · rw [hv_bdy x₀ hfr]; positivity
    · have hx₀Ω : x₀ ∈ Ω := interior_subset (by by_contra hni; exact hfr ⟨hx₀, hni⟩)
      have hΔ : Δ v x₀ ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax (hv_cd.contDiffAt (hΩo.mem_nhds hx₀Ω))
          (hmax.isLocalMax (Filter.mem_of_superset (hΩo.mem_nhds hx₀Ω) subset_closure))
      rw [inv_mul_eq_div, le_div_iff₀' hlam]; linarith [hvpde x₀ hx₀Ω, hg_le x₀ hx₀Ω]
  intro x hx; rw [abs_le]
  refine ⟨?_, hupper hu_cont hu_cd hu_bdy hpde
    (fun y hy ↦ (le_abs_self _).trans (hM_bdd y hy)) x hx⟩
  have hneg := hupper (v := -u) (g := -h) hu_cont.neg hu_cd.neg (fun z hz ↦ by simp [hu_bdy z hz])
    (fun y hy ↦ by
      have hΔn : Δ (-u) y = -Δ u y := by rw [InnerProductSpace.laplacian_neg]; rfl
      simp only [Pi.neg_apply, hΔn]; linarith [hpde y hy])
    (fun y hy ↦ by simp only [Pi.neg_apply]; exact (neg_le_abs _).trans (hM_bdd y hy)) x hx
  simp only [Pi.neg_apply] at hneg; linarith

private theorem nonDivergenceOp_one_zero_neg_const (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ -lam) u x =
      Δ u x - lam * u x := by
  have h0 := nonDivergenceOp_one_zero_zero_eq_laplacian u x
  rw [nonDivergenceOp_apply] at h0 ⊢
  simp only [Pi.zero_apply, map_zero, add_zero, zero_mul] at h0 ⊢; rw [h0]; ring

private theorem uniformlyEllipticOn_one (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    UniformlyEllipticOn Ω (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 1 1 :=
  UniformlyEllipticOn.of_bounds one_pos le_rfl
    (fun _ _ ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, one_mul, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]; simp)
    (fun _ _ η ξ ↦ by
      rw [Matrix.one_mulVec, one_mul]
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η ξ)

private theorem exists_classical_dirichlet_resolvent_testFunction
    (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) {lam : ℝ} (hlam : 0 < lam)
    (φ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    ∃ u : DirichletC0Space Ω,
      dirichletC0ToL2 hΩ.isBounded u =
        dirichletResolventL2 ⟨Ω, hΩ.isOpen⟩ hlam
          (dirichletC0ToL2 hΩ.isBounded (ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ)) ∧
      ‖u‖ ≤ lam⁻¹ * ‖ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ‖ := by
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hφ_cd1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨Lφ, hLφ⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hφ_cd1.continuous_fderiv one_ne_zero)
  have hφ_lip : LipschitzWith (max Lφ 0).toNNReal (-(φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    lipschitzWith_of_nnNorm_fderiv_le hφ_cd1.neg.differentiable_one fun x ↦ by
      rw [fderiv_neg, nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hLφ x).trans (le_max_left _ _)
  obtain ⟨D, hD⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set K_hol : ℝ≥0 := (max Lφ 0).toNNReal * (max (2 * D) 0).toNNReal ^ ((1 : ℝ≥0) - α : ℝ)
  have hφ_hol : HolderOnWith K_hol α (-(φ : EuclideanSpace ℝ (Fin n) → ℝ)) Ω :=
    (hφ_lip.lipschitzOnWith (s := Ω)).holderOnWith.of_le (D := (max (2 * D) 0).toNNReal)
      (fun x hx y hy ↦ by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal (((dist_triangle x 0 y).trans ?_).trans
          ((le_max_left _ _).trans (Real.le_coe_toNNReal _)))
        rw [dist_comm 0 y]; linarith [mem_closedBall.mp (hD hx), mem_closedBall.mp (hD hy)]) hα1.le
  set Mf : ℝ := max ‖ofTestFunctionC0 Ωo φ‖ (K_hol : ℝ)
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (le_max_left _ _)
  set M_coeff : ℝ := max 1 lam
  have hM_coeff : 0 ≤ M_coeff := zero_le_one.trans (le_max_left _ _)
  obtain ⟨u, hu_cont, hu_cd, ⟨M_u, hu_bdd⟩, -, hu_pde, hu_bdy⟩ :=
    schauder_boundary_dirichlet_exists_aux hn hα hα1 hΩ (b := 0) (φ := fun _ ↦ (0 : ℝ))
      (uniformlyEllipticOn_one Ω) hM_coeff hMf_nn le_rfl
      (fun i j ↦ ⟨fun _ _ ↦ by by_cases hij : i = j <;>
        simp [hij, Matrix.one_apply, M_coeff, hM_coeff], fun _ _ _ _ ↦ by simp⟩)
      ⟨fun _ _ ↦ by simpa using hM_coeff, fun _ _ _ _ ↦ by simp⟩
      ⟨fun _ _ ↦ by rw [abs_neg, abs_of_pos hlam]; exact le_max_right _ _, fun _ _ _ _ ↦ by simp⟩
      (fun _ _ ↦ by linarith)
      ⟨fun x hx ↦ by
        simp only [Pi.neg_apply, abs_neg]
        exact ((ofTestFunctionC0 Ωo φ).abs_apply_le ⟨x, subset_closure hx⟩).trans (le_max_left _ _),
        fun x hx y hy ↦ (hφ_hol x hx y hy).trans (by
          gcongr; rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMf_nn]; exact le_max_right _ _)⟩
      continuousOn_const contDiffOn_const
      (fun _ _ ↦ ⟨by simp, by simp [fderiv_const_apply],
        by simp [iteratedFDeriv_const_of_ne two_ne_zero]⟩)
      (fun _ _ _ _ ↦ by simp [iteratedFDeriv_const_of_ne two_ne_zero])
  have hpde : ∀ x ∈ Ω, lam * u x - Δ u x = φ x := fun x hx ↦ by
    have h1 := hu_pde x hx; rw [nonDivergenceOp_one_zero_neg_const] at h1
    simp only [Pi.neg_apply] at h1; linarith
  let u_c0 : DirichletC0Space Ω :=
    DirichletC0Space.ofContinuousOn hΩ.isCompact_closure hu_cont hu_bdy
  have hu_memLp : MemLp u 2 (volume.restrict Ω) :=
    MemLp.of_bound ((hu_cont.mono subset_closure).aestronglyMeasurable hΩ.isOpen.measurableSet) M_u
      ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr
        (ae_of_all _ fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hu_bdd x hx).1))
  have hgrad_memLp : MemLp (∇ u) 2 (volume.restrict Ω) :=
    MemLp.of_bound
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
        (hu_cd.continuousOn_fderiv_of_isOpen hΩ.isOpen (by norm_num))).aestronglyMeasurable
        hΩ.isOpen.measurableSet) M_u
      ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ by
        rw [norm_gradient_eq_norm_fderiv]; exact (hu_bdd x hx).2.1))
  let uW : W1p volume Ωo 2 := W1p.mk (hu_memLp.toLp u) (hgrad_memLp.toLp (∇ u))
    (((hasWeakFDerivOn_gradient_of_contDiffOn (hu_cd.of_le one_le_two)).congr_ae
      hu_memLp.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_memLp.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]))
  have huW_val : W1p.value uW =ᵐ[volume.restrict Ω] u := by
    rw [show W1p.value uW = hu_memLp.toLp u from W1p.value_mk _ _ _]
    exact hu_memLp.coeFn_toLp
  have huW_grad : W1p.gradient uW =ᵐ[volume.restrict Ω] ∇ u := by
    rw [show W1p.gradient uW = hgrad_memLp.toLp (∇ u) from W1p.gradient_mk _ _ _]
    exact hgrad_memLp.coeFn_toLp
  let uW0 : W1p0 volume Ωo 2 :=
    ⟨uW, W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hΩ.isBounded
      hu_cont hu_bdy huW_val⟩
  have hΔ_ae : ((lam • W1p.value uW - dirichletC0ToL2 hΩ.isBounded (ofTestFunctionC0 Ωo φ) :
      Lp ℝ 2 (volume.restrict Ω)) : _ → ℝ) =ᵐ[volume.restrict Ω] Δ u := by
    filter_upwards [Lp.coeFn_sub (lam • W1p.value uW) _, Lp.coeFn_smul lam (W1p.value uW), huW_val,
      coeFn_dirichletC0ToL2 hΩ.isBounded (ofTestFunctionC0 Ωo φ),
      ae_restrict_mem hΩ.isOpen.measurableSet] with x hsub hsm hval hφ hx
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hval, hφ, extendZero_ofTestFunctionC0]
    linarith [hpde x hx]
  have hsol : uW0 = dirichletResolventW1p0 Ωo hlam
      (dirichletC0ToL2 hΩ.isBounded (ofTestFunctionC0 Ωo φ)) :=
    eq_dirichletResolventW1p0 Ωo hlam fun v ↦ by
      rw [dirichletForm_apply,
        inner_gradient_eq_neg_inner_laplacian_of_contDiffOn hu_cd huW_grad hΔ_ae v,
        inner_sub_left, real_inner_smul_left]; ring
  refine ⟨u_c0, ?_, ?_⟩
  · rw [dirichletResolventL2_apply, ← hsol]
    refine Lp.ext ?_
    filter_upwards [coeFn_dirichletC0ToL2 hΩ.isBounded u_c0, huW_val,
      ae_restrict_mem hΩ.isOpen.measurableSet] with x h1 h2 hx
    rw [h1, u_c0.extendZero_of_mem_closure (subset_closure hx)]
    exact h2.symm
  · rw [DirichletC0Space.norm_le_iff _ (by positivity)]; intro x
    exact abs_le_of_mul_sub_laplacian_eq hΩ.isOpen hΩ.isBounded hlam (norm_nonneg _)
      hu_cont hu_cd hu_bdy hpde
      (fun y hy ↦ (ofTestFunctionC0 Ωo φ).abs_apply_le ⟨y, subset_closure hy⟩) x.val x.property

private def classicalResolventTestL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {lam : ℝ} (hlam : 0 < lam) : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ) →ₗ[ℝ] DirichletC0Space Ω where
  toFun φ := (exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam φ).choose
  map_add' φ ψ := dirichletC0ToL2_injective hΩ.isOpen hΩ.isBounded <| by
    rw [(exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam (φ + ψ)).choose_spec.1,
      map_add, map_add, map_add, map_add,
      (exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam φ).choose_spec.1,
      (exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam ψ).choose_spec.1]
  map_smul' c φ := dirichletC0ToL2_injective hΩ.isOpen hΩ.isBounded <| by
    rw [(exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam (c • φ)).choose_spec.1,
      map_smul, map_smul, map_smul, map_smul,
      (exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam φ).choose_spec.1,
      RingHom.id_apply]

private theorem norm_classicalResolventTestL_le (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    ‖classicalResolventTestL hα hα1 hΩ hlam φ‖ ≤
      lam⁻¹ * ‖ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ‖ :=
  (exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam φ).choose_spec.2

private theorem dirichletC0ToL2_classicalResolventTestL (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    dirichletC0ToL2 hΩ.isBounded (classicalResolventTestL hα hα1 hΩ hlam φ) =
      dirichletResolventL2 ⟨Ω, hΩ.isOpen⟩ hlam
        (dirichletC0ToL2 hΩ.isBounded (ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ)) :=
  (exists_classical_dirichlet_resolvent_testFunction hα hα1 hΩ hlam φ).choose_spec.1

/-- **The Dirichlet resolvent on `DirichletC0Space Ω`** for a bounded $C^{2,\alpha}$ domain `Ω`
and `λ > 0`. -/
def dirichletResolventC0 (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {lam : ℝ} (hlam : 0 < lam) : DirichletC0Space Ω →L[ℝ] DirichletC0Space Ω :=
  (classicalResolventTestL hα hα1 hΩ hlam).extendOfNorm (ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩)

theorem opNorm_dirichletResolventC0_le (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {lam : ℝ} (hlam : 0 < lam) : ‖dirichletResolventC0 hα hα1 hΩ hlam‖ ≤ lam⁻¹ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_ofTestFunctionC0 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded)
    (inv_nonneg.mpr hlam.le) (norm_classicalResolventTestL_le hα hα1 hΩ hlam)

theorem norm_dirichletResolventC0_le (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {lam : ℝ} (hlam : 0 < lam) (f : DirichletC0Space Ω) :
    ‖dirichletResolventC0 hα hα1 hΩ hlam f‖ ≤ lam⁻¹ * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le
    (denseRange_ofTestFunctionC0 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded) lam⁻¹
    (norm_classicalResolventTestL_le hα hα1 hΩ hlam) f

/-- Compatibility of `dirichletResolventC0` with `dirichletResolventL2`. -/
theorem dirichletC0ToL2_dirichletResolventC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {lam : ℝ} (hlam : 0 < lam) (f : DirichletC0Space Ω) :
    dirichletC0ToL2 hΩ.isBounded (dirichletResolventC0 hα hα1 hΩ hlam f) =
      dirichletResolventL2 ⟨Ω, hΩ.isOpen⟩ hlam (dirichletC0ToL2 hΩ.isBounded f) := by
  refine (denseRange_ofTestFunctionC0 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded).induction_on f
    (isClosed_eq ((dirichletC0ToL2 hΩ.isBounded).continuous.comp
      (dirichletResolventC0 hα hα1 hΩ hlam).continuous)
      ((dirichletResolventL2 ⟨Ω, hΩ.isOpen⟩ hlam).continuous.comp
        (dirichletC0ToL2 hΩ.isBounded).continuous)) fun φ ↦ ?_
  rw [dirichletResolventC0,
    LinearMap.extendOfNorm_eq (denseRange_ofTestFunctionC0 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded)
      ⟨lam⁻¹, norm_classicalResolventTestL_le hα hα1 hΩ hlam⟩ φ]
  exact dirichletC0ToL2_classicalResolventTestL hα hα1 hΩ hlam φ

theorem dirichletResolventC0_injective (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {lam : ℝ} (hlam : 0 < lam) : Function.Injective (dirichletResolventC0 hα hα1 hΩ hlam) :=
  fun f g hfg ↦ dirichletC0ToL2_injective hΩ.isOpen hΩ.isBounded <|
    dirichletResolventL2_injective ⟨Ω, hΩ.isOpen⟩ hlam <| by
      rw [← dirichletC0ToL2_dirichletResolventC0 hα hα1 hΩ hlam f,
        ← dirichletC0ToL2_dirichletResolventC0 hα hα1 hΩ hlam g, hfg]

theorem dirichletResolventC0_sub_dirichletResolventC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    dirichletResolventC0 hα hα1 hΩ hlam - dirichletResolventC0 hα hα1 hΩ hmu =
      (mu - lam) • ((dirichletResolventC0 hα hα1 hΩ hlam).comp
        (dirichletResolventC0 hα hα1 hΩ hmu)) := by
  ext f : 1; apply dirichletC0ToL2_injective hΩ.isOpen hΩ.isBounded
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    dirichletC0ToL2_dirichletResolventC0]
  simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] using
    congrArg (fun T ↦ T (dirichletC0ToL2 hΩ.isBounded f))
      (dirichletResolventL2_sub_dirichletResolventL2 ⟨Ω, hΩ.isOpen⟩ hlam hmu)

/-- For every test function `φ ∈ 𝓓(Ω, ℝ)` and `λ > 0`, `R_{C₀}(λ) (λ φ - Δ φ) = φ`. -/
theorem dirichletResolventC0_smul_sub_laplacian (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    dirichletResolventC0 hα hα1 hΩ hlam
      (lam • ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ -
        ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩
          (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ)) =
      ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ := by
  let Ωo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  apply dirichletC0ToL2_injective hΩ.isOpen hΩ.isBounded; rw [dirichletC0ToL2_dirichletResolventC0]
  let φW : W1p0 volume Ωo 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ωo 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hφ_val : W1p.value (φW : W1p volume Ωo 2) =
      dirichletC0ToL2 hΩ.isBounded (ofTestFunctionC0 Ωo φ) := Lp.ext <|
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).trans
      ((coeFn_dirichletC0ToL2 hΩ.isBounded _).trans
        (ae_of_all _ fun _ ↦ congrFun (extendZero_ofTestFunctionC0 Ωo φ) _)).symm
  have hφ_grad : W1p.gradient (φW : W1p volume Ωo 2) =ᵐ[volume.restrict Ω] ∇ (φ : _ → ℝ) :=
    W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ωo) (p := 2) φ ▸
      gradientTestFunctionLp_apply_ae 2 φ
  have hΔ_ae : (dirichletC0ToL2 hΩ.isBounded
      (ofTestFunctionC0 Ωo (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ)) :
      _ → ℝ) =ᵐ[volume.restrict Ω] Δ (φ : _ → ℝ) :=
    (coeFn_dirichletC0ToL2 hΩ.isBounded _).trans
      (ae_of_all _ fun _ ↦ by
        rw [extendZero_ofTestFunctionC0, TestFunction.laplacianCLM_apply])
  have hsol : φW = dirichletResolventW1p0 Ωo hlam
      (dirichletC0ToL2 hΩ.isBounded
        (lam • ofTestFunctionC0 Ωo φ -
          ofTestFunctionC0 Ωo (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ))) :=
    eq_dirichletResolventW1p0 Ωo hlam fun v ↦ by
      rw [dirichletForm_apply,
        inner_gradient_eq_neg_inner_laplacian_of_contDiffOn
          (φ.contDiff.of_le (by simp)).contDiffOn hφ_grad hΔ_ae v,
        map_sub, map_smul, inner_sub_left, real_inner_smul_left, hφ_val]; ring
  rw [dirichletResolventL2_apply, ← hsol, hφ_val]

/-- **The Dirichlet Laplacian generator on `DirichletC0Space Ω`** for a bounded $C^{2,\alpha}$
domain `Ω`. -/
def dirichletLaplacianC0 (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    DirichletC0Space Ω →ₗ.[ℝ] DirichletC0Space Ω where
  domain := LinearMap.range (dirichletResolventC0 hα hα1 hΩ one_pos).toLinearMap
  toFun :=
    { toFun := fun u ↦ (u : DirichletC0Space Ω) - Classical.choose u.property
      map_add' := fun u v ↦ by
        have hch : Classical.choose (u + v).property =
            Classical.choose u.property + Classical.choose v.property :=
          dirichletResolventC0_injective hα hα1 hΩ one_pos <| by
            rw [map_add]; exact (Classical.choose_spec (u + v).property).trans
              (congrArg₂ (· +
                  ·) (Classical.choose_spec u.property).symm
                      (Classical.choose_spec v.property).symm)
        rw [hch, Submodule.coe_add]; abel
      map_smul' := fun c u ↦ by
        have hch : Classical.choose (c • u).property = c • Classical.choose u.property :=
          dirichletResolventC0_injective hα hα1 hΩ one_pos <| by
            rw [map_smul]; exact (Classical.choose_spec (c • u).property).trans
              (congrArg (c • ·) (Classical.choose_spec u.property).symm)
        rw [hch, Submodule.coe_smul, RingHom.id_apply, smul_sub] }

theorem dirichletLaplacianC0_domain_def (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    (dirichletLaplacianC0 hα hα1 hΩ).domain =
      LinearMap.range (dirichletResolventC0 hα hα1 hΩ one_pos).toLinearMap := by rfl

theorem dirichletResolventC0_mem_domain (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (g : DirichletC0Space Ω) :
    dirichletResolventC0 hα hα1 hΩ one_pos g ∈ (dirichletLaplacianC0 hα hα1 hΩ).domain := ⟨g, rfl⟩

theorem dirichletLaplacianC0_apply_resolvent_one (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (g : DirichletC0Space Ω) :
    dirichletLaplacianC0 hα hα1 hΩ
        ⟨dirichletResolventC0 hα hα1 hΩ one_pos g, dirichletResolventC0_mem_domain hα hα1 hΩ g⟩ =
      dirichletResolventC0 hα hα1 hΩ one_pos g - g := by
  have hg : dirichletResolventC0 hα hα1 hΩ one_pos g ∈
      LinearMap.range (dirichletResolventC0 hα hα1 hΩ one_pos).toLinearMap := ⟨g, rfl⟩
  change dirichletResolventC0 hα hα1 hΩ one_pos g - Classical.choose hg = _
  rw [dirichletResolventC0_injective hα hα1 hΩ one_pos (Classical.choose_spec hg)]

theorem dense_dirichletLaplacianC0_domain (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) :
    Dense ((dirichletLaplacianC0 hα hα1 hΩ).domain : Set (DirichletC0Space Ω)) := by
  refine (denseRange_ofTestFunctionC0 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded).mono ?_
  rintro _ ⟨φ, rfl⟩
  refine ⟨ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩ φ -
      ofTestFunctionC0 ⟨Ω, hΩ.isOpen⟩
        (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ), ?_⟩
  change dirichletResolventC0 hα hα1 hΩ one_pos _ = _
  simpa only [one_smul] using dirichletResolventC0_smul_sub_laplacian hα hα1 hΩ one_pos φ

/-- `dirichletLaplacianC0 hα hα1 hΩ` is `m`-dissipative on `DirichletC0Space Ω`. -/
theorem isMDissipative_dirichletLaplacianC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) : IsMDissipative (dirichletLaplacianC0 hα hα1 hΩ) := by
  refine IsDissipative.isMDissipative (lambda := 1) ?_ one_pos fun g ↦
    ⟨⟨dirichletResolventC0 hα hα1 hΩ one_pos g, dirichletResolventC0_mem_domain hα hα1 hΩ g⟩, by
      dsimp only; rw [one_smul, dirichletLaplacianC0_apply_resolvent_one, sub_sub_cancel]⟩
  rw [isDissipative_iff]; intro lam hlam ⟨u, hu⟩
  obtain ⟨g, rfl⟩ : ∃ g, dirichletResolventC0 hα hα1 hΩ one_pos g = u := hu
  set R₁ := dirichletResolventC0 hα hα1 hΩ one_pos
  set Rlam := dirichletResolventC0 hα hα1 hΩ hlam
  have hres : Rlam (lam • R₁ g - (R₁ g - g)) = R₁ g := by
    have hid := congrArg (fun T ↦ T g)
      (dirichletResolventC0_sub_dirichletResolventC0 hα hα1 hΩ hlam one_pos)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
    rw [show lam • R₁ g - (R₁ g - g) = (lam - 1) • R₁ g + g by rw [sub_smul, one_smul]; abel,
      map_add, map_smul, show (lam - 1) • Rlam (R₁ g) = -((1 - lam) • Rlam (R₁ g)) by
        rw [← neg_smul, neg_sub], ← hid]; abel
  rw [show dirichletLaplacianC0 hα hα1 hΩ
      ⟨R₁ g, dirichletResolventC0_mem_domain hα hα1 hΩ g⟩ = R₁ g - g from
    dirichletLaplacianC0_apply_resolvent_one hα hα1 hΩ g]
  have hnorm := norm_dirichletResolventC0_le hα hα1 hΩ hlam (lam • R₁ g - (R₁ g - g))
  rwa [hres, inv_mul_eq_div, le_div_iff₀' hlam] at hnorm

theorem resolvent_eq_dirichletResolventC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent (dirichletLaplacianC0 hα hα1 hΩ) lam =
      dirichletResolventC0 hα hα1 hΩ hlam := by
  have hm := isMDissipative_dirichletLaplacianC0 hα hα1 hΩ
  ext f : 1; set R₁ := dirichletResolventC0 hα hα1 hΩ one_pos
  set Rlam := dirichletResolventC0 hα hα1 hΩ hlam
  have hid := congrArg (fun T ↦ T f)
    (dirichletResolventC0_sub_dirichletResolventC0 hα hα1 hΩ one_pos hlam)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_eq_iff_eq_add] at hid
  have hrep : Rlam f = R₁ (f + (1 - lam) • Rlam f) := by
    rw [map_add, map_smul, show (1 - lam) • R₁ (Rlam f) = -((lam - 1) • R₁ (Rlam f)) by
      rw [← neg_smul, neg_sub], hid]; abel
  have hmem : Rlam f ∈ (dirichletLaplacianC0 hα hα1 hΩ).domain :=
    ⟨f + (1 - lam) • Rlam f, hrep.symm⟩
  have hact : dirichletLaplacianC0 hα hα1 hΩ ⟨Rlam f, hmem⟩ = lam • Rlam f - f := by
    have heq_sub : (⟨Rlam f, hmem⟩ : (dirichletLaplacianC0 hα hα1 hΩ).domain) =
        ⟨R₁ (f + (1 - lam) • Rlam f), dirichletResolventC0_mem_domain hα hα1 hΩ _⟩ :=
      Subtype.ext hrep
    rw [heq_sub, dirichletLaplacianC0_apply_resolvent_one, ← hrep, sub_smul, one_smul]; abel
  have hinv :=
    LinearPMap.resolvent_smul_sub_apply (hm.mem_continuousResolventSet hlam) ⟨Rlam f, hmem⟩
  rwa [hact, sub_sub_cancel] at hinv

/-- **The Dirichlet Laplacian contraction semigroup on `DirichletC0Space Ω`** for any bounded
$C^{2,\alpha}$ domain `Ω`, generated by `dirichletLaplacianC0` via Lumer–Phillips. -/
def dirichletSemigroupC0 (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ContractionSemigroup (DirichletC0Space Ω) :=
  (isMDissipative_dirichletLaplacianC0 hα hα1 hΩ).yosidaLimitSemigroup
    (dense_dirichletLaplacianC0_domain hα hα1 hΩ)

/-- Compatibility of `dirichletSemigroupC0` with `dirichletSemigroupL2`. -/
theorem dirichletC0ToL2_dirichletSemigroupC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (t : ℝ≥0) (f : DirichletC0Space Ω) :
    dirichletC0ToL2 hΩ.isBounded (dirichletSemigroupC0 hα hα1 hΩ t f) =
      dirichletSemigroupL2 ⟨Ω, hΩ.isOpen⟩ t (dirichletC0ToL2 hΩ.isBounded f) := by
  let ι := dirichletC0ToL2 hΩ.isBounded
  have hlim1 := (ι.continuous.tendsto _).comp
    ((isMDissipative_dirichletLaplacianC0 hα hα1 hΩ).tendsto_yosidaLimitSemigroup
      (dense_dirichletLaplacianC0_domain hα hα1 hΩ) t f)
  have hlim2 := tendsto_exp_yosidaApproximation_dirichletSemigroupL2 ⟨Ω, hΩ.isOpen⟩ t (ι f)
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set S₀ := lam • LinearPMap.resolvent (dirichletLaplacianC0 hα hα1 hΩ) lam
  set S₂ := lam • LinearPMap.resolvent (dirichletLaplacianL2 ⟨Ω, hΩ.isOpen⟩) lam
  have hstep : ∀ g : DirichletC0Space Ω, ι (S₀ g) = S₂ (ι g) := fun g ↦ by
    simp only [S₀, S₂, smul_apply, map_smul, resolvent_eq_dirichletResolventC0 hα hα1 hΩ hlam,
      resolvent_eq_dirichletResolventL2 ⟨Ω, hΩ.isOpen⟩ hlam]
    exact congrArg (lam • ·) (dirichletC0ToL2_dirichletResolventC0 hα hα1 hΩ hlam g)
  have hpow : ∀ k : ℕ, ι ((S₀ ^ k) f) = (S₂ ^ k) (ι f) := fun k ↦ by
    induction k with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hstep, ih]
  have hsum1 := ι.hasSum (hasSum_exp_yosida (dirichletLaplacianC0 hα hα1 hΩ) lam (t : ℝ) f)
  have hsum2 := hasSum_exp_yosida (dirichletLaplacianL2 ⟨Ω, hΩ.isOpen⟩) lam (t : ℝ) (ι f)
  have hsum1' : HasSum (fun k : ℕ ↦ (Real.exp (-((t : ℝ) * lam)) * ((t : ℝ) * lam) ^ k /
      (k.factorial : ℝ)) • (S₂ ^ k) (ι f))
      (ι (exp ((t : ℝ) • LinearPMap.yosidaApproximation (dirichletLaplacianC0 hα hα1 hΩ) lam) f)) :=
    hsum1.congr_fun fun k ↦ ((map_smul ι _ _).trans (congrArg _ (hpow k))).symm
  exact hsum2.unique hsum1'

/-- Compatibility of `dirichletSemigroupC0` with `dirichletSemigroupL1`. -/
theorem dirichletC0ToL1_dirichletSemigroupC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (t : ℝ≥0) (f : DirichletC0Space Ω) :
    dirichletC0ToL1 hΩ.isBounded (dirichletSemigroupC0 hα hα1 hΩ t f) =
      dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t
        (dirichletC0ToL1 hΩ.isBounded f) := by
  have hf2 : MemLp (dirichletC0ToL1 hΩ.isBounded f : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict Ω) :=
    (memLp_extendZero hΩ.isBounded 2 f).ae_eq (coeFn_dirichletC0ToL1 hΩ.isBounded f).symm
  have h1 := dirichletSemigroupL1_apply_of_memLp_two (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t
    (dirichletC0ToL1 hΩ.isBounded f) hf2
  rw [Lp.ext (hf2.coeFn_toLp.trans ((coeFn_dirichletC0ToL1 hΩ.isBounded f).trans
    (coeFn_dirichletC0ToL2 hΩ.isBounded f).symm)),
    ← dirichletC0ToL2_dirichletSemigroupC0 hα hα1 hΩ t f] at h1
  exact Lp.ext ((coeFn_dirichletC0ToL1 hΩ.isBounded _).trans
    ((coeFn_dirichletC0ToL2 hΩ.isBounded _).symm.trans h1.symm))

end ClassicalResolventAndC0Semigroup

/-! ### Section 3: Instantaneous $L^1(\Omega) \to C_0(\overline{\Omega})$ smoothing and Duhamel
continuity -/

section L1ToC0SmoothingAndDuhamel
variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private theorem norm_dirichletSemigroupC0_le_L1 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (f : DirichletC0Space Ω) :
    ‖dirichletSemigroupC0 hα hα1 hΩ t f‖ ≤
      (4 * π * (t : ℝ)) ^ (-(n : ℝ) / 2) * ‖dirichletC0ToL1 hΩ.isBounded f‖ := by
  have htop := eLpNorm_top_dirichletSemigroupL1_le_one (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded ht
    (dirichletC0ToL1 hΩ.isBounded f)
  rw [← dirichletC0ToL1_dirichletSemigroupC0 hα hα1 hΩ t f, finrank_euclideanSpace_fin] at htop
  exact norm_le_of_eLpNorm_top_dirichletC0ToL1_le hΩ.isOpen hΩ.isBounded _ (by positivity) htop

/-- **Instantaneous $L^1(\Omega) \to C_0(\overline{\Omega})$ smoothing operator** for the
Dirichlet Laplacian semigroup on a bounded $C^{2,\alpha}$ domain `Ω` at time `t > 0`. -/
def dirichletSemigroupL1ToC0 (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) : Lp ℝ 1 (volume.restrict Ω) →L[ℝ] DirichletC0Space Ω :=
  LinearMap.mkContinuous
    ((dirichletSemigroupC0 hα hα1 hΩ t).toLinearMap.extendOfNorm
      (dirichletC0ToL1 hΩ.isBounded).toLinearMap).toLinearMap
    ((4 * π * (t : ℝ)) ^ (-(n : ℝ) / 2))
    (LinearMap.norm_extendOfNorm_apply_le
      (denseRange_dirichletC0ToL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded) _
      (norm_dirichletSemigroupC0_le_L1 hα hα1 hΩ ht))

/-- On `DirichletC0Space Ω`, `dirichletSemigroupL1ToC0` agrees with `dirichletSemigroupC0`. -/
theorem dirichletSemigroupL1ToC0_dirichletC0ToL1 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (f : DirichletC0Space Ω) :
    dirichletSemigroupL1ToC0 hα hα1 hΩ ht (dirichletC0ToL1 hΩ.isBounded f) =
      dirichletSemigroupC0 hα hα1 hΩ t f :=
  LinearMap.extendOfNorm_eq (denseRange_dirichletC0ToL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded)
    ⟨(4 * π * (t : ℝ)) ^ (-(n : ℝ) / 2), norm_dirichletSemigroupC0_le_L1 hα hα1 hΩ ht⟩ f

/-- Ultracontractive operator-norm bound `‖J_t‖_{L¹ → C₀} ≤ (4 π t)^{-n/2}`. -/
theorem opNorm_dirichletSemigroupL1ToC0_le (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ‖dirichletSemigroupL1ToC0 hα hα1 hΩ ht‖ ≤ (4 * π * (t : ℝ)) ^ (-(n : ℝ) / 2) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise ultracontractive bound `‖J_t f‖_{C₀} ≤ (4 π t)^{-n/2} ‖f‖_{L¹}`. -/
theorem norm_dirichletSemigroupL1ToC0_le (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 1 (volume.restrict Ω)) :
    ‖dirichletSemigroupL1ToC0 hα hα1 hΩ ht f‖ ≤ (4 * π * (t : ℝ)) ^ (-(n : ℝ) / 2) * ‖f‖ :=
  ((dirichletSemigroupL1ToC0 hα hα1 hΩ ht).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (opNorm_dirichletSemigroupL1ToC0_le hα hα1 hΩ ht) (norm_nonneg f))

/-- `dirichletSemigroupL1ToC0 hα hα1 hΩ ht f` represents `dirichletSemigroupL1 hΩ.isBounded t f`
in `L¹(Ω)`. -/
theorem dirichletC0ToL1_dirichletSemigroupL1ToC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    (f : Lp ℝ 1 (volume.restrict Ω)) :
    dirichletC0ToL1 hΩ.isBounded (dirichletSemigroupL1ToC0 hα hα1 hΩ ht f) =
      dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t f := by
  refine (denseRange_dirichletC0ToL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded).induction_on f
    (isClosed_eq ((dirichletC0ToL1 hΩ.isBounded).continuous.comp
      (dirichletSemigroupL1ToC0 hα hα1 hΩ ht).continuous)
      (dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t).continuous) fun g ↦ ?_
  rw [dirichletSemigroupL1ToC0_dirichletC0ToL1, dirichletC0ToL1_dirichletSemigroupC0]

/-- `L^∞ → C₀` contraction bound for `dirichletSemigroupL1ToC0`. -/
theorem norm_dirichletSemigroupL1ToC0_le_of_eLpNorm_top (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {f : Lp ℝ 1 (volume.restrict Ω)} {M : ℝ} (hM : 0 ≤ M)
    (hf : eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
      ENNReal.ofReal M) :
    ‖dirichletSemigroupL1ToC0 hα hα1 hΩ ht f‖ ≤ M := by
  refine norm_le_of_eLpNorm_top_dirichletC0ToL1_le hΩ.isOpen hΩ.isBounded _ hM ?_
  rw [dirichletC0ToL1_dirichletSemigroupL1ToC0]
  exact (eLpNorm_top_dirichletSemigroupL1_le_top (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t f).trans hf

/-- Semigroup factorization `J_{t₂} f = T_{C₀}(t₂ - t₁) (J_{t₁} f)` for `0 < t₁ ≤ t₂`. -/
theorem dirichletSemigroupL1ToC0_comp (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {t₁ t₂ : ℝ≥0} (ht₁ : 0 < (t₁ : ℝ)) (ht₂ : 0 < (t₂ : ℝ)) (hle : t₁ ≤ t₂)
    (f : Lp ℝ 1 (volume.restrict Ω)) :
    dirichletSemigroupL1ToC0 hα hα1 hΩ ht₂ f =
      dirichletSemigroupC0 hα hα1 hΩ (t₂ - t₁) (dirichletSemigroupL1ToC0 hα hα1 hΩ ht₁ f) := by
  apply dirichletC0ToL1_injective hΩ.isOpen hΩ.isBounded
  rw [dirichletC0ToL1_dirichletSemigroupC0, dirichletC0ToL1_dirichletSemigroupL1ToC0,
    dirichletC0ToL1_dirichletSemigroupL1ToC0]
  have hadd :=
    (dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded).toStronglyContinuousSemigroup.map_add
      (t₂ - t₁) t₁
  rw [tsub_add_cancel_of_le hle] at hadd; exact congrArg (fun T ↦ T f) hadd

private def dirichletSemigroupL1ToC0Real (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (t : ℝ) (f : Lp ℝ 1 (volume.restrict Ω)) : DirichletC0Space Ω :=
  if ht : 0 < t then dirichletSemigroupL1ToC0 hα hα1 hΩ (t := t.toNNReal) (by simpa using ht) f
  else 0

private theorem dirichletSemigroupL1ToC0Real_of_pos (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ} (ht : 0 < t) (f : Lp ℝ 1 (volume.restrict Ω)) :
    dirichletSemigroupL1ToC0Real hα hα1 hΩ t f =
      dirichletSemigroupL1ToC0 hα hα1 hΩ (t := t.toNNReal) (by simpa using ht) f := by
  simp [dirichletSemigroupL1ToC0Real, ht]

private theorem norm_dirichletSemigroupL1ToC0Real_le_of_le (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {τ t : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t)
    (f : Lp ℝ 1 (volume.restrict Ω)) :
    ‖dirichletSemigroupL1ToC0Real hα hα1 hΩ t f‖ ≤ (4 * π * τ) ^ (-(n : ℝ) / 2) * ‖f‖ := by
  have ht : 0 < t := hτ.trans_le hτt
  rw [dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ ht]
  refine (norm_dirichletSemigroupL1ToC0_le hα hα1 hΩ (by simpa using ht) f).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.coe_toNNReal _ ht.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
    (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)

private theorem norm_dirichletSemigroupL1ToC0Real_le_of_top (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {t : ℝ} {f : Lp ℝ 1 (volume.restrict Ω)} {M : ℝ} (hM : 0 ≤ M)
    (hf : eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
      ENNReal.ofReal M) : ‖dirichletSemigroupL1ToC0Real hα hα1 hΩ t f‖ ≤ M := by
  by_cases ht : 0 < t
  · rw [dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ ht]
    exact norm_dirichletSemigroupL1ToC0_le_of_eLpNorm_top hα hα1 hΩ (by simpa using ht) hM hf
  · simp [dirichletSemigroupL1ToC0Real, ht, hM]

private theorem continuousOn_dirichletSemigroupL1ToC0Real_uncurry (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ContinuousOn (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
      dirichletSemigroupL1ToC0Real hα hα1 hΩ p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, f₀⟩ ⟨ht₀, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  set t₁ : ℝ := t₀ / 2; have ht₁ : 0 < t₁ := half_pos ht₀; have ht₁_lt : t₁ < t₀ := half_lt_self ht₀
  let S₀ := (dirichletSemigroupC0 hα hα1 hΩ).toStronglyContinuousSemigroup
  have hsplit : ∀ p : ℝ × Lp ℝ 1 (volume.restrict Ω), t₁ < p.1 →
      dirichletSemigroupL1ToC0Real hα hα1 hΩ p.1 p.2 =
        dirichletSemigroupL1ToC0Real hα hα1 hΩ p.1 (p.2 - f₀) +
          S₀.realOperator (p.1 - t₁) (dirichletSemigroupL1ToC0Real hα hα1 hΩ t₁ f₀) := fun p hp ↦ by
    have hp0 : 0 < p.1 := ht₁.trans hp
    have hnn : (p.1 - t₁).toNNReal = p.1.toNNReal - t₁.toNNReal := by
      ext; simp [hp.le, hp0.le, ht₁.le]
    have hcomp := dirichletSemigroupL1ToC0_comp hα hα1 hΩ (t₁ := t₁.toNNReal) (t₂ := p.1.toNNReal)
      (by simpa using ht₁) (by simpa using hp0) (Real.toNNReal_le_toNNReal hp.le) f₀
    rw [dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ hp0 p.2,
      dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ hp0 (p.2 - f₀),
      dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ ht₁ f₀, map_sub, S₀.realOperator_def, hnn]
    change _ = _ + dirichletSemigroupC0 hα hα1 hΩ (p.1.toNNReal - t₁.toNNReal) _
    rw [← hcomp]; abel
  have hterm1 : Tendsto (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
      dirichletSemigroupL1ToC0Real hα hα1 hΩ p.1 (p.2 - f₀)) (𝓝 (t₀, f₀)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
        (4 * π * t₁) ^ (-(n : ℝ) / 2) * ‖p.2 - f₀‖) (𝓝 (t₀, f₀)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 * π * t₁) ^ (-(n : ℝ) / 2))).mul
        ((continuous_snd.sub (continuous_const (y := f₀))).norm.continuousAt
          (x := (t₀, f₀))).tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds ht₁_lt] with p (hp : t₁ < p.1)
    exact norm_dirichletSemigroupL1ToC0Real_le_of_le hα hα1 hΩ ht₁ hp.le (p.2 - f₀)
  have hterm2 : ContinuousAt (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
      S₀.realOperator (p.1 - t₁) (dirichletSemigroupL1ToC0Real hα hα1 hΩ t₁ f₀)) (t₀, f₀) :=
    (S₀.continuous_realOperator_apply _).continuousAt.comp
      (continuous_fst.sub continuous_const).continuousAt
  have hsum := hterm1.add hterm2.tendsto; rw [zero_add] at hsum
  have hval := hsplit (t₀, f₀) ht₁_lt
  rw [sub_self, dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ ht₀ 0, map_zero, zero_add] at hval
  change Tendsto (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
    dirichletSemigroupL1ToC0Real hα hα1 hΩ p.1 p.2) (𝓝 (t₀, f₀))
    (𝓝 (dirichletSemigroupL1ToC0Real hα hα1 hΩ t₀ f₀))
  rw [hval]
  exact hsum.congr' (Filter.mem_of_superset
    ((isOpen_Ioi.preimage continuous_fst).mem_nhds ht₁_lt) fun p hp ↦ (hsplit p hp).symm)

/-- Continuity of `t ↦ dirichletSemigroupL1ToC0 hα hα1 hΩ t f` on `(0, ∞)`. -/
theorem continuousOn_dirichletSemigroupL1ToC0 (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (f : Lp ℝ 1 (volume.restrict Ω)) :
    ContinuousOn (fun t : ℝ ↦
      if ht : 0 < t then dirichletSemigroupL1ToC0 hα hα1 hΩ (t := t.toNNReal) (by simpa using ht) f
      else 0) (Set.Ioi 0) :=
  (continuousOn_dirichletSemigroupL1ToC0Real_uncurry hα hα1 hΩ).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, trivial⟩

/-- **$C((0, T]; C_0(\overline{\Omega}))$ regularity of Duhamel integrals.** Given `T : ℝ`,
`u₀ ∈ L¹(Ω)`, and `g ∈ L¹((0, T); L¹(Ω))` essentially bounded on every positive-time strip
`[t₀, T] × Ω` (`0 < t₀ < T`), the mild Duhamel expression admits a representative in
`C((0, T]; DirichletC0Space Ω)`. -/
theorem exists_dirichletC0_duhamel_representative (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ} (u₀ : Lp ℝ 1 (volume.restrict Ω))
    {g : ℝ → Lp ℝ 1 (volume.restrict Ω)} (hg_int : IntegrableOn g (Set.Ioo 0 T) volume)
    (hg_bdd : ∀ t₀ ∈ Set.Ioo 0 T, ∃ M : ℝ, ∀ s ∈ Set.Icc t₀ T,
      eLpNorm (g s : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
        ENNReal.ofReal M) :
    ∃ u_c0 : ℝ → DirichletC0Space Ω,
      ContinuousOn u_c0 (Set.Ioc 0 T) ∧
      ∀ t ∈ Set.Ioc 0 T,
        dirichletC0ToL1 hΩ.isBounded (u_c0 t) =
          dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded t.toNNReal u₀ +
            ∫ s in (0 : ℝ)..t,
              dirichletSemigroupL1 (Ω := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded (t - s).toNNReal (g s) := by
  let J := dirichletSemigroupL1ToC0Real hα hα1 hΩ
  have hJ_at : ∀ {τ : ℝ} {f : Lp ℝ 1 (volume.restrict Ω)}, 0 < τ →
      ContinuousAt (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦ J p.1 p.2) (τ, f) := fun hτ ↦
    (continuousOn_dirichletSemigroupL1ToC0Real_uncurry hα hα1 hΩ).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hτ, trivial⟩)
  have hmeas : ∀ {t a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → t ≤ T →
      AEStronglyMeasurable (fun s ↦ J (t - s) (g s)) (volume.restrict (Set.Ioo a b)) := by
    intro t a b ha hab hbt htT
    have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T :=
      fun _ hs ↦ ⟨ha.trans_lt hs.1, hs.2.trans_le (hbt.trans htT)⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) (s : ℝ) ↦ J (max (t - s) (1 / ((k : ℝ) + 1))) (g s))
      (fun k : ℕ ↦ ?_) ?_
    · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hJk : Continuous (fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
          J (max p.1 (1 / ((k : ℝ) + 1))) p.2) :=
        continuous_iff_continuousAt.mpr fun ⟨τ, f⟩ ↦
          ContinuousAt.comp (f := fun p : ℝ × Lp ℝ 1 (volume.restrict Ω) ↦
            (max p.1 (1 / ((k : ℝ) + 1)), p.2))
            (hJ_at (lt_of_lt_of_le hk (le_max_right _ _)))
            ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousAt
      exact hJk.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id : Continuous (fun s ↦ t - s)).aestronglyMeasurable
          |>.prodMk (hg_int.mono_set hsub).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr (hs.2.trans_le hbt)
      obtain ⟨N, hN⟩ := exists_nat_gt (t - s)⁻¹
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hle : 1 / ((k : ℝ) + 1) ≤ t - s := by
        rw [one_div]; refine inv_le_of_inv_le₀ hts ?_
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
      dsimp only; rw [max_eq_left hle]
  have hint_pos : ∀ {t a b : ℝ}, 0 ≤ a → a ≤ b → b < t → t ≤ T →
      IntervalIntegrable (fun s ↦ J (t - s) (g s)) volume a b := fun {t a b} ha hab hbt htT ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine ((hg_int.mono_set fun _ (hs : _ ∈ Set.Ioo a b) ↦
      ⟨ha.trans_lt hs.1, hs.2.trans (hbt.trans_le htT)⟩
      ).norm.const_mul ((4 * π * (t - b)) ^ (-(n : ℝ) / 2))).mono' (hmeas ha hab hbt.le htT) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact norm_dirichletSemigroupL1ToC0Real_le_of_le hα hα1 hΩ (sub_pos.mpr hbt)
      (by linarith [hs.2]) (g s)
  have hint_tail : ∀ {t a b : ℝ}, a ∈ Set.Ioo 0 T → a ≤ b → b ≤ t → t ≤ T →
      IntervalIntegrable (fun s ↦ J (t - s) (g s)) volume a b := fun {t a b} ha hab hbt htT ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    obtain ⟨M₀, hM₀⟩ := hg_bdd a ha
    refine (integrableOn_const (C := max M₀ 0) (hs := measure_Ioo_lt_top.ne)).mono'
      (hmeas ha.1.le hab hbt htT) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact norm_dirichletSemigroupL1ToC0Real_le_of_top hα hα1 hΩ (le_max_right _ _)
      ((hM₀ s ⟨hs.1.le, hs.2.le.trans (hbt.trans htT)⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hint_full : ∀ {t : ℝ}, t ∈ Set.Ioc 0 T →
      IntervalIntegrable (fun s ↦ J (t - s) (g s)) volume 0 t := fun {t} ht ↦
    (hint_pos le_rfl (half_pos ht.1).le (half_lt_self ht.1) ht.2).trans
      (hint_tail ⟨half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩
        (half_lt_self ht.1).le le_rfl ht.2)
  refine ⟨fun t ↦ J t u₀ + ∫ s in (0 : ℝ)..t, J (t - s) (g s), ?_, ?_⟩
  · refine ((continuousOn_dirichletSemigroupL1ToC0 hα hα1 hΩ u₀).mono
      Set.Ioc_subset_Ioi_self).add ?_
    intro tstar htstar
    set t₂ : ℝ := tstar / 4; set t₁ : ℝ := tstar / 2
    have ht₂ : 0 < t₂ := div_pos htstar.1 (by norm_num)
    have ht₂₁ : t₂ < t₁ := by dsimp [t₂, t₁]; linarith [htstar.1]
    have ht₁s : t₁ < tstar := by dsimp [t₁]; linarith [htstar.1]
    have hD1_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t₂, J (t - s) (g s)) (Set.Icc t₁ T) := by
      intro t ht
      have hdom : IntegrableOn (fun s ↦ (4 * π * (t₁ - t₂)) ^ (-(n : ℝ) / 2) * ‖g s‖)
          (Set.Ioc 0 t₂) volume := by
        rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (hg_int.mono_set fun _ (hs : _ ∈ Set.Ioo 0 t₂) ↦
          ⟨hs.1, hs.2.trans_le (ht₂₁.le.trans (ht.1.trans ht.2))⟩).norm.const_mul _
      have hcont := continuousAt_of_dominated
        (F := fun (r : Set.Icc t₁ T) s ↦ J (r.val - s) (g s))
        (μ := volume.restrict (Set.Ioc 0 t₂)) (x₀ := ⟨t, ht⟩)
        (bound := fun s ↦ (4 * π * (t₁ - t₂)) ^ (-(n : ℝ) / 2) * ‖g s‖)
        (Eventually.of_forall fun r ↦ by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact hmeas le_rfl ht₂.le (ht₂₁.le.trans r.property.1) r.property.2)
        (Eventually.of_forall fun r ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact norm_dirichletSemigroupL1ToC0Real_le_of_le hα hα1 hΩ (sub_pos.mpr ht₂₁)
            (by linarith [r.property.1, hs.2]) (g s))
        hdom
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hf : ContinuousAt (fun r : Set.Icc t₁ T ↦ (r.val - s, g s)) ⟨t, ht⟩ :=
            ((continuous_subtypeVal.sub continuous_const).prodMk continuous_const).continuousAt
          exact (hJ_at (τ := t - s) (f := g s) (by linarith [ht.1, hs.2, ht₂₁])).comp_of_eq hf rfl)
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
      exact hcont.congr (Eventually.of_forall fun _ ↦ (intervalIntegral.integral_of_le ht₂.le).symm)
    obtain ⟨M₀, hM₀⟩ := hg_bdd t₂ ⟨ht₂, ht₂₁.trans (ht₁s.trans_le htstar.2)⟩
    set M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
    have hD2_cont : ContinuousOn (fun t ↦ ∫ s in t₂..t, J (t - s) (g s)) (Set.Icc t₁ T) := by
      let D₂h : ℕ → ℝ → DirichletC0Space Ω := fun k t ↦
        ∫ s in t₂..(t - (t₁ - t₂) / (2 * ((k : ℝ) + 1))), J (t - s) (g s)
      have hh_pos : ∀ k : ℕ, 0 < (t₁ - t₂) / (2 * ((k : ℝ) + 1)) := fun k ↦ by
        have : 0 < t₁ - t₂ := sub_pos.mpr ht₂₁; positivity
      have hh_le : ∀ k : ℕ, (t₁ - t₂) / (2 * ((k : ℝ) + 1)) ≤ (t₁ - t₂) / 2 := fun k ↦
        div_le_div_of_nonneg_left (sub_pos.mpr ht₂₁).le (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hD₂h_cont : ∀ k : ℕ, ContinuousOn (D₂h k) (Set.Icc t₁ T) := fun k ↦ by
        set h : ℝ := (t₁ - t₂) / (2 * ((k : ℝ) + 1)); intro t ht
        have hcont := continuousAt_of_dominated
          (F := fun (r : Set.Icc t₁ T) s ↦ if s ≤ r.val - h then J (r.val - s) (g s) else 0)
          (μ := volume.restrict (Set.Ioc t₂ T)) (x₀ := ⟨t, ht⟩) (bound := fun _ ↦ M)
          (Eventually.of_forall fun r ↦ by
            have hind : (fun s ↦ if s ≤ r.val - h then J (r.val - s) (g s) else 0) =
                (Set.Iic (r.val - h)).indicator (fun s ↦ J (r.val - s) (g s)) := by
              ext s; by_cases hs : s ≤ r.val - h <;> simp [Set.indicator, hs]
            rw [hind, aestronglyMeasurable_indicator_iff measurableSet_Iic,
              Measure.restrict_restrict measurableSet_Iic,
              Set.Iic_inter_Ioc_of_le (c := T) (by linarith [r.property.2, hh_pos k]),
              ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact hmeas ht₂.le (by linarith [r.property.1, hh_le k])
                (by linarith [hh_pos k]) r.property.2)
          (Eventually.of_forall fun r ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            split_ifs
            · exact norm_dirichletSemigroupL1ToC0Real_le_of_top hα hα1 hΩ hM_nn
                ((hM₀ s ⟨hs.1.le, hs.2⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
            · rw [norm_zero]; exact hM_nn)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (by
            have hne : ∀ᵐ s ∂volume.restrict (Set.Ioc t₂ T), s ≠ t - h := ae_iff.mpr (by
              rw [show {a | ¬a ≠ t - h} = {t - h} by ext; simp]
              exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _))
                bot_le)
            filter_upwards [hne] with s hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hf : ContinuousAt (fun r : Set.Icc t₁ T ↦ (r.val - s, g s)) ⟨t, ht⟩ :=
                ((continuous_subtypeVal.sub continuous_const).prodMk continuous_const).continuousAt
              exact ((hJ_at (τ := t - s) (f := g s) (by linarith [hlt, hh_pos k])).comp_of_eq hf
                rfl).congr
                (Filter.mem_of_superset ((isOpen_lt continuous_const
                  (continuous_subtypeVal.sub continuous_const)).mem_nhds hlt)
                  fun r (hr : s < r.val - h) ↦ by simp [le_of_lt hr])
            · exact (continuousAt_const (y := (0 : DirichletC0Space Ω))).congr
                (Filter.mem_of_superset ((isOpen_lt (continuous_subtypeVal.sub continuous_const)
                  continuous_const).mem_nhds hgt)
                  fun r (hr : r.val - h < s) ↦ by simp [not_le.mpr hr]))
        rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
        refine hcont.congr (Eventually.of_forall fun r ↦ ?_)
        change (∫ a in Set.Ioc t₂ T, if a ≤ r.val - h then J (r.val - a) (g a) else 0) =
          ∫ s in t₂..(r.val - h), J (r.val - s) (g s)
        symm
        rw [intervalIntegral.integral_of_le (by linarith [r.property.1, hh_le k]),
          ← Set.Iic_inter_Ioc_of_le (a := r.val - h) (c :=
              T) (by linarith [r.property.2, hh_pos k]),
          ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by
          by_cases hs : s ≤ r.val - h <;> simp [Set.indicator, hs])
      have hunif : TendstoUniformlyOn D₂h (fun t ↦ ∫ s in t₂..t, J (t - s) (g s)) atTop
          (Set.Icc t₁ T) := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (M * (t₁ - t₂) / (2 * ε))
        refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
        set h : ℝ := (t₁ - t₂) / (2 * ((k : ℝ) + 1))
        have hle1 : t₂ ≤ t - h := by linarith [ht.1, hh_le k]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_tail ⟨ht₂, ht₂₁.trans (ht₁s.trans_le htstar.2)⟩ hle1 (by linarith [hh_pos k]) ht.2)
          (hint_tail ⟨ht₂.trans_le hle1, by linarith [hh_pos k, ht.2]⟩
            (by linarith [hh_pos k]) le_rfl ht.2)
        rw [dist_eq_norm, show (∫ s in t₂..t, J (t - s) (g s)) - D₂h k t =
          ∫ s in (t - h)..t, J (t - s) (g s) by dsimp [D₂h]; rw [← hsplit, add_sub_cancel_left]]
        have hnorm_le : ‖∫ s in (t - h)..t, J (t - s) (g s)‖ ≤ M * h := by
          rw [intervalIntegral.integral_of_le (by linarith [hh_pos k])]
          refine (norm_integral_le_of_norm_le (integrableOn_const (C := M)
            (hs := measure_Ioc_lt_top.ne)) ?_).trans ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact norm_dirichletSemigroupL1ToC0Real_le_of_top hα hα1 hΩ hM_nn
              ((hM₀ s ⟨hle1.trans hs.1.le, hs.2.trans ht.2⟩).trans
                (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [hh_pos k]),
              sub_sub_cancel, mul_comm]
        refine hnorm_le.trans_lt ?_
        have h1 := (div_lt_iff₀ (show (0 : ℝ) < 2 * ε by positivity)).mp
          (hN.trans_le (show (N : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast Nat.le_succ_of_le hk))
        rw [show M * h = M * (t₁ - t₂) / (2 * ((k : ℝ) + 1)) by dsimp [h]; ring,
          div_lt_iff₀ (by positivity)]; linarith
      exact hunif.continuousOn (Eventually.of_forall hD₂h_cont).frequently
    have hcont_Icc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, J (t - s) (g s)) (Set.Icc t₁ T) :=
      (hD1_cont.add hD2_cont).congr fun t ht ↦
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_pos le_rfl ht₂.le (ht₂₁.trans_le ht.1) ht.2)
          (hint_tail ⟨ht₂, ht₂₁.trans (ht₁s.trans_le htstar.2)⟩
            (ht₂₁.le.trans ht.1) le_rfl ht.2)).symm
    exact (hcont_Icc tstar ⟨ht₁s.le, htstar.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi t₁, isOpen_Ioi, ht₁s, fun _ ⟨ht1, ht2⟩ ↦ ⟨ht1.le, ht2.2⟩⟩)
  · intro t ht; dsimp only [J]
    rw [map_add, dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ ht.1 u₀,
      dirichletC0ToL1_dirichletSemigroupL1ToC0,
      ← (dirichletC0ToL1 hΩ.isBounded).intervalIntegral_comp_comm (hint_full ht)]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show volume {s : ℝ | ¬s ≠ t} = 0 by simp)] with s hne hs
    rw [Set.uIoc_of_le ht.1.le] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    dsimp only [J]
    rw [dirichletSemigroupL1ToC0Real_of_pos hα hα1 hΩ hts, dirichletC0ToL1_dirichletSemigroupL1ToC0]

end L1ToC0SmoothingAndDuhamel

end TauCeti.PDE
end
