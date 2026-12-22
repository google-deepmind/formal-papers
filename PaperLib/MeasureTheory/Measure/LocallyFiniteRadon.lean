module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Locally Finite Signed Radon Measures

This module develops the space $\mathcal{M}_{\mathrm{loc}}(X)$ of locally finite signed Radon
measures on a topological space $X$, modeled canonically in the Riesz–Markov–Kakutani and Bourbaki
tradition as order-bounded real linear functionals on compactly supported continuous functions
$C_c(X, \mathbb{R})$ under standard Lean axioms.

On an arbitrary topological space $X$, `MeasureTheory.LocallyFiniteRadonMeasure X` carries a real
vector space structure, canonical constructors from compact-support supremum bounds, Dirac point
evaluations, and locally finite positive Borel measures, the Hausdorff weak-$*$ (vague) topology of
pointwise convergence on $C_c(X, \mathbb{R})$ making it a topological $\mathbb{R}$-module, and
functorial pushforward along cocompact continuous maps. When $X$ is locally compact and Hausdorff
with its Borel $\sigma$-algebra, Riesz–Markov–Kakutani Jordan decomposition splits every locally
finite signed Radon measure $\mu$ into regular locally finite positive and negative Borel measures
$\mu^+$ and $\mu^-$, extending $\mu$ to Borel integration of bounded measurable compactly supported
functions; when $X$ is additionally second-countable, the Borel integral is independent of the
choice of representing locally finite Borel measures and is $\mathbb{R}$-linear in $\mu$.

## Main declarations

* `MeasureTheory.LocallyFiniteRadonMeasure`: order-bounded real linear functionals on
  $C_c(X, \mathbb{R})$, forming the space $\mathcal{M}_{\mathrm{loc}}(X)$ of locally finite signed
  Radon measures.
* `MeasureTheory.LocallyFiniteRadonMeasure.ofCompactSupBound`,
  `MeasureTheory.LocallyFiniteRadonMeasure.dirac`,
  `MeasureTheory.LocallyFiniteRadonMeasure.ofMeasure`: constructors from local supremum bounds on
  compact sets, Dirac point evaluation, and locally finite positive Borel measures, together with
  non-degeneracy `MeasureTheory.LocallyFiniteRadonMeasure.dirac_ne_zero`.
* `MeasureTheory.LocallyFiniteRadonMeasure.instTopologicalSpace`,
  `MeasureTheory.LocallyFiniteRadonMeasure.tendsto_iff_forall_apply_tendsto`,
  `MeasureTheory.LocallyFiniteRadonMeasure.map`,
  `MeasureTheory.LocallyFiniteRadonMeasure.mapLinearMap`: vague topology, topological vector space
  operations, and pushforward along cocompact continuous maps.
* `MeasureTheory.LocallyFiniteRadonMeasure.posMeasure`,
  `MeasureTheory.LocallyFiniteRadonMeasure.negMeasure`,
  `MeasureTheory.LocallyFiniteRadonMeasure.borelIntegral`: Riesz–Markov–Kakutani Jordan components
  and Borel integration.
* `MeasureTheory.LocallyFiniteRadonMeasure.measure_eq_of_integral_cc_eq`,
  `MeasureTheory.LocallyFiniteRadonMeasure.posMeasure_add_eq_of_representing_measures`,
  `MeasureTheory.LocallyFiniteRadonMeasure.borelIntegral_eq_of_representing_measures`: uniqueness
  of representing locally finite Borel measures and $\mathbb{R}$-linearity of `borelIntegral` on
  locally compact Hausdorff second-countable spaces.

## References

* Richard De la cruz, Rakib Mondal, Wladimir Neves, *Wave interactions and stability of Riemann
  solutions for a nonautonomous Chromatography-type system of Langmuir isotherm*,
  arXiv:2607.29029 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

/-- The space $\mathcal{M}_{\mathrm{loc}}(X)$ of locally finite signed Radon measures on a
topological space $X$, modeled canonically as order-bounded real linear functionals on
$C_c(X, \mathbb{R})$. -/
@[ext]
structure LocallyFiniteRadonMeasure (X : Type*) [TopologicalSpace X] where
  /-- Underlying real linear functional on compactly supported continuous functions. -/
  toLinearMap : C_c(X, ℝ) →ₗ[ℝ] ℝ
  /-- Order-boundedness on every compactly supported order interval $[0, f]$. -/
  bddAbove_image_Icc' : ∀ f : C_c(X, ℝ), BddAbove (toLinearMap '' Icc 0 f)

namespace LocallyFiniteRadonMeasure

section AlgebraicAndTopological
variable {X : Type*} [TopologicalSpace X]

/-- Function-like coercion evaluating a locally finite signed Radon measure on $C_c(X, \mathbb{R})$.
-/
instance instFunLike : FunLike (LocallyFiniteRadonMeasure X) C_c(X, ℝ) ℝ where
  coe μ := μ.toLinearMap
  coe_injective _ _ h := by ext f; exact congr_fun h f

/-- Linear-map-class instance witnessing $\mathbb{R}$-linearity on $C_c(X, \mathbb{R})$. -/
instance instLinearMapClass : LinearMapClass (LocallyFiniteRadonMeasure X) ℝ C_c(X, ℝ) ℝ where
  map_add μ := μ.toLinearMap.map_add
  map_smulₛₗ μ := μ.toLinearMap.map_smul

@[simp, grind =]
theorem toLinearMap_apply (μ : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    μ.toLinearMap f = μ f := rfl

/-- The forgetful projection `toLinearMap` into $C_c(X, \mathbb{R}) \to_{\mathbb{R}} \mathbb{R}$ is
injective. -/
theorem toLinearMap_injective :
    Injective (toLinearMap : LocallyFiniteRadonMeasure X → C_c(X, ℝ) →ₗ[ℝ] ℝ) := by
  intro _ _ h; ext f; exact LinearMap.congr_fun h f

/-- Two locally finite signed Radon measures are equal if and only if they agree on every test
function in $C_c(X, \mathbb{R})$. -/
@[ext]
theorem ext_apply {μ ν : LocallyFiniteRadonMeasure X} (h : ∀ f : C_c(X, ℝ), μ f = ν f) :
    μ = ν := DFunLike.ext μ ν h

/-- Zero locally finite signed Radon measure. -/
instance instZero : Zero (LocallyFiniteRadonMeasure X) :=
  ⟨⟨0, by intro _; exact ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩⟩⟩

@[simp, grind =]
theorem zero_apply (f : C_c(X, ℝ)) : (0 : LocallyFiniteRadonMeasure X) f = 0 := rfl

/-- Pointwise sum of two locally finite signed Radon measures. -/
instance instAdd : Add (LocallyFiniteRadonMeasure X) where
  add μ ν := ⟨μ.toLinearMap + ν.toLinearMap, by
    intro f; obtain ⟨C₁, hC₁⟩ := μ.bddAbove_image_Icc' f
    obtain ⟨C₂, hC₂⟩ := ν.bddAbove_image_Icc' f
    refine ⟨C₁ + C₂, ?_⟩; rintro _ ⟨g, hg, rfl⟩
    exact add_le_add (hC₁ ⟨g, hg, rfl⟩) (hC₂ ⟨g, hg, rfl⟩)⟩

@[simp, grind =]
theorem add_apply (μ ν : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    (μ + ν) f = μ f + ν f := rfl

/-- Negation of a locally finite signed Radon measure. -/
instance instNeg : Neg (LocallyFiniteRadonMeasure X) where
  neg μ := ⟨-μ.toLinearMap, by
    intro f; obtain ⟨C, hC⟩ := μ.bddAbove_image_Icc' f; refine ⟨C - μ f, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hbound : μ (f - g) ≤ C := hC ⟨f - g, ⟨sub_nonneg.2 hgf, sub_le_self f hg0⟩, rfl⟩
    rw [map_sub] at hbound; change -μ g ≤ C - μ f; linarith⟩

@[simp, grind =]
theorem neg_apply (μ : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) : (-μ) f = -μ f := rfl

/-- Difference of two locally finite signed Radon measures. -/
instance instSub : Sub (LocallyFiniteRadonMeasure X) :=
  ⟨fun μ ν ↦ ⟨μ.toLinearMap - ν.toLinearMap, (μ + -ν).bddAbove_image_Icc'⟩⟩

@[simp, grind =]
theorem sub_apply (μ ν : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    (μ - ν) f = μ f - ν f := rfl

/-- Real scalar multiplication on locally finite signed Radon measures. -/
instance instSMulReal : SMul ℝ (LocallyFiniteRadonMeasure X) where
  smul c μ := ⟨c • μ.toLinearMap, by
    intro f; rcases le_total 0 c with hc | hc
    · obtain ⟨C, hC⟩ := μ.bddAbove_image_Icc' f; refine ⟨c * C, ?_⟩; rintro _ ⟨g, hg, rfl⟩
      exact mul_le_mul_of_nonneg_left (hC ⟨g, hg, rfl⟩) hc
    · obtain ⟨C, hC⟩ := (-μ).bddAbove_image_Icc' f; refine ⟨(-c) * C, ?_⟩; rintro _ ⟨g, hg, rfl⟩
      have hbound : -μ g ≤ C := hC ⟨g, hg, rfl⟩
      have hmul := mul_le_mul_of_nonneg_left hbound (neg_nonneg.2 hc)
      change c * μ g ≤ (-c) * C; linarith⟩

@[simp, grind =]
theorem smul_apply (c : ℝ) (μ : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    (c • μ) f = c * μ f := rfl

/-- Natural-number scalar multiplication on locally finite signed Radon measures. -/
instance instSMulNat : SMul ℕ (LocallyFiniteRadonMeasure X) where smul n μ := (n : ℝ) • μ

/-- Integer scalar multiplication on locally finite signed Radon measures. -/
instance instSMulInt : SMul ℤ (LocallyFiniteRadonMeasure X) where smul z μ := (z : ℝ) • μ

/-- Additive commutative group structure on $\mathcal{M}_{\mathrm{loc}}(X)$. -/
instance instAddCommGroup : AddCommGroup (LocallyFiniteRadonMeasure X) :=
  toLinearMap_injective.addCommGroup toLinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; rfl)
    (fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; rfl)

/-- Real vector space structure on $\mathcal{M}_{\mathrm{loc}}(X)$. -/
instance instModuleReal : Module ℝ (LocallyFiniteRadonMeasure X) :=
  toLinearMap_injective.module ℝ ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (μ : ι → LocallyFiniteRadonMeasure X)
    (f : C_c(X, ℝ)) : (∑ i ∈ s, μ i) f = ∑ i ∈ s, μ i f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_apply f
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Construct a locally finite signed Radon measure from a real linear functional satisfying a local
supremum-norm bound on every compact subset $K \subseteq X$. -/
def ofCompactSupBound (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ K : Set X, IsCompact K → ∃ C ≥ 0, ∀ f : C_c(X, ℝ),
      tsupport (f : X → ℝ) ⊆ K → |L f| ≤ C * ‖f.toBoundedContinuousFunction‖) :
    LocallyFiniteRadonMeasure X where
  toLinearMap := L
  bddAbove_image_Icc' := by
    intro f; obtain ⟨C, hC0, hC⟩ := h (tsupport (f : X → ℝ)) f.hasCompactSupport
    refine ⟨C * ‖f.toBoundedContinuousFunction‖, ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hsupp : tsupport (g : X → ℝ) ⊆ tsupport (f : X → ℝ) :=
      closure_mono fun x hx hfx ↦ hx (le_antisymm (hfx ▸ hgf x) (hg0 x))
    have hnorm : ‖g.toBoundedContinuousFunction‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ by
        change |g x| ≤ ‖f.toBoundedContinuousFunction‖; rw [abs_of_nonneg (hg0 x)]
        exact (hgf x).trans ((le_abs_self _).trans
          (f.toBoundedContinuousFunction.norm_coe_le_norm x))
    exact (le_abs_self (L g)).trans ((hC g hsupp).trans (mul_le_mul_of_nonneg_left hnorm hC0))

theorem ofCompactSupBound_def (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ K : Set X, IsCompact K → ∃ C ≥ 0, ∀ f : C_c(X, ℝ),
      tsupport (f : X → ℝ) ⊆ K → |L f| ≤ C * ‖f.toBoundedContinuousFunction‖) :
    (ofCompactSupBound L h).toLinearMap = L := by rfl

@[simp, grind =]
theorem ofCompactSupBound_apply (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ K : Set X, IsCompact K → ∃ C ≥ 0, ∀ f : C_c(X, ℝ),
      tsupport (f : X → ℝ) ⊆ K → |L f| ≤ C * ‖f.toBoundedContinuousFunction‖)
    (f : C_c(X, ℝ)) : ofCompactSupBound L h f = L f := by rfl

/-- Dirac locally finite Radon measure $\delta_x$ centered at $x \in X$, acting on
$C_c(X, \mathbb{R})$ by point evaluation $f \mapsto f(x)$. -/
def dirac (x : X) : LocallyFiniteRadonMeasure X where
  toLinearMap :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  bddAbove_image_Icc' f := ⟨f x, by rintro _ ⟨g, ⟨_, hgf⟩, rfl⟩; exact hgf x⟩

theorem dirac_def (x : X) :
    (dirac x).toLinearMap =
      { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =]
theorem dirac_apply (x : X) (f : C_c(X, ℝ)) : dirac x f = f x := by rfl

/-- Weak-$*$ (vague) topology on $\mathcal{M}_{\mathrm{loc}}(X)$, induced from pointwise convergence
on $C_c(X, \mathbb{R})$. -/
instance instTopologicalSpace : TopologicalSpace (LocallyFiniteRadonMeasure X) :=
  TopologicalSpace.induced (fun μ : LocallyFiniteRadonMeasure X ↦ (μ : C_c(X, ℝ) → ℝ))
    inferInstance

/-- Function coercion embeds $\mathcal{M}_{\mathrm{loc}}(X)$ topologically as an inducing map into
$C_c(X, \mathbb{R}) \to \mathbb{R}$. -/
theorem isInducing_coeFn :
    Topology.IsInducing (fun μ : LocallyFiniteRadonMeasure X ↦ (μ : C_c(X, ℝ) → ℝ)) := ⟨rfl⟩

/-- Function coercion embeds $\mathcal{M}_{\mathrm{loc}}(X)$ into the product space
$C_c(X, \mathbb{R}) \to \mathbb{R}$. -/
theorem isEmbedding_coeFn :
    Topology.IsEmbedding (fun μ : LocallyFiniteRadonMeasure X ↦ (μ : C_c(X, ℝ) → ℝ)) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

/-- The vague topology on $\mathcal{M}_{\mathrm{loc}}(X)$ is Hausdorff. -/
instance instT2Space : T2Space (LocallyFiniteRadonMeasure X) := isEmbedding_coeFn.t2Space

@[simp]
theorem tendsto_iff_forall_apply_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteRadonMeasure X} {μ : LocallyFiniteRadonMeasure X} :
    Tendsto μs l (𝓝 μ) ↔ ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ μs i f) l (𝓝 (μ f)) := by
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

/-- Evaluation at a fixed compactly supported test function $f \in C_c(X, \mathbb{R})$ is continuous
for the vague topology. -/
theorem continuous_apply (f : C_c(X, ℝ)) :
    Continuous (fun μ : LocallyFiniteRadonMeasure X ↦ μ f) :=
  (_root_.continuous_apply f).comp isInducing_coeFn.continuous

/-- Addition on $\mathcal{M}_{\mathrm{loc}}(X)$ is jointly continuous in the vague topology. -/
instance instContinuousAdd : ContinuousAdd (LocallyFiniteRadonMeasure X) :=
  ⟨isInducing_coeFn.continuous_iff.2 <| continuous_pi fun f ↦
    ((continuous_apply f).comp continuous_fst).add ((continuous_apply f).comp continuous_snd)⟩

/-- Negation on $\mathcal{M}_{\mathrm{loc}}(X)$ is continuous in the vague topology. -/
instance instContinuousNeg : ContinuousNeg (LocallyFiniteRadonMeasure X) :=
  ⟨isInducing_coeFn.continuous_iff.2 <| continuous_pi fun f ↦ (continuous_apply f).neg⟩

/-- Real scalar multiplication on $\mathcal{M}_{\mathrm{loc}}(X)$ is jointly continuous in the vague
topology. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LocallyFiniteRadonMeasure X) :=
  ⟨isInducing_coeFn.continuous_iff.2 <| continuous_pi fun f ↦
    continuous_fst.mul ((continuous_apply f).comp continuous_snd)⟩

/-- Pushforward of a locally finite signed Radon measure along a cocompact continuous map. -/
def map {Y : Type*} [TopologicalSpace Y] (φ : CocompactMap X Y)
    (μ : LocallyFiniteRadonMeasure X) : LocallyFiniteRadonMeasure Y where
  toLinearMap := μ.toLinearMap.comp (CompactlySupportedContinuousMap.compLinearMap φ)
  bddAbove_image_Icc' := by
    intro f; obtain ⟨C, hC⟩ := μ.bddAbove_image_Icc' (f.comp φ); refine ⟨C, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    exact hC ⟨g.comp φ, ⟨fun x ↦ hg0 (φ x), fun x ↦ hgf (φ x)⟩, rfl⟩

theorem map_def {Y : Type*} [TopologicalSpace Y] (φ : CocompactMap X Y)
    (μ : LocallyFiniteRadonMeasure X) :
    (μ.map φ).toLinearMap =
      μ.toLinearMap.comp (CompactlySupportedContinuousMap.compLinearMap φ) := by rfl

@[simp, grind =]
theorem map_apply {Y : Type*} [TopologicalSpace Y] (φ : CocompactMap X Y)
    (μ : LocallyFiniteRadonMeasure X) (f : C_c(Y, ℝ)) : μ.map φ f = μ (f.comp φ) := by rfl

/-- Pushforward along a cocompact continuous map bundled as an $\mathbb{R}$-linear map. -/
def mapLinearMap {Y : Type*} [TopologicalSpace Y] (φ : CocompactMap X Y) :
    LocallyFiniteRadonMeasure X →ₗ[ℝ] LocallyFiniteRadonMeasure Y where
  toFun := map φ
  map_add' := by intro _ _; ext; rfl
  map_smul' := by intro _ _; ext; rfl

@[simp, grind =]
theorem mapLinearMap_apply {Y : Type*} [TopologicalSpace Y] (φ : CocompactMap X Y)
    (μ : LocallyFiniteRadonMeasure X) : mapLinearMap φ μ = μ.map φ := by rfl

/-- Pushforward along a cocompact continuous map is continuous with respect to the vague topology.
-/
theorem continuous_map {Y : Type*} [TopologicalSpace Y] (φ : CocompactMap X Y) :
    Continuous (map φ) :=
  isInducing_coeFn.continuous_iff.2 <| continuous_pi fun f ↦ continuous_apply (f.comp φ)

end AlgebraicAndTopological

section NondegeneracyAndPositiveMeasure

/-- On any locally compact Hausdorff space, every Dirac Radon measure $\delta_x$ is nonzero. -/
theorem dirac_ne_zero {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (x : X) : dirac x ≠ 0 := by
  intro h
  obtain ⟨f, hf1, _, hf_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x)) isClosed_empty
      (disjoint_empty _)
  have eval_eq := congr_arg (fun μ : LocallyFiniteRadonMeasure X ↦ μ ⟨f, hf_supp⟩) h
  have h1 : f x = 1 := hf1 (mem_singleton x)
  simp [h1] at eval_eq

/-- Locally finite signed Radon measure canonically induced by a locally finite positive Borel
measure $\mu$ via integration $f \mapsto \int_X f\,d\mu$ on $C_c(X, \mathbb{R})$. -/
def ofMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] : LocallyFiniteRadonMeasure X where
  toLinearMap := (CompactlySupportedContinuousMap.integralPositiveLinearMap μ).toLinearMap
  bddAbove_image_Icc' f :=
    ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ f, by
      rintro _ ⟨g, ⟨_, hgf⟩, rfl⟩
      exact (CompactlySupportedContinuousMap.integralPositiveLinearMap μ).mono hgf⟩

theorem ofMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofMeasure μ).toLinearMap =
      (CompactlySupportedContinuousMap.integralPositiveLinearMap μ).toLinearMap := by rfl

@[simp, grind =]
theorem ofMeasure_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : C_c(X, ℝ)) :
    ofMeasure μ f = ∫ x, f x ∂μ := by rfl

end NondegeneracyAndPositiveMeasure

/-! ### Jordan Decomposition and Borel Integration -/

section MeasureHelpers
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

private theorem isLocallyFiniteMeasure_add (ν₁ ν₂ : Measure X)
    [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂] :
    IsLocallyFiniteMeasure (ν₁ + ν₂) := ⟨fun x ↦ by
  obtain ⟨s₁, hs₁, h₁⟩ := ν₁.finiteAt_nhds x; obtain ⟨s₂, hs₂, h₂⟩ := ν₂.finiteAt_nhds x
  exact ⟨s₁ ∩ s₂, inter_mem hs₁ hs₂, ENNReal.add_lt_top.2
    ⟨(measure_mono inter_subset_left).trans_lt h₁,
      (measure_mono inter_subset_right).trans_lt h₂⟩⟩⟩

/-- Any measurable, bounded, compactly supported real-valued function is integrable with respect to
every locally finite measure on a Hausdorff space with measurable open sets. -/
theorem integrable_of_measurable_hasCompactSupport_bounded [T2Space X] [OpensMeasurableSpace X]
    {g : X → ℝ} (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) (ν : Measure X) [IsLocallyFiniteMeasure ν] :
    Integrable g ν := by
  obtain ⟨M, hM⟩ := hg_bdd; have hK : IsCompact (tsupport g) := hg_supp
  have h_ind : (tsupport g).indicator g = g :=
    indicator_eq_self.2 (support_subset_iff'.2 fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
  rw [← h_ind, integrable_indicator_iff hK.measurableSet]
  refine (integrableOn_const (C := max M 0) hK.measure_ne_top).mono'
    hg_meas.aestronglyMeasurable.restrict ?_
  filter_upwards with x; rw [Real.norm_eq_abs]; exact (hM x).trans (le_max_left M 0)

end MeasureHelpers

section BorelIntegration
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Positive Riesz–Markov–Kakutani Jordan component $\mu^+$ of
$\mu \in \mathcal{M}_{\mathrm{loc}}(X)$. -/
def posMeasure (μ : LocallyFiniteRadonMeasure X) : Measure X :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.posPart μ.toLinearMap μ.bddAbove_image_Icc')

/-- Negative Riesz–Markov–Kakutani Jordan component $\mu^-$ of
$\mu \in \mathcal{M}_{\mathrm{loc}}(X)$. -/
def negMeasure (μ : LocallyFiniteRadonMeasure X) : Measure X :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.negPart μ.toLinearMap μ.bddAbove_image_Icc')

theorem posMeasure_def (μ : LocallyFiniteRadonMeasure X) :
    μ.posMeasure =
      RealRMK.rieszMeasure (TauCeti.RealRMK.posPart μ.toLinearMap μ.bddAbove_image_Icc') := by rfl

theorem negMeasure_def (μ : LocallyFiniteRadonMeasure X) :
    μ.negMeasure =
      RealRMK.rieszMeasure (TauCeti.RealRMK.negPart μ.toLinearMap μ.bddAbove_image_Icc') := by rfl

/-- Regularity of the positive Jordan component $\mu^+$. -/
instance instRegularPosMeasure (μ : LocallyFiniteRadonMeasure X) : μ.posMeasure.Regular := by
  rw [posMeasure_def]; infer_instance

/-- Regularity of the negative Jordan component $\mu^-$. -/
instance instRegularNegMeasure (μ : LocallyFiniteRadonMeasure X) : μ.negMeasure.Regular := by
  rw [negMeasure_def]; infer_instance

/-- Local finiteness of the positive Jordan component $\mu^+$. -/
instance instIsLocallyFinitePosMeasure (μ : LocallyFiniteRadonMeasure X) :
    IsLocallyFiniteMeasure μ.posMeasure := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- Local finiteness of the negative Jordan component $\mu^-$. -/
instance instIsLocallyFiniteNegMeasure (μ : LocallyFiniteRadonMeasure X) :
    IsLocallyFiniteMeasure μ.negMeasure := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- Riesz–Markov–Kakutani integral representation of $\mu \in \mathcal{M}_{\mathrm{loc}}(X)$ on
$C_c(X, \mathbb{R})$ as $\int f\,d\mu^+ - \int f\,d\mu^-$. -/
theorem apply_eq_integral_sub (μ : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    μ f = ∫ x, f x ∂μ.posMeasure - ∫ x, f x ∂μ.negMeasure :=
  (TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    μ.bddAbove_image_Icc' f).symm

/-- Integral of a real-valued function $g : X \to \mathbb{R}$ against $\mu$, defined via its
Riesz–Markov–Kakutani Jordan components $\int g\,d\mu^+ - \int g\,d\mu^-$. -/
def borelIntegral (μ : LocallyFiniteRadonMeasure X) (g : X → ℝ) : ℝ :=
  ∫ x, g x ∂μ.posMeasure - ∫ x, g x ∂μ.negMeasure

theorem borelIntegral_def (μ : LocallyFiniteRadonMeasure X) (g : X → ℝ) :
    μ.borelIntegral g = ∫ x, g x ∂μ.posMeasure - ∫ x, g x ∂μ.negMeasure := by rfl

@[simp, grind =]
theorem borelIntegral_coe_cc (μ : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    μ.borelIntegral f = μ f := (μ.apply_eq_integral_sub f).symm

section SecondCountableUniqueness
variable [SecondCountableTopology X]

/-- On a locally compact Hausdorff second-countable space, any two locally finite Borel measures
whose integrals agree on $C_c(X, \mathbb{R})$ are equal. -/
theorem measure_eq_of_integral_cc_eq (μ₁ μ₂ : Measure X)
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂]
    (h : ∀ f : C_c(X, ℝ), ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ := by
  have : μ₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₁
  have : μ₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₂
  have hpos : CompactlySupportedContinuousMap.integralPositiveLinearMap μ₁ =
      CompactlySupportedContinuousMap.integralPositiveLinearMap μ₂ := by ext f; exact h f
  rw [← RealRMK.rieszMeasure_integralPositiveLinearMap (μ := μ₁), hpos,
    RealRMK.rieszMeasure_integralPositiveLinearMap (μ := μ₂)]

/-- Cross-addition identity for any pair of locally finite Borel measures $\nu_1, \nu_2$
representing $\mu$ on $C_c(X, \mathbb{R})$: $\mu^+ + \nu_2 = \mu^- + \nu_1$. -/
theorem posMeasure_add_eq_of_representing_measures (μ : LocallyFiniteRadonMeasure X)
    (ν₁ ν₂ : Measure X) [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂]
    (hrep : ∀ f : C_c(X, ℝ), μ f = ∫ x, f x ∂ν₁ - ∫ x, f x ∂ν₂) :
    μ.posMeasure + ν₂ = μ.negMeasure + ν₁ := by
  have := isLocallyFiniteMeasure_add μ.posMeasure ν₂
  have := isLocallyFiniteMeasure_add μ.negMeasure ν₁
  refine measure_eq_of_integral_cc_eq (μ.posMeasure + ν₂) (μ.negMeasure + ν₁) fun f ↦ ?_
  rw [integral_add_measure f.integrable f.integrable,
    integral_add_measure f.integrable f.integrable]
  linarith [μ.apply_eq_integral_sub f, hrep f]

/-- If $\nu_1, \nu_2$ are locally finite Borel measures representing $\mu$ on $C_c(X, \mathbb{R})$,
then for every measurable bounded compactly supported function $g : X \to \mathbb{R}$, the Borel
integral against $\mu$ agrees with $\int g\,d\nu_1 - \int g\,d\nu_2$. -/
theorem borelIntegral_eq_of_representing_measures (μ : LocallyFiniteRadonMeasure X)
    (ν₁ ν₂ : Measure X) [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂]
    (hrep : ∀ f : C_c(X, ℝ), μ f = ∫ x, f x ∂ν₁ - ∫ x, f x ∂ν₂) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    μ.borelIntegral g = ∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂ := by
  have hint := integrable_of_measurable_hasCompactSupport_bounded hg_meas hg_supp hg_bdd
  have hsum : ∫ x, g x ∂(μ.posMeasure + ν₂) = ∫ x, g x ∂(μ.negMeasure + ν₁) := by
    rw [μ.posMeasure_add_eq_of_representing_measures ν₁ ν₂ hrep]
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at hsum
  rw [borelIntegral_def]; linarith

/-- The Borel integral of a measurable bounded compactly supported function against `ofMeasure ν`
coincides with the Bochner integral $\int_X g\,d\nu$. -/
theorem borelIntegral_ofMeasure (ν : Measure X) [IsLocallyFiniteMeasure ν] {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    (ofMeasure ν).borelIntegral g = ∫ x, g x ∂ν := by
  simpa using borelIntegral_eq_of_representing_measures (ofMeasure ν) ν 0
    (fun _ ↦ by simp) hg_meas hg_supp hg_bdd

/-- The Borel integral of a measurable bounded compactly supported function against the zero Radon
measure is zero. -/
theorem borelIntegral_zero {g : X → ℝ} (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) : (0 : LocallyFiniteRadonMeasure X).borelIntegral g = 0 := by
  simpa using borelIntegral_eq_of_representing_measures (0 : LocallyFiniteRadonMeasure X) 0 0
    (fun _ ↦ by simp) hg_meas hg_supp hg_bdd

/-- Additivity of `borelIntegral` in the Radon measure argument for measurable bounded compactly
supported functions. -/
theorem borelIntegral_add (μ₁ μ₂ : LocallyFiniteRadonMeasure X) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    (μ₁ + μ₂).borelIntegral g = μ₁.borelIntegral g + μ₂.borelIntegral g := by
  have := isLocallyFiniteMeasure_add μ₁.posMeasure μ₂.posMeasure
  have := isLocallyFiniteMeasure_add μ₁.negMeasure μ₂.negMeasure
  have hint := integrable_of_measurable_hasCompactSupport_bounded hg_meas hg_supp hg_bdd
  have hrep : ∀ f : C_c(X, ℝ), (μ₁ + μ₂) f = ∫ x, f x ∂(μ₁.posMeasure + μ₂.posMeasure) -
      ∫ x, f x ∂(μ₁.negMeasure + μ₂.negMeasure) := fun f ↦ by
    rw [add_apply, μ₁.apply_eq_integral_sub f, μ₂.apply_eq_integral_sub f,
      integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable]; ring
  rw [borelIntegral_eq_of_representing_measures (μ₁ + μ₂) _ _ hrep hg_meas hg_supp hg_bdd,
    integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _),
    borelIntegral_def, borelIntegral_def]; ring

/-- Negation compatibility of `borelIntegral` for measurable bounded compactly supported functions.
-/
theorem borelIntegral_neg (μ : LocallyFiniteRadonMeasure X) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    (-μ).borelIntegral g = -μ.borelIntegral g := by
  have hrep : ∀ f : C_c(X, ℝ), (-μ) f = ∫ x, f x ∂μ.negMeasure - ∫ x, f x ∂μ.posMeasure :=
    fun f ↦ by rw [neg_apply, μ.apply_eq_integral_sub f]; ring
  rw [borelIntegral_eq_of_representing_measures (-μ) _ _ hrep hg_meas hg_supp hg_bdd,
    borelIntegral_def]; ring

/-- Subtraction compatibility of `borelIntegral` for measurable bounded compactly supported
functions. -/
theorem borelIntegral_sub (μ₁ μ₂ : LocallyFiniteRadonMeasure X) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    (μ₁ - μ₂).borelIntegral g = μ₁.borelIntegral g - μ₂.borelIntegral g := by
  rw [sub_eq_add_neg μ₁ μ₂, borelIntegral_add μ₁ (-μ₂) hg_meas hg_supp hg_bdd,
    borelIntegral_neg μ₂ hg_meas hg_supp hg_bdd, sub_eq_add_neg]

private theorem borelIntegral_nnreal_smul (c : ℝ≥0) (μ : LocallyFiniteRadonMeasure X) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    ((c : ℝ) • μ).borelIntegral g = (c : ℝ) * μ.borelIntegral g := by
  have hrep : ∀ f : C_c(X, ℝ), ((c : ℝ) • μ) f =
      ∫ x, f x ∂(c • μ.posMeasure) - ∫ x, f x ∂(c • μ.negMeasure) := fun f ↦ by
    simp [smul_apply, μ.apply_eq_integral_sub f, integral_smul_nnreal_measure, NNReal.smul_def,
      mul_sub]
  rw [borelIntegral_eq_of_representing_measures ((c : ℝ) • μ) _ _ hrep hg_meas hg_supp hg_bdd]
  simp [integral_smul_nnreal_measure, NNReal.smul_def, borelIntegral_def, mul_sub]

/-- Real scalar homogeneity of `borelIntegral` in the Radon measure argument for measurable bounded
compactly supported functions. -/
theorem borelIntegral_smul (c : ℝ) (μ : LocallyFiniteRadonMeasure X) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    (c • μ).borelIntegral g = c * μ.borelIntegral g := by
  rcases le_total 0 c with hc | hc
  · lift c to ℝ≥0 using hc; exact borelIntegral_nnreal_smul c μ hg_meas hg_supp hg_bdd
  · have h_eq : c • μ = -(((-c).toNNReal : ℝ) • μ) := by
      ext f; simp [Real.coe_toNNReal (-c) (neg_nonneg.2 hc)]
    rw [h_eq, borelIntegral_neg _ hg_meas hg_supp hg_bdd, borelIntegral_nnreal_smul _ μ hg_meas
      hg_supp hg_bdd, Real.coe_toNNReal (-c) (neg_nonneg.2 hc)]; ring

end SecondCountableUniqueness
end BorelIntegration
end LocallyFiniteRadonMeasure

end MeasureTheory
