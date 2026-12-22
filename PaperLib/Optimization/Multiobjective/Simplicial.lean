module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Simplicial Multiobjective Optimization and the Hamada–Ichiki Theorem

This module develops $C^r$ weakly simplicial and $C^r$ simplicial multiobjective optimization
problems over standard probability simplices (`r : ℕ∞`, covering `r = 0`, finite `r ≥ 1`, and
`r = ⊤`), strong convexity and weighted-sum scalarization, and the Hamada–Ichiki simpliciality
theorem on finite-dimensional real inner product spaces.

## Main declarations

- Simplices & subproblems: `stdSimplexSet`, `simplexFace`, `simplexFaceTangent`, `paretoSet`,
  `subproblemObj`, `isCompact_stdSimplexSet`, `convex_stdSimplexSet`,
  `stdSimplexSet_eq_range_weights`.
- `C^r` simpliciality: `IsCrMapOnSimplexFace`, `IsCrImmersionOnSimplexFace`,
  `IsCrDiffeoOntoFromSimplexFace`, `IsCrWeaklySimplicial`, `IsCrSimplicial`,
  `IsCrSimplicial.isCrWeaklySimplicial`, `IsCrSimplicial.mono_regularity`,
  `IsCrSimplicial.homeomorph_paretoSet`, `IsCrSimplicial.homeomorph_paretoFront`.
- Strong convexity & scalarization: `IsStronglyConvexMap`,
  `strongConvexOn_iff_convex_sub_half_norm_sq`, `isStronglyConvexMap_iff_convex_sub_half_norm_sq`,
  `IsStronglyConvexMap.add_continuousLinearMap`, `weightedMinimizer`,
  `paretoSet_subproblemObj_eq_image_weightedMinimizer`, `paretoSet_eq_image_weightedMinimizer`,
  `injOn_paretoSet_subproblemObj`, `continuousOn_weightedMinimizer`.
- Hamada–Ichiki theorem: `finrank_range_fderiv_le_of_mem_paretoSet`,
  `injOn_weightedMinimizer_of_le_finrank`, `IsStronglyConvexMap.isCrWeaklySimplicial`,
  `IsStronglyConvexMap.isCrSimplicial_of_le_finrank`, `IsStronglyConvexMap.isCrSimplicial`.
- Nontrivial witnesses: `exists_nontrivial_stronglyConvex_not_isCrSimplicial`,
  `exists_nontrivial_stronglyConvex_isCrSimplicial`,
  `exists_nontrivial_not_isStronglyConvexMap`, `exists_nontrivial_not_isCrWeaklySimplicial`.

## References

* Shunsuke Ichiki, *A refined transversality theorem on linear perturbations and its
  applications*, arXiv:2101.00854 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open PaperLib.Optimization.FirstOrder
open scoped Topology ContDiff RealInnerProductSpace

/-! ### Simplices, faces, tangent spaces, and Pareto subproblems -/

section SimplexFaces

/-- The standard probability simplex `Δ^{ℓ - 1}` in `Fin ℓ → ℝ`. -/
def stdSimplexSet (ℓ : ℕ) : Set (Fin ℓ → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Definitional equality for `Multiobjective.stdSimplexSet`. -/
theorem stdSimplexSet_def (ℓ : ℕ) :
    stdSimplexSet ℓ = {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := rfl

/-- Membership characterization for `Multiobjective.stdSimplexSet`. -/
@[simp, grind =]
theorem mem_stdSimplexSet_iff {ℓ : ℕ} {w : Fin ℓ → ℝ} :
    w ∈ stdSimplexSet ℓ ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Bridge identifying `stdSimplexSet ℓ` with the weight vectors of `Convexity.StdSimplex`. -/
theorem stdSimplexSet_eq_range_weights (ℓ : ℕ) :
    stdSimplexSet ℓ = Set.range (fun t : Convexity.StdSimplex ℝ (Fin ℓ) ↦ ⇑t.weights) := by
  ext w; rw [mem_stdSimplexSet_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- The standard probability simplex `stdSimplexSet ℓ` is convex. -/
theorem convex_stdSimplexSet (ℓ : ℕ) : Convex ℝ (stdSimplexSet ℓ) := by
  rw [stdSimplexSet_eq_range_weights]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin ℓ)

/-- The standard probability simplex `stdSimplexSet ℓ` is compact. -/
theorem isCompact_stdSimplexSet (ℓ : ℕ) : IsCompact (stdSimplexSet ℓ) := by
  rw [stdSimplexSet_eq_range_weights]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin ℓ)).continuous

/-- `stdSimplexSet ℓ` is nonempty if and only if `0 < ℓ`. -/
theorem stdSimplexSet_nonempty_iff {ℓ : ℕ} : (stdSimplexSet ℓ).Nonempty ↔ 0 < ℓ := by
  constructor
  · rintro ⟨w, -, hsum⟩
    by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0; simp at hsum
  · intro hℓ
    exact ⟨Pi.single ⟨0, hℓ⟩ (1 : ℝ), fun i ↦ by by_cases h : i = ⟨0, hℓ⟩ <;> simp [h], by simp⟩

/-- The face `Δ_I` of `stdSimplexSet ℓ` supported on `I : Finset (Fin ℓ)`. -/
def simplexFace {ℓ : ℕ} (I : Finset (Fin ℓ)) : Set (Fin ℓ → ℝ) :=
  {w ∈ stdSimplexSet ℓ | ∀ i, i ∉ I → w i = 0}

/-- Definitional equality for `Multiobjective.simplexFace`. -/
theorem simplexFace_def {ℓ : ℕ} (I : Finset (Fin ℓ)) :
    simplexFace I = {w ∈ stdSimplexSet ℓ | ∀ i, i ∉ I → w i = 0} := rfl

/-- Membership characterization for `Multiobjective.simplexFace`. -/
@[simp, grind =]
theorem mem_simplexFace_iff {ℓ : ℕ} {I : Finset (Fin ℓ)} {w : Fin ℓ → ℝ} :
    w ∈ simplexFace I ↔ w ∈ stdSimplexSet ℓ ∧ ∀ i, i ∉ I → w i = 0 := Iff.rfl

/-- Every face `simplexFace I` is contained in `stdSimplexSet ℓ`. -/
theorem simplexFace_subset_stdSimplexSet {ℓ : ℕ} (I : Finset (Fin ℓ)) :
    simplexFace I ⊆ stdSimplexSet ℓ := fun _ hw ↦ hw.1

/-- The full face `simplexFace Finset.univ` coincides with `stdSimplexSet ℓ`. -/
@[simp, grind =]
theorem simplexFace_univ (ℓ : ℕ) :
    simplexFace (Finset.univ : Finset (Fin ℓ)) = stdSimplexSet ℓ := by ext w; simp

/-- Monotonicity of `simplexFace` under subset inclusion. -/
theorem simplexFace_mono {ℓ : ℕ} {I J : Finset (Fin ℓ)} (hIJ : I ⊆ J) :
    simplexFace I ⊆ simplexFace J :=
  fun _ hw ↦ ⟨hw.1, fun i hi ↦ hw.2 i fun hiI ↦ hi (hIJ hiI)⟩

/-- Every face `simplexFace I` is closed in `Fin ℓ → ℝ`. -/
theorem isClosed_simplexFace {ℓ : ℕ} (I : Finset (Fin ℓ)) : IsClosed (simplexFace I) := by
  have hclosed : IsClosed {w : Fin ℓ → ℝ | ∀ i, i ∉ I → w i = 0} := by
    have heq : {w : Fin ℓ → ℝ | ∀ i, i ∉ I → w i = 0} =
        ⋂ (i : Fin ℓ) (_ : i ∉ I), {w : Fin ℓ → ℝ | w i = 0} := by ext w; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  exact (isCompact_stdSimplexSet ℓ).isClosed.inter hclosed

/-- Every face `simplexFace I` is compact in `Fin ℓ → ℝ`. -/
theorem isCompact_simplexFace {ℓ : ℕ} (I : Finset (Fin ℓ)) : IsCompact (simplexFace I) :=
  (isCompact_stdSimplexSet ℓ).of_isClosed_subset (isClosed_simplexFace I)
    (simplexFace_subset_stdSimplexSet I)

/-- `simplexFace I` is nonempty if and only if `I` is nonempty. -/
theorem simplexFace_nonempty_iff {ℓ : ℕ} {I : Finset (Fin ℓ)} :
    (simplexFace I).Nonempty ↔ I.Nonempty := by
  constructor
  · rintro ⟨w, ⟨-, hsum⟩, hsupp⟩
    by_contra hI; rw [Finset.not_nonempty_iff_eq_empty] at hI; subst hI
    have hzero : ∀ i : Fin ℓ, w i = 0 := fun i ↦ hsupp i (by simp)
    simp [hzero] at hsum
  · rintro ⟨i₀, hi₀⟩
    exact ⟨Pi.single i₀ (1 : ℝ), ⟨fun i ↦ by by_cases h : i = i₀ <;> simp [h], by simp⟩,
      fun i hi ↦ Pi.single_eq_of_ne (fun (h : i = i₀) ↦ hi (h ▸ hi₀)) _⟩

/-- Weights on `simplexFace I` sum to `1` over `I`. -/
theorem sum_of_mem_simplexFace {ℓ : ℕ} {I : Finset (Fin ℓ)} {w : Fin ℓ → ℝ}
    (hw : w ∈ simplexFace I) : ∑ i ∈ I, w i = 1 :=
  (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ hw.2 i hi).trans hw.1.2

/-- The tangent subspace `T(Δ_I) = {v ∈ ℝ^ℓ | ∑ v_i = 0 ∧ ∀ i ∉ I, v_i = 0}` of `simplexFace I`. -/
def simplexFaceTangent {ℓ : ℕ} (I : Finset (Fin ℓ)) : Submodule ℝ (Fin ℓ → ℝ) where
  carrier := {v | (∑ i, v i = 0) ∧ ∀ i, i ∉ I → v i = 0}
  add_mem' := fun ha hb ↦ ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1],
    fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨by simp, fun _ _ ↦ rfl⟩
  smul_mem' := fun c _ ha ↦ ⟨by simp [← Finset.mul_sum, ha.1],
    fun i hi ↦ by simp [ha.2 i hi]⟩

/-- Membership characterization for `Multiobjective.simplexFaceTangent`. -/
@[simp, grind =]
theorem mem_simplexFaceTangent_iff {ℓ : ℕ} {I : Finset (Fin ℓ)} {v : Fin ℓ → ℝ} :
    v ∈ simplexFaceTangent I ↔ (∑ i, v i = 0) ∧ ∀ i, i ∉ I → v i = 0 := Iff.rfl

/-- Differences of points in `simplexFace I` belong to `simplexFaceTangent I`. -/
theorem sub_mem_simplexFaceTangent {ℓ : ℕ} {I : Finset (Fin ℓ)} {w₁ w₂ : Fin ℓ → ℝ}
    (h₁ : w₁ ∈ simplexFace I) (h₂ : w₂ ∈ simplexFace I) : w₁ - w₂ ∈ simplexFaceTangent I :=
  ⟨by simp [Finset.sum_sub_distrib, h₁.1.2, h₂.1.2], fun i hi ↦ by simp [h₁.2 i hi, h₂.2 i hi]⟩

/-- Monotonicity of `simplexFaceTangent` under subset inclusion. -/
theorem simplexFaceTangent_mono {ℓ : ℕ} {I J : Finset (Fin ℓ)} (hIJ : I ⊆ J) :
    simplexFaceTangent I ≤ simplexFaceTangent J :=
  fun _ hv ↦ ⟨hv.1, fun i hi ↦ hv.2 i fun hiI ↦ hi (hIJ hiI)⟩

/-- The Pareto set `X^*(f)` of all Pareto-efficient decisions for `f` on `S`. -/
def paretoSet {U ι : Type*} (S : Set U) (f : U → ι → ℝ) : Set U := {x | IsEfficient S f x}

/-- Definitional equality for `Multiobjective.paretoSet`. -/
theorem paretoSet_def {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    paretoSet S f = {x | IsEfficient S f x} := rfl

/-- Membership characterization for `Multiobjective.paretoSet`. -/
@[simp, grind =]
theorem mem_paretoSet_iff {U ι : Type*} {S : Set U} {f : U → ι → ℝ} {x : U} :
    x ∈ paretoSet S f ↔ IsEfficient S f x := Iff.rfl

/-- Every point of `paretoSet S f` belongs to the feasible set `S`. -/
theorem paretoSet_subset {U ι : Type*} (S : Set U) (f : U → ι → ℝ) : paretoSet S f ⊆ S :=
  fun _ hx ↦ hx.mem

/-- Subproblem objective `f_I : U → ↥I → ℝ` restricting `f` to the criterion subset `I`. -/
def subproblemObj {U : Type*} {ℓ : ℕ} (f : U → Fin ℓ → ℝ) (I : Finset (Fin ℓ)) : U → ↥I → ℝ :=
  fun x i ↦ f x i.val

/-- Definitional equality for `Multiobjective.subproblemObj`. -/
theorem subproblemObj_def {U : Type*} {ℓ : ℕ} (f : U → Fin ℓ → ℝ) (I : Finset (Fin ℓ)) :
    subproblemObj f I = fun x i ↦ f x i.val := rfl

/-- Evaluation of `Multiobjective.subproblemObj` at a decision `x` and criterion `i : ↥I`. -/
@[simp, grind =]
theorem subproblemObj_apply {U : Type*} {ℓ : ℕ} (f : U → Fin ℓ → ℝ) (I : Finset (Fin ℓ))
    (x : U) (i : ↥I) : subproblemObj f I x i = f x i.val := rfl

/-- The full subproblem `subproblemObj f Finset.univ` has the same Pareto set as `f`. -/
@[simp, grind =]
theorem paretoSet_subproblemObj_univ {U : Type*} {ℓ : ℕ} (S : Set U) (f : U → Fin ℓ → ℝ) :
    paretoSet S (subproblemObj f Finset.univ) = paretoSet S f := by
  ext x
  exact isEfficient_comp_right_equiv
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (S := S) (J := f) (uStar := x)

end SimplexFaces

/-! ### `C^r` maps, diffeomorphisms on simplex faces, and `C^r` (weak) simpliciality -/

section SimplicialityDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `g : (Fin ℓ → ℝ) → F` is a `C^r` map on `simplexFace I` (`r : ℕ∞`): continuous on
`simplexFace I` when `r = 0`, and agreeing on `simplexFace I` with a `C^r` map on an open
neighborhood of `simplexFace I` when `1 ≤ r` (including `r = ⊤`). -/
def IsCrMapOnSimplexFace {ℓ : ℕ} (r : ℕ∞) (I : Finset (Fin ℓ)) (g : (Fin ℓ → ℝ) → F) : Prop :=
  if r = 0 then ContinuousOn g (simplexFace I)
  else ∃ U : Set (Fin ℓ → ℝ), IsOpen U ∧ simplexFace I ⊆ U ∧
    ∃ G : (Fin ℓ → ℝ) → F, Set.EqOn G g (simplexFace I) ∧ ContDiffOn ℝ (r : WithTop ℕ∞) G U

/-- Definitional equality for `Multiobjective.IsCrMapOnSimplexFace`. -/
theorem isCrMapOnSimplexFace_def {ℓ : ℕ} (r : ℕ∞) (I : Finset (Fin ℓ)) (g : (Fin ℓ → ℝ) → F) :
    IsCrMapOnSimplexFace r I g =
      if r = 0 then ContinuousOn g (simplexFace I)
      else ∃ U : Set (Fin ℓ → ℝ), IsOpen U ∧ simplexFace I ⊆ U ∧
        ∃ G : (Fin ℓ → ℝ) → F, Set.EqOn G g (simplexFace I) ∧
          ContDiffOn ℝ (r : WithTop ℕ∞) G U := rfl

/-- At `r = 0`, `IsCrMapOnSimplexFace 0 I g` reduces to `ContinuousOn g (simplexFace I)`. -/
@[simp]
theorem isCrMapOnSimplexFace_zero_iff {ℓ : ℕ} {I : Finset (Fin ℓ)} {g : (Fin ℓ → ℝ) → F} :
    IsCrMapOnSimplexFace 0 I g ↔ ContinuousOn g (simplexFace I) := by simp [IsCrMapOnSimplexFace]

/-- Every `C^r` map on `simplexFace I` is continuous on `simplexFace I`. -/
theorem IsCrMapOnSimplexFace.continuousOn {ℓ : ℕ} {r : ℕ∞} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} (hg : IsCrMapOnSimplexFace r I g) : ContinuousOn g (simplexFace I) := by
  by_cases hr : r = 0
  · subst hr; exact isCrMapOnSimplexFace_zero_iff.mp hg
  · simp only [IsCrMapOnSimplexFace, hr, ↓reduceIte] at hg
    obtain ⟨U, _, hIU, G, hEq, hG⟩ := hg
    exact (hG.continuousOn.mono hIU).congr fun w hw ↦ (hEq hw).symm

/-- Lowering the regularity index `r₁ ≤ r₂` preserves `IsCrMapOnSimplexFace`. -/
theorem IsCrMapOnSimplexFace.of_le {ℓ : ℕ} {r₁ r₂ : ℕ∞} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} (hg : IsCrMapOnSimplexFace r₂ I g) (hle : r₁ ≤ r₂) :
    IsCrMapOnSimplexFace r₁ I g := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁; exact isCrMapOnSimplexFace_zero_iff.mpr hg.continuousOn
  · have hr₂ : r₂ ≠ 0 := fun h ↦ hr₁ (le_antisymm (hle.trans_eq h) zero_le)
    simp only [IsCrMapOnSimplexFace, hr₁, hr₂, ↓reduceIte] at hg ⊢
    obtain ⟨U, hU, hIU, G, hEq, hG⟩ := hg
    exact ⟨U, hU, hIU, G, hEq, hG.of_le (WithTop.coe_le_coe.mpr hle)⟩

/-- Restricting a `C^r` map to a subface `I ⊆ J` preserves `IsCrMapOnSimplexFace`. -/
theorem IsCrMapOnSimplexFace.mono_face {ℓ : ℕ} {r : ℕ∞} {I J : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} (hg : IsCrMapOnSimplexFace r J g) (hIJ : I ⊆ J) :
    IsCrMapOnSimplexFace r I g := by
  by_cases hr : r = 0
  · subst hr
    exact isCrMapOnSimplexFace_zero_iff.mpr
      ((isCrMapOnSimplexFace_zero_iff.mp hg).mono (simplexFace_mono hIJ))
  · simp only [IsCrMapOnSimplexFace, hr, ↓reduceIte] at hg ⊢
    obtain ⟨U, hU, hJU, G, hEq, hG⟩ := hg
    exact ⟨U, hU, (simplexFace_mono hIJ).trans hJU, G, hEq.mono (simplexFace_mono hIJ), hG⟩

/-- `g : (Fin ℓ → ℝ) → F` is a `C^r` immersion on `simplexFace I` (`r : ℕ∞`): continuous on
`simplexFace I` when `r = 0`, and admitting a `C^r` extension `G` on an open neighborhood `U` of
`simplexFace I` whose derivative at every `w ∈ simplexFace I` is injective on
`simplexFaceTangent I` when `1 ≤ r`. -/
def IsCrImmersionOnSimplexFace {ℓ : ℕ} (r : ℕ∞) (I : Finset (Fin ℓ))
    (g : (Fin ℓ → ℝ) → F) : Prop :=
  if r = 0 then ContinuousOn g (simplexFace I)
  else ∃ U : Set (Fin ℓ → ℝ), IsOpen U ∧ simplexFace I ⊆ U ∧
    ∃ G : (Fin ℓ → ℝ) → F, Set.EqOn G g (simplexFace I) ∧ ContDiffOn ℝ (r : WithTop ℕ∞) G U ∧
      ∀ w ∈ simplexFace I, ∀ v ∈ simplexFaceTangent I, fderiv ℝ G w v = 0 → v = 0

/-- Definitional equality for `Multiobjective.IsCrImmersionOnSimplexFace`. -/
theorem isCrImmersionOnSimplexFace_def {ℓ : ℕ} (r : ℕ∞) (I : Finset (Fin ℓ))
    (g : (Fin ℓ → ℝ) → F) :
    IsCrImmersionOnSimplexFace r I g =
      if r = 0 then ContinuousOn g (simplexFace I)
      else ∃ U : Set (Fin ℓ → ℝ), IsOpen U ∧ simplexFace I ⊆ U ∧
        ∃ G : (Fin ℓ → ℝ) → F, Set.EqOn G g (simplexFace I) ∧
          ContDiffOn ℝ (r : WithTop ℕ∞) G U ∧
          ∀ w ∈ simplexFace I, ∀ v ∈ simplexFaceTangent I, fderiv ℝ G w v = 0 → v = 0 := rfl

/-- At `r = 0`, `IsCrImmersionOnSimplexFace 0 I g` reduces to `ContinuousOn g (simplexFace I)`. -/
@[simp]
theorem isCrImmersionOnSimplexFace_zero_iff {ℓ : ℕ} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} :
    IsCrImmersionOnSimplexFace 0 I g ↔ ContinuousOn g (simplexFace I) := by
  simp [IsCrImmersionOnSimplexFace]

/-- Every `C^r` immersion on `simplexFace I` is a `C^r` map on `simplexFace I`. -/
theorem IsCrImmersionOnSimplexFace.isCrMapOnSimplexFace {ℓ : ℕ} {r : ℕ∞} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} (hg : IsCrImmersionOnSimplexFace r I g) :
    IsCrMapOnSimplexFace r I g := by
  by_cases hr : r = 0
  · subst hr; exact isCrMapOnSimplexFace_zero_iff.mpr (isCrImmersionOnSimplexFace_zero_iff.mp hg)
  · simp only [IsCrImmersionOnSimplexFace, IsCrMapOnSimplexFace, hr, ↓reduceIte] at hg ⊢
    obtain ⟨U, hU, hIU, G, hEq, hG, -⟩ := hg; exact ⟨U, hU, hIU, G, hEq, hG⟩

/-- Lowering the regularity index `r₁ ≤ r₂` preserves `IsCrImmersionOnSimplexFace`. -/
theorem IsCrImmersionOnSimplexFace.of_le {ℓ : ℕ} {r₁ r₂ : ℕ∞} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} (hg : IsCrImmersionOnSimplexFace r₂ I g) (hle : r₁ ≤ r₂) :
    IsCrImmersionOnSimplexFace r₁ I g := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁; exact isCrImmersionOnSimplexFace_zero_iff.mpr hg.isCrMapOnSimplexFace.continuousOn
  · have hr₂ : r₂ ≠ 0 := fun h ↦ hr₁ (le_antisymm (hle.trans_eq h) zero_le)
    simp only [IsCrImmersionOnSimplexFace, hr₁, hr₂, ↓reduceIte] at hg ⊢
    obtain ⟨U, hU, hIU, G, hEq, hG, hinj⟩ := hg
    exact ⟨U, hU, hIU, G, hEq, hG.of_le (WithTop.coe_le_coe.mpr hle), hinj⟩

/-- `g : (Fin ℓ → ℝ) → F` is a `C^r` diffeomorphism from `simplexFace I` onto `V ⊆ F`:
it is a `C^r` immersion on `simplexFace I`, maps `simplexFace I` onto `V`, and induces a
homeomorphism `simplexFace I ≃ₜ V`. -/
def IsCrDiffeoOntoFromSimplexFace {ℓ : ℕ} (r : ℕ∞) (I : Finset (Fin ℓ))
    (g : (Fin ℓ → ℝ) → F) (V : Set F) : Prop :=
  IsCrImmersionOnSimplexFace r I g ∧ g '' simplexFace I = V ∧
    ∃ e : simplexFace I ≃ₜ V, ∀ w : simplexFace I, (e w : F) = g w

/-- Definitional equality for `Multiobjective.IsCrDiffeoOntoFromSimplexFace`. -/
theorem isCrDiffeoOntoFromSimplexFace_def {ℓ : ℕ} (r : ℕ∞) (I : Finset (Fin ℓ))
    (g : (Fin ℓ → ℝ) → F) (V : Set F) :
    IsCrDiffeoOntoFromSimplexFace r I g V =
      (IsCrImmersionOnSimplexFace r I g ∧ g '' simplexFace I = V ∧
        ∃ e : simplexFace I ≃ₜ V, ∀ w : simplexFace I, (e w : F) = g w) := rfl

/-- Lowering the regularity index `r₁ ≤ r₂` preserves `IsCrDiffeoOntoFromSimplexFace`. -/
theorem IsCrDiffeoOntoFromSimplexFace.of_le {ℓ : ℕ} {r₁ r₂ : ℕ∞} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} {V : Set F}
    (hg : IsCrDiffeoOntoFromSimplexFace r₂ I g V) (hle : r₁ ≤ r₂) :
    IsCrDiffeoOntoFromSimplexFace r₁ I g V := ⟨hg.1.of_le hle, hg.2⟩

/-- Because `simplexFace I` is compact and `F` is Hausdorff, any injective `C^r` immersion
mapping `simplexFace I` onto `V` is a `C^r` diffeomorphism onto `V`. -/
theorem isCrDiffeoOntoFromSimplexFace_of_injOn {ℓ : ℕ} {r : ℕ∞} {I : Finset (Fin ℓ)}
    {g : (Fin ℓ → ℝ) → F} {V : Set F}
    (himm : IsCrImmersionOnSimplexFace r I g) (himg : g '' simplexFace I = V)
    (hinj : Set.InjOn g (simplexFace I)) : IsCrDiffeoOntoFromSimplexFace r I g V := by
  refine ⟨himm, himg, ?_⟩
  have : CompactSpace (simplexFace I) := isCompact_iff_compactSpace.mp (isCompact_simplexFace I)
  let fsub : simplexFace I → V := fun w ↦ ⟨g w.val, himg ▸ ⟨w.val, w.property, rfl⟩⟩
  have hbij : Function.Bijective fsub :=
    ⟨fun w₁ w₂ h ↦ Subtype.ext (hinj w₁.property w₂.property (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ ↦ by obtain ⟨w, hw, rfl⟩ := himg ▸ hy; exact ⟨⟨w, hw⟩, rfl⟩⟩
  have hcont : Continuous fsub :=
    (himm.isCrMapOnSimplexFace.continuousOn.comp_continuous continuous_subtypeVal
      (fun w ↦ w.property)).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fsub hbij) hcont, fun _ ↦ rfl⟩

/-- The multiobjective problem of minimizing `f : E → Fin ℓ → ℝ` on `S : Set E` is `C^r` weakly
simplicial (`r : ℕ∞`) if there exists a `C^r` map `Φ` on `stdSimplexSet ℓ` with
`Φ '' simplexFace I = paretoSet S (subproblemObj f I)` for every nonempty `I : Finset (Fin ℓ)`. -/
def IsCrWeaklySimplicial {ℓ : ℕ} (r : ℕ∞) (S : Set E) (f : E → Fin ℓ → ℝ) : Prop :=
  ∃ Φ : (Fin ℓ → ℝ) → E, IsCrMapOnSimplexFace r Finset.univ Φ ∧
    ∀ I : Finset (Fin ℓ), I.Nonempty → Φ '' simplexFace I = paretoSet S (subproblemObj f I)

/-- Definitional equality for `Multiobjective.IsCrWeaklySimplicial`. -/
theorem isCrWeaklySimplicial_def {ℓ : ℕ} (r : ℕ∞) (S : Set E) (f : E → Fin ℓ → ℝ) :
    IsCrWeaklySimplicial r S f =
      (∃ Φ : (Fin ℓ → ℝ) → E, IsCrMapOnSimplexFace r Finset.univ Φ ∧
        ∀ I : Finset (Fin ℓ), I.Nonempty →
          Φ '' simplexFace I = paretoSet S (subproblemObj f I)) := rfl

/-- Monotonicity of `IsCrWeaklySimplicial` under lowering regularity `r₁ ≤ r₂`. -/
theorem IsCrWeaklySimplicial.mono_regularity {ℓ : ℕ} {r₁ r₂ : ℕ∞} {S : Set E}
    {f : E → Fin ℓ → ℝ} (h : IsCrWeaklySimplicial r₂ S f) (hle : r₁ ≤ r₂) :
    IsCrWeaklySimplicial r₁ S f :=
  let ⟨Φ, hΦ, himg⟩ := h; ⟨Φ, hΦ.of_le hle, himg⟩

/-- The multiobjective problem of minimizing `f : E → Fin ℓ → ℝ` on `S : Set E` is `C^r`
simplicial (`r : ℕ∞`) if there exists a `C^r` map `Φ` on `stdSimplexSet ℓ` such that for every
nonempty `I : Finset (Fin ℓ)`, both `Φ` (onto `paretoSet S (subproblemObj f I)`) and `f ∘ Φ`
(onto `f '' paretoSet S (subproblemObj f I)`) are `C^r` diffeomorphisms from `simplexFace I`. -/
def IsCrSimplicial {ℓ : ℕ} (r : ℕ∞) (S : Set E) (f : E → Fin ℓ → ℝ) : Prop :=
  ∃ Φ : (Fin ℓ → ℝ) → E, IsCrMapOnSimplexFace r Finset.univ Φ ∧
    ∀ I : Finset (Fin ℓ), I.Nonempty →
      IsCrDiffeoOntoFromSimplexFace r I Φ (paretoSet S (subproblemObj f I)) ∧
      IsCrDiffeoOntoFromSimplexFace r I (f ∘ Φ) (f '' paretoSet S (subproblemObj f I))

/-- Definitional equality for `Multiobjective.IsCrSimplicial`. -/
theorem isCrSimplicial_def {ℓ : ℕ} (r : ℕ∞) (S : Set E) (f : E → Fin ℓ → ℝ) :
    IsCrSimplicial r S f =
      (∃ Φ : (Fin ℓ → ℝ) → E, IsCrMapOnSimplexFace r Finset.univ Φ ∧
        ∀ I : Finset (Fin ℓ), I.Nonempty →
          IsCrDiffeoOntoFromSimplexFace r I Φ (paretoSet S (subproblemObj f I)) ∧
          IsCrDiffeoOntoFromSimplexFace r I (f ∘ Φ) (f '' paretoSet S (subproblemObj f I))) := rfl

/-- Every `C^r` simplicial problem is `C^r` weakly simplicial. -/
theorem IsCrSimplicial.isCrWeaklySimplicial {ℓ : ℕ} {r : ℕ∞} {S : Set E} {f : E → Fin ℓ → ℝ}
    (h : IsCrSimplicial r S f) : IsCrWeaklySimplicial r S f :=
  let ⟨Φ, hΦ, hdiff⟩ := h; ⟨Φ, hΦ, fun I hI ↦ (hdiff I hI).1.2.1⟩

/-- Monotonicity of `IsCrSimplicial` under lowering regularity `r₁ ≤ r₂`. -/
theorem IsCrSimplicial.mono_regularity {ℓ : ℕ} {r₁ r₂ : ℕ∞} {S : Set E} {f : E → Fin ℓ → ℝ}
    (h : IsCrSimplicial r₂ S f) (hle : r₁ ≤ r₂) : IsCrSimplicial r₁ S f :=
  let ⟨Φ, hΦ, hdiff⟩ := h
  ⟨Φ, hΦ.of_le hle, fun I hI ↦ ⟨(hdiff I hI).1.of_le hle, (hdiff I hI).2.of_le hle⟩⟩

/-- A `C^r` simplicial problem with `1 ≤ ℓ` has its Pareto set homeomorphic to
`stdSimplexSet ℓ`. -/
theorem IsCrSimplicial.homeomorph_paretoSet {ℓ : ℕ} {r : ℕ∞} {S : Set E} {f : E → Fin ℓ → ℝ}
    (hℓ : 1 ≤ ℓ) (h : IsCrSimplicial r S f) : Nonempty (stdSimplexSet ℓ ≃ₜ paretoSet S f) := by
  obtain ⟨Φ, -, hdiff⟩ := h
  obtain ⟨e, -⟩ := (hdiff Finset.univ ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩).1.2.2
  rw [simplexFace_univ, paretoSet_subproblemObj_univ] at e; exact ⟨e⟩

/-- For a `C^r` simplicial problem with `1 ≤ ℓ`, `f` restricts to a homeomorphism from
`paretoSet S f` onto the Pareto front `f '' paretoSet S f`. -/
theorem IsCrSimplicial.homeomorph_paretoFront {ℓ : ℕ} {r : ℕ∞} {S : Set E} {f : E → Fin ℓ → ℝ}
    (hℓ : 1 ≤ ℓ) (h : IsCrSimplicial r S f) :
    ∃ e : paretoSet S f ≃ₜ f '' paretoSet S f, ∀ x : paretoSet S f, (e x : Fin ℓ → ℝ) = f x := by
  obtain ⟨Φ, -, hdiff⟩ := h
  obtain ⟨⟨-, -, e₁, he₁⟩, ⟨-, -, e₂, he₂⟩⟩ := hdiff Finset.univ ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hcast := paretoSet_subproblemObj_univ S f
  let eX := e₁.trans (Homeomorph.setCongr hcast)
  let eY := e₂.trans (Homeomorph.setCongr (congrArg (f '' ·) hcast))
  refine ⟨eX.symm.trans eY, fun x ↦ ?_⟩
  have hval : Φ (eX.symm x).val = x.val := by
    have h1 : (e₁ (eX.symm x) : E) = x.val := congrArg Subtype.val (eX.apply_symm_apply x)
    rwa [he₁] at h1
  change (e₂ (eX.symm x) : Fin ℓ → ℝ) = f x.val
  rw [he₂, Function.comp_apply, hval]

end SimplicialityDefs

/-! ### Strong convexity, linear perturbations, and weighted-sum scalarization -/

section StrongConvexity

private lemma weightedObj_eq_subproblemObj {U : Type*} {ℓ : ℕ} (f : U → Fin ℓ → ℝ)
    {I : Finset (Fin ℓ)} {w : Fin ℓ → ℝ} (hw : w ∈ simplexFace I) (x : U) :
    weightedObj w f x = weightedObj (fun i : ↥I ↦ w i.val) (subproblemObj f I) x := by
  simp only [weightedObj_apply, subproblemObj_apply]
  rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ by simp [hw.2 i hi]),
    ← Finset.sum_attach I (fun i ↦ w i * f x i)]
  rfl

/-- The unique global minimizer `x*(w)` of `weightedObj w f` on `Set.univ` (defaulting to `0` if
no unique minimizer exists). -/
noncomputable def weightedMinimizer {E : Type*} [Zero E] {ℓ : ℕ} (f : E → Fin ℓ → ℝ)
    (w : Fin ℓ → ℝ) : E := by
  classical
  exact if h : ∃! x : E, IsMinOn (weightedObj w f) Set.univ x then Classical.choose h else 0

/-- Characterization of `weightedMinimizer` when a unique global minimizer exists. -/
theorem weightedMinimizer_eq_choose {E : Type*} [Zero E] {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    {w : Fin ℓ → ℝ} (h : ∃! x : E, IsMinOn (weightedObj w f) Set.univ x) :
    weightedMinimizer f w = Classical.choose h := by
  classical simp [weightedMinimizer, h]

/-- `weightedMinimizer f w` defaults to `0` when no unique global minimizer exists. -/
theorem weightedMinimizer_eq_zero_of_not_existsUnique {E : Type*} [Zero E] {ℓ : ℕ}
    {f : E → Fin ℓ → ℝ} {w : Fin ℓ → ℝ}
    (h : ¬ ∃! x : E, IsMinOn (weightedObj w f) Set.univ x) :
    weightedMinimizer f w = 0 := by
  classical simp [weightedMinimizer, h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector-valued map `f : E → Fin ℓ → ℝ` is strongly convex on `S : Set E` if every
coordinate `x ↦ f x i` is `α`-strongly convex on `S` for some `α > 0`. -/
def IsStronglyConvexMap {ℓ : ℕ} (S : Set E) (f : E → Fin ℓ → ℝ) : Prop :=
  ∀ i, ∃ α > 0, StrongConvexOn S α (fun x ↦ f x i)

/-- Definitional equality for `Multiobjective.IsStronglyConvexMap`. -/
theorem isStronglyConvexMap_def {ℓ : ℕ} (S : Set E) (f : E → Fin ℓ → ℝ) :
    IsStronglyConvexMap S f = ∀ i, ∃ α > 0, StrongConvexOn S α (fun x ↦ f x i) := rfl

/-- Coordinatewise characterization of `Multiobjective.IsStronglyConvexMap`. -/
@[simp, grind =]
theorem isStronglyConvexMap_iff {ℓ : ℕ} {S : Set E} {f : E → Fin ℓ → ℝ} :
    IsStronglyConvexMap S f ↔ ∀ i, ∃ α > 0, StrongConvexOn S α (fun x ↦ f x i) := Iff.rfl

/-- Characterization of strong convexity in a real inner product space: `g` is `α`-strongly convex
on `S` if and only if `x ↦ g x - (α / 2) * ‖x‖ ^ 2` is convex on `S`. -/
theorem strongConvexOn_iff_convex_sub_half_norm_sq {S : Set E} {α : ℝ} {g : E → ℝ} :
    StrongConvexOn S α g ↔ ConvexOn ℝ S (fun x ↦ g x - α / 2 * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex

/-- Coordinatewise characterization of `IsStronglyConvexMap` via subtracting quadratic norms. -/
theorem isStronglyConvexMap_iff_convex_sub_half_norm_sq {ℓ : ℕ} {S : Set E} {f : E → Fin ℓ → ℝ} :
    IsStronglyConvexMap S f ↔
      ∀ i, ∃ α > 0, ConvexOn ℝ S (fun x ↦ f x i - α / 2 * ‖x‖ ^ 2) := by
  simp only [isStronglyConvexMap_iff, strongConvexOn_iff_convex_sub_half_norm_sq]

/-- Adding any continuous linear map `π : E →L[ℝ] (Fin ℓ → ℝ)` preserves strong convexity. -/
theorem IsStronglyConvexMap.add_continuousLinearMap {ℓ : ℕ} {S : Set E} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap S f) (π : E →L[ℝ] (Fin ℓ → ℝ)) :
    IsStronglyConvexMap S (fun x ↦ f x + π x) := fun i ↦ by
  obtain ⟨α, hα, hsc⟩ := hf i
  refine ⟨α, hα, strongConvexOn_iff_convex.mpr ?_⟩
  have hconv := strongConvexOn_iff_convex.mp hsc
  have hlin : ConvexOn ℝ S (fun x ↦ π x i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i).comp π).toLinearMap.convexOn
      hconv.1
  convert hconv.add hlin using 1; ext x; simp only [Pi.add_apply]; ring

/-- A strongly convex map on `Set.univ` with `1 ≤ ℓ` admits a uniform positive modulus `α > 0`. -/
theorem IsStronglyConvexMap.exists_uniform_modulus {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hℓ : 1 ≤ ℓ) :
    ∃ α > 0, ∀ i, StrongConvexOn Set.univ α (fun x ↦ f x i) := by
  choose α hα_pos hα_sc using hf
  have hne : (Finset.univ.image α).Nonempty := ⟨α ⟨0, hℓ⟩, Finset.mem_image_of_mem _ (by simp)⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨(Finset.univ.image α).min' hne, hi₀ ▸ hα_pos i₀, fun i ↦
    (hα_sc i).mono (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

/-- Every simplex-weighted scalarization `weightedObj w f` of a strongly convex map `f` is
strongly convex with any uniform modulus `α`. -/
theorem strongConvexOn_weightedObj_of_forall {ℓ : ℕ} {f : E → Fin ℓ → ℝ} {α : ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ α (fun x ↦ f x i)) {w : Fin ℓ → ℝ}
    (hw : w ∈ stdSimplexSet ℓ) : StrongConvexOn Set.univ α (weightedObj w f) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : ∀ z : E, weightedObj w f z - α / 2 * ‖z‖ ^ 2 =
      ∑ i : Fin ℓ, w i * (f z i - α / 2 * ‖z‖ ^ 2) := fun z ↦ by
    simp only [weightedObj_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
  dsimp only
  rw [hid (a • x + b • y), smul_eq_mul, smul_eq_mul, hid x, hid y]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    ((strongConvexOn_iff_convex.mp (hf i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
    (hw.1 i)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma quarter_mul_norm_sub_sq_le_of_isMinOn {g : E → ℝ} {α : ℝ}
    (hg : StrongConvexOn Set.univ α g) {xstar : E} (hmin : IsMinOn g Set.univ xstar) (y : E) :
    α / 4 * ‖y - xstar‖ ^ 2 ≤ g y - g xstar := by
  have hconv := hg.2 (Set.mem_univ xstar) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hle : g xstar ≤ g ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • y) := hmin (Set.mem_univ _)
  simp only [smul_eq_mul, norm_sub_rev xstar y] at hconv; linarith

section FiniteDimScalarization

variable [FiniteDimensional ℝ E]

/-- For a strongly convex `f` and `w ∈ stdSimplexSet ℓ`, `weightedObj w f` has a unique global
minimizer on `Set.univ`. -/
theorem existsUnique_isMinOn_weightedObj {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) :
    ∃! x : E, IsMinOn (weightedObj w f) Set.univ x := by
  obtain ⟨α, hα, hsc⟩ := hf.exists_uniform_modulus (stdSimplexSet_nonempty_iff.mp ⟨w, hw⟩)
  exact existsUnique_isMinOn_of_strongConvexOn hα (strongConvexOn_weightedObj_of_forall hsc hw)

/-- `weightedMinimizer f w` globally minimizes `weightedObj w f` on `Set.univ`. -/
theorem isMinOn_weightedMinimizer {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) :
    IsMinOn (weightedObj w f) Set.univ (weightedMinimizer f w) := by
  have hex := existsUnique_isMinOn_weightedObj hf hw
  rw [weightedMinimizer_eq_choose hex]; exact (Classical.choose_spec hex).1

/-- Any global minimizer of `weightedObj w f` equals `weightedMinimizer f w`. -/
theorem weightedMinimizer_eq_of_isMinOn {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ)
    {x : E} (hx : IsMinOn (weightedObj w f) Set.univ x) : weightedMinimizer f w = x := by
  have hex := existsUnique_isMinOn_weightedObj hf hw
  rw [weightedMinimizer_eq_choose hex]; exact ((Classical.choose_spec hex).2 x hx).symm

/-- Every `weightedMinimizer f w` (`w ∈ stdSimplexSet ℓ`) belongs to `paretoSet Set.univ f`. -/
theorem weightedMinimizer_mem_paretoSet {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) :
    weightedMinimizer f w ∈ paretoSet Set.univ f :=
  isEfficient_of_unique_isMinOn_weightedObj (Set.mem_univ _) hw.1
    (isMinOn_weightedMinimizer hf hw) (fun _ _ hy ↦ (weightedMinimizer_eq_of_isMinOn hf hw hy).symm)

/-- Every `weightedMinimizer f w` with `w ∈ simplexFace I` lies in
`paretoSet Set.univ (subproblemObj f I)`. -/
theorem weightedMinimizer_mem_paretoSet_subproblemObj {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {I : Finset (Fin ℓ)} {w : Fin ℓ → ℝ}
    (hw : w ∈ simplexFace I) :
    weightedMinimizer f w ∈ paretoSet Set.univ (subproblemObj f I) := by
  have hmin : IsMinOn (weightedObj (fun i : ↥I ↦ w i.val) (subproblemObj f I)) Set.univ
      (weightedMinimizer f w) := fun y hy ↦ by
    change weightedObj (fun i : ↥I ↦ w i.val) (subproblemObj f I) (weightedMinimizer f w) ≤ _
    rw [← weightedObj_eq_subproblemObj f hw, ← weightedObj_eq_subproblemObj f hw]
    exact isMinOn_weightedMinimizer hf hw.1 hy
  refine isEfficient_of_unique_isMinOn_weightedObj (Set.mem_univ _) (fun i ↦ hw.1.1 i.val) hmin
    fun y _ hy ↦ (weightedMinimizer_eq_of_isMinOn hf hw.1 fun z hz ↦ ?_).symm
  change weightedObj w f y ≤ weightedObj w f z
  rw [weightedObj_eq_subproblemObj f hw, weightedObj_eq_subproblemObj f hw]; exact hy hz

/-- Scalarization characterization of every subproblem Pareto set for a strongly convex map:
for every nonempty `I : Finset (Fin ℓ)`, `paretoSet Set.univ (subproblemObj f I)` is precisely the
image of `simplexFace I` under `weightedMinimizer f`. -/
theorem paretoSet_subproblemObj_eq_image_weightedMinimizer {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {I : Finset (Fin ℓ)} (hI : I.Nonempty) :
    paretoSet Set.univ (subproblemObj f I) = weightedMinimizer f '' simplexFace I := by
  classical
  ext x
  refine ⟨fun hx ↦ ?_, by
    rintro ⟨w, hw, rfl⟩; exact weightedMinimizer_mem_paretoSet_subproblemObj hf hw⟩
  let K : Set (↥I → ℝ) := {z | ∃ y : E, ∀ i : ↥I, f y i.val - f x i.val < z i}
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨y₁, hy₁⟩ z₂ ⟨y₂, hy₂⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, fun i ↦ ?_⟩
    obtain ⟨α, hα, hsc⟩ := hf i.val
    have hle := (hsc.convexOn (fun _ ↦ by positivity)).2 (Set.mem_univ y₁) (Set.mem_univ y₂)
      ha hb hab
    have hlt : a * (f y₁ i.val - f x i.val) + b * (f y₂ i.val - f x i.val) < a * z₁ i +
        b * z₂ i := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'; simpa using hy₂ i
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hy₁ i) ha')
          (mul_le_mul_of_nonneg_left (hy₂ i).le hb)
    have hfx : a * (f y₁ i.val - f x i.val) + b * (f y₂ i.val - f x i.val) =
        a * f y₁ i.val + b * f y₂ i.val - f x i.val := by
      calc _ = a * f y₁ i.val + b * f y₂ i.val - (a + b) * f x i.val := by ring
        _ = _ := by rw [hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle ⊢; linarith
  have hK_open : IsOpen K := by
    rw [show K = ⋃ y : E, ⋂ i : ↥I, {z : ↥I → ℝ | f y i.val - f x i.val < z i} by ext z; simp [K]]
    exact isOpen_iUnion fun y ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_apply i)
  have h0_notMem : (0 : ↥I → ℝ) ∉ K := fun ⟨y, hy⟩ ↦ by
    have : Nonempty ↥I := hI.to_subtype
    exact hx.isWeaklyEfficient.not_stronglyDominates (Set.mem_univ y) fun i ↦
      sub_neg.mp (by simpa using hy i)
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_notMem
  have hL_pos : ∀ z ∈ K, 0 < L z := fun z hz ↦ by simpa using hL z hz
  let c : ↥I → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ z : ↥I → ℝ, L z = ∑ i : ↥I, c i * z i := fun z ↦ by
    conv_lhs => rw [show z = ∑ i : ↥I, z i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  have hc_nn : ∀ i : ↥I, 0 ≤ c i := fun i ↦ by
    by_contra hlt; push Not at hlt
    let ones : ↥I → ℝ := fun _ ↦ 1
    let t : ℝ := (|L ones| + 1) / (-c i)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
    have hpos := hL_pos (ones + t • Pi.single i 1) ⟨x, fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [ones]; linarith
      · simp [ones, Pi.single_eq_of_ne hj]⟩
    rw [map_add, map_smul, smul_eq_mul,
      show t * c i = -(|L ones| + 1) by dsimp [t]; field_simp [hlt.ne]] at hpos
    linarith [le_abs_self (L ones)]
  let Ssum : ℝ := ∑ i : ↥I, c i
  have hS_pos : 0 < Ssum := by simpa [Ssum, hL_eq] using hL_pos (fun _ ↦ 1) ⟨x, fun _ ↦ by norm_num⟩
  let w : Fin ℓ → ℝ := fun j ↦ if hj : j ∈ I then c ⟨j, hj⟩ / Ssum else 0
  have hw_face : w ∈ simplexFace I := by
    refine ⟨⟨fun j ↦ ?_, ?_⟩, fun j hj ↦ by simp [w, hj]⟩
    · by_cases hj : j ∈ I
      · simp only [w, hj, ↓reduceDIte]; exact div_nonneg (hc_nn ⟨j, hj⟩) hS_pos.le
      · simp [w, hj]
    · rw [← Finset.sum_subset (Finset.subset_univ I) (fun j _ hj ↦ by simp [w, hj]),
        ← Finset.sum_attach I w]
      have heq : ∑ j ∈ I.attach, w j.val = ∑ j : ↥I, c j / Ssum :=
        Finset.sum_congr rfl fun j _ ↦ by simp [w, j.property]
      rw [heq, ← Finset.sum_div, div_self hS_pos.ne']
  refine ⟨w, hw_face, weightedMinimizer_eq_of_isMinOn hf hw_face.1 fun y _ ↦ ?_⟩
  change weightedObj w f x ≤ weightedObj w f y
  by_contra hlt; push Not at hlt
  let ε : ℝ := (weightedObj w f x - weightedObj w f y) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hpos := hL_pos (fun i ↦ f y i.val - f x i.val + ε) ⟨y, fun _ ↦ by linarith⟩
  have hterm : ∀ u : E, (∑ i : ↥I, c i * f u i.val) = Ssum * weightedObj w f u := fun u ↦ by
    rw [weightedObj_eq_subproblemObj f hw_face u, weightedObj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [subproblemObj_apply, w, i.property, ↓reduceDIte]
    rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
  rw [hL_eq, show ∑ i : ↥I, c i * (f y i.val - f x i.val + ε) =
      Ssum * (weightedObj w f y - weightedObj w f x + ε) by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hterm y, hterm x]; change Ssum * _ - Ssum * _ + Ssum * ε = _; ring] at hpos
  have hgt := pos_of_mul_pos_right hpos hS_pos.le
  dsimp only [ε] at hgt; linarith

/-- Scalarization characterization of the full Pareto set of a strongly convex map (`1 ≤ ℓ`). -/
theorem paretoSet_eq_image_weightedMinimizer {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hℓ : 1 ≤ ℓ) :
    paretoSet Set.univ f = weightedMinimizer f '' stdSimplexSet ℓ := by
  simpa [simplexFace_univ, paretoSet_subproblemObj_univ] using
    paretoSet_subproblemObj_eq_image_weightedMinimizer hf ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩

/-- Every strongly convex map `f` is injective on every subproblem Pareto set
`paretoSet Set.univ (subproblemObj f I)`. -/
theorem injOn_paretoSet_subproblemObj {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) {I : Finset (Fin ℓ)} (hI : I.Nonempty) :
    Set.InjOn f (paretoSet Set.univ (subproblemObj f I)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [paretoSet_subproblemObj_eq_image_weightedMinimizer hf hI] at hx₁
  obtain ⟨w, hw, rfl⟩ := hx₁
  refine weightedMinimizer_eq_of_isMinOn hf hw.1 fun y hy ↦ ?_
  change weightedObj w f x₂ ≤ weightedObj w f y
  rw [show weightedObj w f x₂ = weightedObj w f (weightedMinimizer f w) by simp [heq]]
  exact isMinOn_weightedMinimizer hf hw.1 hy

private lemma continuous_of_strongConvexOn_univ {g : E → ℝ} {α : ℝ}
    (hg : StrongConvexOn Set.univ α g) : Continuous g := by
  have hφ : Continuous (fun x ↦ g x - α / 2 * ‖x‖ ^ 2) :=
    continuousOn_univ.mp ((strongConvexOn_iff_convex.mp hg).continuousOn isOpen_univ)
  rw [show g = fun x ↦ (g x - α / 2 * ‖x‖ ^ 2) + α / 2 * ‖x‖ ^ 2 by ext x; ring]
  exact hφ.add (continuous_const.mul (continuous_norm.pow 2))

/-- For any strongly convex `f : E → Fin ℓ → ℝ`, `weightedMinimizer f` is continuous on
`stdSimplexSet ℓ`. -/
theorem continuousOn_weightedMinimizer {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) :
    ContinuousOn (weightedMinimizer f) (stdSimplexSet ℓ) := by
  by_cases hℓ : 1 ≤ ℓ
  · obtain ⟨α, hα, hsc⟩ := hf.exists_uniform_modulus hℓ
    choose xi hxi using fun i ↦ (existsUnique_isMinOn_of_strongConvexOn hα (hsc i)).exists
    have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    let cmin : ℝ := Finset.inf' Finset.univ hne (fun i ↦ f (xi i) i - α / 4 * ‖xi i‖ ^ 2)
    let M0 : ℝ := Finset.sup' Finset.univ hne (fun i ↦ f 0 i)
    let R : ℝ := Real.sqrt (max ((M0 - cmin) / (α / 8)) 0)
    have hle_M0 : ∀ i, f 0 i ≤ M0 := fun i ↦
      Finset.le_sup' (f := fun j ↦ f 0 j) (Finset.mem_univ i)
    have hbound : ∀ w ∈ stdSimplexSet ℓ, weightedMinimizer f w ∈ Metric.closedBall (0 : E) R := by
      intro w hw; set x := weightedMinimizer f w
      have hle0 : weightedObj w f x ≤ M0 :=
        (isMinOn_weightedMinimizer hf hw (Set.mem_univ 0)).trans
          ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle_M0 i) (hw.1 i)).trans_eq
            (by rw [← Finset.sum_mul, hw.2, one_mul]))
      have hge : cmin + α / 8 * ‖x‖ ^ 2 ≤ weightedObj w f x := by
        rw [show cmin + α / 8 * ‖x‖ ^ 2 = ∑ i, w i * (cmin + α / 8 * ‖x‖ ^ 2) by
          rw [← Finset.sum_mul, hw.2, one_mul]]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 i)
        have h1 := quarter_mul_norm_sub_sq_le_of_isMinOn (hsc i) (hxi i) x
        have htri : ‖x‖ ≤ ‖x - xi i‖ + ‖xi i‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - xi i) (xi i)
        have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - xi i‖ ^ 2 + 2 * ‖xi i‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x - xi i‖ - ‖xi i‖), norm_nonneg x, norm_nonneg (x - xi i),
            norm_nonneg (xi i)]
        have hc : cmin ≤ f (xi i) i - α / 4 * ‖xi i‖ ^ 2 :=
          Finset.inf'_le (f := fun j ↦ f (xi j) j - α / 4 * ‖xi j‖ ^ 2) (Finset.mem_univ i)
        nlinarith
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt
        (((le_div_iff₀ (by positivity)).mpr (by linarith)).trans (le_max_left _ _))
    choose Bi hBi_nn hBi using fun i ↦
      show ∃ B ≥ 0, ∀ x ∈ Metric.closedBall (0 : E) R, |f x i| ≤ B by
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image
          (continuous_abs.comp (continuous_of_strongConvexOn_univ (hsc i))).continuousOn
        exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
    let B : ℝ := ∑ i : Fin ℓ, Bi i
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hBi_nn i
    rw [Metric.continuousOn_iff]
    intro w₀ hw₀ ε hε
    let δ : ℝ := (α / 2 * ε ^ 2) / (2 * B + 1)
    refine ⟨δ, div_pos (by positivity) (by linarith), fun w hw hdist ↦ ?_⟩
    set x₀ := weightedMinimizer f w₀; set x := weightedMinimizer f w
    have h1 := quarter_mul_norm_sub_sq_le_of_isMinOn
      (strongConvexOn_weightedObj_of_forall hsc hw₀) (isMinOn_weightedMinimizer hf hw₀) x
    have h2 := quarter_mul_norm_sub_sq_le_of_isMinOn
      (strongConvexOn_weightedObj_of_forall hsc hw) (isMinOn_weightedMinimizer hf hw) x₀
    rw [norm_sub_rev x₀ x] at h2
    have hsum_le : α / 2 * ‖x - x₀‖ ^ 2 ≤ ∑ i, (w₀ i - w i) * (f x i - f x₀ i) := by
      have hid : (weightedObj w₀ f x - weightedObj w₀ f x₀) +
          (weightedObj w f x₀ - weightedObj w f x) = ∑ i, (w₀ i - w i) * (f x i - f x₀ i) := by
        simp only [weightedObj_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hrhs_le : ∑ i, (w₀ i - w i) * (f x i - f x₀ i) ≤ 2 * B * ‖w - w₀‖ := by
      calc ∑ i, (w₀ i - w i) * (f x i - f x₀ i)
          ≤ ∑ i, |w₀ i - w i| * |f x i - f x₀ i| :=
            Finset.sum_le_sum fun i _ ↦ by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ i, ‖w - w₀‖ * (2 * Bi i) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul (by rw [abs_sub_comm]; exact norm_le_pi_norm (w - w₀) i)
              (by linarith [abs_sub (f x i) (f x₀ i), hBi i x (hbound w hw),
                hBi i x₀ (hbound w₀ hw₀)]) (abs_nonneg _) (norm_nonneg _)
        _ = 2 * B * ‖w - w₀‖ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; dsimp [B]; ring
    rw [dist_eq_norm] at hdist ⊢
    have hlt : α / 2 * ‖x - x₀‖ ^ 2 < α / 2 * ε ^ 2 :=
      calc α / 2 * ‖x - x₀‖ ^ 2 ≤ (2 * B + 1) * ‖w - w₀‖ := by nlinarith [norm_nonneg (w - w₀)]
        _ < (2 * B + 1) * δ := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = α / 2 * ε ^ 2 := by dsimp [δ]; field_simp [show (2 * B + 1 : ℝ) ≠ 0 by linarith]
    have hsq : ‖x - x₀‖ ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (x - x₀)]
  · have hempty : stdSimplexSet ℓ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hℓ (stdSimplexSet_nonempty_iff.mp ⟨w, hw⟩)
    simp [hempty]

end FiniteDimScalarization

end StrongConvexity

/-! ### Rank condition, implicit-function smoothness, and the Hamada–Ichiki theorem -/

section HamadaIchiki

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev coordProj (ℓ : ℕ) (i : Fin ℓ) : (Fin ℓ → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i

private def weightedLinearMap {ℓ : ℕ} (w : Fin ℓ → ℝ) : (Fin ℓ → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun u ↦ ∑ i, w i * u i
  map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := fun c u ↦ by simp [Finset.mul_sum, mul_left_comm]

private lemma weighted_functional_comp_fderiv_eq_zero {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_diff : Differentiable ℝ f)
    {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) :
    ∀ v : E, ∑ i : Fin ℓ, w i * (fderiv ℝ f (weightedMinimizer f w) v) i = 0 := fun v ↦ by
  set x := weightedMinimizer f w
  have hloc : IsLocalMin (weightedObj w f) x :=
    Filter.Eventually.of_forall fun y ↦ isMinOn_weightedMinimizer hf hw (Set.mem_univ y)
  have hsum : HasFDerivAt (weightedObj w f)
      (∑ i : Fin ℓ, w i • ((coordProj ℓ i).comp (fderiv ℝ f x))) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((coordProj ℓ i).hasFDerivAt.comp x (hf_diff x).hasFDerivAt).const_mul (w i)
  simpa [sum_apply, smul_eq_mul] using DFunLike.congr_fun (hloc.hasFDerivAt_eq_zero hsum) v

private lemma finrank_ker_weightedLinearMap {ℓ : ℕ} {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) :
    Module.finrank ℝ (LinearMap.ker (weightedLinearMap w)) = ℓ - 1 := by
  have hsurj : Function.Surjective (weightedLinearMap w) := fun t ↦
    ⟨fun _ ↦ t, by change ∑ i, w i * t = t; rw [← Finset.sum_mul, hw.2, one_mul]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (weightedLinearMap w)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn
  omega

/-- At every Pareto solution `x ∈ paretoSet Set.univ f` of a differentiable strongly convex map,
the differential `fderiv ℝ f x` has rank at most `ℓ - 1`. -/
theorem finrank_range_fderiv_le_of_mem_paretoSet {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_diff : Differentiable ℝ f)
    (hℓ : 1 ≤ ℓ) {x : E} (hx : x ∈ paretoSet Set.univ f) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ ℓ - 1 := by
  rw [paretoSet_eq_image_weightedMinimizer hf hℓ] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hle : LinearMap.range (fderiv ℝ f (weightedMinimizer f w)).toLinearMap ≤
      LinearMap.ker (weightedLinearMap w) := by
    rintro _ ⟨v, rfl⟩; exact weighted_functional_comp_fderiv_eq_zero hf hf_diff hw v
  exact (Submodule.finrank_mono hle).trans_eq (finrank_ker_weightedLinearMap hw)

private lemma eq_smul_of_weighted_fderiv_zero {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_diff : Differentiable ℝ f)
    {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ)
    (hrank : ℓ - 1 ≤
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f (weightedMinimizer f w)).toLinearMap))
    {v : Fin ℓ → ℝ}
    (hv : ∀ z : E, ∑ i : Fin ℓ, v i * (fderiv ℝ f (weightedMinimizer f w) z) i = 0) :
    ∃ c : ℝ, v = c • w := by
  set x := weightedMinimizer f w
  have hle : LinearMap.range (fderiv ℝ f x).toLinearMap ≤ LinearMap.ker (weightedLinearMap w) := by
    rintro _ ⟨z, rfl⟩; exact weighted_functional_comp_fderiv_eq_zero hf hf_diff hw z
  have hker_eq : LinearMap.range (fderiv ℝ f x).toLinearMap =
      LinearMap.ker (weightedLinearMap w) :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_ker_weightedLinearMap hw]; exact hrank)
  have hker : LinearMap.ker (weightedLinearMap w) ≤ LinearMap.ker (weightedLinearMap v) := by
    rw [← hker_eq]; rintro _ ⟨z, rfl⟩; exact hv z
  let ones : Fin ℓ → ℝ := fun _ ↦ 1
  have hones : weightedLinearMap w ones = 1 := by change ∑ i, w i * 1 = 1; simp [hw.2]
  refine ⟨weightedLinearMap v ones, funext fun i ↦ ?_⟩
  let ei : Fin ℓ → ℝ := Pi.single i 1
  have h0 : weightedLinearMap v (ei - weightedLinearMap w ei • ones) = 0 :=
    hker (by simp [LinearMap.mem_ker, hones])
  have hei_w : weightedLinearMap w ei = w i := by
    change ∑ j, w j * (Pi.single i (1 : ℝ) : Fin ℓ → ℝ) j = w i; simp [Pi.single_apply]
  have hei_v : weightedLinearMap v ei = v i := by
    change ∑ j, v j * (Pi.single i (1 : ℝ) : Fin ℓ → ℝ) j = v i; simp [Pi.single_apply]
  simp only [map_sub, map_smul, smul_eq_mul, hei_w, hei_v, sub_eq_zero] at h0
  simp only [Pi.smul_apply, smul_eq_mul]; linarith

/-- Under the rank condition `ℓ - 1 ≤ finrank (range (fderiv ℝ f x))` on `paretoSet Set.univ f`,
`weightedMinimizer f` is injective on `stdSimplexSet ℓ`. -/
theorem injOn_weightedMinimizer_of_le_finrank {ℓ : ℕ} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_diff : Differentiable ℝ f)
    (hrank : ∀ x ∈ paretoSet Set.univ f,
      ℓ - 1 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)) :
    Set.InjOn (weightedMinimizer f) (stdSimplexSet ℓ) := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨c, hc⟩ := eq_smul_of_weighted_fderiv_zero hf hf_diff hw₁
    (hrank _ (weightedMinimizer_mem_paretoSet hf hw₁)) fun z ↦ by
      rw [heq]; exact weighted_functional_comp_fderiv_eq_zero hf hf_diff hw₂ z
  have hsum : ∑ i : Fin ℓ, w₂ i = c * ∑ i : Fin ℓ, w₁ i := by rw [hc]; simp [Finset.mul_sum]
  rw [hw₁.2, hw₂.2, mul_one] at hsum; rw [hc, ← hsum, one_smul]

private lemma two_le_of_one_le_ne_one {r : ℕ∞} (hr : 1 ≤ r) (hr1 : r ≠ 1) : 2 ≤ r := by
  cases r with
  | top => simp
  | coe k =>
    have hk1 : 1 ≤ k := by exact_mod_cast hr
    have hkne : k ≠ 1 := fun h ↦ hr1 (by simp [h])
    exact_mod_cast (show 2 ≤ k by omega)

private lemma enat_sub_one_ne_zero {r : ℕ∞} (hr : 2 ≤ r) :
    ((r - 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  cases r with
  | top => simp
  | coe k =>
    have hk : 2 ≤ k := by exact_mod_cast hr
    change (((k - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0
    intro h
    have hk0 : k - 1 = 0 := by exact_mod_cast h
    omega

private lemma contDiff_gradient_coord {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f) (hr : 2 ≤ r) (i : Fin ℓ) :
    ContDiff ℝ ((r - 1 : ℕ∞) : WithTop ℕ∞) (fun x ↦ gradient (fun y ↦ f y i) x) := by
  have hle : ((r - 1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (r : WithTop ℕ∞) := by
    cases r with
    | top => simp
    | coe k =>
      have hk : 2 ≤ k := by exact_mod_cast hr
      exact_mod_cast (show (k - 1 : ℕ) + 1 ≤ k by omega)
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (((coordProj ℓ i).contDiff.comp hf_cd).fderiv_right hle)

private lemma strongMonotone_hessian_coord {g : E → ℝ} {α : ℝ}
    (hg_sc : StrongConvexOn Set.univ α g) (hg_cd : ContDiff ℝ 2 g) (x v : E) :
    α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g) x v, v⟫ := by
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hg_cd.differentiable (by decide) z).hasGradientAt)).mp hg_sc
  have hgrad_cd : ContDiff ℝ 1 (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hg_cd.fderiv_right (by norm_num))
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) x) ((fun t : ℝ ↦ x + t • v) 0) := by
    simpa using (hgrad_cd.differentiable (by decide) x).hasFDerivAt
  have hline : HasDerivAt (gradient g ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ (gradient g) x v) 0 :=
    hfd.comp_hasDerivAt 0 hcurve
  have htend : Filter.Tendsto (fun t : ℝ ↦ ⟪slope (fun s ↦ gradient g (x + s • v)) 0 t, v⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪fderiv ℝ (gradient g) x v, v⟫) :=
    ((continuous_id.inner continuous_const).tendsto _).comp
      ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hline.hasDerivWithinAt)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hm := hmono x (Set.mem_univ _) (x + t • v) (Set.mem_univ _)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hm
  simp only [slope_def_module, sub_zero, zero_smul, add_zero, real_inner_smul_left]
  rw [← mul_le_mul_iff_right₀ (mul_pos ht ht),
    show t * t * (t⁻¹ * ⟪gradient g (x + t • v) - gradient g x, v⟫) =
      t * ⟪gradient g (x + t • v) - gradient g x, v⟫ by field_simp [ht.ne']]
  nlinarith

private lemma isInvertible_weighted_hessian {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f)
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) (x : E) :
    (∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x).IsInvertible := by
  obtain ⟨α, hα, hsc⟩ := hf.exists_uniform_modulus hℓ
  have hf_cd2 : ∀ i, ContDiff ℝ 2 (fun z ↦ f z i) := fun i ↦
    ((coordProj ℓ i).contDiff.comp hf_cd).of_le (WithTop.coe_le_coe.mpr hr)
  let H : E →L[ℝ] E := ∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x
  have hinj : Function.Injective H := fun u₁ u₂ heq ↦ by
    have h0 : H (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
    have hcoerc : α * ‖u₁ - u₂‖ ^ 2 ≤ ⟪H (u₁ - u₂), u₁ - u₂⟫ := by
      rw [show ⟪H (u₁ - u₂), u₁ - u₂⟫ =
        ∑ i : Fin ℓ, w i * ⟪fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x (u₁ - u₂), u₁ - u₂⟫
        by simp [H, sum_apply, sum_inner, real_inner_smul_left],
        show α * ‖u₁ - u₂‖ ^ 2 = ∑ i : Fin ℓ, w i * (α * ‖u₁ - u₂‖ ^ 2) by
          rw [← Finset.sum_mul, hw.2, one_mul]]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (strongMonotone_hessian_coord (hsc i) (hf_cd2 i) x _) (hw.1 i)
    rw [h0, inner_zero_left] at hcoerc
    have hsq : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [norm_nonneg (u₁ - u₂), sq_nonneg ‖u₁ - u₂‖]))
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩

private lemma hasFDerivAt_weighted_gradient {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f) (hr : 2 ≤ r) (w : Fin ℓ → ℝ) (x : E) :
    HasFDerivAt (fun p : (Fin ℓ → ℝ) × E ↦ ∑ i : Fin ℓ, p.1 i • gradient (fun z ↦ f z i) p.2)
      ((∑ i : Fin ℓ, (coordProj ℓ i).smulRight (gradient (fun z ↦ f z i) x)).comp
          (ContinuousLinearMap.fst ℝ (Fin ℓ → ℝ) E) +
        (∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x).comp
          (ContinuousLinearMap.snd ℝ (Fin ℓ → ℝ) E)) (w, x) := by
  have hn0 := enat_sub_one_ne_zero hr
  have hsum : HasFDerivAt
      (fun p : (Fin ℓ → ℝ) × E ↦ ∑ i : Fin ℓ, p.1 i • gradient (fun z ↦ f z i) p.2)
      (∑ i : Fin ℓ,
        (w i • ((fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x).comp
            (ContinuousLinearMap.snd ℝ (Fin ℓ → ℝ) E)) +
          ((coordProj ℓ i).comp (ContinuousLinearMap.fst ℝ (Fin ℓ → ℝ) E)).smulRight
            (gradient (fun z ↦ f z i) x))) (w, x) :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((coordProj ℓ i).hasFDerivAt.comp (w, x) hasFDerivAt_fst).smul
        (HasFDerivAt.comp (w, x) (f := Prod.snd)
          ((contDiff_gradient_coord hf_cd hr i).differentiable hn0 x).hasFDerivAt hasFDerivAt_snd)
  have heq : (∑ i : Fin ℓ, (coordProj ℓ i).smulRight (gradient (fun z ↦ f z i) x)).comp
        (ContinuousLinearMap.fst ℝ (Fin ℓ → ℝ) E) +
      (∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x).comp
        (ContinuousLinearMap.snd ℝ (Fin ℓ → ℝ) E) =
      ∑ i : Fin ℓ,
        (w i • ((fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x).comp
            (ContinuousLinearMap.snd ℝ (Fin ℓ → ℝ) E)) +
          ((coordProj ℓ i).comp (ContinuousLinearMap.fst ℝ (Fin ℓ → ℝ) E)).smulRight
            (gradient (fun z ↦ f z i) x)) := by
    ext u <;> simp [sum_apply]
  rw [heq]; exact hsum

private lemma weighted_gradient_eq_zero_at_minimizer {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f)
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {w : Fin ℓ → ℝ} (hw : w ∈ stdSimplexSet ℓ) :
    ∑ i : Fin ℓ, w i • gradient (fun z ↦ f z i) (weightedMinimizer f w) = 0 := by
  obtain ⟨α, hα, hsc⟩ := hf.exists_uniform_modulus hℓ
  have hf_cd2 : ∀ i, ContDiff ℝ 2 (fun z ↦ f z i) := fun i ↦
    ((coordProj ℓ i).contDiff.comp hf_cd).of_le (WithTop.coe_le_coe.mpr hr)
  have hgrad_w : ∀ x, HasGradientAt (weightedObj w f)
      (∑ i : Fin ℓ, w i • gradient (fun z ↦ f z i) x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    simp_rw [map_smul]
    exact HasFDerivAt.fun_sum fun i _ ↦
      (hasGradientAt_iff_hasFDerivAt.mp
        ((hf_cd2 i).differentiable (by decide) x).hasGradientAt).const_mul (w i)
  exact (isMinOn_iff_gradient_eq_zero_of_convexOn
    ((strongConvexOn_weightedObj_of_forall hsc hw).convexOn (fun _ ↦ by positivity))
    hgrad_w (weightedMinimizer f w)).mp (isMinOn_weightedMinimizer hf hw)

private lemma exists_local_implicit_weightedMinimizer {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f)
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {w₀ : Fin ℓ → ℝ} (hw₀ : w₀ ∈ stdSimplexSet ℓ) :
    ∃ (V : Set (Fin ℓ → ℝ)) (φ : (Fin ℓ → ℝ) → E) (b : (Fin ℓ → ℝ) → ℝ),
      IsOpen V ∧ w₀ ∈ V ∧ ContDiffOn ℝ ((r - 1 : ℕ∞) : WithTop ℕ∞) φ V ∧
      (∀ w ∈ V ∩ stdSimplexSet ℓ, φ w = weightedMinimizer f w) ∧
      (∀ w ∈ V, ∑ i : Fin ℓ, w i • gradient (fun z ↦ f z i) (φ w) = 0) ∧
      tsupport b ⊆ V ∧ ContDiff ℝ ∞ b ∧ (∀ w, b w ∈ Set.Icc (0 : ℝ) 1) ∧ b w₀ = 1 := by
  let n : WithTop ℕ∞ := ((r - 1 : ℕ∞) : WithTop ℕ∞)
  have hn0 := enat_sub_one_ne_zero hr
  let G : (Fin ℓ → ℝ) × E → E := fun p ↦ ∑ i : Fin ℓ, p.1 i • gradient (fun z ↦ f z i) p.2
  have hG_cd : ContDiff ℝ n G := ContDiff.sum fun i _ ↦
    ((coordProj ℓ i).contDiff.comp contDiff_fst).smul
      ((contDiff_gradient_coord hf_cd hr i).comp contDiff_snd)
  set x₀ := weightedMinimizer f w₀
  have hG0 : ∀ w ∈ stdSimplexSet ℓ, G (w, weightedMinimizer f w) = 0 := fun w hw ↦
    weighted_gradient_eq_zero_at_minimizer hf hf_cd hr hℓ hw
  have hinv₀ : (fderiv ℝ G (w₀, x₀) ∘L ContinuousLinearMap.inr ℝ (Fin ℓ → ℝ) E).IsInvertible := by
    convert isInvertible_weighted_hessian hf hf_cd hr hℓ hw₀ x₀ using 1
    rw [(hasFDerivAt_weighted_gradient hf_cd hr w₀ x₀).fderiv]
    ext u; simp
  obtain ⟨U₁, hU₁, hw₀U₁, hφ_cd⟩ :=
    (hG_cd.contDiffOn (s := Set.univ)).exists_isOpen_contDiffOn_implicitFunction isOpen_univ
      (Set.mem_univ (w₀, x₀)) hn0 hinv₀
  let hGat : ContDiffAt ℝ n G (w₀, x₀) :=
    (hG_cd.contDiffOn (s := Set.univ)).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))
  let φ : (Fin ℓ → ℝ) → E := hGat.implicitFunction hn0 hinv₀
  have hG_ev : ∀ᶠ w in 𝓝 w₀, G (w, φ w) = 0 :=
    (hGat.eventually_apply_implicitFunction hn0 hinv₀).mono fun w hw ↦ hw.trans (hG0 w₀ hw₀)
  have hpre : ∀ᶠ w in 𝓝[stdSimplexSet ℓ] w₀, φ w = weightedMinimizer f w := by
    have h1 := (continuousWithinAt_id.prodMk
      (continuousOn_weightedMinimizer hf w₀ hw₀)).tendsto.eventually
      ((hGat.eventually_apply_eq_iff_implicitFunction hn0 hinv₀).mono fun p hp ↦ by
        rwa [hG0 w₀ hw₀] at hp)
    filter_upwards [h1, self_mem_nhdsWithin] with w hw hwS; exact hw.mp (hG0 w hwS)
  rw [eventually_nhdsWithin_iff] at hpre
  have hnhds : {w | w ∈ U₁ ∧ G (w, φ w) = 0 ∧ (w ∈ stdSimplexSet ℓ → φ w = weightedMinimizer f w)}
      ∈ 𝓝 w₀ := by
    filter_upwards [hU₁.mem_nhds hw₀U₁, hG_ev, hpre] with w h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨V, hV_sub, hV_open, hw₀V⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨b, hb_supp, -, hb_cd, hb_range, hb_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV_open.mem_nhds hw₀V)
  exact ⟨V, φ, b, hV_open, hw₀V, hφ_cd.mono fun w hw ↦ (hV_sub hw).1,
    fun w hw ↦ (hV_sub hw.1).2.2 hw.2, fun w hw ↦ (hV_sub hw).2.1,
    hb_supp, hb_cd, fun w ↦ hb_range ⟨w, rfl⟩, hb_one⟩

private theorem exists_contDiffOn_extension_weightedMinimizer {ℓ : ℕ} {r : ℕ∞}
    {f : E → Fin ℓ → ℝ} (hf : IsStronglyConvexMap Set.univ f)
    (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f) (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) :
    ∃ (W : Set (Fin ℓ → ℝ)) (Φ : (Fin ℓ → ℝ) → E),
      IsOpen W ∧ stdSimplexSet ℓ ⊆ W ∧
      Set.EqOn Φ (weightedMinimizer f) (stdSimplexSet ℓ) ∧
      ContDiffOn ℝ ((r - 1 : ℕ∞) : WithTop ℕ∞) Φ W ∧
      ∀ w ∈ stdSimplexSet ℓ, ∀ v : Fin ℓ → ℝ,
        (∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y)
          (weightedMinimizer f w) (fderiv ℝ Φ w v)) =
          -(∑ i : Fin ℓ, v i • gradient (fun z ↦ f z i) (weightedMinimizer f w)) := by
  classical
  let n : WithTop ℕ∞ := ((r - 1 : ℕ∞) : WithTop ℕ∞)
  have hn0 := enat_sub_one_ne_zero hr
  let G : (Fin ℓ → ℝ) × E → E := fun p ↦ ∑ i : Fin ℓ, p.1 i • gradient (fun z ↦ f z i) p.2
  have hG_cd : ContDiff ℝ n G := ContDiff.sum fun i _ ↦
    ((coordProj ℓ i).contDiff.comp contDiff_fst).smul
      ((contDiff_gradient_coord hf_cd hr i).comp contDiff_snd)
  choose V φ b hV_open _ hφ_cd hφ_eq hφ_G hb_supp hb_cd hb_Icc hb_one using
    fun w : stdSimplexSet ℓ ↦ exists_local_implicit_weightedMinimizer hf hf_cd hr hℓ w.property
  obtain ⟨K, hK⟩ := (isCompact_stdSimplexSet ℓ).elim_finite_subcover
    (fun w : stdSimplexSet ℓ ↦ {z | 0 < b w z})
    (fun w ↦ isOpen_lt continuous_const (hb_cd w).continuous)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, by simp [hb_one ⟨w, hw⟩]⟩)
  let S : (Fin ℓ → ℝ) → ℝ := fun w ↦ ∑ k ∈ K, b k w
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun k _ ↦ hb_cd k
  let W : Set (Fin ℓ → ℝ) := {w | 0 < S w}
  have hW_open : IsOpen W := isOpen_lt continuous_const hS_cd.continuous
  have hΔW : stdSimplexSet ℓ ⊆ W := fun w hw ↦ by
    obtain ⟨k, hkK, hpos⟩ := Set.mem_iUnion₂.mp (hK hw)
    exact Finset.sum_pos' (fun j _ ↦ (hb_Icc j w).1) ⟨k, hkK, hpos⟩
  let ρ : stdSimplexSet ℓ → (Fin ℓ → ℝ) → ℝ := fun k w ↦ b k w / S w
  have hρ_cd : ∀ k, ContDiffOn ℝ ∞ (ρ k) W := fun k ↦
    (hb_cd k).contDiffOn.div hS_cd.contDiffOn (fun _ hw ↦ ne_of_gt hw)
  have hρ_sum : ∀ w ∈ W, ∑ k ∈ K, ρ k w = 1 := fun w hw ↦ by
    simp only [ρ, ← Finset.sum_div]; exact div_self (ne_of_gt hw)
  let Φ : (Fin ℓ → ℝ) → E := fun w ↦ ∑ k ∈ K, ρ k w • φ k w
  have hΦ_cd : ContDiffOn ℝ n Φ W := ContDiffOn.sum fun k _ w hw ↦ by
    by_cases hwV : w ∈ V k
    · exact ((((hρ_cd k).contDiffAt (hW_open.mem_nhds hw)).of_le (by simp)).smul
        ((hφ_cd k).contDiffAt ((hV_open k).mem_nhds hwV))).contDiffWithinAt
    · have hzero : (fun z ↦ ρ k z • φ k z) =ᶠ[𝓝 w] (fun _ ↦ (0 : E)) := by
        filter_upwards [(isClosed_tsupport (b k)).isOpen_compl.mem_nhds fun h ↦ hwV (hb_supp k h)]
          with z hz; simp [ρ, image_eq_zero_of_notMem_tsupport hz]
      exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt
  have hΦ_eq : Set.EqOn Φ (weightedMinimizer f) (stdSimplexSet ℓ) := fun w hw ↦ by
    have hterm : ∀ k ∈ K, ρ k w • φ k w = ρ k w • weightedMinimizer f w := fun k _ ↦ by
      by_cases h0 : b k w = 0
      · simp [ρ, h0]
      · rw [hφ_eq k w ⟨hb_supp k (subset_tsupport (b k) h0), hw⟩]
    simp only [Φ, Finset.sum_congr rfl hterm, ← Finset.sum_smul, hρ_sum w (hΔW hw), one_smul]
  refine ⟨W, Φ, hW_open, hΔW, hΦ_eq, hΦ_cd, fun w hw v ↦ ?_⟩
  set x := weightedMinimizer f w
  let H : E →L[ℝ] E := ∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x
  let Dw : (Fin ℓ → ℝ) →L[ℝ] E :=
    ∑ i : Fin ℓ, (coordProj ℓ i).smulRight (gradient (fun z ↦ f z i) x)
  obtain ⟨eH, heH⟩ := isInvertible_weighted_hessian hf hf_cd hr hℓ hw x
  let L : (Fin ℓ → ℝ) →L[ℝ] E := -(eH.symm.toContinuousLinearMap.comp Dw)
  have hterm_deriv : ∀ k ∈ K,
      HasFDerivAt (fun z ↦ ρ k z • φ k z) ((fderiv ℝ (ρ k) w).smulRight x + ρ k w • L) w := by
    intro k _
    by_cases hwV : w ∈ V k
    · have hρ_at := (((hρ_cd k).contDiffAt (hW_open.mem_nhds (hΔW hw))).differentiableAt
        (by decide)).hasFDerivAt
      have hφ_at := (((hφ_cd k).contDiffAt ((hV_open k).mem_nhds hwV)).differentiableAt
        hn0).hasFDerivAt
      have hφw : φ k w = x := hφ_eq k w ⟨hwV, hw⟩
      have h0deriv : (fderiv ℝ G (w, x)).comp
          ((ContinuousLinearMap.id ℝ (Fin ℓ → ℝ)).prod (fderiv ℝ (φ k) w)) = 0 := by
        have hG_at : HasFDerivAt G (fderiv ℝ G (w, x)) (w, φ k w) := by
          rw [hφw]; exact (hG_cd.differentiable hn0 (w, x)).hasFDerivAt
        have hchain := hG_at.comp w ((hasFDerivAt_id w).prodMk hφ_at)
        exact (hchain.congr_of_eventuallyEq (by
          filter_upwards [(hV_open k).mem_nhds hwV] with z hz; exact (hφ_G k z hz).symm)).unique
          (hasFDerivAt_const (0 : E) w)
      have hφ_eq_L : fderiv ℝ (φ k) w = L := by
        ext u
        have hu := DFunLike.congr_fun h0deriv u
        rw [(hasFDerivAt_weighted_gradient hf_cd hr w x).fderiv] at hu
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', zero_apply] at hu
        have heq_e : eH (fderiv ℝ (φ k) w u) = -(Dw u) := by
          have hH_eq : eH (fderiv ℝ (φ k) w u) = H (fderiv ℝ (φ k) w u) :=
            DFunLike.congr_fun heH (fderiv ℝ (φ k) w u)
          rw [hH_eq]; exact eq_neg_of_add_eq_zero_right hu
        simpa [L] using congrArg eH.symm heq_e
      rw [hφ_eq_L] at hφ_at
      have hsm := hρ_at.smul hφ_at; rw [hφw, add_comm] at hsm; exact hsm
    · have hρ_ev : ρ k =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport (b k)).isOpen_compl.mem_nhds fun h ↦ hwV (hb_supp k h)]
          with z hz; simp [ρ, image_eq_zero_of_notMem_tsupport hz]
      rw [hρ_ev.fderiv_eq, fderiv_const_apply, hρ_ev.eq_of_nhds]
      simpa using (hasFDerivAt_const (0 : E) w).congr_of_eventuallyEq
        (hρ_ev.mono fun z hz ↦ by simp [hz])
  have hsum_ρ_deriv : ∑ k ∈ K, fderiv ℝ (ρ k) w = 0 :=
    ((HasFDerivAt.fun_sum fun k _ ↦ (((hρ_cd k).contDiffAt
      (hW_open.mem_nhds (hΔW hw))).differentiableAt (by decide)).hasFDerivAt).congr_of_eventuallyEq
      (by filter_upwards [hW_open.mem_nhds (hΔW hw)] with z hz; exact (hρ_sum z hz).symm)).unique
      (hasFDerivAt_const (1 : ℝ) w)
  have hΦ_fderiv : fderiv ℝ Φ w = L := by
    rw [(HasFDerivAt.fun_sum hterm_deriv).fderiv, Finset.sum_add_distrib]
    ext u
    have hsum_u : (∑ k ∈ K, fderiv ℝ (ρ k) w u) = 0 := by
      simpa [sum_apply] using DFunLike.congr_fun hsum_ρ_deriv u
    simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, ← Finset.sum_smul,
      hsum_u, zero_smul, zero_add, hρ_sum w (hΔW hw), one_smul]
  have happly : H (fderiv ℝ Φ w v) = -(Dw v) := by
    rw [hΦ_fderiv, ← DFunLike.congr_fun heH (L v)]; simp [L]
  simpa [H, Dw, sum_apply] using happly

/-- **Hamada–Ichiki weak simpliciality theorem**: if `f : E → Fin ℓ → ℝ` (`1 ≤ ℓ`) is a strongly
convex `C^r` map (`1 ≤ r`, including `r = ⊤`) on a finite-dimensional real inner product space `E`,
then minimizing `f` on `Set.univ` is `C^(r - 1)` weakly simplicial. -/
theorem IsStronglyConvexMap.isCrWeaklySimplicial {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f)
    (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) : IsCrWeaklySimplicial (r - 1) Set.univ f := by
  refine ⟨weightedMinimizer f, ?_, fun I hI ↦
    (paretoSet_subproblemObj_eq_image_weightedMinimizer hf hI).symm⟩
  by_cases hr1 : r = 1
  · subst hr1; rw [show (1 : ℕ∞) - 1 = 0 by decide, isCrMapOnSimplexFace_zero_iff, simplexFace_univ]
    exact continuousOn_weightedMinimizer hf
  · have hr2 := two_le_of_one_le_ne_one hr hr1
    have hrsub : r - 1 ≠ 0 := fun h ↦ enat_sub_one_ne_zero hr2 (by simp [h])
    obtain ⟨W, Φ, hW_open, hΔW, hΦ_eq, hΦ_cd, -⟩ :=
      exists_contDiffOn_extension_weightedMinimizer hf hf_cd hr2 hℓ
    simp only [IsCrMapOnSimplexFace, hrsub, ↓reduceIte, simplexFace_univ]
    exact ⟨W, hW_open, hΔW, Φ, hΦ_eq, hΦ_cd⟩

/-- **Hamada–Ichiki simpliciality theorem** (inequality rank hypothesis): if `f : E → Fin ℓ → ℝ`
(`1 ≤ ℓ`) is a strongly convex `C^r` map (`1 ≤ r`, including `r = ⊤`) on a finite-dimensional real
inner product space `E`, and `ℓ - 1 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)`
for every `x ∈ paretoSet Set.univ f`, then minimizing `f` on `Set.univ` is `C^(r - 1)`
simplicial. -/
theorem IsStronglyConvexMap.isCrSimplicial_of_le_finrank {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f)
    (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ)
    (hrank : ∀ x ∈ paretoSet Set.univ f,
      ℓ - 1 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)) :
    IsCrSimplicial (r - 1) Set.univ f := by
  have hr_ne0 : (r : WithTop ℕ∞) ≠ 0 := fun h ↦ by
    have hr0 : r = 0 := by exact_mod_cast h
    subst hr0; exact absurd hr (by decide)
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable hr_ne0
  have hinj_face : ∀ I, Set.InjOn (weightedMinimizer f) (simplexFace I) := fun I ↦
    (injOn_weightedMinimizer_of_le_finrank hf hf_diff hrank).mono
      (simplexFace_subset_stdSimplexSet I)
  have hinj_comp : ∀ I : Finset (Fin ℓ), I.Nonempty →
      Set.InjOn (f ∘ weightedMinimizer f) (simplexFace I) := fun I hI _ hw₁ _ hw₂ heq ↦
    hinj_face I hw₁ hw₂ (injOn_paretoSet_subproblemObj hf hI
      (weightedMinimizer_mem_paretoSet_subproblemObj hf hw₁)
      (weightedMinimizer_mem_paretoSet_subproblemObj hf hw₂) heq)
  have himg_face : ∀ I : Finset (Fin ℓ), I.Nonempty →
      weightedMinimizer f '' simplexFace I = paretoSet Set.univ (subproblemObj f I) :=
    fun I hI ↦ (paretoSet_subproblemObj_eq_image_weightedMinimizer hf hI).symm
  have himg_comp : ∀ I : Finset (Fin ℓ), I.Nonempty →
      (f ∘ weightedMinimizer f) '' simplexFace I = f '' paretoSet Set.univ (subproblemObj f I) :=
    fun I hI ↦ by rw [Set.image_comp, himg_face I hI]
  by_cases hr1 : r = 1
  · subst hr1; rw [show (1 : ℕ∞) - 1 = 0 by decide]
    refine ⟨weightedMinimizer f, ?_, fun I hI ↦ ⟨?_, ?_⟩⟩
    · rw [isCrMapOnSimplexFace_zero_iff, simplexFace_univ]; exact continuousOn_weightedMinimizer hf
    · exact isCrDiffeoOntoFromSimplexFace_of_injOn (isCrImmersionOnSimplexFace_zero_iff.mpr
        ((continuousOn_weightedMinimizer hf).mono (simplexFace_subset_stdSimplexSet I)))
        (himg_face I hI) (hinj_face I)
    · exact isCrDiffeoOntoFromSimplexFace_of_injOn (isCrImmersionOnSimplexFace_zero_iff.mpr
        (hf_diff.continuous.comp_continuousOn
          ((continuousOn_weightedMinimizer hf).mono (simplexFace_subset_stdSimplexSet I))))
        (himg_comp I hI) (hinj_comp I hI)
  · have hr2 := two_le_of_one_le_ne_one hr hr1
    have hrsub : r - 1 ≠ 0 := fun h ↦ enat_sub_one_ne_zero hr2 (by simp [h])
    obtain ⟨α, hα, hsc⟩ := hf.exists_uniform_modulus hℓ
    have hf_cd2 : ∀ i, ContDiff ℝ 2 (fun z ↦ f z i) := fun i ↦
      ((coordProj ℓ i).contDiff.comp hf_cd).of_le (WithTop.coe_le_coe.mpr hr2)
    obtain ⟨W, Φ, hW_open, hΔW, hΦ_eq, hΦ_cd, hΦ_deriv⟩ :=
      exists_contDiffOn_extension_weightedMinimizer hf hf_cd hr2 hℓ
    have hcomp_cd : ContDiffOn ℝ ((r - 1 : ℕ∞) : WithTop ℕ∞) (f ∘ Φ) W :=
      (hf_cd.of_le (WithTop.coe_le_coe.mpr tsub_le_self)).comp_contDiffOn hΦ_cd
    have hgrad_inner : ∀ (i : Fin ℓ) (x z : E),
        ⟪gradient (fun y ↦ f y i) x, z⟫ = (fderiv ℝ f x z) i := fun i x z ↦ by
      have hgi := hasGradientAt_iff_hasFDerivAt.mp
        ((hf_cd2 i).differentiable (by decide) x).hasGradientAt
      have hproj := (coordProj ℓ i).hasFDerivAt.comp x (hf_diff x).hasFDerivAt
      simpa using DFunLike.congr_fun (hgi.unique hproj) z
    have hinj_dΦ : ∀ I : Finset (Fin ℓ), ∀ w ∈ simplexFace I, ∀ v ∈ simplexFaceTangent I,
        fderiv ℝ Φ w v = 0 → v = 0 := fun I w hw v hv hu0 ↦ by
      have heq := hΦ_deriv w hw.1 v
      simp only [hu0, map_zero, smul_zero, Finset.sum_const_zero] at heq
      have hgrad0 := neg_eq_zero.mp heq.symm
      obtain ⟨c, hc⟩ := eq_smul_of_weighted_fderiv_zero hf hf_diff hw.1
        (hrank _ (weightedMinimizer_mem_paretoSet hf hw.1)) fun z ↦ by
          simpa [sum_inner, real_inner_smul_left, hgrad_inner] using
            show ⟪∑ i : Fin ℓ, v i • gradient (fun y ↦ f y i) (weightedMinimizer f w), z⟫ = 0 by
              rw [hgrad0, inner_zero_left]
      have hsum : ∑ i : Fin ℓ, v i = c * ∑ i : Fin ℓ, w i := by rw [hc]; simp [Finset.mul_sum]
      rw [hv.1, hw.1.2, mul_one] at hsum; rw [hc, ← hsum, zero_smul]
    have hinj_dfΦ : ∀ I : Finset (Fin ℓ), ∀ w ∈ simplexFace I, ∀ v ∈ simplexFaceTangent I,
        fderiv ℝ (f ∘ Φ) w v = 0 → v = 0 := fun I w hw v hv hdf0 ↦ by
      set x := weightedMinimizer f w; set u := fderiv ℝ Φ w v
      have hΦ_diff := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hΔW hw.1))).differentiableAt
        (enat_sub_one_ne_zero hr2)
      rw [fderiv_comp w (hf_diff (Φ w)) hΦ_diff, ContinuousLinearMap.comp_apply, hΦ_eq hw.1] at hdf0
      have hinner_grad : ⟪∑ i : Fin ℓ, v i • gradient (fun y ↦ f y i) x, u⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hdfi : (fderiv ℝ f x u) i = 0 := congrFun hdf0 i
        rw [real_inner_smul_left, hgrad_inner, hdfi, mul_zero]
      have hHu : ⟪∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x u, u⟫ = 0 :=
        by rw [hΦ_deriv w hw.1 v, inner_neg_left, hinner_grad, neg_zero]
      have hcoerc : α * ‖u‖ ^ 2 ≤
          ⟪∑ i : Fin ℓ, w i • fderiv ℝ (fun y ↦ gradient (fun z ↦ f z i) y) x u, u⟫ := by
        rw [show α * ‖u‖ ^ 2 = ∑ i : Fin ℓ, w i * (α * ‖u‖ ^ 2) by
          rw [← Finset.sum_mul, hw.1.2, one_mul], sum_inner]
        exact Finset.sum_le_sum fun i _ ↦ by
          rw [real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (strongMonotone_hessian_coord (hsc i) (hf_cd2 i) x u)
            (hw.1.1 i)
      rw [hHu] at hcoerc
      have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith
      exact hinj_dΦ I w hw v hv (norm_eq_zero.mp (by nlinarith [norm_nonneg u, sq_nonneg ‖u‖]))
    refine ⟨weightedMinimizer f, ?_, fun I hI ↦ ⟨?_, ?_⟩⟩
    · simp only [IsCrMapOnSimplexFace, hrsub, ↓reduceIte, simplexFace_univ]
      exact ⟨W, hW_open, hΔW, Φ, hΦ_eq, hΦ_cd⟩
    · refine isCrDiffeoOntoFromSimplexFace_of_injOn ?_ (himg_face I hI) (hinj_face I)
      simp only [IsCrImmersionOnSimplexFace, hrsub, ↓reduceIte]
      exact ⟨W, hW_open, (simplexFace_subset_stdSimplexSet I).trans hΔW, Φ,
        hΦ_eq.mono (simplexFace_subset_stdSimplexSet I), hΦ_cd, hinj_dΦ I⟩
    · refine isCrDiffeoOntoFromSimplexFace_of_injOn ?_ (himg_comp I hI) (hinj_comp I hI)
      simp only [IsCrImmersionOnSimplexFace, hrsub, ↓reduceIte]
      exact ⟨W, hW_open, (simplexFace_subset_stdSimplexSet I).trans hΔW, f ∘ Φ,
        fun w hw ↦ congrArg f (hΦ_eq (simplexFace_subset_stdSimplexSet I hw)), hcomp_cd, hinj_dfΦ I⟩

/-- **Hamada–Ichiki simpliciality theorem** (equality rank hypothesis): if `f : E → Fin ℓ → ℝ`
(`1 ≤ ℓ`) is a strongly convex `C^r` map (`1 ≤ r`, including `r = ⊤`) on a finite-dimensional real
inner product space `E`, and `Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = ℓ - 1`
for every `x ∈ paretoSet Set.univ f`, then minimizing `f` on `Set.univ` is `C^(r - 1)`
simplicial. -/
theorem IsStronglyConvexMap.isCrSimplicial {ℓ : ℕ} {r : ℕ∞} {f : E → Fin ℓ → ℝ}
    (hf : IsStronglyConvexMap Set.univ f) (hf_cd : ContDiff ℝ (r : WithTop ℕ∞) f)
    (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ)
    (hrank : ∀ x ∈ paretoSet Set.univ f,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = ℓ - 1) :
    IsCrSimplicial (r - 1) Set.univ f :=
  hf.isCrSimplicial_of_le_finrank hf_cd hr hℓ (fun x hx ↦ (hrank x hx).ge)

end HamadaIchiki

/-! ### Concrete nontrivial positive and negative witnesses -/

section Witnesses

private lemma strongConvexOn_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn Set.univ (2 : ℝ) (fun x : E ↦ ‖x - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ Set.univ (fun x : E ↦ (-2 : ℝ) * ⟪x, c⟫ + ‖c‖ ^ 2) :=
    ((((-2 : ℝ) • (innerSL ℝ c)).toLinearMap.convexOn convex_univ).add
      (convexOn_const (‖c‖ ^ 2) convex_univ)).congr fun _ _ ↦ by simp [real_inner_comm]
  convert hlin using 1; ext x; rw [norm_sub_sq_real]; ring

/-- Nontrivial negative witness for `IsCrSimplicial` and separation from `IsCrWeaklySimplicial`:
on `EuclideanSpace ℝ (Fin 2)`, `f x = (‖x‖ ^ 2, ‖x‖ ^ 2)` is smooth and strongly convex, hence
`C^∞` weakly simplicial, yet has singleton Pareto set `{0}` and is not even `C^0` simplicial. -/
theorem exists_nontrivial_stronglyConvex_not_isCrSimplicial :
    ∃ f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ,
      IsStronglyConvexMap Set.univ f ∧ IsCrWeaklySimplicial ⊤ Set.univ f ∧
      ¬ IsCrSimplicial 0 Set.univ f := by
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x _ ↦ ‖x‖ ^ 2
  have hf_sc : IsStronglyConvexMap Set.univ f := fun _ ↦
    ⟨2, by norm_num, by simpa using strongConvexOn_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2))⟩
  have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    contDiff_pi.mpr fun _ ↦ contDiff_id.norm_sq ℝ
  refine ⟨f, hf_sc, by simpa using hf_sc.isCrWeaklySimplicial hf_cd (by simp) (by norm_num),
    fun hsim ↦ ?_⟩
  obtain ⟨e⟩ := hsim.homeomorph_paretoSet (by norm_num)
  have hpareto : ∀ x ∈ paretoSet Set.univ f, x = 0 := fun x hx ↦ by
    by_contra hx0
    exact hx.not_lt (Set.mem_univ 0) (Pi.lt_def.mpr ⟨fun _ ↦ by simp [f], 0,
      by simp [f, norm_pos_iff.mpr hx0]⟩)
  let w₀ : stdSimplexSet 2 := ⟨Pi.single 0 1, fun i ↦ by fin_cases i <;> simp, by simp⟩
  let w₁ : stdSimplexSet 2 := ⟨Pi.single 1 1, fun i ↦ by fin_cases i <;> simp, by simp⟩
  have hw := congrFun (congrArg Subtype.val (e.injective
    (Subtype.ext ((hpareto _ (e w₀).property).trans (hpareto _ (e w₁).property).symm)))) 0
  simp [w₀, w₁] at hw

/-- Nontrivial positive witness for `IsCrSimplicial`: on `EuclideanSpace ℝ (Fin 2)`,
`f x = (‖x‖ ^ 2, ‖x - e₀‖ ^ 2)` is strongly convex and `C^∞` simplicial. -/
theorem exists_nontrivial_stronglyConvex_isCrSimplicial :
    ∃ f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ,
      IsStronglyConvexMap Set.univ f ∧ IsCrSimplicial ⊤ Set.univ f := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
    fun x i ↦ if i = 0 then ‖x‖ ^ 2 else ‖x - e₀‖ ^ 2
  have hf_sc : IsStronglyConvexMap Set.univ f := fun i ↦ by
    fin_cases i
    · exact ⟨2, by norm_num, by
        simpa [f] using strongConvexOn_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2))⟩
    · exact ⟨2, by norm_num, by simpa [f] using strongConvexOn_norm_sq_sub e₀⟩
  have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · simpa [f] using (contDiff_id.norm_sq ℝ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2))
    · simpa [f] using ((contDiff_id.sub contDiff_const).norm_sq ℝ :
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - e₀‖ ^ 2))
  have hrank : ∀ x ∈ paretoSet Set.univ f,
      2 - 1 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) := fun x _ ↦ by
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y 0)
        ((2 : ℝ) • innerSL ℝ x) x := by simpa [f, two_smul] using (hasFDerivAt_id x).norm_sq
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y 1)
        ((2 : ℝ) • innerSL ℝ (x - e₀)) x := by
      simpa [f, two_smul] using ((hasFDerivAt_id x).sub_const e₀).norm_sq
    have hval0 : (fderiv ℝ f x e₀) 0 = 2 * ⟪x, e₀⟫ := by
      simpa using DFunLike.congr_fun
        (((coordProj 2 0).hasFDerivAt.comp x (hf_cd.differentiable (by simp) x).hasFDerivAt).unique
          hd0) e₀
    have hval1 : (fderiv ℝ f x e₀) 1 = 2 * (⟪x, e₀⟫ - ‖e₀‖ ^ 2) := by
      simpa using DFunLike.congr_fun
        (((coordProj 2 1).hasFDerivAt.comp x (hf_cd.differentiable (by simp) x).hasFDerivAt).unique
          hd1) e₀
    have hne : fderiv ℝ f x e₀ ≠ 0 := fun h0 ↦ by
      have hdiff : (fderiv ℝ f x e₀) 0 - (fderiv ℝ f x e₀) 1 = 0 := by simp [h0]
      have he0 : ‖e₀‖ = 1 := by rw [← coe_nnNorm]; simp [e₀, PiLp.nnNorm_single]
      rw [hval0, hval1, he0] at hdiff; linarith
    have : Nontrivial (LinearMap.range (fderiv ℝ f x).toLinearMap) :=
      ⟨⟨⟨fderiv ℝ f x e₀, e₀, rfl⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  exact ⟨f, hf_sc, by
    simpa using hf_sc.isCrSimplicial_of_le_finrank hf_cd (by simp) (by norm_num) hrank⟩

/-- Nontrivial negative witness for `IsStronglyConvexMap`: the zero map on
`EuclideanSpace ℝ (Fin 2)` is not strongly convex. -/
theorem exists_nontrivial_not_isStronglyConvexMap :
    ∃ f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ, ¬ IsStronglyConvexMap Set.univ f := by
  refine ⟨0, fun h ↦ ?_⟩
  obtain ⟨α, hα, hsc⟩ := h 0
  have h1 := hsc.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    (Set.mem_univ (EuclideanSpace.single 0 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← coe_nnNorm, PiLp.nnNorm_single]; simp
  simp only [Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, zero_sub, norm_neg, hnorm] at h1
  linarith

/-- Nontrivial negative witness for `IsCrWeaklySimplicial`: a nonzero linear map on
`EuclideanSpace ℝ (Fin 2)` has empty Pareto set and is not `C^0` weakly simplicial. -/
theorem exists_nontrivial_not_isCrWeaklySimplicial :
    ∃ f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ, ¬ IsCrWeaklySimplicial 0 Set.univ f := by
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x _ ↦ x 0
  refine ⟨f, fun ⟨Φ, _, himg⟩ ↦ ?_⟩
  have huniv : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hne : (Φ '' simplexFace (Finset.univ : Finset (Fin 2))).Nonempty :=
    (simplexFace_nonempty_iff.mpr huniv).image Φ
  rw [himg Finset.univ huniv, paretoSet_subproblemObj_univ] at hne
  obtain ⟨x, hx⟩ := hne
  exact hx.not_lt (Set.mem_univ (x - EuclideanSpace.single 0 1))
    (Pi.lt_def.mpr ⟨(fun _ ↦ by simp [f]), ⟨0, by simp [f]⟩⟩)

end Witnesses

end Multiobjective
