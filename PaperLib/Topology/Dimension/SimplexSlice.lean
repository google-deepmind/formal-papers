module

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Topology.Dimension.EuclideanDimension

/-!
# Covering Dimension of Simplices and Affine Simplex Slices

Lebesgue covering dimension of standard simplices `Convexity.StdSimplex ℝ ι`, finite-dimensional
real normed spaces, convex subspaces, and affine slices of standard simplices:
1. **Standard simplex sets, facets, and zero-sum differences**: `stdSimplexSet`,
   `stdSimplexHomeomorphSet`, `stdSimplexInterior`, `stdSimplexCodimOneFacet`, and
   `sub_mem_zeroSum` (landing in `Submodule.zeroSum ℝ ℝ ι`).
2. **Finite-dimensional spaces and convex sets**: `coveringDim_normedSpace_finiteDimensional`,
   `coveringDim_submodule`, `Convex.coveringDim_eq_zero_iff_subsingleton`,
   `coveringDim_eq_zero_iff_subsingleton_of_convex`, and closedness/convexity of affine slices.
3. **Affine simplex slice bounds and exact formula**: unconditional upper bound
   `coveringDim_vadd_inter_stdSimplexSet_le` and exact equality
   `coveringDim_vadd_inter_stdSimplexSet_eq` when `p ∈ stdSimplexSet ι`,
   `W ≤ Submodule.zeroSum ℝ ℝ ι`, and `{i : ι | p i = 0}.Subsingleton`, specialized to interior
   points, codimension-one facet points, `Convexity.StdSimplex`, and the full simplex
   `coveringDim_stdSimplex`.
4. **Nontrivial and sharpness witnesses**: $\dim \Delta^2 = 2$, $1$-dimensional interior and open
   codimension-$1$ facet slices of $\Delta^3$, and a codimension-$2$ singleton sharpness witness
   with $\dim = 0 < 1 = \dim W$.

## Main declarations

- `TopologicalSpace.stdSimplexSet`, `TopologicalSpace.stdSimplexHomeomorphSet`,
  `TopologicalSpace.stdSimplexInterior`, `TopologicalSpace.stdSimplexCodimOneFacet`,
  `TopologicalSpace.sub_mem_zeroSum`.
- `TopologicalSpace.coveringDim_normedSpace_finiteDimensional`,
  `TopologicalSpace.coveringDim_submodule`, `Convex.coveringDim_eq_zero_iff_subsingleton`,
  `TopologicalSpace.coveringDim_eq_zero_iff_subsingleton_of_convex`.
- `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_le`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplex_le`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_eq`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplex_eq`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_eq_of_interior`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_eq_of_codimOneFacet`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplex_eq_of_interior`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplex_eq_of_codimOneFacet`,
  `TopologicalSpace.coveringDim_stdSimplexSet`, `TopologicalSpace.coveringDim_stdSimplex`.
- `TopologicalSpace.coveringDim_stdSimplex_fin_three`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_fin_four_interior`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_fin_four_codimOneFacet`,
  `TopologicalSpace.vadd_inter_stdSimplexSet_fin_four_codimTwo_eq_singleton`,
  `TopologicalSpace.coveringDim_vadd_inter_stdSimplexSet_fin_four_codimTwo_lt`.

## References

* Bernat Bassols-Cornudella, Francesco Viganò, *Binomial Cayley Graphs and Applications to
  Dynamics on Finite Spaces*, arXiv:2305.11249 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set Filter Metric Topology TopologicalSpace
open scoped Pointwise

namespace TopologicalSpace

section SimplexSetsAndZeroSum

/-- The canonical closed standard simplex in `ι → ℝ` consisting of nonnegative vectors summing to
$1$. -/
def stdSimplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Definitional formula for `stdSimplexSet`. -/
theorem stdSimplexSet_def (ι : Type*) [Fintype ι] :
    stdSimplexSet ι = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := rfl

/-- Membership characterization of `stdSimplexSet`. -/
@[simp, grind =]
theorem mem_stdSimplexSet_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ stdSimplexSet ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := Iff.rfl

/-- `stdSimplexSet ι` coincides with the range of `Convexity.StdSimplex.weights`. -/
theorem stdSimplexSet_eq_range (ι : Type*) [Fintype ι] :
    stdSimplexSet ι = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext p
  simp

/-- `stdSimplexSet ι` is closed in `ι → ℝ`. -/
theorem isClosed_stdSimplexSet (ι : Type*) [Fintype ι] : IsClosed (stdSimplexSet ι) := by
  rw [stdSimplexSet_eq_range]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).isClosed_range

/-- `stdSimplexSet ι` is compact in `ι → ℝ`. -/
theorem isCompact_stdSimplexSet (ι : Type*) [Fintype ι] : IsCompact (stdSimplexSet ι) := by
  rw [stdSimplexSet_eq_range]
  exact isCompact_range (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).continuous

/-- `stdSimplexSet ι` is convex in `ι → ℝ`. -/
theorem convex_stdSimplexSet (ι : Type*) [Fintype ι] : Convex ℝ (stdSimplexSet ι) := by
  intro x hx y hy a b ha hb hab
  rw [mem_stdSimplexSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]

/-- Canonical homeomorphism between `Convexity.StdSimplex ℝ ι` and `stdSimplexSet ι`. -/
noncomputable def stdSimplexHomeomorphSet (ι : Type*) [Fintype ι] :
    Convexity.StdSimplex ℝ ι ≃ₜ stdSimplexSet ι where
  toFun t := ⟨t.weights, t.weights_nonneg, t.total_of_fintype⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm p.val, fun i ↦ by simpa using p.property.1 i,
      by simpa [Finsupp.sum_fintype] using p.property.2⟩
  left_inv t := Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simp)
  right_inv p := Subtype.ext (funext fun i ↦ by simp)
  continuous_toFun :=
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).continuous.subtype_mk _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    simpa [Function.comp_def] using
      (continuous_subtypeVal : Continuous (fun p : stdSimplexSet ι ↦ p.val))

/-- Forward evaluation of `stdSimplexHomeomorphSet`. -/
@[simp, grind =]
theorem stdSimplexHomeomorphSet_apply (ι : Type*) [Fintype ι]
    (t : Convexity.StdSimplex ℝ ι) :
    (stdSimplexHomeomorphSet ι t : ι → ℝ) = t.weights := rfl

/-- Inverse evaluation of `stdSimplexHomeomorphSet`. -/
@[simp, grind =]
theorem stdSimplexHomeomorphSet_symm_apply (ι : Type*) [Fintype ι] (p : stdSimplexSet ι) :
    (((stdSimplexHomeomorphSet ι).symm p).weights : ι → ℝ) = p.val := by
  ext i
  simp [stdSimplexHomeomorphSet]

/-- The open interior of the standard simplex in `ι → ℝ`, consisting of strictly positive vectors
summing to $1$. -/
def stdSimplexInterior (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

/-- Definitional formula for `stdSimplexInterior`. -/
theorem stdSimplexInterior_def (ι : Type*) [Fintype ι] :
    stdSimplexInterior ι = {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} := rfl

/-- Membership characterization of `stdSimplexInterior`. -/
@[simp, grind =]
theorem mem_stdSimplexInterior_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ stdSimplexInterior ι ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := Iff.rfl

/-- Every point of `stdSimplexInterior ι` lies in `stdSimplexSet ι`. -/
theorem stdSimplexInterior_subset_stdSimplexSet (ι : Type*) [Fintype ι] :
    stdSimplexInterior ι ⊆ stdSimplexSet ι :=
  fun _ hp ↦ ⟨fun i ↦ (hp.1 i).le, hp.2⟩

/-- The union of the open codimension-$1$ facets of `stdSimplexSet ι`, consisting of simplex
points vanishing at a unique coordinate. -/
def stdSimplexCodimOneFacet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p ∈ stdSimplexSet ι | ∃! i₀ : ι, p i₀ = 0}

/-- Definitional formula for `stdSimplexCodimOneFacet`. -/
theorem stdSimplexCodimOneFacet_def (ι : Type*) [Fintype ι] :
    stdSimplexCodimOneFacet ι = {p ∈ stdSimplexSet ι | ∃! i₀ : ι, p i₀ = 0} := rfl

/-- Membership characterization of `stdSimplexCodimOneFacet`. -/
@[simp, grind =]
theorem mem_stdSimplexCodimOneFacet_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ stdSimplexCodimOneFacet ι ↔ p ∈ stdSimplexSet ι ∧ ∃! i₀ : ι, p i₀ = 0 := Iff.rfl

/-- Every point of `stdSimplexCodimOneFacet ι` lies in `stdSimplexSet ι`. -/
theorem stdSimplexCodimOneFacet_subset_stdSimplexSet (ι : Type*) [Fintype ι] :
    stdSimplexCodimOneFacet ι ⊆ stdSimplexSet ι :=
  fun _ hp ↦ hp.1

/-- For $p \in \Delta_\iota$, $p$ lies in the interior or an open codimension-$1$ facet iff its
zero-coordinate set $\{i \mid p_i = 0\}$ is a subsingleton. -/
theorem mem_stdSimplexInterior_or_codimOneFacet_iff {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ stdSimplexSet ι) :
    (p ∈ stdSimplexInterior ι ∨ p ∈ stdSimplexCodimOneFacet ι) ↔
      Set.Subsingleton {i : ι | p i = 0} := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro (hint | hfac)
    · intro i hi j hj
      exact False.elim ((hint.1 i).ne' hi)
    · rcases hfac.2 with ⟨i₀, _, hi₀_uniq⟩
      intro i hi j hj
      exact (hi₀_uniq i hi).trans (hi₀_uniq j hj).symm
  · by_cases hex : ∃ i₀ : ι, p i₀ = 0
    · rcases hex with ⟨i₀, hi₀⟩
      exact Or.inr ⟨hp, i₀, hi₀, fun j hj ↦ hsub hj hi₀⟩
    · push Not at hex
      exact Or.inl ⟨fun i ↦ lt_of_le_of_ne (hp.1 i) (Ne.symm (hex i)), hp.2⟩

/-- The difference of two points in `stdSimplexSet ι` lies in the zero-sum hyperplane
`Submodule.zeroSum ℝ ℝ ι`. -/
theorem sub_mem_zeroSum {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : p ∈ stdSimplexSet ι) (hq : q ∈ stdSimplexSet ι) :
    p - q ∈ Submodule.zeroSum ℝ ℝ ι := by
  rw [Submodule.mem_zeroSum_iff]
  simp [Finset.sum_sub_distrib, hp.2, hq.2]

end SimplexSetsAndZeroSum

section NormedSubspacesAndConvexSets

/-- Every finite-dimensional real normed space $E$ has covering dimension equal to its real
vector-space dimension $\dim_{\mathbb{R}} E$. -/
theorem coveringDim_normedSpace_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    coveringDim E = Module.finrank ℝ E := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  exact e.toHomeomorph.coveringDim_congr.trans (coveringDim_pi_real _)

/-- Every linear subspace $W \le \mathbb{R}^\iota$ ($\iota$ finite) has covering dimension equal
to $\dim_{\mathbb{R}} W$. -/
theorem coveringDim_submodule {ι : Type*} [Finite ι] (W : Submodule ℝ (ι → ℝ)) :
    coveringDim W = Module.finrank ℝ W := by
  have := Fintype.ofFinite ι
  exact coveringDim_normedSpace_finiteDimensional

private noncomputable def iccHomeomorphUnitCubeOne :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : Fin 1 → ℝ) 1 where
  toFun t := ⟨fun _ ↦ t.val, fun _ ↦ t.property.1, fun _ ↦ t.property.2⟩
  invFun u := ⟨u.val 0, u.property.1 0, u.property.2 0⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _

end NormedSubspacesAndConvexSets

end TopologicalSpace

namespace Convex

/-- A nonempty convex subset $C$ of a Hausdorff real topological vector space has covering
dimension $0$ iff $C$ is a subsingleton. -/
theorem coveringDim_eq_zero_iff_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {C : Set E} (hne : C.Nonempty) (hconv : Convex ℝ C) :
    coveringDim C = 0 ↔ C.Subsingleton := by
  refine ⟨fun hdim ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hnot
    let γ : Icc (0 : ℝ) 1 → C := fun t ↦
      ⟨AffineMap.lineMap x y t.val, hconv.lineMap_mem hx hy t.property⟩
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ Subtype.ext <|
      AffineMap.lineMap_injective ℝ hxy (congrArg Subtype.val h)
    have hle := (hγ_cont.isClosedEmbedding hγ_inj).coveringDim_le
    have h1 : coveringDim (Icc (0 : ℝ) 1) = 1 :=
      TopologicalSpace.iccHomeomorphUnitCubeOne.coveringDim_congr.trans (by simp)
    rw [h1, hdim] at hle
    exact absurd hle (by decide)
  · have : Subsingleton C := ⟨fun a b ↦ Subtype.ext (hsub a.property b.property)⟩
    have : Nonempty C := hne.to_subtype
    exact coveringDim_eq_zero_of_hasCoveringDimLE_zero (hasCoveringDimLE_zero_of_subsingleton C)

end Convex

namespace TopologicalSpace

section NormedSubspacesAndConvexSets

/-- A nonempty convex subset $C \subseteq \mathbb{R}^\iota$ has covering dimension $0$ iff $C$ is
a subsingleton. -/
theorem coveringDim_eq_zero_iff_subsingleton_of_convex {ι : Type*} {C : Set (ι → ℝ)}
    (hne : C.Nonempty) (hconv : Convex ℝ C) :
    coveringDim C = 0 ↔ C.Subsingleton :=
  hconv.coveringDim_eq_zero_iff_subsingleton hne

/-- Any translate $p + W$ of a linear subspace $W \le \mathbb{R}^\iota$ ($\iota$ finite) is
closed in `ι → ℝ`. -/
theorem isClosed_vadd_submodule {ι : Type*} [Finite ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) : IsClosed (p +ᵥ (W : Set (ι → ℝ))) := by
  have := Fintype.ofFinite ι
  have heq : p +ᵥ (W : Set (ι → ℝ)) = (fun x ↦ x - p) ⁻¹' (W : Set (ι → ℝ)) := by
    ext x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by simpa [← hxy] using hy, fun h ↦ ⟨x - p, h, by simp⟩⟩
  rw [heq]
  exact W.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

/-- The ambient affine simplex slice $(p + W) \cap \Delta_\iota$ is closed in `ι → ℝ`. -/
theorem isClosed_vadd_inter_stdSimplexSet {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) : IsClosed ((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) :=
  (isClosed_vadd_submodule p W).inter (isClosed_stdSimplexSet ι)

/-- The ambient affine simplex slice $(p + W) \cap \Delta_\iota$ is compact in `ι → ℝ`. -/
theorem isCompact_vadd_inter_stdSimplexSet {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) : IsCompact ((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) :=
  (isCompact_stdSimplexSet ι).of_isClosed_subset (isClosed_vadd_inter_stdSimplexSet p W)
    inter_subset_right

/-- The ambient affine simplex slice $(p + W) \cap \Delta_\iota$ is convex in `ι → ℝ`. -/
theorem convex_vadd_inter_stdSimplexSet {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) : Convex ℝ ((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) :=
  (W.convex.vadd p).inter (convex_stdSimplexSet ι)

/-- Any affine slice $\{q \in \Delta^\iota \mid q.\mathrm{weights} \in p + W\}$ is closed in
`Convexity.StdSimplex ℝ ι`. -/
theorem isClosed_vadd_inter_stdSimplex {ι : Type*} [Finite ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) :
    IsClosed {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} := by
  have := Fintype.ofFinite ι
  exact (isClosed_vadd_submodule p W).preimage
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).continuous

/-- Any affine slice $\{q \in \Delta^\iota \mid q.\mathrm{weights} \in p + W\}$ is compact in
`Convexity.StdSimplex ℝ ι`. -/
theorem isCompact_vadd_inter_stdSimplex {ι : Type*} [Finite ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) :
    IsCompact {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} :=
  (isClosed_vadd_inter_stdSimplex p W).isCompact

/-- Canonical homeomorphism transferring any preimage subset of `Convexity.StdSimplex ℝ ι` to the
corresponding subset of `stdSimplexSet ι`. -/
noncomputable def stdSimplexPreimageHomeomorphSet {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ S} ≃ₜ
      {q : stdSimplexSet ι | q.val ∈ S} where
  toFun q := ⟨stdSimplexHomeomorphSet ι q.val, q.property⟩
  invFun q := ⟨(stdSimplexHomeomorphSet ι).symm q.val, by
    change (((stdSimplexHomeomorphSet ι).symm q.val).weights : ι → ℝ) ∈ S
    rw [stdSimplexHomeomorphSet_symm_apply]
    exact q.property⟩
  left_inv q := Subtype.ext ((stdSimplexHomeomorphSet ι).left_inv q.val)
  right_inv q := Subtype.ext ((stdSimplexHomeomorphSet ι).right_inv q.val)
  continuous_toFun :=
    ((stdSimplexHomeomorphSet ι).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((stdSimplexHomeomorphSet ι).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Forward evaluation of `stdSimplexPreimageHomeomorphSet`. -/
@[simp, grind =]
theorem stdSimplexPreimageHomeomorphSet_apply {ι : Type*} [Fintype ι] (S : Set (ι → ℝ))
    (q : {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ S}) :
    ((stdSimplexPreimageHomeomorphSet S q).val : ι → ℝ) = q.val.weights := rfl

/-- Inverse evaluation of `stdSimplexPreimageHomeomorphSet`. -/
@[simp, grind =]
theorem stdSimplexPreimageHomeomorphSet_symm_apply {ι : Type*} [Fintype ι] (S : Set (ι → ℝ))
    (q : {q : stdSimplexSet ι | q.val ∈ S}) :
    (((stdSimplexPreimageHomeomorphSet S).symm q).val.weights : ι → ℝ) = q.val.val := by
  change (((stdSimplexHomeomorphSet ι).symm q.val).weights : ι → ℝ) = q.val.val
  exact stdSimplexHomeomorphSet_symm_apply ι q.val

private def sliceSubtypeHomeomorphAmbient {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    {q : stdSimplexSet ι | q.val ∈ S} ≃ₜ ↥(S ∩ stdSimplexSet ι) :=
  (Set.subtypeInterHomeomorph (stdSimplexSet ι) S).trans
    (Homeomorph.setCongr (Set.inter_comm (stdSimplexSet ι) S))

/-- A nonempty affine slice of `stdSimplexSet ι` has covering dimension $0$ iff it is a
subsingleton. -/
theorem coveringDim_vadd_inter_stdSimplexSet_eq_zero_iff_subsingleton {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (W : Submodule ℝ (ι → ℝ))
    (hne : {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))}.Nonempty) :
    coveringDim {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} = 0 ↔
      {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))}.Subsingleton := by
  let e := sliceSubtypeHomeomorphAmbient (p +ᵥ (W : Set (ι → ℝ)))
  have hne' : ((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨q.val, hq, q.property⟩
  rw [e.coveringDim_congr,
    coveringDim_eq_zero_iff_subsingleton_of_convex hne' (convex_vadd_inter_stdSimplexSet p W)]
  refine ⟨fun h q₁ hq₁ q₂ hq₂ ↦ Subtype.ext (h ⟨hq₁, q₁.property⟩ ⟨hq₂, q₂.property⟩),
    fun h x hx y hy ↦ congrArg Subtype.val (h (x := ⟨x, hx.2⟩) hx.1 (y := ⟨y, hy.2⟩) hy.1)⟩

/-- A nonempty affine slice of `Convexity.StdSimplex ℝ ι` has covering dimension $0$ iff it is a
subsingleton. -/
theorem coveringDim_vadd_inter_stdSimplex_eq_zero_iff_subsingleton {ι : Type*} [Finite ι]
    (p : ι → ℝ) (W : Submodule ℝ (ι → ℝ))
    (hne : {q : Convexity.StdSimplex ℝ ι |
      (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))}.Nonempty) :
    coveringDim {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} =
      0 ↔
      {q : Convexity.StdSimplex ℝ ι |
        (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))}.Subsingleton := by
  have := Fintype.ofFinite ι
  let e := stdSimplexPreimageHomeomorphSet (p +ᵥ (W : Set (ι → ℝ)))
  have hne' : {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))}.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨stdSimplexHomeomorphSet ι q, hq⟩
  rw [e.coveringDim_congr, coveringDim_vadd_inter_stdSimplexSet_eq_zero_iff_subsingleton p W hne']
  refine ⟨fun h q₁ hq₁ q₂ hq₂ ↦ ?_, fun h q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  · exact (stdSimplexHomeomorphSet ι).injective (h (x := stdSimplexHomeomorphSet ι q₁) hq₁
      (y := stdSimplexHomeomorphSet ι q₂) hq₂)
  · exact (stdSimplexHomeomorphSet ι).symm.injective
      (h (x := (stdSimplexHomeomorphSet ι).symm q₁) (by simpa using hq₁)
        (y := (stdSimplexHomeomorphSet ι).symm q₂) (by simpa using hq₂))

/-- A nonempty ambient affine slice $(p + W) \cap \Delta_\iota$ has covering dimension $0$ iff it
is a subsingleton. -/
theorem coveringDim_inter_stdSimplexSet_eq_zero_iff_subsingleton {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (W : Submodule ℝ (ι → ℝ))
    (hne : ((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι).Nonempty) :
    coveringDim ↥((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) = 0 ↔
      ((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι).Subsingleton :=
  coveringDim_eq_zero_iff_subsingleton_of_convex hne (convex_vadd_inter_stdSimplexSet p W)

end NormedSubspacesAndConvexSets

section SimplexSliceDimension

/-- Unconditional upper bound: the covering dimension of any affine slice of `stdSimplexSet ι` by
$p + W$ is at most $\dim_{\mathbb{R}} W$. -/
theorem coveringDim_vadd_inter_stdSimplexSet_le {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) :
    coveringDim {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} ≤ Module.finrank ℝ W := by
  have : CompactSpace ↥((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) :=
    isCompact_iff_compactSpace.mp (isCompact_vadd_inter_stdSimplexSet p W)
  have : CompactSpace {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} :=
    (sliceSubtypeHomeomorphAmbient (p +ᵥ (W : Set (ι → ℝ)))).symm.compactSpace
  let f : {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} → W := fun q ↦
    ⟨q.val.val - p, by
      rcases Set.mem_vadd_set.mp q.property with ⟨w, hw, hpw⟩
      rw [vadd_eq_add] at hpw
      simpa [← hpw] using hw⟩
  have hf_cont : Continuous f :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).sub continuous_const).subtype_mk _
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ Subtype.ext <| Subtype.ext <|
    sub_left_inj.mp (congrArg Subtype.val h)
  exact (hf_cont.isClosedEmbedding hf_inj).coveringDim_le.trans_eq (coveringDim_submodule W)

/-- Unconditional upper bound: the covering dimension of any affine slice of
`Convexity.StdSimplex ℝ ι` by $p + W$ is at most $\dim_{\mathbb{R}} W$. -/
theorem coveringDim_vadd_inter_stdSimplex_le {ι : Type*} [Finite ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) :
    coveringDim {q : Convexity.StdSimplex ℝ ι |
      (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} ≤ Module.finrank ℝ W := by
  have := Fintype.ofFinite ι
  exact (stdSimplexPreimageHomeomorphSet _).coveringDim_congr.trans_le
    (coveringDim_vadd_inter_stdSimplexSet_le p W)

/-- Unconditional upper bound for the ambient intersection $(p + W) \cap \Delta_\iota \subseteq
\mathbb{R}^\iota$. -/
theorem coveringDim_inter_stdSimplexSet_le {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) :
    coveringDim ↥((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) ≤ Module.finrank ℝ W :=
  (sliceSubtypeHomeomorphAmbient _).symm.coveringDim_congr.trans_le
    (coveringDim_vadd_inter_stdSimplexSet_le p W)

private lemma nat_le_coveringDim_slice_of_linearMap {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : p ∈ stdSimplexSet ι) {W : Submodule ℝ (ι → ℝ)}
    (hW : W ≤ Submodule.zeroSum ℝ ℝ ι) {k : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] W)
    (hL_inj : Function.Injective L)
    (hL_zero : ∀ x ∈ Icc (0 : Fin k → ℝ) 1, ∀ i : ι, p i = 0 → 0 ≤ (L x).val i) :
    (k : WithBot ℕ∞) ≤ coveringDim {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} := by
  classical
  let Spos : Finset ι := Finset.univ.filter (fun i ↦ 0 < p i)
  have hSpos_ne : Spos.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hp0 : ∀ i : ι, p i = 0 := fun i ↦ by
      have hi : ¬ 0 < p i := fun hpos ↦ by
        have : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hne] at this
        exact Finset.notMem_empty i this
      exact le_antisymm (not_lt.mp hi) (hp.1 i)
    have hsum := hp.2
    simp [hp0] at hsum
  let m : ℝ := Spos.inf' hSpos_ne p
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hSpos_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hm_le : ∀ i : ι, p i ≠ 0 → m ≤ p i := fun i hi ↦
    (Finset.inf'_le_iff hSpos_ne).mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hp.1 i) hi.symm⟩, le_rfl⟩
  let B : ℝ := 1 + ∑ j : Fin k, ‖(L (Pi.single j 1)).val‖
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ j : Fin k, ‖(L (Pi.single j 1)).val‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let r : ℝ := m / B
  have hr_pos : 0 < r := div_pos hm_pos hB_pos
  have hmem : ∀ x ∈ Icc (0 : Fin k → ℝ) 1, p + r • (L x).val ∈ stdSimplexSet ι := by
    intro x hx
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hpi : p i = 0
      · have h0 := hL_zero x hx i hpi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpi, zero_add]
        exact mul_nonneg hr_pos.le h0
      · have hmpi := hm_le i hpi
        have hx_eq : x = ∑ j : Fin k, x j • Pi.single j (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        have hLx : (L x).val i = ∑ j : Fin k, x j * (L (Pi.single j 1)).val i := by
          conv_lhs => rw [hx_eq, map_sum]
          simp [map_smul, Finset.sum_apply, smul_eq_mul]
        have habs : |(L x).val i| ≤ B := by
          rw [hLx]
          calc |∑ j : Fin k, x j * (L (Pi.single j 1)).val i|
            _ ≤ ∑ j : Fin k, |x j * (L (Pi.single j 1)).val i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin k, |x j| * |(L (Pi.single j 1)).val i| := by
              refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
            _ ≤ ∑ j : Fin k, 1 * ‖(L (Pi.single j 1)).val‖ := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_
                (by simpa using norm_le_pi_norm (L (Pi.single j 1)).val i)
                (abs_nonneg _) zero_le_one
              have hxj0 : (0 : ℝ) ≤ x j := hx.1 j
              have hxj1 : x j ≤ 1 := hx.2 j
              rw [abs_le]
              exact ⟨by linarith, hxj1⟩
            _ = ∑ j : Fin k, ‖(L (Pi.single j 1)).val‖ := by simp
            _ ≤ B := by dsimp [B]; linarith
        have hr_bound : r * |(L x).val i| ≤ m := by
          calc r * |(L x).val i| ≤ (m / B) * B := mul_le_mul_of_nonneg_left habs hr_pos.le
            _ = m := div_mul_cancel₀ m hB_pos.ne'
        have hneg : -(r * (L x).val i) ≤ p i :=
          ((neg_le_abs _).trans (by rw [abs_mul, abs_of_pos hr_pos])).trans (hr_bound.trans hmpi)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    · have hzero : ∑ i : ι, (L x).val i = 0 := Submodule.mem_zeroSum_iff.mp (hW (L x).property)
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, hp.2]
  let f : Icc (0 : Fin k → ℝ) 1 → {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} :=
    fun x ↦ ⟨⟨p + r • (L x.val).val, hmem x.val x.property⟩, r • (L x.val).val, W.smul_mem r
        (L x.val).property,
      by simp [vadd_eq_add]⟩
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_const.add ((continuous_subtypeVal.comp (hL_cont.comp
      continuous_subtypeVal)).const_smul r)
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have hval : p + r • (L x₁.val).val = p + r • (L x₂.val).val :=
      congrArg (fun z ↦ z.val.val) h
    have hsmul : r • (L x₁.val) = r • (L x₂.val) :=
      Subtype.ext (add_left_cancel hval)
    exact Subtype.ext (hL_inj (smul_right_injective W hr_pos.ne' hsmul))
  have hle := (hf_cont.isClosedEmbedding hf_inj).coveringDim_le
  rwa [coveringDim_unitCube_pi k] at hle

/-- **Exact dimension of affine simplex slices**: if $p \in \Delta_\iota$ has at most one zero
coordinate (`{i | p i = 0}.Subsingleton`) and `W ≤ Submodule.zeroSum ℝ ℝ ι`, then
$\dim((p + W) \cap \Delta_\iota) = \dim_{\mathbb{R}} W$. -/
theorem coveringDim_vadd_inter_stdSimplexSet_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ stdSimplexSet ι) {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ Submodule.zeroSum ℝ ℝ ι)
    (hsub : Set.Subsingleton {i : ι | p i = 0}) :
    coveringDim {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} = Module.finrank ℝ W := by
  refine le_antisymm (coveringDim_vadd_inter_stdSimplexSet_le p W) ?_
  set d := Module.finrank ℝ W
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rw [hd0]
    have hne : Nonempty {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} :=
      ⟨⟨⟨p, hp⟩, 0, W.zero_mem, by simp [vadd_eq_add]⟩⟩
    exact_mod_cast coveringDim_nonneg_of_nonempty _
  · by_cases hzero : ∀ w ∈ W, ∀ i : ι, p i = 0 → w i = 0
    · let e : (Fin d → ℝ) ≃ₗ[ℝ] W :=
        LinearEquiv.ofFinrankEq (Fin d → ℝ) W ((Module.finrank_fin_fun ℝ).trans rfl)
      exact nat_le_coveringDim_slice_of_linearMap hp hW e.toLinearMap e.injective
        fun x _ i hi ↦ le_of_eq (hzero _ (e x).property i hi).symm
    · push Not at hzero
      rcases hzero with ⟨w₀_raw, hw₀_raw_mem, i₀, hpi₀, hw₀_raw_ne⟩
      let w₀ : W := ⟨(w₀_raw i₀)⁻¹ • w₀_raw, W.smul_mem _ hw₀_raw_mem⟩
      have hw₀_i₀ : w₀.val i₀ = 1 := by simp [w₀, inv_mul_cancel₀ hw₀_raw_ne]
      let φ : W →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ w.val i₀
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hφ_range : LinearMap.range φ = ⊤ :=
        LinearMap.range_eq_top.mpr fun r ↦ ⟨r • w₀, by simp [φ, hw₀_i₀]⟩
      let K := LinearMap.ker φ
      have hrank := φ.finrank_range_add_finrank_ker
      rw [hφ_range, finrank_top, Module.finrank_self] at hrank
      let m' := d - 1
      have hm'_eq : m' + 1 = d := Nat.sub_add_cancel hd_pos
      have hK_finrank : Module.finrank ℝ K = m' := by dsimp [m', K]; omega
      have : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
      let eK : (Fin m' → ℝ) ≃ₗ[ℝ] K :=
        LinearEquiv.ofFinrankEq (Fin m' → ℝ) K ((Module.finrank_fin_fun ℝ).trans hK_finrank.symm)
      let L : (Fin (m' + 1) → ℝ) →ₗ[ℝ] W :=
        { toFun := fun x ↦ (eK (Fin.init x)).val + x (Fin.last m') • w₀
          map_add' := fun x y ↦ by
            have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := rfl
            rw [hinit, map_add]
            simp only [Submodule.coe_add, Pi.add_apply, add_smul]
            abel
          map_smul' := fun c x ↦ by
            have hinit : Fin.init (c • x) = c • Fin.init x := rfl
            rw [hinit, map_smul]
            exact Subtype.ext (by ext i; simp [smul_add]; ring) }
      have hL_inj : Function.Injective L := fun x y hxy ↦ by
        have hφ_eq : φ (L x) = φ (L y) := congrArg φ hxy
        have hφ_val : ∀ z : Fin (m' + 1) → ℝ, φ (L z) = z (Fin.last m') := fun z ↦ by
          have hk : ((eK (Fin.init z)).val : W).val i₀ = 0 := (eK (Fin.init z)).property
          simp [L, φ, hk, hw₀_i₀]
        have hlast : x (Fin.last m') = y (Fin.last m') := by
          simpa [hφ_val] using hφ_eq
        have heK_eq : eK (Fin.init x) = eK (Fin.init y) := by
          have hsub_eq : (eK (Fin.init x)).val = (eK (Fin.init y)).val := by
            have h1 : (eK (Fin.init x)).val + x (Fin.last m') • w₀ =
                (eK (Fin.init y)).val + y (Fin.last m') • w₀ := hxy
            rw [hlast] at h1
            exact add_right_cancel h1
          exact Subtype.ext hsub_eq
        have hinit : Fin.init x = Fin.init y := eK.injective heK_eq
        ext j
        refine Fin.lastCases hlast (fun k ↦ congrFun hinit k) j
      have hL_zero : ∀ x ∈ Icc (0 : Fin (m' + 1) → ℝ) 1, ∀ i : ι, p i = 0 → 0 ≤ (L x).val i := by
        intro x hx i hpi
        have hi_eq : i = i₀ := hsub hpi hpi₀
        rw [hi_eq]
        have hk : ((eK (Fin.init x)).val : W).val i₀ = 0 := (eK (Fin.init x)).property
        have hval : (L x).val i₀ = x (Fin.last m') := by
          simp [L, hk, hw₀_i₀]
        rw [hval]
        exact hx.1 (Fin.last m')
      have hle := nat_le_coveringDim_slice_of_linearMap hp hW L hL_inj hL_zero
      rwa [hm'_eq] at hle

/-- Exact dimension of affine slices of `Convexity.StdSimplex ℝ ι`. -/
theorem coveringDim_vadd_inter_stdSimplex_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ stdSimplexSet ι) {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ Submodule.zeroSum ℝ ℝ ι)
    (hsub : Set.Subsingleton {i : ι | p i = 0}) :
    coveringDim {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} =
      Module.finrank ℝ W :=
  (stdSimplexPreimageHomeomorphSet _).coveringDim_congr.trans
    (coveringDim_vadd_inter_stdSimplexSet_eq hp hW hsub)

/-- Exact dimension of the ambient intersection $(p + W) \cap \Delta_\iota$. -/
theorem coveringDim_inter_stdSimplexSet_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ stdSimplexSet ι) {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ Submodule.zeroSum ℝ ℝ ι)
    (hsub : Set.Subsingleton {i : ι | p i = 0}) :
    coveringDim ↥((p +ᵥ (W : Set (ι → ℝ))) ∩ stdSimplexSet ι) = Module.finrank ℝ W :=
  (sliceSubtypeHomeomorphAmbient _).symm.coveringDim_congr.trans
    (coveringDim_vadd_inter_stdSimplexSet_eq hp hW hsub)

/-- Exact dimension of an interior affine slice of `stdSimplexSet ι`. -/
theorem coveringDim_vadd_inter_stdSimplexSet_eq_of_interior {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ stdSimplexInterior ι) {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ Submodule.zeroSum ℝ ℝ ι) :
    coveringDim {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} = Module.finrank ℝ W :=
  coveringDim_vadd_inter_stdSimplexSet_eq (stdSimplexInterior_subset_stdSimplexSet ι hp) hW
    ((mem_stdSimplexInterior_or_codimOneFacet_iff
      (stdSimplexInterior_subset_stdSimplexSet ι hp)).mp (Or.inl hp))

/-- Exact dimension of an open codimension-$1$ facet slice of `stdSimplexSet ι`. -/
theorem coveringDim_vadd_inter_stdSimplexSet_eq_of_codimOneFacet {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : p ∈ stdSimplexCodimOneFacet ι) {W : Submodule ℝ (ι → ℝ)}
    (hW : W ≤ Submodule.zeroSum ℝ ℝ ι) :
    coveringDim {q : stdSimplexSet ι | q.val ∈ p +ᵥ (W : Set (ι → ℝ))} = Module.finrank ℝ W :=
  coveringDim_vadd_inter_stdSimplexSet_eq (stdSimplexCodimOneFacet_subset_stdSimplexSet ι hp) hW
    ((mem_stdSimplexInterior_or_codimOneFacet_iff
      (stdSimplexCodimOneFacet_subset_stdSimplexSet ι hp)).mp (Or.inr hp))

/-- Exact dimension of an interior affine slice of `Convexity.StdSimplex ℝ ι`. -/
theorem coveringDim_vadd_inter_stdSimplex_eq_of_interior {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ stdSimplexInterior ι) {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ Submodule.zeroSum ℝ ℝ ι) :
    coveringDim {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} =
      Module.finrank ℝ W :=
  coveringDim_vadd_inter_stdSimplex_eq (stdSimplexInterior_subset_stdSimplexSet ι hp) hW
    ((mem_stdSimplexInterior_or_codimOneFacet_iff
      (stdSimplexInterior_subset_stdSimplexSet ι hp)).mp (Or.inl hp))

/-- Exact dimension of an open codimension-$1$ facet slice of `Convexity.StdSimplex ℝ ι`. -/
theorem coveringDim_vadd_inter_stdSimplex_eq_of_codimOneFacet {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : p ∈ stdSimplexCodimOneFacet ι) {W : Submodule ℝ (ι → ℝ)}
    (hW : W ≤ Submodule.zeroSum ℝ ℝ ι) :
    coveringDim {q : Convexity.StdSimplex ℝ ι | (q.weights : ι → ℝ) ∈ p +ᵥ (W : Set (ι → ℝ))} =
      Module.finrank ℝ W :=
  coveringDim_vadd_inter_stdSimplex_eq (stdSimplexCodimOneFacet_subset_stdSimplexSet ι hp) hW
    ((mem_stdSimplexInterior_or_codimOneFacet_iff
      (stdSimplexCodimOneFacet_subset_stdSimplexSet ι hp)).mp (Or.inr hp))

/-- Exact covering dimension of `stdSimplexSet ι` when $\iota$ is nonempty:
$\dim(\Delta_\iota) = |\iota| - 1$. -/
theorem coveringDim_stdSimplexSet (ι : Type*) [Fintype ι] [Nonempty ι] :
    coveringDim (stdSimplexSet ι) = (Fintype.card ι - 1 : ℕ) := by
  let p : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp : p ∈ stdSimplexInterior ι :=
    ⟨fun _ ↦ inv_pos.mpr hcard, by simp [p]⟩
  have huniv : {q : stdSimplexSet ι | q.val ∈ p +ᵥ (Submodule.zeroSum ℝ ℝ ι : Set (ι → ℝ))} =
      univ := by
    refine eq_univ_of_forall fun q ↦ ?_
    refine Set.mem_vadd_set.mpr ⟨q.val - p, sub_mem_zeroSum q.property
      (stdSimplexInterior_subset_stdSimplexSet ι hp), ?_⟩
    simp [vadd_eq_add]
  have hcongr : stdSimplexSet ι ≃ₜ
      {q : stdSimplexSet ι | q.val ∈ p +ᵥ (Submodule.zeroSum ℝ ℝ ι : Set (ι → ℝ))} :=
    (Homeomorph.Set.univ (stdSimplexSet ι)).symm.trans (Homeomorph.setCongr huniv.symm)
  rw [hcongr.coveringDim_congr,
    coveringDim_vadd_inter_stdSimplexSet_eq_of_interior hp le_rfl,
    ← AffineSubspace.direction_sumEq_eq_zeroSum ‹Nonempty ι› (0 : ℝ),
    AffineSubspace.finrank_direction_sumEq ‹Nonempty ι› (0 : ℝ)]

/-- Exact covering dimension of `Convexity.StdSimplex ℝ ι` when $\iota$ is nonempty finite:
$\dim(\Delta_\iota) = |\iota| - 1$. -/
theorem coveringDim_stdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    coveringDim (Convexity.StdSimplex ℝ ι) = (Fintype.card ι - 1 : ℕ) :=
  (stdSimplexHomeomorphSet ι).coveringDim_congr.trans (coveringDim_stdSimplexSet ι)

/-- The empty standard simplex set `stdSimplexSet ι` (when $\iota$ is empty) has covering dimension
$\bot$. -/
theorem coveringDim_stdSimplexSet_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι] :
    coveringDim (stdSimplexSet ι) = ⊥ := by
  have : IsEmpty (stdSimplexSet ι) := ⟨fun p ↦ by have h := p.property.2; simp at h⟩
  exact coveringDim_of_isEmpty _

/-- The empty standard simplex `Convexity.StdSimplex ℝ ι` (when $\iota$ is empty) has covering
dimension $\bot$. -/
theorem coveringDim_stdSimplex_of_isEmpty (ι : Type*) [IsEmpty ι] :
    coveringDim (Convexity.StdSimplex ℝ ι) = ⊥ := by
  have : IsEmpty (Convexity.StdSimplex ℝ ι) :=
    ⟨fun w ↦ isEmptyElim (Classical.choice w.nonempty)⟩
  exact coveringDim_of_isEmpty _

end SimplexSliceDimension

section SimplexSliceWitnesses

private lemma span_fin_four_le_zeroSum :
    (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ)) ≤ Submodule.zeroSum ℝ ℝ (Fin 4) := by
  rw [Submodule.span_le, singleton_subset_iff, SetLike.mem_coe, Submodule.mem_zeroSum_iff,
    Fin.sum_univ_four]
  norm_num

private lemma finrank_span_fin_four_eq_one :
    Module.finrank ℝ (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ)) = 1 := by
  refine finrank_span_singleton fun h ↦ ?_
  have h0 : (![1, -1, -1, 1] : Fin 4 → ℝ) 0 = 0 := congrFun h 0
  norm_num at h0

/-- Nontrivial witness: the $2$-simplex `Convexity.StdSimplex ℝ (Fin 3)` has covering dimension
$2$. -/
theorem coveringDim_stdSimplex_fin_three :
    coveringDim (Convexity.StdSimplex ℝ (Fin 3)) = 2 := by
  simpa using coveringDim_stdSimplex (Fin 3)

/-- Interior slice witness on $\Delta^3$: slicing along $\mathbb{R} \cdot (1, -1, -1, 1)$ at the
barycenter $(1/4, 1/4, 1/4, 1/4)$ has covering dimension $1$. -/
theorem coveringDim_vadd_inter_stdSimplexSet_fin_four_interior :
    coveringDim {q : stdSimplexSet (Fin 4) |
      q.val ∈ (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) +ᵥ
        (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} = 1 := by
  have hp : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ stdSimplexInterior (Fin 4) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]; norm_num
  rw [coveringDim_vadd_inter_stdSimplexSet_eq_of_interior hp span_fin_four_le_zeroSum,
    finrank_span_fin_four_eq_one]
  norm_num

/-- Open codimension-$1$ facet slice witness on $\Delta^3$: slicing along
$\mathbb{R} \cdot (1, -1, -1, 1)$ at $(1/2, 0, 1/4, 1/4)$ has covering dimension $1$. -/
theorem coveringDim_vadd_inter_stdSimplexSet_fin_four_codimOneFacet :
    coveringDim {q : stdSimplexSet (Fin 4) |
      q.val ∈ (![1 / 2, 0, 1 / 4, 1 / 4] : Fin 4 → ℝ) +ᵥ
        (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} = 1 := by
  have hp_set : (![1 / 2, 0, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ stdSimplexSet (Fin 4) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]; norm_num
  have hp : (![1 / 2, 0, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ stdSimplexCodimOneFacet (Fin 4) := by
    refine ⟨hp_set, 1, by norm_num, fun j hj ↦ ?_⟩
    rcases j with ⟨_ | _ | _ | _ | k, hk⟩ <;>
      [norm_num at hj; rfl; norm_num at hj; norm_num at hj; omega]
  rw [coveringDim_vadd_inter_stdSimplexSet_eq_of_codimOneFacet hp
    span_fin_four_le_zeroSum, finrank_span_fin_four_eq_one]
  norm_num

private lemma mem_fin_four_codimTwo_slice_iff (q : stdSimplexSet (Fin 4)) :
    q.val ∈ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) +ᵥ
      (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ)) ↔
      q.val = ![1 / 2, 1 / 2, 0, 0] := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rcases Set.mem_vadd_set.mp hq with ⟨w, hw, hpw⟩
    rw [vadd_eq_add] at hpw
    rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    have h2 : 0 ≤ q.val 2 := q.property.1 2
    have h3 : 0 ≤ q.val 3 := q.property.1 3
    rw [← hpw] at h2 h3
    norm_num at h2 h3
    have ht0 : t = 0 := by linarith
    rw [← hpw, ht0, zero_smul, add_zero]
  · refine Set.mem_vadd_set.mpr ⟨0, Submodule.zero_mem _, ?_⟩
    simp [vadd_eq_add, hq]

/-- Codimension-$2$ sharpness witness on $\Delta^3$: slicing along
$\mathbb{R} \cdot (1, -1, -1, 1)$ at $(1/2, 1/2, 0, 0)$ collapses to the singleton
$\{(1/2, 1/2, 0, 0)\}$. -/
theorem vadd_inter_stdSimplexSet_fin_four_codimTwo_eq_singleton :
    ∃ hp : (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) ∈ stdSimplexSet (Fin 4),
      {q : stdSimplexSet (Fin 4) |
        q.val ∈ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) +ᵥ
          (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} =
        {⟨![1 / 2, 1 / 2, 0, 0], hp⟩} := by
  have hp : (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) ∈ stdSimplexSet (Fin 4) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]; norm_num
  refine ⟨hp, Set.ext fun q ↦ ?_⟩
  simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff] using
    mem_fin_four_codimTwo_slice_iff q

/-- The codimension-$2$ slice at $(1/2, 1/2, 0, 0)$ along $\mathbb{R} \cdot (1, -1, -1, 1)$ has
covering dimension $0$. -/
theorem coveringDim_vadd_inter_stdSimplexSet_fin_four_codimTwo_eq_zero :
    coveringDim {q : stdSimplexSet (Fin 4) |
      q.val ∈ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) +ᵥ
        (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} = 0 := by
  obtain ⟨hp, hsing⟩ := vadd_inter_stdSimplexSet_fin_four_codimTwo_eq_singleton
  have : Subsingleton {q : stdSimplexSet (Fin 4) |
      q.val ∈ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) +ᵥ
        (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} := by
    rw [hsing]; infer_instance
  have : Nonempty {q : stdSimplexSet (Fin 4) |
      q.val ∈ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) +ᵥ
        (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} :=
    ⟨⟨⟨![1 / 2, 1 / 2, 0, 0], hp⟩, (mem_fin_four_codimTwo_slice_iff _).mpr rfl⟩⟩
  exact coveringDim_eq_zero_of_hasCoveringDimLE_zero (hasCoveringDimLE_zero_of_subsingleton _)

/-- Sharpness gap: at the codimension-$2$ point $(1/2, 1/2, 0, 0) \in \Delta^3$, the slice
covering dimension is strictly smaller than $\dim_{\mathbb{R}} W = 1$. -/
theorem coveringDim_vadd_inter_stdSimplexSet_fin_four_codimTwo_lt :
    coveringDim {q : stdSimplexSet (Fin 4) |
      q.val ∈ (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) +ᵥ
        (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ) : Set (Fin 4 → ℝ))} <
      Module.finrank ℝ (ℝ ∙ (![1, -1, -1, 1] : Fin 4 → ℝ)) := by
  rw [coveringDim_vadd_inter_stdSimplexSet_fin_four_codimTwo_eq_zero,
    finrank_span_fin_four_eq_one]
  norm_num

end SimplexSliceWitnesses

end TopologicalSpace
