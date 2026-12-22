module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.Polyhedron.Simplex

/-!
# Polyhedral Facet Theory, Lineality Decomposition, and Simplex Duality

Reusable polyhedral geometry on finite coordinate spaces `n → ℝ` and `Fin n → ℝ`, built on
`Matrix.halfspacePolyhedron`, `TauCeti.IsConvexPolyhedron`, `Set.recessionCone`,
`Convex.IsPolytope`, `Convex.IsFace`, and `Convex.IsFacet`:

- Half-space intersections, active-row facets, irredundant H-representations, interior/frontier
  and facet relative-interior characterizations, bijection with `Convex.IsFacet`, and existence
  of irredundant H-representations for full-dimensional polyhedra.
- Lineality subspace, dot-product orthogonal complement, Minkowski sum decomposition
  $K = (K \cap L^\perp) + L$, and pointedness of bounded sets and orthogonal slices.
- Full-dimensional simplex facet–vertex duality (`IsFullDimSimplex`), uniform bounded perturbation
  stability, and `Fin 2 → ℝ` witnesses.

## Main declarations

- `Optimization.LatticeFree.halfspaceInter`, `Optimization.LatticeFree.halfspaceFacet`,
  `Optimization.LatticeFree.IsIrredundantHalfspaceRep`
- `Optimization.LatticeFree.interior_halfspaceInter_eq`,
  `Optimization.LatticeFree.mem_intrinsicInterior_halfspaceFacet_iff`,
  `Optimization.LatticeFree.frontier_halfspaceInter_eq_iUnion_halfspaceFacet`,
  `Optimization.LatticeFree.halfspaceFacet_isFacet`,
  `Optimization.LatticeFree.isFacet_halfspaceInter_iff`,
  `Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron`
- `Optimization.LatticeFree.linealitySubmodule`, `Optimization.LatticeFree.dotOrthogonal`,
  `Optimization.LatticeFree.isCompl_linealitySubmodule_dotOrthogonal`,
  `Optimization.LatticeFree.eq_orthogonalSlice_add_linealitySubmodule`,
  `Optimization.LatticeFree.linealitySubmodule_halfspaceInter`,
  `Optimization.LatticeFree.linealitySubmodule_eq_bot_of_isBounded`,
  `Optimization.LatticeFree.linealitySubmodule_orthogonalSlice_eq_bot`
- `Optimization.LatticeFree.IsFullDimSimplex`,
  `Optimization.LatticeFree.isFullDimSimplex_iff_exists_irredundant_halfspaceInter`,
  `exists_affineIndependent_convexHull_of_isIrredundantHalfspaceRep_fin_succ`
- `Optimization.LatticeFree.exists_pos_perturbed_halfspaceInter_subset`
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise Matrix

namespace Optimization.LatticeFree

/-! ### Private linear and metric helpers -/

private def dotCLM {n : Type*} [Fintype n] (v : n → ℝ) : StrongDual ℝ (n → ℝ) :=
  ∑ j : n, v j • ContinuousLinearMap.proj j

private lemma dotCLM_apply {n : Type*} [Fintype n] (v x : n → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

private lemma continuous_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) :
    Continuous fun x : n → ℝ ↦ v ⬝ᵥ x := by
  have heq : (fun x : n → ℝ ↦ v ⬝ᵥ x) = ⇑(dotCLM v) := funext fun x ↦ (dotCLM_apply v x).symm
  rw [heq]; exact (dotCLM v).continuous

private lemma dotCLM_ne_zero {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) : dotCLM v ≠ 0 := by
  classical
  intro h0; apply hv; ext j
  simpa [dotCLM_apply, dotProduct_single] using DFunLike.congr_fun h0 (Pi.single j (1 : ℝ))

private def dotSubAff {n : Type*} [Fintype n] (v : n → ℝ) (c : ℝ) : (n → ℝ) →ᴬ[ℝ] ℝ :=
  (dotCLM v).toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) c

private lemma dotSubAff_apply {n : Type*} [Fintype n] (v x : n → ℝ) (c : ℝ) :
    dotSubAff v c x = v ⬝ᵥ x - c := by simp [dotSubAff, dotCLM_apply]

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have ⟨j₀, hj₀⟩ : ∃ j : n, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩

private lemma abs_dotProduct_le_card_mul_norm {n : Type*} [Fintype n] (v w : n → ℝ) :
    |v ⬝ᵥ w| ≤ (Fintype.card n : ℝ) * ‖v‖ * ‖w‖ := by
  calc |v ⬝ᵥ w| ≤ ∑ j : n, |v j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |v j| * |w j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : n, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖v‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private lemma exists_pos_smul_add_mem_of_mem_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {x : E}
    (hx : x ∈ interior K) (w : E) : ∃ t : ℝ, 0 < t ∧ x + t • w ∈ K := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp hx))).exists

private lemma eq_zero_of_ray_mem_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hb : Bornology.IsBounded K) {x₀ v : E}
    (hray : ∀ t : ℝ, 0 < t → x₀ + t • v ∈ K) : v = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hb
  by_contra hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have htp : 0 < t := div_pos (by positivity) hvp
  have hbd : ‖x₀ + t • v‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • v) x₀
  have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
  linarith [le_max_left R 0]

private lemma affineDim_eq_finrank_of_interior_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hint : (interior K).Nonempty) :
    Convex.affineDim K = Module.finrank ℝ E := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcb : Metric.closedBall x (r / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  refine le_antisymm (Submodule.finrank_le (vectorSpan ℝ K)) ?_
  rw [← Convex.affineDim_closedBall_eq_finrank x (half_pos hr)]
  exact Convex.affineDim_mono hcb

/-! ### Half-space intersections, facets, and irredundant representations -/

section Halfspace

variable {m n : Type*} [Fintype n]

/-- Half-space polyhedron `{x : n → ℝ | ∀ i, a i ⬝ᵥ x ≤ b i}`, realized directly as
`Matrix.halfspacePolyhedron (Matrix.of a) b`. -/
def halfspaceInter (a : m → n → ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  Matrix.halfspacePolyhedron (Matrix.of a) b

lemma halfspaceInter_def (a : m → n → ℝ) (b : m → ℝ) :
    halfspaceInter a b = Matrix.halfspacePolyhedron (Matrix.of a) b := rfl

@[simp, grind =]
lemma mem_halfspaceInter_iff {a : m → n → ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ halfspaceInter a b ↔ ∀ i, a i ⬝ᵥ x ≤ b i := by
  rw [halfspaceInter_def, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]; rfl

/-- Every half-space intersection is convex. -/
theorem convex_halfspaceInter (a : m → n → ℝ) (b : m → ℝ) : Convex ℝ (halfspaceInter a b) :=
  (Matrix.of a).convex_halfspacePolyhedron b

/-- Every half-space intersection is closed. -/
theorem isClosed_halfspaceInter (a : m → n → ℝ) (b : m → ℝ) : IsClosed (halfspaceInter a b) :=
  (Matrix.of a).isClosed_halfspacePolyhedron b

/-- A finite half-space intersection is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_halfspaceInter [Finite m] (a : m → n → ℝ) (b : m → ℝ) :
    TauCeti.IsConvexPolyhedron (halfspaceInter a b) := by
  have heq : halfspaceInter a b = {x : n → ℝ | ∀ i : m, dotSubAff (a i) (b i) x ≤ 0} := by
    ext x; simp [dotSubAff_apply]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall fun i ↦ dotSubAff (a i) (b i)

/-- The recession cone of a nonempty half-space polyhedron `halfspaceInter a b` is the homogeneous
half-space cone `halfspaceInter a 0`. -/
theorem recessionCone_halfspaceInter {a : m → n → ℝ} {b : m → ℝ}
    (hne : (halfspaceInter a b).Nonempty) :
    (Set.recessionCone ℝ (halfspaceInter a b) : Set (n → ℝ)) = halfspaceInter a 0 :=
  (Matrix.of a).recessionCone_halfspacePolyhedron hne

/-- If `m` is finite and there is a strictly feasible point `x₀`, the topological interior of
`halfspaceInter a b` consists precisely of the points where every inequality is strict. -/
theorem interior_halfspaceInter_eq [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hstrict : ∃ x₀ : n → ℝ, ∀ i, a i ⬝ᵥ x₀ < b i) :
    interior (halfspaceInter a b) = {x | ∀ i, a i ⬝ᵥ x < b i} := by
  obtain ⟨x₀, hx₀⟩ := hstrict
  refine Subset.antisymm ?_ (interior_maximal (fun _ hx i ↦ (hx i).le) ?_)
  · intro x hx i
    refine lt_of_le_of_ne (mem_halfspaceInter_iff.mp (interior_subset hx) i) fun heq ↦ ?_
    have hpos : 0 < a i ⬝ᵥ (x - x₀) := by rw [dotProduct_sub, heq]; linarith [hx₀ i]
    obtain ⟨t, ht_pos, ht_mem⟩ := exists_pos_smul_add_mem_of_mem_interior hx (x - x₀)
    have hti := mem_halfspaceInter_iff.mp ht_mem i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, heq] at hti; nlinarith
  · rw [show {x : n → ℝ | ∀ i, a i ⬝ᵥ x < b i} = ⋂ i : m, {x | dotCLM (a i) x < b i} by
      ext x; simp [dotCLM_apply]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (dotCLM (a i)).continuous continuous_const

/-- The `i`-th active-row face `{x ∈ halfspaceInter a b | a i ⬝ᵥ x = b i}` of a half-space
polyhedron. -/
def halfspaceFacet (a : m → n → ℝ) (b : m → ℝ) (i : m) : Set (n → ℝ) :=
  {x ∈ halfspaceInter a b | a i ⬝ᵥ x = b i}

lemma halfspaceFacet_def (a : m → n → ℝ) (b : m → ℝ) (i : m) :
    halfspaceFacet a b i = {x ∈ halfspaceInter a b | a i ⬝ᵥ x = b i} := rfl

@[simp, grind =]
lemma mem_halfspaceFacet_iff {a : m → n → ℝ} {b : m → ℝ} {i : m} {x : n → ℝ} :
    x ∈ halfspaceFacet a b i ↔ (∀ j, a j ⬝ᵥ x ≤ b j) ∧ a i ⬝ᵥ x = b i := by
  simp [halfspaceFacet]

lemma halfspaceFacet_subset (a : m → n → ℝ) (b : m → ℝ) (i : m) :
    halfspaceFacet a b i ⊆ halfspaceInter a b := fun _ hx ↦ hx.1

/-- Every active-row face `halfspaceFacet a b i` is convex. -/
theorem convex_halfspaceFacet (a : m → n → ℝ) (b : m → ℝ) (i : m) :
    Convex ℝ (halfspaceFacet a b i) := by
  rw [show halfspaceFacet a b i = halfspaceInter a b ∩ (dotCLM (a i)).toLinearMap ⁻¹' {b i} by
    ext x; simp [dotCLM_apply]]
  exact (convex_halfspaceInter a b).inter
    ((convex_singleton (b i)).linear_preimage (dotCLM (a i)).toLinearMap)

/-- Every active-row face `halfspaceFacet a b i` is closed. -/
theorem isClosed_halfspaceFacet (a : m → n → ℝ) (b : m → ℝ) (i : m) :
    IsClosed (halfspaceFacet a b i) := by
  rw [show halfspaceFacet a b i = halfspaceInter a b ∩ {x | dotCLM (a i) x = b i} by
    ext x; simp [dotCLM_apply]]
  exact (isClosed_halfspaceInter a b).inter (isClosed_eq (dotCLM (a i)).continuous continuous_const)

/-- An **irredundant half-space representation** `(a, b)` has nonzero normal vectors `a i`,
a strictly feasible interior point `x₀`, and for every row `i` a point active solely at `i`. -/
def IsIrredundantHalfspaceRep (a : m → n → ℝ) (b : m → ℝ) : Prop :=
  (∀ i, a i ≠ 0) ∧ (∃ x₀, ∀ i, a i ⬝ᵥ x₀ < b i) ∧
    ∀ i, ∃ x, a i ⬝ᵥ x = b i ∧ ∀ j ≠ i, a j ⬝ᵥ x < b j

lemma isIrredundantHalfspaceRep_def (a : m → n → ℝ) (b : m → ℝ) :
    IsIrredundantHalfspaceRep a b =
      ((∀ i, a i ≠ 0) ∧ (∃ x₀, ∀ i, a i ⬝ᵥ x₀ < b i) ∧
        ∀ i, ∃ x, a i ⬝ᵥ x = b i ∧ ∀ j ≠ i, a j ⬝ᵥ x < b j) := rfl

@[simp, grind =]
lemma isIrredundantHalfspaceRep_iff {a : m → n → ℝ} {b : m → ℝ} :
    IsIrredundantHalfspaceRep a b ↔
      (∀ i, a i ≠ 0) ∧ (∃ x₀, ∀ i, a i ⬝ᵥ x₀ < b i) ∧
        ∀ i, ∃ x, a i ⬝ᵥ x = b i ∧ ∀ j ≠ i, a j ⬝ᵥ x < b j := Iff.rfl

/-- An irredundant half-space polyhedron is nonempty. -/
theorem IsIrredundantHalfspaceRep.nonempty {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) : (halfspaceInter a b).Nonempty :=
  let ⟨x₀, hx₀⟩ := hirr.2.1; ⟨x₀, mem_halfspaceInter_iff.mpr fun i ↦ (hx₀ i).le⟩

/-- A finite irredundant half-space polyhedron has nonempty interior. -/
theorem IsIrredundantHalfspaceRep.interior_nonempty [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) : (interior (halfspaceInter a b)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hirr.2.1
  rw [interior_halfspaceInter_eq hirr.2.1]; exact ⟨x₀, hx₀⟩

/-- Under a finite irredundant H-representation, the intrinsic interior of the `i`-th facet
consists precisely of the points active at row `i` and strictly feasible at all other rows. -/
theorem mem_intrinsicInterior_halfspaceFacet_iff [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) (i : m) {x : n → ℝ} :
    x ∈ intrinsicInterior ℝ (halfspaceFacet a b i) ↔
      a i ⬝ᵥ x = b i ∧ ∀ j ≠ i, a j ⬝ᵥ x < b j := by
  classical
  let g : m ⊕ Unit → ((n → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun j ↦ dotSubAff (a j) (b j)) (fun _ ↦ -dotSubAff (a i) (b i))
  have hF₀ (y : n → ℝ) : y ∈ halfspaceFacet a b i ↔ ∀ k : m ⊕ Unit, g k y ≤ 0 := by
    simp only [mem_halfspaceFacet_iff, Sum.forall, g, Sum.elim_inl, Sum.elim_inr,
      ContinuousAffineMap.neg_apply, dotSubAff_apply, sub_nonpos, neg_nonpos, sub_nonneg,
      forall_const]
    exact ⟨fun ⟨hle, heq⟩ ↦ ⟨hle, heq.ge⟩, fun ⟨hle, hge⟩ ↦ ⟨hle, le_antisymm (hle i) hge⟩⟩
  have hF : halfspaceFacet a b i =
      {y : n → ℝ | y ∈ affineSpan ℝ (halfspaceFacet a b i) ∧ ∀ k : m ⊕ Unit, g k y ≤ 0} := by
    ext y
    exact ⟨fun hy ↦ ⟨subset_affineSpan ℝ _ hy, (hF₀ y).mp hy⟩, fun ⟨_, hy⟩ ↦ (hF₀ y).mpr hy⟩
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hF]
  obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
  have hpF : p ∈ halfspaceFacet a b i := mem_halfspaceFacet_iff.mpr
    ⟨fun j ↦ if hj : j = i then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
  refine ⟨fun ⟨hxF, hlt⟩ ↦ ⟨(mem_halfspaceFacet_iff.mp hxF).2, fun j hj ↦ by
      simpa [g, dotSubAff_apply] using hlt (Sum.inl j) ⟨p, hpF, by
        simp [g, dotSubAff_apply, hpj j hj]⟩⟩,
    fun ⟨hxi, hxj⟩ ↦ ⟨mem_halfspaceFacet_iff.mpr
      ⟨fun j ↦ if hj : j = i then hj ▸ hxi.le else (hxj j hj).le, hxi⟩, ?_⟩⟩
  rintro (j | ⟨⟩) ⟨q, hqF, hqlt⟩
  · have hji : j ≠ i := fun h ↦ by
      subst h; simp [g, dotSubAff_apply, (mem_halfspaceFacet_iff.mp hqF).2] at hqlt
    simpa [g, dotSubAff_apply] using hxj j hji
  · simp [g, dotSubAff_apply, (mem_halfspaceFacet_iff.mp hqF).2] at hqlt

/-- The frontier of a finite irredundant half-space polyhedron is the union of its facets. -/
theorem frontier_halfspaceInter_eq_iUnion_halfspaceFacet [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) :
    frontier (halfspaceInter a b) = ⋃ i, halfspaceFacet a b i := by
  rw [frontier, (isClosed_halfspaceInter a b).closure_eq, interior_halfspaceInter_eq hirr.2.1]
  ext x
  simp only [Set.mem_sdiff, mem_halfspaceInter_iff, mem_ofPred_eq, mem_iUnion,
    mem_halfspaceFacet_iff]
  constructor
  · rintro ⟨hle, hnot⟩
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    exact ⟨i, hle, le_antisymm (hle i) hi⟩
  · rintro ⟨i, hle, heq⟩; exact ⟨hle, fun hlt ↦ (hlt i).ne heq⟩

/-- Under a finite irredundant H-representation, each `halfspaceFacet a b i` is a facet
(`Convex.IsFacet`) of `halfspaceInter a b`. -/
theorem halfspaceFacet_isFacet [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) (i : m) :
    Convex.IsFacet (halfspaceInter a b) (halfspaceFacet a b i) := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hirr.2.1
  obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
  have hpF : p ∈ halfspaceFacet a b i := mem_halfspaceFacet_iff.mpr
    ⟨fun j ↦ if hj : j = i then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
  have hface : Convex.IsFace (halfspaceInter a b) (halfspaceFacet a b i) := by
    rw [Convex.isFace_iff]; intro _; refine ⟨dotCLM (a i), ?_⟩
    ext x; simp only [mem_halfspaceFacet_iff, mem_ofPred_eq, mem_halfspaceInter_iff, dotCLM_apply]
    exact and_congr_right fun hle ↦
      ⟨fun heq y hy ↦ heq ▸ hy i, fun hmax ↦ le_antisymm (hle i) (hpi ▸ hmax p hpF.1)⟩
  have hne_K : halfspaceFacet a b i ≠ halfspaceInter a b := fun heq ↦ by
    have hx₀F : x₀ ∈ halfspaceFacet a b i := heq ▸ mem_halfspaceInter_iff.mpr fun j ↦ (hx₀ j).le
    exact (hx₀ i).ne (mem_halfspaceFacet_iff.mp hx₀F).2
  have hspan : vectorSpan ℝ (halfspaceFacet a b i) = LinearMap.ker (dotCLM (a i)).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
      change dotCLM (a i) (x - y) = 0
      rw [dotCLM_apply, dotProduct_sub, (mem_halfspaceFacet_iff.mp hx).2,
        (mem_halfspaceFacet_iff.mp hy).2, sub_self]
    · intro v hv
      have havi : a i ⬝ᵥ v = 0 := by simpa [dotCLM_apply] using hv
      have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ Finset.univ.erase i, a j ⬝ᵥ (p + t • v) < b j :=
        (Filter.eventually_all_finset (Finset.univ.erase i)).mpr fun j hj ↦ by
          have hcont : Continuous (fun t : ℝ ↦ dotCLM (a j) (p + t • v)) :=
            (dotCLM (a j)).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))
          have hlt0 : dotCLM (a j) (p + (0 : ℝ) • v) < b j := by
            simpa [dotCLM_apply] using hpj j (Finset.ne_of_mem_erase hj)
          simpa [dotCLM_apply] using (hcont.continuousAt (x := (0 : ℝ))).eventually_lt
            continuousAt_const hlt0
      obtain ⟨t, ht_pos, ht_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (hev.filter_mono nhdsWithin_le_nhds)).exists
      have hpt : p + t • v ∈ halfspaceFacet a b i := by
        have hact : a i ⬝ᵥ (p + t • v) = b i := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi, havi, mul_zero, add_zero]
        exact mem_halfspaceFacet_iff.mpr ⟨fun j ↦ if hj : j = i then hj ▸ hact.le
          else (ht_lt j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).le, hact⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (mem_Ioi.mp ht_pos).ne'] using
        (vectorSpan ℝ (halfspaceFacet a b i)).smul_mem t⁻¹ (vsub_mem_vectorSpan ℝ hpt hpF)
  refine Convex.isFacet_iff.mpr ⟨hface, ⟨p, hpF⟩, hne_K, ?_⟩
  rw [affineDim_eq_finrank_of_interior_nonempty hirr.interior_nonempty, Convex.affineDim_def, hspan]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 ↦ dotCLM_ne_zero (hirr.1 i)
    (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)

/-- Distinct rows of an irredundant half-space representation define distinct facets. -/
theorem halfspaceFacet_injective {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) : Function.Injective (halfspaceFacet a b) := by
  classical
  intro i j hij
  obtain ⟨p, hpi, hpne⟩ := hirr.2.2 i
  have hp : p ∈ halfspaceFacet a b j := by
    rw [← hij, mem_halfspaceFacet_iff]
    exact ⟨fun k ↦ if hk : k = i then hk ▸ hpi.le else (hpne k hk).le, hpi⟩
  by_contra hne
  exact (hpne j (Ne.symm hne)).ne (mem_halfspaceFacet_iff.mp hp).2

/-- For a finite irredundant half-space polyhedron, a subset `F` is a facet (`Convex.IsFacet`) if
and only if `F = halfspaceFacet a b i` for some row index `i`. -/
theorem isFacet_halfspaceInter_iff [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) {F : Set (n → ℝ)} :
    Convex.IsFacet (halfspaceInter a b) F ↔ ∃ i, F = halfspaceFacet a b i := by
  classical
  let _ := Fintype.ofFinite m
  refine ⟨fun hF ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ halfspaceFacet_isFacet hirr i⟩
  obtain ⟨hFace, hFne, hFneK, hFdim⟩ := Convex.isFacet_iff.mp hF
  have hF_disj : ∀ q ∈ F, q ∉ interior (halfspaceInter a b) := fun q hqF hqint ↦
    hFneK ((Convex.isFace_iff.mp hFace).eq_of_mem_intrinsicInterior hqF
      (interior_subset_intrinsicInterior hqint))
  have hFconv : Convex ℝ F := (Convex.isFace_iff.mp hFace).convex (convex_halfspaceInter a b)
  have hex : ∃ i : m, F ⊆ halfspaceFacet a b i := by
    by_contra hnone; push Not at hnone
    have hstrict : ∀ i : m, ∃ p ∈ F, a i ⬝ᵥ p < b i := fun i ↦ by
      obtain ⟨p, hpF, hpnot⟩ := Set.not_subset.mp (hnone i)
      have hpK := (Convex.isFace_iff.mp hFace).subset hpF
      exact ⟨p, hpF, lt_of_le_of_ne (mem_halfspaceInter_iff.mp hpK i) fun heq ↦
        hpnot (mem_halfspaceFacet_iff.mpr ⟨mem_halfspaceInter_iff.mp hpK, heq⟩)⟩
    rcases isEmpty_or_nonempty m with hempty | hne_m
    · obtain ⟨q, hqF⟩ := hFne
      exact hF_disj q hqF (by
        rw [interior_halfspaceInter_eq hirr.2.1]; intro i; exact hempty.elim i)
    · choose p hpF hplt using hstrict
      have hcard : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
      let q : n → ℝ := ∑ i : m, (Fintype.card m : ℝ)⁻¹ • p i
      have hqF : q ∈ F := hFconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le)
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
        fun i _ ↦ hpF i
      refine hF_disj q hqF ?_; rw [interior_halfspaceInter_eq hirr.2.1]; intro j
      have hsum : a j ⬝ᵥ q = (Fintype.card m : ℝ)⁻¹ * ∑ i : m, a j ⬝ᵥ p i := by
        simp [q, dotProduct_sum, dotProduct_smul, Finset.mul_sum]
      rw [hsum, inv_mul_lt_iff₀ hcard]
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_lt_sum (f := fun i : m ↦ a j ⬝ᵥ p i) (g := fun _ ↦ b j)
          (fun i _ ↦ mem_halfspaceInter_iff.mp ((Convex.isFace_iff.mp hFace).subset (hpF i)) j)
          ⟨j, Finset.mem_univ j, hplt j⟩
  obtain ⟨i, hFsub⟩ := hex
  have hFi := halfspaceFacet_isFacet hirr i
  have hspan_eq : affineSpan ℝ F = affineSpan ℝ (halfspaceFacet a b i) := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      (hFne.mono (subset_affineSpan ℝ F)) (affineSpan_mono ℝ hFsub)
    refine Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_mono ℝ hFsub)) ?_
    rw [← Convex.affineDim_eq_finrank_direction_affineSpan,
      ← Convex.affineDim_eq_finrank_direction_affineSpan]
    have hdim_i := (Convex.isFacet_iff.mp hFi).2.2.2; omega
  obtain ⟨z, hzintF⟩ := hFne.intrinsicInterior hFconv
  have hzintFi := TauCeti.intrinsicInterior_mono_of_affineSpan_eq hFsub hspan_eq hzintF
  have hF_exp : IsExposed ℝ (halfspaceFacet a b i) F := by
    rw [← Set.inter_eq_left.mpr hFsub]
    exact (Convex.isFace_iff.mp hFace).inter_of_subset (halfspaceFacet_subset a b i)
  exact ⟨i, hF_exp.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hzintF) hzintFi⟩

/-- Unique-index form of `isFacet_halfspaceInter_iff`. -/
theorem isFacet_halfspaceInter_iff_existsUnique [Finite m] {a : m → n → ℝ} {b : m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) {F : Set (n → ℝ)} :
    Convex.IsFacet (halfspaceInter a b) F ↔ ∃! i, F = halfspaceFacet a b i := by
  rw [isFacet_halfspaceInter_iff hirr]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi, fun j hj ↦ halfspaceFacet_injective hirr (hj.symm.trans hi)⟩,
    fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩⟩

end Halfspace

/-- Every full-dimensional (`(interior K).Nonempty`) convex polyhedron in `Fin n → ℝ` admits an
irredundant finite half-space representation `K = halfspaceInter a b`. -/
theorem exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : TauCeti.IsConvexPolyhedron K) (hint : (interior K).Nonempty) :
    ∃ (m : ℕ) (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      IsIrredundantHalfspaceRep a b ∧ K = halfspaceInter a b := by
  classical
  obtain ⟨r, g, hKeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hK
  let a₀ : Fin r → Fin n → ℝ := fun i j ↦ (g i).contLinear (Pi.single j (1 : ℝ))
  let b₀ : Fin r → ℝ := fun i ↦ -g i 0
  have hg_eval (i : Fin r) (x : Fin n → ℝ) : g i x = a₀ i ⬝ᵥ x - b₀ i := by
    have hlin : (g i).contLinear x = a₀ i ⬝ᵥ x := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [a₀, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
    have hv := (g i).contLinear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at hv; linarith [hlin, hv]
  have hK_all : K = {x | ∀ i ∈ (Finset.univ : Finset (Fin r)), a₀ i ⬝ᵥ x ≤ b₀ i} := by
    rw [hKeq]; ext x; simp [hg_eval]
  let valid := Finset.univ.powerset.filter fun J : Finset (Fin r) ↦
    K = {x | ∀ i ∈ J, a₀ i ⬝ᵥ x ≤ b₀ i}
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hK_all⟩⟩
  have hKJ : K = {x | ∀ i ∈ J, a₀ i ⬝ᵥ x ≤ b₀ i} := (Finset.mem_filter.mp hJvalid).2
  let e : Fin J.card ≃ J := J.equivFin.symm
  let a : Fin J.card → Fin n → ℝ := fun i ↦ a₀ (e i).val
  let b : Fin J.card → ℝ := fun i ↦ b₀ (e i).val
  have hK_ab : K = halfspaceInter a b := by
    rw [hKJ]; ext x; simp only [mem_ofPred_eq, mem_halfspaceInter_iff, a, b]
    exact ⟨fun hx i ↦ hx (e i).val (e i).property, fun hx j hj ↦ by simpa using hx (e.symm ⟨j, hj⟩)⟩
  obtain ⟨x₀, hx₀int⟩ := hint
  have hx₀K : x₀ ∈ K := interior_subset hx₀int
  have hex_viol : ∀ i : Fin J.card, ∃ z : Fin n → ℝ,
      (∀ j ≠ i, a j ⬝ᵥ z ≤ b j) ∧ b i < a i ⬝ᵥ z := by
    intro i; by_contra hno; push Not at hno
    have hJe_valid : J.erase (e i).val ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Subset.antisymm (fun x hx j hj ↦ (hKJ ▸ hx) j (Finset.mem_of_mem_erase hj)) fun x hx ↦ ?_⟩
      rw [hKJ]; intro j hj
      by_cases hje : j = (e i).val
      · subst hje
        exact hno x fun k hki ↦ hx (e k).val
          (Finset.mem_erase.mpr ⟨fun h ↦ hki (e.injective (Subtype.ext h)), (e k).property⟩)
      · exact hx j (Finset.mem_erase.mpr ⟨hje, hj⟩)
    have hle := hJmin (J.erase (e i).val) hJe_valid
    have hlt := Finset.card_erase_lt_of_mem (e i).property; omega
  have ha_ne : ∀ i : Fin J.card, a i ≠ 0 := fun i h0 ↦ by
    obtain ⟨z, _, hzgt⟩ := hex_viol i
    have hx₀i : a i ⬝ᵥ x₀ ≤ b i := mem_halfspaceInter_iff.mp (hK_ab ▸ hx₀K) i
    simp [h0] at hx₀i hzgt; linarith
  have hx₀_lt : ∀ i : Fin J.card, a i ⬝ᵥ x₀ < b i := fun i ↦
    lt_of_le_of_ne (mem_halfspaceInter_iff.mp (hK_ab ▸ hx₀K) i) fun heq ↦ by
      have hpos : 0 < a i ⬝ᵥ a i := dotProduct_self_pos (ha_ne i)
      obtain ⟨t, ht_pos, ht_mem⟩ := exists_pos_smul_add_mem_of_mem_interior hx₀int (a i)
      have hle := mem_halfspaceInter_iff.mp (hK_ab ▸ ht_mem) i
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, heq] at hle; nlinarith
  refine ⟨J.card, a, b, ⟨ha_ne, ⟨x₀, hx₀_lt⟩, fun i ↦ ?_⟩, hK_ab⟩
  obtain ⟨z, hzle, hzgt⟩ := hex_viol i
  have hden : 0 < a i ⬝ᵥ z - a i ⬝ᵥ x₀ := by linarith [hx₀_lt i]
  let t : ℝ := (b i - a i ⬝ᵥ x₀) / (a i ⬝ᵥ z - a i ⬝ᵥ x₀)
  have ht0 : 0 < t := div_pos (by linarith [hx₀_lt i]) hden
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hden]; linarith
  refine ⟨(1 - t) • x₀ + t • z, ?_, fun j hji ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp [t]; field_simp; ring
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hx₀_lt j, hzle j hji]

/-! ### Lineality space and orthogonal slice decomposition -/

section Lineality

variable {n : ℕ}

/-- The **lineality space** of `K ⊆ (Fin n → ℝ)`: the linear subspace of directions `v` such that
both `v` and `-v` lie in `Set.recessionCone ℝ K`. -/
def linealitySubmodule (K : Set (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | v ∈ Set.recessionCone ℝ K ∧ -v ∈ Set.recessionCone ℝ K}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩ ↦ ⟨add_mem hu₁ hv₁, by rw [neg_add]; exact add_mem hu₂ hv₂⟩
  smul_mem' := by
    rintro c v ⟨hv₁, hv₂⟩
    rcases le_total 0 c with hc | hc
    · exact ⟨PointedCone.smul_mem _ hc hv₁, by rw [← smul_neg]; exact PointedCone.smul_mem _ hc hv₂⟩
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨?_, ?_⟩
      · rw [show c • v = (-c) • (-v) by simp]; exact PointedCone.smul_mem _ hnc hv₂
      · rw [show -(c • v) = (-c) • v by simp]; exact PointedCone.smul_mem _ hnc hv₁

lemma linealitySubmodule_coe (K : Set (Fin n → ℝ)) :
    (linealitySubmodule K : Set (Fin n → ℝ)) =
      {v | v ∈ Set.recessionCone ℝ K ∧ -v ∈ Set.recessionCone ℝ K} := rfl

@[simp, grind =]
lemma mem_linealitySubmodule_iff {K : Set (Fin n → ℝ)} {v : Fin n → ℝ} :
    v ∈ linealitySubmodule K ↔ v ∈ Set.recessionCone ℝ K ∧ -v ∈ Set.recessionCone ℝ K := Iff.rfl

/-- A vector `v` lies in `linealitySubmodule K` iff translating any point of `K` by any real
multiple of `v` remains in `K`. -/
theorem mem_linealitySubmodule_iff_forall_add_smul {K : Set (Fin n → ℝ)} {v : Fin n → ℝ} :
    v ∈ linealitySubmodule K ↔ ∀ x ∈ K, ∀ t : ℝ, x + t • v ∈ K := by
  rw [mem_linealitySubmodule_iff, Set.mem_recessionCone, Set.mem_recessionCone]
  refine ⟨fun ⟨hv₁, hv₂⟩ x hx t ↦ ?_, fun h ↦
    ⟨fun x hx t _ ↦ h x hx t, fun x hx t _ ↦ by simpa [smul_neg] using h x hx (-t)⟩⟩
  rcases le_total 0 t with ht | ht
  · exact hv₁ x hx t ht
  · simpa [neg_smul, smul_neg] using hv₂ x hx (-t) (neg_nonneg.mpr ht)

/-- For a closed convex set `K` and a basepoint `x₀ ∈ K`, `v ∈ linealitySubmodule K` iff the whole
line `{x₀ + t • v | t ∈ ℝ}` lies in `K`. -/
theorem mem_linealitySubmodule_iff_add_smul {K : Set (Fin n → ℝ)} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ K) {v : Fin n → ℝ} :
    v ∈ linealitySubmodule K ↔ ∀ t : ℝ, x₀ + t • v ∈ K := by
  refine ⟨fun hv t ↦ mem_linealitySubmodule_iff_forall_add_smul.mp hv x₀ hx₀ t, fun hline ↦ ?_⟩
  have hrec_eq := hconv.recessionCone_eq_asymptoticCone hclosed ⟨x₀, hx₀⟩
  have hasymp (w : Fin n → ℝ) (hw : ∀ t : ℝ, 0 ≤ t → x₀ + t • w ∈ K) :
      w ∈ Set.recessionCone ℝ K := by
    change w ∈ (Set.recessionCone ℝ K : Set (Fin n → ℝ))
    rw [hrec_eq, mem_asymptoticCone_iff]
    refine tendsto_id.atTop_smul_const_tendsto_asymptoticNhds w
      |>.asymptoticNhds_vadd_const x₀ |>.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [vadd_eq_add, add_comm] using hw t ht
  exact mem_linealitySubmodule_iff.mpr
    ⟨hasymp v fun t _ ↦ hline t, hasymp (-v) fun t _ ↦ by simpa [smul_neg] using hline (-t)⟩

/-- The dot-product orthogonal complement `{x | ∀ v ∈ L, v ⬝ᵥ x = 0}` of a subspace
`L ≤ (Fin n → ℝ)`. -/
def dotOrthogonal (L : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ v ∈ L, v ⬝ᵥ x = 0}
  zero_mem' := fun _ _ ↦ dotProduct_zero _
  add_mem' := fun hx hy v hv ↦ by rw [dotProduct_add, hx v hv, hy v hv, add_zero]
  smul_mem' := fun c _ hx v hv ↦ by rw [dotProduct_smul, hx v hv, smul_zero]

lemma dotOrthogonal_coe (L : Submodule ℝ (Fin n → ℝ)) :
    (dotOrthogonal L : Set (Fin n → ℝ)) = {x | ∀ v ∈ L, v ⬝ᵥ x = 0} := rfl

@[simp, grind =]
lemma mem_dotOrthogonal_iff {L : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ dotOrthogonal L ↔ ∀ v ∈ L, v ⬝ᵥ x = 0 := Iff.rfl

/-- Every subspace `L ≤ (Fin n → ℝ)` is complemented by `dotOrthogonal L`. -/
theorem isCompl_dotOrthogonal (L : Submodule ℝ (Fin n → ℝ)) : IsCompl L (dotOrthogonal L) := by
  refine isCompl_iff.mpr ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvL hvO; by_contra hv0; exact (dotProduct_self_pos hv0).ne' (hvO v hvL)
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
    let L' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := L.map e.toLinearMap
    let u' : EuclideanSpace ℝ (Fin n) := L'.starProjection (e x)
    let w' : EuclideanSpace ℝ (Fin n) := e x - u'
    have huL : e.symm u' ∈ L := by
      obtain ⟨u, huL, hu_eq⟩ := Submodule.mem_map.mp (Submodule.starProjection_apply_mem L' (e x))
      have heq : e.symm u' = u := by
        simpa [u'] using congrArg e.symm hu_eq.symm
      rwa [heq]
    have hwO : e.symm w' ∈ dotOrthogonal L := fun v hvL ↦ by
      have hw'_orth : w' ∈ L'ᗮ := Submodule.sub_starProjection_mem_orthogonal (K := L') (e x)
      have hinner : @inner ℝ _ _ (e v) w' = 0 := hw'_orth (e v) (Submodule.mem_map_of_mem hvL)
      have hdot : v ⬝ᵥ e.symm w' = @inner ℝ _ _ (e v) w' := by
        simp [e, PiLp.inner_apply, dotProduct, mul_comm]
      rw [hdot, hinner]
    have hsum : e.symm u' + e.symm w' = x := by
      rw [← map_add]; simp [w', add_sub_cancel]
    rw [← hsum]
    exact Submodule.add_mem_sup huL hwO

/-- `linealitySubmodule K` and its dot-product orthogonal complement are complementary. -/
theorem isCompl_linealitySubmodule_dotOrthogonal (K : Set (Fin n → ℝ)) :
    IsCompl (linealitySubmodule K) (dotOrthogonal (linealitySubmodule K)) :=
  isCompl_dotOrthogonal (linealitySubmodule K)

/-- **Orthogonal lineality decomposition**: every `K ⊆ (Fin n → ℝ)` decomposes as
`K = (K ∩ (linealitySubmodule K)⊥) + linealitySubmodule K`. -/
theorem eq_orthogonalSlice_add_linealitySubmodule (K : Set (Fin n → ℝ)) :
    K = (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))) +
      (linealitySubmodule K : Set (Fin n → ℝ)) := by
  ext x; constructor
  · intro hx
    have htop := (isCompl_linealitySubmodule_dotOrthogonal K).codisjoint.eq_top
    obtain ⟨l, hl, p, hp, hlp⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
    have hpK : p ∈ K := by
      rw [show p = x + (-1 : ℝ) • l by rw [← hlp, neg_one_smul]; abel]
      exact mem_linealitySubmodule_iff_forall_add_smul.mp hl x hx (-1)
    exact Set.mem_add.mpr ⟨p, ⟨hpK, hp⟩, l, hl, by rw [add_comm, hlp]⟩
  · intro hx
    obtain ⟨p, ⟨hpK, _⟩, l, hl, rfl⟩ := Set.mem_add.mp hx
    simpa using mem_linealitySubmodule_iff_forall_add_smul.mp hl p hpK 1

/-- The lineality space of a nonempty half-space polyhedron `halfspaceInter a b` is
`{v | ∀ i, a i ⬝ᵥ v = 0}`. -/
theorem linealitySubmodule_halfspaceInter {m : Type*} {a : m → Fin n → ℝ} {b : m → ℝ}
    (hne : (halfspaceInter a b).Nonempty) :
    (linealitySubmodule (halfspaceInter a b) : Set (Fin n → ℝ)) =
      {v | ∀ i, a i ⬝ᵥ v = 0} := by
  ext v; simp only [SetLike.mem_coe, mem_linealitySubmodule_iff, Set.mem_ofPred_eq]
  change (v ∈ (Set.recessionCone ℝ (halfspaceInter a b) : Set (Fin n → ℝ)) ∧
      -v ∈ (Set.recessionCone ℝ (halfspaceInter a b) : Set (Fin n → ℝ))) ↔ _
  rw [recessionCone_halfspaceInter hne]
  simp only [mem_halfspaceInter_iff, Pi.zero_apply, dotProduct_neg, neg_nonpos]
  exact ⟨fun ⟨h₁, h₂⟩ i ↦ le_antisymm (h₁ i) (h₂ i), fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ge⟩⟩

/-- Any nonempty bounded subset of `Fin n → ℝ` has trivial lineality space. -/
theorem linealitySubmodule_eq_bot_of_isBounded {K : Set (Fin n → ℝ)}
    (hbdd : Bornology.IsBounded K) (hne : K.Nonempty) : linealitySubmodule K = ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Submodule.eq_bot_iff]; intro v hv
  exact eq_zero_of_ray_mem_isBounded hbdd (x₀ := x₀) fun t _ ↦
    mem_linealitySubmodule_iff_forall_add_smul.mp hv x₀ hx₀ t

/-- The orthogonal slice `K ∩ (linealitySubmodule K)⊥` of a nonempty set `K` has trivial
lineality space. -/
theorem linealitySubmodule_orthogonalSlice_eq_bot {K : Set (Fin n → ℝ)} (hne : K.Nonempty) :
    linealitySubmodule (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))) = ⊥ := by
  set L := linealitySubmodule K
  have hPne : (K ∩ (dotOrthogonal L : Set (Fin n → ℝ))).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [eq_orthogonalSlice_add_linealitySubmodule K] at hx
    obtain ⟨p, hp, _, _, _⟩ := Set.mem_add.mp hx; exact ⟨p, hp⟩
  rw [Submodule.eq_bot_iff]; intro v hv
  obtain ⟨p₀, hp₀⟩ := hPne
  have hvO : v ∈ dotOrthogonal L := by
    simpa [one_smul] using (dotOrthogonal L).sub_mem
      (mem_linealitySubmodule_iff_forall_add_smul.mp hv p₀ hp₀ 1).2 hp₀.2
  have hvL : v ∈ L := mem_linealitySubmodule_iff_forall_add_smul.mpr fun x hx t ↦ by
    rw [eq_orthogonalSlice_add_linealitySubmodule K] at hx
    obtain ⟨p, hpP, l, hlL, rfl⟩ := Set.mem_add.mp hx
    have hpt := (mem_linealitySubmodule_iff_forall_add_smul.mp hv p hpP t).1
    simpa [one_smul, add_assoc, add_comm, add_left_comm] using
      mem_linealitySubmodule_iff_forall_add_smul.mp hlL (p + t • v) hpt 1
  exact Submodule.disjoint_def.mp (isCompl_linealitySubmodule_dotOrthogonal K).disjoint v hvL hvO

end Lineality

/-! ### Full-dimensional simplex facet–vertex duality -/

section Simplex

/-- A subset `K ⊆ (Fin n → ℝ)` is a **full-dimensional simplex** if it is the convex hull of
`n + 1` affinely independent vertices. -/
def IsFullDimSimplex {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  ∃ v : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)

lemma isFullDimSimplex_def {n : ℕ} (K : Set (Fin n → ℝ)) :
    IsFullDimSimplex K =
      (∃ v : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) :=
  rfl

@[simp, grind =]
lemma isFullDimSimplex_iff {n : ℕ} {K : Set (Fin n → ℝ)} :
    IsFullDimSimplex K ↔
      ∃ v : Fin (n + 1) → Fin n → ℝ, AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v) :=
  Iff.rfl

private noncomputable def affineBasisOfAffineIndependent {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ) :=
  ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

private lemma coe_affineBasisOfAffineIndependent {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) : ⇑(affineBasisOfAffineIndependent hv) = v := rfl

/-- Every full-dimensional simplex is compact. -/
theorem IsFullDimSimplex.isCompact {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K) :
    IsCompact K := by
  obtain ⟨v, _, rfl⟩ := hK; exact (Set.finite_range v).isCompact_convexHull ℝ

/-- Every full-dimensional simplex is convex. -/
theorem IsFullDimSimplex.convex {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K) :
    Convex ℝ K := by
  obtain ⟨_, _, rfl⟩ := hK; exact convex_convexHull ℝ _

/-- Every full-dimensional simplex is a `TauCeti.IsConvexPolyhedron`. -/
theorem IsFullDimSimplex.isConvexPolyhedron {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsFullDimSimplex K) : TauCeti.IsConvexPolyhedron K := by
  obtain ⟨v, hv, rfl⟩ := hK; exact hv.range.isConvexPolyhedron_convexHull

/-- Every full-dimensional simplex has nonempty interior (witnessed by its barycenter). -/
theorem IsFullDimSimplex.interior_nonempty {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsFullDimSimplex K) : (interior K).Nonempty := by
  obtain ⟨v, hv, rfl⟩ := hK
  let b := affineBasisOfAffineIndependent hv
  have hKeq : convexHull ℝ (Set.range v) = {x : Fin n → ℝ | ∀ i, 0 ≤ b.coord i x} := by
    rw [← coe_affineBasisOfAffineIndependent hv]; exact b.convexHull_eq_nonneg_coord
  let U : Set (Fin n → ℝ) := {x | ∀ i, 0 < b.coord i x}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin (n + 1), {x | 0 < b.coord i x} by ext x; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_barycentric_coord b i)
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsum : ∑ _i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_inv_cancel₀ hpos.ne']
  refine ⟨Finset.univ.affineCombination ℝ b (fun _ ↦ ((n + 1 : ℝ)⁻¹)),
    interior_maximal (fun x hx ↦ hKeq ▸ fun i ↦ (hx i).le) hU_open fun i ↦ ?_⟩
  rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) hsum]; exact inv_pos.mpr hpos

private lemma extremePoints_convexHull_range_of_affineIndependent {n : ℕ}
    {v : Fin (n + 1) → Fin n → ℝ} (hv : AffineIndependent ℝ v) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v := by
  let b := affineBasisOfAffineIndependent hv
  have hKeq : ∀ z, z ∈ convexHull ℝ (Set.range v) ↔ ∀ i, 0 ≤ b.coord i z := fun z ↦ by
    have h := b.convexHull_eq_nonneg_coord
    rw [coe_affineBasisOfAffineIndependent hv] at h; rw [h]; rfl
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ ⟨i, rfl⟩,
    fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩
  have hcoord_le (z : Fin n → ℝ) (hz : z ∈ convexHull ℝ (Set.range v)) : b.coord i z ≤ 1 := by
    calc b.coord i z ≤ ∑ j : Fin (n + 1), b.coord j z :=
          Finset.single_le_sum (fun j _ ↦ (hKeq z).mp hz j) (Finset.mem_univ i)
      _ = 1 := b.sum_coord_apply_eq_one z
  have haff : b.coord i (v i) = c₁ * b.coord i x + c₂ * b.coord i y := by
    have hsum2 : ∑ k : Fin 2, (![c₁, c₂] : Fin 2 → ℝ) k = 1 := by
      simpa [Fin.sum_univ_two] using hc12
    have h1 := Finset.map_affineCombination (Finset.univ : Finset (Fin 2)) ![x, y] ![c₁, c₂] hsum2
      (b.coord i)
    have h2 : Finset.univ.affineCombination ℝ ![x, y] ![c₁, c₂] = v i := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum2]
      simpa [Fin.sum_univ_two] using hcomb
    rw [h2] at h1
    simpa [Finset.affineCombination_eq_linear_combination _ _ _ hsum2, Fin.sum_univ_two] using h1
  have hbi : b.coord i (v i) = 1 := by change b.coord i (b i) = 1; simp
  have hx1 : b.coord i x = 1 := by nlinarith [hcoord_le x hx, hcoord_le y hy]
  have hx0 : ∀ j ≠ i, b.coord j x = 0 := by
    have hsum : ∑ j ∈ Finset.univ.erase i, b.coord j x = 0 := by
      have := b.sum_coord_apply_eq_one x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hx1] at this; linarith
    intro j hji
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hKeq x).mp hx k).mp hsum j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  calc x = ∑ j : Fin (n + 1), b.coord j x • b j := (b.linear_combination_coord_eq_self x).symm
    _ = b.coord i x • b i := Finset.sum_eq_single i (fun j _ hji ↦ by rw [hx0 j hji, zero_smul])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    _ = v i := by rw [hx1, one_smul]; rfl

/-- The extreme points of a full-dimensional simplex `K = convexHull ℝ (Set.range v)` are precisely
its `n + 1` vertices `Set.range v`. -/
theorem IsFullDimSimplex.extremePoints_eq_range {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsFullDimSimplex K) {v : Fin (n + 1) → Fin n → ℝ}
    (hKv : K = convexHull ℝ (Set.range v)) : K.extremePoints ℝ = Set.range v := by
  classical
  obtain ⟨w, hw, hKw⟩ := hK
  have hext_w : K.extremePoints ℝ = Set.range w :=
    hKw ▸ extremePoints_convexHull_range_of_affineIndependent hw
  have hsub : (Finset.univ.image w) ⊆ (Finset.univ.image v) := fun x hx ↦ by
    have hxw : x ∈ Set.range w := by simpa using hx
    have hxv : x ∈ Set.range v := extremePoints_convexHull_subset (hKv ▸ hext_w.symm ▸ hxw)
    simpa using hxv
  have hcard_le : (Finset.univ.image v).card ≤ (Finset.univ.image w).card := by
    rw [Finset.card_image_of_injective _ hw.injective]; exact Finset.card_image_le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
  rw [hext_w]; ext x; simpa using congrArg (fun s : Finset (Fin n → ℝ) ↦ x ∈ s) heq

private lemma exists_vertices_of_isIrredundantHalfspaceRep_fin_succ {n : ℕ}
    {a : Fin (n + 1) → Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) (hbdd : Bornology.IsBounded (halfspaceInter a b)) :
    ∃ v : Fin (n + 1) → Fin n → ℝ,
      (∀ i, v i ∈ (halfspaceInter a b).extremePoints ℝ) ∧
      (∀ i, a i ⬝ᵥ v i < b i) ∧
      (∀ i j, j ≠ i → a j ⬝ᵥ v i = b j) ∧
      (halfspaceInter a b).extremePoints ℝ = Set.range v := by
  classical
  set K := halfspaceInter a b
  have hKcp : Convex.IsCompactPolyhedron K :=
    ⟨hirr.nonempty, Metric.isCompact_of_isClosed_isBounded (isClosed_halfspaceInter a b) hbdd,
      isConvexPolyhedron_halfspaceInter a b⟩
  have hK_hull : K = convexHull ℝ (K.extremePoints ℝ) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hKcp).2.convexHull_extremePoints
  obtain ⟨x₀, hx₀⟩ := hirr.2.1
  let act (x : Fin n → ℝ) : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ a j ⬝ᵥ x = b j
  have hact_lt : ∀ x ∈ K, ∃ i : Fin (n + 1), a i ⬝ᵥ x < b i := fun x hx ↦ by
    by_contra hall; push Not at hall
    have hact_all : ∀ j, a j ⬝ᵥ x = b j := fun j ↦
      le_antisymm (mem_halfspaceInter_iff.mp hx j) (hall j)
    have hv0 : x₀ - x = 0 := eq_zero_of_ray_mem_isBounded hbdd (x₀ := x) fun t ht ↦
      mem_halfspaceInter_iff.mpr fun j ↦ by
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, hact_all j]
        nlinarith [hx₀ j]
    exact (hx₀ 0).ne (sub_eq_zero.mp hv0 ▸ hact_all 0)
  have hact_card : ∀ x ∈ K.extremePoints ℝ, (act x).card = n := fun x hx ↦ by
    have hx_char := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx
    obtain ⟨i₀, hi₀⟩ := hact_lt x hx_char.1
    have hle_n : (act x).card ≤ n := by
      have hsub : act x ⊆ Finset.univ.erase i₀ := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hi₀.ne (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
      simpa using Finset.card_le_card hsub
    have hge_n : n ≤ (act x).card := by
      let L : (Fin n → ℝ) →ₗ[ℝ] (act x → ℝ) := LinearMap.pi fun j ↦ (dotCLM (a j.val)).toLinearMap
      have hinj : Function.Injective L := (LinearMap.ker_eq_bot).mp <|
        (Submodule.eq_bot_iff _).mpr fun w hw ↦ hx_char.2 w fun j hj ↦ by
          change a j ⬝ᵥ x = b j at hj
          have hmem : j ∈ act x := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          change a j ⬝ᵥ w = 0
          simpa [L, dotCLM_apply] using congrFun (LinearMap.mem_ker.mp hw) ⟨j, hmem⟩
      simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
    exact le_antisymm hle_n hge_n
  have hex_v : ∀ i : Fin (n + 1), ∃ x ∈ K.extremePoints ℝ, a i ⬝ᵥ x < b i := fun i ↦ by
    by_contra hall; push Not at hall
    have heq_ext : ∀ x ∈ K.extremePoints ℝ, a i ⬝ᵥ x = b i := fun x hx ↦
      le_antisymm (mem_halfspaceInter_iff.mp (extremePoints_subset hx) i) (hall x hx)
    have hKsub : K ⊆ {x | a i ⬝ᵥ x = b i} := by
      rw [hK_hull]; refine convexHull_min heq_ext ?_
      rw [show {x : Fin n → ℝ | a i ⬝ᵥ x = b i} = (dotCLM (a i)).toLinearMap ⁻¹' {b i} by
        ext x; simp [dotCLM_apply]]
      exact (convex_singleton (b i)).linear_preimage (dotCLM (a i)).toLinearMap
    exact (hx₀ i).ne (hKsub (mem_halfspaceInter_iff.mpr fun j ↦ (hx₀ j).le))
  choose v hv_ext hv_lt using hex_v
  have hact_eq (x : Fin n → ℝ) (hx : x ∈ K.extremePoints ℝ) {i : Fin (n + 1)}
      (hi : a i ⬝ᵥ x < b i) : act x = Finset.univ.erase i :=
    Finset.eq_of_subset_of_card_le (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hi.ne (h ▸ (Finset.mem_filter.mp hk).2), Finset.mem_univ k⟩)
      (by rw [hact_card x hx]; simp)
  have hv_act : ∀ i j, j ≠ i → a j ⬝ᵥ v i = b j := fun i j hji ↦ by
    have hj : j ∈ act (v i) :=
      (hact_eq (v i) (hv_ext i) (hv_lt i)).symm ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    exact (Finset.mem_filter.mp hj).2
  refine ⟨v, hv_ext, hv_lt, hv_act,
    Subset.antisymm (fun x hx ↦ ?_) (Set.range_subset_iff.mpr hv_ext)⟩
  obtain ⟨i, hi⟩ := hact_lt x (extremePoints_subset hx)
  have heq := hact_eq x hx hi
  have hdiff : x - v i = 0 := (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx).2 (x - v i)
    fun j hj ↦ by
      change a j ⬝ᵥ x = b j at hj
      have hj_mem : j ∈ Finset.univ.erase i := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      change a j ⬝ᵥ (x - v i) = 0
      rw [dotProduct_sub, hj, hv_act i j (Finset.ne_of_mem_erase hj_mem), sub_self]
  exact ⟨i, (sub_eq_zero.mp hdiff).symm⟩

/-- **Simplex facet–vertex duality**: if `a : Fin (n + 1) → Fin n → ℝ` and `b : Fin (n + 1) → ℝ`
form an irredundant H-representation of a bounded polyhedron `K = halfspaceInter a b`, then `K`
has `n + 1` affinely independent vertices `v` such that `K = convexHull ℝ (Set.range v)` and each
facet `halfspaceFacet a b i` is the convex hull of `{v j | j ≠ i}`. -/
theorem exists_affineIndependent_convexHull_of_isIrredundantHalfspaceRep_fin_succ {n : ℕ}
    {a : Fin (n + 1) → Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (hirr : IsIrredundantHalfspaceRep a b) (hbdd : Bornology.IsBounded (halfspaceInter a b)) :
    ∃ v : Fin (n + 1) → Fin n → ℝ,
      AffineIndependent ℝ v ∧
      halfspaceInter a b = convexHull ℝ (Set.range v) ∧
      ∀ i : Fin (n + 1), halfspaceFacet a b i = convexHull ℝ (v '' {j | j ≠ i}) := by
  classical
  set K := halfspaceInter a b
  have hKcp : Convex.IsCompactPolyhedron K :=
    ⟨hirr.nonempty, Metric.isCompact_of_isClosed_isBounded (isClosed_halfspaceInter a b) hbdd,
      isConvexPolyhedron_halfspaceInter a b⟩
  have hK_hull : K = convexHull ℝ (K.extremePoints ℝ) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hKcp).2.convexHull_extremePoints
  obtain ⟨v, hv_ext, hv_lt, hv_act, hext_eq⟩ :=
    exists_vertices_of_isIrredundantHalfspaceRep_fin_succ hirr hbdd
  have hK_range : K = convexHull ℝ (Set.range v) := by rw [hK_hull, hext_eq]
  have hdot_lin (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
      a j ⬝ᵥ (∑ i : Fin (n + 1), w i • v i) =
        (∑ i : Fin (n + 1), w i) * b j + w j * (a j ⬝ᵥ v j - b j) := by
    rw [dotProduct_sum]
    have hterm (i : Fin (n + 1)) : a j ⬝ᵥ (w i • v i) =
        w i * b j + if i = j then w j * (a j ⬝ᵥ v j - b j) else 0 := by
      rw [dotProduct_smul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero, hv_act i j (Ne.symm hij)]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hv_ind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hcomb j
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Fin n → ℝ),
      Finset.weightedVSubOfPoint_apply] at hcomb
    have hcomb' : ∑ i : Fin (n + 1), w i • v i = 0 := by simpa using hcomb
    have hdot := hdot_lin w j
    rw [hcomb', dotProduct_zero, hw_sum, zero_mul, zero_add] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_right (sub_ne_zero.mpr (hv_lt j).ne)
  refine ⟨v, hv_ind, hK_range, fun i ↦ Subset.antisymm ?_ ?_⟩
  · intro x hx
    let b' := affineBasisOfAffineIndependent hv_ind
    have hnn : ∀ j, 0 ≤ b'.coord j x := by
      have h := b'.convexHull_eq_nonneg_coord
      rw [coe_affineBasisOfAffineIndependent hv_ind] at h
      have hx' : x ∈ convexHull ℝ (Set.range v) := hK_range ▸ hx.1
      rw [h] at hx'; exact hx'
    have hsum1 : ∑ j : Fin (n + 1), b'.coord j x = 1 := b'.sum_coord_apply_eq_one x
    have hrep : ∑ j : Fin (n + 1), b'.coord j x • v j = x := b'.linear_combination_coord_eq_self x
    have hdot : a i ⬝ᵥ x = b i + b'.coord i x * (a i ⬝ᵥ v i - b i) := by
      simpa [hrep, hsum1] using hdot_lin (fun j ↦ b'.coord j x) i
    have hci0 : b'.coord i x = 0 := by
      have heq := (mem_halfspaceFacet_iff.mp hx).2
      exact (mul_eq_zero.mp (by linarith : b'.coord i x * (a i ⬝ᵥ v i - b i) = 0)).resolve_right
        (sub_ne_zero.mpr (hv_lt i).ne)
    have hsum_er : ∑ j ∈ Finset.univ.erase i, b'.coord j x = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci0, zero_add] at hsum1; exact hsum1
    have hrep_er : ∑ j ∈ Finset.univ.erase i, b'.coord j x • v j = x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci0, zero_smul, zero_add] at hrep
      exact hrep
    rw [← hrep_er]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hnn j) hsum_er fun j hj ↦
      subset_convexHull ℝ _ ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
  · refine convexHull_min ?_ (convex_halfspaceFacet a b i)
    rintro _ ⟨j, hji, rfl⟩
    exact mem_halfspaceFacet_iff.mpr
      ⟨mem_halfspaceInter_iff.mp (extremePoints_subset (hv_ext j)), hv_act j i (Ne.symm hji)⟩

/-- In positive dimension `n ≥ 1` (`[NeZero n]`), a bounded subset `K ⊆ (Fin n → ℝ)` is a
full-dimensional simplex if and only if it admits an irredundant `(n + 1)`-half-space
representation `K = halfspaceInter a b`. -/
theorem isFullDimSimplex_iff_exists_irredundant_halfspaceInter {n : ℕ} [NeZero n]
    {K : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded K) :
    IsFullDimSimplex K ↔
      ∃ (a : Fin (n + 1) → Fin n → ℝ) (b : Fin (n + 1) → ℝ),
        IsIrredundantHalfspaceRep a b ∧ K = halfspaceInter a b := by
  refine ⟨fun hK ↦ ?_, fun ⟨a, b, hirr, hKeq⟩ ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hK
    let e := affineBasisOfAffineIndependent hv
    let a : Fin (n + 1) → Fin n → ℝ := fun i j ↦ -(e.coord i).linear (Pi.single j (1 : ℝ))
    let b : Fin (n + 1) → ℝ := fun i ↦ e.coord i 0
    have hcoord (i : Fin (n + 1)) (x : Fin n → ℝ) : e.coord i x = b i - a i ⬝ᵥ x := by
      have hlin : (e.coord i).linear x = -(a i ⬝ᵥ x) := by
        conv_lhs => rw [pi_eq_sum_univ' x]
        simp [a, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm, Finset.sum_neg_distrib]
      have hv0 := (e.coord i).linear_apply_vsub x 0
      simp only [vsub_eq_sub, sub_zero] at hv0; linarith [hlin, hv0]
    have hKeq : convexHull ℝ (Set.range v) = halfspaceInter a b := by
      have h1 := e.convexHull_eq_nonneg_coord
      rw [coe_affineBasisOfAffineIndependent hv] at h1
      rw [h1]; ext x; simp [hcoord, sub_nonneg]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hne_fin : ∀ i : Fin (n + 1), ∃ j : Fin (n + 1), j ≠ i := fun i ↦ by
      have : Nontrivial (Fin (n + 1)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by simp [NeZero.pos n])
      exact exists_ne i
    have ha_ne : ∀ i : Fin (n + 1), a i ≠ 0 := fun i h0 ↦ by
      obtain ⟨j, hji⟩ := hne_fin i
      have hvi : e.coord i (v i) = 1 := by change e.coord i (e i) = 1; simp
      have hvj : e.coord i (v j) = 0 := by
        change e.coord i (e j) = 0; simp [e.coord_apply, hji.symm]
      rw [hcoord i (v i), h0, zero_dotProduct, sub_zero] at hvi
      rw [hcoord i (v j), h0, zero_dotProduct, sub_zero] at hvj; linarith
    have hx₀ : ∃ x₀ : Fin n → ℝ, ∀ i, a i ⬝ᵥ x₀ < b i := by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hsum : ∑ _i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, mul_inv_cancel₀ hpos.ne']
      refine ⟨Finset.univ.affineCombination ℝ e (fun _ ↦ ((n + 1 : ℝ)⁻¹)), fun i ↦ ?_⟩
      have hc := e.coord_apply_combination_of_mem (Finset.mem_univ i) hsum
      rw [hcoord i] at hc; have : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) := inv_pos.mpr hpos; linarith
    have hfac : ∀ i : Fin (n + 1), ∃ x : Fin n → ℝ,
        a i ⬝ᵥ x = b i ∧ ∀ j ≠ i, a j ⬝ᵥ x < b j := fun i ↦ by
      let w : Fin (n + 1) → ℝ := fun j ↦ if j = i then 0 else (n : ℝ)⁻¹
      have hsum : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
        have hcongr : ∑ j ∈ Finset.univ.erase i, w j = ∑ _j ∈ Finset.univ.erase i, (n : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
            absurd h (Finset.ne_of_mem_erase hj)
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_inv_cancel₀ hn_pos.ne']
      let x := (Finset.univ.erase i).affineCombination ℝ e w
      refine ⟨x, ?_, fun j hji ↦ ?_⟩
      · have hci := e.coord_apply_combination_of_notMem (Finset.notMem_erase i _) hsum
        rw [hcoord i x] at hci; linarith
      · have hcj := e.coord_apply_combination_of_mem
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hsum
        have hwj : w j = (n : ℝ)⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd h hji
        rw [hcoord j x, hwj] at hcj
        have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos; linarith
    exact ⟨a, b, ⟨ha_ne, hx₀, hfac⟩, hKeq⟩
  · obtain ⟨v, hv, hrange, _⟩ :=
      exists_affineIndependent_convexHull_of_isIrredundantHalfspaceRep_fin_succ hirr (hKeq ▸ hbdd)
    exact ⟨v, hv, hKeq.trans hrange⟩

end Simplex

/-! ### Uniform bounded perturbation stability -/

section Perturbation

private lemma exists_pos_perturbed_halfspaceInter_subset_closedBall {m : Type*} [Fintype m] {n : ℕ}
    (hn_pos : 0 < n) (hm_ne : (Finset.univ : Finset m).Nonempty)
    {a : m → Fin n → ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (halfspaceInter a b))
    (hne : (halfspaceInter a b).Nonempty) :
    ∃ (δ₁ R : ℝ), 0 < δ₁ ∧ 0 ≤ R ∧
      ∀ (a' : m → Fin n → ℝ) (b' : m → ℝ),
        (∀ i, ‖a' i - a i‖ ≤ δ₁) → (∀ i, |b' i - b i| ≤ δ₁) →
        halfspaceInter a' b' ⊆ Metric.closedBall (0 : Fin n → ℝ) R := by
  let φ : (Fin n → ℝ) → ℝ := fun u ↦ Finset.univ.sup' hm_ne fun i ↦ a i ⬝ᵥ u
  have hφ_cont : Continuous φ := Continuous.finset_sup'_apply hm_ne fun i _ ↦
    continuous_dotProduct (a i)
  have hS_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
    ⟨Pi.single ⟨0, hn_pos⟩ (1 : ℝ), by simp [Pi.norm_single]⟩
  obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS_ne hφ_cont.continuousOn
  have hc_pos : 0 < φ u₀ := by
    by_contra hle; push Not at hle
    have hu₀_rec : u₀ ∈ (Set.recessionCone ℝ (halfspaceInter a b) : Set (Fin n → ℝ)) := by
      rw [recessionCone_halfspaceInter hne]
      exact mem_halfspaceInter_iff.mpr fun i ↦
        (Finset.le_sup' (fun j ↦ a j ⬝ᵥ u₀) (Finset.mem_univ i)).trans hle
    obtain ⟨x₀, hx₀⟩ := hne
    have hu₀_zero : u₀ = 0 := eq_zero_of_ray_mem_isBounded hbdd (x₀ := x₀) fun t ht ↦
      (Set.mem_recessionCone.mp hu₀_rec) x₀ hx₀ t ht.le
    have hnorm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀S
    rw [hu₀_zero, norm_zero] at hnorm; norm_num at hnorm
  set c := φ u₀
  have hhom : ∀ x : Fin n → ℝ, ∃ i : m, c * ‖x‖ ≤ a i ⬝ᵥ x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨i, _⟩ := hm_ne; exact ⟨i, by simp⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u := ‖x‖⁻¹ • x
      have huS : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hm_ne (fun j ↦ a j ⬝ᵥ u)
      refine ⟨i, ?_⟩
      have hmul : a i ⬝ᵥ x = ‖x‖ * (a i ⬝ᵥ u) := by
        simp [u, dotProduct_smul, ← mul_assoc, mul_inv_cancel₀ hnx.ne']
      rw [hmul, mul_comm c ‖x‖]
      exact mul_le_mul_of_nonneg_left (hi ▸ hu₀_min huS) hnx.le
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let δ₁ : ℝ := min 1 (c / (2 * (n : ℝ)))
  let B : ℝ := Finset.univ.sup' hm_ne fun i ↦ |b i|
  have hB_nn : 0 ≤ B := let ⟨i, _⟩ := hm_ne; (abs_nonneg (b i)).trans
    (Finset.le_sup' (fun j ↦ |b j|) (Finset.mem_univ i))
  refine ⟨δ₁, (B + 1) / (c / 2), lt_min zero_lt_one (div_pos hc_pos (by positivity)),
    div_nonneg (by linarith) (by linarith), fun a' b' ha' hb' x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hhom x
  have hx' : a' i ⬝ᵥ x ≤ b' i := mem_halfspaceInter_iff.mp hx i
  have hdiff : |(a i - a' i) ⬝ᵥ x| ≤ (n : ℝ) * δ₁ * ‖x‖ := by
    have h1 := abs_dotProduct_le_card_mul_norm (a i - a' i) x
    rw [Fintype.card_fin, norm_sub_rev] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha' i) hn_cast_pos.le) (norm_nonneg x))
  have hnd : (n : ℝ) * δ₁ ≤ c / 2 := by
    calc (n : ℝ) * δ₁ ≤ (n : ℝ) * (c / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hn_cast_pos.le
      _ = c / 2 := by field_simp
  have hbi : b' i ≤ B + 1 := by
    have h1 : b' i - b i ≤ δ₁ := (le_abs_self _).trans (hb' i)
    have h2 : δ₁ ≤ 1 := min_le_left _ _
    have h3 : b i ≤ B := (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |b j|) (Finset.mem_univ i))
    linarith
  have hsplit : a i ⬝ᵥ x = a' i ⬝ᵥ x + (a i - a' i) ⬝ᵥ x := by rw [sub_dotProduct]; ring
  have hle_abs : (a i - a' i) ⬝ᵥ x ≤ (c / 2) * ‖x‖ :=
    (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_right hnd (norm_nonneg x)))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀ (half_pos hc_pos)).mpr (by linarith)

/-- **Uniform bounded perturbation stability**: if `K = halfspaceInter a b` is bounded and nonempty
with `[Finite m]`, then for every `ε > 0` there exists `δ > 0` such that whenever `a', b'` lie
within `δ` of `a, b` row-wise, `halfspaceInter a' b'` is bounded and contained in
`Metric.thickening ε K`. -/
theorem exists_pos_perturbed_halfspaceInter_subset {m : Type*} [Finite m] {n : ℕ}
    {a : m → Fin n → ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (halfspaceInter a b))
    (hne : (halfspaceInter a b).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (a' : m → Fin n → ℝ) (b' : m → ℝ),
        (∀ i, ‖a' i - a i‖ ≤ δ) → (∀ i, |b' i - b i| ≤ δ) →
        Bornology.IsBounded (halfspaceInter a' b') ∧
          halfspaceInter a' b' ⊆ Metric.thickening ε (halfspaceInter a b) := by
  classical
  let _ := Fintype.ofFinite m
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, zero_lt_one, fun a' b' _ _ ↦ ⟨Set.Finite.isBounded (Set.toFinite _), fun x _ ↦ ?_⟩⟩
    obtain ⟨y, hy⟩ := hne
    exact Metric.mem_thickening_iff.mpr ⟨y, hy, by rw [Subsingleton.elim x y, dist_self]; exact hε⟩
  · have hm_ne : (Finset.univ : Finset m).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
      have huniv : halfspaceInter a b = Set.univ := by
        ext x; simp only [mem_halfspaceInter_iff, Set.mem_univ, iff_true]
        intro i; exact hempty.elim i
      have hv0 : Pi.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) = 0 :=
        eq_zero_of_ray_mem_isBounded (huniv ▸ hbdd) (x₀ := 0) fun _ _ ↦ Set.mem_univ _
      simpa using congrFun hv0 ⟨0, hn_pos⟩
    obtain ⟨δ₁, R, hδ₁_pos, hR_nn, hball⟩ :=
      exists_pos_perturbed_halfspaceInter_subset_closedBall hn_pos hm_ne hbdd hne
    let D : Set (Fin n → ℝ) :=
      Metric.closedBall (0 : Fin n → ℝ) R \ Metric.thickening ε (halfspaceInter a b)
    rcases D.eq_empty_or_nonempty with hD_empty | hD_ne
    · refine ⟨δ₁, hδ₁_pos, fun a' b' ha' hb' ↦ ?_⟩
      have hsub := hball a' b' ha' hb'
      refine ⟨Metric.isBounded_closedBall.subset hsub, fun x hx ↦ ?_⟩
      by_contra hnot; have hxD : x ∈ D := ⟨hsub hx, hnot⟩; rw [hD_empty] at hxD; exact hxD
    · let ψ : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.sup' hm_ne fun i ↦ a i ⬝ᵥ x - b i
      have hψ_cont : Continuous ψ := Continuous.finset_sup'_apply hm_ne fun i _ ↦
        (continuous_dotProduct (a i)).sub continuous_const
      obtain ⟨y₀, hy₀D, hy₀_min⟩ :=
        ((isCompact_closedBall (0 : Fin n → ℝ) R).diff Metric.isOpen_thickening).exists_isMinOn
          hD_ne hψ_cont.continuousOn
      have hη_pos : 0 < ψ y₀ := by
        by_contra hle; push Not at hle
        have hy₀K : y₀ ∈ halfspaceInter a b := mem_halfspaceInter_iff.mpr fun i ↦ by
          have := (Finset.le_sup' (fun j ↦ a j ⬝ᵥ y₀ - b j) (Finset.mem_univ i)).trans hle
          linarith
        exact hy₀D.2 (Metric.self_subset_thickening hε _ hy₀K)
      set η := ψ y₀
      let δ : ℝ := min δ₁ (η / (2 * ((n : ℝ) * R + 1)))
      have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      refine ⟨δ, lt_min hδ₁_pos (div_pos hη_pos (by positivity)), fun a' b' ha' hb' ↦ ?_⟩
      have hsub := hball a' b' (fun i ↦ (ha' i).trans (min_le_left _ _))
        (fun i ↦ (hb' i).trans (min_le_left _ _))
      refine ⟨Metric.isBounded_closedBall.subset hsub, fun x hx ↦ ?_⟩
      by_contra hnot
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hm_ne (fun j ↦ a j ⬝ᵥ x - b j)
      have hviol : η ≤ a i ⬝ᵥ x - b i := hi ▸ hy₀_min ⟨hsub hx, hnot⟩
      have hx' : a' i ⬝ᵥ x ≤ b' i := mem_halfspaceInter_iff.mp hx i
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
      have hdiff : |(a i - a' i) ⬝ᵥ x| ≤ (n : ℝ) * δ * R := by
        have h1 := abs_dotProduct_le_card_mul_norm (a i - a' i) x
        rw [Fintype.card_fin, norm_sub_rev] at h1
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (ha' i) hn_cast_pos.le) hx_norm
          (norm_nonneg x) (by positivity))
      have hb_diff : b' i - b i ≤ δ := (le_abs_self _).trans (hb' i)
      have hδ_le2 : δ * ((n : ℝ) * R + 1) ≤ η / 2 := by
        calc δ * ((n : ℝ) * R + 1)
            ≤ (η / (2 * ((n : ℝ) * R + 1))) * ((n : ℝ) * R + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = η / 2 := by field_simp
      have hsplit : a i ⬝ᵥ x - b i = (a' i ⬝ᵥ x - b' i) + (a i - a' i) ⬝ᵥ x + (b' i - b i) := by
        rw [sub_dotProduct]; ring
      have habs : (a i - a' i) ⬝ᵥ x ≤ (n : ℝ) * δ * R := (le_abs_self _).trans hdiff
      linarith

end Perturbation

/-! ### Nontrivial separation witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def stdSimplexRowsFinTwo : Fin 3 → Fin 2 → ℝ :=
  fun i j ↦
    if i = 0 then (if j = 0 then -1 else 0)
    else if i = 1 then (if j = 1 then -1 else 0)
    else 1

private def stdSimplexRhsFinTwo : Fin 3 → ℝ :=
  fun i ↦ if i = 2 then 1 else 0

/-- Positive witness on `Fin 2 → ℝ`: the standard 2-simplex admits an irredundant half-space
representation. -/
theorem exists_isIrredundantHalfspaceRep_fin_two :
    ∃ (a : Fin 3 → Fin 2 → ℝ) (b : Fin 3 → ℝ), IsIrredundantHalfspaceRep a b := by
  refine ⟨stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, ?_, ?_, ?_⟩
  · intro i h0; fin_cases i
    · have := congrFun h0 0; norm_num [stdSimplexRowsFinTwo] at this
    · have := congrFun h0 1; norm_num [stdSimplexRowsFinTwo] at this
    · have := congrFun h0 0; norm_num [stdSimplexRowsFinTwo] at this
  · refine ⟨fun _ ↦ (1 / 4 : ℝ), fun i ↦ ?_⟩
    fin_cases i <;> norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct,
      Fin.sum_univ_two]
  · intro i; fin_cases i
    · refine ⟨![0, 1 / 2], by norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct,
        Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 0], by norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct,
        Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 1 / 2], by norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct,
        Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stdSimplexRowsFinTwo, stdSimplexRhsFinTwo, dotProduct, Fin.sum_univ_two]

/-- Negative witness on `Fin 2 → ℝ`: duplicating a nonzero constraint with a strictly weaker
right-hand side fails `IsIrredundantHalfspaceRep`. -/
theorem exists_not_isIrredundantHalfspaceRep_fin_two :
    ∃ (a : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ), ¬ IsIrredundantHalfspaceRep a b := by
  refine ⟨fun _ j ↦ if j = 0 then 1 else 0, ![1, 2], fun hirr ↦ ?_⟩
  obtain ⟨x, hx1, hx0⟩ := hirr.2.2 1
  have hlt := hx0 0 (by decide)
  norm_num [dotProduct, Fin.sum_univ_two] at hx1 hlt; linarith

/-- Positive witness on `Fin 2 → ℝ`: the standard 2-simplex is a full-dimensional simplex. -/
theorem exists_isFullDimSimplex_fin_two : ∃ K : Set (Fin 2 → ℝ), IsFullDimSimplex K := by
  let v : Fin 3 → Fin 2 → ℝ := ![0, ![1, 0], ![0, 1]]
  refine ⟨convexHull ℝ (Set.range v), v, ?_, rfl⟩
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hcomb i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Fin 2 → ℝ),
    Finset.weightedVSubOfPoint_apply] at hcomb
  have hcomb' : ∑ j : Fin 3, w j • v j = 0 := by simpa using hcomb
  have hsum : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three] using hw_sum
  have h0 : w 1 = 0 := by simpa [v, Fin.sum_univ_three] using congrFun hcomb' 0
  have h1 : w 2 = 0 := by simpa [v, Fin.sum_univ_three] using congrFun hcomb' 1
  fin_cases i
  · change w 0 = 0; linarith
  · exact h0
  · exact h1

/-- Negative witness on `Fin 2 → ℝ`: `Set.univ` is unbounded and hence not a full-dimensional
simplex. -/
theorem exists_not_isFullDimSimplex_fin_two : ∃ K : Set (Fin 2 → ℝ), ¬ IsFullDimSimplex K := by
  refine ⟨Set.univ, fun hK ↦ ?_⟩
  have h0 : Pi.single (0 : Fin 2) (1 : ℝ) = 0 :=
    eq_zero_of_ray_mem_isBounded hK.isCompact.isBounded (x₀ := 0) fun _ _ ↦ Set.mem_univ _
  simpa using congrFun h0 0

end Witnesses

end Optimization.LatticeFree
