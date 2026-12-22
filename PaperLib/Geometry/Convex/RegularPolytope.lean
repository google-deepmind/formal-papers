module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Zonotope

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Regular Convex Polytopes and Polar Face-Lattice Duality

This module develops the combinatorial and metric duality theory of convex polytopes and regular
polytopes in finite-dimensional real inner product spaces, building directly on `Convex.IsPolytope`
(`PaperLib.Geometry.Convex.Zonotope`) and `InnerProductSpace.oneSidedPolar`
(`PaperLib.Geometry.Convex.Polar`):

- **Polytope faces, flags, regularity, and combinatorial equivalence**:
  `Convex.IsFullDimensional`, `Convex.HasCentroidAtOrigin`, `Convex.IsFace`, `Convex.IsFlag`,
  `Convex.IsRegularPolytope`, `Convex.CombinatoriallyEquivalent`, and `Convex.dualFace`.
- **Polar polytopality and face-lattice anti-isomorphism**:
  for a full-dimensional convex polytope $P \subset E$ whose vertex centroid is the origin $0$,
  its one-sided polar $P^\circ = \{y \in E \mid \forall x \in P,\; \langle x, y \rangle \le 1\}$
  is again a nonempty convex polytope (`Convex.isPolytope_oneSidedPolar`), the bidual recovers $P$
  (`Convex.oneSidedPolar_oneSidedPolar_of_polytope_centroid`), and the dual-face correspondence
  $F \mapsto F^\diamond = \{y \in P^\circ \mid \forall x \in F,\; \langle x, y \rangle = 1\}$
  induces an inclusion-reversing involution between the face lattices of $P$ and $P^\circ$
  (`Convex.dualFaceOrderIso`).
- **Polar duality of regular polytopes** (Ratcliffe, *Foundations of Hyperbolic Manifolds*, §6.3;
  McMullen–Schulte, *Abstract Regular Polytopes*, §2B; Ziegler, *Lectures on Polytopes*, §2.3):
  every Euclidean symmetry of a polytope with vertex centroid at $0$ fixes $0$, preserves the inner
  product, preserves $P^\circ$, and intertwines the dual-face bijection; consequently, if $P$ is a
  full-dimensional regular polytope with centroid at $0$, then $P^\circ$ is a regular polytope and
  $(P^\circ)^\circ$ is combinatorially equivalent to $P$
  (`Convex.polarDual_isRegularPolytope_and_bidual_combinatoriallyEquivalent`).
- **Concrete positive and sharpness witnesses on $\mathbb{R}$**:
  the symmetric interval $[-1, 1] \subset \mathbb{R}$ is a full-dimensional regular polytope with
  centroid at $0$ (`Convex.isRegularPolytope_Icc_neg_one_one`,
  `Convex.isFullDimensional_Icc_neg_one_one`, `Convex.hasCentroidAtOrigin_Icc_neg_one_one`),
  whereas the shifted interval $[0, 1] \subset \mathbb{R}$ has unbounded one-sided polar
  $(-\infty, 1]$, which is not a polytope (`Convex.not_isPolytope_oneSidedPolar_Icc_zero_one`),
  demonstrating that the origin-centroid condition cannot be dropped.

## Main declarations

- `Convex.IsFullDimensional`, `Convex.HasCentroidAtOrigin`, `Convex.IsFace`, `Convex.IsFlag`,
  `Convex.IsRegularPolytope`, `Convex.CombinatoriallyEquivalent`, `Convex.dualFace`:
  faces, flags, symmetry transitivity, combinatorial equivalence, and polar dual faces.
- `Convex.isPolytope_oneSidedPolar`, `Convex.oneSidedPolar_oneSidedPolar_of_polytope_centroid`,
  `Convex.dualFaceOrderIso`: polar polytopality, biduality, and face-lattice anti-isomorphism.
- `Convex.polarDual_isRegularPolytope_and_bidual_combinatoriallyEquivalent`:
  polar duality of full-dimensional regular polytopes with centroid at the origin and combinatorial
  equivalence of the bidual.
- `Convex.isRegularPolytope_Icc_neg_one_one`, `Convex.isFullDimensional_Icc_neg_one_one`,
  `Convex.hasCentroidAtOrigin_Icc_neg_one_one`, `Convex.not_isPolytope_oneSidedPolar_Icc_zero_one`:
  nontrivial positive and negative/sharpness witnesses on $\mathbb{R}$.

## References

* Domenico Cantone, Jean-Paul Doignon, Alfio Giarlotta, Stephen Watson, *Resolutions of Convex
  Geometries*, arXiv:2103.01581 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Finset
open scoped RealInnerProductSpace

namespace Convex

/-! ### Core definitions for regular polytopes and face lattices -/

section Definitions

variable {E : Type*}

/-- A subset `P` of a real vector space `E` is **full-dimensional** if its affine span is the whole
space `E`. -/
@[expose] def IsFullDimensional [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  affineSpan ℝ P = ⊤

/-- Definitional unfolding of `Convex.IsFullDimensional`. -/
theorem isFullDimensional_def [AddCommGroup E] [Module ℝ E] (P : Set E) :
    IsFullDimensional P = (affineSpan ℝ P = ⊤) := rfl

/-- Characterization of `Convex.IsFullDimensional`. -/
@[simp, grind =]
theorem isFullDimensional_iff [AddCommGroup E] [Module ℝ E] {P : Set E} :
    IsFullDimensional P ↔ affineSpan ℝ P = ⊤ := Iff.rfl

/-- A subset `P` of a real vector space `E` has its **vertex centroid at the origin** if its set of
extreme points is a finite nonempty set `V` whose barycenter `V.centroid ℝ id` equals `0`. -/
@[expose] def HasCentroidAtOrigin [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  ∃ V : Finset E, V.Nonempty ∧ (V : Set E) = P.extremePoints ℝ ∧ V.centroid ℝ id = 0

/-- Definitional unfolding of `Convex.HasCentroidAtOrigin`. -/
theorem hasCentroidAtOrigin_def [AddCommGroup E] [Module ℝ E] (P : Set E) :
    HasCentroidAtOrigin P =
      (∃ V : Finset E, V.Nonempty ∧ (V : Set E) = P.extremePoints ℝ ∧ V.centroid ℝ id = 0) := rfl

/-- A **face** of a subset `P` in a real topological vector space `E` is an exposed subset
`IsExposed ℝ P F` (which includes `∅` and `P` itself). -/
@[expose] def IsFace [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P F : Set E) : Prop :=
  IsExposed ℝ P F

/-- Definitional unfolding of `Convex.IsFace`. -/
theorem isFace_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P F : Set E) :
    IsFace P F = IsExposed ℝ P F := rfl

/-- Characterization of `Convex.IsFace`. -/
@[simp, grind =]
theorem isFace_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P F : Set E} :
    IsFace P F ↔ IsExposed ℝ P F := Iff.rfl

/-- The empty set is a face of every subset `P`. -/
theorem isFace_empty [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    IsFace P ∅ := isExposed_empty

/-- Every subset `P` is a face of itself (exposed by the zero functional). -/
theorem isFace_self [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    IsFace P P := fun _ ↦ ⟨0, by ext x; simp⟩

/-- A **flag** of `P` is a maximal chain of faces of `P` ordered by inclusion. -/
@[expose] def IsFlag [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (C : Set (Set E)) : Prop :=
  C ⊆ {F | IsFace P F} ∧ IsChain (· ⊆ ·) C ∧
    ∀ C', C' ⊆ {F | IsFace P F} → IsChain (· ⊆ ·) C' → C ⊆ C' → C = C'

/-- Definitional unfolding of `Convex.IsFlag`. -/
theorem isFlag_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (C : Set (Set E)) :
    IsFlag P C = (C ⊆ {F | IsFace P F} ∧ IsChain (· ⊆ ·) C ∧
      ∀ C', C' ⊆ {F | IsFace P F} → IsChain (· ⊆ ·) C' → C ⊆ C' → C = C') := rfl

/-- A subset `P` of a real normed space `E` is a **regular polytope** if it is a nonempty convex
polytope whose Euclidean symmetry group (affine isometries of `E` mapping `P` onto itself) acts
transitively on its flags. -/
@[expose] def IsRegularPolytope [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) : Prop :=
  IsPolytope P ∧ P.Nonempty ∧
    ∀ C₁ C₂, IsFlag P C₁ → IsFlag P C₂ →
      ∃ g : E ≃ᵃⁱ[ℝ] E, g '' P = P ∧ (Set.image g) '' C₁ = C₂

/-- Definitional unfolding of `Convex.IsRegularPolytope`. -/
theorem isRegularPolytope_def [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :
    IsRegularPolytope P = (IsPolytope P ∧ P.Nonempty ∧
      ∀ C₁ C₂, IsFlag P C₁ → IsFlag P C₂ →
        ∃ g : E ≃ᵃⁱ[ℝ] E, g '' P = P ∧ (Set.image g) '' C₁ = C₂) := rfl

/-- Two subsets `P` and `Q` of a real topological vector space `E` are **combinatorially
equivalent** if their face lattices (ordered by inclusion) are order-isomorphic. -/
@[expose] def CombinatoriallyEquivalent [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P Q : Set E) : Prop :=
  Nonempty ({F : Set E // IsFace P F} ≃o {F : Set E // IsFace Q F})

/-- Definitional unfolding of `Convex.CombinatoriallyEquivalent`. -/
theorem combinatoriallyEquivalent_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P Q : Set E) :
    CombinatoriallyEquivalent P Q =
      Nonempty ({F : Set E // IsFace P F} ≃o {F : Set E // IsFace Q F}) := rfl

/-- Combinatorial equivalence is reflexive. -/
@[simp] theorem CombinatoriallyEquivalent.refl [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) : CombinatoriallyEquivalent P P :=
  ⟨OrderIso.refl _⟩

/-- Combinatorial equivalence is symmetric. -/
theorem CombinatoriallyEquivalent.symm [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P Q : Set E} (h : CombinatoriallyEquivalent P Q) : CombinatoriallyEquivalent Q P :=
  h.map OrderIso.symm

/-- Combinatorial equivalence is transitive. -/
theorem CombinatoriallyEquivalent.trans [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P Q R : Set E} (h₁ : CombinatoriallyEquivalent P Q) (h₂ : CombinatoriallyEquivalent Q R) :
    CombinatoriallyEquivalent P R :=
  ⟨h₁.some.trans h₂.some⟩

/-- The **dual face** of a subset `F` inside a set `Q` of a real inner product space `E`:
$F^\diamond_Q = \{y \in Q \mid \forall x \in F,\; \langle x, y \rangle = 1\}$. -/
@[expose] def dualFace [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q F : Set E) : Set E :=
  {y ∈ Q | ∀ x ∈ F, ⟪x, y⟫ = 1}

/-- Definitional unfolding of `Convex.dualFace`. -/
theorem dualFace_def [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q F : Set E) :
    dualFace Q F = {y ∈ Q | ∀ x ∈ F, ⟪x, y⟫ = 1} := rfl

/-- Membership characterization for `Convex.dualFace`. -/
@[simp, grind =]
theorem mem_dualFace_iff [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q F : Set E} {y : E} :
    y ∈ dualFace Q F ↔ y ∈ Q ∧ ∀ x ∈ F, ⟪x, y⟫ = 1 := Iff.rfl

/-- The dual face of the empty set inside `Q` is all of `Q`. -/
@[simp] theorem dualFace_empty [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E) :
    dualFace Q ∅ = Q := by
  ext y; simp

/-- The dual-face map `F ↦ dualFace Q F` is inclusion-reversing. -/
theorem dualFace_antitone [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E) :
    Antitone (dualFace Q) :=
  fun _ _ h _ ⟨hyQ, hyB⟩ ↦ ⟨hyQ, fun x hxA ↦ hyB x (h hxA)⟩

/-- A nonempty convex polytope is equivalently the convex hull of a nonempty `Finset`. -/
theorem isPolytope_and_nonempty_iff [AddCommGroup E] [Module ℝ E] {P : Set E} :
    (IsPolytope P ∧ P.Nonempty) ↔ ∃ S : Finset E, S.Nonempty ∧ convexHull ℝ (S : Set E) = P := by
  constructor
  · rintro ⟨⟨S, rfl⟩, hne⟩
    refine ⟨S, ?_, rfl⟩
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty.mp hS] at hne
    simp at hne
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, rfl⟩, (Finset.coe_nonempty.mpr hS).convexHull⟩

end Definitions

/-! ### Polar polytopality and face-lattice duality -/

section PolarDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isPolytope_of_isCompact_convex_extremePoints_finite
    (Q : Set E) (h_comp : IsCompact Q) (h_conv : Convex ℝ Q)
    (h_fin : (Q.extremePoints ℝ).Finite) :
    IsPolytope Q := by
  refine ⟨h_fin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have h_cl := closure_convexHull_extremePoints h_comp h_conv
  rw [(h_fin.isClosed_convexHull ℝ).closure_eq] at h_cl
  exact h_cl

private lemma extremePoints_oneSidedPolar_finite (S : Finset E) :
    ((InnerProductSpace.oneSidedPolar (convexHull ℝ (S : Set E))).extremePoints ℝ).Finite := by
  classical
  let P' := InnerProductSpace.oneSidedPolar (convexHull ℝ (S : Set E))
  let active : E → Finset E := fun y ↦ S.filter (fun x ↦ ⟪x, y⟫ = 1)
  have h_maps : Set.MapsTo active (P'.extremePoints ℝ) (S.powerset : Set (Finset E)) := by
    intro y _
    rw [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _
  apply Set.Finite.of_injOn h_maps _ (Finset.finite_toSet _)
  intro y₁ hy₁ y₂ hy₂ h_act
  by_contra h_ne
  let d := y₂ - y₁
  have hd_zero_of_mem : ∀ x ∈ active y₁, ⟪x, d⟫ = 0 := by
    intro x hx
    have hx₂ : x ∈ active y₂ := h_act ▸ hx
    have h1 : ⟪x, y₁⟫ = 1 := (Finset.mem_filter.mp hx).2
    have h2 : ⟪x, y₂⟫ = 1 := (Finset.mem_filter.mp hx₂).2
    rw [inner_sub_right, h2, h1, sub_self]
  let T := S.filter (fun x ↦ ⟪x, y₁⟫ ≠ 1)
  have hT_pos : ∀ x ∈ T, 0 < 1 - ⟪x, y₁⟫ := by
    intro x hx
    obtain ⟨hxS, h_ne1⟩ := Finset.mem_filter.mp hx
    have hy1' : y₁ ∈ InnerProductSpace.oneSidedPolar (S : Set E) := by
      simpa only [P', InnerProductSpace.oneSidedPolar_convexHull] using hy₁.1
    have h_le : ⟪x, y₁⟫ ≤ 1 := InnerProductSpace.mem_oneSidedPolar.mp hy1' x hxS
    exact sub_pos.mpr (lt_of_le_of_ne h_le h_ne1)
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ T, δ ≤ 1 - ⟪x, y₁⟫ := by
    by_cases hT : T.Nonempty
    · refine ⟨T.inf' hT (fun x ↦ 1 - ⟪x, y₁⟫), ?_, fun x hx ↦ Finset.inf'_le _ hx⟩
      exact (Finset.lt_inf'_iff _).mpr hT_pos
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      exact ⟨1, zero_lt_one, fun x hx ↦ by
        rw [hT] at hx; exact False.elim (Finset.notMem_empty x hx)⟩
  let M : ℝ := 1 + ∑ x ∈ S, |⟪x, d⟫|
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let ε : ℝ := δ / M
  have hε_pos : 0 < ε := div_pos hδ_pos hM_pos
  have h_mem : ∀ s : ℝ, |s| ≤ ε → y₁ + s • d ∈ P' := by
    intro s hs
    simp only [P', InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    intro x hxS
    rw [inner_add_right, real_inner_smul_right]
    by_cases hx_act : ⟪x, y₁⟫ = 1
    · have hx_in : x ∈ active y₁ := Finset.mem_filter.mpr ⟨hxS, hx_act⟩
      rw [hd_zero_of_mem x hx_in, mul_zero, add_zero, hx_act]
    · have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hx_act⟩
      have h_abs_le : |⟪x, d⟫| ≤ ∑ z ∈ S, |⟪z, d⟫| :=
        Finset.single_le_sum (f := fun z ↦ |⟪z, d⟫|) (fun z _ ↦ abs_nonneg _) hxS
      have h_mul_le : s * ⟪x, d⟫ ≤ ε * |⟪x, d⟫| := by
        calc s * ⟪x, d⟫ ≤ |s * ⟪x, d⟫| := le_abs_self _
          _ = |s| * |⟪x, d⟫| := abs_mul s _
          _ ≤ ε * |⟪x, d⟫| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have h_eps_le : ε * |⟪x, d⟫| ≤ δ := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
        dsimp [M]; linarith
      linarith [hδ_le x hxT]
  have hz₁ : y₁ - ε • d ∈ P' := by
    have := h_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    simpa [sub_eq_add_neg, neg_smul] using this
  have hz₂ : y₁ + ε • d ∈ P' := h_mem ε (by rw [abs_of_pos hε_pos])
  have h_seg : y₁ ∈ openSegment ℝ (y₁ - ε • d) (y₁ + ε • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have h_eq := hy₁.2 hz₁ hz₂ h_seg
  have hd_eq : ε • d = 0 := sub_eq_self.mp h_eq
  rcases smul_eq_zero.mp hd_eq with hε0 | hd0
  · linarith
  · exact h_ne (sub_eq_zero.mp hd0).symm

private lemma isBounded_oneSidedPolar_of_span_top
    (P : Set E) (V : Finset E) (hVP : (V : Set E) ⊆ P)
    (h_sum : ∑ v ∈ V, v = 0) (h_span : Submodule.span ℝ (V : Set E) = ⊤) :
    Bornology.IsBounded (InnerProductSpace.oneSidedPolar P) := by
  let L : E →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun y v ↦ ⟪(v : E), y⟫
      map_add' := fun y₁ y₂ ↦ by ext v; exact inner_add_right _ _ _
      map_smul' := fun r y ↦ by ext v; exact real_inner_smul_right _ _ _ }
  have h_ker : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h_orth : (V : Set E) ⊆ (Submodule.span ℝ {y})ᗮ := by
      intro v hv
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact congr_fun hy ⟨v, hv⟩
    have h_top : (Submodule.span ℝ (V : Set E)) ≤ (Submodule.span ℝ {y})ᗮ :=
      Submodule.span_le.mpr h_orth
    rw [h_span] at h_top
    have hy_orth : y ∈ (Submodule.span ℝ {y})ᗮ := h_top Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero] at hy_orth
    exact hy_orth
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective L h_ker
  let Gc := G.toContinuousLinearMap
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖Gc‖ * V.card, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy_eq : y = Gc (L y) := (LinearMap.congr_fun hG y).symm
  rw [hy_eq]
  refine (Gc.le_opNorm (L y)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Gc))
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg V.card)]
  intro ⟨v, hv⟩
  change |⟪v, y⟫| ≤ V.card
  have h_nonneg : ∀ w ∈ V, 0 ≤ 1 - ⟪w, y⟫ := fun w hw ↦
    sub_nonneg.mpr (InnerProductSpace.mem_oneSidedPolar.mp hy w (hVP hw))
  have h_tot : ∑ w ∈ V, (1 - ⟪w, y⟫) = V.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← sum_inner, h_sum, inner_zero_left, sub_zero]
  have h_single : 1 - ⟪v, y⟫ ≤ V.card := by
    rw [← h_tot]
    exact Finset.single_le_sum h_nonneg hv
  have hv_card : (1 : ℝ) ≤ V.card := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨v, hv⟩)
  rw [abs_le]
  exact ⟨by linarith, by linarith [InnerProductSpace.mem_oneSidedPolar.mp hy v (hVP hv)]⟩

private lemma span_eq_top_of_affineSpan_convexHull_eq_top (V : Finset E)
    (h_aff : affineSpan ℝ (convexHull ℝ (V : Set E)) = ⊤) :
    Submodule.span ℝ (V : Set E) = ⊤ := by
  rw [affineSpan_convexHull] at h_aff
  have h_le : affineSpan ℝ (V : Set E) ≤ (Submodule.span ℝ (V : Set E)).toAffineSubspace :=
    affineSpan_le.mpr Submodule.subset_span
  rw [h_aff, top_le_iff] at h_le
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x ∈ (⊤ : AffineSubspace ℝ E) := AffineSubspace.mem_top ℝ E x
  rw [← h_le] at hx
  exact hx

private lemma sum_eq_zero_and_zero_mem_of_centroid_eq_zero (V : Finset E) (hV : V.Nonempty)
    (h_cent : V.centroid ℝ id = 0) :
    (∑ v ∈ V, v = 0) ∧ (0 : E) ∈ convexHull ℝ (V : Set E) := by
  have h_mem : V.centroid ℝ id ∈ convexHull ℝ (V : Set E) :=
    Finset.centroid_mem_convexHull V hV
  rw [h_cent] at h_mem
  refine ⟨?_, h_mem⟩
  rw [Finset.centroid_eq_centerMass V hV id, Finset.centerMass] at h_cent
  simp only [Finset.centroidWeights_apply, id_eq, Finset.sum_const, nsmul_eq_mul] at h_cent
  have h_card : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_ne_zero
  rw [mul_inv_cancel₀ h_card, inv_one, one_smul, ← Finset.smul_sum] at h_cent
  rcases smul_eq_zero.mp h_cent with h_inv | h_sum
  · exact False.elim (inv_ne_zero h_card h_inv)
  · exact h_sum

private lemma face_eq_convexHull_filter (S : Finset E) (F : Set E)
    [DecidablePred (· ∈ F)] (hF : IsFace (convexHull ℝ (S : Set E)) F) :
    F = convexHull ℝ (S.filter (· ∈ F) : Set E) := by
  let P := convexHull ℝ (S : Set E)
  apply Set.Subset.antisymm
  · rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.coe_empty, convexHull_empty,
        le_rfl]
    · obtain ⟨l, hFl⟩ := hF hF_ne
      intro x hxF
      have hx_pair : x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := by rwa [hFl] at hxF
      obtain ⟨hxP, hx_max⟩ := hx_pair
      rw [Finset.mem_convexHull'] at hxP ⊢
      obtain ⟨w, hw_nonneg, hw_sum, rfl⟩ := hxP
      have h_le : ∀ s ∈ S, w s * l s ≤ w s * l (∑ z ∈ S, w z • z) := fun s hs ↦
        mul_le_mul_of_nonneg_left (hx_max s (subset_convexHull ℝ (S : Set E) hs)) (hw_nonneg s hs)
      have h_sum_eq : ∑ s ∈ S, w s * l s = ∑ s ∈ S, w s * l (∑ z ∈ S, w z • z) := by
        rw [← Finset.sum_mul, hw_sum, one_mul, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [l.map_smul, smul_eq_mul]
      have h_eq := (Finset.sum_eq_sum_iff_of_le h_le).mp h_sum_eq
      have h_mem_F : ∀ s ∈ S, w s ≠ 0 → s ∈ F := by
        intro s hsS hws
        have h_ls : l s = l (∑ z ∈ S, w z • z) := mul_left_cancel₀ hws (h_eq s hsS)
        rw [hFl]
        refine ⟨subset_convexHull ℝ (S : Set E) hsS, fun y hy ↦ ?_⟩
        rw [h_ls]
        exact hx_max y hy
      refine ⟨w, fun s hs ↦ hw_nonneg s (Finset.mem_filter.mp hs).1, ?_, ?_⟩
      · rw [← hw_sum]
        refine Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsF ↦ ?_
        by_contra hws
        exact hsF (Finset.mem_filter.mpr ⟨hsS, h_mem_F s hsS hws⟩)
      · refine Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsF ↦ ?_
        by_contra hws
        have hws0 : w s ≠ 0 := fun h ↦ hws (by rw [h, zero_smul])
        exact hsF (Finset.mem_filter.mpr ⟨hsS, h_mem_F s hsS hws0⟩)
  · have h_sub : (S.filter (· ∈ F) : Set E) ⊆ F := fun _ hx ↦ (Finset.mem_filter.mp hx).2
    exact convexHull_min h_sub (hF.convex (convex_convexHull ℝ (S : Set E)))

/-- For any `Q ⊆ (conv A)°`, taking the convex hull of `A` does not change its dual face in `Q`. -/
theorem dualFace_convexHull (Q A : Set E)
    (hQ : Q ⊆ InnerProductSpace.oneSidedPolar (convexHull ℝ A)) :
    dualFace Q (convexHull ℝ A) = dualFace Q A := by
  ext y
  simp only [mem_dualFace_iff, and_congr_right_iff]
  intro hyQ
  constructor
  · intro h x hx
    exact h x (subset_convexHull ℝ A hx)
  · intro h x hx
    have h_le : ⟪x, y⟫ ≤ 1 := InnerProductSpace.mem_oneSidedPolar.mp (hQ hyQ) x hx
    have h_ge : 1 ≤ ⟪x, y⟫ := by
      have h_conv : Convex ℝ {z : E | 1 ≤ ⟪z, y⟫} := by
        intro a ha b hb u v hu hv huv
        simp only [Set.mem_ofPred, inner_add_left, real_inner_smul_left] at ha hb ⊢
        nlinarith
      exact convexHull_min (fun z hz ↦ (h z hz).ge) h_conv hx
    linarith

private lemma isFace_dualFace (S : Finset E) (F : Set E)
    (hF : IsFace (convexHull ℝ (S : Set E)) F) :
    IsFace (InnerProductSpace.oneSidedPolar (convexHull ℝ (S : Set E)))
      (dualFace (InnerProductSpace.oneSidedPolar (convexHull ℝ (S : Set E))) F) := by
  classical
  let P := convexHull ℝ (S : Set E)
  let P' := InnerProductSpace.oneSidedPolar P
  let T := S.filter (· ∈ F)
  have hF_eq : F = convexHull ℝ (T : Set E) := face_eq_convexHull_filter S F hF
  have hT_sub : (T : Set E) ⊆ P :=
    (Finset.coe_subset.mpr (Finset.filter_subset _ S)).trans (subset_convexHull ℝ (S : Set E))
  have hP'_sub : P' ⊆ InnerProductSpace.oneSidedPolar (convexHull ℝ (T : Set E)) :=
    InnerProductSpace.oneSidedPolar_antitone (convexHull_mono (Finset.coe_subset.mpr
      (Finset.filter_subset _ S)))
  have h_df_eq : dualFace P' F = dualFace P' (T : Set E) := by
    nth_rw 1 [hF_eq]
    exact dualFace_convexHull P' (T : Set E) hP'_sub
  intro h_ne
  obtain ⟨y₀, hy₀⟩ := h_ne
  rw [h_df_eq] at hy₀ ⊢
  let b : E := ∑ x ∈ T, x
  refine ⟨innerSL ℝ b, ?_⟩
  ext y
  simp only [mem_dualFace_iff, Finset.mem_coe, Set.mem_ofPred, innerSL_apply_apply]
  rw [and_congr_right_iff]
  intro hyP'
  constructor
  · intro hy z hzP'
    dsimp [b]
    rw [sum_inner, sum_inner]
    refine Finset.sum_le_sum fun x hxT ↦ ?_
    rw [hy x hxT]
    exact InnerProductSpace.mem_oneSidedPolar.mp hzP' x (hT_sub hxT)
  · intro hy x hxT
    have h_le : ∀ w ∈ T, ⟪w, y⟫ ≤ 1 := fun w hw ↦
      InnerProductSpace.mem_oneSidedPolar.mp hyP' w (hT_sub hw)
    have h_sum_ge : ∑ _w ∈ T, (1 : ℝ) ≤ ∑ w ∈ T, ⟪w, y⟫ := by
      have h_zy : ⟪b, y₀⟫ ≤ ⟪b, y⟫ := hy y₀ hy₀.1
      dsimp [b] at h_zy
      rw [sum_inner, sum_inner] at h_zy
      have hy₀_sum : ∑ w ∈ T, ⟪w, y₀⟫ = ∑ _w ∈ T, (1 : ℝ) :=
        Finset.sum_congr rfl fun w hw ↦ hy₀.2 w hw
      linarith
    have h_sum_eq : ∑ w ∈ T, ⟪w, y⟫ = ∑ _w ∈ T, (1 : ℝ) :=
      le_antisymm (Finset.sum_le_sum h_le) h_sum_ge
    exact (Finset.sum_eq_sum_iff_of_le h_le).mp h_sum_eq x hxT

private lemma dualFace_dualFace_eq_self [CompleteSpace E] (Q : Set E) (A : Finset E)
    (hQ_eq : Q = InnerProductSpace.oneSidedPolar (convexHull ℝ (A : Set E)))
    (h0Q : (0 : E) ∈ Q) (h0Q' : (0 : E) ∈ InnerProductSpace.oneSidedPolar Q)
    (F : Set E) (hF : IsFace Q F) :
    dualFace Q (dualFace (InnerProductSpace.oneSidedPolar Q) F) = F := by
  let Q' := InnerProductSpace.oneSidedPolar Q
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · ext x
    simp only [dualFace_empty, mem_dualFace_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_forall]
    intro _
    exact ⟨0, h0Q', by simp⟩
  · by_cases hFQ : F = Q
    · subst hFQ
      ext x
      simp only [mem_dualFace_iff, and_iff_left_iff_imp]
      intro _ y ⟨_, hy⟩
      have := hy 0 h0Q
      simp at this
    · obtain ⟨l, hFl⟩ := hF hF_ne
      obtain ⟨x₀, hx₀⟩ := hF_ne
      have hx₀_pair : x₀ ∈ Q ∧ ∀ z ∈ Q, l z ≤ l x₀ := by rwa [hFl] at hx₀
      let m := l x₀
      let u : E := (InnerProductSpace.toDual ℝ E).symm l
      have hu : ∀ z, ⟪u, z⟫ = l z := fun _ ↦ InnerProductSpace.toDual_symm_apply
      have hm_pos : 0 < m := by
        let M : ℝ := 1 + ∑ a ∈ A, |⟪a, u⟫|
        have hM_pos : 0 < M :=
          add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        let c : ℝ := M⁻¹
        have hc_pos : 0 < c := inv_pos.mpr hM_pos
        have hcu_mem : c • u ∈ Q := by
          rw [hQ_eq, InnerProductSpace.oneSidedPolar_convexHull,
            InnerProductSpace.mem_oneSidedPolar]
          intro a ha
          rw [real_inner_smul_right]
          have h_le : ⟪a, u⟫ ≤ M := by
            have : |⟪a, u⟫| ≤ ∑ b ∈ A, |⟪b, u⟫| :=
              Finset.single_le_sum (f := fun b ↦ |⟪b, u⟫|) (fun _ _ ↦ abs_nonneg _) ha
            dsimp [M]
            linarith [le_abs_self ⟪a, u⟫]
          exact (inv_mul_le_iff₀ hM_pos).mpr (by linarith)
        have h_le_m : c * ⟪u, u⟫ ≤ m := by
          have := hx₀_pair.2 (c • u) hcu_mem
          rwa [← hu (c • u), real_inner_smul_right] at this
        have hm_nonneg : 0 ≤ m := le_trans (mul_nonneg hc_pos.le real_inner_self_nonneg) h_le_m
        refine lt_of_le_of_ne hm_nonneg fun hm0 ↦ hFQ ?_
        have hu0 : u = 0 := by
          have h_uu_le : ⟪u, u⟫ ≤ 0 := nonpos_of_mul_nonpos_right (hm0 ▸ h_le_m) hc_pos
          exact inner_self_eq_zero.mp (le_antisymm h_uu_le real_inner_self_nonneg)
        rw [hFl]
        ext z
        simp only [Set.mem_ofPred, and_iff_left_iff_imp]
        intro _ w _
        simp only [← hu, hu0, inner_zero_left, le_rfl]
      let y₀ : E := m⁻¹ • u
      have hy₀_mem : y₀ ∈ dualFace Q' F := by
        refine ⟨InnerProductSpace.mem_oneSidedPolar.mpr fun z hz ↦ ?_, fun x hx ↦ ?_⟩
        · rw [real_inner_comm, real_inner_smul_left, hu]
          exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith [hx₀_pair.2 z hz])
        · have hx_pair : x ∈ Q ∧ ∀ z ∈ Q, l z ≤ l x := by rwa [hFl] at hx
          have h_lx : l x = m := le_antisymm (hx₀_pair.2 x hx_pair.1) (hx_pair.2 x₀ hx₀_pair.1)
          rw [real_inner_comm, real_inner_smul_left, hu, h_lx, inv_mul_cancel₀ hm_pos.ne']
      ext x
      constructor
      · intro ⟨hxQ, hx_df⟩
        have h_eq1 := hx_df y₀ hy₀_mem
        rw [real_inner_smul_left, hu] at h_eq1
        have h_lx : l x = m := by
          have := congrArg (m * ·) h_eq1
          rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_one] at this
        rw [hFl]
        refine ⟨hxQ, fun z hz ↦ ?_⟩
        rw [h_lx]
        exact hx₀_pair.2 z hz
      · intro hxF
        have hx_pair : x ∈ Q ∧ ∀ z ∈ Q, l z ≤ l x := by rwa [hFl] at hxF
        refine ⟨hx_pair.1, fun y hy ↦ ?_⟩
        rw [real_inner_comm]
        exact hy.2 x hxF

private lemma isFlag_image_dualFace (Q Q' : Set E)
    (h_maps : ∀ F, IsFace Q F → IsFace Q' (dualFace Q' F))
    (h_maps' : ∀ F', IsFace Q' F' → IsFace Q (dualFace Q F'))
    (h_inv : ∀ F, IsFace Q F → dualFace Q (dualFace Q' F) = F)
    (h_inv' : ∀ F', IsFace Q' F' → dualFace Q' (dualFace Q F') = F')
    (C' : Set (Set E)) (hC' : IsFlag Q' C') :
    IsFlag Q ((dualFace Q) '' C') ∧ (dualFace Q') '' ((dualFace Q) '' C') = C' := by
  have h_chain_map : ∀ (P₁ : Set E) {M : Set (Set E)},
      IsChain (· ⊆ ·) M → IsChain (· ⊆ ·) ((dualFace P₁) '' M) := by
    rintro P₁ M hM _ ⟨A', hA'M, rfl⟩ _ ⟨B', hB'M, rfl⟩ hne
    have hne' : A' ≠ B' := fun h ↦ hne (h ▸ rfl)
    rcases hM hA'M hB'M hne' with hAB | hBA
    · exact Or.inr (dualFace_antitone P₁ hAB)
    · exact Or.inl (dualFace_antitone P₁ hBA)
  have h_ret : (dualFace Q') '' ((dualFace Q) '' C') = C' := by
    rw [Set.image_image]
    ext F'
    constructor
    · rintro ⟨G', hG', rfl⟩
      dsimp
      rwa [h_inv' G' (hC'.1 hG')]
    · intro hF'
      exact ⟨F', hF', h_inv' F' (hC'.1 hF')⟩
  refine ⟨⟨?_, h_chain_map Q hC'.2.1, ?_⟩, h_ret⟩
  · rintro _ ⟨F', hF', rfl⟩
    exact h_maps' F' (hC'.1 hF')
  · intro D hD_sub hD_chain hCD
    let D' := (dualFace Q') '' D
    have hD'_sub : D' ⊆ {F' | IsFace Q' F'} := by
      rintro _ ⟨F, hFD, rfl⟩
      exact h_maps F (hD_sub hFD)
    have hC'_sub_D' : C' ⊆ D' := by
      rw [← h_ret]
      exact Set.image_mono hCD
    have hC'_eq_D' : C' = D' := hC'.2.2 D' hD'_sub (h_chain_map Q' hD_chain) hC'_sub_D'
    have hD_ret : (dualFace Q) '' D' = D := by
      dsimp [D']
      rw [Set.image_image]
      ext F
      constructor
      · rintro ⟨G, hGD, rfl⟩
        dsimp
        rwa [h_inv G (hD_sub hGD)]
      · intro hFD
        exact ⟨F, hFD, h_inv F (hD_sub hFD)⟩
    rw [← hD_ret, ← hC'_eq_D']

private lemma isometry_fixes_origin_and_preserves_inner
    (P : Set E) (V : Finset E) (hV_ne : V.Nonempty)
    (hV_ext : (V : Set E) = P.extremePoints ℝ) (h_sum : ∑ v ∈ V, v = 0)
    (g : E ≃ᵃⁱ[ℝ] E) (hgP : g '' P = P) :
    (∀ x y : E, ⟪g x, g y⟫ = ⟪x, y⟫) ∧
    g '' (InnerProductSpace.oneSidedPolar P) = InnerProductSpace.oneSidedPolar P ∧
    ∀ F : Set E,
      g '' (dualFace (InnerProductSpace.oneSidedPolar P) F) =
        dualFace (InnerProductSpace.oneSidedPolar P) (g '' F) := by
  have hg_lin : ∀ (h : E ≃ᵃⁱ[ℝ] E) (x : E), h x = h.linearIsometryEquiv x + h 0 := fun h x ↦ by
    simpa [vadd_eq_add] using h.map_vadd 0 x
  have hg_symm_P : g.symm '' P = P := by
    nth_rw 1 [← hgP]
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and, AffineIsometryEquiv.symm_apply_apply,
      exists_eq_right]
  have hgV : ∀ v ∈ V, g v ∈ V := by
    intro v hv
    rw [← Finset.mem_coe, hV_ext] at hv ⊢
    refine ⟨by rw [← hgP]; exact Set.mem_image_of_mem g hv.1, fun x₁ hx₁ x₂ hx₂ h_seg ↦ ?_⟩
    have hx₁' : g.symm x₁ ∈ P := by rw [← hg_symm_P]; exact Set.mem_image_of_mem g.symm hx₁
    have hx₂' : g.symm x₂ ∈ P := by rw [← hg_symm_P]; exact Set.mem_image_of_mem g.symm hx₂
    have h_seg' : v ∈ openSegment ℝ (g.symm x₁) (g.symm x₂) := by
      rcases h_seg with ⟨a, b, ha, hb, hab, h_eq⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have h_comb : a • g.symm x₁ + b • g.symm x₂ = g.symm (a • x₁ + b • x₂) := by
        rw [hg_lin g.symm x₁, hg_lin g.symm x₂, hg_lin g.symm (a • x₁ + b • x₂),
          map_add, map_smul, map_smul, smul_add, smul_add, ← add_assoc, add_right_comm (a • _),
          add_assoc, ← add_smul, hab, one_smul]
      rw [h_comb, h_eq, AffineIsometryEquiv.symm_apply_apply]
    have h_eq := hv.2 hx₁' hx₂' h_seg'
    exact g.symm.injective (by rw [h_eq, AffineIsometryEquiv.symm_apply_apply])
  have h_map_eq : V.map g.toEquiv.toEmbedding = V := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) (by simp)
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact hgV v hv
  have h_sum_gv : ∑ v ∈ V, g v = 0 := by
    have h := Finset.sum_map V g.toEquiv.toEmbedding id
    simp only [Equiv.coe_toEmbedding, id_eq] at h
    change ∑ x ∈ V.map g.toEquiv.toEmbedding, x = ∑ v ∈ V, g v at h
    rw [← h, h_map_eq, h_sum]
  have hg0 : g 0 = 0 := by
    have h1 : ∑ v ∈ V, g v = (V.card : ℝ) • g 0 := by
      calc ∑ v ∈ V, g v = ∑ v ∈ V, (g.linearIsometryEquiv v + g 0) :=
            Finset.sum_congr rfl fun v _ ↦ hg_lin g v
        _ = ∑ v ∈ V, g.linearIsometryEquiv v + ∑ _v ∈ V, g 0 := Finset.sum_add_distrib
        _ = g.linearIsometryEquiv (∑ v ∈ V, v) + (V.card : ℝ) • g 0 := by
            rw [← map_sum, Finset.sum_const, Nat.cast_smul_eq_nsmul]
        _ = (V.card : ℝ) • g 0 := by rw [h_sum, map_zero, zero_add]
    rw [h_sum_gv] at h1
    have h_card : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV_ne.card_ne_zero
    exact (smul_eq_zero_iff_right h_card).mp h1.symm
  have h_inner : ∀ x y : E, ⟪g x, g y⟫ = ⟪x, y⟫ := fun x y ↦ by
    rw [hg_lin g x, hg_lin g y, hg0, add_zero, add_zero]
    exact g.linearIsometryEquiv.inner_map_map x y
  have h_polar :
      g '' (InnerProductSpace.oneSidedPolar P) = InnerProductSpace.oneSidedPolar P := by
    have hg_eq : (g : E → E) = (g.linearIsometryEquiv : E → E) := funext fun x ↦ by
      rw [hg_lin g x, hg0, add_zero]
    have hP_lin : (g.linearIsometryEquiv : E → E) '' P = P := by rwa [← hg_eq]
    rw [hg_eq, ← InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv, hP_lin]
  refine ⟨h_inner, h_polar, fun F ↦ ?_⟩
  ext y
  constructor
  · rintro ⟨w, ⟨hwP', hwF⟩, rfl⟩
    refine ⟨by rw [← h_polar]; exact Set.mem_image_of_mem g hwP', ?_⟩
    rintro _ ⟨x, hxF, rfl⟩
    rw [h_inner]
    exact hwF x hxF
  · rintro ⟨hyP', hyF⟩
    refine ⟨g.symm y, ⟨?_, ?_⟩, g.apply_symm_apply y⟩
    · rw [← h_polar] at hyP'
      rcases hyP' with ⟨w, hwP', rfl⟩
      simpa using hwP'
    · intro x hxF
      have h := hyF (g x) (Set.mem_image_of_mem g hxF)
      have h_eq : y = g (g.symm y) := (g.apply_symm_apply y).symm
      rw [← h_inner x (g.symm y), ← h_eq]
      exact h

private lemma polytope_centroid_vertex_data {P : Set E}
    (hP_poly : IsPolytope P) (hP_cent : HasCentroidAtOrigin P) :
    ∃ V : Finset E, V.Nonempty ∧ (V : Set E) = P.extremePoints ℝ ∧
      P = convexHull ℝ (V : Set E) ∧ ∑ v ∈ V, v = 0 ∧ (0 : E) ∈ P := by
  obtain ⟨V, hV_ne, hV_ext, hV_cent⟩ := hP_cent
  have hP_V : P = convexHull ℝ (V : Set E) := by
    have h_cl := closure_convexHull_extremePoints hP_poly.isCompact hP_poly.convex
    rw [← hV_ext, (V.finite_toSet.isClosed_convexHull ℝ).closure_eq] at h_cl
    exact h_cl.symm
  obtain ⟨h_sum, h0P⟩ := sum_eq_zero_and_zero_mem_of_centroid_eq_zero V hV_ne hV_cent
  rw [← hP_V] at h0P
  exact ⟨V, hV_ne, hV_ext, hP_V, h_sum, h0P⟩

private lemma zero_mem_interior_oneSidedPolar_of_isBounded {Q : Set E}
    (hQ : Bornology.IsBounded Q) : (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar Q) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hQ
  let r : ℝ := (|R| + 1)⁻¹
  have hR1 : 0 < |R| + 1 := by positivity
  have hr : 0 < r := inv_pos.mpr hR1
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) hr) fun y hy ↦ ?_
  rw [InnerProductSpace.mem_oneSidedPolar]
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hxR : ‖x‖ ≤ |R| + 1 := by
    have hx' := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    linarith [le_abs_self R]
  calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ (|R| + 1) * r := mul_le_mul hxR hy.le (norm_nonneg y) hR1.le
    _ = 1 := mul_inv_cancel₀ hR1.ne'

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- For a convex polytope `P` in a finite-dimensional real inner product space whose vertex
centroid is at the origin, `0 ∈ P` and the bipolar equals `P`: `(P°)° = P`. -/
theorem oneSidedPolar_oneSidedPolar_of_polytope_centroid {P : Set E}
    (hP_poly : IsPolytope P) (hP_cent : HasCentroidAtOrigin P) :
    InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P := by
  obtain ⟨_, _, _, _, _, h0P⟩ := polytope_centroid_vertex_data hP_poly hP_cent
  exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    hP_poly.isCompact.isClosed hP_poly.convex h0P

/-- The one-sided polar `P°` of a full-dimensional convex polytope `P` with vertex centroid at the
origin is again a nonempty convex polytope, and the origin lies in the interior of both `P` and
`P°`. -/
theorem isPolytope_oneSidedPolar {P : Set E}
    (hP_poly : IsPolytope P) (hP_full : IsFullDimensional P)
    (hP_cent : HasCentroidAtOrigin P) :
    IsPolytope (InnerProductSpace.oneSidedPolar P) ∧
      (InnerProductSpace.oneSidedPolar P).Nonempty ∧
      (0 : E) ∈ interior P ∧
      (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar P) := by
  obtain ⟨V, _, hV_ext, hP_V, h_sum, _⟩ := polytope_centroid_vertex_data hP_poly hP_cent
  have h_span : Submodule.span ℝ (V : Set E) = ⊤ :=
    span_eq_top_of_affineSpan_convexHull_eq_top V (hP_V ▸ hP_full)
  have hVP_sub : (V : Set E) ⊆ P := by rw [hV_ext]; exact extremePoints_subset
  have hP'_bdd : Bornology.IsBounded (InnerProductSpace.oneSidedPolar P) :=
    isBounded_oneSidedPolar_of_span_top P V hVP_sub h_sum h_span
  have hP'_comp : IsCompact (InnerProductSpace.oneSidedPolar P) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨InnerProductSpace.isClosed_oneSidedPolar P, hP'_bdd⟩
  have hP'_ext_fin : ((InnerProductSpace.oneSidedPolar P).extremePoints ℝ).Finite := by
    rw [hP_V]
    exact extremePoints_oneSidedPolar_finite V
  have h0_int_P : (0 : E) ∈ interior P := by
    rw [← oneSidedPolar_oneSidedPolar_of_polytope_centroid hP_poly hP_cent]
    exact zero_mem_interior_oneSidedPolar_of_isBounded hP'_bdd
  exact ⟨isPolytope_of_isCompact_convex_extremePoints_finite _ hP'_comp
      (InnerProductSpace.convex_oneSidedPolar P) hP'_ext_fin,
    ⟨0, InnerProductSpace.zero_mem_oneSidedPolar P⟩,
    h0_int_P,
    zero_mem_interior_oneSidedPolar_of_isBounded hP_poly.isBounded⟩

/-- **Polar face-lattice anti-isomorphism**: for a full-dimensional convex polytope `P` with vertex
centroid at the origin, the dual-face map `F ↦ dualFace P° F` is an order isomorphism between the
face lattice of `P` and the order dual of the face lattice of `P°`. -/
@[expose] noncomputable def dualFaceOrderIso {P : Set E}
    (hP_poly : IsPolytope P) (hP_full : IsFullDimensional P)
    (hP_cent : HasCentroidAtOrigin P) :
    {F : Set E // IsFace P F} ≃o
      {F' : Set E // IsFace (InnerProductSpace.oneSidedPolar P) F'}ᵒᵈ where
  toFun F := OrderDual.toDual ⟨dualFace (InnerProductSpace.oneSidedPolar P) F.val, by
    obtain ⟨S, hP_S⟩ := hP_poly
    have hF : IsFace P F.val := F.property
    generalize F.val = G at hF ⊢
    rw [← hP_S] at hF ⊢
    exact isFace_dualFace S G hF⟩
  invFun F' := ⟨dualFace P (OrderDual.ofDual F').val, by
    have hP''_eq : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
      oneSidedPolar_oneSidedPolar_of_polytope_centroid hP_poly hP_cent
    have hP'_poly : IsPolytope (InnerProductSpace.oneSidedPolar P) :=
      (isPolytope_oneSidedPolar hP_poly hP_full hP_cent).1
    obtain ⟨S', hP'_S'⟩ := hP'_poly
    have hF' : IsFace (InnerProductSpace.oneSidedPolar P) (OrderDual.ofDual F').val :=
      (OrderDual.ofDual F').property
    generalize (OrderDual.ofDual F').val = G' at hF' ⊢
    rw [← hP''_eq]
    rw [← hP'_S'] at hF' ⊢
    exact isFace_dualFace S' G' hF'⟩
  left_inv F := Subtype.ext <| by
    have hP''_eq : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
      oneSidedPolar_oneSidedPolar_of_polytope_centroid hP_poly hP_cent
    have hP'_poly : IsPolytope (InnerProductSpace.oneSidedPolar P) :=
      (isPolytope_oneSidedPolar hP_poly hP_full hP_cent).1
    obtain ⟨_, _, _, _, _, h0P⟩ := polytope_centroid_vertex_data hP_poly hP_cent
    have h0P' : (0 : E) ∈ InnerProductSpace.oneSidedPolar P :=
      InnerProductSpace.zero_mem_oneSidedPolar P
    obtain ⟨S', hP'_S'⟩ := hP'_poly
    have hP_eq : P = InnerProductSpace.oneSidedPolar (convexHull ℝ (S' : Set E)) := by
      rw [hP'_S', hP''_eq]
    exact dualFace_dualFace_eq_self P S' hP_eq h0P h0P' F.val F.property
  right_inv F' := by
    apply OrderDual.ofDual.injective
    refine Subtype.ext ?_
    have hP''_eq : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
      oneSidedPolar_oneSidedPolar_of_polytope_centroid hP_poly hP_cent
    obtain ⟨_, _, _, _, _, h0P⟩ := polytope_centroid_vertex_data hP_poly hP_cent
    have h0P' : (0 : E) ∈ InnerProductSpace.oneSidedPolar P :=
      InnerProductSpace.zero_mem_oneSidedPolar P
    obtain ⟨S, hP_S⟩ := hP_poly
    have hP'_eq : InnerProductSpace.oneSidedPolar P =
        InnerProductSpace.oneSidedPolar (convexHull ℝ (S : Set E)) := by rw [hP_S]
    have h0P'' : (0 : E) ∈ InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) := by
      rw [hP''_eq]; exact h0P
    have h := dualFace_dualFace_eq_self (InnerProductSpace.oneSidedPolar P) S hP'_eq h0P' h0P''
      (OrderDual.ofDual F').val (OrderDual.ofDual F').property
    rwa [hP''_eq] at h
  map_rel_iff' {F₁ F₂} := by
    change dualFace (InnerProductSpace.oneSidedPolar P) F₂.val ⊆
        dualFace (InnerProductSpace.oneSidedPolar P) F₁.val ↔ F₁.val ⊆ F₂.val
    constructor
    · intro hsub
      have hrev := dualFace_antitone P hsub
      have hP''_eq : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
        oneSidedPolar_oneSidedPolar_of_polytope_centroid hP_poly hP_cent
      have hP'_poly : IsPolytope (InnerProductSpace.oneSidedPolar P) :=
        (isPolytope_oneSidedPolar hP_poly hP_full hP_cent).1
      obtain ⟨_, _, _, _, _, h0P⟩ := polytope_centroid_vertex_data hP_poly hP_cent
      have h0P' : (0 : E) ∈ InnerProductSpace.oneSidedPolar P :=
        InnerProductSpace.zero_mem_oneSidedPolar P
      obtain ⟨S', hP'_S'⟩ := hP'_poly
      have hP_eq : P = InnerProductSpace.oneSidedPolar (convexHull ℝ (S' : Set E)) := by
        rw [hP'_S', hP''_eq]
      rw [dualFace_dualFace_eq_self P S' hP_eq h0P h0P' F₁.val F₁.property,
        dualFace_dualFace_eq_self P S' hP_eq h0P h0P' F₂.val F₂.property] at hrev
      exact hrev
    · intro hle
      exact dualFace_antitone (InnerProductSpace.oneSidedPolar P) hle

/-- Forward formula for `dualFaceOrderIso`: it maps a face `F` of `P` to its dual face in `P°`. -/
@[simp]
theorem dualFaceOrderIso_apply {P : Set E}
    (hP_poly : IsPolytope P) (hP_full : IsFullDimensional P)
    (hP_cent : HasCentroidAtOrigin P) (F : {F : Set E // IsFace P F}) :
    (OrderDual.ofDual (dualFaceOrderIso hP_poly hP_full hP_cent F)).val =
      dualFace (InnerProductSpace.oneSidedPolar P) F.val := rfl

/-- Inverse formula for `dualFaceOrderIso`: it maps a dual face `F'` of `P°` back to its dual face
in `P`. -/
@[simp]
theorem dualFaceOrderIso_symm_apply {P : Set E}
    (hP_poly : IsPolytope P) (hP_full : IsFullDimensional P)
    (hP_cent : HasCentroidAtOrigin P)
    (F' : {F' : Set E // IsFace (InnerProductSpace.oneSidedPolar P) F'}ᵒᵈ) :
    ((dualFaceOrderIso hP_poly hP_full hP_cent).symm F').val =
      dualFace P (OrderDual.ofDual F').val := rfl

/-- **Polar duality of regular polytopes** (Ratcliffe, §6.3; McMullen–Schulte, §2B; Ziegler, §2.3).
If `P` is a full-dimensional regular polytope in a finite-dimensional real inner product space `E`
whose vertex centroid is at the origin, then its polar dual `P°` is a regular polytope in `E` and
its bidual `(P°)°` is combinatorially equivalent to `P`. -/
theorem polarDual_isRegularPolytope_and_bidual_combinatoriallyEquivalent
    (P : Set E) (hP_reg : IsRegularPolytope P) (hP_full : IsFullDimensional P)
    (hP_cent : HasCentroidAtOrigin P) :
    let P' := InnerProductSpace.oneSidedPolar P
    let P'' := InnerProductSpace.oneSidedPolar P'
    IsRegularPolytope P' ∧ CombinatoriallyEquivalent P'' P := by
  intro P' P''
  obtain ⟨hP_poly, -, hP_trans⟩ := hP_reg
  obtain ⟨V, hV_ne, hV_ext, hP_V, h_sum, h0P⟩ :=
    polytope_centroid_vertex_data hP_poly hP_cent
  have h0P' : (0 : E) ∈ P' := InnerProductSpace.zero_mem_oneSidedPolar P
  have hP'_poly_ne := isPolytope_oneSidedPolar hP_poly hP_full hP_cent
  have hP''_eq_P : InnerProductSpace.oneSidedPolar P' = P :=
    oneSidedPolar_oneSidedPolar_of_polytope_centroid hP_poly hP_cent
  refine ⟨⟨hP'_poly_ne.1, hP'_poly_ne.2.1, ?_⟩, ?_⟩
  · obtain ⟨S', hP'_S'⟩ := hP'_poly_ne.1
    have hP'_S'' : convexHull ℝ (S' : Set E) = P' := hP'_S'
    have h_maps : ∀ F, IsFace P F → IsFace P' (dualFace P' F) := fun F hF ↦ by
      change IsFace (InnerProductSpace.oneSidedPolar P)
        (dualFace (InnerProductSpace.oneSidedPolar P) F)
      rw [hP_V] at hF ⊢
      exact isFace_dualFace V F hF
    have h_maps' : ∀ F', IsFace P' F' → IsFace P (dualFace P F') := fun F' hF' ↦ by
      rw [← hP''_eq_P]
      rw [← hP'_S''] at hF' ⊢
      exact isFace_dualFace S' F' hF'
    have h_inv : ∀ F, IsFace P F → dualFace P (dualFace P' F) = F := fun F hF ↦ by
      have hP_eq_polar : P = InnerProductSpace.oneSidedPolar (convexHull ℝ (S' : Set E)) := by
        rw [hP'_S'', hP''_eq_P]
      exact dualFace_dualFace_eq_self P S' hP_eq_polar h0P h0P' F hF
    have h_inv' : ∀ F', IsFace P' F' → dualFace P' (dualFace P F') = F' := fun F' hF' ↦ by
      have hP'_eq_polar : P' = InnerProductSpace.oneSidedPolar (convexHull ℝ (V : Set E)) := by
        rw [← hP_V]
      have h0P'' : (0 : E) ∈ InnerProductSpace.oneSidedPolar P' := by rw [hP''_eq_P]; exact h0P
      have h := dualFace_dualFace_eq_self P' V hP'_eq_polar h0P' h0P'' F' hF'
      rwa [hP''_eq_P] at h
    intro C₁' C₂' hC₁' hC₂'
    obtain ⟨hC₁, hC₁_ret⟩ := isFlag_image_dualFace P P' h_maps h_maps' h_inv h_inv' C₁' hC₁'
    obtain ⟨hC₂, hC₂_ret⟩ := isFlag_image_dualFace P P' h_maps h_maps' h_inv h_inv' C₂' hC₂'
    obtain ⟨g, hgP, hgC⟩ := hP_trans ((dualFace P) '' C₁') ((dualFace P) '' C₂') hC₁ hC₂
    obtain ⟨_, hgP', hg_df⟩ :=
      isometry_fixes_origin_and_preserves_inner P V hV_ne hV_ext h_sum g hgP
    refine ⟨g, hgP', ?_⟩
    have h_comm : (Set.image g) '' ((dualFace P') '' ((dualFace P) '' C₁')) =
        (dualFace P') '' ((Set.image g) '' ((dualFace P) '' C₁')) := by
      ext F
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
        exact ⟨g '' G, ⟨G, hG, rfl⟩, (hg_df G).symm⟩
      · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
        exact ⟨dualFace P' G, ⟨G, hG, rfl⟩, hg_df G⟩
    rw [← hC₁_ret, h_comm, hgC, hC₂_ret]
  · change CombinatoriallyEquivalent (InnerProductSpace.oneSidedPolar P') P
    rw [hP''_eq_P]
    exact CombinatoriallyEquivalent.refl P

end FiniteDimensional

end PolarDuality

/-! ### Positive and negative/sharpness witnesses on `ℝ` -/

section Witnesses

private lemma Icc_neg_one_one_eq_convexHull :
    Icc (-1 : ℝ) 1 = convexHull ℝ (({-1, 1} : Finset ℝ) : Set ℝ) := by
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
    segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma isFace_Icc_neg_one_one_iff (F : Set ℝ) :
    IsFace (Icc (-1 : ℝ) 1) F ↔
      F = ∅ ∨ F = {-1} ∨ F = {1} ∨ F = Icc (-1 : ℝ) 1 := by
  constructor
  · intro hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨l, hFl⟩ := hF hne
      have hl : ∀ x : ℝ, l x = x * l 1 := fun x ↦ by
        have h := l.map_smul x (1 : ℝ)
        simpa [smul_eq_mul] using h
      rcases lt_trichotomy (l 1) 0 with hneg | hzero | hpos
      · right; left
        rw [hFl]; ext x
        simp only [Set.mem_ofPred, Set.mem_Icc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hx1, _⟩, hmax⟩
          have h := hmax (-1) ⟨le_rfl, by norm_num⟩
          rw [hl (-1), hl x] at h
          nlinarith
        · rintro rfl
          refine ⟨⟨le_rfl, by norm_num⟩, fun y ⟨hy1, _⟩ ↦ ?_⟩
          rw [hl y, hl (-1)]
          nlinarith
      · right; right; right
        rw [hFl]; ext x
        simp only [Set.mem_ofPred, and_iff_left_iff_imp]
        intro _ y _
        rw [hl y, hl x, hzero, mul_zero, mul_zero]
      · right; right; left
        rw [hFl]; ext x
        simp only [Set.mem_ofPred, Set.mem_Icc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, hx2⟩, hmax⟩
          have h := hmax 1 ⟨by norm_num, le_rfl⟩
          rw [hl 1, hl x] at h
          nlinarith
        · rintro rfl
          refine ⟨⟨by norm_num, le_rfl⟩, fun y ⟨_, hy2⟩ ↦ ?_⟩
          rw [hl y, hl 1]
          nlinarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact isFace_empty _
    · intro _
      refine ⟨-ContinuousLinearMap.id ℝ ℝ, ?_⟩
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred, Set.mem_Icc, neg_apply,
        ContinuousLinearMap.id_apply]
      constructor
      · rintro rfl; exact ⟨⟨le_rfl, by norm_num⟩, fun y ⟨hy1, _⟩ ↦ by linarith⟩
      · rintro ⟨⟨hx1, _⟩, hmax⟩; linarith [hmax (-1) ⟨le_rfl, by norm_num⟩]
    · intro _
      refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_⟩
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred, Set.mem_Icc, ContinuousLinearMap.id_apply]
      constructor
      · rintro rfl; exact ⟨⟨by norm_num, le_rfl⟩, fun y ⟨_, hy2⟩ ↦ hy2⟩
      · rintro ⟨⟨_, hx2⟩, hmax⟩; linarith [hmax 1 ⟨by norm_num, le_rfl⟩]
    · exact isFace_self _

private lemma isFlag_Icc_neg_one_one_iff (C : Set (Set ℝ)) :
    IsFlag (Icc (-1 : ℝ) 1) C ↔
      C = {∅, {-1}, Icc (-1 : ℝ) 1} ∨ C = {∅, {1}, Icc (-1 : ℝ) 1} := by
  have hface_empty : IsFace (Icc (-1 : ℝ) 1) ∅ := isFace_empty _
  have hface_self : IsFace (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := isFace_self _
  have hface_neg : IsFace (Icc (-1 : ℝ) 1) {-1} :=
    (isFace_Icc_neg_one_one_iff _).mpr (Or.inr (Or.inl rfl))
  have hface_pos : IsFace (Icc (-1 : ℝ) 1) {1} :=
    (isFace_Icc_neg_one_one_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hnot_both : ∀ M : Set (Set ℝ), IsChain (· ⊆ ·) M →
      ({-1} : Set ℝ) ∈ M → ({1} : Set ℝ) ∈ M → False := by
    intro M hM h1 h2
    have hne : ({-1} : Set ℝ) ≠ {1} := fun h ↦ by
      have : (-1 : ℝ) ∈ ({1} : Set ℝ) := h ▸ Set.mem_singleton (-1)
      norm_num at this
    rcases hM h1 h2 hne with hsub | hsub
    · have : (-1 : ℝ) ∈ ({1} : Set ℝ) := hsub (Set.mem_singleton (-1))
      norm_num at this
    · have : (1 : ℝ) ∈ ({-1} : Set ℝ) := hsub (Set.mem_singleton 1)
      norm_num at this
  constructor
  · rintro ⟨hsub, hchain, hmax⟩
    have hempty_mem : (∅ : Set ℝ) ∈ C := by
      have hC' : C = insert ∅ C := hmax (insert ∅ C)
        (Set.insert_subset hface_empty hsub)
        (hchain.insert fun F _ _ ↦ Or.inl (Set.empty_subset F))
        (Set.subset_insert _ _)
      rw [hC']; exact Set.mem_insert _ _
    have hself_mem : Icc (-1 : ℝ) 1 ∈ C := by
      have hC' : C = insert (Icc (-1 : ℝ) 1) C := hmax (insert (Icc (-1 : ℝ) 1) C)
        (Set.insert_subset hface_self hsub)
        (hchain.insert fun F hFC _ ↦ Or.inr (by
          rcases (isFace_Icc_neg_one_one_iff F).mp (hsub hFC) with rfl | rfl | rfl | rfl
          · exact Set.empty_subset _
          · exact Set.singleton_subset_iff.mpr ⟨le_rfl, by norm_num⟩
          · exact Set.singleton_subset_iff.mpr ⟨by norm_num, le_rfl⟩
          · exact Subset.rfl))
        (Set.subset_insert _ _)
      rw [hC']; exact Set.mem_insert _ _
    by_cases hneg : ({-1} : Set ℝ) ∈ C
    · left
      ext F
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hFC
        rcases (isFace_Icc_neg_one_one_iff F).mp (hsub hFC) with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hnot_both C hchain hneg hFC)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact hempty_mem
        · exact hneg
        · exact hself_mem
    · right
      have hpos : ({1} : Set ℝ) ∈ C := by
        have hC' : C = insert {1} C := hmax (insert {1} C)
          (Set.insert_subset hface_pos hsub)
          (hchain.insert fun F hFC _ ↦ by
            rcases (isFace_Icc_neg_one_one_iff F).mp (hsub hFC) with rfl | rfl | rfl | rfl
            · exact Or.inr (Set.empty_subset _)
            · exact False.elim (hneg hFC)
            · exact Or.inl Subset.rfl
            · exact Or.inl (Set.singleton_subset_iff.mpr ⟨by norm_num, le_rfl⟩))
          (Set.subset_insert _ _)
        rw [hC']; exact Set.mem_insert _ _
      ext F
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hFC
        rcases (isFace_Icc_neg_one_one_iff F).mp (hsub hFC) with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hneg hFC)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact hempty_mem
        · exact hpos
        · exact hself_mem
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_, ?_⟩
      · rintro F (rfl | rfl | rfl)
        · exact hface_empty
        · exact hface_neg
        · exact hface_self
      · rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) _
        · exact Or.inl Subset.rfl
        · exact Or.inl (Set.empty_subset _)
        · exact Or.inl (Set.empty_subset _)
        · exact Or.inr (Set.empty_subset _)
        · exact Or.inl Subset.rfl
        · exact Or.inl (Set.singleton_subset_iff.mpr ⟨le_rfl, by norm_num⟩)
        · exact Or.inr (Set.empty_subset _)
        · exact Or.inr (Set.singleton_subset_iff.mpr ⟨le_rfl, by norm_num⟩)
        · exact Or.inl Subset.rfl
      · intro C' hC'_sub hC'_chain hsub
        apply Set.Subset.antisymm hsub
        intro F hFC'
        rcases (isFace_Icc_neg_one_one_iff F).mp (hC'_sub hFC') with rfl | rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact False.elim (hnot_both C' hC'_chain
            (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hFC')
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · refine ⟨?_, ?_, ?_⟩
      · rintro F (rfl | rfl | rfl)
        · exact hface_empty
        · exact hface_pos
        · exact hface_self
      · rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) _
        · exact Or.inl Subset.rfl
        · exact Or.inl (Set.empty_subset _)
        · exact Or.inl (Set.empty_subset _)
        · exact Or.inr (Set.empty_subset _)
        · exact Or.inl Subset.rfl
        · exact Or.inl (Set.singleton_subset_iff.mpr ⟨by norm_num, le_rfl⟩)
        · exact Or.inr (Set.empty_subset _)
        · exact Or.inr (Set.singleton_subset_iff.mpr ⟨by norm_num, le_rfl⟩)
        · exact Or.inl Subset.rfl
      · intro C' hC'_sub hC'_chain hsub
        apply Set.Subset.antisymm hsub
        intro F hFC'
        rcases (isFace_Icc_neg_one_one_iff F).mp (hC'_sub hFC') with rfl | rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact False.elim (hnot_both C' hC'_chain hFC'
            (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Positive witness: `[-1, 1] ⊂ ℝ` is full-dimensional. -/
theorem isFullDimensional_Icc_neg_one_one : IsFullDimensional (Icc (-1 : ℝ) 1) := by
  rw [isFullDimensional_iff, eq_top_iff]
  intro x _
  have h0 : (0 : ℝ) ∈ affineSpan ℝ (Icc (-1 : ℝ) 1) :=
    subset_affineSpan ℝ _ ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ affineSpan ℝ (Icc (-1 : ℝ) 1) :=
    subset_affineSpan ℝ _ ⟨by norm_num, le_rfl⟩
  have hvec : (1 : ℝ) - (0 : ℝ) ∈ (affineSpan ℝ (Icc (-1 : ℝ) 1)).direction :=
    AffineSubspace.vsub_mem_direction h1 h0
  have hx : x • ((1 : ℝ) - 0) +ᵥ (0 : ℝ) ∈ affineSpan ℝ (Icc (-1 : ℝ) 1) :=
    AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ x hvec) h0
  simpa using hx

/-- Positive witness: `[-1, 1] ⊂ ℝ` has its vertex centroid at `0`. -/
theorem hasCentroidAtOrigin_Icc_neg_one_one : HasCentroidAtOrigin (Icc (-1 : ℝ) 1) := by
  refine ⟨{-1, 1}, ⟨-1, by simp⟩, ?_, ?_⟩
  · ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_extremePoints]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨⟨le_rfl, by norm_num⟩, fun y hy z hz hseg ↦ ?_⟩
        rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
        simp only [smul_eq_mul] at heq
        exact ⟨by nlinarith [hy.1, hz.1], by nlinarith [hy.1, hz.1]⟩
      · refine ⟨⟨by norm_num, le_rfl⟩, fun y hy z hz hseg ↦ ?_⟩
        rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
        simp only [smul_eq_mul] at heq
        exact ⟨by nlinarith [hy.2, hz.2], by nlinarith [hy.2, hz.2]⟩
    · rintro ⟨⟨hx1, hx2⟩, hext⟩
      by_contra hne
      push Not at hne
      have h1 : -1 < x := lt_of_le_of_ne hx1 (Ne.symm hne.1)
      have h2 : x < 1 := lt_of_le_of_ne hx2 hne.2
      have hseg : x ∈ openSegment ℝ (-1 : ℝ) 1 :=
        ⟨(1 - x) / 2, (1 + x) / 2, by linarith, by linarith, by ring, by
          simp only [smul_eq_mul]; ring⟩
      have heq := hext (-1) ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ hseg
      linarith [heq.1]
  · rw [Finset.centroid_eq_centerMass _ (by simp) id, Finset.centerMass]
    simp only [Finset.centroidWeights_apply, id_eq, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)]
    norm_num [Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 1)]

/-- Positive witness: `[-1, 1] ⊂ ℝ` is a regular polytope (its two flags are interchanged by the
reflection `x ↦ -x`). -/
theorem isRegularPolytope_Icc_neg_one_one : IsRegularPolytope (Icc (-1 : ℝ) 1) := by
  refine ⟨⟨{-1, 1}, Icc_neg_one_one_eq_convexHull.symm⟩, ⟨0, by norm_num, by norm_num⟩, ?_⟩
  let r : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hr_apply : ∀ x : ℝ, r x = -x := fun _ ↦ rfl
  have hr_Icc : r '' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, hr_apply]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · intro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
  have hr_neg : r '' ({-1} : Set ℝ) = {1} := by simp [hr_apply]
  have hr_pos : r '' ({1} : Set ℝ) = {-1} := by simp [hr_apply]
  intro C₁ C₂ hC₁ hC₂
  rcases (isFlag_Icc_neg_one_one_iff C₁).mp hC₁ with rfl | rfl <;>
    rcases (isFlag_Icc_neg_one_one_iff C₂).mp hC₂ with rfl | rfl
  · exact ⟨AffineIsometryEquiv.refl ℝ ℝ, by simp, by simp⟩
  · exact ⟨r, hr_Icc, by simp [hr_neg, hr_Icc]⟩
  · exact ⟨r, hr_Icc, by simp [hr_pos, hr_Icc]⟩
  · exact ⟨AffineIsometryEquiv.refl ℝ ℝ, by simp, by simp⟩

/-- Negative / sharpness witness: the interval `[0, 1] ⊂ ℝ` does not contain `0` as its centroid,
and its one-sided polar `(-∞, 1]` is unbounded and therefore not a convex polytope (hence not a
regular polytope). -/
theorem not_isPolytope_oneSidedPolar_Icc_zero_one :
    ¬ IsPolytope (InnerProductSpace.oneSidedPolar (Icc (0 : ℝ) 1)) := by
  intro hpoly
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hpoly.isBounded
  let y : ℝ := -(|R| + 1)
  have hy_mem : y ∈ InnerProductSpace.oneSidedPolar (Icc (0 : ℝ) 1) := by
    rw [InnerProductSpace.mem_oneSidedPolar]
    intro x hx
    rw [RCLike.inner_apply, conj_trivial]
    dsimp [y]
    nlinarith [hx.1, abs_nonneg R]
  have hy_ball := hR hy_mem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy_ball
  dsimp [y] at hy_ball
  rw [abs_neg, abs_of_nonneg (by linarith [abs_nonneg R])] at hy_ball
  linarith [le_abs_self R]

end Witnesses

end Convex
