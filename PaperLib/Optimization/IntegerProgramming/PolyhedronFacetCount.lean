module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.LinearAlgebra.AffineSpace.Codimension

/-!
# Polyhedral Facet Counts and Intrinsic Irredundant Presentations

This module develops the general theory of facet counts and irredundant affine-inequality
presentations of convex polyhedra in finite-dimensional real normed spaces:

- `polyhedronFacetCount P` counts the facets (`Convex.IsFacet P Q`) of any subset `P` of a real
  topological vector space, vanishing on `∅` and `Set.univ`.
- On any finite-dimensional real normed space, every convex polyhedron
  (`TauCeti.IsConvexPolyhedron P`) has finitely many facets bounded above by the number of defining
  affine inequalities (`polyhedronFacetCount_setOf_forall_le`,
  `polyhedronFacetCount_halfspacePolyhedron_le`).
- Every nonempty convex polyhedron `P` admits an intrinsic irredundant inequality description on
  `affineSpan ℝ P` with `m = polyhedronFacetCount P` continuous affine functionals that are
  strictly negative at an intrinsic-interior point, individually active at witness points, and in
  bijection with the facets of `P` (`exists_intrinsic_irredundant_of_isConvexPolyhedron`).
- Pulling back a convex polyhedron along any continuous affine map `A : E →ᴬ[ℝ] F` never increases
  its number of facets (`polyhedronFacetCount_preimage_le`), with equality for continuous linear
  equivalences (`polyhedronFacetCount_preimage_continuousLinearEquiv`).

## Main declarations

- `Optimization.IntegerProgramming.polyhedronFacetCount`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_empty`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_univ`.
- `Optimization.IntegerProgramming.finite_setOf_isFacet_of_isConvexPolyhedron`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_setOf_forall_le`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_setOf_forall_le_card`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_halfspacePolyhedron_le`.
- `Optimization.IntegerProgramming.exists_intrinsic_irredundant_of_isConvexPolyhedron`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_preimage_le`,
  `Optimization.IntegerProgramming.polyhedronFacetCount_preimage_continuousLinearEquiv`.

## References

* Gennadiy Averkov, Simon Keil, Stefan Weltge, *The relaxation complexity of the standard
  simplex is logarithmic*, arXiv:2606.11852 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace Optimization.IntegerProgramming

section FacetCount

variable {E : Type*}

/-- Number of facets (`Convex.IsFacet P Q`) of a subset `P` of a real topological vector space. -/
noncomputable def polyhedronFacetCount [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) : ℕ :=
  {Q : Set E | Convex.IsFacet P Q}.ncard

/-- Definitional unfolding of `polyhedronFacetCount`. -/
theorem polyhedronFacetCount_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    polyhedronFacetCount P = {Q : Set E | Convex.IsFacet P Q}.ncard := by rfl

/-- The empty set has zero facets. -/
@[simp]
theorem polyhedronFacetCount_empty [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    polyhedronFacetCount (∅ : Set E) = 0 := by
  have hempty : {Q : Set E | Convex.IsFacet (∅ : Set E) Q} = ∅ := by
    ext Q
    simp only [mem_ofPred_eq, Convex.isFacet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hface, ⟨x, hx⟩, _, _⟩
    exact (Convex.isFace_iff.mp hface).subset hx
  rw [polyhedronFacetCount_def, hempty, ncard_empty]

/-- The whole space `Set.univ` has zero facets. -/
@[simp]
theorem polyhedronFacetCount_univ [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    polyhedronFacetCount (Set.univ : Set E) = 0 := by
  have hempty : {Q : Set E | Convex.IsFacet (Set.univ : Set E) Q} = ∅ := by
    ext Q
    simp only [mem_ofPred_eq, Convex.isFacet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hface, hne, hne_univ, _⟩
    obtain ⟨l, hl⟩ := Convex.isFace_iff.mp hface hne
    obtain ⟨x₀, hx₀⟩ := hne
    have hmax : ∀ y : E, l y ≤ l x₀ := fun y ↦ (hl ▸ hx₀).2 y (mem_univ y)
    have hl0 : l = 0 := by
      ext v
      have h1 : l (x₀ + v) ≤ l x₀ := hmax (x₀ + v)
      have h2 : l (x₀ - v) ≤ l x₀ := hmax (x₀ - v)
      simp only [map_add, map_sub, zero_apply] at h1 h2 ⊢
      linarith
    apply hne_univ
    rw [hl, hl0]
    ext y; simp
  rw [polyhedronFacetCount_def, hempty, ncard_empty]

end FacetCount

section ActiveFaceHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isFace_active_zero {P : Set E} (g : E →ᴬ[ℝ] ℝ) (hP : ∀ y ∈ P, g y ≤ 0) :
    Convex.IsFace P {y ∈ P | g y = 0} := by
  rw [Convex.isFace_iff]
  rintro ⟨x₀, hx₀P, hx₀0⟩
  refine ⟨g.contLinear, ?_⟩
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have h := g.contLinear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at h
    linarith
  ext y
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hyP ↦
    ⟨fun hgy z hzP ↦ by
      have hz := hP z hzP
      rw [hval z] at hz; rw [hval y] at hgy; linarith,
     fun hmax ↦ by
      have hy := hP y hyP
      have hx := hmax x₀ hx₀P
      rw [hval x₀] at hx₀0; rw [hval y] at *; linarith⟩

private lemma apply_sum_smul_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (hw : ∑ i ∈ s, w i = 1) (g : E →ᴬ[ℝ] ℝ) :
    g (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * g (p i) := by
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have h := g.contLinear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at h
    linarith
  rw [hval (∑ i ∈ s, w i • p i), map_sum]
  calc (∑ i ∈ s, g.contLinear (w i • p i)) + g 0
      = (∑ i ∈ s, w i * g.contLinear (p i)) + (∑ i ∈ s, w i) * g 0 := by
        simp [map_smul, smul_eq_mul, hw]
    _ = ∑ i ∈ s, w i * (g.contLinear (p i) + g 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i ∈ s, w i * g (p i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hval (p i)]

end ActiveFaceHelper

section NormedPolyhedronFacets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every facet of a presented polyhedron `P = {x | ∀ j : κ, g j x ≤ 0}` equals an active-row
face `{x ∈ P | g j x = 0}` for some row `j` that takes a strictly negative value on `P`. -/
private lemma exists_active_row_eq_of_isFacet {κ : Type*} [Finite κ] (g : κ → (E →ᴬ[ℝ] ℝ))
    {P Q : Set E} (hP : P = {x | ∀ j, g j x ≤ 0}) (hQ : Convex.IsFacet P Q) :
    ∃ j : κ, (∃ p ∈ P, g j p < 0) ∧ Q = {x ∈ P | g j x = 0} := by
  classical
  let _ := Fintype.ofFinite κ
  obtain ⟨hFace, hQne, hQneP, hQdim⟩ := Convex.isFacet_iff.mp hQ
  have hPconv : Convex ℝ P := by
    rw [hP]; exact (TauCeti.isConvexPolyhedron_setOf_forall g).convex
  have hQconv : Convex ℝ Q := (Convex.isFace_iff.mp hFace).convex hPconv
  have hQsub : Q ⊆ P := (Convex.isFace_iff.mp hFace).subset
  have hdisj : ∀ q ∈ Q, q ∉ intrinsicInterior ℝ P := fun q hqQ hqint ↦
    hQneP ((Convex.isFace_iff.mp hFace).eq_of_mem_intrinsicInterior hqQ hqint)
  have hP_aff : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0} := by
    ext x
    exact ⟨fun hx ↦ ⟨subset_affineSpan ℝ P hx, by rwa [hP] at hx⟩,
      fun hx ↦ by rw [hP]; exact hx.2⟩
  let J : Finset κ := Finset.univ.filter fun j ↦ ∃ p ∈ P, g j p < 0
  have hex : ∃ j ∈ J, Q ⊆ {x ∈ P | g j x = 0} := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ j ∈ J, ∃ p ∈ Q, g j p < 0 := fun j hj ↦ by
      obtain ⟨p, hpQ, hpnot⟩ := Set.not_subset.mp (hnone j hj)
      have hpP : p ∈ P := hQsub hpQ
      have hle : g j p ≤ 0 := by rw [hP] at hpP; exact hpP j
      exact ⟨p, hpQ, lt_of_le_of_ne hle fun heq ↦ hpnot ⟨hpP, heq⟩⟩
    rcases J.eq_empty_or_nonempty with hJ0 | hJne
    · obtain ⟨q, hqQ⟩ := hQne
      refine hdisj q hqQ
        ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hP_aff).mpr ⟨hQsub hqQ, ?_⟩)
      intro j hj
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hJ0] at hjJ; exact False.elim (Finset.notMem_empty j hjJ)
    · choose pts hptsQ hpts_lt using hlt
      let p : κ → E := fun j ↦ if hj : j ∈ J then pts j hj else 0
      have hcard : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJne.card_pos
      have hsum_w : ∑ _i ∈ J, (J.card : ℝ)⁻¹ = (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
      let q : E := ∑ i ∈ J, (J.card : ℝ)⁻¹ • p i
      have hqQ : q ∈ Q := hQconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum_w
        fun i hi ↦ by simpa [p, hi] using hptsQ i hi
      refine hdisj q hqQ
        ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hP_aff).mpr ⟨hQsub hqQ, ?_⟩)
      intro j hj
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hgj : g j q = (J.card : ℝ)⁻¹ * ∑ i ∈ J, g j (p i) := by
        rw [apply_sum_smul_eq J _ p hsum_w (g j), Finset.mul_sum]
      have hneg : ∑ i ∈ J, g j (p i) < 0 := by
        simpa using Finset.sum_lt_sum (f := fun i ↦ g j (p i)) (g := fun _ ↦ (0 : ℝ))
          (fun i hi ↦ by
            have hpiP : p i ∈ P := hQsub (by simpa [p, hi] using hptsQ i hi)
            rw [hP] at hpiP; exact hpiP j)
          ⟨j, hjJ, by simpa [p, hjJ] using hpts_lt j hjJ⟩
      rw [hgj]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hcard) hneg
  obtain ⟨j, hjJ, hQsubF⟩ := hex
  obtain ⟨p₀, hp₀P, hgp₀⟩ := (Finset.mem_filter.mp hjJ).2
  set Fj : Set E := {x ∈ P | g j x = 0}
  have hFj_ne : Fj.Nonempty := hQne.mono hQsubF
  have hdim_lt : Convex.affineDim Fj < Convex.affineDim P := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan,
      Convex.affineDim_eq_finrank_direction_affineSpan]
    exact (g j).toAffineMap.finrank_direction_inter_zero_lt hFj_ne ⟨p₀, hp₀P, hgp₀.ne⟩
  have hdim_le : Convex.affineDim Q ≤ Convex.affineDim Fj := Convex.affineDim_mono hQsubF
  have hdim_eq : Convex.affineDim Q = Convex.affineDim Fj := by omega
  have hspan_eq : affineSpan ℝ Q = affineSpan ℝ Fj := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      (hQne.mono (subset_affineSpan ℝ Q)) (affineSpan_mono ℝ hQsubF)
    refine Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_mono ℝ hQsubF)) ?_
    rwa [← Convex.affineDim_eq_finrank_direction_affineSpan,
      ← Convex.affineDim_eq_finrank_direction_affineSpan]
  obtain ⟨z, hzintQ⟩ := hQne.intrinsicInterior hQconv
  have hzintFj := TauCeti.intrinsicInterior_mono_of_affineSpan_eq hQsubF hspan_eq hzintQ
  have hQ_exp : IsExposed ℝ Fj Q := by
    rw [← Set.inter_eq_left.mpr hQsubF]
    exact (Convex.isFace_iff.mp hFace).inter_of_subset (fun _ hx ↦ hx.1)
  exact ⟨j, ⟨p₀, hp₀P, hgp₀⟩,
    IsExposed.eq_of_mem_intrinsicInterior hQ_exp (intrinsicInterior_subset hzintQ) hzintFj⟩

/-- Every convex polyhedron in a finite-dimensional real normed space has finitely many facets. -/
theorem finite_setOf_isFacet_of_isConvexPolyhedron {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    {Q : Set E | Convex.IsFacet P Q}.Finite := by
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  refine (Set.finite_range fun j : Fin n ↦ {x ∈ P | g j x = 0}).subset fun Q hQ ↦ ?_
  obtain ⟨j, -, rfl⟩ := exists_active_row_eq_of_isFacet g hPeq hQ
  exact ⟨j, rfl⟩

/-- A polyhedron presented by a finite family `g : κ → (E →ᴬ[ℝ] ℝ)` of affine inequalities has at
most `Nat.card κ` facets. -/
theorem polyhedronFacetCount_setOf_forall_le {κ : Type*} [Finite κ] (g : κ → (E →ᴬ[ℝ] ℝ)) :
    polyhedronFacetCount {x : E | ∀ j, g j x ≤ 0} ≤ Nat.card κ := by
  let _ := Fintype.ofFinite κ
  set P : Set E := {x : E | ∀ j, g j x ≤ 0}
  have hsub : {Q : Set E | Convex.IsFacet P Q} ⊆
      (fun j : κ ↦ {x ∈ P | g j x = 0}) '' (Set.univ : Set κ) := by
    intro Q hQ
    obtain ⟨j, -, rfl⟩ := exists_active_row_eq_of_isFacet g rfl hQ
    exact ⟨j, mem_univ j, rfl⟩
  calc polyhedronFacetCount P
      ≤ ((fun j : κ ↦ {x ∈ P | g j x = 0}) '' (Set.univ : Set κ)).ncard :=
        ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set κ).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card κ := by simp

/-- `Fintype` form of `polyhedronFacetCount_setOf_forall_le`. -/
theorem polyhedronFacetCount_setOf_forall_le_card {κ : Type*} [Fintype κ] (g : κ → (E →ᴬ[ℝ] ℝ)) :
    polyhedronFacetCount {x : E | ∀ j, g j x ≤ 0} ≤ Fintype.card κ := by
  simpa [Nat.card_eq_fintype_card] using polyhedronFacetCount_setOf_forall_le g

/-- A matrix half-space polyhedron `A.halfspacePolyhedron b` (`m × n`) has at most `Fintype.card m`
facets. -/
theorem polyhedronFacetCount_halfspacePolyhedron_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    polyhedronFacetCount (A.halfspacePolyhedron b) ≤ Fintype.card m := by
  let g : m → ((n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    (∑ j : n, A i j • ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (n → ℝ) (b i)
  have heq : A.halfspacePolyhedron b = {x : n → ℝ | ∀ i : m, g i x ≤ 0} := by
    ext x
    simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, g, Matrix.mulVec, dotProduct]
  rw [heq]
  exact polyhedronFacetCount_setOf_forall_le_card g

private lemma affineSubspace_eq_setOf_forall_eq_zero (S : AffineSubspace ℝ E)
    (hSne : (S : Set E).Nonempty) :
    ∃ (t : ℕ) (h : Fin t → (E →ᴬ[ℝ] ℝ)),
      (S : Set E) = {x : E | ∀ s : Fin t, h s x = 0} := by
  classical
  obtain ⟨p₀, hp₀⟩ := hSne
  let W : Submodule ℝ E := S.direction
  let bQ := Module.finBasis ℝ (E ⧸ W)
  let t := Module.finrank ℝ (E ⧸ W)
  let φ : Fin t → (E →L[ℝ] ℝ) := fun s ↦ ((bQ.coord s).comp W.mkQ).toContinuousLinearMap
  let h : Fin t → (E →ᴬ[ℝ] ℝ) := fun s ↦
    (φ s).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (φ s p₀)
  refine ⟨t, h, ?_⟩
  ext x
  have hmem : x ∈ (S : Set E) ↔ x - p₀ ∈ W := by
    rw [← vsub_eq_sub]
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ x).symm
  rw [hmem, ← Submodule.Quotient.mk_eq_zero]
  have heval (s : Fin t) : h s x = bQ.coord s (W.mkQ (x - p₀)) := by
    change φ s x - φ s p₀ = bQ.coord s (W.mkQ (x - p₀))
    simp [φ, sub_eq_add_neg]
  simp only [mem_ofPred_eq, heval]
  exact ⟨fun hzero s ↦ by rw [show W.mkQ (x - p₀) = 0 from hzero, map_zero],
    fun hcoords ↦ bQ.ext_elem fun s ↦ by simpa using hcoords s⟩

/-- **Intrinsic irredundant H-representation**: every nonempty convex polyhedron `P` in a
finite-dimensional real normed space is cut out inside `affineSpan ℝ P` by `m =
polyhedronFacetCount P` continuous affine inequalities `g : Fin m → (E →ᴬ[ℝ] ℝ)` that are strictly
negative at an intrinsic-interior point, individually active at witness points, and in bijection
with the facets of `P`. -/
theorem exists_intrinsic_irredundant_of_isConvexPolyhedron {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ g : Fin (polyhedronFacetCount P) → (E →ᴬ[ℝ] ℝ),
      P = {x ∈ (affineSpan ℝ P : Set E) | ∀ i, g i x ≤ 0} ∧
      (∃ x₀ ∈ P, ∀ i, g i x₀ < 0) ∧
      (∀ i, ∃ p ∈ P, g i p = 0 ∧ ∀ j ≠ i, g j p < 0) ∧
      (∀ Q : Set E, Convex.IsFacet P Q ↔ ∃ i, Q = {x ∈ P | g i x = 0}) := by
  classical
  obtain ⟨r, g₀, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let A := affineSpan ℝ P
  let Jall : Finset (Fin r) := Finset.univ.filter fun j ↦ ∃ p ∈ P, g₀ j p < 0
  have hP_Jall : P = {x ∈ (A : Set E) | ∀ j ∈ Jall, g₀ j x ≤ 0} := by
    refine Subset.antisymm (fun x hx ↦ ⟨subset_affineSpan ℝ P hx, fun j _ ↦ (hPeq ▸ hx) j⟩) ?_
    rintro x ⟨hxA, hxJ⟩
    rw [hPeq]; intro j
    by_cases hj : j ∈ Jall
    · exact hxJ j hj
    · have hzero : Set.EqOn (g₀ j).toAffineMap (0 : E →ᵃ[ℝ] ℝ) P := fun p hp ↦ by
        have hle : g₀ j p ≤ 0 := (hPeq ▸ hp) j
        refine le_antisymm hle ?_
        by_contra hlt
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, lt_of_not_ge hlt⟩)
      exact le_of_eq (AffineMap.eqOn_affineSpan hzero hxA)
  let valid := Jall.powerset.filter fun K : Finset (Fin r) ↦
    P = {x ∈ (A : Set E) | ∀ j ∈ K, g₀ j x ≤ 0}
  obtain ⟨J₀, hJ₀valid, hJ₀min⟩ := Finset.exists_min_image valid Finset.card
    ⟨Jall, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hP_Jall⟩⟩
  have hJ₀sub : J₀ ⊆ Jall := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₀valid).1
  have hPJ₀ : P = {x ∈ (A : Set E) | ∀ j ∈ J₀, g₀ j x ≤ 0} := (Finset.mem_filter.mp hJ₀valid).2
  obtain ⟨x₀, hx₀int⟩ := hne.intrinsicInterior hP.convex
  have hx₀P : x₀ ∈ P := intrinsicInterior_subset hx₀int
  have hPeq_aff : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g₀ j x ≤ 0} := by
    ext x
    exact ⟨fun hx ↦ ⟨subset_affineSpan ℝ P hx, by rwa [hPeq] at hx⟩,
      fun hx ↦ by rw [hPeq]; exact hx.2⟩
  have hx₀_lt_all : ∀ j ∈ Jall, g₀ j x₀ < 0 := fun j hj ↦
    ((TauCeti.mem_intrinsicInterior_iff_forall_lt g₀ hPeq_aff).mp hx₀int).2 j
      (Finset.mem_filter.mp hj).2
  let e : Fin J₀.card ≃ J₀ := J₀.equivFin.symm
  let g₁ : Fin J₀.card → (E →ᴬ[ℝ] ℝ) := fun i ↦ g₀ (e i).val
  have hx₀_lt : ∀ i : Fin J₀.card, g₁ i x₀ < 0 := fun i ↦
    hx₀_lt_all (e i).val (hJ₀sub (e i).property)
  have hP_g₁ : P = {x ∈ (A : Set E) | ∀ i : Fin J₀.card, g₁ i x ≤ 0} := by
    rw [hPJ₀]; ext x
    exact and_congr_right fun _ ↦
      ⟨fun h i ↦ h (e i).val (e i).property, fun h j hj ↦ by simpa [g₁] using h (e.symm ⟨j, hj⟩)⟩
  have hex_wit : ∀ i : Fin J₀.card, ∃ p ∈ P, g₁ i p = 0 ∧ ∀ j ≠ i, g₁ j p < 0 := by
    intro i
    have hex_viol : ∃ z ∈ (A : Set E), (∀ j ≠ i, g₁ j z ≤ 0) ∧ 0 < g₁ i z := by
      by_contra hno; push Not at hno
      have hJe_valid : J₀.erase (e i).val ∈ valid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.erase_subset _ _).trans hJ₀sub), Subset.antisymm
            (fun x hx ↦ ⟨(hPJ₀ ▸ hx).1, fun j hj ↦ (hPJ₀ ▸ hx).2 j (Finset.mem_of_mem_erase hj)⟩)
            fun x ⟨hxA, hxE⟩ ↦ ?_⟩
        rw [hPJ₀]; refine ⟨hxA, fun j hj ↦ ?_⟩
        by_cases hje : j = (e i).val
        · subst hje
          exact hno x hxA fun k hki ↦ hxE (e k).val
            (Finset.mem_erase.mpr ⟨fun h ↦ hki (e.injective (Subtype.ext h)), (e k).property⟩)
        · exact hxE j (Finset.mem_erase.mpr ⟨hje, hj⟩)
      have hle := hJ₀min (J₀.erase (e i).val) hJe_valid
      have hlt := Finset.card_erase_lt_of_mem (e i).property
      omega
    obtain ⟨z, hzA, hzle, hzgt⟩ := hex_viol
    have hden : 0 < g₁ i z - g₁ i x₀ := by linarith [hx₀_lt i]
    let t : ℝ := (-g₁ i x₀) / (g₁ i z - g₁ i x₀)
    have ht0 : 0 < t := div_pos (by linarith [hx₀_lt i]) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    let p : E := AffineMap.lineMap x₀ z t
    have hpA : p ∈ (A : Set E) := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hx₀P) hzA
    have hgp (k : Fin J₀.card) : g₁ k p = (1 - t) * g₁ k x₀ + t * g₁ k z := by
      have hp_sub : p -ᵥ x₀ = t • (z -ᵥ x₀) := by
        simp only [p, AffineMap.lineMap_apply_module, vsub_eq_sub, sub_smul, one_smul, smul_sub]
        abel
      have h1 := (g₁ k).contLinear_apply_vsub p x₀
      have h2 := (g₁ k).contLinear_apply_vsub z x₀
      rw [hp_sub, map_smul, h2] at h1
      simp only [vsub_eq_sub, smul_eq_mul] at h1
      linarith
    have hgip : g₁ i p = 0 := by
      rw [hgp i]; dsimp [t]; field_simp; ring
    have hgjp : ∀ j ≠ i, g₁ j p < 0 := fun j hji ↦ by
      rw [hgp j]
      have h1 : (1 - t) * g₁ j x₀ < 0 := mul_neg_of_pos_of_neg (by linarith) (hx₀_lt j)
      have h2 : t * g₁ j z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hzle j hji)
      linarith
    have hpP : p ∈ P := by
      rw [hP_g₁]; refine ⟨hpA, fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki; exact hgip.le
      · exact (hgjp k hki).le
    exact ⟨p, hpP, hgip, hgjp⟩
  obtain ⟨t, hAeq_fn, hAeq⟩ :=
    affineSubspace_eq_setOf_forall_eq_zero A (hne.mono (subset_affineSpan ℝ P))
  let gFull : Fin J₀.card ⊕ (Fin t ⊕ Fin t) → (E →ᴬ[ℝ] ℝ) :=
    Sum.elim g₁ (Sum.elim hAeq_fn (fun s ↦ -hAeq_fn s))
  have hP_full : P = {x : E | ∀ k, gFull k x ≤ 0} := by
    rw [hP_g₁, hAeq]; ext x
    simp only [mem_ofPred_eq, Sum.forall, gFull, Sum.elim_inl, Sum.elim_inr,
      ContinuousAffineMap.neg_apply, neg_nonpos]
    exact ⟨fun ⟨hA, hg⟩ ↦ ⟨hg, fun s ↦ (hA s).le, fun s ↦ (hA s).ge⟩,
      fun ⟨hg, hle, hge⟩ ↦ ⟨fun s ↦ le_antisymm (hle s) (hge s), hg⟩⟩
  have hisFacet_i : ∀ i : Fin J₀.card, Convex.IsFacet P {x ∈ P | g₁ i x = 0} := by
    intro i
    set Fi : Set E := {x ∈ P | g₁ i x = 0}
    obtain ⟨p, hpP, hgip, hgjp⟩ := hex_wit i
    have hpFi : p ∈ Fi := ⟨hpP, hgip⟩
    have hface : Convex.IsFace P Fi := isFace_active_zero (g₁ i) fun y hy ↦ (hP_g₁ ▸ hy).2 i
    have hneP : Fi ≠ P := fun heq ↦ (hx₀_lt i).ne (heq ▸ hx₀P).2
    refine Convex.isFacet_iff.mpr ⟨hface, ⟨p, hpFi⟩, hneP, ?_⟩
    let φ : A.direction →ₗ[ℝ] ℝ := (g₁ i).contLinear.toLinearMap.comp A.direction.subtype
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hv : x₀ -ᵥ p ∈ A.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hx₀P) (subset_affineSpan ℝ P hpP)
      have hval := LinearMap.congr_fun h0 ⟨x₀ -ᵥ p, hv⟩
      simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype,
        ContinuousLinearMap.coe_coe, LinearMap.zero_apply] at hval
      have hdiff := (g₁ i).contLinear_apply_vsub x₀ p
      simp only [vsub_eq_sub] at hval hdiff
      rw [hval, hgip, sub_zero] at hdiff
      exact (hx₀_lt i).ne hdiff.symm
    have hdir_eq : (affineSpan ℝ Fi).direction = φ.ker.map A.direction.subtype := by
      refine le_antisymm ?_ ?_
      · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        have hvA : y₁ -ᵥ y₂ ∈ A.direction := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ P hy₁.1) (subset_affineSpan ℝ P hy₂.1)
        refine ⟨⟨y₁ -ᵥ y₂, hvA⟩, ?_, rfl⟩
        change (g₁ i).contLinear (y₁ -ᵥ y₂) = 0
        rw [(g₁ i).contLinear_apply_vsub, hy₁.2, hy₂.2, vsub_self]
      · rintro _ ⟨⟨v, hvA⟩, hvker, rfl⟩
        have hgv : (g₁ i).contLinear v = 0 := by simpa [φ] using hvker
        have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ Finset.univ.erase i, g₁ j (s • v + p) < 0 :=
          (Filter.eventually_all_finset (Finset.univ.erase i)).mpr fun j hj ↦ by
            have hcont : Continuous (fun s : ℝ ↦ g₁ j (s • v + p)) :=
              (g₁ j).continuous.comp ((continuous_id.smul continuous_const).add continuous_const)
            have h0 : g₁ j ((0 : ℝ) • v + p) < 0 := by
              simpa using hgjp j (Finset.ne_of_mem_erase hj)
            exact (hcont.continuousAt (x := 0)).eventually_lt continuousAt_const h0
        obtain ⟨s, hs_pos, hs_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
          (hev.filter_mono nhdsWithin_le_nhds)).exists
        have hsp_A : s • v + p ∈ (A : Set E) := by
          rw [← vadd_eq_add]
          exact AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem s hvA)
            (subset_affineSpan ℝ P hpP)
        have hsp_gi : g₁ i (s • v + p) = 0 := by
          have hm := (g₁ i).contLinear_apply_vsub (s • v + p) p
          simp only [vsub_eq_sub, add_sub_cancel_right, map_smul, hgv, smul_zero, hgip] at hm
          linarith
        have hsp_Fi : s • v + p ∈ Fi := by
          refine ⟨hP_g₁ ▸ ⟨hsp_A, fun j ↦ ?_⟩, hsp_gi⟩
          by_cases hji : j = i
          · subst hji; exact hsp_gi.le
          · exact (hs_lt j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le
        have hmem : (s • v + p) -ᵥ p ∈ (affineSpan ℝ Fi).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Fi hsp_Fi)
            (subset_affineSpan ℝ Fi hpFi)
        simp only [vsub_eq_sub, add_sub_cancel_right] at hmem
        simpa [inv_smul_smul₀ (mem_Ioi.mp hs_pos).ne'] using
          (affineSpan ℝ Fi).direction.smul_mem s⁻¹ hmem
    rw [Convex.affineDim_eq_finrank_direction_affineSpan,
      Convex.affineDim_eq_finrank_direction_affineSpan, hdir_eq,
      Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
  have hfacet_iff :
      ∀ Q : Set E, Convex.IsFacet P Q ↔ ∃ i : Fin J₀.card, Q = {x ∈ P | g₁ i x = 0} := by
    intro Q
    refine ⟨fun hQ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hisFacet_i i⟩
    obtain ⟨k, ⟨p, hpP, hgk⟩, hQeq⟩ := exists_active_row_eq_of_isFacet gFull hP_full hQ
    rcases k with i | (s | s)
    · exact ⟨i, by simpa [gFull] using hQeq⟩
    · have hpA : p ∈ (A : Set E) := subset_affineSpan ℝ P hpP
      rw [hAeq] at hpA; simp [gFull, hpA s] at hgk
    · have hpA : p ∈ (A : Set E) := subset_affineSpan ℝ P hpP
      rw [hAeq] at hpA; simp [gFull, hpA s] at hgk
  have hinj : Function.Injective (fun i : Fin J₀.card ↦ ({x ∈ P | g₁ i x = 0} : Set E)) := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨p, hpP, hgip, hgjp⟩ := hex_wit i
    have hpj : p ∈ {x ∈ P | g₁ j x = 0} := by
      change p ∈ (fun k : Fin J₀.card ↦ ({x ∈ P | g₁ k x = 0} : Set E)) j
      rw [← hij]
      exact ⟨hpP, hgip⟩
    exact (hgjp j (Ne.symm hne_ij)).ne hpj.2
  have hset_eq : {Q : Set E | Convex.IsFacet P Q} =
      Set.range (fun i : Fin J₀.card ↦ {x ∈ P | g₁ i x = 0}) := by
    ext Q
    rw [mem_ofPred_eq, hfacet_iff, mem_range]
    exact exists_congr fun _ ↦ eq_comm
  have hcard_eq : polyhedronFacetCount P = J₀.card := by
    rw [polyhedronFacetCount_def, hset_eq, Set.ncard_range_of_injective hinj, Nat.card_fin]
  let castIdx : Fin (polyhedronFacetCount P) ≃ Fin J₀.card := finCongr hcard_eq
  refine ⟨fun i ↦ g₁ (castIdx i), ?_, ⟨x₀, hx₀P, fun i ↦ hx₀_lt (castIdx i)⟩,
    fun i ↦ ?_, fun Q ↦ ?_⟩
  · ext x
    have hxP := Set.ext_iff.mp hP_g₁ x
    rw [hxP]
    simp only [mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h i ↦ h (castIdx i), fun h j ↦ by simpa using h (castIdx.symm j)⟩
  · obtain ⟨p, hpP, hgi, hgj⟩ := hex_wit (castIdx i)
    exact ⟨p, hpP, hgi, fun j hji ↦ hgj (castIdx j) (castIdx.injective.ne hji)⟩
  · rw [hfacet_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨castIdx.symm j, by simpa using hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨castIdx i, hi⟩⟩

/-- Pulling back a convex polyhedron `P` along any continuous affine map `A : E →ᴬ[ℝ] F` never
increases its number of facets. -/
theorem polyhedronFacetCount_preimage_le {P : Set F} (hP : TauCeti.IsConvexPolyhedron P)
    (A : E →ᴬ[ℝ] F) :
    polyhedronFacetCount (A ⁻¹' P) ≤ polyhedronFacetCount P := by
  rcases (A ⁻¹' P).eq_empty_or_nonempty with hemp | hne_pre
  · rw [hemp, polyhedronFacetCount_empty]; exact Nat.zero_le _
  · have hneP : P.Nonempty := (hne_pre.image A).mono (image_preimage_subset A P)
    obtain ⟨g, hPeq, -, -, -⟩ := exists_intrinsic_irredundant_of_isConvexPolyhedron hP hneP
    obtain ⟨t, hSeq_fn, hSeq⟩ := affineSubspace_eq_setOf_forall_eq_zero (affineSpan ℝ P)
      (hneP.mono (subset_affineSpan ℝ P))
    let gPre : Fin (polyhedronFacetCount P) ⊕ (Fin t ⊕ Fin t) → (E →ᴬ[ℝ] ℝ) :=
      Sum.elim (fun i ↦ (g i).comp A)
        (Sum.elim (fun s ↦ (hSeq_fn s).comp A) (fun s ↦ -((hSeq_fn s).comp A)))
    have hPre_eq : A ⁻¹' P = {x : E | ∀ k, gPre k x ≤ 0} := by
      ext x
      have hxP := Set.ext_iff.mp hPeq (A x)
      simp only [mem_preimage, hxP, mem_ofPred_eq]
      rw [hSeq, mem_ofPred_eq]
      simp only [Sum.forall, gPre, Sum.elim_inl, Sum.elim_inr, ContinuousAffineMap.comp_apply,
        ContinuousAffineMap.neg_apply, neg_nonpos]
      exact ⟨fun ⟨hS, hg⟩ ↦ ⟨hg, fun s ↦ (hS s).le, fun s ↦ (hS s).ge⟩,
        fun ⟨hg, hle, hge⟩ ↦ ⟨fun s ↦ le_antisymm (hle s) (hge s), hg⟩⟩
    have hsub : {Q : Set E | Convex.IsFacet (A ⁻¹' P) Q} ⊆
        (fun i : Fin (polyhedronFacetCount P) ↦ {x ∈ A ⁻¹' P | g i (A x) = 0}) '' Set.univ := by
      intro Q hQ
      obtain ⟨k, ⟨p, hpPre, hgk⟩, hQeq⟩ := exists_active_row_eq_of_isFacet gPre hPre_eq hQ
      rcases k with i | (s | s)
      · exact ⟨i, mem_univ i, by simpa [gPre] using hQeq.symm⟩
      · have hpA : A p ∈ (affineSpan ℝ P : Set F) := subset_affineSpan ℝ P hpPre
        rw [hSeq] at hpA; simp [gPre, hpA s] at hgk
      · have hpA : A p ∈ (affineSpan ℝ P : Set F) := subset_affineSpan ℝ P hpPre
        rw [hSeq] at hpA; simp [gPre, hpA s] at hgk
    calc polyhedronFacetCount (A ⁻¹' P)
        ≤ ((fun i : Fin (polyhedronFacetCount P) ↦
            {x ∈ A ⁻¹' P | g i (A x) = 0}) '' Set.univ).ncard :=
          ncard_le_ncard hsub (Set.finite_univ.image _)
      _ ≤ (Set.univ : Set (Fin (polyhedronFacetCount P))).ncard :=
          Set.ncard_image_le Set.finite_univ
      _ = polyhedronFacetCount P := by simp

/-- Continuous linear equivalences preserve `polyhedronFacetCount` on convex polyhedra. -/
theorem polyhedronFacetCount_preimage_continuousLinearEquiv {P : Set F}
    (hP : TauCeti.IsConvexPolyhedron P) (e : E ≃L[ℝ] F) :
    polyhedronFacetCount (e ⁻¹' P) = polyhedronFacetCount P := by
  have h1 := polyhedronFacetCount_preimage_le hP e.toContinuousLinearMap.toContinuousAffineMap
  have h2 := polyhedronFacetCount_preimage_le
    (hP.preimage e.toContinuousLinearMap.toContinuousAffineMap)
    e.symm.toContinuousLinearMap.toContinuousAffineMap
  have hinv : (⇑e.symm) ⁻¹' (⇑e ⁻¹' P) = P := by ext y; simp
  change polyhedronFacetCount (⇑e ⁻¹' P) ≤ polyhedronFacetCount P at h1
  change polyhedronFacetCount (⇑e.symm ⁻¹' (⇑e ⁻¹' P)) ≤ polyhedronFacetCount (⇑e ⁻¹' P) at h2
  rw [hinv] at h2
  exact le_antisymm h1 h2

end NormedPolyhedronFacets

end Optimization.IntegerProgramming
