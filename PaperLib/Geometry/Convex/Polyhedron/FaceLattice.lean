/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralBanach.Polytope

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Face Lattices, Active-Row Loci, and Codimension Interpolation for Convex Polyhedra

This module develops the face-lattice and graded codimension theory of general (possibly
unbounded, lower-dimensional, or lineality-containing) convex polyhedra
`TauCeti.IsConvexPolyhedron P` in real normed spaces, built on `Convex.IsFace`, `Convex.affineDim`,
`Convex.IsKFace`, `Convex.IsFacet`, `Convex.minimalFace`,
`TauCeti.mem_intrinsicInterior_iff_forall_lt`, and `TauCeti.intrinsicFrontier_eq_iUnion_active`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Convex.polyhedronActiveLocus`: active-row locus `{x | (∀ i, g i x ≤ 0) ∧ ∀ i ∈ J, g i x = 0}`
  associated to a family `g : ι → (E →ᴬ[ℝ] ℝ)` and an active index subset `J : Set ι`.

## Main results

- `Convex.isConvexPolyhedron_polyhedronActiveLocus`,
  `Convex.exists_mem_forall_lt_of_not_forall_eq_zero`: polyhedrality of finite-family active-row
  loci and existence of strict-inactive barycenters on convex subsets.
- `Convex.isFace_polyhedronActiveLocus`, `Convex.eq_polyhedronActiveLocus_of_isFace`,
  `Convex.isFace_iff_eq_empty_or_exists_polyhedronActiveLocus`,
  `TauCeti.IsConvexPolyhedron.isFace_iff_convex_and_isExtreme`,
  `TauCeti.IsConvexPolyhedron.isFace_iff_isExtreme`, `TauCeti.IsConvexPolyhedron.of_isFace`,
  `TauCeti.IsConvexPolyhedron.isFace_trans`, `TauCeti.IsConvexPolyhedron.isFace_sInter`,
  `TauCeti.IsConvexPolyhedron.isFace_biInter`, `TauCeti.IsConvexPolyhedron.finite_faces`,
  `TauCeti.IsConvexPolyhedron.inter_affineSpan_eq_of_isFace`: exposed, extreme, and active-row
  characterizations of polyhedral faces, polyhedrality, finiteness, and affine-span cutting.
- `TauCeti.IsConvexPolyhedron.isFace_minimalFace`, `Convex.minimalFace_eq_polyhedronActiveLocus`,
  `Convex.coe_affineSpan_minimalFace_eq`,
  `TauCeti.IsConvexPolyhedron.mem_intrinsicInterior_minimalFace`,
  `TauCeti.IsConvexPolyhedron.eq_minimalFace_iff_mem_intrinsicInterior`: minimal faces, active
  affine-hull formula, and relative-interior characterization.
- `TauCeti.IsConvexPolyhedron.affineDim_lt_of_isFace_ne`,
  `TauCeti.IsConvexPolyhedron.exists_isFacet_superset`,
  `TauCeti.IsConvexPolyhedron.eq_sInter_facets_of_isFace`,
  `TauCeti.IsConvexPolyhedron.exists_two_facets_of_codim_ge_two`,
  `TauCeti.IsConvexPolyhedron.exists_isFace_between_affineDim_succ`,
  `TauCeti.IsConvexPolyhedron.exists_isKFace_succ_of_isKFace`: facet containment, facet-intersection
  representation, and graded codimension interpolation in finite dimensions.
- `Convex.isConvexPolyhedron_nonnegQuadrant_fin_two`, `Convex.not_isCompact_nonnegQuadrant_fin_two`,
  `Convex.affineDim_nonnegQuadrant_fin_two`, `Convex.minimalFace_nonnegQuadrant_fin_two_zero`,
  `Convex.exists_two_facets_inter_eq_minimalFace_nonnegQuadrant_fin_two`,
  `Convex.ncard_faces_nonnegQuadrant_fin_two`: unbounded quadrant witness on `Fin 2 → ℝ`.

## References

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley-Interscience Series in Discrete
  Mathematics, John Wiley & Sons, Chichester, 1986, Ch. 8 and Ch. 12, ISBN 978-0-471-90854-8.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer-Verlag,
  New York, 1995, Ch. 2, doi:10.1007/978-1-4613-8431-1.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics 221, Springer-Verlag,
  New York, 2003, Ch. 2–3, doi:10.1007/978-1-4613-0019-9.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, Princeton University
  Press, 1970, §18–§19, doi:10.1515/9781400873173.
* Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*, arXiv:2302.09139 (2023)
  (source licensed under CC BY 4.0).

## Tags

convex polyhedron, face lattice, active-row locus, facet, minimal face, codimension
-/

public section

open Set Filter Topology

/-! ### Active-row loci and strict-inactive barycenters -/

namespace Convex

section ActiveLocus

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The **active-row locus** associated to a family of continuous affine functionals
`g : ι → (E →ᴬ[ℝ] ℝ)` and an active index subset `J : Set ι`: the set of points satisfying
`g i x ≤ 0` for all `i` and `g i x = 0` for all `i ∈ J`. -/
@[expose]
def polyhedronActiveLocus (g : ι → (E →ᴬ[ℝ] ℝ)) (J : Set ι) : Set E :=
  {x | (∀ i, g i x ≤ 0) ∧ ∀ i ∈ J, g i x = 0}

/-- Definitional expansion of `polyhedronActiveLocus`. -/
theorem polyhedronActiveLocus_def (g : ι → (E →ᴬ[ℝ] ℝ)) (J : Set ι) :
    polyhedronActiveLocus g J = {x | (∀ i, g i x ≤ 0) ∧ ∀ i ∈ J, g i x = 0} := rfl

/-- Membership criterion for `polyhedronActiveLocus`. -/
@[simp, grind =]
theorem mem_polyhedronActiveLocus_iff {g : ι → (E →ᴬ[ℝ] ℝ)} {J : Set ι} {x : E} :
    x ∈ polyhedronActiveLocus g J ↔ (∀ i, g i x ≤ 0) ∧ ∀ i ∈ J, g i x = 0 := Iff.rfl

/-- The active-row locus for the empty index set is the full polyhedron `{x | ∀ i, g i x ≤ 0}`. -/
@[simp]
theorem polyhedronActiveLocus_empty (g : ι → (E →ᴬ[ℝ] ℝ)) :
    polyhedronActiveLocus g ∅ = {x | ∀ i, g i x ≤ 0} := by ext x; simp

/-- Every active-row locus of `g` is contained in `{x | ∀ i, g i x ≤ 0}`. -/
theorem polyhedronActiveLocus_subset (g : ι → (E →ᴬ[ℝ] ℝ)) (J : Set ι) :
    polyhedronActiveLocus g J ⊆ {x | ∀ i, g i x ≤ 0} := fun _ hx ↦ hx.1

/-- Enlarging the active index set shrinks the active-row locus. -/
theorem polyhedronActiveLocus_antitone (g : ι → (E →ᴬ[ℝ] ℝ)) :
    Antitone (polyhedronActiveLocus g) := fun _ _ hsub _ hx ↦ ⟨hx.1, fun i hi ↦ hx.2 i (hsub hi)⟩

/-- Every active-row locus `polyhedronActiveLocus g J` is convex. -/
theorem convex_polyhedronActiveLocus (g : ι → (E →ᴬ[ℝ] ℝ)) (J : Set ι) :
    Convex ℝ (polyhedronActiveLocus g J) := by
  rw [show polyhedronActiveLocus g J =
      (⋂ i, {x | g i x ≤ 0}) ∩ ⋂ i ∈ J, {x | g i x = 0} from by ext; simp]
  exact (convex_iInter fun i ↦ (convex_Iic 0).affine_preimage (g i).toAffineMap).inter
    (convex_iInter₂ fun i _ ↦ (convex_singleton 0).affine_preimage (g i).toAffineMap)

/-- Every active-row locus `polyhedronActiveLocus g J` is closed. -/
theorem isClosed_polyhedronActiveLocus (g : ι → (E →ᴬ[ℝ] ℝ)) (J : Set ι) :
    IsClosed (polyhedronActiveLocus g J) := by
  rw [show polyhedronActiveLocus g J =
      (⋂ i, {x | g i x ≤ 0}) ∩ ⋂ i ∈ J, {x | g i x = 0} from by ext; simp]
  exact (isClosed_iInter fun i ↦ isClosed_le (g i).continuous continuous_const).inter
    (isClosed_biInter fun i _ ↦ isClosed_eq (g i).continuous continuous_const)

/-- For a finite index type `ι`, every active-row locus `polyhedronActiveLocus g J` is a convex
polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_polyhedronActiveLocus [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) (J : Set ι) :
    TauCeti.IsConvexPolyhedron (polyhedronActiveLocus g J) := by
  have : Finite J := J.toFinite
  let negRow : J → (E →ᴬ[ℝ] ℝ) := fun j ↦
    { toAffineMap := -(g j.val).toAffineMap, cont := (g j.val).continuous.neg }
  have heq : polyhedronActiveLocus g J = {x : E | ∀ k : ι ⊕ J, Sum.elim g negRow k x ≤ 0} := by
    ext x
    simp only [mem_polyhedronActiveLocus_iff, mem_ofPred_eq, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, Subtype.forall]
    refine and_congr_right fun hle ↦ forall₂_congr fun i _ ↦ ?_
    change g i x = 0 ↔ -(g i x) ≤ 0
    exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (hle i) (by linarith)⟩
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim g negRow)

private lemma continuousAffineMap_apply_eq_linear_add (f : E →ᴬ[ℝ] ℝ) (z : E) :
    f z = f.toAffineMap.linear z + f 0 := by
  have hlin := f.toAffineMap.linear_apply_vsub z 0
  simp only [vsub_eq_sub, sub_zero] at hlin
  change f.toAffineMap.linear z = f z - f 0 at hlin
  linarith

private lemma exists_pos_forall_lt_add_smul [ContinuousAdd E] [ContinuousSMul ℝ E]
    (g : ι → (E →ᴬ[ℝ] ℝ)) (B : Finset ι) {y v : E} (hy : ∀ j ∈ B, g j y < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ j ∈ B, g j (y + t • v) < 0 := by
  have hcont : Continuous (fun t : ℝ ↦ y + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ B, g j (y + t • v) < 0 :=
    (Filter.eventually_all_finset B).mpr fun j hj ↦
      (((g j).continuous.comp hcont).continuousAt (x := (0 : ℝ))).eventually_lt
        continuousAt_const (by simpa using hy j hj)
  exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists

/-- **Strict interiority of inactive constraints on convex subsets**: for a finite family
`g : ι → (E →ᴬ[ℝ] ℝ)` and a nonempty convex set `Q ⊆ {x | ∀ i, g i x ≤ 0}`, there exists a point
`q₀ ∈ Q` at which every constraint not vanishing identically on `Q` is strictly negative. -/
theorem exists_mem_forall_lt_of_not_forall_eq_zero [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {Q : Set E} (hQconv : Convex ℝ Q) (hQne : Q.Nonempty) (hQle : Q ⊆ {x | ∀ i, g i x ≤ 0}) :
    ∃ q₀ ∈ Q, ∀ i ∉ {j | ∀ x ∈ Q, g j x = 0}, g i q₀ < 0 := by
  classical
  cases nonempty_fintype ι
  let B : Finset ι := Finset.univ.filter (fun i ↦ ¬ ∀ x ∈ Q, g i x = 0)
  rcases B.eq_empty_or_nonempty with hBempty | hBne
  · obtain ⟨q₀, hq₀⟩ := hQne
    refine ⟨q₀, hq₀, fun i hi ↦ False.elim ?_⟩
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hBempty] at hiB; exact Finset.notMem_empty i hiB
  · -- Step 1: Pick a witness `pts j ∈ Q` with `g j (pts j) < 0` for each non-vanishing row `j ∈ B`.
    have hB_lt : ∀ j ∈ B, ∃ p ∈ Q, g j p < 0 := fun j hj ↦ by
      have hnot : ¬ ∀ x ∈ Q, g j x = 0 := (Finset.mem_filter.mp hj).2
      push Not at hnot; obtain ⟨p, hpQ, hne⟩ := hnot
      exact ⟨p, hpQ, lt_of_le_of_ne (hQle hpQ j) hne⟩
    choose pts hptsQ hpts_lt using hB_lt
    -- Step 2: Average the witnesses in `Q` and evaluate each inactive row by affineness.
    let p : ι → E := fun j ↦ if hj : j ∈ B then pts j hj else 0
    have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
    have hw_sum : ∑ _ ∈ B, (B.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    refine ⟨∑ j ∈ B, (B.card : ℝ)⁻¹ • p j,
      hQconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw_sum
        (fun j hj ↦ by simpa [p, hj] using hptsQ j hj), fun i hi ↦ ?_⟩
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hval : g i (∑ j ∈ B, (B.card : ℝ)⁻¹ • p j) =
        (B.card : ℝ)⁻¹ * ∑ j ∈ B, g i (p j) := by
      rw [continuousAffineMap_apply_eq_linear_add (g i), map_sum, Finset.mul_sum]
      have hc0 : g i 0 = ∑ _ ∈ B, (B.card : ℝ)⁻¹ * g i 0 := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [hc0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, continuousAffineMap_apply_eq_linear_add (g i) (p j), mul_add]
    rw [hval]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr hcard) ?_
    simpa using Finset.sum_lt_sum (f := fun j ↦ g i (p j)) (g := fun _ ↦ (0 : ℝ))
      (fun j hj ↦ by simpa [p, hj] using hQle (hptsQ j hj) i)
      ⟨i, hiB, by simpa [p, hiB] using hpts_lt i hiB⟩

end ActiveLocus

/-! ### Active-row characterization of faces and minimal faces for presented polyhedra -/

section PresentedFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a polyhedron `P = {x | ∀ i, g i x ≤ 0}` presented by a finite family `g`, every active-row
locus `polyhedronActiveLocus g J` is an exposed face of `P`. -/
theorem isFace_polyhedronActiveLocus {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P : Set E} (hPeq : P = {x | ∀ i, g i x ≤ 0}) (J : Set ι) :
    IsFace P (polyhedronActiveLocus g J) := by
  classical
  cases nonempty_fintype ι
  rw [isFace_iff]
  rintro ⟨x₀, hx₀⟩
  let Jf : Finset ι := Finset.univ.filter (· ∈ J)
  let ℓ : StrongDual ℝ E := ∑ i ∈ Jf, (g i).contLinear
  have hdiff (y x : E) : ℓ y - ℓ x = ∑ i ∈ Jf, (g i y - g i x) := by
    simp only [ℓ, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [vsub_eq_sub] using (g i).contLinear_apply_vsub y x
  refine ⟨ℓ, Subset.antisymm (fun x hx ↦ ⟨by rw [hPeq]; exact hx.1, fun y hy ↦ ?_⟩)
    fun y ⟨hyP, hmax⟩ ↦ ?_⟩
  · have hy_le : ∀ i, g i y ≤ 0 := by rwa [hPeq] at hy
    have hsub_le : ℓ y - ℓ x ≤ 0 := by
      rw [hdiff]
      exact Finset.sum_nonpos fun i hi ↦ by
        rw [hx.2 i (Finset.mem_filter.mp hi).2, sub_zero]
        exact hy_le i
    linarith
  · have hy_le : ∀ i, g i y ≤ 0 := by rwa [hPeq] at hyP
    refine ⟨hy_le, fun i hi ↦ ?_⟩
    have hx₀_le := hmax x₀ (by rw [hPeq]; exact hx₀.1)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Jf, g j y := by
      have h0 : 0 ≤ ℓ y - ℓ x₀ := sub_nonneg.mpr hx₀_le
      rw [hdiff] at h0
      have heq : ∑ j ∈ Jf, (g j y - g j x₀) = ∑ j ∈ Jf, g j y :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hx₀.2 j (Finset.mem_filter.mp hj).2, sub_zero]
      rwa [heq] at h0
    have hsum_zero : ∑ j ∈ Jf, g j y = 0 :=
      le_antisymm (Finset.sum_nonpos fun j _ ↦ hy_le j) hsum_nonneg
    exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hy_le j).mp hsum_zero i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma mem_of_forall_active_eq_zero {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P F : Set E} (hFconv : Convex ℝ F) (hFext : IsExtreme ℝ P F) (hFne : F.Nonempty)
    (hFle : F ⊆ {x | ∀ i, g i x ≤ 0})
    (hz_mem : ∀ z, z ∈ affineSpan ℝ P → (∀ i, g i z ≤ 0) → z ∈ P)
    {p : E} (hpP : p ∈ P) (hp_act : ∀ i, (∀ x ∈ F, g i x = 0) → g i p = 0) :
    p ∈ F := by
  classical
  cases nonempty_fintype ι
  -- Step 1: Choose `q₀ ∈ F` strictly negative on every constraint not vanishing identically on `F`.
  let J : Set ι := {i | ∀ x ∈ F, g i x = 0}
  obtain ⟨q₀, hq₀F, hq₀_lt⟩ := exists_mem_forall_lt_of_not_forall_eq_zero g hFconv hFne hFle
  let B : Finset ι := Finset.univ.filter (· ∉ J)
  let M : ℝ := 1 + ∑ i ∈ B, |(g i).contLinear (q₀ - p)| / (-g i q₀)
  have hterm_nn : ∀ i ∈ B, 0 ≤ |(g i).contLinear (q₀ - p)| / (-g i q₀) := fun i hi ↦
    div_nonneg (abs_nonneg _) (neg_pos.mpr (hq₀_lt i (Finset.mem_filter.mp hi).2)).le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let ε : ℝ := M⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hM_pos
  -- Step 2: Extrapolate past `q₀` along `q₀ - p` by `ε` so `z` stays in `P`.
  let z : E := AffineMap.lineMap p q₀ (1 + ε)
  have hz_eq : z = q₀ + ε • (q₀ - p) := by
    rw [show z = AffineMap.lineMap p q₀ (1 + ε) from rfl, AffineMap.lineMap_apply, vsub_eq_sub,
      vadd_eq_add, add_smul, one_smul]
    abel
  have hzA : z ∈ affineSpan ℝ P := AffineMap.lineMap_mem (1 + ε) (subset_affineSpan ℝ P hpP)
    (subset_affineSpan ℝ P (hFext.subset hq₀F))
  have hz_le : ∀ i, g i z ≤ 0 := fun i ↦ by
    have hgz : g i z = g i q₀ + ε * (g i).contLinear (q₀ - p) := by
      have hv : (g i).contLinear ((q₀ + ε • (q₀ - p)) -ᵥ q₀) =
          g i (q₀ + ε • (q₀ - p)) - g i q₀ :=
        (g i).contLinear_apply_vsub (q₀ + ε • (q₀ - p)) q₀
      simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at hv
      rw [← hz_eq] at hv
      linarith
    rw [hgz]
    by_cases hi : i ∈ J
    · have hlin0 : (g i).contLinear (q₀ - p) = 0 := by
        have hv : (g i).contLinear (q₀ -ᵥ p) = g i q₀ - g i p :=
          (g i).contLinear_apply_vsub q₀ p
        simp only [vsub_eq_sub, hi q₀ hq₀F, hp_act i hi, sub_self] at hv
        exact hv
      rw [hi q₀ hq₀F, hlin0, mul_zero, add_zero]
    · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hneg_pos : 0 < -g i q₀ := neg_pos.mpr (hq₀_lt i hi)
      have hsingle : |(g i).contLinear (q₀ - p)| / (-g i q₀) ≤ M :=
        (Finset.single_le_sum hterm_nn hiB).trans (le_add_of_nonneg_left zero_le_one)
      have hmul : ε * |(g i).contLinear (q₀ - p)| ≤ -g i q₀ := by
        rw [inv_mul_le_iff₀ hM_pos]
        rwa [div_le_iff₀ hneg_pos] at hsingle
      linarith [le_abs_self ((g i).contLinear (q₀ - p)), mul_le_mul_of_nonneg_left
        (le_abs_self ((g i).contLinear (q₀ - p))) hε_pos.le]
  -- Step 3: Conclude `p ∈ F` since `q₀ ∈ openSegment ℝ z p` and `F` is extreme in `P`.
  exact hFext.right_mem_of_mem_openSegment (hz_mem z hzA hz_le) hpP hq₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, inv_pos.mpr (by linarith),
      mul_pos hε_pos (inv_pos.mpr (by linarith)), by field_simp, by
        rw [hz_eq]
        simp only [smul_add, smul_sub, smul_smul]
        rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
          one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

private lemma eq_polyhedronActiveLocus_of_convex_of_isExtreme {ι : Type*} [Finite ι]
    (g : ι → (E →ᴬ[ℝ] ℝ)) {P F : Set E} (hPeq : P = {x | ∀ i, g i x ≤ 0})
    (hFconv : Convex ℝ F) (hFext : IsExtreme ℝ P F) (hFne : F.Nonempty) :
    F = polyhedronActiveLocus g {i | ∀ x ∈ F, g i x = 0} :=
  Subset.antisymm
    (fun x hx ↦ ⟨by have hxP := hFext.subset hx; rwa [hPeq] at hxP, fun _ hi ↦ hi x hx⟩)
    fun _ hp ↦ mem_of_forall_active_eq_zero g hFconv hFext hFne (hPeq ▸ hFext.subset)
      (fun _ _ hz ↦ by rw [hPeq]; exact hz) (by rw [hPeq]; exact hp.1) (fun i hi ↦ hp.2 i hi)

/-- Every nonempty face `F` of a presented polyhedron `P = {x | ∀ i, g i x ≤ 0}` equals the
active-row locus of the constraints vanishing identically on `F`. -/
theorem eq_polyhedronActiveLocus_of_isFace {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P F : Set E} (hPeq : P = {x | ∀ i, g i x ≤ 0}) (hF : IsFace P F) (hFne : F.Nonempty) :
    F = polyhedronActiveLocus g {i | ∀ x ∈ F, g i x = 0} := by
  have hPconv : Convex ℝ P := hPeq ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).convex
  exact eq_polyhedronActiveLocus_of_convex_of_isExtreme g hPeq
    ((isFace_iff.mp hF).convex hPconv) (isFace_iff.mp hF).isExtreme hFne

/-- Active-row characterization of faces of a presented convex polyhedron
`P = {x | ∀ i, g i x ≤ 0}`: `F` is a face of `P` if and only if `F = ∅` or
`F = polyhedronActiveLocus g J` for some `J : Set ι`. -/
theorem isFace_iff_eq_empty_or_exists_polyhedronActiveLocus {ι : Type*} [Finite ι]
    (g : ι → (E →ᴬ[ℝ] ℝ)) {P F : Set E} (hPeq : P = {x | ∀ i, g i x ≤ 0}) :
    IsFace P F ↔ F = ∅ ∨ ∃ J : Set ι, F = polyhedronActiveLocus g J := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact Or.inl rfl
    · exact Or.inr ⟨{i | ∀ x ∈ F, g i x = 0}, eq_polyhedronActiveLocus_of_isFace g hPeq hF hFne⟩
  · rintro (rfl | ⟨J, rfl⟩)
    · exact isFace_empty P
    · exact isFace_polyhedronActiveLocus g hPeq J

/-- For `e ∈ P` in a presented polyhedron `P = {x | ∀ i, g i x ≤ 0}`, the minimal face
`minimalFace P e` equals the active-row locus `polyhedronActiveLocus g {i | g i e = 0}`. -/
theorem minimalFace_eq_polyhedronActiveLocus {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P : Set E} (hPeq : P = {x | ∀ i, g i x ≤ 0}) {e : E} (he : e ∈ P) :
    minimalFace P e = polyhedronActiveLocus g {i | g i e = 0} := by
  have he_le : ∀ i, g i e ≤ 0 := by rwa [hPeq] at he
  refine Subset.antisymm
    (minimalFace_subset (isFace_polyhedronActiveLocus g hPeq {i | g i e = 0})
      ⟨he_le, fun _ hi ↦ hi⟩)
    fun x hx ↦ mem_minimalFace_iff.mpr fun F hF heF ↦ ?_
  rw [eq_polyhedronActiveLocus_of_isFace g hPeq hF ⟨e, heF⟩]
  exact ⟨hx.1, fun i hi ↦ hx.2 i (hi e heF)⟩

/-- For `e ∈ P` in a presented polyhedron `P = {x | ∀ i, g i x ≤ 0}`, the affine span of
`minimalFace P e` is the active equality subspace `{x | ∀ i, g i e = 0 → g i x = 0}`. -/
theorem coe_affineSpan_minimalFace_eq {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P : Set E} (hPeq : P = {x | ∀ i, g i x ≤ 0}) {e : E} (he : e ∈ P) :
    (affineSpan ℝ (minimalFace P e) : Set E) = {x : E | ∀ i, g i e = 0 → g i x = 0} := by
  classical
  cases nonempty_fintype ι
  refine Subset.antisymm (fun x hx i hie ↦ ?_) fun y hy ↦ ?_
  · have heq : (minimalFace P e).EqOn (g i).toAffineMap (0 : E →ᵃ[ℝ] ℝ) := fun z hz ↦ by
      rw [minimalFace_eq_polyhedronActiveLocus g hPeq he] at hz
      exact hz.2 i hie
    exact AffineMap.eqOn_affineSpan heq hx
  · have he_le : ∀ i, g i e ≤ 0 := by rwa [hPeq] at he
    let B : Finset ι := Finset.univ.filter (fun i ↦ g i e ≠ 0)
    obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_forall_lt_add_smul g B (y := e) (v := y - e)
      fun i hi ↦ lt_of_le_of_ne (he_le i) (Finset.mem_filter.mp hi).2
    have hline_eq (s : ℝ) : e + s • (y - e) = AffineMap.lineMap e y s := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    have hz_mem : AffineMap.lineMap e y t ∈ minimalFace P e := by
      rw [minimalFace_eq_polyhedronActiveLocus g hPeq he, mem_polyhedronActiveLocus_iff]
      have hline (i : ι) (hie : g i e = 0) : g i (AffineMap.lineMap e y t) = 0 := by
        have hm := AffineMap.apply_lineMap (g i).toAffineMap e y t
        change g i (AffineMap.lineMap e y t) = AffineMap.lineMap (g i e) (g i y) t at hm
        rw [hm, hie, hy i hie, AffineMap.lineMap_same, AffineMap.const_apply]
      exact ⟨fun i ↦ if hie : g i e = 0 then (hline i hie).le
        else (hline_eq t ▸ ht_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩)).le, hline⟩
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hy_eq : AffineMap.lineMap e (AffineMap.lineMap e y t) t⁻¹ = y := by
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add,
        vadd_eq_add, add_sub_cancel_right, inv_smul_smul₀ ht_ne, sub_add_cancel]
    rw [← hy_eq]
    exact AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ _ (mem_minimalFace P e))
      (subset_affineSpan ℝ _ hz_mem)

end PresentedFaces

end Convex

/-! ### Intrinsic polyhedral face lattice and minimal faces -/

namespace TauCeti.IsConvexPolyhedron

section NormedPolyhedron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F K : Set E}

/-- For a convex polyhedron `P`, a subset `F` is an exposed face (`Convex.IsFace P F`) if and only
if `F` is convex and extreme in `P`. -/
theorem isFace_iff_convex_and_isExtreme (hP : IsConvexPolyhedron P) :
    Convex.IsFace P F ↔ Convex ℝ F ∧ IsExtreme ℝ P F := by
  refine ⟨fun hF ↦
      ⟨(Convex.isFace_iff.mp hF).convex hP.convex, (Convex.isFace_iff.mp hF).isExtreme⟩,
    fun ⟨hFconv, hFext⟩ ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact Convex.isFace_empty P
  · obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
    rw [Convex.eq_polyhedronActiveLocus_of_convex_of_isExtreme g hPeq hFconv hFext hFne]
    exact Convex.isFace_polyhedronActiveLocus g hPeq _

/-- For a convex subset `F` of a convex polyhedron `P`, `Convex.IsFace P F` is equivalent to
`IsExtreme ℝ P F`. -/
theorem isFace_iff_isExtreme (hP : IsConvexPolyhedron P) (hF : Convex ℝ F) :
    Convex.IsFace P F ↔ IsExtreme ℝ P F := by
  rw [hP.isFace_iff_convex_and_isExtreme]
  exact ⟨And.right, fun h ↦ ⟨hF, h⟩⟩

/-- Every face of a convex polyhedron is itself a convex polyhedron. -/
theorem of_isFace (hP : IsConvexPolyhedron P) (hF : Convex.IsFace P F) :
    IsConvexPolyhedron F := by
  obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
  rcases (Convex.isFace_iff_eq_empty_or_exists_polyhedronActiveLocus g hPeq).mp hF with
    rfl | ⟨J, rfl⟩
  · exact isConvexPolyhedron_iff.mpr ⟨1, fun _ ↦ ContinuousAffineMap.const ℝ E 1, by ext; simp⟩
  · exact Convex.isConvexPolyhedron_polyhedronActiveLocus g J

/-- Transitivity of polyhedral faces: a face of a face of a convex polyhedron `P` is a face of
`P`. -/
theorem isFace_trans (hP : IsConvexPolyhedron P)
    (hPF : Convex.IsFace P F) (hFK : Convex.IsFace F K) :
    Convex.IsFace P K :=
  hP.isFace_iff_convex_and_isExtreme.mpr
    ⟨(Convex.isFace_iff.mp hFK).convex ((Convex.isFace_iff.mp hPF).convex hP.convex),
     (Convex.isFace_iff.mp hPF).isExtreme.trans (Convex.isFace_iff.mp hFK).isExtreme⟩

/-- The intersection of any nonempty family of faces of a convex polyhedron `P` is a face of `P`. -/
theorem isFace_sInter (hP : IsConvexPolyhedron P) {𝒮 : Set (Set E)}
    (h𝒮ne : 𝒮.Nonempty) (h𝒮 : ∀ G ∈ 𝒮, Convex.IsFace P G) :
    Convex.IsFace P (⋂₀ 𝒮) := by
  obtain ⟨G₀, hG₀⟩ := h𝒮ne
  refine hP.isFace_iff_convex_and_isExtreme.mpr
    ⟨convex_sInter fun G hG ↦ (hP.isFace_iff_convex_and_isExtreme.mp (h𝒮 G hG)).1,
     ⟨(sInter_subset_of_mem hG₀).trans (Convex.isFace_iff.mp (h𝒮 G₀ hG₀)).subset,
      fun x hx y hy z hz hseg G hG ↦
        (Convex.isFace_iff.mp (h𝒮 G hG)).isExtreme.left_mem_of_mem_openSegment hx hy (hz G hG)
          hseg⟩⟩

/-- The indexed intersection of any nonempty family of faces of a convex polyhedron `P` is a face
of `P`. -/
theorem isFace_biInter {α : Type*} (hP : IsConvexPolyhedron P)
    {t : Set α} (ht : t.Nonempty) {G : α → Set E} (hG : ∀ a ∈ t, Convex.IsFace P (G a)) :
    Convex.IsFace P (⋂ a ∈ t, G a) := by
  rw [← sInter_image]
  exact hP.isFace_sInter (ht.image G) (by rintro _ ⟨a, ha, rfl⟩; exact hG a ha)

/-- A convex polyhedron has only finitely many faces. -/
theorem finite_faces (hP : IsConvexPolyhedron P) :
    {F : Set E | Convex.IsFace P F}.Finite := by
  obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
  refine ((Set.finite_range (Convex.polyhedronActiveLocus g)).insert ∅).subset fun F hF ↦ ?_
  rcases (Convex.isFace_iff_eq_empty_or_exists_polyhedronActiveLocus g hPeq).mp hF with
    rfl | ⟨J, rfl⟩
  · exact mem_insert ∅ _
  · exact mem_insert_of_mem ∅ ⟨J, rfl⟩

/-- Affine-span cutting: for every nonempty face `F` of a convex polyhedron `P`,
`P ∩ affineSpan ℝ F = F`. -/
theorem inter_affineSpan_eq_of_isFace (hP : IsConvexPolyhedron P)
    (hF : Convex.IsFace P F) (hne : F.Nonempty) :
    P ∩ (affineSpan ℝ F : Set E) = F := by
  refine Subset.antisymm (fun x ⟨hxP, hxA⟩ ↦ ?_)
    (fun x hx ↦ ⟨(Convex.isFace_iff.mp hF).subset hx, subset_affineSpan ℝ F hx⟩)
  obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
  rw [Convex.eq_polyhedronActiveLocus_of_isFace g hPeq hF hne]
  refine ⟨by rwa [hPeq] at hxP, fun i hi ↦ ?_⟩
  have heq : F.EqOn (g i).toAffineMap (0 : E →ᵃ[ℝ] ℝ) := hi
  exact AffineMap.eqOn_affineSpan heq hxA

/-- For any point `e ∈ P` of a convex polyhedron `P`, `Convex.minimalFace P e` is a face of `P`. -/
theorem isFace_minimalFace (hP : IsConvexPolyhedron P) {e : E} (he : e ∈ P) :
    Convex.IsFace P (Convex.minimalFace P e) := by
  rw [Convex.minimalFace_def]
  exact hP.isFace_sInter ⟨P, Convex.isFace_self P, he⟩ fun _ h ↦ h.1

/-- Every point `e ∈ P` of a convex polyhedron `P` lies in the relative interior
`intrinsicInterior ℝ (Convex.minimalFace P e)` of its minimal face. -/
theorem mem_intrinsicInterior_minimalFace (hP : IsConvexPolyhedron P)
    {e : E} (he : e ∈ P) :
    e ∈ intrinsicInterior ℝ (Convex.minimalFace P e) := by
  classical
  obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
  have he_le : ∀ i, g i e ≤ 0 := by rwa [hPeq] at he
  rw [mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _ (Convex.mem_minimalFace P e), ?_⟩
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ g i e ≠ 0)
  have hev : ∀ᶠ y : E in 𝓝 e, ∀ i ∈ B, g i y < 0 :=
    (Filter.eventually_all_finset B).mpr fun i hi ↦
      (g i).continuous.continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne (he_le i) (Finset.mem_filter.mp hi).2)
  filter_upwards [hev] with y hy hyA
  have hy_eq : ∀ i, g i e = 0 → g i y = 0 := by
    have hmem : y ∈ (affineSpan ℝ (Convex.minimalFace P e) : Set E) := hyA
    rwa [Convex.coe_affineSpan_minimalFace_eq g hPeq he] at hmem
  rw [Convex.minimalFace_eq_polyhedronActiveLocus g hPeq he, Convex.mem_polyhedronActiveLocus_iff]
  exact ⟨fun i ↦ if hie : g i e = 0 then (hy_eq i hie).le
    else (hy i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩)).le, hy_eq⟩

/-- For a face `F` of a convex polyhedron `P` and `e ∈ P`, `F = Convex.minimalFace P e` if and only
if `e ∈ intrinsicInterior ℝ F`. -/
theorem eq_minimalFace_iff_mem_intrinsicInterior
    (hP : IsConvexPolyhedron P) (hF : Convex.IsFace P F) {e : E} (he : e ∈ P) :
    F = Convex.minimalFace P e ↔ e ∈ intrinsicInterior ℝ F :=
  ⟨fun h ↦ h ▸ hP.mem_intrinsicInterior_minimalFace he, fun heint ↦
    (((Convex.isFace_iff.mp (hP.isFace_minimalFace he)).mono (Convex.isFace_iff.mp hF).subset
      (Convex.minimalFace_subset hF (intrinsicInterior_subset heint))).eq_of_mem_intrinsicInterior
        (Convex.mem_minimalFace P e) heint).symm⟩

private lemma isFace_active_single_row {M : Set E} (g : E →ᴬ[ℝ] ℝ) (hM : ∀ y ∈ M, g y ≤ 0) :
    Convex.IsFace M {y ∈ M | g y = 0} := by
  rw [Convex.isFace_iff]; rintro ⟨x₀, hx₀M, hx₀eq⟩; refine ⟨g.contLinear, ?_⟩
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have hv : g.contLinear (z -ᵥ 0) = g z - g 0 := g.contLinear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at hv; linarith
  ext y; exact and_congr_right fun hyM ↦
    ⟨fun hgy z hzM ↦ by have hz := hM z hzM; rw [hval z] at hz; rw [hval y] at hgy; linarith,
     fun hmax ↦ by
      have hy := hM y hyM; have hx := hmax x₀ hx₀M
      rw [hval x₀] at hx₀eq; rw [hval y] at *; linarith⟩

end NormedPolyhedron

/-! ### Facets, facet-intersection representation, and codimension interpolation -/

section FiniteDimPolyhedron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F K : Set E}

private lemma isFacet_of_irredundant_row {n : ℕ} {g : Fin n → (E →ᴬ[ℝ] ℝ)} {M : Set E}
    {J : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hMJ : M = {x | x ∈ affineSpan ℝ M ∧ ∀ j ∈ J, g j x ≤ 0})
    (hp₀_int : ∃ p₀ ∈ M, ∀ j ∈ J, g j p₀ < 0)
    (hz_ex : ∃ z ∈ affineSpan ℝ M, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    Convex.IsFacet M {x ∈ M | g j₀ x = 0} := by
  classical
  obtain ⟨p₀, hp₀M, hp₀_lt⟩ := hp₀_int
  obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  -- Step 1: Construct a witness `y ∈ M` with `g j₀ y = 0` and `g j y < 0` for `j ∈ J.erase j₀`.
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀)
  let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ M := AffineMap.lineMap_mem t (subset_affineSpan ℝ M hp₀M) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyM : y ∈ M := by
    rw [hMJ]
    exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  -- Step 2: Identify the direction `vectorSpan ℝ {x ∈ M | g j₀ x = 0}` with `ker L`.
  let L : vectorSpan ℝ M →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ M)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨z - p₀,
      direction_affineSpan ℝ M ▸ AffineSubspace.vsub_mem_direction hzA (subset_affineSpan ℝ M hp₀M)⟩
    have hdiff : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev
    linarith
  have hspanH :
      vectorSpan ℝ {x ∈ M | g j₀ x = 0} = (LinearMap.ker L).map (vectorSpan ℝ M).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]
    · rintro v ⟨⟨v', hv'M⟩, hv'ker, rfl⟩; change (g j₀).contLinear v' = 0 at hv'ker
      obtain ⟨ε, hε_pos, hε_lt⟩ :=
        Convex.exists_pos_forall_lt_add_smul g (J.erase j₀) (y := y) (v := v') hgy_erase
      have hye_A : y + ε • v' ∈ affineSpan ℝ M := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ M ▸ hv'M)) hyA
      have hye_eq : g j₀ (y + ε • v') = 0 := by
        have hv := (g j₀).contLinear_apply_vsub (y + ε • v') y
        simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
          sub_zero] at hv; exact hv.symm
      have hye_H : y + ε • v' ∈ {x ∈ M | g j₀ x = 0} := ⟨by
        rw [hMJ]; exact ⟨hye_A, fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
          else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ hε_pos.ne'] using
        (vectorSpan ℝ {x ∈ M | g j₀ x = 0}).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hye_H ⟨hyM, hgy₀⟩)
  -- Step 3: Deduce codimension-1 facet structure via `Module.Dual.finrank_ker_add_one_of_ne_zero`.
  rw [Convex.isFacet_iff]
  refine ⟨isFace_active_single_row (g j₀) (fun w hw ↦ by rw [hMJ] at hw; exact hw.2 j₀ hj₀),
    ⟨y, hyM, hgy₀⟩, fun hHM ↦ (hp₀_lt j₀ hj₀).ne (hHM ▸ hp₀M).2, ?_⟩
  rw [Convex.affineDim_def, Convex.affineDim_def, hspanH,
    Submodule.finrank_map_subtype_eq (vectorSpan ℝ M) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

private lemma exists_irredundant_affineSpan_presentation {n : ℕ} (g : Fin n → (E →ᴬ[ℝ] ℝ))
    {M : Set E} (hMeq : M = {x | ∀ i, g i x ≤ 0}) (hMne : M.Nonempty) :
    ∃ J : Finset (Fin n),
      M = {x | x ∈ affineSpan ℝ M ∧ ∀ j ∈ J, g j x ≤ 0} ∧
      ∀ j ∈ J, Convex.IsFacet M {x ∈ M | g j x = 0} := by
  classical
  have hMconv : Convex ℝ M := hMeq ▸ (isConvexPolyhedron_setOf_forall g).convex
  -- Step 1: Drop rows vanishing identically on `M` to obtain the active-slack index set `I`.
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ p ∈ M, g j p < 0)
  have hM_I : M = {x | x ∈ affineSpan ℝ M ∧ ∀ j ∈ I, g j x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun hxM ↦ ⟨subset_affineSpan ℝ M hxM, fun j _ ↦ (hMeq ▸ hxM) j⟩, fun ⟨hxA, hI⟩ ↦ ?_⟩
    rw [hMeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun p hp ↦
        le_antisymm ((hMeq ▸ hp) j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) hxA)
  -- Step 2: Minimize `|J|` among subsets `J ⊆ I` cutting out `M` inside `affineSpan ℝ M`.
  let valid := I.powerset.filter (fun J ↦ M = {x | x ∈ affineSpan ℝ M ∧ ∀ j ∈ J, g j x ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hM_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hMJ : M = {x | x ∈ affineSpan ℝ M ∧ ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨p₀, hp₀int⟩ := hMne.intrinsicInterior hMconv
  refine ⟨J, hMJ, fun j₀ hj₀J ↦ ?_⟩
  have hz_ex : ∃ z ∈ affineSpan ℝ M, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
    by_contra hall; push Not at hall
    have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
       Subset.antisymm (fun x hx ↦ by
         rw [hMJ] at hx; exact ⟨hx.1, fun j hj ↦ hx.2 j (Finset.mem_of_mem_erase hj)⟩)
         fun x ⟨hxA, hxJ⟩ ↦ by
         rw [hMJ]
         exact ⟨hxA, fun j hj ↦ if h : j = j₀ then h ▸ hall x hxA hxJ
           else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
    linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀J]
  exact isFacet_of_irredundant_row hj₀J hMJ
    ⟨p₀, intrinsicInterior_subset hp₀int, fun j hj ↦
      ((mem_intrinsicInterior_iff_forall_lt g (eq_setOf_mem_affineSpan_and hMeq)).mp hp₀int).2 j
        (Finset.mem_filter.mp (hJI hj)).2⟩ hz_ex

/-- Every nonempty proper face `F` of a convex polyhedron `P` has strictly smaller affine dimension
than `P`. -/
theorem affineDim_lt_of_isFace_ne (hP : IsConvexPolyhedron P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    Convex.affineDim F < Convex.affineDim P := by
  rw [Convex.affineDim_def, Convex.affineDim_def]
  refine finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
    ((Convex.isFace_iff.mp hF).convex hP.convex) hFne (Convex.isFace_iff.mp hF).subset ?_
  rw [Set.disjoint_left]
  intro x hxF hxP
  exact hFP ((Convex.isFace_iff.mp hF).eq_of_mem_intrinsicInterior
    (intrinsicInterior_subset hxF) hxP)

/-- Every nonempty proper face `F` of a convex polyhedron `P` is contained in at least one facet of
`P`. -/
theorem exists_isFacet_superset (hP : IsConvexPolyhedron P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    ∃ H : Set E, Convex.IsFacet P H ∧ F ⊆ H := by
  classical
  have hFsub : F ⊆ P := (Convex.isFace_iff.mp hF).subset
  obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
  obtain ⟨J, hPJ, hJfacet⟩ := exists_irredundant_affineSpan_presentation g hPeq (hFne.mono hFsub)
  obtain ⟨x₀, hx₀intF⟩ := hFne.intrinsicInterior ((Convex.isFace_iff.mp hF).convex hP.convex)
  have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀intF
  obtain ⟨j₀, hj₀J, hgj₀x₀⟩ : ∃ j₀ ∈ J, g j₀ x₀ = 0 := by
    by_contra hnone
    push Not at hnone
    apply fun h ↦ hFP ((Convex.isFace_iff.mp hF).eq_of_mem_intrinsicInterior hx₀F h)
    rw [mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ P (hFsub hx₀F), ?_⟩
    have hev : ∀ᶠ y in 𝓝 x₀, ∀ j ∈ J, g j y < 0 :=
      (Filter.eventually_all_finset J).mpr fun j hj ↦
        (g j).continuous.continuousAt.eventually_lt continuousAt_const
          (lt_of_le_of_ne ((hPeq ▸ hFsub hx₀F) j) (hnone j hj))
    filter_upwards [hev] with y hy hyA
    rw [hPJ]
    exact ⟨hyA, fun j hj ↦ (hy j hj).le⟩
  refine ⟨{x ∈ P | g j₀ x = 0}, hJfacet j₀ hj₀J, fun y hy ↦ ⟨hFsub hy, ?_⟩⟩
  simpa using eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g j₀).toAffineMap)
    (fun z hz ↦ by
      simp only [FunLike.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff]
      exact (hPeq ▸ hFsub hz) j₀)
    hx₀intF (by simp [hgj₀x₀]) hy

/-- **Facet-intersection representation**: every nonempty proper face `F` of a convex polyhedron `P`
equals the intersection of all facets of `P` containing `F`. -/
theorem eq_sInter_facets_of_isFace (hP : IsConvexPolyhedron P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    F = ⋂₀ {H : Set E | Convex.IsFacet P H ∧ F ⊆ H} := by
  classical
  refine Subset.antisymm (fun x hx _ hH ↦ hH.2 hx) fun p hp ↦ ?_
  have hFsub : F ⊆ P := (Convex.isFace_iff.mp hF).subset
  have hFconv : Convex ℝ F := (Convex.isFace_iff.mp hF).convex hP.convex
  have hFext : IsExtreme ℝ P F := (Convex.isFace_iff.mp hF).isExtreme
  obtain ⟨H₀, hH₀, hFH₀⟩ := hP.exists_isFacet_superset hF hFne hFP
  have hpP : p ∈ P := (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hH₀).1).subset
    (hp H₀ ⟨hH₀, hFH₀⟩)
  obtain ⟨n, g, hPeq⟩ := isConvexPolyhedron_iff.mp hP
  obtain ⟨J, hPJ, hJfacet⟩ := exists_irredundant_affineSpan_presentation g hPeq (hFne.mono hFsub)
  exact Convex.mem_of_forall_active_eq_zero (fun j : J ↦ g j.val) hFconv hFext hFne
    (fun x hx j ↦ by have hxP := hFsub hx; rw [hPeq] at hxP; exact hxP j.val)
    (fun z hzA hzJ ↦ by rw [hPJ]; exact ⟨hzA, fun j hj ↦ hzJ ⟨j, hj⟩⟩) hpP
    fun j hj ↦ (hp {x ∈ P | g j.val x =
        0} ⟨hJfacet j.val j.property, fun x hx ↦ ⟨hFsub hx, hj x hx⟩⟩).2

/-- If `K ⊆ F` are nonempty faces of a convex polyhedron `P` with
`Convex.affineDim K + 2 ≤ Convex.affineDim F`, then `K` is contained in at least two distinct facets
of `F`. -/
theorem exists_two_facets_of_codim_ge_two (hP : IsConvexPolyhedron P)
    (hF : Convex.IsFace P F) (hK : Convex.IsFace P K) (hKne : K.Nonempty) (hKF : K ⊆ F)
    (hcodim : Convex.affineDim K + 2 ≤ Convex.affineDim F) :
    ∃ G₁ G₂ : Set E, Convex.IsFacet F G₁ ∧ Convex.IsFacet F G₂ ∧ G₁ ≠ G₂ ∧ K ⊆ G₁ ∧ K ⊆ G₂ := by
  have hFpoly : IsConvexPolyhedron F := hP.of_isFace hF
  have hKF_face : Convex.IsFace F K := Convex.isFace_iff.mpr
    ((Convex.isFace_iff.mp hK).mono (Convex.isFace_iff.mp hF).subset hKF)
  have hK_ne_F : K ≠ F := by rintro rfl; omega
  obtain ⟨G₁, hG₁, hKG₁⟩ := hFpoly.exists_isFacet_superset hKF_face hKne hK_ne_F
  by_contra hnone
  push Not at hnone
  have honly : {H : Set E | Convex.IsFacet F H ∧ K ⊆ H} = {G₁} := by
    refine Subset.antisymm (fun H ⟨hH, hKH⟩ ↦ mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr ⟨hG₁, hKG₁⟩)
    by_contra hne
    exact hnone G₁ H hG₁ hH (Ne.symm hne) hKG₁ hKH
  have hKeq := hFpoly.eq_sInter_facets_of_isFace hKF_face hKne hK_ne_F
  rw [honly, sInter_singleton] at hKeq
  have hdimG₁ : Convex.affineDim G₁ + 1 = Convex.affineDim F := (Convex.isFacet_iff.mp hG₁).2.2.2
  rw [← hKeq] at hdimG₁
  omega

/-- Relative upward graded chain step: if `K ⊂ F` are nonempty faces of a convex polyhedron `P`,
there exists a nonempty face `K'` of `P` with `K ⊆ K' ⊆ F` and
`Convex.affineDim K' = Convex.affineDim K + 1`. -/
theorem exists_isFace_between_affineDim_succ (hP : IsConvexPolyhedron P)
    (hF : Convex.IsFace P F) (hK : Convex.IsFace P K) (hKne : K.Nonempty) (hKF : K ⊂ F) :
    ∃ K' : Set E, K ⊆ K' ∧ K' ⊆ F ∧ Convex.IsFace P K' ∧ K'.Nonempty ∧
      Convex.affineDim K' = Convex.affineDim K + 1 := by
  have hFpoly : IsConvexPolyhedron F := hP.of_isFace hF
  have hKF_face : Convex.IsFace F K := Convex.isFace_iff.mpr
    ((Convex.isFace_iff.mp hK).mono (Convex.isFace_iff.mp hF).subset hKF.subset)
  have hlt : Convex.affineDim K < Convex.affineDim F :=
    hFpoly.affineDim_lt_of_isFace_ne hKF_face hKne hKF.ne
  suffices hstep : ∀ d : ℕ, ∀ M : Set E, IsConvexPolyhedron M → Convex.IsFace M K →
      Convex.affineDim M = d → Convex.affineDim K < d →
      ∃ K' : Set E, K ⊆ K' ∧ K' ⊆ M ∧ Convex.IsFace M K' ∧ K'.Nonempty ∧
        Convex.affineDim K' = Convex.affineDim K + 1 by
    obtain ⟨K', hKK', hK'F, hFK', hK'ne, hdim⟩ :=
      hstep (Convex.affineDim F) F hFpoly hKF_face rfl hlt
    exact ⟨K', hKK', hK'F, hP.isFace_trans hF hFK', hK'ne, hdim⟩
  intro d
  induction d with
  | zero => intro _ _ _ _ _; omega
  | succ d ih =>
    intro M hM hMK hd hKd
    by_cases htop : Convex.affineDim K + 1 = d + 1
    · exact ⟨M, (Convex.isFace_iff.mp hMK).subset, Subset.rfl, Convex.isFace_self M,
        hKne.mono (Convex.isFace_iff.mp hMK).subset, by omega⟩
    · obtain ⟨H, hH, hKH⟩ := hM.exists_isFacet_superset hMK hKne (by rintro rfl; omega)
      have hH_iff := Convex.isFacet_iff.mp hH
      obtain ⟨K', hKK', hK'H, hHK', hK'ne, hdim⟩ := ih H (hM.of_isFace hH_iff.1)
        (Convex.isFace_iff.mpr ((Convex.isFace_iff.mp hMK).mono
          (Convex.isFace_iff.mp hH_iff.1).subset hKH))
        (by have := hH_iff.2.2.2; omega) (by omega)
      exact ⟨K', hKK', hK'H.trans (Convex.isFace_iff.mp hH_iff.1).subset,
        hM.isFace_trans hH_iff.1 hHK', hK'ne, hdim⟩

/-- Upward graded chain step: if `K` is a `k`-face of a convex polyhedron `P` and
`k < Convex.affineDim P`, there exists a `(k + 1)`-face `K'` of `P` containing `K`. -/
theorem exists_isKFace_succ_of_isKFace (hP : IsConvexPolyhedron P)
    {k : ℕ} (hK : Convex.IsKFace P k K) (hk : k < Convex.affineDim P) :
    ∃ K' : Set E, K ⊆ K' ∧ Convex.IsKFace P (k + 1) K' := by
  obtain ⟨hKface, hKne, hKdim⟩ := Convex.isKFace_iff.mp hK
  have hKP : K ⊂ P := (Convex.isFace_iff.mp hKface).subset.ssubset_of_ne
    (by rintro rfl; omega)
  obtain ⟨K', hKK', -, hPK', hK'ne, hdim⟩ :=
    hP.exists_isFace_between_affineDim_succ (Convex.isFace_self P) hKface hKne hKP
  exact ⟨K', hKK', Convex.isKFace_iff.mpr ⟨hPK', hK'ne, hKdim ▸ hdim⟩⟩

end FiniteDimPolyhedron

end TauCeti.IsConvexPolyhedron

/-! ### Unbounded nonnegative quadrant witness on `Fin 2 → ℝ` -/

namespace Convex

section QuadrantWitness

private abbrev quadrantFinTwo : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}

private def quadrantRow (i : Fin 2) : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  (-(ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)).toContinuousAffineMap

private lemma quadrantRow_apply (i : Fin 2) (x : Fin 2 → ℝ) : quadrantRow i x = -x i := rfl

private lemma quadrantFinTwo_eq_setOf_forall :
    quadrantFinTwo = {x : Fin 2 → ℝ | ∀ i : Fin 2, quadrantRow i x ≤ 0} := by
  ext x
  simp [quadrantFinTwo, quadrantRow_apply, Fin.forall_fin_two]

/-- The unbounded nonnegative quadrant `{x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}` in `Fin 2 → ℝ` is a
convex polyhedron. -/
theorem isConvexPolyhedron_nonnegQuadrant_fin_two :
    TauCeti.IsConvexPolyhedron {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} := by
  rw [show ({x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} : Set (Fin 2 → ℝ)) =
      {x : Fin 2 → ℝ | ∀ i : Fin 2, quadrantRow i x ≤ 0} from quadrantFinTwo_eq_setOf_forall]
  exact TauCeti.isConvexPolyhedron_setOf_forall quadrantRow

/-- The nonnegative quadrant `{x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}` in `Fin 2 → ℝ` is not
compact. -/
theorem not_isCompact_nonnegQuadrant_fin_two :
    ¬ IsCompact {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} := by
  intro hcomp
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mp hcomp.isBounded
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  let v : Fin 2 → ℝ := ![r, 0]
  have hv_mem : v ∈ ({x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} : Set (Fin 2 → ℝ)) := by
    simp [v, hr_pos.le]
  have hv_norm : ‖v‖ ≤ R := by simpa [dist_zero_right] using hR hv_mem
  have hr_le : r ≤ ‖v‖ := by
    simpa [v, Real.norm_of_nonneg hr_pos.le] using norm_le_pi_norm v 0
  linarith [le_max_left R 0]

/-- The nonnegative quadrant `{x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}` in `Fin 2 → ℝ` has affine
dimension `2`. -/
theorem affineDim_nonnegQuadrant_fin_two :
    affineDim {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} = 2 := by
  have h0 : (0 : Fin 2 → ℝ) ∈ quadrantFinTwo := by simp [quadrantFinTwo]
  have he₀ : (![1, 0] : Fin 2 → ℝ) ∈ quadrantFinTwo := by simp [quadrantFinTwo]
  have he₁ : (![0, 1] : Fin 2 → ℝ) ∈ quadrantFinTwo := by simp [quadrantFinTwo]
  have htop : vectorSpan ℝ quadrantFinTwo = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • (![1, 0] : Fin 2 → ℝ) + w 1 • (![0, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hw]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (w 0) (by simpa using vsub_mem_vectorSpan ℝ he₀ h0))
      (Submodule.smul_mem _ (w 1) (by simpa using vsub_mem_vectorSpan ℝ he₁ h0))
  rw [affineDim_def, show ({x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} : Set (Fin 2 → ℝ)) =
      quadrantFinTwo from rfl, htop, finrank_top, Module.finrank_fin_fun]

/-- The minimal face of `(0 : Fin 2 → ℝ)` in the nonnegative quadrant
`{x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}` is `{0}`. -/
theorem minimalFace_nonnegQuadrant_fin_two_zero :
    minimalFace {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} 0 = {0} := by
  have h0 : (0 : Fin 2 → ℝ) ∈ quadrantFinTwo := by simp [quadrantFinTwo]
  rw [show ({x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} : Set (Fin 2 → ℝ)) = quadrantFinTwo from rfl,
    minimalFace_eq_polyhedronActiveLocus quadrantRow quadrantFinTwo_eq_setOf_forall h0]
  ext x
  simp only [mem_polyhedronActiveLocus_iff, mem_ofPred_eq, quadrantRow_apply, Pi.zero_apply,
    neg_zero, forall_const, Fin.forall_fin_two, Fin.isValue, neg_eq_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, hx0, hx1⟩ ↦ by ext i; fin_cases i <;> assumption, fun h ↦ by subst h; simp⟩

private lemma polyhedronActiveLocus_quadrantRow_univ :
    polyhedronActiveLocus quadrantRow Set.univ = {0} := by
  ext x
  simp only [mem_polyhedronActiveLocus_iff, mem_univ, forall_const, Fin.forall_fin_two,
    Fin.isValue, quadrantRow_apply, neg_eq_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, hx0, hx1⟩ ↦ by ext i; fin_cases i <;> assumption, fun h ↦ by subst h; simp⟩

private lemma affineDim_quadrantRay_eq_one {H : Set (Fin 2 → ℝ)}
    (hQ : TauCeti.IsConvexPolyhedron quadrantFinTwo) (hFace : IsFace quadrantFinTwo H)
    (hH_ne_Q : H ≠ quadrantFinTwo) (h0H : (0 : Fin 2 → ℝ) ∈ H)
    {v : Fin 2 → ℝ} (hvH : v ∈ H) {k : Fin 2} (hvk : v k ≠ 0) :
    affineDim H = 1 := by
  have hlt := hQ.affineDim_lt_of_isFace_ne hFace ⟨0, h0H⟩ hH_ne_Q
  rw [affineDim_nonnegQuadrant_fin_two] at hlt
  have hge : 1 ≤ affineDim H := by
    rw [affineDim_def, Submodule.one_le_finrank_iff]
    intro hbot
    have hm : v ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
      hbot ▸ (by simpa using vsub_mem_vectorSpan ℝ hvH h0H)
    exact hvk (congrFun ((Submodule.mem_bot ℝ).mp hm) k)
  omega

/-- In the unbounded nonnegative quadrant `{x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}`, the minimal face
`{0}` of the origin is the intersection of two distinct coordinate-ray facets. -/
theorem exists_two_facets_inter_eq_minimalFace_nonnegQuadrant_fin_two :
    ∃ H₁ H₂ : Set (Fin 2 → ℝ),
      IsFacet {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} H₁ ∧
      IsFacet {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} H₂ ∧
      H₁ ≠ H₂ ∧ H₁ ∩ H₂ = minimalFace {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} 0 := by
  let H₁ : Set (Fin 2 → ℝ) := polyhedronActiveLocus quadrantRow {1}
  let H₂ : Set (Fin 2 → ℝ) := polyhedronActiveLocus quadrantRow {0}
  have hQ : TauCeti.IsConvexPolyhedron quadrantFinTwo := isConvexPolyhedron_nonnegQuadrant_fin_two
  have hFace₁ : IsFace quadrantFinTwo H₁ :=
    isFace_polyhedronActiveLocus quadrantRow quadrantFinTwo_eq_setOf_forall {1}
  have hFace₂ : IsFace quadrantFinTwo H₂ :=
    isFace_polyhedronActiveLocus quadrantRow quadrantFinTwo_eq_setOf_forall {0}
  have h0H₁ : (0 : Fin 2 → ℝ) ∈ H₁ := by simp [H₁, quadrantRow_apply]
  have h0H₂ : (0 : Fin 2 → ℝ) ∈ H₂ := by simp [H₂, quadrantRow_apply]
  have he₀H₁ : (![1, 0] : Fin 2 → ℝ) ∈ H₁ := by simp [H₁, quadrantRow_apply, Fin.forall_fin_two]
  have he₁H₂ : (![0, 1] : Fin 2 → ℝ) ∈ H₂ := by simp [H₂, quadrantRow_apply, Fin.forall_fin_two]
  have hH₁_ne_Q : H₁ ≠ quadrantFinTwo := fun heq ↦ by
    have hm : (![1, 1] : Fin 2 → ℝ) ∈ H₁ := heq ▸ (by simp [quadrantFinTwo])
    have h1 := hm.2 1 rfl; simp [quadrantRow_apply] at h1
  have hH₂_ne_Q : H₂ ≠ quadrantFinTwo := fun heq ↦ by
    have hm : (![1, 1] : Fin 2 → ℝ) ∈ H₂ := heq ▸ (by simp [quadrantFinTwo])
    have h0 := hm.2 0 rfl; simp [quadrantRow_apply] at h0
  have hdim₁ : affineDim H₁ = 1 :=
    affineDim_quadrantRay_eq_one hQ hFace₁ hH₁_ne_Q h0H₁ he₀H₁ (k := 0) (by norm_num)
  have hdim₂ : affineDim H₂ = 1 :=
    affineDim_quadrantRay_eq_one hQ hFace₂ hH₂_ne_Q h0H₂ he₁H₂ (k := 1) (by norm_num)
  have hH₁_ne_H₂ : H₁ ≠ H₂ := fun heq ↦ by
    have hm : (![1, 0] : Fin 2 → ℝ) ∈ H₂ := heq ▸ he₀H₁
    have h0 := hm.2 0 rfl; simp [quadrantRow_apply] at h0
  refine ⟨H₁, H₂,
    isFacet_iff.mpr ⟨hFace₁, ⟨0, h0H₁⟩, hH₁_ne_Q, by rw [hdim₁, affineDim_nonnegQuadrant_fin_two]⟩,
    isFacet_iff.mpr ⟨hFace₂, ⟨0, h0H₂⟩, hH₂_ne_Q, by rw [hdim₂, affineDim_nonnegQuadrant_fin_two]⟩,
    hH₁_ne_H₂, ?_⟩
  rw [minimalFace_nonnegQuadrant_fin_two_zero, ← polyhedronActiveLocus_quadrantRow_univ]
  ext x
  simp only [H₁, H₂, mem_inter_iff, mem_polyhedronActiveLocus_iff, mem_univ, forall_const,
    Fin.forall_fin_two, Fin.isValue]
  tauto

/-- The unbounded nonnegative quadrant `{x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0}` has exactly `5`
faces (`∅`, `{0}`, the two coordinate half-axes, and the quadrant itself). -/
theorem ncard_faces_nonnegQuadrant_fin_two :
    {F : Set (Fin 2 → ℝ) | IsFace {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} F}.ncard = 5 := by
  let H₁ : Set (Fin 2 → ℝ) := polyhedronActiveLocus quadrantRow {1}
  let H₂ : Set (Fin 2 → ℝ) := polyhedronActiveLocus quadrantRow {0}
  have hset : {F : Set (Fin 2 → ℝ) | IsFace quadrantFinTwo F} =
      ({∅, {0}, H₁, H₂, quadrantFinTwo} : Set (Set (Fin 2 → ℝ))) := by
    ext F
    rw [mem_ofPred_eq, isFace_iff_eq_empty_or_exists_polyhedronActiveLocus quadrantRow
      quadrantFinTwo_eq_setOf_forall]
    simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨J, rfl⟩)
      · exact Or.inl rfl
      · by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
        · rw [show J = Set.univ by ext i; fin_cases i <;> simp [h0, h1],
            polyhedronActiveLocus_quadrantRow_univ]
          exact Or.inr (Or.inl rfl)
        · rw [show J = {0} by ext i; fin_cases i <;> simp [h0, h1]]
          exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [show J = {1} by ext i; fin_cases i <;> simp [h0, h1]]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rw [show J = ∅ by ext i; fin_cases i <;> simp [h0, h1], polyhedronActiveLocus_empty,
            quadrantFinTwo_eq_setOf_forall]
          exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨Set.univ, polyhedronActiveLocus_quadrantRow_univ.symm⟩
      · exact Or.inr ⟨{1}, rfl⟩
      · exact Or.inr ⟨{0}, rfl⟩
      · exact Or.inr ⟨∅, by rw [polyhedronActiveLocus_empty, quadrantFinTwo_eq_setOf_forall]⟩
  rw [show ({F : Set (Fin 2 → ℝ) | IsFace {x : Fin 2 → ℝ | -x 0 ≤ 0 ∧ -x 1 ≤ 0} F} :
      Set (Set (Fin 2 → ℝ))) = {F | IsFace quadrantFinTwo F} from rfl, hset]
  have h0_H₁ : (0 : Fin 2 → ℝ) ∈ H₁ := by simp [H₁, quadrantRow_apply]
  have h0_H₂ : (0 : Fin 2 → ℝ) ∈ H₂ := by simp [H₂, quadrantRow_apply]
  have h0_Q : (0 : Fin 2 → ℝ) ∈ quadrantFinTwo := by simp [quadrantFinTwo]
  have he₀_H₁ : (![1, 0] : Fin 2 → ℝ) ∈ H₁ := by simp [H₁, quadrantRow_apply, Fin.forall_fin_two]
  have he₁_H₂ : (![0, 1] : Fin 2 → ℝ) ∈ H₂ := by simp [H₂, quadrantRow_apply, Fin.forall_fin_two]
  have h11_Q : (![1, 1] : Fin 2 → ℝ) ∈ quadrantFinTwo := by simp [quadrantFinTwo]
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · intro h; rw [mem_singleton_iff] at h
    have hm : (![1, 1] : Fin 2 → ℝ) ∈ H₂ := h.symm ▸ h11_Q
    have := hm.2 0 rfl; simp [quadrantRow_apply] at this
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm : (![1, 0] : Fin 2 → ℝ) ∈ H₂ := h ▸ he₀_H₁
      have := hm.2 0 rfl; simp [quadrantRow_apply] at this
    · have hm : (![1, 1] : Fin 2 → ℝ) ∈ H₁ := h.symm ▸ h11_Q
      have := hm.2 1 rfl; simp [quadrantRow_apply] at this
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm : (![1, 0] : Fin 2 → ℝ) ∈ ({0} : Set (Fin 2 → ℝ)) := h.symm ▸ he₀_H₁
      have := congrFun (mem_singleton_iff.mp hm) 0; norm_num at this
    · have hm : (![0, 1] : Fin 2 → ℝ) ∈ ({0} : Set (Fin 2 → ℝ)) := h.symm ▸ he₁_H₂
      have := congrFun (mem_singleton_iff.mp hm) 1; norm_num at this
    · have hm : (![1, 1] : Fin 2 → ℝ) ∈ ({0} : Set (Fin 2 → ℝ)) := h.symm ▸ h11_Q
      have := congrFun (mem_singleton_iff.mp hm) 0; norm_num at this
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ notMem_empty (0 : Fin 2 → ℝ) (h ▸ mem_singleton 0),
      fun h ↦ notMem_empty (0 : Fin 2 → ℝ) (h ▸ h0_H₁),
      fun h ↦ notMem_empty (0 : Fin 2 → ℝ) (h ▸ h0_H₂),
      fun h ↦ notMem_empty (0 : Fin 2 → ℝ) (h ▸ h0_Q)⟩

end QuadrantWitness

end Convex
