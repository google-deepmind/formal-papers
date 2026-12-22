/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.SphericalLink
public import PaperLib.Geometry.Convex.VenkovMcMullenFdn.SymmetryBelts

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Face-to-Face Lattice Tilings from the Venkov--McMullen Conditions

This module completes the unconditional sufficiency direction of the Venkov--McMullen
characterization of parallelohedra under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), proving that every convex polytope satisfying the Venkov--McMullen conditions
in a finite-dimensional real inner product space admits a face-to-face lattice tiling:

1. **Centered parallelohedra (`isFaceToFaceLatticeTiling_facetLattice`)**: when `P` satisfies
   `Convex.IsParallelohedron P` and `-P = P`, the global bijectivity of the developing map
   `devMap P : GluedComplex P → E` shows directly that the facet-center submodule
   `facetLattice P` is a discrete full-rank `ℤ`-lattice and that `{ℓ +ᵥ P | ℓ ∈ facetLattice P}`
   is a face-to-face lattice tiling of `E` in every dimension.
2. **General Venkov--McMullen sufficiency
   (`exists_isFaceToFaceLatticeTiling_of_isParallelohedron`)**: translating any parallelohedron
   `P` by `-Convex.symmetryCenter P` reduces to the centered case and yields a discrete full-rank
   lattice `L : Submodule ℤ E` with `Convex.IsFaceToFaceLatticeTiling P L`.
3. **Equivalence with `SymmetryBelts.SatisfiesVenkovMcMullenConditions`**: proves
   `satisfiesVenkovMcMullenConditions_iff_isParallelohedron` and derives
   `exists_isFaceToFaceLatticeTiling_of_venkovMcMullen`.
4. **Translational tiling and fundamental-domain corollaries**: derives
   `isTranslationalTile_of_isParallelohedron`,
   `isTranslationalTile_of_venkovMcMullen`, and
   `exists_isFaceToFaceLatticeTiling_and_fundamentalDomain`.

## Main results

- `PaperLib.Geometry.Convex.Parallelohedron.isFaceToFaceLatticeTiling_facetLattice`
- `PaperLib.Geometry.Convex.Parallelohedron.isFaceToFaceLatticeTiling_vadd`
- `PaperLib.Geometry.Convex.Parallelohedron.isParallelohedron_vadd`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_isFaceToFaceLatticeTiling_of_isParallelohedron`
- `PaperLib.Geometry.Convex.Parallelohedron.satisfiesVenkovMcMullenConditions_iff_isParallelohedron`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_isFaceToFaceLatticeTiling_of_venkovMcMullen`
- `PaperLib.Geometry.Convex.Parallelohedron.isTranslationalTile_of_isParallelohedron`
- `PaperLib.Geometry.Convex.Parallelohedron.isTranslationalTile_of_venkovMcMullen`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_isFaceToFaceLatticeTiling_and_fundamentalDomain`

## References

- B. A. Venkov, *On a class of Euclidean polyhedra*, Vestnik Leningrad. Univ. Ser. Mat. Fiz. Him.
  **9** (1954), 11--31.
- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121.
- P. M. Gruber and C. G. Lekkerkerker, *Geometry of Numbers*, 2nd ed., North-Holland, 1987,
  Section 32.2.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).

## Tags

parallelohedron, face-to-face lattice tiling, Venkov-McMullen theorem, translational tiling,
convex polytope
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Face-to-Face Lattice Tiling for Centered Parallelohedra -/

section CenteredLatticeTiling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma interior_vadd_eq (v : E) (S : Set E) :
    interior (v +ᵥ S) = v +ᵥ interior S := by
  have h1 : v +ᵥ S = (Homeomorph.addLeft v) '' S := rfl
  have h2 : v +ᵥ interior S = (Homeomorph.addLeft v) '' interior S := rfl
  rw [h1, h2, (Homeomorph.addLeft v).image_interior]

private lemma face_eq_of_subset_finrank_eq {P K H : Set E}
    (hK : Convex.IsFace P K) (hH : Convex.IsFace P H)
    (hKne : K.Nonempty) (hKH : K ⊆ H)
    (hdim : Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ (vectorSpan ℝ H)) :
    K = H := by
  have hspan : vectorSpan ℝ K = vectorSpan ℝ H :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hKH) hdim
  obtain ⟨u, hK_eq⟩ := (Convex.isFace_iff_exists_supportFaceSet hKne).mp hK
  refine Subset.antisymm hKH fun z hzH ↦ ?_
  obtain ⟨x₀, hx₀K⟩ := hKne
  have hu_orth : u ∈ (vectorSpan ℝ K)ᗮ :=
    Convex.normalCone_subset_orthogonal_vectorSpan P K (by rw [Convex.mem_normalCone_iff, ← hK_eq])
  have hzx₀ : z - x₀ ∈ vectorSpan ℝ K := by
    rw [hspan]
    exact vsub_mem_vectorSpan ℝ hzH (hKH hx₀K)
  have hinner : ⟪z - x₀, u⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ K) u).mp hu_orth _ hzx₀
  rw [hK_eq, Convex.mem_supportFaceSet_iff]
  refine ⟨hH.subset hzH, fun y hyP ↦ ?_⟩
  have hmax : ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x₀, u⟫ := by
    rw [hK_eq, Convex.mem_supportFaceSet_iff] at hx₀K
    exact hx₀K.2
  have hzeq : ⟪z, u⟫ = ⟪x₀, u⟫ := by
    rw [inner_sub_left] at hinner
    linarith
  rw [hzeq]
  exact hmax y hyP

private lemma isFace_vadd_iff (v : E) (P F : Set E) :
    Convex.IsFace (v +ᵥ P) (v +ᵥ F) ↔ Convex.IsFace P F := by
  by_cases hFne : F.Nonempty
  · have hne' : (v +ᵥ F).Nonempty := hFne.image _
    rw [Convex.isFace_iff_exists_supportFaceSet hne', Convex.isFace_iff_exists_supportFaceSet hFne]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [Convex.supportFaceSet_vadd] at hu
      simpa [neg_vadd_vadd] using congrArg ((-v) +ᵥ ·) hu
    · rintro ⟨u, rfl⟩
      exact ⟨u, (Convex.supportFaceSet_vadd P v u).symm⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hFne
    subst hFne
    simp [isExposed_empty]

/-- **Centered Venkov--McMullen sufficiency**: if `P` is a centered parallelohedron (`-P = P`) in
a finite-dimensional real inner product space `E`, then `P` tiles `E` face-to-face along its
facet-center lattice `facetLattice P`. -/
theorem isFaceToFaceLatticeTiling_facetLattice {P : Set E}
    (hP : Convex.IsParallelohedron P) (hneg : -P = P) :
    Convex.IsFaceToFaceLatticeTiling P (facetLattice P) := by
  have hbij := devMap_bijective hP hneg
  have hcov : (⋃ ℓ : facetLattice P, (ℓ : E) +ᵥ P) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨q, hq⟩ := hbij.2 y
    refine GluedComplex.ind (motive := fun q ↦ devMap P q = y →
      ∃ ℓ : facetLattice P, y ∈ (ℓ : E) +ᵥ P) (fun ℓ x hqx ↦ ?_) q hq
    refine ⟨ℓ.val, ⟨x.val, x.property, ?_⟩⟩
    simpa [devMap_gluedMk] using hqx
  have hdisj : ∀ ℓ₁ ∈ facetLattice P, ∀ ℓ₂ ∈ facetLattice P, ℓ₁ ≠ ℓ₂ →
      Disjoint (interior (ℓ₁ +ᵥ P)) (interior (ℓ₂ +ᵥ P)) := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [interior_vadd_eq, Set.mem_vadd_set] at hy₁ hy₂
    obtain ⟨x₁, hx₁, hxy₁⟩ := hy₁
    obtain ⟨x₂, hx₂, hxy₂⟩ := hy₂
    let a : DiscreteLattice P × P := (⟨⟨ℓ₁, h₁⟩⟩, ⟨x₁, interior_subset hx₁⟩)
    let b : DiscreteLattice P × P := (⟨⟨ℓ₂, h₂⟩⟩, ⟨x₂, interior_subset hx₂⟩)
    have hdev : devMap P (gluedMk a.1 a.2) = devMap P (gluedMk b.1 b.2) := by
      simp only [devMap_gluedMk, a, b]
      exact hxy₁.trans hxy₂.symm
    have hmk : gluedMk a.1 a.2 = gluedMk b.1 b.2 := hbij.1 hdev
    have hab : a = b := eq_of_gluedMk_eq_of_mem_interior hP hneg hx₁ hmk
    exact hne (congrArg (fun p : DiscreteLattice P × P ↦ (p.1.val : E)) hab)
  have hdisc : DiscreteTopology (facetLattice P) := by
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior 0 (zero_mem_interior_of_neg_eq hP hneg)
    rw [discreteTopology_iff_isOpen_singleton]
    intro ℓ₀
    have hball_eq : ({ℓ₀} : Set (facetLattice P)) =
        Subtype.val ⁻¹' Metric.ball (ℓ₀ : E) r := by
      ext ℓ
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      constructor
      · rintro rfl; simpa using hr_pos
      · intro hlt
        by_contra hne
        have hdiff_ne : (ℓ : E) - (ℓ₀ : E) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)
        have hdiff_mem : (ℓ : E) - (ℓ₀ : E) ∈ facetLattice P :=
          (facetLattice P).sub_mem ℓ.property ℓ₀.property
        have hdj := hdisj 0 (facetLattice P).zero_mem ((ℓ : E) - (ℓ₀ : E)) hdiff_mem hdiff_ne.symm
        have h1 : (ℓ : E) - (ℓ₀ : E) ∈ interior ((0 : E) +ᵥ P) := by
          rw [zero_vadd]
          exact hr_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
        have h2 : (ℓ : E) - (ℓ₀ : E) ∈ interior (((ℓ : E) - (ℓ₀ : E)) +ᵥ P) := by
          rw [interior_vadd_eq]
          exact ⟨0, zero_mem_interior_of_neg_eq hP hneg, by simp⟩
        exact Set.disjoint_left.mp hdj h1 h2
    rw [hball_eq]
    exact Metric.isOpen_ball.preimage continuous_subtypeVal
  have hlat : IsZLattice ℝ (facetLattice P) := by
    refine ⟨?_⟩
    by_contra hne
    have horth : (Submodule.span ℝ ((facetLattice P : Submodule ℤ E) : Set E))ᗮ ≠ ⊥ := by
      intro hbot
      exact hne ((Submodule.orthogonal_eq_bot_iff).mp hbot)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
    let u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hu_orth : u ∈ (Submodule.span ℝ ((facetLattice P : Submodule ℤ E) : Set E))ᗮ :=
      Submodule.smul_mem _ _ hv_mem
    obtain ⟨R₀, hR₀⟩ := hP.isPolytope.isCompact.isBounded.subset_closedBall (0 : E)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcov_u : (2 * R) • u ∈ ⋃ ℓ : facetLattice P, (ℓ : E) +ᵥ P := by
      rw [hcov]; trivial
    rcases Set.mem_iUnion.mp hcov_u with ⟨ℓ, x, hxP, hsum⟩
    have hℓ_orth : ⟪(ℓ : E), u⟫ = 0 :=
      (Submodule.mem_orthogonal _ u).mp hu_orth (ℓ : E) (Submodule.subset_span ℓ.property)
    have hx_le : ‖x‖ ≤ R := by
      have hx0 : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hxP
      exact hx0.trans (le_max_left _ _)
    have hinner : ⟪(2 * R) • u, u⟫ = ⟪x, u⟫ := by
      have h1 : ⟪(ℓ : E) + x, u⟫ = ⟪(2 * R) • u, u⟫ := congrArg (⟪·, u⟫) hsum
      rw [inner_add_left, hℓ_orth, zero_add] at h1
      exact h1.symm
    have hlhs : ⟪(2 * R) • u, u⟫ = 2 * R := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hrhs : ⟪x, u⟫ ≤ R :=
      (real_inner_le_norm x u).trans (by rw [hu_norm, mul_one]; exact hx_le)
    linarith
  refine ⟨hdisc, hlat, hcov, hdisj, ?_⟩
  intro ℓ hℓ hne
  let I : Set E := P ∩ (ℓ +ᵥ P)
  have hI_conv : Convex ℝ I := hP.isPolytope.convex.inter (hP.isPolytope.convex.vadd ℓ)
  have hface_sub : ∀ y ∈ I, Convex.minimalFace P y = ℓ +ᵥ Convex.minimalFace P (y - ℓ) ∧
      Convex.minimalFace P y ⊆ I := by
    intro y hy
    have hyP : y ∈ P := hy.1
    have hyℓP : y - ℓ ∈ P := by
      rcases hy.2 with ⟨x, hxP, hxy⟩
      have hxeq : x = y - ℓ := eq_sub_of_add_eq' hxy
      rwa [← hxeq]
    let a : DiscreteLattice P × P := (0, ⟨y, hyP⟩)
    let b : DiscreteLattice P × P := (⟨⟨ℓ, hℓ⟩⟩, ⟨y - ℓ, hyℓP⟩)
    have hdev : devMap P (gluedMk a.1 a.2) = devMap P (gluedMk b.1 b.2) := by
      simp [devMap_gluedMk, a, b]
    have hgen : Relation.EqvGen (FacetStep P) a b :=
      gluedMk_eq_iff_eqvGen.mp (hbij.1 hdev)
    have hmf := eqvGen_facetStep_minimalFace_eq hP hneg hgen
    simp only [a, b, DiscreteLattice.val_zero, Submodule.coe_zero, zero_vadd] at hmf
    refine ⟨hmf, fun z hz ↦ ⟨Convex.minimalFace_subset (Convex.isFace_self P) hyP hz, ?_⟩⟩
    rw [hmf] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, Convex.minimalFace_subset (Convex.isFace_self P) hyℓP hw, rfl⟩
  let S : Set (Set E) := {K | ∃ y ∈ I, K = Convex.minimalFace P y}
  have hS_fin : S.Finite := by
    refine hP.isPolytope.finite_faces.subset ?_
    rintro K ⟨y, hy, rfl⟩
    exact Convex.isFace_minimalFace hP.isPolytope hy.1
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨Convex.minimalFace P y, y, hy, rfl⟩
  obtain ⟨Kmax, hKmax_fin, hKmax_max⟩ :=
    Finset.exists_max_image hS_fin.toFinset (fun K : Set E ↦ Module.finrank ℝ (vectorSpan ℝ K))
      (hS_fin.toFinset_nonempty.mpr hS_ne)
  have hKmax_mem : Kmax ∈ S := hS_fin.mem_toFinset.mp hKmax_fin
  rcases hKmax_mem with ⟨y₀, hy₀I, rfl⟩
  have hI_eq : I = Convex.minimalFace P y₀ := by
    refine Subset.antisymm (fun z hzI ↦ ?_) (hface_sub y₀ hy₀I).2
    let m : E := (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • z
    have hmI : m ∈ I := hI_conv hy₀I hzI (by norm_num) (by norm_num) (by norm_num)
    have hH_face : Convex.IsFace P (Convex.minimalFace P m) :=
      Convex.isFace_minimalFace hP.isPolytope hmI.1
    have hm_combo₁ : (1 - (1 / 2 : ℝ)) • y₀ + (1 / 2 : ℝ) • z = m := by
      dsimp [m]; norm_num
    have hm_combo₂ : (1 - (1 / 2 : ℝ)) • z + (1 / 2 : ℝ) • y₀ = m := by
      dsimp [m]; norm_num; abel
    have hy₀_H : y₀ ∈ Convex.minimalFace P m :=
      hH_face.mem_left_of_open_combo hy₀I.1 hzI.1 (t := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        (hm_combo₁.symm ▸ Convex.mem_minimalFace P m)
    have hz_H : z ∈ Convex.minimalFace P m :=
      hH_face.mem_left_of_open_combo hzI.1 hy₀I.1 (t := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        (hm_combo₂.symm ▸ Convex.mem_minimalFace P m)
    have hsub : Convex.minimalFace P y₀ ⊆ Convex.minimalFace P m :=
      Convex.minimalFace_subset hH_face hy₀_H
    have hle : Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P y₀)) ≤
        Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P m)) :=
      Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    have hge : Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P m)) ≤
        Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P y₀)) :=
      hKmax_max (Convex.minimalFace P m) (hS_fin.mem_toFinset.mpr ⟨m, hmI, rfl⟩)
    have hdim_eq : Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P y₀)) =
        Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P m)) := le_antisymm hle hge
    have hKH_eq : Convex.minimalFace P y₀ = Convex.minimalFace P m :=
      face_eq_of_subset_finrank_eq (Convex.isFace_minimalFace hP.isPolytope hy₀I.1)
        hH_face (Convex.minimalFace_nonempty P y₀) hsub hdim_eq
    rwa [hKH_eq]
  change Convex.IsFace P I ∧ Convex.IsFace (ℓ +ᵥ P) I
  refine ⟨hI_eq ▸ Convex.isFace_minimalFace hP.isPolytope hy₀I.1, ?_⟩
  rw [hI_eq, (hface_sub y₀ hy₀I).1, isFace_vadd_iff]
  have hy₀ℓP : y₀ - ℓ ∈ P := by
    rcases hy₀I.2 with ⟨x, hxP, hxy⟩
    have hxeq : x = y₀ - ℓ := eq_sub_of_add_eq' hxy
    rwa [← hxeq]
  exact Convex.isFace_minimalFace hP.isPolytope hy₀ℓP

end CenteredLatticeTiling

/-! ### 2. Translation Invariance and General Venkov--McMullen Sufficiency -/

section GeneralSufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma vadd_inter_vadd (v w : E) (P : Set E) :
    (v +ᵥ P) ∩ (w +ᵥ (v +ᵥ P)) = v +ᵥ (P ∩ (w +ᵥ P)) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa [add_assoc, add_left_comm, add_comm] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa [add_assoc, add_left_comm, add_comm] using h2

/-- Face-to-face lattice tiling is invariant under translating the tile `P`. -/
theorem isFaceToFaceLatticeTiling_vadd {P : Set E} {L : Submodule ℤ E} (v : E) :
    Convex.IsFaceToFaceLatticeTiling (v +ᵥ P) L ↔ Convex.IsFaceToFaceLatticeTiling P L := by
  have himp : ∀ (Q : Set E) (w : E),
      Convex.IsFaceToFaceLatticeTiling Q L → Convex.IsFaceToFaceLatticeTiling (w +ᵥ Q) L := by
    intro Q w ⟨hdisc, hlat, hcov, hdisj, hface⟩
    refine ⟨hdisc, hlat, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : (-w) +ᵥ x ∈ ⋃ ℓ : L, (ℓ : E) +ᵥ Q := by rw [hcov]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨ℓ, q, hqQ, hqeq⟩
      refine ⟨ℓ, w +ᵥ q, ⟨q, hqQ, rfl⟩, ?_⟩
      simp only [vadd_eq_add] at hqeq ⊢
      have := congrArg (w + ·) hqeq
      simpa [add_assoc, add_left_comm, add_comm] using this
    · intro ℓ₁ h₁ ℓ₂ h₂ hne
      rw [vadd_comm ℓ₁ w Q, vadd_comm ℓ₂ w Q, interior_vadd_eq w (ℓ₁ +ᵥ Q),
        interior_vadd_eq w (ℓ₂ +ᵥ Q)]
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy₁, rfl⟩ ⟨z, hz₂, heq⟩
      have hyz : z = y := by simpa [vadd_eq_add] using heq
      subst hyz
      exact Set.disjoint_left.mp (hdisj ℓ₁ h₁ ℓ₂ h₂ hne) hy₁ hz₂
    · intro ℓ hℓ hne
      rw [vadd_inter_vadd] at hne ⊢
      have hne' : (Q ∩ (ℓ +ᵥ Q)).Nonempty := by
        rcases hne with ⟨_, y, hy, rfl⟩
        exact ⟨y, hy⟩
      have hf := hface ℓ hℓ hne'
      refine ⟨(isFace_vadd_iff w Q _).mpr hf.1, ?_⟩
      rw [vadd_comm ℓ w Q]
      exact (isFace_vadd_iff w (ℓ +ᵥ Q) _).mpr hf.2
  exact ⟨fun h ↦ by simpa [neg_vadd_vadd] using himp (v +ᵥ P) (-v) h, himp P v⟩

omit [FiniteDimensional ℝ E] in
private lemma isPolytope_vadd {Q : Set E} (hQ : Convex.IsPolytope Q) (w : E) :
    Convex.IsPolytope (w +ᵥ Q) := by
  classical
  rcases hQ with ⟨s, hs⟩
  refine ⟨s.image (w + ·), ?_⟩
  rw [Finset.coe_image]
  have himg : (w + ·) '' (s : Set E) = (AffineEquiv.constVAdd ℝ E w).toAffineMap '' (s : Set E) :=
    rfl
  rw [himg, ← AffineMap.image_convexHull, hs]
  rfl

/-- The parallelohedron property `Convex.IsParallelohedron` is invariant under translation. -/
theorem isParallelohedron_vadd {P : Set E} (v : E) :
    Convex.IsParallelohedron (v +ᵥ P) ↔ Convex.IsParallelohedron P := by
  have himp : ∀ (Q : Set E) (w : E),
      Convex.IsParallelohedron Q → Convex.IsParallelohedron (w +ᵥ Q) := by
    intro Q w hQ
    have hpoly : Convex.IsPolytope (w +ᵥ Q) := isPolytope_vadd hQ.isPolytope w
    have hint : (interior (w +ᵥ Q)).Nonempty := by
      rw [interior_vadd_eq]
      obtain ⟨x, hx⟩ := hQ.nonempty_interior
      exact ⟨w +ᵥ x, x, hx, rfl⟩
    have hsym : PaperLib.Convex.IsCentrallySymmetric (w +ᵥ Q) :=
      (PaperLib.Convex.isCentrallySymmetric_vadd_iff w Q).mpr hQ.isCentrallySymmetric
    have hfacSym : ∀ F : Set E, Convex.IsFacet (w +ᵥ Q) F →
        PaperLib.Convex.IsCentrallySymmetric F := by
      intro F hF
      have hF' : Convex.IsFacet Q ((-w) +ᵥ F) := by
        rwa [← Convex.isFacet_vadd w, vadd_neg_vadd]
      have hsym' := hQ.facet_isCentrallySymmetric hF'
      simpa [vadd_neg_vadd] using
        (PaperLib.Convex.isCentrallySymmetric_vadd_iff w ((-w) +ᵥ F)).mpr hsym'
    refine ⟨hpoly, hint, hsym, hfacSym, fun G hG ↦ ?_⟩
    have hG' : Convex.IsSubfacet Q ((-w) +ᵥ G) := by
      rwa [← Convex.isSubfacet_vadd w, vadd_neg_vadd]
    have hbelt_w := Convex.belt_eq_setOf_isFacet_vectorSpan_le hpoly hint hfacSym hG
    have hbelt_Q := Convex.belt_eq_setOf_isFacet_vectorSpan_le hQ.isPolytope hQ.nonempty_interior
      (fun F hF ↦ hQ.facet_isCentrallySymmetric hF) hG'
    have hcard : (Convex.belt (w +ᵥ Q) G).ncard = (Convex.belt Q ((-w) +ᵥ G)).ncard := by
      rw [hbelt_w, hbelt_Q]
      have hbij : Set.BijOn (fun F : Set E ↦ (-w) +ᵥ F)
          {F : Set E | Convex.IsFacet (w +ᵥ Q) F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F}
          {F : Set E | Convex.IsFacet Q F ∧ vectorSpan ℝ ((-w) +ᵥ G) ≤ vectorSpan ℝ F} := by
        refine ⟨fun F ⟨hF, hle⟩ ↦ ?_, fun F₁ _ F₂ _ heq ↦ ?_, fun F ⟨hF, hle⟩ ↦ ?_⟩
        · refine ⟨by rwa [← Convex.isFacet_vadd w, vadd_neg_vadd], ?_⟩
          simpa [vectorSpan_vadd] using hle
        · simpa [vadd_neg_vadd] using congrArg (w +ᵥ ·) heq
        · refine ⟨w +ᵥ F, ⟨(Convex.isFacet_vadd w Q F).mpr hF, ?_⟩, neg_vadd_vadd w F⟩
          simpa [vectorSpan_vadd] using hle
      exact hbij.ncard_eq
    rw [hcard]
    exact hQ.belt_ncard_eq_four_or_six hG'
  exact ⟨fun h ↦ by simpa [neg_vadd_vadd] using himp (v +ᵥ P) (-v) h, himp P v⟩

/-- **Venkov--McMullen Sufficiency Theorem** (Venkov 1954; McMullen 1980): every parallelohedron
`P` in a finite-dimensional real inner product space `E` tiles `E` face-to-face along a discrete
full-rank `ℤ`-lattice `L : Submodule ℤ E`. -/
theorem exists_isFaceToFaceLatticeTiling_of_isParallelohedron {P : Set E}
    (hP : Convex.IsParallelohedron P) :
    ∃ L : Submodule ℤ E, Convex.IsFaceToFaceLatticeTiling P L := by
  let c : E := Convex.symmetryCenter P
  let P₀ : Set E := (-c) +ᵥ P
  have hP₀ : Convex.IsParallelohedron P₀ := (isParallelohedron_vadd (-c)).mpr hP
  have hneg : -P₀ = P₀ := by
    ext x
    simp only [P₀, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    have h1 : c + (-x) ∈ P ↔ 2 • c - (c + (-x)) ∈ P := by
      constructor
      · intro h; exact Convex.two_smul_symmetryCenter_sub_mem hP.isCentrallySymmetric h
      · intro h
        have := Convex.two_smul_symmetryCenter_sub_mem hP.isCentrallySymmetric h
        convert this using 1; abel
    have h2 : 2 • c - (c + (-x)) = c + x := by rw [two_smul]; abel
    rwa [h2] at h1
  refine ⟨facetLattice P₀, ?_⟩
  have htile₀ := isFaceToFaceLatticeTiling_facetLattice hP₀ hneg
  simpa [P₀, vadd_neg_vadd] using (isFaceToFaceLatticeTiling_vadd c).mpr htile₀

end GeneralSufficiency

/-! ### 3. Equivalence with `SymmetryBelts.SatisfiesVenkovMcMullenConditions` -/

section SymmetryBeltsBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isConvexPolytope_iff_isPolytope (P : Set E) :
    VenkovMcMullenFdn.SymmetryBelts.IsConvexPolytope P ↔ Convex.IsPolytope P := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma isCentrallySymmetric_sb_iff (S : Set E) :
    VenkovMcMullenFdn.SymmetryBelts.IsCentrallySymmetric S ↔
      PaperLib.Convex.IsCentrallySymmetric S := by
  rw [PaperLib.Convex.isCentrallySymmetric_iff_forall]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x hx ↦ ?_⟩
    have h1 : (2 : ℝ) • c - x ∈ S := (hc x).mp hx
    convert h1 using 1
    rw [two_smul, two_smul]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x ↦ ?_⟩
    have hmem : ∀ y, y ∈ S → (2 : ℝ) • c - y ∈ S := fun y hy ↦ by
      have h1 := hc y hy
      convert h1 using 1
      rw [two_smul, two_smul]
    exact ⟨hmem x, fun h ↦ by
      have h2 := hmem _ h
      have hinv : (2 : ℝ) • c - ((2 : ℝ) • c - x) = x := by abel
      exact hinv ▸ h2⟩

private lemma isProperExposedFace_iff {P F : Set E}
    (hPint : (interior P).Nonempty) :
    VenkovMcMullenFdn.SymmetryBelts.IsProperExposedFace P F ↔
      Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P := by
  constructor
  · rintro ⟨u, α, ⟨hu_ne, hle, x₀, hx₀P, hx₀_eq⟩, rfl⟩
    have hFeq : VenkovMcMullenFdn.SymmetryBelts.exposedFace P u α =
        Convex.supportFaceSet P u := by
      ext x
      change (x ∈ P ∧ ⟪u, x⟫ = α) ↔ x ∈ P ∧ ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫
      constructor
      · rintro ⟨hxP, hxα⟩
        exact ⟨hxP, fun y hyP ↦ by
          rw [real_inner_comm u y, real_inner_comm u x, hxα]; exact hle y hyP⟩
      · rintro ⟨hxP, hmax⟩
        refine ⟨hxP, le_antisymm (hle x hxP) ?_⟩
        rw [← hx₀_eq, real_inner_comm x u, real_inner_comm x₀ u]
        exact hmax x₀ hx₀P
    rw [hFeq]
    refine ⟨Convex.isFace_supportFaceSet P u, ⟨x₀, by rw [← hFeq]; exact ⟨hx₀P, hx₀_eq⟩⟩, ?_⟩
    intro heq
    obtain ⟨y₀, hy₀⟩ := hPint
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
    have hy₀_mem : y₀ ∈ Convex.supportFaceSet P u := heq.symm ▸ interior_subset hy₀
    have hstep_mem : y₀ + (r / (2 * ‖u‖)) • u ∈ P := by
      refine interior_subset (hr_ball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (by positivity)]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      calc
        r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp
        _ < r := half_lt_self hr_pos
    have hle' := hy₀_mem.2 _ hstep_mem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle'
    have hpos : 0 < r / (2 * ‖u‖) * ‖u‖ ^ 2 := by
      have : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      positivity
    linarith
  · rintro ⟨hF, hFne, hFneP⟩
    obtain ⟨u, hFeq⟩ := (Convex.isFace_iff_exists_supportFaceSet hFne).mp hF
    have hu_ne : u ≠ 0 := by
      rintro rfl
      rw [Convex.supportFaceSet_zero] at hFeq
      exact hFneP hFeq
    obtain ⟨x₀, hx₀F⟩ := hFne
    have hx₀_sf : x₀ ∈ Convex.supportFaceSet P u := hFeq ▸ hx₀F
    refine ⟨u, ⟪u, x₀⟫, ⟨hu_ne, fun x hxP ↦ ?_, x₀, hx₀_sf.1, rfl⟩, ?_⟩
    · rw [real_inner_comm x u, real_inner_comm x₀ u]
      exact hx₀_sf.2 x hxP
    · rw [hFeq]
      ext x
      change (x ∈ P ∧ ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫) ↔ x ∈ P ∧ ⟪u, x⟫ = ⟪u, x₀⟫
      constructor
      · rintro ⟨hxP, hmax⟩
        refine ⟨hxP, le_antisymm ?_ ?_⟩
        · rw [real_inner_comm x u, real_inner_comm x₀ u]; exact hx₀_sf.2 x hxP
        · rw [real_inner_comm x u, real_inner_comm x₀ u]; exact hmax x₀ hx₀_sf.1
      · rintro ⟨hxP, heq⟩
        exact ⟨hxP, fun y hyP ↦ by
          rw [real_inner_comm u x, heq, real_inner_comm x₀ u]; exact hx₀_sf.2 y hyP⟩

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_eq_top_of_int {P : Set E} (hPint : (interior P).Nonempty) :
    vectorSpan ℝ P = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hPint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  rw [eq_top_iff]
  intro v _
  by_cases hv : v = 0
  · subst hv; exact Submodule.zero_mem _
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := r / (2 * ‖v‖)
    have ht : 0 < t := by positivity
    have hx1 : x₀ + t • v ∈ P := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      calc
        t * ‖v‖ = r / 2 := by dsimp [t]; field_simp
        _ < r := half_lt_self hr
    have htv : t • v ∈ vectorSpan ℝ P := by
      have := vsub_mem_vectorSpan ℝ hx1 (interior_subset hx₀)
      simpa using this
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ htv

private lemma isFacet_sb_iff {P F : Set E} (hPint : (interior P).Nonempty) :
    VenkovMcMullenFdn.SymmetryBelts.IsFacet P F ↔ Convex.IsFacet P F := by
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [vectorSpan_eq_top_of_int hPint, finrank_top]
  rw [Convex.isFacet_iff_finrank_vectorSpan, hdimP]
  constructor
  · rintro ⟨hprop, hdim⟩
    obtain ⟨hF, hFne, _⟩ := (isProperExposedFace_iff hPint).mp hprop
    exact ⟨hF, hFne, hdim⟩
  · rintro ⟨hF, hFne, hdim⟩
    refine ⟨(isProperExposedFace_iff hPint).mpr ⟨hF, hFne, fun heq ↦ ?_⟩, hdim⟩
    rw [heq, hdimP] at hdim
    omega

private lemma isRidge_sb_iff {P G : Set E} (hPint : (interior P).Nonempty) :
    VenkovMcMullenFdn.SymmetryBelts.IsRidge P G ↔ Convex.IsSubfacet P G := by
  have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [vectorSpan_eq_top_of_int hPint, finrank_top]
  rw [Convex.isSubfacet_iff, Convex.affineDim_def, Convex.affineDim_def, hdimP]
  constructor
  · rintro ⟨hprop, hdim⟩
    obtain ⟨hG, hGne, _⟩ := (isProperExposedFace_iff hPint).mp hprop
    exact ⟨hG, hGne, hdim⟩
  · rintro ⟨hG, hGne, hdim⟩
    refine ⟨(isProperExposedFace_iff hPint).mpr ⟨hG, hGne, fun heq ↦ ?_⟩, hdim⟩
    rw [heq, hdimP] at hdim
    omega

/-- **Equivalence of Venkov--McMullen predicates**: in any finite-dimensional real inner product
space, `SymmetryBelts.SatisfiesVenkovMcMullenConditions P` is equivalent to
`Convex.IsParallelohedron P`. -/
theorem satisfiesVenkovMcMullenConditions_iff_isParallelohedron {P : Set E} :
    VenkovMcMullenFdn.SymmetryBelts.SatisfiesVenkovMcMullenConditions P ↔
      Convex.IsParallelohedron P := by
  constructor
  · rintro ⟨⟨hP_sb, hPint⟩, hsym_sb, hfacSym_sb, hbelt_sb⟩
    have hP : Convex.IsPolytope P := (isConvexPolytope_iff_isPolytope P).mp hP_sb
    have hsym : PaperLib.Convex.IsCentrallySymmetric P :=
      (isCentrallySymmetric_sb_iff P).mp hsym_sb
    have hfacSym : ∀ F : Set E, Convex.IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F :=
      fun F hF ↦ (isCentrallySymmetric_sb_iff F).mp
        (hfacSym_sb F ((isFacet_sb_iff hPint).mpr hF))
    refine ⟨hP, hPint, hsym, hfacSym, fun G hG ↦ ?_⟩
    have hbelt_eq : Convex.belt P G = VenkovMcMullenFdn.SymmetryBelts.parallelBelt P G := by
      rw [Convex.belt_eq_setOf_isFacet_vectorSpan_le hP hPint hfacSym hG]
      ext F
      change (Convex.IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F) ↔
        VenkovMcMullenFdn.SymmetryBelts.IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F
      rw [isFacet_sb_iff hPint]
    rw [hbelt_eq]
    exact hbelt_sb G ((isRidge_sb_iff hPint).mpr hG)
  · rintro ⟨hP, hPint, hsym, hfacSym, hbelt⟩
    have hP_sb : VenkovMcMullenFdn.SymmetryBelts.IsConvexPolytope P :=
      (isConvexPolytope_iff_isPolytope P).mpr hP
    have hsym_sb : VenkovMcMullenFdn.SymmetryBelts.IsCentrallySymmetric P :=
      (isCentrallySymmetric_sb_iff P).mpr hsym
    have hfacSym_sb : VenkovMcMullenFdn.SymmetryBelts.HasCentrallySymmetricFacets P :=
      fun F hF ↦ (isCentrallySymmetric_sb_iff F).mpr
        (hfacSym F ((isFacet_sb_iff hPint).mp hF))
    refine ⟨⟨hP_sb, hPint⟩, hsym_sb, hfacSym_sb, fun G hG ↦ ?_⟩
    have hG' : Convex.IsSubfacet P G := (isRidge_sb_iff hPint).mp hG
    have hbelt_eq : VenkovMcMullenFdn.SymmetryBelts.parallelBelt P G = Convex.belt P G := by
      rw [Convex.belt_eq_setOf_isFacet_vectorSpan_le hP hPint hfacSym hG']
      ext F
      change (VenkovMcMullenFdn.SymmetryBelts.IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F) ↔
        Convex.IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F
      rw [isFacet_sb_iff hPint]
    rw [hbelt_eq]
    exact hbelt G hG'

/-- **Venkov--McMullen Sufficiency Theorem** (via
`SymmetryBelts.SatisfiesVenkovMcMullenConditions`): every convex polytope satisfying the
Venkov--McMullen conditions in a finite-dimensional real inner product space admits a
face-to-face lattice tiling. -/
theorem exists_isFaceToFaceLatticeTiling_of_venkovMcMullen {P : Set E}
    (hP : VenkovMcMullenFdn.SymmetryBelts.SatisfiesVenkovMcMullenConditions P) :
    ∃ L : Submodule ℤ E, Convex.IsFaceToFaceLatticeTiling P L :=
  exists_isFaceToFaceLatticeTiling_of_isParallelohedron
    (satisfiesVenkovMcMullenConditions_iff_isParallelohedron.mp hP)

end SymmetryBeltsBridge

/-! ### 4. Translational Tiling and Fundamental-Domain Corollaries -/

section TranslationalTilingCorollaries

/-- Every parallelohedron in `EuclideanSpace ℝ (Fin d)` is a translational tile
(`MeasureTheory.IsTranslationalTile`). -/
theorem isTranslationalTile_of_isParallelohedron {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsParallelohedron P) :
    MeasureTheory.IsTranslationalTile P := by
  obtain ⟨L, hL⟩ := exists_isFaceToFaceLatticeTiling_of_isParallelohedron hP
  exact hL.isTranslationalTile hP.isPolytope.convex hP.isPolytope.isCompact hP.nonempty_interior

/-- Every convex polytope in `EuclideanSpace ℝ (Fin d)` satisfying the Venkov--McMullen
conditions is a translational tile (`MeasureTheory.IsTranslationalTile`). -/
theorem isTranslationalTile_of_venkovMcMullen {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : VenkovMcMullenFdn.SymmetryBelts.SatisfiesVenkovMcMullenConditions P) :
    MeasureTheory.IsTranslationalTile P :=
  isTranslationalTile_of_isParallelohedron
    (satisfiesVenkovMcMullenConditions_iff_isParallelohedron.mp hP)

/-- Every parallelohedron in a finite-dimensional real inner product space equipped with an
additive Haar measure `μ` tiles space face-to-face along a discrete full-rank `ℤ`-lattice `L`
and serves as an additive fundamental domain for `L` with respect to `μ`. -/
theorem exists_isFaceToFaceLatticeTiling_and_fundamentalDomain {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {P : Set E} (hP : Convex.IsParallelohedron P) :
    ∃ L : Submodule ℤ E, Convex.IsFaceToFaceLatticeTiling P L ∧
      MeasureTheory.IsAddFundamentalDomain L P μ := by
  obtain ⟨L, hL⟩ := exists_isFaceToFaceLatticeTiling_of_isParallelohedron hP
  exact ⟨L, hL, hL.isAddFundamentalDomain μ hP.isPolytope.convex hP.isPolytope.isCompact⟩

end TranslationalTilingCorollaries

/-! ### 5. Non-Degenerate Sanity Example -/

example : ∃ L : Submodule ℤ ℝ, Convex.IsFaceToFaceLatticeTiling (Set.Icc (-1 : ℝ) 1) L := by
  have hpoly : Convex.IsPolytope (Set.Icc (-1 : ℝ) 1) := by
    refine ⟨{-1, 1}, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint : (interior (Set.Icc (-1 : ℝ) 1)).Nonempty :=
    ⟨0, by rw [interior_Icc]; norm_num⟩
  have hsym : PaperLib.Convex.IsCentrallySymmetric (Set.Icc (-1 : ℝ) 1) := by
    rw [PaperLib.Convex.isCentrallySymmetric_iff_forall]
    refine ⟨0, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
    simp only [smul_zero, zero_sub, Set.mem_Icc]
    constructor <;> linarith
  have hfac : ∀ F : Set ℝ, Convex.IsFacet (Set.Icc (-1 : ℝ) 1) F →
      PaperLib.Convex.IsCentrallySymmetric F := by
    intro F hF
    have hdimP : Module.finrank ℝ (vectorSpan ℝ (Set.Icc (-1 : ℝ) 1)) = 1 := by
      rw [vectorSpan_eq_top_of_int hint, finrank_top, Module.finrank_self]
    have hdimF : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by
      have := hF.finrank_vectorSpan; omega
    obtain ⟨x₀, hx₀⟩ := hF.nonempty
    have hFeq : F = {x₀} := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hx₀⟩
      have hsub : y - x₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hy hx₀
      have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hdimF
      rw [hbot, Submodule.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    rw [hFeq, PaperLib.Convex.isCentrallySymmetric_iff_forall]
    refine ⟨x₀, fun y hy ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at hy ⊢
    rw [hy, two_smul]; abel
  have hbelt : ∀ G : Set ℝ, Convex.IsSubfacet (Set.Icc (-1 : ℝ) 1) G →
      (Convex.belt (Set.Icc (-1 : ℝ) 1) G).ncard = 4 ∨
        (Convex.belt (Set.Icc (-1 : ℝ) 1) G).ncard = 6 := by
    intro G hG
    have hdimP : Convex.affineDim (Set.Icc (-1 : ℝ) 1) ≤ 1 := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_int hint, finrank_top, Module.finrank_self]
    exact (Convex.not_isSubfacet_of_affineDim_le_one hdimP hG).elim
  exact exists_isFaceToFaceLatticeTiling_of_isParallelohedron ⟨hpoly, hint, hsym, hfac, hbelt⟩

end PaperLib.Geometry.Convex.Parallelohedron
