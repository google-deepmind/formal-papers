module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopalComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Equivalence

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SideCollar
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Simplex

/-!
# Hyperplane-Slicing Stellar Equivalence and Common Arrangement Equivalence

This module proves that slicing a finite polytopal complex by a hyperplane preserves intrinsic
stellar equivalence of its face order complex (`PaperLib.stellarEquivalent_faceOrderComplex_slice`),
and deduces that any two finite geometric simplicial complexes in a finite-dimensional real normed
space with the same underlying space have intrinsically stellar equivalent face order complexes
(`PaperLib.stellarEquivalent_faceOrderComplex_of_same_space`).

## Main declarations

- `PaperLib.stellarEquivalent_faceOrderComplex_slice`: intrinsic stellar equivalence between the
  face order complex of `𝒞` and that of `slicePolytopalComplex 𝒞 g` over any infinite ambient
  vertex type.
- `PaperLib.stellarEquivalent_faceOrderComplex_of_same_space`: intrinsic stellar equivalence of
  the face order complexes of two finite geometric simplicial complexes in `E` with equal spaces.

## References

* Karim Adiprasito, Zuzana Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Topology
open TauCeti PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

namespace PaperLib

/-! ### 1. Intrinsic Stellar Equivalence Under Single-Hyperplane Slicing -/

section SlicingStellar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ballBoundary_map {ι κ : Type*} [DecidableEq κ]
    (D : PreAbstractSimplicialComplex ι) (m : ℕ) {f : ι → κ} (hf : Function.Injective f) :
    ballBoundary (D.map f) m = (ballBoundary D m).map f := by
  classical
  by_cases hm : m = 0
  · subst hm
    rw [ballBoundary_zero, ballBoundary_zero]
    ext σ; simp
  · rw [ballBoundary_of_ne_zero _ hm, ballBoundary_of_ne_zero _ hm]
    exact (PaperLib.PreAbstractSimplicialComplex.map_pseudomanifoldBoundary D m hf).symm

private lemma point_eq_simplex {κ : Type*} (v : κ) :
    point v = simplex {v} :=
  SetLike.ext fun σ ↦ by
    rw [mem_point, mem_simplex]
    refine ⟨fun h ↦ by rw [h]; exact ⟨Finset.singleton_nonempty v, Finset.Subset.rfl⟩,
      fun ⟨hne, hsub⟩ ↦ ?_⟩
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact False.elim (Finset.not_nonempty_empty hne)
    · rfl

private lemma map_sup_eq {κ : Type*} [DecidableEq κ] (f : κ → κ)
    (A B : PreAbstractSimplicialComplex κ) : (A ⊔ B).map f = A.map f ⊔ B.map f :=
  SetLike.ext fun σ ↦ by
    simp only [PreAbstractSimplicialComplex.mem_sup, mem_map_iff]
    constructor
    · rintro ⟨τ, hA | hB, rfl⟩
      · exact Or.inl ⟨τ, hA, rfl⟩
      · exact Or.inr ⟨τ, hB, rfl⟩
    · rintro (⟨τ, hA, rfl⟩ | ⟨τ, hB, rfl⟩)
      · exact ⟨τ, Or.inl hA, rfl⟩
      · exact ⟨τ, Or.inr hB, rfl⟩

private lemma map_disjJoin_eq {κ : Type*} [DecidableEq κ] (f : κ → κ)
    (A B : PreAbstractSimplicialComplex κ) :
    (disjJoin A B).map f = disjJoin (A.map f) (B.map f) :=
  SetLike.ext fun σ ↦ by
    simp only [mem_map_iff, mem_disjJoin_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rcases hτ with hA | hB | ⟨a, ha, b, hb, rfl⟩
      · exact Or.inl ⟨τ, hA, rfl⟩
      · exact Or.inr (Or.inl ⟨τ, hB, rfl⟩)
      · exact Or.inr (Or.inr ⟨a.image f, ⟨a, ha, rfl⟩, b.image f, ⟨b, hb, rfl⟩,
          (Finset.image_union _ _).symm⟩)
    · rintro (⟨τ, hA, rfl⟩ | ⟨τ, hB, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩)
      · exact ⟨τ, Or.inl hA, rfl⟩
      · exact ⟨τ, Or.inr (Or.inl hB), rfl⟩
      · exact ⟨a ∪ b, Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩), Finset.image_union _ _⟩

private lemma map_point_eq {κ : Type*} [DecidableEq κ] (f : κ → κ) (v : κ) :
    (point v).map f = point (f v) :=
  SetLike.ext fun σ ↦ by
    simp only [mem_map_iff, mem_point]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ by rw [← h2, h1, Finset.image_singleton],
      fun h ↦ ⟨{v}, rfl, by rw [h, Finset.image_singleton]⟩⟩

private lemma map_swap_eq_self {κ : Type*} [DecidableEq κ] {u v : κ}
    {A : PreAbstractSimplicialComplex κ}
    (hu : ({u} : Finset κ) ∉ A) (hv : ({v} : Finset κ) ∉ A) :
    A.map (Equiv.swap u v) = A := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_map_iff]
  have himg : ∀ τ ∈ A, τ.image (Equiv.swap u v) = τ := fun τ hτ ↦
    (Finset.image_congr (g := id) fun x hx ↦ Equiv.swap_apply_of_ne_of_ne
      (fun e ↦ hu (by rw [← e]; exact singleton_mem_of_mem hτ hx))
      (fun e ↦ hv (by rw [← e]; exact singleton_mem_of_mem hτ hx))).trans Finset.image_id
  exact ⟨fun ⟨τ, hτ, heq⟩ ↦ heq ▸ (himg τ hτ).symm ▸ hτ, fun hσ ↦ ⟨σ, hσ, himg σ hσ⟩⟩

/-- Single-cell splitting step: replacing a minimum-dimension remaining split cell `C ∈ S` by its
three pieces `C⁺, C⁻, C⁰` preserves intrinsic stellar equivalence of the embedded face order
complex. -/
private lemma singleCell_slice_stellarEquivalent
    {κ : Type*} [DecidableEq κ] [Infinite κ]
    {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞) (g : E →ᴬ[ℝ] ℝ)
    {S : Set (Set E)} (hS : S ⊆ {C ∈ 𝒞 | IsSplitBy C g}) (hup : UpwardDim 𝒞 g S)
    {C : Set E} (hCS : C ∈ S)
    (hmin : ∀ D ∈ S,
      Module.finrank ℝ (affineSpan ℝ C).direction ≤ Module.finrank ℝ (affineSpan ℝ D).direction)
    (emb : Set E ↪ κ) :
    StellarEquivalent ((faceOrderComplex (partialSlice 𝒞 g S)).map emb)
      ((faceOrderComplex (partialSlice 𝒞 g (S \ {C}))).map emb) := by
  classical
  have hC : C ∈ 𝒞 := (hS hCS).1
  have hsC : IsSplitBy C g := (hS hCS).2
  have hCpoly := h𝒞.isConvexPolyhedron C hC
  have hCcpt := h𝒞.isCompact C hC
  set P0 := partialSlice 𝒞 g S
  set P1 := partialSlice 𝒞 g (S \ {C})
  set Cpos := slicePos C g
  set Cneg := sliceNeg C g
  set Czero := sliceZero C g
  have hC_mem : C ∈ P0 := Or.inl (Or.inr hCS)
  have hCpos_not : Cpos ∉ P0 := by
    rintro ((⟨h0, -⟩ | h0) | hpiece)
    · exact slicePos_notMem h𝒞 hC hsC h0
    · exact slicePos_notMem h𝒞 hC hsC (hS h0).1
    · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, heq | heq | heq⟩ := mem_iUnion₂.mp hpiece
      · have h0eq : Czero = sliceZero D g := by
          ext x
          exact ⟨fun ⟨hxC, hgx⟩ ↦ ⟨(by rw [← heq]; exact ⟨hxC, hgx.ge⟩ : x ∈ slicePos D g).1, hgx⟩,
            fun ⟨hxD, hgx⟩ ↦ ⟨(by rw [heq]; exact ⟨hxD, hgx.ge⟩ : x ∈ Cpos).1, hgx⟩⟩
        have h1 := eq_of_sliceZero_subset_inter h𝒞 hC hD𝒞 hsC
          (fun _ hx ↦ (show _ ∈ sliceZero D g from h0eq ▸ hx).1)
        have h2 := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD
          (fun _ hx ↦ (show _ ∈ Czero from h0eq.symm ▸ hx).1)
        exact hDnS ((Subset.antisymm h1 h2) ▸ hCS)
      · exact slicePos_ne_sliceNeg hsC heq
      · exact slicePos_ne_sliceZero hsC heq
  have hCneg_not : Cneg ∉ P0 := by
    rintro ((⟨h0, -⟩ | h0) | hpiece)
    · exact sliceNeg_notMem h𝒞 hC hsC h0
    · exact sliceNeg_notMem h𝒞 hC hsC (hS h0).1
    · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, heq | heq | heq⟩ := mem_iUnion₂.mp hpiece
      · exact slicePos_ne_sliceNeg hsD heq.symm
      · have h0eq : Czero = sliceZero D g := by
          ext x
          exact ⟨fun ⟨hxC, hgx⟩ ↦ ⟨(by rw [← heq]; exact ⟨hxC, hgx.le⟩ : x ∈ sliceNeg D g).1, hgx⟩,
            fun ⟨hxD, hgx⟩ ↦ ⟨(by rw [heq]; exact ⟨hxD, hgx.le⟩ : x ∈ Cneg).1, hgx⟩⟩
        have h1 := eq_of_sliceZero_subset_inter h𝒞 hC hD𝒞 hsC
          (fun _ hx ↦ (show _ ∈ sliceZero D g from h0eq ▸ hx).1)
        have h2 := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD
          (fun _ hx ↦ (show _ ∈ Czero from h0eq.symm ▸ hx).1)
        exact hDnS ((Subset.antisymm h1 h2) ▸ hCS)
      · exact sliceNeg_ne_sliceZero hsC heq
  have hCzero_not : Czero ∉ P0 := by
    rintro ((⟨h0, -⟩ | h0) | hpiece)
    · exact sliceZero_notMem h𝒞 hC hsC h0
    · exact sliceZero_notMem h𝒞 hC hsC (hS h0).1
    · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, heq | heq | heq⟩ := mem_iUnion₂.mp hpiece
      · exact slicePos_ne_sliceZero hsD heq.symm
      · exact sliceNeg_ne_sliceZero hsD heq.symm
      · have h1 := eq_of_sliceZero_subset_inter h𝒞 hC hD𝒞 hsC
          (fun _ hx ↦ (show _ ∈ sliceZero D g from heq ▸ hx).1)
        have h2 := eq_of_sliceZero_subset_inter h𝒞 hD𝒞 hC hsD
          (fun _ hx ↦ (show _ ∈ Czero from heq.symm ▸ hx).1)
        exact hDnS ((Subset.antisymm h1 h2) ▸ hCS)
  have hP1_eq : P1 = (P0 \ {C}) ∪ {Cpos, Cneg, Czero} := by
    ext X
    constructor
    · rintro ((⟨hX, hnot⟩ | ⟨hXS, hXne⟩) | hpiece)
      · exact Or.inl ⟨Or.inl (Or.inl ⟨hX, hnot⟩), fun h ↦ hnot (h ▸ hsC)⟩
      · exact Or.inl ⟨Or.inl (Or.inr hXS), hXne⟩
      · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS'⟩, hXD⟩ := mem_iUnion₂.mp hpiece
        by_cases hDC : D = C
        · subst hDC; exact Or.inr hXD
        · have hDnS : D ∉ S := fun hDS ↦ hDnS' ⟨hDS, hDC⟩
          refine Or.inl ⟨Or.inr (mem_iUnion₂.mpr ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, hXD⟩), fun hXC ↦ ?_⟩
          rw [hXC] at hXD
          rcases hXD with h | h | h
          · exact slicePos_notMem h𝒞 hD𝒞 hsD (h ▸ hC)
          · exact sliceNeg_notMem h𝒞 hD𝒞 hsD (h ▸ hC)
          · exact sliceZero_notMem h𝒞 hD𝒞 hsD (h ▸ hC)
    · rintro (⟨hXP0, hXne⟩ | hX)
      · rcases hXP0 with (⟨hX, hnot⟩ | hXS) | hpiece
        · exact Or.inl (Or.inl ⟨hX, hnot⟩)
        · exact Or.inl (Or.inr ⟨hXS, hXne⟩)
        · obtain ⟨D, ⟨hDsp, hDnS⟩, hXD⟩ := mem_iUnion₂.mp hpiece
          exact Or.inr (mem_iUnion₂.mpr ⟨D, ⟨hDsp, fun h ↦ hDnS h.1⟩, hXD⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨C, ⟨⟨hC, hsC⟩, fun h ↦ h.2 rfl⟩, hX⟩)
  have hCzero_sub_imp : ∀ X ∈ P0 \ {C}, Czero ⊆ X → C ⊂ X := by
    intro X ⟨hXP0, hXne⟩ hsub
    have hCX : C ⊆ X := by
      rcases hXP0 with (⟨hX𝒞, -⟩ | hXS) | hpiece
      · exact eq_of_sliceZero_subset_inter h𝒞 hC hX𝒞 hsC hsub
      · exact eq_of_sliceZero_subset_inter h𝒞 hC (hS hXS).1 hsC hsub
      · obtain ⟨D, ⟨⟨hD𝒞, hsD⟩, hDnS⟩, hXD⟩ := mem_iUnion₂.mp hpiece
        have hXsubD : X ⊆ D := by rcases hXD with rfl | rfl | rfl <;> exact fun _ h ↦ h.1
        have hCD : C ⊆ D := eq_of_sliceZero_subset_inter h𝒞 hC hD𝒞 hsC (hsub.trans hXsubD)
        have hCDne : C ≠ D := fun h ↦ hDnS (h ▸ hCS)
        have hCexp : IsExposed ℝ D C := inter_eq_right.mpr hCD ▸ h𝒞.inter_isExposed D hD𝒞 C hC
        have hlt := finrank_direction_lt_of_isExposed_ssubset
          (h𝒞.isConvexPolyhedron D hD𝒞) hCexp (h𝒞.nonempty C hC) hCDne
        exact False.elim (by linarith [hup C hCS D hD𝒞 hsD hDnS])
    exact ssubset_iff_subset_ne.mpr ⟨hCX, Ne.symm hXne⟩
  have hbelow_unsplit : ∀ X ∈ P0, X ⊂ C → X ⊆ Cpos ∨ X ⊆ Cneg := by
    intro X hXP0 hXC
    have hnot : ¬ IsSplitBy X g := by
      rcases hXP0 with (⟨_, hnot⟩ | hXS) | hpiece
      · exact hnot
      · have hXexp : IsExposed ℝ C X :=
          inter_eq_right.mpr hXC.subset ▸ h𝒞.inter_isExposed C hC X (hS hXS).1
        have hlt := finrank_direction_lt_of_isExposed_ssubset hCpoly hXexp
          (h𝒞.nonempty X (hS hXS).1) hXC.ne
        linarith [hmin X hXS]
      · obtain ⟨D, _, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hpiece
        · rintro ⟨_, ⟨y, hy, hgy⟩⟩; linarith [hy.2]
        · rintro ⟨⟨x, hx, hgx⟩, _⟩; linarith [hx.2]
        · rintro ⟨⟨x, hx, hgx⟩, _⟩; linarith [hx.2]
    have hsign : (∀ x ∈ X, 0 ≤ g x) ∨ (∀ x ∈ X, g x ≤ 0) := by
      by_contra h; push Not at h
      obtain ⟨⟨y, hy, hgy⟩, ⟨x, hx, hgx⟩⟩ := h
      exact hnot ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩
    rcases hsign with hge | hle
    · exact Or.inl fun x hx ↦ ⟨hXC.subset hx, hge x hx⟩
    · exact Or.inr fun x hx ↦ ⟨hXC.subset hx, hle x hx⟩
  set Above := {X ∈ P0 | C ⊂ X}
  set BelowPos := {X ∈ P0 | X ⊂ C ∧ X ⊆ Cpos}
  set BelowNeg := {X ∈ P0 | X ⊂ C ∧ X ⊆ Cneg}
  set BelowZero := {X ∈ P0 | X ⊂ C ∧ X ⊆ Czero}
  set m := Module.finrank ℝ (affineSpan ℝ C).direction - 1
  have hBpos_eq : BelowPos = polytopeProperFaces Cpos \ {Czero} :=
    polytopeProperFaces_slicePos_sdiff_eq h𝒞 hS hCS hmin
  have hBneg_eq : BelowNeg = polytopeProperFaces Cneg \ {Czero} :=
    polytopeProperFaces_sliceNeg_sdiff_eq h𝒞 hS hCS hmin
  have hBzero_eq : BelowZero = polytopeProperFaces Czero :=
    polytopeProperFaces_sliceZero_eq h𝒞 hS hCS hmin
  have ⟨hballPos_raw, hbdryPos_raw⟩ := isCombinatorialBall_belowPos hCpoly hCcpt hsC
  have ⟨hballNeg_raw, hbdryNeg_raw⟩ := isCombinatorialBall_belowNeg hCpoly hCcpt hsC
  rw [← hBpos_eq] at hballPos_raw
  rw [← hBpos_eq, ← hBzero_eq] at hbdryPos_raw
  rw [← hBneg_eq] at hballNeg_raw
  rw [← hBneg_eq, ← hBzero_eq] at hbdryNeg_raw
  set Base := (faceOrderComplex (P0 \ {C})).map emb
  set K₁ := (faceOrderComplex Above).map emb
  set Dpos := (faceOrderComplex BelowPos).map emb
  set Dneg := (faceOrderComplex BelowNeg).map emb
  set Dzero := (faceOrderComplex BelowZero).map emb
  set vC := emb C
  set v0 := emb Czero
  set vp := emb Cpos
  set vn := emb Cneg
  have hDpos_ball : IsCombinatorialBall Dpos m :=
    (PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff emb.injective).mpr
      hballPos_raw
  have hDneg_ball : IsCombinatorialBall Dneg m :=
    (PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff emb.injective).mpr
      hballNeg_raw
  have hDpos_bdry : ballBoundary Dpos m = Dzero := by
    rw [ballBoundary_map _ m emb.injective, hbdryPos_raw]
  have hDneg_bdry : ballBoundary Dneg m = Dzero := by
    rw [ballBoundary_map _ m emb.injective, hbdryNeg_raw]
  have hP0fin : P0.Finite := partialSlice_finite h𝒞.finite g hS
  have hBase_fin : Base.faces.Finite :=
    (finite_faces_faceOrderComplex (hP0fin.subset sdiff_subset)).image _
  have hK₁_fin : K₁.faces.Finite :=
    (finite_faces_faceOrderComplex (hP0fin.subset (show Above ⊆ P0 from fun _ h ↦ h.1))).image _
  have hDpos_fin : Dpos.faces.Finite :=
    (finite_faces_faceOrderComplex (hP0fin.subset (show BelowPos ⊆ P0 from fun _ h ↦ h.1))).image _
  have hDneg_fin : Dneg.faces.Finite :=
    (finite_faces_faceOrderComplex (hP0fin.subset (show BelowNeg ⊆ P0 from fun _ h ↦ h.1))).image _
  have hDzero_fin : Dzero.faces.Finite :=
    (finite_faces_faceOrderComplex
      (hP0fin.subset (show BelowZero ⊆ P0 from fun _ h ↦ h.1))).image _
  have hdisj_le_base : ∀ {A : Set (Set E)}, A ⊆ {X ∈ P0 | X ⊂ C} →
      disjJoin K₁ ((faceOrderComplex A).map emb) ≤ Base := by
    intro A hA σ hσ
    rcases mem_disjJoin_iff.mp hσ with hσK | hσA | ⟨a, ha, b, hb, rfl⟩
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσK
      exact mem_map_iff.mpr ⟨τ,
        faceOrderComplex_mono (show Above ⊆ P0 \ {C} from fun X hX ↦ ⟨hX.1, hX.2.ne'⟩) hτ, rfl⟩
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσA
      exact mem_map_iff.mpr ⟨τ,
        faceOrderComplex_mono (show A ⊆ P0 \ {C} from fun X hX ↦ ⟨(hA hX).1, (hA hX).2.ne⟩) hτ,
        rfl⟩
    · obtain ⟨τ₁, hτ₁, rfl⟩ := mem_map_iff.mp ha
      obtain ⟨τ₂, hτ₂, rfl⟩ := mem_map_iff.mp hb
      refine mem_map_iff.mpr ⟨τ₁ ∪ τ₂, ?_, Finset.image_union _ _⟩
      obtain ⟨hτ₁ne, hτ₁sub, hτ₁ch⟩ := mem_faceOrderComplex_iff.mp hτ₁
      obtain ⟨_, hτ₂sub, hτ₂ch⟩ := mem_faceOrderComplex_iff.mp hτ₂
      refine mem_faceOrderComplex_iff.mpr ⟨hτ₁ne.mono Finset.subset_union_left, fun X hX ↦ ?_,
        fun X hX Y hY hXY ↦ ?_⟩
      · rcases Finset.mem_union.mp hX with hX₁ | hX₂
        · exact ⟨(hτ₁sub hX₁).1, (hτ₁sub hX₁).2.ne'⟩
        · exact ⟨(hA (hτ₂sub hX₂)).1, (hA (hτ₂sub hX₂)).2.ne⟩
      · rcases Finset.mem_union.mp hX with hX₁ | hX₂ <;>
          rcases Finset.mem_union.mp hY with hY₁ | hY₂
        · exact hτ₁ch hX₁ hY₁ hXY
        · exact Or.inr ((hA (hτ₂sub hY₂)).2.trans (hτ₁sub hX₁).2).subset
        · exact Or.inl ((hA (hτ₂sub hX₂)).2.trans (hτ₁sub hY₁).2).subset
        · exact hτ₂ch hX₂ hY₂ hXY
  have hK₁_inf_bot : ∀ {A : Set (Set E)}, A ⊆ {X ∈ P0 | X ⊂ C} →
      K₁ ⊓ (faceOrderComplex A).map emb = ⊥ := by
    intro A hA
    refine SetLike.ext fun σ ↦ iff_of_false (fun hσ ↦ ?_) (fun h ↦ h)
    obtain ⟨hσK, hσA⟩ := PreAbstractSimplicialComplex.mem_inf.mp hσ
    obtain ⟨τ₁, hτ₁, h1⟩ := mem_map_iff.mp hσK
    obtain ⟨τ₂, hτ₂, h2⟩ := mem_map_iff.mp hσA
    have hτeq : τ₁ = τ₂ := Finset.image_injective emb.injective (h1.trans h2.symm)
    subst hτeq
    obtain ⟨X, hX⟩ := (mem_faceOrderComplex_iff.mp hτ₁).1
    have hCX : C ⊂ X := ((mem_faceOrderComplex_iff.mp hτ₁).2.1 hX).2
    have hXC : X ⊂ C := (hA ((mem_faceOrderComplex_iff.mp hτ₂).2.1 hX)).2
    exact (hCX.trans hXC).ne rfl
  have hnot_mem_map : ∀ {A : Set (Set E)} {Y : Set E}, Y ∉ A →
      ({emb Y} : Finset κ) ∉ (faceOrderComplex A).map emb := by
    intro A Y hYA hmem
    obtain ⟨τ, hτ, heq⟩ := mem_map_iff.mp hmem
    have hYτ : Y ∈ τ := by
      have : emb Y ∈ τ.image emb := heq ▸ Finset.mem_singleton_self _
      obtain ⟨Z, hZ, hZY⟩ := Finset.mem_image.mp this
      exact emb.injective hZY ▸ hZ
    exact hYA ((mem_faceOrderComplex_iff.mp hτ).2.1 hYτ)
  -- Helper: assemble chains from `Above`, a chain `Mid`, and a lower family `A` into `Q`.
  have hchain_join_le : ∀ {Q : Set (Set E)} {Mid : Finset (Set E)} {A : Set (Set E)},
      Mid.Nonempty →
      (∀ X ∈ Above, X ∈ Q) →
      (∀ X ∈ Mid, X ∈ Q ∧ X ⊆ C) →
      IsChain (· ⊆ ·) (Mid : Set (Set E)) →
      (∀ X ∈ A, X ∈ Q ∧ ∀ Y ∈ Mid, X ⊆ Y) →
      disjJoin K₁ (disjJoin (simplex (Mid.image emb)) ((faceOrderComplex A).map emb)) ≤
        (faceOrderComplex Q).map emb := by
    intro Q Mid A hMid_ne hAbQ hMidQ hMid_ch hAQ ρ hρ
    change ρ ∈ (faceOrderComplex Q).map emb
    have hbuild : ∀ (τ₁ τ_m τ₂ : Finset (Set E)),
        ((τ₁ : Set (Set E)) ⊆ Above) → IsChain (· ⊆ ·) (τ₁ : Set (Set E)) →
        τ_m ⊆ Mid →
        ((τ₂ : Set (Set E)) ⊆ A) → IsChain (· ⊆ ·) (τ₂ : Set (Set E)) →
        (τ₁.Nonempty ∨ τ_m.Nonempty ∨ τ₂.Nonempty) →
        (τ₁ ∪ τ_m ∪ τ₂).image emb ∈ (faceOrderComplex Q).map emb := by
      intro τ₁ τ_m τ₂ h1 h1c hm_sub h2 h2c hne
      refine mem_map_iff.mpr ⟨τ₁ ∪ τ_m ∪ τ₂,
        mem_faceOrderComplex_iff.mpr ⟨?_, fun X hX ↦ ?_, fun X hX Y hY hXY ↦ ?_⟩, rfl⟩
      · rcases hne with h | h | h
        · exact h.mono (Finset.subset_union_left.trans Finset.subset_union_left)
        · exact h.mono (Finset.subset_union_right.trans Finset.subset_union_left)
        · exact h.mono Finset.subset_union_right
      · rcases Finset.mem_union.mp hX with hX1 | hX2
        · rcases Finset.mem_union.mp hX1 with hXa | hXb
          · exact hAbQ X (h1 hXa)
          · exact (hMidQ X (hm_sub hXb)).1
        · exact (hAQ X (h2 hX2)).1
      · have hpos : ∀ Z ∈ τ₁ ∪ τ_m ∪ τ₂, Z ∈ τ₁ ∨ Z ∈ τ_m ∨ Z ∈ τ₂ := fun Z hZ ↦ by
          rcases Finset.mem_union.mp hZ with hZ1 | hZ2
          · rcases Finset.mem_union.mp hZ1 with hZa | hZb
            · exact Or.inl hZa
            · exact Or.inr (Or.inl hZb)
          · exact Or.inr (Or.inr hZ2)
        obtain ⟨Z₀, hZ₀⟩ := hMid_ne
        rcases hpos X hX with hX1 | hXm | hX2 <;> rcases hpos Y hY with hY1 | hYm | hY2
        · exact h1c hX1 hY1 hXY
        · exact Or.inr ((hMidQ Y (hm_sub hYm)).2.trans (h1 hX1).2.subset)
        · exact Or.inr (((hAQ Y (h2 hY2)).2 Z₀ hZ₀).trans
            ((hMidQ Z₀ hZ₀).2.trans (h1 hX1).2.subset))
        · exact Or.inl ((hMidQ X (hm_sub hXm)).2.trans (h1 hY1).2.subset)
        · exact hMid_ch (hm_sub hXm) (hm_sub hYm) hXY
        · exact Or.inr ((hAQ Y (h2 hY2)).2 X (hm_sub hXm))
        · exact Or.inl (((hAQ X (h2 hX2)).2 Z₀ hZ₀).trans
            ((hMidQ Z₀ hZ₀).2.trans (h1 hY1).2.subset))
        · exact Or.inl ((hAQ X (h2 hX2)).2 Y (hm_sub hYm))
        · exact h2c hX2 hY2 hXY
    have hsimplex_pre : ∀ s ∈ simplex (Mid.image emb),
        ∃ τ_m : Finset (Set E), τ_m.Nonempty ∧ τ_m ⊆ Mid ∧ τ_m.image emb = s := fun s hs ↦ by
      obtain ⟨hsne, hssub⟩ := mem_simplex.mp hs
      refine ⟨Mid.filter (fun Z ↦ emb Z ∈ s), ?_, Finset.filter_subset _ _, ?_⟩
      · obtain ⟨x, hx⟩ := hsne
        obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp (hssub hx)
        exact ⟨Z, Finset.mem_filter.mpr ⟨hZ, hx⟩⟩
      · ext x
        simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨Z, ⟨_, hZ⟩, hZx⟩ ↦ hZx ▸ hZ, fun hx ↦
          let ⟨Z, hZ, hZx⟩ := Finset.mem_image.mp (hssub hx); ⟨Z, ⟨hZ, hZx ▸ hx⟩, hZx⟩⟩
    rcases mem_disjJoin_iff.mp hρ with h1 | h2 | ⟨a, ha, b, hb, rfl⟩
    · obtain ⟨τ₁, hτ₁, rfl⟩ := mem_map_iff.mp h1
      exact mem_map_iff.mpr ⟨τ₁, faceOrderComplex_mono hAbQ hτ₁, rfl⟩
    · rcases mem_disjJoin_iff.mp h2 with hs | hA' | ⟨p, hp, q, hq, rfl⟩
      · obtain ⟨τ_m, hne, hsub, rfl⟩ := hsimplex_pre _ hs
        have h := hbuild ∅ τ_m ∅ (by simp) (by simp) hsub (by simp) (by simp) (Or.inr (Or.inl hne))
        simpa [Finset.image_union] using h
      · obtain ⟨τ₂, hτ₂, rfl⟩ := mem_map_iff.mp hA'
        exact mem_map_iff.mpr ⟨τ₂, faceOrderComplex_mono (fun X hX ↦ (hAQ X hX).1) hτ₂, rfl⟩
      · obtain ⟨τ_m, hne, hsub, rfl⟩ := hsimplex_pre _ hp
        obtain ⟨τ₂, hτ₂, rfl⟩ := mem_map_iff.mp hq
        obtain ⟨_, h2sub, h2c⟩ := mem_faceOrderComplex_iff.mp hτ₂
        have h := hbuild ∅ τ_m τ₂ (by simp) (by simp) hsub h2sub h2c (Or.inr (Or.inl hne))
        simpa [Finset.image_union] using h
    · obtain ⟨τ₁, hτ₁, rfl⟩ := mem_map_iff.mp ha
      obtain ⟨h1ne, h1sub, h1c⟩ := mem_faceOrderComplex_iff.mp hτ₁
      rcases mem_disjJoin_iff.mp hb with hs | hA' | ⟨p, hp, q, hq, rfl⟩
      · obtain ⟨τ_m, _, hsub, rfl⟩ := hsimplex_pre _ hs
        have h := hbuild τ₁ τ_m ∅ h1sub h1c hsub (by simp) (by simp) (Or.inl h1ne)
        simpa [Finset.image_union] using h
      · obtain ⟨τ₂, hτ₂, rfl⟩ := mem_map_iff.mp hA'
        obtain ⟨_, h2sub, h2c⟩ := mem_faceOrderComplex_iff.mp hτ₂
        have h := hbuild τ₁ ∅ τ₂ h1sub h1c (Finset.empty_subset _) h2sub h2c (Or.inl h1ne)
        simpa [Finset.image_union] using h
      · obtain ⟨τ_m, _, hsub, rfl⟩ := hsimplex_pre _ hp
        obtain ⟨τ₂, hτ₂, rfl⟩ := mem_map_iff.mp hq
        obtain ⟨_, h2sub, h2c⟩ := mem_faceOrderComplex_iff.mp hτ₂
        have h := hbuild τ₁ τ_m τ₂ h1sub h1c hsub h2sub h2c (Or.inl h1ne)
        simpa [Finset.image_union, Finset.union_assoc] using h
  -- Helper: assemble a partitioned chain into `disjJoin K₁ (disjJoin MidC LowC)`.
  have hassemble : ∀ (MidC LowC : PreAbstractSimplicialComplex κ)
      (τ τ_ab τ_m τ_lo : Finset (Set E)),
      τ = τ_ab ∪ (τ_m ∪ τ_lo) →
      (τ_ab.Nonempty → τ_ab.image emb ∈ K₁) →
      τ_m.image emb ∈ MidC →
      (τ_lo.Nonempty → τ_lo.image emb ∈ LowC) →
      τ.image emb ∈ disjJoin K₁ (disjJoin MidC LowC) := by
    intro MidC LowC τ τ_ab τ_m τ_lo hpart hab hm hlo
    have hmidlo : (τ_m ∪ τ_lo).image emb ∈ disjJoin MidC LowC := by
      rcases τ_lo.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.union_empty]; exact mem_disjJoin_iff.mpr (Or.inl hm)
      · rw [Finset.image_union]
        exact mem_disjJoin_iff.mpr
          (Or.inr (Or.inr ⟨τ_m.image emb, hm, τ_lo.image emb, hlo hne, rfl⟩))
    rcases τ_ab.eq_empty_or_nonempty with hemp | hne
    · rw [hpart, hemp, Finset.empty_union]
      exact mem_disjJoin_iff.mpr (Or.inr (Or.inl hmidlo))
    · rw [hpart, Finset.image_union]
      exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨τ_ab.image emb, hab hne,
        (τ_m ∪ τ_lo).image emb, hmidlo, rfl⟩))
  -- Decomposition `M₀ = (faceOrderComplex P0).map emb`.
  set M₀ := Base ⊔ disjJoin K₁ (disjJoin (point vC) (Dpos ⊔ Dneg))
  have hM₀_eq : (faceOrderComplex P0).map emb = M₀ := by
    refine le_antisymm ?_ ?_
    · intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
      obtain ⟨hτne, hτsub, hτch⟩ := mem_faceOrderComplex_iff.mp hτ
      by_cases hCτ : C ∈ τ
      · refine PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr ?_)
        let τ_ab := τ.filter (fun X ↦ C ⊂ X)
        let τ_lo := τ.filter (fun X ↦ X ⊂ C)
        have hpart : τ = τ_ab ∪ ({C} ∪ τ_lo) := by
          ext X
          simp only [τ_ab, τ_lo, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · intro hX
            by_cases hXC : X = C
            · exact Or.inr (Or.inl hXC)
            · rcases hτch hX hCτ hXC with h | h
              · exact Or.inr (Or.inr ⟨hX, ssubset_iff_subset_ne.mpr ⟨h, hXC⟩⟩)
              · exact Or.inl ⟨hX, ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hXC⟩⟩
          · rintro (⟨hX, _⟩ | rfl | ⟨hX, _⟩)
            · exact hX
            · exact hCτ
            · exact hX
        refine hassemble (point vC) (Dpos ⊔ Dneg) τ τ_ab {C} τ_lo hpart
          (fun hne ↦ mem_map_iff.mpr ⟨τ_ab, mem_faceOrderComplex_iff.mpr ⟨hne,
            fun X hX ↦ ⟨hτsub (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩,
            hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩, rfl⟩)
          (by rw [Finset.image_singleton]; exact mem_point.mpr rfl) (fun hne ↦ ?_)
        have hτlo_foc : τ_lo ∈ faceOrderComplex {X ∈ P0 | X ⊂ C} :=
          mem_faceOrderComplex_iff.mpr ⟨hne,
            fun X hX ↦ ⟨hτsub (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩,
            hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
        obtain ⟨M, hM, hMmax⟩ := exists_max_of_mem_faceOrderComplex hτlo_foc
        have hMmem := (mem_faceOrderComplex_iff.mp hτlo_foc).2.1 hM
        rcases hbelow_unsplit M hMmem.1 hMmem.2 with hMpos | hMneg
        · refine PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl (mem_map_iff.mpr ⟨τ_lo, ?_, rfl⟩))
          exact mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
            ⟨hτsub (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2,
              (hMmax X hX).trans hMpos⟩,
            hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
        · refine PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr (mem_map_iff.mpr ⟨τ_lo, ?_, rfl⟩))
          exact mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
            ⟨hτsub (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2,
              (hMmax X hX).trans hMneg⟩,
            hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
      · refine PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl (mem_map_iff.mpr ⟨τ, ?_, rfl⟩))
        exact mem_faceOrderComplex_iff.mpr ⟨hτne, fun X hX ↦
          ⟨hτsub hX, fun h ↦ hCτ (h ▸ hX)⟩, hτch⟩
    · simp only [M₀, disjJoin_sup_right]
      have hpt : point vC = simplex (({C} : Finset (Set E)).image emb) := by
        rw [Finset.image_singleton, point_eq_simplex]
      rw [hpt]
      refine sup_le ?_ (sup_le ?_ ?_)
      · intro σ hσ
        obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
        exact mem_map_iff.mpr ⟨τ,
          show τ ∈ faceOrderComplex P0 from faceOrderComplex_mono sdiff_subset hτ, rfl⟩
      · exact hchain_join_le (Q := P0) (Finset.singleton_nonempty C) (fun _ h ↦ h.1)
          (fun X hX ↦ by rw [Finset.mem_singleton.mp hX]; exact ⟨hC_mem, Subset.rfl⟩)
          (by simp) (fun X hX ↦ ⟨hX.1, fun Y hY ↦ by
            rw [Finset.mem_singleton.mp hY]; exact hX.2.1.subset⟩)
      · exact hchain_join_le (Q := P0) (Finset.singleton_nonempty C) (fun _ h ↦ h.1)
          (fun X hX ↦ by rw [Finset.mem_singleton.mp hX]; exact ⟨hC_mem, Subset.rfl⟩)
          (by simp) (fun X hX ↦ ⟨hX.1, fun Y hY ↦ by
            rw [Finset.mem_singleton.mp hY]; exact hX.2.1.subset⟩)
  -- Step 1: vertex stellar move replacing `vC` by `v0`.
  set M₁ := Base ⊔ disjJoin K₁ (disjJoin (point v0) (Dpos ⊔ Dneg))
  have hvC_mem : ({vC} : Finset κ) ∈ M₀ := PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
    (mem_disjJoin_iff.mpr (Or.inr (Or.inl (mem_disjJoin_iff.mpr (Or.inl (mem_point.mpr rfl)))))))
  have hv0_not_Base : ({v0} : Finset κ) ∉ Base := hnot_mem_map (fun h ↦ hCzero_not h.1)
  have hv0_not_K₁ : ({v0} : Finset κ) ∉ K₁ := hnot_mem_map (fun h ↦ hCzero_not h.1)
  have hv0_not_Dpos : ({v0} : Finset κ) ∉ Dpos := hnot_mem_map (fun h ↦ hCzero_not h.1)
  have hv0_not_Dneg : ({v0} : Finset κ) ∉ Dneg := hnot_mem_map (fun h ↦ hCzero_not h.1)
  have hvC_not_Base : ({vC} : Finset κ) ∉ Base := hnot_mem_map (fun h ↦ h.2 rfl)
  have hvC_not_K₁ : ({vC} : Finset κ) ∉ K₁ := hnot_mem_map (fun h ↦ h.2.ne rfl)
  have hvC_not_Dpos : ({vC} : Finset κ) ∉ Dpos := hnot_mem_map (fun h ↦ h.2.1.ne rfl)
  have hvC_not_Dneg : ({vC} : Finset κ) ∉ Dneg := hnot_mem_map (fun h ↦ h.2.1.ne rfl)
  have hv0_not_M₀ : ({v0} : Finset κ) ∉ M₀ := by rw [← hM₀_eq]; exact hnot_mem_map hCzero_not
  have hstep1 : StellarEquivalent M₀ M₁ := by
    have hswap := stellarSubdivision_singleton_eq_map_swap hvC_mem hv0_not_M₀
    have hM₁_eq : M₀.map (Equiv.swap vC v0) = M₁ := by
      simp only [M₀, M₁, map_sup_eq, map_disjJoin_eq, map_point_eq, Equiv.swap_apply_left,
        map_swap_eq_self hvC_not_Base hv0_not_Base, map_swap_eq_self hvC_not_K₁ hv0_not_K₁,
        map_swap_eq_self hvC_not_Dpos hv0_not_Dpos, map_swap_eq_self hvC_not_Dneg hv0_not_Dneg]
    have hsm : IsStellarMove M₀ (stellarSubdivision M₀ {vC} v0) :=
      isStellarMove_iff.mpr ⟨{vC}, v0, hvC_mem, hv0_not_M₀, rfl⟩
    rw [hswap, hM₁_eq] at hsm
    exact hsm.stellarEquivalent
  -- Step 2: side-collar move on `Dpos`, shifting apex `v0 → vp`.
  set Fixed₁ := Base ⊔ disjJoin K₁ (disjJoin (point v0) Dneg)
  have hM₁_split : M₁ = Fixed₁ ⊔ disjJoin K₁ (disjJoin (point v0) Dpos) := by
    simp only [M₁, Fixed₁, disjJoin_sup_right]
    refine SetLike.ext fun σ ↦ ?_
    simp only [PreAbstractSimplicialComplex.mem_sup]
    tauto
  have hFixed₁_fin : Fixed₁.faces.Finite :=
    hBase_fin.union (finite_faces_disjJoin hK₁_fin
      (finite_faces_disjJoin (point_eq_simplex v0 ▸ finite_faces_simplex {v0}) hDneg_fin))
  have hv0_ne_vp : v0 ≠ vp := fun h ↦ slicePos_ne_sliceZero hsC (emb.injective h).symm
  have hv0_ne_vn : v0 ≠ vn := fun h ↦ sliceNeg_ne_sliceZero hsC (emb.injective h).symm
  have hvp_ne_vn : vp ≠ vn := fun h ↦ slicePos_ne_sliceNeg hsC (emb.injective h)
  have hvp_not_Base : ({vp} : Finset κ) ∉ Base := hnot_mem_map (fun h ↦ hCpos_not h.1)
  have hvp_not_K₁ : ({vp} : Finset κ) ∉ K₁ := hnot_mem_map (fun h ↦ hCpos_not h.1)
  have hvp_not_Dneg : ({vp} : Finset κ) ∉ Dneg := hnot_mem_map (fun h ↦ hCpos_not h.1)
  have hvn_not_Base : ({vn} : Finset κ) ∉ Base := hnot_mem_map (fun h ↦ hCneg_not h.1)
  have hvn_not_K₁ : ({vn} : Finset κ) ∉ K₁ := hnot_mem_map (fun h ↦ hCneg_not h.1)
  have hvn_not_Dpos : ({vn} : Finset κ) ∉ Dpos := hnot_mem_map (fun h ↦ hCneg_not h.1)
  have hvn_not_Dzero : ({vn} : Finset κ) ∉ Dzero := hnot_mem_map (fun h ↦ hCneg_not h.1)
  have hvp_not_Fixed₁ : ({vp} : Finset κ) ∉ Fixed₁ ⊔ K₁ := by
    simp only [Fixed₁, PreAbstractSimplicialComplex.mem_sup, singleton_mem_disjJoin_iff,
      mem_point, Finset.singleton_inj, not_or]
    exact ⟨⟨hvp_not_Base, hvp_not_K₁, hv0_ne_vp.symm, hvp_not_Dneg⟩, hvp_not_K₁⟩
  have hstep2_bdry : ∀ τ ∈ Dpos, insert v0 τ ∈ Fixed₁ → τ ∈ ballBoundary Dpos m := by
    intro τ hτ hmem
    rw [hDpos_bdry]
    have hnotB : insert v0 τ ∉ Base := fun hB ↦
      hv0_not_Base (singleton_mem_of_mem hB (Finset.mem_insert_self _ _))
    have hJ := (PreAbstractSimplicialComplex.mem_sup.mp hmem).resolve_left hnotB
    have hnotK₁ : ∀ ρ : Finset κ, ρ ∈ K₁ → ¬ ρ ⊆ insert v0 τ := fun ρ hρ hsub ↦ by
      obtain ⟨x, hx⟩ := (K₁.isRelLowerSet_faces hρ).1
      have hxK : ({x} : Finset κ) ∈ K₁ := singleton_mem_of_mem hρ hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxτ
      · exact hv0_not_K₁ hxK
      · have hbot := hK₁_inf_bot (A := BelowPos) (fun _ h ↦ ⟨h.1, h.2.1⟩)
        have hinf := PreAbstractSimplicialComplex.mem_inf.mpr ⟨hxK, singleton_mem_of_mem hτ hxτ⟩
        rw [hbot] at hinf
        exact hinf
    have hJ2 : insert v0 τ ∈ disjJoin (point v0) Dneg := by
      rcases mem_disjJoin_iff.mp hJ with hK | h2 | ⟨a, ha, _, _, heq⟩
      · exact False.elim (hnotK₁ _ hK Finset.Subset.rfl)
      · exact h2
      · exact False.elim (hnotK₁ a ha (heq ▸ Finset.subset_union_left))
    have hv0_not_τ : v0 ∉ τ := fun hv ↦ hv0_not_Dpos (singleton_mem_of_mem hτ hv)
    have hτ_Dneg : τ ∈ Dneg := by
      rcases mem_disjJoin_iff.mp hJ2 with hp | hDn | ⟨a, ha, b, hb, heq⟩
      · obtain ⟨x, hx⟩ := (Dpos.isRelLowerSet_faces hτ).1
        exact False.elim (hv0_not_τ ((Finset.mem_singleton.mp
          (mem_point.mp hp ▸ Finset.mem_insert_of_mem hx)) ▸ hx))
      · exact False.elim (hv0_not_Dneg (singleton_mem_of_mem hDn (Finset.mem_insert_self _ _)))
      · rw [mem_point.mp ha] at heq
        have hτ_sub_b : τ ⊆ b := fun x hx ↦ by
          have hxab : x ∈ ({v0} : Finset κ) ∪ b := heq ▸ Finset.mem_insert_of_mem hx
          rcases Finset.mem_union.mp hxab with hxv0 | hxb
          · exact False.elim (hv0_not_τ (Finset.mem_singleton.mp hxv0 ▸ hx))
          · exact hxb
        exact (Dneg.isRelLowerSet_faces hb).2 hτ_sub_b (Dpos.isRelLowerSet_faces hτ).1
    obtain ⟨σ₁, hσ₁, h1⟩ := mem_map_iff.mp hτ
    obtain ⟨σ₂, hσ₂, h2⟩ := mem_map_iff.mp hτ_Dneg
    have hσeq : σ₁ = σ₂ := Finset.image_injective emb.injective (h1.trans h2.symm)
    subst hσeq
    obtain ⟨hne, hsub1, hch⟩ := mem_faceOrderComplex_iff.mp hσ₁
    obtain ⟨_, hsub2, _⟩ := mem_faceOrderComplex_iff.mp hσ₂
    exact mem_map_iff.mpr ⟨σ₁, mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
      ⟨(hsub1 hX).1, (hsub1 hX).2.1, fun x hx ↦
        ⟨((hsub1 hX).2.2 hx).1, le_antisymm ((hsub2 hX).2.2 hx).2 ((hsub1 hX).2.2 hx).2⟩⟩, hch⟩, h1⟩
  set M₂ := Fixed₁ ⊔ disjJoin K₁ (disjJoin (point vp) Dpos ⊔
      disjJoin (simplex {vp, v0}) (ballBoundary Dpos m))
  have hstep2 : StellarEquivalent M₁ M₂ := by
    rw [hM₁_split]
    exact sideCollar_stellarEquivalent hDpos_ball hFixed₁_fin hK₁_fin
      ((hdisj_le_base (A := BelowPos) (fun _ h ↦ ⟨h.1, h.2.1⟩)).trans le_sup_left)
      (hK₁_inf_bot (A := BelowPos) (fun _ h ↦ ⟨h.1, h.2.1⟩))
      (fun h ↦ (PreAbstractSimplicialComplex.mem_sup.mp h).elim hv0_not_K₁ hv0_not_Dpos)
      hvp_not_Fixed₁ hv0_ne_vp hstep2_bdry
  -- Step 3: side-collar move on `Dneg`, shifting apex `v0 → vn`.
  set Fixed₂ := Base ⊔ disjJoin K₁ (disjJoin (point vp) Dpos ⊔
      disjJoin (simplex {vp, v0}) Dzero)
  have hM₂_split : M₂ = Fixed₂ ⊔ disjJoin K₁ (disjJoin (point v0) Dneg) := by
    refine SetLike.ext fun σ ↦ ?_
    simp only [M₂, Fixed₁, Fixed₂, hDpos_bdry, PreAbstractSimplicialComplex.mem_sup]
    tauto
  have hFixed₂_fin : Fixed₂.faces.Finite :=
    hBase_fin.union (finite_faces_disjJoin hK₁_fin
      ((finite_faces_disjJoin (point_eq_simplex vp ▸ finite_faces_simplex {vp}) hDpos_fin).union
        (finite_faces_disjJoin (finite_faces_simplex _) hDzero_fin)))
  have hvn_not_Fixed₂ : ({vn} : Finset κ) ∉ Fixed₂ ⊔ K₁ := by
    simp only [Fixed₂, PreAbstractSimplicialComplex.mem_sup, singleton_mem_disjJoin_iff,
      mem_point, Finset.singleton_inj, singleton_mem_simplex, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨⟨hvn_not_Base, hvn_not_K₁, ⟨hvp_ne_vn.symm, hvn_not_Dpos⟩,
      ⟨⟨hvp_ne_vn.symm, hv0_ne_vn.symm⟩, hvn_not_Dzero⟩⟩, hvn_not_K₁⟩
  have hstep3_bdry : ∀ τ ∈ Dneg, insert v0 τ ∈ Fixed₂ → τ ∈ ballBoundary Dneg m := by
    intro τ hτ hmem
    rw [hDneg_bdry]
    have hnotB : insert v0 τ ∉ Base := fun hB ↦
      hv0_not_Base (singleton_mem_of_mem hB (Finset.mem_insert_self _ _))
    have hJ := (PreAbstractSimplicialComplex.mem_sup.mp hmem).resolve_left hnotB
    have hnotK₁ : ∀ ρ : Finset κ, ρ ∈ K₁ → ¬ ρ ⊆ insert v0 τ := fun ρ hρ hsub ↦ by
      obtain ⟨x, hx⟩ := (K₁.isRelLowerSet_faces hρ).1
      have hxK : ({x} : Finset κ) ∈ K₁ := singleton_mem_of_mem hρ hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxτ
      · exact hv0_not_K₁ hxK
      · have hbot := hK₁_inf_bot (A := BelowNeg) (fun _ h ↦ ⟨h.1, h.2.1⟩)
        have hinf := PreAbstractSimplicialComplex.mem_inf.mpr ⟨hxK, singleton_mem_of_mem hτ hxτ⟩
        rw [hbot] at hinf
        exact hinf
    have hJ2 : insert v0 τ ∈ disjJoin (point vp) Dpos ⊔ disjJoin (simplex {vp, v0}) Dzero := by
      rcases mem_disjJoin_iff.mp hJ with hK | h2 | ⟨a, ha, _, _, heq⟩
      · exact False.elim (hnotK₁ _ hK Finset.Subset.rfl)
      · exact h2
      · exact False.elim (hnotK₁ a ha (heq ▸ Finset.subset_union_left))
    have hnotPos : insert v0 τ ∉ disjJoin (point vp) Dpos := fun h ↦ by
      have hv0_in := singleton_mem_of_mem h (Finset.mem_insert_self _ _)
      rw [singleton_mem_disjJoin_iff, mem_point, Finset.singleton_inj] at hv0_in
      exact hv0_in.elim hv0_ne_vp hv0_not_Dpos
    have hJ3 := (PreAbstractSimplicialComplex.mem_sup.mp hJ2).resolve_left hnotPos
    have hv0_not_τ : v0 ∉ τ := fun hv ↦ hv0_not_Dneg (singleton_mem_of_mem hτ hv)
    have hvp_not_τ : vp ∉ τ := fun hv ↦ hvp_not_Dneg (singleton_mem_of_mem hτ hv)
    rcases mem_disjJoin_iff.mp hJ3 with hs | hDz | ⟨a, ha, b, hb, heq⟩
    · obtain ⟨x, hx⟩ := (Dneg.isRelLowerSet_faces hτ).1
      rcases Finset.mem_insert.mp ((mem_simplex.mp hs).2 (Finset.mem_insert_of_mem hx)) with
        rfl | hxv0
      · exact False.elim (hvp_not_τ hx)
      · exact False.elim (hv0_not_τ (Finset.mem_singleton.mp hxv0 ▸ hx))
    · have hv0_Dz := singleton_mem_of_mem hDz (Finset.mem_insert_self _ _)
      exact False.elim (hnot_mem_map (A := BelowZero) (fun h ↦ hCzero_not h.1) hv0_Dz)
    · have hτ_sub_b : τ ⊆ b := fun x hx ↦ by
        rcases Finset.mem_union.mp (heq ▸ Finset.mem_insert_of_mem hx) with hxa | hxb
        · rcases Finset.mem_insert.mp ((mem_simplex.mp ha).2 hxa) with rfl | hxv0
          · exact False.elim (hvp_not_τ hx)
          · exact False.elim (hv0_not_τ (Finset.mem_singleton.mp hxv0 ▸ hx))
        · exact hxb
      exact (Dzero.isRelLowerSet_faces hb).2 hτ_sub_b (Dneg.isRelLowerSet_faces hτ).1
  set M₃ := Fixed₂ ⊔ disjJoin K₁ (disjJoin (point vn) Dneg ⊔
      disjJoin (simplex {vn, v0}) (ballBoundary Dneg m))
  have hstep3 : StellarEquivalent M₂ M₃ := by
    rw [hM₂_split]
    exact sideCollar_stellarEquivalent hDneg_ball hFixed₂_fin hK₁_fin
      ((hdisj_le_base (A := BelowNeg) (fun _ h ↦ ⟨h.1, h.2.1⟩)).trans le_sup_left)
      (hK₁_inf_bot (A := BelowNeg) (fun _ h ↦ ⟨h.1, h.2.1⟩))
      (fun h ↦ (PreAbstractSimplicialComplex.mem_sup.mp h).elim hv0_not_K₁ hv0_not_Dneg)
      hvn_not_Fixed₂ hv0_ne_vn hstep3_bdry
  -- Final equality: `M₃ = (faceOrderComplex P1).map emb`.
  have hM₃_eq : M₃ = (faceOrderComplex P1).map emb := by
    have hnot_Cpos_Cneg : ¬ (Cpos ⊆ Cneg) := fun h ↦ by
      obtain ⟨⟨x, hx, hgx⟩, _⟩ := hsC; linarith [(h ⟨hx, hgx.le⟩).2]
    have hnot_Cneg_Cpos : ¬ (Cneg ⊆ Cpos) := fun h ↦ by
      obtain ⟨_, ⟨y, hy, hgy⟩⟩ := hsC; linarith [(h ⟨hy, hgy.le⟩).2]
    have hC0_sub_Cp : Czero ⊆ Cpos := sliceZero_subset_slicePos C g
    have hC0_sub_Cn : Czero ⊆ Cneg := sliceZero_subset_sliceNeg C g
    have hCpos_ssub_C : Cpos ⊂ C := ssubset_iff_subset_ne.mpr
      ⟨fun _ h ↦ h.1, fun h ↦ slicePos_notMem h𝒞 hC hsC (show Cpos ∈ 𝒞 by rw [h]; exact hC)⟩
    have hCneg_ssub_C : Cneg ⊂ C := ssubset_iff_subset_ne.mpr
      ⟨fun _ h ↦ h.1, fun h ↦ sliceNeg_notMem h𝒞 hC hsC (show Cneg ∈ 𝒞 by rw [h]; exact hC)⟩
    have hCzero_ssub_C : Czero ⊂ C := hC0_sub_Cp.trans_ssubset hCpos_ssub_C
    have hAbP1 : ∀ X ∈ Above, X ∈ P1 := fun X hX ↦ hP1_eq ▸ Or.inl ⟨hX.1, hX.2.ne'⟩
    refine le_antisymm ?_ ?_
    · simp only [M₃, Fixed₂, hDneg_bdry, disjJoin_sup_right]
      refine sup_le (sup_le ?_ (sup_le ?_ ?_)) (sup_le ?_ ?_)
      · intro σ hσ
        obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
        exact mem_map_iff.mpr ⟨τ,
          show τ ∈ faceOrderComplex P1 from
            faceOrderComplex_mono (fun X hX ↦ hP1_eq ▸ Or.inl hX) hτ, rfl⟩
      · have hpt : point vp = simplex (({Cpos} : Finset (Set E)).image emb) := by
          rw [Finset.image_singleton, point_eq_simplex]
        rw [hpt]
        exact hchain_join_le (Q := P1) (Finset.singleton_nonempty _) hAbP1
          (fun X hX ↦ by
            rw [Finset.mem_singleton.mp hX]
            exact ⟨hP1_eq ▸ Or.inr (Or.inl rfl), hCpos_ssub_C.subset⟩)
          (by simp)
          (fun X hX ↦ ⟨hP1_eq ▸ Or.inl ⟨hX.1, hX.2.1.ne⟩, fun Y hY ↦ by
            rw [Finset.mem_singleton.mp hY]; exact hX.2.2⟩)
      · have hp : simplex {vp, v0} = simplex (({Cpos, Czero} : Finset (Set E)).image emb) := by
          simp [vp, v0]
        rw [hp]
        exact hchain_join_le (Q := P1) (Finset.insert_nonempty _ _) hAbP1
          (fun X hX ↦ by
            rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact ⟨hP1_eq ▸ Or.inr (Or.inl rfl), hCpos_ssub_C.subset⟩
            · rw [Finset.mem_singleton.mp hX']
              exact ⟨hP1_eq ▸ Or.inr (Or.inr (Or.inr rfl)), hCzero_ssub_C.subset⟩)
          (fun a ha b hb _ ↦ by
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact Or.inl Subset.rfl
            · rw [Finset.mem_singleton.mp hb']; exact Or.inr hC0_sub_Cp
            · rw [Finset.mem_singleton.mp ha']; exact Or.inl hC0_sub_Cp
            · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
              exact Or.inl Subset.rfl)
          (fun X hX ↦ ⟨hP1_eq ▸ Or.inl ⟨hX.1, hX.2.1.ne⟩, fun Y hY ↦ by
            rcases Finset.mem_insert.mp hY with rfl | hY'
            · exact hX.2.2.trans hC0_sub_Cp
            · rw [Finset.mem_singleton.mp hY']; exact hX.2.2⟩)
      · have hpt : point vn = simplex (({Cneg} : Finset (Set E)).image emb) := by
          rw [Finset.image_singleton, point_eq_simplex]
        rw [hpt]
        exact hchain_join_le (Q := P1) (Finset.singleton_nonempty _) hAbP1
          (fun X hX ↦ by
            rw [Finset.mem_singleton.mp hX]
            exact ⟨hP1_eq ▸ Or.inr (Or.inr (Or.inl rfl)), hCneg_ssub_C.subset⟩)
          (by simp)
          (fun X hX ↦ ⟨hP1_eq ▸ Or.inl ⟨hX.1, hX.2.1.ne⟩, fun Y hY ↦ by
            rw [Finset.mem_singleton.mp hY]; exact hX.2.2⟩)
      · have hp : simplex {vn, v0} = simplex (({Cneg, Czero} : Finset (Set E)).image emb) := by
          simp [vn, v0]
        rw [hp]
        exact hchain_join_le (Q := P1) (Finset.insert_nonempty _ _) hAbP1
          (fun X hX ↦ by
            rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact ⟨hP1_eq ▸ Or.inr (Or.inr (Or.inl rfl)), hCneg_ssub_C.subset⟩
            · rw [Finset.mem_singleton.mp hX']
              exact ⟨hP1_eq ▸ Or.inr (Or.inr (Or.inr rfl)), hCzero_ssub_C.subset⟩)
          (fun a ha b hb _ ↦ by
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact Or.inl Subset.rfl
            · rw [Finset.mem_singleton.mp hb']; exact Or.inr hC0_sub_Cn
            · rw [Finset.mem_singleton.mp ha']; exact Or.inl hC0_sub_Cn
            · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
              exact Or.inl Subset.rfl)
          (fun X hX ↦ ⟨hP1_eq ▸ Or.inl ⟨hX.1, hX.2.1.ne⟩, fun Y hY ↦ by
            rcases Finset.mem_insert.mp hY with rfl | hY'
            · exact hX.2.2.trans hC0_sub_Cn
            · rw [Finset.mem_singleton.mp hY']; exact hX.2.2⟩)
    · intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
      obtain ⟨hτne, hτsub, hτch⟩ := mem_faceOrderComplex_iff.mp hτ
      let τ_mid := τ.filter (fun X ↦ X = Cpos ∨ X = Cneg ∨ X = Czero)
      rcases τ_mid.eq_empty_or_nonempty with hemp | hmid_ne
      · have hτBase : τ ∈ faceOrderComplex (P0 \ {C}) := mem_faceOrderComplex_iff.mpr
          ⟨hτne, fun X hX ↦ (hP1_eq ▸ hτsub hX).elim id fun h2 ↦
            False.elim (Finset.notMem_empty X (hemp ▸ Finset.mem_filter.mpr ⟨hX, h2⟩)), hτch⟩
        exact (le_sup_left.trans le_sup_left : Base ≤ M₃) (mem_map_iff.mpr ⟨τ, hτBase, rfl⟩)
      · have hnot_both : ¬ (Cpos ∈ τ ∧ Cneg ∈ τ) := fun ⟨hp, hn⟩ ↦
          (hτch hp hn (slicePos_ne_sliceNeg hsC)).elim hnot_Cpos_Cneg hnot_Cneg_Cpos
        let τ_ab := τ.filter (fun X ↦ X ∈ P0 \ {C} ∧ C ⊂ X)
        let τ_lo := τ.filter (fun X ↦ X ∈ P0 \ {C} ∧ X ⊂ C)
        have hpart : τ = τ_ab ∪ (τ_mid ∪ τ_lo) := by
          ext X
          simp only [τ_ab, τ_mid, τ_lo, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hX
            rcases (hP1_eq ▸ hτsub hX) with hXbase | hXnew
            · obtain ⟨Y, hYmid⟩ := hmid_ne
              have hYτ : Y ∈ τ := (Finset.mem_filter.mp hYmid).1
              have hYnew := (Finset.mem_filter.mp hYmid).2
              have hXYne : X ≠ Y := fun h ↦ by
                rw [h] at hXbase
                rcases hYnew with rfl | rfl | rfl
                · exact hCpos_not hXbase.1
                · exact hCneg_not hXbase.1
                · exact hCzero_not hXbase.1
              rcases hτch hX hYτ hXYne with hXY | hYX
              · have hYC : Y ⊂ C := by
                  rcases hYnew with rfl | rfl | rfl
                  · exact hCpos_ssub_C
                  · exact hCneg_ssub_C
                  · exact hCzero_ssub_C
                exact Or.inr (Or.inr ⟨hX, hXbase, hXY.trans_ssubset hYC⟩)
              · have hC0Y : Czero ⊆ Y := by
                  rcases hYnew with rfl | rfl | rfl
                  · exact hC0_sub_Cp
                  · exact hC0_sub_Cn
                  · exact Subset.rfl
                exact Or.inl ⟨hX, hXbase, hCzero_sub_imp X hXbase (hC0Y.trans hYX)⟩
            · exact Or.inr (Or.inl ⟨hX, hXnew⟩)
          · rintro (⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
        have hab_mem : τ_ab.Nonempty → τ_ab.image emb ∈ K₁ := fun hne ↦
          mem_map_iff.mpr ⟨τ_ab, mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
            ⟨(Finset.mem_filter.mp hX).2.1.1, (Finset.mem_filter.mp hX).2.2⟩,
            hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩, rfl⟩
        have hlo_sub : ∀ Y ∈ τ_mid, ∀ X ∈ τ_lo, X ⊆ Y := fun Y hY X hX ↦ by
          have hYτ := (Finset.mem_filter.mp hY).1
          have hYnew := (Finset.mem_filter.mp hY).2
          have hXτ := (Finset.mem_filter.mp hX).1
          have hXbase := (Finset.mem_filter.mp hX).2.1
          have hXC := (Finset.mem_filter.mp hX).2.2
          have hXYne : X ≠ Y := fun h ↦ by
            rw [h] at hXbase
            rcases hYnew with rfl | rfl | rfl
            · exact hCpos_not hXbase.1
            · exact hCneg_not hXbase.1
            · exact hCzero_not hXbase.1
          rcases hτch hXτ hYτ hXYne with hXY | hYX
          · exact hXY
          · have hC0Y : Czero ⊆ Y := by
              rcases hYnew with rfl | rfl | rfl
              · exact hC0_sub_Cp
              · exact hC0_sub_Cn
              · exact Subset.rfl
            exact False.elim (((hCzero_sub_imp X hXbase (hC0Y.trans hYX)).trans hXC).ne rfl)
        by_cases h0 : Czero ∈ τ
        · have hlo_zero : τ_lo.Nonempty → τ_lo.image emb ∈ Dzero := fun hne ↦
            mem_map_iff.mpr ⟨τ_lo, mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
              ⟨(Finset.mem_filter.mp hX).2.1.1, (Finset.mem_filter.mp hX).2.2,
                hlo_sub Czero (Finset.mem_filter.mpr ⟨h0, Or.inr (Or.inr rfl)⟩) X hX⟩,
              hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩, rfl⟩
          by_cases hn : Cneg ∈ τ
          · have hmid_sub : τ_mid.image emb ∈ simplex {vn, v0} :=
              mem_simplex.mpr ⟨hmid_ne.image _, fun x hx ↦ by
                obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hx
                rcases (Finset.mem_filter.mp hY).2 with rfl | rfl | rfl
                · exact False.elim (hnot_both ⟨(Finset.mem_filter.mp hY).1, hn⟩)
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            have hle : disjJoin K₁ (disjJoin (simplex {vn, v0}) Dzero) ≤ M₃ := by
              calc disjJoin K₁ (disjJoin (simplex {vn, v0}) Dzero)
                  ≤ disjJoin K₁ (disjJoin (point vn) Dneg ⊔
                      disjJoin (simplex {vn, v0}) (ballBoundary Dneg m)) := by
                    rw [hDneg_bdry, disjJoin_sup_right]; exact le_sup_right
                _ ≤ M₃ := le_sup_right
            exact hle (hassemble _ _ τ τ_ab τ_mid τ_lo hpart hab_mem hmid_sub hlo_zero)
          · have hmid_sub : τ_mid.image emb ∈ simplex {vp, v0} :=
              mem_simplex.mpr ⟨hmid_ne.image _, fun x hx ↦ by
                obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hx
                rcases (Finset.mem_filter.mp hY).2 with rfl | rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact False.elim (hn (Finset.mem_filter.mp hY).1)
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            have hle : disjJoin K₁ (disjJoin (simplex {vp, v0}) Dzero) ≤ M₃ := by
              calc disjJoin K₁ (disjJoin (simplex {vp, v0}) Dzero)
                  ≤ disjJoin K₁ (disjJoin (point vp) Dpos ⊔
                      disjJoin (simplex {vp, v0}) Dzero) := by
                    rw [disjJoin_sup_right]; exact le_sup_right
                _ ≤ Fixed₂ := le_sup_right
                _ ≤ M₃ := le_sup_left
            exact hle (hassemble _ _ τ τ_ab τ_mid τ_lo hpart hab_mem hmid_sub hlo_zero)
        · by_cases hp : Cpos ∈ τ
          · have hmid_eq : τ_mid = {Cpos} := by
              ext Y; simp only [τ_mid, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun ⟨hYτ, hY⟩ ↦ hY.elim id fun h ↦ h.elim
                (fun e ↦ False.elim (hnot_both ⟨hp, e ▸ hYτ⟩)) (fun e ↦ False.elim (h0 (e ▸ hYτ))),
                fun e ↦ ⟨e ▸ hp, Or.inl e⟩⟩
            have hlo_pos : τ_lo.Nonempty → τ_lo.image emb ∈ Dpos := fun hne ↦
              mem_map_iff.mpr ⟨τ_lo, mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
                ⟨(Finset.mem_filter.mp hX).2.1.1, (Finset.mem_filter.mp hX).2.2,
                  hlo_sub Cpos (Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩) X hX⟩,
                hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩, rfl⟩
            have hle : disjJoin K₁ (disjJoin (point vp) Dpos) ≤ M₃ := by
              calc disjJoin K₁ (disjJoin (point vp) Dpos)
                  ≤ disjJoin K₁ (disjJoin (point vp) Dpos ⊔
                      disjJoin (simplex {vp, v0}) Dzero) := by
                    rw [disjJoin_sup_right]; exact le_sup_left
                _ ≤ Fixed₂ := le_sup_right
                _ ≤ M₃ := le_sup_left
            exact hle (hassemble _ _ τ τ_ab τ_mid τ_lo hpart hab_mem
              (by rw [hmid_eq, Finset.image_singleton]; exact mem_point.mpr rfl) hlo_pos)
          · have hn : Cneg ∈ τ := by
              obtain ⟨Y, hY⟩ := hmid_ne
              rcases (Finset.mem_filter.mp hY).2 with rfl | rfl | rfl
              · exact False.elim (hp (Finset.mem_filter.mp hY).1)
              · exact (Finset.mem_filter.mp hY).1
              · exact False.elim (h0 (Finset.mem_filter.mp hY).1)
            have hmid_eq : τ_mid = {Cneg} := by
              ext Y; simp only [τ_mid, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun ⟨hYτ, hY⟩ ↦ hY.elim (fun e ↦ False.elim (hp (e ▸ hYτ))) fun h ↦
                h.elim id (fun e ↦ False.elim (h0 (e ▸ hYτ))),
                fun e ↦ ⟨e ▸ hn, Or.inr (Or.inl e)⟩⟩
            have hlo_neg : τ_lo.Nonempty → τ_lo.image emb ∈ Dneg := fun hne ↦
              mem_map_iff.mpr ⟨τ_lo, mem_faceOrderComplex_iff.mpr ⟨hne, fun X hX ↦
                ⟨(Finset.mem_filter.mp hX).2.1.1, (Finset.mem_filter.mp hX).2.2,
                  hlo_sub Cneg (Finset.mem_filter.mpr ⟨hn, Or.inr (Or.inl rfl)⟩) X hX⟩,
                hτch.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩, rfl⟩
            have hle : disjJoin K₁ (disjJoin (point vn) Dneg) ≤ M₃ := by
              calc disjJoin K₁ (disjJoin (point vn) Dneg)
                  ≤ disjJoin K₁ (disjJoin (point vn) Dneg ⊔
                      disjJoin (simplex {vn, v0}) (ballBoundary Dneg m)) := by
                    rw [disjJoin_sup_right]; exact le_sup_left
                _ ≤ M₃ := le_sup_right
            exact hle (hassemble _ _ τ τ_ab τ_mid τ_lo hpart hab_mem
              (by rw [hmid_eq, Finset.image_singleton]; exact mem_point.mpr rfl) hlo_neg)
  rw [hM₀_eq, ← hM₃_eq]
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Hyperplane-Slicing Stellar Equivalence**: for any polytopal complex `𝒞` in a
finite-dimensional real normed space `E`, any continuous affine functional `g : E →ᴬ[ℝ] ℝ`, and any
embedding `emb : Set E ↪ κ` into an infinite vertex type `κ`, the embedded face order complexes of
`𝒞` and `slicePolytopalComplex 𝒞 g` are intrinsically stellar equivalent. -/
theorem stellarEquivalent_faceOrderComplex_slice
    {κ : Type*} [DecidableEq κ] [Infinite κ]
    {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞) (g : E →ᴬ[ℝ] ℝ)
    (emb : Set E ↪ κ) :
    StellarEquivalent ((faceOrderComplex 𝒞).map emb)
      ((faceOrderComplex (slicePolytopalComplex 𝒞 g)).map emb) := by
  classical
  have hind : ∀ n : ℕ, ∀ (S : Finset (Set E)), S.card = n →
      (S : Set (Set E)) ⊆ {C ∈ 𝒞 | IsSplitBy C g} → UpwardDim 𝒞 g (S : Set (Set E)) →
      StellarEquivalent ((faceOrderComplex (partialSlice 𝒞 g (S : Set (Set E)))).map emb)
        ((faceOrderComplex (slicePolytopalComplex 𝒞 g)).map emb) := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ _
      rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, partialSlice_empty]
    | succ n ih =>
      intro S hcard hS hup
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C, hCS, hmin⟩ :=
        S.exists_min_image (fun D : Set E ↦ Module.finrank ℝ (affineSpan ℝ D).direction) hSne
      have hmin' : ∀ D ∈ (S : Set (Set E)),
          Module.finrank ℝ (affineSpan ℝ C).direction ≤
            Module.finrank ℝ (affineSpan ℝ D).direction :=
        fun D hD ↦ hmin D hD
      have hstep := singleCell_slice_stellarEquivalent h𝒞 g hS hup hCS hmin' emb
      have hS'_eq : ((S.erase C : Finset (Set E)) : Set (Set E)) = (S : Set (Set E)) \ {C} := by
        simp [Finset.coe_erase]
      have hS'_sub : ((S.erase C : Finset (Set E)) : Set (Set E)) ⊆ {D ∈ 𝒞 | IsSplitBy D g} :=
        hS'_eq ▸ sdiff_subset.trans hS
      have hS'_up : UpwardDim 𝒞 g ((S.erase C : Finset (Set E)) : Set (Set E)) := by
        rw [hS'_eq]
        intro A ⟨hAS, _⟩ D hD hsD hDnS'
        by_cases hDC : D = C
        · exact hDC ▸ hmin' A hAS
        · exact hup A hAS D hD hsD (fun hDS ↦ hDnS' ⟨hDS, hDC⟩)
      have hcard' : (S.erase C).card = n := by rw [Finset.card_erase_of_mem hCS, hcard]; omega
      have hrest := ih (S.erase C) hcard' hS'_sub hS'_up
      rw [hS'_eq] at hrest
      exact hstep.trans hrest
  have hfin : {C ∈ 𝒞 | IsSplitBy C g}.Finite :=
    h𝒞.finite.subset (show {C ∈ 𝒞 | IsSplitBy C g} ⊆ 𝒞 from fun _ h ↦ h.1)
  let S₀ : Finset (Set E) := hfin.toFinset
  have hS₀_coe : (S₀ : Set (Set E)) = {C ∈ 𝒞 | IsSplitBy C g} := hfin.coe_toFinset
  have h := hind S₀.card S₀ rfl (hS₀_coe ▸ Subset.rfl) (by
    rw [hS₀_coe]; intro _ _ D hD hsD hnot; exact False.elim (hnot ⟨hD, hsD⟩))
  rwa [hS₀_coe, partialSlice_splitSet] at h

end SlicingStellar

/-! ### 2. Common Hyperplane Arrangement Equivalence -/

section CommonArrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The collection of closed simplices of a geometric simplicial complex. -/
private def simplexCells (K : Geometry.SimplicialComplex ℝ E) : Set (Set E) :=
  (fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' K.faces

omit [FiniteDimensional ℝ E] in
private lemma sUnion_simplexCells (K : Geometry.SimplicialComplex ℝ E) :
    ⋃₀ simplexCells K = K.space := by
  ext x
  simp only [simplexCells, mem_sUnion, mem_image, Geometry.SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hx⟩ ↦ ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, hx⟩⟩

/-- Every finite geometric simplicial complex defines a polytopal complex of closed simplices. -/
private lemma isPolytopalComplex_simplexCells {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) : IsPolytopalComplex (simplexCells K) where
  finite := hKfin.image _
  nonempty := by
    rintro _ ⟨s, hs, rfl⟩
    exact convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr (K.isRelLowerSet_faces hs).1)
  isCompact := by
    rintro _ ⟨s, _, rfl⟩
    exact s.finite_toSet.isCompact_convexHull ℝ
  isConvexPolyhedron := by
    rintro _ ⟨s, hs, rfl⟩
    exact (K.indep hs).isConvexPolyhedron_convexHull
  face_mem := by
    classical
    rintro _ ⟨s, hs, rfl⟩ F hF hFne
    let t : Finset E := s.filter (· ∈ F)
    have hF_eq : F = convexHull ℝ (t : Set E) := by
      refine Subset.antisymm ?_ (convexHull_min ?_ (hF.convex (convex_convexHull ℝ _)))
      · intro x hxF
        have hxH : x ∈ convexHull ℝ (s : Set E) := hF.subset hxF
        rw [Finset.mem_convexHull'] at hxH ⊢
        obtain ⟨w, hw0, hw1, hwx⟩ := hxH
        have hv_mem : ∀ v ∈ s, w v ≠ 0 → v ∈ F := by
          intro v hvs hne
          have hpos : 0 < w v := lt_of_le_of_ne (hw0 v hvs) hne.symm
          have hle1 : w v ≤ 1 := by
            rw [← hw1]
            exact Finset.single_le_sum (fun u hu ↦ hw0 u hu) hvs
          rcases hle1.eq_or_lt with hwv1 | hwvlt
          · have hsum_er : ∑ u ∈ s.erase v, w u = 0 := by
              have h := Finset.add_sum_erase s w hvs
              linarith
            have hzero_er : ∀ u ∈ s.erase v, w u = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
                hw0 u (Finset.mem_of_mem_erase hu)).mp hsum_er
            have hxv : x = v := by
              rw [← hwx, ← Finset.add_sum_erase _ _ hvs, hwv1, one_smul,
                Finset.sum_eq_zero (fun u hu ↦ by simp [hzero_er u hu]), add_zero]
            exact hxv ▸ hxF
          · set a : ℝ := w v
            set b : ℝ := 1 - w v
            have hbpos : 0 < b := sub_pos.mpr hwvlt
            set y : E := b⁻¹ • ∑ u ∈ s.erase v, w u • u
            have hvH : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hvs
            have hyH : y ∈ convexHull ℝ (s : Set E) := by
              rw [Finset.mem_convexHull']
              let w' : E → ℝ := fun u ↦ if u = v then 0 else b⁻¹ * w u
              have hw'0 : ∀ u ∈ s, 0 ≤ w' u := fun u hu ↦ by
                dsimp only [w']
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (inv_nonneg.mpr hbpos.le) (hw0 u hu)
              have hw'1 : ∑ u ∈ s, w' u = 1 := by
                rw [← Finset.add_sum_erase _ _ hvs]
                have h1 : w' v = 0 := by simp [w']
                have h2 : ∑ u ∈ s.erase v, w' u = b⁻¹ * ∑ u ∈ s.erase v, w u := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u hu ↦ ?_
                  simp only [w', Finset.ne_of_mem_erase hu, ite_false]
                have h3 : ∑ u ∈ s.erase v, w u = b := by
                  have := Finset.add_sum_erase s w hvs
                  linarith
                rw [h1, zero_add, h2, h3, inv_mul_cancel₀ hbpos.ne']
              refine ⟨w', hw'0, hw'1, ?_⟩
              rw [← Finset.add_sum_erase _ _ hvs]
              have h1 : w' v • v = 0 := by simp [w']
              rw [h1, zero_add]
              simp only [y, Finset.smul_sum]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp only [w', Finset.ne_of_mem_erase hu, ite_false, mul_smul]
            have hx_seg : x ∈ openSegment ℝ v y := by
              refine ⟨a, b, hpos, hbpos, add_sub_cancel _ _, ?_⟩
              rw [← hwx, ← Finset.add_sum_erase _ _ hvs]
              simp only [a, b, y, smul_smul, mul_inv_cancel₀ hbpos.ne', one_smul]
            exact hF.isExtreme.left_mem_of_mem_openSegment hvH hyH hxF hx_seg
        have hsum_t : ∑ v ∈ t, w v = 1 := by
          rw [← hw1]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvs hvt ↦ ?_
          by_contra hne
          exact hvt (Finset.mem_filter.mpr ⟨hvs, hv_mem v hvs hne⟩)
        refine ⟨w, fun v hv ↦ hw0 v (Finset.mem_filter.mp hv).1, hsum_t, ?_⟩
        rw [← hwx]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvs hvt ↦ ?_
        by_contra hne
        have hwv : w v ≠ 0 := fun h ↦ hne (by simp [h])
        exact hvt (Finset.mem_filter.mpr ⟨hvs, hv_mem v hvs hwv⟩)
      · intro v hv
        exact (Finset.mem_filter.mp hv).2
    have htne : t.Nonempty := by
      have : (t : Set E).Nonempty := convexHull_nonempty_iff.mp (hF_eq ▸ hFne)
      exact Finset.coe_nonempty.mp this
    exact ⟨t, K.down_closed hs (Finset.filter_subset _ _) htne, hF_eq.symm⟩
  inter_isExposed := by
    classical
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    rw [K.convexHull_inter_convexHull hs₁ hs₂]
    have hextr := (K.indep hs₁).isExtreme_convexHull {v : s₁ | (v : E) ∈ s₂}
    have hrange : range ((↑) : s₁ → E) = (s₁ : Set E) := by
      ext x; simp
    have himg : ((↑) : s₁ → E) '' {v : s₁ | (v : E) ∈ s₂} =
        ((s₁ : Set E) ∩ (s₂ : Set E)) := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_inter_iff, Finset.mem_coe]
      exact ⟨fun ⟨_, hx1, hx2, h⟩ ↦ h ▸ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨x, hx1, hx2, rfl⟩⟩
    rw [hrange, himg] at hextr
    exact hextr.isExposed_of_isConvexPolyhedron
      ((K.indep hs₁).isConvexPolyhedron_convexHull) (convex_convexHull ℝ _)

omit [FiniteDimensional ℝ E] in
private lemma subset_of_mem_slicePolytopalComplex {𝒞 : Set (Set E)} {g : E →ᴬ[ℝ] ℝ}
    {C' : Set E} (hC' : C' ∈ slicePolytopalComplex 𝒞 g) : ∃ C ∈ 𝒞, C' ⊆ C := by
  rcases hC' with ⟨hC', _⟩ | hpiece
  · exact ⟨C', hC', Subset.rfl⟩
  · obtain ⟨C, ⟨hC, _⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hpiece
    · exact ⟨C, hC, fun _ h ↦ h.1⟩
    · exact ⟨C, hC, fun _ h ↦ h.1⟩
    · exact ⟨C, hC, fun _ h ↦ h.1⟩

omit [FiniteDimensional ℝ E] in
private lemma sUnion_slicePolytopalComplex {𝒞 : Set (Set E)} (g : E →ᴬ[ℝ] ℝ) :
    ⋃₀ slicePolytopalComplex 𝒞 g = ⋃₀ 𝒞 := by
  ext x
  simp only [mem_sUnion]
  constructor
  · rintro ⟨C', hC', hx⟩
    obtain ⟨C, hC, hsub⟩ := subset_of_mem_slicePolytopalComplex hC'
    exact ⟨C, hC, hsub hx⟩
  · rintro ⟨C, hC, hx⟩
    by_cases hs : IsSplitBy C g
    · rcases le_total 0 (g x) with hgx | hgx
      · exact ⟨slicePos C g, Or.inr (mem_iUnion₂.mpr ⟨C, ⟨hC, hs⟩, Or.inl rfl⟩), ⟨hx, hgx⟩⟩
      · exact ⟨sliceNeg C g, Or.inr (mem_iUnion₂.mpr ⟨C, ⟨hC, hs⟩, Or.inr (Or.inl rfl)⟩),
          ⟨hx, hgx⟩⟩
    · exact ⟨C, Or.inl ⟨hC, hs⟩, hx⟩

omit [FiniteDimensional ℝ E] in
private lemma isSplitBy_mono {A B : Set E} {h : E →ᴬ[ℝ] ℝ} (hsub : A ⊆ B)
    (hs : IsSplitBy A h) : IsSplitBy B h :=
  ⟨let ⟨x, hx, hpos⟩ := hs.1; ⟨x, hsub hx, hpos⟩,
    let ⟨y, hy, hneg⟩ := hs.2; ⟨y, hsub hy, hneg⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma not_isSplitBy_slicePolytopalComplex_self {𝒞 : Set (Set E)} (g : E →ᴬ[ℝ] ℝ)
    {C' : Set E} (hC' : C' ∈ slicePolytopalComplex 𝒞 g) : ¬ IsSplitBy C' g := by
  rcases hC' with ⟨_, hns⟩ | hpiece
  · exact hns
  · obtain ⟨C, _, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hpiece
    · rintro ⟨_, ⟨y, hy, hgy⟩⟩; linarith [hy.2]
    · rintro ⟨⟨x, hx, hgx⟩, _⟩; linarith [hx.2]
    · rintro ⟨⟨x, hx, hgx⟩, _⟩; linarith [hx.2]

omit [FiniteDimensional ℝ E] in
private lemma not_isSplitBy_slicePolytopalComplex_of_not {𝒞 : Set (Set E)} {g h : E →ᴬ[ℝ] ℝ}
    (hns : ∀ C ∈ 𝒞, ¬ IsSplitBy C h) {C' : Set E} (hC' : C' ∈ slicePolytopalComplex 𝒞 g) :
    ¬ IsSplitBy C' h := by
  obtain ⟨C, hC, hsub⟩ := subset_of_mem_slicePolytopalComplex hC'
  exact fun hs ↦ hns C hC (isSplitBy_mono hsub hs)

omit [FiniteDimensional ℝ E] in
private lemma isPolytopalComplex_foldl_slice {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞)
    (gs : List (E →ᴬ[ℝ] ℝ)) : IsPolytopalComplex (gs.foldl slicePolytopalComplex 𝒞) := by
  induction gs generalizing 𝒞 with
  | nil => exact h𝒞
  | cons g gs ih => exact ih (h𝒞.slice g)

omit [FiniteDimensional ℝ E] in
private lemma sUnion_foldl_slice (𝒞 : Set (Set E)) (gs : List (E →ᴬ[ℝ] ℝ)) :
    ⋃₀ (gs.foldl slicePolytopalComplex 𝒞) = ⋃₀ 𝒞 := by
  induction gs generalizing 𝒞 with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons, ih, sUnion_slicePolytopalComplex]

omit [FiniteDimensional ℝ E] in
private lemma not_isSplitBy_foldl_slice (𝒞 : Set (Set E)) (gs : List (E →ᴬ[ℝ] ℝ)) :
    ∀ g ∈ gs, ∀ C ∈ gs.foldl slicePolytopalComplex 𝒞, ¬ IsSplitBy C g := by
  induction gs generalizing 𝒞 with
  | nil => intro g hg; cases hg
  | cons g₀ gs ih =>
    intro g hg C hC
    rw [List.foldl_cons] at hC
    rcases List.mem_cons.mp hg with rfl | hgs
    · have hstep : ∀ (ls : List (E →ᴬ[ℝ] ℝ)) (𝒟 : Set (Set E)),
          (∀ D ∈ 𝒟, ¬ IsSplitBy D g) →
          ∀ D ∈ ls.foldl slicePolytopalComplex 𝒟, ¬ IsSplitBy D g := by
        intro ls
        induction ls with
        | nil => intro 𝒟 h𝒟 D hD; exact h𝒟 D hD
        | cons l ls ihl =>
          intro 𝒟 h𝒟 D hD
          exact ihl _ (fun _ h ↦ not_isSplitBy_slicePolytopalComplex_of_not h𝒟 h) D hD
      exact hstep gs (slicePolytopalComplex 𝒞 g)
        (fun _ h ↦ not_isSplitBy_slicePolytopalComplex_self g h) C hC
    · exact ih (slicePolytopalComplex 𝒞 g₀) g hgs C hC

private lemma stellarEquivalent_foldl_slice
    {κ : Type*} [DecidableEq κ] [Infinite κ]
    {𝒞 : Set (Set E)} (h𝒞 : IsPolytopalComplex 𝒞) (gs : List (E →ᴬ[ℝ] ℝ))
    (emb : Set E ↪ κ) :
    StellarEquivalent ((faceOrderComplex 𝒞).map emb)
      ((faceOrderComplex (gs.foldl slicePolytopalComplex 𝒞)).map emb) := by
  induction gs generalizing 𝒞 with
  | nil => exact StellarEquivalent.refl _
  | cons g gs ih =>
    rw [List.foldl_cons]
    exact (stellarEquivalent_faceOrderComplex_slice h𝒞 g emb).trans (ih (h𝒞.slice g))

/-- A subset cut out by non-strict inequalities drawn from `±gs`. -/
private def DefinedBy (gs : List (E →ᴬ[ℝ] ℝ)) (C : Set E) : Prop :=
  ∃ L : Finset (E →ᴬ[ℝ] ℝ), (∀ h ∈ L, h ∈ gs ∨ -h ∈ gs) ∧ C = {x | ∀ h ∈ L, h x ≤ 0}

omit [FiniteDimensional ℝ E] in
private lemma definedBy_slicePolytopalComplex {gs : List (E →ᴬ[ℝ] ℝ)} {𝒞 : Set (Set E)}
    {g : E →ᴬ[ℝ] ℝ} (hg : g ∈ gs) (hdef : ∀ C ∈ 𝒞, DefinedBy gs C) :
    ∀ C' ∈ slicePolytopalComplex 𝒞 g, DefinedBy gs C' := by
  classical
  intro C' hC'
  rcases hC' with ⟨hC', _⟩ | hpiece
  · exact hdef C' hC'
  · obtain ⟨C, ⟨hC, _⟩, rfl | rfl | rfl⟩ := mem_iUnion₂.mp hpiece
    · obtain ⟨L, hL, rfl⟩ := hdef C hC
      refine ⟨insert (-g) L, fun h hh ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hh with rfl | hhL
        · exact Or.inr (by simpa using hg)
        · exact hL h hhL
      · ext x
        simp only [mem_slicePos, mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
          ContinuousAffineMap.neg_apply, neg_nonpos, and_comm]
    · obtain ⟨L, hL, rfl⟩ := hdef C hC
      refine ⟨insert g L, fun h hh ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hh with rfl | hhL
        · exact Or.inl hg
        · exact hL h hhL
      · ext x
        simp only [mem_sliceNeg, mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, and_comm]
    · obtain ⟨L, hL, rfl⟩ := hdef C hC
      refine ⟨insert g (insert (-g) L), fun h hh ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hh with rfl | hh'
        · exact Or.inl hg
        · rcases Finset.mem_insert.mp hh' with rfl | hhL
          · exact Or.inr (by simpa using hg)
          · exact hL h hhL
      · ext x
        simp only [mem_sliceZero, mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
          ContinuousAffineMap.neg_apply, neg_nonpos]
        constructor
        · rintro ⟨hx, hgx⟩
          exact ⟨hgx.le, hgx.ge, hx⟩
        · rintro ⟨hle, hge, hx⟩
          exact ⟨hx, le_antisymm hle hge⟩

omit [FiniteDimensional ℝ E] in
private lemma definedBy_foldl_slice {gs : List (E →ᴬ[ℝ] ℝ)} {𝒞 : Set (Set E)}
    (ls : List (E →ᴬ[ℝ] ℝ)) (hls : ∀ g ∈ ls, g ∈ gs) (hdef : ∀ C ∈ 𝒞, DefinedBy gs C) :
    ∀ C ∈ ls.foldl slicePolytopalComplex 𝒞, DefinedBy gs C := by
  induction ls generalizing 𝒞 with
  | nil => exact hdef
  | cons g ls ih =>
    rw [List.foldl_cons]
    exact ih (fun h hh ↦ hls h (List.mem_cons_of_mem g hh))
      (definedBy_slicePolytopalComplex (hls g (List.mem_cons_self ..)) hdef)

/-- Every point in the underlying space of a polytopal complex lies in the intrinsic interior of
some cell (specifically, a minimum-dimension cell containing it). -/
private lemma exists_mem_intrinsicInterior_of_mem_sUnion {𝒞 : Set (Set E)}
    (h𝒞 : IsPolytopalComplex 𝒞) {x : E} (hx : x ∈ ⋃₀ 𝒞) :
    ∃ D ∈ 𝒞, x ∈ intrinsicInterior ℝ D := by
  classical
  have hSfin : {D ∈ 𝒞 | x ∈ D}.Finite := h𝒞.finite.subset fun _ h ↦ h.1
  let S : Finset (Set E) := hSfin.toFinset
  have hSne : S.Nonempty := by
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    exact ⟨C, hSfin.mem_toFinset.mpr ⟨hC, hxC⟩⟩
  obtain ⟨D, hDS, hmin⟩ :=
    S.exists_min_image (fun C : Set E ↦ Module.finrank ℝ (affineSpan ℝ C).direction) hSne
  obtain ⟨hD, hxD⟩ := hSfin.mem_toFinset.mp hDS
  have hDpoly := h𝒞.isConvexPolyhedron D hD
  obtain ⟨m, g, hDeq⟩ := isConvexPolyhedron_iff.mp hDpoly
  have hxD' : ∀ i, g i x ≤ 0 := by rwa [hDeq] at hxD
  let I : Finset (Fin m) := Finset.univ.filter (fun i ↦ g i x = 0)
  let F : Set E := {y | (∀ i, g i y ≤ 0) ∧ ∀ i ∈ I, g i y = 0}
  have hFexp : IsExposed ℝ D F := hDeq ▸ TauCeti.isExposed_setOf_active g I
  have hxF : x ∈ F := ⟨hxD', fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  have hFD : F = D := by
    by_contra hne
    have hF𝒞 : F ∈ 𝒞 := h𝒞.face_mem D hD F hFexp ⟨x, hxF⟩
    have hFS : F ∈ S := hSfin.mem_toFinset.mpr ⟨hF𝒞, hxF⟩
    have hle := hmin F hFS
    have hlt := finrank_direction_lt_of_isExposed_ssubset hDpoly hFexp ⟨x, hxF⟩ hne
    omega
  have hzero_span : ∀ i ∈ I, ∀ y ∈ affineSpan ℝ D, g i y = 0 := by
    intro i hi y hy
    let A : AffineSubspace ℝ E :=
      AffineSubspace.mk' x (LinearMap.ker (g i).contLinear.toLinearMap)
    have hDA : D ⊆ (A : Set E) := fun z hzD ↦ by
      have hzF : z ∈ F := hFD ▸ hzD
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
      have hsub : (g i).contLinear (z -ᵥ x) = g i z - g i x :=
        (g i).contLinear_apply_vsub z x
      change (g i).contLinear (z -ᵥ x) = 0
      rw [hsub, hzF.2 i hi, (Finset.mem_filter.mp hi).2, sub_self]
    have hyA : y ∈ A := affineSpan_le.mpr hDA hy
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker] at hyA
    have hsub : (g i).contLinear (y -ᵥ x) = g i y - g i x :=
      (g i).contLinear_apply_vsub y x
    have hzero : (g i).contLinear (y -ᵥ x) = 0 := hyA
    have hgx : g i x = 0 := (Finset.mem_filter.mp hi).2
    linarith
  let U : Set (affineSpan ℝ D) := ⋂ i ∈ (Finset.univ \ I), {y : affineSpan ℝ D | g i y < 0}
  have hUopen : IsOpen U :=
    isOpen_biInter_finset fun i _ ↦
      isOpen_lt ((g i).continuous.comp continuous_subtypeVal) continuous_const
  have hxU : (⟨x, subset_affineSpan ℝ D hxD⟩ : affineSpan ℝ D) ∈ U := by
    simp only [U, mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_ofPred_eq]
    intro i hi
    have hne : g i x ≠ 0 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact lt_of_le_of_ne (hxD' i) hne
  have hUsub : U ⊆ ((↑) : affineSpan ℝ D → E) ⁻¹' D := by
    intro y hyU
    have hy : y.val ∈ {z : E | ∀ i, g i z ≤ 0} := by
      intro i
      by_cases hi : i ∈ I
      · exact (hzero_span i hi y.val y.property).le
      · simp only [U, mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_ofPred_eq] at hyU
        exact (hyU i hi).le
    exact hDeq.symm ▸ hy
  refine ⟨D, hD, mem_intrinsicInterior.mpr ⟨⟨x, subset_affineSpan ℝ D hxD⟩, ?_, rfl⟩⟩
  exact mem_interior.mpr ⟨U, hUsub, hUopen, hxU⟩

omit [FiniteDimensional ℝ E] in
/-- If an affine functional `h` does not split a set `C` and satisfies `h x ≤ 0` at a point `x` in
the intrinsic interior of `C`, then `h ≤ 0` everywhere on `C`. -/
private lemma nonpos_of_not_isSplitBy_of_mem_intrinsicInterior {C : Set E}
    {h : E →ᴬ[ℝ] ℝ} (hns : ¬ IsSplitBy C h)
    {x : E} (hx : x ∈ intrinsicInterior ℝ C) (hhx : h x ≤ 0) :
    ∀ y ∈ C, h y ≤ 0 := by
  intro y hy
  by_contra hlt
  push Not at hlt
  rcases hhx.lt_or_eq with hhx_lt | hhx_eq
  · exact hns ⟨⟨y, hy, hlt⟩, ⟨x, intrinsicInterior_subset hx, hhx_lt⟩⟩
  · obtain ⟨x', hx'_int, hx'_eq⟩ := mem_intrinsicInterior.mp hx
    have hv : y -ᵥ x ∈ (affineSpan ℝ C).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy)
        (subset_affineSpan ℝ C (intrinsicInterior_subset hx))
    let φ : ℝ → affineSpan ℝ C := fun t ↦
      ⟨(-t) • (y -ᵥ x) +ᵥ x,
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (-t) hv)
          (subset_affineSpan ℝ C (intrinsicInterior_subset hx))⟩
    have hφ_cont : Continuous φ :=
      Continuous.subtype_mk
        ((continuous_neg.smul continuous_const).add continuous_const) _
    have hφ0 : φ 0 = x' := by
      ext
      simp [φ, hx'_eq]
    have hopen : IsOpen (φ ⁻¹' interior (((↑) : affineSpan ℝ C → E) ⁻¹' C)) :=
      isOpen_interior.preimage hφ_cont
    have h0mem : (0 : ℝ) ∈ φ ⁻¹' interior (((↑) : affineSpan ℝ C → E) ⁻¹' C) := by
      simpa [hφ0] using hx'_int
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]
      linarith
    have hz_int : φ (ε / 2) ∈ interior (((↑) : affineSpan ℝ C → E) ⁻¹' C) := hball ht_mem
    have hzC : (φ (ε / 2) : E) ∈ C :=
      interior_subset (s := ((↑) : affineSpan ℝ C → E) ⁻¹' C) hz_int
    have hhz : h (φ (ε / 2) : E) < 0 := by
      have heval : h (φ (ε / 2) : E) = -(ε / 2) * (h y - h x) + h x := by
        change h ((-(ε / 2)) • (y -ᵥ x) +ᵥ x) = _
        rw [h.map_vadd, map_smul, smul_eq_mul, h.contLinear_apply_vsub y x, vadd_eq_add]
        rfl
      rw [heval, hhx_eq, sub_zero, add_zero]
      nlinarith [half_pos hεpos]
    exact hns ⟨⟨y, hy, hlt⟩, ⟨(φ (ε / 2) : E), hzC, hhz⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma isSplitBy_neg_iff (C : Set E) (h : E →ᴬ[ℝ] ℝ) :
    IsSplitBy C (-h) ↔ IsSplitBy C h := by
  constructor
  · rintro ⟨⟨x, hx, hpos⟩, ⟨y, hy, hneg⟩⟩
    exact ⟨⟨y, hy, by simpa using hneg⟩, ⟨x, hx, by simpa using hpos⟩⟩
  · rintro ⟨⟨x, hx, hpos⟩, ⟨y, hy, hneg⟩⟩
    exact ⟨⟨y, hy, by simpa using hneg⟩, ⟨x, hx, by simpa using hpos⟩⟩

/-- **Common Arrangement Stellar Equivalence**: if `A` and `B` are finite geometric simplicial
complexes in a finite-dimensional real normed space `E` with the same underlying space
`A.space = B.space`, then the face order complexes of their closed-simplex collections are
intrinsically stellar equivalent after embedding into any infinite ambient vertex type. -/
theorem stellarEquivalent_faceOrderComplex_of_same_space
    {κ : Type*} [DecidableEq κ] [Infinite κ]
    {A B : Geometry.SimplicialComplex ℝ E}
    (hAfin : A.faces.Finite) (hBfin : B.faces.Finite)
    (hspace : A.space = B.space)
    (emb : Set E ↪ κ) :
    StellarEquivalent
      ((faceOrderComplex ((fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' A.faces)).map emb)
      ((faceOrderComplex ((fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' B.faces)).map emb) := by
  classical
  set 𝒞A := simplexCells A
  set 𝒞B := simplexCells B
  have h𝒞A : IsPolytopalComplex 𝒞A := isPolytopalComplex_simplexCells hAfin
  have h𝒞B : IsPolytopalComplex 𝒞B := isPolytopalComplex_simplexCells hBfin
  have hUnion : ⋃₀ 𝒞A = ⋃₀ 𝒞B := by
    rw [sUnion_simplexCells, sUnion_simplexCells, hspace]
  -- Collect defining affine functionals for all cells of `𝒞A ∪ 𝒞B`.
  have hABfin : (𝒞A ∪ 𝒞B).Finite := h𝒞A.finite.union h𝒞B.finite
  have hcell_def : ∀ C : (𝒞A ∪ 𝒞B : Set (Set E)),
      ∃ L : Finset (E →ᴬ[ℝ] ℝ), C.val = {x | ∀ h ∈ L, h x ≤ 0} := by
    intro ⟨C, hC⟩
    have hpoly : IsConvexPolyhedron C :=
      hC.elim (h𝒞A.isConvexPolyhedron C) (h𝒞B.isConvexPolyhedron C)
    obtain ⟨n, f, hCeq⟩ := isConvexPolyhedron_iff.mp hpoly
    refine ⟨Finset.univ.image f, ?_⟩
    change C = _
    rw [hCeq]
    ext x
    simp only [mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
  choose Lcell hLcell using hcell_def
  let F_all : Finset (E →ᴬ[ℝ] ℝ) :=
    hABfin.toFinset.attach.biUnion fun C ↦ Lcell ⟨C.val, hABfin.mem_toFinset.mp C.property⟩
  let gs : List (E →ᴬ[ℝ] ℝ) := F_all.toList
  have hdef_of_mem : ∀ C ∈ 𝒞A ∪ 𝒞B, DefinedBy gs C := by
    intro C hC
    refine ⟨Lcell ⟨C, hC⟩, fun h hh ↦ Or.inl ?_, hLcell ⟨C, hC⟩⟩
    rw [Finset.mem_toList]
    exact Finset.mem_biUnion.mpr ⟨⟨C, hABfin.mem_toFinset.mpr hC⟩, Finset.mem_attach _ _, hh⟩
  set 𝒞A' := gs.foldl slicePolytopalComplex 𝒞A
  set 𝒞B' := gs.foldl slicePolytopalComplex 𝒞B
  have h𝒞A' : IsPolytopalComplex 𝒞A' := isPolytopalComplex_foldl_slice h𝒞A gs
  have h𝒞B' : IsPolytopalComplex 𝒞B' := isPolytopalComplex_foldl_slice h𝒞B gs
  have hUnion' : ⋃₀ 𝒞A' = ⋃₀ 𝒞B' := by
    rw [sUnion_foldl_slice, sUnion_foldl_slice, hUnion]
  have hdefA' : ∀ C ∈ 𝒞A', DefinedBy gs C :=
    definedBy_foldl_slice gs (fun _ h ↦ h) (fun C hC ↦ hdef_of_mem C (Or.inl hC))
  have hdefB' : ∀ C ∈ 𝒞B', DefinedBy gs C :=
    definedBy_foldl_slice gs (fun _ h ↦ h) (fun C hC ↦ hdef_of_mem C (Or.inr hC))
  have hnsA' : ∀ g ∈ gs, ∀ C ∈ 𝒞A', ¬ IsSplitBy C g := not_isSplitBy_foldl_slice 𝒞A gs
  have hnsB' : ∀ g ∈ gs, ∀ C ∈ 𝒞B', ¬ IsSplitBy C g := not_isSplitBy_foldl_slice 𝒞B gs
  have hsub_of_pair : ∀ {Q₁ Q₂ : Set (Set E)},
      IsPolytopalComplex Q₁ → IsPolytopalComplex Q₂ →
      ⋃₀ Q₁ = ⋃₀ Q₂ →
      (∀ C ∈ Q₁, DefinedBy gs C) → (∀ D ∈ Q₂, DefinedBy gs D) →
      (∀ g ∈ gs, ∀ C ∈ Q₁, ¬ IsSplitBy C g) → (∀ g ∈ gs, ∀ D ∈ Q₂, ¬ IsSplitBy D g) →
      Q₁ ⊆ Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂ hU hdef₁ hdef₂ hns₁ hns₂ C hC
    have hCne : (intrinsicInterior ℝ C).Nonempty :=
      (hQ₁.nonempty C hC).intrinsicInterior (hQ₁.isConvexPolyhedron C hC).convex
    obtain ⟨x, hxC⟩ := hCne
    have hxU : x ∈ ⋃₀ Q₂ := hU ▸ mem_sUnion.mpr ⟨C, hC, intrinsicInterior_subset hxC⟩
    obtain ⟨D, hD, hxD⟩ := exists_mem_intrinsicInterior_of_mem_sUnion hQ₂ hxU
    have hCD : C ⊆ D := by
      obtain ⟨L, hL, hDeq⟩ := hdef₂ D hD
      rw [hDeq]
      intro y hy h hh
      have hhx : h x ≤ 0 := (hDeq ▸ intrinsicInterior_subset hxD) h hh
      have hnsCh : ¬ IsSplitBy C h := by
        rcases hL h hh with hgs | hngs
        · exact hns₁ h hgs C hC
        · exact fun hs ↦ hns₁ (-h) hngs C hC ((isSplitBy_neg_iff C h).mpr hs)
      exact nonpos_of_not_isSplitBy_of_mem_intrinsicInterior hnsCh hxC hhx y hy
    have hDC : D ⊆ C := by
      obtain ⟨L, hL, hCeq⟩ := hdef₁ C hC
      rw [hCeq]
      intro y hy h hh
      have hhx : h x ≤ 0 := (hCeq ▸ intrinsicInterior_subset hxC) h hh
      have hnsDh : ¬ IsSplitBy D h := by
        rcases hL h hh with hgs | hngs
        · exact hns₂ h hgs D hD
        · exact fun hs ↦ hns₂ (-h) hngs D hD ((isSplitBy_neg_iff D h).mpr hs)
      exact nonpos_of_not_isSplitBy_of_mem_intrinsicInterior hnsDh hxD hhx y hy
    exact (Subset.antisymm hCD hDC) ▸ hD
  have heq' : 𝒞A' = 𝒞B' := Subset.antisymm
    (hsub_of_pair h𝒞A' h𝒞B' hUnion' hdefA' hdefB' hnsA' hnsB')
    (hsub_of_pair h𝒞B' h𝒞A' hUnion'.symm hdefB' hdefA' hnsB' hnsA')
  have hstA : StellarEquivalent ((faceOrderComplex 𝒞A).map emb) ((faceOrderComplex 𝒞A').map emb) :=
    stellarEquivalent_foldl_slice h𝒞A gs emb
  have hstB : StellarEquivalent ((faceOrderComplex 𝒞B).map emb) ((faceOrderComplex 𝒞B').map emb) :=
    stellarEquivalent_foldl_slice h𝒞B gs emb
  rw [heq'] at hstA
  exact hstA.trans hstB.symm

end CommonArrangement

end PaperLib

