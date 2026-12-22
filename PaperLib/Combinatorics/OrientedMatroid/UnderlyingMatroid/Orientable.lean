module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.OrientedMatroid.UnderlyingMatroid.Dual
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Orientable Matroids, Minor Closure, Ordered Representability, and the Fano Obstruction

This module defines `Matroid.IsOrientable`, proves its permanence under matroid isomorphisms,
duality, deletion, contraction, restriction, minors, and linear representability over any linearly
ordered field, constructs orientable witnesses (`freeOn`, `loopyOn`, `unif 2 4`), and proves
non-orientability of the Fano matroid $F_7$.

## Main declarations

- `Matroid.IsOrientable`: orientability predicate for finite matroids via rank-preserving
  chirotopes on `Fin n`.
- `Matroid.isOrientable_def`, `Matroid.isOrientable_iff`, `Matroid.IsOrientable.finite`.
- `OrientedMatroid.Chirotope.toMatroid_isOrientable`.
- `Matroid.IsOrientable.iso`, `Matroid.IsIso.isOrientable_iff`, `Matroid.IsOrientable.dual`,
  `Matroid.isOrientable_dual_iff`, `Matroid.IsOrientable.deleteElem`,
  `Matroid.IsOrientable.contractElem`, `Matroid.IsOrientable.delete`,
  `Matroid.IsOrientable.contract`, `Matroid.IsOrientable.restrict`, `Matroid.IsOrientable.minor`.
- `Matroid.IsRepresentableOver.isOrientable`: ordered-field representability implies
  orientability.
- `Matroid.isOrientable_freeOn`, `Matroid.isOrientable_loopyOn`,
  `Matroid.isOrientable_unif_two_four`, `Matroid.not_isOrientable_fanoMatroid`,
  `Matroid.exists_isOrientable_and_not_isOrientable`.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matroid

section OrientableBasic

open OrientedMatroid

/-- A matroid `M : Matroid α` is **orientable** if it has finite ground set and is isomorphic to
the underlying matroid `χ.toMatroid` of some rank-`M.rank` chirotope `χ` on `Fin n`. -/
def IsOrientable {α : Type*} (M : Matroid α) : Prop :=
  M.Finite ∧ ∃ (n : ℕ) (χ : Chirotope (Fin n) M.rank), M.IsIso χ.toMatroid

/-- Unfolded equality for `Matroid.IsOrientable`. -/
theorem isOrientable_def {α : Type*} (M : Matroid α) :
    M.IsOrientable = (M.Finite ∧ ∃ (n : ℕ) (χ : Chirotope (Fin n) M.rank), M.IsIso χ.toMatroid) :=
  rfl

/-- Logical equivalence unfolding `Matroid.IsOrientable`. -/
theorem isOrientable_iff {α : Type*} {M : Matroid α} :
    M.IsOrientable ↔ M.Finite ∧ ∃ (n : ℕ) (χ : Chirotope (Fin n) M.rank), M.IsIso χ.toMatroid :=
  Iff.rfl

/-- Every orientable matroid has a finite ground set. -/
theorem IsOrientable.finite {α : Type*} {M : Matroid α} (hM : M.IsOrientable) : M.Finite :=
  hM.1

/-- Transport orientability along a matroid isomorphism. -/
theorem IsOrientable.iso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hM : M.IsOrientable) (hiso : M.IsIso N) : N.IsOrientable := by
  obtain ⟨hMfin, n, χ, hMχ⟩ := hM
  obtain ⟨e⟩ := hiso
  have : Finite M.E := hMfin.ground_finite
  have : Finite N.E := Equiv.finite_iff e.toEquiv |>.mp ‹Finite M.E›
  have hNfin : N.Finite := ⟨Set.toFinite N.E⟩
  refine ⟨hNfin, n, χ.castRank e.rank_eq, ?_⟩
  rw [Chirotope.castRank_toMatroid]
  exact IsIso.trans ⟨e.symm⟩ hMχ

/-- Isomorphic matroids are either both orientable or both non-orientable. -/
theorem IsIso.isOrientable_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hiso : M.IsIso N) : M.IsOrientable ↔ N.IsOrientable :=
  ⟨fun hM ↦ hM.iso hiso, fun hN ↦ hN.iso hiso.symm⟩

end OrientableBasic

end Matroid

namespace OrientedMatroid.Chirotope

/-- The underlying matroid of any chirotope is orientable. -/
theorem toMatroid_isOrientable {E : Type*} [Fintype E]
    [DecidableEq E] {r : ℕ} (χ : Chirotope E r) : χ.toMatroid.IsOrientable := by
  let e := Fintype.equivFin E
  let χ' : Chirotope (Fin (Fintype.card E)) χ.toMatroid.rank :=
    (χ.mapEquiv e).castRank (Chirotope.toMatroid_rank χ).symm
  refine ⟨inferInstance, Fintype.card E, χ', ?_⟩
  rw [Chirotope.castRank_toMatroid]
  exact (χ.mapEquiv_toMatroid_isIso e).symm

end OrientedMatroid.Chirotope

namespace Matroid

section Orientable

open OrientedMatroid

/-- Orientability is preserved under matroid duality. -/
theorem IsOrientable.dual {α : Type*} {M : Matroid α} (hM : M.IsOrientable) : M✶.IsOrientable := by
  obtain ⟨hMfin, n, χ, ⟨e⟩⟩ := hM
  have hiso : M✶.IsIso χ.dual.toMatroid := by
    rw [Chirotope.dual_toMatroid]
    exact ⟨e.dual⟩
  exact χ.dual.toMatroid_isOrientable.iso hiso.symm

/-- A matroid is orientable if and only if its dual is orientable. -/
@[simp]
theorem isOrientable_dual_iff {α : Type*} {M : Matroid α} :
    M✶.IsOrientable ↔ M.IsOrientable := by
  refine ⟨fun h ↦ ?_, IsOrientable.dual⟩
  have : M✶.Finite := h.finite
  have : M.Finite := ⟨M✶.ground_finite⟩
  rw [← Matroid.dual_dual M]
  exact h.dual

/-- Deleting a single element preserves orientability. -/
theorem IsOrientable.deleteElem {α : Type*} {M : Matroid α} (hM : M.IsOrientable) (a : α) :
    (M ＼ {a}).IsOrientable := by
  by_cases ha : a ∈ M.E
  · obtain ⟨_, n, χ, ⟨iso⟩⟩ := hM
    let b : Fin n := (iso.toEquiv ⟨a, ha⟩).val
    have himg : iso.image {a} = {b} := by
      ext y
      constructor
      · rintro ⟨x, ⟨x₁, hx₁, rfl⟩, rfl⟩
        obtain rfl : x₁ = ⟨a, ha⟩ := Subtype.ext hx₁
        rfl
      · rintro rfl
        exact ⟨iso.toEquiv ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl, rfl⟩, rfl⟩
    have hiso_del : (M ＼ {a}).IsIso (χ.toMatroid ＼ {b}) := by
      rw [← himg]
      exact ⟨iso.delete (Set.singleton_subset_iff.mpr ha)⟩
    by_cases hb : χ.toMatroid.IsColoop b
    · have hcon_del : χ.toMatroid ＼ {b} = χ.toMatroid ／ {b} :=
        (Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hb)).symm
      have hpos : 1 ≤ M.rank := by
        have h1 := hb.isNonloop.eRk_eq
        have hle : χ.toMatroid.eRk {b} ≤ χ.toMatroid.eRank := χ.toMatroid.eRk_le_eRank {b}
        rw [h1, χ.toMatroid_eRank] at hle
        exact ENat.natCast_le_natCast.mp hle
      let r' := M.rank - 1
      have hr : M.rank = r' + 1 := (Nat.sub_add_cancel hpos).symm
      let χ' := χ.castRank hr
      have hb' : χ'.toMatroid.IsNonloop b := by
        rw [Chirotope.castRank_toMatroid]; exact hb.isNonloop
      have hiso2 : (χ.toMatroid ＼ {b}).IsIso (χ'.contractElem hb').toMatroid := by
        rw [hcon_del]
        have heq : χ'.toMatroid = χ.toMatroid := Chirotope.castRank_toMatroid χ hr
        rw [← heq]
        exact (Chirotope.contractElem_toMatroid_isIso χ' hb').symm
      exact (χ'.contractElem hb').toMatroid_isOrientable.iso (hiso_del.trans hiso2).symm
    · have hiso2 : (χ.toMatroid ＼ {b}).IsIso (χ.deleteElem hb).toMatroid :=
        (Chirotope.deleteElem_toMatroid_isIso χ hb).symm
      exact (χ.deleteElem hb).toMatroid_isOrientable.iso (hiso_del.trans hiso2).symm
  · rw [Matroid.deleteElem_eq_self ha]; exact hM

/-- Contracting a single element preserves orientability. -/
theorem IsOrientable.contractElem {α : Type*} {M : Matroid α} (hM : M.IsOrientable) (a : α) :
    (M ／ {a}).IsOrientable := by
  rw [← isOrientable_dual_iff, Matroid.dual_contract]
  exact hM.dual.deleteElem a

/-- Deleting an arbitrary set preserves orientability. -/
theorem IsOrientable.delete {α : Type*} {M : Matroid α} (hM : M.IsOrientable) (D : Set α) :
    (M ＼ D).IsOrientable := by
  classical
  have hMfin := hM.finite
  let s : Finset α := (M.ground_finite.inter_of_right D).toFinset
  have hs : (s : Set α) = D ∩ M.E := by
    ext x; simp [s, Set.mem_inter_iff]
  rw [← Matroid.delete_inter_ground_eq, ← hs]
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← Matroid.delete_delete]
    exact ih.deleteElem x

/-- Contracting an arbitrary set preserves orientability. -/
theorem IsOrientable.contract {α : Type*} {M : Matroid α} (hM : M.IsOrientable) (C : Set α) :
    (M ／ C).IsOrientable := by
  rw [← isOrientable_dual_iff, Matroid.dual_contract]
  exact hM.dual.delete C

/-- Restricting to a subset of the ground set preserves orientability. -/
theorem IsOrientable.restrict {α : Type*} {M : Matroid α} (hM : M.IsOrientable) {R : Set α}
    (hR : R ⊆ M.E) : (M ↾ R).IsOrientable := by
  rw [← Matroid.delete_compl hR]
  exact hM.delete (M.E \ R)

/-- Orientability is closed under taking matroid minors. -/
theorem IsOrientable.minor {α : Type*} {M N : Matroid α} (hNM : N ≤m M) (hM : M.IsOrientable) :
    N.IsOrientable := by
  obtain ⟨C, D, rfl⟩ := hNM
  exact (hM.contract C).delete D

/-- Any finite matroid representable over a linearly ordered field `K` is orientable. -/
theorem IsRepresentableOver.isOrientable {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    M.IsOrientable := by
  classical
  obtain ⟨v, hv⟩ := isRepresentableOver_def K M |>.mp hM
  let S : Submodule K (M.E →₀ K) := Submodule.span K (v '' M.E)
  have hSfin : Module.Finite K ↥S := Module.Finite.span_of_finite K (M.ground_finite.image v)
  have hSfree : Module.Free K ↥S := Module.Free.of_divisionRing K ↥S
  have hrank : M.rank = Module.finrank K ↥S := by
    calc
      M.rank = (vectorMatroid K v M.E).rank := congr_arg Matroid.rank hv
      _ = Module.finrank K ↥S := vectorMatroid_rank_eq_finrank K v M.E
  let b : Module.Basis (Fin M.rank) K ↥S := (Module.finBasis K ↥S).reindex (finCongr hrank.symm)
  let _ : Fintype M.E := M.ground_finite.fintype
  let eE : M.E ≃ Fin M.E.ncard := Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard M.E)
  let ψ : ↥S ≃ₗ[K] (Fin M.rank → K) :=
    b.repr.trans (Finsupp.linearEquivFunOnFinite K K (Fin M.rank))
  let A : Matrix (Fin M.rank) (Fin M.E.ncard) K :=
    Matrix.of fun i j ↦ ψ ⟨v (eE.symm j).val, Submodule.subset_span ⟨_,
        (eE.symm j).property, rfl⟩⟩ i
  have hS_top : Submodule.span K (Set.range fun j : Fin M.E.ncard ↦
      (⟨v (eE.symm j).val, Submodule.subset_span ⟨_, (eE.symm j).property, rfl⟩⟩ : ↥S)) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.image_univ,
      ← Set.image_comp]
    congr 1; ext w
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(eE.symm j).val, (eE.symm j).property, hj⟩,
      fun ⟨a, ha, hae⟩ ↦ ⟨eE ⟨a, ha⟩, by simpa using hae⟩⟩
  have hArank : A.rank = M.rank := by
    have hmap : Submodule.map ψ.toLinearMap (Submodule.span K (Set.range fun j : Fin M.E.ncard ↦
        (⟨v (eE.symm j).val, Submodule.subset_span ⟨_, (eE.symm j).property, rfl⟩⟩ : ↥S))) =
        Submodule.span K (Set.range A.col) := by
      rw [LinearMap.map_span, ← Set.range_comp]
      congr 1
    rw [← Matrix.finrank_span_range_col, ← hmap, hS_top, Submodule.map_top, LinearEquiv.range,
      finrank_top, Module.finrank_fin_fun]
  let χ : Chirotope (Fin M.E.ncard) M.rank := vectorChirotope A hArank
  refine ⟨inferInstance, M.E.ncard, χ, ⟨?_⟩⟩
  let φ : M.E ≃ χ.toMatroid.E :=
    { toFun := fun x ↦ ⟨eE x, Set.mem_univ _⟩
      invFun := fun y ↦ eE.symm y.val
      left_inv := fun x ↦ eE.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eE.apply_symm_apply y.val) }
  refine Iso.ofForallIndep φ fun I ↦ ?_
  have hIE : ((↑) '' I : Set α) ⊆ M.E := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hv_indep : ∀ J : Set α, M.Indep J ↔ (vectorMatroid K v M.E).Indep J := fun J ↦
    iff_of_eq (congr_arg (fun N : Matroid α ↦ N.Indep J) hv)
  rw [hv_indep, vectorMatroid_indep_iff, and_iff_right hIE, Chirotope.toMatroid_indep_iff]
  have himg : ((↑) '' (φ '' I) : Set (Fin M.E.ncard)) = eE '' I := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x, hxI, rfl⟩
    · rintro ⟨x, hxI, rfl⟩; exact ⟨φ x, ⟨x, hxI, rfl⟩, rfl⟩
  rw [himg]
  constructor
  · rintro hli
    have hI_set : (vectorMatroid K v M.E).Indep ((↑) '' I : Set α) :=
      (vectorMatroid_indep_iff).mpr ⟨hIE, hli⟩
    have hM_ind : M.Indep ((↑) '' I : Set α) := (hv_indep _).mpr hI_set
    obtain ⟨B, hB, hIB⟩ := hM_ind.exists_isBase_superset
    have hB_fin : B.Finite := M.set_finite B hB.subset_ground
    have hB_card : B.ncard = M.rank := hB.ncard_eq_rank
    let _ : Fintype B := hB_fin.fintype
    have hB_fcard : Fintype.card B = M.rank := by rw [Set.fintypeCard_eq_ncard, hB_card]
    let g : Fin M.rank ≃ B := (Fintype.equivFinOfCardEq hB_fcard).symm
    let f : Fin M.rank → Fin M.E.ncard := fun j ↦ eE ⟨(g j).val, hB.subset_ground (g j).property⟩
    have hf_sub : eE '' I ⊆ Set.range f := by
      rintro _ ⟨x, hxI, rfl⟩
      have hxB : x.val ∈ B := hIB ⟨x, hxI, rfl⟩
      refine ⟨g.symm ⟨x.val, hxB⟩, ?_⟩
      simp [f, g]
    refine ⟨f, hf_sub, ?_⟩
    dsimp only [χ]
    rw [vectorChirotope_apply A hArank f, sign_ne_zero]
    have hB_li : LinearIndependent K (fun b : B ↦ v b.val) := ((hv_indep B).mp hB.indep).2
    have hli_vg : LinearIndependent K (fun j : Fin M.rank ↦ v (g j).val) := hB_li.comp g g.injective
    have hli_S : LinearIndependent K (fun j : Fin M.rank ↦
        (⟨v (g j).val, Submodule.subset_span ⟨_, hB.subset_ground (g j).property, rfl⟩⟩ : ↥S)) :=
      (LinearMap.linearIndependent_iff S.subtype S.ker_subtype).mp hli_vg
    have hcol_li : LinearIndependent K (A.submatrix id f).col := by
      have hcol_eq : (A.submatrix id f).col =
          fun j ↦ ψ ⟨v (g j).val, Submodule.subset_span ⟨_, hB.subset_ground
              (g j).property, rfl⟩⟩ := by
        ext j i; simp [A, f, Matrix.col]
      rw [hcol_eq]
      exact (LinearMap.linearIndependent_iff ψ.toLinearMap (LinearEquiv.ker ψ)).mpr hli_S
    have hspan : Submodule.span K (Set.range (A.submatrix id f).col) = ⊤ :=
      hcol_li.span_eq_top_of_card_eq_finrank' (by simp)
    have hmat :
        (Pi.basisFun K (Fin M.rank)).toMatrix (A.submatrix id f).col = A.submatrix id f := by
      ext i j; rfl
    rw [← hmat, ← (Pi.basisFun K (Fin M.rank)).det_apply]
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin M.rank))).mp
      ⟨hcol_li, hspan⟩).ne_zero
  · rintro ⟨f, hIf, hf⟩
    dsimp only [χ] at hf
    rw [vectorChirotope_apply A hArank f, sign_ne_zero] at hf
    have hcol_li : LinearIndependent K (A.submatrix id f).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hf
    have hli_f : LinearIndependent K (fun j : Fin M.rank ↦ v (eE.symm (f j)).val) := by
      have hcol_eq : (A.submatrix id f).col =
          fun j ↦ ψ ⟨v (eE.symm (f j)).val, Submodule.subset_span ⟨_, (eE.symm
              (f j)).property, rfl⟩⟩ := by
        ext j i; rfl
      rw [hcol_eq] at hcol_li
      have hli_S := (LinearMap.linearIndependent_iff ψ.toLinearMap (LinearEquiv.ker ψ)).mp hcol_li
      exact (LinearMap.linearIndependent_iff S.subtype S.ker_subtype).mpr hli_S
    have hI_sub : ∀ x ∈ ((↑) '' I : Set α), ∃ j : Fin M.rank, x = (eE.symm (f j)).val := by
      rintro _ ⟨x, hxI, rfl⟩
      obtain ⟨j, hj⟩ := hIf ⟨x, hxI, rfl⟩
      exact ⟨j, by rw [hj, eE.symm_apply_apply]⟩
    choose idx hidx using hI_sub
    let idx' : ((↑) '' I : Set α) → Fin M.rank := fun x ↦ idx x.val x.property
    have hidx'_inj : Function.Injective idx' := fun a b hab ↦ by
      dsimp only [idx'] at hab
      apply Subtype.ext
      rw [hidx a.val a.property, hidx b.val b.property, hab]
    have hcomp : (fun x : ((↑) '' I : Set α) ↦ v x.val) =
        (fun j : Fin M.rank ↦ v (eE.symm (f j)).val) ∘ idx' :=
      funext fun a ↦ by dsimp only [Function.comp_apply, idx']; rw [← hidx a.val a.property]
    rw [hcomp]
    exact hli_f.comp idx' hidx'_inj

/-- Every free matroid on a finite set is orientable. -/
theorem isOrientable_freeOn {α : Type*} {E : Set α} (hE : E.Finite) : (freeOn E).IsOrientable :=
  let _ : (freeOn E).Finite := ⟨hE⟩
  (isRepresentableOver_freeOn ℚ E).isOrientable

/-- Every loopy matroid on a finite set is orientable. -/
theorem isOrientable_loopyOn {α : Type*} {E : Set α} (hE : E.Finite) :
    (loopyOn E).IsOrientable := by
  rw [← Matroid.freeOn_dual_eq]
  exact (isOrientable_freeOn hE).dual

/-- The 4-point rank-2 uniform matroid `unif 2 4` is orientable. -/
theorem isOrientable_unif_two_four : (unif 2 4).IsOrientable :=
  isRepresentableOver_unif_two_four_rat.isOrientable

private lemma fanoMatroid_eq_vectorMatroid :
    fanoMatroid = vectorMatroid (ZMod 2) fanoVec Set.univ := rfl

private lemma fano_line_zero (χ : Chirotope (Fin 7) 3)
    (hbase : ∀ B : Set (Fin 7), fanoMatroid.IsBase B ↔ χ.toMatroid.IsBase B)
    {a b c : Fin 7} (hsum : ∀ i : Fin 3, fanoVec a i + fanoVec b i + fanoVec c i = 0) :
    χ ![a, b, c] = 0 := by
  by_contra hne
  have hinj : Function.Injective ![a, b, c] := χ.injective_of_ne_zero hne
  have hB : fanoMatroid.IsBase (Set.range ![a, b, c]) :=
    (hbase _).mpr ((χ.toMatroid_isBase_range_iff hinj).mpr hne)
  have hind : fanoMatroid.Indep (Set.range ![a, b, c]) := hB.indep
  rw [fanoMatroid_eq_vectorMatroid, vectorMatroid_indep_iff] at hind
  let e : Fin 3 ≃ Set.range ![a, b, c] := Equiv.ofInjective ![a, b, c] hinj
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 ↦ fanoVec (![a, b, c] j)) :=
    hind.2.comp e e.injective
  have h0 : ∑ j : Fin 3, (1 : ZMod 2) • fanoVec (![a, b, c] j) = 0 := by
    rw [Fin.sum_univ_three]
    ext i
    simp [one_smul, hsum i]
  exact one_ne_zero (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0 0 (Finset.mem_univ 0))

private lemma fano_base_ne_zero (χ : Chirotope (Fin 7) 3)
    (hbase : ∀ B : Set (Fin 7), fanoMatroid.IsBase B ↔ χ.toMatroid.IsBase B)
    {a b c : Fin 7}
    (hdet : (Matrix.of fun i j : Fin 3 ↦ fanoVec (![a, b, c] j) i).det ≠ 0) :
    χ ![a, b, c] ≠ 0 := by
  have hcol : (Matrix.of fun i j : Fin 3 ↦ fanoVec (![a, b, c] j) i).col =
      fun j : Fin 3 ↦ fanoVec (![a, b, c] j) := by
    ext j i; rfl
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 ↦ fanoVec (![a, b, c] j)) := by
    rw [← hcol]
    exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hinj : Function.Injective ![a, b, c] := fun i j hij ↦
    hli.injective (by simp [hij])
  have hind : fanoMatroid.Indep (Set.range ![a, b, c]) := by
    rw [fanoMatroid_eq_vectorMatroid, vectorMatroid_indep_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    let e := Equiv.ofInjective ![a, b, c] hinj
    have hcomp : (fun x : Set.range ![a, b, c] ↦ fanoVec x.val) =
        (fun j : Fin 3 ↦ fanoVec (![a, b, c] j)) ∘ e.symm :=
      funext fun x ↦ by simp [e, Equiv.apply_ofInjective_symm]
    rw [hcomp]
    exact hli.comp e.symm e.symm.injective
  have hrank : fanoMatroid.eRank = 3 := by
    obtain ⟨B, hB⟩ := fanoMatroid.exists_isBase
    have hr := hB.ncard_eq_rank
    rw [fanoMatroid_rank] at hr
    rw [← hB.encard_eq_eRank, ← (fanoMatroid.set_finite B hB.subset_ground).cast_ncard_eq, hr]
    rfl
  have hB : fanoMatroid.IsBase (Set.range ![a, b, c]) := by
    refine hind.isBase_of_eRk_ge (Set.toFinite _) ?_
    rw [hind.eRk_eq_encard, hinj.encard_range, hrank, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    exact le_rfl
  exact (χ.toMatroid_isBase_range_iff hinj).mp ((hbase _).mp hB)

private lemma fano_zero_gp (χ : Chirotope (Fin 7) 3)
    (hbase : ∀ B : Set (Fin 7), fanoMatroid.IsBase B ↔ χ.toMatroid.IsBase B)
    {x₀ x₁ x₂ x₃ x₄ : Fin 7}
    (hz : ∀ i : Fin 3, fanoVec x₁ i + fanoVec x₂ i + fanoVec x₀ i = 0) :
    χ ![x₁, x₄, x₀] * χ ![x₂, x₃, x₀] = χ ![x₁, x₃, x₀] * χ ![x₂, x₄, x₀] := by
  have hp : ∀ u v : Fin 7, prependTwo u v (fun _ : Fin (3 - 2) ↦ x₀) = ![u, v, x₀] := fun u v ↦ by
    ext i; fin_cases i <;> simp [prependTwo_def]
  have h := χ.grassmannPlucker_eq_of_zero (by omega : 2 ≤ 3) x₁ x₂ x₃ x₄ (fun _ ↦ x₀)
    (by rw [hp]; exact fano_line_zero χ hbase hz)
  simpa only [hp] using h

private lemma fano_triple_pos (χ : Chirotope (Fin 7) 3) (p q r i j k : Fin 7) (a b c : Fin 3)
    (hinj : ![a, b, c].Injective) (hcomp : ![p, q, r] = ![i, j, k] ∘ ![a, b, c])
    (hs : SignType.sign (Equiv.Perm.sign (Equiv.ofBijective ![a, b, c]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)) : ℤ) = 1) :
    χ ![p, q, r] = χ ![i, j, k] := by
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![a, b, c]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  rw [hcomp]
  change χ (![i, j, k] ∘ σ) = χ ![i, j, k]
  rw [χ.alternating σ ![i, j, k], hs, one_mul]

private lemma fano_triple_neg (χ : Chirotope (Fin 7) 3) (p q r i j k : Fin 7) (a b c : Fin 3)
    (hinj : ![a, b, c].Injective) (hcomp : ![p, q, r] = ![i, j, k] ∘ ![a, b, c])
    (hs : SignType.sign (Equiv.Perm.sign (Equiv.ofBijective ![a, b, c]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)) : ℤ) = -1) :
    χ ![p, q, r] = -χ ![i, j, k] := by
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![a, b, c]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  rw [hcomp]
  change χ (![i, j, k] ∘ σ) = -χ ![i, j, k]
  rw [χ.alternating σ ![i, j, k], hs, neg_one_mul]

private lemma signType_mul_self_of_ne_zero' {x : SignType} (hx : x ≠ 0) : x * x = 1 := by
  revert x hx; decide

/-- The Fano matroid $F_7$ is not orientable. -/
theorem not_isOrientable_fanoMatroid : ¬ fanoMatroid.IsOrientable := by
  rintro ⟨_, n, χ, ⟨iso⟩⟩
  let φ : Fin 7 ≃ Fin n :=
    { toFun := fun i ↦ (iso.toEquiv ⟨i, Set.mem_univ i⟩).val
      invFun := fun j ↦ (iso.toEquiv.symm ⟨j, Set.mem_univ j⟩).val
      left_inv := fun i ↦ congr_arg Subtype.val (iso.toEquiv.left_inv ⟨i, Set.mem_univ i⟩)
      right_inv := fun j ↦ congr_arg Subtype.val (iso.toEquiv.right_inv ⟨j, Set.mem_univ j⟩) }
  let χ' : Chirotope (Fin 7) 3 := (χ.mapEquiv φ.symm).castRank fanoMatroid_rank
  have hbase : ∀ B : Set (Fin 7), fanoMatroid.IsBase B ↔ χ'.toMatroid.IsBase B := fun B ↦ by
    have himg : iso.image B = φ '' B := by
      ext y
      constructor
      · rintro ⟨_, ⟨⟨x, _⟩, hxB, rfl⟩, rfl⟩; exact ⟨x, hxB, rfl⟩
      · rintro ⟨x, hxB, rfl⟩
        exact ⟨iso.toEquiv ⟨x, Set.mem_univ x⟩, ⟨⟨x, Set.mem_univ x⟩, hxB, rfl⟩, rfl⟩
    rw [Chirotope.castRank_toMatroid, Chirotope.mapEquiv_toMatroid_eq, Matroid.mapEquiv_isBase_iff,
      Equiv.symm_symm, ← himg, ← iso.isBase_image_iff (Set.subset_univ B)]
  have e1 := fano_zero_gp χ' hbase (x₀ := 0) (x₁ := 1) (x₂ := 3) (x₃ := 2) (x₄ := 4) (by decide)
  have e2 := fano_zero_gp χ' hbase (x₀ := 0) (x₁ := 1) (x₂ := 3) (x₃ := 2) (x₄ := 5) (by decide)
  have e3 := fano_zero_gp χ' hbase (x₀ := 0) (x₁ := 4) (x₂ := 6) (x₃ := 1) (x₄ := 2) (by decide)
  have e4 := fano_zero_gp χ' hbase (x₀ := 1) (x₁ := 5) (x₂ := 6) (x₃ := 0) (x₄ := 2) (by decide)
  have e5 := fano_zero_gp χ' hbase (x₀ := 2) (x₁ := 0) (x₂ := 5) (x₃ := 1) (x₄ := 3) (by decide)
  have e6 := fano_zero_gp χ' hbase (x₀ := 2) (x₁ := 1) (x₂ := 4) (x₃ := 0) (x₄ := 3) (by decide)
  have e7 := fano_zero_gp χ' hbase (x₀ := 2) (x₁ := 3) (x₂ := 6) (x₃ := 0) (x₄ := 1) (by decide)
  have e8 := fano_zero_gp χ' hbase (x₀ := 3) (x₁ := 4) (x₂ := 5) (x₃ := 0) (x₄ := 2) (by decide)
  rw [fano_triple_pos χ' 1 4 0 0 1 4 1 2 0 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 3 2 0 0 2 3 2 1 0 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 1 2 0 0 1 2 1 2 0 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 3 4 0 0 3 4 1 2 0 (by decide) (by decide) (by decide)] at e1
  rw [fano_triple_pos χ' 1 5 0 0 1 5 1 2 0 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 3 2 0 0 2 3 2 1 0 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 1 2 0 0 1 2 1 2 0 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 3 5 0 0 3 5 1 2 0 (by decide) (by decide) (by decide)] at e2
  rw [fano_triple_neg χ' 4 2 0 0 2 4 2 1 0 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 6 1 0 0 1 6 2 1 0 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 4 1 0 0 1 4 2 1 0 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 6 2 0 0 2 6 2 1 0 (by decide) (by decide) (by decide)] at e3
  rw [fano_triple_neg χ' 5 2 1 1 2 5 2 1 0 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 6 0 1 0 1 6 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 5 0 1 0 1 5 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 6 2 1 1 2 6 2 1 0 (by decide) (by decide) (by decide)] at e4
  rw [fano_triple_neg χ' 0 3 2 0 2 3 0 2 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 5 1 2 1 2 5 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 0 1 2 0 1 2 0 1 2 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 5 3 2 2 3 5 2 1 0 (by decide) (by decide) (by decide)] at e5
  rw [fano_triple_neg χ' 1 3 2 1 2 3 0 2 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 4 0 2 0 2 4 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 1 0 2 0 1 2 1 0 2 (by decide) (by decide) (by decide),
    fano_triple_neg χ' 4 3 2 2 3 4 2 1 0 (by decide) (by decide) (by decide)] at e6
  rw [fano_triple_pos χ' 3 1 2 1 2 3 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 6 0 2 0 2 6 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 3 0 2 0 2 3 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 6 1 2 1 2 6 2 0 1 (by decide) (by decide) (by decide)] at e7
  rw [fano_triple_pos χ' 4 2 3 2 3 4 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 5 0 3 0 3 5 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 4 0 3 0 3 4 2 0 1 (by decide) (by decide) (by decide),
    fano_triple_pos χ' 5 2 3 2 3 5 2 0 1 (by decide) (by decide) (by decide)] at e8
  have sq : ∀ {a b c : Fin 7},
      (Matrix.of fun i j : Fin 3 ↦ fanoVec (![a, b, c] j) i).det ≠ 0 →
      χ' ![a, b, c] * χ' ![a, b, c] = 1 :=
    fun hdet ↦ signType_mul_self_of_ne_zero' (fano_base_ne_zero χ' hbase hdet)
  have s012 : χ' ![0, 1, 2] * χ' ![0, 1, 2] = 1 := sq (by decide)
  have s014 : χ' ![0, 1, 4] * χ' ![0, 1, 4] = 1 := sq (by decide)
  have s015 : χ' ![0, 1, 5] * χ' ![0, 1, 5] = 1 := sq (by decide)
  have s016 : χ' ![0, 1, 6] * χ' ![0, 1, 6] = 1 := sq (by decide)
  have s023 : χ' ![0, 2, 3] * χ' ![0, 2, 3] = 1 := sq (by decide)
  have s024 : χ' ![0, 2, 4] * χ' ![0, 2, 4] = 1 := sq (by decide)
  have s026 : χ' ![0, 2, 6] * χ' ![0, 2, 6] = 1 := sq (by decide)
  have s034 : χ' ![0, 3, 4] * χ' ![0, 3, 4] = 1 := sq (by decide)
  have s035 : χ' ![0, 3, 5] * χ' ![0, 3, 5] = 1 := sq (by decide)
  have s123 : χ' ![1, 2, 3] * χ' ![1, 2, 3] = 1 := sq (by decide)
  have s125 : χ' ![1, 2, 5] * χ' ![1, 2, 5] = 1 := sq (by decide)
  have s126 : χ' ![1, 2, 6] * χ' ![1, 2, 6] = 1 := sq (by decide)
  have s234 : χ' ![2, 3, 4] * χ' ![2, 3, 4] = 1 := sq (by decide)
  have s235 : χ' ![2, 3, 5] * χ' ![2, 3, 5] = 1 := sq (by decide)
  set L :=
    (χ' ![0, 1, 4] * -χ' ![0, 2, 3]) * (χ' ![0, 1, 5] * -χ' ![0, 2, 3]) *
      (-χ' ![0, 2, 4] * -χ' ![0, 1, 6]) * (-χ' ![1, 2, 5] * χ' ![0, 1, 6]) *
      (-χ' ![0, 2, 3] * χ' ![1, 2, 5]) * (-χ' ![1, 2, 3] * χ' ![0, 2, 4]) *
      (χ' ![1, 2, 3] * χ' ![0, 2, 6]) * (χ' ![2, 3, 4] * χ' ![0, 3, 5])
  set R :=
    (χ' ![0, 1, 2] * χ' ![0, 3, 4]) * (χ' ![0, 1, 2] * χ' ![0, 3, 5]) *
      (-χ' ![0, 1, 4] * -χ' ![0, 2, 6]) * (χ' ![0, 1, 5] * -χ' ![1, 2, 6]) *
      (χ' ![0, 1, 2] * -χ' ![2, 3, 5]) * (-χ' ![0, 1, 2] * -χ' ![2, 3, 4]) *
      (χ' ![0, 2, 3] * χ' ![1, 2, 6]) * (χ' ![0, 3, 4] * χ' ![2, 3, 5])
  have hLR : L = R := by simp only [L, R, e1, e2, e3, e4, e5, e6, e7, e8]
  have hLL : L * L = 1 := by
    calc
      L * L = (χ' ![0, 1, 4] * χ' ![0, 1, 4]) * (χ' ![0, 1, 5] * χ' ![0, 1, 5]) *
          (χ' ![0, 1, 6] * χ' ![0, 1, 6]) * (χ' ![0, 1, 6] * χ' ![0, 1, 6]) *
          (χ' ![0, 2, 3] * χ' ![0, 2, 3]) * (χ' ![0, 2, 3] * χ' ![0, 2, 3]) *
          (χ' ![0, 2, 3] * χ' ![0, 2, 3]) * (χ' ![0, 2, 4] * χ' ![0, 2, 4]) *
          (χ' ![0, 2, 4] * χ' ![0, 2, 4]) * (χ' ![0, 2, 6] * χ' ![0, 2, 6]) *
          (χ' ![0, 3, 5] * χ' ![0, 3, 5]) * (χ' ![1, 2, 3] * χ' ![1, 2, 3]) *
          (χ' ![1, 2, 3] * χ' ![1, 2, 3]) * (χ' ![1, 2, 5] * χ' ![1, 2, 5]) *
          (χ' ![1, 2, 5] * χ' ![1, 2, 5]) * (χ' ![2, 3, 4] * χ' ![2, 3, 4]) := by
        simp only [L, mul_neg, neg_mul, neg_neg]; ac_rfl
      _ = 1 := by
        rw [s014, s015, s016, s023, s024, s026, s035, s123, s125, s234]; decide
  have hLR_val : L * R = -1 := by
    calc
      L * R = -((χ' ![0, 1, 2] * χ' ![0, 1, 2]) * (χ' ![0, 1, 2] * χ' ![0, 1, 2]) *
          (χ' ![0, 1, 4] * χ' ![0, 1, 4]) * (χ' ![0, 1, 5] * χ' ![0, 1, 5]) *
          (χ' ![0, 1, 6] * χ' ![0, 1, 6]) * (χ' ![0, 2, 3] * χ' ![0, 2, 3]) *
          (χ' ![0, 2, 3] * χ' ![0, 2, 3]) * (χ' ![0, 2, 4] * χ' ![0, 2, 4]) *
          (χ' ![0, 2, 6] * χ' ![0, 2, 6]) * (χ' ![0, 3, 4] * χ' ![0, 3, 4]) *
          (χ' ![0, 3, 5] * χ' ![0, 3, 5]) * (χ' ![1, 2, 3] * χ' ![1, 2, 3]) *
          (χ' ![1, 2, 5] * χ' ![1, 2, 5]) * (χ' ![1, 2, 6] * χ' ![1, 2, 6]) *
          (χ' ![2, 3, 4] * χ' ![2, 3, 4]) * (χ' ![2, 3, 5] * χ' ![2, 3, 5])) := by
        simp only [L, R, mul_neg, neg_mul, neg_neg]; ac_rfl
      _ = -1 := by
        rw [s012, s014, s015, s016, s023, s024, s026, s034, s035, s123, s125, s126, s234, s235]
        decide
  have hcon : (1 : SignType) = -1 := hLL.symm.trans ((congr_arg (L * ·) hLR).trans hLR_val)
  exact absurd hcon (by decide)

/-- Witness separating orientable from non-orientable finite matroids on `Fin 7`: `freeOn univ`
is orientable while `fanoMatroid` is not. -/
theorem exists_isOrientable_and_not_isOrientable :
    ∃ (M₁ M₂ : Matroid (Fin 7)),
      M₁.E.Nontrivial ∧ M₁.E = M₂.E ∧ M₁.IsOrientable ∧ ¬ M₂.IsOrientable :=
  ⟨freeOn Set.univ, fanoMatroid, ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩, rfl,
    isOrientable_freeOn Set.finite_univ, not_isOrientable_fanoMatroid⟩

end Orientable

end Matroid
