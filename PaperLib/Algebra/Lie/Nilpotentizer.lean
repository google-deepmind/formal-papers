/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Hypercenter
public import PaperLib.Algebra.Lie.Reductive
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Algebra.Lie.Pi.Ideals
public import TauCeti.Algebra.Lie.Pi.Subdirect

import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Subalgebra.Engel

/-!
# Lie Nilpotentizers and Strongly Self-Centralizing Subalgebras

This module develops pointwise and global Lie nilpotentizers (`LieAlgebra.nilpotentizerAt`
and `LieAlgebra.nilpotentizer`), their quotient, equivalence, and direct-product behavior,
their coincidence with `LieAlgebra.hypercenter` over infinite fields and with `LieAlgebra.center`
for reductive Lie algebras in characteristic zero, and strongly self-centralizing Lie subalgebras
(`LieSubalgebra.IsStronglySelfCentralizing`), together with concrete structural examples. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `LieAlgebra.nilpotentizerAt`: the pointwise nilpotentizer
  `nil_L(x) = {y | ⟨x, y⟩ is nilpotent}`.
* `LieAlgebra.nilpotentizer`: the global nilpotentizer
  `nil(L) = {x | ∀ y, ⟨x, y⟩ is nilpotent}`.
* `LieSubalgebra.IsStronglySelfCentralizing`: predicate on a Lie subalgebra `U`
  asserting `C_L(x) = U` for every nonzero `x ∈ U`.

## Main results

* `LieIdeal.inf_center_ne_bot_of_ne_bot`: every nonzero Lie ideal of a nilpotent Lie
  algebra meets its center nontrivially.
* `LieAlgebra.nilpotentizerAt_map_equiv`, `LieAlgebra.nilpotentizer_map_equiv`,
  `LieAlgebra.nilpotentizerAt_map_mkQ_eq_of_le_hypercenter`,
  `LieAlgebra.forall_nilpotentizerAt_subalgebra_iff_of_le_hypercenter`,
  `LieAlgebra.exists_nilpotentizerAt_subalgebra_isNilpotent_iff_unique_maximal`,
  `LieAlgebra.nilpotentizerAt_prod`, `LieAlgebra.nilpotentizer_prod`,
  `LieAlgebra.nilpotentizer_pi`: invariance, hypercentral quotient lifting, maximal
  nilpotent subalgebra characterization, and direct-product formulas.
* `LieAlgebra.nilpotentizer_eq_univ_iff_isNilpotent`,
  `LieAlgebra.nilpotentizer_eq_hypercenter`,
  `LieAlgebra.nilpotentizer_subset_nilradical_of_isNilpotent_derivedSeries`,
  `LieAlgebra.nilpotentizer_eq_bot_of_center_eq_bot`,
  `LieAlgebra.nilpotentizer_eq_center_of_hasCentralRadical`: structural characterizations
  of `LieAlgebra.nilpotentizer`.
* `LieSubalgebra.isLieAbelian_of_isStronglySelfCentralizing`,
  `LieSubalgebra.nilpotentizerAt_eq_of_isStronglySelfCentralizing`,
  `LieSubalgebra.nilpotentizer_eq_bot_of_isStronglySelfCentralizing`: abelianness and
  nilpotentizer collapse for strongly self-centralizing subalgebras.
* `LieAlgebra.AffineLine.nilpotentizer_eq_bot`,
  `LieAlgebra.AffineLine.isStronglySelfCentralizing_dilationSpan`,
  `LieAlgebra.Engel.nilpotentizer_eq_univ`,
  `LieAlgebra.JordanSolvable3Ext.nilpotentizer_eq_center`,
  `LieAlgebra.SpecialLinear.sl_fin_two_nilpotentizer_eq_bot`: concrete separating
  examples.

## References

* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*][bourbaki1975], Elements of
  Mathematics, Springer-Verlag, Berlin, 1998, ISBN 3-540-64242-0, MR1728312.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  Graduate Texts in Mathematics, Vol. 9, Springer-Verlag, New York–Berlin, 1972,
  doi:10.1007/978-1-4612-6398-2, MR323842.
* David Towers, Ismael Gutierrez, Luis Fernandez, *The nilpotent graph of a finite0-dimensional
  Lie algebra*, arXiv:2506.19758 (2025) (source licensed under CC BY 4.0).

## Tags

Lie algebra, nilpotentizer, hypercenter, Engel subalgebra, strongly self-centralizing subalgebra
-/

public section

/-! ### 1. Nonzero ideals of nilpotent Lie algebras -/

namespace LieIdeal

section NilpotentCenter

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every nonzero Lie ideal of a nilpotent Lie algebra meets the center nontrivially. -/
theorem inf_center_ne_bot_of_ne_bot [LieRing.IsNilpotent L] {A : LieIdeal R L} (hA : A ≠ ⊥) :
    A ⊓ LieAlgebra.center R L ≠ ⊥ := by
  classical
  obtain ⟨n, hn⟩ := (LieModule.isNilpotent_iff R L L).mp inferInstance
  have hex : ∃ k : ℕ, A ⊓ LieModule.lowerCentralSeries R L L k = ⊥ :=
    ⟨n, by rw [hn, inf_bot_eq]⟩
  let m := Nat.find hex
  have hm0 : m ≠ 0 := by
    intro h0
    have hbot : A ⊓ LieModule.lowerCentralSeries R L L m = ⊥ := Nat.find_spec hex
    rw [h0, LieModule.lowerCentralSeries_zero, inf_top_eq] at hbot
    exact hA hbot
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hne : A ⊓ LieModule.lowerCentralSeries R L L k ≠ ⊥ := by
    have hk_lt : k < m := by omega
    exact Nat.find_min hex hk_lt
  have hnext : A ⊓ LieModule.lowerCentralSeries R L L (k + 1) = ⊥ := by
    have hspec : A ⊓ LieModule.lowerCentralSeries R L L m = ⊥ := Nat.find_spec hex
    rwa [hk_eq] at hspec
  have hle : A ⊓ LieModule.lowerCentralSeries R L L k ≤ A ⊓ LieAlgebra.center R L := by
    intro x hx
    refine ⟨hx.1, (LieModule.mem_maxTrivSubmodule R L L x).mpr fun y ↦ ?_⟩
    have hyA : ⁅y, x⁆ ∈ A := A.lie_mem hx.1
    have hyL : ⁅y, x⁆ ∈ LieModule.lowerCentralSeries R L L (k + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx.2
    have hy0 : ⁅y, x⁆ ∈ A ⊓ LieModule.lowerCentralSeries R L L (k + 1) := ⟨hyA, hyL⟩
    rwa [hnext, LieSubmodule.mem_bot] at hy0
  intro hbot
  exact hne (le_bot_iff.mp (hle.trans hbot.le))

end NilpotentCenter

end LieIdeal

/-! ### 2. Pointwise and global nilpotentizers -/

namespace LieAlgebra

section DefsAndBasic

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The pointwise nilpotentizer `nil_L(x) = {y ∈ L | ⟨x, y⟩ is nilpotent}` of `x` in `L`. -/
@[expose] def nilpotentizerAt (x : L) : Set L :=
  {y : L | LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y})}

/-- Definitional expansion of `LieAlgebra.nilpotentizerAt`. -/
theorem nilpotentizerAt_def (x : L) :
    nilpotentizerAt R L x = {y : L | LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y})} :=
  rfl

/-- The global nilpotentizer `nil(L) = {x ∈ L | ∀ y ∈ L, ⟨x, y⟩ is nilpotent}` of `L`. -/
@[expose] def nilpotentizer : Set L :=
  {x : L | ∀ y : L, LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y})}

/-- Definitional expansion of `LieAlgebra.nilpotentizer`. -/
theorem nilpotentizer_def :
    nilpotentizer R L =
      {x : L | ∀ y : L, LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y})} :=
  rfl

variable {R L}

/-- Membership characterization for `LieAlgebra.nilpotentizerAt`. -/
@[simp, grind =]
theorem mem_nilpotentizerAt_iff {x y : L} :
    y ∈ nilpotentizerAt R L x ↔ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y}) :=
  Iff.rfl

/-- Membership characterization for `LieAlgebra.nilpotentizer`. -/
@[simp, grind =]
theorem mem_nilpotentizer_iff {x : L} :
    x ∈ nilpotentizer R L ↔ ∀ y : L, LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y}) :=
  Iff.rfl

/-- An element `x` lies in `nil(L)` if and only if `nil_L(x) = univ`. -/
theorem mem_nilpotentizer_iff_nilpotentizerAt_eq_univ {x : L} :
    x ∈ nilpotentizer R L ↔ nilpotentizerAt R L x = Set.univ := by
  simp [Set.eq_univ_iff_forall]

private lemma isLieAbelian_lieSpan_of_lie_eq_zero {x y : L} (hxy : ⁅x, y⁆ = 0) :
    IsLieAbelian (LieSubalgebra.lieSpan R L ({x, y} : Set L)) := by
  have hzero : ∀ a ∈ ({x, y} : Set L), ∀ b ∈ ({x, y} : Set L), ⁅a, b⁆ = 0 := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · exact lie_self _
    · exact hxy
    · rw [← lie_skew, hxy, neg_zero]
    · exact lie_self _
  have hspan : (LieSubalgebra.lieSpan R L ({x, y} : Set L) : Submodule R L) =
      Submodule.span R ({x, y} : Set L) :=
    LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero hzero
  have hall_right (u : L) (hu : ∀ b ∈ ({x, y} : Set L), ⁅u, b⁆ = 0) :
      ∀ v ∈ Submodule.span R ({x, y} : Set L), ⁅u, v⁆ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem b hb => exact hu b hb
    | zero => exact lie_zero u
    | add _ _ _ _ ih1 ih2 => rw [lie_add, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [lie_smul, ih, smul_zero]
  have hall : ∀ u ∈ Submodule.span R ({x, y} : Set L),
      ∀ v ∈ Submodule.span R ({x, y} : Set L), ⁅u, v⁆ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem a ha => exact hall_right a (hzero a ha)
    | zero => intro v _; exact zero_lie v
    | add _ _ _ _ ih1 ih2 => intro v hv; rw [add_lie, ih1 v hv, ih2 v hv, zero_add]
    | smul c _ _ ih => intro v hv; rw [smul_lie, ih v hv, smul_zero]
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact Subtype.ext (hall a (hspan ▸ ha) b (hspan ▸ hb))

/-- Every element belongs to its own pointwise nilpotentizer. -/
theorem self_mem_nilpotentizerAt (x : L) : x ∈ nilpotentizerAt R L x := by
  rw [mem_nilpotentizerAt_iff]
  have : IsLieAbelian (LieSubalgebra.lieSpan R L ({x, x} : Set L)) :=
    isLieAbelian_lieSpan_of_lie_eq_zero (lie_self x)
  infer_instance

/-- Zero belongs to every pointwise nilpotentizer. -/
theorem zero_mem_nilpotentizerAt (x : L) : (0 : L) ∈ nilpotentizerAt R L x := by
  rw [mem_nilpotentizerAt_iff]
  have : IsLieAbelian (LieSubalgebra.lieSpan R L ({x, 0} : Set L)) :=
    isLieAbelian_lieSpan_of_lie_eq_zero (lie_zero x)
  infer_instance

/-- Pointwise nilpotentizer membership is symmetric: `y ∈ nil_L(x) ↔ x ∈ nil_L(y)`. -/
theorem mem_nilpotentizerAt_comm {x y : L} :
    y ∈ nilpotentizerAt R L x ↔ x ∈ nilpotentizerAt R L y := by
  rw [mem_nilpotentizerAt_iff, mem_nilpotentizerAt_iff, Set.pair_comm]

/-- The pointwise nilpotentizer of `0` is all of `L`. -/
@[simp]
theorem nilpotentizerAt_zero : nilpotentizerAt R L 0 = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  exact mem_nilpotentizerAt_comm.mp (zero_mem_nilpotentizerAt x)

/-- Zero always belongs to the global nilpotentizer `nil(L)`. -/
theorem zero_mem_nilpotentizer : (0 : L) ∈ nilpotentizer R L := by
  rw [mem_nilpotentizer_iff_nilpotentizerAt_eq_univ]
  exact nilpotentizerAt_zero

/-- The global nilpotentizer is contained in every pointwise nilpotentizer. -/
theorem nilpotentizer_subset_nilpotentizerAt (x : L) :
    nilpotentizer R L ⊆ nilpotentizerAt R L x := fun _ hy ↦
  mem_nilpotentizerAt_comm.mp (hy x)

/-- The centralizer of `x` is contained in `nilpotentizerAt R L x`. -/
theorem centralizerSubalgebra_subset_nilpotentizerAt (x : L) :
    (centralizerSubalgebra R x : Set L) ⊆ nilpotentizerAt R L x := by
  intro y hy
  rw [SetLike.mem_coe, mem_centralizerSubalgebra_iff] at hy
  rw [mem_nilpotentizerAt_iff]
  have : IsLieAbelian (LieSubalgebra.lieSpan R L ({x, y} : Set L)) :=
    isLieAbelian_lieSpan_of_lie_eq_zero hy
  infer_instance

/-- Every element of `nil_L(x)` lies in the Engel subalgebra `LieSubalgebra.engel R x`. -/
theorem nilpotentizerAt_subset_engel (x : L) :
    nilpotentizerAt R L x ⊆ (LieSubalgebra.engel R x : Set L) := by
  intro y hy
  rw [mem_nilpotentizerAt_iff] at hy
  have : LieRing.IsNilpotent (LieSubalgebra.lieSpan R L ({x, y} : Set L)) := hy
  exact LieSubalgebra.le_engel_of_isNilpotent (LieSubalgebra.lieSpan R L {x, y})
    ⟨x, LieSubalgebra.subset_lieSpan (Set.mem_insert x {y})⟩
    (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton y)))

/-- The global nilpotentizer `nil(L)` is contained in `LieAlgebra.engelSet R L`. -/
theorem nilpotentizer_subset_engelSet : nilpotentizer R L ⊆ engelSet R L := by
  intro y hy
  rw [mem_engelSet_iff]
  intro x
  exact (LieSubalgebra.mem_engel_iff R x y).mp
    (nilpotentizerAt_subset_engel x (nilpotentizer_subset_nilpotentizerAt x hy))

/-- In a Noetherian Lie algebra, the hypercenter `Z*(L)` is contained in `nil(L)`. -/
theorem hypercenter_subset_nilpotentizer [IsNoetherian R L] :
    (hypercenter R L : Set L) ⊆ nilpotentizer R L := by
  intro x hx y
  have hS : LieRing.IsNilpotent
      (LieSubalgebra.lieSpan R L (insert y (hypercenter R L : Set L))) :=
    isNilpotent_lieSpan_insert_hypercenter y
  have hle : LieSubalgebra.lieSpan R L {x, y} ≤
      LieSubalgebra.lieSpan R L (insert y (hypercenter R L : Set L)) := by
    rw [LieSubalgebra.lieSpan_le]
    rintro z (rfl | rfl)
    · exact LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem y hx)
    · exact LieSubalgebra.subset_lieSpan (Set.mem_insert z _)
  exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent

/-- The center `center R L` is always contained in `nil(L)`. -/
theorem center_subset_nilpotentizer : (center R L : Set L) ⊆ nilpotentizer R L := by
  intro x hx y
  have hxy : ⁅x, y⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L x).mp hx y, neg_zero]
  have : IsLieAbelian (LieSubalgebra.lieSpan R L ({x, y} : Set L)) :=
    isLieAbelian_lieSpan_of_lie_eq_zero hxy
  infer_instance

end DefsAndBasic

/-! ### 3. Equivariance, quotients, subalgebras, and products -/

section EquivalencesAndQuotients

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

private lemma isNilpotent_map (f : L →ₗ⁅R⁆ L') (S : LieSubalgebra R L)
    [LieRing.IsNilpotent S] : LieRing.IsNilpotent (S.map f) := by
  have hr : (f.comp S.incl).range = S.map f := by
    ext z; simp [LieSubalgebra.mem_map]
  rw [← hr]
  exact (LieHom.surjective_rangeRestrict (f.comp S.incl)).lieAlgebra_isNilpotent

private lemma isNilpotent_lieSpan_map_equiv (e : L ≃ₗ⁅R⁆ L') (s : Set L) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L' (e '' s)) ↔
      LieRing.IsNilpotent (LieSubalgebra.lieSpan R L s) := by
  let S := LieSubalgebra.lieSpan R L s
  have hmap : S.map e.toLieHom = LieSubalgebra.lieSpan R L' (e '' s) :=
    LieSubalgebra.map_lieSpan (s := s) e.toLieHom
  let eqv : S ≃ₗ⁅R⁆ S.map e.toLieHom :=
    LieSubalgebra.equivMapOfInjective e.toLieHom S e.injective
  rw [← hmap]
  exact eqv.nilpotent_iff_equiv_nilpotent.symm

/-- A Lie algebra equivalence carries `nilpotentizerAt R L x` onto `nilpotentizerAt R L' (e x)`. -/
@[simp]
theorem nilpotentizerAt_map_equiv (e : L ≃ₗ⁅R⁆ L') (x : L) :
    e '' nilpotentizerAt R L x = nilpotentizerAt R L' (e x) := by
  ext y'
  refine ⟨?_, fun hy' ↦ ⟨e.symm y', ?_, e.apply_symm_apply y'⟩⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_nilpotentizerAt_iff] at hy ⊢
    have himg : e '' ({x, y} : Set L) = {e x, e y} := by simp
    rwa [← himg, isNilpotent_lieSpan_map_equiv]
  · rw [mem_nilpotentizerAt_iff] at hy' ⊢
    have himg : e '' ({x, e.symm y'} : Set L) = {e x, y'} := by simp
    rwa [← isNilpotent_lieSpan_map_equiv e {x, e.symm y'}, himg]

/-- A Lie algebra equivalence carries `nilpotentizer R L` onto `nilpotentizer R L'`. -/
@[simp]
theorem nilpotentizer_map_equiv (e : L ≃ₗ⁅R⁆ L') :
    e '' nilpotentizer R L = nilpotentizer R L' := by
  ext y'
  refine ⟨?_, fun hy' ↦ ⟨e.symm y', ?_, e.apply_symm_apply y'⟩⟩
  · rintro ⟨x, hx, rfl⟩ y''
    have himg : e '' ({x, e.symm y''} : Set L) = {e x, y''} := by simp
    rw [← himg, isNilpotent_lieSpan_map_equiv]
    exact hx (e.symm y'')
  · intro y
    have himg : e '' ({e.symm y', y} : Set L) = {y', e y} := by simp
    rw [← isNilpotent_lieSpan_map_equiv e {e.symm y', y}, himg]
    exact hy' (e y)

/-- The quotient projection maps `nilpotentizerAt R L x` into
`nilpotentizerAt R (L ⧸ J) (J.mkQ x)`. -/
theorem nilpotentizerAt_map_mkQ_subset (J : LieIdeal R L) (x : L) :
    J.mkQ '' nilpotentizerAt R L x ⊆ nilpotentizerAt R (L ⧸ J) (J.mkQ x) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_nilpotentizerAt_iff] at hy ⊢
  have himg : ({J.mkQ x, J.mkQ y} : Set (L ⧸ J)) = J.mkQ '' {x, y} := by simp
  rw [himg, ← LieSubalgebra.map_lieSpan]
  have : LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y}) := hy
  exact isNilpotent_map J.mkQ (LieSubalgebra.lieSpan R L {x, y})

/-- When `J ≤ ucs R L m`, quotienting by `J` preserves and reflects membership in `nil_L(x)`. -/
theorem mem_nilpotentizerAt_map_mkQ_iff_of_le_ucs (J : LieIdeal R L) {m : ℕ}
    (hJ : J ≤ ucs R L m) (x y : L) :
    J.mkQ y ∈ nilpotentizerAt R (L ⧸ J) (J.mkQ x) ↔ y ∈ nilpotentizerAt R L x := by
  have himg : ({J.mkQ x, J.mkQ y} : Set (L ⧸ J)) = J.mkQ '' {x, y} := by simp
  rw [mem_nilpotentizerAt_iff, mem_nilpotentizerAt_iff, himg, ← LieSubalgebra.map_lieSpan]
  exact isNilpotent_map_mkQ_iff_of_le_ucs (LieSubalgebra.lieSpan R L {x, y}) J hJ

/-- In a Noetherian Lie algebra, if `J ≤ hypercenter R L`, then quotienting by `J` preserves and
reflects membership in `nil_L(x)`. -/
theorem mem_nilpotentizerAt_map_mkQ_iff_of_le_hypercenter [IsNoetherian R L]
    (J : LieIdeal R L) (hJ : J ≤ hypercenter R L) (x y : L) :
    J.mkQ y ∈ nilpotentizerAt R (L ⧸ J) (J.mkQ x) ↔ y ∈ nilpotentizerAt R L x := by
  obtain ⟨m, hm⟩ := exists_hypercenter_eq_ucs (R := R) (L := L)
  exact mem_nilpotentizerAt_map_mkQ_iff_of_le_ucs J (hm ▸ hJ) x y

/-- In a Noetherian Lie algebra, if `J ≤ hypercenter R L`, then
`nil_{L/J}(x + J) = J.mkQ '' nil_L(x)`. -/
theorem nilpotentizerAt_map_mkQ_eq_of_le_hypercenter [IsNoetherian R L]
    (J : LieIdeal R L) (hJ : J ≤ hypercenter R L) (x : L) :
    nilpotentizerAt R (L ⧸ J) (J.mkQ x) = J.mkQ '' nilpotentizerAt R L x := by
  ext q
  obtain ⟨y, rfl⟩ := J.surjective_mkQ q
  constructor
  · intro hq
    exact ⟨y, (mem_nilpotentizerAt_map_mkQ_iff_of_le_hypercenter J hJ x y).mp hq, rfl⟩
  · rintro ⟨z, hz, hzq⟩
    rw [← hzq]
    exact (mem_nilpotentizerAt_map_mkQ_iff_of_le_hypercenter J hJ x z).mpr hz

/-- In a Noetherian Lie algebra, for any ideal `J ≤ hypercenter R L`, every pointwise nilpotentizer
in `L` is a subalgebra if and only if the same holds in `L ⧸ J`. -/
theorem forall_nilpotentizerAt_subalgebra_iff_of_le_hypercenter [IsNoetherian R L]
    (J : LieIdeal R L) (hJ : J ≤ hypercenter R L) :
    (∀ x : L, ∃ S : LieSubalgebra R L, (S : Set L) = nilpotentizerAt R L x) ↔
      (∀ q : L ⧸ J, ∃ S : LieSubalgebra R (L ⧸ J),
        (S : Set (L ⧸ J)) = nilpotentizerAt R (L ⧸ J) q) := by
  constructor
  · intro h q
    obtain ⟨x, rfl⟩ := J.surjective_mkQ q
    obtain ⟨S, hS⟩ := h x
    refine ⟨S.map J.mkQ, ?_⟩
    ext w
    change w ∈ S.map J.mkQ ↔ w ∈ nilpotentizerAt R (L ⧸ J) (J.mkQ x)
    rw [LieSubalgebra.mem_map, nilpotentizerAt_map_mkQ_eq_of_le_hypercenter J hJ x]
    simp only [Set.mem_image, ← hS, SetLike.mem_coe]
  · intro h x
    obtain ⟨S, hS⟩ := h (J.mkQ x)
    refine ⟨S.comap J.mkQ, ?_⟩
    ext y
    change J.mkQ y ∈ S ↔ y ∈ nilpotentizerAt R L x
    rw [← SetLike.mem_coe, hS]
    exact mem_nilpotentizerAt_map_mkQ_iff_of_le_hypercenter J hJ x y

/-- If both `nil_L(x)` and `nil_L(y)` are nilpotent Lie subalgebras of `L` and `y ∈ nil_L(x)`,
then `nil_L(y) = nil_L(x)`. -/
theorem nilpotentizerAt_eq_of_isNilpotent_subalgebra {x y : L}
    (Sx Sy : LieSubalgebra R L) (hSx : (Sx : Set L) = nilpotentizerAt R L x)
    (hSy : (Sy : Set L) = nilpotentizerAt R L y)
    [LieRing.IsNilpotent Sx] [LieRing.IsNilpotent Sy] (hy : y ∈ nilpotentizerAt R L x) :
    nilpotentizerAt R L y = nilpotentizerAt R L x := by
  have sub_of : ∀ {a b : L} (Sa : LieSubalgebra R L) [LieRing.IsNilpotent Sa],
      (Sa : Set L) = nilpotentizerAt R L a → b ∈ nilpotentizerAt R L a →
      nilpotentizerAt R L a ⊆ nilpotentizerAt R L b := by
    intro a b Sa _ hSa hb z hz
    rw [mem_nilpotentizerAt_iff]
    have hbS : b ∈ Sa := by rw [← SetLike.mem_coe, hSa]; exact hb
    have hzS : z ∈ Sa := by rw [← SetLike.mem_coe, hSa]; exact hz
    have hle : LieSubalgebra.lieSpan R L {b, z} ≤ Sa := by
      rw [LieSubalgebra.lieSpan_le]
      rintro w (rfl | rfl) <;> assumption
    exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent
  have hx : x ∈ nilpotentizerAt R L y := mem_nilpotentizerAt_comm.mp hy
  exact le_antisymm (sub_of Sy hSy hx) (sub_of Sx hSx hy)

end EquivalencesAndQuotients

section MaximalNilpotent

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

private lemma exists_maximal_isNilpotent_of_le (S : LieSubalgebra K L) [LieRing.IsNilpotent S] :
    ∃ M : LieSubalgebra K L, S ≤ M ∧ LieRing.IsNilpotent M ∧
      ∀ N : LieSubalgebra K L, M ≤ N → LieRing.IsNilpotent N → N = M := by
  let P : ℕ → Prop := fun d ↦ ∃ M : LieSubalgebra K L,
    S ≤ M ∧ LieRing.IsNilpotent M ∧ Module.finrank K L - Module.finrank K M = d
  have hP : ∃ d, P d := ⟨Module.finrank K L - Module.finrank K S, S, le_rfl, inferInstance, rfl⟩
  classical
  let d₀ := Nat.find hP
  obtain ⟨M, hSM, hMnil, hMd⟩ := Nat.find_spec hP
  refine ⟨M, hSM, hMnil, fun N hMN hNnil ↦ ?_⟩
  by_contra hne
  have hlt : M.toSubmodule < N.toSubmodule :=
    lt_of_le_of_ne ((LieSubalgebra.toSubmodule_le_toSubmodule M N).mpr hMN)
      fun h ↦ hne (LieSubalgebra.toSubmodule_injective h).symm
  have hfin_lt : Module.finrank K M < Module.finrank K N :=
    Submodule.finrank_strictMono hlt
  have hN_le : Module.finrank K N ≤ Module.finrank K L := Submodule.finrank_le N.toSubmodule
  have hlt_d : Module.finrank K L - Module.finrank K N < d₀ := by
    have : Module.finrank K M ≤ Module.finrank K L := Submodule.finrank_le M.toSubmodule
    change Module.finrank K L - Module.finrank K N < Nat.find hP
    rw [← hMd]
    omega
  exact Nat.find_min hP hlt_d ⟨N, hSM.trans hMN, hNnil, rfl⟩

/-- In a finite-dimensional Lie algebra over a field, `nil_L(x)` is a nilpotent Lie subalgebra
if and only if `x` is contained in a unique maximal nilpotent Lie subalgebra (which then equals
`nil_L(x)`). -/
theorem exists_nilpotentizerAt_subalgebra_isNilpotent_iff_unique_maximal (x : L) :
    (∃ S : LieSubalgebra K L, (S : Set L) = nilpotentizerAt K L x ∧ LieRing.IsNilpotent S) ↔
      (∃! M : LieSubalgebra K L, x ∈ M ∧ LieRing.IsNilpotent M ∧
        ∀ N : LieSubalgebra K L, M ≤ N → LieRing.IsNilpotent N → N = M) := by
  constructor
  · rintro ⟨S, hS, hSnil⟩
    have hxS : x ∈ S := by rw [← SetLike.mem_coe, hS]; exact self_mem_nilpotentizerAt x
    have hM_le_S : ∀ M : LieSubalgebra K L, x ∈ M → LieRing.IsNilpotent M → M ≤ S := by
      intro M hxM hMnil y hyM
      change y ∈ (S : Set L)
      rw [hS, mem_nilpotentizerAt_iff]
      have hle : LieSubalgebra.lieSpan K L {x, y} ≤ M := by
        rw [LieSubalgebra.lieSpan_le]
        rintro z (rfl | rfl) <;> assumption
      exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent
    refine ⟨S, ⟨hxS, hSnil, fun N hSN hNnil ↦ le_antisymm (hM_le_S N (hSN hxS) hNnil) hSN⟩, ?_⟩
    rintro M ⟨hxM, hMnil, hMmax⟩
    exact (hMmax S (hM_le_S M hxM hMnil) hSnil).symm
  · rintro ⟨M, ⟨hxM, hMnil, _⟩, huniq⟩
    refine ⟨M, ?_, hMnil⟩
    ext y
    change y ∈ M ↔ y ∈ nilpotentizerAt K L x
    constructor
    · intro hyM
      rw [mem_nilpotentizerAt_iff]
      have hle : LieSubalgebra.lieSpan K L {x, y} ≤ M := by
        rw [LieSubalgebra.lieSpan_le]
        rintro z (rfl | rfl) <;> assumption
      exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent
    · intro hy
      rw [mem_nilpotentizerAt_iff] at hy
      have : LieRing.IsNilpotent (LieSubalgebra.lieSpan K L {x, y}) := hy
      obtain ⟨M', hSM', hM'nil, hM'max⟩ :=
        exists_maximal_isNilpotent_of_le (LieSubalgebra.lieSpan K L {x, y})
      have hxM' : x ∈ M' := hSM' (LieSubalgebra.subset_lieSpan (Set.mem_insert x {y}))
      have hM'eq : M' = M := huniq M' ⟨hxM', hM'nil, hM'max⟩
      exact hM'eq ▸ hSM'
        (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton y)))

end MaximalNilpotent

section Products

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

private lemma isNilpotent_prod_subalgebra (S₁ : LieSubalgebra R L₁) (S₂ : LieSubalgebra R L₂)
    [LieRing.IsNilpotent S₁] [LieRing.IsNilpotent S₂] :
    LieRing.IsNilpotent (S₁ × S₂) := by
  obtain ⟨k₁, hk₁⟩ := (LieModule.isNilpotent_iff R (↥S₁) (↥S₁)).mp inferInstance
  obtain ⟨k₂, hk₂⟩ := (LieModule.isNilpotent_iff R (↥S₂) (↥S₂)).mp inferInstance
  have hm : ∀ (m : ℕ) (z : S₁ × S₂),
      z ∈ LieModule.lowerCentralSeries R (S₁ × S₂) (S₁ × S₂) m →
        z.1 ∈ LieModule.lowerCentralSeries R (↥S₁) (↥S₁) m ∧
        z.2 ∈ LieModule.lowerCentralSeries R (↥S₂) (↥S₂) m := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨LieSubmodule.mem_top _, LieSubmodule.mem_top _⟩
    | succ m ih =>
      intro z hz
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
      refine Submodule.span_induction (p := fun u _ ↦
          u.1 ∈ LieModule.lowerCentralSeries R (↥S₁) (↥S₁) (m + 1) ∧
          u.2 ∈ LieModule.lowerCentralSeries R (↥S₂) (↥S₂) (m + 1)) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, -, b, hb, rfl⟩
        simp_rw [LieModule.lowerCentralSeries_succ]
        exact ⟨LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.1) (ih b hb).1,
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.2) (ih b hb).2⟩
      · exact ⟨zero_mem _, zero_mem _⟩
      · intro _ _ _ _ hu hv
        exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
      · intro c _ _ hu
        exact ⟨SMulMemClass.smul_mem c hu.1, SMulMemClass.smul_mem c hu.2⟩
  refine (LieModule.isNilpotent_iff R (S₁ × S₂) (S₁ × S₂)).mpr ⟨max k₁ k₂, ?_⟩
  rw [eq_bot_iff]
  intro z hz
  have hpair := hm (max k₁ k₂) z hz
  have hz1 : z.1 = 0 := by
    have hle := LieModule.antitone_lowerCentralSeries R S₁ S₁ (le_max_left k₁ k₂) hpair.1
    rwa [hk₁, LieSubmodule.mem_bot] at hle
  have hz2 : z.2 = 0 := by
    have hle := LieModule.antitone_lowerCentralSeries R S₂ S₂ (le_max_right k₁ k₂) hpair.2
    rwa [hk₂, LieSubmodule.mem_bot] at hle
  exact (LieSubmodule.mem_bot z).mpr (Prod.ext hz1 hz2)

/-- A pair-generated subalgebra of `L₁ × L₂` is nilpotent if and only if both coordinate
projections are nilpotent. -/
theorem isNilpotent_lieSpan_pair_prod_iff (a₁ a₂ : L₁) (b₁ b₂ : L₂) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R (L₁ × L₂) {(a₁, b₁), (a₂, b₂)}) ↔
      LieRing.IsNilpotent (LieSubalgebra.lieSpan R L₁ {a₁, a₂}) ∧
        LieRing.IsNilpotent (LieSubalgebra.lieSpan R L₂ {b₁, b₂}) := by
  let S := LieSubalgebra.lieSpan R (L₁ × L₂) {(a₁, b₁), (a₂, b₂)}
  let S₁ := LieSubalgebra.lieSpan R L₁ {a₁, a₂}
  let S₂ := LieSubalgebra.lieSpan R L₂ {b₁, b₂}
  constructor
  · -- Step 1: Project `S` onto each factor.
    intro hS
    have : LieRing.IsNilpotent S := hS
    have h1 : S.map (LieHom.fst R L₁ L₂) = S₁ := by
      rw [LieSubalgebra.map_lieSpan]
      congr 1; ext x; simp
    have h2 : S.map (LieHom.snd R L₁ L₂) = S₂ := by
      rw [LieSubalgebra.map_lieSpan]
      congr 1; ext x; simp
    have hmap1 : LieRing.IsNilpotent (S.map (LieHom.fst R L₁ L₂)) :=
      isNilpotent_map (LieHom.fst R L₁ L₂) S
    have hmap2 : LieRing.IsNilpotent (S.map (LieHom.snd R L₁ L₂)) :=
      isNilpotent_map (LieHom.snd R L₁ L₂) S
    rw [h1] at hmap1
    rw [h2] at hmap2
    exact ⟨hmap1, hmap2⟩
  · -- Step 2: Embed `S` into `S₁ × S₂`, which is nilpotent when both factors are.
    rintro ⟨h1, h2⟩
    let P : LieSubalgebra R (L₁ × L₂) :=
      { carrier := (S₁ : Set L₁) ×ˢ (S₂ : Set L₂)
        zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
        add_mem' := fun ha hb ↦ ⟨S₁.add_mem ha.1 hb.1, S₂.add_mem ha.2 hb.2⟩
        smul_mem' := fun c _ ha ↦ ⟨S₁.smul_mem c ha.1, S₂.smul_mem c ha.2⟩
        lie_mem' := fun ha hb ↦ ⟨S₁.lie_mem ha.1 hb.1, S₂.lie_mem ha.2 hb.2⟩ }
    have hSP : S ≤ P := by
      rw [LieSubalgebra.lieSpan_le]
      rintro z (rfl | rfl)
      · exact ⟨LieSubalgebra.subset_lieSpan (by simp), LieSubalgebra.subset_lieSpan (by simp)⟩
      · exact ⟨LieSubalgebra.subset_lieSpan (by simp), LieSubalgebra.subset_lieSpan (by simp)⟩
    have : LieRing.IsNilpotent S₁ := h1
    have : LieRing.IsNilpotent S₂ := h2
    let eP : P ≃ₗ⁅R⁆ S₁ × S₂ :=
      { toFun := fun z ↦ (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
        invFun := fun p ↦ ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
        left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    have hPnil : LieRing.IsNilpotent P :=
      eP.nilpotent_iff_equiv_nilpotent.mpr (isNilpotent_prod_subalgebra S₁ S₂)
    exact (LieSubalgebra.inclusion_injective hSP).lieAlgebra_isNilpotent

/-- The pointwise nilpotentizer of `(a, b)` in `L₁ × L₂` is the product of the pointwise
nilpotentizers. -/
theorem nilpotentizerAt_prod (a : L₁) (b : L₂) :
    nilpotentizerAt R (L₁ × L₂) (a, b) = nilpotentizerAt R L₁ a ×ˢ nilpotentizerAt R L₂ b := by
  ext ⟨c, d⟩
  exact isNilpotent_lieSpan_pair_prod_iff a c b d

/-- The global nilpotentizer of a direct product is the product of the global nilpotentizers. -/
theorem nilpotentizer_prod :
    nilpotentizer R (L₁ × L₂) = nilpotentizer R L₁ ×ˢ nilpotentizer R L₂ := by
  ext ⟨a, b⟩
  simp only [mem_nilpotentizer_iff, Set.mem_prod, Prod.forall]
  constructor
  · intro h
    exact ⟨fun c ↦ ((isNilpotent_lieSpan_pair_prod_iff a c b 0).mp (h c 0)).1,
      fun d ↦ ((isNilpotent_lieSpan_pair_prod_iff a 0 b d).mp (h 0 d)).2⟩
  · rintro ⟨ha, hb⟩ c d
    exact (isNilpotent_lieSpan_pair_prod_iff a c b d).mpr ⟨ha c, hb d⟩

private lemma isNilpotent_pi_subalgebra {ι : Type*} [Finite ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (T : ∀ i, LieSubalgebra R (L i))
    (hT : ∀ i, LieRing.IsNilpotent (T i)) :
    LieRing.IsNilpotent (∀ i, T i) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hk : ∀ i, ∃ k : ℕ, LieModule.lowerCentralSeries R (↥(T i)) (↥(T i)) k = ⊥ := fun i ↦
    (LieModule.isNilpotent_iff R (↥(T i)) (↥(T i))).mp (hT i)
  choose k hk using hk
  let K := Finset.univ.sup k
  refine (LieModule.isNilpotent_iff R (∀ i, T i) (∀ i, T i)).mpr ⟨K, ?_⟩
  rw [eq_bot_iff]
  intro z hz
  rw [LieSubmodule.mem_bot]
  funext i
  have hm : ∀ (m : ℕ) (w : ∀ j, T j),
      w ∈ LieModule.lowerCentralSeries R (∀ j, T j) (∀ j, T j) m →
      w i ∈ LieModule.lowerCentralSeries R (↥(T i)) (↥(T i)) m := by
    intro m
    induction m with
    | zero => intro _ _; exact LieSubmodule.mem_top _
    | succ m ih =>
      intro w hw
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
      refine Submodule.span_induction (p := fun u _ ↦
          u i ∈ LieModule.lowerCentralSeries R (↥(T i)) (↥(T i)) (m + 1)) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, -, b, hb, rfl⟩
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (a i)) (ih b hb)
      · exact zero_mem _
      · intro u v _ _ hu hv; exact add_mem hu hv
      · intro c u _ hu; exact SMulMemClass.smul_mem c hu
  have hle := LieModule.antitone_lowerCentralSeries R (T i) (T i)
    (Finset.le_sup (Finset.mem_univ i)) (hm K z hz)
  rwa [hk i, LieSubmodule.mem_bot] at hle

/-- A pair-generated subalgebra of a finite indexed product `∀ i, L i` is nilpotent if and only if
each coordinate subalgebra is nilpotent. -/
theorem isNilpotent_lieSpan_pair_pi_iff {ι : Type*} [Finite ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (x y : ∀ i, L i) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R (∀ i, L i) {x, y}) ↔
      ∀ i, LieRing.IsNilpotent (LieSubalgebra.lieSpan R (L i) {x i, y i}) := by
  let S := LieSubalgebra.lieSpan R (∀ i, L i) {x, y}
  let Si (i : ι) := LieSubalgebra.lieSpan R (L i) {x i, y i}
  constructor
  · intro hS i
    have : LieRing.IsNilpotent S := hS
    have himg : S.map (LieHom.proj (R := R) i) = Si i := by
      rw [LieSubalgebra.map_lieSpan]
      congr 1; ext z; simp
    have hmap := isNilpotent_map (LieHom.proj (R := R) i) S
    rwa [himg] at hmap
  · intro hi
    let P : LieSubalgebra R (∀ i, L i) :=
      { carrier := {z | ∀ i, z i ∈ Si i}
        zero_mem' := fun i ↦ (Si i).zero_mem
        add_mem' := fun ha hb i ↦ (Si i).add_mem (ha i) (hb i)
        smul_mem' := fun c _ ha i ↦ (Si i).smul_mem c (ha i)
        lie_mem' := fun ha hb i ↦ (Si i).lie_mem (ha i) (hb i) }
    have hSP : S ≤ P := by
      rw [LieSubalgebra.lieSpan_le]
      rintro z (rfl | rfl) i
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)
    let eP : P ≃ₗ⁅R⁆ (∀ i, Si i) :=
      { toFun := fun z i ↦ ⟨z.val i, z.property i⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    have hPi : LieRing.IsNilpotent (∀ i, Si i) := isNilpotent_pi_subalgebra L Si hi
    have hPnil : LieRing.IsNilpotent P := eP.nilpotent_iff_equiv_nilpotent.mpr hPi
    exact (LieSubalgebra.inclusion_injective hSP).lieAlgebra_isNilpotent

/-- The global nilpotentizer of a finite indexed product `∀ i, L i` is the product of the global
nilpotentizers. -/
theorem nilpotentizer_pi {ι : Type*} [Finite ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (x : ∀ i, L i) :
    x ∈ nilpotentizer R (∀ i, L i) ↔ ∀ i, x i ∈ nilpotentizer R (L i) := by
  classical
  simp only [mem_nilpotentizer_iff, isNilpotent_lieSpan_pair_pi_iff]
  refine ⟨fun h i w ↦ ?_, fun h y i ↦ h i (y i)⟩
  have h' := h (Function.update 0 i w) i
  rwa [Function.update_self] at h'

end Products

/-! ### 4. Structural characterizations of `nil(L)` -/

section Structure

/-- A Noetherian Lie algebra is nilpotent if and only if `nil(L) = univ`. -/
theorem nilpotentizer_eq_univ_iff_isNilpotent {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsNoetherian R L] :
    nilpotentizer R L = Set.univ ↔ LieRing.IsNilpotent L := by
  constructor
  · intro h
    rw [LieAlgebra.isNilpotent_iff_forall (R := R)]
    intro x
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule R L)
    have heng : ∀ y : L, ∃ n : ℕ, ((ad R L x) ^ n) y = 0 := by
      intro y
      have hy : y ∈ engelSet R L := nilpotentizer_subset_engelSet (h ▸ Set.mem_univ y)
      exact (mem_engelSet_iff R L).mp hy x
    choose n hn using heng
    let N := s.sup n
    refine ⟨N, LinearMap.ext fun y ↦ ?_⟩
    have hy : y ∈ Submodule.span R (s : Set L) := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
      exact Module.End.pow_map_zero_of_le (Finset.le_sup hz) (hn z)
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul c _ _ ha => simp [ha]
  · intro _
    rw [Set.eq_univ_iff_forall]
    intro x y
    exact Function.Injective.lieAlgebra_isNilpotent
      (f := (LieSubalgebra.lieSpan R L {x, y}).incl) Subtype.val_injective

/-- Over any infinite field and finite-dimensional Lie algebra `L`, `nil(L)` coincides with the
hypercenter `Z*(L)`. -/
theorem nilpotentizer_eq_hypercenter (K L : Type*) [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    nilpotentizer K L = (hypercenter K L : Set L) := by
  refine Set.Subset.antisymm ?_ hypercenter_subset_nilpotentizer
  intro x hx
  have hxE : x ∈ engelElementIdeal K L := (mem_engelElementIdeal_iff).mpr fun z ↦
    (LieSubalgebra.mem_engel_iff K z x).mpr
      ((mem_engelSet_iff K L).mp (nilpotentizer_subset_engelSet hx) z)
  exact engelElementIdeal_le_hypercenter K L hxE

/-- Over a field of characteristic zero, `nil(L)` coincides with the hypercenter `Z*(L)`. -/
theorem nilpotentizer_eq_hypercenter_charZero (K L : Type*) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    nilpotentizer K L = (hypercenter K L : Set L) :=
  nilpotentizer_eq_hypercenter K L

/-- In a finite-dimensional completely solvable Lie algebra (`derivedSeries K L 1` is nilpotent)
over any field, `nil(L)` is contained in the nilradical `N(L)`. -/
theorem nilpotentizer_subset_nilradical_of_isNilpotent_derivedSeries (K L : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieRing.IsNilpotent (derivedSeries K L 1)] :
    nilpotentizer K L ⊆ (TauCeti.LieAlgebra.nilradical K L : Set L) := by
  intro x hx
  have hx_ad : IsNilpotent (ad K L x) := by
    refine ⟨Module.finrank K L, LinearMap.ext fun y ↦ ?_⟩
    have hy : y ∈ LieSubalgebra.engel K x :=
      nilpotentizerAt_subset_engel x (mem_nilpotentizerAt_iff.mpr (hx y))
    have hmem : y ∈ (ad K L x).maxGenEigenspace 0 :=
      (Module.End.mem_maxGenEigenspace (ad K L x) 0 y).mpr (by
        simpa [zero_smul, sub_zero] using (LieSubalgebra.mem_engel_iff K x y).mp hy)
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.mem_genEigenspace_nat] at hmem
    simpa [zero_smul, sub_zero] using hmem
  let N := TauCeti.LieAlgebra.nilradical K L
  have hDN : derivedSeries K L 1 ≤ N :=
    LieIdeal.le_nilradical K L (derivedSeries K L 1) inferInstance
  let I : LieIdeal K L :=
    { toSubmodule := (K ∙ x) ⊔ N.toSubmodule
      lie_mem := fun {a b} _ ↦ by
        have hab : ⁅a, b⁆ ∈ derivedSeries K L 1 :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
        exact Submodule.mem_sup_right (hDN hab) }
  have hI_nil : LieRing.IsNilpotent I := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro z
    have hz_ad : IsNilpotent (ad K L (z : L)) :=
      TauCeti.LieAlgebra.isNilpotent_ad_of_mem_span_singleton_sup_nilradical hx_ad z.property
    obtain ⟨m, hm⟩ := hz_ad
    refine ⟨m, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
    have hpow : ∀ k : ℕ, (((ad K I z) ^ k) w : L) = ((ad K L (z : L)) ^ k) (w : L) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ad_apply, pow_succ', mul_apply_eq_comp, ad_apply]
        exact congrArg (fun u : L ↦ ⁅(z : L), u⁆) ih
    rw [hpow m, hm, LinearMap.zero_apply]
    rfl
  have hIN : I ≤ N := LieIdeal.le_nilradical K L I hI_nil
  exact hIN (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))

/-- Over an infinite field, a finite-dimensional Lie algebra with trivial center has trivial
nilpotentizer. -/
theorem nilpotentizer_eq_bot_of_center_eq_bot {K L : Type*} [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] (hc : center K L = ⊥) :
    nilpotentizer K L = ({0} : Set L) := by
  rw [nilpotentizer_eq_hypercenter, hypercenter_eq_bot_of_center_eq_bot hc]
  ext x
  simp

/-- Over an infinite field, every finite-dimensional simple Lie algebra has trivial
nilpotentizer. -/
theorem nilpotentizer_eq_bot_of_isSimple (K L : Type*) [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSimple K L] :
    nilpotentizer K L = ({0} : Set L) :=
  nilpotentizer_eq_bot_of_center_eq_bot (center_eq_bot_of_isSimple K L)

/-- Over an infinite field, every finite-dimensional semisimple Lie algebra has trivial
nilpotentizer. -/
theorem nilpotentizer_eq_bot_of_isSemisimple (K L : Type*) [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSemisimple K L] :
    nilpotentizer K L = ({0} : Set L) :=
  nilpotentizer_eq_bot_of_center_eq_bot (center_eq_bot_of_isSemisimple K L)

/-- Over a field of characteristic zero, the nilpotentizer of a finite-dimensional reductive Lie
algebra equals its center. -/
theorem nilpotentizer_eq_center_of_hasCentralRadical (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L] :
    nilpotentizer K L = (center K L : Set L) := by
  rw [nilpotentizer_eq_hypercenter]
  congr 1
  refine le_antisymm (iSup_le fun k ↦ ?_) center_le_hypercenter
  induction k with
  | zero => rw [ucs_zero]; exact bot_le
  | succ k ih =>
    rw [ucs_succ]
    exact (LieSubmodule.normalizer_mono ih).trans (TauCeti.normalizer_center_eq_center K L).le

end Structure

end LieAlgebra

/-! ### 5. Strongly self-centralizing Lie subalgebras -/

namespace LieSubalgebra

section StronglySelfCentralizing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie subalgebra `U` of `L` is *strongly self-centralizing* if `C_L(x) = U` for every nonzero
`x ∈ U`. -/
class IsStronglySelfCentralizing (U : LieSubalgebra R L) : Prop where
  /-- Every nonzero element of `U` has centralizer in `L` equal to `U`. -/
  centralizer_eq : ∀ ⦃x : L⦄, x ∈ U → x ≠ 0 → LieAlgebra.centralizerSubalgebra R x = U

/-- Unfolding characterization of `LieSubalgebra.IsStronglySelfCentralizing`. -/
@[simp, grind =]
theorem isStronglySelfCentralizing_iff {U : LieSubalgebra R L} :
    U.IsStronglySelfCentralizing ↔
      ∀ ⦃x : L⦄, x ∈ U → x ≠ 0 → LieAlgebra.centralizerSubalgebra R x = U :=
  ⟨fun h ↦ h.centralizer_eq, fun h ↦ ⟨h⟩⟩

private lemma isStronglySelfCentralizing_map_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') {U : LieSubalgebra R L} (hU : U.IsStronglySelfCentralizing) :
    (U.map e.toLieHom).IsStronglySelfCentralizing := by
  refine ⟨fun y hy hy0 ↦ ?_⟩
  rcases (mem_map e.toLieHom U y).mp hy with ⟨x, hxU, rfl⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [LieAlgebra.mem_centralizerSubalgebra_iff] at hz
    have hxz : ⁅x, e.symm z⁆ = 0 := by
      apply e.injective
      simpa using hz
    have hmem : e.symm z ∈ U := by
      rw [← hU.centralizer_eq hxU hx0, LieAlgebra.mem_centralizerSubalgebra_iff]
      exact hxz
    exact (mem_map e.toLieHom U z).mpr ⟨e.symm z, hmem, e.apply_symm_apply z⟩
  · rintro _ ⟨w, hwU, rfl⟩
    rw [LieAlgebra.mem_centralizerSubalgebra_iff]
    have hxw : ⁅x, w⁆ = 0 := by
      have hw : w ∈ LieAlgebra.centralizerSubalgebra R x := by
        rw [hU.centralizer_eq hxU hx0]
        exact hwU
      exact (LieAlgebra.mem_centralizerSubalgebra_iff R x w).mp hw
    change ⁅e x, e w⁆ = 0
    rw [← e.map_lie, hxw, map_zero]

/-- Transport of `LieSubalgebra.IsStronglySelfCentralizing` along a Lie algebra isomorphism. -/
theorem isStronglySelfCentralizing_map_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') {U : LieSubalgebra R L} :
    (U.map e.toLieHom).IsStronglySelfCentralizing ↔ U.IsStronglySelfCentralizing := by
  refine ⟨fun h ↦ ?_, isStronglySelfCentralizing_map_of_equiv e⟩
  have heq : (U.map e.toLieHom).map e.symm.toLieHom = U := by
    ext x
    simp
  rw [← heq]
  exact isStronglySelfCentralizing_map_of_equiv e.symm h

/-- Instance transport of `LieSubalgebra.IsStronglySelfCentralizing` along a Lie algebra
isomorphism. -/
instance instIsStronglySelfCentralizingMapEquiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') (U : LieSubalgebra R L) [hU : U.IsStronglySelfCentralizing] :
    (U.map e.toLieHom).IsStronglySelfCentralizing :=
  (isStronglySelfCentralizing_map_equiv e).mpr hU

/-- Preimage transport of `LieSubalgebra.IsStronglySelfCentralizing` along a Lie algebra
isomorphism. -/
theorem isStronglySelfCentralizing_comap_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') {V : LieSubalgebra R L'} :
    (V.comap e.toLieHom).IsStronglySelfCentralizing ↔ V.IsStronglySelfCentralizing := by
  have heq : V.comap e.toLieHom = V.map e.symm.toLieHom := by
    ext x
    rw [mem_comap, mem_map]
    exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (e.apply_symm_apply y).symm ▸ hy⟩
  rw [heq, isStronglySelfCentralizing_map_equiv]

/-- Every strongly self-centralizing Lie subalgebra is abelian. -/
theorem isLieAbelian_of_isStronglySelfCentralizing (U : LieSubalgebra R L)
    [hU : U.IsStronglySelfCentralizing] : IsLieAbelian U := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  ext
  change ⁅x, y⁆ = 0
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_lie y
  · have hyc : y ∈ LieAlgebra.centralizerSubalgebra R x := by
      rw [hU.centralizer_eq hx hx0]
      exact hy
    exact (LieAlgebra.mem_centralizerSubalgebra_iff R x y).mp hyc

/-- For any nonzero element `x` of a strongly self-centralizing subalgebra `U`,
`nil_L(x) = U`. -/
theorem nilpotentizerAt_eq_of_isStronglySelfCentralizing (U : LieSubalgebra R L)
    [hU : U.IsStronglySelfCentralizing] {x : L} (hx : x ∈ U) (hx0 : x ≠ 0) :
    LieAlgebra.nilpotentizerAt R L x = (U : Set L) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    rw [LieAlgebra.mem_nilpotentizerAt_iff] at hy
    let S := LieSubalgebra.lieSpan R L {x, y}
    have : LieRing.IsNilpotent S := hy
    have hxS : x ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert x {y})
    have : Nontrivial S := ⟨⟨⟨x, hxS⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have : Nontrivial (LieAlgebra.center R S) :=
      LieModule.nontrivial_max_triv_of_isNilpotent R S S
    obtain ⟨⟨z, hz0⟩, hz_ne⟩ := exists_ne (0 : LieAlgebra.center R S)
    have hz_ne0 : (z : L) ≠ 0 := fun h ↦ hz_ne (Subtype.ext (Subtype.ext h))
    have hzx : ⁅x, (z : L)⁆ = 0 := by
      have hz_comm := (LieModule.mem_maxTrivSubmodule R S S z).mp hz0 ⟨x, hxS⟩
      exact congrArg Subtype.val hz_comm
    have hzU : (z : L) ∈ U := by
      rw [← hU.centralizer_eq hx hx0, LieAlgebra.mem_centralizerSubalgebra_iff]
      exact hzx
    have hyz : ⁅(z : L), y⁆ = 0 := by
      have hyS : y ∈ S :=
        LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton y))
      have hz_comm := (LieModule.mem_maxTrivSubmodule R S S z).mp hz0 ⟨y, hyS⟩
      have hval : ⁅y, (z : L)⁆ = 0 := congrArg Subtype.val hz_comm
      rwa [← lie_skew, neg_eq_zero] at hval
    have hyc : y ∈ LieAlgebra.centralizerSubalgebra R (z : L) :=
      (LieAlgebra.mem_centralizerSubalgebra_iff R (z : L) y).mpr hyz
    rwa [hU.centralizer_eq hzU hz_ne0] at hyc
  · rw [← hU.centralizer_eq hx hx0]
    exact LieAlgebra.centralizerSubalgebra_subset_nilpotentizerAt x

/-- If `L` admits a proper nonzero strongly self-centralizing subalgebra `U`,
then `nil(L) = {0}`. -/
theorem nilpotentizer_eq_bot_of_isStronglySelfCentralizing (U : LieSubalgebra R L)
    [U.IsStronglySelfCentralizing] (hbot : U ≠ ⊥) (htop : U ≠ ⊤) :
    LieAlgebra.nilpotentizer R L = ({0} : Set L) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    rw [Set.mem_singleton_iff]
    by_contra hw0
    have hU_ne : ∃ x ∈ U, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (le_antisymm (fun x hx ↦ (LieSubalgebra.mem_bot _).mpr (h x hx)) bot_le)
    obtain ⟨x, hxU, hx0⟩ := hU_ne
    have hwU : w ∈ U := by
      rw [← SetLike.mem_coe, ← nilpotentizerAt_eq_of_isStronglySelfCentralizing U hxU hx0]
      exact LieAlgebra.nilpotentizer_subset_nilpotentizerAt x hw
    have hUw : (U : Set L) = Set.univ := by
      rw [← nilpotentizerAt_eq_of_isStronglySelfCentralizing U hwU hw0]
      exact (LieAlgebra.mem_nilpotentizer_iff_nilpotentizerAt_eq_univ).mp hw
    exact htop (SetLike.coe_injective hUw)
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact LieAlgebra.zero_mem_nilpotentizer

end StronglySelfCentralizing

end LieSubalgebra

/-! ### 6. Concrete structural witnesses -/

section Witnesses

namespace LieAlgebra

namespace AffineLine

open TauCeti.LieAlgebra.AffineLine

/-- Over any field, `LieAlgebra.nilpotentizer K (TauCeti.LieAlgebra.AffineLine K) = {0}`. -/
theorem nilpotentizer_eq_bot (K : Type*) [Field K] :
    LieAlgebra.nilpotentizer K (TauCeti.LieAlgebra.AffineLine K) =
      ({0} : Set (TauCeti.LieAlgebra.AffineLine K)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro u hu
    rw [Set.mem_singleton_iff]
    have huE := LieAlgebra.nilpotentizer_subset_engelSet hu
    have hmem : u ∈ LieAlgebra.engelSubalgebra K (TauCeti.LieAlgebra.AffineLine K) :=
      (LieAlgebra.mem_engelSubalgebra_iff K (TauCeti.LieAlgebra.AffineLine K)).mpr fun x ↦
        (LieSubalgebra.mem_engel_iff K x u).mpr ((LieAlgebra.mem_engelSet_iff K _).mp huE x)
    rw [LieAlgebra.AffineLine.engelSubalgebra_eq_bot K, LieSubalgebra.mem_bot] at hmem
    exact hmem
  · intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact LieAlgebra.zero_mem_nilpotentizer

/-- Over any field, the span of the dilation `(1, 0)` is a strongly self-centralizing Lie
subalgebra of `TauCeti.LieAlgebra.AffineLine K`. -/
theorem isStronglySelfCentralizing_dilationSpan (K : Type*) [Field K] :
    (LieSubalgebra.lieSpan K (TauCeti.LieAlgebra.AffineLine K)
      {dilation K}).IsStronglySelfCentralizing := by
  let U := LieSubalgebra.lieSpan K (TauCeti.LieAlgebra.AffineLine K) {dilation K}
  have hU_span :
      (U : Submodule K (TauCeti.LieAlgebra.AffineLine K)) = Submodule.span K {dilation K} :=
    LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun a ha b hb ↦ by
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb, lie_self]
  refine ⟨fun x hxU hx0 ↦ le_antisymm ?_ ?_⟩
  · intro y hy
    have hx_span : x ∈ Submodule.span K ({dilation K} : Set (TauCeti.LieAlgebra.AffineLine K)) :=
      hU_span ▸ hxU
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
    have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
    have hlie : ⁅c • dilation K, y⁆ = 0 :=
      (LieAlgebra.mem_centralizerSubalgebra_iff K (c • dilation K) y).mp hy
    have hy2 : y.2 = 0 := by
      have h2 := congrArg Prod.snd hlie
      simp only [snd_lie, Prod.smul_fst, fst_dilation, smul_eq_mul, mul_one,
        Prod.smul_snd, snd_dilation, mul_zero, zero_mul, sub_zero, Prod.snd_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc0
    have hy_eq : y = y.1 • dilation K := by ext <;> simp [hy2]
    rw [hy_eq]
    exact U.smul_mem y.1 (LieSubalgebra.subset_lieSpan (Set.mem_singleton _))
  · intro y hyU
    have hx_span : x ∈ Submodule.span K ({dilation K} : Set (TauCeti.LieAlgebra.AffineLine K)) :=
      hU_span ▸ hxU
    have hy_span : y ∈ Submodule.span K ({dilation K} : Set (TauCeti.LieAlgebra.AffineLine K)) :=
      hU_span ▸ hyU
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
    rw [LieAlgebra.mem_centralizerSubalgebra_iff, smul_lie, lie_smul, lie_self,
      smul_zero, smul_zero]

end AffineLine

namespace Engel

/-- Over any commutative ring `R`, `LieAlgebra.nilpotentizer R (Engel R) = Set.univ`. -/
theorem nilpotentizer_eq_univ (R : Type*) [CommRing R] :
    nilpotentizer R (Engel R) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x y
  exact Function.Injective.lieAlgebra_isNilpotent
    (f := (LieSubalgebra.lieSpan R (Engel R) {x, y}).incl) Subtype.val_injective

end Engel

namespace JordanSolvable3Ext

/-- Over any field `K`, the nilpotentizer of `JordanSolvable3Ext K` equals its center. -/
theorem nilpotentizer_eq_center (K : Type*) [Field K] :
    nilpotentizer K (JordanSolvable3Ext K) =
      (center K (JordanSolvable3Ext K) : Set (JordanSolvable3Ext K)) := by
  refine Set.Subset.antisymm ?_ center_subset_nilpotentizer
  intro x hx
  -- Step 1: Vanishing of `x.c2` and `x.c1` from `x ∈ engel K (e3 K)`.
  have he3 : x ∈ LieSubalgebra.engel K (e3 K) :=
    nilpotentizerAt_subset_engel (e3 K) (nilpotentizer_subset_nilpotentizerAt (e3 K) hx)
  obtain ⟨n₃, hn₃⟩ := (LieSubalgebra.mem_engel_iff K (e3 K) x).mp he3
  have hc2_pow : ∀ k : ℕ,
      ((ad K (JordanSolvable3Ext K) (e3 K) ^ k) x).c2 = (-1) ^ k * x.c2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply]
      change ⁅e3 K, (ad K (JordanSolvable3Ext K) (e3 K) ^ k) x⁆.c2 = _
      rw [lie_c2, ih]
      simp [e3_def, pow_succ]
  have hx2 : x.c2 = 0 := by
    have h0 := congrArg c2 hn₃
    rw [hc2_pow n₃, zero_c2, mul_eq_zero] at h0
    exact h0.resolve_left (pow_ne_zero n₃ (neg_ne_zero.mpr one_ne_zero))
  have hc1_pow : ∀ k : ℕ,
      ((ad K (JordanSolvable3Ext K) (e3 K) ^ k) x).c1 = (-1) ^ k * x.c1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply]
      change ⁅e3 K, (ad K (JordanSolvable3Ext K) (e3 K) ^ k) x⁆.c1 = _
      have hk2 : ((ad K (JordanSolvable3Ext K) (e3 K) ^ k) x).c2 = 0 := by
        rw [hc2_pow k, hx2, mul_zero]
      rw [lie_c1, ih, hk2]
      simp [e3_def, pow_succ]
  have hx1 : x.c1 = 0 := by
    have h0 := congrArg c1 hn₃
    rw [hc1_pow n₃, zero_c1, mul_eq_zero] at h0
    exact h0.resolve_left (pow_ne_zero n₃ (neg_ne_zero.mpr one_ne_zero))
  -- Step 2: Vanishing of `x.c3` from `e1 K ∈ engel K x`.
  have he1 : e1 K ∈ LieSubalgebra.engel K x :=
    nilpotentizerAt_subset_engel x (hx (e1 K))
  obtain ⟨n₁, hn₁⟩ := (LieSubalgebra.mem_engel_iff K x (e1 K)).mp he1
  have hc1_xpow : ∀ k : ℕ,
      ((ad K (JordanSolvable3Ext K) x ^ k) (e1 K)).c1 = (-x.c3) ^ k := by
    intro k
    induction k with
    | zero => simp [e1_def]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply]
      change ⁅x, (ad K (JordanSolvable3Ext K) x ^ k) (e1 K)⁆.c1 = _
      have hrest : ∀ m : ℕ,
          ((ad K (JordanSolvable3Ext K) x ^ m) (e1 K)).c2 = 0 ∧
          ((ad K (JordanSolvable3Ext K) x ^ m) (e1 K)).c3 = 0 := by
        intro m
        induction m with
        | zero => simp [e1_def]
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ad_apply]
          exact ⟨by simp [ihm.1, ihm.2, hx2], rfl⟩
      rw [lie_c1, ih, (hrest k).1, (hrest k).2, hx1, hx2]
      ring
  have hx3 : x.c3 = 0 := by
    have h0 := congrArg c1 hn₁
    rw [hc1_xpow n₁, zero_c1] at h0
    exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  exact (mem_center_iff x).mpr ⟨hx1, hx2, hx3⟩

end JordanSolvable3Ext

namespace SpecialLinear

/-- Over any field of characteristic zero, `LieAlgebra.nilpotentizer K (sl (Fin 2) K) = {0}`. -/
theorem sl_fin_two_nilpotentizer_eq_bot (K : Type*) [Field K] [CharZero K] :
    nilpotentizer K (sl (Fin 2) K) = ({0} : Set (sl (Fin 2) K)) := by
  have hc : center K (sl (Fin 2) K) = ⊥ :=
    eq_bot_iff.mpr ((center_le_radical K (sl (Fin 2) K)).trans
      (radical_eq_bot (R := K) (L := sl (Fin 2) K)).le)
  exact nilpotentizer_eq_bot_of_center_eq_bot hc

end SpecialLinear

end LieAlgebra

end Witnesses
