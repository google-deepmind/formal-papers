module

public import TauCeti.GroupTheory.Coxeter.ChainProperty
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Bruhat Covering Pairs, Left Root Inversions, and Multiplicative Weight Differences

This module develops two linked layers of Coxeter and Weyl group infrastructure:

1. **Bruhat covering pairs on a Coxeter system `cs : CoxeterSystem M W`**: we define
   `CoxeterSystem.BruhatCovBy` as `cs.MinimalCosetRepCovBy ∅`, characterize it via `BruhatLE`,
   `BruhatStep`, length increase by one, and order-theoretic `CovBy` for `cs.bruhatPartialOrder`,
   relate it to parabolic covers `MinimalCosetRepCovBy J`, and prove unique single-letter deletion
   (`existsUnique_eraseIdx_of_bruhatCovBy`), reducedness of the deleted word, and prefix/suffix
   factorization with length additivity.
2. **Left root inversion sets and the Rabelo–San Martin difference formula on a finite reduced
   crystallographic `RootPairing ι R M N` with base `b : P.Base`**: we define
   `TauCeti.leftInversions` (`Π_w = Π⁺ ∩ w Π⁻`) and `TauCeti.leftInversionsFinset`, prove
   reduced-product decomposition and injective reduced-word enumeration, decompose the left
   inversion finsets of a Bruhat covering pair `(w', w)`, and establish the algebraic
   Rabelo–San Martin difference formula for weighted root sums `TauCeti.phiSum` and coroot-pairing
   sums `TauCeti.sigmaSum`.

## Main declarations

* `CoxeterSystem.BruhatCovBy`, `CoxeterSystem.bruhatCovBy_iff`,
  `CoxeterSystem.bruhatCovBy_iff_bruhatStep`, `CoxeterSystem.bruhatCovBy_iff_covBy`,
  `CoxeterSystem.minimalCosetRepCovBy_iff_bruhatCovBy`.
* `CoxeterSystem.injective_wordProd_eraseIdx_of_isReduced`,
  `CoxeterSystem.existsUnique_eraseIdx_of_bruhatCovBy`,
  `CoxeterSystem.bruhatCovBy_wordProd_eraseIdx_iff`,
  `CoxeterSystem.wordProd_eq_take_mul_simple_mul_drop`,
  `CoxeterSystem.wordProd_eraseIdx_eq_take_mul_drop`,
  `CoxeterSystem.wordProd_eq_conj_mul_wordProd_eraseIdx`,
  `CoxeterSystem.wordProd_eq_wordProd_eraseIdx_mul_conj`,
  `CoxeterSystem.length_wordProd_eraseIdx_eq_add`.
* `TauCeti.leftInversions`, `TauCeti.leftInversionsFinset`,
  `TauCeti.ncard_leftInversions_eq_length`, `TauCeti.card_leftInversionsFinset_eq_length`,
  `TauCeti.leftInversions_mul_ofIdx_of_isPos`, `TauCeti.leftInversions_mul_of_length_add`,
  `TauCeti.leftInversionsFinset_mul_of_length_add`,
  `TauCeti.injective_leftInversions_word_of_isReduced`,
  `TauCeti.leftInversions_wordProd_eq_range_of_isReduced`,
  `TauCeti.leftInversionsFinset_wordProd_eq_image_of_isReduced`.
* `TauCeti.wordProd_eq_ofIdx_mul_wordProd_eraseIdx`,
  `TauCeti.wordProd_eq_wordProd_eraseIdx_mul_ofIdx`,
  `TauCeti.isPos_weylGroupToPerm_take_of_isReduced`,
  `TauCeti.isPos_weylGroupToPerm_inv_drop_of_isReduced`,
  `TauCeti.leftInversionsFinset_wordProd_split_of_isReduced`,
  `TauCeti.leftInversionsFinset_wordProd_eraseIdx_split_of_bruhatCovBy`.
* `TauCeti.phiSum`, `TauCeti.sigmaSum`, `TauCeti.phiSum_sub_phiSum_eraseIdx_eq`,
  `TauCeti.phiSum_sub_phiSum_eraseIdx_eq_of_eq_one`, `TauCeti.phiSum_sub_phiSum_eraseIdx_eq_one`,
  `TauCeti.sigmaSum_drop_eq_sum_filter_gt`,
  `TauCeti.sigmaSum_drop_eq_sum_filter_gt_of_weylInvariant`.
-/

public section

namespace CoxeterSystem

/-! ### Bruhat covering pairs on a Coxeter system -/

section BruhatCover

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `w` covers `u` in the strong Bruhat order of `cs`, defined as a cover in the trivial parabolic
quotient `W / W_∅`. -/
def BruhatCovBy (u w : W) : Prop :=
  cs.MinimalCosetRepCovBy ∅ u w

theorem bruhatCovBy_def (u w : W) :
    cs.BruhatCovBy u w ↔ cs.MinimalCosetRepCovBy ∅ u w :=
  Iff.rfl

private lemma isMinimalCosetRep_empty (w : W) : cs.IsMinimalCosetRep ∅ w :=
  cs.isMinimalCosetRep_iff.mpr (by simp)

/-- `w` covers `u` in the Bruhat order if and only if `u ≤ w` and
`cs.length u + 1 = cs.length w`. -/
@[simp, grind =]
theorem bruhatCovBy_iff {u w : W} :
    cs.BruhatCovBy u w ↔ cs.BruhatLE u w ∧ cs.length u + 1 = cs.length w := by
  rw [bruhatCovBy_def, minimalCosetRepCovBy_iff]
  simp only [cs.isMinimalCosetRep_empty, true_and]

/-- `w` covers `u` in the Bruhat order if and only if there is a Bruhat edge `u → w` raising the
Coxeter length by exactly one. -/
theorem bruhatCovBy_iff_bruhatStep {u w : W} :
    cs.BruhatCovBy u w ↔ cs.BruhatStep u w ∧ cs.length u + 1 = cs.length w := by
  refine ⟨fun h ↦ ?_, fun ⟨hstep, hlen⟩ ↦ cs.bruhatCovBy_iff.mpr ⟨hstep.bruhatLE, hlen⟩⟩
  rw [bruhatCovBy_iff] at h
  obtain ⟨z, huz, hzw, hzlen⟩ := h.1.exists_bruhatStep_of_ne (by rintro rfl; omega)
  have huz_eq : u = z := by
    by_contra hne
    have := huz.length_lt_of_ne hne
    omega
  subst huz_eq
  exact ⟨hzw, h.2⟩

/-- `cs.BruhatCovBy` coincides with order-theoretic `CovBy` for `cs.bruhatPartialOrder`. -/
theorem bruhatCovBy_iff_covBy {u w : W} :
    cs.BruhatCovBy u w ↔ @CovBy W cs.bruhatPartialOrder.toLT u w := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  constructor
  · intro h
    refine ⟨cs.bruhatPartialOrder_lt.mpr ⟨h.bruhatLE, h.ne⟩, fun z huz hzw ↦ ?_⟩
    rw [cs.bruhatPartialOrder_lt] at huz hzw
    rcases h.eq_or_eq z (cs.isMinimalCosetRep_empty z) huz.1 hzw.1 with rfl | rfl
    · exact huz.2 rfl
    · exact hzw.2 rfl
  · rintro ⟨hlt, hcov⟩
    rw [cs.bruhatPartialOrder_lt] at hlt
    refine ⟨cs.isMinimalCosetRep_empty u, cs.isMinimalCosetRep_empty w, hlt.1, hlt.2,
      fun z _ huz hzw ↦ ?_⟩
    by_contra! hne
    exact hcov (cs.bruhatPartialOrder_lt.mpr ⟨huz, hne.1.symm⟩)
      (cs.bruhatPartialOrder_lt.mpr ⟨hzw, hne.2⟩)

section Projections

variable {cs}

/-- A Bruhat covering pair is comparable in the Bruhat order. -/
theorem BruhatCovBy.bruhatLE {u w : W} (h : cs.BruhatCovBy u w) : cs.BruhatLE u w :=
  (cs.bruhatCovBy_iff.mp h).1

/-- A Bruhat covering pair is joined by a single Bruhat edge. -/
theorem BruhatCovBy.bruhatStep {u w : W} (h : cs.BruhatCovBy u w) : cs.BruhatStep u w :=
  (cs.bruhatCovBy_iff_bruhatStep.mp h).1

/-- A Bruhat covering pair increases Coxeter length by exactly one. -/
theorem BruhatCovBy.length_add_one_eq {u w : W} (h : cs.BruhatCovBy u w) :
    cs.length u + 1 = cs.length w :=
  (cs.bruhatCovBy_iff.mp h).2

/-- The endpoints of a Bruhat covering pair are distinct. -/
theorem BruhatCovBy.ne {u w : W} (h : cs.BruhatCovBy u w) : u ≠ w := by
  rintro rfl
  have := h.length_add_one_eq
  omega

/-- Inversion preserves Bruhat covering pairs. -/
theorem BruhatCovBy.inv {u w : W} (h : cs.BruhatCovBy u w) : cs.BruhatCovBy u⁻¹ w⁻¹ := by
  simpa only [bruhatCovBy_iff, bruhatLE_inv_iff, length_inv] using h

end Projections

/-- Inversion is an involution on Bruhat covering pairs. -/
theorem bruhatCovBy_inv_iff {u w : W} : cs.BruhatCovBy u⁻¹ w⁻¹ ↔ cs.BruhatCovBy u w := by
  simp

/-- Every simple reflection covers the identity in the Bruhat order. -/
theorem bruhatCovBy_one_simple (i : B) : cs.BruhatCovBy 1 (cs.simple i) := by
  simp

/-- Removing a left descent produces a Bruhat cover. -/
theorem bruhatCovBy_simple_mul_of_isLeftDescent {w : W} {i : B} (hi : cs.IsLeftDescent w i) :
    cs.BruhatCovBy (cs.simple i * w) w :=
  minimalCosetRepCovBy_simple_mul_of_isLeftDescent (cs.isMinimalCosetRep_empty w) hi

/-- Removing a right descent produces a Bruhat cover. -/
theorem bruhatCovBy_mul_simple_of_isRightDescent {w : W} {i : B} (hi : cs.IsRightDescent w i) :
    cs.BruhatCovBy (w * cs.simple i) w := by
  rw [← cs.bruhatCovBy_inv_iff, mul_inv_rev, cs.inv_simple]
  exact cs.bruhatCovBy_simple_mul_of_isLeftDescent (cs.isLeftDescent_inv_iff.mpr hi)

/-- Between two `J`-minimal coset representatives, covering in the parabolic quotient `W / W_J`
coincides with covering in the ambient Bruhat order of `W`. -/
theorem minimalCosetRepCovBy_iff_bruhatCovBy {J : Set B} {u w : W}
    (hu : cs.IsMinimalCosetRep J u) (hw : cs.IsMinimalCosetRep J w) :
    cs.MinimalCosetRepCovBy J u w ↔ cs.BruhatCovBy u w := by
  rw [minimalCosetRepCovBy_iff, cs.bruhatCovBy_iff]
  simp only [hu, hw, true_and]

/-! ### Unique single-letter deletion and word factorization -/

/-- For any reduced word `ω`, deleting distinct positions produces distinct group elements. -/
theorem injective_wordProd_eraseIdx_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    Function.Injective (fun I : Fin ω.length ↦ cs.wordProd (ω.eraseIdx I.val)) := by
  intro I J hIJ
  have heq : (cs.leftInvSeq ω).getD I.val 1 = (cs.leftInvSeq ω).getD J.val 1 :=
    mul_right_cancel (((cs.getD_leftInvSeq_mul_wordProd ω I.val).trans hIJ).trans
      (cs.getD_leftInvSeq_mul_wordProd ω J.val).symm)
  rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at heq
  exact Fin.ext ((hω.nodup_leftInvSeq.getElem_inj_iff (i := I.val) (j := J.val)).mp heq)

/-- **Unique single-letter deletion for a Bruhat cover.** If `w` covers `w'` in the Bruhat order
and `ω` is any reduced word spelling `w`, then there is a unique position `I : Fin ω.length` whose
deletion from `ω` spells `w'`. -/
theorem existsUnique_eraseIdx_of_bruhatCovBy {w' w : W} (hcov : cs.BruhatCovBy w' w)
    {ω : List B} (hω : cs.IsReduced ω) (hw : cs.wordProd ω = w) :
    ∃! I : Fin ω.length, cs.wordProd (ω.eraseIdx I.val) = w' := by
  obtain ⟨t, ht, hwt, hlt⟩ := cs.bruhatStep_iff.mp hcov.bruhatStep
  have htw : t * w = w' := by rw [hwt, ← mul_assoc, ht.mul_self, one_mul]
  obtain ⟨j, hj, hje⟩ := cs.strongExchange ⟨ht, by rwa [hw, htw]⟩
  have hjw : cs.wordProd (ω.eraseIdx j) = w' := by rw [← hje, hw, htw]
  exact ⟨⟨j, hj⟩, hjw, fun J hJ ↦
    cs.injective_wordProd_eraseIdx_of_isReduced hω (hJ.trans hjw.symm)⟩

/-- Deleting a letter at position `I` of a reduced word `ω` yields a Bruhat cover of
`cs.wordProd ω` if and only if the deleted word `ω.eraseIdx I.val` is again reduced. -/
theorem bruhatCovBy_wordProd_eraseIdx_iff {ω : List B} (hω : cs.IsReduced ω) (I : Fin ω.length) :
    cs.BruhatCovBy (cs.wordProd (ω.eraseIdx I.val)) (cs.wordProd ω) ↔
      cs.IsReduced (ω.eraseIdx I.val) := by
  have hle := cs.bruhatLE_wordProd_eraseIdx hω I.isLt
  have hlen := List.length_eraseIdx_add_one I.isLt
  rw [cs.bruhatCovBy_iff, hω.eq, IsReduced]
  simp only [hle, true_and]
  omega

/-- Splitting a word at position `I` factors its product as `v * s_I * u`. -/
theorem wordProd_eq_take_mul_simple_mul_drop (ω : List B) (I : Fin ω.length) :
    cs.wordProd ω =
      cs.wordProd (ω.take I.val) * cs.simple ω[I.val] * cs.wordProd (ω.drop (I.val + 1)) := by
  conv_lhs => rw [← List.take_append_drop (I.val + 1) ω]
  rw [List.take_add_one, List.getElem?_eq_getElem I.isLt, Option.toList_some,
    cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton]

/-- Deleting position `I` from a word yields the product `v * u` of its prefix and suffix. -/
theorem wordProd_eraseIdx_eq_take_mul_drop (ω : List B) (I : Fin ω.length) :
    cs.wordProd (ω.eraseIdx I.val) =
      cs.wordProd (ω.take I.val) * cs.wordProd (ω.drop (I.val + 1)) := by
  rw [List.eraseIdx_eq_take_drop_succ, cs.wordProd_append]

/-- Left reflection factorization at position `I`: `w = (v * s_I * v⁻¹) * w'`. -/
theorem wordProd_eq_conj_mul_wordProd_eraseIdx (ω : List B) (I : Fin ω.length) :
    cs.wordProd ω =
      (cs.wordProd (ω.take I.val) * cs.simple ω[I.val] * (cs.wordProd (ω.take I.val))⁻¹) *
        cs.wordProd (ω.eraseIdx I.val) := by
  rw [cs.wordProd_eq_take_mul_simple_mul_drop ω I, cs.wordProd_eraseIdx_eq_take_mul_drop ω I]
  group

/-- Right reflection factorization at position `I`: `w = w' * (u⁻¹ * s_I * u)`. -/
theorem wordProd_eq_wordProd_eraseIdx_mul_conj (ω : List B) (I : Fin ω.length) :
    cs.wordProd ω =
      cs.wordProd (ω.eraseIdx I.val) *
        ((cs.wordProd (ω.drop (I.val + 1)))⁻¹ * cs.simple ω[I.val] *
          cs.wordProd (ω.drop (I.val + 1))) := by
  rw [cs.wordProd_eq_take_mul_simple_mul_drop ω I, cs.wordProd_eraseIdx_eq_take_mul_drop ω I]
  group

/-- When deleting position `I` from a reduced word `ω` yields a Bruhat cover, the length of the
deleted product `w' = v * u` is the sum of the lengths of its prefix `v` and suffix `u`. -/
theorem length_wordProd_eraseIdx_eq_add {ω : List B} (hω : cs.IsReduced ω) (I : Fin ω.length)
    (hcov : cs.BruhatCovBy (cs.wordProd (ω.eraseIdx I.val)) (cs.wordProd ω)) :
    cs.length (cs.wordProd (ω.eraseIdx I.val)) =
      cs.length (cs.wordProd (ω.take I.val)) + cs.length (cs.wordProd (ω.drop (I.val + 1))) := by
  have hlen := hcov.length_add_one_eq
  rw [(hω.take I.val).eq, (hω.drop (I.val + 1)).eq, List.length_take, List.length_drop,
    Nat.min_eq_left I.isLt.le]
  rw [hω.eq] at hlen
  omega

end BruhatCover

/-! ### Non-vacuity and non-tautology witnesses on `S₃` -/

private lemma length_simple_zero_mul_simple_one_permThree :
    (TauCeti.permCoxeterSystem 3).length
      ((TauCeti.permCoxeterSystem 3).simple ⟨0, by decide⟩ *
        (TauCeti.permCoxeterSystem 3).simple ⟨1, by decide⟩) = 2 := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := ⟨0, by decide⟩
  let i1 : Fin (3 - 1) := ⟨1, by decide⟩
  have hnd : ¬ cs.IsRightDescent (cs.simple i0) i1 := by
    intro hd
    have h0 : cs.length (cs.simple i0 * cs.simple i1) = 0 := by
      have := cs.isRightDescent_iff.mp hd
      rw [cs.length_simple] at this
      omega
    have h1 := cs.length_eq_zero_iff.mp h0
    rw [mul_eq_one_iff_eq_inv, cs.inv_simple, TauCeti.permCoxeterSystem_simple,
      TauCeti.permCoxeterSystem_simple] at h1
    exact absurd (TauCeti.BraidGroup.transposition_injective h1) (by decide)
  rw [cs.not_isRightDescent_iff.mp hnd, cs.length_simple]

/-- Non-vacuity witness on `S₃`: `s₀ ⋖ s₀ s₁` is a nontrivial Bruhat covering pair of length
`1 < 2`. -/
theorem exists_bruhatCovBy_permCoxeterSystem_three :
    ∃ u w : Equiv.Perm (Fin 3),
      (TauCeti.permCoxeterSystem 3).BruhatCovBy u w ∧
        (TauCeti.permCoxeterSystem 3).length u = 1 := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := ⟨0, by decide⟩
  let i1 : Fin (3 - 1) := ⟨1, by decide⟩
  have hlen := length_simple_zero_mul_simple_one_permThree
  refine ⟨cs.simple i0, cs.simple i0 * cs.simple i1, ?_, cs.length_simple i0⟩
  rw [cs.bruhatCovBy_iff]
  exact ⟨(cs.bruhatStep_mul_simple i1 (by rw [cs.length_simple, hlen]; omega)).bruhatLE,
    by rw [cs.length_simple, hlen]⟩

/-- Non-tautology witness on `S₃`: `1 ≤ s₀ s₁` in Bruhat order, yet `s₀ s₁` does not cover `1`. -/
theorem exists_bruhatLE_not_bruhatCovBy_permCoxeterSystem_three :
    ∃ u w : Equiv.Perm (Fin 3),
      (TauCeti.permCoxeterSystem 3).BruhatLE u w ∧
        ¬ (TauCeti.permCoxeterSystem 3).BruhatCovBy u w := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := ⟨0, by decide⟩
  let i1 : Fin (3 - 1) := ⟨1, by decide⟩
  have hlen := length_simple_zero_mul_simple_one_permThree
  refine ⟨1, cs.simple i0 * cs.simple i1, cs.one_bruhatLE _, ?_⟩
  rw [cs.bruhatCovBy_iff, cs.length_one, hlen]
  omega

end CoxeterSystem

namespace TauCeti

/-! ### Left root inversion sets -/

section LeftInversions

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [CharZero R] (b : P.Base)

/-- The left root inversion set `Π_w = Π⁺ ∩ w Π⁻` of a Weyl-group element `w`: the positive root
indices sent to negative roots by `w⁻¹`. -/
noncomputable def leftInversions (w : P.weylGroup) : Set ι :=
  inversions P b w⁻¹

theorem leftInversions_def (w : P.weylGroup) :
    leftInversions P b w = inversions P b w⁻¹ :=
  (rfl)

@[simp, grind =]
theorem mem_leftInversions_iff (w : P.weylGroup) (i : ι) :
    i ∈ leftInversions P b w ↔ b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ i) :=
  mem_inversions P b w⁻¹ i

@[simp]
theorem leftInversions_one : leftInversions P b 1 = ∅ := by
  rw [leftInversions_def, inv_one, inversions_one]

/-- Inverting `w` converts left root inversions back to right inversions. -/
theorem leftInversions_inv (w : P.weylGroup) : leftInversions P b w⁻¹ = inversions P b w := by
  rw [leftInversions_def, inv_inv]

/-- Every left root inversion is a positive root. -/
theorem leftInversions_subset_posRoots (w : P.weylGroup) :
    leftInversions P b w ⊆ posRoots P b :=
  inversions_subset_posRoots P b w⁻¹

/-- The left and right root inversion sets of `w` have equal cardinality. -/
theorem ncard_leftInversions_eq_ncard_inversions (w : P.weylGroup) :
    (leftInversions P b w).ncard = (inversions P b w).ncard :=
  ncard_inversions_inv P b w

/-- For any positive root `i`, its image `w i` does not lie in `leftInversions P b w`. -/
theorem weylGroupToPerm_notMem_leftInversions (w : P.weylGroup) {i : ι} (hi : b.IsPos i) :
    P.weylGroupToPerm w i ∉ leftInversions P b w := by
  rw [mem_leftInversions_iff, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact fun h ↦ h.2 hi

/-- The left root inversion set of `w` as a finset, when `ι` is finite. -/
noncomputable def leftInversionsFinset [Finite ι] (w : P.weylGroup) : Finset ι :=
  inversionsFinset P b w⁻¹

theorem leftInversionsFinset_def [Finite ι] (w : P.weylGroup) :
    leftInversionsFinset P b w = inversionsFinset P b w⁻¹ :=
  (rfl)

@[simp, grind =]
theorem mem_leftInversionsFinset_iff [Finite ι] (w : P.weylGroup) (i : ι) :
    i ∈ leftInversionsFinset P b w ↔ i ∈ leftInversions P b w :=
  mem_inversionsFinset P b w⁻¹ i

@[simp, norm_cast]
theorem coe_leftInversionsFinset [Finite ι] (w : P.weylGroup) :
    (leftInversionsFinset P b w : Set ι) = leftInversions P b w :=
  coe_inversionsFinset P b w⁻¹

@[simp]
theorem leftInversionsFinset_one [Finite ι] : leftInversionsFinset P b 1 = ∅ := by
  ext i; simp

/-- The cardinality of `leftInversionsFinset P b w` agrees with `Set.ncard`. -/
theorem card_leftInversionsFinset_eq_ncard [Finite ι] (w : P.weylGroup) :
    (leftInversionsFinset P b w).card = (leftInversions P b w).ncard :=
  card_inversionsFinset P b w⁻¹

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- The left root inversion set of a simple reflection is the singleton of its simple root. -/
theorem leftInversions_ofIdx {i : ι} (hi : i ∈ b.support) :
    leftInversions P b (RootPairing.weylGroup.ofIdx P i) = {i} := by
  rw [leftInversions_def, RootPairing.weylGroup.ofIdx_inv_eq, inversions_ofIdx P b hi]

/-- The number of left root inversions of `w` equals its Coxeter length. -/
theorem ncard_leftInversions_eq_length (w : P.weylGroup) :
    (leftInversions P b w).ncard = (weylCoxeterSystem P b).length w := by
  rw [ncard_leftInversions_eq_ncard_inversions, length_weylCoxeterSystem_eq]

/-- The cardinality of the left root inversion finset of `w` equals its Coxeter length. -/
theorem card_leftInversionsFinset_eq_length (w : P.weylGroup) :
    (leftInversionsFinset P b w).card = (weylCoxeterSystem P b).length w := by
  rw [card_leftInversionsFinset_eq_ncard, ncard_leftInversions_eq_length]

/-! ### Stepwise update, reduced-product decomposition, and reduced-word enumeration -/

private lemma isPos_weylGroupToPerm_of_length_lt (w : P.weylGroup) {i : ι} (hi : b.IsPos i)
    (hlt : (weylCoxeterSystem P b).length w <
      (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P i)) :
    b.IsPos (P.weylGroupToPerm w i) := by
  rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq] at hlt
  have hnotmem := (lt_ncard_inversions_mul_ofIdx_iff P b w hi).mp hlt
  by_contra hneg
  exact hnotmem ((mem_inversions P b w i).mpr ⟨hi, hneg⟩)

private lemma isPos_reflectionPerm_iff_of_ne {i j : ι} (hi : i ∈ b.support)
    (h1 : j ≠ i) (h2 : j ≠ P.reflectionPerm i i) :
    b.IsPos (P.reflectionPerm i j) ↔ b.IsPos j := by
  let _ := P.indexNeg
  refine ⟨fun hpos ↦ by_contra fun hjneg ↦ ?_, fun hjpos ↦ hjpos.reflectionPerm hi h1⟩
  have hneg_pos : b.IsPos (-j) :=
    (RootPairing.Base.IsPos.neg_iff_not (b := b) (i := j)).mpr hjneg
  have hneg_ne : -j ≠ i := fun h ↦
    h2 (by simpa [RootPairing.indexNeg_neg] using congrArg (fun k : ι ↦ -k) h)
  have hrefl_pos : b.IsPos (P.reflectionPerm i (-j)) := hneg_pos.reflectionPerm hi hneg_ne
  have hcomm : P.reflectionPerm i (-j) = -(P.reflectionPerm i j) := by
    simpa only [RootPairing.weylGroupToPerm_ofIdx_apply] using
      P.weylGroupToPerm_neg (RootPairing.weylGroup.ofIdx P i) j
  rw [hcomm, RootPairing.Base.IsPos.neg_iff_not] at hrefl_pos
  exact hrefl_pos hpos

/-- Appending a simple reflection `s_i` that keeps `w i` positive inserts `w i` into
`leftInversions P b w`. -/
theorem leftInversions_mul_ofIdx_of_isPos (w : P.weylGroup) {i : ι} (hi : i ∈ b.support)
    (hpos : b.IsPos (P.weylGroupToPerm w i)) :
    leftInversions P b (w * RootPairing.weylGroup.ofIdx P i) =
      insert (P.weylGroupToPerm w i) (leftInversions P b w) := by
  let _ := P.indexNeg
  ext δ
  simp only [mem_leftInversions_iff, Set.mem_insert_iff, mul_inv_rev,
    RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroupToPerm_ofIdx_mul_apply]
  by_cases hδ1 : δ = P.weylGroupToPerm w i
  · subst hδ1
    simp only [hpos, true_and, true_or, iff_true, map_inv, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
    rw [← RootPairing.indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not, not_not]
    exact b.isPos_of_mem_support hi
  · by_cases hδ2 : P.weylGroupToPerm w⁻¹ δ = P.reflectionPerm i i
    · have hδeq : δ = -(P.weylGroupToPerm w i) := by
        have h1 : δ = P.weylGroupToPerm w (P.reflectionPerm i i) := by
          rw [← hδ2, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        rw [h1, ← RootPairing.indexNeg_neg, P.weylGroupToPerm_neg]
      have hnotpos : ¬ b.IsPos δ := by
        rw [hδeq, RootPairing.Base.IsPos.neg_iff_not, not_not]; exact hpos
      simp only [hnotpos, hδ1, false_and, false_or]
    · have hne1 : P.weylGroupToPerm w⁻¹ δ ≠ i := fun h ↦
        hδ1 (by rw [← h, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      rw [isPos_reflectionPerm_iff_of_ne P b hi hne1 hδ2]
      simp only [hδ1, false_or]

/-- If `v * u` is length-additive (`ℓ(v * u) = ℓ(v) + ℓ(u)`), then `leftInversions P b (v * u)` is
the disjoint union of `leftInversions P b v` and `P.weylGroupToPerm v '' leftInversions P b u`. -/
theorem leftInversions_mul_of_length_add {v u : P.weylGroup}
    (hlen : (weylCoxeterSystem P b).length (v * u) =
      (weylCoxeterSystem P b).length v + (weylCoxeterSystem P b).length u) :
    leftInversions P b (v * u) =
        leftInversions P b v ∪ P.weylGroupToPerm v '' leftInversions P b u ∧
      Disjoint (leftInversions P b v) (P.weylGroupToPerm v '' leftInversions P b u) := by
  obtain ⟨τ, hτred, rfl⟩ := (weylCoxeterSystem P b).exists_isReduced u
  rw [weylCoxeterSystem_wordProd] at hlen ⊢
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ a ih =>
    have hτred' : (weylCoxeterSystem P b).IsReduced τ := by simpa using hτred.take τ.length
    have hτa_prod : wordProd P b (τ ++ [a]) =
        wordProd P b τ * RootPairing.weylGroup.ofIdx P (a : ι) := by simp
    have hτa_len : (weylCoxeterSystem P b).length
        (wordProd P b τ * RootPairing.weylGroup.ofIdx P (a : ι)) =
        (weylCoxeterSystem P b).length (wordProd P b τ) + 1 := by
      have h1 := hτred.eq; have h2 := hτred'.eq
      rw [weylCoxeterSystem_wordProd, hτa_prod, List.length_append, List.length_singleton] at h1
      rw [weylCoxeterSystem_wordProd] at h2
      omega
    have hvτ_le := (weylCoxeterSystem P b).length_mul_le v (wordProd P b τ)
    have hstep_le := (weylCoxeterSystem P b).length_mul_le (v * wordProd P b τ)
      (RootPairing.weylGroup.ofIdx P (a : ι))
    have hlen_s : (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P (a : ι)) = 1 := by
      rw [← weylCoxeterSystem_simple]; exact (weylCoxeterSystem P b).length_simple a
    rw [hτa_prod, ← mul_assoc] at hlen
    have hvτ_len : (weylCoxeterSystem P b).length (v * wordProd P b τ) =
        (weylCoxeterSystem P b).length v + (weylCoxeterSystem P b).length (wordProd P b τ) := by
      omega
    have hpos_vτ := isPos_weylGroupToPerm_of_length_lt P b (v * wordProd P b τ)
      (b.isPos_of_mem_support a.property) (by omega)
    have hpos_τ := isPos_weylGroupToPerm_of_length_lt P b (wordProd P b τ)
      (b.isPos_of_mem_support a.property) (by omega)
    obtain ⟨heq, hdisj⟩ := ih hτred' hvτ_len
    rw [hτa_prod, ← mul_assoc,
      leftInversions_mul_ofIdx_of_isPos P b (v * wordProd P b τ) a.property hpos_vτ,
      leftInversions_mul_ofIdx_of_isPos P b (wordProd P b τ) a.property hpos_τ, Set.image_insert_eq]
    have hmap : P.weylGroupToPerm (v * wordProd P b τ) (a : ι) =
        P.weylGroupToPerm v (P.weylGroupToPerm (wordProd P b τ) (a : ι)) := by
      rw [map_mul, Equiv.Perm.mul_apply]
    have hnotmem_vτ := weylGroupToPerm_notMem_leftInversions P b (v * wordProd P b τ)
      (b.isPos_of_mem_support a.property)
    rw [heq] at hnotmem_vτ ⊢
    refine ⟨by rw [hmap, Set.union_insert], ?_⟩
    rw [Set.disjoint_insert_right]
    exact ⟨fun hmem ↦ hnotmem_vτ (Or.inl (hmap ▸ hmem)), hdisj⟩

/-- Finset form of `TauCeti.leftInversions_mul_of_length_add`. -/
theorem leftInversionsFinset_mul_of_length_add [DecidableEq ι] {v u : P.weylGroup}
    (hlen : (weylCoxeterSystem P b).length (v * u) =
      (weylCoxeterSystem P b).length v + (weylCoxeterSystem P b).length u) :
    leftInversionsFinset P b (v * u) =
        leftInversionsFinset P b v ∪ (leftInversionsFinset P b u).image (P.weylGroupToPerm v) ∧
      Disjoint (leftInversionsFinset P b v)
        ((leftInversionsFinset P b u).image (P.weylGroupToPerm v)) := by
  obtain ⟨heq, hdisj⟩ := leftInversions_mul_of_length_add P b hlen
  refine ⟨Finset.coe_injective ?_, (Finset.disjoint_coe).mp ?_⟩
  · simpa only [Finset.coe_union, Finset.coe_image, coe_leftInversionsFinset] using heq
  · simpa only [Finset.coe_image, coe_leftInversionsFinset] using hdisj

private theorem leftInversions_wordProd_enumeration_aux {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) :
    Function.Injective
      (fun k : Fin ω.length ↦ P.weylGroupToPerm (wordProd P b (ω.take k.val)) (ω[k.val] : ι)) ∧
    leftInversions P b (wordProd P b ω) =
      Set.range
        (fun k : Fin ω.length ↦
          P.weylGroupToPerm (wordProd P b (ω.take k.val)) (ω[k.val] : ι)) := by
  induction ω using List.reverseRecOn with
  | nil => exact ⟨fun k ↦ Fin.elim0 k, by ext i; simp⟩
  | append_singleton ω a ih =>
    have hω' : (weylCoxeterSystem P b).IsReduced ω := by simpa using hω.take ω.length
    obtain ⟨hinj', hrange'⟩ := ih hω'
    have hlen_step : (weylCoxeterSystem P b).length
        (wordProd P b ω * RootPairing.weylGroup.ofIdx P (a : ι)) =
        (weylCoxeterSystem P b).length (wordProd P b ω) + 1 := by
      have h1 := hω.eq; have h2 := hω'.eq
      simp only [weylCoxeterSystem_wordProd, wordProd_append, wordProd_cons, wordProd_nil,
        mul_one, List.length_append, List.length_singleton] at h1 h2
      omega
    have hpos := isPos_weylGroupToPerm_of_length_lt P b (wordProd P b ω)
      (b.isPos_of_mem_support a.property) (by omega)
    have hnotmem := weylGroupToPerm_notMem_leftInversions P b (wordProd P b ω)
      (b.isPos_of_mem_support a.property)
    have hstep : leftInversions P b (wordProd P b (ω ++ [a])) =
        insert (P.weylGroupToPerm (wordProd P b ω) (a : ι))
          (leftInversions P b (wordProd P b ω)) := by
      rw [wordProd_append, wordProd_cons, wordProd_nil, mul_one]
      exact leftInversions_mul_ofIdx_of_isPos P b (wordProd P b ω) a.property hpos
    have hval_lt : ∀ (k : Fin (ω ++ [a]).length) (hk : k.val < ω.length),
        P.weylGroupToPerm (wordProd P b ((ω ++ [a]).take k.val)) ((ω ++ [a])[k.val] : ι) =
          P.weylGroupToPerm (wordProd P b (ω.take k.val)) (ω[k.val] : ι) := fun k hk ↦ by
      rw [List.take_append_of_le_length hk.le, List.getElem_append_left hk]
    have hval_eq : ∀ (k : Fin (ω ++ [a]).length), k.val = ω.length →
        P.weylGroupToPerm (wordProd P b ((ω ++ [a]).take k.val)) ((ω ++ [a])[k.val] : ι) =
          P.weylGroupToPerm (wordProd P b ω) (a : ι) := fun k hk ↦ by simp [hk]
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h12
      dsimp only at h12
      have hk₁le : k₁.val ≤ ω.length := by have := k₁.isLt; simp at this; omega
      have hk₂le : k₂.val ≤ ω.length := by have := k₂.isLt; simp at this; omega
      rcases lt_or_eq_of_le hk₁le with hk₁ | hk₁ <;>
        rcases lt_or_eq_of_le hk₂le with hk₂ | hk₂
      · rw [hval_lt k₁ hk₁, hval_lt k₂ hk₂] at h12
        have heq : (⟨k₁.val, hk₁⟩ : Fin ω.length) = ⟨k₂.val, hk₂⟩ := hinj' h12
        exact Fin.ext (congrArg (Fin.val : Fin ω.length → ℕ) heq)
      · rw [hval_lt k₁ hk₁, hval_eq k₂ hk₂] at h12
        exact absurd (hrange' ▸ ⟨⟨k₁.val, hk₁⟩, h12⟩) hnotmem
      · rw [hval_eq k₁ hk₁, hval_lt k₂ hk₂] at h12
        exact absurd (hrange' ▸ ⟨⟨k₂.val, hk₂⟩, h12.symm⟩) hnotmem
      · exact Fin.ext (hk₁.trans hk₂.symm)
    · rw [hstep, hrange']
      ext δ
      simp only [Set.mem_insert_iff, Set.mem_range]
      refine ⟨?_, fun ⟨k, h⟩ ↦ ?_⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨⟨ω.length, by simp⟩, hval_eq ⟨ω.length, by simp⟩ rfl⟩
        · have hklt : k.val < (ω ++ [a]).length := by simp
          exact ⟨⟨k.val, hklt⟩, hval_lt ⟨k.val, hklt⟩ k.isLt⟩
      · subst h
        have hkle : k.val ≤ ω.length := by have := k.isLt; simp at this; omega
        rcases lt_or_eq_of_le hkle with hk | hk
        · exact Or.inr ⟨⟨k.val, hk⟩, (hval_lt k hk).symm⟩
        · exact Or.inl (hval_eq k hk)

/-- Along any reduced word `ω`, the root sequence `k ↦ (s₁ ⋯ s_{k-1})(α_k)` is injective. -/
theorem injective_leftInversions_word_of_isReduced {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) :
    Function.Injective
      (fun k : Fin ω.length ↦ P.weylGroupToPerm (wordProd P b (ω.take k.val)) (ω[k.val] : ι)) :=
  (leftInversions_wordProd_enumeration_aux P b hω).1

/-- Along any reduced word `ω`, `leftInversions P b (wordProd P b ω)` is the exact range of
`k ↦ (s₁ ⋯ s_{k-1})(α_k)`. -/
theorem leftInversions_wordProd_eq_range_of_isReduced {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) :
    leftInversions P b (wordProd P b ω) =
      Set.range
        (fun k : Fin ω.length ↦
          P.weylGroupToPerm (wordProd P b (ω.take k.val)) (ω[k.val] : ι)) :=
  (leftInversions_wordProd_enumeration_aux P b hω).2

/-- Finset version of `TauCeti.leftInversions_wordProd_eq_range_of_isReduced`. -/
theorem leftInversionsFinset_wordProd_eq_image_of_isReduced [DecidableEq ι] {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) :
    leftInversionsFinset P b (wordProd P b ω) =
      Finset.univ.image
        (fun k : Fin ω.length ↦
          P.weylGroupToPerm (wordProd P b (ω.take k.val)) (ω[k.val] : ι)) := by
  apply Finset.coe_injective
  simp only [coe_leftInversionsFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact leftInversions_wordProd_eq_range_of_isReduced P b hω

/-! ### Bruhat cover reflections and left-inversion decompositions -/

/-- Left root-reflection factorization at position `I`: `w = s_β * w'` with `β = v(α_I)`. -/
theorem wordProd_eq_ofIdx_mul_wordProd_eraseIdx (ω : List b.support) (I : Fin ω.length) :
    wordProd P b ω =
      RootPairing.weylGroup.ofIdx P
          (P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι)) *
        wordProd P b (ω.eraseIdx I.val) := by
  rw [RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj,
    ← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd,
    ← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_simple]
  exact (weylCoxeterSystem P b).wordProd_eq_conj_mul_wordProd_eraseIdx ω I

/-- Right root-reflection factorization at position `I`: `w = w' * s_γ` with `γ = u⁻¹(α_I)`. -/
theorem wordProd_eq_wordProd_eraseIdx_mul_ofIdx (ω : List b.support) (I : Fin ω.length) :
    wordProd P b ω =
      wordProd P b (ω.eraseIdx I.val) *
        RootPairing.weylGroup.ofIdx P
          (P.weylGroupToPerm (wordProd P b (ω.drop (I.val + 1)))⁻¹ (ω[I.val] : ι)) := by
  rw [RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj, inv_inv,
    ← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd,
    ← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_simple]
  exact (weylCoxeterSystem P b).wordProd_eq_wordProd_eraseIdx_mul_conj ω I

/-- Along a reduced word `ω`, the left reflecting root `β = v(α_I)` at position `I` is
positive. -/
theorem isPos_weylGroupToPerm_take_of_isReduced {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length) :
    b.IsPos (P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι)) := by
  have hmem : P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι) ∈
      leftInversions P b (wordProd P b ω) :=
    (leftInversions_wordProd_eq_range_of_isReduced P b hω).symm ▸ ⟨I, rfl⟩
  exact ((mem_leftInversions_iff P b _ _).mp hmem).1

/-- Along a reduced word `ω`, the right reflecting root `γ = u⁻¹(α_I)` at position `I` is
positive. -/
theorem isPos_weylGroupToPerm_inv_drop_of_isReduced {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length) :
    b.IsPos (P.weylGroupToPerm (wordProd P b (ω.drop (I.val + 1)))⁻¹ (ω[I.val] : ι)) := by
  have hlen : (weylCoxeterSystem P b).length
      (RootPairing.weylGroup.ofIdx P (ω[I.val] : ι) * wordProd P b (ω.drop (I.val + 1))) =
      (weylCoxeterSystem P b).length (wordProd P b (ω.drop (I.val + 1))) + 1 := by
    have h1 := (hω.drop I.val).eq
    have h2 := (hω.drop (I.val + 1)).eq
    rw [List.drop_eq_getElem_cons I.isLt, weylCoxeterSystem_wordProd, wordProd_cons,
      List.length_cons] at h1
    rw [weylCoxeterSystem_wordProd] at h2
    omega
  refine isPos_weylGroupToPerm_of_length_lt P b (wordProd P b (ω.drop (I.val + 1)))⁻¹
    (b.isPos_of_mem_support ω[I.val].property) ?_
  rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq, ncard_inversions_inv,
    ← ncard_inversions_ofIdx_mul, ← length_weylCoxeterSystem_eq, ← length_weylCoxeterSystem_eq]
  omega

/-- Disjoint decomposition of `leftInversionsFinset P b w` at position `I` of a reduced word `ω`
into `leftInversionsFinset P b v`, `{β}`, and `(leftInversionsFinset P b u).image (v * s_I)`. -/
theorem leftInversionsFinset_wordProd_split_of_isReduced [DecidableEq ι] {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length) :
    let v := wordProd P b (ω.take I.val)
    let u := wordProd P b (ω.drop (I.val + 1))
    let sI := RootPairing.weylGroup.ofIdx P (ω[I.val] : ι)
    let β := P.weylGroupToPerm v (ω[I.val] : ι)
    leftInversionsFinset P b (wordProd P b ω) =
        insert β (leftInversionsFinset P b v) ∪
          (leftInversionsFinset P b u).image (P.weylGroupToPerm (v * sI)) ∧
      β ∉ leftInversionsFinset P b v ∧
      Disjoint (insert β (leftInversionsFinset P b v))
        ((leftInversionsFinset P b u).image (P.weylGroupToPerm (v * sI))) := by
  dsimp only
  set v := wordProd P b (ω.take I.val)
  set u := wordProd P b (ω.drop (I.val + 1))
  set sI := RootPairing.weylGroup.ofIdx P (ω[I.val] : ι)
  set β := P.weylGroupToPerm v (ω[I.val] : ι)
  have hvs_prod : wordProd P b (ω.take (I.val + 1)) = v * sI := by
    rw [List.take_add_one, List.getElem?_eq_getElem I.isLt, Option.toList_some,
      wordProd_append, wordProd_cons, wordProd_nil, mul_one]
  have hw_eq : wordProd P b ω = (v * sI) * u := by
    rw [← hvs_prod, ← wordProd_append, List.take_append_drop]
  have hw_len : (weylCoxeterSystem P b).length ((v * sI) * u) =
      (weylCoxeterSystem P b).length (v * sI) + (weylCoxeterSystem P b).length u := by
    have h1 := hω.eq; have h2 := (hω.take (I.val + 1)).eq; have h3 := (hω.drop (I.val + 1)).eq
    rw [weylCoxeterSystem_wordProd, hw_eq] at h1
    rw [weylCoxeterSystem_wordProd, hvs_prod, List.length_take,
      Nat.min_eq_left (Nat.succ_le_of_lt I.isLt)] at h2
    rw [weylCoxeterSystem_wordProd, List.length_drop] at h3
    change (weylCoxeterSystem P b).length u = ω.length - (I.val + 1) at h3
    omega
  obtain ⟨hsplit, hdisj⟩ := leftInversionsFinset_mul_of_length_add P b hw_len
  have hvs_finset : leftInversionsFinset P b (v * sI) = insert β (leftInversionsFinset P b v) :=
    Finset.coe_injective (by
      simpa only [coe_leftInversionsFinset, Finset.coe_insert] using
        leftInversions_mul_ofIdx_of_isPos P b v ω[I.val].property
          (isPos_weylGroupToPerm_take_of_isReduced P b hω I))
  have hβ_notMem : β ∉ leftInversionsFinset P b v :=
    (mem_leftInversionsFinset_iff P b v β).not.mpr
      (weylGroupToPerm_notMem_leftInversions P b v (b.isPos_of_mem_support ω[I.val].property))
  rw [hw_eq, hsplit, hvs_finset]
  exact ⟨rfl, hβ_notMem, hvs_finset ▸ hdisj⟩

/-- Disjoint decomposition of `leftInversionsFinset P b w'` for a Bruhat cover `w' ⋖ w` obtained
by deleting position `I` of a reduced word `ω` for `w`. -/
theorem leftInversionsFinset_wordProd_eraseIdx_split_of_bruhatCovBy [DecidableEq ι]
    {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length)
    (hcov : (weylCoxeterSystem P b).BruhatCovBy
      (wordProd P b (ω.eraseIdx I.val)) (wordProd P b ω)) :
    let v := wordProd P b (ω.take I.val)
    let u := wordProd P b (ω.drop (I.val + 1))
    leftInversionsFinset P b (wordProd P b (ω.eraseIdx I.val)) =
        leftInversionsFinset P b v ∪ (leftInversionsFinset P b u).image (P.weylGroupToPerm v) ∧
      Disjoint (leftInversionsFinset P b v)
        ((leftInversionsFinset P b u).image (P.weylGroupToPerm v)) := by
  dsimp only
  have hprod : wordProd P b (ω.eraseIdx I.val) =
      wordProd P b (ω.take I.val) * wordProd P b (ω.drop (I.val + 1)) := by
    rw [← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd]
    exact (weylCoxeterSystem P b).wordProd_eraseIdx_eq_take_mul_drop ω I
  have hlen : (weylCoxeterSystem P b).length
      (wordProd P b (ω.take I.val) * wordProd P b (ω.drop (I.val + 1))) =
      (weylCoxeterSystem P b).length (wordProd P b (ω.take I.val)) +
        (weylCoxeterSystem P b).length (wordProd P b (ω.drop (I.val + 1))) := by
    rw [← hprod, ← weylCoxeterSystem_wordProd, ← weylCoxeterSystem_wordProd,
      ← weylCoxeterSystem_wordProd]
    exact (weylCoxeterSystem P b).length_wordProd_eraseIdx_eq_add hω I
      (by simpa only [weylCoxeterSystem_wordProd] using hcov)
  rw [hprod]
  exact leftInversionsFinset_mul_of_length_add P b hlen

end LeftInversions

/-! ### Weighted root sums and the Rabelo–San Martin difference formula -/

section RabeloSanMartin

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-- The weighted root sum `φ_m(w) = ∑_{δ ∈ Π_w} m(δ) • δ` over the left root inversion set of
`w`. -/
noncomputable def phiSum (m : ι → ℤ) (w : P.weylGroup) : M :=
  ∑ δ ∈ leftInversionsFinset P b w, m δ • P.root δ

theorem phiSum_def (m : ι → ℤ) (w : P.weylGroup) :
    phiSum P b m w = ∑ δ ∈ leftInversionsFinset P b w, m δ • P.root δ :=
  (rfl)

@[simp, grind =]
theorem phiSum_one (m : ι → ℤ) : phiSum P b m 1 = 0 := by
  simp [phiSum_def]

variable [P.IsCrystallographic]

/-- The weighted coroot-pairing sum `σ_m(α, u) = ∑_{δ ∈ Π_u} ⟨α^∨, δ⟩ · m(δ)`. -/
noncomputable def sigmaSum (m : ι → ℤ) (α : ι) (u : P.weylGroup) : ℤ :=
  ∑ δ ∈ leftInversionsFinset P b u, P.pairingIn ℤ δ α * m δ

theorem sigmaSum_def (m : ι → ℤ) (α : ι) (u : P.weylGroup) :
    sigmaSum P b m α u = ∑ δ ∈ leftInversionsFinset P b u, P.pairingIn ℤ δ α * m δ :=
  (rfl)

@[simp, grind =]
theorem sigmaSum_one (m : ι → ℤ) (α : ι) : sigmaSum P b m α 1 = 0 := by
  simp [sigmaSum_def]

variable [IsDomain R] [P.IsReduced]

/-- **Algebraic Rabelo–San Martin difference formula.** For any Weyl-invariant multiplicity
function `m : ι → ℤ`, any reduced word `ω` spelling `w`, and any position `I` whose deletion
spells a Bruhat cover `w' ⋖ w`, writing `v` and `u` for the prefix and suffix around `I` and
`β = v(α_I)`, one has `φ_m(w) - φ_m(w') = (m(β) - σ_m(α_I, u)) • β`. -/
theorem phiSum_sub_phiSum_eraseIdx_eq {m : ι → ℤ}
    (hm : ∀ (g : P.weylGroup) (i : ι), m (P.weylGroupToPerm g i) = m i)
    {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length)
    (hcov : (weylCoxeterSystem P b).BruhatCovBy
      (wordProd P b (ω.eraseIdx I.val)) (wordProd P b ω)) :
    phiSum P b m (wordProd P b ω) - phiSum P b m (wordProd P b (ω.eraseIdx I.val)) =
      (m (P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι)) -
        sigmaSum P b m (ω[I.val] : ι) (wordProd P b (ω.drop (I.val + 1)))) •
      P.root (P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι)) := by
  classical
  set v := wordProd P b (ω.take I.val)
  set u := wordProd P b (ω.drop (I.val + 1))
  set αI : ι := (ω[I.val] : ι)
  set sI := RootPairing.weylGroup.ofIdx P αI
  set β := P.weylGroupToPerm v αI
  obtain ⟨hw_split, hβ_notMem, hw_disj⟩ :=
    leftInversionsFinset_wordProd_split_of_isReduced P b hω I
  obtain ⟨hw'_split, hw'_disj⟩ :=
    leftInversionsFinset_wordProd_eraseIdx_split_of_bruhatCovBy P b hω I hcov
  have hphi_w : phiSum P b m (wordProd P b ω) =
      m β • P.root β + (∑ δ ∈ leftInversionsFinset P b v, m δ • P.root δ) +
        ∑ δ ∈ leftInversionsFinset P b u,
          m (P.weylGroupToPerm (v * sI) δ) • P.root (P.weylGroupToPerm (v * sI) δ) := by
    rw [phiSum_def, hw_split, Finset.sum_union hw_disj, Finset.sum_insert hβ_notMem,
      Finset.sum_image (fun x _ y _ hxy ↦ (P.weylGroupToPerm (v * sI)).injective hxy)]
  have hphi_w' : phiSum P b m (wordProd P b (ω.eraseIdx I.val)) =
      (∑ δ ∈ leftInversionsFinset P b v, m δ • P.root δ) +
        ∑ δ ∈ leftInversionsFinset P b u,
          m (P.weylGroupToPerm v δ) • P.root (P.weylGroupToPerm v δ) := by
    rw [phiSum_def, hw'_split, Finset.sum_union hw'_disj,
      Finset.sum_image (fun x _ y _ hxy ↦ (P.weylGroupToPerm v).injective hxy)]
  have hterm : ∀ δ : ι,
      m (P.weylGroupToPerm (v * sI) δ) • P.root (P.weylGroupToPerm (v * sI) δ) =
        m (P.weylGroupToPerm v δ) • P.root (P.weylGroupToPerm v δ) -
          (P.pairingIn ℤ δ αI * m δ) • P.root β := fun δ ↦ by
    rw [hm (v * sI) δ, hm v δ, ← P.weylGroup_apply_root (v * sI) δ, mul_smul,
      RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.reflection_apply_root' ℤ, smul_sub, smul_comm, P.weylGroup_apply_root v δ,
      P.weylGroup_apply_root v αI, smul_sub, ← mul_smul, mul_comm (m δ)]
  rw [hphi_w, hphi_w']
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← sigmaSum_def, sub_smul]
  abel

/-- Specialization of `TauCeti.phiSum_sub_phiSum_eraseIdx_eq` when the deleted simple root has
multiplicity `1`. -/
theorem phiSum_sub_phiSum_eraseIdx_eq_of_eq_one {m : ι → ℤ}
    (hm : ∀ (g : P.weylGroup) (i : ι), m (P.weylGroupToPerm g i) = m i)
    {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length)
    (hcov : (weylCoxeterSystem P b).BruhatCovBy
      (wordProd P b (ω.eraseIdx I.val)) (wordProd P b ω))
    (hmI : m (ω[I.val] : ι) = 1) :
    phiSum P b m (wordProd P b ω) - phiSum P b m (wordProd P b (ω.eraseIdx I.val)) =
      (1 - sigmaSum P b m (ω[I.val] : ι) (wordProd P b (ω.drop (I.val + 1)))) •
      P.root (P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι)) := by
  rw [phiSum_sub_phiSum_eraseIdx_eq P b hm hω I hcov, hm, hmI]

/-- Split-form specialization of `TauCeti.phiSum_sub_phiSum_eraseIdx_eq` for `m = fun _ ↦ 1`. -/
theorem phiSum_sub_phiSum_eraseIdx_eq_one {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length)
    (hcov : (weylCoxeterSystem P b).BruhatCovBy
      (wordProd P b (ω.eraseIdx I.val)) (wordProd P b ω)) :
    phiSum P b (fun _ ↦ 1) (wordProd P b ω) -
        phiSum P b (fun _ ↦ 1) (wordProd P b (ω.eraseIdx I.val)) =
      (1 - sigmaSum P b (fun _ ↦ 1) (ω[I.val] : ι) (wordProd P b (ω.drop (I.val + 1)))) •
      P.root (P.weylGroupToPerm (wordProd P b (ω.take I.val)) (ω[I.val] : ι)) :=
  phiSum_sub_phiSum_eraseIdx_eq_of_eq_one P b (fun _ _ ↦ rfl) hω I hcov rfl

/-- Reduced-word expansion of `sigmaSum` along the suffix `ω.drop (I.val + 1)`, indexed by the
positions `j : Fin ω.length` with `I < j`. -/
theorem sigmaSum_drop_eq_sum_filter_gt (m : ι → ℤ) {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length) :
    sigmaSum P b m (ω[I.val] : ι) (wordProd P b (ω.drop (I.val + 1))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin ω.length ↦ I < j),
        P.pairingIn ℤ
          (P.weylGroupToPerm
            (wordProd P b ((ω.drop (I.val + 1)).take (j.val - (I.val + 1))))
            (ω[j.val] : ι))
          (ω[I.val] : ι) *
        m (P.weylGroupToPerm
          (wordProd P b ((ω.drop (I.val + 1)).take (j.val - (I.val + 1))))
          (ω[j.val] : ι)) := by
  classical
  set τ := ω.drop (I.val + 1)
  have hτ : (weylCoxeterSystem P b).IsReduced τ := hω.drop (I.val + 1)
  rw [sigmaSum_def, leftInversionsFinset_wordProd_eq_image_of_isReduced P b hτ,
    Finset.sum_image (fun k₁ _ k₂ _ h ↦ injective_leftInversions_word_of_isReduced P b hτ h)]
  refine Finset.sum_nbij (fun k : Fin τ.length ↦ (⟨I.val + 1 + k.val, by
      have hk := k.isLt; simp only [τ, List.length_drop] at hk; omega⟩ : Fin ω.length))
    (fun k _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
    (fun j hj ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact ⟨⟨j.val - (I.val + 1), by simp only [τ, List.length_drop]; omega⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp only; omega)⟩
  · have hsub : I.val + 1 + k.val - (I.val + 1) = k.val := by omega
    have hget : (ω[I.val + 1 + k.val]'(by
        have hk := k.isLt; simp only [τ, List.length_drop] at hk; omega) : ι) = (τ[k.val] : ι) := by
      simp [τ, List.getElem_drop]
    simp only [hsub, hget]

/-- Weyl-invariant form of `TauCeti.sigmaSum_drop_eq_sum_filter_gt`, simplifying the multiplicity
factor at each position `j > I` to `m (ω[j.val] : ι)`. -/
theorem sigmaSum_drop_eq_sum_filter_gt_of_weylInvariant {m : ι → ℤ}
    (hm : ∀ (g : P.weylGroup) (i : ι), m (P.weylGroupToPerm g i) = m i)
    {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω) (I : Fin ω.length) :
    sigmaSum P b m (ω[I.val] : ι) (wordProd P b (ω.drop (I.val + 1))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin ω.length ↦ I < j),
        P.pairingIn ℤ
          (P.weylGroupToPerm
            (wordProd P b ((ω.drop (I.val + 1)).take (j.val - (I.val + 1))))
            (ω[j.val] : ι))
          (ω[I.val] : ι) *
        m (ω[j.val] : ι) := by
  rw [sigmaSum_drop_eq_sum_filter_gt P b m hω I]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hm]

end RabeloSanMartin

end TauCeti
