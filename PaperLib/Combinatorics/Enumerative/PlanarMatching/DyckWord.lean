module

public import PaperLib.Combinatorics.Enumerative.PlanarMatching.Nesting
public import TauCeti.Combinatorics.PlanarMatching.DyckWord

import TauCeti.Data.List.OfFn

/-!
# Reversal, Juxtaposition, First Return, and First-Arc Decomposition of Planar Matchings

This module develops the algebraic and combinatorial dictionary between `TauCeti.PlanarMatching`
and Mathlib's `DyckWord`:

* **Reversal involution**: `PaperLib.DyckStep.flip` exchanges `U` and `D`, and
  `PaperLib.DyckWord.reflect` reverses a Dyck word while flipping each step, reversing
  concatenation order (`PaperLib.DyckWord.reflect_add`) and commuting with `DyckWord.nest`
  (`PaperLib.DyckWord.reflect_nest`).
* **Homomorphism properties of `toDyckWord`**: the Dyck-word encoding sends the empty matching to
  `0`, commutes with `PlanarMatching.cast`, intertwines `PaperLib.PlanarMatching.nest` with
  `DyckWord.nest`, turns `PlanarMatching.append` into addition in `DyckWord`, and intertwines
  `PlanarMatching.reflect` with `PaperLib.DyckWord.reflect`. Injectivity of `toDyckWord` together
  with `AddCancelMonoid DyckWord` immediately yields left and right cancellation and associativity
  (up to `cast`) of `PlanarMatching.append`.
* **First return and nestedness**: for any planar matching `x` of `k + 2` boundary points, the
  first return index `x.toDyckWord.firstReturn` equals the partner `(x.1.val 0 : ℕ)` of `0`, and
  `x.toDyckWord.IsNested` holds if and only if `0` is matched with `Fin.last (k + 1)`.
* **Binary-tree equivalence and Catalan first-arc decomposition**: `equivTreesOfNumNodesEq`
  identifies `PlanarMatching (2 * n)` with rooted binary trees on `n` internal nodes, and
  `firstArcEquiv` decomposes `PlanarMatching (2 * (n + 1))` according to the partner `2 * i + 1` of
  `0` into the planar matchings strictly inside and strictly after the first arc.

## Main declarations

* `PaperLib.DyckStep.flip`: step-reversal involution (`U ↦ D`, `D ↦ U`).
* `PaperLib.DyckWord.reflect`: reversal involution on `DyckWord`, reversing `toList` and mapping
  `PaperLib.DyckStep.flip`.
* `PaperLib.DyckWord.reflect_add`, `PaperLib.DyckWord.reflect_nest`,
  `PaperLib.DyckWord.semilength_reflect`: anti-additivity, compatibility with `nest`, and
  semilength invariance of `PaperLib.DyckWord.reflect`.
* `PaperLib.PlanarMatching.toDyckWord_zero`, `PaperLib.PlanarMatching.toDyckWord_cast`,
  `PaperLib.PlanarMatching.toDyckWord_nest`, `PaperLib.PlanarMatching.toDyckWord_append`,
  `PaperLib.PlanarMatching.toDyckWord_reflect`: compatibility of `toDyckWord` with empty matchings,
  transport, outer arc wrapping, juxtaposition, and reflection.
* `PaperLib.PlanarMatching.append_left_cancel`, `PaperLib.PlanarMatching.append_right_cancel`,
  `PaperLib.PlanarMatching.cast_append_assoc`: cancellation and associativity of `append`.
* `PaperLib.PlanarMatching.firstReturn_toDyckWord`,
  `PaperLib.PlanarMatching.isNested_toDyckWord_iff`: partner of `0` as `firstReturn` and
  characterization of `IsNested`.
* `PaperLib.PlanarMatching.equivTreesOfNumNodesEq`: equivalence between `PlanarMatching (2 * n)`
  and `BinaryTree.treesOfNumNodesEq n`.
* `PaperLib.PlanarMatching.firstArcEquiv`,
  `PaperLib.PlanarMatching.val_zero_eq_two_mul_firstArcEquiv_fst`,
  `PaperLib.PlanarMatching.firstArcEquiv_symm_eq_cast_nest_append`: Catalan first-arc decomposition
  of `PlanarMatching (2 * (n + 1))`.

## References

* Célia Biane, Greg Hampikian, Sergey Kirgizov, Khaydar Nurligareev, *Endhered patterns in
  matchings and RNA*, arXiv:2404.18802 (2025) (source licensed under CC BY 4.0).
-/

public section

open DyckStep Finset

/-! ### Step reversal and Dyck-word reflection -/

namespace PaperLib.DyckStep

/-- `DyckStep` has two distinct constructors `U` and `D`. -/
scoped instance instNontrivial : Nontrivial DyckStep :=
  ⟨⟨U, D, by decide⟩⟩

/-- Step-reversal involution on `DyckStep`, exchanging `U` and `D`. -/
def flip : DyckStep → DyckStep
  | U => D
  | D => U

/-- Definitional characterization of `PaperLib.DyckStep.flip`. -/
theorem flip_def (s : DyckStep) : flip s = if s = U then D else U := by
  cases s <;> rfl

/-- Flipping an up step `U` produces a down step `D`. -/
@[simp, grind =]
theorem flip_U : flip U = D := (rfl)

/-- Flipping a down step `D` produces an up step `U`. -/
@[simp, grind =]
theorem flip_D : flip D = U := (rfl)

/-- Flipping a `DyckStep` twice returns the original step. -/
@[simp, grind =]
theorem flip_flip (s : DyckStep) : flip (flip s) = s := by
  cases s <;> rfl

/-- Step reversal on `DyckStep` is an involution. -/
theorem flip_involutive : Function.Involutive flip :=
  flip_flip

/-- A flipped step equals `U` if and only if the original step is `D`. -/
@[simp, grind =]
theorem flip_eq_U_iff {s : DyckStep} : flip s = U ↔ s = D := by
  cases s <;> simp

/-- A flipped step equals `D` if and only if the original step is `U`. -/
@[simp, grind =]
theorem flip_eq_D_iff {s : DyckStep} : flip s = D ↔ s = U := by
  cases s <;> simp

end PaperLib.DyckStep

section
open DyckWord

namespace PaperLib.DyckWord

/-- `DyckWord` is nontrivial, witnessed by the empty word `0` and `nest 0`. -/
scoped instance instNontrivial : Nontrivial DyckWord :=
  ⟨⟨0, nest 0, nest_ne_zero.symm⟩⟩

private theorem count_U_map_flip (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).count U = l.count D := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih]

private theorem count_D_map_flip (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).count D = l.count U := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih]

private def reflectAux (p : DyckWord) : DyckWord where
  toList := p.toList.reverse.map PaperLib.DyckStep.flip
  count_U_eq_count_D := by
    rw [count_U_map_flip, count_D_map_flip, List.count_reverse, List.count_reverse,
      p.count_U_eq_count_D]
  count_D_le_count_U i := by
    rw [← List.map_take, count_D_map_flip, count_U_map_flip, List.take_reverse,
      List.count_reverse, List.count_reverse]
    set k := p.toList.length - i
    have htot := p.count_U_eq_count_D
    rw [← List.take_append_drop k p.toList, List.count_append, List.count_append] at htot
    have hpre := p.count_D_le_count_U k
    omega

private theorem reflectAux_reflectAux (p : DyckWord) :
    reflectAux (reflectAux p) = p := by
  ext1
  change ((p.toList.reverse.map PaperLib.DyckStep.flip).reverse.map PaperLib.DyckStep.flip) =
    p.toList
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : PaperLib.DyckStep.flip ∘ PaperLib.DyckStep.flip = _root_.id :=
    funext PaperLib.DyckStep.flip_flip
  rw [hcomp, List.map_id]

/-- Reversal equivalence on `DyckWord`, reversing the underlying list of steps and exchanging `U`
and `D` via `PaperLib.DyckStep.flip`. -/
def reflect : DyckWord ≃ DyckWord where
  toFun := reflectAux
  invFun := reflectAux
  left_inv := reflectAux_reflectAux
  right_inv := reflectAux_reflectAux

/-- The underlying step list of `PaperLib.DyckWord.reflect p` is
`p.toList.reverse.map PaperLib.DyckStep.flip`. -/
@[simp, grind =]
theorem toList_reflect (p : DyckWord) :
    (reflect p).toList = p.toList.reverse.map PaperLib.DyckStep.flip := (rfl)

/-- `PaperLib.DyckWord.reflect` is equal to its own inverse equivalence. -/
@[simp]
theorem reflect_symm : reflect.symm = reflect := (rfl)

/-- Reflecting a Dyck word twice recovers the original word. -/
@[simp, grind =]
theorem reflect_reflect (p : DyckWord) : reflect (reflect p) = p :=
  reflectAux_reflectAux p

/-- Reflecting the empty Dyck word `0` returns `0`. -/
@[simp, grind =]
theorem reflect_zero : reflect 0 = 0 := by
  rw [← DyckWord.toList_eq_nil, toList_reflect, DyckWord.toList_eq_nil.mpr rfl]
  rfl

/-- Reflecting a concatenation of Dyck words reverses the order of the two summands. -/
@[simp, grind =]
theorem reflect_add (p q : DyckWord) : reflect (p + q) = reflect q + reflect p := by
  have hadd (a b : DyckWord) : (a + b).toList = a.toList ++ b.toList := rfl
  ext1
  rw [toList_reflect, hadd, hadd, toList_reflect, toList_reflect, List.reverse_append,
    List.map_append]

/-- Reflecting a nested Dyck word `(p)` yields the nested reflection `(reflect p)`. -/
@[simp, grind =]
theorem reflect_nest (p : DyckWord) : reflect p.nest = (reflect p).nest := by
  have hnest (a : DyckWord) : a.nest.toList = [U] ++ a.toList ++ [D] := rfl
  ext1
  rw [toList_reflect, hnest, hnest, toList_reflect]
  simp

/-- Reversal preserves the semilength of a Dyck word. -/
@[simp, grind =]
theorem semilength_reflect (p : DyckWord) : (reflect p).semilength = p.semilength := by
  have h₁ := (reflect p).two_mul_semilength_eq_length
  have h₂ := p.two_mul_semilength_eq_length
  rw [toList_reflect, List.length_map, List.length_reverse] at h₁
  omega

/-- A Dyck word `p` is nested if and only if its first return occurs at the final position
`p.toList.length - 1`, equivalently `p.firstReturn + 1 = p.toList.length`. -/
theorem isNested_iff_firstReturn_add_one_eq_length {p : DyckWord} :
    p.IsNested ↔ p.firstReturn + 1 = p.toList.length := by
  by_cases hp : p = 0
  · subst hp
    have hnil : (0 : DyckWord).toList = [] := toList_eq_nil.mpr rfl
    simp [IsNested, hnil]
  · constructor
    · rintro ⟨_, hpos⟩
      have hlt := firstReturn_lt_length hp
      by_contra hne
      have hstrict : p.firstReturn + 1 < p.toList.length := by omega
      exact (hpos (Nat.succ_pos _) hstrict).ne (count_take_firstReturn_add_one hp).symm
    · intro hlen
      refine ⟨hp, fun i hi0 hilt ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
      exact count_D_lt_count_U_of_lt_firstReturn (by omega)

end PaperLib.DyckWord
end

/-! ### Homomorphism properties, first return, and first-arc decomposition of planar matchings -/

namespace PaperLib.PlanarMatching

open TauCeti
open TauCeti.PlanarMatching

private theorem dyckStep_eq_iff_eq_U {s₁ s₂ : DyckStep} :
    s₁ = s₂ ↔ (s₁ = U ↔ s₂ = U) := by
  cases s₁ <;> cases s₂ <;> simp

/-- The unique planar matching on `0` boundary points has Dyck word `0`. -/
@[scoped simp, scoped grind =]
theorem toDyckWord_zero (x : PlanarMatching 0) : x.toDyckWord = 0 := by
  rw [← DyckWord.toList_eq_nil, toList_toDyckWord, List.ofFn_zero]

/-- Transporting a planar matching along an equality of boundary sizes preserves its Dyck word. -/
@[scoped simp, scoped grind =]
theorem toDyckWord_cast {k l : ℕ} (h : k = l) (x : PlanarMatching k) :
    (cast h x).toDyckWord = x.toDyckWord := by
  subst h
  rw [cast_refl, Equiv.refl_apply]

/-- Wrapping a planar matching in an outer arc wraps its Dyck word via `DyckWord.nest`. -/
@[simp, grind =]
theorem toDyckWord_nest {k : ℕ} (x : PlanarMatching k) :
    (nest x).toDyckWord = x.toDyckWord.nest := by
  have hnest (p : DyckWord) : p.nest.toList = [U] ++ p.toList ++ [D] := rfl
  rw [DyckWord.ext_iff, toList_toDyckWord, hnest, toList_toDyckWord, List.ofFn_succ,
    List.ofFn_succ', List.concat_eq_append]
  have h0 : (nest x).dyckStep 0 = U := by
    rw [dyckStep_eq_U_iff, nest_val_zero]
    exact Fin.last_pos
  have hlast : (nest x).dyckStep (Fin.last k).succ = D := by
    change (nest x).dyckStep (Fin.last (k + 1)) = D
    rw [dyckStep_eq_D_iff, nest_val_last]
    exact Fin.last_pos
  have hmid : (fun i : Fin k ↦ (nest x).dyckStep i.castSucc.succ) = x.dyckStep :=
    funext fun a ↦ by
      rw [dyckStep_eq_iff_eq_U, dyckStep_eq_U_iff, dyckStep_eq_U_iff, nest_val_succ_castSucc,
        Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
  rw [h0, hlast, hmid]
  rfl

/-- On the left block of `x.append y`, the Dyck step agrees with that of `x`. -/
@[scoped simp, scoped grind =]
theorem dyckStep_append_castAdd {k l : ℕ} (x : PlanarMatching k) (y : PlanarMatching l)
    (i : Fin k) :
    (x.append y).dyckStep (Fin.castAdd l i) = x.dyckStep i := by
  rw [dyckStep_eq_iff_eq_U, dyckStep_eq_U_iff, dyckStep_eq_U_iff, append_val_castAdd]
  simp only [Fin.lt_def, Fin.val_castAdd]

/-- On the right block of `x.append y`, the Dyck step agrees with that of `y`. -/
@[scoped simp, scoped grind =]
theorem dyckStep_append_natAdd {k l : ℕ} (x : PlanarMatching k) (y : PlanarMatching l)
    (j : Fin l) :
    (x.append y).dyckStep (Fin.natAdd k j) = y.dyckStep j := by
  rw [dyckStep_eq_iff_eq_U, dyckStep_eq_U_iff, dyckStep_eq_U_iff, append_val_natAdd,
    Fin.natAdd_lt_natAdd_iff]

/-- Juxtaposing two planar matchings concatenates (adds) their Dyck words. -/
@[scoped simp, scoped grind =]
theorem toDyckWord_append {k l : ℕ} (x : PlanarMatching k) (y : PlanarMatching l) :
    (x.append y).toDyckWord = x.toDyckWord + y.toDyckWord := by
  have hadd (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl
  ext1
  rw [toList_toDyckWord, hadd, toList_toDyckWord, toList_toDyckWord, List.ofFn_add]
  congr 1
  · exact congrArg List.ofFn (funext fun i ↦ dyckStep_append_castAdd x y i)
  · exact congrArg List.ofFn (funext fun j ↦ dyckStep_append_natAdd x y j)

/-- Reflecting a planar matching reverses the orientation of the arc at `a`, flipping its Dyck
step at `Fin.rev a`. -/
@[scoped simp, scoped grind =]
theorem dyckStep_reflect {k : ℕ} (x : PlanarMatching k) (a : Fin k) :
    (reflect k x).dyckStep (Fin.rev a) = PaperLib.DyckStep.flip (x.dyckStep a) := by
  rw [dyckStep_eq_iff_eq_U, dyckStep_eq_U_iff, PaperLib.DyckStep.flip_eq_U_iff, dyckStep_eq_D_iff,
    reflect_apply_val_apply, Fin.rev_lt_rev]

/-- Reflecting a planar matching reflects its Dyck word via `PaperLib.DyckWord.reflect`. -/
@[scoped simp, scoped grind =]
theorem toDyckWord_reflect {k : ℕ} (x : PlanarMatching k) :
    (reflect k x).toDyckWord = PaperLib.DyckWord.reflect x.toDyckWord := by
  ext1
  rw [toList_toDyckWord, PaperLib.DyckWord.toList_reflect, toList_toDyckWord]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_reverse]
  have hi : i < k := by simpa only [List.length_ofFn] using hi₁
  have hidx : (⟨i, by simpa only [List.length_ofFn] using hi₁⟩ : Fin k) =
      Fin.rev (Fin.rev ⟨i, hi⟩) := by
    rw [Fin.rev_rev]
  rw [hidx, dyckStep_reflect, List.getElem_ofFn]
  congr 2
  ext
  simp only [Fin.val_rev, List.length_ofFn]
  omega

/-- Left cancellation for juxtaposition of planar matchings. -/
theorem append_left_cancel {k l : ℕ} {x : PlanarMatching k} {y z : PlanarMatching l}
    (h : x.append y = x.append z) : y = z := by
  apply toDyckWord_injective
  have h' := congrArg toDyckWord h
  rw [toDyckWord_append, toDyckWord_append] at h'
  exact add_left_cancel h'

/-- Right cancellation for juxtaposition of planar matchings. -/
theorem append_right_cancel {k l : ℕ} {x y : PlanarMatching k} {z : PlanarMatching l}
    (h : x.append z = y.append z) : x = y := by
  apply toDyckWord_injective
  have h' := congrArg toDyckWord h
  rw [toDyckWord_append, toDyckWord_append] at h'
  exact add_right_cancel h'

/-- Juxtaposition of planar matchings is associative up to `PlanarMatching.cast` along
`Nat.add_assoc`. -/
theorem cast_append_assoc {k l m : ℕ} (x : PlanarMatching k) (y : PlanarMatching l)
    (z : PlanarMatching m) :
    cast (Nat.add_assoc k l m) ((x.append y).append z) = x.append (y.append z) := by
  apply toDyckWord_injective
  rw [toDyckWord_cast, toDyckWord_append, toDyckWord_append, toDyckWord_append,
    toDyckWord_append, add_assoc]

/-- **First return of a planar matching.** For any planar matching `x` of `k + 2` boundary points,
the first return index `x.toDyckWord.firstReturn` of its Dyck word equals the partner
`(x.1.val 0 : ℕ)` of the initial boundary point `0`. -/
theorem firstReturn_toDyckWord {k : ℕ} (x : PlanarMatching (k + 2)) :
    x.toDyckWord.firstReturn = (x.val.val 0 : ℕ) := by
  have hp : x.toDyckWord ≠ 0 := by
    intro h0
    have hlen := congrArg List.length (DyckWord.toList_eq_nil.mpr h0)
    rw [toList_toDyckWord, List.length_ofFn, List.length_nil] at hlen
    omega
  have ha0 : (0 : Fin (k + 2)) < x.val.val 0 :=
    (Fin.zero_le _).lt_of_ne (x.val.apply_ne 0).symm
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hstrict := DyckWord.count_D_lt_count_U_of_lt_firstReturn hlt
    rw [toList_toDyckWord, List.count_take_ofFn, List.count_take_ofFn] at hstrict
    refine hstrict.ne ?_
    refine card_nbij' x.val.val x.val.val (fun a ha ↦ ?_) (fun a ha ↦ ?_)
      (fun a _ ↦ x.val.apply_apply a) (fun a _ ↦ x.val.apply_apply a)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, dyckStep_eq_D_iff,
        dyckStep_eq_U_iff, x.val.apply_apply] at ha ⊢
      exact ⟨lt_trans (Fin.lt_def.mp ha.2) ha.1, ha.2⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, dyckStep_eq_U_iff,
        dyckStep_eq_D_iff, x.val.apply_apply] at ha ⊢
      refine ⟨?_, ha.2⟩
      rcases eq_or_lt_of_le (Fin.zero_le a) with rfl | h0a
      · omega
      · have hale : a ≤ x.val.val 0 := Fin.le_def.mpr (by omega)
        rcases eq_or_lt_of_le hale with hax | hax
        · exfalso
          have hcontra : a < (0 : Fin (k + 2)) := by
            simpa only [hax, x.val.apply_apply] using ha.2
          exact (Fin.not_lt_zero a) hcontra
        · have hmem := x.val_apply_mem_Ioo h0a hax
          have hupper : (x.val.val a : ℕ) < (x.val.val 0 : ℕ) := Fin.lt_def.mp hmem.2
          omega
  · by_contra! hlt
    set j := x.toDyckWord.firstReturn
    have heq := DyckWord.count_take_firstReturn_add_one hp
    rw [toList_toDyckWord, List.count_take_ofFn, List.count_take_ofFn] at heq
    set SD : Finset (Fin (k + 2)) := {a : Fin (k + 2) | (a : ℕ) < j + 1 ∧ x.dyckStep a = D}
    set SU : Finset (Fin (k + 2)) := {a : Fin (k + 2) | (a : ℕ) < j + 1 ∧ x.dyckStep a = U}
    have h0mem : (0 : Fin (k + 2)) ∈ SU := by
      simp only [SU, mem_filter, mem_univ, true_and, Fin.val_zero, dyckStep_eq_U_iff]
      exact ⟨Nat.succ_pos j, ha0⟩
    have hsub : SD.image x.val.val ⊆ SU.erase 0 := by
      intro b hb
      rcases mem_image.mp hb with ⟨a, ha, rfl⟩
      simp only [SD, mem_filter, mem_univ, true_and, dyckStep_eq_D_iff] at ha
      refine mem_erase.mpr ⟨?_, ?_⟩
      · intro h0
        have ha_eq : a = x.val.val 0 := by
          rw [← h0, x.val.apply_apply]
        have _hlt' : (x.val.val 0 : ℕ) < j + 1 := ha_eq ▸ ha.1
        omega
      · simp only [SU, mem_filter, mem_univ, true_and, dyckStep_eq_U_iff, x.val.apply_apply]
        exact ⟨lt_trans (Fin.lt_def.mp ha.2) ha.1, ha.2⟩
    have hcard_lt : #SD < #SU := by
      calc
        #SD = #(SD.image x.val.val) := (card_image_of_injective SD x.val.val.injective).symm
        _ ≤ #(SU.erase 0) := card_le_card hsub
        _ < #SU := card_erase_lt_of_mem h0mem
    exact hcard_lt.ne heq.symm

/-- The Dyck word of a planar matching `x` on `k + 2` points is nested (`DyckWord.IsNested`) if
and only if `0` is matched with the last boundary point `Fin.last (k + 1)`. -/
theorem isNested_toDyckWord_iff {k : ℕ} (x : PlanarMatching (k + 2)) :
    x.toDyckWord.IsNested ↔ x.val.val 0 = Fin.last (k + 1) := by
  rw [PaperLib.DyckWord.isNested_iff_firstReturn_add_one_eq_length, firstReturn_toDyckWord,
    toList_toDyckWord, List.length_ofFn, Fin.ext_iff, Fin.val_last]
  omega

/-- Equivalence between planar matchings of `2 * n` boundary points and rooted binary trees with
`n` internal nodes (`BinaryTree.treesOfNumNodesEq n`). -/
def equivTreesOfNumNodesEq (n : ℕ) :
    PlanarMatching (2 * n) ≃ BinaryTree.treesOfNumNodesEq n :=
  (dyckWordEquiv n).trans (DyckWord.equivTreesOfNumNodesEq n)

/-- Definitional factorization of `equivTreesOfNumNodesEq` through `dyckWordEquiv` and
`DyckWord.equivTreesOfNumNodesEq`. -/
theorem equivTreesOfNumNodesEq_def (n : ℕ) :
    equivTreesOfNumNodesEq n = (dyckWordEquiv n).trans (DyckWord.equivTreesOfNumNodesEq n) :=
  (rfl)

/-- Forward evaluation of `equivTreesOfNumNodesEq` factors through `dyckWordEquiv` and
`DyckWord.equivTreesOfNumNodesEq`. -/
@[simp, grind =]
theorem equivTreesOfNumNodesEq_apply (n : ℕ) (x : PlanarMatching (2 * n)) :
    equivTreesOfNumNodesEq n x = DyckWord.equivTreesOfNumNodesEq n (dyckWordEquiv n x) :=
  (rfl)

/-- Inverse evaluation of `equivTreesOfNumNodesEq` factors through
`(DyckWord.equivTreesOfNumNodesEq n).symm` and `(dyckWordEquiv n).symm`. -/
@[simp, grind =]
theorem equivTreesOfNumNodesEq_symm_apply (n : ℕ) (t : BinaryTree.treesOfNumNodesEq n) :
    (equivTreesOfNumNodesEq n).symm t =
      (dyckWordEquiv n).symm ((DyckWord.equivTreesOfNumNodesEq n).symm t) :=
  (rfl)

private theorem toDyckWord_ne_zero_of_succ {n : ℕ} (x : PlanarMatching (2 * (n + 1))) :
    x.toDyckWord ≠ 0 := by
  intro h0
  have hsemi := x.semilength_toDyckWord
  rw [h0, DyckWord.semilength_zero] at hsemi
  omega

private theorem firstArcSigma_ext {n : ℕ}
    {s₁ s₂ : Σ i : Fin (n + 1), PlanarMatching (2 * i) × PlanarMatching (2 * (n - i))}
    (hi : s₁.1 = s₂.1)
    (hy : s₁.2.1.toDyckWord = s₂.2.1.toDyckWord)
    (hz : s₁.2.2.toDyckWord = s₂.2.2.toDyckWord) : s₁ = s₂ := by
  rcases s₁ with ⟨i₁, y₁, z₁⟩
  rcases s₂ with ⟨i₂, y₂, z₂⟩
  dsimp only at hi hy hz
  subst hi
  exact congrArg (Sigma.mk i₁) (Prod.ext (toDyckWord_injective hy) (toDyckWord_injective hz))

/-- **Catalan first-arc decomposition.** Every planar matching `x` of `2 * (n + 1)` points
decomposes uniquely according to the semilength `i : Fin (n + 1)` enclosed by the arc opening at
`0` into a planar matching of `2 * i` points strictly inside that arc (`insidePart`) and a planar
matching of `2 * (n - i)` points strictly after that arc (`outsidePart`). -/
def firstArcEquiv (n : ℕ) :
    PlanarMatching (2 * (n + 1)) ≃
      Σ i : Fin (n + 1), PlanarMatching (2 * i) × PlanarMatching (2 * (n - i)) where
  toFun x :=
    let hx := toDyckWord_ne_zero_of_succ x
    let hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hx
    let hsemi := x.semilength_toDyckWord
    let i : Fin (n + 1) := ⟨x.toDyckWord.insidePart.semilength, by omega⟩
    ⟨i,
      (dyckWordEquiv i).symm ⟨x.toDyckWord.insidePart, rfl⟩,
      (dyckWordEquiv (n - i)).symm ⟨x.toDyckWord.outsidePart, by
        change x.toDyckWord.outsidePart.semilength = n - x.toDyckWord.insidePart.semilength
        omega⟩⟩
  invFun s :=
    (dyckWordEquiv (n + 1)).symm
      ⟨s.2.1.toDyckWord.nest + s.2.2.toDyckWord, by
        have hy := s.2.1.semilength_toDyckWord
        have hz := s.2.2.semilength_toDyckWord
        have _hi := s.1.isLt
        rw [DyckWord.semilength_add, DyckWord.semilength_nest, hy, hz]
        omega⟩
  left_inv x := by
    apply toDyckWord_injective
    rw [toDyckWord_dyckWordEquiv_symm_apply]
    dsimp only
    rw [toDyckWord_dyckWordEquiv_symm_apply, toDyckWord_dyckWordEquiv_symm_apply]
    dsimp only
    exact DyckWord.nest_insidePart_add_outsidePart (toDyckWord_ne_zero_of_succ x)
  right_inv s := by
    refine firstArcSigma_ext ?_ ?_ ?_
    · ext
      dsimp only
      rw [toDyckWord_dyckWordEquiv_symm_apply]
      dsimp only
      rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
        s.2.1.semilength_toDyckWord]
    · dsimp only
      rw [toDyckWord_dyckWordEquiv_symm_apply]
      dsimp only
      rw [toDyckWord_dyckWordEquiv_symm_apply]
      dsimp only
      rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
    · dsimp only
      rw [toDyckWord_dyckWordEquiv_symm_apply]
      dsimp only
      rw [toDyckWord_dyckWordEquiv_symm_apply]
      dsimp only
      rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]

/-- The index `(firstArcEquiv n x).1` is the semilength of `x.toDyckWord.insidePart`. -/
theorem coe_firstArcEquiv_fst (n : ℕ) (x : PlanarMatching (2 * (n + 1))) :
    ((firstArcEquiv n x).1 : ℕ) = x.toDyckWord.insidePart.semilength :=
  (rfl)

/-- Under `firstArcEquiv`, the partner of `0` in `x` is `2 * i + 1`, where
`i = (firstArcEquiv n x).1` is the number of arcs enclosed by `{0, x 0}`. -/
theorem val_zero_eq_two_mul_firstArcEquiv_fst (n : ℕ) (x : PlanarMatching (2 * (n + 1))) :
    (x.val.val 0 : ℕ) = 2 * ((firstArcEquiv n x).1 : ℕ) + 1 := by
  have hx := toDyckWord_ne_zero_of_succ x
  rw [← firstReturn_toDyckWord x, ← DyckWord.nest_insidePart_add_outsidePart hx,
    DyckWord.firstReturn_add, ite_eq_right DyckWord.nest_ne_zero, DyckWord.firstReturn_nest,
    ← DyckWord.two_mul_semilength_eq_length, coe_firstArcEquiv_fst]

/-- The Dyck word of the inside planar matching under `firstArcEquiv` is `x.toDyckWord.insidePart`.
-/
@[simp]
theorem toDyckWord_firstArcEquiv_snd_fst (n : ℕ) (x : PlanarMatching (2 * (n + 1))) :
    (firstArcEquiv n x).2.1.toDyckWord = x.toDyckWord.insidePart :=
  toDyckWord_dyckWordEquiv_symm_apply _ _

/-- The Dyck word of the outside planar matching under `firstArcEquiv` is
`x.toDyckWord.outsidePart`. -/
@[simp]
theorem toDyckWord_firstArcEquiv_snd_snd (n : ℕ) (x : PlanarMatching (2 * (n + 1))) :
    (firstArcEquiv n x).2.2.toDyckWord = x.toDyckWord.outsidePart :=
  toDyckWord_dyckWordEquiv_symm_apply _ _

/-- Reconstructing a planar matching via `(firstArcEquiv n).symm ⟨i, y, z⟩` produces the Dyck word
`y.toDyckWord.nest + z.toDyckWord`. -/
@[simp]
theorem toDyckWord_firstArcEquiv_symm (n : ℕ) (i : Fin (n + 1))
    (y : PlanarMatching (2 * i)) (z : PlanarMatching (2 * (n - i))) :
    ((firstArcEquiv n).symm ⟨i, y, z⟩).toDyckWord = y.toDyckWord.nest + z.toDyckWord :=
  toDyckWord_dyckWordEquiv_symm_apply _ _

/-- Reconstructing a planar matching via `(firstArcEquiv n).symm ⟨i, y, z⟩` wraps `y` in an outer
arc via `nest` and appends `z` up to canonical boundary-size transport. -/
theorem firstArcEquiv_symm_eq_cast_nest_append (n : ℕ) (i : Fin (n + 1))
    (y : PlanarMatching (2 * i)) (z : PlanarMatching (2 * (n - i))) :
    (firstArcEquiv n).symm ⟨i, y, z⟩ = PlanarMatching.cast (by omega) ((nest y).append z) := by
  apply toDyckWord_injective
  rw [toDyckWord_firstArcEquiv_symm, toDyckWord_cast, toDyckWord_append, toDyckWord_nest]

/-! ### Non-vacuity and separation witnesses -/

/-- For every `n`, `PlanarMatching (2 * (n + 2))` has at least two distinct planar matchings. -/
scoped instance instNontrivialPlanarMatchingTwoMulAddTwo (n : ℕ) :
    Nontrivial (PlanarMatching (2 * (n + 2))) := by
  let y₀ : PlanarMatching (2 * (0 : Fin (n + 2))) := PlanarMatching.cast (by simp) (nested 0)
  let z₀ : PlanarMatching (2 * ((n + 1) - (0 : Fin (n + 2)))) :=
    cast (by simp only [Fin.val_zero, Nat.sub_zero]; omega) (nested (n + 1))
  let y₁ : PlanarMatching (2 * (Fin.last (n + 1) : ℕ)) :=
    cast (by simp only [Fin.val_last]; omega) (nested (n + 1))
  let z₁ : PlanarMatching (2 * ((n + 1) - (Fin.last (n + 1) : ℕ))) :=
    PlanarMatching.cast (by simp) (nested 0)
  refine ⟨⟨(firstArcEquiv (n + 1)).symm ⟨0, y₀, z₀⟩,
    (firstArcEquiv (n + 1)).symm ⟨Fin.last (n + 1), y₁, z₁⟩, fun h ↦ ?_⟩⟩
  have hsigma := (firstArcEquiv (n + 1)).symm.injective h
  have hidx : ((0 : Fin (n + 2)) : ℕ) = (Fin.last (n + 1) : ℕ) :=
    congrArg (fun s ↦ (s.1 : ℕ)) hsigma
  simp only [Fin.val_zero, Fin.val_last] at hidx
  omega

/-- `PlanarMatching 6` is nontrivial (`catalan 3 = 5` matchings). -/
scoped instance instNontrivialPlanarMatchingSix : Nontrivial (PlanarMatching 6) :=
  inferInstanceAs (Nontrivial (PlanarMatching (2 * (1 + 2))))

/-- Positive reflection witness on `PlanarMatching 6`: the fully nested matching `U U U D D D` is
fixed by both `PlanarMatching.reflect 6` and `PaperLib.DyckWord.reflect`. -/
theorem exists_reflect_eq_self_six :
    ∃ x : PlanarMatching 6,
      reflect 6 x = x ∧ PaperLib.DyckWord.reflect x.toDyckWord = x.toDyckWord := by
  refine ⟨cast (by decide) (nested 3), ?_⟩
  have hword :
      PaperLib.DyckWord.reflect (cast (by decide) (nested 3) : PlanarMatching 6).toDyckWord =
        (cast (by decide) (nested 3) : PlanarMatching 6).toDyckWord := by
    ext1
    rw [PaperLib.DyckWord.toList_reflect, toDyckWord_cast, toList_toDyckWord_nested]
    decide
  exact ⟨toDyckWord_injective (by rw [toDyckWord_reflect, hword]), hword⟩

/-- Asymmetric separation witness on `PlanarMatching 6`: juxtaposing `nested 2` and `nested 1`
gives a planar matching `x` (`U U D D U D`) with `reflect 6 x ≠ x` and
`PaperLib.DyckWord.reflect x.toDyckWord ≠ x.toDyckWord` (`U D U U D D`). -/
theorem exists_reflect_ne_self_six :
    ∃ x : PlanarMatching 6,
      reflect 6 x ≠ x ∧ PaperLib.DyckWord.reflect x.toDyckWord ≠ x.toDyckWord := by
  let x : PlanarMatching 6 := cast (by decide) ((nested 2).append (nested 1))
  have hword : PaperLib.DyckWord.reflect x.toDyckWord ≠ x.toDyckWord := by
    intro h
    have hlist := congrArg DyckWord.toList h
    have hxlist : x.toDyckWord.toList = [U, U, D, D, U, D] := by
      have hadd (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl
      rw [toDyckWord_cast, toDyckWord_append, hadd, toList_toDyckWord_nested,
        toList_toDyckWord_nested]
      rfl
    rw [PaperLib.DyckWord.toList_reflect, hxlist] at hlist
    exact absurd hlist (by decide)
  exact ⟨x, fun hx ↦ hword (by rw [← toDyckWord_reflect, hx]), hword⟩

/-- Positive witness for `IsNested` on `PlanarMatching 6`: `nested 3` has nested Dyck word. -/
theorem exists_isNested_toDyckWord_six :
    ∃ x : PlanarMatching 6, x.toDyckWord.IsNested := by
  refine ⟨cast (by decide) (nested 3), ?_⟩
  rw [isNested_toDyckWord_iff]
  have h := cast_apply_val_apply (by decide : 3 + 3 = 6) (nested 3) 0
  rw [nested_val] at h
  exact h

/-- Negative witness for `IsNested` on `PlanarMatching 6`: `(nested 2).append (nested 1)` does not
have a nested Dyck word. -/
theorem exists_not_isNested_toDyckWord_six :
    ∃ x : PlanarMatching 6, ¬ x.toDyckWord.IsNested := by
  refine ⟨cast (by decide) ((nested 2).append (nested 1)), ?_⟩
  rw [isNested_toDyckWord_iff]
  have h := cast_apply_val_apply (by decide : (2 + 2) + (1 + 1) = 6)
    ((nested 2).append (nested 1)) (Fin.castAdd 2 (0 : Fin 4))
  rw [append_val_castAdd, nested_val] at h
  have h0 : Fin.cast (by decide : (2 + 2) + (1 + 1) = 6) (Fin.castAdd 2 (0 : Fin 4)) = 0 := rfl
  rw [h0] at h
  rw [h]
  decide

end PaperLib.PlanarMatching

end
