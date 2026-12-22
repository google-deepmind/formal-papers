module

public import PaperLib.Combinatorics.Enumerative.PlanarMatching.DyckWord
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Finset.Sort
import TauCeti.Data.List.OfFn

/-!
# Labeled Dyck Words and Non-Interlaced Parentheses Arrangements

This module formalizes valid labeled Dyck words (non-interlaced labeled parentheses arrangements)
over an arbitrary label type `α`, their partner-position geometry and nesting dichotomy, their
unlabeled Dyck-word projection, and their bijective decomposition and factorial-Catalan enumeration
over finite label sets:

1. **Axiomatic carrier and partner positions**: `LabeledDyckWord α` packages a duplicate-free,
   exhaustive word over `DyckStep × α` in which every opening step `(DyckStep.U, a)` strictly
   precedes its matching closing step `(DyckStep.D, a)` and no two labeled pairs interlace. Every
   label `a : α` has unique opening and closing indices `openPos w a < closePos w a` whose images
   injectively partition `Fin w.toList.length`, forcing `α` to be finite (`LabeledDyckWord.finite`)
   with `w.toList.length = 2 * Fintype.card α` and every label occurring twice in `w.labelList`.
2. **Adjacent pairs, endpoints, and nesting dichotomy**: an opening step immediately followed by a
   closing step must carry the same label (`LabeledDyckWord.eq_of_adjacent_U_D`), nonempty label
   sets force the first step to be `DyckStep.U` and the last step to be `DyckStep.D`, and any two
   distinct labels are either strictly nested inside `a` or strictly outside the closed span of `a`
   (`LabeledDyckWord.nesting_dichotomy`).
3. **Planar-matching bridge, Dyck--label decomposition, and enumeration**: pairing `openPos w a`
   with `closePos w a` defines a canonical noncrossing matching `LabeledDyckWord.toPlanarMatching`
   whose step word gives the unlabeled projection `LabeledDyckWord.toDyckWord`. Over `[Fintype α]`,
   recording `w.toDyckWord` together with the bijection ordering labels by opening position yields
   the product equivalence `LabeledDyckWord.equivDyckWordProdEquiv` with
   `{ d : DyckWord // d.semilength = Fintype.card α } × (Fin (Fintype.card α) ≃ α)`, establishing
   `Fintype.card (LabeledDyckWord α) = (Fintype.card α).factorial * catalan (Fintype.card α)`
   together with small-size evaluations for `n ∈ {0, 1, 2, 3}` and explicit separation on `Fin 2`.

## Main declarations

- `LabeledDyckWord`: valid labeled Dyck words over `α`, with fields `toList`, `nodup`,
  `mem_toList`, `open_before_close`, and `not_interlaced`.
- `LabeledDyckWord.instDecidableEq`: decidable equality on `LabeledDyckWord α` for
  `[DecidableEq α]`.
- `LabeledDyckWord.openPos`, `LabeledDyckWord.closePos`, `LabeledDyckWord.getElem_openPos`,
  `LabeledDyckWord.getElem_closePos`, `LabeledDyckWord.eq_openPos_iff`,
  `LabeledDyckWord.eq_closePos_iff`, `LabeledDyckWord.openPos_lt_closePos`,
  `LabeledDyckWord.openPos_injective`, `LabeledDyckWord.closePos_injective`,
  `LabeledDyckWord.openPos_ne_closePos`, `LabeledDyckWord.eq_openPos_or_eq_closePos`,
  `LabeledDyckWord.finite`: unique opening and closing partner positions and finiteness of `α`.
- `LabeledDyckWord.length_toList`, `LabeledDyckWord.labelList`, `LabeledDyckWord.length_labelList`,
  `LabeledDyckWord.count_labelList`, `LabeledDyckWord.getElem_labelList_openPos`,
  `LabeledDyckWord.getElem_labelList_closePos`,
  `LabeledDyckWord.eq_openPos_or_eq_closePos_of_getElem_labelList`: word lengths and label counts.
- `LabeledDyckWord.eq_of_adjacent_U_D`, `LabeledDyckWord.toList_ne_nil`,
  `LabeledDyckWord.head_fst_eq_U`, `LabeledDyckWord.getLast_fst_eq_D`,
  `LabeledDyckWord.nesting_dichotomy`: consecutive `U`--`D` matching, boundary steps, and nesting
  dichotomy.
- `LabeledDyckWord.toPlanarMatching`, `LabeledDyckWord.toDyckWord`,
  `LabeledDyckWord.toList_toDyckWord`, `LabeledDyckWord.semilength_toDyckWord`: canonical planar
  matching and unlabeled Dyck-word projection.
- `LabeledDyckWord.equivDyckWordProdEquiv`, `LabeledDyckWord.equivDyckWordProdEquiv_fst_coe`,
  `LabeledDyckWord.toDyckWord_equivDyckWordProdEquiv_symm`,
  `LabeledDyckWord.strictMono_openPos_comp_equivDyckWordProdEquiv_snd`,
  `LabeledDyckWord.exists_toDyckWord_eq_iff`, `LabeledDyckWord.instFintype`,
  `LabeledDyckWord.card_labeledDyckWord`: Dyck--bijection decomposition, characterization of
  unlabeled projections, `Fintype` instance, and factorial-Catalan cardinality formula.
- `LabeledDyckWord.card_empty`, `LabeledDyckWord.card_fin_one`, `LabeledDyckWord.card_fin_two`,
  `LabeledDyckWord.card_fin_three`, `LabeledDyckWord.juxtaposedFinTwo`,
  `LabeledDyckWord.nestedFinTwo`, `LabeledDyckWord.juxtaposedFinTwo_ne_nestedFinTwo`: small-size
  evaluations and explicit separation witness on `Fin 2`.

## References

* Luz Grisales, Antoine Labelle, Rodrigo Posada, Stoyan Dimitrov, *Digraphs with exactly one
  Eulerian tour*, arXiv:2104.10734 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-- A **valid labeled Dyck word** (or non-interlaced parentheses arrangement) over a label type `α`
is a duplicate-free, exhaustive list of pairs `(s, a) : DyckStep × α` in which every label's
opening step `DyckStep.U` strictly precedes its closing step `DyckStep.D` and no two labeled arcs
interlace. -/
@[ext]
structure LabeledDyckWord (α : Type*) where
  /-- Underlying list of `(step, label)` pairs. -/
  toList : List (DyckStep × α)
  /-- Every `(step, label)` pair occurs at most once in `toList`. -/
  nodup : toList.Nodup
  /-- Every `(step, label)` pair in `DyckStep × α` occurs in `toList`. -/
  mem_toList : ∀ (s : DyckStep) (a : α), (s, a) ∈ toList
  /-- For every label `a`, its opening step `(DyckStep.U, a)` strictly precedes `(DyckStep.D, a)`.
-/
  open_before_close :
    ∀ (i j : Fin toList.length) (a : α),
      toList[i] = (DyckStep.U, a) → toList[j] = (DyckStep.D, a) → i < j
  /-- No two labeled opening--closing pairs interlace in `U a ... U b ... D a ... D b` order. -/
  not_interlaced :
    ∀ (i₁ j₁ i₂ j₂ : Fin toList.length) (a b : α),
      i₁ < j₁ → j₁ < i₂ → i₂ < j₂ →
      toList[i₁] = (DyckStep.U, a) → toList[j₁] = (DyckStep.U, b) →
      toList[i₂] = (DyckStep.D, a) → toList[j₂] ≠ (DyckStep.D, b)

namespace LabeledDyckWord

/-! ### Decidable equality and partner positions -/

section PartnerPositions

variable {α : Type*}

/-- Equality of valid labeled Dyck words is decidable whenever equality on `α` is decidable. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (LabeledDyckWord α) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.toList = w₂.toList) LabeledDyckWord.ext_iff.symm

private theorem exists_getElem_eq (w : LabeledDyckWord α) (s : DyckStep) (a : α) :
    ∃ i : Fin w.toList.length, w.toList[i] = (s, a) := by
  obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp (w.mem_toList s a)
  exact ⟨⟨n, hn⟩, hget⟩

/-- Unique position `i : Fin w.toList.length` at which label `a` opens (`w.toList[i] = (U, a)`). -/
noncomputable def openPos (w : LabeledDyckWord α) (a : α) : Fin w.toList.length :=
  (exists_getElem_eq w DyckStep.U a).choose

/-- Unique position `i : Fin w.toList.length` at which label `a` closes (`w.toList[i] = (D, a)`). -/
noncomputable def closePos (w : LabeledDyckWord α) (a : α) : Fin w.toList.length :=
  (exists_getElem_eq w DyckStep.D a).choose

/-- Entry of `w.toList` at `(w.openPos a : ℕ)` is `(DyckStep.U, a)`. -/
@[simp, grind =]
theorem getElem_openPos (w : LabeledDyckWord α) (a : α) :
    w.toList[(w.openPos a : ℕ)] = (DyckStep.U, a) :=
  (exists_getElem_eq w DyckStep.U a).choose_spec

/-- Entry of `w.toList` at `(w.closePos a : ℕ)` is `(DyckStep.D, a)`. -/
@[simp, grind =]
theorem getElem_closePos (w : LabeledDyckWord α) (a : α) :
    w.toList[(w.closePos a : ℕ)] = (DyckStep.D, a) :=
  (exists_getElem_eq w DyckStep.D a).choose_spec

/-- An index `i` carries `(DyckStep.U, a)` if and only if `i = w.openPos a`. -/
theorem eq_openPos_iff {w : LabeledDyckWord α} {i : Fin w.toList.length} {a : α} :
    w.toList[i] = (DyckStep.U, a) ↔ i = w.openPos a := by
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by subst h; exact w.getElem_openPos a⟩
  have heq : w.toList[i.val] = w.toList[(w.openPos a : ℕ)] :=
    h.trans (w.getElem_openPos a).symm
  exact w.nodup.getElem_inj_iff.mp heq

/-- An index `i` carries `(DyckStep.D, a)` if and only if `i = w.closePos a`. -/
theorem eq_closePos_iff {w : LabeledDyckWord α} {i : Fin w.toList.length} {a : α} :
    w.toList[i] = (DyckStep.D, a) ↔ i = w.closePos a := by
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by subst h; exact w.getElem_closePos a⟩
  have heq : w.toList[i.val] = w.toList[(w.closePos a : ℕ)] :=
    h.trans (w.getElem_closePos a).symm
  exact w.nodup.getElem_inj_iff.mp heq

/-- For every label `a`, its opening position strictly precedes its closing position. -/
theorem openPos_lt_closePos (w : LabeledDyckWord α) (a : α) :
    w.openPos a < w.closePos a :=
  w.open_before_close (w.openPos a) (w.closePos a) a (w.getElem_openPos a) (w.getElem_closePos a)

/-- The opening-position map `w.openPos` is injective. -/
theorem openPos_injective (w : LabeledDyckWord α) : Function.Injective w.openPos := by
  intro a b h
  have heq : w.toList[(w.openPos a : ℕ)] = w.toList[(w.openPos b : ℕ)] :=
    congrArg (fun i : Fin w.toList.length ↦ w.toList[i.val]) h
  rw [w.getElem_openPos, w.getElem_openPos] at heq
  exact (Prod.mk.inj heq).2

/-- The closing-position map `w.closePos` is injective. -/
theorem closePos_injective (w : LabeledDyckWord α) : Function.Injective w.closePos := by
  intro a b h
  have heq : w.toList[(w.closePos a : ℕ)] = w.toList[(w.closePos b : ℕ)] :=
    congrArg (fun i : Fin w.toList.length ↦ w.toList[i.val]) h
  rw [w.getElem_closePos, w.getElem_closePos] at heq
  exact (Prod.mk.inj heq).2

/-- No opening position coincides with any closing position. -/
theorem openPos_ne_closePos (w : LabeledDyckWord α) (a b : α) :
    w.openPos a ≠ w.closePos b := by
  intro h
  have heq : w.toList[(w.openPos a : ℕ)] = w.toList[(w.closePos b : ℕ)] :=
    congrArg (fun i : Fin w.toList.length ↦ w.toList[i.val]) h
  rw [w.getElem_openPos, w.getElem_closePos] at heq
  exact absurd (Prod.mk.inj heq).1 (by decide)

/-- Every index `i : Fin w.toList.length` is either the opening position or the closing position of
its label `(w.toList[i]).2`. -/
theorem eq_openPos_or_eq_closePos (w : LabeledDyckWord α) (i : Fin w.toList.length) :
    i = w.openPos (w.toList[i].2) ∨ i = w.closePos (w.toList[i].2) := by
  rcases DyckStep.dichotomy (w.toList[i]).1 with hs | hs
  · exact .inl (eq_openPos_iff.mp (Prod.ext hs rfl))
  · exact .inr (eq_closePos_iff.mp (Prod.ext hs rfl))

/-- Existence of a valid labeled Dyck word over `α` forces `α` to be finite. -/
theorem finite (w : LabeledDyckWord α) : Finite α :=
  Finite.of_injective w.openPos w.openPos_injective

/-- Bijection between `DyckStep × α` and `Fin w.toList.length` sending `(U, a)` to `w.openPos a`
and `(D, a)` to `w.closePos a`. -/
noncomputable def stepProdEquivFin (w : LabeledDyckWord α) :
    DyckStep × α ≃ Fin w.toList.length where
  toFun p :=
    match p.1 with
    | DyckStep.U => w.openPos p.2
    | DyckStep.D => w.closePos p.2
  invFun i := w.toList[i]
  left_inv := fun ⟨s, a⟩ ↦ by cases s <;> simp [Fin.getElem_fin]
  right_inv i := by
    rcases DyckStep.dichotomy (w.toList[i]).1 with hs | hs
    · simp only [hs]
      exact (eq_openPos_iff.mp (Prod.ext hs rfl)).symm
    · simp only [hs]
      exact (eq_closePos_iff.mp (Prod.ext hs rfl)).symm

/-! ### Word length and label word -/

/-- Over a finite label type `α`, every valid labeled Dyck word has length `2 * Fintype.card α`. -/
@[simp, grind =]
theorem length_toList [Fintype α] (w : LabeledDyckWord α) :
    w.toList.length = 2 * Fintype.card α := by
  let eStep : DyckStep ≃ Bool :=
    { toFun := fun s ↦ match s with | DyckStep.U => true | DyckStep.D => false
      invFun := fun b ↦ if b then DyckStep.U else DyckStep.D
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  have hcard := Fintype.card_congr ((eStep.prodCongr (.refl α)).symm.trans w.stepProdEquivFin)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Label word `w.toList.map Prod.snd` obtained by forgetting the `DyckStep` coordinates. -/
def labelList (w : LabeledDyckWord α) : List α :=
  w.toList.map Prod.snd

/-- Definitional unfolding of `LabeledDyckWord.labelList`. -/
theorem labelList_def (w : LabeledDyckWord α) :
    w.labelList = w.toList.map Prod.snd := (rfl)

/-- The length of `w.labelList` equals `w.toList.length`. -/
@[grind =]
theorem length_labelList_eq_length_toList (w : LabeledDyckWord α) :
    w.labelList.length = w.toList.length :=
  List.length_map Prod.snd

/-- Over a finite label type `α`, `w.labelList` has length `2 * Fintype.card α`. -/
@[simp, grind =]
theorem length_labelList [Fintype α] (w : LabeledDyckWord α) :
    w.labelList.length = 2 * Fintype.card α := by
  rw [w.labelList_def, List.length_map, w.length_toList]

/-- At `(w.openPos a : ℕ)`, the label word `w.labelList` has entry `a`. -/
@[simp, grind =]
theorem getElem_labelList_openPos (w : LabeledDyckWord α) (a : α)
    (h : (w.openPos a : ℕ) < w.labelList.length :=
      Nat.lt_of_lt_of_eq (w.openPos a).isLt w.length_labelList_eq_length_toList.symm) :
    w.labelList[(w.openPos a : ℕ)]'h = a := by
  simp only [labelList_def, List.getElem_map]
  exact congrArg Prod.snd (w.getElem_openPos a)

/-- At `(w.closePos a : ℕ)`, the label word `w.labelList` has entry `a`. -/
@[simp, grind =]
theorem getElem_labelList_closePos (w : LabeledDyckWord α) (a : α)
    (h : (w.closePos a : ℕ) < w.labelList.length :=
      Nat.lt_of_lt_of_eq (w.closePos a).isLt w.length_labelList_eq_length_toList.symm) :
    w.labelList[(w.closePos a : ℕ)]'h = a := by
  simp only [labelList_def, List.getElem_map]
  exact congrArg Prod.snd (w.getElem_closePos a)

/-- An index `i : Fin w.toList.length` whose label in `w.labelList` equals `a` is either
`w.openPos a` or `w.closePos a`. -/
theorem eq_openPos_or_eq_closePos_of_getElem_labelList (w : LabeledDyckWord α)
    (i : Fin w.toList.length) {a : α}
    (hi : (i : ℕ) < w.labelList.length :=
      Nat.lt_of_lt_of_eq i.isLt w.length_labelList_eq_length_toList.symm)
    (h : w.labelList[(i : ℕ)]'hi = a) :
    i = w.openPos a ∨ i = w.closePos a := by
  have hsnd : (w.toList[i]).2 = a := by
    simpa only [labelList_def, Fin.getElem_fin, List.getElem_map] using h
  simpa only [hsnd] using w.eq_openPos_or_eq_closePos i

/-- Every label `a : α` occurs exactly twice in `w.labelList`. -/
@[simp, grind =]
theorem count_labelList [DecidableEq α] (w : LabeledDyckWord α) (a : α) :
    w.labelList.count a = 2 := by
  have hfn : w.labelList = List.ofFn (fun i : Fin w.toList.length ↦ (w.toList[i]).2) := by
    refine List.ext_getElem (by rw [w.labelList_def, List.length_map, List.length_ofFn]) ?_
    intro k hk₁ hk₂
    have hk_to : k < w.toList.length := Nat.lt_of_lt_of_eq hk₁ w.length_labelList_eq_length_toList
    rw [List.getElem_ofFn]
    simp only [labelList_def, List.getElem_map, Fin.getElem_fin]
  rw [hfn, ← List.take_length (l := List.ofFn _), List.length_ofFn, List.count_take_ofFn]
  have hset : ({i : Fin w.toList.length | (i : ℕ) < w.toList.length ∧ (w.toList[i]).2 = a} :
      Finset (Fin w.toList.length)) = {w.openPos a, w.closePos a} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, i.isLt, mem_insert, mem_singleton]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · exact eq_openPos_or_eq_closePos_of_getElem_labelList w i
        (Nat.lt_of_lt_of_eq i.isLt w.length_labelList_eq_length_toList.symm)
        (by simpa only [labelList_def, Fin.getElem_fin, List.getElem_map] using ha)
    · rintro (rfl | rfl)
      · exact congrArg Prod.snd (w.getElem_openPos a)
      · exact congrArg Prod.snd (w.getElem_closePos a)
  rw [hset, card_pair (w.openPos_ne_closePos a a)]

/-! ### Consecutive U--D pairs, boundary steps, and nesting dichotomy -/

/-- If an opening step `(DyckStep.U, a)` at `i` is immediately followed by a closing step
`(DyckStep.D, b)` at `i + 1`, then `a = b`. -/
theorem eq_of_adjacent_U_D (w : LabeledDyckWord α) {i : ℕ} (hi : i + 1 < w.toList.length)
    {a b : α} (h₁ : w.toList[i] = (DyckStep.U, a)) (h₂ : w.toList[i + 1] = (DyckStep.D, b)) :
    a = b := by
  by_contra hab
  let i' : Fin w.toList.length := ⟨i, Nat.lt_of_succ_lt hi⟩
  let j' : Fin w.toList.length := ⟨i + 1, hi⟩
  have hi_eq : i' = w.openPos a := eq_openPos_iff.mp h₁
  have hj_eq : j' = w.closePos b := eq_closePos_iff.mp h₂
  have hob_lt : (w.openPos b : ℕ) < (w.closePos b : ℕ) := w.openPos_lt_closePos b
  have hoa_lt : (w.openPos a : ℕ) < (w.closePos a : ℕ) := w.openPos_lt_closePos a
  have hob_ne : w.openPos b ≠ i' := fun h ↦ hab (w.openPos_injective (hi_eq.symm.trans h.symm))
  have hca_ne : w.closePos a ≠ j' := fun h ↦ hab (w.closePos_injective (h.trans hj_eq))
  have hi_val : (w.openPos a : ℕ) = i := congrArg Fin.val hi_eq.symm
  have hj_val : (w.closePos b : ℕ) = i + 1 := congrArg Fin.val hj_eq.symm
  have hlt₁ : w.openPos b < i' := by
    rw [Fin.lt_def]
    have hne_val : (w.openPos b : ℕ) ≠ i := fun hv ↦ hob_ne (Fin.ext hv)
    change (w.openPos b : ℕ) < i
    omega
  have hlt₃ : j' < w.closePos a := by
    rw [Fin.lt_def]
    have hne_val : (w.closePos a : ℕ) ≠ i + 1 := fun hv ↦ hca_ne (Fin.ext hv)
    change i + 1 < (w.closePos a : ℕ)
    omega
  have hlt₂ : i' < j' := Fin.lt_def.mpr (Nat.lt_succ_self i)
  exact w.not_interlaced (w.openPos b) i' j' (w.closePos a) b a hlt₁ hlt₂ hlt₃
    (w.getElem_openPos b) h₁ h₂ (w.getElem_closePos a)

/-- When `α` is nonempty, the underlying list of any valid labeled Dyck word is nonempty. -/
@[simp, grind .]
theorem toList_ne_nil [Nonempty α] (w : LabeledDyckWord α) : w.toList ≠ [] := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact List.ne_nil_of_mem (w.mem_toList DyckStep.U a)

/-- When `α` is nonempty, the first step of `w.toList` is `DyckStep.U`. -/
theorem head_fst_eq_U [Nonempty α] (w : LabeledDyckWord α)
    (h : w.toList ≠ [] := w.toList_ne_nil) :
    (w.toList.head h).1 = DyckStep.U := by
  have hpos : 0 < w.toList.length := List.length_pos_of_ne_nil h
  let idx0 : Fin w.toList.length := ⟨0, hpos⟩
  rw [List.head_eq_getElem]
  rcases DyckStep.dichotomy (w.toList[0]).1 with hs | hs
  · exact hs
  · exfalso
    have hclose : idx0 = w.closePos (w.toList[idx0]).2 :=
      eq_closePos_iff.mp (Prod.ext hs rfl)
    have hlt : (w.openPos (w.toList[idx0]).2 : ℕ) < (w.closePos (w.toList[idx0]).2 : ℕ) :=
      Fin.lt_def.mp (w.openPos_lt_closePos (w.toList[idx0]).2)
    have hval : (w.closePos (w.toList[idx0]).2 : ℕ) = 0 := congrArg Fin.val hclose.symm
    omega

/-- When `α` is nonempty, the last step of `w.toList` is `DyckStep.D`. -/
theorem getLast_fst_eq_D [Nonempty α] (w : LabeledDyckWord α)
    (h : w.toList ≠ [] := w.toList_ne_nil) :
    (w.toList.getLast h).1 = DyckStep.D := by
  have hpos : 0 < w.toList.length := List.length_pos_of_ne_nil h
  let lastIdx : Fin w.toList.length := ⟨w.toList.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  rw [List.getLast_eq_getElem]
  rcases DyckStep.dichotomy (w.toList[w.toList.length - 1]).1 with hs | hs
  · exfalso
    have hopen : lastIdx = w.openPos (w.toList[lastIdx]).2 :=
      eq_openPos_iff.mp (Prod.ext hs rfl)
    have hlt : (w.openPos (w.toList[lastIdx]).2 : ℕ) < (w.closePos (w.toList[lastIdx]).2 : ℕ) :=
      Fin.lt_def.mp (w.openPos_lt_closePos (w.toList[lastIdx]).2)
    have hval : (w.openPos (w.toList[lastIdx]).2 : ℕ) = w.toList.length - 1 :=
      congrArg Fin.val hopen.symm
    have hbound : (w.closePos (w.toList[lastIdx]).2 : ℕ) < w.toList.length :=
      (w.closePos (w.toList[lastIdx]).2).isLt
    omega
  · exact hs

/-- **Nesting dichotomy**: for any `b ≠ a`, the interval of `b` either lies strictly inside
`[w.openPos a, w.closePos a]` or has both endpoints strictly outside
`[w.openPos a, w.closePos a]`. -/
theorem nesting_dichotomy (w : LabeledDyckWord α) {a b : α} (hab : b ≠ a) :
    (w.openPos a < w.openPos b ∧ w.closePos b < w.closePos a) ∨
      ((w.openPos b < w.openPos a ∨ w.closePos a < w.openPos b) ∧
        (w.closePos b < w.openPos a ∨ w.closePos a < w.closePos b)) := by
  have hoa : (w.openPos a : ℕ) < w.closePos a := Fin.lt_def.mp (w.openPos_lt_closePos a)
  have hob : (w.openPos b : ℕ) < w.closePos b := Fin.lt_def.mp (w.openPos_lt_closePos b)
  have ho_ne : (w.openPos b : ℕ) ≠ w.openPos a :=
    fun h ↦ hab (w.openPos_injective (Fin.ext h))
  have hc_ne : (w.closePos b : ℕ) ≠ w.closePos a :=
    fun h ↦ hab (w.closePos_injective (Fin.ext h))
  have hob_ca : (w.openPos b : ℕ) ≠ w.closePos a :=
    fun h ↦ w.openPos_ne_closePos b a (Fin.ext h)
  have hoa_cb : (w.openPos a : ℕ) ≠ w.closePos b :=
    fun h ↦ w.openPos_ne_closePos a b (Fin.ext h)
  have hni₁ : ¬ ((w.openPos a : ℕ) < w.openPos b ∧
      (w.openPos b : ℕ) < w.closePos a ∧ (w.closePos a : ℕ) < w.closePos b) := by
    rintro ⟨h₁, h₂, h₃⟩
    exact w.not_interlaced (w.openPos a) (w.openPos b) (w.closePos a) (w.closePos b) a b
      (Fin.lt_def.mpr h₁) (Fin.lt_def.mpr h₂) (Fin.lt_def.mpr h₃)
      (w.getElem_openPos a) (w.getElem_openPos b) (w.getElem_closePos a) (w.getElem_closePos b)
  have hni₂ : ¬ ((w.openPos b : ℕ) < w.openPos a ∧
      (w.openPos a : ℕ) < w.closePos b ∧ (w.closePos b : ℕ) < w.closePos a) := by
    rintro ⟨h₁, h₂, h₃⟩
    exact w.not_interlaced (w.openPos b) (w.openPos a) (w.closePos b) (w.closePos a) b a
      (Fin.lt_def.mpr h₁) (Fin.lt_def.mpr h₂) (Fin.lt_def.mpr h₃)
      (w.getElem_openPos b) (w.getElem_openPos a) (w.getElem_closePos b) (w.getElem_closePos a)
  simp only [Fin.lt_def]
  omega

/-! ### Partner planar matching and unlabeled Dyck-word projection -/

/-- Partner index of `i : Fin w.toList.length`, exchanging `w.openPos a` and `w.closePos a`. -/
noncomputable def partnerPos (w : LabeledDyckWord α) (i : Fin w.toList.length) :
    Fin w.toList.length :=
  match (w.toList[i]).1 with
  | DyckStep.U => w.closePos (w.toList[i]).2
  | DyckStep.D => w.openPos (w.toList[i]).2

@[simp, grind =]
theorem partnerPos_openPos (w : LabeledDyckWord α) (a : α) :
    w.partnerPos (w.openPos a) = w.closePos a := by
  unfold partnerPos
  have hget : w.toList[(w.openPos a : ℕ)] = (DyckStep.U, a) := w.getElem_openPos a
  simp only [Fin.getElem_fin, hget]

@[simp, grind =]
theorem partnerPos_closePos (w : LabeledDyckWord α) (a : α) :
    w.partnerPos (w.closePos a) = w.openPos a := by
  unfold partnerPos
  have hget : w.toList[(w.closePos a : ℕ)] = (DyckStep.D, a) := w.getElem_closePos a
  simp only [Fin.getElem_fin, hget]

theorem partnerPos_involutive (w : LabeledDyckWord α) : Function.Involutive w.partnerPos := by
  intro i
  rcases w.eq_openPos_or_eq_closePos i with hi | hi
  · rw [hi, w.partnerPos_openPos, w.partnerPos_closePos]
  · rw [hi, w.partnerPos_closePos, w.partnerPos_openPos]

theorem partnerPos_ne_self (w : LabeledDyckWord α) (i : Fin w.toList.length) :
    w.partnerPos i ≠ i := by
  rcases w.eq_openPos_or_eq_closePos i with hi | hi
  · rw [hi, w.partnerPos_openPos]
    exact (w.openPos_ne_closePos _ _).symm
  · rw [hi, w.partnerPos_closePos]
    exact w.openPos_ne_closePos _ _

theorem lt_partnerPos_iff (w : LabeledDyckWord α) (i : Fin w.toList.length) :
    i < w.partnerPos i ↔ (w.toList[i]).1 = DyckStep.U := by
  rcases w.eq_openPos_or_eq_closePos i with hi | hi
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have heq : w.toList[i] = w.toList[w.openPos (w.toList[i]).2] :=
        congrArg (fun j : Fin w.toList.length ↦ w.toList[j]) hi
      have hget := heq.trans (w.getElem_openPos (w.toList[i]).2)
      exact congrArg Prod.fst hget
    · have hp : w.partnerPos i = w.closePos (w.toList[i]).2 :=
        (congrArg w.partnerPos hi).trans (w.partnerPos_openPos _)
      have hlt : (w.openPos (w.toList[i]).2 : ℕ) < (w.closePos (w.toList[i]).2 : ℕ) :=
        w.openPos_lt_closePos _
      have hval : (w.openPos (w.toList[i]).2 : ℕ) = i.val := congrArg Fin.val hi.symm
      have hpval : (w.partnerPos i : ℕ) = (w.closePos (w.toList[i]).2 : ℕ) :=
        congrArg Fin.val hp
      rw [Fin.lt_def]
      omega
  · refine ⟨fun hlt ↦ ?_, fun hs ↦ ?_⟩
    · exfalso
      have hp : w.partnerPos i = w.openPos (w.toList[i]).2 :=
        (congrArg w.partnerPos hi).trans (w.partnerPos_closePos _)
      have hlt' : (w.openPos (w.toList[i]).2 : ℕ) < (w.closePos (w.toList[i]).2 : ℕ) :=
        w.openPos_lt_closePos _
      have hval : (w.closePos (w.toList[i]).2 : ℕ) = i.val := congrArg Fin.val hi.symm
      have hpval : (w.partnerPos i : ℕ) = (w.openPos (w.toList[i]).2 : ℕ) :=
        congrArg Fin.val hp
      have hlt_nat : (i : ℕ) < (w.partnerPos i : ℕ) := Fin.lt_def.mp hlt
      omega
    · exfalso
      have heq : w.toList[i] = w.toList[w.closePos (w.toList[i]).2] :=
        congrArg (fun j : Fin w.toList.length ↦ w.toList[j]) hi
      have hget := heq.trans (w.getElem_closePos (w.toList[i]).2)
      have hd : (w.toList[i]).1 = DyckStep.D := congrArg Prod.fst hget
      exact absurd (hs.symm.trans hd) (by decide)

/-- Canonical planar matching on `Fin w.toList.length` induced by a valid labeled Dyck word `w`,
matching `w.openPos a` with `w.closePos a` for every `a : α`. -/
noncomputable def toPlanarMatching (w : LabeledDyckWord α) :
    TauCeti.PlanarMatching w.toList.length :=
  ⟨TauCeti.PerfectMatching.ofInvolutive w.partnerPos_involutive w.partnerPos_ne_self, by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    intro i₁ j₁ h₁ h₂ h₃
    simp only [TauCeti.PerfectMatching.ofInvolutive_apply] at h₂ h₃
    have hu₁ : (w.toList[i₁]).1 = DyckStep.U := (w.lt_partnerPos_iff i₁).mp (h₁.trans h₂)
    have hu₂ : (w.toList[j₁]).1 = DyckStep.U := (w.lt_partnerPos_iff j₁).mp (h₂.trans h₃)
    let a : α := (w.toList[i₁]).2
    let b : α := (w.toList[j₁]).2
    have hi₁ : i₁ = w.openPos a := eq_openPos_iff.mp (Prod.ext hu₁ rfl)
    have hj₁ : j₁ = w.openPos b := eq_openPos_iff.mp (Prod.ext hu₂ rfl)
    have hp₁ : w.partnerPos i₁ = w.closePos a := by rw [hi₁, w.partnerPos_openPos]
    have hp₂ : w.partnerPos j₁ = w.closePos b := by rw [hj₁, w.partnerPos_openPos]
    have hc₁ : w.toList[w.partnerPos i₁] = (DyckStep.D, a) := by
      simpa only [Fin.getElem_fin, hp₁] using w.getElem_closePos a
    have hc₂ : w.toList[w.partnerPos j₁] = (DyckStep.D, b) := by
      simpa only [Fin.getElem_fin, hp₂] using w.getElem_closePos b
    exact w.not_interlaced i₁ j₁ (w.partnerPos i₁) (w.partnerPos j₁)
      a b h₁ h₂ h₃
      (Prod.ext hu₁ rfl) (Prod.ext hu₂ rfl) hc₁ hc₂⟩

@[simp, grind =]
theorem toPlanarMatching_val_apply (w : LabeledDyckWord α) (i : Fin w.toList.length) :
    w.toPlanarMatching.val.val i = w.partnerPos i :=
  TauCeti.PerfectMatching.ofInvolutive_apply w.partnerPos_involutive w.partnerPos_ne_self i

private theorem dyckStep_toPlanarMatching (w : LabeledDyckWord α) (i : Fin w.toList.length) :
    w.toPlanarMatching.dyckStep i = (w.toList[i]).1 := by
  rcases DyckStep.dichotomy (w.toPlanarMatching.dyckStep i) with hs | hs
  · have hlt : i < w.partnerPos i := by
      simpa only [w.toPlanarMatching_val_apply] using
        TauCeti.PlanarMatching.dyckStep_eq_U_iff.mp hs
    rw [hs, (w.lt_partnerPos_iff i).mp hlt]
  · have hgt : w.partnerPos i < i := by
      simpa only [w.toPlanarMatching_val_apply] using
        TauCeti.PlanarMatching.dyckStep_eq_D_iff.mp hs
    rw [hs]
    rcases DyckStep.dichotomy (w.toList[i]).1 with hu | hd
    · exact absurd ((w.lt_partnerPos_iff i).mpr hu) (not_lt_of_gt hgt)
    · exact hd.symm

private theorem toList_toDyckWord_toPlanarMatching (w : LabeledDyckWord α) :
    w.toPlanarMatching.toDyckWord.toList = w.toList.map Prod.fst := by
  rw [TauCeti.PlanarMatching.toList_toDyckWord]
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_map]) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_map, w.dyckStep_toPlanarMatching]
  rfl

/-- Unlabeled step projection `π(w) : DyckWord` obtained by forgetting the label coordinates of
`w.toList`. -/
def toDyckWord (w : LabeledDyckWord α) : DyckWord where
  toList := w.toList.map Prod.fst
  count_U_eq_count_D := by
    rw [← w.toList_toDyckWord_toPlanarMatching]
    exact w.toPlanarMatching.toDyckWord.count_U_eq_count_D
  count_D_le_count_U i := by
    rw [← w.toList_toDyckWord_toPlanarMatching]
    exact w.toPlanarMatching.toDyckWord.count_D_le_count_U i

/-- Underlying step list of `w.toDyckWord` equals `w.toList.map Prod.fst`. -/
@[simp, grind =]
theorem toList_toDyckWord (w : LabeledDyckWord α) :
    w.toDyckWord.toList = w.toList.map Prod.fst := (rfl)

/-- The Dyck word of `w.toPlanarMatching` coincides with `w.toDyckWord`. -/
@[simp, grind =]
theorem toDyckWord_toPlanarMatching (w : LabeledDyckWord α) :
    w.toPlanarMatching.toDyckWord = w.toDyckWord := by
  ext1
  exact w.toList_toDyckWord_toPlanarMatching

/-- Over a finite label type `α`, `w.toDyckWord` has semilength `Fintype.card α`. -/
@[simp, grind =]
theorem semilength_toDyckWord [Fintype α] (w : LabeledDyckWord α) :
    w.toDyckWord.semilength = Fintype.card α := by
  have hlen := w.toDyckWord.two_mul_semilength_eq_length
  rw [w.toList_toDyckWord, List.length_map, w.length_toList] at hlen
  omega

end PartnerPositions

/-! ### Decomposition into Dyck words and opening-order bijections -/

section Decomposition

open PaperLib.PlanarMatching

/-- Finset of opening indices of a planar matching `x : TauCeti.PlanarMatching (2 * n)`. -/
private def openerFinset {n : ℕ} (x : TauCeti.PlanarMatching (2 * n)) : Finset (Fin (2 * n)) :=
  {i : Fin (2 * n) | IsOpener x i}

private theorem mem_openerFinset_iff {n : ℕ} {x : TauCeti.PlanarMatching (2 * n)}
    {i : Fin (2 * n)} :
    i ∈ openerFinset x ↔ IsOpener x i := by
  simp [openerFinset]

private theorem card_openerFinset {n : ℕ} (x : TauCeti.PlanarMatching (2 * n)) :
    #(openerFinset x) = n := by
  have hmul : #(openerFinset x) * 2 = 2 * n := card_isOpener_mul_two x
  omega

/-- Order isomorphism enumerating the `n` opening positions of `x` in strictly increasing order. -/
private def openerOrderIso {n : ℕ} (x : TauCeti.PlanarMatching (2 * n)) :
    Fin n ≃o openerFinset x :=
  (openerFinset x).orderIsoOfFin (card_openerFinset x)

/-- Entry `(step, label)` placed at boundary index `i : Fin (2 * n)` when labeling the arcs of `x`
in opening-position order by `σ : Fin n ≃ α`. -/
private def planarEntry {α : Type*} {n : ℕ} (x : TauCeti.PlanarMatching (2 * n)) (σ : Fin n ≃ α)
    (i : Fin (2 * n)) : DyckStep × α :=
  (x.dyckStep i,
    σ ((openerOrderIso x).symm ⟨leftEnd x i, mem_openerFinset_iff.mpr (isOpener_leftEnd x i)⟩))

private theorem leftEnd_eq_of_planarEntry_snd_eq {α : Type*} {n : ℕ}
    {x : TauCeti.PlanarMatching (2 * n)} {σ : Fin n ≃ α} {i j : Fin (2 * n)}
    (h : (planarEntry x σ i).2 = (planarEntry x σ j).2) :
    leftEnd x i = leftEnd x j := by
  have hinj := (openerOrderIso x).symm.injective (σ.injective h)
  exact congrArg Subtype.val hinj

private theorem val_apply_eq_of_planarEntry_U_D {α : Type*} {n : ℕ}
    {x : TauCeti.PlanarMatching (2 * n)} {σ : Fin n ≃ α} {i j : Fin (2 * n)} {a : α}
    (hu : planarEntry x σ i = (DyckStep.U, a)) (hd : planarEntry x σ j = (DyckStep.D, a)) :
    x.val.val j = i := by
  have hi : IsOpener x i :=
    isOpener_iff.mpr
      (TauCeti.PlanarMatching.dyckStep_eq_U_iff.mp (congrArg Prod.fst hu))
  have hj : IsCloser x j :=
    isCloser_iff.mpr
      (TauCeti.PlanarMatching.dyckStep_eq_D_iff.mp (congrArg Prod.fst hd))
  have hleft : leftEnd x i = leftEnd x j :=
    leftEnd_eq_of_planarEntry_snd_eq ((congrArg Prod.snd hu).trans (congrArg Prod.snd hd).symm)
  rw [leftEnd_eq_of_isOpener hi, leftEnd_eq_of_isCloser hj] at hleft
  exact hleft.symm

/-- Construct a valid labeled Dyck word from a planar matching `x` on `2 * n` points and an
opening-order label bijection `σ : Fin n ≃ α`. -/
def ofPlanarMatching {α : Type*} {n : ℕ} (x : TauCeti.PlanarMatching (2 * n))
    (σ : Fin n ≃ α) : LabeledDyckWord α where
  toList := List.ofFn (planarEntry x σ)
  nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    have hleft := leftEnd_eq_of_planarEntry_snd_eq (congrArg Prod.snd hij)
    rcases leftEnd_eq_leftEnd_iff.mp hleft with rfl | rfl
    · rfl
    · exfalso
      have hstep : x.dyckStep i = x.dyckStep (x.val.val i) := congrArg Prod.fst hij
      rcases isOpener_or_isCloser x i with hi | hi
      · have hu : x.dyckStep i = DyckStep.U :=
          TauCeti.PlanarMatching.dyckStep_eq_U_iff.mpr (isOpener_iff.mp hi)
        have hd : x.dyckStep (x.val.val i) = DyckStep.D :=
          TauCeti.PlanarMatching.dyckStep_eq_D_iff.mpr
            (isCloser_iff.mp (isCloser_apply_iff_isOpener.mpr hi))
        exact absurd (hu.symm.trans (hstep.trans hd)) (by decide)
      · have hd : x.dyckStep i = DyckStep.D :=
          TauCeti.PlanarMatching.dyckStep_eq_D_iff.mpr (isCloser_iff.mp hi)
        have hu : x.dyckStep (x.val.val i) = DyckStep.U :=
          TauCeti.PlanarMatching.dyckStep_eq_U_iff.mpr
            (isOpener_iff.mp (isOpener_apply_iff_isCloser.mpr hi))
        exact absurd (hd.symm.trans (hstep.trans hu)) (by decide)
  mem_toList s a := by
    rw [List.mem_ofFn]
    let r : Fin n := σ.symm a
    let p : openerFinset x := openerOrderIso x r
    have hp : IsOpener x p.val := mem_openerFinset_iff.mp p.property
    cases s with
    | U =>
      refine ⟨p.val, Prod.ext ?_ ?_⟩
      · exact TauCeti.PlanarMatching.dyckStep_eq_U_iff.mpr
          (isOpener_iff.mp hp)
      · dsimp only [planarEntry]
        have hsub : (⟨leftEnd x p.val, mem_openerFinset_iff.mpr (isOpener_leftEnd x p.val)⟩ :
            openerFinset x) = p := Subtype.ext (leftEnd_eq_of_isOpener hp)
        rw [hsub, (openerOrderIso x).symm_apply_apply r, σ.apply_symm_apply]
    | D =>
      refine ⟨x.val.val p.val, Prod.ext ?_ ?_⟩
      · exact TauCeti.PlanarMatching.dyckStep_eq_D_iff.mpr
          (isCloser_iff.mp (isCloser_apply_iff_isOpener.mpr hp))
      · dsimp only [planarEntry]
        have hsub : (⟨leftEnd x (x.val.val p.val),
            mem_openerFinset_iff.mpr (isOpener_leftEnd x (x.val.val p.val))⟩ : openerFinset x) =
                p :=
          Subtype.ext ((leftEnd_apply x p.val).trans (leftEnd_eq_of_isOpener hp))
        rw [hsub, (openerOrderIso x).symm_apply_apply r, σ.apply_symm_apply]
  open_before_close i j a hu hd := by
    let i' : Fin (2 * n) := Fin.cast List.length_ofFn i
    let j' : Fin (2 * n) := Fin.cast List.length_ofFn j
    have hu' : planarEntry x σ i' = (DyckStep.U, a) := by
      simpa only [i', Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hu
    have hd' : planarEntry x σ j' = (DyckStep.D, a) := by
      simpa only [j', Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hd
    have hpartner : x.val.val j' = i' := val_apply_eq_of_planarEntry_U_D hu' hd'
    have hlt : x.val.val j' < j' :=
      TauCeti.PlanarMatching.dyckStep_eq_D_iff.mp (congrArg Prod.fst hd')
    rw [hpartner] at hlt
    exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)
  not_interlaced i₁ j₁ i₂ j₂ a b h₁ h₂ h₃ hu₁ hu₂ hd₁ hd₂ := by
    let i₁' : Fin (2 * n) := Fin.cast List.length_ofFn i₁
    let j₁' : Fin (2 * n) := Fin.cast List.length_ofFn j₁
    let i₂' : Fin (2 * n) := Fin.cast List.length_ofFn i₂
    let j₂' : Fin (2 * n) := Fin.cast List.length_ofFn j₂
    have hu₁' : planarEntry x σ i₁' = (DyckStep.U, a) := by
      simpa only [i₁', Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hu₁
    have hu₂' : planarEntry x σ j₁' = (DyckStep.U, b) := by
      simpa only [j₁', Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hu₂
    have hd₁' : planarEntry x σ i₂' = (DyckStep.D, a) := by
      simpa only [i₂', Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hd₁
    have hd₂' : planarEntry x σ j₂' = (DyckStep.D, b) := by
      simpa only [j₂', Fin.getElem_fin, List.getElem_ofFn, Fin.cast] using hd₂
    have hp₁ : x.val.val i₁' = i₂' := by
      rw [← val_apply_eq_of_planarEntry_U_D hu₁' hd₁', x.val.apply_apply]
    have hp₂ : x.val.val j₁' = j₂' := by
      rw [← val_apply_eq_of_planarEntry_U_D hu₂' hd₂', x.val.apply_apply]
    have h₁' : i₁' < j₁' := Fin.lt_def.mpr (Fin.lt_def.mp h₁)
    have h₂' : j₁' < x.val.val i₁' := by rw [hp₁]; exact Fin.lt_def.mpr (Fin.lt_def.mp h₂)
    have h₃' : x.val.val i₁' < x.val.val j₁' := by
      rw [hp₁, hp₂]; exact Fin.lt_def.mpr (Fin.lt_def.mp h₃)
    exact Equiv.Perm.isNoncrossingMatching_iff.mp x.property h₁' h₂' h₃'

@[simp, grind =]
theorem toDyckWord_ofPlanarMatching {α : Type*} {n : ℕ} (x : TauCeti.PlanarMatching (2 * n))
    (σ : Fin n ≃ α) :
    (ofPlanarMatching x σ).toDyckWord = x.toDyckWord := by
  ext1
  rw [toList_toDyckWord, TauCeti.PlanarMatching.toList_toDyckWord]
  change (List.ofFn (planarEntry x σ)).map Prod.fst = List.ofFn x.dyckStep
  rw [List.map_ofFn]
  rfl

/-- Cast of `w.toPlanarMatching` to boundary size `2 * Fintype.card α`. -/
private noncomputable def castPlanarMatching {α : Type*} [Fintype α] (w : LabeledDyckWord α) :
    TauCeti.PlanarMatching (2 * Fintype.card α) :=
  TauCeti.PlanarMatching.cast w.length_toList w.toPlanarMatching

private theorem toDyckWord_castPlanarMatching {α : Type*} [Fintype α] (w : LabeledDyckWord α) :
    w.castPlanarMatching.toDyckWord = w.toDyckWord := by
  rw [castPlanarMatching, toDyckWord_cast, w.toDyckWord_toPlanarMatching]

private theorem isOpener_castPlanarMatching_iff {α : Type*} [Fintype α] (w : LabeledDyckWord α)
    (i : Fin (2 * Fintype.card α)) :
    IsOpener w.castPlanarMatching i ↔
      (w.toList[Fin.cast w.length_toList.symm i]).1 = DyckStep.U := by
  let i₀ : Fin w.toList.length := Fin.cast w.length_toList.symm i
  have hi : i = Fin.cast w.length_toList i₀ := by ext; rfl
  rw [isOpener_iff, hi, castPlanarMatching,
    TauCeti.PlanarMatching.cast_apply_val_apply]
  have hcast :
      Fin.cast w.length_toList i₀ < Fin.cast w.length_toList (w.toPlanarMatching.val.val i₀) ↔
        i₀ < w.toPlanarMatching.val.val i₀ := Iff.rfl
  rw [hcast, w.toPlanarMatching_val_apply, w.lt_partnerPos_iff]
  rfl

/-- Equivalence between the opening positions of `w.castPlanarMatching` and labels in `α`. -/
private noncomputable def openerEquivLabel {α : Type*} [Fintype α] (w : LabeledDyckWord α) :
    openerFinset w.castPlanarMatching ≃ α where
  toFun p := (w.toList[Fin.cast w.length_toList.symm p.val]).2
  invFun a := ⟨Fin.cast w.length_toList (w.openPos a), mem_openerFinset_iff.mpr <| by
    simp only [w.isOpener_castPlanarMatching_iff, Fin.getElem_fin, Fin.val_cast,
      w.getElem_openPos]⟩
  left_inv p := by
    ext1
    have hu : (w.toList[Fin.cast w.length_toList.symm p.val]).1 = DyckStep.U :=
      (w.isOpener_castPlanarMatching_iff p.val).mp (mem_openerFinset_iff.mp p.property)
    have hopen : w.openPos (w.toList[Fin.cast w.length_toList.symm p.val]).2 =
        Fin.cast w.length_toList.symm p.val :=
      (eq_openPos_iff.mp (Prod.ext hu rfl)).symm
    change Fin.cast w.length_toList
      (w.openPos (w.toList[Fin.cast w.length_toList.symm p.val]).2) = p.val
    rw [hopen]
    ext
    rfl
  right_inv a := by
    dsimp only
    simp only [Fin.getElem_fin, Fin.val_cast, w.getElem_openPos]

/-- Opening-order bijection `Fin (Fintype.card α) ≃ α` recording the labels of the opening steps of
`w` in strictly increasing order of position. -/
noncomputable def openOrderEquiv {α : Type*} [Fintype α] (w : LabeledDyckWord α) :
    Fin (Fintype.card α) ≃ α :=
  (openerOrderIso w.castPlanarMatching).toEquiv.trans w.openerEquivLabel

private theorem cast_openPos_openOrderEquiv {α : Type*} [Fintype α] (w : LabeledDyckWord α)
    (r : Fin (Fintype.card α)) :
    Fin.cast w.length_toList (w.openPos (w.openOrderEquiv r)) =
      (openerOrderIso w.castPlanarMatching r).val :=
  congrArg Subtype.val (w.openerEquivLabel.symm_apply_apply (openerOrderIso w.castPlanarMatching r))

private theorem getElem_ofPlanarMatching {α : Type*} {n : ℕ}
    (x : TauCeti.PlanarMatching (2 * n)) (σ : Fin n ≃ α) (k : ℕ)
    (hk : k < (ofPlanarMatching x σ).toList.length) :
    (ofPlanarMatching x σ).toList[k] =
      planarEntry x σ ⟨k, Nat.lt_of_lt_of_eq hk List.length_ofFn⟩ :=
  List.getElem_ofFn _

private theorem ofPlanarMatching_castPlanarMatching_openOrderEquiv {α : Type*} [Fintype α]
    (w : LabeledDyckWord α) :
    ofPlanarMatching w.castPlanarMatching w.openOrderEquiv = w := by
  ext1
  have hlen : (ofPlanarMatching w.castPlanarMatching w.openOrderEquiv).toList.length =
      2 * Fintype.card α := List.length_ofFn
  refine List.ext_getElem (hlen.trans w.length_toList.symm) ?_
  intro k hk₁ hk₂
  let i : Fin (2 * Fintype.card α) := ⟨k, hlen ▸ hk₁⟩
  let i₀ : Fin w.toList.length := Fin.cast w.length_toList.symm i
  rw [getElem_ofPlanarMatching]
  change planarEntry w.castPlanarMatching w.openOrderEquiv i = w.toList[i₀]
  simp only [planarEntry, openOrderEquiv, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    OrderIso.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · have hi : i = Fin.cast w.length_toList i₀ := by ext; rfl
    rcases DyckStep.dichotomy (w.castPlanarMatching.dyckStep i) with hs | hs
    · have hop : IsOpener w.castPlanarMatching i :=
        isOpener_iff.mpr
          (TauCeti.PlanarMatching.dyckStep_eq_U_iff.mp hs)
      rw [hs, (w.isOpener_castPlanarMatching_iff i).mp hop]
    · rw [hs]
      rcases DyckStep.dichotomy (w.toList[i₀]).1 with hu | hd
      · exfalso
        have hop : IsOpener w.castPlanarMatching i :=
          (w.isOpener_castPlanarMatching_iff i).mpr hu
        have hcl : IsCloser w.castPlanarMatching i :=
          isCloser_iff.mpr
            (TauCeti.PlanarMatching.dyckStep_eq_D_iff.mp hs)
        exact (not_isOpener_iff_isCloser.mpr hcl) hop
      · exact hd.symm
  · have hleft : Fin.cast w.length_toList.symm (leftEnd w.castPlanarMatching i) =
        leftEnd w.toPlanarMatching i₀ := by
      ext
      simp only [leftEnd_def, Fin.val_cast, Fin.val_min]
      have hval : (w.castPlanarMatching.val.val i : ℕ) = (w.toPlanarMatching.val.val i₀ : ℕ) := by
        have hcast := TauCeti.PlanarMatching.cast_apply_val_apply w.length_toList
          w.toPlanarMatching i₀
        have hi : Fin.cast w.length_toList i₀ = i := by ext; rfl
        rw [hi] at hcast
        exact congrArg Fin.val hcast
      rw [hval]
      rfl
    change (w.toList[Fin.cast w.length_toList.symm (leftEnd w.castPlanarMatching i)]).2 =
      (w.toList[i₀]).2
    rw [congrArg (fun j : Fin w.toList.length ↦ (w.toList[j]).2) hleft]
    let b : α := (w.toList[i₀]).2
    rcases w.eq_openPos_or_eq_closePos i₀ with hopen | hclose
    · have hop : IsOpener w.toPlanarMatching i₀ := by
        rw [isOpener_iff, w.toPlanarMatching_val_apply, w.lt_partnerPos_iff]
        have hget₀ : w.toList[i₀] = (DyckStep.U, b) :=
          (congrArg (fun j : Fin w.toList.length ↦ w.toList[j]) hopen).trans
            (w.getElem_openPos b)
        exact congrArg Prod.fst hget₀
      rw [leftEnd_eq_of_isOpener hop]
    · have hcl : IsCloser w.toPlanarMatching i₀ := by
        rw [isCloser_iff, w.toPlanarMatching_val_apply]
        conv_lhs => rw [hclose]
        rw [w.partnerPos_closePos]
        conv_rhs => rw [hclose]
        exact w.openPos_lt_closePos b
      rw [leftEnd_eq_of_isCloser hcl, w.toPlanarMatching_val_apply]
      have hp : w.partnerPos i₀ = w.openPos b :=
        (congrArg w.partnerPos hclose).trans (w.partnerPos_closePos b)
      have hget₁ : w.toList[w.partnerPos i₀] = (DyckStep.U, b) :=
        (congrArg (fun j : Fin w.toList.length ↦ w.toList[j]) hp).trans (w.getElem_openPos b)
      have hres := congrArg Prod.snd hget₁
      exact hres

private theorem castPlanarMatching_ofPlanarMatching {α : Type*} [Fintype α]
    (x : TauCeti.PlanarMatching (2 * Fintype.card α)) (σ : Fin (Fintype.card α) ≃ α) :
    (ofPlanarMatching x σ).castPlanarMatching = x := by
  apply TauCeti.PlanarMatching.toDyckWord_injective
  rw [toDyckWord_castPlanarMatching, toDyckWord_ofPlanarMatching]

private theorem openOrderEquiv_ofPlanarMatching {α : Type*} [Fintype α]
    (x : TauCeti.PlanarMatching (2 * Fintype.card α)) (σ : Fin (Fintype.card α) ≃ α) :
    (ofPlanarMatching x σ).openOrderEquiv = σ := by
  ext r
  let w := ofPlanarMatching x σ
  have hx : w.castPlanarMatching = x := castPlanarMatching_ofPlanarMatching x σ
  let j : Fin (2 * Fintype.card α) := (openerOrderIso w.castPlanarMatching r).val
  have hj_eq : j = (openerOrderIso x r).val := congrArg (fun y ↦ (openerOrderIso y r).val) hx
  change (w.toList[Fin.cast w.length_toList.symm j]).2 = σ r
  have hget : w.toList[Fin.cast w.length_toList.symm j] = planarEntry x σ j := by
    change w.toList[(Fin.cast w.length_toList.symm j : ℕ)] = _
    simp only [Fin.val_cast]
    exact getElem_ofPlanarMatching x σ j.val (w.length_toList.symm ▸ j.isLt)
  rw [hget, hj_eq]
  dsimp only [planarEntry]
  have hop : IsOpener x (openerOrderIso x r).val :=
    mem_openerFinset_iff.mp (openerOrderIso x r).property
  have hsub : (⟨leftEnd x (openerOrderIso x r).val,
      mem_openerFinset_iff.mpr (isOpener_leftEnd x _)⟩ : openerFinset x) = openerOrderIso x r :=
    Subtype.ext (leftEnd_eq_of_isOpener hop)
  rw [hsub, (openerOrderIso x).symm_apply_apply]

/-- **Dyck--bijection decomposition**: every valid labeled Dyck word over a finite type `α`
corresponds uniquely to a Dyck word of semilength `Fintype.card α` together with a bijection
`Fin (Fintype.card α) ≃ α` recording the labels of the opening steps in increasing position
order. -/
noncomputable def equivDyckWordProdEquiv (α : Type*) [Fintype α] :
    LabeledDyckWord α ≃
      { d : DyckWord // d.semilength = Fintype.card α } × (Fin (Fintype.card α) ≃ α) where
  toFun w := (TauCeti.PlanarMatching.dyckWordEquiv (Fintype.card α) w.castPlanarMatching,
    w.openOrderEquiv)
  invFun p := ofPlanarMatching
    ((TauCeti.PlanarMatching.dyckWordEquiv (Fintype.card α)).symm p.1) p.2
  left_inv w := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact ofPlanarMatching_castPlanarMatching_openOrderEquiv w
  right_inv p := by
    rcases p with ⟨d, σ⟩
    dsimp only
    refine Prod.ext ?_ ?_
    · rw [castPlanarMatching_ofPlanarMatching, Equiv.apply_symm_apply]
    · exact openOrderEquiv_ofPlanarMatching _ σ

/-- First component of `equivDyckWordProdEquiv α w` is the unlabeled projection `w.toDyckWord`. -/
@[simp, grind =]
theorem equivDyckWordProdEquiv_fst_coe {α : Type*} [Fintype α] (w : LabeledDyckWord α) :
    (equivDyckWordProdEquiv α w).1.val = w.toDyckWord := by
  change (TauCeti.PlanarMatching.dyckWordEquiv (Fintype.card α) w.castPlanarMatching : DyckWord) =
    w.toDyckWord
  rw [TauCeti.PlanarMatching.coe_dyckWordEquiv_apply, w.toDyckWord_castPlanarMatching]

/-- Unlabeled projection of `(equivDyckWordProdEquiv α).symm p` recovers `p.1.1`. -/
@[simp, grind =]
theorem toDyckWord_equivDyckWordProdEquiv_symm {α : Type*} [Fintype α]
    (p : { d : DyckWord // d.semilength = Fintype.card α } × (Fin (Fintype.card α) ≃ α)) :
    ((equivDyckWordProdEquiv α).symm p).toDyckWord = p.1.val := by
  change (ofPlanarMatching
    ((TauCeti.PlanarMatching.dyckWordEquiv (Fintype.card α)).symm p.1) p.2).toDyckWord = p.1.val
  rw [toDyckWord_ofPlanarMatching, TauCeti.PlanarMatching.toDyckWord_dyckWordEquiv_symm_apply]

/-- The opening-order bijection `(equivDyckWordProdEquiv α w).2` enumerates labels in strictly
increasing order of `w.openPos`. -/
theorem strictMono_openPos_comp_equivDyckWordProdEquiv_snd {α : Type*} [Fintype α]
    (w : LabeledDyckWord α) :
    StrictMono (w.openPos ∘ (equivDyckWordProdEquiv α w).2) := by
  intro r₁ r₂ hr
  have hlt : (openerOrderIso w.castPlanarMatching r₁).val <
      (openerOrderIso w.castPlanarMatching r₂).val :=
    (openerOrderIso w.castPlanarMatching).strictMono hr
  change w.openPos (w.openOrderEquiv r₁) < w.openPos (w.openOrderEquiv r₂)
  rw [← w.cast_openPos_openOrderEquiv r₁, ← w.cast_openPos_openOrderEquiv r₂] at hlt
  exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)

/-- **Characterization of unlabeled projections**: over a finite type `α`, a list
`u : List DyckStep` is the step projection `w.toList.map Prod.fst` of some `w : LabeledDyckWord α`
if and only if `u` is the underlying list of a Dyck word of semilength `Fintype.card α`. -/
theorem exists_toDyckWord_eq_iff (α : Type*) [Fintype α] (u : List DyckStep) :
    (∃ w : LabeledDyckWord α, w.toList.map Prod.fst = u) ↔
      ∃ d : DyckWord, d.semilength = Fintype.card α ∧ d.toList = u := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.toDyckWord, w.semilength_toDyckWord, w.toList_toDyckWord⟩
  · rintro ⟨d, hsemi, rfl⟩
    refine ⟨(equivDyckWordProdEquiv α).symm (⟨d, hsemi⟩, (Fintype.equivFin α).symm), ?_⟩
    rw [← toList_toDyckWord, toDyckWord_equivDyckWordProdEquiv_symm]

/-- `Fintype` structure on `LabeledDyckWord α` for any finite label type `α`. -/
noncomputable instance instFintype {α : Type*} [Fintype α] : Fintype (LabeledDyckWord α) := by
  classical
  exact Fintype.ofEquiv _ (equivDyckWordProdEquiv α).symm

/-- **Factorial--Catalan enumeration**: the number of valid labeled Dyck words over a finite label
type `α` equals `(Fintype.card α).factorial * catalan (Fintype.card α)`. -/
theorem card_labeledDyckWord (α : Type*) [Fintype α] :
    Fintype.card (LabeledDyckWord α) =
      (Fintype.card α).factorial * catalan (Fintype.card α) := by
  classical
  rw [Fintype.card_congr (equivDyckWordProdEquiv α), Fintype.card_prod,
    DyckWord.card_dyckWord_semilength_eq_catalan,
    Fintype.card_equiv (Fintype.equivFin α).symm, Fintype.card_fin, Nat.mul_comm]

end Decomposition

/-! ### Small-size evaluations and explicit `Fin 2` separation -/

section Benchmarks

/-- Over the empty label type `Empty`, there is a unique valid labeled Dyck word (`0! * C_0 = 1`).
-/
theorem card_empty : Fintype.card (LabeledDyckWord Empty) = 1 := by
  rw [card_labeledDyckWord, Fintype.card_eq_zero, Nat.factorial_zero, catalan_zero]

/-- Over `Fin 1`, there is `1` valid labeled Dyck word (`1! * C_1 = 1`). -/
theorem card_fin_one : Fintype.card (LabeledDyckWord (Fin 1)) = 1 := by
  rw [card_labeledDyckWord, Fintype.card_fin, Nat.factorial_one, catalan_one]

/-- Over `Fin 2`, there are `4` valid labeled Dyck words (`2! * C_2 = 4`). -/
theorem card_fin_two : Fintype.card (LabeledDyckWord (Fin 2)) = 4 := by
  rw [card_labeledDyckWord, Fintype.card_fin, Nat.factorial_two, catalan_two]

/-- Over `Fin 3`, there are `30` valid labeled Dyck words (`3! * C_3 = 30`). -/
theorem card_fin_three : Fintype.card (LabeledDyckWord (Fin 3)) = 30 := by
  have hfac : (3 : ℕ).factorial = 6 := by decide
  rw [card_labeledDyckWord, Fintype.card_fin, hfac, catalan_three]

/-- Juxtaposed valid labeled Dyck word `[(U, 0), (D, 0), (U, 1), (D, 1)]` over `Fin 2`. -/
def juxtaposedFinTwo : LabeledDyckWord (Fin 2) where
  toList := [(DyckStep.U, 0), (DyckStep.D, 0), (DyckStep.U, 1), (DyckStep.D, 1)]
  nodup := by decide
  mem_toList s a := by cases s <;> fin_cases a <;> decide
  open_before_close := by decide
  not_interlaced i₁ j₁ i₂ j₂ a b h₁ h₂ h₃ hu₁ hu₂ hd₁ hd₂ := by
    have h01 : i₁.val < j₁.val := h₁
    have h12 : j₁.val < i₂.val := h₂
    have h23 : i₂.val < j₂.val := h₃
    have h34 : j₂.val < 4 := j₂.isLt
    have hj₁ : j₁ = ⟨1, by decide⟩ := Fin.ext (show j₁.val = 1 by omega)
    rw [hj₁] at hu₂
    exact absurd (Prod.mk.inj hu₂).1 (by decide)

/-- Underlying list of `LabeledDyckWord.juxtaposedFinTwo`. -/
@[simp, grind =]
theorem toList_juxtaposedFinTwo :
    juxtaposedFinTwo.toList =
      [(DyckStep.U, 0), (DyckStep.D, 0), (DyckStep.U, 1), (DyckStep.D, 1)] := (rfl)

/-- Nested valid labeled Dyck word `[(U, 0), (U, 1), (D, 1), (D, 0)]` over `Fin 2`. -/
def nestedFinTwo : LabeledDyckWord (Fin 2) where
  toList := [(DyckStep.U, 0), (DyckStep.U, 1), (DyckStep.D, 1), (DyckStep.D, 0)]
  nodup := by decide
  mem_toList s a := by cases s <;> fin_cases a <;> decide
  open_before_close := by decide
  not_interlaced i₁ j₁ i₂ j₂ a b h₁ h₂ h₃ hu₁ hu₂ hd₁ hd₂ := by
    have h01 : i₁.val < j₁.val := h₁
    have h12 : j₁.val < i₂.val := h₂
    have h23 : i₂.val < j₂.val := h₃
    have h34 : j₂.val < 4 := j₂.isLt
    have hi₁ : i₁ = ⟨0, by decide⟩ := Fin.ext (show i₁.val = 0 by omega)
    have hi₂ : i₂ = ⟨2, by decide⟩ := Fin.ext (show i₂.val = 2 by omega)
    rw [hi₁] at hu₁
    rw [hi₂] at hd₁
    have ha0 : (0 : Fin 2) = a := (Prod.mk.inj hu₁).2
    have ha1 : (1 : Fin 2) = a := (Prod.mk.inj hd₁).2
    exact absurd (ha0.trans ha1.symm) (by decide)

/-- Underlying list of `LabeledDyckWord.nestedFinTwo`. -/
@[simp, grind =]
theorem toList_nestedFinTwo :
    nestedFinTwo.toList =
      [(DyckStep.U, 0), (DyckStep.U, 1), (DyckStep.D, 1), (DyckStep.D, 0)] := (rfl)

/-- Explicit separation witness on `Fin 2`: `[(U, 0), (D, 0), (U, 1), (D, 1)]` and
`[(U, 0), (U, 1), (D, 1), (D, 0)]` are distinct elements of `LabeledDyckWord (Fin 2)`. -/
theorem juxtaposedFinTwo_ne_nestedFinTwo : juxtaposedFinTwo ≠ nestedFinTwo := by
  intro h
  have hlist : juxtaposedFinTwo.toList = nestedFinTwo.toList :=
    congrArg LabeledDyckWord.toList h
  rw [toList_juxtaposedFinTwo, toList_nestedFinTwo] at hlist
  exact absurd hlist (by decide)

end Benchmarks

end LabeledDyckWord

end
