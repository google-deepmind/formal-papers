module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GirthObstruction
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Order.Lattice.Nat

/-!
# Graphical Small-Cancellation Presentations

Defines abstract folded graphical small-cancellation presentations `Group.GraphicalPresentation`
equipped with deck-group symmetries, the associated presented group `PGroup`, Cayley word metric
`cayleyDist`, and canonical relator-graph vertex maps `embedVertex`.

## Main declarations

* `Group.flipLetter`, `Group.evalLetter`, `Group.evalWord`, `Group.invWord`: signed letters and
  words over an alphabet `S` evaluated in `FreeGroup S`.
* `Group.IsGraphWalk`, `Group.IsReducedWalk`, `Group.walkWord`: indexed graph walks and their
  label words.
* `Group.girth_lt_of_reduced_closed_walk`: any nontrivial reduced closed walk in a simple graph
  with `HasNoShortSimpleCycle adj g` has length strictly greater than `g`.
* `Group.GraphicalPresentation`: folded graphical presentation with deck symmetries and graphical
  small-cancellation parameter `smallCancFactor`.
* `Group.GraphicalPresentation.PGroup`, `Group.GraphicalPresentation.fg_PGroup`,
  `Group.GraphicalPresentation.cayleyDist`, `Group.GraphicalPresentation.embedVertex`.
-/

@[expose] public section

namespace Group

section WordsAndWalks

/-- Invert the orientation of a signed letter `(s, b) : S × Bool`. -/
def flipLetter {S : Type*} (a : S × Bool) : S × Bool := (a.1, !a.2)

/-- Definitional unfolding of `Group.flipLetter`. -/
theorem flipLetter_def {S : Type*} (a : S × Bool) : flipLetter a = (a.1, !a.2) := rfl

/-- `flipLetter` is an involution. -/
@[simp] theorem flipLetter_flipLetter {S : Type*} (a : S × Bool) :
    flipLetter (flipLetter a) = a := by
  cases a with | mk s b => cases b <;> rfl

/-- `flipLetter` has no fixed points. -/
theorem flipLetter_ne {S : Type*} (a : S × Bool) : flipLetter a ≠ a := by
  cases a with | mk s b => cases b <;> simp [flipLetter]

/-- Evaluate a signed letter in `FreeGroup S`. -/
def evalLetter {S : Type*} (a : S × Bool) : FreeGroup S :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

/-- Definitional unfolding of `Group.evalLetter`. -/
theorem evalLetter_def {S : Type*} (a : S × Bool) :
    evalLetter a = if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹ := rfl

/-- Evaluating a flipped letter yields the inverse in `FreeGroup S`. -/
@[simp] theorem evalLetter_flipLetter {S : Type*} (a : S × Bool) :
    evalLetter (flipLetter a) = (evalLetter a)⁻¹ := by
  cases a with | mk s b => cases b <;> simp [flipLetter, evalLetter]

/-- Evaluate a word of signed letters in `FreeGroup S`. -/
def evalWord {S : Type*} (w : List (S × Bool)) : FreeGroup S := (w.map evalLetter).prod

/-- Definitional unfolding of `Group.evalWord`. -/
theorem evalWord_def {S : Type*} (w : List (S × Bool)) :
    evalWord w = (w.map evalLetter).prod := rfl

/-- Empty word evaluates to `1`. -/
@[simp] theorem evalWord_nil {S : Type*} : evalWord ([] : List (S × Bool)) = 1 := rfl

/-- Single-letter word evaluates to `evalLetter`. -/
@[simp] theorem evalWord_singleton {S : Type*} (a : S × Bool) :
    evalWord [a] = evalLetter a := by
  simp [evalWord]

/-- `evalWord` turns list concatenation into group multiplication. -/
@[simp] theorem evalWord_append {S : Type*} (w₁ w₂ : List (S × Bool)) :
    evalWord (w₁ ++ w₂) = evalWord w₁ * evalWord w₂ := by
  simp [evalWord]

/-- Formal inverse of a word of signed letters. -/
def invWord {S : Type*} (w : List (S × Bool)) : List (S × Bool) :=
  (w.map flipLetter).reverse

/-- Definitional unfolding of `Group.invWord`. -/
theorem invWord_def {S : Type*} (w : List (S × Bool)) :
    invWord w = (w.map flipLetter).reverse := rfl

/-- Length of an inverted word. -/
@[simp] theorem invWord_length {S : Type*} (w : List (S × Bool)) :
    (invWord w).length = w.length := by
  simp [invWord]

/-- Evaluating `invWord w` yields `(evalWord w)⁻¹`. -/
@[simp] theorem evalWord_invWord {S : Type*} (w : List (S × Bool)) :
    evalWord (invWord w) = (evalWord w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons a t ih =>
    simp only [invWord, List.map_cons, List.reverse_cons, evalWord_append, evalWord_singleton,
      evalLetter_flipLetter]
    rw [show evalWord (t.map flipLetter).reverse = (evalWord t)⁻¹ from ih]
    simp [evalWord, mul_inv_rev]

/-- A word of signed letters is reduced if it contains no adjacent inverse pair. -/
def IsReducedWord {S : Type*} (w : List (S × Bool)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < w.length), w[i + 1] ≠ flipLetter w[i]

/-- Definitional unfolding of `Group.IsReducedWord`. -/
theorem isReducedWord_def {S : Type*} (w : List (S × Bool)) :
    IsReducedWord w = ∀ (i : ℕ) (h : i + 1 < w.length), w[i + 1] ≠ flipLetter w[i] := rfl

/-- A walk of length `L` in `(V, adj)` given by vertex sequence `p : Fin (L + 1) → V`. -/
def IsGraphWalk {V : Type*} (adj : V → V → Prop) {L : ℕ} (p : Fin (L + 1) → V) : Prop :=
  ∀ i : Fin L, adj (p i.castSucc) (p i.succ)

/-- Definitional unfolding of `Group.IsGraphWalk`. -/
theorem isGraphWalk_def {V : Type*} (adj : V → V → Prop) {L : ℕ} (p : Fin (L + 1) → V) :
    IsGraphWalk adj p = ∀ i : Fin L, adj (p i.castSucc) (p i.succ) := rfl

/-- A walk `p : Fin (L + 1) → V` is reduced (non-backtracking) if `p(i) ≠ p(i+2)`. -/
def IsReducedWalk {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) : Prop :=
  ∀ (i : ℕ) (h : i + 2 ≤ L), p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩

/-- Definitional unfolding of `Group.IsReducedWalk`. -/
theorem isReducedWalk_def {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) :
    IsReducedWalk p = ∀ (i : ℕ) (h : i + 2 ≤ L), p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩ := rfl

/-- Label word read along a walk `p : Fin (L + 1) → V`. -/
def walkWord {V S : Type*} (lbl : V → V → S × Bool) {L : ℕ} (p : Fin (L + 1) → V) :
    List (S × Bool) :=
  (List.finRange L).map fun i ↦ lbl (p i.castSucc) (p i.succ)

/-- Definitional unfolding of `Group.walkWord`. -/
theorem walkWord_def {V S : Type*} (lbl : V → V → S × Bool) {L : ℕ} (p : Fin (L + 1) → V) :
    walkWord lbl p = (List.finRange L).map fun i ↦ lbl (p i.castSucc) (p i.succ) := rfl

/-- Length of `walkWord` equals the walk length `L`. -/
@[simp] theorem walkWord_length {V S : Type*} (lbl : V → V → S × Bool) {L : ℕ}
    (p : Fin (L + 1) → V) : (walkWord lbl p).length = L := by
  simp [walkWord]

/-- Reverse of a walk `p : Fin (L + 1) → V`. -/
def walkRev {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) : Fin (L + 1) → V :=
  fun i ↦ p ⟨L - i.val, by omega⟩

/-- Definitional unfolding of `Group.walkRev`. -/
theorem walkRev_apply {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) (i : Fin (L + 1)) :
    walkRev p i = p ⟨L - i.val, by omega⟩ := rfl

/-- Reversing a walk in a symmetric graph yields a walk. -/
theorem isGraphWalk_walkRev {V : Type*} {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {L : ℕ} {p : Fin (L + 1) → V} (hp : IsGraphWalk adj p) :
    IsGraphWalk adj (walkRev p) := by
  intro i
  have h1 := hp ⟨L - 1 - i.val, by omega⟩
  have heq1 : (⟨L - 1 - i.val, by omega⟩ : Fin L).castSucc =
      (⟨L - (i.val + 1), by omega⟩ : Fin (L + 1)) :=
    Fin.ext (by simp; omega)
  have heq2 : (⟨L - 1 - i.val, by omega⟩ : Fin L).succ = (⟨L - i.val, by omega⟩ : Fin (L + 1)) :=
    Fin.ext (by simp; omega)
  rw [heq1, heq2] at h1
  exact hsym _ _ h1

/-- Label word of a reversed walk is `invWord` of the original label word. -/
theorem walkWord_walkRev {V S : Type*} {adj : V → V → Prop} {lbl : V → V → S × Bool}
    (hlbl : ∀ u v, adj u v → lbl v u = flipLetter (lbl u v))
    {L : ℕ} {p : Fin (L + 1) → V} (hp : IsGraphWalk adj p) :
    walkWord lbl (walkRev p) = invWord (walkWord lbl p) := by
  apply List.ext_getElem
  · simp [walkWord, invWord]
  · intro i h1 h2
    simp only [walkWord, invWord, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.length_map, List.length_finRange, Fin.cast_mk]
    have hi : i < L := by simpa [walkWord] using h1
    have hstep := hp ⟨L - 1 - i, by omega⟩
    have hflip := hlbl _ _ hstep
    have heq1 : walkRev p (⟨i, hi⟩ : Fin L).castSucc =
        p (⟨L - 1 - i, by omega⟩ : Fin L).succ := by
      simp only [walkRev, Fin.castSucc_mk, Fin.succ_mk]
      congr 1; apply Fin.ext; dsimp only; omega
    have heq2 : walkRev p (⟨i, hi⟩ : Fin L).succ =
        p (⟨L - 1 - i, by omega⟩ : Fin L).castSucc := by
      simp only [walkRev, Fin.castSucc_mk, Fin.succ_mk]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [heq1, heq2, hflip]

/-- Concatenation of two walks `p₁` (length `L₁`) and `p₂` (length `L₂`). -/
def walkAppend {V : Type*} {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → V) (p₂ : Fin (L₂ + 1) → V) :
    Fin (L₁ + L₂ + 1) → V :=
  fun i ↦ if h : i.val ≤ L₁ then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - L₁, by omega⟩

/-- Concatenation of compatible walks is a walk. -/
theorem isGraphWalk_walkAppend {V : Type*} {adj : V → V → Prop} {L₁ L₂ : ℕ}
    {p₁ : Fin (L₁ + 1) → V} {p₂ : Fin (L₂ + 1) → V}
    (hp₁ : IsGraphWalk adj p₁) (hp₂ : IsGraphWalk adj p₂)
    (hmatch : p₁ (Fin.last L₁) = p₂ 0) :
    IsGraphWalk adj (walkAppend p₁ p₂) := by
  intro i
  dsimp only [walkAppend]
  by_cases h1 : i.val < L₁
  · have h2 : i.val ≤ L₁ := by omega
    have h3 : i.val + 1 ≤ L₁ := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, h2, h3, ↓reduceDIte]
    exact hp₁ ⟨i.val, h1⟩
  · have h3 : ¬ (i.val + 1 ≤ L₁) := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, h3, ↓reduceDIte]
    by_cases h2 : i.val ≤ L₁
    · have heq : i.val = L₁ := by omega
      simp only [h2, ↓reduceDIte]
      have hstart : p₁ ⟨i.val, by omega⟩ = p₂ ⟨0, by omega⟩ := by
        simpa [Fin.last, heq] using hmatch
      rw [hstart]
      have hstep := hp₂ ⟨0, by omega⟩
      have hidx : (⟨i.val + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) = (⟨0, by omega⟩ : Fin L₂).succ :=
        Fin.ext (by simp; omega)
      rw [hidx]
      exact hstep
    · simp only [h2, ↓reduceDIte]
      have hstep := hp₂ ⟨i.val - L₁, by omega⟩
      have hidx1 : (⟨i.val - L₁, by omega⟩ : Fin (L₂ + 1)) =
          (⟨i.val - L₁, by omega⟩ : Fin L₂).castSucc := Fin.ext rfl
      have hidx2 : (⟨i.val + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) =
          (⟨i.val - L₁, by omega⟩ : Fin L₂).succ := Fin.ext (by simp; omega)
      rw [hidx1, hidx2]
      exact hstep

/-- Label word of a concatenated walk is the concatenation of label words. -/
theorem walkWord_walkAppend {V S : Type*} (lbl : V → V → S × Bool) {L₁ L₂ : ℕ}
    (p₁ : Fin (L₁ + 1) → V) (p₂ : Fin (L₂ + 1) → V) (hmatch : p₁ (Fin.last L₁) = p₂ 0) :
    walkWord lbl (walkAppend p₁ p₂) = walkWord lbl p₁ ++ walkWord lbl p₂ := by
  apply List.ext_getElem
  · simp [walkWord]
  · intro i h1 h2
    have hi : i < L₁ + L₂ := by simpa [walkWord] using h1
    simp only [walkWord, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases hlt : i < L₁
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, walkAppend,
        Fin.castSucc_mk, Fin.succ_mk, show i ≤ L₁ by omega, show i + 1 ≤ L₁ by omega, ↓reduceDIte]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
        Fin.cast_mk, walkAppend, Fin.castSucc_mk, Fin.succ_mk, show ¬ (i + 1 ≤ L₁) by omega,
        ↓reduceDIte]
      by_cases hle : i ≤ L₁
      · have heq : i = L₁ := by omega
        simp only [hle, ↓reduceDIte]
        have hstart : p₁ ⟨i, by omega⟩ = p₂ ⟨i - L₁, by omega⟩ := by
          simpa [Fin.last, heq] using hmatch
        rw [hstart]
        congr 2; exact Fin.ext (by simp; omega)
      · simp only [hle, ↓reduceDIte]
        congr 2; exact Fin.ext (by simp; omega)

/-- Subwalk of `p : Fin (L + 1) → V` starting at index `a` of length `m` (`a + m ≤ L`). -/
def walkSub {V : Type*} {L : ℕ} (p : Fin (L + 1) → V) (a m : ℕ) (h : a + m ≤ L) :
    Fin (m + 1) → V :=
  fun i ↦ p ⟨a + i.val, by omega⟩

/-- A subwalk of a walk is a walk. -/
theorem isGraphWalk_walkSub {V : Type*} {adj : V → V → Prop} {L : ℕ}
    {p : Fin (L + 1) → V} (hp : IsGraphWalk adj p) (a m : ℕ) (h : a + m ≤ L) :
    IsGraphWalk adj (walkSub p a m h) := by
  intro i
  have hstep := hp ⟨a + i.val, by omega⟩
  simpa [walkSub, Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc] using hstep

/-- A subwalk of a reduced walk is reduced. -/
theorem isReducedWalk_walkSub {V : Type*} {L : ℕ} {p : Fin (L + 1) → V}
    (hp : IsReducedWalk p) (a m : ℕ) (h : a + m ≤ L) :
    IsReducedWalk (walkSub p a m h) := by
  intro i hi
  have := hp (a + i) (by omega)
  simpa [walkSub, Nat.add_assoc] using this

/-- Every nontrivial reduced closed walk in a simple graph with `HasNoShortSimpleCycle adj g` has
length strictly greater than `g`. -/
theorem girth_lt_of_reduced_closed_walk {V : Type*} {adj : V → V → Prop}
    (hirr : ∀ u, ¬ adj u u) {g : ℕ} (hgirth : HasNoShortSimpleCycle adj g) :
    ∀ (L : ℕ) (p : Fin (L + 1) → V),
      0 < L → IsGraphWalk adj p → IsReducedWalk p → p 0 = p (Fin.last L) → g < L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro p hLpos hwalk hred hclosed
    have hL3 : 3 ≤ L := by
      by_contra hlt
      have hcases : L = 1 ∨ L = 2 := by omega
      rcases hcases with rfl | rfl
      · have h01 := hwalk ⟨0, by omega⟩
        exact hirr (p 0) (by simpa [Fin.last] using hclosed ▸ h01)
      · exact hred 0 le_rfl (by simpa [Fin.last] using hclosed)
    by_cases hsimple : Function.Injective (fun i : Fin L ↦ p i.castSucc)
    · by_contra hle
      push Not at hle
      refine hgirth L (fun i : Fin L ↦ p i.castSucc) hL3 hle hsimple (fun i ↦ ?_)
      by_cases hlast : i.val + 1 < L
      · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hstep := hwalk i
        have hidx : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L).castSucc = i.succ := by
          apply Fin.ext; simp [hmod]
        rw [hidx]
        exact hstep
      · have heq : i.val + 1 = L := by omega
        have hmod : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
        have hstep := hwalk i
        have hsucc : p i.succ = p 0 := by
          have : i.succ = Fin.last L := Fin.ext (by simp [Fin.last, heq])
          rw [this, ← hclosed]
        simpa [hmod, Fin.castSucc_mk] using hsucc ▸ hstep
    · rw [Function.Injective] at hsimple
      push Not at hsimple
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hsimple
      have hlt_or : i.val < j.val ∨ j.val < i.val := by
        have : i.val ≠ j.val := fun h ↦ hij_ne (Fin.ext h)
        omega
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij_eq.symm hij_ne.symm hlt_or.symm (hlt_or.resolve_left hlt)
      let m := j.val - i.val
      have hm_pos : 0 < m := by omega
      have hm_lt : m < L := by omega
      let q : Fin (m + 1) → V := walkSub p i.val m (by omega)
      have hq_walk : IsGraphWalk adj q := isGraphWalk_walkSub hwalk i.val m (by omega)
      have hq_red : IsReducedWalk q := isReducedWalk_walkSub hred i.val m (by omega)
      have hq_closed : q 0 = q (Fin.last m) := by
        dsimp only [q, walkSub, Fin.last]
        have h1 : (⟨i.val + (0 : Fin (m + 1)).val, by omega⟩ : Fin (L + 1)) = i.castSucc :=
          Fin.ext (by simp)
        have h2 : (⟨i.val + m, by omega⟩ : Fin (L + 1)) = j.castSucc :=
          Fin.ext (by simp [m]; omega)
        rw [h1, h2]
        exact hij_eq
      exact (ih m hm_lt q hm_pos hq_walk hq_red hq_closed).trans hm_lt

/-- Existence of a walk from `u` to `v` given `Relation.ReflTransGen adj u v`. -/
theorem exists_walk_of_reflTransGen {V : Type*} {adj : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen adj u v) :
    ∃ (L : ℕ) (p : Fin (L + 1) → V), IsGraphWalk adj p ∧ p 0 = u ∧ p (Fin.last L) = v := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ u, fun i ↦ Fin.elim0 i, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, p, hp, h0, hL⟩
    let p' : Fin (L + 1 + 1) → V := walkAppend p (fun i : Fin 2 ↦ if i.val = 0 then b else c)
    have hstep : IsGraphWalk adj (fun i : Fin 2 ↦ if i.val = 0 then b else c) := by
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hbc
    refine ⟨L + 1, p', isGraphWalk_walkAppend hp hstep (by simpa using hL), ?_, ?_⟩
    · simp [p', walkAppend, h0]
    · simp [p', walkAppend, Fin.last]

end WordsAndWalks

section GraphicalPresentationDef

/-- A folded graphical small-cancellation presentation over alphabet `S`, equipped with a
label-preserving deck symmetry group on each relator graph. -/
structure GraphicalPresentation (S : Type) where
  /-- Index type for relator graphs. -/
  Rel : Type
  /-- Vertex type of each relator graph. -/
  V : Rel → Type
  /-- Finiteness of each relator graph. -/
  [fintypeV : ∀ r, Fintype (V r)]
  /-- Decidable equality on vertices of each relator graph. -/
  [decEqV : ∀ r, DecidableEq (V r)]
  /-- Each relator graph is nonempty. -/
  nonemptyV : ∀ r, Nonempty (V r)
  /-- Adjacency relation on each relator graph. -/
  adj : ∀ r, V r → V r → Prop
  /-- Decidability of adjacency. -/
  [decAdj : ∀ r, DecidableRel (adj r)]
  /-- Symmetry of adjacency. -/
  symm : ∀ r u v, adj r u v → adj r v u
  /-- Irreflexivity of adjacency. -/
  irrefl : ∀ r u, ¬ adj r u u
  /-- Each relator graph is connected. -/
  connected : ∀ r (u v : V r), Relation.ReflTransGen (adj r) u v
  /-- Oriented edge labeling over signed letters `S × Bool`. -/
  lbl : ∀ r, V r → V r → S × Bool
  /-- Reversing an edge flips its letter orientation. -/
  lbl_symm : ∀ r u v, adj r u v → lbl r v u = flipLetter (lbl r u v)
  /-- Foldedness: distinct edges out of a vertex carry distinct labels. -/
  folded : ∀ r u v₁ v₂, adj r u v₁ → adj r u v₂ → lbl r u v₁ = lbl r u v₂ → v₁ = v₂
  /-- Deck symmetry group of each relator graph. -/
  Deck : Rel → Type
  /-- Group structure on each deck group. -/
  [groupDeck : ∀ r, Group (Deck r)]
  /-- Action of `Deck r` on `V r`. -/
  act : ∀ r, Deck r → V r → V r
  /-- Identity deck transformation acts trivially. -/
  act_one : ∀ r v, act r 1 v = v
  /-- Deck action is multiplicative. -/
  act_mul : ∀ r τ₁ τ₂ v, act r (τ₁ * τ₂) v = act r τ₁ (act r τ₂ v)
  /-- Deck transformations preserve adjacency. -/
  act_adj : ∀ r τ u v, adj r u v → adj r (act r τ u) (act r τ v)
  /-- Deck transformations preserve edge labels. -/
  act_lbl : ∀ r τ u v, adj r u v → lbl r (act r τ u) (act r τ v) = lbl r u v
  /-- Lower bound on the length of nontrivial reduced closed walks in `V r`. -/
  girth : Rel → ℕ
  /-- Every relator girth bound is positive. -/
  girth_pos : ∀ r, 0 < girth r
  /-- Every nontrivial reduced closed walk in `V r` has length at least `girth r`. -/
  girth_le : ∀ r (L : ℕ) (p : Fin (L + 1) → V r),
    0 < L → IsGraphWalk (adj r) p → IsReducedWalk p → p 0 = p (Fin.last L) → girth r ≤ L
  /-- Small-cancellation denominator `K` (corresponding to `C'(1/K)`). -/
  smallCancFactor : ℕ
  /-- Graphical `C'(1/K)` condition modulo deck symmetries: two reduced walks with the same label
  word either differ by a deck symmetry or satisfy `K * L < min (girth r₁) (girth r₂)`. -/
  smallCanc : ∀ r₁ r₂ (L : ℕ) (p₁ : Fin (L + 1) → V r₁) (p₂ : Fin (L + 1) → V r₂),
    IsGraphWalk (adj r₁) p₁ → IsGraphWalk (adj r₂) p₂ →
    IsReducedWalk p₁ → IsReducedWalk p₂ →
    walkWord (lbl r₁) p₁ = walkWord (lbl r₂) p₂ →
    (∃ (h : r₁ = r₂) (τ : Deck r₁), h ▸ p₂ 0 = act r₁ τ (p₁ 0)) ∨
      smallCancFactor * L < min (girth r₁) (girth r₂)

attribute [instance] GraphicalPresentation.fintypeV
attribute [instance] GraphicalPresentation.decEqV
attribute [instance] GraphicalPresentation.decAdj
attribute [instance] GraphicalPresentation.groupDeck

namespace GraphicalPresentation

variable {S : Type} (P : GraphicalPresentation S)

/-- Two walks in a folded relator graph with the same starting vertex and same label word coincide
at every vertex. -/
theorem walk_eq_of_same_word_start {r : P.Rel} {L : ℕ}
    {p₁ p₂ : Fin (L + 1) → P.V r}
    (h1 : IsGraphWalk (P.adj r) p₁) (h2 : IsGraphWalk (P.adj r) p₂)
    (h0 : p₁ 0 = p₂ 0) (hw : walkWord (P.lbl r) p₁ = walkWord (P.lbl r) p₂) :
    p₁ = p₂ := by
  funext ⟨i, hi⟩
  induction i with
  | zero => exact h0
  | succ m ih =>
    have hprev : p₁ ⟨m, by omega⟩ = p₂ ⟨m, by omega⟩ := ih (by omega)
    have hlen1 : m < (walkWord (P.lbl r) p₁).length := by simp [walkWord]; omega
    have hlen2 : m < (walkWord (P.lbl r) p₂).length := by simp [walkWord]; omega
    have hget : (walkWord (P.lbl r) p₁)[m]'hlen1 = (walkWord (P.lbl r) p₂)[m]'hlen2 := by
      simp [hw]
    simp only [walkWord, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      Fin.castSucc_mk, Fin.succ_mk] at hget
    rw [hprev] at hget
    have ha1 : P.adj r (p₂ ⟨m, by omega⟩) (p₁ ⟨m + 1, hi⟩) := by
      have := h1 ⟨m, by omega⟩
      simpa [Fin.castSucc_mk, Fin.succ_mk, hprev] using this
    have ha2 : P.adj r (p₂ ⟨m, by omega⟩) (p₂ ⟨m + 1, hi⟩) := h2 ⟨m, by omega⟩
    exact P.folded r _ _ _ ha1 ha2 hget

/-- In a folded relator graph, a walk is reduced iff its label word is reduced. -/
theorem isReducedWalk_iff_isReducedWord {r : P.Rel} {L : ℕ}
    {p : Fin (L + 1) → P.V r} (hp : IsGraphWalk (P.adj r) p) :
    IsReducedWalk p ↔ IsReducedWord (walkWord (P.lbl r) p) := by
  constructor
  · intro hred i hi heq
    have hiL : i + 1 < L := by simpa [walkWord] using hi
    simp only [walkWord, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      Fin.castSucc_mk, Fin.succ_mk] at heq
    have h1 := hp ⟨i, by omega⟩
    have h2 := hp ⟨i + 1, hiL⟩
    have hflip : P.lbl r (p ⟨i + 1, by omega⟩) (p ⟨i, by omega⟩) =
        flipLetter (P.lbl r (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) :=
      P.lbl_symm r _ _ h1
    have hsame := P.folded r (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) (p ⟨i, by omega⟩)
      h2 (P.symm r _ _ h1) (heq.trans hflip.symm)
    exact hred i (by omega) hsame.symm
  · intro hred i hi heq
    have h1 := hp ⟨i, by omega⟩
    have h2 := hp ⟨i + 1, by omega⟩
    have hflip : P.lbl r (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) =
        flipLetter (P.lbl r (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) := by
      rw [← heq]
      exact P.lbl_symm r _ _ h1
    have hne := hred i (by simp [walkWord]; omega)
    simp only [walkWord, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      Fin.castSucc_mk, Fin.succ_mk] at hne
    exact hne hflip

/-- Set of relator words in `FreeGroup S` read along all closed walks in relator graphs of `P`. -/
def relatorWords : Set (FreeGroup S) :=
  {w | ∃ (r : P.Rel) (L : ℕ) (p : Fin (L + 1) → P.V r),
    IsGraphWalk (P.adj r) p ∧ p 0 = p (Fin.last L) ∧ w = evalWord (walkWord (P.lbl r) p)}

/-- Definitional unfolding of `GraphicalPresentation.relatorWords`. -/
theorem relatorWords_def : P.relatorWords =
    {w | ∃ (r : P.Rel) (L : ℕ) (p : Fin (L + 1) → P.V r),
      IsGraphWalk (P.adj r) p ∧ p 0 = p (Fin.last L) ∧
        w = evalWord (walkWord (P.lbl r) p)} := rfl

/-- The presented group `G(P) = FreeGroup S / ⟨⟨relatorWords⟩⟩`. -/
abbrev PGroup : Type := FreeGroup S ⧸ Subgroup.normalClosure P.relatorWords

/-- Canonical quotient homomorphism `FreeGroup S →* P.PGroup`. -/
def mkQuot : FreeGroup S →* P.PGroup := QuotientGroup.mk' _

/-- Evaluate a word of signed letters in `P.PGroup`. -/
def evalGroup (w : List (S × Bool)) : P.PGroup := P.mkQuot (evalWord w)

/-- Definitional unfolding of `GraphicalPresentation.evalGroup`. -/
theorem evalGroup_def (w : List (S × Bool)) :
    P.evalGroup w = P.mkQuot (evalWord w) := rfl

/-- Empty word evaluates to `1` in `P.PGroup`. -/
@[simp] theorem evalGroup_nil : P.evalGroup [] = 1 := by
  simp [evalGroup]

/-- Concatenation in `P.evalGroup`. -/
@[simp] theorem evalGroup_append (w₁ w₂ : List (S × Bool)) :
    P.evalGroup (w₁ ++ w₂) = P.evalGroup w₁ * P.evalGroup w₂ := by
  simp [evalGroup]

/-- Inverse word in `P.evalGroup`. -/
@[simp] theorem evalGroup_invWord (w : List (S × Bool)) :
    P.evalGroup (invWord w) = (P.evalGroup w)⁻¹ := by
  simp [evalGroup]

/-- Every closed walk in a relator graph evaluates to `1` in `P.PGroup`. -/
theorem evalGroup_eq_one_of_closed_walk {r : P.Rel} {L : ℕ} {p : Fin (L + 1) → P.V r}
    (hp : IsGraphWalk (P.adj r) p) (hclosed : p 0 = p (Fin.last L)) :
    P.evalGroup (walkWord (P.lbl r) p) = 1 := by
  rw [evalGroup_def, mkQuot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨r, L, p, hp, hclosed, rfl⟩

/-- When the generating alphabet `S` is finite, `P.PGroup` is finitely generated. -/
theorem fg_PGroup [Finite S] : Group.FG P.PGroup := by
  let gens : Set P.PGroup := Set.range (fun s : S ↦ P.mkQuot (FreeGroup.of s))
  rw [Group.fg_iff]
  refine ⟨gens, ?_, Set.finite_range _⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  refine FreeGroup.induction_on (motive := fun y ↦ P.mkQuot y ∈ Subgroup.closure gens) w
    (by simp) (fun s ↦ ?_) (fun s _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · exact Subgroup.subset_closure ⟨s, rfl⟩
  · rw [map_inv]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨s, rfl⟩)
  · rw [map_mul]
    exact Subgroup.mul_mem _ ha hb

/-- Cayley adjacency in `P.PGroup` with respect to `S ∪ S⁻¹`. -/
def cayleyAdj (g h : P.PGroup) : Prop :=
  ∃ a : S × Bool, h = g * P.mkQuot (evalLetter a)

/-- Cayley word distance in `P.PGroup`. -/
noncomputable def cayleyDist (g h : P.PGroup) : ℕ :=
  sInf {L : ℕ | ∃ w : List (S × Bool), w.length = L ∧ h = g * P.evalGroup w}

/-- Every element of `P.PGroup` is represented by some word in `S × Bool`. -/
theorem exists_word_evalGroup (g : P.PGroup) :
    ∃ w : List (S × Bool), P.evalGroup w = g := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ g
  refine FreeGroup.induction_on (motive := fun y ↦ ∃ w, P.evalGroup w = P.mkQuot y) x
    ⟨[], by simp⟩ (fun s ↦ ⟨[(s, true)], by simp [evalGroup, evalLetter]⟩)
    (fun s _ ↦ ⟨[(s, false)], by simp [evalGroup, evalLetter]⟩)
    (fun a b ⟨wa, hwa⟩ ⟨wb, hwb⟩ ↦ ⟨wa ++ wb, by simp [hwa, hwb]⟩)

/-- Canonical vertex map `V r → P.PGroup` anchored at `v₀ ↦ 1`. -/
noncomputable def embedVertex (r : P.Rel) (v₀ v : P.V r) : P.PGroup :=
  let h := exists_walk_of_reflTransGen (P.connected r v₀ v)
  P.evalGroup (walkWord (P.lbl r) h.choose_spec.choose)

/-- `embedVertex r v₀ v` equals `P.evalGroup (walkWord (P.lbl r) p)` for ANY walk `p` from `v₀`
to `v`. -/
theorem embedVertex_eq_of_walk {r : P.Rel} {v₀ v : P.V r} {L : ℕ} {p : Fin (L + 1) → P.V r}
    (hp : IsGraphWalk (P.adj r) p) (h0 : p 0 = v₀) (hL : p (Fin.last L) = v) :
    P.embedVertex r v₀ v = P.evalGroup (walkWord (P.lbl r) p) := by
  unfold embedVertex
  generalize_proofs hconn
  have hspec := hconn.choose_spec.choose_spec
  set L₀ := hconn.choose
  let q : Fin (L₀ + 1) → P.V r := hconn.choose_spec.choose
  obtain ⟨hq_walk, hq0, hqL⟩ : IsGraphWalk (P.adj r) q ∧ q 0 = v₀ ∧ q (Fin.last L₀) = v := hspec
  let qrev := walkRev q
  have hqrev_walk : IsGraphWalk (P.adj r) qrev := isGraphWalk_walkRev (P.symm r) hq_walk
  have hmatch : p (Fin.last L) = qrev 0 := by
    simp only [qrev, walkRev, Fin.val_zero, Nat.sub_zero]
    exact hL.trans hqL.symm
  let loop := walkAppend p qrev
  have hloop_walk : IsGraphWalk (P.adj r) loop := isGraphWalk_walkAppend hp hqrev_walk hmatch
  have hloop_closed : loop 0 = loop (Fin.last (L + L₀)) := by
    dsimp only [loop, walkAppend, Fin.last]
    by_cases hL₀ : L₀ = 0
    · have hle : L + L₀ ≤ L := by omega
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, hle]
      have hidx : (⟨L + L₀, by omega⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hidx]
      have h00 : q 0 = q (Fin.last L₀) := congrArg q (Fin.ext (by simp [Fin.last, hL₀]))
      exact h0.trans (hq0.symm.trans (h00.trans (hqL.trans hL.symm)))
    · have hnot : ¬ (L + L₀ ≤ L) := by omega
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, hnot, qrev, walkRev]
      have hidx : (⟨L₀ - (L + L₀ - L), by omega⟩ : Fin (L₀ + 1)) = 0 := Fin.ext (by simp)
      rw [hidx]
      exact h0.trans hq0.symm
  have h1 := P.evalGroup_eq_one_of_closed_walk hloop_walk hloop_closed
  rw [walkWord_walkAppend (P.lbl r) p qrev hmatch, evalGroup_append,
    walkWord_walkRev (P.lbl_symm r) hq_walk, evalGroup_invWord] at h1
  exact (mul_inv_eq_one.mp h1).symm

/-- Anchored vertex maps to `1`. -/
@[simp] theorem embedVertex_self (r : P.Rel) (v₀ : P.V r) : P.embedVertex r v₀ v₀ = 1 := by
  have h := P.embedVertex_eq_of_walk (r := r) (v₀ := v₀) (v := v₀) (L := 0)
    (p := fun _ ↦ v₀) (fun i ↦ Fin.elim0 i) rfl rfl
  simpa [walkWord] using h

/-- Adjacent vertices in `V r` differ by the label of their connecting edge in `P.PGroup`. -/
theorem embedVertex_step {r : P.Rel} (v₀ : P.V r) {u v : P.V r} (huv : P.adj r u v) :
    P.embedVertex r v₀ v = P.embedVertex r v₀ u * P.mkQuot (evalLetter (P.lbl r u v)) := by
  obtain ⟨L, p, hp, h0, hL⟩ := exists_walk_of_reflTransGen (P.connected r v₀ u)
  let edge : Fin 2 → P.V r := fun i ↦ if i.val = 0 then u else v
  have hedge : IsGraphWalk (P.adj r) edge := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact huv
  have hmatch : p (Fin.last L) = edge 0 := by simpa [edge] using hL
  have h1 := P.embedVertex_eq_of_walk hp h0 hL
  have h2 := P.embedVertex_eq_of_walk (v₀ := v₀) (v := v)
    (isGraphWalk_walkAppend hp hedge hmatch)
    (by simp [walkAppend, h0]) (by simp [walkAppend, Fin.last, edge])
  rw [h2, h1, walkWord_walkAppend (P.lbl r) p edge hmatch, evalGroup_append]
  congr 1
  simp [walkWord, List.finRange_succ, edge, evalGroup]

/-- Deck automorphisms preserve `embedVertex`. -/
theorem embedVertex_act {r : P.Rel} (τ : P.Deck r) (v₀ v : P.V r) :
    P.embedVertex r (P.act r τ v₀) (P.act r τ v) = P.embedVertex r v₀ v := by
  obtain ⟨L, p, hp, h0, hL⟩ := exists_walk_of_reflTransGen (P.connected r v₀ v)
  let p' : Fin (L + 1) → P.V r := fun i ↦ P.act r τ (p i)
  have hp' : IsGraphWalk (P.adj r) p' := fun i ↦ P.act_adj r τ _ _ (hp i)
  rw [P.embedVertex_eq_of_walk hp' (by simp [p', h0]) (by simp [p', hL]),
    P.embedVertex_eq_of_walk hp h0 hL]
  congr 1
  apply List.ext_getElem
  · simp [walkWord]
  · intro i h1 _
    have hi : i < L := by simpa [walkWord] using h1
    simp only [walkWord, List.getElem_map, List.getElem_finRange, Fin.cast_mk, p']
    exact P.act_lbl r τ _ _ (hp ⟨i, hi⟩)

end GraphicalPresentation

end GraphicalPresentationDef

end Group
