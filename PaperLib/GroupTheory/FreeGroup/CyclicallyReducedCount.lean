module

public import PaperLib.GroupTheory.FreeGroup.CentralTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
public import TauCeti.GroupTheory.ProperPower

import PaperLib.GroupTheory.Equations.PowerEquation
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic

/-!
# Cyclically Reduced Word Counting, Cyclic Closures, and Power-Free Words

This module develops counting formulas for cyclically reduced spheres and balls in finitely
generated free groups `FreeGroup α`, cyclic rotations and symmetric closures of relator lists,
and the combinatorial characterization of power-free cyclically reduced words.

## Main declarations

- `FreeGroup.cycWordSphere`, `FreeGroup.cycWordSphereFinset`, `FreeGroup.cycWordBallFinset`:
  spheres and length-interval balls of cyclically reduced elements in `FreeGroup α`.
- `FreeGroup.card_cycWordSphereFinset_zero`, `FreeGroup.card_cycWordSphereFinset_one`,
  `FreeGroup.card_cycWordSphereFinset_two`, `FreeGroup.card_cycWordSphereFinset_succ_succ`,
  `FreeGroup.card_cycWordSphereFinset_int`, `FreeGroup.card_cycWordSphereFinset`,
  `FreeGroup.card_cycWordSphereFinset_nat`: Rivin's exact formula
  $(2r - 1)^\ell + 1 + (r - 1)(1 + (-1)^\ell)$ ($\ell \ge 1$, $r \ge 1$) for cyclically reduced
  sphere cardinalities and its mismatch at $\ell = 0$.
- `FreeGroup.pow_le_card_cycWordSphereFinset`, `FreeGroup.card_cycWordSphereFinset_le_pow_add`,
  `FreeGroup.card_cycWordSphereFinset_le_two_mul_pow`, `FreeGroup.pow_le_card_cycWordBallFinset`,
  `FreeGroup.card_cycWordSphereFinset_filter_prefix_ge`,
  `FreeGroup.card_cycWordSphereFinset_filter_prefix_eq_one`,
  `FreeGroup.card_cycWordSphereFinset_filter_prefix_ge_real`: upper and lower bounds on
  cyclically reduced spheres, balls, and prefix-sharing subsets.
- `FreeGroup.cyclicRotate`, `FreeGroup.cyclicSymmFinset`: left cyclic rotation and the finite
  symmetrized cyclic closure $W^S$ of a list of words in `FreeGroup α`.
- `FreeGroup.IsCyclicallyReduced.cyclicRotate_ne_inv_cyclicRotate`,
  `FreeGroup.IsCyclicallyReduced.card_cyclicSymmFinset_singleton_eq_iff`,
  `FreeGroup.IsCyclicallyReduced.card_cyclicSymmFinset_singleton_lt_iff`: characterization of
  non-identity power-free cyclically reduced words via $|(w)^S| = 2|w|$, together with the
  empty-word counterexample and witnesses on `FreeGroup (Fin 2)`.

## References

* Alex Bishop, Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented
  Groups*, arXiv:2002.07356 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace FreeGroup

section ListWordHelpers

variable {α : Type*}

private lemma isCyclicallyReduced_of_ne_nil {L : List (α × Bool)} (hred : IsReduced L)
    (hne : L ≠ []) :
    IsCyclicallyReduced L ↔ L.getLast hne ≠ ((L.head hne).1, !(L.head hne).2) := by
  rw [isCyclicallyReduced_iff, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]
  refine ⟨fun h heq ↦ ?_, fun h ↦ ⟨hred, fun a ha b hb hab ↦ ?_⟩⟩
  · simp only [Option.mem_some_iff] at h
    have hfst : (L.getLast hne).1 = (L.head hne).1 := by simp [heq]
    have h2 := h.2 _ rfl _ rfl hfst
    rw [heq] at h2
    cases (L.head hne).2 <;> simp at h2
  · simp only [Option.mem_some_iff] at ha hb
    subst ha hb
    by_contra h2
    apply h
    refine Prod.ext hab ?_
    cases hb2 : (L.head hne).2 <;> cases hl2 : (L.getLast hne).2 <;> simp_all

private lemma isReduced_cons_append_inv {m : List (α × Bool)} (hm_red : IsReduced m)
    (hm_ne : m ≠ []) (a : α × Bool)
    (ha_head : m.head? ≠ some (a.1, !a.2)) (ha_last : m.getLast? ≠ some a) :
    IsReduced (a :: m ++ [(a.1, !a.2)]) := by
  have h1 : IsReduced (a :: m) := by
    refine List.isChain_cons.mpr ⟨fun x hx ↦ ?_, hm_red⟩
    rw [List.head?_eq_some_head hm_ne, Option.mem_some_iff] at hx
    subst hx
    rw [List.head?_eq_some_head hm_ne] at ha_head
    intro heq1
    by_contra h2
    apply ha_head
    refine congrArg some (Prod.ext heq1.symm ?_)
    cases ha2 : a.2 <;> cases hh2 : (m.head hm_ne).2 <;> simp_all
  refine List.isChain_append.mpr ⟨h1, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_cons_of_ne_nil hm_ne, List.getLast?_eq_some_getLast hm_ne,
    Option.mem_some_iff] at hx
  rw [List.head?_cons, Option.mem_some_iff] at hy
  subst hx hy
  rw [List.getLast?_eq_some_getLast hm_ne] at ha_last
  intro heq1
  by_contra h2
  apply ha_last
  refine congrArg some (Prod.ext heq1 ?_)
  cases ha2 : a.2 <;> cases hl2 : (m.getLast hm_ne).2 <;> simp_all

private lemma badWord_decomp [DecidableEq α] {w : FreeGroup α} (hw_len : 2 ≤ w.toWord.length)
    (hnot : ¬ IsCyclicallyReduced w.toWord) :
    let hne : w.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
    let a := w.toWord.head hne
    let m := w.toWord.tail.dropLast
    w.toWord = a :: m ++ [(a.1, !a.2)] ∧ IsReduced m ∧ m.length = w.toWord.length - 2 := by
  have hw_ne : w.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  set a := w.toWord.head hw_ne
  set t := w.toWord.tail
  have ht_cons : a :: t = w.toWord := List.cons_head_tail hw_ne
  have ht_len : t.length = w.toWord.length - 1 := by
    have hlen := congrArg List.length ht_cons
    simp only [List.length_cons] at hlen
    omega
  have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  set m := t.dropLast
  set b := t.getLast ht_ne
  have hm_app : m ++ [b] = t := List.dropLast_append_getLast ht_ne
  have hw_decomp : w.toWord = a :: m ++ [b] := by
    rw [← ht_cons, ← hm_app, List.cons_append]
  have hb_eq : b = (a.1, !a.2) := by
    have hcr_iff := (isCyclicallyReduced_of_ne_nil isReduced_toWord hw_ne).not
    rw [not_ne_iff] at hcr_iff
    have hlast_eq : w.toWord.getLast hw_ne = b := by simp only [b, t, List.getLast_tail]
    have hbad := hcr_iff.mp hnot
    rw [hlast_eq] at hbad
    exact hbad
  have hm_red : IsReduced m :=
    (isReduced_toWord (x := w)).infix ⟨[a], [b], by rw [hw_decomp]; simp⟩
  have hm_len : m.length = w.toWord.length - 2 := by
    have hlen := congrArg List.length hm_app
    simp only [List.length_append, List.length_singleton, ht_len] at hlen
    omega
  exact ⟨hb_eq ▸ hw_decomp, hm_red, hm_len⟩

end ListWordHelpers

section CyclicallyReducedSpheres

variable (α : Type*) [DecidableEq α]

/-- The set of cyclically reduced elements of `FreeGroup α` of reduced word length `r`. -/
def cycWordSphere (r : ℕ) : Set (FreeGroup α) :=
  {w | w.toWord.length = r ∧ IsCyclicallyReduced w.toWord}

/-- Definitional unfolding of `FreeGroup.cycWordSphere`. -/
lemma cycWordSphere_def (r : ℕ) :
    cycWordSphere α r = {w : FreeGroup α | w.toWord.length = r ∧ IsCyclicallyReduced w.toWord} :=
  rfl

/-- Membership characterization for `FreeGroup.cycWordSphere`. -/
@[simp, grind =]
lemma mem_cycWordSphere_iff {r : ℕ} {w : FreeGroup α} :
    w ∈ cycWordSphere α r ↔ w.toWord.length = r ∧ IsCyclicallyReduced w.toWord := Iff.rfl

/-- The cyclically reduced sphere of radius `0` is `{1}`. -/
@[simp]
theorem cycWordSphere_zero : cycWordSphere α 0 = {1} := by
  ext w
  simp only [mem_cycWordSphere_iff, Set.mem_singleton_iff, List.length_eq_zero_iff,
    toWord_eq_nil_iff]
  constructor
  · rintro ⟨hw, _⟩; exact hw
  · rintro rfl; simp

/-- Every cyclically reduced sphere of radius `r` is contained in `wordSphere α r`. -/
theorem cycWordSphere_subset_wordSphere (r : ℕ) :
    cycWordSphere α r ⊆ wordSphere α r := fun _ hw ↦
  (mem_wordSphere_iff α).mpr hw.1

/-- Inversion preserves `cycWordSphere α r`. -/
lemma inv_mem_cycWordSphere_iff {r : ℕ} {w : FreeGroup α} :
    w⁻¹ ∈ cycWordSphere α r ↔ w ∈ cycWordSphere α r := by
  simp

section FinsetCounting

variable [Fintype α]

/-- The finite set of all cyclically reduced elements of `FreeGroup α` of reduced word length
`r`. -/
def cycWordSphereFinset (r : ℕ) : Finset (FreeGroup α) :=
  (wordSphereFinset α r).filter fun w ↦
    ∀ a ∈ w.toWord.getLast?, ∀ b ∈ w.toWord.head?, a.1 = b.1 → a.2 = b.2

/-- Definitional unfolding of `FreeGroup.cycWordSphereFinset`. -/
lemma cycWordSphereFinset_def (r : ℕ) :
    cycWordSphereFinset α r =
      (wordSphereFinset α r).filter fun w ↦
        ∀ a ∈ w.toWord.getLast?, ∀ b ∈ w.toWord.head?, a.1 = b.1 → a.2 = b.2 := rfl

/-- Membership characterization for `FreeGroup.cycWordSphereFinset`. -/
@[simp, grind =]
theorem mem_cycWordSphereFinset_iff {r : ℕ} {w : FreeGroup α} :
    w ∈ cycWordSphereFinset α r ↔ w.toWord.length = r ∧ IsCyclicallyReduced w.toWord := by
  simp only [cycWordSphereFinset_def, Finset.mem_filter, mem_wordSphereFinset_iff,
    isCyclicallyReduced_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, isReduced_toWord, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Coercion of `cycWordSphereFinset α r` to `Set` recovers `cycWordSphere α r`. -/
@[simp, norm_cast]
theorem coe_cycWordSphereFinset (r : ℕ) :
    (cycWordSphereFinset α r : Set (FreeGroup α)) = cycWordSphere α r := by
  ext w
  simp

/-- The cyclically reduced sphere finset of radius `0` is `{1}`. -/
@[simp]
theorem cycWordSphereFinset_zero : cycWordSphereFinset α 0 = {1} := by
  ext w
  simp only [mem_cycWordSphereFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff,
    toWord_eq_nil_iff]
  constructor
  · rintro ⟨hw, _⟩; exact hw
  · rintro rfl; simp

/-- `cycWordSphereFinset α r` is a subset of `wordSphereFinset α r`. -/
theorem cycWordSphereFinset_subset_wordSphereFinset (r : ℕ) :
    cycWordSphereFinset α r ⊆ wordSphereFinset α r :=
  Finset.filter_subset _ _

/-- Inversion preserves `cycWordSphereFinset α r`. -/
lemma inv_mem_cycWordSphereFinset_iff {r : ℕ} {w : FreeGroup α} :
    w⁻¹ ∈ cycWordSphereFinset α r ↔ w ∈ cycWordSphereFinset α r := by
  simp

/-- Cyclically reduced spheres of distinct radii are disjoint. -/
theorem disjoint_cycWordSphereFinset {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (cycWordSphereFinset α r₁) (cycWordSphereFinset α r₂) :=
  (disjoint_wordSphereFinset α h).mono (cycWordSphereFinset_subset_wordSphereFinset α r₁)
    (cycWordSphereFinset_subset_wordSphereFinset α r₂)

/-- The finite set of cyclically reduced elements of `FreeGroup α` whose reduced word length
lies in the closed interval `[l₁, l₂]`. -/
def cycWordBallFinset (l₁ l₂ : ℕ) : Finset (FreeGroup α) :=
  (Finset.Icc l₁ l₂).biUnion (cycWordSphereFinset α)

/-- Definitional unfolding of `FreeGroup.cycWordBallFinset`. -/
lemma cycWordBallFinset_def (l₁ l₂ : ℕ) :
    cycWordBallFinset α l₁ l₂ = (Finset.Icc l₁ l₂).biUnion (cycWordSphereFinset α) := rfl

/-- Membership characterization for `FreeGroup.cycWordBallFinset`. -/
@[simp, grind =]
theorem mem_cycWordBallFinset_iff {l₁ l₂ : ℕ} {w : FreeGroup α} :
    w ∈ cycWordBallFinset α l₁ l₂ ↔
      l₁ ≤ w.toWord.length ∧ w.toWord.length ≤ l₂ ∧ IsCyclicallyReduced w.toWord := by
  simp only [cycWordBallFinset_def, Finset.mem_biUnion, Finset.mem_Icc,
    mem_cycWordSphereFinset_iff]
  constructor
  · rintro ⟨l, ⟨h₁, h₂⟩, rfl, hcr⟩
    exact ⟨h₁, h₂, hcr⟩
  · rintro ⟨h₁, h₂, hcr⟩
    exact ⟨w.toWord.length, ⟨h₁, h₂⟩, rfl, hcr⟩

/-- Cardinality of `cycWordBallFinset α l₁ l₂` as a sum over `Finset.Icc l₁ l₂`. -/
theorem card_cycWordBallFinset_eq_sum (l₁ l₂ : ℕ) :
    (cycWordBallFinset α l₁ l₂).card =
      ∑ l ∈ Finset.Icc l₁ l₂, (cycWordSphereFinset α l).card := by
  rw [cycWordBallFinset_def, Finset.card_biUnion]
  intro i _ j _ hij
  exact disjoint_cycWordSphereFinset α hij

/-- Inclusion monotonicity of `cycWordBallFinset` in the length interval `[l₁, l₂]`. -/
theorem cycWordBallFinset_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : b₁ ≤ a₁) (hb : a₂ ≤ b₂) :
    cycWordBallFinset α a₁ a₂ ⊆ cycWordBallFinset α b₁ b₂ := by
  intro w hw
  rw [mem_cycWordBallFinset_iff] at hw ⊢
  exact ⟨ha.trans hw.1, hw.2.1.trans hb, hw.2.2⟩

/-- `cycWordBallFinset α l₁ l₂` is contained in `wordBallFinset α l₂`. -/
theorem cycWordBallFinset_subset_wordBallFinset (l₁ l₂ : ℕ) :
    cycWordBallFinset α l₁ l₂ ⊆ wordBallFinset α l₂ := by
  intro w hw
  rw [mem_cycWordBallFinset_iff] at hw
  rw [mem_wordBallFinset_iff]
  exact hw.2.1

/-- Every length-`0` cyclically reduced word is `1`, so `|CR(0)| = 1`. -/
theorem card_cycWordSphereFinset_zero : (cycWordSphereFinset α 0).card = 1 := by
  simp

/-- Every freely reduced word of length `1` is cyclically reduced, so `|CR(1)| = 2 * |α|`. -/
theorem card_cycWordSphereFinset_one :
    (cycWordSphereFinset α 1).card = 2 * Fintype.card α := by
  have heq : cycWordSphereFinset α 1 = wordSphereFinset α 1 := by
    ext w
    rw [mem_cycWordSphereFinset_iff, mem_wordSphereFinset_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
    rw [ha]
    exact IsCyclicallyReduced.singleton
  rw [heq, show (1 : ℕ) = 0 + 1 by rfl, card_wordSphereFinset_succ, pow_zero, mul_one]

/-- Every freely reduced word of length `2` is cyclically reduced, so
`|CR(2)| = 2 * |α| * (2 * |α| - 1)`. -/
theorem card_cycWordSphereFinset_two :
    (cycWordSphereFinset α 2).card = 2 * Fintype.card α * (2 * Fintype.card α - 1) := by
  have heq : cycWordSphereFinset α 2 = wordSphereFinset α 2 := by
    ext w
    rw [mem_cycWordSphereFinset_iff, mem_wordSphereFinset_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp h
    have hred : IsReduced [a, b] := hab ▸ isReduced_toWord (x := w)
    have hne := (isReduced_cons_cons.mp hred).1
    rw [hab, show [a, b] = (a :: []) ++ [b] by rfl, isCyclicallyReduced_cons_append_iff]
    exact ⟨hred, fun heq1 ↦ (hne heq1.symm).symm⟩
  rw [heq, show (2 : ℕ) = 1 + 1 by rfl, card_wordSphereFinset_succ, pow_one]

private noncomputable def badWrapLetters (u : FreeGroup α) : Finset (α × Bool) := by
  classical
  exact Finset.univ.filter fun a : α × Bool ↦
    u.toWord.head? ≠ some (a.1, !a.2) ∧ u.toWord.getLast? ≠ some a

private lemma badWrapLetters_eq_erase {u : FreeGroup α} (hu : u.toWord ≠ []) :
    let h := u.toWord.head hu
    let l := u.toWord.getLast hu
    badWrapLetters α u = (Finset.univ.erase (h.1, !h.2)).erase l := by
  classical
  set h := u.toWord.head hu
  set l := u.toWord.getLast hu
  ext a
  simp only [badWrapLetters, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    true_and, and_true, List.head?_eq_some_head hu, List.getLast?_eq_some_getLast hu, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hal ↦ h2 (congrArg some hal.symm), fun hah ↦ h1 ?_⟩
    rw [hah]
    congr 1
    exact Prod.ext rfl (by cases h.2 <;> rfl)
  · rintro ⟨hal, hah⟩
    refine ⟨fun heq ↦ hah ?_, fun heq ↦ hal (Option.some.inj heq).symm⟩
    have hinj : h = (a.1, !a.2) := Option.some.inj heq
    ext
    · exact (congrArg Prod.fst hinj).symm
    · have hb : h.2 = !a.2 := congrArg Prod.snd hinj
      cases ha2 : a.2 <;> cases hh2 : h.2 <;> simp_all

private lemma card_badWrapLetters_of_cr (hr : 1 ≤ Fintype.card α) {u : FreeGroup α}
    (hu : u.toWord ≠ []) (hcr : IsCyclicallyReduced u.toWord) :
    (badWrapLetters α u).card = 2 * Fintype.card α - 2 := by
  classical
  set h := u.toWord.head hu
  set l := u.toWord.getLast hu
  rw [badWrapLetters_eq_erase α hu]
  have hcard_univ : (Finset.univ : Finset (α × Bool)).card = 2 * Fintype.card α := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hcard1 : (Finset.univ.erase (h.1, !h.2)).card = 2 * Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
  have hl_ne : l ≠ (h.1, !h.2) := (isCyclicallyReduced_of_ne_nil isReduced_toWord hu).mp hcr
  have hmem : l ∈ Finset.univ.erase (h.1, !h.2) :=
    Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem, hcard1]
  omega

private lemma card_badWrapLetters_of_not_cr {u : FreeGroup α} (hu : u.toWord ≠ [])
    (hcr : ¬ IsCyclicallyReduced u.toWord) :
    (badWrapLetters α u).card = 2 * Fintype.card α - 1 := by
  classical
  set h := u.toWord.head hu
  set l := u.toWord.getLast hu
  rw [badWrapLetters_eq_erase α hu]
  have hcard_univ : (Finset.univ : Finset (α × Bool)).card = 2 * Fintype.card α := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hl_eq : l = (h.1, !h.2) := by
    have hiff := (isCyclicallyReduced_of_ne_nil isReduced_toWord hu).not
    rw [not_ne_iff] at hiff
    exact hiff.mp hcr
  have hnot : l ∉ Finset.univ.erase (h.1, !h.2) := by simp [hl_eq]
  rw [Finset.erase_eq_self.mpr hnot, Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]

/-- **Two-step recurrence for cyclically reduced sphere counts**: for `1 ≤ Fintype.card α` and
`1 ≤ n`, `|CR(n + 2)| = |FR(n + 2)| - |FR(n + 1)| + |CR(n)|` in `ℤ`. -/
theorem card_cycWordSphereFinset_succ_succ (hr : 1 ≤ Fintype.card α) {n : ℕ} (hn : 1 ≤ n) :
    ((cycWordSphereFinset α (n + 2)).card : ℤ) =
      ((wordSphereFinset α (n + 2)).card : ℤ) - (wordSphereFinset α (n + 1)).card +
        (cycWordSphereFinset α n).card := by
  classical
  have hsub : cycWordSphereFinset α (n + 2) ⊆ wordSphereFinset α (n + 2) :=
    cycWordSphereFinset_subset_wordSphereFinset α (n + 2)
  set S_bad := wordSphereFinset α (n + 2) \ cycWordSphereFinset α (n + 2)
  have hsplit : (cycWordSphereFinset α (n + 2)).card + S_bad.card =
      (wordSphereFinset α (n + 2)).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub
  set P := (wordSphereFinset α n).sigma (fun u ↦ badWrapLetters α u)
  have hcard_bad : S_bad.card = P.card := by
    refine Finset.card_bij'
      (fun w hw ↦ ⟨mk (w.toWord.tail.dropLast), w.toWord.head (by
        simp only [S_bad, Finset.mem_sdiff, mem_wordSphereFinset_iff] at hw
        exact List.ne_nil_of_length_pos (by omega))⟩)
      (fun p _ ↦ mk (p.2 :: p.1.toWord ++ [(p.2.1, !p.2.2)]))
      ?_ ?_ ?_ ?_
    · intro w hw
      simp only [S_bad, Finset.mem_sdiff, mem_wordSphereFinset_iff,
        mem_cycWordSphereFinset_iff] at hw
      have hw_not : ¬ IsCyclicallyReduced w.toWord := fun hcr ↦ hw.2 ⟨hw.1, hcr⟩
      obtain ⟨hw_decomp, hm_red, hm_len⟩ := badWord_decomp (by omega) hw_not
      set a := w.toWord.head (List.ne_nil_of_length_pos (by omega))
      set m := w.toWord.tail.dropLast
      have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
      have htoWord_mk : (mk m).toWord = m := by rw [toWord_mk, hm_red.reduce_eq]
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · rw [mem_wordSphereFinset_iff, htoWord_mk, hm_len, hw.1]
        omega
      · simp only [badWrapLetters, Finset.mem_filter, Finset.mem_univ, true_and, htoWord_mk]
        have hw_red : IsReduced (a :: m ++ [(a.1, !a.2)]) := hw_decomp ▸ isReduced_toWord (x := w)
        refine ⟨?_, ?_⟩
        · have hm_cons : m.head hm_ne :: m.tail = m := List.cons_head_tail hm_ne
          have hpair_eq : [] ++ [a, m.head hm_ne] ++ (m.tail ++ [(a.1, !a.2)]) =
              a :: m ++ [(a.1, !a.2)] := by
            rw [List.nil_append, List.cons_append, List.cons_append, ← List.cons_append]
            exact congrArg (fun x ↦ a :: (x ++ [(a.1, !a.2)])) hm_cons
          have hpair : IsReduced [a, m.head hm_ne] :=
            hw_red.infix ⟨[], m.tail ++ [(a.1, !a.2)], hpair_eq⟩
          have hadj := (isReduced_cons_cons.mp hpair).1
          rw [List.head?_eq_some_head hm_ne]
          intro hsome
          have heq_hd : m.head hm_ne = (a.1, !a.2) := Option.some.inj hsome
          have heq_bool : a.2 = (m.head hm_ne).2 := hadj (congrArg Prod.fst heq_hd).symm
          rw [heq_hd] at heq_bool
          cases ha2 : a.2 <;> simp [ha2] at heq_bool
        · have hm_snoc : m.dropLast ++ [m.getLast hm_ne] = m :=
            List.dropLast_append_getLast hm_ne
          have hw_inf : [m.getLast hm_ne, (a.1, !a.2)] <:+: a :: m ++ [(a.1, !a.2)] := by
            refine ⟨a :: m.dropLast, [], ?_⟩
            calc (a :: m.dropLast) ++ [m.getLast hm_ne, (a.1, !a.2)] ++ []
                = a :: ((m.dropLast ++ [m.getLast hm_ne]) ++ [(a.1, !a.2)]) := by simp
              _ = a :: m ++ [(a.1, !a.2)] := by rw [hm_snoc, List.cons_append]
          have hadj := (isReduced_cons_cons.mp (hw_red.infix hw_inf)).1
          rw [List.getLast?_eq_some_getLast hm_ne]
          intro hsome
          have heq_last : m.getLast hm_ne = a := Option.some.inj hsome
          have hfst : (m.getLast hm_ne).1 = a.1 := congrArg Prod.fst heq_last
          have heq_bool : (m.getLast hm_ne).2 = !a.2 := hadj hfst
          rw [heq_last] at heq_bool
          cases ha2 : a.2 <;> simp [ha2] at heq_bool
    · rintro ⟨u, a⟩ hp
      simp only [P, Finset.mem_sigma, mem_wordSphereFinset_iff, badWrapLetters,
        Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hu_len, ha_head, ha_last⟩
      have hu_ne : u.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hred : IsReduced (a :: u.toWord ++ [(a.1, !a.2)]) :=
        isReduced_cons_append_inv isReduced_toWord hu_ne a ha_head ha_last
      have htoW : (mk (a :: u.toWord ++ [(a.1, !a.2)])).toWord =
          a :: u.toWord ++ [(a.1, !a.2)] := by
        rw [toWord_mk, hred.reduce_eq]
      simp only [S_bad, Finset.mem_sdiff, mem_wordSphereFinset_iff,
        mem_cycWordSphereFinset_iff, htoW]
      refine ⟨by simp [hu_len], fun hcr ↦ ?_⟩
      have hlast : (a :: (u.toWord ++ [(a.1, !a.2)])).getLast? = some (a.1, !a.2) := by
        rw [← List.cons_append, List.getLast?_concat]
      have hcr_ends := hcr.2.2 (a.1, !a.2) hlast a (by simp) rfl
      cases ha2 : a.2 <;> simp [ha2] at hcr_ends
    · intro w hw
      simp only [S_bad, Finset.mem_sdiff, mem_wordSphereFinset_iff,
        mem_cycWordSphereFinset_iff] at hw
      have hw_not : ¬ IsCyclicallyReduced w.toWord := fun hcr ↦ hw.2 ⟨hw.1, hcr⟩
      obtain ⟨hw_decomp, hm_red, _⟩ := badWord_decomp (by omega) hw_not
      have htoWord_mk : (mk w.toWord.tail.dropLast).toWord = w.toWord.tail.dropLast := by
        rw [toWord_mk, hm_red.reduce_eq]
      dsimp only
      rw [htoWord_mk, ← hw_decomp, mk_toWord]
    · rintro ⟨u, a⟩ hp
      simp only [P, Finset.mem_sigma, mem_wordSphereFinset_iff, badWrapLetters,
        Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hu_len, ha_head, ha_last⟩
      have hu_ne : u.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hred : IsReduced (a :: u.toWord ++ [(a.1, !a.2)]) :=
        isReduced_cons_append_inv isReduced_toWord hu_ne a ha_head ha_last
      have htoW : (mk (a :: u.toWord ++ [(a.1, !a.2)])).toWord =
          a :: u.toWord ++ [(a.1, !a.2)] := by
        rw [toWord_mk, hred.reduce_eq]
      dsimp only
      have h1 : (mk (a :: u.toWord ++ [(a.1, !a.2)])).toWord.tail.dropLast = u.toWord := by
        rw [htoW]
        simp only [List.cons_append, List.tail_cons, List.dropLast_concat]
      have h2 : (mk (a :: u.toWord ++ [(a.1, !a.2)])).toWord.head (by rw [htoW]; simp) = a := by
        apply Option.some.inj
        rw [← List.head?_eq_some_head, htoW, List.cons_append, List.head?_cons]
      exact Sigma.ext (by rw [h1, mk_toWord]) (heq_of_eq h2)
  have hsum_P : (P.card : ℤ) =
      (2 * (Fintype.card α : ℤ) - 1) * (wordSphereFinset α n).card -
        (cycWordSphereFinset α n).card := by
    rw [Finset.card_sigma (wordSphereFinset α n) (badWrapLetters α), Nat.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (wordSphereFinset α n)
      (fun u ↦ IsCyclicallyReduced u.toWord) (fun u ↦ ((badWrapLetters α u).card : ℤ))]
    have hsum1 : ∑ u ∈ (wordSphereFinset α n).filter (fun u ↦ IsCyclicallyReduced u.toWord),
        ((badWrapLetters α u).card : ℤ) =
        ∑ _u ∈ (wordSphereFinset α n).filter (fun u ↦ IsCyclicallyReduced u.toWord),
          (2 * (Fintype.card α : ℤ) - 2) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, mem_wordSphereFinset_iff] at hu
      have hu_ne : u.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [card_badWrapLetters_of_cr α hr hu_ne hu.2]
      have h2 : 2 ≤ 2 * Fintype.card α := by omega
      push_cast [Nat.cast_sub h2]
      rfl
    have hsum2 : ∑ u ∈ (wordSphereFinset α n).filter (fun u ↦ ¬ IsCyclicallyReduced u.toWord),
        ((badWrapLetters α u).card : ℤ) =
        ∑ _u ∈ (wordSphereFinset α n).filter (fun u ↦ ¬ IsCyclicallyReduced u.toWord),
          (2 * (Fintype.card α : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, mem_wordSphereFinset_iff] at hu
      have hu_ne : u.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [card_badWrapLetters_of_not_cr α hu_ne hu.2]
      have h1 : 1 ≤ 2 * Fintype.card α := by omega
      push_cast [Nat.cast_sub h1]
      rfl
    have hcyc_filt : (wordSphereFinset α n).filter (fun u ↦ IsCyclicallyReduced u.toWord) =
        cycWordSphereFinset α n := by
      ext u; simp [mem_cycWordSphereFinset_iff, mem_wordSphereFinset_iff]
    have hnot_card :
        (cycWordSphereFinset α n).card +
          ((wordSphereFinset α n).filter (fun u ↦ ¬ IsCyclicallyReduced u.toWord)).card =
          (wordSphereFinset α n).card := by
      rw [← hcyc_filt]
      exact Finset.card_filter_add_card_filter_not _
    rw [hsum1, hsum2, hcyc_filt]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc_int : (((wordSphereFinset α n).filter
        (fun u ↦ ¬ IsCyclicallyReduced u.toWord)).card : ℤ) =
        ((wordSphereFinset α n).card : ℤ) - (cycWordSphereFinset α n).card := by omega
    rw [hc_int]
    ring
  have hFR : (2 * (Fintype.card α : ℤ) - 1) * (wordSphereFinset α n).card =
      ((wordSphereFinset α (n + 1)).card : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    rw [card_wordSphereFinset_succ, card_wordSphereFinset_succ]
    have h1 : 1 ≤ 2 * Fintype.card α := by omega
    push_cast [Nat.cast_sub h1, pow_succ']
    ring
  rw [hFR] at hsum_P
  omega

/-- **Rivin's exact formula in `ℤ`** for cyclically reduced words of positive length `l ≥ 1`
over an alphabet of size `r = Fintype.card α ≥ 1`:
`CR(r, l) = (2r - 1)^l + 1 + (r - 1)(1 + (-1)^l)`. -/
theorem card_cycWordSphereFinset_int (hr : 1 ≤ Fintype.card α) {l : ℕ} (hl : 1 ≤ l) :
    ((cycWordSphereFinset α l).card : ℤ) =
      (2 * (Fintype.card α : ℤ) - 1) ^ l + 1 +
        ((Fintype.card α : ℤ) - 1) * (1 + (-1 : ℤ) ^ l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => omega
    | 1 =>
      rw [card_cycWordSphereFinset_one]
      push_cast
      ring
    | 2 =>
      rw [card_cycWordSphereFinset_two]
      have h1 : 1 ≤ 2 * Fintype.card α := by omega
      push_cast [Nat.cast_sub h1]
      ring
    | n + 3 =>
      have hrec := card_cycWordSphereFinset_succ_succ α hr (n := n + 1) (by omega)
      have hih := ih (n + 1) (by omega) (by omega)
      have hFR3 : (wordSphereFinset α (n + 3)).card =
          2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (n + 2) :=
        card_wordSphereFinset_succ α (n + 2)
      have hFR2 : (wordSphereFinset α (n + 2)).card =
          2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (n + 1) :=
        card_wordSphereFinset_succ α (n + 1)
      rw [hFR3, hFR2] at hrec
      have hsub1 : 1 ≤ 2 * Fintype.card α := by omega
      push_cast [Nat.cast_sub hsub1] at hrec
      rw [hrec, hih]
      have hpow_neg : (-1 : ℤ) ^ (n + 3) = (-1 : ℤ) ^ (n + 1) := by
        rw [show n + 3 = (n + 1) + 2 by omega, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one]
      have hpow_r : (2 * (Fintype.card α : ℤ) - 1) ^ (n + 3) =
          (2 * (Fintype.card α : ℤ) - 1) ^ (n + 1) * (2 * (Fintype.card α : ℤ) - 1) ^ 2 := by
        rw [← pow_add]
      rw [hpow_neg, hpow_r]
      ring

/-- **Rivin's exact formula in `ℝ`** for cyclically reduced words of length `l ≥ 1` over a finite
alphabet `α` of cardinality `r ≥ 1`. -/
theorem card_cycWordSphereFinset (hr : 1 ≤ Fintype.card α) {l : ℕ} (hl : 1 ≤ l) :
    ((cycWordSphereFinset α l).card : ℝ) =
      (2 * (Fintype.card α : ℝ) - 1) ^ l + 1 +
        ((Fintype.card α : ℝ) - 1) * (1 + (-1 : ℝ) ^ l) := by
  exact_mod_cast card_cycWordSphereFinset_int α hr hl

/-- **Rivin's exact formula in `ℕ`** for cyclically reduced words of length `l ≥ 1` over a finite
alphabet `α` of cardinality `r ≥ 1`. -/
theorem card_cycWordSphereFinset_nat (hr : 1 ≤ Fintype.card α) {l : ℕ} (hl : 1 ≤ l) :
    (cycWordSphereFinset α l).card =
      (2 * Fintype.card α - 1) ^ l + 1 + if Even l then 2 * (Fintype.card α - 1) else 0 := by
  have hint := card_cycWordSphereFinset_int α hr hl
  have hsub1 : 1 ≤ 2 * Fintype.card α := by omega
  by_cases hev : Even l
  · split_ifs
    rw [hev.neg_one_pow] at hint
    zify [hr, hsub1]
    rw [hint]
    ring
  · split_ifs
    rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow] at hint
    zify [hsub1]
    rw [hint]
    ring

/-- At `l = 0`, the exact cyclically reduced sphere count `1` disagrees with the `l ≥ 1` Rivin
formula whenever `2 ≤ Fintype.card α` (or `Fintype.card α = 0`). -/
theorem card_cycWordSphereFinset_zero_ne_rivin (hr : 2 ≤ Fintype.card α) :
    ((cycWordSphereFinset α 0).card : ℝ) ≠
      (2 * (Fintype.card α : ℝ) - 1) ^ 0 + 1 +
        ((Fintype.card α : ℝ) - 1) * (1 + (-1 : ℝ) ^ 0) := by
  rw [card_cycWordSphereFinset_zero]
  have hval : (2 * (Fintype.card α : ℝ) - 1) ^ 0 + 1 +
      ((Fintype.card α : ℝ) - 1) * (1 + (-1 : ℝ) ^ 0) = 2 * (Fintype.card α : ℝ) := by ring
  rw [hval]
  push_cast
  have hr_r : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hr
  linarith

/-- Lower bound `(2r - 1) ^ l ≤ |CR(r, l)|` valid for all `l : ℕ` when `1 ≤ Fintype.card α`. -/
theorem pow_le_card_cycWordSphereFinset (hr : 1 ≤ Fintype.card α) (l : ℕ) :
    (2 * Fintype.card α - 1) ^ l ≤ (cycWordSphereFinset α l).card := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [card_cycWordSphereFinset_nat α hr hl]
    omega

/-- Upper bound `|CR(r, l)| ≤ (2r - 1) ^ l + (2r - 1)` for `1 ≤ Fintype.card α`, `1 ≤ l`. -/
theorem card_cycWordSphereFinset_le_pow_add (hr : 1 ≤ Fintype.card α) {l : ℕ} (hl : 1 ≤ l) :
    (cycWordSphereFinset α l).card ≤
      (2 * Fintype.card α - 1) ^ l + (2 * Fintype.card α - 1) := by
  rw [card_cycWordSphereFinset_nat α hr hl]
  split_ifs <;> omega

/-- Upper bound `|CR(r, l)| ≤ 2 * (2r - 1) ^ l` for `2 ≤ Fintype.card α` and all `l : ℕ`. -/
theorem card_cycWordSphereFinset_le_two_mul_pow (hr : 2 ≤ Fintype.card α) (l : ℕ) :
    (cycWordSphereFinset α l).card ≤ 2 * (2 * Fintype.card α - 1) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have h1 := card_cycWordSphereFinset_le_pow_add α (by omega) hl
    have h2 : 2 * Fintype.card α - 1 ≤ (2 * Fintype.card α - 1) ^ l :=
      Nat.le_self_pow (by omega) _
    omega

/-- Lower bound `(2r - 1) ^ l₂ ≤ |cycWordBallFinset α l₁ l₂|` whenever `1 ≤ Fintype.card α`
and `l₁ ≤ l₂`. -/
theorem pow_le_card_cycWordBallFinset (hr : 1 ≤ Fintype.card α) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    (2 * Fintype.card α - 1) ^ l₂ ≤ (cycWordBallFinset α l₁ l₂).card := by
  refine (pow_le_card_cycWordSphereFinset α hr l₂).trans (Finset.card_le_card fun w hw ↦ ?_)
  rw [mem_cycWordSphereFinset_iff] at hw
  rw [mem_cycWordBallFinset_iff]
  exact ⟨hw.1 ▸ h, hw.1.le, hw.2⟩

/-- For `1 ≤ p < l`, any word `w₀` of length `p` is a prefix of at least
`(2r - 2) * (2r - 1) ^ (l - p - 1)` cyclically reduced words of length `l`. -/
theorem card_cycWordSphereFinset_filter_prefix_ge (hr : 1 ≤ Fintype.card α) {p l : ℕ}
    (hp : 1 ≤ p) (hpl : p < l) {w₀ : FreeGroup α} (hw₀ : w₀ ∈ wordSphereFinset α p) :
    (2 * Fintype.card α - 2) * (2 * Fintype.card α - 1) ^ (l - p - 1) ≤
      ((cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord).card := by
  classical
  rw [mem_wordSphereFinset_iff] at hw₀
  have hw₀_ne : w₀ ≠ 1 := by
    intro h1
    simp [h1] at hw₀
    omega
  have hw₀_word_ne : w₀.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  set h := w₀.toWord.head hw₀_word_ne
  set S₁ := (wordSphereFinset α (l - 1)).filter fun v ↦ w₀.toWord <+: v.toWord
  have hS₁_card : S₁.card = (2 * Fintype.card α - 1) ^ (l - p - 1) := by
    have hlen_eq : l - 1 = w₀.toWord.length + (l - p - 1) := by omega
    rw [show S₁ = (wordSphereFinset α (w₀.toWord.length + (l - p - 1))).filter
      (fun v ↦ w₀.toWord <+: v.toWord) by simp [S₁, hlen_eq]]
    exact card_wordSphereFinset_filter_prefix α hw₀_ne (l - p - 1)
  let goodNext : FreeGroup α → Finset (α × Bool) := fun v ↦
    Finset.univ.filter fun a : α × Bool ↦
      v.toWord.getLast? ≠ some (a.1, !a.2) ∧ a ≠ (h.1, !h.2)
  have hcard_good : ∀ v ∈ S₁, 2 * Fintype.card α - 2 ≤ (goodNext v).card := by
    intro v hv
    simp only [S₁, Finset.mem_filter, mem_wordSphereFinset_iff] at hv
    have hv_ne : v.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
    set g := v.toWord.getLast hv_ne
    have hsub : (Finset.univ.erase (g.1, !g.2)).erase (h.1, !h.2) ⊆ goodNext v := by
      intro a ha
      simp only [Finset.mem_erase, Finset.mem_univ, true_and, and_true, goodNext, Finset.mem_filter,
        List.getLast?_eq_some_getLast hv_ne, ne_eq] at ha ⊢
      refine ⟨fun heq ↦ ha.2 ?_, ha.1⟩
      have hinj : g = (a.1, !a.2) := Option.some.inj heq
      rw [hinj]
      ext <;> cases ha2 : a.2 <;> simp
    have hcard_univ : (Finset.univ : Finset (α × Bool)).card = 2 * Fintype.card α := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    have h1 : (Finset.univ.erase (g.1, !g.2)).card = 2 * Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
    have h2 : 2 * Fintype.card α - 2 ≤
        ((Finset.univ.erase (g.1, !g.2)).erase (h.1, !h.2)).card := by
      by_cases hmem : (h.1, !h.2) ∈ Finset.univ.erase (g.1, !g.2)
      · rw [Finset.card_erase_of_mem hmem, h1]
        omega
      · rw [Finset.erase_eq_self.mpr hmem, h1]
        omega
    exact h2.trans (Finset.card_le_card hsub)
  set P := S₁.sigma goodNext
  have hP_ge : (2 * Fintype.card α - 2) * (2 * Fintype.card α - 1) ^ (l - p - 1) ≤ P.card := by
    rw [← hS₁_card, mul_comm]
    have hsum_le : ∑ v ∈ S₁, (2 * Fintype.card α - 2) ≤ ∑ v ∈ S₁, (goodNext v).card :=
      Finset.sum_le_sum hcard_good
    simpa only [P, Finset.card_sigma, Finset.sum_const, smul_eq_mul] using hsum_le
  refine hP_ge.trans (Finset.card_le_card_of_injOn (fun p ↦ p.1 * mk [p.2]) ?_ ?_)
  · rintro ⟨v, a⟩ hp_mem
    simp only [Finset.mem_coe, P, Finset.mem_sigma, S₁, Finset.mem_filter,
      mem_wordSphereFinset_iff, goodNext, Finset.mem_univ, true_and] at hp_mem
    rcases hp_mem with ⟨⟨hv_len, hv_pref⟩, ha_last, ha_head⟩
    have hw_toWord : (v * mk [a]).toWord = v.toWord ++ [a] := by
      rw [toWord_mul_mk_eq a.1 a.2 v, ite_eq_right_iff.mpr fun hc ↦ (ha_last hc).elim,
        List.concat_eq_append]
    have hv_ne : v.toWord ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhead_v : v.toWord.head? = some h := by
      obtain ⟨t, ht⟩ := hv_pref
      rw [← ht, ← List.cons_head_tail hw₀_word_ne, List.cons_append, List.head?_cons]
    have hcr : IsCyclicallyReduced (v * mk [a]).toWord := by
      rw [hw_toWord, isCyclicallyReduced_iff]
      refine ⟨hw_toWord ▸ isReduced_toWord (x := v * mk [a]), fun x hx y hy heq1 ↦ ?_⟩
      rw [List.getLast?_concat] at hx
      rw [List.head?_append_of_ne_nil _ hv_ne, hhead_v] at hy
      simp only [Option.mem_some_iff] at hx hy
      subst hx hy
      by_contra h2
      exact ha_head (Prod.ext heq1 (by cases ha2 : a.2 <;> cases hh2 : h.2 <;> simp_all))
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cycWordSphereFinset_iff, hw_toWord,
      List.length_append, List.length_singleton, hv_len]
    exact ⟨⟨by omega, hw_toWord ▸ hcr⟩, hv_pref.trans (List.prefix_append _ _)⟩
  · rintro ⟨v₁, a₁⟩ hv₁ ⟨v₂, a₂⟩ hv₂ heq
    simp only [Finset.mem_coe, P, Finset.mem_sigma, S₁, Finset.mem_filter,
      mem_wordSphereFinset_iff, goodNext, Finset.mem_univ, true_and] at hv₁ hv₂
    have hw₁ : (v₁ * mk [a₁]).toWord = v₁.toWord ++ [a₁] := by
      rw [toWord_mul_mk_eq a₁.1 a₁.2 v₁, ite_eq_right_iff.mpr fun hc ↦ (hv₁.2.1 hc).elim,
        List.concat_eq_append]
    have hw₂ : (v₂ * mk [a₂]).toWord = v₂.toWord ++ [a₂] := by
      rw [toWord_mul_mk_eq a₂.1 a₂.2 v₂, ite_eq_right_iff.mpr fun hc ↦ (hv₂.2.1 hc).elim,
        List.concat_eq_append]
    have hword := (congrArg toWord heq).trans hw₂
    rw [hw₁] at hword
    have hlen_eq : v₁.toWord.length = v₂.toWord.length := by omega
    obtain ⟨hv_word, ha_list⟩ := List.append_inj hword hlen_eq
    have ha_eq : a₁ = a₂ := List.singleton_inj.mp ha_list
    ext <;> simp [toWord_injective hv_word, ha_eq]

/-- When `w₀` already belongs to `cycWordSphereFinset α l`, it is the unique element of
`cycWordSphereFinset α l` whose reduced word starts with `w₀.toWord`. -/
theorem card_cycWordSphereFinset_filter_prefix_eq_one {l : ℕ} {w₀ : FreeGroup α}
    (hw₀ : w₀ ∈ cycWordSphereFinset α l) :
    ((cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord).card = 1 := by
  have heq : ((cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord) = {w₀} := by
    ext w
    rw [mem_cycWordSphereFinset_iff] at hw₀
    simp only [Finset.mem_filter, mem_cycWordSphereFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, _⟩, ⟨t, ht⟩⟩
      have ht_nil : t = [] := by
        have hlen_eq := congrArg List.length ht
        simp only [List.length_append, hw₀.1, hlen] at hlen_eq
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst ht_nil
      rw [List.append_nil] at ht
      exact toWord_injective ht.symm
    · rintro rfl
      exact ⟨hw₀, List.prefix_rfl⟩
  rw [heq, Finset.card_singleton]

/-- Real-exponent lower bound on cyclically reduced words of length `l` starting with `w₀` of
length `p` (`1 ≤ p ≤ l`), unifying `p < l` and the cyclic endpoint `p = l`. -/
theorem card_cycWordSphereFinset_filter_prefix_ge_real (hr : 1 ≤ Fintype.card α) {p l : ℕ}
    (hp : 1 ≤ p) (hpl : p ≤ l) {w₀ : FreeGroup α} (hw₀ : w₀ ∈ wordSphereFinset α p)
    (hcr : p = l → IsCyclicallyReduced w₀.toWord) :
    (2 * (Fintype.card α : ℝ) - 2) *
        (2 * (Fintype.card α : ℝ) - 1) ^ ((l : ℤ) - (p : ℤ) - 1) ≤
      (((cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord).card : ℝ) := by
  rcases hpl.eq_or_lt with rfl | hlt
  · have hw₀_cyc : w₀ ∈ cycWordSphereFinset α p := by
      rw [mem_wordSphereFinset_iff] at hw₀
      exact (mem_cycWordSphereFinset_iff α).mpr ⟨hw₀, hcr rfl⟩
    rw [card_cycWordSphereFinset_filter_prefix_eq_one α hw₀_cyc]
    push_cast
    rw [show (p : ℤ) - (p : ℤ) - 1 = -1 by ring, zpow_neg_one]
    have hr1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hr
    have hpos : 0 < 2 * (Fintype.card α : ℝ) - 1 := by linarith
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  · have hnat := card_cycWordSphereFinset_filter_prefix_ge α hr hp hlt hw₀
    have hcast :
        ((2 * Fintype.card α - 2 : ℕ) : ℝ) *
            ((2 * Fintype.card α - 1 : ℕ) : ℝ) ^ (l - p - 1) ≤
          (((cycWordSphereFinset α l).filter fun w ↦ w₀.toWord <+: w.toWord).card : ℝ) := by
      exact_mod_cast hnat
    have hexp : ((l : ℤ) - (p : ℤ) - 1) = ((l - p - 1 : ℕ) : ℤ) := by omega
    have h2 : 2 ≤ 2 * Fintype.card α := by omega
    have h1 : 1 ≤ 2 * Fintype.card α := by omega
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1] at hcast
    rwa [hexp, zpow_natCast]

end FinsetCounting

end CyclicallyReducedSpheres

section CyclicRotationsAndPowerFree

variable {α : Type*}

/-- Cyclic rotation of a cyclically reduced word is freely reduced. -/
theorem IsCyclicallyReduced.isReduced_rotate {L : List (α × Bool)} (h : IsCyclicallyReduced L)
    (d : ℕ) : IsReduced (L.rotate d) :=
  (h.rotate d).isReduced

/-- Formal inversion of a cyclically rotated word reverses the rotation offset. -/
theorem invRev_rotate (L : List (α × Bool)) (d : ℕ) :
    invRev (L.rotate d) = (invRev L).rotate (L.length - d % L.length) := by
  by_cases hne : L = []
  · subst hne; simp [invRev]
  · have hpos : 0 < L.length := List.length_pos_iff.mpr hne
    set k := d % L.length
    have hk_lt : k < L.length := Nat.mod_lt d hpos
    have hsplit : L.rotate d = L.drop k ++ L.take k := List.rotate_eq_drop_append_take_mod
    have hk_inv : L.length - k ≤ (invRev L).length := by rw [invRev_length]; omega
    rw [hsplit, invRev_append, List.rotate_eq_drop_append_take hk_inv]
    congr 1
    · simp only [invRev, List.drop_reverse, List.length_map, List.map_take]
      rw [show L.length - (L.length - k) = k by omega]
    · simp only [invRev, List.take_reverse, List.length_map, List.map_drop]
      rw [show L.length - (L.length - k) = k by omega]

private lemma hasWordPeriod_append_self_of_rotate_eq {L : List (α × Bool)} {k : ℕ}
    (hk : k < L.length) (hrot : L.rotate k = L) :
    (L ++ L).HasWordPeriod k := by
  have hmod_step : ∀ i (hi : i < L.length), L[(i + k) % L.length]'(Nat.mod_lt _ (by omega)) =
      L[i] := by
    intro i hi
    have h1 : (L.rotate k)[i]'(by simp [hi]) =
        L[(i + k) % L.length]'(Nat.mod_lt _ (by omega)) := List.getElem_rotate L k i _
    have h2 : (L.rotate k)[i]'(by simp [hi]) = L[i] := by simp [hrot]
    exact h1.symm.trans h2
  have h2 : ∀ j (hj : j < (L ++ L).length),
      (L ++ L)[j] = L[j % L.length]'(Nat.mod_lt j (by omega)) := by
    intro j hj
    by_cases hjL : j < L.length
    · rw [List.getElem_append_left hjL]
      simp only [Nat.mod_eq_of_lt hjL]
    · have hjL' : L.length ≤ j := by omega
      have hsub : j - L.length < L.length := by rw [List.length_append] at hj; omega
      have hmod : j % L.length = j - L.length := by
        conv_lhs => rw [← Nat.sub_add_cancel hjL']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [List.getElem_append_right hjL']
      simp only [hmod]
  rw [List.hasWordPeriod_iff]
  intro i hi
  rw [h2 (i + k) hi, h2 i (by omega)]
  have h_eq : (i + k) % L.length = (i % L.length + k) % L.length :=
    (Nat.mod_add_mod i L.length k).symm
  simpa only [h_eq] using hmod_step (i % L.length) (Nat.mod_lt i (by omega))

variable [DecidableEq α]

/-- Left cyclic rotation of `w : FreeGroup α` by `d` letters on its reduced word. -/
def cyclicRotate (w : FreeGroup α) (d : ℕ) : FreeGroup α :=
  mk (w.toWord.rotate d)

/-- Definitional unfolding of `FreeGroup.cyclicRotate`. -/
lemma cyclicRotate_def (w : FreeGroup α) (d : ℕ) :
    cyclicRotate w d = mk (w.toWord.rotate d) := rfl

/-- Rotating by `0` leaves any element of `FreeGroup α` unchanged. -/
@[simp, grind =]
lemma cyclicRotate_zero (w : FreeGroup α) : cyclicRotate w 0 = w := by
  rw [cyclicRotate_def, List.rotate_zero, mk_toWord]

/-- Rotating the identity element yields `1`. -/
@[simp]
lemma cyclicRotate_one (d : ℕ) : cyclicRotate (1 : FreeGroup α) d = 1 := by
  rw [cyclicRotate_def, toWord_one, List.rotate_nil, ← one_eq_mk]

/-- Rotating by the full reduced word length returns the original element. -/
@[simp]
lemma cyclicRotate_length (w : FreeGroup α) : cyclicRotate w w.toWord.length = w := by
  rw [cyclicRotate_def, List.rotate_length, mk_toWord]

/-- `cyclicRotate` depends only on the shift modulo `w.toWord.length`. -/
lemma cyclicRotate_mod (w : FreeGroup α) (d : ℕ) :
    cyclicRotate w (d % w.toWord.length) = cyclicRotate w d := by
  rw [cyclicRotate_def, List.rotate_mod, ← cyclicRotate_def]

/-- When `w.toWord` is cyclically reduced, the reduced word of `cyclicRotate w d` is
`w.toWord.rotate d`. -/
theorem IsCyclicallyReduced.toWord_cyclicRotate {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (d : ℕ) :
    (cyclicRotate w d).toWord = w.toWord.rotate d := by
  rw [cyclicRotate_def, toWord_mk, (hw.isReduced_rotate d).reduce_eq]

/-- Cyclic rotation of a cyclically reduced element remains cyclically reduced. -/
theorem IsCyclicallyReduced.isCyclicallyReduced_cyclicRotate {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (d : ℕ) :
    IsCyclicallyReduced (cyclicRotate w d).toWord := by
  rw [hw.toWord_cyclicRotate]
  exact hw.rotate d

/-- Cyclic rotation of a cyclically reduced element preserves reduced word length. -/
@[simp]
theorem IsCyclicallyReduced.length_toWord_cyclicRotate {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (d : ℕ) :
    (cyclicRotate w d).toWord.length = w.toWord.length := by
  rw [hw.toWord_cyclicRotate, List.length_rotate]

/-- Successive cyclic rotations of a cyclically reduced element add shift distances. -/
theorem IsCyclicallyReduced.cyclicRotate_cyclicRotate {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (d₁ d₂ : ℕ) :
    cyclicRotate (cyclicRotate w d₁) d₂ = cyclicRotate w (d₁ + d₂) := by
  rw [cyclicRotate_def, hw.toWord_cyclicRotate, List.rotate_rotate, ← cyclicRotate_def]

/-- Every cyclic rotation `cyclicRotate w d` is conjugate to `w` in `FreeGroup α`. -/
theorem cyclicRotate_conj (w : FreeGroup α) (d : ℕ) :
    ∃ g : FreeGroup α, cyclicRotate w d = g * w * g⁻¹ := by
  by_cases hw : w.toWord = []
  · have hw1 : w = 1 := toWord_eq_nil_iff.mp hw
    subst hw1
    exact ⟨1, by simp⟩
  · set k := d % w.toWord.length
    set p := mk (w.toWord.take k)
    refine ⟨p⁻¹, ?_⟩
    rw [cyclicRotate_def, List.rotate_eq_drop_append_take_mod, inv_inv]
    have hsplit : w.toWord.take k ++ w.toWord.drop k = w.toWord :=
      List.take_append_drop k w.toWord
    calc
      mk (w.toWord.drop k ++ w.toWord.take k) = mk (w.toWord.drop k) * p := by rw [← mul_mk]
      _ = p⁻¹ * (p * mk (w.toWord.drop k)) * p := by group
      _ = p⁻¹ * w * p := by rw [mul_mk, hsplit, mk_toWord]

/-- Inverting a cyclic rotation yields a cyclic rotation of the inverse. -/
theorem cyclicRotate_inv (w : FreeGroup α) (d : ℕ) :
    (cyclicRotate w d)⁻¹ = cyclicRotate w⁻¹ (w.toWord.length - d % w.toWord.length) := by
  rw [cyclicRotate_def, inv_mk, invRev_rotate, ← toWord_inv, ← cyclicRotate_def]

/-- The finite symmetrized closure `W^S` of a relator list `W : List (FreeGroup α)`: all cyclic
rotations `cyclicRotate w d` and their inverses `(cyclicRotate w d)⁻¹` for `w ∈ W` and
`0 ≤ d < w.toWord.length`. -/
def cyclicSymmFinset (W : List (FreeGroup α)) : Finset (FreeGroup α) :=
  W.toFinset.biUnion fun w ↦
    (Finset.range w.toWord.length).biUnion fun d ↦ {cyclicRotate w d, (cyclicRotate w d)⁻¹}

/-- Definitional unfolding of `FreeGroup.cyclicSymmFinset`. -/
lemma cyclicSymmFinset_def (W : List (FreeGroup α)) :
    cyclicSymmFinset W =
      W.toFinset.biUnion fun w ↦
        (Finset.range w.toWord.length).biUnion fun d ↦
          {cyclicRotate w d, (cyclicRotate w d)⁻¹} := rfl

/-- Membership characterization for `FreeGroup.cyclicSymmFinset`. -/
@[simp, grind =]
theorem mem_cyclicSymmFinset_iff {W : List (FreeGroup α)} {u : FreeGroup α} :
    u ∈ cyclicSymmFinset W ↔
      ∃ w ∈ W, ∃ d < w.toWord.length, u = cyclicRotate w d ∨ u = (cyclicRotate w d)⁻¹ := by
  simp only [cyclicSymmFinset_def, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]

/-- The symmetrized closure of the empty relator list is empty. -/
@[simp]
lemma cyclicSymmFinset_nil : cyclicSymmFinset ([] : List (FreeGroup α)) = ∅ := by
  ext u
  simp

/-- Inversion preserves `cyclicSymmFinset W`. -/
lemma inv_mem_cyclicSymmFinset_iff {W : List (FreeGroup α)} {u : FreeGroup α} :
    u⁻¹ ∈ cyclicSymmFinset W ↔ u ∈ cyclicSymmFinset W := by
  simp only [mem_cyclicSymmFinset_iff]
  constructor
  · rintro ⟨w, hw, d, hd, h | h⟩
    · exact ⟨w, hw, d, hd, Or.inr (inv_eq_iff_eq_inv.mp h)⟩
    · exact ⟨w, hw, d, hd, Or.inl (by simpa using h)⟩
  · rintro ⟨w, hw, d, hd, h | h⟩
    · exact ⟨w, hw, d, hd, Or.inr (by simp [h])⟩
    · exact ⟨w, hw, d, hd, Or.inl (by simp [h])⟩

/-- Sublists have contained symmetrized closures. -/
theorem cyclicSymmFinset_mono {U W : List (FreeGroup α)} (hUW : List.Sublist U W) :
    cyclicSymmFinset U ⊆ cyclicSymmFinset W := by
  intro u hu
  rw [mem_cyclicSymmFinset_iff] at hu ⊢
  obtain ⟨w, hw, d, hd, h⟩ := hu
  exact ⟨w, hUW.subset hw, d, hd, h⟩

/-- If `W` consists of cyclically reduced words, then `cyclicSymmFinset W` is closed under
arbitrary cyclic rotations. -/
theorem IsCyclicallyReduced.cyclicRotate_mem_cyclicSymmFinset {W : List (FreeGroup α)}
    (hW : ∀ w ∈ W, IsCyclicallyReduced w.toWord) {u : FreeGroup α}
    (hu : u ∈ cyclicSymmFinset W) (d : ℕ) :
    cyclicRotate u d ∈ cyclicSymmFinset W := by
  rw [mem_cyclicSymmFinset_iff] at hu ⊢
  obtain ⟨w, hw, d₀, hd₀, rfl | rfl⟩ := hu
  · have hw_cr := hW w hw
    have hpos : 0 < w.toWord.length := by omega
    refine ⟨w, hw, (d₀ + d) % w.toWord.length, Nat.mod_lt _ hpos, Or.inl ?_⟩
    rw [hw_cr.cyclicRotate_cyclicRotate, cyclicRotate_mod]
  · have hw_cr := hW w hw
    have hpos : 0 < w.toWord.length := by omega
    rw [cyclicRotate_inv]
    have hlen : w⁻¹.toWord.length = w.toWord.length := by simp
    have hw_inv_cr : IsCyclicallyReduced w⁻¹.toWord := isCyclicallyReduced_toWord_inv_iff.mpr hw_cr
    rw [hw_inv_cr.cyclicRotate_cyclicRotate]
    set k := ((w.toWord.length - d₀ % w.toWord.length) + d) % w.toWord.length
    have hk : k < w.toWord.length := Nat.mod_lt _ hpos
    refine ⟨w, hw, (w.toWord.length - k) % w.toWord.length, Nat.mod_lt _ hpos, Or.inr ?_⟩
    have hinv_back : (cyclicRotate w ((w.toWord.length - k) % w.toWord.length))⁻¹ =
        cyclicRotate w⁻¹ k := by
      rw [cyclicRotate_inv, Nat.mod_eq_of_lt (Nat.mod_lt _ hpos)]
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, Nat.sub_zero, ← hlen, Nat.mod_self, Nat.sub_zero,
          cyclicRotate_length, cyclicRotate_zero]
      · have hmod : (w.toWord.length - k) % w.toWord.length = w.toWord.length - k :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod, show w.toWord.length - (w.toWord.length - k) = k by omega]
    rw [hinv_back, ← cyclicRotate_mod, hlen]

/-- If `u` and `w` are cyclically reduced and `u ∈ cyclicSymmFinset [w]`, then
`cyclicSymmFinset [u] = cyclicSymmFinset [w]`. -/
theorem IsCyclicallyReduced.cyclicSymmFinset_singleton_eq_of_mem {u w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hu : u ∈ cyclicSymmFinset [w]) :
    cyclicSymmFinset [u] = cyclicSymmFinset [w] := by
  have hu_cr : IsCyclicallyReduced u.toWord := by
    rw [mem_cyclicSymmFinset_iff] at hu
    obtain ⟨w', hw', d, _, heq | heq⟩ := hu
    · have hw'_eq : w' = w := List.mem_singleton.mp hw'
      rw [hw'_eq] at heq
      rw [heq]
      exact hw.isCyclicallyReduced_cyclicRotate d
    · have hw'_eq : w' = w := List.mem_singleton.mp hw'
      rw [hw'_eq] at heq
      rw [heq]
      exact isCyclicallyReduced_toWord_inv_iff.mpr (hw.isCyclicallyReduced_cyclicRotate d)
  have hsub : ∀ {x y : FreeGroup α}, IsCyclicallyReduced y.toWord → x ∈ cyclicSymmFinset [y] →
      cyclicSymmFinset [x] ⊆ cyclicSymmFinset [y] := by
    intro x y hy hxy z hz
    rw [mem_cyclicSymmFinset_iff] at hz
    obtain ⟨x', hx', d, _, heq | heq⟩ := hz
    · have hx'_eq : x' = x := List.mem_singleton.mp hx'
      rw [hx'_eq] at heq
      rw [heq]
      exact IsCyclicallyReduced.cyclicRotate_mem_cyclicSymmFinset (by simpa using hy) hxy d
    · have hx'_eq : x' = x := List.mem_singleton.mp hx'
      rw [hx'_eq] at heq
      rw [heq]
      exact inv_mem_cyclicSymmFinset_iff.mpr
        (IsCyclicallyReduced.cyclicRotate_mem_cyclicSymmFinset (by simpa using hy) hxy d)
  refine Finset.Subset.antisymm (hsub hw hu) (hsub hu_cr ?_)
  rw [mem_cyclicSymmFinset_iff] at hu
  obtain ⟨w', hw', d, hd, heq | heq⟩ := hu
  · have hw'_eq : w' = w := List.mem_singleton.mp hw'
    rw [hw'_eq] at hd heq
    have hpos : 0 < u.toWord.length := by
      have hlen := hw.length_toWord_cyclicRotate d
      rw [← heq] at hlen
      omega
    have hlen_u : u.toWord.length = w.toWord.length := by
      rw [heq, hw.length_toWord_cyclicRotate]
    refine mem_cyclicSymmFinset_iff.mpr ⟨u, List.mem_singleton.mpr rfl,
      (u.toWord.length - d % u.toWord.length) % u.toWord.length, Nat.mod_lt _ hpos, Or.inl ?_⟩
    rw [cyclicRotate_mod, hlen_u, heq, hw.cyclicRotate_cyclicRotate,
      show d + (w.toWord.length - d % w.toWord.length) =
        w.toWord.length * (d / w.toWord.length + 1) by
        have hdm := Nat.div_add_mod d w.toWord.length
        rw [Nat.mul_add, Nat.mul_one]
        omega,
      cyclicRotate_def, List.rotate_length_mul, mk_toWord]
  · have hw'_eq : w' = w := List.mem_singleton.mp hw'
    rw [hw'_eq] at hd heq
    have hpos : 0 < u.toWord.length := by
      have hlen := hw.length_toWord_cyclicRotate d
      rw [← inv_inv (cyclicRotate w d), ← heq, toWord_inv, invRev_length] at hlen
      omega
    have hu_mem : u ∈ cyclicSymmFinset [u] :=
      mem_cyclicSymmFinset_iff.mpr ⟨u, List.mem_singleton.mpr rfl, 0, hpos,
        Or.inl (cyclicRotate_zero u).symm⟩
    have hu_inv : u⁻¹ ∈ cyclicSymmFinset [u] := inv_mem_cyclicSymmFinset_iff.mpr hu_mem
    have hw_eq : w = cyclicRotate u⁻¹ (w.toWord.length - d) := by
      rw [heq, inv_inv, hw.cyclicRotate_cyclicRotate,
        show d + (w.toWord.length - d) = w.toWord.length by omega, cyclicRotate_length]
    rw [hw_eq]
    exact IsCyclicallyReduced.cyclicRotate_mem_cyclicSymmFinset (by simpa using hu_cr) hu_inv _

/-- The symmetrized closure of a single word `w` has cardinality at most `2 * w.toWord.length`. -/
theorem card_cyclicSymmFinset_singleton_le (w : FreeGroup α) :
    (cyclicSymmFinset [w]).card ≤ 2 * w.toWord.length := by
  let f : Fin w.toWord.length × Bool → FreeGroup α := fun ⟨d, s⟩ ↦
    if s then cyclicRotate w d.val else (cyclicRotate w d.val)⁻¹
  have hsub : cyclicSymmFinset [w] ⊆ Finset.univ.image f := by
    intro u hu
    rw [mem_cyclicSymmFinset_iff] at hu
    obtain ⟨w', hw', d, hd, h⟩ := hu
    have hw'_eq : w' = w := List.mem_singleton.mp hw'
    rw [hw'_eq] at hd h
    rw [Finset.mem_image]
    rcases h with rfl | rfl
    · exact ⟨(⟨d, hd⟩, true), Finset.mem_univ _, rfl⟩
    · exact ⟨(⟨d, hd⟩, false), Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
  simp [Fintype.card_prod, mul_comm]

private lemma ne_inv_cyclicRotate_of_cr {u : FreeGroup α} (hu : IsCyclicallyReduced u.toWord)
    (hu1 : u ≠ 1) (k : ℕ) : u ≠ (cyclicRotate u k)⁻¹ := by
  intro heq
  have hu_ne : u.toWord ≠ [] := toWord_eq_nil_iff.not.mpr hu1
  have hword_eq : u.toWord = invRev (u.toWord.rotate k) := by
    have hc := congrArg toWord heq
    rwa [toWord_inv, hu.toWord_cyclicRotate] at hc
  set m := k % u.toWord.length
  set x := u.toWord.take m
  set y := u.toWord.drop m
  have hxy : u.toWord = x ++ y := (List.take_append_drop m u.toWord).symm
  have hrot : u.toWord.rotate k = y ++ x := List.rotate_eq_drop_append_take_mod
  rw [hrot, invRev_append] at hword_eq
  conv_lhs at hword_eq => rw [hxy]
  have hx_len : x.length = (invRev x).length := by rw [invRev_length]
  obtain ⟨hx_inv, hy_inv⟩ := List.append_inj hword_eq hx_len
  have hx_nil : x = [] := by
    by_contra hx0
    exact (isReduced_toWord (x := u) |>.infix ⟨[], y, by simp [← hxy]⟩).invRev_ne_self
      hx0 hx_inv.symm
  have hy_nil : y = [] := by
    by_contra hy0
    exact (isReduced_toWord (x := u) |>.infix ⟨x, [], by simp [← hxy]⟩).invRev_ne_self
      hy0 hy_inv.symm
  apply hu_ne
  rw [hxy, hx_nil, hy_nil, List.nil_append]

/-- A nonempty cyclically reduced word never equals the inverse of a cyclic rotation of
itself. -/
theorem IsCyclicallyReduced.cyclicRotate_ne_inv_cyclicRotate {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hw1 : w ≠ 1) (d₁ d₂ : ℕ) :
    cyclicRotate w d₁ ≠ (cyclicRotate w d₂)⁻¹ := by
  intro heq
  set L := w.toWord
  have hL_ne : L ≠ [] := toWord_eq_nil_iff.not.mpr hw1
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL_ne
  set u := cyclicRotate w d₁
  have hu_cr : IsCyclicallyReduced u.toWord := hw.isCyclicallyReduced_cyclicRotate d₁
  have hu1 : u ≠ 1 := by
    intro h1
    have hlen : u.toWord.length = L.length := hw.length_toWord_cyclicRotate d₁
    rw [h1, toWord_one, List.length_nil] at hlen
    omega
  set k := L.length - d₁ % L.length + d₂ % L.length
  have hrot : cyclicRotate u k = cyclicRotate w d₂ := by
    rw [show u = cyclicRotate w (d₁ % L.length) from (cyclicRotate_mod w d₁).symm,
      hw.cyclicRotate_cyclicRotate,
      show d₁ % L.length + k = L.length + d₂ % L.length by
        have hm := Nat.mod_lt d₁ hpos; omega,
      ← hw.cyclicRotate_cyclicRotate, cyclicRotate_length, cyclicRotate_mod]
  exact ne_inv_cyclicRotate_of_cr hu_cr hu1 k (hrot ▸ heq)

private lemma isCyclicallyReduced_root_of_pow {w u : FreeGroup α} {n : ℕ}
    (hw : IsCyclicallyReduced w.toWord) (hn : 2 ≤ n) (hpow : w = u ^ n) :
    IsCyclicallyReduced u.toWord := by
  have hn0 : n ≠ 0 := by omega
  have hto : w.toWord = reduceCyclically.conjugator u.toWord ++
      (List.replicate n (reduceCyclically u.toWord)).flatten ++
      invRev (reduceCyclically.conjugator u.toWord) := by
    rw [hpow, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord n]
    simp only [hn0, ↓reduceIte]
  have hc_nil : reduceCyclically.conjugator u.toWord = [] := by
    by_contra hne
    set c := reduceCyclically.conjugator u.toWord
    set a := c.head hne
    have hc_cons : a :: c.tail = c := List.cons_head_tail hne
    have hlast_inv : (invRev c).getLast? = some (a.1, !a.2) := by
      rw [invRev, ← hc_cons, List.map_cons, List.reverse_cons, List.getLast?_concat]
    have hw_head : w.toWord.head? = some a := by
      rw [hto, List.append_assoc, List.head?_append_of_ne_nil _ hne, ← hc_cons, List.head?_cons]
    have hw_last : w.toWord.getLast? = some (a.1, !a.2) := by
      rw [hto, List.getLast?_append_of_ne_nil _ (by simp [invRev, hne]), hlast_inv]
    have hbad := hw.2 (a.1, !a.2) hw_last a hw_head rfl
    cases ha2 : a.2 <;> simp [ha2] at hbad
  have hu_eq : reduceCyclically u.toWord = u.toWord := by
    have hconj := reduceCyclically.conj_conjugator_reduceCyclically u.toWord
    rw [hc_nil, invRev, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil] at hconj
    exact hconj
  rw [← hu_eq]
  exact reduceCyclically.isCyclicallyReduced isReduced_toWord

/-- For any nontrivial cyclically reduced word `w : FreeGroup α`, its symmetrized closure
`(w)^S` has full size `2 * w.toWord.length` if and only if `w` is not a proper power. -/
theorem IsCyclicallyReduced.card_cyclicSymmFinset_singleton_eq_iff {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hw1 : w ≠ 1) :
    (cyclicSymmFinset [w]).card = 2 * w.toWord.length ↔ ¬ TauCeti.IsProperPower w := by
  let f : Fin w.toWord.length × Bool → FreeGroup α := fun ⟨d, s⟩ ↦
    if s then cyclicRotate w d.val else (cyclicRotate w d.val)⁻¹
  have himg : cyclicSymmFinset [w] = Finset.univ.image f := by
    ext u
    rw [mem_cyclicSymmFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨w', hw', d, hd, h⟩
      obtain rfl := List.mem_singleton.mp hw'
      rcases h with rfl | rfl
      · exact ⟨(⟨d, hd⟩, true), Finset.mem_univ _, rfl⟩
      · exact ⟨(⟨d, hd⟩, false), Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨⟨d, hd⟩, _ | _⟩, -, rfl⟩
      · exact ⟨w, List.mem_singleton.mpr rfl, d, hd, Or.inr rfl⟩
      · exact ⟨w, List.mem_singleton.mpr rfl, d, hd, Or.inl rfl⟩
  have hcard_dom : (Finset.univ : Finset (Fin w.toWord.length × Bool)).card = 2 * w.toWord.length :=
    by simp [Fintype.card_prod, mul_comm]
  have hcard_iff_inj :
      (cyclicSymmFinset [w]).card = 2 * w.toWord.length ↔ Function.Injective f := by
    rw [himg, ← hcard_dom, Finset.card_image_iff, Finset.coe_univ, Set.injOn_univ]
  rw [hcard_iff_inj]
  constructor
  · intro hinj hpow_w
    rw [TauCeti.isProperPower_iff] at hpow_w
    obtain ⟨u, n, hn, hpow⟩ := hpow_w
    have hu_cr : IsCyclicallyReduced u.toWord := isCyclicallyReduced_root_of_pow hw hn hpow
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [one_pow] at hpow
      exact hw1 hpow
    have hpos_u : 0 < u.toWord.length := List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hu1)
    have hw_word : w.toWord = (List.replicate n u.toWord).flatten := by
      rw [hpow, toWord_pow_of_isCyclicallyReduced hu_cr n]
    have hw_len : w.toWord.length = n * u.toWord.length := by
      rw [hw_word, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hu_lt : u.toWord.length < w.toWord.length := by rw [hw_len]; nlinarith
    have hpos_w : 0 < w.toWord.length := by omega
    have hrot_eq : w.toWord.rotate u.toWord.length = w.toWord := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
      conv_lhs =>
        rw [hw_word, List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq,
          ← List.flatten_concat, ← List.replicate_succ']
      exact hw_word.symm
    have hcol : f (⟨u.toWord.length, hu_lt⟩, true) = f (⟨0, hpos_w⟩, true) := by
      dsimp only [f]
      rw [cyclicRotate_zero, cyclicRotate_def, hrot_eq, mk_toWord]
    have heq_arg := hinj (a₁ := (⟨u.toWord.length, hu_lt⟩, true)) (a₂ := (⟨0, hpos_w⟩, true)) hcol
    have hfin := congrArg (fun p : Fin w.toWord.length × Bool ↦ p.1.val) heq_arg
    dsimp only at hfin
    omega
  · intro hnot ⟨⟨d₁, hd₁⟩, s₁⟩ ⟨⟨d₂, hd₂⟩, s₂⟩ hfx
    dsimp only [f] at hfx
    have hsame : ∀ {a b : ℕ} (ha : a < w.toWord.length) (hb : b < w.toWord.length),
        a < b → cyclicRotate w a = cyclicRotate w b → False := by
      intro a b ha hb hab hrot
      have hrot2 : cyclicRotate w (b - a) = w := by
        have hstep := congrArg (fun x ↦ cyclicRotate x (w.toWord.length - a)) hrot
        rw [hw.cyclicRotate_cyclicRotate, hw.cyclicRotate_cyclicRotate,
          show a + (w.toWord.length - a) = w.toWord.length by omega, cyclicRotate_length,
          show b + (w.toWord.length - a) = w.toWord.length + (b - a) by omega,
          ← hw.cyclicRotate_cyclicRotate, cyclicRotate_length] at hstep
        exact hstep.symm
      have hword_rot : w.toWord.rotate (b - a) = w.toWord := by
        have hc := congrArg toWord hrot2
        rwa [hw.toWord_cyclicRotate] at hc
      set L := w.toWord
      set k := b - a
      have hk_pos : 0 < k := by omega
      have hk_lt : k < L.length := by omega
      have hper_k : (L ++ L).HasWordPeriod k :=
        hasWordPeriod_append_self_of_rotate_eq hk_lt hword_rot
      have hper_L : (L ++ L).HasWordPeriod L.length := by
        simpa using List.hasWordPeriod_replicate_flatten 2 L
      set d := Nat.gcd k L.length
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left L.length hk_pos
      have hd_le_k : d ≤ k := Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k L.length)
      have hd_lt : d < L.length := lt_of_le_of_lt hd_le_k hk_lt
      have hlen_ge : k + L.length - d ≤ (L ++ L).length := by rw [List.length_append]; omega
      have hper_d_2 : (L ++ L).HasWordPeriod d := hper_k.gcd hk_pos (by omega) hper_L hlen_ge
      have hper_d : L.HasWordPeriod d := by
        simpa using hper_d_2.of_prefix (List.prefix_append L L)
      have hd_dvd : d ∣ L.length := Nat.gcd_dvd_right k L.length
      have hrep := List.eq_replicate_flatten_take_of_hasWordPeriod hper_d hd_dvd
      set q := L.length / d
      have hq_ge : 2 ≤ q := by
        have hq_mul : q * d = L.length := Nat.div_mul_cancel hd_dvd
        by_contra hq_lt
        have hq_le1 : q ≤ 1 := by omega
        have hmul_le : q * d ≤ 1 * d := Nat.mul_le_mul_right d hq_le1
        omega
      set u := mk (L.take d)
      have hu_red : IsReduced (L.take d) := isReduced_toWord.infix (List.take_prefix d L).isInfix
      have hu_cr : IsCyclicallyReduced u.toWord := by
        rw [toWord_mk, hu_red.reduce_eq]
        have hu_len : (L.take d).length = d := List.length_take_of_le hd_lt.le
        have htake_ne : L.take d ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [isCyclicallyReduced_of_ne_nil hu_red htake_ne]
        intro hbad
        have hL_pos : 0 < L.length := hd_pos.trans hd_lt
        have h1 : (L.take d).getLast htake_ne = L[d - 1]'(by omega) := by
          rw [List.getLast_eq_getElem htake_ne]
          simp only [hu_len, List.getElem_take]
        have h2 : (L.take d).head htake_ne = L[0]'hL_pos := by
          rw [← List.getElem_zero (by rw [hu_len]; exact hd_pos), List.getElem_take]
        rw [h1, h2] at hbad
        have h_L_d : L[d]'hd_lt = L[0]'hL_pos := by
          simpa using List.hasWordPeriod_iff.mp hper_d 0 (by omega)
        have hd_w_lt : (d - 1) + 1 < w.toWord.length := by
          change (d - 1) + 1 < L.length
          omega
        have hadj := (List.isChain_iff_getElem.mp (isReduced_toWord (x := w))) (d - 1) hd_w_lt
        have hd_eq : d - 1 + 1 = d := by omega
        have h_get : (w.toWord[d - 1 + 1]'hd_w_lt) = L[0]'hL_pos := by
          change L[d - 1 + 1]'hd_w_lt = L[0]'hL_pos
          simp only [hd_eq, h_L_d]
        rw [h_get] at hadj
        have hfst := congrArg Prod.fst hbad
        have heq_bool : (L[d - 1]'(by omega)).2 = (L[0]'hL_pos).2 := hadj hfst
        rw [hbad] at heq_bool
        cases h0 : (L[0]'hL_pos).2 <;> simp [h0] at heq_bool
      have hpow_u : w = u ^ q := by
        apply toWord_injective
        rw [toWord_pow_of_isCyclicallyReduced hu_cr q, toWord_mk, hu_red.reduce_eq]
        exact hrep
      exact hnot (TauCeti.isProperPower_iff.mpr ⟨u, q, hq_ge, hpow_u⟩)
    cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfx
    · have hfx' : cyclicRotate w d₁ = cyclicRotate w d₂ := inv_injective hfx
      rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
      · exact False.elim (hsame hd₁ hd₂ hlt hfx')
      · rfl
      · exact False.elim (hsame hd₂ hd₁ hgt hfx'.symm)
    · exact False.elim (hw.cyclicRotate_ne_inv_cyclicRotate hw1 d₂ d₁ hfx.symm)
    · exact False.elim (hw.cyclicRotate_ne_inv_cyclicRotate hw1 d₁ d₂ hfx)
    · rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
      · exact False.elim (hsame hd₁ hd₂ hlt hfx)
      · rfl
      · exact False.elim (hsame hd₂ hd₁ hgt hfx.symm)

/-- Strict inequality characterization of proper powers among nontrivial cyclically reduced
words. -/
theorem IsCyclicallyReduced.card_cyclicSymmFinset_singleton_lt_iff {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hw1 : w ≠ 1) :
    (cyclicSymmFinset [w]).card < 2 * w.toWord.length ↔ TauCeti.IsProperPower w := by
  have hle := card_cyclicSymmFinset_singleton_le w
  have heq := hw.card_cyclicSymmFinset_singleton_eq_iff hw1
  constructor
  · intro hlt
    by_contra hnot
    exact hlt.ne (heq.mpr hnot)
  · intro hpow
    exact lt_of_le_of_ne hle (mt heq.mp (not_not.mpr hpow))

/-- Sharpness at the empty word `1`: `(1)^S` has size `0 = 2 * |1|`, yet `1 = 1 ^ 2` is a
proper power in `FreeGroup α`. -/
theorem card_cyclicSymmFinset_one_and_isProperPower :
    (cyclicSymmFinset [(1 : FreeGroup α)]).card = 2 * (1 : FreeGroup α).toWord.length ∧
      TauCeti.IsProperPower (1 : FreeGroup α) := by
  refine ⟨?_, TauCeti.IsProperPower.one⟩
  have heq : cyclicSymmFinset [(1 : FreeGroup α)] = ∅ := by
    ext u; simp
  simp [heq]

/-- Positive witness: `FreeGroup.of (0 : Fin 2)` has cyclic closure of size `2 = 2 * 1` and is
power-free. -/
theorem card_cyclicSymmFinset_singleton_of :
    (cyclicSymmFinset [of (0 : Fin 2)]).card = 2 * (of (0 : Fin 2)).toWord.length ∧
      ¬ TauCeti.IsProperPower (of (0 : Fin 2)) := by
  have hcr : IsCyclicallyReduced (of (0 : Fin 2)).toWord := by simp
  have hne : of (0 : Fin 2) ≠ 1 := of_ne_one _
  have hnot := not_isProperPower_of (0 : Fin 2)
  exact ⟨(hcr.card_cyclicSymmFinset_singleton_eq_iff hne).mpr hnot, hnot⟩

/-- Negative witness: `of (0 : Fin 2) ^ 2` has cyclic closure of size `2 < 4` and is a proper
power. -/
theorem card_cyclicSymmFinset_singleton_of_sq :
    (cyclicSymmFinset [of (0 : Fin 2) ^ 2]).card < 2 * (of (0 : Fin 2) ^ 2).toWord.length ∧
      TauCeti.IsProperPower (of (0 : Fin 2) ^ 2) := by
  have hcr : IsCyclicallyReduced (of (0 : Fin 2) ^ 2).toWord := by
    simpa [toWord_of_pow] using
      (IsCyclicallyReduced.singleton (x := ((0 : Fin 2), true))).flatten_replicate 2
  have hne : of (0 : Fin 2) ^ 2 ≠ 1 := by
    intro h
    have hc := congrArg toWord h
    simp at hc
  have hpow := isProperPower_of_sq (0 : Fin 2)
  exact ⟨(hcr.card_cyclicSymmFinset_singleton_lt_iff hne).mpr hpow, hpow⟩

/-- Commutator witness: the commutator `⁅of (0 : Fin 2), of (1 : Fin 2)⁆` has cyclic closure
of full size `8 = 2 * 4` and is power-free. -/
theorem card_cyclicSymmFinset_singleton_commutator :
    (cyclicSymmFinset [⁅of (0 : Fin 2), of (1 : Fin 2)⁆]).card =
        2 * ⁅of (0 : Fin 2), of (1 : Fin 2)⁆.toWord.length ∧
      ¬ TauCeti.IsProperPower ⁅of (0 : Fin 2), of (1 : Fin 2)⁆ := by
  have hword : ⁅of (0 : Fin 2), of (1 : Fin 2)⁆.toWord =
      [((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false)] := by
    decide
  have hcr : IsCyclicallyReduced ⁅of (0 : Fin 2), of (1 : Fin 2)⁆.toWord := by
    rw [hword, show [((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false),
      ((1 : Fin 2), false)] =
      ((0 : Fin 2), true) :: [((1 : Fin 2), true), ((0 : Fin 2), false)] ++ [((1 : Fin 2), false)]
      by rfl, isCyclicallyReduced_cons_append_iff]
    refine ⟨?_, by simp⟩
    simp only [List.cons_append, IsReduced, List.isChain_cons_cons]
    decide
  have hne : ⁅of (0 : Fin 2), of (1 : Fin 2)⁆ ≠ 1 := by decide
  have hnot : ¬ TauCeti.IsProperPower ⁅of (0 : Fin 2), of (1 : Fin 2)⁆ :=
    not_isProperPower_commutator (by decide)
  exact ⟨(hcr.card_cyclicSymmFinset_singleton_eq_iff hne).mpr hnot, hnot⟩

end CyclicRotationsAndPowerFree

end FreeGroup
