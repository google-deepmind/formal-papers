module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Set.PowersetCard

/-!
# Maximal Decreasing Runs, Pop-Stack Sorting, and Value-Inversion Descent

Computable theory of maximal contiguous decreasing run decompositions
(`PaperLib.List.decreasingRuns`), Avis–Newborn pop-stack sorting (`PaperLib.List.popStackSort`,
`PaperLib.Equiv.Perm.popStackSort`), equivalence with the handicapped pop-stack machine
(`PaperLib.List.popStackMachine`), value-inversion inclusion and strict descent
(`PaperLib.Equiv.Perm.valueInversions`), finite termination and sorting time
(`PaperLib.Equiv.Perm.IsPopStackSortable`, `PaperLib.Equiv.Perm.popStackSortingTime`), run-length
displacement bounds, and concrete separating examples for weak-order and maximum-deletion
non-monotonicity.

## Main definitions

- `PaperLib.List.decreasingRuns`: maximal contiguous strictly decreasing run decomposition of a
  linearly ordered list.
- `PaperLib.List.popStackSort`: Avis–Newborn pop-stack sorting operator on lists, reversing each
  maximal decreasing run in place.
- `PaperLib.List.popStackMachineAux`, `PaperLib.List.popStackMachine`: state-transition function
  and output of the handicapped pop-stack machine.
- `PaperLib.Equiv.Perm.ofFinList`: computable permutation constructor from a one-line word
  permuting `List.finRange n`.
- `PaperLib.Equiv.Perm.popStackSort`: Avis–Newborn pop-stack sorting operator on
  `Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.valueInversions`: finset of value inversions `(a, b)` with `a < b` and
  `p.symm b < p.symm a`.
- `PaperLib.Equiv.Perm.IsPopStackSortable`, `PaperLib.Equiv.Perm.popStackSortingTime`:
  `t`-pop-stack sortability and minimum sorting time.

## Main results

- `PaperLib.List.flatten_decreasingRuns`, `PaperLib.List.decreasingRuns_flatten_eq`: existence and
  uniqueness of the maximal decreasing run decomposition.
- `PaperLib.List.popStackSort_eq_self_iff_pairwise_le`,
  `PaperLib.List.popStackSort_eq_self_iff_pairwise_lt_of_nodup`: fixed-point characterizations of
  list-level pop-stack sorting.
- `PaperLib.List.popStackMachine_eq_popStackSort`: equivalence of the handicapped pop-stack
  machine with run reversal.
- `PaperLib.List.abs_idxOf_popStackSort_sub_le`, `PaperLib.Equiv.Perm.abs_symm_popStackSort_sub_le`:
  run-length displacement bounds.
- `PaperLib.List.idxOf_popStackSort_lt_of_lt_of_idxOf_lt`,
  `PaperLib.List.idxOf_popStackSort_succ_lt_of_gt`: preservation of non-inversions and reversal of
  adjacent descents.
- `PaperLib.Equiv.Perm.popStackSort_eq_self_iff_eq_one`,
  `PaperLib.Equiv.Perm.valueInversions_eq_empty_iff`: identity fixed-point characterizations.
- `PaperLib.Equiv.Perm.valueInversions_popStackSort_subset`,
  `PaperLib.Equiv.Perm.card_valueInversions_popStackSort_lt_of_ne_one`: value-inversion inclusion
  and strict descent on non-identity permutations.
- `PaperLib.Equiv.Perm.exists_iterate_popStackSort_eq_one`,
  `PaperLib.Equiv.Perm.popStackSortingTime_le_iff`,
  `PaperLib.Equiv.Perm.popStackSortingTime_eq_iff`: finite termination and sorting-time API.
- `PaperLib.Equiv.Perm.exists_valueInversions_subset_not_popStackSort_mono`: failure of left
  weak-order monotonicity of `PaperLib.Equiv.Perm.popStackSort`.

## References

- D. Avis and M. Newborn, *On pop-stacks in series*, Utilitas Math. 19 (1981), 129–140.
- P. Ungar, *2N noncollinear points determine at least 2N directions*, J. Combin. Theory Ser. A
  33 (1982), 343–347, DOI `10.1016/0097-3165(82)90045-0`.
- A. Claesson and B. Á. Guðmundsson, *Enumerating permutations sortable by k passes through a
  pop-stack*, Adv. in Appl. Math. 108 (2019), 79–96, DOI `10.1016/j.aam.2019.04.002`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2011),
  DOI `10.1017/cbo9781139058520`.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer (2005), DOI `10.1007/3-540-27596-7`.
* Lyuben Lichev, *Lower bound on the running time of Pop-Stack Sorting on a random permutation*,
  arXiv:2212.09316 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

/-! ### 1. Maximal contiguous decreasing runs and list-level pop-stack sorting -/

namespace PaperLib.List

section DecreasingRuns

variable {α : Type*} [LinearOrder α]

/-- Decompose a list into maximal nonempty contiguous strictly decreasing (`Pairwise (· > ·)`)
runs from left to right. -/
@[expose]
def decreasingRuns : List α → List (List α)
  | [] => []
  | a :: t =>
    match decreasingRuns t with
    | (b :: r) :: rs => if b < a then (a :: b :: r) :: rs else [a] :: (b :: r) :: rs
    | rs => [a] :: rs

@[simp, grind =]
theorem decreasingRuns_nil : decreasingRuns ([] : List α) = [] := rfl

@[simp, grind =]
theorem decreasingRuns_singleton (a : α) : decreasingRuns [a] = [[a]] := rfl

/-- `decreasingRuns l` is empty iff `l` is empty. -/
@[simp, grind =]
theorem decreasingRuns_eq_nil_iff {l : List α} : decreasingRuns l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [decreasingRuns, List.cons_ne_nil, iff_false]
    cases decreasingRuns t with
    | nil => simp
    | cons r rs =>
      cases r with
      | nil => simp
      | cons b r' => dsimp only; split_ifs <;> simp

/-- Every run in `decreasingRuns l` is nonempty. -/
theorem ne_nil_of_mem_decreasingRuns {l r : List α} (hr : r ∈ decreasingRuns l) : r ≠ [] := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    simp only [decreasingRuns] at hr
    cases ht : decreasingRuns t with
    | nil =>
      rw [ht] at hr
      rcases List.mem_singleton.mp hr with rfl
      exact List.cons_ne_nil a []
    | cons r₀ rs =>
      rw [ht] at hr
      cases r₀ with
      | nil => exact absurd rfl (ih (ht ▸ List.mem_cons_self))
      | cons b r' =>
        dsimp only at hr
        split_ifs at hr with hba
        · rcases List.mem_cons.mp hr with rfl | hrs
          · exact List.cons_ne_nil a _
          · exact ih (ht ▸ List.mem_cons_of_mem _ hrs)
        · rcases List.mem_cons.mp hr with rfl | hrs
          · exact List.cons_ne_nil a []
          · exact ih (ht ▸ hrs)

/-- Flattening `decreasingRuns l` recovers `l`. -/
@[simp, grind =]
theorem flatten_decreasingRuns (l : List α) : (decreasingRuns l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [decreasingRuns]
    cases ht : decreasingRuns t with
    | nil =>
      have ht_nil : t = [] := decreasingRuns_eq_nil_iff.mp ht
      subst ht_nil
      rfl
    | cons r₀ rs =>
      cases r₀ with
      | nil => exact absurd rfl (ne_nil_of_mem_decreasingRuns (ht ▸ List.mem_cons_self))
      | cons b r' =>
        dsimp only
        have ih' : ((b :: r') :: rs).flatten = t := ht ▸ ih
        split_ifs <;> simpa [List.flatten_cons] using ih'

/-- Every run in `decreasingRuns l` is strictly decreasing (`Pairwise (· > ·)`). -/
theorem pairwise_gt_of_mem_decreasingRuns {l r : List α} (hr : r ∈ decreasingRuns l) :
    r.Pairwise (· > ·) := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    simp only [decreasingRuns] at hr
    cases ht : decreasingRuns t with
    | nil =>
      rw [ht] at hr
      rcases List.mem_singleton.mp hr with rfl
      exact List.pairwise_singleton _ a
    | cons r₀ rs =>
      rw [ht] at hr
      cases r₀ with
      | nil => exact absurd rfl (ne_nil_of_mem_decreasingRuns (ht ▸ List.mem_cons_self))
      | cons b r' =>
        dsimp only at hr
        have hbr : (b :: r').Pairwise (· > ·) := ih (ht ▸ List.mem_cons_self)
        split_ifs at hr with hba
        · rcases List.mem_cons.mp hr with rfl | hrs
          · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hbr⟩
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact hba
            · exact ((List.pairwise_cons.mp hbr).1 x hxr).trans hba
          · exact ih (ht ▸ List.mem_cons_of_mem _ hrs)
        · rcases List.mem_cons.mp hr with rfl | hrs
          · exact List.pairwise_singleton _ a
          · exact ih (ht ▸ hrs)

/-- Maximality across adjacent runs: for consecutive runs `r₁, r₂` in `decreasingRuns l`, the last
element of `r₁` is at most the first element of `r₂`. -/
theorem isChain_decreasingRuns (l : List α) :
    (decreasingRuns l).IsChain fun r₁ r₂ ↦
      ∀ (h₁ : r₁ ≠ []) (h₂ : r₂ ≠ []), r₁.getLast h₁ ≤ r₂.head h₂ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [decreasingRuns]
    cases ht : decreasingRuns t with
    | nil => simp
    | cons r₀ rs =>
      rw [ht] at ih
      cases r₀ with
      | nil => exact absurd rfl (ne_nil_of_mem_decreasingRuns (ht ▸ List.mem_cons_self))
      | cons b r' =>
        dsimp only
        split_ifs with hba
        · cases rs with
          | nil => simp
          | cons r₂ rs' =>
            obtain ⟨hrel, hchain⟩ := List.isChain_cons_cons.mp ih
            refine List.isChain_cons_cons.mpr ⟨fun h₁ h₂ ↦ ?_, hchain⟩
            simpa [List.getLast_cons (List.cons_ne_nil b r')] using
              hrel (List.cons_ne_nil b r') h₂
        · refine List.isChain_cons_cons.mpr ⟨fun _ _ ↦ not_lt.mp hba, ih⟩

/-- Indexed form of adjacent-run maximality: the last element of run `k` is at most the head of
run `k + 1`. -/
theorem getLast_le_head_decreasingRuns {l : List α} {k : ℕ}
    (hk : k + 1 < (decreasingRuns l).length) :
    (decreasingRuns l)[k].getLast (ne_nil_of_mem_decreasingRuns (List.getElem_mem (by omega))) ≤
      (decreasingRuns l)[k + 1].head (ne_nil_of_mem_decreasingRuns (List.getElem_mem hk)) :=
  (List.isChain_iff_getElem.mp (isChain_decreasingRuns l)) k hk _ _

private lemma nodup_flatten_disjoint_getElem {β : Type*} {rs : List (List β)}
    (hnodup : rs.flatten.Nodup) {i j : ℕ} (hij : i < j) (hj : j < rs.length)
    {x : β} (hx : x ∈ rs[i]) (hy : x ∈ rs[j]) : False := by
  induction rs generalizing i j with
  | nil => simp at hj
  | cons r rs' ih =>
    rw [List.flatten_cons, List.nodup_append] at hnodup
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < rs'.length := Nat.lt_of_succ_lt_succ hj
        have hmem : x ∈ rs'.flatten := List.mem_flatten.mpr ⟨rs'[j'], List.getElem_mem hj', hy⟩
        exact hnodup.2.2 x hx x hmem rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih hnodup.2.1 (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj) hx hy

/-- On a duplicate-free list, the last element of each run is strictly smaller than the first
element of the next run. -/
theorem getLast_lt_head_decreasingRuns_of_nodup {l : List α} (hl : l.Nodup) {k : ℕ}
    (hk : k + 1 < (decreasingRuns l).length) :
    (decreasingRuns l)[k].getLast (ne_nil_of_mem_decreasingRuns (List.getElem_mem (by omega))) <
      (decreasingRuns l)[k + 1].head (ne_nil_of_mem_decreasingRuns (List.getElem_mem hk)) := by
  have hle := getLast_le_head_decreasingRuns hk
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnodup : (decreasingRuns l).flatten.Nodup := by rwa [flatten_decreasingRuns]
  exact nodup_flatten_disjoint_getElem hnodup (Nat.lt_succ_self k) hk
    (List.getLast_mem _) (heq ▸ List.head_mem _)

/-- Chain form of strict adjacent-run maximality on duplicate-free lists. -/
theorem isChain_lt_decreasingRuns_of_nodup {l : List α} (hl : l.Nodup) :
    (decreasingRuns l).IsChain fun r₁ r₂ ↦
      ∀ (h₁ : r₁ ≠ []) (h₂ : r₂ ≠ []), r₁.getLast h₁ < r₂.head h₂ :=
  List.isChain_iff_getElem.mpr fun _ hk _ _ ↦ getLast_lt_head_decreasingRuns_of_nodup hl hk

private lemma head_head_decreasingRuns {t : List α} {b : α} {r : List α} {rs : List (List α)}
    (ht : decreasingRuns t = (b :: r) :: rs) (hne : t ≠ []) :
    b = t.head hne := by
  have hflat := flatten_decreasingRuns t
  rw [ht, List.flatten_cons, List.cons_append] at hflat
  cases t with
  | nil => exact absurd rfl hne
  | cons c t' => exact (List.cons.inj hflat).1

/-- Splitting equation at a weak ascent `a ≤ b`: `[a]` forms its own singleton run. -/
theorem decreasingRuns_cons_cons_of_le {a b : α} (t : List α) (hab : a ≤ b) :
    decreasingRuns (a :: b :: t) = [a] :: decreasingRuns (b :: t) := by
  change (match decreasingRuns (b :: t) with
    | (b₁ :: r) :: rs => if b₁ < a then (a :: b₁ :: r) :: rs else [a] :: (b₁ :: r) :: rs
    | rs => [a] :: rs) = [a] :: decreasingRuns (b :: t)
  cases ht : decreasingRuns (b :: t) with
  | nil => exact absurd (decreasingRuns_eq_nil_iff.mp ht) (List.cons_ne_nil b t)
  | cons r₀ rs =>
    cases r₀ with
    | nil => exact absurd rfl (ne_nil_of_mem_decreasingRuns (ht ▸ List.mem_cons_self))
    | cons c r' =>
      have hcb : c = b := head_head_decreasingRuns ht (List.cons_ne_nil b t)
      cases hcb
      dsimp only
      simp [not_lt_of_ge hab]

/-- Decreasing runs split across `u ++ v` whenever the last entry of `u` is at most the head of
`v`. -/
theorem decreasingRuns_append_of_le {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (h : u.getLast hu ≤ v.head hv) :
    decreasingRuns (u ++ v) = decreasingRuns u ++ decreasingRuns v := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a u' ih =>
    cases u' with
    | nil =>
      cases v with
      | nil => exact absurd rfl hv
      | cons b v' =>
        simp only [List.getLast_singleton, List.head_cons] at h
        simpa using decreasingRuns_cons_cons_of_le v' h
    | cons a' u'' =>
      have hu' : a' :: u'' ≠ [] := List.cons_ne_nil a' u''
      have hlast : (a' :: u'').getLast hu' ≤ v.head hv := by
        simpa [List.getLast_cons hu'] using h
      have ih_eq := ih hu' hlast
      rw [List.cons_append]
      change (match decreasingRuns (a' :: u'' ++ v) with
        | (b₁ :: r) :: rs => if b₁ < a then (a :: b₁ :: r) :: rs else [a] :: (b₁ :: r) :: rs
        | rs => [a] :: rs) =
        (match decreasingRuns (a' :: u'') with
        | (b₁ :: r) :: rs => if b₁ < a then (a :: b₁ :: r) :: rs else [a] :: (b₁ :: r) :: rs
        | rs => [a] :: rs) ++ decreasingRuns v
      rw [ih_eq]
      cases hru : decreasingRuns (a' :: u'') with
      | nil => exact absurd (decreasingRuns_eq_nil_iff.mp hru) hu'
      | cons r₀ rs =>
        cases r₀ with
        | nil => exact absurd rfl (ne_nil_of_mem_decreasingRuns (hru ▸ List.mem_cons_self))
        | cons c r' =>
          rw [List.cons_append]
          dsimp only
          split_ifs <;> rfl

/-- A nonempty strictly decreasing list consists of a single decreasing run. -/
theorem decreasingRuns_eq_singleton_of_pairwise_gt {r : List α} (hne : r ≠ [])
    (hpw : r.Pairwise (· > ·)) : decreasingRuns r = [r] := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a r' ih =>
    cases r' with
    | nil => rfl
    | cons b r'' =>
      obtain ⟨hab, hpw'⟩ := List.pairwise_cons.mp hpw
      have hba : b < a := hab b List.mem_cons_self
      have ih_eq := ih (List.cons_ne_nil b r'') hpw'
      change (match decreasingRuns (b :: r'') with
        | (b₁ :: r) :: rs => if b₁ < a then (a :: b₁ :: r) :: rs else [a] :: (b₁ :: r) :: rs
        | rs => [a] :: rs) = [a :: b :: r'']
      rw [ih_eq]
      dsimp only
      simp [hba]

/-- Uniqueness of the maximal decreasing run decomposition. -/
theorem decreasingRuns_flatten_eq {rs : List (List α)}
    (hne : ∀ r ∈ rs, r ≠ [])
    (hpw : ∀ r ∈ rs, r.Pairwise (· > ·))
    (hchain : rs.IsChain fun r₁ r₂ ↦
      ∀ (h₁ : r₁ ≠ []) (h₂ : r₂ ≠ []), r₁.getLast h₁ ≤ r₂.head h₂) :
    decreasingRuns rs.flatten = rs := by
  induction rs with
  | nil => rfl
  | cons r₁ rs' ih =>
    have hr₁_ne : r₁ ≠ [] := hne r₁ List.mem_cons_self
    have hr₁_pw : r₁.Pairwise (· > ·) := hpw r₁ List.mem_cons_self
    cases rs' with
    | nil => simpa using decreasingRuns_eq_singleton_of_pairwise_gt hr₁_ne hr₁_pw
    | cons r₂ rs'' =>
      obtain ⟨hrel, hchain'⟩ := List.isChain_cons_cons.mp hchain
      have hr₂_ne : r₂ ≠ [] := hne r₂ (List.mem_cons_of_mem r₁ List.mem_cons_self)
      have hrest_ne : (r₂ :: rs'').flatten ≠ [] := by
        cases r₂ with
        | nil => exact absurd rfl hr₂_ne
        | cons c r₂' => simp
      have hhead : (r₂ :: rs'').flatten.head hrest_ne = r₂.head hr₂_ne := by
        cases r₂ with
        | nil => exact absurd rfl hr₂_ne
        | cons c r₂' => rfl
      have hle : r₁.getLast hr₁_ne ≤ (r₂ :: rs'').flatten.head hrest_ne := by
        rw [hhead]
        exact hrel hr₁_ne hr₂_ne
      rw [List.flatten_cons, decreasingRuns_append_of_le hr₁_ne hrest_ne hle,
        decreasingRuns_eq_singleton_of_pairwise_gt hr₁_ne hr₁_pw,
        ih (fun r hr ↦ hne r (List.mem_cons_of_mem r₁ hr))
          (fun r hr ↦ hpw r (List.mem_cons_of_mem r₁ hr)) hchain']
      rfl

end DecreasingRuns

section ListPopStackSort

variable {α : Type*} [LinearOrder α]

/-- Avis–Newborn pop-stack sorting on a linearly ordered list: reverse every maximal decreasing run
and concatenate. -/
@[expose]
def popStackSort (l : List α) : List α :=
  ((decreasingRuns l).map List.reverse).flatten

/-- Definitional unfolding of `PaperLib.List.popStackSort`. -/
theorem popStackSort_def (l : List α) :
    popStackSort l = ((decreasingRuns l).map List.reverse).flatten := rfl

@[simp, grind =]
theorem popStackSort_nil : popStackSort ([] : List α) = [] := rfl

@[simp, grind =]
theorem popStackSort_singleton (a : α) : popStackSort [a] = [a] := rfl

private lemma flatten_map_reverse_perm {β : Type*} (rs : List (List β)) :
    (rs.map List.reverse).flatten.Perm rs.flatten := by
  induction rs with
  | nil => exact List.Perm.refl []
  | cons r rs' ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (List.reverse_perm r).append ih

/-- `popStackSort l` is a permutation of `l`. -/
theorem perm_popStackSort (l : List α) : (popStackSort l).Perm l :=
  (flatten_map_reverse_perm (decreasingRuns l)).trans (by rw [flatten_decreasingRuns])

@[simp, grind =]
theorem length_popStackSort (l : List α) : (popStackSort l).length = l.length :=
  (perm_popStackSort l).length_eq

@[simp, grind =]
theorem mem_popStackSort {l : List α} {x : α} : x ∈ popStackSort l ↔ x ∈ l :=
  (perm_popStackSort l).mem_iff

/-- Pop-stack sorting preserves duplicate-freeness. -/
theorem nodup_popStackSort {l : List α} (h : l.Nodup) : (popStackSort l).Nodup :=
  (perm_popStackSort l).nodup_iff.mpr h

@[simp, grind =]
theorem nodup_popStackSort_iff {l : List α} : (popStackSort l).Nodup ↔ l.Nodup :=
  (perm_popStackSort l).nodup_iff

private lemma getLast_le_head_of_pairwise_gt {r : List α} (hne : r ≠ [])
    (hpw : r.Pairwise (· > ·)) : r.getLast hne ≤ r.head hne := by
  cases r with
  | nil => exact absurd rfl hne
  | cons b r' =>
    cases r' with
    | nil => exact le_rfl
    | cons c r'' =>
      have hmem : (b :: c :: r'').getLast hne ∈ c :: r'' :=
        List.getLast_mem (List.cons_ne_nil c r'')
      exact ((List.pairwise_cons.mp hpw).1 _ hmem).le

/-- `popStackSort l = l` iff `l` is weakly increasing (`Pairwise (· ≤ ·)`). -/
theorem popStackSort_eq_self_iff_pairwise_le {l : List α} :
    popStackSort l = l ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      by_cases hab : a ≤ b
      · have hcons : popStackSort (a :: b :: t') = a :: popStackSort (b :: t') := by
          simp [popStackSort_def, decreasingRuns_cons_cons_of_le t' hab]
        simp only [hcons, List.cons.injEq, true_and, ih, List.pairwise_cons]
        refine ⟨fun hpw ↦ ⟨?_, hpw⟩, fun ⟨_, hpw⟩ ↦ hpw⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hab
        · exact hab.trans (hpw.1 x hxt)
      · have hba : b < a := lt_of_not_ge hab
        refine ⟨fun heq ↦ ?_,
          fun hpw ↦ absurd ((List.pairwise_cons.mp hpw).1 b List.mem_cons_self) hab⟩
        exfalso
        cases ht : decreasingRuns (b :: t') with
        | nil => exact absurd (decreasingRuns_eq_nil_iff.mp ht) (List.cons_ne_nil b t')
        | cons r₀ rs =>
          cases r₀ with
          | nil => exact absurd rfl (ne_nil_of_mem_decreasingRuns (ht ▸ List.mem_cons_self))
          | cons c r' =>
            have hcb : c = b := head_head_decreasingRuns ht (List.cons_ne_nil b t')
            cases hcb
            have hbr_pw : (b :: r').Pairwise (· > ·) :=
              pairwise_gt_of_mem_decreasingRuns (ht ▸ List.mem_cons_self)
            have hlast_lt : (b :: r').getLast (List.cons_ne_nil b r') < a :=
              (getLast_le_head_of_pairwise_gt (List.cons_ne_nil b r') hbr_pw).trans_lt hba
            have hruns : decreasingRuns (a :: b :: t') = (a :: b :: r') :: rs := by
              change (match decreasingRuns (b :: t') with
                | (b₁ :: r) :: rs =>
                    if b₁ < a then (a :: b₁ :: r) :: rs else [a] :: (b₁ :: r) :: rs
                | rs => [a] :: rs) = (a :: b :: r') :: rs
              rw [ht]
              dsimp only
              simp [hba]
            have hpop : popStackSort (a :: b :: t') =
                (b :: r').reverse ++ [a] ++ (rs.map List.reverse).flatten := by
              simp [popStackSort_def, hruns, List.append_assoc]
            have hrev_ne : (b :: r').reverse ≠ [] := by simp
            have hhead_pop : (popStackSort (a :: b :: t')).head
                (by rw [heq]; exact List.cons_ne_nil a _) =
                (b :: r').getLast (List.cons_ne_nil b r') := by
              simp only [hpop, List.append_assoc, List.head_append_of_ne_nil hrev_ne,
                List.head_reverse]
            have hhead_self : (popStackSort (a :: b :: t')).head
                (by rw [heq]; exact List.cons_ne_nil a _) = a := by simp [heq]
            exact hlast_lt.ne (hhead_pop.symm.trans hhead_self)

/-- On a duplicate-free list, `popStackSort l = l` iff `l` is strictly increasing. -/
theorem popStackSort_eq_self_iff_pairwise_lt_of_nodup {l : List α} (hl : l.Nodup) :
    popStackSort l = l ↔ l.Pairwise (· < ·) := by
  rw [popStackSort_eq_self_iff_pairwise_le]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ hlt.imp le_of_lt⟩
  exact List.Pairwise.imp₂ (fun _ _ hne hle' ↦ lt_of_le_of_ne hle' hne) hl hle

end ListPopStackSort

/-! ### 2. Handicapped stack machine, displacement bound, and non-inversion preservation -/

section HandicappedStackAndPositions

variable {α : Type*} [LinearOrder α]

/-- State transition of the Avis–Newborn handicapped pop-stack machine with active stack `s`
(top of stack at head) and remaining input list. -/
@[expose]
def popStackMachineAux : List α → List α → List α
  | s, [] => s
  | [], x :: xs => popStackMachineAux [x] xs
  | h :: s, x :: xs =>
    if x < h then popStackMachineAux (x :: h :: s) xs
    else (h :: s) ++ popStackMachineAux [x] xs

/-- Avis–Newborn handicapped pop-stack machine on a linearly ordered list `l`. -/
@[expose]
def popStackMachine (l : List α) : List α :=
  popStackMachineAux [] l

/-- Definitional unfolding of `PaperLib.List.popStackMachine`. -/
theorem popStackMachine_def (l : List α) : popStackMachine l = popStackMachineAux [] l := rfl

@[simp, grind =]
theorem popStackMachine_nil : popStackMachine ([] : List α) = [] := rfl

@[simp, grind =]
theorem popStackMachine_singleton (a : α) : popStackMachine [a] = [a] := rfl

private lemma popStackMachineAux_append_of_pairwise_gt (s : List α) {h : α} {r : List α}
    (u : List α) (hpw : (h :: r).Pairwise (· > ·)) :
    popStackMachineAux (h :: s) (r ++ u) = popStackMachineAux (r.reverse ++ h :: s) u := by
  induction r generalizing h s with
  | nil => rfl
  | cons b r' ih =>
    obtain ⟨hh, hpw'⟩ := List.pairwise_cons.mp hpw
    have hbh : b < h := hh b List.mem_cons_self
    simp only [List.cons_append, popStackMachineAux, hbh, ↓reduceIte, List.reverse_cons,
      List.append_assoc]
    exact ih (h :: s) hpw'

private lemma popStackMachine_flatten_eq {rs : List (List α)}
    (hne : ∀ r ∈ rs, r ≠ [])
    (hpw : ∀ r ∈ rs, r.Pairwise (· > ·))
    (hchain : rs.IsChain fun r₁ r₂ ↦
      ∀ (h₁ : r₁ ≠ []) (h₂ : r₂ ≠ []), r₁.getLast h₁ ≤ r₂.head h₂) :
    popStackMachine rs.flatten = (rs.map List.reverse).flatten := by
  induction rs with
  | nil => rfl
  | cons r₁ rs' ih =>
    have hr₁_ne : r₁ ≠ [] := hne r₁ List.mem_cons_self
    have hr₁_pw : r₁.Pairwise (· > ·) := hpw r₁ List.mem_cons_self
    cases r₁ with
    | nil => exact absurd rfl hr₁_ne
    | cons b r₁' =>
      cases rs' with
      | nil =>
        have hstep := popStackMachineAux_append_of_pairwise_gt [] [] hr₁_pw
        simpa [popStackMachine_def, popStackMachineAux] using hstep
      | cons r₂ rs'' =>
        obtain ⟨hrel, hchain'⟩ := List.isChain_cons_cons.mp hchain
        have hr₂_ne : r₂ ≠ [] := hne r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        cases r₂ with
        | nil => exact absurd rfl hr₂_ne
        | cons c r₂' =>
          have hstep := popStackMachineAux_append_of_pairwise_gt []
            (c :: (r₂' ++ rs''.flatten)) hr₁_pw
          have hrev_ne : (b :: r₁').reverse ≠ [] := by simp
          cases hrev : (b :: r₁').reverse with
          | nil => exact absurd hrev hrev_ne
          | cons d ds =>
            have hd : d = (b :: r₁').getLast (List.cons_ne_nil b r₁') := by
              have hh := List.head_reverse hrev_ne
              simpa [hrev] using hh
            have hdc : d ≤ c := by
              rw [hd]
              exact hrel (List.cons_ne_nil b r₁') (List.cons_ne_nil c r₂')
            have ih_eq := ih (fun r hr ↦ hne r (List.mem_cons_of_mem _ hr))
              (fun r hr ↦ hpw r (List.mem_cons_of_mem _ hr)) hchain'
            simp only [popStackMachine_def, List.flatten_cons, List.cons_append,
              popStackMachineAux] at ih_eq ⊢
            have hstep' : popStackMachineAux [b] (r₁' ++ c :: (r₂' ++ rs''.flatten)) =
                popStackMachineAux (d :: ds) (c :: (r₂' ++ rs''.flatten)) := by
              simpa [← List.reverse_cons, hrev] using hstep
            rw [hstep']
            simp only [popStackMachineAux, not_lt_of_ge hdc, ↓reduceIte, ih_eq, List.map_cons,
              List.flatten_cons, hrev, List.cons_append]

/-- Avis–Newborn machine equivalence: the handicapped pop-stack machine computes
`PaperLib.List.popStackSort` on every linearly ordered list. -/
theorem popStackMachine_eq_popStackSort (l : List α) :
    popStackMachine l = popStackSort l := by
  have h := popStackMachine_flatten_eq
    (fun _ hr ↦ ne_nil_of_mem_decreasingRuns hr)
    (fun _ hr ↦ pairwise_gt_of_mem_decreasingRuns hr)
    (isChain_decreasingRuns l)
  rwa [flatten_decreasingRuns] at h

private lemma abs_idxOf_flatten_reverse_sub_le {β : Type*} [DecidableEq β] {rs : List (List β)}
    (hnodup : rs.flatten.Nodup) {L : ℕ} (hL : ∀ r ∈ rs, r.length ≤ L) {x : β}
    (hx : x ∈ rs.flatten) :
    |((rs.map List.reverse).flatten.idxOf x : ℤ) - (rs.flatten.idxOf x : ℤ)| ≤ (L : ℤ) - 1 := by
  induction rs with
  | nil => simp at hx
  | cons r rs' ih =>
    simp only [List.flatten_cons, List.map_cons] at hnodup hx ⊢
    obtain ⟨_, hnodup_rest, hdisj⟩ := List.nodup_append.mp hnodup
    rcases List.mem_append.mp hx with hxr | hxrest
    · have hxr_rev : x ∈ r.reverse := List.mem_reverse.mpr hxr
      rw [List.idxOf_append_of_mem hxr, List.idxOf_append_of_mem hxr_rev]
      have h1 : r.idxOf x < r.length := List.idxOf_lt_length_iff.mpr hxr
      have h2 : r.reverse.idxOf x < r.length := by
        simpa using List.idxOf_lt_length_iff.mpr hxr_rev
      have hrL : r.length ≤ L := hL r List.mem_cons_self
      rw [abs_le]
      constructor <;> omega
    · have hxnot : x ∉ r := fun hxr ↦ hdisj x hxr x hxrest rfl
      have hxnot_rev : x ∉ r.reverse := by simpa using hxnot
      rw [List.idxOf_append_of_notMem hxnot, List.idxOf_append_of_notMem hxnot_rev,
        List.length_reverse]
      have ih_bound := ih hnodup_rest (fun q hq ↦ hL q (List.mem_cons_of_mem r hq)) hxrest
      have hsub :
          ((r.length + (rs'.map List.reverse).flatten.idxOf x : ℕ) : ℤ) -
            ((r.length + rs'.flatten.idxOf x : ℕ) : ℤ) =
          ((rs'.map List.reverse).flatten.idxOf x : ℤ) - (rs'.flatten.idxOf x : ℤ) := by
        push_cast; ring
      rwa [hsub]

/-- **List-level run-length displacement bound**: if `l` is duplicate-free and every decreasing
run has length at most `L`, then every entry `x ∈ l` moves by at most `L - 1` positions under
`PaperLib.List.popStackSort`. -/
theorem abs_idxOf_popStackSort_sub_le {l : List α} (hl : l.Nodup) {L : ℕ}
    (hL : ∀ r ∈ decreasingRuns l, r.length ≤ L) {x : α} (hx : x ∈ l) :
    |((popStackSort l).idxOf x : ℤ) - (l.idxOf x : ℤ)| ≤ (L : ℤ) - 1 := by
  have h := abs_idxOf_flatten_reverse_sub_le
    (by rwa [flatten_decreasingRuns] : (decreasingRuns l).flatten.Nodup) hL
    (by rwa [flatten_decreasingRuns] : x ∈ (decreasingRuns l).flatten)
  simpa [popStackSort_def, flatten_decreasingRuns] using h

private lemma idxOf_lt_of_pairwise_lt {r : List α} (hpw : r.Pairwise (· < ·)) {x y : α}
    (hx : x ∈ r) (hy : y ∈ r) (hxy : x < y) : r.idxOf x < r.idxOf y := by
  have hix : r.idxOf x < r.length := List.idxOf_lt_length_iff.mpr hx
  have hiy : r.idxOf y < r.length := List.idxOf_lt_length_iff.mpr hy
  rcases lt_trichotomy (r.idxOf x) (r.idxOf y) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have : x = y := by
      have hgx : r[r.idxOf x] = x := List.getElem_idxOf hix
      have hgy : r[r.idxOf y] = y := List.getElem_idxOf hiy
      rw [← hgx, ← hgy]
      exact getElem_congr_idx heq
    exact hxy.ne this
  · exfalso
    have hyx : y < x := by
      have hrel := (List.pairwise_iff_getElem.mp hpw) (r.idxOf y) (r.idxOf x) hiy hix hgt
      simpa [List.getElem_idxOf hiy, List.getElem_idxOf hix] using hrel
    exact (hxy.trans hyx).false

private lemma idxOf_flatten_reverse_lt_of_lt {rs : List (List α)}
    (hnodup : rs.flatten.Nodup) (hpw : ∀ r ∈ rs, r.Pairwise (· > ·)) {x y : α}
    (hx : x ∈ rs.flatten) (hy : y ∈ rs.flatten) (hxy : x < y)
    (hidx : rs.flatten.idxOf x < rs.flatten.idxOf y) :
    (rs.map List.reverse).flatten.idxOf x < (rs.map List.reverse).flatten.idxOf y := by
  induction rs with
  | nil => simp at hx
  | cons r rs' ih =>
    simp only [List.flatten_cons, List.map_cons] at hnodup hx hy hidx ⊢
    obtain ⟨_, hnodup_rest, hdisj⟩ := List.nodup_append.mp hnodup
    rcases List.mem_append.mp hx with hxr | hxrest
    · have hxr_rev : x ∈ r.reverse := List.mem_reverse.mpr hxr
      rcases List.mem_append.mp hy with hyr | hyrest
      · have hyr_rev : y ∈ r.reverse := List.mem_reverse.mpr hyr
        rw [List.idxOf_append_of_mem hxr_rev, List.idxOf_append_of_mem hyr_rev]
        have hrev_lt : r.reverse.Pairwise (· < ·) := by
          rw [List.pairwise_reverse]
          exact hpw r List.mem_cons_self
        exact idxOf_lt_of_pairwise_lt hrev_lt hxr_rev hyr_rev hxy
      · have hynot : y ∉ r.reverse := by
          simp only [List.mem_reverse]
          exact fun hyr ↦ hdisj y hyr y hyrest rfl
        rw [List.idxOf_append_of_mem hxr_rev, List.idxOf_append_of_notMem hynot]
        have hlt_len : r.reverse.idxOf x < r.reverse.length := List.idxOf_lt_length_iff.mpr hxr_rev
        omega
    · have hxnot : x ∉ r := fun hxr ↦ hdisj x hxr x hxrest rfl
      rcases List.mem_append.mp hy with hyr | hyrest
      · rw [List.idxOf_append_of_notMem hxnot, List.idxOf_append_of_mem hyr] at hidx
        have hy_lt : r.idxOf y < r.length := List.idxOf_lt_length_iff.mpr hyr
        omega
      · have hynot : y ∉ r := fun hyr ↦ hdisj y hyr y hyrest rfl
        have hxnot_rev : x ∉ r.reverse := by simpa using hxnot
        have hynot_rev : y ∉ r.reverse := by simpa using hynot
        rw [List.idxOf_append_of_notMem hxnot, List.idxOf_append_of_notMem hynot] at hidx
        rw [List.idxOf_append_of_notMem hxnot_rev, List.idxOf_append_of_notMem hynot_rev]
        have ih_lt := ih hnodup_rest (fun q hq ↦ hpw q (List.mem_cons_of_mem r hq))
          hxrest hyrest (by omega)
        omega

/-- **Non-inversion preservation on duplicate-free lists**: if `x < y` and `x` precedes `y` in
`l`, then `x` still precedes `y` in `popStackSort l`. -/
theorem idxOf_popStackSort_lt_of_lt_of_idxOf_lt {l : List α} (hl : l.Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x < y) (hidx : l.idxOf x < l.idxOf y) :
    (popStackSort l).idxOf x < (popStackSort l).idxOf y := by
  have h := idxOf_flatten_reverse_lt_of_lt
    (by rwa [flatten_decreasingRuns] : (decreasingRuns l).flatten.Nodup)
    (fun _ hr ↦ pairwise_gt_of_mem_decreasingRuns hr)
    (by rwa [flatten_decreasingRuns] : x ∈ (decreasingRuns l).flatten)
    (by rwa [flatten_decreasingRuns] : y ∈ (decreasingRuns l).flatten)
    hxy
    (by rwa [flatten_decreasingRuns])
  simpa [popStackSort_def] using h

private lemma idxOf_flatten_reverse_succ_lt_of_gt {rs : List (List α)}
    (hne : ∀ r ∈ rs, r ≠ [])
    (hnodup : rs.flatten.Nodup)
    (hpw : ∀ r ∈ rs, r.Pairwise (· > ·))
    (hchain : rs.IsChain fun r₁ r₂ ↦
      ∀ (h₁ : r₁ ≠ []) (h₂ : r₂ ≠ []), r₁.getLast h₁ ≤ r₂.head h₂)
    {i : ℕ} (hi : i + 1 < rs.flatten.length)
    (hgt : rs.flatten[i + 1] < rs.flatten[i]) :
    (rs.map List.reverse).flatten.idxOf rs.flatten[i + 1] <
      (rs.map List.reverse).flatten.idxOf rs.flatten[i] := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs' ih =>
    simp only [List.flatten_cons, List.map_cons] at hnodup hi hgt ⊢
    obtain ⟨_, hnodup_rest, hdisj⟩ := List.nodup_append.mp hnodup
    have hr_ne : r ≠ [] := hne r List.mem_cons_self
    rcases lt_trichotomy (i + 1) r.length with hlt | heq | hgt_len
    · have hi_lt : i < r.length := by omega
      have hx : r[i + 1] ∈ r.reverse := List.mem_reverse.mpr (List.getElem_mem hlt)
      have hy : r[i] ∈ r.reverse := List.mem_reverse.mpr (List.getElem_mem hi_lt)
      simp only [List.getElem_append_left hlt, List.getElem_append_left hi_lt] at hgt ⊢
      rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy]
      have hrev_lt : r.reverse.Pairwise (· < ·) := by
        rw [List.pairwise_reverse]
        exact hpw r List.mem_cons_self
      exact idxOf_lt_of_pairwise_lt hrev_lt hx hy hgt
    · exfalso
      have hi_lt : i < r.length := by omega
      have hri : r[i] = r.getLast hr_ne := by
        rw [List.getLast_eq_getElem]
        exact getElem_congr_idx (by omega)
      cases rs' with
      | nil => simp at hi; omega
      | cons r₂ rs'' =>
        obtain ⟨hrel, _⟩ := List.isChain_cons_cons.mp hchain
        have hr₂_ne : r₂ ≠ [] := hne r₂ (List.mem_cons_of_mem r List.mem_cons_self)
        have h0 : 0 < (r₂ :: rs'').flatten.length := by
          cases r₂ with
          | nil => exact absurd rfl hr₂_ne
          | cons c r₂' => simp
        have hhead : (r ++ (r₂ :: rs'').flatten)[i + 1] = r₂.head hr₂_ne := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 - r.length = 0 := by omega
          simp only [hsub]
          cases r₂ with
          | nil => exact absurd rfl hr₂_ne
          | cons c r₂' => rfl
        have hleft : (r ++ (r₂ :: rs'').flatten)[i]'(by omega) = r.getLast hr_ne := by
          rw [List.getElem_append_left hi_lt, hri]
        rw [hhead, hleft] at hgt
        exact (hrel hr_ne hr₂_ne).not_gt hgt
    · have hi_ge : r.length ≤ i := by omega
      have hi'_lt : (i - r.length) + 1 < rs'.flatten.length := by
        rw [List.length_append] at hi; omega
      have h0_eq : (r ++ rs'.flatten)[i]'(by omega) = rs'.flatten[i - r.length] :=
        List.getElem_append_right hi_ge
      have h1_eq : (r ++ rs'.flatten)[i + 1] = rs'.flatten[(i - r.length) + 1] := by
        rw [List.getElem_append_right (by omega)]
        exact getElem_congr_idx (by omega)
      rw [h1_eq, h0_eq] at hgt ⊢
      have hx_mem : rs'.flatten[(i - r.length) + 1] ∈ rs'.flatten := List.getElem_mem hi'_lt
      have hy_mem : rs'.flatten[i - r.length] ∈ rs'.flatten := List.getElem_mem (by omega)
      have hx_not : rs'.flatten[(i - r.length) + 1] ∉ r.reverse := by
        simp only [List.mem_reverse]
        exact fun hxr ↦ hdisj _ hxr _ hx_mem rfl
      have hy_not : rs'.flatten[i - r.length] ∉ r.reverse := by
        simp only [List.mem_reverse]
        exact fun hyr ↦ hdisj _ hyr _ hy_mem rfl
      rw [List.idxOf_append_of_notMem hx_not, List.idxOf_append_of_notMem hy_not]
      have hchain' : rs'.IsChain fun r₁ r₂ ↦
          ∀ (h₁ : r₁ ≠ []) (h₂ : r₂ ≠ []), r₁.getLast h₁ ≤ r₂.head h₂ := by
        cases rs' with
        | nil => simp
        | cons _ _ => exact (List.isChain_cons_cons.mp hchain).2
      have ih_lt := ih (fun q hq ↦ hne q (List.mem_cons_of_mem r hq)) hnodup_rest
        (fun q hq ↦ hpw q (List.mem_cons_of_mem r hq)) hchain' hi'_lt hgt
      omega

/-- Any adjacent descent `l[i + 1] < l[i]` in a duplicate-free list `l` belongs to a single
decreasing run and is reversed (`idxOf l[i + 1] < idxOf l[i]`) in `popStackSort l`. -/
theorem idxOf_popStackSort_succ_lt_of_gt {l : List α} (hl : l.Nodup) {i : ℕ}
    (hi : i + 1 < l.length) (hgt : l[i + 1] < l[i]) :
    (popStackSort l).idxOf l[i + 1] < (popStackSort l).idxOf l[i] := by
  have hflat : (decreasingRuns l).flatten = l := flatten_decreasingRuns l
  have hi' : i + 1 < (decreasingRuns l).flatten.length := by rwa [hflat]
  have hgt' : (decreasingRuns l).flatten[i + 1]'hi' <
      (decreasingRuns l).flatten[i]'(by omega) := by
    simpa [getElem_congr_coll hflat] using hgt
  have h := idxOf_flatten_reverse_succ_lt_of_gt
    (fun _ hr ↦ ne_nil_of_mem_decreasingRuns hr)
    (by rwa [hflat])
    (fun _ hr ↦ pairwise_gt_of_mem_decreasingRuns hr)
    (isChain_decreasingRuns l)
    hi' hgt'
  simpa [popStackSort_def, getElem_congr_coll hflat] using h

end HandicappedStackAndPositions

end PaperLib.List

/-! ### 3. Permutation-level pop-stack sorting, value inversions, and sorting time -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section PermPopStackSort

/-- Construct a computable permutation `Perm (Fin n)` from a one-line word `w : List (Fin n)`
permuting `List.finRange n`. -/
@[expose]
def ofFinList {n : ℕ} (w : List (Fin n)) (hw : w.Perm (List.finRange n)) : Perm (Fin n) :=
  have hlen : w.length = n := hw.length_eq.trans List.length_finRange
  have hnodup : w.Nodup := hw.nodup_iff.mpr (List.nodup_finRange n)
  have hmem : ∀ v : Fin n, v ∈ w := fun v ↦ hw.mem_iff.mpr (List.mem_finRange v)
  { toFun := fun i ↦ w[i.val]'(i.isLt.trans_eq hlen.symm)
    invFun := fun v ↦ ⟨w.idxOf v, (List.idxOf_lt_length_iff.mpr (hmem v)).trans_eq hlen⟩
    left_inv := fun i ↦ Fin.ext (hnodup.idxOf_getElem i.val (i.isLt.trans_eq hlen.symm))
    right_inv := fun v ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem v)) }

@[simp, grind =]
theorem ofFn_ofFinList {n : ℕ} (w : List (Fin n)) (hw : w.Perm (List.finRange n)) :
    List.ofFn (ofFinList w hw) = w := by
  have hlen : w.length = n := hw.length_eq.trans List.length_finRange
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  simp [ofFinList]

@[simp, grind =]
theorem val_symm_ofFinList {n : ℕ} (w : List (Fin n)) (hw : w.Perm (List.finRange n))
    (k : Fin n) : ((ofFinList w hw).symm k : ℕ) = w.idxOf k := rfl

/-- For every `p : Perm (Fin n)`, `List.ofFn p` is a permutation of `List.finRange n`. -/
theorem ofFn_perm_finRange {n : ℕ} (p : Perm (Fin n)) :
    (List.ofFn p).Perm (List.finRange n) := by
  have hnodup : (List.ofFn p).Nodup := List.nodup_ofFn.mpr p.injective
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr fun x ↦ ?_
  simp only [List.mem_ofFn, List.mem_finRange, iff_true]
  exact ⟨p.symm x, p.apply_symm_apply x⟩

/-- Avis–Newborn computable pop-stack sorting operator on `Equiv.Perm (Fin n)`. -/
@[expose]
def popStackSort {n : ℕ} (p : Perm (Fin n)) : Perm (Fin n) :=
  ofFinList (PaperLib.List.popStackSort (List.ofFn p))
    ((PaperLib.List.perm_popStackSort _).trans (ofFn_perm_finRange p))

/-- The one-line word `List.ofFn (popStackSort p)` equals
`PaperLib.List.popStackSort (List.ofFn p)`. -/
@[simp, grind =]
theorem ofFn_popStackSort {n : ℕ} (p : Perm (Fin n)) :
    List.ofFn (popStackSort p) = PaperLib.List.popStackSort (List.ofFn p) :=
  ofFn_ofFinList _ _

/-- The `finRange` word of `popStackSort p` equals
`PaperLib.List.popStackSort ((List.finRange n).map p)`. -/
theorem map_finRange_popStackSort {n : ℕ} (p : Perm (Fin n)) :
    (List.finRange n).map (popStackSort p) =
      PaperLib.List.popStackSort ((List.finRange n).map p) := by
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ofFn_popStackSort]

/-- The 0-based position of `k` in `List.ofFn p` equals `(p.symm k : ℕ)`. -/
@[simp, grind =]
theorem idxOf_ofFn {n : ℕ} (p : Perm (Fin n)) (k : Fin n) :
    (List.ofFn p).idxOf k = (p.symm k : ℕ) := by
  have hnodup : (List.ofFn p).Nodup := List.nodup_ofFn.mpr p.injective
  have hlt : (p.symm k : ℕ) < (List.ofFn p).length := by simp
  have hget : (List.ofFn p)[(p.symm k : ℕ)]'hlt = k := by simp
  simpa [hget] using hnodup.idxOf_getElem (p.symm k : ℕ) hlt

/-- `((popStackSort p).symm k : ℕ)` equals `(PaperLib.List.popStackSort (List.ofFn p)).idxOf k`. -/
theorem val_symm_popStackSort {n : ℕ} (p : Perm (Fin n)) (k : Fin n) :
    ((popStackSort p).symm k : ℕ) = (PaperLib.List.popStackSort (List.ofFn p)).idxOf k := rfl

/-- Pop-stack sorting on `Fin 0` fixes the unique permutation. -/
theorem popStackSort_zero (p : Perm (Fin 0)) : popStackSort p = 1 :=
  Subsingleton.elim _ _

private lemma eq_of_ofFn_eq {n : ℕ} {p q : Perm (Fin n)} (h : List.ofFn p = List.ofFn q) :
    p = q := by
  refine Equiv.ext fun i ↦ ?_
  have hget := congrArg (fun l : List (Fin n) ↦ l[i.val]?) h
  simpa [List.getElem?_eq_getElem] using hget

private lemma strictMono_iff_eq_one {n : ℕ} {p : Perm (Fin n)} :
    StrictMono p ↔ p = 1 :=
  ⟨fun h ↦ Equiv.ext fun i ↦ congrFun h.eq_id i, fun h ↦ h ▸ strictMono_id⟩

private lemma pairwise_lt_ofFn_iff_eq_one {n : ℕ} {p : Perm (Fin n)} :
    (List.ofFn p).Pairwise (· < ·) ↔ p = 1 := by
  rw [List.pairwise_iff_getElem, ← strictMono_iff_eq_one]
  constructor
  · intro h i j hij
    simpa using h i.val j.val (by simp) (by simp) hij
  · intro h i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simpa using h (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij)

/-- Pop-stack sorting fixes the identity permutation on `Fin n`. -/
@[simp, grind =]
theorem popStackSort_one (n : ℕ) : popStackSort (1 : Perm (Fin n)) = 1 := by
  apply eq_of_ofFn_eq
  rw [ofFn_popStackSort]
  exact (PaperLib.List.popStackSort_eq_self_iff_pairwise_lt_of_nodup
    (List.nodup_ofFn.mpr (1 : Perm (Fin n)).injective)).mpr
    (pairwise_lt_ofFn_iff_eq_one.mpr rfl)

/-- Iterated `popStackSort` fixes the identity permutation. -/
@[simp, grind =]
theorem iterate_popStackSort_one (n t : ℕ) :
    popStackSort^[t] (1 : Perm (Fin n)) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, popStackSort_one]

/-- The identity permutation `1` is the unique fixed point of `PaperLib.Equiv.Perm.popStackSort`. -/
theorem popStackSort_eq_self_iff_eq_one {n : ℕ} {p : Perm (Fin n)} :
    popStackSort p = p ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ popStackSort_one n⟩
  have hof : PaperLib.List.popStackSort (List.ofFn p) = List.ofFn p := by
    rw [← ofFn_popStackSort, h]
  have hpw := (PaperLib.List.popStackSort_eq_self_iff_pairwise_lt_of_nodup
    (List.nodup_ofFn.mpr p.injective)).mp hof
  exact pairwise_lt_ofFn_iff_eq_one.mp hpw

/-- **Permutation-level run-length displacement bound**: if every decreasing run of `List.ofFn p`
has length at most `L`, then every value `k : Fin n` moves by at most `L - 1` positions under
`popStackSort p`. -/
theorem abs_symm_popStackSort_sub_le {n : ℕ} (p : Perm (Fin n)) {L : ℕ}
    (hL : ∀ r ∈ PaperLib.List.decreasingRuns (List.ofFn p), r.length ≤ L) (k : Fin n) :
    |(((popStackSort p).symm k : ℕ) : ℤ) - (p.symm k : ℕ)| ≤ (L : ℤ) - 1 := by
  have hk_mem : k ∈ List.ofFn p := List.mem_ofFn.mpr ⟨p.symm k, p.apply_symm_apply k⟩
  have h := PaperLib.List.abs_idxOf_popStackSort_sub_le (List.nodup_ofFn.mpr p.injective) hL hk_mem
  rwa [← val_symm_popStackSort, idxOf_ofFn] at h

end PermPopStackSort

/-! ### 4. Value inversions, strict descent, and pop-stack sorting time -/

section ValueInversionsAndSortingTime

/-- The finset of value inversions of `p : Perm (Fin n)`: pairs `(a, b)` with `a < b` such that
`b` precedes `a` in `p` (`p.symm b < p.symm a`). -/
@[expose]
def valueInversions {n : ℕ} (p : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ab ↦ ab.1 < ab.2 ∧ p.symm ab.2 < p.symm ab.1

/-- Definitional unfolding of `PaperLib.Equiv.Perm.valueInversions`. -/
theorem valueInversions_def {n : ℕ} (p : Perm (Fin n)) :
    valueInversions p = Finset.univ.filter fun ab ↦ ab.1 < ab.2 ∧ p.symm ab.2 < p.symm ab.1 :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.valueInversions`. -/
@[simp, grind =]
theorem mem_valueInversions {n : ℕ} {p : Perm (Fin n)} {ab : Fin n × Fin n} :
    ab ∈ valueInversions p ↔ ab.1 < ab.2 ∧ p.symm ab.2 < p.symm ab.1 := by
  simp [valueInversions_def]

/-- `valueInversions p` coincides with `Finset.univ.inversions p.symm`. -/
theorem valueInversions_eq_univ_inversions_symm {n : ℕ} (p : Perm (Fin n)) :
    valueInversions p = Finset.univ.inversions p.symm := by
  rw [valueInversions_def, Finset.inversions_univ]

@[simp, grind =]
theorem valueInversions_one (n : ℕ) : valueInversions (1 : Perm (Fin n)) = ∅ := by
  rw [valueInversions_eq_univ_inversions_symm]
  exact Finset.inversions_id Finset.univ

/-- `valueInversions p` is empty iff `p = 1`. -/
@[simp, grind =]
theorem valueInversions_eq_empty_iff {n : ℕ} {p : Perm (Fin n)} :
    valueInversions p = ∅ ↔ p = 1 := by
  refine ⟨fun hemp ↦ ?_, fun h ↦ h ▸ valueInversions_one n⟩
  have hsm : StrictMono p.symm := by
    intro a b hab
    have hnot : (a, b) ∉ valueInversions p := by simp [hemp]
    rw [mem_valueInversions, not_and] at hnot
    exact lt_of_le_of_ne (not_lt.mp (hnot hab)) (p.symm.injective.ne hab.ne)
  have hsymm : p.symm = 1 := strictMono_iff_eq_one.mp hsm
  refine Equiv.ext fun i ↦ ?_
  have h1 := Equiv.congr_fun hsymm (p i)
  simpa using (congrArg p h1).symm

/-- Every permutation on `Fin n` has at most `n * (n - 1) / 2` value inversions. -/
theorem card_valueInversions_le {n : ℕ} (p : Perm (Fin n)) :
    #(valueInversions p) ≤ n * (n - 1) / 2 := by
  let f : Fin n × Fin n → Finset (Fin n) := fun ab ↦ {ab.1, ab.2}
  have hmaps : ∀ ab ∈ valueInversions p,
      f ab ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro ab hab
    obtain ⟨hlt, _⟩ := mem_valueInversions.mp hab
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
  have hinj : Set.InjOn f (valueInversions p) := by
    intro ab₁ h₁ ab₂ h₂ heq
    obtain ⟨hlt₁, _⟩ := mem_valueInversions.mp h₁
    obtain ⟨hlt₂, _⟩ := mem_valueInversions.mp h₂
    have hmem₁ : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin n)) := by
      change ab₁.1 ∈ f ab₂; rw [← heq]; simp [f]
    have hmem₂ : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin n)) := by
      change ab₁.2 ∈ f ab₂; rw [← heq]; simp [f]
    have hmem₃ : ab₂.1 ∈ ({ab₁.1, ab₁.2} : Finset (Fin n)) := by
      change ab₂.1 ∈ f ab₁; rw [heq]; simp [f]
    have hmem₄ : ab₂.2 ∈ ({ab₁.1, ab₁.2} : Finset (Fin n)) := by
      change ab₂.2 ∈ f ab₁; rw [heq]; simp [f]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂ hmem₃ hmem₄
    ext <;> omega
  calc
    #(valueInversions p) ≤ #((Finset.univ : Finset (Fin n)).powersetCard 2) :=
      Finset.card_le_card_of_injOn f hmaps hinj
    _ = n.choose 2 := by simp
    _ = n * (n - 1) / 2 := Nat.choose_two_right n

/-- **Non-inversion preservation**: if `a < b` and `p.symm a < p.symm b`, then `a` remains strictly
to the left of `b` in `popStackSort p`. -/
theorem symm_popStackSort_lt_of_lt_of_symm_lt {n : ℕ} {p : Perm (Fin n)} {a b : Fin n}
    (hab : a < b) (hpos : p.symm a < p.symm b) :
    (popStackSort p).symm a < (popStackSort p).symm b := by
  have ha : a ∈ List.ofFn p := List.mem_ofFn.mpr ⟨p.symm a, p.apply_symm_apply a⟩
  have hb : b ∈ List.ofFn p := List.mem_ofFn.mpr ⟨p.symm b, p.apply_symm_apply b⟩
  have hidx : (List.ofFn p).idxOf a < (List.ofFn p).idxOf b := by
    simpa [idxOf_ofFn] using hpos
  have h := PaperLib.List.idxOf_popStackSort_lt_of_lt_of_idxOf_lt
    (List.nodup_ofFn.mpr p.injective) ha hb hab hidx
  exact Fin.lt_def.mpr (by simpa [val_symm_popStackSort] using h)

/-- Non-inverted value pairs remain non-inverted across all iterates `popStackSort^[t] p`. -/
theorem symm_iterate_popStackSort_lt_of_lt_of_symm_lt {n : ℕ} {p : Perm (Fin n)} {a b : Fin n}
    (hab : a < b) (hpos : p.symm a < p.symm b) (t : ℕ) :
    (popStackSort^[t] p).symm a < (popStackSort^[t] p).symm b := by
  induction t with
  | zero => exact hpos
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact symm_popStackSort_lt_of_lt_of_symm_lt hab ih

/-- **Value-inversion inclusion**: one step of `popStackSort` never creates a new value
inversion. -/
theorem valueInversions_popStackSort_subset {n : ℕ} (p : Perm (Fin n)) :
    valueInversions (popStackSort p) ⊆ valueInversions p := by
  intro ab hab
  obtain ⟨hlt, hinv⟩ := mem_valueInversions.mp hab
  refine mem_valueInversions.mpr ⟨hlt, ?_⟩
  by_contra hnot
  have hle : p.symm ab.1 ≤ p.symm ab.2 := not_lt.mp hnot
  have hpos : p.symm ab.1 < p.symm ab.2 :=
    lt_of_le_of_ne hle (p.symm.injective.ne hlt.ne)
  exact (symm_popStackSort_lt_of_lt_of_symm_lt hlt hpos).not_gt hinv

/-- Value-inversion inclusion across `t` iterations of `popStackSort`. -/
theorem valueInversions_iterate_popStackSort_subset {n : ℕ} (p : Perm (Fin n)) (t : ℕ) :
    valueInversions (popStackSort^[t] p) ⊆ valueInversions p := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (valueInversions_popStackSort_subset _).trans ih

/-- Every non-identity permutation strictly shrinks its value-inversion set under `popStackSort`. -/
theorem valueInversions_popStackSort_ssubset_of_ne_one {n : ℕ} {p : Perm (Fin n)} (hp : p ≠ 1) :
    valueInversions (popStackSort p) ⊂ valueInversions p := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨valueInversions_popStackSort_subset p, fun heq ↦ ?_⟩
  have hnot_sm : ¬ StrictMono p := mt strictMono_iff_eq_one.mp hp
  have hnot_adj : ¬ ∀ i : ℕ, (hi : i + 1 < n) → p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ := by
    intro hadj
    refine hnot_sm fun i j hij ↦ ?_
    obtain ⟨jval, hj⟩ := j
    induction jval with
    | zero => exact absurd (show i.val < 0 from hij) (Nat.not_lt_zero _)
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Fin.lt_def.mp hij)) with heq | hlt
      · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext heq
        rw [hi_eq]
        exact hadj k hj
      · exact (ih (by omega) (Fin.lt_def.mpr hlt)).trans (hadj k hj)
  push Not at hnot_adj
  obtain ⟨i, hi, hge⟩ := hnot_adj
  have hne : p ⟨i + 1, hi⟩ ≠ p ⟨i, by omega⟩ := p.injective.ne (by simp [Fin.ext_iff])
  have hgt : p ⟨i + 1, hi⟩ < p ⟨i, by omega⟩ := lt_of_le_of_ne hge hne
  let a := p ⟨i + 1, hi⟩
  let b := p ⟨i, by omega⟩
  have hab_mem : (a, b) ∈ valueInversions p := by
    refine mem_valueInversions.mpr ⟨hgt, ?_⟩
    simp [a, b, Fin.lt_def]
  have hpop_lt : (popStackSort p).symm a < (popStackSort p).symm b := by
    have h := PaperLib.List.idxOf_popStackSort_succ_lt_of_gt
      (List.nodup_ofFn.mpr p.injective) (i := i) (by simpa using hi) (by simpa using hgt)
    exact Fin.lt_def.mpr (by simpa [val_symm_popStackSort, a, b] using h)
  have hab_not : (a, b) ∉ valueInversions (popStackSort p) := by
    rw [mem_valueInversions, not_and]
    exact fun _ ↦ hpop_lt.not_gt
  exact hab_not (heq ▸ hab_mem)

/-- **Strict inversion-count descent**: `#(valueInversions (popStackSort p)) < #(valueInversions p)`
whenever `p ≠ 1`. -/
theorem card_valueInversions_popStackSort_lt_of_ne_one {n : ℕ} {p : Perm (Fin n)} (hp : p ≠ 1) :
    #(valueInversions (popStackSort p)) < #(valueInversions p) :=
  Finset.card_lt_card (valueInversions_popStackSort_ssubset_of_ne_one hp)

private lemma iterate_popStackSort_eq_one_of_le {n : ℕ} {p : Perm (Fin n)} {s t : ℕ}
    (hst : s ≤ t) (hs : popStackSort^[s] p = 1) : popStackSort^[t] p = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [Nat.add_comm s d, Function.iterate_add_apply, hs, iterate_popStackSort_one]

/-- Iterating `popStackSort` `#(valueInversions p)` times always reaches `1`. -/
theorem iterate_card_valueInversions_popStackSort {n : ℕ} (p : Perm (Fin n)) :
    popStackSort^[#(valueInversions p)] p = 1 := by
  generalize hk : #(valueInversions p) = k
  induction k using Nat.strongRecOn generalizing p with
  | ind k ih =>
    by_cases hp : p = 1
    · subst hp; exact iterate_popStackSort_one n k
    · have hlt : #(valueInversions (popStackSort p)) < k :=
        hk ▸ card_valueInversions_popStackSort_lt_of_ne_one hp
      have hm := ih #(valueInversions (popStackSort p)) hlt (popStackSort p) rfl
      have hpred : popStackSort^[k - 1] (popStackSort p) = 1 :=
        iterate_popStackSort_eq_one_of_le (by omega) hm
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, Function.iterate_succ_apply]
      exact hpred

/-- **Finite termination**: every `p : Perm (Fin n)` reaches `1` in at most `n * (n - 1) / 2`
applications of `popStackSort`. -/
theorem exists_iterate_popStackSort_eq_one {n : ℕ} (p : Perm (Fin n)) :
    ∃ t ≤ n * (n - 1) / 2, popStackSort^[t] p = 1 :=
  ⟨#(valueInversions p), card_valueInversions_le p, iterate_card_valueInversions_popStackSort p⟩

/-- Existence of a finite sorting time `t` with `popStackSort^[t] p = 1`. -/
theorem exists_iterate_popStackSort_eq_one' {n : ℕ} (p : Perm (Fin n)) :
    ∃ t : ℕ, popStackSort^[t] p = 1 :=
  ⟨#(valueInversions p), iterate_card_valueInversions_popStackSort p⟩

/-- A permutation `p : Perm (Fin n)` is `t`-pop-stack-sortable when `popStackSort^[t] p = 1`. -/
def IsPopStackSortable {n : ℕ} (t : ℕ) (p : Perm (Fin n)) : Prop :=
  popStackSort^[t] p = 1

/-- Definitional unfolding of `PaperLib.Equiv.Perm.IsPopStackSortable`. -/
theorem isPopStackSortable_def {n : ℕ} (t : ℕ) (p : Perm (Fin n)) :
    IsPopStackSortable t p ↔ popStackSort^[t] p = 1 := Iff.rfl

@[simp, grind =]
theorem isPopStackSortable_iff {n : ℕ} (t : ℕ) (p : Perm (Fin n)) :
    IsPopStackSortable t p ↔ popStackSort^[t] p = 1 := Iff.rfl

/-- Computable decidability of `PaperLib.Equiv.Perm.IsPopStackSortable`. -/
instance instDecidableIsPopStackSortable {n : ℕ} (t : ℕ) (p : Perm (Fin n)) :
    Decidable (IsPopStackSortable t p) :=
  decidable_of_iff (popStackSort^[t] p = 1) (isPopStackSortable_iff t p).symm

/-- Every permutation on `Fin 0` is `t`-pop-stack-sortable. -/
theorem isPopStackSortable_zero (t : ℕ) (p : Perm (Fin 0)) : IsPopStackSortable t p :=
  Subsingleton.elim _ _

/-- The identity permutation is `t`-pop-stack-sortable for every `t : ℕ`. -/
theorem isPopStackSortable_one (n t : ℕ) : IsPopStackSortable t (1 : Perm (Fin n)) :=
  iterate_popStackSort_one n t

/-- Monotonicity of `IsPopStackSortable` in the step budget `t`. -/
theorem IsPopStackSortable.mono {n : ℕ} {p : Perm (Fin n)} {s t : ℕ} (hst : s ≤ t)
    (hs : IsPopStackSortable s p) : IsPopStackSortable t p :=
  iterate_popStackSort_eq_one_of_le hst hs

/-- The minimum number of `popStackSort` steps required to sort `p : Perm (Fin n)` to `1`. -/
def popStackSortingTime {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  Nat.find (exists_iterate_popStackSort_eq_one' p)

/-- Definitional unfolding of `PaperLib.Equiv.Perm.popStackSortingTime`. -/
theorem popStackSortingTime_def {n : ℕ} (p : Perm (Fin n)) :
    popStackSortingTime p = Nat.find (exists_iterate_popStackSort_eq_one' p) := by
  rw [popStackSortingTime]

/-- Applying `popStackSort` `popStackSortingTime p` times yields `1`. -/
@[simp, grind =]
theorem iterate_popStackSortingTime {n : ℕ} (p : Perm (Fin n)) :
    popStackSort^[popStackSortingTime p] p = 1 :=
  Nat.find_spec (exists_iterate_popStackSort_eq_one' p)

/-- `popStackSortingTime p ≤ t` iff `popStackSort^[t] p = 1`. -/
theorem popStackSortingTime_le_iff {n : ℕ} {p : Perm (Fin n)} {t : ℕ} :
    popStackSortingTime p ≤ t ↔ popStackSort^[t] p = 1 :=
  ⟨fun h ↦ iterate_popStackSort_eq_one_of_le h (iterate_popStackSortingTime p),
   fun h ↦ Nat.find_min' (exists_iterate_popStackSort_eq_one' p) h⟩

/-- `t < popStackSortingTime p` iff `popStackSort^[t] p ≠ 1`. -/
theorem lt_popStackSortingTime_iff {n : ℕ} {p : Perm (Fin n)} {t : ℕ} :
    t < popStackSortingTime p ↔ popStackSort^[t] p ≠ 1 := by
  rw [← not_le, popStackSortingTime_le_iff]

/-- Exact characterization of `popStackSortingTime p = t`. -/
theorem popStackSortingTime_eq_iff {n : ℕ} {p : Perm (Fin n)} {t : ℕ} :
    popStackSortingTime p = t ↔ popStackSort^[t] p = 1 ∧ ∀ s < t, popStackSort^[s] p ≠ 1 := by
  rw [le_antisymm_iff, popStackSortingTime_le_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hle s hst
    exact lt_popStackSortingTime_iff.mp (lt_of_lt_of_le hst hle)
  · intro hall
    by_contra hnot
    exact hall (popStackSortingTime p) (not_le.mp hnot) (iterate_popStackSortingTime p)

@[simp, grind =]
theorem popStackSortingTime_one (n : ℕ) : popStackSortingTime (1 : Perm (Fin n)) = 0 := by
  rw [← Nat.le_zero, popStackSortingTime_le_iff, Function.iterate_zero_apply]

@[simp, grind =]
theorem popStackSortingTime_eq_zero_iff {n : ℕ} {p : Perm (Fin n)} :
    popStackSortingTime p = 0 ↔ p = 1 := by
  rw [← Nat.le_zero, popStackSortingTime_le_iff, Function.iterate_zero_apply]

/-- `popStackSortingTime p` never exceeds `#(valueInversions p)`. -/
theorem popStackSortingTime_le_card_valueInversions {n : ℕ} (p : Perm (Fin n)) :
    popStackSortingTime p ≤ #(valueInversions p) :=
  popStackSortingTime_le_iff.mpr (iterate_card_valueInversions_popStackSort p)

/-- `popStackSortingTime p` never exceeds `n * (n - 1) / 2`. -/
theorem popStackSortingTime_le_choose_two {n : ℕ} (p : Perm (Fin n)) :
    popStackSortingTime p ≤ n * (n - 1) / 2 :=
  (popStackSortingTime_le_card_valueInversions p).trans (card_valueInversions_le p)

/-- Step recurrence for `popStackSortingTime` on non-identity permutations. -/
theorem popStackSortingTime_eq_succ_of_ne_one {n : ℕ} {p : Perm (Fin n)} (hp : p ≠ 1) :
    popStackSortingTime p = popStackSortingTime (popStackSort p) + 1 := by
  rw [popStackSortingTime_eq_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [Function.iterate_succ_apply]
    exact iterate_popStackSortingTime (popStackSort p)
  · cases s with
    | zero => simpa using hp
    | succ s' =>
      rw [Function.iterate_succ_apply]
      exact lt_popStackSortingTime_iff.mp (Nat.lt_of_succ_lt_succ hs)

end ValueInversionsAndSortingTime

/-! ### 5. Concrete trajectories and non-monotonicity examples -/

section Examples

/- Complete 4-step trajectory for `(5, 2, 4, 6, 3, 1)` (`[4, 1, 3, 5, 2, 0]` on `Fin 6`):
`[4, 1, 3, 5, 2, 0] ↦ [1, 4, 3, 0, 2, 5] ↦ [1, 0, 3, 4, 2, 5] ↦ [0, 1, 3, 2, 4, 5] ↦ 1`,
with `popStackSortingTime = 4`. -/
example :
    let p := ofFinList ([4, 1, 3, 5, 2, 0] : List (Fin 6)) (by decide)
    List.ofFn (popStackSort^[1] p) = ([1, 4, 3, 0, 2, 5] : List (Fin 6)) ∧
      List.ofFn (popStackSort^[2] p) = ([1, 0, 3, 4, 2, 5] : List (Fin 6)) ∧
      List.ofFn (popStackSort^[3] p) = ([0, 1, 3, 2, 4, 5] : List (Fin 6)) ∧
      popStackSort^[4] p = 1 ∧
      popStackSortingTime p = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [popStackSortingTime_eq_iff]
  decide

/-- Left weak-order non-monotonicity on `Fin 5`: `σ = (2, 3, 1, 4, 5)` and the reversal
`π = (5, 4, 3, 2, 1)` satisfy `valueInversions σ ⊆ valueInversions π`, yet `π` sorts in `1` step
while `σ` requires `2` steps and
`¬ (valueInversions (popStackSort σ) ⊆ valueInversions (popStackSort π))`. -/
theorem exists_valueInversions_subset_not_popStackSort_mono :
    ∃ σ π : Perm (Fin 5),
      valueInversions σ ⊆ valueInversions π ∧
      popStackSortingTime π = 1 ∧
      popStackSortingTime σ = 2 ∧
      ¬ (valueInversions (popStackSort σ) ⊆ valueInversions (popStackSort π)) := by
  refine ⟨ofFinList ([1, 2, 0, 3, 4] : List (Fin 5)) (by decide),
    ofFinList ([4, 3, 2, 1, 0] : List (Fin 5)) (by decide),
    by decide, ?_, ?_, by decide⟩
  · rw [popStackSortingTime_eq_iff]; decide
  · rw [popStackSortingTime_eq_iff]; decide

/- Maximum-deletion non-monotonicity: `(4, 1, 3, 5, 2)` on `Fin 5` sorts in `2` steps, whereas
deleting the maximum entry yields `(4, 1, 3, 2)` on `Fin 4`, which requires `3` steps. -/
example :
    let p5 := ofFinList ([3, 0, 2, 4, 1] : List (Fin 5)) (by decide)
    let p4 := ofFinList ([3, 0, 2, 1] : List (Fin 4)) (by decide)
    popStackSortingTime p5 = 2 ∧ popStackSortingTime p4 = 3 := by
  refine ⟨?_, ?_⟩
  · rw [popStackSortingTime_eq_iff]; decide
  · rw [popStackSortingTime_eq_iff]; decide

end Examples

end PaperLib.Equiv.Perm
