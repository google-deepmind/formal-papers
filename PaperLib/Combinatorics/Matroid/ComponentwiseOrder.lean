module

public import PaperLib.GroupTheory.Perm.Bruhat

/-!
# Weakly Increasing Words and Componentwise Multiset Order

Combinatorial infrastructure for weakly increasing words, the componentwise partial order
`Multiset.CompLe` on finite multisets over a linear order, and its bridge to `Finset.GaleLe`,
proved completely under standard Lean axioms:

1. **Permutation invariance of componentwise order**: for monotone words `s t : Fin k → α`,
   `(∀ i, s i ≤ t i) ↔ ∃ π : Equiv.Perm (Fin k), ∀ i, s i ≤ t (π i)`
   (`Monotone.forall_le_of_exists_perm_le`, `Monotone.forall_le_iff_exists_perm_le`).
2. **Componentwise order on finite multisets**: `Multiset.CompLe` via sorted lists
   `Multiset.sort`, reflexivity, transitivity, antisymmetry, computable decidability,
   monotone-word and permutation characterizations, upper/lower threshold-count equivalences,
   and additivity under `+`, `∑`, and scalar multiplication `•`.
3. **Set–multiset bridges**: exact identification of `Multiset.CompLe` on `Finset.val` with
   `Finset.GaleLe` (`Finset.val_compLe_iff_galeLe`), scaled Gale-sum bounds
   (`Finset.sum_val_compLe_nsmul`), and pairwise multiset-sum characterizations via
   union/intersection and symmetric difference (`Finset.val_add_val_eq_iff`,
   `Finset.val_add_val_eq_iff_symmDiff`, `Finset.val_add_val_eq_iff_union_symmDiff`).
4. **Concrete witnesses**: sorted-concatenation, comparability, equal-cardinality
   incomparability, and distinct-cardinality non-comparability witnesses.

## Main declarations

- `Monotone.forall_le_of_exists_perm_le`, `Monotone.forall_le_iff_exists_perm_le`.
- `Multiset.CompLe`, `Multiset.compLe_def`, `Multiset.compLe_iff`, `Multiset.CompLe.card_eq`,
  `Multiset.CompLe.getElem_sort_le`, `Multiset.compLe_iff_getElem_sort`, `Multiset.CompLe.refl`,
  `Multiset.CompLe.trans`, `Multiset.CompLe.antisymm`, `Multiset.instDecidableRelCompLe`,
  `Multiset.compLe_zero_iff`, `Multiset.zero_compLe_iff`, `Multiset.compLe_singleton_iff`,
  `Multiset.monotone_getElem_sort`, `Multiset.sort_ofFn_of_monotone`,
  `Multiset.compLe_iff_exists_perm_le`, `Multiset.compLe_iff_card_filter_ge`,
  `Multiset.compLe_iff_card_filter_le`, `Multiset.compLe_iff_card_filter_le_mem`,
  `Multiset.CompLe.add`, `Multiset.CompLe.sum`, `Multiset.CompLe.nsmul`.
- `Finset.getElem_sort_val_eq_orderEmbOfFin`, `Finset.val_compLe_iff_galeLe`,
  `Finset.val_add_val_eq_iff`, `Finset.val_add_val_eq_iff_symmDiff`,
  `Finset.val_add_val_eq_iff_union_symmDiff`, `Finset.sum_val_compLe_nsmul`.
- `Multiset.sortedConcat_example_witness`, `Multiset.compLe_witness`,
  `Multiset.not_compLe_incomparable_witness`, `Multiset.not_compLe_card_ne_witness`.

## References

* Ethan Partida, *Shifted and Threshold Matroids*, arXiv:2408.07810 (2024) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### Section 1: Permutation Invariance for Monotone Words -/

namespace Monotone

section PermInvariance

variable {k : ℕ} {α : Type*} [LinearOrder α]

private theorem card_filter_le_val (k m : ℕ) (hm : m ≤ k) :
    (Finset.univ.filter fun j : Fin k ↦ m ≤ j.val).card = k - m := by
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun j : Fin k ↦ m ≤ j.val)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcompl
  have hlt : (Finset.univ.filter fun j : Fin k ↦ j.val < m).card = m := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hm]
  omega

private theorem le_apply_iff_card_filter_ge {f : Fin k → α} (hf : Monotone f)
    (i : Fin k) (x : α) :
    x ≤ f i ↔ k - i.val ≤ (Finset.univ.filter fun j : Fin k ↦ x ≤ f j).card := by
  constructor
  · intro hxi
    refine (card_filter_le_val k i.val i.isLt.le) ▸ Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hxi.trans (hf (Fin.le_def.mpr hj))
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hle := Finset.card_le_card
      (s := Finset.univ.filter fun j : Fin k ↦ x ≤ f j)
      (t := Finset.univ.filter fun j : Fin k ↦ i.val + 1 ≤ j.val) fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hjle
        push Not at hjle
        have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hjle)
        exact not_le_of_gt (lt_of_le_of_lt (hf hji) hlt) hj
    rw [card_filter_le_val k (i.val + 1) i.isLt] at hle
    have := i.isLt
    omega

private theorem apply_le_iff_card_filter_le {f : Fin k → α} (hf : Monotone f)
    (i : Fin k) (x : α) :
    f i ≤ x ↔ i.val + 1 ≤ (Finset.univ.filter fun j : Fin k ↦ f j ≤ x).card := by
  constructor
  · intro hix
    have hcard :
        (Finset.univ.filter fun j : Fin k ↦ j.val < i.val + 1).card = i.val + 1 := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt]
    refine hcard ▸ Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (hf (Fin.le_def.mpr (by omega))).trans hix
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hle := Finset.card_le_card
      (s := Finset.univ.filter fun j : Fin k ↦ f j ≤ x)
      (t := Finset.univ.filter fun j : Fin k ↦ j.val < i.val) fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hjle
        push Not at hjle
        have hij : i ≤ j := Fin.le_def.mpr hjle
        exact not_le_of_gt (lt_of_lt_of_le hlt (hf hij)) hj
    rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le] at hle
    omega

/-- If a monotone word `s` is dominated entrywise by some permutation of a monotone word `t`,
then `s i ≤ t i` holds at every index `i`. -/
theorem forall_le_of_exists_perm_le {s t : Fin k → α} (hs : Monotone s) (ht : Monotone t)
    (h : ∃ π : Equiv.Perm (Fin k), ∀ i, s i ≤ t (π i)) :
    ∀ i, s i ≤ t i := by
  obtain ⟨π, hπ⟩ := h
  intro i
  refine (le_apply_iff_card_filter_ge ht i (s i)).mpr ?_
  have h1 : k - i.val ≤ (Finset.univ.filter fun j : Fin k ↦ s i ≤ s j).card :=
    (le_apply_iff_card_filter_ge hs i (s i)).mp le_rfl
  have h2 :
      (Finset.univ.filter fun j : Fin k ↦ s i ≤ s j).card ≤
        (Finset.univ.filter fun j : Fin k ↦ s i ≤ t j).card := by
    refine Finset.card_le_card_of_injOn π
      (fun j hj ↦ ?_)
      (fun _ _ _ _ heq ↦ π.injective heq)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    exact hj.trans (hπ j)
  exact h1.trans h2

/-- Componentwise order on monotone words of length `k` is invariant under permuting the
entries of the upper word. -/
theorem forall_le_iff_exists_perm_le {s t : Fin k → α} (hs : Monotone s) (ht : Monotone t) :
    (∀ i, s i ≤ t i) ↔ ∃ π : Equiv.Perm (Fin k), ∀ i, s i ≤ t (π i) :=
  ⟨fun h ↦ ⟨1, fun i ↦ by simpa using h i⟩, forall_le_of_exists_perm_le hs ht⟩

end PermInvariance

end Monotone

/-! ### Section 2: Componentwise Order on Finite Multisets -/

namespace Multiset

section CompLe

variable {α : Type*} [LinearOrder α]

/-- **Componentwise partial order** on finite multisets over a linear order `α`: `A.CompLe B`
holds when `A` and `B` have the same cardinality and the `i`-th entry of the sorted list
`A.sort (· ≤ ·)` is at most the `i`-th entry of `B.sort (· ≤ ·)` for every index `i`. -/
def CompLe (A B : Multiset α) : Prop :=
  ∃ h : A.card = B.card,
    ∀ i : Fin A.card,
      (A.sort (· ≤ ·))[i.val]'(by simp) ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← h])

/-- Unfolded definition of `Multiset.CompLe`. -/
theorem compLe_def (A B : Multiset α) :
    A.CompLe B =
      (∃ h : A.card = B.card,
        ∀ i : Fin A.card,
          (A.sort (· ≤ ·))[i.val]'(by simp) ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← h])) := by
  rfl

/-- Characterization of `Multiset.CompLe` in terms of `A.card = B.card` and sorted entries. -/
theorem compLe_iff (A B : Multiset α) :
    A.CompLe B ↔
      ∃ h : A.card = B.card,
        ∀ i : Fin A.card,
          (A.sort (· ≤ ·))[i.val]'(by simp) ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← h]) := by
  rfl

/-- Componentwise comparability forces equal cardinalities. -/
theorem CompLe.card_eq {A B : Multiset α} (h : A.CompLe B) : A.card = B.card := by
  exact h.1

/-- Entrywise inequality on sorted lists extracted from `Multiset.CompLe`. -/
theorem CompLe.getElem_sort_le {A B : Multiset α} (h : A.CompLe B) (i : Fin A.card) :
    (A.sort (· ≤ ·))[i.val]'(by simp) ≤
      (B.sort (· ≤ ·))[i.val]'(by simp [← h.card_eq]) := by
  exact h.2 i

/-- Characterization of `Multiset.CompLe` using any common cardinality proof `k`. -/
theorem compLe_iff_getElem_sort {A B : Multiset α} {k : ℕ}
    (hA : A.card = k) (hB : B.card = k) :
    A.CompLe B ↔
      ∀ i : Fin k,
        (A.sort (· ≤ ·))[i.val]'(by simp [hA]) ≤ (B.sort (· ≤ ·))[i.val]'(by simp [hB]) := by
  exact ⟨fun h i ↦ h.getElem_sort_le (i.cast hA.symm),
    fun h ↦ ⟨hA.trans hB.symm, fun i ↦ h (i.cast hA)⟩⟩

/-- Reflexivity of `Multiset.CompLe`. -/
@[refl]
theorem CompLe.refl (A : Multiset α) : A.CompLe A := by
  exact ⟨rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `Multiset.CompLe`. -/
@[trans]
theorem CompLe.trans {A B C : Multiset α} (hAB : A.CompLe B) (hBC : B.CompLe C) : A.CompLe C := by
  exact ⟨hAB.card_eq.trans hBC.card_eq, fun i ↦
    (hAB.getElem_sort_le i).trans (hBC.getElem_sort_le (i.cast hAB.card_eq))⟩

/-- Componentwise order `Multiset.CompLe` is antisymmetric. -/
theorem CompLe.antisymm {A B : Multiset α} (hAB : A.CompLe B) (hBA : B.CompLe A) : A = B := by
  have hlen : (A.sort (· ≤ ·)).length = (B.sort (· ≤ ·)).length := by
    simp [hAB.card_eq]
  have hlist : A.sort (· ≤ ·) = B.sort (· ≤ ·) :=
    List.ext_getElem hlen fun i hi₁ hi₂ ↦
      le_antisymm
        (hAB.getElem_sort_le ⟨i, by simpa using hi₁⟩)
        (hBA.getElem_sort_le ⟨i, by simpa using hi₂⟩)
  calc
    A = ↑(A.sort (· ≤ ·)) := (A.sort_eq (· ≤ ·)).symm
    _ = ↑(B.sort (· ≤ ·)) := congrArg Coe.coe hlist
    _ = B := B.sort_eq (· ≤ ·)

/-- Only the empty multiset is componentwise bounded above by `0`. -/
@[simp, grind =]
theorem compLe_zero_iff {A : Multiset α} : A.CompLe 0 ↔ A = 0 :=
  ⟨fun h ↦ card_eq_zero.mp (by simpa using h.card_eq), fun h ↦ h ▸ CompLe.refl 0⟩

/-- Only the empty multiset is componentwise bounded below by `0`. -/
@[simp, grind =]
theorem zero_compLe_iff {B : Multiset α} : (0 : Multiset α).CompLe B ↔ B = 0 :=
  ⟨fun h ↦ card_eq_zero.mp (by simpa using h.card_eq.symm), fun h ↦ h ▸ CompLe.refl 0⟩

/-- On singleton multisets, `Multiset.CompLe` reduces to the underlying order `≤`. -/
@[simp, grind =]
theorem compLe_singleton_iff {a b : α} : ({a} : Multiset α).CompLe {b} ↔ a ≤ b := by
  constructor
  · intro h
    have h0 := h.getElem_sort_le ⟨0, by simp⟩
    simpa using h0
  · intro hab
    refine ⟨rfl, fun i ↦ ?_⟩
    have hi : i.val = 0 := Nat.lt_one_iff.mp (by simpa using i.isLt)
    simp [hi, hab]

/-- The sorted-list indexing map `i ↦ (A.sort (· ≤ ·))[i]` is monotone. -/
theorem monotone_getElem_sort (A : Multiset α) :
    Monotone fun i : Fin A.card ↦ (A.sort (· ≤ ·))[i.val]'(by simp) := by
  intro i j hij
  exact (A.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.le_def.mp hij)

/-- For any monotone word `f : Fin k → α`, sorting the multiset `↑(List.ofFn f)` recovers
`List.ofFn f`. -/
theorem sort_ofFn_of_monotone {k : ℕ} {f : Fin k → α} (hf : Monotone f) :
    ((↑(List.ofFn f) : Multiset α).sort (· ≤ ·)) = List.ofFn f := by
  have hp : (List.ofFn f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (Fin.le_def.mpr hij.le)
  have hperm : ((↑(List.ofFn f) : Multiset α).sort (· ≤ ·)).Perm (List.ofFn f) := by
    rw [← coe_eq_coe, sort_eq]
  exact hperm.eq_of_pairwise' (pairwise_sort _ (· ≤ ·)) hp

/-- Permutation invariance of `Multiset.CompLe`: `A.CompLe B` holds iff `|A| = |B|` and some
permutation of the sorted list of `B` dominates the sorted list of `A` entrywise. -/
theorem compLe_iff_exists_perm_le (A B : Multiset α) :
    A.CompLe B ↔
      ∃ h : A.card = B.card, ∃ π : Equiv.Perm (Fin A.card),
        ∀ i : Fin A.card,
          (A.sort (· ≤ ·))[i.val]'(by simp) ≤ (B.sort (· ≤ ·))[(π i).val]'(by simp [← h]) := by
  constructor
  · intro h
    exact ⟨h.card_eq, 1, fun i ↦ by simpa using h.getElem_sort_le i⟩
  · rintro ⟨h, π, hπ⟩
    refine ⟨h, ?_⟩
    have hBt : Monotone fun i : Fin A.card ↦ (B.sort (· ≤ ·))[i.val]'(by simp [← h]) :=
      fun i j hij ↦ (B.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.le_def.mp hij)
    exact (monotone_getElem_sort A).forall_le_of_exists_perm_le hBt ⟨π, hπ⟩

private theorem multiset_eq_map_finsetUniv_sort (M : Multiset α) :
    M = (Finset.univ : Finset (Fin M.card)).val.map
      fun i : Fin M.card ↦ (M.sort (· ≤ ·))[i.val]'(by simp) := by
  let f : Fin M.card → α := fun i ↦ (M.sort (· ≤ ·))[i.val]'(by simp)
  have hlist : M.sort (· ≤ ·) = (List.finRange M.card).map f :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp [f]
  have hfin : (↑(List.finRange M.card) : Multiset (Fin M.card)) =
      (Finset.univ : Finset (Fin M.card)).val := by
    ext i
    simp
  calc
    M = ↑(M.sort (· ≤ ·)) := (M.sort_eq (· ≤ ·)).symm
    _ = ↑((List.finRange M.card).map f) := congrArg Coe.coe hlist
    _ = (↑(List.finRange M.card) : Multiset (Fin M.card)).map f := by simp
    _ = (Finset.univ : Finset (Fin M.card)).val.map f := by rw [hfin]

private theorem card_filter_sort (M : Multiset α) (p : α → Prop) [DecidablePred p] :
    (M.filter p).card =
      (Finset.univ.filter fun i : Fin M.card ↦ p ((M.sort (· ≤ ·))[i.val]'(by simp))).card := by
  conv_lhs => rw [multiset_eq_map_finsetUniv_sort M, Multiset.filter_map, Multiset.card_map]
  rfl

/-- **Upper threshold-count characterization of `Multiset.CompLe`**: `A.CompLe B` if and only if
`A.card = B.card` and `(A.filter (x ≤ ·)).card ≤ (B.filter (x ≤ ·)).card` for every `x : α`. -/
theorem compLe_iff_card_filter_ge (A B : Multiset α) :
    A.CompLe B ↔
      A.card = B.card ∧ ∀ x : α, (A.filter (x ≤ ·)).card ≤ (B.filter (x ≤ ·)).card := by
  constructor
  · intro h
    refine ⟨h.card_eq, fun x ↦ ?_⟩
    rw [card_filter_sort A (x ≤ ·), card_filter_sort B (x ≤ ·)]
    refine Finset.card_le_card_of_injOn (fun i ↦ i.cast h.card_eq) (fun i hi ↦ ?_)
      (fun i _ j _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact hi.trans (h.getElem_sort_le i)
  · rintro ⟨hcard, hle⟩
    refine ⟨hcard, fun i ↦ ?_⟩
    have hBt : Monotone fun j : Fin A.card ↦ (B.sort (· ≤ ·))[j.val]'(by simp [← hcard]) :=
      fun a b hab ↦ (B.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.le_def.mp hab)
    have hA_cnt : A.card - i.val ≤
        (Finset.univ.filter fun j : Fin A.card ↦
          (A.sort (· ≤ ·))[i.val]'(by simp) ≤ (A.sort (· ≤ ·))[j.val]'(by simp)).card :=
      (Monotone.le_apply_iff_card_filter_ge (monotone_getElem_sort A) i _).mp le_rfl
    have hB_eq :
        (Finset.univ.filter fun j : Fin A.card ↦
          (A.sort (· ≤ ·))[i.val]'(by simp) ≤
            (B.sort (· ≤ ·))[j.val]'(by simp [← hcard])).card =
          (B.filter ((A.sort (· ≤ ·))[i.val]'(by simp) ≤ ·)).card := by
      rw [card_filter_sort B ((A.sort (· ≤ ·))[i.val]'(by simp) ≤ ·)]
      refine Finset.card_bij (fun j _ ↦ j.cast hcard) (fun j hj ↦ ?_)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j hj ↦ ⟨j.cast hcard.symm, by simpa using hj, by ext; simp⟩)
      simpa using hj
    rw [← card_filter_sort A ((A.sort (· ≤ ·))[i.val]'(by simp) ≤ ·)] at hA_cnt
    refine (Monotone.le_apply_iff_card_filter_ge hBt i _).mpr ?_
    rw [hB_eq]
    exact hA_cnt.trans (hle _)

/-- **Lower threshold-count characterization of `Multiset.CompLe`**: `A.CompLe B` if and only if
`A.card = B.card` and `(B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card` for every `x : α`. -/
theorem compLe_iff_card_filter_le (A B : Multiset α) :
    A.CompLe B ↔
      A.card = B.card ∧ ∀ x : α, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card := by
  constructor
  · intro h
    refine ⟨h.card_eq, fun x ↦ ?_⟩
    rw [card_filter_sort B (· ≤ x), card_filter_sort A (· ≤ x)]
    refine Finset.card_le_card_of_injOn (fun i ↦ i.cast h.card_eq.symm) (fun i hi ↦ ?_)
      (fun i _ j _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact (h.getElem_sort_le (i.cast h.card_eq.symm)).trans hi
  · rintro ⟨hcard, hle⟩
    refine ⟨hcard, fun i ↦ ?_⟩
    have hBt : Monotone fun j : Fin A.card ↦ (B.sort (· ≤ ·))[j.val]'(by simp [← hcard]) :=
      fun a b hab ↦ (B.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.le_def.mp hab)
    have hB_cnt : i.val + 1 ≤
        (Finset.univ.filter fun j : Fin A.card ↦
          (B.sort (· ≤ ·))[j.val]'(by simp [← hcard]) ≤
            (B.sort (· ≤ ·))[i.val]'(by simp [← hcard])).card :=
      (Monotone.apply_le_iff_card_filter_le hBt i _).mp le_rfl
    have hB_eq :
        (Finset.univ.filter fun j : Fin A.card ↦
          (B.sort (· ≤ ·))[j.val]'(by simp [← hcard]) ≤
            (B.sort (· ≤ ·))[i.val]'(by simp [← hcard])).card =
          (B.filter (· ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← hcard]))).card := by
      rw [card_filter_sort B (· ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← hcard]))]
      refine Finset.card_bij (fun j _ ↦ j.cast hcard) (fun j hj ↦ ?_)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j hj ↦ ⟨j.cast hcard.symm, by simpa using hj, by ext; simp⟩)
      simpa using hj
    rw [hB_eq] at hB_cnt
    have hA_eq :
        (Finset.univ.filter fun j : Fin A.card ↦
          (A.sort (· ≤ ·))[j.val]'(by simp) ≤
            (B.sort (· ≤ ·))[i.val]'(by simp [← hcard])).card =
          (A.filter (· ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← hcard]))).card :=
      (card_filter_sort A (· ≤ (B.sort (· ≤ ·))[i.val]'(by simp [← hcard]))).symm
    refine (Monotone.apply_le_iff_card_filter_le (monotone_getElem_sort A) i _).mpr ?_
    rw [hA_eq]
    exact hB_cnt.trans (hle _)

/-- **Finite lower threshold-count check for `Multiset.CompLe`**: it suffices to check the lower
threshold inequality at elements `x ∈ B`. -/
theorem compLe_iff_card_filter_le_mem (A B : Multiset α) :
    A.CompLe B ↔
      A.card = B.card ∧ ∀ x ∈ B, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card := by
  constructor
  · intro h
    obtain ⟨hcard, hle⟩ := (compLe_iff_card_filter_le A B).mp h
    exact ⟨hcard, fun x _ ↦ hle x⟩
  · rintro ⟨hcard, hmem⟩
    refine (compLe_iff_card_filter_le A B).mpr ⟨hcard, fun x ↦ ?_⟩
    by_cases hzero : (B.filter (· ≤ x)).card = 0
    · rw [hzero]
      exact Nat.zero_le _
    · have hpos : 0 < (B.filter (· ≤ x)).card := Nat.pos_of_ne_zero hzero
      let S := B.filter (· ≤ x)
      let m := (S.sort (· ≤ ·))[S.card - 1]'(by
        rw [length_sort]; exact Nat.sub_lt hpos Nat.one_pos)
      have hmS : m ∈ S := by
        rw [← mem_sort (· ≤ ·)]
        exact List.getElem_mem _
      have hmB : m ∈ B := (mem_filter.mp hmS).1
      have hmx : m ≤ x := (mem_filter.mp hmS).2
      have hB_le : (B.filter (· ≤ x)).card ≤ (B.filter (· ≤ m)).card := by
        have hsub : B.filter (· ≤ x) ≤ B.filter (· ≤ m) := by
          rw [le_iff_count]
          intro b
          by_cases hb : b ∈ B.filter (· ≤ x)
          · have hbS : b ∈ S := hb
            rw [← mem_sort (· ≤ ·)] at hbS
            obtain ⟨idx, hidx, hbeq⟩ := List.mem_iff_getElem.mp hbS
            have hbm : b ≤ m := by
              rw [← hbeq]
              refine (S.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.le_def.mpr ?_)
              dsimp only
              rw [S.length_sort (· ≤ ·)] at hidx
              omega
            by_cases hbm' : b ≤ m
            · simp only [count_filter]
              split_ifs <;> simp_all
            · exact absurd hbm hbm'
          · have hcnt0 : (B.filter (· ≤ x)).count b = 0 := count_eq_zero.mpr hb
            omega
        exact card_le_card hsub
      have hA_le : (A.filter (· ≤ m)).card ≤ (A.filter (· ≤ x)).card :=
        card_le_card (by
          rw [le_iff_count]
          intro a
          simp only [count_filter]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.trans hmx) h2
          · exact Nat.zero_le _
          · exact le_rfl)
      exact hB_le.trans ((hmem m hmB).trans hA_le)

/-- Computable decidability of `Multiset.CompLe` on any linear order, using the finite threshold
check over `x ∈ B`. -/
instance instDecidableRelCompLe : DecidableRel (Multiset.CompLe (α := α)) := fun A B ↦
  decidable_of_iff
    (A.card = B.card ∧ ∀ x ∈ B, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card)
    (compLe_iff_card_filter_le_mem A B).symm

/-- Componentwise order on finite multisets is additive under `+`. -/
theorem CompLe.add {A A' B B' : Multiset α} (hA : A.CompLe A') (hB : B.CompLe B') :
    (A + B).CompLe (A' + B') := by
  rw [compLe_iff_card_filter_ge] at hA hB ⊢
  refine ⟨by simp [hA.1, hB.1], fun x ↦ ?_⟩
  simp only [filter_add, card_add]
  exact Nat.add_le_add (hA.2 x) (hB.2 x)

/-- Componentwise order on finite multisets is additive over finite sums `∑`. -/
theorem CompLe.sum {ι : Type*} (s : Finset ι) {f g : ι → Multiset α}
    (h : ∀ i ∈ s, (f i).CompLe (g i)) :
    (∑ i ∈ s, f i).CompLe (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Scalar multiplication by `n : ℕ` preserves `Multiset.CompLe`. -/
theorem CompLe.nsmul {A B : Multiset α} (n : ℕ) (h : A.CompLe B) :
    (n • A).CompLe (n • B) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ih.add h

end CompLe

end Multiset

/-! ### Section 3: Finset–Multiset Bridges -/

namespace Finset

section Bridges

private lemma count_finset_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    s.val.count x = if x ∈ s then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem s.nodup h
  · exact Multiset.count_eq_zero.mpr (by simpa using h)

/-- The `i`-th entry of `(A.val).sort (· ≤ ·)` agrees with `A.orderEmbOfFin hk i`. -/
theorem getElem_sort_val_eq_orderEmbOfFin {α : Type*} [LinearOrder α]
    (A : Finset α) {k : ℕ} (hk : A.card = k) (i : Fin k) :
    (A.val.sort (· ≤ ·))[i.val]'(by simp [hk]) = A.orderEmbOfFin hk i := by
  have hmono : StrictMono fun j : Fin k ↦ (A.val.sort (· ≤ ·))[j.val]'(by simp [hk]) := by
    intro a b hab
    have hnd : (A.val.sort (· ≤ ·)).Nodup := by
      rw [← Multiset.coe_nodup, Multiset.sort_eq]
      exact A.nodup
    have hle : (A.val.sort (· ≤ ·))[a.val]'(by simp [hk]) ≤
        (A.val.sort (· ≤ ·))[b.val]'(by simp [hk]) :=
      (A.val.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.lt_def.mp hab).le
    have hne : (A.val.sort (· ≤ ·))[a.val]'(by simp [hk]) ≠
        (A.val.sort (· ≤ ·))[b.val]'(by simp [hk]) :=
      hnd.getElem_inj_iff.ne.mpr (Fin.val_ne_of_ne hab.ne)
    exact lt_of_le_of_ne hle hne
  have hmem : ∀ j : Fin k, (A.val.sort (· ≤ ·))[j.val]'(by simp [hk]) ∈ A := fun j ↦ by
    rw [← Finset.mem_val, ← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem (by simp [hk])
  have heq := orderEmbOfFin_unique hk hmem hmono
  exact congrFun heq.symm i

/-- Componentwise multiset order on `Finset.val` coincides with `Finset.GaleLe`. -/
@[simp, grind =]
theorem val_compLe_iff_galeLe {α : Type*} [LinearOrder α] (A B : Finset α) :
    A.val.CompLe B.val ↔ A.GaleLe B := by
  constructor
  · intro h
    have hcard : A.card = B.card := h.card_eq
    rw [galeLe_iff_orderEmbOfFin rfl hcard.symm]
    intro i
    rw [← getElem_sort_val_eq_orderEmbOfFin A rfl i,
      ← getElem_sort_val_eq_orderEmbOfFin B hcard.symm i]
    exact h.getElem_sort_le i
  · intro h
    have hcard : A.card = B.card := h.card_eq
    refine ⟨hcard, fun i ↦ ?_⟩
    rw [getElem_sort_val_eq_orderEmbOfFin A rfl i,
      getElem_sort_val_eq_orderEmbOfFin B hcard.symm i]
    exact (galeLe_iff_orderEmbOfFin rfl hcard.symm).mp h i

/-- Pairwise multiset sum equality on finite sets is equivalent to simultaneous equality of
unions and intersections. -/
theorem val_add_val_eq_iff {α : Type*} [DecidableEq α] (B₁ B₂ D₁ D₂ : Finset α) :
    B₁.val + B₂.val = D₁.val + D₂.val ↔
      B₁ ∪ B₂ = D₁ ∪ D₂ ∧ B₁ ∩ B₂ = D₁ ∩ D₂ := by
  rw [Multiset.ext]
  simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_inter, Multiset.count_add,
    count_finset_val]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> have hx := h x <;>
      by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;>
        by_cases h3 : x ∈ D₁ <;> by_cases h4 : x ∈ D₂ <;> simp_all
  · rintro ⟨hu, hi⟩ x
    have hux := hu x
    have hix := hi x
    by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;>
      by_cases h3 : x ∈ D₁ <;> by_cases h4 : x ∈ D₂ <;> simp_all

/-- Pairwise multiset sum equality on finite sets is equivalent to simultaneous equality of
symmetric differences and intersections. -/
theorem val_add_val_eq_iff_symmDiff {α : Type*} [DecidableEq α] (B₁ B₂ D₁ D₂ : Finset α) :
    B₁.val + B₂.val = D₁.val + D₂.val ↔
      symmDiff B₁ B₂ = symmDiff D₁ D₂ ∧ B₁ ∩ B₂ = D₁ ∩ D₂ := by
  rw [Multiset.ext]
  simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.mem_inter, Multiset.count_add,
    count_finset_val]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> have hx := h x <;>
      by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;>
        by_cases h3 : x ∈ D₁ <;> by_cases h4 : x ∈ D₂ <;> simp_all
  · rintro ⟨hs, hi⟩ x
    have hsx := hs x
    have hix := hi x
    by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;>
      by_cases h3 : x ∈ D₁ <;> by_cases h4 : x ∈ D₂ <;> simp_all

/-- Pairwise multiset sum equality on finite sets is equivalent to simultaneous equality of
unions and symmetric differences. -/
theorem val_add_val_eq_iff_union_symmDiff {α : Type*} [DecidableEq α] (B₁ B₂ D₁ D₂ : Finset α) :
    B₁.val + B₂.val = D₁.val + D₂.val ↔
      B₁ ∪ B₂ = D₁ ∪ D₂ ∧ symmDiff B₁ B₂ = symmDiff D₁ D₂ := by
  rw [Multiset.ext]
  simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_symmDiff, Multiset.count_add,
    count_finset_val]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> have hx := h x <;>
      by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;>
        by_cases h3 : x ∈ D₁ <;> by_cases h4 : x ∈ D₂ <;> simp_all
  · rintro ⟨hu, hs⟩ x
    have hux := hu x
    have hsx := hs x
    by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;>
      by_cases h3 : x ∈ D₁ <;> by_cases h4 : x ∈ D₂ <;> simp_all

/-- If every finite set `B i` (`i : Fin ℓ`) is Gale-dominated by `T`, then the multiset sum
`∑ i, (B i).val` is componentwise dominated by `ℓ • T.val`. -/
theorem sum_val_compLe_nsmul {α : Type*} [LinearOrder α] {ℓ : ℕ} {T : Finset α}
    {B : Fin ℓ → Finset α} (h : ∀ i : Fin ℓ, (B i).GaleLe T) :
    (∑ i : Fin ℓ, (B i).val).CompLe (ℓ • T.val) := by
  have hsum := Multiset.CompLe.sum (Finset.univ : Finset (Fin ℓ))
    fun i _ ↦ (val_compLe_iff_galeLe (B i) T).mpr (h i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum

end Bridges

end Finset

/-! ### Section 4: Concrete Witnesses -/

namespace Multiset

/-- Concrete sorted-concatenation witness: `{2, 3, 4} + {1, 3, 4} = {1, 2, 3, 3, 4, 4}`. -/
theorem sortedConcat_example_witness :
    (({2, 3, 4} : Multiset ℕ) + {1, 3, 4}).sort (· ≤ ·) = [1, 2, 3, 3, 4, 4] := by
  have heq : ({2, 3, 4} : Multiset ℕ) + {1, 3, 4} = ↑([1, 2, 3, 3, 4, 4] : List ℕ) := by decide
  have hmono : Monotone ![1, 2, 3, 3, 4, 4] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hof : (↑([1, 2, 3, 3, 4, 4] : List ℕ) : Multiset ℕ) =
      ↑(List.ofFn ![1, 2, 3, 3, 4, 4]) := by decide
  rw [heq, hof, sort_ofFn_of_monotone hmono]
  decide

/-- Positive witness for `Multiset.CompLe`: `{1, 2, 4} ≤ {2, 3, 4}`. -/
theorem compLe_witness : ({1, 2, 4} : Multiset ℕ).CompLe {2, 3, 4} := by
  rw [compLe_iff_card_filter_le_mem]
  refine ⟨by decide, fun x hx ↦ ?_⟩
  simp only [insert_eq_cons, mem_cons, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> decide

/-- Negative witness for `Multiset.CompLe`: equal-cardinality multisets `{1, 4}` and `{2, 3}`
are incomparable. -/
theorem not_compLe_incomparable_witness : ¬ ({1, 4} : Multiset ℕ).CompLe {2, 3} := by
  rw [compLe_iff_card_filter_le_mem]
  intro ⟨_, h⟩
  exact absurd (h 3 (by simp)) (by decide)

/-- Negative witness for `Multiset.CompLe`: multisets of different cardinalities are never
comparable. -/
theorem not_compLe_card_ne_witness : ¬ ({1} : Multiset ℕ).CompLe {1, 2} :=
  fun h ↦ absurd h.card_eq (by decide)

end Multiset
