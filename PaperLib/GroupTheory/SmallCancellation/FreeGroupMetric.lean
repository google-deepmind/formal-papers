module

public import PaperLib.GroupTheory.FreeGroup.CyclicallyReducedCount
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.Equations.PowerEquation
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Metric Small Cancellation in Finitely Generated Free Groups

This module develops the classical combinatorial metric small-cancellation condition $C'(\lambda)$
on finite relator lists in `FreeGroup α` (following Lyndon–Schupp Ch. V and Bishop–Ferov):

- `FreeGroup.IsMinimalRelatorList`: minimality of a finite relator list $W$ under proper sublists
  preserving the cyclic symmetrized closure $W^S$, characterized via pairwise disjointness of
  singleton cyclic closures, exact size $|W^S| = 2 \sum_{w \in W} |w|$, and quotient presentation
  invariance `FreeGroup.cyclicSymmPresentedGroupEquiv`.
- `FreeGroup.IsMetricSmallCancellation`: the metric $C'(\lambda)$ property (minimal relator list,
  cyclically reduced power-free relators, and bounded common-prefix overlap
  $|p| < \lambda \min(|u|, |w|)$ between distinct elements $u \neq w \in W^S$), equivalent to a
  uniform bound on `FreeGroup.lcp`, implying the central tree property for $\lambda \le 1/2$, and
  yielding injectivity of length-$c$ prefixes on $W^S$.
- `FreeGroup.HasSelfOverlap`, `FreeGroup.HasPairOverlap`: single-relator and pair-relator failure
  predicates ($\mathrm{NC}^1_\lambda$ and $\mathrm{NC}^2_\lambda$) and their exact equivalence with
  the negation of `IsMetricSmallCancellation` when all relators are nontrivial cyclically reduced
  and $0 < \lambda \le 1$.
- Concrete positive, non-minimal, and overlap benchmark witnesses on `FreeGroup (Fin 2)`.

## Main declarations

* `FreeGroup.IsMinimalRelatorList`, `FreeGroup.isMinimalRelatorList_iff_disjoint`,
  `FreeGroup.relatorSymmMap`, `FreeGroup.relatorSymmMap_injective`,
  `FreeGroup.card_cyclicSymmFinset_of_minimal`, `FreeGroup.normalClosure_cyclicSymmFinset`,
  `FreeGroup.cyclicSymmPresentedGroupEquiv`: minimality, cyclic symmetrized closure counting, and
  presentation invariance.
* `FreeGroup.IsMetricSmallCancellation`, `FreeGroup.isMetricSmallCancellation_iff_lcp`,
  `FreeGroup.IsMetricSmallCancellation.mono`, `FreeGroup.IsMetricSmallCancellation.sublist`,
  `FreeGroup.IsMetricSmallCancellation.hasCentralTreeProperty`,
  `FreeGroup.IsMetricSmallCancellation.take_injOn`: the metric $C'(\lambda)$ predicate, `lcp`
  characterization, monotonicity, central-tree bridge, and prefix injectivity.
* `FreeGroup.HasSelfOverlap`, `FreeGroup.HasPairOverlap`,
  `FreeGroup.hasSelfOverlap_iff_lcp`, `FreeGroup.hasPairOverlap_iff_lcp`,
  `FreeGroup.not_isMetricSmallCancellation_iff`: overlap failure predicates and exact dichotomy.

## References

* Alex Bishop, Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented
  Groups*, arXiv:2002.07356 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FreeGroup

section ListEraseHelpers

private lemma cyclicSymmFinset_sublist_eraseIdx {α : Type*} [DecidableEq α] :
    ∀ {U W : List (FreeGroup α)}, List.Sublist U W → U ≠ W →
      ∃ i : Fin W.length, cyclicSymmFinset U ⊆ cyclicSymmFinset (W.eraseIdx i.val)
  | [], [], _, hne => False.elim (hne rfl)
  | [], _ :: _, _, _ =>
    ⟨⟨0, Nat.succ_pos _⟩, by
      simp only [cyclicSymmFinset_nil, Finset.empty_subset]⟩
  | _ :: _, x :: _, List.Sublist.cons _ hsub, _ =>
    ⟨⟨0, Nat.succ_pos _⟩, cyclicSymmFinset_mono hsub⟩
  | x :: u, _ :: w, List.Sublist.cons_cons _ hsub, hne => by
    have hune : u ≠ w := fun heq ↦ hne (congrArg (x :: ·) heq)
    obtain ⟨i, hi⟩ := cyclicSymmFinset_sublist_eraseIdx hsub hune
    refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, fun z hz ↦ ?_⟩
    rw [mem_cyclicSymmFinset_iff] at hz ⊢
    obtain ⟨y, hy, d, hd, hzy⟩ := hz
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨y, List.mem_cons_self, d, hd, hzy⟩
    · have hz_u : z ∈ cyclicSymmFinset u :=
        mem_cyclicSymmFinset_iff.mpr ⟨y, hy', d, hd, hzy⟩
      obtain ⟨y', hy', d', hd', hzy'⟩ := mem_cyclicSymmFinset_iff.mp (hi hz_u)
      exact ⟨y', List.mem_cons_of_mem _ hy', d', hd', hzy'⟩

private lemma cyclicSymmFinset_eraseIdx_subset_of_sublist {α : Type*} [DecidableEq α] :
    ∀ {U W : List (FreeGroup α)}, List.Sublist U W → ∀ i : Fin U.length,
      ∃ j : Fin W.length,
        W[j.val] = U[i.val] ∧
        cyclicSymmFinset (U.eraseIdx i.val) ⊆ cyclicSymmFinset (W.eraseIdx j.val)
  | [], _, _, i => Fin.elim0 i
  | _ :: _, [], hsub, _ => by cases hsub
  | _, x :: _, List.Sublist.cons _ hsub, i => by
    obtain ⟨j, hj_eq, hj_sub⟩ := cyclicSymmFinset_eraseIdx_subset_of_sublist hsub i
    refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj_eq, fun z hz ↦ ?_⟩
    exact cyclicSymmFinset_mono (List.sublist_cons_self x _) (hj_sub hz)
  | x :: u, _ :: w, List.Sublist.cons_cons _ hsub, ⟨0, _⟩ =>
    ⟨⟨0, Nat.succ_pos _⟩, rfl, cyclicSymmFinset_mono hsub⟩
  | x :: _, _ :: _, List.Sublist.cons_cons _ hsub, ⟨i + 1, hi⟩ => by
    obtain ⟨j, hj_eq, hj_sub⟩ :=
      cyclicSymmFinset_eraseIdx_subset_of_sublist hsub ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj_eq, fun z hz ↦ ?_⟩
    rw [List.eraseIdx_cons_succ, mem_cyclicSymmFinset_iff] at hz
    obtain ⟨y, hy, d, hd, hzy⟩ := hz
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact mem_cyclicSymmFinset_iff.mpr ⟨y, List.mem_cons_self, d, hd, hzy⟩
    · have hz_sub := hj_sub (mem_cyclicSymmFinset_iff.mpr ⟨y, hy', d, hd, hzy⟩)
      exact cyclicSymmFinset_mono (List.sublist_cons_self x _) hz_sub

private lemma cyclicSymmFinset_eq_biUnion_fin {α : Type*} [DecidableEq α]
    (W : List (FreeGroup α)) :
    cyclicSymmFinset W =
      Finset.univ.biUnion fun i : Fin W.length ↦ cyclicSymmFinset [W[i.val]] := by
  ext u
  simp only [mem_cyclicSymmFinset_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, d, hd, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨⟨i, hi⟩, W[i], List.mem_singleton.mpr rfl, d, hd, h⟩
  · rintro ⟨i, w, hw, d, hd, h⟩
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨W[i.val], List.getElem_mem i.isLt, d, hd, h⟩

private lemma cyclicSymmFinset_eraseIdx_eq_biUnion {α : Type*} [DecidableEq α]
    (W : List (FreeGroup α)) (i : Fin W.length) :
    cyclicSymmFinset (W.eraseIdx i.val) =
      (Finset.univ.erase i).biUnion fun j : Fin W.length ↦ cyclicSymmFinset [W[j.val]] := by
  ext u
  simp only [mem_cyclicSymmFinset_iff, Finset.mem_biUnion, Finset.mem_erase,
    Finset.mem_univ, and_true, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨w, hw, d, hd, h⟩
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
    have hlen : (W.eraseIdx i.val).length = W.length - 1 := List.length_eraseIdx_of_lt i.isLt
    rw [List.getElem_eraseIdx] at hkw
    split_ifs at hkw with hki
    · exact ⟨⟨k, by omega⟩, Fin.ne_of_val_ne (by dsimp only; omega),
        ⟨d, by simpa [hkw] using hd, by simpa [hkw] using h⟩⟩
    · exact ⟨⟨k + 1, by omega⟩, Fin.ne_of_val_ne (by dsimp only; omega),
        ⟨d, by simpa [hkw] using hd, by simpa [hkw] using h⟩⟩
  · rintro ⟨⟨j, hj⟩, hji, d, hd, h⟩
    have hne : j ≠ i.val := fun heq ↦ hji (Fin.ext heq)
    refine ⟨W[j], ?_, d, hd, h⟩
    have hlen_er : (W.eraseIdx i.val).length = W.length - 1 := List.length_eraseIdx_of_lt i.isLt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (W.eraseIdx i.val)[j]'(by omega) = W[j] := by
        rw [List.getElem_eraseIdx]
        split_ifs with hlt'
        · rfl
        · omega
      exact hget ▸ List.getElem_mem (by omega)
    · have hget : (W.eraseIdx i.val)[j - 1]'(by omega) = W[j] := by
        rw [List.getElem_eraseIdx]
        split_ifs with hlt'
        · omega
        · congr 1; omega
      exact hget ▸ List.getElem_mem (by omega)

end ListEraseHelpers

section MinimalityAndQuotient

variable {α : Type*} [DecidableEq α]

/-- A relator list `W : List (FreeGroup α)` is minimal if no proper sublist has the same cyclic
symmetrized closure `cyclicSymmFinset W`. -/
def IsMinimalRelatorList (W : List (FreeGroup α)) : Prop :=
  ∀ U : List (FreeGroup α), List.Sublist U W → cyclicSymmFinset U = cyclicSymmFinset W → U = W

/-- Definitional unfolding of `FreeGroup.IsMinimalRelatorList`. -/
lemma isMinimalRelatorList_def (W : List (FreeGroup α)) :
    IsMinimalRelatorList W =
      (∀ U : List (FreeGroup α),
        List.Sublist U W → cyclicSymmFinset U = cyclicSymmFinset W → U = W) :=
  rfl

/-- The empty relator list is vacuously minimal. -/
@[simp]
lemma isMinimalRelatorList_nil : IsMinimalRelatorList ([] : List (FreeGroup α)) :=
  fun _ h _ ↦ List.sublist_nil.mp h

/-- A singleton relator list `[w]` is minimal iff `w ≠ 1`. -/
@[simp]
theorem isMinimalRelatorList_singleton_iff {w : FreeGroup α} :
    IsMinimalRelatorList [w] ↔ w ≠ 1 := by
  constructor
  · intro hmin rfl
    have heq := hmin [] (List.nil_sublist _) (by ext; simp)
    simp at heq
  · intro hw U hsub heq
    rcases List.sublist_singleton.mp hsub with rfl | rfl
    · have hpos : 0 < w.toWord.length := List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hw)
      have hmem : w ∈ cyclicSymmFinset [w] :=
        mem_cyclicSymmFinset_iff.mpr ⟨w, List.mem_singleton.mpr rfl, 0, hpos,
          Or.inl (cyclicRotate_zero w).symm⟩
      rw [← heq] at hmem
      simp at hmem
    · rfl

/-- A relator list `W` is minimal iff deleting any single index strictly shrinks
`cyclicSymmFinset W`. -/
theorem isMinimalRelatorList_iff_eraseIdx (W : List (FreeGroup α)) :
    IsMinimalRelatorList W ↔
      ∀ i : Fin W.length, cyclicSymmFinset (W.eraseIdx i.val) ≠ cyclicSymmFinset W := by
  constructor
  · intro hmin i heq
    have hi := i.isLt
    have hlen := congrArg (List.length (α := FreeGroup α))
      (hmin (W.eraseIdx i.val) (List.eraseIdx_sublist _ _) heq)
    rw [List.length_eraseIdx_of_lt hi] at hlen
    omega
  · intro herase U hsub heq
    by_contra hne
    obtain ⟨i, hi⟩ := cyclicSymmFinset_sublist_eraseIdx hsub hne
    have hsub_full : cyclicSymmFinset (W.eraseIdx i.val) ⊆ cyclicSymmFinset W :=
      cyclicSymmFinset_mono (List.eraseIdx_sublist _ _)
    exact herase i (Finset.Subset.antisymm hsub_full (heq ▸ hi))

/-- Every element of a minimal relator list is non-identity. -/
theorem IsMinimalRelatorList.ne_one {W : List (FreeGroup α)} (hmin : IsMinimalRelatorList W) :
    ∀ w ∈ W, w ≠ 1 := by
  intro w hw rfl
  obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
  apply (isMinimalRelatorList_iff_eraseIdx W).mp hmin ⟨i, hi⟩
  refine Finset.Subset.antisymm (cyclicSymmFinset_mono (List.eraseIdx_sublist _ _)) ?_
  rw [cyclicSymmFinset_eraseIdx_eq_biUnion, cyclicSymmFinset_eq_biUnion_fin]
  intro u hu
  rw [Finset.mem_biUnion] at hu ⊢
  obtain ⟨j, _, hj⟩ := hu
  rcases eq_or_ne j ⟨i, hi⟩ with rfl | hji
  · simp [hwi] at hj
  · exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hj⟩

/-- Minimality passes to sublists. -/
theorem IsMinimalRelatorList.sublist {U W : List (FreeGroup α)}
    (hmin : IsMinimalRelatorList W) (hsub : List.Sublist U W) : IsMinimalRelatorList U := by
  rw [isMinimalRelatorList_iff_eraseIdx]
  intro i heq
  obtain ⟨j, hj_eq, hj_sub⟩ := cyclicSymmFinset_eraseIdx_subset_of_sublist hsub i
  refine (isMinimalRelatorList_iff_eraseIdx W).mp hmin j ?_
  refine Finset.Subset.antisymm (cyclicSymmFinset_mono (List.eraseIdx_sublist _ _)) ?_
  rw [cyclicSymmFinset_eq_biUnion_fin]
  intro u hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨k, _, hk⟩ := hu
  rcases eq_or_ne k j with rfl | hkj
  · have hu_U : u ∈ cyclicSymmFinset U := by
      rw [cyclicSymmFinset_eq_biUnion_fin]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj_eq ▸ hk⟩
    exact hj_sub (heq ▸ hu_U)
  · rw [cyclicSymmFinset_eraseIdx_eq_biUnion]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, hk⟩

/-- For a list of cyclically reduced relators, minimality is equivalent to nontriviality plus
pairwise disjointness of the singleton cyclic closures `(W[i])^S` across distinct indices. -/
theorem isMinimalRelatorList_iff_disjoint {W : List (FreeGroup α)}
    (hcr : ∀ w ∈ W, IsCyclicallyReduced w.toWord) :
    IsMinimalRelatorList W ↔
      (∀ w ∈ W, w ≠ 1) ∧
        ∀ i j : Fin W.length, i ≠ j →
          Disjoint (cyclicSymmFinset [W[i.val]]) (cyclicSymmFinset [W[j.val]]) := by
  constructor
  · intro hmin
    refine ⟨hmin.ne_one, fun i j hij ↦ ?_⟩
    rw [Finset.disjoint_left]
    intro u hui huj
    have hcr_i := hcr W[i.val] (List.getElem_mem i.isLt)
    have hcr_j := hcr W[j.val] (List.getElem_mem j.isLt)
    have hset_eq : cyclicSymmFinset [W[i.val]] = cyclicSymmFinset [W[j.val]] :=
      (hcr_i.cyclicSymmFinset_singleton_eq_of_mem hui).symm.trans
        (hcr_j.cyclicSymmFinset_singleton_eq_of_mem huj)
    refine (isMinimalRelatorList_iff_eraseIdx W).mp hmin i ?_
    refine Finset.Subset.antisymm (cyclicSymmFinset_mono (List.eraseIdx_sublist _ _)) ?_
    rw [cyclicSymmFinset_eraseIdx_eq_biUnion, cyclicSymmFinset_eq_biUnion_fin]
    intro z hz
    rw [Finset.mem_biUnion] at hz ⊢
    obtain ⟨k, _, hk⟩ := hz
    rcases eq_or_ne k i with rfl | hki
    · exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, hset_eq ▸ hk⟩
    · exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩, hk⟩
  · rintro ⟨hne, hdisj⟩
    rw [isMinimalRelatorList_iff_eraseIdx]
    intro i heq
    have hpos : 0 < W[i.val].toWord.length :=
      List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr (hne W[i.val] (List.getElem_mem i.isLt)))
    have hmem : W[i.val] ∈ cyclicSymmFinset W :=
      mem_cyclicSymmFinset_iff.mpr ⟨W[i.val], List.getElem_mem i.isLt, 0, hpos,
        Or.inl (cyclicRotate_zero _).symm⟩
    rw [← heq, cyclicSymmFinset_eraseIdx_eq_biUnion, Finset.mem_biUnion] at hmem
    obtain ⟨j, hj, hmem_j⟩ := hmem
    have hmem_i : W[i.val] ∈ cyclicSymmFinset [W[i.val]] :=
      mem_cyclicSymmFinset_iff.mpr ⟨W[i.val], List.mem_singleton.mpr rfl, 0, hpos,
        Or.inl (cyclicRotate_zero _).symm⟩
    exact Finset.disjoint_left.mp (hdisj i j (Finset.mem_erase.mp hj).1.symm) hmem_i hmem_j

/-- Explicit enumeration of the cyclic symmetrized closure `W^S` from signed rotation indices
`((i, d), s)` where `i : Fin W.length`, `d : Fin (W[i]).toWord.length`, and `s : Bool`. -/
def relatorSymmMap (W : List (FreeGroup α))
    (p : (Σ i : Fin W.length, Fin (W[i.val]).toWord.length) × Bool) : FreeGroup α :=
  if p.2 then cyclicRotate W[p.1.1.val] p.1.2.val else (cyclicRotate W[p.1.1.val] p.1.2.val)⁻¹

/-- Definitional unfolding of `FreeGroup.relatorSymmMap`. -/
lemma relatorSymmMap_def (W : List (FreeGroup α))
    (p : (Σ i : Fin W.length, Fin (W[i.val]).toWord.length) × Bool) :
    relatorSymmMap W p =
      if p.2 then cyclicRotate W[p.1.1.val] p.1.2.val else
          (cyclicRotate W[p.1.1.val] p.1.2.val)⁻¹ :=
  rfl

/-- Every value of `relatorSymmMap W` belongs to `cyclicSymmFinset W`. -/
theorem relatorSymmMap_mem_cyclicSymmFinset (W : List (FreeGroup α))
    (p : (Σ i : Fin W.length, Fin (W[i.val]).toWord.length) × Bool) :
    relatorSymmMap W p ∈ cyclicSymmFinset W := by
  rw [relatorSymmMap_def, mem_cyclicSymmFinset_iff]
  refine ⟨W[p.1.1.val], List.getElem_mem p.1.1.isLt, p.1.2.val, p.1.2.isLt, ?_⟩
  rcases p with ⟨_, _ | _⟩ <;> simp

/-- `cyclicSymmFinset W` is the exact range of `relatorSymmMap W`. -/
theorem image_univ_relatorSymmMap (W : List (FreeGroup α)) :
    Finset.univ.image (relatorSymmMap W) = cyclicSymmFinset W := by
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_cyclicSymmFinset_iff]
  constructor
  · rintro ⟨⟨⟨i, d⟩, _ | _⟩, rfl⟩
    · exact ⟨W[i.val], List.getElem_mem i.isLt, d.val, d.isLt, Or.inr rfl⟩
    · exact ⟨W[i.val], List.getElem_mem i.isLt, d.val, d.isLt, Or.inl rfl⟩
  · rintro ⟨w, hw, d, hd, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    rcases h with rfl | rfl
    · exact ⟨(⟨⟨i, hi⟩, ⟨d, hd⟩⟩, true), rfl⟩
    · exact ⟨(⟨⟨i, hi⟩, ⟨d, hd⟩⟩, false), rfl⟩

private lemma cyclicRotate_signed_injective {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hw1 : w ≠ 1) (hpf : ¬ TauCeti.IsProperPower w) :
    Function.Injective (fun p : Fin w.toWord.length × Bool ↦
      if p.2 then cyclicRotate w p.1.val else (cyclicRotate w p.1.val)⁻¹) := by
  let f : Fin w.toWord.length × Bool → FreeGroup α := fun ⟨d, s⟩ ↦
    if s then cyclicRotate w d.val else (cyclicRotate w d.val)⁻¹
  have himg : cyclicSymmFinset [w] = Finset.univ.image f := by
    ext u
    simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl | rfl⟩
      · exact ⟨(⟨d, hd⟩, true), rfl⟩
      · exact ⟨(⟨d, hd⟩, false), rfl⟩
    · rintro ⟨⟨⟨d, hd⟩, _ | _⟩, rfl⟩
      · exact ⟨d, hd, Or.inr rfl⟩
      · exact ⟨d, hd, Or.inl rfl⟩
  have hdom : (Finset.univ : Finset (Fin w.toWord.length × Bool)).card = 2 * w.toWord.length := by
    simp [Fintype.card_prod, mul_comm]
  rw [← Set.injOn_univ, ← Finset.coe_univ, ← Finset.card_image_iff, hdom, ← himg]
  exact (hw.card_cyclicSymmFinset_singleton_eq_iff hw1).mpr hpf

/-- When `W` is minimal and consists of cyclically reduced, power-free words, `relatorSymmMap W`
is injective. -/
theorem relatorSymmMap_injective {W : List (FreeGroup α)}
    (hmin : IsMinimalRelatorList W) (hcr : ∀ w ∈ W, IsCyclicallyReduced w.toWord)
    (hpf : ∀ w ∈ W, ¬ TauCeti.IsProperPower w) :
    Function.Injective (relatorSymmMap W) := by
  have hdisj := ((isMinimalRelatorList_iff_disjoint hcr).mp hmin).2
  rintro ⟨⟨i₁, d₁⟩, s₁⟩ ⟨⟨i₂, d₂⟩, s₂⟩ heq
  have hi_eq : i₁ = i₂ := by
    by_contra hij
    have hm₁ : relatorSymmMap W (⟨i₁, d₁⟩, s₁) ∈ cyclicSymmFinset [W[i₁.val]] := by
      rw [relatorSymmMap_def, mem_cyclicSymmFinset_iff]
      refine ⟨W[i₁.val], List.mem_singleton.mpr rfl, d₁.val, d₁.isLt, ?_⟩
      cases s₁ <;> simp
    have hm₂ : relatorSymmMap W (⟨i₂, d₂⟩, s₂) ∈ cyclicSymmFinset [W[i₂.val]] := by
      rw [relatorSymmMap_def, mem_cyclicSymmFinset_iff]
      refine ⟨W[i₂.val], List.mem_singleton.mpr rfl, d₂.val, d₂.isLt, ?_⟩
      cases s₂ <;> simp
    rw [heq] at hm₁
    exact Finset.disjoint_left.mp (hdisj i₁ i₂ hij) hm₁ hm₂
  subst hi_eq
  have hinj := cyclicRotate_signed_injective (hcr W[i₁.val] (List.getElem_mem i₁.isLt))
    (hmin.ne_one W[i₁.val] (List.getElem_mem i₁.isLt)) (hpf W[i₁.val] (List.getElem_mem i₁.isLt))
  have hp := hinj (a₁ := (d₁, s₁)) (a₂ := (d₂, s₂)) heq
  have hd_eq : d₁ = d₂ := congrArg Prod.fst hp
  have hs_eq : s₁ = s₂ := congrArg Prod.snd hp
  subst hd_eq hs_eq
  rfl

/-- Exact size of the cyclic symmetrized closure `W^S` for minimal power-free cyclically reduced
relator lists: `|W^S| = 2 ∑_{i < W.length} |W[i]|`. -/
theorem card_cyclicSymmFinset_of_minimal {W : List (FreeGroup α)}
    (hmin : IsMinimalRelatorList W) (hcr : ∀ w ∈ W, IsCyclicallyReduced w.toWord)
    (hpf : ∀ w ∈ W, ¬ TauCeti.IsProperPower w) :
    (cyclicSymmFinset W).card = 2 * ∑ i : Fin W.length, (W[i.val]).toWord.length := by
  rw [← image_univ_relatorSymmMap, Finset.card_image_of_injective _
    (relatorSymmMap_injective hmin hcr hpf), Finset.card_univ, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_bool, mul_comm]
  simp

/-- The cyclic symmetrized closure `cyclicSymmFinset W` generates the exact same normal subgroup
of `FreeGroup α` as `W.toFinset`. -/
theorem normalClosure_cyclicSymmFinset (W : List (FreeGroup α)) :
    Subgroup.normalClosure (cyclicSymmFinset W : Set (FreeGroup α)) =
      Subgroup.normalClosure (W.toFinset : Set (FreeGroup α)) := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal fun u hu ↦ ?_
    rw [Finset.mem_coe, mem_cyclicSymmFinset_iff] at hu
    obtain ⟨w, hw, d, _, h⟩ := hu
    obtain ⟨g, hg⟩ := cyclicRotate_conj w d
    have hrot : cyclicRotate w d ∈ Subgroup.normalClosure (W.toFinset : Set (FreeGroup α)) := by
      rw [hg]
      exact Subgroup.normalClosure_normal.conj_mem w
        (Subgroup.subset_normalClosure (by simpa using hw)) g
    rcases h with rfl | rfl
    · exact hrot
    · exact inv_mem hrot
  · refine Subgroup.normalClosure_le_normal fun w hw ↦ ?_
    rw [Finset.mem_coe, List.mem_toFinset] at hw
    by_cases hw1 : w = 1
    · subst hw1; exact Subgroup.one_mem _
    · have hpos : 0 < w.toWord.length :=
        List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hw1)
      refine Subgroup.subset_normalClosure ?_
      rw [Finset.mem_coe, mem_cyclicSymmFinset_iff]
      exact ⟨w, hw, 0, hpos, Or.inl (cyclicRotate_zero w).symm⟩

/-- Symmetrizing a relator list leaves its `PresentedGroup` canonically isomorphic. -/
def cyclicSymmPresentedGroupEquiv (W : List (FreeGroup α)) :
    PresentedGroup (cyclicSymmFinset W : Set (FreeGroup α)) ≃*
      PresentedGroup (W.toFinset : Set (FreeGroup α)) :=
  PresentedGroup.equivOfNormalClosureEq (normalClosure_cyclicSymmFinset W)

@[simp]
lemma cyclicSymmPresentedGroupEquiv_mk (W : List (FreeGroup α)) (x : FreeGroup α) :
    cyclicSymmPresentedGroupEquiv W (PresentedGroup.mk _ x) = PresentedGroup.mk _ x :=
  PresentedGroup.equivOfNormalClosureEq_mk (normalClosure_cyclicSymmFinset W) x

@[simp]
lemma cyclicSymmPresentedGroupEquiv_symm_mk (W : List (FreeGroup α)) (x : FreeGroup α) :
    (cyclicSymmPresentedGroupEquiv W).symm (PresentedGroup.mk _ x) = PresentedGroup.mk _ x :=
  PresentedGroup.equivOfNormalClosureEq_symm_mk (normalClosure_cyclicSymmFinset W) x

@[simp]
lemma cyclicSymmPresentedGroupEquiv_of (W : List (FreeGroup α)) (a : α) :
    cyclicSymmPresentedGroupEquiv W (PresentedGroup.of a) = PresentedGroup.of a :=
  cyclicSymmPresentedGroupEquiv_mk W (FreeGroup.of a)

@[simp]
lemma cyclicSymmPresentedGroupEquiv_symm_of (W : List (FreeGroup α)) (a : α) :
    (cyclicSymmPresentedGroupEquiv W).symm (PresentedGroup.of a) = PresentedGroup.of a :=
  cyclicSymmPresentedGroupEquiv_symm_mk W (FreeGroup.of a)

end MinimalityAndQuotient

section PrefixAndMetricSmallCanc

variable {α : Type*} [DecidableEq α]

/-- A product `u = p * a` is reduced (`u.toWord.length = p.toWord.length + a.toWord.length`)
iff `u.toWord = p.toWord ++ a.toWord`. -/
theorem eq_mul_and_length_add_iff {u p a : FreeGroup α} :
    (u = p * a ∧ u.toWord.length = p.toWord.length + a.toWord.length) ↔
      u.toWord = p.toWord ++ a.toWord := by
  constructor
  · rintro ⟨rfl, hlen⟩
    have hmul := toWord_mul_eq_take_append_drop p a
    set d := lcp p⁻¹ a
    have hlen1 : d ≤ p.toWord.length := by
      simpa [toWord_inv, invRev_length] using lcp_le_length_left p⁻¹ a
    have hlen2 : d ≤ a.toWord.length := lcp_le_length_right p⁻¹ a
    have hlen_mul := congrArg List.length hmul
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop] at hlen_mul
    have hd0 : d = 0 := by omega
    rwa [hd0, Nat.sub_zero, List.take_length, List.drop_zero] at hmul
  · intro hword
    have hu : u = p * a := by
      apply toWord_injective
      have hred : IsReduced (p.toWord ++ a.toWord) := hword ▸ isReduced_toWord (x := u)
      rw [hword]
      conv_rhs => rw [← mk_toWord (x := p), ← mk_toWord (x := a)]
      rw [mul_mk, toWord_mk, hred.reduce_eq]
    exact ⟨hu, by rw [hword, List.length_append]⟩

/-- Existence of a reduced common prefix factorization of length `n` for `u` and `w` is
equivalent to `n ≤ lcp u w`. -/
theorem le_lcp_iff_exists_factor (u w : FreeGroup α) (n : ℕ) :
    n ≤ lcp u w ↔
      ∃ p a b : FreeGroup α, p.toWord.length = n ∧
        u = p * a ∧ w = p * b ∧
        u.toWord.length = p.toWord.length + a.toWord.length ∧
        w.toWord.length = p.toWord.length + b.toWord.length := by
  constructor
  · intro hle
    rw [le_lcp_iff] at hle
    rcases hle with ⟨hnu, hnw, htake⟩
    have hred_p : IsReduced (u.toWord.take n) :=
      isReduced_toWord.infix (List.take_prefix n _).isInfix
    have hred_a : IsReduced (u.toWord.drop n) :=
      isReduced_toWord.infix (List.drop_suffix n _).isInfix
    have hred_b : IsReduced (w.toWord.drop n) :=
      isReduced_toWord.infix (List.drop_suffix n _).isInfix
    set p := mk (u.toWord.take n)
    set a := mk (u.toWord.drop n)
    set b := mk (w.toWord.drop n)
    have hp_word : p.toWord = u.toWord.take n := by rw [toWord_mk, hred_p.reduce_eq]
    have ha_word : a.toWord = u.toWord.drop n := by rw [toWord_mk, hred_a.reduce_eq]
    have hb_word : b.toWord = w.toWord.drop n := by rw [toWord_mk, hred_b.reduce_eq]
    obtain ⟨hu1, hu2⟩ := (eq_mul_and_length_add_iff (u := u) (p := p) (a := a)).mpr
      (by rw [hp_word, ha_word, List.take_append_drop])
    obtain ⟨hw1, hw2⟩ := (eq_mul_and_length_add_iff (u := w) (p := p) (a := b)).mpr
      (by rw [hp_word, htake, hb_word, List.take_append_drop])
    exact ⟨p, a, b, by rw [hp_word, List.length_take_of_le hnu], hu1, hw1, hu2, hw2⟩
  · rintro ⟨p, a, b, rfl, hu1, hw1, hu2, hw2⟩
    have hu_word := eq_mul_and_length_add_iff.mp ⟨hu1, hu2⟩
    have hw_word := eq_mul_and_length_add_iff.mp ⟨hw1, hw2⟩
    rw [le_lcp_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu2]; omega
    · rw [hw2]; omega
    · rw [hu_word, hw_word, List.take_left, List.take_left]

/-- Metric small cancellation $C'(\lambda)$ for a finite relator list `W : List (FreeGroup α)`:
`W` is minimal, every relator in `W` is cyclically reduced and not a proper power, and any pair
of distinct elements `u ≠ w` in the cyclic symmetrized closure `W^S` with reduced common prefix
factorization `u = p * a`, `w = p * b` satisfies `|p| < λ * min(|u|, |w|)`. -/
def IsMetricSmallCancellation (lam : ℝ) (W : List (FreeGroup α)) : Prop :=
  IsMinimalRelatorList W ∧
  (∀ w ∈ W, IsCyclicallyReduced w.toWord) ∧
  (∀ w ∈ W, ¬ TauCeti.IsProperPower w) ∧
  ∀ u ∈ cyclicSymmFinset W, ∀ w ∈ cyclicSymmFinset W, u ≠ w →
    ∀ p a b : FreeGroup α,
      u = p * a → w = p * b →
      u.toWord.length = p.toWord.length + a.toWord.length →
      w.toWord.length = p.toWord.length + b.toWord.length →
      (p.toWord.length : ℝ) < lam * min (u.toWord.length : ℝ) (w.toWord.length : ℝ)

/-- Definitional unfolding of `FreeGroup.IsMetricSmallCancellation`. -/
lemma isMetricSmallCancellation_def (lam : ℝ) (W : List (FreeGroup α)) :
    IsMetricSmallCancellation lam W =
      (IsMinimalRelatorList W ∧
       (∀ w ∈ W, IsCyclicallyReduced w.toWord) ∧
       (∀ w ∈ W, ¬ TauCeti.IsProperPower w) ∧
       ∀ u ∈ cyclicSymmFinset W, ∀ w ∈ cyclicSymmFinset W, u ≠ w →
         ∀ p a b : FreeGroup α,
           u = p * a → w = p * b →
           u.toWord.length = p.toWord.length + a.toWord.length →
           w.toWord.length = p.toWord.length + b.toWord.length →
           (p.toWord.length : ℝ) < lam * min (u.toWord.length : ℝ) (w.toWord.length : ℝ)) :=
  rfl

/-- Characterization of `IsMetricSmallCancellation` in terms of `FreeGroup.lcp`. -/
@[grind =]
theorem isMetricSmallCancellation_iff_lcp {lam : ℝ} {W : List (FreeGroup α)} :
    IsMetricSmallCancellation lam W ↔
      IsMinimalRelatorList W ∧
      (∀ w ∈ W, IsCyclicallyReduced w.toWord) ∧
      (∀ w ∈ W, ¬ TauCeti.IsProperPower w) ∧
      ∀ u ∈ cyclicSymmFinset W, ∀ w ∈ cyclicSymmFinset W, u ≠ w →
        (lcp u w : ℝ) < lam * min (u.toWord.length : ℝ) (w.toWord.length : ℝ) := by
  rw [isMetricSmallCancellation_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h u hu w hw huw
    obtain ⟨p, a, b, hp_len, h1, h2, h3, h4⟩ := (le_lcp_iff_exists_factor u w (lcp u w)).mp le_rfl
    simpa [hp_len] using h u hu w hw huw p a b h1 h2 h3 h4
  · intro h u hu w hw huw p a b h1 h2 h3 h4
    have hle := (le_lcp_iff_exists_factor u w p.toWord.length).mpr ⟨p, a, b, rfl, h1, h2, h3, h4⟩
    have hleR : (p.toWord.length : ℝ) ≤ (lcp u w : ℝ) := by exact_mod_cast hle
    exact lt_of_le_of_lt hleR (h u hu w hw huw)

/-- The empty relator list satisfies `IsMetricSmallCancellation lam []` for every `lam : ℝ`. -/
@[simp]
theorem isMetricSmallCancellation_nil (lam : ℝ) :
    IsMetricSmallCancellation lam ([] : List (FreeGroup α)) :=
  ⟨isMinimalRelatorList_nil, fun _ h ↦ False.elim (List.not_mem_nil h),
    fun _ h ↦ False.elim (List.not_mem_nil h), fun _ h ↦ by simp at h⟩

/-- Monotonicity of metric small cancellation in the parameter `λ`. -/
theorem IsMetricSmallCancellation.mono {lam₁ lam₂ : ℝ} {W : List (FreeGroup α)}
    (hlam : lam₁ ≤ lam₂) (hW : IsMetricSmallCancellation lam₁ W) :
    IsMetricSmallCancellation lam₂ W := by
  rw [isMetricSmallCancellation_iff_lcp] at hW ⊢
  refine ⟨hW.1, hW.2.1, hW.2.2.1, fun u hu w hw huw ↦ ?_⟩
  have hlt := hW.2.2.2 u hu w hw huw
  have hmin : 0 ≤ min (u.toWord.length : ℝ) (w.toWord.length : ℝ) :=
    le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hlam hmin)

/-- Sublists preserve `IsMetricSmallCancellation`. -/
theorem IsMetricSmallCancellation.sublist {lam : ℝ} {U W : List (FreeGroup α)}
    (hW : IsMetricSmallCancellation lam W) (hsub : List.Sublist U W) :
    IsMetricSmallCancellation lam U := by
  rw [isMetricSmallCancellation_iff_lcp] at hW ⊢
  exact ⟨hW.1.sublist hsub, fun w hw ↦ hW.2.1 w (hsub.subset hw),
    fun w hw ↦ hW.2.2.1 w (hsub.subset hw),
    fun u hu w hw huw ↦ hW.2.2.2 u (cyclicSymmFinset_mono hsub hu)
      w (cyclicSymmFinset_mono hsub hw) huw⟩

/-- A `C'(λ)` presentation with `λ ≤ 1/2` satisfies the central tree property on its relator
tuple, so its relators freely generate a free subgroup of rank `W.length`. -/
theorem IsMetricSmallCancellation.hasCentralTreeProperty {lam : ℝ} {W : List (FreeGroup α)}
    (hW : IsMetricSmallCancellation lam W) (hlam : lam ≤ 1 / 2) :
    HasCentralTreeProperty (fun i : Fin W.length ↦ W[i.val]) := by
  rw [isMetricSmallCancellation_iff_lcp] at hW
  rcases hW with ⟨hmin, hcr, _, hlcp⟩
  have hdisj := ((isMinimalRelatorList_iff_disjoint hcr).mp hmin).2
  intro p q hpq
  set u := signedElem (fun i : Fin W.length ↦ W[i.val]) p
  set w := signedElem (fun i : Fin W.length ↦ W[i.val]) q
  have hmem_sing : ∀ r : Fin W.length × Bool,
      signedElem (fun i : Fin W.length ↦ W[i.val]) r ∈ cyclicSymmFinset [W[r.1.val]] := by
    rintro ⟨i, s⟩
    have hw1 : W[i.val] ≠ 1 := hmin.ne_one _ (List.getElem_mem i.isLt)
    have hpos : 0 < W[i.val].toWord.length :=
      List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hw1)
    rw [mem_cyclicSymmFinset_iff]
    refine ⟨W[i.val], List.mem_singleton.mpr rfl, 0, hpos, ?_⟩
    cases s <;> simp [signedElem_def]
  have hu_mem : u ∈ cyclicSymmFinset W := by
    rw [cyclicSymmFinset_eq_biUnion_fin]
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, hmem_sing p⟩
  have hw_mem : w ∈ cyclicSymmFinset W := by
    rw [cyclicSymmFinset_eq_biUnion_fin]
    exact Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _, hmem_sing q⟩
  have huw : u ≠ w := by
    rcases eq_or_ne p.1 q.1 with hp1 | hp1
    · have hb : p.2 ≠ q.2 := fun heq ↦ hpq (Prod.ext hp1 heq)
      have hcr_p := hcr W[p.1.val] (List.getElem_mem p.1.isLt)
      have hne1 := hmin.ne_one W[p.1.val] (List.getElem_mem p.1.isLt)
      have hself := hcr_p.cyclicRotate_ne_inv_cyclicRotate hne1 0 0
      rw [cyclicRotate_zero] at hself
      intro heq
      rcases p with ⟨pi, _ | _⟩ <;> rcases q with ⟨qi, _ | _⟩
      · exact hb rfl
      · simp only at hp1; subst hp1; exact hself.symm (by simpa [u, w, signedElem_def] using heq)
      · simp only at hp1; subst hp1; exact hself (by simpa [u, w, signedElem_def] using heq)
      · exact hb rfl
    · intro heq
      have hq := hmem_sing q
      change w ∈ cyclicSymmFinset [W[q.1.val]] at hq
      rw [← heq] at hq
      exact Finset.disjoint_left.mp (hdisj p.1 q.1 hp1) (hmem_sing p) hq
  have hlt := hlcp u hu_mem w hw_mem huw
  have hmin_ge : 0 ≤ min (u.toWord.length : ℝ) (w.toWord.length : ℝ) :=
    le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlt_half : (lcp u w : ℝ) < (1 / 2) * min (u.toWord.length : ℝ) (w.toWord.length : ℝ) :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hlam hmin_ge)
  have hlt_min : 2 * lcp u w < min u.toWord.length w.toWord.length := by
    have h1 : (2 * (lcp u w : ℝ)) < min (u.toWord.length : ℝ) (w.toWord.length : ℝ) := by linarith
    have h2 : ((2 * lcp u w : ℕ) : ℝ) < ((min u.toWord.length w.toWord.length : ℕ) : ℝ) := by
      push_cast; exact h1
    exact_mod_cast h2
  simpa [u, w, length_toWord_signedElem] using hlt_min

/-- On any subset `S ⊆ cyclicSymmFinset W` of a `C'(λ)` presentation whose elements all have
length `≥ c` satisfying `λ * |u| ≤ c`, the length-`c` prefix map `u ↦ mk (u.toWord.take c)` is
injective on `S`. -/
theorem IsMetricSmallCancellation.take_injOn {lam : ℝ} {W : List (FreeGroup α)}
    (hW : IsMetricSmallCancellation lam W) {c : ℕ} {S : Finset (FreeGroup α)}
    (hSW : S ⊆ cyclicSymmFinset W)
    (hc : ∀ u ∈ S, lam * (u.toWord.length : ℝ) ≤ (c : ℝ) ∧ c ≤ u.toWord.length) :
    Set.InjOn (fun u : FreeGroup α ↦ mk (u.toWord.take c)) S := by
  rw [isMetricSmallCancellation_iff_lcp] at hW
  intro u hu w hw htake
  by_contra huw
  have hred_u : IsReduced (u.toWord.take c) := isReduced_toWord.infix (List.take_prefix c _).isInfix
  have hred_w : IsReduced (w.toWord.take c) := isReduced_toWord.infix (List.take_prefix c _).isInfix
  have hlist : u.toWord.take c = w.toWord.take c := by
    have hmk := congrArg toWord htake
    rwa [toWord_mk, hred_u.reduce_eq, toWord_mk, hred_w.reduce_eq] at hmk
  have hc_le_lcp : c ≤ lcp u w :=
    le_lcp_iff.mpr ⟨(hc u hu).2, (hc w hw).2, hlist⟩
  have hlt := hW.2.2.2 u (hSW hu) w (hSW hw) huw
  have hmin_le : lam * min (u.toWord.length : ℝ) (w.toWord.length : ℝ) ≤ c := by
    rcases le_total (u.toWord.length : ℝ) (w.toWord.length : ℝ) with hle | hle
    · rw [min_eq_left hle]; exact (hc u hu).1
    · rw [min_eq_right hle]; exact (hc w hw).1
  have hcR : (c : ℝ) ≤ (lcp u w : ℝ) := by exact_mod_cast hc_le_lcp
  linarith

end PrefixAndMetricSmallCanc

section OverlapDichotomy

variable {α : Type*} [DecidableEq α]

/-- Single-relator overlap property $\mathrm{NC}^1_\lambda$: `w` admits two distinct offsets
`0 ≤ d₁ < d₂ < |w|` such that the cyclic rotations `w_{≪ d₁}` and `w_{≪ d₂}` share a reduced
prefix or inverse-prefix of length at least `λ |w|`. -/
def HasSelfOverlap (lam : ℝ) (w : FreeGroup α) : Prop :=
  ∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ d₂ < w.toWord.length ∧
    ∃ x y a b : FreeGroup α,
      cyclicRotate w d₁ = x * a ∧
      cyclicRotate w d₂ = y * b ∧
      (cyclicRotate w d₁).toWord.length = x.toWord.length + a.toWord.length ∧
      (cyclicRotate w d₂).toWord.length = y.toWord.length + b.toWord.length ∧
      (x = y ∨ x = y⁻¹) ∧
      lam * (w.toWord.length : ℝ) ≤ (x.toWord.length : ℝ)

/-- Definitional unfolding of `FreeGroup.HasSelfOverlap`. -/
lemma hasSelfOverlap_def (lam : ℝ) (w : FreeGroup α) :
    HasSelfOverlap lam w =
      (∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ d₂ < w.toWord.length ∧
        ∃ x y a b : FreeGroup α,
          cyclicRotate w d₁ = x * a ∧
          cyclicRotate w d₂ = y * b ∧
          (cyclicRotate w d₁).toWord.length = x.toWord.length + a.toWord.length ∧
          (cyclicRotate w d₂).toWord.length = y.toWord.length + b.toWord.length ∧
          (x = y ∨ x = y⁻¹) ∧
          lam * (w.toWord.length : ℝ) ≤ (x.toWord.length : ℝ)) := rfl

/-- Pair-relator overlap property $\mathrm{NC}^2_\lambda$: `w₁` and `w₂` admit cyclic rotations
`(w₁)_{≪ d₁}` (`d₁ < |w₁|`) and `(w₂)_{≪ d₂}` (`d₂ < |w₂|`) sharing a reduced prefix or
inverse-prefix of length at least `λ * min(|w₁|, |w₂|)`. -/
def HasPairOverlap (lam : ℝ) (w₁ w₂ : FreeGroup α) : Prop :=
  ∃ d₁ d₂ : ℕ, d₁ < w₁.toWord.length ∧ d₂ < w₂.toWord.length ∧
    ∃ x y a b : FreeGroup α,
      cyclicRotate w₁ d₁ = x * a ∧
      cyclicRotate w₂ d₂ = y * b ∧
      (cyclicRotate w₁ d₁).toWord.length = x.toWord.length + a.toWord.length ∧
      (cyclicRotate w₂ d₂).toWord.length = y.toWord.length + b.toWord.length ∧
      (x = y ∨ x = y⁻¹) ∧
      lam * min (w₁.toWord.length : ℝ) (w₂.toWord.length : ℝ) ≤ (x.toWord.length : ℝ)

/-- Definitional unfolding of `FreeGroup.HasPairOverlap`. -/
lemma hasPairOverlap_def (lam : ℝ) (w₁ w₂ : FreeGroup α) :
    HasPairOverlap lam w₁ w₂ =
      (∃ d₁ d₂ : ℕ, d₁ < w₁.toWord.length ∧ d₂ < w₂.toWord.length ∧
        ∃ x y a b : FreeGroup α,
          cyclicRotate w₁ d₁ = x * a ∧
          cyclicRotate w₂ d₂ = y * b ∧
          (cyclicRotate w₁ d₁).toWord.length = x.toWord.length + a.toWord.length ∧
          (cyclicRotate w₂ d₂).toWord.length = y.toWord.length + b.toWord.length ∧
          (x = y ∨ x = y⁻¹) ∧
          lam * min (w₁.toWord.length : ℝ) (w₂.toWord.length : ℝ) ≤ (x.toWord.length : ℝ)) :=
  rfl

/-- `HasSelfOverlap` is antitone in `λ`. -/
theorem HasSelfOverlap.mono {lam₁ lam₂ : ℝ} {w : FreeGroup α} (hlam : lam₁ ≤ lam₂)
    (h : HasSelfOverlap lam₂ w) : HasSelfOverlap lam₁ w := by
  obtain ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, hlen⟩ := h
  refine ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)) hlen

/-- `HasPairOverlap` is symmetric in `w₁, w₂`. -/
theorem HasPairOverlap.symm {lam : ℝ} {w₁ w₂ : FreeGroup α}
    (h : HasPairOverlap lam w₁ w₂) : HasPairOverlap lam w₂ w₁ := by
  obtain ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, hlen⟩ := h
  refine ⟨d₂, d₁, hd₂, hd₁, y, x, b, a, h2, h1, h4, h3, ?_, ?_⟩
  · rcases hxy with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr (by rw [hxy, inv_inv])
  · have hxy_len : x.toWord.length = y.toWord.length := by
      rcases hxy with rfl | rfl <;> simp
    rw [min_comm, ← hxy_len]
    exact hlen

/-- `HasPairOverlap` is antitone in `λ`. -/
theorem HasPairOverlap.mono {lam₁ lam₂ : ℝ} {w₁ w₂ : FreeGroup α} (hlam : lam₁ ≤ lam₂)
    (h : HasPairOverlap lam₂ w₁ w₂) : HasPairOverlap lam₁ w₁ w₂ := by
  obtain ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, hlen⟩ := h
  refine ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, hxy, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right hlam (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    hlen

private lemma rotate_inv_prefix_iff {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord)
    {d c : ℕ} (hc : c ≤ w.toWord.length) (x : FreeGroup α) (hx : x.toWord.length = c) :
    (∃ b : FreeGroup α, cyclicRotate w d = x⁻¹ * b ∧
      (cyclicRotate w d).toWord.length = x⁻¹.toWord.length + b.toWord.length) ↔
      (∃ b' : FreeGroup α,
        (cyclicRotate w ((d + c) % w.toWord.length))⁻¹ = x * b' ∧
        ((cyclicRotate w ((d + c) % w.toWord.length))⁻¹).toWord.length =
          x.toWord.length + b'.toWord.length) := by
  set L := (cyclicRotate w d).toWord
  have hL_len : L.length = w.toWord.length := hw.length_toWord_cyclicRotate d
  have hcL : c ≤ L.length := hL_len ▸ hc
  have hrot_inv :
      ((cyclicRotate w ((d + c) % w.toWord.length))⁻¹).toWord =
        invRev (L.take c) ++ invRev (L.drop c) := by
    have h1 : cyclicRotate w ((d + c) % w.toWord.length) =
        cyclicRotate (cyclicRotate w d) c := by
      rw [cyclicRotate_mod, hw.cyclicRotate_cyclicRotate]
    rw [h1, toWord_inv, (hw.isCyclicallyReduced_cyclicRotate d).toWord_cyclicRotate,
      List.rotate_eq_drop_append_take hcL, invRev_append]
  constructor
  · rintro ⟨b, hb1, hb2⟩
    have hL_eq : L = x⁻¹.toWord ++ b.toWord := eq_mul_and_length_add_iff.mp ⟨hb1, hb2⟩
    have hlen_xi : x⁻¹.toWord.length = c := by simpa [toWord_inv] using hx
    have htake : L.take c = invRev x.toWord := by
      rw [hL_eq, ← toWord_inv, ← hlen_xi, List.take_left]
    have hdrop : L.drop c = b.toWord := by
      rw [hL_eq, ← hlen_xi, List.drop_left]
    have hrot_word :
        ((cyclicRotate w ((d + c) % w.toWord.length))⁻¹).toWord = x.toWord ++ (b⁻¹).toWord := by
      rw [hrot_inv, htake, invRev_invRev, hdrop, toWord_inv]
    obtain ⟨hb1', hb2'⟩ := (eq_mul_and_length_add_iff
      (u := (cyclicRotate w ((d + c) % w.toWord.length))⁻¹) (p := x) (a := b⁻¹)).mpr hrot_word
    exact ⟨b⁻¹, hb1', hb2'⟩
  · rintro ⟨b', hb1, hb2⟩
    have hrot_eq := eq_mul_and_length_add_iff.mp ⟨hb1, hb2⟩
    rw [hrot_inv] at hrot_eq
    have htake_len : (invRev (L.take c)).length = x.toWord.length := by
      rw [invRev_length, List.length_take_of_le hcL, hx]
    obtain ⟨htake, hdrop⟩ := List.append_inj hrot_eq htake_len
    have hL_take : L.take c = x⁻¹.toWord := by
      have hi := congrArg invRev htake
      rwa [invRev_invRev, ← toWord_inv] at hi
    have hL_drop : L.drop c = (b'⁻¹).toWord := by
      rw [toWord_inv, ← hdrop, invRev_invRev]
    have hL_eq : L = x⁻¹.toWord ++ (b'⁻¹).toWord := by
      rw [← hL_take, ← hL_drop, List.take_append_drop]
    obtain ⟨hb1', hb2'⟩ := (eq_mul_and_length_add_iff
      (u := cyclicRotate w d) (p := x⁻¹) (a := b'⁻¹)).mpr hL_eq
    exact ⟨b'⁻¹, hb1', hb2'⟩

private lemma rotate_suffix_of_lcp_inv {w : FreeGroup α} (hw : IsCyclicallyReduced w.toWord)
    {d : ℕ} (hd : d < w.toWord.length) {x a : FreeGroup α}
    (h1 : (cyclicRotate w d)⁻¹ = x * a)
    (h2 : ((cyclicRotate w d)⁻¹).toWord.length = x.toWord.length + a.toWord.length) :
    let d' := (d + a.toWord.length) % w.toWord.length
    d' < w.toWord.length ∧ cyclicRotate w d' = x⁻¹ * a⁻¹ ∧
      (cyclicRotate w d').toWord.length = (x⁻¹).toWord.length + (a⁻¹).toWord.length := by
  have hw_pos : 0 < w.toWord.length := Nat.zero_lt_of_lt hd
  set d' := (d + a.toWord.length) % w.toWord.length
  have hd' : d' < w.toWord.length := Nat.mod_lt _ hw_pos
  have hxa_word : ((cyclicRotate w d)⁻¹).toWord = x.toWord ++ a.toWord :=
    eq_mul_and_length_add_iff.mp ⟨h1, h2⟩
  have hsplit : (cyclicRotate w d).toWord = (a⁻¹).toWord ++ (x⁻¹).toWord := by
    rw [← inv_inv (cyclicRotate w d), toWord_inv, hxa_word, invRev_append, toWord_inv, toWord_inv]
  have ha_le : a.toWord.length ≤ (cyclicRotate w d).toWord.length := by
    have hlen : ((cyclicRotate w d)⁻¹).toWord.length = (cyclicRotate w d).toWord.length := by
      simp
    omega
  have hword_rot : (cyclicRotate w d').toWord = (x⁻¹).toWord ++ (a⁻¹).toWord := by
    rw [show d' = (d + a.toWord.length) % w.toWord.length from rfl, cyclicRotate_mod,
      ← hw.cyclicRotate_cyclicRotate]
    have hcr_d := hw.isCyclicallyReduced_cyclicRotate d
    rw [hcr_d.toWord_cyclicRotate, hsplit]
    have hlen_ai : (a⁻¹).toWord.length = a.toWord.length := by simp
    have hle' : a.toWord.length ≤ ((a⁻¹).toWord ++ (x⁻¹).toWord).length := by
      rw [← hsplit]; exact ha_le
    rw [List.rotate_eq_drop_append_take hle', ← hlen_ai, List.drop_left, List.take_left]
  obtain ⟨hr1, hr2⟩ := (eq_mul_and_length_add_iff
    (u := cyclicRotate w d') (p := x⁻¹) (a := a⁻¹)).mpr hword_rot
  exact ⟨hd', hr1, hr2⟩

/-- `HasPairOverlap` holds iff some cyclic rotation `w₁_{≪ d₁}` shares a common prefix of length
at least `λ * min(|w₁|, |w₂|)` with either a cyclic rotation `w₂_{≪ d₂}` or the inverse of a
cyclic rotation `(w₂_{≪ d₂})⁻¹`. -/
theorem hasPairOverlap_iff_lcp {lam : ℝ} {w₁ w₂ : FreeGroup α}
    (hw₂ : IsCyclicallyReduced w₂.toWord) :
    HasPairOverlap lam w₁ w₂ ↔
      ∃ d₁ < w₁.toWord.length, ∃ d₂ < w₂.toWord.length,
        lam * min (w₁.toWord.length : ℝ) (w₂.toWord.length : ℝ) ≤
            (lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂) : ℝ) ∨
        lam * min (w₁.toWord.length : ℝ) (w₂.toWord.length : ℝ) ≤
            (lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂)⁻¹ : ℝ) := by
  constructor
  · rintro ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, rfl | hxy, hlam⟩
    · refine ⟨d₁, hd₁, d₂, hd₂, Or.inl ?_⟩
      have hx_le : x.toWord.length ≤ lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂) :=
        (le_lcp_iff_exists_factor _ _ x.toWord.length).mpr ⟨x, a, b, rfl, h1, h2, h3, h4⟩
      exact hlam.trans (by exact_mod_cast hx_le)
    · have hc : y.toWord.length ≤ w₂.toWord.length := by
        have hlen_w₂ := hw₂.length_toWord_cyclicRotate d₂
        omega
      have hy_eq : y = x⁻¹ := by rw [hxy, inv_inv]
      have h2' : cyclicRotate w₂ d₂ = x⁻¹ * b := by rwa [hy_eq] at h2
      have h4' : (cyclicRotate w₂ d₂).toWord.length = x⁻¹.toWord.length + b.toWord.length := by
        simpa [toWord_inv, hy_eq] using h4
      have hx_len : x.toWord.length = y.toWord.length := by simp [hy_eq]
      have hw₂_pos : 0 < w₂.toWord.length := Nat.zero_lt_of_lt hd₂
      obtain ⟨b', hb1', hb2'⟩ :=
        (rotate_inv_prefix_iff hw₂ hc x hx_len).mp ⟨b, h2', h4'⟩
      set d₂' := (d₂ + y.toWord.length) % w₂.toWord.length
      refine ⟨d₁, hd₁, d₂', Nat.mod_lt _ hw₂_pos, Or.inr ?_⟩
      have hx_le : x.toWord.length ≤ lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂')⁻¹ :=
        (le_lcp_iff_exists_factor _ _ x.toWord.length).mpr ⟨x, a, b', rfl, h1, hb1', h3, hb2'⟩
      exact hlam.trans (by exact_mod_cast hx_le)
  · rintro ⟨d₁, hd₁, d₂, hd₂, h | h⟩
    · obtain ⟨x, a, b, hx_len, h1, h2, h3, h4⟩ :=
        (le_lcp_iff_exists_factor (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂)
          (lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂))).mp le_rfl
      exact ⟨d₁, d₂, hd₁, hd₂, x, x, a, b, h1, h2, h3, h4, Or.inl rfl, by rw [hx_len]; exact h⟩
    · obtain ⟨x, a, b', hx_len, h1, h2, h3, h4⟩ :=
        (le_lcp_iff_exists_factor (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂)⁻¹
          (lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂)⁻¹)).mp le_rfl
      set c := x.toWord.length
      have hw₂_pos : 0 < w₂.toWord.length := Nat.zero_lt_of_lt hd₂
      have hc : c ≤ w₂.toWord.length := by
        have hlen := congrArg (fun z : FreeGroup α ↦ z.toWord.length) h2
        have hlen2 : ((cyclicRotate w₂ d₂)⁻¹).toWord.length = w₂.toWord.length := by
          simpa using hw₂.length_toWord_cyclicRotate d₂
        omega
      set d₂_orig := (d₂ + (w₂.toWord.length - c)) % w₂.toWord.length
      have hd_shift : (d₂_orig + c) % w₂.toWord.length = d₂ := by
        dsimp only [d₂_orig]
        rw [Nat.mod_add_mod, show d₂ + (w₂.toWord.length - c) + c = w₂.toWord.length + d₂ by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hd₂]
      obtain ⟨b, hb1, hb2⟩ :=
        (rotate_inv_prefix_iff hw₂ hc x rfl).mpr ⟨b', hd_shift ▸ h2, hd_shift ▸ h4⟩
      have hxc : x.toWord.length = lcp (cyclicRotate w₁ d₁) (cyclicRotate w₂ d₂)⁻¹ := hx_len
      exact ⟨d₁, d₂_orig, hd₁, Nat.mod_lt _ hw₂_pos, x, x⁻¹, a, b, h1, hb1, h3, hb2,
        Or.inr (inv_inv x).symm, by rw [hxc]; exact h⟩

/-- `HasSelfOverlap` holds iff `w` admits distinct cyclic rotations `w_{≪ d₁}, w_{≪ d₂}`
(`0 ≤ d₁ < d₂ < |w|`) with `lcp ≥ λ |w|`, or (when `0 < λ`) a cyclic rotation and an inverse
cyclic rotation with `lcp ≥ λ |w|`. -/
theorem hasSelfOverlap_iff_lcp {lam : ℝ} (hlam : 0 < lam) {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hw1 : w ≠ 1) :
    HasSelfOverlap lam w ↔
      (∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ d₂ < w.toWord.length ∧
        lam * (w.toWord.length : ℝ) ≤ (lcp (cyclicRotate w d₁) (cyclicRotate w d₂) : ℝ)) ∨
      (∃ d₁ < w.toWord.length, ∃ d₂ < w.toWord.length,
        lam * (w.toWord.length : ℝ) ≤ (lcp (cyclicRotate w d₁) (cyclicRotate w d₂)⁻¹ : ℝ)) := by
  have hw_pos : 0 < w.toWord.length := List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hw1)
  constructor
  · rintro ⟨d₁, d₂, hd₁, hd₂, x, y, a, b, h1, h2, h3, h4, rfl | hxy, hmin⟩
    · refine Or.inl ⟨d₁, d₂, hd₁, hd₂, ?_⟩
      have hx_le : x.toWord.length ≤ lcp (cyclicRotate w d₁) (cyclicRotate w d₂) :=
        (le_lcp_iff_exists_factor _ _ x.toWord.length).mpr ⟨x, a, b, rfl, h1, h2, h3, h4⟩
      exact hmin.trans (by exact_mod_cast hx_le)
    · refine Or.inr ?_
      have hc : y.toWord.length ≤ w.toWord.length := by
        have hlen := hw.length_toWord_cyclicRotate d₂
        omega
      have hy_eq : y = x⁻¹ := by rw [hxy, inv_inv]
      have h2' : cyclicRotate w d₂ = x⁻¹ * b := by rwa [hy_eq] at h2
      have h4' : (cyclicRotate w d₂).toWord.length = x⁻¹.toWord.length + b.toWord.length := by
        simpa [toWord_inv, hy_eq] using h4
      have hx_len : x.toWord.length = y.toWord.length := by simp [hy_eq]
      obtain ⟨b', hb1', hb2'⟩ := (rotate_inv_prefix_iff hw hc x hx_len).mp ⟨b, h2', h4'⟩
      set d₂' := (d₂ + y.toWord.length) % w.toWord.length
      refine ⟨d₁, hd₁.trans hd₂, d₂', Nat.mod_lt _ hw_pos, ?_⟩
      have hx_le : x.toWord.length ≤ lcp (cyclicRotate w d₁) (cyclicRotate w d₂')⁻¹ :=
        (le_lcp_iff_exists_factor _ _ x.toWord.length).mpr ⟨x, a, b', rfl, h1, hb1', h3, hb2'⟩
      exact hmin.trans (by exact_mod_cast hx_le)
  · rintro (⟨d₁, d₂, hd₁, hd₂, h⟩ | ⟨d₁, hd₁, d₂, hd₂, h⟩)
    · obtain ⟨x, a, b, hx_len, h1, h2, h3, h4⟩ :=
        (le_lcp_iff_exists_factor (cyclicRotate w d₁) (cyclicRotate w d₂)
          (lcp (cyclicRotate w d₁) (cyclicRotate w d₂))).mp le_rfl
      exact ⟨d₁, d₂, hd₁, hd₂, x, x, a, b, h1, h2, h3, h4, Or.inl rfl, by rw [hx_len]; exact h⟩
    · obtain ⟨x, a, b', hx_len, h1, h2, h3, h4⟩ :=
        (le_lcp_iff_exists_factor (cyclicRotate w d₁) (cyclicRotate w d₂)⁻¹
          (lcp (cyclicRotate w d₁) (cyclicRotate w d₂)⁻¹)).mp le_rfl
      set c := x.toWord.length
      have hc_pos : 0 < c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        have hpos_rhs : 0 < lam * (w.toWord.length : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hw_pos)
        rw [← hx_len, hc0, Nat.cast_zero] at h
        linarith
      have hc : c ≤ w.toWord.length := by
        have hlen := hw.length_toWord_cyclicRotate d₁
        omega
      set d₂_orig := (d₂ + (w.toWord.length - c)) % w.toWord.length
      have hd_shift : (d₂_orig + c) % w.toWord.length = d₂ := by
        dsimp only [d₂_orig]
        rw [Nat.mod_add_mod, show d₂ + (w.toWord.length - c) + c = w.toWord.length + d₂ by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hd₂]
      obtain ⟨b, hb1, hb2⟩ :=
        (rotate_inv_prefix_iff hw hc x rfl).mpr ⟨b', hd_shift ▸ h2, hd_shift ▸ h4⟩
      have hd_ne : d₁ ≠ d₂_orig := by
        intro heq
        have hxa := eq_mul_and_length_add_iff.mp ⟨h1, h3⟩
        have hxb := eq_mul_and_length_add_iff.mp ⟨hb1, hb2⟩
        rw [heq] at hxa
        have htake1 : (cyclicRotate w d₂_orig).toWord.take c = x.toWord := by
          rw [hxa, List.take_left]
        have htake2 : (cyclicRotate w d₂_orig).toWord.take c = invRev x.toWord := by
          have hlen_xi : x⁻¹.toWord.length = c := by simp [c]
          rw [hxb, ← toWord_inv, ← hlen_xi, List.take_left]
        exact (isReduced_toWord (x := x)).invRev_ne_self (List.ne_nil_of_length_pos hc_pos)
          (htake2.symm.trans htake1)
      have hxc : x.toWord.length = lcp (cyclicRotate w d₁) (cyclicRotate w d₂)⁻¹ := hx_len
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · exact ⟨d₁, d₂_orig, hlt, Nat.mod_lt _ hw_pos, x, x⁻¹, a, b, h1, hb1, h3, hb2,
          Or.inr (inv_inv x).symm, by rw [hxc]; exact h⟩
      · refine ⟨d₂_orig, d₁, hgt, hd₁, x⁻¹, x, b, a, hb1, h1, hb2, h3, Or.inr rfl, ?_⟩
        simpa [toWord_inv, hxc] using h

private lemma exists_distinct_rot_of_properPower {w : FreeGroup α}
    (hw : IsCyclicallyReduced w.toWord) (hw1 : w ≠ 1) (hpow : TauCeti.IsProperPower w) :
    ∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ d₂ < w.toWord.length ∧ cyclicRotate w d₁ = cyclicRotate w d₂ := by
  have hlt := (hw.card_cyclicSymmFinset_singleton_lt_iff hw1).mpr hpow
  let f : Fin w.toWord.length × Bool → FreeGroup α := fun ⟨d, s⟩ ↦
    if s then cyclicRotate w d.val else (cyclicRotate w d.val)⁻¹
  have himg : cyclicSymmFinset [w] = Finset.univ.image f := by
    ext u
    simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl | rfl⟩
      · exact ⟨(⟨d, hd⟩, true), rfl⟩
      · exact ⟨(⟨d, hd⟩, false), rfl⟩
    · rintro ⟨⟨⟨d, hd⟩, _ | _⟩, rfl⟩
      · exact ⟨d, hd, Or.inr rfl⟩
      · exact ⟨d, hd, Or.inl rfl⟩
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have hcard := Finset.card_image_of_injective Finset.univ hinj
    rw [← himg, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      mul_comm] at hcard
    omega
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨⟨⟨d₁, hd₁⟩, s₁⟩, ⟨⟨d₂, hd₂⟩, s₂⟩, heq, hne⟩ := hnot
  cases s₁ <;> cases s₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
  · have hrot : cyclicRotate w d₁ = cyclicRotate w d₂ := inv_injective heq
    have hne_d : d₁ ≠ d₂ := fun hd ↦ hne (Prod.ext (Fin.ext hd) rfl)
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · exact ⟨d₁, d₂, hlt, hd₂, hrot⟩
    · exact ⟨d₂, d₁, hgt, hd₁, hrot.symm⟩
  · exact False.elim (hw.cyclicRotate_ne_inv_cyclicRotate hw1 d₂ d₁ heq.symm)
  · exact False.elim (hw.cyclicRotate_ne_inv_cyclicRotate hw1 d₁ d₂ heq)
  · have hne_d : d₁ ≠ d₂ := fun hd ↦ hne (Prod.ext (Fin.ext hd) rfl)
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · exact ⟨d₁, d₂, hlt, hd₂, heq⟩
    · exact ⟨d₂, d₁, hgt, hd₁, heq.symm⟩

private lemma overlap_of_not_minimal {lam : ℝ} (hlam1 : lam ≤ 1)
    {W : List (FreeGroup α)} (hcr : ∀ w ∈ W, IsCyclicallyReduced w.toWord)
    (hne : ∀ w ∈ W, w ≠ 1) (hmin : ¬ IsMinimalRelatorList W) :
    ∃ i j : Fin W.length, i ≠ j ∧ HasPairOverlap lam W[i.val] W[j.val] := by
  have hiff := isMinimalRelatorList_iff_disjoint hcr
  have hnot_disj : ∃ i j : Fin W.length, i ≠ j ∧
      ¬ Disjoint (cyclicSymmFinset [W[i.val]]) (cyclicSymmFinset [W[j.val]]) := by
    by_contra hall
    push Not at hall
    exact hmin (hiff.mpr ⟨hne, hall⟩)
  obtain ⟨i, j, hij, hnd⟩ := hnot_disj
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨u, hui, huj⟩ := hnd
  have hcr_i := hcr W[i.val] (List.getElem_mem i.isLt)
  have hcr_j := hcr W[j.val] (List.getElem_mem j.isLt)
  simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hui huj
  obtain ⟨d₁, hd₁, hu₁ | hu₁⟩ := hui <;> obtain ⟨d₂, hd₂, hu₂ | hu₂⟩ := huj
  · have hrot : cyclicRotate W[i.val] d₁ = cyclicRotate W[j.val] d₂ := hu₁.symm.trans hu₂
    refine ⟨i, j, hij, (hasPairOverlap_iff_lcp hcr_j).mpr ⟨d₁, hd₁, d₂, hd₂, Or.inl ?_⟩⟩
    rw [hrot, lcp_self, hcr_j.length_toWord_cyclicRotate]
    exact (mul_le_of_le_one_left (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hlam1).trans (by exact_mod_cast min_le_right _ _)
  · have hrot : cyclicRotate W[i.val] d₁ = (cyclicRotate W[j.val] d₂)⁻¹ := hu₁.symm.trans hu₂
    refine ⟨i, j, hij, (hasPairOverlap_iff_lcp hcr_j).mpr ⟨d₁, hd₁, d₂, hd₂, Or.inr ?_⟩⟩
    rw [hrot, lcp_self, toWord_inv, invRev_length, hcr_j.length_toWord_cyclicRotate]
    exact (mul_le_of_le_one_left (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hlam1).trans (by exact_mod_cast min_le_right _ _)
  · have hrot : cyclicRotate W[j.val] d₂ = (cyclicRotate W[i.val] d₁)⁻¹ := hu₂.symm.trans hu₁
    refine ⟨j, i, hij.symm, (hasPairOverlap_iff_lcp hcr_i).mpr ⟨d₂, hd₂, d₁, hd₁, Or.inr ?_⟩⟩
    rw [hrot, lcp_self, toWord_inv, invRev_length, hcr_i.length_toWord_cyclicRotate]
    exact (mul_le_of_le_one_left (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hlam1).trans (by exact_mod_cast min_le_right _ _)
  · have hrot : cyclicRotate W[i.val] d₁ = cyclicRotate W[j.val] d₂ :=
      inv_injective (hu₁.symm.trans hu₂)
    refine ⟨i, j, hij, (hasPairOverlap_iff_lcp hcr_j).mpr ⟨d₁, hd₁, d₂, hd₂, Or.inl ?_⟩⟩
    rw [hrot, lcp_self, hcr_j.length_toWord_cyclicRotate]
    exact (mul_le_of_le_one_left (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hlam1).trans (by exact_mod_cast min_le_right _ _)

private lemma overlap_of_inv_inv_lcp {lam : ℝ} (hlam0 : 0 < lam)
    {W : List (FreeGroup α)} (hcr : ∀ w ∈ W, IsCyclicallyReduced w.toWord)
    (hne : ∀ w ∈ W, w ≠ 1) {i j : Fin W.length} {d₁ d₂ : ℕ}
    (hd₁ : d₁ < W[i.val].toWord.length) (hd₂ : d₂ < W[j.val].toWord.length)
    (hneq : (cyclicRotate W[i.val] d₁)⁻¹ ≠ (cyclicRotate W[j.val] d₂)⁻¹)
    (hlcp : lam * min (W[i.val].toWord.length : ℝ) (W[j.val].toWord.length : ℝ) ≤
      (lcp (cyclicRotate W[i.val] d₁)⁻¹ (cyclicRotate W[j.val] d₂)⁻¹ : ℝ)) :
    (∃ w ∈ W, HasSelfOverlap lam w) ∨
      (∃ i' j' : Fin W.length, i' ≠ j' ∧ HasPairOverlap lam W[i'.val] W[j'.val]) := by
  have hcr_i := hcr W[i.val] (List.getElem_mem i.isLt)
  have hcr_j := hcr W[j.val] (List.getElem_mem j.isLt)
  obtain ⟨x, a, b, hx_len, h1, h2, h3, h4⟩ :=
    (le_lcp_iff_exists_factor _ _
      (lcp (cyclicRotate W[i.val] d₁)⁻¹ (cyclicRotate W[j.val] d₂)⁻¹)).mp le_rfl
  set d₁' := (d₁ + a.toWord.length) % W[i.val].toWord.length
  set d₂' := (d₂ + b.toWord.length) % W[j.val].toWord.length
  obtain ⟨hd₁', hr1, hl1⟩ := rotate_suffix_of_lcp_inv hcr_i hd₁ h1 h3
  obtain ⟨hd₂', hr2, hl2⟩ := rotate_suffix_of_lcp_inv hcr_j hd₂ h2 h4
  have hx_le : x.toWord.length ≤ lcp (cyclicRotate W[i.val] d₁') (cyclicRotate W[j.val] d₂') := by
    rw [hr1, hr2, le_lcp_iff_exists_factor]
    exact ⟨x⁻¹, a⁻¹, b⁻¹, by simp, rfl, rfl,
      by rw [← hr1]; exact hl1, by rw [← hr2]; exact hl2⟩
  have hlam_min : lam * min (W[i.val].toWord.length : ℝ) (W[j.val].toWord.length : ℝ) ≤
      (lcp (cyclicRotate W[i.val] d₁') (cyclicRotate W[j.val] d₂') : ℝ) :=
    hlcp.trans (by exact_mod_cast hx_len ▸ hx_le)
  rcases eq_or_ne i j with rfl | hij
  · have hd_ne : d₁' ≠ d₂' := by
      intro hd_eq
      have hrot_eq : cyclicRotate W[i.val] d₁' = cyclicRotate W[i.val] d₂' := by rw [hd_eq]
      change cyclicRotate W[i.val] d₁' = x⁻¹ * a⁻¹ at hr1
      change cyclicRotate W[i.val] d₂' = x⁻¹ * b⁻¹ at hr2
      rw [hr1, hr2] at hrot_eq
      have hab : a = b := inv_injective (mul_left_cancel hrot_eq)
      exact hneq (by rw [h1, h2, hab])
    refine Or.inl ⟨W[i.val], List.getElem_mem i.isLt,
      (hasSelfOverlap_iff_lcp hlam0 hcr_i (hne _ (List.getElem_mem i.isLt))).mpr (Or.inl ?_)⟩
    have hlam_i : lam * (W[i.val].toWord.length : ℝ) ≤
        (lcp (cyclicRotate W[i.val] d₁') (cyclicRotate W[i.val] d₂') : ℝ) := by
      simpa using hlam_min
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · exact ⟨d₁', d₂', hlt, hd₂', hlam_i⟩
    · exact ⟨d₂', d₁', hgt, hd₁', by rw [lcp_comm]; exact hlam_i⟩
  · exact Or.inr ⟨i, j, hij, (hasPairOverlap_iff_lcp hcr_j).mpr
      ⟨d₁', hd₁', d₂', hd₂', Or.inl hlam_min⟩⟩

/-- Exact failure dichotomy for metric small cancellation: on any list `W` of nontrivial cyclically
reduced relators with `0 < λ ≤ 1`, `W` fails `IsMetricSmallCancellation lam W` iff some relator
satisfies `HasSelfOverlap` ($\mathrm{NC}^1_\lambda$) or some pair of distinct indices satisfies
`HasPairOverlap` ($\mathrm{NC}^2_\lambda$). -/
theorem not_isMetricSmallCancellation_iff {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {W : List (FreeGroup α)} (hcr : ∀ w ∈ W, IsCyclicallyReduced w.toWord)
    (hne : ∀ w ∈ W, w ≠ 1) :
    ¬ IsMetricSmallCancellation lam W ↔
      (∃ w ∈ W, HasSelfOverlap lam w) ∨
      (∃ i j : Fin W.length, i ≠ j ∧ HasPairOverlap lam W[i.val] W[j.val]) := by
  constructor
  · intro hnot
    rw [isMetricSmallCancellation_iff_lcp] at hnot
    by_cases hmin : IsMinimalRelatorList W
    · by_cases hpf : ∀ w ∈ W, ¬ TauCeti.IsProperPower w
      · have hfail : ∃ u ∈ cyclicSymmFinset W, ∃ w ∈ cyclicSymmFinset W, u ≠ w ∧
            lam * min (u.toWord.length : ℝ) (w.toWord.length : ℝ) ≤ (lcp u w : ℝ) := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hmin, hcr, hpf, hall⟩
        obtain ⟨u, hu, w, hw, huw, hlcp⟩ := hfail
        rw [cyclicSymmFinset_eq_biUnion_fin, Finset.mem_biUnion] at hu hw
        obtain ⟨i, _, hui⟩ := hu
        obtain ⟨j, _, hwj⟩ := hw
        have hcr_i := hcr W[i.val] (List.getElem_mem i.isLt)
        have hcr_j := hcr W[j.val] (List.getElem_mem j.isLt)
        simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hui hwj
        rcases hui with ⟨d₁, hd₁, rfl | rfl⟩ <;> rcases hwj with ⟨d₂, hd₂, rfl | rfl⟩
        · rcases eq_or_ne i j with rfl | hij
          · have hd_ne : d₁ ≠ d₂ := fun hd ↦ huw (by rw [hd])
            refine Or.inl ⟨W[i.val], List.getElem_mem i.isLt,
              (hasSelfOverlap_iff_lcp hlam0 hcr_i (hne _ (List.getElem_mem i.isLt))).mpr
                  (Or.inl ?_)⟩
            rcases lt_or_gt_of_ne hd_ne with hlt | hgt
            · exact ⟨d₁, d₂, hlt, hd₂, by simpa [hcr_i.length_toWord_cyclicRotate] using hlcp⟩
            · rw [lcp_comm] at hlcp
              exact ⟨d₂, d₁, hgt, hd₁, by simpa [hcr_i.length_toWord_cyclicRotate] using hlcp⟩
          · refine Or.inr ⟨i, j, hij, (hasPairOverlap_iff_lcp hcr_j).mpr
              ⟨d₁, hd₁, d₂, hd₂, Or.inl ?_⟩⟩
            simpa [hcr_i.length_toWord_cyclicRotate, hcr_j.length_toWord_cyclicRotate] using hlcp
        · rcases eq_or_ne i j with rfl | hij
          · refine Or.inl ⟨W[i.val], List.getElem_mem i.isLt,
              (hasSelfOverlap_iff_lcp hlam0 hcr_i (hne _ (List.getElem_mem i.isLt))).mpr
              (Or.inr ⟨d₁, hd₁, d₂, hd₂, ?_⟩)⟩
            simpa [hcr_i.length_toWord_cyclicRotate, toWord_inv] using hlcp
          · refine Or.inr ⟨i, j, hij, (hasPairOverlap_iff_lcp hcr_j).mpr
              ⟨d₁, hd₁, d₂, hd₂, Or.inr ?_⟩⟩
            simpa [hcr_i.length_toWord_cyclicRotate, hcr_j.length_toWord_cyclicRotate,
              toWord_inv] using hlcp
        · rw [lcp_comm] at hlcp
          rcases eq_or_ne j i with rfl | hji
          · refine Or.inl ⟨W[j.val], List.getElem_mem j.isLt,
              (hasSelfOverlap_iff_lcp hlam0 hcr_j (hne _ (List.getElem_mem j.isLt))).mpr
              (Or.inr ⟨d₂, hd₂, d₁, hd₁, ?_⟩)⟩
            simpa [hcr_j.length_toWord_cyclicRotate, toWord_inv, min_comm] using hlcp
          · refine Or.inr ⟨j, i, hji, (hasPairOverlap_iff_lcp hcr_i).mpr
              ⟨d₂, hd₂, d₁, hd₁, Or.inr ?_⟩⟩
            simpa [hcr_i.length_toWord_cyclicRotate, hcr_j.length_toWord_cyclicRotate,
              toWord_inv, min_comm] using hlcp
        · exact overlap_of_inv_inv_lcp hlam0 hcr hne hd₁ hd₂ huw
            (by simpa [hcr_i.length_toWord_cyclicRotate, hcr_j.length_toWord_cyclicRotate,
              toWord_inv] using hlcp)
      · push Not at hpf
        obtain ⟨w, hw, hpow⟩ := hpf
        have hcr_w := hcr w hw
        have hw1 := hne w hw
        obtain ⟨d₁, d₂, hd₁, hd₂, hrot⟩ := exists_distinct_rot_of_properPower hcr_w hw1 hpow
        refine Or.inl ⟨w, hw, (hasSelfOverlap_iff_lcp hlam0 hcr_w hw1).mpr (Or.inl ?_)⟩
        refine ⟨d₁, d₂, hd₁, hd₂, ?_⟩
        rw [hrot, lcp_self, hcr_w.length_toWord_cyclicRotate]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) hlam1
    · exact Or.inr (overlap_of_not_minimal hlam1 hcr hne hmin)
  · rintro (⟨w, hw, hself⟩ | ⟨i, j, hij, hpair⟩) hsc
    · by_cases hmin_pf : IsMinimalRelatorList W ∧ ∀ v ∈ W, ¬ TauCeti.IsProperPower v
      · have hcr_w := hcr w hw
        have hw1 := hne w hw
        rcases (hasSelfOverlap_iff_lcp hlam0 hcr_w hw1).mp hself with
          ⟨d₁, d₂, hd₁, hd₂, hlt⟩ | ⟨d₁, hd₁, d₂, hd₂, hlt⟩
        · have huv : cyclicRotate w d₁ ≠ cyclicRotate w d₂ := by
            intro heq
            have hinj := cyclicRotate_signed_injective hcr_w hw1 (hmin_pf.2 w hw)
            have hd_eq := congrArg (fun p : Fin w.toWord.length × Bool ↦ p.1.val)
              (hinj (a₁ := (⟨d₁, hd₁.trans hd₂⟩, true)) (a₂ := (⟨d₂, hd₂⟩, true)) heq)
            dsimp only at hd_eq
            omega
          have hlcp := (isMetricSmallCancellation_iff_lcp.mp hsc).2.2.2 _
            (mem_cyclicSymmFinset_iff.mpr ⟨w, hw, d₁, hd₁.trans hd₂, Or.inl rfl⟩) _
            (mem_cyclicSymmFinset_iff.mpr ⟨w, hw, d₂, hd₂, Or.inl rfl⟩) huv
          rw [hcr_w.length_toWord_cyclicRotate, hcr_w.length_toWord_cyclicRotate, min_self] at hlcp
          linarith
        · have huv : cyclicRotate w d₁ ≠ (cyclicRotate w d₂)⁻¹ :=
            hcr_w.cyclicRotate_ne_inv_cyclicRotate hw1 d₁ d₂
          have hlcp := (isMetricSmallCancellation_iff_lcp.mp hsc).2.2.2 _
            (mem_cyclicSymmFinset_iff.mpr ⟨w, hw, d₁, hd₁, Or.inl rfl⟩) _
            (mem_cyclicSymmFinset_iff.mpr ⟨w, hw, d₂, hd₂, Or.inr rfl⟩) huv
          rw [hcr_w.length_toWord_cyclicRotate, toWord_inv, invRev_length,
            hcr_w.length_toWord_cyclicRotate, min_self] at hlcp
          linarith
      · rw [isMetricSmallCancellation_def] at hsc
        exact hmin_pf ⟨hsc.1, hsc.2.2.1⟩
    · have hsc_lcp := isMetricSmallCancellation_iff_lcp.mp hsc
      have hdisj := ((isMinimalRelatorList_iff_disjoint hcr).mp hsc_lcp.1).2 i j hij
      have hcr_i := hcr W[i.val] (List.getElem_mem i.isLt)
      have hcr_j := hcr W[j.val] (List.getElem_mem j.isLt)
      rcases (hasPairOverlap_iff_lcp hcr_j).mp hpair with ⟨d₁, hd₁, d₂, hd₂, hlt | hlt⟩
      · have huv : cyclicRotate W[i.val] d₁ ≠ cyclicRotate W[j.val] d₂ := fun heq ↦
          Finset.disjoint_left.mp hdisj
            (mem_cyclicSymmFinset_iff.mpr ⟨_, List.mem_singleton.mpr rfl, d₁, hd₁, Or.inl rfl⟩)
            (heq ▸ mem_cyclicSymmFinset_iff.mpr
              ⟨_, List.mem_singleton.mpr rfl, d₂, hd₂, Or.inl rfl⟩)
        have hlcp := hsc_lcp.2.2.2 _
          (mem_cyclicSymmFinset_iff.mpr ⟨_, List.getElem_mem i.isLt, d₁, hd₁, Or.inl rfl⟩) _
          (mem_cyclicSymmFinset_iff.mpr ⟨_, List.getElem_mem j.isLt, d₂, hd₂, Or.inl rfl⟩) huv
        rw [hcr_i.length_toWord_cyclicRotate, hcr_j.length_toWord_cyclicRotate] at hlcp
        linarith
      · have huv : cyclicRotate W[i.val] d₁ ≠ (cyclicRotate W[j.val] d₂)⁻¹ := fun heq ↦
          Finset.disjoint_left.mp hdisj
            (mem_cyclicSymmFinset_iff.mpr ⟨_, List.mem_singleton.mpr rfl, d₁, hd₁, Or.inl rfl⟩)
            (heq ▸ mem_cyclicSymmFinset_iff.mpr
              ⟨_, List.mem_singleton.mpr rfl, d₂, hd₂, Or.inr rfl⟩)
        have hlcp := hsc_lcp.2.2.2 _
          (mem_cyclicSymmFinset_iff.mpr ⟨_, List.getElem_mem i.isLt, d₁, hd₁, Or.inl rfl⟩) _
          (mem_cyclicSymmFinset_iff.mpr ⟨_, List.getElem_mem j.isLt, d₂, hd₂, Or.inr rfl⟩) huv
        rw [hcr_i.length_toWord_cyclicRotate, toWord_inv, invRev_length,
          hcr_j.length_toWord_cyclicRotate] at hlcp
        linarith

end OverlapDichotomy

section Witnesses

private lemma isCyclicallyReduced_two_letters {a b : Fin 2} (sa sb : Bool) (hab : a ≠ b) :
    IsCyclicallyReduced (mk [(a, sa)] * mk [(b, sb)]).toWord := by
  have hred : IsReduced [(a, sa), (b, sb)] := by
    simp only [IsReduced, List.isChain_cons_cons]
    exact ⟨fun h ↦ False.elim (hab h), List.isChain_singleton _⟩
  have hword : (mk [(a, sa)] * mk [(b, sb)]).toWord = [(a, sa), (b, sb)] := by
    rw [mul_mk, List.singleton_append, toWord_mk, hred.reduce_eq]
  rw [hword, isCyclicallyReduced_iff]
  refine ⟨hred, fun x hx y hy hfst ↦ ?_⟩
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
    Option.mem_some_iff] at hx hy
  subst hx hy
  exact False.elim (hab hfst.symm)

private lemma isCyclicallyReduced_four_alt (a b : Fin 2) (sa sb : Bool) (hab : a ≠ b) :
    IsCyclicallyReduced (mk [(a, sa)] * mk [(b, sb)] * mk [(a, sa)] * mk [(b, sb)]).toWord := by
  have hred : IsReduced [(a, sa), (b, sb), (a, sa), (b, sb)] := by
    simp only [IsReduced, List.isChain_cons_cons]
    refine ⟨fun h ↦ False.elim (hab h), fun h ↦ False.elim (hab h.symm),
      fun h ↦ False.elim (hab h), List.isChain_singleton _⟩
  have hword : (mk [(a, sa)] * mk [(b, sb)] * mk [(a, sa)] * mk [(b, sb)]).toWord =
      [(a, sa), (b, sb), (a, sa), (b, sb)] := by
    rw [mul_mk, mul_mk, mul_mk]
    simp only [List.cons_append, List.nil_append]
    rw [toWord_mk, hred.reduce_eq]
  rw [hword, isCyclicallyReduced_iff]
  refine ⟨hred, fun x hx y hy hfst ↦ ?_⟩
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
    Option.mem_some_iff] at hx hy
  subst hx hy
  exact False.elim (hab hfst.symm)

/-- Minimality separation witness: `[a^4, b a b a, a b a b]` is not minimal whereas its sublist
`[a^4, a b a b]` is minimal. -/
theorem not_isMinimalRelatorList_and_isMinimalRelatorList_benchmark :
    let a : FreeGroup (Fin 2) := of 0
    let b : FreeGroup (Fin 2) := of 1
    ¬ IsMinimalRelatorList [a ^ 4, b * a * b * a, a * b * a * b] ∧
      IsMinimalRelatorList [a ^ 4, a * b * a * b] := by
  dsimp only
  set a : FreeGroup (Fin 2) := of 0
  set b : FreeGroup (Fin 2) := of 1
  have ha_def : a = mk [(0, true)] := rfl
  have hb_def : b = mk [(1, true)] := rfl
  have hrot_eq : b * a * b * a = cyclicRotate (a * b * a * b) 1 := by decide
  have hmem_abab : b * a * b * a ∈ cyclicSymmFinset [a * b * a * b] := by
    rw [hrot_eq, mem_cyclicSymmFinset_iff]
    exact ⟨a * b * a * b, List.mem_singleton.mpr rfl, 1, by decide, Or.inl rfl⟩
  have hcr_abab : IsCyclicallyReduced (a * b * a * b).toWord := by
    simpa [ha_def, hb_def] using isCyclicallyReduced_four_alt 0 1 true true (by decide)
  have hsub_eq : cyclicSymmFinset [a ^ 4, a * b * a * b] =
      cyclicSymmFinset [a ^ 4, b * a * b * a, a * b * a * b] := by
    refine Finset.Subset.antisymm (cyclicSymmFinset_mono (by decide)) ?_
    intro u hu
    rw [mem_cyclicSymmFinset_iff] at hu
    obtain ⟨w, hw, d, hd, h⟩ := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_cyclicSymmFinset_iff.mpr ⟨_, List.mem_cons_self, d, hd, h⟩
    · have hu_in : u ∈ cyclicSymmFinset [b * a * b * a] :=
        mem_cyclicSymmFinset_iff.mpr ⟨_, List.mem_singleton.mpr rfl, d, hd, h⟩
      rw [hcr_abab.cyclicSymmFinset_singleton_eq_of_mem hmem_abab] at hu_in
      exact cyclicSymmFinset_mono (by decide) hu_in
    · exact cyclicSymmFinset_mono (by decide)
        (mem_cyclicSymmFinset_iff.mpr ⟨_, List.mem_singleton.mpr rfl, d, hd, h⟩)
  constructor
  · intro hmin
    have hneq := congrArg (List.length (α := FreeGroup (Fin 2)))
      (hmin [a ^ 4, a * b * a * b] (by decide) hsub_eq)
    simp at hneq
  · have hcr_a4 : IsCyclicallyReduced (a ^ 4).toWord := by
      have hword : (a ^ 4).toWord = List.replicate 4 ((0 : Fin 2), true) := by decide
      rw [hword]
      exact (IsCyclicallyReduced.singleton (x := ((0 : Fin 2), true))).flatten_replicate 4
    rw [isMinimalRelatorList_iff_disjoint]
    · refine ⟨fun w hw ↦ ?_, fun i j hij ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> decide
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · decide
        · decide
        · exact False.elim (hij rfl)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hcr_a4
      · exact hcr_abab

/-- Positive witness: `[of 0 * of 1]` satisfies `IsMetricSmallCancellation (1 / 6)` on
`FreeGroup (Fin 2)`. -/
theorem isMetricSmallCancellation_one_sixth_witness :
    IsMetricSmallCancellation (1 / 6 : ℝ) [of (0 : Fin 2) * of (1 : Fin 2)] := by
  have hcr : IsCyclicallyReduced (of (0 : Fin 2) * of (1 : Fin 2)).toWord := by
    simpa [of] using isCyclicallyReduced_two_letters (a := 0) (b := 1) true true (by decide)
  have hw0 : (of (0 : Fin 2) * of (1 : Fin 2)).toWord =
      [((0 : Fin 2), true), ((1 : Fin 2), true)] := by decide
  have hw_len : (of (0 : Fin 2) * of (1 : Fin 2)).toWord.length = 2 := by rw [hw0]; rfl
  rw [isMetricSmallCancellation_iff_lcp]
  refine ⟨isMinimalRelatorList_singleton_iff.mpr (by decide), ?_, ?_, ?_⟩
  · intro w hw
    rwa [List.mem_singleton.mp hw]
  · intro w hw hpow
    rw [List.mem_singleton.mp hw] at hpow
    let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1
    have hmap : f (of 0 * of 1) = Multiplicative.ofAdd 1 := by simp [f]
    exact False.elim (TauCeti.not_isProperPower_ofAdd_one (hmap ▸ TauCeti.IsProperPower.map f hpow))
  · intro u hu w hw huw
    simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hu hw
    have hlcp0 : lcp u w = 0 := by
      by_contra hne0
      have hge1 : 1 ≤ lcp u w := Nat.pos_of_ne_zero hne0
      have htake : u.toWord.take 1 = w.toWord.take 1 := (le_lcp_iff.mp hge1).2.2
      have hhead : ∀ z, z ∈ cyclicSymmFinset [of (0 : Fin 2) * of (1 : Fin 2)] →
          (z = of 0 * of 1 ∧ z.toWord.take 1 = [((0 : Fin 2), true)]) ∨
          (z = of 1 * of 0 ∧ z.toWord.take 1 = [((1 : Fin 2), true)]) ∨
          (z = (of 0 * of 1)⁻¹ ∧ z.toWord.take 1 = [((1 : Fin 2), false)]) ∨
          (z = (of 1 * of 0)⁻¹ ∧ z.toWord.take 1 = [((0 : Fin 2), false)]) := by
        intro z hz
        simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hz
        rcases hz with ⟨d, hd, rfl | rfl⟩
        · have hd2 : d = 0 ∨ d = 1 := by omega
          rcases hd2 with rfl | rfl
          · left; exact ⟨by simp, by rw [cyclicRotate_zero, hw0]; rfl⟩
          · right; left; exact ⟨by decide, by
              rw [hcr.toWord_cyclicRotate, hw0]; rfl⟩
        · have hd2 : d = 0 ∨ d = 1 := by omega
          rcases hd2 with rfl | rfl
          · right; right; left; exact ⟨by simp, by
              rw [toWord_inv, cyclicRotate_zero, hw0]; rfl⟩
          · right; right; right; exact ⟨by decide, by
              rw [toWord_inv, hcr.toWord_cyclicRotate, hw0]; rfl⟩
      have hu_mem : u ∈ cyclicSymmFinset [of (0 : Fin 2) * of (1 : Fin 2)] := by
        simpa [mem_cyclicSymmFinset_iff] using hu
      have hw_mem : w ∈ cyclicSymmFinset [of (0 : Fin 2) * of (1 : Fin 2)] := by
        simpa [mem_cyclicSymmFinset_iff] using hw
      rcases hhead u hu_mem with ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ <;>
        rcases hhead w hw_mem with ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ <;>
        first | exact huw rfl | (rw [hu1, hw1] at htake; cases htake)
    have hu_pos : 0 < u.toWord.length := by
      rcases hu with ⟨d, hd, rfl | rfl⟩ <;>
        simp [hcr.length_toWord_cyclicRotate]
    have hw_pos : 0 < w.toWord.length := by
      rcases hw with ⟨d, hd, rfl | rfl⟩ <;>
        simp [hcr.length_toWord_cyclicRotate]
    rw [hlcp0, Nat.cast_zero]
    exact mul_pos (by norm_num)
      (lt_min (Nat.cast_pos.mpr hu_pos) (Nat.cast_pos.mpr hw_pos))

/-- Negative witness: `[of 0 * of 1, of 0 * (of 1)⁻¹]` consists of minimal, nontrivial,
cyclically reduced, power-free words on `FreeGroup (Fin 2)` yet fails
`IsMetricSmallCancellation (1 / 6)`. -/
theorem not_isMetricSmallCancellation_one_sixth_witness :
    let W : List (FreeGroup (Fin 2)) := [of 0 * of 1, of 0 * (of 1)⁻¹]
    IsMinimalRelatorList W ∧
      (∀ w ∈ W, IsCyclicallyReduced w.toWord) ∧
      (∀ w ∈ W, ¬ TauCeti.IsProperPower w) ∧
      ¬ IsMetricSmallCancellation (1 / 6 : ℝ) W := by
  dsimp only
  set w₁ : FreeGroup (Fin 2) := of 0 * of 1
  set w₂ : FreeGroup (Fin 2) := of 0 * (of 1)⁻¹
  have hcr₁ : IsCyclicallyReduced w₁.toWord := by
    simpa [w₁, of] using isCyclicallyReduced_two_letters (a := 0) (b := 1) true true (by decide)
  have hcr₂ : IsCyclicallyReduced w₂.toWord := by
    have heq : (of (1 : Fin 2))⁻¹ = mk [((1 : Fin 2), false)] := by simp [of, inv_mk, invRev]
    rw [show w₂ = mk [((0 : Fin 2), true)] * mk [((1 : Fin 2), false)] by
      rw [show w₂ = of 0 * (of 1)⁻¹ from rfl, of, heq]]
    exact isCyclicallyReduced_two_letters (a := 0) (b := 1) true false (by decide)
  have hcr : ∀ w ∈ [w₁, w₂], IsCyclicallyReduced w.toWord := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  have hmin : IsMinimalRelatorList [w₁, w₂] := by
    rw [isMinimalRelatorList_iff_disjoint hcr]
    refine ⟨fun w hw ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide
    · fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · decide
      · decide
      · exact False.elim (hij rfl)
  have hpf : ∀ w ∈ [w₁, w₂], ¬ TauCeti.IsProperPower w := by
    let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1
    intro w hw hpow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have hm : f w₁ = Multiplicative.ofAdd 1 := by simp [f, w₁]
      exact False.elim (TauCeti.not_isProperPower_ofAdd_one (hm ▸ TauCeti.IsProperPower.map f hpow))
    · have hm : f w₂ = Multiplicative.ofAdd 1 := by simp [f, w₂]
      exact False.elim (TauCeti.not_isProperPower_ofAdd_one (hm ▸ TauCeti.IsProperPower.map f hpow))
  refine ⟨hmin, hcr, hpf, fun hsc ↦ ?_⟩
  rw [isMetricSmallCancellation_iff_lcp] at hsc
  have hw₁_mem : w₁ ∈ cyclicSymmFinset [w₁, w₂] :=
    mem_cyclicSymmFinset_iff.mpr ⟨w₁, List.mem_cons_self, 0, by decide,
      Or.inl (cyclicRotate_zero _).symm⟩
  have hw₂_mem : w₂ ∈ cyclicSymmFinset [w₁, w₂] :=
    mem_cyclicSymmFinset_iff.mpr ⟨w₂, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
      0, by decide, Or.inl (cyclicRotate_zero _).symm⟩
  have hlt := hsc.2.2.2 w₁ hw₁_mem w₂ hw₂_mem (by decide)
  have hlcp1 : 1 ≤ lcp w₁ w₂ := by
    rw [le_lcp_iff]
    have hw₁_word : w₁.toWord = [((0 : Fin 2), true), ((1 : Fin 2), true)] := by decide
    have hw₂_word : w₂.toWord = [((0 : Fin 2), true), ((1 : Fin 2), false)] := by decide
    simp [hw₁_word, hw₂_word]
  have hlcp1R : (1 : ℝ) ≤ (lcp w₁ w₂ : ℝ) := by exact_mod_cast hlcp1
  have hl1 : w₁.toWord.length = 2 := by decide
  have hl2 : w₂.toWord.length = 2 := by decide
  rw [hl1, hl2] at hlt
  simp only [Nat.cast_ofNat, min_self] at hlt
  linarith

end Witnesses

end FreeGroup
