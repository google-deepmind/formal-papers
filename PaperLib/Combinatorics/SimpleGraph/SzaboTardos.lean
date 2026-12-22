module

public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import PaperLib.Combinatorics.SimpleGraph.IndependentTransversal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Szabó–Tardos Sharpness Construction for Independent Transversals

This module formalizes Construction 3.3 of Szabó and Tardos (2006), proving tightness of Haxell's
`2Δ` independent transversal bound under standard Lean axioms:

1. **Disjoint copies of complete bipartite graphs**
   (`SimpleGraph.disjointCopiesCompleteBipartite`): the `m`-regular bipartite graph on `k`
   disjoint copies of `K_{m, m}`.
2. **Szabó–Tardos vertex partition** (`SimpleGraph.szaboTardosPartition`): an inductive partition
   of `2 * m - 1` disjoint copies of `K_{m, m}` into `2 * m` parts of size `2 * m - 1` admitting
   no independent transversal for `m ≥ 1`.
3. **Sharpness theorem** (`SimpleGraph.exists_regular_not_hasIndepTransversal_two_mul_sub_one`):
   for every `D ≥ 1`, there exists a finite `D`-regular vertex-partitioned graph with every
   part of size `2 * D - 1` and no independent transversal.

## Main declarations

- `SimpleGraph.disjointCopiesCompleteBipartite`,
  `SimpleGraph.disjointCopiesCompleteBipartite_def`,
  `SimpleGraph.disjointCopiesCompleteBipartite_adj`,
  `SimpleGraph.instDecidableRelAdjDisjointCopiesCompleteBipartite`,
  `SimpleGraph.disjointCopiesCompleteBipartite_degree`,
  `SimpleGraph.disjointCopiesCompleteBipartite_isRegularOfDegree`,
  `SimpleGraph.disjointCopiesCompleteBipartite_isBipartiteWith`
- `SimpleGraph.szaboTardosPartition`, `SimpleGraph.isPartitionMap_szaboTardosPartition`,
  `SimpleGraph.ncard_szaboTardosPartition`, `SimpleGraph.not_hasIndepTransversal_szaboTardos`
- `SimpleGraph.exists_regular_not_hasIndepTransversal_two_mul_sub_one`

## References

* Stijn Cambie, Penny Haxell, Ross J. Kang, Ronen Wdowinski, *A precise condition for
  independent transversals in bipartite covers*, arXiv:2308.14778 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section SzaboTardos

/-- Disjoint union of `k` copies of the complete bipartite graph `K_{m, m}`. -/
def disjointCopiesCompleteBipartite (k m : ℕ) :
    SimpleGraph (Fin k × (Fin m ⊕ Fin m)) :=
  SimpleGraph.mk (fun u v ↦ u.1 = v.1 ∧ u.2.isLeft ≠ v.2.isLeft)
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `SimpleGraph.disjointCopiesCompleteBipartite`. -/
lemma disjointCopiesCompleteBipartite_def (k m : ℕ) :
    disjointCopiesCompleteBipartite k m =
      SimpleGraph.mk
        (fun u v : Fin k × (Fin m ⊕ Fin m) ↦ u.1 = v.1 ∧ u.2.isLeft ≠ v.2.isLeft)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩ := by
  unfold disjointCopiesCompleteBipartite
  rfl

/-- Adjacency characterization for `SimpleGraph.disjointCopiesCompleteBipartite`. -/
@[simp, grind =]
theorem disjointCopiesCompleteBipartite_adj {k m : ℕ}
    {u v : Fin k × (Fin m ⊕ Fin m)} :
    (disjointCopiesCompleteBipartite k m).Adj u v ↔
      u.1 = v.1 ∧ u.2.isLeft ≠ v.2.isLeft := by
  unfold disjointCopiesCompleteBipartite
  rfl

/-- Decidable adjacency instance for `SimpleGraph.disjointCopiesCompleteBipartite`. -/
instance instDecidableRelAdjDisjointCopiesCompleteBipartite (k m : ℕ) :
    DecidableRel (disjointCopiesCompleteBipartite k m).Adj :=
  fun u v ↦ decidable_of_iff (u.1 = v.1 ∧ u.2.isLeft ≠ v.2.isLeft)
    disjointCopiesCompleteBipartite_adj.symm

/-- Every vertex of `disjointCopiesCompleteBipartite k m` has degree `m`. -/
theorem disjointCopiesCompleteBipartite_degree (k m : ℕ)
    (x : Fin k × (Fin m ⊕ Fin m)) :
    (disjointCopiesCompleteBipartite k m).degree x = m := by
  rcases x with ⟨c, i | j⟩
  · have hnf : (disjointCopiesCompleteBipartite k m).neighborFinset (c, Sum.inl i) =
        Finset.univ.image fun r : Fin m ↦ (c, Sum.inr r) := by
      ext ⟨c', s⟩
      rw [mem_neighborFinset, disjointCopiesCompleteBipartite_adj, Finset.mem_image]
      rcases s with l | r
      · simp
      · constructor
        · rintro ⟨hc, _⟩
          exact ⟨r, Finset.mem_univ _, Prod.ext hc rfl⟩
        · rintro ⟨r', _, h⟩
          cases h
          exact ⟨rfl, by simp⟩
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  · have hnf : (disjointCopiesCompleteBipartite k m).neighborFinset (c, Sum.inr j) =
        Finset.univ.image fun l : Fin m ↦ (c, Sum.inl l) := by
      ext ⟨c', s⟩
      rw [mem_neighborFinset, disjointCopiesCompleteBipartite_adj, Finset.mem_image]
      rcases s with l | r
      · constructor
        · rintro ⟨hc, _⟩
          exact ⟨l, Finset.mem_univ _, Prod.ext hc rfl⟩
        · rintro ⟨l', _, h⟩
          cases h
          exact ⟨rfl, by simp⟩
      · simp
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]

/-- `disjointCopiesCompleteBipartite k m` is `m`-regular. -/
theorem disjointCopiesCompleteBipartite_isRegularOfDegree (k m : ℕ) :
    (disjointCopiesCompleteBipartite k m).IsRegularOfDegree m :=
  disjointCopiesCompleteBipartite_degree k m

/-- `disjointCopiesCompleteBipartite k m` is bipartite with left/right sides. -/
theorem disjointCopiesCompleteBipartite_isBipartiteWith (k m : ℕ) :
    (disjointCopiesCompleteBipartite k m).IsBipartiteWith
      {u | u.2.isLeft = true} {u | u.2.isRight = true} := by
  refine ⟨Set.disjoint_left.mpr fun u h1 h2 ↦ ?_, fun u v hadj ↦ ?_⟩
  · cases hu : u.2 <;> simp_all
  · rw [disjointCopiesCompleteBipartite_adj] at hadj
    rcases u with ⟨_, i | j⟩ <;> rcases v with ⟨_, i' | j'⟩ <;> simp_all

private def copySumEquiv (k₁ k₂ m : ℕ) :
    (Fin k₁ × (Fin m ⊕ Fin m)) ⊕ (Fin k₂ × (Fin m ⊕ Fin m)) ≃
      Fin (k₁ + k₂) × (Fin m ⊕ Fin m) where
  toFun
    | .inl (c, x) => (finSumFinEquiv (.inl c), x)
    | .inr (c, x) => (finSumFinEquiv (.inr c), x)
  invFun p := match finSumFinEquiv.symm p.1 with
    | .inl c => .inl (c, p.2)
    | .inr c => .inr (c, p.2)
  left_inv
    | .inl _ => by simp
    | .inr _ => by simp
  right_inv p := by
    dsimp only
    rcases h : finSumFinEquiv.symm p.1 with c | c
    · have hc : finSumFinEquiv (.inl c) = p.1 := by
        rw [← h]
        exact finSumFinEquiv.apply_symm_apply _
      exact Prod.ext hc rfl
    · have hc : finSumFinEquiv (.inr c) = p.1 := by
        rw [← h]
        exact finSumFinEquiv.apply_symm_apply _
      exact Prod.ext hc rfl

private def copySumIso (k₁ k₂ m : ℕ) :
    disjointCopiesCompleteBipartite k₁ m ⊕g disjointCopiesCompleteBipartite k₂ m ≃g
      disjointCopiesCompleteBipartite (k₁ + k₂) m where
  toEquiv := copySumEquiv k₁ k₂ m
  map_rel_iff' := by
    rintro (⟨c₁, x₁⟩ | ⟨c₁, x₁⟩) (⟨c₂, x₂⟩ | ⟨c₂, x₂⟩)
    · simp [copySumEquiv]
    · simp only [Equiv.coe_fn_mk, copySumEquiv, disjointCopiesCompleteBipartite_adj,
        ne_eq, sum_adj, iff_false, not_and, Decidable.not_not]
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    · simp only [Equiv.coe_fn_mk, copySumEquiv, disjointCopiesCompleteBipartite_adj,
        ne_eq, sum_adj, iff_false, not_and, Decidable.not_not]
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    · simp [copySumEquiv]

private def stepPartEquiv (n : ℕ) :
    Fin (n + 2) ⊕ {j : Fin 2 // j ≠ 1} ≃ Fin (n + 3) where
  toFun
    | .inl i => Fin.castSucc i
    | .inr _ => Fin.last (n + 2)
  invFun k := if h : k.val < n + 2 then .inl ⟨k.val, h⟩ else .inr ⟨0, by decide⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr ⟨j, hj⟩ => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp
  right_inv k := by
    by_cases hk : k.val < n + 2
    · simp [hk]
    · have hk_eq : k = Fin.last (n + 2) := by
        ext
        rw [Fin.val_last]
        omega
      simp [hk_eq]

private def stepPhi (m n : ℕ) : Fin 1 × (Fin m ⊕ Fin m) → Fin (n + 2)
  | (_, .inr j) => if j.val < m - (n + 1) then ⟨n, by omega⟩ else ⟨n + 1, by omega⟩
  | (_, .inl _) => ⟨n + 1, by omega⟩

private def szaboChainBase (m : ℕ) (i : Fin 2) : Set (Fin 1 × (Fin m ⊕ Fin m)) :=
  if i = 0 then {p | p.2.isLeft = true} else {p | p.2.isRight = true}

private def szaboChain (m : ℕ) :
    (n : ℕ) → Fin (n + 2) → Set (Fin (n + 1) × (Fin m ⊕ Fin m))
  | 0 => szaboChainBase m
  | n + 1 => fun k ↦
      (copySumEquiv (n + 1) 1 m) ''
        distributePartMap (szaboChain m n) (szaboChainBase m) 1 (stepPhi m n)
          ((stepPartEquiv n).symm k)

private lemma szaboChain_zero (m : ℕ) : szaboChain m 0 = szaboChainBase m :=
  rfl

private lemma szaboChain_succ (m n : ℕ) (k : Fin (n + 3)) :
    szaboChain m (n + 1) k =
      (copySumEquiv (n + 1) 1 m) ''
        distributePartMap (szaboChain m n) (szaboChainBase m) 1 (stepPhi m n)
          ((stepPartEquiv n).symm k) :=
  rfl

private lemma szaboChainBase_isPartitionMap (m : ℕ) (hm : 1 ≤ m) :
    IsPartitionMap (szaboChainBase m) := by
  refine (isPartitionMap_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro ⟨_, l | r⟩ hpi hpj <;>
      fin_cases i <;> fin_cases j <;> simp_all [szaboChainBase]
  · intro i
    fin_cases i
    · exact ⟨(0, Sum.inl ⟨0, hm⟩), by simp [szaboChainBase]⟩
    · exact ⟨(0, Sum.inr ⟨0, hm⟩), by simp [szaboChainBase]⟩
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases hp : p.2 with
    | inl l => exact ⟨0, by simp [szaboChainBase, hp]⟩
    | inr r => exact ⟨1, by simp [szaboChainBase, hp]⟩

private lemma szaboChain_isPartitionMap (m n : ℕ) (hm : 1 ≤ m) :
    IsPartitionMap (szaboChain m n) := by
  have h0 := szaboChainBase_isPartitionMap m hm
  induction n with
  | zero => rw [szaboChain_zero]; exact h0
  | succ n ih =>
    have himg := (isPartitionMap_distributePartMap ih h0 1 (stepPhi m n)).image_equiv
      (copySumEquiv (n + 1) 1 m)
    refine (isPartitionMap_iff _).mpr ⟨fun i j hij ↦ ?_, fun k ↦ ?_, ?_⟩
    · simp only [szaboChain_succ]
      exact himg.pairwiseDisjoint ((stepPartEquiv n).symm.injective.ne hij)
    · simp only [szaboChain_succ]
      exact himg.nonempty _
    · ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hp : p ∈ ⋃ k, copySumEquiv (n + 1) 1 m ''
          distributePartMap (szaboChain m n) (szaboChainBase m) 1 (stepPhi m n) k := by
        rw [himg.iUnion_eq_univ]
        trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
      refine ⟨stepPartEquiv n k, ?_⟩
      rw [szaboChain_succ, Equiv.symm_apply_apply]
      exact hk

private lemma szaboChainBase_not_hasIndepTransversal (m : ℕ) :
    ¬ (disjointCopiesCompleteBipartite 1 m).HasIndepTransversal (szaboChainBase m) := by
  intro h
  obtain ⟨I, hI⟩ := hasIndepTransversal_iff.mp h
  obtain ⟨hIndep, _, huniq⟩ := isIndepTransversal_iff.mp hI
  obtain ⟨x, ⟨hxI, hxL⟩, _⟩ := huniq 0
  obtain ⟨y, ⟨hyI, hyL⟩, _⟩ := huniq 1
  simp only [szaboChainBase, ite_true, Fin.isValue, Set.mem_ofPred_eq] at hxL hyL
  have hadj : (disjointCopiesCompleteBipartite 1 m).Adj x y := by
    rw [disjointCopiesCompleteBipartite_adj]
    refine ⟨Subsingleton.elim x.1 y.1, ?_⟩
    cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp_all
  exact hIndep hxI hyI hadj.ne hadj

private lemma szaboChain_not_hasIndepTransversal (m n : ℕ) (hm : 1 ≤ m) :
    ¬ (disjointCopiesCompleteBipartite (n + 1) m).HasIndepTransversal (szaboChain m n) := by
  have h0 := szaboChainBase_not_hasIndepTransversal m
  induction n with
  | zero => rw [szaboChain_zero]; exact h0
  | succ n ih =>
    have hsum := sum_not_hasIndepTransversal_of_distributePartMap
      (szaboChain_isPartitionMap m n hm) (szaboChainBase_isPartitionMap m hm)
      ih h0 1 (stepPhi m n)
    intro h
    apply hsum
    have hcomp : (disjointCopiesCompleteBipartite (n + 2) m).HasIndepTransversal
        (fun k ↦ (copySumEquiv (n + 1) 1 m) ''
          distributePartMap (szaboChain m n) (szaboChainBase m) 1 (stepPhi m n) k) := by
      have h1 := (hasIndepTransversal_comp_equiv_iff (stepPartEquiv n)).mpr h
      have heq : szaboChain m (n + 1) ∘ stepPartEquiv n =
          fun k ↦ (copySumEquiv (n + 1) 1 m) ''
            distributePartMap (szaboChain m n) (szaboChainBase m) 1 (stepPhi m n) k := by
        funext k
        simp [szaboChain_succ]
      exact heq ▸ h1
    exact ((copySumIso (n + 1) 1 m).hasIndepTransversal_iff _).mpr hcomp

private lemma szaboChain_last_iff (m n : ℕ) (p : Fin (n + 2) × (Fin m ⊕ Fin m)) :
    p ∈ szaboChain m (n + 1) (Fin.last (n + 2)) ↔
      p.1 = Fin.last (n + 1) ∧ p.2.isLeft = true := by
  have hsymm : (stepPartEquiv n).symm (Fin.last (n + 2)) = Sum.inr ⟨0, by decide⟩ := by
    simp [stepPartEquiv]
  simp only [szaboChain_succ, hsymm, Set.mem_image, mem_distributePartMap_inr]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨Fin.ext (by simp [copySumEquiv, finSumFinEquiv]), ?_⟩
    simpa [szaboChainBase, copySumEquiv] using hr
  · rintro ⟨hp1, hp2⟩
    refine ⟨Sum.inr (0, p.2), ⟨(0, p.2), by simpa [szaboChainBase] using hp2, rfl⟩, ?_⟩
    refine Prod.ext (Fin.ext ?_) rfl
    simp [copySumEquiv, hp1]

private lemma card_fin_filter_lt (m a : ℕ) (ha : a ≤ m) :
    (Finset.univ.filter fun r : Fin m ↦ r.val < a).card = a := by
  have hmap : (Finset.univ.filter fun r : Fin m ↦ r.val < a) =
      Finset.univ.map ⟨fun i : Fin a ↦ ⟨i.val, lt_of_lt_of_le i.isLt ha⟩,
        fun i j h ↦ by simpa [Fin.ext_iff] using h⟩ := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨r, h⟩, rfl⟩, fun ⟨⟨i, hi⟩, h⟩ ↦ by cases h; exact hi⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_filter_not_lt (m a : ℕ) (ha : a ≤ m) :
    (Finset.univ.filter fun r : Fin m ↦ ¬ r.val < a).card = m - a := by
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun r : Fin m ↦ r.val < a)
  rw [Finset.card_univ, Fintype.card_fin, card_fin_filter_lt m a ha] at hcompl
  omega

private lemma szaboChainBase_ncard (m : ℕ) (i : Fin 2) :
    (szaboChainBase m i).ncard = m := by
  by_cases hi0 : i = 0
  · subst hi0
    have heq : szaboChainBase m 0 =
        Set.range (fun l : Fin m ↦ ((0 : Fin 1), Sum.inl l)) := by
      ext ⟨c, s⟩
      have hc : c = 0 := Fin.ext (by omega)
      subst hc
      cases s <;> simp [szaboChainBase]
    rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ by simpa using h), Nat.card_fin]
  · have hi1 : i = 1 := by
      have hne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      ext
      simp only [Fin.val_one]
      omega
    subst hi1
    have heq : szaboChainBase m 1 =
        Set.range (fun r : Fin m ↦ ((0 : Fin 1), Sum.inr r)) := by
      ext ⟨c, s⟩
      have hc : c = 0 := Fin.ext (by omega)
      subst hc
      cases s <;> simp [szaboChainBase]
    rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ by simpa using h), Nat.card_fin]

private lemma szaboChain_ncard (m n : ℕ) (hn : n + 1 ≤ m) (i : Fin (n + 2)) :
    (szaboChain m n i).ncard =
      if i.val < n then 2 * m - 1 else if i.val = n then m + n else m := by
  induction n with
  | zero =>
    rw [szaboChain_zero, szaboChainBase_ncard]
    split_ifs <;> omega
  | succ n ih =>
    have ih' := ih (by omega)
    have heq_img : szaboChain m (n + 1) i =
        (copySumEquiv (n + 1) 1 m) ''
          distributePartMap (szaboChain m n) (szaboChainBase m) 1 (stepPhi m n)
            ((stepPartEquiv n).symm i) :=
      szaboChain_succ m n i
    rw [heq_img, Set.ncard_image_of_injective _ (copySumEquiv (n + 1) 1 m).injective]
    by_cases hi : i.val < n + 2
    · have hsymm : (stepPartEquiv n).symm i = Sum.inl ⟨i.val, hi⟩ := by
        simp [stepPartEquiv, hi]
      rw [hsymm, ncard_distributePartMap_inl]
      have hcard_old := ih' ⟨i.val, hi⟩
      dsimp only at hcard_old
      let S_phi := szaboChainBase m 1 ∩ stepPhi m n ⁻¹' {⟨i.val, hi⟩}
      by_cases hi_lt_n : i.val < n
      · have hS_empty : S_phi = ∅ := by
          ext ⟨c, s⟩
          simp only [S_phi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hphi
          cases s with
          | inl l =>
            have hv := congrArg Fin.val hphi
            dsimp [stepPhi] at hv
            omega
          | inr r =>
            dsimp [stepPhi] at hphi
            split_ifs at hphi <;>
              { have hv := congrArg Fin.val hphi; dsimp at hv; omega }
        have hS_card :
            (szaboChainBase m 1 ∩ stepPhi m n ⁻¹' {⟨i.val, hi⟩}).ncard = 0 := by
          change S_phi.ncard = 0
          rw [hS_empty, Set.ncard_empty]
        have hcard_val : (szaboChain m n ⟨i.val, hi⟩).ncard = 2 * m - 1 := by
          rw [hcard_old]
          split_ifs; omega
        rw [hcard_val, hS_card, Nat.add_zero]
        split_ifs <;> omega
      · by_cases hi_eq_n : i.val = n
        · have hS_eq : S_phi = (fun r : Fin m ↦ ((0 : Fin 1), Sum.inr r)) ''
              ↑(Finset.univ.filter fun r : Fin m ↦ r.val < m - (n + 1)) := by
            ext ⟨c, s⟩
            simp only [S_phi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hs0, hphi⟩
              cases s with
              | inl l => simp [szaboChainBase] at hs0
              | inr r =>
                dsimp [stepPhi] at hphi
                split_ifs at hphi with hr
                · exact ⟨r, hr, Prod.ext (Fin.ext (by omega)) rfl⟩
                · have hv := congrArg Fin.val hphi
                  dsimp at hv
                  omega
            · rintro ⟨r, hr, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨by simp [szaboChainBase], ?_⟩
              dsimp [stepPhi]
              split_ifs; exact Fin.ext (by dsimp; omega)
          have hS_card :
              (szaboChainBase m 1 ∩ stepPhi m n ⁻¹' {⟨i.val, hi⟩}).ncard = m - (n + 1) := by
            change S_phi.ncard = m - (n + 1)
            rw [hS_eq, Set.ncard_image_of_injective _ (fun _ _ h ↦ by simpa using h),
              Set.ncard_coe_finset, card_fin_filter_lt m (m - (n + 1)) (by omega)]
          have hcard_val : (szaboChain m n ⟨i.val, hi⟩).ncard = m + n := by
            rw [hcard_old]
            split_ifs; omega
          rw [hcard_val, hS_card]
          split_ifs <;> omega
        · have hi_eq_n1 : i.val = n + 1 := by omega
          have hS_eq : S_phi = (fun r : Fin m ↦ ((0 : Fin 1), Sum.inr r)) ''
              ↑(Finset.univ.filter fun r : Fin m ↦ ¬ r.val < m - (n + 1)) := by
            ext ⟨c, s⟩
            simp only [S_phi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hs0, hphi⟩
              cases s with
              | inl l => simp [szaboChainBase] at hs0
              | inr r =>
                dsimp [stepPhi] at hphi
                split_ifs at hphi with hr
                · have hv := congrArg Fin.val hphi
                  dsimp at hv
                  omega
                · exact ⟨r, hr, Prod.ext (Fin.ext (by omega)) rfl⟩
            · rintro ⟨r, hr, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨by simp [szaboChainBase], ?_⟩
              dsimp [stepPhi]
              split_ifs; exact Fin.ext (by dsimp; omega)
          have hS_card :
              (szaboChainBase m 1 ∩ stepPhi m n ⁻¹' {⟨i.val, hi⟩}).ncard = n + 1 := by
            change S_phi.ncard = n + 1
            rw [hS_eq, Set.ncard_image_of_injective _ (fun _ _ h ↦ by simpa using h),
              Set.ncard_coe_finset, card_fin_filter_not_lt m (m - (n + 1)) (by omega)]
            omega
          have hcard_val : (szaboChain m n ⟨i.val, hi⟩).ncard = m := by
            rw [hcard_old]
            split_ifs; omega
          rw [hcard_val, hS_card]
          split_ifs <;> omega
    · have hi_last : i = Fin.last (n + 2) := by
        ext
        rw [Fin.val_last]
        omega
      have hsymm : (stepPartEquiv n).symm i = Sum.inr ⟨0, by decide⟩ := by
        rw [hi_last]
        simp [stepPartEquiv]
      rw [hsymm, ncard_distributePartMap_inr, szaboChainBase_ncard]
      split_ifs <;> omega

private def joinPartEquiv (n : ℕ) :
    Fin (n + 2) ⊕ {j : Fin (n + 3) // j ≠ Fin.last (n + 2)} ≃ Fin (2 * (n + 2)) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨(n + 2) + j.val.val, by
        have : j.val.val ≠ n + 2 := fun h ↦ j.property (Fin.ext h)
        omega⟩
  invFun k := if h : k.val < n + 2 then .inl ⟨k.val, h⟩ else
      .inr ⟨⟨k.val - (n + 2), by omega⟩, fun heq ↦ by
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr ⟨j, hj⟩ => by
      have : j.val ≠ n + 2 := fun h ↦ hj (Fin.ext h)
      have hnot : ¬ (n + 2) + j.val < n + 2 := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : k.val < n + 2
    · simp [hk]
    · simp only [hk, dite_false]
      ext
      dsimp
      omega

private def joinPhi (n : ℕ) : Fin (n + 2) × (Fin (n + 2) ⊕ Fin (n + 2)) → Fin (n + 2)
  | (_, .inl j) => if j.val = 0 then ⟨n, by omega⟩ else ⟨n + 1, by omega⟩
  | (_, .inr _) => ⟨n + 1, by omega⟩

/-- Szabó–Tardos Construction 3.3 vertex partition of `2 * m - 1` disjoint copies of `K_{m, m}`
into `2 * m` parts of size `2 * m - 1`. -/
def szaboTardosPartition :
    (m : ℕ) → Fin (2 * m) → Set (Fin (2 * m - 1) × (Fin m ⊕ Fin m))
  | 0 => fun i ↦ Fin.elim0 i
  | 1 => szaboChain 1 0
  | n + 2 => fun k ↦
      (copySumEquiv (n + 1) (n + 2) (n + 2) |>.trans
        (Equiv.prodCongr (finCongr (by omega : (n + 1) + (n + 2) = 2 * (n + 2) - 1))
          (Equiv.refl _))) ''
        distributePartMap (szaboChain (n + 2) n) (szaboChain (n + 2) (n + 1))
          (Fin.last (n + 2)) (joinPhi n) ((joinPartEquiv n).symm k)

private lemma szaboTardosPartition_one : szaboTardosPartition 1 = szaboChain 1 0 := rfl

private lemma szaboTardosPartition_succ_succ (n : ℕ) (k : Fin (2 * (n + 2))) :
    szaboTardosPartition (n + 2) k =
      (copySumEquiv (n + 1) (n + 2) (n + 2) |>.trans
        (Equiv.prodCongr (finCongr (by omega : (n + 1) + (n + 2) = 2 * (n + 2) - 1))
          (Equiv.refl _))) ''
        distributePartMap (szaboChain (n + 2) n) (szaboChain (n + 2) (n + 1))
          (Fin.last (n + 2)) (joinPhi n) ((joinPartEquiv n).symm k) :=
  rfl

/-- `SimpleGraph.szaboTardosPartition` is a partition map for all `m ≥ 1`. -/
theorem isPartitionMap_szaboTardosPartition {m : ℕ} (hm : 1 ≤ m) :
    IsPartitionMap (szaboTardosPartition m) := by
  rcases m with _ | _ | n
  · omega
  · rw [szaboTardosPartition_one]
    exact szaboChain_isPartitionMap 1 0 le_rfl
  · let eV := (copySumEquiv (n + 1) (n + 2) (n + 2)).trans
      (Equiv.prodCongr (finCongr (by omega : (n + 1) + (n + 2) = 2 * (n + 2) - 1))
        (Equiv.refl _))
    have hdist := isPartitionMap_distributePartMap
      (szaboChain_isPartitionMap (n + 2) n (by omega))
      (szaboChain_isPartitionMap (n + 2) (n + 1) (by omega)) (Fin.last (n + 2)) (joinPhi n)
    have himg := hdist.image_equiv eV
    refine (isPartitionMap_iff _).mpr ⟨fun i j hij ↦ ?_, fun k ↦ ?_, ?_⟩
    · simp only [szaboTardosPartition_succ_succ]
      exact himg.pairwiseDisjoint ((joinPartEquiv n).symm.injective.ne hij)
    · simp only [szaboTardosPartition_succ_succ]
      exact himg.nonempty _
    · ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hp : p ∈ ⋃ k, eV '' distributePartMap (szaboChain (n + 2) n)
          (szaboChain (n + 2) (n + 1)) (Fin.last (n + 2)) (joinPhi n) k := by
        rw [himg.iUnion_eq_univ]
        trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
      refine ⟨joinPartEquiv n k, ?_⟩
      rw [szaboTardosPartition_succ_succ, Equiv.symm_apply_apply]
      exact hk

/-- Every part of `SimpleGraph.szaboTardosPartition m` has cardinality `2 * m - 1` for `m ≥ 1`. -/
theorem ncard_szaboTardosPartition {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (szaboTardosPartition m i).ncard = 2 * m - 1 := by
  rcases m with _ | _ | n
  · omega
  · have h := szaboChain_ncard 1 0 le_rfl i
    rw [szaboTardosPartition_one]
    fin_cases i <;> simpa using h
  · let eV := (copySumEquiv (n + 1) (n + 2) (n + 2)).trans
      (Equiv.prodCongr (finCongr (by omega : (n + 1) + (n + 2) = 2 * (n + 2) - 1))
        (Equiv.refl _))
    have heq_img : szaboTardosPartition (n + 2) i =
        eV '' distributePartMap (szaboChain (n + 2) n) (szaboChain (n + 2) (n + 1))
          (Fin.last (n + 2)) (joinPhi n) ((joinPartEquiv n).symm i) :=
      szaboTardosPartition_succ_succ n i
    rw [heq_img, Set.ncard_image_of_injective _ eV.injective]
    by_cases hi : i.val < n + 2
    · have hsymm : (joinPartEquiv n).symm i = Sum.inl ⟨i.val, hi⟩ := by
        simp [joinPartEquiv, hi]
      rw [hsymm, ncard_distributePartMap_inl]
      have hcard_old := szaboChain_ncard (n + 2) n (by omega) ⟨i.val, hi⟩
      dsimp only at hcard_old
      let S_phi := szaboChain (n + 2) (n + 1) (Fin.last (n + 2)) ∩ joinPhi n ⁻¹' {⟨i.val, hi⟩}
      by_cases hi_lt_n : i.val < n
      · have hS_empty : S_phi = ∅ := by
          ext ⟨c, s⟩
          simp only [S_phi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hphi
          cases s with
          | inl l =>
            dsimp [joinPhi] at hphi
            split_ifs at hphi <;>
              { have hv := congrArg Fin.val hphi; dsimp at hv; omega }
          | inr r =>
            have hv := congrArg Fin.val hphi
            dsimp [joinPhi] at hv
            omega
        have hS_card : S_phi.ncard = 0 := by rw [hS_empty, Set.ncard_empty]
        dsimp only [S_phi] at hS_card
        have hcard_val : (szaboChain (n + 2) n ⟨i.val, hi⟩).ncard = 2 * (n + 2) - 1 := by
          rw [hcard_old]
          split_ifs; omega
        rw [hcard_val, hS_card]
        omega
      · by_cases hi_eq_n : i.val = n
        · have hS_eq : S_phi = {(Fin.last (n + 1), Sum.inl 0)} := by
            ext ⟨c, s⟩
            simp only [S_phi, Set.mem_inter_iff, szaboChain_last_iff, Set.mem_preimage,
              Set.mem_singleton_iff, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hc, hs⟩, hphi⟩
              cases s with
              | inl l =>
                dsimp [joinPhi] at hphi
                split_ifs at hphi with hl
                · exact ⟨hc, congrArg Sum.inl (Fin.ext hl)⟩
                · have hv := congrArg Fin.val hphi
                  dsimp at hv
                  omega
              | inr r => simp at hs
            · rintro ⟨rfl, rfl⟩
              refine ⟨⟨rfl, rfl⟩, ?_⟩
              dsimp [joinPhi]
              exact Fin.ext (by dsimp; omega)
          have hS_card : S_phi.ncard = 1 := by rw [hS_eq, Set.ncard_singleton]
          dsimp only [S_phi] at hS_card
          have hcard_val : (szaboChain (n + 2) n ⟨i.val, hi⟩).ncard = (n + 2) + n := by
            rw [hcard_old]
            split_ifs; omega
          rw [hcard_val, hS_card]
          omega
        · have hi_eq_n1 : i.val = n + 1 := by omega
          have hS_eq : S_phi = (fun l : Fin (n + 2) ↦ (Fin.last (n + 1), Sum.inl l)) ''
              ↑(Finset.univ.filter fun l : Fin (n + 2) ↦ l.val ≠ 0) := by
            ext ⟨c, s⟩
            simp only [S_phi, Set.mem_inter_iff, szaboChain_last_iff, Set.mem_preimage,
              Set.mem_singleton_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hc, hs⟩, hphi⟩
              cases s with
              | inl l =>
                dsimp [joinPhi] at hphi
                split_ifs at hphi with hl
                · have hv := congrArg Fin.val hphi
                  dsimp at hv
                  omega
                · exact ⟨l, hl, Prod.ext hc.symm rfl⟩
              | inr r => simp at hs
            · rintro ⟨l, hl, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨⟨rfl, rfl⟩, ?_⟩
              dsimp [joinPhi]
              split_ifs <;> first | contradiction | exact Fin.ext (by dsimp; omega)
          have hS_card : S_phi.ncard = n + 1 := by
            rw [hS_eq, Set.ncard_image_of_injective _ (fun _ _ h ↦ by simpa using h),
              Set.ncard_coe_finset]
            have hnot : (Finset.univ.filter fun l : Fin (n + 2) ↦ l.val ≠ 0) =
                Finset.univ.filter fun l : Fin (n + 2) ↦ ¬ l.val < 1 := by
              ext l
              simp
            rw [hnot, card_fin_filter_not_lt (n + 2) 1 (by omega)]
            omega
          dsimp only [S_phi] at hS_card
          have hcard_val : (szaboChain (n + 2) n ⟨i.val, hi⟩).ncard = n + 2 := by
            rw [hcard_old]
            split_ifs; omega
          rw [hcard_val, hS_card]
          omega
    · have hj_lt : i.val - (n + 2) < n + 3 := by omega
      have hj_ne : (⟨i.val - (n + 2), hj_lt⟩ : Fin (n + 3)) ≠ Fin.last (n + 2) := fun heq ↦ by
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      have hsymm : (joinPartEquiv n).symm i = Sum.inr ⟨⟨i.val - (n + 2), hj_lt⟩, hj_ne⟩ := by
        simp [joinPartEquiv, hi]
      rw [hsymm, ncard_distributePartMap_inr]
      have hcard := szaboChain_ncard (n + 2) (n + 1) (by omega) ⟨i.val - (n + 2), hj_lt⟩
      dsimp only at hcard
      rw [hcard]
      have hne_last : i.val - (n + 2) ≠ n + 2 := fun heq ↦ hj_ne (by ext; simp [heq])
      split_ifs <;> omega

/-- Szabó–Tardos Construction 3.3 admits no independent transversal for all `m ≥ 1`. -/
theorem not_hasIndepTransversal_szaboTardos {m : ℕ} (hm : 1 ≤ m) :
    ¬ (disjointCopiesCompleteBipartite (2 * m - 1) m).HasIndepTransversal
        (szaboTardosPartition m) := by
  rcases m with _ | _ | n
  · omega
  · rw [szaboTardosPartition_one]
    exact szaboChain_not_hasIndepTransversal 1 0 le_rfl
  · let eG : disjointCopiesCompleteBipartite (n + 1) (n + 2) ⊕g
        disjointCopiesCompleteBipartite (n + 2) (n + 2) ≃g
        disjointCopiesCompleteBipartite (2 * (n + 2) - 1) (n + 2) :=
      (copySumIso (n + 1) (n + 2) (n + 2)).trans
        { toEquiv := Equiv.prodCongr
            (finCongr (by omega : (n + 1) + (n + 2) = 2 * (n + 2) - 1)) (Equiv.refl _)
          map_rel_iff' := by rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩; simp [finCongr] }
    have hsum := sum_not_hasIndepTransversal_of_distributePartMap
      (szaboChain_isPartitionMap (n + 2) n (by omega))
      (szaboChain_isPartitionMap (n + 2) (n + 1) (by omega))
      (szaboChain_not_hasIndepTransversal (n + 2) n (by omega))
      (szaboChain_not_hasIndepTransversal (n + 2) (n + 1) (by omega))
      (Fin.last (n + 2)) (joinPhi n)
    intro h
    apply hsum
    have hcomp : (disjointCopiesCompleteBipartite (2 * (n + 2) - 1) (n + 2)).HasIndepTransversal
        (fun k ↦ eG '' distributePartMap (szaboChain (n + 2) n) (szaboChain (n + 2) (n + 1))
          (Fin.last (n + 2)) (joinPhi n) k) := by
      have h1 := (hasIndepTransversal_comp_equiv_iff (joinPartEquiv n)).mpr h
      have heq : szaboTardosPartition (n + 2) ∘ joinPartEquiv n =
          fun k ↦ eG '' distributePartMap (szaboChain (n + 2) n) (szaboChain (n + 2) (n + 1))
            (Fin.last (n + 2)) (joinPhi n) k := by
        funext k
        simp [eG, copySumIso, szaboTardosPartition_succ_succ]
      exact heq ▸ h1
    exact (eG.hasIndepTransversal_iff _).mpr hcomp

/-- **Szabó–Tardos sharpness theorem**: for every `D ≥ 1`, there exists a finite `D`-regular
vertex-partitioned graph with every part of size `2 * D - 1` and no independent transversal. -/
theorem exists_regular_not_hasIndepTransversal_two_mul_sub_one (D : ℕ) (hD : 1 ≤ D) :
    ∃ (V W : Type*) (_ : Fintype V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (L : V → Set W),
      IsPartitionMap L ∧ H.IsRegularOfDegree D ∧
      (∀ v : V, (L v).ncard = 2 * D - 1) ∧ ¬ H.HasIndepTransversal L := by
  classical
  let V₀ := Fin (2 * D)
  let W₀ := Fin (2 * D - 1) × (Fin D ⊕ Fin D)
  let H₀ := disjointCopiesCompleteBipartite (2 * D - 1) D
  let L₀ := szaboTardosPartition D
  let V := ULift V₀
  let W := ULift W₀
  let H : SimpleGraph W := SimpleGraph.comap ULift.down H₀
  let eH : H ≃g H₀ := ⟨Equiv.ulift, fun {_ _} ↦ Iff.rfl⟩
  let L : V → Set W := fun v ↦ ULift.up '' L₀ v.down
  have hpart₀ : IsPartitionMap L₀ := isPartitionMap_szaboTardosPartition hD
  have hpart : IsPartitionMap L := by
    rw [isPartitionMap_iff]
    refine ⟨fun u v huv ↦ Set.disjoint_image_of_injective ULift.up_injective
        (hpart₀.pairwiseDisjoint fun h ↦ huv (ULift.ext h)),
      fun v ↦ (hpart₀.nonempty v.down).image ULift.up, ?_⟩
    ext ⟨p⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, L]
    obtain ⟨i, hi, _⟩ := hpart₀.existsUnique_mem p
    exact ⟨ULift.up i, p, hi, rfl⟩
  have hreg : H.IsRegularOfDegree D := fun x ↦ by
    rw [(eH.degree_eq x).symm]
    exact disjointCopiesCompleteBipartite_isRegularOfDegree (2 * D - 1) D (eH x)
  have hcard : ∀ v : V, (L v).ncard = 2 * D - 1 := fun v ↦ by
    rw [show L v = ULift.up '' L₀ v.down from rfl,
      Set.ncard_image_of_injective _ ULift.up_injective]
    exact ncard_szaboTardosPartition hD v.down
  have hno : ¬ H.HasIndepTransversal L := by
    intro hIT
    have hIT' : H₀.HasIndepTransversal (L₀ ∘ Equiv.ulift) := by
      have h1 := (eH.hasIndepTransversal_iff L).mp hIT
      have heq : (fun v : V ↦ eH '' L v) = L₀ ∘ Equiv.ulift := by
        funext v
        ext p
        dsimp [eH, L]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
          exact (show x = p from h) ▸ hx
        · intro hp
          exact ⟨ULift.up p, ⟨p, hp, rfl⟩, rfl⟩
      exact heq ▸ h1
    exact not_hasIndepTransversal_szaboTardos hD
      ((hasIndepTransversal_comp_equiv_iff (Equiv.ulift : V ≃ V₀)).mp hIT')
  exact ⟨V, W, inferInstance, inferInstance, H, inferInstance, L, hpart, hreg, hcard, hno⟩

end SzaboTardos

end SimpleGraph
