module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Exact Failed Zero Forcing Numbers for Standard Graph Families

This module establishes exact closed-form evaluations of `SimpleGraph.failedZeroForcingNumber`
($F(G)$) across standard finite graph families:

1. **Path graphs $P_n$**: single-endpoint and adjacent-pair zero forcing sets, and
   $F(P_n) = \lfloor (n - 1) / 2 \rfloor$.
2. **Cycle graphs $C_n$ ($n \ge 3$)**: adjacent-pair zero forcing sets and
   $F(C_n) = \lfloor n / 2 \rfloor$.
3. **Complete bipartite graphs $K_{V, W}$**: $F(K_{V, W}) = |V| + |W| - 2$ whenever
   $|V|, |W| \ge 1$ and $|V| + |W| \ge 3$.
4. **Wheel graphs $W_{k+1}$ (`SimpleGraph.wheelGraph k`)**: $F(W_4) = 2$, $F(W_5) = 3$, and
   $F(W_{k+1}) = \lfloor 2k / 3 \rfloor$ for $k \ge 5$.
5. **Full $m$-ary trees and non-full separation**: $F(T) = |V(T)| - 2$ for every finite full
   $m$-ary tree with $m \ge 2$ and $|V(T)| \ge 2$, together with the non-full complete binary tree
   witness $F(\mathrm{completeKaryTree}\ 2\ 4) = 1 < 4 - 2$.
6. **Petersen graph**: $F(\mathrm{Pet}) = 6$, proved via the $4$-vertex complement witness and a
   girth-$5$ parity analysis of proper stalled sets.
7. **Complete strong and lexicographic products**: $F(K_V \boxtimes K_W) = |V| \cdot |W| - 2$ and
   $F(K_V[K_W]) = |V| \cdot |W| - 2$ whenever $|V| \cdot |W| \ge 2$.

## Main declarations

- **Path graphs**: `SimpleGraph.isZeroForcingSet_pathGraph_singleton_zero`,
  `SimpleGraph.isZeroForcingSet_pathGraph_singleton_last`,
  `SimpleGraph.isZeroForcingSet_pathGraph_singleton_of_endpoint`,
  `SimpleGraph.isZeroForcingSet_pathGraph_pair_of_adj`,
  `SimpleGraph.failedZeroForcingNumber_pathGraph`.
- **Cycle graphs**: `SimpleGraph.isZeroForcingSet_cycleGraph_pair_of_adj`,
  `SimpleGraph.failedZeroForcingNumber_cycleGraph`.
- **Complete bipartite graphs**: `SimpleGraph.failedZeroForcingNumber_completeBipartiteGraph`.
- **Wheel graphs**: `SimpleGraph.failedZeroForcingNumber_wheelGraph_three`,
  `SimpleGraph.failedZeroForcingNumber_wheelGraph_four`,
  `SimpleGraph.failedZeroForcingNumber_wheelGraph_of_five_le`.
- **Full $m$-ary trees and separation witness**:
  `SimpleGraph.IsFullKaryTree.failedZeroForcingNumber_eq_card_sub_two`,
  `SimpleGraph.failedZeroForcingNumber_completeKaryTree_two_four`.
- **Petersen graph**: `SimpleGraph.failedZeroForcingNumber_petersenGraph`.
- **Complete strong and lexicographic products**:
  `SimpleGraph.failedZeroForcingNumber_top_strongProd`,
  `SimpleGraph.failedZeroForcingNumber_top_lexProd`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Path Graphs $P_n$ -/

section PathGraph

private lemma pathGraph_segment_subset_iterate {n : ℕ} {B : Set (Fin n)} {a b : ℕ}
    (hstart : ∀ w : Fin n, a ≤ w.val → w.val ≤ b → w ∈ B) (hleft : a = 0 ∨ a < b) :
    ∀ d : ℕ, b + d < n → ∀ w : Fin n, a ≤ w.val → w.val ≤ b + d →
      w ∈ ((pathGraph n).zeroForcingStep)^[d] B := by
  intro d hd
  induction d with
  | zero => exact fun w ha hw ↦ hstart w ha hw
  | succ d ih =>
    intro w ha hw
    have hdlt : b + d < n := by omega
    rw [Function.iterate_succ_apply']
    set C := ((pathGraph n).zeroForcingStep)^[d] B
    by_cases hwle : w.val ≤ b + d
    · exact (pathGraph n).subset_zeroForcingStep C (ih hdlt w ha hwle)
    · by_cases hwC : w ∈ C
      · exact Or.inl hwC
      · refine ((pathGraph n).mem_zeroForcingStep C w).mpr (Or.inr ⟨⟨b + d, hdlt⟩,
          ih hdlt ⟨b + d, hdlt⟩ (by dsimp; omega) (by dsimp; omega), hwC,
          pathGraph_adj.mpr (Or.inl (by dsimp; omega)), fun z hz hzC ↦ ?_⟩)
        rcases pathGraph_adj.mp hz with h1 | h2
        · dsimp at h1; exact Fin.ext (by omega)
        · dsimp at h2; exact absurd (ih hdlt z (by omega) (by omega)) hzC

/-- The left endpoint `{0}` is a zero forcing set of every nonempty path graph `pathGraph n`. -/
theorem isZeroForcingSet_pathGraph_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsZeroForcingSet ({⟨0, hn⟩} : Set (Fin n)) := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ((pathGraph n).mem_zeroForcingClosure _ v).mpr ?_
  exact ⟨n - 1, pathGraph_segment_subset_iterate (a := 0) (b := 0)
    (fun w _ hw ↦ Set.mem_singleton_iff.mpr (Fin.ext (Nat.le_zero.mp hw))) (Or.inl rfl)
    (n - 1) (by omega) v (Nat.zero_le _) (by omega)⟩

/-- The right endpoint `{n - 1}` is a zero forcing set of every nonempty path graph
`pathGraph n`. -/
theorem isZeroForcingSet_pathGraph_singleton_last {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsZeroForcingSet ({⟨n - 1, by omega⟩} : Set (Fin n)) := by
  have himg : (TauCeti.pathGraphRevIso n) '' ({⟨0, hn⟩} : Set (Fin n)) =
      ({⟨n - 1, by omega⟩} : Set (Fin n)) := by
    rw [Set.image_singleton, TauCeti.pathGraphRevIso_apply]; congr 1
  rw [← himg]
  exact ((TauCeti.pathGraphRevIso n).isZeroForcingSet_image_iff _).mpr
    (isZeroForcingSet_pathGraph_singleton_zero hn)

/-- Either endpoint of `pathGraph n` forms a singleton zero forcing set. -/
theorem isZeroForcingSet_pathGraph_singleton_of_endpoint {n : ℕ} {v : Fin n}
    (hv : v.val = 0 ∨ v.val = n - 1) :
    (pathGraph n).IsZeroForcingSet ({v} : Set (Fin n)) := by
  have hn : 1 ≤ n := by omega
  rcases hv with h0 | hlast
  · exact (Fin.ext h0 : v = ⟨0, hn⟩) ▸ isZeroForcingSet_pathGraph_singleton_zero hn
  · exact (Fin.ext hlast : v = ⟨n - 1, by omega⟩) ▸ isZeroForcingSet_pathGraph_singleton_last hn

private lemma isZeroForcingSet_pathGraph_pair_of_succ {n : ℕ} {u v : Fin n}
    (huv : u.val + 1 = v.val) :
    (pathGraph n).IsZeroForcingSet ({u, v} : Set (Fin n)) := by
  have hn : 1 ≤ n := by omega
  have hstart : ∀ w : Fin n, u.val ≤ w.val → w.val ≤ v.val → w ∈ ({u, v} : Set (Fin n)) := by
    intro w hwu hwv
    by_cases hweq : w.val = u.val
    · exact Set.mem_insert_iff.mpr (Or.inl (Fin.ext hweq))
    · exact Set.mem_insert_of_mem u (Set.mem_singleton_iff.mpr (Fin.ext (by omega)))
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ (pathGraph n).zeroForcingClosure {u, v} :=
    ((pathGraph n).mem_zeroForcingClosure _ _).mpr ⟨n - 1 - v.val,
      pathGraph_segment_subset_iterate hstart (Or.inr (by omega))
        (n - 1 - v.val) (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
  have hcl := zeroForcingClosure_mono (G := pathGraph n) (Set.singleton_subset_iff.mpr hlast_mem)
  rw [(pathGraph n).zeroForcingClosure_idem, isZeroForcingSet_pathGraph_singleton_last hn] at hcl
  exact Set.eq_univ_of_univ_subset hcl

/-- Any two adjacent vertices of `pathGraph n` form a zero forcing set. -/
theorem isZeroForcingSet_pathGraph_pair_of_adj {n : ℕ} {u v : Fin n}
    (hadj : (pathGraph n).Adj u v) :
    (pathGraph n).IsZeroForcingSet ({u, v} : Set (Fin n)) := by
  rcases pathGraph_adj.mp hadj with h | h
  · exact isZeroForcingSet_pathGraph_pair_of_succ h
  · rw [Set.pair_comm]
    exact isZeroForcingSet_pathGraph_pair_of_succ h

/-- Exact failed zero forcing number of the path graph:
$F(P_n) = \lfloor (n - 1) / 2 \rfloor$ for all $n \in \mathbb{N}$. -/
theorem failedZeroForcingNumber_pathGraph (n : ℕ) :
    (pathGraph n).failedZeroForcingNumber = (n - 1) / 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [(pathGraph 0).failedZeroForcingNumber_eq_zero_of_isEmpty]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  refine le_antisymm ?_ ?_
  · refine (pathGraph n).failedZeroForcingNumber_le_iff.mpr fun S hS ↦ ?_
    have h0 : (⟨0, hn⟩ : Fin n) ∉ S := fun hmem ↦
      hS ((isZeroForcingSet_pathGraph_singleton_zero hn).mono (Set.singleton_subset_iff.mpr hmem))
    have hlast : (⟨n - 1, by omega⟩ : Fin n) ∉ S := fun hmem ↦
      hS ((isZeroForcingSet_pathGraph_singleton_last hn).mono (Set.singleton_subset_iff.mpr hmem))
    have hno_adj : ∀ u ∈ S, ∀ v ∈ S, u.val + 1 ≠ v.val := fun u hu v hv hsucc ↦
      hS ((isZeroForcingSet_pathGraph_pair_of_adj (pathGraph_adj.mpr (Or.inl hsucc))).mono
        (Set.pair_subset hu hv))
    let Sfin : Finset (Fin n) := (Set.toFinite S).toFinset
    let A : Finset ℕ := Sfin.image Fin.val
    have hAcard : A.card = S.ncard := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, ← Set.ncard_eq_toFinset_card]
    have hA_bounds : ∀ a ∈ A, 1 ≤ a ∧ a + 1 < n := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      have hvS : v ∈ S := (Set.Finite.mem_toFinset _).mp hv
      have hv0 : v.val ≠ 0 := fun h ↦
        h0 (show (⟨0, hn⟩ : Fin n) ∈ S from (Fin.ext h.symm : (⟨0, hn⟩ : Fin n) = v) ▸ hvS)
      have hvlast : v.val ≠ n - 1 := fun h ↦
        hlast (show (⟨n - 1, by omega⟩ : Fin n) ∈ S from
          (Fin.ext h.symm : (⟨n - 1, by omega⟩ : Fin n) = v) ▸ hvS)
      omega
    have hdisj : Disjoint A (A.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      exact hno_adj u ((Set.Finite.mem_toFinset _).mp hu)
        v ((Set.Finite.mem_toFinset _).mp hv) hba
    have hsub : A ∪ A.image (· + 1) ⊆ Finset.Ico 1 n := by
      intro x hx
      rw [Finset.mem_Ico]
      rcases Finset.mem_union.mp hx with hxA | hxA'
      · have hb := hA_bounds x hxA
        omega
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA'
        have hb := hA_bounds a ha
        omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective 1), Nat.card_Ico] at hcard_le
    omega
  · let S : Set (Fin n) := {i : Fin n | i.val % 2 = 1 ∧ i.val + 1 < n}
    have hne : S ≠ Set.univ := fun huniv ↦ by
      have hmem : (⟨0, hn⟩ : Fin n) ∈ S := huniv ▸ Set.mem_univ _
      have h0 := hmem.1
      dsimp at h0
      omega
    have hst : (pathGraph n).IsStalledZeroForcingSet S :=
      ((pathGraph n).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun i hi ↦ by
        rcases hi with ⟨hi_odd, hi_lt⟩
        refine Or.inr ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi_lt⟩,
          fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
          fun h ↦ by dsimp [S] at h; omega,
          fun h ↦ by dsimp [S] at h; omega,
          pathGraph_adj.mpr (Or.inr (by dsimp; omega)),
          pathGraph_adj.mpr (Or.inl rfl)⟩
    have hfail : (pathGraph n).IsFailedZeroForcingSet S := hst.isFailedZeroForcingSet_of_ne_univ hne
    let f : Fin ((n - 1) / 2) → Fin n := fun k ↦ ⟨2 * k.val + 1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have hf_sub : Set.range f ⊆ S := by
      rintro _ ⟨k, rfl⟩
      exact ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    have hcard : (n - 1) / 2 ≤ S.ncard := by
      have h1 := Set.ncard_le_ncard hf_sub (Set.toFinite S)
      rwa [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at h1
    exact hcard.trans hfail.ncard_le_failedZeroForcingNumber

end PathGraph

/-! ### 2. Cycle Graphs $C_n$ -/

section CycleGraph

private lemma fin_ofNat_succ {n : ℕ} [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  change (k + 1) % n = (k % n + 1 % n) % n
  simp [Nat.add_mod]

private lemma fin_ofNat_val {n : ℕ} [NeZero n] (x : Fin n) :
    Fin.ofNat n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private lemma isZeroForcingSet_cycleGraph_pair_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).IsZeroForcingSet ({u, u + 1} : Set (Fin n)) := by
  have hstep : ∀ k : ℕ, ∀ j : ℕ, j ≤ k + 1 →
      u + Fin.ofNat n j ∈ ((cycleGraph n).zeroForcingStep)^[k] ({u, u + 1} : Set (Fin n)) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · change u + 0 ∈ ({u, u + 1} : Set (Fin n)); simp
      · change u + 1 ∈ ({u, u + 1} : Set (Fin n)); simp
    | succ k ih =>
      intro j hj
      rw [Function.iterate_succ_apply']
      set C := ((cycleGraph n).zeroForcingStep)^[k] ({u, u + 1} : Set (Fin n))
      by_cases hjk : j ≤ k + 1
      · exact (cycleGraph n).subset_zeroForcingStep C (ih j hjk)
      · have hjeq : j = k + 2 := by omega
        subst hjeq
        set x : Fin n := u + Fin.ofNat n (k + 1)
        set y : Fin n := u + Fin.ofNat n (k + 2)
        have hy_eq : y = x + 1 := by
          simp only [x, y, fin_ofNat_succ, add_assoc]
        by_cases hyC : y ∈ C
        · exact Or.inl hyC
        · refine ((cycleGraph n).mem_zeroForcingStep C y).mpr
            (Or.inr ⟨x, ih (k + 1) le_rfl, hyC,
              hy_eq ▸ TauCeti.cycleGraph_adj_add_one hn x, fun w hw hwC ↦ ?_⟩)
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hw with h1 | h2
          · exact h1.trans hy_eq.symm
          · have hweq : w = u + Fin.ofNat n k := by
              have hx' : x = (u + Fin.ofNat n k) + 1 := by
                simp only [x, fin_ofNat_succ, add_assoc]
              exact add_right_cancel (h2.symm.trans hx')
            exact absurd (hweq ▸ ih k (Nat.le_succ k)) hwC
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ((cycleGraph n).mem_zeroForcingClosure _ z).mpr ?_
  have hz : u + Fin.ofNat n (z - u).val = z := by
    rw [fin_ofNat_val, add_sub_cancel]
  have hm := hstep (z - u).val (z - u).val (Nat.le_succ _)
  rw [hz] at hm
  exact ⟨(z - u).val, hm⟩

/-- Any two adjacent vertices of `cycleGraph n` (`3 ≤ n`) form a zero forcing set. -/
theorem isZeroForcingSet_cycleGraph_pair_of_adj {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hadj : (cycleGraph n).Adj u v) :
    (cycleGraph n).IsZeroForcingSet ({u, v} : Set (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact isZeroForcingSet_cycleGraph_pair_succ hn u
  · rw [Set.pair_comm]
    exact isZeroForcingSet_cycleGraph_pair_succ hn v

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hkn : i.val + 1 = n := by omega
    rw [hkn, Nat.mod_self]

private lemma card_le_half_of_disjoint_add_one {n : ℕ} [NeZero n] (A : Finset (Fin n))
    (hno : ∀ i ∈ A, i + 1 ∉ A) : 2 * A.card ≤ n := by
  have hdisj : Disjoint A (A.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv'
    exact hno u hu hv
  have hcard_le : (A ∪ A.image (· + 1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective (1 : Fin n)),
    Finset.card_univ, Fintype.card_fin] at hcard_le
  omega

/-- Exact failed zero forcing number of the cycle graph:
$F(C_n) = \lfloor n / 2 \rfloor$ for all $n \ge 3$. -/
theorem failedZeroForcingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).failedZeroForcingNumber = n / 2 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · refine (cycleGraph n).failedZeroForcingNumber_le_iff.mpr fun S hS ↦ ?_
    let A : Finset (Fin n) := (Set.toFinite S).toFinset
    have h2 := card_le_half_of_disjoint_add_one A fun u hu hu1 ↦
      hS ((isZeroForcingSet_cycleGraph_pair_of_adj hn (TauCeti.cycleGraph_adj_add_one hn u)).mono
        (Set.pair_subset ((Set.Finite.mem_toFinset _).mp hu) ((Set.Finite.mem_toFinset _).mp hu1)))
    have hAeq : A.card = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
    omega
  · let S : Set (Fin n) := {i : Fin n | i.val % 2 = 1}
    have hne : S ≠ Set.univ := fun huniv ↦ by
      have hmem : (⟨0, by omega⟩ : Fin n) ∈ S := huniv ▸ Set.mem_univ _
      dsimp [S] at hmem; omega
    have hst : (cycleGraph n).IsStalledZeroForcingSet S :=
      ((cycleGraph n).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun i hi ↦ by
        have hi_pos : 1 ≤ i.val := by dsimp [S] at hi; omega
        have hsub_val : (i - 1).val = i.val - 1 :=
          Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))
        have hadd_val := fin_val_add_one (by omega) i
        have hne_nb : i - 1 ≠ i + 1 := fun heq ↦ by
          have hv := congrArg Fin.val heq
          rw [hsub_val, hadd_val] at hv; split_ifs at hv <;> omega
        have hsub_not : i - 1 ∉ S := by dsimp [S] at hi ⊢; rw [hsub_val]; omega
        have hadd_not : i + 1 ∉ S := by
          change ¬ (i + 1).val % 2 = 1; dsimp [S] at hi; rw [hadd_val]
          by_cases hlt : i.val + 1 < n <;> simp only [hlt, ↓reduceIte] <;> omega
        have hadj1 : (cycleGraph n).Adj i (i - 1) := by
          have h := TauCeti.cycleGraph_adj_add_one hn (i - 1)
          rw [sub_add_cancel] at h; exact h.symm
        exact Or.inr ⟨i - 1, i + 1, hne_nb, hsub_not, hadd_not, hadj1,
          TauCeti.cycleGraph_adj_add_one hn i⟩
    have hfail : (cycleGraph n).IsFailedZeroForcingSet S :=
      hst.isFailedZeroForcingSet_of_ne_univ hne
    let f : Fin (n / 2) → Fin n := fun k ↦ ⟨2 * k.val + 1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have hf_sub : Set.range f ⊆ S := by
      rintro _ ⟨k, rfl⟩
      dsimp [S, f]; omega
    have hcard : n / 2 ≤ S.ncard := by
      have h1 := Set.ncard_le_ncard hf_sub (Set.toFinite S)
      rwa [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at h1
    exact hcard.trans hfail.ncard_le_failedZeroForcingNumber

end CycleGraph

/-! ### 3. Complete Bipartite Graphs $K_{V, W}$ -/

section CompleteBipartiteGraph

variable {V W : Type*}

/-- Exact failed zero forcing number of the complete bipartite graph $K_{V, W}$: for finite
nonempty parts with $|V| + |W| \ge 3$, $F(K_{V, W}) = |V| + |W| - 2$. -/
theorem failedZeroForcingNumber_completeBipartiteGraph [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (hcard : 3 ≤ Fintype.card V + Fintype.card W) :
    (completeBipartiteGraph V W).failedZeroForcingNumber = Fintype.card V + Fintype.card W - 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hconn : (completeBipartiteGraph V W).Connected := by
    have : Nonempty (V ⊕ W) := ⟨Sum.inl v₀⟩
    have hreach : ∀ x : V ⊕ W, (completeBipartiteGraph V W).Reachable x (Sum.inl v₀) := fun x ↦ by
      rcases x with v | w
      · exact (Adj.reachable (show (completeBipartiteGraph V W).Adj (Sum.inl v) (Sum.inr w₀)
          from Or.inl ⟨rfl, rfl⟩)).trans
          (Adj.reachable (show (completeBipartiteGraph V W).Adj (Sum.inr w₀) (Sum.inl v₀)
            from Or.inr ⟨rfl, rfl⟩))
      · exact Adj.reachable (show (completeBipartiteGraph V W).Adj (Sum.inr w) (Sum.inl v₀)
          from Or.inr ⟨rfl, rfl⟩)
    exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩
  have h2 : 2 ≤ Fintype.card (V ⊕ W) := by
    rw [Fintype.card_sum]; omega
  rw [← Fintype.card_sum]
  refine (hconn.failedZeroForcingNumber_eq_card_sub_two_iff h2).mpr ?_
  by_cases hV : 1 < Fintype.card V
  · obtain ⟨v₁, v₂, hne⟩ := Fintype.one_lt_card_iff.mp hV
    refine ⟨{Sum.inl v₁, Sum.inl v₂}, ?_, Set.ncard_pair (fun h ↦ hne (Sum.inl.inj h))⟩
    intro x _ a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases x with v | w <;> simp
  · have hW : 1 < Fintype.card W := by omega
    obtain ⟨w₁, w₂, hne⟩ := Fintype.one_lt_card_iff.mp hW
    refine ⟨{Sum.inr w₁, Sum.inr w₂}, ?_, Set.ncard_pair (fun h ↦ hne (Sum.inr.inj h))⟩
    intro x _ a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases x with v | w <;> simp

end CompleteBipartiteGraph

/-! ### 4. Wheel Graphs $W_{k+1}$ -/

section WheelGraph

/-- The wheel graph $W_4$ (`wheelGraph 3 ≃g K_4`) has failed zero forcing number `2`. -/
theorem failedZeroForcingNumber_wheelGraph_three :
    (wheelGraph 3).failedZeroForcingNumber = 2 := by
  rw [wheelGraphThreeIsoFinFour.failedZeroForcingNumber_eq, failedZeroForcingNumber_top,
    Nat.card_fin]

/-- The wheel graph $W_5$ (`wheelGraph 4`) has failed zero forcing number `3`. -/
theorem failedZeroForcingNumber_wheelGraph_four :
    (wheelGraph 4).failedZeroForcingNumber = 3 := by
  have h := ((connected_wheelGraph 4).failedZeroForcingNumber_eq_card_sub_two_iff (by simp)).mpr
    ⟨{some 0, some 2}, isModule_wheelGraph_four_pair, Set.ncard_pair (by decide)⟩
  simpa using h

private lemma wheelGraph_rim_no_adj_of_hub_mem {k : ℕ} [NeZero k] (hk : 5 ≤ k)
    {S : Set (Option (Fin k))} (hproper : (wheelGraph k).IsProperStalledZeroForcingSet S)
    (hhub : none ∈ S) (i : Fin k) (hi : some i ∈ S) :
    some (i + 1) ∉ S := by
  intro hi1
  have hall : ∀ m : ℕ, some (i + Fin.ofNat k m) ∈ S ∧ some (i + Fin.ofNat k (m + 1)) ∈ S := by
    intro m
    induction m with
    | zero =>
      change some (i + 0) ∈ S ∧ some (i + 1) ∈ S
      simpa using ⟨hi, hi1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      set x : Fin k := i + Fin.ofNat k (m + 1)
      set y : Fin k := i + Fin.ofNat k (m + 2)
      have hy_eq : y = x + 1 := by
        simp only [x, y, fin_ofNat_succ, add_assoc]
      by_contra hy_not
      have hzf : (wheelGraph k).ZeroForces S (some x) (some y) := by
        refine ⟨ih.2, hy_not, (wheelGraph_adj_some_some k x y).mpr
            (hy_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) x),
          fun w hw hwS ↦ ?_⟩
        cases w with
        | none => exact absurd hhub hwS
        | some j =>
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
              ((wheelGraph_adj_some_some k x j).mp hw) with h1 | h2
          · exact congrArg some (h1.trans hy_eq.symm)
          · have hjeq : j = i + Fin.ofNat k m := by
              have hx' : x = (i + Fin.ofNat k m) + 1 := by
                simp only [x, fin_ofNat_succ, add_assoc]
              exact add_right_cancel (h2.symm.trans hx')
            exact absurd (hjeq ▸ ih.1) hwS
      exact ((wheelGraph k).isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp hproper.2
        (some x) (some y) hzf
  refine hproper.1 (Set.eq_univ_iff_forall.mpr fun v ↦ ?_)
  cases v with
  | none => exact hhub
  | some j =>
    have hj : i + Fin.ofNat k (j - i).val = j := by
      rw [fin_ofNat_val, add_sub_cancel]
    exact hj ▸ (hall (j - i).val).1

private lemma wheelGraph_rim_no_three_consec_of_hub_notMem {k : ℕ} [NeZero k]
    {S : Set (Option (Fin k))} (hst : (wheelGraph k).IsStalledZeroForcingSet S)
    (hhub : none ∉ S) (i : Fin k) (h0 : some i ∈ S) (h1 : some (i + 1) ∈ S) :
    some (i + 2) ∉ S := by
  intro h2
  have hzf : (wheelGraph k).ZeroForces S (some (i + 1)) none := by
    refine ⟨h1, hhub, wheelGraph_adj_some_none k (i + 1), fun w hw hwS ↦ ?_⟩
    cases w with
    | none => rfl
    | some j =>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
          ((wheelGraph_adj_some_some k (i + 1) j).mp hw) with hj1 | hj2
      · have hj : j = i + 2 := by
          have h11 : (1 : Fin k) + 1 = 2 := (fin_ofNat_succ (n := k) 1).symm
          rw [hj1, add_assoc, h11]
        exact absurd (hj ▸ h2) hwS
      · have hj : j = i := add_right_cancel hj2.symm
        exact absurd (hj ▸ h0) hwS
  exact ((wheelGraph k).isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp hst
    (some (i + 1)) none hzf

private lemma failedZeroForcingNumber_wheelGraph_ge {k : ℕ} (hk : 5 ≤ k) :
    (2 * k) / 3 ≤ (wheelGraph k).failedZeroForcingNumber := by
  have : NeZero k := ⟨by omega⟩
  let A : Finset (Fin k) := Finset.univ.filter fun i ↦ i.val % 3 ≠ 0
  let B : Finset (Fin k) := Finset.univ.filter fun i ↦ i.val % 3 = 0
  let S : Set (Option (Fin k)) := some '' (A : Set (Fin k))
  have hne : S ≠ Set.univ := fun huniv ↦ by
    have hmem : (none : Option (Fin k)) ∈ S := huniv ▸ Set.mem_univ _
    simp [S] at hmem
  have hst : (wheelGraph k).IsStalledZeroForcingSet S :=
    ((wheelGraph k).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun x hx ↦ by
      obtain ⟨i, hiA, rfl⟩ := hx
      have hi : i.val % 3 ≠ 0 := (Finset.mem_filter.mp hiA).2
      have hnone_not : (none : Option (Fin k)) ∉ S := by simp [S]
      by_cases hmod1 : i.val % 3 = 1
      · have hsub_val : (i - 1).val = i.val - 1 :=
          Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))
        have hsub_not : some (i - 1) ∉ S := by
          simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Option.some.injEq, exists_eq_right, not_not, A]
          omega
        have hadj : (wheelGraph k).Adj (some i) (some (i - 1)) := by
          have h := TauCeti.cycleGraph_adj_add_one (by omega) (i - 1)
          rw [sub_add_cancel] at h
          exact (wheelGraph_adj_some_some k i (i - 1)).mpr h.symm
        exact Or.inr ⟨none, some (i - 1), (Option.some_ne_none _).symm, hnone_not, hsub_not,
          wheelGraph_adj_some_none k i, hadj⟩
      · have hmod2 : i.val % 3 = 2 := by omega
        have hadd_mod : (i + 1).val % 3 = 0 := by
          rw [fin_val_add_one (by omega) i]; split_ifs <;> omega
        have hadd_not : some (i + 1) ∉ S := by
          simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Option.some.injEq, exists_eq_right, not_not, A]
          exact hadd_mod
        exact Or.inr ⟨none, some (i + 1), (Option.some_ne_none _).symm, hnone_not, hadd_not,
          wheelGraph_adj_some_none k i, (wheelGraph_adj_some_some k i (i + 1)).mpr
            (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩
  have hfail : (wheelGraph k).IsFailedZeroForcingSet S :=
    hst.isFailedZeroForcingSet_of_ne_univ hne
  have hAB : A.card + B.card = k := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k ↦ i.val % 3 = 0)
    simpa [A, B, Nat.add_comm] using hpart
  have hB_le : B.card ≤ (k + 2) / 3 := by
    have hcard_le : B.card ≤ (Finset.range ((k + 2) / 3)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin k ↦ i.val / 3) (fun i hi ↦ ?_) ?_
      · have hi0 : i.val % 3 = 0 := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega
      · intro a ha b hb hab
        have ha0 : a.val % 3 = 0 := (Finset.mem_filter.mp ha).2
        have hb0 : b.val % 3 = 0 := (Finset.mem_filter.mp hb).2
        dsimp only at hab; exact Fin.ext (by omega)
    simpa using hcard_le
  have hS_ncard : S.ncard = A.card := by
    rw [Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
  have hle := hfail.ncard_le_failedZeroForcingNumber
  omega

/-- Exact failed zero forcing number of the wheel graph $W_{k+1}$ (`wheelGraph k`) for $k \ge 5$:
$F(W_{k+1}) = \lfloor 2k / 3 \rfloor$. -/
theorem failedZeroForcingNumber_wheelGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    (wheelGraph k).failedZeroForcingNumber = (2 * k) / 3 := by
  classical
  have : NeZero k := ⟨by omega⟩
  refine le_antisymm ?_ (failedZeroForcingNumber_wheelGraph_ge hk)
  obtain ⟨S, hS⟩ := (wheelGraph k).exists_isMaximumFailedZeroForcingSet
  have hproper : (wheelGraph k).IsProperStalledZeroForcingSet S :=
    hS.isProperStalledZeroForcingSet
  have hScard : S.ncard = (wheelGraph k).failedZeroForcingNumber :=
    (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp hS).2
  rw [← hScard]
  let R : Finset (Fin k) := Finset.univ.filter fun i ↦ some i ∈ S
  by_cases hhub : none ∈ S
  · have hSeq : S = insert none (some '' (R : Set (Fin k))) := by
      ext v; cases v with | none => simp [hhub] | some i => simp [R]
    have hS_ncard : S.ncard = R.card + 1 := by
      rw [hSeq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
    have h2 := card_le_half_of_disjoint_add_one R fun i hi hi1 ↦
      wheelGraph_rim_no_adj_of_hub_mem hk hproper hhub i
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2
    omega
  · have hSeq : S = some '' (R : Set (Fin k)) := by
      ext v; cases v with | none => simp [hhub] | some i => simp [R]
    have hS_ncard : S.ncard = R.card := by
      rw [hSeq, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
    have htriple : ∀ i : Fin k,
        (if i ∈ R then 1 else 0) + (if i + 1 ∈ R then 1 else 0) +
          (if i + 2 ∈ R then 1 else 0) ≤ 2 := by
      intro i
      by_cases h0 : i ∈ R
      · by_cases h1 : i + 1 ∈ R
        · have h2 : i + 2 ∉ R := fun h2mem ↦
            wheelGraph_rim_no_three_consec_of_hub_notMem hproper.2 hhub i
              (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
              (Finset.mem_filter.mp h2mem).2
          simp [h0, h1, h2]
        · simp only [h0, h1, ↓reduceIte]; split_ifs <;> omega
      · simp only [h0, ↓reduceIte]; split_ifs <;> omega
    have hsum_le : ∑ i : Fin k, ((if i ∈ R then 1 else 0) +
        (if i + 1 ∈ R then 1 else 0) + (if i + 2 ∈ R then 1 else 0)) ≤ ∑ _ : Fin k, 2 :=
      Finset.sum_le_sum fun i _ ↦ htriple i
    have hsum0 : ∑ i : Fin k, (if i ∈ R then 1 else 0) = R.card := by simp
    have hsum1 : ∑ i : Fin k, (if i + 1 ∈ R then 1 else 0) = R.card :=
      (Equiv.sum_comp (Equiv.addRight (1 : Fin k))
        (fun j : Fin k ↦ if j ∈ R then 1 else 0)).trans hsum0
    have hsum2 : ∑ i : Fin k, (if i + 2 ∈ R then 1 else 0) = R.card :=
      (Equiv.sum_comp (Equiv.addRight (2 : Fin k))
        (fun j : Fin k ↦ if j ∈ R then 1 else 0)).trans hsum0
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum0, hsum1, hsum2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
    omega

end WheelGraph

/-! ### 5. Full $m$-ary Trees and Non-Full Separation Witness -/

section KaryTree

variable {V : Type*}

/-- Every finite full `m`-ary tree with `2 ≤ m` and at least `2` vertices has failed zero forcing
number `Fintype.card V - 2`. -/
theorem IsFullKaryTree.failedZeroForcingNumber_eq_card_sub_two [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hG : G.IsFullKaryTree m) (hm : 2 ≤ m) (hcard : 2 ≤ Fintype.card V) :
    G.failedZeroForcingNumber = Fintype.card V - 2 :=
  (hG.isTree.connected.failedZeroForcingNumber_eq_card_sub_two_iff hcard).mpr
    (hG.exists_isModule_ncard_two hm (by rw [Nat.card_eq_fintype_card]; exact hcard))

/-- Non-full separation witness: the `4`-vertex complete binary tree `completeKaryTree 2 4` is
isomorphic to `pathGraph 4` and therefore has failed zero forcing number `1` (strictly below
`4 - 2 = 2`). -/
theorem failedZeroForcingNumber_completeKaryTree_two_four :
    (completeKaryTree 2 4).failedZeroForcingNumber = 1 := by
  rw [completeKaryTreeTwoFourIsoPathGraphFour.failedZeroForcingNumber_eq,
    failedZeroForcingNumber_pathGraph]

end KaryTree

/-! ### 6. The Petersen Graph -/

section PetersenGraph

private lemma petersenGraph_neighborFinset_inter_card_eq_zero_of_adj
    (u v : Fin 5 × Bool) (hadj : petersenGraph.Adj u v) :
    (petersenGraph.neighborFinset u ∩ petersenGraph.neighborFinset v).card = 0 := by
  revert u v hadj
  decide

private lemma petersenGraph_neighborFinset_inter_card_le_one
    (u v : Fin 5 × Bool) (hne : u ≠ v) :
    (petersenGraph.neighborFinset u ∩ petersenGraph.neighborFinset v).card ≤ 1 := by
  revert u v hne
  decide

private lemma petersenGraph_witness_two_white_neighbors :
    let W : Finset (Fin 5 × Bool) := {(0, false), (2, false), (3, true), (4, true)}
    ∀ u ∈ (Finset.univ \ W), 2 ≤ (petersenGraph.neighborFinset u ∩ W).card := by
  decide

private lemma sum_neighborFinset_inter_eq_symm (B W : Finset (Fin 5 × Bool)) :
    ∑ u ∈ B, (petersenGraph.neighborFinset u ∩ W).card =
      ∑ w ∈ W, (petersenGraph.neighborFinset w ∩ B).card := by
  calc
    ∑ u ∈ B, (petersenGraph.neighborFinset u ∩ W).card
      = ∑ u ∈ B, ∑ w ∈ W, if petersenGraph.Adj u w then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext w
          simp only [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]
    _ = ∑ w ∈ W, ∑ u ∈ B, if petersenGraph.Adj u w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, (petersenGraph.neighborFinset w ∩ B).card := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext u
          simp only [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset,
            petersenGraph.adj_comm, and_comm]

private lemma even_sum_neighborFinset_inter_self (W : Finset (Fin 5 × Bool)) :
    Even (∑ w ∈ W, (petersenGraph.neighborFinset w ∩ W).card) := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a W ha ih =>
    rw [Finset.sum_insert ha]
    have ha_self : petersenGraph.neighborFinset a ∩ insert a W =
        petersenGraph.neighborFinset a ∩ W := by
      ext x
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
      exact ⟨fun ⟨hadj, hx⟩ ↦ ⟨hadj, hx.resolve_left (petersenGraph.ne_of_adj hadj).symm⟩,
        fun ⟨hadj, hx⟩ ↦ ⟨hadj, Or.inr hx⟩⟩
    have hstep : ∀ w ∈ W, (petersenGraph.neighborFinset w ∩ insert a W).card =
        (petersenGraph.neighborFinset w ∩ W).card + if petersenGraph.Adj a w then 1 else 0 := by
      intro w _
      by_cases hadj : petersenGraph.Adj a w
      · have hmem : a ∈ petersenGraph.neighborFinset w := (mem_neighborFinset _ _ _).mpr hadj.symm
        have heq : petersenGraph.neighborFinset w ∩ insert a W =
            insert a (petersenGraph.neighborFinset w ∩ W) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.imp_right fun hW ↦ ⟨h1, hW⟩,
            fun h ↦ h.elim (fun hx ↦ ⟨hx ▸ hmem, Or.inl hx⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
        rw [heq, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_inter.mp h).2)]
        simp only [hadj, ↓reduceIte]
      · have heq : petersenGraph.neighborFinset w ∩ insert a W =
            petersenGraph.neighborFinset w ∩ W := by
          ext x
          simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left fun hx ↦ hadj (hx ▸ h1).symm⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
        rw [heq]
        simp only [hadj, ↓reduceIte, Nat.add_zero]
    have hsum_adj : ∑ w ∈ W, (if petersenGraph.Adj a w then 1 else 0) =
        (petersenGraph.neighborFinset a ∩ W).card := by
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp only [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]
    rw [ha_self, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum_adj]
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (petersenGraph.neighborFinset a ∩ W).card, ?_⟩
    omega

private lemma petersenGraph_failedZeroForcingNumber_ge :
    6 ≤ petersenGraph.failedZeroForcingNumber := by
  let W : Finset (Fin 5 × Bool) := {(0, false), (2, false), (3, true), (4, true)}
  let S : Set (Fin 5 × Bool) := (W : Set (Fin 5 × Bool))ᶜ
  have hne : S ≠ Set.univ := fun huniv ↦ by
    have hmem : ((0, false) : Fin 5 × Bool) ∈ S := huniv ▸ Set.mem_univ _
    exact hmem (by simp [W])
  have hst : petersenGraph.IsStalledZeroForcingSet S :=
    (petersenGraph.isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun u hu ↦ by
      have hu' : u ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      have hge2 : 2 ≤ (petersenGraph.neighborFinset u ∩ W).card :=
        petersenGraph_witness_two_white_neighbors u hu'
      obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (petersenGraph.neighborFinset u ∩ W).card)
      exact Or.inr ⟨w₁, w₂, hwne, fun h ↦ h (Finset.mem_inter.mp hw₁).2,
        fun h ↦ h (Finset.mem_inter.mp hw₂).2,
        (mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw₁).1,
        (mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw₂).1⟩
  have hfail : petersenGraph.IsFailedZeroForcingSet S :=
    hst.isFailedZeroForcingSet_of_ne_univ hne
  have hScard : S.ncard = 6 := by
    have hsum := Set.ncard_add_ncard_compl (W : Set (Fin 5 × Bool))
    have hWcard : (W : Set (Fin 5 × Bool)).ncard = 4 := by
      rw [Set.ncard_coe_finset]; decide
    have htot : Nat.card (Fin 5 × Bool) = 10 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hWcard, htot] at hsum; dsimp only [S]; omega
  exact hScard ▸ hfail.ncard_le_failedZeroForcingNumber

private lemma petersenGraph_card_three_contra {B W : Finset (Fin 5 × Bool)}
    (hWc : W.card = 3)
    (hno_one : ∀ u ∈ B, (petersenGraph.neighborFinset u ∩ W).card ≠ 1)
    (hdeg3 : ∀ v : Fin 5 × Bool, (petersenGraph.neighborFinset v).card = 3)
    (hsplit : ∀ v : Fin 5 × Bool,
      (petersenGraph.neighborFinset v ∩ B).card +
        (petersenGraph.neighborFinset v ∩ W).card = 3) :
    False := by
  have hsum_eq := sum_neighborFinset_inter_eq_symm B W
  have hsum_W : ∑ w ∈ W, (petersenGraph.neighborFinset w ∩ B).card +
      ∑ w ∈ W, (petersenGraph.neighborFinset w ∩ W).card = 9 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ w ∈ W, ((petersenGraph.neighborFinset w ∩ B).card +
          (petersenGraph.neighborFinset w ∩ W).card)
        = ∑ _ ∈ W, 3 := Finset.sum_congr rfl fun w _ ↦ hsplit w
      _ = 9 := by rw [Finset.sum_const, hWc]; rfl
  by_cases hex3 : ∃ v ∈ B, (petersenGraph.neighborFinset v ∩ W).card = 3
  · obtain ⟨v, hvB, hv3⟩ := hex3
    have hW_eq : W = petersenGraph.neighborFinset v := by
      have h1 : petersenGraph.neighborFinset v ∩ W = W :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have h2 : petersenGraph.neighborFinset v ∩ W = petersenGraph.neighborFinset v :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hdeg3 v]; omega)
      exact h1.symm.trans h2
    have hW_indep : ∑ w ∈ W, (petersenGraph.neighborFinset w ∩ W).card = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [hW_eq] at hw ⊢
      exact petersenGraph_neighborFinset_inter_card_eq_zero_of_adj w v
        ((mem_neighborFinset _ _ _).mp hw).symm
    have hsumB_eq : ∑ u ∈ B, (petersenGraph.neighborFinset u ∩ W).card = 9 := by omega
    have herase : ∑ u ∈ B.erase v, (petersenGraph.neighborFinset u ∩ W).card = 6 := by
      have hadd := Finset.add_sum_erase B
        (fun u ↦ (petersenGraph.neighborFinset u ∩ W).card) hvB
      omega
    have hex_u : ∃ u ∈ B.erase v, 0 < (petersenGraph.neighborFinset u ∩ W).card := by
      by_contra hno
      push Not at hno
      have hzero : ∑ u ∈ B.erase v, (petersenGraph.neighborFinset u ∩ W).card = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Nat.le_zero.mp (hno u hu)
      omega
    obtain ⟨u, hu_er, hu_pos⟩ := hex_u
    have hu_ge2 : 2 ≤ (petersenGraph.neighborFinset u ∩ W).card := by
      have := hno_one u (Finset.mem_of_mem_erase hu_er); omega
    rw [hW_eq] at hu_ge2
    have hle1 := petersenGraph_neighborFinset_inter_card_le_one u v (Finset.ne_of_mem_erase hu_er)
    omega
  · push Not at hex3
    have heven_B : Even (∑ u ∈ B, (petersenGraph.neighborFinset u ∩ W).card) := by
      refine Finset.even_sum _ fun u hu ↦ ?_
      have hle3 : (petersenGraph.neighborFinset u ∩ W).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (hdeg3 u).le
      have hne1 := hno_one u hu
      have hne3 := hex3 u hu
      have h02 : (petersenGraph.neighborFinset u ∩ W).card = 0 ∨
          (petersenGraph.neighborFinset u ∩ W).card = 2 := by omega
      rcases h02 with h0 | h2
      · rw [h0]; exact Even.zero
      · rw [h2]; exact even_two
    have heven_W := even_sum_neighborFinset_inter_self W
    rw [hsum_eq] at heven_B
    obtain ⟨a, ha⟩ := heven_B
    obtain ⟨b, hb⟩ := heven_W
    omega

/-- Exact failed zero forcing number of the Petersen graph: $F(\mathrm{Pet}) = 6$. -/
theorem failedZeroForcingNumber_petersenGraph :
    petersenGraph.failedZeroForcingNumber = 6 := by
  classical
  refine le_antisymm ?_ petersenGraph_failedZeroForcingNumber_ge
  obtain ⟨S, hS⟩ := petersenGraph.exists_isMaximumFailedZeroForcingSet
  have hproper : petersenGraph.IsProperStalledZeroForcingSet S :=
    hS.isProperStalledZeroForcingSet
  have hScard : S.ncard = petersenGraph.failedZeroForcingNumber :=
    (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp hS).2
  rw [← hScard]
  let B : Finset (Fin 5 × Bool) := Finset.univ.filter fun v ↦ v ∈ S
  let W : Finset (Fin 5 × Bool) := Finset.univ.filter fun v ↦ v ∉ S
  have hBcard : B.card = S.ncard := by
    have hBeq : (B : Set (Fin 5 × Bool)) = S := by ext v; simp [B]
    rw [← hBeq, Set.ncard_coe_finset]
  have hBW_disj : Disjoint B W := by
    rw [Finset.disjoint_left]
    intro v hvB hvW
    exact (Finset.mem_filter.mp hvW).2 (Finset.mem_filter.mp hvB).2
  have hBW_union : B ∪ W = Finset.univ := by ext v; simp [B, W, em]
  have hBW_sum : B.card + W.card = 10 := by
    have := Finset.card_union_of_disjoint hBW_disj
    rw [hBW_union, Finset.card_univ] at this
    simpa using this.symm
  have hW_pos : 1 ≤ W.card := by
    by_contra h0
    have hWe : W = ∅ := Finset.card_eq_zero.mp (by omega)
    refine hproper.1 (Set.eq_univ_iff_forall.mpr fun v ↦ ?_)
    by_contra hv
    exact Finset.notMem_empty v (hWe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  have hno_one : ∀ u ∈ B, (petersenGraph.neighborFinset u ∩ W).card ≠ 1 := by
    intro u hu h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hwmem : w ∈ petersenGraph.neighborFinset u ∩ W := hw ▸ Finset.mem_singleton_self w
    have hzf : petersenGraph.ZeroForces S u w := by
      refine ⟨(Finset.mem_filter.mp hu).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hwmem).2).2,
        (mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hwmem).1,
        fun z hz hzS ↦ ?_⟩
      have hzmem : z ∈ petersenGraph.neighborFinset u ∩ W :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzS⟩⟩
      rw [hw, Finset.mem_singleton] at hzmem
      exact hzmem
    exact (petersenGraph.isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp hproper.2
      u w hzf
  have hdeg3 : ∀ v : Fin 5 × Bool, (petersenGraph.neighborFinset v).card = 3 := fun v ↦ by
    rw [card_neighborFinset_eq_degree]
    exact isRegularOfDegree_petersenGraph v
  have hsplit : ∀ v : Fin 5 × Bool,
      (petersenGraph.neighborFinset v ∩ B).card +
        (petersenGraph.neighborFinset v ∩ W).card = 3 := fun v ↦ by
    rw [← Finset.card_union_of_disjoint (hBW_disj.mono Finset.inter_subset_right
        Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hBW_union, Finset.inter_univ, hdeg3 v]
  by_contra hgt
  have hcases : W.card = 1 ∨ W.card = 2 ∨ W.card = 3 := by omega
  rcases hcases with hWc | hWc | hWc
  · obtain ⟨w, hWeq⟩ := Finset.card_eq_one.mp hWc
    have hne_w : (petersenGraph.neighborFinset w ∩ W).card = 0 := by
      rw [hWeq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx).1
      have h2 := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
      exact petersenGraph.loopless.irrefl w (h2 ▸ h1)
    have h3 : (petersenGraph.neighborFinset w ∩ B).card = 3 := by have := hsplit w; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (petersenGraph.neighborFinset w ∩ B).card)
    have huB : u ∈ B := (Finset.mem_inter.mp hu).2
    have huw : petersenGraph.Adj u w :=
      ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu).1).symm
    have heq1 : petersenGraph.neighborFinset u ∩ W = {w} := by
      rw [hWeq]; ext x
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ huw, h⟩⟩
    exact hno_one u huB (by rw [heq1, Finset.card_singleton])
  · obtain ⟨w₁, w₂, hne, hWeq⟩ := Finset.card_eq_two.mp hWc
    have hW1_le : (petersenGraph.neighborFinset w₁ ∩ W).card ≤ 1 := by
      rw [hWeq]
      have hsub : petersenGraph.neighborFinset w₁ ∩ ({w₁, w₂} : Finset _) ⊆ {w₂} := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxw | h2
        · have hadj : petersenGraph.Adj w₁ x :=
            (mem_neighborFinset petersenGraph w₁ x).mp (Finset.mem_inter.mp hx).1
          exact absurd (hxw ▸ hadj) (petersenGraph.loopless.irrefl w₁)
        · exact h2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hB1_ge : 2 ≤ (petersenGraph.neighborFinset w₁ ∩ B).card := by have := hsplit w₁; omega
    have hsub_common : petersenGraph.neighborFinset w₁ ∩ B ⊆
        petersenGraph.neighborFinset w₁ ∩ petersenGraph.neighborFinset w₂ := by
      intro u hu
      have hu1 : petersenGraph.Adj w₁ u := (mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu).1
      have huB : u ∈ B := (Finset.mem_inter.mp hu).2
      have hpos : 0 < (petersenGraph.neighborFinset u ∩ W).card :=
        Finset.card_pos.mpr ⟨w₁, Finset.mem_inter.mpr
          ⟨(mem_neighborFinset _ _ _).mpr hu1.symm, by rw [hWeq]; simp⟩⟩
      have hge2 : 2 ≤ (petersenGraph.neighborFinset u ∩ W).card := by
        have := hno_one u huB; omega
      have heq_pair : petersenGraph.neighborFinset u ∩ W = W :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hw2mem : w₂ ∈ petersenGraph.neighborFinset u ∩ W := by rw [heq_pair, hWeq]; simp
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
          (Finset.mem_inter.mp hw2mem).1).symm⟩
    have hle1 := petersenGraph_neighborFinset_inter_card_le_one w₁ w₂ hne
    have hle2 := Finset.card_le_card hsub_common
    omega
  · exact petersenGraph_card_three_contra hWc hno_one hdeg3 hsplit

end PetersenGraph

/-! ### 7. Complete Strong and Lexicographic Products -/

section CompleteProducts

variable {V W : Type*}

/-- Exact failed zero forcing number of the strong product of two complete graphs:
$F(K_V \boxtimes K_W) = |V| \cdot |W| - 2$ whenever $|V| \cdot |W| \ge 2$. -/
theorem failedZeroForcingNumber_top_strongProd [Finite V] [Finite W]
    (hcard : 2 ≤ Nat.card V * Nat.card W) :
    ((⊤ : SimpleGraph V) ⊠ (⊤ : SimpleGraph W)).failedZeroForcingNumber =
      Nat.card V * Nat.card W - 2 := by
  have : Nontrivial (V × W) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_prod]; omega)
  rw [top_strongProd_top, failedZeroForcingNumber_top, Nat.card_prod]

/-- Exact failed zero forcing number of the lexicographic product of two complete graphs:
$F(K_V[K_W]) = |V| \cdot |W| - 2$ whenever $|V| \cdot |W| \ge 2$. -/
theorem failedZeroForcingNumber_top_lexProd [Finite V] [Finite W]
    (hcard : 2 ≤ Nat.card V * Nat.card W) :
    ((⊤ : SimpleGraph V).lexProd (⊤ : SimpleGraph W)).failedZeroForcingNumber =
      Nat.card V * Nat.card W - 2 := by
  have : Nontrivial (V × W) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_prod]; omega)
  rw [top_lexProd_top, failedZeroForcingNumber_top, Nat.card_prod]

end CompleteProducts

end SimpleGraph
