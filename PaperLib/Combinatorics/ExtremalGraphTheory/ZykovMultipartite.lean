/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Turán Clique Structure and Zykov Symmetrization for Complete Multipartite Graphs

This module develops clique-deletion structure for Turán graphs, the balanced complete
multipartite isomorphism for `turanGraph`, and Zykov symmetrization for complete multipartite
target graphs inside `K_{k+1}`-free finite simple graphs.

## Main declarations

* Turán graph clique deletion: `SimpleGraph.turanFirstClique`,
  `SimpleGraph.turanFirstClique_def`, `SimpleGraph.mem_turanFirstClique_iff`,
  `SimpleGraph.card_turanFirstClique`, `SimpleGraph.isNClique_turanFirstClique`,
  `SimpleGraph.turanGraphInduceComplCliqueIso`.
* Balanced complete multipartite isomorphism with `turanGraph`:
  `SimpleGraph.balancedPartSizes`, `SimpleGraph.balancedPartSizes_def`,
  `SimpleGraph.sum_balancedPartSizes`, `SimpleGraph.completeMultipartiteBalancedIsoTuranGraph`.
* Zykov symmetrization: `SimpleGraph.exists_copyCount_completeMultipartiteGraph_le`.

## References

* Dániel Gerbner, *On Turán-good graphs*, arXiv:2012.12646 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Turán Graph Clique Deletion and Balanced Partite Isomorphism -/

section TuranStructure

/-- The canonical `r`-clique `{0, 1, ..., r - 1}` inside `turanGraph n r` when `r ≤ n`. -/
def turanFirstClique (n r : ℕ) (hn : r ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin r)).map
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

/-- Definitional unfolding of `SimpleGraph.turanFirstClique`. -/
theorem turanFirstClique_def (n r : ℕ) (hn : r ≤ n) :
    turanFirstClique n r hn = (Finset.univ : Finset (Fin r)).map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  rfl

@[simp]
theorem mem_turanFirstClique_iff {n r : ℕ} (hn : r ≤ n) (v : Fin n) :
    v ∈ turanFirstClique n r hn ↔ v.val < r := by
  simp only [turanFirstClique_def, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩

@[simp]
theorem card_turanFirstClique (n r : ℕ) (hn : r ≤ n) :
    (turanFirstClique n r hn).card = r := by
  simp [turanFirstClique_def]

/-- `turanFirstClique n r hn` is an `r`-clique in `turanGraph n r`. -/
theorem isNClique_turanFirstClique (n r : ℕ) (hn : r ≤ n) :
    (turanGraph n r).IsNClique r (turanFirstClique n r hn) := by
  refine ⟨fun u hu v hv huv ↦ ?_, card_turanFirstClique n r hn⟩
  rw [Finset.mem_coe, mem_turanFirstClique_iff] at hu hv
  rw [turanGraph_adj, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  exact Fin.val_ne_of_ne huv

/-- Deleting `turanFirstClique n r hn` from `turanGraph n r` yields a graph isomorphic to
`turanGraph (n - r) r`. -/
def turanGraphInduceComplCliqueIso (n r : ℕ) (hn : r ≤ n) :
    (turanGraph n r).induce (turanFirstClique n r hn : Set (Fin n))ᶜ ≃g
      turanGraph (n - r) r where
  toFun v := ⟨v.val.val - r, by
    have hv : ¬ v.val.val < r := fun h ↦ v.property ((mem_turanFirstClique_iff hn v.val).mpr h)
    omega⟩
  invFun w := ⟨⟨w.val + r, by omega⟩, by simp [mem_turanFirstClique_iff]⟩
  left_inv v := by
    apply Subtype.ext; apply Fin.ext
    have hv : ¬ v.val.val < r := fun h ↦ v.property ((mem_turanFirstClique_iff hn v.val).mpr h)
    dsimp only; omega
  right_inv w := by
    apply Fin.ext; dsimp only; omega
  map_rel_iff' {a b} := by
    have ha : ¬ a.val.val < r := fun h ↦ a.property ((mem_turanFirstClique_iff hn a.val).mpr h)
    have hb : ¬ b.val.val < r := fun h ↦ b.property ((mem_turanFirstClique_iff hn b.val).mpr h)
    simp only [comap_adj, Function.Embedding.coe_subtype, turanGraph_adj, ne_eq]
    have hma : (a.val.val - r) % r = a.val.val % r := by
      have h1 := Nat.add_mod_right (a.val.val - r) r
      rw [Nat.sub_add_cancel (by omega)] at h1
      exact h1.symm
    have hmb : (b.val.val - r) % r = b.val.val % r := by
      have h1 := Nat.add_mod_right (b.val.val - r) r
      rw [Nat.sub_add_cancel (by omega)] at h1
      exact h1.symm
    change (a.val.val - r) % r ≠ (b.val.val - r) % r ↔ a.val.val % r ≠ b.val.val % r
    rw [hma, hmb]

/-- Balanced `k`-part sizes summing to `N`: the first `N % k` parts have size `N / k + 1` and
the remaining parts have size `N / k`. -/
def balancedPartSizes (N k : ℕ) (i : Fin k) : ℕ :=
  N / k + if i.val < N % k then 1 else 0

/-- Definitional unfolding of `SimpleGraph.balancedPartSizes`. -/
theorem balancedPartSizes_def (N k : ℕ) (i : Fin k) :
    balancedPartSizes N k i = N / k + if i.val < N % k then 1 else 0 := by rfl

/-- The balanced `k`-part sizes sum to `N` when `1 ≤ k`. -/
theorem sum_balancedPartSizes (N k : ℕ) (hk : 1 ≤ k) :
    ∑ i : Fin k, balancedPartSizes N k i = N := by
  simp only [balancedPartSizes_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hfilter : (Finset.univ.filter fun i : Fin k ↦ i.val < N % k).card = N % k := by
    have hlt : N % k ≤ k := le_of_lt (Nat.mod_lt N (by omega))
    conv_rhs => rw [← Fintype.card_fin (N % k), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (i : Fin k) hi ↦ ⟨i.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hlt⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩), Fin.ext rfl⟩)
  rw [hfilter]
  exact Nat.div_add_mod N k

/-- The complete multipartite graph with part sizes `balancedPartSizes N k` is isomorphic to
`turanGraph N k`. -/
def completeMultipartiteBalancedIsoTuranGraph (N k : ℕ) (hk : 1 ≤ k) :
    completeMultipartiteGraph (fun i : Fin k ↦ Fin (balancedPartSizes N k i)) ≃g
      turanGraph N k where
  toFun x := ⟨x.2.val * k + x.1.val, by
    have hi : x.1.val < k := x.1.isLt
    have hj : x.2.val < N / k + if x.1.val < N % k then 1 else 0 := by
      simpa [balancedPartSizes_def] using x.2.isLt
    have hdm := Nat.div_add_mod N k
    by_cases hm : x.1.val < N % k <;> simp only [hm, ↓reduceIte] at hj
    · have h1 : x.2.val ≤ N / k := by omega
      have h2 : x.2.val * k ≤ (N / k) * k := Nat.mul_le_mul_right k h1
      rw [mul_comm (N / k) k] at h2
      omega
    · have h1 : x.2.val + 1 ≤ N / k := hj
      have h2 : (x.2.val + 1) * k ≤ (N / k) * k := Nat.mul_le_mul_right k h1
      have h3 : (x.2.val + 1) * k = x.2.val * k + k := Nat.succ_mul x.2.val k
      rw [mul_comm (N / k) k] at h2
      omega⟩
  invFun v :=
    let i : Fin k := ⟨v.val % k, Nat.mod_lt v.val (by omega)⟩
    ⟨i, ⟨v.val / k, by
      have hv : v.val < N := v.isLt
      have hdm_v := Nat.div_add_mod v.val k
      have hdm_N := Nat.div_add_mod N k
      have hmod_v : v.val % k < k := Nat.mod_lt v.val (by omega)
      have hmod_N : N % k < k := Nat.mod_lt N (by omega)
      rw [balancedPartSizes_def]
      dsimp only [i]
      by_cases hm : v.val % k < N % k <;> simp only [hm, ↓reduceIte]
      · by_contra hge; push Not at hge
        have h1 : k * (N / k + 1) ≤ k * (v.val / k) := Nat.mul_le_mul_left k hge
        have h2 : k * (N / k + 1) = k * (N / k) + k := Nat.mul_succ k (N / k)
        omega
      · by_contra hge; push Not at hge
        have h1 : k * (N / k) ≤ k * (v.val / k) := Nat.mul_le_mul_left k hge
        omega⟩⟩
  left_inv x := by
    have hi : x.1.val < k := x.1.isLt
    have hmod : (x.2.val * k + x.1.val) % k = x.1.val := by
      rw [Nat.mul_add_mod_of_lt hi]
    have hdiv : (x.2.val * k + x.1.val) / k = x.2.val := by
      rw [mul_comm x.2.val k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hi, add_zero]
    refine Sigma.ext (Fin.ext hmod) ?_
    rw [Fin.heq_ext_iff (congrArg (balancedPartSizes N k) (Fin.ext hmod))]
    exact hdiv
  right_inv v := by
    apply Fin.ext; dsimp only
    rw [mul_comm (v.val / k) k]
    exact Nat.div_add_mod v.val k
  map_rel_iff' {a b} := by
    have ha : a.1.val < k := a.1.isLt
    have hb : b.1.val < k := b.1.isLt
    simp only [comap_adj, turanGraph_adj, ne_eq]
    change (a.2.val * k + a.1.val) % k ≠ (b.2.val * k + b.1.val) % k ↔ a.1 ≠ b.1
    rw [Nat.mul_add_mod_of_lt ha, Nat.mul_add_mod_of_lt hb]
    exact Fin.val_ne_iff

end TuranStructure

/-! ### Zykov Symmetrization for Complete Multipartite Graphs -/

section ZykovSymmetrization

private abbrev PartGraph {k : ℕ} (s : Fin k → ℕ) :
    SimpleGraph (Σ i : Fin k, Fin (s i)) :=
  completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))

private lemma partGraph_adj_iff {k : ℕ} (s : Fin k → ℕ)
    (u v : Σ i : Fin k, Fin (s i)) :
    (PartGraph s).Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

private noncomputable def twinClass {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w : V ↦ ∀ x : V, G.Adj u x ↔ G.Adj w x

private lemma mem_twinClass_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u w : V} :
    w ∈ twinClass G u ↔ ∀ x : V, G.Adj u x ↔ G.Adj w x := by
  classical
  simp [twinClass]

private lemma mem_twinClass_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) :
    u ∈ twinClass G u :=
  mem_twinClass_iff.mpr fun _ ↦ Iff.rfl

private lemma twinClass_eq_of_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (hv : v ∈ twinClass G u) :
    twinClass G u = twinClass G v := by
  ext w
  simp only [mem_twinClass_iff] at hv ⊢
  exact ⟨fun h x ↦ (hv x).symm.trans (h x), fun h x ↦ (hv x).trans (h x)⟩

private lemma disjoint_twinClass_of_notMem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (hv : v ∉ twinClass G u) :
    Disjoint (twinClass G u) (twinClass G v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  apply hv
  rw [twinClass_eq_of_mem hwu, ← twinClass_eq_of_mem hwv]
  exact mem_twinClass_self G v

private lemma not_adj_of_mem_twinClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u a b : V}
    (ha : a ∈ twinClass G u) (hb : b ∈ twinClass G u) : ¬ G.Adj a b := by
  rw [mem_twinClass_iff] at ha hb
  intro hadj
  exact G.loopless.irrefl b ((hb b).mp ((ha b).mpr hadj))

private lemma not_adj_between_twinClasses {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v a b : V}
    (huv : ¬ G.Adj u v) (ha : a ∈ twinClass G u) (hb : b ∈ twinClass G v) :
    ¬ G.Adj a b := by
  rw [mem_twinClass_iff] at ha hb
  intro hadj
  exact huv ((hb u).mpr ((ha b).mpr hadj).symm).symm

private noncomputable def twinUnion {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact twinClass G u ∪ twinClass G v

private lemma mem_twinUnion_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v x : V} :
    x ∈ twinUnion G u v ↔ x ∈ twinClass G u ∨ x ∈ twinClass G v := by
  classical
  simp [twinUnion]

private lemma twinUnion_comm {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    twinUnion G u v = twinUnion G v u := by
  ext x
  simp only [mem_twinUnion_iff, or_comm]

private noncomputable def collapseMap {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v w : V) (x : V) : V := by
  classical
  exact if x ∈ twinUnion G u v then w else x

private lemma collapseMap_eq_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v w x : V) (hx : x ∉ twinUnion G u v) :
    collapseMap G u v w x = x := by
  classical
  simp [collapseMap, hx]

private lemma collapseMap_eq_target {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v w x : V) (hx : x ∈ twinUnion G u v) :
    collapseMap G u v w x = w := by
  classical
  simp [collapseMap, hx]

private lemma collapseMap_comm {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v w : V) :
    collapseMap G u v w = collapseMap G v u w := by
  funext x
  classical
  simp only [collapseMap]
  have hiff : x ∈ twinUnion G u v ↔ x ∈ twinUnion G v u := by rw [twinUnion_comm]
  by_cases h1 : x ∈ twinUnion G u v
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

private lemma descFactorial_succ_mul_add_le {a b r : ℕ} (ha : 1 ≤ a) :
    a.descFactorial (r + 1) * (a + b) ≤ a * (a + b).descFactorial (r + 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Nat.succ_descFactorial_succ, Nat.succ_eq_add_one, Nat.add_right_comm a' 1 b,
    ← Nat.succ_eq_add_one (a' + b), Nat.succ_descFactorial_succ]
  have h1 : a'.descFactorial r ≤ (a' + b).descFactorial r :=
    Nat.descFactorial_le r (Nat.le_add_right a' b)
  calc (a' + 1) * a'.descFactorial r * (a' + b + 1)
      = (a' + 1) * (a' + b + 1) * a'.descFactorial r := by ring
    _ ≤ (a' + 1) * (a' + b + 1) * (a' + b).descFactorial r := Nat.mul_le_mul_left _ h1
    _ = (a' + 1) * ((a' + b + 1) * (a' + b).descFactorial r) := by ring

private lemma cliqueFree_comap_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hcf : G.CliqueFree k) (f : V → V) :
    (G.comap f).CliqueFree k := by
  classical
  intro t ht
  have hinj : Set.InjOn f (t : Set V) := fun x hx y hy hxy ↦ by
    by_contra hne
    have hadj : G.Adj (f x) (f y) := ht.isClique hx hy hne
    rw [hxy] at hadj
    exact G.loopless.irrefl _ hadj
  refine hcf (t.image f) ⟨?_, by rw [Finset.card_image_of_injOn hinj]; exact ht.card_eq⟩
  intro x hx y hy hne
  rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
  exact ht.isClique hx₀ hy₀ (fun h ↦ hne (congrArg f h))

private noncomputable def numTwinClasses {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).image (twinClass G)).card

private lemma numTwinClasses_comap_collapse_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (hv_notMem : v ∉ twinClass G u) :
    numTwinClasses (G.comap (collapseMap G u v v)) < numTwinClasses G := by
  classical
  let AB := twinUnion G u v
  let f := collapseMap G u v v
  let G' : SimpleGraph V := G.comap f
  have hv_mem : v ∈ AB := mem_twinUnion_iff.mpr (.inr (mem_twinClass_self G v))
  have hA_ne : twinClass G u ≠ twinClass G v :=
    fun h ↦ hv_notMem (h ▸ mem_twinClass_self G v)
  have hf_id : ∀ x ∉ AB, f x = x := collapseMap_eq_self G u v v
  have hf_AB : ∀ x ∈ AB, f x = v := collapseMap_eq_target G u v v
  have hmerge : ∀ x ∈ AB, twinClass G' x = twinClass G' v := by
    intro x hx
    ext z
    simp only [mem_twinClass_iff, G', comap_adj, hf_AB x hx, hf_AB v hv_mem]
  have hpres : ∀ x y : V, twinClass G x = twinClass G y → twinClass G' x = twinClass G' y := by
    intro x y hxy
    ext z
    simp only [mem_twinClass_iff, G', comap_adj]
    by_cases hx : x ∈ AB <;> by_cases hy : y ∈ AB
    · rw [hf_AB x hx, hf_AB y hy]
    · exfalso; apply hy
      rcases mem_twinUnion_iff.mp hx with hxA | hxB
      · apply mem_twinUnion_iff.mpr (.inl ?_)
        rw [twinClass_eq_of_mem hxA, hxy]; exact mem_twinClass_self G y
      · apply mem_twinUnion_iff.mpr (.inr ?_)
        rw [twinClass_eq_of_mem hxB, hxy]; exact mem_twinClass_self G y
    · exfalso; apply hx
      rcases mem_twinUnion_iff.mp hy with hyA | hyB
      · apply mem_twinUnion_iff.mpr (.inl ?_)
        rw [twinClass_eq_of_mem hyA, ← hxy]; exact mem_twinClass_self G x
      · apply mem_twinUnion_iff.mpr (.inr ?_)
        rw [twinClass_eq_of_mem hyB, ← hxy]; exact mem_twinClass_self G x
    · rw [hf_id x hx, hf_id y hy]
      refine forall_congr' fun w ↦ ?_
      have h1 := mem_twinClass_iff.mp (by rw [hxy]; exact mem_twinClass_self G y) (f w)
      rw [h1]
  let rep (C : Finset V) : V := if hC : C.Nonempty then hC.choose else u
  have hrep_mem : ∀ C : Finset V, C.Nonempty → rep C ∈ C := fun C hC ↦ by
    simp only [rep, hC, ↓reduceDIte]
    exact hC.choose_spec
  let g (C : Finset V) : Finset V := twinClass G' (rep C)
  have himg_sub : (Finset.univ : Finset V).image (twinClass G') ⊆
      (((Finset.univ : Finset V).image (twinClass G)).erase (twinClass G u)).image g := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨x, -, rfl⟩
    by_cases hxAB : x ∈ AB
    · refine Finset.mem_image.mpr ⟨twinClass G v, ?_, ?_⟩
      · exact Finset.mem_erase.mpr
          ⟨hA_ne.symm, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      · have hne : (twinClass G v).Nonempty := ⟨v, mem_twinClass_self G v⟩
        dsimp only [g]
        calc twinClass G' (rep (twinClass G v))
            = twinClass G' v :=
              hpres _ v (twinClass_eq_of_mem (hrep_mem (twinClass G v) hne)).symm
          _ = twinClass G' x := (hmerge x hxAB).symm
    · refine Finset.mem_image.mpr ⟨twinClass G x, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
        intro hEq
        apply hxAB
        apply mem_twinUnion_iff.mpr (.inl ?_)
        rw [← hEq]
        exact mem_twinClass_self G x
      · have hne : (twinClass G x).Nonempty := ⟨x, mem_twinClass_self G x⟩
        dsimp only [g]
        exact hpres _ x (twinClass_eq_of_mem (hrep_mem (twinClass G x) hne)).symm
  have hcard1 := Finset.card_le_card himg_sub
  have hcard2 := Finset.card_image_le
    (s := ((Finset.univ : Finset V).image (twinClass G)).erase (twinClass G u)) (f := g)
  have hmem_erase : twinClass G u ∈ (Finset.univ : Finset V).image (twinClass G) :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hcard3 := Finset.card_erase_of_mem hmem_erase
  have hpos : 0 < ((Finset.univ : Finset V).image (twinClass G)).card :=
    Finset.card_pos.mpr ⟨twinClass G u, hmem_erase⟩
  dsimp only [numTwinClasses]
  convert lt_of_le_of_lt (hcard1.trans hcard2) (by omega :
    (((Finset.univ : Finset V).image (twinClass G)).erase (twinClass G u)).card <
      ((Finset.univ : Finset V).image (twinClass G)).card)

private lemma card_avoid_eq_comap {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (AB : Finset V) (f : V → V) (hf : ∀ x ∉ AB, f x = x) :
    Nat.card {φ : {ψ : H →g G // Function.Injective ψ} // ∀ z, φ.val z ∉ AB} =
      Nat.card {φ : {ψ : H →g G.comap f // Function.Injective ψ} // ∀ z, φ.val z ∉ AB} :=
  Nat.card_congr
    { toFun := fun ⟨⟨φ, hinj⟩, hav⟩ ↦
        ⟨⟨{ toFun := φ
            map_rel' := fun {a b} hab ↦ by
              change G.Adj (f (φ a)) (f (φ b))
              rw [hf _ (hav a), hf _ (hav b)]
              exact φ.map_rel' hab }, hinj⟩, hav⟩
      invFun := fun ⟨⟨φ, hinj⟩, hav⟩ ↦
        ⟨⟨{ toFun := φ
            map_rel' := fun {a b} hab ↦ by
              have h1 : G.Adj (f (φ a)) (f (φ b)) := φ.map_rel' hab
              rwa [hf _ (hav a), hf _ (hav b)] at h1 }, hinj⟩, hav⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }

private lemma card_hom_eq_avoid_add_hit {V U : Type*} [Finite V] [Finite U]
    {G : SimpleGraph V} {H : SimpleGraph U} (AB : Finset V) :
    Nat.card {ψ : H →g G // Function.Injective ψ} =
      Nat.card {φ : {ψ : H →g G // Function.Injective ψ} // ∀ z, φ.val z ∉ AB} +
        Nat.card {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB} := by
  classical
  have hfinHom : Finite {ψ : H →g G // Function.Injective ψ} :=
    Finite.of_injective (fun φ ↦ (φ.val : U → V)) fun a b h ↦
      Subtype.ext (RelHom.ext (congrFun h))
  have : Finite {φ : {ψ : H →g G // Function.Injective ψ} // ∀ z, φ.val z ∉ AB} :=
    Subtype.finite
  have : Finite {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB} :=
    Subtype.finite
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun φ ↦
        if h : ∀ z, φ.val z ∉ AB then .inl ⟨φ, h⟩ else .inr ⟨φ, by push Not at h; exact h⟩
      invFun := fun x ↦ match x with | .inl y => y.val | .inr y => y.val
      left_inv := fun φ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨φ, h⟩ | ⟨φ, h⟩
        · simp [h]
        · have hnot : ¬ ∀ z, φ.val z ∉ AB := by push Not; exact h
          simp [hnot] }

private noncomputable def hitProj {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (AB : Finset V)
    (φ : {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB}) :
    Σ (S : Finset U), {z // z ∉ S} → {x : V // x ∉ AB} := by
  classical
  let S := Finset.univ.filter fun z ↦ φ.val.val z ∈ AB
  exact ⟨S, fun z ↦ ⟨φ.val.val z.val, by
    have hz := z.property
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hz⟩⟩

private lemma mem_hitProj_fst_iff {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (AB : Finset V)
    (φ : {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB})
    {K : Σ (S : Finset U), {z // z ∉ S} → {x : V // x ∉ AB}}
    (h : hitProj AB φ = K) (z : U) : z ∈ K.1 ↔ φ.val.val z ∈ AB := by
  subst h
  classical
  simp [hitProj]

private lemma hitProj_snd_val {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (AB : Finset V)
    (φ : {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB})
    {K : Σ (S : Finset U), {z // z ∉ S} → {x : V // x ∉ AB}}
    (h : hitProj AB φ = K) (z : U) (hz : z ∉ K.1) :
    (K.2 ⟨z, hz⟩).val = φ.val.val z := by
  subst h
  rfl

private lemma hitProj_eq_of {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} {AB : Finset V}
    {φ : {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB}}
    {K : Σ (S : Finset U), {z // z ∉ S} → {x : V // x ∉ AB}}
    (hmem : ∀ z, φ.val.val z ∈ AB ↔ z ∈ K.1)
    (hval : ∀ z : {z // z ∉ K.1}, φ.val.val z.val = (K.2 z).val) :
    hitProj AB φ = K := by
  rcases K with ⟨S, g⟩
  dsimp only at hmem hval
  have hS : (hitProj AB φ).1 = S := by
    ext z
    classical
    simp only [hitProj, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem z
  have hsub : ∀ {S₀ S₁ : Finset U} (h : S₀ = S₁)
      {z₁ : {z // z ∉ S₀}} {z₂ : {z // z ∉ S₁}}, z₁ ≍ z₂ → z₁.val = z₂.val := by
    rintro S₀ _ rfl ⟨a, _⟩ ⟨b, _⟩ h
    exact congrArg Subtype.val (eq_of_heq h)
  refine Sigma.ext hS (Function.hfunext (by rw [hS]) fun z₁ z₂ hz ↦ ?_)
  exact heq_of_eq (Subtype.ext (by
    change φ.val.val z₁.val = (g z₂).val
    rw [hsub hS hz, hval z₂]))

private lemma card_hit_eq_sum_fiber {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph U) (AB : Finset V) :
    Nat.card {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB} =
      ∑ K : Σ (S : Finset U), {z // z ∉ S} → {x : V // x ∉ AB},
        Nat.card {φ : {φ : {ψ : H →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB} //
          hitProj AB φ = K} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun φ ↦ ⟨hitProj AB φ, ⟨φ, rfl⟩⟩
      invFun := fun ⟨_, ⟨φ, _⟩⟩ ↦ φ
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨K, ⟨φ, hφ⟩⟩ ↦ by subst hφ; rfl }

private def ValidKey {V : Type*} {k : ℕ} (G : SimpleGraph V) (s : Fin k → ℕ)
    (AB : Finset V) (w : V)
    (K : Σ (S : Finset (Σ i : Fin k, Fin (s i))), {z // z ∉ S} → {x : V // x ∉ AB}) : Prop :=
  K.1.Nonempty ∧ (∀ z₁ ∈ K.1, ∀ z₂ ∈ K.1, z₁.1 = z₂.1) ∧
  (∀ z₁ z₂ : {z // z ∉ K.1}, (PartGraph s).Adj z₁.val z₂.val → G.Adj (K.2 z₁).val (K.2 z₂).val) ∧
  Function.Injective K.2 ∧
  (∀ z : {z // z ∉ K.1}, (∃ y ∈ K.1, (PartGraph s).Adj y z.val) → G.Adj w (K.2 z).val)

private lemma card_hit_comap_fiber_ge
    {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) (AB : Finset V) (w : V)
    (f : V → V) (hf_in : ∀ x ∈ AB, f x = w) (hf_out : ∀ x ∉ AB, f x = x)
    (K : Σ (S : Finset (Σ i : Fin k, Fin (s i))), {z // z ∉ S} → {x : V // x ∉ AB})
    (hV : ValidKey G s AB w K) :
    AB.card.descFactorial K.1.card ≤
      Nat.card {φ : {φ : {ψ : PartGraph s →g G.comap f // Function.Injective ψ} //
        ∃ z, φ.val z ∈ AB} // hitProj AB φ = K} := by
  classical
  rcases hV with ⟨hne, hpart, hout1, hout2, hPw⟩
  have hfinHom : Finite (PartGraph s →g G.comap f) :=
    Finite.of_injective (fun ψ ↦ (ψ : (Σ i : Fin k, Fin (s i)) → V)) DFunLike.coe_injective
  have : Finite {ψ : PartGraph s →g G.comap f // Function.Injective ψ} := Subtype.finite
  have : Finite {φ : {ψ : PartGraph s →g G.comap f // Function.Injective ψ} //
      ∃ z, φ.val z ∈ AB} := Subtype.finite
  have : Finite {φ : {φ : {ψ : PartGraph s →g G.comap f // Function.Injective ψ} //
      ∃ z, φ.val z ∈ AB} // hitProj AB φ = K} := Subtype.finite
  rw [← Fintype.card_coe AB, ← Fintype.card_coe K.1, ← Fintype.card_embedding_eq,
    ← Nat.card_eq_fintype_card]
  let fromEmb : (K.1 ↪ AB) →
      {φ : {φ : {ψ : PartGraph s →g G.comap f // Function.Injective ψ} // ∃ z, φ.val z ∈ AB} //
        hitProj AB φ = K} := fun g ↦
    let fn (z : Σ i : Fin k, Fin (s i)) : V :=
      if hz : z ∈ K.1 then (g ⟨z, hz⟩).val else (K.2 ⟨z, hz⟩).val
    have hfn_mem : ∀ z, fn z ∈ AB ↔ z ∈ K.1 := fun z ↦ by
      by_cases hz' : z ∈ K.1
      · simp [fn, hz', (g ⟨z, hz'⟩).property]
      · simp [fn, hz', (K.2 ⟨z, hz'⟩).property]
    have hf_fn : ∀ z, f (fn z) = if hz : z ∈ K.1 then w else (K.2 ⟨z, hz⟩).val := by
      intro z
      by_cases hz' : z ∈ K.1
      · simp only [hz', ↓reduceDIte]
        exact hf_in (fn z) ((hfn_mem z).mpr hz')
      · simp only [hz', ↓reduceDIte, fn]
        exact hf_out _ (K.2 ⟨z, hz'⟩).property
    let hhom : PartGraph s →g G.comap f :=
      { toFun := fn
        map_rel' := fun {a b} hab ↦ by
          change G.Adj (f (fn a)) (f (fn b))
          rw [hf_fn a, hf_fn b]
          by_cases ha : a ∈ K.1 <;> by_cases hb : b ∈ K.1 <;> simp only [ha, hb, ↓reduceDIte]
          · exfalso; exact hab (hpart a ha b hb)
          · exact hPw ⟨b, hb⟩ ⟨a, ha, hab⟩
          · exact (hPw ⟨a, ha⟩ ⟨b, hb, hab.symm⟩).symm
          · exact hout1 ⟨a, ha⟩ ⟨b, hb⟩ hab }
    have hinj : Function.Injective (hhom : (Σ i : Fin k, Fin (s i)) → V) := fun a b hEq ↦ by
      change fn a = fn b at hEq
      by_cases ha : a ∈ K.1 <;> by_cases hb : b ∈ K.1
      · simp only [fn, ha, hb, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (g.inj' (Subtype.ext hEq))
      · exfalso; have h1 := (hfn_mem a).mpr ha; rw [hEq, hfn_mem] at h1; exact hb h1
      · exfalso; have h1 := (hfn_mem b).mpr hb; rw [← hEq, hfn_mem] at h1; exact ha h1
      · simp only [fn, ha, hb, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (hout2 (Subtype.ext hEq))
    ⟨⟨⟨hhom, hinj⟩, ⟨hne.choose, (hfn_mem hne.choose).mpr hne.choose_spec⟩⟩,
      hitProj_eq_of hfn_mem (fun z ↦ by
        change fn z.val = (K.2 z).val
        simp [fn, z.property])⟩
  have hinj_fromEmb : Function.Injective fromEmb := fun g₁ g₂ hEq ↦ by
    ext w'
    have hfn_eq := congrArg
      (fun x : {φ : {φ : {ψ : PartGraph s →g G.comap f // Function.Injective ψ} //
        ∃ z, φ.val z ∈ AB} // hitProj AB φ = K} ↦ x.val.val.val w'.val) hEq
    change (if hz : w'.val ∈ K.1 then (g₁ ⟨w'.val, hz⟩).val else (K.2 ⟨w'.val, hz⟩).val) =
      (if hz : w'.val ∈ K.1 then (g₂ ⟨w'.val, hz⟩).val else (K.2 ⟨w'.val, hz⟩).val) at hfn_eq
    simp only [w'.property, ↓reduceDIte] at hfn_eq
    exact hfn_eq
  exact Nat.card_le_card_of_injective fromEmb hinj_fromEmb

private lemma card_hit_fiber_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ)
    {u v : V} (huv_nadj : ¬ G.Adj u v)
    (K : Σ (S : Finset (Σ i : Fin k, Fin (s i))),
      {z // z ∉ S} → {x : V // x ∉ twinUnion G u v}) :
    let A := twinClass G u
    let B := twinClass G v
    let AB := twinUnion G u v
    let N := Nat.card {φ : {φ : {ψ : PartGraph s →g G // Function.Injective ψ} //
      ∃ z, φ.val z ∈ AB} // hitProj AB φ = K}
    (ValidKey G s AB u K ∧ ValidKey G s AB v K → N ≤ AB.card.descFactorial K.1.card) ∧
    (ValidKey G s AB u K ∧ ¬ ValidKey G s AB v K → N ≤ A.card.descFactorial K.1.card) ∧
    (¬ ValidKey G s AB u K ∧ ValidKey G s AB v K → N ≤ B.card.descFactorial K.1.card) ∧
    (¬ ValidKey G s AB u K ∧ ¬ ValidKey G s AB v K → N = 0) := by
  classical
  intro A B AB N
  have hAB_indep : ∀ x ∈ AB, ∀ y ∈ AB, ¬ G.Adj x y := by
    intro x hx y hy
    rcases mem_twinUnion_iff.mp hx with hxA | hxB <;>
    rcases mem_twinUnion_iff.mp hy with hyA | hyB
    · exact not_adj_of_mem_twinClass hxA hyA
    · exact not_adj_between_twinClasses huv_nadj hxA hyB
    · exact fun h ↦ not_adj_between_twinClasses huv_nadj hyA hxB h.symm
    · exact not_adj_of_mem_twinClass hxB hyB
  let mkInj {T : Finset V}
      (hmem : ∀ φ : {φ : {ψ : PartGraph s →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB},
        hitProj AB φ = K → ∀ w ∈ K.1, φ.val.val w ∈ T) :
      N ≤ T.card.descFactorial K.1.card := by
    let toEmb : {φ : {φ : {ψ : PartGraph s →g G // Function.Injective ψ} //
        ∃ z, φ.val z ∈ AB} // hitProj AB φ = K} → (K.1 ↪ T) := fun ⟨φ, hφ⟩ ↦
      { toFun := fun w ↦ ⟨φ.val.val w.val, hmem φ hφ w.val w.property⟩
        inj' := fun w₁ w₂ hEq ↦ Subtype.ext (φ.val.property (congrArg Subtype.val hEq)) }
    have hinj : Function.Injective toEmb := by
      rintro ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ hEq
      refine Subtype.ext (Subtype.ext (Subtype.ext (RelHom.ext fun z ↦ ?_)))
      by_cases hz : z ∈ K.1
      · exact congrArg Subtype.val (congrArg (fun e : K.1 ↪ T ↦ e ⟨z, hz⟩) hEq)
      · exact (hitProj_snd_val AB φ₁ hφ₁ z hz).symm.trans (hitProj_snd_val AB φ₂ hφ₂ z hz)
    rw [← Fintype.card_coe T, ← Fintype.card_coe K.1, ← Fintype.card_embedding_eq,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective toEmb hinj
  have hcheck : ∀ (w₀ : V)
      (φ : {φ : {ψ : PartGraph s →g G // Function.Injective ψ} // ∃ z, φ.val z ∈ AB})
      (hφ : hitProj AB φ = K) (w : Σ i : Fin k, Fin (s i)) (hw : w ∈ K.1)
      (hwT : φ.val.val w ∈ twinClass G w₀)
      (hPart : ∀ z₁ ∈ K.1, ∀ z₂ ∈ K.1, z₁.1 = z₂.1),
      ∀ z : {z // z ∉ K.1}, (∃ y ∈ K.1, (PartGraph s).Adj y z.val) → G.Adj w₀ (K.2 z).val := by
    intro w₀ φ hφ w hw hwT hPart z ⟨y₀, hy₀, hadj⟩
    have hy_part : y₀.1 = w.1 := hPart y₀ hy₀ w hw
    have hadj_wz : (PartGraph s).Adj w z.val := by
      rw [partGraph_adj_iff] at hadj ⊢; exact hy_part ▸ hadj
    have hz_eq := hitProj_snd_val AB φ hφ z.val z.property
    have hGadj : G.Adj (φ.val.val w) (K.2 z).val := hz_eq ▸ φ.val.val.map_rel' hadj_wz
    exact (mem_twinClass_iff.mp hwT (K.2 z).val).mpr hGadj
  refine ⟨fun ⟨hA, _⟩ ↦ ?_, fun ⟨hA, hnB⟩ ↦ ?_, fun ⟨hnA, hB⟩ ↦ ?_, fun ⟨hnA, hnB⟩ ↦ ?_⟩
  · exact mkInj fun φ hφ w hw ↦ (mem_hitProj_fst_iff AB φ hφ w).mp hw
  · refine mkInj fun φ hφ w hw ↦ ?_
    rcases mem_twinUnion_iff.mp ((mem_hitProj_fst_iff AB φ hφ w).mp hw) with hwA | hwB
    · exact hwA
    · exact absurd (hcheck v φ hφ w hw hwB hA.2.1)
        (fun h ↦ hnB ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, h⟩)
  · refine mkInj fun φ hφ w hw ↦ ?_
    rcases mem_twinUnion_iff.mp ((mem_hitProj_fst_iff AB φ hφ w).mp hw) with hwA | hwB
    · exact absurd (hcheck u φ hφ w hw hwA hB.2.1)
        (fun h ↦ hnA ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, h⟩)
    · exact hwB
  · have hemp : IsEmpty {φ : {φ : {ψ : PartGraph s →g G // Function.Injective ψ} //
        ∃ z, φ.val z ∈ AB} // hitProj AB φ = K} := ⟨fun ⟨φ, hφ⟩ ↦ by
      have hne : K.1.Nonempty := by
        obtain ⟨z, hz⟩ := φ.property
        exact ⟨z, (mem_hitProj_fst_iff AB φ hφ z).mpr hz⟩
      have hpart : ∀ z₁ ∈ K.1, ∀ z₂ ∈ K.1, z₁.1 = z₂.1 := by
        intro z₁ hz₁ z₂ hz₂
        by_contra hne_part
        have h1 : φ.val.val z₁ ∈ AB := (mem_hitProj_fst_iff AB φ hφ z₁).mp hz₁
        have h2 : φ.val.val z₂ ∈ AB := (mem_hitProj_fst_iff AB φ hφ z₂).mp hz₂
        exact hAB_indep _ h1 _ h2 (φ.val.val.map_rel' hne_part)
      have hout1 : ∀ z₁ z₂ : {z // z ∉ K.1},
          (PartGraph s).Adj z₁.val z₂.val → G.Adj (K.2 z₁).val (K.2 z₂).val := by
        intro z₁ z₂ hadj
        rw [hitProj_snd_val AB φ hφ z₁.val z₁.property, hitProj_snd_val AB φ hφ z₂.val z₂.property]
        exact φ.val.val.map_rel' hadj
      have hout2 : Function.Injective K.2 := fun z₁ z₂ hEq ↦ by
        have h1 := hitProj_snd_val AB φ hφ z₁.val z₁.property
        have h2 := hitProj_snd_val AB φ hφ z₂.val z₂.property
        exact Subtype.ext (φ.val.property (h1.symm.trans ((congrArg Subtype.val hEq).trans h2)))
      obtain ⟨w, hw⟩ := hne
      rcases mem_twinUnion_iff.mp ((mem_hitProj_fst_iff AB φ hφ w).mp hw) with hwA | hwB
      · exact hnA ⟨⟨w, hw⟩, hpart, hout1, hout2, hcheck u φ hφ w hw hwA hpart⟩
      · exact hnB ⟨⟨w, hw⟩, hpart, hout1, hout2, hcheck v φ hφ w hw hwB hpart⟩⟩
    exact Nat.card_of_isEmpty

private lemma zykov_clone_step_labelledCopyCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ)
    {u v : V} (huv_nadj : ¬ G.Adj u v) (hv_notMem : v ∉ twinClass G u) :
    G.labelledCopyCount (PartGraph s) ≤
      max ((G.comap (collapseMap G u v v)).labelledCopyCount (PartGraph s))
          ((G.comap (collapseMap G u v u)).labelledCopyCount (PartGraph s)) := by
  classical
  let A := twinClass G u
  let B := twinClass G v
  let AB := twinUnion G u v
  let fB := collapseMap G u v v
  let fA := collapseMap G u v u
  rw [← card_injective_hom_eq_labelledCopyCount, ← card_injective_hom_eq_labelledCopyCount,
    ← card_injective_hom_eq_labelledCopyCount]
  have hAB_disj : Disjoint A B := disjoint_twinClass_of_notMem hv_notMem
  have huA : u ∈ A := mem_twinClass_self G u
  have hvB : v ∈ B := mem_twinClass_self G v
  have hAB_card : AB.card = A.card + B.card := by
    have hEq : AB = A ∪ B := by ext x; simp [AB, mem_twinUnion_iff, A, B]
    rw [hEq, Finset.card_union_of_disjoint hAB_disj]
  have hfB_out : ∀ x ∉ AB, fB x = x := collapseMap_eq_self G u v v
  have hfA_out : ∀ x ∉ AB, fA x = x := collapseMap_eq_self G u v u
  have hAvoid_GB := card_avoid_eq_comap (G := G) (H := PartGraph s) AB fB hfB_out
  have hAvoid_GA := card_avoid_eq_comap (G := G) (H := PartGraph s) AB fA hfA_out
  rw [card_hom_eq_avoid_add_hit (G := G) (H := PartGraph s) AB,
    card_hom_eq_avoid_add_hit (G := G.comap fB) (H := PartGraph s) AB,
    card_hom_eq_avoid_add_hit (G := G.comap fA) (H := PartGraph s) AB,
    ← hAvoid_GB, ← hAvoid_GA, Nat.add_max_add_left]
  refine Nat.add_le_add_left ?_ _
  let Key := Σ (S : Finset (Σ i : Fin k, Fin (s i))), {z // z ∉ S} → {x : V // x ∉ AB}
  rw [card_hit_eq_sum_fiber G (PartGraph s) AB,
    card_hit_eq_sum_fiber (G.comap fB) (PartGraph s) AB,
    card_hit_eq_sum_fiber (G.comap fA) (PartGraph s) AB]
  let FG (K : Key) : ℕ := Nat.card {φ : {φ : {ψ : PartGraph s →g G //
    Function.Injective ψ} // ∃ z, φ.val z ∈ AB} // hitProj AB φ = K}
  let FGB (K : Key) : ℕ := Nat.card {φ : {φ : {ψ : PartGraph s →g G.comap fB //
    Function.Injective ψ} // ∃ z, φ.val z ∈ AB} // hitProj AB φ = K}
  let FGA (K : Key) : ℕ := Nat.card {φ : {φ : {ψ : PartGraph s →g G.comap fA //
    Function.Injective ψ} // ∃ z, φ.val z ∈ AB} // hitProj AB φ = K}
  change ∑ K : Key, FG K ≤ max (∑ K : Key, FGB K) (∑ K : Key, FGA K)
  let W11 := ∑ K : Key, if ValidKey G s AB u K ∧ ValidKey G s AB v K
    then AB.card.descFactorial K.1.card else 0
  let W10_G := ∑ K : Key, if ValidKey G s AB u K ∧ ¬ ValidKey G s AB v K
    then A.card.descFactorial K.1.card else 0
  let W01_G := ∑ K : Key, if ¬ ValidKey G s AB u K ∧ ValidKey G s AB v K
    then B.card.descFactorial K.1.card else 0
  let W10_A := ∑ K : Key, if ValidKey G s AB u K ∧ ¬ ValidKey G s AB v K
    then AB.card.descFactorial K.1.card else 0
  let W01_B := ∑ K : Key, if ¬ ValidKey G s AB u K ∧ ValidKey G s AB v K
    then AB.card.descFactorial K.1.card else 0
  have hHitG_le : ∑ K : Key, FG K ≤ W11 + W10_G + W01_G := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    obtain ⟨h11, h10, h01, h00⟩ := card_hit_fiber_le G s huv_nadj K
    by_cases hVA : ValidKey G s AB u K <;> by_cases hVB : ValidKey G s AB v K <;>
    simp only [hVA, hVB, and_self, not_true_eq_false, false_and, and_false, not_false_eq_true,
      ↓reduceIte, add_zero, zero_add]
    · exact h11 ⟨hVA, hVB⟩
    · exact h10 ⟨hVA, hVB⟩
    · exact h01 ⟨hVA, hVB⟩
    · exact Nat.le_of_eq (h00 ⟨hVA, hVB⟩)
  have hHitGB_ge : W11 + W01_B ≤ ∑ K : Key, FGB K := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    by_cases hVA : ValidKey G s AB u K <;> by_cases hVB : ValidKey G s AB v K <;>
    simp only [hVA, hVB, and_self, not_true_eq_false, false_and, and_false, not_false_eq_true,
      ↓reduceIte, add_zero, zero_add]
    · exact card_hit_comap_fiber_ge G s AB v fB (collapseMap_eq_target G u v v) hfB_out K hVB
    · exact Nat.zero_le _
    · exact card_hit_comap_fiber_ge G s AB v fB (collapseMap_eq_target G u v v) hfB_out K hVB
    · exact Nat.zero_le _
  have hHitGA_ge : W11 + W10_A ≤ ∑ K : Key, FGA K := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    by_cases hVA : ValidKey G s AB u K <;> by_cases hVB : ValidKey G s AB v K <;>
    simp only [hVA, hVB, and_self, not_true_eq_false, false_and, and_false, not_false_eq_true,
      ↓reduceIte, add_zero, zero_add]
    · exact card_hit_comap_fiber_ge G s AB u fA (collapseMap_eq_target G u v u) hfA_out K hVA
    · exact card_hit_comap_fiber_ge G s AB u fA (collapseMap_eq_target G u v u) hfA_out K hVA
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hvB⟩
  have hW10_ratio : W10_G * AB.card ≤ A.card * W10_A := by
    dsimp only [W10_G, W10_A]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    by_cases h : ValidKey G s AB u K ∧ ¬ ValidKey G s AB v K
    · simp only [h, hAB_card]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h.1.1)
      rw [hr]
      exact descFactorial_succ_mul_add_le hA_pos
    · simp [h]
  have hW01_ratio : W01_G * AB.card ≤ B.card * W01_B := by
    dsimp only [W01_G, W01_B]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    by_cases h : ¬ ValidKey G s AB u K ∧ ValidKey G s AB v K
    · simp only [h, hAB_card]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h.2.1)
      rw [hr, add_comm A.card B.card]
      exact descFactorial_succ_mul_add_le hB_pos
    · simp [h]
  have hAB_pos : 0 < AB.card := by omega
  have hcross : W10_G + W01_G ≤ max W10_A W01_B := by
    have hmul : (W10_G + W01_G) * AB.card ≤ max W10_A W01_B * AB.card := by
      have h1 : W10_A ≤ max W10_A W01_B := le_max_left _ _
      have h2 : W01_B ≤ max W10_A W01_B := le_max_right _ _
      calc (W10_G + W01_G) * AB.card
          = W10_G * AB.card + W01_G * AB.card := by ring
        _ ≤ A.card * W10_A + B.card * W01_B := add_le_add hW10_ratio hW01_ratio
        _ ≤ A.card * max W10_A W01_B + B.card * max W10_A W01_B :=
            add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = max W10_A W01_B * (A.card + B.card) := by ring
        _ = max W10_A W01_B * AB.card := by rw [hAB_card]
    exact Nat.le_of_mul_le_mul_right hmul hAB_pos
  have h1 : W11 + max W10_A W01_B = max (W11 + W10_A) (W11 + W01_B) :=
    (Nat.add_max_add_left W11 W10_A W01_B).symm
  have h2 : max (W11 + W10_A) (W11 + W01_B) ≤ max (∑ K : Key, FGA K) (∑ K : Key, FGB K) :=
    max_le_max hHitGA_ge hHitGB_ge
  rw [max_comm] at h2
  omega

private lemma exists_partGraph_of_isCompleteMultipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcm : G.IsCompleteMultipartite)
    {k : ℕ} (hcf : G.CliqueFree (k + 1)) :
    ∃ n : Fin k → ℕ, (∑ i : Fin k, n i = Fintype.card V) ∧ Nonempty (G ↪g PartGraph n) := by
  classical
  let Classes := (Finset.univ : Finset V).image (twinClass G)
  have hadj_classes : ∀ C₁ ∈ Classes, ∀ C₂ ∈ Classes, C₁ ≠ C₂ →
      ∀ x ∈ C₁, ∀ y ∈ C₂, G.Adj x y := by
    intro C₁ hC₁ C₂ hC₂ hne x hx y hy
    rcases Finset.mem_image.mp hC₁ with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v, -, rfl⟩
    by_contra hnadj
    have huv_nadj : ¬ G.Adj u v := fun h ↦
      hnadj ((mem_twinClass_iff.mp hy x).mp ((mem_twinClass_iff.mp hx v).mp h).symm).symm
    have hsame : ∀ w : V, G.Adj u w ↔ G.Adj v w := fun w ↦
      ⟨fun huw ↦ by_contra fun hnvw ↦ hcm.trans _ _ _ huv_nadj hnvw huw,
       fun hvw ↦ by_contra fun hnuw ↦ hcm.trans _ _ _ (fun h ↦ huv_nadj h.symm) hnuw hvw⟩
    apply hne
    ext z
    simp only [mem_twinClass_iff]
    exact ⟨fun h x' ↦ (hsame x').symm.trans (h x'), fun h x' ↦ (hsame x').trans (h x')⟩
  have hClasses_le : Classes.card ≤ k := by
    by_contra hgt
    push Not at hgt
    have hge : k + 1 ≤ Classes.card := hgt
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
    have hS_ne : ∀ C ∈ S, C.Nonempty := fun C hC ↦ by
      rcases Finset.mem_image.mp (hS_sub hC) with ⟨u, -, rfl⟩
      exact ⟨u, mem_twinClass_self G u⟩
    let rep (C : S) : V := (hS_ne C.val C.property).choose
    have hrep_mem (C : S) : rep C ∈ C.val := (hS_ne C.val C.property).choose_spec
    have hrep_inj : Function.Injective rep := fun C₁ C₂ hEq ↦ by
      by_contra hne
      have hadj := hadj_classes C₁.val (hS_sub C₁.property) C₂.val (hS_sub C₂.property)
        (Subtype.coe_ne_coe.mpr hne) (rep C₁) (hrep_mem C₁) (rep C₂) (hrep_mem C₂)
      rw [hEq] at hadj
      exact G.loopless.irrefl _ hadj
    let T := (Finset.univ : Finset S).image rep
    refine hcf T ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨C₁, -, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨C₂, -, rfl⟩
      have hne : C₁ ≠ C₂ := fun h ↦ hxy (congrArg rep h)
      exact hadj_classes C₁.val (hS_sub C₁.property) C₂.val (hS_sub C₂.property)
        (Subtype.coe_ne_coe.mpr hne) (rep C₁) (hrep_mem C₁) (rep C₂) (hrep_mem C₂)
    · rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ hrep_inj h), Finset.card_univ,
        Fintype.card_coe, hS_card]
  obtain ⟨embC⟩ := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hClasses_le :
      Fintype.card Classes ≤ Fintype.card (Fin k))
  let n (i : Fin k) : ℕ :=
    if h : ∃ C : Classes, embC C = i then h.choose.val.card else 0
  have hn_eq : ∀ C : Classes, n (embC C) = C.val.card := fun C ↦ by
    dsimp only [n]
    split_ifs with hex
    · have hC' : hex.choose = C := embC.injective hex.choose_spec
      rw [hC']
    · exact absurd ⟨C, rfl⟩ hex
  have hn_sum : ∑ i : Fin k, n i = Fintype.card V := by
    have hsplit : ∑ i : Fin k, n i =
        ∑ i ∈ Finset.univ.image embC, n i + ∑ i ∈ Finset.univ \ Finset.univ.image embC, n i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hzero : ∑ i ∈ Finset.univ \ Finset.univ.image embC, n i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ ∃ C : Classes, embC C = i := by
        rintro ⟨C, rfl⟩
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨C, Finset.mem_univ C, rfl⟩)
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hsplit, hzero, add_zero, Finset.sum_image (fun a _ b _ h ↦ embC.injective h)]
    simp_rw [hn_eq]
    rw [Finset.sum_coe_sort Classes (fun C ↦ C.card)]
    have hpart : (Finset.univ : Finset V) = Classes.biUnion id := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Classes, Finset.mem_image]
      exact ⟨fun _ ↦ ⟨twinClass G x, ⟨x, Finset.mem_univ x, rfl⟩, mem_twinClass_self G x⟩,
        fun _ ↦ Finset.mem_univ _⟩
    have hdisj_part : (Classes : Set (Finset V)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨u, -, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v, -, rfl⟩
      refine disjoint_twinClass_of_notMem fun hv ↦ hne (twinClass_eq_of_mem hv)
    have hcard_univ : (Finset.univ : Finset V).card = ∑ C ∈ Classes, C.card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj_part
    rw [← hcard_univ, Finset.card_univ]
  refine ⟨n, hn_sum, ?_⟩
  let clsOf (x : V) : Classes := ⟨twinClass G x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  let equivClass (C : Classes) : C.val ≃ Fin (n (embC C)) :=
    (Fintype.equivFin C.val).trans (finCongr (by rw [Fintype.card_coe, hn_eq C]))
  have hinj_cls : ∀ (C₁ C₂ : Classes) (hC : C₁ = C₂) (a : C₁.val) (b : C₂.val),
      (equivClass C₁ a).val = (equivClass C₂ b).val → a.val = b.val := by
    intro C₁ C₂ hC a b hval
    subst hC
    exact congrArg Subtype.val ((equivClass C₁).injective (Fin.ext hval))
  refine ⟨
    { toFun := fun x ↦ ⟨embC (clsOf x), equivClass (clsOf x) ⟨x, mem_twinClass_self G x⟩⟩
      inj' := fun x y hEq ↦ by
        have hcls : clsOf x = clsOf y := embC.injective (congrArg Sigma.fst hEq)
        have hsnd := Sigma.ext_iff.mp hEq |>.2
        rw [Fin.heq_ext_iff (congrArg (fun i ↦ n i) (congrArg Sigma.fst hEq))] at hsnd
        exact hinj_cls (clsOf x) (clsOf y) hcls ⟨x, mem_twinClass_self G x⟩
          ⟨y, mem_twinClass_self G y⟩ hsnd
      map_rel_iff' := fun {x y} ↦ by
        simp only [PartGraph, completeMultipartiteGraph, comap_adj]
        constructor
        · intro hne
          have hcls_ne : (clsOf x).val ≠ (clsOf y).val :=
            fun h ↦ hne (congrArg embC (Subtype.ext h))
          exact hadj_classes _ (clsOf x).property _ (clsOf y).property hcls_ne
            x (mem_twinClass_self G x) y (mem_twinClass_self G y)
        · intro hadj hemb
          have hcls_eq : (clsOf x).val = (clsOf y).val :=
            congrArg Subtype.val (embC.injective hemb)
          have hy_mem : y ∈ twinClass G x := by
            change y ∈ (clsOf x).val; rw [hcls_eq]; exact mem_twinClass_self G y
          exact not_adj_of_mem_twinClass (mem_twinClass_self G x) hy_mem hadj }⟩

private lemma labelledCopyCount_le_of_embedding {V W U : Type*} [Fintype V] [Fintype W]
    [Fintype U] {G : SimpleGraph V} {G' : SimpleGraph W} (H : SimpleGraph U)
    (emb : G ↪g G') :
    G.labelledCopyCount H ≤ G'.labelledCopyCount H := by
  rw [← card_injective_hom_eq_labelledCopyCount, ← card_injective_hom_eq_labelledCopyCount]
  let f : {ψ : H →g G // Function.Injective ψ} → {ψ : H →g G' // Function.Injective ψ} :=
    fun φ ↦ ⟨emb.toHom.comp φ.val, emb.injective.comp φ.property⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨φ₁, hi₁⟩ ⟨φ₂, hi₂⟩ hEq
    refine Subtype.ext (RelHom.ext fun z ↦ emb.injective ?_)
    exact congrArg (fun x : {ψ : H →g G' // Function.Injective ψ} ↦ x.val z) hEq
  exact Nat.card_le_card_of_injective f hf_inj

private lemma zykov_symmetrization_aux {V : Type*} [Fintype V]
    {k : ℕ} (s : Fin k → ℕ) :
    ∀ (m : ℕ) (G : SimpleGraph V),
      numTwinClasses G ≤ m → G.CliqueFree (k + 1) →
      ∃ n : Fin k → ℕ, (∑ i : Fin k, n i = Fintype.card V) ∧
        G.labelledCopyCount (PartGraph s) ≤ (PartGraph n).labelledCopyCount (PartGraph s) := by
  classical
  intro m
  induction m with
  | zero =>
    intro G hm hcf
    have hcm : G.IsCompleteMultipartite := by
      by_contra hncm
      obtain ⟨_, w₁, _, _, _, _⟩ :=
        SimpleGraph.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hncm
      have hpos : 0 < numTwinClasses G :=
        Finset.card_pos.mpr ⟨twinClass G w₁, Finset.mem_image.mpr ⟨w₁, Finset.mem_univ w₁, rfl⟩⟩
      omega
    obtain ⟨n, hn_sum, ⟨emb⟩⟩ := exists_partGraph_of_isCompleteMultipartite G hcm hcf
    exact ⟨n, hn_sum, labelledCopyCount_le_of_embedding (PartGraph s) emb⟩
  | succ r ih =>
    intro G hm hcf
    by_cases hcm : G.IsCompleteMultipartite
    · obtain ⟨n, hn_sum, ⟨emb⟩⟩ := exists_partGraph_of_isCompleteMultipartite G hcm hcf
      exact ⟨n, hn_sum, labelledCopyCount_le_of_embedding (PartGraph s) emb⟩
    · obtain ⟨v, w₁, w₂, hw₁w₂, hnvw₁, hnvw₂⟩ :=
        SimpleGraph.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hcm
      have hw₁_notMem : w₁ ∉ twinClass G v := by
        rw [mem_twinClass_iff]
        intro hall
        exact hnvw₂ ((hall w₂).mpr hw₁w₂)
      have hv_notMem : v ∉ twinClass G w₁ := fun h ↦
        hw₁_notMem (twinClass_eq_of_mem h ▸ mem_twinClass_self G w₁)
      have hstep := zykov_clone_step_labelledCopyCount G s hnvw₁ hw₁_notMem
      let fB := collapseMap G v w₁ w₁
      let fA := collapseMap G v w₁ v
      rcases le_total ((G.comap fB).labelledCopyCount (PartGraph s))
          ((G.comap fA).labelledCopyCount (PartGraph s)) with hle | hle
      · have hlt : numTwinClasses (G.comap fA) < numTwinClasses G := by
          change numTwinClasses (G.comap (collapseMap G v w₁ v)) < numTwinClasses G
          rw [collapseMap_comm]
          exact numTwinClasses_comap_collapse_lt G hv_notMem
        obtain ⟨n, hn_sum, hIH⟩ := ih (G.comap fA) (by omega)
          (cliqueFree_comap_of_cliqueFree hcf fA)
        exact ⟨n, hn_sum, hstep.trans ((max_eq_right hle).le.trans hIH)⟩
      · have hlt : numTwinClasses (G.comap fB) < numTwinClasses G :=
          numTwinClasses_comap_collapse_lt G hw₁_notMem
        obtain ⟨n, hn_sum, hIH⟩ := ih (G.comap fB) (by omega)
          (cliqueFree_comap_of_cliqueFree hcf fB)
        exact ⟨n, hn_sum, hstep.trans ((max_eq_left hle).le.trans hIH)⟩

/-- **Zykov symmetrization for complete multipartite graphs.** For every `K_{k+1}`-free finite
graph `G` and every complete `k`-partite graph `H`, there exist part sizes `n_1, ..., n_k`
summing to `|V(G)|` such that `G` has at most as many copies of `H` as the complete `k`-partite
graph with part sizes `n_1, ..., n_k`. -/
theorem exists_copyCount_completeMultipartiteGraph_le
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hcf : G.CliqueFree (k + 1)) (s : Fin k → ℕ) :
    ∃ n : Fin k → ℕ, (∑ i : Fin k, n i = Fintype.card V) ∧
      G.copyCount (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))) ≤
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).copyCount
          (completeMultipartiteGraph (fun i : Fin k ↦ Fin (s i))) := by
  classical
  obtain ⟨n, hn_sum, hlab⟩ := zykov_symmetrization_aux s (numTwinClasses G) G le_rfl hcf
  refine ⟨n, hn_sum, ?_⟩
  have h1 := labelledCopyCount_eq_card_iso_mul_copyCount G (PartGraph s)
  have h2 := labelledCopyCount_eq_card_iso_mul_copyCount (PartGraph n) (PartGraph s)
  have haut_pos : 0 < Nat.card (PartGraph s ≃g PartGraph s) :=
    Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩,
      Finite.of_injective (fun e : PartGraph s ≃g PartGraph s ↦ (e : _ → _))
        RelIso.coe_fn_injective⟩
  rw [h1, h2] at hlab
  exact Nat.le_of_mul_le_mul_left hlab haut_pos

end ZykovSymmetrization

end SimpleGraph
