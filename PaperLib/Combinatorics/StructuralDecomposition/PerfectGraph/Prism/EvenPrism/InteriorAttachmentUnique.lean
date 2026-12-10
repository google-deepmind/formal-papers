/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import Mathlib.Tactic.TypeStar

/-!
# A unique vertex seeing the other paths

Let `F` be minimal among connected sets that attach to a given interior vertex of the first path of
a prism and to a vertex off that path. Then only one vertex of `F` has a neighbour on the other two
paths.

## Main results

* `eq_of_adj_other_paths_of_minimal`: at most one vertex of `F` sees the other two paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {α β : ℕ} (h : α = β)
    (ha : α < q.length) (hb : β < q.length) : q[α]'ha = q[β]'hb := by
  subst h; rfl

omit [Fintype V] [DecidableEq V] in
/-- Truncating the interior of `p` at an index `t` with a neighbor off `R 0` still equals `F`. -/
private theorem interior_slice_eq_of_minimal {G : SimpleGraph V} {R : Fin 3 → List V} {K F : Set V}
    {x₁ yv yw : V} (hx₁ : IsAttachment G F K x₁)
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F)
    {p : List V} (hp : IsPathFrom G p x₁ yv) (h3 : 3 ≤ p.length)
    (hFeq : {z : V | z ∈ interior p} = F)
    (hywK : yw ∈ K) (hywR0 : yw ∉ R 0)
    {t : ℕ} (ht : t < p.length) (ht0 : t ≠ 0) (htl : t ≠ p.length - 1)
    (hadjw : G.Adj (p[t]'ht) yw) :
    {z : V | z ∈ (p.drop 1).take (t - 1 + 1)} = F := by
  have hpos : 0 < p.length := by omega
  have h0 : p[0]'hpos = x₁ := getElem_zero_of_head? hp.2.1 hpos
  have hlast : p[p.length - 1]'(by omega) = yv := getElem_last_of_getLast? hp.2.2 hpos
  have hqpath : IsPathList G ((p.drop 1).take (t - 1 + 1)) :=
    isPathList_take (isPathList_drop hp.1 (show 1 < p.length by omega))
      (show 0 < t - 1 + 1 by omega)
  have hqlen : ((p.drop 1).take (t - 1 + 1)).length = t - 1 + 1 :=
    length_slice p (show 1 ≤ t by omega) ht
  have hqmem : ∀ z ∈ (p.drop 1).take (t - 1 + 1),
      ∃ m, 1 ≤ m ∧ m ≤ t ∧ ∃ hm : m < p.length, p[m]'hm = z := by
    intro z hz
    obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
    rw [hqlen] at hk
    refine ⟨1 + k, by omega, by omega, by omega, ?_⟩
    exact (getElem_slice p (by rw [hqlen]; omega)).symm.trans hkz
  have hq1 : (p[1]'(show 1 < p.length by omega)) ∈ (p.drop 1).take (t - 1 + 1) := by
    have hk : (0 : ℕ) < ((p.drop 1).take (t - 1 + 1)).length := by rw [hqlen]; omega
    have hmem := List.getElem_mem hk
    rwa [getElem_slice' p hk (show 1 < p.length by omega)
      (show (1 : ℕ) = 1 + 0 by omega)] at hmem
  have hqt : (p[t]'ht) ∈ (p.drop 1).take (t - 1 + 1) := by
    have hk : (t - 1) < ((p.drop 1).take (t - 1 + 1)).length := by rw [hqlen]; omega
    have hmem := List.getElem_mem hk
    rwa [getElem_slice' p hk ht (show t = 1 + (t - 1) by omega)] at hmem
  have hsub : {z : V | z ∈ (p.drop 1).take (t - 1 + 1)} ⊆ F := by
    intro z hz
    obtain ⟨m, hm1, hmt, hmlt, hmz⟩ := hqmem z hz
    rw [← hFeq, Set.mem_ofPred_eq, mem_interior_iff_of_pathFrom hp]
    refine ⟨hmz ▸ List.getElem_mem hmlt, ?_, ?_⟩
    · rw [← hmz, ← h0]
      exact path_ne_of_ne_index hp.1 hmlt hpos (by omega)
    · rw [← hmz, ← hlast]
      exact path_ne_of_ne_index hp.1 hmlt (by omega) (by omega)
  refine hFmin _ hsub (connectedSet_setOf_mem_of_isPathList hqpath)
    ⟨hx₁.1, ⟨p[1]'(show 1 < p.length by omega), hq1, ?_⟩⟩
    ⟨yw, ⟨hywK, ⟨p[t]'ht, hqt, hadjw.symm⟩⟩, hywR0⟩
  have hadj := path_adj_succ hp.1 (show 0 + 1 < p.length by omega)
  rwa [h0] at hadj

omit [Fintype V] [DecidableEq V] in
/-- If `F` is minimal among connected sets attaching to the interior vertex `x₁` of the first path
and to a vertex off that path, then any two vertices of `F` with neighbours on the second or third
path are equal. -/
theorem eq_of_adj_other_paths_of_minimal (G : SimpleGraph V)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (x₁ : V) (hx₁ : IsAttachment G F K x₁) (hx₁R : x₁ ∈ interior (R 0))
    (hFmin : ∀ F' ⊆ F, ConnectedSet G F' → IsAttachment G F' K x₁ →
      (∃ z, IsAttachment G F' K z ∧ z ∉ R 0) → F' = F) :
    ∀ v ∈ F, ∀ w ∈ F,
      (∃ y, (y ∈ R 1 ∨ y ∈ R 2) ∧ G.Adj v y) →
      (∃ y, (y ∈ R 1 ∨ y ∈ R 2) ∧ G.Adj w y) → v = w := by
  obtain ⟨-, -, -, hpR0, -, -, h01, h02, -⟩ := id hprism
  have hKof : ∀ z, (z ∈ R 1 ∨ z ∈ R 2) → z ∈ K := fun z h => by
    rw [hK]; exact h.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have hnotR0 : ∀ z, (z ∈ R 1 ∨ z ∈ R 2) → z ∉ R 0 := by
    intro z h
    rcases h with h | h
    · exact formPrism_disjoint hprism (i := 1) (j := 0) (by decide) z h
    · exact formPrism_disjoint hprism (i := 2) (j := 0) (by decide) z h
  have hnotF : ∀ z, z ∈ K → z ∉ F := fun z hz hzF => hFK hzF hz
  obtain ⟨hx₁R0, hx₁a, hx₁b⟩ := (mem_interior_iff_of_pathFrom hpR0).mp hx₁R
  have hx₁F : x₁ ∉ F := hnotF x₁ hx₁.1
  have hx₁ne : ∀ y, (y ∈ R 1 ∨ y ∈ R 2) → x₁ ≠ y := fun y hy hxy =>
    hnotR0 y hy (hxy ▸ hx₁R0)
  -- By the prism cross-edge condition, `x₁` has no neighbor on `R 1` or `R 2`.
  have hnadj : ∀ y, (y ∈ R 1 ∨ y ∈ R 2) → ¬ G.Adj x₁ y := by
    intro y hy hadj
    rcases hy with hy | hy
    · rcases (h01 x₁ hx₁R0 y hy).mp hadj with ⟨he, -⟩ | ⟨he, -⟩
      · exact hx₁a he
      · exact hx₁b he
    · rcases (h02 x₁ hx₁R0 y hy).mp hadj with ⟨he, -⟩ | ⟨he, -⟩
      · exact hx₁a he
      · exact hx₁b he
  intro v hv w hw ⟨yv, hyvR, hadjv⟩ ⟨yw, hywR, hadjw⟩
  have hyvF : yv ∉ F := hnotF yv (hKof yv hyvR)
  -- Minimality makes `F` the interior of an induced path from `x₁` to `yv`.
  obtain ⟨p, hp, h3, hpint, hpconn, ⟨d1, hd1, hd1adj⟩, ⟨d2, hd2, hd2adj⟩⟩ :=
    exists_path_interior_attached hFconn
      (hx₁ne yv hyvR) (hnadj yv hyvR) hx₁.2 ⟨v, hv, hadjv.symm⟩
  have hFeq : {z : V | z ∈ interior p} = F :=
    hFmin _ (fun z hz => hpint z hz) hpconn ⟨hx₁.1, ⟨d1, hd1, hd1adj⟩⟩
      ⟨yv, ⟨hKof yv hyvR, ⟨d2, hd2, hd2adj⟩⟩, hnotR0 yv hyvR⟩
  have hpos : 0 < p.length := by omega
  have h0 : p[0]'hpos = x₁ := getElem_zero_of_head? hp.2.1 hpos
  have hlast : p[p.length - 1]'(by omega) = yv := getElem_last_of_getLast? hp.2.2 hpos
  have hidx_bounds : ∀ {u : V} {k : ℕ} (hk : k < p.length),
      u ∈ F → p[k]'hk = u → k ≠ 0 ∧ k ≠ p.length - 1 := by
    intro u k hk hu hku
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; rw [h0] at hku; exact hx₁F (hku ▸ hu)
    · rw [gidx p h hk (by omega), hlast] at hku; exact hyvF (hku ▸ hu)
  obtain ⟨s, hs, hsv⟩ := List.mem_iff_getElem.mp (interior_subset (hFeq ▸ hv))
  obtain ⟨t, ht, htw⟩ := List.mem_iff_getElem.mp (interior_subset (hFeq ▸ hw))
  obtain ⟨hs0, hsl⟩ := hidx_bounds hs hv hsv
  obtain ⟨ht0, htl⟩ := hidx_bounds ht hw htw
  -- Since `v` is adjacent to the last vertex `yv`, its index is `p.length - 2`.
  have hsn : s = p.length - 2 := by
    by_contra hne
    exact path_not_adj_of_gap hp.1 hs (show p.length - 1 < p.length by omega)
      (by omega) (by omega) (by rw [hsv, hlast]; exact hadjv)
  -- Truncate the path at `w` and use minimality to force `s ≤ t`.
  have hFeq2 := interior_slice_eq_of_minimal hx₁ hFmin hp h3 hFeq
    (hKof yw hywR) (hnotR0 yw hywR) ht ht0 htl (htw.symm ▸ hadjw)
  have hqlen : ((p.drop 1).take (t - 1 + 1)).length = t - 1 + 1 :=
    length_slice p (show 1 ≤ t by omega) ht
  have hvq : v ∈ (p.drop 1).take (t - 1 + 1) := by rw [← hFeq2] at hv; exact hv
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hvq
  rw [hqlen] at hk
  have hmv : p[1 + k]'(by omega) = v :=
    (getElem_slice p (by rw [hqlen]; omega)).symm.trans hkv
  have hms : 1 + k = s :=
    (List.Nodup.getElem_inj_iff (path_nodup hp.1)).mp (hmv.trans hsv.symm)
  have hts : s = t := by omega
  rw [← hsv, ← htw]
  exact gidx p hts hs ht

end PaperLib.PerfectGraph
