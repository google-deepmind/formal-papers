/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.BalancedFromSkew
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FromSeparator
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Extending a wheel system with a hub

Let `(z, A₀)` be a frame and `x₀, …, x_s` a wheel system. If a nonempty anticonnected set `Y` is
complete to `z, x₀, …, x_s`, then the sequence extends to a longer wheel system with hub `Y`.

## Main results

* `exists_hub_wheelSystem_extension`: the extension

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If `P` is a path of length at least three from `z` to `a ∈ A_t` whose interior vertices are not
`X_t`-complete, then `P[2]` belongs to `A_t`. -/
private theorem third_vertex_mem_wheelSystemA {G : SimpleGraph V} {z a : V}
    {A₀ : Set V} (hframe : IsFrame G z A₀) {f : ℕ → V} {t : ℕ} {P : List V}
    (hA₀At : A₀ ⊆ wheelSystemA G z A₀ f t) (haA : a ∈ wheelSystemA G z A₀ f t)
    (hPfrom : IsPathFrom G P z a) (hPlen3 : 3 ≤ P.length)
    (hPint : ∀ w ∈ interior P, ¬ VertexComplete G w (wheelSystemX f t)) :
    P[2]'(by omega) ∈ wheelSystemA G z A₀ f t := by
  have hnd : P.Nodup := hPfrom.1.nodup
  have hAnoz : ∀ w ∈ wheelSystemA G z A₀ f t, ¬ G.Adj z w := fun _ hw => wheelSystemA_no_nbr hw
  have hAnoc : ∀ w ∈ wheelSystemA G z A₀ f t, ¬ VertexComplete G w (wheelSystemX f t) :=
    fun _ hw => wheelSystemA_no_complete hw
  have hhead : ∀ h : 0 < P.length, P[0]'h = z := fun h => getElem_zero_of_head? hPfrom.2.1 h
  have hlast : ∀ h : P.length - 1 < P.length, P[P.length - 1]'h = a := fun _ =>
    getElem_last_of_getLast? hPfrom.2.2 (by omega)
  have hdropmem : ∀ w : V, w ∈ P.drop 2 → ∃ (k : ℕ) (hk : k < P.length), 2 ≤ k ∧ P[k]'hk = w :=
    fun w hw => by
      obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
      have hk' : 2 + k < P.length := by simp only [List.length_drop] at hk; omega
      exact ⟨2 + k, hk', by omega, by rw [← hkw]; simp only [List.getElem_drop]⟩
  have hamemdrop : a ∈ P.drop 2 := by
    have hlt : P.length - 1 - 2 < (P.drop 2).length := by simp only [List.length_drop]; omega
    have heq : (P.drop 2)[P.length - 1 - 2]'hlt = a := by
      simp only [List.getElem_drop]
      exact (hnd.getElem_inj_iff.mpr (by omega)).trans (hlast (by omega))
    exact heq ▸ List.getElem_mem hlt
  have hP2mem : P[2]'(by omega) ∈ P.drop 2 := by
    have hlt : 0 < (P.drop 2).length := by simp only [List.length_drop]; omega
    exact (by simp only [List.getElem_drop] : (P.drop 2)[0]'hlt = P[2]'(by omega)) ▸
      List.getElem_mem hlt
  have hBconn : ConnectedSet G (wheelSystemA G z A₀ f t ∪ {w : V | w ∈ P.drop 2}) :=
    connectedSet_union (connectedSet_wheelSystemA hframe.nonempty)
      (connectedSet_setOf_mem_of_isPathList (isPathList_drop hPfrom.1 (by omega)))
      (Or.inl ⟨a, haA, hamemdrop⟩)
  have hBz : ∀ w ∈ (wheelSystemA G z A₀ f t ∪ {w : V | w ∈ P.drop 2}), ¬ G.Adj z w := by
    rintro w (hw | hw)
    · exact hAnoz w hw
    · obtain ⟨k, hk, hk2, rfl⟩ := hdropmem w hw
      intro hadj
      rw [← hhead (by omega)] at hadj
      have := (hPfrom.1.adj_iff (by omega) hk).mp hadj
      omega
  have hBX : ∀ w ∈ (wheelSystemA G z A₀ f t ∪ {w : V | w ∈ P.drop 2}),
      ¬ VertexComplete G w (wheelSystemX f t) := by
    rintro w (hw | hw)
    · exact hAnoc w hw
    · by_cases hwa : w = a
      · rw [hwa]; exact hAnoc a haA
      · refine hPint w ?_
        obtain ⟨k, hk, hk2, hkw⟩ := hdropmem w hw
        refine (mem_interior_iff_of_pathFrom hPfrom).mpr ⟨hkw ▸ List.getElem_mem hk, ?_, hwa⟩
        rw [← hkw, ← hhead (by omega)]
        exact fun hc => absurd (hnd.getElem_inj_iff.mp hc) (by omega)
  exact mem_wheelSystemA_of_witness (fun _ hw => Or.inl (hA₀At hw)) hBconn hBz hBX (Or.inr hP2mem)

/-- In a graph with no skew partition, given a wheel system `f` of height `t` and a vertex `y₀ ≠ z`
complete to `X_t`, there exists a vertex `v ∉ X_t` adjacent to `z`, adjacent to `A_t`, and not
`X_t`-complete. -/
private theorem exists_extension_vertex {G : SimpleGraph V}
    (hnoskew : ¬ AdmitsSkewPartition G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀)
    {f : ℕ → V} {t : ℕ} (hwsf : IsWheelSystem G z A₀ f t)
    {y₀ : V} (hy₀Xt : VertexComplete G y₀ (wheelSystemX f t)) (hy₀z : y₀ ≠ z) :
    ∃ v : V, v ∉ wheelSystemX f t ∧ G.Adj z v ∧
      (∃ b ∈ wheelSystemA G z A₀ f t, G.Adj v b) ∧
      ¬ VertexComplete G v (wheelSystemX f t) := by
  classical
  have hA₀At : A₀ ⊆ wheelSystemA G z A₀ f t :=
    A₀_subset_wheelSystemA_of_wheelSystem hframe hwsf
  obtain ⟨a, haA⟩ : (wheelSystemA G z A₀ f t).Nonempty := by
    obtain ⟨b, hb⟩ := hframe.nonempty; exact ⟨b, hA₀At hb⟩
  have hAnoz : ∀ w ∈ wheelSystemA G z A₀ f t, ¬ G.Adj z w := fun _ hw => wheelSystemA_no_nbr hw
  have hAnoc : ∀ w ∈ wheelSystemA G z A₀ f t, ¬ VertexComplete G w (wheelSystemX f t) :=
    fun _ hw => wheelSystemA_no_complete hw
  have hXtnotA : ∀ w ∈ wheelSystemX f t, w ∉ wheelSystemA G z A₀ f t := fun w hw hwA => by
    obtain ⟨j, hj, rfl⟩ := mem_wheelSystemX.mp hw; exact hAnoz _ hwA (hwsf.adj j hj)
  have hzXt : VertexComplete G z (wheelSystemX f t) := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := mem_wheelSystemX.mp hc; exact hwsf.adj j hj
  have hXtne : (wheelSystemX f t).Nonempty := ⟨f 0, ⟨0, by omega, rfl⟩⟩
  have hzXtnot : z ∉ wheelSystemX f t := fun hc => by
    obtain ⟨j, hj, hzj⟩ := mem_wheelSystemX.mp hc; exact (hwsf.notMem_and_ne j hj).2 hzj.symm
  have haCompl : a ∈ (wheelSystemX f t ∪ {w : V | VertexComplete G w (wheelSystemX f t)})ᶜ := by
    rintro (hc | hc)
    · exact hXtnotA a hc haA
    · exact hAnoc a haA hc
  have hanotX : a ∉ wheelSystemX f t := fun hc => hXtnotA a hc haA
  have hB : ¬ AnticonnectedSet G (wheelSystemX f t ∪
      {w : V | VertexComplete G w (wheelSystemX f t)}) :=
    not_anticonnectedSet_separator_of_nonempty hXtne ⟨z, hzXt⟩
  have hua : ∃ b ∈ (wheelSystemX f t ∪
      {w : V | VertexComplete G w (wheelSystemX f t)})ᶜ, G.Adj z b :=
    exists_adj_compl_separator_of_no_skew_partition
      hnoskew hXtne hzXt ⟨y₀, hy₀Xt, hy₀z⟩ ⟨a, haCompl⟩
  obtain ⟨P, hPfrom, hPX, hPint⟩ :=
    exists_path_interior_avoiding_of_no_skew_partition
      hnoskew hB hzXtnot hanotX (Or.inr hua) (Or.inl haCompl)
  have hnd : P.Nodup := hPfrom.1.nodup
  have hza : z ≠ a := by rintro rfl; exact hAnoc z haA hzXt
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPfrom.1.1
  have hhead : ∀ h : 0 < P.length, P[0]'h = z := fun h => getElem_zero_of_head? hPfrom.2.1 h
  have hlast : ∀ h : P.length - 1 < P.length, P[P.length - 1]'h = a := fun _ =>
    getElem_last_of_getLast? hPfrom.2.2 hPpos
  have hPlen2 : 2 ≤ P.length := by
    by_contra hc
    have e3 : P[0]'hPpos = P[P.length - 1]'(by omega) := hnd.getElem_inj_iff.mpr (by omega)
    exact hza ((hhead hPpos).symm.trans (e3.trans (hlast (by omega))))
  have hP1lt : 1 < P.length := by omega
  have hzv : G.Adj z (P[1]'hP1lt) := by
    have h := path_adj_succ hPfrom.1 (i := 0) (by omega); rwa [hhead (by omega)] at h
  have hva : (P[1]'hP1lt) ≠ a := fun hc => hAnoz _ (hc ▸ haA) hzv
  have hPlen3 : 3 ≤ P.length := by
    by_contra hc
    have e1 : P[1]'hP1lt = P[P.length - 1]'(by omega) := hnd.getElem_inj_iff.mpr (by omega)
    exact hva (e1.trans (hlast (by omega)))
  have hP2A : P[2]'(by omega) ∈ wheelSystemA G z A₀ f t :=
    third_vertex_mem_wheelSystemA hframe hA₀At haA hPfrom hPlen3 hPint
  refine ⟨P[1]'hP1lt, hPX _ (List.getElem_mem hP1lt), hzv,
    ⟨P[2]'(by omega), hP2A, path_adj_succ hPfrom.1 (i := 1) (by omega)⟩, ?_⟩
  refine hPint _ ((mem_interior_iff_of_pathFrom hPfrom).mpr ⟨List.getElem_mem hP1lt, ?_, hva⟩)
  rw [← hhead (by omega)]
  exact fun hc => absurd (hnd.getElem_inj_iff.mp hc) (by omega)

/-- Extends a sequence `f` of length `t + 1` by setting index `t + 1` (and beyond) to `v`. -/
private def extendSeq (f : ℕ → V) (t : ℕ) (v : V) (j : ℕ) : V :=
  if j ≤ t then f j else v

/-- Appending a vertex `v ∉ X_t` adjacent to `z`, adjacent to `A_t`, and not `X_t`-complete extends
a wheel system of height `t` to height `t + 1`. -/
private theorem isWheelSystem_extend {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {f : ℕ → V} {t : ℕ} (hwsf : IsWheelSystem G z A₀ f t)
    {v : V} (hvnotXt : v ∉ wheelSystemX f t) (hzv : G.Adj z v)
    (hvnbr : ∃ b ∈ wheelSystemA G z A₀ f t, G.Adj v b)
    (hvnotc : ¬ VertexComplete G v (wheelSystemX f t)) :
    IsWheelSystem G z A₀ (extendSeq f t v) (t + 1) := by
  classical
  have ht1 : 1 ≤ t := hwsf.one_le
  have hA₀At : A₀ ⊆ wheelSystemA G z A₀ f t := A₀_subset_wheelSystemA_of_wheelSystem hframe hwsf
  have hf'le : ∀ j ≤ t, extendSeq f t v j = f j := fun j hj => by
    dsimp only [extendSeq]; exact ite_eq_left hj
  have hf'top : extendSeq f t v (t + 1) = v := by
    dsimp only [extendSeq]; exact ite_eq_right (by omega)
  have hXcongr : ∀ i ≤ t, wheelSystemX (extendSeq f t v) i = wheelSystemX f i := fun _ hi =>
    wheelSystemX_congr (fun j hj => hf'le j (by omega))
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj k hk he
    rcases (by omega : j ≤ t ∨ t < j) with hjt | hjt <;>
      rcases (by omega : k ≤ t ∨ t < k) with hkt | hkt
    · rw [hf'le j hjt, hf'le k hkt] at he; exact hwsf.inj j hjt k hkt he
    · obtain rfl : k = t + 1 := by omega
      rw [hf'le j hjt, hf'top] at he; exact False.elim (hvnotXt ⟨j, hjt, he.symm⟩)
    · obtain rfl : j = t + 1 := by omega
      rw [hf'le k hkt, hf'top] at he; exact False.elim (hvnotXt ⟨k, hkt, he⟩)
    · omega
  · intro j hj
    rcases (by omega : j ≤ t ∨ t < j) with hjt | hjt
    · rw [hf'le j hjt]; exact hwsf.notMem_and_ne j hjt
    · obtain rfl : j = t + 1 := by omega
      rw [hf'top]
      exact ⟨fun hc => wheelSystemA_no_nbr (hA₀At hc) hzv, fun hc => G.irrefl (hc ▸ hzv)⟩
  · rw [hf'le 0 (by omega), hf'le 1 (by omega)]; exact hwsf.start
  · intro i h2 h1
    rcases (by omega : i ≤ t ∨ t < i) with hit | hit
    · obtain ⟨B, hA₀B, hBc, hBn, hBz', hBX'⟩ := hwsf.exists_connectedSet i h2 hit
      exact ⟨B, hA₀B, hBc, by rw [hf'le i hit]; exact hBn, hBz',
        by rw [hXcongr (i - 1) (by omega)]; exact hBX'⟩
    · obtain rfl : i = t + 1 := by omega
      refine ⟨wheelSystemA G z A₀ f t, hA₀At, connectedSet_wheelSystemA hframe.nonempty,
        by rw [hf'top]; exact hvnbr, fun _ hw => wheelSystemA_no_nbr hw, ?_⟩
      rw [show t + 1 - 1 = t from by omega, hXcongr t (le_refl t)]
      exact fun _ hw => wheelSystemA_no_complete hw
  · intro i h1 hi
    rcases (by omega : i ≤ t ∨ t < i) with hit | hit
    · rw [hf'le i hit, hXcongr (i - 1) (by omega)]; exact hwsf.not_vertexComplete i h1 hit
    · obtain rfl : i = t + 1 := by omega
      rw [hf'top, show t + 1 - 1 = t from by omega, hXcongr t (le_refl t)]; exact hvnotc
  · intro j hj
    rcases (by omega : j ≤ t ∨ t < j) with hjt | hjt
    · rw [hf'le j hjt]; exact hwsf.adj j hjt
    · obtain rfl : j = t + 1 := (by omega)
      rw [hf'top]; exact hzv

/-- Let `G` be in `F₈` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Let `Y` be a nonempty anticonnected set, disjoint from `A₀ ∪ {z, x₀,
…, x_s}`, such that `z, x₀, …, x_s` are `Y`-complete. Then there is a sequence `x_{s+1}, …, x_{t+1}`
with `t ≥ s` such that `x₀, …, x_{t+1}` is a wheel system for `(z, A₀)` with hub `Y`. This is
statement 22.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_hub_wheelSystem_extension [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s)
    (Y : Set V) (hYdisj : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z ∧ ∀ i ≤ s, y ≠ x i)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : VertexComplete G z Y) (hxY : ∀ i ≤ s, VertexComplete G (x i) Y) :
    ∃ (x' : ℕ → V) (t : ℕ), s ≤ t ∧ (∀ i ≤ s, x' i = x i) ∧
      IsHubForWheelSystem G z A₀ x' (t + 1) Y := by
  have := Fintype.ofFinite V
  classical
  have hnoskew : ¬ AdmitsSkewPartition G := fun h =>
    hbsp (admitsBalancedSkewPartition_of_admitsSkewPartition G hG.1.1 h)
  have hbd : ∀ p : (ℕ → V) × ℕ,
      (s ≤ p.2 ∧ (∀ i ≤ s, p.1 i = x i) ∧ IsWheelSystem G z A₀ p.1 p.2 ∧
        ∀ i, s < i → i ≤ p.2 → VertexComplete G (p.1 i) Y) → p.2 ≤ Fintype.card V := by
    rintro ⟨g, m⟩ ⟨-, -, hg, -⟩
    simp only at hg ⊢
    have hinj : Function.Injective (fun j : Fin (m + 1) => g (j : ℕ)) := fun a b hab =>
      Fin.ext (hg.inj (a : ℕ) (Nat.lt_succ_iff.mp a.isLt) (b : ℕ)
        (Nat.lt_succ_iff.mp b.isLt) hab)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨⟨f, t⟩, ⟨hst, hfx, hwsf, hfY⟩, hmax⟩ :=
    exists_max_nat
      (fun p : (ℕ → V) × ℕ =>
        s ≤ p.2 ∧ (∀ i ≤ s, p.1 i = x i) ∧ IsWheelSystem G z A₀ p.1 p.2 ∧
          ∀ i, s < i → i ≤ p.2 → VertexComplete G (p.1 i) Y)
      (fun p => p.2) (Fintype.card V) hbd
      ⟨⟨x, s⟩, le_refl s, fun _ _ => rfl, hws, fun _ h1 h2 => absurd h1 (by omega)⟩
  simp only at hst hfx hwsf hfY hmax
  have hallY : ∀ i ≤ t, VertexComplete G (f i) Y := fun i hi => by
    rcases (by omega : i ≤ s ∨ s < i) with h | h
    · rw [hfx i h]; exact hxY i h
    · exact hfY i h hi
  obtain ⟨y₀, hy₀Y⟩ := hYne
  have hy₀Xt : VertexComplete G y₀ (wheelSystemX f t) := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := mem_wheelSystemX.mp hc; exact (hallY j hj y₀ hy₀Y).symm
  obtain ⟨v, hvnotXt, hzv, hvnbr, hvnotc⟩ :=
    exists_extension_vertex hnoskew hframe hwsf hy₀Xt (hYdisj y₀ hy₀Y).2.1
  let f' : ℕ → V := extendSeq f t v
  have hf'le : ∀ j ≤ t, f' j = f j := fun j hj => by
    dsimp only [f', extendSeq]; exact ite_eq_left hj
  have hf'top : f' (t + 1) = v := by
    dsimp only [f', extendSeq]; exact ite_eq_right (by omega)
  have hwsf' : IsWheelSystem G z A₀ f' (t + 1) :=
    isWheelSystem_extend hframe hwsf hvnotXt hzv hvnbr hvnotc
  have hfx' : ∀ i ≤ s, f' i = x i := fun i hi => by rw [hf'le i (by omega)]; exact hfx i hi
  have hvY : ¬ VertexComplete G v Y := by
    intro hc
    have hY' : ∀ i, s < i → i ≤ t + 1 → VertexComplete G (f' i) Y := fun i h1 h2 => by
      rcases (by omega : i ≤ t ∨ t < i) with hit | hit
      · rw [hf'le i hit]; exact hfY i h1 hit
      · obtain rfl : i = t + 1 := (by omega)
        rw [hf'top]; exact hc
    have hbeat := hmax ⟨f', t + 1⟩ ⟨by omega, hfx', hwsf', hY'⟩
    simp only at hbeat
    omega
  refine ⟨f', t, hst, hfx', hwsf', ⟨y₀, hy₀Y⟩, hYanti,
    fun c hc => ⟨(hYdisj c hc).1, (hYdisj c hc).2.1⟩, hzY,
    fun i hi => by rw [hf'le i (by omega)]; exact hallY i (by omega),
    by rw [hf'top]; exact hvY⟩

end PaperLib.PerfectGraph
