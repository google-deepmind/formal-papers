/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.SkewTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ComponentsOfSetBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.LooseSkewPartition
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_1

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm46PathPairCase

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.SkewTools PaperLib.PerfectGraph.Types.SkewTools.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-  The path-pair case of the proof of **4.6**: if `(A₁, B₂)` is a path pair for an
    anticomponent `B₂` of `B` other than the anticomponent `B₁` containing the kernel `W`,
    while `A₁` is balanced with respect to `W` and contains no `W`-complete vertex, a
    contradiction follows.  -/
omit [DecidableEq V] [Fintype V] in
theorem path_pair_case [Finite V] {G : SimpleGraph V} (hG : Berge G) {A B W A₁ B₁ B₂ : Set V}
    (hAB : IsSkewPartition G A B) (hWanti : AnticonnectedSet G W) (hWB₁ : W ⊆ B₁)
    (hB₁ : IsAnticomponent G B B₁) (hB₂ : IsAnticomponent G B B₂) (hne : B₂ ≠ B₁)
    (hA₁ : IsComponent G A A₁)
    (hnoWcomp : ∀ v ∈ A₁, ¬ VertexComplete G v W)
    (hbal1 : SPGT.Balanced G A₁ W)
    (hpair : IsPathPair G A B A₁ B₂) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, P, u, v, hu, hv, huv, hP, hPint, hPodd⟩ := hpair
  have hB₂B₁ : Disjoint B₂ B₁ :=
    PaperLib.PerfectGraph.ProofLemmas.ComponentsOfSetBasics.disjoint_of_isComponent Gᶜ hB₂ hB₁ hne
  have huB₁ : u ∉ B₁ := fun hu' => hB₂B₁.le_bot ⟨hu, hu'⟩
  have hvB₁ : v ∉ B₁ := fun hv' => hB₂B₁.le_bot ⟨hv, hv'⟩
  have hucomp : VertexComplete G u W := by
    have h :=
        PaperLib.PerfectGraph.ProofLemmas.LooseSkewPartition.vertexComplete_of_notMem_anticomponent
      hB₁ (hB₂.1 hu) huB₁
    exact fun w hw => h w (hWB₁ hw)
  have hvcomp : VertexComplete G v W := by
    have h :=
        PaperLib.PerfectGraph.ProofLemmas.LooseSkewPartition.vertexComplete_of_notMem_anticomponent
      hB₁ (hB₂.1 hv) hvB₁
    exact fun w hw => h w (hWB₁ hw)
  have hAW : ∀ a ∈ A, a ∉ W := by
    intro a ha haw
    exact Set.disjoint_left.mp hAB.2.1 ha (hB₁.1 (hWB₁ haw))
  have hPW : ∀ z ∈ P, z ∉ W := by
    intro z hz hzW
    by_cases hzint : z ∈ SPGT.interior P
    · exact hAW z (hA₁.1 (hPint z hzint)) hzW
    · have hends := (PaperLib.PerfectGraph.ProofLemmas.PathBasics.mem_interior_iff_of_pathFrom
          hP).not.mp hzint
      push Not at hends
      by_cases hzu : z = u
      · exact huB₁ (hzu ▸ hWB₁ hzW)
      · exact hvB₁ ((hends hz hzu) ▸ hWB₁ hzW)
  rcases PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_1 G hG W hWanti P u v hP hPW hPodd
      hucomp hvcomp with hedge | hleap | hanti
  · obtain ⟨x, hx, y, hy, hxy, hxcomp, hycomp⟩ := hedge
    have only_ends : ∀ z ∈ P, VertexComplete G z W → z = u ∨ z = v := by
      intro z hz hzcomp
      by_contra hn
      push Not at hn
      exact hnoWcomp z (hPint z
        ((PaperLib.PerfectGraph.ProofLemmas.PathBasics.mem_interior_iff_of_pathFrom hP).mpr
          ⟨hz, hn.1, hn.2⟩)) hzcomp
    rcases only_ends x hx hxcomp with rfl | rfl <;>
      rcases only_ends y hy hycomp with rfl | rfl
    · exact G.irrefl hxy
    · exact huv hxy
    · exact huv hxy.symm
    · exact G.irrefl hxy
  · obtain ⟨h5, a, haW, b, hbW, hleap⟩ := hleap
    obtain ⟨hPlist, -, hab, hnab, hAd, hBd⟩ := hleap
    have hlenEq : P.length = pathLength P + 1 :=
      PaperLib.PerfectGraph.ProofLemmas.PathBasics.length_eq_pathLength_add_one hPlist
    have hIP : IsPathFrom G (SPGT.interior P)
        (P[1]'(by omega)) (P[P.length - 2]'(by omega)) :=
      PaperLib.PerfectGraph.ProofLemmas.PathGlue.isPathFrom_interior hPlist (by omega)
    have hsu : G.Adj a (P[1]'(by omega)) :=
      (hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    have htv : G.Adj b (P[P.length - 2]'(by omega)) :=
      (hBd (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))
    have haP : a ∉ SPGT.interior P :=
      fun ha => hPW a (PaperLib.PerfectGraph.ProofLemmas.PathBasics.interior_subset ha) haW
    have hbP : b ∉ SPGT.interior P :=
      fun hb => hPW b (PaperLib.PerfectGraph.ProofLemmas.PathBasics.interior_subset hb) hbW
    have hsother : ∀ x ∈ SPGT.interior P, x ≠ (P[1]'(by omega)) → ¬ G.Adj a x := by
      intro x hx hxne hadj
      obtain ⟨k, hk, hk1, hk2, rfl⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.exists_getElem_of_mem_interior hPlist hx
      have hc := (hAd k hk).mp hadj
      have hkne : k ≠ 1 := by intro he; exact hxne (by subst he; rfl)
      omega
    have htother : ∀ x ∈ SPGT.interior P, x ≠ (P[P.length - 2]'(by omega)) →
        ¬ G.Adj b x := by
      intro x hx hxne hadj
      obtain ⟨k, hk, hk1, hk2, rfl⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.exists_getElem_of_mem_interior hPlist hx
      have hc := (hBd k hk).mp hadj
      have hkne : k ≠ P.length - 2 := by intro he; exact hxne (by subst he; rfl)
      omega
    have hnew : IsPathFrom G (a :: (SPGT.interior P ++ [b])) a b :=
      PaperLib.PerfectGraph.ProofLemmas.PathAttach.isPathFrom_cons_concat hIP hsu htv hnab hab
        haP hbP hsother htother
    have hnewlen : pathLength (a :: (SPGT.interior P ++ [b])) = pathLength P := by
      rw [PaperLib.PerfectGraph.ProofLemmas.PathAttach.pathLength_cons_append_singleton,
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.interior_length]
      simp only [pathLength]
      omega
    have hnewint : SPGT.interior (a :: (SPGT.interior P ++ [b])) = SPGT.interior P := by
      simp [SPGT.interior]
    exact hbal1.1 a b _ haW hbW hnab hnew
      (fun x hx => hPint x (hnewint ▸ hx)) (by rw [hnewlen]; exact hPodd)
  · obtain ⟨h3, c, d, hInt, q, hq, hqodd, hqint⟩ := hanti
    have hc : c ∈ A₁ := hPint c (by rw [hInt]; simp)
    have hd : d ∈ A₁ := hPint d (by rw [hInt]; simp)
    have hlen : P.length = 4 := by
      rw [PaperLib.PerfectGraph.ProofLemmas.PathBasics.pathLength_eq] at h3
      have := PaperLib.PerfectGraph.ProofLemmas.PathBasics.path_length_pos hP.1
      omega
    have hIpath : IsPathList G [c, d] := by
      have h := PaperLib.PerfectGraph.ProofLemmas.PathGlue.isPathFrom_interior hP.1 (by omega)
      rw [hInt] at h
      exact h.1
    have hcd : G.Adj c d := by
      have h := (PaperLib.PerfectGraph.ProofLemmas.PathBasics.path_adj_iff hIpath
        (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
      simpa using h
    exact hbal1.2 c d q hc hd hcd hq hqint hqodd

end PaperLib.PerfectGraph.ProofLemmas.Thm46PathPairCase
