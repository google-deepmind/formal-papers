/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_5Part1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Staircases
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ComponentsOfSetBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ExtremalChoice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntiholeCompletion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_6
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_5
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_4

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_5`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_5Part1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.Statements.S11
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Staircases PaperLib.PerfectGraph.Types.Staircases.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
namespace SPGT
section CoreHelpers
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*}

/-- Claim (9) in 11.5: any connected `S ⊆ F` meeting `F_v, F_{q_k}` meets `F_{u₀}` and `F_{w₀}`. -/
private theorem core_claim9 [Finite V] {G : SimpleGraph V} (hG : Berge G)
    {A C B F Q : Set V} {u₀ w₀ v qk a₁ bb₁ a₂ bb₂ : V} {pq : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C)) (hQout : ∀ q ∈ Q, q ∉ (A ∪ B ∪ C) ∪ F)
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f)
    (hw₀RS : IsRightStar G A C B w₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (hu₀notpq : u₀ ∉ pq) (hw₀notpq : w₀ ∉ pq)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hqkS : qk ∉ A ∪ B ∪ C)
    (hpqFrom : IsAntipathFrom G pq v qk) (hpqlen2 : 2 ≤ pq.length)
    (hpqQ : ∀ z ∈ pq, z ≠ v → z ∈ Q) (hprefAB : ∀ z ∈ pq, z ≠ qk → ∀ x ∈ A ∪ B, G.Adj z x)
    (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (claim5 : Even pq.length)
    (ha₁X : a₁ ∈ A ∧ G.Adj qk a₁) (ha₂Y : a₂ ∈ A ∧ ¬ G.Adj qk a₂)
    (hb₁B : bb₁ ∈ B) (hb₂B : bb₂ ∈ B) (hb₁B₂ : ¬ G.Adj qk bb₁) (hb₂B₁ : G.Adj qk bb₂)
    (claim8a : ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f)
    (S : Set V) (hSF : S ⊆ F) (hSconn : ConnectedSet G S)
    (hSv : ∃ f ∈ S, G.Adj v f) (_hSq : ∃ f ∈ S, G.Adj qk f) :
    (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f) := by
  have := Fintype.ofFinite V
  classical
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁X.1)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  have hb₂pq : ∀ x ∈ pq, G.Adj bb₂ x := by
    intro x hx
    by_cases hxqk : x = qk
    · rw [hxqk]; exact hb₂B₁.symm
    · exact (hprefAB x hx hxqk bb₂ (Or.inr hb₂B)).symm
  have ha₁pq : ∀ x ∈ pq, G.Adj a₁ x := by
    intro x hx
    by_cases hxqk : x = qk
    · rw [hxqk]; exact ha₁X.2.symm
    · exact (hprefAB x hx hxqk a₁ (Or.inl ha₁X.1)).symm
  by_contra hcon
  obtain ⟨f0, hf0S, hf0v⟩ := hSv
  have hFpex : ∃ Fp : Set V, Fp ⊆ F ∧ ConnectedSet G Fp ∧ S ⊆ Fp ∧
      (((∃ f ∈ Fp, G.Adj u₀ f) ∧ ¬ ∃ f ∈ Fp, G.Adj w₀ f) ∨
       ((∃ f ∈ Fp, G.Adj w₀ f) ∧ ¬ ∃ f ∈ Fp, G.Adj u₀ f)) := by
    by_cases hSu : ∃ f ∈ S, G.Adj u₀ f
    · exact ⟨S, hSF, hSconn, subset_rfl, Or.inl ⟨hSu, fun h => hcon ⟨hSu, h⟩⟩⟩
    by_cases hSw : ∃ f ∈ S, G.Adj w₀ f
    · exact ⟨S, hSF, hSconn, subset_rfl, Or.inr ⟨hSw, hSu⟩⟩
    · have hSsubFT : S ⊆ F \ {x : V | x ∈ F ∧ (G.Adj u₀ x ∨ G.Adj w₀ x)} := by
        intro x hx
        refine ⟨hSF hx, ?_⟩
        rintro ⟨-, h | h⟩
        · exact hSu ⟨x, hx, h⟩
        · exact hSw ⟨x, hx, h⟩
      obtain ⟨U, hU, hf0U⟩ :=
        ComponentsOfSetBasics.exists_isComponent_mem G
          (F \ {x : V | x ∈ F ∧ (G.Adj u₀ x ∨ G.Adj w₀ x)}) (hSsubFT hf0S)
      have hSU : S ⊆ U := by
        have hconn : ConnectedSet G (S ∪ U) :=
          ConnectedSetUnionAttach.connectedSet_union hSconn hU.2.1 (Or.inl ⟨f0, hf0S, hf0U⟩)
        have heq : S ∪ U = U :=
          hU.2.2 (S ∪ U) Set.subset_union_right (Set.union_subset hSsubFT hU.1) hconn
        exact fun x hx => heq ▸ (Or.inl hx : x ∈ S ∪ U)
      obtain ⟨t, htF, htadj⟩ := hu₀F
      have htT : t ∈ {x : V | x ∈ F ∧ (G.Adj u₀ x ∨ G.Adj w₀ x)} := ⟨htF, Or.inl htadj⟩
      have htU : t ∉ U := fun hc => (hU.1 hc).2 htT
      obtain ⟨x, hxF, hxU, y, hyU, hxy⟩ :=
        Aux.exists_cross_edge hFconn (fun z hz => (hU.1 hz).1) hf0U htF htU
      have hxconn : ConnectedSet G (U ∪ {x}) :=
        ConnectedSetUnionAttach.connectedSet_union_singleton hU.2.1 ⟨y, hyU, hxy⟩
      have hxT : x ∈ {z : V | z ∈ F ∧ (G.Adj u₀ z ∨ G.Adj w₀ z)} := by
        by_contra hcT
        have heq : U ∪ {x} = U :=
          hU.2.2 (U ∪ {x}) Set.subset_union_left
            (Set.union_subset hU.1 (Set.singleton_subset_iff.mpr ⟨hxF, hcT⟩)) hxconn
        exact hxU (heq ▸ (Or.inr rfl : x ∈ U ∪ {x}))
      have hUnoT : ∀ z ∈ U, ¬ G.Adj u₀ z ∧ ¬ G.Adj w₀ z := by
        intro z hz
        exact ⟨fun hcadj => (hU.1 hz).2 ⟨(hU.1 hz).1, Or.inl hcadj⟩,
          fun hcadj => (hU.1 hz).2 ⟨(hU.1 hz).1, Or.inr hcadj⟩⟩
      refine ⟨U ∪ {x},
        Set.union_subset (fun z hz => (hU.1 hz).1) (Set.singleton_subset_iff.mpr hxF),
        hxconn, fun z hz => Or.inl (hSU hz), ?_⟩
      rcases hxT.2 with h | h
      · refine Or.inl ⟨⟨x, Or.inr rfl, h⟩, ?_⟩
        rintro ⟨f, hf, hadj⟩
        rcases hf with hf | hf
        · exact (hUnoT f hf).2 hadj
        · exact claim8a x hxF h ((Set.mem_singleton_iff.mp hf) ▸ hadj)
      · refine Or.inr ⟨⟨x, Or.inr rfl, h⟩, ?_⟩
        rintro ⟨f, hf, hadj⟩
        rcases hf with hf | hf
        · exact (hUnoT f hf).1 hadj
        · exact claim8a x hxF ((Set.mem_singleton_iff.mp hf) ▸ hadj) h
  obtain ⟨Fp, hFpF, hFpconn, hSFp, hcase⟩ := hFpex
  have hvFp : ∃ f ∈ Fp, G.Adj v f := ⟨f0, hSFp hf0S, hf0v⟩
  rcases hcase with ⟨hnear, hfar⟩ | ⟨hnear, hfar⟩
  · exact core_step9 hG hFout hFanti hQout hvF hqkS hpqFrom hpqlen2 hpqQ hprefAB hSnotpq claim5
      Fp w₀ u₀ bb₁ bb₂ a₁ hFpF hFpconn hvFp hnear hfar
      (Or.inr hb₁B) hb₂S ha₁S hw₀RS.1 hw₀notpq hu₀notpq hw₀nF hu₀nF
      hvnw₀ (Ne.symm hvnew₀) hw₀Q (hw₀RS.2.1 bb₁ hb₁B) hb₁B₂
      hvnu₀ (Ne.symm hvneu₀) hu₀Q
      (fun hc => hu₀LS.2.2 bb₂ (Or.inl hb₂B) hc.symm)
      (fun hc => hu₀LS.1 (hc ▸ hb₂S)) hb₂pq ha₁pq (hu₀LS.2.1 a₁ ha₁X.1).symm
  · exact core_step9 hG hFout hFanti hQout hvF hqkS hpqFrom hpqlen2 hpqQ hprefAB hSnotpq claim5
      Fp u₀ w₀ a₂ a₁ bb₂ hFpF hFpconn hvFp hnear hfar
      (Or.inl ha₂Y.1) ha₁S hb₂S hu₀LS.1 hu₀notpq hw₀notpq hu₀nF hw₀nF
      hvnu₀ (Ne.symm hvneu₀) hu₀Q (hu₀LS.2.1 a₂ ha₂Y.1) ha₂Y.2
      hvnw₀ (Ne.symm hvnew₀) hw₀Q
      (fun hc => hw₀RS.2.2 a₁ (Or.inl ha₁X.1) hc.symm)
      (fun hc => hw₀RS.1 (hc ▸ ha₁S)) ha₁pq hb₂pq (hw₀RS.2.1 bb₂ hb₂B).symm

/-- Closing contradiction in 11.5 from the two opposite-parity holes around `PP`. -/
private theorem core_final_contradiction {G : SimpleGraph V} (hG : Berge G)
    {A C B F Q : Set V} {u₀ w₀ v qk a₁ bb₂ f1 fn : V} {PP : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFanti : SPGT.Anticomplete G F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (hvS : v ∉ A ∪ B ∪ C) (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hqkQ : qk ∈ Q) (hqknF : qk ∉ F) (hqkneu₀ : qk ≠ u₀) (hqknew₀ : qk ≠ w₀)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (ha₁A : a₁ ∈ A) (hb₂B : bb₂ ∈ B)
    (hPPint : ∀ x ∈ SPGT.interior PP, x ∈ F) (hPintFrom : IsPathFrom G (SPGT.interior PP) f1 fn)
    (hu₀f1 : G.Adj u₀ f1) (hw₀fn : G.Adj w₀ fn)
    (hu₀uniq : ∀ z ∈ SPGT.interior PP, G.Adj u₀ z → z = f1)
    (hw₀uniq : ∀ z ∈ SPGT.interior PP, G.Adj w₀ z → z = fn)
    (claim8a : ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f)
    (claim8v : ∃ z ∈ SPGT.interior PP, G.Adj v z)
    (claim8q : ∃ z ∈ SPGT.interior PP, G.Adj qk z)
    (claim9 : ∀ S : Set V, S ⊆ F → ConnectedSet G S → (∃ f ∈ S, G.Adj v f) →
      (∃ f ∈ S, G.Adj qk f) → (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f)) : False := by
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  have hVSnotF : ∀ y ∈ A ∪ B ∪ C, y ∉ F := fun y hy hc => hFout y hc hy
  have hintdisj : ∀ (R : List V), (∀ t ∈ R, t ∉ F) → ∀ x ∈ SPGT.interior PP, x ∉ R :=
    fun R hR x hx hc => hR x hc (hPPint x hx)
  have hf1nefn : f1 ≠ fn := by
    intro hc
    exact claim8a f1 (hPPint f1 (PathBasics.isPathFrom_ends_mem hPintFrom).1) hu₀f1
      (hc.symm ▸ hw₀fn)
  have hLpos : 2 ≤ (SPGT.interior PP).length := Aux.len_ge_two hPintFrom hf1nefn
  have hf10 : (SPGT.interior PP)[0]'(by omega) = f1 :=
    PathBasics.getElem_zero_of_head? hPintFrom.2.1 (by omega)
  have hfnl : (SPGT.interior PP)[(SPGT.interior PP).length - 1]'(by omega) = fn :=
    PathBasics.getElem_last_of_getLast? hPintFrom.2.2 (by omega)
  have hb₂nev : bb₂ ≠ v := fun hc => hvS (hc ▸ hb₂S)
  have hw₀neb₂ : w₀ ≠ bb₂ := fun hc => hw₀RS.1 (hc ▸ hb₂S)
  have hvnea₁ : v ≠ a₁ := fun hc => hvS (hc ▸ ha₁S)
  have ha₁neu₀ : a₁ ≠ u₀ := fun hc => hu₀LS.1 (hc ▸ ha₁S)
  have hmemslice : ∀ (a b c : ℕ) (hab : a ≤ b) (hb : b < (SPGT.interior PP).length)
      (hc : c < (SPGT.interior PP).length), a ≤ c → c ≤ b →
      ((SPGT.interior PP)[c]'hc) ∈ ((SPGT.interior PP).drop a).take (b - a + 1) := by
    intro a b c hab hb hc h1 h2
    rw [PathBasics.mem_slice_iff (SPGT.interior PP) hab hb]
    exact ⟨c, hc, h1, h2, rfl⟩
  have hslice : ∀ (a b : ℕ) (ha : a < (SPGT.interior PP).length)
      (hb : b < (SPGT.interior PP).length), a ≤ b →
      (∃ x ∈ ((SPGT.interior PP).drop a).take (b - a + 1), G.Adj v x) →
      (∃ x ∈ ((SPGT.interior PP).drop a).take (b - a + 1), G.Adj qk x) →
      a = 0 ∧ b = (SPGT.interior PP).length - 1 := by
    intro a b ha hb hab hvx hqx
    have hSl : IsPathList G (((SPGT.interior PP).drop a).take (b - a + 1)) := by
      rcases Nat.lt_or_ge a b with h | h
      · exact PathBasics.isPathList_slice hPintFrom.1 h hb
      · have hab' : b = a := by omega
        subst hab'
        simp only [Nat.sub_self]
        exact PathBasics.isPathList_take (PathBasics.isPathList_drop hPintFrom.1 ha) (by omega)
    have hslmem : ∀ x ∈ ((SPGT.interior PP).drop a).take (b - a + 1),
        ∃ (k : ℕ) (hk : k < (SPGT.interior PP).length), a ≤ k ∧ k ≤ b ∧
          ((SPGT.interior PP)[k]'hk) = x :=
      fun x hx => (PathBasics.mem_slice_iff (SPGT.interior PP) hab hb).mp hx
    have hslsubint : ∀ x ∈ ((SPGT.interior PP).drop a).take (b - a + 1),
        x ∈ SPGT.interior PP := by
      intro x hx
      obtain ⟨k, hk, -, -, hkx⟩ := hslmem x hx
      rw [← hkx]
      exact List.getElem_mem hk
    obtain ⟨hex1, hex2⟩ :=
      claim9 {x : V | x ∈ ((SPGT.interior PP).drop a).take (b - a + 1)}
        (fun x hx => hPPint x (hslsubint x hx))
        (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hSl) hvx hqx
    obtain ⟨g1, hg1, hg1adj⟩ := hex1
    obtain ⟨g2, hg2, hg2adj⟩ := hex2
    have hg1f1 : g1 = f1 := hu₀uniq g1 (hslsubint g1 hg1) hg1adj
    have hg2fn : g2 = fn := hw₀uniq g2 (hslsubint g2 hg2) hg2adj
    obtain ⟨k1, hk1, hk1a, hk1b, hk1x⟩ := hslmem g1 hg1
    obtain ⟨k2, hk2, hk2a, hk2b, hk2x⟩ := hslmem g2 hg2
    have hk10 : k1 = 0 := by
      have hEq : ((SPGT.interior PP)[k1]'hk1) = ((SPGT.interior PP)[0]'(by omega)) := by
        rw [hk1x, hg1f1, hf10]
      exact (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hPintFrom.1)).mp hEq
    have hk2l : k2 = (SPGT.interior PP).length - 1 := by
      have hEq : ((SPGT.interior PP)[k2]'hk2)
          = ((SPGT.interior PP)[(SPGT.interior PP).length - 1]'(by omega)) := by
        rw [hk2x, hg2fn, hfnl]
      exact (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hPintFrom.1)).mp hEq
    exact ⟨by omega, by omega⟩
  have hcontraI : G.Adj v f1 → G.Adj qk fn →
      (∀ z ∈ SPGT.interior PP, G.Adj v z → z = f1) →
      (∀ z ∈ SPGT.interior PP, G.Adj qk z → z = fn) → False := by
    intro hvf1 hqkfn huniqv huniqq
    have hR1 : IsPathFrom G [qk, u₀] qk u₀ :=
      ⟨PathBasics.isPathList_pair (hu₀Q qk hqkQ).symm, rfl, by simp⟩
    have hcross1 : ∀ x ∈ SPGT.interior PP, ∀ t ∈ [qk, u₀],
        (G.Adj x t ↔ (x = fn ∧ t = qk) ∨ (x = f1 ∧ t = u₀)) := by
      intro x hx t ht
      have htc : t = qk ∨ t = u₀ := by simpa using ht
      rcases htc with h | h <;> rw [h]
      · constructor
        · intro hadj
          exact Or.inl ⟨huniqq x hx hadj.symm, rfl⟩
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · rw [h1]; exact hqkfn.symm
          · exact absurd h2 hqkneu₀
      · constructor
        · intro hadj
          exact Or.inr ⟨hu₀uniq x hx hadj.symm, rfl⟩
        · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact absurd h2.symm hqkneu₀
          · rw [h1]; exact hu₀f1.symm
    have hhole1 : IsHoleList G (SPGT.interior PP ++ [qk, u₀]) := by
      refine PathGlue.glue_hole hPintFrom hR1 (hintdisj [qk, u₀] ?_) hcross1
        (by simp only [List.length_cons, List.length_nil]; omega)
      intro t ht
      have htc : t = qk ∨ t = u₀ := by simpa using ht
      rcases htc with h | h
      · rw [h]; exact hqknF
      · rw [h]; exact hu₀nF
    have hR2 : IsPathFrom G [w₀, bb₂, v] w₀ v :=
      ⟨Aux.isPathList_three (by simp [hw₀neb₂, hb₂nev, Ne.symm hvnew₀])
        (hw₀RS.2.1 bb₂ hb₂B) (hvAB bb₂ (Or.inr hb₂B)).symm hvnw₀, rfl, by simp⟩
    have hcross2 : ∀ x ∈ SPGT.interior PP, ∀ t ∈ [w₀, bb₂, v],
        (G.Adj x t ↔ (x = fn ∧ t = w₀) ∨ (x = f1 ∧ t = v)) := by
      intro x hx t ht
      have htc : t = w₀ ∨ t = bb₂ ∨ t = v := by simpa using ht
      rcases htc with h | h | h <;> rw [h]
      · constructor
        · intro hadj
          exact Or.inl ⟨hw₀uniq x hx hadj.symm, rfl⟩
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · rw [h1]; exact hw₀fn.symm
          · exact absurd h2.symm hvnew₀
      · exact iff_of_false (hFanti x (hPPint x hx) bb₂ hb₂S)
          (by rintro (⟨-, h2⟩ | ⟨-, h2⟩); exacts [hw₀neb₂ h2.symm, hb₂nev h2])
      · constructor
        · intro hadj
          exact Or.inr ⟨huniqv x hx hadj.symm, rfl⟩
        · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact absurd h2 hvnew₀
          · rw [h1]; exact hvf1.symm
    have hhole2 : IsHoleList G (SPGT.interior PP ++ [w₀, bb₂, v]) := by
      refine PathGlue.glue_hole hPintFrom hR2 (hintdisj [w₀, bb₂, v] ?_) hcross2
        (by simp only [List.length_cons, List.length_nil]; omega)
      intro t ht
      have htc : t = w₀ ∨ t = bb₂ ∨ t = v := by simpa using ht
      rcases htc with h | h | h
      · rw [h]; exact hw₀nF
      · rw [h]; exact hVSnotF bb₂ hb₂S
      · rw [h]; exact hvF
    have hev1 := hG.1 _ hhole1
    have hev2 := hG.1 _ hhole2
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev1 hev2
    rw [Nat.even_iff] at hev1 hev2
    omega
  have hcontraII : G.Adj qk f1 → G.Adj v fn →
      (∀ z ∈ SPGT.interior PP, G.Adj qk z → z = f1) →
      (∀ z ∈ SPGT.interior PP, G.Adj v z → z = fn) → False := by
    intro hqkf1 hvfn huniqq huniqv
    have hR1 : IsPathFrom G [w₀, qk] w₀ qk :=
      ⟨PathBasics.isPathList_pair (hw₀Q qk hqkQ), rfl, by simp⟩
    have hcross1 : ∀ x ∈ SPGT.interior PP, ∀ t ∈ [w₀, qk],
        (G.Adj x t ↔ (x = fn ∧ t = w₀) ∨ (x = f1 ∧ t = qk)) := by
      intro x hx t ht
      have htc : t = w₀ ∨ t = qk := by simpa using ht
      rcases htc with h | h <;> rw [h]
      · constructor
        · intro hadj
          exact Or.inl ⟨hw₀uniq x hx hadj.symm, rfl⟩
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · rw [h1]; exact hw₀fn.symm
          · exact absurd h2.symm hqknew₀
      · constructor
        · intro hadj
          exact Or.inr ⟨huniqq x hx hadj.symm, rfl⟩
        · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact absurd h2 hqknew₀
          · rw [h1]; exact hqkf1.symm
    have hhole1 : IsHoleList G (SPGT.interior PP ++ [w₀, qk]) := by
      refine PathGlue.glue_hole hPintFrom hR1 (hintdisj [w₀, qk] ?_) hcross1
        (by simp only [List.length_cons, List.length_nil]; omega)
      intro t ht
      have htc : t = w₀ ∨ t = qk := by simpa using ht
      rcases htc with h | h
      · rw [h]; exact hw₀nF
      · rw [h]; exact hqknF
    have hR2 : IsPathFrom G [v, a₁, u₀] v u₀ :=
      ⟨Aux.isPathList_three (by simp [hvnea₁, ha₁neu₀, hvneu₀])
        (hvAB a₁ (Or.inl ha₁A)) (hu₀LS.2.1 a₁ ha₁A).symm (fun hc => hvnu₀ hc.symm),
        rfl, by simp⟩
    have hcross2 : ∀ x ∈ SPGT.interior PP, ∀ t ∈ [v, a₁, u₀],
        (G.Adj x t ↔ (x = fn ∧ t = v) ∨ (x = f1 ∧ t = u₀)) := by
      intro x hx t ht
      have htc : t = v ∨ t = a₁ ∨ t = u₀ := by simpa using ht
      rcases htc with h | h | h <;> rw [h]
      · constructor
        · intro hadj
          exact Or.inl ⟨huniqv x hx hadj.symm, rfl⟩
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · rw [h1]; exact hvfn.symm
          · exact absurd h2 hvneu₀
      · exact iff_of_false (hFanti x (hPPint x hx) a₁ ha₁S)
          (by rintro (⟨-, h2⟩ | ⟨-, h2⟩); exacts [hvnea₁ h2.symm, ha₁neu₀ h2])
      · constructor
        · intro hadj
          exact Or.inr ⟨hu₀uniq x hx hadj.symm, rfl⟩
        · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact absurd h2.symm hvneu₀
          · rw [h1]; exact hu₀f1.symm
    have hhole2 : IsHoleList G (SPGT.interior PP ++ [v, a₁, u₀]) := by
      refine PathGlue.glue_hole hPintFrom hR2 (hintdisj [v, a₁, u₀] ?_) hcross2
        (by simp only [List.length_cons, List.length_nil]; omega)
      intro t ht
      have htc : t = v ∨ t = a₁ ∨ t = u₀ := by simpa using ht
      rcases htc with h | h | h
      · rw [h]; exact hvF
      · rw [h]; exact hVSnotF a₁ ha₁S
      · rw [h]; exact hu₀nF
    have hev1 := hG.1 _ hhole1
    have hev2 := hG.1 _ hhole2
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev1 hev2
    rw [Nat.even_iff] at hev1 hev2
    omega
  obtain ⟨zv, hzvint, hzvadj⟩ := claim8v
  obtain ⟨zq, hzqint, hzqadj⟩ := claim8q
  obtain ⟨av, hav, havz⟩ := List.getElem_of_mem hzvint
  obtain ⟨bq, hbq, hbqz⟩ := List.getElem_of_mem hzqint
  rcases Nat.le_total av bq with hle | hle
  · have hmem1 : ((SPGT.interior PP)[av]'hav) ∈
        ((SPGT.interior PP).drop av).take (bq - av + 1) :=
      hmemslice av bq av hle hbq hav (le_refl av) hle
    have hmem2 : ((SPGT.interior PP)[bq]'hbq) ∈
        ((SPGT.interior PP).drop av).take (bq - av + 1) :=
      hmemslice av bq bq hle hbq hbq hle (le_refl bq)
    have hadjv : G.Adj v ((SPGT.interior PP)[av]'hav) := by rw [havz]; exact hzvadj
    have hadjq : G.Adj qk ((SPGT.interior PP)[bq]'hbq) := by rw [hbqz]; exact hzqadj
    obtain ⟨hav0, hbql⟩ := hslice av bq hav hbq hle ⟨_, hmem1, hadjv⟩ ⟨_, hmem2, hadjq⟩
    have hvf1 : G.Adj v f1 := by
      rw [← hf10, ← Aux.getElem_eq_index (SPGT.interior PP) hav (by omega) hav0, havz]
      exact hzvadj
    have hqkfn : G.Adj qk fn := by
      rw [← hfnl, ← Aux.getElem_eq_index (SPGT.interior PP) hbq (by omega) hbql, hbqz]
      exact hzqadj
    refine hcontraI hvf1 hqkfn ?_ ?_
    · intro z hz hzadj
      obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem hz
      have hcle : c ≤ (SPGT.interior PP).length - 1 := by omega
      have hm1 : ((SPGT.interior PP)[c]'hc) ∈
          ((SPGT.interior PP).drop c).take ((SPGT.interior PP).length - 1 - c + 1) :=
        hmemslice c ((SPGT.interior PP).length - 1) c hcle (by omega) hc (le_refl c) hcle
      have hm2 : ((SPGT.interior PP)[(SPGT.interior PP).length - 1]'(by omega)) ∈
          ((SPGT.interior PP).drop c).take ((SPGT.interior PP).length - 1 - c + 1) :=
        hmemslice c ((SPGT.interior PP).length - 1) ((SPGT.interior PP).length - 1) hcle
          (by omega) (by omega) hcle (le_refl _)
      have ha1 : G.Adj v ((SPGT.interior PP)[c]'hc) := by rw [hcz]; exact hzadj
      have ha2 : G.Adj qk ((SPGT.interior PP)[(SPGT.interior PP).length - 1]'(by omega)) := by
        rw [hfnl]; exact hqkfn
      have hres := hslice c ((SPGT.interior PP).length - 1) hc (by omega) hcle
        ⟨_, hm1, ha1⟩ ⟨_, hm2, ha2⟩
      rw [← hcz, ← hf10]
      exact Aux.getElem_eq_index _ hc (by omega) hres.1
    · intro z hz hzadj
      obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem hz
      have hcle : (0 : ℕ) ≤ c := Nat.zero_le c
      have hm1 : ((SPGT.interior PP)[0]'(by omega)) ∈
          ((SPGT.interior PP).drop 0).take (c - 0 + 1) :=
        hmemslice 0 c 0 hcle hc (by omega) (le_refl 0) hcle
      have hm2 : ((SPGT.interior PP)[c]'hc) ∈
          ((SPGT.interior PP).drop 0).take (c - 0 + 1) :=
        hmemslice 0 c c hcle hc hc hcle (le_refl c)
      have ha1 : G.Adj v ((SPGT.interior PP)[0]'(by omega)) := by rw [hf10]; exact hvf1
      have ha2 : G.Adj qk ((SPGT.interior PP)[c]'hc) := by rw [hcz]; exact hzadj
      have hres := hslice 0 c (by omega) hc hcle ⟨_, hm1, ha1⟩ ⟨_, hm2, ha2⟩
      rw [← hcz, ← hfnl]
      exact Aux.getElem_eq_index _ hc (by omega) hres.2
  · have hmem1 : ((SPGT.interior PP)[av]'hav) ∈
        ((SPGT.interior PP).drop bq).take (av - bq + 1) :=
      hmemslice bq av av hle hav hav hle (le_refl av)
    have hmem2 : ((SPGT.interior PP)[bq]'hbq) ∈
        ((SPGT.interior PP).drop bq).take (av - bq + 1) :=
      hmemslice bq av bq hle hav hbq (le_refl bq) hle
    have hadjv : G.Adj v ((SPGT.interior PP)[av]'hav) := by rw [havz]; exact hzvadj
    have hadjq : G.Adj qk ((SPGT.interior PP)[bq]'hbq) := by rw [hbqz]; exact hzqadj
    obtain ⟨hbq0, havl⟩ := hslice bq av hbq hav hle ⟨_, hmem1, hadjv⟩ ⟨_, hmem2, hadjq⟩
    have hqkf1 : G.Adj qk f1 := by
      rw [← hf10, ← Aux.getElem_eq_index (SPGT.interior PP) hbq (by omega) hbq0, hbqz]
      exact hzqadj
    have hvfn : G.Adj v fn := by
      rw [← hfnl, ← Aux.getElem_eq_index (SPGT.interior PP) hav (by omega) havl, havz]
      exact hzvadj
    refine hcontraII hqkf1 hvfn ?_ ?_
    · intro z hz hzadj
      obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem hz
      have hcle : c ≤ (SPGT.interior PP).length - 1 := by omega
      have hm1 : ((SPGT.interior PP)[(SPGT.interior PP).length - 1]'(by omega)) ∈
          ((SPGT.interior PP).drop c).take ((SPGT.interior PP).length - 1 - c + 1) :=
        hmemslice c ((SPGT.interior PP).length - 1) ((SPGT.interior PP).length - 1) hcle
          (by omega) (by omega) hcle (le_refl _)
      have hm2 : ((SPGT.interior PP)[c]'hc) ∈
          ((SPGT.interior PP).drop c).take ((SPGT.interior PP).length - 1 - c + 1) :=
        hmemslice c ((SPGT.interior PP).length - 1) c hcle (by omega) hc (le_refl c) hcle
      have ha1 : G.Adj v ((SPGT.interior PP)[(SPGT.interior PP).length - 1]'(by omega)) := by
        rw [hfnl]; exact hvfn
      have ha2 : G.Adj qk ((SPGT.interior PP)[c]'hc) := by rw [hcz]; exact hzadj
      have hres := hslice c ((SPGT.interior PP).length - 1) hc (by omega) hcle
        ⟨_, hm1, ha1⟩ ⟨_, hm2, ha2⟩
      rw [← hcz, ← hf10]
      exact Aux.getElem_eq_index _ hc (by omega) hres.1
    · intro z hz hzadj
      obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem hz
      have hcle : (0 : ℕ) ≤ c := Nat.zero_le c
      have hm1 : ((SPGT.interior PP)[c]'hc) ∈
          ((SPGT.interior PP).drop 0).take (c - 0 + 1) :=
        hmemslice 0 c c hcle hc hc hcle (le_refl c)
      have hm2 : ((SPGT.interior PP)[0]'(by omega)) ∈
          ((SPGT.interior PP).drop 0).take (c - 0 + 1) :=
        hmemslice 0 c 0 hcle hc (by omega) (le_refl 0) hcle
      have ha1 : G.Adj v ((SPGT.interior PP)[c]'hc) := by rw [hcz]; exact hzadj
      have ha2 : G.Adj qk ((SPGT.interior PP)[0]'(by omega)) := by rw [hf10]; exact hqkf1
      have hres := hslice 0 c (by omega) hc hcle ⟨_, hm1, ha1⟩ ⟨_, hm2, ha2⟩
      rw [← hcz, ← hfnl]
      exact Aux.getElem_eq_index _ hc (by omega) hres.2

end CoreHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

open PaperLib.PerfectGraph.ProofLemmas in
omit [DecidableEq V] [Fintype V] in
/-- The body of the printed proof of 11.5, for a 1-breaker `(S, F, Q)` chosen with
`|F| + |Q|` maximum *"(possibly exchanging "left" and "right")"*, in a graph that admits no
balanced skew partition.  The paper's claims (1)-(9) are the `have`s below, in order. -/
theorem core [Finite V] {G : SimpleGraph V} (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {A C B F Q : Set V} (hbr : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V,
      (IsOneBreaker G A C B F' Q' ∨ IsOneBreaker G B C A F' Q') →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hSC, ⟨hFout, hFconn, hFanti, ⟨u₀, hu₀LS, hu₀F⟩, ⟨w₀, hw₀RS, hw₀F⟩⟩,
    ⟨hQout, hQanti⟩, ⟨hAnb, hBnb⟩, hQnbr, ⟨z₀, hz₀LS, hz₀F, hz₀Q⟩, hQnoLS⟩ := id hbr
  obtain ⟨⟨hdAB, hdAC, hdBC⟩, ⟨hAne, hBne⟩, hrungcov, hinstep, hpart⟩ := id hSC
  have hFsub : F ⊆ (A ∪ B ∪ C)ᶜ := fun f hf => hFout f hf
  -- PAPER: *"Let `N` be the set of vertices of `G` not in `F` but with a neighbour in `F`."*
  set N : Set V := {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} with hNdef
  -- PAPER: *"Hence `Q ⊆ N`, and every left- or right-star with a neighbour in `F` is in `N`."*
  have hNnotS : ∀ x ∈ N, x ∉ A ∪ B ∪ C := by
    intro x hx hxS
    obtain ⟨f, hf, hadj⟩ := hx.2
    exact hFanti f hf x hxS hadj.symm
  have hQN : Q ⊆ N := fun q hq => ⟨fun hc => hQout q hq (Or.inr hc), (hQnbr q hq).1⟩
  have hLSN : ∀ x : V, IsLeftStar G A C B x → (∃ f ∈ F, G.Adj x f) → x ∈ N := by
    intro x hx hxF
    obtain ⟨y, hy⟩ := hAne
    exact ⟨Aux.star_notMem_F hFanti (Or.inl (Or.inl hy)) (hx.2.1 y hy), hxF⟩
  have hRSN : ∀ x : V, IsRightStar G A C B x → (∃ f ∈ F, G.Adj x f) → x ∈ N := by
    intro x hx hxF
    obtain ⟨y, hy⟩ := hBne
    exact ⟨Aux.star_notMem_F hFanti (Or.inl (Or.inr hy)) (hx.2.1 y hy), hxF⟩
  -- ==================================================================================
  -- (1) PAPER: *"Every vertex in `N` has a neighbour in `A ∪ B ∪ C`."*
  -- ==================================================================================
  have claim1 : ∀ x ∈ N, ∃ y ∈ A ∪ B ∪ C, G.Adj x y := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := hx.1
    have hxS : x ∉ A ∪ B ∪ C := hNnotS x hx
    have hxQ : x ∉ Q := by
      intro hq
      obtain ⟨y, hy, hadj⟩ := (hQnbr x hq).2
      exact hcon y hy hadj
    -- PAPER: *"Let `F' = F ∪ {v}`. … It follows that the hypotheses of the theorem remain
    -- true, contrary to the maximality of `|F| + |Q|`."*
    have hbr' : IsOneBreaker G A C B (F ∪ {x}) Q := by
      refine ⟨hSC, ⟨?_, ?_, ?_, ⟨u₀, hu₀LS, ?_⟩, ⟨w₀, hw₀RS, ?_⟩⟩, ⟨?_, hQanti⟩,
        ⟨hAnb, hBnb⟩, ?_, ⟨z₀, hz₀LS, ?_, hz₀Q⟩, hQnoLS⟩
      · rintro v (hv | hv)
        · exact hFout v hv
        · exact (Set.mem_singleton_iff.mp hv) ▸ hxS
      · exact ConnectedSetUnionAttach.connectedSet_union_singleton hFconn hx.2
      · rintro v (hv | hv) y hy
        · exact hFanti v hv y hy
        · exact (Set.mem_singleton_iff.mp hv) ▸ hcon y hy
      · obtain ⟨f, hf, ha⟩ := hu₀F; exact ⟨f, Or.inl hf, ha⟩
      · obtain ⟨f, hf, ha⟩ := hw₀F; exact ⟨f, Or.inl hf, ha⟩
      · intro q hq
        rintro (hc | hc | hc)
        · exact hQout q hq (Or.inl hc)
        · exact hQout q hq (Or.inr hc)
        · exact hxQ ((Set.mem_singleton_iff.mp hc) ▸ hq)
      · intro q hq
        obtain ⟨f, hf, ha⟩ := (hQnbr q hq).1
        exact ⟨⟨f, Or.inl hf, ha⟩, (hQnbr q hq).2⟩
      · obtain ⟨f, hf, ha⟩ := hz₀F; exact ⟨f, Or.inl hf, ha⟩
    have hle := hmax (F ∪ {x}) Q (Or.inl hbr')
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hxF F.toFinite] at hle
    omega
  -- ==================================================================================
  -- (2) PAPER: *"There is no left- or right-star in `Q`, and every left- and right-star
  --     with a neighbour in `F` is `Q`-complete."*
  -- ==================================================================================
  -- The first half is 11.4 applied to `Q` itself: its first bullet is exactly the
  -- configuration the paper rules out.
  have hno114 : ¬ ∃ w : V, IsRightStar G A C B w ∧ (∃ f ∈ F, G.Adj w f) ∧
      ∃ q ∈ Q, ¬ G.Adj w q := by
    intro hex
    exact thm_11_4 G hG hK4 hprism A C B hSC F hFsub hFconn hFanti
      ⟨Q, fun q hq => hQout q hq, hQanti, hex, hBnb, ⟨z₀, hz₀LS, hz₀F, hz₀Q⟩,
        fun q hq => (hQnbr q hq).1, fun q hq => (hQnbr q hq).2, hQnoLS⟩
  have claim2a : ∀ q ∈ Q, ¬ IsRightStar G A C B q := by
    intro q hq hRS
    exact hno114 ⟨q, hRS, (hQnbr q hq).1, q, hq, G.irrefl⟩
  have claim2b : ∀ w : V, IsRightStar G A C B w → (∃ f ∈ F, G.Adj w f) →
      SPGT.VertexComplete G w Q := by
    intro w hRS hwF
    by_contra hcon
    simp only [SPGT.VertexComplete, not_forall] at hcon
    obtain ⟨q, hq⟩ := hcon
    obtain ⟨hqQ, hqadj⟩ := by simpa using hq
    exact hno114 ⟨w, hRS, hwF, q, hqQ, hqadj⟩
  -- PAPER: *"… and so all hypotheses of the theorem are true with "left" and "right"
  -- exchanged."*
  have hbrswap : IsOneBreaker G B C A F Q :=
    Aux.oneBreaker_swap hbr ⟨w₀, hw₀RS, hw₀F, claim2b w₀ hw₀RS hw₀F⟩ claim2a
  -- PAPER: *"It follows by the same argument, therefore, that every left-star with a
  -- neighbour in `F` is `Q`-complete."*
  have claim2c : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) →
      SPGT.VertexComplete G u Q := by
    intro u hLS huF
    by_contra hcon
    simp only [SPGT.VertexComplete, not_forall] at hcon
    obtain ⟨q, hq⟩ := hcon
    obtain ⟨hqQ, hqadj⟩ := by simpa using hq
    obtain ⟨hSC', ⟨hFout', hFconn', hFanti', -, -⟩, ⟨hQout', -⟩, -,
      hQnbr', ⟨z₁, hz₁LS, hz₁F, hz₁Q⟩, hQnoLS'⟩ := id hbrswap
    exact thm_11_4 G hG hK4 hprism B C A hSC' F (fun f hf => hFout' f hf) hFconn' hFanti'
      ⟨Q, fun q' hq' => hQout' q' hq', hQanti,
        ⟨u, Aux.isLeftStar_swap.mp hLS, huF, q, hqQ, hqadj⟩, hAnb,
        ⟨z₁, hz₁LS, hz₁F, hz₁Q⟩,
        fun q' hq' => (hQnbr' q' hq').1, fun q' hq' => (hQnbr' q' hq').2, hQnoLS'⟩
  -- ==================================================================================
  -- Shared data: the banister through `F`, the anticomponent `N₁ ⊇ Q`, and basic facts.
  -- ==================================================================================
  have hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
    rintro ⟨n, H, K', happ, -⟩
    exact hK4 ⟨n, H, K', happ⟩
  have hu₀N : u₀ ∈ N := hLSN u₀ hu₀LS hu₀F
  have hw₀N : w₀ ∈ N := hRSN w₀ hw₀RS hw₀F
  have hu₀nw₀ : u₀ ≠ w₀ := by
    obtain ⟨y, hy⟩ := hAne
    intro hc
    exact hw₀RS.2.2 y (Or.inl hy) (hc ▸ hu₀LS.2.1 y hy)
  obtain ⟨R₀, hban, -⟩ :=
    Aux.banister_through_F hFout hFanti hFconn hu₀LS hw₀RS hAne hBne hu₀F hw₀F
  obtain ⟨-, -, q₀, hq₀Q, -⟩ := id hAnb
  obtain ⟨N₁, hN₁, hQN₁, hq₀N₁⟩ := Aux.exists_anticomponent_containing hQN hQanti hq₀Q
  -- ==================================================================================
  -- (3) PAPER: *"There is a left- or right-star in `N₁`."*
  -- ==================================================================================
  have claim3 : ∃ s ∈ N₁, IsLeftStar G A C B s ∨ IsRightStar G A C B s :=
    core_claim3 hG hK4nd hno hSC hFout hFconn hFanti hu₀LS hu₀F hw₀RS hw₀F hban hN₁ hq₀N₁ claim1
  -- ==================================================================================
  -- PAPER: *"From (3), `N₁ ≠ Q`; and hence there is a vertex `v ∈ N \ Q` with a
  --     nonneighbour in `Q`."*
  -- ==================================================================================
  obtain ⟨sstar, hsN₁, hsStar⟩ := claim3
  have hsQ : sstar ∉ Q := by
    intro hq
    rcases hsStar with h | h
    · exact hQnoLS sstar hq h
    · exact claim2a sstar hq h
  obtain ⟨v, hvN₁, hvQ, q', hq'Q, hvq'⟩ :=
    Aux.exists_cross_edge (G := Gᶜ) hN₁.2.1 hQN₁ hq₀Q hsN₁ hsQ
  have hvN : v ∈ N := hN₁.1 hvN₁
  have hvF : v ∉ F := hvN.1
  have hvS : v ∉ A ∪ B ∪ C := hNnotS v hvN
  have hvnbQ : ∃ q ∈ Q, ¬ G.Adj v q :=
    ⟨q', hq'Q, ((SimpleGraph.compl_adj G v q').mp hvq').2⟩
  -- PAPER: *"`v` is not a left-star since all left-stars in `N` are `Q`-complete by (2)"*
  have hvnotLS : ¬ IsLeftStar G A C B v := by
    intro h
    obtain ⟨q, hqQ, hnadj⟩ := hvnbQ
    exact hnadj (claim2c v h hvN.2 q hqQ)
  have hvnotRS : ¬ IsRightStar G A C B v := by
    intro h
    obtain ⟨q, hqQ, hnadj⟩ := hvnbQ
    exact hnadj (claim2b v h hvN.2 q hqQ)
  -- PAPER: *"From the maximality of `|F| + |Q|`, replacing `Q` by `Q ∪ {v}` violates one of
  --     the hypotheses of the theorem."*
  have hQvanti : SPGT.AnticonnectedSet G (Q ∪ {v}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton hQanti ⟨q', hq'Q, hvq'⟩
  -- PAPER: *"so no left-star in `N` is `Q ∪ {v}`-complete.  Since they are all `Q`-complete,
  --     it follows that `v` is nonadjacent to every left-star in `N`."*
  have hvnadjLS : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → ¬ G.Adj u v :=
    core_v_nadj_star hbr (fun F' Q' h => hmax F' Q' (Or.inl h)) hvF hvS hvN.2 (claim1 v hvN)
      hvQ hvnotLS hQvanti claim2c
  -- PAPER: *"Similarly `v` is nonadjacent to every right-star in `N`."*
  have hvSswap : v ∉ B ∪ A ∪ C := by rw [Aux.union3_comm B A C]; exact hvS
  have hvSnbrswap : ∃ y ∈ B ∪ A ∪ C, G.Adj v y := by
    obtain ⟨y, hy, hadjy⟩ := claim1 v hvN
    exact ⟨y, by rw [Aux.union3_comm B A C]; exact hy, hadjy⟩
  have hvnadjRS : ∀ w : V, IsRightStar G A C B w → (∃ f ∈ F, G.Adj w f) → ¬ G.Adj w v := by
    intro w hw hwF
    exact core_v_nadj_star hbrswap (fun F' Q' h => hmax F' Q' (Or.inr h)) hvF hvSswap hvN.2
      hvSnbrswap hvQ (fun hc => hvnotRS (Aux.isRightStar_swap.mpr hc)) hQvanti
      (fun u hu huF => claim2b u (Aux.isRightStar_swap.mpr hu) huF)
      w (Aux.isRightStar_swap.mp hw) hwF
  have hvnu₀ : ¬ G.Adj u₀ v := hvnadjLS u₀ hu₀LS hu₀F
  have hvnw₀ : ¬ G.Adj w₀ v := hvnadjRS w₀ hw₀RS hw₀F
  -- ==================================================================================
  -- (4) PAPER: *"`v` is complete to `A ∪ B`."*
  -- ==================================================================================
  have hvnew₀ : v ≠ w₀ := fun hc => hvnotRS (hc ▸ hw₀RS)
  have hvneu₀ : v ≠ u₀ := fun hc => hvnotLS (hc ▸ hu₀LS)
  -- PAPER: *"By 11.2, `v` is a left-star, a contradiction."*
  have hvB : SPGT.VertexComplete G v B :=
    core_v_complete_B hG hK4 hSC hFout hFconn hFanti hu₀LS hu₀F hw₀RS hw₀F hban
      hvF hvS hvN.2 (claim1 v hvN) hvnotLS hvnotRS hvnw₀
  have hSCswap : StepConnected G B C A := Aux.stepConnected_swap hSC
  have hFoutswap : ∀ x ∈ F, x ∉ B ∪ A ∪ C := by
    intro x hx
    rw [Aux.union3_comm B A C]
    exact hFout x hx
  have hFantiswap : SPGT.Anticomplete G F (B ∪ A ∪ C) := by
    intro x hx y hy
    rw [Aux.union3_comm B A C] at hy
    exact hFanti x hx y hy
  obtain ⟨R₀', hban', -⟩ :=
    Aux.banister_through_F hFoutswap hFantiswap hFconn (Aux.isRightStar_swap.mp hw₀RS)
      (Aux.isLeftStar_swap.mp hu₀LS) hBne hAne hw₀F hu₀F
  have hvA : SPGT.VertexComplete G v A :=
    core_v_complete_B hG hK4 hSCswap hFoutswap hFconn hFantiswap
      (Aux.isRightStar_swap.mp hw₀RS) hw₀F (Aux.isLeftStar_swap.mp hu₀LS) hu₀F hban'
      hvF hvSswap hvN.2 hvSnbrswap (fun hc => hvnotRS (Aux.isRightStar_swap.mpr hc))
      (fun hc => hvnotLS (Aux.isLeftStar_swap.mpr hc)) hvnu₀
  have hvAB : ∀ x ∈ A ∪ B, G.Adj v x := by
    rintro x (hx | hx)
    · exact hvA x hx
    · exact hvB x hx
  -- ==================================================================================
  -- PAPER: *"Choose an antipath `v-q₁-⋯-q_k` in `Q`, such that `q_k` has a nonneighbour
  --     in `A ∪ B`, with `k` minimum."*
  -- ==================================================================================
  have hGoodex : ∃ p : List V,
      IsAntipathList G p ∧ p.head? = some v ∧ 2 ≤ p.length ∧
        (∀ z ∈ p, z ≠ v → z ∈ Q) ∧
        (∃ qk : V, p.getLast? = some qk ∧ ∃ x ∈ A ∪ B, ¬ G.Adj qk x) := by
    obtain ⟨a, haA, qa, hqaQ, hnaq⟩ := id hAnb
    obtain ⟨p, hp, hpmem⟩ :=
      InducedPathExtraction.exists_isAntipathFrom_of_anticonnected hQvanti
        (Or.inr rfl : v ∈ Q ∪ ({v} : Set V)) (Or.inl hqaQ : qa ∈ Q ∪ ({v} : Set V))
    have hvq : v ≠ qa := fun hc => hvQ (hc ▸ hqaQ)
    refine ⟨p, hp.1, hp.2.1, Aux.len_ge_two (G := Gᶜ) hp hvq, ?_, qa, hp.2.2, a,
      Or.inl haA, fun hcon => hnaq hcon.symm⟩
    intro z hz hzv
    rcases hpmem z hz with h | h
    · exact h
    · exact absurd (Set.mem_singleton_iff.mp h) hzv
  obtain ⟨pq, ⟨hpqpath, hpqhead, hpqlen2, hpqQ, qk, hqklast, xk, hxkAB, hxknadj⟩, hpqmin⟩ :=
    ExtremalChoice.exists_min_nat
      (fun p : List V => IsAntipathList G p ∧ p.head? = some v ∧ 2 ≤ p.length ∧
        (∀ z ∈ p, z ≠ v → z ∈ Q) ∧
        (∃ qk : V, p.getLast? = some qk ∧ ∃ x ∈ A ∪ B, ¬ G.Adj qk x))
      List.length hGoodex
  have hpqpos : 0 < pq.length := by omega
  have hq0 : pq[0]'hpqpos = v := PathBasics.getElem_zero_of_head? hpqhead hpqpos
  have hqkidx : pq[pq.length - 1]'(by omega) = qk :=
    PathBasics.getElem_last_of_getLast? hqklast hpqpos
  have hpqFrom : IsAntipathFrom G pq v qk := ⟨hpqpath, hpqhead, hqklast⟩
  have hvneqk : v ≠ qk := by
    rw [← hq0, ← hqkidx]
    exact PathBasics.path_ne_of_ne_index hpqpath hpqpos (by omega) (by omega)
  have hqkQ : qk ∈ Q :=
    hpqQ qk (PathBasics.isPathFrom_ends_mem hpqFrom).2 (fun hc => hvneqk hc.symm)
  have hqkS : qk ∉ A ∪ B ∪ C := hNnotS qk (hQN hqkQ)
  -- PAPER: *"From the minimality of `k`, `{v, q₁, …, q_{k-1}}` is complete to `A ∪ B`."*
  have hprefABidx : ∀ (j : ℕ) (hj : j < pq.length), j + 1 < pq.length →
      ∀ x ∈ A ∪ B, G.Adj (pq[j]'hj) x := by
    intro j hj hj1 x hx
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hq0]; exact hvAB x hx
    by_contra hnadj
    have hlen : (pq.take (j + 1)).length = j + 1 := by
      rw [List.length_take]; omega
    have hgood : IsAntipathList G (pq.take (j + 1)) ∧ (pq.take (j + 1)).head? = some v ∧
        2 ≤ (pq.take (j + 1)).length ∧
        (∀ z ∈ pq.take (j + 1), z ≠ v → z ∈ Q) ∧
        (∃ qk' : V, (pq.take (j + 1)).getLast? = some qk' ∧
          ∃ y ∈ A ∪ B, ¬ G.Adj qk' y) := by
      refine ⟨PathBasics.isPathList_take hpqpath (by omega), ?_, by omega, ?_,
        pq[j]'hj, ?_, x, hx, hnadj⟩
      · have h := PathBasics.head?_slice pq (i := 0) (j := j) (Nat.zero_le j) hj
        simpa [hq0] using h
      · intro z hz hzv
        exact hpqQ z ((List.take_sublist (j + 1) pq).subset hz) hzv
      · have h := PathBasics.getLast?_slice pq (i := 0) (j := j) (Nat.zero_le j) hj
        simpa using h
    have hle := hpqmin (pq.take (j + 1)) hgood
    omega
  have hprefAB : ∀ z ∈ pq, z ≠ qk → ∀ x ∈ A ∪ B, G.Adj z x := by
    intro z hz hzqk x hx
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
    subst hjz
    refine hprefABidx j hj ?_ x hx
    by_contra hcon
    refine hzqk ?_
    rw [← hqkidx]
    exact Aux.getElem_eq_index pq hj (by omega) (by omega)
  have hintQ : ∀ z ∈ SPGT.interior pq, z ∈ Q := by
    intro z hz
    rw [PathBasics.mem_interior_iff_of_pathFrom hpqFrom] at hz
    exact hpqQ z hz.1 hz.2.1
  have hintAB : ∀ z ∈ SPGT.interior pq, ∀ x ∈ A ∪ B, G.Adj z x := by
    intro z hz x hx
    rw [PathBasics.mem_interior_iff_of_pathFrom hpqFrom] at hz
    exact hprefAB z hz.1 hz.2.2 x hx
  have hw₀notpq : w₀ ∉ pq := by
    intro hmem
    by_cases hwv : w₀ = v
    · exact hvnew₀ hwv.symm
    · exact claim2a w₀ (hpqQ w₀ hmem hwv) hw₀RS
  have hu₀notpq : u₀ ∉ pq := by
    intro hmem
    by_cases hwv : u₀ = v
    · exact hvneu₀ hwv.symm
    · exact hQnoLS u₀ (hpqQ u₀ hmem hwv) hu₀LS
  have hw₀Q : ∀ q ∈ Q, G.Adj w₀ q := claim2b w₀ hw₀RS hw₀F
  have hu₀Q : ∀ q ∈ Q, G.Adj u₀ q := claim2c u₀ hu₀LS hu₀F
  have hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq := by
    intro y hy hmem
    by_cases hyv : y = v
    · exact hvS (hyv ▸ hy)
    · exact hNnotS y (hQN (hpqQ y hmem hyv)) hy
  have hxknotpq : xk ∉ pq := hSnotpq xk (Or.inl hxkAB)
  -- ==================================================================================
  -- (5) PAPER: *"`k` is odd."*   (`pathLength pq = k`, so this is `Even pq.length`.)
  -- ==================================================================================
  have hclose : ∀ st y : V, y ∈ A ∪ B → ¬ G.Adj qk y → st ∉ pq → ¬ G.Adj st v →
      st ≠ v → (∀ q ∈ Q, G.Adj st q) → ¬ G.Adj st y → st ≠ y → Even pq.length := by
    intro st y hyAB hnqk hstpq hstv hstnev hstQ hsty hstney
    have hyqk : y ≠ qk := fun hc => hqkS (Or.inl (hc ▸ hyAB))
    have hhole : IsHoleList Gᶜ (y :: st :: pq) := by
      refine PrismBasics.isHoleList_of_path_add_two_vertices (G := Gᶜ) hpqFrom
        (by rw [PathBasics.pathLength_eq]; omega)
        ((SimpleGraph.compl_adj G st v).mpr ⟨hstnev, hstv⟩)
        ((SimpleGraph.compl_adj G y qk).mpr ⟨hyqk, fun hc => hnqk hc.symm⟩)
        ((SimpleGraph.compl_adj G st y).mpr ⟨hstney, hsty⟩)
        hstpq (hSnotpq y (Or.inl hyAB)) ?_ ?_ ?_ ?_
      · exact fun hc => ((SimpleGraph.compl_adj G st qk).mp hc).2 (hstQ qk hqkQ)
      · exact fun hc => ((SimpleGraph.compl_adj G y v).mp hc).2 (hvAB y hyAB).symm
      · exact fun z hz hc => ((SimpleGraph.compl_adj G st z).mp hc).2 (hstQ z (hintQ z hz))
      · exact fun z hz hc =>
          ((SimpleGraph.compl_adj G y z).mp hc).2 (hintAB z hz y hyAB).symm
    have hev := hG.2 _ hhole
    simp only [holeLength, List.length_cons] at hev
    rw [Nat.even_iff] at hev ⊢
    omega
  have claim5 : Even pq.length := by
    rcases hxkAB with hxA | hxB
    · exact hclose w₀ xk (Or.inl hxA) hxknadj hw₀notpq hvnw₀ (fun hc => hvnew₀ hc.symm)
        hw₀Q (hw₀RS.2.2 xk (Or.inl hxA))
        (fun hc => hw₀RS.1 (Or.inl (Or.inl (hc ▸ hxA))))
    · exact hclose u₀ xk (Or.inr hxB) hxknadj hu₀notpq hvnu₀ (fun hc => hvneu₀ hc.symm)
        hu₀Q (hu₀LS.2.2 xk (Or.inl hxB))
        (fun hc => hu₀LS.1 (Or.inl (Or.inr (hc ▸ hxB))))
  -- ==================================================================================
  -- (6) PAPER: *"`A₁` is complete to `B₂`, and `A₂` is complete to `B₁`."*
  -- ==================================================================================
  obtain ⟨claim6a, claim6b⟩ :=
    core_claim6 hG hdAB hpqFrom hpqlen2 hvneqk hqkQ hvAB hintQ hintAB hSnotpq claim5
      hu₀LS hw₀RS hu₀notpq hw₀notpq hu₀Q hw₀Q hvnu₀ hvnw₀ hvneu₀ hvnew₀
  -- ==================================================================================
  -- (7) PAPER: *"`A₁`, `B₁`, `A₂`, `B₂` are all nonempty."*
  -- ==================================================================================
  have hBnonA : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj b a := fun b hb =>
    Aux.exists_nonneighbour_in_B hSCswap hb
  have hA₂ne : ∃ a ∈ A, ¬ G.Adj qk a := by
    rcases hxkAB with h | h
    · exact ⟨xk, h, hxknadj⟩
    · obtain ⟨a, haA, hnab⟩ := hBnonA xk h
      exact ⟨a, haA, fun hqka => hnab (claim6a a haA hqka xk h hxknadj).symm⟩
  have hB₂ne : ∃ b ∈ B, ¬ G.Adj qk b := by
    obtain ⟨a, haA, hqka⟩ := hA₂ne
    obtain ⟨b, hbB, hnab⟩ := Aux.exists_nonneighbour_in_B hSC haA
    exact ⟨b, hbB, fun hqkb => hnab (claim6b a haA hqka b hbB hqkb)⟩
  -- PAPER: *"Since `q_k` has a neighbour in `A ∪ B ∪ C` it follows that it has a neighbour
  --     in `B`, by 11.1, and similarly it has a neighbour in `A`."*
  have hqknF : qk ∉ F := fun hc => hQout qk hqkQ (Or.inr hc)
  have hqkFnbr : ∃ f ∈ F, G.Adj qk f := (hQnbr qk hqkQ).1
  have hqkneu₀ : qk ≠ u₀ := fun hc => hQnoLS qk hqkQ (hc ▸ hu₀LS)
  have hqknew₀ : qk ≠ w₀ := fun hc => claim2a qk hqkQ (hc ▸ hw₀RS)
  have hB₁ne : ∃ b ∈ B, G.Adj qk b :=
    core_claim7_B1 hG hK4nd hSC hFout hFconn hFanti hu₀LS hw₀RS hw₀F hban
      hqkS hqknF hqkFnbr (claim1 qk (hQN hqkQ)) (hQnoLS qk hqkQ)
  have hA₁ne : ∃ a ∈ A, G.Adj qk a := by
    have hqkSswap : qk ∉ B ∪ A ∪ C := by rw [Aux.union3_comm B A C]; exact hqkS
    have hqkSnbrswap : ∃ y ∈ B ∪ A ∪ C, G.Adj qk y := by
      obtain ⟨y, hy, hadjy⟩ := claim1 qk (hQN hqkQ)
      exact ⟨y, by rw [Aux.union3_comm B A C]; exact hy, hadjy⟩
    exact core_claim7_B1 hG hK4nd hSCswap hFoutswap hFconn hFantiswap
      (Aux.isRightStar_swap.mp hw₀RS) (Aux.isLeftStar_swap.mp hu₀LS) hu₀F hban'
      hqkSswap hqknF hqkFnbr hqkSnbrswap (fun hc => claim2a qk hqkQ (Aux.isRightStar_swap.mpr hc))
  -- ==================================================================================
  -- PAPER: *"Now the strip is step-connected, and so there is a step `a₁-R-b₂`,
  --     `a₂-R'-b₁` with `a₁ ∈ A₁` and `a₂ ∈ A₂`."*
  -- ==================================================================================
  have hAsplit : {x : V | x ∈ A ∧ G.Adj qk x} ∪ {x : V | x ∈ A ∧ ¬ G.Adj qk x} = A := by
    ext y
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro hy
      by_cases hadj : G.Adj qk y
      · exact Or.inl ⟨hy, hadj⟩
      · exact Or.inr ⟨hy, hadj⟩
  have hAdisj : Disjoint {x : V | x ∈ A ∧ G.Adj qk x} {x : V | x ∈ A ∧ ¬ G.Adj qk x} := by
    rw [Set.disjoint_left]
    rintro y ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  obtain ⟨a₁, RR₁, bb₁, a₂, RR₂, bb₂, hstep, hend₁, hend₂⟩ :=
    hpart {x : V | x ∈ A ∧ G.Adj qk x} {x : V | x ∈ A ∧ ¬ G.Adj qk x} (Or.inl hAsplit) hAdisj
      (by obtain ⟨a, ha, hadj⟩ := hA₁ne; exact ⟨a, ha, hadj⟩)
      (by obtain ⟨a, ha, hadj⟩ := hA₂ne; exact ⟨a, ha, hadj⟩)
  obtain ⟨hr₁, hr₂, hdisj12, hcross12⟩ := hstep
  have ha₁X : a₁ ∈ A ∧ G.Adj qk a₁ := by
    rcases hend₁ with h | h
    · exact h
    · exact absurd h.1 (Set.disjoint_right.mp hdAB hr₁.2.2.1)
  have ha₂Y : a₂ ∈ A ∧ ¬ G.Adj qk a₂ := by
    rcases hend₂ with h | h
    · exact h
    · exact absurd h.1 (Set.disjoint_right.mp hdAB hr₂.2.2.1)
  have ha₁mem : a₁ ∈ RR₁ := (PathBasics.isPathFrom_ends_mem hr₁.1).1
  have hb₁mem : bb₁ ∈ RR₁ := (PathBasics.isPathFrom_ends_mem hr₁.1).2
  have ha₂mem : a₂ ∈ RR₂ := (PathBasics.isPathFrom_ends_mem hr₂.1).1
  have hb₂mem : bb₂ ∈ RR₂ := (PathBasics.isPathFrom_ends_mem hr₂.1).2
  have hABne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  have hna₁b₂ : ¬ G.Adj a₁ bb₂ := by
    intro hadj
    rcases (hcross12 a₁ ha₁mem bb₂ hb₂mem).mp hadj with ⟨-, h⟩ | ⟨h, -⟩
    · exact hABne a₂ hr₂.2.1 bb₂ hr₂.2.2.1 h.symm
    · exact hABne a₁ ha₁X.1 bb₁ hr₁.2.2.1 h
  have hna₂b₁ : ¬ G.Adj bb₁ a₂ := by
    intro hadj
    rcases (hcross12 bb₁ hb₁mem a₂ ha₂mem).mp hadj with ⟨h, -⟩ | ⟨-, h⟩
    · exact hABne a₁ ha₁X.1 bb₁ hr₁.2.2.1 h.symm
    · exact hABne a₂ ha₂Y.1 bb₂ hr₂.2.2.1 h
  -- PAPER: *"Since `a₁` is not adjacent to `b₁` it follows that `b₁ ∈ B₁` by (6), and
  --     similarly `b₂ ∈ B₂`."*
  have hb₂B₁ : G.Adj qk bb₂ := by
    by_contra hcon
    exact hna₁b₂ (claim6a a₁ ha₁X.1 ha₁X.2 bb₂ hr₂.2.2.1 hcon)
  have hb₁B₂ : ¬ G.Adj qk bb₁ := by
    intro hcon
    exact hna₂b₁ (claim6b a₂ ha₂Y.1 ha₂Y.2 bb₁ hr₁.2.2.1 hcon).symm
  -- PAPER: *"Also by (6), `R` and `R'` both have length 1."*
  have ha₁b₁ : G.Adj a₁ bb₁ := claim6a a₁ ha₁X.1 ha₁X.2 bb₁ hr₁.2.2.1 hb₁B₂
  have ha₂b₂ : G.Adj a₂ bb₂ := claim6b a₂ ha₂Y.1 ha₂Y.2 bb₂ hr₂.2.2.1 hb₂B₁
  -- ==================================================================================
  -- (8) PAPER: *"`F_{a₀} ∩ F_{b₀} = ∅`, and every path in `F` between `F_{a₀}` and
  --     `F_{b₀}` meets both `F_v` and `F_{q_k}`."*
  -- ==================================================================================
  obtain ⟨PP, hPP, hPPint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hFconn hu₀N.1 hw₀N.1 hu₀F hw₀F
  obtain ⟨hu₀w₀nadj, claim8a, claim8v, claim8q⟩ :=
    core_claim8 hG hdAB hFout hFanti hu₀LS hw₀RS hu₀nw₀ hu₀N.1 hw₀N.1 hvS hvF hvneu₀ hvnew₀
      hvnu₀ hvnw₀ hvAB hqkQ hqknF hqkneu₀ hqknew₀ hu₀Q hw₀Q ha₁X.1 hr₁.2.2.1 ha₂Y.1 hr₂.2.2.1
      hna₁b₂ ha₁b₁ ha₂b₂ hPP hPPint
  have hPP3 : 3 ≤ PP.length :=
    MinimalConnectedIsPath.three_le_length_of_not_adj hPP hu₀nw₀ hu₀w₀nadj
  obtain ⟨f1, fn, hPintFrom⟩ : ∃ a b : V, IsPathFrom G (SPGT.interior PP) a b :=
    ⟨_, _, PathGlue.isPathFrom_interior hPP.1 hPP3⟩
  obtain ⟨hu₀f1, hw₀fn, hu₀uniq, hw₀uniq⟩ := Aux.interior_ends hPP hPP3 hPintFrom
  -- ==================================================================================
  -- (9) PAPER: *"Every path in `F` between `F_v` and `F_{q_k}` meets both `F_{a₀}` and
  --     `F_{b₀}`."*
  -- ==================================================================================
  have claim9 : ∀ S : Set V, S ⊆ F → ConnectedSet G S → (∃ f ∈ S, G.Adj v f) →
      (∃ f ∈ S, G.Adj qk f) → (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f) :=
    core_claim9 hG hFout hFconn hFanti hQout hu₀LS hu₀F hw₀RS hu₀N.1 hw₀N.1 hu₀notpq hw₀notpq
      hu₀Q hw₀Q hvF hvneu₀ hvnew₀ hvnu₀ hvnw₀ hqkS hpqFrom hpqlen2 hpqQ hprefAB hSnotpq claim5
      ha₁X ha₂Y hr₁.2.2.1 hr₂.2.2.1 hb₁B₂ hb₂B₁ claim8a
  -- ==================================================================================
  -- PAPER: *"Let `f₁-f₂-⋯-f_n` be a minimal path in `F` between `F_{a₀}` and `F_{b₀}` …
  --     Then `f₁-⋯-f_n-q_k-a₀-f₁` and `f₁-⋯-f_n-b₀-b₁-v-f₁` are both holes, of different
  --     parity, a contradiction."*
  -- ==================================================================================
  exact core_final_contradiction hG hFout hFanti hu₀LS hw₀RS hu₀N.1 hw₀N.1 hvS hvF hvneu₀ hvnew₀
    hvnu₀ hvnw₀ hvAB hqkQ hqknF hqkneu₀ hqknew₀ hu₀Q hw₀Q ha₁X.1 hr₂.2.2.1 hPPint hPintFrom
    hu₀f1 hw₀fn hu₀uniq hw₀uniq claim8a claim8v claim8q claim9


omit [DecidableEq V] [Fintype V] in
/-- **11.5** (printed p. 66)

PAPER: *"Let `G` be a Berge graph, such that there is no appearance of `K₄` in `G` and no even
prism in `G`.  If there is a 1-breaker in `G` then `G` admits a balanced skew partition."*

A 1-breaker is a triple `(S, F, Q)` with `S = (A, C, B)`, so *"there is a 1-breaker in `G`"*
is the existence of five sets `A, C, B, F, Q` with `IsOneBreaker G A C B F Q`. -/
theorem thm_11_5 [Finite V] (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ∃ A C B F Q : Set V, IsOneBreaker G A C B F Q) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  -- PAPER: *"We may assume that `G` admits no balanced skew partition, for otherwise the
  -- theorem holds."*
  by_contra hno
  obtain ⟨A, C, B, F₀, Q₀, hbr₀⟩ := hbreaker
  -- PAPER: *"… for fixed `G` and `S`, choose `F` and `Q` with `|F| + |Q|` maximum such that
  -- all the hypotheses of the theorem remain satisfied (possibly exchanging "left" and
  -- "right")."*
  obtain ⟨⟨F, Q⟩, hP, hmax⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.ExtremalChoice.exists_max_nat
      (fun FQ : Set V × Set V =>
        IsOneBreaker G A C B FQ.1 FQ.2 ∨ IsOneBreaker G B C A FQ.1 FQ.2)
      (fun FQ => FQ.1.ncard + FQ.2.ncard) (2 * Fintype.card V)
      (by
        rintro ⟨F', Q'⟩ -
        have h1 := PaperLib.PerfectGraph.ProofLemmas.ExtremalChoice.ncard_le_card F'
        have h2 := PaperLib.PerfectGraph.ProofLemmas.ExtremalChoice.ncard_le_card Q'
        simp only
        omega)
      ⟨(F₀, Q₀), Or.inl hbr₀⟩
  rcases hP with h | h
  · exact core hG hK4 hprism hno h (fun F' Q' hF' => hmax (F', Q') hF')
  · exact core hG hK4 hprism hno h (fun F' Q' hF' => hmax (F', Q') hF'.symm)


end SPGT

end PaperLib.PerfectGraph.Statements.S11
