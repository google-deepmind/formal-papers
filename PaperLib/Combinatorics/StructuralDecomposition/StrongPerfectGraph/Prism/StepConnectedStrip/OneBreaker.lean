/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.AnticonnectedAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OneBreakerFacts
import Mathlib.Tactic.TypeStar

/-!
# A 1-breaker gives a balanced skew partition

If a Berge graph with no appearance of `K₄` and no even prism has a 1-breaker, then it admits a
balanced skew partition. The proof chooses the 1-breaker with `F` and `Q` as large as possible and
studies an anticomponent of the vertices that see `F`.

## Main results

* `balancedSkewPartition_of_oneBreaker`: a 1-breaker gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.5)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
section CoreHelpers
variable {V : Type*}

private theorem exists_adj_ends_of_connectedSet [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} {u₀ w₀ v qk a₁ bb₁ a₂ bb₂ : V} {pq : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) (hQout : ∀ q ∈ Q, q ∉ (A ∪ B ∪ C) ∪ F)
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f)
    (hw₀RS : IsRightStar G A C B w₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (hu₀notpq : u₀ ∉ pq) (hw₀notpq : w₀ ∉ pq)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hqkS : qk ∉ A ∪ B ∪ C)
    (hpqFrom : IsAntipathFrom G pq v qk) (hpqlen2 : 2 ≤ pq.length)
    (hpqQ : ∀ z ∈ pq, z ≠ v → z ∈ Q) (hprefAB : ∀ z ∈ pq, z ≠ qk → ∀ x ∈ A ∪ B, G.Adj z x)
    (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) (hpqEven : Even pq.length)
    (ha₁X : a₁ ∈ A ∧ G.Adj qk a₁) (ha₂Y : a₂ ∈ A ∧ ¬ G.Adj qk a₂)
    (hb₁B : bb₁ ∈ B) (hb₂B : bb₂ ∈ B) (hb₁B₂ : ¬ G.Adj qk bb₁) (hb₂B₁ : G.Adj qk bb₂)
    (hnoCommon : ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f)
    (S : Set V) (hSF : S ⊆ F) (hSconn : ConnectedSet G S)
    (hSv : ∃ f ∈ S, G.Adj v f) :
    (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f) := by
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
        exists_isComponent_mem G
          (F \ {x : V | x ∈ F ∧ (G.Adj u₀ x ∨ G.Adj w₀ x)}) (hSsubFT hf0S)
      have hSU : S ⊆ U := by
        have hconn : ConnectedSet G (S ∪ U) :=
          connectedSet_union hSconn hU.2.1 (Or.inl ⟨f0, hf0S, hf0U⟩)
        have heq : S ∪ U = U :=
          hU.2.2 (S ∪ U) Set.subset_union_right (Set.union_subset hSsubFT hU.1) hconn
        exact fun x hx => heq ▸ (Or.inl hx : x ∈ S ∪ U)
      obtain ⟨t, htF, htadj⟩ := hu₀F
      have htT : t ∈ {x : V | x ∈ F ∧ (G.Adj u₀ x ∨ G.Adj w₀ x)} := ⟨htF, Or.inl htadj⟩
      have htU : t ∉ U := fun hc => (hU.1 hc).2 htT
      obtain ⟨x, hxF, hxU, y, hyU, hxy⟩ :=
        exists_cross_edge hFconn (fun z hz => (hU.1 hz).1) hf0U htF htU
      have hxconn : ConnectedSet G (U ∪ {x}) :=
        connectedSet_union_singleton hU.2.1 ⟨y, hyU, hxy⟩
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
        · exact hnoCommon x hxF h ((Set.mem_singleton_iff.mp hf) ▸ hadj)
      · refine Or.inr ⟨⟨x, Or.inr rfl, h⟩, ?_⟩
        rintro ⟨f, hf, hadj⟩
        rcases hf with hf | hf
        · exact (hUnoT f hf).1 hadj
        · exact hnoCommon x hxF ((Set.mem_singleton_iff.mp hf) ▸ hadj) h
  obtain ⟨Fp, hFpF, hFpconn, hSFp, hcase⟩ := hFpex
  have hvFp : ∃ f ∈ Fp, G.Adj v f := ⟨f0, hSFp hf0S, hf0v⟩
  rcases hcase with ⟨hnear, hfar⟩ | ⟨hnear, hfar⟩
  · exact false_of_antipath_hook hG hFout hFanti hQout hvF hqkS hpqFrom hpqlen2 hpqQ hprefAB
      hSnotpq hpqEven
      Fp w₀ u₀ bb₁ bb₂ a₁ hFpF hFpconn hvFp hnear hfar
      (Or.inr hb₁B) hb₂S ha₁S hw₀RS.notMem hw₀notpq hu₀notpq hw₀nF hu₀nF
      hvnw₀ (Ne.symm hvnew₀) hw₀Q (hw₀RS.complete bb₁ hb₁B) hb₁B₂
      hvnu₀ (Ne.symm hvneu₀) hu₀Q
      (fun hc => hu₀LS.anticomplete bb₂ (Or.inl hb₂B) hc.symm)
      (fun hc => hu₀LS.notMem (hc ▸ hb₂S)) hb₂pq ha₁pq (hu₀LS.complete a₁ ha₁X.1).symm
  · exact false_of_antipath_hook hG hFout hFanti hQout hvF hqkS hpqFrom hpqlen2 hpqQ hprefAB
      hSnotpq hpqEven
      Fp u₀ w₀ a₂ a₁ bb₂ hFpF hFpconn hvFp hnear hfar
      (Or.inl ha₂Y.1) ha₁S hb₂S hu₀LS.notMem hu₀notpq hw₀notpq hu₀nF hw₀nF
      hvnu₀ (Ne.symm hvneu₀) hu₀Q (hu₀LS.complete a₂ ha₂Y.1) ha₂Y.2
      hvnw₀ (Ne.symm hvnew₀) hw₀Q
      (fun hc => hw₀RS.anticomplete a₁ (Or.inl ha₁X.1) hc.symm)
      (fun hc => hw₀RS.notMem (hc ▸ ha₁S)) ha₁pq hb₂pq (hw₀RS.complete bb₂ hb₂B).symm

/-- In the setting of `core_final_contradiction`, a segment of the interior of `PP` that contains a
neighbour of `v` and a neighbour of `qk` must be the whole interior. Otherwise the segment, with its
two neighbours, is a smaller connected set that `hSstars` forbids, since it misses a neighbour of
`u₀` or of `w₀`. -/
private theorem slice_eq_ends_of_adj {G : SimpleGraph V} {F : Set V} {u₀ w₀ : V} (v qk : V)
    {f1 fn : V} {PP : List V} (hPPint : ∀ x ∈ interior PP, x ∈ F)
    (hPintFrom : IsPathFrom G (interior PP) f1 fn)
    (hu₀uniq : ∀ z ∈ interior PP, G.Adj u₀ z → z = f1)
    (hw₀uniq : ∀ z ∈ interior PP, G.Adj w₀ z → z = fn)
    (hSstars : ∀ S : Set V, S ⊆ F → ConnectedSet G S → (∃ f ∈ S, G.Adj v f) →
      (∃ f ∈ S, G.Adj qk f) → (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f))
    (hLpos : 2 ≤ (interior PP).length)
    (hf10 : (interior PP)[0]'(by omega) = f1)
    (hfnl : (interior PP)[(interior PP).length - 1]'(by omega) = fn) :
    ∀ (a b : ℕ) (ha : a < (interior PP).length) (hb : b < (interior PP).length), a ≤ b →
      (∃ x ∈ ((interior PP).drop a).take (b - a + 1), G.Adj v x) →
      (∃ x ∈ ((interior PP).drop a).take (b - a + 1), G.Adj qk x) → a = 0 ∧
      b = (interior PP).length - 1 := by
  classical
  intro a b ha hb hab hvx hqx
  have hSl : IsPathList G (((interior PP).drop a).take (b - a + 1)) := by
    rcases Nat.lt_or_ge a b with h | h
    · exact isPathList_slice hPintFrom.1 h hb
    · have hab' : b = a := by omega
      subst hab'
      simp only [Nat.sub_self]
      exact isPathList_take (isPathList_drop hPintFrom.1 ha) (by omega)
  have hslmem : ∀ x ∈ ((interior PP).drop a).take (b - a + 1),
      ∃ (k : ℕ) (hk : k < (interior PP).length), a ≤ k ∧ k ≤ b ∧
        ((interior PP)[k]'hk) = x :=
    fun x hx => (mem_slice_iff (interior PP) hab hb).mp hx
  have hslsubint : ∀ x ∈ ((interior PP).drop a).take (b - a + 1),
      x ∈ interior PP := by
    intro x hx
    obtain ⟨k, hk, -, -, hkx⟩ := hslmem x hx
    rw [← hkx]
    exact List.getElem_mem hk
  obtain ⟨hex1, hex2⟩ :=
    hSstars {x : V | x ∈ ((interior PP).drop a).take (b - a + 1)}
      (fun x hx => hPPint x (hslsubint x hx))
      (connectedSet_setOf_mem_of_isPathList hSl) hvx hqx
  obtain ⟨g1, hg1, hg1adj⟩ := hex1
  obtain ⟨g2, hg2, hg2adj⟩ := hex2
  have hg1f1 : g1 = f1 := hu₀uniq g1 (hslsubint g1 hg1) hg1adj
  have hg2fn : g2 = fn := hw₀uniq g2 (hslsubint g2 hg2) hg2adj
  obtain ⟨k1, hk1, hk1a, hk1b, hk1x⟩ := hslmem g1 hg1
  obtain ⟨k2, hk2, hk2a, hk2b, hk2x⟩ := hslmem g2 hg2
  have hk10 : k1 = 0 := by
    have hEq : ((interior PP)[k1]'hk1) = ((interior PP)[0]'(by omega)) := by
      rw [hk1x, hg1f1, hf10]
    exact (List.Nodup.getElem_inj_iff hPintFrom.1.nodup).mp hEq
  have hk2l : k2 = (interior PP).length - 1 := by
    have hEq : ((interior PP)[k2]'hk2)
        = ((interior PP)[(interior PP).length - 1]'(by omega)) := by
      rw [hk2x, hg2fn, hfnl]
    exact (List.Nodup.getElem_inj_iff hPintFrom.1.nodup).mp hEq
  exact ⟨by omega, by omega⟩

/-- In the setting of `core_final_contradiction`, `v` sees only `f1` and `qk` sees only `fn` on the
interior of `PP` is impossible. Then `interior PP` closes up through `qk-u₀` and through `w₀-bb₂-v`
to two holes whose lengths differ by one, and one of them is odd. -/
private theorem false_of_adj_ends_v_first {G : SimpleGraph V} (hG : IsBerge G) {A C B F Q : Set V}
    {u₀ w₀ v qk bb₂ f1 fn : V} {PP : List V} (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hw₀RS : IsRightStar G A C B w₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F) (hvF : v ∉ F)
    (hvnew₀ : v ≠ w₀) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x) (hqkQ : qk ∈ Q)
    (hqknF : qk ∉ F) (hqkneu₀ : qk ≠ u₀) (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hb₂B : bb₂ ∈ B)
    (hPPint : ∀ x ∈ interior PP, x ∈ F) (hPintFrom : IsPathFrom G (interior PP) f1 fn)
    (hu₀f1 : G.Adj u₀ f1) (hw₀fn : G.Adj w₀ fn) (hu₀uniq : ∀ z ∈ interior PP, G.Adj u₀ z → z = f1)
    (hw₀uniq : ∀ z ∈ interior PP, G.Adj w₀ z → z = fn) (hb₂S : bb₂ ∈ A ∪ B ∪ C)
    (hVSnotF : ∀ y ∈ A ∪ B ∪ C, y ∉ F)
    (hintdisj : ∀ (R : List V), (∀ t ∈ R, t ∉ F) → ∀ x ∈ interior PP, x ∉ R)
    (hLpos : 2 ≤ (interior PP).length) (hb₂nev : bb₂ ≠ v) (hw₀neb₂ : w₀ ≠ bb₂) :
    G.Adj v f1 → G.Adj qk fn → (∀ z ∈ interior PP, G.Adj v z → z = f1) →
      (∀ z ∈ interior PP, G.Adj qk z → z = fn) → False := by
  classical
  intro hvf1 hqkfn huniqv huniqq
  have hR1 : IsPathFrom G [qk, u₀] qk u₀ :=
    ⟨isPathList_pair (hu₀Q qk hqkQ).symm, rfl, by simp⟩
  have hcross1 : ∀ x ∈ interior PP, ∀ t ∈ [qk, u₀],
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
  have hhole1 : IsHoleList G (interior PP ++ [qk, u₀]) := by
    refine glue_hole hPintFrom hR1 (hintdisj [qk, u₀] ?_) hcross1
      (by simp only [List.length_cons, List.length_nil]; omega)
    intro t ht
    have htc : t = qk ∨ t = u₀ := by simpa using ht
    rcases htc with h | h
    · rw [h]; exact hqknF
    · rw [h]; exact hu₀nF
  have hR2 : IsPathFrom G [w₀, bb₂, v] w₀ v :=
    ⟨isPathList_of_two_edges (by simp [hw₀neb₂, hb₂nev, Ne.symm hvnew₀])
      (hw₀RS.complete bb₂ hb₂B) (hvAB bb₂ (Or.inr hb₂B)).symm hvnw₀, rfl, by simp⟩
  have hcross2 : ∀ x ∈ interior PP, ∀ t ∈ [w₀, bb₂, v],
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
    · exact iff_of_false (hFanti (hPPint x hx) hb₂S)
        (by rintro (⟨-, h2⟩ | ⟨-, h2⟩); exacts [hw₀neb₂ h2.symm, hb₂nev h2])
    · constructor
      · intro hadj
        exact Or.inr ⟨huniqv x hx hadj.symm, rfl⟩
      · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · exact absurd h2 hvnew₀
        · rw [h1]; exact hvf1.symm
  have hhole2 : IsHoleList G (interior PP ++ [w₀, bb₂, v]) := by
    refine glue_hole hPintFrom hR2 (hintdisj [w₀, bb₂, v] ?_) hcross2
      (by simp only [List.length_cons, List.length_nil]; omega)
    intro t ht
    have htc : t = w₀ ∨ t = bb₂ ∨ t = v := by simpa using ht
    rcases htc with h | h | h
    · rw [h]; exact hw₀nF
    · rw [h]; exact hVSnotF bb₂ hb₂S
    · rw [h]; exact hvF
  have hev1 := hG.even_of_isHoleList hhole1
  have hev2 := hG.even_of_isHoleList hhole2
  simp only [List.length_append, List.length_cons, List.length_nil] at hev1 hev2
  rw [Nat.even_iff] at hev1 hev2
  omega

/-- In the setting of `core_final_contradiction`, `qk` sees only `f1` and `v` sees only `fn` on the
interior of `PP` is impossible. Then `interior PP` closes up through `w₀-qk` and through `v-a₁-u₀`
to two holes whose lengths differ by one, and one of them is odd. -/
private theorem false_of_adj_ends_qk_first {G : SimpleGraph V} (hG : IsBerge G) {A C B F Q : Set V}
    {u₀ w₀ v qk a₁ f1 fn : V} {PP : List V} (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F) (hvF : v ∉ F)
    (hvneu₀ : v ≠ u₀) (hvnu₀ : ¬ G.Adj u₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x) (hqkQ : qk ∈ Q)
    (hqknF : qk ∉ F) (hqknew₀ : qk ≠ w₀) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q) (ha₁A : a₁ ∈ A)
    (hPPint : ∀ x ∈ interior PP, x ∈ F) (hPintFrom : IsPathFrom G (interior PP) f1 fn)
    (hu₀f1 : G.Adj u₀ f1) (hw₀fn : G.Adj w₀ fn) (hu₀uniq : ∀ z ∈ interior PP, G.Adj u₀ z → z = f1)
    (hw₀uniq : ∀ z ∈ interior PP, G.Adj w₀ z → z = fn) (ha₁S : a₁ ∈ A ∪ B ∪ C)
    (hVSnotF : ∀ y ∈ A ∪ B ∪ C, y ∉ F)
    (hintdisj : ∀ (R : List V), (∀ t ∈ R, t ∉ F) → ∀ x ∈ interior PP, x ∉ R)
    (hLpos : 2 ≤ (interior PP).length) (hvnea₁ : v ≠ a₁) (ha₁neu₀ : a₁ ≠ u₀) :
    G.Adj qk f1 → G.Adj v fn → (∀ z ∈ interior PP, G.Adj qk z → z = f1) →
      (∀ z ∈ interior PP, G.Adj v z → z = fn) → False := by
  classical
  intro hqkf1 hvfn huniqq huniqv
  have hR1 : IsPathFrom G [w₀, qk] w₀ qk :=
    ⟨isPathList_pair (hw₀Q qk hqkQ), rfl, by simp⟩
  have hcross1 : ∀ x ∈ interior PP, ∀ t ∈ [w₀, qk],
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
  have hhole1 : IsHoleList G (interior PP ++ [w₀, qk]) := by
    refine glue_hole hPintFrom hR1 (hintdisj [w₀, qk] ?_) hcross1
      (by simp only [List.length_cons, List.length_nil]; omega)
    intro t ht
    have htc : t = w₀ ∨ t = qk := by simpa using ht
    rcases htc with h | h
    · rw [h]; exact hw₀nF
    · rw [h]; exact hqknF
  have hR2 : IsPathFrom G [v, a₁, u₀] v u₀ :=
    ⟨isPathList_of_two_edges (by simp [hvnea₁, ha₁neu₀, hvneu₀])
      (hvAB a₁ (Or.inl ha₁A)) (hu₀LS.complete a₁ ha₁A).symm (fun hc => hvnu₀ hc.symm),
      rfl, by simp⟩
  have hcross2 : ∀ x ∈ interior PP, ∀ t ∈ [v, a₁, u₀],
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
    · exact iff_of_false (hFanti (hPPint x hx) ha₁S)
        (by rintro (⟨-, h2⟩ | ⟨-, h2⟩); exacts [hvnea₁ h2.symm, ha₁neu₀ h2])
    · constructor
      · intro hadj
        exact Or.inr ⟨hu₀uniq x hx hadj.symm, rfl⟩
      · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · exact absurd h2.symm hvneu₀
        · rw [h1]; exact hu₀f1.symm
  have hhole2 : IsHoleList G (interior PP ++ [v, a₁, u₀]) := by
    refine glue_hole hPintFrom hR2 (hintdisj [v, a₁, u₀] ?_) hcross2
      (by simp only [List.length_cons, List.length_nil]; omega)
    intro t ht
    have htc : t = v ∨ t = a₁ ∨ t = u₀ := by simpa using ht
    rcases htc with h | h | h
    · rw [h]; exact hvF
    · rw [h]; exact hVSnotF a₁ ha₁S
    · rw [h]; exact hu₀nF
  have hev1 := hG.even_of_isHoleList hhole1
  have hev2 := hG.even_of_isHoleList hhole2
  simp only [List.length_append, List.length_cons, List.length_nil] at hev1 hev2
  rw [Nat.even_iff] at hev1 hev2
  omega

/-- Let `L` be a list with at least two entries, the first `f1` and the last `fn`. Suppose every
slice `L[a..b]` that contains a neighbour of `x` and a neighbour of `y` runs from the first index
to the last. If `x` is adjacent to `L[i]` and `y` to `L[j]` with `i ≤ j`, then `f1` is the only
neighbour of `x` in `L` and `fn` is the only neighbour of `y` in `L`. -/
private theorem unique_ends_of_slice {G : SimpleGraph V} {L : List V} {x y f1 fn : V}
    (hLpos : 2 ≤ L.length) (hf10 : L[0]'(by omega) = f1)
    (hfnl : L[L.length - 1]'(by omega) = fn)
    (hslice : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≤ b →
      (∃ z ∈ (L.drop a).take (b - a + 1), G.Adj x z) →
      (∃ z ∈ (L.drop a).take (b - a + 1), G.Adj y z) → a = 0 ∧ b = L.length - 1)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j)
    (hx : G.Adj x (L[i]'hi)) (hy : G.Adj y (L[j]'hj)) :
    G.Adj x f1 ∧ G.Adj y fn ∧ (∀ z ∈ L, G.Adj x z → z = f1) ∧ (∀ z ∈ L, G.Adj y z → z = fn) := by
  have hmemslice : ∀ (a b c : ℕ) (hab : a ≤ b) (hb : b < L.length) (hc : c < L.length),
      a ≤ c → c ≤ b → (L[c]'hc) ∈ (L.drop a).take (b - a + 1) := by
    intro a b c hab hb hc h1 h2
    rw [mem_slice_iff L hab hb]
    exact ⟨c, hc, h1, h2, rfl⟩
  obtain ⟨hi0, hjl⟩ := hslice i j hi hj hij ⟨_, hmemslice i j i hij hj hi le_rfl hij, hx⟩
    ⟨_, hmemslice i j j hij hj hj hij le_rfl, hy⟩
  have hxf1 : G.Adj x f1 := by
    rw [← hf10, ← getElem_eq_of_index_eq L hi0 hi (by omega)]
    exact hx
  have hyfn : G.Adj y fn := by
    rw [← hfnl, ← getElem_eq_of_index_eq L hjl hj (by omega)]
    exact hy
  refine ⟨hxf1, hyfn, ?_, ?_⟩
  · intro z hz hzadj
    obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem hz
    have hcle : c ≤ L.length - 1 := by omega
    have ha1 : G.Adj x (L[c]'hc) := by rw [hcz]; exact hzadj
    have ha2 : G.Adj y (L[L.length - 1]'(by omega)) := by rw [hfnl]; exact hyfn
    have hres := hslice c (L.length - 1) hc (by omega) hcle
      ⟨_, hmemslice c (L.length - 1) c hcle (by omega) hc le_rfl hcle, ha1⟩
      ⟨_, hmemslice c (L.length - 1) (L.length - 1) hcle (by omega) (by omega) hcle le_rfl, ha2⟩
    rw [← hcz, ← hf10]
    exact getElem_eq_of_index_eq _ hres.1 hc (by omega)
  · intro z hz hzadj
    obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem hz
    have ha1 : G.Adj x (L[0]'(by omega)) := by rw [hf10]; exact hxf1
    have ha2 : G.Adj y (L[c]'hc) := by rw [hcz]; exact hzadj
    have hres := hslice 0 c (by omega) hc (Nat.zero_le c)
      ⟨_, hmemslice 0 c 0 (Nat.zero_le c) hc (by omega) le_rfl (Nat.zero_le c), ha1⟩
      ⟨_, hmemslice 0 c c (Nat.zero_le c) hc hc (Nat.zero_le c) le_rfl, ha2⟩
    rw [← hcz, ← hfnl]
    exact getElem_eq_of_index_eq _ hres.2 hc (by omega)

private theorem core_final_contradiction {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} {u₀ w₀ v qk a₁ bb₂ f1 fn : V} {PP : List V}
    (hFout : ∀ w ∈ F, w ∉ A ∪ B ∪ C) (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C))
    (hu₀LS : IsLeftStar G A C B u₀) (hw₀RS : IsRightStar G A C B w₀)
    (hu₀nF : u₀ ∉ F) (hw₀nF : w₀ ∉ F)
    (hvS : v ∉ A ∪ B ∪ C) (hvF : v ∉ F) (hvneu₀ : v ≠ u₀) (hvnew₀ : v ≠ w₀)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hqkQ : qk ∈ Q) (hqknF : qk ∉ F) (hqkneu₀ : qk ≠ u₀) (hqknew₀ : qk ≠ w₀)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (ha₁A : a₁ ∈ A) (hb₂B : bb₂ ∈ B)
    (hPPint : ∀ x ∈ interior PP, x ∈ F) (hPintFrom : IsPathFrom G (interior PP) f1 fn)
    (hu₀f1 : G.Adj u₀ f1) (hw₀fn : G.Adj w₀ fn)
    (hu₀uniq : ∀ z ∈ interior PP, G.Adj u₀ z → z = f1)
    (hw₀uniq : ∀ z ∈ interior PP, G.Adj w₀ z → z = fn)
    (hnoCommon : ∀ f ∈ F, G.Adj u₀ f → ¬ G.Adj w₀ f)
    (hvPP : ∃ z ∈ interior PP, G.Adj v z)
    (hqkPP : ∃ z ∈ interior PP, G.Adj qk z)
    (hSstars : ∀ S : Set V, S ⊆ F → ConnectedSet G S → (∃ f ∈ S, G.Adj v f) →
      (∃ f ∈ S, G.Adj qk f) → (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f)) : False := by
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁A)
  have hb₂S : bb₂ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₂B)
  have hVSnotF : ∀ y ∈ A ∪ B ∪ C, y ∉ F := fun y hy hc => hFout y hc hy
  have hintdisj : ∀ (R : List V), (∀ t ∈ R, t ∉ F) → ∀ x ∈ interior PP, x ∉ R :=
    fun R hR x hx hc => hR x hc (hPPint x hx)
  have hf1nefn : f1 ≠ fn := by
    intro hc
    exact hnoCommon f1 (hPPint f1 (isPathFrom_ends_mem hPintFrom).1) hu₀f1
      (hc.symm ▸ hw₀fn)
  have hLpos : 2 ≤ (interior PP).length := two_le_length_of_ends_ne hPintFrom hf1nefn
  have hf10 : (interior PP)[0]'(by omega) = f1 :=
    getElem_zero_of_head? hPintFrom.2.1 (by omega)
  have hfnl : (interior PP)[(interior PP).length - 1]'(by omega) = fn :=
    getElem_last_of_getLast? hPintFrom.2.2 (by omega)
  have hb₂nev : bb₂ ≠ v := fun hc => hvS (hc ▸ hb₂S)
  have hw₀neb₂ : w₀ ≠ bb₂ := fun hc => hw₀RS.notMem (hc ▸ hb₂S)
  have hvnea₁ : v ≠ a₁ := fun hc => hvS (hc ▸ ha₁S)
  have ha₁neu₀ : a₁ ≠ u₀ := fun hc => hu₀LS.notMem (hc ▸ ha₁S)
  have hslice :=
    slice_eq_ends_of_adj v qk hPPint hPintFrom hu₀uniq hw₀uniq hSstars hLpos hf10 hfnl
  have hcontraI :=
    false_of_adj_ends_v_first hG hFanti hw₀RS hu₀nF hw₀nF hvF hvnew₀ hvnw₀ hvAB hqkQ hqknF hqkneu₀
      hu₀Q hb₂B hPPint hPintFrom hu₀f1 hw₀fn hu₀uniq hw₀uniq hb₂S hVSnotF hintdisj hLpos hb₂nev
      hw₀neb₂
  have hcontraII :=
    false_of_adj_ends_qk_first hG hFanti hu₀LS hu₀nF hw₀nF hvF hvneu₀ hvnu₀ hvAB hqkQ hqknF hqknew₀
      hw₀Q ha₁A hPPint hPintFrom hu₀f1 hw₀fn hu₀uniq hw₀uniq ha₁S hVSnotF hintdisj hLpos hvnea₁
      ha₁neu₀
  obtain ⟨zv, hzvint, hzvadj⟩ := hvPP
  obtain ⟨zq, hzqint, hzqadj⟩ := hqkPP
  obtain ⟨av, hav, havz⟩ := List.getElem_of_mem hzvint
  obtain ⟨bq, hbq, hbqz⟩ := List.getElem_of_mem hzqint
  rcases Nat.le_total av bq with hle | hle
  · obtain ⟨h1, h2, h3, h4⟩ := unique_ends_of_slice hLpos hf10 hfnl hslice hav hbq hle
      (by rw [havz]; exact hzvadj) (by rw [hbqz]; exact hzqadj)
    exact hcontraI h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := unique_ends_of_slice hLpos hf10 hfnl
      (fun a b ha hb hab hx hy => hslice a b ha hb hab hy hx) hbq hav hle
      (by rw [hbqz]; exact hzqadj) (by rw [havz]; exact hzvadj)
    exact hcontraII h1 h2 h3 h4

end CoreHelpers

variable {V : Type*}

/-- A step in the proof of `core`. Split `A` by adjacency to `q_k`. Some step `a₁-R₁-b₁`,
`a₂-R₂-b₂` crosses the split, with `q_k` adjacent to `a₁` and `b₂` and not to `a₂` and `b₁`. Then
`a₁b₁` and `a₂b₂` are edges and `a₁b₂` is not. -/
private theorem exists_step_split_by_adj {G : SimpleGraph V} {A C B : Set V} {qk : V}
    (hpart : ∀ (X Y : Set V), X ∪ Y = A ∨ X ∪ Y = B → Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∃ a₁ R₁ b₁ a₂ R₂ b₂, IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y))
    (hdAB : Disjoint A B) (hA₁ne : ∃ a ∈ A, G.Adj qk a) (hA₂ne : ∃ a ∈ A, ¬ G.Adj qk a)
    (hadj_qkA : ∀ a ∈ A, G.Adj qk a → ∀ b ∈ B, ¬ G.Adj qk b → G.Adj a b)
    (hadj_qkB : ∀ a ∈ A, ¬ G.Adj qk a → ∀ b ∈ B, G.Adj qk b → G.Adj a b) :
    ∃ a₁ bb₁ a₂ bb₂ : V, (a₁ ∈ A ∧ G.Adj qk a₁) ∧ (a₂ ∈ A ∧ ¬ G.Adj qk a₂) ∧ bb₁ ∈ B ∧
      bb₂ ∈ B ∧ ¬ G.Adj a₁ bb₂ ∧ G.Adj qk bb₂ ∧ ¬ G.Adj qk bb₁ ∧ G.Adj a₁ bb₁ ∧
      G.Adj a₂ bb₂ := by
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
    · exact absurd h.1 (Set.disjoint_right.mp hdAB hr₁.right_mem)
  have ha₂Y : a₂ ∈ A ∧ ¬ G.Adj qk a₂ := by
    rcases hend₂ with h | h
    · exact h
    · exact absurd h.1 (Set.disjoint_right.mp hdAB hr₂.right_mem)
  have ha₁mem : a₁ ∈ RR₁ := (isPathFrom_ends_mem hr₁.isPathFrom).1
  have hb₁mem : bb₁ ∈ RR₁ := (isPathFrom_ends_mem hr₁.isPathFrom).2
  have ha₂mem : a₂ ∈ RR₂ := (isPathFrom_ends_mem hr₂.isPathFrom).1
  have hb₂mem : bb₂ ∈ RR₂ := (isPathFrom_ends_mem hr₂.isPathFrom).2
  have hABne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  have hna₁b₂ : ¬ G.Adj a₁ bb₂ := by
    intro hadj
    rcases (hcross12 a₁ ha₁mem bb₂ hb₂mem).mp hadj with ⟨-, h⟩ | ⟨h, -⟩
    · exact hABne a₂ hr₂.left_mem bb₂ hr₂.right_mem h.symm
    · exact hABne a₁ ha₁X.1 bb₁ hr₁.right_mem h
  have hna₂b₁ : ¬ G.Adj bb₁ a₂ := by
    intro hadj
    rcases (hcross12 bb₁ hb₁mem a₂ ha₂mem).mp hadj with ⟨h, -⟩ | ⟨-, h⟩
    · exact hABne a₁ ha₁X.1 bb₁ hr₁.right_mem h.symm
    · exact hABne a₂ ha₂Y.1 bb₂ hr₂.right_mem h
  have hb₂B₁ : G.Adj qk bb₂ := by
    by_contra hcon
    exact hna₁b₂ (hadj_qkA a₁ ha₁X.1 ha₁X.2 bb₂ hr₂.right_mem hcon)
  have hb₁B₂ : ¬ G.Adj qk bb₁ := by
    intro hcon
    exact hna₂b₁ (hadj_qkB a₂ ha₂Y.1 ha₂Y.2 bb₁ hr₁.right_mem hcon).symm
  have ha₁b₁ : G.Adj a₁ bb₁ := hadj_qkA a₁ ha₁X.1 ha₁X.2 bb₁ hr₁.right_mem hb₁B₂
  have ha₂b₂ : G.Adj a₂ bb₂ := hadj_qkB a₂ ha₂Y.1 ha₂Y.2 bb₂ hr₂.right_mem hb₂B₁
  exact ⟨a₁, bb₁, a₂, bb₂, ha₁X, ha₂Y, hr₁.right_mem, hr₂.right_mem, hna₁b₂, hb₂B₁, hb₁B₂,
    ha₁b₁, ha₂b₂⟩

/-- The end of `core`. It shows that `pq` has an even number of vertices, picks a step that `qk`
splits, and takes a path from `u₀` to `w₀` through `F`. The facts about this path lead to
`core_final_contradiction`. -/
private theorem core_after_antipath [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} (hSC : StepConnected G A C B)
    (hQnbr : ∀ q ∈ Q, (∃ f ∈ F, G.Adj q f) ∧ ∃ w ∈ A ∪ B ∪ C, G.Adj q w)
    (hQnoLS : ∀ q ∈ Q, ¬IsLeftStar G A C B q) (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet G F) (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) {u₀ : V}
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f) {w₀ : V}
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hQout : ∀ v ∈ Q, v ∉ A ∪ B ∪ C ∪ F)
    (hpart : ∀ (X Y : Set V), X ∪ Y = A ∨ X ∪ Y = B → Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∃ a₁ R₁ b₁ a₂ R₂ b₂, IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y))
    (hdAB : Disjoint A B) (hQN : Q ⊆ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hNseesS : ∀ x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, ∃ y ∈ A ∪ B ∪ C, G.Adj x y)
    (hQnoRS : ∀ q ∈ Q, ¬ IsRightStar G A C B q)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hu₀N : u₀ ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hw₀N : w₀ ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}) (hu₀nw₀ : u₀ ≠ w₀) {R₀ : List V}
    (hban : IsBanister G A C B u₀ R₀ w₀) {v : V} (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvnew₀ : v ≠ w₀) (hvneu₀ : v ≠ u₀)
    (hSCswap : StepConnected G B C A) (hFoutswap : ∀ x ∈ F, x ∉ B ∪ A ∪ C)
    (hFantiswap : G.IsAntiCompleteBetween F (B ∪ A ∪ C)) {R₀' : List V}
    (hban' : IsBanister G B C A w₀ R₀' u₀) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x) {pq : List V}
    (hpqlen2 : 2 ≤ pq.length) (hpqQ : ∀ z ∈ pq, z ≠ v → z ∈ Q) {qk xk : V} (hxkAB : xk ∈ A ∪ B)
    (hxknadj : ¬G.Adj qk xk) (hpqFrom : IsAntipathFrom G pq v qk) (hvneqk : v ≠ qk) (hqkQ : qk ∈ Q)
    (hqkS : qk ∉ A ∪ B ∪ C) (hprefAB : ∀ z ∈ pq, z ≠ qk → ∀ x ∈ A ∪ B, G.Adj z x)
    (hintQ : ∀ z ∈ interior pq, z ∈ Q) (hintAB : ∀ z ∈ interior pq, ∀ x ∈ A ∪ B, G.Adj z x)
    (hw₀notpq : w₀ ∉ pq) (hu₀notpq : u₀ ∉ pq) (hw₀Q : ∀ q ∈ Q, G.Adj w₀ q)
    (hu₀Q : ∀ q ∈ Q, G.Adj u₀ q) (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq)
    (hclose : ∀ st y : V, y ∈ A ∪ B → ¬ G.Adj qk y → st ∉ pq → ¬ G.Adj st v → st ≠ v →
      (∀ q ∈ Q, G.Adj st q) → ¬ G.Adj st y → st ≠ y → Even pq.length) : False := by
  classical
  set N := {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
  have hpqEven : Even pq.length := by
    rcases hxkAB with hxA | hxB
    · exact hclose w₀ xk (Or.inl hxA) hxknadj hw₀notpq hvnw₀ (fun hc => hvnew₀ hc.symm)
        hw₀Q (hw₀RS.anticomplete xk (Or.inl hxA))
        (fun hc => hw₀RS.notMem (Or.inl (Or.inl (hc ▸ hxA))))
    · exact hclose u₀ xk (Or.inr hxB) hxknadj hu₀notpq hvnu₀ (fun hc => hvneu₀ hc.symm)
        hu₀Q (hu₀LS.anticomplete xk (Or.inl hxB))
        (fun hc => hu₀LS.notMem (Or.inl (Or.inr (hc ▸ hxB))))
  obtain ⟨hadj_qkA, hadj_qkB⟩ :=
    complete_cross_pairs_of_antipath_end hG hdAB hpqFrom hpqlen2 hvneqk hqkQ hvAB hintQ hintAB
        hSnotpq hpqEven
      hu₀LS hw₀RS hu₀notpq hw₀notpq hu₀Q hw₀Q hvnu₀ hvnw₀ hvneu₀ hvnew₀
  have hBnonA : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj b a := fun b hb =>
    exists_nonneighbour_in_B hSCswap hb
  have hA₂ne : ∃ a ∈ A, ¬ G.Adj qk a := by
    rcases hxkAB with h | h
    · exact ⟨xk, h, hxknadj⟩
    · obtain ⟨a, haA, hnab⟩ := hBnonA xk h
      exact ⟨a, haA, fun hqka => hnab (hadj_qkA a haA hqka xk h hxknadj).symm⟩
  have hB₂ne : ∃ b ∈ B, ¬ G.Adj qk b := by
    obtain ⟨a, haA, hqka⟩ := hA₂ne
    obtain ⟨b, hbB, hnab⟩ := exists_nonneighbour_in_B hSC haA
    exact ⟨b, hbB, fun hqkb => hnab (hadj_qkB a haA hqka b hbB hqkb)⟩
  have hqknF : qk ∉ F := fun hc => hQout qk hqkQ (Or.inr hc)
  have hqkFnbr : ∃ f ∈ F, G.Adj qk f := (hQnbr qk hqkQ).1
  have hqkneu₀ : qk ≠ u₀ := fun hc => hQnoLS qk hqkQ (hc ▸ hu₀LS)
  have hqknew₀ : qk ≠ w₀ := fun hc => hQnoRS qk hqkQ (hc ▸ hw₀RS)
  have hB₁ne : ∃ b ∈ B, G.Adj qk b :=
    exists_adj_mem_B_of_not_leftStar hG hK4nd hSC hFout hFconn hFanti hu₀LS hw₀RS hw₀F hban
      hqkS hqkFnbr (hNseesS qk (hQN hqkQ)) (hQnoLS qk hqkQ)
  have hA₁ne : ∃ a ∈ A, G.Adj qk a := by
    have hqkSswap : qk ∉ B ∪ A ∪ C := by rw [union3_comm B A C]; exact hqkS
    have hqkSnbrswap : ∃ y ∈ B ∪ A ∪ C, G.Adj qk y := by
      obtain ⟨y, hy, hadjy⟩ := hNseesS qk (hQN hqkQ)
      exact ⟨y, by rw [union3_comm B A C]; exact hy, hadjy⟩
    exact exists_adj_mem_B_of_not_leftStar hG hK4nd hSCswap hFoutswap hFconn hFantiswap
      (isRightStar_swap.mp hw₀RS) (isLeftStar_swap.mp hu₀LS)
          hu₀F hban'
      hqkSswap hqkFnbr hqkSnbrswap (fun hc =>
          hQnoRS qk hqkQ (isRightStar_swap.mpr hc))
  obtain ⟨a₁, bb₁, a₂, bb₂, ha₁X, ha₂Y, hb₁B, hb₂B, hna₁b₂, hb₂B₁, hb₁B₂, ha₁b₁, ha₂b₂⟩ :=
    exists_step_split_by_adj hpart hdAB hA₁ne hA₂ne hadj_qkA hadj_qkB
  obtain ⟨PP, hPP, hPPint⟩ :=
    exists_path_interior_in hFconn hu₀F hw₀F
  obtain ⟨hu₀w₀nadj, hnoCommon, hvPP, hqkPP⟩ :=
    not_adj_ends_and_interior_neighbours hG hdAB hFout hFanti hu₀LS hw₀RS hu₀nw₀ hu₀N.1 hw₀N.1 hvS
      hvF hvneu₀ hvnew₀ hvnu₀ hvnw₀ hvAB hqkQ hqknF hqkneu₀ hqknew₀ hu₀Q hw₀Q ha₁X.1 hb₁B
      ha₂Y.1 hb₂B hna₁b₂ ha₁b₁ ha₂b₂ hPP hPPint
  have hPP3 : 3 ≤ PP.length :=
    three_le_length_of_not_adj hPP hu₀nw₀ hu₀w₀nadj
  obtain ⟨f1, fn, hPintFrom⟩ : ∃ a b : V, IsPathFrom G (interior PP) a b :=
    ⟨_, _, isPathFrom_interior hPP.1 hPP3⟩
  obtain ⟨hu₀f1, hw₀fn, hu₀uniq, hw₀uniq⟩ := adj_interior_ends_of_isPathFrom hPP hPP3 hPintFrom
  have hSstars : ∀ S : Set V, S ⊆ F → ConnectedSet G S → (∃ f ∈ S, G.Adj v f) →
      (∃ f ∈ S, G.Adj qk f) → (∃ f ∈ S, G.Adj u₀ f) ∧ (∃ f ∈ S, G.Adj w₀ f) :=
    -- `exists_adj_ends_of_connectedSet` does not need the neighbour of `qk` in `S`
    fun S hSF hSconn hSv _ => exists_adj_ends_of_connectedSet hG hFout hFconn hFanti hQout hu₀LS
      hu₀F hw₀RS hu₀N.1 hw₀N.1 hu₀notpq hw₀notpq hu₀Q hw₀Q hvF hvneu₀ hvnew₀ hvnu₀ hvnw₀ hqkS
      hpqFrom hpqlen2 hpqQ hprefAB hSnotpq hpqEven ha₁X ha₂Y hb₁B hb₂B hb₁B₂ hb₂B₁
      hnoCommon S hSF hSconn hSv
  exact core_final_contradiction hG hFout hFanti hu₀LS hw₀RS hu₀N.1 hw₀N.1 hvS hvF hvneu₀ hvnew₀
    hvnu₀ hvnw₀ hvAB hqkQ hqknF hqkneu₀ hqknew₀ hu₀Q hw₀Q ha₁X.1 hb₂B hPPint hPintFrom
    hu₀f1 hw₀fn hu₀uniq hw₀uniq hnoCommon hvPP hqkPP hSstars

/-- Close the antipath `pq` from `v` to `q_k` with `y ∈ A ∪ B`, a non-neighbour of `q_k`, and a
vertex `st` complete to `Q` and nonadjacent to `v` and `y`. This is an antihole, so `pq` has an
even number of vertices. -/
private theorem even_length_of_close_antipath {G : SimpleGraph V} (hG : IsBerge G)
    {A C B Q : Set V} {v qk : V} {pq : List V} (hpqFrom : IsAntipathFrom G pq v qk)
    (hpqlen2 : 2 ≤ pq.length) (hqkQ : qk ∈ Q) (hqkS : qk ∉ A ∪ B ∪ C)
    (hvAB : ∀ x ∈ A ∪ B, G.Adj v x) (hintQ : ∀ z ∈ interior pq, z ∈ Q)
    (hintAB : ∀ z ∈ interior pq, ∀ x ∈ A ∪ B, G.Adj z x) (hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq) :
    ∀ st y : V, y ∈ A ∪ B → ¬ G.Adj qk y → st ∉ pq → ¬ G.Adj st v → st ≠ v →
      (∀ q ∈ Q, G.Adj st q) → ¬ G.Adj st y → st ≠ y → Even pq.length := by
  intro st y hyAB hnqk hstpq hstv hstnev hstQ hsty hstney
  have hyqk : y ≠ qk := fun hc => hqkS (Or.inl (hc ▸ hyAB))
  have hhole : IsHoleList Gᶜ (y :: st :: pq) := by
    refine isHoleList_of_path_add_two_vertices (G := Gᶜ) hpqFrom
      (by rw [pathLength.eq_1]; omega)
      ((SimpleGraph.compl_adj G st v).mpr ⟨hstnev, hstv⟩)
      ((SimpleGraph.compl_adj G y qk).mpr ⟨hyqk, fun hc => hnqk hc.symm⟩)
      ((SimpleGraph.compl_adj G st y).mpr ⟨hstney, hsty⟩)
      hstpq (hSnotpq y (Or.inl hyAB)) ?_ ?_ ?_ ?_
    · exact fun hc => ((SimpleGraph.compl_adj G st qk).mp hc).2 (hstQ qk hqkQ)
    · exact fun hc => ((SimpleGraph.compl_adj G y v).mp hc).2 (hvAB y hyAB).symm
    · exact fun z hz hc => ((SimpleGraph.compl_adj G st z).mp hc).2 (hstQ z (hintQ z hz))
    · exact fun z hz hc =>
        ((SimpleGraph.compl_adj G y z).mp hc).2 (hintAB z hz y hyAB).symm
  have hev := hG.even_of_isHoleList_compl hhole
  simp only [List.length_cons] at hev
  rw [Nat.even_iff] at hev ⊢
  omega

/-- The part of `core` after the choice of `v`. It takes a shortest antipath `pq` from `v` through
`Q` to a vertex `q_k` with a non-neighbour in `A ∪ B`, and shows that every vertex of `pq` other
than `q_k` is complete to `A ∪ B`. -/
private theorem core_after_vertex [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F Q : Set V} (hSC : StepConnected G A C B)
    (hQnbr : ∀ q ∈ Q, (∃ f ∈ F, G.Adj q f) ∧ ∃ w ∈ A ∪ B ∪ C, G.Adj q w)
    (hQnoLS : ∀ q ∈ Q, ¬IsLeftStar G A C B q) (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet G F) (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) {u₀ : V}
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f) {w₀ : V}
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hQout : ∀ v ∈ Q, v ∉ A ∪ B ∪ C ∪ F)
    (hpart : ∀ (X Y : Set V), X ∪ Y = A ∨ X ∪ Y = B → Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∃ a₁ R₁ b₁ a₂ R₂ b₂, IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y))
    (hdAB : Disjoint A B) (hNnotS : ∀ x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, x ∉ A ∪ B ∪ C)
    (hQN : Q ⊆ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hNseesS : ∀ x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, ∃ y ∈ A ∪ B ∪ C, G.Adj x y)
    (hQnoRS : ∀ q ∈ Q, ¬ IsRightStar G A C B q)
    (hRSQ : ∀ w : V, IsRightStar G A C B w → (∃ f ∈ F, G.Adj w f) → VertexComplete G w Q)
    (hLSQ : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → VertexComplete G u Q)
    (hK4nd : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hu₀N : u₀ ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hw₀N : w₀ ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}) (hu₀nw₀ : u₀ ≠ w₀) {R₀ : List V}
    (hban : IsBanister G A C B u₀ R₀ w₀) {v : V} (hvF : v ∉ F) (hvS : v ∉ A ∪ B ∪ C)
    (hvnu₀ : ¬ G.Adj u₀ v) (hvnw₀ : ¬ G.Adj w₀ v) (hvnew₀ : v ≠ w₀) (hvneu₀ : v ≠ u₀)
    (hSCswap : StepConnected G B C A) (hFoutswap : ∀ x ∈ F, x ∉ B ∪ A ∪ C)
    (hFantiswap : G.IsAntiCompleteBetween F (B ∪ A ∪ C)) {R₀' : List V}
    (hban' : IsBanister G B C A w₀ R₀' u₀) (hvAB : ∀ x ∈ A ∪ B, G.Adj v x)
    (hGoodex : ∃ p : List V, IsAntipathList G p ∧ p.head? = some v ∧ 2 ≤ p.length ∧
      (∀ z ∈ p, z ≠ v → z ∈ Q) ∧ (∃ qk : V, p.getLast? = some qk ∧ ∃ x ∈ A ∪ B, ¬ G.Adj qk x)) :
    False := by
  classical
  set N := {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
  obtain ⟨pq, ⟨hpqpath, hpqhead, hpqlen2, hpqQ, qk, hqklast, xk, hxkAB, hxknadj⟩, hpqmin⟩ :=
    exists_min_nat
      (fun p : List V => IsAntipathList G p ∧ p.head? = some v ∧ 2 ≤ p.length ∧
        (∀ z ∈ p, z ≠ v → z ∈ Q) ∧
        (∃ qk : V, p.getLast? = some qk ∧ ∃ x ∈ A ∪ B, ¬ G.Adj qk x))
      List.length hGoodex
  have hpqpos : 0 < pq.length := by omega
  have hq0 : pq[0]'hpqpos = v := getElem_zero_of_head? hpqhead hpqpos
  have hqkidx : pq[pq.length - 1]'(by omega) = qk :=
    getElem_last_of_getLast? hqklast hpqpos
  have hpqFrom : IsAntipathFrom G pq v qk := ⟨hpqpath, hpqhead, hqklast⟩
  have hvneqk : v ≠ qk := by
    rw [← hq0, ← hqkidx]
    exact path_ne_of_ne_index hpqpath hpqpos (by omega) (by omega)
  have hqkQ : qk ∈ Q :=
    hpqQ qk (isPathFrom_ends_mem hpqFrom).2 (fun hc => hvneqk hc.symm)
  have hqkS : qk ∉ A ∪ B ∪ C := hNnotS qk (hQN hqkQ)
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
      refine ⟨isPathList_take hpqpath (by omega), ?_, by omega, ?_,
        pq[j]'hj, ?_, x, hx, hnadj⟩
      · have h := head?_slice pq (i := 0) (j := j) (Nat.zero_le j) hj
        simpa [hq0] using h
      · intro z hz hzv
        exact hpqQ z ((List.take_sublist (j + 1) pq).subset hz) hzv
      · have h := getLast?_slice pq (i := 0) (j := j) (Nat.zero_le j) hj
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
    exact getElem_eq_of_index_eq pq (by omega) hj (by omega)
  have hintQ : ∀ z ∈ interior pq, z ∈ Q := by
    intro z hz
    rw [mem_interior_iff_of_pathFrom hpqFrom] at hz
    exact hpqQ z hz.1 hz.2.1
  have hintAB : ∀ z ∈ interior pq, ∀ x ∈ A ∪ B, G.Adj z x := by
    intro z hz x hx
    rw [mem_interior_iff_of_pathFrom hpqFrom] at hz
    exact hprefAB z hz.1 hz.2.2 x hx
  have hw₀notpq : w₀ ∉ pq := by
    intro hmem
    by_cases hwv : w₀ = v
    · exact hvnew₀ hwv.symm
    · exact hQnoRS w₀ (hpqQ w₀ hmem hwv) hw₀RS
  have hu₀notpq : u₀ ∉ pq := by
    intro hmem
    by_cases hwv : u₀ = v
    · exact hvneu₀ hwv.symm
    · exact hQnoLS u₀ (hpqQ u₀ hmem hwv) hu₀LS
  have hw₀Q : ∀ q ∈ Q, G.Adj w₀ q := hRSQ w₀ hw₀RS hw₀F
  have hu₀Q : ∀ q ∈ Q, G.Adj u₀ q := hLSQ u₀ hu₀LS hu₀F
  have hSnotpq : ∀ y ∈ A ∪ B ∪ C, y ∉ pq := by
    intro y hy hmem
    by_cases hyv : y = v
    · exact hvS (hyv ▸ hy)
    · exact hNnotS y (hQN (hpqQ y hmem hyv)) hy
  have hxknotpq : xk ∉ pq := hSnotpq xk (Or.inl hxkAB)
  have hclose := even_length_of_close_antipath hG hpqFrom hpqlen2 hqkQ hqkS hvAB hintQ hintAB
    hSnotpq
  exact core_after_antipath hG hSC hQnbr hQnoLS hFout hFconn hFanti hu₀LS hu₀F hw₀RS hw₀F hQout
      hpart hdAB hQN hNseesS hQnoRS hK4nd hu₀N hw₀N hu₀nw₀ hban hvF hvS hvnu₀ hvnw₀ hvnew₀ hvneu₀
      hSCswap hFoutswap hFantiswap hban' hvAB hpqlen2 hpqQ hxkAB hxknadj hpqFrom hvneqk hqkQ hqkS
      hprefAB hintQ hintAB hw₀notpq hu₀notpq hw₀Q hu₀Q hSnotpq hclose

/-- Let `Q ∪ {v}` be anticonnected with `v ∉ Q`, and let some vertex of `A` have a non-neighbour in
`Q`. Then some antipath from `v` through `Q` ends at a vertex with a non-neighbour in `A ∪ B`. -/
private theorem exists_antipath_to_nonadj {G : SimpleGraph V} {A B Q : Set V} {v : V}
    (hAnb : ∃ a ∈ A, ∃ q ∈ Q, ¬G.Adj a q) (hQvanti : AnticonnectedSet G (Q ∪ {v}))
    (hvQ : v ∉ Q) :
    ∃ p : List V, IsAntipathList G p ∧ p.head? = some v ∧ 2 ≤ p.length ∧
      (∀ z ∈ p, z ≠ v → z ∈ Q) ∧ (∃ qk : V, p.getLast? = some qk ∧ ∃ x ∈ A ∪ B, ¬ G.Adj qk x) := by
  obtain ⟨a, haA, qa, hqaQ, hnaq⟩ := id hAnb
  obtain ⟨p, hp, hpmem⟩ :=
    exists_isAntipathFrom_of_anticonnected hQvanti
      (Or.inr rfl : v ∈ Q ∪ ({v} : Set V)) (Or.inl hqaQ : qa ∈ Q ∪ ({v} : Set V))
  have hvq : v ≠ qa := fun hc => hvQ (hc ▸ hqaQ)
  refine ⟨p, hp.1, hp.2.1, two_le_length_of_ends_ne (G := Gᶜ) hp hvq, ?_, qa, hp.2.2, a,
    Or.inl haA, fun hcon => hnaq hcon.symm⟩
  intro z hz hzv
  rcases hpmem z hz with h | h
  · exact h
  · exact absurd (Set.mem_singleton_iff.mp h) hzv

/-- The part of `core` after the first facts about `F`, `Q` and the stars. It fixes a banister
through `F`, the anticomponent `N₁` of the neighbours of `F` that contains `Q`, and a vertex
`v ∈ N₁` outside `Q` with a non-neighbour in `Q`. Then `v` is complete to `A ∪ B`. -/
private theorem core_after_star_facts [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))) (hno : ¬ AdmitsBalancedSkewPartition G)
    {A C B F Q : Set V} (hbr : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V, (IsOneBreaker G A C B F' Q' ∨ IsOneBreaker G B C A F' Q') →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard) (hSC : StepConnected G A C B)
    (hQnbr : ∀ q ∈ Q, (∃ f ∈ F, G.Adj q f) ∧ ∃ w ∈ A ∪ B ∪ C, G.Adj q w)
    (hQnoLS : ∀ q ∈ Q, ¬IsLeftStar G A C B q) (hFout : ∀ v ∈ F, v ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet G F) (hFanti : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) {u₀ : V}
    (hu₀LS : IsLeftStar G A C B u₀) (hu₀F : ∃ f ∈ F, G.Adj u₀ f) {w₀ : V}
    (hw₀RS : IsRightStar G A C B w₀) (hw₀F : ∃ f ∈ F, G.Adj w₀ f)
    (hQout : ∀ v ∈ Q, v ∉ A ∪ B ∪ C ∪ F) (hQanti : AnticonnectedSet G Q)
    (hAnb : ∃ a ∈ A, ∃ q ∈ Q, ¬G.Adj a q)
    (hpart : ∀ (X Y : Set V), X ∪ Y = A ∨ X ∪ Y = B → Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∃ a₁ R₁ b₁ a₂ R₂ b₂, IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y))
    (hdAB : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hNnotS : ∀ x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, x ∉ A ∪ B ∪ C)
    (hQN : Q ⊆ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hLSN : ∀ x : V, IsLeftStar G A C B x → (∃ f ∈ F, G.Adj x f) →
      x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hRSN : ∀ x : V, IsRightStar G A C B x → (∃ f ∈ F, G.Adj x f) →
      x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f})
    (hNseesS : ∀ x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}, ∃ y ∈ A ∪ B ∪ C, G.Adj x y)
    (hQnoRS : ∀ q ∈ Q, ¬ IsRightStar G A C B q)
    (hRSQ : ∀ w : V, IsRightStar G A C B w → (∃ f ∈ F, G.Adj w f) → VertexComplete G w Q)
    (hbrswap : IsOneBreaker G B C A F Q)
    (hLSQ : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → VertexComplete G u Q) :
    False := by
  classical
  set N := {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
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
    exact hw₀RS.anticomplete y (Or.inl hy) (hc ▸ hu₀LS.complete y hy)
  obtain ⟨R₀, hban, -⟩ :=
    exists_banister_through_connected_set hFout hFanti hFconn hu₀LS hw₀RS hAne hBne hu₀F hw₀F
  obtain ⟨-, -, q₀, hq₀Q, -⟩ := id hAnb
  obtain ⟨N₁, hN₁, hQN₁, hq₀N₁⟩ := exists_anticomponent_superset hQN hQanti hq₀Q
  have hstarN₁ : ∃ s ∈ N₁, IsLeftStar G A C B s ∨ IsRightStar G A C B s :=
    exists_star_mem_anticomponent hG hK4nd hno hSC hFout hFconn hFanti hu₀LS hu₀F hw₀RS hw₀F hban
        hN₁ hq₀N₁ hNseesS
  obtain ⟨sstar, hsN₁, hsStar⟩ := hstarN₁
  have hsQ : sstar ∉ Q := by
    intro hq
    rcases hsStar with h | h
    · exact hQnoLS sstar hq h
    · exact hQnoRS sstar hq h
  obtain ⟨v, hvN₁, hvQ, q', hq'Q, hvq'⟩ :=
    exists_cross_edge (G := Gᶜ) hN₁.2.1 hQN₁ hq₀Q hsN₁ hsQ
  have hvN : v ∈ N := hN₁.1 hvN₁
  have hvF : v ∉ F := hvN.1
  have hvS : v ∉ A ∪ B ∪ C := hNnotS v hvN
  have hvnbQ : ∃ q ∈ Q, ¬ G.Adj v q :=
    ⟨q', hq'Q, ((SimpleGraph.compl_adj G v q').mp hvq').2⟩
  have hvnotLS : ¬ IsLeftStar G A C B v := by
    intro h
    obtain ⟨q, hqQ, hnadj⟩ := hvnbQ
    exact hnadj (hLSQ v h hvN.2 q hqQ)
  have hvnotRS : ¬ IsRightStar G A C B v := by
    intro h
    obtain ⟨q, hqQ, hnadj⟩ := hvnbQ
    exact hnadj (hRSQ v h hvN.2 q hqQ)
  have hQvanti : AnticonnectedSet G (Q ∪ {v}) :=
    connectedSet_union_singleton hQanti ⟨q', hq'Q, hvq'⟩
  have hvnadjLS : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) → ¬ G.Adj u v :=
    not_adj_leftStar_of_maximal_oneBreaker hbr (fun F' Q' h => hmax F' Q' (Or.inl h)) hvF hvS hvN.2
        (hNseesS v hvN)
      hvQ hvnotLS hQvanti hLSQ
  have hvSswap : v ∉ B ∪ A ∪ C := by rw [union3_comm B A C]; exact hvS
  have hvSnbrswap : ∃ y ∈ B ∪ A ∪ C, G.Adj v y := by
    obtain ⟨y, hy, hadjy⟩ := hNseesS v hvN
    exact ⟨y, by rw [union3_comm B A C]; exact hy, hadjy⟩
  have hvnadjRS : ∀ w : V, IsRightStar G A C B w → (∃ f ∈ F, G.Adj w f) → ¬ G.Adj w v := by
    intro w hw hwF
    exact not_adj_leftStar_of_maximal_oneBreaker hbrswap (fun F' Q' h => hmax F' Q' (Or.inr h)) hvF
        hvSswap hvN.2
      hvSnbrswap hvQ (fun hc => hvnotRS (isRightStar_swap.mpr hc)) hQvanti
      (fun u hu huF => hRSQ u (isRightStar_swap.mpr hu) huF)
      w (isRightStar_swap.mp hw) hwF
  have hvnu₀ : ¬ G.Adj u₀ v := hvnadjLS u₀ hu₀LS hu₀F
  have hvnw₀ : ¬ G.Adj w₀ v := hvnadjRS w₀ hw₀RS hw₀F
  have hvnew₀ : v ≠ w₀ := fun hc => hvnotRS (hc ▸ hw₀RS)
  have hvneu₀ : v ≠ u₀ := fun hc => hvnotLS (hc ▸ hu₀LS)
  have hvB : VertexComplete G v B :=
    vertexComplete_B_of_not_star hG hK4 hSC hFout hFconn hFanti hu₀LS hu₀F hw₀RS hw₀F hban
      hvS hvN.2 (hNseesS v hvN) hvnotLS hvnotRS hvnw₀
  have hSCswap : StepConnected G B C A := stepConnected_swap hSC
  have hFoutswap : ∀ x ∈ F, x ∉ B ∪ A ∪ C := by
    intro x hx
    rw [union3_comm B A C]
    exact hFout x hx
  have hFantiswap : G.IsAntiCompleteBetween F (B ∪ A ∪ C) := by
    intro x hx y hy
    rw [union3_comm B A C] at hy
    exact hFanti hx hy
  obtain ⟨R₀', hban', -⟩ :=
    exists_banister_through_connected_set hFoutswap hFantiswap hFconn
        (isRightStar_swap.mp hw₀RS)
      (isLeftStar_swap.mp hu₀LS) hBne hAne hw₀F hu₀F
  have hvA : VertexComplete G v A :=
    vertexComplete_B_of_not_star hG hK4 hSCswap hFoutswap hFconn hFantiswap
      (isRightStar_swap.mp hw₀RS) hw₀F (isLeftStar_swap.mp hu₀LS)
          hu₀F hban'
      hvSswap hvN.2 hvSnbrswap (fun hc => hvnotRS (isRightStar_swap.mpr hc))
      (fun hc => hvnotLS (isLeftStar_swap.mpr hc)) hvnu₀
  have hvAB : ∀ x ∈ A ∪ B, G.Adj v x := by
    rintro x (hx | hx)
    · exact hvA x hx
    · exact hvB x hx
  have hGoodex := exists_antipath_to_nonadj (B := B) hAnb hQvanti hvQ
  exact core_after_vertex hG hSC hQnbr hQnoLS hFout hFconn hFanti hu₀LS hu₀F hw₀RS hw₀F hQout hpart
      hdAB hNnotS hQN hNseesS hQnoRS hRSQ hLSQ hK4nd hu₀N hw₀N hu₀nw₀ hban hvF hvS hvnu₀ hvnw₀
      hvnew₀ hvneu₀ hSCswap hFoutswap hFantiswap hban' hvAB hGoodex

/-- The main part of the proof of statement 11.5 of Chudnovsky, Robertson, Seymour and Thomas
(2006). It treats a 1-breaker `(S, F, Q)` with `|F| + |Q|` maximum, possibly after exchanging left
and right, in a graph with no balanced skew partition. The main steps of the proof are the `have`s
below, in order. -/
private theorem core [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hno : ¬ AdmitsBalancedSkewPartition G)
    {A C B F Q : Set V} (hbr : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V,
      (IsOneBreaker G A C B F' Q' ∨ IsOneBreaker G B C A F' Q') →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard) : False := by
  classical
  obtain ⟨hSC, ⟨hFout, hFconn, hFanti, ⟨u₀, hu₀LS, hu₀F⟩, ⟨w₀, hw₀RS, hw₀F⟩⟩,
    ⟨hQout, hQanti⟩, ⟨hAnb, hBnb⟩, hQnbr, ⟨z₀, hz₀LS, hz₀F, hz₀Q⟩, hQnoLS⟩ := id hbr
  obtain ⟨⟨hdAB, hdAC, hdBC⟩, ⟨hAne, hBne⟩, hrungcov, hinstep, hpart⟩ := id hSC
  have hFsub : F ⊆ (A ∪ B ∪ C)ᶜ := fun f hf => hFout f hf
  set N : Set V := {x : V | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
  have hNnotS : ∀ x ∈ N, x ∉ A ∪ B ∪ C := by
    intro x hx hxS
    obtain ⟨f, hf, hadj⟩ := hx.2
    exact hFanti hf hxS hadj.symm
  have hQN : Q ⊆ N := fun q hq => ⟨fun hc => hQout q hq (Or.inr hc), (hQnbr q hq).1⟩
  have hLSN : ∀ x : V, IsLeftStar G A C B x → (∃ f ∈ F, G.Adj x f) → x ∈ N := by
    intro x hx hxF
    obtain ⟨y, hy⟩ := hAne
    exact ⟨not_mem_of_adj_strip hFanti (Or.inl (Or.inl hy)) (hx.complete y hy), hxF⟩
  have hRSN : ∀ x : V, IsRightStar G A C B x → (∃ f ∈ F, G.Adj x f) → x ∈ N := by
    intro x hx hxF
    obtain ⟨y, hy⟩ := hBne
    exact ⟨not_mem_of_adj_strip hFanti (Or.inl (Or.inr hy)) (hx.complete y hy), hxF⟩
  have hNseesS : ∀ x ∈ N, ∃ y ∈ A ∪ B ∪ C, G.Adj x y := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := hx.1
    have hxS : x ∉ A ∪ B ∪ C := hNnotS x hx
    have hxQ : x ∉ Q := by
      intro hq
      obtain ⟨y, hy, hadj⟩ := (hQnbr x hq).2
      exact hcon y hy hadj
    have hbr' : IsOneBreaker G A C B (F ∪ {x}) Q := by
      refine ⟨hSC, ⟨?_, ?_, ?_, ⟨u₀, hu₀LS, ?_⟩, ⟨w₀, hw₀RS, ?_⟩⟩, ⟨?_, hQanti⟩,
        ⟨hAnb, hBnb⟩, ?_, ⟨z₀, hz₀LS, ?_, hz₀Q⟩, hQnoLS⟩
      · rintro v (hv | hv)
        · exact hFout v hv
        · exact (Set.mem_singleton_iff.mp hv) ▸ hxS
      · exact connectedSet_union_singleton hFconn hx.2
      · rintro v (hv | hv) y hy
        · exact hFanti hv hy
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
  have hno114 : ¬ ∃ w : V, IsRightStar G A C B w ∧ (∃ f ∈ F, G.Adj w f) ∧
      ∃ q ∈ Q, ¬ G.Adj w q := by
    intro hex
    exact no_anticonnected_set_between_stars G hG hK4 hprism A C B hSC F hFsub hFconn hFanti
      ⟨Q, fun q hq => hQout q hq, hQanti, hex, hBnb, ⟨z₀, hz₀LS, hz₀F, hz₀Q⟩,
        fun q hq => (hQnbr q hq).1, fun q hq => (hQnbr q hq).2, hQnoLS⟩
  have hQnoRS : ∀ q ∈ Q, ¬ IsRightStar G A C B q := by
    intro q hq hRS
    exact hno114 ⟨q, hRS, (hQnbr q hq).1, q, hq, G.irrefl⟩
  have hRSQ : ∀ w : V, IsRightStar G A C B w → (∃ f ∈ F, G.Adj w f) →
      VertexComplete G w Q := by
    intro w hRS hwF
    by_contra hcon
    simp only [VertexComplete, not_forall] at hcon
    obtain ⟨q, hq⟩ := hcon
    obtain ⟨hqQ, hqadj⟩ := by simpa using hq
    exact hno114 ⟨w, hRS, hwF, q, hqQ, hqadj⟩
  have hbrswap : IsOneBreaker G B C A F Q :=
    oneBreaker_swap hbr ⟨w₀, hw₀RS, hw₀F, hRSQ w₀ hw₀RS hw₀F⟩ hQnoRS
  have hLSQ : ∀ u : V, IsLeftStar G A C B u → (∃ f ∈ F, G.Adj u f) →
      VertexComplete G u Q := by
    intro u hLS huF
    by_contra hcon
    simp only [VertexComplete, not_forall] at hcon
    obtain ⟨q, hq⟩ := hcon
    obtain ⟨hqQ, hqadj⟩ := by simpa using hq
    obtain ⟨hSC', ⟨hFout', hFconn', hFanti', -, -⟩, ⟨hQout', -⟩, -,
      hQnbr', ⟨z₁, hz₁LS, hz₁F, hz₁Q⟩, hQnoLS'⟩ := id hbrswap
    exact no_anticonnected_set_between_stars G hG hK4 hprism B C A hSC' F (fun f hf => hFout' f hf)
        hFconn' hFanti'
      ⟨Q, fun q' hq' => hQout' q' hq', hQanti,
        ⟨u, isLeftStar_swap.mp hLS, huF, q, hqQ, hqadj⟩, hAnb,
        ⟨z₁, hz₁LS, hz₁F, hz₁Q⟩,
        fun q' hq' => (hQnbr' q' hq').1, fun q' hq' => (hQnbr' q' hq').2, hQnoLS'⟩
  -- ==================================================================================
  -- Shared data: the banister through `F`, the anticomponent `N₁ ⊇ Q`, and basic facts.
  -- ==================================================================================
  exact core_after_star_facts hG hK4 hno hbr hmax hSC hQnbr hQnoLS hFout hFconn hFanti hu₀LS hu₀F
    hw₀RS hw₀F hQout hQanti hAnb hpart hdAB hAne hBne hNnotS hQN hLSN hRSN hNseesS hQnoRS hRSQ
    hbrswap hLSQ

/-- Let `G` be Berge with no appearance of `K₄` and no even prism. If `G` has a 1-breaker, then `G`
admits a balanced skew partition. This is statement 11.5 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem balancedSkewPartition_of_oneBreaker [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ∃ A C B F Q : Set V, IsOneBreaker G A C B F Q) :
    AdmitsBalancedSkewPartition G := by
  classical
  by_contra hno
  obtain ⟨A, C, B, F₀, Q₀, hbr₀⟩ := hbreaker
  obtain ⟨⟨F, Q⟩, hP, hmax⟩ :=
    exists_max_nat
      (fun FQ : Set V × Set V =>
        IsOneBreaker G A C B FQ.1 FQ.2 ∨ IsOneBreaker G B C A FQ.1 FQ.2)
      (fun FQ => FQ.1.ncard + FQ.2.ncard) (2 * Nat.card V)
      (by
        rintro ⟨F', Q'⟩ -
        have h1 := Set.ncard_le_card F'
        have h2 := Set.ncard_le_card Q'
        simp only
        omega)
      ⟨(F₀, Q₀), Or.inl hbr₀⟩
  rcases hP with h | h
  · exact core hG hK4 hprism hno h (fun F' Q' hF' => hmax (F', Q') hF')
  · exact core hG hK4 hprism hno h (fun F' Q' hF' => hmax (F', Q') hF'.symm)

end PaperLib.PerfectGraph
