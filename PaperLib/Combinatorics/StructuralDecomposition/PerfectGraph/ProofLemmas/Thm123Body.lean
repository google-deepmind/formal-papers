/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm123BodyPart1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Staircases
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm123Minimal
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismFromBanisterAndStep
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismFromPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StaircaseStepBanisterOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm121C3PathCons
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S10.Thm_10_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S10.Thm_10_4
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_4
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S11.Thm_11_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S12.Thm_12_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S12.Thm_12_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm123Claim3RungEdgeCharacterization

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm123Body`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm123BodyPart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm123Body
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Staircases PaperLib.PerfectGraph.Types.Staircases.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm123Minimal
variable {V : Type*}

/-- **12.3 (4)**: *"`b₀` has neighbours in `{f₁, …, f_{k−1}}`."* -/
theorem claim4 [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : Setup G A C B a₀ R₀ b₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w)
    (hnotB : ¬ SPGT.VertexComplete G fk B)
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : SPGT.Anticomplete G {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀})
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x) (hfkb₂ : ¬ G.Adj fk b₂)
    (hclaim3 : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) :
    ∃ w ∈ f, w ≠ fk ∧ G.Adj b₀ w := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hFout, hFconn, -, -⟩, -, hFeq, hfpath, hflen, hf₁left, hf₁uniq,
    hfkatt, hattuniq, hnomajor⟩ := hS
  obtain ⟨hstrip, hban, -⟩ := hK.1
  obtain ⟨⟨hAB, hAC, hBC⟩, -, -, -, -⟩ := hstrip
  obtain ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩ := hstep
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hfpath.2.1
  have hfkmem : fk ∈ f := List.mem_of_mem_getLast? hfpath.2.2
  have hf₁fk : f₁ ≠ fk := by
    rintro rfl
    obtain ⟨y, hy, hadj⟩ := hfkatt
    exact hf₁left.2.2 y hy hadj
  have hR₁S := claim3_rung_mem_ABC hr₁
  have hR₂S := claim3_rung_mem_ABC hr₂
  have ha₁R₁ : a₁ ∈ R₁ := List.mem_of_mem_head? hr₁.1.2.1
  have hb₁R₁ : b₁ ∈ R₁ := List.mem_of_mem_getLast? hr₁.1.2.2
  have ha₂R₂ : a₂ ∈ R₂ := List.mem_of_mem_head? hr₂.1.2.1
  have hb₂R₂ : b₂ ∈ R₂ := List.mem_of_mem_getLast? hr₂.1.2.2
  have ha₀R₀ : a₀ ∈ R₀ := List.mem_of_mem_head? hban.1.2.1
  have hb₀R₀ : b₀ ∈ R₀ := List.mem_of_mem_getLast? hban.1.2.2
  have hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ :=
    PaperLib.PerfectGraph.ProofLemmas.PrismFromBanisterAndStep.formPrism_of_banister_and_step hban
      ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩
  have ha₀b₀ : a₀ ≠ b₀ := by
    intro e
    have hadj := hban.2.2.1.2.1 a₁ hr₁.2.1
    rw [e] at hadj
    exact hban.2.2.2.1.2.2 a₁ (Or.inl hr₁.2.1) hadj
  have hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
    rintro ⟨n, H, K', happ, -⟩
    exact hK4 ⟨n, H, K', happ⟩
  by_contra hcon
  push Not at hcon
  by_cases hb₀fk : G.Adj b₀ fk
  · -- The paper's second case: `f_k` is the unique neighbour of `b₀` in `F`.
    have hb₀only : ∀ w ∈ f, G.Adj b₀ w → w = fk := by
      intro w hw hadj
      by_contra hwfk
      exact hcon w hw hwfk hadj
    have hfkNoR₂ : ∀ v ∈ R₂, ¬ G.Adj fk v := by
      intro v hv hadj
      have h := (hclaim3 fk hfkmem v hv).mp hadj
      exact hf₁fk h.1.symm
    have hform₀₁₂ : FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ :=
      (PaperLib.PerfectGraph.ProofLemmas.StaircaseStepBanisterOddPrism.staircaseStepBanisterOddPrism
        G A C B a₀ b₀ a₁ b₁ a₂ b₂ R₀ R₁ R₂ hK.1
        ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩ hG hprism).1
    let KP : Set V :=
      {z : V | z ∈ R₀} ∪ {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂}
    have hfkKP : fk ∉ KP := by
      change fk ∉ ({z : V | z ∈ R₀} ∪ {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂})
      rintro ((h | h) | h)
      · exact hdisj fk hfkmem h
      · exact hFout (by rw [hFeq]; exact hfkmem) (hR₁S fk h)
      · exact hFout (by rw [hFeq]; exact hfkmem) (hR₂S fk h)
    have hlocal : LocalForPrism ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂
        (attachments G ({fk} : Set V) KP) := by
      by_contra hnlocal
      have hres := PaperLib.PerfectGraph.Statements.S10.SPGT.thm_10_4 G hG hK4'
        ![a₀, a₁, a₂] ![b₀, b₁, b₂] ![R₀, R₁, R₂]
        KP ({fk} : Set V) hform₀₁₂ rfl (by simpa using hfkKP) (by simp [ConnectedSet])
        (by intro hev; exact (hprism ⟨_, _, _, _, _, hev⟩).elim)
        hnlocal (by
          intro z hz hzR₀
          obtain ⟨-, w, hw, hzw⟩ := hz
          simp only [Set.mem_singleton_iff] at hw
          subst w
          exact hfkNoR₂ z (by simpa using hzR₀) hzw.symm)
      exact Set.not_nontrivial_singleton hres.1
    obtain ⟨x₁, hx₁R₁, hx₁ne, hfkx₁⟩ := hfk₁
    have hb₀att : b₀ ∈ attachments G ({fk} : Set V) KP := by
      refine ⟨?_, fk, by simp, hb₀fk⟩
      exact Or.inl (Or.inl hb₀R₀)
    have hx₁att : x₁ ∈ attachments G ({fk} : Set V) KP := by
      refine ⟨?_, fk, by simp, hfkx₁.symm⟩
      exact Or.inl (Or.inr hx₁R₁)
    have hlocalB : attachments G ({fk} : Set V) KP ⊆
        ({![b₀, b₁, b₂] 0, ![b₀, b₁, b₂] 1, ![b₀, b₁, b₂] 2} : Set V) := by
      rcases hlocal with h | h | h | h | h
      · exact False.elim (hban.2.1 x₁ (h hx₁att) (hR₁S x₁ hx₁R₁))
      · exact False.elim (hban.2.1 b₀ hb₀R₀ (hR₁S b₀ (h hb₀att)))
      · exact False.elim (hR₁R₂ x₁ hx₁R₁ (h hx₁att))
      · have hb := h hb₀att
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hb
        rcases hb with e | e | e
        · exact False.elim (ha₀b₀ e.symm)
        · exact False.elim (hban.2.1 b₀ hb₀R₀
            (by rw [e]; exact Or.inl (Or.inl hr₁.2.1)))
        · exact False.elim (hban.2.1 b₀ hb₀R₀
            (by rw [e]; exact Or.inl (Or.inl hr₂.2.1)))
      · exact h
    have hfkR₁only : ∀ y ∈ R₁, G.Adj fk y → y = b₁ := by
      intro y hy hadj
      have hyatt : y ∈ attachments G ({fk} : Set V) KP :=
        ⟨Or.inl (Or.inr hy), fk, by simp, hadj.symm⟩
      have hyB := hlocalB hyatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyB
      rcases hyB with e | e | e
      · exact (hban.2.1 b₀ hb₀R₀ (e ▸ hR₁S y hy)).elim
      · exact e
      · exact (hR₁R₂ y hy (e ▸ hb₂R₂)).elim
    have hfk_b₁ : G.Adj fk b₁ := by
      have hx₁eq := hfkR₁only x₁ hx₁R₁ hfkx₁
      exact hx₁eq ▸ hfkx₁
    have hodd := PaperLib.PerfectGraph.Statements.S11.SPGT.thm_11_3 G hG hprism A C B hK.1.1
      a₀ b₀ R₀ hban
    have hoddR₁ : Odd (pathLength R₁) := hodd.1 a₁ R₁ b₁ hr₁
    have hoddR₂ : Odd (pathLength R₂) := hodd.1 a₂ R₂ b₂ hr₂
    have hb₀notR₂ : b₀ ∉ R₂ := by
      intro hbR
      exact hban.2.1 b₀ hb₀R₀ (hR₂S b₀ hbR)
    have hb₀R₂adj : ∀ y ∈ R₂, (G.Adj b₀ y ↔ y = b₂) := by
      intro y hy
      rw [claim3_banister_rung_edges hban hr₂ b₀ hb₀R₀ y hy]
      constructor
      · rintro (⟨e, -⟩ | ⟨-, e⟩)
        · exact (ha₀b₀ e.symm).elim
        · exact e
      · intro e
        exact Or.inr ⟨rfl, e⟩
    have hq₂ : IsPathFrom G (b₀ :: R₂.reverse) b₀ a₂ := by
      have hr := PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_reverse hr₂.1
      refine PaperLib.PerfectGraph.ProofLemmas.Thm121C3PathCons.isPathFrom_cons hr ?_ ?_
      · simpa only [List.mem_reverse] using hb₀notR₂
      · intro y hy
        rw [List.mem_reverse] at hy
        simpa only [SimpleGraph.adj_comm] using hb₀R₂adj y hy
    have hfq₂disj : ∀ x ∈ f, x ∉ b₀ :: R₂.reverse := by
      intro x hx hxq
      rcases List.mem_cons.mp hxq with e | hxR
      · subst x
        exact hdisj b₀ hx hb₀R₀
      · exact hFout (by rw [hFeq]; exact hx) (hR₂S x (List.mem_reverse.mp hxR))
    have hcrossfq₂ : ∀ x ∈ f, ∀ y ∈ b₀ :: R₂.reverse,
        (G.Adj x y ↔ (x = fk ∧ y = b₀) ∨ (x = f₁ ∧ y = a₂)) := by
      intro x hx y hy
      rcases List.mem_cons.mp hy with hyb | hyR
      · constructor
        · intro hadj
          have hadj' : G.Adj b₀ x := by rw [← hyb]; exact hadj.symm
          exact Or.inl ⟨hb₀only x hx hadj', hyb⟩
        · rintro (hl | hr)
          · rw [hl.1, hl.2]
            exact hb₀fk.symm
          · have : b₀ = a₂ := hyb.symm.trans hr.2
            exact False.elim (hban.2.1 b₀ hb₀R₀
              (by rw [this]; exact Or.inl (Or.inl hr₂.2.1)))
      · have hyR₂ := List.mem_reverse.mp hyR
        rw [hclaim3 x hx y hyR₂]
        constructor
        · rintro ⟨e1, e2⟩
          exact Or.inr ⟨e1, e2⟩
        · rintro (⟨-, e⟩ | h)
          · exact (hban.2.1 b₀ hb₀R₀ (e ▸ hR₂S y hyR₂)).elim
          · exact h
    have hhole₂ : IsHoleList G (f ++ (b₀ :: R₂.reverse)) := by
      refine PaperLib.PerfectGraph.ProofLemmas.PathGlue.glue_hole hfpath hq₂ hfq₂disj hcrossfq₂ ?_
      simp only [List.length_cons, List.length_reverse]
      have := PaperLib.PerfectGraph.ProofLemmas.PathBasics.path_length_pos hr₂.1.1
      omega
    have heven₂ := hG.1 _ hhole₂
    have hfodd : Odd f.length := by
      rw [Nat.even_iff] at heven₂
      rw [Nat.odd_iff] at hoddR₂ ⊢
      simp only [holeLength, List.length_append, List.length_cons, List.length_reverse,
        pathLength] at heven₂ hoddR₂
      omega
    by_cases ha₁tail : ∃ w ∈ f, w ≠ f₁ ∧ G.Adj a₁ w
    · -- The tail would violate 12.2.
      let FT : Set V := {w : V | w ∈ f ∧ w ≠ f₁}
      have htailEq : FT = {w : V | w ∈ f.tail} := by
        ext w
        simp only [FT, Set.mem_ofPred_eq]
        have hpos : 0 < f.length := by omega
        have hfhead : f.head? = some f₁ := hfpath.2.1
        rcases f with _ | ⟨c, t⟩
        · exact (hfpath.1.1 rfl).elim
        have hc : c = f₁ := by simpa using hfhead
        subst c
        have hnot : f₁ ∉ t := (List.nodup_cons.mp hfpath.1.2.1).1
        simp only [List.mem_cons, List.tail_cons]
        constructor
        · rintro ⟨rfl | hw, hne⟩
          · exact (hne rfl).elim
          · exact hw
        · intro hw
          exact ⟨Or.inr hw, fun e => hnot (e ▸ hw)⟩
      have hFTstair : FT ⊆ (staircaseVertices A C B R₀)ᶜ := by
        rintro w ⟨hwf, -⟩ (hwR | hwS)
        · exact hdisj w hwf hwR
        · exact hFout (by rw [hFeq]; exact hwf) hwS
      have hFTconn : ConnectedSet G FT := by
        rw [htailEq]
        exact InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
          (by simpa only [List.drop_one] using
            (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathList_drop hfpath.1
              (show 1 < f.length by omega)))
      have ha₁att : a₁ ∈ attachments G FT (staircaseVertices A C B R₀) := by
        obtain ⟨w, hwf, hwne, haw⟩ := ha₁tail
        exact ⟨Or.inr (Or.inl (Or.inl hr₁.2.1)), w, ⟨hwf, hwne⟩, haw⟩
      have hb₀att' : b₀ ∈ attachments G FT (staircaseVertices A C B R₀) := by
        exact ⟨Or.inl hb₀R₀, fk, ⟨hfkmem, hf₁fk.symm⟩, hb₀fk⟩
      have hFTnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
          (attachments G FT (staircaseVertices A C B R₀)) := by
        rintro (h | h | h | h)
        · exact hban.2.1 b₀ hb₀R₀ (h hb₀att')
        · exact hban.2.1 a₁ (h ha₁att) (Or.inl (Or.inl hr₁.2.1))
        · rcases h hb₀att' with hbA | hbe
          · exact hban.2.2.2.1.1 (Or.inl (Or.inl hbA))
          · exact ha₀b₀ hbe.symm
        · rcases h ha₁att with haB | hae
          · exact (Set.disjoint_left.mp hAB hr₁.2.1) haB
          · exact hban.2.2.2.1.1 (by rw [← hae]; exact Or.inl (Or.inl hr₁.2.1))
      rcases PaperLib.PerfectGraph.Statements.S12.SPGT.thm_12_2 G hG hK4 hprism hbreaker
          A C B a₀ b₀ R₀ hK FT hFTstair hFTconn hFTnonlocal with
        ⟨w, hw, hwmaj⟩ | ⟨p, q, Q, hQsub, hQban, -⟩ |
          ⟨p, q, Q, hQsub, hQpath, hcase⟩
      · exact hnomajor w (by rw [hFeq]; exact hw.1) hwmaj
      · have hqT := hQsub q (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem
            hQban.1).2
        exact hnors q hqT.1 hQban.2.2.2.1
      · have hpT := hQsub p (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem
            hQpath).1
        rcases hcase with ⟨hleft, -, -⟩ | ⟨hright, -, -⟩
        · exact hpT.2 (hf₁uniq p hpT.1 hleft)
        · exact hnors p hpT.1 hright
    · -- Otherwise `f₁-⋯-f_k-b₁-R₁-a₁-f₁` is an odd hole.
      push Not at ha₁tail
      have hfR₁disj : ∀ x ∈ f, x ∉ R₁.reverse := by
        intro x hx hxR
        exact hFout (by rw [hFeq]; exact hx) (hR₁S x (List.mem_reverse.mp hxR))
      have hcrossfR₁ : ∀ x ∈ f, ∀ y ∈ R₁.reverse,
          (G.Adj x y ↔ (x = fk ∧ y = b₁) ∨ (x = f₁ ∧ y = a₁)) := by
        intro x hx y hy
        have hyR := List.mem_reverse.mp hy
        constructor
        · intro hxy
          by_cases hxf : x = f₁
          · subst x
            refine Or.inr ⟨rfl, ?_⟩
            rcases hR₁S y hyR with (hyA | hyB) | hyC
            · exact hr₁.2.2.2.1 y hyR hyA
            · exact (hf₁left.2.2 y (Or.inl hyB) hxy).elim
            · exact (hf₁left.2.2 y (Or.inr hyC) hxy).elim
          · have hxfk := hattuniq x hx ⟨y, claim3_rung_mem_BC_of_ne_left hr₁ hyR
                (fun e => ha₁tail x hx hxf (e ▸ hxy).symm), hxy⟩
            subst x
            exact Or.inl ⟨rfl, hfkR₁only y hyR hxy⟩
        · rintro (hl | hr)
          · rw [hl.1, hl.2]
            exact hfk_b₁
          · rw [hr.1, hr.2]
            exact hf₁left.2.1 a₁ hr₁.2.1
      have hhole₁ : IsHoleList G (f ++ R₁.reverse) := by
        refine PaperLib.PerfectGraph.ProofLemmas.PathGlue.glue_hole hfpath
          (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_reverse hr₁.1)
          hfR₁disj hcrossfR₁ ?_
        simp only [List.length_reverse]
        have hRlen : 2 ≤ R₁.length := by
          simpa using
            (PaperLib.PerfectGraph.ProofLemmas.HyperprismFromPrism.formPrism_two_le_length
              (R := ![R₁, R₂, R₀]) hform 0)
        omega
      have hev := hG.1 _ hhole₁
      rw [Nat.even_iff] at hev
      rw [Nat.odd_iff] at hfodd hoddR₁
      simp only [holeLength, List.length_append, List.length_reverse, pathLength] at hev hoddR₁
      omega
  · -- The first case of (4), where `b₀` has no neighbour in `F`.
    have hb₀none : ∀ w ∈ f, ¬ G.Adj b₀ w := by
      intro w hw hadj
      by_cases hwfk : w = fk
      · exact hb₀fk (hwfk ▸ hadj)
      · exact hcon w hw hwfk hadj
    let KP : Set V :=
      {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}
    have hfKP : {w : V | w ∈ f} ⊆ KPᶜ := by
      intro w hw
      change w ∉ ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀})
      rintro ((h | h) | h)
      · exact hFout (by rw [hFeq]; exact hw) (hR₁S w h)
      · exact hFout (by rw [hFeq]; exact hw) (hR₂S w h)
      · exact hdisj w hw h
    obtain ⟨x₁, hx₁R₁, hx₁ne, hfkx₁⟩ := hfk₁
    have hx₁att : x₁ ∈ attachments G {w : V | w ∈ f} KP :=
      ⟨Or.inl (Or.inl hx₁R₁), fk, hfkmem, hfkx₁.symm⟩
    have ha₂att : a₂ ∈ attachments G {w : V | w ∈ f} KP := by
      refine ⟨Or.inl (Or.inr ha₂R₂), f₁, hf₁mem, ?_⟩
      exact ((hclaim3 f₁ hf₁mem a₂ ha₂R₂).mpr ⟨rfl, rfl⟩).symm
    have hnotlocal : ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀
        (attachments G {w : V | w ∈ f} KP) := by
      rintro (h | h | h | h | h)
      · exact hR₁R₂ a₂ (h ha₂att) ha₂R₂
      · exact hR₁R₂ x₁ hx₁R₁ (h hx₁att)
      · exact hban.2.1 x₁ (h hx₁att) (hR₁S x₁ hx₁R₁)
      · have hx := h hx₁att
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with e | e | e
        · exact hx₁ne e
        · exact hR₁R₂ x₁ hx₁R₁ (e ▸ ha₂R₂)
        · exact hban.2.1 a₀ ha₀R₀ (e ▸ hR₁S x₁ hx₁R₁)
      · have ha := h ha₂att
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha
        rcases ha with e | e | e
        · exact (Set.disjoint_left.mp hAB hr₂.2.1) (e ▸ hr₁.2.2.1)
        · exact (Set.disjoint_left.mp hAB hr₂.2.1) (e ▸ hr₂.2.2.1)
        · exact hban.2.1 b₀ hb₀R₀ (e ▸ Or.inl (Or.inl hr₂.2.1))
    have hsomeR₀ : ∃ z ∈ attachments G {w : V | w ∈ f} KP, z ∈ R₀ := by
      by_contra hn
      push Not at hn
      have hFlistconn : ConnectedSet G {w : V | w ∈ f} := by
        rw [← hFeq]
        exact hFconn
      have hres := PaperLib.PerfectGraph.Statements.S10.SPGT.thm_10_4 G hG hK4'
        ![a₁, a₂, a₀] ![b₁, b₂, b₀] ![R₁, R₂, R₀]
        KP {w : V | w ∈ f} hform rfl hfKP hFlistconn
        (by intro hev; exact (hprism ⟨_, _, _, _, _, hev⟩).elim)
        hnotlocal (by intro z hz hzR₀; exact hn z hz (by simpa using hzR₀))
      have hb₂att : b₂ ∈ attachments G {w : V | w ∈ f} KP := by
        rw [hres.2]
        simp
      obtain ⟨-, w, hwf, hb₂w⟩ := hb₂att
      have hc := (hclaim3 w hwf b₂ hb₂R₂).mp hb₂w.symm
      exact (Set.disjoint_left.mp hAB hr₂.2.1) (hc.2 ▸ hr₂.2.2.1)
    obtain ⟨z, hzatt, hzR₀⟩ := hsomeR₀
    obtain ⟨-, w, hwf, hzw⟩ := hzatt
    have hzb₀ : z ≠ b₀ := by
      intro e
      exact hb₀none w hwf (e ▸ hzw)
    have hwf₁ : w = f₁ := by
      by_contra hwne
      exact hanti w ⟨hwf, hwne⟩ z ⟨hzR₀, hzb₀⟩ hzw.symm
    have hf₁z : G.Adj f₁ z := hwf₁ ▸ hzw.symm
    obtain ⟨k₀, hk₀, hk₀z⟩ := List.mem_iff_getElem.mp hzR₀
    have hk₀adj : G.Adj f₁ (R₀[k₀]'hk₀) := hk₀z ▸ hf₁z
    obtain ⟨i, hi, hiadj, himax⟩ := exists_max_adj_on_list f₁ R₀ k₀ hk₀ hk₀adj
    have hilast : i < R₀.length - 1 := by
      by_contra hc
      have hie : i = R₀.length - 1 := by omega
      have hib : R₀[i]'hi = b₀ := by
        rw [getElem_eq_of_index_eq R₀ hi (show R₀.length - 1 < R₀.length by omega) hie]
        exact PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_last_of_getLast? hban.1.2.2
            (by omega)
      exact hb₀none f₁ hf₁mem (hib ▸ hiadj).symm
    by_cases hi₀ : i = 0
    · -- If the only `R₀`-neighbour found is its left end, 12.2 applied to all of
      -- `F` supplies a later `R₀`-attachment.  Both possible locations for that
      -- attachment contradict either the maximal choice above or the assumption on `b₀`.
      subst i
      have hzero : R₀[0]'hi = a₀ :=
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hban.1.2.1 hi
      have hf₁a₀ : G.Adj f₁ a₀ := by
        rwa [hzero] at hiadj
      have hFstair : F ⊆ (staircaseVertices A C B R₀)ᶜ := by
        intro w hw
        change w ∉ ({z : V | z ∈ R₀} ∪ (A ∪ B ∪ C))
        rintro (hwR | hwS)
        · have hwf := hw
          rw [hFeq] at hwf
          exact hdisj w hwf hwR
        · exact hFout hw hwS
      have ha₀attK : a₀ ∈ attachments G F (staircaseVertices A C B R₀) :=
        ⟨Or.inl ha₀R₀, f₁, by rw [hFeq]; exact hf₁mem, hf₁a₀.symm⟩
      have hx₁attK : x₁ ∈ attachments G F (staircaseVertices A C B R₀) := by
        refine ⟨Or.inr (hR₁S x₁ hx₁R₁), fk, ?_, hfkx₁.symm⟩
        rw [hFeq]
        exact hfkmem
      have hFnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
          (attachments G F (staircaseVertices A C B R₀)) := by
        rintro (h | h | h | h)
        · exact hban.2.2.1.1 (h ha₀attK)
        · exact hban.2.1 x₁ (h hx₁attK) (hR₁S x₁ hx₁R₁)
        · rcases h hx₁attK with hxA | hxa₀
          · rcases claim3_rung_mem_BC_of_ne_left hr₁ hx₁R₁ hx₁ne with hxB | hxC
            · exact (Set.disjoint_left.mp hAB hxA) hxB
            · exact (Set.disjoint_left.mp hAC hxA) hxC
          · exact hban.2.2.1.1 (by rw [← hxa₀]; exact hR₁S x₁ hx₁R₁)
        · rcases h ha₀attK with haB | hab
          · exact hban.2.2.1.1 (Or.inl (Or.inr haB))
          · exact ha₀b₀ hab
      rcases PaperLib.PerfectGraph.Statements.S12.SPGT.thm_12_2 G hG hK4 hprism hbreaker
          A C B a₀ b₀ R₀ hK F hFstair hFconn hFnonlocal with
        ⟨w, hwF, hwmaj⟩ | ⟨p, q, Q, hQsub, hQban, -⟩ |
          ⟨p, q, Q, hQsub, hQpath, hcase⟩
      · exact hnomajor w hwF hwmaj
      · have hqF := hQsub q
            (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem hQban.1).2
        have hqf := hqF
        rw [hFeq] at hqf
        exact hnors q hqf hQban.2.2.2.1
      · rcases hcase with ⟨-, ⟨x, hxR₀, hxneA, hqx⟩, -⟩ |
          ⟨hright, -, -⟩
        · have hqF := hQsub q
              (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem hQpath).2
          have hqf : q ∈ f := by
            rw [hFeq] at hqF
            exact hqF
          by_cases hxb : x = b₀
          · exact hb₀none q hqf (hxb ▸ hqx.symm)
          · by_cases hq : q = f₁
            · obtain ⟨r, hr, hrx⟩ := List.mem_iff_getElem.mp hxR₀
              have hrpos : 0 < r := by
                rcases Nat.eq_zero_or_pos r with rfl | hrpos
                · exact (hxneA (by rw [← hrx]; exact hzero)).elim
                · exact hrpos
              exact himax r hr hrpos (hrx ▸ (hq ▸ hqx))
            · exact hanti q ⟨hqf, hq⟩ x ⟨hxR₀, hxb⟩ hqx
        · have hpF := hQsub p
              (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem hQpath).1
          rw [hFeq] at hpF
          exact hnors p hpF hright
    · have hi1 : 1 ≤ i := by omega
      -- Choose the neighbour of `f_k` on `R₁` closest to `b₁`.
      obtain ⟨j₀, hj₀, hj₀x⟩ := List.mem_iff_getElem.mp hx₁R₁
      have hj₀1 : 1 ≤ j₀ := by
        rcases Nat.eq_zero_or_pos j₀ with rfl | h
        · have hx₁a : x₁ = a₁ := by
            rw [← hj₀x]
            exact PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hr₁.1.2.1
                (by omega)
          exact (hx₁ne hx₁a).elim
        · exact h
      have hj₀adj : G.Adj fk (R₁[j₀]'hj₀) := hj₀x ▸ hfkx₁
      obtain ⟨j, hj, hjadj, hjmax⟩ := exists_max_adj_on_list fk R₁ j₀ hj₀ hj₀adj
      have hj1 : 1 ≤ j := by
        have hle : j₀ ≤ j := by
          by_contra hc
          exact hjmax j₀ hj₀ (by omega) hj₀adj
        omega
      let P₀ : List V := R₀.drop i
      let T : List V := f.drop 1
      let U : List V := R₁.drop j
      let P₁ : List V := T ++ U
      have hP₀ : IsPathFrom G P₀ (R₀[i]'hi) b₀ := isPathFrom_drop_to_last hban.1 i hi
      have hT : IsPathFrom G T (f[1]'(by omega)) fk := isPathFrom_drop_to_last hfpath 1 (by omega)
      have hU : IsPathFrom G U (R₁[j]'hj) b₁ := isPathFrom_drop_to_last hr₁.1 j hj
      have hTmem : ∀ x ∈ T, x ∈ f ∧ x ≠ f₁ := by
        intro x hx
        obtain ⟨r, hr, hr1, hrx⟩ := (mem_drop_with_index f 1).mp hx
        refine ⟨by rw [← hrx]; exact List.getElem_mem hr, ?_⟩
        intro e
        have h0 : f[0]'(by omega) = f₁ :=
          PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hfpath.2.1 (by omega)
        have : r = 0 := hfpath.1.2.1.getElem_inj_iff.mp (by rw [hrx, e, h0])
        omega
      have hUneA : ∀ y ∈ U, y ≠ a₁ := by
        intro y hy e
        obtain ⟨r, hr, hjr, hry⟩ := (mem_drop_with_index R₁ j).mp hy
        have h0 : R₁[0]'(by omega) = a₁ :=
          PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hr₁.1.2.1 (by omega)
        have : r = 0 := hr₁.1.1.2.1.getElem_inj_iff.mp (by rw [hry, e, h0])
        omega
      have hTUdisj : ∀ x ∈ T, x ∉ U := by
        intro x hx hxU
        exact hFout (by rw [hFeq]; exact (hTmem x hx).1)
          (hR₁S x (List.mem_of_mem_drop hxU))
      have hTUcross : ∀ x ∈ T, ∀ y ∈ U,
          (G.Adj x y ↔ (x = fk ∧ y = R₁[j]'hj)) := by
        intro x hx y hy
        have hxdata := hTmem x hx
        have hyR := List.mem_of_mem_drop hy
        constructor
        · intro hxy
          have hyBC := claim3_rung_mem_BC_of_ne_left hr₁ hyR (hUneA y hy)
          have hxfk := hattuniq x hxdata.1 ⟨y, hyBC, hxy⟩
          obtain ⟨r, hr, hjr, hry⟩ := (mem_drop_with_index R₁ j).mp hy
          have hrj : r = j := by
            by_contra hc
            exact hjmax r hr (by omega) (hry ▸ (hxfk ▸ hxy))
          exact ⟨hxfk, by rw [← hry]; exact getElem_eq_of_index_eq R₁ hr hj hrj⟩
        · rintro ⟨rfl, rfl⟩
          exact hjadj
      have hP₁ : IsPathFrom G P₁ (f[1]'(by omega)) b₁ := by
        exact PaperLib.PerfectGraph.ProofLemmas.PathGlue.glue_path hT hU hTUdisj hTUcross
      -- The three paths link `f₁` onto the right triangle.
      have hlink : PaperLib.PerfectGraph.Types.RousselRubio.SPGT.VertexCanBeLinkedOntoTriangle
          G f₁ b₀ b₁ b₂ := by
        have hP₀mem : ∀ x ∈ P₀, x ∈ R₀ := by
          intro x hx
          exact List.mem_of_mem_drop hx
        have hP₀neA : ∀ x ∈ P₀, x ≠ a₀ := by
          intro x hx e
          obtain ⟨r, hr, hir, hrx⟩ := (mem_drop_with_index R₀ i).mp hx
          have h0 : R₀[0]'(by omega) = a₀ :=
            PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hban.1.2.1 (by omega)
          have hre : r = 0 := hban.1.1.2.1.getElem_inj_iff.mp (by rw [hrx, e, h0])
          omega
        have hUmem : ∀ y ∈ U, y ∈ R₁ := by
          intro y hy
          exact List.mem_of_mem_drop hy
        refine ⟨P₀, P₁, R₂, ⟨hP₀.1, hP₁.1, hr₂.1.1⟩, ⟨?_, ?_, ?_⟩,
          ⟨Or.inr hP₀.2.2, Or.inr hP₁.2.2, Or.inr hr₂.1.2.2⟩,
          ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        · intro x hx hxP₁
          rcases List.mem_append.mp hxP₁ with hxT | hxU
          · exact hdisj x (hTmem x hxT).1 (hP₀mem x hx)
          · exact hban.2.1 x (hP₀mem x hx) (hR₁S x (hUmem x hxU))
        · intro x hx hxR₂
          exact hban.2.1 x (hP₀mem x hx) (hR₂S x hxR₂)
        · intro x hx hxR₂
          rcases List.mem_append.mp hx with hxT | hxU
          · exact hFout (by rw [hFeq]; exact (hTmem x hxT).1) (hR₂S x hxR₂)
          · exact hR₁R₂ x (hUmem x hxU) hxR₂
        · intro x hx y hy
          constructor
          · intro hxy
            rcases List.mem_append.mp hy with hyT | hyU
            · by_cases hxb : x = b₀
              · subst x
                exact (hb₀none y (hTmem y hyT).1 hxy).elim
              · exact (hanti y (hTmem y hyT) x ⟨hP₀mem x hx, hxb⟩ hxy.symm).elim
            · rcases (claim3_banister_rung_edges hban hr₁ x (hP₀mem x hx)
                  y (hUmem y hyU)).mp hxy with hleft | hright
              · exact (hP₀neA x hx hleft.1).elim
              · exact ⟨hright.1, hright.2⟩
          · intro h
            exact h.1 ▸ h.2 ▸
              (claim3_banister_rung_edges hban hr₁ b₀ hb₀R₀ b₁ hb₁R₁).mpr
                (Or.inr ⟨rfl, rfl⟩)
        · intro x hx y hy
          constructor
          · intro hxy
            rcases (claim3_banister_rung_edges hban hr₂ x (hP₀mem x hx) y hy).mp hxy with
              hleft | hright
            · exact (hP₀neA x hx hleft.1).elim
            · exact ⟨hright.1, hright.2⟩
          · intro h
            exact h.1 ▸ h.2 ▸
              (claim3_banister_rung_edges hban hr₂ b₀ hb₀R₀ b₂ hb₂R₂).mpr
                (Or.inr ⟨rfl, rfl⟩)
        · intro x hx y hy
          constructor
          · intro hxy
            rcases List.mem_append.mp hx with hxT | hxU
            · have hc := (hclaim3 x (hTmem x hxT).1 y hy).mp hxy
              exact ((hTmem x hxT).2 hc.1).elim
            · rcases (hcross₁₂ x (hUmem x hxU) y hy).mp hxy with hleft | hright
              · exact (hUneA x hxU hleft.1).elim
              · exact ⟨hright.1, hright.2⟩
          · intro h
            exact h.1 ▸ h.2 ▸
              (hcross₁₂ b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩)
        · exact ⟨R₀[i]'hi, List.mem_of_mem_head? hP₀.2.1, hiadj⟩
        · refine ⟨f[1]'(by omega), List.mem_of_mem_head? hP₁.2.1, ?_⟩
          have hadj := PaperLib.PerfectGraph.ProofLemmas.PathBasics.path_adj_succ hfpath.1
            (i := 0) (by omega)
          have h0 : f[0]'(by omega) = f₁ :=
            PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hfpath.2.1 (by omega)
          rwa [h0] at hadj
        · exact ⟨a₂, ha₂R₂,
            (hclaim3 f₁ hf₁mem a₂ ha₂R₂).mpr ⟨rfl, rfl⟩⟩
      rcases PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_4 G hG f₁ b₀ b₁ b₂ hlink with
        ⟨hb₀f, -⟩ | ⟨hb₀f, -⟩ | ⟨hb₁f, hb₂f⟩
      · exact hb₀none f₁ hf₁mem hb₀f.symm
      · exact hb₀none f₁ hf₁mem hb₀f.symm
      · exact hf₁left.2.2 b₁ (Or.inl hr₁.2.2.1) hb₁f

/-- **12.3, final paragraph**: *"Choose `i` with `1 ≤ i < k` minimum such that `b₀` is adjacent
to `f_i`, and let `R₀'` be the path `f₁`-…-`f_i`-`b₀`. …  But then by (2), `a₁` can be linked
onto the triangle `{b₀, b₁, f_k}`, via `a₁`-`a₀`-`R₀`-`b₀`, `a₁`-`R₁`-`b₁`, `a₁`-`f₂`-…-`f_k`,
contrary to 2.4."*  So the situation left open after (1)–(4) is contradictory. -/
theorem endgame [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : Setup G A C B a₀ R₀ b₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w)
    (_hnotB : ¬ SPGT.VertexComplete G fk B)
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : SPGT.Anticomplete G {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀})
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x) (_hfkb₂ : ¬ G.Adj fk b₂)
    (hclaim3 : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂)))
    (hclaim4 : ∃ w ∈ f, w ≠ fk ∧ G.Adj b₀ w) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hFout, hFconn, -, -⟩, -, hFeq, hfpath, hflen, hf₁left, hf₁uniq,
    -, hattuniq, hnomajor⟩ := hS
  obtain ⟨hstrip, hban, -⟩ := hK.1
  obtain ⟨⟨hAB, hAC, -⟩, -, -, -, -⟩ := hstrip
  obtain ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩ := hstep
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hfpath.2.1
  have hfkmem : fk ∈ f := List.mem_of_mem_getLast? hfpath.2.2
  have hf₁fk : f₁ ≠ fk := by
    intro e
    obtain ⟨x, hx, hxne, hfkx⟩ := hfk₁
    exact hf₁left.2.2 x
      (claim3_rung_mem_BC_of_ne_left hr₁ hx hxne) (e ▸ hfkx)
  have ha₀b₀_endgame : a₀ ≠ b₀ := by
    intro e
    have hadj := hban.2.2.1.2.1 a₁ hr₁.2.1
    rw [e] at hadj
    exact hban.2.2.2.1.2.2 a₁ (Or.inl hr₁.2.1) hadj
  have ha₀R₀ : a₀ ∈ R₀ := List.mem_of_mem_head? hban.1.2.1
  have hb₀R₀ : b₀ ∈ R₀ := List.mem_of_mem_getLast? hban.1.2.2
  have ha₁R₁ : a₁ ∈ R₁ := List.mem_of_mem_head? hr₁.1.2.1
  have hb₁R₁ : b₁ ∈ R₁ := List.mem_of_mem_getLast? hr₁.1.2.2
  have ha₂R₂ : a₂ ∈ R₂ := List.mem_of_mem_head? hr₂.1.2.1
  have hb₂R₂ : b₂ ∈ R₂ := List.mem_of_mem_getLast? hr₂.1.2.2
  have hR₁S := claim3_rung_mem_ABC hr₁
  have hR₂S := claim3_rung_mem_ABC hr₂
  obtain ⟨w₀, hw₀f, hw₀ne, hb₀w₀⟩ := hclaim4
  obtain ⟨k₀, hk₀, hk₀w⟩ := List.mem_iff_getElem.mp hw₀f
  have hlast : f[f.length - 1]'(by omega) = fk :=
    PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_last_of_getLast? hfpath.2.2 (by omega)
  have hk₀last : k₀ < f.length - 1 := by
    by_contra hc
    have he : k₀ = f.length - 1 := by omega
    apply hw₀ne
    rw [← hk₀w, getElem_eq_of_index_eq f hk₀ (by omega) he, hlast]
  have hk₀adj : G.Adj b₀ (f[k₀]'hk₀) := hk₀w ▸ hb₀w₀
  obtain ⟨i, hi, hbi, himin⟩ := exists_min_adj_on_list b₀ f k₀ hk₀ hk₀adj
  have hilast : i < f.length - 1 := by
    by_contra hc
    have hklt : k₀ < i := by omega
    exact himin k₀ hk₀ hklt hk₀adj
  have hfi_ne_fk : f[i]'hi ≠ fk := by
    intro he
    have hj : i = f.length - 1 := hfpath.1.2.1.getElem_inj_iff.mp (he.trans hlast.symm)
    omega
  have hfi_ne_f₁_of_pos (hipos : 0 < i) : f[i]'hi ≠ f₁ := by
    intro he
    have hzero : f[0]'(by omega) = f₁ :=
      PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hfpath.2.1 (by omega)
    have : i = 0 := hfpath.1.2.1.getElem_inj_iff.mp (he.trans hzero.symm)
    omega
  have htailAntiA_of_pos (hipos : 0 < i) :
      ∀ x ∈ f, x ≠ f₁ → ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hxf hxf₁ y hyA hxy
    let FT : Set V := {z : V | z ∈ f ∧ z ≠ f₁}
    have hFTtail : FT = {z : V | z ∈ f.tail} := by
      ext z
      simp only [FT, Set.mem_ofPred_eq]
      rcases f with _ | ⟨c, t⟩
      · exact (hfpath.1.1 rfl).elim
      have hc : c = f₁ := by simpa using hfpath.2.1
      subst c
      have hnmem : f₁ ∉ t := (List.nodup_cons.mp hfpath.1.2.1).1
      simp only [List.tail_cons, List.mem_cons]
      constructor
      · rintro ⟨rfl | hz, hne⟩
        · exact (hne rfl).elim
        · exact hz
      · intro hz
        exact ⟨Or.inr hz, fun e => hnmem (e ▸ hz)⟩
    have hFTout : FT ⊆ (staircaseVertices A C B R₀)ᶜ := by
      rintro z ⟨hzf, -⟩ (hzR | hzS)
      · exact hdisj z hzf hzR
      · exact hFout (by rw [hFeq]; exact hzf) hzS
    have hFTconn : ConnectedSet G FT := by
      rw [hFTtail]
      exact InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
        (by simpa only [List.drop_one] using
          (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathList_drop hfpath.1 (k := 1)
              (by omega)))
    have hyatt : y ∈ attachments G FT (staircaseVertices A C B R₀) :=
      ⟨Or.inr (Or.inl (Or.inl hyA)), x, ⟨hxf, hxf₁⟩, hxy.symm⟩
    have hbatt : b₀ ∈ attachments G FT (staircaseVertices A C B R₀) :=
      ⟨Or.inl hb₀R₀, f[i]'hi, ⟨List.getElem_mem hi, hfi_ne_f₁_of_pos hipos⟩, hbi⟩
    have hFTnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
        (attachments G FT (staircaseVertices A C B R₀)) := by
      rintro (h | h | h | h)
      · exact hban.2.2.2.1.1 (h hbatt)
      · exact hban.2.1 y (h hyatt) (Or.inl (Or.inl hyA))
      · rcases h hbatt with hbA | hba
        · exact hban.2.2.2.1.1 (Or.inl (Or.inl hbA))
        · exact ha₀b₀_endgame hba.symm
      · rcases h hyatt with hyB | hyb
        · exact (Set.disjoint_left.mp hAB hyA) hyB
        · exact hban.2.2.2.1.1 (by rw [← hyb]; exact Or.inl (Or.inl hyA))
    rcases PaperLib.PerfectGraph.Statements.S12.SPGT.thm_12_2 G hG hK4 hprism hbreaker
        A C B a₀ b₀ R₀ hK FT hFTout hFTconn hFTnonlocal with
      ⟨z, hz, hzmaj⟩ | ⟨p, q, Q, hQsub, hQban, -⟩ |
        ⟨p, q, Q, hQsub, hQpath, hcase⟩
    · exact hnomajor z (by rw [hFeq]; exact hz.1) hzmaj
    · have hq := hQsub q (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem
          hQban.1).2
      exact hnors q hq.1 hQban.2.2.2.1
    · rcases hcase with ⟨hleft, -, -⟩ | ⟨hright, -, -⟩
      · have hp := hQsub p (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem
            hQpath).1
        exact hp.2 (hf₁uniq p hp.1 hleft)
      · have hp := hQsub p (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_mem
            hQpath).1
        exact hnors p hp.1 hright
  let L : List V := f.take (i + 1)
  let R₀' : List V := L ++ [b₀]
  have hLpath : IsPathFrom G L f₁ (f[i]'hi) := by
    exact isPathFrom_take_to_index hfpath i hi
  have hLmem : ∀ x ∈ L, x ∈ f := by
    intro x hx
    exact List.mem_of_mem_take hx
  have hLnefk : ∀ x ∈ L, x ≠ fk := by
    intro x hx e
    obtain ⟨j, hjmin, hjx⟩ := List.mem_take_iff_getElem.mp hx
    have hj : j < f.length := by omega
    have hjle : j ≤ i := by omega
    have hji : j = f.length - 1 := hfpath.1.2.1.getElem_inj_iff.mp (by
      rw [hjx, e, hlast])
    omega
  have hb₀notL : b₀ ∉ L := by
    intro hbL
    exact hdisj b₀ (hLmem b₀ hbL) hb₀R₀
  have hb₀onlyLastL : ∀ x ∈ L, x ≠ f[i]'hi → ¬ G.Adj b₀ x := by
    intro x hx hxlast hbx
    obtain ⟨j, hjmin, hjx⟩ := List.mem_take_iff_getElem.mp hx
    have hj : j < f.length := by omega
    have hjle : j ≤ i := by omega
    have hji : j ≠ i := by
      intro e
      exact hxlast (by rw [← hjx]; exact getElem_eq_of_index_eq f hj hi e)
    exact himin j hj (by omega) (hjx ▸ hbx)
  have hR₀'path : IsPathFrom G R₀' f₁ b₀ := by
    exact PaperLib.PerfectGraph.ProofLemmas.PathAttach.isPathFrom_concat hLpath hbi hb₀notL
        hb₀onlyLastL
  have hprefixAntiA : ∀ x ∈ L, x ≠ f₁ → ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx hxf₁ y hyA
    by_cases hi0 : i = 0
    · obtain ⟨j, hjmin, hjx⟩ := List.mem_take_iff_getElem.mp hx
      have hj : j = 0 := by omega
      have hzero : f[0]'(by omega) = f₁ :=
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hfpath.2.1 (by omega)
      exact (hxf₁ (by
        rw [← hjx]
        exact (getElem_eq_of_index_eq f (by omega) (by omega) hj).trans hzero)).elim
    · exact htailAntiA_of_pos (by omega) x (hLmem x hx) hxf₁ y hyA
  have hprefixAntiBC : ∀ x ∈ L, x ≠ f₁ → ∀ y ∈ B ∪ C, ¬ G.Adj x y := by
    intro x hx hxf₁ y hyBC hxy
    exact hLnefk x hx (hattuniq x (hLmem x hx) ⟨y, hyBC, hxy⟩)
  have hR₀'out : ∀ x ∈ R₀', x ∉ A ∪ B ∪ C := by
    intro x hx
    rcases List.mem_append.mp hx with hxL | hxB
    · exact hFout (by rw [hFeq]; exact hLmem x hxL)
    · have ex : x = b₀ := by simpa using hxB
      exact ex ▸ hban.2.2.2.1.1
  have hR₀'int : SPGT.Anticomplete G {x : V | x ∈ SPGT.interior R₀'} (A ∪ B ∪ C) := by
    intro x hx y hy
    have hxdata := (PaperLib.PerfectGraph.ProofLemmas.PathBasics.mem_interior_iff_of_pathFrom
        hR₀'path).mp hx
    rcases List.mem_append.mp hxdata.1 with hxL | hxB
    · rcases hy with (hyA | hyB) | hyC
      · exact hprefixAntiA x hxL hxdata.2.1 y hyA
      · exact hprefixAntiBC x hxL hxdata.2.1 y (Or.inl hyB)
      · exact hprefixAntiBC x hxL hxdata.2.1 y (Or.inr hyC)
    · have ex : x = b₀ := by simpa using hxB
      exact (hxdata.2.2 ex).elim
  have hban' : IsBanister G A C B f₁ R₀' b₀ :=
    ⟨hR₀'path, hR₀'out, hf₁left, hban.2.2.2.1, hR₀'int⟩
  have hstep' : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ :=
    ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩
  have hformBase : FormPrism G ![a₁, a₂, f₁] ![b₁, b₂, b₀] R₁ R₂ R₀' :=
    PaperLib.PerfectGraph.ProofLemmas.PrismFromBanisterAndStep.formPrism_of_banister_and_step hban'
        hstep'
  have hformMid : FormPrism G ![f₁, a₂, a₁] ![b₀, b₂, b₁] R₀' R₂ R₁ := by
    have hp := PaperLib.PerfectGraph.ProofLemmas.PrismSymmetry.formPrism_perm
      (a := ![a₁, a₂, f₁]) (b := ![b₁, b₂, b₀]) (R := ![R₁, R₂, R₀'])
      hformBase (Equiv.swap (0 : Fin 3) 2)
    have haeq : (fun j => ![a₁, a₂, f₁] ((Equiv.swap (0 : Fin 3) 2) j)) =
        ![f₁, a₂, a₁] := by funext j; fin_cases j <;> rfl
    have hbeq : (fun j => ![b₁, b₂, b₀] ((Equiv.swap (0 : Fin 3) 2) j)) =
        ![b₀, b₂, b₁] := by funext j; fin_cases j <;> rfl
    have hReq : (fun j => ![R₁, R₂, R₀'] ((Equiv.swap (0 : Fin 3) 2) j)) =
        ![R₀', R₂, R₁] := by funext j; fin_cases j <;> rfl
    rw [haeq, hbeq, hReq] at hp
    exact hp
  have hform' : FormPrism G ![f₁, a₁, a₂] ![b₀, b₁, b₂] R₀' R₁ R₂ := by
    have hp := PaperLib.PerfectGraph.ProofLemmas.PrismSymmetry.formPrism_perm
      (a := ![f₁, a₂, a₁]) (b := ![b₀, b₂, b₁]) (R := ![R₀', R₂, R₁])
      hformMid (Equiv.swap (1 : Fin 3) 2)
    have haeq : (fun j => ![f₁, a₂, a₁] ((Equiv.swap (1 : Fin 3) 2) j)) =
        ![f₁, a₁, a₂] := by funext j; fin_cases j <;> rfl
    have hbeq : (fun j => ![b₀, b₂, b₁] ((Equiv.swap (1 : Fin 3) 2) j)) =
        ![b₀, b₁, b₂] := by funext j; fin_cases j <;> rfl
    have hReq : (fun j => ![R₀', R₂, R₁] ((Equiv.swap (1 : Fin 3) 2) j)) =
        ![R₀', R₁, R₂] := by funext j; fin_cases j <;> rfl
    rw [haeq, hbeq, hReq] at hp
    exact hp
  let KP : Set V := {z : V | z ∈ R₀'} ∪ {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂}
  let FT : Set V := {z : V | z ∈ f.drop (i + 1)}
  have hiNext : i + 1 < f.length := by omega
  have hFTindex : ∀ x ∈ FT, ∃ (j : ℕ) (hj : j < f.length), i + 1 ≤ j ∧ f[j]'hj = x := by
    intro x hx
    exact (mem_drop_with_index f (i + 1)).mp hx
  have hFTmem : ∀ x ∈ FT, x ∈ f := by
    intro x hx
    exact List.mem_of_mem_drop hx
  have hFTneF₁ : ∀ x ∈ FT, x ≠ f₁ := by
    intro x hx e
    obtain ⟨j, hj, hij, hjx⟩ := hFTindex x hx
    have hzero : f[0]'(by omega) = f₁ :=
      PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hfpath.2.1 (by omega)
    have : j = 0 := hfpath.1.2.1.getElem_inj_iff.mp (by rw [hjx, e, hzero])
    omega
  have hFTconn : ConnectedSet G FT :=
    PaperLib.PerfectGraph.ProofLemmas.InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
      (PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathList_drop hfpath.1 (k := i + 1) hiNext)
  have hFTKP : FT ⊆ KPᶜ := by
    intro x hx
    change x ∉ ({z : V | z ∈ R₀'} ∪ {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂})
    rintro ((hxR₀' | hxR₁) | hxR₂)
    · rcases List.mem_append.mp hxR₀' with hxL | hxb
      · obtain ⟨j, hj, hij, hjx⟩ := hFTindex x hx
        obtain ⟨r, hrmin, hrx⟩ := List.mem_take_iff_getElem.mp hxL
        have hr : r < f.length := by omega
        have hre : j = r := hfpath.1.2.1.getElem_inj_iff.mp (hjx.trans hrx.symm)
        omega
      · have ex : x = b₀ := by simpa using hxb
        exact hdisj x (hFTmem x hx) (ex ▸ hb₀R₀)
    · exact hFout (by rw [hFeq]; exact hFTmem x hx) (hR₁S x hxR₁)
    · exact hFout (by rw [hFeq]; exact hFTmem x hx) (hR₂S x hxR₂)
  have hnoR₂ : ∀ x ∈ FT, ∀ y ∈ R₂, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hc := (hclaim3 x (hFTmem x hx) y hy).mp hxy
    exact hFTneF₁ x hx hc.1
  have hfiL : f[i]'hi ∈ L := by
    apply List.mem_take_iff_getElem.mpr
    exact ⟨i, by omega, rfl⟩
  have hfiR₀' : f[i]'hi ∈ R₀' := by
    exact List.mem_append_left _ hfiL
  have hnextFT : f[i + 1]'hiNext ∈ FT := by
    exact (mem_drop_with_index f (i + 1)).mpr ⟨i + 1, hiNext, le_rfl, rfl⟩
  have hadjNext : G.Adj (f[i]'hi) (f[i + 1]'hiNext) :=
    PaperLib.PerfectGraph.ProofLemmas.PathBasics.path_adj_succ hfpath.1 hiNext
  have hfiAtt : f[i]'hi ∈ attachments G FT KP := by
    refine ⟨?_, f[i + 1]'hiNext, hnextFT, hadjNext⟩
    exact Or.inl (Or.inl hfiR₀')
  obtain ⟨x₁, hx₁R₁, hx₁ne, hfkx₁⟩ := hfk₁
  have hfkFT : fk ∈ FT := by
    apply (mem_drop_with_index f (i + 1)).mpr
    exact ⟨f.length - 1, by omega, by omega, hlast⟩
  have hx₁Att : x₁ ∈ attachments G FT KP :=
    ⟨Or.inl (Or.inr hx₁R₁), fk, hfkFT, hfkx₁.symm⟩
  have hnonlocal : ¬ LocalForPrism ![f₁, a₁, a₂] ![b₀, b₁, b₂]
      R₀' R₁ R₂ (attachments G FT KP) := by
    rintro (h | h | h | h | h)
    · exact hR₀'out x₁ (h hx₁Att) (hR₁S x₁ hx₁R₁)
    · exact hR₀'out (f[i]'hi) hfiR₀' (hR₁S (f[i]'hi) (h hfiAtt))
    · exact hR₁R₂ x₁ hx₁R₁ (h hx₁Att)
    · have hx := h hx₁Att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with e | e | e
      · exact hf₁left.1 (e ▸ hR₁S x₁ hx₁R₁)
      · exact hx₁ne e
      · exact hR₁R₂ x₁ hx₁R₁ (e ▸ ha₂R₂)
    · have hx := h hfiAtt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with e | e | e
      · exact hdisj (f[i]'hi) (List.getElem_mem hi) (e ▸ hb₀R₀)
      · exact hFout (by rw [hFeq]; exact List.getElem_mem hi) (e ▸ hR₁S b₁ hb₁R₁)
      · exact hFout (by rw [hFeq]; exact List.getElem_mem hi) (e ▸ hR₂S b₂ hb₂R₂)
  have hnoAttR₂ : ∀ y ∈ attachments G FT KP, y ∉ R₂ := by
    rintro y ⟨-, x, hx, hyx⟩ hyR₂
    exact hnoR₂ x hx y hyR₂ hyx.symm
  have hPrismMajor : ∀ x ∈ FT,
      ¬ MajorForPrism G ![f₁, a₁, a₂] ![b₀, b₁, b₂] x := by
    exact PaperLib.PerfectGraph.ProofLemmas.Thm104NoMajor.thm104_no_major G hG
      ![f₁, a₁, a₂] ![b₀, b₁, b₂] ![R₀', R₁, R₂] KP FT
      hform' rfl hFTKP
      (by intro hev; exact (hprism ⟨_, _, _, _, _, hev⟩).elim) hnoAttR₂
  obtain ⟨Q, s, t, hQpath, hQlen, hQFT, hsf₁, hsa₁, htb₀, htb₁, hQcross⟩ :=
    prismJumpPath hG hK4 ![f₁, a₁, a₂] ![b₀, b₁, b₂]
      ![R₀', R₁, R₂] KP FT hform' rfl hFTKP hFTconn hnonlocal hPrismMajor hnoR₂
  have hsf₁' : G.Adj s f₁ := by simpa using hsf₁
  have hsa₁' : G.Adj s a₁ := by simpa using hsa₁
  have htb₀' : G.Adj t b₀ := by simpa using htb₀
  have htb₁' : G.Adj t b₁ := by simpa using htb₁
  have hQcross' : ∀ x ∈ Q, ∀ z ∈ KP, G.Adj x z →
      (x = s ∧ (z = f₁ ∨ z = a₁)) ∨ (x = t ∧ (z = b₀ ∨ z = b₁)) := by
    simpa using hQcross
  have htQ : t ∈ Q := List.mem_of_mem_getLast? hQpath.2.2
  have hsQ : s ∈ Q := List.mem_of_mem_head? hQpath.2.1
  have htFT := hQFT t htQ
  have htf : t ∈ f := hFTmem t htFT
  have htfk : t = fk :=
    hattuniq t htf ⟨b₁, Or.inl hr₁.2.2.1, htb₁'⟩
  have hst : s ≠ t := by
    apply PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_ends_ne hQpath
    simp only [pathLength]
    omega
  have hb₀KP : b₀ ∈ KP := by
    exact Or.inl (Or.inl (List.mem_append_right L (by simp)))
  have ha₁KP : a₁ ∈ KP := Or.inl (Or.inr ha₁R₁)
  have hfkNoa₁ : ¬ G.Adj a₁ fk := by
    intro hafk
    have hc := hQcross' t htQ a₁ ha₁KP (htfk ▸ hafk.symm)
    rcases hc with hc | hc
    · exact hst hc.1.symm
    · rcases hc.2 with e | e
      · exact hban.2.2.2.1.1 (by rw [← e]; exact Or.inl (Or.inl hr₁.2.1))
      · exact (Set.disjoint_left.mp hAB hr₁.2.1) (e ▸ hr₁.2.2.1)
  have hR₁len : 2 ≤ R₁.length := by
    simpa using
      (PaperLib.PerfectGraph.ProofLemmas.HyperprismFromPrism.formPrism_two_le_length
        (R := ![R₀', R₁, R₂]) hform' 1)
  let P₁ : List V := R₁.drop 1
  have hP₁path : IsPathFrom G P₁ (R₁[1]'(by omega)) b₁ :=
    isPathFrom_drop_to_last hr₁.1 1 (by omega)
  have hP₁mem : ∀ x ∈ P₁, x ∈ R₁ := by
    intro x hx
    exact List.mem_of_mem_drop hx
  have hP₁neA : ∀ x ∈ P₁, x ≠ a₁ := by
    intro x hx e
    obtain ⟨j, hj, hj1, hjx⟩ := (mem_drop_with_index R₁ 1).mp hx
    have hzero : R₁[0]'(by omega) = a₁ :=
      PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hr₁.1.2.1 (by omega)
    have : j = 0 := hr₁.1.1.2.1.getElem_inj_iff.mp (by rw [hjx, e, hzero])
    omega
  have hlink : PaperLib.PerfectGraph.Types.RousselRubio.SPGT.VertexCanBeLinkedOntoTriangle
      G a₁ b₀ b₁ fk := by
    refine ⟨R₀, P₁, Q, ⟨hban.1.1, hP₁path.1, hQpath.1⟩, ⟨?_, ?_, ?_⟩,
      ⟨Or.inr hban.1.2.2, Or.inr hP₁path.2.2, Or.inr (htfk ▸ hQpath.2.2)⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro x hx hxP₁
      exact hban.2.1 x hx (hR₁S x (hP₁mem x hxP₁))
    · intro x hx hxQ
      exact hdisj x (hFTmem x (hQFT x hxQ)) hx
    · intro x hx hxQ
      exact hFout (by rw [hFeq]; exact hFTmem x (hQFT x hxQ))
        (hR₁S x (hP₁mem x hx))
    · intro x hx y hy
      constructor
      · intro hxy
        rcases (claim3_banister_rung_edges hban hr₁ x hx y (hP₁mem y hy)).mp hxy with
          hleft | hright
        · exact (hP₁neA y hy hleft.2).elim
        · exact ⟨hright.1, hright.2⟩
      · intro h
        exact h.1 ▸ h.2 ▸
          (claim3_banister_rung_edges hban hr₁ b₀ hb₀R₀ b₁ hb₁R₁).mpr
            (Or.inr ⟨rfl, rfl⟩)
    · intro x hx y hy
      constructor
      · intro hxy
        by_cases hxb : x = b₀
        · subst x
          rcases hQcross' y hy b₀ hb₀KP hxy.symm with hc | hc
          · rcases hc.2 with e | e
            · exact (hdisj f₁ hf₁mem (e.symm ▸ hb₀R₀)).elim
            · exact (hban.2.2.2.1.1 (by rw [e]; exact Or.inl (Or.inl hr₁.2.1))).elim
          · exact ⟨rfl, hc.1.trans htfk⟩
        · exact (hanti y ⟨hFTmem y (hQFT y hy), hFTneF₁ y (hQFT y hy)⟩
            x ⟨hx, hxb⟩ hxy.symm).elim
      · intro h
        exact h.1 ▸ h.2 ▸ (htfk ▸ htb₀'.symm)
    · intro x hx y hy
      constructor
      · intro hxy
        have hxR₁ := hP₁mem x hx
        have hxKP : x ∈ KP := Or.inl (Or.inr hxR₁)
        rcases hQcross' y hy x hxKP hxy.symm with hc | hc
        · rcases hc.2 with e | e
          · exact (hf₁left.1 (e.symm ▸ hR₁S x hxR₁)).elim
          · exact (hP₁neA x hx e).elim
        · rcases hc.2 with e | e
          · exact (hban.2.2.2.1.1 (e.symm ▸ hR₁S x hxR₁)).elim
          · exact ⟨e, hc.1.trans htfk⟩
      · intro h
        exact h.1 ▸ h.2 ▸ (htfk ▸ htb₁'.symm)
    · exact ⟨a₀, ha₀R₀, (hban.2.2.1.2.1 a₁ hr₁.2.1).symm⟩
    · refine ⟨R₁[1]'(by omega), List.mem_of_mem_head? hP₁path.2.1, ?_⟩
      have hadj := PaperLib.PerfectGraph.ProofLemmas.PathBasics.path_adj_succ hr₁.1.1
        (i := 0) (by omega)
      have hzero : R₁[0]'(by omega) = a₁ :=
        PaperLib.PerfectGraph.ProofLemmas.PathBasics.getElem_zero_of_head? hr₁.1.2.1 (by omega)
      rwa [hzero] at hadj
    · exact ⟨s, hsQ, hsa₁'.symm⟩
  rcases PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_4 G hG a₁ b₀ b₁ fk hlink with
    ⟨ha₁b₀, -⟩ | ⟨ha₁b₀, -⟩ | ⟨-, ha₁fk⟩
  · exact hban.2.2.2.1.2.2 a₁ (Or.inl hr₁.2.1) ha₁b₀.symm
  · exact hban.2.2.2.1.2.2 a₁ (Or.inl hr₁.2.1) ha₁b₀.symm
  · exact hfkNoa₁ ha₁fk

/-- **12.3, body.**  In the situation left by the opening reduction, and assuming no vertex of
`F` is major, `F` contains a banister.  This is the whole of the printed proof from *"We may
assume there is no major vertex in `F`"* to the end. -/
theorem thm123Body [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : Setup G A C B a₀ R₀ b₀ F f f₁ fk) :
    ∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v := by
  classical
  have := Fintype.ofFinite V
  -- (1)
  rcases claim1 G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS with
    hban | ⟨hnors, hnotB⟩
  · exact hban
  -- (2)
  obtain ⟨hdisj, hanti⟩ :=
    claim2 G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS hnors hnotB
  -- the step `a₁-R₁-b₁, a₂-R₂-b₂`
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hfk₁, hfkb₂⟩ :=
    stepChoice G A C B a₀ b₀ R₀ hK F f f₁ fk hS hnotB
  -- (3)
  have hclaim3 :=
    claim3 G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS hnors hnotB hdisj hanti
      a₁ R₁ b₁ a₂ R₂ b₂ hstep hfk₁ hfkb₂
  -- (4)
  have hclaim4 :=
    claim4 G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS hnors hnotB hdisj hanti
      a₁ R₁ b₁ a₂ R₂ b₂ hstep hfk₁ hfkb₂ hclaim3
  -- the final paragraph is a contradiction
  exact absurd
    (endgame G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS hnors hnotB hdisj hanti
      a₁ R₁ b₁ a₂ R₂ b₂ hstep hfk₁ hfkb₂ hclaim3 hclaim4)
    not_false

end PaperLib.PerfectGraph.ProofLemmas.Thm123Body
