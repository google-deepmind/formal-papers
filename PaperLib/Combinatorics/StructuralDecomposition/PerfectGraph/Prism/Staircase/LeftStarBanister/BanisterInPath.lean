/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.LeftStarBanister.MinimalPathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.NoMajorVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.OddBanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A banister inside a minimal path

This file finishes the proof that a connected set with a left star and an attachment in `B ∪ C`
contains a major vertex or a banister. In the minimal path `f₁-⋯-f_k`, the right end `b₀` of the old
banister has a neighbour among `f₁, …, f_{k-1}`. This gives a banister inside the path.

## Main results

* `exists_adj_b₀_of_minimalLeftStarPath`: `b₀` sees the path before its last vertex
* `exists_banister_of_minimalLeftStarPath`: the path contains a banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- Case of `false_of_adj_b₀_last` where `a₁` sees a vertex of the path other than `f₁`. Then the
path minus `f₁` attaches to the staircase in a nonlocal way. This gives a major vertex, a banister
or a star path inside the path, and each of these contradicts the choice of the path. -/
private theorem false_of_adj_b₀_last_of_adj_a₁ [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q') {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀) {a₁ : V}
    {R₁ : List V} {b₁ : V} (hFout : F ⊆ (A ∪ B ∪ C)ᶜ) (hFeq : F = {w | w ∈ f})
    (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hf₁uniq : ∀ w ∈ f, IsLeftStar G A C B w → w = f₁)
    (hnomajor : ∀ w ∈ F, ¬MajorForStaircase G A C B R₀ w) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hAB : Disjoint A B) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁) (hfkmem : fk ∈ f) (hf₁fk : f₁ ≠ fk)
    (hb₀R₀ : b₀ ∈ R₀) (ha₀b₀ : a₀ ≠ b₀) (hb₀fk : G.Adj b₀ fk)
    (ha₁tail : ∃ w ∈ f, w ≠ f₁ ∧ G.Adj a₁ w) : False := by
  classical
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
    have hnot : f₁ ∉ t := (List.nodup_cons.mp hfpath.nodup).1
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
    exact connectedSet_setOf_mem_of_isPathList
      (by simpa only [List.drop_one] using
        (isPathList_drop hfpath.1
          (show 1 < f.length by omega)))
  have ha₁att : a₁ ∈ attachments G FT (staircaseVertices A C B R₀) := by
    obtain ⟨w, hwf, hwne, haw⟩ := ha₁tail
    exact ⟨Or.inr (Or.inl (Or.inl hr₁.left_mem)), w, ⟨hwf, hwne⟩, haw⟩
  have hb₀att' : b₀ ∈ attachments G FT (staircaseVertices A C B R₀) := by
    exact ⟨Or.inl hb₀R₀, fk, ⟨hfkmem, hf₁fk.symm⟩, hb₀fk⟩
  have hFTnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G FT (staircaseVertices A C B R₀)) := by
    rintro (h | h | h | h)
    · exact hban.notMem b₀ hb₀R₀ (h hb₀att')
    · exact hban.notMem a₁ (h ha₁att) (Or.inl (Or.inl hr₁.left_mem))
    · rcases h hb₀att' with hbA | hbe
      · exact hban.isRightStar.notMem (Or.inl (Or.inl hbA))
      · exact ha₀b₀ hbe.symm
    · rcases h ha₁att with haB | hae
      · exact (Set.disjoint_left.mp hAB hr₁.left_mem) haB
      · exact hban.isRightStar.notMem (by rw [← hae]; exact Or.inl (Or.inl hr₁.left_mem))
  rcases major_or_banister_or_star_path_of_not_local G hG hK4 hprism hbreaker
      A C B a₀ b₀ R₀ hK FT hFTstair hFTconn hFTnonlocal with
    ⟨w, hw, hwmaj⟩ | ⟨p, q, Q, hQsub, hQban, -⟩ |
      ⟨p, q, Q, hQsub, hQpath, hcase⟩
  · exact hnomajor w (by rw [hFeq]; exact hw.1) hwmaj
  · have hqT := hQsub q (isPathFrom_ends_mem
        hQban.isPathFrom).2
    exact hnors q hqT.1 hQban.isRightStar
  · have hpT := hQsub p (isPathFrom_ends_mem
        hQpath).1
    rcases hcase with ⟨hleft, -, -⟩ | ⟨hright, -, -⟩
    · exact hpT.2 (hf₁uniq p hpT.1 hleft)
    · exact hnors p hpT.1 hright

/-- Case of `false_of_adj_b₀_last` where `a₁` sees no vertex of the path other than `f₁`. Then
`f₁-⋯-f_k-b₁-R₁-a₁-f₁` is a hole. It is odd, since the path has an odd number of vertices and `R₁`
has odd length. -/
private theorem false_of_adj_b₀_last_of_not_adj_a₁ {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {F : Set V} {f : List V} {f₁ fk a₁ : V} {R₁ : List V}
    {b₁ a₂ : V} {R₂ : List V} {b₂ : V} (hFout : F ⊆ (A ∪ B ∪ C)ᶜ) (hFeq : F = {w | w ∈ f})
    (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length) (hf₁left : IsLeftStar G A C B f₁)
    (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀)
    (hfkR₁only : ∀ y ∈ R₁, G.Adj fk y → y = b₁) (hfk_b₁ : G.Adj fk b₁)
    (hoddR₁ : Odd (pathLength R₁)) (hfodd : Odd f.length) (ha₁tail : ¬∃ w ∈ f, w ≠ f₁ ∧ G.Adj a₁ w)
    : False := by
  classical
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
        · exact hr₁.eq_left y hyR hyA
        · exact (hf₁left.anticomplete y (Or.inl hyB) hxy).elim
        · exact (hf₁left.anticomplete y (Or.inr hyC) hxy).elim
      · have hxfk := hattuniq x hx ⟨y, mem_far_side_of_mem_rung hr₁ hyR
            (fun e => ha₁tail x hx hxf (e ▸ hxy).symm), hxy⟩
        subst x
        exact Or.inl ⟨rfl, hfkR₁only y hyR hxy⟩
    · rintro (hl | hr)
      · rw [hl.1, hl.2]
        exact hfk_b₁
      · rw [hr.1, hr.2]
        exact hf₁left.complete a₁ hr₁.left_mem
  have hhole₁ : IsHoleList G (f ++ R₁.reverse) := by
    refine glue_hole hfpath
      (isPathFrom_reverse hr₁.isPathFrom)
      hfR₁disj hcrossfR₁ ?_
    simp only [List.length_reverse]
    have hRlen : 2 ≤ R₁.length := by
      simpa using
        (formPrism_two_le_length
          (R := ![R₁, R₂, R₀]) hform 0)
    omega
  have hev := hG.even_of_isHoleList hhole₁
  rw [Nat.even_iff] at hev
  rw [Nat.odd_iff] at hfodd hoddR₁
  simp only [holeLength, List.length_append, List.length_reverse, pathLength] at hev hoddR₁
  omega

/-- In the setting of `false_of_adj_b₀_last`, the only neighbour of `f_k` on `R₁` is `b₁`. The
vertex `f_k` sees no vertex of `R₂`, so its attachments on the prism formed by `R₀`, `R₁` and `R₂`
are local, and they contain `b₀`. -/
private theorem eq_b₁_of_adj_b₀_last [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hdisj : ∀ w ∈ f, w ∉ R₀) {a₁ : V} {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V}
    (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁) (hr₂ : IsRungOfStrip G A C B a₂ R₂ b₂)
    (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂)
    (hcross₁₂ : ∀ u ∈ R₁, ∀ v ∈ R₂, G.Adj u v ↔ u = a₁ ∧ v = a₂ ∨ u = b₁ ∧ v = b₂) (hfkmem : fk ∈ f)
    (hf₁fk : f₁ ≠ fk) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C)
    (hb₂R₂ : b₂ ∈ R₂) (hb₀R₀ : b₀ ∈ R₀) (ha₀b₀ : a₀ ≠ b₀)
    (hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V), IsAppearance G (⊤ : SimpleGraph
      (Fin 4)) H K' ∧ NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hb₀fk : G.Adj b₀ fk) : ∀ y ∈ R₁, G.Adj fk y → y = b₁ := by
  classical
  have hfkNoR₂ : ∀ v ∈ R₂, ¬ G.Adj fk v := by
    intro v hv hadj
    have h := (hfR₂ fk hfkmem v hv).mp hadj
    exact hf₁fk h.1.symm
  have hform₀₁₂ : FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ :=
    (formPrism_odd_of_step_banister
      G A C B a₀ b₀ a₁ b₁ a₂ b₂ R₀ R₁ R₂ hK.1
      ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩ hG hprism).1
  let KP : Set V :=
    {z : V | z ∈ R₀} ∪ {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂}
  have hfkKP : fk ∉ KP := by
    simp only [KP]
    rintro ((h | h) | h)
    · exact hdisj fk hfkmem h
    · exact hFout (by rw [hFeq]; exact hfkmem) (hR₁S fk h)
    · exact hFout (by rw [hFeq]; exact hfkmem) (hR₂S fk h)
  have hlocal : LocalForPrism ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂
      (attachments G ({fk} : Set V) KP) := by
    by_contra hnlocal
    have hres := attachments_eq_rung_ends_of_none_in_third G hG hK4'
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
    · exact False.elim (hban.notMem x₁ (h hx₁att) (hR₁S x₁ hx₁R₁))
    · exact False.elim (hban.notMem b₀ hb₀R₀ (hR₁S b₀ (h hb₀att)))
    · exact False.elim (hR₁R₂ x₁ hx₁R₁ (h hx₁att))
    · have hb := h hb₀att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hb
      rcases hb with e | e | e
      · exact False.elim (ha₀b₀ e.symm)
      · exact False.elim (hban.notMem b₀ hb₀R₀
          (by rw [e]; exact Or.inl (Or.inl hr₁.left_mem)))
      · exact False.elim (hban.notMem b₀ hb₀R₀
          (by rw [e]; exact Or.inl (Or.inl hr₂.left_mem)))
    · exact h
  intro y hy hadj
  have hyatt : y ∈ attachments G ({fk} : Set V) KP :=
    ⟨Or.inl (Or.inr hy), fk, by simp, hadj.symm⟩
  have hyB := hlocalB hyatt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hyB
  rcases hyB with e | e | e
  · exact (hban.notMem b₀ hb₀R₀ (e ▸ hR₁S y hy)).elim
  · exact e
  · exact (hR₁R₂ y hy (e ▸ hb₂R₂)).elim

/-- In the setting of `false_of_adj_b₀_last`, the path `f` has an odd number of vertices. The path
`f₁-⋯-f_k-b₀` followed by `R₂` back to `a₂` closes a hole, which is even since `G` is Berge, and
`R₂` has odd length. -/
private theorem odd_length_of_adj_b₀_last [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hdisj : ∀ w ∈ f, w ∉ R₀) {a₂ : V} {R₂ : List V} {b₂ : V}
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr₂ : IsRungOfStrip G A C B a₂ R₂ b₂) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C) (hb₀R₀ : b₀ ∈ R₀)
    (ha₀b₀ : a₀ ≠ b₀) (hcon : ∀ w ∈ f, w ≠ fk → ¬G.Adj b₀ w) (hb₀fk : G.Adj b₀ fk) :
    Odd f.length := by
  have hb₀only : ∀ w ∈ f, G.Adj b₀ w → w = fk := fun w hw hadj => by
    by_contra hwfk
    exact hcon w hw hwfk hadj
  have hodd := odd_rungs_and_odd_banister G hG hprism A C B hK.1.stepConnected
    a₀ b₀ R₀ hban
  have hoddR₂ : Odd (pathLength R₂) := hodd.1 a₂ R₂ b₂ hr₂
  have hb₀notR₂ : b₀ ∉ R₂ := by
    intro hbR
    exact hban.notMem b₀ hb₀R₀ (hR₂S b₀ hbR)
  have hb₀R₂adj : ∀ y ∈ R₂, (G.Adj b₀ y ↔ y = b₂) := by
    intro y hy
    rw [banister_rung_adj_iff hban hr₂ b₀ hb₀R₀ y hy]
    constructor
    · rintro (⟨e, -⟩ | ⟨-, e⟩)
      · exact (ha₀b₀ e.symm).elim
      · exact e
    · intro e
      exact Or.inr ⟨rfl, e⟩
  have hq₂ : IsPathFrom G (b₀ :: R₂.reverse) b₀ a₂ := by
    have hr := isPathFrom_reverse hr₂.isPathFrom
    refine isPathFrom_cons_of_unique_adj hr ?_ ?_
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
          exact False.elim (hban.notMem b₀ hb₀R₀
            (by rw [this]; exact Or.inl (Or.inl hr₂.left_mem)))
    · have hyR₂ := List.mem_reverse.mp hyR
      rw [hfR₂ x hx y hyR₂]
      constructor
      · rintro ⟨e1, e2⟩
        exact Or.inr ⟨e1, e2⟩
      · rintro (⟨-, e⟩ | h)
        · exact (hban.notMem b₀ hb₀R₀ (e ▸ hR₂S y hyR₂)).elim
        · exact h
  have hhole₂ : IsHoleList G (f ++ (b₀ :: R₂.reverse)) := by
    refine glue_hole hfpath hq₂ hfq₂disj hcrossfq₂ ?_
    simp only [List.length_cons, List.length_reverse]
    have := path_length_pos hr₂.isPathFrom.1
    omega
  have heven₂ := hG.even_of_isHoleList hhole₂
  rw [Nat.even_iff] at heven₂
  rw [Nat.odd_iff] at hoddR₂ ⊢
  simp only [holeLength, List.length_append, List.length_cons, List.length_reverse,
    pathLength] at heven₂ hoddR₂
  omega

/-- In the setting of `exists_adj_b₀_of_minimalLeftStarPath`, `b₀` cannot see `f_k` and no other
vertex of the path. Otherwise `f_k` is adjacent to `b₁`, and either a long cycle through `a₁` gives
a 1-breaker, or `f₁-⋯-f_k-b₁-R₁-a₁-f₁` is an odd hole. -/
private theorem false_of_adj_b₀_last [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q') {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀) {a₁ : V}
    {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V} (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hf₁left : IsLeftStar G A C B f₁) (hf₁uniq : ∀ w ∈ f, IsLeftStar G A C B w → w = f₁)
    (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hnomajor : ∀ w ∈ F, ¬MajorForStaircase G A C B R₀ w) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hAB : Disjoint A B) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hr₂ : IsRungOfStrip G A C B a₂ R₂ b₂) (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂)
    (hcross₁₂ : ∀ u ∈ R₁, ∀ v ∈ R₂, G.Adj u v ↔ u = a₁ ∧ v = a₂ ∨ u = b₁ ∧ v = b₂) (hfkmem : fk ∈ f)
    (hf₁fk : f₁ ≠ fk) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C)
    (hb₂R₂ : b₂ ∈ R₂) (hb₀R₀ : b₀ ∈ R₀) (hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀)
    (ha₀b₀ : a₀ ≠ b₀)
    (hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V), IsAppearance G (⊤ : SimpleGraph
      (Fin 4)) H K' ∧ NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hcon : ∀ w ∈ f, w ≠ fk → ¬G.Adj b₀ w) (hb₀fk : G.Adj b₀ fk) : False := by
  have hfkR₁only := eq_b₁_of_adj_b₀_last hG hprism hK hdisj hfk₁ hfR₂ hFout hFeq hban hr₁ hr₂
    hR₁R₂ hcross₁₂ hfkmem hf₁fk hR₁S hR₂S hb₂R₂ hb₀R₀ ha₀b₀ hK4' hb₀fk
  have hfk_b₁ : G.Adj fk b₁ := by
    obtain ⟨x₁, hx₁R₁, -, hfkx₁⟩ := hfk₁
    exact hfkR₁only x₁ hx₁R₁ hfkx₁ ▸ hfkx₁
  have hoddR₁ : Odd (pathLength R₁) :=
    (odd_rungs_and_odd_banister G hG hprism A C B hK.1.stepConnected a₀ b₀ R₀ hban).1 a₁ R₁ b₁ hr₁
  have hfodd := odd_length_of_adj_b₀_last hG hprism hK hdisj hfR₂ hFout hFeq hfpath hflen hban
    hr₂ hR₂S hb₀R₀ ha₀b₀ hcon hb₀fk
  by_cases ha₁tail : ∃ w ∈ f, w ≠ f₁ ∧ G.Adj a₁ w
  · exact false_of_adj_b₀_last_of_adj_a₁ hG hK4 hprism hbreaker hK hnors hdisj hFout hFeq hfpath
        hflen hf₁uniq hnomajor hban hAB hr₁ hfkmem hf₁fk hb₀R₀ ha₀b₀ hb₀fk ha₁tail
  · exact false_of_adj_b₀_last_of_not_adj_a₁ hG hFout hFeq hfpath hflen hf₁left hattuniq hr₁ hR₁S
        hform hfkR₁only hfk_b₁ hoddR₁ hfodd ha₁tail

/-- Case of `false_of_not_adj_b₀_last` where `a₀` is the last neighbour of `f₁` on `R₀`. The path
still has an attachment in `R₀` other than `b₀`. Each place for it contradicts either the choice of
that last neighbour or the fact that `b₀` has no neighbour in the path. -/
private theorem false_of_not_adj_b₀_last_of_eq_zero [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q') {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀}) {a₁ : V}
    {R₁ : List V} {b₁ : V} (hFout : F ⊆ (A ∪ B ∪ C)ᶜ) (hFconn : ConnectedSet G F)
    (hFeq : F = {w | w ∈ f}) (hnomajor : ∀ w ∈ F, ¬MajorForStaircase G A C B R₀ w)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁) (hf₁mem : f₁ ∈ f) (hfkmem : fk ∈ f)
    (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (ha₀R₀ : a₀ ∈ R₀) (ha₀b₀ : a₀ ≠ b₀)
    (hb₀none : ∀ w ∈ f, ¬ G.Adj b₀ w) {x₁ : V} (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁)
    (hfkx₁ : G.Adj fk x₁) {i : ℕ} (hi : i < R₀.length) (hiadj : G.Adj f₁ R₀[i])
    (himax : ∀ (j : ℕ) (hj : j < R₀.length), i < j → ¬G.Adj f₁ R₀[j]) (hi₀ : i = 0) : False := by
  classical
  -- attachment contradict either the maximal choice above or the assumption on `b₀`.
  subst i
  have hzero : R₀[0]'hi = a₀ :=
    getElem_zero_of_head? hban.isPathFrom.2.1 hi
  have hf₁a₀ : G.Adj f₁ a₀ := by
    rwa [hzero] at hiadj
  have hFstair : F ⊆ (staircaseVertices A C B R₀)ᶜ := by
    intro w hw
    rw [Set.mem_compl_iff, staircaseVertices]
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
    · exact hban.isLeftStar.notMem (h ha₀attK)
    · exact hban.notMem x₁ (h hx₁attK) (hR₁S x₁ hx₁R₁)
    · rcases h hx₁attK with hxA | hxa₀
      · rcases mem_far_side_of_mem_rung hr₁ hx₁R₁ hx₁ne with hxB | hxC
        · exact (Set.disjoint_left.mp hAB hxA) hxB
        · exact (Set.disjoint_left.mp hAC hxA) hxC
      · exact hban.isLeftStar.notMem (by rw [← hxa₀]; exact hR₁S x₁ hx₁R₁)
    · rcases h ha₀attK with haB | hab
      · exact hban.isLeftStar.notMem (Or.inl (Or.inr haB))
      · exact ha₀b₀ hab
  rcases major_or_banister_or_star_path_of_not_local G hG hK4 hprism hbreaker
      A C B a₀ b₀ R₀ hK F hFstair hFconn hFnonlocal with
    ⟨w, hwF, hwmaj⟩ | ⟨p, q, Q, hQsub, hQban, -⟩ |
      ⟨p, q, Q, hQsub, hQpath, hcase⟩
  · exact hnomajor w hwF hwmaj
  · have hqF := hQsub q
        (isPathFrom_ends_mem hQban.isPathFrom).2
    have hqf := hqF
    rw [hFeq] at hqf
    exact hnors q hqf hQban.isRightStar
  · rcases hcase with ⟨-, ⟨x, hxR₀, hxneA, hqx⟩, -⟩ |
      ⟨hright, -, -⟩
    · have hqF := hQsub q
          (isPathFrom_ends_mem hQpath).2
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
        · exact hanti ⟨hqf, hq⟩ ⟨hxR₀, hxb⟩ hqx
    · have hpF := hQsub p
          (isPathFrom_ends_mem hQpath).1
      rw [hFeq] at hpF
      exact hnors p hpF hright

/-- In the setting of `false_of_not_adj_b₀_last_of_pos`, let `R₁[j]` be the neighbour of `f_k` on
`R₁` closest to `b₁`. Then `f₂-⋯-f_k-R₁[j]-⋯-b₁` is a path, whose vertices lie in `f` after `f₁` or
in `R₁` after `a₁`. -/
private theorem exists_path_to_b₁ {G : SimpleGraph V} {A C B : Set V} {F : Set V} {f : List V}
    {f₁ fk : V} {a₁ : V} {R₁ : List V} {b₁ : V} (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) {x₁ : V}
    (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁) (hfkx₁ : G.Adj fk x₁) :
    ∃ P₁ : List V, IsPathFrom G P₁ (f[1]'(by omega)) b₁ ∧
      ∀ x ∈ P₁, (x ∈ f ∧ x ≠ f₁) ∨ (x ∈ R₁ ∧ x ≠ a₁) := by
  -- Choose the neighbour of `f_k` on `R₁` closest to `b₁`.
  obtain ⟨j₀, hj₀, hj₀x⟩ := List.mem_iff_getElem.mp hx₁R₁
  have hj₀1 : 1 ≤ j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with rfl | h
    · have hx₁a : x₁ = a₁ := by
        rw [← hj₀x]
        exact getElem_zero_of_head? hr₁.isPathFrom.2.1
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
  let T : List V := f.drop 1
  let U : List V := R₁.drop j
  let P₁ : List V := T ++ U
  have hT : IsPathFrom G T (f[1]'(by omega)) fk := isPathFrom_drop_to_last hfpath 1 (by omega)
  have hU : IsPathFrom G U (R₁[j]'hj) b₁ := isPathFrom_drop_to_last hr₁.isPathFrom j hj
  have hTmem : ∀ x ∈ T, x ∈ f ∧ x ≠ f₁ := by
    intro x hx
    obtain ⟨r, hr, hr1, hrx⟩ := (mem_drop_with_index f 1).mp hx
    refine ⟨by rw [← hrx]; exact List.getElem_mem hr, ?_⟩
    intro e
    have h0 : f[0]'(by omega) = f₁ :=
      getElem_zero_of_head? hfpath.2.1 (by omega)
    have : r = 0 := hfpath.nodup.getElem_inj_iff.mp (by rw [hrx, e, h0])
    omega
  have hUneA : ∀ y ∈ U, y ≠ a₁ := by
    intro y hy e
    obtain ⟨r, hr, hjr, hry⟩ := (mem_drop_with_index R₁ j).mp hy
    have h0 : R₁[0]'(by omega) = a₁ :=
      getElem_zero_of_head? hr₁.isPathFrom.2.1 (by omega)
    have : r = 0 := hr₁.isPathFrom.nodup.getElem_inj_iff.mp (by rw [hry, e, h0])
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
      have hyBC := mem_far_side_of_mem_rung hr₁ hyR (hUneA y hy)
      have hxfk := hattuniq x hxdata.1 ⟨y, hyBC, hxy⟩
      obtain ⟨r, hr, hjr, hry⟩ := (mem_drop_with_index R₁ j).mp hy
      have hrj : r = j := by
        by_contra hc
        exact hjmax r hr (by omega) (hry ▸ (hxfk ▸ hxy))
      exact ⟨hxfk, by rw [← hry]; exact getElem_eq_getElem_of_eq R₁ hr hj hrj⟩
    · rintro ⟨rfl, rfl⟩
      exact hjadj
  refine ⟨P₁, glue_path hT hU hTUdisj hTUcross, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hxT | hxU
  · exact Or.inl (hTmem x hxT)
  · exact Or.inr ⟨List.mem_of_mem_drop hxU, hUneA x hxU⟩

/-- Case of `false_of_not_adj_b₀_last` where the last neighbour `R₀[i]` of `f₁` on `R₀` is not `a₀`.
Take the neighbour of `f_k` on `R₁` closest to `b₁`. Then `f₁` can be linked onto the triangle `{b₀,
b₁, b₂}` through the end of `R₀` from `R₀[i]`, through `f₂-⋯-f_k` followed by the end of `R₁`, and
through `R₂`. This is impossible in a Berge graph, by statement 2.4 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
private theorem false_of_not_adj_b₀_last_of_pos {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {F : Set V} {f : List V} {f₁ fk : V}
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀}) {a₁ : V}
    {R₁ : List V} {b₁ a₂ : V} (R₂ : List V) {b₂ : V}
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hf₁left : IsLeftStar G A C B f₁) (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hr₂ : IsRungOfStrip G A C B a₂ R₂ b₂) (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂)
    (hcross₁₂ : ∀ u ∈ R₁, ∀ v ∈ R₂, G.Adj u v ↔ u = a₁ ∧ v = a₂ ∨ u = b₁ ∧ v = b₂) (hf₁mem : f₁ ∈ f)
    (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C) (hb₁R₁ : b₁ ∈ R₁)
    (ha₂R₂ : a₂ ∈ R₂) (hb₂R₂ : b₂ ∈ R₂) (hb₀R₀ : b₀ ∈ R₀) (hb₀none : ∀ w ∈ f, ¬ G.Adj b₀ w) {x₁ : V}
    (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁) (hfkx₁ : G.Adj fk x₁) {i : ℕ} (hi : i < R₀.length)
    (hiadj : G.Adj f₁ R₀[i]) (hi1 : 1 ≤ i) : False := by
  classical
  obtain ⟨P₁, hP₁, hP₁mem⟩ := exists_path_to_b₁ hFout hFeq hfpath hflen hattuniq hr₁ hR₁S hx₁R₁
    hx₁ne hfkx₁
  let P₀ : List V := R₀.drop i
  have hP₀ : IsPathFrom G P₀ (R₀[i]'hi) b₀ := isPathFrom_drop_to_last hban.isPathFrom i hi
  -- The three paths link `f₁` onto the right triangle.
  have hlink : VertexCanBeLinkedOntoTriangle
      G f₁ b₀ b₁ b₂ := by
    have hP₀mem : ∀ x ∈ P₀, x ∈ R₀ := by
      intro x hx
      exact List.mem_of_mem_drop hx
    have hP₀neA : ∀ x ∈ P₀, x ≠ a₀ := by
      intro x hx e
      obtain ⟨r, hr, hir, hrx⟩ := (mem_drop_with_index R₀ i).mp hx
      have h0 : R₀[0]'(by omega) = a₀ :=
        getElem_zero_of_head? hban.isPathFrom.2.1 (by omega)
      have hre : r = 0 := hban.isPathFrom.nodup.getElem_inj_iff.mp (by rw [hrx, e, h0])
      omega
    refine ⟨P₀, P₁, R₂, ⟨hP₀.1, hP₁.1, hr₂.isPathFrom.1⟩, ⟨?_, ?_, ?_⟩,
      ⟨Or.inr hP₀.2.2, Or.inr hP₁.2.2, Or.inr hr₂.isPathFrom.2.2⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro x hx hxP₁
      rcases hP₁mem x hxP₁ with hxT | hxU
      · exact hdisj x hxT.1 (hP₀mem x hx)
      · exact hban.notMem x (hP₀mem x hx) (hR₁S x hxU.1)
    · intro x hx hxR₂
      exact hban.notMem x (hP₀mem x hx) (hR₂S x hxR₂)
    · intro x hx hxR₂
      rcases hP₁mem x hx with hxT | hxU
      · exact hFout (by rw [hFeq]; exact hxT.1) (hR₂S x hxR₂)
      · exact hR₁R₂ x hxU.1 hxR₂
    · intro x hx y hy
      constructor
      · intro hxy
        rcases hP₁mem y hy with hyT | hyU
        · by_cases hxb : x = b₀
          · subst x
            exact (hb₀none y hyT.1 hxy).elim
          · exact (hanti hyT ⟨hP₀mem x hx, hxb⟩ hxy.symm).elim
        · rcases (banister_rung_adj_iff hban hr₁ x (hP₀mem x hx) y hyU.1).mp hxy with
            hleft | hright
          · exact (hP₀neA x hx hleft.1).elim
          · exact ⟨hright.1, hright.2⟩
      · intro h
        exact h.1 ▸ h.2 ▸
          (banister_rung_adj_iff hban hr₁ b₀ hb₀R₀ b₁ hb₁R₁).mpr
            (Or.inr ⟨rfl, rfl⟩)
    · intro x hx y hy
      constructor
      · intro hxy
        rcases (banister_rung_adj_iff hban hr₂ x (hP₀mem x hx) y hy).mp hxy with
          hleft | hright
        · exact (hP₀neA x hx hleft.1).elim
        · exact ⟨hright.1, hright.2⟩
      · intro h
        exact h.1 ▸ h.2 ▸
          (banister_rung_adj_iff hban hr₂ b₀ hb₀R₀ b₂ hb₂R₂).mpr
            (Or.inr ⟨rfl, rfl⟩)
    · intro x hx y hy
      constructor
      · intro hxy
        rcases hP₁mem x hx with hxT | hxU
        · exact (hxT.2 ((hfR₂ x hxT.1 y hy).mp hxy).1).elim
        · rcases (hcross₁₂ x hxU.1 y hy).mp hxy with hleft | hright
          · exact (hxU.2 hleft.1).elim
          · exact ⟨hright.1, hright.2⟩
      · intro h
        exact h.1 ▸ h.2 ▸
          (hcross₁₂ b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩)
    · exact ⟨R₀[i]'hi, List.mem_of_mem_head? hP₀.2.1, hiadj⟩
    · refine ⟨f[1]'(by omega), List.mem_of_mem_head? hP₁.2.1, ?_⟩
      have hadj := path_adj_succ hfpath.1
        (i := 0) (by omega)
      have h0 : f[0]'(by omega) = f₁ :=
        getElem_zero_of_head? hfpath.2.1 (by omega)
      rwa [h0] at hadj
    · exact ⟨a₂, ha₂R₂,
        (hfR₂ f₁ hf₁mem a₂ ha₂R₂).mpr ⟨rfl, rfl⟩⟩
  rcases adj_two_of_linked_onto_triangle G hG f₁ b₀ b₁ b₂ hlink with
    ⟨hb₀f, -⟩ | ⟨hb₀f, -⟩ | ⟨hb₁f, hb₂f⟩
  · exact hb₀none f₁ hf₁mem hb₀f.symm
  · exact hb₀none f₁ hf₁mem hb₀f.symm
  · exact hf₁left.anticomplete b₁ (Or.inl hr₁.right_mem) hb₁f

/-- In the setting of `exists_adj_b₀_of_minimalLeftStarPath`, `b₀` must have a neighbour in the
path. Otherwise the path has an attachment in `R₀` other than `b₀`, and each place for that
attachment gives an odd hole, an even prism or a 1-breaker. -/
private theorem false_of_not_adj_b₀_last [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q') {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀}) {a₁ : V}
    {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V} (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFconn : ConnectedSet G F) (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk)
    (hflen : 2 ≤ f.length) (hf₁left : IsLeftStar G A C B f₁)
    (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hnomajor : ∀ w ∈ F, ¬MajorForStaircase G A C B R₀ w) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hr₂ : IsRungOfStrip G A C B a₂ R₂ b₂) (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂)
    (hcross₁₂ : ∀ u ∈ R₁, ∀ v ∈ R₂, G.Adj u v ↔ u = a₁ ∧ v = a₂ ∨ u = b₁ ∧ v = b₂) (hf₁mem : f₁ ∈ f)
    (hfkmem : fk ∈ f) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C)
    (hb₁R₁ : b₁ ∈ R₁) (ha₂R₂ : a₂ ∈ R₂) (hb₂R₂ : b₂ ∈ R₂) (ha₀R₀ : a₀ ∈ R₀) (hb₀R₀ : b₀ ∈ R₀)
    (hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀) (ha₀b₀ : a₀ ≠ b₀)
    (hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V), IsAppearance G (⊤ : SimpleGraph
      (Fin 4)) H K' ∧ NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hcon : ∀ w ∈ f, w ≠ fk → ¬G.Adj b₀ w) (hb₀fk : ¬G.Adj b₀ fk) : False := by
  classical
  have hb₀none : ∀ w ∈ f, ¬ G.Adj b₀ w := by
    intro w hw hadj
    by_cases hwfk : w = fk
    · exact hb₀fk (hwfk ▸ hadj)
    · exact hcon w hw hwfk hadj
  let KP : Set V :=
    {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}
  have hfKP : {w : V | w ∈ f} ⊆ KPᶜ := by
    intro w hw
    simp only [KP]
    rintro ((h | h) | h)
    · exact hFout (by rw [hFeq]; exact hw) (hR₁S w h)
    · exact hFout (by rw [hFeq]; exact hw) (hR₂S w h)
    · exact hdisj w hw h
  obtain ⟨x₁, hx₁R₁, hx₁ne, hfkx₁⟩ := hfk₁
  have hx₁att : x₁ ∈ attachments G {w : V | w ∈ f} KP :=
    ⟨Or.inl (Or.inl hx₁R₁), fk, hfkmem, hfkx₁.symm⟩
  have ha₂att : a₂ ∈ attachments G {w : V | w ∈ f} KP := by
    refine ⟨Or.inl (Or.inr ha₂R₂), f₁, hf₁mem, ?_⟩
    exact ((hfR₂ f₁ hf₁mem a₂ ha₂R₂).mpr ⟨rfl, rfl⟩).symm
  have hnotlocal : ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀
      (attachments G {w : V | w ∈ f} KP) := by
    rintro (h | h | h | h | h)
    · exact hR₁R₂ a₂ (h ha₂att) ha₂R₂
    · exact hR₁R₂ x₁ hx₁R₁ (h hx₁att)
    · exact hban.notMem x₁ (h hx₁att) (hR₁S x₁ hx₁R₁)
    · have hx := h hx₁att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with e | e | e
      · exact hx₁ne e
      · exact hR₁R₂ x₁ hx₁R₁ (e ▸ ha₂R₂)
      · exact hban.notMem a₀ ha₀R₀ (e ▸ hR₁S x₁ hx₁R₁)
    · have ha := h ha₂att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha
      rcases ha with e | e | e
      · exact (Set.disjoint_left.mp hAB hr₂.left_mem) (e ▸ hr₁.right_mem)
      · exact (Set.disjoint_left.mp hAB hr₂.left_mem) (e ▸ hr₂.right_mem)
      · exact hban.notMem b₀ hb₀R₀ (e ▸ Or.inl (Or.inl hr₂.left_mem))
  have hsomeR₀ : ∃ z ∈ attachments G {w : V | w ∈ f} KP, z ∈ R₀ := by
    by_contra hn
    push Not at hn
    have hFlistconn : ConnectedSet G {w : V | w ∈ f} := by
      rw [← hFeq]
      exact hFconn
    have hres := attachments_eq_rung_ends_of_none_in_third G hG hK4'
      ![a₁, a₂, a₀] ![b₁, b₂, b₀] ![R₁, R₂, R₀]
      KP {w : V | w ∈ f} hform rfl hfKP hFlistconn
      (by intro hev; exact (hprism ⟨_, _, _, _, _, hev⟩).elim)
      hnotlocal (by intro z hz hzR₀; exact hn z hz (by simpa using hzR₀))
    have hb₂att : b₂ ∈ attachments G {w : V | w ∈ f} KP := by
      rw [hres.2]
      simp
    obtain ⟨-, w, hwf, hb₂w⟩ := hb₂att
    have hc := (hfR₂ w hwf b₂ hb₂R₂).mp hb₂w.symm
    exact (Set.disjoint_left.mp hAB hr₂.left_mem) (hc.2 ▸ hr₂.right_mem)
  obtain ⟨z, hzatt, hzR₀⟩ := hsomeR₀
  obtain ⟨-, w, hwf, hzw⟩ := hzatt
  have hzb₀ : z ≠ b₀ := by
    intro e
    exact hb₀none w hwf (e ▸ hzw)
  have hwf₁ : w = f₁ := by
    by_contra hwne
    exact hanti ⟨hwf, hwne⟩ ⟨hzR₀, hzb₀⟩ hzw.symm
  have hf₁z : G.Adj f₁ z := hwf₁ ▸ hzw.symm
  obtain ⟨k₀, hk₀, hk₀z⟩ := List.mem_iff_getElem.mp hzR₀
  have hk₀adj : G.Adj f₁ (R₀[k₀]'hk₀) := hk₀z ▸ hf₁z
  obtain ⟨i, hi, hiadj, himax⟩ := exists_max_adj_on_list f₁ R₀ k₀ hk₀ hk₀adj
  have hilast : i < R₀.length - 1 := by
    by_contra hc
    have hie : i = R₀.length - 1 := by omega
    have hib : R₀[i]'hi = b₀ := by
      rw [getElem_eq_getElem_of_eq R₀ hi (show R₀.length - 1 < R₀.length by omega) hie]
      exact getElem_last_of_getLast? hban.isPathFrom.2.2
          (by omega)
    exact hb₀none f₁ hf₁mem (hib ▸ hiadj).symm
  by_cases hi₀ : i = 0
  · exact false_of_not_adj_b₀_last_of_eq_zero hG hK4 hprism hbreaker hK hnors hdisj hanti hFout
        hFconn hFeq hnomajor hban hAB hAC hr₁ hf₁mem hfkmem hR₁S ha₀R₀ ha₀b₀ hb₀none hx₁R₁ hx₁ne
        hfkx₁ hi hiadj himax hi₀
  · have hi1 : 1 ≤ i := by omega
    exact false_of_not_adj_b₀_last_of_pos hG hdisj hanti R₂ hfR₂ hFout hFeq hfpath hflen hf₁left
        hattuniq hban hr₁ hr₂ hR₁R₂ hcross₁₂ hf₁mem hR₁S hR₂S hb₁R₁ ha₂R₂ hb₂R₂ hb₀R₀ hb₀none hx₁R₁
        hx₁ne hfkx₁ hi hiadj hi1

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. In the setting
of `MinimalLeftStarPath`, suppose no vertex of the path is a right star, the path misses the
banister, and only `f₁a₂` joins the path to the second rung of a chosen step. Then `b₀` is adjacent
to some vertex of the path other than `f_k`. -/
theorem exists_adj_b₀_of_minimalLeftStarPath [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w)
    (hnotB : ¬ VertexComplete G fk B)
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀})
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x) (hfkb₂ : ¬ G.Adj fk b₂)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) :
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
    exact hf₁left.anticomplete y hy hadj
  have hR₁S := rung_mem_strip hr₁
  have hR₂S := rung_mem_strip hr₂
  have ha₁R₁ : a₁ ∈ R₁ := List.mem_of_mem_head? hr₁.isPathFrom.2.1
  have hb₁R₁ : b₁ ∈ R₁ := List.mem_of_mem_getLast? hr₁.isPathFrom.2.2
  have ha₂R₂ : a₂ ∈ R₂ := List.mem_of_mem_head? hr₂.isPathFrom.2.1
  have hb₂R₂ : b₂ ∈ R₂ := List.mem_of_mem_getLast? hr₂.isPathFrom.2.2
  have ha₀R₀ : a₀ ∈ R₀ := List.mem_of_mem_head? hban.isPathFrom.2.1
  have hb₀R₀ : b₀ ∈ R₀ := List.mem_of_mem_getLast? hban.isPathFrom.2.2
  have hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ :=
    formPrism_of_banister_and_step hban
      ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩
  have ha₀b₀ : a₀ ≠ b₀ := by
    intro e
    have hadj := hban.isLeftStar.complete a₁ hr₁.left_mem
    rw [e] at hadj
    exact hban.isRightStar.anticomplete a₁ (Or.inl hr₁.left_mem) hadj
  have hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
    rintro ⟨n, H, K', happ, -⟩
    exact hK4 ⟨n, H, K', happ⟩
  by_contra hcon
  push Not at hcon
  by_cases hb₀fk : G.Adj b₀ fk
  · exact false_of_adj_b₀_last hG hK4 hprism hbreaker hK hnors hdisj hfk₁ hfR₂ hFout hFeq hfpath
        hflen hf₁left hf₁uniq hattuniq hnomajor hban hAB hr₁ hr₂ hR₁R₂ hcross₁₂ hfkmem hf₁fk hR₁S
        hR₂S hb₂R₂ hb₀R₀ hform ha₀b₀ hK4' hcon hb₀fk
  · exact false_of_not_adj_b₀_last hG hK4 hprism hbreaker hK hnors hdisj hanti hfk₁ hfR₂ hFout
        hFconn hFeq hfpath hflen hf₁left hattuniq hnomajor hban hAB hAC hr₁ hr₂ hR₁R₂ hcross₁₂
        hf₁mem hfkmem hR₁S hR₂S hb₁R₁ ha₂R₂ hb₂R₂ ha₀R₀ hb₀R₀ hform ha₀b₀ hK4' hcon hb₀fk
/-- In the setting of `endgame`, suppose `b₀` sees a vertex `f_i` of the path other than `f₁`. Then
no vertex of the path other than `f₁` has a neighbour in `A`. Otherwise the path minus `f₁` attaches
to the staircase in a nonlocal way, and this gives a major vertex, a banister or a star path inside
the path. -/
private theorem not_adj_A_of_adj_b₀ [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q') {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hFout : F ⊆ (A ∪ B ∪ C)ᶜ) (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk)
    (hflen : 2 ≤ f.length) (hf₁uniq : ∀ w ∈ f, IsLeftStar G A C B w → w = f₁)
    (hnomajor : ∀ w ∈ F, ¬MajorForStaircase G A C B R₀ w) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hAB : Disjoint A B) (ha₀b₀_endgame : a₀ ≠ b₀) (hb₀R₀ : b₀ ∈ R₀) {i : ℕ} (hi : i < f.length)
    (hbi : G.Adj b₀ f[i]) (hfi_ne_f₁ : f[i]'hi ≠ f₁) : ∀ x ∈ f, x ≠ f₁ → ∀ y ∈ A, ¬ G.Adj x y := by
  classical
  intro x hxf hxf₁ y hyA hxy
  let FT : Set V := {z : V | z ∈ f ∧ z ≠ f₁}
  have hFTtail : FT = {z : V | z ∈ f.tail} := by
    ext z
    simp only [FT, Set.mem_ofPred_eq]
    rcases f with _ | ⟨c, t⟩
    · exact (hfpath.1.1 rfl).elim
    have hc : c = f₁ := by simpa using hfpath.2.1
    subst c
    have hnmem : f₁ ∉ t := (List.nodup_cons.mp hfpath.nodup).1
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
    exact connectedSet_setOf_mem_of_isPathList
      (by simpa only [List.drop_one] using
        (isPathList_drop hfpath.1 (k := 1)
            (by omega)))
  have hyatt : y ∈ attachments G FT (staircaseVertices A C B R₀) :=
    ⟨Or.inr (Or.inl (Or.inl hyA)), x, ⟨hxf, hxf₁⟩, hxy.symm⟩
  have hbatt : b₀ ∈ attachments G FT (staircaseVertices A C B R₀) :=
    ⟨Or.inl hb₀R₀, f[i]'hi, ⟨List.getElem_mem hi, hfi_ne_f₁⟩, hbi⟩
  have hFTnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G FT (staircaseVertices A C B R₀)) := by
    rintro (h | h | h | h)
    · exact hban.isRightStar.notMem (h hbatt)
    · exact hban.notMem y (h hyatt) (Or.inl (Or.inl hyA))
    · rcases h hbatt with hbA | hba
      · exact hban.isRightStar.notMem (Or.inl (Or.inl hbA))
      · exact ha₀b₀_endgame hba.symm
    · rcases h hyatt with hyB | hyb
      · exact (Set.disjoint_left.mp hAB hyA) hyB
      · exact hban.isRightStar.notMem (by rw [← hyb]; exact Or.inl (Or.inl hyA))
  rcases major_or_banister_or_star_path_of_not_local G hG hK4 hprism hbreaker
      A C B a₀ b₀ R₀ hK FT hFTout hFTconn hFTnonlocal with
    ⟨z, hz, hzmaj⟩ | ⟨p, q, Q, hQsub, hQban, -⟩ |
      ⟨p, q, Q, hQsub, hQpath, hcase⟩
  · exact hnomajor z (by rw [hFeq]; exact hz.1) hzmaj
  · have hq := hQsub q (isPathFrom_ends_mem
        hQban.isPathFrom).2
    exact hnors q hq.1 hQban.isRightStar
  · rcases hcase with ⟨hleft, -, -⟩ | ⟨hright, -, -⟩
    · have hp := hQsub p (isPathFrom_ends_mem
          hQpath).1
      exact hp.2 (hf₁uniq p hp.1 hleft)
    · have hp := hQsub p (isPathFrom_ends_mem
          hQpath).1
      exact hnors p hp.1 hright

/-- In the setting of `false_of_prefix_banister`, let `Q` be a path from `s` to `f_k` inside the
path `f₂-⋯-f_k`, where `s` is adjacent to `a₁`, `f_k` is adjacent to `b₀` and `b₁`, and the only
edges from `Q` to `b₀` and `R₁` are at its ends. Then `a₁` can be linked onto the triangle
`{b₀, b₁, f_k}` through `a₁-a₀-R₀-b₀`, `a₁-R₁-b₁` and `a₁-s-Q-f_k`. -/
private theorem vertexCanBeLinkedOntoTriangle_of_jump_path {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {F : Set V} {f : List V} {f₁ fk : V} (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀}) {a₁ : V}
    {R₁ : List V} {b₁ : V} (hFout : F ⊆ (A ∪ B ∪ C)ᶜ) (hFeq : F = {w | w ∈ f})
    (hf₁left : IsLeftStar G A C B f₁) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁) (hf₁mem : f₁ ∈ f) (ha₀R₀ : a₀ ∈ R₀) (hb₀R₀ : b₀ ∈ R₀)
    (hb₁R₁ : b₁ ∈ R₁) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₁len : 2 ≤ R₁.length) {Q : List V}
    {s : V} (hQpath : IsPathFrom G Q s fk) (hQf : ∀ x ∈ Q, x ∈ f ∧ x ≠ f₁) (hsa₁ : G.Adj s a₁)
    (hfkb₀ : G.Adj fk b₀) (hfkb₁ : G.Adj fk b₁)
    (hQcross : ∀ x ∈ Q, ∀ z, (z = b₀ ∨ z ∈ R₁) → G.Adj x z →
      (x = s ∧ (z = f₁ ∨ z = a₁)) ∨ (x = fk ∧ (z = b₀ ∨ z = b₁))) :
    VertexCanBeLinkedOntoTriangle G a₁ b₀ b₁ fk := by
  let P₁ : List V := R₁.drop 1
  have hP₁path : IsPathFrom G P₁ (R₁[1]'(by omega)) b₁ :=
    isPathFrom_drop_to_last hr₁.isPathFrom 1 (by omega)
  have hP₁mem : ∀ x ∈ P₁, x ∈ R₁ := by
    intro x hx
    exact List.mem_of_mem_drop hx
  have hP₁neA : ∀ x ∈ P₁, x ≠ a₁ := by
    intro x hx e
    obtain ⟨j, hj, hj1, hjx⟩ := (mem_drop_with_index R₁ 1).mp hx
    have hzero : R₁[0]'(by omega) = a₁ :=
      getElem_zero_of_head? hr₁.isPathFrom.2.1 (by omega)
    have : j = 0 := hr₁.isPathFrom.nodup.getElem_inj_iff.mp (by rw [hjx, e, hzero])
    omega
  refine ⟨R₀, P₁, Q, ⟨hban.isPathFrom.1, hP₁path.1, hQpath.1⟩, ⟨?_, ?_, ?_⟩,
    ⟨Or.inr hban.isPathFrom.2.2, Or.inr hP₁path.2.2, Or.inr hQpath.2.2⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x hx hxP₁
    exact hban.notMem x hx (hR₁S x (hP₁mem x hxP₁))
  · intro x hx hxQ
    exact hdisj x (hQf x hxQ).1 hx
  · intro x hx hxQ
    exact hFout (by rw [hFeq]; exact (hQf x hxQ).1) (hR₁S x (hP₁mem x hx))
  · intro x hx y hy
    constructor
    · intro hxy
      rcases (banister_rung_adj_iff hban hr₁ x hx y (hP₁mem y hy)).mp hxy with
        hleft | hright
      · exact (hP₁neA y hy hleft.2).elim
      · exact ⟨hright.1, hright.2⟩
    · intro h
      exact h.1 ▸ h.2 ▸
        (banister_rung_adj_iff hban hr₁ b₀ hb₀R₀ b₁ hb₁R₁).mpr
          (Or.inr ⟨rfl, rfl⟩)
  · intro x hx y hy
    constructor
    · intro hxy
      by_cases hxb : x = b₀
      · subst x
        rcases hQcross y hy b₀ (Or.inl rfl) hxy.symm with hc | hc
        · rcases hc.2 with e | e
          · exact (hdisj f₁ hf₁mem (e.symm ▸ hb₀R₀)).elim
          · exact (hban.isRightStar.notMem (by rw [e]; exact Or.inl (Or.inl hr₁.left_mem))).elim
        · exact ⟨rfl, hc.1⟩
      · exact (hanti (hQf y hy) ⟨hx, hxb⟩ hxy.symm).elim
    · intro h
      exact h.1 ▸ h.2 ▸ hfkb₀.symm
  · intro x hx y hy
    constructor
    · intro hxy
      have hxR₁ := hP₁mem x hx
      rcases hQcross y hy x (Or.inr hxR₁) hxy.symm with hc | hc
      · rcases hc.2 with e | e
        · exact (hf₁left.notMem (e.symm ▸ hR₁S x hxR₁)).elim
        · exact (hP₁neA x hx e).elim
      · rcases hc.2 with e | e
        · exact (hban.isRightStar.notMem (e.symm ▸ hR₁S x hxR₁)).elim
        · exact ⟨e, hc.1⟩
    · intro h
      exact h.1 ▸ h.2 ▸ hfkb₁.symm
  · exact ⟨a₀, ha₀R₀, (hban.isLeftStar.complete a₁ hr₁.left_mem).symm⟩
  · refine ⟨R₁[1]'(by omega), List.mem_of_mem_head? hP₁path.2.1, ?_⟩
    have hadj := path_adj_succ hr₁.isPathFrom.1
      (i := 0) (by omega)
    have hzero : R₁[0]'(by omega) = a₁ :=
      getElem_zero_of_head? hr₁.isPathFrom.2.1 (by omega)
    rwa [hzero] at hadj
  · exact ⟨s, List.mem_of_mem_head? hQpath.2.1, hsa₁.symm⟩

/-- A step of `exists_jump_path_of_prefix_banister`: a set `X` of attachments that contains a
vertex `x₁ ≠ a₁` of `R₁` and a vertex `y` of both `f` and `R₀'` is not local for the prism. -/
private theorem not_localForPrism_of_mem {G : SimpleGraph V} {A C B : Set V}
    {f R₀ R₀' R₁ R₂ : List V} {f₁ a₁ a₂ b₀ b₁ b₂ x₁ y : V} {X : Set V} (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hfout : ∀ w ∈ f, w ∉ A ∪ B ∪ C) (hf₁left : IsLeftStar G A C B f₁)
    (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂) (hb₀R₀ : b₀ ∈ R₀) (hb₁R₁ : b₁ ∈ R₁) (ha₂R₂ : a₂ ∈ R₂)
    (hb₂R₂ : b₂ ∈ R₂) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C)
    (hR₀'out : ∀ x ∈ R₀', x ∉ A ∪ B ∪ C) (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁) (hx₁X : x₁ ∈ X)
    (hyf : y ∈ f) (hyR₀' : y ∈ R₀') (hyX : y ∈ X) :
    ¬ LocalForPrism ![f₁, a₁, a₂] ![b₀, b₁, b₂] R₀' R₁ R₂ X := by
  rintro (h | h | h | h | h)
  · exact hR₀'out x₁ (h hx₁X) (hR₁S x₁ hx₁R₁)
  · exact hR₀'out y hyR₀' (hR₁S y (h hyX))
  · exact hR₁R₂ x₁ hx₁R₁ (h hx₁X)
  · have hx := h hx₁X
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e
    · exact hf₁left.notMem (e ▸ hR₁S x₁ hx₁R₁)
    · exact hx₁ne e
    · exact hR₁R₂ x₁ hx₁R₁ (e ▸ ha₂R₂)
  · have hx := h hyX
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e
    · exact hdisj y hyf (e ▸ hb₀R₀)
    · exact hfout y hyf (e ▸ hR₁S b₁ hb₁R₁)
    · exact hfout y hyf (e ▸ hR₂S b₂ hb₂R₂)

/-- In the setting of `false_of_prefix_banister`, the rest `f_{i+1}-⋯-f_k` of the path attaches to
the prism in a nonlocal way and has no major vertex, so it contains a path `Q` from a common
neighbour `s` of `f₁` and `a₁` to `f_k`, whose only edges to the prism are at its ends. -/
private theorem exists_jump_path_of_prefix_banister [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {F : Set V} {f : List V} {f₁ fk : V} (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀}) {a₁ : V}
    {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V} (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hf₁left : IsLeftStar G A C B f₁) (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂) (hb₀R₀ : b₀ ∈ R₀) (hb₁R₁ : b₁ ∈ R₁) (ha₂R₂ : a₂ ∈ R₂)
    (hb₂R₂ : b₂ ∈ R₂) (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C)
    (hlast : f[f.length - 1]'(by omega) = fk) {i : ℕ} (hi : i < f.length)
    (hilast : i < f.length - 1) (hR₀'out : ∀ x ∈ (f.take (i + 1) ++ [b₀]), x ∉ A ∪ B ∪ C)
    (hform' : FormPrism G ![f₁, a₁, a₂] ![b₀, b₁, b₂] (f.take (i + 1) ++ [b₀]) R₁ R₂) :
    ∃ (Q : List V) (s : V), IsPathFrom G Q s fk ∧ s ≠ fk ∧ (∀ x ∈ Q, x ∈ f ∧ x ≠ f₁) ∧
      G.Adj s a₁ ∧ G.Adj fk b₀ ∧ G.Adj fk b₁ ∧ ∀ x ∈ Q, ∀ z, (z = b₀ ∨ z ∈ R₁) → G.Adj x z →
        (x = s ∧ (z = f₁ ∨ z = a₁)) ∨ (x = fk ∧ (z = b₀ ∨ z = b₁)) := by
  classical
  set L : List V := f.take (i + 1)
  set R₀' := L ++ [b₀]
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
      getElem_zero_of_head? hfpath.2.1 (by omega)
    have : j = 0 := hfpath.nodup.getElem_inj_iff.mp (by rw [hjx, e, hzero])
    omega
  have hFTconn : ConnectedSet G FT :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_drop hfpath.1 (k := i + 1) hiNext)
  have hFTKP : FT ⊆ KPᶜ := by
    intro x hx
    simp only [KP]
    rintro ((hxR₀' | hxR₁) | hxR₂)
    · rcases List.mem_append.mp hxR₀' with hxL | hxb
      · obtain ⟨j, hj, hij, hjx⟩ := hFTindex x hx
        obtain ⟨r, hrmin, hrx⟩ := List.mem_take_iff_getElem.mp hxL
        have hr : r < f.length := by omega
        have hre : j = r := hfpath.nodup.getElem_inj_iff.mp (hjx.trans hrx.symm)
        omega
      · have ex : x = b₀ := by simpa using hxb
        exact hdisj x (hFTmem x hx) (ex ▸ hb₀R₀)
    · exact hFout (by rw [hFeq]; exact hFTmem x hx) (hR₁S x hxR₁)
    · exact hFout (by rw [hFeq]; exact hFTmem x hx) (hR₂S x hxR₂)
  have hnoR₂ : ∀ x ∈ FT, ∀ y ∈ R₂, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hc := (hfR₂ x (hFTmem x hx) y hy).mp hxy
    exact hFTneF₁ x hx hc.1
  have hfiL : f[i]'hi ∈ L := by
    apply List.mem_take_iff_getElem.mpr
    exact ⟨i, by omega, rfl⟩
  have hfiR₀' : f[i]'hi ∈ R₀' := by
    exact List.mem_append_left _ hfiL
  have hnextFT : f[i + 1]'hiNext ∈ FT := by
    exact (mem_drop_with_index f (i + 1)).mpr ⟨i + 1, hiNext, le_rfl, rfl⟩
  have hadjNext : G.Adj (f[i]'hi) (f[i + 1]'hiNext) :=
    path_adj_succ hfpath.1 hiNext
  have hfiAtt : f[i]'hi ∈ attachments G FT KP := by
    refine ⟨?_, f[i + 1]'hiNext, hnextFT, hadjNext⟩
    exact Or.inl (Or.inl hfiR₀')
  obtain ⟨x₁, hx₁R₁, hx₁ne, hfkx₁⟩ := hfk₁
  have hfkFT : fk ∈ FT := by
    apply (mem_drop_with_index f (i + 1)).mpr
    exact ⟨f.length - 1, by omega, by omega, hlast⟩
  have hx₁Att : x₁ ∈ attachments G FT KP :=
    ⟨Or.inl (Or.inr hx₁R₁), fk, hfkFT, hfkx₁.symm⟩
  have hnonlocal : ¬ LocalForPrism ![f₁, a₁, a₂] ![b₀, b₁, b₂] R₀' R₁ R₂ (attachments G FT KP) :=
    not_localForPrism_of_mem hdisj (fun w hw => hFout (by rw [hFeq]; exact hw)) hf₁left hR₁R₂
      hb₀R₀ hb₁R₁ ha₂R₂ hb₂R₂ hR₁S hR₂S hR₀'out hx₁R₁ hx₁ne hx₁Att (List.getElem_mem hi) hfiR₀'
      hfiAtt
  have hnoAttR₂ : ∀ y ∈ attachments G FT KP, y ∉ R₂ := by
    rintro y ⟨-, x, hx, hyx⟩ hyR₂
    exact hnoR₂ x hx y hyR₂ hyx.symm
  have hPrismMajor : ∀ x ∈ FT,
      ¬ MajorForPrism G ![f₁, a₁, a₂] ![b₀, b₁, b₂] x := by
    exact not_major_of_no_attachment_in_third G hG
      ![f₁, a₁, a₂] ![b₀, b₁, b₂] ![R₀', R₁, R₂] KP FT
      hform' rfl hFTKP
      (by intro hev; exact (hprism ⟨_, _, _, _, _, hev⟩).elim) hnoAttR₂
  obtain ⟨Q, s, t, hQpath, hQlen, hQFT, hsf₁, hsa₁, htb₀, htb₁, hQcross⟩ :=
    exists_jump_path_of_prism hG hK4 ![f₁, a₁, a₂] ![b₀, b₁, b₂]
      ![R₀', R₁, R₂] KP FT hform' rfl hFTKP hFTconn hnonlocal hPrismMajor hnoR₂
  have hsf₁' : G.Adj s f₁ := by simpa using hsf₁
  have hsa₁' : G.Adj s a₁ := by simpa using hsa₁
  have htb₀' : G.Adj t b₀ := by simpa using htb₀
  have htb₁' : G.Adj t b₁ := by simpa using htb₁
  have hQcross' : ∀ x ∈ Q, ∀ z ∈ KP, G.Adj x z →
      (x = s ∧ (z = f₁ ∨ z = a₁)) ∨ (x = t ∧ (z = b₀ ∨ z = b₁)) := by
    simpa using hQcross
  have htQ : t ∈ Q := List.mem_of_mem_getLast? hQpath.2.2
  have htFT := hQFT t htQ
  have htf : t ∈ f := hFTmem t htFT
  have htfk : t = fk :=
    hattuniq t htf ⟨b₁, Or.inl hr₁.right_mem, htb₁'⟩
  have hst : s ≠ t := by
    apply isPathFrom_ends_ne hQpath
    simp only [pathLength]
    omega
  refine ⟨Q, s, htfk ▸ hQpath, htfk ▸ hst,
    fun x hx => ⟨hFTmem x (hQFT x hx), hFTneF₁ x (hQFT x hx)⟩, hsa₁', htfk ▸ htb₀', htfk ▸ htb₁',
    fun x hx z hz hxz => htfk ▸ hQcross' x hx z ?_ hxz⟩
  rcases hz with rfl | hz
  · exact Or.inl (Or.inl (List.mem_append_right L (by simp)))
  · exact Or.inl (Or.inr hz)

/-- The end of `endgame`. The path `f₁-⋯-f_i-b₀` is a new banister, and it forms a prism with the
two rungs of the step. The rest of the path attaches to this prism in a nonlocal way. This gives a
path from a common neighbour of `f₁` and `a₁` to `f_k`, so `a₁` can be linked onto the triangle
`{b₀, b₁, f_k}`. This is impossible in a Berge graph. -/
private theorem false_of_prefix_banister [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {F : Set V} {f : List V} {f₁ fk : V} (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀}) {a₁ : V}
    {R₁ : List V} {b₁ a₂ : V} {R₂ : List V} {b₂ : V} (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂))) (hFout : F ⊆ (A ∪ B ∪ C)ᶜ)
    (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk) (hflen : 2 ≤ f.length)
    (hf₁left : IsLeftStar G A C B f₁) (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hAB : Disjoint A B) (hr₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hR₁R₂ : ∀ v ∈ R₁, v ∉ R₂) (hf₁mem : f₁ ∈ f) (ha₀R₀ : a₀ ∈ R₀) (hb₀R₀ : b₀ ∈ R₀)
    (ha₁R₁ : a₁ ∈ R₁) (hb₁R₁ : b₁ ∈ R₁) (ha₂R₂ : a₂ ∈ R₂) (hb₂R₂ : b₂ ∈ R₂)
    (hR₁S : ∀ z ∈ R₁, z ∈ A ∪ B ∪ C) (hR₂S : ∀ z ∈ R₂, z ∈ A ∪ B ∪ C)
    (hlast : f[f.length - 1]'(by omega) = fk) {i : ℕ} (hi : i < f.length)
    (hilast : i < f.length - 1) (hR₀'out : ∀ x ∈ (f.take (i + 1) ++ [b₀]), x ∉ A ∪ B ∪ C)
    (hform' : FormPrism G ![f₁, a₁, a₂] ![b₀, b₁, b₂] (f.take (i + 1) ++ [b₀]) R₁ R₂) : False := by
  obtain ⟨Q, s, hQpath, hsfk, hQf, hsa₁, hfkb₀, hfkb₁, hQcross⟩ :=
    exists_jump_path_of_prefix_banister hG hK4 hprism hdisj hanti hfk₁ hfR₂ hFout hFeq hfpath
      hflen hf₁left hattuniq hban hr₁ hR₁R₂ hb₀R₀ hb₁R₁ ha₂R₂ hb₂R₂ hR₁S hR₂S hlast hi hilast
      hR₀'out hform'
  have hfkNoa₁ : ¬ G.Adj a₁ fk := by
    intro hafk
    rcases hQcross fk (List.mem_of_mem_getLast? hQpath.2.2) a₁ (Or.inr ha₁R₁) hafk.symm with
      hc | hc
    · exact hsfk hc.1.symm
    · rcases hc.2 with e | e
      · exact hban.isRightStar.notMem (by rw [← e]; exact Or.inl (Or.inl hr₁.left_mem))
      · exact (Set.disjoint_left.mp hAB hr₁.left_mem) (e ▸ hr₁.right_mem)
  have hR₁len : 2 ≤ R₁.length := by
    simpa using (formPrism_two_le_length (R := ![f.take (i + 1) ++ [b₀], R₁, R₂]) hform' 1)
  have hlink := vertexCanBeLinkedOntoTriangle_of_jump_path hdisj hanti hFout hFeq hf₁left hban hr₁
    hf₁mem ha₀R₀ hb₀R₀ hb₁R₁ hR₁S hR₁len hQpath hQf hsa₁ hfkb₀ hfkb₁ hQcross
  rcases adj_two_of_linked_onto_triangle G hG a₁ b₀ b₁ fk hlink with
    ⟨ha₁b₀, -⟩ | ⟨ha₁b₀, -⟩ | ⟨-, ha₁fk⟩
  · exact hban.isRightStar.anticomplete a₁ (Or.inl hr₁.left_mem) ha₁b₀.symm
  · exact hban.isRightStar.anticomplete a₁ (Or.inl hr₁.left_mem) ha₁b₀.symm
  · exact hfkNoa₁ ha₁fk

/-- In the setting of `endgame`, let `f_i` be the first vertex of the path adjacent to `b₀`, with
`i < k`. Then `f₁-⋯-f_i-b₀` is a banister. It is a path because `b₀` sees no earlier `f_j`. Its
interior has no neighbour in `A` by `not_adj_A_of_adj_b₀`, and none in `B ∪ C` because only `f_k`
has such neighbours. -/
private theorem isBanister_prefix [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q') {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} {f : List V}
    {f₁ fk : V} (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hFout : F ⊆ (A ∪ B ∪ C)ᶜ) (hFeq : F = {w | w ∈ f}) (hfpath : IsPathFrom G f f₁ fk)
    (hflen : 2 ≤ f.length) (hf₁left : IsLeftStar G A C B f₁)
    (hf₁uniq : ∀ w ∈ f, IsLeftStar G A C B w → w = f₁)
    (hattuniq : ∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)
    (hnomajor : ∀ w ∈ F, ¬MajorForStaircase G A C B R₀ w) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hAB : Disjoint A B) (ha₀b₀ : a₀ ≠ b₀) (hb₀R₀ : b₀ ∈ R₀)
    (hlast : f[f.length - 1]'(by omega) = fk) {i : ℕ} (hi : i < f.length)
    (hilast : i < f.length - 1) (hbi : G.Adj b₀ f[i])
    (himin : ∀ (j : ℕ) (hj : j < f.length), j < i → ¬ G.Adj b₀ (f[j]'hj)) :
    IsBanister G A C B f₁ (f.take (i + 1) ++ [b₀]) b₀ := by
  have hLpath : IsPathFrom G (f.take (i + 1)) f₁ (f[i]'hi) := isPathFrom_take_to_index hfpath i hi
  have hLmem : ∀ x ∈ f.take (i + 1), x ∈ f := fun x hx => List.mem_of_mem_take hx
  have hLnefk : ∀ x ∈ f.take (i + 1), x ≠ fk := by
    intro x hx e
    obtain ⟨j, hjmin, hjx⟩ := List.mem_take_iff_getElem.mp hx
    have hji : j = f.length - 1 := hfpath.nodup.getElem_inj_iff.mp (by rw [hjx, e, hlast])
    omega
  have hb₀notL : b₀ ∉ f.take (i + 1) := fun hbL => hdisj b₀ (hLmem b₀ hbL) hb₀R₀
  have hb₀onlyLastL : ∀ x ∈ f.take (i + 1), x ≠ f[i]'hi → ¬ G.Adj b₀ x := by
    intro x hx hxlast hbx
    obtain ⟨j, hjmin, hjx⟩ := List.mem_take_iff_getElem.mp hx
    have hj : j < f.length := by omega
    have hji : j ≠ i := by
      intro e
      exact hxlast (by rw [← hjx]; exact getElem_eq_getElem_of_eq f hj hi e)
    exact himin j hj (by omega) (hjx ▸ hbx)
  have hpath : IsPathFrom G (f.take (i + 1) ++ [b₀]) f₁ b₀ :=
    isPathFrom_concat hLpath hbi hb₀notL hb₀onlyLastL
  have hantiA : ∀ x ∈ f.take (i + 1), x ≠ f₁ → ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx hxf₁ y hyA
    by_cases hi0 : i = 0
    · obtain ⟨j, hjmin, hjx⟩ := List.mem_take_iff_getElem.mp hx
      have hzero : f[0]'(by omega) = f₁ := getElem_zero_of_head? hfpath.2.1 (by omega)
      exact (hxf₁ (by
        rw [← hjx]
        exact (getElem_eq_getElem_of_eq f (by omega) (by omega) (by omega)).trans hzero)).elim
    · have hfi_ne_f₁ : f[i]'hi ≠ f₁ := by
        intro he
        have hzero : f[0]'(by omega) = f₁ := getElem_zero_of_head? hfpath.2.1 (by omega)
        have : i = 0 := hfpath.nodup.getElem_inj_iff.mp (he.trans hzero.symm)
        omega
      exact not_adj_A_of_adj_b₀ hG hK4 hprism hbreaker hK hnors hdisj hFout hFeq hfpath hflen
        hf₁uniq hnomajor hban hAB ha₀b₀ hb₀R₀ hi hbi hfi_ne_f₁ x (hLmem x hx) hxf₁ y hyA
  refine ⟨hpath, ?_, hf₁left, hban.isRightStar, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hxL | hxB
    · exact hFout (by rw [hFeq]; exact hLmem x hxL)
    · have ex : x = b₀ := by simpa using hxB
      exact ex ▸ hban.isRightStar.notMem
  · intro x hx y hy
    have hxdata := (mem_interior_iff_of_pathFrom hpath).mp hx
    rcases List.mem_append.mp hxdata.1 with hxL | hxB
    · rcases hy with (hyA | hyB) | hyC
      · exact hantiA x hxL hxdata.2.1 y hyA
      · exact fun hxy => hLnefk x hxL (hattuniq x (hLmem x hxL) ⟨y, Or.inl hyB, hxy⟩)
      · exact fun hxy => hLnefk x hxL (hattuniq x (hLmem x hxL) ⟨y, Or.inr hyC, hxy⟩)
    · exact (hxdata.2.2 (by simpa using hxB)).elim

/-- A banister `a₀-R₀-b₀` and a step `a₁-R₁-b₁, a₂-R₂-b₂` form a prism with the banister as its
first path. This is `formPrism_of_banister_and_step` with the paths reordered. -/
private theorem formPrism_of_banister_first {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hp := formPrism_perm (a := ![a₁, a₂, a₀]) (b := ![b₁, b₂, b₀]) (R := ![R₁, R₂, R₀])
    (formPrism_of_banister_and_step hban hstep) σ
  have haeq : (fun j => ![a₁, a₂, a₀] (σ j)) = ![a₀, a₁, a₂] := by
    funext j; fin_cases j <;> rfl
  have hbeq : (fun j => ![b₁, b₂, b₀] (σ j)) = ![b₀, b₁, b₂] := by
    funext j; fin_cases j <;> rfl
  have hReq : (fun j => ![R₁, R₂, R₀] (σ j)) = ![R₀, R₁, R₂] := by
    funext j; fin_cases j <;> rfl
  rw [haeq, hbeq, hReq] at hp
  exact hp

/-- The last case is impossible. Choose `i ≥ 1` minimum such that `b₀` is adjacent to `f_i`. Then
`a₁` can be linked onto the triangle `{b₀, b₁, f_k}` through `a₁ a₀ R₀ b₀`, `a₁ R₁ b₁` and
`a₁ f₂ … f_k`. This cannot happen in a Berge graph, by statement 2.4 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
private theorem endgame [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w)
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀})
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x)
    (hfR₂ : ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂)))
    (hb₀_other : ∃ w ∈ f, w ≠ fk ∧ G.Adj b₀ w) :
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
    exact hf₁left.anticomplete x
      (mem_far_side_of_mem_rung hr₁ hx hxne) (e ▸ hfkx)
  have ha₀b₀_endgame : a₀ ≠ b₀ := by
    intro e
    have hadj := hban.isLeftStar.complete a₁ hr₁.left_mem
    rw [e] at hadj
    exact hban.isRightStar.anticomplete a₁ (Or.inl hr₁.left_mem) hadj
  have ha₀R₀ : a₀ ∈ R₀ := List.mem_of_mem_head? hban.isPathFrom.2.1
  have hb₀R₀ : b₀ ∈ R₀ := List.mem_of_mem_getLast? hban.isPathFrom.2.2
  have ha₁R₁ : a₁ ∈ R₁ := List.mem_of_mem_head? hr₁.isPathFrom.2.1
  have hb₁R₁ : b₁ ∈ R₁ := List.mem_of_mem_getLast? hr₁.isPathFrom.2.2
  have ha₂R₂ : a₂ ∈ R₂ := List.mem_of_mem_head? hr₂.isPathFrom.2.1
  have hb₂R₂ : b₂ ∈ R₂ := List.mem_of_mem_getLast? hr₂.isPathFrom.2.2
  have hR₁S := rung_mem_strip hr₁
  have hR₂S := rung_mem_strip hr₂
  obtain ⟨w₀, hw₀f, hw₀ne, hb₀w₀⟩ := hb₀_other
  obtain ⟨k₀, hk₀, hk₀w⟩ := List.mem_iff_getElem.mp hw₀f
  have hlast : f[f.length - 1]'(by omega) = fk :=
    getElem_last_of_getLast? hfpath.2.2 (by omega)
  have hk₀last : k₀ < f.length - 1 := by
    by_contra hc
    have he : k₀ = f.length - 1 := by omega
    apply hw₀ne
    rw [← hk₀w, getElem_eq_getElem_of_eq f hk₀ (by omega) he, hlast]
  have hk₀adj : G.Adj b₀ (f[k₀]'hk₀) := hk₀w ▸ hb₀w₀
  obtain ⟨i, hi, hbi, himin⟩ := exists_min_adj_on_list b₀ f k₀ hk₀ hk₀adj
  have hilast : i < f.length - 1 := by
    by_contra hc
    have hklt : k₀ < i := by omega
    exact himin k₀ hk₀ hklt hk₀adj
  have hban' := isBanister_prefix hG hK4 hprism hbreaker hK hnors hdisj hFout hFeq hfpath hflen
    hf₁left hf₁uniq hattuniq hnomajor hban hAB ha₀b₀_endgame hb₀R₀ hlast hi hilast hbi himin
  have hstep' : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ :=
    ⟨hr₁, hr₂, hR₁R₂, hcross₁₂⟩
  have hform' : FormPrism G ![f₁, a₁, a₂] ![b₀, b₁, b₂] (f.take (i + 1) ++ [b₀]) R₁ R₂ :=
    formPrism_of_banister_first hban' hstep'
  exact false_of_prefix_banister hG hK4 hprism hdisj hanti hfk₁ hfR₂ hFout hFeq hfpath hflen
      hf₁left hattuniq hban hAB hr₁ hR₁R₂ hf₁mem ha₀R₀ hb₀R₀ ha₁R₁ hb₁R₁ ha₂R₂ hb₂R₂ hR₁S hR₂S hlast
      hi hilast hban'.notMem hform'

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. For a maximal
staircase, in the setting of `MinimalLeftStarPath`, the set `F` contains a banister. -/
theorem exists_banister_of_minimalLeftStarPath [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk) :
    ∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v := by
  classical
  have := Fintype.ofFinite V
  -- a banister vertex, or no right star on the path
  rcases exists_banister_or_no_rightStar G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk
      hS with
    hban | ⟨hnors, hnotB⟩
  · exact hban
  -- the path misses the banister and sees only `b₀` on it
  obtain ⟨hdisj, hanti⟩ :=
    path_disjoint_anticomplete_banister G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS
        hnors
  -- the step `a₁-R₁-b₁, a₂-R₂-b₂`
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hfk₁, hfkb₂⟩ :=
    exists_step_of_not_vertexComplete_B G A C B a₀ b₀ R₀ hK F f f₁ fk hS hnotB
  -- adjacency to the second rung
  have hfR₂ :=
    adj_second_rung_iff_of_minimalLeftStarPath G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk
        hS hnors hdisj hanti
      a₁ R₁ b₁ a₂ R₂ b₂ hstep hfk₁ hfkb₂
  -- a neighbour of `b₀`
  have hb₀_other :=
    exists_adj_b₀_of_minimalLeftStarPath G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS
        hnors hnotB hdisj hanti
      a₁ R₁ b₁ a₂ R₂ b₂ hstep hfk₁ hfkb₂ hfR₂
  -- the remaining case is impossible
  exact absurd
    (endgame G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK F f f₁ fk hS hnors hdisj hanti
      a₁ R₁ b₁ a₂ R₂ b₂ hstep hfk₁ hfR₂ hb₀_other)
    not_false

end PaperLib.PerfectGraph
