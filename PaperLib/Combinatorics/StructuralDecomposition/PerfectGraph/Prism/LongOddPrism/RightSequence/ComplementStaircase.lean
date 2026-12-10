/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# A staircase in the complement

When the middle class of a step-connected strip is empty, every old rung is an edge. Two adjacent
vertices anticomplete to the strip turn every such edge into a step of a strip in the complement.
This gives the staircase of the complement used when the trajectory is long.

## Main results

* `stepConnected_compl_adjoin_pair`: a step-connected strip of the complement
* `staircase_compl_of_outer_path`: the staircase of the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
private theorem step_symm {G : SimpleGraph V} {A C B : Set V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ := by
  classical
  refine ⟨h.rung₂, h.rung₁, ?_, ?_⟩
  · intro z hz₂ hz₁
    exact h.disjoint z hz₁ hz₂
  · intro u hu v hv
    rw [G.adj_comm, h.adj_iff v hv u hu]
    tauto

omit [Fintype V] [DecidableEq V] in
private theorem rung_edge_of_empty
    {G : SimpleGraph V} {A B : Set V} {a b : V} {P : List V}
    (hAB : Disjoint A B) (hP : IsRungOfStrip G A (∅ : Set V) B a P b) :
    G.Adj a b := by
  have hab : a ≠ b := fun he =>
    Set.disjoint_left.mp hAB hP.left_mem (he ▸ hP.right_mem)
  have hlen : pathLength P = 1 := by
    by_contra hne
    have hpos : 0 < P.length := path_length_pos hP.isPathFrom.1
    have htwo : 2 ≤ pathLength P := by
      have hzero : pathLength P ≠ 0 := by
        intro hz
        have hL : P.length = 1 := by
          rw [pathLength.eq_1] at hz
          omega
        have ha : P[0]'hpos = a :=
          getElem_zero_of_head? hP.isPathFrom.2.1 hpos
        have hb : P[P.length - 1]'(by omega) = b :=
          getElem_last_of_getLast? hP.isPathFrom.2.2 hpos
        apply hab
        rw [← ha, ← hb]
        congr 1
        omega
      omega
    have hL3 : 3 ≤ P.length := by
      rw [pathLength.eq_1] at htwo
      omega
    have hm := hP.interior_mem (P[1]'(by omega))
      (getElem_mem_interior hP.isPathFrom.1 (by omega) (by omega) (by omega))
    exact Set.notMem_empty _ hm
  exact isPathFrom_ends_adj_of_length_one hP.isPathFrom hlen

omit [DecidableEq V] [Fintype V] in
/-- Each edge `a b` between `A` and `B` yields a step `b-[b,y]-y`, `x-[x,a]-a` in the complement
strip `(B ∪ {x}, ∅, A ∪ {y})`. -/
private theorem step_compl_of_edge
    {G : SimpleGraph V} {A B : Set V} {x y a b : V}
    (hAB : Disjoint A B)
    (hxout : x ∉ A ∪ B) (hyout : y ∉ A ∪ B)
    (hxy : G.Adj x y)
    (hxanti : VertexAnticomplete G x (A ∪ B))
    (hyanti : VertexAnticomplete G y (A ∪ B))
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    IsStep Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) b [b, y] y x [x, a] a := by
  have hxA : x ∉ A := fun h => hxout (Or.inl h)
  have hxB : x ∉ B := fun h => hxout (Or.inr h)
  have hyA : y ∉ A := fun h => hyout (Or.inl h)
  have hyB : y ∉ B := fun h => hyout (Or.inr h)
  have hxyne : x ≠ y := hxy.ne
  have hb_y : Gᶜ.Adj b y :=
    (G.compl_adj b y).mpr ⟨fun he => hyB (he.symm ▸ hb), fun h => hyanti b (Or.inr hb) h.symm⟩
  have hx_a : Gᶜ.Adj x a :=
    (G.compl_adj x a).mpr ⟨fun he => hxA (he ▸ ha), hxanti a (Or.inl ha)⟩
  have hb_x : Gᶜ.Adj b x :=
    (G.compl_adj b x).mpr ⟨fun he => hxB (he.symm ▸ hb), fun h => hxanti b (Or.inr hb) h.symm⟩
  have hy_a : Gᶜ.Adj y a :=
    (G.compl_adj y a).mpr ⟨fun he => hyA (he ▸ ha), hyanti a (Or.inl ha)⟩
  have hba : b ≠ a := fun he => Set.disjoint_left.mp hAB (he.symm ▸ ha) hb
  have hbneY : b ≠ y := fun he => hyB (he.symm ▸ hb)
  have hxneA : x ≠ a := fun he => hxA (he ▸ ha)
  have hr1 : IsRungOfStrip Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) b [b, y] y := by
    refine ⟨⟨isPathList_pair hb_y, rfl, by simp⟩, Or.inl hb, Or.inr rfl, ?_, ?_, ?_⟩
    · intro z hz hzL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rfl
      · rcases hzL with hyB' | hyx
        · exact absurd hyB' hyB
        · exact absurd hyx hxyne.symm
    · intro z hz hzR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rcases hzR with hbA | hby
        · exact absurd hbA (Set.disjoint_right.mp hAB hb)
        · exact absurd hby hbneY
      · rfl
    · simp [interior]
  have hr2 : IsRungOfStrip Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) x [x, a] a := by
    refine ⟨⟨isPathList_pair hx_a, rfl, by simp⟩, Or.inr rfl, Or.inl ha, ?_, ?_, ?_⟩
    · intro z hz hzL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rfl
      · rcases hzL with haB | hax
        · exact absurd haB (Set.disjoint_left.mp hAB ha)
        · exact absurd hax hxneA.symm
    · intro z hz hzR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rcases hzR with hxA' | hxy'
        · exact absurd hxA' hxA
        · exact absurd hxy' hxyne
      · rfl
    · simp [interior]
  refine ⟨hr1, hr2, ?_, ?_⟩
  · intro z hz1 hz2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · exact hxB hb
    · exact hba rfl
    · exact hxyne.symm rfl
    · exact hyA ha
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact iff_of_true hb_x (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false
        (by rw [SimpleGraph.compl_adj]; exact fun h => h.2 hab.symm)
        (fun h => h.elim (fun ⟨_, h⟩ => hxneA h.symm) (fun ⟨h, _⟩ => hbneY h))
    · exact iff_of_false
        (by rw [SimpleGraph.compl_adj]; exact fun h => h.2 hxy.symm)
        (fun h => h.elim (fun ⟨h, _⟩ => hbneY h.symm) (fun ⟨_, h⟩ => hxneA h))
    · exact iff_of_true hy_a (Or.inr ⟨rfl, rfl⟩)

omit [DecidableEq V] [Fintype V] in
/-- If the middle class is empty and `x, y` are adjacent vertices off the strip, both anticomplete
to `A ∪ B`, then adding `x` to `B` and `y` to `A` gives a step-connected strip of the complement. -/
theorem stepConnected_compl_adjoin_pair [Finite V]
    (G : SimpleGraph V) (A B : Set V) (x y : V)
    (hS : StepConnected G A (∅ : Set V) B)
    (hxout : x ∉ A ∪ B) (hyout : y ∉ A ∪ B)
    (hxy : G.Adj x y)
    (hxanti : VertexAnticomplete G x (A ∪ B))
    (hyanti : VertexAnticomplete G y (A ∪ B)) :
    StepConnected Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) := by
  have := Fintype.ofFinite V
  classical
  have hAB : Disjoint A B := hS.disjoint.1
  have hxA : x ∉ A := fun h => hxout (Or.inl h)
  have hyB : y ∉ B := fun h => hyout (Or.inr h)
  have hxyne : x ≠ y := hxy.ne
  have rung_for_A : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b := by
    intro a ha
    obtain ⟨a', P, b, hP, haP⟩ := hS.exists_rung a (Or.inl (Or.inl ha))
    have haa : a = a' := hP.eq_left a haP ha
    subst a'
    exact ⟨b, hP.right_mem, rung_edge_of_empty hAB hP⟩
  have rung_for_B : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b := by
    intro b hb
    obtain ⟨a, P, b', hP, hbP⟩ := hS.exists_rung b (Or.inl (Or.inr hb))
    have hbb : b = b' := hP.eq_right b hbP hb
    subst b'
    exact ⟨a, hP.left_mem, rung_edge_of_empty hAB hP⟩
  have new_step (a b : V) (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :=
    step_compl_of_edge hAB hxout hyout hxy hxanti hyanti ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, Set.disjoint_empty _, Set.disjoint_empty _⟩
    exact Set.disjoint_left.mpr fun z hzL hzR => by
      rcases hzL with hzB | hzx <;> rcases hzR with hzA | hzy
      · exact Set.disjoint_right.mp hAB hzB hzA
      · exact hyB (hzy ▸ hzB)
      · exact hxA (hzx ▸ hzA)
      · exact hxyne (hzx.symm.trans hzy)
  · exact ⟨⟨x, Or.inr rfl⟩, ⟨y, Or.inr rfl⟩⟩
  · intro z hz
    rcases hz with ((hzB | hzx) | (hzA | hzy)) | hz0
    · obtain ⟨a, ha, hab⟩ := rung_for_B z hzB
      exact ⟨z, [z, y], y, (new_step a z ha hzB hab).rung₁, by simp⟩
    · subst z
      obtain ⟨a, ha⟩ := hS.nonempty.1
      obtain ⟨b, hb, hab⟩ := rung_for_A a ha
      exact ⟨x, [x, a], a, (new_step a b ha hb hab).rung₂, by simp⟩
    · obtain ⟨b, hb, hab⟩ := rung_for_A z hzA
      exact ⟨x, [x, z], z, (new_step z b hzA hb hab).rung₂, by simp⟩
    · subst z
      obtain ⟨b, hb⟩ := hS.nonempty.2
      obtain ⟨a, ha, hab⟩ := rung_for_B b hb
      exact ⟨b, [b, y], y, (new_step a b ha hb hab).rung₁, by simp⟩
    · exact absurd hz0 (Set.notMem_empty z)
  · intro z hz
    rcases hz with ((hzB | hzx) | (hzA | hzy)) | hz0
    · obtain ⟨a, ha, hab⟩ := rung_for_B z hzB
      exact ⟨z, [z, y], y, x, [x, a], a, new_step a z ha hzB hab, Or.inl (by simp)⟩
    · subst z
      obtain ⟨a, ha⟩ := hS.nonempty.1
      obtain ⟨b, hb, hab⟩ := rung_for_A a ha
      exact ⟨b, [b, y], y, x, [x, a], a, new_step a b ha hb hab, Or.inr (by simp)⟩
    · obtain ⟨b, hb, hab⟩ := rung_for_A z hzA
      exact ⟨b, [b, y], y, x, [x, z], z, new_step z b hzA hb hab, Or.inr (by simp)⟩
    · subst z
      obtain ⟨b, hb⟩ := hS.nonempty.2
      obtain ⟨a, ha, hab⟩ := rung_for_B b hb
      exact ⟨b, [b, y], y, x, [x, a], a, new_step a b ha hb hab, Or.inl (by simp)⟩
    · exact absurd hz0 (Set.notMem_empty z)
  · intro X Y hXY hdis hX hY
    rcases hXY with hL | hR
    · by_cases hxX : x ∈ X
      · obtain ⟨b, hbY⟩ := hY
        have hbL : b ∈ B ∪ {x} := by rw [← hL]; exact Or.inr hbY
        have hbB : b ∈ B := hbL.resolve_right (fun he =>
          Set.disjoint_left.mp hdis hxX (he ▸ hbY))
        obtain ⟨a, ha, hab⟩ := rung_for_B b hbB
        exact ⟨x, [x, a], a, b, [b, y], y,
          step_symm (new_step a b ha hbB hab), Or.inl hxX, Or.inl hbY⟩
      · have hxXY : x ∈ X ∪ Y := by rw [hL]; exact Or.inr rfl
        have hxY : x ∈ Y := hxXY.resolve_left hxX
        obtain ⟨b, hbX⟩ := hX
        have hbL : b ∈ B ∪ {x} := by rw [← hL]; exact Or.inl hbX
        have hbB : b ∈ B := hbL.resolve_right (fun he => hxX (he ▸ hbX))
        obtain ⟨a, ha, hab⟩ := rung_for_B b hbB
        exact ⟨b, [b, y], y, x, [x, a], a, new_step a b ha hbB hab, Or.inl hbX, Or.inl hxY⟩
    · by_cases hyX : y ∈ X
      · obtain ⟨a, haY⟩ := hY
        have haR : a ∈ A ∪ {y} := by rw [← hR]; exact Or.inr haY
        have haA : a ∈ A := haR.resolve_right (fun he =>
          Set.disjoint_left.mp hdis hyX (he ▸ haY))
        obtain ⟨b, hb, hab⟩ := rung_for_A a haA
        exact ⟨b, [b, y], y, x, [x, a], a, new_step a b haA hb hab, Or.inr hyX, Or.inr haY⟩
      · have hyXY : y ∈ X ∪ Y := by rw [hR]; exact Or.inr rfl
        have hyY : y ∈ Y := hyXY.resolve_left hyX
        obtain ⟨a, haX⟩ := hX
        have haR : a ∈ A ∪ {y} := by rw [← hR]; exact Or.inl haX
        have haA : a ∈ A := haR.resolve_right (fun he => hyX (he ▸ haX))
        obtain ⟨b, hb, hab⟩ := rung_for_A a haA
        exact ⟨x, [x, a], a, b, [b, y], y, step_symm (new_step a b haA hb hab),
          Or.inr haX, Or.inr hyY⟩

omit [Fintype V] [DecidableEq V] in
/-- Step-by-step alignment of an outer induced path `Q` with an inner induced path `T` starting at
index `1` and stopping at the index `is` of the far end `s`. -/
private theorem inner_path_index_map
    {H : SimpleGraph V} {T Q : List V} {r s x y : V}
    (hT : IsPathFrom H T r s) (hT2 : 2 ≤ T.length)
    (hQ : IsPathFrom H Q x y)
    (hinner : ∀ z ∈ interior Q, z ∈ T)
    {ir is : ℕ} (hir : ir < Q.length) (his : is < Q.length)
    (heir : Q[ir]'hir = r) (heis : Q[is]'his = s)
    (hir1 : ir = 1) (hisLast : is = Q.length - 2) (hisgt : 1 < is) :
    ∀ k (hk : k < T.length),
      ∃ (hqk : k + 1 < Q.length), Q[k + 1]'hqk = T[k]'hk ∧ k + 1 ≤ is := by
  have ⟨⟨_, hTnd, _⟩, hThead, hTgetLast⟩ := hT
  have ⟨⟨_, hQnd, _⟩, _, _⟩ := hQ
  have hTpos : 0 < T.length := by omega
  have hT0 : T[0]'hTpos = r := getElem_zero_of_head? hThead hTpos
  have hTlast : T[T.length - 1]'(by omega) = s := getElem_last_of_getLast? hTgetLast hTpos
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
        have hq1 : 1 < Q.length := by rw [← hir1]; exact hir
        refine ⟨hq1, ?_, by omega⟩
        calc
          Q[1]'hq1 = Q[ir]'hir := hQnd.getElem_inj_iff.mpr (by omega)
          _ = r := heir
          _ = T[0]'hk := hT0.symm
    | succ n =>
        have hnT : n < T.length := by omega
        obtain ⟨hqn, heqn, hnle⟩ := ih n (by omega) hnT
        have hnlt : n + 1 < is := by
          by_contra hnot
          have heqni : n + 1 = is := by omega
          have hTs : T[n]'hnT = s :=
            heqn.symm.trans ((hQnd.getElem_inj_iff.mpr heqni).trans heis)
          have hnlast : n = T.length - 1 :=
            hTnd.getElem_inj_iff.mp (hTs.trans hTlast.symm)
          omega
        have hqcur : n + 2 < Q.length := by rw [hisLast] at hnlt; omega
        have hqadj : H.Adj (Q[n + 1]'hqn) (Q[n + 2]'hqcur) :=
          path_adj_succ hQ.1 (i := n + 1) (by omega)
        by_cases hcur : n + 2 = is
        · have hnadjS : H.Adj (T[n]'hnT) s := by
            have hqcurS : Q[n + 2]'hqcur = s :=
              (hQnd.getElem_inj_iff.mpr hcur).trans heis
            simpa only [heqn, hqcurS] using hqadj
          have hnlast : n + 1 = T.length - 1 := by
            have hadj : H.Adj (T[n]'hnT) (T[T.length - 1]'(by omega)) := by
              simpa [hTlast] using hnadjS
            rcases (path_adj_iff hT.1 hnT (by omega)).mp hadj with h | h <;> omega
          refine ⟨hqcur, ?_, by omega⟩
          calc
            Q[n + 2]'hqcur = Q[is]'his := hQnd.getElem_inj_iff.mpr hcur
            _ = s := heis
            _ = T[n + 1]'hk := by
              rw [← hTlast]
              exact hTnd.getElem_inj_iff.mpr (by omega)
        · have hcurLt : n + 2 < is := by omega
          have hqint : Q[n + 2]'hqcur ∈ interior Q :=
            getElem_mem_interior hQ.1 hqcur (by omega) (by rw [hisLast] at hcurLt; omega)
          obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp (hinner _ hqint)
          have hTadj : H.Adj (T[n]'hnT) (T[j]'hj) := by
            rw [← heqn, hej]; exact hqadj
          rcases (path_adj_iff hT.1 hnT hj).mp hTadj with hfwd | hback
          · refine ⟨hqcur, ?_, by omega⟩
            calc
              Q[n + 2]'hqcur = T[j]'hj := hej.symm
              _ = T[n + 1]'hk := hTnd.getElem_inj_iff.mpr (by omega)
          · have hnpos : 0 < n := by omega
            obtain ⟨hqm, heqm, -⟩ := ih (n - 1) (by omega) (by omega)
            have hrepeat : Q[n]'(by omega) = Q[n + 2]'hqcur := by
              calc
                Q[n]'(by omega) = Q[(n - 1) + 1]'hqm := hQnd.getElem_inj_iff.mpr (by omega)
                _ = T[n - 1]'(by omega) := heqm
                _ = T[j]'hj := hTnd.getElem_inj_iff.mpr (by omega)
                _ = Q[n + 2]'hqcur := hej
            exact absurd (hQnd.getElem_inj_iff.mp hrepeat) (by omega)

omit [Fintype V] [DecidableEq V] in
/-- An induced path whose interior lies in another induced path and which contains both ends of that
inner path must traverse it in order. The two displayed end adjacencies choose the orientation. -/
private theorem path_eq_cons_append_of_inner_path
    {H : SimpleGraph V} {T Q : List V} {r s x y : V}
    (hT : IsPathFrom H T r s) (hT2 : 2 ≤ T.length)
    (hQ : IsPathFrom H Q x y)
    (hxT : x ∉ T)
    (hinner : ∀ z ∈ interior Q, z ∈ T)
    (hrQ : r ∈ Q) (hsQ : s ∈ Q)
    (hxr : H.Adj x r) (hys : H.Adj y s) :
    Q = x :: (T ++ [y]) := by
  classical
  have ⟨⟨_, hQnd, _⟩, hQhead, hQgetLast⟩ := hQ
  have hTpos : 0 < T.length := by omega
  have hTlast : T[T.length - 1]'(by omega) = s := getElem_last_of_getLast? hT.2.2 hTpos
  have hrs : r ≠ s := isPathFrom_ends_ne hT (by rw [pathLength.eq_1]; omega)
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQ0 : Q[0]'hQpos = x := getElem_zero_of_head? hQhead hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = y := getElem_last_of_getLast? hQgetLast hQpos
  obtain ⟨ir, hir, heir⟩ := List.mem_iff_getElem.mp hrQ
  obtain ⟨is, his, heis⟩ := List.mem_iff_getElem.mp hsQ
  have hir1 : ir = 1 := by
    have hadj : H.Adj (Q[0]'hQpos) (Q[ir]'hir) := by simpa [hQ0, heir] using hxr
    rcases (path_adj_iff hQ.1 hQpos hir).mp hadj with h | h <;> omega
  have hisLast : is = Q.length - 2 := by
    have hadj : H.Adj (Q[Q.length - 1]'(by omega)) (Q[is]'his) := by
      simpa [hQlast, heis] using hys
    rcases (path_adj_iff hQ.1 (by omega) his).mp hadj with h | h <;> omega
  have his0 : is ≠ 0 := by
    intro hz
    have hxs : x = s := hQ0.symm.trans ((hQnd.getElem_inj_iff.mpr (by omega)).trans heis)
    exact hxT (hxs ▸ mem_of_getLast?_eq_some hT.2.2)
  have his1 : is ≠ 1 := by
    intro hz
    exact hrs (heir.symm.trans ((hQnd.getElem_inj_iff.mpr (by omega)).trans heis))
  have hmap := inner_path_index_map hT hT2 hQ hinner hir his heir heis hir1 hisLast (by omega)
  obtain ⟨hqend, hqendEq, hendLe⟩ := hmap (T.length - 1) (by omega)
  have hqTlen : T.length < Q.length := by omega
  have hqendS : Q[T.length]'hqTlen = s :=
    (hQnd.getElem_inj_iff.mpr (by omega)).trans (hqendEq.trans hTlast)
  have hTi : T.length = is := hQnd.getElem_inj_iff.mp (hqendS.trans heis.symm)
  have hlen : Q.length = T.length + 2 := by omega
  apply List.ext_getElem (by simp [hlen])
  intro j hjQ hjR
  cases j with
  | zero => simpa using hQ0
  | succ j =>
      by_cases hjT : j < T.length
      · obtain ⟨_, heqj, -⟩ := hmap j hjT
        rw [List.getElem_cons_succ, List.getElem_append_left hjT]
        simpa using heqj
      · have hjEq : j = T.length := by
          simp only [List.length_cons, List.length_append] at hjR
          omega
        subst j
        rw [List.getElem_cons_succ, List.getElem_append_right (le_refl T.length)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        simpa [hlen] using hQlast

omit [Fintype V] [DecidableEq V] in
private theorem path_head_neighbor_unique
    {H : SimpleGraph V} {T : List V} {r s z : V}
    (hT : IsPathFrom H T r s) (hT2 : 2 ≤ T.length)
    (hz : z ∈ T) (hrz : H.Adj r z) : z = T[1]'(by omega) := by
  have ⟨⟨_, hTnd, _⟩, hThead, _⟩ := hT
  have hpos : 0 < T.length := by omega
  have h0 : T[0]'hpos = r := getElem_zero_of_head? hThead hpos
  obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hz
  have hadj : H.Adj (T[0]'hpos) (T[j]'hj) := by simpa only [h0, hej] using hrz
  have hj1 : j = 1 := by
    rcases (path_adj_iff hT.1 hpos hj).mp hadj with h | h <;> omega
  exact hej.symm.trans (hTnd.getElem_inj_iff.mpr hj1)

omit [DecidableEq V] [Fintype V] in
/-- If an outer induced path has all of its internal vertices in `T`, and contains the first end of
`T`, then that end is adjacent to one of the two outer ends. -/
private theorem inner_head_adj_outer_end [Finite V]
    {H : SimpleGraph V} {T Q : List V} {r s x y : V}
    (hT : IsPathFrom H T r s) (hT2 : 2 ≤ T.length)
    (hQ : IsPathFrom H Q x y)
    (hxT : x ∉ T) (hyT : y ∉ T)
    (hinner : ∀ z ∈ interior Q, z ∈ T)
    (hrQ : r ∈ Q) : H.Adj x r ∨ H.Adj y r := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨_, hQnd, _⟩, hQhead, hQgetLast⟩ := hQ
  have hrT : r ∈ T := mem_of_head?_eq_some hT.2.1
  have hrx : r ≠ x := fun he => hxT (he.symm ▸ hrT)
  have hry : r ≠ y := fun he => hyT (he.symm ▸ hrT)
  have hrint : r ∈ interior Q := (mem_interior_iff_of_pathFrom hQ).mpr ⟨hrQ, hrx, hry⟩
  obtain ⟨i, hi, hi1, hi2, hei⟩ := exists_getElem_of_mem_interior hQ.1 hrint
  have hQpos : 0 < Q.length := by omega
  have hQ0 : Q[0]'hQpos = x := getElem_zero_of_head? hQhead hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = y := getElem_last_of_getLast? hQgetLast hQpos
  by_cases hfirst : i = 1
  · left
    have hadj : H.Adj (Q[0]'hQpos) (Q[i]'hi) :=
      (path_adj_iff hQ.1 hQpos hi).mpr (Or.inl (by omega))
    simpa only [hQ0, hei] using hadj
  by_cases hlast : i + 2 = Q.length
  · right
    have hadj : H.Adj (Q[Q.length - 1]'(by omega)) (Q[i]'hi) :=
      (path_adj_iff hQ.1 (by omega) hi).mpr (Or.inr (by omega))
    simpa only [hQlast, hei] using hadj
  · have hprev : i - 1 < Q.length := by omega
    have hnext : i + 1 < Q.length := by omega
    have hprevT := hinner _ (getElem_mem_interior hQ.1 hprev (by omega) (by omega))
    have hnextT := hinner _ (getElem_mem_interior hQ.1 hnext (by omega) (by omega))
    have hadjPrev : H.Adj r (Q[i - 1]'hprev) := by
      have hadj := (path_adj_iff hQ.1 hi hprev).mpr (Or.inr (by omega))
      simpa only [hei] using hadj
    have hadjNext : H.Adj r (Q[i + 1]'hnext) := by
      have hadj := (path_adj_iff hQ.1 hi hnext).mpr (Or.inl rfl)
      simpa only [hei] using hadj
    have heq : Q[i - 1]'hprev = Q[i + 1]'hnext :=
      (path_head_neighbor_unique hT hT2 hprevT hadjPrev).trans
        (path_head_neighbor_unique hT hT2 hnextT hadjNext).symm
    exact absurd (hQnd.getElem_inj_iff.mp heq) (by omega)

omit [Fintype V] [DecidableEq V] in
private theorem path_head_adjacent_members_eq
    {H : SimpleGraph V} {Q : List V} {x y u v : V}
    (hQ : IsPathFrom H Q x y) (hu : u ∈ Q) (hv : v ∈ Q)
    (hxu : H.Adj x u) (hxv : H.Adj x v) : u = v := by
  have ⟨⟨_, hQnd, _⟩, hQhead, _⟩ := hQ
  have hpos : 0 < Q.length := path_length_pos hQ.1
  have h0 : Q[0]'hpos = x := getElem_zero_of_head? hQhead hpos
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hv
  have hi1 : i = 1 := by
    have hadj : H.Adj (Q[0]'hpos) (Q[i]'hi) := by simpa only [h0, hei] using hxu
    rcases (path_adj_iff hQ.1 hpos hi).mp hadj with h | h <;> omega
  have hj1 : j = 1 := by
    have hadj : H.Adj (Q[0]'hpos) (Q[j]'hj) := by simpa only [h0, hej] using hxv
    rcases (path_adj_iff hQ.1 hpos hj).mp hadj with h | h <;> omega
  exact hei.symm.trans ((hQnd.getElem_inj_iff.mpr (by omega)).trans hej)

omit [DecidableEq V] [Fintype V] in
/-- Let `T` be a path from `r` to `s` and `Q` a path from `x` to `y` with `x, y` off `T` and
interior inside `T`, passing through `r` and `s`. Then `Q` is `x`, then all of `T` in one of its two
directions, then `y`. -/
theorem path_orientation_of_inner_subset [Finite V]
    {H : SimpleGraph V} {T Q : List V} {r s x y : V}
    (hT : IsPathFrom H T r s) (hT2 : 2 ≤ T.length)
    (hQ : IsPathFrom H Q x y)
    (hxT : x ∉ T) (hyT : y ∉ T)
    (hinner : ∀ z ∈ interior Q, z ∈ T)
    (hrQ : r ∈ Q) (hsQ : s ∈ Q) :
    Q = x :: (T ++ [y]) ∨ Q = x :: (T.reverse ++ [y]) := by
  classical
  have := Fintype.ofFinite V
  have hrend := inner_head_adj_outer_end hT hT2 hQ hxT hyT hinner hrQ
  have hTrev : IsPathFrom H T.reverse s r := isPathFrom_reverse hT
  have hinnerRev : ∀ z ∈ interior Q.reverse, z ∈ T.reverse := by
    intro z hz
    have hzmem : z ∈ Q := by simpa using interior_subset hz
    have hzy : z ≠ y := ((mem_interior_iff_of_pathFrom (isPathFrom_reverse hQ)).mp hz).2.1
    have hzx : z ≠ x := ((mem_interior_iff_of_pathFrom (isPathFrom_reverse hQ)).mp hz).2.2
    have hzint : z ∈ interior Q := (mem_interior_iff_of_pathFrom hQ).mpr ⟨hzmem, hzx, hzy⟩
    simpa using hinner z hzint
  have hsend := inner_head_adj_outer_end hTrev (by simpa using hT2)
    (isPathFrom_reverse hQ) (by simpa using hyT) (by simpa using hxT)
    hinnerRev (by simpa using hsQ)
  have hrs : r ≠ s := isPathFrom_ends_ne hT (by rw [pathLength.eq_1]; omega)
  rcases hrend with hxr | hyr <;> rcases hsend with hys | hxs
  · exact Or.inl (path_eq_cons_append_of_inner_path hT hT2 hQ hxT hinner hrQ hsQ hxr hys)
  · exact absurd (path_head_adjacent_members_eq hQ hrQ hsQ hxr hxs) hrs
  · exact absurd (path_head_adjacent_members_eq (isPathFrom_reverse hQ)
      (by simpa using hrQ) (by simpa using hsQ) hyr hys) hrs
  · exact Or.inr (path_eq_cons_append_of_inner_path hTrev (by simpa using hT2)
      hQ (by simpa using hxT) (fun z hz => by simpa using hinner z hz) hsQ hrQ hxs hyr)

omit [Fintype V] [DecidableEq V] in
/-- In an induced path of the form `x :: (T ++ [y])`, the head `x` is adjacent to a vertex of `T`
if and only if that vertex is the head of `T`. -/
private theorem head_adj_iff_of_cons_append
    {H : SimpleGraph V} {T : List V} {r s x y : V}
    (hT : IsPathFrom H T r s)
    (hQ : IsPathFrom H (x :: (T ++ [y])) x y) :
    ∀ z ∈ T, (H.Adj x z ↔ z = r) := by
  have ⟨⟨_, hTnd, _⟩, hThead, _⟩ := hT
  have hTpos : 0 < T.length := path_length_pos hT.1
  have hT0 : T[0]'hTpos = r := getElem_zero_of_head? hThead hTpos
  intro z hz
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hz
  have hqk : k + 1 < (x :: (T ++ [y])).length := by
    simp only [List.length_cons, List.length_append]
    omega
  have hq0 : 0 < (x :: (T ++ [y])).length := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
  have helem : (x :: (T ++ [y]))[k + 1]'hqk = T[k]'hk := by
    simp only [List.getElem_cons_succ, List.getElem_append_left hk]
  constructor
  · intro hadj
    have hi := (path_adj_iff hQ.1 hq0 hqk).mp (by
      simpa only [List.getElem_cons_zero, helem, hek] using hadj)
    have hk0 : k = 0 := by rcases hi with h | h <;> omega
    exact hek.symm.trans ((hTnd.getElem_inj_iff.mpr hk0).trans hT0)
  · intro hzr
    have hk0 : k = 0 := hTnd.getElem_inj_iff.mp (hek.trans (hzr.trans hT0.symm))
    have hadj := (path_adj_iff hQ.1 hq0 hqk).mpr (Or.inl (by omega))
    simpa only [List.getElem_cons_zero, helem, hek] using hadj

omit [DecidableEq V] [Fintype V] in
/-- The complementary staircase used when the outer path is `x :: (T ++ [y])`. The path records that
`x` attaches only to the left end of the complement banister and `y` only to its right end. -/
theorem staircase_compl_of_outer_path [Finite V]
    (G : SimpleGraph V) (A B : Set V) (x y r s : V) (T Q : List V)
    (hS : StepConnected G A (∅ : Set V) B)
    (hleft : IsLeftStar G A (∅ : Set V) B r)
    (hright : IsRightStar G A (∅ : Set V) B s)
    (hT : IsPathFrom Gᶜ T r s) (hT3 : 3 ≤ pathLength T)
    (hTout : ∀ z ∈ T, z ∉ A ∪ B)
    (hTint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B))
    (hxout : x ∉ A ∪ B) (hyout : y ∉ A ∪ B)
    (hxT : x ∉ T) (hyT : y ∉ T)
    (hxy : G.Adj x y)
    (hxanti : VertexAnticomplete G x (A ∪ B))
    (hyanti : VertexAnticomplete G y (A ∪ B))
    (hQ : IsPathFrom Gᶜ Q x y) (hQeq : Q = x :: (T ++ [y])) :
    IsStaircase Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) r T s := by
  have := Fintype.ofFinite V
  classical
  have hSnew := stepConnected_compl_adjoin_pair G A B x y hS hxout hyout hxy hxanti hyanti
  have hQ' : IsPathFrom Gᶜ (x :: (T ++ [y])) x y := hQeq ▸ hQ
  have hxAdj : ∀ z ∈ T, (Gᶜ.Adj x z ↔ z = r) := head_adj_iff_of_cons_append hT hQ'
  have hyAdj : ∀ z ∈ T, (Gᶜ.Adj y z ↔ z = s) := by
    have hQrev : IsPathFrom Gᶜ (y :: (T.reverse ++ [x])) y x := by
      simpa [List.reverse_cons, List.reverse_append] using isPathFrom_reverse hQ'
    intro z hz
    exact head_adj_iff_of_cons_append (isPathFrom_reverse hT) hQrev z (List.mem_reverse.mpr hz)
  have hrs : r ≠ s := isPathFrom_ends_ne hT (by omega)
  have hrT : r ∈ T := mem_of_head?_eq_some hT.2.1
  have hsT : s ∈ T := mem_of_getLast?_eq_some hT.2.2
  have hTdisj : ∀ z ∈ T, z ∉ (B ∪ {x}) ∪ (A ∪ {y}) ∪ (∅ : Set V) := by
    intro z hz hznew
    rcases hznew with ((hzB | hzx) | (hzA | hzy)) | hz0
    · exact hTout z hz (Or.inr hzB)
    · exact hxT (hzx ▸ hz)
    · exact hTout z hz (Or.inl hzA)
    · exact hyT (hzy ▸ hz)
    · exact absurd hz0 (Set.notMem_empty z)
  have hban : IsBanister Gᶜ (B ∪ {x}) (∅ : Set V) (A ∪ {y}) r T s := by
    refine ⟨hT, hTdisj, ?_, ?_, ?_⟩
    · refine ⟨hTdisj r hrT, ?_, ?_⟩
      · intro z hz
        rcases hz with hzB | hzx
        · exact (G.compl_adj r z).mpr
            ⟨fun he => hleft.notMem (he ▸ Or.inl (Or.inr hzB)),
              fun hadj => hleft.anticomplete z (Or.inl hzB) hadj⟩
        · subst z
          exact ((hxAdj r hrT).mpr rfl).symm
      · intro z hz hadj
        rcases hz with (hzA | hzy) | hz0
        · exact ((G.compl_adj r z).mp hadj).2 (hleft.complete z hzA)
        · subst z
          exact hrs ((hyAdj r hrT).mp hadj.symm)
        · exact absurd hz0 (Set.notMem_empty z)
    · refine ⟨hTdisj s hsT, ?_, ?_⟩
      · intro z hz
        rcases hz with hzA | hzy
        · exact (G.compl_adj s z).mpr
            ⟨fun he => hright.notMem (he ▸ Or.inl (Or.inl hzA)),
              fun hadj => hright.anticomplete z (Or.inl hzA) hadj⟩
        · subst z
          exact ((hyAdj s hsT).mpr rfl).symm
      · intro z hz hadj
        rcases hz with (hzB | hzx) | hz0
        · exact ((G.compl_adj s z).mp hadj).2 (hright.complete z hzB)
        · subst z
          exact hrs ((hxAdj s hsT).mp hadj.symm).symm
        · exact absurd hz0 (Set.notMem_empty z)
    · intro z hz w hw hadj
      obtain ⟨hzT, hzr, hzs⟩ := (mem_interior_iff_of_pathFrom hT).mp hz
      rcases hw with ((hwB | hwx) | (hwA | hwy)) | hw0
      · exact ((G.compl_adj z w).mp hadj).2 (hTint z hz w (Or.inr hwB))
      · subst w
        exact hzr ((hxAdj z hzT).mp hadj.symm)
      · exact ((G.compl_adj z w).mp hadj).2 (hTint z hz w (Or.inl hwA))
      · subst w
        exact hzs ((hyAdj z hzT).mp hadj.symm)
      · exact absurd hw0 (Set.notMem_empty w)
  exact ⟨hSnew, hban, hT3⟩

end PaperLib.PerfectGraph
