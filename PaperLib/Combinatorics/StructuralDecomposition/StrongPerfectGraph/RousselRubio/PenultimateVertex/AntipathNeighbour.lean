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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TwoSidedStrip.AnticompleteOrPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.PenultimateIndex
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The penultimate vertex misses the antipath

Let `P` be a path from `p₁` to `pₙ`, and let an antipath go from `pₙ` through `X` to a vertex of
`Y`. Then the vertex before `pₙ` is not adjacent to the first interior vertex of the antipath.

## Main results

* `not_adj_penultimate_first_interior`: the two vertices are not adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Equal list indices give equal elements. -/
private theorem gidx {W : Type*} (l : List W) {i j : ℕ}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst j
  rfl

/-- A path whose interior starts with `x` decomposes as `a :: (x :: t ++ [b])`. -/
private theorem path_shape_of_first_interior
    {H : SimpleGraph V} {q : List V} {a b x : V}
    (hq : IsPathFrom H q a b)
    (hx : (interior q).head? = some x) :
    ∃ t : List V, q = a :: (x :: t ++ [b]) := by
  rcases q with _ | ⟨u, l⟩
  · exact absurd rfl hq.ne_nil
  have hua : u = a := by simpa using hq.head?_eq
  subst u
  have hdrop : l.dropLast.head? = some x := by simpa [interior] using hx
  cases hdl : l.dropLast with
  | nil =>
      rw [hdl] at hdrop
      simp at hdrop
  | cons v t =>
      rw [hdl] at hdrop
      have hvx : v = x := by simpa using hdrop
      subst v
      have hlne : l ≠ [] := by
        intro hl
        subst l
        simp at hdl
      have hlastl : l.getLast? = some b := by
        simpa [List.getLast?_cons_of_ne_nil hlne] using hq.getLast?_eq
      have hsplit : l.dropLast ++ [b] = l :=
        List.dropLast_append_getLast? b (by simpa using hlastl)
      refine ⟨t, ?_⟩
      calc
        a :: l = a :: (l.dropLast ++ [b]) := congrArg (List.cons a) hsplit.symm
        _ = a :: (x :: t ++ [b]) := by rw [hdl]

/-- Connectivity of the strip base `F = (r ∪ Y) ∪ {pn1}` and its deletions at `pn1` and `x₁` in
`Gᶜ`. -/
private theorem strip_F_connected_facts {G : SimpleGraph V} {p : List V} {pn1 pₙ : V}
    (hlast : p.getLast? = some pₙ)
    (hpn1mem : pn1 ∈ p) (hpn1nepₙ : pn1 ≠ pₙ)
    {X Y : Set V} (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hYa : AnticonnectedSet G Y) (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    {y x₁ : V} (hy : y ∈ Y) {t : List V}
    (hq : IsAntipathFrom G (pₙ :: (x₁ :: t ++ [y])) pₙ y)
    (hqint : ∀ w ∈ interior (pₙ :: (x₁ :: t ++ [y])), w ∈ X)
    (hpn1x₁ : G.Adj pn1 x₁) :
    let r : List V := x₁ :: t ++ [y]
    let F : Set V := ({w : V | w ∈ r} ∪ Y) ∪ {pn1}
    ConnectedSet Gᶜ F ∧ ConnectedSet Gᶜ (F \ {pn1}) ∧ ConnectedSet Gᶜ (F \ {x₁}) ∧
      (∀ w ∈ r, w ∈ X ∨ w ∈ Y) ∧ x₁ ∈ X ∧ x₁ ∉ Y ∧ pn1 ∉ Y := by
  classical
  let r : List V := x₁ :: t ++ [y]
  have hpₙmem : pₙ ∈ p := mem_of_getLast?_eq_some hlast
  have hrpath : IsPathList Gᶜ r := by
    have hd := isPathList_drop hq.isAntipathList.isPathList (k := 1) (by simp)
    simpa [r] using hd
  have hrconn : ConnectedSet Gᶜ {w : V | w ∈ r} := connectedSet_setOf_mem_of_isPathList hrpath
  have hyr : y ∈ r := by simp [r]
  let F₀ : Set V := {w : V | w ∈ r} ∪ Y
  have hF₀conn : ConnectedSet Gᶜ F₀ := connectedSet_union hrconn hYa (Or.inl ⟨y, hyr, hy⟩)
  have hpn1Y : ¬ VertexComplete G pn1 Y := fun hc => hpn1nepₙ ((hYuniq pn1 hpn1mem).mp hc)
  obtain ⟨y₀, hy₀Y, hpn1y₀⟩ : ∃ y₀ ∈ Y, ¬ G.Adj pn1 y₀ := by simpa [VertexComplete] using hpn1Y
  have hpn1notY : pn1 ∉ Y := hYP pn1 hpn1mem
  have hpn1Hy₀ : Gᶜ.Adj pn1 y₀ :=
    (SimpleGraph.compl_adj G pn1 y₀).mpr ⟨fun he => hpn1notY (he ▸ hy₀Y), hpn1y₀⟩
  let F : Set V := F₀ ∪ {pn1}
  have hFconn : ConnectedSet Gᶜ F := connectedSet_union_singleton hF₀conn ⟨y₀, Or.inr hy₀Y, hpn1Hy₀⟩
  have hintereq : interior (pₙ :: r) = x₁ :: t := by
    simp only [r, interior, List.tail_cons]; rw [List.dropLast_concat]
  have hx₁X : x₁ ∈ X := hqint x₁ (by rw [hintereq]; simp)
  have hx₁notY : x₁ ∉ Y := by
    intro hxY
    have hGadj : G.Adj pₙ x₁ := (hYuniq pₙ hpₙmem).mpr rfl x₁ hxY
    have hHadj : Gᶜ.Adj pₙ x₁ := by
      have := path_adj_succ hq.isAntipathList.isPathList (i := 0) (by simp)
      simpa [r] using this
    exact ((SimpleGraph.compl_adj G pₙ x₁).mp hHadj).2 hGadj
  have hrXY : ∀ w ∈ r, w ∈ X ∨ w ∈ Y := by
    intro w hw
    rcases (by simpa [r] using hw : w = x₁ ∨ w ∈ t ∨ w = y) with rfl | hwt | rfl
    · exact Or.inl hx₁X
    · exact Or.inl (hqint w (by rw [hintereq]; simp [hwt]))
    · exact Or.inr hy
  have hpn1notF₀ : pn1 ∉ F₀ := by
    rintro (hmr | hmY)
    · rcases hrXY pn1 hmr with hx | hy'
      · exact hXP pn1 hpn1mem hx
      · exact hpn1notY hy'
    · exact hpn1notY hmY
  have hFa_eq : F \ {pn1} = F₀ := by
    ext w
    simp only [F, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw | rfl, hne⟩
      · exact hw
      · exact absurd rfl hne
    · intro hw; exact ⟨Or.inl hw, fun he => hpn1notF₀ (he ▸ hw)⟩
  have hFa : ConnectedSet Gᶜ (F \ {pn1}) := by rw [hFa_eq]; exact hF₀conn
  have hrtailpath : IsPathList Gᶜ (t ++ [y]) := by
    have hd := isPathList_drop hrpath (k := 1) (by simp [r])
    simpa [r] using hd
  let F₁ : Set V := {w : V | w ∈ t ++ [y]} ∪ Y
  have hF₁conn : ConnectedSet Gᶜ F₁ :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList hrtailpath) hYa
      (Or.inl ⟨y, by simp, hy⟩)
  have hx₁notTail : x₁ ∉ t ++ [y] := (List.nodup_cons.mp hrpath.nodup).1
  have hFb_eq : F \ {x₁} = F₁ ∪ {pn1} := by
    ext w
    simp only [F, F₀, F₁, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨((hwr | hwY) | hwpn1), hne⟩
      · rcases (by simpa [r] using hwr : w = x₁ ∨ w ∈ t ++ [y]) with he | hwt
        · exact absurd he hne
        · exact Or.inl (Or.inl hwt)
      · exact Or.inl (Or.inr hwY)
      · exact Or.inr hwpn1
    · rintro ((hwt | hwY) | hwpn1)
      · exact ⟨Or.inl (Or.inl (by simpa [r] using Or.inr hwt)), fun he => hx₁notTail (he ▸ hwt)⟩
      · exact ⟨Or.inl (Or.inr hwY), fun he => hx₁notY (he ▸ hwY)⟩
      · exact ⟨Or.inr hwpn1, fun he => hpn1x₁.ne.symm (he.symm.trans hwpn1)⟩
  have hFb : ConnectedSet Gᶜ (F \ {x₁}) := by
    rw [hFb_eq]
    exact connectedSet_union_singleton hF₁conn ⟨y₀, Or.inr hy₀Y, hpn1Hy₀⟩
  exact ⟨hFconn, hFa, hFb, hrXY, hx₁X, hx₁notY, hpn1notY⟩

/-- Disjointness, anticonnectedness, and completeness facts for the path prefix
`A = p.take (p.length - 2)` relative to `F`, `z`, `pₙ`, `pn1`, and `x₁` in `Gᶜ`. -/
private theorem strip_A_facts {G : SimpleGraph V} {p : List V} {p₁ pn1 pₙ : V}
    (hp : IsPathList G p) (hplen : 3 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hpn1idx : p[p.length - 2]'(by omega) = pn1) (hpn1nepₙ : pn1 ≠ pₙ)
    {X Y : Set V} (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hp₁X : VertexComplete G p₁ X) {z : V} (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    {r : List V} (hrXY : ∀ w ∈ r, w ∈ X ∨ w ∈ Y)
    (hpₙnotr : pₙ ∉ r) {x₁ : V} (hx₁X : x₁ ∈ X) :
    let F : Set V := ({w : V | w ∈ r} ∪ Y) ∪ {pn1}
    let A : Set V := {w : V | w ∈ p.take (p.length - 2)}
    Disjoint F A ∧ AnticonnectedSet Gᶜ A ∧ z ∉ F ∪ A ∧ pₙ ∉ F ∪ A ∧
      VertexComplete Gᶜ z A ∧ VertexComplete Gᶜ pₙ A ∧
      ¬ VertexComplete Gᶜ pn1 A ∧ ¬ VertexComplete Gᶜ x₁ A ∧ pₙ ∉ A := by
  let F : Set V := ({w : V | w ∈ r} ∪ Y) ∪ {pn1}
  let A : Set V := {w : V | w ∈ p.take (p.length - 2)}
  have hpₙidx : p[p.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hlast (by omega)
  have hp₁idx : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hpn1mem : pn1 ∈ p := by rw [← hpn1idx]; exact List.getElem_mem _
  have hpₙmem : pₙ ∈ p := mem_of_getLast?_eq_some hlast
  have hAconnG : ConnectedSet G A :=
    connectedSet_setOf_mem_of_isPathList (isPathList_take hp (by omega))
  have hAantiH : AnticonnectedSet Gᶜ A := by
    unfold AnticonnectedSet; rwa [compl_compl]
  have hAsubp : ∀ w ∈ A, w ∈ p := fun _ hw => List.take_subset _ _ hw
  have htakeLen : (p.take (p.length - 2)).length = p.length - 2 := by
    rw [List.length_take]; omega
  have hp₁A : p₁ ∈ A := by
    rw [← hp₁idx]
    exact List.mem_iff_getElem.mpr ⟨0, by rw [htakeLen]; omega, List.getElem_take⟩
  have hprevA : p[p.length - 3]'(by omega) ∈ A :=
    List.mem_iff_getElem.mpr ⟨p.length - 3, by rw [htakeLen]; omega, List.getElem_take⟩
  have hnotA_of_idx : ∀ {k : ℕ} (hk : k < p.length), p.length - 2 ≤ k → p[k]'hk ∉ A := by
    intro k hk hge hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hik : i < p.length - 2 := by rw [htakeLen] at hi; exact hi
    have hget : (p.take (p.length - 2))[i]'hi = p[i]'(by omega) := List.getElem_take
    have := hp.nodup.getElem_inj_iff.mp (hget.symm.trans he)
    omega
  have hpn1notA : pn1 ∉ A := by rw [← hpn1idx]; exact hnotA_of_idx (by omega) le_rfl
  have hpₙnotA : pₙ ∉ A := by rw [← hpₙidx]; exact hnotA_of_idx (by omega) (by omega)
  have hFA : Disjoint F A := Set.disjoint_left.mpr fun w hwF hwA => by
    simp only [F, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hwF
    rcases hwF with (hwr | hwY) | rfl
    · rcases hrXY w hwr with hwX | hwY
      · exact hXP w (hAsubp w hwA) hwX
      · exact hYP w (hAsubp w hwA) hwY
    · exact hYP w (hAsubp w hwA) hwY
    · exact hpn1notA hwA
  have hznotF : z ∉ F := fun hzF => by
    simp only [F, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzF
    rcases hzF with (hzr | hzY) | hze
    · exact hz (hrXY z hzr)
    · exact hz (Or.inr hzY)
    · exact hzP (hze ▸ hpn1mem)
  have hpₙnotF : pₙ ∉ F := fun hpₙF => by
    simp only [F, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hpₙF
    rcases hpₙF with (hpr | hpY) | he
    · exact hpₙnotr hpr
    · exact hYP pₙ hpₙmem hpY
    · exact hpn1nepₙ he.symm
  have hzHA : VertexComplete Gᶜ z A := fun w hwA =>
    (SimpleGraph.compl_adj G z w).mpr ⟨fun he => hzP (he ▸ hAsubp w hwA), hznb w (hAsubp w hwA)⟩
  have hpₙHA : VertexComplete Gᶜ pₙ A := fun w hwA => by
    have hpₙw : ¬ G.Adj pₙ w := by
      intro hadj
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hwA
      have hik : i < p.length - 2 := by rw [htakeLen] at hi; exact hi
      have hew : p[i]'(by omega) = w := (List.getElem_take (i := i)).symm.trans he
      have hadj' : G.Adj (p[p.length - 1]'(by omega)) (p[i]'(by omega)) := by
        simpa only [hpₙidx, hew] using hadj
      rcases (hp.adj_iff (by omega) (by omega)).mp hadj' with h | h <;> omega
    exact (SimpleGraph.compl_adj G pₙ w).mpr ⟨fun he => hpₙnotA (he ▸ hwA), hpₙw⟩
  have hprevAdj : G.Adj (p[p.length - 3]'(by omega)) pn1 := by
    have hadj := path_adj_succ hp (i := p.length - 3) (by omega)
    have hsecond : p[p.length - 3 + 1]'(by omega) = p[p.length - 2]'(by omega) :=
      gidx p (by omega) _ _
    rw [hsecond, hpn1idx] at hadj
    exact hadj
  have hpn1notCompA : ¬ VertexComplete Gᶜ pn1 A := fun hc =>
    ((SimpleGraph.compl_adj G pn1 _).mp (hc _ hprevA)).2 hprevAdj.symm
  have hx₁notCompA : ¬ VertexComplete Gᶜ x₁ A := fun hc =>
    ((SimpleGraph.compl_adj G x₁ p₁).mp (hc p₁ hp₁A)).2 (hp₁X x₁ hx₁X).symm
  exact ⟨hFA, hAantiH, fun h => h.elim hznotF (fun hzA => hzP (hAsubp z hzA)),
    fun h => h.elim hpₙnotF hpₙnotA, hzHA, hpₙHA, hpn1notCompA, hx₁notCompA, hpₙnotA⟩

/-- The four-vertex `Gᶜ`-path `[pn1, z, pₙ, x₁]` and unique-neighbour identities for `z` and `pₙ`
inside `F`. -/
private theorem strip_four_path_and_unique_nbrs {G : SimpleGraph V} {p : List V} {pn1 pₙ : V}
    (hlast : p.getLast? = some pₙ)
    (hpn1mem : pn1 ∈ p) (hpn1pₙ : G.Adj pn1 pₙ)
    {X Y : Set V} (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    {z : V} (hzP : z ∉ p) (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    {y x₁ : V} {t : List V}
    (hq : IsAntipathFrom G (pₙ :: (x₁ :: t ++ [y])) pₙ y)
    (hrXY : ∀ w ∈ x₁ :: t ++ [y], w ∈ X ∨ w ∈ Y)
    (hx₁X : x₁ ∈ X) (hpn1x₁ : G.Adj pn1 x₁) :
    let r : List V := x₁ :: t ++ [y]
    let F : Set V := ({w : V | w ∈ r} ∪ Y) ∪ {pn1}
    IsPathList Gᶜ [pn1, z, pₙ, x₁] ∧
      {f ∈ F | Gᶜ.Adj z f} = {pn1} ∧ {f ∈ F | Gᶜ.Adj pₙ f} = {x₁} := by
  let r : List V := x₁ :: t ++ [y]
  let F : Set V := ({w : V | w ∈ r} ∪ Y) ∪ {pn1}
  have hpₙmem : pₙ ∈ p := mem_of_getLast?_eq_some hlast
  have hHpn1z : Gᶜ.Adj pn1 z :=
    (SimpleGraph.compl_adj G pn1 z).mpr
      ⟨fun he => hzP (he.symm ▸ hpn1mem), fun hadj => hznb pn1 hpn1mem hadj.symm⟩
  have hHzpₙ : Gᶜ.Adj z pₙ :=
    (SimpleGraph.compl_adj G z pₙ).mpr ⟨fun he => hzP (he ▸ hpₙmem), hznb pₙ hpₙmem⟩
  have hHpₙx₁ : Gᶜ.Adj pₙ x₁ := by
    have hadj := path_adj_succ hq.isAntipathList.isPathList (i := 0) (by simp)
    simpa [r] using hadj
  have hnHpn1pₙ : ¬ Gᶜ.Adj pn1 pₙ := fun hh => ((SimpleGraph.compl_adj G pn1 pₙ).mp hh).2 hpn1pₙ
  have hnHpn1x₁ : ¬ Gᶜ.Adj pn1 x₁ := fun hh => ((SimpleGraph.compl_adj G pn1 x₁).mp hh).2 hpn1x₁
  have hzx₁ : G.Adj z x₁ := hzXY x₁ (Or.inl hx₁X)
  have hnHzx₁ : ¬ Gᶜ.Adj z x₁ := fun hh => ((SimpleGraph.compl_adj G z x₁).mp hh).2 hzx₁
  have hpathH : IsPathList Gᶜ [pn1, z, pₙ, x₁] :=
    isPathList_four (by simp [hHpn1z.ne, hHzpₙ.ne, hHpₙx₁.ne, hpn1pₙ.ne, hpn1x₁.ne, hzx₁.ne])
      hHpn1z hHzpₙ hHpₙx₁ hnHpn1pₙ hnHpn1x₁ hnHzx₁
  have hzFunique : {f ∈ F | Gᶜ.Adj z f} = {pn1} := by
    ext f
    simp only [F, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨((hfr | hfY) | hfpn1), hzf⟩
      · exact False.elim (((SimpleGraph.compl_adj G z f).mp hzf).2 (hzXY f (hrXY f hfr)))
      · exact False.elim (((SimpleGraph.compl_adj G z f).mp hzf).2 (hzXY f (Or.inr hfY)))
      · exact hfpn1
    · rintro rfl; exact ⟨Or.inr rfl, hHpn1z.symm⟩
  have hpₙUniqueR : ∀ f ∈ r, Gᶜ.Adj pₙ f → f = x₁ := by
    intro f hfr hpf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfr
    have hqj : j + 1 < (pₙ :: r).length := by rw [List.length_cons]; omega
    have hq0 : 0 < (pₙ :: r).length := by rw [List.length_cons]; omega
    have hadj : Gᶜ.Adj ((pₙ :: r)[0]'hq0) ((pₙ :: r)[j + 1]'hqj) := by simpa using hpf
    have hrel := (hq.isAntipathList.isPathList.adj_iff hq0 hqj).mp hadj
    have hj0 : j = 0 := by rcases hrel with h | h <;> omega
    subst j; simp [r]
  have hpₙFunique : {f ∈ F | Gᶜ.Adj pₙ f} = {x₁} := by
    ext f
    simp only [F, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨((hfr | hfY) | hfpn1), hpf⟩
      · exact hpₙUniqueR f hfr hpf
      · exact False.elim (((SimpleGraph.compl_adj G pₙ f).mp hpf).2
          ((hYuniq pₙ hpₙmem).mpr rfl f hfY))
      · subst f; exact False.elim (hnHpn1pₙ hpf.symm)
    · rintro rfl; exact ⟨Or.inl (Or.inl (by simp [r])), hHpₙx₁⟩
  exact ⟨hpathH, hzFunique, hpₙFunique⟩

/-- Let `G` be in `F₇` and let `P` be a path of length more than one from `p₁` to `pₙ`, with `pₙ₋₁`
the vertex before `pₙ`. Let `X` and `Y` be sets off `P` with `Y` anticonnected, such that `p₁` is
`X`-complete and `pₙ` is the only `Y`-complete vertex of `P`. Let `z` be outside `X ∪ Y` and `P`,
complete to `X ∪ Y` and with no neighbour on `P`. If `q` is an antipath from `pₙ` to some `y ∈ Y`
with interior in `X` and first interior vertex `x₁`, then `pₙ₋₁` is not adjacent to `x₁`. -/
theorem not_adj_penultimate_first_interior [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pn1 pₙ : V) (hp : IsPathList G p) (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hYa : AnticonnectedSet G Y)
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    (y x₁ : V) (hy : y ∈ Y) (q : List V) (hq : IsAntipathFrom G q pₙ y)
    (hqint : ∀ w ∈ interior q, w ∈ X)
    (hx₁ : (interior q).head? = some x₁) :
    ¬ G.Adj pn1 x₁ := by
  classical
  intro hpn1x₁
  have hplen : 3 ≤ p.length := by simp only [pathLength] at hlen; omega
  have hpn1idx : p[p.length - 2]'(by omega) = pn1 := by
    have he := dropLast_getLast?_eq p (by omega)
    rw [hlast1] at he
    exact Option.some_injective _ he.symm
  have hpₙidx : p[p.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hlast (by omega)
  have hpn1mem : pn1 ∈ p := by rw [← hpn1idx]; exact List.getElem_mem _
  have hpn1pₙ : G.Adj pn1 pₙ := by
    have hadj := path_adj_succ hp (i := p.length - 2) (by omega)
    have hsecond : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) :=
      gidx p (by omega) _ _
    rw [hpn1idx, hsecond, hpₙidx] at hadj
    exact hadj
  obtain ⟨t, hqshape⟩ := path_shape_of_first_interior hq hx₁
  subst q
  let r : List V := x₁ :: t ++ [y]
  let F : Set V := ({w : V | w ∈ r} ∪ Y) ∪ {pn1}
  let A : Set V := {w : V | w ∈ p.take (p.length - 2)}
  obtain ⟨hFconn, hFa, hFb, hrXY, hx₁X, _, hpn1notY⟩ :=
    strip_F_connected_facts hlast hpn1mem hpn1pₙ.ne hXP hYP hYa hYuniq hy hq hqint hpn1x₁
  have hpₙnotr : pₙ ∉ r := (List.nodup_cons.mp hq.nodup).1
  obtain ⟨hFA, hAantiH, ha₀out, hb₀out, hzHA, hpₙHA, hpn1notCompA, hx₁notCompA, hpₙnotA⟩ :=
    strip_A_facts hp hplen hhead hlast hpn1idx hpn1pₙ.ne hXP hYP hp₁X hz hzP hznb
      hrXY hpₙnotr hx₁X
  obtain ⟨hpathH, hzFunique, hpₙFunique⟩ :=
    strip_four_path_and_unique_nbrs hlast hpn1mem hpn1pₙ hYuniq hzP hzXY hznb hq hrXY hx₁X hpn1x₁
  have hpn1F : pn1 ∈ F := Or.inr rfl
  have hx₁F : x₁ ∈ F := Or.inl (Or.inl (by simp [r]))
  have hRR : ∃ w ∈ A, VertexAnticomplete Gᶜ w (F \ {pn1}) := by
    rcases anticomplete_or_opposite_pair_of_strip Gᶜ ((inF7_compl (G := G)).mpr hG) F A
        hFA hFconn hAantiH z pₙ pn1 x₁ ha₀out hb₀out hpn1F hx₁F hpathH hzHA hpₙHA
        hpn1notCompA hx₁notCompA hzFunique hpₙFunique hFa hFb with
      ⟨w, hwA, hwanti⟩ | ⟨w, hwA, _, _, _, hwF, _⟩
    · exact ⟨w, hwA, fun v hv hadj => hwanti v hv.1 hadj⟩
    · refine ⟨w, hwA, fun v hv hadj => ?_⟩
      exact hv.2 (by rw [← hwF]; exact ⟨hv.1, hadj⟩)
  obtain ⟨w, hwA, hwanti⟩ := hRR
  have hwp : w ∈ p := List.take_subset _ _ hwA
  have hwY : VertexComplete G w Y := fun v hvY => by
    have hvFdiff : v ∈ F \ {pn1} := ⟨Or.inl (Or.inr hvY), fun he => hpn1notY (he.symm ▸ hvY)⟩
    by_contra hnwv
    exact hwanti v hvFdiff
      ((SimpleGraph.compl_adj G w v).mpr ⟨fun he => hYP w hwp (he ▸ hvY), hnwv⟩)
  exact hpₙnotA (((hYuniq w hwp).mp hwY) ▸ hwA)

end PaperLib.PerfectGraph
