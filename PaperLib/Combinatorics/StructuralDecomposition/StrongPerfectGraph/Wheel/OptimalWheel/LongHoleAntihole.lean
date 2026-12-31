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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.DisjointCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.TypeStar

/-!
# Long holes and long antiholes

A graph of the class `F₁₀` does not contain both a hole of length at least six and an antihole of
length at least six. It is one of the main steps of the proof of the strong perfect graph theorem.

Let `C` be a hole and `D` an antihole, both of length at least six. A vertex of `D` is adjacent to
at most half of the vertices of `C`, and a vertex of `C` is nonadjacent to at most half of the
vertices of `D`. There are `|C| |D|` pairs, so equality holds for every vertex. Then the neighbours
of a vertex of `D` alternate along `C`, and the neighbours of a vertex of `C` alternate along `D`.
Hence `C` and `D` contain a double diamond.

## Main results

* `not_long_hole_and_long_antihole`: not both

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

open scoped Finset

variable {V : Type*} {G : SimpleGraph V} {C D : List V} {v : V}

/-! ### Neighbours on a hole -/

/-- Suppose no two adjacent vertices of the hole `C` have the property `p`. Then at most half of the
vertices of `C` have it. If exactly half of them have it, then one end of every edge of `C` has it.
Indeed, in the sum over all edges of `C` of the number of ends with the property, every vertex is
counted twice. -/
private theorem two_mul_card_le_of_independent (hC : IsHoleList G C) {p : V → Prop}
    [DecidablePred p] (hp : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → p x → ¬ p y) :
    2 * #{i | p (C.get i)} ≤ C.length ∧
      (2 * #{i | p (C.get i)} = C.length → ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (p x ↔ ¬ p y)) := by
  have : NeZero C.length := ⟨by have := hC.four_le_length; omega⟩
  have hval : ∀ i : Fin C.length, ((i + 1 : Fin C.length) : ℕ) = (i + 1) % C.length := fun i => by
    simp [Fin.val_add]
  let f : Fin C.length → ℕ := fun i => if p (C.get i) then 1 else 0
  have hsum : ∑ i, (f i + f (i + 1)) = 2 * #{i | p (C.get i)} := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : Fin C.length)) f
    rw [Finset.sum_add_distrib, Finset.card_filter, two_mul]
    exact congrArg _ h
  have hle : ∀ i ∈ Finset.univ, f i + f (i + 1) ≤ 1 := fun i _ => by
    have hadj : G.Adj (C.get i) (C.get (i + 1)) :=
      (hC.adj_iff i.isLt (i + 1).isLt).mpr (Or.inl (hval i))
    have := hp _ (C.get_mem i) _ (C.get_mem (i + 1)) hadj
    simp only [f]
    split_ifs <;> simp_all
  have hone : ∑ _i : Fin C.length, 1 = C.length := by simp
  refine ⟨hsum ▸ (Finset.sum_le_sum hle).trans_eq hone, fun heq => ?_⟩
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp ((hsum.trans heq).trans hone.symm)
  have hstep : ∀ i : Fin C.length, p (C.get i) ↔ ¬ p (C.get (i + 1)) := fun i => by
    have := hall i (Finset.mem_univ i)
    simp only [f] at this
    split_ifs at this <;> simp_all
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  obtain ⟨j, rfl⟩ := List.get_of_mem hy
  rcases (hC.adj_iff i.isLt j.isLt).mp hxy with h | h
  · obtain rfl : j = i + 1 := Fin.ext (h.trans (hval i).symm)
    exact hstep i
  · obtain rfl : i = j + 1 := Fin.ext (h.trans (hval j).symm)
    have := hstep j
    tauto

/-- If all vertices of the hole `C` with the property `p` are in a set of at most `k` vertices, then
at most `k` positions of `C` have the property. -/
private theorem card_le_of_subset (hC : IsHoleList G C) {p : V → Prop} [DecidablePred p]
    {s : Finset V} (hs : ∀ x ∈ C, p x → x ∈ s) : #{i | p (C.get i)} ≤ #s :=
  Finset.card_le_card_of_injOn C.get (fun i hi => hs _ (C.get_mem i) (by simpa using hi))
    fun _ _ _ _ h => (List.Nodup.get_inj_iff hC.nodup).mp h

/-- Let `C` be a hole of length at least six in a Berge graph with no wheel, where no vertex is
adjacent to three consecutive vertices of `C`. If a vertex `v` off `C` is adjacent to two adjacent
vertices of `C`, then it has at most two neighbours on `C`. Otherwise `v` is adjacent to both ends
of at least two edges of `C`. If two of them are disjoint, then `C` and `v` form a wheel. If not,
then they have a common end, which is the middle one of three consecutive neighbours of `v`. -/
private theorem two_neighbours_of_adj [Finite V] (hG : IsBerge G) (hnw : ¬ ∃ C Y, IsWheel G C Y)
    (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (h3 : ¬ ∃ v x y z, IsRimNeighbours G C y x z ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
    (hv : v ∉ C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : G.Adj x y) (hvx : G.Adj v x)
    (hvy : G.Adj v y) : ∃ a b, ∀ w ∈ C, G.Adj v w → w = a ∨ w = b := by
  have hiff : ∀ w, VertexComplete G w {v} ↔ G.Adj v w := fun w => by
    rw [vertexComplete_singleton, G.adj_comm]
  rcases (completeEdge_parity G hG {v} (anticonnectedSet_singleton v) C).2 hC with
    heven | ⟨a, b, hset, -, -⟩
  · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr (⟨_, x, hx, y, hy, rfl, hxy,
      (hiff x).mpr hvx, (hiff y).mpr hvy⟩ : (listCompleteEdges G {v} C).Nonempty)
    obtain ⟨m, hm⟩ := heven
    rcases hC.isWheel_or_exists_common_end h6 (Set.singleton_nonempty v)
      (anticonnectedSet_singleton v) (fun w hw hwv => hv (hwv ▸ hw)) (by omega) with
      hw | ⟨b, hb, a, ha, c, hc, hac, hba, hbc, -⟩
    · exact (hnw ⟨C, _, hw⟩).elim
    · exact (h3 ⟨v, a, b, c, hC.isRimNeighbours_of_adj hb ha hc hac hba.1 hbc.1,
        (hiff a).mp hba.2.2, (hiff b).mp hba.2.1, (hiff c).mp hbc.2.2⟩).elim
  · refine ⟨a, b, fun w hw hvw => ?_⟩
    simpa using hset.subset ⟨hw, (hiff w).mpr hvw⟩

/-- Let `C` be a hole of length at least six in a Berge graph with no wheel, where no vertex is
adjacent to three consecutive vertices of `C`. Let `p` be a property that no vertex of `C` has
except `v` and its neighbours. Then at most half of the vertices of `C` have it. If exactly half of
them have it and `v` is off `C`, then exactly one end of every edge of `C` has it. -/
private theorem two_mul_card_le [Finite V] (hG : IsBerge G) (hnw : ¬ ∃ C Y, IsWheel G C Y)
    (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (h3 : ¬ ∃ v x y z, IsRimNeighbours G C y x z ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
    {p : V → Prop} [DecidablePred p]
    (hp : ∀ x ∈ C, p x → x = v ∨ G.Adj v x) :
    2 * #{i | p (C.get i)} ≤ C.length ∧ (2 * #{i | p (C.get i)} = C.length → v ∉ C →
      ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (p x ↔ ¬ p y)) := by
  classical
  by_cases hv : v ∈ C
  · obtain ⟨a, b, hab⟩ := hC.exists_isRimNeighbours hv
    have := (card_le_of_subset hC (s := {v, a, b}) fun x hx hpx => by
      simpa using (hp x hx hpx).imp_right (hab.eq_or_eq x hx)).trans Finset.card_le_three
    exact ⟨by omega, fun _ h => (h hv).elim⟩
  have hp' : ∀ x ∈ C, p x → G.Adj v x := fun x hx hpx =>
    (hp x hx hpx).resolve_left fun h => hv (h ▸ hx)
  by_cases hind : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → p x → ¬ p y
  · exact (two_mul_card_le_of_independent hC hind).imp_right fun h heq _ => h heq
  · push Not at hind
    obtain ⟨x, hx, y, hy, hxy, hpx, hpy⟩ := hind
    obtain ⟨a, b, hab⟩ := two_neighbours_of_adj hG hnw hC h6 h3 hv hx hy hxy (hp' x hx hpx)
      (hp' y hy hpy)
    have := (card_le_of_subset hC (s := {a, b}) fun x hx hpx => by
      simpa using hab x hx (hp' x hx hpx)).trans Finset.card_le_two
    exact ⟨by omega, fun _ => by omega⟩

/-! ### The final configuration -/

/-- Let `R` be a relation between `m` objects and `n` objects. If every one of the `n` objects is
related to at most half of the `m` objects, and every one of the `m` objects is not related to at
most half of the `n` objects, then equality holds everywhere. -/
private theorem card_eq_half {m n : ℕ} (R : Fin m → Fin n → Prop) [∀ i j, Decidable (R i j)]
    (h1 : ∀ j, 2 * #{i | R i j} ≤ m) (h2 : ∀ i, 2 * #{j | ¬ R i j} ≤ n) :
    (∀ j, 2 * #{i | R i j} = m) ∧ ∀ i, 2 * #{j | ¬ R i j} = n := by
  have hsum : ∑ j, 2 * #{i | R i j} + ∑ i, 2 * #{j | ¬ R i j} = 2 * (m * n) := by
    simp only [Finset.card_filter, ← Finset.mul_sum, ← mul_add]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp only [← Finset.card_filter, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin, Finset.sum_const, smul_eq_mul]
  have hm : ∑ _j : Fin n, m = m * n := by simp [mul_comm]
  have hn : ∑ _i : Fin m, n = m * n := by simp
  have h1' := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  have h2' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  refine ⟨fun j =>
      (Finset.sum_eq_sum_iff_of_le fun j _ => h1 j).mp (by omega) j (Finset.mem_univ j),
    fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => h2 i).mp (by omega) i (Finset.mem_univ i)⟩

/-- Every vertex `a` of a hole of length at least six is the first vertex of a path `a-b-c-d-e` on
the hole. -/
private theorem exists_five_path (hC : IsHoleList G C) (h6 : 6 ≤ C.length) {a : V} (ha : a ∈ C) :
    ∃ b c d e, (∀ x ∈ [a, b, c, d, e], x ∈ C) ∧ [a, b, c, d, e].Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
      ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hP := (hC.rotate i).isPathList_of_infix (List.take_prefix 5 _).isInfix
    (List.ne_nil_of_length_pos (by
        simp only [List.length_take, List.length_rotate, lt_min_iff, Nat.ofNat_pos, true_and]
        omega)) (by
          simp only [List.length_take, List.length_rotate, min_lt_iff, lt_self_iff_false, or_false]
          omega)
  have hmem : ∀ x ∈ (C.rotate i).take 5, x ∈ C := fun x hx =>
    List.mem_rotate.mp (List.mem_of_mem_take hx)
  have hlen : ((C.rotate i).take 5).length = 5 := by
    simp only [List.length_take, List.length_rotate, inf_eq_left]
    omega
  have h0 : ((C.rotate i).take 5)[0]? = some C[i] := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_rotate (by omega), Nat.zero_add,
      Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
  generalize (C.rotate i).take 5 = P at *
  match P, hlen with
  | [a, b, c, d, e], _ =>
    obtain rfl : a = C[i] := by simpa using h0
    have hadj := fun i j : Fin 5 => hP.adj_iff i.isLt j.isLt
    exact ⟨b, c, d, e, hmem, hP.nodup, by simpa using hadj 0 1, by simpa using hadj 1 2,
      by simpa using hadj 2 3, by simpa using hadj 3 4, by simpa using hadj 0 2,
      by simpa using hadj 0 3, by simpa using hadj 0 4, by simpa using hadj 1 3,
      by simpa using hadj 1 4, by simpa using hadj 2 4⟩

/-- Five statements that alternate between true and false, seen from the first one. -/
private theorem alternate_five {a b c d e : Prop} (h1 : a ↔ ¬ b) (h2 : b ↔ ¬ c) (h3 : c ↔ ¬ d)
    (h4 : d ↔ ¬ e) : (a → ¬ b ∧ ¬ d ∧ e) ∧ (¬ a → b ∧ d ∧ ¬ e) := by
  tauto

/-- Let `C` be a hole and `D` an antihole, both of length at least six and disjoint. Suppose the
neighbours of every vertex of `D` alternate along `C`, and the neighbours of every vertex of `C`
alternate along `D`. Then `G` has a double diamond. -/
private theorem exists_isDoubleDiamond (hC : IsHoleList G C) (hD : IsHoleList Gᶜ D)
    (hm : 6 ≤ C.length) (hn : 6 ≤ D.length) (hdisj : ∀ v ∈ D, v ∉ C)
    (hCD : ∀ v ∈ D, ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (G.Adj x v ↔ ¬ G.Adj y v))
    (hDC : ∀ v ∈ C, ∀ x ∈ D, ∀ y ∈ D, Gᶜ.Adj x y → (G.Adj v x ↔ ¬ G.Adj v y)) :
    ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_length_pos (by omega : 0 < D.length)
  obtain ⟨c₀, hc₀, h00⟩ : ∃ c ∈ C, G.Adj c d₀ := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < C.length)
    obtain ⟨y, _, _, _, hmem, -, hxy, -⟩ := exists_five_path hC hm hx
    by_contra! hno
    exact hno x hx ((hCD d₀ hd₀ x hx y (hmem y (by simp)) hxy).mpr (hno y (hmem y (by simp))))
  obtain ⟨c₁, c₂, c₃, c₄, hc, hcnd, c01, c12, c23, c34, c02, c03, c04, c13, c14, c24⟩ :=
    exists_five_path hC hm hc₀
  obtain ⟨d₁, d₂, d₃, d₄, hd, hdnd, d01, d12, d23, d34, d02, d03, d04, d13, d14, d24⟩ :=
    exists_five_path hD hn hd₀
  have hcol : ∀ v ∈ D, _ := fun v hv => alternate_five
    (hCD v hv _ (hc _ (by simp)) _ (hc _ (by simp)) c01)
    (hCD v hv _ (hc _ (by simp)) _ (hc _ (by simp)) c12)
    (hCD v hv _ (hc _ (by simp)) _ (hc _ (by simp)) c23)
    (hCD v hv _ (hc _ (by simp)) _ (hc _ (by simp)) c34)
  obtain ⟨n01, n03, p04⟩ := (alternate_five
    (hDC c₀ hc₀ _ (hd _ (by simp)) _ (hd _ (by simp)) d01)
    (hDC c₀ hc₀ _ (hd _ (by simp)) _ (hd _ (by simp)) d12)
    (hDC c₀ hc₀ _ (hd _ (by simp)) _ (hd _ (by simp)) d23)
    (hDC c₀ hc₀ _ (hd _ (by simp)) _ (hd _ (by simp)) d34)).1 h00
  obtain ⟨n10, n30, p40⟩ := (hcol d₀ hd₀).1 h00
  obtain ⟨p11, p31, n41⟩ := (hcol d₁ (hd _ (by simp))).2 n01
  obtain ⟨p13, p33, n43⟩ := (hcol d₃ (hd _ (by simp))).2 n03
  obtain ⟨n14, n34, p44⟩ := (hcol d₄ (hd _ (by simp))).1 p04
  have hadj : ∀ {x y}, x ≠ y → ¬ Gᶜ.Adj x y → G.Adj x y := fun hne h =>
    by_contra fun h' => h ⟨hne, h'⟩
  have hne : ∀ x ∈ [d₀, d₁, d₂, d₃, d₄], ∀ y ∈ [c₀, c₁, c₂, c₃, c₄], x ≠ y := fun x hx y hy he =>
    hdisj x (hd x hx) (he ▸ hc y hy)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    forall_eq_or_imp, forall_eq] at hcnd hdnd hne
  obtain ⟨⟨-, -, d₀₃, d₀₄⟩, ⟨-, d₁₃, d₁₄⟩, ⟨-, -⟩, d₃₄, -⟩ := id hdnd
  refine ⟨d₀, d₄, c₀, c₄, d₃, d₁, c₁, c₃, ?_,
    ⟨hadj d₀₄ d04, h00.symm, p40.symm, p04.symm, p44.symm, c04⟩,
    ⟨(hadj d₁₃ d13).symm, p13.symm, p33.symm, p11.symm, p31.symm, c13⟩,
    ⟨hadj d₀₃ d03, (hadj d₁₄ d14).symm, c01, c34.symm⟩,
    d01.2, fun h => n10 h.symm, fun h => n30 h.symm, fun h => d34.2 h.symm, fun h => n14 h.symm,
    fun h => n34 h.symm, n03, n01, c03, n43, n41, fun h => c14 h.symm⟩
  clear * - hcnd hdnd hne
  grind

/-! ### The theorem -/

/-- Let `G` be in `F₁₀`. Then `G` does not contain both a hole of length at least six and an
antihole of length at least six. This is statement 23.5 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_long_hole_and_long_antihole [Finite V] (hG : InF10 G) :
    ¬ ((∃ C, IsHoleList G C ∧ 6 ≤ C.length) ∧ ∃ D, IsAntiholeList G D ∧ 6 ≤ D.length) := by
  classical
  rintro ⟨⟨C, hC, hm⟩, D, hD, hn⟩
  have h1 := fun j => two_mul_card_le hG.isBerge hG.not_isWheel hC hm
    (hG.not_exists_adj_consecutive hC hm) (v := D.get j) (p := (G.Adj · (D.get j)))
    fun _ _ h => Or.inr h.symm
  have h2 := fun i => two_mul_card_le hG.isBerge.compl hG.not_isWheel_compl hD hn
    (hG.not_exists_adj_consecutive_compl hD hn) (v := C.get i) (p := (¬ G.Adj (C.get i) ·))
    fun _ _ h => or_iff_not_imp_left.mpr fun hne => ⟨Ne.symm hne, h⟩
  obtain ⟨h1', h2'⟩ := card_eq_half (fun i j => G.Adj (C.get i) (D.get j)) (fun j => (h1 j).1)
    fun i => (h2 i).1
  have hdisj : ∀ v ∈ D, v ∉ C := fun v hvD hvC => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hvD
    obtain ⟨a, b, hab⟩ := hC.exists_isRimNeighbours hvC
    have := (card_le_of_subset hC (p := (G.Adj · (D.get j))) (s := {a, b}) fun x hx hx' => by
      simpa using hab.eq_or_eq x hx hx'.symm).trans Finset.card_le_two
    have := h1' j
    omega
  obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, h⟩ := exists_isDoubleDiamond hC hD hm hn hdisj
    (fun v hv => by
      obtain ⟨j, rfl⟩ := List.get_of_mem hv
      exact (h1 j).2 (h1' j) (hdisj _ hv))
    fun v hv => by
      obtain ⟨i, rfl⟩ := List.get_of_mem hv
      exact fun x hx y hy hxy =>
        not_iff_not.mp ((h2 i).2 (h2' i) (fun h => hdisj _ h hv) x hx y hy hxy)
  exact hG.not_isDoubleDiamond ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, h⟩

end PaperLib.PerfectGraph
