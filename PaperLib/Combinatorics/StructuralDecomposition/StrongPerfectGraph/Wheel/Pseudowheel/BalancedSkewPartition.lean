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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.CoveringSubpath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Pseudowheels

This file proves that a graph of the class `F₇` that contains a pseudowheel admits a balanced skew
partition. It is one of the main steps of the proof of the strong perfect graph theorem. The proof
takes an optimal pseudowheel and uses the results on single vertices and connected sets.

## Main results

* `balancedSkewPartition_of_pseudowheel`: a pseudowheel gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.7)
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Choosing an extremal object -/

/-- Minimise a `ℕ`-valued measure over a nonempty family. -/
private theorem exists_min_nat' {α : Type*} (p : α → Prop) (f : α → ℕ) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  classical
  have hne : {n : ℕ | ∃ a, p a ∧ f a = n}.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.sInf_mem hne
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.sInf_le ⟨b, hb, rfl⟩

/-- Maximise a bounded `ℕ`-valued measure over a nonempty family. -/
private theorem exists_max_nat' {α : Type*} (p : α → Prop) (f : α → ℕ) (N : ℕ)
    (hbd : ∀ a, p a → f a ≤ N) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f b ≤ f a := by
  classical
  have hne : {n : ℕ | ∃ a, p a ∧ f a = n}.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ a, p a ∧ f a = n} := by
    refine ⟨N, ?_⟩
    rintro n ⟨a, ha, rfl⟩
    exact hbd a ha
  obtain ⟨a, ha, hfa⟩ := Nat.sSup_mem hne hbdd
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact le_csSup hbdd ⟨b, hb, rfl⟩

/-! ### Walks, components, infixes -/

/-- If no edge of `H` leaves `E` inside `D`, a walk of `H|D` starting in `E` stays in `E`. -/
private theorem walk_stays {V : Type*} {H : SimpleGraph V} {D E : Set V}
    (hclosed : ∀ a ∈ E, ∀ b ∈ D, H.Adj a b → b ∈ E)
    {x y : ↥D} (p : (H.induce D).Walk x y) (hx : (x : V) ∈ E) : (y : V) ∈ E := by
  revert hx
  induction p with
  | nil => exact fun h => h
  | @cons a b _ hab _ ih => exact fun ha => ih (hclosed _ ha _ b.2 hab)

/-- Given a connected set `F` and distinct vertices `v, w ∈ F`, the component `D` of `F \ {v}`
containing `w` is a strictly smaller connected subset of `F` with a neighbour of `v`. -/
private theorem shrink {V : Type*} [Finite V] {G : SimpleGraph V} {F : Set V} {v w : V}
    (hFconn : ConnectedSet G F) (hvF : v ∈ F) (hwF : w ∈ F) (hwv : w ≠ v) :
    ∃ D : Set V, D ⊆ F ∧ v ∉ D ∧ w ∈ D ∧ ConnectedSet G D ∧
      (∃ d ∈ D, G.Adj v d) ∧ D.ncard < F.ncard := by
  classical
  have hwmem : w ∈ F \ ({v} : Set V) := ⟨hwF, hwv⟩
  obtain ⟨D, hD, hwD⟩ :=
    exists_isComponent_mem G
        (F \ ({v} : Set V)) hwmem
  have hDsub : D ⊆ F := fun z hz => (hD.1 hz).1
  have hvD : v ∉ D := fun hz => (hD.1 hz).2 rfl
  refine ⟨D, hDsub, hvD, hwD, hD.2.1, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hclosed : ∀ a ∈ D, ∀ b ∈ F, G.Adj a b → b ∈ D := by
      intro a haD b hbF hab
      have hbv : b ≠ v := fun hbe => hcon a haD (hbe ▸ hab.symm)
      have hconn : ConnectedSet G (D ∪ ({b} : Set V)) :=
        connectedSet_union_singleton
          hD.2.1 ⟨a, haD, hab.symm⟩
      have hsub : D ∪ ({b} : Set V) ⊆ F \ ({v} : Set V) := by
        rintro z (hz | hz)
        · exact hD.1 hz
        · have hzb : z = b := hz
          rw [hzb]
          exact ⟨hbF, hbv⟩
      have heq := hD.2.2 (D ∪ ({b} : Set V)) Set.subset_union_left hsub hconn
      have hbin : b ∈ D ∪ ({b} : Set V) := Set.mem_union_right _ rfl
      rw [heq] at hbin
      exact hbin
    obtain ⟨walk⟩ := hFconn ⟨w, hwF⟩ ⟨v, hvF⟩
    exact hvD (walk_stays hclosed walk hwD)
  · exact Set.ncard_lt_ncard ⟨hDsub, fun hc => hvD (hc hvF)⟩ (Set.toFinite _)

/-- An infix sits at a fixed offset inside the ambient list. -/
private theorem infix_getElem {α : Type*} {q P : List α} (h : q <:+: P) :
    ∃ r : ℕ, r + q.length ≤ P.length ∧
      ∀ (k : ℕ) (hk : k < q.length) (hk' : r + k < P.length), (P[r + k]'hk') = q[k]'hk := by
  obtain ⟨s, t, hst⟩ := h
  subst hst
  refine ⟨s.length, by simp [List.length_append], ?_⟩
  intro k hk hk'
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

variable {V : Type*}

/-! ### Existence of an optimal pseudowheel -/

/-- Every graph containing a pseudowheel contains an optimal pseudowheel. -/
private theorem exists_optimal [Finite V] (G : SimpleGraph V)
    (hex : ∃ (X Y : Set V) (P : List V), IsPseudowheel G X Y P) :
    ∃ (X Y : Set V) (P : List V), OptimalPseudowheel G X Y P := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨X₀, Y₀, P₀⟩, hpw₀, hmin⟩ :=
    exists_min_nat' (fun t : Set V × Set V × List V => IsPseudowheel G t.1 t.2.1 t.2.2)
      (fun t => {v : V | v ∈ t.2.2 ∧ VertexComplete G v t.2.1}.ncard)
      (by obtain ⟨X, Y, P, h⟩ := hex; exact ⟨⟨X, Y, P⟩, h⟩)
  obtain ⟨Y₁, ⟨hpw₁, hcnt₁⟩, hmax⟩ :=
    exists_max_nat' (fun Y : Set V => IsPseudowheel G X₀ Y P₀ ∧
        {v : V | v ∈ P₀ ∧ VertexComplete G v Y}.ncard =
          {v : V | v ∈ P₀ ∧ VertexComplete G v Y₀}.ncard)
      (fun Y => Y.ncard) (Fintype.card V)
      (by
        intro Y _
        calc Y.ncard ≤ (Set.univ : Set V).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
          _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      ⟨Y₀, hpw₀, rfl⟩
  refine ⟨X₀, Y₁, P₀, hpw₁, ?_, ?_⟩
  · rintro ⟨X', Y', P', hpw', hlt⟩
    have := hmin ⟨X', Y', P'⟩ hpw'
    simp only at this hlt
    omega
  · rintro ⟨Y', hpw', hss⟩
    have hsub : {v : V | v ∈ P₀ ∧ VertexComplete G v Y'} ⊆
        {v : V | v ∈ P₀ ∧ VertexComplete G v Y₁} := by
      rintro v ⟨hvP, hvY⟩
      exact ⟨hvP, fun y hy => hvY y (hss.1 hy)⟩
    have hle : {v : V | v ∈ P₀ ∧ VertexComplete G v Y'}.ncard ≤
        {v : V | v ∈ P₀ ∧ VertexComplete G v Y₀}.ncard := by
      rw [← hcnt₁]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hge := hmin ⟨X₀, Y', P₀⟩ hpw'
    simp only at hge
    have heq : {v : V | v ∈ P₀ ∧ VertexComplete G v Y'}.ncard =
        {v : V | v ∈ P₀ ∧ VertexComplete G v Y₀}.ncard := le_antisymm hle hge
    have hlt : Y₁.ncard < Y'.ncard := Set.ncard_lt_ncard hss (Set.toFinite _)
    have := hmax Y' ⟨hpw', heq⟩
    omega

/-- In a pseudowheel `(X, Y, P)` in `F₇`, there is an index `m ≥ 1` such that `P[m]` and `P[m + 1]`
are both `Y`-complete. -/
private theorem exists_complete_edge_after_second [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} (hpw : IsPseudowheel G X Y P)
    (hP : IsPathList G P) (hPlen : 5 ≤ P.length) {p₂ : V}
    (hP1 : P[1]'(by omega) = p₂) (hp₂Y : ¬ VertexComplete G p₂ Y) :
    ∃ (m : ℕ) (hm : m + 1 < P.length), 1 ≤ m ∧
      VertexComplete G (P[m]'(Nat.lt_of_succ_lt hm)) Y ∧
      VertexComplete G (P[m + 1]'hm) Y := by
  have hoddEdges := odd_completeEdges_of_pseudowheel G hG X Y P hpw
  have hEne : ({e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G Y u v}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by have := hoddEdges.1.2; omega)
  obtain ⟨_, u, huP, v, hvP, -, hadjuv, huY, hvY⟩ := hEne
  obtain ⟨m, hm, hmY, hm1Y⟩ : ∃ (m : ℕ) (hm : m + 1 < P.length),
      VertexComplete G (P[m]'(Nat.lt_of_succ_lt hm)) Y ∧ VertexComplete G (P[m + 1]'hm) Y := by
    obtain ⟨iu, hiu, hueq⟩ := List.getElem_of_mem huP
    obtain ⟨iv, hiv, hveq⟩ := List.getElem_of_mem hvP
    have hadjidx : G.Adj (P[iu]'hiu) (P[iv]'hiv) := by rw [hueq, hveq]; exact hadjuv
    rcases (hP.adj_iff hiu hiv).mp hadjidx with h | h
    · subst h
      exact ⟨iu, hiv, hueq.symm ▸ huY, hveq.symm ▸ hvY⟩
    · subst h
      exact ⟨iv, hiu, hveq.symm ▸ hvY, hueq.symm ▸ huY⟩
  have hm1 : 1 ≤ m := by
    by_contra hcon
    have hmz : m = 0 := by omega
    subst hmz
    exact hp₂Y (hP1 ▸ hm1Y)
  exact ⟨m, hm, hm1, hmY, hm1Y⟩

/-- A minimum-size connected subset `F ⊆ (Z ∪ Y)ᶜ` with attachments on both sides of `P[m]` is
disjoint from `P`. -/
private theorem minimal_straddling_set_disjoint_path [Finite V] {G : SimpleGraph V}
    {Y Z F : Set V} {P : List V} (hP : IsPathList G P) {m : ℕ} (hm0 : m < P.length)
    (hmY : VertexComplete G (P[m]'hm0) Y)
    (hZmem : ∀ x : V, x ∈ Z ↔ VertexComplete G x Y)
    {A B : Set V}
    (hAmem : ∀ x : V, x ∈ A ↔ ∃ (j : ℕ) (hj : j < P.length), j < m ∧ P[j]'hj = x)
    (hBmem : ∀ x : V, x ∈ B ↔ ∃ (j : ℕ) (hj : j < P.length), m < j ∧ P[j]'hj = x)
    (hFsub : F ⊆ (Z ∪ Y)ᶜ) (hFconn : ConnectedSet G F)
    {a₀ fa b₀ fb : V} (ha₀A : a₀ ∈ A) (hfaF : fa ∈ F) (hadja : G.Adj a₀ fa)
    (hb₀B : b₀ ∈ B) (hfbF : fb ∈ F) (hadjb : G.Adj b₀ fb)
    (hFmin : ∀ S : Set V, S ⊆ (Z ∪ Y)ᶜ ∧ ConnectedSet G S ∧
      (∃ a ∈ A, ∃ f ∈ S, G.Adj a f) ∧ (∃ b ∈ B, ∃ f ∈ S, G.Adj b f) → F.ncard ≤ S.ncard) :
    ∀ z ∈ F, z ∉ P := by
  intro z hzF hzP
  have hzNotY : ¬ VertexComplete G z Y := fun h => hFsub hzF (Or.inl ((hZmem z).mpr h))
  obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hzP
  have hjm : j ≠ m := by rintro rfl; exact hzNotY (hjz ▸ hmY)
  rcases Nat.lt_or_ge j m with hlt | hge
  · have hzA : z ∈ A := (hAmem z).mpr ⟨j, hj, hlt, hjz⟩
    have hfbz : fb ≠ z := by
      rintro rfl
      obtain ⟨l, hl, hlm, hlb⟩ := (hBmem b₀).mp hb₀B
      have hadj2 : G.Adj (P[l]'hl) (P[j]'hj) := by rw [hlb, hjz]; exact hadjb
      have hcases := (hP.adj_iff hl hj).mp hadj2
      omega
    obtain ⟨D, hDF, _, hfbD, hDconn, ⟨d, hdD, hdadj⟩, hDcard⟩ := shrink hFconn hzF hfbF hfbz
    have := hFmin D ⟨hDF.trans hFsub, hDconn, ⟨z, hzA, d, hdD, hdadj⟩,
      ⟨b₀, hb₀B, fb, hfbD, hadjb⟩⟩
    omega
  · have hzB : z ∈ B := (hBmem z).mpr ⟨j, hj, by omega, hjz⟩
    have hfaz : fa ≠ z := by
      rintro rfl
      obtain ⟨l, hl, hlm, hla⟩ := (hAmem a₀).mp ha₀A
      have hadj2 : G.Adj (P[l]'hl) (P[j]'hj) := by rw [hla, hjz]; exact hadja
      have hcases := (hP.adj_iff hl hj).mp hadj2
      omega
    obtain ⟨D, hDF, _, hfaD, hDconn, ⟨d, hdD, hdadj⟩, hDcard⟩ := shrink hFconn hzF hfaF hfaz
    have := hFmin D ⟨hDF.trans hFsub, hDconn, ⟨a₀, ha₀A, fa, hfaD, hadja⟩,
      ⟨z, hzB, d, hdD, hdadj⟩⟩
    omega

/-- Let `G` be in `F₇`. If `G` contains a pseudowheel, then `G` admits a balanced skew partition.
This is statement 18.7 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_pseudowheel [Finite V] (G : SimpleGraph V) :
    InF7 G → (∃ (X Y : Set V) (P : List V), IsPseudowheel G X Y P) →
      AdmitsBalancedSkewPartition G := by
  classical
  intro hG hex
  by_contra hno
  obtain ⟨X, Y, P, hopt⟩ := exists_optimal G hex
  obtain ⟨⟨hXYdisj, hXne, hYne, hXanti, hYanti, hXYcompl⟩, p₁, p₂, pₙ,
    ⟨hPfrom, hp₂head, hPout, hPlen⟩, hXuniq, hp₁Y, ⟨w₀, hw₀P, hw₀ne, hw₀Y⟩, hp₂Y, hpₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hP0 : (P[0]'(by omega)) = p₁ := getElem_zero_of_head? hPfrom.2.1 (by omega)
  have hP1 : (P[1]'(by omega)) = p₂ := by
    have h0 : 0 < P.tail.length := by simp only [List.length_tail]; omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hp₂head
    rw [← Option.some_injective _ hp₂head]
    simp
  have hp₂P : p₂ ∈ P := by rw [← hP1]; exact List.getElem_mem _
  let Z : Set V := {v : V | VertexComplete G v Y}
  have hZmem : ∀ x : V, x ∈ Z ↔ VertexComplete G x Y := fun _ => Iff.rfl
  have hF₀mem : ∀ x : V, x ∈ (Z ∪ Y)ᶜ ↔ (¬ VertexComplete G x Y ∧ x ∉ Y) := fun x => by
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, hZmem]
  have hZYdisj : Disjoint Z Y :=
    Set.disjoint_left.mpr fun a haZ haY => G.irrefl ((hZmem a).mp haZ a haY)
  have hp₁Z : p₁ ∈ Z := (hZmem p₁).mpr hp₁Y
  have hZne : Z.Nonempty := ⟨p₁, hp₁Z⟩
  have hZnt : Z.Nontrivial := ⟨p₁, hp₁Z, w₀, (hZmem w₀).mpr hw₀Y, hw₀ne.symm⟩
  have hZcompl : G.IsCompleteBetween Z Y := fun z hz => (hZmem z).mp hz
  have hZYuniv : Z ∪ Y ≠ Set.univ := fun h => by
    have hmem : p₂ ∈ Z ∪ Y := by rw [h]; trivial
    exact hmem.elim (fun h' => hp₂Y ((hZmem p₂).mp h')) (hPout p₂ hp₂P).2
  obtain ⟨-, hb2⟩ :=
    connectedSet_outside_complete_pair G hG.1 hno Z Y hZne hYne hZYdisj hZcompl
  obtain ⟨hF₀conn, hZnbr⟩ := hb2 hZYuniv
  have hZnbr' := hZnbr hZnt
  obtain ⟨m, hm, hm1, hmY, hm1Y⟩ :=
    exists_complete_edge_after_second hG hopt.1 hP hPlen hP1 hp₂Y
  have hm0 : m < P.length := Nat.lt_of_succ_lt hm
  let A : Set V := {x : V | ∃ (j : ℕ) (hj : j < P.length), j < m ∧ P[j]'hj = x}
  let B : Set V := {x : V | ∃ (j : ℕ) (hj : j < P.length), m < j ∧ P[j]'hj = x}
  have hp₁A : p₁ ∈ A := ⟨0, by omega, by omega, hP0⟩
  have hPm1B : P[m + 1]'hm ∈ B := ⟨m + 1, hm, by omega, rfl⟩
  obtain ⟨wa, hwaF₀, hadjwa⟩ := hZnbr' p₁ hp₁Z
  obtain ⟨wb, hwbF₀, hadjwb⟩ := hZnbr' (P[m + 1]'hm) ((hZmem _).mpr hm1Y)
  obtain ⟨F, ⟨hFsub, hFconn, ⟨a₀, ha₀A, fa, hfaF, hadja⟩, ⟨b₀, hb₀B, fb, hfbF, hadjb⟩⟩, hFmin⟩ :=
    exists_min_nat' (fun S : Set V => S ⊆ (Z ∪ Y)ᶜ ∧ ConnectedSet G S ∧
        (∃ a ∈ A, ∃ f ∈ S, G.Adj a f) ∧ (∃ b ∈ B, ∃ f ∈ S, G.Adj b f))
      (fun S => S.ncard)
      ⟨(Z ∪ Y)ᶜ, subset_rfl, hF₀conn, ⟨p₁, hp₁A, wa, hwaF₀, hadjwa⟩,
        ⟨_, hPm1B, wb, hwbF₀, hadjwb⟩⟩
  have hFnotP : ∀ z ∈ F, z ∉ P :=
    minimal_straddling_set_disjoint_path hP hm0 hmY hZmem (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      hFsub hFconn ha₀A hfaF hadja hb₀B hfbF hadjb hFmin
  have hFcond : ∀ f ∈ F, f ∉ X ∪ Y ∧ f ∉ P := fun f hf => by
    have hfF₀ := (hF₀mem f).mp (hFsub hf)
    exact ⟨fun h => h.elim (fun hx => hfF₀.1 (hXYcompl hx)) hfF₀.2, hFnotP f hf⟩
  have hFY : ∀ f ∈ F, ¬ VertexComplete G f Y := fun f hf => ((hF₀mem f).mp (hFsub hf)).1
  obtain ⟨q, hqpath, hqinfix, hqatt, hqint, -⟩ :=
    exists_covering_subpath_of_connected_set G hG X Y P p₁ pₙ hopt hPfrom.2.1 hPfrom.2.2 F hFcond
      hFconn hFY
  obtain ⟨la, hla, hlam, hlaeq⟩ := ha₀A
  obtain ⟨lb, hlb, hlbm, hlbeq⟩ := hb₀B
  have ha₀q : a₀ ∈ q := hqatt a₀ ⟨hlaeq ▸ List.getElem_mem hla, fa, hfaF, hadja⟩
  have hb₀q : b₀ ∈ q := hqatt b₀ ⟨hlbeq ▸ List.getElem_mem hlb, fb, hfbF, hadjb⟩
  obtain ⟨r, hrlen, hrget⟩ := infix_getElem hqinfix
  obtain ⟨k₁, hk₁, hk₁eq⟩ := List.getElem_of_mem ha₀q
  obtain ⟨k₂, hk₂, hk₂eq⟩ := List.getElem_of_mem hb₀q
  have hidx₁ : r + k₁ = la := by
    by_contra hc
    refine path_ne_of_ne_index hP (by omega) hla hc ?_
    rw [hrget k₁ hk₁ (by omega), hk₁eq, hlaeq]
  have hidx₂ : r + k₂ = lb := by
    by_contra hc
    refine path_ne_of_ne_index hP (by omega) hlb hc ?_
    rw [hrget k₂ hk₂ (by omega), hk₂eq, hlbeq]
  have hqm : (q[m - r]'(by omega)) = (P[m]'hm0) := by
    have hrm : r + (m - r) = m := by omega
    rw [← hrget (m - r) (by omega) (by omega)]
    simp only [hrm]
  have hmem : (P[m]'hm0) ∈ interior q := by
    rw [← hqm]
    exact getElem_mem_interior hqpath (by omega) (by omega) (by omega)
  exact hqint _ hmem hmY

end PaperLib.PerfectGraph
