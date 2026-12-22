/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Symmetry
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar

/-!
# Long odd prisms on nine vertices

In a Berge graph the three rungs of a prism have the same parity. So the only long odd prism on nine
vertices has rungs with four, two and two vertices. This file shows that such a graph has a set of
eight vertices inducing a subgraph with six vertices of degree three and two of degree two. It is
used to exclude small even prism configurations on nine vertices.

## Main results

* `exists_degree_profile_of_long_odd_prism`: the set of eight vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! The only possible long odd prism on at most nine vertices has rung vertex counts
`4, 2, 2`.  We use the following fixed labelled copy of that prism. -/

private def oddEightArm (p : Fin 8) : Fin 3 :=
  if (p : ℕ) < 4 then 0 else if (p : ℕ) < 6 then 1 else 2

private def oddEightPos (p : Fin 8) : ℕ :=
  if (p : ℕ) < 4 then p else if (p : ℕ) < 6 then p - 4 else p - 6

private def oddEightEnd (i : Fin 3) : ℕ :=
  if i = 0 then 3 else 1

private def oddEightLast (p : Fin 8) : ℕ := oddEightEnd (oddEightArm p)

private def oddEightAdj (p q : Fin 8) : Prop :=
  if oddEightArm p = oddEightArm q then
    oddEightPos p + 1 = oddEightPos q ∨ oddEightPos q + 1 = oddEightPos p
  else
    (oddEightPos p = 0 ∧ oddEightPos q = 0) ∨
      (oddEightPos p = oddEightLast p ∧ oddEightPos q = oddEightLast q)

private instance : DecidableRel oddEightAdj := fun p q => by
  unfold oddEightAdj oddEightArm oddEightPos oddEightLast
  infer_instance

private def oddEightPrism : SimpleGraph (Fin 8) where
  Adj := oddEightAdj
  symm := by
    refine ⟨?_⟩
    intro p q h
    unfold oddEightAdj at h ⊢
    by_cases heq : oddEightArm p = oddEightArm q
    · rw [ite_eq_left heq] at h
      rw [ite_eq_left heq.symm]
      tauto
    · rw [ite_eq_right heq] at h
      rw [ite_eq_right fun hh => heq hh.symm]
      tauto
  loopless := ⟨by decide⟩

private instance : DecidableRel oddEightPrism.Adj := inferInstanceAs (DecidableRel oddEightAdj)

private theorem oddEightPrism_degree_profile :
    ({u : Fin 8 |
      letI : Fintype (oddEightPrism.neighborSet u) := Fintype.ofFinite _
      oddEightPrism.degree u = 3}).ncard = 6 ∧
    ({u : Fin 8 |
      letI : Fintype (oddEightPrism.neighborSet u) := Fintype.ofFinite _
      oddEightPrism.degree u = 2}).ncard = 2 := by
  classical
  let F₃ : Finset (Fin 8) := Finset.univ.filter fun u =>
    (oddEightPrism.neighborFinset u).card = 3
  let F₂ : Finset (Fin 8) := Finset.univ.filter fun u =>
    (oddEightPrism.neighborFinset u).card = 2
  have hF₃ : F₃.card = 6 := by decide
  have hF₂ : F₂.card = 2 := by decide
  have set_eq (d : ℕ) :
      {u : Fin 8 |
        letI : Fintype (oddEightPrism.neighborSet u) := Fintype.ofFinite _
        oddEightPrism.degree u = d} =
        ↑(Finset.univ.filter fun u => (oddEightPrism.neighborFinset u).card = d) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    let F' : Fintype (oddEightPrism.neighborSet u) := inferInstance
    have hdeg : @SimpleGraph.degree _ oddEightPrism u (Fintype.ofFinite _) =
        @SimpleGraph.degree _ oddEightPrism u F' := by
      calc
        @SimpleGraph.degree _ oddEightPrism u (Fintype.ofFinite _) =
            @Fintype.card (oddEightPrism.neighborSet u) (Fintype.ofFinite _) :=
          (@SimpleGraph.card_neighborSet_eq_degree _ oddEightPrism u (Fintype.ofFinite _)).symm
        _ = @Fintype.card (oddEightPrism.neighborSet u) F' :=
          @Fintype.card_congr _ _ (Fintype.ofFinite _) F' (Equiv.refl _)
        _ = @SimpleGraph.degree _ oddEightPrism u F' :=
          @SimpleGraph.card_neighborSet_eq_degree _ oddEightPrism u F'
    rw [hdeg, ← @SimpleGraph.card_neighborFinset_eq_degree _ oddEightPrism u F']
  constructor
  · rw [set_eq 3, Set.ncard_coe_finset]
    exact hF₃
  · rw [set_eq 2, Set.ncard_coe_finset]
    exact hF₂

/-- The `(oddEightArm, oddEightPos)` pair uniquely identifies each vertex of `oddEightPrism`. -/
private theorem oddEightArm_pos_injective :
    Function.Injective (fun u : Fin 8 => (oddEightArm u, oddEightPos u)) := by
  decide

/-- A prism with rung vertex counts `(4, 2, 2)` induces a subgraph isomorphic to `oddEightPrism`. -/
private theorem oddEightPrism_iso_of_lengths
    {V : Type*} (G : SimpleGraph V)
    (a b : Fin 3 → V) (P₀ P₁ P₂ : List V)
    (hp : FormPrism G a b P₀ P₁ P₂) (hlen₀ : P₀.length = 4)
    (hlen₁ : P₁.length = 2) (hlen₂ : P₂.length = 2) :
    ∃ W : Set V, W.ncard = 8 ∧ Nonempty (oddEightPrism ≃g G.induce W) := by
  classical
  let Q : Fin 3 → List V := ![P₀, P₁, P₂]
  have hpQ : FormPrism G a b (Q 0) (Q 1) (Q 2) := hp
  have hQpath (i : Fin 3) : IsPathFrom G (Q i) (a i) (b i) :=
    formPrism_path hpQ i
  have hQnodup (i : Fin 3) : (Q i).Nodup := by
    obtain ⟨⟨_, hnodup, _⟩, _, _⟩ := hQpath i
    exact hnodup
  have hQdisj (i j : Fin 3) (hij : i ≠ j) : ∀ u ∈ Q i, u ∉ Q j :=
    formPrism_disjoint hpQ hij
  let arm : Fin 8 → Fin 3 := oddEightArm
  let pos : Fin 8 → ℕ := oddEightPos
  let last : Fin 3 → ℕ := oddEightEnd
  have hpos (u : Fin 8) : pos u < (Q (arm u)).length := by
    fin_cases u <;> simp [pos, arm, oddEightPos, oddEightArm, Q, hlen₀, hlen₁, hlen₂]
  have hlast (i : Fin 3) : last i < (Q i).length := by
    fin_cases i <;> simp [last, oddEightEnd, Q, hlen₀, hlen₁, hlen₂]
  have hzero (i : Fin 3) : 0 < (Q i).length :=
    path_length_pos (hQpath i).1
  have hhead (i : Fin 3) : (Q i)[0]'(hzero i) = a i :=
    getElem_zero_of_head? (hQpath i).2.1 (hzero i)
  have hend (i : Fin 3) : (Q i)[last i]'(hlast i) = b i := by
    have hh := getElem_last_of_getLast? (hQpath i).2.2 (hzero i)
    have hi : (Q i).length - 1 = last i := by
      fin_cases i <;> simp [last, oddEightEnd, Q, hlen₀, hlen₁, hlen₂]
    simpa only [hi] using hh
  let w : Fin 8 → V := fun u => (Q (arm u)).getD (pos u) (a 0)
  have hw (u : Fin 8) : w u = (Q (arm u))[pos u]'(hpos u) :=
    List.getD_eq_getElem _ _ (hpos u)
  have ha (u : Fin 8) : w u = a (arm u) ↔ pos u = 0 := by
    constructor
    · intro hu
      have heq : (Q (arm u))[pos u]'(hpos u) = (Q (arm u))[0]'(hzero (arm u)) :=
        (hw u).symm.trans (hu.trans (hhead (arm u)).symm)
      exact (hQnodup (arm u)).getElem_inj_iff.mp heq
    · intro hu
      rw [hw u]
      simpa only [hu] using hhead (arm u)
  have hb (u : Fin 8) : w u = b (arm u) ↔ pos u = last (arm u) := by
    constructor
    · intro hu
      have heq : (Q (arm u))[pos u]'(hpos u) = (Q (arm u))[last (arm u)]'(hlast (arm u)) :=
        (hw u).symm.trans (hu.trans (hend (arm u)).symm)
      exact (hQnodup (arm u)).getElem_inj_iff.mp heq
    · intro hu
      rw [hw u]
      simpa only [hu] using hend (arm u)
  have hinj : Function.Injective w := by
    intro p q hpq
    by_cases har : arm p = arm q
    · have hpq' := hpq
      simp only [w] at hpq'
      rw [har] at hpq'
      rw [List.getD_eq_getElem _ _ (by simpa only [har] using hpos p),
        List.getD_eq_getElem _ _ (hpos q)] at hpq'
      have hposEq : pos p = pos q := (hQnodup (arm q)).getElem_inj_iff.mp hpq'
      exact oddEightArm_pos_injective (Prod.ext har hposEq)
    · apply False.elim
      apply hQdisj (arm p) (arm q) har (w p) (by rw [hw p]; exact List.getElem_mem _)
      rw [hpq, hw q]
      exact List.getElem_mem _
  have hadj (p q : Fin 8) : G.Adj (w p) (w q) ↔ oddEightAdj p q := by
    by_cases har : arm p = arm q
    · have hs : G.Adj (w p) (w q) ↔ (pos p + 1 = pos q ∨ pos q + 1 = pos p) := by
        simp only [w]
        rw [har, List.getD_eq_getElem _ _ (by simpa only [har] using hpos p),
          List.getD_eq_getElem _ _ (hpos q)]
        exact (hQpath (arm q)).1.adj_iff _ _
      rw [hs]
      simp only [arm] at har
      unfold oddEightAdj
      rw [ite_eq_left har]
    · rw [formPrism_cross hpQ har
        (w p) (by rw [hw p]; exact List.getElem_mem _)
        (w q) (by rw [hw q]; exact List.getElem_mem _),
        ha p, ha q, hb p, hb q]
      simp only [arm] at har
      unfold oddEightAdj
      rw [ite_eq_right har]
      rfl
  let W : Set V := Set.range w
  have hWcard : W.ncard = 8 := by
    dsimp only [W]
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  let wW : Fin 8 → W := fun u => ⟨w u, Set.mem_range_self u⟩
  have hwWinj : Function.Injective wW := fun _ _ he => hinj (congrArg Subtype.val he)
  have hwWsurj : Function.Surjective wW := by
    rintro ⟨_, u, rfl⟩
    exact ⟨u, rfl⟩
  refine ⟨W, hWcard, ⟨⟨Equiv.ofBijective wW ⟨hwWinj, hwWsurj⟩, fun {p q} => hadj p q⟩⟩⟩

/-- Any induced subgraph isomorphic to `oddEightPrism` has six degree-3 and two degree-2 vertices.
-/
private theorem degree_profile_of_oddEightPrism_iso
    {V : Type*} [Finite V] (G : SimpleGraph V) (W : Set V)
    (e : oddEightPrism ≃g G.induce W) :
    {w : W |
      letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
      (G.induce W).degree w = 3}.ncard = 6 ∧
    {w : W |
      letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
      (G.induce W).degree w = 2}.ncard = 2 := by
  let K : SimpleGraph W := G.induce W
  have hdeg (u : Fin 8) :
      @SimpleGraph.degree _ K (e u) (Fintype.ofFinite _) =
        @SimpleGraph.degree _ oddEightPrism u (Fintype.ofFinite _) := by
    calc
      @SimpleGraph.degree _ K (e u) (Fintype.ofFinite _) =
          @Fintype.card (K.neighborSet (e u)) (Fintype.ofFinite _) :=
        (@SimpleGraph.card_neighborSet_eq_degree _ K (e u) (Fintype.ofFinite _)).symm
      _ = @Fintype.card (oddEightPrism.neighborSet u) (Fintype.ofFinite _) :=
        @Fintype.card_congr (K.neighborSet (e u)) (oddEightPrism.neighborSet u)
          (Fintype.ofFinite _) (Fintype.ofFinite _) (e.mapNeighborSet u).symm
      _ = @SimpleGraph.degree _ oddEightPrism u (Fintype.ofFinite _) :=
        @SimpleGraph.card_neighborSet_eq_degree _ oddEightPrism u (Fintype.ofFinite _)
  let S (d : ℕ) : Set (Fin 8) := {u : Fin 8 |
    @SimpleGraph.degree _ oddEightPrism u (Fintype.ofFinite _) = d}
  let T (d : ℕ) : Set W := {v : W |
    @SimpleGraph.degree _ K v (Fintype.ofFinite _) = d}
  have hbij (d : ℕ) : Set.BijOn e (S d) (T d) := by
    refine ⟨?_, e.toEquiv.injective.injOn, ?_⟩
    · intro u hu
      simp only [S, T, Set.mem_ofPred_eq] at hu ⊢
      rw [hdeg u]
      exact hu
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [S, T, Set.mem_ofPred_eq] at hv ⊢
      have hh := hdeg (e.symm v)
      rw [e.apply_symm_apply] at hh
      rw [← hh]
      exact hv
  constructor
  · rw [← (hbij 3).ncard_eq]
    exact oddEightPrism_degree_profile.1
  · rw [← (hbij 2).ncard_eq]
    exact oddEightPrism_degree_profile.2

/-- A prism with rung vertex counts `(4, 2, 2)` induces an 8-vertex copy of `oddEightPrism`. -/
private theorem oddEightPrism_degree_profile_of_lengths
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (a b : Fin 3 → V) (P₀ P₁ P₂ : List V)
    (hp : FormPrism G a b P₀ P₁ P₂) (hlen₀ : P₀.length = 4)
    (hlen₁ : P₁.length = 2) (hlen₂ : P₂.length = 2) :
    ∃ W : Set V,
      W.ncard = 8 ∧
      {w : W |
        letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
        (G.induce W).degree w = 3}.ncard = 6 ∧
      {w : W |
        letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
        (G.induce W).degree w = 2}.ncard = 2 := by
  obtain ⟨W, hWcard, ⟨e⟩⟩ := oddEightPrism_iso_of_lengths G a b P₀ P₁ P₂ hp hlen₀ hlen₁ hlen₂
  obtain ⟨h3, h2⟩ := degree_profile_of_oddEightPrism_iso G W e
  exact ⟨W, hWcard, h3, h2⟩

/-- In a 9-vertex Berge graph, a long odd prism has rung vertex counts `4, 2, 2` in some order. -/
private theorem rung_lengths_of_nine_vertex_long_odd_prism
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (hcard : Nat.card V = 9)
    (s t : Fin 3 → V) (R₀ R₁ R₂ : List V)
    (hlong : IsLongPrism G s t R₀ R₁ R₂) (hodd : IsOddPrism G s t R₀ R₁ R₂) :
    (R₀.length = 4 ∧ R₁.length = 2 ∧ R₂.length = 2) ∨
    (R₀.length = 2 ∧ R₁.length = 4 ∧ R₂.length = 2) ∨
    (R₀.length = 2 ∧ R₁.length = 2 ∧ R₂.length = 4) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hform, hlong⟩ := hlong
  obtain ⟨_, hodd⟩ := hodd
  have hpar := formPrism_rungs_same_parity G hG s t R₀ R₁ R₂ hform
  have hn₀ : ¬ Even (pathLength R₀) := fun he =>
    hodd ⟨he, hpar.1.mp he, hpar.2.mp he⟩
  have hn₁ : ¬ Even (pathLength R₁) := fun he =>
    hodd ⟨hpar.1.mpr he, he, hpar.2.mp (hpar.1.mpr he)⟩
  have hn₂ : ¬ Even (pathLength R₂) := fun he =>
    hodd ⟨hpar.2.mpr he, hpar.1.mp (hpar.2.mpr he), he⟩
  let R : Fin 3 → List V := ![R₀, R₁, R₂]
  have hformR : FormPrism G s t (R 0) (R 1) (R 2) := hform
  have hpath (i : Fin 3) : IsPathFrom G (R i) (s i) (t i) := formPrism_path hformR i
  have hnodup_i (i : Fin 3) : (R i).Nodup := by
    obtain ⟨⟨_, hnd, _⟩, _, _⟩ := hpath i
    exact hnd
  have htwo (i : Fin 3) : 2 ≤ (R i).length := FormPrism.two_le_length hformR i
  have hdisj (i j : Fin 3) (hij : i ≠ j) : ∀ u ∈ R i, u ∉ R j := formPrism_disjoint hformR hij
  have hnodup : (R 0 ++ R 1 ++ R 2).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnodup_i 0, hnodup_i 1, ?_⟩, hnodup_i 2, ?_⟩
    · intro x hx y hy hxy
      exact hdisj 0 1 (by decide) x hx (hxy ▸ hy)
    · intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx | hx
      · exact hdisj 0 2 (by decide) x hx (hxy ▸ hy)
      · exact hdisj 1 2 (by decide) x hx (hxy ▸ hy)
  have hsum_le : R₀.length + R₁.length + R₂.length ≤ 9 := by
    have hc : (R 0 ++ R 1 ++ R 2).toFinset.card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcard] at hc
    simpa only [List.length_append, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hc
  have odd_length_even_vertices (P : List V) (hP : IsPathList G P)
      (ho : Odd (pathLength P)) : Even P.length := by
    rcases ho with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have hp := length_eq_pathLength_add_one hP
    omega
  have he₀ : Even R₀.length :=
    odd_length_even_vertices R₀ (hpath 0).1 (Nat.not_even_iff_odd.mp hn₀)
  have he₁ : Even R₁.length :=
    odd_length_even_vertices R₁ (hpath 1).1 (Nat.not_even_iff_odd.mp hn₁)
  have he₂ : Even R₂.length :=
    odd_length_even_vertices R₂ (hpath 2).1 (Nat.not_even_iff_odd.mp hn₂)
  have htwo₀ : 2 ≤ R₀.length := htwo 0
  have htwo₁ : 2 ≤ R₁.length := htwo 1
  have htwo₂ : 2 ≤ R₂.length := htwo 2
  have long_vertices (P : List V) (hP : IsPathList G P) (he : Even P.length)
      (hl : 1 < pathLength P) : 4 ≤ P.length := by
    rcases he with ⟨k, hk⟩
    have hp := length_eq_pathLength_add_one hP
    omega
  have hlong' : 4 ≤ R₀.length ∨ 4 ≤ R₁.length ∨ 4 ≤ R₂.length := by
    rcases hlong with hl | hl | hl
    · exact Or.inl (long_vertices R₀ (hpath 0).1 he₀ hl)
    · exact Or.inr (Or.inl (long_vertices R₁ (hpath 1).1 he₁ hl))
    · exact Or.inr (Or.inr (long_vertices R₂ (hpath 2).1 he₂ hl))
  rcases he₀ with ⟨k₀, hk₀⟩
  rcases he₁ with ⟨k₁, hk₁⟩
  rcases he₂ with ⟨k₂, hk₂⟩
  rcases hlong' with hl₀ | hl₁ | hl₂
  · exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

/-- Let `G` be a Berge graph on nine vertices that contains a long odd prism. Then some set `W` of
eight vertices induces a subgraph in which six vertices have degree three and two have degree two.
-/
theorem exists_degree_profile_of_long_odd_prism
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hcard : Nat.card V = 9)
    (hprism : ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsLongPrism G s t R₁ R₂ R₃ ∧ IsOddPrism G s t R₁ R₂ R₃) :
    ∃ W : Set V,
      W.ncard = 8 ∧
      {w : W |
        letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
        (G.induce W).degree w = 3}.ncard = 6 ∧
      {w : W |
        letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
        (G.induce W).degree w = 2}.ncard = 2 := by
  rcases hprism with ⟨s, t, R₀, R₁, R₂, hlong, hodd⟩
  have hform : FormPrism G s t R₀ R₁ R₂ := hlong.1
  have by_perm (σ : Equiv.Perm (Fin 3))
      (h0 : ((![R₀, R₁, R₂] : Fin 3 → List V) (σ 0)).length = 4)
      (h1 : ((![R₀, R₁, R₂] : Fin 3 → List V) (σ 1)).length = 2)
      (h2 : ((![R₀, R₁, R₂] : Fin 3 → List V) (σ 2)).length = 2) :=
    oddEightPrism_degree_profile_of_lengths G (fun i => s (σ i)) (fun i => t (σ i))
      ((![R₀, R₁, R₂] : Fin 3 → List V) (σ 0))
      ((![R₀, R₁, R₂] : Fin 3 → List V) (σ 1))
      ((![R₀, R₁, R₂] : Fin 3 → List V) (σ 2))
      (formPrism_perm (R := ![R₀, R₁, R₂]) hform σ) h0 h1 h2
  rcases rung_lengths_of_nine_vertex_long_odd_prism G hG hcard s t R₀ R₁ R₂ hlong hodd with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact oddEightPrism_degree_profile_of_lengths G s t R₀ R₁ R₂ hform h0 h1 h2
  · exact by_perm (Equiv.swap 0 1) (by simpa using h1) (by simpa using h0)
      (by simpa [Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact by_perm (Equiv.swap 0 2) (by simpa using h2)
      (by simpa [Equiv.swap_apply_of_ne_of_ne] using h1) (by simpa using h0)

end PaperLib.PerfectGraph
