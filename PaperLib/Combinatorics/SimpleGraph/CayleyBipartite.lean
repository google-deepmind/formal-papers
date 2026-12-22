module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Bipartite Connected Cayley Graphs and Pairwise Generation

This module characterizes bipartiteness (`SimpleGraph.IsBipartite`) of connected Cayley graphs
`SimpleGraph.mulCayley` and `SimpleGraph.addCayley` in terms of index-`2` subgroups disjoint from
the non-identity generators, establishes non-bipartiteness from
pairwise product/sum generation, and provides
concrete finite witnesses and hypothesis-sharpness counterexamples
.

## Main declarations

* `SimpleGraph.isBipartite_mulCayley_iff_exists_index_two`,
  `SimpleGraph.isBipartite_addCayley_iff_exists_index_two`: a connected Cayley graph on a
  nontrivial group `M` is bipartite if and only if `M` has an index-`2` subgroup disjoint from
  `s \ {1}` (respectively `s \ {0}`).
* `SimpleGraph.isBipartite_mulCayley_iff_exists_index_two_of_notMem`,
  `SimpleGraph.isBipartite_addCayley_iff_exists_index_two_of_notMem`: simplified characterizations
  when `1 ∉ s` (respectively `0 ∉ s`).
* `SimpleGraph.closure_eq_top_of_forall_exists_mul_mem`,
  `SimpleGraph.closure_eq_top_of_forall_exists_add_mem`,
  `SimpleGraph.connected_mulCayley_of_forall_exists_mul_mem`,
  `SimpleGraph.connected_addCayley_of_forall_exists_add_mem`,
  `SimpleGraph.not_isBipartite_mulCayley_of_forall_exists_mul_mem`,
  `SimpleGraph.not_isBipartite_addCayley_of_forall_exists_add_mem`: connectivity and
  non-bipartiteness whenever `1 ∉ s` (`0 ∉ s`) and every element is a product (sum) of two
  elements of `s`.
* Concrete witnesses and sharpness counterexamples on `ZMod 4`, `ZMod 2`, `ZMod 1`, and `ZMod 3`.

## References

* Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân, *A complete classification of perfect unitary
  Cayley graphs*, arXiv:2409.01922 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section GroupBipartite

variable {M : Type*} [Group M] {s : Set M}

/-- Left-coset parity membership is preserved under subgroup inverse in an index-`2` subgroup: if
`H.index = 2` and `x ∉ H` and `y ∉ H`, then `x⁻¹ * y ∈ H`. -/
@[to_additive
  /-- Left-coset parity membership is preserved under subgroup negation in an index-`2` additive
  subgroup: if `H.index = 2` and `x ∉ H` and `y ∉ H`, then `-x + y ∈ H`. -/]
private lemma inv_mul_mem_of_index_eq_two {H : Subgroup M} (hH : H.index = 2)
    {x y : M} (hx : x ∉ H) (hy : y ∉ H) : x⁻¹ * y ∈ H := by
  classical
  have : H.FiniteIndex := ⟨by omega⟩
  let _ : Fintype (M ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hcard : Fintype.card (M ⧸ H) = 2 := by
    simpa [Subgroup.index_eq_card] using hH
  have hne1 : (x : M ⧸ H) ≠ ((1 : M) : M ⧸ H) := by
    intro h
    exact hx (by simpa using (QuotientGroup.eq (a := x) (b := 1)).1 h)
  have hne2 : (y : M ⧸ H) ≠ ((1 : M) : M ⧸ H) := by
    intro h
    exact hy (by simpa using (QuotientGroup.eq (a := y) (b := 1)).1 h)
  have heq : (x : M ⧸ H) = (y : M ⧸ H) := by
    by_contra hxy
    have hsub : ({((1 : M) : M ⧸ H), (x : M ⧸ H), (y : M ⧸ H)} : Finset (M ⧸ H)).card ≤
        Fintype.card (M ⧸ H) := Finset.card_le_univ _
    have hcard_s : ({((1 : M) : M ⧸ H), (x : M ⧸ H), (y : M ⧸ H)} : Finset (M ⧸ H)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hne1.symm, hne2.symm]
    omega
  exact QuotientGroup.eq.1 heq

/-- **Connected Bipartite Cayley Graph Theorem**: on a nontrivial group `M`, a connected Cayley
graph `SimpleGraph.mulCayley s` is bipartite if and only if `M` admits a subgroup `H` of index `2`
disjoint from `s \ {1}`. -/
@[to_additive
  /-- **Connected Bipartite Additive Cayley Graph Theorem**: on a nontrivial additive group `A`, a
  connected additive Cayley graph `SimpleGraph.addCayley s` is bipartite if and only if `A` admits
  an additive subgroup `H` of index `2` disjoint from `s \ {0}`. -/]
theorem isBipartite_mulCayley_iff_exists_index_two [Nontrivial M]
    (hconn : (mulCayley s).Connected) :
    (mulCayley s).IsBipartite ↔ ∃ H : Subgroup M, H.index = 2 ∧ Disjoint (H : Set M) (s \ {1}) := by
  classical
  constructor
  · intro hbip
    obtain ⟨c⟩ := hbip
    let c' : (mulCayley s).Coloring Bool :=
      (mulCayley s).recolorOfEquiv finTwoEquiv c
    let Hset : Set M := {x : M | c' x = c' 1}
    have hwalk : ∀ x y : M, Nonempty ((mulCayley s).Walk x y) := hconn.preconnected
    have hmul : ∀ {x y : M}, c' x = c' 1 → c' y = c' 1 → c' (x * y) = c' 1 := by
      intro x y hx hy
      obtain ⟨p⟩ := hwalk 1 y
      have hlen : Even p.length := (c'.even_length_iff_congr p).2 (by simp [hy])
      have hp' : Even (p.map (mulCayleyMulLeftIso s x).toHom).length := by
        rw [Walk.length_map]
        exact hlen
      have heq : c' (mulCayleyMulLeftIso s x 1) ↔ c' (mulCayleyMulLeftIso s x y) :=
        (c'.even_length_iff_congr (p.map (mulCayleyMulLeftIso s x).toHom)).1 hp'
      simp only [mulCayleyMulLeftIso_apply, mul_one] at heq
      exact (Bool.coe_iff_coe.1 heq.symm).trans hx
    have hinv : ∀ {x : M}, c' x = c' 1 → c' x⁻¹ = c' 1 := by
      intro x hx
      obtain ⟨p⟩ := hwalk 1 x
      have hlen : Even p.length := (c'.even_length_iff_congr p).2 (by simp [hx])
      have hp' : Even (p.map (mulCayleyMulLeftIso s x⁻¹).toHom).length := by
        rw [Walk.length_map]
        exact hlen
      have heq : c' (mulCayleyMulLeftIso s x⁻¹ 1) ↔ c' (mulCayleyMulLeftIso s x⁻¹ x) :=
        (c'.even_length_iff_congr (p.map (mulCayleyMulLeftIso s x⁻¹).toHom)).1 hp'
      simp only [mulCayleyMulLeftIso_apply, mul_one, inv_mul_cancel] at heq
      exact Bool.coe_iff_coe.1 heq
    let H : Subgroup M :=
      { carrier := Hset
        mul_mem' := fun hx hy ↦ hmul hx hy
        one_mem' := rfl
        inv_mem' := fun hx ↦ hinv hx }
    have hdisj : Disjoint (H : Set M) (s \ {1}) := by
      rw [Set.disjoint_left]
      rintro g hg ⟨hgs, hg1⟩
      have h1g : (1 : M) ≠ g := Ne.symm (Set.mem_singleton_iff.not.1 hg1)
      have hadj : (mulCayley s).Adj 1 g := (mulCayley_adj s 1 g).2
        ⟨h1g, Or.inl (by simpa using hgs)⟩
      exact (c'.valid hadj) (by simpa [H, Hset] using hg.symm)
    obtain ⟨g, hg1⟩ := exists_ne (1 : M)
    obtain ⟨w⟩ := hwalk 1 g
    have hpos : 0 < w.length := by
      by_contra h0
      have hlen0 : w.length = 0 := by omega
      exact hg1 (Walk.eq_of_length_eq_zero hlen0).symm
    let u₀ : M := w.getVert 1
    have hadj0 : (mulCayley s).Adj 1 u₀ := by
      simpa [u₀] using w.adj_getVert_succ (i := 0) hpos
    have hu0 : u₀ ∉ H := by
      intro hm
      exact (c'.valid hadj0) (by simpa [H, Hset] using hm.symm)
    have hcover : ∀ x : M,
        (x : M ⧸ H) = ((1 : M) : M ⧸ H) ∨ (x : M ⧸ H) = (u₀ : M ⧸ H) := by
      intro x
      by_cases hx : c' x = c' 1
      · exact Or.inl (QuotientGroup.eq.2 (by simpa [H, Hset] using hx))
      · right
        have hcx : c' x = c' u₀ := by
          have hc0 : c' u₀ ≠ c' 1 := c'.valid hadj0.symm
          cases h1 : c' 1 <;> cases h2 : c' x <;> cases h3 : c' u₀ <;> simp_all
        obtain ⟨p⟩ := hwalk u₀ x
        have hlen : Even p.length := (c'.even_length_iff_congr p).2 (by simp [hcx])
        have hp' : Even (p.map (mulCayleyMulLeftIso s u₀⁻¹).toHom).length := by
          rw [Walk.length_map]
          exact hlen
        have heq : c' (mulCayleyMulLeftIso s u₀⁻¹ u₀) ↔ c' (mulCayleyMulLeftIso s u₀⁻¹ x) :=
          (c'.even_length_iff_congr (p.map (mulCayleyMulLeftIso s u₀⁻¹).toHom)).1 hp'
        simp only [mulCayleyMulLeftIso_apply, inv_mul_cancel] at heq
        have hmem : u₀⁻¹ * x ∈ H := (Bool.coe_iff_coe.1 heq).symm
        exact (QuotientGroup.eq.2 hmem).symm
    have hne_coset : ((1 : M) : M ⧸ H) ≠ (u₀ : M ⧸ H) := by
      intro h
      exact hu0 (by simpa using (QuotientGroup.eq (a := 1) (b := u₀)).1 h)
    have hfin : Finite (M ⧸ H) := by
      refine Finite.of_surjective
        (fun b : Bool ↦ if b then ((1 : M) : M ⧸ H) else (u₀ : M ⧸ H)) ?_
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hcover x with hx | hx
      · exact ⟨true, by simp [hx]⟩
      · exact ⟨false, by simp [hx]⟩
    let _ : Fintype (M ⧸ H) := Fintype.ofFinite (M ⧸ H)
    have huniv : (Finset.univ : Finset (M ⧸ H)) = {((1 : M) : M ⧸ H), (u₀ : M ⧸ H)} := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact hcover x
    have hindex : H.index = 2 := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
        Finset.card_pair hne_coset]
    exact ⟨H, hindex, hdisj⟩
  · rintro ⟨H, hindex, hdisj⟩
    refine ⟨⟨fun x ↦ if x ∈ H then (0 : Fin 2) else 1, fun {u v} hadj ↦ ?_⟩⟩
    rw [mulCayley_adj] at hadj
    rcases hadj with ⟨hne, hmem⟩
    have hnot : u⁻¹ * v ∉ H := by
      intro hmemH
      rcases hmem with h1 | h2
      · exact Set.disjoint_left.1 hdisj hmemH
          ⟨h1, fun h ↦ hne (inv_mul_eq_one.1 (by simpa using h))⟩
      · exact Set.disjoint_left.1 hdisj (H.inv_mem hmemH)
          ⟨by simpa using h2, fun h ↦ hne ((inv_mul_eq_one.1 (by simpa using h)).symm)⟩
    by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
    · exact absurd (H.mul_mem (H.inv_mem hu) hv) hnot
    · simp [hu, hv]
    · simp [hu, hv]
    · exact absurd (inv_mul_mem_of_index_eq_two hindex hu hv) hnot

/-- Simplified characterization of bipartiteness for connected Cayley graphs when `1 ∉ s`:
`SimpleGraph.mulCayley s` is bipartite iff `M` admits an index-`2` subgroup disjoint from `s`. -/
@[to_additive
  /-- Simplified characterization of bipartiteness for connected additive Cayley graphs when
  `0 ∉ s`: `SimpleGraph.addCayley s` is bipartite iff `A` admits an index-`2` additive subgroup
  disjoint from `s`. -/]
theorem isBipartite_mulCayley_iff_exists_index_two_of_notMem [Nontrivial M]
    (hconn : (mulCayley s).Connected) (h1 : (1 : M) ∉ s) :
    (mulCayley s).IsBipartite ↔
      ∃ H : Subgroup M, H.index = 2 ∧ Disjoint (H : Set M) s := by
  have hs : s \ {1} = s := Set.sdiff_singleton_eq_self h1
  simpa [hs] using isBipartite_mulCayley_iff_exists_index_two hconn

/-- If every element of `M` is a product `a * b` of two elements `a, b ∈ s`, then `s` generates
`M`. -/
@[to_additive
  /-- If every element of `A` is a sum `a + b` of two elements `a, b ∈ s`, then `s` generates
  `A`. -/]
theorem closure_eq_top_of_forall_exists_mul_mem
    (hpair : ∀ x : M, ∃ a ∈ s, ∃ b ∈ s, a * b = x) :
    Subgroup.closure s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, rfl⟩ := hpair x
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)

/-- If every element of `M` is a product `a * b` of two elements `a, b ∈ s`, then `mulCayley s` is
connected. -/
@[to_additive
  /-- If every element of `A` is a sum `a + b` of two elements `a, b ∈ s`, then `addCayley s` is
  connected. -/]
theorem connected_mulCayley_of_forall_exists_mul_mem
    (hpair : ∀ x : M, ∃ a ∈ s, ∃ b ∈ s, a * b = x) :
    (mulCayley s).Connected :=
  (connected_mulCayley_iff_closure_eq_top s).2 (closure_eq_top_of_forall_exists_mul_mem hpair)

/-- **Non-Bipartiteness from Pairwise Product Coverage**: on a nontrivial group `M`, if `1 ∉ s`
and every element `x : M` decomposes as `x = a * b` with `a, b ∈ s`, then `mulCayley s` is not
bipartite. -/
@[to_additive
  /-- **Non-Bipartiteness from Pairwise Sum Coverage**: on a nontrivial additive group `A`, if
  `0 ∉ s` and every element `x : A` decomposes as `x = a + b` with `a, b ∈ s`, then `addCayley s`
  is not bipartite. -/]
theorem not_isBipartite_mulCayley_of_forall_exists_mul_mem [Nontrivial M] (h1 : (1 : M) ∉ s)
    (hpair : ∀ x : M, ∃ a ∈ s, ∃ b ∈ s, a * b = x) :
    ¬ (mulCayley s).IsBipartite := by
  intro hbip
  have hconn : (mulCayley s).Connected := connected_mulCayley_of_forall_exists_mul_mem hpair
  obtain ⟨H, hindex, hdisj⟩ :=
    (isBipartite_mulCayley_iff_exists_index_two_of_notMem hconn h1).1 hbip
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, rfl⟩ := hpair x
    have haH : a ∉ H := fun h ↦ Set.disjoint_left.1 hdisj h ha
    have hbH : b ∉ H := fun h ↦ Set.disjoint_left.1 hdisj h hb
    have haInvH : a⁻¹ ∉ H := fun h ↦ haH (by simpa using H.inv_mem h)
    simpa using inv_mul_mem_of_index_eq_two hindex haInvH hbH
  rw [htop, Subgroup.index_top] at hindex
  omega

end GroupBipartite

section WitnessesAndSharpness

/-- Positive witness: `addCayley {1, 3}` on `ZMod 4` is bipartite. -/
theorem isBipartite_addCayley_zmod_four :
    (addCayley ({1, 3} : Set (ZMod 4))).IsBipartite := by
  have hvalid : ∀ u v : ZMod 4, u ≠ v →
      ((-u + v = 1 ∨ -u + v = 3) ∨ (-v + u = 1 ∨ -v + u = 3)) →
      (if u.val % 2 = 0 then (0 : Fin 2) else 1) ≠
        (if v.val % 2 = 0 then (0 : Fin 2) else 1) := by decide
  refine ⟨⟨fun x ↦ if x.val % 2 = 0 then (0 : Fin 2) else 1, fun {u v} hadj ↦ ?_⟩⟩
  rw [addCayley_adj] at hadj
  simpa using hvalid u v hadj.1 (by simpa using hadj.2)

/-- Positive pairwise-sum non-bipartiteness witness: `addCayley {1, 2, 3}` on `ZMod 4` is not
bipartite. -/
theorem not_isBipartite_addCayley_zmod_four_units_union :
    ¬ (addCayley ({1, 2, 3} : Set (ZMod 4))).IsBipartite := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine not_isBipartite_addCayley_of_forall_exists_add_mem (by decide) fun x ↦ ?_
  fin_cases x
  · exact ⟨1, by simp, 3, by simp, rfl⟩
  · exact ⟨2, by simp, 3, by simp, rfl⟩
  · exact ⟨1, by simp, 1, by simp, rfl⟩
  · exact ⟨1, by simp, 2, by simp, rfl⟩

/-- Sharpness of `0 ∉ s` in `isBipartite_addCayley_iff_exists_index_two_of_notMem`: on `ZMod 2`,
`addCayley (Set.univ : Set (ZMod 2))` is connected and bipartite, yet no index-`2` subgroup is
disjoint from `Set.univ`. -/
theorem isBipartite_addCayley_zmod_two_univ :
    (addCayley (Set.univ : Set (ZMod 2))).Connected ∧
      (addCayley (Set.univ : Set (ZMod 2))).IsBipartite ∧
      ¬ ∃ H : AddSubgroup (ZMod 2), H.index = 2 ∧ Disjoint (H : Set (ZMod 2)) Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · refine (connected_addCayley_iff_closure_eq_top _).2 ?_
    rw [AddSubgroup.closure_univ]
  · have hvalid : ∀ u v : ZMod 2, u ≠ v →
        (⟨u.val, u.val_lt⟩ : Fin 2) ≠ ⟨v.val, v.val_lt⟩ := by decide
    refine ⟨⟨fun x ↦ ⟨x.val, x.val_lt⟩, fun {u v} hadj ↦ ?_⟩⟩
    rw [addCayley_adj] at hadj
    exact hvalid u v hadj.1
  · rintro ⟨H, -, hdisj⟩
    exact Set.disjoint_left.1 hdisj H.zero_mem (Set.mem_univ 0)

/-- Sharpness of `[Nontrivial A]` in `isBipartite_addCayley_iff_exists_index_two`: on `ZMod 1`,
no index-`2` additive subgroup exists. -/
theorem not_exists_index_two_addSubgroup_zmod_one :
    ¬ ∃ H : AddSubgroup (ZMod 1), H.index = 2 := by
  rintro ⟨H, hindex⟩
  have htop : H = ⊤ := Subsingleton.elim H ⊤
  rw [htop, AddSubgroup.index_top] at hindex
  omega

/-- The Cayley graph `addCayley (∅ : Set (ZMod 1))` is connected and bipartite. -/
theorem isBipartite_addCayley_zmod_one_empty :
    (addCayley (∅ : Set (ZMod 1))).Connected ∧
      (addCayley (∅ : Set (ZMod 1))).IsBipartite := by
  refine ⟨(connected_addCayley_iff_closure_eq_top _).2 ?_, ?_⟩
  · ext x
    simp [Subsingleton.elim x 0]
  · exact ⟨⟨fun _ ↦ 0, fun {u v} hadj ↦ by simp at hadj⟩⟩

/-- Sharpness of connectedness in `isBipartite_addCayley_iff_exists_index_two`: on `ZMod 3` (which
has odd cardinality `3`), no index-`2` additive subgroup exists. -/
theorem not_exists_index_two_addSubgroup_zmod_three :
    ¬ ∃ H : AddSubgroup (ZMod 3), H.index = 2 := by
  rintro ⟨H, hindex⟩
  have hmul := H.index_mul_card
  rw [hindex, Nat.card_zmod] at hmul
  omega

/-- Sharpness of connectedness in the forward direction of
`isBipartite_addCayley_iff_exists_index_two`: `addCayley (∅ : Set (ZMod 3))` is bipartite yet
disconnected, and `ZMod 3` admits no index-`2` additive subgroup. -/
theorem isBipartite_addCayley_zmod_three_empty :
    (addCayley (∅ : Set (ZMod 3))).IsBipartite ∧
      ¬ (addCayley (∅ : Set (ZMod 3))).Connected ∧
      ¬ ∃ H : AddSubgroup (ZMod 3), H.index = 2 := by
  refine ⟨⟨⟨fun _ ↦ 0, fun {u v} hadj ↦ by simp at hadj⟩⟩, ?_,
    not_exists_index_two_addSubgroup_zmod_three⟩
  rw [connected_addCayley_iff_closure_eq_top, AddSubgroup.closure_empty]
  intro hbot
  have h1 : (1 : ZMod 3) ∈ (⊥ : AddSubgroup (ZMod 3)) := hbot ▸ AddSubgroup.mem_top (1 : ZMod 3)
  rw [AddSubgroup.mem_bot] at h1
  exact (by decide : (1 : ZMod 3) ≠ 0) h1

end WitnessesAndSharpness

end SimpleGraph
