/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Data.List.Cycle
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Directed Cycle Fluxes, Matrix-Tree Decomposition, and Scaling Limits

Algebraic and combinatorial cycle-flux theory for finite-state Markov generators
(Qian--Qian--Qian cycle decomposition), linking simple directed cycles, complementary principal
minors, quotient vertex contraction and Tutte's directed matrix-tree theorem, stationary
distributions, irreducible generator positivity, macroscopic scaling limits, and witnesses.

## Main declarations

* `Cycle.IsSimpleCycle`, `Cycle.edgeCycle`, `Cycle.hasDirectedEdge`.
* `Matrix.cycleEdgeProd`, `Matrix.complPrincipalMinor`, `Matrix.cycleFluxDenominator`,
  `Matrix.cycleFlux`, `Matrix.stationaryWeight`.
* `DirectedMultigraph.contractSetSetoid`, `DirectedMultigraph.contractSet`,
  `Matrix.offDiagMultigraph`, `Matrix.IsIrreducibleGenerator`,
  `Matrix.isIrreducibleGenerator_iff_isMarkovGenerator_and_isIrreducible_offDiagPart`,
  `Matrix.IsForestChoice`, `Matrix.neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice`,
  `Matrix.neg_one_pow_mul_complPrincipalMinor_singleton_pos`,
  `Matrix.neg_one_pow_mul_cycleFluxDenominator_pos`, `Matrix.cycleFluxDenominator_ne_zero`,
  `Matrix.stationaryWeight_pos`, `Matrix.sum_stationaryWeight_eq_one`,
  `Matrix.stationaryWeight_vecMul_eq_zero`, `Matrix.cycleFlux_nonneg_of_isSimpleCycle`,
  `Matrix.cycleFlux_pos_iff_of_isSimpleCycle`.
* `Matrix.sum_simpleCycle_cycleFlux_term_eq_complPrincipalMinor_mul`,
  `Matrix.sum_simpleCycle_cycleFlux_eq_stationaryWeight_mul`.
* `Matrix.cycleFlux_smul`, `Matrix.tendsto_cycleFlux_div_of_tendsto`.
* `Matrix.asymCycleGeneratorFinThree`, `Matrix.witness_asymCycleGeneratorFinThree`,
  `Matrix.witness_reducible_zero_fin_two`.

## References

* Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng, *The limit of mesoscopic one-way fluxes in a
  nonequilibrium chemical reaction with complex mechanism*, arXiv:2111.07497 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

/-! ### 1. Simple directed cycles and directed edge cycles -/

namespace Cycle
section SimpleCycles
variable {α : Type*}

theorem mem_toFinset [DecidableEq α] {x : α} {c : Cycle α} :
    x ∈ c.toFinset ↔ x ∈ c := by
  induction c using Quotient.inductionOn with | h l => simp [mk''_eq_coe]

attribute [local simp] mem_toFinset

/-- A cycle `c : Cycle α` is a **simple directed cycle** if it has no duplicate vertices and
contains at least two distinct vertices. -/
def IsSimpleCycle (c : Cycle α) : Prop := c.Nodup ∧ c.Nontrivial

theorem isSimpleCycle_def (c : Cycle α) : c.IsSimpleCycle ↔ c.Nodup ∧ c.Nontrivial := Iff.rfl

@[simp, grind =]
theorem isSimpleCycle_iff {c : Cycle α} : c.IsSimpleCycle ↔ c.Nodup ∧ c.Nontrivial := Iff.rfl

theorem IsSimpleCycle.nodup {c : Cycle α} (hc : c.IsSimpleCycle) : c.Nodup := hc.1

theorem IsSimpleCycle.nontrivial {c : Cycle α} (hc : c.IsSimpleCycle) : c.Nontrivial := hc.2

theorem IsSimpleCycle.two_le_length {c : Cycle α} (hc : c.IsSimpleCycle) : 2 ≤ c.length :=
  Cycle.length_nontrivial hc.nontrivial

theorem IsSimpleCycle.ne_nil {c : Cycle α} (hc : c.IsSimpleCycle) : c ≠ Cycle.nil := fun h ↦ by
  have hlen := hc.two_le_length; rw [h, Cycle.length_nil] at hlen; omega

@[grind =] theorem isSimpleCycle_reverse_iff {c : Cycle α} :
    c.reverse.IsSimpleCycle ↔ c.IsSimpleCycle := by simp [IsSimpleCycle]

theorem IsSimpleCycle.reverse {c : Cycle α} (hc : c.IsSimpleCycle) : c.reverse.IsSimpleCycle :=
  isSimpleCycle_reverse_iff.mpr hc

/-- Finite type of simple directed cycles on a finite vertex type. -/
instance fintypeSimpleCycle [Fintype α] [DecidableEq α] :
    Fintype {c : Cycle α // c.IsSimpleCycle} :=
  inferInstanceAs (Fintype {c : Cycle α // c.Nodup ∧ c.Nontrivial})

/-- Decidability of `Cycle.IsSimpleCycle` on types with decidable equality. -/
instance decidableIsSimpleCycle [DecidableEq α] (c : Cycle α) : Decidable c.IsSimpleCycle :=
  inferInstanceAs (Decidable (c.Nodup ∧ c.Nontrivial))

/-- The vertex finset `c.toFinset` of a simple directed cycle is nonempty. -/
theorem IsSimpleCycle.nonempty_toFinset [DecidableEq α] {c : Cycle α} (hc : c.IsSimpleCycle) :
    c.toFinset.Nonempty :=
  let ⟨x, _, _, hx, _⟩ := hc.nontrivial; ⟨x, mem_toFinset.mpr hx⟩

/-- For any nodup cycle `c`, the cardinality of `c.toFinset` equals `c.length`. -/
theorem card_toFinset_eq_length [DecidableEq α] {c : Cycle α} (hc : c.Nodup) :
    c.toFinset.card = c.length := by
  induction c using Quotient.inductionOn with | h l =>
  simp only [mk''_eq_coe, nodup_coe_iff, coe_toFinset, length_coe] at hc ⊢
  exact List.toFinset_card_of_nodup hc

/-- The cycle of consecutive directed edges `(v_i, v_{i+1})` around `c : Cycle α`. -/
def edgeCycle (c : Cycle α) : Cycle (α × α) :=
  Quot.map (fun l ↦ l.zip (l.rotate 1)) (fun l₁ _ ⟨n, hn⟩ ↦ ⟨n, by
    subst hn; simpa [List.zip, List.rotate_rotate, Nat.add_comm 1 n] using
      List.zipWith_rotate_distrib (Prod.mk : α → α → α × α) l₁ (l₁.rotate 1) n
        (List.length_rotate l₁ 1).symm⟩) c

theorem edgeCycle_def (l : List α) : (l : Cycle α).edgeCycle = ↑(l.zip (l.rotate 1)) := rfl

@[simp, grind =] theorem edgeCycle_nil : (Cycle.nil : Cycle α).edgeCycle = Cycle.nil := rfl

@[simp] theorem edgeCycle_cons (a : α) (l : List α) :
    ((a :: l : List α) : Cycle α).edgeCycle = ↑((a :: l).zip (l ++ [a])) := by
  rw [edgeCycle_def, List.rotate_cons_succ, List.rotate_zero]

@[simp, grind =] theorem length_edgeCycle (c : Cycle α) : c.edgeCycle.length = c.length := by
  induction c using Quotient.inductionOn with | h l => simp [mk''_eq_coe, edgeCycle_def]

/-- Predicate expressing that `c` traverses the directed edge `(x, y)`. -/
def hasDirectedEdge (c : Cycle α) (x y : α) : Prop := (x, y) ∈ c.edgeCycle

theorem hasDirectedEdge_def (c : Cycle α) (x y : α) :
    c.hasDirectedEdge x y ↔ (x, y) ∈ c.edgeCycle := Iff.rfl

@[simp, grind =] theorem hasDirectedEdge_iff {c : Cycle α} {x y : α} :
    c.hasDirectedEdge x y ↔ (x, y) ∈ c.edgeCycle := Iff.rfl

/-- Decidability of `Cycle.hasDirectedEdge` on types with decidable equality. -/
instance decidableHasDirectedEdge [DecidableEq α] (c : Cycle α) (x y : α) :
    Decidable (c.hasDirectedEdge x y) :=
  decidable_of_iff ((x, y) ∈ c.edgeCycle) hasDirectedEdge_iff.symm

/-- Finite type of simple directed cycles traversing a directed edge `(x, y)`. -/
instance fintypeSimpleDirectedEdgeCycle [Fintype α] [DecidableEq α] (x y : α) :
    Fintype {c : Cycle α // c.IsSimpleCycle ∧ c.hasDirectedEdge x y} :=
  Fintype.ofEquiv {c : {c : Cycle α // c.IsSimpleCycle} // c.val.hasDirectedEdge x y}
    ⟨fun c ↦ ⟨c.val.val, c.val.property, c.property⟩,
      fun c ↦ ⟨⟨c.val, c.property.1⟩, c.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma list_zip_rotate_one_eq_map_next [DecidableEq α] {l : List α} (hl : l.Nodup) :
    l.zip (l.rotate 1) = l.attach.map (fun u ↦ (u.val, l.next u.val u.property)) := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  have hi : i < l.length := by simpa using hi1
  simp only [List.getElem_zip, List.getElem_rotate, List.getElem_map, List.getElem_attach]
  exact Prod.ext rfl (List.next_getElem l hl i hi).symm

/-- For a nodup cycle `c`, `(x, y)` is a directed edge of `c` iff `x ∈ c` and `c.next = y`. -/
theorem hasDirectedEdge_iff_next [DecidableEq α] {c : Cycle α} (hc : c.Nodup) {x y : α} :
    c.hasDirectedEdge x y ↔ ∃ hx : x ∈ c, c.next hc x hx = y := by
  induction c using Quotient.inductionOn with | h l =>
  simp only [mk''_eq_coe] at hc ⊢; have hl : l.Nodup := nodup_coe_iff.mp hc
  rw [hasDirectedEdge_iff, edgeCycle_def, mem_coe_iff, list_zip_rotate_one_eq_map_next hl]
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
  exact ⟨fun ⟨_, ha, h1, h2⟩ ↦ ⟨h1 ▸ ha, h1 ▸ h2⟩, fun ⟨hx, h⟩ ↦ ⟨x, hx, rfl, h⟩⟩

/-- In a simple directed cycle, the successor of any vertex differs from the vertex itself. -/
theorem next_ne_self_of_isSimpleCycle [DecidableEq α] {c : Cycle α} (hc : c.IsSimpleCycle)
    {x : α} (hx : x ∈ c) : c.next hc.nodup x hx ≠ x := by
  induction c using Quotient.inductionOn with | h l =>
  simp only [mk''_eq_coe] at hc hx ⊢
  have hl : l.Nodup := hc.nodup; have hlen : 2 ≤ l.length := hc.two_le_length
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_coe_iff.mp hx)
  change l.next l[i] (List.getElem_mem hi) ≠ l[i]; rw [List.next_getElem l hl i hi]
  intro heq
  have him : (i + 1) % l.length = i := by simpa [Fin.ext_iff] using (hl.getElem_inj_iff).mp heq
  by_cases hi1 : i + 1 < l.length
  · rw [Nat.mod_eq_of_lt hi1] at him; omega
  · rw [show i + 1 = l.length by omega, Nat.mod_self] at him; omega

/-- Any directed edge of a simple directed cycle has distinct endpoints. -/
theorem hasDirectedEdge_ne_of_isSimpleCycle {c : Cycle α} (hc : c.IsSimpleCycle)
    {x y : α} (hxy : c.hasDirectedEdge x y) : x ≠ y := by
  classical
  obtain ⟨hx, rfl⟩ := (hasDirectedEdge_iff_next hc.nodup).mp hxy
  exact (next_ne_self_of_isSimpleCycle hc hx).symm

/-- Both endpoints of any directed edge of a nodup cycle belong to the cycle. -/
theorem mem_of_hasDirectedEdge {c : Cycle α} (hc : c.Nodup) {x y : α}
    (hxy : c.hasDirectedEdge x y) : x ∈ c ∧ y ∈ c := by
  classical
  obtain ⟨hx, rfl⟩ := (hasDirectedEdge_iff_next hc).mp hxy; exact ⟨hx, next_mem c hc x hx⟩

end SimpleCycles
end Cycle

/-! ### 2. Cycle edge products, complementary minors, and cycle fluxes -/

namespace Matrix
section CycleFluxDefs
variable {S R : Type*}

/-- Product of matrix entries `Q p.1 p.2` over all directed edges `p` in `c.edgeCycle`. -/
def cycleEdgeProd [CommRing R] (Q : Matrix S S R) (c : Cycle S) : R :=
  (c.edgeCycle.toMultiset.map fun p ↦ Q p.1 p.2).prod

theorem cycleEdgeProd_def [CommRing R] (Q : Matrix S S R) (c : Cycle S) :
    Q.cycleEdgeProd c = (c.edgeCycle.toMultiset.map fun p ↦ Q p.1 p.2).prod := rfl

@[simp, grind =] theorem cycleEdgeProd_nil [CommRing R] (Q : Matrix S S R) :
    Q.cycleEdgeProd Cycle.nil = 1 := rfl

@[simp] theorem cycleEdgeProd_cons [CommRing R] (Q : Matrix S S R) (a : S) (l : List S) :
    Q.cycleEdgeProd ((a :: l : List S) : Cycle S) =
      (((a :: l).zip (l ++ [a])).map fun p ↦ Q p.1 p.2).prod := by
  rw [cycleEdgeProd_def, Cycle.edgeCycle_cons, Cycle.coe_toMultiset, Multiset.map_coe,
    Multiset.prod_coe]

theorem cycleEdgeProd_two [CommRing R] (Q : Matrix S S R) (a b : S) :
    Q.cycleEdgeProd ([a, b] : Cycle S) = Q a b * Q b a := by simp [mul_one]

@[simp, grind =] theorem cycleEdgeProd_smul [CommRing R] (r : R) (Q : Matrix S S R) (c : Cycle S) :
    (r • Q).cycleEdgeProd c = r ^ c.length * Q.cycleEdgeProd c := by
  induction c using Quotient.inductionOn with | h l =>
  simp only [Cycle.mk''_eq_coe, cycleEdgeProd_def, Cycle.edgeCycle_def, Cycle.coe_toMultiset,
    Cycle.length_coe, Multiset.map_coe, Multiset.prod_coe, Matrix.smul_apply, smul_eq_mul]
  rw [← show (l.zip (l.rotate 1)).length = l.length by simp]
  induction (l.zip (l.rotate 1)) with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]; ring

/-- For a nodup cycle `c`, `Q.cycleEdgeProd c` equals
`∏ u : c.toFinset, Q u.val (c.next hc u.val _)`. -/
theorem cycleEdgeProd_eq_prod_next [DecidableEq S] [CommRing R] (Q : Matrix S S R)
    {c : Cycle S} (hc : c.Nodup) :
    Q.cycleEdgeProd c =
      ∏ u : c.toFinset, Q u.val (c.next hc u.val (Cycle.mem_toFinset.mp u.property)) := by
  induction c using Quotient.inductionOn with | h l =>
  simp only [Cycle.mk''_eq_coe] at hc ⊢; have hl : l.Nodup := Cycle.nodup_coe_iff.mp hc
  let f : S → R := fun u ↦ if hu : u ∈ l then Q u (l.next u hu) else 1
  have hmap : (l.attach.map fun u ↦ Q u.val (l.next u.val u.property)) = l.map f := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    have hi : i < l.length := by simpa using hi1
    simp [f, List.getElem_mem hi]
  rw [cycleEdgeProd_def, Cycle.edgeCycle_def, Cycle.coe_toMultiset,
    Cycle.list_zip_rotate_one_eq_map_next hl]
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def]
  change (l.attach.map fun u ↦ Q u.val (l.next u.val u.property)).prod = _
  have hval : (l : Multiset S) = l.toFinset.val := by
    rw [List.toFinset_val, List.dedup_eq_self.mpr hl]
  rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, hval, ← Finset.prod_eq_multiset_prod,
    ← Finset.prod_coe_sort l.toFinset]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun u ↦ by
    simp only [Cycle.mk''_eq_coe, Cycle.coe_toFinset]) _ _ fun u ↦ ?_
  have hu : u.val ∈ l := List.mem_toFinset.mp u.property
  simp [f, hu]; rfl

variable [Fintype S] [DecidableEq S]

/-- Complementary principal minor `det (Q|_{S \ H})` deleting rows and columns in `H`. -/
def complPrincipalMinor [CommRing R] (Q : Matrix S S R) (H : Finset S) : R :=
  (Q.submatrix (Subtype.val : {j : S // j ∉ H} → S) (Subtype.val : {j : S // j ∉ H} → S)).det

theorem complPrincipalMinor_def [CommRing R] (Q : Matrix S S R) (H : Finset S) :
    Q.complPrincipalMinor H =
      (Q.submatrix (Subtype.val : {j : S // j ∉ H} → S)
        (Subtype.val : {j : S // j ∉ H} → S)).det := rfl

@[simp, grind =] theorem complPrincipalMinor_empty [CommRing R] (Q : Matrix S S R) :
    Q.complPrincipalMinor ∅ = Q.det :=
  Matrix.det_submatrix_equiv_self
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.notMem_empty x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ Q

@[simp, grind =] theorem complPrincipalMinor_univ [CommRing R] (Q : Matrix S S R) :
    Q.complPrincipalMinor Finset.univ = 1 := by
  have : IsEmpty {j : S // j ∉ (Finset.univ : Finset S)} :=
    ⟨fun x ↦ x.property (Finset.mem_univ x.val)⟩
  exact Matrix.det_isEmpty

@[simp, grind =] theorem complPrincipalMinor_smul [CommRing R] (r : R) (Q : Matrix S S R)
    (H : Finset S) :
    (r • Q).complPrincipalMinor H = r ^ (Fintype.card S - H.card) * Q.complPrincipalMinor H := by
  rw [complPrincipalMinor_def, complPrincipalMinor_def]
  change (r • Q.submatrix Subtype.val Subtype.val).det = _
  rw [Matrix.det_smul, Fintype.card_subtype_compl, Fintype.card_coe]

/-- Total cofactor denominator `∑ j : S, Q.complPrincipalMinor {j}`. -/
def cycleFluxDenominator [CommRing R] (Q : Matrix S S R) : R := ∑ j : S, Q.complPrincipalMinor {j}

theorem cycleFluxDenominator_def [CommRing R] (Q : Matrix S S R) :
    Q.cycleFluxDenominator = ∑ j : S, Q.complPrincipalMinor {j} := rfl

@[simp, grind =] theorem cycleFluxDenominator_smul [CommRing R] (r : R) (Q : Matrix S S R) :
    (r • Q).cycleFluxDenominator = r ^ (Fintype.card S - 1) * Q.cycleFluxDenominator := by
  simp only [cycleFluxDenominator_def, complPrincipalMinor_smul, Finset.card_singleton,
    ← Finset.mul_sum]

/-- Directed cycle flux `(-1) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor
c.toFinset / Q.cycleFluxDenominator` of `c` under rate matrix `Q` over a field `K`. -/
def cycleFlux {K : Type*} [Field K] (Q : Matrix S S K) (c : Cycle S) : K :=
  (-1 : K) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor c.toFinset /
    Q.cycleFluxDenominator

theorem cycleFlux_def {K : Type*} [Field K] (Q : Matrix S S K) (c : Cycle S) : Q.cycleFlux c =
    (-1 : K) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor c.toFinset /
      Q.cycleFluxDenominator := rfl

/-- Matrix-tree normalized stationary weight `Q.complPrincipalMinor {j} / Q.cycleFluxDenominator`
at state `j : S`. -/
def stationaryWeight {K : Type*} [Field K] (Q : Matrix S S K) (j : S) : K :=
  Q.complPrincipalMinor {j} / Q.cycleFluxDenominator

theorem stationaryWeight_def {K : Type*} [Field K] (Q : Matrix S S K) (j : S) :
    Q.stationaryWeight j = Q.complPrincipalMinor {j} / Q.cycleFluxDenominator := rfl

/-- If `Q.cycleFluxDenominator ≠ 0`, stationary weights sum to `1`. -/
theorem sum_stationaryWeight_eq_one_of_ne_zero {K : Type*} [Field K] {Q : Matrix S S K}
    (hD : Q.cycleFluxDenominator ≠ 0) : ∑ j : S, Q.stationaryWeight j = 1 := by
  simp only [stationaryWeight_def, ← Finset.sum_div, ← cycleFluxDenominator_def]; exact div_self hD

/-- Stationary weights are invariant under nonzero scalar rescaling `V • Q`. -/
theorem stationaryWeight_smul {K : Type*} [Field K] {V : K} (hV : V ≠ 0) (Q : Matrix S S K)
    (j : S) : (V • Q).stationaryWeight j = Q.stationaryWeight j := by
  simp only [stationaryWeight_def, complPrincipalMinor_smul, Finset.card_singleton,
    cycleFluxDenominator_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hV)

end CycleFluxDefs
end Matrix

/-! ### 3. Quotient vertex contraction and the directed matrix-tree bridge -/

namespace DirectedMultigraph
section ContractSet
variable {V E : Type*}

/-- Equivalence relation collapsing a subset `H : Finset V` to a single equivalence class. -/
def contractSetSetoid (H : Finset V) : Setoid V where
  r u v := u = v ∨ (u ∈ H ∧ v ∈ H)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun he ↦ Or.inl he.symm) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩
      trans := by
        rintro u v w (rfl | ⟨hu, hv⟩) (rfl | ⟨hv', hw⟩)
        exacts [Or.inl rfl, Or.inr ⟨hv', hw⟩, Or.inr ⟨hu, hv⟩, Or.inr ⟨hu, hw⟩] }

@[simp] theorem contractSetSetoid_iff (H : Finset V) (u v : V) :
    (contractSetSetoid H).r u v ↔ u = v ∨ (u ∈ H ∧ v ∈ H) := Iff.rfl

/-- Decidability of the subset-contraction equivalence relation. -/
instance instDecidableRelContractSetSetoid [DecidableEq V] (H : Finset V) :
    DecidableRel (contractSetSetoid H).r := fun u v ↦
  decidable_of_iff (u = v ∨ (u ∈ H ∧ v ∈ H)) (contractSetSetoid_iff H u v).symm

/-- Quotient vertex contraction `G / H` identifying all vertices of `H : Finset V`. -/
def contractSet (G : DirectedMultigraph V E) (H : Finset V) :
    DirectedMultigraph (Quotient (contractSetSetoid H)) E where
  src e := Quotient.mk (contractSetSetoid H) (G.src e)
  tgt e := Quotient.mk (contractSetSetoid H) (G.tgt e)

@[simp, grind =] theorem contractSet_src (G : DirectedMultigraph V E) (H : Finset V) (e : E) :
    (G.contractSet H).src e = Quotient.mk (contractSetSetoid H) (G.src e) := rfl

@[simp, grind =] theorem contractSet_tgt (G : DirectedMultigraph V E) (H : Finset V) (e : E) :
    (G.contractSet H).tgt e = Quotient.mk (contractSetSetoid H) (G.tgt e) := rfl

/-- Quotient classes of vertices outside `H` are singletons. -/
@[simp] theorem mk_eq_mk_of_notMem {H : Finset V} {u v : V} (hv : v ∉ H) :
    Quotient.mk (contractSetSetoid H) u = Quotient.mk (contractSetSetoid H) v ↔ u = v := by
  rw [Quotient.eq, contractSetSetoid_iff]
  exact ⟨by rintro (rfl | ⟨_, h⟩); exacts [rfl, absurd h hv], Or.inl⟩

/-- Canonical collapsed root vertex for nonempty `H : Finset V`. -/
noncomputable def contractRoot (H : Finset V) (hH : H.Nonempty) :
    Quotient (contractSetSetoid H) := Quotient.mk (contractSetSetoid H) hH.choose

/-- Every `h ∈ H` projects to `contractRoot H hH`. -/
theorem contractRoot_eq_mk {H : Finset V} (hH : H.Nonempty) {h : V} (hh : h ∈ H) :
    contractRoot H hH = Quotient.mk (contractSetSetoid H) h :=
  Quotient.sound ((contractSetSetoid_iff H _ _).mpr (Or.inr ⟨hH.choose_spec, hh⟩))

/-- A vertex `v` projects to `contractRoot H hH` if and only if `v ∈ H`. -/
theorem mk_eq_contractRoot_iff {H : Finset V} (hH : H.Nonempty) (v : V) :
    Quotient.mk (contractSetSetoid H) v = contractRoot H hH ↔ v ∈ H := by
  rw [contractRoot_eq_mk hH hH.choose_spec, Quotient.eq, contractSetSetoid_iff]
  exact ⟨by rintro (rfl | ⟨hv, _⟩); exacts [hH.choose_spec, hv],
    fun hv ↦ Or.inr ⟨hv, hH.choose_spec⟩⟩

/-- Canonical equivalence identifying `{v : V // v ∉ H}` with non-root quotient vertices. -/
noncomputable def contractSetEquivCompl (H : Finset V) (hH : H.Nonempty) :
    {v : V // v ∉ H} ≃ {x : Quotient (contractSetSetoid H) // x ≠ contractRoot H hH} :=
  Equiv.ofBijective
    (fun v ↦ ⟨Quotient.mk (contractSetSetoid H) v.val,
      fun h ↦ v.property ((mk_eq_contractRoot_iff hH v.val).mp h)⟩)
    ⟨fun _ v₂ h ↦ Subtype.ext ((mk_eq_mk_of_notMem v₂.property).mp (congrArg Subtype.val h)), by
      rintro ⟨x, hx⟩; induction x using Quotient.inductionOn with | _ v
      exact ⟨⟨v, fun h ↦ hx ((mk_eq_contractRoot_iff hH v).mpr h)⟩, rfl⟩⟩

@[simp] theorem contractSetEquivCompl_apply_coe (H : Finset V) (hH : H.Nonempty)
    (v : {v : V // v ∉ H}) :
    (contractSetEquivCompl H hH v).val = Quotient.mk (contractSetSetoid H) v.val := rfl

end ContractSet
end DirectedMultigraph

namespace Matrix

section OffDiagAndIrreducible
variable {S : Type*}

/-- Complete loopless directed multigraph on `S` whose edges are off-diagonal pairs `(u, v)`. -/
def offDiagMultigraph (S : Type*) : DirectedMultigraph S {p : S × S // p.1 ≠ p.2} where
  src e := e.val.1
  tgt e := e.val.2

@[simp, grind =] theorem offDiagMultigraph_src (e : {p : S × S // p.1 ≠ p.2}) :
    (offDiagMultigraph S).src e = e.val.1 := rfl

@[simp, grind =] theorem offDiagMultigraph_tgt (e : {p : S × S // p.1 ≠ p.2}) :
    (offDiagMultigraph S).tgt e = e.val.2 := rfl

/-- The complete off-diagonal directed multigraph is loopless. -/
theorem isLoopless_offDiagMultigraph (S : Type*) :
    (offDiagMultigraph S).IsLoopless := fun e ↦ e.property

/-- Outgoing Laplacian of `Matrix.offDiagMultigraph S` weighted by off-diagonal entries of a
zero-row-sum matrix `Q` equals `-Q`. -/
theorem outLaplacianMatrix_offDiagMultigraph_eq_neg {R : Type*} [Fintype S] [DecidableEq S]
    [CommRing R] {Q : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) :
    (offDiagMultigraph S).outLaplacianMatrix (fun e ↦ Q e.val.1 e.val.2) = -Q := by
  classical
  let G := offDiagMultigraph S
  let w : {p : S × S // p.1 ≠ p.2} → R := fun e ↦ Q e.val.1 e.val.2
  ext u v; rw [DirectedMultigraph.outLaplacianMatrix_apply, Matrix.neg_apply]
  have hout : (∑ e ∈ G.outEdges u, w e) = ∑ j ∈ Finset.univ.erase u, Q u j :=
    Finset.sum_bij (fun e _ ↦ e.val.2)
      (fun e he ↦ Finset.mem_erase.mpr
        ⟨by rw [← (G.mem_outEdges u e).mp he]; exact e.property.symm, Finset.mem_univ _⟩)
      (fun e₁ he₁ e₂ he₂ heq ↦ Subtype.ext (Prod.ext
        (((G.mem_outEdges u e₁).mp he₁).trans ((G.mem_outEdges u e₂).mp he₂).symm) heq))
      (fun j hj ↦ ⟨⟨(u, j), (Finset.mem_erase.mp hj).1.symm⟩, (G.mem_outEdges u _).mpr rfl, rfl⟩)
      (fun e he ↦ by have hs : e.val.1 = u := (G.mem_outEdges u e).mp he; simp [w, hs])
  by_cases huv : u = v
  · subst huv
    have hedge : (∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = u), w e) = 0 :=
      Finset.sum_eq_zero fun e he ↦ absurd
        (((G.mem_outEdges u e).mp (Finset.mem_filter.mp he).1).trans
          (Finset.mem_filter.mp he).2.symm) e.property
    have hsum : Q u u + ∑ j ∈ Finset.univ.erase u, Q u j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ u)]; exact hrow u
    rw [ite_eq_left rfl, hout, hedge, sub_zero]; exact eq_neg_of_add_eq_zero_right hsum
  · have hfilt : (G.outEdges u).filter (fun e ↦ G.tgt e = v) = {⟨(u, v), huv⟩} := by
      ext e; simp only [Finset.mem_filter, G.mem_outEdges, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2), fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    rw [ite_eq_right huv, hfilt, Finset.sum_singleton, zero_sub]

/-- A finite-state matrix `Q : Matrix S S ℝ` is an **irreducible Markov generator** if it is a
Markov generator and every pair of states is joined by positive off-diagonal transitions. -/
def IsIrreducibleGenerator [Fintype S] (Q : Matrix S S ℝ) : Prop :=
  Q.IsMarkovGenerator ∧ ∀ u v : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) u v

theorem isIrreducibleGenerator_def [Fintype S] (Q : Matrix S S ℝ) : Q.IsIrreducibleGenerator ↔
    Q.IsMarkovGenerator ∧ ∀ u v : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) u v :=
  Iff.rfl

@[simp, grind =] theorem isIrreducibleGenerator_iff [Fintype S] {Q : Matrix S S ℝ} :
    Q.IsIrreducibleGenerator ↔ Q.IsMarkovGenerator ∧
      ∀ u v : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) u v := Iff.rfl

theorem IsIrreducibleGenerator.isMarkovGenerator [Fintype S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : Q.IsMarkovGenerator := hQ.1

theorem IsIrreducibleGenerator.reachable [Fintype S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (u v : S) :
    Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) u v := hQ.2 u v

private lemma exists_pos_path_offDiagPart [DecidableEq S] {Q : Matrix S S ℝ} {i j : S}
    (h : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) i j) (hij : i ≠ j) :
    ∃ p : @Quiver.Path S Q.offDiagPart.toQuiver i j,
      0 < @Quiver.Path.length S Q.offDiagPart.toQuiver i j p := by
  let : Quiver S := Q.offDiagPart.toQuiver
  induction h with
  | refl => exact absurd rfl hij
  | @tail b c _ hbc ih =>
    have hpos : 0 < Q.offDiagPart b c := by
      simpa [Matrix.offDiagPart_apply_of_ne Q hbc.1] using hbc.2
    by_cases hib : i = b
    · subst hib; exact ⟨@Quiver.Hom.toPath S Q.offDiagPart.toQuiver i c (PLift.up hpos),
        by rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
    · obtain ⟨p, _⟩ := ih hib
      exact ⟨@Quiver.Path.cons S Q.offDiagPart.toQuiver i b c p (PLift.up hpos),
        by rw [Quiver.Path.length_cons]; exact Nat.succ_pos _⟩

private lemma reflTransGen_of_path_offDiagPart [DecidableEq S] {Q : Matrix S S ℝ} {i j : S}
    (p : @Quiver.Path S Q.offDiagPart.toQuiver i j) :
    Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) i j := by
  let : Quiver S := Q.offDiagPart.toQuiver
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons b c _ e ih =>
    have hne : b ≠ c := fun h ↦ by
      subst h; have hp : 0 < Q.offDiagPart b b := e.down
      rw [Matrix.offDiagPart_apply_diag] at hp; exact lt_irrefl 0 hp
    exact ih.tail ⟨hne, by simpa [Matrix.offDiagPart_apply_of_ne Q hne] using e.down⟩

/-- On a nontrivial finite state space, `Q.IsIrreducibleGenerator` is equivalent to `Q` being a
Markov generator whose off-diagonal part `Matrix.offDiagPart Q` is `Matrix.IsIrreducible`. -/
theorem isIrreducibleGenerator_iff_isMarkovGenerator_and_isIrreducible_offDiagPart
    [Fintype S] [DecidableEq S] [Nontrivial S] (Q : Matrix S S ℝ) :
    Q.IsIrreducibleGenerator ↔ Q.IsMarkovGenerator ∧ (Matrix.offDiagPart Q).IsIrreducible := by
  refine ⟨fun ⟨hM, hreach⟩ ↦ ⟨hM, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩, fun ⟨hM, hI⟩ ↦ ⟨hM, fun i j ↦ ?_⟩⟩
  · by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne Q hij]; exact hM.offDiag hij
  · let : Quiver S := Q.offDiagPart.toQuiver
    by_cases hij : i = j
    · subst hij; obtain ⟨k, hki⟩ := exists_ne i
      obtain ⟨p₁, _⟩ := exists_pos_path_offDiagPart (hreach i k) hki.symm
      obtain ⟨p₂, _⟩ := exists_pos_path_offDiagPart (hreach k i) hki
      exact ⟨@Quiver.Path.comp S Q.offDiagPart.toQuiver i k i p₁ p₂,
        by rw [Quiver.Path.length_comp]; omega⟩
    · exact exists_pos_path_offDiagPart (hreach i j) hij
  · obtain ⟨p, _⟩ := hI.connected i j; exact reflTransGen_of_path_offDiagPart p

end OffDiagAndIrreducible

section ForestChoiceAndMatrixTree
variable {S : Type*}

/-- An `H`-rooted spanning acyclic forest choice `φ : {v : S // v ∉ H} → S`. -/
def IsForestChoice (H : Finset S) (φ : {v : S // v ∉ H} → S) : Prop :=
  (∀ v, φ v ≠ v.val) ∧ ∀ v : {v : S // v ∉ H},
    ∃ h ∈ H, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ∉ H, φ ⟨x, hx⟩ = y) v.val h

theorem isForestChoice_def (H : Finset S) (φ : {v : S // v ∉ H} → S) :
    IsForestChoice H φ ↔ (∀ v, φ v ≠ v.val) ∧ ∀ v : {v : S // v ∉ H},
      ∃ h ∈ H, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ∉ H, φ ⟨x, hx⟩ = y) v.val h := Iff.rfl

section ForestStep
variable [DecidableEq S]

/-- Stopped iteration map `x ↦ if x ∈ H then x else φ ⟨x, _⟩`. -/
def forestStep (H : Finset S) (φ : {v : S // v ∉ H} → S) (x : S) : S :=
  if hx : x ∈ H then x else φ ⟨x, hx⟩

@[simp] theorem forestStep_of_mem {H : Finset S} (φ : {v : S // v ∉ H} → S) {x : S} (hx : x ∈ H) :
    forestStep H φ x = x := by simp [forestStep, hx]

@[simp] theorem forestStep_of_notMem {H : Finset S} (φ : {v : S // v ∉ H} → S) {x : S}
    (hx : x ∉ H) : forestStep H φ x = φ ⟨x, hx⟩ := by simp [forestStep, hx]

private lemma reflTransGen_forestStep_iterate (H : Finset S) (φ : {v : S // v ∉ H} → S)
    (n : ℕ) (x : S) :
    Relation.ReflTransGen (fun a b ↦ ∃ ha : a ∉ H, φ ⟨a, ha⟩ = b) x ((forestStep H φ)^[n] x) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hy : (forestStep H φ)^[n] x ∈ H
    · rw [forestStep_of_mem φ hy]; exact ih
    · rw [forestStep_of_notMem φ hy]; exact ih.tail ⟨hy, rfl⟩

/-- Characterization of `Matrix.IsForestChoice` via iterates of `forestStep` reaching `H`. -/
theorem isForestChoice_iff_exists_iterate (H : Finset S) (φ : {v : S // v ∉ H} → S) :
    IsForestChoice H φ ↔
      (∀ v, φ v ≠ v.val) ∧ ∀ v : {v : S // v ∉ H}, ∃ n : ℕ, (forestStep H φ)^[n] v.val ∈ H := by
  refine and_congr Iff.rfl (forall_congr' fun v ↦ ⟨?_, fun ⟨n, hn⟩ ↦
    ⟨(forestStep H φ)^[n] v.val, hn, reflTransGen_forestStep_iterate H φ n v.val⟩⟩)
  rintro ⟨h, hh, hreach⟩
  suffices key : ∀ a : S, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ∉ H, φ ⟨x, hx⟩ = y) a h →
      ∃ n : ℕ, (forestStep H φ)^[n] a ∈ H from key v.val hreach
  intro a ha; induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hh⟩
  | @head c d hcd _ ih =>
    obtain ⟨hc, rfl⟩ := hcd; obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply, forestStep_of_notMem φ hc]⟩

end ForestStep

private inductive PosPathToSet (Q : Matrix S S ℝ) (H : Finset S) : ℕ → S → Prop
  | zero {h : S} (hh : h ∈ H) : PosPathToSet Q H 0 h
  | step {n : ℕ} {u v : S} : u ≠ v → 0 < Q u v → PosPathToSet Q H n v →
      PosPathToSet Q H (n + 1) u

private lemma exists_posPathToSet_of_isIrreducibleGenerator [Fintype S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {H : Finset S} (hH : H.Nonempty) (u : S) :
    ∃ n : ℕ, PosPathToSet Q H n u := by
  obtain ⟨h₀, hh₀⟩ := hH; have hr := hQ.reachable u h₀
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, PosPathToSet.zero hh₀⟩
  | @head _ _ hab _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, PosPathToSet.step hab.1 hab.2 hn⟩

variable [Fintype S] [DecidableEq S]

private noncomputable def contractedAcyclicEquivForestChoice (H : Finset S) (hH : H.Nonempty) :
    {ψ : {x : Quotient (DirectedMultigraph.contractSetSetoid H) //
        x ≠ DirectedMultigraph.contractRoot H hH} → {p : S × S // p.1 ≠ p.2} //
      ((offDiagMultigraph S).contractSet H).IsAcyclicChoice
        (DirectedMultigraph.contractRoot H hH) ψ} ≃
      {φ : {v : S // v ∉ H} → S // IsForestChoice H φ} := by
  classical
  let G := offDiagMultigraph S; let GH := G.contractSet H
  let root := DirectedMultigraph.contractRoot H hH
  let eV := DirectedMultigraph.contractSetEquivCompl H hH
  let q : S → Quotient (DirectedMultigraph.contractSetSetoid H) :=
    Quotient.mk (DirectedMultigraph.contractSetSetoid H)
  refine
    { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨fun v ↦ (ψ (eV v)).val.2, fun v ↦ ?_, fun v ↦ ?_⟩
      invFun := fun ⟨φ, hφ⟩ ↦
        ⟨fun x ↦ ⟨((eV.symm x).val, φ (eV.symm x)), (hφ.1 _).symm⟩, fun x ↦ ?_, fun x ↦ ?_⟩
      left_inv := fun ⟨ψ, hψ⟩ ↦ Subtype.ext <| funext fun x ↦ ?_
      right_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext <| funext fun v ↦ by simp [eV.symm_apply_apply v] }
  · have heq : (ψ (eV v)).val.1 = v.val :=
      (DirectedMultigraph.mk_eq_mk_of_notMem v.property).mp (hψ.1 (eV v))
    exact fun h ↦ (ψ (eV v)).property (heq.trans h.symm)
  · have key : ∀ a, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ≠ root, GH.tgt (ψ ⟨x, hx⟩) = y) a
        root → ∀ u, u ∉ H → q u = a → ∃ h ∈ H,
          Relation.ReflTransGen (fun x y ↦ ∃ hx : x ∉ H, (ψ (eV ⟨x, hx⟩)).val.2 = y) u h := by
      intro a ha; induction ha using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact fun u hu hq ↦ absurd ((DirectedMultigraph.mk_eq_contractRoot_iff hH u).mp hq) hu
      | @head a b hab _ ih =>
        intro u hu hq; obtain ⟨ha', htgt⟩ := hab
        have hqy : q (ψ (eV ⟨u, hu⟩)).val.2 = b := by
          rw [← htgt, ← (show eV ⟨u, hu⟩ = ⟨a, ha'⟩ from Subtype.ext hq)]; rfl
        by_cases hy : (ψ (eV ⟨u, hu⟩)).val.2 ∈ H
        · exact ⟨_, hy, Relation.ReflTransGen.single ⟨hu, rfl⟩⟩
        · obtain ⟨h, hh, hrec⟩ := ih _ hy hqy
          exact ⟨h, hh, Relation.ReflTransGen.head ⟨hu, rfl⟩ hrec⟩
    exact key (eV v).val (hψ.2 (eV v)) v.val v.property rfl
  · exact congrArg Subtype.val (eV.apply_symm_apply x)
  · obtain ⟨v, rfl⟩ := eV.surjective x; obtain ⟨h, hh, hrec⟩ := hφ.2 v
    have key : ∀ {a : S}, Relation.ReflTransGen (fun u w ↦ ∃ hu : u ∉ H, φ ⟨u, hu⟩ = w) a h →
        Relation.ReflTransGen (fun y z ↦ ∃ hy : y ≠ root,
          GH.tgt ⟨((eV.symm ⟨y, hy⟩).val, φ (eV.symm ⟨y, hy⟩)), (hφ.1 _).symm⟩ = z)
            (q a) root := by
      intro a hab; induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => dsimp only [q]; rw [(DirectedMultigraph.mk_eq_contractRoot_iff hH h).mpr hh]
      | @head a c hac _ ih =>
        obtain ⟨ha, rfl⟩ := hac; have ha_ne : q a ≠ root := (eV ⟨a, ha⟩).property
        refine Relation.ReflTransGen.head ⟨ha_ne, ?_⟩ ih
        exact congrArg (fun u ↦ q (φ u)) (eV.symm_apply_apply ⟨a, ha⟩)
    exact key hrec
  · obtain ⟨v, rfl⟩ := eV.surjective x
    have heq1 : (ψ (eV v)).val.1 = v.val :=
      (DirectedMultigraph.mk_eq_mk_of_notMem v.property).mp (hψ.1 (eV v))
    exact Subtype.ext (Prod.ext (by simp [eV.symm_apply_apply v, heq1])
      (by simp [eV.symm_apply_apply v]))

/-- **Quotient Matrix-Tree Formula**: for any zero-row-sum matrix `Q : Matrix S S R` over a
commutative ring `R` and any nonempty `H : Finset S`, `(-1) ^ (|S| - |H|) * Q.complPrincipalMinor H`
equals the sum of edge-weight products over all `H`-rooted spanning acyclic forest choices. -/
theorem neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice {R : Type*} [CommRing R]
    {Q : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) {H : Finset S} (hH : H.Nonempty) :
    (-1 : R) ^ (Fintype.card S - H.card) * Q.complPrincipalMinor H =
      ∑ φ ∈ @Finset.filter _ (IsForestChoice H) (Classical.decPred _) Finset.univ,
        ∏ v : {v : S // v ∉ H}, Q v.val (φ v) := by
  classical
  let G := offDiagMultigraph S
  let w : {p : S × S // p.1 ≠ p.2} → R := fun e ↦ Q e.val.1 e.val.2
  let GH := G.contractSet H; let root := DirectedMultigraph.contractRoot H hH
  let eV := DirectedMultigraph.contractSetEquivCompl H hH
  have hsub : ((GH.outLaplacianMatrix w).submatrix Subtype.val Subtype.val).submatrix eV eV =
      -(Q.submatrix Subtype.val Subtype.val) := by
    ext u v; simp only [Matrix.submatrix_apply, Matrix.neg_apply, eV,
      DirectedMultigraph.contractSetEquivCompl_apply_coe]
    have hmk_out : GH.outEdges (Quotient.mk (DirectedMultigraph.contractSetSetoid H) u.val) =
        G.outEdges u.val := by
      ext e; simp only [DirectedMultigraph.mem_outEdges, DirectedMultigraph.contractSet_src,
        DirectedMultigraph.mk_eq_mk_of_notMem u.property, GH, G]
    have hfilt : (G.outEdges u.val).filter (fun e ↦ GH.tgt e =
          Quotient.mk (DirectedMultigraph.contractSetSetoid H) v.val) =
        (G.outEdges u.val).filter (fun e ↦ G.tgt e = v.val) := by
      ext e; simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges,
        DirectedMultigraph.contractSet_tgt, DirectedMultigraph.mk_eq_mk_of_notMem v.property, GH, G]
    rw [DirectedMultigraph.outLaplacianMatrix_apply, hmk_out, hfilt,
      if_congr (DirectedMultigraph.mk_eq_mk_of_notMem v.property) rfl rfl,
      ← DirectedMultigraph.outLaplacianMatrix_apply,
      outLaplacianMatrix_offDiagMultigraph_eq_neg hrow]; rfl
  have hdet : (-1 : R) ^ (Fintype.card S - H.card) * Q.complPrincipalMinor H =
      GH.arborescenceWeightSum w root := by
    have hdet' := congrArg Matrix.det hsub
    rw [Matrix.det_submatrix_equiv_self eV, Matrix.det_neg, Fintype.card_subtype_compl,
      Fintype.card_coe, ← complPrincipalMinor_def,
      GH.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w root] at hdet'
    exact hdet'.symm
  rw [hdet, DirectedMultigraph.arborescenceWeightSum_def, Finset.sum_subtype
    (p := GH.IsInArborescence root) (F := inferInstance)
    (@Finset.filter _ (GH.IsInArborescence root) (Classical.decPred _) Finset.univ)
    (fun _ ↦ by simp) (fun T ↦ ∏ e ∈ T, w e)]
  have hsum1 := Fintype.sum_equiv (GH.inArborescenceEquivAcyclicChoice root).symm
    (fun ψ ↦ ∏ x, w (ψ.val x)) (fun T ↦ ∏ e ∈ T.val, w e) fun ψ ↦ by
    rw [DirectedMultigraph.inArborescenceEquivAcyclicChoice_symm_coe]
    exact (Finset.prod_image fun x₁ _ x₂ _ heq ↦
      Subtype.ext
        ((ψ.property.1 x₁).symm.trans ((congrArg GH.src heq).trans (ψ.property.1 x₂)))).symm
  have hsum2 := Fintype.sum_equiv (contractedAcyclicEquivForestChoice H hH)
    (fun ψ ↦ ∏ x, w (ψ.val x)) (fun φ ↦ ∏ v : {v : S // v ∉ H}, Q v.val (φ.val v)) fun ψ ↦
      (Fintype.prod_equiv eV _ _ fun v ↦ by
        have heq : (ψ.val (eV v)).val.1 = v.val :=
          (DirectedMultigraph.mk_eq_mk_of_notMem v.property).mp (ψ.property.1 (eV v))
        dsimp only [contractedAcyclicEquivForestChoice, w, eV]
        exact (congrArg (fun a ↦ Q a (ψ.val (eV v)).val.2) heq).symm).symm
  rw [← hsum1, hsum2, Finset.sum_subtype (p := IsForestChoice H) (F := inferInstance)
    (@Finset.filter _ (IsForestChoice H) (Classical.decPred _) Finset.univ)
    (fun _ ↦ by simp) (fun φ ↦ ∏ v : {v : S // v ∉ H}, Q v.val (φ v))]

/-- For an irreducible generator `Q`, every nonempty `H : Finset S` has strictly positive signed
complementary minor `0 < (-1) ^ (|S| - |H|) * Q.complPrincipalMinor H`. -/
theorem neg_one_pow_mul_complPrincipalMinor_pos_of_isIrreducibleGenerator {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {H : Finset S} (hH : H.Nonempty) :
    0 < (-1 : ℝ) ^ (Fintype.card S - H.card) * Q.complPrincipalMinor H := by
  classical
  rw [neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hQ.isMarkovGenerator.row_sum hH]
  have hex := exists_posPathToSet_of_isIrreducibleGenerator hQ hH
  let d : S → ℕ := fun u ↦ Nat.find (hex u)
  have hstep_ex :
      ∀ v : {v : S // v ∉ H}, ∃ w : S, v.val ≠ w ∧ 0 < Q v.val w ∧ d w < d v.val := fun v ↦ by
    have hd_pos : 0 < d v.val := by
      rcases Nat.eq_zero_or_pos (d v.val) with h0 | hpos
      · have hspec : PosPathToSet Q H (d v.val) v.val := Nat.find_spec (hex v.val)
        rw [h0] at hspec
        cases hspec with | zero hv => exact absurd hv v.property
      · exact hpos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    have hspec : PosPathToSet Q H (d v.val) v.val := Nat.find_spec (hex v.val)
    rw [hm] at hspec
    cases hspec with | @step _ _ w hvw hpos hw =>
      exact ⟨w, hvw, hpos, hm ▸ Nat.lt_succ_of_le (Nat.find_le hw)⟩
  let φ₀ : {v : S // v ∉ H} → S := fun v ↦ Classical.choose (hstep_ex v)
  have hφ₀ := fun v ↦ Classical.choose_spec (hstep_ex v)
  have hφ₀_mem : IsForestChoice H φ₀ := by
    rw [isForestChoice_iff_exists_iterate]; refine ⟨fun v ↦ (hφ₀ v).1.symm, fun v ↦ ?_⟩
    suffices h : ∀ k u, d u ≤ k → ∃ n, (forestStep H φ₀)^[n] u ∈ H from h (d v.val) v.val le_rfl
    intro k; induction k with
    | zero =>
      intro u hu; have hspec : PosPathToSet Q H (d u) u := Nat.find_spec (hex u)
      rw [Nat.eq_zero_of_le_zero hu] at hspec; cases hspec with | zero hh => exact ⟨0, hh⟩
    | succ k ih =>
      intro u hu; by_cases huH : u ∈ H
      · exact ⟨0, huH⟩
      · have hlt : d (φ₀ ⟨u, huH⟩) < d u := (hφ₀ ⟨u, huH⟩).2.2
        obtain ⟨n, hn⟩ := ih (φ₀ ⟨u, huH⟩) (by omega)
        exact ⟨n + 1, by rwa [Function.iterate_succ_apply, forestStep_of_notMem φ₀ huH]⟩
  have hprod_pos : 0 < ∏ v : {v : S // v ∉ H}, Q v.val (φ₀ v) :=
    Finset.prod_pos fun v _ ↦ (hφ₀ v).2.1
  have hterm_nonneg : ∀ φ ∈ Finset.univ.filter (IsForestChoice H),
      0 ≤ ∏ v : {v : S // v ∉ H}, Q v.val (φ v) := fun φ hφ ↦
    Finset.prod_nonneg fun v _ ↦ hQ.isMarkovGenerator.offDiag ((Finset.mem_filter.mp hφ).2.1 v).symm
  exact lt_of_lt_of_le hprod_pos
    (Finset.single_le_sum hterm_nonneg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ₀_mem⟩))

/-- For an irreducible Markov generator `Q`, `0 < (-1) ^ (|S| - 1) * Q.complPrincipalMinor {j}`.
-/
theorem neg_one_pow_mul_complPrincipalMinor_singleton_pos {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (j : S) :
    0 < (-1 : ℝ) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {j} := by
  simpa using neg_one_pow_mul_complPrincipalMinor_pos_of_isIrreducibleGenerator hQ
    (Finset.singleton_nonempty j)

/-- For an irreducible Markov generator `Q` on a nonempty state space,
`0 < (-1) ^ (|S| - 1) * Q.cycleFluxDenominator`. -/
theorem neg_one_pow_mul_cycleFluxDenominator_pos [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    0 < (-1 : ℝ) ^ (Fintype.card S - 1) * Q.cycleFluxDenominator := by
  rw [cycleFluxDenominator_def, Finset.mul_sum]
  exact Finset.sum_pos (fun j _ ↦ neg_one_pow_mul_complPrincipalMinor_singleton_pos hQ j)
    Finset.univ_nonempty

/-- For an irreducible Markov generator `Q` on a nonempty state space, `Q.cycleFluxDenominator ≠ 0`.
-/
theorem cycleFluxDenominator_ne_zero [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : Q.cycleFluxDenominator ≠ 0 := fun h0 ↦ by
  have hpos := neg_one_pow_mul_cycleFluxDenominator_pos hQ
  rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Every stationary weight `Q.stationaryWeight j` of an irreducible generator is positive. -/
theorem stationaryWeight_pos [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (j : S) : 0 < Q.stationaryWeight j := by
  rw [stationaryWeight_def,
    ← mul_div_mul_left _ _ (pow_ne_zero (Fintype.card S - 1) (by norm_num : (-1 : ℝ) ≠ 0))]
  exact div_pos (neg_one_pow_mul_complPrincipalMinor_singleton_pos hQ j)
    (neg_one_pow_mul_cycleFluxDenominator_pos hQ)

/-- Stationary weights of an irreducible Markov generator sum to `1`. -/
theorem sum_stationaryWeight_eq_one [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : ∑ j : S, Q.stationaryWeight j = 1 :=
  sum_stationaryWeight_eq_one_of_ne_zero (cycleFluxDenominator_ne_zero hQ)

/-- For any zero-row-sum matrix `Q : Matrix S S R` on a nonempty finite state space, the vector of
singleton complementary principal minors is a left null vector of `Q`. -/
theorem complPrincipalMinor_singleton_vecMul_eq_zero [Nonempty S] {R : Type*} [CommRing R]
    {Q : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) :
    (fun i : S ↦ Q.complPrincipalMinor {i}) ᵥ* Q = 0 := by
  let G := offDiagMultigraph S
  let w : {p : S × S // p.1 ≠ p.2} → R := fun e ↦ Q e.val.1 e.val.2
  have hL : G.outLaplacianMatrix w = -Q := outLaplacianMatrix_offDiagMultigraph_eq_neg hrow
  have hmul : (-Q).adjugate * (-Q) = 0 := by
    rw [Matrix.adjugate_mul, ← hL, G.det_outLaplacianMatrix_eq_zero w, zero_smul]
  have hadj : ∀ v r : S, (-Q).adjugate v r =
      (-1 : R) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {r} := fun v r ↦ by
    rw [← hL, G.adjugate_outLaplacianMatrix w v r,
      ← G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w r, hL]
    let e : {x : S // x ≠ r} ≃ {x : S // x ∉ ({r} : Finset S)} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    have hsub : ((-Q).submatrix (fun x : {v : S // v ≠ r} ↦ x.val)
          (fun x : {v : S // v ≠ r} ↦ x.val)) =
        -(Q.submatrix Subtype.val Subtype.val).submatrix e e := by ext a b; rfl
    have h1 : Fintype.card {x : S // x = r} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨r, rfl⟩, fun x ↦ Subtype.ext x.property⟩
    rw [hsub, Matrix.det_neg, Fintype.card_subtype_compl, h1,
      Matrix.det_submatrix_equiv_self e, ← complPrincipalMinor_def]
  obtain ⟨v₀⟩ := ‹Nonempty S›; ext j
  have hentry : ∑ i : S, (-Q).adjugate v₀ i * (-Q i j) = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hmul v₀) j
  simp_rw [hadj v₀] at hentry
  have hfact : (-1 : R) ^ (Fintype.card S - 1) * (-∑ i : S, Q.complPrincipalMinor {i} * Q i j) =
      0 := by
    calc _ = ∑ i : S, (-1 : R) ^ (Fintype.card S - 1) * Q.complPrincipalMinor {i} * (-Q i j) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := hentry
  have hpow2 : (-1 : R) ^ (Fintype.card S - 1) * (-1 : R) ^ (Fintype.card S - 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hneg := congrArg (fun z ↦ (-1 : R) ^ (Fintype.card S - 1) * z) hfact
  rw [← mul_assoc, hpow2, one_mul, mul_zero, neg_eq_zero] at hneg
  simpa [Matrix.vecMul, dotProduct] using hneg

/-- Stationary weights annihilate `Q` on the left for every zero-row-sum matrix over a field. -/
theorem stationaryWeight_vecMul_eq_zero_of_row_sum [Nonempty S] {K : Type*} [Field K]
    {Q : Matrix S S K} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) : Q.stationaryWeight ᵥ* Q = 0 := by
  ext j; simp only [Matrix.vecMul, dotProduct, stationaryWeight_def, Pi.zero_apply,
    div_mul_eq_mul_div, ← Finset.sum_div]
  have h0 := congrFun (complPrincipalMinor_singleton_vecMul_eq_zero hrow) j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h0; rw [h0, zero_div]

/-- Stationary distribution of an irreducible Markov generator satisfies
`Q.stationaryWeight ᵥ* Q = 0`. -/
theorem stationaryWeight_vecMul_eq_zero [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : Q.stationaryWeight ᵥ* Q = 0 :=
  stationaryWeight_vecMul_eq_zero_of_row_sum hQ.isMarkovGenerator.row_sum

private lemma neg_one_pow_cycle_sign {R : Type*} [CommRing R] {c : Cycle S} (hc : c.IsSimpleCycle) :
    (-1 : R) ^ (Fintype.card S - 1) * (-1 : R) ^ (c.length - 1) =
      (-1 : R) ^ (Fintype.card S - c.toFinset.card) := by
  have hlen_le : c.length ≤ Fintype.card S :=
    (Cycle.card_toFinset_eq_length hc.nodup) ▸ Finset.card_le_univ c.toFinset
  have hlen2 : 2 ≤ c.length := hc.two_le_length
  have hexp : Fintype.card S - 1 + (c.length - 1) =
      2 * (c.length - 1) + (Fintype.card S - c.toFinset.card) := by
    rw [Cycle.card_toFinset_eq_length hc.nodup]; omega
  rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma cycleFlux_eq_normalized_pos {Q : Matrix S S ℝ} {c : Cycle S}
    (hc : c.IsSimpleCycle) : Q.cycleFlux c =
      (Q.cycleEdgeProd c * ((-1 : ℝ) ^ (Fintype.card S - c.toFinset.card) *
          Q.complPrincipalMinor c.toFinset)) /
        ((-1 : ℝ) ^ (Fintype.card S - 1) * Q.cycleFluxDenominator) := by
  rw [cycleFlux_def,
    ← mul_div_mul_left _ _ (pow_ne_zero (Fintype.card S - 1) (by norm_num : (-1 : ℝ) ≠ 0))]
  congr 1
  calc (-1 : ℝ) ^ (Fintype.card S - 1) *
        ((-1 : ℝ) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor c.toFinset)
      = Q.cycleEdgeProd c * (((-1 : ℝ) ^ (Fintype.card S - 1) * (-1 : ℝ) ^ (c.length - 1)) *
          Q.complPrincipalMinor c.toFinset) := by ring
    _ = _ := by rw [neg_one_pow_cycle_sign hc]

/-- For an irreducible Markov generator `Q` on a nonempty state space, `0 ≤ Q.cycleFlux c`. -/
theorem cycleFlux_nonneg_of_isSimpleCycle [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {c : Cycle S} (hc : c.IsSimpleCycle) : 0 ≤ Q.cycleFlux c := by
  rw [cycleFlux_eq_normalized_pos hc]
  have hedge : 0 ≤ Q.cycleEdgeProd c := by
    rw [Q.cycleEdgeProd_eq_prod_next hc.nodup]
    exact Finset.prod_nonneg fun u _ ↦ hQ.isMarkovGenerator.offDiag
      (Cycle.next_ne_self_of_isSimpleCycle hc (Cycle.mem_toFinset.mp u.property)).symm
  exact div_nonneg (mul_nonneg hedge
    (neg_one_pow_mul_complPrincipalMinor_pos_of_isIrreducibleGenerator hQ
      hc.nonempty_toFinset).le) (neg_one_pow_mul_cycleFluxDenominator_pos hQ).le

/-- For an irreducible Markov generator `Q` and simple cycle `c`, `0 < Q.cycleFlux c` holds iff
`0 < Q x y` for every directed edge `(x, y)` of `c`. -/
theorem cycleFlux_pos_iff_of_isSimpleCycle [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {c : Cycle S} (hc : c.IsSimpleCycle) :
    0 < Q.cycleFlux c ↔ ∀ x y : S, c.hasDirectedEdge x y → 0 < Q x y := by
  rw [cycleFlux_eq_normalized_pos hc]
  have hF :=
    neg_one_pow_mul_complPrincipalMinor_pos_of_isIrreducibleGenerator hQ hc.nonempty_toFinset
  have hD := neg_one_pow_mul_cycleFluxDenominator_pos hQ
  rw [div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_right hF,
    Q.cycleEdgeProd_eq_prod_next hc.nodup]
  have hnn : ∀ u : c.toFinset,
      0 ≤ Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property)) := fun u ↦
    hQ.isMarkovGenerator.offDiag
      (Cycle.next_ne_self_of_isSimpleCycle hc (Cycle.mem_toFinset.mp u.property)).symm
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ Finset.prod_pos fun u _ ↦
    h u.val _
      ((Cycle.hasDirectedEdge_iff_next hc.nodup).mpr ⟨Cycle.mem_toFinset.mp u.property, rfl⟩)⟩
  obtain ⟨hx, rfl⟩ := (Cycle.hasDirectedEdge_iff_next hc.nodup).mp hxy
  by_contra h0; push Not at h0
  have hu0 : Q x (c.next hc.nodup x hx) = 0 :=
    le_antisymm h0 (hnn ⟨x, Cycle.mem_toFinset.mpr hx⟩)
  have hp0 :
      (∏ u : c.toFinset, Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨x, Cycle.mem_toFinset.mpr hx⟩) hu0
  linarith

end ForestChoiceAndMatrixTree

/-! ### 4. Qian--Qian--Qian algebraic edge-flux cycle decomposition -/

section QianDecomposition

private lemma simpleCycle_rotate_head_next {S : Type*} {c : Cycle S} (hc : c.IsSimpleCycle)
    {x y : S} (hxy : c.hasDirectedEdge x y) :
    ∃ t : List S, (x :: y :: t : List S).Nodup ∧ ((x :: y :: t : List S) : Cycle S) = c := by
  classical
  induction c using Quotient.inductionOn with | h l₀ =>
  simp only [Cycle.mk''_eq_coe] at hc hxy ⊢
  obtain ⟨hx, rfl⟩ := (Cycle.hasDirectedEdge_iff_next hc.nodup).mp hxy
  have hl₀ : l₀.Nodup := hc.nodup; have hx₀ : x ∈ l₀ := Cycle.mem_coe_iff.mp hx
  have hhead : (l₀.rotate (l₀.idxOf x)).head? = some x := by
    rw [List.head?_rotate (List.idxOf_lt_length_of_mem hx₀),
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx₀), List.getElem_idxOf]
  rcases hleq : l₀.rotate (l₀.idxOf x) with - | ⟨a, - | ⟨b, t⟩⟩
  · simp [hleq] at hhead
  · have hl_coe : ([a] : Cycle S) = (l₀ : Cycle S) :=
      Cycle.coe_eq_coe.mpr (hleq ▸ List.IsRotated.symm ⟨l₀.idxOf x, rfl⟩)
    have hlen := hc.two_le_length; rw [← hl_coe, Cycle.length_coe] at hlen; simp at hlen
  · rw [hleq] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hl_coe : ((a :: b :: t : List S) : Cycle S) = (l₀ : Cycle S) :=
      Cycle.coe_eq_coe.mpr (hleq ▸ List.IsRotated.symm ⟨l₀.idxOf a, rfl⟩)
    have hnd : (a :: b :: t).Nodup := hleq ▸ List.nodup_rotate.mpr hl₀
    have hed : (l₀ : Cycle S).hasDirectedEdge a b := by
      rw [← hl_coe, Cycle.hasDirectedEdge_iff, Cycle.edgeCycle_cons, Cycle.mem_coe_iff]; simp
    obtain ⟨_, hnext⟩ := (Cycle.hasDirectedEdge_iff_next hc.nodup).mp hed
    exact ⟨t, by simpa [← hnext] using hnd, by simpa [← hnext] using hl_coe⟩

private lemma iterate_mem_of_eqOn {S : Type*} {A : Finset S} {f₁ f₂ : S → S}
    (heq : ∀ u, u ∉ A → f₁ u = f₂ u) {k : ℕ} {u : S} (hk : f₁^[k] u ∈ A) :
    ∃ m : ℕ, f₂^[m] u ∈ A := by
  induction k generalizing u with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hu : u ∈ A
    · exact ⟨0, hu⟩
    · rw [Function.iterate_succ_apply, heq u hu] at hk
      obtain ⟨m, hm⟩ := ih hk; exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

private noncomputable def qianForward {S : Type*} [DecidableEq S] (x : S)
    (c : {c : Cycle S // c.IsSimpleCycle}) (ψ : {u : S // u ∉ c.val.toFinset} → S)
    (v : {v : S // v ∉ ({x} : Finset S)}) : S :=
  if hv : v.val ∈ c.val.toFinset then
    c.val.next c.property.nodup v.val (Cycle.mem_toFinset.mp hv)
  else ψ ⟨v.val, hv⟩

private lemma qianForward_iterate_list {S : Type*} [DecidableEq S] {x y : S}
    {c : {c : Cycle S // c.IsSimpleCycle}} {ψ : {u : S // u ∉ c.val.toFinset} → S}
    {t : List S} (hnd : (x :: y :: t).Nodup)
    (hcoe : ((x :: y :: t : List S) : Cycle S) = c.val)
    (i : ℕ) (hi : i ≤ (y :: t).length) :
    (forestStep {x} (qianForward x c ψ))^[i] y =
      if hi' : i < (y :: t).length then (y :: t)[i] else x := by
  let φ := qianForward x c ψ; let L := y :: t
  have hx_not_L : x ∉ L := (List.nodup_cons.mp hnd).1
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hi)]
    have hi_lt : i < L.length := Nat.lt_of_succ_le hi; simp only [L, hi_lt, ↓reduceDIte]
    have hmem : L[i] ∈ c.val.toFinset := by
      rw [← hcoe, Cycle.coe_toFinset, List.mem_toFinset]
      exact List.mem_cons_of_mem x (List.getElem_mem hi_lt)
    rw [forestStep_of_notMem φ (fun h ↦
      hx_not_L ((Finset.mem_singleton.mp h).symm ▸ List.getElem_mem hi_lt))]
    dsimp only [φ, qianForward]; rw [dite_eq_left hmem]
    have hed : c.val.hasDirectedEdge L[i] (if h : i + 1 < L.length then L[i + 1] else x) := by
      rw [← hcoe, Cycle.hasDirectedEdge_iff_next (Cycle.nodup_coe_iff.mpr hnd)]
      refine ⟨Cycle.mem_coe_iff.mpr (List.mem_cons_of_mem x (List.getElem_mem hi_lt)), ?_⟩
      have hxi : i + 1 < (x :: L).length := by simpa [L] using Nat.succ_lt_succ hi_lt
      have hn := List.next_getElem (x :: L) hnd (i + 1) hxi
      have hnext_eq : (x :: L).next L[i] (List.mem_cons_of_mem x (List.getElem_mem hi_lt)) =
          (x :: L).next (x :: L)[i + 1] (List.getElem_mem hxi) := rfl
      change (x :: L).next L[i] (List.mem_cons_of_mem x (List.getElem_mem hi_lt)) = _
      rw [hnext_eq, hn]
      by_cases hi1 : i + 1 < L.length
      · have hmod : (i + 1 + 1) % (x :: L).length = i + 2 := by
          rw [List.length_cons, Nat.mod_eq_of_lt (Nat.succ_lt_succ hi1)]
        simp only [hi1, ↓reduceDIte, hmod, List.getElem_cons_succ]
      · have hmod : (i + 1 + 1) % (x :: L).length = 0 := by
          rw [List.length_cons, show i + 1 = L.length by omega, Nat.mod_self]
        simp only [hi1, ↓reduceDIte, hmod, List.getElem_cons_zero]
    obtain ⟨_, hnext⟩ := (Cycle.hasDirectedEdge_iff_next c.property.nodup).mp hed; exact hnext

private lemma isForestChoice_qianForward {S : Type*} [DecidableEq S] {x y : S}
    {c : {c : Cycle S // c.IsSimpleCycle}} (hce : c.val.hasDirectedEdge x y)
    {ψ : {u : S // u ∉ c.val.toFinset} → S} (hψ : IsForestChoice c.val.toFinset ψ) :
    IsForestChoice {x} (qianForward x c ψ) := by
  let φ := qianForward x c ψ; rw [isForestChoice_iff_exists_iterate]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · dsimp only [φ, qianForward]; split_ifs with hv
    · exact Cycle.next_ne_self_of_isSimpleCycle c.property (Cycle.mem_toFinset.mp hv)
    · exact hψ.1 ⟨v.val, hv⟩
  · obtain ⟨t, hnd, hcoe⟩ := simpleCycle_rotate_head_next c.property hce; let L := y :: t
    have hreach_c : ∀ u ∈ c.val.toFinset, ∃ n : ℕ, (forestStep {x} φ)^[n] u = x := fun u hu ↦ by
      have hu_mem : u ∈ x :: L := by rwa [← List.mem_toFinset, ← Cycle.coe_toFinset, hcoe]
      rcases List.mem_cons.mp hu_mem with rfl | huL
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huL; refine ⟨L.length - i, ?_⟩
        have h1 := qianForward_iterate_list (ψ := ψ) hnd hcoe i hi.le
        have h2 := qianForward_iterate_list (ψ := ψ) hnd hcoe L.length le_rfl
        simp only [L, hi, ↓reduceDIte] at h1; simp only [L, lt_irrefl, ↓reduceDIte] at h2
        rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]; exact h2
    by_cases hvc : v.val ∈ c.val.toFinset
    · obtain ⟨n, hn⟩ := hreach_c v.val hvc; exact ⟨n, by rw [hn, Finset.mem_singleton]⟩
    · obtain ⟨n, hn⟩ :=
        ((isForestChoice_iff_exists_iterate c.val.toFinset ψ).mp hψ).2 ⟨v.val, hvc⟩
      have hx_in : x ∈ c.val.toFinset :=
        Cycle.mem_toFinset.mpr (Cycle.mem_of_hasDirectedEdge c.property.nodup hce).1
      have heqOn : ∀ u, u ∉ c.val.toFinset →
          forestStep c.val.toFinset ψ u = forestStep {x} φ u :=
        fun u hu ↦ by
          have hux : u ∉ ({x} : Finset S) := fun h ↦ hu (Finset.mem_singleton.mp h ▸ hx_in)
          rw [forestStep_of_notMem ψ hu, forestStep_of_notMem φ hux]
          dsimp only [φ, qianForward]; rw [dite_eq_right hu]
      obtain ⟨m, hm⟩ := iterate_mem_of_eqOn heqOn hn; obtain ⟨r, hr⟩ := hreach_c _ hm
      exact ⟨r + m, by rw [Function.iterate_add_apply, hr, Finset.mem_singleton]⟩

private lemma qian_sigma_ext {S : Type*} [DecidableEq S] {P : Cycle S → Prop}
    {Q : ∀ c : Cycle S, ({u : S // u ∉ c.toFinset} → S) → Prop}
    {c₁ c₂ : {c : Cycle S // P c}} {ψ₁ : {ψ // Q c₁.val ψ}} {ψ₂ : {ψ // Q c₂.val ψ}}
    (hc : c₁ = c₂) (hψ : ∀ u (hu₁ : u ∉ c₁.val.toFinset) (hu₂ : u ∉ c₂.val.toFinset),
      ψ₁.val ⟨u, hu₁⟩ = ψ₂.val ⟨u, hu₂⟩) :
    (⟨c₁, ψ₁⟩ : Σ c : {c : Cycle S // P c}, {ψ // Q c.val ψ}) = ⟨c₂, ψ₂⟩ := by
  cases hc; congr 1; ext ⟨u, hu⟩; exact hψ u hu hu

variable {S : Type*} [Fintype S] [DecidableEq S]

private noncomputable def qianCycleBijection {x y : S} (hxy : x ≠ y) :
    (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ c.hasDirectedEdge x y},
        {ψ : {u : S // u ∉ c.val.toFinset} → S // IsForestChoice c.val.toFinset ψ}) ≃
      {φ : {v : S // v ∉ ({x} : Finset S)} → S // IsForestChoice {x} φ} := by
  classical
  let reach : ∀ φ : {φ : {v : S // v ∉ ({x} : Finset S)} → S // IsForestChoice {x} φ},
      ∃ n : ℕ, (forestStep {x} φ.val)^[n] y = x := fun φ ↦ by
    obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate {x} φ.val).mp φ.property).2
      ⟨y, by simpa using hxy.symm⟩
    exact ⟨n, Finset.mem_singleton.mp hn⟩
  let N := fun φ ↦ Nat.find (reach φ)
  have hN_pos : ∀ φ, 0 < N φ := fun φ ↦ by
    by_contra h0; have hspec : (forestStep {x} φ.val)^[N φ] y = x := Nat.find_spec (reach φ)
    rw [Nat.eq_zero_of_not_pos h0, Function.iterate_zero_apply] at hspec; exact hxy hspec.symm
  let mkList := fun φ ↦ x :: (List.range (N φ)).map (fun i ↦ (forestStep {x} φ.val)^[i] y)
  have hNodup : ∀ φ, (mkList φ).Nodup := fun φ ↦ by
    rw [List.nodup_cons]; refine ⟨fun hmem ↦ ?_, ?_⟩
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
      exact Nat.find_min (reach φ) (List.mem_range.mp hi) heq
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; change i ∈ List.range (N φ) at hi; change j ∈ List.range (N φ) at hj
      rw [List.mem_range] at hi hj; by_contra hij
      have hbad : ∀ {a b : ℕ}, a < b → b < N φ → (forestStep {x} φ.val)^[a] y =
          (forestStep {x} φ.val)^[b] y → False := fun {a b} hab hb hEq ↦ by
        have hstep : (forestStep {x} φ.val)^[a + (N φ - b)] y = x := by
          rw [add_comm, Function.iterate_add_apply, hEq, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hb.le]; exact Nat.find_spec (reach φ)
        exact Nat.find_min (reach φ) (show a + (N φ - b) < N φ by omega) hstep
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hbad hlt hj heq
      · exact hbad hlt hi heq.symm
  have hCycOk : ∀ φ, ((mkList φ : List S) : Cycle S).IsSimpleCycle ∧
      ((mkList φ : List S) : Cycle S).hasDirectedEdge x y := fun φ ↦ by
    have hnd := hNodup φ; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hN_pos φ).ne'
    refine ⟨⟨Cycle.nodup_coe_iff.mpr hnd, (Cycle.nontrivial_coe_nodup_iff hnd).mpr
      (by simp [mkList, hm])⟩, ?_⟩
    have hlist : mkList φ = x :: y :: ((List.range m).map
        (fun i ↦ (forestStep {x} φ.val)^[i + 1] y)) := by
      simp only [mkList, hm, List.range_succ_eq_map, List.map_cons, Function.iterate_zero_apply,
        List.map_map]; rfl
    change (x, y) ∈ ((mkList φ : List S) : Cycle S).edgeCycle
    rw [hlist, Cycle.edgeCycle_cons, Cycle.mem_coe_iff]; simp
  let invC : _ → {c : Cycle S // c.IsSimpleCycle ∧ c.hasDirectedEdge x y} :=
    fun φ ↦ ⟨mkList φ, hCycOk φ⟩
  have hx_mem : ∀ φ, x ∈ (invC φ).val.toFinset := fun φ ↦ by
    change x ∈ ((mkList φ : List S) : Cycle S).toFinset
    rw [Cycle.coe_toFinset, List.mem_toFinset]; exact List.mem_cons_self
  let invPsi : ∀ φ, {u : S // u ∉ (invC φ).val.toFinset} → S := fun φ u ↦
    φ.val ⟨u.val, fun hux ↦ u.property (by rw [Finset.mem_singleton.mp hux]; exact hx_mem φ)⟩
  have hPsiOk : ∀ φ, IsForestChoice (invC φ).val.toFinset (invPsi φ) := fun φ ↦ by
    rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ φ.property.1 _, fun u ↦ ?_⟩
    have hu_ne : u.val ∉ ({x} : Finset S) := fun h ↦
      u.property (by rw [Finset.mem_singleton.mp h]; exact hx_mem φ)
    obtain ⟨n, hn⟩ :=
      ((isForestChoice_iff_exists_iterate {x} φ.val).mp φ.property).2 ⟨u.val, hu_ne⟩
    have hn' : (forestStep {x} φ.val)^[n] u.val ∈ (invC φ).val.toFinset := by
      rw [Finset.mem_singleton.mp hn]; exact hx_mem φ
    exact iterate_mem_of_eqOn (fun w hw ↦ by
      rw [forestStep_of_notMem _ (fun h ↦ hw (by rw [Finset.mem_singleton.mp h]; exact hx_mem φ)),
        forestStep_of_notMem _ hw]) hn'
  refine
    { toFun := fun ⟨c, ψ⟩ ↦ ⟨qianForward x ⟨c.val, c.property.1⟩ ψ.val,
        isForestChoice_qianForward c.property.2 ψ.property⟩
      invFun := fun φ ↦ ⟨invC φ, ⟨invPsi φ, hPsiOk φ⟩⟩
      left_inv := ?_, right_inv := ?_ }
  · rintro ⟨⟨c, hc, hce⟩, ⟨ψ, hψ⟩⟩
    let φ := qianForward x ⟨c, hc⟩ ψ
    have hφ : IsForestChoice {x} φ := isForestChoice_qianForward hce hψ
    have hc_eq : invC ⟨φ, hφ⟩ = ⟨c, hc, hce⟩ := by
      obtain ⟨t, hnd, hcoe⟩ := simpleCycle_rotate_head_next hc hce
      let L := y :: t; have hx_not_L : x ∉ L := (List.nodup_cons.mp hnd).1
      have hiter_L := qianForward_iterate_list (c := ⟨c, hc⟩) (ψ := ψ) hnd hcoe
      have hN_eq : N ⟨φ, hφ⟩ = L.length := le_antisymm
        (Nat.find_le (by
          have h : (forestStep {x} φ)^[L.length] y = _ := hiter_L L.length le_rfl
          simpa [L] using h)) (by
          by_contra hlt; push Not at hlt; have hspec := Nat.find_spec (reach ⟨φ, hφ⟩)
          change N ⟨φ, hφ⟩ < (y :: t).length at hlt
          have h := hiter_L _ hlt.le; simp only [hlt, ↓reduceDIte] at h
          change (forestStep {x} φ)^[N ⟨φ, hφ⟩] y = (y :: t)[N ⟨φ, hφ⟩] at h
          rw [h] at hspec; exact hx_not_L (hspec ▸ List.getElem_mem hlt))
      have hlist_eq : mkList ⟨φ, hφ⟩ = x :: L := by
        dsimp only [mkList]; rw [hN_eq]; congr 1
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        have hi : i < L.length := by simpa using hi1
        have h := hiter_L i hi.le
        change (forestStep {x} φ)^[i] y = if hi' : i < L.length then L[i] else x at h
        simp only [hi, ↓reduceDIte] at h; simpa using h
      exact Subtype.ext (by dsimp [invC]; rw [hlist_eq, ← hcoe])
    change (⟨invC ⟨φ, hφ⟩, ⟨invPsi ⟨φ, hφ⟩, hPsiOk ⟨φ, hφ⟩⟩⟩ :
      Σ c : {c : Cycle S // c.IsSimpleCycle ∧ c.hasDirectedEdge x y},
        {ψ : {u : S // u ∉ c.val.toFinset} → S // IsForestChoice c.val.toFinset ψ}) = _
    exact qian_sigma_ext (P := fun c ↦ c.IsSimpleCycle ∧ c.hasDirectedEdge x y)
      (Q := fun c ψ ↦ IsForestChoice c.toFinset ψ) hc_eq fun u _ hu₂ ↦ by
        dsimp only [invPsi, φ, qianForward]; rw [dite_eq_right hu₂]
  · intro ⟨φ, hφ⟩; ext v; dsimp only [qianForward, invC]
    split_ifs with hv
    · have hnd := hNodup ⟨φ, hφ⟩
      have hv_mem : v.val ∈ mkList ⟨φ, hφ⟩ := by simpa [mkList] using hv
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hv_mem
      have hnext_eq : ((mkList ⟨φ, hφ⟩ : List S) : Cycle S).next
          (Cycle.nodup_coe_iff.mpr hnd) v.val (Cycle.mem_toFinset.mp hv) =
          (mkList ⟨φ, hφ⟩).next (mkList ⟨φ, hφ⟩)[j] (List.getElem_mem hj) := by
        change (mkList ⟨φ, hφ⟩).next v.val hv_mem = _; simp only [hjeq]
      rw [hnext_eq, List.next_getElem (mkList ⟨φ, hφ⟩) hnd j hj]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [mkList] at hjeq; exact absurd (Finset.mem_singleton.mpr hjeq.symm) v.property
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
        have hi : i < N ⟨φ, hφ⟩ := by simpa [mkList] using hj
        have hvi : (forestStep {x} φ)^[i] y = v.val := by simpa [mkList] using hjeq
        have hlen : (mkList ⟨φ, hφ⟩).length = N ⟨φ, hφ⟩ + 1 := by simp [mkList]
        by_cases hi1 : i + 1 < N ⟨φ, hφ⟩
        · have hmod : (i.succ + 1) % (mkList ⟨φ, hφ⟩).length = i + 2 := by
            rw [hlen, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [show (mkList ⟨φ, hφ⟩)[i + 2]'(by rw [hlen]; omega) =
            (forestStep {x} φ)^[i + 1] y by simp [mkList],
            Function.iterate_succ_apply', hvi, forestStep_of_notMem φ v.property]
        · have hieq : i + 1 = N ⟨φ, hφ⟩ := by omega
          have hmod : (i.succ + 1) % (mkList ⟨φ, hφ⟩).length = 0 := by
            rw [hlen, show i.succ + 1 = N ⟨φ, hφ⟩ + 1 by omega, Nat.mod_self]
          simp only [hmod]
          have hspec : (forestStep {x} φ)^[N ⟨φ, hφ⟩] y = x := Nat.find_spec (reach ⟨φ, hφ⟩)
          exact (show (mkList ⟨φ, hφ⟩)[0]'(by rw [hlen]; omega) = x from rfl).trans
            (hspec.symm.trans (by
              rw [← hieq, Function.iterate_succ_apply', hvi, forestStep_of_notMem φ v.property]))
    · rfl

private lemma neg_one_pow_mul_eq_iff {R : Type*} [CommRing R] (k : ℕ) {a b : R} :
    (-1 : R) ^ k * a = (-1 : R) ^ k * b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
  have hpow2 : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hm := congrArg (fun z ↦ (-1 : R) ^ k * z) h
  rwa [← mul_assoc, ← mul_assoc, hpow2, one_mul, one_mul] at hm

/-- **Qian--Qian--Qian Algebraic Edge-Flux Cycle Decomposition**: over any commutative ring `R`,
for any zero-row-sum matrix `Q : Matrix S S R` and distinct states `x ≠ y`, summing
`(-1) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor c.toFinset` over all simple
directed cycles traversing `(x, y)` equals `Q.complPrincipalMinor {x} * Q x y`. -/
theorem sum_simpleCycle_cycleFlux_term_eq_complPrincipalMinor_mul {R : Type*} [CommRing R]
    {Q : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) {x y : S} (hxy : x ≠ y) :
    ∑ c : {c : Cycle S // c.IsSimpleCycle},
        (if c.val.hasDirectedEdge x y then
          (-1 : R) ^ (c.val.length - 1) * Q.cycleEdgeProd c.val *
            Q.complPrincipalMinor c.val.toFinset
        else 0) =
      Q.complPrincipalMinor {x} * Q x y := by
  classical
  rw [← neg_one_pow_mul_eq_iff (Fintype.card S - 1), Finset.mul_sum]
  have hL :
      (∑ c : {c : Cycle S // c.IsSimpleCycle}, (-1 : R) ^ (Fintype.card S - 1) *
        (if c.val.hasDirectedEdge x y then
          (-1 : R) ^ (c.val.length - 1) * Q.cycleEdgeProd c.val *
            Q.complPrincipalMinor c.val.toFinset
        else 0)) =
      ∑ c : {c : Cycle S // c.IsSimpleCycle ∧ c.hasDirectedEdge x y},
        ∑ ψ : {ψ : {u : S // u ∉ c.val.toFinset} → S // IsForestChoice c.val.toFinset ψ},
          Q.cycleEdgeProd c.val * ∏ u : {u : S // u ∉ c.val.toFinset}, Q u.val (ψ.val u) := by
    have hite : ∀ c : {c : Cycle S // c.IsSimpleCycle}, (-1 : R) ^ (Fintype.card S - 1) *
        (if c.val.hasDirectedEdge x y then
          (-1 : R) ^ (c.val.length - 1) * Q.cycleEdgeProd c.val *
            Q.complPrincipalMinor c.val.toFinset
        else 0) =
        if c.val.hasDirectedEdge x y then (-1 : R) ^ (Fintype.card S - 1) *
          ((-1 : R) ^ (c.val.length - 1) * Q.cycleEdgeProd c.val *
            Q.complPrincipalMinor c.val.toFinset)
        else 0 := fun c ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun c hc ↦ ⟨c.val, c.property, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg
        (Subtype.val : {c : Cycle S // c.IsSimpleCycle ∧ c.hasDirectedEdge x y} → Cycle S) heq))
      (fun c _ ↦
        ⟨⟨c.val, c.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2⟩, rfl⟩)
      fun c _ ↦ ?_
    calc (-1 : R) ^ (Fintype.card S - 1) *
          ((-1 : R) ^ (c.val.length - 1) * Q.cycleEdgeProd c.val *
            Q.complPrincipalMinor c.val.toFinset)
        = Q.cycleEdgeProd c.val * (((-1 : R) ^ (Fintype.card S - 1) *
            (-1 : R) ^ (c.val.length - 1)) * Q.complPrincipalMinor c.val.toFinset) := by ring
      _ = _ := by
          rw [neg_one_pow_cycle_sign c.property,
            neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow
              c.property.nonempty_toFinset,
            Finset.mul_sum, ← Finset.sum_subtype (@Finset.filter _ (IsForestChoice c.val.toFinset)
              (Classical.decPred _) Finset.univ) (fun _ ↦ by simp)
              (fun ψ ↦ Q.cycleEdgeProd c.val * ∏ u, Q u.val (ψ u))]
  have hR : (-1 : R) ^ (Fintype.card S - 1) * (Q.complPrincipalMinor {x} * Q x y) =
      ∑ φ : {φ : {v : S // v ∉ ({x} : Finset S)} → S // IsForestChoice {x} φ},
        (∏ v : {v : S // v ∉ ({x} : Finset S)}, Q v.val (φ.val v)) * Q x y := by
    have hmt := neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow
      (Finset.singleton_nonempty x)
    rw [Finset.card_singleton] at hmt
    rw [← mul_assoc, hmt, Finset.sum_mul,
      ← Finset.sum_subtype (@Finset.filter _ (IsForestChoice {x}) (Classical.decPred _)
        Finset.univ) (fun _ ↦ by simp)
        (fun φ ↦ (∏ v : {v : S // v ∉ ({x} : Finset S)}, Q v.val (φ v)) * Q x y)]
  rw [hL, hR, ← Fintype.sum_sigma (f := fun p :
    (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ c.hasDirectedEdge x y},
      {ψ : {u : S // u ∉ c.val.toFinset} → S // IsForestChoice c.val.toFinset ψ}) ↦
        Q.cycleEdgeProd p.fst.val *
          ∏ u : {u : S // u ∉ p.fst.val.toFinset}, Q u.val (p.snd.val u))]
  refine Fintype.sum_equiv (qianCycleBijection hxy) _ _ fun ⟨⟨c, hc, hce⟩, ⟨ψ, hψ⟩⟩ ↦ ?_
  dsimp only [qianCycleBijection, Equiv.coe_fn_mk]
  obtain ⟨hx, hnext_x⟩ := (Cycle.hasDirectedEdge_iff_next hc.nodup).mp hce
  let eSplit : {v : S // v ∉ ({x} : Finset S)} ≃
      {u : S // u ∈ c.toFinset ∧ u ≠ x} ⊕ {u : S // u ∉ c.toFinset} :=
    { toFun := fun v ↦ if hv : v.val ∈ c.toFinset then
        Sum.inl ⟨v.val, hv, by simpa using v.property⟩ else Sum.inr ⟨v.val, hv⟩
      invFun := fun
        | Sum.inl u => ⟨u.val, by simpa using u.property.2⟩
        | Sum.inr u =>
          ⟨u.val, fun h ↦ u.property (Finset.mem_singleton.mp h ▸ Cycle.mem_toFinset.mpr hx)⟩
      left_inv := fun v ↦ by by_cases hv : v.val ∈ c.toFinset <;> simp [hv]
      right_inv := fun | Sum.inl u => by simp [u.property.1] | Sum.inr u => by simp [u.property] }
  have hprod_split :
      (∏ v : {v : S // v ∉ ({x} : Finset S)}, Q v.val (qianForward x ⟨c, hc⟩ ψ v)) =
      (∏ u : {u : S // u ∈ c.toFinset ∧ u ≠ x},
          Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1))) *
        (∏ u : {u : S // u ∉ c.toFinset}, Q u.val (ψ u)) := by
    calc (∏ v : {v : S // v ∉ ({x} : Finset S)}, Q v.val (qianForward x ⟨c, hc⟩ ψ v))
        = ∏ s : {u : S // u ∈ c.toFinset ∧ u ≠ x} ⊕ {u : S // u ∉ c.toFinset},
            Sum.elim (fun u ↦ Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1)))
              (fun u ↦ Q u.val (ψ u)) s :=
          Fintype.prod_equiv eSplit _ _ fun v ↦ by
            by_cases hv : v.val ∈ c.toFinset
            · dsimp only [eSplit, Equiv.coe_fn_mk, qianForward]
              rw [dite_eq_left hv, dite_eq_left hv]; rfl
            · dsimp only [eSplit, Equiv.coe_fn_mk, qianForward]
              rw [dite_eq_right hv, dite_eq_right hv]; rfl
      _ = _ := Fintype.prod_sum_type _
  let eCyc : c.toFinset ≃ Unit ⊕ {u : S // u ∈ c.toFinset ∧ u ≠ x} :=
    { toFun := fun u ↦ if hu : u.val = x then Sum.inl () else Sum.inr ⟨u.val, u.property, hu⟩
      invFun := fun
        | Sum.inl () => ⟨x, Cycle.mem_toFinset.mpr hx⟩
        | Sum.inr u => ⟨u.val, u.property.1⟩
      left_inv := fun u ↦ by by_cases hu : u.val = x <;> simp [hu, Subtype.ext_iff]
      right_inv := fun | Sum.inl () => by simp | Sum.inr u => by simp [u.property.2] }
  have hprod_cyc : Q.cycleEdgeProd c =
      Q x y * ∏ u : {u : S // u ∈ c.toFinset ∧ u ≠ x},
          Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1)) := by
    rw [Q.cycleEdgeProd_eq_prod_next hc.nodup]
    calc (∏ u : c.toFinset, Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property)))
        = ∏ s : Unit ⊕ {u : S // u ∈ c.toFinset ∧ u ≠ x},
            Sum.elim (fun _ ↦ Q x y)
              (fun u ↦ Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1))) s :=
          Fintype.prod_equiv eCyc _ _ fun u ↦ by
            by_cases hu : u.val = x
            · subst hu; simp [eCyc, hnext_x]
            · simp [eCyc, hu]
      _ = _ := by rw [Fintype.prod_sum_type, Fintype.prod_unique]; rfl
  rw [hprod_split, hprod_cyc]; ring

/-- **Normalized Qian--Qian--Qian Edge-Flux Cycle Decomposition**: over any field `K` (in
particular `ℝ`), for any zero-row-sum matrix `Q : Matrix S S K` with `Q.cycleFluxDenominator ≠ 0`
and distinct states `x ≠ y`, the sum of directed cycle fluxes over all simple cycles traversing
`(x, y)` equals `Q.stationaryWeight x * Q x y`. -/
theorem sum_simpleCycle_cycleFlux_eq_stationaryWeight_mul {K : Type*} [Field K]
    {Q : Matrix S S K} (hrow : ∀ i : S, ∑ j : S, Q i j = 0)
    (hD : Q.cycleFluxDenominator ≠ 0) {x y : S} (hxy : x ≠ y) :
    ∑ c : {c : Cycle S // c.IsSimpleCycle},
        (if c.val.hasDirectedEdge x y then Q.cycleFlux c.val else 0) =
      Q.stationaryWeight x * Q x y := by
  have h1 := sum_simpleCycle_cycleFlux_term_eq_complPrincipalMinor_mul hrow hxy
  rw [stationaryWeight_def, div_mul_eq_mul_div, eq_div_iff hD, Finset.sum_mul, ← h1]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs
  · rw [cycleFlux_def, div_mul_cancel₀ _ hD]
  · rw [zero_mul]

end QianDecomposition

/-! ### 5. Rescaling homogeneity and macroscopic scaling limits -/

section ScalingLimit

/-- Rescaling homogeneity of directed cycle fluxes: `(V • Q).cycleFlux c = V * Q.cycleFlux c` for
every nodup cycle `c` and nonzero scalar `V ≠ 0` over a field `K`. -/
theorem cycleFlux_smul {S K : Type*} [Fintype S] [DecidableEq S] [Field K] {c : Cycle S}
    (hc : c.Nodup) {V : K} (hV : V ≠ 0) (Q : Matrix S S K) :
    (V • Q).cycleFlux c = V * Q.cycleFlux c := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [cycleFlux_def, cycleFluxDenominator_def]
  · have hlen_le : c.length ≤ Fintype.card S :=
      (Cycle.card_toFinset_eq_length hc) ▸ Finset.card_le_univ c.toFinset
    have hpos : 0 < Fintype.card S := Fintype.card_pos
    have hexp : c.length + (Fintype.card S - c.toFinset.card) = (Fintype.card S - 1) + 1 := by
      rw [Cycle.card_toFinset_eq_length hc]; omega
    simp only [cycleFlux_def, cycleEdgeProd_smul, complPrincipalMinor_smul,
      cycleFluxDenominator_smul]
    have hpow : V ^ c.length * V ^ (Fintype.card S - c.toFinset.card) =
        V * V ^ (Fintype.card S - 1) := by rw [← pow_add, hexp, pow_succ']
    have hnum : (-1 : K) ^ (c.length - 1) * (V ^ c.length * Q.cycleEdgeProd c) *
          (V ^ (Fintype.card S - c.toFinset.card) * Q.complPrincipalMinor c.toFinset) =
        V * (V ^ (Fintype.card S - 1) *
          ((-1 : K) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor c.toFinset)) := by
      calc _ = (V ^ c.length * V ^ (Fintype.card S - c.toFinset.card)) *
            ((-1 : K) ^ (c.length - 1) * Q.cycleEdgeProd c * Q.complPrincipalMinor c.toFinset) := by
              ring
        _ = _ := by rw [hpow]; ring
    rw [hnum, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hV), ← mul_div_assoc]

/-- Continuity of `A ↦ A.cycleEdgeProd c` on `Matrix S S ℝ`. -/
theorem continuous_cycleEdgeProd {S : Type*} (c : Cycle S) :
    Continuous (fun A : Matrix S S ℝ ↦ A.cycleEdgeProd c) := by
  induction c using Quotient.inductionOn with | h l =>
  simp only [Cycle.mk''_eq_coe, cycleEdgeProd_def, Cycle.edgeCycle_def, Cycle.coe_toMultiset,
    Multiset.map_coe, Multiset.prod_coe]
  induction (l.zip (l.rotate 1)) with
  | nil => simpa using continuous_const
  | cons p _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_id.matrix_elem p.1 p.2).mul ih

/-- Continuity of `A ↦ A.complPrincipalMinor H` on `Matrix S S ℝ`. -/
theorem continuous_complPrincipalMinor {S : Type*} [Fintype S] [DecidableEq S] (H : Finset S) :
    Continuous (fun A : Matrix S S ℝ ↦ A.complPrincipalMinor H) := by
  simp only [complPrincipalMinor_def]
  exact (continuous_id.matrix_submatrix Subtype.val Subtype.val).matrix_det

/-- Continuity of `A ↦ A.cycleFluxDenominator` on `Matrix S S ℝ`. -/
theorem continuous_cycleFluxDenominator {S : Type*} [Fintype S] [DecidableEq S] :
    Continuous (fun A : Matrix S S ℝ ↦ A.cycleFluxDenominator) :=
  continuous_finsetSum _ fun j _ ↦ continuous_complPrincipalMinor {j}

/-- Continuity of `A ↦ A.cycleFlux c` at any `Qhat` with `Qhat.cycleFluxDenominator ≠ 0`. -/
theorem continuousAt_cycleFlux {S : Type*} [Fintype S] [DecidableEq S] (c : Cycle S)
    {Qhat : Matrix S S ℝ} (hD : Qhat.cycleFluxDenominator ≠ 0) :
    ContinuousAt (fun A : Matrix S S ℝ ↦ A.cycleFlux c) Qhat :=
  ((continuous_const.mul (continuous_cycleEdgeProd c)).mul
    (continuous_complPrincipalMinor c.toFinset)).continuousAt.div
      continuous_cycleFluxDenominator.continuousAt hD

/-- **Macroscopic Scaling Limit of Directed Cycle Fluxes**: if `V⁻¹ • Q V → Qhat` along a filter `l`
on `ℝ` with `V ≠ 0` eventually along `l` and `Qhat.cycleFluxDenominator ≠ 0`, then for every nodup
cycle `c`, `(Q V).cycleFlux c / V → Qhat.cycleFlux c` along `l`. -/
theorem tendsto_cycleFlux_div_of_tendsto {S : Type*} [Fintype S] [DecidableEq S] {c : Cycle S}
    (hc : c.Nodup) {Q : ℝ → Matrix S S ℝ} {l : Filter ℝ} {Qhat : Matrix S S ℝ}
    (htend : Tendsto (fun V ↦ V⁻¹ • Q V) l (𝓝 Qhat))
    (hne : ∀ᶠ V in l, V ≠ 0) (hD : Qhat.cycleFluxDenominator ≠ 0) :
    Tendsto (fun V ↦ (Q V).cycleFlux c / V) l (𝓝 (Qhat.cycleFlux c)) := by
  refine ((continuousAt_cycleFlux c hD).tendsto.comp htend).congr' ?_
  filter_upwards [hne] with V hV
  have hQ : Q V = V • (V⁻¹ • Q V) := by rw [smul_smul, mul_inv_cancel₀ hV, one_smul]
  dsimp only [Function.comp_def]
  conv_rhs => rw [hQ, cycleFlux_smul hc hV, mul_div_cancel_left₀ _ hV]

end ScalingLimit

/-! ### 6. Concrete finite-state asymmetric and reducible witnesses -/

section Witnesses

/-- Concrete `Fin 3` asymmetric 3-cycle Markov generator with rates `0 → 1` (`2`), `1 → 2` (`3`),
`2 → 0` (`1`), and reverse rates `1`. -/
def asymCycleGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -3 | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => -4 | 1, 2 => 3
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -2

@[simp, grind =] theorem asymCycleGeneratorFinThree_apply (i j : Fin 3) :
    asymCycleGeneratorFinThree i j = match i, j with
      | 0, 0 => -3 | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => -4 | 1, 2 => 3
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -2 := rfl

private lemma complPrincipalMinor_fin_three_singleton (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ j : Fin 3, j ≠ a → j = b ∨ j = c) :
    Q.complPrincipalMinor ({a} : Finset (Fin 3)) = Q b b * Q c c - Q b c * Q c b := by
  rw [complPrincipalMinor_def]
  let f : Fin 2 → {j : Fin 3 // j ∉ ({a} : Finset (Fin 3))} := fun k ↦
    if k = 0 then ⟨b, by simp [hab.symm]⟩ else ⟨c, by simp [hac.symm]⟩
  have hbij : Function.Bijective f := ⟨fun k₁ k₂ h ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all [f], fun ⟨j, hj⟩ ↦ by
    rcases hcov j (by simpa using hj) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [f]⟩⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hbij), Matrix.det_fin_two]; simp [f]

/-- Positive witness on `Fin 3`: `asymCycleGeneratorFinThree` is an irreducible Markov generator
with strictly positive stationary weights `(1/4, 1/4, 1/2)`, global balance, and strictly
asymmetric 3-cycle fluxes `3 / 10 ≠ 1 / 20`. -/
theorem witness_asymCycleGeneratorFinThree :
    let Q := asymCycleGeneratorFinThree
    Q.IsIrreducibleGenerator ∧ Q.cycleFluxDenominator = 20 ∧
    (∀ j : Fin 3, 0 < Q.stationaryWeight j) ∧ Q.stationaryWeight ᵥ* Q = 0 ∧
    Q.cycleFlux (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)) = 3 / 10 ∧
    Q.cycleFlux (([0, 2, 1] : List (Fin 3)) : Cycle (Fin 3)) = 1 / 20 ∧
    Q.cycleFlux (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)) ≠
      Q.cycleFlux (([0, 2, 1] : List (Fin 3)) : Cycle (Fin 3)) := by
  intro Q
  have hM : Q.IsMarkovGenerator := by
    rw [isMarkovGenerator_iff, isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [Q]
    · fin_cases i <;> norm_num [Fin.sum_univ_three, Q]
  have hirr : Q.IsIrreducibleGenerator := ⟨hM, fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨huv, ?_⟩
      fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;> norm_num [Q]⟩
  have h0 : Q.complPrincipalMinor ({0} : Finset (Fin 3)) = 5 := by
    rw [complPrincipalMinor_fin_three_singleton Q 0 1 2
      (by decide) (by decide) (by decide) (by decide)]; norm_num [Q]
  have h1 : Q.complPrincipalMinor ({1} : Finset (Fin 3)) = 5 := by
    rw [complPrincipalMinor_fin_three_singleton Q 1 0 2
      (by decide) (by decide) (by decide) (by decide)]; norm_num [Q]
  have h2 : Q.complPrincipalMinor ({2} : Finset (Fin 3)) = 10 := by
    rw [complPrincipalMinor_fin_three_singleton Q 2 0 1
      (by decide) (by decide) (by decide) (by decide)]; norm_num [Q]
  have hden : Q.cycleFluxDenominator = 20 := by
    rw [cycleFluxDenominator_def, Fin.sum_univ_three, h0, h1, h2]; norm_num
  have htoFinset1 : (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)).toFinset = Finset.univ := by
    ext x; fin_cases x <;> simp
  have htoFinset2 : (([0, 2, 1] : List (Fin 3)) : Cycle (Fin 3)).toFinset = Finset.univ := by
    ext x; fin_cases x <;> simp
  have hflux1 : Q.cycleFlux (([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)) = 3 / 10 := by
    rw [cycleFlux_def, htoFinset1, complPrincipalMinor_univ, hden]; norm_num [Q]
  have hflux2 : Q.cycleFlux (([0, 2, 1] : List (Fin 3)) : Cycle (Fin 3)) = 1 / 20 := by
    rw [cycleFlux_def, htoFinset2, complPrincipalMinor_univ, hden]; norm_num [Q]
  refine ⟨hirr, hden, fun j ↦ stationaryWeight_pos hirr j,
    stationaryWeight_vecMul_eq_zero hirr, hflux1, hflux2, ?_⟩
  rw [hflux1, hflux2]; norm_num

/-- Reducible counterexample on `Fin 2`: the zero generator is a Markov generator that fails
irreducibility and has vanishing `cycleFluxDenominator`. -/
theorem witness_reducible_zero_fin_two :
    let Q0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    Q0.IsMarkovGenerator ∧ ¬ Q0.IsIrreducibleGenerator ∧ Q0.cycleFluxDenominator = 0 := by
  intro Q0
  refine ⟨isMarkovGenerator_zero, fun hirr ↦ ?_, ?_⟩
  · have hfix : ∀ x : Fin 2, Relation.ReflTransGen
        (fun a b : Fin 2 ↦ a ≠ b ∧ 0 < Q0 a b) 0 x → x = 0 := fun x hx ↦ by
      induction hx with
      | refl => rfl
      | @tail _ _ _ hab _ => have hlt := hab.2; simp [Q0] at hlt
    exact absurd (hfix 1 (hirr.reachable 0 1)) (by decide)
  · simpa [Q0] using cycleFluxDenominator_smul (0 : ℝ) Q0

end Witnesses

end Matrix
