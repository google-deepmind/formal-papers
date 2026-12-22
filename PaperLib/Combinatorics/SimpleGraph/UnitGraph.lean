/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Data.ZMod.LocalStructure
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.QuotientRing

/-!
# Unit Graphs of Rings: Definition, Degrees, Edge Counts, and Bipartiteness

This module develops the core theory of the unit graph `SimpleGraph.unitGraph R` of an arbitrary
ring `R`, where distinct vertices `x ≠ y` are adjacent if and only if `x + y` is a multiplicative
unit in `R`:

1. **Definition, decidability, and isomorphism invariance**: `SimpleGraph.unitGraph`,
   `SimpleGraph.unitGraph_adj`, decidability instances, `SimpleGraph.unitGraph_of_subsingleton`,
   and `SimpleGraph.unitGraphIsoOfRingEquiv`. Symmetry uses only `x + y = y + x`, so no
   commutativity hypothesis on `R` is needed.
2. **Degree and edge-count formulas** (Ashrafi–Maimani–Pournaki–Yassemi 2010): exact vertex
   degrees, regularity when `¬ IsUnit (2 : R)`, minimum degrees, and edge counts for every finite
   (possibly noncommutative) ring `R`, together with specializations to `ZMod n`.
3. **Bipartiteness of `unitGraph (ZMod n)`**: residue-parity bipartition for every even `n`
   (including `n = 0`) and non-bipartiteness via an explicit `3`-cycle for every odd `n > 3`.

## Main declarations

* `SimpleGraph.unitGraph`, `SimpleGraph.unitGraph_def`, `SimpleGraph.unitGraph_adj`,
  `SimpleGraph.instDecidableRelUnitGraphAdj`, `SimpleGraph.instDecidableRelUnitGraphZModAdj`,
  `SimpleGraph.unitGraph_of_subsingleton`, `SimpleGraph.unitGraphIsoOfRingEquiv`.
* `SimpleGraph.degree_unitGraph_of_not_isUnit_two`,
  `SimpleGraph.isRegularOfDegree_unitGraph_of_not_isUnit_two`,
  `SimpleGraph.degree_unitGraph_of_isUnit_two_of_isUnit`,
  `SimpleGraph.degree_unitGraph_of_isUnit_two_of_not_isUnit`,
  `SimpleGraph.minDegree_unitGraph_of_not_isUnit_two`,
  `SimpleGraph.minDegree_unitGraph_of_isUnit_two`,
  `SimpleGraph.two_mul_card_edgeFinset_unitGraph_of_not_isUnit_two`,
  `SimpleGraph.card_edgeFinset_unitGraph_of_not_isUnit_two`,
  `SimpleGraph.two_mul_card_edgeFinset_unitGraph_of_isUnit_two`,
  `SimpleGraph.card_edgeFinset_unitGraph_of_isUnit_two`,
  `SimpleGraph.isUnit_two_zmod_iff_odd`, `SimpleGraph.card_edgeFinset_unitGraph_zmod_of_odd`,
  `SimpleGraph.card_edgeFinset_unitGraph_zmod_of_even`.
* `SimpleGraph.isBipartiteWith_unitGraph_zmod_of_even`,
  `SimpleGraph.isBipartite_unitGraph_zmod_of_even`,
  `SimpleGraph.not_isBipartite_unitGraph_zmod_of_odd_of_three_lt`.

## References

* Rupali S. Jain, B. Surendranath Reddy, Wajid M. Shaikh, *Construction of Linear Codes from the
  Unit Graph $G(\mathbb{Z}_{n})$*, arXiv:2307.05169 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition, Decidability, and Isomorphism Invariance -/

section UnitGraphDef

/-- The unit graph of a ring `R`: distinct vertices `x ≠ y` are adjacent if and only if `x + y`
is a unit in `R`. -/
def unitGraph (R : Type*) [Ring R] : SimpleGraph R where
  Adj x y := x ≠ y ∧ IsUnit (x + y)
  symm := ⟨fun _ _ ⟨hne, hu⟩ ↦ ⟨hne.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.unitGraph`. -/
theorem unitGraph_def (R : Type*) [Ring R] (x y : R) :
    (unitGraph R).Adj x y = (x ≠ y ∧ IsUnit (x + y)) :=
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.unitGraph R`. -/
@[simp, grind =]
theorem unitGraph_adj {R : Type*} [Ring R] {x y : R} :
    (unitGraph R).Adj x y ↔ x ≠ y ∧ IsUnit (x + y) :=
  Iff.rfl

/-- Adjacency in `SimpleGraph.unitGraph R` is decidable whenever equality and `IsUnit` on `R` are
decidable. -/
instance instDecidableRelUnitGraphAdj (R : Type*) [Ring R] [DecidableEq R]
    [DecidablePred (IsUnit : R → Prop)] : DecidableRel (unitGraph R).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x + y))

/-- Adjacency in `SimpleGraph.unitGraph (ZMod n)` is decidable for every `n : ℕ`. -/
instance instDecidableRelUnitGraphZModAdj :
    ∀ (n : ℕ), DecidableRel (unitGraph (ZMod n)).Adj
  | 0, x, y =>
    let _ : Decidable (IsUnit (x + y)) :=
      decidable_of_iff (x + y = 1 ∨ x + y = -1) Int.isUnit_iff.symm
    inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x + y))
  | k + 1, x, y =>
    let _ : Decidable (IsUnit (x + y)) :=
      decidable_of_iff ((x + y).val.Coprime (k + 1))
        (by rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val])
    inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x + y))

/-- On any subsingleton ring `R`, `SimpleGraph.unitGraph R = ⊥`. -/
@[simp]
theorem unitGraph_of_subsingleton (R : Type*) [Ring R] [Subsingleton R] : unitGraph R = ⊥ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism `unitGraph R ≃g unitGraph S`. -/
def unitGraphIsoOfRingEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    unitGraph R ≃g unitGraph S where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change (unitGraph S).Adj (e x) (e y) ↔ (unitGraph R).Adj x y
    rw [unitGraph_adj, unitGraph_adj, e.injective.ne_iff, ← map_add]
    exact and_congr_right fun _ ↦ ⟨fun hu ↦ by simpa using hu.map e.symm, fun hu ↦ hu.map e⟩

/-- Forward evaluation of `SimpleGraph.unitGraphIsoOfRingEquiv`. -/
@[simp]
theorem unitGraphIsoOfRingEquiv_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (x : R) :
    unitGraphIsoOfRingEquiv e x = e x :=
  rfl

/-- Inverse evaluation of `SimpleGraph.unitGraphIsoOfRingEquiv`. -/
@[simp]
theorem unitGraphIsoOfRingEquiv_symm_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (y : S) :
    (unitGraphIsoOfRingEquiv e).symm y = e.symm y :=
  rfl

end UnitGraphDef

/-! ### 2. Degree and Edge-Count Formulas -/

section DegreesAndEdges

private noncomputable def unitGraphNeighborEquiv {R : Type*} [Ring R] (x : R) :
    {u : Rˣ // (u : R) ≠ 2 * x} ≃ (unitGraph R).neighborSet x where
  toFun u := ⟨(u.val : R) - x, by
    refine ⟨fun hxy ↦ u.property ?_, ?_⟩
    · have h2 : x + x = (u.val : R) := by
        calc
          x + x = x + ((u.val : R) - x) := by rw [← hxy]
          _ = (u.val : R) := add_sub_cancel x (u.val : R)
      simpa [two_mul] using h2.symm
    · rw [add_sub_cancel]
      exact u.val.isUnit⟩
  invFun y := ⟨y.property.2.unit, by
    intro heq
    apply y.property.1.symm
    have heq' : x + y.val = x + x := by simpa [two_mul] using heq
    exact add_left_cancel heq'⟩
  left_inv u := by ext; simp
  right_inv y := by ext; simp

private lemma isUnit_two_mul_iff_of_isUnit_two {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (x : R) :
    IsUnit (2 * x) ↔ IsUnit x := by
  have h := (Nat.cast_commute 2 x).isUnit_mul_iff
  rw [Nat.cast_ofNat] at h
  exact h.trans (and_iff_right h2)

private lemma not_isUnit_two_mul_of_not_isUnit_two {R : Type*} [Ring R] (h2 : ¬ IsUnit (2 : R))
    (x : R) : ¬ IsUnit (2 * x) := by
  have h := (Nat.cast_commute 2 x).isUnit_mul_iff
  rw [Nat.cast_ofNat] at h
  rw [h]
  exact fun hm ↦ h2 hm.1

/-- When `2` is not a unit in a finite ring `R`, every vertex `x` has degree `Nat.card Rˣ` in
`unitGraph R`. -/
theorem degree_unitGraph_of_not_isUnit_two {R : Type*} [Ring R] [Finite R] (h2 : ¬ IsUnit (2 : R))
    (x : R) [Fintype ↑((unitGraph R).neighborSet x)] :
    (unitGraph R).degree x = Nat.card Rˣ := by
  classical
  have : Fintype Rˣ := Fintype.ofFinite Rˣ
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (unitGraphNeighborEquiv x).symm]
  have hne : ∀ u : Rˣ, (u : R) ≠ 2 * x := fun u heq ↦
    not_isUnit_two_mul_of_not_isUnit_two h2 x (heq ▸ u.isUnit)
  have heq := Fintype.card_congr (Equiv.subtypeUnivEquiv hne)
  simpa [Nat.card_eq_fintype_card] using heq

/-- When `2` is not a unit in a finite ring `R`, `unitGraph R` is regular of degree
`Nat.card Rˣ`. -/
theorem isRegularOfDegree_unitGraph_of_not_isUnit_two {R : Type*} [Ring R] [Finite R]
    (h2 : ¬ IsUnit (2 : R)) [(unitGraph R).LocallyFinite] :
    (unitGraph R).IsRegularOfDegree (Nat.card Rˣ) :=
  fun x ↦ degree_unitGraph_of_not_isUnit_two h2 x

/-- When `2` is a unit in a finite ring `R`, every unit vertex `x` has degree `Nat.card Rˣ - 1`
in `unitGraph R`. -/
theorem degree_unitGraph_of_isUnit_two_of_isUnit {R : Type*} [Ring R] [Finite R]
    (h2 : IsUnit (2 : R)) {x : R} (hx : IsUnit x) [Fintype ↑((unitGraph R).neighborSet x)] :
    (unitGraph R).degree x = Nat.card Rˣ - 1 := by
  classical
  have : Fintype Rˣ := Fintype.ofFinite Rˣ
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (unitGraphNeighborEquiv x).symm]
  let u₀ : Rˣ := (h2.mul hx).unit
  have heq_iff : ∀ u : Rˣ, (u : R) ≠ 2 * x ↔ u ≠ u₀ := fun u ↦ by
    rw [ne_eq, ne_eq, ← Units.val_inj]
    rfl
  rw [Fintype.card_congr (Equiv.subtypeEquivRight heq_iff),
    Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
  have h1 : Fintype.card {u : Rˣ // u = u₀} = 1 := by simp
  rw [h1]

/-- When `2` is a unit in a finite ring `R`, every non-unit vertex `x` has degree `Nat.card Rˣ`
in `unitGraph R`. -/
theorem degree_unitGraph_of_isUnit_two_of_not_isUnit {R : Type*} [Ring R] [Finite R]
    (h2 : IsUnit (2 : R)) {x : R} (hx : ¬ IsUnit x) [Fintype ↑((unitGraph R).neighborSet x)] :
    (unitGraph R).degree x = Nat.card Rˣ := by
  classical
  have : Fintype Rˣ := Fintype.ofFinite Rˣ
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (unitGraphNeighborEquiv x).symm]
  have hne : ∀ u : Rˣ, (u : R) ≠ 2 * x := fun u heq ↦
    hx ((isUnit_two_mul_iff_of_isUnit_two h2 x).mp (heq ▸ u.isUnit))
  have heq := Fintype.card_congr (Equiv.subtypeUnivEquiv hne)
  simpa [Nat.card_eq_fintype_card] using heq

/-- When `2` is not a unit in a finite ring `R`, the minimum degree of `unitGraph R` is
`Nat.card Rˣ`. -/
theorem minDegree_unitGraph_of_not_isUnit_two {R : Type*} [Ring R] [Fintype R]
    (h2 : ¬ IsUnit (2 : R)) [DecidableRel (unitGraph R).Adj] :
    (unitGraph R).minDegree = Nat.card Rˣ :=
  (isRegularOfDegree_unitGraph_of_not_isUnit_two h2).minDegree_eq

/-- When `2` is a unit in a finite nontrivial ring `R`, the minimum degree of `unitGraph R` is
`Nat.card Rˣ - 1`. -/
theorem minDegree_unitGraph_of_isUnit_two {R : Type*} [Ring R] [Nontrivial R] [Fintype R]
    (h2 : IsUnit (2 : R)) [DecidableRel (unitGraph R).Adj] :
    (unitGraph R).minDegree = Nat.card Rˣ - 1 := by
  refine le_antisymm ?_ ?_
  · calc
      (unitGraph R).minDegree ≤ (unitGraph R).degree (1 : R) := minDegree_le_degree _ _
      _ = Nat.card Rˣ - 1 := degree_unitGraph_of_isUnit_two_of_isUnit h2 isUnit_one
  · refine le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
    by_cases hx : IsUnit x
    · rw [degree_unitGraph_of_isUnit_two_of_isUnit h2 hx]
    · rw [degree_unitGraph_of_isUnit_two_of_not_isUnit h2 hx]
      omega

private lemma two_mul_card_edgeFinset_eq_sum_degrees {V : Type*} [Fintype V]
    (G : SimpleGraph V) [instF : Fintype G.edgeSet] [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ x : V, G.degree x := by
  have h := G.sum_degrees_eq_twice_card_edges.symm
  rw [@edgeFinset_card _ G instF]
  rw [Subsingleton.elim instF G.fintypeEdgeSet]
  rwa [@edgeFinset_card _ G G.fintypeEdgeSet] at h

/-- When `2` is not a unit in a finite ring `R`, twice the number of edges of `unitGraph R`
equals `Fintype.card R * Nat.card Rˣ`. -/
theorem two_mul_card_edgeFinset_unitGraph_of_not_isUnit_two {R : Type*} [Ring R] [Fintype R]
    (h2 : ¬ IsUnit (2 : R)) [Fintype (unitGraph R).edgeSet] :
    2 * (unitGraph R).edgeFinset.card = Fintype.card R * Nat.card Rˣ := by
  classical
  have hsum := two_mul_card_edgeFinset_eq_sum_degrees (unitGraph R)
  have hcongr : ∑ x : R, (unitGraph R).degree x = ∑ _ : R, Nat.card Rˣ :=
    Finset.sum_congr rfl fun x _ ↦ degree_unitGraph_of_not_isUnit_two h2 x
  have h1 : (unitGraph R).edgeFinset.card = Fintype.card (unitGraph R).edgeSet :=
    Set.toFinset_card _
  have h2' : (unitGraph R).edgeFinset.card = Fintype.card (unitGraph R).edgeSet :=
    Set.toFinset_card _
  rw [h1, ← h2', hsum, hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- When `2` is not a unit in a finite ring `R`, the number of edges of `unitGraph R` equals
`Fintype.card R * Nat.card Rˣ / 2`. -/
theorem card_edgeFinset_unitGraph_of_not_isUnit_two {R : Type*} [Ring R] [Fintype R]
    (h2 : ¬ IsUnit (2 : R)) [Fintype (unitGraph R).edgeSet] :
    (unitGraph R).edgeFinset.card = Fintype.card R * Nat.card Rˣ / 2 := by
  have h := two_mul_card_edgeFinset_unitGraph_of_not_isUnit_two h2
  omega

/-- When `2` is a unit in a finite ring `R`, twice the number of edges of `unitGraph R` equals
`(Fintype.card R - 1) * Nat.card Rˣ`. -/
theorem two_mul_card_edgeFinset_unitGraph_of_isUnit_two {R : Type*} [Ring R] [Fintype R]
    (h2 : IsUnit (2 : R)) [Fintype (unitGraph R).edgeSet] :
    2 * (unitGraph R).edgeFinset.card = (Fintype.card R - 1) * Nat.card Rˣ := by
  classical
  have : Fintype Rˣ := Fintype.ofFinite Rˣ
  have hsum := two_mul_card_edgeFinset_eq_sum_degrees (unitGraph R)
  have h1 : (unitGraph R).edgeFinset.card = Fintype.card (unitGraph R).edgeSet :=
    Set.toFinset_card _
  have h2' : (unitGraph R).edgeFinset.card = Fintype.card (unitGraph R).edgeSet :=
    Set.toFinset_card _
  rw [h1, ← h2', hsum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : R ↦ IsUnit x) (f := fun x : R ↦ (unitGraph R).degree x)
  have hunit_card : Fintype.card {x : R // IsUnit x} = Nat.card Rˣ := by
    have hnat : Nat.card {x : R // IsUnit x} = Nat.card Rˣ :=
      Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.symm
    simpa [Nat.card_eq_fintype_card] using hnat
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : R ↦ IsUnit x), (unitGraph R).degree x =
      Nat.card Rˣ * (Nat.card Rˣ - 1) := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : R ↦ IsUnit x), (unitGraph R).degree x =
        ∑ _ ∈ Finset.univ.filter (fun x : R ↦ IsUnit x), (Nat.card Rˣ - 1) :=
      Finset.sum_congr rfl fun x hx ↦
        degree_unitGraph_of_isUnit_two_of_isUnit h2 (Finset.mem_filter.mp hx).2
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Fintype.card_coe]
    convert hunit_card using 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter.trans (by simp))
  have hsum2 : ∑ x ∈ Finset.univ.filter (fun x : R ↦ ¬ IsUnit x), (unitGraph R).degree x =
      (Fintype.card R - Nat.card Rˣ) * Nat.card Rˣ := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : R ↦ ¬ IsUnit x), (unitGraph R).degree x =
        ∑ _ ∈ Finset.univ.filter (fun x : R ↦ ¬ IsUnit x), Nat.card Rˣ :=
      Finset.sum_congr rfl fun x hx ↦
        degree_unitGraph_of_isUnit_two_of_not_isUnit h2 (Finset.mem_filter.mp hx).2
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcomp : Fintype.card {x : R // ¬ IsUnit x} = Fintype.card R - Nat.card Rˣ := by
      rw [Fintype.card_subtype_compl, hunit_card]
    rw [← Fintype.card_coe]
    convert hcomp using 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter.trans (by simp))
  have hle : Nat.card Rˣ ≤ Fintype.card R := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ Units.val_injective
  have hpos : 1 ≤ Nat.card Rˣ := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  rw [← hsplit, hsum1, hsum2]
  zify [hle, hpos, le_trans hpos hle]
  ring

/-- When `2` is a unit in a finite ring `R`, the number of edges of `unitGraph R` equals
`(Fintype.card R - 1) * Nat.card Rˣ / 2`. -/
theorem card_edgeFinset_unitGraph_of_isUnit_two {R : Type*} [Ring R] [Fintype R]
    (h2 : IsUnit (2 : R)) [Fintype (unitGraph R).edgeSet] :
    (unitGraph R).edgeFinset.card = (Fintype.card R - 1) * Nat.card Rˣ / 2 := by
  have h := two_mul_card_edgeFinset_unitGraph_of_isUnit_two h2
  omega

/-- Over `ZMod n`, `2` is a unit if and only if `n` is odd. -/
theorem isUnit_two_zmod_iff_odd (n : ℕ) : IsUnit (2 : ZMod n) ↔ Odd n :=
  ⟨fun h ↦ Nat.not_even_iff_odd.mp fun hev ↦ ZMod.not_isUnit_two_of_even hev h,
    ZMod.isUnit_two_of_odd⟩

/-- For any odd `n ≥ 1`, `unitGraph (ZMod n)` has `(n - 1) * n.totient / 2` edges. -/
theorem card_edgeFinset_unitGraph_zmod_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    (unitGraph (ZMod n)).edgeFinset.card = (n - 1) * n.totient / 2 := by
  have h := card_edgeFinset_unitGraph_of_isUnit_two ((isUnit_two_zmod_iff_odd n).mpr hn)
  rw [ZMod.card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
  exact h

/-- For any even `n ≥ 1`, `unitGraph (ZMod n)` has `n * n.totient / 2` edges. -/
theorem card_edgeFinset_unitGraph_zmod_of_even {n : ℕ} [NeZero n] (hn : Even n) :
    (unitGraph (ZMod n)).edgeFinset.card = n * n.totient / 2 := by
  have h := card_edgeFinset_unitGraph_of_not_isUnit_two (ZMod.not_isUnit_two_of_even hn)
  rw [ZMod.card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
  exact h

end DegreesAndEdges

/-! ### 3. Bipartiteness of `unitGraph (ZMod n)` -/

section Bipartite

private lemma castHom_zmod_two_eq_zero_iff_even_val {n : ℕ} (hn : Even n) (x : ZMod n) :
    ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) x = 0 ↔ Even x.val := by
  rcases eq_or_ne n 0 with rfl | hn0
  · let z : ℤ := x
    have hz : ((z : ℤ) : ZMod 2) = ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) x := rfl
    rw [← hz, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (2 : ℤ) ∣ z ↔ Even z.natAbs
    rw [even_iff_two_dvd, ← Int.natCast_dvd]
    rfl
  · have : NeZero n := ⟨hn0⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- For every even `n` (including `n = 0`), `unitGraph (ZMod n)` is bipartite with parts given by
even and odd `ZMod.val`. -/
theorem isBipartiteWith_unitGraph_zmod_of_even {n : ℕ} (hn : Even n) :
    (unitGraph (ZMod n)).IsBipartiteWith {x : ZMod n | Even x.val} {x : ZMod n | Odd x.val} := by
  let π₂ : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  refine ⟨Set.disjoint_left.mpr fun x hx0 hx1 ↦ Nat.not_odd_iff_even.mpr hx0 hx1, ?_⟩
  intro x y hadj
  have hu : IsUnit (π₂ x + π₂ y) := by rw [← map_add]; exact hadj.2.map π₂
  simp only [Set.mem_ofPred_eq, ← castHom_zmod_two_eq_zero_iff_even_val hn, ← Nat.not_even_iff_odd]
  by_cases hx : π₂ x = 0 <;> by_cases hy : π₂ y = 0
  · exfalso; rw [hx, hy, add_zero] at hu; exact not_isUnit_zero hu
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exfalso
    have hx1 : π₂ x = 1 := Fin.eq_one_of_ne_zero _ hx
    have hy1 : π₂ y = 1 := Fin.eq_one_of_ne_zero _ hy
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hx1, hy1, h11] at hu
    exact not_isUnit_zero hu

/-- For every even `n` (including `n = 0`), `unitGraph (ZMod n)` is bipartite. -/
theorem isBipartite_unitGraph_zmod_of_even {n : ℕ} (hn : Even n) :
    (unitGraph (ZMod n)).IsBipartite :=
  (isBipartiteWith_unitGraph_zmod_of_even hn).isBipartite

lemma isCycle_three_of_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 3 := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ a := hca.ne
  refine ⟨w, { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }, rfl⟩
  · simp [w, h2, h3, h3.symm, h1.symm]
  · simp [w]
  · simp [w, h2, h3, h1.symm]

lemma exists_cycle_three_unitGraph_zmod_of_odd_of_three_lt {n : ℕ}
    (hodd : Odd n) (hn : 3 < n) :
    ∃ (a : ZMod n) (w : (unitGraph (ZMod n)).Walk a a), w.IsCycle ∧ w.length = 3 := by
  have hn5 : 5 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hn0 : n ≠ 0 := NeZero.ne n
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    change (0 : ZMod n).val = (1 : ZMod n).val at hv
    rw [ZMod.val_zero, ZMod.val_one] at hv
    omega
  by_cases h3 : 3 ∣ n
  · set a := ordProj[3] n
    set m := ordCompl[3] n
    have ham : a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    have ha3 : 3 ≤ a := by
      have hk : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
      have hk_ne : n.factorization 3 ≠ 0 := by omega
      exact (Nat.le_self_pow hk_ne 3).trans_eq' rfl
    by_cases hm1 : m = 1
    · have ha_eq : a = n := by simpa [hm1] using ham
      have ha9 : 9 ≤ n := by
        have hk2 : 2 ≤ n.factorization 3 := by
          by_contra hlt
          have hk1 : n.factorization 3 = 1 := by
            have := Nat.prime_three.factorization_pos_of_dvd hn0 h3
            omega
          have : a = 3 := by simp [a, hk1]
          omega
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (n.factorization 3) := Nat.pow_le_pow_right (by decide) hk2
          _ = n := ha_eq
      have h04 : (0 : ZMod n) ≠ 4 := by
        intro h
        have hv := congrArg ZMod.val h
        change (0 : ZMod n).val = ((4 : ℕ) : ZMod n).val at hv
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have h14 : (1 : ZMod n) ≠ 4 := by
        intro h
        have hv := congrArg ZMod.val h
        change (1 : ZMod n).val = ((4 : ℕ) : ZMod n).val at hv
        rw [ZMod.val_one, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hu4 : IsUnit (4 : ZMod n) := by
        rw [show (4 : ZMod n) = ((4 : ℕ) : ZMod n) from rfl, ZMod.isUnit_iff_coprime,
          show (4 : ℕ) = 2 ^ 2 from rfl]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr
          (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hodd))).pow_left 2
      have hu5 : IsUnit (5 : ZMod n) := by
        rw [show (5 : ZMod n) = ((5 : ℕ) : ZMod n) from rfl, ZMod.isUnit_iff_coprime, ← ha_eq]
        exact (by decide : Nat.Coprime 5 3).pow_right _
      refine ⟨0, isCycle_three_of_adj
        ⟨h01, by simp⟩
        ⟨h14, by simpa only [show (1 : ZMod n) + 4 = 5 from by ring] using hu5⟩
        ⟨h04.symm, by simpa only [add_zero] using hu4⟩⟩
    · have hm_pos : 0 < m := Nat.ordCompl_pos 3 hn0
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨a, by rw [mul_comm, ham]⟩
      have hm_ndvd3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn0
      have hm5 : 5 ≤ m := by
        have hm2 : 2 ≤ m := by omega
        by_cases hm3 : m = 3
        · exact absurd (by rw [← hm3]) hm_ndvd3
        · obtain ⟨t, ht⟩ := hm_odd
          omega
      have : NeZero m := ⟨hm_pos.ne'⟩
      have : Fact (1 < m) := ⟨by omega⟩
      have hcop : a.Coprime m := (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left _
      let e : ZMod n ≃+* ZMod a × ZMod m :=
        (ZMod.ringEquivCongr ham.symm).trans (ZMod.chineseRemainder hcop)
      let z : ZMod n := e.symm (1, 2)
      have hz0 : z ≠ 0 := fun hz ↦ by
        have := congrArg (Prod.fst ∘ e) hz
        simp only [Function.comp_apply, e.apply_symm_apply, map_zero, Prod.fst_zero, z] at this
        have h10 : (1 : ZMod a) ≠ 0 := by have : Fact (1 < a) := ⟨by omega⟩; exact one_ne_zero
        exact h10 this
      have hz1 : z ≠ 1 := fun hz ↦ by
        have := congrArg (Prod.snd ∘ e) hz
        simp only [Function.comp_apply, e.apply_symm_apply, map_one, Prod.snd_one, z] at this
        have h21 : (2 : ZMod m) ≠ 1 := by
          intro h
          have hv := congrArg ZMod.val h
          change ((2 : ℕ) : ZMod m).val = (1 : ZMod m).val at hv
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hv
          omega
        exact h21 this
      have huz : IsUnit z := by
        have hz_pair : IsUnit ((1 : ZMod a), (2 : ZMod m)) :=
          Prod.isUnit_iff.mpr ⟨isUnit_one, ZMod.isUnit_two_of_odd hm_odd⟩
        simpa [z] using hz_pair.map e.symm
      have hu1z : IsUnit (1 + z) := by
        have ha_odd : Odd a := hodd.of_dvd_nat ⟨m, ham.symm⟩
        have h3m : IsUnit (3 : ZMod m) := by
          rw [show (3 : ZMod m) = ((3 : ℕ) : ZMod m) from rfl, ZMod.isUnit_iff_coprime]
          exact Nat.prime_three.coprime_iff_not_dvd.mpr hm_ndvd3
        have hpair : IsUnit (e (1 + z)) := by
          rw [map_add, map_one, e.apply_symm_apply]
          have h12 : (1 : ZMod a × ZMod m) + (1, 2) = (2, 3) := by
            ext <;> [simp [one_add_one_eq_two]; norm_num]
          rw [h12, Prod.isUnit_iff]
          exact ⟨ZMod.isUnit_two_of_odd ha_odd, h3m⟩
        simpa using hpair.map e.symm
      refine ⟨0, isCycle_three_of_adj
        ⟨h01, by simp⟩ ⟨hz1.symm, hu1z⟩ ⟨hz0, by simpa using huz⟩⟩
  · have h02 : (0 : ZMod n) ≠ 2 := by
      intro h
      have hv := congrArg ZMod.val h
      change (0 : ZMod n).val = ((2 : ℕ) : ZMod n).val at hv
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have h12 : (1 : ZMod n) ≠ 2 := by
      intro h
      have hv := congrArg ZMod.val h
      change (1 : ZMod n).val = ((2 : ℕ) : ZMod n).val at hv
      rw [ZMod.val_one, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hu2 : IsUnit (2 : ZMod n) := ZMod.isUnit_two_of_odd hodd
    have hu3 : IsUnit (3 : ZMod n) := by
      rw [show (3 : ZMod n) = ((3 : ℕ) : ZMod n) from rfl, ZMod.isUnit_iff_coprime]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr h3
    refine ⟨0, isCycle_three_of_adj
      ⟨h01, by simp⟩
      ⟨h12, by simpa only [show (1 : ZMod n) + 2 = 3 from by ring] using hu3⟩
      ⟨h02.symm, by simpa only [add_zero] using hu2⟩⟩

/-- For every odd `n > 3`, `unitGraph (ZMod n)` contains a triangle and is therefore not
bipartite. -/
theorem not_isBipartite_unitGraph_zmod_of_odd_of_three_lt {n : ℕ} (hodd : Odd n) (hn : 3 < n) :
    ¬ (unitGraph (ZMod n)).IsBipartite := by
  rw [isBipartite_iff_not_exists_odd_isCycle]
  obtain ⟨a, w, hw, hlen⟩ := exists_cycle_three_unitGraph_zmod_of_odd_of_three_lt hodd hn
  exact fun hno ↦ hno ⟨a, w, hw, hlen ▸ by decide⟩

end Bipartite

end SimpleGraph
