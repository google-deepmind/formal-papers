module

public import PaperLib.Combinatorics.SimpleGraph.SteinerHypermatrixSign
public import PaperLib.LinearAlgebra.NonnegativeTensor.CharacteristicPoly
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases

/-!
# Steiner Distance Hypermatrices of Trees: Contraction, Odd-Order Vanishing, and Conjectures

This module develops the Cooper–Tauscheck and Cooper–Du theory of Steiner distance hypermatrices
for trees and graphs, bridging `SimpleGraph.steinerHyperdet` with `Hypermatrix.resultantDet` and
establishing odd-order vanishing, small-tree invariance, spanning monotonicity, and open
conjectures under standard Lean axioms:

1. **Resultant-determinant bridge and isomorphism invariance
   (`SimpleGraph.steinerHyperdet_eq_resultantDet`, `SimpleGraph.Iso.steinerHyperdet_eq`,
   `SimpleGraph.Iso.steinerSpectralRadius_eq`)**:
   For nonempty finite `V` and `2 ≤ k`, `G.steinerHyperdet k` coincides with
   `(G.steinerHypermatrix k : Hypermatrix k V ℝ).resultantDet hk`. Consequently both
   `SimpleGraph.steinerHyperdet` and the complex spectral radius of `G.steinerHypermatrix k` are
   invariant under graph isomorphisms `G ≃g H`.
2. **Tree edge-cut contraction decomposition
   (`SimpleGraph.IsTree.contract_steinerHypermatrix_edge_term`,
   `SimpleGraph.IsTree.contract_steinerHypermatrix_eq_sum`)**:
   For any finite tree `T`, order `1 ≤ k`, and vector `x : V → R` over a commutative ring `R`, the
   contraction `(T.steinerHypermatrix k).contract x w` splits over `e ∈ T.edgeFinset` as
   `(∑ z, x z) ^ (k - 1) - (∑ z ∈ S_e(w), x z) ^ (k - 1)`, where `S_e(w)` is the connected
   component of `T - e` containing `w`.
3. **Odd-order vanishing of tree Steiner hyperdeterminants
   (`SimpleGraph.IsTree.steinerHyperdet_eq_zero_of_odd`,
   `SimpleGraph.IsTree.steinerHypermatrixSignAt_of_odd`)**:
   Following Cooper & Tauscheck (2024, *Discrete Math.* 347(4), Paper 113849), for every finite
   tree `T` with `2 < Fintype.card V` and every odd order `k ≥ 2`, choosing a vertex `v₁` with two
   distinct neighbors `u ≠ w` and a primitive `(k - 1)`-th root of `-1` yields a nonzero vector
   `x : V → ℂ` annihilating `contract (T.steinerHypermatrix k) x`, forcing
   `T.steinerHyperdet k = 0` (and hence `T.SteinerHypermatrixSignAt k` vacuously).
4. **Small-tree isomorphism and odd-order tree invariance
   (`SimpleGraph.IsTree.nonempty_iso_of_card_le_three`,
   `SimpleGraph.IsTree.steinerHyperdet_eq_of_card_le_three`,
   `SimpleGraph.IsTree.steinerHyperdet_eq_of_odd`)**:
   Any two finite trees of equal cardinality `≤ 3` are isomorphic, so their Steiner
   hyperdeterminants coincide for every `k`; combined with odd-order vanishing, any two finite
   trees of equal cardinality have the same Steiner hyperdeterminant at every odd order `k`.
5. **Open conjectures, spanning monotonicity, and base witnesses
   (`SimpleGraph.SteinerHyperdetTreeInvariantConjecture`,
   `SimpleGraph.SteinerSpectralRadiusPathMaxConjecture`,
   `SimpleGraph.Connected.steinerSpectralRadius_anti`,
   `SimpleGraph.steinerHyperdet_pathGraph_three_eq_zero`,
   `SimpleGraph.steinerSpectralRadius_pathGraph_two`,
   `SimpleGraph.steinerSpectralRadius_pathMax_of_card_le_two`)**:
   States the Cooper–Tauscheck tree-invariance conjecture and the Cooper–Du path-maximization
   conjecture for Steiner spectral radius, proves spanning-subgraph antitonicity of the Steiner
   spectral radius via `Hypermatrix.spectralRadius_mono`, computes `ρ(M_k(P_2)) = 2^(k - 1) - 1`,
   and verifies the unconditional base cases `P_3` (`Odd k`) and `|V| ≤ 2`.

## Main declarations

* `SimpleGraph.steinerHyperdet_eq_resultantDet`, `SimpleGraph.Iso.steinerHyperdet_eq`,
  `SimpleGraph.Iso.steinerSpectralRadius_eq`.
* `SimpleGraph.IsTree.contract_steinerHypermatrix_edge_term`,
  `SimpleGraph.IsTree.contract_steinerHypermatrix_eq_sum`.
* `SimpleGraph.IsTree.steinerHyperdet_eq_zero_of_odd`,
  `SimpleGraph.IsTree.steinerHypermatrixSignAt_of_odd`.
* `SimpleGraph.IsTree.nonempty_iso_of_card_le_three`,
  `SimpleGraph.IsTree.steinerHyperdet_eq_of_card_le_three`,
  `SimpleGraph.IsTree.steinerHyperdet_eq_of_odd`.
* `SimpleGraph.SteinerHyperdetTreeInvariantConjecture`,
  `SimpleGraph.steinerHyperdetTreeInvariantConjecture_iff`,
  `SimpleGraph.SteinerSpectralRadiusPathMaxConjecture`,
  `SimpleGraph.steinerSpectralRadiusPathMaxConjecture_iff`,
  `SimpleGraph.Connected.steinerSpectralRadius_anti`,
  `SimpleGraph.steinerHyperdet_pathGraph_three_eq_zero`,
  `SimpleGraph.steinerSpectralRadius_pathGraph_two`,
  `SimpleGraph.steinerSpectralRadius_pathMax_of_card_le_two`.

## References

* Joshua Cooper, Zhibin Du, *Note on the Spectra of Steiner Distance Hypermatrices*,
  arXiv:2403.02287 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Section 1: Resultant-Determinant Bridge and Isomorphism Invariance -/

section ResultantAndIso

private lemma contractionPoly_comp_symm_eq_contractPoly {k n : ℕ} {V R : Type*} [Fintype V]
    [CommSemiring R] (e : V ≃ Fin n) (A : Hypermatrix k V R) (i : Fin n) :
    Hypermatrix.contractionPoly (fun m : Fin k → Fin n ↦ A (e.symm ∘ m)) i =
      Hypermatrix.contractPoly e A i := by
  cases k with
  | zero => simp
  | succ r =>
    rw [Hypermatrix.contractionPoly_apply_succ, Hypermatrix.contractPoly_apply_succ]
    refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin r ↦ e) _ _ fun m ↦ ?_).symm
    have hcons :
        e.symm ∘ Fin.cons (α := fun _ ↦ Fin n) i ((Equiv.piCongrRight fun _ : Fin r ↦ e) m) =
          Fin.cons (e.symm i) m := by
      ext a
      refine Fin.cases rfl (fun j ↦ ?_) a
      simp
    have hprod : (∏ j : Fin r, (MvPolynomial.X (e (m j)) : MvPolynomial (Fin n) R)) =
        ∏ j : Fin r, MvPolynomial.X (((Equiv.piCongrRight fun _ : Fin r ↦ e) m) j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    rw [Hypermatrix.consIdx_def, hcons, ← hprod]

private lemma spectralRadius_pushforward {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (A : Hypermatrix r V ℝ) :
    (A.pushforward e).spectralRadius = A.spectralRadius := by
  rw [Hypermatrix.spectralRadius_def, Hypermatrix.spectralRadius_def]
  congr 1
  ext t
  refine exists_congr fun μ ↦ and_congr_left fun _ ↦ ?_
  have hto : Hypermatrix.toComplex (A.pushforward e) =
      (Hypermatrix.toComplex A).pushforward e := by
    funext m
    simp [Hypermatrix.toComplex_apply, Hypermatrix.pushforward_apply]
  rw [hto]
  constructor
  · rintro ⟨z, hz_ne, hz_eq⟩
    refine ⟨z ∘ e, fun h0 ↦ hz_ne (funext fun w ↦ by
      simpa using congrFun h0 (e.symm w)), ?_⟩
    funext v
    have hv := congrFun hz_eq (e v)
    rw [Hypermatrix.contract_pushforward] at hv
    simpa using hv
  · rintro ⟨z, hz_ne, hz_eq⟩
    refine ⟨z ∘ e.symm, fun h0 ↦ hz_ne (funext fun v ↦ by
      simpa using congrFun h0 (e v)), ?_⟩
    funext w
    rw [Hypermatrix.contract_pushforward]
    have hcomp : (z ∘ e.symm) ∘ e = z := funext fun v ↦ by simp
    rw [hcomp, hz_eq]
    rfl

/-- For nonempty finite `V` and `2 ≤ k`, `G.steinerHyperdet k` coincides with
`(G.steinerHypermatrix k : Hypermatrix k V ℝ).resultantDet hk`. -/
theorem steinerHyperdet_eq_resultantDet {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    G.steinerHyperdet k = (G.steinerHypermatrix k : Hypermatrix k V ℝ).resultantDet hk := by
  rw [steinerHyperdet_def,
    Hypermatrix.hyperdet_eq_multivariateResultant (Nat.succ_le_of_lt Fintype.card_pos) hk,
    Hypermatrix.resultantDet_def]
  congr 1
  funext i
  exact contractionPoly_comp_symm_eq_contractPoly (Fintype.equivFin V)
    (G.steinerHypermatrix k : Hypermatrix k V ℝ) i

/-- Graph isomorphisms preserve the Steiner hyperdeterminant `SimpleGraph.steinerHyperdet`. -/
theorem Iso.steinerHyperdet_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.steinerHyperdet k = H.steinerHyperdet k := by
  by_cases hk : 2 ≤ k
  · rcases isEmpty_or_nonempty V with hV | hV
    · have hW : IsEmpty W := e.toEquiv.symm.isEmpty
      rw [steinerHyperdet_def, steinerHyperdet_def,
        Hypermatrix.hyperdet_def, Hypermatrix.hyperdet_def]
      simp [Fintype.card_eq_zero]
    · have hW : Nonempty W := ⟨e hV.some⟩
      rw [G.steinerHyperdet_eq_resultantDet hk, H.steinerHyperdet_eq_resultantDet hk]
      have hpush :
          ((G.steinerHypermatrix k : Hypermatrix k V ℝ).pushforward e.toEquiv) =
            (H.steinerHypermatrix k : Hypermatrix k W ℝ) := by
        funext m
        rw [Hypermatrix.pushforward_apply]
        exact e.symm.steinerHypermatrix_eq k m
      rw [← hpush, Hypermatrix.resultantDet_pushforward]
  · rw [steinerHyperdet_def, steinerHyperdet_def,
      Hypermatrix.hyperdet_def, Hypermatrix.hyperdet_def]
    simp [hk]

/-- Graph isomorphisms preserve the complex spectral radius of `G.steinerHypermatrix k`. -/
theorem Iso.steinerSpectralRadius_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius =
      (H.steinerHypermatrix k : Hypermatrix k W ℝ).spectralRadius := by
  have hpush :
      ((G.steinerHypermatrix k : Hypermatrix k V ℝ).pushforward e.toEquiv) =
        (H.steinerHypermatrix k : Hypermatrix k W ℝ) := by
    funext m
    rw [Hypermatrix.pushforward_apply]
    exact e.symm.steinerHypermatrix_eq k m
  rw [← hpush, spectralRadius_pushforward]

end ResultantAndIso

/-! ### Section 2: Tree Edge-Cut Contraction Decomposition -/

section TreeContraction

private lemma sum_ite_forall_mem_mul_prod_contr {V R : Type*} [CommSemiring R] [Fintype V]
    [DecidableEq V] (r : ℕ) (S : Finset V) (x : V → R) :
    (∑ m : Fin r → V,
        (if ∀ j : Fin r, m j ∈ S then (1 : R) else 0) * ∏ j : Fin r, x (m j)) =
      (∑ z ∈ S, x z) ^ r := by
  have hprod :
      (∑ z ∈ S, x z) ^ r =
        ∏ _ : Fin r, ∑ z : V, (if z ∈ S then x z else 0) := by
    simp [Finset.sum_ite_mem]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : ∀ j : Fin r, m j ∈ S
  · simp [hm]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hm
    rw [ite_eq_right_iff.mpr fun hp ↦ (hm hp).elim, zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm

private lemma sum_edge_cut_contr {V R : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} {a b : V} (hab : T.Adj a b)
    (x : V → R) {w : V} (hw : w ∈ T.edgeSide a b) :
    (∑ m : Fin r → V,
        (if s(a, b) ∈ (T.subtreeHull (Set.range (Fin.cons w m))).edgeFinset' then (1 : R)
          else 0) * ∏ j : Fin r, x (m j)) =
      (∑ z : V, x z) ^ r - (∑ z ∈ T.edgeSide a b, x z) ^ r := by
  have hbr : T.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  have hdisj : Disjoint (T.edgeSide a b) (T.edgeSide b a) := hbr.disjoint_edgeSide
  have hcompl : (T.edgeSide a b)ᶜ = T.edgeSide b a :=
    hbr.compl_edgeSide hT.connected.preconnected
  have hnw : w ∉ T.edgeSide b a := Finset.disjoint_left.mp hdisj hw
  have huniv_eq :
      (∑ m : Fin r → V, ∏ j : Fin r, x (m j)) =
        ∑ m : Fin r → V,
          (if ∀ j : Fin r, m j ∈ (Finset.univ : Finset V) then (1 : R) else 0) *
            ∏ j : Fin r, x (m j) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hall : ∀ j : Fin r, m j ∈ (Finset.univ : Finset V) := fun _ ↦ Finset.mem_univ _
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hall).elim, one_mul]
  have hind (m : Fin r → V) :
      (if s(a, b) ∈ (T.subtreeHull (Set.range (Fin.cons w m))).edgeFinset' then (1 : R) else 0) =
        1 - if ∀ j : Fin r, m j ∈ T.edgeSide a b then (1 : R) else 0 := by
    have hmem_iff :=
      hT.mem_edgeFinset'_subtreeHull_range_iff (Nat.succ_pos r) (Fin.cons w m) hab
    by_cases hm : ∀ j : Fin r, m j ∈ T.edgeSide a b
    · have hnot : s(a, b) ∉ (T.subtreeHull (Set.range (Fin.cons w m))).edgeFinset' := by
        rw [hmem_iff]
        rintro ⟨_, j₂, hj₂⟩
        refine Fin.cases ?_ (fun j ↦ ?_) j₂ hj₂
        · exact hnw
        · exact fun hmv ↦ Finset.disjoint_left.mp hdisj (hm j) hmv
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hm).elim, sub_self]
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hm
      have hj₀' : m j₀ ∈ T.edgeSide b a := by
        rw [← hcompl, Finset.mem_compl]
        exact hj₀
      have hmem : s(a, b) ∈ (T.subtreeHull (Set.range (Fin.cons w m))).edgeFinset' :=
        hmem_iff.mpr ⟨⟨0, hw⟩, ⟨j₀.succ, hj₀'⟩⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hm hp).elim, sub_zero]
  simp_rw [hind, sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [huniv_eq, sum_ite_forall_mem_mul_prod_contr r Finset.univ x,
    sum_ite_forall_mem_mul_prod_contr r (T.edgeSide a b) x]

/-- For an edge `s(u, v)` of a finite tree `T`, the symmetric contraction summand at `w`
simplifies to `(∑ z, x z) ^ (k - 1) - (∑ z ∈ S, x z) ^ (k - 1)` where `S` is the component of
`T - s(u, v)` containing `w`. -/
theorem IsTree.contract_steinerHypermatrix_edge_term {V R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} {u v : V} (huv : T.Adj u v)
    (x : V → R) (w : V) :
    Sym2.lift
        ⟨fun a b ↦
          (∑ z : V, x z) ^ (k - 1) -
            ((if w ∈ T.edgeSide a b then ∑ z ∈ T.edgeSide a b, x z else 0) +
             (if w ∈ T.edgeSide b a then ∑ z ∈ T.edgeSide b a, x z else 0)) ^ (k - 1),
        fun _ _ ↦ by simp only [add_comm]⟩ s(u, v) =
      (∑ z : V, x z) ^ (k - 1) -
        (if w ∈ T.edgeSide u v then ∑ z ∈ T.edgeSide u v, x z else
          ∑ z ∈ T.edgeSide v u, x z) ^ (k - 1) := by
  have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hdisj : Disjoint (T.edgeSide u v) (T.edgeSide v u) := hbr.disjoint_edgeSide
  have hcompl : (T.edgeSide u v)ᶜ = T.edgeSide v u :=
    hbr.compl_edgeSide hT.connected.preconnected
  rw [Sym2.lift_mk]
  dsimp only
  by_cases hw : w ∈ T.edgeSide u v
  · have hnw : w ∉ T.edgeSide v u := Finset.disjoint_left.mp hdisj hw
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnw, add_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hw h]
  · have hwv : w ∈ T.edgeSide v u := by
      rw [← hcompl, Finset.mem_compl]
      exact hw
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw,
      ite_eq_left_iff.mpr fun h ↦ absurd hwv h, zero_add,
      ite_eq_right_iff.mpr fun h ↦ absurd h hw]

/-- Edge-cut contraction formula for `T.steinerHypermatrix k` (`1 ≤ k`) in a finite tree `T`. -/
theorem IsTree.contract_steinerHypermatrix_eq_sum {V R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) {k : ℕ}
    (hk : 1 ≤ k) (x : V → R) (w : V) :
    Hypermatrix.contract (T.steinerHypermatrix k : Hypermatrix k V R) x w =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦
            (∑ z : V, x z) ^ (k - 1) -
              ((if w ∈ T.edgeSide u v then ∑ z ∈ T.edgeSide u v, x z else 0) +
               (if w ∈ T.edgeSide v u then ∑ z ∈ T.edgeSide v u, x z else 0)) ^ (k - 1),
          fun _ _ ↦ by simp only [add_comm]⟩ e := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Hypermatrix.contract_apply_succ]
  simp_rw [hT.steinerHypermatrix_apply_eq_sum (Nat.succ_pos r), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have huv : T.Adj u v := mem_edgeFinset.mp he
  have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hcompl : (T.edgeSide u v)ᶜ = T.edgeSide v u :=
    hbr.compl_edgeSide hT.connected.preconnected
  rw [hT.contract_steinerHypermatrix_edge_term huv x w, Nat.add_sub_cancel]
  by_cases hw : w ∈ T.edgeSide u v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    exact sum_edge_cut_contr hT huv x hw
  · have hwv : w ∈ T.edgeSide v u := by
      rw [← hcompl, Finset.mem_compl]
      exact hw
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, Sym2.eq_swap]
    exact sum_edge_cut_contr hT huv.symm x hwv

end TreeContraction

/-! ### Section 3: Odd-Order Vanishing of Tree Steiner Hyperdeterminants -/

section OddOrderVanishing

private lemma exists_vertex_two_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 < Fintype.card V) :
    ∃ v₁ u w : V, u ≠ w ∧ T.Adj v₁ u ∧ T.Adj v₁ w := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b₀, hab₀⟩ := exists_pair_ne V
  obtain ⟨p₀, _⟩ := hT.connected.exists_isPath a b₀
  have hab : ∃ b : V, T.Adj a b := by
    cases p₀ with
    | nil => exact absurd rfl hab₀
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨b, hab⟩ := hab
  have hz : ∃ z : V, z ≠ a ∧ z ≠ b := by
    classical
    by_contra hnone
    have hsub : (Finset.univ : Finset V) ⊆ {a, b} := fun z _ ↦ by
      by_cases hza : z = a
      · simp [hza]
      · by_cases hzb : z = b
        · simp [hzb]
        · exact absurd ⟨z, hza, hzb⟩ hnone
    have hle : Fintype.card V ≤ ({a, b} : Finset V).card := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hza, hzb⟩ := hz
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath b z
  cases p with
  | nil => exact absurd rfl hzb
  | @cons _ c _ hbc q =>
    by_cases hca : c = a
    · subst hca
      cases q with
      | nil => exact absurd rfl hza
      | @cons _ d _ had r =>
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        have hbd : b ≠ d := fun h ↦ by
          apply hnd.1
          right
          rw [h]
          exact r.start_mem_support
        exact ⟨c, b, d, hbd, hab, had⟩
    · exact ⟨b, a, c, fun h ↦ hca h.symm, hab.symm, hbc⟩

/-- **Cooper–Tauscheck odd-order vanishing theorem**: for every finite tree `T` with at least
`3` vertices and every odd order `k ≥ 2`, `T.steinerHyperdet k = 0`. -/
theorem IsTree.steinerHyperdet_eq_zero_of_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 < Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    T.steinerHyperdet k = 0 := by
  classical
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₁, u, w, huw, h1, h2⟩ := exists_vertex_two_adj hT hcard
  have huv₁ : u ≠ v₁ := h1.ne.symm
  have hwv₁ : w ≠ v₁ := h2.ne.symm
  set r := k - 1
  have hr0 : r ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have heven : Even r := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (r : ℂ))
  have hζ_pow : ζ ^ r = -1 := by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    have hmul : (r : ℂ) * (Real.pi * Complex.I / (r : ℂ)) = Real.pi * Complex.I := by
      field_simp [Nat.cast_ne_zero.mpr hr0]
    rw [hmul, Complex.exp_pi_mul_I]
  let x : V → ℂ := fun z ↦
    if z = u then 1 else if z = w then ζ else if z = v₁ then -(1 + ζ) else 0
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hu_eq := congrFun h0 u
    simp [x] at hu_eq
  have hx_sum_set : ∀ S : Finset V,
      (∑ z ∈ S, x z) =
        (if u ∈ S then (1 : ℂ) else 0) + (if w ∈ S then ζ else 0) +
          (if v₁ ∈ S then -(1 + ζ) else 0) := fun S ↦ by
    have hpt : ∀ z : V,
        x z = (if z = u then (1 : ℂ) else 0) + (if z = w then ζ else 0) +
          (if z = v₁ then -(1 + ζ) else 0) := fun z ↦ by
      dsimp only [x]
      by_cases hzu : z = u
      · rw [hzu]; simp [huw, huv₁]
      · by_cases hzw : z = w
        · rw [hzw]; simp [huw.symm, hwv₁]
        · by_cases hzv : z = v₁
          · rw [hzv]; simp [huv₁.symm, hwv₁.symm]
          · simp [hzu, hzw, hzv]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hx_univ : (∑ z : V, x z) = 0 := by
    rw [hx_sum_set Finset.univ]
    simp [add_assoc]
  have hcontract_zero :
      Hypermatrix.contract (T.steinerHypermatrix k : Hypermatrix k V ℂ) x = 0 := by
    funext y
    rw [hT.contract_steinerHypermatrix_eq_sum (by omega : 1 ≤ k) x y]
    have hterm_e₁ :
        Sym2.lift
            ⟨fun a b ↦
              (∑ z : V, x z) ^ (k - 1) -
                ((if y ∈ T.edgeSide a b then ∑ z ∈ T.edgeSide a b, x z else 0) +
                 (if y ∈ T.edgeSide b a then ∑ z ∈ T.edgeSide b a, x z else 0)) ^ (k - 1),
            fun _ _ ↦ by simp only [add_comm]⟩ s(v₁, u) = -1 := by
      rw [hT.contract_steinerHypermatrix_edge_term h1 x y, hx_univ, zero_pow hr0, zero_sub]
      have hbr1 : T.IsBridge s(v₁, u) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h1
      have hne_e : s(v₁, w) ≠ s(v₁, u) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, hwu⟩ | ⟨hvu, _⟩
        · exact huw hwu.symm
        · exact huv₁ hvu.symm
      have hv₁_side : v₁ ∈ T.edgeSide v₁ u := self_mem_edgeSide T v₁ u
      have hw_side : w ∈ T.edgeSide v₁ u := (h2.mem_edgeSide_iff hne_e).mp hv₁_side
      have hu_nside : u ∉ T.edgeSide v₁ u := hbr1.notMem_edgeSide
      have hu_other : u ∈ T.edgeSide u v₁ := self_mem_edgeSide T u v₁
      have hv₁_nother : v₁ ∉ T.edgeSide u v₁ :=
        fun h ↦ Finset.disjoint_left.mp hbr1.disjoint_edgeSide hv₁_side h
      have hw_nother : w ∉ T.edgeSide u v₁ :=
        fun h ↦ Finset.disjoint_left.mp hbr1.disjoint_edgeSide hw_side h
      change -((if y ∈ T.edgeSide v₁ u then ∑ z ∈ T.edgeSide v₁ u, x z else
          ∑ z ∈ T.edgeSide u v₁, x z) ^ r) = -1
      by_cases hy : y ∈ T.edgeSide v₁ u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, hx_sum_set,
          ite_eq_right_iff.mpr fun h ↦ absurd h hu_nside,
          ite_eq_left_iff.mpr fun h ↦ absurd hw_side h,
          ite_eq_left_iff.mpr fun h ↦ absurd hv₁_side h]
        norm_num [heven.neg_one_pow]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, hx_sum_set,
          ite_eq_left_iff.mpr fun h ↦ absurd hu_other h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hw_nother,
          ite_eq_right_iff.mpr fun h ↦ absurd h hv₁_nother]
        norm_num
    have hterm_e₂ :
        Sym2.lift
            ⟨fun a b ↦
              (∑ z : V, x z) ^ (k - 1) -
                ((if y ∈ T.edgeSide a b then ∑ z ∈ T.edgeSide a b, x z else 0) +
                 (if y ∈ T.edgeSide b a then ∑ z ∈ T.edgeSide b a, x z else 0)) ^ (k - 1),
            fun _ _ ↦ by simp only [add_comm]⟩ s(v₁, w) = 1 := by
      rw [hT.contract_steinerHypermatrix_edge_term h2 x y, hx_univ, zero_pow hr0, zero_sub]
      have hbr2 : T.IsBridge s(v₁, w) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h2
      have hne_e : s(v₁, u) ≠ s(v₁, w) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, huw'⟩ | ⟨hvw, _⟩
        · exact huw huw'
        · exact hwv₁ hvw.symm
      have hv₁_side : v₁ ∈ T.edgeSide v₁ w := self_mem_edgeSide T v₁ w
      have hu_side : u ∈ T.edgeSide v₁ w := (h1.mem_edgeSide_iff hne_e).mp hv₁_side
      have hw_nside : w ∉ T.edgeSide v₁ w := hbr2.notMem_edgeSide
      have hw_other : w ∈ T.edgeSide w v₁ := self_mem_edgeSide T w v₁
      have hv₁_nother : v₁ ∉ T.edgeSide w v₁ :=
        fun h ↦ Finset.disjoint_left.mp hbr2.disjoint_edgeSide hv₁_side h
      have hu_nother : u ∉ T.edgeSide w v₁ :=
        fun h ↦ Finset.disjoint_left.mp hbr2.disjoint_edgeSide hu_side h
      change -((if y ∈ T.edgeSide v₁ w then ∑ z ∈ T.edgeSide v₁ w, x z else
          ∑ z ∈ T.edgeSide w v₁, x z) ^ r) = 1
      by_cases hy : y ∈ T.edgeSide v₁ w
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, hx_sum_set,
          ite_eq_left_iff.mpr fun h ↦ absurd hu_side h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hw_nside,
          ite_eq_left_iff.mpr fun h ↦ absurd hv₁_side h]
        have hval : (1 : ℂ) + 0 + -(1 + ζ) = -ζ := by ring
        rw [hval, heven.neg_pow, hζ_pow]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, hx_sum_set,
          ite_eq_right_iff.mpr fun h ↦ absurd h hu_nother,
          ite_eq_left_iff.mpr fun h ↦ absurd hw_other h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hv₁_nother]
        have hval : (0 : ℂ) + ζ + 0 = ζ := by ring
        rw [hval, hζ_pow]
        norm_num
    have he1_mem : s(v₁, u) ∈ T.edgeFinset := mem_edgeFinset.mpr h1
    have he2_mem : s(v₁, w) ∈ T.edgeFinset := mem_edgeFinset.mpr h2
    have he12_ne : s(v₁, u) ≠ s(v₁, w) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, huw'⟩ | ⟨hvw, _⟩
      · exact huw huw'
      · exact hwv₁ hvw.symm
    have he2_erase : s(v₁, w) ∈ T.edgeFinset.erase s(v₁, u) :=
      Finset.mem_erase.mpr ⟨he12_ne.symm, he2_mem⟩
    rw [← Finset.add_sum_erase T.edgeFinset _ he1_mem,
      ← Finset.add_sum_erase (T.edgeFinset.erase s(v₁, u)) _ he2_erase,
      hterm_e₁, hterm_e₂]
    have hrest :
        (∑ e ∈ (T.edgeFinset.erase s(v₁, u)).erase s(v₁, w),
          Sym2.lift
            ⟨fun a b ↦
              (∑ z : V, x z) ^ (k - 1) -
                ((if y ∈ T.edgeSide a b then ∑ z ∈ T.edgeSide a b, x z else 0) +
                 (if y ∈ T.edgeSide b a then ∑ z ∈ T.edgeSide b a, x z else 0)) ^ (k - 1),
            fun _ _ ↦ by simp only [add_comm]⟩ e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he2 : e ≠ s(v₁, w) := (Finset.mem_erase.mp he).1
      have he1 : e ≠ s(v₁, u) := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      have heT : e ∈ T.edgeFinset :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
      induction e using Sym2.ind with | _ a b =>
      have hab : T.Adj a b := mem_edgeFinset.mp heT
      rw [hT.contract_steinerHypermatrix_edge_term hab x y, hx_univ, zero_pow hr0, zero_sub]
      have hbr : T.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
      have hcompl : (T.edgeSide a b)ᶜ = T.edgeSide b a :=
        hbr.compl_edgeSide hT.connected.preconnected
      have hsame_u : v₁ ∈ T.edgeSide a b ↔ u ∈ T.edgeSide a b := h1.mem_edgeSide_iff he1.symm
      have hsame_w : v₁ ∈ T.edgeSide a b ↔ w ∈ T.edgeSide a b := h2.mem_edgeSide_iff he2.symm
      have hside_sum : ∀ S : Finset V, (S = T.edgeSide a b ∨ S = T.edgeSide b a) →
          ∑ z ∈ S, x z = 0 := by
        intro S hS
        rw [hx_sum_set]
        rcases hS with rfl | rfl
        · by_cases hv : v₁ ∈ T.edgeSide a b
          · have hu : u ∈ T.edgeSide a b := hsame_u.mp hv
            have hw' : w ∈ T.edgeSide a b := hsame_w.mp hv
            simp [hu, hw', hv]
          · have hu : u ∉ T.edgeSide a b := fun h ↦ hv (hsame_u.mpr h)
            have hw' : w ∉ T.edgeSide a b := fun h ↦ hv (hsame_w.mpr h)
            simp [hu, hw', hv]
        · by_cases hv : v₁ ∈ T.edgeSide b a
          · have hv_n : v₁ ∉ T.edgeSide a b :=
              fun h ↦ Finset.disjoint_left.mp hbr.disjoint_edgeSide h hv
            have hu_n : u ∉ T.edgeSide a b := fun h ↦ hv_n (hsame_u.mpr h)
            have hw_n : w ∉ T.edgeSide a b := fun h ↦ hv_n (hsame_w.mpr h)
            have hu : u ∈ T.edgeSide b a := by rw [← hcompl, Finset.mem_compl]; exact hu_n
            have hw' : w ∈ T.edgeSide b a := by rw [← hcompl, Finset.mem_compl]; exact hw_n
            simp [hu, hw', hv]
          · have hv_ab : v₁ ∈ T.edgeSide a b := by
              rw [← hcompl, Finset.mem_compl] at hv
              exact not_not.mp hv
            have hu_ab : u ∈ T.edgeSide a b := hsame_u.mp hv_ab
            have hw_ab : w ∈ T.edgeSide a b := hsame_w.mp hv_ab
            have hu : u ∉ T.edgeSide b a :=
              fun h ↦ Finset.disjoint_left.mp hbr.disjoint_edgeSide hu_ab h
            have hw' : w ∉ T.edgeSide b a :=
              fun h ↦ Finset.disjoint_left.mp hbr.disjoint_edgeSide hw_ab h
            simp [hu, hw', hv]
      change -((if y ∈ T.edgeSide a b then ∑ z ∈ T.edgeSide a b, x z else
          ∑ z ∈ T.edgeSide b a, x z) ^ r) = 0
      split_ifs
      · rw [hside_sum (T.edgeSide a b) (Or.inl rfl), zero_pow hr0, neg_zero]
      · rw [hside_sum (T.edgeSide b a) (Or.inr rfl), zero_pow hr0, neg_zero]
    rw [hrest, add_zero]
    norm_num
  have hc_det :
      ((T.steinerHyperdet k : ℝ) : ℂ) =
        (T.steinerHypermatrix k : Hypermatrix k V ℂ).resultantDet hk := by
    change Complex.ofRealHom (T.steinerHyperdet k) = _
    rw [T.steinerHyperdet_eq_resultantDet hk, Hypermatrix.map_resultantDet hk Complex.ofRealHom]
    congr 1
    funext m
    exact steinerHypermatrix_map Complex.ofRealHom T k m
  have hc_zero : (T.steinerHypermatrix k : Hypermatrix k V ℂ).resultantDet hk = 0 :=
    (Hypermatrix.resultantDet_eq_zero_iff_exists_nonzero_contract_eq_zero hk
      (T.steinerHypermatrix k : Hypermatrix k V ℂ)).mpr ⟨x, hx_ne, hcontract_zero⟩
  rw [hc_zero] at hc_det
  exact Complex.ofReal_eq_zero.mp hc_det

/-- Consequently, `T.SteinerHypermatrixSignAt k` holds vacuously for every finite tree `T` with
`2 < Fintype.card V` and every odd order `k ≥ 2`. -/
theorem IsTree.steinerHypermatrixSignAt_of_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 < Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    T.SteinerHypermatrixSignAt k := by
  rw [steinerHypermatrixSignAt_iff]
  intro hne
  exact absurd (hT.steinerHyperdet_eq_zero_of_odd hcard hk hodd) hne

end OddOrderVanishing

/-! ### Section 4: Tree Uniqueness for `|V| ≤ 3` and Odd-Order Tree Invariance -/

section TreeInvariance

private lemma IsTree.nonempty_iso_pathGraph_of_card_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n) (hle : n ≤ 3) :
    Nonempty (T ≃g pathGraph n) := by
  classical
  have hpos : 0 < n := hcard ▸ @Fintype.card_pos V _ hT.nonempty
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · let e := Fintype.equivFinOfCardEq hcard
    refine ⟨RelIso.mk e fun {a b} ↦ ?_⟩
    have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    constructor
    · intro h
      exact absurd (Subsingleton.elim (e a) (e b)) h.ne
    · intro h
      exact absurd (Subsingleton.elim a b) h.ne
  · let e := Fintype.equivFinOfCardEq hcard
    refine ⟨RelIso.mk e fun {a b} ↦ ?_⟩
    have hadj_iff : ∀ x y : V, T.Adj x y ↔ x ≠ y := by
      intro x y
      refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
      obtain ⟨p, _⟩ := hT.connected.exists_isPath x y
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ z _ hxz q =>
        have hzx : z ≠ x := hxz.ne.symm
        have hzy : z = y := by
          by_contra hne
          have hinj : ({x, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne)]
            simp [hxy, hzx.symm]
          have hle3 : 3 ≤ Fintype.card V := by
            rw [← hinj]
            exact Finset.card_le_univ ({x, y, z} : Finset V)
          omega
        rwa [← hzy]
    have hpath_iff : ∀ i j : Fin 2, (pathGraph 2).Adj i j ↔ i ≠ j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]
    rw [hadj_iff a b, hpath_iff (e a) (e b)]
    exact e.injective.ne_iff
  · obtain ⟨v₁, u, w, huw, h1, h2⟩ := exists_vertex_two_adj hT (by omega)
    have huv₁ : u ≠ v₁ := h1.ne.symm
    have hwv₁ : w ≠ v₁ := h2.ne.symm
    let e₁ : Sym2 V := s(v₁, u)
    let e₂ : Sym2 V := s(v₁, w)
    have he₁ : e₁ ∈ T.edgeFinset := mem_edgeFinset.mpr h1
    have he₂ : e₂ ∈ T.edgeFinset := mem_edgeFinset.mpr h2
    have he12 : e₁ ≠ e₂ := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, hwu⟩ | ⟨hvu, _⟩
      · exact huw hwu
      · exact hwv₁ hvu.symm
    have hedg_card : T.edgeFinset.card = 2 := by
      have hc := hT.card_edgeFinset
      omega
    have hedg_eq : T.edgeFinset = {e₁, e₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact he₁
        · rw [Finset.mem_singleton.mp he']; exact he₂
      · rw [Finset.card_pair he12, hedg_card]
    let f : Fin 3 → V := ![u, v₁, w]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
      all_goals first | rfl | exact False.elim (huw hij) | exact False.elim (huv₁ hij) |
        exact False.elim (hwv₁ hij) | exact False.elim (huw hij.symm) |
        exact False.elim (huv₁ hij.symm) | exact False.elim (hwv₁ hij.symm)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simpa using hcard.symm⟩
    let φ : Fin 3 ≃ V := Equiv.ofBijective f hf_bij
    have hrel : ∀ i j : Fin 3, T.Adj (φ i) (φ j) ↔ (pathGraph 3).Adj i j := by
      intro i j
      rw [← mem_edgeSet (G := T), ← mem_edgeFinset, hedg_eq, Finset.mem_insert,
        Finset.mem_singleton, pathGraph_adj]
      fin_cases i <;> fin_cases j <;>
        simp [φ, f, e₁, e₂, huv₁, huv₁.symm, hwv₁, hwv₁.symm, huw, huw.symm]
    exact ⟨(RelIso.mk φ fun {i j} ↦ hrel i j).symm⟩

/-- Any two finite trees on vertex types of equal cardinality `≤ 3` are graph-isomorphic. -/
theorem IsTree.nonempty_iso_of_card_le_three {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) (hle : Fintype.card V ≤ 3) :
    Nonempty (T₁ ≃g T₂) := by
  obtain ⟨e₁⟩ := hT₁.nonempty_iso_pathGraph_of_card_eq rfl hle
  obtain ⟨e₂⟩ := hT₂.nonempty_iso_pathGraph_of_card_eq hcard.symm hle
  exact ⟨e₁.trans e₂.symm⟩

/-- Any two finite trees on vertex types of equal cardinality `≤ 3` have the same Steiner
hyperdeterminant at every order `k`. -/
theorem IsTree.steinerHyperdet_eq_of_card_le_three {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) (hle : Fintype.card V ≤ 3) (k : ℕ) :
    T₁.steinerHyperdet k = T₂.steinerHyperdet k := by
  obtain ⟨e⟩ := hT₁.nonempty_iso_of_card_le_three hT₂ hcard hle
  exact e.steinerHyperdet_eq k

/-- Any two finite trees on vertex types of equal cardinality have the same Steiner
hyperdeterminant at every odd order `k`. -/
theorem IsTree.steinerHyperdet_eq_of_odd {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) {k : ℕ} (hodd : Odd k) :
    T₁.steinerHyperdet k = T₂.steinerHyperdet k := by
  by_cases hk : 2 ≤ k
  · by_cases hle : Fintype.card V ≤ 3
    · exact hT₁.steinerHyperdet_eq_of_card_le_three hT₂ hcard hle k
    · have hgt1 : 2 < Fintype.card V := by omega
      have hgt2 : 2 < Fintype.card W := by omega
      rw [hT₁.steinerHyperdet_eq_zero_of_odd hgt1 hk hodd,
        hT₂.steinerHyperdet_eq_zero_of_odd hgt2 hk hodd]
  · rw [steinerHyperdet_def, steinerHyperdet_def,
      Hypermatrix.hyperdet_def, Hypermatrix.hyperdet_def]
    simp [hk]

end TreeInvariance

/-! ### Section 5: Conjectures, Spanning Monotonicity, and Base Witnesses -/

section ConjecturesAndWitnesses

/-- **Cooper–Tauscheck tree-invariance conjecture** (Cooper & Tauscheck 2024, *Discrete Math.*
347(4), Paper 113849): for every order `k ≥ 2`, the Steiner hyperdeterminant of a finite tree `T`
depends only on `|V(T)|` and `k`. -/
def SteinerHyperdetTreeInvariantConjecture.{u} : Prop :=
  ∀ (V W : Type u) [Fintype V] [Fintype W] (T₁ : SimpleGraph V) (T₂ : SimpleGraph W),
    T₁.IsTree → T₂.IsTree → Fintype.card V = Fintype.card W →
    ∀ k : ℕ, 2 ≤ k → T₁.steinerHyperdet k = T₂.steinerHyperdet k

@[simp]
theorem steinerHyperdetTreeInvariantConjecture_iff.{u} :
    SteinerHyperdetTreeInvariantConjecture.{u} ↔
      ∀ (V W : Type u) [Fintype V] [Fintype W] (T₁ : SimpleGraph V) (T₂ : SimpleGraph W),
        T₁.IsTree → T₂.IsTree → Fintype.card V = Fintype.card W →
        ∀ k : ℕ, 2 ≤ k → T₁.steinerHyperdet k = T₂.steinerHyperdet k := by
  rfl

/-- **Cooper–Du Steiner spectral radius path-maximization conjecture** (Cooper & Du 2024,
*Electron. J. Combin.* 31(3), Paper 3.47): among all finite connected graphs `G` on `n = |V|`
vertices and all orders `k ≥ 2`, the spectral radius of `G.steinerHypermatrix k` is maximized by
the path graph `pathGraph n`. -/
def SteinerSpectralRadiusPathMaxConjecture.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected → ∀ k : ℕ, 2 ≤ k →
    (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
      ((pathGraph (Fintype.card V)).steinerHypermatrix k :
        Hypermatrix k (Fin (Fintype.card V)) ℝ).spectralRadius

@[simp]
theorem steinerSpectralRadiusPathMaxConjecture_iff.{u} :
    SteinerSpectralRadiusPathMaxConjecture.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected → ∀ k : ℕ, 2 ≤ k →
        (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
          ((pathGraph (Fintype.card V)).steinerHypermatrix k :
            Hypermatrix k (Fin (Fintype.card V)) ℝ).spectralRadius := by
  rfl

/-- Adding edges to a connected finite graph `G` cannot increase the spectral radius of
`G.steinerHypermatrix k` (`2 ≤ k`). -/
theorem Connected.steinerSpectralRadius_anti {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} (hle : G ≤ G') (hG : G.Connected) {k : ℕ} (hk : 2 ≤ k) :
    (G'.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
      (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius := by
  have hV : Nonempty V := hG.nonempty
  refine Hypermatrix.spectralRadius_mono hk
    (isSymmetric_steinerHypermatrix G' k) (isNonneg_steinerHypermatrix G' k)
    (isSymmetric_steinerHypermatrix G k) fun m ↦ ?_
  simp only [steinerHypermatrix_apply, Nat.cast_le]
  exact PaperLib.SimpleGraph.Connected.steinerDist_anti hle hG (Set.toFinite _)

/-- Unconditional base check on `P_3 = pathGraph 3`: its Steiner hyperdeterminant vanishes at
every odd order `k ≥ 2`. -/
theorem steinerHyperdet_pathGraph_three_eq_zero {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    (pathGraph 3).steinerHyperdet k = 0 :=
  (isTree_pathGraph_add_one 2).steinerHyperdet_eq_zero_of_odd (by simp) hk hodd

/-- Exact Perron–Frobenius spectral radius of `P_2 = pathGraph 2` at order `k ≥ 2`:
`ρ(M_k(P_2)) = 2 ^ (k - 1) - 1`. -/
theorem steinerSpectralRadius_pathGraph_two {k : ℕ} (hk : 2 ≤ k) :
    ((pathGraph 2).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ).spectralRadius =
      (2 : ℝ) ^ (k - 1) - 1 := by
  have heq : (pathGraph 2) = completeGraph (Fin 2) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pathGraph_adj]
  rw [heq]
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hx_pos : x ∈ Hypermatrix.posOrthant (Fin 2) := fun _ ↦ zero_lt_one
  have hx_ne : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hx_eig :
      ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ).IsEigenvector
        ((2 : ℝ) ^ (k - 1) - 1) x := by
    refine ⟨hx_ne, funext fun i ↦ ?_⟩
    rw [contract_steinerHypermatrix_completeGraph_fin_two (by omega : 1 ≤ k) x i]
    simp only [x, one_pow, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, mul_one]
    norm_num
  exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk
    (isSymmetric_steinerHypermatrix (completeGraph (Fin 2)) k)
    (isNonneg_steinerHypermatrix (completeGraph (Fin 2)) k) hx_pos hx_eig).symm

private lemma spectralRadius_zero_eq_zero {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) : (0 : Hypermatrix r V ℝ).spectralRadius = 0 := by
  rw [Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
    Hypermatrix.isSymmetric_zero Hypermatrix.isNonneg_zero, Hypermatrix.eval_zero_left]

private lemma spectralRadius_of_isEmpty {r : ℕ} {V : Type*} [Fintype V] [IsEmpty V]
    (A : Hypermatrix r V ℝ) : A.spectralRadius = 0 := by
  rw [Hypermatrix.spectralRadius_def]
  have hemp : { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ)
      (Hypermatrix.toComplex A) μ ∧ t = ‖μ‖ } = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro μ ⟨z, hz, _⟩ _
    exact hz (funext isEmptyElim)
  rw [hemp, Real.sSup_empty]

private lemma steinerHypermatrix_eq_zero_of_no_adj {V : Type*}
    {G : SimpleGraph V} (hno : ∀ u v : V, ¬ G.Adj u v) (k : ℕ) :
    (G.steinerHypermatrix k : Hypermatrix k V ℝ) = 0 := by
  funext m
  simp only [steinerHypermatrix_apply, Pi.zero_apply, Nat.cast_eq_zero]
  rw [PaperLib.SimpleGraph.steinerDist_def]
  have hsub : {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧
      Set.range m ⊆ H.verts ∧ H.edgeSet.ncard = n} ⊆ {0} := by
    rintro n ⟨H, _, _, _, rfl⟩
    have hemp : H.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with | _ a b =>
      intro hadj
      exact hno a b (H.adj_sub hadj)
    simp [hemp]
  rcases Set.eq_empty_or_nonempty {n : ℕ | ∃ H : G.Subgraph, H.Connected ∧ H.verts.Finite ∧
      Set.range m ⊆ H.verts ∧ H.edgeSet.ncard = n} with h0 | ⟨n, hn⟩
  · rw [h0, Nat.sInf_empty]
  · have hn0 : n = 0 := hsub hn
    subst hn0
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le hn)

private lemma pathGraph_iso_of_eq {m n : ℕ} (h : m = n) :
    Nonempty (pathGraph m ≃g pathGraph n) := by
  subst h
  exact ⟨Iso.refl⟩

/-- Unconditional base verification of path-maximization for Steiner spectral radius on all graphs
with `Fintype.card V ≤ 2` and `2 ≤ k`. -/
theorem steinerSpectralRadius_pathMax_of_card_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hle : Fintype.card V ≤ 2) {k : ℕ} (hk : 2 ≤ k) :
    (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
      ((pathGraph (Fintype.card V)).steinerHypermatrix k :
        Hypermatrix k (Fin (Fintype.card V)) ℝ).spectralRadius := by
  have hcases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have hF : IsEmpty (Fin (Fintype.card V)) := by rw [h0]; infer_instance
    rw [spectralRadius_of_isEmpty, spectralRadius_of_isEmpty]
  · have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hno : ∀ u v : V, ¬ G.Adj u v := fun u v h ↦ h.ne (Subsingleton.elim u v)
    rw [steinerHypermatrix_eq_zero_of_no_adj hno k, spectralRadius_zero_eq_zero hk]
    exact Hypermatrix.spectralRadius_nonneg _
  · have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hadj : ∃ u v : V, G.Adj u v
    · obtain ⟨u, v, huv⟩ := hadj
      let f : Fin 2 → V := ![u, v]
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
        · rfl
        · exact False.elim (huv.ne hij)
        · exact False.elim (huv.ne hij.symm)
        · rfl
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simpa using h2.symm⟩
      let φ : Fin 2 ≃ V := Equiv.ofBijective f hf_bij
      have hrel : ∀ i j : Fin 2, (pathGraph 2).Adj i j ↔ G.Adj (φ i) (φ j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [φ, f, pathGraph_adj, huv, huv.symm]
      let iso₂ : G ≃g pathGraph 2 := (RelIso.mk φ fun {i j} ↦ (hrel i j).symm).symm
      obtain ⟨isoF⟩ := pathGraph_iso_of_eq h2.symm
      rw [Iso.steinerSpectralRadius_eq (iso₂.trans isoF) k]
    · push Not at hadj
      rw [steinerHypermatrix_eq_zero_of_no_adj hadj k, spectralRadius_zero_eq_zero hk]
      exact Hypermatrix.spectralRadius_nonneg _

end ConjecturesAndWitnesses

end SimpleGraph
