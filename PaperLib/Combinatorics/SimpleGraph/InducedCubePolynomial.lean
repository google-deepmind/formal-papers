module

public import PaperLib.Combinatorics.SimpleGraph.CubePolynomial
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cube Numbers, Disjoint-Union Additivity, and Cube Polynomial Extensions

This module extends `PaperLib.Combinatorics.SimpleGraph.CubePolynomial` (which defines
`SimpleGraph.IsInducedHypercube`, `SimpleGraph.inducedCubeCount`, and
`SimpleGraph.cubePolynomial`) with:

1. **Connectedness and disjoint-union classification for induced hypercubes**:
   `SimpleGraph.IsInducedHypercube.connected` and `SimpleGraph.IsInducedHypercube.sumGraph_iff`,
   showing every induced `m`-cube in `G ⊕g H` lies wholly inside one summand.
2. **Cube coefficient extensions and cube numbers**:
   `SimpleGraph.inducedCubeCount_bot` (`(⊥ : SimpleGraph V).inducedCubeCount m = 0` for `1 ≤ m`),
   `SimpleGraph.inducedCubeCount_sumGraph` (`(G ⊕g H).inducedCubeCount m =
   G.inducedCubeCount m + H.inducedCubeCount m`), and the total cube number
   `SimpleGraph.cubeNumber G := ∑ m ∈ Finset.range (Nat.card V + 1), G.inducedCubeCount m`
   together with `SimpleGraph.cubeNumber_eq_ncard`, `SimpleGraph.Iso.cubeNumber_eq`,
   `SimpleGraph.cubeNumber_sumGraph`, `SimpleGraph.cubeNumber_bot`, and
   `SimpleGraph.cubeNumber_hypercubeGraph`.
3. **Cube polynomial additivity and unit evaluation**:
   `SimpleGraph.cubePolynomial_sumGraph`, `SimpleGraph.eval_one_cubePolynomial`, and
   `SimpleGraph.eval_one_cubePolynomial_nat`.
4. **Concrete and negative witnesses**: explicit calculations and obstructions on `pathGraph 3`
   (`P_3`), `completeGraph (Fin 4)` (`K_4`, having `2^2` vertices without being `Q_2`),
   `hypercubeGraph 1 ⊕g pathGraph 3` (`Q_1 ⊕g P_3`), and `hypercubeGraph 2` (`Q_2`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SimpleGraph.IsInducedHypercube.connected`, `SimpleGraph.IsInducedHypercube.sumGraph_iff`.
* `SimpleGraph.inducedCubeCount_bot`, `SimpleGraph.inducedCubeCount_sumGraph`.
* `SimpleGraph.cubeNumber`, `SimpleGraph.cubeNumber_def`, `SimpleGraph.cubeNumber_eq_ncard`,
  `SimpleGraph.Iso.cubeNumber_eq`, `SimpleGraph.cubeNumber_sumGraph`, `SimpleGraph.cubeNumber_bot`,
  `SimpleGraph.cubeNumber_hypercubeGraph`.
* `SimpleGraph.cubePolynomial_sumGraph`, `SimpleGraph.eval_one_cubePolynomial`,
  `SimpleGraph.eval_one_cubePolynomial_nat`.

## References

* Luka Podrug, *Horadam cubes*, arXiv:2410.03193 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset Function

/-! ### 1. Connectedness and Disjoint-Union Classification of Induced Hypercubes -/

section InducedHypercubeExt

/-- Induced `m`-dimensional hypercube subgraphs are connected. -/
theorem IsInducedHypercube.connected {V : Type*} {G : SimpleGraph V} {m : ℕ} {s : Set V}
    (hs : G.IsInducedHypercube m s) : (G.induce s).Connected := by
  obtain ⟨φ⟩ := hs
  exact (Iso.connected_iff φ).mpr (connected_hypercubeGraph m)

private def isoInduceSumInl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (s₁ : Set V) :
    G.induce s₁ ≃g (G ⊕g H).induce (Sum.inl '' s₁) where
  toFun v := ⟨.inl v.val, v.val, v.property, rfl⟩
  invFun x :=
    ⟨match h : x.val with
      | .inl v => v
      | .inr _ => False.elim (by
          have hx := x.property
          rw [h] at hx
          rcases hx with ⟨_, _, hc⟩
          cases hc),
      by
        rcases x with ⟨v | w, ⟨u, hu, heq⟩⟩
        · cases heq; exact hu
        · cases heq⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨v | w, ⟨u, hu, heq⟩⟩
    · cases heq; rfl
    · cases heq
  map_rel_iff' := by simp

private def isoInduceSumInr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (s₂ : Set W) :
    H.induce s₂ ≃g (G ⊕g H).induce (Sum.inr '' s₂) where
  toFun w := ⟨.inr w.val, w.val, w.property, rfl⟩
  invFun x :=
    ⟨match h : x.val with
      | .inr w => w
      | .inl _ => False.elim (by
          have hx := x.property
          rw [h] at hx
          rcases hx with ⟨_, _, hc⟩
          cases hc),
      by
        rcases x with ⟨v | w, ⟨u, hu, heq⟩⟩
        · cases heq
        · cases heq; exact hu⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨v | w, ⟨u, hu, heq⟩⟩
    · cases heq
    · cases heq; rfl
  map_rel_iff' := by simp

/-- Every induced hypercube vertex set in a disjoint union `G ⊕g H` lies entirely in one of the
two summands. -/
theorem IsInducedHypercube.sumGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} {s : Set (V ⊕ W)} :
    (G ⊕g H).IsInducedHypercube m s ↔
      (∃ s₁ : Set V, s = Sum.inl '' s₁ ∧ G.IsInducedHypercube m s₁) ∨
        (∃ s₂ : Set W, s = Sum.inr '' s₂ ∧ H.IsInducedHypercube m s₂) := by
  constructor
  · intro hs
    have hconn := hs.connected
    obtain ⟨x₀, hx₀⟩ := hs.nonempty
    rcases x₀ with v₀ | w₀
    · left
      have hsub : ∀ x ∈ s, ∃ v : V, x = .inl v := by
        intro x hx
        rcases x with v | w
        · exact ⟨v, rfl⟩
        · exfalso
          have hreach : ((G ⊕g H).induce s).Reachable ⟨.inl v₀, hx₀⟩ ⟨.inr w, hx⟩ :=
            hconn ⟨.inl v₀, hx₀⟩ ⟨.inr w, hx⟩
          exact not_reachable_sum_inl_inr v₀ w (hreach.map (Embedding.induce s).toHom)
      have hs_eq : s = Sum.inl '' (Sum.inl ⁻¹' s) := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · intro hx
          obtain ⟨v, rfl⟩ := hsub x hx
          exact ⟨v, hx, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          exact hv
      refine ⟨Sum.inl ⁻¹' s, hs_eq, ?_⟩
      obtain ⟨φ⟩ := hs
      rw [hs_eq] at φ
      exact ⟨(isoInduceSumInl G H (Sum.inl ⁻¹' s)).trans φ⟩
    · right
      have hsub : ∀ x ∈ s, ∃ w : W, x = .inr w := by
        intro x hx
        rcases x with v | w
        · exfalso
          have hreach : ((G ⊕g H).induce s).Reachable ⟨.inr w₀, hx₀⟩ ⟨.inl v, hx⟩ :=
            hconn ⟨.inr w₀, hx₀⟩ ⟨.inl v, hx⟩
          exact not_reachable_sum_inl_inr v w₀ (hreach.symm.map (Embedding.induce s).toHom)
        · exact ⟨w, rfl⟩
      have hs_eq : s = Sum.inr '' (Sum.inr ⁻¹' s) := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · intro hx
          obtain ⟨w, rfl⟩ := hsub x hx
          exact ⟨w, hx, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact hw
      refine ⟨Sum.inr ⁻¹' s, hs_eq, ?_⟩
      obtain ⟨φ⟩ := hs
      rw [hs_eq] at φ
      exact ⟨(isoInduceSumInr G H (Sum.inr ⁻¹' s)).trans φ⟩
  · rintro (⟨s₁, rfl, ⟨φ⟩⟩ | ⟨s₂, rfl, ⟨φ⟩⟩)
    · exact ⟨(isoInduceSumInl G H s₁).symm.trans φ⟩
    · exact ⟨(isoInduceSumInr G H s₂).symm.trans φ⟩

end InducedHypercubeExt

/-! ### 2. Induced Cube Count Extensions and Cube Numbers -/

section CubeNumberAndCount

/-- The edgeless graph `⊥` has no induced `m`-dimensional hypercubes for `1 ≤ m`. -/
@[simp]
theorem inducedCubeCount_bot {V : Type*} {m : ℕ} (hm : 1 ≤ m) :
    (⊥ : SimpleGraph V).inducedCubeCount m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact inducedCubeCount_bot_succ V k

/-- Induced cube counts are additive under disjoint graph union `G ⊕g H`. -/
theorem inducedCubeCount_sumGraph {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (m : ℕ) :
    (G ⊕g H).inducedCubeCount m = G.inducedCubeCount m + H.inducedCubeCount m := by
  rw [inducedCubeCount_def, inducedCubeCount_def, inducedCubeCount_def]
  let A := {s₁ : Set V // G.IsInducedHypercube m s₁}
  let B := {s₂ : Set W // H.IsInducedHypercube m s₂}
  let C := {s : Set (V ⊕ W) // (G ⊕g H).IsInducedHypercube m s}
  let toSum : A ⊕ B → C
    | .inl ⟨s₁, h₁⟩ => ⟨Sum.inl '' s₁, IsInducedHypercube.sumGraph_iff.mpr (.inl ⟨s₁, rfl, h₁⟩)⟩
    | .inr ⟨s₂, h₂⟩ => ⟨Sum.inr '' s₂, IsInducedHypercube.sumGraph_iff.mpr (.inr ⟨s₂, rfl, h₂⟩)⟩
  have hinj : Function.Injective toSum := by
    rintro (⟨s₁, h₁⟩ | ⟨s₂, h₂⟩) (⟨t₁, ht₁⟩ | ⟨t₂, ht₂⟩) heq <;>
      have hval := congrArg Subtype.val heq <;> dsimp only [toSum] at hval
    · exact congrArg Sum.inl (Subtype.ext (Set.image_injective.mpr Sum.inl_injective hval))
    · obtain ⟨v, hv⟩ := h₁.nonempty
      have hmem : (Sum.inl v : V ⊕ W) ∈ Sum.inr '' t₂ := hval ▸ ⟨v, hv, rfl⟩
      rcases hmem with ⟨w, _, hc⟩
      cases hc
    · obtain ⟨w, hw⟩ := h₂.nonempty
      have hmem : (Sum.inr w : V ⊕ W) ∈ Sum.inl '' t₁ := hval ▸ ⟨w, hw, rfl⟩
      rcases hmem with ⟨v, _, hc⟩
      cases hc
    · exact congrArg Sum.inr (Subtype.ext (Set.image_injective.mpr Sum.inr_injective hval))
  have hsurj : Function.Surjective toSum := by
    rintro ⟨s, hs⟩
    rcases IsInducedHypercube.sumGraph_iff.mp hs with ⟨s₁, rfl, h₁⟩ | ⟨s₂, rfl, h₂⟩
    · exact ⟨.inl ⟨s₁, h₁⟩, rfl⟩
    · exact ⟨.inr ⟨s₂, h₂⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective toSum ⟨hinj, hsurj⟩)).symm.trans Nat.card_sum

/-- The cube number `c(G)` of `G`, defined as the total count of induced hypercube subgraphs
of dimensions `0 ≤ m ≤ Nat.card V`. -/
@[expose] noncomputable def cubeNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  ∑ m ∈ Finset.range (Nat.card V + 1), G.inducedCubeCount m

/-- Definitional expansion of `SimpleGraph.cubeNumber`. -/
theorem cubeNumber_def {V : Type*} (G : SimpleGraph V) :
    G.cubeNumber = ∑ m ∈ Finset.range (Nat.card V + 1), G.inducedCubeCount m := rfl

private lemma inducedCubeCount_eq_zero_of_natCard_lt_self {V : Type*} [Finite V]
    (G : SimpleGraph V) {m : ℕ} (hm : Nat.card V < m) : G.inducedCubeCount m = 0 :=
  G.inducedCubeCount_eq_zero_of_natCard_lt (lt_trans hm m.lt_two_pow_self)

private lemma sum_inducedCubeCount_eq_cubeNumber {V : Type*} [Finite V] (G : SimpleGraph V)
    {n : ℕ} (hn : Nat.card V < n) : ∑ m ∈ Finset.range n, G.inducedCubeCount m = G.cubeNumber := by
  rw [cubeNumber_def]
  have hsub : Finset.range (Nat.card V + 1) ⊆ Finset.range n := Finset.range_mono hn
  refine (Finset.sum_subset hsub fun m _ hm_not ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hm_not
  exact inducedCubeCount_eq_zero_of_natCard_lt_self G
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm_not)

/-- For a finite graph, `G.cubeNumber` equals the total number of induced hypercube vertex sets
in `G` across all dimensions `m`. -/
theorem cubeNumber_eq_ncard {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cubeNumber = Set.ncard {s : Set V | ∃ m : ℕ, G.IsInducedHypercube m s} := by
  let f : ℕ → Set (Set V) := fun m ↦ {s : Set V | G.IsInducedHypercube m s}
  have hunion :
      {s : Set V | ∃ m : ℕ, G.IsInducedHypercube m s} =
        ⋃ m ∈ (Finset.range (Nat.card V + 1) : Set ℕ), f m := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, exists_prop, f]
    constructor
    · rintro ⟨m, hs⟩
      have hcard : 2 ^ m ≤ Nat.card V := hs.ncard_eq ▸ Set.ncard_le_card s
      have hm : m < Nat.card V + 1 := Nat.lt_succ_of_le ((Nat.lt_two_pow_self.trans_le hcard).le)
      exact ⟨m, hm, hs⟩
    · rintro ⟨m, _, hs⟩
      exact ⟨m, hs⟩
  have hdisj : (Finset.range (Nat.card V + 1) : Set ℕ).PairwiseDisjoint f := by
    intro m₁ _ m₂ _ hne
    change Disjoint (f m₁) (f m₂)
    rw [Set.disjoint_left]
    intro s h₁ h₂
    have hpow : 2 ^ m₁ = 2 ^ m₂ := h₁.ncard_eq.symm.trans h₂.ncard_eq
    exact hne (Nat.pow_right_injective (by decide : 1 < 2) hpow)
  have hfin : ∀ m ∈ (Finset.range (Nat.card V + 1) : Set ℕ), (f m).Finite :=
    fun _ _ ↦ Set.toFinite _
  rw [hunion, Set.Finite.ncard_biUnion (Finset.finite_toSet _) hfin hdisj,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), cubeNumber_def]
  refine Finset.sum_congr (by ext m; simp) fun m _ ↦ ?_
  rw [inducedCubeCount_def]
  rfl

/-- Graph isomorphisms preserve cube numbers. -/
theorem Iso.cubeNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cubeNumber = H.cubeNumber := by
  rw [cubeNumber_def, cubeNumber_def, Nat.card_congr e.toEquiv]
  exact Finset.sum_congr rfl fun m _ ↦ e.inducedCubeCount_eq m

/-- Cube numbers are additive under disjoint graph union `G ⊕g H`. -/
theorem cubeNumber_sumGraph {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : (G ⊕g H).cubeNumber = G.cubeNumber + H.cubeNumber := by
  rw [cubeNumber_def, Nat.card_sum]
  simp_rw [inducedCubeCount_sumGraph]
  rw [Finset.sum_add_distrib, sum_inducedCubeCount_eq_cubeNumber G (by omega),
    sum_inducedCubeCount_eq_cubeNumber H (by omega)]

/-- The cube number of the edgeless graph `⊥` equals `Nat.card V`. -/
@[simp]
theorem cubeNumber_bot {V : Type*} : (⊥ : SimpleGraph V).cubeNumber = Nat.card V := by
  rw [cubeNumber_def, Finset.sum_eq_single 0]
  · exact inducedCubeCount_bot_zero V
  · intro m _ hm0
    exact inducedCubeCount_bot (Nat.pos_of_ne_zero hm0)
  · intro h0
    simp at h0

end CubeNumberAndCount

/-! ### 3. Cube Polynomial Extensions -/

section CubePolynomialExt

/-- Evaluating `G.cubePolynomial R` at `1` equals `(G.cubeNumber : R)`. -/
@[simp]
theorem eval_one_cubePolynomial (R : Type*) [Semiring R] {V : Type*} (G : SimpleGraph V) :
    (G.cubePolynomial R).eval 1 = (G.cubeNumber : R) := by
  rw [cubePolynomial_def, Polynomial.eval_finsetSum, cubeNumber_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Evaluating `G.cubePolynomial ℕ` at `1` equals `G.cubeNumber`. -/
theorem eval_one_cubePolynomial_nat {V : Type*} (G : SimpleGraph V) :
    (G.cubePolynomial ℕ).eval 1 = G.cubeNumber := by
  simp

/-- Cube polynomials are additive under disjoint graph union `G ⊕g H`. -/
theorem cubePolynomial_sumGraph (R : Type*) [Semiring R] {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).cubePolynomial R = G.cubePolynomial R + H.cubePolynomial R := by
  ext m
  rw [Polynomial.coeff_add, coeff_cubePolynomial, coeff_cubePolynomial, coeff_cubePolynomial,
    inducedCubeCount_sumGraph, Nat.cast_add]

/-- The cube number of the `n`-dimensional hypercube graph $Q_n$ equals `3 ^ n`. -/
@[simp]
theorem cubeNumber_hypercubeGraph (n : ℕ) : (hypercubeGraph n).cubeNumber = 3 ^ n := by
  rw [← eval_one_cubePolynomial_nat, cubePolynomial_hypercubeGraph, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]

end CubePolynomialExt

/-! ### 4. Concrete and Negative Witnesses -/

section Witnesses

/-- On $Q_2$, the cube number is `9`. -/
theorem cubeNumber_hypercubeGraph_two : (hypercubeGraph 2).cubeNumber = 9 := by
  rw [cubeNumber_hypercubeGraph]
  decide

/-- Explicit cube polynomial of the 3-vertex path `P_3` over any semiring `R`:
`C(P_3, X) = 3 + 2 X`. -/
theorem cubePolynomial_pathGraph_three (R : Type*) [Semiring R] :
    (pathGraph 3).cubePolynomial R = Polynomial.C 3 + Polynomial.C 2 * Polynomial.X := by
  ext m
  rcases m with _ | _ | m
  · simp
  · rw [coeff_cubePolynomial, inducedCubeCount_one_eq_card_edgeFinset]
    have hcard : #(pathGraph 3).edgeFinset = 2 := by decide
    rw [hcard]; simp
  · have hlt : Nat.card (Fin 3) < 2 ^ (m + 2) := by
      rw [Nat.card_fin]
      exact lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [coeff_cubePolynomial, (pathGraph 3).inducedCubeCount_eq_zero_of_natCard_lt hlt]
    simp

/-- **Structural negative witness**: even though `K_4` has `2^2 = 4` vertices, `K_4` is not
isomorphic to `Q_2` because `Q_2` has non-adjacent antipodal vertices. -/
theorem not_isInducedHypercube_completeGraph_four :
    ¬ (completeGraph (Fin 4)).IsInducedHypercube 2 Set.univ := by
  rintro ⟨φ⟩
  let x0 : Fin 2 → Bool := fun _ ↦ false
  let x1 : Fin 2 → Bool := fun _ ↦ true
  have hne : x0 ≠ x1 := fun h ↦ by simpa [x0, x1] using congrFun h 0
  have hadj_top : ((completeGraph (Fin 4)).induce Set.univ).Adj (φ.symm x0) (φ.symm x1) :=
    fun h ↦ hne (φ.symm.injective (Subtype.ext h))
  have hadj_q2 : (hypercubeGraph 2).Adj x0 x1 := φ.symm.map_adj_iff.mp hadj_top
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one] at hadj_q2
  revert hadj_q2
  decide

/-- **Negative witness**: `c_2(K_4) = 0`. -/
theorem inducedCubeCount_completeGraph_four_two : (completeGraph (Fin 4)).inducedCubeCount 2 =
    0 := by
  rw [inducedCubeCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨s, hs⟩ ↦ ?_⟩
  have hcard : s.ncard = 4 := by simpa using hs.ncard_eq
  have huniv : s = Set.univ := (Set.eq_univ_iff_ncard s).mpr (by simpa using hcard)
  exact not_isInducedHypercube_completeGraph_four (huniv ▸ hs)

/-- **Positive witness**: `{0, 1}` is an induced `1`-cube in `pathGraph 3`. -/
theorem isInducedHypercube_pathGraph_three_zero_one :
    (pathGraph 3).IsInducedHypercube 1 ({0, 1} : Set (Fin 3)) :=
  isInducedHypercube_one_iff.mpr ⟨0, 1, by simp [pathGraph_adj], rfl⟩

/-- **Disjoint-union witness**: `C(Q_1 ⊕g P_3, X) = 5 + 3 X` and `c(Q_1 ⊕g P_3) = 8`. -/
theorem cubePolynomial_hypercubeOne_sum_pathThree :
    (hypercubeGraph 1 ⊕g pathGraph 3).cubePolynomial ℕ = 3 * Polynomial.X + 5 ∧
      (hypercubeGraph 1 ⊕g pathGraph 3).cubeNumber = 8 := by
  rw [cubePolynomial_sumGraph, cubePolynomial_hypercubeGraph, cubePolynomial_pathGraph_three]
  refine ⟨by simp; ring, ?_⟩
  rw [← eval_one_cubePolynomial_nat, cubePolynomial_sumGraph, cubePolynomial_hypercubeGraph,
    cubePolynomial_pathGraph_three]
  simp

end Witnesses

end SimpleGraph
