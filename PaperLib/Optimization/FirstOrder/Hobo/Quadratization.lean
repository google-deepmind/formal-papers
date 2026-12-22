module

public import PaperLib.Optimization.FirstOrder.Hobo.Basic
public import PaperLib.Optimization.Qubo.Posiform

import Mathlib.SetTheory.Cardinal.Order

/-!
# QUBO Expressibility Obstructions and Rosenberg Single-Ancilla Quadratization

Algebraic characterization of ancilla-free QUBO expressibility for pseudo-Boolean multilinear
polynomials over commutative rings, higher-order expressibility obstructions, third-order
inexpressibility via the alternating three-cube functional, and Rosenberg's single-ancilla
quadratic penalty reduction for cubic monomials over `ℝ`.

## Main declarations

- **QUBO embedding** (`Optimization.Hobo`): `quboPoly`, `quboPoly_eq_quboObj`,
  `quboToPseudoBoolean`, `isOrderBounded_two_quboToPseudoBoolean`,
  `pseudoBooleanDeg_quboToPseudoBoolean_le_two`, `evalPseudoBoolean_quboToPseudoBoolean`,
  `evalPseudoBoolean_quboToPseudoBoolean_real`.
- **Expressibility & obstructions**: `quadIndexExtend`, `isOrderBounded_two_quadIndexExtend`,
  `evalPseudoBoolean_quadIndexExtend`, `exists_quboPoly_eq_evalPseudoBoolean_of_isOrderBounded`,
  `quboObj_quadToMatrix_eq_evalPseudoBoolean`, `isOrderBounded_two_iff_exists_quadIndexExtend`,
  `isOrderBounded_two_iff_exists_quboPoly`, `isOrderBounded_two_iff_exists_quboObj`,
  `isOrderBounded_two_iff_exists_evalQuadForm`, `not_exists_quboPoly_eq_on_binary`,
  `not_exists_quboObj_eq_on_binary`, `not_exists_evalQuadForm_eq_on_binary`.
- **Third-order obstruction**: `thirdOrderFin3Coeffs`, `altThreeCube`, `altThreeCube_quboPoly`,
  `evalPseudoBoolean_thirdOrderFin3Coeffs`, `pseudoBooleanDeg_thirdOrderFin3Coeffs`,
  `not_exists_quboPoly_eq_thirdOrderFin3`, `not_exists_quboObj_eq_thirdOrderFin3`.
- **Rosenberg quadratization**: `rosenbergPenalty`, `rosenbergPenalty_mem_zero_one_three`,
  `rosenbergPenalty_eq_zero_iff`, `one_le_rosenbergPenalty_of_ne`, `cubicQuboPlusMonomialObj`,
  `IsCubicMonomialMinSol`, `rosenbergLift`, `rosenbergQuboMatrix`, `rosenbergQuboLinear`,
  `quboObj_rosenbergQuboMatrix`, `cubicQuboPlusMonomialObj_add_sub_le_quboObj_rosenbergLift`,
  `isQUBOMinSol_rosenberg_iff`, `exists_min_eq_rosenberg`, `sInf_quboObj_rosenberg_eq`.
- **Benchmark & sharpness**: `rosenbergBenchMatrix`, `rosenbergBenchLinear`, `rosenbergSharpLinear`,
  `isQUBOMinSol_rosenbergBench_iff`, `isCubicMonomialMinSol_rosenbergSharp_iff`,
  `isQUBOMinSol_rosenbergSharp_boundary`, `quboObj_rosenbergSharp_spurious_neg`.

## References

* Richard Tanburn, Emile Okada, Nikesh S. Dattani, *Reducing multi-qubit interactions in
  adiabatic quantum computation. Part 1: The "deduc-reduc" method and its application to quantum
  factorization of numbers*, arXiv:1508.04816 (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Optimization.Hobo

open Optimization.Qubo PaperLib.UnitCommitment

/-! ### QUBO polynomials and pseudo-Boolean embedding -/

section QuboEmbedding

variable {V R : Type*}

/-- Algebraic QUBO polynomial `(∑ u, ∑ v, A u v * x u * x v) + (∑ v, b v * x v) + c₀` on `V → R`. -/
def quboPoly [Fintype V] [CommRing R] (A : Matrix V V R) (b : V → R) (c₀ : R) (x : V → R) : R :=
  (∑ u, ∑ v, A u v * x u * x v) + (∑ v, b v * x v) + c₀

lemma quboPoly_def [Fintype V] [CommRing R] (A : Matrix V V R) (b : V → R) (c₀ : R) (x : V → R) :
    quboPoly A b c₀ x = (∑ u, ∑ v, A u v * x u * x v) + (∑ v, b v * x v) + c₀ := rfl

@[simp, grind =] lemma quboPoly_apply [Fintype V] [CommRing R] (A : Matrix V V R) (b : V → R)
    (c₀ : R) (x : V → R) :
    quboPoly A b c₀ x = (∑ u, ∑ v, A u v * x u * x v) + (∑ v, b v * x v) + c₀ := rfl

/-- Evaluating `quboPoly A b c₀` at `0` recovers its constant offset `c₀`. -/
theorem quboPoly_zero [Fintype V] [CommRing R] (A : Matrix V V R) (b : V → R) (c₀ : R) :
    quboPoly A b c₀ 0 = c₀ := by simp

/-- Over `ℝ`, `quboPoly` agrees identically with `Optimization.Qubo.quboObj`. -/
theorem quboPoly_eq_quboObj [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (x : V → ℝ) :
    quboPoly A b c₀ x = quboObj A b c₀ x := (quboObj_eq_sum A b c₀ x).symm

/-- Canonical pseudo-Boolean coefficient family of `(A, b, c₀)`: `∅ ↦ c₀`, `{v} ↦ b v + A v v`,
`{u, v}` (`u ≠ v`) `↦ A u v + A v u`, and `S ↦ 0` when `2 < S.card`. -/
noncomputable def quboToPseudoBoolean [CommRing R] (A : Matrix V V R) (b : V → R) (c₀ : R)
    (S : Finset V) : R := by
  classical
  exact if S.card = 0 then c₀ else if S.card = 1 then ∑ v ∈ S, (b v + A v v)
    else if S.card = 2 then ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2), A p.1 p.2 else 0

lemma quboToPseudoBoolean_def [DecidableEq V] [CommRing R] (A : Matrix V V R) (b : V → R) (c₀ : R)
    (S : Finset V) : quboToPseudoBoolean A b c₀ S =
      if S.card = 0 then c₀ else if S.card = 1 then ∑ v ∈ S, (b v + A v v)
      else if S.card = 2 then ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2), A p.1 p.2 else 0 := by
  unfold quboToPseudoBoolean; congr!

@[simp, grind =] lemma quboToPseudoBoolean_empty [CommRing R] (A : Matrix V V R) (b : V → R)
    (c₀ : R) : quboToPseudoBoolean A b c₀ ∅ = c₀ := by classical rw [quboToPseudoBoolean_def]; simp

@[simp, grind =] lemma quboToPseudoBoolean_singleton [CommRing R] (A : Matrix V V R) (b : V → R)
    (c₀ : R) (v : V) : quboToPseudoBoolean A b c₀ {v} = b v + A v v := by
  classical rw [quboToPseudoBoolean_def]; simp

private lemma mem_pair_ne_iff [DecidableEq V] {u v a d : V} (huv : u ≠ v) :
    (a ≠ d ∧ ({a, d} : Finset V) = {u, v}) ↔ (a = u ∧ d = v) ∨ (a = v ∧ d = u) := by
  refine ⟨fun ⟨had, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have ha : a ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self a {d}
    have hd : d ∈ ({u, v} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hd
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first | exact absurd rfl had | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv, rfl⟩
    · exact ⟨huv.symm, Finset.pair_comm _ _⟩

@[simp, grind =] lemma quboToPseudoBoolean_pair [DecidableEq V] [CommRing R] (A : Matrix V V R)
    (b : V → R) (c₀ : R) {u v : V} (huv : u ≠ v) :
    quboToPseudoBoolean A b c₀ {u, v} = A u v + A v u := by
  rw [quboToPseudoBoolean_def]
  have hfilt : (({u, v} ×ˢ {u, v} : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)) =
      {(u, v), (v, u)} := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨⟨hx, hy⟩, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, huv⟩
      · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, huv.symm⟩
  simp only [Finset.card_pair huv, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, hfilt]
  rw [Finset.sum_pair (fun h ↦ huv (congrArg Prod.fst h))]

@[simp] lemma quboToPseudoBoolean_of_two_lt_card [CommRing R] (A : Matrix V V R) (b : V → R)
    (c₀ : R) {S : Finset V} (hS : 2 < S.card) : quboToPseudoBoolean A b c₀ S = 0 := by
  classical rw [quboToPseudoBoolean_def]
  simp [show S.card ≠ 0 by omega, show S.card ≠ 1 by omega, show S.card ≠ 2 by omega]

/-- `quboToPseudoBoolean A b c₀` has no nonzero coefficients above cardinality `2`. -/
theorem isOrderBounded_two_quboToPseudoBoolean [CommRing R] (A : Matrix V V R) (b : V → R)
    (c₀ : R) : IsOrderBounded 2 (quboToPseudoBoolean A b c₀) :=
  (isOrderBounded_iff _ _).mpr fun _ hS ↦ quboToPseudoBoolean_of_two_lt_card A b c₀ hS

/-- The multilinear degree of `quboToPseudoBoolean A b c₀` is at most `2`. -/
theorem pseudoBooleanDeg_quboToPseudoBoolean_le_two [Fintype V] [CommRing R] (A : Matrix V V R)
    (b : V → R) (c₀ : R) : pseudoBooleanDeg (quboToPseudoBoolean A b c₀) ≤ 2 :=
  pseudoBooleanDeg_le_iff.mpr (isOrderBounded_two_quboToPseudoBoolean A b c₀)

private lemma sum_univ_finset_split_le_two [Fintype V] {M : Type*} [AddCommMonoid M]
    (g : Finset V → M) (hg : ∀ S : Finset V, 2 < S.card → g S = 0) :
    ∑ S : Finset V, g S =
      g ∅ + (∑ v : V, g {v}) + ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = 2), g S := by
  classical
  let s0 := Finset.univ.filter (fun S : Finset V ↦ S.card = 0)
  let s1 := Finset.univ.filter (fun S : Finset V ↦ S.card = 1)
  let s2 := Finset.univ.filter (fun S : Finset V ↦ S.card = 2)
  let s3 := Finset.univ.filter (fun S : Finset V ↦ 2 < S.card)
  have huniv : (Finset.univ : Finset (Finset V)) = (s0 ∪ s1) ∪ (s2 ∪ s3) := by
    ext S; simp only [s0, s1, s2, s3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; omega
  have hd01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hd23 : Disjoint s2 s3 := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hd0123 : Disjoint (s0 ∪ s1) (s2 ∪ s3) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
       Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩,
     Finset.disjoint_union_right.mpr ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
       Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩⟩
  have hs0 : ∑ S ∈ s0, g S = g ∅ := by rw [show s0 = {∅} by ext S; simp [s0], Finset.sum_singleton]
  have hs1 : ∑ S ∈ s1, g S = ∑ v : V, g {v} := by
    refine (Finset.sum_bij (fun (v : V) _ ↦ ({v} : Finset V)) (fun _ _ ↦ by simp [s1])
      (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
    exact ⟨v, Finset.mem_univ v, rfl⟩
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hd0123, Finset.sum_union hd01, Finset.sum_union hd23, hs0, hs1,
    Finset.sum_eq_zero fun S hS ↦ hg S (Finset.mem_filter.mp hS).2, add_zero]

/-- **QUBO Pseudo-Boolean Embedding**: on `{0, 1}^V`, `evalPseudoBoolean (quboToPseudoBoolean ...)`
agrees with `quboPoly A b c₀`. -/
theorem evalPseudoBoolean_quboToPseudoBoolean [Fintype V] [CommRing R] (A : Matrix V V R)
    (b : V → R) (c₀ : R) {x : V → R} (hx : IsBinaryVec x) :
    evalPseudoBoolean (quboToPseudoBoolean A b c₀) x = quboPoly A b c₀ x := by
  classical
  rw [evalPseudoBoolean_def, sum_univ_finset_split_le_two _ (fun S hS ↦ by
    rw [quboToPseudoBoolean_of_two_lt_card A b c₀ hS, zero_mul])]
  have h1 : (∑ v : V, quboToPseudoBoolean A b c₀ {v} * ∏ w ∈ ({v} : Finset V), x w) =
      (∑ v : V, b v * x v) + ∑ v : V, A v v * x v * x v := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [quboToPseudoBoolean_singleton, Finset.prod_singleton, add_mul, mul_assoc (A v v),
      show x v * x v = x v by simpa [sq] using hx.sq_eq v]
  have h2 : (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = 2),
        quboToPseudoBoolean A b c₀ S * ∏ w ∈ S, x w) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
        A p.1 p.2 * x p.1 * x p.2 := by
    have hrew : (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = 2),
          quboToPseudoBoolean A b c₀ S * ∏ w ∈ S, x w) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = 2),
          ∑ p ∈ ((Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)).filter
            (fun p ↦ ({p.1, p.2} : Finset V) = S), A p.1 p.2 * x p.1 * x p.2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
      rw [quboToPseudoBoolean_pair A b c₀ huv, Finset.prod_pair huv,
        show (((Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)).filter
          (fun p ↦ ({p.1, p.2} : Finset V) = {u, v})) = {(u, v), (v, u)} by
          ext ⟨a, d⟩; simp [Finset.mem_filter, mem_pair_ne_iff huv],
        Finset.sum_pair (fun h ↦ huv (congrArg Prod.fst h))]; ring
    rw [hrew]; exact Finset.sum_fiberwise_of_maps_to (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Finset.card_pair hp) _
  have hdiag : (∑ v : V, A v v * x v * x v) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 = p.2),
        A p.1 p.2 * x p.1 * x p.2 := by
    refine Finset.sum_bij (fun (v : V) _ ↦ (v, v)) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h) (fun ⟨u, v⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
    have huv : u = v := (Finset.mem_filter.mp hp).2; subst huv; exact ⟨u, Finset.mem_univ u, rfl⟩
  have hquad : (∑ v : V, A v v * x v * x v) +
      (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
        A p.1 p.2 * x p.1 * x p.2) = ∑ u : V, ∑ v : V, A u v * x u * x v := by
    rw [hdiag, Finset.sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
  rw [show quboToPseudoBoolean A b c₀ ∅ * (∏ v ∈ (∅ : Finset V), x v) = c₀ by simp,
    h1, h2, quboPoly_def]; linear_combination hquad

/-- Over `ℝ`, `evalPseudoBoolean (quboToPseudoBoolean ...)` agrees with `quboObj` on `{0, 1}^V`. -/
theorem evalPseudoBoolean_quboToPseudoBoolean_real [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) {x : V → ℝ} (hx : IsBinaryVec x) :
    evalPseudoBoolean (quboToPseudoBoolean A b c₀) x = quboObj A b c₀ x :=
  (evalPseudoBoolean_quboToPseudoBoolean A b c₀ hx).trans (quboPoly_eq_quboObj A b c₀ x)

end QuboEmbedding

/-! ### Ancilla-free QUBO expressibility and higher-order obstruction -/

section QuadraticExpressibility

variable {V R : Type*}

/-- Zero-extends `q : QuadIndex V → R` to `Finset V → R` by `0` above cardinality `2`. -/
def quadIndexExtend [Zero R] (q : QuadIndex V → R) (S : Finset V) : R :=
  if h : S.card ≤ 2 then q ⟨S, h⟩ else 0

lemma quadIndexExtend_def [Zero R] (q : QuadIndex V → R) (S : Finset V) :
    quadIndexExtend q S = if h : S.card ≤ 2 then q ⟨S, h⟩ else 0 := rfl

@[simp, grind =] lemma quadIndexExtend_of_card_le_two [Zero R] (q : QuadIndex V → R)
    {S : Finset V} (hS : S.card ≤ 2) : quadIndexExtend q S = q ⟨S, hS⟩ := by
  simp [quadIndexExtend_def, hS]

@[simp, grind =] lemma quadIndexExtend_of_two_lt_card [Zero R] (q : QuadIndex V → R)
    {S : Finset V} (hS : 2 < S.card) : quadIndexExtend q S = 0 := by
  simp [quadIndexExtend_def, not_le_of_gt hS]

/-- Every zero-extended quadratic form `quadIndexExtend q` is order-bounded by `2`. -/
theorem isOrderBounded_two_quadIndexExtend [Zero R] (q : QuadIndex V → R) :
    IsOrderBounded 2 (quadIndexExtend q) :=
  (isOrderBounded_iff _ _).mpr fun _ hS ↦ quadIndexExtend_of_two_lt_card q hS

/-- Every zero-extended quadratic form `quadIndexExtend q` has multilinear degree at most `2`. -/
theorem pseudoBooleanDeg_quadIndexExtend_le_two [Fintype V] [Zero R] (q : QuadIndex V → R) :
    pseudoBooleanDeg (quadIndexExtend q) ≤ 2 :=
  pseudoBooleanDeg_le_iff.mpr (isOrderBounded_two_quadIndexExtend q)

/-- Restricting an order-`2`-bounded `c` to `QuadIndex V` and zero-extending recovers `c`. -/
theorem quadIndexExtend_restrict_eq_of_isOrderBounded [Zero R] {c : Finset V → R}
    (hc : IsOrderBounded 2 c) : quadIndexExtend (fun S : QuadIndex V ↦ c S.val) = c := by
  ext S; by_cases hS : S.card ≤ 2
  · simp [hS]
  · rw [quadIndexExtend_of_two_lt_card _ (not_le.mp hS),
      (isOrderBounded_iff _ _).mp hc S (not_le.mp hS)]

/-- Over `ℝ`, `evalPseudoBoolean (quadIndexExtend q)` equals `evalQuadForm q` on `V → ℝ`. -/
theorem evalPseudoBoolean_quadIndexExtend [Fintype V] (q : QuadIndex V → ℝ) (x : V → ℝ) :
    evalPseudoBoolean (quadIndexExtend q) x = evalQuadForm q x := by
  classical
  rw [evalPseudoBoolean_def, evalQuadForm_def]
  have hsplit : (∑ S : Finset V, quadIndexExtend q S * ∏ v ∈ S, x v) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card ≤ 2),
        quadIndexExtend q S * ∏ v ∈ S, x v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.card ≤ 2
    · simp [hS]
    · simp [quadIndexExtend_of_two_lt_card q (not_le.mp hS), hS]
  rw [hsplit]
  exact Finset.sum_bij (fun S hS ↦ (⟨S, (Finset.mem_filter.mp hS).2⟩ : QuadIndex V))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun T _ ↦ ⟨T.val, Finset.mem_filter.mpr ⟨Finset.mem_univ T.val, T.property⟩, Subtype.ext rfl⟩)
    (fun S hS ↦ by rw [quadIndexExtend_of_card_le_two q (Finset.mem_filter.mp hS).2])

/-- **Identical `R^V` QUBO Realization**: whenever `IsOrderBounded 2 c` holds over `R`, there exist
`(A, b, c₀)` with `quboPoly A b c₀ x = evalPseudoBoolean c x` for all `x : V → R`. -/
theorem exists_quboPoly_eq_evalPseudoBoolean_of_isOrderBounded [Fintype V] [CommRing R]
    {c : Finset V → R} (hc : IsOrderBounded 2 c) : ∃ (A : Matrix V V R) (b : V → R) (c₀ : R),
      ∀ x : V → R, quboPoly A b c₀ x = evalPseudoBoolean c x := by
  classical
  let A : Matrix V V R := Matrix.of fun u v ↦ if WellOrderingRel u v then c {u, v} else 0
  refine ⟨A, fun v ↦ c {v}, c ∅, fun x ↦ ?_⟩
  rw [evalPseudoBoolean_def, sum_univ_finset_split_le_two _ (fun S hS ↦ by
    rw [(isOrderBounded_iff _ _).mp hc S hS, zero_mul])]
  have h1 : (∑ v : V, c {v} * ∏ w ∈ ({v} : Finset V), x w) = ∑ v : V, c {v} * x v :=
    Finset.sum_congr rfl fun v _ ↦ by rw [Finset.prod_singleton]
  have h2 : (∑ u : V, ∑ v : V, A u v * x u * x v) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = 2), c S * ∏ w ∈ S, x w := by
    have hprod : (∑ u : V, ∑ v : V, A u v * x u * x v) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ WellOrderingRel p.1 p.2),
          c {p.1, p.2} * (x p.1 * x p.2) := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
      by_cases huv : WellOrderingRel u v <;> simp [A, huv, mul_assoc]
    rw [hprod]; refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset V)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp; have huv : WellOrderingRel u v := (Finset.mem_filter.mp hp).2
      have hne : u ≠ v := fun h ↦ by subst h; exact Std.Irrefl.irrefl u huv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne⟩
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      have hw₁ : WellOrderingRel u₁ v₁ := (Finset.mem_filter.mp hp₁).2
      have hw₂ : WellOrderingRel u₂ v₂ := (Finset.mem_filter.mp hp₂).2
      have hne₁ : u₁ ≠ v₁ := fun h ↦ by subst h; exact Std.Irrefl.irrefl u₁ hw₁
      have hne₂ : u₂ ≠ v₂ := fun h ↦ by subst h; exact Std.Irrefl.irrefl u₂ hw₂
      rcases (mem_pair_ne_iff hne₂).mp ⟨hne₁, heq⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hw₂ (Std.Asymm.asymm _ _ hw₁)
    · intro S hS
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
      rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact absurd rfl huv
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm v u⟩
    · intro ⟨u, v⟩ hp; have huv : WellOrderingRel u v := (Finset.mem_filter.mp hp).2
      have hne : u ≠ v := fun h ↦ by subst h; exact Std.Irrefl.irrefl u huv
      rw [Finset.prod_pair hne]
  rw [quboPoly_def, show c ∅ * (∏ v ∈ (∅ : Finset V), x v) = c ∅ by simp, h1, h2]; ring

/-- **Ancilla-Free Quadratic Expressibility**: `IsOrderBounded 2 c` iff `c` agrees with some `q`. -/
theorem isOrderBounded_two_iff_exists_quadIndexExtend [Fintype V] [CommRing R] {c : Finset V → R} :
    IsOrderBounded 2 c ↔ ∃ q : QuadIndex V → R, ∀ x : V → R, IsBinaryVec x →
      evalPseudoBoolean c x = evalPseudoBoolean (quadIndexExtend q) x := by
  refine ⟨fun hc ↦ ⟨fun S ↦ c S.val, fun x _ ↦ by
    rw [quadIndexExtend_restrict_eq_of_isOrderBounded hc]⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [(evalPseudoBoolean_eq_on_binary_iff c _).mp hq]; exact isOrderBounded_two_quadIndexExtend q

/-- **Ancilla-Free QUBO Expressibility**: `IsOrderBounded 2 c` iff `c` admits a QUBO form. -/
theorem isOrderBounded_two_iff_exists_quboPoly [Fintype V] [CommRing R] {c : Finset V → R} :
    IsOrderBounded 2 c ↔ ∃ (A : Matrix V V R) (b : V → R) (c₀ : R),
      ∀ x : V → R, IsBinaryVec x → evalPseudoBoolean c x = quboPoly A b c₀ x := by
  refine ⟨fun hc ↦ ?_, fun ⟨A, b, c₀, hA⟩ ↦ ?_⟩
  · obtain ⟨A, b, c₀, hall⟩ := exists_quboPoly_eq_evalPseudoBoolean_of_isOrderBounded hc
    exact ⟨A, b, c₀, fun x _ ↦ (hall x).symm⟩
  · rw [isOrderBounded_two_iff_exists_quadIndexExtend]
    refine ⟨fun S ↦ quboToPseudoBoolean A b c₀ S.val, fun x hx ↦ ?_⟩
    rw [quadIndexExtend_restrict_eq_of_isOrderBounded
      (isOrderBounded_two_quboToPseudoBoolean A b c₀),
      evalPseudoBoolean_quboToPseudoBoolean A b c₀ hx, hA x hx]

/-- Quadratic multilinear and QUBO representability on `{0, 1}^V` are equivalent. -/
theorem exists_quadIndexExtend_iff_exists_quboPoly [Fintype V] [CommRing R] {c : Finset V → R} :
    (∃ q : QuadIndex V → R, ∀ x : V → R, IsBinaryVec x →
        evalPseudoBoolean c x = evalPseudoBoolean (quadIndexExtend q) x) ↔
      (∃ (A : Matrix V V R) (b : V → R) (c₀ : R), ∀ x : V → R, IsBinaryVec x →
        evalPseudoBoolean c x = quboPoly A b c₀ x) :=
  isOrderBounded_two_iff_exists_quadIndexExtend.symm.trans isOrderBounded_two_iff_exists_quboPoly

/-- `pseudoBooleanDeg c ≤ 2` holds iff `evalPseudoBoolean c` admits a QUBO form on `{0, 1}^V`. -/
theorem pseudoBooleanDeg_le_two_iff_exists_quboPoly [Fintype V] [CommRing R] {c : Finset V → R} :
    pseudoBooleanDeg c ≤ 2 ↔ ∃ (A : Matrix V V R) (b : V → R) (c₀ : R),
      ∀ x : V → R, IsBinaryVec x → evalPseudoBoolean c x = quboPoly A b c₀ x :=
  pseudoBooleanDeg_le_iff.trans isOrderBounded_two_iff_exists_quboPoly

/-- **Higher-Order QUBO Obstruction**: if `c S ≠ 0` and `2 < S.card`, no QUBO agrees. -/
theorem not_exists_quboPoly_eq_on_binary [Fintype V] [CommRing R] {c : Finset V → R}
    (h : ∃ S : Finset V, 2 < S.card ∧ c S ≠ 0) : ¬ ∃ (A : Matrix V V R) (b : V → R) (c₀ : R),
      ∀ x : V → R, IsBinaryVec x → evalPseudoBoolean c x = quboPoly A b c₀ x := by
  rw [← isOrderBounded_two_iff_exists_quboPoly, isOrderBounded_iff]
  rintro hb; obtain ⟨S, hcard, hne⟩ := h; exact hne (hb S hcard)

/-- **Degree-Based QUBO Obstruction**: if `2 < pseudoBooleanDeg c`, no QUBO agrees on `{0, 1}^V`. -/
theorem not_exists_quboPoly_eq_on_binary_of_two_lt_deg [Fintype V] [CommRing R] {c : Finset V → R}
    (hdeg : 2 < pseudoBooleanDeg c) : ¬ ∃ (A : Matrix V V R) (b : V → R) (c₀ : R),
      ∀ x : V → R, IsBinaryVec x → evalPseudoBoolean c x = quboPoly A b c₀ x := by
  rw [← pseudoBooleanDeg_le_two_iff_exists_quboPoly]; exact not_le_of_gt hdeg

/-- **Symmetric Zero-Diagonal QUBO Realization** via `quadToMatrix` on all of `V → ℝ`. -/
theorem quboObj_quadToMatrix_eq_evalPseudoBoolean [Fintype V] [DecidableEq V] {c : Finset V → ℝ}
    (hc : IsOrderBounded 2 c) (x : V → ℝ) :
    quboObj (quadToMatrix (fun S ↦ c S.val)) (fun v ↦ c {v}) (c ∅) x = evalPseudoBoolean c x := by
  have hq := (evalQuadForm_eq_quboObj (fun S : QuadIndex V ↦ c S.val) x).symm
  have hext := evalPseudoBoolean_quadIndexExtend (fun S : QuadIndex V ↦ c S.val) x
  rw [quadIndexExtend_restrict_eq_of_isOrderBounded hc] at hext; exact hq.trans hext.symm

/-- Over `ℝ`, `IsOrderBounded 2 c` holds iff `c` agrees on `{0, 1}^V` with some `quboObj`. -/
theorem isOrderBounded_two_iff_exists_quboObj [Fintype V] {c : Finset V → ℝ} :
    IsOrderBounded 2 c ↔ ∃ (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ),
      ∀ x : V → ℝ, IsBinaryVec x → evalPseudoBoolean c x = quboObj A b c₀ x := by
  simp_rw [← quboPoly_eq_quboObj]; exact isOrderBounded_two_iff_exists_quboPoly

/-- Over `ℝ`, `IsOrderBounded 2 c` holds iff `c` agrees on `{0, 1}^V` with some `evalQuadForm`. -/
theorem isOrderBounded_two_iff_exists_evalQuadForm [Fintype V] {c : Finset V → ℝ} :
    IsOrderBounded 2 c ↔ ∃ q : QuadIndex V → ℝ,
      ∀ x : V → ℝ, IsBinaryVec x → evalPseudoBoolean c x = evalQuadForm q x := by
  simp_rw [← evalPseudoBoolean_quadIndexExtend]; exact isOrderBounded_two_iff_exists_quadIndexExtend

/-- Over `ℝ`, if `c S ≠ 0` with `2 < S.card`, no `quboObj` agrees with `c` on `{0, 1}^V`. -/
theorem not_exists_quboObj_eq_on_binary [Fintype V] {c : Finset V → ℝ}
    (h : ∃ S : Finset V, 2 < S.card ∧ c S ≠ 0) : ¬ ∃ (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ),
      ∀ x : V → ℝ, IsBinaryVec x → evalPseudoBoolean c x = quboObj A b c₀ x := by
  simp_rw [← quboPoly_eq_quboObj]; exact not_exists_quboPoly_eq_on_binary h

/-- Over `ℝ`, if `2 < pseudoBooleanDeg c`, no `quboObj` agrees with `c` on `{0, 1}^V`. -/
theorem not_exists_quboObj_eq_on_binary_of_two_lt_deg [Fintype V] {c : Finset V → ℝ}
    (hdeg : 2 < pseudoBooleanDeg c) : ¬ ∃ (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ),
      ∀ x : V → ℝ, IsBinaryVec x → evalPseudoBoolean c x = quboObj A b c₀ x := by
  simp_rw [← quboPoly_eq_quboObj]; exact not_exists_quboPoly_eq_on_binary_of_two_lt_deg hdeg

/-- Over `ℝ`, if `c S ≠ 0` with `2 < S.card`, no `evalQuadForm` agrees with `c` on `{0, 1}^V`. -/
theorem not_exists_evalQuadForm_eq_on_binary [Fintype V] {c : Finset V → ℝ}
    (h : ∃ S : Finset V, 2 < S.card ∧ c S ≠ 0) : ¬ ∃ q : QuadIndex V → ℝ,
      ∀ x : V → ℝ, IsBinaryVec x → evalPseudoBoolean c x = evalQuadForm q x := by
  rw [← isOrderBounded_two_iff_exists_evalQuadForm, isOrderBounded_iff]
  rintro hb; obtain ⟨S, hcard, hne⟩ := h; exact hne (hb S hcard)

/-- Over `ℝ`, if `2 < pseudoBooleanDeg c`, no `evalQuadForm` agrees with `c` on `{0, 1}^V`. -/
theorem not_exists_evalQuadForm_eq_on_binary_of_two_lt_deg [Fintype V] {c : Finset V → ℝ}
    (hdeg : 2 < pseudoBooleanDeg c) : ¬ ∃ q : QuadIndex V → ℝ,
      ∀ x : V → ℝ, IsBinaryVec x → evalPseudoBoolean c x = evalQuadForm q x := by
  rw [← isOrderBounded_two_iff_exists_evalQuadForm, ← pseudoBooleanDeg_le_iff]
  exact not_le_of_gt hdeg

end QuadraticExpressibility

/-! ### Ancilla-free QUBO inexpressibility of third-order HOBO on `{0, 1}^3` -/

section ThirdOrderFin3

variable {R : Type*}

/-- Subset-monomial coefficients on `Fin 3` for `c₁ * x 0 + c₁₂ * (x 0 * x 1) + c₁₂₃ * ∏ x`. -/
def thirdOrderFin3Coeffs [Zero R] (c₁ c₁₂ c₁₂₃ : R) (S : Finset (Fin 3)) : R :=
  if S = {0} then c₁ else if S = {0, 1} then c₁₂ else if S = Finset.univ then c₁₂₃ else 0

lemma thirdOrderFin3Coeffs_def [Zero R] (c₁ c₁₂ c₁₂₃ : R) (S : Finset (Fin 3)) :
    thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃ S =
      if S = {0} then c₁ else if S = {0, 1} then c₁₂ else if S = Finset.univ then c₁₂₃ else 0 := rfl

@[simp] lemma thirdOrderFin3Coeffs_empty [Zero R] (c₁ c₁₂ c₁₂₃ : R) :
    thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃ ∅ = 0 := by
  simp [thirdOrderFin3Coeffs_def, show (∅ : Finset (Fin 3)) ≠ {0} by decide,
    show (∅ : Finset (Fin 3)) ≠ {0, 1} by decide, show (∅ : Finset (Fin 3)) ≠ Finset.univ by decide]

@[simp] lemma thirdOrderFin3Coeffs_singleton_zero [Zero R] (c₁ c₁₂ c₁₂₃ : R) :
    thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃ {0} = c₁ := by simp [thirdOrderFin3Coeffs_def]

@[simp] lemma thirdOrderFin3Coeffs_pair_zero_one [Zero R] (c₁ c₁₂ c₁₂₃ : R) :
    thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃ {0, 1} = c₁₂ := by
  simp [thirdOrderFin3Coeffs_def, show ({0, 1} : Finset (Fin 3)) ≠ {0} by decide]

@[simp] lemma thirdOrderFin3Coeffs_univ [Zero R] (c₁ c₁₂ c₁₂₃ : R) :
    thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃ Finset.univ = c₁₂₃ := by
  simp [thirdOrderFin3Coeffs_def, show (Finset.univ : Finset (Fin 3)) ≠ {0} by decide,
    show (Finset.univ : Finset (Fin 3)) ≠ {0, 1} by decide]

/-- Evaluating `thirdOrderFin3Coeffs` at `x` yields
`c₁ * x 0 + c₁₂ * (x 0 * x 1) + c₁₂₃ * (x 0 * x 1 * x 2)`. -/
theorem evalPseudoBoolean_thirdOrderFin3Coeffs [CommRing R] (c₁ c₁₂ c₁₂₃ : R) (x : Fin 3 → R) :
    evalPseudoBoolean (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃) x =
      c₁ * x 0 + c₁₂ * (x 0 * x 1) + c₁₂₃ * (x 0 * x 1 * x 2) := by
  have h01 : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h0u : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h01u : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hdecomp : thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃ =
      (fun S ↦ if S = ({0} : Finset (Fin 3)) then c₁ else 0) +
        (fun S ↦ if S = ({0, 1} : Finset (Fin 3)) then c₁₂ else 0) +
        (fun S ↦ if S = (Finset.univ : Finset (Fin 3)) then c₁₂₃ else 0) := by
    ext S; simp only [Pi.add_apply, thirdOrderFin3Coeffs_def]
    by_cases h0 : S = {0}
    · subst h0; simp [h01, h0u]
    · by_cases h1 : S = {0, 1}
      · subst h1; simp [h0, h01u]
      · by_cases hu : S = Finset.univ
        · subst hu; simp [Ne.symm h0u, Ne.symm h01u]
        · simp [h0, h1, hu]
  rw [hdecomp, evalPseudoBoolean_add, evalPseudoBoolean_add, evalPseudoBoolean_ite_eq,
    evalPseudoBoolean_ite_eq, evalPseudoBoolean_ite_eq, Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Fin.prod_univ_three]

/-- Whenever `c₁₂₃ ≠ 0`, `thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃` has exact multilinear degree `3`. -/
theorem pseudoBooleanDeg_thirdOrderFin3Coeffs [Zero R] {c₁ c₁₂ c₁₂₃ : R} (hc : c₁₂₃ ≠ 0) :
    pseudoBooleanDeg (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃) = 3 := by
  have hb : IsOrderBounded (Finset.univ : Finset (Fin 3)).card
      (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃) := by
    simpa using isOrderBounded_card_univ (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃)
  simpa using pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded hb (by simpa using hc)

/-- Alternating three-cube functional `Δ₃(g) := mobiusCoeffs g Finset.univ` on `{0, 1}^3`. -/
noncomputable def altThreeCube [CommRing R] (g : (Fin 3 → R) → R) : R :=
  mobiusCoeffs g Finset.univ

lemma altThreeCube_def [CommRing R] (g : (Fin 3 → R) → R) :
    altThreeCube g = mobiusCoeffs g Finset.univ := rfl

/-- Explicit inclusion–exclusion expansion of `altThreeCube` over `T ⊆ Fin 3`. -/
theorem altThreeCube_eq_sum [CommRing R] (g : (Fin 3 → R) → R) :
    altThreeCube g = ∑ T : Finset (Fin 3), (-1 : R) ^ (3 - T.card) * g (binaryIndicator T) := by
  rw [altThreeCube_def, mobiusCoeffs_def, PaperLib.Optimization.ManyBodyExpansion.clusterTerm_def,
    show (Finset.univ : Finset (Fin 3)).powerset = Finset.univ by ext T; simp,
    show (Finset.univ : Finset (Fin 3)).card = 3 by simp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [zsmul_eq_mul]; push_cast; rfl

/-- `altThreeCube` depends only on the values of `g` on `{0, 1}^3`. -/
theorem altThreeCube_congr_on_binary [CommRing R] {g₁ g₂ : (Fin 3 → R) → R}
    (h : ∀ x : Fin 3 → R, IsBinaryVec x → g₁ x = g₂ x) : altThreeCube g₁ = altThreeCube g₂ := by
  rw [altThreeCube_def, altThreeCube_def, mobiusCoeffs_def, mobiusCoeffs_def]
  congr 1; ext T; exact h (binaryIndicator T) (isBinaryVec_binaryIndicator T)

@[simp] lemma altThreeCube_evalPseudoBoolean [CommRing R] (c : Finset (Fin 3) → R) :
    altThreeCube (evalPseudoBoolean c) = c Finset.univ := by
  rw [altThreeCube_def, mobiusCoeffs_evalPseudoBoolean]

/-- `altThreeCube` vanishes on every QUBO polynomial `quboPoly A b c₀` on `Fin 3`. -/
@[simp] theorem altThreeCube_quboPoly [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (b : Fin 3 → R)
    (c₀ : R) : altThreeCube (quboPoly A b c₀) = 0 := by
  rw [altThreeCube_congr_on_binary (fun x hx ↦
    (evalPseudoBoolean_quboToPseudoBoolean A b c₀ hx).symm), altThreeCube_evalPseudoBoolean]
  exact quboToPseudoBoolean_of_two_lt_card A b c₀ (by decide)

/-- Over `ℝ`, `altThreeCube` vanishes on every `quboObj A b c₀` on `Fin 3`. -/
@[simp] theorem altThreeCube_quboObj (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (c₀ : ℝ) :
    altThreeCube (quboObj A b c₀) = 0 := by
  rw [show quboObj A b c₀ = quboPoly A b c₀ from funext fun x ↦ (quboPoly_eq_quboObj A b c₀ x).symm,
    altThreeCube_quboPoly]

/-- `altThreeCube` on `evalPseudoBoolean (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃)` recovers `c₁₂₃`. -/
theorem altThreeCube_thirdOrderFin3Coeffs [CommRing R] (c₁ c₁₂ c₁₂₃ : R) :
    altThreeCube (evalPseudoBoolean (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃)) = c₁₂₃ := by
  rw [altThreeCube_evalPseudoBoolean, thirdOrderFin3Coeffs_univ]

/-- **Third-Order HOBO QUBO Obstruction**: if `c₁₂₃ ≠ 0`, no `quboPoly` agrees on `{0, 1}^3`. -/
theorem not_exists_quboPoly_eq_thirdOrderFin3 [CommRing R] {c₁ c₁₂ c₁₂₃ : R} (hc : c₁₂₃ ≠ 0) :
    ¬ ∃ (A : Matrix (Fin 3) (Fin 3) R) (b : Fin 3 → R) (c₀ : R), ∀ x : Fin 3 → R, IsBinaryVec x →
      evalPseudoBoolean (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃) x = quboPoly A b c₀ x := by
  rintro ⟨A, b, c₀, h⟩; have halt := altThreeCube_congr_on_binary h
  rw [altThreeCube_thirdOrderFin3Coeffs, altThreeCube_quboPoly] at halt; exact hc halt

/-- Over `ℝ`, whenever `c₁₂₃ ≠ 0`, no `quboObj` agrees with `thirdOrderFin3Coeffs` on `{0, 1}^3`. -/
theorem not_exists_quboObj_eq_thirdOrderFin3 {c₁ c₁₂ c₁₂₃ : ℝ} (hc : c₁₂₃ ≠ 0) :
    ¬ ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (c₀ : ℝ), ∀ x : Fin 3 → ℝ, IsBinaryVec x →
      evalPseudoBoolean (thirdOrderFin3Coeffs c₁ c₁₂ c₁₂₃) x = quboObj A b c₀ x := by
  simp_rw [← quboPoly_eq_quboObj]; exact not_exists_quboPoly_eq_thirdOrderFin3 hc

end ThirdOrderFin3

/-! ### Rosenberg quadratic penalty and single-ancilla cubic quadratization -/

section RosenbergQuadratization

variable {V : Type*}

/-- Rosenberg's quadratic conjunction penalty `xu * xv - 2 * xu * w - 2 * xv * w + 3 * w`. -/
def rosenbergPenalty (xu xv w : ℝ) : ℝ := xu * xv - 2 * xu * w - 2 * xv * w + 3 * w

lemma rosenbergPenalty_def (xu xv w : ℝ) :
    rosenbergPenalty xu xv w = xu * xv - 2 * xu * w - 2 * xv * w + 3 * w := rfl

@[simp, grind =] lemma rosenbergPenalty_apply (xu xv w : ℝ) :
    rosenbergPenalty xu xv w = xu * xv - 2 * xu * w - 2 * xv * w + 3 * w := rfl

private lemma mul_eq_zero_or_one {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- On `{0, 1}^3`, `rosenbergPenalty xu xv w` takes values solely in `{0, 1, 3}`. -/
theorem rosenbergPenalty_mem_zero_one_three {xu xv w : ℝ} (hxu : xu = 0 ∨ xu = 1)
    (hxv : xv = 0 ∨ xv = 1) (hw : w = 0 ∨ w = 1) :
    rosenbergPenalty xu xv w ∈ ({0, 1, 3} : Set ℝ) := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num [rosenbergPenalty_def]

/-- On `{0, 1}^3`, `rosenbergPenalty xu xv w` is nonnegative. -/
theorem rosenbergPenalty_nonneg {xu xv w : ℝ} (hxu : xu = 0 ∨ xu = 1) (hxv : xv = 0 ∨ xv = 1)
    (hw : w = 0 ∨ w = 1) : 0 ≤ rosenbergPenalty xu xv w := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num [rosenbergPenalty_def]

/-- On `{0, 1}^3`, `rosenbergPenalty xu xv w = 0` holds if and only if `w = xu * xv`. -/
theorem rosenbergPenalty_eq_zero_iff {xu xv w : ℝ} (hxu : xu = 0 ∨ xu = 1)
    (hxv : xv = 0 ∨ xv = 1) (hw : w = 0 ∨ w = 1) : rosenbergPenalty xu xv w = 0 ↔ w = xu * xv := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num [rosenbergPenalty_def]

/-- Whenever `xu, xv ∈ {0, 1}`, `rosenbergPenalty xu xv (xu * xv) = 0`. -/
theorem rosenbergPenalty_mul_self {xu xv : ℝ} (hxu : xu = 0 ∨ xu = 1) (hxv : xv = 0 ∨ xv = 1) :
    rosenbergPenalty xu xv (xu * xv) = 0 := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;> norm_num [rosenbergPenalty_def]

/-- On `{0, 1}^3`, every infeasible ancilla assignment `w ≠ xu * xv` incurs penalty at least `1`. -/
theorem one_le_rosenbergPenalty_of_ne {xu xv w : ℝ} (hxu : xu = 0 ∨ xu = 1)
    (hxv : xv = 0 ∨ xv = 1) (hw : w = 0 ∨ w = 1) (hne : w ≠ xu * xv) :
    1 ≤ rosenbergPenalty xu xv w := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num at hne <;> norm_num [rosenbergPenalty_def]

/-- Adjoins a single ancilla coordinate `w : ℝ` at `none` to `x : V → ℝ` on `Option V`. -/
def rosenbergLift (x : V → ℝ) (w : ℝ) : Option V → ℝ := fun o ↦ Option.casesOn o w x

lemma rosenbergLift_def (x : V → ℝ) (w : ℝ) :
    rosenbergLift x w = fun o ↦ Option.casesOn o w x := rfl

@[simp, grind =] lemma rosenbergLift_some (x : V → ℝ) (w : ℝ) (i : V) :
    rosenbergLift x w (some i) = x i := rfl

@[simp, grind =] lemma rosenbergLift_none (x : V → ℝ) (w : ℝ) : rosenbergLift x w none = w := rfl

@[simp] lemma rosenbergLift_comp_some (x : V → ℝ) (w : ℝ) :
    rosenbergLift x w ∘ Option.some = x := rfl

@[simp] lemma rosenbergLift_eta (y : Option V → ℝ) :
    rosenbergLift (y ∘ Option.some) (y none) = y := by ext (_ | _) <;> rfl

/-- `rosenbergLift x w` is binary on `Option V` iff `x` is binary and `w ∈ {0, 1}`. -/
theorem isBinaryVec_rosenbergLift_iff (x : V → ℝ) (w : ℝ) :
    IsBinaryVec (rosenbergLift x w) ↔ IsBinaryVec x ∧ (w = 0 ∨ w = 1) := by
  rw [isBinaryVec_iff, isBinaryVec_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ h (some i), h none⟩, fun ⟨hx, hw⟩ o ↦ Option.casesOn o hw hx⟩

/-- Explicit QUBO linear vector on `Option V` placing `3 * M` at `none` and `b i` at `some i`. -/
def rosenbergQuboLinear (b : V → ℝ) (M : ℝ) : Option V → ℝ := fun o ↦ Option.casesOn o (3 * M) b

lemma rosenbergQuboLinear_def (b : V → ℝ) (M : ℝ) :
    rosenbergQuboLinear b M = fun o ↦ Option.casesOn o (3 * M) b := rfl

@[simp, grind =] lemma rosenbergQuboLinear_some (b : V → ℝ) (M : ℝ) (i : V) :
    rosenbergQuboLinear b M (some i) = b i := rfl

@[simp, grind =] lemma rosenbergQuboLinear_none (b : V → ℝ) (M : ℝ) :
    rosenbergQuboLinear b M none = 3 * M := rfl

/-- Explicit QUBO matrix on `Option V` implementing Rosenberg's single-ancilla quadratization. -/
def rosenbergQuboMatrix [DecidableEq V] (A : Matrix V V ℝ) (u v t : V) (α M : ℝ) :
    Matrix (Option V) (Option V) ℝ :=
  Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
    | some i, some j => A i j + if i = u ∧ j = v then M else 0
    | some i, none =>
        (if i = u then -2 * M else 0) + (if i = v then -2 * M else 0) + if i = t then α else 0
    | none, _ => 0

lemma rosenbergQuboMatrix_def [DecidableEq V] (A : Matrix V V ℝ) (u v t : V) (α M : ℝ) :
    rosenbergQuboMatrix A u v t α M = Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
      | some i, some j => A i j + if i = u ∧ j = v then M else 0
      | some i, none =>
          (if i = u then -2 * M else 0) + (if i = v then -2 * M else 0) + if i = t then α else 0
      | none, _ => 0 := rfl

@[simp, grind =] lemma rosenbergQuboMatrix_some_some [DecidableEq V] (A : Matrix V V ℝ)
    (u v t : V) (α M : ℝ) (i j : V) : rosenbergQuboMatrix A u v t α M (some i) (some j) =
      A i j + if i = u ∧ j = v then M else 0 := rfl

@[simp, grind =] lemma rosenbergQuboMatrix_some_none [DecidableEq V] (A : Matrix V V ℝ)
    (u v t : V) (α M : ℝ) (i : V) : rosenbergQuboMatrix A u v t α M (some i) none =
      (if i = u then -2 * M else 0) + (if i = v then -2 * M else 0) + if i = t then α else 0 := rfl

@[simp, grind =] lemma rosenbergQuboMatrix_none_left [DecidableEq V] (A : Matrix V V ℝ)
    (u v t : V) (α M : ℝ) (o : Option V) : rosenbergQuboMatrix A u v t α M none o = 0 := rfl

/-- QUBO objective augmented by a single cubic monomial `α * (x u * x v * x t)`. -/
def cubicQuboPlusMonomialObj [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V)
    (α : ℝ) (x : V → ℝ) : ℝ := quboObj A b c₀ x + α * (x u * x v * x t)

lemma cubicQuboPlusMonomialObj_def [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V)
    (α : ℝ) (x : V → ℝ) :
    cubicQuboPlusMonomialObj A b c₀ u v t α x = quboObj A b c₀ x + α * (x u * x v * x t) := rfl

@[simp, grind =] lemma cubicQuboPlusMonomialObj_apply [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) (α : ℝ) (x : V → ℝ) :
    cubicQuboPlusMonomialObj A b c₀ u v t α x = quboObj A b c₀ x + α * (x u * x v * x t) := rfl

/-- Global binary minimizer predicate for `cubicQuboPlusMonomialObj` over `{0, 1}^V`. -/
def IsCubicMonomialMinSol [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V) (α : ℝ)
    (x : V → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ x', IsBinaryVec x' →
    cubicQuboPlusMonomialObj A b c₀ u v t α x ≤ cubicQuboPlusMonomialObj A b c₀ u v t α x'

lemma isCubicMonomialMinSol_def [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V)
    (α : ℝ) (x : V → ℝ) : IsCubicMonomialMinSol A b c₀ u v t α x =
      (IsBinaryVec x ∧ ∀ x', IsBinaryVec x' → cubicQuboPlusMonomialObj A b c₀ u v t α x ≤
        cubicQuboPlusMonomialObj A b c₀ u v t α x') := rfl

@[simp, grind =] lemma isCubicMonomialMinSol_iff [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) (α : ℝ) (x : V → ℝ) : IsCubicMonomialMinSol A b c₀ u v t α x ↔
      IsBinaryVec x ∧ ∀ x', IsBinaryVec x' → cubicQuboPlusMonomialObj A b c₀ u v t α x ≤
        cubicQuboPlusMonomialObj A b c₀ u v t α x' := Iff.rfl

/-- Every minimizer of `cubicQuboPlusMonomialObj` is a binary vector. -/
theorem IsCubicMonomialMinSol.isBinaryVec [Fintype V] {A : Matrix V V ℝ} {b : V → ℝ} {c₀ : ℝ}
    {u v t : V} {α : ℝ} {x : V → ℝ} (h : IsCubicMonomialMinSol A b c₀ u v t α x) :
    IsBinaryVec x := h.1

/-- Every minimizer of `cubicQuboPlusMonomialObj` is optimal over all binary vectors. -/
theorem IsCubicMonomialMinSol.le_of_isBinaryVec [Fintype V] {A : Matrix V V ℝ} {b : V → ℝ}
    {c₀ : ℝ} {u v t : V} {α : ℝ} {x x' : V → ℝ}
    (h : IsCubicMonomialMinSol A b c₀ u v t α x) (hx' : IsBinaryVec x') :
    cubicQuboPlusMonomialObj A b c₀ u v t α x ≤ cubicQuboPlusMonomialObj A b c₀ u v t α x' :=
  h.2 x' hx'

/-- Every finite-dimensional cubic-monomial-augmented QUBO admits a global binary minimizer. -/
theorem exists_isCubicMonomialMinSol [Fintype V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ)
    (u v t : V) (α : ℝ) : ∃ x, IsCubicMonomialMinSol A b c₀ u v t α x := by
  have hfin : {x : V → ℝ | IsBinaryVec x}.Finite := finite_isBinaryVec
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset
    (cubicQuboPlusMonomialObj A b c₀ u v t α) (hfin.toFinset_nonempty.mpr ⟨0, isBinaryVec_zero⟩)
  exact ⟨x, hfin.mem_toFinset.mp hx, fun x' hx' ↦ hmin x' (hfin.mem_toFinset.mpr hx')⟩

/-- **Rosenberg QUBO Identity**: for every `y : Option V → ℝ`, the QUBO objective defined by
`rosenbergQuboMatrix` and `rosenbergQuboLinear` decomposes into base QUBO plus penalty. -/
theorem quboObj_rosenbergQuboMatrix [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) (α M : ℝ) (y : Option V → ℝ) :
    quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ y =
      quboObj A b c₀ (y ∘ Option.some) + α * y none * y (some t) +
        M * rosenbergPenalty (y (some u)) (y (some v)) (y none) := by
  rw [quboObj_eq_sum, quboObj_eq_sum, rosenbergPenalty_def]
  simp only [Fintype.sum_option, rosenbergQuboMatrix_none_left, zero_mul, zero_add,
    rosenbergQuboLinear_none, rosenbergQuboLinear_some, Function.comp_apply]
  have hnone : (∑ i : V, rosenbergQuboMatrix A u v t α M (some i) none * y (some i) * y none) =
      -2 * M * y (some u) * y none + (-2 * M * y (some v) * y none) + α * y (some t) * y none := by
    simp only [rosenbergQuboMatrix_some_none, right_distrib, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsome : (∑ i : V, ∑ j : V, rosenbergQuboMatrix A u v t α M (some i) (some j) *
        y (some i) * y (some j)) =
      (∑ i : V, ∑ j : V, A i j * y (some i) * y (some j)) + M * y (some u) * y (some v) := by
    have hinner : ∀ i : V,
        (∑ j : V, rosenbergQuboMatrix A u v t α M (some i) (some j) * y (some i) * y (some j)) =
          (∑ j : V, A i j * y (some i) * y (some j)) +
            if i = u then M * y (some u) * y (some v) else 0 := fun i ↦ by
      simp only [rosenbergQuboMatrix_some_some, right_distrib, Finset.sum_add_distrib]
      congr 1; by_cases hi : i = u
      · subst hi; simp [ite_mul]
      · simp [hi]
    simp_rw [hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, hnone, hsome]; ring

/-- Evaluating the Rosenberg QUBO at `rosenbergLift x w`. -/
theorem quboObj_rosenbergLift [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ)
    (u v t : V) (α M : ℝ) (x : V → ℝ) (w : ℝ) :
    quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ (rosenbergLift x w) =
      quboObj A b c₀ x + α * w * x t + M * rosenbergPenalty (x u) (x v) w := by
  rw [quboObj_rosenbergQuboMatrix]; simp

/-- On `w = x u * x v` for binary `x`, the Rosenberg QUBO equals `cubicQuboPlusMonomialObj`. -/
theorem quboObj_rosenbergLift_mul [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) (α M : ℝ) {x : V → ℝ} (hx : IsBinaryVec x) :
    quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀
      (rosenbergLift x (x u * x v)) = cubicQuboPlusMonomialObj A b c₀ u v t α x := by
  rw [quboObj_rosenbergLift, rosenbergPenalty_mul_self ((isBinaryVec_iff x).mp hx u)
    ((isBinaryVec_iff x).mp hx v), cubicQuboPlusMonomialObj_def]; ring

/-- **Rosenberg Penalty Gap**: for `|α| < M`, binary `x, w`, and `w ≠ x u * x v`. -/
theorem cubicQuboPlusMonomialObj_add_sub_le_quboObj_rosenbergLift [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V) {α M : ℝ} (hM : |α| < M) {x : V → ℝ}
    (hx : IsBinaryVec x) {w : ℝ} (hw : w = 0 ∨ w = 1) (hne : w ≠ x u * x v) :
    cubicQuboPlusMonomialObj A b c₀ u v t α x + (M - |α|) ≤
      quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀
        (rosenbergLift x w) := by
  rw [quboObj_rosenbergLift, cubicQuboPlusMonomialObj_def]
  have hxu := (isBinaryVec_iff x).mp hx u; have hxv := (isBinaryVec_iff x).mp hx v
  have hMnn : 0 ≤ M := le_of_lt (lt_of_le_of_lt (abs_nonneg α) hM)
  have hMpen : M ≤ M * rosenbergPenalty (x u) (x v) w :=
    le_mul_of_one_le_right hMnn (one_le_rosenbergPenalty_of_ne hxu hxv hw hne)
  have hprod := mul_eq_zero_or_one hxu hxv
  have hcub : -|α| ≤ α * (w - x u * x v) * x t := by
    have habs₁ := le_abs_self α; have habs₂ := neg_abs_le α
    rcases (isBinaryVec_iff x).mp hx t with ht0 | ht1
    · rw [ht0]; linarith [abs_nonneg α]
    · rw [ht1, mul_one]; rcases hw with rfl | rfl <;> rcases hprod with hp | hp <;> rw [hp] <;>
        linarith
  linarith

/-- For `|α| < M` and `w ≠ x u * x v`, the Rosenberg QUBO strictly exceeds the cubic objective. -/
theorem cubicQuboPlusMonomialObj_lt_quboObj_rosenbergLift_of_ne [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V) {α M : ℝ} (hM : |α| < M) {x : V → ℝ}
    (hx : IsBinaryVec x) {w : ℝ} (hw : w = 0 ∨ w = 1) (hne : w ≠ x u * x v) :
    cubicQuboPlusMonomialObj A b c₀ u v t α x <
      quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀
        (rosenbergLift x w) := by
  linarith [cubicQuboPlusMonomialObj_add_sub_le_quboObj_rosenbergLift A b c₀ u v t hM hx hw hne]

/-- For `|α| < M` and binary `(x, w)`, the Rosenberg QUBO bounds the cubic objective from above. -/
theorem cubicQuboPlusMonomialObj_le_quboObj_rosenbergLift [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (u v t : V) {α M : ℝ} (hM : |α| < M) {x : V → ℝ}
    (hx : IsBinaryVec x) {w : ℝ} (hw : w = 0 ∨ w = 1) :
    cubicQuboPlusMonomialObj A b c₀ u v t α x ≤
      quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀
        (rosenbergLift x w) := by
  by_cases hweq : w = x u * x v
  · subst hweq; exact (quboObj_rosenbergLift_mul A b c₀ u v t α M hx).ge
  · exact (cubicQuboPlusMonomialObj_lt_quboObj_rosenbergLift_of_ne A b c₀ u v t hM hx hw hweq).le

/-- **Rosenberg Exact Cubic Quadratization**: whenever `|α| < M`, `y : Option V → ℝ` is a global
QUBO minimizer iff `y ∘ Option.some` minimizes `cubicQuboPlusMonomialObj` and
`y none = y (some u) * y (some v)`. -/
theorem isQUBOMinSol_rosenberg_iff [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) {α M : ℝ} (hM : |α| < M) (y : Option V → ℝ) :
    IsQUBOMinSol (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ y ↔
      IsCubicMonomialMinSol A b c₀ u v t α (y ∘ Option.some) ∧
        y none = y (some u) * y (some v) := by
  constructor
  · intro hq
    obtain ⟨hx, hw⟩ := (isBinaryVec_rosenbergLift_iff (y ∘ Option.some) (y none)).mp
      (by simpa using hq.isBinaryVec)
    have hwprod := mul_eq_zero_or_one ((isBinaryVec_iff _).mp hx u) ((isBinaryVec_iff _).mp hx v)
    have hweq : y none = y (some u) * y (some v) := by
      by_contra hne
      have hle := hq.le_of_isBinaryVec ((isBinaryVec_rosenbergLift_iff _ _).mpr ⟨hx, hwprod⟩)
      have hlt := cubicQuboPlusMonomialObj_lt_quboObj_rosenbergLift_of_ne A b c₀ u v t hM hx hw hne
      rw [← quboObj_rosenbergLift_mul A b c₀ u v t α M hx, rosenbergLift_eta] at hlt
      exact not_lt_of_ge hle hlt
    refine ⟨⟨hx, fun x' hx' ↦ ?_⟩, hweq⟩
    have hx'prod := mul_eq_zero_or_one ((isBinaryVec_iff x').mp hx' u)
      ((isBinaryVec_iff x').mp hx' v)
    have hle := hq.le_of_isBinaryVec ((isBinaryVec_rosenbergLift_iff x' _).mpr ⟨hx', hx'prod⟩)
    have hval : quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ y =
        cubicQuboPlusMonomialObj A b c₀ u v t α (y ∘ Option.some) := by
      conv_lhs => rw [← rosenbergLift_eta y, hweq]
      exact quboObj_rosenbergLift_mul A b c₀ u v t α M hx
    rwa [hval, quboObj_rosenbergLift_mul A b c₀ u v t α M hx'] at hle
  · rintro ⟨hmin, hweq⟩
    have hx := hmin.isBinaryVec
    have hw : y none = 0 ∨ y none = 1 := hweq ▸ mul_eq_zero_or_one
      ((isBinaryVec_iff _).mp hx u) ((isBinaryVec_iff _).mp hx v)
    refine ⟨by rw [← rosenbergLift_eta y]; exact (isBinaryVec_rosenbergLift_iff _ _).mpr ⟨hx, hw⟩,
      fun y' hy' ↦ ?_⟩
    obtain ⟨hx', hw'⟩ := (isBinaryVec_rosenbergLift_iff (y' ∘ Option.some) (y' none)).mp
      (by simpa using hy')
    have hval : quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ y =
        cubicQuboPlusMonomialObj A b c₀ u v t α (y ∘ Option.some) := by
      conv_lhs => rw [← rosenbergLift_eta y, hweq]
      exact quboObj_rosenbergLift_mul A b c₀ u v t α M hx
    rw [hval, ← rosenbergLift_eta y']
    exact (hmin.le_of_isBinaryVec hx').trans
      (cubicQuboPlusMonomialObj_le_quboObj_rosenbergLift A b c₀ u v t hM hx' hw')

/-- Specialization of `isQUBOMinSol_rosenberg_iff` to lifted pairs `rosenbergLift x w`. -/
theorem isQUBOMinSol_rosenbergLift_iff [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) {α M : ℝ} (hM : |α| < M) (x : V → ℝ) (w : ℝ) :
    IsQUBOMinSol (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀
      (rosenbergLift x w) ↔ IsCubicMonomialMinSol A b c₀ u v t α x ∧ w = x u * x v := by
  rw [isQUBOMinSol_rosenberg_iff A b c₀ u v t hM]; simp

/-- **Equality of Global Binary Minimum Values**: both problems attain the same least value `m`. -/
theorem exists_min_eq_rosenberg [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ)
    (u v t : V) {α M : ℝ} (hM : |α| < M) :
    ∃ m : ℝ,
      IsLeast (quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ ''
        {y | IsBinaryVec y}) m ∧
      IsLeast (cubicQuboPlusMonomialObj A b c₀ u v t α '' {x | IsBinaryVec x}) m := by
  obtain ⟨x, hx⟩ := exists_isCubicMonomialMinSol A b c₀ u v t α
  have hq : IsQUBOMinSol (rosenbergQuboMatrix A u v t α M)
      (rosenbergQuboLinear b M) c₀ (rosenbergLift x (x u * x v)) :=
    (isQUBOMinSol_rosenbergLift_iff A b c₀ u v t hM x (x u * x v)).mpr ⟨hx, rfl⟩
  have hval := quboObj_rosenbergLift_mul A b c₀ u v t α M hx.isBinaryVec
  refine ⟨cubicQuboPlusMonomialObj A b c₀ u v t α x,
    ⟨⟨rosenbergLift x (x u * x v), hq.isBinaryVec, hval⟩, ?_⟩,
    ⟨⟨x, hx.isBinaryVec, rfl⟩, fun _ ⟨x', hx', h'⟩ ↦ h' ▸ hx.le_of_isBinaryVec hx'⟩⟩
  rintro _ ⟨y, hy, rfl⟩; rw [← hval]; exact hq.le_of_isBinaryVec hy

/-- Whenever `|α| < M`, the `sInf` global binary minimum values coincide. -/
theorem sInf_quboObj_rosenberg_eq [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ)
    (c₀ : ℝ) (u v t : V) {α M : ℝ} (hM : |α| < M) :
    sInf (quboObj (rosenbergQuboMatrix A u v t α M) (rosenbergQuboLinear b M) c₀ ''
        {y | IsBinaryVec y}) =
      sInf (cubicQuboPlusMonomialObj A b c₀ u v t α '' {x | IsBinaryVec x}) := by
  obtain ⟨m, h₁, h₂⟩ := exists_min_eq_rosenberg A b c₀ u v t hM; rw [h₁.csInf_eq, h₂.csInf_eq]

end RosenbergQuadratization

/-! ### Four-variable benchmark and sharpness of `|α| < M` on `{0, 1}^3` -/

section RosenbergBenchmarkAndSharpness

/-- Interaction matrix on `Fin 3` with `(0, 1) ↦ 1` for `x 0 + x 0 * x 1 - 3 * x 0 * x 1 * x 2`. -/
def rosenbergBenchMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Linear vector `![1, 0, 0]` on `Fin 3` for `x 0 + x 0 * x 1 - 3 * x 0 * x 1 * x 2`. -/
def rosenbergBenchLinear : Fin 3 → ℝ := ![1, 0, 0]

/-- Evaluating the benchmark cubic objective yields `x 0 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2)`. -/
theorem cubicQuboPlusMonomialObj_rosenbergBench (x : Fin 3 → ℝ) :
    cubicQuboPlusMonomialObj rosenbergBenchMatrix rosenbergBenchLinear 0 0 1 2 (-3) x =
      x 0 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2) := by
  rw [cubicQuboPlusMonomialObj_def, quboObj_eq_sum]
  simp only [Fin.sum_univ_three, rosenbergBenchMatrix, rosenbergBenchLinear, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

/-- Explicit four-variable QUBO expansion of the benchmark Rosenberg quadratization at `M = 4`. -/
theorem quboObj_rosenbergBench_lift (x : Fin 3 → ℝ) (w : ℝ) :
    quboObj (rosenbergQuboMatrix rosenbergBenchMatrix 0 1 2 (-3) 4)
        (rosenbergQuboLinear rosenbergBenchLinear 4) 0 (rosenbergLift x w) =
      x 0 + 12 * w + 5 * (x 0 * x 1) - 8 * (x 0 * w) - 8 * (x 1 * w) - 3 * (x 2 * w) := by
  rw [quboObj_rosenbergLift, quboObj_eq_sum, rosenbergPenalty_def]
  simp only [Fin.sum_univ_three, rosenbergBenchMatrix, rosenbergBenchLinear, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

/-- The benchmark cubic objective evaluates to `-1` at `1`. -/
theorem cubicQuboPlusMonomialObj_rosenbergBench_one :
    cubicQuboPlusMonomialObj rosenbergBenchMatrix rosenbergBenchLinear 0 0 1 2 (-3) 1 = -1 := by
  rw [cubicQuboPlusMonomialObj_rosenbergBench]; norm_num

/-- On `{0, 1}^3`, `x = 1` is the unique global binary minimizer of the benchmark objective. -/
theorem isCubicMonomialMinSol_rosenbergBench_iff (x : Fin 3 → ℝ) :
    IsCubicMonomialMinSol rosenbergBenchMatrix rosenbergBenchLinear 0 0 1 2 (-3) x ↔ x = 1 := by
  constructor
  · intro hmin
    have hx := (isBinaryVec_iff x).mp hmin.isBinaryVec
    have hle := hmin.le_of_isBinaryVec isBinaryVec_one
    rw [cubicQuboPlusMonomialObj_rosenbergBench, cubicQuboPlusMonomialObj_rosenbergBench_one] at hle
    by_cases hall : x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1
    · ext i; fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2]
    · exfalso; rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2
      all_goals try exact hall ⟨h0, h1, h2⟩
      all_goals norm_num [h0, h1, h2] at hle
  · rintro rfl; refine ⟨isBinaryVec_one, fun x' hx' ↦ ?_⟩
    rw [cubicQuboPlusMonomialObj_rosenbergBench_one, cubicQuboPlusMonomialObj_rosenbergBench]
    have hx := (isBinaryVec_iff x').mp hx'
    rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2 <;>
      norm_num [h0, h1, h2]

/-- At `M = 4 > |-3|`, `y = 1` is the unique global QUBO minimizer on `Option (Fin 3)`. -/
theorem isQUBOMinSol_rosenbergBench_iff (y : Option (Fin 3) → ℝ) :
    IsQUBOMinSol (rosenbergQuboMatrix rosenbergBenchMatrix 0 1 2 (-3) 4)
      (rosenbergQuboLinear rosenbergBenchLinear 4) 0 y ↔ y = 1 := by
  rw [isQUBOMinSol_rosenberg_iff _ _ _ _ _ _ (by norm_num : |(-3 : ℝ)| < 4),
    isCubicMonomialMinSol_rosenbergBench_iff]
  refine ⟨fun ⟨hcomp, hw⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, by norm_num⟩⟩
  have h0 : y (some 0) = 1 := congrFun hcomp 0; have h1 : y (some 1) = 1 := congrFun hcomp 1
  ext (_ | i)
  · rw [hw, h0, h1]; norm_num
  · exact congrFun hcomp i

/-- At `M = 4`, the global binary minimum value of the benchmark Rosenberg QUBO is `-1`. -/
theorem quboObj_rosenbergBench_one :
    quboObj (rosenbergQuboMatrix rosenbergBenchMatrix 0 1 2 (-3) 4)
      (rosenbergQuboLinear rosenbergBenchLinear 4) 0 1 = -1 := by
  rw [show (1 : Option (Fin 3) → ℝ) = rosenbergLift 1 1 by ext (_ | _) <;> rfl,
    quboObj_rosenbergBench_lift]; norm_num

/-- Linear vector `![2, 0, 0]` on `Fin 3` for `F₀(x) = 2 * x 0 - x 0 * x 1 * x 2`. -/
def rosenbergSharpLinear : Fin 3 → ℝ := ![2, 0, 0]

/-- Evaluating the sharpness witness `F₀` yields `2 * x 0 - x 0 * x 1 * x 2`. -/
theorem cubicQuboPlusMonomialObj_rosenbergSharp (x : Fin 3 → ℝ) :
    cubicQuboPlusMonomialObj 0 rosenbergSharpLinear 0 0 1 2 (-1) x =
      2 * x 0 - x 0 * x 1 * x 2 := by
  rw [cubicQuboPlusMonomialObj_def, quboObj_eq_sum]
  simp only [Fin.sum_univ_three, Matrix.zero_apply, zero_mul, add_zero, rosenbergSharpLinear,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

/-- On `{0, 1}^3`, `F₀(x) = 2 * x 0 - x 0 * x 1 * x 2` is nonnegative. -/
theorem cubicQuboPlusMonomialObj_rosenbergSharp_nonneg {x : Fin 3 → ℝ} (hx : IsBinaryVec x) :
    0 ≤ cubicQuboPlusMonomialObj 0 rosenbergSharpLinear 0 0 1 2 (-1) x := by
  rw [cubicQuboPlusMonomialObj_rosenbergSharp]; have h := (isBinaryVec_iff x).mp hx
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
    norm_num [h0, h1, h2]

/-- Global binary minimizers of `F₀` are precisely the binary vectors with `x 0 = 0`. -/
theorem isCubicMonomialMinSol_rosenbergSharp_iff (x : Fin 3 → ℝ) :
    IsCubicMonomialMinSol 0 rosenbergSharpLinear 0 0 1 2 (-1) x ↔ IsBinaryVec x ∧ x 0 = 0 := by
  refine ⟨fun hmin ↦ ⟨hmin.isBinaryVec, ?_⟩, fun ⟨hx, hx0⟩ ↦ ⟨hx, fun x' hx' ↦ ?_⟩⟩
  · have hle := hmin.le_of_isBinaryVec isBinaryVec_zero
    rw [cubicQuboPlusMonomialObj_rosenbergSharp, cubicQuboPlusMonomialObj_rosenbergSharp] at hle
    have h := (isBinaryVec_iff x).mp hmin.isBinaryVec
    rcases h 0 with h0 | h0
    · exact h0
    · exfalso; rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;> norm_num [h0, h1, h2] at hle
  · rw [cubicQuboPlusMonomialObj_rosenbergSharp, hx0, show 2 * (0 : ℝ) - 0 * x 1 * x 2 = 0 by ring]
    exact cubicQuboPlusMonomialObj_rosenbergSharp_nonneg hx'

/-- Every global binary minimizer of `F₀` has value `0` and conjunction `x 0 * x 1 = 0`. -/
theorem cubicQuboPlusMonomialObj_rosenbergSharp_eq_zero_of_isMinSol {x : Fin 3 → ℝ}
    (h : IsCubicMonomialMinSol 0 rosenbergSharpLinear 0 0 1 2 (-1) x) :
    cubicQuboPlusMonomialObj 0 rosenbergSharpLinear 0 0 1 2 (-1) x = 0 ∧ x 0 * x 1 = 0 := by
  have hx0 : x 0 = 0 := ((isCubicMonomialMinSol_rosenbergSharp_iff x).mp h).2
  rw [cubicQuboPlusMonomialObj_rosenbergSharp, hx0]; exact ⟨by ring, by ring⟩

/-- At `rosenbergLift ![0, 1, 1] 1`, the Rosenberg QUBO for `F₀` evaluates to `M - 1`. -/
theorem quboObj_rosenbergSharp_spurious (M : ℝ) :
    quboObj (rosenbergQuboMatrix 0 0 1 2 (-1) M)
      (rosenbergQuboLinear rosenbergSharpLinear M) 0 (rosenbergLift ![0, 1, 1] 1) = M - 1 := by
  rw [quboObj_rosenbergLift, quboObj_eq_sum, rosenbergPenalty_def]
  simp only [Fin.sum_univ_three, Matrix.zero_apply, zero_mul, add_zero, rosenbergSharpLinear,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

/-- **Boundary Sharpness at `M = |α| = 1`**: `rosenbergLift ![0, 1, 1] 1` is a global QUBO minimizer
for `F₀` at `M = 1` that violates `w = x 0 * x 1`. -/
theorem isQUBOMinSol_rosenbergSharp_boundary :
    IsQUBOMinSol (rosenbergQuboMatrix 0 0 1 2 (-1) 1)
        (rosenbergQuboLinear rosenbergSharpLinear 1) 0 (rosenbergLift ![0, 1, 1] 1) ∧
      rosenbergLift (![0, 1, 1] : Fin 3 → ℝ) 1 none ≠
        rosenbergLift (![0, 1, 1] : Fin 3 → ℝ) 1 (some 0) *
          rosenbergLift (![0, 1, 1] : Fin 3 → ℝ) 1 (some 1) := by
  refine ⟨⟨(isBinaryVec_rosenbergLift_iff _ _).mpr ⟨(isBinaryVec_iff _).mpr fun i ↦ by
    fin_cases i <;> simp, Or.inr rfl⟩, fun y hy ↦ ?_⟩, by norm_num⟩
  rw [quboObj_rosenbergSharp_spurious, sub_self, ← rosenbergLift_eta y, quboObj_rosenbergLift,
    quboObj_eq_sum, rosenbergPenalty_def]
  have h := (isBinaryVec_iff y).mp hy
  simp only [Fin.sum_univ_three, Matrix.zero_apply, zero_mul, add_zero, rosenbergSharpLinear,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply]
  rcases h (some 0) with h0 | h0 <;> rcases h (some 1) with h1 | h1 <;>
    rcases h (some 2) with h2 | h2 <;> rcases h none with hw | hw <;> norm_num [h0, h1, h2, hw]

/-- Whenever `M < 1`, `rosenbergLift ![0, 1, 1] 1` achieves a strictly negative QUBO value. -/
theorem quboObj_rosenbergSharp_spurious_lt_zero {M : ℝ} (hM : M < 1) :
    quboObj (rosenbergQuboMatrix 0 0 1 2 (-1) M)
      (rosenbergQuboLinear rosenbergSharpLinear M) 0 (rosenbergLift ![0, 1, 1] 1) < 0 := by
  rw [quboObj_rosenbergSharp_spurious]; linarith

/-- For `0 < M < 1`, `rosenbergLift ![0, 1, 1] 1` has QUBO value `M - 1 ∈ (-1, 0)`. -/
theorem quboObj_rosenbergSharp_spurious_neg {M : ℝ} (hM₀ : 0 < M) (hM₁ : M < 1) :
    -1 < quboObj (rosenbergQuboMatrix 0 0 1 2 (-1) M)
          (rosenbergQuboLinear rosenbergSharpLinear M) 0 (rosenbergLift ![0, 1, 1] 1) ∧
      quboObj (rosenbergQuboMatrix 0 0 1 2 (-1) M)
          (rosenbergQuboLinear rosenbergSharpLinear M) 0 (rosenbergLift ![0, 1, 1] 1) < 0 := by
  rw [quboObj_rosenbergSharp_spurious]; exact ⟨by linarith, by linarith⟩

end RosenbergBenchmarkAndSharpness

end Optimization.Hobo
