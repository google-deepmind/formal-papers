module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Order.Lattice.Submodular

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Balanced Transportation Linear Programming, Total Unimodularity, and Monge Matrices

This module develops classical Hitchcock–Kantorovich balanced transportation linear programming,
total unimodularity and Hoffman–Kruskal integer optimal attainment on `Matrix.transportPolytope`,
and Monge cost matrices under standard Lean axioms:

1. **Transportation incidence matrix**: `Matrix.transportIncMatrix` on `(ι ⊕ κ) × (ι × κ)`, its
   row-sum and column-sum `mulVec` action, its coboundary transpose `(Aᵀ *ᵥ y) (i, j) = u i + v j`,
   and compatibility with `Int.cast`.
2. **Transport polytope feasibility and nonemptiness**: equivalence between
   `LinearProgramming.IsPrimalFeasible` for `Matrix.transportIncMatrix` and membership in
   `Matrix.transportPolytope`, and characterization of `(Matrix.transportPolytope s d).Nonempty`
   by nonnegative marginals of equal total mass.
3. **Transportation LP duality and complementary slackness**: primal objective
   `Matrix.transportCost`, dual feasibility `Matrix.IsTransportDualFeasible`, primal and dual
   optimality `Matrix.IsTransportPrimalOptimal` and `Matrix.IsTransportDualOptimal`, opposite-shift
   gauge invariance, weak duality, complementary slackness, and simultaneous primal-dual attainment
   with zero duality gap.
4. **Total unimodularity and integer optimal attainment**: total unimodularity of
   `Matrix.transportIncMatrix` over any commutative ring via the Heller–Tompkins row-bipartition
   criterion, Hoffman–Kruskal extreme-point integrality and integer-hull exactness for integer
   marginals, and attainment of an entrywise nonnegative integer optimal transportation plan.
5. **Monge cost matrices**: `Matrix.IsMonge`, convex-cone closure (`add`, nonnegative `smul`,
   `transpose`), equivalence with product-lattice submodularity `TauCeti.IsSubmodular`, adjacent
   `2 × 2` minor characterization on `Fin p × Fin q`, and opposite-monotonicity product
   construction.

## Main declarations

- `Matrix.transportIncMatrix`, `Matrix.transportIncMatrix_def`,
  `Matrix.transportIncMatrix_inl_apply`, `Matrix.transportIncMatrix_inr_apply`,
  `Matrix.map_intCast_transportIncMatrix`, `Matrix.mulVec_transportIncMatrix_inl`,
  `Matrix.mulVec_transportIncMatrix_inr`, `Matrix.transpose_mulVec_transportIncMatrix_apply`.
- `Matrix.isPrimalFeasible_transportIncMatrix_iff`, `Matrix.nonempty_transportPolytope_iff`,
  `Matrix.transportPolytope_eq_empty_of_sum_ne`.
- `Matrix.transportCost`, `Matrix.IsTransportDualFeasible`, `Matrix.IsTransportPrimalOptimal`,
  `Matrix.IsTransportDualOptimal`, `Matrix.transport_weak_duality`,
  `Matrix.transport_complementary_slackness_iff`,
  `Matrix.isTransportPrimalOptimal_of_complementary_slackness`,
  `Matrix.isTransportDualOptimal_of_complementary_slackness`,
  `Matrix.exists_isTransportPrimalOptimal_and_isTransportDualOptimal`.
- `Matrix.isTotallyUnimodular_transportIncMatrix`,
  `Matrix.extremePoints_transportPolytope_int_subset`,
  `Matrix.exists_int_matrix_of_mem_extremePoints_transportPolytope`,
  `Matrix.integerHull_transportPolytope_int_eq`,
  `Matrix.exists_int_isTransportPrimalOptimal`.
- `Matrix.IsMonge`, `Matrix.isMonge_iff_isSubmodular_uncurry`,
  `Matrix.isMonge_fin_iff_adjacent`, `Matrix.isMonge_of_antitone_monotone_mul`.

## References

* Stefan Nickel, Justo Puerto, Simon Ramoser, Alberto Torrejon, *Revisiting transportation
  problems under Monge costs with applications to the Discrete Ordered Median Problem*,
  arXiv:2602.15151 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Transportation LP incidence matrix -/

section IncidenceMatrix

/-- Vertex-arc constraint matrix of the balanced Hitchcock transportation problem on source type `ι`
and target type `κ`: row `Sum.inl i` sums outgoing flow from source `i`, and row `Sum.inr j` sums
incoming flow into target `j`. -/
def transportIncMatrix (R : Type*) [Zero R] [One R] (ι κ : Type*)
    [DecidableEq ι] [DecidableEq κ] : Matrix (ι ⊕ κ) (ι × κ) R :=
  Matrix.of fun r e ↦
    Sum.elim (fun i ↦ if e.1 = i then 1 else 0) (fun j ↦ if e.2 = j then 1 else 0) r

/-- Explicit definition of `Matrix.transportIncMatrix`. -/
theorem transportIncMatrix_def (R : Type*) [Zero R] [One R] (ι κ : Type*)
    [DecidableEq ι] [DecidableEq κ] :
    transportIncMatrix R ι κ =
      Matrix.of fun r e ↦
        Sum.elim (fun i ↦ if e.1 = i then 1 else 0) (fun j ↦ if e.2 = j then 1 else 0) r := by
  rfl

@[simp, grind =]
theorem transportIncMatrix_inl_apply (R : Type*) [Zero R] [One R] (ι κ : Type*)
    [DecidableEq ι] [DecidableEq κ] (i : ι) (e : ι × κ) :
    transportIncMatrix R ι κ (Sum.inl i) e = if e.1 = i then 1 else 0 := by
  rfl

@[simp, grind =]
theorem transportIncMatrix_inr_apply (R : Type*) [Zero R] [One R] (ι κ : Type*)
    [DecidableEq ι] [DecidableEq κ] (j : κ) (e : ι × κ) :
    transportIncMatrix R ι κ (Sum.inr j) e = if e.2 = j then 1 else 0 := by
  rfl

/-- Mapping the integer transportation incidence matrix along `Int.cast` recovers
`Matrix.transportIncMatrix R ι κ`. -/
@[simp]
theorem map_intCast_transportIncMatrix (R : Type*) [AddGroupWithOne R] (ι κ : Type*)
    [DecidableEq ι] [DecidableEq κ] :
    (transportIncMatrix ℤ ι κ).map (Int.cast : ℤ → R) = transportIncMatrix R ι κ := by
  ext (i | j) e
  · by_cases h : e.1 = i <;> simp [h]
  · by_cases h : e.2 = j <;> simp [h]

/-- Applying `Matrix.transportIncMatrix` to a flow vector `x : ι × κ → R` at row `Sum.inl i`
computes the `i`-th row sum `∑ j, x (i, j)`. -/
@[simp]
theorem mulVec_transportIncMatrix_inl {R ι κ : Type*} [NonAssocSemiring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (x : ι × κ → R) (i : ι) :
    (transportIncMatrix R ι κ *ᵥ x) (Sum.inl i) = ∑ j : κ, x (i, j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]

/-- Applying `Matrix.transportIncMatrix` to a flow vector `x : ι × κ → R` at row `Sum.inr j`
computes the `j`-th column sum `∑ i, x (i, j)`. -/
@[simp]
theorem mulVec_transportIncMatrix_inr {R ι κ : Type*} [NonAssocSemiring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (x : ι × κ → R) (j : κ) :
    (transportIncMatrix R ι κ *ᵥ x) (Sum.inr j) = ∑ i : ι, x (i, j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- The transpose `(Matrix.transportIncMatrix R ι κ)ᵀ` maps dual potentials `y : ι ⊕ κ → R` to
the pairwise sum `y (Sum.inl i) + y (Sum.inr j)` at arc `(i, j)`. -/
@[simp]
theorem transpose_mulVec_transportIncMatrix_apply {R ι κ : Type*} [NonAssocSemiring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (y : ι ⊕ κ → R) (i : ι) (j : κ) :
    ((transportIncMatrix R ι κ)ᵀ *ᵥ y) (i, j) = y (Sum.inl i) + y (Sum.inr j) := by
  simp [Matrix.mulVec, dotProduct]

end IncidenceMatrix

/-! ### 2. Transport polytope bridge and nonemptiness -/

section TransportPolytope

/-- Standard-form LP primal feasibility for `Matrix.transportIncMatrix ℝ ι κ` with right-hand side
`Sum.elim s d` at `Function.uncurry P` is equivalent to `P ∈ Matrix.transportPolytope s d`. -/
theorem isPrimalFeasible_transportIncMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {s : ι → ℝ} {d : κ → ℝ} {P : Matrix ι κ ℝ} :
    LinearProgramming.IsPrimalFeasible (transportIncMatrix ℝ ι κ) (Sum.elim s d)
      (Function.uncurry P) ↔ P ∈ transportPolytope s d := by
  rw [LinearProgramming.isPrimalFeasible_iff, mem_transportPolytope, hasMarginals_def,
    funext_iff, Sum.forall, Prod.forall]
  simp only [mulVec_transportIncMatrix_inl, mulVec_transportIncMatrix_inr, Sum.elim_inl,
    Sum.elim_inr]
  exact and_comm

/-- **Nonemptiness characterization of the transport polytope.** Over finite index types `ι` and
`κ`, `Matrix.transportPolytope s d` is nonempty if and only if `s` and `d` are entrywise
nonnegative and have equal total mass `∑ i, s i = ∑ j, d j`. -/
theorem nonempty_transportPolytope_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ι → ℝ} {d : κ → ℝ} :
    (transportPolytope s d).Nonempty ↔
      (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ d j) ∧ ∑ i, s i = ∑ j, d j := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨hP0, hm⟩ := mem_transportPolytope.mp hP
    obtain ⟨hrow, hcol⟩ := (hasMarginals_def P s d).mp hm
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, hm.sum_eq⟩
    · rw [← hrow i]
      exact Finset.sum_nonneg fun j _ ↦ hP0 i j
    · rw [← hcol j]
      exact Finset.sum_nonneg fun i _ ↦ hP0 i j
  · rintro ⟨hs, hd, hmass⟩
    by_cases hsum : ∑ i, s i = 0
    · have hs0 : ∀ i, s i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hs k).mp hsum i (Finset.mem_univ i)
      have hd0 : ∀ j, d j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hd k).mp (hmass.symm.trans hsum) j
          (Finset.mem_univ j)
      refine ⟨0, mem_transportPolytope.mpr ⟨fun _ _ ↦ le_rfl, ?_⟩⟩
      rw [hasMarginals_def]
      exact ⟨fun i ↦ by simp [hs0 i], fun j ↦ by simp [hd0 j]⟩
    · have hsum_nonneg : 0 ≤ ∑ k, s k := Finset.sum_nonneg fun k _ ↦ hs k
      refine ⟨fun i j ↦ s i * (d j * (∑ k, s k)⁻¹), mem_transportPolytope.mpr ⟨?_,
        hasMarginals_mul_mul_inv hmass hsum⟩⟩
      intro i j
      exact mul_nonneg (hs i) (mul_nonneg (hd j) (inv_nonneg.mpr hsum_nonneg))

/-- If total supply and total demand differ (`∑ i, s i ≠ ∑ j, d j`), then
`Matrix.transportPolytope s d` is empty. -/
theorem transportPolytope_eq_empty_of_sum_ne {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ι → ℝ} {d : κ → ℝ} (hne : ∑ i, s i ≠ ∑ j, d j) :
    transportPolytope s d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  exact hne (nonempty_transportPolytope_iff.mp ⟨P, hP⟩).2.2

end TransportPolytope

/-! ### 3. Transportation LP objective, dual, complementary slackness, and strong duality -/

section TransportationDuality

/-- Linear transportation cost `∑ i, ∑ j, C i j * P i j` pairing a cost matrix `C` with a plan `P`
over a commutative semiring `R`. -/
def transportCost {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (C P : Matrix ι κ R) : R :=
  ∑ i, ∑ j, C i j * P i j

/-- Explicit unapplied definition of `Matrix.transportCost`. -/
theorem transportCost_def {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R] :
    transportCost (ι := ι) (κ := κ) (R := R) = fun C P ↦ ∑ i, ∑ j, C i j * P i j := by
  rfl

@[simp, grind =]
theorem transportCost_apply {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (C P : Matrix ι κ R) :
    transportCost C P = ∑ i, ∑ j, C i j * P i j := by
  rfl

/-- `Matrix.transportCost C P` coincides with the standard `dotProduct` of `Function.uncurry C`
and `Function.uncurry P` on `ι × κ`. -/
theorem transportCost_eq_dotProduct_uncurry {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (C P : Matrix ι κ R) :
    transportCost C P = Function.uncurry C ⬝ᵥ Function.uncurry P := by
  rw [transportCost_apply, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Dual feasibility for the transportation LP with cost matrix `C`: row potentials `u : ι → R` and
column potentials `v : κ → R` satisfy `u i + v j ≤ C i j` for all `i` and `j`. -/
def IsTransportDualFeasible {ι κ R : Type*} [Add R] [LE R]
    (C : Matrix ι κ R) (u : ι → R) (v : κ → R) : Prop :=
  ∀ i j, u i + v j ≤ C i j

/-- Explicit definition of `Matrix.IsTransportDualFeasible`. -/
theorem isTransportDualFeasible_def {ι κ R : Type*} [Add R] [LE R]
    (C : Matrix ι κ R) (u : ι → R) (v : κ → R) :
    C.IsTransportDualFeasible u v = (∀ i j, u i + v j ≤ C i j) := by
  rfl

theorem isTransportDualFeasible_iff {ι κ R : Type*} [Add R] [LE R]
    {C : Matrix ι κ R} {u : ι → R} {v : κ → R} :
    C.IsTransportDualFeasible u v ↔ ∀ i j, u i + v j ≤ C i j :=
  Iff.rfl

/-- Standard-form LP dual feasibility for `Matrix.transportIncMatrix R ι κ` at `Sum.elim u v` is
equivalent to `Matrix.IsTransportDualFeasible C u v`. -/
theorem isDualFeasible_transportIncMatrix_iff {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [CommSemiring R] [PartialOrder R]
    {C : Matrix ι κ R} {u : ι → R} {v : κ → R} :
    LinearProgramming.IsDualFeasible (transportIncMatrix R ι κ) (Function.uncurry C)
      (Sum.elim u v) ↔ C.IsTransportDualFeasible u v := by
  rw [LinearProgramming.isDualFeasible_iff, isTransportDualFeasible_iff, Prod.forall]
  simp only [transpose_mulVec_transportIncMatrix_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Dual feasibility is invariant under opposite additive shifts `u i + b` and `v j - b`. -/
theorem IsTransportDualFeasible.shift {ι κ R : Type*} [AddCommGroup R] [LE R]
    {C : Matrix ι κ R} {u : ι → R} {v : κ → R} (h : C.IsTransportDualFeasible u v) (b : R) :
    C.IsTransportDualFeasible (fun i ↦ u i + b) (fun j ↦ v j - b) := by
  intro i j
  have hcancel : (u i + b) + (v j - b) = u i + v j := by abel
  rw [hcancel]
  exact h i j

/-- Primal optimality for the balanced transportation LP: `P` lies in `Matrix.transportPolytope s d`
and minimizes `Matrix.transportCost C` over `Matrix.transportPolytope s d`. -/
def IsTransportPrimalOptimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (s : ι → ℝ) (d : κ → ℝ) (P : Matrix ι κ ℝ) : Prop :=
  P ∈ transportPolytope s d ∧ ∀ Q ∈ transportPolytope s d, transportCost C P ≤ transportCost C Q

/-- Explicit definition of `Matrix.IsTransportPrimalOptimal`. -/
theorem isTransportPrimalOptimal_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (s : ι → ℝ) (d : κ → ℝ) (P : Matrix ι κ ℝ) :
    C.IsTransportPrimalOptimal s d P =
      (P ∈ transportPolytope s d ∧
        ∀ Q ∈ transportPolytope s d, transportCost C P ≤ transportCost C Q) := by
  rfl

theorem isTransportPrimalOptimal_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {P : Matrix ι κ ℝ} :
    C.IsTransportPrimalOptimal s d P ↔
      P ∈ transportPolytope s d ∧
        ∀ Q ∈ transportPolytope s d, transportCost C P ≤ transportCost C Q :=
  Iff.rfl

/-- An optimal transportation plan belongs to `Matrix.transportPolytope s d`. -/
theorem IsTransportPrimalOptimal.mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {P : Matrix ι κ ℝ}
    (h : C.IsTransportPrimalOptimal s d P) : P ∈ transportPolytope s d :=
  h.1

/-- An optimal transportation plan achieves cost at most that of any feasible competitor. -/
theorem IsTransportPrimalOptimal.transportCost_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {P Q : Matrix ι κ ℝ}
    (h : C.IsTransportPrimalOptimal s d P) (hQ : Q ∈ transportPolytope s d) :
    transportCost C P ≤ transportCost C Q :=
  h.2 Q hQ

/-- Standard-form LP primal optimality for `Matrix.transportIncMatrix ℝ ι κ` at `Function.uncurry P`
is equivalent to `Matrix.IsTransportPrimalOptimal C s d P`. -/
theorem isPrimalOptimal_transportIncMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ}
    {P : Matrix ι κ ℝ} :
    LinearProgramming.IsPrimalOptimal (transportIncMatrix ℝ ι κ) (Sum.elim s d)
      (Function.uncurry C) (Function.uncurry P) ↔ C.IsTransportPrimalOptimal s d P := by
  rw [LinearProgramming.isPrimalOptimal_iff, isTransportPrimalOptimal_iff,
    isPrimalFeasible_transportIncMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h x' hx' ↦ ?_⟩
  · rw [transportCost_eq_dotProduct_uncurry, transportCost_eq_dotProduct_uncurry]
    exact h (Function.uncurry Q) (isPrimalFeasible_transportIncMatrix_iff.mpr hQ)
  · let Q : Matrix ι κ ℝ := Matrix.of (Function.curry x')
    have hxQ : Function.uncurry Q = x' := Function.uncurry_curry x'
    rw [← hxQ, ← transportCost_eq_dotProduct_uncurry, ← transportCost_eq_dotProduct_uncurry]
    exact h Q (isPrimalFeasible_transportIncMatrix_iff.mp (hxQ.symm ▸ hx'))

/-- Dual optimality for the balanced transportation LP: `(u, v)` is dual feasible and maximizes the
dual objective `s ⬝ᵥ u + d ⬝ᵥ v` among all dual-feasible potential pairs. -/
def IsTransportDualOptimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (s : ι → ℝ) (d : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop :=
  C.IsTransportDualFeasible u v ∧
    ∀ (u' : ι → ℝ) (v' : κ → ℝ), C.IsTransportDualFeasible u' v' →
      s ⬝ᵥ u' + d ⬝ᵥ v' ≤ s ⬝ᵥ u + d ⬝ᵥ v

/-- Explicit definition of `Matrix.IsTransportDualOptimal`. -/
theorem isTransportDualOptimal_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (s : ι → ℝ) (d : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    C.IsTransportDualOptimal s d u v =
      (C.IsTransportDualFeasible u v ∧
        ∀ (u' : ι → ℝ) (v' : κ → ℝ), C.IsTransportDualFeasible u' v' →
          s ⬝ᵥ u' + d ⬝ᵥ v' ≤ s ⬝ᵥ u + d ⬝ᵥ v) := by
  rfl

theorem isTransportDualOptimal_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ} :
    C.IsTransportDualOptimal s d u v ↔
      C.IsTransportDualFeasible u v ∧
        ∀ (u' : ι → ℝ) (v' : κ → ℝ), C.IsTransportDualFeasible u' v' →
          s ⬝ᵥ u' + d ⬝ᵥ v' ≤ s ⬝ᵥ u + d ⬝ᵥ v :=
  Iff.rfl

/-- An optimal dual potential pair `(u, v)` is dual feasible. -/
theorem IsTransportDualOptimal.isTransportDualFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : C.IsTransportDualOptimal s d u v) : C.IsTransportDualFeasible u v :=
  h.1

/-- An optimal dual potential pair maximizes `s ⬝ᵥ u + d ⬝ᵥ v` over all dual-feasible pairs. -/
theorem IsTransportDualOptimal.dotProduct_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u u' : ι → ℝ} {v v' : κ → ℝ}
    (h : C.IsTransportDualOptimal s d u v) (h' : C.IsTransportDualFeasible u' v') :
    s ⬝ᵥ u' + d ⬝ᵥ v' ≤ s ⬝ᵥ u + d ⬝ᵥ v :=
  h.2 u' v' h'

private lemma sum_elim_dotProduct {ι κ R : Type*} [Fintype ι] [Fintype κ] [NonAssocSemiring R]
    (s u : ι → R) (d v : κ → R) :
    Sum.elim s d ⬝ᵥ Sum.elim u v = s ⬝ᵥ u + d ⬝ᵥ v := by
  simp [dotProduct]

/-- Standard-form LP dual optimality for `Matrix.transportIncMatrix ℝ ι κ` at `Sum.elim u v` is
equivalent to `Matrix.IsTransportDualOptimal C s d u v`. -/
theorem isDualOptimal_transportIncMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ}
    {u : ι → ℝ} {v : κ → ℝ} :
    LinearProgramming.IsDualOptimal (transportIncMatrix ℝ ι κ) (Sum.elim s d)
      (Function.uncurry C) (Sum.elim u v) ↔ C.IsTransportDualOptimal s d u v := by
  rw [LinearProgramming.isDualOptimal_iff, isTransportDualOptimal_iff,
    isDualFeasible_transportIncMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u' v' huv' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · rw [← sum_elim_dotProduct s u' d v', ← sum_elim_dotProduct s u d v]
    exact h (Sum.elim u' v') (isDualFeasible_transportIncMatrix_iff.mpr huv')
  · have hy_eq : Sum.elim (y' ∘ Sum.inl) (y' ∘ Sum.inr) = y' := by
      ext (i | j) <;> rfl
    rw [← hy_eq, sum_elim_dotProduct, sum_elim_dotProduct]
    exact h (y' ∘ Sum.inl) (y' ∘ Sum.inr)
      (isDualFeasible_transportIncMatrix_iff.mp (hy_eq.symm ▸ hy'))

/-- Under balanced marginals `∑ i, s i = ∑ j, d j`, the transportation dual objective
`s ⬝ᵥ u + d ⬝ᵥ v` is invariant under opposite constant shifts `u i + b` and `v j - b`. -/
theorem dotProduct_shift_add_sub_eq {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    {s : ι → R} {d : κ → R} (hmass : ∑ i, s i = ∑ j, d j)
    (u : ι → R) (v : κ → R) (b : R) :
    s ⬝ᵥ (fun i ↦ u i + b) + d ⬝ᵥ (fun j ↦ v j - b) = s ⬝ᵥ u + d ⬝ᵥ v := by
  have hu : s ⬝ᵥ (fun i ↦ u i + b) = s ⬝ᵥ u + (∑ i, s i) * b := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have hv : d ⬝ᵥ (fun j ↦ v j - b) = d ⬝ᵥ v - (∑ j, d j) * b := by
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hu, hv, hmass]
  ring

/-- Under balanced marginals `∑ i, s i = ∑ j, d j`, transportation dual optimality is invariant
under opposite constant shifts `u i + b` and `v j - b`. -/
theorem IsTransportDualOptimal.shift {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : C.IsTransportDualOptimal s d u v) (hmass : ∑ i, s i = ∑ j, d j) (b : ℝ) :
    C.IsTransportDualOptimal s d (fun i ↦ u i + b) (fun j ↦ v j - b) := by
  refine ⟨h.isTransportDualFeasible.shift b, fun u' v' huv' ↦ ?_⟩
  rw [dotProduct_shift_add_sub_eq hmass u v b]
  exact h.dotProduct_add_le huv'

/-- **Weak duality for the balanced transportation LP.** For any `P ∈ Matrix.transportPolytope s d`
and dual-feasible potentials `(u, v)`, `s ⬝ᵥ u + d ⬝ᵥ v ≤ Matrix.transportCost C P`. -/
theorem transport_weak_duality {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C P : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : P ∈ transportPolytope s d) (huv : C.IsTransportDualFeasible u v) :
    s ⬝ᵥ u + d ⬝ᵥ v ≤ transportCost C P := by
  rw [mem_transportPolytope] at hP
  have hsum : s ⬝ᵥ u + d ⬝ᵥ v = ∑ i, ∑ j, P i j * (u i + v j) := by
    simpa [dotProduct] using (hP.2.sum_sum_mul_add u v).symm
  rw [hsum, transportCost_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_comm (C i j) (P i j)]
  exact mul_le_mul_of_nonneg_left (huv i j) (hP.1 i j)

/-- **Complementary slackness characterization for the transportation LP.** For primal-feasible
`P ∈ Matrix.transportPolytope s d` and dual-feasible `(u, v)`, zero duality gap
`Matrix.transportCost C P = s ⬝ᵥ u + d ⬝ᵥ v` holds if and only if `u i + v j = C i j` on every
active arc `P i j ≠ 0`. -/
theorem transport_complementary_slackness_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C P : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : P ∈ transportPolytope s d) (huv : C.IsTransportDualFeasible u v) :
    transportCost C P = s ⬝ᵥ u + d ⬝ᵥ v ↔ ∀ i j, P i j ≠ 0 → u i + v j = C i j := by
  rw [mem_transportPolytope] at hP
  have hgap : transportCost C P - (s ⬝ᵥ u + d ⬝ᵥ v) =
      ∑ i, ∑ j, (C i j - (u i + v j)) * P i j := by
    have hsum : s ⬝ᵥ u + d ⬝ᵥ v = ∑ i, ∑ j, P i j * (u i + v j) := by
      simpa [dotProduct] using (hP.2.sum_sum_mul_add u v).symm
    rw [hsum, transportCost_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_nonneg : ∀ i j, 0 ≤ (C i j - (u i + v j)) * P i j := fun i j ↦
    mul_nonneg (sub_nonneg.mpr (huv i j)) (hP.1 i j)
  rw [← sub_eq_zero, hgap,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg i j]
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
  exact forall_congr' fun j ↦ ⟨fun h hne ↦ (h.resolve_right hne).symm,
    fun h ↦ Classical.or_iff_not_imp_right.mpr fun hne ↦ (h hne).symm⟩

/-- Complementary slackness implies zero duality gap
`Matrix.transportCost C P = s ⬝ᵥ u + d ⬝ᵥ v`. -/
theorem transportCost_eq_of_complementary_slackness {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C P : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : P ∈ transportPolytope s d) (huv : C.IsTransportDualFeasible u v)
    (hcs : ∀ i j, P i j ≠ 0 → u i + v j = C i j) :
    transportCost C P = s ⬝ᵥ u + d ⬝ᵥ v :=
  (transport_complementary_slackness_iff hP huv).mpr hcs

/-- Complementary slackness certifies primal optimality for the transportation LP. -/
theorem isTransportPrimalOptimal_of_complementary_slackness {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C P : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : P ∈ transportPolytope s d) (huv : C.IsTransportDualFeasible u v)
    (hcs : ∀ i j, P i j ≠ 0 → u i + v j = C i j) :
    C.IsTransportPrimalOptimal s d P :=
  ⟨hP, fun _ hQ ↦
    (transportCost_eq_of_complementary_slackness hP huv hcs).trans_le
      (transport_weak_duality hQ huv)⟩

/-- Complementary slackness certifies dual optimality for the transportation LP. -/
theorem isTransportDualOptimal_of_complementary_slackness {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C P : Matrix ι κ ℝ} {s : ι → ℝ} {d : κ → ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hP : P ∈ transportPolytope s d) (huv : C.IsTransportDualFeasible u v)
    (hcs : ∀ i j, P i j ≠ 0 → u i + v j = C i j) :
    C.IsTransportDualOptimal s d u v :=
  ⟨huv, fun _ _ huv' ↦
    (transport_weak_duality hP huv').trans_eq
      (transportCost_eq_of_complementary_slackness hP huv hcs)⟩

/-- Every real cost matrix `C : Matrix ι κ ℝ` with finite target index type `κ` admits a
dual-feasible potential pair `(u, v)`. -/
theorem exists_isTransportDualFeasible {ι κ : Type*} [Finite κ] (C : Matrix ι κ ℝ) :
    ∃ (u : ι → ℝ) (v : κ → ℝ), C.IsTransportDualFeasible u v := by
  let _ : Fintype κ := Fintype.ofFinite κ
  by_cases hκ : Nonempty κ
  · refine ⟨fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ C i j), 0, fun i j ↦ ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact Finset.inf'_le (fun j' ↦ C i j') (Finset.mem_univ j)
  · have hEmpty : IsEmpty κ := not_nonempty_iff.mp hκ
    exact ⟨0, 0, fun _ j ↦ hEmpty.elim j⟩

/-- **Strong LP duality and primal-dual attainment for the balanced transportation problem.** For
any real cost matrix `C` and nonnegative supply `s` and demand `d` with `∑ i, s i = ∑ j, d j`,
there exist a primal-optimal plan `P` and dual-optimal potentials `(u, v)` with equal objective
values `Matrix.transportCost C P = s ⬝ᵥ u + d ⬝ᵥ v`. -/
theorem exists_isTransportPrimalOptimal_and_isTransportDualOptimal
    {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) {s : ι → ℝ} {d : κ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    ∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
      C.IsTransportPrimalOptimal s d P ∧
      C.IsTransportDualOptimal s d u v ∧
      transportCost C P = s ⬝ᵥ u + d ⬝ᵥ v := by
  classical
  obtain ⟨P₀, hP₀⟩ := nonempty_transportPolytope_iff.mpr ⟨hs, hd, hmass⟩
  obtain ⟨u₀, v₀, huv₀⟩ := exists_isTransportDualFeasible C
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨Function.uncurry P₀, isPrimalFeasible_transportIncMatrix_iff.mpr hP₀⟩
      ⟨Sum.elim u₀ v₀, isDualFeasible_transportIncMatrix_iff.mpr huv₀⟩
  let P : Matrix ι κ ℝ := Matrix.of (Function.curry x)
  have hxP : Function.uncurry P = x := Function.uncurry_curry x
  have hy_eq : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
    ext (i | j) <;> rfl
  refine ⟨P, y ∘ Sum.inl, y ∘ Sum.inr,
    isPrimalOptimal_transportIncMatrix_iff.mp (hxP.symm ▸ hx),
    isDualOptimal_transportIncMatrix_iff.mp (hy_eq.symm ▸ hy), ?_⟩
  have hdual : (Sum.elim s d) ⬝ᵥ y = s ⬝ᵥ (y ∘ Sum.inl) + d ⬝ᵥ (y ∘ Sum.inr) := by
    rw [← sum_elim_dotProduct, hy_eq]
  rw [transportCost_eq_dotProduct_uncurry, hxP, hEq, hdual]

end TransportationDuality

/-! ### 4. Total unimodularity and Hoffman–Kruskal integer optimal attainment -/

section TotalUnimodularity

private lemma transportIncMatrix_int_eq_one_or_zero {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (r : ι ⊕ κ) (e : ι × κ) :
    transportIncMatrix ℤ ι κ r e = 1 ∨ transportIncMatrix ℤ ι κ r e = 0 := by
  rcases r with i | j
  · by_cases h : e.1 = i <;> simp [h]
  · by_cases h : e.2 = j <;> simp [h]

private lemma row_eq_of_transportIncMatrix_ne_zero {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {r : ι ⊕ κ} {e : ι × κ} (h : transportIncMatrix ℤ ι κ r e ≠ 0) :
    r = Sum.inl e.1 ∨ r = Sum.inr e.2 := by
  rcases r with i | j
  · by_cases hi : e.1 = i
    · exact Or.inl (congrArg Sum.inl hi.symm)
    · simp [hi] at h
  · by_cases hj : e.2 = j
    · exact Or.inr (congrArg Sum.inr hj.symm)
    · simp [hj] at h

/-- **Total unimodularity of the transportation incidence matrix.** For any source and target types
`ι` and `κ` (finite or infinite) and any commutative ring `R`, `Matrix.transportIncMatrix R ι κ` is
totally unimodular. -/
theorem isTotallyUnimodular_transportIncMatrix (R : Type*) [CommRing R] (ι κ : Type*)
    [DecidableEq ι] [DecidableEq κ] :
    (transportIncMatrix R ι κ).IsTotallyUnimodular := by
  have hmap : (transportIncMatrix ℤ ι κ).map (Int.castRingHom R) = transportIncMatrix R ι κ :=
    map_intCast_transportIncMatrix R ι κ
  rw [← hmap]
  refine isTotallyUnimodular_map_intCast_of_row_bipartition R
    (fun r e ↦ ?_) (fun e r₁ r₂ r₃ h1 h2 h3 ↦ ?_) (Set.range Sum.inl)
    (fun e r₁ r₂ hne h1 heq ↦ ?_) (fun e r₁ r₂ _ h1 hopp ↦ ?_)
  · rcases transportIncMatrix_int_eq_one_or_zero r e with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  · rcases row_eq_of_transportIncMatrix_ne_zero h1 with rfl | rfl <;>
      rcases row_eq_of_transportIncMatrix_ne_zero h2 with rfl | rfl <;>
      rcases row_eq_of_transportIncMatrix_ne_zero h3 with rfl | rfl <;> simp
  · have h2 : transportIncMatrix ℤ ι κ r₂ e ≠ 0 := heq ▸ h1
    rcases row_eq_of_transportIncMatrix_ne_zero h1 with rfl | rfl <;>
      rcases row_eq_of_transportIncMatrix_ne_zero h2 with rfl | rfl
    · exact absurd rfl hne
    · simp
    · simp
    · exact absurd rfl hne
  · exfalso
    have h1_one : transportIncMatrix ℤ ι κ r₁ e = 1 :=
      (transportIncMatrix_int_eq_one_or_zero r₁ e).resolve_right h1
    rcases transportIncMatrix_int_eq_one_or_zero r₂ e with h2 | h2 <;> omega

private lemma uncurry_transportPolytope_int_eq_box_inter {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (s : ι → ℤ) (d : κ → ℤ) :
    ((fun (P : Matrix ι κ ℝ) (e : ι × κ) ↦ P e.1 e.2) ''
      transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) =
      {x : ι × κ → ℝ |
        (fun _ : ι × κ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧
        x ≤ (fun _ : ι × κ ↦ ((∑ i : ι, |s i| : ℤ) : ℝ)) ∧
        (fun r : ι ⊕ κ ↦ ((Sum.elim s d r : ℤ) : ℝ)) ≤
          (transportIncMatrix ℤ ι κ).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (transportIncMatrix ℤ ι κ).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
          (fun r : ι ⊕ κ ↦ ((Sum.elim s d r : ℤ) : ℝ))} := by
  ext x
  rw [Set.mem_image, Set.mem_ofPred_eq, map_intCast_transportIncMatrix]
  have hcast_elim : (fun r : ι ⊕ κ ↦ ((Sum.elim s d r : ℤ) : ℝ)) =
      Sum.elim (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ)) := by
    ext (i | j) <;> rfl
  rw [hcast_elim]
  constructor
  · rintro ⟨P, hP, rfl⟩
    have hfeas : LinearProgramming.IsPrimalFeasible (transportIncMatrix ℝ ι κ)
        (Sum.elim (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) (fun e ↦ P e.1 e.2) :=
      isPrimalFeasible_transportIncMatrix_iff.mpr hP
    rw [mem_transportPolytope] at hP
    refine ⟨fun e ↦ by simpa using hP.1 e.1 e.2, fun e ↦ ?_,
      hfeas.mulVec_eq.symm.le, hfeas.mulVec_eq.le⟩
    have hle_s : P e.1 e.2 ≤ (s e.1 : ℝ) := (hP.2.apply_le hP.1 e.1 e.2).1
    have hs_le_abs : (s e.1 : ℝ) ≤ ((|s e.1| : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      exact le_abs_self (s e.1 : ℝ)
    have habs_le_sum : ((|s e.1| : ℤ) : ℝ) ≤ ((∑ i : ι, |s i| : ℤ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun i _ ↦ abs_nonneg (s i)) (Finset.mem_univ e.1)
    exact hle_s.trans (hs_le_abs.trans habs_le_sum)
  · rintro ⟨h0, _, hle1, hle2⟩
    let P : Matrix ι κ ℝ := Matrix.of (Function.curry x)
    have hxP : (fun e : ι × κ ↦ P e.1 e.2) = x := Function.uncurry_curry x
    refine ⟨P, isPrimalFeasible_transportIncMatrix_iff.mp ?_, hxP⟩
    change LinearProgramming.IsPrimalFeasible (transportIncMatrix ℝ ι κ)
      (Sum.elim (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) (fun e ↦ P e.1 e.2)
    rw [hxP, LinearProgramming.isPrimalFeasible_iff]
    exact ⟨le_antisymm hle2 hle1, fun e ↦ by simpa using h0 e⟩

/-- **Hoffman–Kruskal extreme-point integrality for the transport polytope.** For integer marginals
`s : ι → ℤ` and `d : κ → ℤ`, every extreme point of the uncurried transport polytope belongs to
`intPoints (ι × κ)`. -/
theorem extremePoints_transportPolytope_int_subset {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (d : κ → ℤ) :
    Set.extremePoints ℝ
      ((fun (P : Matrix ι κ ℝ) (e : ι × κ) ↦ P e.1 e.2) ''
        transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) ⊆
      intPoints (ι × κ) := by
  classical
  rw [uncurry_transportPolytope_int_eq_box_inter]
  exact (isTotallyUnimodular_transportIncMatrix ℤ ι κ).extremePoints_box_inter_subset_intPoints
    (fun _ ↦ 0) (fun _ ↦ ∑ i : ι, |s i|) (Sum.elim s d) (Sum.elim s d)

/-- Every matrix extreme point of `Matrix.transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))`
for integer marginals `s : ι → ℤ` and `d : κ → ℤ` is the cast of an entrywise nonnegative integer
matrix `Q : Matrix ι κ ℤ`. -/
theorem exists_int_matrix_of_mem_extremePoints_transportPolytope {ι κ : Type*}
    [Fintype ι] [Fintype κ] {s : ι → ℤ} {d : κ → ℤ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Set.extremePoints ℝ
      (transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ)))) :
    ∃ Q : Matrix ι κ ℤ, (∀ i j, 0 ≤ Q i j) ∧ P = Q.map (Int.cast : ℤ → ℝ) := by
  let e : Matrix ι κ ℝ ≃ₗ[ℝ] (ι × κ → ℝ) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun x ↦ Matrix.of (Function.curry x)
      left_inv := fun M ↦ by ext i j; rfl
      right_inv := Function.uncurry_curry
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hex : e P ∈ Set.extremePoints ℝ
      ((fun (M : Matrix ι κ ℝ) (p : ι × κ) ↦ M p.1 p.2) ''
        transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) := by
    rw [mem_extremePoints_iff_left] at hP ⊢
    refine ⟨⟨P, hP.1, rfl⟩, ?_⟩
    rintro x₁ ⟨P₁, hP₁, rfl⟩ x₂ ⟨P₂, hP₂, rfl⟩ hseg
    have hseg' : P ∈ openSegment ℝ P₁ P₂ := by
      rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
      refine ⟨a, b, ha, hb, hab, e.injective ?_⟩
      rw [map_add, map_smul, map_smul]
      exact heq
    exact congrArg e (hP.2 P₁ hP₁ P₂ hP₂ hseg')
  have hint : e P ∈ intPoints (ι × κ) :=
    extremePoints_transportPolytope_int_subset s d hex
  rw [mem_intPoints_iff_floor_eq] at hint
  have hP0 : ∀ i j, 0 ≤ P i j := (mem_transportPolytope.mp hP.1).1
  refine ⟨Matrix.of fun i j ↦ ⌊P i j⌋, fun i j ↦ Int.floor_nonneg.mpr (hP0 i j), ?_⟩
  ext i j
  exact (hint (i, j)).symm

/-- **Integer-hull exactness for the transport polytope.** For integer marginals `s : ι → ℤ` and
`d : κ → ℤ`, the integer hull of the uncurried transport polytope equals the polytope itself. -/
theorem integerHull_transportPolytope_int_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℤ) (d : κ → ℤ) :
    integerHull
      ((fun (P : Matrix ι κ ℝ) (e : ι × κ) ↦ P e.1 e.2) ''
        transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) =
      ((fun (P : Matrix ι κ ℝ) (e : ι × κ) ↦ P e.1 e.2) ''
        transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))) := by
  classical
  rw [uncurry_transportPolytope_int_eq_box_inter]
  exact (isTotallyUnimodular_transportIncMatrix ℤ ι κ).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ ∑ i : ι, |s i|) (Sum.elim s d) (Sum.elim s d)

/-- **Integer optimal attainment for the balanced transportation LP.** Given any real cost matrix
`C : Matrix ι κ ℝ` and entrywise nonnegative integer supply `s : ι → ℤ` and demand `d : κ → ℤ` of
equal total mass `∑ i, s i = ∑ j, d j`, there exists an entrywise nonnegative integer plan
`P : Matrix ι κ ℤ` whose real cast `P.map Int.cast` is primal optimal in
`Matrix.transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))`. -/
theorem exists_int_isTransportPrimalOptimal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {s : ι → ℤ} {d : κ → ℤ}
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j) :
    ∃ P : Matrix ι κ ℤ, (∀ i j, 0 ≤ P i j) ∧
      C.IsTransportPrimalOptimal (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))
        (P.map (Int.cast : ℤ → ℝ)) := by
  have hsR : ∀ i, 0 ≤ (s i : ℝ) := fun i ↦ by exact_mod_cast hs i
  have hdR : ∀ j, 0 ≤ (d j : ℝ) := fun j ↦ by exact_mod_cast hd j
  have hmassR : ∑ i, (s i : ℝ) = ∑ j, (d j : ℝ) := by
    exact_mod_cast hmass
  obtain ⟨Pstar, _, _, hPstar, -, -⟩ :=
    exists_isTransportPrimalOptimal_and_isTransportDualOptimal C hsR hdR hmassR
  let S : Set (ι × κ → ℝ) :=
    (fun (M : Matrix ι κ ℝ) (e : ι × κ) ↦ M e.1 e.2) ''
      transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))
  let opt : ℝ := transportCost C Pstar
  have hexists_int : ∃ z ∈ S ∩ intPoints (ι × κ), Function.uncurry C ⬝ᵥ z ≤ opt := by
    by_contra! hgt
    let H : Set (ι × κ → ℝ) := {x | opt < Function.uncurry C ⬝ᵥ x}
    have hH : Convex ℝ H := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * opt < a * (Function.uncurry C ⬝ᵥ x₁) := mul_lt_mul_of_pos_left hx₁ hapos
        have h2 : b * opt ≤ b * (Function.uncurry C ⬝ᵥ x₂) := mul_le_mul_of_nonneg_left hx₂.le hb
        linarith [show a * opt + b * opt = opt by linear_combination opt * hab]
    have hmemS : (fun e : ι × κ ↦ Pstar e.1 e.2) ∈ convexHull ℝ (S ∩ intPoints (ι × κ)) := by
      rw [← integerHull_def, integerHull_transportPolytope_int_eq]
      exact ⟨Pstar, hPstar.mem_transportPolytope, rfl⟩
    have hsubH : S ∩ intPoints (ι × κ) ⊆ H := fun z hz ↦ hgt z hz
    have hmemH : (fun e : ι × κ ↦ Pstar e.1 e.2) ∈ H := convexHull_min hsubH hH hmemS
    rw [Set.mem_ofPred_eq] at hmemH
    have heq : Function.uncurry C ⬝ᵥ (fun e : ι × κ ↦ Pstar e.1 e.2) = opt :=
      (transportCost_eq_dotProduct_uncurry C Pstar).symm
    rw [heq] at hmemH
    exact lt_irrefl opt hmemH
  obtain ⟨z, ⟨⟨Q, hQ, rfl⟩, hz_int⟩, hz_le⟩ := hexists_int
  rw [mem_intPoints_iff_floor_eq] at hz_int
  have hQ0 : ∀ i j, 0 ≤ Q i j := (mem_transportPolytope.mp hQ).1
  refine ⟨Matrix.of fun i j ↦ ⌊Q i j⌋, fun i j ↦ Int.floor_nonneg.mpr (hQ0 i j), ?_⟩
  have hQ_eq : (Matrix.of fun i j ↦ ⌊Q i j⌋).map (Int.cast : ℤ → ℝ) = Q := by
    ext i j
    exact hz_int (i, j)
  rw [hQ_eq]
  refine ⟨hQ, fun R hR ↦ ?_⟩
  calc
    transportCost C Q = Function.uncurry C ⬝ᵥ Function.uncurry Q :=
      transportCost_eq_dotProduct_uncurry C Q
    _ ≤ opt := hz_le
    _ ≤ transportCost C R := hPstar.transportCost_le hR

end TotalUnimodularity

/-! ### 5. Monge cost matrices and submodularity -/

section Monge

/-- A matrix `C : Matrix ι κ K` is a **Monge matrix** if `C i j + C i' j' ≤ C i j' + C i' j` for
all `i < i'` and `j < j'`. -/
def IsMonge {ι κ K : Type*} [LT ι] [LT κ] [Add K] [LE K] (C : Matrix ι κ K) : Prop :=
  ∀ ⦃i i' : ι⦄ ⦃j j' : κ⦄, i < i' → j < j' → C i j + C i' j' ≤ C i j' + C i' j

/-- Explicit definition of `Matrix.IsMonge`. -/
theorem isMonge_def {ι κ K : Type*} [LT ι] [LT κ] [Add K] [LE K] (C : Matrix ι κ K) :
    C.IsMonge =
      (∀ ⦃i i' : ι⦄ ⦃j j' : κ⦄, i < i' → j < j' → C i j + C i' j' ≤ C i j' + C i' j) := by
  rfl

theorem isMonge_iff {ι κ K : Type*} [LT ι] [LT κ] [Add K] [LE K] {C : Matrix ι κ K} :
    C.IsMonge ↔
      ∀ ⦃i i' : ι⦄ ⦃j j' : κ⦄, i < i' → j < j' → C i j + C i' j' ≤ C i j' + C i' j :=
  Iff.rfl

/-- Pointwise sums of Monge matrices are Monge. -/
theorem IsMonge.add {ι κ K : Type*} [LT ι] [LT κ] [AddCommMonoid K] [Preorder K]
    [IsOrderedAddMonoid K] {C D : Matrix ι κ K} (hC : C.IsMonge) (hD : D.IsMonge) :
    (C + D).IsMonge := by
  intro i i' j j' hi hj
  calc
    (C + D) i j + (C + D) i' j' = (C i j + C i' j') + (D i j + D i' j') := add_add_add_comm ..
    _ ≤ (C i j' + C i' j) + (D i j' + D i' j) := add_le_add (hC hi hj) (hD hi hj)
    _ = (C + D) i j' + (C + D) i' j := add_add_add_comm ..

/-- Nonnegative scalar multiples of Monge matrices are Monge. -/
theorem IsMonge.smul {ι κ R K : Type*} [LT ι] [LT κ] [MonoidWithZero R] [Preorder R]
    [AddCommMonoid K] [Preorder K] [DistribMulAction R K] [PosSMulMono R K] {c : R} (hc : 0 ≤ c)
    {C : Matrix ι κ K} (hC : C.IsMonge) : (c • C).IsMonge := by
  intro i i' j j' hi hj
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, ← smul_add,
    ← smul_add]
  exact smul_le_smul_of_nonneg_left (hC hi hj) hc

/-- The transpose of a Monge matrix is Monge. -/
theorem IsMonge.transpose {ι κ K : Type*} [LT ι] [LT κ] [AddCommSemigroup K] [LE K]
    {C : Matrix ι κ K} (hC : C.IsMonge) : Cᵀ.IsMonge := by
  intro j j' i i' hj hi
  simpa [transpose_apply, add_comm] using hC hi hj

/-- **Equivalence between Monge matrices and submodularity on the product lattice.** Over linear
orders `ι` and `κ`, `C : Matrix ι κ K` is a Monge matrix if and only if `Function.uncurry C` is
submodular (`TauCeti.IsSubmodular`) on `ι × κ`. -/
theorem isMonge_iff_isSubmodular_uncurry {ι κ K : Type*} [LinearOrder ι] [LinearOrder κ]
    [AddCommMonoid K] [Preorder K] (C : Matrix ι κ K) :
    C.IsMonge ↔ TauCeti.IsSubmodular (Function.uncurry C) := by
  rw [isMonge_iff, TauCeti.isSubmodular_def]
  constructor
  · rintro hC ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    change C (i₁ ⊔ i₂) (j₁ ⊔ j₂) + C (i₁ ⊓ i₂) (j₁ ⊓ j₂) ≤ C i₁ j₁ + C i₂ j₂
    rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
    · rw [sup_eq_right.mpr hi, inf_eq_left.mpr hi, sup_eq_right.mpr hj, inf_eq_left.mpr hj,
        add_comm (C i₂ j₂) (C i₁ j₁)]
    · rw [sup_eq_right.mpr hi, inf_eq_left.mpr hi, sup_eq_left.mpr hj, inf_eq_right.mpr hj]
      rcases eq_or_lt_of_le hi with rfl | hi'
      · rw [add_comm (C i₁ j₁) (C i₁ j₂)]
      · rcases eq_or_lt_of_le hj with rfl | hj'
        · rw [add_comm (C i₂ j₂) (C i₁ j₂)]
        · rw [add_comm (C i₂ j₁) (C i₁ j₂)]
          exact hC hi' hj'
    · rw [sup_eq_left.mpr hi, inf_eq_right.mpr hi, sup_eq_right.mpr hj, inf_eq_left.mpr hj]
      rcases eq_or_lt_of_le hi with rfl | hi'
      · rw [add_comm (C i₂ j₂) (C i₂ j₁)]
      · rcases eq_or_lt_of_le hj with rfl | hj'
        · rw [add_comm (C i₁ j₁) (C i₂ j₁)]
        · simpa [add_comm] using hC hi' hj'
    · rw [sup_eq_left.mpr hi, inf_eq_right.mpr hi, sup_eq_left.mpr hj, inf_eq_right.mpr hj]
  · intro hf i i' j j' hi hj
    have h := hf (i, j') (i', j)
    change C (i ⊔ i') (j' ⊔ j) + C (i ⊓ i') (j' ⊓ j) ≤ C i j' + C i' j at h
    rw [sup_eq_right.mpr hi.le, inf_eq_left.mpr hi.le, sup_eq_left.mpr hj.le,
      inf_eq_right.mpr hj.le, add_comm] at h
    exact h

private lemma monotone_fin_of_step {n : ℕ} {K : Type*} [Preorder K] {f : Fin n → K}
    (hstep : ∀ (k : Fin n) (hk : k.val + 1 < n), f k ≤ f ⟨k.val + 1, hk⟩) :
    Monotone f := by
  intro a b hab
  suffices ∀ (d : ℕ) (hd : a.val + d = b.val), f a ≤ f b from
    this (b.val - a.val) (Nat.add_sub_of_le hab)
  intro d
  induction d generalizing b with
  | zero =>
    intro hd
    have hab_eq : a = b := Fin.ext (by omega)
    exact hab_eq ▸ le_rfl
  | succ d ih =>
    intro hd
    have hmid_lt : a.val + d < n := by omega
    let mid : Fin n := ⟨a.val + d, hmid_lt⟩
    have ha_le_mid : a ≤ mid := Nat.le_add_right a.val d
    have hsucc_lt : mid.val + 1 < n := by
      dsimp [mid]
      omega
    have hb_eq : (⟨mid.val + 1, hsucc_lt⟩ : Fin n) = b := Fin.ext (by dsimp [mid]; omega)
    exact (ih ha_le_mid rfl).trans (hb_eq ▸ hstep mid hsucc_lt)

/-- **Adjacent `2 × 2` minor characterization of finite Monge matrices.** A matrix
`C : Matrix (Fin p) (Fin q) K` with values in an ordered additive commutative group is Monge if and
only if every adjacent `2 × 2` block `(i, i + 1) × (j, j + 1)` satisfies the Monge inequality. -/
theorem isMonge_fin_iff_adjacent {p q : ℕ} {K : Type*} [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] (C : Matrix (Fin p) (Fin q) K) :
    C.IsMonge ↔
      ∀ (i : Fin p) (hi : i.val + 1 < p) (j : Fin q) (hj : j.val + 1 < q),
        C i j + C ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ ≤
          C i ⟨j.val + 1, hj⟩ + C ⟨i.val + 1, hi⟩ j := by
  constructor
  · intro hC i hi j hj
    exact hC (show i < ⟨i.val + 1, hi⟩ from Nat.lt_succ_self i.val)
      (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self j.val)
  · intro hadj i i' j j' hi hj
    have hrow_step : ∀ (k : Fin q) (hk : k.val + 1 < q),
        C i k - C i' k ≤ C i ⟨k.val + 1, hk⟩ - C i' ⟨k.val + 1, hk⟩ := by
      intro k hk
      have hmono_col : Monotone (fun r : Fin p ↦ C r k - C r ⟨k.val + 1, hk⟩) := by
        refine monotone_fin_of_step fun r hr ↦ ?_
        have h := hadj r hr k hk
        rw [sub_le_sub_iff, add_comm (C ⟨r.val + 1, hr⟩ k)]
        exact h
      have hle : C i k - C i ⟨k.val + 1, hk⟩ ≤ C i' k - C i' ⟨k.val + 1, hk⟩ :=
        hmono_col hi.le
      rw [sub_le_sub_iff] at hle ⊢
      rw [add_comm (C i ⟨k.val + 1, hk⟩)]
      exact hle
    have hmono_row : Monotone (fun k : Fin q ↦ C i k - C i' k) :=
      monotone_fin_of_step hrow_step
    have hfinal : C i j - C i' j ≤ C i j' - C i' j' := hmono_row hj.le
    rw [sub_le_sub_iff] at hfinal
    exact hfinal

/-- Outer-product cost matrices `C i j = a i * b j` formed from an antitone sequence `a` and a
monotone sequence `b` over an ordered commutative ring are Monge. -/
theorem isMonge_of_antitone_monotone_mul {ι κ R : Type*} [Preorder ι] [Preorder κ]
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {a : ι → R} {b : κ → R}
    (ha : Antitone a) (hb : Monotone b) :
    (Matrix.of fun i j ↦ a i * b j).IsMonge := by
  intro i i' j j' hi hj
  simp only [of_apply]
  have hprod : 0 ≤ (a i - a i') * (b j' - b j) :=
    mul_nonneg (sub_nonneg.mpr (ha hi.le)) (sub_nonneg.mpr (hb hj.le))
  have hid : (a i * b j' + a i' * b j) - (a i * b j + a i' * b j') =
      (a i - a i') * (b j' - b j) := by ring
  exact sub_nonneg.mp (hid ▸ hprod)

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2 × Fin 2` -/

/-- Non-degenerate `Fin 2 × Fin 2` witness exhibiting a Monge cost matrix `C` with distinct positive
entries, integer supply `s = (2, 3)` and demand `d = (1, 4)`, an explicit integer primal-optimal
plan `P`, and explicit dual-optimal potentials `(u, v)` attaining equal cost `12`. -/
theorem exists_fin_two_transport_optimal_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (s d : Fin 2 → ℤ) (P : Matrix (Fin 2) (Fin 2) ℤ)
      (u v : Fin 2 → ℝ),
      C.IsMonge ∧
      (∀ i, 0 < s i) ∧ (∀ j, 0 < d j) ∧ ∑ i, s i = ∑ j, d j ∧
      (∀ i j, 0 ≤ P i j) ∧
      C.IsTransportPrimalOptimal (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ))
        (P.map (Int.cast : ℤ → ℝ)) ∧
      C.IsTransportDualOptimal (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ)) u v ∧
      transportCost C (P.map (Int.cast : ℤ → ℝ)) = 12 := by
  let a : Fin 2 → ℝ := fun i ↦ 2 - (i.val : ℝ)
  let b : Fin 2 → ℝ := fun j ↦ (j.val : ℝ) + 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ a i * b j
  let s : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 3
  let d : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 4
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 0 then 0 else 3
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let v : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 2
  have ha : Antitone a := fun i i' hii' ↦ by
    dsimp [a]
    have hle : (i.val : ℝ) ≤ (i'.val : ℝ) := Nat.cast_le.mpr hii'
    linarith
  have hb : Monotone b := fun j j' hjj' ↦ by
    dsimp [b]
    have hle : (j.val : ℝ) ≤ (j'.val : ℝ) := Nat.cast_le.mpr hjj'
    linarith
  have hPmem : P.map (Int.cast : ℤ → ℝ) ∈
      transportPolytope (fun i ↦ (s i : ℝ)) (fun j ↦ (d j : ℝ)) := by
    rw [mem_transportPolytope, hasMarginals_def]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [P]
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, P, s]
    · intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, P, d]
  have huv : C.IsTransportDualFeasible u v := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [C, a, b, u, v]
  have hcs : ∀ i j, (P.map (Int.cast : ℤ → ℝ)) i j ≠ 0 → u i + v j = C i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [P, C, a, b, u, v]
  refine ⟨C, s, d, P, u, v, isMonge_of_antitone_monotone_mul ha hb, ?_, ?_, ?_, ?_,
    isTransportPrimalOptimal_of_complementary_slackness hPmem huv hcs,
    isTransportDualOptimal_of_complementary_slackness hPmem huv hcs, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · norm_num [transportCost_apply, Fin.sum_univ_two, C, a, b, P]

/-- Non-degenerate `Fin 2 × Fin 2` separation between a strictly Monge outer-product matrix
(antitone times monotone) and a non-Monge outer-product matrix (monotone times monotone, showing
sharpness of the opposite-monotonicity hypothesis in `Matrix.isMonge_of_antitone_monotone_mul`). -/
theorem exists_fin_two_isMonge_and_not_isMonge :
    ∃ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℝ,
      C₁.IsMonge ∧ C₁ 0 0 + C₁ 1 1 < C₁ 0 1 + C₁ 1 0 ∧ ¬ C₂.IsMonge := by
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (2 - (i.val : ℝ)) * ((j.val : ℝ) + 1)
  let C₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)
  have ha : Antitone (fun i : Fin 2 ↦ 2 - (i.val : ℝ)) := fun i i' hii' ↦ by
    have hle : (i.val : ℝ) ≤ (i'.val : ℝ) := Nat.cast_le.mpr hii'
    linarith
  have hb : Monotone (fun j : Fin 2 ↦ (j.val : ℝ) + 1) := fun j j' hjj' ↦ by
    have hle : (j.val : ℝ) ≤ (j'.val : ℝ) := Nat.cast_le.mpr hjj'
    linarith
  refine ⟨C₁, C₂, isMonge_of_antitone_monotone_mul ha hb, ?_, ?_⟩
  · norm_num [C₁]
  · intro hC₂
    have h := hC₂ (show (0 : Fin 2) < 1 by decide) (show (0 : Fin 2) < 1 by decide)
    norm_num [C₂] at h

end Monge

end Matrix
