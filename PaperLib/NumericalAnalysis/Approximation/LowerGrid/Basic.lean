module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Multivariate Lower-Set Polynomial Interpolation: Algebraic Theory

This module develops the algebraic and combinatorial theory of multivariate polynomial
interpolation on finite lower-set grids in `ℝ^d`, including rectangular coordinate boxes,
univariate and tensor-product Lagrange bases, tensor-product box and hierarchical increment
operators, the Dyn–Floater tensor-prefix combination formula, unisolvency, and the staircase
maximal-box inclusion–exclusion representation.

## Main declarations

* `LowerGrid.IsLowerFinset`, `LowerGrid.boxFinset`, `LowerGrid.coordPrefixLen`,
  `LowerGrid.card_eq_prod_coordPrefixLen_iff`, and `LowerGrid.lowerGrid`: finite lower index sets
  in `Fin d → ℕ`, coordinate boxes `B(a)`, maximal coordinate prefix lengths, and lower grids.
* `LowerGrid.polySpace`: the downward-closed multivariate polynomial space `Π_A`.
* `LowerGrid.univariateLagrangeBasis` and `LowerGrid.tensorLagrangeBasis`: univariate prefix and
  tensor-product Lagrange basis polynomials.
* `LowerGrid.boxInterpPoly`, `LowerGrid.deltaInterpPoly`, `LowerGrid.combCoeff`, and
  `LowerGrid.lowerInterpPoly`: tensor-product box interpolation `J(a)`, hierarchical increments
  `Δ(μ)`, Dyn–Floater combination coefficients `c_A(ν)`, combination identity
  `LowerGrid.lowerInterpPoly_eq_combSum`, and unisolvency `LowerGrid.lowerInterpPoly_unique`.
* `LowerGrid.maximalElements`, `LowerGrid.biUnion_maximalElements_boxFinset`,
  `LowerGrid.combCoeff_eq_sum_maximalElements`, `LowerGrid.combCoeff_ne_zero_mem_intersections`,
  and `LowerGrid.lowerInterpPoly_eq_staircaseSum`: maximal-box staircase decomposition, collected
  box coefficient inclusion–exclusion formula, and staircase interpolation identity.
-/

public section

open scoped Polynomial

namespace LowerGrid

/-! ### 1. Finite lower sets, rectangular boxes, and lower grids -/

/-- A finite set `A ⊆ Fin d → ℕ` is a lower set if it is downward closed under the coordinatewise
order. -/
def IsLowerFinset {d : ℕ} (A : Finset (Fin d → ℕ)) : Prop :=
  IsLowerSet (A : Set (Fin d → ℕ))

/-- Definitional unfolding of `LowerGrid.IsLowerFinset`. -/
theorem isLowerFinset_def {d : ℕ} (A : Finset (Fin d → ℕ)) :
    IsLowerFinset A ↔ IsLowerSet (A : Set (Fin d → ℕ)) := by rfl

@[simp, grind =]
theorem isLowerFinset_iff {d : ℕ} (A : Finset (Fin d → ℕ)) :
    IsLowerFinset A ↔ ∀ ν ∈ A, ∀ μ, μ ≤ ν → μ ∈ A :=
  ⟨fun hA _ hν _ hμ ↦ hA hμ hν, fun h _ _ hμ hν ↦ h _ hν _ hμ⟩

/-- Downward closure of a finite lower set. -/
theorem IsLowerFinset.mem_of_le {d : ℕ} {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    {ν μ : Fin d → ℕ} (hν : ν ∈ A) (hμ : μ ≤ ν) : μ ∈ A :=
  (isLowerFinset_iff A).mp hA ν hν μ hμ

/-- Every nonempty finite lower set contains the zero multi-index. -/
theorem IsLowerFinset.zero_mem_of_nonempty {d : ℕ} {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    (hne : A.Nonempty) : (0 : Fin d → ℕ) ∈ A :=
  let ⟨_, hν⟩ := hne; hA.mem_of_le hν fun _ ↦ Nat.zero_le _

/-- The rectangular index box `B(a) = ∏ i, {0, ..., a i - 1}` in `Fin d → ℕ`. -/
def boxFinset {d : ℕ} (a : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (a i)

/-- Definitional unfolding of `LowerGrid.boxFinset`. -/
theorem boxFinset_def {d : ℕ} (a : Fin d → ℕ) :
    boxFinset a = Fintype.piFinset fun i ↦ Finset.range (a i) := by rfl

@[simp, grind =]
theorem mem_boxFinset {d : ℕ} {a : Fin d → ℕ} {ν : Fin d → ℕ} :
    ν ∈ boxFinset a ↔ ∀ i, ν i < a i := by simp [boxFinset_def]

@[simp, grind =]
theorem card_boxFinset {d : ℕ} (a : Fin d → ℕ) :
    (boxFinset a).card = ∏ i : Fin d, a i := by simp [boxFinset_def]

/-- Positive witness: every rectangular index box `boxFinset a` is a lower finset. -/
theorem isLowerFinset_boxFinset {d : ℕ} (a : Fin d → ℕ) : IsLowerFinset (boxFinset a) :=
  (isLowerFinset_iff _).mpr fun _ hν _ hμ ↦
    mem_boxFinset.mpr fun i ↦ lt_of_le_of_lt (hμ i) (mem_boxFinset.mp hν i)

/-- Negative witness: for `d ≥ 1`, the singleton `{fun _ ↦ 1}` is not a lower finset. -/
theorem not_isLowerFinset_singleton_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsLowerFinset ({fun _ : Fin d ↦ (1 : ℕ)} : Finset (Fin d → ℕ)) := by
  rw [isLowerFinset_iff]; push Not
  exact ⟨fun _ ↦ 1, Finset.mem_singleton_self _, 0, fun _ ↦ Nat.zero_le 1, fun h0 ↦
    Nat.zero_ne_one (congr_fun (Finset.mem_singleton.mp h0) ⟨0, hd⟩)⟩

/-- If `ν` lies in a lower finset `A`, then the box `B(ν + 1)` is contained in `A`. -/
theorem boxFinset_subset_of_mem {d : ℕ} {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    {ν : Fin d → ℕ} (hν : ν ∈ A) : boxFinset (fun i ↦ ν i + 1) ⊆ A := fun _ hμ ↦
  hA.mem_of_le hν fun i ↦ Nat.lt_succ_iff.mp (mem_boxFinset.mp hμ i)

/-- For every `ν` in a lower finset `A`, the box volume `∏ i, (ν i + 1)` is at most `A.card`. -/
theorem prod_succ_le_card_of_mem {d : ℕ} {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    {ν : Fin d → ℕ} (hν : ν ∈ A) : ∏ i : Fin d, (ν i + 1) ≤ A.card :=
  (card_boxFinset _).symm.le.trans (Finset.card_le_card (boxFinset_subset_of_mem hA hν))

/-- If some coordinate length `a i` is zero, then `boxFinset a` is empty. -/
theorem boxFinset_eq_empty_of_exists_zero {d : ℕ} {a : Fin d → ℕ} (h0 : ∃ i, a i = 0) :
    boxFinset a = ∅ :=
  let ⟨i, hi⟩ := h0
  Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ by have := mem_boxFinset.mp hν i; omega

/-- Maximal coordinate prefix length `n_i = 1 + max_{ν ∈ A} ν_i` for a nonempty finset `A`. -/
def coordPrefixLen {d : ℕ} (A : Finset (Fin d → ℕ)) (hA : A.Nonempty) (i : Fin d) : ℕ :=
  1 + A.sup' hA fun ν ↦ ν i

/-- Definitional unfolding of `LowerGrid.coordPrefixLen`. -/
theorem coordPrefixLen_def {d : ℕ} (A : Finset (Fin d → ℕ)) (hA : A.Nonempty) (i : Fin d) :
    coordPrefixLen A hA i = 1 + A.sup' hA (fun ν ↦ ν i) := by rfl

/-- Every nonempty finset `A` is contained in the box defined by its coordinate prefix lengths. -/
theorem subset_boxFinset_coordPrefixLen {d : ℕ} (A : Finset (Fin d → ℕ)) (hA : A.Nonempty) :
    A ⊆ boxFinset (coordPrefixLen A hA) := fun _ hν ↦
  mem_boxFinset.mpr fun i ↦ by
    rw [coordPrefixLen_def, add_comm]; exact Nat.lt_succ_of_le (Finset.le_sup' (fun μ ↦ μ i) hν)

/-- The cardinality of a nonempty finset `A` is bounded by the product of its coordinate prefix
lengths. -/
theorem card_le_prod_coordPrefixLen {d : ℕ} (A : Finset (Fin d → ℕ)) (hA : A.Nonempty) :
    A.card ≤ ∏ i : Fin d, coordPrefixLen A hA i :=
  (Finset.card_le_card (subset_boxFinset_coordPrefixLen A hA)).trans_eq (card_boxFinset _)

/-- A nonempty finset `A` attains the full box cardinality `∏ i, coordPrefixLen A hA i` if and only
if `A = boxFinset (coordPrefixLen A hA)`. -/
theorem card_eq_prod_coordPrefixLen_iff {d : ℕ} (A : Finset (Fin d → ℕ)) (hA : A.Nonempty) :
    A.card = ∏ i : Fin d, coordPrefixLen A hA i ↔ A = boxFinset (coordPrefixLen A hA) :=
  ⟨fun hcard ↦ Finset.eq_of_subset_of_card_le (subset_boxFinset_coordPrefixLen A hA)
    (by rw [card_boxFinset, hcard]),
    fun hEq ↦ by rw [← card_boxFinset (coordPrefixLen A hA), ← hEq]⟩

/-- The multivariate lower grid `P_A = {fun i ↦ p i (ν i) | ν ∈ A}` in `Fin d → ℝ`. -/
noncomputable def lowerGrid {d : ℕ} (p : Fin d → ℕ → ℝ) (A : Finset (Fin d → ℕ)) :
    Finset (Fin d → ℝ) := by
  classical exact A.image fun ν i ↦ p i (ν i)

/-- Definitional unfolding of `LowerGrid.lowerGrid`. -/
theorem lowerGrid_def {d : ℕ} (p : Fin d → ℕ → ℝ) (A : Finset (Fin d → ℕ)) :
    lowerGrid p A = (by classical exact A.image fun ν i ↦ p i (ν i)) := by rfl

@[simp, grind =]
theorem mem_lowerGrid {d : ℕ} {p : Fin d → ℕ → ℝ} {A : Finset (Fin d → ℕ)} {x : Fin d → ℝ} :
    x ∈ lowerGrid p A ↔ ∃ ν ∈ A, (fun i ↦ p i (ν i)) = x := by
  classical simp [lowerGrid_def]

/-- When each coordinate sequence `p i` is injective, `lowerGrid p A` has cardinality `A.card`. -/
theorem card_lowerGrid_eq {d : ℕ} {p : Fin d → ℕ → ℝ} (hp : ∀ i, Function.Injective (p i))
    (A : Finset (Fin d → ℕ)) : (lowerGrid p A).card = A.card := by
  classical
  rw [lowerGrid_def]
  exact Finset.card_image_of_injective A fun _ _ h ↦ funext fun i ↦ hp i (congr_fun h i)

/-! ### 2. Multivariate polynomial space `Π_A` -/

/-- The downward-closed multivariate polynomial space `Π_A` consisting of polynomials whose
exponent multi-indices all lie in `A`. -/
def polySpace {d : ℕ} (A : Finset (Fin d → ℕ)) : Submodule ℝ (MvPolynomial (Fin d) ℝ) where
  carrier := {q | ∀ m ∈ q.support, (fun i ↦ m i) ∈ A}
  zero_mem' := fun _ hm ↦ by simp at hm
  add_mem' := fun hq₁ hq₂ m hm ↦
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hq₁ m) (hq₂ m)
  smul_mem' := fun _ _ hq m hm ↦ hq m (MvPolynomial.support_smul hm)

/-- Definitional characterization of `LowerGrid.polySpace`. -/
theorem polySpace_def {d : ℕ} (A : Finset (Fin d → ℕ)) :
    (polySpace A : Set (MvPolynomial (Fin d) ℝ)) =
      {q | ∀ m ∈ q.support, (fun i ↦ m i) ∈ A} := by rfl

@[simp, grind =]
theorem mem_polySpace {d : ℕ} {A : Finset (Fin d → ℕ)} {q : MvPolynomial (Fin d) ℝ} :
    q ∈ polySpace A ↔ ∀ m ∈ q.support, (fun i ↦ m i) ∈ A := by rfl

/-- Monotonicity of `polySpace` under inclusion of index sets. -/
theorem polySpace_mono {d : ℕ} {A B : Finset (Fin d → ℕ)} (hAB : A ⊆ B) :
    polySpace A ≤ polySpace B := fun _ hq m hm ↦ hAB (hq m hm)

/-- `polySpace A` equals the `ℝ`-linear span of the monomials indexed by `A`. -/
theorem polySpace_eq_span_monomial {d : ℕ} (A : Finset (Fin d → ℕ)) :
    polySpace A =
      Submodule.span ℝ
        ((fun ν ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (1 : ℝ)) ''
          (A : Set (Fin d → ℕ))) := by
  refine le_antisymm (fun q hq ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [MvPolynomial.as_sum q]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [show MvPolynomial.monomial m (q.coeff m) =
        q.coeff m • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i ↦ m i)) (1 : ℝ) by
      rw [show Finsupp.equivFunOnFinite.symm (fun i ↦ m i) = m by ext i; rfl,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i ↦ m i, hq m hm, rfl⟩)
  · rintro _ ⟨ν, hν, rfl⟩ m hm
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    simpa using hν

/-- Every `polySpace A` is a finitely generated `ℝ`-submodule. -/
theorem polySpace_fg {d : ℕ} (A : Finset (Fin d → ℕ)) : (polySpace A).FG := by
  classical
  exact ⟨A.image (fun ν ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (1 : ℝ)),
    by rw [Finset.coe_image, polySpace_eq_span_monomial]⟩

/-! ### 3. Univariate and tensor Lagrange bases, box interpolation, and increments -/

/-- The `k`-th univariate Lagrange basis polynomial for the first `a` nodes of `p`. -/
noncomputable def univariateLagrangeBasis (p : ℕ → ℝ) (a : ℕ) (k : Fin a) : Polynomial ℝ :=
  Lagrange.basis (Finset.univ : Finset (Fin a)) (fun j ↦ p j) k

/-- Definitional unfolding of `LowerGrid.univariateLagrangeBasis`. -/
theorem univariateLagrangeBasis_def (p : ℕ → ℝ) (a : ℕ) (k : Fin a) :
    univariateLagrangeBasis p a k =
      Lagrange.basis (Finset.univ : Finset (Fin a)) (fun j ↦ p j) k := by rfl

/-- Every exponent in the support of `univariateLagrangeBasis p a k` is strictly less than `a`. -/
theorem mem_support_univariateLagrangeBasis_lt (p : ℕ → ℝ) (a : ℕ) (k : Fin a) {m : ℕ}
    (hm : m ∈ (univariateLagrangeBasis p a k).support) : m < a := by
  have hdeg : (univariateLagrangeBasis p a k).degree ≤ ((a - 1 : ℕ) : WithBot ℕ) := by
    rw [univariateLagrangeBasis_def, Lagrange.basis]
    refine (Polynomial.degree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by simp : ∑ _ ∈ (Finset.univ : Finset (Fin a)).erase k, (1 : WithBot ℕ) = _))
    by_cases heq : p k = p j
    · rw [heq, Lagrange.degree_basisDivisor_self]; exact bot_le
    · rw [Lagrange.degree_basisDivisor_of_ne heq]
  have hm_le : m ≤ a - 1 := WithBot.coe_le_coe.mp
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hm)).trans hdeg)
  have := k.isLt; omega

/-- Evaluation of `univariateLagrangeBasis p a k` at its own node `p k` equals `1`. -/
theorem eval_univariateLagrangeBasis_self {p : ℕ → ℝ} (hp : Function.Injective p) (a : ℕ)
    (k : Fin a) : (univariateLagrangeBasis p a k).eval (p k) = 1 :=
  Lagrange.eval_basis_self (fun _ _ _ _ h ↦ Fin.ext (hp h)) (Finset.mem_univ k)

/-- Evaluation of `univariateLagrangeBasis p a k` at any other node `p j` (`k ≠ j`) equals `0`. -/
theorem eval_univariateLagrangeBasis_of_ne (p : ℕ → ℝ) (a : ℕ) {j k : Fin a} (hjk : k ≠ j) :
    (univariateLagrangeBasis p a k).eval (p j) = 0 :=
  Lagrange.eval_basis_of_ne (v := fun r : Fin a ↦ p r) hjk (Finset.mem_univ j)

/-- Tensor-product Lagrange basis polynomial `∏ i, ℓ_{i, a i, k i}(X_i)`. -/
noncomputable def tensorLagrangeBasis {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (k : (i : Fin d) → Fin (a i)) : MvPolynomial (Fin d) ℝ :=
  ∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i) (univariateLagrangeBasis (p i) (a i) (k i))

/-- Definitional unfolding of `LowerGrid.tensorLagrangeBasis`. -/
theorem tensorLagrangeBasis_def {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (k : (i : Fin d) → Fin (a i)) :
    tensorLagrangeBasis p a k =
      ∏ i : Fin d,
        Polynomial.aeval (MvPolynomial.X i) (univariateLagrangeBasis (p i) (a i) (k i)) := by rfl

private theorem eval_aeval_X {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (q : Polynomial ℝ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) q) = q.eval (x i) := by
  change MvPolynomial.aeval x (Polynomial.aeval (MvPolynomial.X i) q) = Polynomial.aeval (x i) q
  rw [← Polynomial.aeval_algHom_apply]; simp

@[simp, grind =]
theorem eval_tensorLagrangeBasis {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (k : (i : Fin d) → Fin (a i)) (x : Fin d → ℝ) :
    MvPolynomial.eval x (tensorLagrangeBasis p a k) =
      ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (x i) := by
  simp [tensorLagrangeBasis_def, map_prod, eval_aeval_X]

private theorem support_aeval_X_subset {d : ℕ} (i : Fin d) (n : ℕ) {q : Polynomial ℝ}
    (hq : ∀ m ∈ q.support, m < n) :
    ∀ m ∈ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) q).support,
      m i < n ∧ ∀ j ≠ i, m j = 0 := by
  intro m hm
  have hq_sum : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) q =
      ∑ r ∈ q.support, q.coeff r • (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ r := by
    conv_lhs => rw [q.as_sum_support]
    simp [map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  rw [hq_sum] at hm
  obtain ⟨r, hr, hmr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hmr' := MvPolynomial.support_smul hmr
  rw [MvPolynomial.X_pow_eq_monomial] at hmr'
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmr')
  subst hm_eq
  exact ⟨by simpa using hq r hr, fun j hj ↦ by simp [Finsupp.single_eq_of_ne hj]⟩

private theorem tensorLagrangeBasis_mem_polySpace {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (k : (i : Fin d) → Fin (a i)) : tensorLagrangeBasis p a k ∈ polySpace (boxFinset a) := by
  classical
  have hprod : ∀ s : Finset (Fin d),
      ∀ m ∈ (∏ i ∈ s, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ)
          (univariateLagrangeBasis (p i) (a i) (k i))).support,
        (∀ i ∈ s, m i < a i) ∧ (∀ i ∉ s, m i = 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      intro m hm; rw [Finset.prod_empty] at hm
      have hmeq : m = 0 := by
        by_contra hm0
        exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_one, hm0])
      subst hmeq; exact ⟨fun _ hi ↦ absurd hi (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
    | @insert i s hi ih =>
      intro m hm; rw [Finset.prod_insert hi] at hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have h1 := support_aeval_X_subset i (a i)
        (fun _ ↦ mem_support_univariateLagrangeBasis_lt (p i) (a i) (k i)) m₁ hm₁
      have h2 := ih m₂ hm₂
      refine ⟨fun j hj ↦ (Finset.mem_insert.mp hj).elim
          (fun h ↦ by subst h; simpa [h2.2 j hi] using h1.1)
          (fun hjs ↦ by simpa [h1.2 j fun h ↦ hi (h ▸ hjs)] using h2.1 j hjs),
        fun j hj ↦ by simp [h1.2 j fun h ↦ hj (h ▸ Finset.mem_insert_self i s),
          h2.2 j fun h ↦ hj (Finset.mem_insert_of_mem h)]⟩
  exact fun m hm ↦ mem_boxFinset.mpr fun i ↦ (hprod Finset.univ m hm).1 i (Finset.mem_univ i)

/-- The tensor-product box interpolation polynomial `J(a) f = (bigotimes_i J_i(a_i)) f`. -/
noncomputable def boxInterpPoly {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ k : (i : Fin d) → Fin (a i), f (fun i ↦ p i (k i)) • tensorLagrangeBasis p a k

/-- Definitional unfolding of `LowerGrid.boxInterpPoly`. -/
theorem boxInterpPoly_def {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    boxInterpPoly p a f =
      ∑ k : (i : Fin d) → Fin (a i), f (fun i ↦ p i (k i)) • tensorLagrangeBasis p a k := by rfl

@[simp, grind =]
theorem eval_boxInterpPoly {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (boxInterpPoly p a f) =
      ∑ k : (i : Fin d) → Fin (a i),
        f (fun i ↦ p i (k i)) *
          ∏ i : Fin d, (univariateLagrangeBasis (p i) (a i) (k i)).eval (x i) := by
  simp [boxInterpPoly_def, map_sum]

/-- If any coordinate length `a i` is zero, then `boxInterpPoly p a f = 0`. -/
theorem boxInterpPoly_eq_zero_of_exists_zero {d : ℕ} (p : Fin d → ℕ → ℝ) {a : Fin d → ℕ}
    (h0 : ∃ i, a i = 0) (f : (Fin d → ℝ) → ℝ) : boxInterpPoly p a f = 0 := by
  obtain ⟨i, hi⟩ := h0
  have : IsEmpty ((j : Fin d) → Fin (a j)) := ⟨fun k ↦ by have := (k i).isLt; omega⟩
  simp [boxInterpPoly_def]

/-- `boxInterpPoly p a f` belongs to `polySpace (boxFinset a)`. -/
theorem boxInterpPoly_mem_polySpace {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : boxInterpPoly p a f ∈ polySpace (boxFinset a) :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (tensorLagrangeBasis_mem_polySpace p a k)

/-- `boxInterpPoly p a f` interpolates `f` at every node `p ν` with `ν ∈ boxFinset a`. -/
theorem boxInterpPoly_eval_node {d : ℕ} {p : Fin d → ℕ → ℝ} (hp : ∀ i, Function.Injective (p i))
    {a : Fin d → ℕ} (f : (Fin d → ℝ) → ℝ) {ν : Fin d → ℕ} (hν : ν ∈ boxFinset a) :
    MvPolynomial.eval (fun i ↦ p i (ν i)) (boxInterpPoly p a f) = f (fun i ↦ p i (ν i)) := by
  rw [eval_boxInterpPoly]
  let k₀ : (i : Fin d) → Fin (a i) := fun i ↦ ⟨ν i, (mem_boxFinset.mp hν) i⟩
  rw [Finset.sum_eq_single k₀]
  · simp [k₀, Finset.prod_eq_one fun i _ ↦ eval_univariateLagrangeBasis_self (hp i) (a i) (k₀ i)]
  · intro k _ hkne
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ k₀ i := by
      by_contra hall; push Not at hall; exact hkne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (eval_univariateLagrangeBasis_of_ne (p i) (a i) (j := k₀ i) hi), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ k₀) h

private theorem eval_univariateLagrangeBasis_congr {p : ℕ → ℝ} {m n : ℕ} (h : m = n)
    (k : Fin m) (x : ℝ) :
    (univariateLagrangeBasis p m k).eval x =
      (univariateLagrangeBasis p n (finCongr h k)).eval x := by subst h; rfl

private theorem eval_boxInterpPoly_eq_of_coord_lt {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp : ∀ i, Function.Injective (p i)) {a b : Fin d → ℕ} (f : (Fin d → ℝ) → ℝ)
    {ν : Fin d → ℕ} {i₀ : Fin d} (hother : ∀ j ≠ i₀, a j = b j)
    (ha : ν i₀ < a i₀) (hb : ν i₀ < b i₀) :
    MvPolynomial.eval (fun i ↦ p i (ν i)) (boxInterpPoly p a f) =
      MvPolynomial.eval (fun i ↦ p i (ν i)) (boxInterpPoly p b f) := by
  have hcollapse : ∀ (c : Fin d → ℕ) (hc : ν i₀ < c i₀),
      MvPolynomial.eval (fun i ↦ p i (ν i)) (boxInterpPoly p c f) =
        ∑ k' : (j : {j : Fin d // j ≠ i₀}) → Fin (c j.val),
          f (fun i ↦ if h : i = i₀ then p i (ν i) else p i (k' ⟨i, h⟩)) *
            ∏ j : {j : Fin d // j ≠ i₀},
              (univariateLagrangeBasis (p j.val) (c j.val) (k' j)).eval (p j.val (ν j.val)) :=
                  fun c hc ↦ by
    rw [eval_boxInterpPoly]
    let e := Equiv.piSplitAt i₀ (fun i ↦ Fin (c i))
    rw [Fintype.sum_equiv e _ (fun q ↦ f (fun i ↦ p i (e.symm q i)) *
      ∏ i : Fin d, (univariateLagrangeBasis (p i) (c i) (e.symm q i)).eval (p i (ν i)))
      (fun _ ↦ by simp), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_eq_single (⟨ν i₀, hc⟩ : Fin (c i₀))]
    · have hf_eq : (fun i ↦ p i (e.symm (⟨ν i₀, hc⟩, k') i)) =
          (fun i ↦ if h : i = i₀ then p i (ν i) else p i (k' ⟨i, h⟩)) := by
        funext i; by_cases hi : i = i₀
        · subst hi; simp [e]
        · simp [e, hi]
      rw [hf_eq]; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        show (univariateLagrangeBasis (p i₀) (c i₀) (e.symm (⟨ν i₀, hc⟩, k') i₀)).eval
          (p i₀ (ν i₀)) = 1 by
          simpa [e] using eval_univariateLagrangeBasis_self (hp i₀) (c i₀) ⟨ν i₀, hc⟩,
        one_mul]
      exact (Finset.prod_nbij Subtype.val
          (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ by simp [e, j.property])).symm
    · intro r _ hr
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        simpa [e] using eval_univariateLagrangeBasis_of_ne (p i₀) (c i₀) (j := ⟨ν i₀, hc⟩) hr),
        mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hcollapse a ha, hcollapse b hb]
  let e := Equiv.piCongrRight fun j : {j : Fin d // j ≠ i₀} ↦ finCongr (hother j.val j.property)
  refine Fintype.sum_equiv e _ _ fun k' ↦ ?_
  rw [show (fun i ↦ if h : i = i₀ then p i (ν i) else p i (k' ⟨i, h⟩)) =
      (fun i ↦ if h : i = i₀ then p i (ν i) else p i (e k' ⟨i, h⟩)) from
      funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, e]]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦
    eval_univariateLagrangeBasis_congr (hother j.val j.property) (k' j) (p j.val (ν j.val))

private theorem sum_fin2_split_val {d : ℕ} (i₀ : Fin d) (b : Fin 2)
    (ε' : {j : Fin d // j ≠ i₀} → Fin 2) :
    ∑ i : Fin d, ((Equiv.funSplitAt i₀ (Fin 2)).symm (b, ε') i : ℕ) =
      (b : ℕ) + ∑ j : {j : Fin d // j ≠ i₀}, (ε' j : ℕ) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [Equiv.funSplitAt_symm_apply, ↓reduceDIte]; congr 1
  exact (Finset.sum_nbij Subtype.val
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [j.property])).symm

private theorem sum_fin2_sign_eq_zero {d : ℕ} {R : Type*} [CommRing R] (i₀ : Fin d)
    (g : (Fin d → Fin 2) → R)
    (hg : ∀ ε' : {j : Fin d // j ≠ i₀} → Fin 2,
      g ((Equiv.funSplitAt i₀ (Fin 2)).symm (0, ε')) =
        g ((Equiv.funSplitAt i₀ (Fin 2)).symm (1, ε'))) :
    ∑ ε : Fin d → Fin 2, (-1 : R) ^ (∑ i, (ε i : ℕ)) * g ε = 0 := by
  let e := Equiv.funSplitAt i₀ (Fin 2)
  rw [Fintype.sum_equiv e _ (fun q ↦ (-1 : R) ^ (∑ i, (e.symm q i : ℕ)) * g (e.symm q))
    (fun _ ↦ by simp), Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun ε' _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [e, sum_fin2_split_val, Fin.val_zero, zero_add, Fin.val_one, pow_add, pow_one, hg ε']
  ring

private theorem eval_smul_mv {d : ℕ} (x : Fin d → ℝ) (c : ℝ) (q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval x (c • q) = c * MvPolynomial.eval x q := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Tensor-product hierarchical increment polynomial `Δ(μ) f = (bigotimes_i Δ_i(μ_i + 1)) f`. -/
noncomputable def deltaInterpPoly {d : ℕ} (p : Fin d → ℕ → ℝ) (μ : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ ε : Fin d → Fin 2,
    if (∀ i, ε i = 1 → 0 < μ i) then
      ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpPoly p (fun i ↦ μ i + 1 - ε i) f
    else 0

/-- Definitional unfolding of `LowerGrid.deltaInterpPoly`. -/
theorem deltaInterpPoly_def {d : ℕ} (p : Fin d → ℕ → ℝ) (μ : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    deltaInterpPoly p μ f =
      ∑ ε : Fin d → Fin 2,
        if (∀ i, ε i = 1 → 0 < μ i) then
          ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpPoly p (fun i ↦ μ i + 1 - ε i) f
        else 0 := by rfl

/-- Unconditional sum representation of `deltaInterpPoly` using `J_i(0) = 0`. -/
theorem deltaInterpPoly_eq_sum {d : ℕ} (p : Fin d → ℕ → ℝ) (μ : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    deltaInterpPoly p μ f =
      ∑ ε : Fin d → Fin 2,
        ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpPoly p (fun i ↦ μ i + 1 - ε i) f := by
  rw [deltaInterpPoly_def]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
  split_ifs with h
  · rfl
  · push Not at h; obtain ⟨i, hi1, hi0⟩ := h
    rw [boxInterpPoly_eq_zero_of_exists_zero p
      ⟨i, by have := congrArg Fin.val hi1; omega⟩ f, smul_zero]

/-- `deltaInterpPoly p μ f` belongs to `polySpace (boxFinset (fun i ↦ μ i + 1))`. -/
theorem deltaInterpPoly_mem_polySpace {d : ℕ} (p : Fin d → ℕ → ℝ) (μ : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    deltaInterpPoly p μ f ∈ polySpace (boxFinset (fun i ↦ μ i + 1)) := by
  rw [deltaInterpPoly_eq_sum]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ <|
    polySpace_mono (fun _ hν ↦ mem_boxFinset.mpr fun i ↦
      lt_of_lt_of_le (mem_boxFinset.mp hν i) (Nat.sub_le _ _)) (boxInterpPoly_mem_polySpace _ _ _)

/-- The hierarchical increment `Δ(μ) f` vanishes at every grid node `p ν` whenever `¬ μ ≤ ν`. -/
theorem deltaInterpPoly_eval_eq_zero_of_not_le {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp : ∀ i, Function.Injective (p i)) {μ ν : Fin d → ℕ} (hnot : ¬ μ ≤ ν)
    (f : (Fin d → ℝ) → ℝ) :
    MvPolynomial.eval (fun i ↦ p i (ν i)) (deltaInterpPoly p μ f) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ν i₀ < μ i₀ := by by_contra hall; push Not at hall; exact hnot hall
  rw [deltaInterpPoly_eq_sum, map_sum]; simp_rw [eval_smul_mv]
  exact sum_fin2_sign_eq_zero i₀
    (fun ε ↦ MvPolynomial.eval (fun i ↦ p i (ν i)) (boxInterpPoly p (fun i ↦ μ i + 1 - ε i) f))
    fun _ ↦ eval_boxInterpPoly_eq_of_coord_lt hp f (i₀ := i₀)
      (fun j hj ↦ by simp [hj]) (by simp; omega) (by simp; omega)

/-! ### 4. Dyn–Floater combination coefficients, unisolvency, and staircase boxes -/

/-- The Dyn–Floater combination coefficient
`c_A(ν) = ∑_{ε ∈ {0, 1}^d} (-1)^{|ε|_1} 1_A(ν + ε)`. -/
def combCoeff {d : ℕ} (A : Finset (Fin d → ℕ)) (ν : Fin d → ℕ) : ℤ :=
  ∑ ε : Fin d → Fin 2,
    if (fun i ↦ ν i + (ε i : ℕ)) ∈ A then (-1 : ℤ) ^ (∑ i, (ε i : ℕ)) else 0

/-- Definitional unfolding of `LowerGrid.combCoeff`. -/
theorem combCoeff_def {d : ℕ} (A : Finset (Fin d → ℕ)) (ν : Fin d → ℕ) :
    combCoeff A ν =
      ∑ ε : Fin d → Fin 2,
        if (fun i ↦ ν i + (ε i : ℕ)) ∈ A then (-1 : ℤ) ^ (∑ i, (ε i : ℕ)) else 0 := by rfl

/-- For a lower finset `A`, `combCoeff A ν` vanishes whenever `ν ∉ A`. -/
theorem combCoeff_eq_zero_of_not_mem {d : ℕ} {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    {ν : Fin d → ℕ} (hν : ν ∉ A) : combCoeff A ν = 0 := by
  rw [combCoeff_def]
  exact Finset.sum_eq_zero fun _ _ ↦
    ite_eq_right_iff.mpr fun hmem ↦ absurd (hA.mem_of_le hmem fun _ ↦ Nat.le_add_right _ _) hν

/-- Exact Dyn–Floater combination coefficient of a rectangular box `boxFinset a`. -/
theorem combCoeff_boxFinset {d : ℕ} (a ν : Fin d → ℕ) :
    combCoeff (boxFinset a) ν = if ∀ i, ν i + 1 = a i then 1 else 0 := by
  rw [combCoeff_def, show
      (∑ ε : Fin d → Fin 2,
        if (fun i ↦ ν i + (ε i : ℕ)) ∈ boxFinset a then (-1 : ℤ) ^ (∑ i, (ε i : ℕ)) else 0) =
      ∏ i : Fin d, ∑ e : Fin 2, if ν i + (e : ℕ) < a i then (-1 : ℤ) ^ (e : ℕ) else 0 by
    rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    by_cases hmem : (fun i ↦ ν i + (ε i : ℕ)) ∈ boxFinset a
    · simp only [hmem, ↓reduceIte, ← Finset.prod_pow_eq_pow_sum]
      exact (Finset.prod_congr rfl fun i _ ↦ by simp [(mem_boxFinset.mp hmem) i]).symm
    · simp only [hmem, ↓reduceIte]; rw [mem_boxFinset] at hmem; push Not at hmem
      obtain ⟨i, hi⟩ := hmem
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [not_lt.mpr hi])).symm]
  simp_rw [show ∀ i : Fin d, (∑ e : Fin 2, if ν i + (e : ℕ) < a i then (-1 : ℤ) ^ (e : ℕ) else 0) =
      if ν i + 1 = a i then 1 else 0 from fun i ↦ by
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, add_zero, pow_zero, Fin.val_one, pow_one]
    split_ifs <;> omega]
  by_cases hall : ∀ i, ν i + 1 = a i
  · simp [hall]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Pointwise bound `|combCoeff A ν| ≤ 2^(d - 1)` for `d ≥ 1`. -/
theorem abs_combCoeff_le {d : ℕ} (hd : 1 ≤ d) (A : Finset (Fin d → ℕ)) (ν : Fin d → ℕ) :
    |combCoeff A ν| ≤ (2 : ℤ) ^ (d - 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e := Equiv.funSplitAt i₀ (Fin 2)
  rw [combCoeff_def, Fintype.sum_equiv e _ (fun q ↦
    if (fun i ↦ ν i + (e.symm q i : ℕ)) ∈ A then (-1 : ℤ) ^ (∑ i, (e.symm q i : ℕ)) else 0)
    (fun _ ↦ by simp), Fintype.sum_prod_type_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ε' _ ↦ ?_).trans_eq
    (by simp [Fintype.card_subtype_compl] : ∑ _ : {j : Fin d // j ≠ i₀} → Fin 2, (1 : ℤ) = _))
  rw [Fin.sum_univ_two]
  simp only [e, sum_fin2_split_val, Fin.val_zero, zero_add, Fin.val_one, pow_add, pow_one,
    neg_mul, one_mul]
  set s : ℤ := (-1 : ℤ) ^ (∑ j : {j : Fin d // j ≠ i₀}, (ε' j : ℕ))
  have hs : |s| = 1 := by simp [s]
  split_ifs <;> simp [hs]

/-- The lower-set interpolation polynomial `I_A f = ∑_{μ ∈ A} Δ(μ) f`. -/
noncomputable def lowerInterpPoly {d : ℕ} (p : Fin d → ℕ → ℝ) (A : Finset (Fin d → ℕ))
    (f : (Fin d → ℝ) → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ μ ∈ A, deltaInterpPoly p μ f

/-- Definitional unfolding of `LowerGrid.lowerInterpPoly`. -/
theorem lowerInterpPoly_def {d : ℕ} (p : Fin d → ℕ → ℝ) (A : Finset (Fin d → ℕ))
    (f : (Fin d → ℝ) → ℝ) :
    lowerInterpPoly p A f = ∑ μ ∈ A, deltaInterpPoly p μ f := by rfl

/-- **Dyn–Floater tensor-prefix combination formula**: for every finite lower set `A`,
`I_A f = ∑_{ν ∈ A} c_A(ν) • J(ν + 1) f`. -/
theorem lowerInterpPoly_eq_combSum {d : ℕ} (p : Fin d → ℕ → ℝ) {A : Finset (Fin d → ℕ)}
    (hA : IsLowerFinset A) (f : (Fin d → ℝ) → ℝ) :
    lowerInterpPoly p A f =
      ∑ ν ∈ A, (combCoeff A ν : ℝ) • boxInterpPoly p (fun i ↦ ν i + 1) f := by
  rw [lowerInterpPoly_def]; simp_rw [deltaInterpPoly_def]; rw [Finset.sum_comm]
  have hle_of : ∀ (ε : Fin d → Fin 2) (μ : Fin d → ℕ),
      (∀ i, ε i = 1 → 0 < μ i) → ∀ i, (ε i : ℕ) ≤ μ i := fun ε μ h i ↦ by
    have hlt := (ε i).isLt
    by_cases h1 : ε i = 1
    · have := congrArg Fin.val h1; have := h i h1; omega
    · omega
  have hshift : ∀ ε : Fin d → Fin 2,
      (∑ μ ∈ A, if (∀ i, ε i = 1 → 0 < μ i) then
          ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpPoly p (fun i ↦ μ i + 1 - ε i) f else 0) =
      ∑ ν ∈ A, if (fun i ↦ ν i + (ε i : ℕ)) ∈ A then
          ((-1 : ℝ) ^ (∑ i, (ε i : ℕ))) • boxInterpPoly p (fun i ↦ ν i + 1) f else 0 := fun ε ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun μ i ↦ μ i - (ε i : ℕ)) (fun ν i ↦ ν i + (ε i : ℕ))
      (fun μ hμ ↦ ?_) (fun ν hν ↦ ?_)
      (fun μ hμ ↦ funext fun i ↦ Nat.sub_add_cancel (hle_of ε μ (Finset.mem_filter.mp hμ).2 i))
      (fun ν _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ _) (fun μ hμ ↦ ?_)
    · rw [Finset.mem_filter] at hμ ⊢
      exact ⟨hA.mem_of_le hμ.1 fun _ ↦ Nat.sub_le _ _,
        by simpa [funext fun i ↦ Nat.sub_add_cancel (hle_of ε μ hμ.2 i)] using hμ.1⟩
    · rw [Finset.mem_filter] at hν ⊢
      exact ⟨hν.2, fun i hi ↦ by dsimp only; have := congrArg Fin.val hi; omega⟩
    · congr 2; funext i; dsimp only; have := hle_of ε μ (Finset.mem_filter.mp hμ).2 i; omega
  simp_rw [hshift]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [combCoeff_def, Int.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Telescoping of hierarchical increments over a rectangular box `boxFinset a`. -/
theorem sum_boxFinset_deltaInterpPoly {d : ℕ} (p : Fin d → ℕ → ℝ) (a : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    ∑ μ ∈ boxFinset a, deltaInterpPoly p μ f = boxInterpPoly p a f := by
  change lowerInterpPoly p (boxFinset a) f = boxInterpPoly p a f
  rw [lowerInterpPoly_eq_combSum p (isLowerFinset_boxFinset a) f]; simp_rw [combCoeff_boxFinset]
  by_cases ha : ∀ i, 0 < a i
  · let ν₀ : Fin d → ℕ := fun i ↦ a i - 1
    rw [Finset.sum_eq_single ν₀]
    · simp [ν₀, Nat.sub_add_cancel (ha _)]
    · intro ν _ hne
      simp [show ¬ ∀ i, ν i + 1 = a i from fun hall ↦ hne (funext fun i ↦ by
        have := hall i; dsimp [ν₀]; omega)]
    · exact fun h ↦ absurd (mem_boxFinset.mpr fun i ↦ Nat.sub_lt (ha i) Nat.zero_lt_one) h
  · push Not at ha; obtain ⟨i, hi⟩ := ha
    rw [boxFinset_eq_empty_of_exists_zero ⟨i, Nat.eq_zero_of_le_zero hi⟩, Finset.sum_empty,
      boxInterpPoly_eq_zero_of_exists_zero p ⟨i, Nat.eq_zero_of_le_zero hi⟩ f]

/-- `lowerInterpPoly p A f` lies in `polySpace A` for every finite lower set `A`. -/
theorem lowerInterpPoly_mem_polySpace {d : ℕ} (p : Fin d → ℕ → ℝ) {A : Finset (Fin d → ℕ)}
    (hA : IsLowerFinset A) (f : (Fin d → ℝ) → ℝ) :
    lowerInterpPoly p A f ∈ polySpace A :=
  Submodule.sum_mem _ fun μ hμ ↦
    polySpace_mono (boxFinset_subset_of_mem hA hμ) (deltaInterpPoly_mem_polySpace p μ f)

/-- For pairwise distinct coordinate nodes and a finite lower set `A`, `lowerInterpPoly p A f`
interpolates `f` at every node `p ν` with `ν ∈ A`. -/
theorem lowerInterpPoly_eval_node {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp : ∀ i, Function.Injective (p i)) {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    (f : (Fin d → ℝ) → ℝ) {ν : Fin d → ℕ} (hν : ν ∈ A) :
    MvPolynomial.eval (fun i ↦ p i (ν i)) (lowerInterpPoly p A f) = f (fun i ↦ p i (ν i)) := by
  rw [lowerInterpPoly_def, map_sum, ← Finset.sum_subset (boxFinset_subset_of_mem hA hν)]
  · rw [← map_sum, sum_boxFinset_deltaInterpPoly]
    exact boxInterpPoly_eval_node hp f (mem_boxFinset.mpr fun i ↦ Nat.lt_succ_self (ν i))
  · exact fun _ _ hμB ↦ deltaInterpPoly_eval_eq_zero_of_not_le hp
      (fun hle ↦ hμB (mem_boxFinset.mpr fun i ↦ Nat.lt_succ_of_le (hle i))) f

private theorem eq_zero_of_eval_lowerGrid_eq_zero :
    ∀ {d : ℕ} {p : Fin d → ℕ → ℝ}, (∀ i, Function.Injective (p i)) →
      ∀ {A : Finset (Fin d → ℕ)}, IsLowerFinset A → ∀ {q : MvPolynomial (Fin d) ℝ},
        q ∈ polySpace A → (∀ ν ∈ A, MvPolynomial.eval (fun i ↦ p i (ν i)) q = 0) → q = 0
  | 0, _, _, _, _, q, hq, heval => by
    by_contra hq0
    obtain ⟨m, hm⟩ : q.support.Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun h ↦ hq0 (MvPolynomial.ext _ _ fun n ↦ by
        have hn : n ∉ q.support := by rw [h]; exact Finset.notMem_empty n
        exact (MvPolynomial.notMem_support_iff.mp hn).trans (by simp))
    have h0 := heval (fun i ↦ m i) (hq m hm)
    rw [show q = MvPolynomial.C (q.coeff 0) from MvPolynomial.ext _ _ fun n ↦ by
      obtain rfl : n = 0 := by ext i; exact Fin.elim0 i
      simp, MvPolynomial.eval_C] at h0
    obtain rfl : m = 0 := by ext i; exact Fin.elim0 i
    exact MvPolynomial.mem_support_iff.mp hm h0
  | d + 1, p, hp, A, hA, q, hq, heval => by
    classical
    by_contra hq0
    let P := MvPolynomial.finSuccEquiv ℝ d q
    have hP0 : P ≠ 0 := fun h ↦
      hq0 ((MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [P] using h))
    let k := P.natDegree
    have hck_ne : P.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    let Ak : Finset (Fin d → ℕ) := (A.filter fun ν ↦ ν 0 = k).image Fin.tail
    have hmem_Ak : ∀ ν' : Fin d → ℕ, ν' ∈ Ak ↔ Fin.cons (α := fun _ ↦ ℕ) k ν' ∈ A := fun ν' ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_image.mpr
        ⟨Fin.cons (α := fun _ ↦ ℕ) k ν', Finset.mem_filter.mpr ⟨h, rfl⟩,
          Fin.tail_cons (α := fun _ ↦ ℕ) k ν'⟩⟩
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.mem_filter] at hν
      rw [show Fin.cons (α := fun _ ↦ ℕ) k (Fin.tail ν) = ν by
        rw [← hν.2]; exact Fin.cons_self_tail ν]; exact hν.1
    have hAk_lower : IsLowerFinset Ak := (isLowerFinset_iff Ak).mpr fun ν' hν' μ' hμ' ↦
      (hmem_Ak μ').mpr (hA.mem_of_le ((hmem_Ak ν').mp hν') (Fin.cases (le_refl k) hμ'))
    have hck_mem : P.coeff k ∈ polySpace Ak := fun m' hm' ↦ (hmem_Ak _).mpr <| by
      have hcoeff_ne : q.coeff (m'.cons k) ≠ 0 := by
        rw [← MvPolynomial.finSuccEquiv_coeff_coeff]; exact MvPolynomial.mem_support_iff.mp hm'
      rw [← show (fun i ↦ (m'.cons k) i) = Fin.cons (α := fun _ ↦ ℕ) k (fun i ↦ m' i) from
        funext (Fin.cases rfl fun _ ↦ rfl)]
      exact hq (m'.cons k) (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
    have hck_eval : ∀ ν' ∈ Ak,
        MvPolynomial.eval (fun i : Fin d ↦ p i.succ (ν' i)) (P.coeff k) = 0 := fun ν' hν' ↦ by
      let r : Polynomial ℝ := P.map (MvPolynomial.eval (fun i : Fin d ↦ p i.succ (ν' i)))
      have hr_zero : r = 0 := by
        by_contra hr0
        have hroots_sub : (Finset.range (k + 1)).image (p 0) ⊆ r.roots.toFinset := fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0, Polynomial.IsRoot,
            ← MvPolynomial.eval_eq_eval_mv_eval',
            show Fin.cons (p 0 j) (fun i : Fin d ↦ p i.succ (ν' i)) =
              fun i : Fin (d + 1) ↦ p i (Fin.cons (α := fun _ ↦ ℕ) j ν' i) from
              funext (Fin.cases rfl fun _ ↦ rfl)]
          exact heval _ (hA.mem_of_le ((hmem_Ak ν').mp hν')
            (Fin.cases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) fun _ ↦ le_refl _))
        have hcard_le : k + 1 ≤ r.natDegree := calc
          k + 1 = ((Finset.range (k + 1)).image (p 0)).card := by
            rw [Finset.card_image_of_injective _ (hp 0), Finset.card_range]
          _ ≤ r.roots.toFinset.card := Finset.card_le_card hroots_sub
          _ ≤ r.roots.card := Multiset.toFinset_card_le _
          _ ≤ r.natDegree := Polynomial.card_roots' r
        have : r.natDegree ≤ k := Polynomial.natDegree_map_le
        omega
      simpa [r, Polynomial.coeff_map] using congrArg (fun u : Polynomial ℝ ↦ u.coeff k) hr_zero
    exact hck_ne (eq_zero_of_eval_lowerGrid_eq_zero
      (p := fun i : Fin d ↦ p i.succ) (fun i ↦ hp i.succ) hAk_lower hck_mem hck_eval)

/-- **Unisolvency**: for pairwise distinct coordinate nodes and a finite lower set `A`,
`lowerInterpPoly p A f` is the unique polynomial in `polySpace A` interpolating `f` at every node
`p ν` (`ν ∈ A`). -/
theorem lowerInterpPoly_unique {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp : ∀ i, Function.Injective (p i)) {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    {f : (Fin d → ℝ) → ℝ} {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ polySpace A)
    (hinterp : ∀ ν ∈ A, MvPolynomial.eval (fun i ↦ p i (ν i)) q = f (fun i ↦ p i (ν i))) :
    q = lowerInterpPoly p A f :=
  sub_eq_zero.mp <| eq_zero_of_eval_lowerGrid_eq_zero hp hA
    (sub_mem hq (lowerInterpPoly_mem_polySpace p hA f)) fun ν hν ↦ by
      rw [map_sub, hinterp ν hν, lowerInterpPoly_eval_node hp hA f hν, sub_self]

/-- Polynomial reproduction: `lowerInterpPoly p A` fixes every polynomial in `polySpace A`. -/
theorem lowerInterpPoly_eq_self {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp : ∀ i, Function.Injective (p i)) {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A)
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ polySpace A) :
    lowerInterpPoly p A (fun x ↦ MvPolynomial.eval x q) = q :=
  (lowerInterpPoly_unique hp hA hq fun _ _ ↦ rfl).symm

/-- Polynomial reproduction for rectangular box interpolation `boxInterpPoly p a`. -/
theorem boxInterpPoly_eq_self {d : ℕ} {p : Fin d → ℕ → ℝ}
    (hp : ∀ i, Function.Injective (p i)) {a : Fin d → ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ polySpace (boxFinset a)) :
    boxInterpPoly p a (fun x ↦ MvPolynomial.eval x q) = q := by
  rw [← sum_boxFinset_deltaInterpPoly]
  exact lowerInterpPoly_eq_self hp (isLowerFinset_boxFinset a) hq

/-- The set of coordinatewise maximal elements of a finite set `A ⊆ Fin d → ℕ`. -/
def maximalElements {d : ℕ} (A : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  A.filter fun μ ↦ ∀ ν ∈ A, μ ≤ ν → ν = μ

/-- Definitional unfolding of `LowerGrid.maximalElements`. -/
theorem maximalElements_def {d : ℕ} (A : Finset (Fin d → ℕ)) :
    maximalElements A = A.filter fun μ ↦ ∀ ν ∈ A, μ ≤ ν → ν = μ := by rfl

@[simp, grind =]
theorem mem_maximalElements {d : ℕ} {A : Finset (Fin d → ℕ)} {μ : Fin d → ℕ} :
    μ ∈ maximalElements A ↔ μ ∈ A ∧ ∀ ν ∈ A, μ ≤ ν → ν = μ := by simp [maximalElements_def]

/-- Every element of a finite set `A ⊆ Fin d → ℕ` lies below some maximal element of `A`. -/
theorem exists_maximalElement_ge {d : ℕ} {A : Finset (Fin d → ℕ)} {ν : Fin d → ℕ} (hν : ν ∈ A) :
    ∃ μ ∈ maximalElements A, ν ≤ μ := by
  let S := A.filter fun μ ↦ ν ≤ μ
  obtain ⟨μ, hμS, hmax⟩ := Finset.exists_max_image S (fun μ ↦ ∑ i : Fin d, μ i)
    ⟨ν, Finset.mem_filter.mpr ⟨hν, le_refl ν⟩⟩
  rw [Finset.mem_filter] at hμS
  refine ⟨μ, mem_maximalElements.mpr ⟨hμS.1, fun ρ hρ hμρ ↦ ?_⟩, hμS.2⟩
  have hsum_le : ∑ i : Fin d, ρ i ≤ ∑ i : Fin d, μ i :=
    hmax ρ (Finset.mem_filter.mpr ⟨hρ, hμS.2.trans hμρ⟩)
  funext i; by_contra hne
  have := Finset.sum_lt_sum (fun j _ ↦ hμρ j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hμρ i) (Ne.symm hne)⟩
  omega

/-- **Staircase union of maximal boxes**: every finite lower set `A` is the union of the boxes
`B(μ + 1)` over its coordinatewise maximal elements `μ ∈ maximalElements A`. -/
theorem biUnion_maximalElements_boxFinset {d : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : IsLowerFinset A) :
    (maximalElements A).biUnion (fun μ ↦ boxFinset (fun i ↦ μ i + 1)) = A := by
  ext ν
  simp only [Finset.mem_biUnion, mem_maximalElements, mem_boxFinset]
  refine ⟨fun ⟨_, ⟨hμA, _⟩, hlt⟩ ↦ hA.mem_of_le hμA fun i ↦ Nat.lt_succ_iff.mp (hlt i),
    fun hν ↦ ?_⟩
  obtain ⟨μ, hμ, hle⟩ := exists_maximalElement_ge hν
  exact ⟨μ, mem_maximalElements.mp hμ, fun i ↦ Nat.lt_succ_of_le (hle i)⟩

/-- Intersection of boxes: a multi-index lies in the box defined by the coordinatewise infimum of a
nonempty family `F` if and only if it lies in every box `B(μ + 1)` for `μ ∈ F`. -/
theorem mem_boxFinset_inf'_iff {d : ℕ} (F : Finset (Fin d → ℕ)) (hF : F.Nonempty)
    (ν : Fin d → ℕ) :
    ν ∈ boxFinset (fun i ↦ F.inf' hF (fun μ ↦ μ i) + 1) ↔
      ∀ μ ∈ F, ν ∈ boxFinset (fun i ↦ μ i + 1) := by
  simp only [mem_boxFinset, Nat.lt_succ_iff, Finset.le_inf'_iff]
  exact ⟨fun h μ hμ i ↦ h i μ hμ, fun h i μ hμ ↦ h μ hμ i⟩

private theorem sum_powerset_neg_one_pow {α : Type*} (S : Finset α) :
    ∑ F ∈ S.powerset, (if F.Nonempty then (-1 : ℤ) ^ (F.card + 1) else 0) =
      if S.Nonempty then 1 else 0 := by
  classical
  have hall : ∑ F ∈ S.powerset, (-1 : ℤ) ^ F.card = if S.Nonempty then 0 else 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · simp only [Finset.insert_nonempty, ↓reduceIte]
        rw [show (∑ F ∈ s.powerset, (-1 : ℤ) ^ (insert a F).card) =
            -(∑ F ∈ s.powerset, (-1 : ℤ) ^ F.card) by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun F hF ↦ ?_
          rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hF h), pow_succ]
          ring, add_neg_cancel]
      · intro F hF G hG hEq
        simpa [Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp hF h),
          Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp hG h)] using
          congrArg (·.erase a) hEq
      · rw [Finset.disjoint_left]; rintro F hF hF'
        obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hF'
        exact ha (Finset.mem_powerset.mp hF (Finset.mem_insert_self a G))
  have hsplit : ∑ F ∈ S.powerset, (-1 : ℤ) ^ F.card =
      1 - ∑ F ∈ S.powerset, (if F.Nonempty then (-1 : ℤ) ^ (F.card + 1) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S),
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
    simp only [Finset.card_empty, pow_zero, Finset.not_nonempty_empty, ↓reduceIte, zero_add,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun F hF ↦ by
      simp [Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hF).1, pow_succ]
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte] at hall ⊢; linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- **Collected-box coefficient formula**: for every finite lower set `A` and every multi-index
`ν`, `combCoeff A ν` equals the alternating sum of `(-1)^(F.card + 1)` over all nonempty subsets
`F ⊆ maximalElements A` whose coordinatewise infimum equals `ν`. -/
theorem combCoeff_eq_sum_maximalElements {d : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : IsLowerFinset A) (ν : Fin d → ℕ) :
    combCoeff A ν =
      ∑ F ∈ (maximalElements A).powerset.attach,
        if hF : F.val.Nonempty then
          if (∀ i : Fin d, F.val.inf' hF (fun μ ↦ μ i) =
              ν i) then (-1 : ℤ) ^ (F.val.card + 1) else 0
        else 0 := by
  have hind : ∀ x : Fin d → ℕ, (if x ∈ A then (1 : ℤ) else 0) =
      ∑ F ∈ (maximalElements A).powerset.attach,
        if hF : F.val.Nonempty then
          if x ∈ boxFinset (fun i ↦ F.val.inf' hF (fun μ ↦ μ i) +
              1) then (-1 : ℤ) ^ (F.val.card + 1)
          else 0
        else 0 := fun x ↦ by
    let S := (maximalElements A).filter fun μ ↦ x ∈ boxFinset (fun i ↦ μ i + 1)
    have hxA : x ∈ A ↔ S.Nonempty := by
      rw [← biUnion_maximalElements_boxFinset hA, Finset.mem_biUnion]; simp [S, Finset.Nonempty]
    have hsub : S.powerset ⊆ (maximalElements A).powerset :=
      Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    rw [if_congr hxA rfl rfl, ← sum_powerset_neg_one_pow S,
      show (∑ F ∈ S.powerset, if F.Nonempty then (-1 : ℤ) ^ (F.card + 1) else 0) =
        ∑ F ∈ (maximalElements A).powerset,
          if F ∈ S.powerset then (if F.Nonempty then (-1 : ℤ) ^ (F.card + 1) else 0) else 0 by
        rw [← Finset.sum_subset hsub (fun F _ hF ↦ by simp [hF])]
        exact Finset.sum_congr rfl fun F hF ↦ by simp [hF],
      ← Finset.sum_attach (maximalElements A).powerset]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    by_cases hF : F.val.Nonempty
    · simp only [hF, ↓reduceDIte, ↓reduceIte]
      refine if_congr ?_ rfl rfl
      rw [mem_boxFinset_inf'_iff, Finset.mem_powerset]
      exact ⟨fun h μ hμ ↦ (Finset.mem_filter.mp (h hμ)).2, fun h μ hμ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp F.property hμ, h μ hμ⟩⟩
    · simp [hF]
  rw [combCoeff_def]
  calc ∑ ε : Fin d → Fin 2,
          (if (fun i ↦ ν i + (ε i : ℕ)) ∈ A then (-1 : ℤ) ^ (∑ i, (ε i : ℕ)) else 0)
      = ∑ ε : Fin d → Fin 2, ∑ F ∈ (maximalElements A).powerset.attach,
          (-1 : ℤ) ^ (∑ i, (ε i : ℕ)) *
            (if hF : F.val.Nonempty then
              if (fun i ↦ ν i + (ε i : ℕ)) ∈ boxFinset (fun i ↦ F.val.inf' hF (fun μ ↦ μ i) + 1)
              then (-1 : ℤ) ^ (F.val.card + 1) else 0
            else 0) :=
        Finset.sum_congr rfl fun ε _ ↦ by
          rw [← Finset.mul_sum, ← hind]; split_ifs <;> simp
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun F _ ↦ ?_
        by_cases hF : F.val.Nonempty
        · simp only [hF, ↓reduceDIte]
          rw [show (∑ ε : Fin d → Fin 2, (-1 : ℤ) ^ (∑ i, (ε i : ℕ)) *
                if (fun i ↦ ν i + (ε i : ℕ)) ∈ boxFinset (fun i ↦ F.val.inf' hF (fun μ ↦ μ i) + 1)
                then (-1 : ℤ) ^ (F.val.card + 1) else 0) =
              combCoeff (boxFinset (fun i ↦ F.val.inf' hF (fun μ ↦ μ i) + 1)) ν *
                (-1 : ℤ) ^ (F.val.card + 1) by
              rw [combCoeff_def, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
            combCoeff_boxFinset, if_congr ⟨fun h i ↦ (Nat.add_right_cancel (h i)).symm,
              fun h i ↦ by rw [h i]⟩ rfl rfl]
          split_ifs <;> simp
        · simp [hF]

/-- **Staircase intersection characterization**: every multi-index `ν` with nonzero Dyn–Floater
combination coefficient `combCoeff A ν ≠ 0` is the coordinatewise infimum of a nonempty subset of
`maximalElements A`. -/
theorem combCoeff_ne_zero_mem_intersections {d : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : IsLowerFinset A) {ν : Fin d → ℕ} (hν : combCoeff A ν ≠ 0) :
    ∃ (F : Finset (Fin d → ℕ)) (hF : F.Nonempty),
      F ⊆ maximalElements A ∧ ∀ i : Fin d, ν i = F.inf' hF (fun μ ↦ μ i) := by
  rw [combCoeff_eq_sum_maximalElements hA ν] at hν
  obtain ⟨⟨F, hF_mem⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  by_cases hF : F.Nonempty
  · simp only [hF, ↓reduceDIte] at hterm
    by_cases hinf : ∀ i : Fin d, F.inf' hF (fun μ ↦ μ i) = ν i
    · exact ⟨F, hF, Finset.mem_powerset.mp hF_mem, fun i ↦ (hinf i).symm⟩
    · simp [hinf] at hterm
  · simp [hF] at hterm

/-- **Staircase interpolation identity**: for every finite lower set `A`, the lower-set
interpolation polynomial `I_A f` equals the inclusion–exclusion sum of box interpolants over
nonempty intersections of maximal boxes of `A`. -/
theorem lowerInterpPoly_eq_staircaseSum {d : ℕ} (p : Fin d → ℕ → ℝ)
    {A : Finset (Fin d → ℕ)} (hA : IsLowerFinset A) (f : (Fin d → ℝ) → ℝ) :
    lowerInterpPoly p A f =
      ∑ F ∈ (maximalElements A).powerset.attach,
        if hF : F.val.Nonempty then
          ((-1 : ℝ) ^ (F.val.card + 1)) •
            boxInterpPoly p (fun i ↦ F.val.inf' hF (fun μ ↦ μ i) + 1) f
        else 0 := by
  rw [lowerInterpPoly_eq_combSum p hA f, show
      (∑ ν ∈ A, (combCoeff A ν : ℝ) • boxInterpPoly p (fun i ↦ ν i + 1) f) =
      ∑ ν ∈ A, ∑ F ∈ (maximalElements A).powerset.attach,
        if hF : F.val.Nonempty then
          if (∀ i : Fin d, F.val.inf' hF (fun μ ↦ μ i) = ν i) then
            ((-1 : ℝ) ^ (F.val.card + 1)) • boxInterpPoly p (fun i ↦ ν i + 1) f
          else 0
        else 0 from Finset.sum_congr rfl fun ν _ ↦ by
      rw [combCoeff_eq_sum_maximalElements hA ν, Int.cast_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun F _ ↦ by
        by_cases hF : F.val.Nonempty <;> [simp only [hF, ↓reduceDIte]; simp [hF]]; split_ifs <;>
            simp,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  by_cases hF : F.val.Nonempty
  · simp only [hF, ↓reduceDIte]
    let ν₀ : Fin d → ℕ := fun i ↦ F.val.inf' hF (fun μ ↦ μ i)
    have ⟨μ₀, hμ₀⟩ := hF
    rw [Finset.sum_eq_single ν₀]
    · simp [ν₀]
    · intro ν _ hne
      simp [show ¬ ∀ i : Fin d, F.val.inf' hF (fun μ ↦ μ i) = ν i from
        fun h ↦ hne (funext fun i ↦ (h i).symm)]
    · exact fun h ↦ absurd (hA.mem_of_le (mem_maximalElements.mp
        (Finset.mem_powerset.mp F.property hμ₀)).1
        fun i ↦ Finset.inf'_le (fun μ : Fin d → ℕ ↦ μ i) hμ₀) h
  · simp [hF]

end LowerGrid

end
