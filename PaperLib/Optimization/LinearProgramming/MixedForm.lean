module

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Mixed Equality--Inequality Linear Programming Duality and Bilevel Reformulation

This module develops primal–dual linear programming theory for mixed equality- and
inequality-constrained linear programs with sign-unrestricted primal variables
$\min \{c^\top x : A_{\mathrm{eq}} x = b_{\mathrm{eq}},\;
A_{\mathrm{ineq}} x \ge b_{\mathrm{ineq}}\}$ ($x \in K^n$) and dual
$\max \{b_{\mathrm{eq}}^\top y_{\mathrm{eq}} + b_{\mathrm{ineq}}^\top y_{\mathrm{ineq}} :
A_{\mathrm{eq}}^\top y_{\mathrm{eq}} + A_{\mathrm{ineq}}^\top y_{\mathrm{ineq}} = c,\;
y_{\mathrm{ineq}} \ge 0\}$ ($y_{\mathrm{eq}} \in K^{m_1}$, $y_{\mathrm{ineq}} \in K^{m_2}$),
together with single-level strong-duality reformulations of parametric bilevel mixed LPs:

1. **Primal–dual definitions and API**: mixed-form primal feasibility
   (`IsMixedLPPrimalFeasible`), primal optimality (`IsMixedLPPrimalOptimal`), dual feasibility
   (`IsMixedLPDualFeasible`), and dual optimality (`IsMixedLPDualOptimal`), with `_def`,
   `@[simp, grind =] _iff`, field projections, and pure-inequality / pure-equality specializations.
2. **Weak duality, gap identity, and complementary slackness**: weak duality over ordered
   commutative semirings (`mixedLP_weak_duality`), exact duality-gap identities over commutative
   rings (`mixedLP_primalObj_sub_dualObj_eq`, `mixedLP_primalObj_sub_dualObj_eq_of_feasible`), and
   complementary slackness characterizations (`mixedLP_complementary_slackness_iff`,
   `isMixedLPPrimalOptimal_of_complementary_slackness`,
   `isMixedLPDualOptimal_of_complementary_slackness`).
3. **Unconditional strong duality over linearly ordered fields**: block-row reduction to
   `UnrestrictedDual` via `Matrix.fromRows (Matrix.fromRows A_eq (-A_eq)) A_ineq` and
   `Sum.elim (Sum.elim b_eq (-b_eq)) b_ineq`, yielding universal lower-bound duality
   (`forall_le_dotProduct_iff_exists_isMixedLPDualFeasible`), primal/dual optimality transfer,
   zero-gap characterizations (`isMixedLPPrimalOptimal_iff_exists_isMixedLPDualFeasible_eq`,
   `isMixedLPDualOptimal_iff_exists_isMixedLPPrimalFeasible_eq`), simultaneous attainment from
   joint feasibility or boundedness below, and real `sInf`/`sSup` optimal-value identities.
4. **Parametric bilevel mixed-LP strong-duality reformulation**: exact equivalence between
   bilevel feasibility with a mixed-LP lower-level problem and single-level primal–dual zero-gap
   (or complementary-slackness) feasibility (`mixedLP_bilevel_feasible_iff_exists_strongDual`,
   `mixedLP_bilevel_feasible_iff_exists_kkt`), equality of upper-level objective images
   (`mixedLP_bilevel_objImage_eq_strongDual_objImage`), and real infimal-value equality
   (`sInf_mixedLP_bilevel_eq_sInf_strongDual`).
5. **Nontrivial `Fin 2` witnesses and hypothesis sharpness**: a coupled `Fin 2` mixed-LP
   strong-duality witness realizing strictly negative primal and equality-dual coordinates
   (`exists_mixedLPStrongDuality_neg_coord_witness_fin2`), and sharpness counterexamples showing
   that omitting `0 ≤ y_ineq i` breaks weak duality (`b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq > c ⬝ᵥ x`).

## Main declarations

- `LinearProgramming.IsMixedLPPrimalFeasible`,
  `LinearProgramming.IsMixedLPPrimalOptimal`,
  `LinearProgramming.IsMixedLPDualFeasible`,
  `LinearProgramming.IsMixedLPDualOptimal`.
- `LinearProgramming.mixedLP_weak_duality`,
  `LinearProgramming.mixedLP_primalObj_sub_dualObj_eq`,
  `LinearProgramming.mixedLP_primalObj_sub_dualObj_eq_of_feasible`,
  `LinearProgramming.mixedLP_complementary_slackness_iff`,
  `LinearProgramming.isMixedLPPrimalOptimal_of_complementary_slackness`,
  `LinearProgramming.isMixedLPDualOptimal_of_complementary_slackness`.
- `LinearProgramming.exists_isMixedLPDualFeasible_le_dotProduct_of_forall_le`,
  `LinearProgramming.forall_le_dotProduct_iff_exists_isMixedLPDualFeasible`,
  `LinearProgramming.exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal`,
  `LinearProgramming.exists_isMixedLPDualOptimal_of_isMixedLPPrimalOptimal`,
  `LinearProgramming.exists_isMixedLPPrimalFeasible_of_isMixedLPDualOptimal`,
  `LinearProgramming.exists_isMixedLPPrimalOptimal_of_isMixedLPDualOptimal`,
  `LinearProgramming.isMixedLPPrimalOptimal_iff_exists_isMixedLPDualFeasible_eq`,
  `LinearProgramming.isMixedLPDualOptimal_iff_exists_isMixedLPPrimalFeasible_eq`,
  `LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_feasible`,
  `LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow`,
  `LinearProgramming.IsMixedLPPrimalOptimal.dotProduct_eq_sInf`,
  `LinearProgramming.IsMixedLPDualOptimal.dotProduct_eq_sSup`,
  `LinearProgramming.sInf_mixedLPPrimalObj_eq_sSup_mixedLPDualObj_of_feasible`,
  `LinearProgramming.sInf_mixedLPPrimalObj_eq_sSup_mixedLPDualObj_of_bddBelow`.
- `LinearProgramming.mixedLP_bilevel_feasible_iff_exists_strongDual`,
  `LinearProgramming.mixedLP_bilevel_feasible_iff_exists_kkt`,
  `LinearProgramming.mixedLP_bilevel_objImage_eq_strongDual_objImage`,
  `LinearProgramming.mixedLP_bilevel_image_eq_strongDual_image`,
  `LinearProgramming.sInf_mixedLP_bilevel_eq_sInf_strongDual`,
  `LinearProgramming.sInf_mixedLP_bilevel_image_eq_sInf_strongDual_image`.
- `LinearProgramming.exists_mixedLPStrongDuality_neg_coord_witness_fin2`,
  `LinearProgramming.exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2`,
  `LinearProgramming.exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2_rat`,
  `LinearProgramming.exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2_real`.

## References

* Dongwei Zhao, Vladimir Dvorkin, Stefanos Delikaraoglou, Alberto J. Lamadrid L., Audun
  Botterud, *Uncertainty-Informed Renewable Energy Scheduling: A Scalable Bilevel Framework*,
  arXiv:2312.03868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Mixed equality--inequality LP definitions and basic API -/

section MixedLPPrimalDefs
variable {m₁ m₂ n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a mixed equality–inequality LP with sign-unrestricted variables:
`A_eq *ᵥ x = b_eq` and `b_ineq i ≤ (A_ineq *ᵥ x) i` for all `i`. -/
def IsMixedLPPrimalFeasible (A_eq : Matrix m₁ n R) (b_eq : m₁ → R)
    (A_ineq : Matrix m₂ n R) (b_ineq : m₂ → R) (x : n → R) : Prop :=
  A_eq *ᵥ x = b_eq ∧ ∀ i, b_ineq i ≤ (A_ineq *ᵥ x) i

lemma isMixedLPPrimalFeasible_def (A_eq : Matrix m₁ n R) (b_eq : m₁ → R)
    (A_ineq : Matrix m₂ n R) (b_ineq : m₂ → R) (x : n → R) :
    IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x =
      (A_eq *ᵥ x = b_eq ∧ ∀ i, b_ineq i ≤ (A_ineq *ᵥ x) i) := rfl

variable {A_eq : Matrix m₁ n R} {b_eq : m₁ → R} {A_ineq : Matrix m₂ n R} {b_ineq : m₂ → R}
  {c x x' : n → R}

@[simp, grind =] lemma isMixedLPPrimalFeasible_iff :
    IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ↔
      A_eq *ᵥ x = b_eq ∧ ∀ i, b_ineq i ≤ (A_ineq *ᵥ x) i := .rfl

/-- A mixed-LP primal feasible vector satisfies the equality constraints `A_eq *ᵥ x = b_eq`. -/
theorem IsMixedLPPrimalFeasible.mulVec_eq
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x) :
    A_eq *ᵥ x = b_eq := hx.1

/-- A mixed-LP primal feasible vector satisfies `b_ineq i ≤ (A_ineq *ᵥ x) i` for every `i`. -/
theorem IsMixedLPPrimalFeasible.le_mulVec
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x) (i : m₂) :
    b_ineq i ≤ (A_ineq *ᵥ x) i := hx.2 i

/-- Mixed-LP primal feasibility implies unrestricted-variable inequality primal feasibility for the
inequality subsystem `(A_ineq, b_ineq)`. -/
theorem IsMixedLPPrimalFeasible.to_isUnrestrictedIneqPrimalFeasible
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x) :
    IsUnrestrictedIneqPrimalFeasible A_ineq b_ineq x := hx.le_mulVec

/-- Primal optimality for a mixed equality–inequality LP: `x` is primal feasible and minimizes
`c ⬝ᵥ x` over all primal feasible vectors. -/
def IsMixedLPPrimalOptimal (A_eq : Matrix m₁ n R) (b_eq : m₁ → R)
    (A_ineq : Matrix m₂ n R) (b_ineq : m₂ → R) (c : n → R) (x : n → R) : Prop :=
  IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
    ∀ x', IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isMixedLPPrimalOptimal_def (A_eq : Matrix m₁ n R) (b_eq : m₁ → R)
    (A_ineq : Matrix m₂ n R) (b_ineq : m₂ → R) (c : n → R) (x : n → R) :
    IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x =
      (IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
        ∀ x', IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isMixedLPPrimalOptimal_iff :
    IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ↔
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
        ∀ x', IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- A mixed-LP primal optimal vector is primal feasible. -/
theorem IsMixedLPPrimalOptimal.isMixedLPPrimalFeasible
    (hx : IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x) :
    IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x := hx.1

/-- A mixed-LP primal optimal vector minimizes `c ⬝ᵥ x` over all feasible vectors. -/
theorem IsMixedLPPrimalOptimal.le_dotProduct
    (hx : IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x)
    (hx' : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x') :
    c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

/-- With an empty equality block `m₁ = Empty`, mixed-LP primal feasibility reduces to
unrestricted-variable inequality primal feasibility. -/
theorem isMixedLPPrimalFeasible_empty_eq_iff :
    IsMixedLPPrimalFeasible (0 : Matrix Empty n R) 0 A_ineq b_ineq x ↔
      IsUnrestrictedIneqPrimalFeasible A_ineq b_ineq x := by
  simp [isMixedLPPrimalFeasible_iff, isUnrestrictedIneqPrimalFeasible_iff]

/-- With an empty inequality block `m₂ = Empty`, mixed-LP primal feasibility reduces to the linear
equality system `A_eq *ᵥ x = b_eq`. -/
theorem isMixedLPPrimalFeasible_empty_ineq_iff :
    IsMixedLPPrimalFeasible A_eq b_eq (0 : Matrix Empty n R) 0 x ↔ A_eq *ᵥ x = b_eq := by
  simp [isMixedLPPrimalFeasible_iff]

end MixedLPPrimalDefs

section MixedLPDualDefs
variable {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a mixed equality–inequality LP:
`A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c` and `0 ≤ y_ineq i` for all `i` (with `y_eq` unrestricted
in sign). -/
def IsMixedLPDualFeasible (A_eq : Matrix m₁ n R) (A_ineq : Matrix m₂ n R) (c : n → R)
    (y_eq : m₁ → R) (y_ineq : m₂ → R) : Prop :=
  A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c ∧ ∀ i, 0 ≤ y_ineq i

lemma isMixedLPDualFeasible_def (A_eq : Matrix m₁ n R) (A_ineq : Matrix m₂ n R) (c : n → R)
    (y_eq : m₁ → R) (y_ineq : m₂ → R) :
    IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq =
      (A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c ∧ ∀ i, 0 ≤ y_ineq i) := rfl

variable {A_eq : Matrix m₁ n R} {A_ineq : Matrix m₂ n R} {b_eq : m₁ → R} {b_ineq : m₂ → R}
  {c : n → R} {y_eq y_eq' : m₁ → R} {y_ineq y_ineq' : m₂ → R}

@[simp, grind =] lemma isMixedLPDualFeasible_iff :
    IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ↔
      A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c ∧ ∀ i, 0 ≤ y_ineq i := .rfl

/-- A mixed-LP dual feasible pair `(y_eq, y_ineq)` satisfies
`A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c`. -/
theorem IsMixedLPDualFeasible.transpose_mulVec_add_eq
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c := hy.1

/-- Every inequality multiplier coordinate `y_ineq i` of a mixed-LP dual feasible pair is
nonnegative. -/
theorem IsMixedLPDualFeasible.nonneg
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) (i : m₂) :
    0 ≤ y_ineq i := hy.2 i

/-- Dual optimality for a mixed equality–inequality LP: `(y_eq, y_ineq)` is dual feasible and
maximizes `b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq` over all dual feasible pairs. -/
def IsMixedLPDualOptimal (A_eq : Matrix m₁ n R) (A_ineq : Matrix m₂ n R)
    (b_eq : m₁ → R) (b_ineq : m₂ → R) (c : n → R) (y_eq : m₁ → R) (y_ineq : m₂ → R) : Prop :=
  IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
    ∀ y_eq' y_ineq', IsMixedLPDualFeasible A_eq A_ineq c y_eq' y_ineq' →
      b_eq ⬝ᵥ y_eq' + b_ineq ⬝ᵥ y_ineq' ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq

lemma isMixedLPDualOptimal_def (A_eq : Matrix m₁ n R) (A_ineq : Matrix m₂ n R)
    (b_eq : m₁ → R) (b_ineq : m₂ → R) (c : n → R) (y_eq : m₁ → R) (y_ineq : m₂ → R) :
    IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq =
      (IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
        ∀ y_eq' y_ineq', IsMixedLPDualFeasible A_eq A_ineq c y_eq' y_ineq' →
          b_eq ⬝ᵥ y_eq' + b_ineq ⬝ᵥ y_ineq' ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq) := rfl

@[simp, grind =] lemma isMixedLPDualOptimal_iff :
    IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq ↔
      IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
        ∀ y_eq' y_ineq', IsMixedLPDualFeasible A_eq A_ineq c y_eq' y_ineq' →
          b_eq ⬝ᵥ y_eq' + b_ineq ⬝ᵥ y_ineq' ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := .rfl

/-- A mixed-LP dual optimal pair is dual feasible. -/
theorem IsMixedLPDualOptimal.isMixedLPDualFeasible
    (hy : IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq) :
    IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq := hy.1

/-- A mixed-LP dual optimal pair maximizes `b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq` over all dual
feasible pairs. -/
theorem IsMixedLPDualOptimal.dotProduct_le
    (hy : IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq)
    (hy' : IsMixedLPDualFeasible A_eq A_ineq c y_eq' y_ineq') :
    b_eq ⬝ᵥ y_eq' + b_ineq ⬝ᵥ y_ineq' ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq :=
  hy.2 y_eq' y_ineq' hy'

/-- With an empty equality block `m₁ = Empty`, mixed-LP dual feasibility reduces to
unrestricted-variable inequality dual feasibility for `y_ineq`. -/
theorem isMixedLPDualFeasible_empty_eq_iff {y_eq : Empty → R} :
    IsMixedLPDualFeasible (0 : Matrix Empty n R) A_ineq c y_eq y_ineq ↔
      IsUnrestrictedIneqDualFeasible A_ineq c y_ineq := by
  simp [isMixedLPDualFeasible_iff, isUnrestrictedIneqDualFeasible_iff]

/-- With an empty inequality block `m₂ = Empty`, mixed-LP dual feasibility reduces to the transpose
equality system `A_eqᵀ *ᵥ y_eq = c`. -/
theorem isMixedLPDualFeasible_empty_ineq_iff {y_ineq : Empty → R} :
    IsMixedLPDualFeasible A_eq (0 : Matrix Empty n R) c y_eq y_ineq ↔ A_eqᵀ *ᵥ y_eq = c := by
  simp [isMixedLPDualFeasible_iff]

end MixedLPDualDefs

/-! ### Weak duality, gap identity, and complementary slackness -/

section MixedLPWeakDuality
variable {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
  [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- **Mixed equality--inequality weak LP duality** over an ordered commutative semiring: for any
primal feasible `x` and dual feasible `(y_eq, y_ineq)`,
`b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq ≤ c ⬝ᵥ x`. -/
theorem mixedLP_weak_duality
    {A_eq : Matrix m₁ n R} {b_eq : m₁ → R} {A_ineq : Matrix m₂ n R} {b_ineq : m₂ → R}
    {c x : n → R} {y_eq : m₁ → R} {y_ineq : m₂ → R}
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq ≤ c ⬝ᵥ x := by
  have hineq : b_ineq ⬝ᵥ y_ineq ≤ (A_ineq *ᵥ x) ⬝ᵥ y_ineq :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx.le_mulVec i) (hy.nonneg i)
  have hsum : b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq ≤
      (A_eq *ᵥ x) ⬝ᵥ y_eq + (A_ineq *ᵥ x) ⬝ᵥ y_ineq := by
    rw [hx.mulVec_eq]
    exact add_le_add_right hineq _
  have hswap₁ : (A_eq *ᵥ x) ⬝ᵥ y_eq = (A_eqᵀ *ᵥ y_eq) ⬝ᵥ x := by
    rw [dotProduct_comm (A_eq *ᵥ x) y_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hswap₂ : (A_ineq *ᵥ x) ⬝ᵥ y_ineq = (A_ineqᵀ *ᵥ y_ineq) ⬝ᵥ x := by
    rw [dotProduct_comm (A_ineq *ᵥ x) y_ineq, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  refine hsum.trans_eq ?_
  rw [hswap₁, hswap₂, ← add_dotProduct, hy.transpose_mulVec_add_eq]

end MixedLPWeakDuality

section MixedLPComplementarySlackness
variable {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂] [Fintype n] [CommRing R]

/-- **Exact algebraic duality-gap identity** for a mixed equality–inequality LP over any
commutative ring: for arbitrary `x`, `y_eq`, `y_ineq`,
`c ⬝ᵥ x - (b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq)` decomposes into the dual stationarity residual,
primal equality residual, and primal inequality slack paired with `y_ineq`. -/
theorem mixedLP_primalObj_sub_dualObj_eq
    (A_eq : Matrix m₁ n R) (b_eq : m₁ → R) (A_ineq : Matrix m₂ n R) (b_ineq : m₂ → R)
    (c x : n → R) (y_eq : m₁ → R) (y_ineq : m₂ → R) :
    c ⬝ᵥ x - (b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq) =
      (c - (A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq)) ⬝ᵥ x +
        (A_eq *ᵥ x - b_eq) ⬝ᵥ y_eq + (A_ineq *ᵥ x - b_ineq) ⬝ᵥ y_ineq := by
  have hswap₁ : (A_eqᵀ *ᵥ y_eq) ⬝ᵥ x = (A_eq *ᵥ x) ⬝ᵥ y_eq := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hswap₂ : (A_ineqᵀ *ᵥ y_ineq) ⬝ᵥ x = (A_ineq *ᵥ x) ⬝ᵥ y_ineq := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [sub_dotProduct, add_dotProduct, sub_dotProduct, sub_dotProduct, hswap₁, hswap₂]
  ring

/-- When `A_eq *ᵥ x = b_eq` and `A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c`, the primal–dual objective
gap simplifies to `(A_ineq *ᵥ x - b_ineq) ⬝ᵥ y_ineq`. -/
theorem mixedLP_primalObj_sub_dualObj_eq_of_feasible
    {A_eq : Matrix m₁ n R} {b_eq : m₁ → R} {A_ineq : Matrix m₂ n R} {b_ineq : m₂ → R}
    {c x : n → R} {y_eq : m₁ → R} {y_ineq : m₂ → R}
    (hx : A_eq *ᵥ x = b_eq) (hy : A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c) :
    c ⬝ᵥ x - (b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq) = (A_ineq *ᵥ x - b_ineq) ⬝ᵥ y_ineq := by
  rw [mixedLP_primalObj_sub_dualObj_eq, hx, hy, sub_self, sub_self, zero_dotProduct,
    zero_dotProduct, add_zero, zero_add]

variable [PartialOrder R]

/-- For primal feasible `x` and dual feasible `(y_eq, y_ineq)`, the objective gap equals
`(A_ineq *ᵥ x - b_ineq) ⬝ᵥ y_ineq`. -/
theorem IsMixedLPPrimalFeasible.primalObj_sub_dualObj_eq_of_dualFeasible
    {A_eq : Matrix m₁ n R} {b_eq : m₁ → R} {A_ineq : Matrix m₂ n R} {b_ineq : m₂ → R}
    {c x : n → R} {y_eq : m₁ → R} {y_ineq : m₂ → R}
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    c ⬝ᵥ x - (b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq) = (A_ineq *ᵥ x - b_ineq) ⬝ᵥ y_ineq :=
  mixedLP_primalObj_sub_dualObj_eq_of_feasible hx.mulVec_eq hy.transpose_mulVec_add_eq

variable [IsOrderedRing R]
  {A_eq : Matrix m₁ n R} {b_eq : m₁ → R} {A_ineq : Matrix m₂ n R} {b_ineq : m₂ → R}
  {c x : n → R} {y_eq : m₁ → R} {y_ineq : m₂ → R}

/-- **Complementary slackness characterization** for mixed equality–inequality LPs: for primal
feasible `x` and dual feasible `(y_eq, y_ineq)`,
`c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq` iff `((A_ineq *ᵥ x) i - b_ineq i) * y_ineq i = 0`
for all `i`. -/
theorem mixedLP_complementary_slackness_iff
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq ↔
      ∀ i, ((A_ineq *ᵥ x) i - b_ineq i) * y_ineq i = 0 := by
  rw [← sub_eq_zero, hx.primalObj_sub_dualObj_eq_of_dualFeasible hy, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (show 0 ≤ (A_ineq *ᵥ x - b_ineq) i from sub_nonneg.mpr (hx.le_mulVec i))
        (hy.nonneg i)]
  simp

/-- Complementary slackness certifies primal optimality for a mixed equality–inequality LP. -/
theorem isMixedLPPrimalOptimal_of_complementary_slackness
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq)
    (hcs : ∀ i, ((A_ineq *ᵥ x) i - b_ineq i) * y_ineq i = 0) :
    IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x :=
  ⟨hx, fun _ hx' ↦
    ((mixedLP_complementary_slackness_iff hx hy).mpr hcs).trans_le
      (mixedLP_weak_duality hx' hy)⟩

/-- Complementary slackness certifies dual optimality for a mixed equality–inequality LP. -/
theorem isMixedLPDualOptimal_of_complementary_slackness
    (hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq)
    (hcs : ∀ i, ((A_ineq *ᵥ x) i - b_ineq i) * y_ineq i = 0) :
    IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq :=
  ⟨hy, fun _ _ hy' ↦
    (mixedLP_weak_duality hx hy').trans_eq
      ((mixedLP_complementary_slackness_iff hx hy).mpr hcs)⟩

end MixedLPComplementarySlackness

/-! ### Unconditional strong duality over linearly ordered fields -/

section MixedLPStrongDuality
variable {m₁ m₂ n K : Type*}

private def mixedMatrix [Neg K] (A_eq : Matrix m₁ n K) (A_ineq : Matrix m₂ n K) :
    Matrix ((m₁ ⊕ m₁) ⊕ m₂) n K :=
  Matrix.fromRows (Matrix.fromRows A_eq (-A_eq)) A_ineq

private def mixedRhs [Neg K] (b_eq : m₁ → K) (b_ineq : m₂ → K) :
    (m₁ ⊕ m₁) ⊕ m₂ → K :=
  Sum.elim (Sum.elim b_eq (-b_eq)) b_ineq

private def unmixDualEq [Sub K] (u : (m₁ ⊕ m₁) ⊕ m₂ → K) : m₁ → K :=
  fun i ↦ u (.inl (.inl i)) - u (.inl (.inr i))

private def unmixDualIneq (u : (m₁ ⊕ m₁) ⊕ m₂ → K) : m₂ → K :=
  fun i ↦ u (.inr i)

private def mixedDualVec [Zero K] [Neg K] [LinearOrder K]
    (y_eq : m₁ → K) (y_ineq : m₂ → K) : (m₁ ⊕ m₁) ⊕ m₂ → K :=
  Sum.elim (Sum.elim (fun i ↦ max (y_eq i) 0) (fun i ↦ max (-y_eq i) 0)) y_ineq

section
variable [Fintype n] [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]

private lemma isUnrestrictedIneqPrimalFeasible_mixedMatrix_iff
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {x : n → K} :
    IsUnrestrictedIneqPrimalFeasible (mixedMatrix A_eq A_ineq) (mixedRhs b_eq b_ineq) x ↔
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x := by
  rw [mixedMatrix, mixedRhs, isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    isUnrestrictedIneqPrimalFeasible_fromRows_iff, isMixedLPPrimalFeasible_iff]
  refine and_congr_left' ⟨fun ⟨h1, h2⟩ ↦ funext fun i ↦ le_antisymm ?_ (h1 i),
    fun h ↦ ⟨fun i ↦ (congrFun h i).ge, fun i ↦ ?_⟩⟩
  · have hi := h2 i
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at hi
    exact hi
  · rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]
    exact (congrFun h i).le

private lemma isMixedLPPrimalOptimal_iff_unrestricted
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c x : n → K} :
    IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ↔
      IsUnrestrictedIneqPrimalOptimal (mixedMatrix A_eq A_ineq) (mixedRhs b_eq b_ineq) c x := by
  simp only [isMixedLPPrimalOptimal_iff, isUnrestrictedIneqPrimalOptimal_iff,
    isUnrestrictedIneqPrimalFeasible_mixedMatrix_iff]

end

section
variable [Fintype m₁] [Fintype m₂] [CommRing K]

private lemma mixedMatrix_transpose_mulVec (A_eq : Matrix m₁ n K) (A_ineq : Matrix m₂ n K)
    (u : (m₁ ⊕ m₁) ⊕ m₂ → K) :
    (mixedMatrix A_eq A_ineq)ᵀ *ᵥ u =
      A_eqᵀ *ᵥ unmixDualEq u + A_ineqᵀ *ᵥ unmixDualIneq u := by
  have hu : u = Sum.elim (Sum.elim (fun i ↦ u (.inl (.inl i))) (fun i ↦ u (.inl (.inr i))))
      (fun i ↦ u (.inr i)) := by
    ext ((i | i) | i) <;> rfl
  nth_rw 1 [hu]
  rw [mixedMatrix, fromRows_transpose_mulVec, fromRows_transpose_mulVec,
    Matrix.transpose_neg, Matrix.neg_mulVec, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
  rfl

private lemma mixedRhs_dotProduct (b_eq : m₁ → K) (b_ineq : m₂ → K)
    (u : (m₁ ⊕ m₁) ⊕ m₂ → K) :
    mixedRhs b_eq b_ineq ⬝ᵥ u =
      b_eq ⬝ᵥ unmixDualEq u + b_ineq ⬝ᵥ unmixDualIneq u := by
  have hu : u = Sum.elim (Sum.elim (fun i ↦ u (.inl (.inl i))) (fun i ↦ u (.inl (.inr i))))
      (fun i ↦ u (.inr i)) := by
    ext ((i | i) | i) <;> rfl
  nth_rw 1 [hu]
  rw [mixedRhs, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim,
    neg_dotProduct, ← sub_eq_add_neg, ← dotProduct_sub]
  rfl

end

private lemma unmixDualIneq_mixedDualVec [Zero K] [Neg K] [LinearOrder K]
    (y_eq : m₁ → K) (y_ineq : m₂ → K) :
    unmixDualIneq (mixedDualVec y_eq y_ineq) = y_ineq := rfl

section
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

private lemma unmixDualEq_mixedDualVec (y_eq : m₁ → K) (y_ineq : m₂ → K) :
    unmixDualEq (mixedDualVec y_eq y_ineq) = y_eq := by
  ext i
  simp only [unmixDualEq, mixedDualVec, Sum.elim_inl, Sum.elim_inr]
  rcases le_total 0 (y_eq i) with hy | hy
  · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
  · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]

end

section
variable [Fintype m₁] [Fintype m₂] [CommRing K] [PartialOrder K]

private lemma isMixedLPDualFeasible_unmix {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K}
    {c : n → K} {u : (m₁ ⊕ m₁) ⊕ m₂ → K}
    (hu : IsUnrestrictedIneqDualFeasible (mixedMatrix A_eq A_ineq) c u) :
    IsMixedLPDualFeasible A_eq A_ineq c (unmixDualEq u) (unmixDualIneq u) :=
  ⟨by rw [← mixedMatrix_transpose_mulVec, hu.transpose_mulVec_eq], fun i ↦ hu.nonneg (.inr i)⟩

end

section
variable [Fintype m₁] [Fintype m₂] [CommRing K] [LinearOrder K] [IsOrderedAddMonoid K]

private lemma isUnrestrictedIneqDualFeasible_mixedDualVec
    {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K} {c : n → K}
    {y_eq : m₁ → K} {y_ineq : m₂ → K}
    (hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    IsUnrestrictedIneqDualFeasible (mixedMatrix A_eq A_ineq) c (mixedDualVec y_eq y_ineq) := by
  refine ⟨?_, ?_⟩
  · rw [mixedMatrix_transpose_mulVec, unmixDualEq_mixedDualVec, unmixDualIneq_mixedDualVec,
      hy.transpose_mulVec_add_eq]
  · rintro ((i | i) | i)
    · simp [mixedDualVec]
    · simp [mixedDualVec]
    · exact hy.nonneg i

private lemma isMixedLPDualOptimal_unmix {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K}
    {b_eq : m₁ → K} {b_ineq : m₂ → K} {c : n → K} {u : (m₁ ⊕ m₁) ⊕ m₂ → K}
    (hu : IsUnrestrictedIneqDualOptimal (mixedMatrix A_eq A_ineq) (mixedRhs b_eq b_ineq) c u) :
    IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c (unmixDualEq u) (unmixDualIneq u) := by
  refine ⟨isMixedLPDualFeasible_unmix hu.isUnrestrictedIneqDualFeasible, fun y_eq' y_ineq' hy' ↦ ?_⟩
  have hle := hu.dotProduct_le (isUnrestrictedIneqDualFeasible_mixedDualVec hy')
  rwa [mixedRhs_dotProduct, mixedRhs_dotProduct,
    unmixDualEq_mixedDualVec, unmixDualIneq_mixedDualVec] at hle

private lemma isUnrestrictedIneqDualOptimal_mixedDualVec
    {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K} {b_eq : m₁ → K} {b_ineq : m₂ → K}
    {c : n → K} {y_eq : m₁ → K} {y_ineq : m₂ → K}
    (hy : IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq) :
    IsUnrestrictedIneqDualOptimal (mixedMatrix A_eq A_ineq) (mixedRhs b_eq b_ineq) c
      (mixedDualVec y_eq y_ineq) := by
  refine ⟨isUnrestrictedIneqDualFeasible_mixedDualVec hy.isMixedLPDualFeasible, fun u' hu' ↦ ?_⟩
  have hle := hy.dotProduct_le (isMixedLPDualFeasible_unmix hu')
  rwa [mixedRhs_dotProduct, mixedRhs_dotProduct,
    unmixDualEq_mixedDualVec, unmixDualIneq_mixedDualVec]

end

variable [Fintype m₁] [Fintype m₂] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over any linearly ordered field `K`, if a mixed equality–inequality LP is primal feasible and
its objective is bounded below by `δ`, then there exists a dual feasible pair `(y_eq, y_ineq)`
with `δ ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem exists_isMixedLPDualFeasible_le_dotProduct_of_forall_le
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c : n → K} {δ : K}
    (hfeas : ∃ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hbound : ∀ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x → δ ≤ c ⬝ᵥ x) :
    ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
      IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
        δ ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨u, hu, hδ⟩ := exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le
    ⟨x₀, isUnrestrictedIneqPrimalFeasible_mixedMatrix_iff.mpr hx₀⟩
    fun x hx ↦ hbound x (isUnrestrictedIneqPrimalFeasible_mixedMatrix_iff.mp hx)
  rw [mixedRhs_dotProduct] at hδ
  exact ⟨unmixDualEq u, unmixDualIneq u, isMixedLPDualFeasible_unmix hu, hδ⟩

/-- **Universal lower-bound duality** for mixed equality–inequality LPs over any linearly ordered
field `K`: assuming primal feasibility `hP`, a scalar `γ : K` lower-bounds `c ⬝ᵥ x` over all
primal feasible vectors `x` if and only if there exists a dual feasible pair `(y_eq, y_ineq)` with
`γ ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem forall_le_dotProduct_iff_exists_isMixedLPDualFeasible
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c : n → K} {γ : K}
    (hP : ∃ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x) :
    (∀ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x → γ ≤ c ⬝ᵥ x) ↔
      ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
        IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
          γ ≤ b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq :=
  ⟨exists_isMixedLPDualFeasible_le_dotProduct_of_forall_le hP,
    fun ⟨_, _, hy, hγ⟩ _ hx ↦ hγ.trans (mixedLP_weak_duality hx hy)⟩

/-- **Mixed-LP strong duality (primal optimal to dual feasible)**: over any linearly ordered field
`K`, every primal optimal `x` admits a dual feasible pair `(y_eq, y_ineq)` with
`b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq = c ⬝ᵥ x`. -/
theorem exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c x : n → K}
    (hx : IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x) :
    ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
      IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
        b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq = c ⬝ᵥ x := by
  obtain ⟨u, hu, hEq⟩ := exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
    (isMixedLPPrimalOptimal_iff_unrestricted.mp hx)
  rw [mixedRhs_dotProduct] at hEq
  exact ⟨unmixDualEq u, unmixDualIneq u, isMixedLPDualFeasible_unmix hu, hEq⟩

/-- **Mixed-LP strong duality (primal optimal to dual optimal)**: over any linearly ordered field
`K`, every primal optimal `x` admits a dual optimal pair `(y_eq, y_ineq)` with
`b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq = c ⬝ᵥ x`. -/
theorem exists_isMixedLPDualOptimal_of_isMixedLPPrimalOptimal
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c x : n → K}
    (hx : IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x) :
    ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
      IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq ∧
        b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq = c ⬝ᵥ x := by
  obtain ⟨y_eq, y_ineq, hy, hEq⟩ := exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal hx
  exact ⟨y_eq, y_ineq, ⟨hy, fun _ _ hy' ↦
    (mixedLP_weak_duality hx.isMixedLPPrimalFeasible hy').trans_eq hEq.symm⟩, hEq⟩

/-- **Mixed-LP strong duality (dual optimal to primal feasible)**: over any linearly ordered field
`K`, every dual optimal pair `(y_eq, y_ineq)` admits a primal feasible `x` with
`c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem exists_isMixedLPPrimalFeasible_of_isMixedLPDualOptimal
    {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K}
    {b_eq : m₁ → K} {b_ineq : m₂ → K} {c : n → K} {y_eq : m₁ → K} {y_ineq : m₂ → K}
    (hy : IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq) :
    ∃ x : n → K,
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
        c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  obtain ⟨x, hx, hEq⟩ := exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal
    (isUnrestrictedIneqDualOptimal_mixedDualVec hy)
  rw [mixedRhs_dotProduct, unmixDualEq_mixedDualVec, unmixDualIneq_mixedDualVec] at hEq
  exact ⟨x, isUnrestrictedIneqPrimalFeasible_mixedMatrix_iff.mp hx, hEq⟩

/-- **Mixed-LP strong duality (dual optimal to primal optimal)**: over any linearly ordered field
`K`, every dual optimal pair `(y_eq, y_ineq)` admits a primal optimal `x` with
`c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem exists_isMixedLPPrimalOptimal_of_isMixedLPDualOptimal
    {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K}
    {b_eq : m₁ → K} {b_ineq : m₂ → K} {c : n → K} {y_eq : m₁ → K} {y_ineq : m₂ → K}
    (hy : IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq) :
    ∃ x : n → K,
      IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ∧
        c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  obtain ⟨x, hx, hEq⟩ := exists_isMixedLPPrimalFeasible_of_isMixedLPDualOptimal hy
  exact ⟨x, ⟨hx, fun _ hx' ↦
    hEq.trans_le (mixedLP_weak_duality hx' hy.isMixedLPDualFeasible)⟩, hEq⟩

/-- **Zero-gap optimality characterization (mixed-LP primal)**: over any linearly ordered field `K`,
`x` is primal optimal iff `x` is primal feasible and matches some dual feasible objective value. -/
theorem isMixedLPPrimalOptimal_iff_exists_isMixedLPDualFeasible_eq
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c x : n → K} :
    IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ↔
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
        ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
          IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
            c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y_eq, y_ineq, hy, hEq⟩ ↦
    ⟨hx, fun _ hx' ↦ hEq.trans_le (mixedLP_weak_duality hx' hy)⟩⟩
  obtain ⟨y_eq, y_ineq, hy, hEq⟩ := exists_isMixedLPDualFeasible_of_isMixedLPPrimalOptimal hx
  exact ⟨hx.isMixedLPPrimalFeasible, y_eq, y_ineq, hy, hEq.symm⟩

/-- **Zero-gap optimality characterization (mixed-LP dual)**: over any linearly ordered field `K`,
`(y_eq, y_ineq)` is dual optimal iff it is dual feasible and matches some primal feasible objective
value. -/
theorem isMixedLPDualOptimal_iff_exists_isMixedLPPrimalFeasible_eq
    {A_eq : Matrix m₁ n K} {A_ineq : Matrix m₂ n K}
    {b_eq : m₁ → K} {b_ineq : m₂ → K} {c : n → K} {y_eq : m₁ → K} {y_ineq : m₂ → K} :
    IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq ↔
      IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
        ∃ x : n → K,
          IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
            c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, x, hx, hEq⟩ ↦
    ⟨hy, fun _ _ hy' ↦ (mixedLP_weak_duality hx hy').trans_eq hEq⟩⟩
  obtain ⟨x, hx, hEq⟩ := exists_isMixedLPPrimalFeasible_of_isMixedLPDualOptimal hy
  exact ⟨hy.isMixedLPDualFeasible, x, hx, hEq⟩

/-- **Unconditional strong LP duality from primal and dual feasibility** for mixed
equality–inequality LPs: over any linearly ordered field `K`, whenever the program is both primal
and dual feasible, there exist primal optimal `x` and dual optimal `(y_eq, y_ineq)` attaining
`c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem exists_isMixedLPPrimalOptimal_and_dualOptimal_of_feasible
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c : n → K}
    (hP : ∃ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hD : ∃ y_eq y_ineq, IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    ∃ (x : n → K) (y_eq : m₁ → K) (y_ineq : m₂ → K),
      IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ∧
        IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq ∧
        c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨y_eq₀, y_ineq₀, hy₀⟩ := hD
  obtain ⟨x, u, hx, hu, hEq⟩ := exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
    ⟨x₀, isUnrestrictedIneqPrimalFeasible_mixedMatrix_iff.mpr hx₀⟩
    ⟨mixedDualVec y_eq₀ y_ineq₀, isUnrestrictedIneqDualFeasible_mixedDualVec hy₀⟩
  rw [mixedRhs_dotProduct] at hEq
  exact ⟨x, unmixDualEq u, unmixDualIneq u,
    isMixedLPPrimalOptimal_iff_unrestricted.mpr hx, isMixedLPDualOptimal_unmix hu, hEq⟩

/-- **Unconditional strong LP duality from primal feasibility and boundedness below** for mixed
equality–inequality LPs: over any linearly ordered field `K`, if the program is primal feasible and
its primal objective image is bounded below, then both primal and dual attain optimality with
`c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow
    {A_eq : Matrix m₁ n K} {b_eq : m₁ → K} {A_ineq : Matrix m₂ n K} {b_ineq : m₂ → K}
    {c : n → K}
    (hfeas : ∃ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x})) :
    ∃ (x : n → K) (y_eq : m₁ → K) (y_ineq : m₂ → K),
      IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ∧
        IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq ∧
        c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  obtain ⟨δ, hδ⟩ := hbdd
  obtain ⟨y_eq₀, y_ineq₀, hy₀, -⟩ :=
    exists_isMixedLPDualFeasible_le_dotProduct_of_forall_le hfeas fun x hx ↦
      hδ ⟨x, hx, rfl⟩
  exact exists_isMixedLPPrimalOptimal_and_dualOptimal_of_feasible hfeas ⟨y_eq₀, y_ineq₀, hy₀⟩

end MixedLPStrongDuality

/-! ### Real `sInf` / `sSup` optimal-value identities -/

section MixedLPRealInfSup
variable {m₁ m₂ n : Type*}

/-- The objective value of any mixed-LP primal optimal solution over `ℝ` equals the infimum of the
primal objective image. -/
theorem IsMixedLPPrimalOptimal.dotProduct_eq_sInf [Fintype n]
    {A_eq : Matrix m₁ n ℝ} {b_eq : m₁ → ℝ} {A_ineq : Matrix m₂ n ℝ} {b_ineq : m₂ → ℝ}
    {c x : n → ℝ}
    (hx : IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x) :
    c ⬝ᵥ x = sInf ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x'}) :=
  (show IsLeast ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x'})
      (c ⬝ᵥ x) from
    ⟨⟨x, hx.isMixedLPPrimalFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.le_dotProduct hx'⟩).csInf_eq.symm

/-- The objective value of any mixed-LP dual optimal pair over `ℝ` equals the supremum of the
dual objective image. -/
theorem IsMixedLPDualOptimal.dotProduct_eq_sSup [Fintype m₁] [Fintype m₂]
    {A_eq : Matrix m₁ n ℝ} {A_ineq : Matrix m₂ n ℝ}
    {b_eq : m₁ → ℝ} {b_ineq : m₂ → ℝ} {c : n → ℝ} {y_eq : m₁ → ℝ} {y_ineq : m₂ → ℝ}
    (hy : IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq) :
    b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq =
      sSup ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ b_eq ⬝ᵥ p.1 + b_ineq ⬝ᵥ p.2) ''
        {p | IsMixedLPDualFeasible A_eq A_ineq c p.1 p.2}) :=
  (show IsGreatest ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ b_eq ⬝ᵥ p.1 + b_ineq ⬝ᵥ p.2) ''
        {p | IsMixedLPDualFeasible A_eq A_ineq c p.1 p.2})
      (b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq) from
    ⟨⟨(y_eq, y_ineq), hy.isMixedLPDualFeasible, rfl⟩,
      by rintro _ ⟨⟨y_eq', y_ineq'⟩, hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csSup_eq.symm

/-- For a mixed equality–inequality LP over `ℝ` that is both primal and dual feasible, the infimal
primal objective value equals the supremal dual objective value. -/
theorem sInf_mixedLPPrimalObj_eq_sSup_mixedLPDualObj_of_feasible
    [Fintype m₁] [Fintype m₂] [Fintype n]
    {A_eq : Matrix m₁ n ℝ} {b_eq : m₁ → ℝ} {A_ineq : Matrix m₂ n ℝ} {b_ineq : m₂ → ℝ}
    {c : n → ℝ}
    (hP : ∃ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hD : ∃ y_eq y_ineq, IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x}) =
      sSup ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ b_eq ⬝ᵥ p.1 + b_ineq ⬝ᵥ p.2) ''
        {p | IsMixedLPDualFeasible A_eq A_ineq c p.1 p.2}) := by
  obtain ⟨x, y_eq, y_ineq, hx, hy, hEq⟩ :=
    exists_isMixedLPPrimalOptimal_and_dualOptimal_of_feasible hP hD
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

/-- For a mixed equality–inequality LP over `ℝ` that is primal feasible with primal objective image
bounded below, the infimal primal objective value equals the supremal dual objective value. -/
theorem sInf_mixedLPPrimalObj_eq_sSup_mixedLPDualObj_of_bddBelow
    [Fintype m₁] [Fintype m₂] [Fintype n]
    {A_eq : Matrix m₁ n ℝ} {b_eq : m₁ → ℝ} {A_ineq : Matrix m₂ n ℝ} {b_ineq : m₂ → ℝ}
    {c : n → ℝ}
    (hP : ∃ x, IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x)
    (hbdd : BddBelow
      ((c ⬝ᵥ ·) '' {x : n → ℝ | IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x})) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x}) =
      sSup ((fun p : (m₁ → ℝ) × (m₂ → ℝ) ↦ b_eq ⬝ᵥ p.1 + b_ineq ⬝ᵥ p.2) ''
        {p | IsMixedLPDualFeasible A_eq A_ineq c p.1 p.2}) := by
  obtain ⟨x, y_eq, y_ineq, hx, hy, hEq⟩ :=
    exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

end MixedLPRealInfSup

/-! ### Parametric bilevel mixed-LP strong-duality reformulation -/

section MixedLPBilevelReformulation

/-- **Bilevel mixed-LP strong-duality feasibility equivalence**: over any linearly ordered field
`K`, a triple `(w, x, z)` satisfies the upper-level constraint `w ∈ U`, lower-level mixed-LP
optimality `IsMixedLPPrimalOptimal A_eq (b_eq w) A_ineq (b_ineq w) c x`, and joint coupling
`C w x z` if and only if there exist dual multipliers `(y_eq, y_ineq)` witnessing primal
feasibility, dual feasibility, zero duality gap `c ⬝ᵥ x = b_eq w ⬝ᵥ y_eq + b_ineq w ⬝ᵥ y_ineq`,
and `C w x z`. -/
theorem mixedLP_bilevel_feasible_iff_exists_strongDual
    {W Z m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {U : Set W} {A_eq : Matrix m₁ n K} {b_eq : W → m₁ → K}
    {A_ineq : Matrix m₂ n K} {b_ineq : W → m₂ → K} {c : n → K}
    {C : W → (n → K) → Z → Prop}
    {w : W} {x : n → K} {z : Z} :
    (w ∈ U ∧ IsMixedLPPrimalOptimal A_eq (b_eq w) A_ineq (b_ineq w) c x ∧ C w x z) ↔
      ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
        w ∈ U ∧ IsMixedLPPrimalFeasible A_eq (b_eq w) A_ineq (b_ineq w) x ∧
          IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
          c ⬝ᵥ x = b_eq w ⬝ᵥ y_eq + b_ineq w ⬝ᵥ y_ineq ∧ C w x z := by
  rw [isMixedLPPrimalOptimal_iff_exists_isMixedLPDualFeasible_eq]
  constructor
  · rintro ⟨hw, ⟨hx, y_eq, y_ineq, hy, hEq⟩, hC⟩
    exact ⟨y_eq, y_ineq, hw, hx, hy, hEq, hC⟩
  · rintro ⟨y_eq, y_ineq, hw, hx, hy, hEq, hC⟩
    exact ⟨hw, ⟨hx, y_eq, y_ineq, hy, hEq⟩, hC⟩

/-- **Bilevel mixed-LP KKT complementary-slackness feasibility equivalence**: over any linearly
ordered field `K`, bilevel feasibility `(w, x, z)` with a mixed-LP follower is equivalent to the
existence of dual multipliers `(y_eq, y_ineq)` satisfying primal feasibility, dual feasibility,
and coordinatewise complementary slackness `((A_ineq *ᵥ x) i - b_ineq w i) * y_ineq i = 0`. -/
theorem mixedLP_bilevel_feasible_iff_exists_kkt
    {W Z m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {U : Set W} {A_eq : Matrix m₁ n K} {b_eq : W → m₁ → K}
    {A_ineq : Matrix m₂ n K} {b_ineq : W → m₂ → K} {c : n → K}
    {C : W → (n → K) → Z → Prop}
    {w : W} {x : n → K} {z : Z} :
    (w ∈ U ∧ IsMixedLPPrimalOptimal A_eq (b_eq w) A_ineq (b_ineq w) c x ∧ C w x z) ↔
      ∃ (y_eq : m₁ → K) (y_ineq : m₂ → K),
        w ∈ U ∧ IsMixedLPPrimalFeasible A_eq (b_eq w) A_ineq (b_ineq w) x ∧
          IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
          (∀ i, ((A_ineq *ᵥ x) i - b_ineq w i) * y_ineq i = 0) ∧ C w x z := by
  rw [mixedLP_bilevel_feasible_iff_exists_strongDual]
  refine exists₂_congr fun y_eq y_ineq ↦ and_congr_right fun _ ↦ and_congr_right fun hx ↦ ?_
  refine and_congr_right fun hy ↦ and_congr_left' ?_
  exact mixedLP_complementary_slackness_iff hx hy

/-- **Bilevel mixed-LP objective-image equality**: over any linearly ordered field `K`, the
upper-level objective image of the bilevel mixed LP coincides with the upper-level objective image
of its single-level strong-duality reformulation. -/
theorem mixedLP_bilevel_objImage_eq_strongDual_objImage
    {W Z m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {U : Set W} {A_eq : Matrix m₁ n K} {b_eq : W → m₁ → K}
    {A_ineq : Matrix m₂ n K} {b_ineq : W → m₂ → K} {c : n → K}
    {C : W → (n → K) → Z → Prop} {F : W → (n → K) → Z → K} :
    {v : K | ∃ (w : W) (x : n → K) (z : Z),
        w ∈ U ∧ IsMixedLPPrimalOptimal A_eq (b_eq w) A_ineq (b_ineq w) c x ∧
          C w x z ∧ F w x z = v} =
      {v : K | ∃ (w : W) (x : n → K) (z : Z) (y_eq : m₁ → K) (y_ineq : m₂ → K),
        w ∈ U ∧ IsMixedLPPrimalFeasible A_eq (b_eq w) A_ineq (b_ineq w) x ∧
          IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
          c ⬝ᵥ x = b_eq w ⬝ᵥ y_eq + b_ineq w ⬝ᵥ y_ineq ∧ C w x z ∧ F w x z = v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, x, z, hw, hopt, hC, rfl⟩
    obtain ⟨y_eq, y_ineq, hw', hx, hy, hEq, hC'⟩ :=
      mixedLP_bilevel_feasible_iff_exists_strongDual.mp ⟨hw, hopt, hC⟩
    exact ⟨w, x, z, y_eq, y_ineq, hw', hx, hy, hEq, hC', rfl⟩
  · rintro ⟨w, x, z, y_eq, y_ineq, hw, hx, hy, hEq, hC, rfl⟩
    obtain ⟨hw', hopt, hC'⟩ :=
      mixedLP_bilevel_feasible_iff_exists_strongDual.mpr ⟨y_eq, y_ineq, hw, hx, hy, hEq, hC⟩
    exact ⟨w, x, z, hw', hopt, hC', rfl⟩

/-- `Set.image` formulation of `LinearProgramming.mixedLP_bilevel_objImage_eq_strongDual_objImage`
over bundled feasible tuples. -/
theorem mixedLP_bilevel_image_eq_strongDual_image
    {W Z m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {U : Set W} {A_eq : Matrix m₁ n K} {b_eq : W → m₁ → K}
    {A_ineq : Matrix m₂ n K} {b_ineq : W → m₂ → K} {c : n → K}
    {C : W → (n → K) → Z → Prop} {F : W → (n → K) → Z → K} :
    ((fun p : W × (n → K) × Z ↦ F p.1 p.2.1 p.2.2) ''
        {p | p.1 ∈ U ∧ IsMixedLPPrimalOptimal A_eq (b_eq p.1) A_ineq (b_ineq p.1) c p.2.1 ∧
          C p.1 p.2.1 p.2.2}) =
      ((fun q : W × (n → K) × Z × (m₁ → K) × (m₂ → K) ↦ F q.1 q.2.1 q.2.2.1) ''
        {q | q.1 ∈ U ∧
          IsMixedLPPrimalFeasible A_eq (b_eq q.1) A_ineq (b_ineq q.1) q.2.1 ∧
          IsMixedLPDualFeasible A_eq A_ineq c q.2.2.2.1 q.2.2.2.2 ∧
          c ⬝ᵥ q.2.1 = b_eq q.1 ⬝ᵥ q.2.2.2.1 + b_ineq q.1 ⬝ᵥ q.2.2.2.2 ∧
          C q.1 q.2.1 q.2.2.1}) := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨w, x, z, ⟨hw, hopt, hC⟩, rfl⟩
    obtain ⟨y_eq, y_ineq, hw', hx, hy, hEq, hC'⟩ :=
      mixedLP_bilevel_feasible_iff_exists_strongDual.mp ⟨hw, hopt, hC⟩
    exact ⟨w, x, z, y_eq, y_ineq, ⟨hw', hx, hy, hEq, hC'⟩, rfl⟩
  · rintro ⟨w, x, z, y_eq, y_ineq, ⟨hw, hx, hy, hEq, hC⟩, rfl⟩
    obtain ⟨hw', hopt, hC'⟩ :=
      mixedLP_bilevel_feasible_iff_exists_strongDual.mpr ⟨y_eq, y_ineq, hw, hx, hy, hEq, hC⟩
    exact ⟨w, x, z, ⟨hw', hopt, hC'⟩, rfl⟩

/-- **Bilevel mixed-LP infimal value equality over `ℝ`**: the infimal upper-level objective value of
the parametric bilevel mixed LP equals the infimal upper-level objective value of its single-level
strong-duality reformulation. -/
theorem sInf_mixedLP_bilevel_eq_sInf_strongDual
    {W Z m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    {U : Set W} {A_eq : Matrix m₁ n ℝ} {b_eq : W → m₁ → ℝ}
    {A_ineq : Matrix m₂ n ℝ} {b_ineq : W → m₂ → ℝ} {c : n → ℝ}
    {C : W → (n → ℝ) → Z → Prop} {F : W → (n → ℝ) → Z → ℝ} :
    sInf {v : ℝ | ∃ (w : W) (x : n → ℝ) (z : Z),
        w ∈ U ∧ IsMixedLPPrimalOptimal A_eq (b_eq w) A_ineq (b_ineq w) c x ∧
          C w x z ∧ F w x z = v} =
      sInf {v : ℝ | ∃ (w : W) (x : n → ℝ) (z : Z) (y_eq : m₁ → ℝ) (y_ineq : m₂ → ℝ),
        w ∈ U ∧ IsMixedLPPrimalFeasible A_eq (b_eq w) A_ineq (b_ineq w) x ∧
          IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq ∧
          c ⬝ᵥ x = b_eq w ⬝ᵥ y_eq + b_ineq w ⬝ᵥ y_ineq ∧ C w x z ∧ F w x z = v} :=
  congrArg sInf mixedLP_bilevel_objImage_eq_strongDual_objImage

/-- `Set.image` formulation of `LinearProgramming.sInf_mixedLP_bilevel_eq_sInf_strongDual` over
bundled feasible tuples in `ℝ`. -/
theorem sInf_mixedLP_bilevel_image_eq_sInf_strongDual_image
    {W Z m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    {U : Set W} {A_eq : Matrix m₁ n ℝ} {b_eq : W → m₁ → ℝ}
    {A_ineq : Matrix m₂ n ℝ} {b_ineq : W → m₂ → ℝ} {c : n → ℝ}
    {C : W → (n → ℝ) → Z → Prop} {F : W → (n → ℝ) → Z → ℝ} :
    sInf ((fun p : W × (n → ℝ) × Z ↦ F p.1 p.2.1 p.2.2) ''
        {p | p.1 ∈ U ∧ IsMixedLPPrimalOptimal A_eq (b_eq p.1) A_ineq (b_ineq p.1) c p.2.1 ∧
          C p.1 p.2.1 p.2.2}) =
      sInf ((fun q : W × (n → ℝ) × Z × (m₁ → ℝ) × (m₂ → ℝ) ↦ F q.1 q.2.1 q.2.2.1) ''
        {q | q.1 ∈ U ∧
          IsMixedLPPrimalFeasible A_eq (b_eq q.1) A_ineq (b_ineq q.1) q.2.1 ∧
          IsMixedLPDualFeasible A_eq A_ineq c q.2.2.2.1 q.2.2.2.2 ∧
          c ⬝ᵥ q.2.1 = b_eq q.1 ⬝ᵥ q.2.2.2.1 + b_ineq q.1 ⬝ᵥ q.2.2.2.2 ∧
          C q.1 q.2.1 q.2.2.1}) :=
  congrArg sInf mixedLP_bilevel_image_eq_strongDual_image

end MixedLPBilevelReformulation

/-! ### Nontrivial `Fin 2` witnesses and hypothesis sharpness -/

section Witnesses

/-- Coupled `Fin 2` witness for mixed equality–inequality strong LP duality in which both the
primal optimal solution `x` and the equality dual optimal multiplier `y_eq` realize strictly
negative coordinates (`x 0 < 0` and `y_eq 1 < 0`), while `y_ineq` is nonnegative with strict
complementary slackness (`0 < y_ineq 0` on a binding inequality and `y_ineq 1 = 0` on a strictly
slack inequality). -/
theorem exists_mixedLPStrongDuality_neg_coord_witness_fin2 :
    ∃ (A_eq : Matrix (Fin 2) (Fin 2) ℝ) (b_eq : Fin 2 → ℝ)
      (A_ineq : Matrix (Fin 2) (Fin 2) ℝ) (b_ineq : Fin 2 → ℝ)
      (c x : Fin 2 → ℝ) (y_eq y_ineq : Fin 2 → ℝ),
      IsMixedLPPrimalOptimal A_eq b_eq A_ineq b_ineq c x ∧
      IsMixedLPDualOptimal A_eq A_ineq b_eq b_ineq c y_eq y_ineq ∧
      c ⬝ᵥ x = b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq ∧
      x 0 < 0 ∧
      y_eq 1 < 0 ∧
      0 < y_ineq 0 := by
  let A_eq : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else 1
  let b_eq : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  let A_ineq : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 1)
  let b_ineq : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 3
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 2
  let y_eq : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -2
  let y_ineq : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x :=
    ⟨funext fun i ↦ by
        fin_cases i <;> norm_num [A_eq, b_eq, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by
        fin_cases i <;> norm_num [A_ineq, b_ineq, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hy : IsMixedLPDualFeasible A_eq A_ineq c y_eq y_ineq :=
    ⟨funext fun j ↦ by
        fin_cases j <;>
          norm_num [A_eq, A_ineq, c, y_eq, y_ineq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Function.swap],
      fun i ↦ by fin_cases i <;> norm_num [y_ineq]⟩
  have hcs : ∀ i : Fin 2, ((A_ineq *ᵥ x) i - b_ineq i) * y_ineq i = 0 := fun i ↦ by
    fin_cases i <;>
      norm_num [A_ineq, b_ineq, x, y_ineq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨A_eq, b_eq, A_ineq, b_ineq, c, x, y_eq, y_ineq,
    isMixedLPPrimalOptimal_of_complementary_slackness hx hy hcs,
    isMixedLPDualOptimal_of_complementary_slackness hx hy hcs,
    (mixedLP_complementary_slackness_iff hx hy).mpr hcs,
    by norm_num [x], by norm_num [y_eq], by norm_num [y_ineq]⟩

/-- Negative `Fin 2 → ℝ` witness for `IsMixedLPPrimalFeasible` (violating the equality
constraint). -/
theorem exists_not_isMixedLPPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsMixedLPPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) x :=
  ⟨fun _ ↦ 0, fun h ↦ by
    have h0 := congrFun h.mulVec_eq 0
    simp only [Matrix.one_mulVec] at h0
    norm_num at h0⟩

/-- Negative `Fin 2 → ℝ` witness for `IsMixedLPDualFeasible` (violating `0 ≤ y_ineq i`). -/
theorem exists_not_isMixedLPDualFeasible_fin2 :
    ∃ (y_eq y_ineq : Fin 2 → ℝ),
      ¬ IsMixedLPDualFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (fun _ ↦ -1) y_eq y_ineq :=
  ⟨fun _ ↦ 0, fun _ ↦ -1, fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩

/-- **Sharpness of inequality-multiplier nonnegativity `0 ≤ y_ineq i` in weak duality**: over any
linearly ordered strict-ordered commutative ring `R`, dropping `0 ≤ y_ineq i` breaks weak duality on
`Fin 2 → R` even when `x` is primal feasible and `A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c` holds,
yielding `c ⬝ᵥ x < b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq`. -/
theorem exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ (A_eq : Matrix (Fin 2) (Fin 2) R) (b_eq : Fin 2 → R)
      (A_ineq : Matrix (Fin 2) (Fin 2) R) (b_ineq : Fin 2 → R)
      (c x : Fin 2 → R) (y_eq y_ineq : Fin 2 → R),
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
      A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c ∧
      ¬ (∀ i, 0 ≤ y_ineq i) ∧
      c ⬝ᵥ x < b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
  let A_eq : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let b_eq : Fin 2 → R := 0
  let A_ineq : Matrix (Fin 2) (Fin 2) R := 1
  let b_ineq : Fin 2 → R := fun i ↦ if i = 0 then 0 else -1
  let c : Fin 2 → R := fun j ↦ if j = 0 then 1 else -1
  let x : Fin 2 → R := 0
  let y_eq : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let y_ineq : Fin 2 → R := fun i ↦ if i = 0 then 0 else -1
  have hx : IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x :=
    ⟨Matrix.mulVec_zero A_eq, fun i ↦ by
      fin_cases i
      · simp [A_ineq, b_ineq, x]
      · simp [A_ineq, b_ineq, x, neg_nonpos.mpr zero_le_one]⟩
  have hstat : A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c := by
    ext j
    fin_cases j <;>
      simp [A_eq, A_ineq, c, y_eq, y_ineq, Matrix.mulVec, dotProduct]
  have hnotnonneg : ¬ (∀ i, 0 ≤ y_ineq i) := fun h ↦ by
    have h1 := h 1
    simp only [y_ineq, Fin.isValue, one_ne_zero, ↓reduceIte] at h1
    exact not_le_of_gt (neg_lt_zero.mpr zero_lt_one) h1
  have hgap : c ⬝ᵥ x < b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq := by
    simp [b_eq, b_ineq, x, y_ineq, dotProduct, Fin.sum_univ_two]
  exact ⟨A_eq, b_eq, A_ineq, b_ineq, c, x, y_eq, y_ineq, hx, hstat, hnotnonneg, hgap⟩

/-- Concrete `Fin 2 → ℚ` specialization of
`LinearProgramming.exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2`. -/
theorem exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2_rat :
    ∃ (A_eq : Matrix (Fin 2) (Fin 2) ℚ) (b_eq : Fin 2 → ℚ)
      (A_ineq : Matrix (Fin 2) (Fin 2) ℚ) (b_ineq : Fin 2 → ℚ)
      (c x : Fin 2 → ℚ) (y_eq y_ineq : Fin 2 → ℚ),
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
      A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c ∧
      ¬ (∀ i, 0 ≤ y_ineq i) ∧
      c ⬝ᵥ x < b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq :=
  exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2

/-- Concrete `Fin 2 → ℝ` specialization of
`LinearProgramming.exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2`. -/
theorem exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2_real :
    ∃ (A_eq : Matrix (Fin 2) (Fin 2) ℝ) (b_eq : Fin 2 → ℝ)
      (A_ineq : Matrix (Fin 2) (Fin 2) ℝ) (b_ineq : Fin 2 → ℝ)
      (c x : Fin 2 → ℝ) (y_eq y_ineq : Fin 2 → ℝ),
      IsMixedLPPrimalFeasible A_eq b_eq A_ineq b_ineq x ∧
      A_eqᵀ *ᵥ y_eq + A_ineqᵀ *ᵥ y_ineq = c ∧
      ¬ (∀ i, 0 ≤ y_ineq i) ∧
      c ⬝ᵥ x < b_eq ⬝ᵥ y_eq + b_ineq ⬝ᵥ y_ineq :=
  exists_mixedLP_weak_duality_violation_of_neg_dualIneq_fin2

end Witnesses

end LinearProgramming
