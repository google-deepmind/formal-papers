module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LatticeFree.Polyhedron
public import PaperLib.Optimization.LinearProgramming.StandardForm

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Free-Variable Inequality Linear Programming, Strong Duality, and Active Extreme Bases

This module develops duality, complementary slackness, polyhedral optimal-face geometry, and
active extreme-point basis structure for inequality-form linear programs with free decision
variables $\min \{c^\top x \mid A x \ge b\}$ ($x \in K^n$) and their equality-constrained duals
$\max \{b^\top y \mid A^\top y = c,\; y \ge 0\}$ ($y \in K^m$):

1. **Feasibility, optimality, and strict conic hull**: `IsFreeIneqPrimalFeasible`,
   `IsFreeIneqPrimalOptimal`, `IsFreeIneqDualFeasible`, `IsFreeIneqDualOptimal`,
   `freeIneqFeasibleSet`, `freeIneqOptSet`, and `strictConicHull`, with `_def`,
   `@[simp, grind =]` characterization, and projection APIs.
2. **Polyhedral bridges, algebraic duality, and strong duality**: identification of
   `freeIneqFeasibleSet A b` with `(-A).halfspacePolyhedron (-b)` and
   `Optimization.LatticeFree.halfspaceInter`, weak duality over ordered commutative semirings,
   complementary slackness, exact bijection with standard-form LP `(Aᵀ, c, -b)`, and unconditional
   strong duality over arbitrary linearly ordered fields `K` (plus real `sInf`/`sSup` identities).
3. **Compact polyhedral optimal faces and Bauer maximization**: for nonempty bounded
   `freeIneqFeasibleSet A b` over `ℝ`, every optimal set `freeIneqOptSet A b c` is a nonempty
   compact polyhedral face equal to the convex hull of its extreme points, and any convex function
   attains its maximum over `freeIneqOptSet A b c` at an extreme point of `freeIneqFeasibleSet A b`.
4. **Active extreme bases, strict conic perturbation, and row lower bound**: without
   nondegeneracy assumptions, every extreme point `x` paired with an active nonnegative
   representation `Aᵀ *ᵥ y = c` admits a cardinality-`n` linearly independent active row basis
   `I : Finset m` supporting a nonnegative dual vector `μ` for `c` (in particular for any optimal
   extreme point), strict conic combinations over such a basis admit `L¹`-unit perturbations making
   `x` the unique optimal solution, and every nonempty bounded free-variable polyhedron in `n → ℝ`
   with `Nonempty n` has at least `Fintype.card n + 1` inequality constraints.
5. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses on `Fin 2 → ℝ`.

## Main declarations

- `LinearProgramming.IsFreeIneqPrimalFeasible`, `LinearProgramming.IsFreeIneqPrimalOptimal`,
  `LinearProgramming.IsFreeIneqDualFeasible`, `LinearProgramming.IsFreeIneqDualOptimal`,
  `LinearProgramming.freeIneqFeasibleSet`, `LinearProgramming.freeIneqOptSet`,
  `LinearProgramming.strictConicHull`.
- `LinearProgramming.freeIneqFeasibleSet_eq_halfspacePolyhedron`,
  `LinearProgramming.freeIneqFeasibleSet_eq_halfspaceInter_neg`,
  `LinearProgramming.convex_freeIneqFeasibleSet`, `LinearProgramming.isClosed_freeIneqFeasibleSet`.
- `LinearProgramming.freeIneq_weak_duality`, `LinearProgramming.freeIneq_primalObj_sub_dualObj_eq`,
  `LinearProgramming.freeIneq_complementary_slackness_iff`,
  `LinearProgramming.exists_isFreeIneqDualFeasible_of_isFreeIneqPrimalOptimal`,
  `LinearProgramming.exists_isFreeIneqDualOptimal_of_isFreeIneqPrimalOptimal`,
  `LinearProgramming.exists_isFreeIneqPrimalFeasible_of_isFreeIneqDualOptimal`,
  `LinearProgramming.exists_isFreeIneqPrimalOptimal_of_isFreeIneqDualOptimal`,
  `LinearProgramming.isFreeIneqPrimalOptimal_iff_exists_isFreeIneqDualFeasible_eq`,
  `LinearProgramming.exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_feasible`,
  `LinearProgramming.exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_bddBelow`,
  `LinearProgramming.sInf_freeIneqPrimalObj_eq_sSup_freeIneqDualObj_of_feasible`.
- `LinearProgramming.isCompactPolyhedron_freeIneqFeasibleSet`,
  `LinearProgramming.isFace_freeIneqOptSet`, `LinearProgramming.isCompactPolyhedron_freeIneqOptSet`,
  `LinearProgramming.exists_isExtreme_and_isMaxOn_freeIneqOptSet_of_convexOn`.
- `LinearProgramming.exists_basis_active_of_mem_extremePoints`,
  `LinearProgramming.exists_basis_active_and_nonneg_mulVec_of_isExtreme`,
  `LinearProgramming.exists_basis_active_and_dual_of_mem_extremePoints_optSet`,
  `LinearProgramming.exists_strictPos_mulVec_of_basis_active`,
  `LinearProgramming.exists_unitL1_strictPos_mulVec_of_basis_active`,
  `LinearProgramming.freeIneqOptSet_eq_singleton_of_strictConicHull_basis`,
  `LinearProgramming.card_add_one_le_rows_of_nonempty_isBounded`.

## References

* Zahed Shahmoradi, Taewoo Lee, *Optimality-Based Clustering: An Inverse Optimization Approach*,
  arXiv:2107.05351 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Free-variable inequality LP definitions and strict conic hull -/

section Defs
variable {m n R : Type*}

section PrimalDefs
variable [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for a free-variable inequality LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b}`:
`b i ≤ (A *ᵥ x) i` for all `i`. -/
def IsFreeIneqPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  ∀ i, b i ≤ (A *ᵥ x) i

lemma isFreeIneqPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsFreeIneqPrimalFeasible A b x = (∀ i, b i ≤ (A *ᵥ x) i) := rfl

variable {A : Matrix m n R} {b : m → R} {c x x' : n → R}

@[simp, grind =] lemma isFreeIneqPrimalFeasible_iff :
    IsFreeIneqPrimalFeasible A b x ↔ ∀ i, b i ≤ (A *ᵥ x) i := .rfl

/-- Componentwise inequality for a free-variable primal feasible vector. -/
theorem IsFreeIneqPrimalFeasible.le_mulVec (hx : IsFreeIneqPrimalFeasible A b x) (i : m) :
    b i ≤ (A *ᵥ x) i := hx i

/-- Primal optimality for a free-variable inequality LP: `x` is primal feasible and minimizes
`c ⬝ᵥ x` over all primal feasible vectors. -/
def IsFreeIneqPrimalOptimal (A : Matrix m n R) (b : m → R) (c x : n → R) : Prop :=
  IsFreeIneqPrimalFeasible A b x ∧ ∀ x', IsFreeIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isFreeIneqPrimalOptimal_def (A : Matrix m n R) (b : m → R) (c x : n → R) :
    IsFreeIneqPrimalOptimal A b c x =
      (IsFreeIneqPrimalFeasible A b x ∧
        ∀ x', IsFreeIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isFreeIneqPrimalOptimal_iff :
    IsFreeIneqPrimalOptimal A b c x ↔
      IsFreeIneqPrimalFeasible A b x ∧
        ∀ x', IsFreeIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- A free-variable primal optimal vector is primal feasible. -/
theorem IsFreeIneqPrimalOptimal.isFreeIneqPrimalFeasible
    (hx : IsFreeIneqPrimalOptimal A b c x) : IsFreeIneqPrimalFeasible A b x := hx.1

/-- A free-variable primal optimal vector minimizes `c ⬝ᵥ x` over all feasible vectors. -/
theorem IsFreeIneqPrimalOptimal.le_dotProduct (hx : IsFreeIneqPrimalOptimal A b c x)
    (hx' : IsFreeIneqPrimalFeasible A b x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

/-- The feasible polyhedron `{x : n → R | b ≤ A *ᵥ x}` of a free-variable inequality LP. -/
def freeIneqFeasibleSet (A : Matrix m n R) (b : m → R) : Set (n → R) :=
  {x | IsFreeIneqPrimalFeasible A b x}

lemma freeIneqFeasibleSet_def (A : Matrix m n R) (b : m → R) :
    freeIneqFeasibleSet A b = {x | IsFreeIneqPrimalFeasible A b x} := rfl

@[simp, grind =] lemma mem_freeIneqFeasibleSet_iff :
    x ∈ freeIneqFeasibleSet A b ↔ IsFreeIneqPrimalFeasible A b x := .rfl

/-- The primal optimal face `{x : n → R | IsFreeIneqPrimalOptimal A b c x}` of a free-variable
inequality LP. -/
def freeIneqOptSet (A : Matrix m n R) (b : m → R) (c : n → R) : Set (n → R) :=
  {x | IsFreeIneqPrimalOptimal A b c x}

lemma freeIneqOptSet_def (A : Matrix m n R) (b : m → R) (c : n → R) :
    freeIneqOptSet A b c = {x | IsFreeIneqPrimalOptimal A b c x} := rfl

@[simp, grind =] lemma mem_freeIneqOptSet_iff :
    x ∈ freeIneqOptSet A b c ↔ IsFreeIneqPrimalOptimal A b c x := .rfl

/-- Every primal optimal vector belongs to the feasible set `freeIneqFeasibleSet A b`. -/
theorem freeIneqOptSet_subset_freeIneqFeasibleSet (A : Matrix m n R) (b : m → R) (c : n → R) :
    freeIneqOptSet A b c ⊆ freeIneqFeasibleSet A b := fun _ hx ↦ hx.1

end PrimalDefs

/-- Feasibility of `min {c ⬝ᵥ x | A *ᵥ x ≥ b}` is equivalent to `(-A) *ᵥ x ≤ -b`. -/
theorem isFreeIneqPrimalFeasible_iff_neg_mulVec_le {K : Type*} [Fintype n]
    [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    IsFreeIneqPrimalFeasible A b x ↔ (-A) *ᵥ x ≤ -b := by
  simp only [isFreeIneqPrimalFeasible_iff, Pi.le_def, Matrix.neg_mulVec, neg_le_neg_iff]

section DualDefs
variable [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for a free-variable inequality LP: `Aᵀ *ᵥ y = c` and `0 ≤ y i` for all
`i`. -/
def IsFreeIneqDualFeasible (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  Aᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i

lemma isFreeIneqDualFeasible_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    IsFreeIneqDualFeasible A c y = (Aᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i) := rfl

variable {A : Matrix m n R} {b y y' : m → R} {c : n → R}

@[simp, grind =] lemma isFreeIneqDualFeasible_iff :
    IsFreeIneqDualFeasible A c y ↔ Aᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i := .rfl

/-- Dual equality constraint `Aᵀ *ᵥ y = c`. -/
theorem IsFreeIneqDualFeasible.transpose_mulVec_eq (hy : IsFreeIneqDualFeasible A c y) :
    Aᵀ *ᵥ y = c := hy.1

/-- Nonnegativity of dual variables `0 ≤ y i`. -/
theorem IsFreeIneqDualFeasible.nonneg (hy : IsFreeIneqDualFeasible A c y) (i : m) :
    0 ≤ y i := hy.2 i

/-- Free-variable dual feasibility coincides identically with standard-form primal feasibility for
`(Aᵀ, c)`. -/
theorem isFreeIneqDualFeasible_iff_isPrimalFeasible_transpose :
    IsFreeIneqDualFeasible A c y ↔ IsPrimalFeasible Aᵀ c y := .rfl

/-- Dual optimality for a free-variable inequality LP: `y` is dual feasible and maximizes
`b ⬝ᵥ y` over all dual feasible vectors. -/
def IsFreeIneqDualOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) : Prop :=
  IsFreeIneqDualFeasible A c y ∧ ∀ y', IsFreeIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isFreeIneqDualOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    IsFreeIneqDualOptimal A b c y =
      (IsFreeIneqDualFeasible A c y ∧
        ∀ y', IsFreeIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := rfl

@[simp, grind =] lemma isFreeIneqDualOptimal_iff :
    IsFreeIneqDualOptimal A b c y ↔
      IsFreeIneqDualFeasible A c y ∧
        ∀ y', IsFreeIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := .rfl

/-- A free-variable dual optimal vector is dual feasible. -/
theorem IsFreeIneqDualOptimal.isFreeIneqDualFeasible (hy : IsFreeIneqDualOptimal A b c y) :
    IsFreeIneqDualFeasible A c y := hy.1

/-- A free-variable dual optimal vector maximizes `b ⬝ᵥ y` over all dual feasible vectors. -/
theorem IsFreeIneqDualOptimal.dotProduct_le (hy : IsFreeIneqDualOptimal A b c y)
    (hy' : IsFreeIneqDualFeasible A c y') : b ⬝ᵥ y' ≤ b ⬝ᵥ y := hy.2 y' hy'

end DualDefs

section StrictConicHull

/-- The strict conic hull `cone_+({g i})` of a finite family `g : ι → E`: vectors expressible as
`∑ i, lam i • g i` with strictly positive weights `0 < lam i` for every `i`. -/
def strictConicHull (K : Type*) {ι E : Type*} [CommSemiring K] [PartialOrder K]
    [Fintype ι] [AddCommMonoid E] [Module K E] (g : ι → E) : Set E :=
  {z | ∃ lam : ι → K, (∀ i, 0 < lam i) ∧ ∑ i, lam i • g i = z}

lemma strictConicHull_def (K : Type*) {ι E : Type*} [CommSemiring K] [PartialOrder K]
    [Fintype ι] [AddCommMonoid E] [Module K E] (g : ι → E) :
    strictConicHull K g = {z | ∃ lam : ι → K, (∀ i, 0 < lam i) ∧ ∑ i, lam i • g i = z} := rfl

@[simp, grind =] lemma mem_strictConicHull_iff {K ι E : Type*} [CommSemiring K] [PartialOrder K]
    [Fintype ι] [AddCommMonoid E] [Module K E] {g : ι → E} {z : E} :
    z ∈ strictConicHull K g ↔ ∃ lam : ι → K, (∀ i, 0 < lam i) ∧ ∑ i, lam i • g i = z := .rfl

/-- Every strict conic combination lies in the pointed conic hull
`PointedCone.hull K (Set.range g)`. -/
theorem strictConicHull_subset_hull {K ι E : Type*} [CommSemiring K] [PartialOrder K]
    [IsOrderedRing K] [Fintype ι] [AddCommMonoid E] [Module K E] (g : ι → E) :
    strictConicHull K g ⊆ (PointedCone.hull K (Set.range g) : Set E) := by
  rintro z ⟨lam, hpos, rfl⟩
  exact (PointedCone.hull K (Set.range g)).sum_mem fun i _ ↦
    PointedCone.smul_mem _ (hpos i).le (PointedCone.subset_hull (Set.mem_range_self i))

end StrictConicHull

end Defs

/-! ### Polyhedral bridges, convexity, and closedness over `ℝ` -/

section PolyhedralBridges
variable {m n : Type*} [Fintype n]

private def dotCLM (v : n → ℝ) : StrongDual ℝ (n → ℝ) :=
  ∑ j : n, v j • ContinuousLinearMap.proj j

private lemma dotCLM_apply (v x : n → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

private lemma continuous_dotProduct (v : n → ℝ) : Continuous fun x : n → ℝ ↦ v ⬝ᵥ x := by
  have heq : (fun x : n → ℝ ↦ v ⬝ᵥ x) = ⇑(dotCLM v) := funext fun x ↦ (dotCLM_apply v x).symm
  rw [heq]
  exact (dotCLM v).continuous

/-- `freeIneqFeasibleSet A b` coincides with `(-A).halfspacePolyhedron (-b)`. -/
theorem freeIneqFeasibleSet_eq_halfspacePolyhedron (A : Matrix m n ℝ) (b : m → ℝ) :
    freeIneqFeasibleSet A b = (-A).halfspacePolyhedron (-b) := by
  ext x
  exact isFreeIneqPrimalFeasible_iff_neg_mulVec_le

/-- `freeIneqFeasibleSet A b` expressed as `Optimization.LatticeFree.halfspaceInter` for the
negated rows of `A` and negated right-hand side `-b`. -/
theorem freeIneqFeasibleSet_eq_halfspaceInter_neg (A : Matrix m n ℝ) (b : m → ℝ) :
    freeIneqFeasibleSet A b = Optimization.LatticeFree.halfspaceInter (fun i ↦ -A i) (-b) := by
  rw [freeIneqFeasibleSet_eq_halfspacePolyhedron, Optimization.LatticeFree.halfspaceInter_def]
  rfl

/-- The feasible set of a free-variable inequality LP over `ℝ` is convex. -/
theorem convex_freeIneqFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (freeIneqFeasibleSet A b) := by
  rw [freeIneqFeasibleSet_eq_halfspacePolyhedron]
  exact (-A).convex_halfspacePolyhedron (-b)

/-- The feasible set of a free-variable inequality LP over `ℝ` is closed. -/
theorem isClosed_freeIneqFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (freeIneqFeasibleSet A b) := by
  rw [freeIneqFeasibleSet_eq_halfspacePolyhedron]
  exact (-A).isClosed_halfspacePolyhedron (-b)

/-- The optimal set `freeIneqOptSet A b c` is convex. -/
theorem convex_freeIneqOptSet (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    Convex ℝ (freeIneqOptSet A b c) := by
  intro x hx y hy a b0 ha hb hab
  refine ⟨convex_freeIneqFeasibleSet A b hx.1 hy.1 ha hb hab, fun x' hx' ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 x' hx') ha)
    (mul_le_mul_of_nonneg_left (hy.2 x' hx') hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- The optimal set `freeIneqOptSet A b c` is closed. -/
theorem isClosed_freeIneqOptSet (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    IsClosed (freeIneqOptSet A b c) := by
  have heq :
      freeIneqOptSet A b c =
        freeIneqFeasibleSet A b ∩ ⋂ x' ∈ freeIneqFeasibleSet A b,
          {x : n → ℝ | c ⬝ᵥ x ≤ c ⬝ᵥ x'} := by
    ext x
    simp only [mem_freeIneqOptSet_iff, isFreeIneqPrimalOptimal_iff, Set.mem_inter_iff,
      mem_freeIneqFeasibleSet_iff, Set.mem_iInter]
    rfl
  rw [heq]
  exact (isClosed_freeIneqFeasibleSet A b).inter
    (isClosed_biInter fun _ _ ↦ isClosed_le (continuous_dotProduct c) continuous_const)

end PolyhedralBridges

/-! ### Weak duality, complementary slackness, and strong duality -/

section WeakAndComplementary
variable {m n R : Type*} [Fintype m] [Fintype n]

/-- **Weak duality** for free-variable inequality LPs over any ordered commutative semiring:
if `x` is primal feasible and `y` is dual feasible, then `b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem freeIneq_weak_duality [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsFreeIneqPrimalFeasible A b x) (hy : IsFreeIneqDualFeasible A c y) :
    b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  calc
    b ⬝ᵥ y = y ⬝ᵥ b := dotProduct_comm b y
    _ ≤ y ⬝ᵥ (A *ᵥ x) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.le_mulVec i) (hy.nonneg i)
    _ = (Aᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = c ⬝ᵥ x := by rw [hy.transpose_mulVec_eq]

/-- Exact duality-gap identity for free-variable inequality LPs over a commutative ring. -/
theorem freeIneq_primalObj_sub_dualObj_eq [CommRing R] (A : Matrix m n R) (b : m → R)
    (c x : n → R) (y : m → R) :
    c ⬝ᵥ x - b ⬝ᵥ y = (A *ᵥ x - b) ⬝ᵥ y + (c - Aᵀ *ᵥ y) ⬝ᵥ x := by
  have hswap : (Aᵀ *ᵥ y) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [sub_dotProduct, sub_dotProduct, hswap]
  ring

/-- **Complementary slackness** for free-variable inequality LPs: for feasible `x` and `y`,
zero duality gap `c ⬝ᵥ x = b ⬝ᵥ y` holds if and only if `((A *ᵥ x) i - b i) * y i = 0` for
every row `i`. -/
theorem freeIneq_complementary_slackness_iff [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsFreeIneqPrimalFeasible A b x) (hy : IsFreeIneqDualFeasible A c y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ ∀ i, ((A *ᵥ x) i - b i) * y i = 0 := by
  have hgap : c ⬝ᵥ x - b ⬝ᵥ y = ∑ i : m, ((A *ᵥ x) i - b i) * y i := by
    rw [freeIneq_primalObj_sub_dualObj_eq, hy.transpose_mulVec_eq, sub_self, zero_dotProduct,
      add_zero]
    rfl
  rw [← sub_eq_zero, hgap]
  have hsum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hx.le_mulVec i)) (hy.nonneg i)
  exact hsum.trans (by simp)

/-- Complementary slackness certifies primal optimality for a free-variable inequality LP. -/
theorem isFreeIneqPrimalOptimal_of_complementary_slackness
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsFreeIneqPrimalFeasible A b x) (hy : IsFreeIneqDualFeasible A c y)
    (hcs : ∀ i, ((A *ᵥ x) i - b i) * y i = 0) : IsFreeIneqPrimalOptimal A b c x :=
  ⟨hx, fun _ hx' ↦
    ((freeIneq_complementary_slackness_iff hx hy).mpr hcs).trans_le
      (freeIneq_weak_duality hx' hy)⟩

/-- Complementary slackness certifies dual optimality for a free-variable inequality LP. -/
theorem isFreeIneqDualOptimal_of_complementary_slackness
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsFreeIneqPrimalFeasible A b x) (hy : IsFreeIneqDualFeasible A c y)
    (hcs : ∀ i, ((A *ᵥ x) i - b i) * y i = 0) : IsFreeIneqDualOptimal A b c y :=
  ⟨hy, fun _ hy' ↦
    (freeIneq_weak_duality hx hy').trans_eq ((freeIneq_complementary_slackness_iff hx hy).mpr hcs)⟩

end WeakAndComplementary

section StandardBijection
variable {m n K : Type*} [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Free-variable primal feasibility for `(A, b)` at `x` is equivalent to standard-form dual
feasibility for `(Aᵀ, -b)` at `-x`. -/
theorem isFreeIneqPrimalFeasible_iff_isDualFeasible_neg [Fintype n]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    IsFreeIneqPrimalFeasible A b x ↔ IsDualFeasible Aᵀ (-b) (-x) := by
  simp only [isFreeIneqPrimalFeasible_iff, isDualFeasible_iff, Matrix.transpose_transpose,
    Matrix.mulVec_neg, Pi.neg_apply, neg_le_neg_iff]

/-- Free-variable primal optimality for `(A, b, c)` at `x` is equivalent to standard-form dual
optimality for `(Aᵀ, c, -b)` at `-x`. -/
theorem isFreeIneqPrimalOptimal_iff_isDualOptimal_neg [Fintype n]
    {A : Matrix m n K} {b : m → K} {c x : n → K} :
    IsFreeIneqPrimalOptimal A b c x ↔ IsDualOptimal Aᵀ c (-b) (-x) := by
  rw [isFreeIneqPrimalOptimal_iff, isDualOptimal_iff,
    isFreeIneqPrimalFeasible_iff_isDualFeasible_neg]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have hx' : IsFreeIneqPrimalFeasible A b (-z) :=
      isFreeIneqPrimalFeasible_iff_isDualFeasible_neg.mpr (by simpa [neg_neg] using hz)
    have hle := neg_le_neg (h (-z) hx')
    simpa [dotProduct_neg] using hle
  · have hz : IsDualFeasible Aᵀ (-b) (-x') :=
      isFreeIneqPrimalFeasible_iff_isDualFeasible_neg.mp hx'
    have hle := neg_le_neg (h (-x') hz)
    simpa [dotProduct_neg] using hle

/-- Free-variable dual optimality for `(A, b, c)` at `y` is equivalent to standard-form primal
optimality for `(Aᵀ, c, -b)` at `y`. -/
theorem isFreeIneqDualOptimal_iff_isPrimalOptimal_neg [Fintype m]
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} :
    IsFreeIneqDualOptimal A b c y ↔ IsPrimalOptimal Aᵀ c (-b) y := by
  simp only [isFreeIneqDualOptimal_iff, isPrimalOptimal_iff,
    isFreeIneqDualFeasible_iff_isPrimalFeasible_transpose, neg_dotProduct, neg_le_neg_iff]

end StandardBijection

section StrongDuality
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Free-variable LP lower-bound dual feasibility**: if `A *ᵥ x ≥ b` is feasible and
`δ ≤ c ⬝ᵥ x` for every primal feasible `x`, then some dual feasible `y` satisfies `δ ≤ b ⬝ᵥ y`. -/
theorem exists_isFreeIneqDualFeasible_le_dotProduct_of_forall_le
    {A : Matrix m n K} {b : m → K} {c : n → K} {δ : K}
    (hfeas : ∃ x, IsFreeIneqPrimalFeasible A b x)
    (hbound : ∀ x, IsFreeIneqPrimalFeasible A b x → δ ≤ c ⬝ᵥ x) :
    ∃ y : m → K, IsFreeIneqDualFeasible A c y ∧ δ ≤ b ⬝ᵥ y := by
  have hne : ∃ x : n → K, (-A) *ᵥ x ≤ -b := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨x, isFreeIneqPrimalFeasible_iff_neg_mulVec_le.mp hx⟩
  have hval : ∀ x : n → K, (-A) *ᵥ x ≤ -b → (-c) ⬝ᵥ x ≤ -δ := fun x hx ↦ by
    rw [neg_dotProduct]
    exact neg_le_neg (hbound x (isFreeIneqPrimalFeasible_iff_neg_mulVec_le.mpr hx))
  obtain ⟨y, hy0, hAy, hyb⟩ := ((-A).farkas_affine hne (-c) (-δ)).mp hval
  refine ⟨y, ⟨?_, hy0⟩, ?_⟩
  · rw [Matrix.transpose_neg, Matrix.neg_mulVec] at hAy
    exact neg_inj.mp hAy
  · rw [dotProduct_neg, dotProduct_comm] at hyb
    exact neg_le_neg_iff.mp hyb

/-- **Free-variable LP strong duality (primal optimal to dual feasible)**. -/
theorem exists_isFreeIneqDualFeasible_of_isFreeIneqPrimalOptimal
    {A : Matrix m n K} {b : m → K} {c x : n → K} (hx : IsFreeIneqPrimalOptimal A b c x) :
    ∃ y : m → K, IsFreeIneqDualFeasible A c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hEq⟩ :=
    exists_isPrimalFeasible_of_isDualOptimal (isFreeIneqPrimalOptimal_iff_isDualOptimal_neg.mp hx)
  refine ⟨y, hy, ?_⟩
  simpa [neg_dotProduct, dotProduct_neg, neg_inj] using hEq

/-- **Free-variable LP strong duality (primal optimal to dual optimal)**. -/
theorem exists_isFreeIneqDualOptimal_of_isFreeIneqPrimalOptimal
    {A : Matrix m n K} {b : m → K} {c x : n → K} (hx : IsFreeIneqPrimalOptimal A b c x) :
    ∃ y : m → K, IsFreeIneqDualOptimal A b c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hEq⟩ := exists_isFreeIneqDualFeasible_of_isFreeIneqPrimalOptimal hx
  exact ⟨y, ⟨hy, fun _ hy' ↦ (freeIneq_weak_duality hx.1 hy').trans_eq hEq.symm⟩, hEq⟩

/-- **Free-variable LP strong duality (dual optimal to primal feasible)**. -/
theorem exists_isFreeIneqPrimalFeasible_of_isFreeIneqDualOptimal
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} (hy : IsFreeIneqDualOptimal A b c y) :
    ∃ x : n → K, IsFreeIneqPrimalFeasible A b x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨z, hz, hEq⟩ :=
    exists_isDualFeasible_of_isPrimalOptimal (isFreeIneqDualOptimal_iff_isPrimalOptimal_neg.mp hy)
  refine ⟨-z, isFreeIneqPrimalFeasible_iff_isDualFeasible_neg.mpr (by simpa using hz), ?_⟩
  rw [dotProduct_neg, hEq, neg_dotProduct, neg_neg]

/-- **Free-variable LP strong duality (dual optimal to primal optimal)**. -/
theorem exists_isFreeIneqPrimalOptimal_of_isFreeIneqDualOptimal
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} (hy : IsFreeIneqDualOptimal A b c y) :
    ∃ x : n → K, IsFreeIneqPrimalOptimal A b c x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x, hx, hEq⟩ := exists_isFreeIneqPrimalFeasible_of_isFreeIneqDualOptimal hy
  exact ⟨x, ⟨hx, fun _ hx' ↦ hEq.trans_le (freeIneq_weak_duality hx' hy.1)⟩, hEq⟩

/-- **Zero-gap optimality characterization (free-variable primal)**: `x` is optimal for
`min {c ⬝ᵥ x | A *ᵥ x ≥ b}` if and only if `A *ᵥ x ≥ b` and there exists `y ≥ 0` with `Aᵀ *ᵥ y = c`
and `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem isFreeIneqPrimalOptimal_iff_exists_isFreeIneqDualFeasible_eq
    {A : Matrix m n K} {b : m → K} {c x : n → K} :
    IsFreeIneqPrimalOptimal A b c x ↔
      IsFreeIneqPrimalFeasible A b x ∧
        ∃ y : m → K, IsFreeIneqDualFeasible A c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y, hy, hEq⟩ ↦
    ⟨hx, fun _ hx' ↦ hEq.trans_le (freeIneq_weak_duality hx' hy)⟩⟩
  obtain ⟨y, hy, hEq⟩ := exists_isFreeIneqDualFeasible_of_isFreeIneqPrimalOptimal hx
  exact ⟨hx.1, y, hy, hEq.symm⟩

/-- **Zero-gap optimality characterization (free-variable dual)**. -/
theorem isFreeIneqDualOptimal_iff_exists_isFreeIneqPrimalFeasible_eq
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} :
    IsFreeIneqDualOptimal A b c y ↔
      IsFreeIneqDualFeasible A c y ∧
        ∃ x : n → K, IsFreeIneqPrimalFeasible A b x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, x, hx, hEq⟩ ↦
    ⟨hy, fun _ hy' ↦ (freeIneq_weak_duality hx hy').trans_eq hEq⟩⟩
  obtain ⟨x, hx, hEq⟩ := exists_isFreeIneqPrimalFeasible_of_isFreeIneqDualOptimal hy
  exact ⟨hy.1, x, hx, hEq⟩

/-- **Unconditional free-variable LP strong duality from primal and dual feasibility**. -/
theorem exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_feasible
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsFreeIneqPrimalFeasible A b x) (hD : ∃ y, IsFreeIneqDualFeasible A c y) :
    ∃ x y, IsFreeIneqPrimalOptimal A b c x ∧ IsFreeIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨y₀, hy₀⟩ := hD
  obtain ⟨y, z, hy, hz, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨y₀, isFreeIneqDualFeasible_iff_isPrimalFeasible_transpose.mp hy₀⟩
    ⟨-x₀, isFreeIneqPrimalFeasible_iff_isDualFeasible_neg.mp hx₀⟩
  refine ⟨-z, y, isFreeIneqPrimalOptimal_iff_isDualOptimal_neg.mpr (by simpa using hz),
    isFreeIneqDualOptimal_iff_isPrimalOptimal_neg.mpr hy, ?_⟩
  rw [dotProduct_neg, ← hEq, neg_dotProduct, neg_neg]

/-- **Unconditional free-variable LP strong duality from primal feasibility and boundedness below**.
-/
theorem exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_bddBelow
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : ∃ x, IsFreeIneqPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsFreeIneqPrimalFeasible A b x})) :
    ∃ x y, IsFreeIneqPrimalOptimal A b c x ∧ IsFreeIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨δ, hδ⟩ := hbdd
  obtain ⟨y₀, hy₀, -⟩ := exists_isFreeIneqDualFeasible_le_dotProduct_of_forall_le hfeas
    fun x hx ↦ hδ ⟨x, hx, rfl⟩
  exact exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_feasible hfeas ⟨y₀, hy₀⟩

end StrongDuality

section RealInfSup
variable {m n : Type*}

/-- Over `ℝ`, the objective value of a free-variable primal optimal solution equals `sInf`. -/
theorem IsFreeIneqPrimalOptimal.dotProduct_eq_sInf [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} (hx : IsFreeIneqPrimalOptimal A b c x) :
    c ⬝ᵥ x = sInf ((c ⬝ᵥ ·) '' freeIneqFeasibleSet A b) :=
  (show IsLeast ((c ⬝ᵥ ·) '' freeIneqFeasibleSet A b) (c ⬝ᵥ x) from
    ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hx.le_dotProduct hx'⟩).csInf_eq.symm

/-- Over `ℝ`, the objective value of a free-variable dual optimal solution equals `sSup`. -/
theorem IsFreeIneqDualOptimal.dotProduct_eq_sSup [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ}
    (hy : IsFreeIneqDualOptimal A b c y) :
    b ⬝ᵥ y = sSup ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsFreeIneqDualFeasible A c y'}) :=
  (show IsGreatest ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsFreeIneqDualFeasible A c y'}) (b ⬝ᵥ y) from
    ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csSup_eq.symm

/-- Over `ℝ`, joint primal and dual feasibility yields equality of primal infimum and dual
supremum. -/
theorem sInf_freeIneqPrimalObj_eq_sSup_freeIneqDualObj_of_feasible [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hP : ∃ x, IsFreeIneqPrimalFeasible A b x) (hD : ∃ y, IsFreeIneqDualFeasible A c y) :
    sInf ((c ⬝ᵥ ·) '' freeIneqFeasibleSet A b) =
      sSup ((b ⬝ᵥ ·) '' {y : m → ℝ | IsFreeIneqDualFeasible A c y}) := by
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    exists_isFreeIneqPrimalOptimal_and_isFreeIneqDualOptimal_of_feasible hP hD
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

end RealInfSup

/-! ### Compact polyhedral optimal faces and Bauer maximization over extreme points -/

section PolyhedralOptFace
variable {m n : Type*} [Fintype n]

private lemma isCompactPolyhedron_of_nonempty_isBounded [Finite m]
    (A : Matrix m n ℝ) (b : m → ℝ) (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    Convex.IsCompactPolyhedron (freeIneqFeasibleSet A b) := by
  refine ⟨hne, Metric.isCompact_of_isClosed_isBounded (isClosed_freeIneqFeasibleSet A b) hbd, ?_⟩
  rw [freeIneqFeasibleSet_eq_halfspaceInter_neg]
  exact Optimization.LatticeFree.isConvexPolyhedron_halfspaceInter _ _

/-- Any nonempty bounded free-variable LP feasible set is a compact convex polyhedron. -/
theorem isCompactPolyhedron_freeIneqFeasibleSet [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    Convex.IsCompactPolyhedron (freeIneqFeasibleSet A b) :=
  isCompactPolyhedron_of_nonempty_isBounded A b hne hbd

/-- Every nonempty bounded free-variable LP attains its minimum for any cost vector `c`. -/
theorem nonempty_freeIneqOptSet_of_nonempty_isBounded [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} (c : n → ℝ)
    (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    (freeIneqOptSet A b c).Nonempty := by
  have hcomp := (isCompactPolyhedron_freeIneqFeasibleSet hne hbd).isCompact
  obtain ⟨x, hxP, hmin⟩ := hcomp.exists_isMinOn hne (continuous_dotProduct c).continuousOn
  exact ⟨x, hxP, fun x' hx' ↦ hmin hx'⟩

/-- The optimal set `freeIneqOptSet A b c` is an exposed face of `freeIneqFeasibleSet A b`. -/
theorem isFace_freeIneqOptSet (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    Convex.IsFace (freeIneqFeasibleSet A b) (freeIneqOptSet A b c) := by
  intro _
  refine ⟨-(dotCLM c), ?_⟩
  ext x
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [dotCLM_apply, neg_le_neg_iff] using h y hy
  · simpa [dotCLM_apply, neg_le_neg_iff] using h y hy

/-- Every nonempty optimal set of a bounded free-variable LP is a compact convex polyhedron. -/
theorem isCompactPolyhedron_freeIneqOptSet [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hoptne : (freeIneqOptSet A b c).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    Convex.IsCompactPolyhedron (freeIneqOptSet A b c) :=
  (isCompactPolyhedron_freeIneqFeasibleSet
    (hoptne.mono (freeIneqOptSet_subset_freeIneqFeasibleSet A b c)) hbd).of_isFace
    (isFace_freeIneqOptSet A b c) hoptne

/-- Over `ℝ`, a bounded optimal set equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_freeIneqOptSet [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hoptne : (freeIneqOptSet A b c).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    freeIneqOptSet A b c = convexHull ℝ ((freeIneqOptSet A b c).extremePoints ℝ) :=
  ((Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_freeIneqOptSet hoptne hbd)).2).convexHull_extremePoints

/-- Every extreme point of `freeIneqOptSet A b c` is an extreme point of `freeIneqFeasibleSet A b`.
-/
theorem extremePoints_freeIneqOptSet_subset (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    (freeIneqOptSet A b c).extremePoints ℝ ⊆ (freeIneqFeasibleSet A b).extremePoints ℝ := by
  rw [(isFace_freeIneqOptSet A b c).extremePoints_eq]
  exact Set.inter_subset_left

/-- **Bauer maximum principle on polyhedral optimal sets**: any convex function on
`freeIneqOptSet A b c` attains its maximum at an extreme point of `freeIneqFeasibleSet A b` lying
in `freeIneqOptSet A b c`. -/
theorem exists_isExtreme_and_isMaxOn_freeIneqOptSet_of_convexOn [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {f : (n → ℝ) → ℝ}
    (hoptne : (freeIneqOptSet A b c).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b))
    (hf : ConvexOn ℝ (freeIneqOptSet A b c) f) :
    ∃ x ∈ (freeIneqFeasibleSet A b).extremePoints ℝ,
      x ∈ freeIneqOptSet A b c ∧ ∀ x' ∈ freeIneqOptSet A b c, f x' ≤ f x := by
  classical
  have hpoly : Convex.IsPolytope (freeIneqOptSet A b c) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_freeIneqOptSet hoptne hbd)).2
  let S : Finset (n → ℝ) := hpoly.extremePoints_finite.toFinset
  have hS_coe : (S : Set (n → ℝ)) = (freeIneqOptSet A b c).extremePoints ℝ :=
    Set.Finite.coe_toFinset _
  have hSne : S.Nonempty := by
    by_contra hSem
    rw [Finset.not_nonempty_iff_eq_empty] at hSem
    have hhull : freeIneqOptSet A b c = ∅ := by
      rw [hpoly.convexHull_extremePoints, ← hS_coe, hSem, Finset.coe_empty, convexHull_empty]
    exact hoptne.ne_empty hhull
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S f hSne
  have hv_ext_opt : v ∈ (freeIneqOptSet A b c).extremePoints ℝ := hS_coe ▸ hvS
  refine ⟨v, extremePoints_freeIneqOptSet_subset A b c hv_ext_opt,
    extremePoints_subset hv_ext_opt, fun x' hx' ↦ ?_⟩
  rw [hpoly.convexHull_extremePoints, ← hS_coe] at hx'
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx'
  calc
    f (∑ u ∈ S, w u • u) ≤ ∑ u ∈ S, w u • f u :=
      hf.map_sum_le (fun u hu ↦ hw0 u hu) hw1 fun u hu ↦
        extremePoints_subset (hS_coe ▸ Finset.mem_coe.mpr hu)
    _ ≤ ∑ u ∈ S, w u * f v := Finset.sum_le_sum fun u hu ↦ by
      rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hvmax u hu) (hw0 u hu)
    _ = f v := by rw [← Finset.sum_mul, hw1, one_mul]

end PolyhedralOptFace

/-! ### Active extreme bases, strict conic perturbations, and row count lower bound -/

section ActiveBasis

private lemma exists_linearIndependent_nonneg_sum_eq_module
    {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] {a : ι → V} {v : V}
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hv : ∑ i, y i • a i = v) :
    ∃ (J : Finset ι) (μ : ι → ℝ),
      LinearIndependent ℝ (fun j : J ↦ a j.val) ∧ (∀ i, 0 ≤ μ i) ∧
        (∀ i ∉ J, μ i = 0) ∧ (∀ i, y i = 0 → μ i = 0) ∧ ∑ i, μ i • a i = v := by
  classical
  generalize hk : (Finset.univ.filter fun i ↦ y i ≠ 0).card = k
  induction k using Nat.strong_induction_on generalizing y with
  | ind k ih =>
    let S : Finset ι := Finset.univ.filter fun i ↦ y i ≠ 0
    by_cases hli : LinearIndependent ℝ (fun j : S ↦ a j.val)
    · refine ⟨S, y, hli, hy, fun i hi ↦ ?_, fun _ h ↦ h, hv⟩
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g, hgsum, j₀, hj₀⟩ := hli
      obtain ⟨g', hg'sum, j₁, hj₁⟩ :
          ∃ g' : S → ℝ, ∑ j : S, g' j • a j.val = 0 ∧ ∃ j : S, 0 < g' j := by
        rcases lt_or_gt_of_ne hj₀ with hlt | hgt
        · refine ⟨-g, ?_, j₀, neg_pos.mpr hlt⟩
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero]
        · exact ⟨g, hgsum, j₀, hgt⟩
      let T : Finset S := Finset.univ.filter fun j ↦ 0 < g' j
      have hTne : T.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
      let ratio : S → ℝ := fun j ↦ y j.val / g' j
      obtain ⟨jmin, hjminT, hjmin_le⟩ := Finset.exists_min_image T ratio hTne
      have hg'jmin : 0 < g' jmin := (Finset.mem_filter.mp hjminT).2
      have hyjmin : 0 < y jmin.val :=
        lt_of_le_of_ne (hy jmin.val) (Ne.symm (Finset.mem_filter.mp jmin.property).2)
      let t : ℝ := ratio jmin
      have ht_pos : 0 < t := div_pos hyjmin hg'jmin
      let extG : ι → ℝ := fun i ↦ if hi : i ∈ S then g' ⟨i, hi⟩ else 0
      have hextG_sum : ∑ i, extG i • a i = 0 := by
        have hs : ∑ i ∈ S, extG i • a i = ∑ j : S, g' j • a j.val := by
          rw [← Finset.sum_attach (s := S)]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [extG, j.property]
        rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [extG, hi], hs, hg'sum]
      let y' : ι → ℝ := fun i ↦ y i - t * extG i
      have hy'_nn : ∀ i, 0 ≤ y' i := fun i ↦ by
        by_cases hiS : i ∈ S
        · have hext_val : extG i = g' ⟨i, hiS⟩ := by dsimp [extG]; split_ifs; rfl
          by_cases hpos : 0 < g' ⟨i, hiS⟩
          · have hjT : ⟨i, hiS⟩ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
            have hle := hjmin_le ⟨i, hiS⟩ hjT
            dsimp only [t, ratio] at hle ⊢
            dsimp only [y']
            rw [sub_nonneg, hext_val]
            exact (le_div_iff₀ hpos).mp hle
          · have hle0 : extG i ≤ 0 := by rw [hext_val]; exact not_lt.mp hpos
            dsimp only [y']
            linarith [hy i, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle0]
        · have hy0 : y i = 0 := by
            by_contra hne
            exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [y', extG, hiS, hy0]
      have hy'_sum : ∑ i, y' i • a i = v := by
        have heq : ∑ i, y' i • a i = (∑ i, y i • a i) - t • ∑ i, extG i • a i := by
          simp only [y', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [heq, hextG_sum, smul_zero, sub_zero, hv]
      have hy'_zero_of : ∀ i, y i = 0 → y' i = 0 := fun i hy0 ↦ by
        have hiS : i ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 hy0
        simp [y', extG, hiS, hy0]
      have hjmin_zero : y' jmin.val = 0 := by
        have hext_min : extG jmin.val = g' jmin := by
          dsimp [extG]
          split_ifs with h
          · congr
          · exact False.elim (h jmin.property)
        have hEq : t * extG jmin.val = y jmin.val := by
          rw [hext_min]
          exact div_mul_cancel₀ _ hg'jmin.ne'
        simp [y', hEq]
      have hsub : (Finset.univ.filter fun i ↦ y' i ≠ 0) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hy0 ↦
            (Finset.mem_filter.mp hi).2 (hy'_zero_of i hy0)⟩, fun heq ↦ ?_⟩
        have hmem : jmin.val ∈ Finset.univ.filter fun i ↦ y' i ≠ 0 := heq.symm ▸ jmin.property
        exact (Finset.mem_filter.mp hmem).2 hjmin_zero
      obtain ⟨J, μ, hJli, hμ0, hμJ, hμy', hμsum⟩ :=
        ih _ (hk ▸ Finset.card_lt_card hsub) hy'_nn hy'_sum rfl
      exact ⟨J, μ, hJli, hμ0, hμJ, fun i hy0 ↦ hμy' i (hy'_zero_of i hy0), hμsum⟩

private lemma span_eq_top_of_forall_dotProduct_eq_zero {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : ∀ w : n → ℝ, (∀ s ∈ S, s ⬝ᵥ w = 0) → w = 0) :
    Submodule.span ℝ S = ⊤ := by
  classical
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
    (Submodule.span ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let w : n → ℝ := fun j ↦ φ (Pi.single j 1)
  have hw0 : w = 0 := hS w fun s hs ↦ by
    have hs_span : s ∈ Submodule.span ℝ S := Submodule.subset_span hs
    have hker := hφ_ker hs_span
    rw [LinearMap.mem_ker] at hker
    have hs_decomp : s = ∑ j : n, s j • Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    calc
      s ⬝ᵥ w = ∑ j : n, s j * φ (Pi.single j 1) := rfl
      _ = φ (∑ j : n, s j • Pi.single j (1 : ℝ)) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = φ s := by rw [← hs_decomp]
      _ = 0 := hker
  refine hφ_ne (LinearMap.ext fun v ↦ ?_)
  have hv_decomp : v = ∑ j : n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hv_decomp, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [map_smul, show φ (Pi.single j 1) = w j from rfl, hw0, Pi.zero_apply, smul_zero]

private lemma eq_zero_of_span_dotProduct_eq_zero {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hspan : Submodule.span ℝ S = ⊤) {v : n → ℝ}
    (hS : ∀ s ∈ S, s ⬝ᵥ v = 0) : v = 0 := by
  classical
  have hperp : ∀ w : n → ℝ, w ⬝ᵥ v = 0 := fun w ↦ by
    have hw : w ∈ Submodule.span ℝ S := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (fun u hu ↦ hS u hu) (by simp)
      (fun u z _ _ hu hz ↦ by rw [add_dotProduct, hu, hz, add_zero])
      (fun r u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hw
  ext j
  simpa using hperp (Pi.single j 1)

private lemma exists_basis_active_extension
    {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (freeIneqFeasibleSet A b).extremePoints ℝ)
    {J : Finset m} (hJact : ∀ j ∈ J, (A *ᵥ x) j = b j)
    (hJli : LinearIndependent ℝ (fun j : J ↦ A j.val)) :
    ∃ I : Finset m,
      J ⊆ I ∧ I.card = Fintype.card n ∧ (∀ i ∈ I, (A *ᵥ x) i = b i) ∧
        LinearIndependent ℝ (fun i : I ↦ A i.val) := by
  classical
  have hx_extr :
      ∀ w : n → ℝ, (∀ i : m, (A *ᵥ x) i = b i → A i ⬝ᵥ w = 0) → w = 0 := by
    have hiff := ((-A).mem_extremePoints_halfspacePolyhedron_iff).mp
      (freeIneqFeasibleSet_eq_halfspacePolyhedron A b ▸ hx)
    intro w hw
    apply hiff.2 w
    intro i hi
    have hi' : (A *ᵥ x) i = b i := by
      simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_inj] using hi
    rw [Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero]
    exact hw i hi'
  have hspan_act : Submodule.span ℝ (A '' {i : m | (A *ᵥ x) i = b i}) = ⊤ :=
    span_eq_top_of_forall_dotProduct_eq_zero fun w hw ↦
      hx_extr w fun i hi ↦ hw (A i) ⟨i, hi, rfl⟩
  have hstep : ∀ k : ℕ, ∀ I : Finset m, Fintype.card n - I.card = k →
      (∀ i ∈ I, (A *ᵥ x) i = b i) → LinearIndependent ℝ (fun i : I ↦ A i.val) →
      ∃ I' : Finset m, I ⊆ I' ∧ I'.card = Fintype.card n ∧
        (∀ i ∈ I', (A *ᵥ x) i = b i) ∧ LinearIndependent ℝ (fun i : I' ↦ A i.val) := by
    intro k
    induction k with
    | zero =>
      intro I hk hIact hIli
      have hle : I.card ≤ Fintype.card n := by
        have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I ↦ A i.val)) ≤
            Module.finrank ℝ (n → ℝ) := Submodule.finrank_le _
        rw [finrank_span_eq_card hIli, Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at hfin
        exact hfin
      exact ⟨I, Set.Subset.rfl, by omega, hIact, hIli⟩
    | succ k ih =>
      intro I hk hIact hIli
      let spanI : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Set.range fun i : I ↦ A i.val)
      have hlt : I.card < Fintype.card n := by omega
      have hspan_ne : spanI ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank ℝ spanI = Module.finrank ℝ (⊤ : Submodule ℝ (n → ℝ)) :=
          congrArg (fun S : Submodule ℝ (n → ℝ) ↦ Module.finrank ℝ S) htop
        rw [finrank_top, finrank_span_eq_card hIli, Fintype.card_coe,
          Module.finrank_fintype_fun_eq_card] at hfin
        omega
      have hex : ∃ i₀ : m, (A *ᵥ x) i₀ = b i₀ ∧ A i₀ ∉ spanI := by
        by_contra hall
        push Not at hall
        have hle_top : Submodule.span ℝ (A '' {i : m | (A *ᵥ x) i = b i}) ≤ spanI := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          exact hall i hi
        rw [hspan_act, top_le_iff] at hle_top
        exact hspan_ne hle_top
      obtain ⟨i₀, hi₀_act, hi₀_not⟩ := hex
      have hi₀_notI : i₀ ∉ I := fun hmem ↦
        hi₀_not (Submodule.subset_span ⟨⟨i₀, hmem⟩, rfl⟩)
      let I1 : Finset m := insert i₀ I
      let e : Option I ≃ I1 :=
        { toFun := fun o ↦ match o with
            | none => ⟨i₀, Finset.mem_insert_self i₀ I⟩
            | some i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩
          invFun := fun i ↦ if hi : i.val = i₀ then none else
            some ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩
          left_inv := fun o ↦ match o with
            | none => by simp
            | some i => by
              have hne : i.val ≠ i₀ := fun h ↦ hi₀_notI (h ▸ i.property)
              simp [hne]
          right_inv := fun ⟨i, hi⟩ ↦ by
            by_cases h : i = i₀
            · subst h; simp
            · simp [h] }
      have hI1_li : LinearIndependent ℝ (fun i : I1 ↦ A i.val) := by
        have hopt : LinearIndependent ℝ (fun o : Option I ↦ A (e o).val) := by
          have heq : (fun o : Option I ↦ A (e o).val) =
              fun o ↦ Option.casesOn' o (A i₀) (fun i : I ↦ A i.val) := by
            funext o
            cases o <;> rfl
          rw [heq]
          exact hIli.option hi₀_not
        have hcomp : (fun i : I1 ↦ A i.val) = (fun o : Option I ↦ A (e o).val) ∘ e.symm := by
          funext i; simp
        rw [hcomp]
        exact hopt.comp e.symm e.symm.injective
      have hI1_act : ∀ i ∈ I1, (A *ᵥ x) i = b i := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · exact hi₀_act
        · exact hIact i hiI
      have hcard1 : I1.card = I.card + 1 := Finset.card_insert_of_notMem hi₀_notI
      obtain ⟨I', hI1I', hI'card, hI'act, hI'li⟩ := ih I1 (by omega) hI1_act hI1_li
      exact ⟨I', fun i hi ↦ hI1I' (Finset.mem_insert_of_mem hi), hI'card, hI'act, hI'li⟩
  exact hstep (Fintype.card n - J.card) J rfl hJact hJli

/-- Every extreme point `x` of `freeIneqFeasibleSet A b` admits a cardinality-`n` subset
`I : Finset m` of active constraints whose row vectors `(fun i : I ↦ A i.1)` are linearly
independent (a basis of `n → ℝ`). No nondegeneracy assumption is required. -/
theorem exists_basis_active_of_mem_extremePoints
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (freeIneqFeasibleSet A b).extremePoints ℝ) :
    ∃ I : Finset m,
      I.card = Fintype.card n ∧ (∀ i ∈ I, (A *ᵥ x) i = b i) ∧
        LinearIndependent ℝ (fun i : I ↦ A i.val) := by
  obtain ⟨I, -, hcard, hact, hli⟩ :=
    exists_basis_active_extension hx (J := ∅) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
      linearIndependent_empty_type
  exact ⟨I, hcard, hact, hli⟩

/-- **Strict conic uniqueness**: if `I : Finset m` has cardinality `Fintype.card n` with linearly
independent active rows at `x` (`∀ i ∈ I, (A *ᵥ x) i = b i`) and
`c ∈ strictConicHull ℝ (fun i : I ↦ A i.1)`, then `x` is the **unique** optimal solution of
`min {c ⬝ᵥ x' | A *ᵥ x' ≥ b}`. -/
theorem freeIneqOptSet_eq_singleton_of_strictConicHull_basis
    {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {I : Finset m}
    (hx : IsFreeIneqPrimalFeasible A b x) (hact : ∀ i ∈ I, (A *ᵥ x) i = b i)
    (hcard : I.card = Fintype.card n) (hli : LinearIndependent ℝ (fun i : I ↦ A i.val))
    (hc : c ∈ strictConicHull ℝ (fun i : I ↦ A i.val)) :
    freeIneqOptSet A b c = {x} := by
  classical
  obtain ⟨lam, hlam_pos, hlam_sum⟩ := hc
  have hx_opt : IsFreeIneqPrimalOptimal A b c x := by
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    rw [← sub_nonneg, ← dotProduct_sub, ← hlam_sum]
    have hsum :
        (∑ i : I, lam i • A i.val) ⬝ᵥ (x' - x) = ∑ i : I, lam i * (A i.val ⬝ᵥ (x' - x)) := by
      simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hsum]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le ?_
    rw [dotProduct_sub]
    have hle : b i.val ≤ (A *ᵥ x') i.val := hx'.le_mulVec i.val
    have heq : (A *ᵥ x) i.val = b i.val := hact i.val i.property
    change 0 ≤ (A *ᵥ x') i.val - (A *ᵥ x) i.val
    linarith
  have hspan_top : Submodule.span ℝ (Set.range fun i : I ↦ A i.val) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank' hli (by simpa [Fintype.card_coe] using hcard)
  ext x'
  simp only [mem_freeIneqOptSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx' ↦ ?_, fun h ↦ h ▸ hx_opt⟩
  have hval_eq : c ⬝ᵥ (x' - x) = 0 := by
    rw [dotProduct_sub, sub_eq_zero]
    exact le_antisymm (hx'.le_dotProduct hx) (hx_opt.le_dotProduct hx'.1)
  have hsum_zero : ∑ i : I, lam i * (A i.val ⬝ᵥ (x' - x)) = 0 := by
    rw [← hval_eq, ← hlam_sum]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ lam i * (A i.val ⬝ᵥ (x' - x)) :=
    fun i _ ↦ mul_nonneg (hlam_pos i).le (by
      rw [dotProduct_sub]
      have hle : b i.val ≤ (A *ᵥ x') i.val := hx'.1.le_mulVec i.val
      have heq : (A *ᵥ x) i.val = b i.val := hact i.val i.property
      change 0 ≤ (A *ᵥ x') i.val - (A *ᵥ x) i.val
      linarith)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  have hdiff : x' - x = 0 := by
    refine eq_zero_of_span_dotProduct_eq_zero hspan_top ?_
    rintro s ⟨i, rfl⟩
    exact (mul_eq_zero.mp (hall_zero i (Finset.mem_univ i))).resolve_left (hlam_pos i).ne'
  exact sub_eq_zero.mp hdiff

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Given an extreme point `x ∈ (freeIneqFeasibleSet A b).extremePoints ℝ` and a complementary
nonnegative representation `Aᵀ *ᵥ y = c` supported on rows active at `x`, there exist a
cardinality-`n` linearly independent active row basis `I : Finset m` and a nonnegative vector
`μ : m → ℝ` supported on `I` with `Aᵀ *ᵥ μ = c`. -/
theorem exists_basis_active_and_nonneg_mulVec_of_isExtreme
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} {y : m → ℝ}
    (hx : x ∈ (freeIneqFeasibleSet A b).extremePoints ℝ)
    (hy0 : ∀ i, 0 ≤ y i) (hyc : Aᵀ *ᵥ y = c) (hycs : ∀ i, (A *ᵥ x) i ≠ b i → y i = 0) :
    ∃ (I : Finset m) (μ : m → ℝ),
      I.card = Fintype.card n ∧ (∀ i ∈ I, (A *ᵥ x) i = b i) ∧
        LinearIndependent ℝ (fun i : I ↦ A i.val) ∧
        (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ I, μ i = 0) ∧ Aᵀ *ᵥ μ = c := by
  classical
  have hy_sum : ∑ i : m, y i • A i = c := by
    rw [← hyc]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  obtain ⟨J, μ, hJli, hμ0, hμJ, hμy, hμ_sum⟩ :=
    exists_linearIndependent_nonneg_sum_eq_module hy0 hy_sum
  obtain ⟨J', hJ'sub, hJ'act, hJ'mem⟩ :
      ∃ J' : Finset m, J' ⊆ J ∧ (∀ j ∈ J', (A *ᵥ x) j = b j) ∧
        ∀ j ∈ J, (A *ᵥ x) j = b j → j ∈ J' :=
    ⟨J.filter fun i ↦ (A *ᵥ x) i = b i, Finset.filter_subset _ _,
      fun _ hj ↦ (Finset.mem_filter.mp hj).2, fun j hj hact ↦ Finset.mem_filter.mpr ⟨hj, hact⟩⟩
  let emb : J' → J := fun j ↦ ⟨j.val, hJ'sub j.property⟩
  have hemb : Function.Injective emb := fun u v h ↦
    Subtype.ext (congrArg (fun k : J ↦ k.val) h)
  have hJ'li : LinearIndependent ℝ (fun j : J' ↦ A j.val) := by
    change LinearIndependent ℝ ((fun j : J ↦ A j.val) ∘ emb)
    exact hJli.comp emb hemb
  obtain ⟨I, hJI, hIcard, hIact, hIli⟩ := exists_basis_active_extension hx hJ'act hJ'li
  refine ⟨I, μ, hIcard, hIact, hIli, hμ0, fun i hi ↦ ?_, ?_⟩
  · by_cases hiJ : i ∈ J
    · have hne : (A *ᵥ x) i ≠ b i := fun hact ↦ hi (hJI (hJ'mem i hiJ hact))
      exact hμy i (hycs i hne)
    · exact hμJ i hiJ
  · rw [← hμ_sum]
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- For any optimal extreme point `x` of a free-variable LP over `ℝ`, there exist a
cardinality-`n` linearly independent active row basis `I : Finset m` at `x` and a complementary
dual optimal vector `μ : m → ℝ` supported on `I`. -/
theorem exists_basis_active_and_dual_of_mem_extremePoints_optSet
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    (hxext : x ∈ (freeIneqFeasibleSet A b).extremePoints ℝ)
    (hxopt : IsFreeIneqPrimalOptimal A b c x) :
    ∃ (I : Finset m) (μ : m → ℝ),
      I.card = Fintype.card n ∧ (∀ i ∈ I, (A *ᵥ x) i = b i) ∧
        LinearIndependent ℝ (fun i : I ↦ A i.val) ∧
        IsFreeIneqDualFeasible A c μ ∧ (∀ i ∉ I, μ i = 0) ∧ c ⬝ᵥ x = b ⬝ᵥ μ := by
  obtain ⟨y, hy, hyEq⟩ := exists_isFreeIneqDualFeasible_of_isFreeIneqPrimalOptimal hxopt
  have hycs : ∀ i, (A *ᵥ x) i ≠ b i → y i = 0 := fun i hne ↦ by
    have hcs := (freeIneq_complementary_slackness_iff hxopt.1 hy).mp hyEq.symm i
    exact (mul_eq_zero.mp hcs).resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨I, μ, hcard, hact, hli, hμ0, hμout, hμc⟩ :=
    exists_basis_active_and_nonneg_mulVec_of_isExtreme hxext hy.nonneg hy.1 hycs
  refine ⟨I, μ, hcard, hact, hli, ⟨hμc, hμ0⟩, hμout, ?_⟩
  refine (freeIneq_complementary_slackness_iff hxopt.1 ⟨hμc, hμ0⟩).mpr fun i ↦ ?_
  by_cases hi : i ∈ I
  · simp [hact i hi]
  · simp [hμout i hi]

/-- Any active linearly independent row subset `I : Finset m` at a feasible point `x` produces a
strict conic combination `c ∈ strictConicHull ℝ (fun i : I ↦ A i.1)` with strictly positive
multipliers on `I` for which `x` is primal optimal. -/
theorem exists_strictPos_mulVec_of_basis_active
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} {I : Finset m}
    (hx : IsFreeIneqPrimalFeasible A b x) (hact : ∀ i ∈ I, (A *ᵥ x) i = b i) :
    ∃ (c : n → ℝ) (y : m → ℝ),
      c ∈ strictConicHull ℝ (fun i : I ↦ A i.val) ∧
        IsFreeIneqDualFeasible A c y ∧ (∀ i ∈ I, 0 < y i) ∧ (∀ i ∉ I, y i = 0) ∧
        IsFreeIneqPrimalOptimal A b c x := by
  classical
  let y : m → ℝ := fun i ↦ if i ∈ I then 1 else 0
  let c : n → ℝ := Aᵀ *ᵥ y
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by dsimp [y]; split_ifs <;> norm_num
  have hyI : ∀ i ∈ I, 0 < y i := fun i hi ↦ by simp [y, hi]
  have hyOut : ∀ i ∉ I, y i = 0 := fun i hi ↦ by simp [y, hi]
  have hc_cone : c ∈ strictConicHull ℝ (fun i : I ↦ A i.val) := by
    refine ⟨fun i ↦ y i.val, fun i ↦ hyI i.val i.property, ?_⟩
    rw [Finset.univ_eq_attach]
    ext j
    simp only [c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_attach (s := I) (f := fun i ↦ y i * A i j),
      ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hyOut i hi]]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hxopt : IsFreeIneqPrimalOptimal A b c x :=
    isFreeIneqPrimalOptimal_of_complementary_slackness hx ⟨rfl, hy0⟩ fun i ↦ by
      by_cases hi : i ∈ I <;> simp [hact, hyOut, hi]
  exact ⟨c, y, hc_cone, ⟨rfl, hy0⟩, hyI, hyOut, hxopt⟩

/-- Whenever `[Nonempty n]` and `I : Finset m` is a linearly independent active basis at a feasible
point `x` (`I.card = Fintype.card n`), there exists an `L¹`-unit cost vector
`c ∈ strictConicHull ℝ (fun i : I ↦ A i.1)` (`‖WithLp.toLp 1 c‖ = 1`) making `x` optimal with a
strictly positive multiplier vector supported on `I`. -/
theorem exists_unitL1_strictPos_mulVec_of_basis_active [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} {I : Finset m}
    (hx : IsFreeIneqPrimalFeasible A b x) (hact : ∀ i ∈ I, (A *ᵥ x) i = b i)
    (hcard : I.card = Fintype.card n) (hli : LinearIndependent ℝ (fun i : I ↦ A i.val)) :
    ∃ (c : n → ℝ) (y : m → ℝ),
      ‖WithLp.toLp 1 c‖ = 1 ∧ c ∈ strictConicHull ℝ (fun i : I ↦ A i.val) ∧
        IsFreeIneqDualFeasible A c y ∧ (∀ i ∈ I, 0 < y i) ∧ (∀ i ∉ I, y i = 0) ∧
        IsFreeIneqPrimalOptimal A b c x := by
  classical
  have hIne : I.Nonempty := Finset.card_pos.mp (hcard ▸ Fintype.card_pos)
  obtain ⟨c₀, y₀, hc₀_cone, hy₀, hy₀I, hy₀Out, hxopt₀⟩ :=
    exists_strictPos_mulVec_of_basis_active hx hact
  obtain ⟨lam₀, hlam₀_pos, hlam₀_sum⟩ := hc₀_cone
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ by
    rw [hc0] at hlam₀_sum
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) lam₀ hlam₀_sum
    obtain ⟨i₀, hi₀⟩ := hIne
    exact (hlam₀_pos ⟨i₀, hi₀⟩).ne' (hcoeff ⟨i₀, hi₀⟩)
  have hnorm_pos : 0 < ‖WithLp.toLp 1 c₀‖ := norm_pos_iff.mpr (by
    intro h0
    apply hc₀_ne
    exact funext fun j ↦ by simpa using congrArg (fun v : PiLp 1 (fun _ : n ↦ ℝ) ↦ v j) h0)
  let α : ℝ := ‖WithLp.toLp 1 c₀‖
  have hα_pos : 0 < α := hnorm_pos
  refine ⟨α⁻¹ • c₀, α⁻¹ • y₀, ?_, ?_, ?_, fun i hi ↦ mul_pos (inv_pos.mpr hα_pos) (hy₀I i hi),
    fun i hi ↦ by simp [hy₀Out i hi], ?_⟩
  · rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    exact inv_mul_cancel₀ hα_pos.ne'
  · refine ⟨fun i ↦ α⁻¹ * lam₀ i, fun i ↦ mul_pos (inv_pos.mpr hα_pos) (hlam₀_pos i), ?_⟩
    calc
      ∑ i : I, (α⁻¹ * lam₀ i) • A i.val = α⁻¹ • ∑ i : I, lam₀ i • A i.val := by
        simp only [mul_smul, Finset.smul_sum]
      _ = α⁻¹ • c₀ := by rw [hlam₀_sum]
  · refine ⟨?_, fun i ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hy₀.nonneg i)⟩
    rw [Matrix.mulVec_smul, hy₀.1]
  · refine ⟨hx, fun x' hx' ↦ ?_⟩
    simpa [smul_dotProduct, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (hxopt₀.le_dotProduct hx') (inv_nonneg.mpr hα_pos.le)

/-- **Polyhedral constraint-count lower bound**: every nonempty bounded free-variable polyhedron
`{x : n → ℝ | b ≤ A *ᵥ x}` with `Nonempty n` has at least `Fintype.card n + 1` constraints. -/
theorem card_add_one_le_rows_of_nonempty_isBounded [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (freeIneqFeasibleSet A b).Nonempty)
    (hbd : Bornology.IsBounded (freeIneqFeasibleSet A b)) :
    Fintype.card n + 1 ≤ Fintype.card m := by
  classical
  have hpoly : Convex.IsPolytope (freeIneqFeasibleSet A b) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_freeIneqFeasibleSet hne hbd)).2
  have hext_ne : ((freeIneqFeasibleSet A b).extremePoints ℝ).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h0 : freeIneqFeasibleSet A b = ∅ := by
      rw [hpoly.convexHull_extremePoints, hem, convexHull_empty]
    exact hne.ne_empty h0
  obtain ⟨x, hxext⟩ := hext_ne
  obtain ⟨I, hIcard, -, hIli⟩ := exists_basis_active_of_mem_extremePoints hxext
  have hle_m : Fintype.card n ≤ Fintype.card m := by
    rw [← hIcard]
    exact Finset.card_le_univ I
  by_contra hnot
  have hmeq : I.card = Fintype.card m := by omega
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I hmeq
  let eI : m ≃ I :=
    Equiv.ofBijective (fun i ↦ ⟨i, hIuniv ▸ Finset.mem_univ i⟩)
      ⟨fun i j h ↦ congrArg Subtype.val h, fun ⟨i, _⟩ ↦ ⟨i, rfl⟩⟩
  have hli_m : LinearIndependent ℝ (fun i : m ↦ A i) := by
    have : (fun i : m ↦ A i) = (fun i : I ↦ A i.val) ∘ eI := rfl
    rw [this]
    exact hIli.comp eI eI.injective
  have hspan_m : ⊤ ≤ Submodule.span ℝ (Set.range fun i : m ↦ A i) := by
    have hspan_I : Submodule.span ℝ (Set.range fun i : I ↦ A i.val) = ⊤ :=
      LinearIndependent.span_eq_top_of_card_eq_finrank' hIli
        (by simpa [Fintype.card_coe] using hIcard)
    have hrange : Set.range (fun i : m ↦ A i) = Set.range (fun i : I ↦ A i.val) := by
      ext v
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eI i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩⟩
    rw [hrange, hspan_I]
  let Bm : Module.Basis m ℝ (n → ℝ) := Module.Basis.mk hli_m hspan_m
  let φ : (n → ℝ) →ₗ[ℝ] ℝ := Bm.constr ℝ (fun _ : m ↦ (1 : ℝ))
  let w : n → ℝ := fun j ↦ φ (Pi.single j 1)
  have hAw : ∀ i : m, A i ⬝ᵥ w = 1 := fun i ↦ by
    have hAi : A i = ∑ j : n, A i j • Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    calc
      A i ⬝ᵥ w = ∑ j : n, A i j * φ (Pi.single j 1) := rfl
      _ = φ (∑ j : n, A i j • Pi.single j (1 : ℝ)) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = φ (A i) := by rw [← hAi]
      _ = φ (Bm i) := by rw [Module.Basis.mk_apply]
      _ = 1 := by simp [φ]
  have hx_mem : x ∈ freeIneqFeasibleSet A b := extremePoints_subset hxext
  have hray : ∀ t : ℝ, 0 < t → x + t • w ∈ freeIneqFeasibleSet A b := fun t ht i ↦ by
    have hi_x := hx_mem.le_mulVec i
    have hmul : (A *ᵥ (x + t • w)) i = (A *ᵥ x) i + t * (A i ⬝ᵥ w) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hmul, hAw i, mul_one]
    linarith
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ)).mp hbd
  have hm_ne : Nonempty m := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hle_m)
  obtain ⟨i₀⟩ := hm_ne
  have hw0 : w = 0 := by
    by_contra hwne
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    let t : ℝ := (max R 0 + ‖x‖ + 1) / ‖w‖
    have htp : 0 < t := div_pos (by positivity) hwp
    have hbdR : ‖x + t • w‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
    have htri : ‖t • w‖ ≤ ‖x + t • w‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + t • w) x
    have htv : ‖t • w‖ = max R 0 + ‖x‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hwp.ne']
    linarith [le_max_left R 0]
  have hcontra := hAw i₀
  rw [hw0, dotProduct_zero] at hcontra
  norm_num at hcontra

end ActiveBasis

/-! ### Nontrivial `Fin 2 → ℝ` witnesses -/

section Witnesses

private def triAFin2 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, _ => -1

private def tribFin2 : Fin 3 → ℝ := ![0, 0, -1]

private lemma triAFin2_feasible_iff {x : Fin 2 → ℝ} :
    IsFreeIneqPrimalFeasible triAFin2 tribFin2 x ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  simp only [isFreeIneqPrimalFeasible_iff, Fin.forall_fin_succ, Fin.isValue]
  norm_num [triAFin2, tribFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive `Fin 2` witness for `IsFreeIneqPrimalFeasible`. -/
theorem exists_isFreeIneqPrimalFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (x : Fin 2 → ℝ),
      IsFreeIneqPrimalFeasible A b x :=
  ⟨triAFin2, tribFin2, 0, triAFin2_feasible_iff.mpr (by norm_num)⟩

/-- Negative `Fin 2` witness for `IsFreeIneqPrimalFeasible`. -/
theorem exists_not_isFreeIneqPrimalFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (x : Fin 2 → ℝ),
      ¬ IsFreeIneqPrimalFeasible A b x :=
  ⟨triAFin2, tribFin2, fun _ ↦ 1, fun h ↦ by
    have htri := triAFin2_feasible_iff.mp h
    norm_num at htri⟩

/-- Positive `Fin 2` witness for `IsFreeIneqDualFeasible`. -/
theorem exists_isFreeIneqDualFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (c : Fin 2 → ℝ) (y : Fin 3 → ℝ),
      IsFreeIneqDualFeasible A c y := by
  refine ⟨triAFin2, fun _ ↦ 1, ![1, 1, 0], funext fun j ↦ ?_,
    fun i ↦ by fin_cases i <;> norm_num⟩
  fin_cases j <;> simp [triAFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Negative `Fin 2` witness for `IsFreeIneqDualFeasible`. -/
theorem exists_not_isFreeIneqDualFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (c : Fin 2 → ℝ) (y : Fin 3 → ℝ),
      ¬ IsFreeIneqDualFeasible A c y :=
  ⟨triAFin2, fun _ ↦ 1, fun _ ↦ -1, fun h ↦ by have := h.nonneg 0; norm_num at this⟩

/-- Coupled `Fin 2` strong-duality and singleton strict-conic witness on the unit triangle. -/
theorem exists_freeIneq_strictConic_witness_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (c x : Fin 2 → ℝ) (y : Fin 3 → ℝ),
      Bornology.IsBounded (freeIneqFeasibleSet A b) ∧
      ‖WithLp.toLp 1 c‖ = 1 ∧
      IsFreeIneqPrimalOptimal A b c x ∧
      IsFreeIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y ∧
      freeIneqOptSet A b c = {x} := by
  let I : Finset (Fin 3) := {0, 1}
  have hbd : Bornology.IsBounded (freeIneqFeasibleSet triAFin2 tribFin2) := by
    rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))]
    refine ⟨1, fun x hx ↦ ?_⟩
    obtain ⟨h0, h1, h01⟩ := triAFin2_feasible_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> dsimp
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_nonneg h1]; linarith
  have hx : IsFreeIneqPrimalFeasible triAFin2 tribFin2 0 :=
    triAFin2_feasible_iff.mpr (by norm_num)
  have hact : ∀ i ∈ I, (triAFin2 *ᵥ (0 : Fin 2 → ℝ)) i = tribFin2 i := fun i hi ↦ by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [triAFin2, tribFin2]
  have hcard : I.card = Fintype.card (Fin 2) := by simp [I]
  have hli : LinearIndependent ℝ (fun i : I ↦ triAFin2 i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hsum0 : ∑ k : I, g k * triAFin2 k.val 0 = g ⟨0, by simp [I]⟩ := by
      rw [Finset.sum_eq_single ⟨0, by simp [I]⟩]
      · simp [triAFin2]
      · intro k _ hkne
        rcases k with ⟨v, hv⟩
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact False.elim (hkne rfl)
        · simp [triAFin2]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsum1 : ∑ k : I, g k * triAFin2 k.val 1 = g ⟨1, by simp [I]⟩ := by
      rw [Finset.sum_eq_single ⟨1, by simp [I]⟩]
      · simp [triAFin2]
      · intro k _ hkne
        rcases k with ⟨v, hv⟩
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · simp [triAFin2]
        · exact False.elim (hkne rfl)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum0] at h0
    rw [hsum1] at h1
    rcases i with ⟨v, hv⟩
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> [exact h0; exact h1]
  obtain ⟨c, y, hnorm, hcone, hy_feas, -, hyOut, hx_opt⟩ :=
    exists_unitL1_strictPos_mulVec_of_basis_active hx hact hcard hli
  have hgap : c ⬝ᵥ 0 = tribFin2 ⬝ᵥ y :=
    (freeIneq_complementary_slackness_iff hx hy_feas).mpr fun i ↦ by
      by_cases hi : i ∈ I <;> simp [hact, hyOut, hi]
  exact ⟨triAFin2, tribFin2, c, 0, y, hbd, hnorm, hx_opt,
    ⟨hy_feas, fun _ hy' ↦ (freeIneq_weak_duality hx hy').trans_eq hgap⟩,
    hgap, freeIneqOptSet_eq_singleton_of_strictConicHull_basis hx hact hcard hli hcone⟩

end Witnesses

end LinearProgramming
