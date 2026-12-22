module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mixed-Integer Linear Programs, Valid Linear Cuts, and Cut Quality Measures

Reusable mathematical infrastructure for general mixed-integer linear programs (MILPs), valid
and separating linear cutting planes, and standard cut-selection quality measures and linear
scoring rules on finite-dimensional coordinate spaces `n → ℝ`:

1. **Linear cuts and mixed-integer linear programs**:
   `LinearCut` (`coeff ⬝ᵥ x ≤ rhs`), closed convex `LinearCut.halfspace`, `LinearCut.ValidFor`
   (antimonotone under `⊆`, preserved by `convexHull`), strict separation `LinearCut.Separates`,
   `LinearCut.violation`, `MixedIntegerLP` (objective `obj`, `A *ᵥ x ≤ b`, `EReal` bounds
   `lower, upper`, integer indices `intVars`), convex `lpFeasibleSet`, `intFeasibleSet`,
   `IsLPOptimal`, `IsIntOptimal`, and cut addition `addCut`.
2. **Standard cut quality measures and weighted scoring rules**:
   `integerSupport`, `objectiveParallelism`, `efficacy`, `directedCutoffDistance` (stated via the
   canonical `EuclideanSpace ℝ n` norm `‖WithLp.toLp 2 ·‖`), `simpleCutScore`, and four-weight
   `scipCutScore`.
3. **Concrete non-degenerate witness**:
   `witness_fin_three_cut_measures` on `Fin 3 → ℝ`.

## Main declarations

- `Optimization.LinearCut`, `Optimization.LinearCut.halfspace`,
  `Optimization.LinearCut.ValidFor`, `Optimization.LinearCut.Separates`,
  `Optimization.LinearCut.violation`.
- `Optimization.MixedIntegerLP`, `Optimization.MixedIntegerLP.lpFeasibleSet`,
  `Optimization.MixedIntegerLP.intFeasibleSet`, `Optimization.MixedIntegerLP.IsLPOptimal`,
  `Optimization.MixedIntegerLP.IsIntOptimal`,
  `Optimization.MixedIntegerLP.isIntOptimal_of_isLPOptimal_of_mem`,
  `Optimization.MixedIntegerLP.addCut`, `Optimization.MixedIntegerLP.addCut_lpFeasibleSet`,
  `Optimization.MixedIntegerLP.addCut_intFeasibleSet_of_validFor`,
  `Optimization.MixedIntegerLP.addCut_intFeasibleSet_eq_iff`.
- `Optimization.integerSupport`, `Optimization.objectiveParallelism`,
  `Optimization.efficacy`, `Optimization.directedCutoffDistance`,
  `Optimization.simpleCutScore`, `Optimization.scipCutScore`.
- `Optimization.witness_fin_three_cut_measures`.

## References

* Mark Turner, Thorsten Koch, Felipe Serrano, Michael Winkler, *Adaptive Cut Selection in
  Mixed-Integer Linear Programming*, arXiv:2202.10962 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### 1. Linear cuts and mixed-integer linear programs -/

section LinearCutAPI

/-- A linear cutting plane `coeff ⬝ᵥ x ≤ rhs` on the coordinate space `n → ℝ`. -/
@[ext]
structure LinearCut (n : Type*) where
  /-- Normal vector `a : n → ℝ` of the linear inequality `a ⬝ᵥ x ≤ rhs`. -/
  coeff : n → ℝ
  /-- Right-hand side `β : ℝ` of the linear inequality `a ⬝ᵥ x ≤ rhs`. -/
  rhs : ℝ

variable {n : Type*} [Fintype n]

/-- The closed half-space `{x : n → ℝ | cut.coeff ⬝ᵥ x ≤ cut.rhs}` defined by a linear cut. -/
def LinearCut.halfspace (cut : LinearCut n) : Set (n → ℝ) := {x | cut.coeff ⬝ᵥ x ≤ cut.rhs}

lemma LinearCut.halfspace_def (cut : LinearCut n) :
    cut.halfspace = {x | cut.coeff ⬝ᵥ x ≤ cut.rhs} := by rfl

@[simp, grind =] lemma LinearCut.mem_halfspace_iff {cut : LinearCut n} {x : n → ℝ} :
    x ∈ cut.halfspace ↔ cut.coeff ⬝ᵥ x ≤ cut.rhs := by rfl

private lemma LinearCut.halfspace_eq_matrix_halfspacePolyhedron (cut : LinearCut n) :
    cut.halfspace = (Matrix.of fun (_ : Unit) ↦ cut.coeff).halfspacePolyhedron fun _ ↦ cut.rhs := by
  ext x; simp [Matrix.mulVec, Pi.le_def]

/-- The half-space of any linear cut is convex. -/
theorem LinearCut.convex_halfspace (cut : LinearCut n) : Convex ℝ cut.halfspace := by
  rw [cut.halfspace_eq_matrix_halfspacePolyhedron]; exact Matrix.convex_halfspacePolyhedron _ _

/-- The half-space of any linear cut is closed in the product topology on `n → ℝ`. -/
theorem LinearCut.isClosed_halfspace (cut : LinearCut n) : IsClosed cut.halfspace := by
  rw [cut.halfspace_eq_matrix_halfspacePolyhedron]; exact Matrix.isClosed_halfspacePolyhedron _ _

/-- A linear cut `cut` is valid for a set `S ⊆ (n → ℝ)` if every `x ∈ S` satisfies
`cut.coeff ⬝ᵥ x ≤ cut.rhs`. -/
def LinearCut.ValidFor (cut : LinearCut n) (S : Set (n → ℝ)) : Prop :=
  ∀ x ∈ S, cut.coeff ⬝ᵥ x ≤ cut.rhs

lemma LinearCut.validFor_def (cut : LinearCut n) (S : Set (n → ℝ)) :
    cut.ValidFor S = (∀ x ∈ S, cut.coeff ⬝ᵥ x ≤ cut.rhs) := by rfl

@[simp, grind =] lemma LinearCut.validFor_iff {cut : LinearCut n} {S : Set (n → ℝ)} :
    cut.ValidFor S ↔ ∀ x ∈ S, cut.coeff ⬝ᵥ x ≤ cut.rhs := by rfl

/-- A linear cut is valid for `S` if and only if `S` is contained in `cut.halfspace`. -/
theorem LinearCut.validFor_iff_subset_halfspace {cut : LinearCut n} {S : Set (n → ℝ)} :
    cut.ValidFor S ↔ S ⊆ cut.halfspace := by rfl

/-- Validity of a linear cut is antimonotone with respect to set inclusion. -/
theorem LinearCut.ValidFor.mono {cut : LinearCut n} {S T : Set (n → ℝ)}
    (hT : cut.ValidFor T) (hST : S ⊆ T) : cut.ValidFor S := fun x hx ↦ hT x (hST hx)

/-- Any linear cut valid for `S` is valid for `convexHull ℝ S`. -/
theorem LinearCut.ValidFor.convexHull {cut : LinearCut n} {S : Set (n → ℝ)}
    (hS : cut.ValidFor S) : cut.ValidFor (convexHull ℝ S) :=
  convexHull_min hS cut.convex_halfspace

/-- A linear cut strictly separates a point `x : n → ℝ` when `cut.rhs < cut.coeff ⬝ᵥ x`. -/
def LinearCut.Separates (cut : LinearCut n) (x : n → ℝ) : Prop := cut.rhs < cut.coeff ⬝ᵥ x

lemma LinearCut.separates_def (cut : LinearCut n) (x : n → ℝ) :
    cut.Separates x = (cut.rhs < cut.coeff ⬝ᵥ x) := by rfl

@[simp, grind =] lemma LinearCut.separates_iff {cut : LinearCut n} {x : n → ℝ} :
    cut.Separates x ↔ cut.rhs < cut.coeff ⬝ᵥ x := by rfl

/-- A linear cut strictly separates `x` if and only if `x ∉ cut.halfspace`. -/
theorem LinearCut.separates_iff_notMem_halfspace {cut : LinearCut n} {x : n → ℝ} :
    cut.Separates x ↔ x ∉ cut.halfspace := by simp [not_le]

/-- The violation `cut.coeff ⬝ᵥ x - cut.rhs` of a linear cut at a point `x : n → ℝ`. -/
def LinearCut.violation (cut : LinearCut n) (x : n → ℝ) : ℝ := cut.coeff ⬝ᵥ x - cut.rhs

lemma LinearCut.violation_def (cut : LinearCut n) (x : n → ℝ) :
    cut.violation x = cut.coeff ⬝ᵥ x - cut.rhs := by rfl

@[simp, grind =] lemma LinearCut.violation_pos_iff {cut : LinearCut n} {x : n → ℝ} :
    0 < cut.violation x ↔ cut.Separates x := sub_pos

end LinearCutAPI

section MixedIntegerLPAPI

/-- A general mixed-integer linear program in inequality form:
minimize `obj ⬝ᵥ x` subject to `A *ᵥ x ≤ b`, extended-real box bounds `lower i ≤ x i ≤ upper i`,
and integrality `x i ∈ ℤ` for `i ∈ intVars`. -/
@[ext]
structure MixedIntegerLP (m n : Type*) where
  /-- Objective cost vector `c : n → ℝ`. -/
  obj : n → ℝ
  /-- Linear constraint matrix `A : Matrix m n ℝ`. -/
  A : Matrix m n ℝ
  /-- Linear constraint right-hand side `b : m → ℝ`. -/
  b : m → ℝ
  /-- Coordinatewise extended-real lower bounds (`⊥` represents `-∞`). -/
  lower : n → EReal
  /-- Coordinatewise extended-real upper bounds (`⊤` represents `+∞`). -/
  upper : n → EReal
  /-- Subset of coordinate indices required to take integer values. -/
  intVars : Set n

/-- Appending a linear cut `cut` to a mixed-integer linear program `P` as an additional linear
constraint row indexed by `Sum.inr () : m ⊕ Unit`. -/
def MixedIntegerLP.addCut {m n : Type*} (P : MixedIntegerLP m n) (cut : LinearCut n) :
    MixedIntegerLP (m ⊕ Unit) n where
  obj := P.obj
  A := Matrix.of (Sum.elim P.A fun _ ↦ cut.coeff)
  b := Sum.elim P.b fun _ ↦ cut.rhs
  lower := P.lower
  upper := P.upper
  intVars := P.intVars

lemma MixedIntegerLP.addCut_def {m n : Type*} (P : MixedIntegerLP m n) (cut : LinearCut n) :
    P.addCut cut =
      { obj := P.obj, A := Matrix.of (Sum.elim P.A fun _ ↦ cut.coeff),
        b := Sum.elim P.b fun _ ↦ cut.rhs, lower := P.lower, upper := P.upper,
        intVars := P.intVars } := by rfl

@[simp, grind =] lemma MixedIntegerLP.addCut_obj {m n : Type*} (P : MixedIntegerLP m n)
    (cut : LinearCut n) : (P.addCut cut).obj = P.obj := by rfl

@[simp, grind =] lemma MixedIntegerLP.addCut_lower {m n : Type*} (P : MixedIntegerLP m n)
    (cut : LinearCut n) : (P.addCut cut).lower = P.lower := by rfl

@[simp, grind =] lemma MixedIntegerLP.addCut_upper {m n : Type*} (P : MixedIntegerLP m n)
    (cut : LinearCut n) : (P.addCut cut).upper = P.upper := by rfl

@[simp, grind =] lemma MixedIntegerLP.addCut_intVars {m n : Type*} (P : MixedIntegerLP m n)
    (cut : LinearCut n) : (P.addCut cut).intVars = P.intVars := by rfl

variable {m n : Type*} [Fintype n]

/-- The LP relaxation feasible set `{x | A *ᵥ x ≤ b ∧ ∀ i, lower i ≤ x i ≤ upper i}` of a
mixed-integer linear program. -/
def MixedIntegerLP.lpFeasibleSet (P : MixedIntegerLP m n) : Set (n → ℝ) :=
  {x : n → ℝ | P.A.mulVec x ≤ P.b ∧ ∀ i, P.lower i ≤ (x i : EReal) ∧ (x i : EReal) ≤ P.upper i}

lemma MixedIntegerLP.lpFeasibleSet_def (P : MixedIntegerLP m n) :
    P.lpFeasibleSet =
      {x : n → ℝ |
        P.A.mulVec x ≤ P.b ∧ ∀ i, P.lower i ≤ (x i : EReal) ∧ (x i : EReal) ≤ P.upper i} := by rfl

@[simp, grind =] lemma MixedIntegerLP.mem_lpFeasibleSet_iff {P : MixedIntegerLP m n} {x : n → ℝ} :
    x ∈ P.lpFeasibleSet ↔
      P.A.mulVec x ≤ P.b ∧ ∀ i, P.lower i ≤ (x i : EReal) ∧ (x i : EReal) ≤ P.upper i := by rfl

private lemma ereal_le_convex_comb {ℓ : EReal} {x y a b : ℝ}
    (hx : ℓ ≤ (x : EReal)) (hy : ℓ ≤ (y : EReal)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ℓ ≤ ((a * x + b * y : ℝ) : EReal) := by
  cases ℓ with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.mp hx) (EReal.coe_ne_top x)
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx ha; have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : (a + b) * r = r := by rw [hab, one_mul]
    linarith

private lemma convex_comb_le_ereal {u : EReal} {x y a b : ℝ}
    (hx : (x : EReal) ≤ u) (hy : (y : EReal) ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a * x + b * y : ℝ) : EReal) ≤ u := by
  cases u with
  | top => exact le_top
  | bot => exact absurd (le_bot_iff.mp hx) (EReal.coe_ne_bot x)
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx ha; have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : (a + b) * r = r := by rw [hab, one_mul]
    linarith

/-- The LP relaxation feasible set `P.lpFeasibleSet` is convex. -/
theorem MixedIntegerLP.convex_lpFeasibleSet (P : MixedIntegerLP m n) :
    Convex ℝ P.lpFeasibleSet := by
  have heq : P.lpFeasibleSet = P.A.halfspacePolyhedron P.b ∩
      {x : n → ℝ | ∀ i, P.lower i ≤ (x i : EReal) ∧ (x i : EReal) ≤ P.upper i} := by ext x; simp
  rw [heq]; refine (P.A.convex_halfspacePolyhedron P.b).inter ?_
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨ereal_le_convex_comb (hx i).1 (hy i).1 ha hb hab,
    convex_comb_le_ereal (hx i).2 (hy i).2 ha hb hab⟩

/-- The mixed-integer feasible set `P.lpFeasibleSet ∩ mixedIntPoints P.intVars`. -/
def MixedIntegerLP.intFeasibleSet (P : MixedIntegerLP m n) : Set (n → ℝ) :=
  P.lpFeasibleSet ∩ mixedIntPoints P.intVars

lemma MixedIntegerLP.intFeasibleSet_def (P : MixedIntegerLP m n) :
    P.intFeasibleSet = P.lpFeasibleSet ∩ mixedIntPoints P.intVars := by rfl

@[simp, grind =] lemma MixedIntegerLP.mem_intFeasibleSet_iff {P : MixedIntegerLP m n} {x : n → ℝ} :
    x ∈ P.intFeasibleSet ↔ x ∈ P.lpFeasibleSet ∧ x ∈ mixedIntPoints P.intVars := by rfl

/-- Every mixed-integer feasible point is LP feasible. -/
theorem MixedIntegerLP.intFeasibleSet_subset_lpFeasibleSet (P : MixedIntegerLP m n) :
    P.intFeasibleSet ⊆ P.lpFeasibleSet := by exact Set.inter_subset_left

/-- A vector `x : n → ℝ` is LP optimal for `P` when it is LP feasible and minimizes `P.obj ⬝ᵥ y`
over `P.lpFeasibleSet`. -/
def MixedIntegerLP.IsLPOptimal (P : MixedIntegerLP m n) (x : n → ℝ) : Prop :=
  x ∈ P.lpFeasibleSet ∧ ∀ y ∈ P.lpFeasibleSet, P.obj ⬝ᵥ x ≤ P.obj ⬝ᵥ y

lemma MixedIntegerLP.isLPOptimal_def (P : MixedIntegerLP m n) (x : n → ℝ) :
    P.IsLPOptimal x =
      (x ∈ P.lpFeasibleSet ∧ ∀ y ∈ P.lpFeasibleSet, P.obj ⬝ᵥ x ≤ P.obj ⬝ᵥ y) := by rfl

@[simp, grind =] lemma MixedIntegerLP.isLPOptimal_iff {P : MixedIntegerLP m n} {x : n → ℝ} :
    P.IsLPOptimal x ↔ x ∈ P.lpFeasibleSet ∧ ∀ y ∈ P.lpFeasibleSet, P.obj ⬝ᵥ x ≤ P.obj ⬝ᵥ y := by
  rfl

/-- A vector `x : n → ℝ` is integer optimal for `P` when it is mixed-integer feasible and
minimizes `P.obj ⬝ᵥ y` over `P.intFeasibleSet`. -/
def MixedIntegerLP.IsIntOptimal (P : MixedIntegerLP m n) (x : n → ℝ) : Prop :=
  x ∈ P.intFeasibleSet ∧ ∀ y ∈ P.intFeasibleSet, P.obj ⬝ᵥ x ≤ P.obj ⬝ᵥ y

lemma MixedIntegerLP.isIntOptimal_def (P : MixedIntegerLP m n) (x : n → ℝ) :
    P.IsIntOptimal x =
      (x ∈ P.intFeasibleSet ∧ ∀ y ∈ P.intFeasibleSet, P.obj ⬝ᵥ x ≤ P.obj ⬝ᵥ y) := by rfl

@[simp, grind =] lemma MixedIntegerLP.isIntOptimal_iff {P : MixedIntegerLP m n} {x : n → ℝ} :
    P.IsIntOptimal x ↔
      x ∈ P.intFeasibleSet ∧ ∀ y ∈ P.intFeasibleSet, P.obj ⬝ᵥ x ≤ P.obj ⬝ᵥ y := by rfl

/-- An LP-optimal solution that satisfies the integrality requirements on `P.intVars` is integer
optimal for `P`. -/
theorem MixedIntegerLP.isIntOptimal_of_isLPOptimal_of_mem {P : MixedIntegerLP m n} {x : n → ℝ}
    (hopt : P.IsLPOptimal x) (hint : x ∈ mixedIntPoints P.intVars) : P.IsIntOptimal x :=
  ⟨⟨hopt.1, hint⟩, fun y hy ↦ hopt.2 y hy.1⟩

/-- Appending a linear cut intersects the LP relaxation feasible set with `cut.halfspace`. -/
theorem MixedIntegerLP.addCut_lpFeasibleSet (P : MixedIntegerLP m n) (cut : LinearCut n) :
    (P.addCut cut).lpFeasibleSet = P.lpFeasibleSet ∩ cut.halfspace := by
  ext x
  simp only [MixedIntegerLP.mem_lpFeasibleSet_iff, Set.mem_inter_iff,
    LinearCut.mem_halfspace_iff, Pi.le_def, Matrix.mulVec, MixedIntegerLP.addCut_def,
    Matrix.of_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨hA, hcut⟩, hb⟩ ↦ ⟨⟨hA, hb⟩, hcut ()⟩,
    fun ⟨⟨hA, hb⟩, hcut⟩ ↦ ⟨⟨hA, fun _ ↦ hcut⟩, hb⟩⟩

/-- Appending a linear cut intersects the mixed-integer feasible set with `cut.halfspace`. -/
theorem MixedIntegerLP.addCut_intFeasibleSet (P : MixedIntegerLP m n) (cut : LinearCut n) :
    (P.addCut cut).intFeasibleSet = P.intFeasibleSet ∩ cut.halfspace := by
  ext x; simp only [mem_intFeasibleSet_iff, P.addCut_lpFeasibleSet, P.addCut_intVars,
    Set.mem_inter_iff]; tauto

/-- Appending a linear cut valid for `P.intFeasibleSet` leaves the mixed-integer feasible set
unchanged. -/
theorem MixedIntegerLP.addCut_intFeasibleSet_of_validFor {P : MixedIntegerLP m n}
    {cut : LinearCut n} (hvalid : cut.ValidFor P.intFeasibleSet) :
    (P.addCut cut).intFeasibleSet = P.intFeasibleSet := by
  rw [P.addCut_intFeasibleSet, Set.inter_eq_self_of_subset_left hvalid]

/-- Appending a linear cut preserves `P.intFeasibleSet` if and only if the cut is valid for
`P.intFeasibleSet`. -/
theorem MixedIntegerLP.addCut_intFeasibleSet_eq_iff (P : MixedIntegerLP m n) (cut : LinearCut n) :
    (P.addCut cut).intFeasibleSet = P.intFeasibleSet ↔ cut.ValidFor P.intFeasibleSet := by
  rw [P.addCut_intFeasibleSet, LinearCut.validFor_iff_subset_halfspace, Set.inter_eq_left]

/-- Appending a linear cut preserves or raises the optimal LP objective value. -/
theorem MixedIntegerLP.addCut_lpOptimal_le {P : MixedIntegerLP m n} {cut : LinearCut n}
    {xLP xCut : n → ℝ} (hxLP : P.IsLPOptimal xLP) (hxCut : (P.addCut cut).IsLPOptimal xCut) :
    P.obj ⬝ᵥ xLP ≤ P.obj ⬝ᵥ xCut := by
  have h1 := hxCut.1; rw [P.addCut_lpFeasibleSet] at h1; exact hxLP.2 xCut h1.1

/-- A linear cut that strictly separates `xLP` excludes `xLP` from
`(P.addCut cut).lpFeasibleSet`. -/
theorem MixedIntegerLP.notMem_addCut_lpFeasibleSet_of_separates {P : MixedIntegerLP m n}
    {cut : LinearCut n} {xLP : n → ℝ} (hsep : cut.Separates xLP) :
    xLP ∉ (P.addCut cut).lpFeasibleSet := by
  rw [P.addCut_lpFeasibleSet]
  exact fun h ↦ (LinearCut.separates_iff_notMem_halfspace.mp hsep) h.2

end MixedIntegerLPAPI

/-! ### 2. Cut quality measures and weighted scoring rules -/

section CutMeasures

variable {n : Type*} [Fintype n]

private lemma norm_toLp_two_eq_sqrt_sum (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : n, (v i) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_two_sq (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : n, (v i) ^ 2 := by
  rw [norm_toLp_two_eq_sqrt_sum]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))

private lemma norm_toLp_two_pos_iff {v : n → ℝ} :
    0 < ‖WithLp.toLp 2 v‖ ↔ v ≠ 0 := by
  rw [norm_pos_iff]
  exact ⟨fun h hv ↦ h (by subst hv; rfl), fun hv h ↦ hv (congrArg WithLp.ofLp h)⟩

private lemma norm_toLp_two_smul (t : ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (t • v)‖ = |t| * ‖WithLp.toLp 2 v‖ := by
  change ‖t • WithLp.toLp 2 v‖ = |t| * ‖WithLp.toLp 2 v‖
  rw [norm_smul, Real.norm_eq_abs]

/-- The integer support ratio of a linear cut with respect to the integer-variable index set
`J : Set n`: the fraction of nonzero coordinates of `cut.coeff` lying in `J`. By Lean's division
convention `0 / 0 = 0`, a zero cut has integer support `0`. -/
noncomputable def integerSupport (J : Set n) (cut : LinearCut n) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i ↦ i ∈ J ∧ cut.coeff i ≠ 0).card : ℝ) /
    ((Finset.univ.filter fun i ↦ cut.coeff i ≠ 0).card : ℝ)

lemma integerSupport_def (J : Set n) (cut : LinearCut n) :
    integerSupport J cut = by
      classical
      exact ((Finset.univ.filter fun i ↦ i ∈ J ∧ cut.coeff i ≠ 0).card : ℝ) /
        ((Finset.univ.filter fun i ↦ cut.coeff i ≠ 0).card : ℝ) := by rfl

/-- `integerSupport J cut` is always nonnegative. -/
theorem integerSupport_nonneg (J : Set n) (cut : LinearCut n) :
    0 ≤ integerSupport J cut := by
  classical rw [integerSupport_def]; positivity

/-- `integerSupport J cut` is at most `1`. -/
theorem integerSupport_le_one (J : Set n) (cut : LinearCut n) :
    integerSupport J cut ≤ 1 := by
  classical
  rw [integerSupport_def]
  set sJ := Finset.univ.filter fun i : n ↦ i ∈ J ∧ cut.coeff i ≠ 0
  set sAll := Finset.univ.filter fun i : n ↦ cut.coeff i ≠ 0
  have hsub : sJ ⊆ sAll := fun i hi ↦ by
    simp only [sJ, sAll, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have hcard : (sJ.card : ℝ) ≤ (sAll.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) sAll.card) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hcard

/-- `integerSupport` does not depend on the right-hand side `cut.rhs`. -/
lemma integerSupport_rhs_indep (J : Set n) (a : n → ℝ) (r₁ r₂ : ℝ) :
    integerSupport J ⟨a, r₁⟩ = integerSupport J ⟨a, r₂⟩ := by rfl

/-- Scaling the normal vector of a linear cut by a nonzero scalar preserves `integerSupport`. -/
theorem integerSupport_smul (J : Set n) (cut : LinearCut n) {t : ℝ} (ht : t ≠ 0) (r : ℝ) :
    integerSupport J ⟨t • cut.coeff, r⟩ = integerSupport J cut := by
  classical
  rw [integerSupport_def, integerSupport_def]
  congr 3 <;> (ext i; simp [ht])

/-- The objective parallelism `|a ⬝ᵥ c| / (‖toLp 2 a‖ * ‖toLp 2 c‖)` measuring the absolute cosine
of the angle between a cut normal `a = cut.coeff` and an objective vector `c` in Euclidean `L²`
norm. -/
noncomputable def objectiveParallelism (cut : LinearCut n) (c : n → ℝ) : ℝ :=
  |cut.coeff ⬝ᵥ c| / (‖WithLp.toLp 2 cut.coeff‖ * ‖WithLp.toLp 2 c‖)

lemma objectiveParallelism_def (cut : LinearCut n) (c : n → ℝ) :
    objectiveParallelism cut c =
      |cut.coeff ⬝ᵥ c| / (‖WithLp.toLp 2 cut.coeff‖ * ‖WithLp.toLp 2 c‖) := by rfl

/-- Coordinate square-root formula for `objectiveParallelism`. -/
theorem objectiveParallelism_eq_sqrt_sum (cut : LinearCut n) (c : n → ℝ) :
    objectiveParallelism cut c =
      |cut.coeff ⬝ᵥ c| /
        (Real.sqrt (∑ i : n, (cut.coeff i) ^ 2) * Real.sqrt (∑ i : n, (c i) ^ 2)) := by
  rw [objectiveParallelism_def, norm_toLp_two_eq_sqrt_sum, norm_toLp_two_eq_sqrt_sum]

/-- `objectiveParallelism cut c` is always nonnegative. -/
theorem objectiveParallelism_nonneg (cut : LinearCut n) (c : n → ℝ) :
    0 ≤ objectiveParallelism cut c := by
  rw [objectiveParallelism_def]
  exact div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- By Cauchy–Schwarz, `objectiveParallelism cut c ≤ 1`. -/
theorem objectiveParallelism_le_one (cut : LinearCut n) (c : n → ℝ) :
    objectiveParallelism cut c ≤ 1 := by
  rw [objectiveParallelism_def]
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (WithLp.toLp 2 cut.coeff))
    (norm_nonneg (WithLp.toLp 2 c))) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    have hcs : (cut.coeff ⬝ᵥ c) ^ 2 ≤
        (‖WithLp.toLp 2 cut.coeff‖ * ‖WithLp.toLp 2 c‖) ^ 2 := by
      rw [mul_pow, norm_toLp_two_sq, norm_toLp_two_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ cut.coeff c
    have hsq : |cut.coeff ⬝ᵥ c| ^ 2 ≤
        (‖WithLp.toLp 2 cut.coeff‖ * ‖WithLp.toLp 2 c‖) ^ 2 := by
      simpa [sq_abs] using hcs
    nlinarith [abs_nonneg (cut.coeff ⬝ᵥ c), hpos]

/-- `objectiveParallelism` does not depend on the right-hand side `cut.rhs`. -/
lemma objectiveParallelism_rhs_indep (a : n → ℝ) (r₁ r₂ : ℝ) (c : n → ℝ) :
    objectiveParallelism ⟨a, r₁⟩ c = objectiveParallelism ⟨a, r₂⟩ c := by rfl

/-- Scaling the normal vector of a linear cut by a nonzero scalar preserves
`objectiveParallelism`. -/
theorem objectiveParallelism_smul (cut : LinearCut n) (c : n → ℝ) {t : ℝ} (ht : t ≠ 0) (r : ℝ) :
    objectiveParallelism ⟨t • cut.coeff, r⟩ c = objectiveParallelism cut c := by
  rw [objectiveParallelism_def, objectiveParallelism_def, smul_dotProduct, smul_eq_mul,
    abs_mul, norm_toLp_two_smul, mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr ht)]

/-- The Euclidean efficacy `(cut.coeff ⬝ᵥ x - cut.rhs) / ‖toLp 2 cut.coeff‖` of a linear cut at
`x`. -/
noncomputable def efficacy (cut : LinearCut n) (x : n → ℝ) : ℝ :=
  cut.violation x / ‖WithLp.toLp 2 cut.coeff‖

lemma efficacy_def (cut : LinearCut n) (x : n → ℝ) :
    efficacy cut x = cut.violation x / ‖WithLp.toLp 2 cut.coeff‖ := by rfl

/-- A nonzero linear cut that separates `x` has strictly positive efficacy at `x`. -/
theorem efficacy_pos_of_separates {cut : LinearCut n} {x : n → ℝ}
    (hsep : cut.Separates x) (hcoeff : cut.coeff ≠ 0) :
    0 < efficacy cut x := by
  rw [efficacy_def]
  exact div_pos (LinearCut.violation_pos_iff.mpr hsep) (norm_toLp_two_pos_iff.mpr hcoeff)

/-- Positive scaling of `(cut.coeff, cut.rhs)` leaves `efficacy` unchanged. -/
theorem efficacy_smul_pos (cut : LinearCut n) (x : n → ℝ) {t : ℝ} (ht : 0 < t) :
    efficacy ⟨t • cut.coeff, t * cut.rhs⟩ x = efficacy cut x := by
  rw [efficacy_def, efficacy_def, LinearCut.violation_def, LinearCut.violation_def,
    smul_dotProduct, smul_eq_mul, ← mul_sub, norm_toLp_two_smul, abs_of_pos ht,
    mul_div_mul_left _ _ ht.ne']

/-- The directed cutoff distance from an LP solution `xLP` toward an incumbent `xInc`:
the violation at `xLP` divided by the absolute directional derivative along the Euclidean unit
vector `(xInc - xLP) / ‖toLp 2 (xInc - xLP)‖`. -/
noncomputable def directedCutoffDistance (cut : LinearCut n) (xLP xInc : n → ℝ) : ℝ :=
  cut.violation xLP / |cut.coeff ⬝ᵥ ((‖WithLp.toLp 2 (xInc - xLP)‖)⁻¹ • (xInc - xLP))|

lemma directedCutoffDistance_def (cut : LinearCut n) (xLP xInc : n → ℝ) :
    directedCutoffDistance cut xLP xInc =
      cut.violation xLP /
        |cut.coeff ⬝ᵥ ((‖WithLp.toLp 2 (xInc - xLP)‖)⁻¹ • (xInc - xLP))| := by rfl

/-- Any cut separating `xLP` has nonnegative directed cutoff distance toward any incumbent
`xInc`. -/
theorem directedCutoffDistance_nonneg_of_separates {cut : LinearCut n} {xLP xInc : n → ℝ}
    (hsep : cut.Separates xLP) :
    0 ≤ directedCutoffDistance cut xLP xInc := by
  exact div_nonneg (LinearCut.violation_pos_iff.mpr hsep).le (abs_nonneg _)

/-- Positive scaling of `(cut.coeff, cut.rhs)` leaves `directedCutoffDistance` unchanged. -/
theorem directedCutoffDistance_smul_pos (cut : LinearCut n) (xLP xInc : n → ℝ) {t : ℝ}
    (ht : 0 < t) :
    directedCutoffDistance ⟨t • cut.coeff, t * cut.rhs⟩ xLP xInc =
      directedCutoffDistance cut xLP xInc := by
  rw [directedCutoffDistance_def, directedCutoffDistance_def, LinearCut.violation_def,
    LinearCut.violation_def, smul_dotProduct, smul_eq_mul, ← mul_sub, smul_dotProduct,
    smul_eq_mul, abs_mul, abs_of_pos ht, mul_div_mul_left _ _ ht.ne']

/-- If `cut` strictly separates `xLP` and `xInc ∈ cut.halfspace`, then `efficacy cut xLP ≤
directedCutoffDistance cut xLP xInc`. -/
theorem efficacy_le_directedCutoffDistance_of_mem_halfspace {cut : LinearCut n}
    {xLP xInc : n → ℝ} (hsep : cut.Separates xLP) (hinc : xInc ∈ cut.halfspace) :
    efficacy cut xLP ≤ directedCutoffDistance cut xLP xInc := by
  have hv : 0 < cut.violation xLP := LinearCut.violation_pos_iff.mpr hsep
  have hneg : cut.coeff ⬝ᵥ (xInc - xLP) < 0 := by
    rw [dotProduct_sub]
    have h1 : cut.coeff ⬝ᵥ xInc ≤ cut.rhs := hinc
    have h2 : cut.rhs < cut.coeff ⬝ᵥ xLP := hsep
    linarith
  have hnp : 0 < ‖WithLp.toLp 2 (xInc - xLP)‖ :=
    norm_toLp_two_pos_iff.mpr fun h ↦ by simp [h] at hneg
  let u : n → ℝ := (‖WithLp.toLp 2 (xInc - xLP)‖)⁻¹ • (xInc - xLP)
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    rw [show u = (‖WithLp.toLp 2 (xInc - xLP)‖)⁻¹ • (xInc - xLP) from rfl,
      norm_toLp_two_smul, abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ hnp.ne']
  have hu_ne : cut.coeff ⬝ᵥ u ≠ 0 := by
    dsimp [u]; rw [dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hnp.ne') hneg.ne
  have hcs : |cut.coeff ⬝ᵥ u| ≤ ‖WithLp.toLp 2 cut.coeff‖ := by
    have hsq : (cut.coeff ⬝ᵥ u) ^ 2 ≤ (‖WithLp.toLp 2 cut.coeff‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
      rw [mul_pow, norm_toLp_two_sq, norm_toLp_two_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ cut.coeff u
    rw [hu_norm, mul_one, ← sq_abs] at hsq
    nlinarith [abs_nonneg (cut.coeff ⬝ᵥ u), norm_nonneg (WithLp.toLp 2 cut.coeff)]
  rw [efficacy_def, directedCutoffDistance_def]
  exact div_le_div_of_nonneg_left hv.le (abs_pos.mpr hu_ne) hcs

/-- The two-measure convex-combination cut score
`lam * integerSupport J cut + (1 - lam) * objectiveParallelism cut c`. -/
noncomputable def simpleCutScore (J : Set n) (lam : ℝ) (cut : LinearCut n) (c : n → ℝ) : ℝ :=
  lam * integerSupport J cut + (1 - lam) * objectiveParallelism cut c

lemma simpleCutScore_def (J : Set n) (lam : ℝ) (cut : LinearCut n) (c : n → ℝ) :
    simpleCutScore J lam cut c =
      lam * integerSupport J cut + (1 - lam) * objectiveParallelism cut c := by rfl

/-- `simpleCutScore` does not depend on the right-hand side `cut.rhs`. -/
lemma simpleCutScore_rhs_indep (J : Set n) (lam : ℝ) (a : n → ℝ) (r₁ r₂ : ℝ) (c : n → ℝ) :
    simpleCutScore J lam ⟨a, r₁⟩ c = simpleCutScore J lam ⟨a, r₂⟩ c := by rfl

/-- Scaling the normal vector of a linear cut by a nonzero scalar preserves `simpleCutScore`. -/
theorem simpleCutScore_smul (J : Set n) (lam : ℝ) (cut : LinearCut n) (c : n → ℝ)
    {t : ℝ} (ht : t ≠ 0) (r : ℝ) :
    simpleCutScore J lam ⟨t • cut.coeff, r⟩ c = simpleCutScore J lam cut c := by
  rw [simpleCutScore_def, simpleCutScore_def, integerSupport_smul J cut ht r,
    objectiveParallelism_smul cut c ht r]

/-- For `lam ∈ [0, 1]`, `simpleCutScore J lam cut c` is nonnegative. -/
theorem simpleCutScore_nonneg (J : Set n) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (cut : LinearCut n) (c : n → ℝ) :
    0 ≤ simpleCutScore J lam cut c := by
  rw [simpleCutScore_def]
  exact add_nonneg (mul_nonneg hlam.1 (integerSupport_nonneg J cut))
    (mul_nonneg (sub_nonneg.mpr hlam.2) (objectiveParallelism_nonneg cut c))

/-- For `lam ∈ [0, 1]`, `simpleCutScore J lam cut c` is at most `1`. -/
theorem simpleCutScore_le_one (J : Set n) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (cut : LinearCut n) (c : n → ℝ) :
    simpleCutScore J lam cut c ≤ 1 := by
  rw [simpleCutScore_def]
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hs := integerSupport_le_one J cut
  have hp := objectiveParallelism_le_one cut c
  nlinarith [hlam.1, h1]

/-- Affine form of `simpleCutScore` in the weight parameter `lam`. -/
theorem simpleCutScore_affine_lam (J : Set n) (lam : ℝ) (cut : LinearCut n) (c : n → ℝ) :
    simpleCutScore J lam cut c =
      (integerSupport J cut - objectiveParallelism cut c) * lam + objectiveParallelism cut c := by
  rw [simpleCutScore_def]; ring

/-- The standard four-weight linear cut scoring rule combining efficacy, directed cutoff
distance, integer support, and objective parallelism. -/
noncomputable def scipCutScore (J : Set n) (w : Fin 4 → ℝ) (cut : LinearCut n)
    (c xLP xInc : n → ℝ) : ℝ :=
  w 0 * efficacy cut xLP + w 1 * directedCutoffDistance cut xLP xInc +
    w 2 * integerSupport J cut + w 3 * objectiveParallelism cut c

lemma scipCutScore_def (J : Set n) (w : Fin 4 → ℝ) (cut : LinearCut n) (c xLP xInc : n → ℝ) :
    scipCutScore J w cut c xLP xInc =
      w 0 * efficacy cut xLP + w 1 * directedCutoffDistance cut xLP xInc +
        w 2 * integerSupport J cut + w 3 * objectiveParallelism cut c := by rfl

/-- Positive scaling of `(cut.coeff, cut.rhs)` leaves `scipCutScore` unchanged. -/
theorem scipCutScore_smul_pos (J : Set n) (w : Fin 4 → ℝ) (cut : LinearCut n)
    (c xLP xInc : n → ℝ) {t : ℝ} (ht : 0 < t) :
    scipCutScore J w ⟨t • cut.coeff, t * cut.rhs⟩ c xLP xInc =
      scipCutScore J w cut c xLP xInc := by
  rw [scipCutScore_def, scipCutScore_def, efficacy_smul_pos cut xLP ht,
    directedCutoffDistance_smul_pos cut xLP xInc ht,
    integerSupport_smul J cut ht.ne' (t * cut.rhs),
    objectiveParallelism_smul cut c ht.ne' (t * cut.rhs)]

/-- Setting the four-measure weight vector to `![0, 0, lam, 1 - lam]` recovers `simpleCutScore`. -/
theorem scipCutScore_eq_simpleCutScore (J : Set n) (lam : ℝ) (cut : LinearCut n)
    (c xLP xInc : n → ℝ) :
    scipCutScore J ![0, 0, lam, 1 - lam] cut c xLP xInc = simpleCutScore J lam cut c := by
  simp [scipCutScore_def, simpleCutScore_def]

end CutMeasures

/-! ### 3. Concrete non-degenerate witness on `Fin 3 → ℝ` -/

section Witness

/-- Concrete non-degenerate benchmark on `Fin 3 → ℝ`: for the cut `3 x₀ + 4 x₂ ≤ 3` with
integer variables `J = {0, 1}`, objective `c = (1, 0, 0)`, box integer set `[0, 1] × [0, 1] × {0}`
contained in `mixedIntPoints J`, and fractional LP point `(1/2, 0, 1/2)`, we verify exact values
`integerSupport = 1 / 2`, `objectiveParallelism = 3 / 5`, validity on the integer points, and
strict separation of the LP point. -/
theorem witness_fin_three_cut_measures :
    let J : Set (Fin 3) := {0, 1}
    let cut : LinearCut (Fin 3) := ⟨![3, 0, 4], 3⟩
    let c : Fin 3 → ℝ := ![1, 0, 0]
    let xLP : Fin 3 → ℝ := ![(1 : ℝ) / 2, 0, (1 : ℝ) / 2]
    let S : Set (Fin 3 → ℝ) := {x | x ∈ mixedIntPoints J ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 2 = 0}
    integerSupport J cut = 1 / 2 ∧ objectiveParallelism cut c = 3 / 5 ∧
      cut.ValidFor S ∧ cut.Separates xLP := by
  intro J cut c xLP S
  have hIS : integerSupport J cut = 1 / 2 := by
    rw [integerSupport_def]
    have h1 : ∀ (d : DecidablePred fun i : Fin 3 ↦ i ∈ J ∧ cut.coeff i ≠ 0),
        (@Finset.filter (Fin 3) (fun i ↦ i ∈ J ∧ cut.coeff i ≠ 0) d Finset.univ).card =
          1 := fun d ↦ by
      rw [show (@Finset.filter (Fin 3) (fun i ↦ i ∈ J ∧ cut.coeff i ≠ 0) d Finset.univ) = {0}
        from by ext i; fin_cases i <;> simp [J, cut], Finset.card_singleton]
    have h2 : ∀ (d : DecidablePred fun i : Fin 3 ↦ cut.coeff i ≠ 0),
        (@Finset.filter (Fin 3) (fun i ↦ cut.coeff i ≠ 0) d Finset.univ).card = 2 := fun d ↦ by
      rw [show (@Finset.filter (Fin 3) (fun i ↦ cut.coeff i ≠ 0) d Finset.univ) = {0, 2}
        from by ext i; fin_cases i <;> simp [cut]]; decide
    rw [h1 _, h2 _]; norm_num
  have hOP : objectiveParallelism cut c = 3 / 5 := by
    rw [objectiveParallelism_eq_sqrt_sum]
    have hdot : cut.coeff ⬝ᵥ c = 3 := by simp [cut, c, dotProduct, Fin.sum_univ_three]
    have hna : Real.sqrt (∑ i : Fin 3, (cut.coeff i) ^ 2) = 5 := by
      have h25 : (∑ i : Fin 3, (cut.coeff i) ^ 2) = 5 ^ 2 := by
        simp [cut, Fin.sum_univ_three]; norm_num
      rw [h25, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    have hnc : Real.sqrt (∑ i : Fin 3, (c i) ^ 2) = 1 := by
      rw [show (∑ i : Fin 3, (c i) ^ 2) = 1 from by simp [c, Fin.sum_univ_three], Real.sqrt_one]
    rw [hdot, hna, hnc]; norm_num
  refine ⟨hIS, hOP, fun x hx ↦ ?_, ?_⟩
  · simp only [cut, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h0 := hx.2.2.1; have h2 := hx.2.2.2; linarith
  · rw [LinearCut.separates_iff]
    simp only [cut, xLP, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

end Witness

end Optimization
