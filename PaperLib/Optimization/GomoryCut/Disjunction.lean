module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Mixed-Integer Cutting Planes, Split Disjunctions, and Euclidean Cut Efficacy

Reusable optimization infrastructure for mixed-integer linear programming (MILP) relaxations,
classical versus optimality-preserving cutting planes, polyhedral and split disjunctions,
elementary fractional-coordinate splits, and Euclidean cut efficacy in `n → ℝ`:

1. **MILP feasible sets, LP relaxations, and optimal values** (
 ): `Optimization.lpRelaxSet`,
   `Optimization.milpFeasibleSet`, `Optimization.milpOptValue`, `Optimization.IsLPOptimal`,
   `Optimization.IsMILPOptimal`, `Optimization.cutHalfspace`, `Optimization.cutHyperplane`,
   `Optimization.IsClassicalCut`, and `Optimization.IsValuePreservingCut`, proving objective
   preservation for classical cuts and exhibiting a planar symmetry-breaking cut on
   `[0, 1]² ∩ {x₀ + x₁ ≥ 1}` that preserves the optimal value without being a classical cut.
2. **Polyhedral disjunctions, split disjunctions, and split cuts**
:
   `Optimization.IsPolyhedralDisjunction`, `Optimization.IsDisjunctiveCut`,
   `Optimization.IsSplitVector`, `Optimization.splitLeft`, `Optimization.splitRight`,
   `Optimization.splitOpenSet`, `Optimization.splitClosedSlab`, `Optimization.IsSplitCut`, and
   `Optimization.elemSplitVec`, proving lattice-freeness of `splitOpenSet` and of
   `interior (splitClosedSlab π π₀)` for `π ≠ 0`, split coverage of `P ∩ mixedIntPoints J`,
   inclusion of split cuts in disjunctive and classical cuts, and floor/ceiling elementary splits.
3. **Euclidean cut efficacy and exact hyperplane / half-space distance**
: `Optimization.cutEfficacy` and
   `Optimization.cutHyperplaneFoot`, proving strict positivity and positive-scaling invariance of
   `cutEfficacy` and identifying `|cutEfficacy α β x|` and `cutEfficacy α β x` with
   `Metric.infDist` in `EuclideanSpace ℝ n` to the cutting hyperplane and cutting half-space.

## Main declarations

- `Optimization.lpRelaxSet`, `Optimization.milpFeasibleSet`, `Optimization.milpOptValue`,
  `Optimization.IsLPOptimal`, `Optimization.IsMILPOptimal`, `Optimization.lp_obj_le_milp_obj`,
  `Optimization.milpOptValue_anti`, `Optimization.milpOptValue_lpRelaxSet_le_milpFeasibleSet`.
- `Optimization.cutHalfspace`, `Optimization.cutHyperplane`, `Optimization.IsClassicalCut`,
  `Optimization.IsValuePreservingCut`, `Optimization.IsValuePreservingCut.milpOptValue_eq`,
  `Optimization.IsClassicalCut.isValuePreservingCut`,
  `Optimization.exists_isValuePreservingCut_not_isClassicalCut_fin_two`.
- `Optimization.IsPolyhedralDisjunction`, `Optimization.IsDisjunctiveCut`,
  `Optimization.IsDisjunctiveCut.isClassicalCut`, `Optimization.IsSplitVector`,
  `Optimization.splitLeft`, `Optimization.splitRight`, `Optimization.splitOpenSet`,
  `Optimization.splitClosedSlab`, `Optimization.IsSplitCut`, `Optimization.elemSplitVec`,
  `Optimization.interior_splitClosedSlab_eq_splitOpenSet`,
  `Optimization.IsSplitCut.isClassicalCut`, `Optimization.IsSplitCut.isDisjunctiveCut`,
  `Optimization.splitRight_elemSplitVec_floor_eq_ceil`.
- `Optimization.cutEfficacy`, `Optimization.cutHyperplaneFoot`,
  `Optimization.abs_cutEfficacy_eq_infDist_hyperplane`,
  `Optimization.dist_toLp_le_abs_cutEfficacy_iff`,
  `Optimization.dist_toLp_eq_infDist_hyperplane_iff`,
  `Optimization.cutEfficacy_eq_infDist_hyperplane`,
  `Optimization.cutEfficacy_eq_infDist_halfspace`.

## References

* Mark Turner, Timo Berthold, Mathieu Besançon, Thorsten Koch, *Branching via Cutting Plane
  Selection: Improving Hybrid Branching*, arXiv:2306.06050 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Topology
open scoped Matrix

namespace Optimization

/-! ### 1. MILP feasible sets, LP relaxations, optimal values, and valid cuts -/

section MilpRelaxation

variable {m n : Type*} [Fintype n]

/-- Linear-programming relaxation region `{x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ j, l j ≤ x j ≤ u j}`,
combining `A.halfspacePolyhedron b` with `WithLp.toLp 2 ⁻¹' BoxProjection.extendedBox l u`. -/
def lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) : Set (n → ℝ) :=
  A.halfspacePolyhedron b ∩ WithLp.toLp 2 ⁻¹' BoxProjection.extendedBox l u

theorem lpRelaxSet_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) :
    lpRelaxSet A b l u =
      A.halfspacePolyhedron b ∩ WithLp.toLp 2 ⁻¹' BoxProjection.extendedBox l u := rfl

@[simp, grind =]
theorem mem_lpRelaxSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal} {x : n → ℝ} :
    x ∈ lpRelaxSet A b l u ↔
      A *ᵥ x ≤ b ∧ ∀ j, l j ≤ (x j : EReal) ∧ (x j : EReal) ≤ u j := by
  simp [lpRelaxSet_def]

/-- Convexity of the LP relaxation feasible region `lpRelaxSet A b l u`. -/
theorem convex_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) :
    Convex ℝ (lpRelaxSet A b l u) :=
  (A.convex_halfspacePolyhedron b).inter
    ((BoxProjection.convex_extendedBox l u).linear_preimage
      (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap)

/-- Closedness of the LP relaxation feasible region `lpRelaxSet A b l u` in `n → ℝ`. -/
theorem isClosed_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) :
    IsClosed (lpRelaxSet A b l u) :=
  (A.isClosed_halfspacePolyhedron b).inter
    ((BoxProjection.isClosed_extendedBox l u).preimage (PiLp.continuous_toLp 2 fun _ : n ↦ ℝ))

/-- Nonemptiness of `lpRelaxSet A b l u` implies `BoxProjection.IsExtendedBox l u`. -/
theorem isExtendedBox_of_lpRelaxSet_nonempty {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal}
    (hne : (lpRelaxSet A b l u).Nonempty) : BoxProjection.IsExtendedBox l u := by
  obtain ⟨x, hx⟩ := hne
  exact BoxProjection.nonempty_extendedBox_iff.mp ⟨WithLp.toLp 2 x, hx.2⟩

/-- Mixed-integer feasible region `lpRelaxSet A b l u ∩ mixedIntPoints J`. -/
def milpFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (J : Set n) : Set (n → ℝ) :=
  lpRelaxSet A b l u ∩ mixedIntPoints J

theorem milpFeasibleSet_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (J : Set n) :
    milpFeasibleSet A b l u J = lpRelaxSet A b l u ∩ mixedIntPoints J := rfl

@[simp, grind =]
theorem mem_milpFeasibleSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal} {J : Set n}
    {x : n → ℝ} :
    x ∈ milpFeasibleSet A b l u J ↔ x ∈ lpRelaxSet A b l u ∧ x ∈ mixedIntPoints J := Iff.rfl

/-- With no integer-constrained coordinates, `milpFeasibleSet` reduces to `lpRelaxSet`. -/
@[simp]
theorem milpFeasibleSet_empty (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) :
    milpFeasibleSet A b l u ∅ = lpRelaxSet A b l u := by
  rw [milpFeasibleSet_def, mixedIntPoints_empty, inter_univ]

/-- Requiring integrality on all coordinates gives `lpRelaxSet A b l u ∩ intPoints n`. -/
theorem milpFeasibleSet_univ (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) :
    milpFeasibleSet A b l u univ = lpRelaxSet A b l u ∩ intPoints n := by
  rw [milpFeasibleSet_def, mixedIntPoints_univ]

/-- Every MILP-feasible point belongs to the LP relaxation `lpRelaxSet A b l u`. -/
theorem milpFeasibleSet_subset_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal)
    (J : Set n) : milpFeasibleSet A b l u J ⊆ lpRelaxSet A b l u := inter_subset_left

/-- Enlarging the integer-constrained coordinate set `J` shrinks `milpFeasibleSet`. -/
theorem milpFeasibleSet_anti (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal)
    {J₁ J₂ : Set n} (hJ : J₁ ⊆ J₂) :
    milpFeasibleSet A b l u J₂ ⊆ milpFeasibleSet A b l u J₁ :=
  inter_subset_inter_right _ (mixedIntPoints_anti hJ)

/-- Extended-real optimal value `sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' S)` of minimizing
`x ↦ c ⬝ᵥ x` over `S : Set (n → ℝ)` (`⊤` when `S = ∅`, `⊥` when unbounded below). -/
noncomputable def milpOptValue (c : n → ℝ) (S : Set (n → ℝ)) : EReal :=
  sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' S)

theorem milpOptValue_def (c : n → ℝ) (S : Set (n → ℝ)) :
    milpOptValue c S = sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' S) := rfl

@[simp, grind =]
theorem milpOptValue_empty (c : n → ℝ) : milpOptValue c (∅ : Set (n → ℝ)) = ⊤ := by
  simp [milpOptValue_def]

/-- For every feasible point `x ∈ S`, `milpOptValue c S ≤ c ⬝ᵥ x`. -/
theorem milpOptValue_le_of_mem {c : n → ℝ} {S : Set (n → ℝ)} {x : n → ℝ} (hx : x ∈ S) :
    milpOptValue c S ≤ ((c ⬝ᵥ x : ℝ) : EReal) := sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `milpOptValue c S` in `EReal`. -/
theorem le_milpOptValue_iff {c : n → ℝ} {S : Set (n → ℝ)} {v : EReal} :
    v ≤ milpOptValue c S ↔ ∀ x ∈ S, v ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
  rw [milpOptValue_def, le_sInf_iff, forall_mem_image]

/-- Antitonicity of `milpOptValue c` with respect to set inclusion. -/
theorem milpOptValue_anti {c : n → ℝ} {S T : Set (n → ℝ)} (hST : S ⊆ T) :
    milpOptValue c T ≤ milpOptValue c S := sInf_le_sInf (image_mono hST)

/-- Dual-bound inequality: the LP relaxation optimal value never exceeds the MILP optimal value. -/
theorem milpOptValue_lpRelaxSet_le_milpFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) (J : Set n) (c : n → ℝ) :
    milpOptValue c (lpRelaxSet A b l u) ≤ milpOptValue c (milpFeasibleSet A b l u J) :=
  milpOptValue_anti (milpFeasibleSet_subset_lpRelaxSet A b l u J)

/-- Optimality of `xStar` for the LP relaxation `min {c ⬝ᵥ x | x ∈ lpRelaxSet A b l u}`. -/
def IsLPOptimal (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (c xStar : n → ℝ) : Prop :=
  xStar ∈ lpRelaxSet A b l u ∧ ∀ x ∈ lpRelaxSet A b l u, c ⬝ᵥ xStar ≤ c ⬝ᵥ x

theorem isLPOptimal_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (c xStar : n → ℝ) :
    IsLPOptimal A b l u c xStar =
      (xStar ∈ lpRelaxSet A b l u ∧ ∀ x ∈ lpRelaxSet A b l u, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) := rfl

@[simp, grind =]
theorem isLPOptimal_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal} {c xStar : n → ℝ} :
    IsLPOptimal A b l u c xStar ↔
      xStar ∈ lpRelaxSet A b l u ∧ ∀ x ∈ lpRelaxSet A b l u, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := Iff.rfl

/-- An LP-optimal solution attains `milpOptValue c (lpRelaxSet A b l u)`. -/
theorem IsLPOptimal.milpOptValue_eq {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal}
    {c xStar : n → ℝ} (hx : IsLPOptimal A b l u c xStar) :
    milpOptValue c (lpRelaxSet A b l u) = ((c ⬝ᵥ xStar : ℝ) : EReal) :=
  le_antisymm (milpOptValue_le_of_mem hx.1)
    (le_milpOptValue_iff.mpr fun x hmem ↦ EReal.coe_le_coe_iff.mpr (hx.2 x hmem))

/-- Optimality of `xStar` for `min {c ⬝ᵥ x | x ∈ milpFeasibleSet A b l u J}`. -/
def IsMILPOptimal (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (J : Set n)
    (c xStar : n → ℝ) : Prop :=
  xStar ∈ milpFeasibleSet A b l u J ∧ ∀ x ∈ milpFeasibleSet A b l u J, c ⬝ᵥ xStar ≤ c ⬝ᵥ x

theorem isMILPOptimal_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (J : Set n)
    (c xStar : n → ℝ) :
    IsMILPOptimal A b l u J c xStar =
      (xStar ∈ milpFeasibleSet A b l u J ∧
        ∀ x ∈ milpFeasibleSet A b l u J, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) := rfl

@[simp, grind =]
theorem isMILPOptimal_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal} {J : Set n}
    {c xStar : n → ℝ} :
    IsMILPOptimal A b l u J c xStar ↔
      xStar ∈ milpFeasibleSet A b l u J ∧
        ∀ x ∈ milpFeasibleSet A b l u J, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := Iff.rfl

/-- Any MILP-optimal solution attains `milpOptValue c (milpFeasibleSet A b l u J)`. -/
theorem IsMILPOptimal.milpOptValue_eq {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal}
    {J : Set n} {c xStar : n → ℝ} (hx : IsMILPOptimal A b l u J c xStar) :
    milpOptValue c (milpFeasibleSet A b l u J) = ((c ⬝ᵥ xStar : ℝ) : EReal) :=
  le_antisymm (milpOptValue_le_of_mem hx.1)
    (le_milpOptValue_iff.mpr fun x hmem ↦ EReal.coe_le_coe_iff.mpr (hx.2 x hmem))

/-- An LP-optimal solution lying in `mixedIntPoints J` is MILP-optimal. -/
theorem IsLPOptimal.isMILPOptimal_of_mem_mixedIntPoints {A : Matrix m n ℝ} {b : m → ℝ}
    {l u : n → EReal} {J : Set n} {c xStar : n → ℝ} (hx : IsLPOptimal A b l u c xStar)
    (hint : xStar ∈ mixedIntPoints J) : IsMILPOptimal A b l u J c xStar :=
  ⟨⟨hx.1, hint⟩, fun x hxM ↦ hx.2 x hxM.1⟩

/-- The objective value of an LP-optimal solution never exceeds that of a MILP-optimal solution. -/
theorem lp_obj_le_milp_obj {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal} {J : Set n}
    {c xLP xMILP : n → ℝ} (hLP : IsLPOptimal A b l u c xLP)
    (hMILP : IsMILPOptimal A b l u J c xMILP) : c ⬝ᵥ xLP ≤ c ⬝ᵥ xMILP :=
  hLP.2 xMILP hMILP.1.1

end MilpRelaxation

section CuttingPlanes

variable {n : Type*} [Fintype n]

/-- Closed cutting half-space `{x : n → ℝ | α ⬝ᵥ x ≤ β}`. -/
def cutHalfspace (α : n → ℝ) (β : ℝ) : Set (n → ℝ) := {x | α ⬝ᵥ x ≤ β}

theorem cutHalfspace_def (α : n → ℝ) (β : ℝ) : cutHalfspace α β = {x | α ⬝ᵥ x ≤ β} := rfl

@[simp, grind =]
theorem mem_cutHalfspace_iff {α : n → ℝ} {β : ℝ} {x : n → ℝ} :
    x ∈ cutHalfspace α β ↔ α ⬝ᵥ x ≤ β := Iff.rfl

/-- Every closed cutting half-space `cutHalfspace α β` is a convex polyhedron. -/
theorem isConvexPolyhedron_cutHalfspace (α : n → ℝ) (β : ℝ) :
    TauCeti.IsConvexPolyhedron (cutHalfspace α β) := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, α j • ContinuousLinearMap.proj j
  let g : (n → ℝ) →ᴬ[ℝ] ℝ := ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) β
  convert TauCeti.isConvexPolyhedron_setOf_le g using 1
  ext x; simp [cutHalfspace_def, g, ℓ, dotProduct]

/-- Convexity of `cutHalfspace α β`. -/
theorem convex_cutHalfspace (α : n → ℝ) (β : ℝ) : Convex ℝ (cutHalfspace α β) :=
  (isConvexPolyhedron_cutHalfspace α β).convex

/-- Closedness of `cutHalfspace α β` in `n → ℝ`. -/
theorem isClosed_cutHalfspace (α : n → ℝ) (β : ℝ) : IsClosed (cutHalfspace α β) :=
  (isConvexPolyhedron_cutHalfspace α β).isClosed

/-- Cutting hyperplane `{x : n → ℝ | α ⬝ᵥ x = β}`. -/
def cutHyperplane (α : n → ℝ) (β : ℝ) : Set (n → ℝ) := {x | α ⬝ᵥ x = β}

theorem cutHyperplane_def (α : n → ℝ) (β : ℝ) : cutHyperplane α β = {x | α ⬝ᵥ x = β} := rfl

@[simp, grind =]
theorem mem_cutHyperplane_iff {α : n → ℝ} {β : ℝ} {x : n → ℝ} :
    x ∈ cutHyperplane α β ↔ α ⬝ᵥ x = β := Iff.rfl

/-- Decomposition of `cutHyperplane α β` as the intersection of two opposite closed half-spaces. -/
theorem cutHyperplane_eq_inter_cutHalfspace (α : n → ℝ) (β : ℝ) :
    cutHyperplane α β = cutHalfspace α β ∩ cutHalfspace (-α) (-β) := by
  ext x
  simp only [mem_cutHyperplane_iff, mem_inter_iff, mem_cutHalfspace_iff, neg_dotProduct,
    neg_le_neg_iff]
  exact le_antisymm_iff

/-- Every cutting hyperplane `cutHyperplane α β` is a convex polyhedron. -/
theorem isConvexPolyhedron_cutHyperplane (α : n → ℝ) (β : ℝ) :
    TauCeti.IsConvexPolyhedron (cutHyperplane α β) := by
  rw [cutHyperplane_eq_inter_cutHalfspace]
  exact (isConvexPolyhedron_cutHalfspace α β).inter (isConvexPolyhedron_cutHalfspace (-α) (-β))

/-- Convexity of `cutHyperplane α β`. -/
theorem convex_cutHyperplane (α : n → ℝ) (β : ℝ) : Convex ℝ (cutHyperplane α β) :=
  (isConvexPolyhedron_cutHyperplane α β).convex

/-- Closedness of `cutHyperplane α β` in `n → ℝ`. -/
theorem isClosed_cutHyperplane (α : n → ℝ) (β : ℝ) : IsClosed (cutHyperplane α β) :=
  (isConvexPolyhedron_cutHyperplane α β).isClosed

/-- Classical cutting plane for `(P, J)`: valid on `P ∩ mixedIntPoints J` and strictly violated at
some point of `P`. -/
def IsClassicalCut (P : Set (n → ℝ)) (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  (∀ x ∈ P ∩ mixedIntPoints J, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ P, β < α ⬝ᵥ x

theorem isClassicalCut_def (P : Set (n → ℝ)) (J : Set n) (α : n → ℝ) (β : ℝ) :
    IsClassicalCut P J α β =
      ((∀ x ∈ P ∩ mixedIntPoints J, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ P, β < α ⬝ᵥ x) := rfl

@[simp, grind =]
theorem isClassicalCut_iff {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ} {β : ℝ} :
    IsClassicalCut P J α β ↔
      (∀ x ∈ P ∩ mixedIntPoints J, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ P, β < α ⬝ᵥ x := Iff.rfl

/-- Any point of `P` strictly separated by a classical cut cannot satisfy `mixedIntPoints J`. -/
theorem IsClassicalCut.notMem_mixedIntPoints_of_lt {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ}
    {β : ℝ} (h : IsClassicalCut P J α β) {x : n → ℝ} (hx : x ∈ P) (hlt : β < α ⬝ᵥ x) :
    x ∉ mixedIntPoints J :=
  fun hxJ ↦ not_lt_of_ge (h.1 x ⟨hx, hxJ⟩) hlt

/-- When `P ∩ mixedIntPoints J` is nonempty, every classical cut has `α ≠ 0`. -/
theorem IsClassicalCut.ne_zero_of_nonempty {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ} {β : ℝ}
    (h : IsClassicalCut P J α β) (hne : (P ∩ mixedIntPoints J).Nonempty) : α ≠ 0 := by
  rintro rfl
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x₁, _, hx₁⟩ := h.2
  exact not_lt_of_ge (by simpa using h.1 x₀ hx₀ : (0 : ℝ) ≤ β) (by simpa using hx₁ : β < 0)

/-- Intersecting `P` with a classical cut preserves `P ∩ mixedIntPoints J` identically. -/
theorem IsClassicalCut.inter_cutHalfspace_inter_mixedIntPoints_eq {P : Set (n → ℝ)} {J : Set n}
    {α : n → ℝ} {β : ℝ} (h : IsClassicalCut P J α β) :
    (P ∩ cutHalfspace α β) ∩ mixedIntPoints J = P ∩ mixedIntPoints J := by
  ext x; simp only [mem_inter_iff, mem_cutHalfspace_iff]
  exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, h.1 x hx⟩, hx.2⟩⟩

/-- Optimality-preserving cutting plane for `(P, J, c)`: adding `α ⬝ᵥ x ≤ β` does not increase
`milpOptValue c` on `mixedIntPoints J` while strictly cutting off some point of `P`. -/
def IsValuePreservingCut (P : Set (n → ℝ)) (J : Set n) (c α : n → ℝ) (β : ℝ) : Prop :=
  milpOptValue c ((P ∩ cutHalfspace α β) ∩ mixedIntPoints J) ≤
    milpOptValue c (P ∩ mixedIntPoints J) ∧ ∃ x ∈ P, β < α ⬝ᵥ x

theorem isValuePreservingCut_def (P : Set (n → ℝ)) (J : Set n) (c α : n → ℝ) (β : ℝ) :
    IsValuePreservingCut P J c α β =
      (milpOptValue c ((P ∩ cutHalfspace α β) ∩ mixedIntPoints J) ≤
        milpOptValue c (P ∩ mixedIntPoints J) ∧ ∃ x ∈ P, β < α ⬝ᵥ x) := rfl

@[simp, grind =]
theorem isValuePreservingCut_iff {P : Set (n → ℝ)} {J : Set n} {c α : n → ℝ} {β : ℝ} :
    IsValuePreservingCut P J c α β ↔
      milpOptValue c ((P ∩ cutHalfspace α β) ∩ mixedIntPoints J) ≤
        milpOptValue c (P ∩ mixedIntPoints J) ∧ ∃ x ∈ P, β < α ⬝ᵥ x := Iff.rfl

/-- Adding an optimality-preserving cut leaves the MILP optimal value unchanged. -/
theorem IsValuePreservingCut.milpOptValue_eq {P : Set (n → ℝ)} {J : Set n} {c α : n → ℝ} {β : ℝ}
    (h : IsValuePreservingCut P J c α β) :
    milpOptValue c ((P ∩ cutHalfspace α β) ∩ mixedIntPoints J) =
      milpOptValue c (P ∩ mixedIntPoints J) :=
  le_antisymm h.1 (milpOptValue_anti (inter_subset_inter_left _ inter_subset_left))

/-- Every classical cut is an optimality-preserving cut for every linear objective `c`. -/
theorem IsClassicalCut.isValuePreservingCut {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ} {β : ℝ}
    (h : IsClassicalCut P J α β) (c : n → ℝ) : IsValuePreservingCut P J c α β := by
  refine ⟨?_, h.2⟩; rw [h.inter_cutHalfspace_inter_mixedIntPoints_eq]

/-- Symmetry-breaking planar witness showing `IsValuePreservingCut` is strictly weaker than
`IsClassicalCut`: on `P = {x ∈ [0, 1]² | 1 ≤ x₀ + x₁}` with `c = (1, 1)`, `x₀ - x₁ ≤ 0` separates
`(3/4, 1/4) ∈ P` and cuts off `(1, 0) ∈ P ∩ ℤ²`, while preserving minimum `1` at `(0, 1)`. -/
theorem exists_isValuePreservingCut_not_isClassicalCut_fin_two :
    ∃ (P : Set (Fin 2 → ℝ)) (c α : Fin 2 → ℝ) (β : ℝ),
      Convex ℝ P ∧ IsClosed P ∧
      IsValuePreservingCut P univ c α β ∧ ¬ IsClassicalCut P univ α β := by
  let P : Set (Fin 2 → ℝ) :=
    cutHalfspace ![-1, 0] 0 ∩ cutHalfspace ![1, 0] 1 ∩
      cutHalfspace ![0, -1] 0 ∩ cutHalfspace ![0, 1] 1 ∩ cutHalfspace ![-1, -1] (-1)
  have hP_mem (x : Fin 2 → ℝ) :
      x ∈ P ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
    simp only [P, mem_inter_iff, mem_cutHalfspace_iff, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩⟩
  have hP_poly : TauCeti.IsConvexPolyhedron P :=
    ((((isConvexPolyhedron_cutHalfspace _ _).inter (isConvexPolyhedron_cutHalfspace _ _)).inter
      (isConvexPolyhedron_cutHalfspace _ _)).inter (isConvexPolyhedron_cutHalfspace _ _)).inter
      (isConvexPolyhedron_cutHalfspace _ _)
  let c : Fin 2 → ℝ := ![1, 1]
  let α : Fin 2 → ℝ := ![1, -1]
  refine ⟨P, c, α, 0, hP_poly.convex, hP_poly.isClosed, ?_, ?_⟩
  · refine ⟨?_, ![3 / 4, 1 / 4], (hP_mem _).mpr (by norm_num),
      by norm_num [α, dotProduct, Fin.sum_univ_two]⟩
    have hx2 : (![0, 1] : Fin 2 → ℝ) ∈ (P ∩ cutHalfspace α 0) ∩ mixedIntPoints univ := by
      refine ⟨⟨(hP_mem _).mpr (by norm_num), by simp [α, dotProduct, Fin.sum_univ_two]⟩, ?_⟩
      rw [mixedIntPoints_univ, mem_intPoints_iff]
      intro i; fin_cases i <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩]
    have hupper : milpOptValue c ((P ∩ cutHalfspace α 0) ∩ mixedIntPoints univ) ≤ (1 : EReal) :=
      (milpOptValue_le_of_mem hx2).trans_eq (by norm_num [c, dotProduct, Fin.sum_univ_two])
    refine hupper.trans (le_milpOptValue_iff.mpr fun x hx ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr
      (by simpa [c, dotProduct, Fin.sum_univ_two] using ((hP_mem x).mp hx.1).2.2.2.2)
  · intro hclass
    have hx1 : (![1, 0] : Fin 2 → ℝ) ∈ mixedIntPoints univ := by
      rw [mixedIntPoints_univ, mem_intPoints_iff]
      intro i; fin_cases i <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]
    have hle := hclass.1 ![1, 0] ⟨(hP_mem _).mpr (by norm_num), hx1⟩
    norm_num [α, dotProduct, Fin.sum_univ_two] at hle

end CuttingPlanes

/-! ### 2. Polyhedral disjunctions, split disjunctions, and split cuts -/

section PolyhedralDisjunctions

/-- Polyhedral disjunction for `(P, J)`: each disjunct `D t` is a convex polyhedron in `P` and
`⋃ t, D t` covers `P ∩ mixedIntPoints J`. -/
def IsPolyhedralDisjunction {n : Type*} (P : Set (n → ℝ)) (J : Set n) {k : ℕ}
    (D : Fin k → Set (n → ℝ)) : Prop :=
  (∀ t, D t ⊆ P ∧ TauCeti.IsConvexPolyhedron (D t)) ∧ P ∩ mixedIntPoints J ⊆ ⋃ t, D t

theorem isPolyhedralDisjunction_def {n : Type*} (P : Set (n → ℝ)) (J : Set n) {k : ℕ}
    (D : Fin k → Set (n → ℝ)) :
    IsPolyhedralDisjunction P J D =
      ((∀ t, D t ⊆ P ∧ TauCeti.IsConvexPolyhedron (D t)) ∧
        P ∩ mixedIntPoints J ⊆ ⋃ t, D t) := rfl

@[simp, grind =]
theorem isPolyhedralDisjunction_iff {n : Type*} {P : Set (n → ℝ)} {J : Set n} {k : ℕ}
    {D : Fin k → Set (n → ℝ)} :
    IsPolyhedralDisjunction P J D ↔
      (∀ t, D t ⊆ P ∧ TauCeti.IsConvexPolyhedron (D t)) ∧
        P ∩ mixedIntPoints J ⊆ ⋃ t, D t := Iff.rfl

/-- Disjunctive cut for `(P, J)`: valid on all disjuncts `D t` of a polyhedral disjunction `D` and
strictly violated at some point of `P \ (⋃ t, D t)`. -/
def IsDisjunctiveCut {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  ∃ (k : ℕ) (D : Fin k → Set (n → ℝ)),
    IsPolyhedralDisjunction P J D ∧
    (∀ t, ∀ x ∈ D t, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ P \ (⋃ t, D t), β < α ⬝ᵥ x

theorem isDisjunctiveCut_def {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J : Set n)
    (α : n → ℝ) (β : ℝ) :
    IsDisjunctiveCut P J α β =
      ∃ (k : ℕ) (D : Fin k → Set (n → ℝ)),
        IsPolyhedralDisjunction P J D ∧
        (∀ t, ∀ x ∈ D t, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ P \ (⋃ t, D t), β < α ⬝ᵥ x := rfl

@[simp, grind =]
theorem isDisjunctiveCut_iff {n : Type*} [Fintype n] {P : Set (n → ℝ)} {J : Set n}
    {α : n → ℝ} {β : ℝ} :
    IsDisjunctiveCut P J α β ↔
      ∃ (k : ℕ) (D : Fin k → Set (n → ℝ)),
        IsPolyhedralDisjunction P J D ∧
        (∀ t, ∀ x ∈ D t, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ P \ (⋃ t, D t), β < α ⬝ᵥ x := Iff.rfl

/-- Every disjunctive cut is a classical cutting plane. -/
theorem IsDisjunctiveCut.isClassicalCut {n : Type*} [Fintype n] {P : Set (n → ℝ)} {J : Set n}
    {α : n → ℝ} {β : ℝ} (h : IsDisjunctiveCut P J α β) : IsClassicalCut P J α β := by
  obtain ⟨k, D, hD, hval, x₀, hx₀, hlt⟩ := h
  refine ⟨fun x hx ↦ ?_, x₀, hx₀.1, hlt⟩
  obtain ⟨t, hxt⟩ := mem_iUnion.mp (hD.2 hx)
  exact hval t x hxt

end PolyhedralDisjunctions

section SplitCuts

/-- Split normal vector `π : n → ℤ` for `J : Set n`: `π i = 0` for all `i ∉ J`. -/
def IsSplitVector {n : Type*} (J : Set n) (π : n → ℤ) : Prop := ∀ i, i ∉ J → π i = 0

theorem isSplitVector_def {n : Type*} (J : Set n) (π : n → ℤ) :
    IsSplitVector J π = ∀ i, i ∉ J → π i = 0 := rfl

@[simp, grind =]
theorem isSplitVector_iff {n : Type*} {J : Set n} {π : n → ℤ} :
    IsSplitVector J π ↔ ∀ i, i ∉ J → π i = 0 := Iff.rfl

variable {n : Type*} [Fintype n]

/-- Left disjunct `P ∩ {x | π ⬝ᵥ x ≤ π₀}` of the split disjunction `(π, π₀)`. -/
def splitLeft (P : Set (n → ℝ)) (π : n → ℤ) (π₀ : ℤ) : Set (n → ℝ) :=
  P ∩ {x | (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ)}

theorem splitLeft_def (P : Set (n → ℝ)) (π : n → ℤ) (π₀ : ℤ) :
    splitLeft P π π₀ = P ∩ {x | (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ)} := rfl

@[simp, grind =]
theorem mem_splitLeft_iff {P : Set (n → ℝ)} {π : n → ℤ} {π₀ : ℤ} {x : n → ℝ} :
    x ∈ splitLeft P π π₀ ↔ x ∈ P ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ) := Iff.rfl

/-- Right disjunct `P ∩ {x | π₀ + 1 ≤ π ⬝ᵥ x}` of the split disjunction `(π, π₀)`. -/
def splitRight (P : Set (n → ℝ)) (π : n → ℤ) (π₀ : ℤ) : Set (n → ℝ) :=
  P ∩ {x | (π₀ + 1 : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x}

theorem splitRight_def (P : Set (n → ℝ)) (π : n → ℤ) (π₀ : ℤ) :
    splitRight P π π₀ = P ∩ {x | (π₀ + 1 : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x} := rfl

@[simp, grind =]
theorem mem_splitRight_iff {P : Set (n → ℝ)} {π : n → ℤ} {π₀ : ℤ} {x : n → ℝ} :
    x ∈ splitRight P π π₀ ↔ x ∈ P ∧ (π₀ + 1 : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x := Iff.rfl

/-- Open split slab `{x | π₀ < π ⬝ᵥ x ∧ π ⬝ᵥ x < π₀ + 1}`. -/
def splitOpenSet (π : n → ℤ) (π₀ : ℤ) : Set (n → ℝ) :=
  {x | (π₀ : ℝ) < (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x < (π₀ + 1 : ℝ)}

theorem splitOpenSet_def (π : n → ℤ) (π₀ : ℤ) :
    splitOpenSet π π₀ =
      {x | (π₀ : ℝ) < (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x < (π₀ + 1 : ℝ)} := rfl

@[simp, grind =]
theorem mem_splitOpenSet_iff {π : n → ℤ} {π₀ : ℤ} {x : n → ℝ} :
    x ∈ splitOpenSet π π₀ ↔
      (π₀ : ℝ) < (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x < (π₀ + 1 : ℝ) := Iff.rfl

/-- Closed split slab `{x | π₀ ≤ π ⬝ᵥ x ∧ π ⬝ᵥ x ≤ π₀ + 1}`. -/
def splitClosedSlab (π : n → ℤ) (π₀ : ℤ) : Set (n → ℝ) :=
  {x | (π₀ : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ + 1 : ℝ)}

theorem splitClosedSlab_def (π : n → ℤ) (π₀ : ℤ) :
    splitClosedSlab π π₀ =
      {x | (π₀ : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ + 1 : ℝ)} := rfl

@[simp, grind =]
theorem mem_splitClosedSlab_iff {π : n → ℤ} {π₀ : ℤ} {x : n → ℝ} :
    x ∈ splitClosedSlab π π₀ ↔
      (π₀ : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ + 1 : ℝ) := Iff.rfl

/-- Split cutting plane for `(P, J)`: valid on `splitLeft P π π₀` and `splitRight P π π₀` for some
split vector `π`, and strictly violated on `splitOpenSet π π₀ ∩ P`. -/
def IsSplitCut (P : Set (n → ℝ)) (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  ∃ (π : n → ℤ) (π₀ : ℤ),
    IsSplitVector J π ∧ (∀ x ∈ splitLeft P π π₀, α ⬝ᵥ x ≤ β) ∧
    (∀ x ∈ splitRight P π π₀, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ splitOpenSet π π₀ ∩ P, β < α ⬝ᵥ x

theorem isSplitCut_def (P : Set (n → ℝ)) (J : Set n) (α : n → ℝ) (β : ℝ) :
    IsSplitCut P J α β =
      ∃ (π : n → ℤ) (π₀ : ℤ),
        IsSplitVector J π ∧ (∀ x ∈ splitLeft P π π₀, α ⬝ᵥ x ≤ β) ∧
        (∀ x ∈ splitRight P π π₀, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ splitOpenSet π π₀ ∩ P, β < α ⬝ᵥ x := rfl

@[simp, grind =]
theorem isSplitCut_iff {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ} {β : ℝ} :
    IsSplitCut P J α β ↔
      ∃ (π : n → ℤ) (π₀ : ℤ),
        IsSplitVector J π ∧ (∀ x ∈ splitLeft P π π₀, α ⬝ᵥ x ≤ β) ∧
        (∀ x ∈ splitRight P π π₀, α ⬝ᵥ x ≤ β) ∧ ∃ x ∈ splitOpenSet π π₀ ∩ P, β < α ⬝ᵥ x := Iff.rfl

/-- For `IsSplitVector J π` and `x ∈ mixedIntPoints J`, `π ⬝ᵥ x` lies in the range of `Int.cast`. -/
theorem IsSplitVector.exists_int_dotProduct {J : Set n} {π : n → ℤ} (hπ : IsSplitVector J π)
    {x : n → ℝ} (hx : x ∈ mixedIntPoints J) :
    ∃ z : ℤ, (z : ℝ) = (fun i ↦ (π i : ℝ)) ⬝ᵥ x := by
  classical
  refine ⟨∑ i : n, π i * ⌊x i⌋, ?_⟩
  simp only [Int.cast_sum, Int.cast_mul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ J
  · obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hx i hi
    rw [← hz, Int.floor_intCast]
  · simp [hπ i hi]

/-- `splitOpenSet π π₀` is disjoint from `mixedIntPoints J` whenever `IsSplitVector J π`. -/
theorem IsSplitVector.disjoint_splitOpenSet_mixedIntPoints {J : Set n} {π : n → ℤ}
    (hπ : IsSplitVector J π) (π₀ : ℤ) : Disjoint (splitOpenSet π π₀) (mixedIntPoints J) := by
  rw [disjoint_left]
  intro x hxOpen hxInt
  obtain ⟨z, hz⟩ := hπ.exists_int_dotProduct hxInt
  rw [mem_splitOpenSet_iff, ← hz] at hxOpen
  have h1 : π₀ < z := Int.cast_lt.mp hxOpen.1
  have h2 : z < π₀ + 1 := Int.cast_lt.mp (by simpa [Int.cast_add] using hxOpen.2)
  omega

/-- Every closed split slab `splitClosedSlab π π₀` is a convex polyhedron. -/
theorem isConvexPolyhedron_splitClosedSlab (π : n → ℤ) (π₀ : ℤ) :
    TauCeti.IsConvexPolyhedron (splitClosedSlab π π₀) := by
  have heq : splitClosedSlab π π₀ =
      cutHalfspace (-(fun i ↦ (π i : ℝ))) (-(π₀ : ℝ)) ∩
        cutHalfspace (fun i ↦ (π i : ℝ)) (π₀ + 1 : ℝ) := by
    ext x; simp [mem_splitClosedSlab_iff, neg_dotProduct]
  rw [heq]
  exact (isConvexPolyhedron_cutHalfspace _ _).inter (isConvexPolyhedron_cutHalfspace _ _)

/-- Convexity of `splitClosedSlab π π₀`. -/
theorem convex_splitClosedSlab (π : n → ℤ) (π₀ : ℤ) : Convex ℝ (splitClosedSlab π π₀) :=
  (isConvexPolyhedron_splitClosedSlab π π₀).convex

/-- Closedness of `splitClosedSlab π π₀` in `n → ℝ`. -/
theorem isClosed_splitClosedSlab (π : n → ℤ) (π₀ : ℤ) : IsClosed (splitClosedSlab π π₀) :=
  (isConvexPolyhedron_splitClosedSlab π π₀).isClosed

/-- For `π ≠ 0`, `interior (splitClosedSlab π π₀)` equals `splitOpenSet π π₀`. -/
theorem interior_splitClosedSlab_eq_splitOpenSet {π : n → ℤ} (hπ : π ≠ 0) (π₀ : ℤ) :
    interior (splitClosedSlab π π₀) = splitOpenSet π π₀ := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ i : n, (π i : ℝ) • ContinuousLinearMap.proj i
  have hℓ (x : n → ℝ) : ℓ x = (fun i ↦ (π i : ℝ)) ⬝ᵥ x := by simp [ℓ, dotProduct, mul_comm]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hπ
    let d : n → ℝ := fun i ↦ (π i : ℝ)
    have hd_pos : 0 < (fun i ↦ (π i : ℝ)) ⬝ᵥ d :=
      lt_of_lt_of_le (mul_self_pos.mpr (Int.cast_ne_zero.mpr hj))
        (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (π i : ℝ)) (Finset.mem_univ j))
    have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ x + t • d) ⁻¹' splitClosedSlab π π₀ ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hpos_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
    have hneg_mem : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have h1 := (mem_splitClosedSlab_iff.mp (hball hneg_mem)).1
    have h2 := (mem_splitClosedSlab_iff.mp (hball hpos_mem)).2
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2
    have hmul_pos : 0 < (ε / 2) * ((fun i ↦ (π i : ℝ)) ⬝ᵥ d) := mul_pos (half_pos hε) hd_pos
    exact ⟨by linarith, by linarith⟩
  · refine interior_maximal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
    have heq : splitOpenSet π π₀ = ℓ ⁻¹' Ioo (π₀ : ℝ) (π₀ + 1 : ℝ) := by
      ext x; simp [mem_splitOpenSet_iff, hℓ]
    rw [heq]; exact isOpen_Ioo.preimage ℓ.continuous

/-- When `IsSplitVector J π` and `π ≠ 0`, `interior (splitClosedSlab π π₀)` is disjoint from
`mixedIntPoints J`. -/
theorem IsSplitVector.disjoint_interior_splitClosedSlab_mixedIntPoints {J : Set n} {π : n → ℤ}
    (hπ : IsSplitVector J π) (hπ_ne : π ≠ 0) (π₀ : ℤ) :
    Disjoint (interior (splitClosedSlab π π₀)) (mixedIntPoints J) := by
  rw [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]
  exact hπ.disjoint_splitOpenSet_mixedIntPoints π₀

/-- The union of `splitLeft P π π₀` and `splitRight P π π₀` equals `P \ splitOpenSet π π₀`. -/
theorem splitLeft_union_splitRight_eq_diff (P : Set (n → ℝ)) (π : n → ℤ) (π₀ : ℤ) :
    splitLeft P π π₀ ∪ splitRight P π π₀ = P \ splitOpenSet π π₀ := by
  ext x
  simp only [mem_union, mem_splitLeft_iff, mem_splitRight_iff, mem_sdiff, mem_splitOpenSet_iff]
  refine ⟨?_, fun ⟨hxP, hnot⟩ ↦ ?_⟩
  · rintro (⟨hxP, hle⟩ | ⟨hxP, hge⟩)
    · exact ⟨hxP, fun h ↦ not_lt_of_ge hle h.1⟩
    · exact ⟨hxP, fun h ↦ not_lt_of_ge hge h.2⟩
  · rcases le_or_gt ((fun i ↦ (π i : ℝ)) ⬝ᵥ x) (π₀ : ℝ) with hle | hgt
    · exact Or.inl ⟨hxP, hle⟩
    · exact Or.inr ⟨hxP, le_of_not_gt fun hlt ↦ hnot ⟨hgt, hlt⟩⟩

/-- Every mixed-integer point of `P` lies in `splitLeft P π π₀ ∪ splitRight P π π₀` whenever
`IsSplitVector J π`. -/
theorem IsSplitVector.inter_mixedIntPoints_subset_splitLeft_union_splitRight {J : Set n}
    {π : n → ℤ} (hπ : IsSplitVector J π) (P : Set (n → ℝ)) (π₀ : ℤ) :
    P ∩ mixedIntPoints J ⊆ splitLeft P π π₀ ∪ splitRight P π π₀ := by
  rw [splitLeft_union_splitRight_eq_diff]
  exact fun x hx ↦ ⟨hx.1, disjoint_right.mp (hπ.disjoint_splitOpenSet_mixedIntPoints π₀) hx.2⟩

private lemma iUnion_fin_two_pair {α : Type*} (s₀ s₁ : Set α) :
    (⋃ t : Fin 2, ![s₀, s₁] t) = s₀ ∪ s₁ := by ext x; simp [Fin.exists_fin_two]

/-- On a convex polyhedron `P`, `![splitLeft P π π₀, splitRight P π π₀]` is a polyhedral
disjunction for `(P, J)` whenever `IsSplitVector J π`. -/
theorem IsSplitVector.isPolyhedralDisjunction {P : Set (n → ℝ)} {J : Set n} {π : n → ℤ}
    (hP : TauCeti.IsConvexPolyhedron P) (hπ : IsSplitVector J π) (π₀ : ℤ) :
    IsPolyhedralDisjunction P J ![splitLeft P π π₀, splitRight P π π₀] := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · fin_cases t
    · exact ⟨inter_subset_left, hP.inter (isConvexPolyhedron_cutHalfspace _ _)⟩
    · refine ⟨inter_subset_left, ?_⟩
      have heq : splitRight P π π₀ =
          P ∩ cutHalfspace (-(fun i ↦ (π i : ℝ))) (-(π₀ + 1 : ℝ)) := by
        ext x; simp [mem_splitRight_iff, neg_dotProduct]
      rw [heq]; exact hP.inter (isConvexPolyhedron_cutHalfspace _ _)
  · rw [iUnion_fin_two_pair]
    exact hπ.inter_mixedIntPoints_subset_splitLeft_union_splitRight P π₀

/-- Every split cut is a classical cutting plane. -/
theorem IsSplitCut.isClassicalCut {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ} {β : ℝ}
    (h : IsSplitCut P J α β) : IsClassicalCut P J α β := by
  obtain ⟨π, π₀, hπ, hL, hR, x₀, hx₀, hlt⟩ := h
  refine ⟨fun x hx ↦ ?_, x₀, hx₀.2, hlt⟩
  exact (hπ.inter_mixedIntPoints_subset_splitLeft_union_splitRight P π₀ hx).elim (hL x) (hR x)

/-- On any convex polyhedron `P`, every split cut is a two-term disjunctive cut. -/
theorem IsSplitCut.isDisjunctiveCut {P : Set (n → ℝ)} {J : Set n} {α : n → ℝ} {β : ℝ}
    (hP : TauCeti.IsConvexPolyhedron P) (h : IsSplitCut P J α β) : IsDisjunctiveCut P J α β := by
  obtain ⟨π, π₀, hπ, hL, hR, x₀, hx₀, hlt⟩ := h
  refine ⟨2, ![splitLeft P π π₀, splitRight P π π₀], hπ.isPolyhedralDisjunction hP π₀,
    fun t ↦ ?_, x₀, ?_, hlt⟩
  · fin_cases t <;> [exact hL; exact hR]
  · rw [iUnion_fin_two_pair, splitLeft_union_splitRight_eq_diff]
    exact ⟨hx₀.2, fun hmem ↦ hmem.2 hx₀.1⟩

end SplitCuts

section ElementarySplits

/-- Elementary `j`-th coordinate split vector `Pi.single j 1 : n → ℤ`. -/
def elemSplitVec {n : Type*} [DecidableEq n] (j : n) : n → ℤ := Pi.single j 1

theorem elemSplitVec_def {n : Type*} [DecidableEq n] (j : n) :
    elemSplitVec j = Pi.single j 1 := rfl

@[simp, grind =]
theorem elemSplitVec_apply {n : Type*} [DecidableEq n] (j i : n) :
    elemSplitVec j i = if i = j then 1 else 0 := Pi.single_apply j (1 : ℤ) i

/-- If `j ∈ J`, `elemSplitVec j` is a split vector for `J`. -/
theorem isSplitVector_elemSplitVec {n : Type*} [DecidableEq n] {J : Set n} {j : n}
    (hj : j ∈ J) : IsSplitVector J (elemSplitVec j) := by
  intro i hi; simp [elemSplitVec_apply, show i ≠ j from fun h ↦ hi (h ▸ hj)]

/-- Every elementary coordinate split vector `elemSplitVec j` is nonzero. -/
theorem elemSplitVec_ne_zero {n : Type*} [DecidableEq n] (j : n) : elemSplitVec j ≠ 0 := by
  intro h; have hj := congrFun h j; simp [elemSplitVec_apply] at hj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Dot product with the real cast of `elemSplitVec j` extracts the `j`-th coordinate. -/
theorem cast_elemSplitVec_dotProduct (j : n) (x : n → ℝ) :
    (fun i ↦ (elemSplitVec j i : ℝ)) ⬝ᵥ x = x j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Left disjunct of the elementary split along coordinate `j` with threshold `π₀`. -/
theorem splitLeft_elemSplitVec (P : Set (n → ℝ)) (j : n) (π₀ : ℤ) :
    splitLeft P (elemSplitVec j) π₀ = P ∩ {x | x j ≤ (π₀ : ℝ)} := by
  ext x; simp only [mem_splitLeft_iff, cast_elemSplitVec_dotProduct, mem_inter_iff, mem_ofPred_eq]

/-- Right disjunct of the elementary split along coordinate `j` with threshold `π₀`. -/
theorem splitRight_elemSplitVec (P : Set (n → ℝ)) (j : n) (π₀ : ℤ) :
    splitRight P (elemSplitVec j) π₀ = P ∩ {x | (π₀ + 1 : ℝ) ≤ x j} := by
  ext x; simp only [mem_splitRight_iff, cast_elemSplitVec_dotProduct, mem_inter_iff, mem_ofPred_eq]

/-- For fractional `xLP j ∉ Set.range Int.cast`, `splitRight P (elemSplitVec j) ⌊xLP j⌋` equals
`P ∩ {x | ⌈xLP j⌉ ≤ x j}`. -/
theorem splitRight_elemSplitVec_floor_eq_ceil (P : Set (n → ℝ)) {j : n} {xLP : n → ℝ}
    (hx : xLP j ∉ range (Int.cast : ℤ → ℝ)) :
    splitRight P (elemSplitVec j) ⌊xLP j⌋ = P ∩ {x | (⌈xLP j⌉ : ℝ) ≤ x j} := by
  have hlt_floor : (⌊xLP j⌋ : ℝ) < xLP j :=
    lt_of_le_of_ne (Int.floor_le (xLP j)) fun h ↦ hx ⟨⌊xLP j⌋, h⟩
  have hceil_eq : ⌈xLP j⌉ = ⌊xLP j⌋ + 1 := by
    refine le_antisymm (Int.ceil_le.mpr (by simpa [Int.cast_add] using
      (Int.lt_floor_add_one (xLP j)).le)) ?_
    have hlt : ⌊xLP j⌋ < ⌈xLP j⌉ :=
      Int.cast_lt.mp (lt_of_lt_of_le hlt_floor (Int.le_ceil (xLP j)))
    omega
  rw [splitRight_elemSplitVec, hceil_eq, Int.cast_add, Int.cast_one]

/-- Any `xLP` with fractional `j`-th coordinate lies outside both elementary split disjuncts at
`π₀ = ⌊xLP j⌋`. -/
theorem notMem_splitLeft_and_notMem_splitRight_elemSplitVec_floor (P : Set (n → ℝ)) {j : n}
    {xLP : n → ℝ} (hx : xLP j ∉ range (Int.cast : ℤ → ℝ)) :
    xLP ∉ splitLeft P (elemSplitVec j) ⌊xLP j⌋ ∧
      xLP ∉ splitRight P (elemSplitVec j) ⌊xLP j⌋ := by
  rw [splitLeft_elemSplitVec, splitRight_elemSplitVec]
  exact ⟨fun hL ↦ hx ⟨⌊xLP j⌋, le_antisymm (Int.floor_le (xLP j)) hL.2⟩,
    fun hR ↦ not_lt_of_ge hR.2 (Int.lt_floor_add_one (xLP j))⟩

/-- Planar split-cut witness: on `P = {x ∈ ℝ² | 0 ≤ x₀, 0 ≤ x₁, 2 x₀ + 2 x₁ ≤ 3}`, `x₀ + x₁ ≤ 1`
is a split cut separating `(3/4, 3/4)`. -/
theorem exists_isSplitCut_fin_two :
    ∃ (P : Set (Fin 2 → ℝ)) (α : Fin 2 → ℝ) (β : ℝ),
      TauCeti.IsConvexPolyhedron P ∧ IsSplitCut P univ α β := by
  let P : Set (Fin 2 → ℝ) :=
    cutHalfspace ![-1, 0] 0 ∩ cutHalfspace ![0, -1] 0 ∩ cutHalfspace ![2, 2] 3
  have hP_poly : TauCeti.IsConvexPolyhedron P :=
    ((isConvexPolyhedron_cutHalfspace _ _).inter (isConvexPolyhedron_cutHalfspace _ _)).inter
      (isConvexPolyhedron_cutHalfspace _ _)
  have hP_mem (x : Fin 2 → ℝ) : x ∈ P ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 * x 0 + 2 * x 1 ≤ 3 := by
    simp only [P, mem_inter_iff, mem_cutHalfspace_iff, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
  refine ⟨P, ![1, 1], 1, hP_poly, ![1, 1], 1, fun _ h ↦ (h (mem_univ _)).elim,
    fun x hx ↦ by simpa [dotProduct, Fin.sum_univ_two] using hx.2, ?_,
    ![3 / 4, 3 / 4], ⟨by norm_num [splitOpenSet_def, dotProduct, Fin.sum_univ_two],
      (hP_mem _).mpr (by norm_num)⟩, by norm_num [dotProduct, Fin.sum_univ_two]⟩
  intro x hx
  have hxP := (hP_mem x).mp hx.1
  have hxR : (1 : ℝ) + 1 ≤ x 0 + x 1 := by simpa [dotProduct, Fin.sum_univ_two] using hx.2
  linarith [hxP.2.2, hxR]

end ElementarySplits

/-! ### 3. Euclidean cut efficacy and exact hyperplane / half-space distance -/

section CutEfficacy

/-- `WithLp.toLp 2 α` is nonzero in `EuclideanSpace ℝ n` if and only if `α ≠ 0`. -/
@[grind =]
theorem toLp_two_ne_zero_iff {n : Type*} {α : n → ℝ} : WithLp.toLp 2 α ≠ 0 ↔ α ≠ 0 :=
  not_congr (WithLp.toLp_eq_zero 2)

variable {n : Type*} [Fintype n]

/-- Euclidean efficacy `(α ⬝ᵥ x - β) / ‖WithLp.toLp 2 α‖` of `α ⬝ᵥ y ≤ β` at `x : n → ℝ`. -/
noncomputable def cutEfficacy (α : n → ℝ) (β : ℝ) (x : n → ℝ) : ℝ :=
  (α ⬝ᵥ x - β) / ‖WithLp.toLp 2 α‖

theorem cutEfficacy_def (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    cutEfficacy α β x = (α ⬝ᵥ x - β) / ‖WithLp.toLp 2 α‖ := rfl

@[simp, grind =]
theorem cutEfficacy_zero_left (β : ℝ) (x : n → ℝ) : cutEfficacy (0 : n → ℝ) β x = 0 := by
  simp [cutEfficacy_def]

/-- `cutEfficacy α β x` vanishes whenever `x` lies on `cutHyperplane α β`. -/
theorem cutEfficacy_eq_zero_of_mem_cutHyperplane {α : n → ℝ} {β : ℝ} {x : n → ℝ}
    (hx : x ∈ cutHyperplane α β) : cutEfficacy α β x = 0 := by
  rw [cutEfficacy_def, mem_cutHyperplane_iff.mp hx, sub_self, zero_div]

/-- Squared Euclidean norm identity `‖WithLp.toLp 2 α‖ ^ 2 = α ⬝ᵥ α` in `EuclideanSpace ℝ n`. -/
theorem norm_toLp_two_sq (α : n → ℝ) : ‖WithLp.toLp 2 α‖ ^ 2 = α ⬝ᵥ α := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

/-- For `α ≠ 0`, `0 < cutEfficacy α β x` holds if and only if `β < α ⬝ᵥ x`. -/
theorem cutEfficacy_pos_iff {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    0 < cutEfficacy α β x ↔ β < α ⬝ᵥ x := by
  have hnorm_pos : 0 < ‖WithLp.toLp 2 α‖ := norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr hα)
  rw [cutEfficacy_def, div_pos_iff_of_pos_right hnorm_pos, sub_pos]

/-- Positive scalar invariance: rescaling `(α, β)` by `t > 0` leaves `cutEfficacy` unchanged. -/
theorem cutEfficacy_smul (α : n → ℝ) (β : ℝ) (x : n → ℝ) {t : ℝ} (ht : 0 < t) :
    cutEfficacy (t • α) (t * β) x = cutEfficacy α β x := by
  have htoLp : WithLp.toLp 2 (t • α) = t • WithLp.toLp 2 α := rfl
  rw [cutEfficacy_def, cutEfficacy_def, smul_dotProduct, smul_eq_mul, ← mul_sub, htoLp,
    norm_smul, Real.norm_of_nonneg ht.le, mul_div_mul_left _ _ ht.ne']

/-- Orthogonal projection foot `WithLp.toLp 2 (x - ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α)` of `x` onto
`{y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β}`. -/
noncomputable def cutHyperplaneFoot (α : n → ℝ) (β : ℝ) (x : n → ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (x - ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α)

theorem cutHyperplaneFoot_def (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    cutHyperplaneFoot α β x = WithLp.toLp 2 (x - ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α) := rfl

/-- For `α ≠ 0`, `cutHyperplaneFoot α β x` lies on `{y | α ⬝ᵥ WithLp.ofLp y = β}`. -/
theorem cutHyperplaneFoot_mem {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    α ⬝ᵥ WithLp.ofLp (cutHyperplaneFoot α β x) = β := by
  have hnorm_ne : ‖WithLp.toLp 2 α‖ ≠ 0 := norm_ne_zero_iff.mpr (toLp_two_ne_zero_iff.mpr hα)
  have hdot_ne : α ⬝ᵥ α ≠ 0 := by rw [← norm_toLp_two_sq]; exact pow_ne_zero 2 hnorm_ne
  rw [cutHyperplaneFoot_def, WithLp.ofLp_toLp, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hdot_ne, sub_sub_cancel]

/-- Euclidean distance from `WithLp.toLp 2 x` to `cutHyperplaneFoot α β x` equals
`|cutEfficacy α β x|` whenever `α ≠ 0`. -/
theorem dist_toLp_cutHyperplaneFoot {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    dist (WithLp.toLp 2 x) (cutHyperplaneFoot α β x) = |cutEfficacy α β x| := by
  let a : EuclideanSpace ℝ n := WithLp.toLp 2 α
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr hα)
  have hdiff : WithLp.toLp 2 x - cutHyperplaneFoot α β x = ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • a := by
    ext i; simp [cutHyperplaneFoot_def, a, sub_sub_cancel]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← norm_toLp_two_sq α, abs_div,
    abs_pow, abs_of_pos ha_pos, sq, div_mul_eq_div_div, div_mul_cancel₀ _ ha_pos.ne',
    cutEfficacy_def, abs_div, abs_of_pos ha_pos]

private lemma abs_dotProduct_sub_le_norm_mul_dist (α x : n → ℝ) (y : EuclideanSpace ℝ n) :
    |α ⬝ᵥ x - α ⬝ᵥ WithLp.ofLp y| ≤ ‖WithLp.toLp 2 α‖ * dist (WithLp.toLp 2 x) y := by
  have hinner : inner ℝ (WithLp.toLp 2 α) (WithLp.toLp 2 x - y) =
      α ⬝ᵥ x - α ⬝ᵥ WithLp.ofLp y := by
    rw [← dotProduct_sub]
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hinner, dist_eq_norm]; exact abs_real_inner_le_norm _ _

/-- Exact hyperplane distance formula: for `α ≠ 0`, `|cutEfficacy α β x|` equals `Metric.infDist`
from `WithLp.toLp 2 x` to `{y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β}`. -/
theorem abs_cutEfficacy_eq_infDist_hyperplane {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    |cutEfficacy α β x| =
      Metric.infDist (WithLp.toLp 2 x) {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β} := by
  let H : Set (EuclideanSpace ℝ n) := {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β}
  have hy₀ : cutHyperplaneFoot α β x ∈ H := cutHyperplaneFoot_mem hα β x
  have ha_pos : 0 < ‖WithLp.toLp 2 α‖ := norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr hα)
  apply le_antisymm
  · rw [Metric.le_infDist ⟨cutHyperplaneFoot α β x, hy₀⟩]
    intro y hy
    have hEq : α ⬝ᵥ WithLp.ofLp y = β := hy
    have hcs : |α ⬝ᵥ x - β| ≤ ‖WithLp.toLp 2 α‖ * dist (WithLp.toLp 2 x) y := by
      rw [← hEq]; exact abs_dotProduct_sub_le_norm_mul_dist α x y
    rw [cutEfficacy_def, abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
    simpa [mul_comm] using hcs
  · exact (Metric.infDist_le_dist_of_mem hy₀).trans_eq (dist_toLp_cutHyperplaneFoot hα β x)

/-- Orthogonal-projection uniqueness: for `α ≠ 0` and `y` on `{z | α ⬝ᵥ WithLp.ofLp z = β}`,
`dist (WithLp.toLp 2 x) y ≤ |cutEfficacy α β x|` holds iff `y = cutHyperplaneFoot α β x`. -/
theorem dist_toLp_le_abs_cutEfficacy_iff {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ}
    {y : EuclideanSpace ℝ n} (hy : α ⬝ᵥ WithLp.ofLp y = β) :
    dist (WithLp.toLp 2 x) y ≤ |cutEfficacy α β x| ↔ y = cutHyperplaneFoot α β x := by
  let p := cutHyperplaneFoot α β x
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ (dist_toLp_cutHyperplaneFoot hα β x).le⟩
  have horth : inner ℝ (WithLp.toLp 2 x - p) (p - y) = 0 := by
    have hxp : WithLp.toLp 2 x - p = ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • WithLp.toLp 2 α := by
      ext i; simp [cutHyperplaneFoot_def, p, sub_sub_cancel]
    have hpy : inner ℝ (WithLp.toLp 2 α) (p - y) = α ⬝ᵥ WithLp.ofLp p - α ⬝ᵥ WithLp.ofLp y := by
      rw [← dotProduct_sub]; simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hxp, real_inner_smul_left, hpy, cutHyperplaneFoot_mem hα β x, hy, sub_self, mul_zero]
  have hpyth : dist (WithLp.toLp 2 x) y ^ 2 = |cutEfficacy α β x| ^ 2 + dist p y ^ 2 := by
    rw [dist_eq_norm, show WithLp.toLp 2 x - y = (WithLp.toLp 2 x - p) + (p - y) from
      (sub_add_sub_cancel _ _ _).symm, ← dist_toLp_cutHyperplaneFoot hα β x, dist_eq_norm,
      dist_eq_norm, norm_add_sq_real, horth, mul_zero, add_zero]
  have hsq_le := pow_le_pow_left₀ dist_nonneg hle 2
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (dist p y)]))).symm

/-- `cutHyperplaneFoot α β x` is the unique point on `{z | α ⬝ᵥ WithLp.ofLp z = β}` attaining
`Metric.infDist` from `WithLp.toLp 2 x` whenever `α ≠ 0`. -/
theorem dist_toLp_eq_infDist_hyperplane_iff {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ}
    {y : EuclideanSpace ℝ n} (hy : α ⬝ᵥ WithLp.ofLp y = β) :
    dist (WithLp.toLp 2 x) y =
      Metric.infDist (WithLp.toLp 2 x) {z : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp z = β} ↔
      y = cutHyperplaneFoot α β x := by
  rw [← abs_cutEfficacy_eq_infDist_hyperplane hα β x]
  exact ⟨fun h ↦ (dist_toLp_le_abs_cutEfficacy_iff hα hy).mp h.le,
    fun h ↦ h ▸ dist_toLp_cutHyperplaneFoot hα β x⟩

/-- When `β ≤ α ⬝ᵥ x` and `α ≠ 0`, `cutEfficacy α β x` equals `Metric.infDist` from
`WithLp.toLp 2 x` to `{y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β}`. -/
theorem cutEfficacy_eq_infDist_hyperplane {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ}
    (hsep : β ≤ α ⬝ᵥ x) : cutEfficacy α β x =
      Metric.infDist (WithLp.toLp 2 x) {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β} := by
  rw [← abs_of_nonneg (show 0 ≤ cutEfficacy α β x from
    div_nonneg (sub_nonneg.mpr hsep) (norm_nonneg _)), abs_cutEfficacy_eq_infDist_hyperplane hα β x]

/-- When `β ≤ α ⬝ᵥ x` and `α ≠ 0`, `cutEfficacy α β x` equals `Metric.infDist` from
`WithLp.toLp 2 x` to `{y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y ≤ β}`. -/
theorem cutEfficacy_eq_infDist_halfspace {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x : n → ℝ}
    (hsep : β ≤ α ⬝ᵥ x) : cutEfficacy α β x =
      Metric.infDist (WithLp.toLp 2 x) {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y ≤ β} := by
  let Hle : Set (EuclideanSpace ℝ n) := {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y ≤ β}
  have hy₀ : cutHyperplaneFoot α β x ∈ Hle := (cutHyperplaneFoot_mem hα β x).le
  have ha_pos : 0 < ‖WithLp.toLp 2 α‖ := norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr hα)
  apply le_antisymm
  · rw [Metric.le_infDist ⟨cutHyperplaneFoot α β x, hy₀⟩]; intro y hy
    have hcs : α ⬝ᵥ x - β ≤ ‖WithLp.toLp 2 α‖ * dist (WithLp.toLp 2 x) y :=
      (sub_le_sub_left (hy : α ⬝ᵥ WithLp.ofLp y ≤ β) _).trans
        ((le_abs_self _).trans (abs_dotProduct_sub_le_norm_mul_dist α x y))
    rw [cutEfficacy_def, div_le_iff₀ ha_pos]; simpa [mul_comm] using hcs
  · exact (Metric.infDist_le_dist_of_mem hy₀).trans_eq ((dist_toLp_cutHyperplaneFoot hα β x).trans
      (abs_of_nonneg (div_nonneg (sub_nonneg.mpr hsep) (norm_nonneg _))))

/-- Concrete 2D Euclidean cut-efficacy witness (`α = (3, 4)`, `β = 5`, `x = (3, 4)`). -/
theorem cutEfficacy_fin_two_three_four_witness :
    cutEfficacy (![3, 4] : Fin 2 → ℝ) 5 ![3, 4] = 4 ∧ Metric.infDist
      (WithLp.toLp 2 (![3, 4] : Fin 2 → ℝ))
      {y : EuclideanSpace ℝ (Fin 2) | (![3, 4] : Fin 2 → ℝ) ⬝ᵥ WithLp.ofLp y ≤ 5} = 4 := by
  let α : Fin 2 → ℝ := ![3, 4]
  have hα_ne : α ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [α] at h0
  have hnorm : ‖WithLp.toLp 2 α‖ = 5 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [norm_toLp_two_sq]; norm_num [α, dotProduct, Fin.sum_univ_two])
  have heff : cutEfficacy α 5 α = 4 := by
    rw [cutEfficacy_def, hnorm]; norm_num [α, dotProduct, Fin.sum_univ_two]
  exact ⟨heff, (cutEfficacy_eq_infDist_halfspace hα_ne
    (by norm_num [α, dotProduct, Fin.sum_univ_two])).symm.trans heff⟩

end CutEfficacy
end Optimization
