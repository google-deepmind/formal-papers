module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.BezierProj

/-!
# Truncated Hierarchical B-Splines: Dyadic Hierarchy, Supports, and Truncation

Foundational definitions and structural properties of multi-level Giannelli–Jüttler–Speleers
(2012) truncated hierarchical B-splines (THB-splines) over tensor-product dyadically refined
simple open B-spline hierarchies on `EuclideanSpace ℝ (Fin n)`:

1. **Dyadic knot hierarchy**: `dyadicLastIdx`, `dyadicKnot`, and `isSimpleOpenKnot_dyadicKnot`.
2. **Box and B-spline supports**: `closedBox`, `openSupport`, `closedSupport`,
   `closure_openSupport_eq_closedSupport`, and containment in `closedBox` / `openBox`.
3. **GJS selection and truncation operator**: `IsTHBSelected`, `THBIndex`, `truncStep`,
   `truncCoeff`, `truncBasis`, `truncBasis_at_top`, `truncBasis_nonneg`, `truncBasis_le_basis`,
   `truncBasis_eq_zero_of_notMem_closedSupport`, and `truncBasis_eq_tensorBasisOn_of_notMem`.

## Main declarations

* `BSpline.dyadicLastIdx`, `BSpline.dyadicKnot`, `BSpline.isSimpleOpenKnot_dyadicKnot`
* `BSpline.closedBox`, `BSpline.openSupport`, `BSpline.closedSupport`,
  `BSpline.closure_openSupport_eq_closedSupport`, `BSpline.closedSupport_subset_closedBox`
* `BSpline.IsTHBSelected`, `BSpline.THBIndex`, `BSpline.truncStep`, `BSpline.truncCoeff`,
  `BSpline.truncBasis`, `BSpline.truncBasis_at_top`, `BSpline.truncBasis_nonneg`,
  `BSpline.truncBasis_le_basis`, `BSpline.truncBasis_eq_zero_of_notMem_closedSupport`,
  `BSpline.truncBasis_eq_tensorBasisOn_of_notMem`

## References

* S. C. Divi, C. V. Verhoosel, F. Auricchio, A. Reali, E. H. van Brummelen, *Topology-preserving
  Scan-based Immersed Isogeometric Analysis*, arXiv:2106.12347 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset
open MeasureTheory

namespace BSpline

section THBBasic

attribute [local instance 10] Classical.propDecidable

variable {n : ℕ}

/-! ### 1. Dyadic Knot Hierarchy -/

/-- Last knot index `m_ℓ` at level `ℓ` obtained by `ℓ` successive dyadic midpoint bisections
  starting from `(p, m₀)`. -/
def dyadicLastIdx (p m₀ : Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => m₀
  | ℓ + 1 => fun i ↦ dyadicLastIdx p m₀ ℓ i + (dyadicLastIdx p m₀ ℓ i - 2 * p i - 1)

/-- Level-`0` last knot index equals `m₀`. -/
@[simp, grind =]
theorem dyadicLastIdx_zero (p m₀ : Fin n → ℕ) : dyadicLastIdx p m₀ 0 = m₀ := rfl

/-- Successor formula for `dyadicLastIdx` under one midpoint bisection. -/
theorem dyadicLastIdx_succ (p m₀ : Fin n → ℕ) (ℓ : ℕ) :
    dyadicLastIdx p m₀ (ℓ + 1) =
      fun i ↦ dyadicLastIdx p m₀ ℓ i + (dyadicLastIdx p m₀ ℓ i - 2 * p i - 1) := rfl

/-- Coordinatewise successor formula for `dyadicLastIdx`. -/
@[simp, grind =]
theorem dyadicLastIdx_succ_apply (p m₀ : Fin n → ℕ) (ℓ : ℕ) (i : Fin n) :
    dyadicLastIdx p m₀ (ℓ + 1) i =
      dyadicLastIdx p m₀ ℓ i + (dyadicLastIdx p m₀ ℓ i - 2 * p i - 1) := rfl

/-- Coordinatewise successor formula for `dyadicLastIdx` in terms of `numSpans`. -/
theorem dyadicLastIdx_succ_eq_add_numSpans (p m₀ : Fin n → ℕ) (ℓ : ℕ) (i : Fin n) :
    dyadicLastIdx p m₀ (ℓ + 1) i =
      dyadicLastIdx p m₀ ℓ i + numSpans (p i) (dyadicLastIdx p m₀ ℓ i) := by
  rw [dyadicLastIdx_succ_apply, numSpans_def]

/-- Dyadic knot hierarchy `k_ℓ` at level `ℓ` obtained by iterating `bisectKnot` `ℓ` times from
  initial simple open knot vectors `k₀` of degree `p` and last index `m₀`. -/
noncomputable def dyadicKnot (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) :
    ℕ → Fin n → ℕ → ℝ
  | 0 => k₀
  | ℓ + 1 => fun i ↦ bisectKnot (dyadicKnot k₀ p m₀ ℓ i) (p i) (dyadicLastIdx p m₀ ℓ i)

/-- Level-`0` dyadic knot sequence equals `k₀`. -/
@[simp, grind =]
theorem dyadicKnot_zero (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) :
    dyadicKnot k₀ p m₀ 0 = k₀ := rfl

/-- Successor formula for `dyadicKnot` under one midpoint bisection. -/
theorem dyadicKnot_succ (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (ℓ : ℕ) :
    dyadicKnot k₀ p m₀ (ℓ + 1) =
      fun i ↦ bisectKnot (dyadicKnot k₀ p m₀ ℓ i) (p i) (dyadicLastIdx p m₀ ℓ i) := rfl

/-- Coordinatewise successor formula for `dyadicKnot`. -/
@[simp, grind =]
theorem dyadicKnot_succ_apply (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (ℓ : ℕ) (i : Fin n) :
    dyadicKnot k₀ p m₀ (ℓ + 1) i =
      bisectKnot (dyadicKnot k₀ p m₀ ℓ i) (p i) (dyadicLastIdx p m₀ ℓ i) := rfl

/-- Every level `ℓ` of the dyadic knot hierarchy `dyadicKnot` preserves `IsSimpleOpenKnot`. -/
theorem isSimpleOpenKnot_dyadicKnot {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i)) (ℓ : ℕ) (i : Fin n) :
    IsSimpleOpenKnot (dyadicKnot k₀ p m₀ ℓ i) (p i) (dyadicLastIdx p m₀ ℓ i) (a i) (b i) := by
  induction ℓ with
  | zero => exact hk₀ i
  | succ ℓ ih =>
    rw [dyadicKnot_succ_apply, dyadicLastIdx_succ_apply]
    exact isSimpleOpenKnot_bisectKnot ih

/-! ### 2. Boxes and B-Spline Supports -/

/-- Axis-aligned closed hyperrectangle `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin n)`. -/
def closedBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Unfolding identity for `closedBox`. -/
theorem closedBox_def (a b : Fin n → ℝ) :
    closedBox a b = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Membership characterization for `closedBox`. -/
@[simp, grind =]
theorem mem_closedBox {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

/-- Inclusion `openBox a b ⊆ halfOpenBox a b`. -/
theorem openBox_subset_halfOpenBox (a b : Fin n → ℝ) : openBox a b ⊆ halfOpenBox a b :=
  fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2⟩

/-- Inclusion `halfOpenBox a b ⊆ closedBox a b`. -/
theorem halfOpenBox_subset_closedBox (a b : Fin n → ℝ) : halfOpenBox a b ⊆ closedBox a b :=
  fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩

/-- Inclusion `openBox a b ⊆ closedBox a b`. -/
theorem openBox_subset_closedBox (a b : Fin n → ℝ) : openBox a b ⊆ closedBox a b :=
  (openBox_subset_halfOpenBox a b).trans (halfOpenBox_subset_closedBox a b)

/-- Every `openBox a b` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_openBox (a b : Fin n → ℝ) : IsOpen (openBox a b) := by
  rw [show openBox a b = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo (a i) (b i) by ext x; simp [mem_openBox]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Every `closedBox a b` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_closedBox (a b : Fin n → ℝ) : IsClosed (closedBox a b) := by
  rw [show closedBox a b = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Icc (a i) (b i) by ext x; simp [mem_closedBox]]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Every `openBox a b` is measurable. -/
theorem measurableSet_openBox' (a b : Fin n → ℝ) : MeasurableSet (openBox a b) :=
  (isOpen_openBox a b).measurableSet

/-- Topological closure of `openBox a b` equals `closedBox a b` when `∀ i, a i < b i`. -/
theorem closure_openBox_eq_closedBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    closure (openBox a b) = closedBox a b := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  have ho : openBox a b = e ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, mem_openBox,
      Set.mem_Ioo]; rfl
  have hc : closedBox a b = e ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, mem_closedBox,
      Set.mem_Icc]; rfl
  rw [ho, hc, ← e.preimage_closure, closure_pi_set]
  congr 1; ext y; simp only [Set.mem_pi, Set.mem_univ, true_implies]
  exact forall_congr' fun i ↦ by rw [closure_Ioo (hab i).ne]

/-- Every `openBox a b` has finite Lebesgue measure. -/
theorem volume_openBox_lt_top (a b : Fin n → ℝ) : volume (openBox a b) < ⊤ := by
  have heq : openBox a b = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, mem_openBox,
      Set.mem_Ioo]; rfl
  rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet), Real.volume_pi_Ioo]
  exact ENNReal.prod_lt_top fun i _ ↦ by simp

/-- Open tensor-product B-spline support `∏ i, (k i (j i), k i (j i + p i + 1))`. -/
def openSupport (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openBox (fun i ↦ k i (j i)) (fun i ↦ k i (j i + p i + 1))

/-- Unfolding identity for `openSupport`. -/
theorem openSupport_def (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) :
    openSupport k p j = openBox (fun i ↦ k i (j i)) (fun i ↦ k i (j i + p i + 1)) := rfl

/-- Membership characterization for `openSupport`. -/
@[simp, grind =]
theorem mem_openSupport {k : Fin n → ℕ → ℝ} {p j : Fin n → ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openSupport k p j ↔ ∀ i, k i (j i) < x i ∧ x i < k i (j i + p i + 1) := Iff.rfl

/-- Closed tensor-product B-spline support `∏ i, [k i (j i), k i (j i + p i + 1)]`. -/
def closedSupport (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBox (fun i ↦ k i (j i)) (fun i ↦ k i (j i + p i + 1))

/-- Unfolding identity for `closedSupport`. -/
theorem closedSupport_def (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) :
    closedSupport k p j = closedBox (fun i ↦ k i (j i)) (fun i ↦ k i (j i + p i + 1)) := rfl

/-- Membership characterization for `closedSupport`. -/
@[simp, grind =]
theorem mem_closedSupport {k : Fin n → ℕ → ℝ} {p j : Fin n → ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedSupport k p j ↔ ∀ i, k i (j i) ≤ x i ∧ x i ≤ k i (j i + p i + 1) := Iff.rfl

/-- Open B-spline support is contained in the closed B-spline support. -/
theorem openSupport_subset_closedSupport (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) :
    openSupport k p j ⊆ closedSupport k p j :=
  openBox_subset_closedBox _ _

/-- Topological closure of the open B-spline support equals the closed support whenever each
  coordinate knot span `(k i (j i), k i (j i + p i + 1))` is nondegenerate. -/
theorem closure_openSupport_eq_closedSupport_of_lt {k : Fin n → ℕ → ℝ} {p j : Fin n → ℕ}
    (hstrict : ∀ i, k i (j i) < k i (j i + p i + 1)) :
    closure (openSupport k p j) = closedSupport k p j :=
  closure_openBox_eq_closedBox hstrict

/-- Topological closure of the open B-spline support equals the closed support for every active
  `TensorIndex p m` on simple open knot sequences. -/
theorem closure_openSupport_eq_closedSupport {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) :
    closure (openSupport k p (fun i ↦ (j i).val)) =
      closedSupport k p (fun i ↦ (j i).val) :=
  closure_openSupport_eq_closedSupport_of_lt fun i ↦
    (hk i).knot_lt_add_succ (by simpa [numBasis_def] using (j i).isLt)

/-- Every closed B-spline support `closedSupport k p j` is contained in `closedBox a b`. -/
theorem closedSupport_subset_closedBox {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (j : Fin n → ℕ) :
    closedSupport k p j ⊆ closedBox a b := fun _ hx i ↦
  ⟨((hk i).mem_Icc (j i)).1.trans (hx i).1, (hx i).2.trans ((hk i).mem_Icc (j i + p i + 1)).2⟩

/-- Every open B-spline support `openSupport k p j` is contained in `openBox a b`. -/
theorem openSupport_subset_openBox {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (j : Fin n → ℕ) :
    openSupport k p j ⊆ openBox a b := fun _ hx i ↦
  ⟨((hk i).mem_Icc (j i)).1.trans_lt (hx i).1,
    (hx i).2.trans_le ((hk i).mem_Icc (j i + p i + 1)).2⟩

/-- Any tensor-product B-spline vanishes outside its closed support. -/
theorem tensorBasisOn_eq_zero_of_notMem_closedSupport {k : Fin n → ℕ → ℝ}
    (hk : ∀ i, Monotone (k i)) (p j : Fin n → ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedSupport k p j) : tensorBasisOn k p j x = 0 := by
  rw [mem_closedSupport, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  have hnot : x i ∉ Set.Ico (k i (j i)) (k i (j i + p i + 1)) := fun h ↦ hi ⟨h.1, h.2.le⟩
  rw [tensorBasisOn_apply]
  exact Finset.prod_eq_zero (mem_univ i) (basis_eq_zero_of_notMem (hk i) hnot)

/-- Any tensor-product B-spline is strictly positive on its open support. -/
theorem tensorBasisOn_pos_on_openSupport {k : Fin n → ℕ → ℝ}
    (hk : ∀ i, Monotone (k i)) (p j : Fin n → ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openSupport k p j) : 0 < tensorBasisOn k p j x := by
  rw [tensorBasisOn_apply]
  exact Finset.prod_pos fun i _ ↦ basis_pos_on_Ioo_of_monotone (hk i) (hx i)

/-- Positive two-scale refinement implies nested closed supports from fine level to coarse level. -/
theorem closedSupport_subset_of_tensorRefineCoeff_pos {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    {j : TensorIndex p m} {q : TensorIndex p (fun i ↦ m i + (m i - 2 * p i - 1))}
    (hpos : 0 < tensorRefineCoeff k p m (fun i ↦ (j i).val) (fun i ↦ (q i).val)) :
    closedSupport (fun i ↦ bisectKnot (k i) (p i) (m i)) p (fun i ↦ (q i).val) ⊆
      closedSupport k p (fun i ↦ (j i).val) := by
  rw [tensorRefineCoeff_pos_iff hk j (fun i ↦ (q i).val)] at hpos
  intro x hx i
  have hsup := refineCoeff_support_of_pos (hk i) (by simpa [numBasis_def] using (j i).isLt)
    (by simpa [numBasis_def] using (q i).isLt) (hpos i)
  exact ⟨hsup.1.trans (hx i).1, (hx i).2.trans hsup.2⟩

/-! ### 3. GJS Selection Predicate and Truncation Operator -/

/-- Multi-level Giannelli–Jüttler–Speleers (2012) THB-spline selection predicate at level `ℓ`
  for a nested domain hierarchy `Ω` up to maximum level `L`: at `ℓ = L`, `closedSupport ⊆ Ω L`;
  at `ℓ < L`, `closedSupport ⊆ Ω ℓ ∧ ¬ closedSupport ⊆ Ω (ℓ + 1)`. -/
def IsTHBSelected (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ)
    (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) : Prop :=
  ℓ ≤ L ∧
    closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω ℓ ∧
    (ℓ < L → ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω (ℓ + 1))

/-- Unfolding identity for `IsTHBSelected`. -/
theorem isTHBSelected_def (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ)
    (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
    IsTHBSelected Ω k₀ p m₀ L ℓ j =
      (ℓ ≤ L ∧
        closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω ℓ ∧
        (ℓ < L →
          ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω (ℓ + 1))) := rfl

/-- Equivalence characterization for `IsTHBSelected`. -/
@[simp, grind =]
theorem isTHBSelected_iff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ)
    (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
    IsTHBSelected Ω k₀ p m₀ L ℓ j ↔
      ℓ ≤ L ∧
        closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω ℓ ∧
        (ℓ < L → ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω (ℓ + 1)) :=
  Iff.rfl

/-- Selection criterion at the finest level `ℓ = L`. -/
theorem isTHBSelected_top_iff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ)
    (j : TensorIndex p (dyadicLastIdx p m₀ L)) :
    IsTHBSelected Ω k₀ p m₀ L L j ↔
      closedSupport (dyadicKnot k₀ p m₀ L) p (fun i ↦ (j i).val) ⊆ Ω L := by
  simp [isTHBSelected_iff]

/-- Selection criterion at a coarse level `ℓ < L`. -/
theorem isTHBSelected_lt_iff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) {L ℓ : ℕ} (hℓ : ℓ < L)
    (j : TensorIndex p (dyadicLastIdx p m₀ ℓ)) :
    IsTHBSelected Ω k₀ p m₀ L ℓ j ↔
      closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω ℓ ∧
        ¬ closedSupport (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) ⊆ Ω (ℓ + 1) := by
  simp [isTHBSelected_iff, hℓ.le, hℓ]

/-- Active index pair `(ℓ, j)` selected across levels `0 ≤ ℓ ≤ L` of the THB hierarchy. -/
abbrev THBIndex (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ) : Type :=
  {s : Σ ℓ : Fin (L + 1), TensorIndex p (dyadicLastIdx p m₀ ℓ.val) //
    IsTHBSelected Ω k₀ p m₀ L s.1.val s.2}

/-- One-level GJS coefficient-space truncation operator pushing level-`r` coefficients forward
  to level `r + 1` via `tensorRefineCoeff` while zeroing fine indices whose closed support lies
  in `Ω (r + 1)`. -/
noncomputable def truncStep (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (r : ℕ)
    (c : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) : ℝ :=
  if closedSupport (dyadicKnot k₀ p m₀ (r + 1)) p q ⊆ Ω (r + 1) then 0
  else ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
    c (fun i ↦ (u i).val) *
      tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
        (fun i ↦ (u i).val) q

/-- Unfolding identity for `truncStep`. -/
theorem truncStep_def (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (r : ℕ)
    (c : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) :
    truncStep Ω k₀ p m₀ r c q =
      if closedSupport (dyadicKnot k₀ p m₀ (r + 1)) p q ⊆ Ω (r + 1) then 0
      else ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
        c (fun i ↦ (u i).val) *
          tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
            (fun i ↦ (u i).val) q := rfl

/-- `truncStep` zeroes fine indices whose closed support lies in `Ω (r + 1)`. -/
theorem truncStep_eq_zero_of_subset (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (r : ℕ)
    (c : (Fin n → ℕ) → ℝ) {q : Fin n → ℕ}
    (hq : closedSupport (dyadicKnot k₀ p m₀ (r + 1)) p q ⊆ Ω (r + 1)) :
    truncStep Ω k₀ p m₀ r c q = 0 := by
  rw [truncStep_def, ite_eq_left hq]

/-- `truncStep` preserves the full two-scale refinement sum when the fine closed support is not
  contained in `Ω (r + 1)`. -/
theorem truncStep_eq_sum_of_not_subset (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (r : ℕ)
    (c : (Fin n → ℕ) → ℝ) {q : Fin n → ℕ}
    (hq : ¬ closedSupport (dyadicKnot k₀ p m₀ (r + 1)) p q ⊆ Ω (r + 1)) :
    truncStep Ω k₀ p m₀ r c q =
      ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
        c (fun i ↦ (u i).val) *
          tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
            (fun i ↦ (u i).val) q := by
  rw [truncStep_def, ite_eq_right hq]

/-- Recursive level-`r` expansion coefficient of the truncated basis function seeded by `(ℓ, j)`. -/
noncomputable def truncCoeff (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (ℓ : ℕ) (j : Fin n → ℕ) :
    ℕ → (Fin n → ℕ) → ℝ
  | 0 => fun q ↦ if ℓ = 0 ∧ q = j then 1 else 0
  | r + 1 =>
      if r + 1 < ℓ then fun _ ↦ 0
      else if r + 1 = ℓ then fun q ↦ if q = j then 1 else 0
      else truncStep Ω k₀ p m₀ r (truncCoeff Ω k₀ p m₀ ℓ j r)

/-- Below the seed level (`r < ℓ`), `truncCoeff` vanishes. -/
theorem truncCoeff_of_lt (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) {ℓ r : ℕ} (h : r < ℓ)
    (j q : Fin n → ℕ) : truncCoeff Ω k₀ p m₀ ℓ j r q = 0 := by
  cases r with
  | zero =>
    have h0 : ℓ ≠ 0 := by omega
    simp [truncCoeff, h0]
  | succ r =>
    simp [truncCoeff, h]

/-- At the seed level `r = ℓ`, `truncCoeff` is the Kronecker delta at `j`. -/
@[simp, grind =]
theorem truncCoeff_self (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (ℓ : ℕ) (j q : Fin n → ℕ) :
    truncCoeff Ω k₀ p m₀ ℓ j ℓ q = if q = j then 1 else 0 := by
  cases ℓ with
  | zero => simp [truncCoeff]
  | succ ℓ => simp [truncCoeff]

/-- Step relation for `truncCoeff` above the seed level (`ℓ ≤ r`). -/
theorem truncCoeff_succ_of_le (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) {ℓ r : ℕ} (h : ℓ ≤ r)
    (j : Fin n → ℕ) :
    truncCoeff Ω k₀ p m₀ ℓ j (r + 1) =
      truncStep Ω k₀ p m₀ r (truncCoeff Ω k₀ p m₀ ℓ j r) := by
  have h1 : ¬ r + 1 < ℓ := by omega
  have h2 : ¬ r + 1 = ℓ := by omega
  simp [truncCoeff, h1, h2]

/-- Nonnegativity of `truncCoeff` at every level. -/
theorem truncCoeff_nonneg {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (ℓ : ℕ) (j : Fin n → ℕ) (r : ℕ)
    (q : Fin n → ℕ) : 0 ≤ truncCoeff Ω k₀ p m₀ ℓ j r q := by
  induction r generalizing q with
  | zero =>
    dsimp [truncCoeff]; split_ifs <;> norm_num
  | succ r ih =>
    rcases lt_trichotomy (r + 1) ℓ with hlt | rfl | hgt
    · rw [truncCoeff_of_lt Ω k₀ p m₀ hlt]
    · rw [truncCoeff_self]; split_ifs <;> norm_num
    · rw [truncCoeff_succ_of_le Ω k₀ p m₀ (by omega), truncStep_def]
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih _)
          (tensorRefineCoeff_nonneg (isSimpleOpenKnot_dyadicKnot hk₀ r) u q)

/-- Truncated hierarchical B-spline (THB-spline) basis function `T_{L,(ℓ,j)}` defined by its
  final level-`L` B-spline expansion via `truncCoeff`. -/
noncomputable def truncBasis (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
    truncCoeff Ω k₀ p m₀ ℓ j L (fun i ↦ (q i).val) *
      tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x

/-- Unfolding identity for `truncBasis`. -/
theorem truncBasis_def (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ) (j : Fin n → ℕ) :
    truncBasis Ω k₀ p m₀ L ℓ j = fun x ↦
      ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
        truncCoeff Ω k₀ p m₀ ℓ j L (fun i ↦ (q i).val) *
          tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := rfl

/-- Pointwise evaluation formula for `truncBasis`. -/
@[simp, grind =]
theorem truncBasis_apply (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    truncBasis Ω k₀ p m₀ L ℓ j x =
      ∑ q : TensorIndex p (dyadicLastIdx p m₀ L),
        truncCoeff Ω k₀ p m₀ ℓ j L (fun i ↦ (q i).val) *
          tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (q i).val) x := rfl

/-- At the finest level `ℓ = L`, `truncBasis` coincides identically with the level-`L`
  tensor-product B-spline `tensorBasisOn`. -/
theorem truncBasis_at_top (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L : ℕ)
    (j : TensorIndex p (dyadicLastIdx p m₀ L)) (x : EuclideanSpace ℝ (Fin n)) :
    truncBasis Ω k₀ p m₀ L L (fun i ↦ (j i).val) x =
      tensorBasisOn (dyadicKnot k₀ p m₀ L) p (fun i ↦ (j i).val) x := by
  rw [truncBasis_apply, Finset.sum_eq_single j]
  · rw [truncCoeff_self, ite_eq_left rfl, one_mul]
  · intro q _ hq
    rw [truncCoeff_self]
    have hne : (fun i ↦ (q i).val) ≠ (fun i ↦ (j i).val) := fun heq ↦
      hq (funext fun i ↦ Fin.ext (congr_fun heq i))
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (mem_univ j) h

/-- Measurability of every truncated hierarchical B-spline basis function. -/
theorem measurable_truncBasis (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (L ℓ : ℕ) (j : Fin n → ℕ) :
    Measurable (truncBasis Ω k₀ p m₀ L ℓ j) := by
  rw [truncBasis_def]
  exact Finset.measurable_sum univ fun q _ ↦
    measurable_const.mul (measurable_tensorBasisOn _ p _)

private noncomputable def truncSumAt (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (k₀ : Fin n → ℕ → ℝ) (p m₀ : Fin n → ℕ) (ℓ : ℕ) (j : Fin n → ℕ) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ q : TensorIndex p (dyadicLastIdx p m₀ r),
    truncCoeff Ω k₀ p m₀ ℓ j r (fun i ↦ (q i).val) *
      tensorBasisOn (dyadicKnot k₀ p m₀ r) p (fun i ↦ (q i).val) x

private lemma truncSumAt_self_le {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (ℓ : ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    truncSumAt Ω k₀ p m₀ ℓ j ℓ x ≤ tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p j x := by
  dsimp only [truncSumAt]
  by_cases hj : ∀ i, j i < numBasis (p i) (dyadicLastIdx p m₀ ℓ i)
  · let j₀ : TensorIndex p (dyadicLastIdx p m₀ ℓ) := fun i ↦ ⟨j i, hj i⟩
    have hj₀ : (fun i ↦ (j₀ i).val) = j := rfl
    rw [Finset.sum_eq_single j₀ (fun q _ hq ↦ ?_) (fun h ↦ absurd (mem_univ j₀) h)]
    · rw [truncCoeff_self, hj₀, ite_eq_left rfl, one_mul]
    · rw [truncCoeff_self]
      have hne : (fun i ↦ (q i).val) ≠ j := fun heq ↦
        hq (funext fun i ↦ Fin.ext (congr_fun heq i))
      rw [ite_eq_right hne, zero_mul]
  · have hsum0 : ∑ q : TensorIndex p (dyadicLastIdx p m₀ ℓ),
        truncCoeff Ω k₀ p m₀ ℓ j ℓ (fun i ↦ (q i).val) *
          tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (q i).val) x = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [truncCoeff_self]
      have hne : (fun i ↦ (q i).val) ≠ j := fun heq ↦
        hj fun i ↦ by rw [← heq]; exact (q i).isLt
      rw [ite_eq_right hne, zero_mul]
    rw [hsum0]
    exact tensorBasisOn_nonneg (fun i ↦ (isSimpleOpenKnot_dyadicKnot hk₀ ℓ i).monotone) _ _ _

private lemma truncSumAt_succ_le {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) {ℓ r : ℕ} (hℓr : ℓ ≤ r)
    (j : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    truncSumAt Ω k₀ p m₀ ℓ j (r + 1) x ≤ truncSumAt Ω k₀ p m₀ ℓ j r x := by
  have hk_r := isSimpleOpenKnot_dyadicKnot hk₀ r
  have hk_r1 := isSimpleOpenKnot_dyadicKnot hk₀ (r + 1)
  have hterm (q : TensorIndex p (dyadicLastIdx p m₀ (r + 1))) :
      truncCoeff Ω k₀ p m₀ ℓ j (r + 1) (fun i ↦ (q i).val) *
        tensorBasisOn (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) x ≤
      (∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
        truncCoeff Ω k₀ p m₀ ℓ j r (fun i ↦ (u i).val) *
          tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
            (fun i ↦ (u i).val) (fun i ↦ (q i).val)) *
        tensorBasisOn (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) x := by
    refine mul_le_mul_of_nonneg_right ?_
      (tensorBasisOn_nonneg (fun i ↦ (hk_r1 i).monotone) _ _ _)
    rw [truncCoeff_succ_of_le Ω k₀ p m₀ hℓr, truncStep_def]
    split_ifs
    · exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (truncCoeff_nonneg hk₀ Ω ℓ j r _)
        (tensorRefineCoeff_nonneg hk_r u _)
    · exact le_rfl
  calc
    truncSumAt Ω k₀ p m₀ ℓ j (r + 1) x
        ≤ ∑ q : TensorIndex p (dyadicLastIdx p m₀ (r + 1)),
            (∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
              truncCoeff Ω k₀ p m₀ ℓ j r (fun i ↦ (u i).val) *
                tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                  (fun i ↦ (u i).val) (fun i ↦ (q i).val)) *
              tensorBasisOn (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) x :=
          Finset.sum_le_sum fun q _ ↦ hterm q
    _ = ∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
          truncCoeff Ω k₀ p m₀ ℓ j r (fun i ↦ (u i).val) *
            ∑ q : TensorIndex p (dyadicLastIdx p m₀ (r + 1)),
              tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
                (fun i ↦ (u i).val) (fun i ↦ (q i).val) *
              tensorBasisOn (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) x := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum]
    _ = truncSumAt Ω k₀ p m₀ ℓ j r x := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1
          exact (tensorBasisOn_eq_sum_tensorRefineCoeff hk_r u x).symm

/-- Nonnegativity of every truncated hierarchical B-spline basis function. -/
theorem truncBasis_nonneg {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (L ℓ : ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ truncBasis Ω k₀ p m₀ L ℓ j x := by
  rw [truncBasis_apply]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (truncCoeff_nonneg hk₀ Ω ℓ j L _)
    (tensorBasisOn_nonneg (fun i ↦ (isSimpleOpenKnot_dyadicKnot hk₀ L i).monotone) _ _ _)

/-- Monotonicity under truncation: `truncBasis ≤ tensorBasisOn` at the seed level `ℓ`. -/
theorem truncBasis_le_basis {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (L ℓ : ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    truncBasis Ω k₀ p m₀ L ℓ j x ≤ tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p j x := by
  by_cases hℓL : ℓ ≤ L
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hℓL
    clear hℓL; subst hd
    change truncSumAt Ω k₀ p m₀ ℓ j (ℓ + d) x ≤ _
    induction d with
    | zero => exact truncSumAt_self_le hk₀ Ω ℓ j x
    | succ d ih =>
      exact (truncSumAt_succ_le hk₀ Ω (Nat.le_add_right ℓ d) j x).trans ih
  · have hlt : L < ℓ := Nat.lt_of_not_ge hℓL
    rw [truncBasis_apply, Finset.sum_eq_zero fun q _ ↦ by
      rw [truncCoeff_of_lt Ω k₀ p m₀ hlt, zero_mul]]
    exact tensorBasisOn_nonneg (fun i ↦ (isSimpleOpenKnot_dyadicKnot hk₀ ℓ i).monotone) _ _ _

/-- Upper bound `truncBasis ≤ 1` everywhere. -/
theorem truncBasis_le_one {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ} {a b : Fin n → ℝ}
    (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (L ℓ : ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : truncBasis Ω k₀ p m₀ L ℓ j x ≤ 1 :=
  (truncBasis_le_basis hk₀ Ω L ℓ j x).trans
    (tensorBasisOn_le_one (fun i ↦ (isSimpleOpenKnot_dyadicKnot hk₀ ℓ i).monotone) _ _ _)

/-- Vanishing of `truncBasis` outside the closed B-spline support of its coarse seed `(ℓ, j)`. -/
theorem truncBasis_eq_zero_of_notMem_closedSupport {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (L ℓ : ℕ) (j : Fin n → ℕ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedSupport (dyadicKnot k₀ p m₀ ℓ) p j) :
    truncBasis Ω k₀ p m₀ L ℓ j x = 0 := by
  have hle := truncBasis_le_basis hk₀ Ω L ℓ j x
  rw [tensorBasisOn_eq_zero_of_notMem_closedSupport
    (fun i ↦ (isSimpleOpenKnot_dyadicKnot hk₀ ℓ i).monotone) _ _ hx] at hle
  exact le_antisymm hle (truncBasis_nonneg hk₀ Ω L ℓ j x)

/-- Transitive antitone inclusion helper for nested domain hierarchies `Ω`. -/
theorem nested_antitone {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {L : ℕ}
    (hΩ : ∀ r < L, Ω (r + 1) ⊆ Ω r) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) : Ω b ⊆ Ω a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => rw [Nat.add_zero]
  | succ d ih => exact (hΩ (a + d) (by omega)).trans (ih (by omega))

/-- Outside the refined subdomain `Ω (ℓ + 1)`, the truncated basis function `truncBasis` agrees
  identically with its un-truncated coarse B-spline `tensorBasisOn` when `Ω` is nested. -/
theorem truncBasis_eq_tensorBasisOn_of_notMem {k₀ : Fin n → ℕ → ℝ} {p m₀ : Fin n → ℕ}
    {a b : Fin n → ℝ} (hk₀ : ∀ i, IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {L ℓ : ℕ} (hΩ_nested : ∀ r < L, Ω (r + 1) ⊆ Ω r)
    (hℓ : ℓ < L) (j : TensorIndex p (dyadicLastIdx p m₀ ℓ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Ω (ℓ + 1)) :
    truncBasis Ω k₀ p m₀ L ℓ (fun i ↦ (j i).val) x =
      tensorBasisOn (dyadicKnot k₀ p m₀ ℓ) p (fun i ↦ (j i).val) x := by
  have hstep (r : ℕ) (hℓr : ℓ ≤ r) (hrL : r < L) :
      truncSumAt Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) (r + 1) x =
        truncSumAt Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r x := by
    have hk_r := isSimpleOpenKnot_dyadicKnot hk₀ r
    have hk_r1 := isSimpleOpenKnot_dyadicKnot hk₀ (r + 1)
    have hnot : x ∉ Ω (r + 1) := fun hmem ↦
      hx (nested_antitone hΩ_nested (by omega : ℓ + 1 ≤ r + 1) hrL hmem)
    dsimp only [truncSumAt]
    have hterm (q : TensorIndex p (dyadicLastIdx p m₀ (r + 1))) :
        truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) (r + 1) (fun i ↦ (q i).val) *
          tensorBasisOn (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) x =
        (∑ u : TensorIndex p (dyadicLastIdx p m₀ r),
          truncCoeff Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) r (fun i ↦ (u i).val) *
            tensorRefineCoeff (dyadicKnot k₀ p m₀ r) p (dyadicLastIdx p m₀ r)
              (fun i ↦ (u i).val) (fun i ↦ (q i).val)) *
          tensorBasisOn (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) x := by
      rw [truncCoeff_succ_of_le Ω k₀ p m₀ hℓr, truncStep_def]
      split_ifs with hsub
      · have hqnot : x ∉ closedSupport (dyadicKnot k₀ p m₀ (r + 1)) p (fun i ↦ (q i).val) :=
          fun hmem ↦ hnot (hsub hmem)
        rw [tensorBasisOn_eq_zero_of_notMem_closedSupport (fun i ↦ (hk_r1 i).monotone) _ _ hqnot,
          mul_zero, mul_zero]
      · rfl
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    exact (tensorBasisOn_eq_sum_tensorRefineCoeff hk_r u x).symm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hℓ.le
  have hL : truncSumAt Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L x =
      truncSumAt Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) ℓ x := by
    rw [hd]
    have hd_bound : ℓ + d ≤ L := by omega
    clear hd
    induction d with
    | zero => rfl
    | succ d ih =>
      exact (hstep (ℓ + d) (Nat.le_add_right ℓ d) (by omega)).trans (ih (by omega))
  change truncSumAt Ω k₀ p m₀ ℓ (fun i ↦ (j i).val) L x = _
  rw [hL]
  dsimp only [truncSumAt]
  rw [Finset.sum_eq_single j]
  · rw [truncCoeff_self, ite_eq_left rfl, one_mul]
  · intro q _ hq
    rw [truncCoeff_self]
    have hne : (fun i ↦ (q i).val) ≠ (fun i ↦ (j i).val) := fun heq ↦
      hq (funext fun i ↦ Fin.ext (congr_fun heq i))
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (mem_univ j) h

end THBBasic

end BSpline
