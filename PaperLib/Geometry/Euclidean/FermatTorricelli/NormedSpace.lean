module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Data.Fin.Rev
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Fermat--Torricelli Problem in Real Normed Spaces

General theory of the Fermat--Torricelli (unweighted Weber) problem in real normed spaces `X`,
minimizing $F_p(x) = \sum_{i \in \iota} \|x - p_i\|$ for a finite family $p : \iota \to X$ or a
finite subset $A \subseteq X$:

* **Objective and locus**: `PaperLib.NormedSpace.fermatTorricelliObjective`,
  `PaperLib.NormedSpace.fermatTorricelliSet`, `PaperLib.NormedSpace.fermatTorricelliFinset`,
  continuity, convexity, `IsMinOn` characterization, and indexed-vs-`Finset` compatibility.
* **Equivariance, elementary cases, compactness, and convexity**: invariance under reindexing,
  translations, positive dilations, and linear isometries; singleton collapse for unique-index and
  duplicate three-point families; closedness, convexity, boundedness, and finite-dimensional
  compactness and nonemptiness.
* **Norming functionals, Fermat cones, and Durier--Michelot theorems**:
  `PaperLib.NormedSpace.IsNormingFunctional`, `PaperLib.NormedSpace.fermatCone`, Hahn--Banach
  equilibrium $\sum_i \varphi_i = 0$ at non-anchor points, and representation of the solution locus
  as $\bigcap_i \{y \mid \varphi_i(p_i - y) = \|p_i - y\|\}$.
* **Collinear configurations and strict convexity sharpness**:
  `PaperLib.NormedSpace.IsOrderedAlongLine`, `PaperLib.NormedSpace.IsStrictlyOrderedAlongLine`,
  odd-collinear median uniqueness, even-collinear median segment inclusion and line intersection,
  equality under `StrictConvexSpace ℝ X`, and sharpness on `Fin 2 → ℝ`.

## Main declarations

* `PaperLib.NormedSpace.fermatTorricelliObjective`, `PaperLib.NormedSpace.fermatTorricelliSet`,
  `PaperLib.NormedSpace.fermatTorricelliFinset`,
  `PaperLib.NormedSpace.fermatTorricelliFinset_map_eq`,
  `PaperLib.NormedSpace.fermatTorricelliFinset_image_eq`.
* `PaperLib.NormedSpace.fermatTorricelliSet_comp_equiv`,
  `PaperLib.NormedSpace.fermatTorricelliSet_add_const`,
  `PaperLib.NormedSpace.fermatTorricelliSet_sub_const`,
  `PaperLib.NormedSpace.zero_mem_fermatTorricelliSet_sub_iff`,
  `PaperLib.NormedSpace.fermatTorricelliSet_smul_pos`,
  `PaperLib.NormedSpace.fermatTorricelliSet_comp_linearIsometryEquiv`,
  `PaperLib.NormedSpace.fermatTorricelliSet_unique`,
  `PaperLib.NormedSpace.fermatTorricelliSet_fin_three_of_eq`,
  `PaperLib.NormedSpace.injective_of_not_subsingleton_fermatTorricelliSet_fin_three`,
  `PaperLib.NormedSpace.isClosed_fermatTorricelliSet`,
  `PaperLib.NormedSpace.convex_fermatTorricelliSet`,
  `PaperLib.NormedSpace.isBounded_fermatTorricelliSet`,
  `PaperLib.NormedSpace.isCompact_fermatTorricelliSet`,
  `PaperLib.NormedSpace.fermatTorricelliSet_nonempty`.
* `PaperLib.NormedSpace.IsNormingFunctional`,
  `PaperLib.NormedSpace.exists_isNormingFunctional_of_ne_zero`,
  `PaperLib.NormedSpace.fermatCone`, `PaperLib.NormedSpace.fermatCone_eq_sub`,
  `PaperLib.NormedSpace.convex_fermatCone`,
  `PaperLib.NormedSpace.mem_fermatTorricelliSet_of_norming`,
  `PaperLib.NormedSpace.mem_fermatTorricelliSet_iff_exists_norming`,
  `PaperLib.NormedSpace.mem_fermatTorricelliFinset_iff_exists_norming`,
  `PaperLib.NormedSpace.fermatTorricelliSet_eq_iInter_fermatCone`,
  `PaperLib.NormedSpace.iInter_fermatCone_eq_iInter_fermatCone`,
  `PaperLib.NormedSpace.fermatTorricelliFinset_eq_biInter_fermatCone`.
* `PaperLib.NormedSpace.IsOrderedAlongLine`, `PaperLib.NormedSpace.IsStrictlyOrderedAlongLine`,
  `PaperLib.NormedSpace.fermatTorricelliSet_odd_collinear`,
  `PaperLib.NormedSpace.segment_subset_fermatTorricelliSet_even_collinear`,
  `PaperLib.NormedSpace.fermatTorricelliSet_inter_line_even_collinear`,
  `PaperLib.NormedSpace.fermatTorricelliSet_even_collinear_of_strictConvexSpace`,
  `PaperLib.NormedSpace.exists_not_fermatTorricelliSet_eq_segment_fin_two`.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.NormedSpace

/-! ### 1. Fermat--Torricelli Objective and Solution Locus -/

section ObjectiveAndLocus

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The Fermat--Torricelli (or Weber) objective $F_p(x) = \sum_{i \in \iota} \|x - p_i\|$. -/
def fermatTorricelliObjective {ι : Type*} [Fintype ι] (p : ι → X) (x : X) : ℝ := ∑ i, ‖x - p i‖

/-- Function-level definitional expansion of `PaperLib.NormedSpace.fermatTorricelliObjective`. -/
theorem fermatTorricelliObjective_def {ι : Type*} [Fintype ι] (p : ι → X) :
    fermatTorricelliObjective p = fun x ↦ ∑ i, ‖x - p i‖ := by rfl

/-- Pointwise evaluation of `PaperLib.NormedSpace.fermatTorricelliObjective`. -/
@[simp, grind =] theorem fermatTorricelliObjective_apply {ι : Type*} [Fintype ι] (p : ι → X)
    (x : X) : fermatTorricelliObjective p x = ∑ i, ‖x - p i‖ := by rfl

/-- The Fermat--Torricelli objective is everywhere nonnegative. -/
theorem fermatTorricelliObjective_nonneg {ι : Type*} [Fintype ι] (p : ι → X) (x : X) :
    0 ≤ fermatTorricelliObjective p x := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The Fermat--Torricelli objective function is continuous on `X`. -/
theorem continuous_fermatTorricelliObjective {ι : Type*} [Fintype ι] (p : ι → X) :
    Continuous (fermatTorricelliObjective p) := by rw [fermatTorricelliObjective_def]; fun_prop

/-- In any real seminormed space, the Fermat--Torricelli objective is convex on `Set.univ`. -/
theorem convexOn_fermatTorricelliObjective [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
    (p : ι → X) : ConvexOn ℝ Set.univ (fermatTorricelliObjective p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [fermatTorricelliObjective_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : a • x + b • y - p i = a • (x - p i) + b • (y - p i) :=
    calc a • x + b • y - p i = (a • x + b • y) - (a • p i + b • p i) := by
          rw [← add_smul, hab, one_smul]
      _ = a • (x - p i) + b • (y - p i) := by rw [add_sub_add_comm, smul_sub, smul_sub]
  rw [hsub]
  exact (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- The Fermat--Torricelli locus of `p : ι → X`, consisting of all global minimizers of
`fermatTorricelliObjective p` on `X`. -/
def fermatTorricelliSet {ι : Type*} [Fintype ι] (p : ι → X) : Set X :=
  {x | ∀ y, fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y}

/-- Definitional expansion of `PaperLib.NormedSpace.fermatTorricelliSet`. -/
theorem fermatTorricelliSet_def {ι : Type*} [Fintype ι] (p : ι → X) :
    fermatTorricelliSet p =
      {x | ∀ y, fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y} := by rfl

/-- Membership in `PaperLib.NormedSpace.fermatTorricelliSet` in terms of distance sums. -/
@[grind =] theorem mem_fermatTorricelliSet_iff {ι : Type*} [Fintype ι] {p : ι → X} {x : X} :
    x ∈ fermatTorricelliSet p ↔ ∀ y, ∑ i, ‖x - p i‖ ≤ ∑ i, ‖y - p i‖ := by rfl

/-- Characterization of `PaperLib.NormedSpace.fermatTorricelliSet` via
`fermatTorricelliObjective`. -/
theorem mem_fermatTorricelliSet_iff_objective {ι : Type*} [Fintype ι] {p : ι → X} {x : X} :
    x ∈ fermatTorricelliSet p ↔
      ∀ y, fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y := by rfl

/-- Membership in `PaperLib.NormedSpace.fermatTorricelliSet` is equivalent to `IsMinOn` on
`Set.univ`. -/
theorem mem_fermatTorricelliSet_iff_isMinOn {ι : Type*} [Fintype ι] {p : ι → X} {x : X} :
    x ∈ fermatTorricelliSet p ↔ IsMinOn (fermatTorricelliObjective p) Set.univ x := by
  simp [isMinOn_iff, mem_fermatTorricelliSet_iff]

/-- For an empty index type, every point minimizes the empty distance sum. -/
@[simp] theorem fermatTorricelliSet_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (p : ι → X) :
    fermatTorricelliSet p = Set.univ := by ext x; simp [mem_fermatTorricelliSet_iff]

/-- The Fermat--Torricelli locus of a finite subset `A : Finset X`. -/
def fermatTorricelliFinset (A : Finset X) : Set X := fermatTorricelliSet (fun a : A ↦ (a : X))

/-- Definitional expansion of `PaperLib.NormedSpace.fermatTorricelliFinset`. -/
theorem fermatTorricelliFinset_def (A : Finset X) :
    fermatTorricelliFinset A = fermatTorricelliSet (fun a : A ↦ (a : X)) := by rfl

/-- Membership in `PaperLib.NormedSpace.fermatTorricelliFinset` in terms of sums over `A`. -/
@[grind =] theorem mem_fermatTorricelliFinset_iff {A : Finset X} {x : X} :
    x ∈ fermatTorricelliFinset A ↔ ∀ y, ∑ a ∈ A, ‖x - a‖ ≤ ∑ a ∈ A, ‖y - a‖ := by
  rw [fermatTorricelliFinset_def, mem_fermatTorricelliSet_iff]
  exact forall_congr' fun y ↦ by
    rw [Finset.univ_eq_attach, Finset.sum_attach A (fun a ↦ ‖x - a‖),
      Finset.sum_attach A (fun a ↦ ‖y - a‖)]

/-- The Fermat--Torricelli locus of the empty `Finset` is `Set.univ`. -/
@[simp] theorem fermatTorricelliFinset_empty :
    fermatTorricelliFinset (∅ : Finset X) = Set.univ := by
  ext x; simp [mem_fermatTorricelliFinset_iff]

/-- For `f : ι ↪ X`, `fermatTorricelliFinset (Finset.univ.map f)` equals `fermatTorricelliSet f`. -/
theorem fermatTorricelliFinset_map_eq {ι : Type*} [Fintype ι] (f : ι ↪ X) :
    fermatTorricelliFinset (Finset.univ.map f) = fermatTorricelliSet f := by
  ext x; simp [mem_fermatTorricelliFinset_iff, mem_fermatTorricelliSet_iff, Finset.sum_map]

/-- For injective `p : ι → X`, `fermatTorricelliFinset (Finset.univ.image p)` equals
`fermatTorricelliSet p`. -/
theorem fermatTorricelliFinset_image_eq [DecidableEq X] {ι : Type*} [Fintype ι] {p : ι → X}
    (hp : Function.Injective p) :
    fermatTorricelliFinset (Finset.univ.image p) = fermatTorricelliSet p := by
  let f : ι ↪ X := ⟨p, hp⟩
  have himg : Finset.univ.image p = Finset.univ.map f := (Finset.map_eq_image f Finset.univ).symm
  rw [himg, fermatTorricelliFinset_map_eq]; rfl

end ObjectiveAndLocus

/-! ### 2. Equivariance, Elementary Cases, Compactness, and Convexity -/

section InvariancesAndTopology

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Reindexing a finite family by an equivalence preserves `fermatTorricelliObjective`. -/
@[grind =] theorem fermatTorricelliObjective_comp_equiv {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (p : ι → X) (e : ι' ≃ ι) (x : X) :
    fermatTorricelliObjective (p ∘ e) x = fermatTorricelliObjective p x := by
  rw [fermatTorricelliObjective_apply, fermatTorricelliObjective_apply]
  exact Equiv.sum_comp e fun i ↦ ‖x - p i‖

/-- Reindexing a finite family by an equivalence leaves `fermatTorricelliSet` unchanged. -/
@[simp, grind =] theorem fermatTorricelliSet_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (p : ι → X) (e : ι' ≃ ι) : fermatTorricelliSet (p ∘ e) = fermatTorricelliSet p := by
  ext x; simp only [mem_fermatTorricelliSet_iff_objective, fermatTorricelliObjective_comp_equiv]

/-- Simultaneous translation of all anchors and the query point preserves
`fermatTorricelliObjective`. -/
theorem fermatTorricelliObjective_add_const {ι : Type*} [Fintype ι] (p : ι → X)
    (c x : X) :
    fermatTorricelliObjective (fun i ↦ p i + c) (x + c) = fermatTorricelliObjective p x := by
  simp [add_sub_add_right_eq_sub]

/-- Subtracting `c` from all anchors shifts `fermatTorricelliObjective` by `+ c`. -/
theorem fermatTorricelliObjective_sub_const {ι : Type*} [Fintype ι] (p : ι → X) (c x : X) :
    fermatTorricelliObjective (fun i ↦ p i - c) x = fermatTorricelliObjective p (x + c) := by
  simp [sub_sub_eq_add_sub]

/-- Membership in the translated Fermat--Torricelli locus `p i - c`. -/
theorem mem_fermatTorricelliSet_sub_const_iff {ι : Type*} [Fintype ι] {p : ι → X} {c x : X} :
    x ∈ fermatTorricelliSet (fun i ↦ p i - c) ↔ x + c ∈ fermatTorricelliSet p := by
  simp only [mem_fermatTorricelliSet_iff_objective, fermatTorricelliObjective_sub_const]
  exact ⟨fun h y ↦ by simpa using h (y - c), fun h y ↦ h (y + c)⟩

/-- Membership in the translated Fermat--Torricelli locus `p i + c`. -/
theorem mem_fermatTorricelliSet_add_const_iff {ι : Type*} [Fintype ι] {p : ι → X} {c x : X} :
    x ∈ fermatTorricelliSet (fun i ↦ p i + c) ↔ x - c ∈ fermatTorricelliSet p := by
  simpa [sub_neg_eq_add, sub_eq_add_neg] using
    mem_fermatTorricelliSet_sub_const_iff (p := p) (c := -c) (x := x)

/-- The origin minimizes the shifted family `p i - c` if and only if `c ∈ fermatTorricelliSet p`. -/
theorem zero_mem_fermatTorricelliSet_sub_iff {ι : Type*} [Fintype ι] {p : ι → X} {c : X} :
    0 ∈ fermatTorricelliSet (fun i ↦ p i - c) ↔ c ∈ fermatTorricelliSet p := by
  rw [mem_fermatTorricelliSet_sub_const_iff, zero_add]

/-- Translation equivariance of `fermatTorricelliSet` under `· + c`. -/
theorem fermatTorricelliSet_add_const {ι : Type*} [Fintype ι] (p : ι → X) (c : X) :
    fermatTorricelliSet (fun i ↦ p i + c) = (· + c) '' fermatTorricelliSet p := by
  ext x; rw [mem_fermatTorricelliSet_add_const_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨x - c, h, sub_add_cancel x c⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

/-- Translation equivariance of `fermatTorricelliSet` under `· - c`. -/
theorem fermatTorricelliSet_sub_const {ι : Type*} [Fintype ι] (p : ι → X) (c : X) :
    fermatTorricelliSet (fun i ↦ p i - c) = (· - c) '' fermatTorricelliSet p := by
  ext x; rw [mem_fermatTorricelliSet_sub_const_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨x + c, h, add_sub_cancel_right x c⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

/-- The Fermat--Torricelli locus of any finite family is closed. -/
theorem isClosed_fermatTorricelliSet {ι : Type*} [Fintype ι] (p : ι → X) :
    IsClosed (fermatTorricelliSet p) := by
  have heq : fermatTorricelliSet p =
      ⋂ y : X, {x | fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y} := by
    ext; simp [mem_fermatTorricelliSet_iff_objective]
  rw [heq]
  exact isClosed_iInter fun _ ↦
    isClosed_le (continuous_fermatTorricelliObjective p) continuous_const

/-- The Fermat--Torricelli locus of any finite set `A` is closed. -/
theorem isClosed_fermatTorricelliFinset (A : Finset X) : IsClosed (fermatTorricelliFinset A) :=
  isClosed_fermatTorricelliSet _

/-- For a nonempty finite index type `ι`, `fermatTorricelliSet p` is metrically bounded. -/
theorem isBounded_fermatTorricelliSet {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → X) :
    Bornology.IsBounded (fermatTorricelliSet p) := by
  let i₀ : ι := Classical.arbitrary ι
  refine (Metric.isBounded_closedBall (x := p i₀)
    (r := fermatTorricelliObjective p (p i₀))).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖x - p i₀‖ ≤ ∑ i, ‖x - p i‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖x - p i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
    _ ≤ fermatTorricelliObjective p (p i₀) := mem_fermatTorricelliSet_iff_objective.mp hx (p i₀)

/-- For a nonempty finite set `A`, `fermatTorricelliFinset A` is metrically bounded. -/
theorem isBounded_fermatTorricelliFinset {A : Finset X} (hA : A.Nonempty) :
    Bornology.IsBounded (fermatTorricelliFinset A) := by
  have : Nonempty A := hA.to_subtype; exact isBounded_fermatTorricelliSet _

section SeminormedSpace
variable [NormedSpace ℝ X]

/-- Scalar homogeneity of `fermatTorricelliObjective` in a real seminormed space. -/
theorem fermatTorricelliObjective_smul {ι : Type*} [Fintype ι] (r : ℝ) (p : ι → X) (x : X) :
    fermatTorricelliObjective (fun i ↦ r • p i) (r • x) =
      |r| * fermatTorricelliObjective p x := by
  simp only [fermatTorricelliObjective_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    Finset.mul_sum]

/-- Membership characterization for positively scaled point configurations `r • p i` (`0 < r`). -/
theorem mem_fermatTorricelliSet_smul_iff {ι : Type*} [Fintype ι] {p : ι → X} {r : ℝ}
    (hr : 0 < r) {x : X} :
    x ∈ fermatTorricelliSet (fun i ↦ r • p i) ↔ r⁻¹ • x ∈ fermatTorricelliSet p := by
  simp only [mem_fermatTorricelliSet_iff_objective]
  have hscale : ∀ z, fermatTorricelliObjective (fun i ↦ r • p i) z =
      r * fermatTorricelliObjective p (r⁻¹ • z) := fun z ↦ by
    conv_lhs => rw [← smul_inv_smul₀ hr.ne' z]
    rw [fermatTorricelliObjective_smul, abs_of_pos hr]
  simp only [hscale, mul_le_mul_iff_right₀ hr]
  exact ⟨fun h y ↦ by simpa [inv_smul_smul₀ hr.ne'] using h (r • y), fun h y ↦ h (r⁻¹ • y)⟩

/-- Positive dilation equivariance of `fermatTorricelliSet` for `0 < r`. -/
theorem fermatTorricelliSet_smul_pos {ι : Type*} [Fintype ι] (p : ι → X) {r : ℝ} (hr : 0 < r) :
    fermatTorricelliSet (fun i ↦ r • p i) = (r • ·) '' fermatTorricelliSet p := by
  ext x; rw [mem_fermatTorricelliSet_smul_iff hr, Set.mem_image]
  exact ⟨fun h ↦ ⟨r⁻¹ • x, h, smul_inv_smul₀ hr.ne' x⟩,
    by rintro ⟨y, hy, rfl⟩; rwa [inv_smul_smul₀ hr.ne']⟩

/-- In any real seminormed space, `fermatTorricelliSet p` is convex. -/
theorem convex_fermatTorricelliSet {ι : Type*} [Fintype ι] (p : ι → X) :
    Convex ℝ (fermatTorricelliSet p) := by
  have heq : fermatTorricelliSet p =
      ⋂ y : X, {x ∈ Set.univ | fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y} := by
    ext; simp [mem_fermatTorricelliSet_iff_objective]
  rw [heq]
  exact convex_iInter fun y ↦
    (convexOn_fermatTorricelliObjective p).convex_le (fermatTorricelliObjective p y)

/-- In any real seminormed space, `fermatTorricelliFinset A` is convex. -/
theorem convex_fermatTorricelliFinset (A : Finset X) : Convex ℝ (fermatTorricelliFinset A) :=
  convex_fermatTorricelliSet _

section LinearIsometry
variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Linear isometric invariance of `fermatTorricelliObjective`. -/
@[grind =] theorem fermatTorricelliObjective_comp_linearIsometryEquiv {ι : Type*}
    [Fintype ι] (L : X ≃ₗᵢ[ℝ] Y) (p : ι → X) (x : X) :
    fermatTorricelliObjective (L ∘ p) (L x) = fermatTorricelliObjective p x := by
  simp [← map_sub, L.norm_map]

/-- Membership characterization under a linear isometric equivalence `L : X ≃ₗᵢ[ℝ] Y`. -/
theorem mem_fermatTorricelliSet_comp_linearIsometryEquiv_iff {ι : Type*} [Fintype ι]
    (L : X ≃ₗᵢ[ℝ] Y) {p : ι → X} {y : Y} :
    y ∈ fermatTorricelliSet (L ∘ p) ↔ L.symm y ∈ fermatTorricelliSet p := by
  simp only [mem_fermatTorricelliSet_iff_objective]
  refine ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hy := h (L x)
    rw [← L.apply_symm_apply y, fermatTorricelliObjective_comp_linearIsometryEquiv,
      fermatTorricelliObjective_comp_linearIsometryEquiv] at hy
    exact hy
  · have hz := h (L.symm z)
    rwa [← fermatTorricelliObjective_comp_linearIsometryEquiv L p (L.symm y),
      ← fermatTorricelliObjective_comp_linearIsometryEquiv L p (L.symm z),
      L.apply_symm_apply, L.apply_symm_apply] at hz

/-- Equivariance of `fermatTorricelliSet` under `L : X ≃ₗᵢ[ℝ] Y`. -/
theorem fermatTorricelliSet_comp_linearIsometryEquiv {ι : Type*} [Fintype ι]
    (L : X ≃ₗᵢ[ℝ] Y) (p : ι → X) :
    fermatTorricelliSet (L ∘ p) = L '' fermatTorricelliSet p := by
  ext y; rw [mem_fermatTorricelliSet_comp_linearIsometryEquiv_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨L.symm y, h, L.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩

/-- Equivariance of `fermatTorricelliFinset` under `Finset.map` by `L : X ≃ₗᵢ[ℝ] Y`. -/
theorem fermatTorricelliFinset_map_linearIsometryEquiv (L : X ≃ₗᵢ[ℝ] Y) (A : Finset X) :
    fermatTorricelliFinset (A.map L.toEquiv.toEmbedding) = L '' fermatTorricelliFinset A := by
  ext y; simp only [mem_fermatTorricelliFinset_iff, Finset.sum_map, Set.mem_image]
  have hcoe : ∀ a : X, L.toEquiv.toEmbedding a = L a := fun _ ↦ rfl
  simp only [hcoe]
  refine ⟨fun h ↦ ⟨L.symm y, fun x ↦ ?_, L.apply_symm_apply y⟩, ?_⟩
  · calc ∑ a ∈ A, ‖L.symm y - a‖
        = ∑ a ∈ A, ‖y - L a‖ := Finset.sum_congr rfl fun a _ ↦ by
          rw [← L.norm_map (L.symm y - a), map_sub, L.apply_symm_apply]
      _ ≤ ∑ a ∈ A, ‖L x - L a‖ := h (L x)
      _ = ∑ a ∈ A, ‖x - a‖ := Finset.sum_congr rfl fun a _ ↦ by rw [← map_sub, L.norm_map]
  · rintro ⟨x, hx, rfl⟩ z
    calc ∑ a ∈ A, ‖L x - L a‖
        = ∑ a ∈ A, ‖x - a‖ := Finset.sum_congr rfl fun a _ ↦ by rw [← map_sub, L.norm_map]
      _ ≤ ∑ a ∈ A, ‖L.symm z - a‖ := hx (L.symm z)
      _ = ∑ a ∈ A, ‖z - L a‖ := Finset.sum_congr rfl fun a _ ↦ by
          rw [← L.norm_map (L.symm z - a), map_sub, L.apply_symm_apply]

/-- Equivariance of `fermatTorricelliFinset` under `Finset.image` by `L : X ≃ₗᵢ[ℝ] Y`. -/
theorem fermatTorricelliFinset_image_linearIsometryEquiv [DecidableEq Y]
    (L : X ≃ₗᵢ[ℝ] Y) (A : Finset X) :
    fermatTorricelliFinset (A.image L) = L '' fermatTorricelliFinset A := by
  let f : X ↪ Y := L.toEquiv.toEmbedding
  have himg : A.image L = A.map f := (Finset.map_eq_image f A).symm
  rw [himg, fermatTorricelliFinset_map_linearIsometryEquiv]

end LinearIsometry
end SeminormedSpace
end InvariancesAndTopology

section ElementaryAndCompact

variable {X : Type*} [NormedAddCommGroup X]

private lemma two_mul_norm_sub_add_norm_sub_minimizer_iff {a b x : X} :
    (∀ y, 2 * ‖x - a‖ + ‖x - b‖ ≤ 2 * ‖y - a‖ + ‖y - b‖) ↔ x = a := by
  constructor
  · intro h
    have ha := h a
    rw [sub_self, norm_zero, mul_zero, zero_add] at ha
    have htri : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ :=
      calc ‖a - b‖ = ‖(a - x) + (x - b)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖a - x‖ + ‖x - b‖ := norm_add_le _ _
        _ = ‖x - a‖ + ‖x - b‖ := by rw [norm_sub_rev]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · intro hx; subst hx; intro y
    rw [sub_self, norm_zero, mul_zero, zero_add]
    have htri : ‖x - b‖ ≤ ‖y - x‖ + ‖y - b‖ :=
      calc ‖x - b‖ = ‖(x - y) + (y - b)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - y‖ + ‖y - b‖ := norm_add_le _ _
        _ = ‖y - x‖ + ‖y - b‖ := by rw [norm_sub_rev]
    linarith [norm_nonneg (y - x)]

/-- For a singleton-indexed family `p : ι → X` (`[Unique ι]`), `fermatTorricelliSet p` is
`{p default}`. -/
@[simp] theorem fermatTorricelliSet_unique {ι : Type*} [Fintype ι] [Unique ι] (p : ι → X) :
    fermatTorricelliSet p = {p default} := by
  ext x; simp only [mem_fermatTorricelliSet_iff, Fintype.sum_unique, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, by rintro rfl y; simp⟩
  have h0 := h (p default); rwa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h0

/-- The Fermat--Torricelli locus of a singleton finite set `{a}` is `{a}`. -/
@[simp] theorem fermatTorricelliFinset_singleton (a : X) :
    fermatTorricelliFinset ({a} : Finset X) = {a} := by
  ext x; simp only [mem_fermatTorricelliFinset_iff, Finset.sum_singleton, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, by rintro rfl y; simp⟩
  have h0 := h a; rwa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h0

/-- If `p : Fin 3 → X` has `p i = p j` for `i ≠ j`, then `fermatTorricelliSet p = {p i}`. -/
theorem fermatTorricelliSet_fin_three_of_eq {p : Fin 3 → X} {i j : Fin 3}
    (hij : i ≠ j) (hpij : p i = p j) : fermatTorricelliSet p = {p i} := by
  ext x; simp only [mem_fermatTorricelliSet_iff, Fin.sum_univ_three, Set.mem_singleton_iff]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpij ⊢
  · rw [← two_mul_norm_sub_add_norm_sub_minimizer_iff (a := p 0) (b := p 2)]; simp [← hpij, two_mul]
  · rw [← two_mul_norm_sub_add_norm_sub_minimizer_iff (a := p 0) (b := p 1)]; simp only [← hpij]
    exact forall_congr' fun _ ↦ by ring_nf
  · rw [← two_mul_norm_sub_add_norm_sub_minimizer_iff (a := p 1) (b := p 2)]; simp [hpij, two_mul]
  · rw [← two_mul_norm_sub_add_norm_sub_minimizer_iff (a := p 1) (b := p 0)]; simp only [← hpij]
    exact forall_congr' fun _ ↦ by ring_nf
  · rw [← two_mul_norm_sub_add_norm_sub_minimizer_iff (a := p 2) (b := p 1)]; simp only [hpij]
    exact forall_congr' fun _ ↦ by ring_nf
  · rw [← two_mul_norm_sub_add_norm_sub_minimizer_iff (a := p 2) (b := p 0)]; simp only [hpij]
    exact forall_congr' fun _ ↦ by ring_nf

/-- If `fermatTorricelliSet p` is not a subsingleton for `p : Fin 3 → X`, then `p` is injective. -/
theorem injective_of_not_subsingleton_fermatTorricelliSet_fin_three {p : Fin 3 → X}
    (h : ¬(fermatTorricelliSet p).Subsingleton) : Function.Injective p := by
  intro i j hpij; by_contra hij
  exact h (fermatTorricelliSet_fin_three_of_eq hij hpij ▸ Set.subsingleton_singleton)

section FiniteDimensional

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- In a finite-dimensional real normed space, `fermatTorricelliSet p` is compact for nonempty
finite `ι`. -/
theorem isCompact_fermatTorricelliSet {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → X) :
    IsCompact (fermatTorricelliSet p) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_fermatTorricelliSet p) (isBounded_fermatTorricelliSet p)

/-- In a finite-dimensional real normed space, `fermatTorricelliFinset A` is compact for nonempty
`A`. -/
theorem isCompact_fermatTorricelliFinset {A : Finset X} (hA : A.Nonempty) :
    IsCompact (fermatTorricelliFinset A) := by
  have : Nonempty A := hA.to_subtype; exact isCompact_fermatTorricelliSet _

/-- In a finite-dimensional real normed space, every finite family `p : ι → X` admits at least one
Fermat--Torricelli point. -/
theorem fermatTorricelliSet_nonempty {ι : Type*} [Fintype ι] (p : ι → X) :
    (fermatTorricelliSet p).Nonempty := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, by simp⟩
  · let R := fermatTorricelliObjective p (p i₀)
    let K := Metric.closedBall (p i₀) R
    have hp₀_mem : p i₀ ∈ K := Metric.mem_closedBall_self (fermatTorricelliObjective_nonneg p _)
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (p i₀) R).exists_isMinOn ⟨p i₀, hp₀_mem⟩
      (continuous_fermatTorricelliObjective p).continuousOn
    refine ⟨x₀, mem_fermatTorricelliSet_iff_objective.mpr fun y ↦ ?_⟩
    by_cases hy : y ∈ K
    · exact isMinOn_iff.mp hx₀ y hy
    · have hlt : R < ‖y - p i₀‖ := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm, not_le] using hy
      have hle_sum : ‖y - p i₀‖ ≤ fermatTorricelliObjective p y := by
        rw [fermatTorricelliObjective_apply]
        exact Finset.single_le_sum (f := fun i ↦ ‖y - p i‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
      exact (isMinOn_iff.mp hx₀ (p i₀) hp₀_mem).trans (hlt.le.trans hle_sum)

/-- In a finite-dimensional real normed space, `fermatTorricelliFinset A` is nonempty for every
`A : Finset X`. -/
theorem fermatTorricelliFinset_nonempty (A : Finset X) : (fermatTorricelliFinset A).Nonempty :=
  fermatTorricelliSet_nonempty _

end FiniteDimensional

end ElementaryAndCompact

/-! ### 3. Norming Functionals, Fermat Cones, and Durier--Michelot Theorems -/

section NormingAndCones

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous linear functional `φ : StrongDual ℝ X` is a *norming functional* for `x : X` if
`‖φ‖ = 1` and `φ x = ‖x‖`. -/
def IsNormingFunctional (φ : StrongDual ℝ X) (x : X) : Prop := ‖φ‖ = 1 ∧ φ x = ‖x‖

/-- Definitional expansion of `PaperLib.NormedSpace.IsNormingFunctional`. -/
theorem isNormingFunctional_def (φ : StrongDual ℝ X) (x : X) :
    IsNormingFunctional φ x = (‖φ‖ = 1 ∧ φ x = ‖x‖) := by rfl

/-- Characterization of `PaperLib.NormedSpace.IsNormingFunctional`. -/
@[grind =] theorem isNormingFunctional_iff {φ : StrongDual ℝ X} {x : X} :
    IsNormingFunctional φ x ↔ ‖φ‖ = 1 ∧ φ x = ‖x‖ := by rfl

/-- Any norming functional has operator norm `1`. -/
theorem IsNormingFunctional.norm_eq {φ : StrongDual ℝ X} {x : X} (h : IsNormingFunctional φ x) :
    ‖φ‖ = 1 := h.1

/-- Any norming functional for `x` evaluates to `‖x‖` at `x`. -/
theorem IsNormingFunctional.apply_eq {φ : StrongDual ℝ X} {x : X} (h : IsNormingFunctional φ x) :
    φ x = ‖x‖ := h.2

/-- Any norming functional satisfies `φ y ≤ ‖y‖` for every `y : X`. -/
theorem IsNormingFunctional.le_norm {φ : StrongDual ℝ X} {x : X} (h : IsNormingFunctional φ x)
    (y : X) : φ y ≤ ‖y‖ :=
  (le_abs_self (φ y)).trans ((φ.le_opNorm y).trans_eq (by rw [h.1, one_mul]))

/-- Negating the vector transfers the norming property to the negated functional. -/
theorem isNormingFunctional_neg_iff {φ : StrongDual ℝ X} {x : X} :
    IsNormingFunctional φ (-x) ↔ IsNormingFunctional (-φ) x := by
  simp [isNormingFunctional_iff, neg_eq_iff_eq_neg]

/-- Simultaneous negation of functional and vector preserves `IsNormingFunctional`. -/
@[grind =] theorem isNormingFunctional_neg_neg {φ : StrongDual ℝ X} {x : X} :
    IsNormingFunctional (-φ) (-x) ↔ IsNormingFunctional φ x := by simp [isNormingFunctional_iff]

/-- Scaling `x` by `r > 0` preserves `IsNormingFunctional φ`. -/
theorem isNormingFunctional_smul_pos_iff {φ : StrongDual ℝ X} {x : X} {r : ℝ} (hr : 0 < r) :
    IsNormingFunctional φ (r • x) ↔ IsNormingFunctional φ x := by
  simp only [isNormingFunctional_iff, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr.le, mul_eq_mul_left_iff, hr.ne', or_false]

/-- Hahn--Banach existence of a norming functional for any nonzero vector in a real normed space. -/
theorem exists_isNormingFunctional_of_ne_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} (hx : x ≠ 0) : ∃ φ : StrongDual ℝ Y, IsNormingFunctional φ x :=
  exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)

/-- The *Fermat cone* with apex `x : X` associated to `φ : StrongDual ℝ X`, consisting of all
`y : X` for which `φ (x - y) = ‖x - y‖`. -/
def fermatCone (x : X) (φ : StrongDual ℝ X) : Set X := {y | φ (x - y) = ‖x - y‖}

/-- Definitional expansion of `PaperLib.NormedSpace.fermatCone`. -/
theorem fermatCone_def (x : X) (φ : StrongDual ℝ X) :
    fermatCone x φ = {y | φ (x - y) = ‖x - y‖} := by rfl

/-- Membership characterization for `PaperLib.NormedSpace.fermatCone`. -/
@[simp, grind =] theorem mem_fermatCone_iff {x y : X} {φ : StrongDual ℝ X} :
    y ∈ fermatCone x φ ↔ φ (x - y) = ‖x - y‖ := by rfl

/-- Pointwise set-difference representation `fermatCone x φ = {x} - {a : X | φ a = ‖a‖}`. -/
theorem fermatCone_eq_sub (x : X) (φ : StrongDual ℝ X) :
    fermatCone x φ = ({x} : Set X) - {a : X | φ a = ‖a‖} := by
  ext y; simp only [mem_fermatCone_iff, Set.singleton_sub, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨x - y, h, sub_sub_cancel x y⟩,
    by rintro ⟨a, ha, rfl⟩; simpa [sub_sub_cancel] using ha⟩

/-- Every apex `x` belongs to its own Fermat cone `fermatCone x φ`. -/
theorem self_mem_fermatCone (x : X) (φ : StrongDual ℝ X) : x ∈ fermatCone x φ := by simp

/-- The origin belongs to `fermatCone x φ` if and only if `φ x = ‖x‖`. -/
theorem zero_mem_fermatCone_iff {x : X} {φ : StrongDual ℝ X} :
    0 ∈ fermatCone x φ ↔ φ x = ‖x‖ := by simp

/-- Every Fermat cone is norm-closed. -/
theorem isClosed_fermatCone (x : X) (φ : StrongDual ℝ X) : IsClosed (fermatCone x φ) :=
  isClosed_eq (φ.continuous.comp (continuous_const.sub continuous_id))
    (continuous_const.sub continuous_id).norm

/-- Whenever `‖φ‖ ≤ 1`, `fermatCone x φ` is convex. -/
theorem convex_fermatCone (x : X) {φ : StrongDual ℝ X} (hφ : ‖φ‖ ≤ 1) :
    Convex ℝ (fermatCone x φ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_fermatCone_iff] at hy₁ hy₂ ⊢
  have hsub : x - (a • y₁ + b • y₂) = a • (x - y₁) + b • (x - y₂) :=
    calc x - (a • y₁ + b • y₂) = (a + b) • x - (a • y₁ + b • y₂) := by rw [hab, one_smul]
      _ = a • (x - y₁) + b • (x - y₂) := by rw [add_smul, smul_sub, smul_sub, sub_add_sub_comm]
  rw [hsub]
  apply le_antisymm
  · calc φ (a • (x - y₁) + b • (x - y₂))
        ≤ |φ (a • (x - y₁) + b • (x - y₂))| := le_abs_self _
      _ ≤ ‖φ‖ * ‖a • (x - y₁) + b • (x - y₂)‖ := φ.le_opNorm _
      _ ≤ 1 * ‖a • (x - y₁) + b • (x - y₂)‖ :=
        mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ = ‖a • (x - y₁) + b • (x - y₂)‖ := one_mul _
  · calc ‖a • (x - y₁) + b • (x - y₂)‖
        ≤ ‖a • (x - y₁)‖ + ‖b • (x - y₂)‖ := norm_add_le _ _
      _ = a * ‖x - y₁‖ + b * ‖x - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * φ (x - y₁) + b * φ (x - y₂) := by rw [hy₁, hy₂]
      _ = φ (a • (x - y₁) + b • (x - y₂)) := by simp [map_add, map_smul]

/-- Membership characterization for a translated Fermat cone `fermatCone (x - c) φ`. -/
theorem mem_fermatCone_sub_iff {x y c : X} {φ : StrongDual ℝ X} :
    y ∈ fermatCone (x - c) φ ↔ y + c ∈ fermatCone x φ := by
  rw [mem_fermatCone_iff, mem_fermatCone_iff, sub_sub, add_comm c y]

/-- Translation identity `fermatCone (x - c) φ = (· - c) '' fermatCone x φ`. -/
theorem fermatCone_sub (x c : X) (φ : StrongDual ℝ X) :
    fermatCone (x - c) φ = (· - c) '' fermatCone x φ := by
  ext y; rw [mem_fermatCone_sub_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨y + c, h, add_sub_cancel_right y c⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩

private lemma fermatTorricelliObjective_eq_sum_apply_of_sum_eq_zero
    {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X} {φ : ι → StrongDual ℝ X}
    (hval : ∀ i, φ i (p i - x₀) = ‖p i - x₀‖) (hsum : ∑ i, φ i = 0) (y : X) :
    fermatTorricelliObjective p x₀ = ∑ i, φ i (p i - y) := by
  have hzero : ∑ i, φ i (x₀ - y) = 0 := by
    simpa [sum_apply] using DFunLike.congr_fun hsum (x₀ - y)
  calc fermatTorricelliObjective p x₀
      = ∑ i, ‖p i - x₀‖ := by simp [norm_sub_rev]
    _ = ∑ i, φ i (p i - x₀) := Finset.sum_congr rfl fun i _ ↦ (hval i).symm
    _ = ∑ i, φ i (p i - x₀) + ∑ i, φ i (x₀ - y) := by rw [hzero, add_zero]
    _ = ∑ i, (φ i (p i - x₀) + φ i (x₀ - y)) := Finset.sum_add_distrib.symm
    _ = ∑ i, φ i (p i - y) := Finset.sum_congr rfl fun i _ ↦ by rw [← map_add, sub_add_sub_cancel]

/-- Sufficiency of subdifferential equilibrium: if `‖φ i‖ ≤ 1`, `φ i (p i - x₀) = ‖p i - x₀‖`,
and `∑ i, φ i = 0`, then `x₀ ∈ fermatTorricelliSet p`. -/
theorem mem_fermatTorricelliSet_of_norming {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X}
    {φ : ι → StrongDual ℝ X} (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hval : ∀ i, φ i (p i - x₀) = ‖p i - x₀‖) (hsum : ∑ i, φ i = 0) :
    x₀ ∈ fermatTorricelliSet p := by
  rw [mem_fermatTorricelliSet_iff_objective]; intro y
  rw [fermatTorricelliObjective_eq_sum_apply_of_sum_eq_zero hval hsum y,
    fermatTorricelliObjective_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc φ i (p i - y) ≤ |φ i (p i - y)| := le_abs_self _
    _ ≤ ‖φ i‖ * ‖p i - y‖ := (φ i).le_opNorm _
    _ ≤ 1 * ‖p i - y‖ := mul_le_mul_of_nonneg_right (hφ i) (norm_nonneg _)
    _ = ‖y - p i‖ := by rw [one_mul, norm_sub_rev]

end NormingAndCones

section DurierMichelot

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Durier--Michelot Point Criterion**: in any real normed space `X`, a point `x₀ : X` distinct
from all anchors `p i` belongs to `fermatTorricelliSet p` if and only if there exist norming
functionals `φ i : StrongDual ℝ X` for `p i - x₀` whose sum vanishes (`∑ i, φ i = 0`). -/
theorem mem_fermatTorricelliSet_iff_exists_norming {ι : Type*} [Fintype ι]
    {p : ι → X} {x₀ : X} (hx₀ : ∀ i, x₀ ≠ p i) :
    x₀ ∈ fermatTorricelliSet p ↔
      ∃ φ : ι → StrongDual ℝ X,
        (∀ i, IsNormingFunctional (φ i) (p i - x₀)) ∧ ∑ i, φ i = 0 := by
  refine ⟨fun hmin ↦ ?_, fun ⟨φ, hφ, hsum⟩ ↦
    mem_fermatTorricelliSet_of_norming (fun i ↦ (hφ i).1.le) (fun i ↦ (hφ i).2) hsum⟩
  classical
  let Y := PiLp 1 (fun _ : ι ↦ X)
  let e : Y ≃L[ℝ] (ι → X) := PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ X)
  let diag : X →ₗ[ℝ] Y := e.symm.toLinearMap.comp (LinearMap.pi fun _ : ι ↦ LinearMap.id)
  let D : Submodule ℝ Y := LinearMap.range diag
  let v₀ : Y := e.symm (fun i ↦ p i - x₀)
  have hdist : Metric.infDist v₀ (D : Set Y) = ‖v₀‖ := by
    apply le_antisymm (by simpa using Metric.infDist_le_dist_of_mem (x := v₀) D.zero_mem)
    rw [Metric.le_infDist D.nonempty]
    rintro _ ⟨h, rfl⟩
    rw [dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    have hv₀ : ∑ i : ι, ‖v₀ i‖ = ∑ i : ι, ‖x₀ - p i‖ :=
      Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (p i) x₀
    have hvh : ∑ i : ι, ‖(v₀ - diag h) i‖ = ∑ i : ι, ‖(x₀ + h) - p i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖(p i - x₀) - h‖ = ‖(x₀ + h) - p i‖; rw [sub_sub, norm_sub_rev]
    rw [hv₀, hvh]; exact mem_fermatTorricelliSet_iff.mp hmin (x₀ + h)
  obtain ⟨Φ, hΦ_ker, hΦ_norm, hΦ_val⟩ := D.exists_dual_eq_infDist v₀
  rw [hdist] at hΦ_val
  let singleCLM (i : ι) : X →L[ℝ] Y :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ X) i)
  have hsingle_apply (i : ι) (x : X) : singleCLM i x = PiLp.single 1 i x := rfl
  let φ (i : ι) : StrongDual ℝ X := Φ.comp (singleCLM i)
  have hφ_le_one (i : ι) : ‖φ i‖ ≤ 1 := (φ i).opNorm_le_bound zero_le_one fun x ↦
    calc ‖Φ (singleCLM i x)‖ ≤ ‖Φ‖ * ‖singleCLM i x‖ := Φ.le_opNorm _
      _ ≤ 1 * ‖singleCLM i x‖ := mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg _)
      _ = 1 * ‖x‖ := by rw [hsingle_apply, PiLp.norm_single]
  have hφ_bound (i : ι) (x : X) : φ i x ≤ ‖x‖ :=
    (le_abs_self _).trans (((φ i).le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right (hφ_le_one i) (norm_nonneg x)))
  have hdecomp (f : ι → X) : ∑ i, singleCLM i (f i) = e.symm f := by
    apply e.injective; ext j; simp [map_sum, singleCLM, Pi.single_apply, Finset.sum_ite_eq]
  have hsum_eq : ∑ i, φ i (p i - x₀) = ∑ i, ‖p i - x₀‖ :=
    calc ∑ i, φ i (p i - x₀) = Φ (∑ i, singleCLM i (p i - x₀)) := by simp [φ, map_sum]
      _ = Φ v₀ := by rw [hdecomp]
      _ = ‖v₀‖ := hΦ_val
      _ = ∑ i, ‖p i - x₀‖ := PiLp.norm_eq_of_L1 v₀
  have hφ_eq (i : ι) : φ i (p i - x₀) = ‖p i - x₀‖ :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hφ_bound j (p j - x₀)).mp hsum_eq i (Finset.mem_univ i)
  refine ⟨φ, fun i ↦ ⟨le_antisymm (hφ_le_one i) ?_, hφ_eq i⟩, ?_⟩
  · have hpos : 0 < ‖p i - x₀‖ := norm_sub_pos_iff.mpr (hx₀ i).symm
    have hle := (φ i).le_opNorm (p i - x₀)
    rw [Real.norm_eq_abs, hφ_eq i, abs_of_pos hpos] at hle
    exact one_le_of_le_mul_right₀ hpos hle
  · ext x; simp only [sum_apply, zero_apply, φ, ContinuousLinearMap.comp_apply]
    rw [← map_sum, hdecomp (fun _ ↦ x)]; exact hΦ_ker (diag x) ⟨x, rfl⟩

/-- `Finset` version of the **Durier--Michelot Point Criterion**: for `A : Finset X` and `x₀ ∉ A`,
`x₀ ∈ fermatTorricelliFinset A` if and only if there exist norming functionals `φ a` for `a - x₀`
(`a ∈ A`) satisfying `∑ a ∈ A, φ a = 0`. -/
theorem mem_fermatTorricelliFinset_iff_exists_norming {A : Finset X} {x₀ : X} (hx₀ : x₀ ∉ A) :
    x₀ ∈ fermatTorricelliFinset A ↔
      ∃ φ : X → StrongDual ℝ X,
        (∀ a ∈ A, IsNormingFunctional (φ a) (a - x₀)) ∧ ∑ a ∈ A, φ a = 0 := by
  have hne : ∀ a : A, x₀ ≠ (a : X) := fun a h ↦ hx₀ (h ▸ a.property)
  rw [fermatTorricelliFinset_def, mem_fermatTorricelliSet_iff_exists_norming hne]
  constructor
  · rintro ⟨ψ, hψ, hsum⟩; classical
    refine ⟨fun x ↦ if hx : x ∈ A then ψ ⟨x, hx⟩ else 0, fun a ha ↦ by simpa [ha] using hψ ⟨a, ha⟩,
      ?_⟩
    rw [← Finset.sum_attach A]; simpa [Finset.univ_eq_attach] using hsum
  · rintro ⟨φ, hφ, hsum⟩
    exact ⟨fun a ↦ φ a, fun a ↦ hφ a a.property, by simpa [Finset.univ_eq_attach,
      Finset.sum_attach]⟩

/-- **Durier--Michelot Cone-Locus Theorem**: in any real normed space `X`, if
`x₀ ∈ fermatTorricelliSet p` and `φ : ι → StrongDual ℝ X` norms `p i - x₀` for each `i` with
`∑ i, φ i = 0`, then `fermatTorricelliSet p = ⋂ i, fermatCone (p i) (φ i)`. -/
theorem fermatTorricelliSet_eq_iInter_fermatCone {ι : Type*} [Fintype ι]
    {p : ι → X} {x₀ : X} {φ : ι → StrongDual ℝ X}
    (hx₀ : x₀ ∈ fermatTorricelliSet p)
    (hφ : ∀ i, IsNormingFunctional (φ i) (p i - x₀)) (hsum : ∑ i, φ i = 0) :
    fermatTorricelliSet p = ⋂ i, fermatCone (p i) (φ i) := by
  ext y; simp only [Set.mem_iInter, mem_fermatCone_iff]
  have hident := fermatTorricelliObjective_eq_sum_apply_of_sum_eq_zero (fun i ↦ (hφ i).2) hsum y
  constructor
  · intro hy i
    have hobj_eq : fermatTorricelliObjective p x₀ = fermatTorricelliObjective p y :=
      le_antisymm (mem_fermatTorricelliSet_iff_objective.mp hx₀ y)
        (mem_fermatTorricelliSet_iff_objective.mp hy x₀)
    have hsum_eq : ∑ j, φ j (p j - y) = ∑ j, ‖p j - y‖ := by
      rw [← hident, hobj_eq, fermatTorricelliObjective_apply]
      exact Finset.sum_congr rfl fun j _ ↦ norm_sub_rev y (p j)
    exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ (hφ j).le_norm (p j - y)).mp
      hsum_eq i (Finset.mem_univ i)
  · intro hy; rw [mem_fermatTorricelliSet_iff_objective]; intro z
    have hy_eq : fermatTorricelliObjective p y = fermatTorricelliObjective p x₀ := by
      rw [fermatTorricelliObjective_apply, hident]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev, hy i]
    rw [hy_eq]; exact mem_fermatTorricelliSet_iff_objective.mp hx₀ z

/-- Independence of the Durier--Michelot cone intersection from the choice of reference minimizer
and equilibrium norming family. -/
theorem iInter_fermatCone_eq_iInter_fermatCone {ι : Type*} [Fintype ι]
    {p : ι → X} {x₀ x₁ : X} {φ ψ : ι → StrongDual ℝ X}
    (hφ : ∀ i, IsNormingFunctional (φ i) (p i - x₀)) (hsumφ : ∑ i, φ i = 0)
    (hψ : ∀ i, IsNormingFunctional (ψ i) (p i - x₁)) (hsumψ : ∑ i, ψ i = 0) :
    (⋂ i, fermatCone (p i) (φ i)) = ⋂ i, fermatCone (p i) (ψ i) := by
  have hx₀ := mem_fermatTorricelliSet_of_norming (fun i ↦ (hφ i).1.le) (fun i ↦ (hφ i).2) hsumφ
  have hx₁ := mem_fermatTorricelliSet_of_norming (fun i ↦ (hψ i).1.le) (fun i ↦ (hψ i).2) hsumψ
  rw [← fermatTorricelliSet_eq_iInter_fermatCone hx₀ hφ hsumφ,
    ← fermatTorricelliSet_eq_iInter_fermatCone hx₁ hψ hsumψ]

/-- `Finset` version of the **Durier--Michelot Cone-Locus Theorem**: if
`x₀ ∈ fermatTorricelliFinset A` and `φ a` norms `a - x₀` for each `a ∈ A` with
`∑ a ∈ A, φ a = 0`, then `fermatTorricelliFinset A = ⋂ a ∈ A, fermatCone a (φ a)`. -/
theorem fermatTorricelliFinset_eq_biInter_fermatCone
    {A : Finset X} {x₀ : X} {φ : X → StrongDual ℝ X}
    (hx₀ : x₀ ∈ fermatTorricelliFinset A)
    (hφ : ∀ a ∈ A, IsNormingFunctional (φ a) (a - x₀)) (hsum : ∑ a ∈ A, φ a = 0) :
    fermatTorricelliFinset A = ⋂ a ∈ A, fermatCone a (φ a) := by
  have hsum' : ∑ a : A, φ a = 0 := by simpa [Finset.univ_eq_attach, Finset.sum_attach] using hsum
  rw [fermatTorricelliFinset_def,
    fermatTorricelliSet_eq_iInter_fermatCone hx₀ (fun a ↦ hφ a a.property) hsum']
  ext y; simp

end DurierMichelot

/-! ### 4. Collinear Configurations and Strict Convexity Sharpness -/

section OrderedLineDefs

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A finite tuple `p : Fin m → X` is *ordered along a line* if `p i = p₀ + t i • v` for some
`p₀ v : X` and monotone `t : Fin m → ℝ`. -/
def IsOrderedAlongLine {m : ℕ} (p : Fin m → X) : Prop :=
  ∃ (p₀ v : X) (t : Fin m → ℝ), Monotone t ∧ ∀ i, p i = p₀ + t i • v

/-- Definitional expansion of `PaperLib.NormedSpace.IsOrderedAlongLine`. -/
theorem isOrderedAlongLine_def {m : ℕ} (p : Fin m → X) :
    IsOrderedAlongLine p =
      ∃ (p₀ v : X) (t : Fin m → ℝ), Monotone t ∧ ∀ i, p i = p₀ + t i • v := by rfl

/-- Characterization of `PaperLib.NormedSpace.IsOrderedAlongLine`. -/
@[grind =] theorem isOrderedAlongLine_iff {m : ℕ} {p : Fin m → X} :
    IsOrderedAlongLine p ↔
      ∃ (p₀ v : X) (t : Fin m → ℝ), Monotone t ∧ ∀ i, p i = p₀ + t i • v := by rfl

/-- A finite tuple `p : Fin m → X` is *strictly ordered along a line* if `p i = p₀ + t i • v` for
some `p₀ : X`, `v ≠ 0`, and strictly increasing `t : Fin m → ℝ`. -/
def IsStrictlyOrderedAlongLine {m : ℕ} (p : Fin m → X) : Prop :=
  ∃ (p₀ v : X) (t : Fin m → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, p i = p₀ + t i • v

/-- Definitional expansion of `PaperLib.NormedSpace.IsStrictlyOrderedAlongLine`. -/
theorem isStrictlyOrderedAlongLine_def {m : ℕ} (p : Fin m → X) :
    IsStrictlyOrderedAlongLine p =
      ∃ (p₀ v : X) (t : Fin m → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, p i = p₀ + t i • v := by rfl

/-- Characterization of `PaperLib.NormedSpace.IsStrictlyOrderedAlongLine`. -/
@[grind =] theorem isStrictlyOrderedAlongLine_iff {m : ℕ} {p : Fin m → X} :
    IsStrictlyOrderedAlongLine p ↔
      ∃ (p₀ v : X) (t : Fin m → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, p i = p₀ + t i • v := by rfl

/-- Every strictly ordered collinear tuple is ordered along a line. -/
theorem IsStrictlyOrderedAlongLine.isOrderedAlongLine {m : ℕ} {p : Fin m → X}
    (hp : IsStrictlyOrderedAlongLine p) : IsOrderedAlongLine p := by
  obtain ⟨p₀, v, t, -, ht, hp_eq⟩ := hp; exact ⟨p₀, v, t, ht.monotone, hp_eq⟩

/-- Every strictly ordered collinear tuple is injective. -/
theorem IsStrictlyOrderedAlongLine.injective {m : ℕ} {p : Fin m → X}
    (hp : IsStrictlyOrderedAlongLine p) : Function.Injective p := by
  obtain ⟨p₀, v, t, hv, ht, hp_eq⟩ := hp; intro i j hij
  rw [hp_eq i, hp_eq j, add_right_inj, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hij
  exact ht.injective (sub_eq_zero.mp (hij.resolve_right hv))

/-- The range of any tuple ordered along a line is collinear over `ℝ`. -/
theorem IsOrderedAlongLine.collinear_range {m : ℕ} {p : Fin m → X}
    (hp : IsOrderedAlongLine p) : Collinear ℝ (Set.range p) := by
  obtain ⟨p₀, v, t, -, hp_eq⟩ := hp
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₀, v, ?_⟩; rintro _ ⟨i, rfl⟩; exact ⟨t i, by rw [hp_eq, vadd_eq_add, add_comm]⟩

end OrderedLineDefs

section CollinearTheorems

private lemma norm_sub_le_norm_sub_add_norm_sub {X : Type*} [SeminormedAddCommGroup X]
    (a b y : X) : ‖b - a‖ ≤ ‖y - a‖ + ‖y - b‖ :=
  calc ‖b - a‖ = ‖(b - y) + (y - a)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖b - y‖ + ‖y - a‖ := norm_add_le _ _
    _ = ‖y - a‖ + ‖y - b‖ := by rw [norm_sub_rev b y, add_comm]

private lemma two_mul_fermatTorricelliObjective_eq_sum_rev {X : Type*} [SeminormedAddCommGroup X]
    {m : ℕ} (p : Fin m → X) (x : X) :
    2 * fermatTorricelliObjective p x = ∑ i : Fin m, (‖x - p i‖ + ‖x - p (Fin.rev i)‖) := by
  rw [two_mul, fermatTorricelliObjective_apply, Finset.sum_add_distrib]
  congr 1; exact (Equiv.sum_comp Fin.revPerm fun i ↦ ‖x - p i‖).symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma add_smul_mem_segment {p₀ v : X} {s₁ s s₂ : ℝ} (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) :
    p₀ + s • v ∈ segment ℝ (p₀ + s₁ • v) (p₀ + s₂ • v) := by
  rw [mem_segment_iff_sameRay]
  have h1 : p₀ + s • v - (p₀ + s₁ • v) = (s - s₁) • v := by rw [add_sub_add_left_eq_sub, ← sub_smul]
  have h2 : p₀ + s₂ • v - (p₀ + s • v) = (s₂ - s) • v := by rw [add_sub_add_left_eq_sub, ← sub_smul]
  rw [h1, h2]
  exact (SameRay.rfl.nonneg_smul_left (sub_nonneg.mpr hs₁)).nonneg_smul_right (sub_nonneg.mpr hs₂)

private lemma norm_sub_add_norm_sub_of_mem_segment {a b z : X} (hz : z ∈ segment ℝ a b) :
    ‖z - a‖ + ‖z - b‖ = ‖b - a‖ := by
  rw [mem_segment_iff_sameRay] at hz
  have hadd := hz.norm_add
  rw [sub_add_sub_cancel', norm_sub_rev b z] at hadd; exact hadd.symm

/-- **Odd Collinear Fermat--Torricelli Theorem**: in any real normed space `X`, if
`p : Fin (2 * k + 1) → X` is ordered along a line, then `fermatTorricelliSet p = {p ⟨k, _⟩}`. -/
theorem fermatTorricelliSet_odd_collinear {k : ℕ} {p : Fin (2 * k + 1) → X}
    (hp : IsOrderedAlongLine p) : fermatTorricelliSet p = {p ⟨k, by omega⟩} := by
  obtain ⟨p₀, v, t, ht, hp_eq⟩ := hp
  let mid : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hmid_seg : ∀ i : Fin (2 * k + 1), p mid ∈ segment ℝ (p i) (p (Fin.rev i)) := fun i ↦ by
    rcases le_total i.val k with hik | hki
    · have hrev : k ≤ (Fin.rev i).val := by rw [Fin.val_rev]; omega
      rw [hp_eq mid, hp_eq i, hp_eq (Fin.rev i)]
      exact add_smul_mem_segment (ht (Fin.le_def.mpr hik)) (ht (Fin.le_def.mpr hrev))
    · have hrev : (Fin.rev i).val ≤ k := by rw [Fin.val_rev]; omega
      rw [segment_symm ℝ, hp_eq mid, hp_eq i, hp_eq (Fin.rev i)]
      exact add_smul_mem_segment (ht (Fin.le_def.mpr hrev)) (ht (Fin.le_def.mpr hki))
  have hpair_eq : ∀ i, ‖p mid - p i‖ + ‖p mid - p (Fin.rev i)‖ = ‖p (Fin.rev i) - p i‖ :=
    fun i ↦ norm_sub_add_norm_sub_of_mem_segment (hmid_seg i)
  have hpair_le : ∀ x i,
      ‖p mid - p i‖ + ‖p mid - p (Fin.rev i)‖ ≤ ‖x - p i‖ + ‖x - p (Fin.rev i)‖ := fun x i ↦
    (hpair_eq i).trans_le (norm_sub_le_norm_sub_add_norm_sub (p i) (p (Fin.rev i)) x)
  have hmid_min : p mid ∈ fermatTorricelliSet p := by
    rw [mem_fermatTorricelliSet_iff_objective]; intro y
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpair_le y i
    rw [← two_mul_fermatTorricelliObjective_eq_sum_rev,
      ← two_mul_fermatTorricelliObjective_eq_sum_rev] at hsum
    linarith
  ext x; simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, by rintro rfl; exact hmid_min⟩
  have hobj : 2 * fermatTorricelliObjective p (p mid) = 2 * fermatTorricelliObjective p x := by
    linarith [mem_fermatTorricelliSet_iff_objective.mp hmid_min x,
      mem_fermatTorricelliSet_iff_objective.mp hx (p mid)]
  rw [two_mul_fermatTorricelliObjective_eq_sum_rev,
    two_mul_fermatTorricelliObjective_eq_sum_rev] at hobj
  have heq_mid := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hpair_le x i).mp
    hobj mid (Finset.mem_univ mid)
  have hrev_mid : Fin.rev mid = mid := by ext; simp [mid, Fin.val_rev]; omega
  rw [hrev_mid, sub_self, norm_zero, add_zero] at heq_mid
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (x - p mid)]))

private lemma median_segment_subset_pair_segment {k : ℕ} (hk : 0 < k)
    {p₀ v : X} {t : Fin (2 * k) → ℝ} (ht : Monotone t) {p : Fin (2 * k) → X}
    (hp_eq : ∀ i, p i = p₀ + t i • v) (i : Fin (2 * k)) :
    segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) ⊆ segment ℝ (p i) (p (Fin.rev i)) := by
  let m₁ : Fin (2 * k) := ⟨k - 1, by omega⟩
  let m₂ : Fin (2 * k) := ⟨k, by omega⟩
  have hm₁₂ : t m₁ ≤ t m₂ := ht (Fin.le_def.mpr (by dsimp [m₁, m₂]; omega))
  rcases le_or_gt i.val (k - 1) with hi | hi
  · have hrev : k ≤ (Fin.rev i).val := by rw [Fin.val_rev]; omega
    refine (convex_segment (p i) (p (Fin.rev i))).segment_subset ?_ ?_
    · rw [hp_eq m₁, hp_eq i, hp_eq (Fin.rev i)]
      exact add_smul_mem_segment (ht (Fin.le_def.mpr hi)) (hm₁₂.trans (ht (Fin.le_def.mpr hrev)))
    · rw [hp_eq m₂, hp_eq i, hp_eq (Fin.rev i)]
      exact add_smul_mem_segment ((ht (Fin.le_def.mpr hi)).trans hm₁₂) (ht (Fin.le_def.mpr hrev))
  · have hki : k ≤ i.val := by omega
    have hrev : (Fin.rev i).val ≤ k - 1 := by rw [Fin.val_rev]; omega
    rw [segment_symm ℝ (p i) (p (Fin.rev i))]
    refine (convex_segment (p (Fin.rev i)) (p i)).segment_subset ?_ ?_
    · rw [hp_eq m₁, hp_eq (Fin.rev i), hp_eq i]
      exact add_smul_mem_segment (ht (Fin.le_def.mpr hrev)) (hm₁₂.trans (ht (Fin.le_def.mpr hki)))
    · rw [hp_eq m₂, hp_eq (Fin.rev i), hp_eq i]
      exact add_smul_mem_segment ((ht (Fin.le_def.mpr hrev)).trans hm₁₂) (ht (Fin.le_def.mpr hki))

/-- **Even Collinear Median-Segment Inclusion**: in any real normed space `X`, if `0 < k` and
`p : Fin (2 * k) → X` is ordered along a line, then
`segment ℝ (p ⟨k - 1, _⟩) (p ⟨k, _⟩) ⊆ fermatTorricelliSet p`. -/
theorem segment_subset_fermatTorricelliSet_even_collinear {k : ℕ} {p : Fin (2 * k) → X}
    (hp : IsOrderedAlongLine p) (hk : 0 < k) :
    segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) ⊆ fermatTorricelliSet p := by
  obtain ⟨p₀, v, t, ht, hp_eq⟩ := hp
  intro z hz; rw [mem_fermatTorricelliSet_iff_objective]; intro y
  have hle : ∀ i : Fin (2 * k),
      ‖z - p i‖ + ‖z - p (Fin.rev i)‖ ≤ ‖y - p i‖ + ‖y - p (Fin.rev i)‖ := fun i ↦ by
    rw [norm_sub_add_norm_sub_of_mem_segment
      (median_segment_subset_pair_segment hk ht hp_eq i hz)]
    exact norm_sub_le_norm_sub_add_norm_sub (p i) (p (Fin.rev i)) y
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [← two_mul_fermatTorricelliObjective_eq_sum_rev,
    ← two_mul_fermatTorricelliObjective_eq_sum_rev] at hsum
  linarith

private lemma norm_sub_middle_pair_eq_of_mem_even_collinear {k : ℕ} (hk : 0 < k)
    {p₀ v : X} {t : Fin (2 * k) → ℝ} (ht : Monotone t) {p : Fin (2 * k) → X}
    (hp_eq : ∀ i, p i = p₀ + t i • v) {x : X} (hx : x ∈ fermatTorricelliSet p) :
    ‖x - p ⟨k - 1, by omega⟩‖ + ‖x - p ⟨k, by omega⟩‖ =
      ‖p ⟨k, by omega⟩ - p ⟨k - 1, by omega⟩‖ := by
  let m₁ : Fin (2 * k) := ⟨k - 1, by omega⟩
  let m₂ : Fin (2 * k) := ⟨k, by omega⟩
  have hm₁_seg : p m₁ ∈ segment ℝ (p m₁) (p m₂) := left_mem_segment ℝ (p m₁) (p m₂)
  have hm₁_ft : p m₁ ∈ fermatTorricelliSet p :=
    segment_subset_fermatTorricelliSet_even_collinear ⟨p₀, v, t, ht, hp_eq⟩ hk hm₁_seg
  have hpair_eq : ∀ i, ‖p m₁ - p i‖ + ‖p m₁ - p (Fin.rev i)‖ = ‖p (Fin.rev i) - p i‖ := fun i ↦
    norm_sub_add_norm_sub_of_mem_segment (median_segment_subset_pair_segment hk ht hp_eq i hm₁_seg)
  have hpair_le : ∀ i, ‖p m₁ - p i‖ + ‖p m₁ - p (Fin.rev i)‖ ≤ ‖x - p i‖ + ‖x - p (Fin.rev i)‖ :=
    fun i ↦ (hpair_eq i).trans_le (norm_sub_le_norm_sub_add_norm_sub (p i) (p (Fin.rev i)) x)
  have hobj : 2 * fermatTorricelliObjective p (p m₁) = 2 * fermatTorricelliObjective p x := by
    linarith [mem_fermatTorricelliSet_iff_objective.mp hm₁_ft x,
      mem_fermatTorricelliSet_iff_objective.mp hx (p m₁)]
  rw [two_mul_fermatTorricelliObjective_eq_sum_rev,
    two_mul_fermatTorricelliObjective_eq_sum_rev] at hobj
  have heq_m₁ := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hpair_le i).mp
    hobj m₁ (Finset.mem_univ m₁)
  have hrev_m₁ : Fin.rev m₁ = m₂ := by ext; simp [m₁, m₂, Fin.val_rev]; omega
  rw [hpair_eq m₁, hrev_m₁] at heq_m₁; exact heq_m₁.symm

/-- **Even Collinear Line-Intersection Theorem**: in any real normed space `X`, if `v ≠ 0`, `t` is
monotone, `0 < k`, and `p i = p₀ + t i • v`, then the intersection of `fermatTorricelliSet p` with
`{p₀ + s • v | s : ℝ}` equals `segment ℝ (p ⟨k - 1, _⟩) (p ⟨k, _⟩)`. -/
theorem fermatTorricelliSet_inter_line_even_collinear {k : ℕ} {p₀ v : X} {t : Fin (2 * k) → ℝ}
    {p : Fin (2 * k) → X} (hv : v ≠ 0) (ht : Monotone t) (hk : 0 < k)
    (hp_eq : ∀ i, p i = p₀ + t i • v) :
    fermatTorricelliSet p ∩ {x | ∃ s : ℝ, x = p₀ + s • v} =
      segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) := by
  let m₁ : Fin (2 * k) := ⟨k - 1, by omega⟩
  let m₂ : Fin (2 * k) := ⟨k, by omega⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx, s, rfl⟩
    have hmid := norm_sub_middle_pair_eq_of_mem_even_collinear hk ht hp_eq hx
    change ‖p₀ + s • v - p m₁‖ + ‖p₀ + s • v - p m₂‖ = ‖p m₂ - p m₁‖ at hmid
    rw [hp_eq m₁, hp_eq m₂, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul, ← sub_smul, norm_smul, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul] at hmid
    have habs : |s - t m₁| + |s - t m₂| = |t m₂ - t m₁| :=
      mul_right_cancel₀ (norm_pos_iff.mpr hv).ne' hmid
    have hm₁₂ : t m₁ ≤ t m₂ := ht (Fin.le_def.mpr (by dsimp [m₁, m₂]; omega))
    rw [abs_of_nonneg (sub_nonneg.mpr hm₁₂)] at habs
    have hs₁ : t m₁ ≤ s := by
      by_contra hlt; push Not at hlt
      rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr (hlt.trans_le hm₁₂))] at habs
      linarith
    have hs₂ : s ≤ t m₂ := by
      by_contra hgt; push Not at hgt
      rw [abs_of_pos (sub_pos.mpr (hm₁₂.trans_lt hgt)), abs_of_pos (sub_pos.mpr hgt)] at habs
      linarith
    rw [hp_eq m₁, hp_eq m₂]; exact add_smul_mem_segment hs₁ hs₂
  · intro x hx
    refine ⟨segment_subset_fermatTorricelliSet_even_collinear ⟨p₀, v, t, ht, hp_eq⟩ hk hx, ?_⟩
    rw [segment_eq_image] at hx; rcases hx with ⟨θ, -, rfl⟩
    refine ⟨(1 - θ) * t m₁ + θ * t m₂, ?_⟩; dsimp only
    rw [hp_eq m₁, hp_eq m₂, smul_add, smul_add, smul_smul, smul_smul, add_smul]
    have h1 : (1 - θ) • p₀ + θ • p₀ = p₀ := by rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - θ) • p₀ + ((1 - θ) * t m₁) • v + (θ • p₀ + (θ * t m₂) • v)
        = ((1 - θ) • p₀ + θ • p₀) + (((1 - θ) * t m₁) • v + (θ * t m₂) • v) := by abel
      _ = p₀ + (((1 - θ) * t m₁) • v + (θ * t m₂) • v) := by rw [h1]

/-- **Even Collinear Fermat--Torricelli Theorem in Strictly Convex Spaces**: if `X` is a strictly
convex real normed space, `0 < k`, and `p : Fin (2 * k) → X` is ordered along a line, then
`fermatTorricelliSet p` equals `segment ℝ (p ⟨k - 1, _⟩) (p ⟨k, _⟩)`. -/
theorem fermatTorricelliSet_even_collinear_of_strictConvexSpace [StrictConvexSpace ℝ X]
    {k : ℕ} {p : Fin (2 * k) → X} (hp : IsOrderedAlongLine p) (hk : 0 < k) :
    fermatTorricelliSet p = segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) := by
  apply Set.Subset.antisymm _ (segment_subset_fermatTorricelliSet_even_collinear hp hk)
  obtain ⟨p₀, v, t, ht, hp_eq⟩ := hp; intro x hx
  have hmid := norm_sub_middle_pair_eq_of_mem_even_collinear hk ht hp_eq hx
  rw [mem_segment_iff_sameRay, sameRay_iff_norm_add, sub_add_sub_cancel',
    norm_sub_rev (p ⟨k, by omega⟩) x]
  exact hmid.symm

/-- **Sharpness of Strict Convexity**: on `Fin 2 → ℝ` equipped with the supremum norm, the two-point
configuration `p 0 = ![0, -1]`, `p 1 = ![0, 1]` is strictly ordered along a line, yet `![1, 0]`
belongs to `fermatTorricelliSet p \ segment ℝ (p 0) (p 1)`, so
`fermatTorricelliSet p ≠ segment ℝ (p 0) (p 1)`. -/
theorem exists_not_fermatTorricelliSet_eq_segment_fin_two :
    ∃ p : Fin 2 → (Fin 2 → ℝ),
      p 0 = ![0, -1] ∧ p 1 = ![0, 1] ∧ IsStrictlyOrderedAlongLine p ∧
      (![1, 0] : Fin 2 → ℝ) ∈ fermatTorricelliSet p \ segment ℝ (p 0) (p 1) ∧
      fermatTorricelliSet p ≠ segment ℝ (p 0) (p 1) := by
  let p : Fin 2 → (Fin 2 → ℝ) := fun i ↦ if i = 0 then ![0, -1] else ![0, 1]
  have hp0 : p 0 = ![0, -1] := rfl
  have hp1 : p 1 = ![0, 1] := by simp [p]
  have hstrict : IsStrictlyOrderedAlongLine p := ⟨![0, 0], ![0, 1], ![-1, 1],
    fun hv ↦ by have h1 := congr_fun hv 1; norm_num at h1,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> ext j <;> fin_cases j <;> norm_num [p]⟩
  let w : Fin 2 → ℝ := ![1, 0]
  have hw_ft : w ∈ fermatTorricelliSet p := by
    rw [mem_fermatTorricelliSet_iff]; intro y
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0, hp1]
    have hw0 : ‖w - ![0, -1]‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; fin_cases j <;> norm_num [w]
    have hw1 : ‖w - ![0, 1]‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; fin_cases j <;> norm_num [w]
    have hy0 : |y 1 + 1| ≤ ‖y - ![0, -1]‖ := by
      have h := norm_le_pi_norm (y - ![0, -1]) 1
      rwa [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_neg_eq_add,
        Real.norm_eq_abs] at h
    have hy1 : |y 1 - 1| ≤ ‖y - ![0, 1]‖ := by
      have h := norm_le_pi_norm (y - ![0, 1]) 1
      rwa [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] at h
    have h1 : y 1 + 1 ≤ |y 1 + 1| := le_abs_self _
    have h2 : 1 - y 1 ≤ |y 1 - 1| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  have hw_not_seg : w ∉ segment ℝ (p 0) (p 1) := by
    rw [hp0, hp1, segment_eq_image]; rintro ⟨θ, -, hθ⟩
    have h0 := congr_fun hθ 0; norm_num [w] at h0
  exact ⟨p, hp0, hp1, hstrict, ⟨hw_ft, hw_not_seg⟩, fun heq ↦ hw_not_seg (heq ▸ hw_ft)⟩

end CollinearTheorems

end PaperLib.NormedSpace
