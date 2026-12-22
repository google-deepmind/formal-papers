module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Multivariate Tensor-Product Chebyshev Interpolation on Axis-Aligned Boxes

This module develops axis-aligned hyperrectangles and geometric cluster admissibility in Euclidean
space $\mathbb{R}^n$, establishes explicit linear Lebesgue stability for univariate first-kind
Chebyshev-zero Lagrange interpolation on $[-1, 1]$, constructs multivariate tensor-product
Chebyshev interpolation on axis-aligned boxes, and proves the multivariate Bernstein-ellipse
convergence theorem by coordinatewise telescoping.

1. **Axis-aligned boxes and geometric admissibility**:
   We define `NumericalAnalysis.AxisBox n` (hyperrectangles $\prod_{r=1}^n [a_r, b_r]$ in
   $\mathbb{R}^n$), establish compactness, boundedness, and the exact diameter formula
   $\mathrm{diam}(B) = 2 \|h_B\|_2$ (where $h_B = (b - a) / 2$), define the Euclidean set distance
   `NumericalAnalysis.boxDist`, and define the $\eta$-admissibility condition
   `NumericalAnalysis.IsAdmissibleBoxes Bt Bs η` requiring
   $\Delta = \mathrm{dist}(B_t, B_s) > 0$ and
   $\max(\mathrm{diam}(B_t), \mathrm{diam}(B_s)) \le \eta \Delta$.
2. **Univariate Chebyshev-zero Lebesgue stability and multivariate tensor-product interpolation**:
   Using discrete Chebyshev orthogonality from `Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode`,
   we prove the explicit Chebyshev-zero Lagrange basis representation
   $$
     \ell_j(t) = \frac{1}{m + 1}\!\left(1 + 2 \sum_{k=1}^{m} T_k(x_j)\,T_k(t)\right)
   $$
   and deduce the uniform operator-norm bound
   `NumericalAnalysis.norm_chebyshevZeroProjector_le` ($\|L_m^{\mathrm{Cheb}}\| \le 2(m + 1)$).
   Transporting the 1D Chebyshev zero nodes and Lagrange basis to each coordinate interval
   $[a_r, b_r]$ via `boxFromRef` and `boxToRef`, we construct `tensorChebyshevNode`,
   `tensorChebyshevBasis`, `tensorChebyshevInterp`, and `tensorChebyshevKernelInterp`, establish
   exact nodal interpolation and finite-rank separability, and prove the multivariate
   Bernstein-ellipse convergence theorem `NumericalAnalysis.abs_sub_tensorChebyshevInterp_le` by
   coordinatewise telescoping.

## Main declarations

* `NumericalAnalysis.AxisBox`, `NumericalAnalysis.AxisBox.toSet`,
  `NumericalAnalysis.AxisBox.center`, `NumericalAnalysis.AxisBox.halfWidth`,
  `NumericalAnalysis.AxisBox.nonempty`, `NumericalAnalysis.AxisBox.isCompact`,
  `NumericalAnalysis.AxisBox.isBounded`, `NumericalAnalysis.AxisBox.diam_eq`,
  `NumericalAnalysis.AxisBox.upper_sub_lower_le_diam`.
* `NumericalAnalysis.boxDist`, `NumericalAnalysis.boxDist_def`,
  `NumericalAnalysis.boxDist_nonneg`, `NumericalAnalysis.boxDist_le_norm`,
  `NumericalAnalysis.le_boxDist`, `NumericalAnalysis.boxDist_symm`.
* `NumericalAnalysis.IsAdmissibleBoxes`, `NumericalAnalysis.isAdmissibleBoxes_def`,
  `NumericalAnalysis.isAdmissibleBoxes_iff`.
* `NumericalAnalysis.abs_eval_lagrange_basis_chebyshevZeroNode_le_two`,
  `NumericalAnalysis.norm_chebyshevZeroProjector_le`,
  `NumericalAnalysis.boxFromRef`, `NumericalAnalysis.boxToRef`,
  `NumericalAnalysis.chebyshevZeroNodeFin`, `NumericalAnalysis.chebyshevZeroBasisFin`,
  `NumericalAnalysis.tensorChebyshevNode`, `NumericalAnalysis.tensorChebyshevBasis`,
  `NumericalAnalysis.tensorChebyshevInterp`, `NumericalAnalysis.tensorChebyshevKernelInterp`,
  `NumericalAnalysis.tensorChebyshevInterp_apply_node`,
  `NumericalAnalysis.tensorChebyshevKernelInterp_eq_sum`,
  `NumericalAnalysis.updateCoord`, `NumericalAnalysis.abs_sub_tensorChebyshevInterp_le`.

## References

* Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, *Space-Fractional Diffusion with
  Variable Order and Diffusivity: Discretization and Direct Solution Strategies*,
  arXiv:2108.12772 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Axis-aligned boxes, set distance, and cluster admissibility -/

/-- An axis-aligned compact hyperrectangle $\prod_{r=1}^n [a_r, b_r] \subset \mathbb{R}^n$
specified by coordinate lower bounds `lower` and upper bounds `upper` satisfying
`lower r ≤ upper r` for every coordinate `r : Fin n`. -/
@[ext]
structure AxisBox (n : ℕ) where
  /-- Lower coordinate bounds $a_r$ of the axis-aligned box. -/
  lower : Fin n → ℝ
  /-- Upper coordinate bounds $b_r$ of the axis-aligned box. -/
  upper : Fin n → ℝ
  /-- Coordinatewise ordering $a_r \le b_r$. -/
  lower_le : ∀ r, lower r ≤ upper r

namespace AxisBox

variable {n : ℕ}

/-- The subset of `EuclideanSpace ℝ (Fin n)` enclosed by an axis-aligned box `B`. -/
def toSet (B : AxisBox n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ r, B.lower r ≤ x r ∧ x r ≤ B.upper r}

/-- Definitional characterization of `AxisBox.toSet`. -/
theorem toSet_def (B : AxisBox n) :
    B.toSet = {x | ∀ r, B.lower r ≤ x r ∧ x r ≤ B.upper r} := rfl

@[simp, grind =]
theorem mem_toSet_iff {B : AxisBox n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ B.toSet ↔ ∀ r, B.lower r ≤ x r ∧ x r ≤ B.upper r := Iff.rfl

/-- The geometric center $\frac{1}{2}(a + b) \in \mathbb{R}^n$ of an axis-aligned box `B`. -/
noncomputable def center (B : AxisBox n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r ↦ (B.lower r + B.upper r) / 2

/-- Definitional formula for `AxisBox.center`. -/
theorem center_def (B : AxisBox n) :
    B.center = WithLp.toLp 2 fun r ↦ (B.lower r + B.upper r) / 2 := rfl

@[simp, grind =]
theorem center_apply (B : AxisBox n) (r : Fin n) : B.center r = (B.lower r + B.upper r) / 2 := rfl

/-- The half-width vector $\frac{1}{2}(b - a) \in \mathbb{R}^n$ of an axis-aligned box `B`. -/
noncomputable def halfWidth (B : AxisBox n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r ↦ (B.upper r - B.lower r) / 2

/-- Definitional formula for `AxisBox.halfWidth`. -/
theorem halfWidth_def (B : AxisBox n) :
    B.halfWidth = WithLp.toLp 2 fun r ↦ (B.upper r - B.lower r) / 2 := rfl

@[simp, grind =]
theorem halfWidth_apply (B : AxisBox n) (r : Fin n) :
    B.halfWidth r = (B.upper r - B.lower r) / 2 := rfl

/-- Every coordinate of `AxisBox.halfWidth` is nonnegative. -/
theorem halfWidth_nonneg (B : AxisBox n) (r : Fin n) : 0 ≤ B.halfWidth r := by
  rw [halfWidth_apply]; linarith [B.lower_le r]

/-- The lower corner `WithLp.toLp 2 B.lower` belongs to `B.toSet`. -/
theorem lower_mem_toSet (B : AxisBox n) : WithLp.toLp 2 B.lower ∈ B.toSet := fun r ↦
  ⟨le_rfl, B.lower_le r⟩

/-- The upper corner `WithLp.toLp 2 B.upper` belongs to `B.toSet`. -/
theorem upper_mem_toSet (B : AxisBox n) : WithLp.toLp 2 B.upper ∈ B.toSet := fun r ↦
  ⟨B.lower_le r, le_rfl⟩

/-- The center of an axis-aligned box belongs to `B.toSet`. -/
theorem center_mem_toSet (B : AxisBox n) : B.center ∈ B.toSet := fun r ↦ by
  rw [center_apply]; constructor <;> linarith [B.lower_le r]

/-- Every axis-aligned box is nonempty. -/
theorem nonempty (B : AxisBox n) : B.toSet.Nonempty := ⟨B.center, B.center_mem_toSet⟩

/-- Every axis-aligned box is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact (B : AxisBox n) : IsCompact B.toSet := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hpi : IsCompact (Set.univ.pi fun r : Fin n ↦ Set.Icc (B.lower r) (B.upper r)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hEq : B.toSet = e.symm '' (Set.univ.pi fun r : Fin n ↦ Set.Icc (B.lower r) (B.upper r)) := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, fun r _ ↦ hx r, e.symm_apply_apply x⟩,
      fun ⟨_, hy, hx⟩ r ↦ hx ▸ hy r trivial⟩
  rw [hEq]; exact hpi.image e.symm.continuous

/-- Every axis-aligned box is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded (B : AxisBox n) : Bornology.IsBounded B.toSet := B.isCompact.isBounded

/-- The Euclidean diameter of an axis-aligned box equals $2 \|h_B\|_2$, i.e., the Euclidean
distance between its opposite corners `lower` and `upper`. -/
theorem diam_eq (B : AxisBox n) : Metric.diam B.toSet = 2 * ‖B.halfWidth‖ := by
  have hnn : 0 ≤ 2 * ‖B.halfWidth‖ := mul_nonneg zero_le_two (norm_nonneg _)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hnn fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hnn, mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hdiff : |(x - y) r| ≤ B.upper r - B.lower r := by
      rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [hx r, hy r]
    have hsq : ((x - y) r) ^ 2 ≤ (B.upper r - B.lower r) ^ 2 := by
      rw [← sq_abs ((x - y) r)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hrhs : (2 : ℝ) ^ 2 * (B.halfWidth r) ^ 2 = (B.upper r - B.lower r) ^ 2 := by
      rw [halfWidth_apply]; ring
    linarith
  · have hdist : dist (WithLp.toLp 2 B.upper) (WithLp.toLp 2 B.lower) = 2 * ‖B.halfWidth‖ := by
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hnn, mul_pow,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PiLp.sub_apply, halfWidth_apply]
      change (B.upper r - B.lower r) ^ 2 = 2 ^ 2 * ((B.upper r - B.lower r) / 2) ^ 2
      ring
    exact hdist ▸ Metric.dist_le_diam_of_mem B.isBounded B.upper_mem_toSet B.lower_mem_toSet

/-- Coordinatewise width bound: every coordinate side length `B.upper r - B.lower r` is bounded
above by `Metric.diam B.toSet`. -/
theorem upper_sub_lower_le_diam (B : AxisBox n) (r : Fin n) :
    B.upper r - B.lower r ≤ Metric.diam B.toSet := by
  rw [B.diam_eq]
  have h1 : 0 ≤ B.upper r - B.lower r := sub_nonneg.mpr (B.lower_le r)
  have h2 : 0 ≤ 2 * ‖B.halfWidth‖ := mul_nonneg zero_le_two (norm_nonneg _)
  rw [← sq_le_sq₀ h1 h2, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hsingle := Finset.single_le_sum (f := fun i : Fin n ↦ (2 : ℝ) ^ 2 * (B.halfWidth i) ^ 2)
    (fun i _ ↦ by positivity) (Finset.mem_univ r)
  have heq : (2 : ℝ) ^ 2 * (B.halfWidth r) ^ 2 = (B.upper r - B.lower r) ^ 2 := by
    rw [halfWidth_apply]; ring
  linarith

end AxisBox

/-- Euclidean separation distance $\mathrm{dist}(s, t) = \inf \{\|x - y\| : x \in s,\, y \in t\}$
between two subsets $s, t \subseteq \mathbb{R}^n$. -/
noncomputable def boxDist {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ s, ∃ y ∈ t, d = ‖x - y‖}

/-- Definitional formula for `NumericalAnalysis.boxDist`. -/
theorem boxDist_def {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n))) :
    boxDist s t = sInf {d : ℝ | ∃ x ∈ s, ∃ y ∈ t, d = ‖x - y‖} := rfl

/-- `NumericalAnalysis.boxDist` is always nonnegative (including on empty sets via `sInf ∅ = 0`). -/
theorem boxDist_nonneg {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ boxDist s t :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ norm_nonneg _

/-- For any points `x ∈ s` and `y ∈ t`, `boxDist s t ≤ ‖x - y‖`. -/
theorem boxDist_le_norm {n : ℕ} {s t : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ t) : boxDist s t ≤ ‖x - y‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨x, hx, y, hy, rfl⟩

/-- Lower bound criterion for `NumericalAnalysis.boxDist`: if `s` and `t` are nonempty and every
pair `x ∈ s, y ∈ t` satisfies `c ≤ ‖x - y‖`, then `c ≤ boxDist s t`. -/
theorem le_boxDist {n : ℕ} {s t : Set (EuclideanSpace ℝ (Fin n))} (hs : s.Nonempty)
    (ht : t.Nonempty) {c : ℝ} (hc : ∀ x ∈ s, ∀ y ∈ t, c ≤ ‖x - y‖) : c ≤ boxDist s t := by
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨y₀, hy₀⟩ := ht
  exact le_csInf ⟨‖x₀ - y₀‖, x₀, hx₀, y₀, hy₀, rfl⟩ fun _ ⟨x, hx, y, hy, h⟩ ↦ h ▸ hc x hx y hy

/-- Symmetry of `NumericalAnalysis.boxDist`. -/
theorem boxDist_symm {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n))) :
    boxDist s t = boxDist t s := by
  rw [boxDist_def, boxDist_def]
  congr 1; ext d
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h.trans (norm_sub_rev x y)⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h.trans (norm_sub_rev y x)⟩⟩

/-- Standard hierarchical-matrix $\eta$-admissibility condition for a pair of axis-aligned boxes
$B_t, B_s \subset \mathbb{R}^n$: their separation $\Delta = \mathrm{boxDist}(B_t, B_s)$ is strictly
positive and $\max(\mathrm{diam}(B_t), \mathrm{diam}(B_s)) \le \eta\,\Delta$. -/
def IsAdmissibleBoxes {n : ℕ} (Bt Bs : AxisBox n) (η : ℝ) : Prop :=
  0 < boxDist Bt.toSet Bs.toSet ∧
    max (Metric.diam Bt.toSet) (Metric.diam Bs.toSet) ≤ η * boxDist Bt.toSet Bs.toSet

/-- Definitional unfolding of `NumericalAnalysis.IsAdmissibleBoxes`. -/
theorem isAdmissibleBoxes_def {n : ℕ} (Bt Bs : AxisBox n) (η : ℝ) :
    IsAdmissibleBoxes Bt Bs η ↔
      0 < boxDist Bt.toSet Bs.toSet ∧
        max (Metric.diam Bt.toSet) (Metric.diam Bs.toSet) ≤ η * boxDist Bt.toSet Bs.toSet :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissibleBoxes_iff {n : ℕ} {Bt Bs : AxisBox n} {η : ℝ} :
    IsAdmissibleBoxes Bt Bs η ↔
      0 < boxDist Bt.toSet Bs.toSet ∧
        Metric.diam Bt.toSet ≤ η * boxDist Bt.toSet Bs.toSet ∧
        Metric.diam Bs.toSet ≤ η * boxDist Bt.toSet Bs.toSet := by
  rw [isAdmissibleBoxes_def, max_le_iff]

/-! ### 2. Univariate Chebyshev-zero Lebesgue bound and multivariate tensor interpolation -/

private lemma sum_eval_T_mul_T_chebyshevZeroNode (m : ℕ) {p q : ℕ} (hp : p ≤ m) (hq : q ≤ m) :
    ∑ j : Fin (m + 1),
        (Polynomial.Chebyshev.T ℝ p).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) *
          (Polynomial.Chebyshev.T ℝ q).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) =
      if p = q then (if p = 0 then (m + 1 : ℝ) else ((m + 1 : ℝ) / 2)) else 0 := by
  have hterm : ∀ j : Fin (m + 1),
      (Polynomial.Chebyshev.T ℝ p).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) *
          (Polynomial.Chebyshev.T ℝ q).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) =
        ((Polynomial.Chebyshev.T ℝ (p + q : ℕ)).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) +
          (Polynomial.Chebyshev.T ℝ (p - q : ℤ).natAbs).eval
            (Polynomial.Chebyshev.chebyshevZeroNode m j)) / 2 := fun j ↦ by
    have hmul := congr_arg (fun P : ℝ[X] ↦ P.eval (Polynomial.Chebyshev.chebyshevZeroNode m j))
      (Polynomial.Chebyshev.T_mul_T ℝ (p : ℤ) (q : ℤ))
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at hmul
    have hadd : ((p : ℤ) + (q : ℤ)) = ((p + q : ℕ) : ℤ) := by push_cast; rfl
    have hsub : Polynomial.Chebyshev.T ℝ ((p : ℤ) - (q : ℤ)) =
        Polynomial.Chebyshev.T ℝ (((p : ℤ) - (q : ℤ)).natAbs : ℤ) := by
      rcases Int.natAbs_eq ((p : ℤ) - (q : ℤ)) with h | h
      · nth_rw 1 [h]
      · nth_rw 1 [h]; exact Polynomial.Chebyshev.T_neg ℝ _
    rw [hadd, hsub] at hmul; linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode m (by omega : p + q ≤ 2 * m + 1),
    Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode m
      (by omega : ((p : ℤ) - (q : ℤ)).natAbs ≤ 2 * m + 1)]
  by_cases hpq : p = q
  · subst hpq
    by_cases hp0 : p = 0
    · subst hp0; simp
    · simp [hp0]
  · have hsum_ne : p + q ≠ 0 := by omega
    have hdiff_ne : ((p : ℤ) - (q : ℤ)).natAbs ≠ 0 := by omega
    rw [ite_eq_right hsum_ne, ite_eq_right hdiff_ne, ite_eq_right hpq]; norm_num

private lemma lagrange_basis_chebyshevZeroNode_eq (m : ℕ) (j : Fin (m + 1)) :
    Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode m) j =
      Polynomial.C (1 / (m + 1 : ℝ)) *
        (1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
          Polynomial.C ((Polynomial.Chebyshev.T ℝ k).eval
            (Polynomial.Chebyshev.chebyshevZeroNode m j)) *
            Polynomial.Chebyshev.T ℝ k) := by
  let x := Polynomial.Chebyshev.chebyshevZeroNode m
  let P : ℝ[X] :=
    Polynomial.C (1 / (m + 1 : ℝ)) *
      (1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
        Polynomial.C ((Polynomial.Chebyshev.T ℝ k).eval (x j)) *
          Polynomial.Chebyshev.T ℝ k)
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hP_deg : P ∈ Polynomial.degreeLE ℝ m := by
    have hsmul : ∀ (c : ℝ) (q : ℝ[X]), q ∈ Polynomial.degreeLE ℝ m →
        Polynomial.C c * q ∈ Polynomial.degreeLE ℝ m := fun c q hq ↦ by
      rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ c hq
    refine hsmul _ _ (add_mem ?_ ?_)
    · rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le m))
    · have h2 : (2 : ℝ[X]) = Polynomial.C 2 := (Polynomial.C_ofNat 2).symm
      rw [h2]
      refine hsmul _ _ (Submodule.sum_mem _ fun k hk ↦ hsmul _ _ ?_)
      rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
  have hP_degLT : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hP_deg)
  have hT_repr : ∀ p : ℕ, p ≤ m →
      ∑ i : Fin (m + 1), (Polynomial.Chebyshev.T ℝ p).eval (x i) * P.eval (x i) =
        (Polynomial.Chebyshev.T ℝ p).eval (x j) := fun p hp ↦ by
    have hevalP : ∀ t : ℝ,
        P.eval t = (1 / (m + 1 : ℝ)) *
          (1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
            (Polynomial.Chebyshev.T ℝ k).eval (x j) * (Polynomial.Chebyshev.T ℝ k).eval t) := by
      intro t
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_finsetSum]
    simp_rw [hevalP]
    have hsplit :
        ∑ i : Fin (m + 1), (Polynomial.Chebyshev.T ℝ p).eval (x i) *
            ((1 / (m + 1 : ℝ)) *
              (1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
                (Polynomial.Chebyshev.T ℝ k).eval (x j) *
                  (Polynomial.Chebyshev.T ℝ k).eval (x i))) =
          (1 / (m + 1 : ℝ)) *
            ((∑ i : Fin (m + 1), (Polynomial.Chebyshev.T ℝ p).eval (x i)) +
              2 * ∑ k ∈ Finset.Ico 1 (m + 1),
                (Polynomial.Chebyshev.T ℝ k).eval (x j) *
                  ∑ i : Fin (m + 1),
                    (Polynomial.Chebyshev.T ℝ p).eval (x i) *
                      (Polynomial.Chebyshev.T ℝ k).eval (x i)) := by
      have hterm_i : ∀ i : Fin (m + 1),
          (Polynomial.Chebyshev.T ℝ p).eval (x i) *
              ((1 / (m + 1 : ℝ)) *
                (1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
                  (Polynomial.Chebyshev.T ℝ k).eval (x j) *
                    (Polynomial.Chebyshev.T ℝ k).eval (x i))) =
            (1 / (m + 1 : ℝ)) * (Polynomial.Chebyshev.T ℝ p).eval (x i) +
              (1 / (m + 1 : ℝ)) * (2 * ∑ k ∈ Finset.Ico 1 (m + 1),
                (Polynomial.Chebyshev.T ℝ k).eval (x j) *
                  ((Polynomial.Chebyshev.T ℝ p).eval (x i) *
                    (Polynomial.Chebyshev.T ℝ k).eval (x i))) := fun i ↦ by
        rw [Finset.mul_sum, mul_add, mul_one, mul_add, ← mul_assoc, ← mul_assoc]
        have h1 : (Polynomial.Chebyshev.T ℝ p).eval (x i) * (1 / (m + 1 : ℝ)) =
            1 / (m + 1 : ℝ) * (Polynomial.Chebyshev.T ℝ p).eval (x i) := mul_comm _ _
        rw [h1]; congr 1
        rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm_i, Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_add]
      congr 1; congr 1; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit, Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode m (by omega : p ≤ 2 * m + 1)]
    have hinner :
        ∑ k ∈ Finset.Ico 1 (m + 1),
            (Polynomial.Chebyshev.T ℝ k).eval (x j) *
              ∑ i : Fin (m + 1),
                (Polynomial.Chebyshev.T ℝ p).eval (x i) *
                  (Polynomial.Chebyshev.T ℝ k).eval (x i) =
          if p = 0 then 0 else ((m + 1 : ℝ) / 2) * (Polynomial.Chebyshev.T ℝ p).eval (x j) := by
      have hcongr :
          ∑ k ∈ Finset.Ico 1 (m + 1),
              (Polynomial.Chebyshev.T ℝ k).eval (x j) *
                ∑ i : Fin (m + 1),
                  (Polynomial.Chebyshev.T ℝ p).eval (x i) *
                    (Polynomial.Chebyshev.T ℝ k).eval (x i) =
            ∑ k ∈ Finset.Ico 1 (m + 1),
              if p = k then ((m + 1 : ℝ) / 2) * (Polynomial.Chebyshev.T ℝ k).eval (x j)
              else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1
        rw [sum_eval_T_mul_T_chebyshevZeroNode m hp hk_le]
        by_cases hpk : p = k
        · subst hpk; simp [hk_ne, mul_comm]
        · simp [hpk]
      rw [hcongr]
      by_cases hp0 : p = 0
      · subst hp0; simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        exact ite_eq_right (Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1).symm
      · simp only [hp0, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp
        · intro k _ hkp; exact ite_eq_right hkp.symm
        · intro hnm
          exact absurd (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hp0, Nat.lt_succ_of_le hp⟩) hnm
    rw [hinner]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [↓reduceIte, mul_zero, add_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
        Polynomial.eval_one]
      field_simp [hm_ne]
    · simp only [hp0, ↓reduceIte, zero_add]; field_simp [hm_ne]
  have hQ_repr : ∀ Q : ℝ[X], Q ∈ Polynomial.degreeLE ℝ m →
      ∑ i : Fin (m + 1), Q.eval (x i) * P.eval (x i) = Q.eval (x j) := fun Q hQ ↦ by
    have hunit : ∀ k ≤ m, IsUnit ((Polynomial.Chebyshev.chebyshevTSequence ℝ) k).leadingCoeff := by
      intro k _
      change IsUnit (Polynomial.Chebyshev.T ℝ k).leadingCoeff
      rw [Polynomial.Chebyshev.leadingCoeff_T]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    rw [← Polynomial.Sequence.span_degreeLE (Polynomial.Chebyshev.chebyshevTSequence ℝ) hunit,
      show Set.Iic m = ↑(Finset.range (m + 1)) by ext k; simp,
      Submodule.mem_span_image_finset_iff_exists_fun'] at hQ
    obtain ⟨c, rfl⟩ := hQ
    have hevalQ : ∀ t : ℝ,
        (∑ k ∈ Finset.range (m + 1), c k • Polynomial.Chebyshev.chebyshevTSequence ℝ k).eval t =
          ∑ k ∈ Finset.range (m + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t := fun t ↦ by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (c k • Polynomial.Chebyshev.T ℝ k).eval t = _; simp
    simp_rw [hevalQ]
    calc ∑ i : Fin (m + 1),
            (∑ k ∈ Finset.range (m + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval (x i)) *
              P.eval (x i)
        = ∑ k ∈ Finset.range (m + 1),
            c k * ∑ i : Fin (m + 1), (Polynomial.Chebyshev.T ℝ k).eval (x i) * P.eval (x i) := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k ∈ Finset.range (m + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval (x j) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [hT_repr k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hP_node : ∀ i : Fin (m + 1), P.eval (x i) = if i = j then 1 else 0 := fun i ↦ by
    let L_i : ℝ[X] := Lagrange.basis Finset.univ x i
    have hL_deg : L_i ∈ Polynomial.degreeLE ℝ m := by
      rw [Polynomial.mem_degreeLE]
      have hd := Lagrange.degree_basis (s := Finset.univ) (v := x)
        (Polynomial.Chebyshev.injective_chebyshevZeroNode m).injOn (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
      exact le_of_eq hd
    have hspec := hQ_repr L_i hL_deg
    have hlhs : ∑ k : Fin (m + 1), L_i.eval (x k) * P.eval (x k) = P.eval (x i) := by
      rw [Finset.sum_eq_single i]
      · rw [Lagrange.eval_basis_self (Polynomial.Chebyshev.injective_chebyshevZeroNode m).injOn
          (Finset.mem_univ i), one_mul]
      · intro k _ hki; rw [Lagrange.eval_basis_of_ne hki.symm (Finset.mem_univ k), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hlhs] at hspec; rw [hspec]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      exact Lagrange.eval_basis_self (Polynomial.Chebyshev.injective_chebyshevZeroNode m).injOn
        (Finset.mem_univ i)
    · simp only [hij, ↓reduceIte]
      exact Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)
  have hinterp := Lagrange.eq_interpolate
    (Polynomial.Chebyshev.injective_chebyshevZeroNode m).injOn hP_degLT
  change Lagrange.basis Finset.univ x j = P
  rw [hinterp, Lagrange.interpolate_apply, Finset.sum_eq_single j]
  · have hj : P.eval (x j) = 1 := by
      rw [hP_node j]; simp
    change Lagrange.basis Finset.univ x j =
      Polynomial.C (P.eval (x j)) * Lagrange.basis Finset.univ x j
    rw [hj, map_one, one_mul]
  · intro i _ hij
    have hi : P.eval (x i) = 0 := by
      rw [hP_node i]; simp [hij]
    change Polynomial.C (P.eval (x i)) * Lagrange.basis Finset.univ x i = 0
    rw [hi, map_zero, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Uniform Chebyshev-zero Lagrange basis bound**: every Lagrange basis polynomial at the
$(m + 1)$ first-kind Chebyshev zero nodes satisfies $|\ell_j(t)| \le 2$ for all $t \in [-1, 1]$. -/
theorem abs_eval_lagrange_basis_chebyshevZeroNode_le_two (m : ℕ) (j : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode m) j).eval t| ≤ 2 := by
  rw [lagrange_basis_chebyshevZeroNode_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_finsetSum]
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  have hsum_le :
      |∑ k ∈ Finset.Ico 1 (m + 1),
          (Polynomial.Chebyshev.T ℝ k).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) *
            (Polynomial.Chebyshev.T ℝ k).eval t| ≤ (m : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ico 1 (m + 1),
            |(Polynomial.Chebyshev.T ℝ k).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) *
              (Polynomial.Chebyshev.T ℝ k).eval t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            have h1 := Polynomial.Chebyshev.abs_eval_T_real_le_one k
              (abs_le.mpr (Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc m j))
            have h2 := Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_le.mpr ht)
            nlinarith [abs_nonneg ((Polynomial.Chebyshev.T ℝ k).eval
              (Polynomial.Chebyshev.chebyshevZeroNode m j)),
              abs_nonneg ((Polynomial.Chebyshev.T ℝ k).eval t)]
      _ = (m : ℝ) := by simp
  have hinner :
      |1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
          (Polynomial.Chebyshev.T ℝ k).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) *
            (Polynomial.Chebyshev.T ℝ k).eval t| ≤ 1 + 2 * (m : ℝ) := by
    have h1 := abs_add_le (1 : ℝ) (2 * ∑ k ∈ Finset.Ico 1 (m + 1),
      (Polynomial.Chebyshev.T ℝ k).eval (Polynomial.Chebyshev.chebyshevZeroNode m j) *
        (Polynomial.Chebyshev.T ℝ k).eval t)
    rw [abs_one, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
    linarith
  calc (1 / (m + 1 : ℝ)) * _ ≤ (1 / (m + 1 : ℝ)) * (1 + 2 * (m : ℝ)) := by gcongr
    _ ≤ 2 := by rw [one_div, inv_mul_le_iff₀ hm_pos]; linarith

/-- **Explicit linear operator-norm bound for Chebyshev-zero interpolation**: for every
$m \in \mathbb{N}$, the Lebesgue constant (operator norm on $C([-1, 1], \mathbb{R})$) of
`Polynomial.Chebyshev.chebyshevZeroProjector m` satisfies
$\|L_m^{\mathrm{Cheb}}\| \le 2(m + 1)$. -/
theorem norm_chebyshevZeroProjector_le (m : ℕ) :
    ‖Polynomial.Chebyshev.chebyshevZeroProjector m‖ ≤ 2 * ((m : ℝ) + 1) := by
  rw [Polynomial.Chebyshev.chebyshevZeroProjector_def,
    Lagrange.norm_nodalProjector_eq_lebesgueConstant
      (Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc m)
      (Polynomial.Chebyshev.injective_chebyshevZeroNode m),
    Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  calc ∑ j : Fin (m + 1),
          |(Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode m) j).eval t.val|
      ≤ ∑ _j : Fin (m + 1), (2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ abs_eval_lagrange_basis_chebyshevZeroNode_le_two m j
              t.property
    _ = 2 * ((m : ℝ) + 1) := by simp [mul_comm]

/-- Affine map transporting the reference interval $[-1, 1]$ onto $[a, b]$:
$t \mapsto \frac{a + b}{2} + \frac{b - a}{2} t$. -/
noncomputable def boxFromRef (a b t : ℝ) : ℝ := (a + b) / 2 + ((b - a) / 2) * t

/-- Definitional formula for `NumericalAnalysis.boxFromRef`. -/
theorem boxFromRef_def (a b t : ℝ) : boxFromRef a b t = (a + b) / 2 + ((b - a) / 2) * t := rfl

/-- Inverse affine map transporting $[a, b]$ to $[-1, 1]$, sending degenerate intervals $a = b$
to $0$. -/
noncomputable def boxToRef (a b x : ℝ) : ℝ :=
  if a = b then 0 else (2 * x - (a + b)) / (b - a)

/-- Definitional formula for `NumericalAnalysis.boxToRef`. -/
theorem boxToRef_def (a b x : ℝ) :
    boxToRef a b x = if a = b then 0 else (2 * x - (a + b)) / (b - a) := rfl

/-- `boxFromRef a b` maps $[-1, 1]$ into $[a, b]$ whenever $a \le b$. -/
theorem boxFromRef_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    boxFromRef a b t ∈ Set.Icc a b := by
  rw [boxFromRef_def]; have : 0 ≤ (b - a) / 2 := by linarith
  constructor <;> nlinarith [ht.1, ht.2]

/-- `boxToRef a b` maps $[a, b]$ into $[-1, 1]$ whenever $a \le b$. -/
theorem boxToRef_mem_Icc {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    boxToRef a b x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [boxToRef_def]; split_ifs with heq
  · norm_num
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hx.1]), (div_le_iff₀ hpos).mpr (by linarith [hx.2])⟩

/-- Left-inverse identity `boxFromRef a b (boxToRef a b x) = x` on $[a, b]$ (including the
degenerate case $a = b$). -/
theorem boxFromRef_boxToRef {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    boxFromRef a b (boxToRef a b x) = x := by
  rw [boxFromRef_def, boxToRef_def]; split_ifs with heq
  · linarith [hx.1, hx.2, heq]
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    field_simp [hne]; ring

/-- Right-inverse identity `boxToRef a b (boxFromRef a b t) = t` when $a \ne b$. -/
theorem boxToRef_boxFromRef {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    boxToRef a b (boxFromRef a b t) = t := by
  rw [boxFromRef_def, boxToRef_def, ite_eq_right hab]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [hne]; ring

/-- The 1D first-kind Chebyshev zero node of order `d` (`1 ≤ d`) indexed by `j : Fin d`. -/
noncomputable def chebyshevZeroNodeFin (d : ℕ) (hd : 1 ≤ d) (j : Fin d) : ℝ :=
  Polynomial.Chebyshev.chebyshevZeroNode (d - 1) (j.cast (Nat.sub_add_cancel hd).symm)

/-- Definitional formula for `NumericalAnalysis.chebyshevZeroNodeFin`. -/
theorem chebyshevZeroNodeFin_def (d : ℕ) (hd : 1 ≤ d) (j : Fin d) :
    chebyshevZeroNodeFin d hd j =
      Polynomial.Chebyshev.chebyshevZeroNode (d - 1) (j.cast (Nat.sub_add_cancel hd).symm) := rfl

/-- Every `chebyshevZeroNodeFin d hd j` belongs to $[-1, 1]$. -/
theorem chebyshevZeroNodeFin_mem_Icc (d : ℕ) (hd : 1 ≤ d) (j : Fin d) :
    chebyshevZeroNodeFin d hd j ∈ Set.Icc (-1 : ℝ) 1 :=
  Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc (d - 1) _

/-- The 1D Chebyshev-zero Lagrange basis polynomial of order `d` (`1 ≤ d`) indexed by
`j : Fin d`, evaluated at `t : ℝ`. -/
noncomputable def chebyshevZeroBasisFin (d : ℕ) (hd : 1 ≤ d) (j : Fin d) (t : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode (d - 1))
    (j.cast (Nat.sub_add_cancel hd).symm)).eval t

/-- Definitional formula for `NumericalAnalysis.chebyshevZeroBasisFin`. -/
theorem chebyshevZeroBasisFin_def (d : ℕ) (hd : 1 ≤ d) (j : Fin d) (t : ℝ) :
    chebyshevZeroBasisFin d hd j t =
      (Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode (d - 1))
        (j.cast (Nat.sub_add_cancel hd).symm)).eval t := rfl

@[simp, grind =]
theorem chebyshevZeroBasisFin_apply_node (d : ℕ) (hd : 1 ≤ d) (j k : Fin d) :
    chebyshevZeroBasisFin d hd j (chebyshevZeroNodeFin d hd k) = if j = k then 1 else 0 := by
  rw [chebyshevZeroBasisFin_def, chebyshevZeroNodeFin_def]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    exact Lagrange.eval_basis_self
      (Polynomial.Chebyshev.injective_chebyshevZeroNode (d - 1)).injOn (Finset.mem_univ _)
  · simp only [hjk, ↓reduceIte]
    have hcast : j.cast (Nat.sub_add_cancel hd).symm ≠ k.cast (Nat.sub_add_cancel hd).symm :=
      fun h ↦ hjk (Fin.ext (by simpa using congr_arg Fin.val h))
    exact Lagrange.eval_basis_of_ne hcast (Finset.mem_univ _)

/-- Partition of unity for `chebyshevZeroBasisFin`: $\sum_{j=0}^{d-1} \ell_j(t) = 1$. -/
@[simp]
theorem sum_chebyshevZeroBasisFin (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    ∑ j : Fin d, chebyshevZeroBasisFin d hd j t = 1 := by
  have heq :
      ∑ j : Fin d, chebyshevZeroBasisFin d hd j t =
        ∑ j : Fin (d - 1 + 1),
          (Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode (d - 1)) j).eval t :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hd).symm) _ _ fun _ ↦ rfl
  rw [heq, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (Polynomial.Chebyshev.injective_chebyshevZeroNode (d - 1)).injOn
      Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Pointwise Lebesgue bound $\sum_{j : \mathrm{Fin}\,d} |\ell_j(t)| \le 2 d$ for all
$t \in [-1, 1]$. -/
theorem sum_abs_chebyshevZeroBasisFin_le (d : ℕ) (hd : 1 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin d, |chebyshevZeroBasisFin d hd j t| ≤ 2 * (d : ℝ) := by
  calc ∑ j : Fin d, |chebyshevZeroBasisFin d hd j t|
      ≤ ∑ _j : Fin d, (2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            abs_eval_lagrange_basis_chebyshevZeroNode_le_two (d - 1) _ ht
    _ = 2 * (d : ℝ) := by simp [mul_comm]

/-- A tensor-product Chebyshev zero node on an axis-aligned box `B : AxisBox n` of order
`d` (`1 ≤ d`) indexed by multi-index `α : Fin n → Fin d`. -/
noncomputable def tensorChebyshevNode {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → Fin d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r ↦ boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α r))

/-- Definitional formula for `NumericalAnalysis.tensorChebyshevNode`. -/
theorem tensorChebyshevNode_def {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → Fin d) :
    tensorChebyshevNode B d hd α =
      WithLp.toLp 2 fun r ↦
        boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α r)) := rfl

@[simp, grind =]
theorem tensorChebyshevNode_apply {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → Fin d) (r : Fin n) :
    tensorChebyshevNode B d hd α r =
      boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α r)) := rfl

/-- Every tensor-product Chebyshev node lies inside `B.toSet`. -/
theorem tensorChebyshevNode_mem_toSet {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → Fin d) : tensorChebyshevNode B d hd α ∈ B.toSet := fun r ↦
  boxFromRef_mem_Icc (B.lower_le r) (chebyshevZeroNodeFin_mem_Icc d hd (α r))

/-- The tensor-product Chebyshev Lagrange basis function on `B : AxisBox n` of order `d`
(`1 ≤ d`) indexed by `α : Fin n → Fin d`, given by the product of univariate Chebyshev-zero
Lagrange basis polynomials evaluated at `boxToRef (B.lower r) (B.upper r) (x r)`. -/
noncomputable def tensorChebyshevBasis {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ r : Fin n, chebyshevZeroBasisFin d hd (α r) (boxToRef (B.lower r) (B.upper r) (x r))

/-- Definitional formula for `NumericalAnalysis.tensorChebyshevBasis`. -/
theorem tensorChebyshevBasis_def {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    tensorChebyshevBasis B d hd α x =
      ∏ r : Fin n, chebyshevZeroBasisFin d hd (α r) (boxToRef (B.lower r) (B.upper r) (x r)) := rfl

/-- The tensor-product Chebyshev interpolant of `f : EuclideanSpace ℝ (Fin n) → ℝ` on
`B : AxisBox n` of order `d` (`1 ≤ d`). -/
noncomputable def tensorChebyshevInterp {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α : Fin n → Fin d, f (tensorChebyshevNode B d hd α) * tensorChebyshevBasis B d hd α x

/-- Definitional formula for `NumericalAnalysis.tensorChebyshevInterp`. -/
theorem tensorChebyshevInterp_def {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tensorChebyshevInterp B d hd f x =
      ∑ α : Fin n → Fin d,
        f (tensorChebyshevNode B d hd α) * tensorChebyshevBasis B d hd α x := rfl

/-- The separable tensor-product Chebyshev kernel interpolant of a bivariate kernel
`γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` in the first variable `x` over
`Bt : AxisBox n`. -/
noncomputable def tensorChebyshevKernelInterp {n : ℕ} (Bt : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tensorChebyshevInterp Bt d hd (fun a ↦ γ a y) x

/-- Definitional formula for `NumericalAnalysis.tensorChebyshevKernelInterp`. -/
theorem tensorChebyshevKernelInterp_def {n : ℕ} (Bt : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    tensorChebyshevKernelInterp Bt d hd γ x y =
      tensorChebyshevInterp Bt d hd (fun a ↦ γ a y) x := rfl

/-- **Exact separability of `tensorChebyshevKernelInterp`**: the interpolated kernel expands as a
sum of $d^n$ separable products of $x$-only basis functions and $y$-only nodal evaluations. -/
theorem tensorChebyshevKernelInterp_eq_sum {n : ℕ} (Bt : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    tensorChebyshevKernelInterp Bt d hd γ x y =
      ∑ α : Fin n → Fin d,
        tensorChebyshevBasis Bt d hd α x * γ (tensorChebyshevNode Bt d hd α) y := by
  rw [tensorChebyshevKernelInterp_def, tensorChebyshevInterp_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Exact nodal interpolation**: `tensorChebyshevInterp B d hd f` agrees with `f` at every
tensor-product Chebyshev node `tensorChebyshevNode B d hd β`. -/
@[simp, grind =]
theorem tensorChebyshevInterp_apply_node {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β : Fin n → Fin d) :
    tensorChebyshevInterp B d hd f (tensorChebyshevNode B d hd β) =
      f (tensorChebyshevNode B d hd β) := by
  classical
  have hconst : ∀ α : Fin n → Fin d,
      (∀ r : Fin n, B.lower r ≠ B.upper r → α r = β r) →
        tensorChebyshevNode B d hd α = tensorChebyshevNode B d hd β := fun α hα ↦ by
    ext r; rw [tensorChebyshevNode_apply, tensorChebyshevNode_apply]
    by_cases hne : B.lower r = B.upper r
    · simp [boxFromRef_def, hne]
    · rw [hα r hne]
  have hzero : ∀ α : Fin n → Fin d,
      (∃ r : Fin n, B.lower r ≠ B.upper r ∧ α r ≠ β r) →
        tensorChebyshevBasis B d hd α (tensorChebyshevNode B d hd β) = 0 := by
    rintro α ⟨r, hne, hαβ⟩
    rw [tensorChebyshevBasis_def]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rw [tensorChebyshevNode_apply, boxToRef_boxFromRef hne,
      chebyshevZeroBasisFin_apply_node, ite_eq_right hαβ]
  rw [tensorChebyshevInterp_def]
  have hsum :
      ∑ α : Fin n → Fin d, f (tensorChebyshevNode B d hd α) *
          tensorChebyshevBasis B d hd α (tensorChebyshevNode B d hd β) =
        ∑ α : Fin n → Fin d, f (tensorChebyshevNode B d hd β) *
          tensorChebyshevBasis B d hd α (tensorChebyshevNode B d hd β) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hall : ∀ r : Fin n, B.lower r ≠ B.upper r → α r = β r
    · rw [hconst α hall]
    · push Not at hall; rw [hzero α hall, mul_zero, mul_zero]
  rw [hsum, ← Finset.mul_sum]
  have hpart :
      ∑ α : Fin n → Fin d, tensorChebyshevBasis B d hd α (tensorChebyshevNode B d hd β) = 1 := by
    simp_rw [tensorChebyshevBasis_def]
    rw [← Fintype.prod_sum (fun r j ↦ chebyshevZeroBasisFin d hd j
      (boxToRef (B.lower r) (B.upper r) (tensorChebyshevNode B d hd β r)))]
    exact Finset.prod_eq_one fun _ _ ↦ sum_chebyshevZeroBasisFin d hd _
  rw [hpart, mul_one]

/-- Helper coordinate update on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def updateCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Fin n) (v : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp r v)

/-- Definitional formula for `NumericalAnalysis.updateCoord`. -/
theorem updateCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Fin n) (v : ℝ) :
    updateCoord x r v = WithLp.toLp 2 (Function.update x.ofLp r v) := rfl

@[simp, grind =]
theorem updateCoord_apply_same {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Fin n) (v : ℝ) :
    updateCoord x r v r = v := by simp [updateCoord_def]

@[simp, grind =]
theorem updateCoord_apply_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r s : Fin n} (hsr : s ≠ r)
    (v : ℝ) : updateCoord x r v s = x s := by simp [updateCoord_def, Function.update_of_ne hsr]

/-- Updating a coordinate of a point in `B.toSet` with a value in `[B.lower r, B.upper r]` stays
in `B.toSet`. -/
theorem updateCoord_mem_toSet {n : ℕ} {B : AxisBox n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ B.toSet) (r : Fin n) {v : ℝ} (hv : v ∈ Set.Icc (B.lower r) (B.upper r)) :
    updateCoord x r v ∈ B.toSet := fun s ↦ by
  by_cases hsr : s = r
  · subst hsr; exact ⟨by rw [updateCoord_apply_same]; exact hv.1,
      by rw [updateCoord_apply_same]; exact hv.2⟩
  · simpa only [updateCoord_apply_ne x hsr v] using hx s

@[simp]
theorem updateCoord_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    updateCoord x r (x r) = x := by
  ext s; by_cases hsr : s = r
  · subst hsr; simp
  · simp [hsr]

private noncomputable def coordInterpOp {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d) (r : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin d,
    g (updateCoord x r (boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd j))) *
      chebyshevZeroBasisFin d hd j (boxToRef (B.lower r) (B.upper r) (x r))

private noncomputable def partialTensorInterp {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d) :
    (k : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ)
  | 0, f => f
  | k + 1, f =>
    if hk : k < n then coordInterpOp B d hd ⟨k, hk⟩ (partialTensorInterp B d hd k f)
    else partialTensorInterp B d hd k f

private def finProdEquiv (k d : ℕ) : (Fin k → Fin d) × Fin d ≃ (Fin (k + 1) → Fin d) where
  toFun p i := Fin.lastCases p.2 p.1 i
  invFun β := (fun i : Fin k ↦ β i.castSucc, β (Fin.last k))
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
  right_inv β := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private lemma partialTensorInterp_eq_sum {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ k (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)),
      partialTensorInterp B d hd k f x =
        ∑ α : Fin k → Fin d,
          f (WithLp.toLp 2 fun r : Fin n ↦
              if hr : (r : ℕ) < k then
                boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α ⟨r.val, hr⟩))
              else x r) *
            ∏ i : Fin k,
              chebyshevZeroBasisFin d hd (α i)
                (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)
                  (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)
                  (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)) := by
  intro k; induction k with
  | zero =>
    intro _ x
    simp only [partialTensorInterp, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Nat.not_lt_zero, ↓reduceDIte]
    rw [Fintype.sum_unique]
  | succ k ih =>
    intro hkn x
    have hk_lt : k < n := Nat.lt_of_succ_le hkn
    have hk_le : k ≤ n := Nat.le_of_lt hk_lt
    simp only [partialTensorInterp, hk_lt, ↓reduceDIte, coordInterpOp]
    simp_rw [ih hk_le]
    let e := finProdEquiv k d
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type_right
      (f := fun p : (Fin k → Fin d) × Fin d ↦
        f (WithLp.toLp 2 fun r : Fin n ↦
            if hr : (r : ℕ) < k then
              boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (p.1 ⟨r.val, hr⟩))
            else updateCoord x ⟨k, hk_lt⟩ (boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
              (chebyshevZeroNodeFin d hd p.2)) r) *
          (∏ i : Fin k, chebyshevZeroBasisFin d hd (p.1 i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩)
              (updateCoord x ⟨k, hk_lt⟩ (boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
                (chebyshevZeroNodeFin d hd p.2)) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩))) *
          chebyshevZeroBasisFin d hd p.2
            (boxToRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩) (x ⟨k, hk_lt⟩)))]
    refine Fintype.sum_equiv e _ _ fun ⟨α, j⟩ ↦ ?_
    dsimp only
    have hpt :
        (WithLp.toLp 2 fun r : Fin n ↦
            if hr : (r : ℕ) < k then
              boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α ⟨r.val, hr⟩))
            else updateCoord x ⟨k, hk_lt⟩ (boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
              (chebyshevZeroNodeFin d hd j)) r) =
          WithLp.toLp 2 fun r : Fin n ↦
            if hr : (r : ℕ) < k + 1 then
              boxFromRef (B.lower r) (B.upper r)
                (chebyshevZeroNodeFin d hd (e (α, j) ⟨r.val, hr⟩))
            else x r := by
      ext r
      change (if hr : (r : ℕ) < k then _ else _) = (if hr : (r : ℕ) < k + 1 then _ else _)
      by_cases hrk : (r : ℕ) < k
      · have hrk1 : (r : ℕ) < k + 1 := Nat.lt_succ_of_lt hrk
        simp only [hrk, hrk1, ↓reduceDIte]
        change boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α ⟨r.val, hrk⟩)) =
          boxFromRef (B.lower r) (B.upper r)
            (chebyshevZeroNodeFin d hd (Fin.lastCases j α ⟨r.val, hrk1⟩))
        rw [show (⟨r.val, hrk1⟩ : Fin (k + 1)) = Fin.castSucc ⟨r.val, hrk⟩ from rfl,
          Fin.lastCases_castSucc]
      · by_cases hreq : (r : ℕ) = k
        · have hrk1 : (r : ℕ) < k + 1 := by omega
          have hfin : r = ⟨k, hk_lt⟩ := Fin.ext hreq
          subst hfin
          simp only [hrk, hrk1, ↓reduceDIte, updateCoord_apply_same]
          change boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
              (chebyshevZeroNodeFin d hd j) =
            boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
              (chebyshevZeroNodeFin d hd (Fin.lastCases j α ⟨k, hrk1⟩))
          rw [show (⟨k, hrk1⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.lastCases_last]
        · have hrk1 : ¬ (r : ℕ) < k + 1 := by omega
          have hne : r ≠ ⟨k, hk_lt⟩ := fun h ↦ hreq (congr_arg Fin.val h)
          simp only [hrk, hrk1, ↓reduceDIte, updateCoord_apply_ne x hne]
    have hprod :
        (∏ i : Fin k, chebyshevZeroBasisFin d hd (α i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩)
              (updateCoord x ⟨k, hk_lt⟩ (boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
                (chebyshevZeroNodeFin d hd j)) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩))) *
          chebyshevZeroBasisFin d hd j
            (boxToRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩) (x ⟨k, hk_lt⟩)) =
          ∏ i : Fin (k + 1), chebyshevZeroBasisFin d hd (e (α, j) i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)
              (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)) := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩ : Fin n) ≠ ⟨k, hk_lt⟩ :=
          fun h ↦ (Nat.ne_of_lt i.isLt) (congr_arg Fin.val h)
        simp [e, finProdEquiv, updateCoord_apply_ne x hne]
      · simp [e, finProdEquiv]
    have hleft :
        f (WithLp.toLp 2 fun r : Fin n ↦
            if hr : (r : ℕ) < k then
              boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α ⟨r.val, hr⟩))
            else updateCoord x ⟨k, hk_lt⟩ (boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
              (chebyshevZeroNodeFin d hd j)) r) *
          (∏ i : Fin k, chebyshevZeroBasisFin d hd (α i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩)
              (updateCoord x ⟨k, hk_lt⟩ (boxFromRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩)
                (chebyshevZeroNodeFin d hd j)) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk_le⟩))) *
          chebyshevZeroBasisFin d hd j
            (boxToRef (B.lower ⟨k, hk_lt⟩) (B.upper ⟨k, hk_lt⟩) (x ⟨k, hk_lt⟩)) =
        f (WithLp.toLp 2 fun r : Fin n ↦
            if hr : (r : ℕ) < k + 1 then
              boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (e (α, j) ⟨r.val, hr⟩))
            else x r) *
          ∏ i : Fin (k + 1), chebyshevZeroBasisFin d hd (e (α, j) i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)
              (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)) := by
      rw [hpt, mul_assoc, hprod]
    simpa [e] using hleft

private lemma partialTensorInterp_n_eq {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    partialTensorInterp B d hd n f x = tensorChebyshevInterp B d hd f x := by
  rw [partialTensorInterp_eq_sum B d hd f n le_rfl x, tensorChebyshevInterp_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; congr 1; ext r; simp [r.isLt]

private lemma partialTensorInterp_sub {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      partialTensorInterp B d hd k (fun z ↦ f z - g z) x =
        partialTensorInterp B d hd k f x - partialTensorInterp B d hd k g x := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro x; simp only [partialTensorInterp]
    split_ifs with hk
    · simp only [coordInterpOp, ih, sub_mul, Finset.sum_sub_distrib]
    · exact ih x

private lemma partialTensorInterp_comm_step {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {k : ℕ} (hk : k < n) (z : EuclideanSpace ℝ (Fin n)) :
    partialTensorInterp B d hd (k + 1) f z =
      partialTensorInterp B d hd k (coordInterpOp B d hd ⟨k, hk⟩ f) z := by
  have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hk
  rw [partialTensorInterp_eq_sum B d hd f (k + 1) hk1 z,
    partialTensorInterp_eq_sum B d hd (coordInterpOp B d hd ⟨k, hk⟩ f) k (Nat.le_of_lt hk) z]
  let e := finProdEquiv k d
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [coordInterpOp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt :
      (WithLp.toLp 2 fun r : Fin n ↦
          if hr : (r : ℕ) < k + 1 then
            boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (e (α, j) ⟨r.val, hr⟩))
          else z r) =
        updateCoord (WithLp.toLp 2 fun r : Fin n ↦
            if hr : (r : ℕ) < k then
              boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α ⟨r.val, hr⟩))
            else z r) ⟨k, hk⟩
          (boxFromRef (B.lower ⟨k, hk⟩) (B.upper ⟨k, hk⟩) (chebyshevZeroNodeFin d hd j)) := by
    ext r
    by_cases hrk : (r : ℕ) < k
    · have hrk1 : (r : ℕ) < k + 1 := Nat.lt_succ_of_lt hrk
      have hne : r ≠ ⟨k, hk⟩ := fun h ↦ (Nat.ne_of_lt hrk) (congr_arg Fin.val h)
      change (if hr : (r : ℕ) < k + 1 then _ else _) = _
      rw [updateCoord_apply_ne _ hne]; simp only [hrk1, ↓reduceDIte]
      change _ = if hr : (r : ℕ) < k then _ else _
      simp only [hrk, ↓reduceDIte]
      change boxFromRef (B.lower r) (B.upper r)
          (chebyshevZeroNodeFin d hd (Fin.lastCases j α ⟨r.val, hrk1⟩)) =
        boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd (α ⟨r.val, hrk⟩))
      rw [show (⟨r.val, hrk1⟩ : Fin (k + 1)) = Fin.castSucc ⟨r.val, hrk⟩ from rfl,
        Fin.lastCases_castSucc]
    · by_cases hreq : (r : ℕ) = k
      · have hrk1 : (r : ℕ) < k + 1 := by omega
        have hfin : r = ⟨k, hk⟩ := Fin.ext hreq
        subst hfin
        change (if hr : (⟨k, hk⟩ : Fin n).val < k + 1 then _ else _) = _
        rw [updateCoord_apply_same]; simp only [hrk1, ↓reduceDIte]
        change boxFromRef (B.lower ⟨k, hk⟩) (B.upper ⟨k, hk⟩)
            (chebyshevZeroNodeFin d hd (Fin.lastCases j α ⟨k, hrk1⟩)) =
          boxFromRef (B.lower ⟨k, hk⟩) (B.upper ⟨k, hk⟩) (chebyshevZeroNodeFin d hd j)
        rw [show (⟨k, hrk1⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.lastCases_last]
      · have hrk1 : ¬ (r : ℕ) < k + 1 := by omega
        have hne : r ≠ ⟨k, hk⟩ := fun h ↦ hreq (congr_arg Fin.val h)
        change (if hr : (r : ℕ) < k + 1 then _ else _) = _
        rw [updateCoord_apply_ne _ hne]; simp only [hrk1, ↓reduceDIte]
        change _ = if hr : (r : ℕ) < k then _ else _
        simp only [hrk, ↓reduceDIte]
  have hprod :
      ∏ i : Fin (k + 1), chebyshevZeroBasisFin d hd (e (α, j) i)
          (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk1⟩)
            (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk1⟩)
            (z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk1⟩)) =
        (∏ i : Fin k, chebyshevZeroBasisFin d hd (α i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
              (z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩))) *
          chebyshevZeroBasisFin d hd j
            (boxToRef (B.lower ⟨k, hk⟩) (B.upper ⟨k, hk⟩) (z ⟨k, hk⟩)) := by
    rw [Fin.prod_univ_castSucc]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [e, finProdEquiv]
    · simp [e, finProdEquiv]
  rw [hpt, hprod]
  simp only [lt_self_iff_false, ↓reduceDIte]
  ring

private lemma abs_partialTensorInterp_le {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hg : ∀ z ∈ B.toSet, |g z| ≤ E) :
    ∀ k ≤ n, ∀ x ∈ B.toSet, |partialTensorInterp B d hd k g x| ≤ (2 * (d : ℝ)) ^ k * E := by
  intro k; induction k with
  | zero => intro _ x hx; simpa [partialTensorInterp] using hg x hx
  | succ k ih =>
    intro hkn x hx
    have hk_lt : k < n := Nat.lt_of_succ_le hkn
    simp only [partialTensorInterp, hk_lt, ↓reduceDIte, coordInterpOp]
    let r : Fin n := ⟨k, hk_lt⟩
    calc |∑ j : Fin d, partialTensorInterp B d hd k g
            (updateCoord x r (boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd j))) *
            chebyshevZeroBasisFin d hd j (boxToRef (B.lower r) (B.upper r) (x r))|
        ≤ ∑ j : Fin d, |partialTensorInterp B d hd k g
            (updateCoord x r (boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin d hd j)))| *
            |chebyshevZeroBasisFin d hd j (boxToRef (B.lower r) (B.upper r) (x r))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ j : Fin d, ((2 * (d : ℝ)) ^ k * E) *
            |chebyshevZeroBasisFin d hd j (boxToRef (B.lower r) (B.upper r) (x r))| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (ih (Nat.le_of_lt hk_lt) _ (updateCoord_mem_toSet hx r
                (boxFromRef_mem_Icc (B.lower_le r) (chebyshevZeroNodeFin_mem_Icc d hd j))))
              (abs_nonneg _)
      _ = ((2 * (d : ℝ)) ^ k * E) *
            ∑ j : Fin d, |chebyshevZeroBasisFin d hd j (boxToRef (B.lower r) (B.upper r) (x r))| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * (d : ℝ)) ^ k * E) * (2 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sum_abs_chebyshevZeroBasisFin_le d hd (boxToRef_mem_Icc (B.lower_le r) (hx r)))
              (by positivity)
      _ = (2 * (d : ℝ)) ^ (k + 1) * E := by rw [pow_succ]; ring

private lemma abs_sub_coordInterpOp_le {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    {ρ M : ℝ} (hρ : 1 < ρ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f B.toSet)
    (r : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B.toSet)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t : Set.Icc (-1 : ℝ) 1,
      F (t.val : ℂ) = (f (updateCoord x r (boxFromRef (B.lower r) (B.upper r) t.val)) : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |f x - coordInterpOp B d hd r f x| ≤ 4 * M * ρ ^ (-((d - 1 : ℕ) : ℤ)) / (ρ - 1) := by
  let sliceMap : Set.Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ updateCoord x r (boxFromRef (B.lower r) (B.upper r) t.val)
  have hslice_cont : Continuous sliceMap := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun s ↦ ?_)
    by_cases hsr : s = r
    · subst hsr; simp only [Function.update_self, boxFromRef_def]; fun_prop
    · simp only [Function.update_of_ne hsr]; exact continuous_const
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ f (sliceMap t), hf_cont.comp_continuous hslice_cont fun t ↦
      updateCoord_mem_toSet hx r (boxFromRef_mem_Icc (B.lower_le r) t.property)⟩
  let t₀ : Set.Icc (-1 : ℝ) 1 :=
    ⟨boxToRef (B.lower r) (B.upper r) (x r), boxToRef_mem_Icc (B.lower_le r) (hx r)⟩
  have hgx : g t₀ = f x := by
    change f (updateCoord x r (boxFromRef (B.lower r) (B.upper r)
      (boxToRef (B.lower r) (B.upper r) (x r)))) = f x
    rw [boxFromRef_boxToRef (hx r), updateCoord_self]
  have hproj :
      Polynomial.Chebyshev.chebyshevZeroProjector (d - 1) g t₀ = coordInterpOp B d hd r f x := by
    rw [Polynomial.Chebyshev.chebyshevZeroProjector_def, Lagrange.nodalProjector_apply,
      coordInterpOp]
    exact (Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hd).symm) _ _ fun _ ↦ rfl).symm
  calc |f x - coordInterpOp B d hd r f x|
      = ‖(g - Polynomial.Chebyshev.chebyshevZeroProjector (d - 1) g) t₀‖ := by
          rw [sub_apply, hgx, hproj, Real.norm_eq_abs]
    _ ≤ ‖g - Polynomial.Chebyshev.chebyshevZeroProjector (d - 1) g‖ :=
          ContinuousMap.norm_coe_le_norm _ t₀
    _ ≤ 4 * M * ρ ^ (-((d - 1 : ℕ) : ℤ)) / (ρ - 1) :=
          Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le hρ g hF_diff hF_ext hF_bound
            (d - 1)

/-- **Multivariate Bernstein-ellipse convergence of tensor-product Chebyshev interpolation**:
if `f` is continuous on `B.toSet` and every 1D slice
$t \mapsto f(\mathrm{update}_r(x, \mathrm{boxFromRef}(a_r, b_r, t)))$ extends holomorphically to
the open Bernstein ellipse `Complex.bernsteinEllipse ρ` ($\rho > 1$) with modulus at most `M`,
then for every $d \ge 1$ and every $x \in B$,
$$
  |f(x) - (I_B^{(d)} f)(x)| \le
    \frac{4 M}{\rho - 1} \left(\sum_{r=0}^{n-1} (2 d)^r\right) \rho^{-(d - 1)}.
$$ -/
theorem abs_sub_tensorChebyshevInterp_le {n : ℕ} (B : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    {ρ M : ℝ} (hρ : 1 < ρ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f B.toSet)
    (hslice : ∀ (r : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ B.toSet →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
        (∀ t : Set.Icc (-1 : ℝ) 1,
          F (t.val : ℂ) = (f (updateCoord x r (boxFromRef (B.lower r) (B.upper r) t.val)) : ℂ)) ∧
        ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B.toSet) :
    |f x - tensorChebyshevInterp B d hd f x| ≤
      (4 * M / (ρ - 1)) * (∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)) *
        ρ ^ (-((d - 1 : ℕ) : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul]
    have hzero : f x - tensorChebyshevInterp B d hd f x = 0 := by
      rw [← partialTensorInterp_n_eq]; exact sub_self (f x)
    rw [hzero, abs_zero]
  · obtain ⟨F₀, -, -, hFb₀⟩ := hslice ⟨0, hn⟩ B.center B.center_mem_toSet
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hFb₀ 0 (Complex.zero_mem_bernsteinEllipse hρ))
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
    have hE_nn : 0 ≤ 4 * M * ρ ^ (-((d - 1 : ℕ) : ℤ)) / (ρ - 1) := by positivity
    have htele :
        f x - tensorChebyshevInterp B d hd f x =
          ∑ r : Fin n,
            (partialTensorInterp B d hd r.val f x - partialTensorInterp B d hd (r.val +
                1) f x) := by
      rw [← partialTensorInterp_n_eq B d hd f x,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          partialTensorInterp B d hd k f x - partialTensorInterp B d hd (k + 1) f x),
        Finset.sum_range_sub' (fun k : ℕ ↦ partialTensorInterp B d hd k f x) n]
      rfl
    rw [htele]
    calc |∑ r : Fin n, (partialTensorInterp B d hd r.val f x -
            partialTensorInterp B d hd (r.val + 1) f x)|
        ≤ ∑ r : Fin n, |partialTensorInterp B d hd r.val f x -
            partialTensorInterp B d hd (r.val + 1) f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin n,
            (2 * (d : ℝ)) ^ (r : ℕ) * (4 * M * ρ ^ (-((d - 1 : ℕ) : ℤ)) / (ρ - 1)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [partialTensorInterp_comm_step B d hd f r.isLt x, ← partialTensorInterp_sub]
            refine abs_partialTensorInterp_le B d hd hE_nn (fun w hw ↦ ?_) r.val
              (Nat.le_of_lt r.isLt) x hx
            obtain ⟨F, hFd, hFe, hFb⟩ := hslice r w hw
            exact abs_sub_coordInterpOp_le B d hd hρ hf_cont r hw hFd hFe hFb
      _ = (4 * M / (ρ - 1)) * (∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)) *
            ρ ^ (-((d - 1 : ℕ) : ℤ)) := by rw [← Finset.sum_mul]; ring

end NumericalAnalysis

end
