module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial Growth Hierarchies and Euclidean Polynomial Evaluation

Polynomial growth hierarchies on seminormed spaces, canonical evaluation of
`MvPolynomial (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d)`, univariate restriction along lines,
asymptotic uniqueness, and the equivalence between polynomial growth order and total degree.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.HasGrowthOfOrder`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.HasAtMostPolynomialGrowth`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.HasQuadraticGrowth`: polynomial growth hierarchies on
  seminormed spaces.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.evalEuclidean`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.polyAlongLine`: canonical evaluation of
  `MvPolynomial (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d)` and univariate restriction along affine
  lines.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasQuadraticGrowth_iff_hasGrowthOfOrder_two`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.exists_abs_le_of_continuous_of_tendsto_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasGrowthOfOrder_add_iff_of_tendsto_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasAtMostPolynomialGrowth_add_iff_of_tendsto_zero`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.contDiff_evalEuclidean`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.continuous_evalEuclidean`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.differentiable_evalEuclidean`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.evalEuclidean_injective`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.evalEuclidean_smul_of_isHomogeneous`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.eval_polyAlongLine`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.natDegree_polyAlongLine_le`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.tendsto_add_smul_comap_norm_atTop`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.eq_of_tendsto_evalEuclidean_sub_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasGrowthOfOrder_evalEuclidean`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.totalDegree_le_of_hasGrowthOfOrder`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasGrowthOfOrder_evalEuclidean_iff`.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations **32** (2007), 1245–1260,
  DOI `10.1080/03605300600987306`.
- I. Athanasopoulos, L. A. Caffarelli, and S. Salsa, *The Structure of the Free Boundary for Lower
  Dimensional Obstacle Problems*, Amer. J. Math. **130** (2008), 485–498,
  DOI `10.1353/ajm.2008.0016`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics **68**, Amer. Math. Soc., 2005, DOI `10.1090/gsm/068`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter Metric Set
open scoped Topology

section PolynomialGrowth
variable {E : Type*} [SeminormedAddCommGroup E]

/-- `u : E → ℝ` has polynomial growth of order at most `m` if
`∃ C > 0, ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ m)`. -/
@[expose] def HasGrowthOfOrder (m : ℕ) (u : E → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ m)

theorem hasGrowthOfOrder_def (m : ℕ) (u : E → ℝ) :
    HasGrowthOfOrder m u ↔ ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ m) := Iff.rfl

theorem hasGrowthOfOrder_iff (m : ℕ) (u : E → ℝ) :
    HasGrowthOfOrder m u ↔ ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ m) := Iff.rfl

/-- `u : E → ℝ` has at most polynomial growth if it has growth of some finite order `m : ℕ`. -/
@[expose] def HasAtMostPolynomialGrowth (u : E → ℝ) : Prop := ∃ m : ℕ, HasGrowthOfOrder m u

theorem hasAtMostPolynomialGrowth_def (u : E → ℝ) :
    HasAtMostPolynomialGrowth u ↔ ∃ m : ℕ, HasGrowthOfOrder m u := Iff.rfl

theorem hasAtMostPolynomialGrowth_iff (u : E → ℝ) :
    HasAtMostPolynomialGrowth u ↔ ∃ m : ℕ, HasGrowthOfOrder m u := Iff.rfl

/-- `u : E → ℝ` has quadratic growth if `∃ C > 0, ∀ x, |u x| ≤ C * (‖x‖ ^ 2 + 1)`. -/
@[expose] def HasQuadraticGrowth (u : E → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (‖x‖ ^ 2 + 1)

theorem hasQuadraticGrowth_def (u : E → ℝ) :
    HasQuadraticGrowth u ↔ ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (‖x‖ ^ 2 + 1) := Iff.rfl

theorem hasQuadraticGrowth_iff (u : E → ℝ) :
    HasQuadraticGrowth u ↔ ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (‖x‖ ^ 2 + 1) := Iff.rfl

/-- Quadratic growth coincides with polynomial growth of order `2`. -/
@[simp, grind =]
theorem hasQuadraticGrowth_iff_hasGrowthOfOrder_two (u : E → ℝ) :
    HasQuadraticGrowth u ↔ HasGrowthOfOrder 2 u := by
  simp only [hasQuadraticGrowth_def, hasGrowthOfOrder_def, add_comm (‖_‖ ^ 2) 1]

private lemma pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    r ^ m ≤ 1 + r ^ n := by
  rcases le_total r 1 with hr1 | hr1
  · exact (pow_le_pow_left₀ hr hr1 m).trans ((one_pow m).le.trans
      (le_add_of_nonneg_right (pow_nonneg hr n)))
  · exact (pow_le_pow_right₀ hr1 hmn).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial growth of order `m` implies polynomial growth of any higher order `n ≥ m`. -/
theorem HasGrowthOfOrder.mono {m n : ℕ} {u : E → ℝ} (hmn : m ≤ n) (hu : HasGrowthOfOrder m u) :
    HasGrowthOfOrder n u := by
  obtain ⟨C, hC, hbound⟩ := hu
  refine ⟨2 * C, by positivity, fun x ↦ ?_⟩
  have h1 : 1 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ n) := by
    have := pow_le_one_add_pow (norm_nonneg x) hmn; linarith [pow_nonneg (norm_nonneg x) n]
  exact (hbound x).trans ((mul_le_mul_of_nonneg_left h1 hC.le).trans_eq (by ring))

/-- Polynomial growth of order `m` implies at-most-polynomial growth. -/
theorem HasGrowthOfOrder.hasAtMostPolynomialGrowth {m : ℕ} {u : E → ℝ}
    (hu : HasGrowthOfOrder m u) : HasAtMostPolynomialGrowth u := ⟨m, hu⟩

/-- Quadratic growth implies at-most-polynomial growth. -/
theorem HasQuadraticGrowth.hasAtMostPolynomialGrowth {u : E → ℝ}
    (hu : HasQuadraticGrowth u) : HasAtMostPolynomialGrowth u :=
  ⟨2, (hasQuadraticGrowth_iff_hasGrowthOfOrder_two u).mp hu⟩

/-- Globally bounded functions have polynomial growth of every order `m`. -/
theorem hasGrowthOfOrder_of_bdd (m : ℕ) {u : E → ℝ} {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    HasGrowthOfOrder m u :=
  ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x ↦
    ((hM x).trans (le_max_left M 1)).trans ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) m))
      (le_trans zero_le_one (le_max_right M 1))))⟩

@[simp] theorem hasGrowthOfOrder_zero (m : ℕ) : HasGrowthOfOrder m (0 : E → ℝ) :=
  hasGrowthOfOrder_of_bdd m (M := 0) fun _ ↦ by simp

/-- Constant functions have polynomial growth of every order `m`. -/
theorem hasGrowthOfOrder_const (m : ℕ) (c : ℝ) : HasGrowthOfOrder m (fun _ : E ↦ c) :=
  hasGrowthOfOrder_of_bdd m (M := |c|) fun _ ↦ le_rfl

/-- Closure of `HasGrowthOfOrder m` under addition. -/
theorem HasGrowthOfOrder.add {m : ℕ} {u v : E → ℝ}
    (hu : HasGrowthOfOrder m u) (hv : HasGrowthOfOrder m v) : HasGrowthOfOrder m (u + v) := by
  obtain ⟨Cu, hCu, hbu⟩ := hu; obtain ⟨Cv, hCv, hbv⟩ := hv
  exact ⟨Cu + Cv, add_pos hCu hCv, fun x ↦
    (abs_add_le _ _).trans ((add_le_add (hbu x) (hbv x)).trans_eq (add_mul ..).symm)⟩

/-- Closure of `HasGrowthOfOrder m` under negation. -/
theorem HasGrowthOfOrder.neg {m : ℕ} {u : E → ℝ} (hu : HasGrowthOfOrder m u) :
    HasGrowthOfOrder m (-u) :=
  let ⟨C, hC, hb⟩ := hu; ⟨C, hC, fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hb x⟩

/-- Closure of `HasGrowthOfOrder m` under subtraction. -/
theorem HasGrowthOfOrder.sub {m : ℕ} {u v : E → ℝ}
    (hu : HasGrowthOfOrder m u) (hv : HasGrowthOfOrder m v) : HasGrowthOfOrder m (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Closure of `HasGrowthOfOrder m` under scalar multiplication. -/
theorem HasGrowthOfOrder.smul {m : ℕ} {u : E → ℝ} (c : ℝ) (hu : HasGrowthOfOrder m u) :
    HasGrowthOfOrder m (c • u) := by
  obtain ⟨C, hC, hb⟩ := hu
  exact ⟨(|c| + 1) * C, mul_pos (by positivity) hC, fun x ↦ (abs_mul c (u x)).le.trans
    ((mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb x) (abs_nonneg _)
      (by positivity)).trans_eq (by ring))⟩

@[simp] theorem hasAtMostPolynomialGrowth_zero : HasAtMostPolynomialGrowth (0 : E → ℝ) :=
  ⟨0, hasGrowthOfOrder_zero 0⟩

/-- Constant functions have at most polynomial growth. -/
theorem hasAtMostPolynomialGrowth_const (c : ℝ) : HasAtMostPolynomialGrowth (fun _ : E ↦ c) :=
  ⟨0, hasGrowthOfOrder_const 0 c⟩

/-- Globally bounded functions have at most polynomial growth. -/
theorem hasAtMostPolynomialGrowth_of_bdd {u : E → ℝ} {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    HasAtMostPolynomialGrowth u := ⟨0, hasGrowthOfOrder_of_bdd 0 hM⟩

/-- Closure of `HasAtMostPolynomialGrowth` under addition. -/
theorem HasAtMostPolynomialGrowth.add {u v : E → ℝ}
    (hu : HasAtMostPolynomialGrowth u) (hv : HasAtMostPolynomialGrowth v) :
    HasAtMostPolynomialGrowth (u + v) := by
  obtain ⟨m, hm⟩ := hu; obtain ⟨n, hn⟩ := hv
  exact ⟨max m n, (hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))⟩

/-- Closure of `HasAtMostPolynomialGrowth` under negation. -/
theorem HasAtMostPolynomialGrowth.neg {u : E → ℝ} (hu : HasAtMostPolynomialGrowth u) :
    HasAtMostPolynomialGrowth (-u) := let ⟨m, hm⟩ := hu; ⟨m, hm.neg⟩

/-- Closure of `HasAtMostPolynomialGrowth` under subtraction. -/
theorem HasAtMostPolynomialGrowth.sub {u v : E → ℝ}
    (hu : HasAtMostPolynomialGrowth u) (hv : HasAtMostPolynomialGrowth v) :
    HasAtMostPolynomialGrowth (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Closure of `HasAtMostPolynomialGrowth` under scalar multiplication. -/
theorem HasAtMostPolynomialGrowth.smul {u : E → ℝ} (c : ℝ) (hu : HasAtMostPolynomialGrowth u) :
    HasAtMostPolynomialGrowth (c • u) := let ⟨m, hm⟩ := hu; ⟨m, hm.smul c⟩

theorem hasQuadraticGrowth_zero : HasQuadraticGrowth (0 : E → ℝ) :=
  (hasQuadraticGrowth_iff_hasGrowthOfOrder_two _).mpr (hasGrowthOfOrder_zero 2)

/-- Constant functions have quadratic growth. -/
theorem hasQuadraticGrowth_const (c : ℝ) : HasQuadraticGrowth (fun _ : E ↦ c) :=
  (hasQuadraticGrowth_iff_hasGrowthOfOrder_two _).mpr (hasGrowthOfOrder_const 2 c)

/-- Globally bounded functions have quadratic growth. -/
theorem hasQuadraticGrowth_of_bdd {u : E → ℝ} {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    HasQuadraticGrowth u :=
  (hasQuadraticGrowth_iff_hasGrowthOfOrder_two _).mpr (hasGrowthOfOrder_of_bdd 2 hM)

/-- Closure of `HasQuadraticGrowth` under addition. -/
theorem HasQuadraticGrowth.add {u v : E → ℝ}
    (hu : HasQuadraticGrowth u) (hv : HasQuadraticGrowth v) : HasQuadraticGrowth (u + v) := by
  rw [hasQuadraticGrowth_iff_hasGrowthOfOrder_two] at hu hv ⊢; exact hu.add hv

/-- Closure of `HasQuadraticGrowth` under negation. -/
theorem HasQuadraticGrowth.neg {u : E → ℝ} (hu : HasQuadraticGrowth u) :
    HasQuadraticGrowth (-u) := by
  rw [hasQuadraticGrowth_iff_hasGrowthOfOrder_two] at hu ⊢; exact hu.neg

/-- Closure of `HasQuadraticGrowth` under subtraction. -/
theorem HasQuadraticGrowth.sub {u v : E → ℝ}
    (hu : HasQuadraticGrowth u) (hv : HasQuadraticGrowth v) : HasQuadraticGrowth (u - v) := by
  rw [hasQuadraticGrowth_iff_hasGrowthOfOrder_two] at hu hv ⊢; exact hu.sub hv

/-- Closure of `HasQuadraticGrowth` under scalar multiplication. -/
theorem HasQuadraticGrowth.smul {u : E → ℝ} (c : ℝ) (hu : HasQuadraticGrowth u) :
    HasQuadraticGrowth (c • u) := by
  rw [hasQuadraticGrowth_iff_hasGrowthOfOrder_two] at hu ⊢; exact hu.smul c

/-- A continuous function on a proper seminormed space vanishing at infinity is globally
bounded. -/
theorem exists_abs_le_of_continuous_of_tendsto_zero [ProperSpace E] {u : E → ℝ}
    (hcont : Continuous u) (hlim : Tendsto u (Filter.comap norm atTop) (𝓝 0)) :
    ∃ M : ℝ, ∀ x, |u x| ≤ M := by
  have hev : ∀ᶠ x : E in Filter.comap norm atTop, |u x| < 1 := by
    filter_upwards [hlim (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hev)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, fun x ↦ ?_⟩
  rcases le_total ‖x‖ (max R 0) with hx | hx
  · have hMx : |u x| ≤ M := by
      simpa [Real.norm_eq_abs] using hM x (by simpa [Metric.mem_closedBall] using hx)
    exact hMx.trans (le_max_left M 1)
  · exact (hR ‖x‖ ((le_max_left R 0).trans hx) x rfl).le.trans (le_max_right M 1)

/-- Adding a continuous function vanishing at infinity preserves polynomial growth of order `m`. -/
theorem hasGrowthOfOrder_add_iff_of_tendsto_zero [ProperSpace E] (m : ℕ) {u v : E → ℝ}
    (hv_cont : Continuous v) (hv_lim : Tendsto v (Filter.comap norm atTop) (𝓝 0)) :
    HasGrowthOfOrder m (u + v) ↔ HasGrowthOfOrder m u := by
  obtain ⟨_, hM⟩ := exists_abs_le_of_continuous_of_tendsto_zero hv_cont hv_lim
  have hv := hasGrowthOfOrder_of_bdd m hM
  exact ⟨fun huv ↦ by simpa only [add_sub_cancel_right] using huv.sub hv, fun hu ↦ hu.add hv⟩

/-- Adding a continuous function vanishing at infinity preserves at-most-polynomial growth. -/
theorem hasAtMostPolynomialGrowth_add_iff_of_tendsto_zero [ProperSpace E] {u v : E → ℝ}
    (hv_cont : Continuous v) (hv_lim : Tendsto v (Filter.comap norm atTop) (𝓝 0)) :
    HasAtMostPolynomialGrowth (u + v) ↔ HasAtMostPolynomialGrowth u := by
  simp only [hasAtMostPolynomialGrowth_def,
    hasGrowthOfOrder_add_iff_of_tendsto_zero _ hv_cont hv_lim]

end PolynomialGrowth

section EvalEuclidean
variable {d : ℕ}

/-- Canonical evaluation of `p : MvPolynomial (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def evalEuclidean (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval x.ofLp p

theorem evalEuclidean_def (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean p x = MvPolynomial.eval x.ofLp p := rfl

@[simp, grind =] theorem evalEuclidean_zero (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (0 : MvPolynomial (Fin d) ℝ) x = 0 := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_one (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (1 : MvPolynomial (Fin d) ℝ) x = 1 := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_C (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) x = c := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_X (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) x = x i := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_add (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (p + q) x = evalEuclidean p x + evalEuclidean q x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_sub (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (p - q) x = evalEuclidean p x - evalEuclidean q x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_neg (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (-p) x = -evalEuclidean p x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_mul (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (p * q) x = evalEuclidean p x * evalEuclidean q x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_smul (c : ℝ) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (c • p) x = c * evalEuclidean p x := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, evalEuclidean_mul, evalEuclidean_C]

@[simp, grind =] theorem evalEuclidean_pow (p : MvPolynomial (Fin d) ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (p ^ n) x = evalEuclidean p x ^ n := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (∑ i ∈ s, f i) x = ∑ i ∈ s, evalEuclidean (f i) x := by simp [evalEuclidean_def]

@[simp, grind =] theorem evalEuclidean_monomial (s : Fin d →₀ ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean (MvPolynomial.monomial s c) x = c * ∏ i ∈ s.support, (x i) ^ (s i) := by
  simp [evalEuclidean_def, MvPolynomial.eval_monomial, Finsupp.prod]

/-- Every real multivariate polynomial defines a `C^n` function on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalEuclidean (p : MvPolynomial (Fin d) ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (evalEuclidean p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show evalEuclidean (MvPolynomial.C a : MvPolynomial (Fin d) ℝ) = fun _ ↦ a by ext; simp]
    exact contDiff_const
  | add p q hp hq =>
    rw [show evalEuclidean (p + q) = fun x ↦ evalEuclidean p x + evalEuclidean q x by ext; simp]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show evalEuclidean (p * MvPolynomial.X i) =
      fun x ↦ evalEuclidean p x * (EuclideanSpace.proj (𝕜 := ℝ) i) x by ext; simp]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Every real multivariate polynomial is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_evalEuclidean (p : MvPolynomial (Fin d) ℝ) : Continuous (evalEuclidean p) :=
  (contDiff_evalEuclidean p 0).continuous

/-- Every real multivariate polynomial is differentiable on `EuclideanSpace ℝ (Fin d)`. -/
theorem differentiable_evalEuclidean (p : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (evalEuclidean p) :=
  (contDiff_evalEuclidean p 1).differentiable (by norm_num)

/-- Evaluation of real multivariate polynomials on `EuclideanSpace ℝ (Fin d)` is injective. -/
theorem evalEuclidean_injective : Function.Injective (evalEuclidean (d := d)) := fun _ _ h ↦
  MvPolynomial.funext fun x ↦ by
    simpa [evalEuclidean_def] using congrFun h ((WithLp.equiv 2 (Fin d → ℝ)).symm x)

/-- Evaluating a degree-`k` homogeneous polynomial at `t • x` scales by `t ^ k`. -/
theorem evalEuclidean_smul_of_isHomogeneous {p : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidean p (t • x) = t ^ k * evalEuclidean p x := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  rw [evalEuclidean_sum, evalEuclidean_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ i ∈ s.support, s i = k := (hp.degree_eq_sum_deg_support hs).symm
  simp only [evalEuclidean_monomial, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- Restriction of a multivariate polynomial to the affine line `t ↦ x + t • e`, as an
`ℝ`-algebra homomorphism `MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ`. -/
@[expose] def polyAlongLine (x e : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X)

theorem polyAlongLine_def (x e : EuclideanSpace ℝ (Fin d)) :
    polyAlongLine x e =
      MvPolynomial.aeval (fun i : Fin d ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) :=
  rfl

/-- Evaluating `polyAlongLine x e r` at `t` equals evaluating `r` at `x + t • e`. -/
@[simp, grind =]
theorem eval_polyAlongLine (x e : EuclideanSpace ℝ (Fin d)) (r : MvPolynomial (Fin d) ℝ)
    (t : ℝ) : (polyAlongLine x e r).eval t = evalEuclidean r (x + t • e) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [polyAlongLine_def]
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X p₁ i h₁ =>
    rw [map_mul, Polynomial.eval_mul, h₁, evalEuclidean_mul, evalEuclidean_X]
    simp only [polyAlongLine_def, MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Restricting a multivariate polynomial to a line does not increase its degree. -/
theorem natDegree_polyAlongLine_le (x e : EuclideanSpace ℝ (Fin d))
    (r : MvPolynomial (Fin d) ℝ) : (polyAlongLine x e r).natDegree ≤ r.totalDegree := by
  conv_lhs => rw [← r.support_sum_monomial_coeff, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_def]
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Polynomial.algebraMap_eq, map_finsuppProd]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (MvPolynomial.le_totalDegree hs)
  dsimp only; rw [map_pow]
  have hlin : (polyAlongLine x e (MvPolynomial.X i)).natDegree ≤ 1 := by
    simp only [polyAlongLine_def, MvPolynomial.aeval_X]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  exact Polynomial.natDegree_pow_le.trans (by nlinarith)

private lemma coeff_polyAlongLine_zero (e : EuclideanSpace ℝ (Fin d)) (r : MvPolynomial (Fin d) ℝ)
    (k : ℕ) : (polyAlongLine 0 e r).coeff k = evalEuclidean (r.homogeneousComponent k) e := by
  have hdeg_hom : ∀ j, (polyAlongLine 0 e (r.homogeneousComponent j)).coeff k =
      if k = j then evalEuclidean (r.homogeneousComponent j) e else 0 := fun j ↦ by
    have hPj : polyAlongLine 0 e (r.homogeneousComponent j) =
        Polynomial.C (evalEuclidean (r.homogeneousComponent j) e) * Polynomial.X ^ j := by
      apply Polynomial.funext; intro t
      rw [eval_polyAlongLine, zero_add,
        evalEuclidean_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j r),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    rw [hPj, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  have hsum_coeff : ∀ n : ℕ, (∑ j ∈ Finset.range n,
      polyAlongLine 0 e (r.homogeneousComponent j)).coeff k =
      ∑ j ∈ Finset.range n, (polyAlongLine 0 e (r.homogeneousComponent j)).coeff k := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, Polynomial.coeff_add, ihn, Finset.sum_range_succ]
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent r, map_sum]
  rw [hsum_coeff]; simp only [hdeg_hom]
  by_cases hk : k ∈ Finset.range (r.totalDegree + 1)
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right (Ne.symm hjk))
      (fun h ↦ False.elim (h hk)), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ hk (by rw [h]; exact hj),
      MvPolynomial.homogeneousComponent_eq_zero k r (by simp at hk; omega), evalEuclidean_zero]

/-- For any nonzero direction `e`, the ray `t ↦ x + t • e` tends to infinity in norm as `t → ∞`. -/
theorem tendsto_add_smul_comap_norm_atTop (x : EuclideanSpace ℝ (Fin d))
    {e : EuclideanSpace ℝ (Fin d)} (he : e ≠ 0) :
    Tendsto (fun t : ℝ ↦ x + t • e) atTop (Filter.comap norm atTop) := by
  rw [tendsto_comap_iff]
  have hlin : Tendsto (fun t : ℝ ↦ t * ‖e‖ - ‖x‖) atTop atTop :=
    (Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr he) tendsto_id).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have htri := norm_sub_norm_le (t • e) (-x)
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht, add_comm (t • e) x] at htri
  dsimp only [Function.comp_def]; exact htri

/-- **Asymptotic uniqueness of multivariate polynomials**: if `d ≠ 0` and
`evalEuclidean p - evalEuclidean q → 0` as `‖x‖ → ∞`, then `p = q`. -/
theorem eq_of_tendsto_evalEuclidean_sub_zero [NeZero d] {p q : MvPolynomial (Fin d) ℝ}
    (hlim : Tendsto (evalEuclidean p - evalEuclidean q) (Filter.comap norm atTop) (𝓝 0)) :
    p = q := by
  suffices hr : p - q = 0 from sub_eq_zero.mp hr
  set r := p - q
  have hr_lim : Tendsto (evalEuclidean r) (Filter.comap norm atTop) (𝓝 0) :=
    hlim.congr fun x ↦ by simp [r, evalEuclidean_sub]
  have hzero_ne : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → evalEuclidean r x = 0 := fun x hx ↦ by
    let P := polyAlongLine 0 x r
    have hP : Tendsto (fun t : ℝ ↦ P.eval t) atTop (𝓝 0) :=
      (hr_lim.comp (tendsto_add_smul_comap_norm_atTop 0 hx)).congr fun t ↦ by
        simp [P, eval_polyAlongLine]
    have hP0 : P = 0 := by
      simpa using Polynomial.tendsto_atTop_nhds_iff.mp hP
    simpa [P, hP0] using (eval_polyAlongLine 0 x r 1).symm
  refine evalEuclidean_injective (funext fun x ↦ ?_)
  by_cases hx : x = 0
  · subst hx
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he : e ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h0
      simp [e] at this
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • e) atTop (𝓝 0) := by
      simpa only [zero_smul] using hinv.smul_const e
    have hval := ((continuous_evalEuclidean r).tendsto 0).comp hseq
    rw [show (evalEuclidean r ∘ fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • e) = fun _ ↦ 0 from
      funext fun n ↦ hzero_ne _ (smul_ne_zero (inv_ne_zero (by positivity)) he)] at hval
    simpa using tendsto_nhds_unique hval tendsto_const_nhds
  · simpa using hzero_ne x hx

/-- Every multivariate polynomial has polynomial growth of order equal to its `totalDegree`. -/
theorem hasGrowthOfOrder_evalEuclidean (p : MvPolynomial (Fin d) ℝ) :
    HasGrowthOfOrder p.totalDegree (evalEuclidean p) := by
  refine ⟨1 + ∑ s ∈ p.support, |p.coeff s|, by positivity, fun x ↦ ?_⟩
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  rw [evalEuclidean_sum]
  calc |∑ s ∈ p.support, evalEuclidean (MvPolynomial.monomial s (p.coeff s)) x|
      ≤ ∑ s ∈ p.support, |p.coeff s| * (1 + ‖x‖ ^ p.totalDegree) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s hs ↦ by
          rw [evalEuclidean_monomial, abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hprod : ∏ i ∈ s.support, |(x i) ^ (s i)| ≤ ‖x‖ ^ (∑ i ∈ s.support, s i) := by
            simp_rw [abs_pow, ← Finset.prod_pow_eq_pow_sum]
            exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg (x i)) (s i)) fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg (x i))
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (s i)
          exact hprod.trans (pow_le_one_add_pow (norm_nonneg x) (MvPolynomial.le_totalDegree hs))
    _ ≤ (1 + ∑ s ∈ p.support, |p.coeff s|) * (1 + ‖x‖ ^ p.totalDegree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Every multivariate polynomial has at most polynomial growth. -/
theorem hasAtMostPolynomialGrowth_evalEuclidean (p : MvPolynomial (Fin d) ℝ) :
    HasAtMostPolynomialGrowth (evalEuclidean p) :=
  (hasGrowthOfOrder_evalEuclidean p).hasAtMostPolynomialGrowth

/-- If `evalEuclidean p` has polynomial growth of order `m`, then `p.totalDegree ≤ m`. -/
theorem totalDegree_le_of_hasGrowthOfOrder {p : MvPolynomial (Fin d) ℝ} {m : ℕ}
    (h : HasGrowthOfOrder m (evalEuclidean p)) : p.totalDegree ≤ m := by
  by_contra hlt; push Not at hlt
  set k := p.totalDegree
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le m) hlt
  have hpk_ne : p.homogeneousComponent k ≠ 0 := by
    have hp_ne : p ≠ 0 := fun hp0 ↦ by simp [k, hp0] at hk_pos
    obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.mpr hp_ne) (fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e)
    intro h0
    have hc : (p.homogeneousComponent k).coeff s = 0 := by simp [h0]
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by
      change (∑ i ∈ s.support, s i) = p.totalDegree
      simpa [MvPolynomial.totalDegree, Finsupp.sum] using hs_eq.symm)] at hc
    exact (MvPolynomial.mem_support_iff.mp hs_mem) hc
  obtain ⟨x, hx⟩ :
      ∃ x : EuclideanSpace ℝ (Fin d), evalEuclidean (p.homogeneousComponent k) x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpk_ne (evalEuclidean_injective (funext fun x ↦ by simp [hall x]))
  obtain ⟨C, hC, hbound⟩ := h
  let P := polyAlongLine 0 x p
  have hPk : P.coeff k ≠ 0 := by rwa [coeff_polyAlongLine_zero]
  let Q : Polynomial ℝ := Polynomial.C C * (1 + Polynomial.C (‖x‖ ^ m) * Polynomial.X ^ m)
  have hQdeg : Q.natDegree ≤ m :=
    (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_add_le _ _).trans <|
      max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  have hlt_deg : Q.degree < P.degree :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree <| lt_of_le_of_lt (WithBot.coe_le_coe.mpr hQdeg)
      (lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hlt) (Polynomial.le_degree_of_ne_zero hPk))
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Q] at this; linarith
    · simp [Q, zero_pow hm.ne', hC.ne'] at this
  have hdiv := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt hlt_deg hQ_ne
  have hle : ∀ᶠ t : ℝ in atTop, |P.eval t / Q.eval t| ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hPeval : P.eval t = evalEuclidean p (t • x) := by simp [P, eval_polyAlongLine]
    have hQeval : Q.eval t = C * (1 + ‖t • x‖ ^ m) := by
      simp [Q, norm_smul, Real.norm_of_nonneg ht, mul_pow, mul_comm (t ^ m)]
    have hQpos : 0 < Q.eval t := by rw [hQeval]; positivity
    rw [hPeval, abs_div, abs_of_pos hQpos, div_le_one hQpos, hQeval]
    exact hbound (t • x)
  obtain ⟨_, ht1, ht2⟩ := (hle.and (hdiv.eventually_gt_atTop 1)).exists
  linarith

/-- `evalEuclidean p` has growth of order `m` iff `p.totalDegree ≤ m`. -/
@[simp, grind =]
theorem hasGrowthOfOrder_evalEuclidean_iff {p : MvPolynomial (Fin d) ℝ} {m : ℕ} :
    HasGrowthOfOrder m (evalEuclidean p) ↔ p.totalDegree ≤ m :=
  ⟨totalDegree_le_of_hasGrowthOfOrder, fun h ↦ (hasGrowthOfOrder_evalEuclidean p).mono h⟩

end EvalEuclidean

section GrowthWitnesses

/-- Positive witness: `x ↦ (x 0) ^ 2` on `EuclideanSpace ℝ (Fin 2)` has quadratic growth. -/
private theorem hasQuadraticGrowth_coord_sq_witness :
    HasQuadraticGrowth (evalEuclidean ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2)) :=
  (hasQuadraticGrowth_iff_hasGrowthOfOrder_two _).mpr <|
    hasGrowthOfOrder_evalEuclidean_iff.mpr (by simp)

/-- Negative witness: `x ↦ (x 0) ^ 3` on `EuclideanSpace ℝ (Fin 2)` does not have quadratic
growth. -/
private theorem not_hasQuadraticGrowth_coord_cube_witness :
    ¬ HasQuadraticGrowth (evalEuclidean ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 3)) := by
  rw [hasQuadraticGrowth_iff_hasGrowthOfOrder_two, hasGrowthOfOrder_evalEuclidean_iff]; simp

/-- Negative witness: `x ↦ Real.exp (x 0)` on `EuclideanSpace ℝ (Fin 2)` does not have at most
polynomial growth. -/
private theorem not_hasAtMostPolynomialGrowth_exp_witness :
    ¬ HasAtMostPolynomialGrowth (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0)) := by
  rintro ⟨m, C, hC, hbound⟩
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hdom : Tendsto (fun t : ℝ ↦ C * ((1 + t ^ m) * Real.exp (-t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t ^ m) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [add_mul] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m)
    simpa only [mul_zero] using h1.const_mul C
  obtain ⟨t, ht0, htlt⟩ :=
    ((Filter.eventually_ge_atTop (0 : ℝ)).and (hdom.eventually (gt_mem_nhds zero_lt_one))).exists
  have hb := hbound (t • e)
  dsimp only at hb
  rw [PiLp.smul_apply, smul_eq_mul, show e 0 = 1 by simp [e], mul_one,
    abs_of_pos (Real.exp_pos t), norm_smul, Real.norm_of_nonneg ht0,
    show ‖e‖ = 1 by simp [e], mul_one] at hb
  have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-t)).le
  have hCpos : 0 < C := hC
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_assoc] at hmul
  linarith

end GrowthWitnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
