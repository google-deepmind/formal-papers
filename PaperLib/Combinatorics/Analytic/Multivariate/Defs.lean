module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Multivariate Analytic Combinatorics: Core Definitions

Foundational carriers and analytic invariants for multivariate analytic combinatorics of formal
power series with non-negative coefficients, support lattices, periodicity, polydisc evaluation,
Boltzmann tilted probability distributions, cumulant expansions, and Gaussian orthant integrals.

## Main declarations

- `Real.expVec`: coordinatewise exponential map `(Fin d → ℝ) → (Fin d → ℝ)`.
- `Complex.torusPoint`, `Complex.closedPolydisc`, `Complex.polydiscTorus`: torus parameterization,
  closed polydisc, and distinguished boundary torus in `ℂ^d`.
- `PowerSeries.IsQPeriodic`, `PowerSeries.IsAperiodic`: univariate $q$-periodicity and aperiodicity
  of formal power series supports.
- `MvPowerSeries.HasNonnegCoeffs`: predicate class for multivariate power series with non-negative
  coefficients.
- `MvPowerSeries.coeffSupport`, `MvPowerSeries.diffSupport`, `MvPowerSeries.diffSupportSpan`,
  `MvPowerSeries.supportRank`, `MvPowerSeries.HasFullRank`: coefficient support, difference set,
  real span, support rank, and full-rank predicate.
- `MvPowerSeries.IsQPeriodic`, `MvPowerSeries.IsAperiodic`: multivariate $q$-periodicity and
  aperiodicity.
- `MvPowerSeries.OnClosedPolydisc`, `MvPowerSeries.ConvergesNear`,
  `MvPowerSeries.logConvDomain`, `MvPowerSeries.evalReal`, `MvPowerSeries.evalComplex`:
  absolute convergence on closed polydiscs and open neighborhoods, logarithmic convergence domain,
  and real/complex series evaluation.
- `MvPowerSeries.geomProdSeries`, `MvPowerSeries.divProdOneSub`: multivariate all-ones geometric
  series $\prod_j (1 - z_j)^{-1}$ and division by $\prod_j (1 - z_j)$.
- `MvPowerSeries.boltzmannWeight`, `MvPowerSeries.boltzmannProb`, `MvPowerSeries.cumulantGF`,
  `MvPowerSeries.cumulantGrad`, `MvPowerSeries.cumulantHessian`,
  `MvPowerSeries.cumulantThirdMoment`, `MvPowerSeries.cumulantCubicPoly`: Boltzmann weights,
  probabilities, cumulant generating function, gradient, Hessian, and third-order cumulant forms.
- `MvPowerSeries.subcriticalSet`, `MvPowerSeries.criticalSet`, `MvPowerSeries.supercriticalSet`,
  `MvPowerSeries.criticalInvSubmatrix`, `MvPowerSeries.padFromCritical`,
  `MvPowerSeries.gaussianOrthantIntegral`: critical coordinate partitions, principal submatrix of
  the inverse Hessian, zero-padding from critical coordinates, and Gaussian orthant integral.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-- Coordinatewise real exponential map $t \mapsto (e^{t_1}, \dots, e^{t_d})$. -/
noncomputable def expVec {d : ℕ} (t : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ Real.exp (t j)

/-- Unfolding definition of `Real.expVec`. -/
theorem expVec_def {d : ℕ} (t : Fin d → ℝ) :
    expVec t = fun j ↦ Real.exp (t j) := by
  rfl

@[simp, grind =]
theorem expVec_apply {d : ℕ} (t : Fin d → ℝ) (j : Fin d) :
    expVec t j = Real.exp (t j) := by
  rfl

@[simp]
theorem expVec_zero {d : ℕ} :
    expVec (0 : Fin d → ℝ) = fun _ ↦ 1 := by
  ext j
  simp

/-- Coordinatewise exponential converts addition of vectors into pointwise multiplication. -/
theorem expVec_add {d : ℕ} (s t : Fin d → ℝ) :
    expVec (s + t) = expVec s * expVec t := by
  ext j
  simp [Real.exp_add]

/-- Every coordinate of `Real.expVec t` is strictly positive. -/
theorem expVec_pos {d : ℕ} (t : Fin d → ℝ) (j : Fin d) :
    0 < expVec t j :=
  Real.exp_pos (t j)

/-- The coordinatewise exponential map `Real.expVec` is injective. -/
theorem expVec_injective {d : ℕ} :
    Function.Injective (expVec : (Fin d → ℝ) → (Fin d → ℝ)) := by
  intro s t h
  ext j
  exact Real.exp_injective (congr_fun h j)

end Real

namespace Complex

/-- Point on the $d$-dimensional torus in $\mathbb{C}^d$ with radii $\zeta$ and angles $\theta$,
given coordinatewise by $\zeta_j e^{i \theta_j}$. -/
noncomputable def torusPoint {d : ℕ} (ζ θ : Fin d → ℝ) : Fin d → ℂ :=
  fun j ↦ (ζ j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))

/-- Unfolding definition of `Complex.torusPoint`. -/
theorem torusPoint_def {d : ℕ} (ζ θ : Fin d → ℝ) :
    torusPoint ζ θ = fun j ↦ (ζ j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
  rfl

@[simp, grind =]
theorem torusPoint_apply {d : ℕ} (ζ θ : Fin d → ℝ) (j : Fin d) :
    torusPoint ζ θ j = (ζ j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
  rfl

@[simp]
theorem torusPoint_zero_right {d : ℕ} (ζ : Fin d → ℝ) :
    torusPoint ζ 0 = fun j ↦ (ζ j : ℂ) := by
  ext j
  simp

/-- The norm of the $j$-th coordinate of `Complex.torusPoint ζ θ` equals $|\zeta_j|$. -/
theorem norm_torusPoint_apply {d : ℕ} (ζ θ : Fin d → ℝ) (j : Fin d) :
    ‖torusPoint ζ θ j‖ = |ζ j| := by
  rw [torusPoint_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- When $\zeta$ has non-negative coordinates, the $j$-th coordinate of `Complex.torusPoint ζ θ`
has norm $\zeta_j$. -/
theorem norm_torusPoint_apply_of_nonneg {d : ℕ} {ζ : Fin d → ℝ}
    (hζ : ∀ j, 0 ≤ ζ j) (θ : Fin d → ℝ) (j : Fin d) :
    ‖torusPoint ζ θ j‖ = ζ j := by
  rw [norm_torusPoint_apply, abs_of_nonneg (hζ j)]

/-- The closed polydisc $\overline{D}(\zeta) = \{z \in \mathbb{C}^d : \|z_j\| \le \zeta_j\}$
with polyradius $\zeta$. -/
def closedPolydisc {d : ℕ} (ζ : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ j : Fin d, ‖z j‖ ≤ ζ j}

/-- Unfolding definition of `Complex.closedPolydisc`. -/
theorem closedPolydisc_def {d : ℕ} (ζ : Fin d → ℝ) :
    closedPolydisc ζ = {z | ∀ j : Fin d, ‖z j‖ ≤ ζ j} := by
  rfl

@[simp, grind =]
theorem mem_closedPolydisc_iff {d : ℕ} {ζ : Fin d → ℝ} {z : Fin d → ℂ} :
    z ∈ closedPolydisc ζ ↔ ∀ j : Fin d, ‖z j‖ ≤ ζ j := by
  rfl

/-- For non-negative polyradius $\zeta$, the real point $\zeta$ embedded in $\mathbb{C}^d$
lies in `Complex.closedPolydisc ζ`. -/
theorem real_mem_closedPolydisc {d : ℕ} {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) :
    (fun j ↦ (ζ j : ℂ)) ∈ closedPolydisc ζ := by
  intro j
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hζ j)]

/-- The distinguished boundary torus $T(\zeta) = \{z \in \mathbb{C}^d : \|z_j\| = \zeta_j\}$
of the polydisc with polyradius $\zeta$. -/
def polydiscTorus {d : ℕ} (ζ : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ j : Fin d, ‖z j‖ = ζ j}

/-- Unfolding definition of `Complex.polydiscTorus`. -/
theorem polydiscTorus_def {d : ℕ} (ζ : Fin d → ℝ) :
    polydiscTorus ζ = {z | ∀ j : Fin d, ‖z j‖ = ζ j} := by
  rfl

@[simp, grind =]
theorem mem_polydiscTorus_iff {d : ℕ} {ζ : Fin d → ℝ} {z : Fin d → ℂ} :
    z ∈ polydiscTorus ζ ↔ ∀ j : Fin d, ‖z j‖ = ζ j := by
  rfl

/-- The distinguished boundary torus `Complex.polydiscTorus ζ` is contained in
`Complex.closedPolydisc ζ`. -/
theorem polydiscTorus_subset_closedPolydisc {d : ℕ} (ζ : Fin d → ℝ) :
    polydiscTorus ζ ⊆ closedPolydisc ζ :=
  fun _ hz j ↦ (hz j).le

/-- Every parameterized torus point `Complex.torusPoint ζ θ` with non-negative radii $\zeta$
lies on `Complex.polydiscTorus ζ`. -/
theorem torusPoint_mem_polydiscTorus {d : ℕ} {ζ : Fin d → ℝ}
    (hζ : ∀ j, 0 ≤ ζ j) (θ : Fin d → ℝ) :
    torusPoint ζ θ ∈ polydiscTorus ζ :=
  fun j ↦ norm_torusPoint_apply_of_nonneg hζ θ j

end Complex

namespace PowerSeries

/-- A univariate formal power series $B(z) = \sum_{n \ge 0} b_n z^n$ is $q$-periodic if all
indices $n$ with $b_n \neq 0$ lie in a single residue class $r + q \mathbb{N}$. -/
def IsQPeriodic {R : Type*} [Semiring R] (B : PowerSeries R) (q : ℕ) : Prop :=
  ∃ r : ℕ, ∀ n : ℕ, PowerSeries.coeff n B ≠ 0 → ∃ k : ℕ, n = r + q * k

/-- Unfolding definition of `PowerSeries.IsQPeriodic`. -/
theorem isQPeriodic_def {R : Type*} [Semiring R] (B : PowerSeries R) (q : ℕ) :
    B.IsQPeriodic q ↔ ∃ r : ℕ, ∀ n : ℕ, PowerSeries.coeff n B ≠ 0 → ∃ k : ℕ, n = r + q * k := by
  rfl

/-- A univariate formal power series $B(z)$ is aperiodic if it is not $q$-periodic for any
integer $q \ge 2$. -/
def IsAperiodic {R : Type*} [Semiring R] (B : PowerSeries R) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ¬ B.IsQPeriodic q

/-- Unfolding definition of `PowerSeries.IsAperiodic`. -/
theorem isAperiodic_def {R : Type*} [Semiring R] (B : PowerSeries R) :
    B.IsAperiodic ↔ ∀ q : ℕ, 2 ≤ q → ¬ B.IsQPeriodic q := by
  rfl

end PowerSeries

namespace MvPowerSeries

/-- Predicate class asserting that every coefficient of a multivariate formal power series $B$
is non-negative. -/
class HasNonnegCoeffs {σ R : Type*} [Semiring R] [LE R] (B : MvPowerSeries σ R) : Prop where
  /-- Every coefficient of $B$ is non-negative. -/
  coeff_nonneg : ∀ n : σ →₀ ℕ, 0 ≤ MvPowerSeries.coeff n B

/-- Unfolding characterization of `MvPowerSeries.HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_def {σ R : Type*} [Semiring R] [LE R] (B : MvPowerSeries σ R) :
    B.HasNonnegCoeffs ↔ ∀ n : σ →₀ ℕ, 0 ≤ MvPowerSeries.coeff n B :=
  ⟨fun h ↦ h.coeff_nonneg, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem hasNonnegCoeffs_iff {σ R : Type*} [Semiring R] [LE R] {B : MvPowerSeries σ R} :
    B.HasNonnegCoeffs ↔ ∀ n : σ →₀ ℕ, 0 ≤ MvPowerSeries.coeff n B :=
  hasNonnegCoeffs_def B

/-- Extracts non-negativity of the $n$-th coefficient from `[B.HasNonnegCoeffs]`. -/
theorem coeff_nonneg_of_hasNonnegCoeffs {σ R : Type*} [Semiring R] [LE R]
    (B : MvPowerSeries σ R) [h : B.HasNonnegCoeffs] (n : σ →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff n B :=
  h.coeff_nonneg n

/-- The zero multivariate power series has non-negative coefficients. -/
instance instHasNonnegCoeffsZero {σ R : Type*} [Semiring R] [Preorder R] :
    (0 : MvPowerSeries σ R).HasNonnegCoeffs where
  coeff_nonneg _ := by simp

/-- The multiplicative identity multivariate power series $1$ has non-negative coefficients. -/
instance instHasNonnegCoeffsOne {σ R : Type*} [Semiring R] [Preorder R] [ZeroLEOneClass R] :
    (1 : MvPowerSeries σ R).HasNonnegCoeffs where
  coeff_nonneg n := by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

/-- Every coordinate variable $X_i$ has non-negative coefficients. -/
instance instHasNonnegCoeffsX {σ R : Type*} [Semiring R] [Preorder R] [ZeroLEOneClass R]
    (i : σ) : (MvPowerSeries.X i : MvPowerSeries σ R).HasNonnegCoeffs where
  coeff_nonneg n := by
    classical
    rw [MvPowerSeries.coeff_X]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

/-- Non-negativity of coefficients is preserved under addition of multivariate power series. -/
instance instHasNonnegCoeffsAdd {σ R : Type*} [Semiring R] [Preorder R] [AddLeftMono R]
    (B₁ B₂ : MvPowerSeries σ R) [B₁.HasNonnegCoeffs] [B₂.HasNonnegCoeffs] :
    (B₁ + B₂).HasNonnegCoeffs where
  coeff_nonneg n := by
    rw [map_add]
    exact add_nonneg (coeff_nonneg_of_hasNonnegCoeffs B₁ n) (coeff_nonneg_of_hasNonnegCoeffs B₂ n)

/-- Non-negativity of coefficients is preserved under Cauchy multiplication of multivariate
power series. -/
instance instHasNonnegCoeffsMul {σ R : Type*} [Semiring R] [PartialOrder R] [PosMulMono R]
    [AddLeftMono R] (B₁ B₂ : MvPowerSeries σ R) [B₁.HasNonnegCoeffs] [B₂.HasNonnegCoeffs] :
    (B₁ * B₂).HasNonnegCoeffs where
  coeff_nonneg n := by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B₁ p.1) (coeff_nonneg_of_hasNonnegCoeffs B₂ p.2)

/-- Non-negativity of coefficients is preserved under natural powers of a multivariate
power series. -/
instance instHasNonnegCoeffsPow {σ R : Type*} [Semiring R] [PartialOrder R] [PosMulMono R]
    [AddLeftMono R] [ZeroLEOneClass R] (B : MvPowerSeries σ R) [B.HasNonnegCoeffs] (k : ℕ) :
    (B ^ k).HasNonnegCoeffs := by
  induction k with
  | zero =>
    rw [pow_zero]
    infer_instance
  | succ k ih =>
    rw [pow_succ]
    exact instHasNonnegCoeffsMul (B ^ k) B

/-- A constant multivariate power series $C(c)$ with $c \ge 0$ has non-negative coefficients. -/
theorem hasNonnegCoeffs_C {σ R : Type*} [Semiring R] [Preorder R] {c : R} (hc : 0 ≤ c) :
    (MvPowerSeries.C c : MvPowerSeries σ R).HasNonnegCoeffs where
  coeff_nonneg n := by
    classical
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact hc
    · exact le_rfl

/-- A monomial multivariate power series with non-negative coefficient $c \ge 0$ has
non-negative coefficients. -/
theorem hasNonnegCoeffs_monomial {σ R : Type*} [Semiring R] [Preorder R]
    {n : σ →₀ ℕ} {c : R} (hc : 0 ≤ c) :
    (MvPowerSeries.monomial n c : MvPowerSeries σ R).HasNonnegCoeffs where
  coeff_nonneg m := by
    classical
    rw [MvPowerSeries.coeff_monomial]
    split_ifs
    · exact hc
    · exact le_rfl

/-- Scalar multiplication by a non-negative scalar $c \ge 0$ preserves non-negativity of
coefficients. -/
theorem hasNonnegCoeffs_smul {σ R : Type*} [Semiring R] [PartialOrder R] [PosMulMono R]
    {c : R} (hc : 0 ≤ c) (B : MvPowerSeries σ R) [B.HasNonnegCoeffs] :
    (c • B).HasNonnegCoeffs where
  coeff_nonneg n := by
    rw [MvPowerSeries.coeff_smul]
    exact mul_nonneg hc (coeff_nonneg_of_hasNonnegCoeffs B n)

/-- A finite sum of multivariate power series with non-negative coefficients has non-negative
coefficients. -/
theorem hasNonnegCoeffs_sum {ι σ R : Type*} [Semiring R] [Preorder R] [AddLeftMono R]
    (s : Finset ι) (f : ι → MvPowerSeries σ R) (hf : ∀ i ∈ s, (f i).HasNonnegCoeffs) :
    (∑ i ∈ s, f i).HasNonnegCoeffs where
  coeff_nonneg n := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i hi ↦ (hf i hi).coeff_nonneg n

/-- There exists a nonzero real multivariate power series with non-negative coefficients. -/
theorem exists_hasNonnegCoeffs_real {σ : Type*} :
    ∃ B : MvPowerSeries σ ℝ, B ≠ 0 ∧ B.HasNonnegCoeffs :=
  ⟨1, one_ne_zero, inferInstance⟩

/-- There exists a real multivariate power series that does not have non-negative coefficients. -/
theorem exists_not_hasNonnegCoeffs_real {σ : Type*} :
    ∃ B : MvPowerSeries σ ℝ, ¬ B.HasNonnegCoeffs := by
  refine ⟨MvPowerSeries.C (-1 : ℝ), ?_⟩
  rw [hasNonnegCoeffs_iff]
  intro h
  have h0 := h 0
  rw [MvPowerSeries.coeff_zero_C] at h0
  linarith

/-- The coefficient support $\mathrm{supp}(B) = \{n \in \mathbb{N}^{(\sigma)} : b_n \neq 0\}$ of a
multivariate formal power series $B$. -/
def coeffSupport {σ R : Type*} [Semiring R] (B : MvPowerSeries σ R) : Set (σ →₀ ℕ) :=
  {n | MvPowerSeries.coeff n B ≠ 0}

/-- Unfolding definition of `MvPowerSeries.coeffSupport`. -/
theorem coeffSupport_def {σ R : Type*} [Semiring R] (B : MvPowerSeries σ R) :
    B.coeffSupport = {n | MvPowerSeries.coeff n B ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_coeffSupport_iff {σ R : Type*} [Semiring R] {B : MvPowerSeries σ R} {n : σ →₀ ℕ} :
    n ∈ B.coeffSupport ↔ MvPowerSeries.coeff n B ≠ 0 := by
  rfl

@[simp]
theorem coeffSupport_zero {σ R : Type*} [Semiring R] :
    (0 : MvPowerSeries σ R).coeffSupport = ∅ := by
  ext n
  simp

/-- The coefficient support of a multivariate formal power series $B$ is nonempty if and only if
$B \neq 0$. -/
theorem coeffSupport_nonempty_iff {σ R : Type*} [Semiring R] {B : MvPowerSeries σ R} :
    B.coeffSupport.Nonempty ↔ B ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, Set.eq_empty_iff_forall_notMem]
  simp [MvPowerSeries.ext_iff]

/-- The support difference set $\mathrm{supp}(B) - \mathrm{supp}(B) \subseteq \mathbb{Z}^d$ of a
$d$-variate formal power series $B$. -/
def diffSupport {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    Set (Fin d → ℤ) :=
  {v | ∃ n ∈ B.coeffSupport, ∃ m ∈ B.coeffSupport, v = fun j ↦ (n j : ℤ) - (m j : ℤ)}

/-- Unfolding definition of `MvPowerSeries.diffSupport`. -/
theorem diffSupport_def {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.diffSupport =
      {v | ∃ n ∈ B.coeffSupport, ∃ m ∈ B.coeffSupport, v = fun j ↦ (n j : ℤ) - (m j : ℤ)} := by
  rfl

@[simp, grind =]
theorem mem_diffSupport_iff {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {v : Fin d → ℤ} :
    v ∈ B.diffSupport ↔
      ∃ n ∈ B.coeffSupport, ∃ m ∈ B.coeffSupport, v = fun j ↦ (n j : ℤ) - (m j : ℤ) := by
  rfl

/-- For any nonzero $d$-variate formal power series $B$, the zero vector lies in
`MvPowerSeries.diffSupport B`. -/
theorem zero_mem_diffSupport_of_ne_zero {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} (hB : B ≠ 0) :
    (0 : Fin d → ℤ) ∈ B.diffSupport := by
  obtain ⟨n, hn⟩ := coeffSupport_nonempty_iff.mpr hB
  refine ⟨n, hn, n, hn, ?_⟩
  ext j
  simp

/-- The difference support `MvPowerSeries.diffSupport B` is symmetric under negation. -/
theorem neg_mem_diffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {v : Fin d → ℤ} (hv : v ∈ B.diffSupport) :
    (-v) ∈ B.diffSupport := by
  rcases hv with ⟨n, hn, m, hm, rfl⟩
  refine ⟨m, hm, n, hn, ?_⟩
  ext j
  simp

/-- The $\mathbb{R}$-linear subspace of $\mathbb{R}^d$ spanned by the difference support
`MvPowerSeries.diffSupport B`. -/
noncomputable def diffSupportSpan {d : ℕ} {R : Type*} [Semiring R]
    (B : MvPowerSeries (Fin d) R) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' B.diffSupport)

/-- Unfolding definition of `MvPowerSeries.diffSupportSpan`. -/
theorem diffSupportSpan_def {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.diffSupportSpan =
      Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' B.diffSupport) := by
  rfl

/-- The support rank $\mathrm{rank}(B)$ of a $d$-variate formal power series $B$, defined as the
dimension of `MvPowerSeries.diffSupportSpan B` in $\mathbb{R}^d$. -/
noncomputable def supportRank {d : ℕ} {R : Type*} [Semiring R]
    (B : MvPowerSeries (Fin d) R) : ℕ :=
  Module.finrank ℝ B.diffSupportSpan

/-- Unfolding definition of `MvPowerSeries.supportRank`. -/
theorem supportRank_def {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.supportRank = Module.finrank ℝ B.diffSupportSpan := by
  rfl

/-- The support rank of a $d$-variate formal power series is at most $d$. -/
theorem supportRank_le {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.supportRank ≤ d := by
  rw [supportRank_def]
  calc
    Module.finrank ℝ B.diffSupportSpan ≤ Module.finrank ℝ (Fin d → ℝ) :=
      Submodule.finrank_le B.diffSupportSpan
    _ = d := Module.finrank_fin_fun ℝ

@[simp]
theorem supportRank_zero {d : ℕ} {R : Type*} [Semiring R] :
    (0 : MvPowerSeries (Fin d) R).supportRank = 0 := by
  have hdiff : (0 : MvPowerSeries (Fin d) R).diffSupport = ∅ := by
    ext v
    simp
  have hspan : (0 : MvPowerSeries (Fin d) R).diffSupportSpan = ⊥ := by
    rw [diffSupportSpan_def, hdiff, Set.image_empty, Submodule.span_empty]
  rw [supportRank_def, hspan, finrank_bot]

/-- A $d$-variate formal power series $B$ has full support rank if $\mathrm{rank}(B) = d$. -/
def HasFullRank {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) : Prop :=
  B.supportRank = d

/-- Unfolding definition of `MvPowerSeries.HasFullRank`. -/
theorem hasFullRank_def {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.HasFullRank ↔ B.supportRank = d := by
  rfl

@[simp, grind =]
theorem hasFullRank_iff {d : ℕ} {R : Type*} [Semiring R] {B : MvPowerSeries (Fin d) R} :
    B.HasFullRank ↔ B.supportRank = d := by
  rfl

/-- A $d$-variate formal power series $B$ has full support rank if and only if its difference
support spans all of $\mathbb{R}^d$. -/
theorem hasFullRank_iff_diffSupportSpan_eq_top {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} :
    B.HasFullRank ↔ B.diffSupportSpan = ⊤ := by
  rw [hasFullRank_iff, supportRank_def]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fin_fun]
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]

/-- A $d$-variate formal power series $B$ is $q$-periodic if there exist a direction vector
$p \in \mathbb{N}^d$ not divisible by $q$ and a residue $r \in \mathbb{N}$ such that
$\sum_j p_j n_j \in r + q \mathbb{N}$ for every $n \in \mathrm{supp}(B)$. -/
def IsQPeriodic {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) (q : ℕ) : Prop :=
  ∃ (p : Fin d → ℕ) (r : ℕ),
    (∃ j : Fin d, ¬ (q ∣ p j)) ∧
      ∀ n ∈ B.coeffSupport, ∃ k : ℕ, (∑ j : Fin d, p j * n j) = r + q * k

/-- Unfolding definition of `MvPowerSeries.IsQPeriodic`. -/
theorem isQPeriodic_def {d : ℕ} {R : Type*} [Semiring R]
    (B : MvPowerSeries (Fin d) R) (q : ℕ) :
    B.IsQPeriodic q ↔
      ∃ (p : Fin d → ℕ) (r : ℕ),
        (∃ j : Fin d, ¬ (q ∣ p j)) ∧
          ∀ n ∈ B.coeffSupport, ∃ k : ℕ, (∑ j : Fin d, p j * n j) = r + q * k := by
  rfl

/-- A $d$-variate formal power series $B$ is aperiodic if it is not $q$-periodic for any integer
$q \ge 2$. -/
def IsAperiodic {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ¬ B.IsQPeriodic q

/-- Unfolding definition of `MvPowerSeries.IsAperiodic`. -/
theorem isAperiodic_def {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.IsAperiodic ↔ ∀ q : ℕ, 2 ≤ q → ¬ B.IsQPeriodic q := by
  rfl

/-- Absolute convergence of a real $d$-variate power series $B$ on the closed polydisc of
polyradius $r$, expressed as summability of $\sum_n |b_n| \prod_j |r_j|^{n_j}$. -/
def OnClosedPolydisc {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (r : Fin d → ℝ) : Prop :=
  Summable (fun n : Fin d →₀ ℕ ↦ |MvPowerSeries.coeff n B| * ∏ j : Fin d, |r j| ^ (n j))

/-- Unfolding definition of `MvPowerSeries.OnClosedPolydisc`. -/
theorem onClosedPolydisc_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (r : Fin d → ℝ) :
    B.OnClosedPolydisc r ↔
      Summable (fun n : Fin d →₀ ℕ ↦ |MvPowerSeries.coeff n B| * ∏ j : Fin d, |r j| ^ (n j)) := by
  rfl

/-- Absolute convergence on a closed polydisc is monotone with respect to coordinatewise
absolute value of the polyradius. -/
theorem OnClosedPolydisc.mono {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} {r₁ r₂ : Fin d → ℝ}
    (h : B.OnClosedPolydisc r₂) (hle : ∀ j, |r₁ j| ≤ |r₂ j|) :
    B.OnClosedPolydisc r₁ := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) h
  · exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _)
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (abs_nonneg (r₁ j)) (n j))
      (fun j _ ↦ pow_le_pow_left₀ (abs_nonneg (r₁ j)) (hle j) (n j))

/-- Every multivariate polynomial coerced to a multivariate power series converges absolutely on
every closed polydisc. -/
theorem onClosedPolydisc_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (r : Fin d → ℝ) :
    (P : MvPowerSeries (Fin d) ℝ).OnClosedPolydisc r := by
  rw [onClosedPolydisc_def]
  refine summable_of_ne_finset_zero (s := P.support) fun n hn ↦ ?_
  have hcoeff : MvPowerSeries.coeff n (P : MvPowerSeries (Fin d) ℝ) = 0 := by
    rw [MvPolynomial.coeff_coe]
    exact MvPolynomial.notMem_support_iff.mp hn
  simp [hcoeff]

/-- Open-neighborhood absolute convergence of a $d$-variate real power series $B$ near
$x \in \mathbb{R}^d$, meaning there exists a strictly larger polyradius $R$ with $|x_j| < R_j$
for every coordinate $j$ on which $B$ converges absolutely. -/
def ConvergesNear {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) : Prop :=
  ∃ R : Fin d → ℝ, (∀ j : Fin d, |x j| < R j) ∧ B.OnClosedPolydisc R

/-- Unfolding definition of `MvPowerSeries.ConvergesNear`. -/
theorem convergesNear_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) :
    B.ConvergesNear x ↔ ∃ R : Fin d → ℝ, (∀ j : Fin d, |x j| < R j) ∧ B.OnClosedPolydisc R := by
  rfl

/-- Absolute convergence near $x$ implies absolute convergence on the closed polydisc of radius
$x$. -/
theorem ConvergesNear.onClosedPolydisc {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} {x : Fin d → ℝ}
    (h : B.ConvergesNear x) : B.OnClosedPolydisc x := by
  rcases h with ⟨R, hlt, hR⟩
  exact hR.mono fun j ↦ (hlt j).le.trans (le_abs_self (R j))

/-- Every multivariate polynomial coerced to a multivariate power series converges near every
point $x \in \mathbb{R}^d$. -/
theorem convergesNear_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    (P : MvPowerSeries (Fin d) ℝ).ConvergesNear x :=
  ⟨fun j ↦ |x j| + 1, fun j ↦ lt_add_one |x j|, onClosedPolydisc_coe_mvPolynomial P _⟩

/-- The logarithmic convergence domain
$\Psi_B = \{t \in \mathbb{R}^d : B \text{ converges near } e^t\}$ of a multivariate power series
$B$. -/
def logConvDomain {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {t | B.ConvergesNear (Real.expVec t)}

/-- Unfolding definition of `MvPowerSeries.logConvDomain`. -/
theorem logConvDomain_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) :
    B.logConvDomain = {t | B.ConvergesNear (Real.expVec t)} := by
  rfl

@[simp, grind =]
theorem mem_logConvDomain_iff {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} {t : Fin d → ℝ} :
    t ∈ B.logConvDomain ↔ B.ConvergesNear (Real.expVec t) := by
  rfl

/-- For any multivariate polynomial $P$, the logarithmic convergence domain equals
$\mathbb{R}^d$. -/
@[simp]
theorem logConvDomain_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    (P : MvPowerSeries (Fin d) ℝ).logConvDomain = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ convergesNear_coe_mvPolynomial P (Real.expVec t)

/-- Real evaluation $B(x) = \sum_n b_n \prod_j x_j^{n_j}$ of a real $d$-variate formal power
series $B$ at $x \in \mathbb{R}^d$. -/
noncomputable def evalReal {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑' n : Fin d →₀ ℕ, MvPowerSeries.coeff n B * ∏ j : Fin d, x j ^ (n j)

/-- Unfolding definition of `MvPowerSeries.evalReal`. -/
theorem evalReal_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) :
    B.evalReal x = ∑' n : Fin d →₀ ℕ, MvPowerSeries.coeff n B * ∏ j : Fin d, x j ^ (n j) := by
  rfl

@[simp]
theorem evalReal_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    (P : MvPowerSeries (Fin d) ℝ).evalReal x = MvPolynomial.eval x P := by
  rw [evalReal_def, tsum_eq_sum (s := P.support)]
  · rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MvPolynomial.coeff_coe]
  · intro n hn
    have hcoeff : MvPowerSeries.coeff n (P : MvPowerSeries (Fin d) ℝ) = 0 := by
      rw [MvPolynomial.coeff_coe]
      exact MvPolynomial.notMem_support_iff.mp hn
    simp [hcoeff]

/-- When $B$ has non-negative coefficients and $x \in [0, \infty)^d$, the real evaluation
`B.evalReal x` is non-negative. -/
theorem evalReal_nonneg {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ B.evalReal x := by
  rw [evalReal_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j) _)

/-- Complex evaluation $B(z) = \sum_n b_n \prod_j z_j^{n_j}$ of a real $d$-variate formal power
series $B$ at $z \in \mathbb{C}^d$. -/
noncomputable def evalComplex {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (z : Fin d → ℂ) : ℂ :=
  ∑' n : Fin d →₀ ℕ, ((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (n j)

/-- Unfolding definition of `MvPowerSeries.evalComplex`. -/
theorem evalComplex_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (z : Fin d → ℂ) :
    B.evalComplex z =
      ∑' n : Fin d →₀ ℕ, ((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (n j) := by
  rfl

@[simp]
theorem evalComplex_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (z : Fin d → ℂ) :
    (P : MvPowerSeries (Fin d) ℝ).evalComplex z = MvPolynomial.eval₂ (algebraMap ℝ ℂ) z P := by
  rw [evalComplex_def, tsum_eq_sum (s := P.support)]
  · rw [MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcoeff : MvPowerSeries.coeff n (P : MvPowerSeries (Fin d) ℝ) = P.coeff n :=
      MvPolynomial.coeff_coe P n
    rw [hcoeff]
    rfl
  · intro n hn
    have hcoeff : MvPowerSeries.coeff n (P : MvPowerSeries (Fin d) ℝ) = 0 := by
      rw [MvPolynomial.coeff_coe]
      exact MvPolynomial.notMem_support_iff.mp hn
    simp [hcoeff]

/-- Complex evaluation of a real multivariate power series at a real point $x \in \mathbb{R}^d$
embedded in $\mathbb{C}^d$ agrees with the coerced real evaluation `B.evalReal x`. -/
theorem evalComplex_ofReal {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) :
    B.evalComplex (fun j ↦ (x j : ℂ)) = (B.evalReal x : ℂ) := by
  rw [evalComplex_def, evalReal_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- The $d$-variate all-ones geometric series $\prod_{j=1}^d (1 - z_j)^{-1} = \sum_n z^n$,
whose every coefficient is $1$. -/
def geomProdSeries (d : ℕ) (R : Type*) [Semiring R] : MvPowerSeries (Fin d) R :=
  fun _ ↦ 1

/-- Unfolding definition of `MvPowerSeries.geomProdSeries`. -/
theorem geomProdSeries_def (d : ℕ) (R : Type*) [Semiring R] :
    geomProdSeries d R = fun _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem coeff_geomProdSeries (d : ℕ) (R : Type*) [Semiring R] (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n (geomProdSeries d R) = 1 := by
  rfl

/-- Formal power series multiplication of $B(z)$ by $\prod_{j=1}^d (1 - z_j)^{-1}$. -/
noncomputable def divProdOneSub {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    MvPowerSeries (Fin d) R :=
  B * geomProdSeries d R

/-- Unfolding definition of `MvPowerSeries.divProdOneSub`. -/
theorem divProdOneSub_def {d : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.divProdOneSub = B * geomProdSeries d R := by
  rfl

/-- Multiplying a series with non-negative coefficients by $\prod_{j=1}^d (1 - z_j)^{-1}$
preserves non-negativity of coefficients. -/
instance instHasNonnegCoeffsDivProdOneSub {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    [PosMulMono R] [AddLeftMono R] [ZeroLEOneClass R]
    (B : MvPowerSeries (Fin d) R) [B.HasNonnegCoeffs] :
    B.divProdOneSub.HasNonnegCoeffs := by
  have hgeom : (geomProdSeries d R).HasNonnegCoeffs :=
    ⟨fun n ↦ by rw [coeff_geomProdSeries]; exact zero_le_one⟩
  rw [divProdOneSub_def]
  exact instHasNonnegCoeffsMul B (geomProdSeries d R)

/-- Unnormalized exponential Boltzmann weight $b_n e^{\langle n, t \rangle}$ associated to
multi-index $n$ and tilt parameter $t \in \mathbb{R}^d$. -/
noncomputable def boltzmannWeight {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (n : Fin d →₀ ℕ) : ℝ :=
  MvPowerSeries.coeff n B * Real.exp (∑ j : Fin d, (n j : ℝ) * t j)

/-- Unfolding definition of `MvPowerSeries.boltzmannWeight`. -/
theorem boltzmannWeight_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (n : Fin d →₀ ℕ) :
    B.boltzmannWeight t n =
      MvPowerSeries.coeff n B * Real.exp (∑ j : Fin d, (n j : ℝ) * t j) := by
  rfl

/-- The exponential Boltzmann weight equals $b_n \prod_{j=1}^d (e^{t_j})^{n_j}$. -/
theorem boltzmannWeight_eq_coeff_mul_prod_exp {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (n : Fin d →₀ ℕ) :
    B.boltzmannWeight t n =
      MvPowerSeries.coeff n B * ∏ j : Fin d, Real.exp (t j) ^ (n j) := by
  rw [boltzmannWeight_def, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact Real.exp_natCast_mul (n j) (t j)

/-- The total Boltzmann partition function $\sum_n b_n e^{\langle n, t \rangle}$ equals
$B(e^{t_1}, \dots, e^{t_d})$. -/
theorem tsum_boltzmannWeight_eq_evalReal_expVec {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) :
    (∑' n : Fin d →₀ ℕ, B.boltzmannWeight t n) = B.evalReal (Real.expVec t) := by
  rw [evalReal_def]
  refine tsum_congr fun n ↦ ?_
  rw [boltzmannWeight_eq_coeff_mul_prod_exp]
  rfl

/-- Normalized Boltzmann probability $p_t(n) = b_n e^{\langle n, t \rangle} / B(e^t)$ at tilt
parameter $t \in \mathbb{R}^d$. -/
noncomputable def boltzmannProb {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (n : Fin d →₀ ℕ) : ℝ :=
  B.boltzmannWeight t n / B.evalReal (Real.expVec t)

/-- Unfolding definition of `MvPowerSeries.boltzmannProb`. -/
theorem boltzmannProb_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (n : Fin d →₀ ℕ) :
    B.boltzmannProb t n = B.boltzmannWeight t n / B.evalReal (Real.expVec t) := by
  rfl

/-- When $B$ has non-negative coefficients, every Boltzmann probability `B.boltzmannProb t n`
is non-negative. -/
theorem boltzmannProb_nonneg {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (t : Fin d → ℝ) (n : Fin d →₀ ℕ) :
    0 ≤ B.boltzmannProb t n := by
  rw [boltzmannProb_def]
  refine div_nonneg ?_ (evalReal_nonneg fun j ↦ (Real.expVec_pos t j).le)
  rw [boltzmannWeight_def]
  exact mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n) (Real.exp_pos _).le

/-- The cumulant generating function $\Lambda(t) = \log B(e^{t_1}, \dots, e^{t_d})$ of a real
$d$-variate power series $B$. -/
noncomputable def cumulantGF {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (t : Fin d → ℝ) : ℝ :=
  Real.log (B.evalReal (Real.expVec t))

/-- Unfolding definition of `MvPowerSeries.cumulantGF`. -/
theorem cumulantGF_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (t : Fin d → ℝ) :
    B.cumulantGF t = Real.log (B.evalReal (Real.expVec t)) := by
  rfl

/-- First cumulant vector (mean vector under the Boltzmann distribution) at tilt parameter $t$,
with $j$-th component $\sum_n p_t(n) n_j$. -/
noncomputable def cumulantGrad {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (n j : ℝ)

/-- Unfolding definition of `MvPowerSeries.cumulantGrad`. -/
theorem cumulantGrad_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (t : Fin d → ℝ) :
    B.cumulantGrad t = fun j ↦ ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (n j : ℝ) := by
  rfl

/-- Evaluation of `MvPowerSeries.cumulantGrad` at coordinate $j$. -/
theorem cumulantGrad_apply {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (t : Fin d → ℝ) (j : Fin d) :
    B.cumulantGrad t j = ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (n j : ℝ) := by
  rfl

/-- Second cumulant matrix (covariance matrix under the Boltzmann distribution) at tilt
parameter $t$. -/
noncomputable def cumulantHessian {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k ↦ ∑' n : Fin d →₀ ℕ,
    B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) * ((n k : ℝ) - B.cumulantGrad t k)

/-- Unfolding definition of `MvPowerSeries.cumulantHessian`. -/
theorem cumulantHessian_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (t : Fin d → ℝ) :
    B.cumulantHessian t = fun j k ↦ ∑' n : Fin d →₀ ℕ,
      B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
        ((n k : ℝ) - B.cumulantGrad t k) := by
  rfl

@[simp, grind =]
theorem cumulantHessian_apply {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (j k : Fin d) :
    B.cumulantHessian t j k = ∑' n : Fin d →₀ ℕ,
      B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
        ((n k : ℝ) - B.cumulantGrad t k) := by
  rfl

/-- The cumulant Hessian matrix `B.cumulantHessian t` is symmetric. -/
theorem isSymm_cumulantHessian {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (t : Fin d → ℝ) :
    (B.cumulantHessian t).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, cumulantHessian_apply]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Scaled third central moment tensor
$\frac{1}{6} \sum_n p_t(n) (n_j - \mu_j)(n_k - \mu_k)(n_l - \mu_l)$ under the Boltzmann
distribution at tilt parameter $t$. -/
noncomputable def cumulantThirdMoment {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (j k l : Fin d) : ℝ :=
  (1 / 6 : ℝ) * ∑' n : Fin d →₀ ℕ,
    B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
      ((n k : ℝ) - B.cumulantGrad t k) * ((n l : ℝ) - B.cumulantGrad t l)

/-- Unfolding definition of `MvPowerSeries.cumulantThirdMoment`. -/
theorem cumulantThirdMoment_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (t : Fin d → ℝ) (j k l : Fin d) :
    B.cumulantThirdMoment t j k l =
      (1 / 6 : ℝ) * ∑' n : Fin d →₀ ℕ,
        B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
          ((n k : ℝ) - B.cumulantGrad t k) * ((n l : ℝ) - B.cumulantGrad t l) := by
  rfl

/-- Homogeneous cubic Taylor form $\sum_{j,k,l} C_{j,k,l}(\tau) t_j t_k t_l$ of the cumulant
generating function at $\tau$. -/
noncomputable def cumulantCubicPoly {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ t : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, B.cumulantThirdMoment τ j k l * t j * t k * t l

/-- Unfolding definition of `MvPowerSeries.cumulantCubicPoly`. -/
theorem cumulantCubicPoly_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ t : Fin d → ℝ) :
    B.cumulantCubicPoly τ t =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, B.cumulantThirdMoment τ j k l * t j * t k * t l := by
  rfl

/-- Set of subcritical coordinate indices $\{j : e^{\tau_j} < 1\}$ at saddle point $\tau$. -/
noncomputable def subcriticalSet {d : ℕ} (τ : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun j ↦ Real.exp (τ j) < 1)

/-- Set of critical coordinate indices $\{j : e^{\tau_j} = 1\}$ at saddle point $\tau$. -/
noncomputable def criticalSet {d : ℕ} (τ : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun j ↦ Real.exp (τ j) = 1)

/-- Set of supercritical coordinate indices $\{j : 1 < e^{\tau_j}\}$ at saddle point $\tau$. -/
noncomputable def supercriticalSet {d : ℕ} (τ : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun j ↦ 1 < Real.exp (τ j))

@[simp, grind =]
theorem mem_subcriticalSet_iff {d : ℕ} {τ : Fin d → ℝ} {j : Fin d} :
    j ∈ subcriticalSet τ ↔ Real.exp (τ j) < 1 := by
  simp [subcriticalSet]

@[simp, grind =]
theorem mem_criticalSet_iff {d : ℕ} {τ : Fin d → ℝ} {j : Fin d} :
    j ∈ criticalSet τ ↔ Real.exp (τ j) = 1 := by
  simp [criticalSet]

@[simp, grind =]
theorem mem_supercriticalSet_iff {d : ℕ} {τ : Fin d → ℝ} {j : Fin d} :
    j ∈ supercriticalSet τ ↔ 1 < Real.exp (τ j) := by
  simp [supercriticalSet]

/-- The subcritical and critical coordinate index sets are disjoint. -/
theorem disjoint_subcriticalSet_criticalSet {d : ℕ} (τ : Fin d → ℝ) :
    Disjoint (subcriticalSet τ) (criticalSet τ) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_subcriticalSet_iff] at hj₁
  rw [mem_criticalSet_iff] at hj₂
  exact hj₁.ne hj₂

/-- When $\tau_j \le 0$ for all $j$, the union of `subcriticalSet τ` and `criticalSet τ`
is the full coordinate set. -/
theorem subcriticalSet_union_criticalSet_eq_univ {d : ℕ} {τ : Fin d → ℝ}
    (hτ : ∀ j, τ j ≤ 0) :
    subcriticalSet τ ∪ criticalSet τ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_subcriticalSet_iff, mem_criticalSet_iff, Finset.mem_univ,
    iff_true]
  exact lt_or_eq_of_le (Real.exp_le_one_iff.mpr (hτ j))

/-- Principal submatrix of the inverse matrix $H^{-1}$ restricted to `criticalSet τ`. -/
noncomputable def criticalInvSubmatrix {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (τ : Fin d → ℝ) :
    Matrix (criticalSet τ) (criticalSet τ) ℝ :=
  H⁻¹.submatrix Subtype.val Subtype.val

/-- Unfolding definition of `MvPowerSeries.criticalInvSubmatrix`. -/
theorem criticalInvSubmatrix_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (τ : Fin d → ℝ) :
    criticalInvSubmatrix H τ = H⁻¹.submatrix Subtype.val Subtype.val := by
  rfl

@[simp, grind =]
theorem criticalInvSubmatrix_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (τ : Fin d → ℝ)
    (j k : criticalSet τ) :
    criticalInvSubmatrix H τ j k = H⁻¹ j.val k.val := by
  rfl

/-- Extension of a vector $u$ defined on `criticalSet τ` to $\mathbb{R}^d$ by zero-padding
outside `criticalSet τ`. -/
noncomputable def padFromCritical {d : ℕ} (τ : Fin d → ℝ)
    (u : criticalSet τ → ℝ) (j : Fin d) : ℝ :=
  if h : j ∈ criticalSet τ then u ⟨j, h⟩ else 0

/-- Unfolding definition of `MvPowerSeries.padFromCritical`. -/
theorem padFromCritical_def {d : ℕ} (τ : Fin d → ℝ) (u : criticalSet τ → ℝ) (j : Fin d) :
    padFromCritical τ u j = if h : j ∈ criticalSet τ then u ⟨j, h⟩ else 0 := by
  rfl

/-- On a critical coordinate $j \in \mathrm{criticalSet}(\tau)$, `padFromCritical τ u j`
agrees with $u$. -/
theorem padFromCritical_of_mem {d : ℕ} (τ : Fin d → ℝ) (u : criticalSet τ → ℝ)
    {j : Fin d} (hj : j ∈ criticalSet τ) :
    padFromCritical τ u j = u ⟨j, hj⟩ := by
  simp [padFromCritical, hj]

/-- Outside `criticalSet τ`, `padFromCritical τ u j` vanishes. -/
theorem padFromCritical_of_notMem {d : ℕ} (τ : Fin d → ℝ) (u : criticalSet τ → ℝ)
    {j : Fin d} (hj : j ∉ criticalSet τ) :
    padFromCritical τ u j = 0 := by
  simp [padFromCritical, hj]

/-- The Gaussian integral $\int_{(0,\infty)^\iota} \exp(-\frac{1}{2} u^T M u) \, du$ over the
positive orthant $(0, \infty)^\iota$. -/
noncomputable def gaussianOrthantIntegral {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  ∫ u : ι → ℝ in Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)),
    Real.exp (-(dotProduct u (M.mulVec u)) / 2)

/-- Unfolding definition of `MvPowerSeries.gaussianOrthantIntegral`. -/
theorem gaussianOrthantIntegral_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    gaussianOrthantIntegral M =
      ∫ u : ι → ℝ in Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)),
        Real.exp (-(dotProduct u (M.mulVec u)) / 2) := by
  rfl

end MvPowerSeries

end
