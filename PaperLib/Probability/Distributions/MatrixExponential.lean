module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Squared Coefficient of Variation and Matrix-Exponential Distributions

Unified matrix-exponential hub layered on top of
`PaperLib.Probability.Distributions.MatrixExponentialExt` and
`PaperLib.Probability.Distributions.PhaseType.Absorption`. Develops the theory of the squared
coefficient of variation (SCV), the Gamma SCV identity `1 / α` and Erlang baseline `1 / n`,
dimensioned matrix-exponential representations `MatrixExpRep` and their minimal order, rational
Laplace transform lower bounds via characteristic polynomials, damped trigonometric moment and
Laplace integrals, exact minimal order `2 * L + 1` for common-damping oscillatory densities, and
bridges to Hurwitz-stable / phase-type representations `IsMatrixExponentialRep` and
`IsPhaseTypeRep`.

## Main declarations

* `ProbabilityTheory.scv`, `ProbabilityTheory.scv_nonneg`, `ProbabilityTheory.scv_map_const_mul`,
  `ProbabilityTheory.scv_eq_second_moment_div_sq_sub_one`,
  `ProbabilityTheory.scv_gammaMeasure_of_pos`, `ProbabilityTheory.scv_gammaMeasure`:
  squared coefficient of variation `Var(X) / (E[X]) ^ 2`, scale invariance, second-moment identity,
  and the Gamma/Erlang SCV formula `1 / α`.
* `ProbabilityTheory.MatrixExpRep`, `ProbabilityTheory.MatrixExpRep.density`,
  `ProbabilityTheory.IsMatrixExpDensity`, `ProbabilityTheory.IsMatrixExp`,
  `ProbabilityTheory.minimalMEOrder`, `ProbabilityTheory.minimalMEOrder_le`,
  `ProbabilityTheory.isMatrixExpDensity_minimalMEOrder`: matrix-exponential representations
  `(α, T, s)` with density `t ↦ α ⬝ᵥ (exp (t • T) *ᵥ s)` on `[0, ∞)` (layered on
  `matrixExpDensity`) and minimal ME order.
* `ProbabilityTheory.MatrixExpRep.density_eq_matrixExpDensity_of_pos`,
  `ProbabilityTheory.IsMatrixExponentialRep.isMatrixExpDensity`,
  `ProbabilityTheory.IsMatrixExponentialRep.minimalMEOrder_le`,
  `ProbabilityTheory.IsPhaseTypeRep.isMatrixExpDensity`: bridges connecting `MatrixExpRep` and
  `minimalMEOrder` with `MatrixExponentialExt` and `PhaseType.Absorption`.
* `ProbabilityTheory.laplaceTransform_matrixExpRep_density`,
  `ProbabilityTheory.le_minimalMEOrder_of_coprime_rational_laplace`: rationality of the Laplace
  transform with denominator `(T_ℂ).charpoly` of degree `n`, and the coprime rational degree lower
  bound on `minimalMEOrder`.
* `ProbabilityTheory.dampedCos`, `ProbabilityTheory.dampedSin`,
  `ProbabilityTheory.integral_Ioi_dampedCos`, `ProbabilityTheory.integral_Ioi_dampedSin`,
  `ProbabilityTheory.integral_Ioi_mul_dampedCos`, `ProbabilityTheory.integral_Ioi_mul_dampedSin`,
  `ProbabilityTheory.integral_Ioi_sq_mul_dampedCos`,
  `ProbabilityTheory.integral_Ioi_sq_mul_dampedSin`,
  `ProbabilityTheory.laplaceTransform_dampedCos`, `ProbabilityTheory.laplaceTransform_dampedSin`:
  damped trigonometric basis functions, moments of orders `0, 1, 2` on `(0, ∞)`, and complex
  Laplace transforms on `Re(s) > -1`.
* `ProbabilityTheory.oscillatoryDamped`, `ProbabilityTheory.oscillatoryDampedRep`,
  `ProbabilityTheory.density_oscillatoryDampedRep`,
  `ProbabilityTheory.minimalMEOrder_oscillatoryDamped_le`,
  `ProbabilityTheory.minimalMEOrder_oscillatoryDamped_eq`: block-diagonal realization of order
  `2 * L + 1` and exact minimal order `2 * L + 1` for non-degenerate common-damping oscillatory
  densities, together with sharpness witnesses.

## References

* M. Bladt and B. F. Nielsen, *Matrix-Exponential Distributions in Applied Probability*,
  Probability Theory and Stochastic Modelling 81, Springer, 2017.
* D. Aldous and L. Shepp, *The least variable phase type distribution is Erlang*,
  Communications in Statistics. Stochastic Models 3 (1987), no. 3, 467--473.
* Maria Laura Battagliola, Oscar Peralta, *Optimization-Free Concentrated Matrix-Exponentials*,
  arXiv:2604.26304 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial Matrix
open scoped Topology BigOperators Matrix.Norms.Operator

namespace ProbabilityTheory

/-! ### Squared Coefficient of Variation and Erlang Baseline -/

/-- Squared coefficient of variation $\mathrm{Var}(\mu) / (\mathbb{E}[\mu])^2$ of a real-valued
measure $\mu$. Evaluates to $0$ under totalized division when $\mathbb{E}[\mu] = 0$. -/
@[expose] def scv (μ : Measure ℝ) : ℝ :=
  ProbabilityTheory.variance id μ / (∫ x, x ∂μ) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.scv`. -/
lemma scv_def (μ : Measure ℝ) :
    scv μ = ProbabilityTheory.variance id μ / (∫ x, x ∂μ) ^ 2 := rfl

/-- The squared coefficient of variation is always nonnegative. -/
theorem scv_nonneg (μ : Measure ℝ) : 0 ≤ scv μ :=
  div_nonneg (variance_nonneg id μ) (sq_nonneg _)

/-- Scale invariance of the squared coefficient of variation under nonzero linear rescaling. -/
theorem scv_map_const_mul {μ : Measure ℝ} {c : ℝ} (hc : c ≠ 0) :
    scv (μ.map (fun x ↦ c * x)) = scv μ := by
  rw [scv_def, scv_def, variance_id_map (measurable_const_mul c).aemeasurable]
  change variance (fun x ↦ c * x) μ / (∫ x, id x ∂μ.map (fun x ↦ c * x)) ^ 2 = _
  rw [integral_map (measurable_const_mul c).aemeasurable aestronglyMeasurable_id]
  change variance (fun x ↦ c * x) μ / (∫ x, c * x ∂μ) ^ 2 = _
  rw [variance_const_mul, integral_const_mul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Second-moment representation $\mathrm{SCV}(\mu) = \mathbb{E}[X^2] / (\mathbb{E}[X])^2 - 1$ for
a square-integrable probability measure with nonzero mean. -/
theorem scv_eq_second_moment_div_sq_sub_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ ≠ 0) :
    scv μ = (∫ x, x ^ 2 ∂μ) / (∫ x, x ∂μ) ^ 2 - 1 := by
  rw [scv_def, variance_eq_sub h2]
  simp only [Pi.pow_apply, id_eq]
  rw [sub_div, div_self (pow_ne_zero 2 hm)]

/-- Gamma SCV identity: the shape-$\alpha$, rate-$\lambda$ Gamma distribution with $\alpha > 0$
and $\lambda > 0$ has squared coefficient of variation $1 / \alpha$. -/
theorem scv_gammaMeasure_of_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    scv (gammaMeasure α lam) = 1 / α := by
  rw [scv_def, TauCeti.Probability.variance_id_gammaMeasure hα hlam,
    TauCeti.Probability.integral_id_gammaMeasure hα hlam]
  field_simp

/-- Erlang SCV baseline: the shape-$n$, rate-$\lambda$ Gamma (Erlang-$n$) distribution with
$n \ge 1$ and $\lambda > 0$ has squared coefficient of variation $1 / n$. -/
theorem scv_gammaMeasure {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    scv (gammaMeasure (n : ℝ) lam) = 1 / (n : ℝ) :=
  scv_gammaMeasure_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) hlam

/-! ### Matrix-Exponential Representations and Minimal Order -/

/-- Matrix-exponential representation $(\alpha, T, s)$ of dimension $n \in \mathbb{N}$, consisting
of an initial vector $\alpha \in \mathbb{R}^n$, a generator matrix $T \in \mathbb{R}^{n \times n}$,
and an exit vector $s \in \mathbb{R}^n$. -/
@[ext]
structure MatrixExpRep (n : ℕ) where
  /-- Initial row vector $\alpha \in \mathbb{R}^n$. -/
  init : Fin n → ℝ
  /-- Subgenerator matrix $T \in \mathbb{R}^{n \times n}$. -/
  gen : Matrix (Fin n) (Fin n) ℝ
  /-- Exit column vector $s \in \mathbb{R}^n$. -/
  exit : Fin n → ℝ

/-- Causal density $t \mapsto \mathbf{1}_{t \ge 0}\,\alpha^\top \exp(t T) s$ associated with a
matrix-exponential representation, layered on `matrixExpDensity`. -/
@[expose] def MatrixExpRep.density {n : ℕ} (rep : MatrixExpRep n) (t : ℝ) : ℝ :=
  if t = 0 then dotProduct rep.init rep.exit else matrixExpDensity rep.init rep.gen rep.exit t

/-- Definitional unfolding of `MatrixExpRep.density`. -/
lemma MatrixExpRep.density_def {n : ℕ} (rep : MatrixExpRep n) (t : ℝ) :
    rep.density t =
      if 0 ≤ t then dotProduct rep.init (NormedSpace.exp (t • rep.gen) *ᵥ rep.exit) else 0 := by
  unfold MatrixExpRep.density
  by_cases ht0 : t = 0
  · subst ht0; simp
  · by_cases ht : 0 ≤ t
    · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      rw [ite_eq_right ht0, ite_eq_left ht, matrixExpDensity_of_pos _ _ _ hpos]
    · have hnonpos : t ≤ 0 := le_of_not_ge ht
      rw [ite_eq_right ht0, ite_eq_right ht, matrixExpDensity_of_nonpos _ _ _ hnonpos]

/-- On `(0, ∞)`, `MatrixExpRep.density` agrees with `matrixExpDensity`. -/
theorem MatrixExpRep.density_eq_matrixExpDensity_of_pos {n : ℕ} (rep : MatrixExpRep n) {t : ℝ}
    (ht : 0 < t) :
    rep.density t = matrixExpDensity rep.init rep.gen rep.exit t := by
  rw [MatrixExpRep.density, ite_eq_right ht.ne']

/-- Outside `{0}`, `MatrixExpRep.density` agrees with `matrixExpDensity`. -/
theorem MatrixExpRep.density_eq_matrixExpDensity_of_ne_zero {n : ℕ} (rep : MatrixExpRep n) {t : ℝ}
    (ht : t ≠ 0) :
    rep.density t = matrixExpDensity rep.init rep.gen rep.exit t := by
  rw [MatrixExpRep.density, ite_eq_right ht]

/-- Evaluation of `MatrixExpRep.density` at nonnegative times. -/
@[simp, grind =]
lemma MatrixExpRep.density_of_nonneg {n : ℕ} (rep : MatrixExpRep n) {t : ℝ} (ht : 0 ≤ t) :
    rep.density t = dotProduct rep.init (NormedSpace.exp (t • rep.gen) *ᵥ rep.exit) := by
  rw [MatrixExpRep.density_def, ite_eq_left ht]

/-- Evaluation of `MatrixExpRep.density` at negative times. -/
@[simp, grind =]
lemma MatrixExpRep.density_of_neg {n : ℕ} (rep : MatrixExpRep n) {t : ℝ} (ht : t < 0) :
    rep.density t = 0 := by
  rw [MatrixExpRep.density_def, ite_eq_right (not_le.mpr ht)]

/-- Evaluation of `MatrixExpRep.density` at $t = 0$. -/
lemma MatrixExpRep.density_zero {n : ℕ} (rep : MatrixExpRep n) :
    rep.density 0 = dotProduct rep.init rep.exit := by
  simp

/-- Predicate asserting that $f : \mathbb{R} \to \mathbb{R}$ is a matrix-exponential probability
density of order $n$: $f \ge 0$ everywhere, $\int_{(0, \infty)} f(t)\,dt = 1$, and $f$ is
realized by some $n$-dimensional `MatrixExpRep n`. -/
@[expose] def IsMatrixExpDensity (f : ℝ → ℝ) (n : ℕ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ (∫ t in Ioi (0 : ℝ), f t) = 1 ∧ ∃ rep : MatrixExpRep n, rep.density = f

/-- Unfolding equivalence for `ProbabilityTheory.IsMatrixExpDensity`. -/
lemma isMatrixExpDensity_iff (f : ℝ → ℝ) (n : ℕ) :
    IsMatrixExpDensity f n ↔
      (∀ t, 0 ≤ f t) ∧ (∫ t in Ioi (0 : ℝ), f t) = 1 ∧ ∃ rep : MatrixExpRep n, rep.density = f :=
  Iff.rfl

/-- Predicate asserting that $f : \mathbb{R} \to \mathbb{R}$ is a matrix-exponential probability
density of some finite order $n \in \mathbb{N}$. -/
@[expose] def IsMatrixExp (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, IsMatrixExpDensity f n

/-- Unfolding equivalence for `ProbabilityTheory.IsMatrixExp`. -/
lemma isMatrixExp_iff (f : ℝ → ℝ) :
    IsMatrixExp f ↔ ∃ n : ℕ, IsMatrixExpDensity f n := Iff.rfl

/-- Minimal representation order $\min \{n \in \mathbb{N} \mid \text{IsMatrixExpDensity } f\; n\}$
of a matrix-exponential density (defaulting to `sInf ∅ = 0` outside `IsMatrixExp`). -/
@[expose] def minimalMEOrder (f : ℝ → ℝ) : ℕ :=
  sInf {n | IsMatrixExpDensity f n}

/-- Definitional unfolding of `ProbabilityTheory.minimalMEOrder`. -/
lemma minimalMEOrder_def (f : ℝ → ℝ) :
    minimalMEOrder f = sInf {n | IsMatrixExpDensity f n} := rfl

/-- Any order-$n$ matrix-exponential representation bounds `minimalMEOrder f` from above by $n$. -/
theorem minimalMEOrder_le {f : ℝ → ℝ} {n : ℕ} (h : IsMatrixExpDensity f n) :
    minimalMEOrder f ≤ n :=
  Nat.sInf_le h

/-- A matrix-exponential density admits a representation of order `minimalMEOrder f`. -/
theorem isMatrixExpDensity_minimalMEOrder {f : ℝ → ℝ} (hf : IsMatrixExp f) :
    IsMatrixExpDensity f (minimalMEOrder f) :=
  Nat.sInf_mem (show {n | IsMatrixExpDensity f n}.Nonempty from hf)

/-- Every `IsMatrixExponentialRep α T t` on `Fin n` induces an `IsMatrixExpDensity` of order `n`
for `(MatrixExpRep.mk α T t).density`. -/
theorem IsMatrixExponentialRep.isMatrixExpDensity {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ} (h : IsMatrixExponentialRep α T t) :
    IsMatrixExpDensity (MatrixExpRep.mk α T t).density n := by
  obtain ⟨_, hnn, hint⟩ := isMatrixExponentialRep_iff.mp h
  refine ⟨fun x ↦ ?_, ?_, MatrixExpRep.mk α T t, rfl⟩
  · by_cases hx : 0 ≤ x
    · rw [MatrixExpRep.density_of_nonneg _ hx]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · let g : ℝ → ℝ := fun u ↦ dotProduct α (NormedSpace.exp (u • T) *ᵥ t)
        have hcont : Continuous g := by
          let instNormedAlg : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
            .restrictScalars ℚ ℝ _
          exact continuous_const.dotProduct
            ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
              continuous_const)
        have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := hcont.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
        exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu ↦ hnn u hu)
      · exact hnn x hx_pos
    · rw [MatrixExpRep.density_of_neg _ (lt_of_not_ge hx)]
  · rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      MatrixExpRep.density_of_nonneg _ (le_of_lt hx)]
    exact hint

/-- Every `IsMatrixExponentialRep` on `Fin n` has `minimalMEOrder ≤ n`. -/
theorem IsMatrixExponentialRep.minimalMEOrder_le {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ} (h : IsMatrixExponentialRep α T t) :
    minimalMEOrder (MatrixExpRep.mk α T t).density ≤ n :=
  ProbabilityTheory.minimalMEOrder_le h.isMatrixExpDensity

/-- Every `IsPhaseTypeRep α T` on `Fin n` induces an `IsMatrixExpDensity` of order `n` for
`(MatrixExpRep.mk α T (PaperLib.ProbabilityTheory.phaseTypeExitRate T)).density`. -/
theorem IsPhaseTypeRep.isMatrixExpDensity {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsPhaseTypeRep α T) :
    IsMatrixExpDensity
      (MatrixExpRep.mk α T (PaperLib.ProbabilityTheory.phaseTypeExitRate T)).density n := by
  rw [PaperLib.ProbabilityTheory.phaseTypeExitRate_eq_neg_mulVec_one]
  exact h.isMatrixExponentialRep.isMatrixExpDensity

/-! ### Rational Laplace Transform and Minimal Order Lower Bound -/

private lemma exp_ofReal_smul_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A.map Complex.ofReal) =
      (NormedSpace.exp (t • A)).map Complex.ofReal := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_one' := by ext i j; simp [Matrix.one_apply, apply_ite]
      map_mul' := fun M N ↦ by
        ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      map_zero' := by ext i j; simp
      map_add' := fun M N ↦ by ext i j; simp }
  have hcont : Continuous φ := continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have hexp := NormedSpace.map_exp φ hcont (t • A)
  have harg : φ (t • A) = (t : ℂ) • A.map Complex.ofReal := by
    ext i j; simp [φ]
  rw [harg] at hexp; exact hexp.symm

private lemma map_adjugate_ringHom {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (M : Matrix (Fin n) (Fin n) R) (f : R →+* S) :
    M.adjugate.map f = (M.map f).adjugate := by
  ext i j
  rw [Matrix.map_apply, Matrix.adjugate_apply, Matrix.adjugate_apply, RingHom.map_det]
  congr 1; ext a b
  by_cases ha : a = j
  · subst ha; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp
    · simp [Pi.single_eq_of_ne hb]
  · simp [RingHom.mapMatrix_apply, Matrix.updateRow_ne ha]

private def entryCLM {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (i j : Fin n) :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M i j)

/-- For any $n$-dimensional matrix-exponential representation $(\alpha, T, s)$, the unilateral
Laplace transform of its density on $\{\mathrm{Re}(s) > \|T\|\}$ equals $P(s) / Q(s)$, where
$Q(s) = \det(s I - T_{\mathbb{C}})$ is the characteristic polynomial of $T_{\mathbb{C}}$ of
degree $n$. -/
theorem laplaceTransform_matrixExpRep_density {n : ℕ} (rep : MatrixExpRep n) :
    ∃ P : ℂ[X], (rep.gen.map Complex.ofReal).charpoly.natDegree = n ∧
      ∀ s : ℂ, ‖rep.gen‖ < s.re →
        LaplaceTransform.laplaceTransform rep.density s =
          P.eval s / (rep.gen.map Complex.ofReal).charpoly.eval s := by
  let A : Matrix (Fin n) (Fin n) ℂ := rep.gen.map Complex.ofReal
  let initC : Fin n → ℂ := fun i ↦ (rep.init i : ℂ)
  let exitC : Fin n → ℂ := fun j ↦ (rep.exit j : ℂ)
  let P : ℂ[X] :=
    dotProduct (fun i ↦ Polynomial.C (initC i))
      ((charmatrix A).adjugate *ᵥ (fun j ↦ Polynomial.C (exitC j)))
  refine ⟨P, by simp, fun s hs ↦ ?_⟩
  let F : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun t ↦ Complex.exp (-s * (t : ℂ)) • NormedSpace.exp ((t : ℂ) • A)
  let B : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have hderiv_entry : ∀ (i j : Fin n) (t : ℝ),
      HasDerivAt (fun u : ℝ ↦ F u i j) ((-F t * B) i j) t := by
    intro i j t
    have hu : HasDerivAt (fun u : ℝ ↦ -s * (u : ℂ)) (-s) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    have h1 := (Complex.hasDerivAt_exp (-s * (t : ℂ))).comp t hu
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A) i j)
        ((NormedSpace.exp ((t : ℂ) • A) * A) i j) t := by
      have hsmul : ∀ u : ℝ, (u : ℂ) • A = u • A := fun u ↦ by
        ext a b; simp [Complex.real_smul]
      simp_rw [hsmul]
      exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
    refine (h1.mul h2).congr_deriv ?_
    have hsub : ∀ j₁, (s • (1 : Matrix (Fin n) (Fin n) ℂ) + -A) j₁ j =
        (if j₁ = j then s else 0) + -A j₁ j := fun j₁ ↦ by
      simp [Matrix.one_apply]
    simp only [F, B, Function.comp_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg, hsub, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j] <;> simp_all; ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm_bound : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ Real.exp (-(s.re - ‖rep.gen‖) * t) := by
    intro t ht
    dsimp [F]
    rw [norm_smul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
    have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]; norm_cast
      exact Finset.sup_le fun i _ ↦ by simp [Matrix.one_apply, apply_ite]
    have hexp_le : ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ‖rep.gen‖) := by
      refine (TauCeti.norm_exp_le_exp_norm h1_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
        show ‖A‖ = ‖rep.gen‖ by simp [A, Matrix.linfty_opNorm_def]]
    calc Real.exp (-s.re * t) * ‖NormedSpace.exp ((t : ℂ) • A)‖
        ≤ Real.exp (-s.re * t) * Real.exp (t * ‖rep.gen‖) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
      _ = Real.exp (-(s.re - ‖rep.gen‖) * t) := by rw [← Real.exp_add]; congr 1; ring
  have hgap : 0 < s.re - ‖rep.gen‖ := sub_pos.mpr hs
  have hentry_int : ∀ i j : Fin n, IntegrableOn (fun t : ℝ ↦ F t i j) (Ioi (0 : ℝ)) := by
    intro i j
    have hcont : Continuous (fun t : ℝ ↦ F t i j) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hderiv_entry i j t).continuousAt
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hgap) 0).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Matrix.norm_apply_le_linfty_opNorm (F t) i j).trans (hnorm_bound t (le_of_lt ht))
  have hftc_entry : ∀ i j : Fin n,
      (∫ t in Ioi (0 : ℝ), (-F t * B) i j) = -(1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    intro i j
    have hint : IntegrableOn (fun t : ℝ ↦ (-F t * B) i j) (Ioi (0 : ℝ)) := by
      have hrewrite : (fun t : ℝ ↦ (-F t * B) i j) = fun t ↦ -∑ k, F t i k * B k j := by
        ext t; simp [Matrix.mul_apply]
      rw [hrewrite]
      exact (integrable_finsetSum _ fun k _ ↦ (hentry_int i k).mul_const (B k j)).neg
    have htend : Tendsto (fun t : ℝ ↦ F t i j) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-(s.re - ‖rep.gen‖) * t)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (Matrix.norm_apply_le_linfty_opNorm (F t) i j).trans (hnorm_bound t ht)
      · exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap) tendsto_id)
    have h0 : F 0 i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by simp [F]
    simpa [h0] using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hderiv_entry i j t) hint htend
  let I : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ∫ t in Ioi (0 : ℝ), F t i j
  have hmulB : I * B = 1 := by
    ext i j
    dsimp [I, Matrix.mul_apply]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun k _ ↦ (hentry_int i k).mul_const (B k j))]
    have hneg : (∫ t in Ioi (0 : ℝ), ∑ k, F t i k * B k j) =
        -(∫ t in Ioi (0 : ℝ), (-F t * B) i j) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [Matrix.mul_apply, Finset.sum_neg_distrib]
    rw [hneg, hftc_entry, neg_neg]
  have heval : A.charpoly.eval s = B.det := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j
    simp [B, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, apply_ite]
  have hadj : A.charpoly.eval s • I = B.adjugate := by
    rw [heval]
    calc B.det • I = I * (B.det • (1 : Matrix (Fin n) (Fin n) ℂ)) := by rw [mul_smul_comm, mul_one]
      _ = I * (B * B.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (I * B) * B.adjugate := by rw [Matrix.mul_assoc]
      _ = B.adjugate := by rw [hmulB, one_mul]
  have hdet_ne : A.charpoly.eval s ≠ 0 := by
    intro h0
    have hB0 : B.det = 0 := by rwa [heval] at h0
    have hdet_mul : I.det * B.det = 1 := by rw [← Matrix.det_mul, hmulB, Matrix.det_one]
    rw [hB0, mul_zero] at hdet_mul
    exact zero_ne_one hdet_mul
  have hlap_eq : LaplaceTransform.laplaceTransform rep.density s =
      dotProduct initC (I *ᵥ exitC) := by
    rw [LaplaceTransform.laplaceTransform_def]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        Complex.exp (-s * (t : ℂ)) * (rep.density t : ℂ) =
          ∑ i : Fin n, ∑ j : Fin n, initC i * (F t i j * exitC j) := by
      intro t ht
      rw [rep.density_of_nonneg (le_of_lt ht)]
      have hexpA := exp_ofReal_smul_map rep.gen t
      simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum, initC, exitC, F, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : NormedSpace.exp ((t : ℂ) • A) i j =
          (NormedSpace.exp (t • rep.gen) i j : ℂ) := by
        simpa [A] using congrFun (congrFun hexpA i) j
      rw [hij]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hentry_int i j).mul_const _).const_mul _)]
    simp only [dotProduct, Matrix.mulVec, I, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ ((hentry_int i j).mul_const _).const_mul _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
  have hP_eval : P.eval s = dotProduct initC (B.adjugate *ᵥ exitC) := by
    change Polynomial.evalRingHom s P = dotProduct initC (B.adjugate *ᵥ exitC)
    simp only [P, dotProduct, Matrix.mulVec, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1
    have hmap : ((charmatrix A).adjugate.map (Polynomial.evalRingHom s)) i j = B.adjugate i j := by
      rw [map_adjugate_ringHom]; congr 2; ext a b
      simp [B, Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, apply_ite]
    simpa using hmap
  rw [hlap_eq, eq_div_iff hdet_ne, hP_eval]
  have hsmul : dotProduct initC (I *ᵥ exitC) * A.charpoly.eval s =
      dotProduct initC ((A.charpoly.eval s • I) *ᵥ exitC) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsmul, hadj]

/-- Minimal order lower bound: if $f$ is a matrix-exponential density whose unilateral Laplace
transform agrees on a right half-plane with a coprime rational function $P(s) / Q(s)$ ($Q \ne 0$),
then $\deg(Q) \le \mathrm{minimalMEOrder}(f)$. -/
theorem le_minimalMEOrder_of_coprime_rational_laplace {f : ℝ → ℝ} (hf : IsMatrixExp f)
    {P Q : ℂ[X]} (hcop : IsCoprime P Q) (hQ : Q ≠ 0) (σ₀ : ℝ)
    (hlap : ∀ s : ℂ, σ₀ < s.re → Q.eval s ≠ 0 →
      LaplaceTransform.laplaceTransform f s = P.eval s / Q.eval s) :
    Q.natDegree ≤ minimalMEOrder f := by
  obtain ⟨_, _, rep, hrep⟩ := isMatrixExpDensity_minimalMEOrder hf
  obtain ⟨P₁, hdeg₁, hlap₁⟩ := laplaceTransform_matrixExpRep_density rep
  let Q₁ : ℂ[X] := (rep.gen.map Complex.ofReal).charpoly
  have hQ₁_ne : Q₁ ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hpoly_eq : P * Q₁ = P₁ * Q := by
    rw [← sub_eq_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot (P * Q₁ - P₁ * Q) ?_
    let B : ℝ := max σ₀ ‖rep.gen‖ + 1
    let seq : ℕ → ℂ := fun k ↦ ((B + (k : ℝ) : ℝ) : ℂ)
    have hinj : Function.Injective seq := fun k₁ k₂ h ↦ by
      have hre := congrArg Complex.re h
      simp only [seq, Complex.ofReal_re, add_right_inj, Nat.cast_inj] at hre
      exact hre
    have hdiff : ((Set.range seq) \ ({z : ℂ | Q.eval z = 0} ∪ {z : ℂ | Q₁.eval z = 0})).Infinite :=
      (Set.infinite_range_of_injective hinj).sdiff
        ((Polynomial.finite_setOfPred_isRoot hQ).union (Polynomial.finite_setOfPred_isRoot hQ₁_ne))
    refine hdiff.mono ?_
    rintro _ ⟨⟨k, rfl⟩, hnot⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    obtain ⟨hQk, hQ₁_eval⟩ := hnot
    have hre_gt : max σ₀ ‖rep.gen‖ < (seq k).re := by
      simp only [seq, B, Complex.ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := hlap (seq k) (lt_of_le_of_lt (le_max_left _ _) hre_gt) hQk
    have h2 := hlap₁ (seq k) (lt_of_le_of_lt (le_max_right _ _) hre_gt)
    rw [hrep, h1] at h2
    change (P * Q₁ - P₁ * Q).eval (seq k) = 0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero]
    exact (div_eq_div_iff hQk hQ₁_eval).mp h2
  have hdvd : Q ∣ Q₁ := hcop.symm.dvd_of_dvd_mul_left ⟨P₁, by linear_combination hpoly_eq⟩
  exact (Polynomial.natDegree_le_of_dvd hdvd hQ₁_ne).trans_eq hdeg₁

/-! ### Damped Trigonometric Basis Integrals and Laplace Transforms -/

/-- Damped cosine basis function $t \mapsto e^{-t}\cos(a t)$. -/
@[expose] def dampedCos (a t : ℝ) : ℝ :=
  Real.exp (-t) * Real.cos (a * t)

/-- Definitional unfolding of `ProbabilityTheory.dampedCos`. -/
lemma dampedCos_def (a t : ℝ) :
    dampedCos a t = Real.exp (-t) * Real.cos (a * t) := rfl

/-- Damped sine basis function $t \mapsto e^{-t}\sin(a t)$. -/
@[expose] def dampedSin (a t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin (a * t)

/-- Definitional unfolding of `ProbabilityTheory.dampedSin`. -/
lemma dampedSin_def (a t : ℝ) :
    dampedSin a t = Real.exp (-t) * Real.sin (a * t) := rfl

private lemma complex_exp_neg_one_add_mul_I (a t : ℝ) :
    Complex.exp ((-1 + (a : ℂ) * Complex.I) * (t : ℂ)) =
      (dampedCos a t : ℂ) + (dampedSin a t : ℂ) * Complex.I := by
  have harg : (-1 + (a : ℂ) * Complex.I) * (t : ℂ) =
      ((-t : ℝ) : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    dampedCos_def, dampedSin_def]
  push_cast; ring

private lemma integrableOn_pow_mul_cexp {z : ℂ} (hz : z.re < 0) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ))) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ))) := by fun_prop
  have hr : 0 < -z.re := neg_pos.mpr hz
  have hgamma := TauCeti.Probability.integrable_pow_gammaMeasure zero_lt_one hr k
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi zero_lt_one hr] at hgamma
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (z.re * t)) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hgamma (-z.re)⁻¹)
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, Real.Gamma_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero,
      mul_one]
    field_simp [hz.ne]
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp,
    show (z * (t : ℂ)).re = z.re * t by simp]

private lemma integral_Ioi_pow_mul_cexp {z : ℂ} (hz : z.re < 0) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (z * (t : ℂ))) =
      (-1) ^ (k + 1) * (k.factorial : ℂ) / z ^ (k + 1) := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  induction k with
  | zero =>
    simpa [div_eq_mul_inv] using integral_exp_mul_complex_Ioi hz 0
  | succ k ih =>
    let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (k + 1) * Complex.exp (z * (t : ℂ))
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
        (((k + 1 : ℕ) : ℂ) * ((t : ℂ) ^ k * Complex.exp (z * (t : ℂ))) +
          z * ((t : ℂ) ^ (k + 1) * Complex.exp (z * (t : ℂ)))) t := by
      intro t _
      have hu := Complex.ofRealCLM.hasDerivAt (x := t)
      have he : HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)))
          (Complex.exp (z * (t : ℂ)) * z) t :=
        (Complex.hasDerivAt_exp (z * (t : ℂ))).comp t (by simpa using hu.const_mul z)
      refine ((hu.pow (k + 1)).mul he).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Complex.ofRealCLM_apply, Complex.ofReal_one, Pi.pow_apply]
      push_cast; ring
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_eq : (fun t : ℝ ↦ ‖F t‖) =ᶠ[atTop]
          fun t : ℝ ↦ (-z.re)⁻¹ ^ (k + 1) * ((-z.re * t) ^ (k + 1) * Real.exp (-(-z.re * t))) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hr : 0 < -z.re := neg_pos.mpr hz
        dsimp [F]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
          Complex.norm_exp, show (z * (t : ℂ)).re = z.re * t by simp,
          ← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hr.ne']
        congr 2; ring
      refine Tendsto.congr' h_eq.symm ?_
      have hmul : Tendsto (fun t : ℝ ↦ -z.re * t) atTop atTop :=
        Tendsto.const_mul_atTop (neg_pos.mpr hz) tendsto_id
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp hmul).const_mul
        ((-z.re)⁻¹ ^ (k + 1))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (((integrableOn_pow_mul_cexp hz k).const_mul _).add
        ((integrableOn_pow_mul_cexp hz (k + 1)).const_mul _)) htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_add ((integrableOn_pow_mul_cexp hz k).const_mul _)
        ((integrableOn_pow_mul_cexp hz (k + 1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at hftc
    apply mul_left_cancel₀ hz_ne
    have h1 := eq_neg_of_add_eq_zero_right hftc
    rw [h1, Nat.factorial_succ]
    push_cast
    field_simp [hz_ne]
    ring

private lemma inv_neg_one_add_mul_I (a : ℝ) :
    (-1 + (a : ℂ) * Complex.I)⁻¹ =
      ((-1 / (1 + a ^ 2) : ℝ) : ℂ) + ((-a / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hden : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  have hz_ne : (-1 + (a : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  apply mul_left_cancel₀ hz_ne
  rw [mul_inv_cancel₀ hz_ne]; symm
  calc (-1 + (a : ℂ) * Complex.I) *
        (((-1 / (1 + a ^ 2) : ℝ) : ℂ) + ((-a / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)
      = -(((-1 / (1 + a ^ 2) : ℝ) : ℂ)) +
          ((a : ℂ) * ((-a / (1 + a ^ 2) : ℝ) : ℂ)) * Complex.I ^ 2 +
          ((a : ℂ) * ((-1 / (1 + a ^ 2) : ℝ) : ℂ) - ((-a / (1 + a ^ 2) : ℝ) : ℂ)) * Complex.I := by
        ring
    _ = (((1 + a ^ 2) / (1 + a ^ 2) : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    _ = 1 := by rw [div_self hden, Complex.ofReal_one]

/-- Half-line integral $\int_{(0, \infty)} e^{-t}\cos(a t)\,dt = \frac{1}{1 + a^2}$. -/
theorem integral_Ioi_dampedCos (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), dampedCos a t) = 1 / (1 + a ^ 2) := by
  have hint := integrableOn_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 0
  have hval := integral_Ioi_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 0
  rw [div_eq_mul_inv, zero_add, pow_one, pow_one, inv_neg_one_add_mul_I] at hval
  have hre := congrArg Complex.re hval
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at hre
  simp only [pow_zero, one_mul, complex_exp_neg_one_add_mul_I, RCLike.re_eq_complex_re,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one,
    Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero] at hre
  rw [hre]; ring

/-- Half-line integral $\int_{(0, \infty)} e^{-t}\sin(a t)\,dt = \frac{a}{1 + a^2}$. -/
theorem integral_Ioi_dampedSin (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), dampedSin a t) = a / (1 + a ^ 2) := by
  have hint := integrableOn_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 0
  have hval := integral_Ioi_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 0
  rw [div_eq_mul_inv, zero_add, pow_one, pow_one, inv_neg_one_add_mul_I] at hval
  have him := congrArg Complex.im hval
  rw [← RCLike.im_eq_complex_im, ← integral_im hint] at him
  simp only [pow_zero, one_mul, complex_exp_neg_one_add_mul_I, RCLike.im_eq_complex_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
    Nat.factorial_zero, Nat.cast_one,
    Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero] at him
  rw [him]; ring

/-- First-moment integral
$\int_{(0, \infty)} t e^{-t}\cos(a t)\,dt = \frac{1 - a^2}{(1 + a^2)^2}$. -/
theorem integral_Ioi_mul_dampedCos (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), t * dampedCos a t) = (1 - a ^ 2) / (1 + a ^ 2) ^ 2 := by
  have hint := integrableOn_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 1
  have hval := integral_Ioi_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 1
  rw [div_eq_mul_inv, ← inv_pow, inv_neg_one_add_mul_I] at hval
  simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, neg_sq] at hval
  have hre := congrArg Complex.re hval
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at hre
  simp only [pow_one, complex_exp_neg_one_add_mul_I, RCLike.re_eq_complex_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, sq] at hre
  have hden : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  rw [hre]; field_simp [hden]

/-- First-moment integral
$\int_{(0, \infty)} t e^{-t}\sin(a t)\,dt = \frac{2 a}{(1 + a^2)^2}$. -/
theorem integral_Ioi_mul_dampedSin (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), t * dampedSin a t) = (2 * a) / (1 + a ^ 2) ^ 2 := by
  have hint := integrableOn_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 1
  have hval := integral_Ioi_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 1
  rw [div_eq_mul_inv, ← inv_pow, inv_neg_one_add_mul_I] at hval
  simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, neg_sq] at hval
  have him := congrArg Complex.im hval
  rw [← RCLike.im_eq_complex_im, ← integral_im hint] at him
  simp only [pow_one, complex_exp_neg_one_add_mul_I, RCLike.im_eq_complex_im,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.add_re, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, sq] at him
  have hden : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  rw [him]; field_simp [hden]; ring

/-- Second-moment integral
$\int_{(0, \infty)} t^2 e^{-t}\cos(a t)\,dt = \frac{2 (1 - 3 a^2)}{(1 + a^2)^3}$. -/
theorem integral_Ioi_sq_mul_dampedCos (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 * dampedCos a t) = 2 * (1 - 3 * a ^ 2) / (1 + a ^ 2) ^ 3 := by
  have hint := integrableOn_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 2
  have hval := integral_Ioi_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 2
  rw [div_eq_mul_inv, ← inv_pow, inv_neg_one_add_mul_I] at hval
  have h2 : (-1 : ℂ) ^ (2 + 1) * ((2).factorial : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  rw [h2, show (2 + 1 : ℕ) = 3 by rfl] at hval
  have hre := congrArg Complex.re hval
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at hre
  simp only [complex_exp_neg_one_add_mul_I, RCLike.re_eq_complex_re, sq, pow_three,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add] at hre
  have hden : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [sq]
  rw [hre]; field_simp [hden]; ring

/-- Second-moment integral
$\int_{(0, \infty)} t^2 e^{-t}\sin(a t)\,dt = \frac{2 a (3 - a^2)}{(1 + a^2)^3}$. -/
theorem integral_Ioi_sq_mul_dampedSin (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 * dampedSin a t) = 2 * a * (3 - a ^ 2) / (1 + a ^ 2) ^ 3 := by
  have hint := integrableOn_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 2
  have hval := integral_Ioi_pow_mul_cexp (z := -1 + (a : ℂ) * Complex.I) (by simp) 2
  rw [div_eq_mul_inv, ← inv_pow, inv_neg_one_add_mul_I] at hval
  have h2 : (-1 : ℂ) ^ (2 + 1) * ((2).factorial : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  rw [h2, show (2 + 1 : ℕ) = 3 by rfl] at hval
  have him := congrArg Complex.im hval
  rw [← RCLike.im_eq_complex_im, ← integral_im hint] at him
  simp only [complex_exp_neg_one_add_mul_I, RCLike.im_eq_complex_im, sq, pow_three,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.add_re, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add] at him
  have hden : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [sq]
  rw [him]; field_simp [hden]; ring

private lemma laplaceTransform_dampedExp (a : ℝ) {s : ℂ} (hs : -1 < s.re) :
    (∫ t in Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * Complex.exp ((-1 + (a : ℂ) * Complex.I) * (t : ℂ))) =
      1 / (s + 1 - (a : ℂ) * Complex.I) := by
  have hre : (-(s + 1 - (a : ℂ) * Complex.I)).re < 0 := by simp; linarith
  have hpt : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) *
      Complex.exp ((-1 + (a : ℂ) * Complex.I) * (t : ℂ)) =
      Complex.exp ((-(s + 1 - (a : ℂ) * Complex.I)) * (t : ℂ)) := fun t ↦
    (Complex.exp_add _ _).symm.trans (congrArg Complex.exp (by ring))
  simp_rw [hpt]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  exact neg_div_neg_eq 1 (s + 1 - (a : ℂ) * Complex.I)

/-- Unilateral complex Laplace transform $\mathcal{L}\{t \mapsto e^{-t}\cos(a t)\}(s) =
\frac{s + 1}{(s + 1)^2 + a^2}$ on $\{\mathrm{Re}(s) > -1\}$. -/
theorem laplaceTransform_dampedCos (a : ℝ) {s : ℂ} (hs : -1 < s.re) :
    LaplaceTransform.laplaceTransform (dampedCos a) s =
      (s + 1) / ((s + 1) ^ 2 + (a : ℂ) ^ 2) := by
  have hcos : ∀ t : ℝ, (dampedCos a t : ℂ) =
      (Complex.exp ((-1 + (a : ℂ) * Complex.I) * (t : ℂ)) +
        Complex.exp ((-1 + ((-a : ℝ) : ℂ) * Complex.I) * (t : ℂ))) / 2 := fun t ↦ by
    rw [complex_exp_neg_one_add_mul_I, complex_exp_neg_one_add_mul_I]
    simp [dampedCos_def, dampedSin_def, Real.cos_neg, Real.sin_neg]; ring
  have hint : ∀ b : ℝ, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Complex.exp ((-1 + (b : ℂ) * Complex.I) * (t : ℂ)))
      (Ioi (0 : ℝ)) := fun b ↦
    (integrableOn_exp_mul_complex_Ioi
      (show (-(s + 1 - (b : ℂ) * Complex.I)).re < 0 by simp; linarith) 0).congr_fun
      (fun t _ ↦ (congrArg Complex.exp (by ring)).trans
        (Complex.exp_add (-s * (t : ℂ)) ((-1 + (b : ℂ) * Complex.I) * (t : ℂ))))
      measurableSet_Ioi
  rw [LaplaceTransform.laplaceTransform_def]
  simp_rw [hcos, mul_div, mul_add]
  rw [integral_div, integral_add (hint a) (hint (-a)),
    laplaceTransform_dampedExp a hs, laplaceTransform_dampedExp (-a) hs]
  have hz₁ : s + 1 - (a : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hz₂ : s + 1 + (a : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
  have hprod : (s + 1 - (a : ℂ) * Complex.I) * (s + 1 + (a : ℂ) * Complex.I) =
      (s + 1) ^ 2 + (a : ℂ) ^ 2 := by
    calc (s + 1 - (a : ℂ) * Complex.I) * (s + 1 + (a : ℂ) * Complex.I)
        = (s + 1) ^ 2 - (a : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (s + 1) ^ 2 + (a : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hprod]; field_simp [hz₁, hz₂]; ring

/-- Unilateral complex Laplace transform $\mathcal{L}\{t \mapsto e^{-t}\sin(a t)\}(s) =
\frac{a}{(s + 1)^2 + a^2}$ on $\{\mathrm{Re}(s) > -1\}$. -/
theorem laplaceTransform_dampedSin (a : ℝ) {s : ℂ} (hs : -1 < s.re) :
    LaplaceTransform.laplaceTransform (dampedSin a) s =
      (a : ℂ) / ((s + 1) ^ 2 + (a : ℂ) ^ 2) := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hsin : ∀ t : ℝ, (dampedSin a t : ℂ) =
      (Complex.exp ((-1 + (a : ℂ) * Complex.I) * (t : ℂ)) -
        Complex.exp ((-1 + ((-a : ℝ) : ℂ) * Complex.I) * (t : ℂ))) / (2 * Complex.I) := fun t ↦ by
    rw [complex_exp_neg_one_add_mul_I, complex_exp_neg_one_add_mul_I]
    simp only [dampedCos_def, dampedSin_def, mul_neg, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    field_simp [hI]; ring
  have hint : ∀ b : ℝ, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Complex.exp ((-1 + (b : ℂ) * Complex.I) * (t : ℂ)))
      (Ioi (0 : ℝ)) := fun b ↦
    (integrableOn_exp_mul_complex_Ioi
      (show (-(s + 1 - (b : ℂ) * Complex.I)).re < 0 by simp; linarith) 0).congr_fun
      (fun t _ ↦ (congrArg Complex.exp (by ring)).trans
        (Complex.exp_add (-s * (t : ℂ)) ((-1 + (b : ℂ) * Complex.I) * (t : ℂ))))
      measurableSet_Ioi
  rw [LaplaceTransform.laplaceTransform_def]
  simp_rw [hsin, mul_div, mul_sub]
  rw [integral_div, integral_sub (hint a) (hint (-a)),
    laplaceTransform_dampedExp a hs, laplaceTransform_dampedExp (-a) hs]
  have hz₁ : s + 1 - (a : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hz₂ : s + 1 + (a : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
  have hprod : (s + 1 - (a : ℂ) * Complex.I) * (s + 1 + (a : ℂ) * Complex.I) =
      (s + 1) ^ 2 + (a : ℂ) ^ 2 := by
    calc (s + 1 - (a : ℂ) * Complex.I) * (s + 1 + (a : ℂ) * Complex.I)
        = (s + 1) ^ 2 - (a : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (s + 1) ^ 2 + (a : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hprod]; field_simp [hz₁, hz₂, hI]
  calc s + 1 + (a : ℂ) * Complex.I - (s + 1 - (a : ℂ) * Complex.I)
      = (a : ℂ) * Complex.I * 2 := by ring

/-! ### Common-Damping Oscillatory Distributions and Exact Minimal Order -/

/-- Common-damping harmonic oscillatory function of order $L$ with fundamental frequency $\omega$:
$f(t) = \mathbf{1}_{t \ge 0}\, e^{-t}(c_0 +
\sum_{l=1}^L (c_l \cos(l \omega t) + d_l \sin(l \omega t)))$. -/
@[expose] def oscillatoryDamped (L : ℕ) (ω c₀ : ℝ) (c d : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then
    Real.exp (-t) *
      (c₀ + ∑ l ∈ Finset.Icc 1 L,
        (c l * Real.cos ((l : ℝ) * ω * t) + d l * Real.sin ((l : ℝ) * ω * t)))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.oscillatoryDamped`. -/
lemma oscillatoryDamped_def (L : ℕ) (ω c₀ : ℝ) (c d : ℕ → ℝ) (t : ℝ) :
    oscillatoryDamped L ω c₀ c d t =
      if 0 ≤ t then
        Real.exp (-t) *
          (c₀ + ∑ l ∈ Finset.Icc 1 L,
            (c l * Real.cos ((l : ℝ) * ω * t) + d l * Real.sin ((l : ℝ) * ω * t)))
      else 0 := rfl

private def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

private def skew2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

private def dampedRotBlock (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => -θ | 1, 0 => θ | 1, 1 => -1

private lemma exp_smul_skew2 (u : ℝ) :
    NormedSpace.exp (u • skew2) = rot2 u := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ NormedSpace.exp (-(x • skew2)) * rot2 x
  have hexp_entry : ∀ (i j : Fin 2) (x : ℝ),
      HasDerivAt (fun y : ℝ ↦ NormedSpace.exp (-(y • skew2)) i j)
        ((-(NormedSpace.exp (-(x • skew2)) * skew2)) i j) x := by
    intro i j x
    have hcomp := (hasDerivAt_exp_smul_const skew2 (-x)).scomp x (hasDerivAt_neg x)
    have h0 : HasDerivAt (fun y : ℝ ↦ NormedSpace.exp (-(y • skew2)))
        ((-1 : ℝ) • (NormedSpace.exp (-(x • skew2)) * skew2)) x :=
      (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        dsimp [Function.comp_def]; rw [neg_smul]; rfl)).congr_deriv (by rw [neg_smul]; simp; rfl)
    refine ((entryCLM i j).hasFDerivAt.comp_hasDerivAt x h0).congr_deriv ?_
    simp [entryCLM]; rfl
  have hG_entry : ∀ i j : Fin 2, G u i j = G 0 i j := by
    intro i j
    have hG_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ G y i j) 0 x := by
      intro x
      have hrot_ij : ∀ a b : Fin 2,
          HasDerivAt (fun y : ℝ ↦ rot2 y a b) ((skew2 * rot2 x) a b) x := by
        intro a b; fin_cases a <;> fin_cases b <;>
          simp only [rot2, skew2, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
        · simpa using Real.hasDerivAt_cos x
        · refine (Real.hasDerivAt_sin x).neg.congr_deriv ?_; simp
        · simpa using Real.hasDerivAt_sin x
        · simpa using Real.hasDerivAt_cos x
      have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ ↦ (hexp_entry i k x).mul (hrot_ij k j)
      refine hsum.congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
      ring
    rcases le_total 0 u with hu | hu
    · exact le_antisymm (antitone_of_hasDerivAt_nonpos hG_deriv (fun _ ↦ le_rfl) hu)
        (monotone_of_hasDerivAt_nonneg hG_deriv (fun _ ↦ le_rfl) hu)
    · exact le_antisymm (monotone_of_hasDerivAt_nonneg hG_deriv (fun _ ↦ le_rfl) hu)
        (antitone_of_hasDerivAt_nonpos hG_deriv (fun _ ↦ le_rfl) hu)
  have hGu : G u = 1 := by
    ext i j; rw [hG_entry i j]; dsimp [G]
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul]
    fin_cases i <;> fin_cases j <;> simp [rot2]
  have hinv : NormedSpace.exp (u • skew2) * NormedSpace.exp (-(u • skew2)) = 1 := by
    have hexp_add := NormedSpace.exp_add_of_commute (Commute.refl (u • skew2)).neg_right
    exact hexp_add.symm.trans (by rw [add_neg_cancel, NormedSpace.exp_zero])
  calc NormedSpace.exp (u • skew2)
      = NormedSpace.exp (u • skew2) * G u := by rw [hGu, mul_one]
    _ = (NormedSpace.exp (u • skew2) * NormedSpace.exp (-(u • skew2))) * rot2 u := by
        dsimp [G]; rw [Matrix.mul_assoc]
    _ = rot2 u := by rw [hinv, one_mul]

private lemma exp_smul_dampedRotBlock (θ t : ℝ) :
    NormedSpace.exp (t • dampedRotBlock θ) = Real.exp (-t) • rot2 (t * θ) := by
  have hsplit : t • dampedRotBlock θ = (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (t * θ) • skew2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dampedRotBlock, skew2]
  have hexp_add := NormedSpace.exp_add_of_commute
    (show Commute ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((t * θ) • skew2) by
      simp [Commute, SemiconjBy, smul_smul, mul_comm])
  have hexp_one : NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hterm : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ • ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ n =
        ((n.factorial : ℝ)⁻¹ * (-t) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun n ↦ by
      rw [smul_pow, one_pow, smul_smul]
    simp_rw [hterm]
    have hmap := (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).map_tsum
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (-t))).symm
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using hmap
  rw [hsplit]
  refine hexp_add.trans ?_
  calc NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        NormedSpace.exp ((t * θ) • skew2)
      = (Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * rot2 (t * θ) :=
        congrArg₂ (· * ·) hexp_one (exp_smul_skew2 (t * θ))
    _ = Real.exp (-t) • rot2 (t * θ) := by rw [smul_mul_assoc, one_mul]

private def oscIndexEquiv (L : ℕ) : Unit ⊕ (Fin 2 × Fin L) ≃ Fin (2 * L + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (j, k) => ⟨2 * k.val + 1 + j.val, by omega⟩
  invFun i :=
    if h : i.val = 0 then Sum.inl ()
    else Sum.inr (⟨(i.val - 1) % 2, by omega⟩, ⟨(i.val - 1) / 2, by omega⟩)
  left_inv x := by
    rcases x with u | ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    · simp
    · dsimp; rw [dite_eq_right (by omega)]; simp; omega
  right_inv i := by
    ext; dsimp; split_ifs with h
    · exact h.symm
    · dsimp; omega

private def blockOscRingHom (L : ℕ) :
    ℝ × (Fin L → Matrix (Fin 2) (Fin 2) ℝ) →+* Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℝ where
  toFun p := Matrix.reindex (oscIndexEquiv L) (oscIndexEquiv L)
    (Matrix.fromBlocks (Matrix.diagonal fun _ : Unit ↦ p.1) 0 0 (Matrix.blockDiagonal p.2))
  map_one' := by
    ext i j
    obtain ⟨x, rfl⟩ := (oscIndexEquiv L).surjective i
    obtain ⟨y, rfl⟩ := (oscIndexEquiv L).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks, Matrix.blockDiagonal, Matrix.one_apply,
      Matrix.of_apply, Prod.fst_one, Prod.snd_one, Pi.one_apply]
    rcases x with u | ⟨ji, ki⟩ <;> rcases y with v | ⟨jj, kj⟩ <;>
      simp [oscIndexEquiv, and_comm]
    split_ifs <;> simp_all <;> omega
  map_mul' p q := by
    ext i j
    obtain ⟨x, rfl⟩ := (oscIndexEquiv L).surjective i
    obtain ⟨y, rfl⟩ := (oscIndexEquiv L).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.mul_apply, Prod.fst_mul, Prod.snd_mul]
    rw [← Equiv.sum_comp (oscIndexEquiv L)]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      Matrix.fromBlocks, Matrix.blockDiagonal, Matrix.of_apply]
    rcases x with u | ⟨ji, ki⟩ <;> rcases y with v | ⟨jj, kj⟩ <;> simp
    by_cases h : ki = kj
    · subst h; simp [Matrix.mul_apply]
    · simp [h]
  map_zero' := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
      Matrix.blockDiagonal, Matrix.zero_apply, Matrix.of_apply,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    rcases (oscIndexEquiv L).symm i with u | ⟨ji, ki⟩ <;>
      rcases (oscIndexEquiv L).symm j with v | ⟨jj, kj⟩ <;> simp
  map_add' p q := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
      Matrix.blockDiagonal, Matrix.add_apply, Matrix.of_apply,
      Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rcases (oscIndexEquiv L).symm i with u | ⟨ji, ki⟩ <;>
      rcases (oscIndexEquiv L).symm j with v | ⟨jj, kj⟩ <;> simp
    split_ifs <;> simp

/-- Explicit $(2 L + 1)$-dimensional block-diagonal matrix-exponential representation of the
common-damping oscillatory function of order $L$. -/
@[expose] def oscillatoryDampedRep (L : ℕ) (ω c₀ : ℝ) (c d : ℕ → ℝ) : MatrixExpRep (2 * L + 1) where
  init i :=
    if i.val = 0 then c₀
    else if (i.val - 1) % 2 = 0 then c ((i.val - 1) / 2 + 1) else d ((i.val - 1) / 2 + 1)
  gen := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then -1
    else if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i.val - 1) / 2 = (j.val - 1) / 2 then
      let θ : ℝ := (((i.val - 1) / 2 + 1 : ℕ) : ℝ) * ω
      match (⟨(i.val - 1) % 2, by omega⟩ : Fin 2), (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) with
      | 0, 0 => -1 | 0, 1 => -θ | 1, 0 => θ | 1, 1 => -1
    else 0
  exit i :=
    if i.val = 0 then 1 else if (i.val - 1) % 2 = 0 then 1 else 0

/-- The representation `oscillatoryDampedRep L ω c₀ c d` realizes `oscillatoryDamped L ω c₀ c d`
pointwise on $\mathbb{R}$. -/
theorem density_oscillatoryDampedRep (L : ℕ) (ω c₀ : ℝ) (c d : ℕ → ℝ) :
    (oscillatoryDampedRep L ω c₀ c d).density = oscillatoryDamped L ω c₀ c d := by
  ext t
  rw [MatrixExpRep.density_def, oscillatoryDamped_def]
  split_ifs with ht
  · have hgen_eq : (oscillatoryDampedRep L ω c₀ c d).gen =
        blockOscRingHom L (-1, fun k ↦ dampedRotBlock (((k.val + 1 : ℕ) : ℝ) * ω)) := by
      ext i j
      obtain ⟨x, rfl⟩ := (oscIndexEquiv L).surjective i
      obtain ⟨y, rfl⟩ := (oscIndexEquiv L).surjective j
      simp only [blockOscRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rcases x with u | ⟨ji, ki⟩ <;> rcases y with v | ⟨jj, kj⟩
      · simp [oscillatoryDampedRep, oscIndexEquiv]
      · simp [oscillatoryDampedRep, oscIndexEquiv]
      · simp [oscillatoryDampedRep, oscIndexEquiv]
      · have hne0 : ∀ (j : Fin 2) (k : Fin L), 2 * k.val + 1 + j.val ≠ 0 := fun _ _ ↦ by omega
        have hdiv : ∀ (j : Fin 2) (k : Fin L), (2 * k.val + 1 + j.val - 1) / 2 = k.val :=
          fun j k ↦ by omega
        have hmod : ∀ (j : Fin 2) (k : Fin L), (2 * k.val + 1 + j.val - 1) % 2 = j.val :=
          fun j k ↦ by omega
        simp only [Matrix.fromBlocks, Matrix.blockDiagonal, Sum.elim_inr, Matrix.of_apply,
          oscillatoryDampedRep, oscIndexEquiv, Equiv.coe_fn_mk, hne0, false_and,
          ↓reduceIte, hdiv, hmod, Fin.eta, Fin.val_inj, dampedRotBlock]
        by_cases hki : ki = kj
        · subst hki; simp; rfl
        · simp [hki]
    have hcont : Continuous (blockOscRingHom L) := continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [blockOscRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases (oscIndexEquiv L).symm i with u | ⟨ji, ki⟩ <;>
        rcases (oscIndexEquiv L).symm j with v | ⟨jj, kj⟩
      · exact continuous_fst
      · exact continuous_const
      · exact continuous_const
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply]
        by_cases h : ki = kj
        · subst h; simp only [↓reduceIte]; fun_prop
        · simp only [h, ↓reduceIte]; exact continuous_const
    have hexp := NormedSpace.map_exp (blockOscRingHom L) hcont
      (t • (-1, fun k : Fin L ↦ dampedRotBlock (((k.val + 1 : ℕ) : ℝ) * ω)))
    have hprod_exp :
        NormedSpace.exp (t • (-1, fun k : Fin L ↦ dampedRotBlock (((k.val + 1 : ℕ) : ℝ) * ω))) =
          (Real.exp (-t), fun k : Fin L ↦
            Real.exp (-t) • rot2 (t * (((k.val + 1 : ℕ) : ℝ) * ω))) := by
      have hfst := NormedSpace.map_exp
        (RingHom.fst ℝ (Fin L → Matrix (Fin 2) (Fin 2) ℝ)) continuous_fst
        (t • (-1, fun k : Fin L ↦ dampedRotBlock (((k.val + 1 : ℕ) : ℝ) * ω)))
      have hsnd := NormedSpace.map_exp
        (RingHom.snd ℝ (Fin L → Matrix (Fin 2) (Fin 2) ℝ)) continuous_snd
        (t • (-1, fun k : Fin L ↦ dampedRotBlock (((k.val + 1 : ℕ) : ℝ) * ω)))
      refine Prod.ext (hfst.trans (by simp [Real.exp_eq_exp_ℝ])) (funext fun k ↦ ?_)
      have hsnd' := congrFun hsnd k
      simp only [RingHom.coe_snd] at hsnd'
      refine hsnd'.trans ?_
      simp only [Pi.coe_exp]
      exact exp_smul_dampedRotBlock _ _
    have harg : blockOscRingHom L
        (t • (-1, fun k : Fin L ↦ dampedRotBlock (((k.val + 1 : ℕ) : ℝ) * ω))) =
        t • (oscillatoryDampedRep L ω c₀ c d).gen := by
      rw [hgen_eq]; ext i j
      obtain ⟨x, rfl⟩ := (oscIndexEquiv L).surjective i
      obtain ⟨y, rfl⟩ := (oscIndexEquiv L).surjective j
      rcases x with u | ⟨ji, ki⟩ <;> rcases y with v | ⟨jj, kj⟩ <;>
        simp [blockOscRingHom, Matrix.fromBlocks, Matrix.blockDiagonal]
    rw [harg] at hexp
    have hexp' : blockOscRingHom L
        (Real.exp (-t), fun k : Fin L ↦
          Real.exp (-t) • rot2 (t * (((k.val + 1 : ℕ) : ℝ) * ω))) =
        NormedSpace.exp (t • (oscillatoryDampedRep L ω c₀ c d).gen) :=
      (congrArg (blockOscRingHom L) hprod_exp).symm.trans hexp
    rw [← hexp']
    have hsum_equiv : ∀ f : Fin (2 * L + 1) → ℝ,
        (∑ i : Fin (2 * L + 1), f i) =
          f ((oscIndexEquiv L) (Sum.inl ())) +
            ∑ k : Fin L, (f ((oscIndexEquiv L) (Sum.inr (0, k))) +
              f ((oscIndexEquiv L) (Sum.inr (1, k)))) := fun f ↦ by
      rw [← Equiv.sum_comp (oscIndexEquiv L), Fintype.sum_sum_type, Fintype.sum_unique,
        Fintype.sum_prod_type_right]
      simp [Fin.sum_univ_two]
    dsimp [dotProduct, Matrix.mulVec]
    rw [hsum_equiv]
    have h0 :
        (oscillatoryDampedRep L ω c₀ c d).init (oscIndexEquiv L (Sum.inl ())) *
          ∑ j : Fin (2 * L + 1),
            blockOscRingHom L (Real.exp (-t), fun k : Fin L ↦
              Real.exp (-t) • rot2 (t * (((k.val + 1 : ℕ) : ℝ) * ω)))
              (oscIndexEquiv L (Sum.inl ())) j *
            (oscillatoryDampedRep L ω c₀ c d).exit j =
        Real.exp (-t) * c₀ := by
      rw [hsum_equiv]
      simp [oscillatoryDampedRep, oscIndexEquiv, blockOscRingHom, Matrix.fromBlocks]; ring
    have hk_term : ∀ k : Fin L,
        (oscillatoryDampedRep L ω c₀ c d).init (oscIndexEquiv L (Sum.inr (0, k))) *
            ∑ j : Fin (2 * L + 1),
              blockOscRingHom L (Real.exp (-t), fun k : Fin L ↦
                Real.exp (-t) • rot2 (t * (((k.val + 1 : ℕ) : ℝ) * ω)))
                (oscIndexEquiv L (Sum.inr (0, k))) j *
              (oscillatoryDampedRep L ω c₀ c d).exit j +
          (oscillatoryDampedRep L ω c₀ c d).init (oscIndexEquiv L (Sum.inr (1, k))) *
            ∑ j : Fin (2 * L + 1),
              blockOscRingHom L (Real.exp (-t), fun k : Fin L ↦
                Real.exp (-t) • rot2 (t * (((k.val + 1 : ℕ) : ℝ) * ω)))
                (oscIndexEquiv L (Sum.inr (1, k))) j *
              (oscillatoryDampedRep L ω c₀ c d).exit j =
        Real.exp (-t) *
          (c (k.val + 1) * Real.cos (((k.val + 1 : ℕ) : ℝ) * ω * t) +
            d (k.val + 1) * Real.sin (((k.val + 1 : ℕ) : ℝ) * ω * t)) := by
      intro k
      simp_rw [hsum_equiv]
      simp only [blockOscRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.blockDiagonal_apply, zero_mul]
      simp only [oscillatoryDampedRep, oscIndexEquiv, Equiv.coe_fn_mk, Fin.val_zero,
        Fin.val_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, add_zero, Nat.mul_mod_right, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (by omega : 1 < 2), Nat.mul_div_right _ (by omega : 0 < 2),
        Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2)]
      dsimp [rot2]
      have hsum_k : ∀ (k₀ : Fin L) (r : ℝ), (∑ x : Fin L, if k₀ = x then r else 0) = r :=
        fun k₀ r ↦ by
          rw [Finset.sum_eq_single k₀]
          · simp
          · intro b _ hbk; exact ite_eq_right hbk.symm
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
      simp only [mul_one, mul_zero, add_zero, zero_add]
      rw [hsum_k, hsum_k]
      rw [show t * (((k.val + 1 : ℕ) : ℝ) * ω) = ((k.val + 1 : ℕ) : ℝ) * ω * t by ring]
      ring
    rw [h0]; simp_rw [hk_term]
    rw [← Finset.mul_sum, ← mul_add,
      Fin.sum_univ_eq_sum_range (fun x ↦
        c (x + 1) * Real.cos (((x + 1 : ℕ) : ℝ) * ω * t) +
          d (x + 1) * Real.sin (((x + 1 : ℕ) : ℝ) * ω * t)) L,
      Finset.range_eq_Ico]
    simp_rw [Nat.add_comm _ 1]
    rw [Finset.sum_Ico_add (fun l ↦
        c l * Real.cos ((l : ℝ) * ω * t) + d l * Real.sin ((l : ℝ) * ω * t)) 0 L 1,
      zero_add, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]
  · rfl

/-- Whenever `oscillatoryDamped L ω c₀ c d` is a valid probability density, its minimal
matrix-exponential order is at most $2 L + 1$. -/
theorem minimalMEOrder_oscillatoryDamped_le (L : ℕ) (ω c₀ : ℝ) (c d : ℕ → ℝ)
    (h_nonneg : ∀ t ≥ 0, 0 ≤ oscillatoryDamped L ω c₀ c d t)
    (h_int : (∫ t in Ioi (0 : ℝ), oscillatoryDamped L ω c₀ c d t) = 1) :
    minimalMEOrder (oscillatoryDamped L ω c₀ c d) ≤ 2 * L + 1 := by
  refine minimalMEOrder_le ⟨fun t ↦ ?_, h_int, oscillatoryDampedRep L ω c₀ c d,
    density_oscillatoryDampedRep L ω c₀ c d⟩
  by_cases ht : 0 ≤ t
  · exact h_nonneg t ht
  · rw [oscillatoryDamped_def, ite_eq_right ht]

/-- Exact minimal order theorem: when $\omega > 0$, $c_0 \ne 0$, $(c_l, d_l) \ne (0, 0)$ for every
$1 \le l \le L$, and `oscillatoryDamped L ω c₀ c d` is a valid density, its minimal
matrix-exponential order equals $2 L + 1$. -/
theorem minimalMEOrder_oscillatoryDamped_eq (L : ℕ) {ω c₀ : ℝ} {c d : ℕ → ℝ}
    (hω : 0 < ω) (hc₀ : c₀ ≠ 0) (hcd : ∀ l ∈ Finset.Icc 1 L, c l ≠ 0 ∨ d l ≠ 0)
    (h_nonneg : ∀ t ≥ 0, 0 ≤ oscillatoryDamped L ω c₀ c d t)
    (h_int : (∫ t in Ioi (0 : ℝ), oscillatoryDamped L ω c₀ c d t) = 1) :
    minimalMEOrder (oscillatoryDamped L ω c₀ c d) = 2 * L + 1 := by
  have his : IsMatrixExp (oscillatoryDamped L ω c₀ c d) :=
    ⟨2 * L + 1, fun t ↦ by
      by_cases ht : 0 ≤ t
      · exact h_nonneg t ht
      · rw [oscillatoryDamped_def, ite_eq_right ht],
      h_int, oscillatoryDampedRep L ω c₀ c d, density_oscillatoryDampedRep L ω c₀ c d⟩
  refine le_antisymm (minimalMEOrder_oscillatoryDamped_le L ω c₀ c d h_nonneg h_int) ?_
  let S : Finset ℕ := Finset.Icc 1 L
  let a : ℕ → ℝ := fun l ↦ (l : ℝ) * ω
  let Q₀ : ℂ[X] := X + 1
  let Ql : ℕ → ℂ[X] := fun l ↦ (X + 1) ^ 2 + Polynomial.C (((a l : ℝ) : ℂ) ^ 2)
  let Q : ℂ[X] := Q₀ * ∏ l ∈ S, Ql l
  let P : ℂ[X] :=
    Polynomial.C (c₀ : ℂ) * (∏ l ∈ S, Ql l) +
      ∑ l ∈ S,
        (Polynomial.C (c l : ℂ) * (X + 1) + Polynomial.C ((d l : ℂ) * ((a l : ℝ) : ℂ))) *
          (Q₀ * ∏ m ∈ S.erase l, Ql m)
  have hQ₀_monic : Q₀.Monic := monic_X_add_C 1
  have hQl_monic : ∀ l : ℕ, (Ql l).Monic := fun l ↦ by
    have hm : ((X + (1 : ℂ[X])) ^ 2).Monic := (monic_X_add_C (1 : ℂ)).pow 2
    refine hm.add_of_left (Polynomial.degree_C_le.trans_lt ?_)
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_pow,
      ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    norm_num
  have hprod_monic : (∏ l ∈ S, Ql l).Monic :=
    Polynomial.monic_prod_of_monic S Ql fun l _ ↦ hQl_monic l
  have hQ_ne : Q ≠ 0 := (hQ₀_monic.mul hprod_monic).ne_zero
  have hQ_deg : Q.natDegree = 2 * L + 1 := by
    dsimp [Q]
    rw [hQ₀_monic.natDegree_mul hprod_monic,
      Polynomial.natDegree_prod_of_monic S Ql fun l _ ↦ hQl_monic l]
    have hdeg0 : Q₀.natDegree = 1 := by simp [Q₀]
    have hdegl : ∀ l ∈ S, (Ql l).natDegree = 2 := fun l _ ↦ by
      dsimp [Ql]; rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [hdeg0, Finset.sum_congr rfl hdegl, Finset.sum_const, Nat.card_Icc]; simp; omega
  have ha_pos : ∀ l ∈ S, 0 < a l := fun l hl ↦ by
    simp only [S, Finset.mem_Icc] at hl; exact mul_pos (Nat.cast_pos.mpr (by omega)) hω
  have hno_common_root : ∀ z : ℂ, Q.eval z = 0 → P.eval z ≠ 0 := by
    intro z hQz
    dsimp [Q] at hQz
    rw [Polynomial.eval_mul, Polynomial.eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hQz
    rcases hQz with hQ₀z | ⟨l, hlS, hQlz⟩
    · have hz1 : z + 1 = 0 := by simpa [Q₀] using hQ₀z
      have hsum0 : (∑ l ∈ S,
          (Polynomial.C (c l : ℂ) * (X + 1) + Polynomial.C ((d l : ℂ) * ((a l : ℝ) : ℂ))) *
            (Q₀ * ∏ m ∈ S.erase l, Ql m)).eval z = 0 := by
        change Polynomial.evalRingHom z (∑ l ∈ S,
          (Polynomial.C (c l : ℂ) * (X + 1) + Polynomial.C ((d l : ℂ) * ((a l : ℝ) : ℂ))) *
            (Q₀ * ∏ m ∈ S.erase l, Ql m)) = 0
        rw [map_sum]; exact Finset.sum_eq_zero fun l _ ↦ by simp [Polynomial.coe_evalRingHom, hQ₀z]
      dsimp [P]; rw [Polynomial.eval_add, hsum0, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc₀)
        (Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_)
      dsimp [Ql]; rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, hz1, zero_pow two_ne_zero, zero_add,
        Polynomial.eval_C]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ha_pos l hl).ne')
    · have hz_sq : (z + 1) ^ 2 = -(((a l : ℝ) : ℂ) ^ 2) := by
        have h := hQlz; dsimp [Ql] at h
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_C] at h
        exact eq_neg_of_add_eq_zero_left h
      have hz1_ne : z + 1 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hz_sq
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ha_pos l hlS).ne')
          (neg_eq_zero.mp hz_sq.symm)
      have hsum_single : (∑ m ∈ S,
          ((Polynomial.C (c m : ℂ) * (X + 1) + Polynomial.C ((d m : ℂ) * ((a m : ℝ) : ℂ))) *
            (Q₀ * ∏ k ∈ S.erase m, Ql k)).eval z) =
          (((c l : ℂ) * (z + 1) + (d l : ℂ) * ((a l : ℝ) : ℂ)) *
            ((z + 1) * ∏ k ∈ S.erase l, (Ql k).eval z)) := by
        rw [Finset.sum_eq_single l]
        · simp [Q₀, Polynomial.eval_prod]
        · intro m _ hml
          simp [Polynomial.eval_prod,
            Finset.prod_eq_zero (f := fun k ↦ (Ql k).eval z)
              (Finset.mem_erase.mpr ⟨hml.symm, hlS⟩) hQlz]
        · intro hnot; exact absurd hlS hnot
      dsimp [P]; rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Finset.prod_eq_zero hlS hQlz, mul_zero, zero_add]
      change Polynomial.evalRingHom z (∑ m ∈ S,
        (Polynomial.C (c m : ℂ) * (X + 1) + Polynomial.C ((d m : ℂ) * ((a m : ℝ) : ℂ))) *
          (Q₀ * ∏ k ∈ S.erase m, Ql k)) ≠ 0
      rw [map_sum]; simp only [Polynomial.coe_evalRingHom]; rw [hsum_single]
      refine mul_ne_zero ?_ (mul_ne_zero hz1_ne (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_))
      · intro hlin
        rcases eq_or_ne (c l) 0 with hcl0 | hcl_ne
        · rw [hcl0, Complex.ofReal_zero, zero_mul, zero_add] at hlin
          have hdl_ne : d l ≠ 0 := (hcd l hlS).resolve_left (not_not.mpr hcl0)
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdl_ne)
            (Complex.ofReal_ne_zero.mpr (ha_pos l hlS).ne') hlin
        · have hratio : z + 1 = (((-d l / c l * a l : ℝ) : ℂ)) := by
            apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hcl_ne)
            rw [eq_neg_of_add_eq_zero_left hlin, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
              ← Complex.ofReal_neg, Complex.ofReal_inj]
            field_simp [hcl_ne]
          have hre := congrArg Complex.re hz_sq
          rw [hratio, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hre
          simp only [Complex.ofReal_re, Complex.neg_re] at hre
          nlinarith [sq_nonneg (-d l / c l * a l), sq_pos_of_pos (ha_pos l hlS)]
      · obtain ⟨hml, hmS⟩ := Finset.mem_erase.mp hm
        dsimp [Ql]; rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, hz_sq, ← Complex.ofReal_pow,
          ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
        have hne_a : a m ≠ a l := fun heq ↦
          hml (Nat.cast_injective (mul_right_cancel₀ hω.ne' heq))
        have hsq_ne : (a m) ^ 2 ≠ (a l) ^ 2 := fun hsq ↦
          hne_a ((sq_eq_sq₀ (ha_pos m hmS).le (ha_pos l hlS).le).mp hsq)
        intro heq_zero
        exact hsq_ne (by linear_combination heq_zero)
  have hcop : IsCoprime P Q := by
    refine IsRelPrime.isCoprime fun D hDP hDQ ↦ ?_
    by_contra hnot_unit
    have hdeg_pos : 0 < D.natDegree := Nat.pos_iff_ne_zero.mpr fun h0 ↦ hnot_unit <| by
      have hDC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : D.coeff 0 ≠ 0 := fun hc ↦ by
        rw [hDC, hc, map_zero] at hDQ; exact hQ_ne (zero_dvd_iff.mp hDQ)
      rw [hDC]; exact Polynomial.isUnit_C.mpr (Ne.isUnit hc0)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root D
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos))
    obtain ⟨R₁, hPR⟩ := hDP; obtain ⟨R₂, hQR⟩ := hDQ
    exact hno_common_root z (by rw [hQR, Polynomial.eval_mul, hz, zero_mul])
      (by rw [hPR, Polynomial.eval_mul, hz, zero_mul])
  have hlap : ∀ s : ℂ, -1 < s.re → Q.eval s ≠ 0 →
      LaplaceTransform.laplaceTransform (oscillatoryDamped L ω c₀ c d) s =
        P.eval s / Q.eval s := by
    intro s hs hQs
    have hQ₀s : s + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hQls : ∀ l ∈ S, (Ql l).eval s ≠ 0 := fun l hl h0 ↦ hQs <| by
      dsimp [Q]; rw [Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hl h0)
    have hint_cd : ∀ b : ℝ, IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (dampedCos b t : ℂ)) (Ioi (0 : ℝ)) ∧
        IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (dampedSin b t : ℂ)) (Ioi (0 : ℝ)) := by
      intro b; constructor
      · refine (integrableOn_exp_mul_Ioi (show -(s.re + 1) < 0 by linarith) 0).mono'
          (Continuous.aestronglyMeasurable (by unfold dampedCos; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, dampedCos_def,
          abs_mul, abs_of_pos (Real.exp_pos _), show (-s * (t : ℂ)).re = -s.re * t by simp]
        calc Real.exp (-s.re * t) * (Real.exp (-t) * |Real.cos (b * t)|)
            ≤ Real.exp (-s.re * t) * (Real.exp (-t) * 1) := by gcongr; exact Real.abs_cos_le_one _
          _ = Real.exp (-(s.re + 1) * t) := by rw [mul_one, ← Real.exp_add]; congr 1; ring
      · refine (integrableOn_exp_mul_Ioi (show -(s.re + 1) < 0 by linarith) 0).mono'
          (Continuous.aestronglyMeasurable (by unfold dampedSin; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, dampedSin_def,
          abs_mul, abs_of_pos (Real.exp_pos _), show (-s * (t : ℂ)).re = -s.re * t by simp]
        calc Real.exp (-s.re * t) * (Real.exp (-t) * |Real.sin (b * t)|)
            ≤ Real.exp (-s.re * t) * (Real.exp (-t) * 1) := by gcongr; exact Real.abs_sin_le_one _
          _ = Real.exp (-(s.re + 1) * t) := by rw [mul_one, ← Real.exp_add]; congr 1; ring
    have hpt_decomp : ∀ t ∈ Ioi (0 : ℝ),
        Complex.exp (-s * (t : ℂ)) * (oscillatoryDamped L ω c₀ c d t : ℂ) =
          (c₀ : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedCos 0 t : ℂ)) +
            ∑ l ∈ S,
              ((c l : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedCos (a l) t : ℂ)) +
                (d l : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedSin (a l) t : ℂ))) := fun t ht ↦ by
      rw [oscillatoryDamped_def, ite_eq_left (le_of_lt ht)]
      simp only [dampedCos_def, dampedSin_def, zero_mul, Real.cos_zero, mul_one,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum, S, a]
      rw [mul_add, mul_add]
      simp_rw [Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ ↦ by ring)
    have hint_cd_sum : ∀ l ∈ S, IntegrableOn
        (fun t : ℝ ↦ (c l : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedCos (a l) t : ℂ)) +
          (d l : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedSin (a l) t : ℂ)))
        (Ioi (0 : ℝ)) := fun l _ ↦
      ((hint_cd (a l)).1.const_mul _).add ((hint_cd (a l)).2.const_mul _)
    rw [LaplaceTransform.laplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi hpt_decomp,
      integral_add ((hint_cd 0).1.const_mul (c₀ : ℂ)) (integrable_finsetSum S hint_cd_sum),
      integral_const_mul, integral_finsetSum S hint_cd_sum]
    have hterm_lap : ∀ l ∈ S,
        (∫ t in Ioi (0 : ℝ),
          ((c l : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedCos (a l) t : ℂ)) +
            (d l : ℂ) * (Complex.exp (-s * (t : ℂ)) * (dampedSin (a l) t : ℂ)))) =
        ((c l : ℂ) * (s + 1) + (d l : ℂ) * ((a l : ℝ) : ℂ)) / (Ql l).eval s := fun l _ ↦ by
      rw [integral_add ((hint_cd (a l)).1.const_mul _) ((hint_cd (a l)).2.const_mul _),
        integral_const_mul, integral_const_mul, ← LaplaceTransform.laplaceTransform_def,
        ← LaplaceTransform.laplaceTransform_def, laplaceTransform_dampedCos (a l) hs,
        laplaceTransform_dampedSin (a l) hs]
      dsimp [Ql]; simp; ring
    rw [Finset.sum_congr rfl hterm_lap, ← LaplaceTransform.laplaceTransform_def,
      laplaceTransform_dampedCos 0 hs]
    have h0_simpl : (c₀ : ℂ) * ((s + 1) / ((s + 1) ^ 2 + ((0 : ℝ) : ℂ) ^ 2)) =
        (c₀ : ℂ) / (s + 1) := by
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      field_simp [hQ₀s]
    rw [h0_simpl]
    have hQ_eval : Q.eval s = (s + 1) * ∏ l ∈ S, (Ql l).eval s := by
      dsimp [Q, Q₀]; simp [Polynomial.eval_prod]
    have hP_ev : P.eval s =
        (c₀ : ℂ) * ∏ l ∈ S, (Ql l).eval s +
          ∑ l ∈ S, ((c l : ℂ) * (s + 1) + (d l : ℂ) * ((a l : ℝ) : ℂ)) *
            ((s + 1) * ∏ m ∈ S.erase l, (Ql m).eval s) := by
      dsimp [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      change Polynomial.evalRingHom s (∑ l ∈ S,
        (Polynomial.C (c l : ℂ) * (X + 1) + Polynomial.C ((d l : ℂ) * ((a l : ℝ) : ℂ))) *
          (Q₀ * ∏ m ∈ S.erase l, Ql m)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Q₀]
    rw [hQ_eval, eq_div_iff (by rwa [← hQ_eval]), hP_ev, add_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (by field_simp [hQ₀s]) (Finset.sum_congr rfl fun l hl ↦ ?_)
    have hprod_split : (∏ m ∈ S, (Ql m).eval s) =
        (Ql l).eval s * ∏ m ∈ S.erase l, (Ql m).eval s :=
      (Finset.mul_prod_erase S (fun m ↦ (Ql m).eval s) hl).symm
    rw [hprod_split]; have hQls_l := hQls l hl; field_simp [hQls_l]
  rw [← hQ_deg]
  exact le_minimalMEOrder_of_coprime_rational_laplace his hcop hQ_ne (-1) hlap

/-! ### Intended-Domain Positive and Sharpness Witnesses -/

private lemma oscillatoryDamped_one_witness_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ oscillatoryDamped 1 1 (4 / 5) (fun _ ↦ 2 / 5) (fun _ ↦ 0) t := by
  rw [oscillatoryDamped_def, ite_eq_left ht]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, zero_mul, add_zero]
  exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.neg_one_le_cos t])

private lemma oscillatoryDamped_one_witness_integral :
    (∫ t in Ioi (0 : ℝ), oscillatoryDamped 1 1 (4 / 5) (fun _ ↦ 2 / 5) (fun _ ↦ 0) t) = 1 := by
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      oscillatoryDamped 1 1 (4 / 5) (fun _ ↦ 2 / 5) (fun _ ↦ 0) t =
        (4 / 5 : ℝ) * dampedCos 0 t + (2 / 5 : ℝ) * dampedCos 1 t := fun t ht ↦ by
    rw [oscillatoryDamped_def, ite_eq_left (le_of_lt ht)]
    simp only [dampedCos_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
      zero_mul, add_zero, Real.cos_zero, mul_one]; ring
  have hint : ∀ a : ℝ, IntegrableOn (dampedCos a) (Ioi (0 : ℝ)) := fun a ↦
    (integrableOn_exp_neg_Ioi 0).mono'
      (Continuous.aestronglyMeasurable (by unfold dampedCos; fun_prop)) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [dampedCos_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioi_dampedCos 0, integral_Ioi_dampedCos 1]
  norm_num

/-- Positive witness: the normalized single-harmonic damped cosine density
$t \mapsto \mathbf{1}_{t \ge 0} e^{-t} \bigl(\frac{4}{5} + \frac{2}{5}\cos t\bigr)$ is a genuine
non-degenerate matrix-exponential density of minimal order $3$. -/
private theorem minimalMEOrder_oscillatoryDamped_one_witness :
    minimalMEOrder (oscillatoryDamped 1 1 (4 / 5) (fun _ ↦ 2 / 5) (fun _ ↦ 0)) = 3 :=
  minimalMEOrder_oscillatoryDamped_eq 1 zero_lt_one (by norm_num)
    (fun l hl ↦ by
      simp only [Finset.Icc_self, Finset.mem_singleton] at hl; subst hl; left; norm_num)
    oscillatoryDamped_one_witness_nonneg oscillatoryDamped_one_witness_integral

/-- Sharpness witness: when the harmonic amplitudes vanish ($c_1 = d_1 = 0$), the $L = 1$
oscillatory template degenerates to the standard exponential density
$t \mapsto \mathbf{1}_{t \ge 0} e^{-t}$, whose minimal order is $1 < 2 \cdot 1 + 1$. -/
theorem minimalMEOrder_oscillatoryDamped_zero_modes :
    minimalMEOrder (oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) = 1 := by
  have heq : oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) =
      (oscillatoryDampedRep 0 1 1 (fun _ ↦ 0) (fun _ ↦ 0)).density := by
    rw [density_oscillatoryDampedRep]; ext t; simp [oscillatoryDamped_def]
  have his1 : IsMatrixExpDensity (oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) 1 := by
    refine ⟨fun t ↦ ?_, ?_, oscillatoryDampedRep 0 1 1 (fun _ ↦ 0) (fun _ ↦ 0), heq.symm⟩
    · simp only [oscillatoryDamped_def, Finset.Icc_self, Finset.sum_singleton, zero_mul, add_zero,
        mul_one]
      split_ifs with ht
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · have hpt : ∀ t ∈ Ioi (0 : ℝ),
          oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) t = dampedCos 0 t := fun t ht ↦ by
        simp [oscillatoryDamped_def, dampedCos_def, le_of_lt ht]
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_Ioi_dampedCos 0]; norm_num
  have hge : 1 ≤ minimalMEOrder (oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) := by
    by_contra hlt
    have h0 : minimalMEOrder (oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) = 0 := by omega
    obtain ⟨_, hint0, rep0, hrep0⟩ := isMatrixExpDensity_minimalMEOrder ⟨1, his1⟩
    generalize hm :
      minimalMEOrder (oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)) = m at h0 rep0 hrep0
    subst h0
    have hzero : oscillatoryDamped 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
      rw [← hrep0]; ext t; simp [MatrixExpRep.density_def, dotProduct]
    rw [hzero] at hint0; simp at hint0
  have hle := minimalMEOrder_le his1
  omega

end ProbabilityTheory
