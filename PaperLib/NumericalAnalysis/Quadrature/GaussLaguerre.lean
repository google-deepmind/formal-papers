module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gauss–Laguerre Quadrature on `(0, ∞)`

Develops the `n`-point Gauss–Laguerre and generalized Gauss–Laguerre quadrature rules on
`(0, ∞)` against the Gamma weight `x ^ α * exp (-x)` (`-1 < α`) and the standard exponential
weight `exp (-x)` (`α = 0`), together with the exponentially scaled quadrature weights
`𝒜_i = w_i * μ_i ^ (-α) * exp μ_i` used to approximate unweighted semi-infinite integrals
`∫ x in Ioi 0, f x` by `∑ i, 𝒜_i * f μ_i`.

## Main declarations

* `Quadrature.gaussLaguerreNode`: the `n` strictly increasing positive roots
  `0 < μ_0 < μ_1 < ⋯ < μ_{n-1}` of the generalized Laguerre polynomial `L_n^{(α)}`.
* `Quadrature.gaussLaguerreWeight`: the `n`-point generalized Gauss–Laguerre Christoffel weights
  `w_i` for `-1 < α`.
* `Quadrature.integral_poly_mul_laguerreWeight_eq_sum`: exactness of `n`-point Gauss–Laguerre
  quadrature for every real polynomial of degree `< 2 * n`.
* `Quadrature.gaussLaguerreWeight_pos`, `Quadrature.sum_gaussLaguerreWeight_eq_Gamma`,
  `Quadrature.sum_gaussLaguerreWeight_zero_eq_one`: strict weight positivity and total weight
  identities (`Γ(α + 1)` in general, `1` for `α = 0` when `0 < n`).
* `Quadrature.gaussLaguerreWeight_eq_gamma_div_mul_deriv_sq`,
  `Quadrature.gaussLaguerreWeight_eq_gamma_mul_node_div_sq`,
  `Quadrature.gaussLaguerreWeight_zero_eq_div_sq`: closed-form Christoffel weight formulas
  `w_i = Γ(α + n + 1) / (n! * μ_i * (L_n^{(α)})'(μ_i)^2)` and
  `w_i = μ_i / ((n + 1) * L_{n+1}(μ_i))^2` (for `α = 0`).
* `Quadrature.gaussLaguerreExpWeight`, `Quadrature.gaussLaguerreExpQuad`,
  `Quadrature.integral_poly_mul_laguerreWeight_eq_gaussLaguerreExpQuad`: exponentially scaled
  quadrature weights `𝒜_i = w_i * μ_i ^ (-α) * exp μ_i` (`w_i * exp μ_i` at `α = 0`) and
  quadrature operator.
* `Quadrature.integral_expMeasure_eq_Ioi`, `Quadrature.integral_Ioi_comp_div`,
  `Quadrature.tendsto_gaussLaguerreQuad_of_bounded_continuous`,
  `Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn`,
  `Quadrature.tendsto_gaussLaguerreExpQuad_scaled_of_continuousOn`,
  exponential-measure Lebesgue integral identities and 1D weak and exponentially scaled convergence.
* `Quadrature.gaussLaguerre_witness_one`,
  `Quadrature.integral_poly_mul_exp_neg_ne_sum_gaussLaguerreWeight_sharp`: explicit `n = 1`
  witness and degree-`2 * n` quadrature sharpness.

## References

* Xiao Yue, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Zheng Ma, George K. Karagiannidis,
  *On the Ergodic Rate of Cognitive Radio Inspired Uplink Multiple Access*, arXiv:2204.05825
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Nat Polynomial Topology

namespace Quadrature

section NodesAndWeights

/-- The `i`-th ordered node `μ_i` (`i : Fin n`) of `n`-point generalized Gauss–Laguerre
quadrature with parameter `α`, given by the `i`-th smallest positive zero of `L_n^{(α)}`. -/
def gaussLaguerreNode (α : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  Polynomial.genLaguerreZero α n i

/-- Definitional unfolding lemma for `Quadrature.gaussLaguerreNode`. -/
theorem gaussLaguerreNode_def (α : ℝ) (n : ℕ) :
    gaussLaguerreNode α n = Polynomial.genLaguerreZero α n :=
  rfl

/-- Pointwise evaluation of `Quadrature.gaussLaguerreNode`. -/
@[simp, grind =]
theorem gaussLaguerreNode_apply (α : ℝ) (n : ℕ) (i : Fin n) :
    gaussLaguerreNode α n i = Polynomial.genLaguerreZero α n i :=
  rfl

/-- For `-1 < α`, every Gauss–Laguerre node `gaussLaguerreNode α n i` is strictly positive. -/
theorem gaussLaguerreNode_pos {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    0 < gaussLaguerreNode α n i :=
  Polynomial.genLaguerreZero_pos hα n i

/-- For `-1 < α`, the Gauss–Laguerre nodes `gaussLaguerreNode α n` are strictly increasing. -/
theorem strictMono_gaussLaguerreNode {α : ℝ} (hα : -1 < α) (n : ℕ) :
    StrictMono (gaussLaguerreNode α n) :=
  Polynomial.strictMono_genLaguerreZero hα n

/-- For `-1 < α`, the Gauss–Laguerre nodes `gaussLaguerreNode α n` are pairwise distinct. -/
theorem injective_gaussLaguerreNode {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Function.Injective (gaussLaguerreNode α n) :=
  (strictMono_gaussLaguerreNode hα n).injective

/-- For `-1 < α`, `L_n^{(α)}` vanishes at every Gauss–Laguerre node `gaussLaguerreNode α n i`. -/
theorem eval_genLaguerre_gaussLaguerreNode {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    (Polynomial.genLaguerre ℝ α n).eval (gaussLaguerreNode α n i) = 0 :=
  Polynomial.eval_genLaguerreZero hα n i

/-- Nodal factorization of `genLaguerre ℝ α n` over `gaussLaguerreNode α n`. -/
theorem genLaguerre_eq_C_mul_nodal {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Polynomial.genLaguerre ℝ α n =
      Polynomial.C ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
        Lagrange.nodal Finset.univ (gaussLaguerreNode α n) := by
  set μ := gaussLaguerreNode α n
  set ω : ℝ[X] := Lagrange.nodal Finset.univ μ
  have hμ : Function.Injective μ := injective_gaussLaguerreNode hα n
  have hω_monic : ω.Monic := Polynomial.monic_prod_X_sub_C μ Finset.univ
  have hω_deg : ω.natDegree = n := by simp [ω]
  have hc_ne : (-1 : ℝ) ^ n / (n.factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hrhs_ne : Polynomial.C ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ω ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hω_monic.ne_zero
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hμ.injOn ?_ ?_ ?_ fun i _ ↦ ?_
  · rw [Polynomial.degree_eq_natDegree (Polynomial.genLaguerre_ne_zero ℝ α n),
      Polynomial.natDegree_genLaguerre, Finset.card_univ, Fintype.card_fin]
  · rw [Polynomial.degree_eq_natDegree (Polynomial.genLaguerre_ne_zero ℝ α n),
      Polynomial.degree_eq_natDegree hrhs_ne, Polynomial.natDegree_genLaguerre,
      Polynomial.natDegree_C_mul hc_ne, hω_deg]
  · rw [Polynomial.leadingCoeff_genLaguerre,
      Polynomial.leadingCoeff_mul (Polynomial.C _) ω, Polynomial.leadingCoeff_C,
      hω_monic.leadingCoeff, mul_one]
  · rw [eval_genLaguerre_gaussLaguerreNode hα n i, Polynomial.eval_mul,
      Lagrange.eval_nodal_at_node (Finset.mem_univ i), mul_zero]

/-- The `i`-th generalized Gauss–Laguerre Christoffel weight `w_i` for `-1 < α`, integrating
polynomials against `x ^ α * Real.exp (-x)` on `(0, ∞)`. -/
def gaussLaguerreWeight (α : ℝ) (hα : -1 < α) (n : ℕ) (i : Fin n) : ℝ :=
  Polynomial.christoffelNumber (Polynomial.genLaguerreIntegralLinearMap hα)
    (gaussLaguerreNode α n) i

/-- Definitional unfolding lemma for `Quadrature.gaussLaguerreWeight`. -/
theorem gaussLaguerreWeight_def (α : ℝ) (hα : -1 < α) (n : ℕ) (i : Fin n) :
    gaussLaguerreWeight α hα n i =
      Polynomial.christoffelNumber (Polynomial.genLaguerreIntegralLinearMap hα)
        (gaussLaguerreNode α n) i :=
  rfl

private lemma genLaguerre_mul_orth {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∀ Q : ℝ[X], Q.degree < n →
      Polynomial.genLaguerreIntegralLinearMap hα (Polynomial.genLaguerre ℝ α n * Q) = 0 := by
  intro Q hQ
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  · rw [Polynomial.genLaguerreIntegralLinearMap_apply]
    rw [Polynomial.degree_eq_natDegree hQ0] at hQ
    have hnat : Q.natDegree < n := WithBot.coe_lt_coe.mp hQ
    have hcomm : (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ α n * Q).eval x * (x ^ α * Real.exp (-x))) =
        fun x : ℝ ↦ (Q.eval x * (Polynomial.genLaguerre ℝ α n).eval x) *
          (x ^ α * Real.exp (-x)) := by
      ext x; simp only [Polynomial.eval_mul]; ring
    rw [hcomm]
    exact Polynomial.integral_poly_mul_genLaguerre_eq_zero hα hnat

/-- **Exactness of `n`-point generalized Gauss–Laguerre quadrature**: for every `-1 < α` and
every polynomial `p : ℝ[X]` of degree strictly less than `2 * n`,
`∫ x in Ioi 0, p.eval x * (x ^ α * exp (-x)) = ∑ i, w_i * p.eval μ_i`. -/
theorem integral_poly_mul_laguerreWeight_eq_sum {α : ℝ} (hα : -1 < α) (n : ℕ) {p : ℝ[X]}
    (hp : p.degree < 2 * n) :
    ∫ x in Set.Ioi (0 : ℝ), p.eval x * (x ^ α * Real.exp (-x)) =
      ∑ i : Fin n, gaussLaguerreWeight α hα n i * p.eval (gaussLaguerreNode α n i) := by
  have hc_ne : (-1 : ℝ) ^ n / (n.factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  simpa only [Polynomial.genLaguerreIntegralLinearMap_apply, gaussLaguerreWeight_def] using
    Polynomial.quadrature_exact_of_degree_lt_two_mul hc_ne (injective_gaussLaguerreNode hα n)
      (genLaguerre_eq_C_mul_nodal hα n) (genLaguerre_mul_orth hα n) hp

/-- Strict positivity of every generalized Gauss–Laguerre quadrature weight (`-1 < α`). -/
theorem gaussLaguerreWeight_pos {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    0 < gaussLaguerreWeight α hα n i := by
  rw [gaussLaguerreWeight_def]
  refine Polynomial.christoffelNumber_pos
    (div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
    (injective_gaussLaguerreNode hα n) (genLaguerre_eq_C_mul_nodal hα n)
    (genLaguerre_mul_orth hα n) (fun q hq ↦ ?_) i
  rw [Polynomial.genLaguerreIntegralLinearMap_apply]
  have hint_q2 : IntegrableOn (fun x : ℝ ↦ (q ^ 2).eval x * (x ^ α * Real.exp (-x)))
      (Set.Ioi 0) :=
    Polynomial.integrableOn_poly_mul_laguerreWeight hα (q ^ 2)
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (q ^ 2).eval x * (x ^ α * Real.exp (-x)) := by
    intro x hx
    rw [Polynomial.eval_pow]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos hx α).le (Real.exp_pos _).le)
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi hnonneg) (fun hzero ↦ ?_)
  have hcont : ContinuousOn (fun x : ℝ ↦ (q ^ 2).eval x * (x ^ α * Real.exp (-x))) (Set.Ioi 0) :=
    (q ^ 2).continuous.continuousOn.mul
      ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)
  have hroot : ∀ x ∈ Set.Ioi (0 : ℝ), q.eval x = 0 := by
    intro x hx
    by_contra hqx
    set g : ℝ → ℝ := fun y ↦ (q ^ 2).eval y * (y ^ α * Real.exp (-y))
    have hgx : 0 < g x := by
      dsimp only [g]; rw [Polynomial.eval_pow]
      exact mul_pos (sq_pos_of_ne_zero hqx)
        (mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos _))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (Ioi_mem_nhds hx))
      (g x / 2) (half_pos hgx)
    set ε : ℝ := min (δ / 2) (x / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hx)
    have hsub : Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioi 0 := fun y hy ↦ by
      have h1 : ε ≤ x / 2 := min_le_right _ _
      change 0 < y
      linarith [hy.1, h1, hx]
    have hle_int : ∫ y in Set.Ioo (x - ε) (x + ε), g y ≤ ∫ y in Set.Ioi (0 : ℝ), g y :=
      setIntegral_mono_set hint_q2 (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg)
        (Filter.Eventually.of_forall hsub)
    have hconst_int : ∫ _ in Set.Ioo (x - ε) (x + ε), (g x / 2) ≤
        ∫ y in Set.Ioo (x - ε) (x + ε), g y := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hint_q2.mono_set hsub) measurableSet_Ioo fun y hy ↦ ?_
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have : ε ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hy.1, hy.2]
      have habs := hδ hdist
      rw [Real.dist_eq, abs_lt] at habs
      linarith [habs.1]
    have hval : ∫ _ in Set.Ioo (x - ε) (x + ε), (g x / 2) = 2 * ε * (g x / 2) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε_pos) (half_pos hgx)]
  exact hq (Polynomial.eq_zero_of_infinite_isRoot q
    ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ hroot x hx))

/-- Total weight identity: for `-1 < α` and `0 < n`, the Gauss–Laguerre weights sum to
`Real.Gamma (α + 1)`. -/
theorem sum_gaussLaguerreWeight_eq_Gamma {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, gaussLaguerreWeight α hα n i = Real.Gamma (α + 1) := by
  have hdeg : (1 : ℝ[X]).degree < 2 * n := by
    rw [Polynomial.degree_one]
    exact_mod_cast (by omega : 0 < 2 * n)
  have hex := (integral_poly_mul_laguerreWeight_eq_sum hα n hdeg).symm
  simp only [Polynomial.eval_one, mul_one, one_mul] at hex
  have hnorm := Polynomial.integral_genLaguerre_mul hα 0 0
  simp only [↓reduceIte, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Polynomial.genLaguerre_zero, Polynomial.eval_one, one_mul, add_zero] at hnorm
  exact hex.trans hnorm

/-- Total weight identity for standard Gauss–Laguerre quadrature (`α = 0`, `0 < n`):
`∑ i, w_i = 1`. -/
theorem sum_gaussLaguerreWeight_zero_eq_one {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i = 1 := by
  simpa using sum_gaussLaguerreWeight_eq_Gamma (α := 0) (neg_lt_zero.mpr one_pos) hn

end NodesAndWeights

section ClosedFormWeights

/-- Derivative-to-neighbor recurrence at every generalized Laguerre root `μ_i` (`-1 < α`):
`μ_i * (L_n^{(α)})'(μ_i) = (n + 1) * L_{n+1}^{(α)}(μ_i)`. -/
theorem gaussLaguerreNode_mul_deriv_genLaguerre_eq {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    gaussLaguerreNode α n i *
        (Polynomial.genLaguerre ℝ α n).derivative.eval (gaussLaguerreNode α n i) =
      ((n : ℝ) + 1) * (Polynomial.genLaguerre ℝ α (n + 1)).eval (gaussLaguerreNode α n i) := by
  have hn : 1 ≤ n := Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set μ := gaussLaguerreNode α (m + 1) i
  have hroot : (Polynomial.genLaguerre ℝ α (m + 1)).eval μ = 0 :=
    eval_genLaguerre_gaussLaguerreNode hα (m + 1) i
  have h1 := congrArg (Polynomial.eval μ) (Polynomial.X_mul_derivative_genLaguerre_succ ℝ α m)
  have h2 := congrArg (Polynomial.eval μ)
    (Polynomial.genLaguerre_mul_succ_of_one_le ℝ α (show 1 ≤ m + 1 by omega))
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
    Nat.add_sub_cancel, hroot, mul_zero, zero_sub] at h1 h2
  push_cast at h1 h2 ⊢
  linear_combination h1 - h2

/-- Nonvanishing of `(L_n^{(α)})'(μ_i)` at every Gauss–Laguerre node (`-1 < α`). -/
theorem deriv_genLaguerre_gaussLaguerreNode_ne_zero {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    (Polynomial.genLaguerre ℝ α n).derivative.eval (gaussLaguerreNode α n i) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := Polynomial.separable_genLaguerre hα n
  have hev := congrArg (Polynomial.eval (gaussLaguerreNode α n i)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    eval_genLaguerre_gaussLaguerreNode hα n i, mul_zero, zero_add] at hev
  exact right_ne_zero_of_mul_eq_one hev

/-- Nonvanishing of `L_{n+1}^{(α)}(μ_i)` at every Gauss–Laguerre node (`-1 < α`). -/
theorem genLaguerre_succ_gaussLaguerreNode_ne_zero {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    (Polynomial.genLaguerre ℝ α (n + 1)).eval (gaussLaguerreNode α n i) ≠ 0 := by
  intro h0
  have hrel := gaussLaguerreNode_mul_deriv_genLaguerre_eq hα n i
  rw [h0, mul_zero] at hrel
  exact mul_ne_zero (gaussLaguerreNode_pos hα n i).ne'
    (deriv_genLaguerre_gaussLaguerreNode_ne_zero hα n i) hrel

/-- **Closed-form derivative representation of generalized Gauss–Laguerre Christoffel weights**:
`w_i = Γ(α + n + 1) / (n! * μ_i * ((L_n^{(α)})'(μ_i))^2)` for every `-1 < α` and `i : Fin n`. -/
theorem gaussLaguerreWeight_eq_gamma_div_mul_deriv_sq {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    gaussLaguerreWeight α hα n i =
      Real.Gamma (α + n + 1) /
        ((n.factorial : ℝ) * gaussLaguerreNode α n i *
          ((Polynomial.genLaguerre ℝ α n).derivative.eval (gaussLaguerreNode α n i)) ^ 2) := by
  have hn : 1 ≤ n := Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set μ := gaussLaguerreNode α (m + 1) i
  let P : ℝ[X] := Polynomial.genLaguerre ℝ α (m + 1)
  let Q : ℝ[X] := Polynomial.genLaguerre ℝ α m
  have hP_root : P.eval μ = 0 := eval_genLaguerre_gaussLaguerreNode hα (m + 1) i
  have hXsub : Polynomial.X - Polynomial.C μ ∣ P := Polynomial.dvd_iff_isRoot.mpr hP_root
  set R : ℝ[X] := P / (Polynomial.X - Polynomial.C μ)
  have hPR : (Polynomial.X - Polynomial.C μ) * R = P :=
    EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero μ) hXsub
  have hR_deg : R.natDegree = m := by
    have hne : P ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ α (m + 1)
    have hR_ne : R ≠ 0 := fun h0 ↦ hne (by rw [← hPR, h0, mul_zero])
    have hdeg_eq := congrArg Polynomial.natDegree hPR
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hR_ne,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_genLaguerre] at hdeg_eq
    omega
  have hR_lc : R.leadingCoeff = P.leadingCoeff := by
    have hlc := congrArg Polynomial.leadingCoeff hPR
    rwa [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C μ).leadingCoeff, one_mul] at hlc
  let S : ℝ[X] := R + Polynomial.C (((m : ℝ) + 1)⁻¹) * Q
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hS_deg : S.natDegree < m ∨ S = 0 := by
    rcases eq_or_ne S 0 with h0 | hne
    · exact Or.inr h0
    · left
      rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      simp only [S, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with hmk | hkm
      · subst hmk
        have hRk : R.coeff m = R.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hR_deg]
        have hQk : Q.coeff m = Q.leadingCoeff := by
          rw [Polynomial.leadingCoeff, Polynomial.natDegree_genLaguerre]
        rw [hRk, hQk, hR_lc, Polynomial.leadingCoeff_genLaguerre,
          Polynomial.leadingCoeff_genLaguerre, pow_succ (-1 : ℝ) m, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      · have hRk : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQk : Q.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Polynomial.natDegree_genLaguerre]; exact hkm)
        rw [hRk, hQk, mul_zero, add_zero]
  have hSQ_int : ∫ x in Set.Ioi (0 : ℝ), (S * Q).eval x * (x ^ α * Real.exp (-x)) = 0 := by
    rcases hS_deg with hlt | h0
    · simpa only [Polynomial.eval_mul] using
        Polynomial.integral_poly_mul_genLaguerre_eq_zero hα hlt
    · simp [h0]
  have hQQ_int : ∫ x in Set.Ioi (0 : ℝ), (Q * Q).eval x * (x ^ α * Real.exp (-x)) =
      Real.Gamma (α + m + 1) / (m.factorial : ℝ) := by
    have hnorm := Polynomial.integral_genLaguerre_mul hα m m
    simp only [↓reduceIte] at hnorm
    refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans hnorm
    simp [Q]
  have hRQ_int : ∫ x in Set.Ioi (0 : ℝ), (R * Q).eval x * (x ^ α * Real.exp (-x)) =
      -(Real.Gamma (α + m + 1) / (((m + 1).factorial : ℝ))) := by
    have hsplit : (fun x : ℝ ↦ (S * Q).eval x * (x ^ α * Real.exp (-x))) =
        fun x : ℝ ↦ (R * Q).eval x * (x ^ α * Real.exp (-x)) +
          ((m : ℝ) + 1)⁻¹ * ((Q * Q).eval x * (x ^ α * Real.exp (-x))) := by
      ext x
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ congrFun hsplit x),
      integral_add (Polynomial.integrableOn_poly_mul_laguerreWeight hα (R * Q))
        ((Polynomial.integrableOn_poly_mul_laguerreWeight hα (Q * Q)).const_mul _),
      integral_const_mul, hQQ_int] at hSQ_int
    have hfac : (((m + 1).factorial : ℝ)) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [hfac]
    field_simp [hm1_ne, hfac_ne] at hSQ_int ⊢
    linear_combination hSQ_int
  have hRQ_deg : (R * Q).degree < 2 * (m + 1) := by
    have hle : (R * Q).natDegree ≤ 2 * m :=
      Polynomial.natDegree_mul_le.trans (by rw [hR_deg, Polynomial.natDegree_genLaguerre]; omega)
    exact Polynomial.degree_le_natDegree.trans_lt
      (by exact_mod_cast (by omega : (R * Q).natDegree < 2 * (m + 1)))
  have hquad := integral_poly_mul_laguerreWeight_eq_sum hα (m + 1) hRQ_deg
  rw [hRQ_int] at hquad
  have hR_at : ∀ k : Fin (m + 1), R.eval (gaussLaguerreNode α (m + 1) k) =
      if k = i then P.derivative.eval μ else 0 := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp only [↓reduceIte]
      have hd := congrArg (Polynomial.eval μ) (congrArg Polynomial.derivative hPR)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
        at hd
      exact hd
    · simp only [hki, ↓reduceIte]
      have hev := congrArg (Polynomial.eval (gaussLaguerreNode α (m + 1) k)) hPR
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        eval_genLaguerre_gaussLaguerreNode hα (m + 1) k] at hev
      have hne : gaussLaguerreNode α (m + 1) k - μ ≠ 0 :=
        sub_ne_zero.mpr ((injective_gaussLaguerreNode hα (m + 1)).ne hki)
      exact (mul_eq_zero.mp hev).resolve_left hne
  have hsum_eq : ∑ k : Fin (m + 1),
      gaussLaguerreWeight α hα (m + 1) k * (R * Q).eval (gaussLaguerreNode α (m + 1) k) =
      gaussLaguerreWeight α hα (m + 1) i * P.derivative.eval μ * Q.eval μ := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        simp only [Polynomial.eval_mul, hR_at k, hki, ↓reduceIte, zero_mul, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
    simp only [Polynomial.eval_mul, hR_at i, ↓reduceIte]
    change gaussLaguerreWeight α hα (m + 1) i * (P.derivative.eval μ * Q.eval μ) = _
    ring
  rw [hsum_eq] at hquad
  have hQ_rel : μ * P.derivative.eval μ = -(α + (m : ℝ) + 1) * Q.eval μ := by
    have h1 := congrArg (Polynomial.eval μ) (Polynomial.X_mul_derivative_genLaguerre_succ ℝ α m)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at h1
    change μ * P.derivative.eval μ =
      ((m : ℝ) + 1) * P.eval μ - ((m : ℝ) + α + 1) * Q.eval μ at h1
    rw [hP_root, mul_zero, zero_sub] at h1
    rw [h1]
    ring
  have hαm_pos : 0 < α + (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hQ_val : Q.eval μ = -(μ * P.derivative.eval μ) / (α + (m : ℝ) + 1) := by
    rw [eq_div_iff hαm_pos.ne']
    linear_combination hQ_rel
  rw [hQ_val] at hquad
  have hΓ_rec : Real.Gamma (α + ↑(m + 1) + 1) = (α + (m : ℝ) + 1) * Real.Gamma (α + m + 1) := by
    have harg : α + ↑(m + 1) + 1 = (α + m + 1) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one hαm_pos.ne']
  have hden_ne : ((m + 1).factorial : ℝ) * μ * (P.derivative.eval μ) ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero)
        (gaussLaguerreNode_pos hα (m + 1) i).ne')
      (pow_ne_zero 2 (deriv_genLaguerre_gaussLaguerreNode_ne_zero hα (m + 1) i))
  rw [hΓ_rec, eq_div_iff hden_ne]
  have hfac_ne : (((m + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  field_simp [hαm_pos.ne', hfac_ne] at hquad
  have hquad' := neg_inj.mp hquad
  calc gaussLaguerreWeight α hα (m + 1) i *
        (((m + 1).factorial : ℝ) * μ * (P.derivative.eval μ) ^ 2)
      = ((m + 1).factorial : ℝ) *
          gaussLaguerreWeight α hα (m + 1) i * (P.derivative.eval μ) ^ 2 * μ := by ring
    _ = (α + (m : ℝ) + 1) * Real.Gamma (α + m + 1) := hquad'.symm

/-- **Closed-form neighbor-polynomial representation of generalized Gauss–Laguerre weights**:
`w_i = (Γ(α + n + 1) / n!) * (μ_i / ((n + 1) * L_{n+1}^{(α)}(μ_i))^2)`. -/
theorem gaussLaguerreWeight_eq_gamma_mul_node_div_sq {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    gaussLaguerreWeight α hα n i =
      (Real.Gamma (α + n + 1) / (n.factorial : ℝ)) *
        (gaussLaguerreNode α n i /
          (((n : ℝ) + 1) *
            (Polynomial.genLaguerre ℝ α (n + 1)).eval (gaussLaguerreNode α n i)) ^ 2) := by
  rw [gaussLaguerreWeight_eq_gamma_div_mul_deriv_sq hα n i,
    ← gaussLaguerreNode_mul_deriv_genLaguerre_eq hα n i]
  have hμ_ne : gaussLaguerreNode α n i ≠ 0 := (gaussLaguerreNode_pos hα n i).ne'
  have hd_ne : (Polynomial.genLaguerre ℝ α n).derivative.eval (gaussLaguerreNode α n i) ≠ 0 :=
    deriv_genLaguerre_gaussLaguerreNode_ne_zero hα n i
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hμ_ne, hd_ne, hfac_ne]

/-- **Closed-form standard Gauss–Laguerre Christoffel weights** (`α = 0`):
`w_i = μ_i / ((n + 1) * L_{n+1}(μ_i))^2` (Abramowitz & Stegun 25.4.45). -/
theorem gaussLaguerreWeight_zero_eq_div_sq (n : ℕ) (i : Fin n) :
    gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i =
      gaussLaguerreNode 0 n i /
        (((n : ℝ) + 1) *
          (Polynomial.genLaguerre ℝ 0 (n + 1)).eval (gaussLaguerreNode 0 n i)) ^ 2 := by
  rw [gaussLaguerreWeight_eq_gamma_mul_node_div_sq (neg_lt_zero.mpr one_pos) n i]
  have hgam : Real.Gamma (0 + (n : ℝ) + 1) / (n.factorial : ℝ) = 1 := by
    rw [zero_add, Real.Gamma_nat_eq_factorial]
    exact div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [hgam, one_mul]

end ClosedFormWeights

section ExponentiallyScaledQuadrature

/-- Exponentially scaled `n`-point generalized Gauss–Laguerre quadrature weight
`𝒜_i = w_i * μ_i ^ (-α) * exp μ_i`, approximating `∫ x in Ioi 0, f x` by
`∑ i : Fin n, 𝒜_i * f μ_i`. -/
def gaussLaguerreExpWeight (α : ℝ) (hα : -1 < α) (n : ℕ) (i : Fin n) : ℝ :=
  gaussLaguerreWeight α hα n i * (gaussLaguerreNode α n i) ^ (-α) *
    Real.exp (gaussLaguerreNode α n i)

/-- Definitional unfolding lemma for `Quadrature.gaussLaguerreExpWeight`. -/
theorem gaussLaguerreExpWeight_def (α : ℝ) (hα : -1 < α) (n : ℕ) (i : Fin n) :
    gaussLaguerreExpWeight α hα n i =
      gaussLaguerreWeight α hα n i * (gaussLaguerreNode α n i) ^ (-α) *
        Real.exp (gaussLaguerreNode α n i) :=
  rfl

/-- At `α = 0`, the exponentially scaled Gauss–Laguerre weight simplifies to `w_i * exp μ_i`. -/
@[simp, grind =]
theorem gaussLaguerreExpWeight_zero (n : ℕ) (i : Fin n) :
    gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i =
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i * Real.exp (gaussLaguerreNode 0 n i) := by
  simp [gaussLaguerreExpWeight_def]

/-- Strict positivity of every exponentially scaled Gauss–Laguerre weight (`-1 < α`). -/
theorem gaussLaguerreExpWeight_pos {α : ℝ} (hα : -1 < α) (n : ℕ) (i : Fin n) :
    0 < gaussLaguerreExpWeight α hα n i :=
  mul_pos
    (mul_pos (gaussLaguerreWeight_pos hα n i)
      (Real.rpow_pos_of_pos (gaussLaguerreNode_pos hα n i) (-α)))
    (Real.exp_pos _)

/-- The `n`-point exponentially scaled generalized Gauss–Laguerre quadrature operator
`∑ i : Fin n, 𝒜_i * f μ_i` for semi-infinite integrals `∫ x in Ioi 0, f x`. -/
def gaussLaguerreExpQuad (α : ℝ) (hα : -1 < α) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, gaussLaguerreExpWeight α hα n i * f (gaussLaguerreNode α n i)

/-- Definitional unfolding lemma for `Quadrature.gaussLaguerreExpQuad`. -/
theorem gaussLaguerreExpQuad_def (α : ℝ) (hα : -1 < α) (n : ℕ) (f : ℝ → ℝ) :
    gaussLaguerreExpQuad α hα n f =
      ∑ i : Fin n, gaussLaguerreExpWeight α hα n i * f (gaussLaguerreNode α n i) :=
  rfl

/-- Exactness of `gaussLaguerreExpQuad` on functions of the form `x ↦ p.eval x * (x ^ α * exp (-x))`
with `p.degree < 2 * n`. -/
theorem integral_poly_mul_laguerreWeight_eq_gaussLaguerreExpQuad {α : ℝ} (hα : -1 < α) (n : ℕ)
    {p : ℝ[X]} (hp : p.degree < 2 * n) :
    ∫ x in Set.Ioi (0 : ℝ), p.eval x * (x ^ α * Real.exp (-x)) =
      gaussLaguerreExpQuad α hα n (fun x ↦ p.eval x * (x ^ α * Real.exp (-x))) := by
  rw [integral_poly_mul_laguerreWeight_eq_sum hα n hp, gaussLaguerreExpQuad_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hμ : 0 < gaussLaguerreNode α n i := gaussLaguerreNode_pos hα n i
  rw [gaussLaguerreExpWeight_def]
  calc gaussLaguerreWeight α hα n i * p.eval (gaussLaguerreNode α n i)
      = gaussLaguerreWeight α hα n i *
          ((gaussLaguerreNode α n i ^ (-α) * gaussLaguerreNode α n i ^ α) *
            (Real.exp (gaussLaguerreNode α n i) * Real.exp (-gaussLaguerreNode α n i))) *
          p.eval (gaussLaguerreNode α n i) := by
          rw [← Real.rpow_add hμ, neg_add_cancel, Real.rpow_zero, one_mul,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (gaussLaguerreWeight α hα n i * gaussLaguerreNode α n i ^ (-α) *
          Real.exp (gaussLaguerreNode α n i)) *
          (p.eval (gaussLaguerreNode α n i) *
            (gaussLaguerreNode α n i ^ α * Real.exp (-gaussLaguerreNode α n i))) := by ring

end ExponentiallyScaledQuadrature

section WeakConvergenceAndWitnesses

/-- Integration against the exponential probability measure `ProbabilityTheory.expMeasure r`
(`0 < r`) coincides with the Lebesgue integral on `(0, ∞)` against `r * exp (-(r * x))`. -/
theorem integral_expMeasure_eq_Ioi {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.expMeasure r) =
      ∫ x in Set.Ioi (0 : ℝ), f x * (r * Real.exp (-(r * x))) := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 r) :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 r)
  have hdens : (fun x : ℝ ↦ f x * (ProbabilityTheory.gammaPDF 1 r x).toReal) =ᵐ[volume]
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ f x * (r * Real.exp (-(r * x)))) := by
    filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x (hx : x ≠ 0)
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · rw [ProbabilityTheory.gammaPDF_of_neg hx_neg, ENNReal.toReal_zero, mul_zero,
        Set.indicator_of_notMem (by simp [hx_neg.le])]
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx_pos.le,
        ENNReal.toReal_ofReal (by positivity), Set.indicator_of_mem hx_pos]
      simp [Real.rpow_zero]
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f]
  refine (integral_congr_ae ?_).trans (integral_indicator measurableSet_Ioi)
  filter_upwards [hdens] with x hx
  simpa only [smul_eq_mul, mul_comm] using hx

private lemma integral_expMeasure_one_eq_Ioi (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.expMeasure 1) =
      ∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-x) := by
  simpa using integral_expMeasure_eq_Ioi one_pos f

/-- Change of variables `u = r * x` on `(0, ∞)` (`0 < r`):
`∫ u in Ioi 0, (1 / r) * f (u / r) = ∫ x in Ioi 0, f x`. -/
theorem integral_Ioi_comp_div {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), (1 / r) * f (u / r) = ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [integral_const_mul]
  let g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) f
  have h1 : ∫ u in Set.Ioi (0 : ℝ), f (u / r) = ∫ u, g (r⁻¹ * u) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext u
    simp only [g, Set.indicator_apply, Set.mem_Ioi, div_eq_inv_mul]
    simp only [mul_pos_iff_of_pos_left (inv_pos.mpr hr)]
  have hme := (Homeomorph.mulLeft₀ (r⁻¹) (inv_ne_zero hr.ne')).measurableEmbedding
  have hmap := hme.integral_map (μ := volume) g
  change ∫ y : ℝ, g y ∂Measure.map (fun x : ℝ ↦ r⁻¹ * x) volume = _ at hmap
  rw [Real.map_volume_mul_left (inv_ne_zero hr.ne'), inv_inv, abs_of_pos hr,
    integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul] at hmap
  change r * ∫ x : ℝ, g x = ∫ u : ℝ, g (r⁻¹ * u) at hmap
  rw [h1, ← hmap, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul,
    integral_indicator measurableSet_Ioi]

/-- The standard exponential law `ProbabilityTheory.expMeasure 1` is moment-determinate by
Carleman's criterion, since its `2n`-th moment is `(2n)! ≤ (2n)^{2n}`. -/
theorem isMomentDeterminate_expMeasure_one :
    ProbabilityTheory.IsMomentDeterminate
      ⟨ProbabilityTheory.expMeasure 1,
        ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos⟩ := by
  let μExp : ProbabilityMeasure ℝ :=
    ⟨ProbabilityTheory.expMeasure 1, ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos⟩
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 1) :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 1)
  have hint_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μExp : Measure ℝ) := by
    intro k
    have hint_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Set.Ioi 0) := by
      simpa using Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (neg_lt_zero.mpr one_pos)
        (Polynomial.X ^ k)
    change Integrable (fun x : ℝ ↦ x ^ k) (ProbabilityTheory.expMeasure 1)
    rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
      integrable_withDensity_iff hmeas (by filter_upwards with x; exact ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ x ^ k * (ProbabilityTheory.gammaPDF 1 1 x).toReal) =ᵐ[volume]
        Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ k * Real.exp (-x)) := by
      filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x (hx : x ≠ 0)
      rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
      · rw [ProbabilityTheory.gammaPDF_of_neg hx_neg, ENNReal.toReal_zero, mul_zero,
          Set.indicator_of_notMem (by simp [hx_neg.le])]
      · rw [ProbabilityTheory.gammaPDF_of_nonneg hx_pos.le,
          ENNReal.toReal_ofReal (by positivity), Set.indicator_of_mem hx_pos]
        simp [Real.rpow_zero]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi).congr hcongr.symm
  refine ProbabilityTheory.isMomentDeterminate_of_carleman hint_pow ?_
  refine ProbabilityTheory.satisfiesCarlemanSeries_of_le_two_mul_pow
    (m := fun k : ℕ ↦ ∫ x : ℝ, x ^ k ∂(μExp : Measure ℝ))
    (A := 1) one_pos fun n hn ↦ ?_
  clear hn
  have hmom : ∫ x : ℝ, x ^ (2 * n) ∂(μExp : Measure ℝ) = ((2 * n).factorial : ℝ) := by
    change ∫ x : ℝ, x ^ (2 * n) ∂(ProbabilityTheory.expMeasure 1) = _
    rw [integral_expMeasure_one_eq_Ioi]
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := ((2 * n : ℕ) : ℝ) + 1) (r := 1) (by positivity) one_pos
    rw [div_one, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial] at hgam
    refine (setIntegral_congr_fun measurableSet_Ioi fun x (_ : 0 < x) ↦ ?_).trans hgam
    rw [one_mul, add_sub_cancel_right, Real.rpow_natCast]
  rw [hmom]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [one_mul]
  exact_mod_cast Nat.factorial_le_pow (2 * n)

/-- Discrete probability measure induced by the `(n + 1)`-point standard Gauss–Laguerre rule. -/
def gaussLaguerreDiscreteMeasure (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨∑ i : Fin (n + 1),
      ENNReal.ofReal (gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i) •
        Measure.dirac (gaussLaguerreNode 0 (n + 1) i),
    { measure_univ := by
        rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
            (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (n + 1) i).le),
          sum_gaussLaguerreWeight_zero_eq_one (Nat.succ_pos n), ENNReal.ofReal_one] }⟩

/-- **Convergence of Gauss–Laguerre quadrature on bounded continuous functions**: for every
`h : BoundedContinuousFunction ℝ ℝ`, the `(n + 1)`-point standard Gauss–Laguerre quadrature sum
converges to `∫ x, h x ∂(expMeasure 1)` as `n → ∞`. -/
theorem tendsto_gaussLaguerreQuad_of_bounded_continuous (h : BoundedContinuousFunction ℝ ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ i : Fin (n + 1),
        gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
          h (gaussLaguerreNode 0 (n + 1) i))
      Filter.atTop
      (𝓝 (∫ x, h x ∂(ProbabilityTheory.expMeasure 1))) := by
  have hint_disc : ∀ (n : ℕ) (f : ℝ → ℝ),
      Integrable f (gaussLaguerreDiscreteMeasure n : Measure ℝ) ∧
        ∫ x, f x ∂(gaussLaguerreDiscreteMeasure n : Measure ℝ) =
          ∑ i : Fin (n + 1),
            gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
              f (gaussLaguerreNode 0 (n + 1) i) := by
    intro n f
    have hint_each : ∀ i : Fin (n + 1),
        Integrable f
          (ENNReal.ofReal (gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i) •
            Measure.dirac (gaussLaguerreNode 0 (n + 1) i)) := fun i ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hint_sum : Integrable f
        (Measure.sum fun i : Fin (n + 1) ↦
          ENNReal.ofReal (gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i) •
            Measure.dirac (gaussLaguerreNode 0 (n + 1) i)) :=
      integrable_sum_measure hint_each
        (summable_of_ne_finset_zero (s := Finset.univ) fun i hi ↦ absurd (Finset.mem_univ i) hi)
    have hint_coe : Integrable f (gaussLaguerreDiscreteMeasure n : Measure ℝ) := by
      change Integrable f (∑ i : Fin (n + 1), _)
      rwa [← Measure.sum_fintype]
    refine ⟨hint_coe, ?_⟩
    change ∫ x, f x ∂(∑ i : Fin (n + 1), _) = _
    rw [← Measure.sum_fintype, integral_sum_measure hint_sum, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (n + 1) i).le]
  let μTarget : ProbabilityMeasure ℝ :=
    ⟨ProbabilityTheory.expMeasure 1, ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos⟩
  have hweak : Filter.Tendsto gaussLaguerreDiscreteMeasure Filter.atTop (𝓝 μTarget) := by
    refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
      isMomentDeterminate_expMeasure_one
      (fun k ↦ Filter.Eventually.of_forall fun n ↦ (hint_disc n _).1) (fun k ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    rw [(hint_disc n (fun x : ℝ ↦ x ^ k)).2]
    change ∫ x : ℝ, x ^ k ∂(ProbabilityTheory.expMeasure 1) = _
    rw [integral_expMeasure_one_eq_Ioi]
    have hdeg : (Polynomial.X ^ k : ℝ[X]).degree < 2 * (n + 1) := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast (by omega : k < 2 * (n + 1))
    have hex :=
      integral_poly_mul_laguerreWeight_eq_sum (α := 0) (neg_lt_zero.mpr one_pos) (n + 1) hdeg
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Real.rpow_zero, one_mul] using hex
  have htend := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak h
  refine htend.congr fun n ↦ ?_
  exact (hint_disc n h).2

/-- **Convergence of exponentially scaled Gauss–Laguerre quadrature**: if `f : ℝ → ℝ` is
continuous on `[0, ∞)` and `x ↦ exp x * f x` is bounded on `[0, ∞)`, then `(n + 1)`-point
`gaussLaguerreExpQuad` converges to `∫ x in Ioi 0, f x` as `n → ∞`. -/
theorem tendsto_gaussLaguerreExpQuad_of_continuousOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), |Real.exp x * f x| ≤ C) :
    Filter.Tendsto
      (fun n : ℕ ↦ gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) (n + 1) f)
      Filter.atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) := by
  obtain ⟨C, hC⟩ := hbound
  let g : ℝ → ℝ := fun x ↦ Real.exp (max x 0) * f (max x 0)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_id.max continuous_const)).mul
      (hf_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0)
  let h : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨g, hg_cont⟩, ⟨C + C, fun x y ↦
      (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans
        (add_le_add (hC (max x 0) (le_max_right x 0)) (hC (max y 0) (le_max_right y 0))))⟩⟩
  have htend := tendsto_gaussLaguerreQuad_of_bounded_continuous h
  have hint_eq : ∫ x, h x ∂(ProbabilityTheory.expMeasure 1) = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [integral_expMeasure_one_eq_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    change Real.exp (max x 0) * f (max x 0) * Real.exp (-x) = f x
    rw [max_eq_left hx.le, mul_assoc, mul_comm (f x), ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  rw [hint_eq] at htend
  refine htend.congr fun n ↦ ?_
  rw [gaussLaguerreExpQuad_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hμ : 0 < gaussLaguerreNode 0 (n + 1) i :=
    gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (n + 1) i
  change gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i *
      (Real.exp (max (gaussLaguerreNode 0 (n + 1) i) 0) *
        f (max (gaussLaguerreNode 0 (n + 1) i) 0)) =
    gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (n + 1) i * f (gaussLaguerreNode 0 (n + 1) i)
  rw [max_eq_left hμ.le, gaussLaguerreExpWeight_zero]
  ring

/-- **Convergence of rate-scaled Gauss–Laguerre quadrature**: for any `0 < r`, if `f : ℝ → ℝ` is
continuous on `[0, ∞)` and `x ↦ exp (r * x) * f x` is bounded on `[0, ∞)`, then
`gaussLaguerreExpQuad 0 ... (n + 1) (fun u ↦ (1 / r) * f (u / r))` converges to
`∫ x in Ioi 0, f x`. -/
theorem tendsto_gaussLaguerreExpQuad_scaled_of_continuousOn {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), |Real.exp (r * x) * f x| ≤ C) :
    Filter.Tendsto
      (fun n : ℕ ↦ gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) (n + 1)
        (fun u ↦ (1 / r) * f (u / r)))
      Filter.atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) := by
  obtain ⟨C, hC⟩ := hbound
  have hf_sc_cont : ContinuousOn (fun u : ℝ ↦ (1 / r) * f (u / r)) (Set.Ici 0) :=
    continuousOn_const.mul (hf_cont.comp (continuousOn_id.div_const r) fun u (hu : 0 ≤ u) ↦
      div_nonneg hu hr.le)
  have hf_sc_bound : ∃ C' : ℝ, ∀ u ∈ Set.Ici (0 : ℝ),
      |Real.exp u * ((1 / r) * f (u / r))| ≤ C' := by
    refine ⟨(1 / r) * C, fun u (hu : 0 ≤ u) ↦ ?_⟩
    have hmul : Real.exp u * ((1 / r) * f (u / r)) =
        (1 / r) * (Real.exp (r * (u / r)) * f (u / r)) := by
      rw [mul_div_cancel₀ u hr.ne']; ring
    rw [hmul, abs_mul, abs_of_pos (one_div_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (hC (u / r) (div_nonneg hu hr.le)) (one_div_pos.mpr hr).le
  have htend := tendsto_gaussLaguerreExpQuad_of_continuousOn hf_sc_cont hf_sc_bound
  rwa [integral_Ioi_comp_div hr f] at htend

/-- Explicit `1`-point (`n = 1`) Gauss–Laguerre witness: `μ_0 = 1`, `w_0 = 1`, and `𝒜_0 = e`. -/
theorem gaussLaguerre_witness_one :
    gaussLaguerreNode 0 1 0 = 1 ∧
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) 1 0 = 1 ∧
      gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) 1 0 = Real.exp 1 := by
  have hnode : gaussLaguerreNode 0 1 0 = 1 := by
    have h := Polynomial.genLaguerreSmallestZero_one (α := 0) (neg_lt_zero.mpr one_pos)
    simpa [gaussLaguerreNode_def, Polynomial.genLaguerreSmallestZero_def] using h
  have hweight : gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) 1 0 = 1 := by
    have hsum := sum_gaussLaguerreWeight_zero_eq_one one_pos
    simpa using hsum
  refine ⟨hnode, hweight, ?_⟩
  rw [gaussLaguerreExpWeight_zero, hnode, hweight, one_mul]

/-- **Degree-`2 * n` quadrature sharpness**: for every `n : ℕ`, the degree-`2 * n` polynomial
`p = (L_n) ^ 2` vanishes at every `n`-point Gauss–Laguerre node (so its quadrature sum is `0`),
whereas `∫ x in Ioi 0, p.eval x * exp (-x) = 1 ≠ 0`. -/
theorem integral_poly_mul_exp_neg_ne_sum_gaussLaguerreWeight_sharp (n : ℕ) :
    let p : ℝ[X] := Polynomial.genLaguerre ℝ 0 n ^ 2
    p.natDegree = 2 * n ∧
      (∑ i : Fin n, gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i *
        p.eval (gaussLaguerreNode 0 n i) = 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) = 1) := by
  intro p
  have hdeg : p.natDegree = 2 * n := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_genLaguerre, mul_comm]
  have hsum : ∑ i : Fin n,
      gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i *
        p.eval (gaussLaguerreNode 0 n i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [p]
  have hint : ∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) = 1 := by
    have hnorm := Polynomial.integral_genLaguerre_mul (α := 0) (neg_lt_zero.mpr one_pos) n n
    simp only [↓reduceIte, zero_add, Real.rpow_zero, one_mul] at hnorm
    have hgam : Real.Gamma ((n : ℝ) + 1) / (n.factorial : ℝ) = 1 := by
      rw [Real.Gamma_nat_eq_factorial]
      exact div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    rw [hgam] at hnorm
    refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans hnorm
    simp [p, sq]
  exact ⟨hdeg, hsum, hint⟩

end WeakConvergenceAndWitnesses

end Quadrature
