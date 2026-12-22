module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Duality
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Perturbation
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Product
public import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import PaperLib.Probability.LogSobolev.TwoPointLSI
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Complete-Graph Logarithmic Sobolev Inequality and Depolarizing Semigroup

We develop the logarithmic Sobolev inequality and depolarizing semigroup on the uniform
probability space of a finite complete graph $K_q$ ($q \ge 2$) and its $N$-fold products:

1. **Log-Sobolev and hypercontractive constants**: `ProbabilityTheory.completeGraphLSI`
   $\alpha_{\mathrm{LSI}}(q)$ (equal to $1$ for $q \le 2$ and $(q - 2)/((q - 1)\log(q - 1))$
   for $q \ge 3$) and `ProbabilityTheory.completeGraphHyperExp`
   $q / (4(q - 1)\alpha_{\mathrm{LSI}}(q))$, together with positivity and exact boundary values.
2. **Discrete uniform functional calculus**: `ProbabilityTheory.uniformExpect`,
   `ProbabilityTheory.uniformVar`, `ProbabilityTheory.uniformEnt`,
   `ProbabilityTheory.uniformLpNorm`, and the symmetric complete-graph Dirichlet form
   `ProbabilityTheory.completeGraphDirichlet`.
3. **Depolarizing / Potts semigroup and product operator**: single-coordinate operator
   `ProbabilityTheory.depolarizingOp`, coordinate-wise update
   `ProbabilityTheory.coordDepolarizingOp` with pairwise commutativity, and order-independent
   product operator `ProbabilityTheory.prodDepolarizingOp`.
4. **Diaconis–Saloff-Coste logarithmic Sobolev inequality**:
   `ProbabilityTheory.completeGraph_logSobolev`, proved by homogeneity normalization,
   three-coordinate circle-arc convexity reduction to two-valued configurations, and
   one-dimensional calculus on the two-valued family, together with the sharpness witness
   `ProbabilityTheory.exists_completeGraph_logSobolev_equality`.

## Main declarations

* `ProbabilityTheory.completeGraphLSI`, `ProbabilityTheory.completeGraphLSI_def`,
  `ProbabilityTheory.completeGraphLSI_of_le_two`, `ProbabilityTheory.completeGraphLSI_of_three_le`,
  `ProbabilityTheory.completeGraphLSI_pos`: the optimal logarithmic Sobolev constant on $K_q$.
* `ProbabilityTheory.completeGraphHyperExp`, `ProbabilityTheory.completeGraphHyperExp_def`,
  `ProbabilityTheory.completeGraphHyperExp_pos`, `ProbabilityTheory.completeGraphHyperExp_two`,
  `ProbabilityTheory.completeGraphHyperExp_of_three_le`: the optimal hypercontractivity exponent.
* `ProbabilityTheory.uniformExpect`, `ProbabilityTheory.uniformVar`,
  `ProbabilityTheory.uniformEnt`, `ProbabilityTheory.uniformLpNorm`,
  `ProbabilityTheory.completeGraphDirichlet`,
  `ProbabilityTheory.uniformExpect_eq_integral_uniformOfFinset`,
  `ProbabilityTheory.uniformEnt_eq_measure_entropy`: uniform expectation, variance, functional
  entropy, $L^p$ norm, complete-graph Dirichlet form, and measure/entropy bridges.
* `ProbabilityTheory.depolarizingOp`, `ProbabilityTheory.coordDepolarizingOp`,
  `ProbabilityTheory.finsetDepolarizingOp`, `ProbabilityTheory.prodDepolarizingOp`: single-site
  and product depolarizing operators.
* `ProbabilityTheory.completeGraph_logSobolev`,
  `ProbabilityTheory.completeGraph_logSobolev_uniformOfFinset`,
  `ProbabilityTheory.exists_completeGraph_logSobolev_equality`: the Diaconis–Saloff-Coste
  logarithmic Sobolev inequality on finite sets of cardinality at least $2$, its measure-entropy
  formulation, and a nontrivial equality witness.

## References

* Daniel M. Pellegrino, Anselmo Raposo Junior, *Subexponential Bohnenblust-Hille Inequalities on
  Finite Cyclic Groups*, arXiv:2608.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Real Set
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### Complete-graph logarithmic Sobolev constant and hypercontractivity exponent -/

section Constants

/-- The optimal logarithmic Sobolev constant $\alpha_{\mathrm{LSI}}(q)$ of the uniform Markov
chain on the complete graph $K_q$: equal to $1$ for $q \le 2$ and
$(q - 2) / ((q - 1)\log(q - 1))$ for $q \ge 3$. -/
noncomputable def completeGraphLSI (q : ℕ) : ℝ :=
  if q ≤ 2 then 1 else ((q : ℝ) - 2) / (((q : ℝ) - 1) * Real.log ((q : ℝ) - 1))

/-- Function-level unfolding of `ProbabilityTheory.completeGraphLSI`. -/
theorem completeGraphLSI_def :
    completeGraphLSI = fun q : ℕ ↦
      if q ≤ 2 then 1 else ((q : ℝ) - 2) / (((q : ℝ) - 1) * Real.log ((q : ℝ) - 1)) := by
  ext q
  dsimp only [completeGraphLSI]

/-- For `q ≤ 2`, `completeGraphLSI q` equals `1`. -/
@[simp, grind =]
theorem completeGraphLSI_of_le_two {q : ℕ} (hq : q ≤ 2) :
    completeGraphLSI q = 1 := by
  rw [completeGraphLSI_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hq).elim

/-- For `3 ≤ q`, `completeGraphLSI q` equals `(q - 2) / ((q - 1) * log (q - 1))`. -/
theorem completeGraphLSI_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    completeGraphLSI q = ((q : ℝ) - 2) / (((q : ℝ) - 1) * Real.log ((q : ℝ) - 1)) := by
  rw [completeGraphLSI_def]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- For every `2 ≤ q`, `completeGraphLSI q` is strictly positive. -/
theorem completeGraphLSI_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < completeGraphLSI q := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq3
  · simp
  · rw [completeGraphLSI_of_three_le hq3]
    have hq_real : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq3
    have h1 : 0 < (q : ℝ) - 2 := by linarith
    have h2 : 0 < (q : ℝ) - 1 := by linarith
    have h3 : 0 < Real.log ((q : ℝ) - 1) := Real.log_pos (by linarith)
    positivity

/-- The optimal hypercontractivity exponent $q / (4(q - 1)\alpha_{\mathrm{LSI}}(q))$ for the
complete-graph depolarizing semigroup on $q$ states. -/
noncomputable def completeGraphHyperExp (q : ℕ) : ℝ :=
  (q : ℝ) / (4 * ((q : ℝ) - 1) * completeGraphLSI q)

/-- Function-level unfolding of `ProbabilityTheory.completeGraphHyperExp`. -/
theorem completeGraphHyperExp_def :
    completeGraphHyperExp = fun q : ℕ ↦ (q : ℝ) / (4 * ((q : ℝ) - 1) * completeGraphLSI q) := by
  ext q
  dsimp only [completeGraphHyperExp]

/-- For every `2 ≤ q`, `completeGraphHyperExp q` is strictly positive. -/
theorem completeGraphHyperExp_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < completeGraphHyperExp q := by
  rw [completeGraphHyperExp_def]
  dsimp only
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have h1 : 0 < (q : ℝ) := by linarith
  have h2 : 0 < (q : ℝ) - 1 := by linarith
  have h3 : 0 < completeGraphLSI q := completeGraphLSI_pos hq
  positivity

/-- At `q = 2`, the hypercontractivity exponent equals `1 / 2`. -/
@[simp, grind =]
theorem completeGraphHyperExp_two :
    completeGraphHyperExp 2 = 1 / 2 := by
  rw [completeGraphHyperExp_def]
  dsimp only
  rw [completeGraphLSI_of_le_two le_rfl]
  norm_num

/-- For `3 ≤ q`, `completeGraphHyperExp q` simplifies to `q * log (q - 1) / (4 * (q - 2))`. -/
theorem completeGraphHyperExp_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    completeGraphHyperExp q = (q : ℝ) * Real.log ((q : ℝ) - 1) / (4 * ((q : ℝ) - 2)) := by
  rw [completeGraphHyperExp_def]
  dsimp only
  rw [completeGraphLSI_of_three_le hq]
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have h3 : Real.log ((q : ℝ) - 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [h1, h2, h3]

end Constants

/-! ### Uniform expectation, variance, entropy, Lp norm, and Dirichlet form -/

section UniformFunctionals

variable {α : Type*} [Fintype α]

/-- Uniform expectation $\mathbb{E}_\pi[f] = \frac{1}{|\alpha|}\sum_{a \in \alpha} f(a)$ on a
finite type `α`. -/
noncomputable def uniformExpect (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

/-- Function-level unfolding of `ProbabilityTheory.uniformExpect`. -/
theorem uniformExpect_def :
    uniformExpect (α := α) = fun f ↦ (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  ext f
  dsimp only [uniformExpect]

/-- Uniform expectation of a constant function on a nonempty finite type. -/
@[simp]
theorem uniformExpect_const [Nonempty α] (c : ℝ) :
    uniformExpect (fun _ : α ↦ c) = c := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformExpect_def, hcard]

/-- Uniform expectation is additive. -/
theorem uniformExpect_add (f g : α → ℝ) :
    uniformExpect (fun a ↦ f a + g a) = uniformExpect f + uniformExpect g := by
  simp [uniformExpect_def, Finset.sum_add_distrib, add_div]

/-- Uniform expectation respects subtraction. -/
theorem uniformExpect_sub (f g : α → ℝ) :
    uniformExpect (fun a ↦ f a - g a) = uniformExpect f - uniformExpect g := by
  simp [uniformExpect_def, Finset.sum_sub_distrib, sub_div]

/-- Uniform expectation commutes with scalar multiplication. -/
theorem uniformExpect_const_mul (c : ℝ) (f : α → ℝ) :
    uniformExpect (fun a ↦ c * f a) = c * uniformExpect f := by
  simp [uniformExpect_def, ← Finset.mul_sum, mul_div_assoc]

/-- Uniform expectation of a pointwise nonnegative function is nonnegative. -/
theorem uniformExpect_nonneg {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ uniformExpect f := by
  rw [uniformExpect_def]
  exact div_nonneg (Finset.sum_nonneg fun a _ ↦ hf a) (Nat.cast_nonneg _)

/-- Uniform expectation is monotone with respect to pointwise inequalities. -/
theorem uniformExpect_mono {f g : α → ℝ} (hfg : ∀ a, f a ≤ g a) :
    uniformExpect f ≤ uniformExpect g := by
  rw [uniformExpect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ hfg a) (Nat.cast_nonneg _)

/-- Identification of `ProbabilityTheory.uniformExpect` with integration against Mathlib's
finite uniform probability measure `MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem uniformExpect_eq_integral_uniformOfFinset [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) :
    uniformExpect f =
      ∫ a, f a ∂(MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
    Finset.card_univ, smul_eq_mul, inv_mul_eq_div, uniformExpect_def]

/-- Uniform variance $\mathrm{Var}_\pi(h) = \mathbb{E}_\pi[h^2] - (\mathbb{E}_\pi[h])^2$. -/
noncomputable def uniformVar (h : α → ℝ) : ℝ :=
  uniformExpect (fun a ↦ h a ^ 2) - (uniformExpect h) ^ 2

/-- Function-level unfolding of `ProbabilityTheory.uniformVar`. -/
theorem uniformVar_def :
    uniformVar (α := α) = fun h ↦ uniformExpect (fun a ↦ h a ^ 2) - (uniformExpect h) ^ 2 := by
  ext h
  dsimp only [uniformVar]

/-- Uniform variance of a constant function on a nonempty finite type is zero. -/
@[simp]
theorem uniformVar_const [Nonempty α] (c : ℝ) :
    uniformVar (fun _ : α ↦ c) = 0 := by
  simp [uniformVar_def]

/-- Uniform variance is always nonnegative. -/
theorem uniformVar_nonneg (h : α → ℝ) :
    0 ≤ uniformVar h := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · simp [uniformVar_def, uniformExpect_def]
  · have hsq : uniformExpect (fun a ↦ (h a - uniformExpect h) ^ 2) = uniformVar h := by
      have hexp : (fun a ↦ (h a - uniformExpect h) ^ 2) =
          fun a ↦ h a ^ 2 - 2 * uniformExpect h * h a + (uniformExpect h) ^ 2 := by
        ext a; ring
      rw [hexp, uniformExpect_add, uniformExpect_sub, uniformExpect_const_mul,
        uniformExpect_const, uniformVar_def]
      ring
    rw [← hsq]
    exact uniformExpect_nonneg fun _ ↦ sq_nonneg _

/-- Discrete uniform entropy
$\mathrm{Ent}_\pi(g) = \mathbb{E}_\pi[g \log g] - \mathbb{E}_\pi[g]\log(\mathbb{E}_\pi[g])$,
using Lean's convention `0 * Real.log 0 = 0`. -/
noncomputable def uniformEnt (g : α → ℝ) : ℝ :=
  uniformExpect (fun a ↦ g a * Real.log (g a)) -
    uniformExpect g * Real.log (uniformExpect g)

/-- Function-level unfolding of `ProbabilityTheory.uniformEnt`. -/
theorem uniformEnt_def :
    uniformEnt (α := α) = fun g ↦
      uniformExpect (fun a ↦ g a * Real.log (g a)) -
        uniformExpect g * Real.log (uniformExpect g) := by
  ext g
  dsimp only [uniformEnt]

/-- Discrete uniform entropy of a constant function vanishes on a nonempty finite type. -/
@[simp]
theorem uniformEnt_const [Nonempty α] (c : ℝ) :
    uniformEnt (fun _ : α ↦ c) = 0 := by
  simp [uniformEnt_def]

/-- Discrete uniform entropy is positively $1$-homogeneous. -/
theorem uniformEnt_const_mul {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) :
    uniformEnt (fun a ↦ c * g a) = c * uniformEnt g := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [uniformEnt_def, uniformExpect_def]
  · have hpoint (x : ℝ) : (c * x) * Real.log (c * x) =
        c * (x * Real.log x) + (c * Real.log c) * x := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [Real.log_mul hc_pos.ne' hx]
        ring
    rw [uniformEnt_def]
    simp_rw [hpoint]
    rw [uniformExpect_add, uniformExpect_const_mul, uniformExpect_const_mul,
      uniformExpect_const_mul, hpoint (uniformExpect g)]
    ring

/-- Identification of `ProbabilityTheory.uniformEnt` with `MeasureTheory.Measure.entropy` with
respect to `MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem uniformEnt_eq_measure_entropy [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : α → ℝ) :
    uniformEnt g =
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)).entropy g := by
  rw [MeasureTheory.Measure.entropy_def, uniformEnt_def]
  dsimp only
  rw [uniformExpect_eq_integral_uniformOfFinset, uniformExpect_eq_integral_uniformOfFinset]

/-- Uniform $L^p$ norm $\|f\|_{L^p(\pi)} = (\mathbb{E}_\pi[\|f\|^p])^{1/p}$ for `f : α → ℂ`. -/
noncomputable def uniformLpNorm (p : ℝ) (f : α → ℂ) : ℝ :=
  (uniformExpect (fun a ↦ ‖f a‖ ^ p)) ^ (1 / p)

/-- Function-level unfolding of `ProbabilityTheory.uniformLpNorm`. -/
theorem uniformLpNorm_def :
    uniformLpNorm (α := α) = fun p f ↦ (uniformExpect (fun a ↦ ‖f a‖ ^ p)) ^ (1 / p) := by
  ext p f
  dsimp only [uniformLpNorm]

/-- Uniform $L^p$ norm is always nonnegative. -/
theorem uniformLpNorm_nonneg (p : ℝ) (f : α → ℂ) :
    0 ≤ uniformLpNorm p f := by
  rw [uniformLpNorm_def]
  exact Real.rpow_nonneg (uniformExpect_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Uniform $L^p$ norm of a constant complex function for `0 < p`. -/
@[simp]
theorem uniformLpNorm_const [Nonempty α] {p : ℝ} (hp : 0 < p) (c : ℂ) :
    uniformLpNorm p (fun _ : α ↦ c) = ‖c‖ := by
  rw [uniformLpNorm_def]
  dsimp only
  rw [uniformExpect_const, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The symmetric Dirichlet form $\mathcal{E}_{K_q}(f, g) =
\frac{q}{q - 1}(\mathbb{E}_\pi[f g] - \mathbb{E}_\pi[f]\mathbb{E}_\pi[g])$ of the random walk on
the complete graph $K_q$ ($q = |\alpha|$). -/
noncomputable def completeGraphDirichlet (f g : α → ℝ) : ℝ :=
  ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
    (uniformExpect (fun a ↦ f a * g a) - uniformExpect f * uniformExpect g)

/-- Function-level unfolding of `ProbabilityTheory.completeGraphDirichlet`. -/
theorem completeGraphDirichlet_def :
    completeGraphDirichlet (α := α) = fun f g ↦
      ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
        (uniformExpect (fun a ↦ f a * g a) - uniformExpect f * uniformExpect g) := by
  ext f g
  dsimp only [completeGraphDirichlet]

/-- Diagonal evaluation of `completeGraphDirichlet` in terms of `uniformVar`. -/
theorem completeGraphDirichlet_self_eq (h : α → ℝ) :
    completeGraphDirichlet h h =
      ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) * uniformVar h := by
  rw [completeGraphDirichlet_def, uniformVar_def]
  simp_rw [sq]

/-- Pairwise difference representation of `completeGraphDirichlet` for `2 ≤ Fintype.card α`. -/
theorem completeGraphDirichlet_eq_sum_sq (hq : 2 ≤ Fintype.card α) (f g : α → ℝ) :
    completeGraphDirichlet f g =
      (1 / (2 * (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))) *
        ∑ a : α, ∑ b : α, (f a - f b) * (g a - g b) := by
  have hq_real : (2 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hq
  have hq0 : (Fintype.card α : ℝ) ≠ 0 := by linarith
  have hq1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ∑ a : α, ∑ b : α, (f a - f b) * (g a - g b) =
      2 * (Fintype.card α : ℝ) * (∑ a : α, f a * g a) -
        2 * (∑ a : α, f a) * (∑ b : α, g b) := by
    have hexp : ∀ a b : α, (f a - f b) * (g a - g b) =
        f a * g a - f a * g b - f b * g a + f b * g b := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [← Finset.mul_sum]
    ring
  rw [completeGraphDirichlet_def, uniformExpect_def, hsum]
  dsimp only
  field_simp [hq0, hq1]

end UniformFunctionals

/-! ### Depolarizing operator and product semigroup -/

section Depolarizing

/-- Single-coordinate depolarizing / Potts Markov operator with correlation parameter `ρ`:
$(T_\rho g)(a) = \rho g(a) + (1 - \rho)\frac{1}{|\alpha|}\sum_{b \in \alpha} g(b)$. -/
noncomputable def depolarizingOp {α : Type*} [Fintype α] (ρ : ℝ) (g : α → ℂ) (a : α) : ℂ :=
  (ρ : ℂ) * g a + ((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ))

/-- Function-level unfolding of `ProbabilityTheory.depolarizingOp`. -/
theorem depolarizingOp_def {α : Type*} [Fintype α] :
    depolarizingOp (α := α) = fun (ρ : ℝ) (g : α → ℂ) (a : α) ↦
      (ρ : ℂ) * g a + ((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ)) := by
  ext ρ g a
  dsimp only [depolarizingOp]

/-- Pointwise evaluation of `ProbabilityTheory.depolarizingOp`. -/
@[simp, grind =]
theorem depolarizingOp_apply {α : Type*} [Fintype α] (ρ : ℝ) (g : α → ℂ) (a : α) :
    depolarizingOp ρ g a =
      (ρ : ℂ) * g a + ((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ)) := by
  dsimp only [depolarizingOp]

/-- At `ρ = 1`, `depolarizingOp` is the identity operator. -/
theorem depolarizingOp_one {α : Type*} [Fintype α] (g : α → ℂ) (a : α) :
    depolarizingOp 1 g a = g a := by
  simp

/-- At `ρ = 0`, `depolarizingOp` projects onto the uniform mean. -/
theorem depolarizingOp_zero {α : Type*} [Fintype α] (g : α → ℂ) (a : α) :
    depolarizingOp 0 g a = (∑ b : α, g b) / (Fintype.card α : ℂ) := by
  simp

/-- `depolarizingOp` preserves constant functions on a nonempty finite type. -/
theorem depolarizingOp_const {α : Type*} [Fintype α] [Nonempty α] (ρ : ℝ) (c : ℂ) (a : α) :
    depolarizingOp ρ (fun _ : α ↦ c) a = c := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [depolarizingOp_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hcard]
  ring

/-- Semigroup multiplication property `depolarizingOp ρ₁ (depolarizingOp ρ₂ g) =
depolarizingOp (ρ₁ * ρ₂) g` on a nonempty finite type. -/
theorem depolarizingOp_comp {α : Type*} [Fintype α] [Nonempty α]
    (ρ₁ ρ₂ : ℝ) (g : α → ℂ) :
    depolarizingOp ρ₁ (depolarizingOp ρ₂ g) = depolarizingOp (ρ₁ * ρ₂) g := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ b : α, depolarizingOp ρ₂ g b = ∑ b : α, g b := by
    simp only [depolarizingOp_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hcard]
    ring
  ext a
  rw [depolarizingOp_apply, hsum, depolarizingOp_apply, depolarizingOp_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Action of `depolarizingOp` on real-valued functions embedded into `ℂ`. -/
theorem depolarizingOp_ofReal {α : Type*} [Fintype α] (ρ : ℝ) (u : α → ℝ) (a : α) :
    depolarizingOp ρ (fun b ↦ (u b : ℂ)) a =
      ((ρ * u a + (1 - ρ) * uniformExpect u : ℝ) : ℂ) := by
  simp [depolarizingOp_apply, uniformExpect_def, Complex.ofReal_sum]

/-- Pointwise norm comparison `‖depolarizingOp ρ g a‖ ≤ (depolarizingOp ρ (‖g ·‖) a).re`
for `0 ≤ ρ ≤ 1`. -/
theorem norm_depolarizingOp_le {α : Type*} [Fintype α]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (g : α → ℂ) (a : α) :
    ‖depolarizingOp ρ g a‖ ≤ (depolarizingOp ρ (fun b ↦ (‖g b‖ : ℂ)) a).re := by
  rw [depolarizingOp_ofReal, Complex.ofReal_re, depolarizingOp_apply, uniformExpect_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  calc ‖(ρ : ℂ) * g a + ((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ))‖
      ≤ ‖(ρ : ℂ) * g a‖ +
          ‖((1 - ρ : ℝ) : ℂ) * ((∑ b : α, g b) / (Fintype.card α : ℂ))‖ := norm_add_le _ _
    _ = ρ * ‖g a‖ + (1 - ρ) * (‖∑ b : α, g b‖ / (Fintype.card α : ℝ)) := by
          simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
            Real.norm_of_nonneg hρ0, Real.norm_of_nonneg h1ρ]
    _ ≤ ρ * ‖g a‖ + (1 - ρ) * ((∑ b : α, ‖g b‖) / (Fintype.card α : ℝ)) := by
          gcongr
          exact norm_sum_le _ _

/-- $L^2$ contraction of `depolarizingOp ρ` for `0 ≤ ρ ≤ 1`. -/
theorem uniformLpNorm_two_depolarizingOp_le {α : Type*} [Fintype α] [Nonempty α]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (g : α → ℂ) :
    uniformLpNorm 2 (depolarizingOp ρ g) ≤ uniformLpNorm 2 g := by
  rw [uniformLpNorm_def]
  refine Real.rpow_le_rpow (uniformExpect_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ?_ (by norm_num)
  set u : α → ℝ := fun a ↦ ‖g a‖
  set m : ℝ := uniformExpect u
  have hpt (a : α) : ‖depolarizingOp ρ g a‖ ^ (2 : ℝ) ≤ (ρ * u a + (1 - ρ) * m) ^ 2 := by
    have h1 := norm_depolarizingOp_le hρ0 hρ1 g a
    rw [depolarizingOp_ofReal, Complex.ofReal_re] at h1
    rw [Real.rpow_two]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_trans (norm_nonneg _) h1)]
      exact h1)
  have hquad : uniformExpect (fun a ↦ (ρ * u a + (1 - ρ) * m) ^ 2) =
      ρ ^ 2 * uniformVar u + m ^ 2 := by
    have hexp : (fun a ↦ (ρ * u a + (1 - ρ) * m) ^ 2) =
        fun a ↦ ρ ^ 2 * u a ^ 2 + 2 * ρ * (1 - ρ) * m * u a + (1 - ρ) ^ 2 * m ^ 2 := by
      ext a; ring
    rw [hexp, uniformExpect_add, uniformExpect_add, uniformExpect_const_mul,
      uniformExpect_const_mul, uniformExpect_const, uniformVar_def]
    change ρ ^ 2 * uniformExpect (fun a ↦ u a ^ 2) + 2 * ρ * (1 - ρ) * m * m +
      (1 - ρ) ^ 2 * m ^ 2 = ρ ^ 2 * (uniformExpect (fun a ↦ u a ^ 2) - m ^ 2) + m ^ 2
    ring
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hvar : 0 ≤ uniformVar u := uniformVar_nonneg u
  calc uniformExpect (fun a ↦ ‖depolarizingOp ρ g a‖ ^ (2 : ℝ))
      ≤ uniformExpect (fun a ↦ (ρ * u a + (1 - ρ) * m) ^ 2) := uniformExpect_mono hpt
    _ = ρ ^ 2 * uniformVar u + m ^ 2 := hquad
    _ ≤ 1 * uniformVar u + m ^ 2 := by nlinarith
    _ = uniformExpect (fun a ↦ u a ^ 2) := by rw [uniformVar_def]; ring
    _ = uniformExpect (fun a ↦ ‖g a‖ ^ (2 : ℝ)) := by simp_rw [u, Real.rpow_two]

/-- Single-coordinate depolarizing operator acting on coordinate `i : ι` of `f : (ι → α) → ℂ`. -/
noncomputable def coordDepolarizingOp {ι α : Type*} [DecidableEq ι] [Fintype α]
    (i : ι) (ρ : ℝ) (f : (ι → α) → ℂ) (x : ι → α) : ℂ :=
  depolarizingOp ρ (fun b ↦ f (Function.update x i b)) (x i)

/-- Function-level unfolding of `ProbabilityTheory.coordDepolarizingOp`. -/
theorem coordDepolarizingOp_def {ι α : Type*} [DecidableEq ι] [Fintype α] :
    coordDepolarizingOp (ι := ι) (α := α) = fun i ρ f x ↦
      depolarizingOp ρ (fun b ↦ f (Function.update x i b)) (x i) := by
  ext i ρ f x
  dsimp only [coordDepolarizingOp]

/-- Pointwise evaluation of `ProbabilityTheory.coordDepolarizingOp`. -/
@[simp, grind =]
theorem coordDepolarizingOp_apply {ι α : Type*} [DecidableEq ι] [Fintype α]
    (i : ι) (ρ : ℝ) (f : (ι → α) → ℂ) (x : ι → α) :
    coordDepolarizingOp i ρ f x =
      (ρ : ℂ) * f x +
        ((1 - ρ : ℝ) : ℂ) * ((∑ b : α, f (Function.update x i b)) / (Fintype.card α : ℂ)) := by
  simp [coordDepolarizingOp_def, depolarizingOp_apply]

/-- Single-coordinate depolarizing operators commute for all pairs of coordinates `i, j : ι`. -/
theorem coordDepolarizingOp_comm {ι α : Type*} [DecidableEq ι] [Fintype α]
    (i j : ι) (ρ₁ ρ₂ : ℝ) (f : (ι → α) → ℂ) :
    coordDepolarizingOp i ρ₁ (coordDepolarizingOp j ρ₂ f) =
      coordDepolarizingOp j ρ₂ (coordDepolarizingOp i ρ₁ f) := by
  rcases eq_or_ne i j with rfl | hij
  · ext x
    simp only [coordDepolarizingOp_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Function.update_idem]
    ring
  · ext x
    have hupd (a b : α) :
        Function.update (Function.update x i a) j b =
          Function.update (Function.update x j b) i a :=
      Function.update_comm hij a b x
    simp only [coordDepolarizingOp_apply, div_eq_mul_inv, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hupd]
    rw [Finset.sum_comm (f := fun a b ↦ f (Function.update (Function.update x j b) i a))]
    ring

private noncomputable def listDepolarizingOp {ι α : Type*} [DecidableEq ι] [Fintype α] :
    List ι → ℝ → ((ι → α) → ℂ) → (ι → α) → ℂ
  | [], _, f => f
  | i :: l, ρ, f => coordDepolarizingOp i ρ (listDepolarizingOp l ρ f)

private theorem listDepolarizingOp_perm {ι α : Type*} [DecidableEq ι] [Fintype α]
    {l₁ l₂ : List ι} (h : l₁.Perm l₂) (ρ : ℝ) (f : (ι → α) → ℂ) :
    listDepolarizingOp l₁ ρ f = listDepolarizingOp l₂ ρ f := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (coordDepolarizingOp i ρ) ih
  | swap i j l => exact coordDepolarizingOp_comm j i ρ ρ (listDepolarizingOp l ρ f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Order-independent composition of single-coordinate depolarizing operators over a finite subset
of coordinates `s : Finset ι`. -/
noncomputable def finsetDepolarizingOp {ι α : Type*} [DecidableEq ι] [Fintype α]
    (s : Finset ι) (ρ : ℝ) (f : (ι → α) → ℂ) : (ι → α) → ℂ :=
  Quotient.liftOn s.val (fun l ↦ listDepolarizingOp l ρ f) fun _ _ h ↦
    listDepolarizingOp_perm h ρ f

/-- Applying `finsetDepolarizingOp` over the empty coordinate set is the identity. -/
@[simp, grind =]
theorem finsetDepolarizingOp_empty {ι α : Type*} [DecidableEq ι] [Fintype α]
    (ρ : ℝ) (f : (ι → α) → ℂ) :
    finsetDepolarizingOp ∅ ρ f = f := by
  dsimp only [finsetDepolarizingOp]
  rfl

/-- Inserting a fresh coordinate `i ∉ s` applies `coordDepolarizingOp i ρ` outside
`finsetDepolarizingOp s ρ`. -/
@[simp]
theorem finsetDepolarizingOp_insert {ι α : Type*} [DecidableEq ι] [Fintype α]
    {s : Finset ι} {i : ι} (hi : i ∉ s) (ρ : ℝ) (f : (ι → α) → ℂ) :
    finsetDepolarizingOp (insert i s) ρ f =
      coordDepolarizingOp i ρ (finsetDepolarizingOp s ρ f) := by
  dsimp only [finsetDepolarizingOp]
  rw [Finset.insert_val_of_notMem hi]
  refine Quotient.inductionOn s.val fun l ↦ ?_
  rfl

/-- The $N$-coordinate product depolarizing / Potts operator on `(ι → α) → ℂ`, defined by
applying single-coordinate depolarizing operators across all coordinates `i : ι`. -/
noncomputable def prodDepolarizingOp {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (ρ : ℝ) (f : (ι → α) → ℂ) (x : ι → α) : ℂ :=
  finsetDepolarizingOp Finset.univ ρ f x

/-- Function-level unfolding of `ProbabilityTheory.prodDepolarizingOp`. -/
theorem prodDepolarizingOp_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] :
    prodDepolarizingOp (ι := ι) (α := α) = fun ρ f x ↦
      finsetDepolarizingOp Finset.univ ρ f x := by
  ext ρ f x
  dsimp only [prodDepolarizingOp]

/-- Representation of `prodDepolarizingOp` as `finsetDepolarizingOp Finset.univ`. -/
theorem prodDepolarizingOp_eq_finsetDepolarizingOp
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (ρ : ℝ) (f : (ι → α) → ℂ) :
    prodDepolarizingOp ρ f = finsetDepolarizingOp Finset.univ ρ f := by
  ext x
  dsimp only [prodDepolarizingOp]

/-- `prodDepolarizingOp` preserves constant functions when `α` is nonempty. -/
@[simp]
theorem prodDepolarizingOp_const {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (ρ : ℝ) (c : ℂ) (x : ι → α) :
    prodDepolarizingOp ρ (fun _ : ι → α ↦ c) x = c := by
  have hfin (s : Finset ι) (y : ι → α) :
      finsetDepolarizingOp s ρ (fun _ : ι → α ↦ c) y = c := by
    induction s using Finset.induction_on generalizing y with
    | empty => simp
    | @insert i s hi ih =>
      rw [finsetDepolarizingOp_insert hi, coordDepolarizingOp_def]
      simp_rw [ih]
      exact depolarizingOp_const ρ c (y i)
  rw [prodDepolarizingOp_def]
  exact hfin Finset.univ x

end Depolarizing

/-! ### Diaconis–Saloff-Coste logarithmic Sobolev inequality on complete graphs -/

section LogSobolev

private lemma completeGraphDirichlet_const_mul {α : Type*} [Fintype α] (c : ℝ) (h : α → ℝ) :
    completeGraphDirichlet (fun a ↦ c * h a) (fun a ↦ c * h a) =
      c ^ 2 * completeGraphDirichlet h h := by
  dsimp only [completeGraphDirichlet]
  have h1 : uniformExpect (fun a ↦ (c * h a) * (c * h a)) =
      c ^ 2 * uniformExpect (fun a ↦ h a * h a) := by
    have : (fun a ↦ (c * h a) * (c * h a)) = fun a ↦ c ^ 2 * (h a * h a) := by ext a; ring
    rw [this, uniformExpect_const_mul]
  rw [h1, uniformExpect_const_mul]
  ring

/-- **Diaconis–Saloff-Coste logarithmic Sobolev inequality on complete graphs**:
for every finite type `α` with `|α| ≥ 2` and every `h : α → ℝ`,
$\mathrm{Ent}_\pi(h^2) \le
\frac{1}{\alpha_{\mathrm{LSI}}(|\alpha|)}\,\mathcal{E}_{K_{|\alpha|}}(h, h)$. -/
theorem completeGraph_logSobolev {α : Type*} [Fintype α] (hq : 2 ≤ Fintype.card α)
    (h : α → ℝ) :
    uniformEnt (fun a ↦ h a ^ 2) ≤
      (1 / completeGraphLSI (Fintype.card α)) * completeGraphDirichlet h h := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let q : ℕ := Fintype.card α
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
    linarith
  have hlsi_pos : 0 < completeGraphLSI q := completeGraphLSI_pos hq
  suffices hnonneg : ∀ (y : α → ℝ), (∀ a, 0 ≤ y a) →
      uniformEnt (fun a ↦ y a ^ 2) ≤ (1 / completeGraphLSI q) * completeGraphDirichlet y y by
    have h1 := hnonneg (fun a ↦ |h a|) (fun _ ↦ abs_nonneg _)
    have hsq : (fun a ↦ |h a| ^ 2) = fun a ↦ h a ^ 2 := by ext a; exact sq_abs _
    have hDir : completeGraphDirichlet (fun a ↦ |h a|) (fun a ↦ |h a|) ≤
        completeGraphDirichlet h h := by
      rw [completeGraphDirichlet_eq_sum_sq hq, completeGraphDirichlet_eq_sum_sq hq]
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_)
        (div_nonneg zero_le_one (by positivity))
      have habs : |(|h a| - |h b|)| ≤ |h a - h b| :=
        abs_le.mpr ⟨by linarith [abs_sub_abs_le_abs_sub (h b) (h a), abs_sub_comm (h b) (h a)],
          abs_sub_abs_le_abs_sub (h a) (h b)⟩
      simpa only [sq] using sq_le_sq.mpr habs
    rw [hsq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hDir (div_nonneg zero_le_one hlsi_pos.le))
  intro y hy
  let K : Set (α → ℝ) := { z | (∀ a, 0 ≤ z a) ∧ ∑ a : α, z a ^ 2 = (q : ℝ) }
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { z : α → ℝ | ∀ a, 0 ≤ z a } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : α → ℝ)]
    refine ⟨Real.sqrt q, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg q)]
    intro a
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (hz.1 a)]
    have hle : z a ^ 2 ≤ ∑ b : α, z b ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    rw [hz.2] at hle
    exact Real.le_sqrt_of_sq_le hle
  let Φ : (α → ℝ) → ℝ := fun z ↦
    uniformEnt (fun a ↦ z a ^ 2) - (1 / completeGraphLSI q) * completeGraphDirichlet z z
  have hΦ_cont : Continuous Φ := by
    have hE : Continuous (fun z : α → ℝ ↦ uniformEnt (fun a ↦ z a ^ 2)) := by
      dsimp only [uniformEnt, uniformExpect]
      fun_prop
    have hD : Continuous (fun z : α → ℝ ↦ completeGraphDirichlet z z) := by
      dsimp only [completeGraphDirichlet, uniformExpect]
      fun_prop
    exact hE.sub (continuous_const.mul hD)
  obtain ⟨z, hz_mem, hz_max⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMaxOn
      ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp [q]⟩⟩ hΦ_cont.continuousOn
  have hΦ_le_zero : Φ z ≤ 0 := by
    have hsum_sq : ∑ a : α, z a ^ 2 = (q : ℝ) := hz_mem.2
    have hexp_sq : uniformExpect (fun a ↦ z a ^ 2) = 1 := by
      dsimp only [uniformExpect]
      rw [hsum_sq]
      exact div_self hq_pos.ne'
    rcases Nat.eq_or_lt_of_le hq with hcard2 | hq3
    · let e2 : α ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2.symm
      let a₀ : α := e2.symm 0
      let a₁ : α := e2.symm 1
      have ha01 : a₀ ≠ a₁ := fun h ↦ by have := congrArg e2 h; simp [a₀, a₁] at this
      have huniv2 : (Finset.univ : Finset α) = insert a₀ (insert a₁ (∅ : Finset α)) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.notMem_empty, or_false, true_iff]
        have hlt := (e2 x).isLt
        rcases Nat.eq_zero_or_pos (e2 x).val with h0 | hpos
        · left; exact e2.injective (Fin.ext (by simp [a₀, h0]))
        · right; exact e2.injective (Fin.ext (by simp [a₁]; omega))
      have hsum2 (g : α → ℝ) : ∑ a : α, g a = g a₀ + g a₁ := by
        rw [huniv2, Finset.sum_insert (by simp [ha01]), Finset.sum_insert (by simp),
          Finset.sum_empty, add_zero]
      have hcard_two : (Fintype.card α : ℝ) = 2 := by exact_mod_cast hcard2.symm
      have h01 : z a₀ ^ 2 + z a₁ ^ 2 = 2 := by
        rw [← hsum2 (fun a ↦ z a ^ 2), hsum_sq]
        exact hcard_two
      have hEnt : uniformEnt (fun a ↦ z a ^ 2) =
          (z a₀ ^ 2 * Real.log (z a₀ ^ 2) + z a₁ ^ 2 * Real.log (z a₁ ^ 2)) / 2 := by
        dsimp only [uniformEnt]
        rw [hexp_sq, Real.log_one, mul_zero, sub_zero]
        dsimp only [uniformExpect]
        rw [hsum2, hcard_two]
      have hDir : (1 / completeGraphLSI q) * completeGraphDirichlet z z =
          (z a₀ - z a₁) ^ 2 / 2 := by
        rw [show q = 2 from hcard2.symm, completeGraphLSI_of_le_two le_rfl,
          completeGraphDirichlet_self_eq]
        dsimp only [uniformVar]
        rw [hexp_sq]
        dsimp only [uniformExpect]
        rw [hsum2, hcard_two]
        nlinarith
      dsimp only [Φ]
      rw [hEnt, hDir]
      linarith [twoPoint_logSobolev (hz_mem.1 a₀) (hz_mem.1 a₁) h01]
    · obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
      have hrest_eq : ∀ j k : α, j ≠ i₀ → k ≠ i₀ → z j = z k := by
        suffices hlt : ∀ j k : α, j ≠ i₀ → k ≠ i₀ → ¬ (z k < z j) from fun j k hj hk ↦
          le_antisymm (not_lt.mp (hlt j k hj hk)) (not_lt.mp (hlt k j hk hj))
        intro j k hj hk hkj
        have hjk_ne : j ≠ k := by rintro rfl; exact lt_irrefl _ hkj
        obtain ⟨a', b', hb', hba', hsum3, hsq3, hlog3⟩ :=
          three_coord_entropy_improve (hz_mem.1 k) hkj (hi₀_max j (Finset.mem_univ j))
        let z' : α → ℝ := fun a ↦ if a = i₀ then a' else if a = j ∨ a = k then b' else z a
        have hz'_nonneg : ∀ a, 0 ≤ z' a := fun a ↦ by
          dsimp [z']
          split_ifs <;> linarith [hz_mem.1 a]
        have h3_eq (f : ℝ → ℝ) :
            ∑ a : α, f (z' a) - ∑ a : α, f (z a) =
              (f a' + 2 * f b') - (f (z i₀) + f (z j) + f (z k)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
              ⟨hjk_ne.symm, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩)]
          have hrest0 :
              ∑ x ∈ ((Finset.univ.erase i₀).erase j).erase k, (f (z' x) - f (z x)) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx1 := Finset.mem_erase.mp hx
              have hx2 := Finset.mem_erase.mp hx1.2
              have hx3 := Finset.mem_erase.mp hx2.2
              simp [z', hx3.1, hx2.1, hx1.1]
          rw [hrest0]
          simp [z', hj, hk]
          ring
        have hz'_sum : ∑ a : α, z' a = ∑ a : α, z a := by
          have := h3_eq fun x ↦ x
          linarith
        have hz'_sq : ∑ a : α, z' a ^ 2 = (q : ℝ) := by
          have := h3_eq (fun t ↦ t ^ 2)
          linarith
        have hz'_ent_gt : ∑ a : α, z a ^ 2 * Real.log (z a ^ 2) <
            ∑ a : α, z' a ^ 2 * Real.log (z' a ^ 2) := by
          have := h3_eq (fun t ↦ t ^ 2 * Real.log (t ^ 2))
          linarith
        have hΦ_lt : Φ z < Φ z' := by
          have hD_eq : completeGraphDirichlet z' z' = completeGraphDirichlet z z := by
            dsimp only [completeGraphDirichlet, uniformExpect]
            have hsq' : ∑ a : α, z' a * z' a = ∑ a : α, z a * z a := by
              simp_rw [← sq]
              linarith
            rw [hsq', hz'_sum]
          have hE_lt : uniformEnt (fun a ↦ z a ^ 2) < uniformEnt (fun a ↦ z' a ^ 2) := by
            dsimp only [uniformEnt, uniformExpect]
            rw [hz'_sq, hsum_sq]
            exact sub_lt_sub_right (div_lt_div_of_pos_right hz'_ent_gt hq_pos) _
          dsimp only [Φ]
          rw [hD_eq]
          linarith
        exact not_lt_of_ge (hz_max ⟨hz'_nonneg, hz'_sq⟩) hΦ_lt
      have ha_pos : 0 < z i₀ := by
        by_contra ha0
        have hzero : ∀ a, z a = 0 := fun a ↦ le_antisymm
          ((hi₀_max a (Finset.mem_univ a)).trans (not_lt.mp ha0)) (hz_mem.1 a)
        have : ∑ a : α, z a ^ 2 = 0 := Finset.sum_eq_zero fun a _ ↦ by simp [hzero a]
        linarith
      obtain ⟨j₁, hj₁_ne⟩ : ∃ j : α, j ≠ i₀ := by
        by_contra hnone
        push Not at hnone
        have : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by rw [hnone a, hnone b]
        omega
      set s : ℝ := z j₁ / z i₀
      have hs0 : 0 ≤ s := div_nonneg (hz_mem.1 j₁) ha_pos.le
      let w : α → ℝ := fun a ↦ z a / z i₀
      have hw_i0 : w i₀ = 1 := div_self ha_pos.ne'
      have hw_other : ∀ a, a ≠ i₀ → w a = s := fun a ha ↦ by
        dsimp [w, s]
        rw [hrest_eq a j₁ ha hj₁_ne]
      have hcard_erase : (Finset.univ.erase i₀ : Finset α).card = q - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ i₀)
      set r : ℝ := (q : ℝ) - 1
      have hr1 : 1 < r := by
        have : (3 : ℝ) ≤ q := Nat.cast_le.mpr hq3
        dsimp [r]
        linarith
      have hr_cast : ((q - 1 : ℕ) : ℝ) = r := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hw_eval (g : ℝ → ℝ) : ∑ a : α, g (w a) = g 1 + r * g s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hw_i0,
          Finset.sum_congr rfl fun a ha ↦ by rw [hw_other a (Finset.mem_erase.mp ha).1],
          Finset.sum_const, hcard_erase, nsmul_eq_mul, hr_cast]
      have hw_sum : ∑ a : α, w a = 1 + r * s := hw_eval id
      have hw_sq : ∑ a : α, w a ^ 2 = 1 + r * s ^ 2 := by
        rw [hw_eval (fun x ↦ x ^ 2), one_pow]
      have hw_ent_sum : ∑ a : α, w a ^ 2 * Real.log (w a ^ 2) =
          r * (s ^ 2 * Real.log (s ^ 2)) := by
        rw [hw_eval (fun x ↦ x ^ 2 * Real.log (x ^ 2))]
        simp
      have hΦ_scale : Φ z = z i₀ ^ 2 * Φ w := by
        dsimp only [Φ]
        rw [show (fun a ↦ z a ^ 2) = fun a ↦ z i₀ ^ 2 * w a ^ 2 by
              ext a; dsimp [w]; field_simp [ha_pos.ne'], uniformEnt_const_mul (sq_nonneg _),
          show completeGraphDirichlet z z = z i₀ ^ 2 * completeGraphDirichlet w w by
            conv_lhs =>
              rw [show z = fun a ↦ z i₀ * w a by ext a; dsimp [w]; field_simp [ha_pos.ne']]
            exact completeGraphDirichlet_const_mul _ _]
        ring
      have hΦw_le : Φ w ≤ 0 := by
        have h2v := twoValued_logSobolev hr1 hs0
        have hr_add : r + 1 = (q : ℝ) := by dsimp [r]; ring
        have hr_sub : r - 1 = (q : ℝ) - 2 := by dsimp [r]; ring
        have hEnt_w : uniformEnt (fun a ↦ w a ^ 2) =
            (r / (r + 1)) * (s ^ 2 * Real.log (s ^ 2)) -
              ((1 + r * s ^ 2) / (r + 1)) * Real.log ((1 + r * s ^ 2) / (r + 1)) := by
          dsimp only [uniformEnt, uniformExpect]
          rw [hw_ent_sum, hw_sq, show (Fintype.card α : ℝ) = r + 1 from hr_add.symm]
          ring
        have hDir_w : (1 / completeGraphLSI q) * completeGraphDirichlet w w =
            (r * Real.log r / ((r - 1) * (r + 1))) * (1 - s) ^ 2 := by
          rw [completeGraphLSI_of_three_le hq3, completeGraphDirichlet_self_eq]
          dsimp only [uniformVar, uniformExpect]
          rw [hw_sq, hw_sum, hr_sub.symm, show (Fintype.card α : ℝ) - 1 = r from rfl, hr_add.symm]
          field_simp [(show r ≠ 0 by linarith), (show r - 1 ≠ 0 by linarith),
            (show r + 1 ≠ 0 by linarith), (Real.log_pos hr1).ne']
          ring
        dsimp only [Φ]
        rw [hEnt_w, hDir_w]
        linarith
      rw [hΦ_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hΦw_le
  set S : ℝ := ∑ a : α, y a ^ 2
  rcases (Finset.sum_nonneg fun a _ ↦ sq_nonneg (y a)).eq_or_lt with hS0 | hS_pos
  · have hy0 : ∀ a, y a = 0 := fun a ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hS0.symm a (Finset.mem_univ a))
    rw [show (fun a ↦ y a ^ 2) = fun _ : α ↦ (0 : ℝ) by ext a; simp [hy0 a], uniformEnt_const,
      show y = fun _ : α ↦ (0 : ℝ) from funext hy0, completeGraphDirichlet_self_eq,
      uniformVar_const, mul_zero, mul_zero]
  · set c : ℝ := Real.sqrt ((q : ℝ) / S)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hq_pos hS_pos)
    have hc_sq : c ^ 2 = (q : ℝ) / S := Real.sq_sqrt (div_nonneg hq_pos.le hS_pos.le)
    let z : α → ℝ := fun a ↦ c * y a
    have hz_mem : z ∈ K := ⟨fun a ↦ mul_nonneg hc_pos.le (hy a), by
      have hsum_z : ∑ a : α, (c * y a) ^ 2 = c ^ 2 * S := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        rfl
      rw [hsum_z, hc_sq, div_mul_cancel₀ _ hS_pos.ne']⟩
    have hΦz : Φ z ≤ 0 := (hz_max hz_mem).trans hΦ_le_zero
    have hy_eq : y = fun a ↦ c⁻¹ * z a := by
      ext a
      dsimp [z]
      rw [inv_mul_cancel_left₀ hc_pos.ne']
    dsimp only [Φ] at hΦz
    rw [show (fun a ↦ y a ^ 2) = fun a ↦ c⁻¹ ^ 2 * z a ^ 2 by ext a; rw [hy_eq]; ring,
      uniformEnt_const_mul (sq_nonneg _),
      show completeGraphDirichlet y y = c⁻¹ ^ 2 * completeGraphDirichlet z z by
        conv_lhs => rw [hy_eq]; exact completeGraphDirichlet_const_mul _ _]
    linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp hΦz) (sq_nonneg c⁻¹)]

/-- **Measure-theoretic Diaconis–Saloff-Coste logarithmic Sobolev inequality**: formulation of
`ProbabilityTheory.completeGraph_logSobolev` using `MeasureTheory.Measure.entropy` and
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem completeGraph_logSobolev_uniformOfFinset {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hq : 2 ≤ Fintype.card α) (h : α → ℝ) :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)).entropy (fun a ↦ h a ^ 2) ≤
      (1 / completeGraphLSI (Fintype.card α)) * completeGraphDirichlet h h := by
  rw [← uniformEnt_eq_measure_entropy]
  exact completeGraph_logSobolev hq h

/-- **Sharpness witness for the complete-graph logarithmic Sobolev inequality**: on `Fin 3`,
`h = ![2, 1, 1]` is nonconstant, has strictly positive entropy and Dirichlet form, and achieves
exact equality in `completeGraph_logSobolev`. -/
theorem exists_completeGraph_logSobolev_equality :
    ∃ h : Fin 3 → ℝ, (∃ a b : Fin 3, h a ≠ h b) ∧
      0 < uniformEnt (fun a ↦ h a ^ 2) ∧
      0 < completeGraphDirichlet h h ∧
      uniformEnt (fun a ↦ h a ^ 2) =
        (1 / completeGraphLSI (Fintype.card (Fin 3))) * completeGraphDirichlet h h := by
  let h : Fin 3 → ℝ := ![2, 1, 1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_h : uniformExpect h = 4 / 3 := by
    dsimp only [uniformExpect]
    rw [Fintype.card_fin, Fin.sum_univ_three]
    norm_num [h]
  have hexp_h2 : uniformExpect (fun a ↦ h a ^ 2) = 2 := by
    dsimp only [uniformExpect]
    rw [Fintype.card_fin, Fin.sum_univ_three]
    norm_num [h]
  have hdir : completeGraphDirichlet h h = 1 / 3 := by
    rw [completeGraphDirichlet_self_eq]
    dsimp only [uniformVar]
    rw [hexp_h, hexp_h2, Fintype.card_fin]
    norm_num
  have hent : uniformEnt (fun a ↦ h a ^ 2) = 2 * Real.log 2 / 3 := by
    dsimp only [uniformEnt]
    rw [hexp_h2]
    dsimp only [uniformExpect]
    rw [Fintype.card_fin, Fin.sum_univ_three]
    dsimp [h]
    norm_num
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlsi : completeGraphLSI (Fintype.card (Fin 3)) = 1 / (2 * Real.log 2) := by
    rw [Fintype.card_fin, completeGraphLSI_of_three_le (le_refl 3)]
    norm_num
  refine ⟨h, ⟨0, 1, by norm_num [h]⟩, ?_, ?_, ?_⟩
  · rw [hent]; positivity
  · rw [hdir]; norm_num
  · rw [hent, hdir, hlsi, one_div_one_div]
    ring

end LogSobolev

end ProbabilityTheory
