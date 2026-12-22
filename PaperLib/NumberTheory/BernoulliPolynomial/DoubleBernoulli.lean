module

public import Mathlib.NumberTheory.Bernoulli
public import PaperLib.NumberTheory.Bernoulli.Norlund
public import PaperLib.NumberTheory.BernoulliPolynomial.BernoulliBarnes
public import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor

/-!
# Generalized Two-Period Bernoulli Polynomials and the Barnes Generating Kernel

This module develops the algebraic and real-analytic theory of the generalized two-period (double)
Bernoulli polynomials $B_n^{(2)}(\gamma \mid \alpha, \beta)$ and their smooth exponential
generating kernel $\Phi(t; \gamma \mid \alpha, \beta)$ on $\mathbb{R}$, under standard Lean axioms,
providing the analytic foundations for the meromorphic continuation of the two-dimensional Barnes
zeta function:
* `Real.doubleBernoulli` realizes the generalized two-period Bernoulli polynomials
  $B_n^{(2)}(\gamma \mid \alpha, \beta)$ for all $n \in \mathbb{N}$ and
  $\gamma, \alpha, \beta \in \mathbb{R}$ as the two-parameter specialization
  `(PaperLib.Polynomial.weightedNorlundBernoulli n ![α, β]).eval γ` (and hence the $\alpha\beta$
  multiple of `Polynomial.bernoulliBarnes` when $\alpha, \beta \ne 0$), with
  `Real.doubleBernoulli_def` recovering the double binomial convolution against classical Bernoulli
  numbers $B_j$ (with $B_1 = -1 / 2$);
* `Real.barnesGeneratingKernel` defines the smooth generating kernel
  $\Phi(t; \gamma \mid \alpha, \beta)$ globally on $\mathbb{R}$ via `dslope Real.exp 0` for
  $\alpha > 0$ and $\beta > 0$ (guarded to `0` otherwise), taking the removable-singularity value
  $1 / (\alpha\beta)$ at $t = 0$ and
  $t^2 e^{-\gamma t} / ((1 - e^{-\alpha t})(1 - e^{-\beta t}))$ for $t \ne 0$;
* smooth regularity (`ContDiff ℝ m`), strict positivity, period symmetry, positive scaling, the
  complement reflection identity
  $\Phi(t; \alpha + \beta - \gamma \mid \alpha, \beta) = \Phi(-t; \gamma \mid \alpha, \beta)$, the
  exact $n$-th Taylor derivative $\Phi^{(n)}(0; \gamma \mid \alpha, \beta) =
  \frac{(-1)^n}{\alpha\beta} B_n^{(2)}(\gamma \mid \alpha, \beta)$, compact-interval Taylor
  remainder bounds on $[0, 1]$, and large-argument exponential bounds on $[1, \infty)$;
* global polynomial identities for $B_n^{(2)}(\gamma \mid \alpha, \beta)$ on $\mathbb{R}^3$
  (period symmetry, scaling homogeneity, Appell derivative in $\gamma$, complement reflection
  symmetry via `PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_sub`, odd-index complement
  cancellation, and midpoint vanishing), explicit closed forms for $n = 0, 1, 2, 3$, and an
  even-index non-cancellation sharpness witness.

## Main declarations

* `Real.doubleBernoulli`, `Real.doubleBernoulli_eq_eval_weightedNorlundBernoulli`,
  `Real.doubleBernoulli_eq_mul_eval_bernoulliBarnes`, `Real.doubleBernoulli_def`: generalized
  two-period Bernoulli polynomials $B_n^{(2)}(\gamma \mid \alpha, \beta)$ and canonical bridges to
  `PaperLib.Polynomial.weightedNorlundBernoulli` and `Polynomial.bernoulliBarnes`.
* `Real.barnesGeneratingKernel`, `Real.barnesGeneratingKernel_def`,
  `Real.barnesGeneratingKernel_of_pos`, `Real.barnesGeneratingKernel_of_not_pos`,
  `Real.barnesGeneratingKernel_zero`, `Real.barnesGeneratingKernel_of_ne_zero`,
  `Real.barnesGeneratingKernel_pos`, `Real.barnesGeneratingKernel_ne_zero`,
  `Real.barnesGeneratingKernel_swap`, `Real.barnesGeneratingKernel_smul`,
  `Real.contDiff_barnesGeneratingKernel`, `Real.continuous_barnesGeneratingKernel`: smooth
  two-period exponential generating kernel, domain guards, positivity, symmetries, and regularity.
* `Real.barnesGeneratingKernel_complement`, `Real.iteratedDeriv_inv_dslope_exp_zero`,
  `Real.iteratedDeriv_barnesGeneratingKernel_zero`,
  `Real.exists_abs_barnesGeneratingKernel_sub_sum_le`,
  `Real.barnesGeneratingKernel_le_of_one_le`: complement reflection identity, exact Taylor
  derivatives at $0$, compact-interval Taylor remainder bound on $[0, 1]$, and exponential growth
  bound for $t \ge 1$.
* `Real.doubleBernoulli_swap`, `Real.doubleBernoulli_smul`, `Real.hasDerivAt_doubleBernoulli`,
  `Real.deriv_doubleBernoulli`, `Real.doubleBernoulli_complement`,
  `Real.doubleBernoulli_odd_complement`, `Real.doubleBernoulli_odd_add_complement`,
  `Real.doubleBernoulli_odd_midpoint`: period symmetry, scaling homogeneity, Appell derivative,
  global complement symmetry, odd-index cancellation, and midpoint vanishing.
* `Real.doubleBernoulli_zero`, `Real.doubleBernoulli_one`, `Real.doubleBernoulli_two`,
  `Real.doubleBernoulli_three`, `Real.doubleBernoulli_two_add_complement_ne_zero`: explicit
  low-degree closed forms ($n = 0, 1, 2, 3$) and even-index sharpness witness.

## References

* J. S. Dowker, *Casimir energy for elliptic fixed points*, arXiv:2311.12708 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Nat Topology

namespace Real

/-! ### Generalized two-period Bernoulli polynomials -/

/-- The generalized two-period (double) Bernoulli polynomial $B_n^{(2)}(\gamma \mid \alpha, \beta)$
of degree $n \in \mathbb{N}$ for real shift $\gamma$ and periods $\alpha, \beta \in \mathbb{R}$,
realized as the two-parameter specialization of `PaperLib.Polynomial.weightedNorlundBernoulli`. -/
noncomputable def doubleBernoulli (n : ℕ) (γ α β : ℝ) : ℝ :=
  (PaperLib.Polynomial.weightedNorlundBernoulli n ![α, β]).eval γ

/-- Canonical bridge to `PaperLib.Polynomial.weightedNorlundBernoulli`:
`Real.doubleBernoulli n γ α β = (PaperLib.Polynomial.weightedNorlundBernoulli n ![α, β]).eval γ`.
-/
theorem doubleBernoulli_eq_eval_weightedNorlundBernoulli (n : ℕ) (γ α β : ℝ) :
    doubleBernoulli n γ α β =
      (PaperLib.Polynomial.weightedNorlundBernoulli n ![α, β]).eval γ := by
  rfl

/-- Bridge to `Polynomial.bernoulliBarnes` for nonzero periods $\alpha, \beta \ne 0$:
`Real.doubleBernoulli n γ α β` equals
`α * β * (Polynomial.bernoulliBarnes ![Units.mk0 α hα, Units.mk0 β hβ] n).eval γ`. -/
theorem doubleBernoulli_eq_mul_eval_bernoulliBarnes (n : ℕ) (γ : ℝ) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    doubleBernoulli n γ α β =
      α * β * (Polynomial.bernoulliBarnes ![Units.mk0 α hα, Units.mk0 β hβ] n).eval γ := by
  let u : Fin 2 → ℝˣ := ![Units.mk0 α hα, Units.mk0 β hβ]
  have hu : (fun i : Fin 2 ↦ (u i : ℝ)) = ![α, β] := by
    ext i; fin_cases i <;> rfl
  have hprod : α * β * (∏ i : Fin 2, (↑(u i)⁻¹ : ℝ)) = 1 := by
    simp only [u, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [hα, hβ]
  rw [Polynomial.bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, Polynomial.eval_mul,
    Polynomial.eval_C, hu, ← mul_assoc, hprod, one_mul,
    doubleBernoulli_eq_eval_weightedNorlundBernoulli]

/-- Definitional unfolding of `Real.doubleBernoulli` as a double binomial convolution against
classical Bernoulli numbers `bernoulli` (with `bernoulli 1 = -1/2`). -/
theorem doubleBernoulli_def (n : ℕ) (γ α β : ℝ) :
    doubleBernoulli n γ α β =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * γ ^ (n - i) *
        ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
            α ^ j * β ^ (i - j) := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := fun x ↦ by rcases x with i | i <;> simp [Subsingleton.elim i 0]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcomp : ![α, β] ∘ e = Sum.elim (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) := by
    ext x; rcases x with i | i <;> rfl
  have h1 : ∀ (k : ℕ) (c : ℝ),
      (PaperLib.Polynomial.weightedNorlundBernoulli k (fun _ : Fin 1 ↦ c)).eval 0 =
        c ^ k * (bernoulli k : ℝ) := fun k c ↦ by
    have hmul := PaperLib.Polynomial.eval_weightedNorlundBernoulli_finOne_mul k c (0 : ℝ)
    rw [mul_zero] at hmul
    rw [hmul, ← map_zero (algebraMap ℚ ℝ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      Polynomial.bernoulli_eval_zero, eq_ratCast]
  rw [doubleBernoulli_eq_eval_weightedNorlundBernoulli,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_eq_sum_eval_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← PaperLib.Polynomial.weightedNorlundBernoulli_comp_equiv e i ![α, β], hcomp,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_elim, mul_assoc,
    mul_comm _ (γ ^ (n - i)), ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1 j α, h1 (i - j) β]
  ring

/-! ### Smooth Barnes exponential generating kernel -/

/-- The smooth two-period Barnes exponential generating kernel
$\Phi(t; \gamma \mid \alpha, \beta)$ on $\mathbb{R}$, defined via `dslope Real.exp 0` when
$\alpha > 0$ and $\beta > 0$ (so $\Phi(0) = \frac{1}{\alpha\beta}$ and
$\Phi(t) = \frac{t^2 e^{-\gamma t}}{(1 - e^{-\alpha t})(1 - e^{-\beta t})}$ for $t \ne 0$) and
guarded to `0` when $\neg(0 < \alpha \land 0 < \beta)$. -/
noncomputable def barnesGeneratingKernel (γ α β t : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β then
    exp (-γ * t) / (α * β * dslope exp 0 (-α * t) * dslope exp 0 (-β * t))
  else
    0

/-- Definitional unfolding of `Real.barnesGeneratingKernel`. -/
theorem barnesGeneratingKernel_def (γ α β t : ℝ) :
    barnesGeneratingKernel γ α β t =
      if 0 < α ∧ 0 < β then
        exp (-γ * t) / (α * β * dslope exp 0 (-α * t) * dslope exp 0 (-β * t))
      else
        0 := by
  rfl

/-- Domain guard: `Real.barnesGeneratingKernel γ α β t = 0` when `¬(0 < α ∧ 0 < β)`. -/
@[simp, grind =]
theorem barnesGeneratingKernel_of_not_pos (γ : ℝ) {α β : ℝ} (h : ¬(0 < α ∧ 0 < β)) (t : ℝ) :
    barnesGeneratingKernel γ α β t = 0 := by
  rw [barnesGeneratingKernel_def, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

/-- Unfolding of `Real.barnesGeneratingKernel` for positive periods `0 < α` and `0 < β`. -/
theorem barnesGeneratingKernel_of_pos (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    barnesGeneratingKernel γ α β t =
      exp (-γ * t) / (α * β * dslope exp 0 (-α * t) * dslope exp 0 (-β * t)) := by
  rw [barnesGeneratingKernel_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hα, hβ⟩).elim]

/-- At `t = 0`, `Real.barnesGeneratingKernel γ α β 0 = 1 / (α * β)` for `0 < α` and `0 < β`. -/
@[simp, grind =]
theorem barnesGeneratingKernel_zero (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    barnesGeneratingKernel γ α β 0 = 1 / (α * β) := by
  rw [barnesGeneratingKernel_of_pos γ hα hβ 0]
  simp [(hasDerivAt_exp 0).deriv]

/-- Quotient formula
`barnesGeneratingKernel γ α β t = t ^ 2 * exp (-γ * t) / ((1 - exp (-α * t)) * (1 - exp (-β * t)))`
for `0 < α`, `0 < β`, and `t ≠ 0`. -/
theorem barnesGeneratingKernel_of_ne_zero (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t : ℝ}
    (ht : t ≠ 0) :
    barnesGeneratingKernel γ α β t =
      t ^ 2 * exp (-γ * t) / ((1 - exp (-α * t)) * (1 - exp (-β * t))) := by
  have hαt : -α * t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hα.ne') ht
  have hβt : -β * t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hβ.ne') ht
  have h1α : 1 - exp (-α * t) ≠ 0 := fun h ↦
    hαt (exp_injective (by linarith [exp_zero] : exp (-α * t) = exp 0))
  have h1β : 1 - exp (-β * t) ≠ 0 := fun h ↦
    hβt (exp_injective (by linarith [exp_zero] : exp (-β * t) = exp 0))
  rw [barnesGeneratingKernel_of_pos γ hα hβ t, dslope_of_ne exp hαt, dslope_of_ne exp hβt,
    slope_def_field, slope_def_field, exp_zero, sub_zero]
  field_simp [hα.ne', hβ.ne', ht, h1α, h1β]
  ring

/-- Strict positivity `0 < barnesGeneratingKernel γ α β t` for all `t : ℝ` when `0 < α` and
`0 < β`. -/
theorem barnesGeneratingKernel_pos (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    0 < barnesGeneratingKernel γ α β t := by
  rw [barnesGeneratingKernel_of_pos γ hα hβ t]
  exact div_pos (exp_pos _)
    (mul_pos (mul_pos (mul_pos hα hβ) (dslope_exp_pos 0 (-α * t))) (dslope_exp_pos 0 (-β * t)))

/-- Nonvanishing `barnesGeneratingKernel γ α β t ≠ 0` for all `t : ℝ` when `0 < α` and
`0 < β`. -/
theorem barnesGeneratingKernel_ne_zero (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    barnesGeneratingKernel γ α β t ≠ 0 :=
  (barnesGeneratingKernel_pos γ hα hβ t).ne'

/-- Period symmetry `barnesGeneratingKernel γ β α t = barnesGeneratingKernel γ α β t` for all real
parameters. -/
theorem barnesGeneratingKernel_swap (γ α β t : ℝ) :
    barnesGeneratingKernel γ β α t = barnesGeneratingKernel γ α β t := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [barnesGeneratingKernel_of_pos γ h.2 h.1 t, barnesGeneratingKernel_of_pos γ h.1 h.2 t]
    congr 1; ring
  · have h' : ¬(0 < β ∧ 0 < α) := fun hba ↦ h ⟨hba.2, hba.1⟩
    rw [barnesGeneratingKernel_of_not_pos γ h' t, barnesGeneratingKernel_of_not_pos γ h t]

/-- Positive scaling identity
`barnesGeneratingKernel (c * γ) (c * α) (c * β) t = c⁻¹ ^ 2 * barnesGeneratingKernel γ α β (c * t)`
for `0 < c` and all `γ α β t : ℝ`. -/
theorem barnesGeneratingKernel_smul {c : ℝ} (hc : 0 < c) (γ α β t : ℝ) :
    barnesGeneratingKernel (c * γ) (c * α) (c * β) t =
      c⁻¹ ^ 2 * barnesGeneratingKernel γ α β (c * t) := by
  have hiff : (0 < c * α ∧ 0 < c * β) ↔ (0 < α ∧ 0 < β) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_pos_iff_of_pos_left hc).mp h1, (mul_pos_iff_of_pos_left hc).mp h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨mul_pos hc h1, mul_pos hc h2⟩⟩
  by_cases h : 0 < α ∧ 0 < β
  · have hc' : 0 < c * α ∧ 0 < c * β := hiff.mpr h
    rw [barnesGeneratingKernel_of_pos _ hc'.1 hc'.2 t,
      barnesGeneratingKernel_of_pos _ h.1 h.2 (c * t)]
    have hγ : -(c * γ) * t = -γ * (c * t) := by ring
    have hα : -(c * α) * t = -α * (c * t) := by ring
    have hβ : -(c * β) * t = -β * (c * t) := by ring
    rw [hγ, hα, hβ]
    have hd1 : dslope exp 0 (-α * (c * t)) ≠ 0 := (dslope_exp_pos 0 _).ne'
    have hd2 : dslope exp 0 (-β * (c * t)) ≠ 0 := (dslope_exp_pos 0 _).ne'
    field_simp [hc.ne', h.1.ne', h.2.ne', hd1, hd2]
  · have hc' : ¬(0 < c * α ∧ 0 < c * β) := fun h1 ↦ h (hiff.mp h1)
    rw [barnesGeneratingKernel_of_not_pos _ hc' t, barnesGeneratingKernel_of_not_pos _ h (c * t),
      mul_zero]

private lemma contDiff_dslope_exp_zero (m : ℕ∞ω) : ContDiff ℝ m (dslope exp 0) :=
  (contDiff_dslope_exp m).comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_inv_dslope_exp_zero (m : ℕ∞ω) :
    ContDiff ℝ m (fun u : ℝ ↦ (dslope exp 0 u)⁻¹) :=
  (contDiff_dslope_exp_zero m).inv fun u ↦ (dslope_exp_pos 0 u).ne'

/-- For all `γ α β : ℝ` and every regularity order `m : ℕ∞ω` (including `∞` and `ω`),
`t ↦ barnesGeneratingKernel γ α β t` is `ContDiff ℝ m` on `ℝ`. -/
@[fun_prop]
theorem contDiff_barnesGeneratingKernel (γ α β : ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (barnesGeneratingKernel γ α β) := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [funext (barnesGeneratingKernel_of_pos γ h.1 h.2)]
    have hnum : ContDiff ℝ m (fun t : ℝ ↦ exp (-γ * t)) :=
      contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hd1 : ContDiff ℝ m (fun t : ℝ ↦ dslope exp 0 (-α * t)) :=
      (contDiff_dslope_exp_zero m).comp (contDiff_const.mul contDiff_id)
    have hd2 : ContDiff ℝ m (fun t : ℝ ↦ dslope exp 0 (-β * t)) :=
      (contDiff_dslope_exp_zero m).comp (contDiff_const.mul contDiff_id)
    refine hnum.div ((contDiff_const.mul hd1).mul hd2) fun t ↦ ?_
    exact (mul_pos (mul_pos (mul_pos h.1 h.2) (dslope_exp_pos 0 _)) (dslope_exp_pos 0 _)).ne'
  · rw [funext (barnesGeneratingKernel_of_not_pos γ h)]
    exact contDiff_const

/-- `t ↦ barnesGeneratingKernel γ α β t` is continuous on `ℝ` for all `γ α β : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_barnesGeneratingKernel (γ α β : ℝ) :
    Continuous (barnesGeneratingKernel γ α β) :=
  (contDiff_barnesGeneratingKernel γ α β (m := 0)).continuous

/-- Complement reflection identity
`barnesGeneratingKernel (α + β - γ) α β t = barnesGeneratingKernel γ α β (-t)` for all
`γ α β t : ℝ`. -/
theorem barnesGeneratingKernel_complement (γ α β t : ℝ) :
    barnesGeneratingKernel (α + β - γ) α β t = barnesGeneratingKernel γ α β (-t) := by
  by_cases h : 0 < α ∧ 0 < β
  · rcases h with ⟨hα, hβ⟩
    by_cases ht : t = 0
    · subst ht; simp [barnesGeneratingKernel_zero _ hα hβ]
    · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
      rw [barnesGeneratingKernel_of_ne_zero _ hα hβ ht,
        barnesGeneratingKernel_of_ne_zero _ hα hβ hnt]
      have hexp : exp (-(α + β - γ) * t) = exp (-α * t) * exp (-β * t) * exp (γ * t) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have hα_prod : exp (-α * t) * exp (α * t) = 1 := by
        rw [← exp_add, show -α * t + α * t = 0 by ring, exp_zero]
      have hβ_prod : exp (-β * t) * exp (β * t) = 1 := by
        rw [← exp_add, show -β * t + β * t = 0 by ring, exp_zero]
      have hnα : -α * -t = α * t := by ring
      have hnβ : -β * -t = β * t := by ring
      have hnγ : -γ * -t = γ * t := by ring
      have h1α : 1 - exp (-α * t) ≠ 0 := fun hz ↦
        mul_ne_zero (neg_ne_zero.mpr hα.ne') ht
          (exp_injective (by linarith [exp_zero] : exp (-α * t) = exp 0))
      have h1β : 1 - exp (-β * t) ≠ 0 := fun hz ↦
        mul_ne_zero (neg_ne_zero.mpr hβ.ne') ht
          (exp_injective (by linarith [exp_zero] : exp (-β * t) = exp 0))
      have h1α' : 1 - exp (α * t) ≠ 0 := fun hz ↦
        mul_ne_zero hα.ne' ht (exp_injective (by linarith [exp_zero] : exp (α * t) = exp 0))
      have h1β' : 1 - exp (β * t) ≠ 0 := fun hz ↦
        mul_ne_zero hβ.ne' ht (exp_injective (by linarith [exp_zero] : exp (β * t) = exp 0))
      rw [hexp, hnα, hnβ, hnγ, show (-t) ^ 2 = t ^ 2 by ring,
        div_eq_div_iff (mul_ne_zero h1α h1β) (mul_ne_zero h1α' h1β')]
      linear_combination t ^ 2 * exp (γ * t) *
        ((exp (-β * t) * exp (β * t) - exp (-β * t)) * hα_prod + (1 - exp (-α * t)) * hβ_prod)
  · rw [barnesGeneratingKernel_of_not_pos _ h t, barnesGeneratingKernel_of_not_pos _ h (-t)]

/-! ### Taylor derivatives, compact remainder bound, and exponential decay -/

private lemma inv_dslope_exp_mul_exp_sub_one (u : ℝ) :
    (dslope exp 0 u)⁻¹ * (exp u - 1) = u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [dslope_of_ne exp hu, slope_def_field, exp_zero, sub_zero, inv_div]
    exact div_mul_cancel₀ u (sub_ne_zero.mpr fun h ↦ hu (exp_injective (h.trans exp_zero.symm)))

private lemma iteratedDeriv_exp_sub_one_zero (m : ℕ) :
    iteratedDeriv m (fun u : ℝ ↦ exp u - 1) 0 = if m = 0 then 0 else 1 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun u : ℝ ↦ exp u - 1) = exp :=
      funext fun u ↦ ((hasDerivAt_exp u).sub_const (1 : ℝ)).deriv
    rw [hd, iteratedDeriv_eq_iterate, iter_deriv_exp]
    simp

/-- The $j$-th derivative at $0$ of the smooth reciprocal divided difference
`u ↦ (dslope Real.exp 0 u)⁻¹` equals the classical Bernoulli number `(bernoulli j : ℝ)`. -/
theorem iteratedDeriv_inv_dslope_exp_zero (j : ℕ) :
    iteratedDeriv j (fun u : ℝ ↦ (dslope exp 0 u)⁻¹) 0 = (bernoulli j : ℝ) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let ψ : ℝ → ℝ := fun u ↦ (dslope exp 0 u)⁻¹
    have hfun : (fun u : ℝ ↦ ψ u * (exp u - 1)) = fun u : ℝ ↦ u :=
      funext inv_dslope_exp_mul_exp_sub_one
    have hcd1 : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) ψ 0 :=
      (contDiff_inv_dslope_exp_zero ((j + 1 : ℕ) : ℕ∞ω)).contDiffAt
    have hcd2 : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) (fun u : ℝ ↦ exp u - 1) 0 :=
      (contDiff_exp.sub contDiff_const).contDiffAt
    have hleib := iteratedDeriv_fun_mul (x := (0 : ℝ)) hcd1 hcd2
    rw [hfun, iteratedDeriv_fun_id_zero] at hleib
    symm at hleib
    rw [Finset.sum_range_succ] at hleib
    simp only [Nat.sub_self, iteratedDeriv_exp_sub_one_zero, ↓reduceIte, mul_zero, add_zero]
      at hleib
    have hsum_simp :
        (∑ r ∈ Finset.range (j + 1),
          ((j + 1).choose r : ℝ) * iteratedDeriv r ψ 0 *
            if j + 1 - r = 0 then (0 : ℝ) else 1) =
        ∑ r ∈ Finset.range (j + 1), ((j + 1).choose r : ℝ) * iteratedDeriv r ψ 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [ite_eq_right_iff.mpr fun h0 ↦ by omega, mul_one]
    rw [hsum_simp] at hleib
    have hbern_q :
        (∑ r ∈ Finset.range (j + 1), ((j + 1).choose r : ℝ) * (bernoulli r : ℝ)) =
          if j + 1 = 1 then 1 else 0 := by
      have hq := congr_arg (fun q : ℚ ↦ (q : ℝ)) (sum_bernoulli (j + 1))
      rw [Rat.cast_sum] at hq
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (hq.trans ?_)
      · simp
      · split_ifs <;> simp
    rw [← hbern_q, Finset.sum_range_succ] at hleib
    conv_rhs at hleib => rw [Finset.sum_range_succ]
    have hprev :
        (∑ r ∈ Finset.range j, ((j + 1).choose r : ℝ) * iteratedDeriv r ψ 0) =
          ∑ r ∈ Finset.range j, ((j + 1).choose r : ℝ) * (bernoulli r : ℝ) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [ih r (Finset.mem_range.mp hr)]
    rw [hprev] at hleib
    have hcancel := add_left_cancel hleib
    rw [Nat.choose_succ_self_right] at hcancel
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    exact mul_left_cancel₀ hne hcancel

private lemma iteratedDeriv_inv_dslope_exp_neg_mul_zero (c : ℝ) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ (dslope exp 0 (-c * t))⁻¹) 0 =
      (-1 : ℝ) ^ r * (bernoulli r : ℝ) * c ^ r := by
  have h := congr_fun (iteratedDeriv_comp_const_mul (contDiff_inv_dslope_exp_zero r) (-c)) 0
  rw [mul_zero, iteratedDeriv_inv_dslope_exp_zero] at h
  rw [h, show (-c : ℝ) = (-1 : ℝ) * c by ring, mul_pow]
  ring

/-- Exact $n$-th derivative at $t = 0$ of the Barnes generating kernel: for `0 < α` and `0 < β`,
`iteratedDeriv n (barnesGeneratingKernel γ α β) 0` equals
`(-1) ^ n / (α * β) * doubleBernoulli n γ α β`. -/
theorem iteratedDeriv_barnesGeneratingKernel_zero (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n : ℕ) :
    iteratedDeriv n (barnesGeneratingKernel γ α β) 0 =
      (-1 : ℝ) ^ n / (α * β) * doubleBernoulli n γ α β := by
  let f₁ : ℝ → ℝ := fun t ↦ exp (-γ * t)
  let g₁ : ℝ → ℝ := fun t ↦ (dslope exp 0 (-α * t))⁻¹
  let g₂ : ℝ → ℝ := fun t ↦ (dslope exp 0 (-β * t))⁻¹
  let K : ℝ → ℝ := fun t ↦ g₁ t * g₂ t
  have hker_eq : barnesGeneratingKernel γ α β = fun t : ℝ ↦ (α * β)⁻¹ * (f₁ t * K t) := by
    ext t
    rw [barnesGeneratingKernel_of_pos γ hα hβ t]
    dsimp only [f₁, K, g₁, g₂]
    ring
  rw [hker_eq, iteratedDeriv_const_mul_field]
  have hcd_f₁ : ContDiffAt ℝ (n : ℕ∞ω) f₁ 0 :=
    (contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hcd_K : ContDiffAt ℝ (n : ℕ∞ω) K 0 :=
    (((contDiff_inv_dslope_exp_zero n).comp (contDiff_const.mul contDiff_id)).mul
      ((contDiff_inv_dslope_exp_zero n).comp (contDiff_const.mul contDiff_id))).contDiffAt
  rw [iteratedDeriv_fun_mul hcd_f₁ hcd_K]
  have hK_deriv : ∀ i : ℕ, iteratedDeriv i K 0 = (-1 : ℝ) ^ i *
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
          α ^ j * β ^ (i - j) := by
    intro i
    have hcd_g₁ : ContDiffAt ℝ (i : ℕ∞ω) g₁ 0 :=
      ((contDiff_inv_dslope_exp_zero i).comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hcd_g₂ : ContDiffAt ℝ (i : ℕ∞ω) g₂ 0 :=
      ((contDiff_inv_dslope_exp_zero i).comp (contDiff_const.mul contDiff_id)).contDiffAt
    rw [iteratedDeriv_fun_mul hcd_g₁ hcd_g₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range_succ_iff] at hj
    dsimp only [g₁, g₂]
    rw [iteratedDeriv_inv_dslope_exp_neg_mul_zero α j,
      iteratedDeriv_inv_dslope_exp_neg_mul_zero β (i - j)]
    have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - j) = (-1 : ℝ) ^ i := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    calc
      (i.choose j : ℝ) * ((-1 : ℝ) ^ j * (bernoulli j : ℝ) * α ^ j) *
          ((-1 : ℝ) ^ (i - j) * (bernoulli (i - j) : ℝ) * β ^ (i - j))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - j)) *
            ((i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
              α ^ j * β ^ (i - j)) := by ring
      _ = (-1 : ℝ) ^ i *
            ((i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
              α ^ j * β ^ (i - j)) := by rw [hpow]
  have hf₁_deriv : ∀ m : ℕ, iteratedDeriv m f₁ 0 = (-1 : ℝ) ^ m * γ ^ m := fun m ↦ by
    dsimp only [f₁]
    have hexp := congr_fun (_root_.iteratedDeriv_exp_const_mul m (-γ)) 0
    rw [hexp, mul_zero, exp_zero, mul_one, show (-γ : ℝ) = (-1 : ℝ) * γ by ring, mul_pow]
  have hsum_eq :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f₁ 0 * iteratedDeriv (n - i) K 0) =
      (-1 : ℝ) ^ n * doubleBernoulli n γ α β := by
    have hreindex := Finset.sum_range_reflect
      (fun i ↦ (n.choose i : ℝ) * iteratedDeriv i f₁ 0 * iteratedDeriv (n - i) K 0) (n + 1)
    simp only [Nat.add_sub_cancel] at hreindex
    rw [← hreindex, doubleBernoulli_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range_succ_iff] at hi
    rw [Nat.sub_sub_self hi, Nat.choose_symm hi, hf₁_deriv (n - i), hK_deriv i]
    have hpow : (-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    calc
      (n.choose i : ℝ) * ((-1 : ℝ) ^ (n - i) * γ ^ (n - i)) *
          ((-1 : ℝ) ^ i * ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
              α ^ j * β ^ (i - j))
        = ((-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ i) *
            ((n.choose i : ℝ) * γ ^ (n - i) * ∑ j ∈ Finset.range (i + 1),
              (i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
                α ^ j * β ^ (i - j)) := by ring
      _ = (-1 : ℝ) ^ n *
            ((n.choose i : ℝ) * γ ^ (n - i) * ∑ j ∈ Finset.range (i + 1),
              (i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) *
                α ^ j * β ^ (i - j)) := by rw [hpow]
  rw [hsum_eq]
  ring

/-- Compact-interval Taylor remainder bound on `[0, 1]`: for `0 < α`, `0 < β`, `γ : ℝ`, and every
truncation order `N : ℕ`, there exists `C ≥ 0` such that the difference between
`barnesGeneratingKernel γ α β t` and its degree-`(N - 1)` Taylor polynomial at `0` is bounded in
absolute value by `C * t ^ N` for all `t ∈ [0, 1]`. -/
theorem exists_abs_barnesGeneratingKernel_sub_sum_le (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (N : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1,
      |barnesGeneratingKernel γ α β t -
        ∑ n ∈ Finset.range N,
          ((-1 : ℝ) ^ n * doubleBernoulli n γ α β / (α * β * (n ! : ℝ))) * t ^ n| ≤
        C * t ^ N := by
  cases N with
  | zero =>
    have hcont : ContinuousOn (fun t ↦ |barnesGeneratingKernel γ α β t|) (Icc 0 1) :=
      (continuous_barnesGeneratingKernel γ α β).abs.continuousOn
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
    refine ⟨|barnesGeneratingKernel γ α β t₀|, abs_nonneg _, fun t ht ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    exact hmax ht
  | succ m =>
    have hcd : ContDiffOn ℝ (m + 1) (barnesGeneratingKernel γ α β) (Icc 0 1) :=
      (contDiff_barnesGeneratingKernel γ α β (m := (m + 1 : ℕ))).contDiffOn
    obtain ⟨C₀, hC₀⟩ := exists_taylor_mean_remainder_bound hcd
    refine ⟨max C₀ 0, le_max_right C₀ 0, fun t ht ↦ ?_⟩
    have htaylor_eq :
        taylorWithinEval (barnesGeneratingKernel γ α β) m (Icc (0 : ℝ) 1) 0 t =
          ∑ n ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ n * doubleBernoulli n γ α β / (α * β * (n ! : ℝ))) * t ^ n := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      have hcd_n : ContDiffAt ℝ n (barnesGeneratingKernel γ α β) 0 :=
        (contDiff_barnesGeneratingKernel γ α β (m := (n : ℕ))).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd_n (left_mem_Icc.mpr zero_le_one),
        iteratedDeriv_barnesGeneratingKernel_zero γ hα hβ n, sub_zero, smul_eq_mul]
      ring
    rw [← htaylor_eq, ← Real.norm_eq_abs]
    calc
      ‖barnesGeneratingKernel γ α β t -
          taylorWithinEval (barnesGeneratingKernel γ α β) m (Icc 0 1) 0 t‖
        ≤ C₀ * (t - 0) ^ (m + 1) := hC₀ t ht
      _ = C₀ * t ^ (m + 1) := by rw [sub_zero]
      _ ≤ max C₀ 0 * t ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg ht.1 _)

/-- Large-argument exponential bound: for `0 < α`, `0 < β`, any `γ : ℝ`, and all `t ≥ 1`,
`barnesGeneratingKernel γ α β t ≤ t ^ 2 * exp (-γ * t) / ((1 - exp (-α)) * (1 - exp (-β)))`. -/
theorem barnesGeneratingKernel_le_of_one_le (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t : ℝ}
    (ht : 1 ≤ t) :
    barnesGeneratingKernel γ α β t ≤
      t ^ 2 * exp (-γ * t) / ((1 - exp (-α)) * (1 - exp (-β))) := by
  have ht0 : t ≠ 0 := by linarith
  rw [barnesGeneratingKernel_of_ne_zero γ hα hβ ht0]
  have h1α_pos : 0 < 1 - exp (-α) := by
    linarith [exp_lt_exp.mpr (by linarith : -α < 0), exp_zero]
  have h1β_pos : 0 < 1 - exp (-β) := by
    linarith [exp_lt_exp.mpr (by linarith : -β < 0), exp_zero]
  have h1α_le : 1 - exp (-α) ≤ 1 - exp (-α * t) := by
    linarith [exp_le_exp.mpr (by nlinarith : -α * t ≤ -α)]
  have h1β_le : 1 - exp (-β) ≤ 1 - exp (-β * t) := by
    linarith [exp_le_exp.mpr (by nlinarith : -β * t ≤ -β)]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg t) (exp_pos _).le)
    (mul_pos h1α_pos h1β_pos)
    (mul_le_mul h1α_le h1β_le h1β_pos.le (h1α_pos.le.trans h1α_le))

/-! ### Algebraic and differential identities for `Real.doubleBernoulli` -/

/-- Period symmetry `B_n^{(2)}(γ | β, α) = B_n^{(2)}(γ | α, β)` for all `n : ℕ` and
`γ α β : ℝ`. -/
theorem doubleBernoulli_swap (n : ℕ) (γ α β : ℝ) :
    doubleBernoulli n γ β α = doubleBernoulli n γ α β := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hcomp : ![α, β] ∘ e = ![β, α] := by
    ext i; fin_cases i <;> rfl
  rw [doubleBernoulli_eq_eval_weightedNorlundBernoulli,
    doubleBernoulli_eq_eval_weightedNorlundBernoulli, ← hcomp,
    PaperLib.Polynomial.weightedNorlundBernoulli_comp_equiv e n ![α, β]]

/-- Scaling homogeneity `B_n^{(2)}(c γ | c α, c β) = c ^ n * B_n^{(2)}(γ | α, β)` for all
`n : ℕ` and `c γ α β : ℝ`. -/
theorem doubleBernoulli_smul (n : ℕ) (c γ α β : ℝ) :
    doubleBernoulli n (c * γ) (c * α) (c * β) = c ^ n * doubleBernoulli n γ α β := by
  have hsmul : c • ![α, β] = ![c * α, c * β] := by
    ext i; fin_cases i <;> simp
  rw [doubleBernoulli_eq_eval_weightedNorlundBernoulli,
    doubleBernoulli_eq_eval_weightedNorlundBernoulli, ← hsmul,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_smul]

/-- Appell derivative identity for `Real.doubleBernoulli` with respect to the shift parameter `γ`:
`HasDerivAt (fun x ↦ doubleBernoulli (n + 1) x α β) ((n + 1) * doubleBernoulli n γ α β) γ`. -/
theorem hasDerivAt_doubleBernoulli (n : ℕ) (γ α β : ℝ) :
    HasDerivAt (fun x : ℝ ↦ doubleBernoulli (n + 1) x α β)
      (((n + 1 : ℕ) : ℝ) * doubleBernoulli n γ α β) γ := by
  have hfun : (fun x : ℝ ↦ doubleBernoulli (n + 1) x α β) =
      fun x : ℝ ↦ (PaperLib.Polynomial.weightedNorlundBernoulli (n + 1) ![α, β]).eval x := rfl
  rw [hfun]
  refine (Polynomial.hasDerivAt _ γ).congr_deriv ?_
  rw [PaperLib.Polynomial.derivative_weightedNorlundBernoulli_add_one, Polynomial.eval_mul,
    Polynomial.eval_C, doubleBernoulli_eq_eval_weightedNorlundBernoulli]

/-- Explicit derivative
`deriv (fun x ↦ doubleBernoulli (n + 1) x α β) γ = (n + 1) * doubleBernoulli n γ α β`. -/
theorem deriv_doubleBernoulli (n : ℕ) (γ α β : ℝ) :
    deriv (fun x : ℝ ↦ doubleBernoulli (n + 1) x α β) γ =
      ((n + 1 : ℕ) : ℝ) * doubleBernoulli n γ α β :=
  (hasDerivAt_doubleBernoulli n γ α β).deriv

/-! ### Complement reflection symmetry and odd-index vanishing -/

/-- Complement reflection symmetry
`B_n^{(2)}(α + β - γ | α, β) = (-1) ^ n * B_n^{(2)}(γ | α, β)` for all `n : ℕ` and
`γ α β : ℝ`. -/
theorem doubleBernoulli_complement (n : ℕ) (γ α β : ℝ) :
    doubleBernoulli n (α + β - γ) α β = (-1 : ℝ) ^ n * doubleBernoulli n γ α β := by
  have hsum : (∑ i : Fin 2, ![α, β] i) = α + β := by simp [Fin.sum_univ_two]
  rw [doubleBernoulli_eq_eval_weightedNorlundBernoulli,
    doubleBernoulli_eq_eval_weightedNorlundBernoulli, ← hsum,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_sub]

/-- Odd-index complement negation
`B_{2k+1}^{(2)}(α + β - γ | α, β) = -B_{2k+1}^{(2)}(γ | α, β)` for all `k : ℕ` and
`γ α β : ℝ`. -/
theorem doubleBernoulli_odd_complement (k : ℕ) (γ α β : ℝ) :
    doubleBernoulli (2 * k + 1) (α + β - γ) α β = -doubleBernoulli (2 * k + 1) γ α β := by
  rw [doubleBernoulli_complement, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul,
    neg_one_mul]

/-- Odd-index complement cancellation
`B_{2k+1}^{(2)}(γ | α, β) + B_{2k+1}^{(2)}(α + β - γ | α, β) = 0` for all `k : ℕ` and
`γ α β : ℝ`. -/
theorem doubleBernoulli_odd_add_complement (k : ℕ) (γ α β : ℝ) :
    doubleBernoulli (2 * k + 1) γ α β + doubleBernoulli (2 * k + 1) (α + β - γ) α β = 0 := by
  rw [doubleBernoulli_odd_complement, add_neg_cancel]

/-- Midpoint vanishing `B_{2k+1}^{(2)}((α + β) / 2 | α, β) = 0` for all `k : ℕ` and
`α β : ℝ`. -/
@[simp, grind =]
theorem doubleBernoulli_odd_midpoint (k : ℕ) (α β : ℝ) :
    doubleBernoulli (2 * k + 1) ((α + β) / 2) α β = 0 := by
  have h := doubleBernoulli_odd_add_complement k ((α + β) / 2) α β
  rw [show α + β - (α + β) / 2 = (α + β) / 2 by ring] at h
  linarith

/-! ### Explicit low-degree closed forms and even-index sharpness witness -/

private lemma bernoulli_three_eq_zero : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)

/-- Closed form `B_0^{(2)}(γ | α, β) = 1`. -/
@[simp, grind =]
theorem doubleBernoulli_zero (γ α β : ℝ) : doubleBernoulli 0 γ α β = 1 := by
  rw [doubleBernoulli_eq_eval_weightedNorlundBernoulli,
    PaperLib.Polynomial.weightedNorlundBernoulli_zero, Polynomial.eval_one]

/-- Closed form `B_1^{(2)}(γ | α, β) = γ - (α + β) / 2`. -/
theorem doubleBernoulli_one (γ α β : ℝ) :
    doubleBernoulli 1 γ α β = γ - (α + β) / 2 := by
  rw [doubleBernoulli_eq_eval_weightedNorlundBernoulli,
    PaperLib.Polynomial.weightedNorlundBernoulli_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
  norm_num
  ring

/-- Closed form `B_2^{(2)}(γ | α, β) = γ ^ 2 - (α + β) * γ + (α ^ 2 + 3 * α * β + β ^ 2) / 6`. -/
theorem doubleBernoulli_two (γ α β : ℝ) :
    doubleBernoulli 2 γ α β = γ ^ 2 - (α + β) * γ + (α ^ 2 + 3 * α * β + β ^ 2) / 6 := by
  simp only [doubleBernoulli_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]
  ring

/-- Closed form `B_3^{(2)}(γ | α, β) = (2 * γ - α - β) * (2 * γ * (γ - α - β) + α * β) / 4`. -/
theorem doubleBernoulli_three (γ α β : ℝ) :
    doubleBernoulli 3 γ α β = (2 * γ - α - β) * (2 * γ * (γ - α - β) + α * β) / 4 := by
  simp only [doubleBernoulli_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero]
  ring

/-- Sharpness of odd degree in `doubleBernoulli_odd_add_complement`: at even degree `n = 2` with
`γ = 0`, `α = 1`, `β = 1` (so `α + β - γ = 2`), the sum with its complement equals `5 / 3 ≠ 0`. -/
theorem doubleBernoulli_two_add_complement_ne_zero :
    doubleBernoulli 2 0 1 1 + doubleBernoulli 2 2 1 1 ≠ 0 := by
  rw [doubleBernoulli_two, doubleBernoulli_two]
  norm_num

end Real
