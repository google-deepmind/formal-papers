module

public import PaperLib.NumberTheory.SelbergClass.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.Module.Cardinality
import PaperLib.Analysis.Complex.FiniteOrderZeros
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.Calculus.FDeriv.Multiset
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Admissible Gamma Factors and the Extended Selberg Class

Analytic foundations for archimedean Gamma factors
$\gamma(s) = Q^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$, their Kaczorowski–Perelli structural
invariants ($d$, $q$, $\omega^*$, $\tau$, $|\tau|$, $\eta$, $\theta$, $H_n$), the trigonometric and
asymmetric Gamma factors ($S(s)$, $G^{\mathrm{asym}}(s)$) and involution identity, the functional
equation on $\mathbb{C} \setminus \{0, 1\}$ and in asymmetric form, the extended Selberg class
$\mathcal{S}^\sharp$, uniform vertical-strip polynomial growth, and canonical witnesses.

## Main declarations

* `SelbergClass.GammaFactor`, `IsAdmissible`, `IsReduced`, `eval`, `conjEval`, `degree`,
  `archLambdaProd`, `structuralConductor`, `invRootNumber`, `hInvariant`, `tauInvariant`,
  `absTauInvariant`, `etaInvariant`, `internalShift`, `sineFactor`, `asymmetricGammaFactor`,
  `polePoint`, `sineFactor_mul_asymmetricGammaFactor_refl`.
* `SelbergClass.HasFunctionalEquation`, `SelbergClass.ExtendedSelbergFunction`,
  `IsExtendedSelbergClass`, `spectrum`, `HasFunctionalEquation.funVal_eq_asymmetric`,
  `ExtendedSelbergFunction.IsExtendedSelbergClass.exists_verticalStrip_poly_bound`,
  `SelbergClass.SelbergLFunction.IsSelbergClass.isExtendedSelbergClass`, and witnesses
  (`1`, $\zeta$, $0$, non-admissible and non-reduced Gamma factors).

## References

* Jerzy Kaczorowski, Alberto Perelli, *A note on the invariants of the $L$-functions*,
  arXiv:2603.13889 (2026) (source licensed under CC BY 4.0). -/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace SelbergClass

/-! ### 1. Gamma Factors and Structural Invariants -/

/-- An archimedean Gamma factor $\gamma(s) = Q^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$
together with its root number $\omega$ and multiset of parameters $(\lambda_j, \mu_j)$. -/
@[ext] structure GammaFactor where
  /-- Root number $\omega \in \mathbb{C}$ in the functional equation. -/
  omega : ℂ
  /-- Archimedean conductor scale $Q \in \mathbb{R}$. -/
  conductor : ℝ
  /-- Multiset of Gamma parameter pairs $(\lambda_j, \mu_j)$. -/
  factors : Multiset (ℝ × ℂ)

namespace GammaFactor

/-- Admissibility of a Gamma factor: $|\omega| = 1$, $Q > 0$, and every factor $(\lambda, \mu)$
satisfies $\lambda > 0$ and $\mathrm{Re}(\mu) \ge 0$. -/
def IsAdmissible (g : GammaFactor) : Prop :=
  ‖g.omega‖ = 1 ∧ 0 < g.conductor ∧ ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re

theorem isAdmissible_def (g : GammaFactor) : g.IsAdmissible ↔
    ‖g.omega‖ = 1 ∧ 0 < g.conductor ∧ ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re := Iff.rfl

@[simp, grind =] theorem isAdmissible_iff (g : GammaFactor) : g.IsAdmissible ↔
    ‖g.omega‖ = 1 ∧ 0 < g.conductor ∧ ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re := Iff.rfl

/-- Unimodularity $|\omega| = 1$ for an admissible Gamma factor. -/
theorem IsAdmissible.norm_omega {g : GammaFactor} (hg : g.IsAdmissible) : ‖g.omega‖ = 1 := hg.1

/-- Nonvanishing $\omega \ne 0$ for an admissible Gamma factor. -/
theorem IsAdmissible.omega_ne_zero {g : GammaFactor} (hg : g.IsAdmissible) : g.omega ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hg.norm_omega]; exact one_ne_zero)

/-- Positivity $Q > 0$ of the conductor scale for an admissible Gamma factor. -/
theorem IsAdmissible.conductor_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.conductor := hg.2.1

/-- Positivity $\lambda > 0$ of every Gamma scale in an admissible Gamma factor. -/
theorem IsAdmissible.scale_pos {g : GammaFactor} (hg : g.IsAdmissible) {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : 0 < p.1 := (hg.2.2 p hp).1

/-- Nonnegativity $\mathrm{Re}(\mu) \ge 0$ of every Gamma shift in an admissible Gamma factor. -/
theorem IsAdmissible.shift_re_nonneg {g : GammaFactor} (hg : g.IsAdmissible) {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : 0 ≤ p.2.re := (hg.2.2 p hp).2

/-- Reducedness of a Gamma factor: admissibility together with $0 \le \mathrm{Re}(\mu) < 1$
for every factor $(\lambda, \mu)$. -/
def IsReduced (g : GammaFactor) : Prop := g.IsAdmissible ∧ ∀ p ∈ g.factors, p.2.re < 1

theorem isReduced_def (g : GammaFactor) :
    g.IsReduced ↔ g.IsAdmissible ∧ ∀ p ∈ g.factors, p.2.re < 1 := Iff.rfl

@[simp, grind =] theorem isReduced_iff (g : GammaFactor) :
    g.IsReduced ↔ g.IsAdmissible ∧ ∀ p ∈ g.factors, p.2.re < 1 := Iff.rfl

/-- Every reduced Gamma factor is admissible. -/
theorem IsReduced.isAdmissible {g : GammaFactor} (hg : g.IsReduced) : g.IsAdmissible := hg.1

/-- Upper bound $\mathrm{Re}(\mu) < 1$ on every Gamma shift in a reduced Gamma factor. -/
theorem IsReduced.shift_re_lt_one {g : GammaFactor} (hg : g.IsReduced) {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : p.2.re < 1 := hg.2 p hp

/-- Evaluation of the Gamma factor $\gamma(s) = Q^s \prod_{(\lambda, \mu)} \Gamma(\lambda s + \mu)$.
-/
noncomputable def eval (g : GammaFactor) (s : ℂ) : ℂ :=
  (g.conductor : ℂ) ^ s * (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod

theorem eval_def (g : GammaFactor) (s : ℂ) : g.eval s = (g.conductor : ℂ) ^ s *
    (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod := by rfl

/-- Conjugate-reflected evaluation $\overline{\gamma(\overline{s})}$. -/
noncomputable def conjEval (g : GammaFactor) (s : ℂ) : ℂ :=
  starRingEnd ℂ (g.eval (starRingEnd ℂ s))

theorem conjEval_def (g : GammaFactor) (s : ℂ) :
    g.conjEval s = starRingEnd ℂ (g.eval (starRingEnd ℂ s)) := by rfl

/-- The degree $d = 2 \sum_{(\lambda, \mu)} \lambda$. -/
def degree (g : GammaFactor) : ℝ := 2 * (g.factors.map (·.1)).sum

theorem degree_def (g : GammaFactor) : g.degree = 2 * (g.factors.map (·.1)).sum := by rfl

private lemma multiset_prod_norm_one {ι : Type*} (m : Multiset ι) {f : ι → ℂ}
    (hf : ∀ x ∈ m, ‖f x‖ = 1) : ‖(m.map f).prod‖ = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, hf _ (Multiset.mem_cons_self _ _), one_mul]
    exact ih fun _ hx ↦ hf _ (Multiset.mem_cons_of_mem hx)

/-- Nonnegativity of `degree` for an admissible Gamma factor. -/
theorem IsAdmissible.degree_nonneg {g : GammaFactor} (hg : g.IsAdmissible) : 0 ≤ g.degree :=
  mul_nonneg zero_le_two (Multiset.sum_nonneg fun _ hx ↦
    let ⟨_, hp, h⟩ := Multiset.mem_map.mp hx; h ▸ (hg.scale_pos hp).le)

/-- The archimedean scale product $\Lambda = \prod_{(\lambda, \mu)} \lambda^{2\lambda}$. -/
noncomputable def archLambdaProd (g : GammaFactor) : ℝ :=
  (g.factors.map fun p ↦ p.1 ^ (2 * p.1)).prod

theorem archLambdaProd_def (g : GammaFactor) :
    g.archLambdaProd = (g.factors.map fun p ↦ p.1 ^ (2 * p.1)).prod := by rfl

/-- Positivity of `archLambdaProd` for an admissible Gamma factor. -/
theorem IsAdmissible.archLambdaProd_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.archLambdaProd := Multiset.prod_pos fun _ hx ↦
  let ⟨_, hp, h⟩ := Multiset.mem_map.mp hx; h ▸ Real.rpow_pos_of_pos (hg.scale_pos hp) _

/-- The structural conductor $q = (2\pi)^d Q^2 \Lambda$. -/
noncomputable def structuralConductor (g : GammaFactor) : ℝ :=
  (2 * Real.pi) ^ g.degree * g.conductor ^ 2 * g.archLambdaProd

theorem structuralConductor_def (g : GammaFactor) :
    g.structuralConductor = (2 * Real.pi) ^ g.degree * g.conductor ^ 2 * g.archLambdaProd := by rfl

/-- Positivity of `structuralConductor` for an admissible Gamma factor. -/
theorem IsAdmissible.structuralConductor_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.structuralConductor :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hg.conductor_pos 2))
    hg.archLambdaProd_pos

/-- The Kaczorowski–Perelli invariant root number
$\omega^* = \omega \prod_{(\lambda, \mu)} \lambda^{-2 i\,\mathrm{Im}(\mu)}$. -/
noncomputable def invRootNumber (g : GammaFactor) : ℂ :=
  g.omega * (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod

theorem invRootNumber_def (g : GammaFactor) : g.invRootNumber =
    g.omega * (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod := by rfl

/-- Unimodularity of `invRootNumber` for an admissible Gamma factor. -/
theorem IsAdmissible.norm_invRootNumber {g : GammaFactor} (hg : g.IsAdmissible) :
    ‖g.invRootNumber‖ = 1 := by
  rw [invRootNumber_def, norm_mul, hg.norm_omega, one_mul]
  refine multiset_prod_norm_one g.factors fun p hp ↦ ?_
  have hpos := hg.scale_pos hp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.norm_exp,
    ← Complex.ofReal_log hpos.le]; simp

/-- The $n$-th Kaczorowski–Perelli Bernoulli invariant
$H_n = 2 \sum_{(\lambda, \mu)} B_n(\mu) / \lambda^{n - 1}$. -/
noncomputable def hInvariant (g : GammaFactor) (n : ℕ) : ℂ :=
  2 * (g.factors.map fun p ↦
    Polynomial.aeval p.2 (Polynomial.bernoulli n) / ((p.1 : ℂ) ^ ((n : ℤ) - 1))).sum

theorem hInvariant_def (g : GammaFactor) (n : ℕ) : g.hInvariant n = 2 * (g.factors.map fun p ↦
    Polynomial.aeval p.2 (Polynomial.bernoulli n) / ((p.1 : ℂ) ^ ((n : ℤ) - 1))).sum := by rfl

/-- At $n = 0$, the invariant $H_0$ equals the degree $d$. -/
@[simp, grind =] theorem hInvariant_zero (g : GammaFactor) : g.hInvariant 0 = (g.degree : ℂ) := by
  rw [hInvariant_def, degree_def]
  simp only [Polynomial.bernoulli_zero, map_one, Nat.cast_zero, zero_sub, zpow_neg_one,
    div_inv_eq_mul, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; generalize g.factors = m
  induction m using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

/-- Successor formula $H_{n+1} = 2 \sum_{(\lambda, \mu)} B_{n+1}(\mu) / \lambda^n$. -/
theorem hInvariant_succ (g : GammaFactor) (n : ℕ) : g.hInvariant (n + 1) =
    2 * (g.factors.map fun p ↦
      Polynomial.aeval p.2 (Polynomial.bernoulli (n + 1)) / (p.1 : ℂ) ^ n).sum := by
  rw [hInvariant_def]; simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]

/-- At $n = 1$, $H_1 = 2 \sum_{(\lambda, \mu)} (\mu - 1 / 2)$. -/
@[simp, grind =] theorem hInvariant_one (g : GammaFactor) :
    g.hInvariant 1 = 2 * (g.factors.map fun p ↦ p.2 - 1 / 2).sum := by
  rw [hInvariant_succ g 0]; simp [Polynomial.bernoulli_one, one_div]

/-- Nonvanishing of an admissible Gamma factor on $\mathrm{Re}(s) > 0$. -/
theorem IsAdmissible.eval_ne_zero_of_re_pos {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ}
    (hs : 0 < s.re) : g.eval s ≠ 0 := by
  rw [eval_def]
  refine mul_ne_zero (by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne')]
    exact Complex.exp_ne_zero _) fun hz ↦ ?_
  obtain ⟨p, hp, h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact Complex.Gamma_ne_zero_of_re_pos (by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)) h0

/-- Explicit formula for `conjEval` when `0 < g.conductor`:
$\overline{\gamma(\overline{s})} = Q^s \prod_{(\lambda, \mu)} \Gamma(\lambda s + \overline{\mu})$.
-/
theorem conjEval_eq_eval {g : GammaFactor} (hc : 0 < g.conductor) (s : ℂ) : g.conjEval s =
    (g.conductor : ℂ) ^ s * (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s +
      starRingEnd ℂ p.2)).prod := by
  rw [conjEval_def, eval_def, map_mul, map_multiset_prod, Multiset.map_map]; congr 1
  · have hcp := Complex.cpow_conj (g.conductor : ℂ) (starRingEnd ℂ s)
      (by simp [Complex.arg_ofReal_of_nonneg hc.le, Real.pi_pos.ne])
    rw [Complex.conj_conj, Complex.conj_ofReal] at hcp; exact hcp.symm
  · refine congrArg Multiset.prod (Multiset.map_congr rfl fun p _ ↦ ?_)
    rw [Function.comp_apply, ← Complex.Gamma_conj]; simp

/-- Nonvanishing of `g.conjEval` on $\mathrm{Re}(s) > 0$ for an admissible Gamma factor. -/
theorem IsAdmissible.conjEval_ne_zero_of_re_pos {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ}
    (hs : 0 < s.re) : g.conjEval s ≠ 0 := by
  rw [conjEval_def]; exact (map_ne_zero (starRingEnd ℂ)).mpr (hg.eval_ne_zero_of_re_pos (by simpa))

/-- Complex differentiability of an admissible Gamma factor on $\mathrm{Re}(s) > 0$. -/
theorem IsAdmissible.differentiableOn_eval_re_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    DifferentiableOn ℂ g.eval {s : ℂ | 0 < s.re} := by
  rw [show g.eval = fun s : ℂ ↦ (g.conductor : ℂ) ^ s * (g.factors.map fun p ↦
      Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod from funext g.eval_def]
  have hQ : Differentiable ℂ fun s : ℂ ↦ (g.conductor : ℂ) ^ s := by
    rw [show (fun s : ℂ ↦ (g.conductor : ℂ) ^ s) = fun s ↦ Complex.exp (Complex.log
      (g.conductor : ℂ) * s) from funext (Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne'))]; fun_prop
  refine hQ.differentiableOn.mul (DifferentiableOn.fun_multisetProd fun p hp s hs ↦ ?_)
  have hre : 0 < ((p.1 : ℂ) * s + p.2).re := by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)
  have hne : ∀ m : ℕ, (p.1 : ℂ) * s + p.2 ≠ -(m : ℂ) := fun m hm ↦ by
    have hrem := congr_arg Complex.re hm; rw [Complex.neg_re, Complex.natCast_re] at hrem; linarith
  exact ((Complex.differentiableAt_Gamma _ hne).comp s ((differentiableAt_id.const_mul
    (p.1 : ℂ)).add_const p.2)).differentiableWithinAt

/-- Complex differentiability of `g.conjEval` on $\mathrm{Re}(s) > 0$ for an admissible `g`. -/
theorem IsAdmissible.differentiableOn_conjEval_re_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    DifferentiableOn ℂ g.conjEval {s : ℂ | 0 < s.re} := by
  let g' : GammaFactor := { omega := g.omega, conductor := g.conductor
                            factors := g.factors.map fun p ↦ (p.1, starRingEnd ℂ p.2) }
  have hg' : g'.IsAdmissible := ⟨hg.norm_omega, hg.conductor_pos, fun q hq ↦
    let ⟨p, hp, h⟩ := Multiset.mem_map.mp hq; h ▸ by simpa using hg.2.2 p hp⟩
  rw [show g.conjEval = g'.eval from funext fun s ↦ by
    rw [conjEval_eq_eval hg.conductor_pos, eval_def]; simp [g', Multiset.map_map]]
  exact hg'.differentiableOn_eval_re_pos

/-- Product formula for the total reciprocal `(g.eval s)⁻¹` on all of $\mathbb{C}$. -/
theorem inv_eval_eq_prod (g : GammaFactor) (s : ℂ) : (g.eval s)⁻¹ = (g.conductor : ℂ) ^ (-s) *
    (g.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod := by
  rw [eval_def, mul_inv, Complex.cpow_neg, Multiset.prod_map_inv]

/-- Entirety of the total reciprocal `s ↦ (g.eval s)⁻¹` when `0 < g.conductor`. -/
theorem differentiable_inv_eval {g : GammaFactor} (hc : 0 < g.conductor) :
    Differentiable ℂ (fun s ↦ (g.eval s)⁻¹) := by
  rw [show (fun s ↦ (g.eval s)⁻¹) = fun s ↦ (g.conductor : ℂ) ^ (-s) * (g.factors.map fun p ↦
    (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod from funext (inv_eval_eq_prod g)]
  have hQ : Differentiable ℂ fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s) := by
    rw [show (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) = fun s ↦ Complex.exp (Complex.log
      (g.conductor : ℂ) * (-s)) from funext fun s ↦ Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hc.ne') _]; fun_prop
  exact hQ.mul (Differentiable.fun_multisetProd fun p _ ↦
    Complex.differentiable_one_div_Gamma.comp ((differentiable_id.const_mul (p.1 : ℂ)).add_const _))

/-- Entirety of the total reciprocal `s ↦ (g.conjEval s)⁻¹` when `0 < g.conductor`. -/
theorem differentiable_inv_conjEval {g : GammaFactor} (hc : 0 < g.conductor) :
    Differentiable ℂ (fun s ↦ (g.conjEval s)⁻¹) := by
  rw [show (fun s ↦ (g.conjEval s)⁻¹) = starRingEnd ℂ ∘ (fun s ↦ (g.eval s)⁻¹) ∘ starRingEnd ℂ
    from by ext s; simp [conjEval_def]]
  exact fun s ↦ differentiableAt_conj_conj_iff.mpr (differentiable_inv_eval hc (starRingEnd ℂ s))

/-- Nonvanishing $\omega^* \ne 0$ when $\omega \ne 0$ and every scale is positive. -/
theorem invRootNumber_ne_zero {g : GammaFactor} (hω : g.omega ≠ 0)
    (hscale : ∀ p ∈ g.factors, 0 < p.1) : g.invRootNumber ≠ 0 := by
  rw [invRootNumber_def]
  refine mul_ne_zero hω fun hz ↦ ?_
  obtain ⟨p, hp, h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hscale p hp).ne')] at h0
  exact Complex.exp_ne_zero _ h0

/-- Nonvanishing $\omega^* \ne 0$ for an admissible Gamma factor. -/
theorem IsAdmissible.invRootNumber_ne_zero {g : GammaFactor} (hg : g.IsAdmissible) :
    g.invRootNumber ≠ 0 :=
  GammaFactor.invRootNumber_ne_zero hg.omega_ne_zero fun _ hp ↦ hg.scale_pos hp

/-- Positive degree forces a nonempty factor multiset. -/
theorem factors_nonempty_of_degree_pos {g : GammaFactor} (hd : 0 < g.degree) : g.factors ≠ 0 :=
  fun h0 ↦ by simp [degree_def, h0] at hd

/-- Positivity of `degree` for an admissible Gamma factor holds iff `factors ≠ 0`. -/
theorem IsAdmissible.degree_pos_iff {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.degree ↔ g.factors ≠ 0 := by
  refine ⟨factors_nonempty_of_degree_pos, fun hne ↦ ?_⟩
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  have hsum : p.1 ≤ (g.factors.map (·.1)).sum := Multiset.single_le_sum (fun _ hx ↦
    let ⟨_, hq, h⟩ := Multiset.mem_map.mp hx; h ▸ (hg.scale_pos hq).le) _
    (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [degree_def]; linarith [hg.scale_pos hp]

/-- Positive degree implies `factors ≠ 0` for an admissible Gamma factor. -/
theorem IsAdmissible.factors_nonempty {g : GammaFactor} (hg : g.IsAdmissible)
    (hd : 0 < g.degree) : g.factors ≠ 0 := hg.degree_pos_iff.mp hd

/-- Upper shift ratio $\tau = \max_{(\lambda, \mu)} \mathrm{Im}(\mu)/\lambda$ ($0$ if empty). -/
noncomputable def tauInvariant (g : GammaFactor) : ℝ :=
  let s := (g.factors.map fun p ↦ p.2.im / p.1).toFinset
  if h : s.Nonempty then s.sup' h id else 0

theorem tauInvariant_def (g : GammaFactor) : g.tauInvariant =
    let s := (g.factors.map fun p ↦ p.2.im / p.1).toFinset
    if h : s.Nonempty then s.sup' h id else 0 := by rfl

/-- Each shift ratio $\mathrm{Im}(\mu)/\lambda$ is bounded above by `g.tauInvariant`. -/
theorem shift_im_div_scale_le_tauInvariant {g : GammaFactor} {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : p.2.im / p.1 ≤ g.tauInvariant := by
  rw [tauInvariant_def]; dsimp only
  have hm : p.2.im / p.1 ∈ (g.factors.map fun q ↦ q.2.im / q.1).toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
  split_ifs with h; exacts [Finset.le_sup' id hm, absurd ⟨_, hm⟩ h]

/-- Maximal absolute shift ratio $|\tau| = \max_{(\lambda, \mu)} |\mathrm{Im}(\mu)|/\lambda$
($0$ if empty). -/
noncomputable def absTauInvariant (g : GammaFactor) : ℝ :=
  let s := (g.factors.map fun p ↦ |p.2.im| / p.1).toFinset
  if h : s.Nonempty then s.sup' h id else 0

theorem absTauInvariant_def (g : GammaFactor) : g.absTauInvariant =
    let s := (g.factors.map fun p ↦ |p.2.im| / p.1).toFinset
    if h : s.Nonempty then s.sup' h id else 0 := by rfl

/-- Each absolute shift ratio $|\mathrm{Im}(\mu)|/\lambda$ is bounded above by `g.absTauInvariant`.
-/
theorem abs_shift_im_div_scale_le_absTauInvariant {g : GammaFactor} {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : |p.2.im| / p.1 ≤ g.absTauInvariant := by
  rw [absTauInvariant_def]; dsimp only
  have hm : |p.2.im| / p.1 ∈ (g.factors.map fun q ↦ |q.2.im| / q.1).toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
  split_ifs with h; exacts [Finset.le_sup' id hm, absurd ⟨_, hm⟩ h]

/-- Nonnegativity of `absTauInvariant` when all scales are positive. -/
theorem absTauInvariant_nonneg {g : GammaFactor} (hscale : ∀ p ∈ g.factors, 0 < p.1) :
    0 ≤ g.absTauInvariant := by
  by_cases h : g.factors = 0
  · simp [absTauInvariant_def, h]
  · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
    exact (div_nonneg (abs_nonneg _) (hscale p hp).le).trans
      (abs_shift_im_div_scale_le_absTauInvariant hp)

/-- Nonnegativity of `absTauInvariant` for an admissible Gamma factor. -/
theorem IsAdmissible.absTauInvariant_nonneg {g : GammaFactor} (hg : g.IsAdmissible) :
    0 ≤ g.absTauInvariant := GammaFactor.absTauInvariant_nonneg fun _ hp ↦ hg.scale_pos hp

/-- Bound $|\mathrm{Im}(\mu)| \le \lambda |\tau|$ for every factor $(\lambda, \mu)$. -/
theorem abs_shift_im_le_scale_mul_absTauInvariant {g : GammaFactor}
    (hscale : ∀ p ∈ g.factors, 0 < p.1) {p : ℝ × ℂ} (hp : p ∈ g.factors) :
    |p.2.im| ≤ p.1 * g.absTauInvariant := by
  rw [mul_comm, ← div_le_iff₀ (hscale p hp)]; exact abs_shift_im_div_scale_le_absTauInvariant hp

/-- Bound $|\mathrm{Im}(\mu)| \le \lambda |\tau|$ for an admissible Gamma factor. -/
theorem IsAdmissible.abs_shift_im_le_scale_mul_absTauInvariant {g : GammaFactor}
    (hg : g.IsAdmissible) {p : ℝ × ℂ} (hp : p ∈ g.factors) :
    |p.2.im| ≤ p.1 * g.absTauInvariant :=
  GammaFactor.abs_shift_im_le_scale_mul_absTauInvariant (fun _ hq ↦ hg.scale_pos hq) hp

/-- Real shift invariant $\eta = \mathrm{Re}(H_1) = 2 \sum_{(\lambda, \mu)} (\mathrm{Re}(\mu) -
1/2)$. -/
noncomputable def etaInvariant (g : GammaFactor) : ℝ := (g.hInvariant 1).re

theorem etaInvariant_def (g : GammaFactor) : g.etaInvariant = (g.hInvariant 1).re := by rfl

/-- Internal shift $\theta = \mathrm{Im}(H_1) / d$. -/
noncomputable def internalShift (g : GammaFactor) : ℝ := (g.hInvariant 1).im / g.degree

theorem internalShift_def (g : GammaFactor) :
    g.internalShift = (g.hInvariant 1).im / g.degree := by rfl

/-- Product $d \cdot \theta = 2 \sum_{(\lambda, \mu)} \mathrm{Im}(\mu)$ when $d \ne 0$. -/
theorem degree_mul_internalShift {g : GammaFactor} (hd : g.degree ≠ 0) :
    g.degree * g.internalShift = 2 * (g.factors.map fun p ↦ p.2.im).sum := by
  rw [internalShift_def, mul_div_cancel₀ _ hd, hInvariant_one]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  congr 1; generalize g.factors = m
  induction m using Multiset.induction_on with | empty => simp | cons _ _ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im,
      Multiset.map_cons, Multiset.sum_cons, ih]; simp

/-- Decomposition $H_1 = \eta + i \theta d$ when $d \ne 0$. -/
theorem hInvariant_one_eq_eta_add_I_mul_shift {g : GammaFactor} (hd : g.degree ≠ 0) :
    g.hInvariant 1 = (g.etaInvariant : ℂ) + Complex.I * (g.internalShift : ℂ) * (g.degree : ℂ) := by
  have him : g.internalShift * g.degree = (g.hInvariant 1).im := div_mul_cancel₀ _ hd
  rw [← Complex.re_add_im (g.hInvariant 1), ← etaInvariant_def, ← him]; push_cast; ring

/-- Trigonometric factor $S(s) = 2^r \prod_{(\lambda, \mu)} \sin(\pi(\lambda s + \mu))$. -/
noncomputable def sineFactor (g : GammaFactor) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ g.factors.card *
    (g.factors.map fun p ↦ Complex.sin (Real.pi * ((p.1 : ℂ) * s + p.2))).prod

theorem sineFactor_def (g : GammaFactor) (s : ℂ) : g.sineFactor s = (2 : ℂ) ^ g.factors.card *
    (g.factors.map fun p ↦ Complex.sin (Real.pi * ((p.1 : ℂ) * s + p.2))).prod := by rfl

/-- Entirety of the trigonometric factor `g.sineFactor`. -/
theorem differentiable_sineFactor (g : GammaFactor) : Differentiable ℂ g.sineFactor := by
  rw [funext g.sineFactor_def]
  exact Differentiable.const_mul (Differentiable.fun_multisetProd fun p _ ↦ by fun_prop) _

/-- Asymmetric Gamma factor
$G^{\mathrm{asym}}(s) = (2\pi)^{-r} \bigl(\prod \lambda^{2i\mathrm{Im}(\mu)}\bigr)
Q^{1 - 2s} \prod \Gamma(\lambda(1 - s) + \overline{\mu})\,\Gamma(1 - \lambda s - \mu)$. -/
noncomputable def asymmetricGammaFactor (g : GammaFactor) (s : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-(g.factors.card : ℤ)) *
    (g.factors.map fun p ↦ (p.1 : ℂ) ^ (2 * Complex.I * (p.2.im : ℂ))).prod *
    (g.conductor : ℂ) ^ (1 - 2 * s) * (g.factors.map fun p ↦
      Complex.Gamma ((p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2) *
        Complex.Gamma (1 - (p.1 : ℂ) * s - p.2)).prod

theorem asymmetricGammaFactor_def (g : GammaFactor) (s : ℂ) : g.asymmetricGammaFactor s =
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(g.factors.card : ℤ)) *
      (g.factors.map fun p ↦ (p.1 : ℂ) ^ (2 * Complex.I * (p.2.im : ℂ))).prod *
      (g.conductor : ℂ) ^ (1 - 2 * s) * (g.factors.map fun p ↦
        Complex.Gamma ((p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2) *
          Complex.Gamma (1 - (p.1 : ℂ) * s - p.2)).prod := by rfl

/-- Holomorphy of `g.asymmetricGammaFactor` at points avoiding Gamma poles. -/
theorem differentiableAt_asymmetricGammaFactor {g : GammaFactor} (hQ : 0 < g.conductor)
    {s : ℂ} (hpole : ∀ p ∈ g.factors, ∀ k : ℕ,
      (p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2 ≠ -(k : ℂ) ∧
        1 - (p.1 : ℂ) * s - p.2 ≠ -(k : ℂ)) :
    DifferentiableAt ℂ g.asymmetricGammaFactor s := by
  have hdQ : DifferentiableAt ℂ (fun z : ℂ ↦ (g.conductor : ℂ) ^ (1 - 2 * z)) s := by
    rw [funext fun z ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hQ.ne')
      (1 - 2 * z)]; fun_prop
  rw [funext g.asymmetricGammaFactor_def]
  exact ((differentiableAt_const _).mul hdQ).mul (DifferentiableAt.fun_multisetProd fun p hp ↦
    ((Complex.differentiableAt_Gamma _ fun k ↦ (hpole p hp k).1).comp s (by fun_prop)).mul
      ((Complex.differentiableAt_Gamma _ fun k ↦ (hpole p hp k).2).comp s (by fun_prop)))

/-- Holomorphy of `g.asymmetricGammaFactor` whenever every $\lambda s + \mu$ has nonzero imaginary
part. -/
theorem differentiableAt_asymmetricGammaFactor_of_im_ne_zero {g : GammaFactor}
    (hQ : 0 < g.conductor) {s : ℂ} (him : ∀ p ∈ g.factors, ((p.1 : ℂ) * s + p.2).im ≠ 0) :
    DifferentiableAt ℂ g.asymmetricGammaFactor s :=
  differentiableAt_asymmetricGammaFactor hQ fun p hp k ↦
    ⟨fun h1 ↦ him p hp (by have hc := congr_arg Complex.im h1; simp at hc ⊢; linarith),
     fun h2 ↦ him p hp (by have hc := congr_arg Complex.im h2; simp at hc ⊢; linarith)⟩

/-- Candidate pole progression $s_\ell = \frac{d + 1}{2d} - \frac{\ell}{d} - i\theta$. -/
noncomputable def polePoint (g : GammaFactor) (ℓ : ℕ) : ℂ :=
  (((g.degree + 1) / (2 * g.degree) - (ℓ : ℝ) / g.degree : ℝ) : ℂ) -
    Complex.I * (g.internalShift : ℂ)

theorem polePoint_def (g : GammaFactor) (ℓ : ℕ) : g.polePoint ℓ =
    (((g.degree + 1) / (2 * g.degree) - (ℓ : ℝ) / g.degree : ℝ) : ℂ) -
      Complex.I * (g.internalShift : ℂ) := by rfl

@[simp] theorem polePoint_re (g : GammaFactor) (ℓ : ℕ) :
    (g.polePoint ℓ).re = (g.degree + 1) / (2 * g.degree) - (ℓ : ℝ) / g.degree := by
  rw [polePoint_def, Complex.sub_re, Complex.ofReal_re]; simp

@[simp] theorem polePoint_im (g : GammaFactor) (ℓ : ℕ) :
    (g.polePoint ℓ).im = -g.internalShift := by
  rw [polePoint_def, Complex.sub_im, Complex.ofReal_im]; simp

private lemma conj_ofReal_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    starRingEnd ℂ ((r : ℂ) ^ z) = (r : ℂ) ^ (starRingEnd ℂ z) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hr.le, Complex.conj_ofReal]

private lemma ofReal_cpow_add {r : ℝ} (hr : 0 < r) (z₁ z₂ : ℂ) :
    (r : ℂ) ^ (z₁ + z₂) = (r : ℂ) ^ z₁ * (r : ℂ) ^ z₂ := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hr0, mul_add, Complex.exp_add]

private lemma multiset_prod_map_mul {ι : Type*} (m : Multiset ι) (f g : ι → ℂ) :
    (m.map f).prod * (m.map g).prod = (m.map fun x ↦ f x * g x).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]; linear_combination (f a * g a) * ih

private lemma sin_mul_Gamma_mul_Gamma_one_sub {w : ℂ} (hw : ∀ k : ℤ, w ≠ (k : ℂ)) :
    Complex.sin (Real.pi * w) * (Complex.Gamma w * Complex.Gamma (1 - w)) = Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : Complex.sin (Real.pi * w) ≠ 0 := fun h0 ↦
    let ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    hw k (mul_left_cancel₀ hpi (by linear_combination hk))
  rw [Complex.Gamma_mul_Gamma_one_sub]; exact mul_div_cancel₀ _ hne

private lemma arch_bridge {g : GammaFactor} (hQ : 0 < g.conductor)
    (hscale : ∀ p ∈ g.factors, 0 < p.1) {s : ℂ}
    (hnoInt : ∀ p ∈ g.factors, ∀ k : ℤ, (p.1 : ℂ) * s + p.2 ≠ k) :
    (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-2 * Complex.I * (p.2.im : ℂ))).prod *
      g.sineFactor s * g.asymmetricGammaFactor s * g.eval s = g.conjEval (1 - s) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sineFactor_def, asymmetricGammaFactor_def, conjEval_eq_eval hQ, eval_def]
  set P_neg := (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-2 * Complex.I * (p.2.im : ℂ))).prod
  set P_pos := (g.factors.map fun p ↦ (p.1 : ℂ) ^ (2 * Complex.I * (p.2.im : ℂ))).prod
  set P_sin := (g.factors.map fun p ↦ Complex.sin (Real.pi * ((p.1 : ℂ) * s + p.2))).prod
  set P_asym := (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2) *
    Complex.Gamma (1 - (p.1 : ℂ) * s - p.2)).prod
  set P_gam := (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod
  set P_refl := (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2)).prod
  set c2pi : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ (-(g.factors.card : ℤ))
  have hsc : P_neg * P_pos = 1 := by
    dsimp [P_neg, P_pos]; rw [multiset_prod_map_mul]
    exact Multiset.prod_eq_one fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
      rw [← ofReal_cpow_add (hscale p hp),
        show -2 * Complex.I * (p.2.im : ℂ) + 2 * Complex.I * (p.2.im : ℂ) = 0 by ring,
        Complex.cpow_zero]
  have hQ_comb : (g.conductor : ℂ) ^ (1 - 2 * s) * (g.conductor : ℂ) ^ s =
      (g.conductor : ℂ) ^ (1 - s) := by rw [← ofReal_cpow_add hQ]; congr 1; ring
  have hG_prod : P_sin * P_asym * P_gam = (Real.pi : ℂ) ^ g.factors.card * P_refl := by
    dsimp [P_sin, P_asym, P_gam, P_refl]
    rw [multiset_prod_map_mul, multiset_prod_map_mul, show (Real.pi : ℂ) ^ g.factors.card *
      P_refl = (g.factors.map fun _ ↦ (Real.pi : ℂ)).prod * P_refl by simp, multiset_prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun p hp ↦ ?_)
    set u : ℂ := (p.1 : ℂ) * s + p.2
    set v : ℂ := (p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2
    rw [show 1 - (p.1 : ℂ) * s - p.2 = 1 - u by dsimp [u]; ring,
      show Complex.sin (Real.pi * u) * (Complex.Gamma v * Complex.Gamma (1 - u)) *
        Complex.Gamma u = (Complex.sin (Real.pi * u) * (Complex.Gamma u * Complex.Gamma (1 - u))) *
        Complex.Gamma v by ring, sin_mul_Gamma_mul_Gamma_one_sub (hnoInt p hp)]
  have h2pi : (2 : ℂ) ^ g.factors.card * c2pi * (Real.pi : ℂ) ^ g.factors.card = 1 := by
    dsimp [c2pi]; rw [zpow_neg, zpow_natCast,
      show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; rfl, mul_pow]
    field_simp [pow_ne_zero g.factors.card two_ne_zero, pow_ne_zero g.factors.card hpi]
  linear_combination (2 : ℂ) ^ g.factors.card * c2pi * (P_sin * P_asym * P_gam) *
    (g.conductor : ℂ) ^ (1 - 2 * s) * (g.conductor : ℂ) ^ s * hsc +
    (2 : ℂ) ^ g.factors.card * c2pi * (g.conductor : ℂ) ^ (1 - 2 * s) * (g.conductor : ℂ) ^ s *
    hG_prod + (2 : ℂ) ^ g.factors.card * c2pi * (Real.pi : ℂ) ^ g.factors.card * P_refl * hQ_comb +
    (g.conductor : ℂ) ^ (1 - s) * P_refl * h2pi

private lemma eval_ne_zero_of_no_int {g : GammaFactor} (hQ : 0 < g.conductor) {s : ℂ}
    (hnoInt : ∀ p ∈ g.factors, ∀ k : ℤ, (p.1 : ℂ) * s + p.2 ≠ k) : g.eval s ≠ 0 := by
  rw [eval_def]; refine mul_ne_zero ?_ fun hz ↦ ?_
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hQ.ne')]
    exact Complex.exp_ne_zero _
  · obtain ⟨p, hp, h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    have hr := sin_mul_Gamma_mul_Gamma_one_sub (hnoInt p hp)
    rw [h0, zero_mul, mul_zero] at hr; exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hr.symm)

/-- **Involution identity** for $S(s)\,G^{\mathrm{asym}}(s)$. -/
theorem sineFactor_mul_asymmetricGammaFactor_refl {g : GammaFactor} (hQ : 0 < g.conductor)
    (hscale : ∀ p ∈ g.factors, 0 < p.1) {s : ℂ}
    (hnoInt : ∀ p ∈ g.factors, ∀ k : ℤ, (p.1 : ℂ) * s + p.2 ≠ k)
    (hnoInt_refl : ∀ p ∈ g.factors, ∀ k : ℤ, (p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2 ≠ k) :
    g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (g.sineFactor (1 - starRingEnd ℂ s)) *
      starRingEnd ℂ (g.asymmetricGammaFactor (1 - starRingEnd ℂ s)) = 1 := by
  have h1 := arch_bridge hQ hscale hnoInt
  have h2 := congr_arg (starRingEnd ℂ) (arch_bridge hQ hscale (s := 1 - starRingEnd ℂ s)
    fun p hp k hk ↦ hnoInt_refl p hp k (by simpa using congr_arg (starRingEnd ℂ) hk))
  set P := (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-2 * Complex.I * (p.2.im : ℂ))).prod
  have hP : P * starRingEnd ℂ P = 1 := by
    dsimp [P]; rw [map_multiset_prod, Multiset.map_map, multiset_prod_map_mul]
    exact Multiset.prod_eq_one fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx; dsimp only [Function.comp_apply]
      rw [conj_ofReal_cpow (hscale p hp), ← ofReal_cpow_add (hscale p hp),
        show -2 * Complex.I * (p.2.im : ℂ) +
          starRingEnd ℂ (-2 * Complex.I * (p.2.im : ℂ)) = 0 by simp [map_ofNat],
        Complex.cpow_zero]
  simp only [conjEval_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1 h2
  have h2' : starRingEnd ℂ P * starRingEnd ℂ (g.sineFactor (1 - starRingEnd ℂ s)) *
      starRingEnd ℂ (g.asymmetricGammaFactor (1 - starRingEnd ℂ s)) *
      starRingEnd ℂ (g.eval (1 - starRingEnd ℂ s)) = g.eval s := by simpa [conj_conj] using h2
  have h1' : P * g.sineFactor s * g.asymmetricGammaFactor s * g.eval s =
      starRingEnd ℂ (g.eval (1 - starRingEnd ℂ s)) := by simpa using h1
  refine mul_right_cancel₀ (eval_ne_zero_of_no_int hQ hnoInt) ?_
  calc g.sineFactor s * g.asymmetricGammaFactor s *
          starRingEnd ℂ (g.sineFactor (1 - starRingEnd ℂ s)) *
          starRingEnd ℂ (g.asymmetricGammaFactor (1 - starRingEnd ℂ s)) * g.eval s
      = (P * starRingEnd ℂ P) * (g.sineFactor s * g.asymmetricGammaFactor s *
          starRingEnd ℂ (g.sineFactor (1 - starRingEnd ℂ s)) *
          starRingEnd ℂ (g.asymmetricGammaFactor (1 - starRingEnd ℂ s)) * g.eval s) := by
        rw [hP, one_mul]
    _ = starRingEnd ℂ P * starRingEnd ℂ (g.sineFactor (1 - starRingEnd ℂ s)) *
          starRingEnd ℂ (g.asymmetricGammaFactor (1 - starRingEnd ℂ s)) *
          (P * g.sineFactor s * g.asymmetricGammaFactor s * g.eval s) := by ring
    _ = 1 * g.eval s := by rw [h1', h2', one_mul]

/-- **Involution identity** for $S(s)\,G^{\mathrm{asym}}(s)$ whenever every $\lambda s + \mu$ has
nonzero imaginary part. -/
theorem sineFactor_mul_asymmetricGammaFactor_refl_of_im_ne_zero {g : GammaFactor}
    (hQ : 0 < g.conductor) (hscale : ∀ p ∈ g.factors, 0 < p.1) {s : ℂ}
    (him : ∀ p ∈ g.factors, ((p.1 : ℂ) * s + p.2).im ≠ 0) :
    g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (g.sineFactor (1 - starRingEnd ℂ s)) *
      starRingEnd ℂ (g.asymmetricGammaFactor (1 - starRingEnd ℂ s)) = 1 :=
  sineFactor_mul_asymmetricGammaFactor_refl hQ hscale
    (fun p hp k hk ↦ him p hp (by rw [hk]; simp))
    (fun p hp k hk ↦ him p hp (by have hc := congr_arg Complex.im hk; simp at hc ⊢; linarith))

end GammaFactor

/-! ### 2. Functional Equation, `ExtendedSelbergFunction`, and Bridges -/

/-- The strip functional equation for $F : \mathbb{C} \to \mathbb{C}$ with respect to a Gamma
factor $g$: for all $0 < \mathrm{Re}(s) < 1$,
$\gamma(s) F(s) = \omega\,\overline{\gamma}(1 - s)\,\overline{F(1 - \overline{s})}$. -/
def HasFunctionalEquation (F : ℂ → ℂ) (g : GammaFactor) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    g.eval s * F s = g.omega * g.conjEval (1 - s) * starRingEnd ℂ (F (1 - starRingEnd ℂ s))

theorem hasFunctionalEquation_def (F : ℂ → ℂ) (g : GammaFactor) : HasFunctionalEquation F g ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 → g.eval s * F s = g.omega * g.conjEval (1 - s) *
      starRingEnd ℂ (F (1 - starRingEnd ℂ s)) := Iff.rfl

@[simp, grind =] theorem hasFunctionalEquation_iff (F : ℂ → ℂ) (g : GammaFactor) :
    HasFunctionalEquation F g ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 →
      g.eval s * F s = g.omega * g.conjEval (1 - s) * starRingEnd ℂ (F (1 - starRingEnd ℂ s)) :=
  Iff.rfl

/-- An element of the extended Selberg class $\mathcal{S}^\sharp$ carrying Dirichlet coefficients
$a_F(n)$, meromorphic values $F(s)$, and pole order $m_F$ at $s = 1$. -/
@[ext] structure ExtendedSelbergFunction where
  /-- Dirichlet series coefficients $a_F(n)$. -/ coeff : ℕ → ℂ
  /-- Meromorphic $L$-function values $F(s)$. -/ funVal : ℂ → ℂ
  /-- Order $m_F$ of the pole of $F$ at $s = 1$. -/ poleOrder : ℕ

namespace ExtendedSelbergFunction

/-- The desingularized pole-cleared product $(z - 1)^{m_F} F(z)$. -/
noncomputable def poleCleared (F : ExtendedSelbergFunction) (s : ℂ) : ℂ :=
  desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s

theorem poleCleared_def (F : ExtendedSelbergFunction) (s : ℂ) : F.poleCleared s =
    desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s := by rfl

/-- The desingularized entire completion $\xi_{F, g}(s)$ relative to a Gamma factor $g$. -/
noncomputable def xiFunction (F : ExtendedSelbergFunction) (g : GammaFactor) (s : ℂ) : ℂ :=
  desingularizedEval (fun z ↦ z ^ F.poleOrder * (z - 1) ^ F.poleOrder * (g.eval z * F.funVal z)) s

theorem xiFunction_def (F : ExtendedSelbergFunction) (g : GammaFactor) (s : ℂ) : F.xiFunction g s =
    desingularizedEval (fun z ↦ z ^ F.poleOrder * (z - 1) ^ F.poleOrder *
      (g.eval z * F.funVal z)) s := by rfl

/-- Axioms characterizing membership in the extended Selberg class $\mathcal{S}^\sharp$. -/
structure IsExtendedSelbergClass (F : ExtendedSelbergFunction) : Prop where
  /-- Absolute convergence of the Dirichlet series on $\mathrm{Re}(s) > 1$. -/
  dirichlet_summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable F.coeff s
  /-- Agreement of the Dirichlet series with $F(s)$ on $\mathrm{Re}(s) > 1$. -/
  dirichlet_eq : ∀ s : ℂ, 1 < s.re → LSeries F.coeff s = F.funVal s
  /-- Nonvanishing witness on $\mathrm{Re}(s) > 1$. -/
  exists_ne_zero : ∃ s : ℂ, 1 < s.re ∧ F.funVal s ≠ 0
  /-- Analyticity of $F$ away from $s = 1$. -/
  differentiableOn : DifferentiableOn ℂ F.funVal {1}ᶜ
  /-- Analytic continuation: the desingularized product $(z - 1)^{m_F} F(z)$ is entire. -/
  analyticContinuation : Differentiable ℂ F.poleCleared
  /-- Minimality of $m_F$: $\|(z - 1)^m F(z)\| \to +\infty$ along `𝓝[≠] 1` for every $m < m_F$. -/
  poleOrder_minimal : ∀ m < F.poleOrder,
    Tendsto (fun z ↦ ‖(z - 1) ^ m * F.funVal z‖) (𝓝[≠] 1) atTop
  /-- Existence of an admissible Gamma factor giving a functional equation and finite-order
  completion. -/
  exists_gammaFactor : ∃ g : GammaFactor, g.IsAdmissible ∧ HasFunctionalEquation F.funVal g ∧
    TauCeti.IsFiniteOrder (F.xiFunction g)

/-- Hyperbolic spectrum $\mathrm{Spec}_{F, g} = \{d (n / q)^{1/d} \mid n \ge 1, a_F(n) \ne 0\}$. -/
noncomputable def spectrum (F : ExtendedSelbergFunction) (g : GammaFactor) : Set ℝ :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0 ∧
    x = g.degree * ((n : ℝ) / g.structuralConductor) ^ (1 / g.degree)}

theorem spectrum_def (F : ExtendedSelbergFunction) (g : GammaFactor) : F.spectrum g =
    {x | ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0 ∧
      x = g.degree * ((n : ℝ) / g.structuralConductor) ^ (1 / g.degree)} := by rfl

theorem mem_spectrum_iff {F : ExtendedSelbergFunction} {g : GammaFactor} {x : ℝ} :
    x ∈ F.spectrum g ↔ ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0 ∧
      x = g.degree * ((n : ℝ) / g.structuralConductor) ^ (1 / g.degree) := Iff.rfl

namespace IsExtendedSelbergClass

variable {F : ExtendedSelbergFunction}

/-- Every element of $\mathcal{S}^\sharp$ has a nonzero Dirichlet coefficient $a_F(n)$ for some
$n \ge 1$. -/
theorem coeff_ne_zero (hF : F.IsExtendedSelbergClass) : ∃ n : ℕ, 1 ≤ n ∧ F.coeff n ≠ 0 := by
  obtain ⟨s, hs, hFs⟩ := hF.exists_ne_zero
  by_contra h; push Not at h
  have ht : LSeries.term F.coeff s = 0 := funext fun n ↦ by
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp [LSeries.term, hn, h n (Nat.pos_of_ne_zero hn)]
  exact hFs (by simp [← hF.dirichlet_eq s hs, LSeries, ht])

/-- Nonemptiness of the hyperbolic spectrum for $F \in \mathcal{S}^\sharp$. -/
theorem spectrum_nonempty (hF : F.IsExtendedSelbergClass) (g : GammaFactor) :
    (F.spectrum g).Nonempty :=
  let ⟨n, hn1, hnc⟩ := hF.coeff_ne_zero; ⟨_, mem_spectrum_iff.mpr ⟨n, hn1, hnc, rfl⟩⟩

/-- Quadratic coefficient bound $|a_F(n)| \le C n^2$ from absolute convergence on
$\mathrm{Re}(s) > 1$. -/
theorem exists_coeff_bound_sq (hF : F.IsExtendedSelbergClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖F.coeff n‖ ≤ C * (n : ℝ) ^ 2 := by
  have hsum := (hF.dirichlet_summable 2 (by norm_num)).norm
  refine ⟨(∑' k : ℕ, ‖LSeries.term F.coeff 2 k‖) + 1, by positivity, fun n hn ↦ ?_⟩
  have hle := (hsum.le_tsum n fun _ _ ↦ norm_nonneg _).trans (le_add_of_nonneg_right zero_le_one)
  simp only [LSeries.term, show n ≠ 0 by omega, ↓reduceIte, norm_div] at hle
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, norm_pow,
    Complex.norm_natCast] at hle
  exact (div_le_iff₀ (by positivity)).mp hle

/-- Uniform boundedness of $F(s)$ on any right half-plane $\mathrm{Re}(s) \ge \sigma_0 > 1$. -/
theorem norm_funVal_le_of_re_ge (hF : F.IsExtendedSelbergClass) {σ₀ : ℝ} (hσ₀ : 1 < σ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖F.funVal s‖ ≤ C := by
  have hsum₀ := (hF.dirichlet_summable (σ₀ : ℂ) (by simpa using hσ₀)).norm
  refine ⟨∑' n, ‖LSeries.term F.coeff (σ₀ : ℂ) n‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun s hs ↦ ?_⟩
  have hs1 : 1 < s.re := hσ₀.trans_le hs
  have hsum_s := (hF.dirichlet_summable s hs1).norm
  rw [← hF.dirichlet_eq s hs1, LSeries]
  exact (norm_tsum_le_tsum_norm hsum_s).trans
    (hsum_s.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re F.coeff (by simpa using hs) n)
      hsum₀)

end IsExtendedSelbergClass

end ExtendedSelbergFunction

/-! ### 3. Analytic Continuation, Asymmetric Functional Equation, and Vertical-Strip Growth -/

/-- Analytic continuation of `HasFunctionalEquation` from the open strip $0 < \mathrm{Re}(s) < 1$
to $\mathbb{C} \setminus \{0, 1\}$ in reciprocal form. -/
theorem HasFunctionalEquation.inv_conjEval_mul_eq {F : ℂ → ℂ} {g : GammaFactor}
    (hfe : HasFunctionalEquation F g) (hdiff : DifferentiableOn ℂ F {1}ᶜ)
    (hg : g.IsAdmissible) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (g.conjEval (1 - s))⁻¹ * F s =
      g.omega * (g.eval s)⁻¹ * starRingEnd ℂ (F (1 - starRingEnd ℂ s)) := by
  let U : Set ℂ := {(0 : ℂ), 1}ᶜ
  let lhs : ℂ → ℂ := fun z ↦ (g.conjEval (1 - z))⁻¹ * F z
  let rhs : ℂ → ℂ := fun z ↦ g.omega * (g.eval z)⁻¹ * starRingEnd ℂ (F (1 - starRingEnd ℂ z))
  have hU_open : IsOpen U := (Set.Finite.isClosed (by simp)).isOpen_compl
  have hU_conn : IsPreconnected U :=
    ((Set.to_countable {(0 : ℂ), 1}).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hlhs_diff : DifferentiableOn ℂ lhs U := fun z hz ↦
    (((GammaFactor.differentiable_inv_conjEval hg.conductor_pos).comp
      ((differentiable_const 1).sub differentiable_id) z).differentiableWithinAt).mul
      (hdiff z (fun h ↦ hz (by simp [h])) |>.mono fun _ h h0 ↦ h (by simp [h0]))
  have hrhs_diff : DifferentiableOn ℂ rhs U := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have h1z : 1 - starRingEnd ℂ z ≠ 1 := fun h ↦ hz0 (by
      simpa using congr_arg (starRingEnd ℂ) (by linear_combination -h : starRingEnd ℂ z = 0))
    have hF_conj : DifferentiableAt ℂ (fun w ↦ starRingEnd ℂ (F (1 - starRingEnd ℂ w))) z := by
      change DifferentiableAt ℂ (starRingEnd ℂ ∘ (fun w ↦ F (1 - w)) ∘ starRingEnd ℂ) z
      exact differentiableAt_conj_conj_iff.mpr
        ((hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds h1z)).comp
          (starRingEnd ℂ z) ((differentiableAt_const 1).sub differentiableAt_id))
    exact (((differentiableAt_const g.omega).mul
      (GammaFactor.differentiable_inv_eval hg.conductor_pos z)).mul hF_conj).differentiableWithinAt
  have hhalf_mem : (1 / 2 : ℂ) ∈ U := by
    intro h; rcases Set.mem_insert_iff.mp h with h0 | h1 <;> simp_all
  have hstrip : lhs =ᶠ[𝓝 (1 / 2 : ℂ)] rhs := by
    let V : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
    have hV_open : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hV_open.mem_nhds (by simp [V]; norm_num : (1 / 2 : ℂ) ∈ V)] with z hz
    have hfe_z := (hasFunctionalEquation_def F g).mp hfe z hz.1 hz.2
    have hge : g.eval z ≠ 0 := hg.eval_ne_zero_of_re_pos hz.1
    have hgc : g.conjEval (1 - z) ≠ 0 := hg.conjEval_ne_zero_of_re_pos (by simp; linarith [hz.2])
    dsimp [lhs, rhs]
    calc (g.conjEval (1 - z))⁻¹ * F z
        = (g.conjEval (1 - z))⁻¹ * ((g.eval z)⁻¹ * (g.eval z * F z)) := by
          rw [← mul_assoc (g.eval z)⁻¹, inv_mul_cancel₀ hge, one_mul]
      _ = ((g.conjEval (1 - z))⁻¹ * g.conjEval (1 - z)) *
            (g.omega * (g.eval z)⁻¹ * starRingEnd ℂ (F (1 - starRingEnd ℂ z))) := by
          rw [hfe_z]; ring
      _ = g.omega * (g.eval z)⁻¹ * starRingEnd ℂ (F (1 - starRingEnd ℂ z)) := by
          rw [inv_mul_cancel₀ hgc, one_mul]
  exact (hlhs_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hrhs_diff.analyticOnNhd hU_open) hU_conn hhalf_mem hstrip
    (by intro h; rcases Set.mem_insert_iff.mp h with h0 | h1 <;> simp_all)

private lemma continuousAt_gammaFactor_eval_of_no_nonpos_int {g : GammaFactor}
    (hQ : 0 < g.conductor) {z : ℂ}
    (hno : ∀ p ∈ g.factors, ∀ k : ℕ, (p.1 : ℂ) * z + p.2 ≠ -(k : ℂ)) : ContinuousAt g.eval z := by
  have hcQ : ContinuousAt (fun w : ℂ ↦ (g.conductor : ℂ) ^ w) z := by
    rw [funext (Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hQ.ne'))]; fun_prop
  have hprod : ContinuousAt
      (fun w : ℂ ↦ (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * w + p.2)).prod) z :=
    (DifferentiableAt.fun_multisetProd fun p hp ↦
      (Complex.differentiableAt_Gamma _ (hno p hp)).comp z (by fun_prop)).continuousAt
  rw [show g.eval = fun w : ℂ ↦ (g.conductor : ℂ) ^ w *
      (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * w + p.2)).prod from funext g.eval_def]
  exact hcQ.mul hprod

/-- **Asymmetric functional equation** for any $F$ satisfying `HasFunctionalEquation F g` with
$F$ holomorphic on $\mathbb{C} \setminus \{1\}$ and $g$ admissible. -/
theorem HasFunctionalEquation.funVal_eq_asymmetric {F : ℂ → ℂ} {g : GammaFactor}
    (hfe : HasFunctionalEquation F g) (hdiff : DifferentiableOn ℂ F {1}ᶜ)
    (hg : g.IsAdmissible) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hpole : ∀ p ∈ g.factors, ∀ k : ℕ,
      (p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2 ≠ -(k : ℂ) ∧
        1 - (p.1 : ℂ) * s - p.2 ≠ -(k : ℂ)) :
    F s = g.invRootNumber * g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (F (1 - starRingEnd ℂ s)) := by
  let rhs : ℂ → ℂ := fun z ↦ g.invRootNumber * g.sineFactor z * g.asymmetricGammaFactor z *
    starRingEnd ℂ (F (1 - starRingEnd ℂ z))
  have h1s : 1 - starRingEnd ℂ s ≠ 1 := fun h ↦
    hs0 (by simpa using congr_arg (starRingEnd ℂ) (by linear_combination -h : starRingEnd ℂ s = 0))
  have hc_rhs : ContinuousAt rhs s :=
    ((continuousAt_const.mul g.differentiable_sineFactor.continuous.continuousAt).mul
      (GammaFactor.differentiableAt_asymmetricGammaFactor hg.conductor_pos hpole).continuousAt).mul
      (continuous_conj.continuousAt.comp (ContinuousAt.comp (g := F)
        (f := fun z : ℂ ↦ 1 - starRingEnd ℂ z)
        (hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds h1s)).continuousAt (by fun_prop)))
  let z : ℕ → ℂ := fun m ↦ s + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
  have hz_tend : Tendsto z atTop (𝓝 s) := by
    have hδ : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [z] using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hδ).mul tendsto_const_nhds)
  have him_ev : ∀ᶠ m in atTop, ∀ p ∈ g.factors.toFinset, ((p.1 : ℂ) * z m + p.2).im ≠ 0 := by
    rw [Filter.eventually_all_finset]; intro p hp; have hp' := Multiset.mem_toFinset.mp hp
    by_cases hu : ((p.1 : ℂ) * s + p.2).im = 0
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      have hzz : (z m).im = s.im + ((m : ℝ) + 1)⁻¹ := by
        dsimp [z]; rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [show ((p.1 : ℂ) * z m + p.2).im = ((p.1 : ℂ) * s + p.2).im + p.1 * ((m : ℝ) + 1)⁻¹ by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hzz]; ring, hu, zero_add]
      exact (mul_pos (hg.scale_pos hp') (inv_pos.mpr (by positivity))).ne'
    · exact (Complex.continuous_im.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul hz_tend).add tendsto_const_nhds)).eventually_ne hu
  have hev : (F ∘ z) =ᶠ[atTop] (rhs ∘ z) := by
    filter_upwards [hz_tend.eventually_ne hs0, hz_tend.eventually_ne hs1, him_ev] with m hz0 hz1 him
    have hno1 (p) (hp : p ∈ g.factors) (k : ℤ) : (p.1 : ℂ) * z m + p.2 ≠ k :=
      fun hk ↦ him p (Multiset.mem_toFinset.mpr hp) (by rw [hk]; simp)
    have hno2 (p) (hp : p ∈ g.factors) (k : ℤ) :
        (p.1 : ℂ) * (1 - starRingEnd ℂ (z m)) + p.2 ≠ k := fun hk ↦
      him p (Multiset.mem_toFinset.mpr hp)
        (by have hc := congr_arg Complex.im hk; simp at hc ⊢; linarith)
    have hne1 : g.eval (z m) ≠ 0 := GammaFactor.eval_ne_zero_of_no_int hg.conductor_pos hno1
    have hne2 : g.conjEval (1 - z m) ≠ 0 := by
      rw [GammaFactor.conjEval_def]; exact (map_ne_zero (starRingEnd ℂ)).mpr
        (GammaFactor.eval_ne_zero_of_no_int hg.conductor_pos (by simpa using hno2))
    have hinv := hfe.inv_conjEval_mul_eq hdiff hg hz0 hz1
    have hfe_m : g.eval (z m) * F (z m) =
        g.omega * g.conjEval (1 - z m) * starRingEnd ℂ (F (1 - starRingEnd ℂ (z m))) := by
      rw [show g.eval (z m) * F (z m) = g.eval (z m) * g.conjEval (1 - z m) *
          ((g.conjEval (1 - z m))⁻¹ * F (z m)) by
        rw [← mul_assoc, mul_assoc (g.eval (z m)), mul_inv_cancel₀ hne2, mul_one], hinv,
        show g.eval (z m) * g.conjEval (1 - z m) * (g.omega * (g.eval (z m))⁻¹ *
          starRingEnd ℂ (F (1 - starRingEnd ℂ (z m)))) = (g.eval (z m) * (g.eval (z m))⁻¹) *
          (g.omega * g.conjEval (1 - z m) * starRingEnd ℂ (F (1 - starRingEnd ℂ (z m)))) by ring,
        mul_inv_cancel₀ hne1, one_mul]
    have hbr := GammaFactor.arch_bridge hg.conductor_pos (fun _ hp ↦ hg.scale_pos hp) hno1
    refine mul_left_cancel₀ hne1 ?_; dsimp only [Function.comp_apply, rhs]
    rw [hfe_m, ← hbr, GammaFactor.invRootNumber_def]; ring
  exact tendsto_nhds_unique
    ((hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)).continuousAt.tendsto.comp
      hz_tend) ((hc_rhs.tendsto.comp hz_tend).congr' hev.symm)

/-- **Asymmetric functional equation** on $\mathrm{Re}(s) < 0$ avoiding poles of
$\Gamma(1 - \lambda s - \mu)$. -/
theorem HasFunctionalEquation.funVal_eq_asymmetric_of_re_lt_zero {F : ℂ → ℂ} {g : GammaFactor}
    (hfe : HasFunctionalEquation F g) (hdiff : DifferentiableOn ℂ F {1}ᶜ)
    (hg : g.IsAdmissible) {s : ℂ} (hs : s.re < 0)
    (hpole : ∀ p ∈ g.factors, ∀ k : ℕ, 1 - (p.1 : ℂ) * s - p.2 ≠ -(k : ℂ)) :
    F s = g.invRootNumber * g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (F (1 - starRingEnd ℂ s)) := by
  refine hfe.funVal_eq_asymmetric hdiff hg (fun h ↦ by simp [h] at hs)
    (fun h ↦ by rw [h, Complex.one_re] at hs; linarith) fun p hp k ↦ ⟨fun h1 ↦ ?_, hpole p hp k⟩
  have hre := congr_arg Complex.re h1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, zero_mul, sub_zero, Complex.add_re, Complex.conj_re,
    Complex.neg_re, Complex.natCast_re] at hre
  linarith [add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) (by linarith : 0 < 1 - s.re))
    (hg.shift_re_nonneg hp), Nat.cast_nonneg (α := ℝ) k]

/-- **Asymmetric functional equation** on $\mathrm{Re}(s) < 0$ whenever every $\lambda s + \mu$
has nonzero imaginary part. -/
theorem HasFunctionalEquation.funVal_eq_asymmetric_of_im_ne_zero {F : ℂ → ℂ} {g : GammaFactor}
    (hfe : HasFunctionalEquation F g) (hdiff : DifferentiableOn ℂ F {1}ᶜ)
    (hg : g.IsAdmissible) {s : ℂ} (hs : s.re < 0)
    (him : ∀ p ∈ g.factors, ((p.1 : ℂ) * s + p.2).im ≠ 0) :
    F s = g.invRootNumber * g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (F (1 - starRingEnd ℂ s)) :=
  hfe.funVal_eq_asymmetric_of_re_lt_zero hdiff hg hs fun p hp k hk ↦
    him p hp (by have hc := congr_arg Complex.im hk; simp at hc ⊢; linarith)

namespace ExtendedSelbergFunction.IsExtendedSelbergClass

variable {F : ExtendedSelbergFunction}

/-- **Asymmetric functional equation** for $F \in \mathcal{S}^\sharp$ relative to any admissible
Gamma factor satisfying the strip functional equation. -/
theorem funVal_eq_asymmetric (hF : F.IsExtendedSelbergClass) {g : GammaFactor}
    (hg : g.IsAdmissible) (hfe : HasFunctionalEquation F.funVal g) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hpole : ∀ p ∈ g.factors, ∀ k : ℕ,
      (p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2 ≠ -(k : ℂ) ∧
        1 - (p.1 : ℂ) * s - p.2 ≠ -(k : ℂ)) :
    F.funVal s = g.invRootNumber * g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (F.funVal (1 - starRingEnd ℂ s)) :=
  hfe.funVal_eq_asymmetric hF.differentiableOn hg hs0 hs1 hpole

/-- **Asymmetric functional equation** on $\mathrm{Re}(s) < 0$ for $F \in \mathcal{S}^\sharp$. -/
theorem funVal_eq_asymmetric_of_re_lt_zero (hF : F.IsExtendedSelbergClass) {g : GammaFactor}
    (hg : g.IsAdmissible) (hfe : HasFunctionalEquation F.funVal g) {s : ℂ} (hs : s.re < 0)
    (hpole : ∀ p ∈ g.factors, ∀ k : ℕ, 1 - (p.1 : ℂ) * s - p.2 ≠ -(k : ℂ)) :
    F.funVal s = g.invRootNumber * g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (F.funVal (1 - starRingEnd ℂ s)) :=
  hfe.funVal_eq_asymmetric_of_re_lt_zero hF.differentiableOn hg hs hpole

/-- **Asymmetric functional equation** on $\mathrm{Re}(s) < 0$ for $F \in \mathcal{S}^\sharp$
whenever every $\lambda s + \mu$ has nonzero imaginary part. -/
theorem funVal_eq_asymmetric_of_im_ne_zero (hF : F.IsExtendedSelbergClass) {g : GammaFactor}
    (hg : g.IsAdmissible) (hfe : HasFunctionalEquation F.funVal g) {s : ℂ} (hs : s.re < 0)
    (him : ∀ p ∈ g.factors, ((p.1 : ℂ) * s + p.2).im ≠ 0) :
    F.funVal s = g.invRootNumber * g.sineFactor s * g.asymmetricGammaFactor s *
      starRingEnd ℂ (F.funVal (1 - starRingEnd ℂ s)) :=
  hfe.funVal_eq_asymmetric_of_im_ne_zero hF.differentiableOn hg hs him

private lemma isFiniteOrder_inv_eval {g : GammaFactor} (hc : 0 < g.conductor) :
    TauCeti.IsFiniteOrder (fun s : ℂ ↦ (g.eval s)⁻¹) := by
  rw [show (fun s : ℂ ↦ (g.eval s)⁻¹) = fun s ↦ (g.conductor : ℂ) ^ (-s) *
      (g.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod from
    funext (GammaFactor.inv_eval_eq_prod g)]
  have hQ : TauCeti.IsFiniteOrder (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) := by
    rw [show (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) =
        fun s ↦ Complex.exp (-Complex.log (g.conductor : ℂ) * s + 0) from funext fun s ↦ by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')]; congr 1; ring]
    exact TauCeti.isFiniteOrder_cexp.comp_mul_add _ 0
  have hprod : TauCeti.IsFiniteOrder
      (fun s : ℂ ↦ (g.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod) := by
    generalize g.factors = m
    induction m using Multiset.induction_on with
    | empty => simp [TauCeti.isFiniteOrder_const]
    | cons p m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (Complex.isFiniteOrder_inv_Gamma.comp_mul_add (p.1 : ℂ) p.2).mul ih
  exact hQ.mul hprod

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, norm_ofNat]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; simp [le_abs_self]
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; simp [neg_le_abs]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

private lemma multiset_prod_norm_le_prod {ι : Type*} (m : Multiset ι) (f : ι → ℂ) (g : ι → ℝ)
    (hf : ∀ x ∈ m, ‖f x‖ ≤ g x) : ‖(m.map f).prod‖ ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hf a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _)
      ((norm_nonneg (f a)).trans (hf a (Multiset.mem_cons_self _ _)))

private lemma multiset_prod_rpow_eq {ι : Type*} (m : Multiset ι) {x : ℝ} (hx : 0 < x)
    (p : ι → ℝ) : (m.map fun i ↦ x ^ p i).prod = x ^ (m.map p).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, Real.rpow_add hx]

private lemma multiset_prod_mul_rpow {ι : Type*} (m : Multiset ι) (k : ι → ℝ) {x : ℝ}
    (p : ι → ℝ) : (m.map fun i ↦ k i * x ^ p i).prod =
      (m.map k).prod * (m.map fun i ↦ x ^ p i).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; ring

/-- The entire pole-cleared continuation `F.poleCleared` of $F \in \mathcal{S}^\sharp$ has
finite order. -/
theorem poleCleared_isFiniteOrder (hF : F.IsExtendedSelbergClass) :
    TauCeti.IsFiniteOrder F.poleCleared := by
  obtain ⟨g, hg, _, hxi⟩ := hF.exists_gammaFactor
  obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp ((isFiniteOrder_inv_eval hg.conductor_pos).mul hxi)
  let A' : ℝ := max A 1 + 1
  have hAA' : A < A' := lt_of_le_of_lt (le_max_left A 1) (lt_add_one _)
  have hA'_pos : 0 < A' := lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ max A 1) (lt_add_one _)
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp (hA.isBigO hAA')
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hbdd : Bornology.IsBounded
      {w : ℂ | ¬ (‖(g.eval w)⁻¹ * F.xiFunction g w‖ ≤ max C 1 * Real.exp (‖w‖ ^ A'))} := by
    change Bornology.IsBounded
      {w : ℂ | ‖(g.eval w)⁻¹ * F.xiFunction g w‖ ≤ max C 1 * Real.exp (‖w‖ ^ A')}ᶜ
    rw [Bornology.isBounded_compl_iff]
    filter_upwards [hC_ev] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : ℂ)
  let S_bad : Set ℂ := {(1 : ℂ)} ∪
    ⋃ p ∈ g.factors.toFinset, ⋃ k : ℕ, {w : ℂ | (p.1 : ℂ) * w + p.2 = -(k : ℂ)}
  have hS_dense : Dense S_badᶜ := Set.Countable.dense_compl ℂ <|
    (Set.countable_singleton (1 : ℂ)).union
      (g.factors.toFinset.finite_toSet.countable.biUnion fun p hp ↦ Set.countable_iUnion fun k ↦
        (Set.countable_singleton ((-(k : ℂ) - p.2) / (p.1 : ℂ))).mono fun w hw ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hw ⊢
          exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (hg.scale_pos
            (Multiset.mem_toFinset.mp hp)).ne') (by linear_combination mul_comm (p.1 : ℂ) w + hw))
  have heq_good : ∀ w ∈ S_badᶜ,
      w ^ F.poleOrder * F.poleCleared w = (g.eval w)⁻¹ * F.xiFunction g w := fun w hw ↦ by
    have hw1 : w ≠ 1 := fun h ↦ hw (Set.mem_union_left _ (by simp [h]))
    have hno : ∀ p ∈ g.factors, ∀ k : ℕ, (p.1 : ℂ) * w + p.2 ≠ -(k : ℂ) := fun p hp k hpk ↦
      hw (Set.mem_union_right _ (Set.mem_biUnion (Multiset.mem_toFinset.mpr hp)
        (Set.mem_iUnion.mpr ⟨k, hpk⟩)))
    have hF_cont : ContinuousAt F.funVal w :=
      (hF.differentiableOn.differentiableAt (isOpen_compl_singleton.mem_nhds hw1)).continuousAt
    have hg_ne : g.eval w ≠ 0 := by
      rw [GammaFactor.eval_def]; refine mul_ne_zero (by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne')]
        exact Complex.exp_ne_zero _) fun hz ↦ ?_
      obtain ⟨p, hp, h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
      exact Complex.Gamma_ne_zero (hno p hp) h0
    have hpc : F.poleCleared w = (w - 1) ^ F.poleOrder * F.funVal w := by
      rw [ExtendedSelbergFunction.poleCleared_def]
      exact desingularizedEval_eq_of_continuousAt
        (((continuousAt_id.sub continuousAt_const).pow _).mul hF_cont)
    have hxi_w : F.xiFunction g w =
        w ^ F.poleOrder * (w - 1) ^ F.poleOrder * (g.eval w * F.funVal w) := by
      rw [ExtendedSelbergFunction.xiFunction_def]
      exact desingularizedEval_eq_of_continuousAt
        ((((continuousAt_id.pow _).mul ((continuousAt_id.sub continuousAt_const).pow _))).mul
          ((continuousAt_gammaFactor_eval_of_no_nonpos_int hg.conductor_pos hno).mul hF_cont))
    rw [hpc, hxi_w, show w ^ F.poleOrder * ((w - 1) ^ F.poleOrder * F.funVal w) =
      (g.eval w)⁻¹ * g.eval w * (w ^ F.poleOrder * ((w - 1) ^ F.poleOrder * F.funVal w)) by
      rw [inv_mul_cancel₀ hg_ne, one_mul]]; ring
  have hmul_cont : Continuous fun z : ℂ ↦ z ^ F.poleOrder * F.poleCleared z :=
    (continuous_id.pow _).mul hF.analyticContinuation.continuous
  have hbound : ∀ z : ℂ, R₀ < ‖z‖ →
      ‖z ^ F.poleOrder * F.poleCleared z‖ ≤ max C 1 * Real.exp (‖z‖ ^ A') := fun z hz ↦ by
    have hz_cl : z ∈ closure ({w : ℂ | R₀ < ‖w‖} ∩ S_badᶜ) :=
      Metric.mem_closure_iff.mpr fun ε hε ↦ by
        obtain ⟨w, hw_ub, hwS⟩ := hS_dense.inter_open_nonempty
          ({w : ℂ | R₀ < ‖w‖} ∩ Metric.ball z ε)
          ((isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball)
          ⟨z, hz, Metric.mem_ball_self hε⟩
        exact ⟨w, ⟨hw_ub.1, hwS⟩, by simpa [dist_comm] using Metric.mem_ball.mp hw_ub.2⟩
    refine (isClosed_le hmul_cont.norm (continuous_const.mul
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hA'_pos.le).rexp))).closure_subset_iff.mpr
      (fun w hw ↦ ?_) hz_cl
    have hw_not_ball : w ∉ Metric.closedBall (0 : ℂ) R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
    change ‖w ^ F.poleOrder * F.poleCleared w‖ ≤ max C 1 * Real.exp (‖w‖ ^ A')
    rw [heq_good w hw.2]; exact by_contra fun hnot ↦ hw_not_ball (hR₀ hnot)
  have hmul_ord : TauCeti.IsFiniteOrder (fun z : ℂ ↦ z ^ F.poleOrder * F.poleCleared z) := by
    refine TauCeti.OrderLE.isFiniteOrder (A := A') ?_
    rw [TauCeti.orderLE_def]; intro B hB; rw [Asymptotics.isBigO_iff]; refine ⟨max C 1, ?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_gt_atTop (max R₀ 1))] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hbound z ((le_max_left R₀ 1).trans_lt hz)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
        ((le_max_right R₀ 1).trans_lt hz).le hB.le)) hC_pos.le)
  rw [show (fun z : ℂ ↦ z ^ F.poleOrder * F.poleCleared z) =
      fun z : ℂ ↦ (Polynomial.X ^ F.poleOrder).eval z * F.poleCleared z from by ext z; simp]
    at hmul_ord
  exact (TauCeti.isFiniteOrder_polynomial_mul_iff
    (pow_ne_zero F.poleOrder Polynomial.X_ne_zero)).mp hmul_ord

/-- **Polynomial vertical-strip growth** for $F \in \mathcal{S}^\sharp$. -/
theorem exists_verticalStrip_poly_bound (hF : F.IsExtendedSelbergClass) (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| → ‖F.funVal s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨g, hg, hfe, _⟩ := hF.exists_gammaFactor
  let G : ℂ → ℂ := F.poleCleared
  have hG_diff : Differentiable ℂ G := hF.analyticContinuation
  have hG_ord : TauCeti.IsFiniteOrder G := hF.poleCleared_isFiniteOrder
  have hG_eq : ∀ s : ℂ, s ≠ 1 → (s - 1) ^ F.poleOrder * F.funVal s = G s := fun s hs ↦ by
    dsimp [G]; rw [ExtendedSelbergFunction.poleCleared_def]
    exact (desingularizedEval_eq_of_continuousAt (((continuousAt_id.sub continuousAt_const).pow
      _).mul (hF.differentiableOn.differentiableAt
        (isOpen_compl_singleton.mem_nhds hs)).continuousAt)).symm
  let R : ℝ := max (max |a| |b|) 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have haR : -R ≤ a := by linarith [neg_abs_le a, (le_max_left |a| |b|).trans (le_max_left _ 2)]
  have hbR : b ≤ R := (le_abs_self b).trans ((le_max_right |a| |b|).trans (le_max_left _ 2))
  obtain ⟨C_R, _, hCR⟩ := hF.norm_funVal_le_of_re_ge (σ₀ := R) (by linarith)
  let g_t (p : ℝ × ℂ) : ℝ := (|p.2.im| + 1) / p.1
  let T₀ : ℝ := (g.factors.map g_t).sum + 1
  have hgt_nn (p : ℝ × ℂ) (hp : p ∈ g.factors) : 0 ≤ g_t p :=
    div_nonneg (by positivity) (hg.scale_pos hp).le
  have hT₀ : 1 ≤ T₀ := le_add_of_nonneg_left (Multiset.sum_nonneg fun x hx ↦
    let ⟨p, hp, h⟩ := Multiset.mem_map.mp hx; h ▸ hgt_nn p hp)
  have hb_ge_one (t : ℝ) (ht : T₀ ≤ |t|) {p : ℝ × ℂ} (hp : p ∈ g.factors) :
      1 ≤ |p.1 * t + p.2.im| := by
    have hsc := hg.scale_pos hp
    have hle_sum : g_t p ≤ (g.factors.map g_t).sum := Multiset.single_le_sum (fun x hx ↦
      let ⟨q, hq, h⟩ := Multiset.mem_map.mp hx; h ▸ hgt_nn q hq) _
      (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
    have hmul := (div_le_iff₀ hsc).mp
      (hle_sum.trans ((le_add_of_nonneg_right zero_le_one).trans ht))
    have htri := abs_sub_abs_le_abs_sub (p.1 * t) (-p.2.im)
    rw [abs_mul, abs_of_pos hsc, abs_neg, sub_neg_eq_add] at htri; linarith
  let a₁ (p : ℝ × ℂ) : ℝ := p.1 * (1 + R) + p.2.re
  let a₂ (p : ℝ × ℂ) : ℝ := 1 + p.1 * R - p.2.re
  let A_max : ℝ := (g.factors.map fun p ↦ |a₁ p| + |a₂ p|).sum + 1
  obtain ⟨_, c₂, _, _, hst⟩ := exists_vertical_strip_Gamma_bounds (-A_max) A_max
  have ha_mem {p : ℝ × ℂ} (hp : p ∈ g.factors) :
      a₁ p ∈ Icc (-A_max) A_max ∧ a₂ p ∈ Icc (-A_max) A_max := by
    have hs : |a₁ p| + |a₂ p| ≤ (g.factors.map fun q ↦ |a₁ q| + |a₂ q|).sum :=
      Multiset.single_le_sum (fun x hx ↦ let ⟨_, _, h⟩ := Multiset.mem_map.mp hx; h ▸ by
        positivity) _ (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [A_max] <;>
      linarith [neg_abs_le (a₁ p), le_abs_self (a₁ p), neg_abs_le (a₂ p), le_abs_self (a₂ p),
        abs_nonneg (a₁ p), abs_nonneg (a₂ p)]
  let exp_p (p : ℝ × ℂ) : ℝ := p.1 * (2 * R + 1)
  let B_asym : ℝ := (g.factors.map exp_p).sum
  let d_p (p : ℝ × ℂ) : ℝ := p.1 + |p.2.im| + 1
  let K (p : ℝ × ℂ) : ℝ := c₂ ^ 2 * (d_p p) ^ (exp_p p)
  let C_pre : ℂ := (2 : ℂ) ^ g.factors.card * ((2 * Real.pi : ℝ) : ℂ) ^ (-(g.factors.card : ℤ)) *
    (g.factors.map fun p ↦ (p.1 : ℂ) ^ (2 * Complex.I * (p.2.im : ℂ))).prod
  let M_asym : ℝ := ‖C_pre‖ * g.conductor ^ (1 + 2 * R) * (g.factors.map K).prod
  have hK_nn : 0 ≤ (g.factors.map K).prod := Multiset.prod_nonneg fun x hx ↦
    let ⟨p, hp, h⟩ := Multiset.mem_map.mp hx; h ▸ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (by have := hg.scale_pos hp; dsimp [d_p]; positivity) _)
  have hBasym_nn : 0 ≤ B_asym := Multiset.sum_nonneg fun x hx ↦
    let ⟨p, hp, h⟩ := Multiset.mem_map.mp hx; h ▸ mul_nonneg (hg.scale_pos hp).le (by linarith)
  have hasym_bd (s : ℂ) (hs_re : s.re = -R) (ht : T₀ ≤ |s.im|) :
      (∀ p ∈ g.factors, ((p.1 : ℂ) * s + p.2).im ≠ 0) ∧
        ‖g.sineFactor s * g.asymmetricGammaFactor s‖ ≤ M_asym * (1 + |s.im|) ^ B_asym := by
    refine ⟨fun p hp h0 ↦ ?_, ?_⟩
    · have hb1 := hb_ge_one s.im ht hp
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at h0; rw [h0, abs_zero] at hb1; linarith
    · have hnorm_Q : ‖(g.conductor : ℂ) ^ (1 - 2 * s)‖ = g.conductor ^ (1 + 2 * R) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hg.conductor_pos]; congr 1; simp [hs_re]
      let s_p (p : ℝ × ℂ) := Complex.sin (Real.pi * ((p.1 : ℂ) * s + p.2))
      let g_p (p : ℝ × ℂ) := Complex.Gamma ((p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2) *
        Complex.Gamma (1 - (p.1 : ℂ) * s - p.2)
      let f_p (p : ℝ × ℂ) := s_p p * g_p p
      have hfactor (p : ℝ × ℂ) (hp : p ∈ g.factors) :
          ‖f_p p‖ ≤ K p * (1 + |s.im|) ^ (exp_p p) := by
        set b : ℝ := p.1 * s.im + p.2.im
        have hb1 : 1 ≤ |b| := hb_ge_one s.im ht hp
        have hsin : ‖s_p p‖ ≤ Real.exp (Real.pi * |b|) := (norm_sin_le_exp_abs_im _).trans_eq (by
          rw [show (Real.pi * ((p.1 : ℂ) * s + p.2)).im = Real.pi * b by simp [b],
            abs_mul, abs_of_pos Real.pi_pos])
        have hw1 : (p.1 : ℂ) * (1 - s) + starRingEnd ℂ p.2 =
            (a₁ p : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a₁, b, hs_re]; ring
        have hw2 : 1 - (p.1 : ℂ) * s - p.2 = (a₂ p : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a₂, b, hs_re]; ring
        have hΓ1 := (hst (a₁ p) (ha_mem hp).1 (-b) (by rwa [abs_neg])).2
        have hΓ2 := (hst (a₂ p) (ha_mem hp).2 (-b) (by rwa [abs_neg])).2
        rw [abs_neg] at hΓ1 hΓ2
        have hb_pos : 0 < |b| := by linarith
        have hp_eq : (a₁ p - 1 / 2) + (a₂ p - 1 / 2) = exp_p p := by dsimp [a₁, a₂, exp_p]; ring
        have hb_up : |b| ≤ d_p p * (1 + |s.im|) := by
          have htri := (abs_add_le (p.1 * s.im) p.2.im).trans_eq
            (by rw [abs_mul, abs_of_pos (hg.scale_pos hp)])
          dsimp [d_p]; nlinarith [hg.scale_pos hp, abs_nonneg s.im, abs_nonneg p.2.im]
        calc ‖f_p p‖ = ‖s_p p‖ * (‖Complex.Gamma ((a₁ p : ℂ) + ((-b : ℝ) : ℂ) * Complex.I)‖ *
                ‖Complex.Gamma ((a₂ p : ℂ) + ((-b : ℝ) : ℂ) * Complex.I)‖) := by
              dsimp [f_p, g_p]; rw [norm_mul, hw1, hw2, norm_mul]
          _ ≤ Real.exp (Real.pi * |b|) * ((c₂ * |b| ^ (a₁ p - 1 / 2) *
                Real.exp (-Real.pi * |b| / 2)) *
                (c₂ * |b| ^ (a₂ p - 1 / 2) * Real.exp (-Real.pi * |b| / 2))) := by gcongr
          _ = c₂ ^ 2 * (|b| ^ (a₁ p - 1 / 2) * |b| ^ (a₂ p - 1 / 2)) *
                Real.exp (Real.pi * |b| + (-Real.pi * |b| / 2 + -Real.pi * |b| / 2)) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ = c₂ ^ 2 * |b| ^ (exp_p p) := by
              rw [← Real.rpow_add hb_pos, hp_eq,
                show Real.pi * |b| + (-Real.pi * |b| / 2 + -Real.pi * |b| / 2) = 0 by ring,
                Real.exp_zero, mul_one]
          _ ≤ c₂ ^ 2 * (d_p p * (1 + |s.im|)) ^ (exp_p p) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hb_pos.le hb_up (mul_nonneg (hg.scale_pos hp).le (by linarith)))
              (sq_nonneg c₂)
          _ = K p * (1 + |s.im|) ^ (exp_p p) := by
              rw [Real.mul_rpow (by have := hg.scale_pos hp; dsimp [d_p]; positivity)
                (by positivity)]; dsimp [K]; ring
      have hprod_eq : g.sineFactor s * g.asymmetricGammaFactor s =
          C_pre * (g.conductor : ℂ) ^ (1 - 2 * s) * (g.factors.map f_p).prod := by
        rw [GammaFactor.sineFactor_def, GammaFactor.asymmetricGammaFactor_def]
        have hp := GammaFactor.multiset_prod_map_mul g.factors s_p g_p
        dsimp [C_pre, s_p, g_p, f_p] at hp ⊢
        linear_combination C_pre * (g.conductor : ℂ) ^ (1 - 2 * s) * hp
      have hprod_bd :
          ‖(g.factors.map f_p).prod‖ ≤ (g.factors.map K).prod * (1 + |s.im|) ^ B_asym := by
        refine (multiset_prod_norm_le_prod g.factors f_p
          (fun p ↦ K p * (1 + |s.im|) ^ (exp_p p)) hfactor).trans_eq ?_
        rw [multiset_prod_mul_rpow g.factors K (x := 1 + |s.im|) exp_p,
          multiset_prod_rpow_eq g.factors (by positivity) exp_p]
      rw [hprod_eq, norm_mul, norm_mul, hnorm_Q]
      exact (mul_le_mul_of_nonneg_left hprod_bd
        (mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hg.conductor_pos _).le)).trans_eq
          (by dsimp [M_asym]; ring)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith))
    (by have := hG_diff.continuous; fun_prop :
      ContinuousOn (fun t : ℝ ↦ ‖G ((-R : ℝ) + (t : ℂ) * Complex.I)‖) (Icc (-T₀) T₀))
  let M_comp : ℝ := ‖G ((-R : ℝ) + (t_max : ℂ) * Complex.I)‖ + 1
  let N : ℕ := ⌈(F.poleOrder : ℝ) + B_asym⌉₊
  let K_F : ℝ := (M_asym + 1) * (C_R + 1)
  let M₀ : ℝ := max M_comp ((R + 1) ^ F.poleOrder * K_F)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by dsimp [M_comp]; positivity) (le_max_left _ _)
  have hG_line (s : ℂ) (hs : s.re = -R ∨ s.re = R) : ‖G s‖ ≤ M₀ * (1 + |s.im|) ^ N := by
    have hF_tail (hcase : s.re = R ∨ (s.re = -R ∧ T₀ ≤ |s.im|)) :
        ‖G s‖ ≤ M₀ * (1 + |s.im|) ^ N := by
      have hs1 : s ≠ 1 := fun h ↦ by
        rcases hs with hr | hr <;> (rw [h, Complex.one_re] at hr; linarith)
      have hs_abs : |s.re| ≤ R := by
        rcases hs with hr | hr <;> simp [hr, abs_of_pos (by linarith : 0 < R)]
      have hsm1 : ‖s - 1‖ ≤ (R + 1) * (1 + |s.im|) := by
        nlinarith [Complex.norm_le_abs_re_add_abs_im s, abs_nonneg s.im,
          (by simpa using norm_sub_le s 1 : ‖s - 1‖ ≤ ‖s‖ + 1)]
      have hMasym_nn : 0 ≤ M_asym := mul_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_pos_of_pos hg.conductor_pos _).le) hK_nn
      have hfun : ‖F.funVal s‖ ≤ K_F * (1 + |s.im|) ^ B_asym := by
        rcases hcase with hr | ⟨hr, hge⟩
        · exact (by linarith [hCR s hr.ge] : ‖F.funVal s‖ ≤ (C_R + 1) * 1).trans (mul_le_mul
            (by dsimp [K_F]; nlinarith) (Real.one_le_rpow (by linarith [abs_nonneg s.im])
              hBasym_nn) zero_le_one (by dsimp [K_F]; positivity))
        · obtain ⟨him_ne, hasym⟩ := hasym_bd s hr hge
          have hfw : ‖starRingEnd ℂ (F.funVal (1 - starRingEnd ℂ s))‖ ≤ C_R + 1 := by
            rw [Complex.norm_conj]; linarith [hCR _ (by simp [hr] : R ≤ (1 - starRingEnd ℂ s).re)]
          rw [hF.funVal_eq_asymmetric_of_im_ne_zero hg hfe (by linarith) him_ne,
            mul_assoc g.invRootNumber, norm_mul, norm_mul, hg.norm_invRootNumber, one_mul]
          exact (mul_le_mul hasym hfw (norm_nonneg _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : M_asym ≤
              M_asym + 1) (by positivity)) (by positivity)).trans_eq (by dsimp [K_F]; ring))
      rw [← hG_eq s hs1, norm_mul, norm_pow]
      calc ‖s - 1‖ ^ F.poleOrder * ‖F.funVal s‖
          ≤ ((R + 1) * (1 + |s.im|)) ^ F.poleOrder * (K_F * (1 + |s.im|) ^ B_asym) := by gcongr
        _ = ((R + 1) ^ F.poleOrder * K_F) * (1 + |s.im|) ^ ((F.poleOrder : ℝ) + B_asym) := by
            rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_natCast]; ring
        _ ≤ M₀ * (1 + |s.im|) ^ (N : ℝ) := mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (Nat.le_ceil _))
            (Real.rpow_nonneg (by positivity) _) hM₀_pos.le
        _ = M₀ * (1 + |s.im|) ^ N := by rw [Real.rpow_natCast]
    rcases hs with hr | hr
    · rcases le_total |s.im| T₀ with hle | hge
      · have hbd : ‖G s‖ ≤ M_comp := by
          rw [show s = (-R : ℝ) + (s.im : ℂ) * Complex.I by apply Complex.ext <;> simp [hr]]
          exact (ht_max (abs_le.mp hle)).trans (by dsimp [M_comp]; linarith)
        exact (hbd.trans_eq (mul_one M_comp).symm).trans (mul_le_mul (le_max_left _ _)
          (one_le_pow₀ (by linarith [abs_nonneg s.im])) zero_le_one hM₀_pos.le)
      · exact hF_tail (Or.inr ⟨hr, hge⟩)
    · exact hF_tail (Or.inl hr)
  let cR : ℂ := ((2 * R : ℝ) : ℂ)
  let h_pl : ℂ → ℂ := fun z ↦ G z / (z + cR) ^ N
  have hden_ge (z : ℂ) (hz : -R ≤ z.re) : (1 + |z.im|) / 2 ≤ ‖z + cR‖ := by
    have hre : R ≤ (z + cR).re := by simp [cR]; linarith
    linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (z + cR)),
      (by simpa [cR] using Complex.abs_im_le_norm (z + cR) : |z.im| ≤ ‖z + cR‖)]
  have hh_diff (z : ℂ) (hz : -R ≤ z.re) : DifferentiableAt ℂ h_pl z :=
    (hG_diff z).div ((differentiableAt_id.add (differentiableAt_const _)).pow N)
      (pow_ne_zero N fun h0 ↦ lt_irrefl (0 : ℝ) (by
        have hgt := lt_of_lt_of_le (by positivity : 0 < (1 + |z.im|) / 2) (hden_ge z hz)
        rwa [h0, norm_zero] at hgt))
  have hcl : closure (Complex.re ⁻¹' Ioo (-R) R) ⊆ Complex.re ⁻¹' Icc (-R) R :=
    closure_minimal (fun _ (hw : _ ∈ Ioo (-R) R) ↦ ⟨hw.1.le, hw.2.le⟩)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hh_dc : DiffContOnCl ℂ h_pl (Complex.re ⁻¹' Ioo (-R) R) :=
    ⟨fun z hz ↦ (hh_diff z hz.1.le).differentiableWithinAt,
     fun z hz ↦ (hh_diff z (hcl hz).1).continuousAt.continuousWithinAt⟩
  have hh_ord : TauCeti.IsFiniteOrder h_pl :=
    hG_ord.of_isBigO <| Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually
        (eventually_gt_atTop (2 * R + 1))] with z hzn
      have htri := norm_sub_le (z + cR) cR
      rw [add_sub_cancel_right, show ‖cR‖ = 2 * R from
        (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))] at htri
      dsimp [h_pl]; rw [norm_div, norm_pow, one_mul]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith))
  let M_bd : ℝ := M₀ * (2 : ℝ) ^ N
  have hMbd_pos : 0 < M_bd := mul_pos hM₀_pos (by positivity)
  have hh_bd (w : ℂ) (hw : w.re = -R ∨ w.re = R) : ‖h_pl w‖ ≤ M_bd := by
    have hd := hden_ge w (by rcases hw with h | h <;> linarith)
    dsimp [h_pl]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hd) N)]
    exact (hG_line w hw).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (b := 2 * ‖w + cR‖) (by positivity) (by linarith) N)
      hM₀_pos.le).trans_eq (by dsimp [M_bd]; rw [mul_pow]; ring))
  refine ⟨M_bd * (3 * R) ^ N, N, mul_pos hMbd_pos (by positivity), Nat.cast_nonneg N,
    fun s hsa hsb hsim ↦ ?_⟩
  have hs_mem : s.re ∈ Icc (-R) R := ⟨haR.trans hsa, hsb.trans hbR⟩
  have hpl := TauCeti.PhragmenLindelof.vertical_strip_of_isFiniteOrder (by linarith) hh_dc hh_ord
    (fun w hw ↦ hh_bd w (Or.inl hw)) (fun w hw ↦ hh_bd w (Or.inr hw)) hs_mem
  have hG_s : ‖G s‖ ≤ M_bd * ‖s + cR‖ ^ N := by
    dsimp [h_pl] at hpl
    rwa [norm_div, norm_pow,
      div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) (hden_ge s hs_mem.1)) N)] at hpl
  have hden_le : ‖s + cR‖ ≤ 3 * R * (1 + |s.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (s + cR)
    simp only [cR, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      at h1
    rw [abs_of_pos (by linarith [hs_mem.1])] at h1; nlinarith [hs_mem.2, abs_nonneg s.im]
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_im, abs_zero] at hsim; linarith
  exact ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
    (hsim.trans (by simpa using Complex.abs_im_le_norm (s - 1))))).trans_eq
    (by rw [← norm_pow, ← norm_mul, hG_eq s hs1])).trans ((hG_s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hden_le N) hMbd_pos.le)).trans_eq
    (by rw [mul_pow, Real.rpow_natCast]; ring))

end ExtendedSelbergFunction.IsExtendedSelbergClass

namespace SelbergLFunction

/-- Extract the archimedean `GammaFactor` from a `SelbergLFunction`. -/
def toGammaFactor (F : SelbergLFunction) : GammaFactor where
  omega := F.rootNumber; conductor := F.conductor
  factors := Finset.univ.val.map fun j ↦ (F.gammaScale j, F.gammaShift j)

@[simp, grind =] theorem toGammaFactor_omega (F : SelbergLFunction) :
    F.toGammaFactor.omega = F.rootNumber := by rfl
@[simp, grind =] theorem toGammaFactor_conductor (F : SelbergLFunction) :
    F.toGammaFactor.conductor = F.conductor := by rfl
@[simp, grind =] theorem toGammaFactor_factors (F : SelbergLFunction) : F.toGammaFactor.factors =
    Finset.univ.val.map fun j ↦ (F.gammaScale j, F.gammaShift j) := by rfl

/-- A `SelbergLFunction` in `IsSelbergClass` induces an admissible `GammaFactor`. -/
theorem toGammaFactor_isAdmissible {F : SelbergLFunction} (hF : F.IsSelbergClass) :
    F.toGammaFactor.IsAdmissible := by
  refine ⟨hF.rootNumber_norm, hF.conductor_pos, fun p hp ↦ ?_⟩
  rw [toGammaFactor_factors] at hp; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨hF.gammaScale_pos j, hF.gammaShift_re_nonneg j⟩

/-- `F.toGammaFactor.eval` coincides with `F.gammaFactor` everywhere on $\mathbb{C}$. -/
@[simp, grind =] theorem toGammaFactor_eval (F : SelbergLFunction) (s : ℂ) :
    F.toGammaFactor.eval s = F.gammaFactor s := by
  rw [GammaFactor.eval_def, F.gammaFactor_def, toGammaFactor_conductor, toGammaFactor_factors,
    Multiset.map_map]; rfl

/-- `F.toGammaFactor.degree` equals `F.degree`. -/
@[simp, grind =] theorem toGammaFactor_degree (F : SelbergLFunction) :
    F.toGammaFactor.degree = F.degree := by
  rw [GammaFactor.degree_def, F.degree_def, toGammaFactor_factors, Multiset.map_map]; rfl

/-- `F.toGammaFactor.archLambdaProd` equals `F.archLambdaProd`. -/
@[simp, grind =] theorem toGammaFactor_archLambdaProd (F : SelbergLFunction) :
    F.toGammaFactor.archLambdaProd = F.archLambdaProd := by
  rw [GammaFactor.archLambdaProd_def, F.archLambdaProd_def, toGammaFactor_factors,
    Multiset.map_map]; rfl

/-- `F.toGammaFactor.structuralConductor` equals `F.structuralConductor`. -/
@[simp, grind =] theorem toGammaFactor_structuralConductor (F : SelbergLFunction) :
    F.toGammaFactor.structuralConductor = F.structuralConductor := by
  rw [GammaFactor.structuralConductor_def, F.structuralConductor_def, toGammaFactor_degree,
    toGammaFactor_conductor, toGammaFactor_archLambdaProd]

/-- Explicit formula for `F.toGammaFactor.invRootNumber`. -/
theorem toGammaFactor_invRootNumber (F : SelbergLFunction) : F.toGammaFactor.invRootNumber =
    F.rootNumber * ∏ j : Fin F.numGamma,
      (F.gammaScale j : ℂ) ^ (-2 * Complex.I * ((F.gammaShift j).im : ℂ)) := by
  rw [GammaFactor.invRootNumber_def, toGammaFactor_omega, toGammaFactor_factors, Multiset.map_map]
  congr 1; simp only [Finset.prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun j _ ↦ ?_); simp [neg_mul]

theorem toGammaFactor_one_factors :
    one.toGammaFactor.factors = 0 := by simp [toGammaFactor_factors]
@[simp] theorem toGammaFactor_one_invRootNumber :
    one.toGammaFactor.invRootNumber = 1 := by simp [GammaFactor.invRootNumber_def]
@[simp] theorem toGammaFactor_one_tauInvariant :
    one.toGammaFactor.tauInvariant = 0 := by simp [GammaFactor.tauInvariant_def]
@[simp] theorem toGammaFactor_one_absTauInvariant :
    one.toGammaFactor.absTauInvariant = 0 := by simp [GammaFactor.absTauInvariant_def]
@[simp] theorem toGammaFactor_one_etaInvariant :
    one.toGammaFactor.etaInvariant = 0 := by simp [GammaFactor.etaInvariant_def]
@[simp] theorem toGammaFactor_one_internalShift :
    one.toGammaFactor.internalShift = 0 := by simp [GammaFactor.internalShift_def]
@[simp] theorem toGammaFactor_one_sineFactor (s : ℂ) :
    one.toGammaFactor.sineFactor s = 1 := by simp [GammaFactor.sineFactor_def]

theorem toGammaFactor_riemannZeta_factors :
    riemannZeta.toGammaFactor.factors = {(1 / 2, 0)} := by
  have hj : ∀ j : Fin riemannZeta.numGamma,
      (riemannZeta.gammaScale j, riemannZeta.gammaShift j) = (1 / 2, 0) := fun j ↦ by
    simp [riemannZeta_gammaScale, riemannZeta_gammaShift]
  rw [toGammaFactor_factors, Multiset.map_congr rfl fun j _ ↦ hj j, Multiset.map_const',
    Finset.card_val, Finset.card_univ, Fintype.card_fin, riemannZeta_numGamma,
    Multiset.replicate_one]

@[simp] theorem toGammaFactor_riemannZeta_invRootNumber :
    riemannZeta.toGammaFactor.invRootNumber = 1 := by simp [GammaFactor.invRootNumber_def]
@[simp] theorem toGammaFactor_riemannZeta_tauInvariant :
    riemannZeta.toGammaFactor.tauInvariant = 0 := by simp [GammaFactor.tauInvariant_def]
@[simp] theorem toGammaFactor_riemannZeta_absTauInvariant :
    riemannZeta.toGammaFactor.absTauInvariant = 0 := by simp [GammaFactor.absTauInvariant_def]
theorem toGammaFactor_riemannZeta_hInvariant_one :
    riemannZeta.toGammaFactor.hInvariant 1 = -1 := by simp [GammaFactor.hInvariant_one]
@[simp] theorem toGammaFactor_riemannZeta_etaInvariant :
    riemannZeta.toGammaFactor.etaInvariant = -1 := by simp [GammaFactor.etaInvariant_def]
@[simp] theorem toGammaFactor_riemannZeta_internalShift :
    riemannZeta.toGammaFactor.internalShift = 0 := by simp [GammaFactor.internalShift_def]

/-- Forgetful projection from `SelbergLFunction` to `ExtendedSelbergFunction`. -/
def toExtendedSelbergFunction (F : SelbergLFunction) : ExtendedSelbergFunction where
  coeff := F.coeff; funVal := F.funVal; poleOrder := F.poleOrder

@[simp, grind =] theorem toExtendedSelbergFunction_coeff (F : SelbergLFunction) (n : ℕ) :
    F.toExtendedSelbergFunction.coeff n = F.coeff n := by rfl
@[simp, grind =] theorem toExtendedSelbergFunction_funVal (F : SelbergLFunction) (s : ℂ) :
    F.toExtendedSelbergFunction.funVal s = F.funVal s := by rfl
@[simp, grind =] theorem toExtendedSelbergFunction_poleOrder (F : SelbergLFunction) :
    F.toExtendedSelbergFunction.poleOrder = F.poleOrder := by rfl

/-- `F.toExtendedSelbergFunction.xiFunction F.toGammaFactor` coincides with `F.xiFunction`. -/
@[simp, grind =] theorem toExtendedSelbergFunction_xiFunction (F : SelbergLFunction) (s : ℂ) :
    F.toExtendedSelbergFunction.xiFunction F.toGammaFactor s = F.xiFunction s := by
  rw [ExtendedSelbergFunction.xiFunction_def, F.xiFunction_def]; congr 1; ext z
  rw [F.rawXiFunction_def, F.rawPhiFunction_def, toGammaFactor_eval]; rfl

/-- Every element of the Selberg class $\mathcal{S}$ that is holomorphic on
$\mathbb{C} \setminus \{1\}$ belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem IsSelbergClass.isExtendedSelbergClass {F : SelbergLFunction} (hF : F.IsSelbergClass)
    (hd : DifferentiableOn ℂ F.funVal {1}ᶜ) :
    F.toExtendedSelbergFunction.IsExtendedSelbergClass where
  dirichlet_summable := hF.dirichlet_summable; dirichlet_eq := hF.dirichlet_eq
  exists_ne_zero := ⟨2, by norm_num, hF.funVal_ne_zero_of_one_lt_re (s := 2) (by norm_num)⟩
  differentiableOn := hd; poleOrder_minimal := hF.poleOrder_minimal
  analyticContinuation := by
    rw [show F.toExtendedSelbergFunction.poleCleared = fun s ↦ desingularizedEval
        (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s from
      funext fun s ↦ F.toExtendedSelbergFunction.poleCleared_def s]
    exact hF.analyticContinuation
  exists_gammaFactor := by
    refine ⟨F.toGammaFactor, toGammaFactor_isAdmissible hF, fun s hs0 hs1 ↦ ?_, ?_⟩
    · have hc (z : ℂ) (hz_pos : 0 < z.re) (hz1 : z ≠ 1) : ContinuousAt F.rawPhiFunction z := by
        rw [show F.rawPhiFunction = fun w ↦ F.gammaFactor w * F.funVal w from
          funext F.rawPhiFunction_def]
        exact (hF.continuousAt_gammaFactor_of_re_pos hz_pos).mul
          ((hd.differentiableAt (isOpen_compl_singleton.mem_nhds hz1)).continuousAt)
      have hs1' : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs1; linarith
      have hphi := hF.phi_functionalEquation s
        (fun h ↦ by rw [h, Complex.zero_re] at hs0; linarith) hs1'
      rw [F.phiFunction_eq_raw_of_continuousAt (hc s hs0 hs1'),
        F.phiFunction_eq_raw_of_continuousAt (hc _ (by simp; linarith) fun h ↦ by
          have hre := congr_arg Complex.re h; simp at hre; linarith),
        F.rawPhiFunction_def, F.rawPhiFunction_def, ← toGammaFactor_eval, ← toGammaFactor_eval]
        at hphi
      simpa [GammaFactor.conjEval_def, map_mul, map_sub, map_one, mul_assoc] using hphi
    · rw [show F.toExtendedSelbergFunction.xiFunction F.toGammaFactor = F.xiFunction from
        funext F.toExtendedSelbergFunction_xiFunction]; exact hF.xi_finiteOrder

end SelbergLFunction

/-- The constant function $1$ belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem isExtendedSelbergClass_one :
    SelbergLFunction.one.toExtendedSelbergFunction.IsExtendedSelbergClass :=
  SelbergLFunction.isSelbergClass_one.isExtendedSelbergClass (by
    rw [show SelbergLFunction.one.funVal = fun _ ↦ (1 : ℂ) from funext SelbergLFunction.one_funVal]
    exact (differentiable_const (1 : ℂ)).differentiableOn)

/-- The Riemann zeta function belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem isExtendedSelbergClass_riemannZeta :
    SelbergLFunction.riemannZeta.toExtendedSelbergFunction.IsExtendedSelbergClass :=
  SelbergLFunction.isSelbergClass_riemannZeta.isExtendedSelbergClass (fun s hs ↦ by
    rw [show SelbergLFunction.riemannZeta.funVal = riemannZeta from
      funext SelbergLFunction.riemannZeta_funVal]
    exact (differentiableAt_riemannZeta hs).differentiableWithinAt)

/-- The identically zero function fails `IsExtendedSelbergClass`. -/
theorem not_isExtendedSelbergClass_identicallyZero :
    ¬ SelbergLFunction.identicallyZero.toExtendedSelbergFunction.IsExtendedSelbergClass := by
  rintro ⟨_, _, ⟨s, _, hs⟩, _⟩; exact hs (SelbergLFunction.identicallyZero_funVal s)

/-- There exists an `ExtendedSelbergFunction` outside $\mathcal{S}^\sharp$. -/
theorem exists_not_isExtendedSelbergClass :
    ∃ F : ExtendedSelbergFunction, ¬ F.IsExtendedSelbergClass :=
  ⟨SelbergLFunction.identicallyZero.toExtendedSelbergFunction,
    not_isExtendedSelbergClass_identicallyZero⟩

/-- A Gamma factor with vanishing conductor fails `GammaFactor.IsAdmissible`. -/
theorem not_isAdmissible_zeroConductor :
    ¬ ({ omega := 1, conductor := 0, factors := 0 } : GammaFactor).IsAdmissible :=
  fun h ↦ lt_irrefl (0 : ℝ) h.conductor_pos

/-- A Gamma factor with vanishing root number fails `GammaFactor.IsAdmissible`. -/
theorem not_isAdmissible_zeroRootNumber :
    ¬ ({ omega := 0, conductor := 1, factors := 0 } : GammaFactor).IsAdmissible :=
  fun h ↦ by have hn := h.norm_omega; simp at hn

/-- An admissible Gamma factor with shift $\mu = 1$ fails `GammaFactor.IsReduced`. -/
theorem not_isReduced_shiftOne :
    ({ omega := 1, conductor := 1, factors := {(1, 1)} } : GammaFactor).IsAdmissible ∧
      ¬ ({ omega := 1, conductor := 1, factors := {(1, 1)} } : GammaFactor).IsReduced :=
  ⟨⟨by simp, zero_lt_one, fun p hp ↦ by
      simp only [Multiset.mem_singleton] at hp; subst hp; norm_num⟩,
   fun hred ↦ by have hlt := hred.shift_re_lt_one (p := (1, 1)) (by simp); norm_num at hlt⟩

end SelbergClass
