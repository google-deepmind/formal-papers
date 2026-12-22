module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Rectangular 2D Epstein Zeta Functions, Modular Symmetry, and Special Values

2D rectangular Epstein zeta functions $Z_{r_1, r_2}(s) = \sum_{(n,m)\neq(0,0)}
(r_1 n^2 + r_2 m^2)^{-s}$ and $Z_{r_1, r_2}^+(s) = \sum_{n,m=1}^\infty
(r_1 n^2 + r_2 m^2)^{-s}$ ($r_1, r_2 > 0$; Epstein 1903; Kirsten 2010): theta series,
quadrant Poisson summation, Mellin transforms, analytic continuation, and values at
$s = 0, -1/2$.

## Main declarations

- Theta & Poisson: `NumberTheory.rectThetaTail`, `NumberTheory.rectThetaSeries`,
  `NumberTheory.rectThetaSeries_inv`, `NumberTheory.rectThetaTail_mul_eq_poisson`,
  `NumberTheory.rectTwoVarTheta`, `NumberTheory.rectTwoVarTheta_inv`
- Zeta & Mellin: `NumberTheory.rectEpsteinLatticeZeta`, `NumberTheory.rectEpsteinQuadrantZeta`,
  `NumberTheory.rectEpsteinQuadrantZeta_eq`, `NumberTheory.rectEpsteinLatticeZeta_eq_mellin`
- Continuation & values: `NumberTheory.completedRectEpsteinLatticeZeta`,
  `NumberTheory.rectEpsteinLatticeZetaCont`, `NumberTheory.rectEpsteinQuadrantZetaCont`,
  `NumberTheory.rectEpsteinQuadrantZetaCont_neg_half`,
  `NumberTheory.rectEpsteinQuadrantZetaCont_zero`

## References

* Byron Droguett, Claudio Bórquez, *Casimir effect of a rough membrane in an Aether-like
  Lorentz-violating scenario*, arXiv:2404.13187 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology PaperLib.DirichletEta
open scoped Real

namespace NumberTheory

/-! ### Section 1: Rectangular Theta Series, Tail, and Quadrant Poisson Summation -/

/-- Rectangular theta tail $\psi_{\mathrm{rect}}(r, t) = \psi(t r / \pi)$. -/
def rectThetaTail (r t : ℝ) : ℝ := Real.riemannPsi (t * r / Real.pi)

/-- Unapplied definitional equality for `NumberTheory.rectThetaTail`. -/
theorem rectThetaTail_def :
    rectThetaTail = fun r t : ℝ ↦ Real.riemannPsi (t * r / Real.pi) := by rfl

/-- Evaluation formula for `NumberTheory.rectThetaTail`. -/
@[simp, grind =] theorem rectThetaTail_apply (r t : ℝ) :
    rectThetaTail r t = Real.riemannPsi (t * r / Real.pi) := by rfl

/-- Nonnegativity of `rectThetaTail` for all real parameters. -/
theorem rectThetaTail_nonneg (r t : ℝ) : 0 ≤ rectThetaTail r t := Real.riemannPsi_nonneg _

/-- Summability of $\sum_{n=0}^\infty e^{-t r (n+1)^2}$ for $r, t > 0$. -/
theorem summable_rectThetaTail {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Summable fun n : ℕ ↦ Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2) :=
  (Real.summable_exp_neg_pi_mul_sq_nat (div_pos (mul_pos ht hr) Real.pi_pos)).congr
    fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero]

/-- Series expansion `rectThetaTail r t = ∑' n : ℕ, Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2)`. -/
theorem rectThetaTail_eq_tsum (r t : ℝ) :
    rectThetaTail r t = ∑' n : ℕ, Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [rectThetaTail_apply, Real.riemannPsi_def]
  exact tsum_congr fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero]

/-- Rectangular Jacobi theta series $\vartheta_{\mathrm{rect}}(r, t) = \vartheta_3(t r / \pi)$. -/
def rectThetaSeries (r t : ℝ) : ℝ := Real.jacobiTheta₃ (t * r / Real.pi)

/-- Unapplied definitional equality for `NumberTheory.rectThetaSeries`. -/
theorem rectThetaSeries_def :
    rectThetaSeries = fun r t : ℝ ↦ Real.jacobiTheta₃ (t * r / Real.pi) := by rfl

/-- Evaluation formula for `NumberTheory.rectThetaSeries`. -/
@[simp, grind =] theorem rectThetaSeries_apply (r t : ℝ) :
    rectThetaSeries r t = Real.jacobiTheta₃ (t * r / Real.pi) := by rfl

/-- Summability of $\sum_{n \in \mathbb{Z}} e^{-t r n^2}$ for $r, t > 0$. -/
theorem summable_rectThetaSeries {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-t * r * (n : ℝ) ^ 2) :=
  (Real.summable_exp_neg_pi_mul_sq_int (div_pos (mul_pos ht hr) Real.pi_pos)).congr
    fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero]

/-- Series expansion `rectThetaSeries r t = ∑' n : ℤ, Real.exp (-t * r * (n : ℝ) ^ 2)`. -/
theorem rectThetaSeries_eq_tsum (r t : ℝ) :
    rectThetaSeries r t = ∑' n : ℤ, Real.exp (-t * r * (n : ℝ) ^ 2) := by
  rw [rectThetaSeries_apply, Real.jacobiTheta₃_def]
  exact tsum_congr fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero]

/-- Relation $\vartheta_{\mathrm{rect}}(r, t) = 1 + 2\,\psi_{\mathrm{rect}}(r, t)$. -/
theorem rectThetaSeries_eq_one_add_two_mul_rectThetaTail {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    rectThetaSeries r t = 1 + 2 * rectThetaTail r t :=
  Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (div_pos (mul_pos ht hr) Real.pi_pos)

/-- Modular inversion for `rectThetaSeries` ($r, t > 0$). -/
theorem rectThetaSeries_inv {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    rectThetaSeries r t = √(Real.pi / (t * r)) * rectThetaSeries (Real.pi ^ 2 / r) t⁻¹ := by
  rw [rectThetaSeries_apply, rectThetaSeries_apply,
    show t * r / Real.pi = 1 / (Real.pi / (t * r)) by field_simp [hr.ne', ht.ne'],
    show t⁻¹ * (Real.pi ^ 2 / r) / Real.pi = Real.pi / (t * r) by field_simp [hr.ne', ht.ne']]
  exact Real.jacobiTheta₃_inv (div_pos Real.pi_pos (mul_pos ht hr))

/-- Quadrant Poisson-summation integrand identity for $r_1, r_2, t > 0$. -/
theorem rectThetaTail_mul_eq_poisson {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) :
    rectThetaTail r₁ t * rectThetaTail r₂ t = 1 / 4 + Real.pi / (4 * t * √(r₁ * r₂)) *
        (1 + 2 * rectThetaTail (Real.pi ^ 2 / r₁) t⁻¹ + 2 * rectThetaTail (Real.pi ^ 2 / r₂) t⁻¹ +
          4 * rectThetaTail (Real.pi ^ 2 / r₁) t⁻¹ * rectThetaTail (Real.pi ^ 2 / r₂) t⁻¹) -
      √Real.pi / (4 * √t) * (1 / √r₁ + 1 / √r₂ + 2 / √r₁ * rectThetaTail (Real.pi ^ 2 / r₁) t⁻¹ +
        2 / √r₂ * rectThetaTail (Real.pi ^ 2 / r₂) t⁻¹) := by
  have hinv : ∀ r > 0, rectThetaTail r t = (Real.sqrt (Real.pi / (t * r)) *
      (1 + 2 * rectThetaTail (Real.pi ^ 2 / r) t⁻¹) - 1) / 2 := fun r hr ↦ by
    have h := rectThetaSeries_inv hr ht
    rw [rectThetaSeries_eq_one_add_two_mul_rectThetaTail hr ht,
      rectThetaSeries_eq_one_add_two_mul_rectThetaTail (by positivity) (by positivity)] at h
    linarith
  rw [hinv r₁ hr₁, hinv r₂ hr₂, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_mul ht.le, Real.sqrt_mul ht.le, Real.sqrt_mul hr₁.le]
  field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr hr₁).ne',
    (Real.sqrt_pos.mpr hr₂).ne', (Real.sqrt_pos.mpr (mul_pos hr₁ hr₂)).ne']
  ring_nf; rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt ht.le]; ring

/-! ### Section 2: 2D Rectangular Epstein Zeta Series and Mellin Representations -/

/-- Full 2D rectangular Epstein lattice zeta series $Z_{r_1, r_2}(s)$. -/
def rectEpsteinLatticeZeta (r₁ r₂ : ℝ) (s : ℂ) : ℂ := ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
  ((r₁ * (p.val.1 : ℝ) ^ 2 + r₂ * (p.val.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s)

/-- Unapplied definitional equality for `NumberTheory.rectEpsteinLatticeZeta`. -/
theorem rectEpsteinLatticeZeta_def : rectEpsteinLatticeZeta = fun (r₁ r₂ : ℝ) (s : ℂ) ↦
    ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
      ((r₁ * (p.val.1 : ℝ) ^ 2 + r₂ * (p.val.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) := by rfl

/-- Evaluation formula for `NumberTheory.rectEpsteinLatticeZeta`. -/
@[grind =] theorem rectEpsteinLatticeZeta_apply (r₁ r₂ : ℝ) (s : ℂ) :
    rectEpsteinLatticeZeta r₁ r₂ s = ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
      ((r₁ * (p.val.1 : ℝ) ^ 2 + r₂ * (p.val.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) := by rfl

/-- First-quadrant 2D rectangular Epstein zeta series $Z_{r_1, r_2}^+(s)$. -/
def rectEpsteinQuadrantZeta (r₁ r₂ : ℝ) (s : ℂ) : ℂ := ∑' p : ℕ × ℕ,
  ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s)

/-- Unapplied definitional equality for `NumberTheory.rectEpsteinQuadrantZeta`. -/
theorem rectEpsteinQuadrantZeta_def : rectEpsteinQuadrantZeta = fun (r₁ r₂ : ℝ) (s : ℂ) ↦
    ∑' p : ℕ × ℕ,
      ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) := by rfl

/-- Evaluation formula for `NumberTheory.rectEpsteinQuadrantZeta`. -/
@[grind =] theorem rectEpsteinQuadrantZeta_apply (r₁ r₂ : ℝ) (s : ℂ) :
    rectEpsteinQuadrantZeta r₁ r₂ s = ∑' p : ℕ × ℕ,
      ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) := by rfl

private lemma quadrant_form_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (p : ℕ × ℕ) :
    0 < r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by positivity

private lemma lattice_form_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (p : {p : ℤ × ℤ // p ≠ (0, 0)}) : 0 < r₁ * (p.val.1 : ℝ) ^ 2 + r₂ * (p.val.2 : ℝ) ^ 2 := by
  by_cases h1 : p.val.1 = 0
  · have h2 : p.val.2 ≠ 0 := fun h ↦ p.property (Prod.ext h1 h)
    nlinarith [sq_pos_of_ne_zero (Int.cast_ne_zero (α := ℝ).mpr h2), sq_nonneg (p.val.1 : ℝ)]
  · nlinarith [sq_pos_of_ne_zero (Int.cast_ne_zero (α := ℝ).mpr h1), sq_nonneg (p.val.2 : ℝ)]

private lemma summable_quadrant_rpow {r₁ r₂ σ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hσ : 1 < σ) :
    Summable fun p : ℕ × ℕ ↦
      (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
  have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ) := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr hσ)).congr fun n ↦ by
      rw [← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  refine ((h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    ((2 * Real.sqrt (r₁ * r₂)) ^ (-σ))).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  set x : ℝ := ((p.1 + 1 : ℕ) : ℝ); set y : ℝ := ((p.2 + 1 : ℕ) : ℝ)
  have ham : 2 * Real.sqrt (r₁ * r₂) * (x * y) ≤ r₁ * x ^ 2 + r₂ * y ^ 2 := by
    have h := sq_nonneg (Real.sqrt r₁ * x - Real.sqrt r₂ * y)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hr₁.le, Real.sq_sqrt hr₂.le] at h
    rw [Real.sqrt_mul hr₁.le]; nlinarith
  have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 * Real.sqrt (r₁ * r₂) * (x * y))
    ham (neg_nonpos.mpr (zero_lt_one.trans hσ).le)
  rwa [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.sqrt (r₁ * r₂)) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ x) (by positivity)] at hle

/-- Absolute convergence of `rectEpsteinQuadrantZeta` ($r_1, r_2 > 0$, $\mathrm{Re}(s) > 1$). -/
theorem summable_rectEpsteinQuadrantZeta {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) : Summable fun p : ℕ × ℕ ↦
      ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) :=
  .of_norm ((summable_quadrant_rpow hr₁ hr₂ hs).congr fun p ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (quadrant_form_pos hr₁ hr₂ p), Complex.neg_re])

private def nzInt (b : Bool) (n : ℕ) : ℤ := if b then (n + 1 : ℕ) else -((n + 1 : ℕ) : ℤ)

private def sgnNat (z : ℤ) : Bool × ℕ :=
  if 0 < z then (true, (z - 1).toNat) else (false, (-z - 1).toNat)

private lemma sgnNat_nzInt (b : Bool) (n : ℕ) : sgnNat (nzInt b n) = (b, n) := by
  cases b <;> simp [sgnNat, nzInt]

private lemma nzInt_sgnNat {z : ℤ} (hz : z ≠ 0) : nzInt (sgnNat z).1 (sgnNat z).2 = z := by
  by_cases h : 0 < z <;> simp [sgnNat, nzInt, h]; omega

private lemma nzInt_sq (b : Bool) (n : ℕ) :
    ((nzInt b n : ℤ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by cases b <;> simp [nzInt]; ring

private lemma nzInt_ne_zero (b) (n) : nzInt b n ≠ 0 := by cases b <;> (dsimp [nzInt]; omega)

private def latticeEquiv :
    (Bool × ℕ) ⊕ (Bool × ℕ) ⊕ (Bool × Bool × ℕ × ℕ) ≃ {p : ℤ × ℤ // p ≠ (0, 0)} where
  toFun
    | .inl (b, m) => ⟨(0, nzInt b m), by simp [nzInt_ne_zero]⟩
    | .inr (.inl (b, n)) => ⟨(nzInt b n, 0), by simp [nzInt_ne_zero]⟩
    | .inr (.inr (b₁, b₂, n, m)) => ⟨(nzInt b₁ n, nzInt b₂ m), by simp [nzInt_ne_zero]⟩
  invFun p := if p.val.1 = 0 then .inl (sgnNat p.val.2)
    else if p.val.2 = 0 then .inr (.inl (sgnNat p.val.1))
    else .inr (.inr ((sgnNat p.val.1).1, (sgnNat p.val.2).1, (sgnNat p.val.1).2,
        (sgnNat p.val.2).2))
  left_inv | .inl _ | .inr (.inl _) | .inr (.inr _) => by simp [nzInt_ne_zero, sgnNat_nzInt]
  right_inv p := by
    obtain ⟨⟨n, m⟩, hnm⟩ := p; dsimp only; split_ifs with hn hm
    · ext <;> simp [hn, nzInt_sgnNat fun hm0 ↦ hnm (Prod.ext hn hm0)]
    · ext <;> simp [hm, nzInt_sgnNat hn]
    · ext <;> simp [nzInt_sgnNat hn, nzInt_sgnNat hm]

private lemma bool_snd_sum {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] {g : α → M} (hg : Summable g) :
    Summable (fun p : Bool × α ↦ g p.2) ∧ ∑' p : Bool × α, g p.2 = 2 • ∑' a : α, g a :=
  ⟨(Equiv.boolProdEquivSum α).symm.summable_iff.mp (Summable.sum _ hg hg), by
    rw [← (Equiv.boolProdEquivSum α).symm.tsum_eq,
      Summable.tsum_sum (f := fun c ↦ g ((Equiv.boolProdEquivSum α).symm c).2) hg hg]
    simp [Equiv.boolProdEquivSum, two_nsmul]⟩

private lemma summable_axis_rpow {r σ : ℝ} (hr : 0 < r) (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ (r * ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
  have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ))).congr fun n ↦ by
      rw [← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  refine (h1.mul_left (r ^ (-σ))).congr fun n ↦ ?_
  rw [Real.mul_rpow hr.le (sq_nonneg _), ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2,
    ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring

private lemma lattice_sum_split {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] {g : ℝ → ℝ → M}
    (h₂ : Summable fun n : ℕ ↦ g 0 (((n + 1 : ℕ) : ℝ) ^ 2))
    (h₁ : Summable fun n : ℕ ↦ g (((n + 1 : ℕ) : ℝ) ^ 2) 0)
    (hq : Summable fun p : ℕ × ℕ ↦ g (((p.1 + 1 : ℕ) : ℝ) ^ 2) (((p.2 + 1 : ℕ) : ℝ) ^ 2)) :
    (Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦ g ((p.val.1 : ℝ) ^ 2) ((p.val.2 : ℝ) ^ 2)) ∧
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, g ((p.val.1 : ℝ) ^ 2) ((p.val.2 : ℝ) ^ 2) =
        2 • (∑' n : ℕ, g 0 (((n + 1 : ℕ) : ℝ) ^ 2)) + 2 • (∑' n : ℕ, g (((n + 1 : ℕ) : ℝ) ^ 2) 0)
          + 4 • (∑' p : ℕ × ℕ, g (((p.1 + 1 : ℕ) : ℝ) ^ 2) (((p.2 + 1 : ℕ) : ℝ) ^ 2)) := by
  let G : (Bool × ℕ) ⊕ (Bool × ℕ) ⊕ (Bool × Bool × ℕ × ℕ) → M
    | .inl x => g 0 (((x.2 + 1 : ℕ) : ℝ) ^ 2) | .inr (.inl x) => g (((x.2 + 1 : ℕ) : ℝ) ^ 2) 0
    | .inr (.inr x) => g (((x.2.2.1 + 1 : ℕ) : ℝ) ^ 2) (((x.2.2.2 + 1 : ℕ) : ℝ) ^ 2)
  have hG : ∀ x, g (((latticeEquiv x).val.1 : ℝ) ^ 2) (((latticeEquiv x).val.2 : ℝ) ^ 2) = G x := by
    rintro (⟨b, m⟩ | ⟨b, n⟩ | ⟨b₁, b₂, n, m⟩) <;> simp [G, latticeEquiv, nzInt_sq]
  obtain ⟨hs1, ht1⟩ := bool_snd_sum h₂; obtain ⟨hs2, ht2⟩ := bool_snd_sum h₁
  obtain ⟨hs3a, ht3a⟩ := bool_snd_sum hq; obtain ⟨hs3, ht3⟩ := bool_snd_sum hs3a
  refine ⟨latticeEquiv.summable_iff.mp ((Summable.sum G hs1 (Summable.sum _ hs2 hs3)).congr
    fun x ↦ (hG x).symm), ?_⟩
  rw [← latticeEquiv.tsum_eq, tsum_congr hG, Summable.tsum_sum hs1 (Summable.sum _ hs2 hs3),
    Summable.tsum_sum (f := fun i ↦ G (.inr i)) hs2 hs3]
  dsimp only [G]; rw [ht1, ht2, ht3, ht3a, two_nsmul (2 • _), ← add_nsmul, ← add_assoc]

/-- Absolute convergence of `rectEpsteinLatticeZeta` ($r_1, r_2 > 0$, $\mathrm{Re}(s) > 1$). -/
theorem summable_rectEpsteinLatticeZeta {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) : Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
      ((r₁ * (p.val.1 : ℝ) ^ 2 + r₂ * (p.val.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) :=
  .of_norm ((lattice_sum_split (g := fun a b : ℝ ↦ (r₁ * a + r₂ * b) ^ (-s.re))
    ((summable_axis_rpow hr₂ hs).congr fun _ ↦ by rw [mul_zero, zero_add])
    ((summable_axis_rpow hr₁ hs).congr fun _ ↦ by rw [mul_zero, add_zero])
    (summable_quadrant_rpow hr₁ hr₂ hs)).1.congr fun p ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lattice_form_pos hr₁ hr₂ p), Complex.neg_re])

/-- Decomposition of `rectEpsteinQuadrantZeta` into `rectEpsteinLatticeZeta` and axial terms. -/
theorem rectEpsteinQuadrantZeta_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) : rectEpsteinQuadrantZeta r₁ r₂ s =
      (rectEpsteinLatticeZeta r₁ r₂ s - 2 * (r₁ : ℂ) ^ (-s) * riemannZeta (2 * s) -
        2 * (r₂ : ℂ) ^ (-s) * riemannZeta (2 * s)) / 4 := by
  have hs2 : 1 < (2 * s).re := by rw [Complex.mul_re]; norm_num; linarith
  have hax : ∀ r > 0, (∑' k : ℕ, ((r * ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s)) =
      (r : ℂ) ^ (-s) * riemannZeta (2 * s) := fun r hr ↦ by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs2, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hr.le, one_div,
      ← Complex.cpow_neg, show ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) by norm_num,
      ← Complex.cpow_mul_ofReal_nonneg (by positivity) 2 (-s), Complex.ofReal_natCast,
      Nat.cast_add, Nat.cast_one, Complex.ofReal_ofNat, show (2 : ℂ) * -s = -(2 * s) by ring,
      Complex.cpow_neg]
  have hsplit := (lattice_sum_split (g := fun a b : ℝ ↦ ((r₁ * a + r₂ * b : ℝ) : ℂ) ^ (-s))
    (.of_norm ((summable_axis_rpow hr₂ hs).congr fun n ↦ by rw [mul_zero, zero_add,
      Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hr₂ (by positivity)), Complex.neg_re]))
    (.of_norm ((summable_axis_rpow hr₁ hs).congr fun n ↦ by rw [mul_zero, add_zero,
      Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hr₁ (by positivity)), Complex.neg_re]))
    (summable_rectEpsteinQuadrantZeta hr₁ hr₂ hs)).2
  simp only [mul_zero, add_zero, zero_add] at hsplit
  rw [rectEpsteinLatticeZeta_apply, hsplit, ← rectEpsteinQuadrantZeta_apply, hax r₁ hr₁,
    hax r₂ hr₂]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma integrableOn_cpow_mul_exp_neg_mul {s : ℂ} {Q : ℝ} (hs : 0 < s.re) (hQ : 0 < Q) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-Q * t) : ℂ)) (Ioi 0) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Real.exp (-x) : ℂ)) (Ioi (Q * 0)) :=
    by rw [mul_zero]; exact (Complex.GammaIntegral_convergent hs).congr_fun (fun x _ ↦ by
      dsimp only; rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]) measurableSet_Ioi
  have hne : (Q : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or, Complex.ofReal_eq_zero]; exact Or.inl hQ.ne'
  have hcm : IntegrableOn (fun x : ℝ ↦ ((Q : ℂ) ^ (s - 1))⁻¹ * ((Q * x : ℝ) ^ (s - 1) *
      (Real.exp (-(Q * x)) : ℂ))) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff _ 0 hQ).mpr hgam).const_mul _
  exact hcm.congr_fun (fun t _ ↦ by dsimp only; rw [Complex.ofReal_mul,
    Complex.ofReal_mul_cpow hQ.le, mul_assoc, neg_mul,
    ← mul_assoc _ ((Q : ℂ) ^ (s - 1)), inv_mul_cancel₀ hne, one_mul]) measurableSet_Ioi

private lemma mellin_tsum_exp_neg_mul {ι : Type*} [Countable ι] {Q : ι → ℝ}
    (hQ : ∀ i, 0 < Q i) {s : ℂ} (hs : 0 < s.re) (hQ_sum : Summable fun i ↦ Q i ^ (-s.re))
    {θ : ℝ → ℝ}
    (hθ : ∀ t > 0, Summable (fun i ↦ Real.exp (-Q i * t)) ∧ θ t = ∑' i, Real.exp (-Q i * t)) :
    ∑' i, (Q i : ℂ) ^ (-s) =
      (Complex.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (θ t : ℂ) := by
  let F : ι → ℝ → ℂ := fun i t ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-Q i * t) : ℂ)
  have htsum := integral_tsum_of_summable_integral_norm
    (fun i ↦ integrableOn_cpow_mul_exp_neg_mul hs (hQ i)) ((hQ_sum.mul_left (Real.Gamma s.re)
      ).congr fun i ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioi (f := fun t : ℝ ↦ ‖F i t‖) (g := fun t ↦
          t ^ (s.re - 1) * Real.exp (-(Q i * t))) fun t ht ↦ by
            dsimp only [F]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
              Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              neg_mul],
          Real.integral_rpow_mul_exp_neg_mul_Ioi hs (hQ i), one_div, Real.inv_rpow (hQ i).le,
          ← Real.rpow_neg (hQ i).le, mul_comm])
  have hLHS : ∑' i, ∫ t in Ioi (0 : ℝ), F i t = Complex.Gamma s * ∑' i, (Q i : ℂ) ^ (-s) := by
    rw [← tsum_mul_left]; refine tsum_congr fun i ↦ ?_
    rw [show F i = fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((Q i : ℂ) * (t : ℂ))) from
        funext fun t ↦ by simp [F, Complex.ofReal_exp, neg_mul],
      Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (hQ i), mul_comm, one_div,
      Complex.inv_cpow_ofReal_nonneg (hQ i).le, Complex.cpow_neg]
  have hrw :
      ∫ t in Ioi (0 : ℝ), ∑' i, F i t = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (θ t : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      obtain ⟨hR, hθt⟩ := hθ t ht
      simp only [F, (Complex.summable_ofReal.mpr hR).tsum_mul_left, ← Complex.ofReal_tsum, hθt]
  rw [htsum, hrw] at hLHS
  exact (eq_inv_mul_iff_mul_eq₀ (Complex.Gamma_ne_zero_of_re_pos hs)).mpr hLHS.symm

private lemma summable_exp_quadrant_and_tsum {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ht : 0 < t) : Summable (fun p : ℕ × ℕ ↦
        Real.exp (-(r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) * t)) ∧
      rectThetaTail r₁ t * rectThetaTail r₂ t = ∑' p : ℕ × ℕ,
        Real.exp (-(r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) * t) := by
  have hs1 := summable_rectThetaTail hr₁ ht; have hs2 := summable_rectThetaTail hr₂ ht
  have hprod := hs1.mul_of_nonneg hs2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have heq : ∀ p : ℕ × ℕ, Real.exp (-t * r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2) *
      Real.exp (-t * r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) = Real.exp (-(r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
        r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) * t) := fun p ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [rectThetaTail_eq_tsum, rectThetaTail_eq_tsum, hs1.tsum_mul_tsum hs2 hprod]
  exact ⟨hprod.congr heq, tsum_congr heq⟩

/-- Mellin integral for `rectEpsteinQuadrantZeta` ($r_1, r_2 > 0$, $\mathrm{Re}(s) > 1$). -/
theorem rectEpsteinQuadrantZeta_eq_mellin {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) : rectEpsteinQuadrantZeta r₁ r₂ s = (Complex.Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (s - 1) * ((rectThetaTail r₁ t * rectThetaTail r₂ t : ℝ) : ℂ) :=
  mellin_tsum_exp_neg_mul (quadrant_form_pos hr₁ hr₂) (zero_lt_one.trans hs)
    (summable_quadrant_rpow hr₁ hr₂ hs) fun _ ht ↦ summable_exp_quadrant_and_tsum hr₁ hr₂ ht

/-- Mellin integral for `rectEpsteinLatticeZeta` ($r_1, r_2 > 0$, $\mathrm{Re}(s) > 1$). -/
theorem rectEpsteinLatticeZeta_eq_mellin {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) : rectEpsteinLatticeZeta r₁ r₂ s = (Complex.Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (s - 1) * ((rectThetaSeries r₁ t * rectThetaSeries r₂ t - 1 : ℝ) : ℂ) := by
  refine mellin_tsum_exp_neg_mul (lattice_form_pos hr₁ hr₂) (zero_lt_one.trans hs)
    ((summable_rectEpsteinLatticeZeta hr₁ hr₂ hs).norm.congr fun p ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lattice_form_pos hr₁ hr₂ p), Complex.neg_re])
    fun t ht ↦ ?_
  obtain ⟨hq, heq⟩ := summable_exp_quadrant_and_tsum hr₁ hr₂ ht
  have hsplit := lattice_sum_split (g := fun a b : ℝ ↦ Real.exp (-(r₁ * a + r₂ * b) * t))
    ((summable_rectThetaTail hr₂ ht).congr fun n ↦ by congr 1; ring)
    ((summable_rectThetaTail hr₁ ht).congr fun n ↦ by congr 1; ring) hq
  refine ⟨hsplit.1, ?_⟩; simp only [mul_zero, add_zero, zero_add] at hsplit
  have hmul : ∀ r : ℝ, (∑' n : ℕ, Real.exp (-(r * ((n + 1 : ℕ) : ℝ) ^ 2) * t)) =
      rectThetaTail r t := fun r ↦ (rectThetaTail_eq_tsum r t).symm ▸
        tsum_congr fun n ↦ by congr 1; ring
  rw [hsplit.2, rectThetaSeries_eq_one_add_two_mul_rectThetaTail hr₁ ht,
    rectThetaSeries_eq_one_add_two_mul_rectThetaTail hr₂ ht, ← heq, hmul r₁, hmul r₂]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-! ### Section 3: Analytic Continuation, Functional Equation, and Special Values -/

/-- Symmetric two-variable theta kernel $\vartheta_3(v \alpha)\,\vartheta_3(v / \alpha)$. -/
def rectTwoVarTheta (α v : ℝ) : ℝ := Real.jacobiTheta₃ (v * α) * Real.jacobiTheta₃ (v / α)

/-- Unapplied definitional equality for `NumberTheory.rectTwoVarTheta`. -/
theorem rectTwoVarTheta_def : rectTwoVarTheta = fun α v : ℝ ↦
    Real.jacobiTheta₃ (v * α) * Real.jacobiTheta₃ (v / α) := by rfl

/-- Evaluation formula for `NumberTheory.rectTwoVarTheta`. -/
@[simp, grind =] theorem rectTwoVarTheta_apply (α v : ℝ) :
    rectTwoVarTheta α v = Real.jacobiTheta₃ (v * α) * Real.jacobiTheta₃ (v / α) := by rfl

/-- Parameter-inversion symmetry `rectTwoVarTheta (1 / α) v = rectTwoVarTheta α v`. -/
theorem rectTwoVarTheta_recip (α v : ℝ) : rectTwoVarTheta (1 / α) v = rectTwoVarTheta α v := by
  simp only [rectTwoVarTheta_apply, one_div, div_inv_eq_mul, ← div_eq_mul_inv]; ring

/-- Modular inversion `rectTwoVarTheta α (1 / v) = v * rectTwoVarTheta α v` ($\alpha, v > 0$). -/
theorem rectTwoVarTheta_inv {α v : ℝ} (hα : 0 < α) (hv : 0 < v) :
    rectTwoVarTheta α (1 / v) = v * rectTwoVarTheta α v := by
  rw [rectTwoVarTheta_apply, rectTwoVarTheta_apply,
    show 1 / v * α = 1 / (v / α) by field_simp [hv.ne', hα.ne'],
    show 1 / v / α = 1 / (v * α) by field_simp [hv.ne', hα.ne'],
    Real.jacobiTheta₃_inv (div_pos hv hα), Real.jacobiTheta₃_inv (mul_pos hv hα)]
  have hsq : Real.sqrt (v / α) * Real.sqrt (v * α) = v := by
    rw [← Real.sqrt_mul (div_pos hv hα).le, show v / α * (v * α) = v ^ 2 by field_simp [hα.ne'],
      Real.sqrt_sq hv.le]
  linear_combination Real.jacobiTheta₃ (v * α) * Real.jacobiTheta₃ (v / α) * hsq

private lemma rectTwoVarTheta_eq_rectThetaSeries {r₁ r₂ v : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    rectTwoVarTheta √(r₁ / r₂) v = rectThetaSeries r₁ (Real.pi * v / √(r₁ * r₂)) *
      rectThetaSeries r₂ (Real.pi * v / √(r₁ * r₂)) := by
  have := (Real.sqrt_pos.mpr hr₁).ne'; have := (Real.sqrt_pos.mpr hr₂).ne'
  rw [rectTwoVarTheta_apply, rectThetaSeries_apply, rectThetaSeries_apply, Real.sqrt_div hr₁.le,
    Real.sqrt_mul hr₁.le, show v * (√r₁ / √r₂) = Real.pi * v / (√r₁ * √r₂) * r₁ / Real.pi by
      field_simp; rw [Real.sq_sqrt hr₁.le], show v / (√r₁ / √r₂) =
      Real.pi * v / (√r₁ * √r₂) * r₂ / Real.pi by field_simp; rw [Real.sq_sqrt hr₂.le]]

/-- Smoothness of `rectTwoVarTheta α` on $(0, \infty)$ for $\alpha > 0$. -/
theorem contDiffOn_rectTwoVarTheta {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ ⊤ (rectTwoVarTheta α) (Ioi 0) :=
  ((Real.contDiffOn_jacobiTheta₃.comp (contDiff_id.mul contDiff_const).contDiffOn
      fun _ hv ↦ mul_pos hv hα).mul (Real.contDiffOn_jacobiTheta₃.comp
      (contDiff_id.div_const α).contDiffOn fun _ hv ↦ div_pos hv hα)).congr fun _ _ ↦ rfl

/-- Exponential decay of `rectTwoVarTheta α v - 1` on $[1, \infty)$ ($\alpha > 0$). -/
theorem exists_rectTwoVarTheta_sub_one_le_mul_exp {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ δ > 0, ∀ v ≥ (1 : ℝ), |rectTwoVarTheta α v - 1| ≤ C * Real.exp (-δ * v) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := Real.exists_riemannPsi_le_mul_exp hα
  obtain ⟨C₂, hC₂, hb₂⟩ := Real.exists_riemannPsi_le_mul_exp (one_div_pos.mpr hα)
  let δ := Real.pi * min α (1 / α)
  refine ⟨2 * C₁ + 2 * C₂ + 4 * C₁ * C₂, by positivity, δ,
    mul_pos Real.pi_pos (lt_min hα (one_div_pos.mpr hα)), fun v hv ↦ ?_⟩
  have hv0 := zero_lt_one.trans_le hv
  have hψ₁ := hb₁ (v * α) (le_mul_of_one_le_left hα.le hv)
  have hvα : v / α = v * (1 / α) := by ring
  have hψ₂ := hb₂ (v / α) (hvα ▸ le_mul_of_one_le_left (by positivity) hv)
  have h1 := Real.riemannPsi_nonneg (v * α); have h2 := Real.riemannPsi_nonneg (v / α)
  have hexp : ∀ r : ℝ, min α (1 / α) ≤ r → Real.exp (-Real.pi * (v * r)) ≤ Real.exp (-δ * v) :=
    fun r hr ↦ Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le])
  have hb1 : Real.riemannPsi (v * α) ≤ C₁ * Real.exp (-δ * v) :=
    hψ₁.trans (mul_le_mul_of_nonneg_left (hexp α (min_le_left _ _)) hC₁.le)
  have hb2 : Real.riemannPsi (v / α) ≤ C₂ * Real.exp (-δ * v) :=
    hψ₂.trans (mul_le_mul_of_nonneg_left (hvα ▸ hexp (1 / α) (min_le_right _ _)) hC₂.le)
  have hψ₂_le := hψ₂.trans (mul_le_of_le_one_right hC₂.le
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, div_pos hv0 hα])))
  rw [rectTwoVarTheta_apply, Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (mul_pos hv0 hα),
    Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (div_pos hv0 hα),
    show (1 + 2 * Real.riemannPsi (v * α)) * (1 + 2 * Real.riemannPsi (v / α)) - 1 =
      2 * Real.riemannPsi (v * α) + 2 * Real.riemannPsi (v / α) +
        4 * Real.riemannPsi (v * α) * Real.riemannPsi (v / α) by ring,
    abs_of_nonneg (by positivity)]
  exact (by gcongr : _ ≤ 2 * (C₁ * Real.exp (-δ * v)) + 2 * (C₂ * Real.exp (-δ * v)) +
    4 * (C₁ * Real.exp (-δ * v)) * C₂).trans_eq (by ring)

/-- Completed rectangular Epstein lattice zeta via Riemann's symmetric split on $(1, \infty)$. -/
def completedRectEpsteinLatticeZeta (r₁ r₂ : ℝ) (s : ℂ) : ℂ :=
  (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (s - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) +
  (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ ((1 - s) - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) -
  1 / s - 1 / (1 - s)

/-- Unapplied definitional equality for `NumberTheory.completedRectEpsteinLatticeZeta`. -/
theorem completedRectEpsteinLatticeZeta_def : completedRectEpsteinLatticeZeta = fun r₁ r₂ s ↦
  (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (s - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) +
  (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ ((1 - s) - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) -
  1 / s - 1 / (1 - s) := by rfl

/-- Evaluation formula for `NumberTheory.completedRectEpsteinLatticeZeta`. -/
@[grind =] theorem completedRectEpsteinLatticeZeta_apply (r₁ r₂ : ℝ) (s : ℂ) :
  completedRectEpsteinLatticeZeta r₁ r₂ s = (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (s - 1) *
    ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) + (∫ v in Ioi (1 : ℝ), (v : ℂ) ^
    ((1 - s) - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) - 1 / s - 1 / (1 - s) := by rfl

/-- Functional equation of `completedRectEpsteinLatticeZeta` under $s \mapsto 1 - s$. -/
theorem completedRectEpsteinLatticeZeta_one_sub (r₁ r₂ : ℝ) (s : ℂ) :
    completedRectEpsteinLatticeZeta r₁ r₂ (1 - s) = completedRectEpsteinLatticeZeta r₁ r₂ s := by
  simp only [completedRectEpsteinLatticeZeta_apply, sub_sub_cancel]; ring

/-- Dual-lattice invariance of `completedRectEpsteinLatticeZeta` under $r_i \mapsto \pi^2/r_i$. -/
theorem completedRectEpsteinLatticeZeta_dual {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (s : ℂ) :
    completedRectEpsteinLatticeZeta (Real.pi ^ 2 / r₁) (Real.pi ^ 2 / r₂) s =
      completedRectEpsteinLatticeZeta r₁ r₂ s := by
  have hα : √((Real.pi ^ 2 / r₁) / (Real.pi ^ 2 / r₂)) = 1 / √(r₁ / r₂) := by
    rw [show (Real.pi ^ 2 / r₁) / (Real.pi ^ 2 / r₂) = (r₁ / r₂)⁻¹ by
      field_simp [hr₁.ne', hr₂.ne'], Real.sqrt_inv, one_div]
  simp only [completedRectEpsteinLatticeZeta_apply, hα, rectTwoVarTheta_recip]

private lemma integrableOn_rpow_mul_exp_Ioi_one (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun v : ℝ ↦ v ^ r * Real.exp (-δ * v)) (Ioi 1) := by
  have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ max r 0) (Ioi (δ * 0)) := by
    rw [mul_zero]; exact (Real.GammaIntegral_convergent (by positivity : 0 < max r 0 + 1)
      ).congr_fun (fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
  have h2 : IntegrableOn
      (fun v : ℝ ↦ δ ^ (-max r 0) * (Real.exp (-(δ * v)) * (δ * v) ^ max r 0)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff _ 0 hδ).mpr hg).const_mul _
  refine (h2.mono_set (Ioi_subset_Ioi zero_le_one)).mono' ((continuousOn_id.rpow_const fun _ hv ↦
    Or.inl (zero_lt_one.trans hv).ne').mul (continuousOn_const.mul continuousOn_id).rexp
    |>.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono
      fun v hv ↦ ?_)
  have hv0 := zero_lt_one.trans hv
  rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow hδ.le hv0.le, ← mul_assoc, ← mul_assoc,
    mul_comm (δ ^ (-max r 0)) _, mul_assoc _ (δ ^ (-max r 0)), ← Real.rpow_add hδ, neg_add_cancel,
    Real.rpow_zero, mul_one, mul_comm (Real.exp _), neg_mul]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hv.le (le_max_left r 0))
    (Real.exp_pos _).le

private lemma continuousOn_rectThetaSubOne {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun v : ℝ ↦ ((rectTwoVarTheta α v - 1 : ℝ) : ℂ)) (Ioi 1) :=
  Complex.continuous_ofReal.continuousOn.comp (((contDiffOn_rectTwoVarTheta hα).continuousOn.mono
    (Ioi_subset_Ioi zero_le_one)).sub continuousOn_const) (mapsTo_image _ _)

private lemma integrableOn_rectHalfMellin {α : ℝ} (hα : 0 < α) (s : ℂ) :
    IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (s - 1) * ((rectTwoVarTheta α v - 1 : ℝ) : ℂ))
      (Ioi 1) := by
  obtain ⟨C, _, δ, hδ, hbd⟩ := exists_rectTwoVarTheta_sub_one_le_mul_exp hα
  refine ((integrableOn_rpow_mul_exp_Ioi_one (s.re - 1) hδ).const_mul C).mono'
    (((continuousOn_of_forall_continuousAt fun v hv ↦ Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans hv).ne')).mul (continuousOn_rectThetaSubOne hα)
      ).aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono
        fun v hv ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hv), Complex.sub_re,
    Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hbd v hv.le)
    (Real.rpow_nonneg (zero_lt_one.trans hv).le _)).trans_eq (by ring)

private lemma differentiable_rectHalfMellin {α : ℝ} (hα : 0 < α) :
    Differentiable ℂ fun s : ℂ ↦
      ∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (s - 1) * ((rectTwoVarTheta α v - 1 : ℝ) : ℂ) := by
  intro s₀; obtain ⟨C, _, δ, hδ, hbd⟩ := exists_rectTwoVarTheta_sub_one_le_mul_exp hα
  let F : ℂ → ℝ → ℂ := fun z v ↦ (v : ℂ) ^ (z - 1) * ((rectTwoVarTheta α v - 1 : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ :=
    fun z v ↦ (v : ℂ) ^ (z - 1) * (Real.log v : ℂ) * ((rectTwoVarTheta α v - 1 : ℝ) : ℂ)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 1)) :=
    (((continuousOn_of_forall_continuousAt fun v hv ↦ Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans hv).ne')).mul (Complex.continuous_ofReal.continuousOn.comp
      (Real.continuousOn_log.mono fun _ hv ↦ (zero_lt_one.trans hv).ne') (mapsTo_image _ _))).mul
      (continuousOn_rectThetaSubOne hα)).aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ v ∂volume.restrict (Ioi (1 : ℝ)),
      ∀ z ∈ Metric.ball s₀ 1, ‖F' z v‖ ≤ C * (v ^ (s₀.re + 1) * Real.exp (-δ * v)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv z hz ↦ ?_
    have hv0 := zero_lt_one.trans hv
    have hz_re : z.re - 1 ≤ s₀.re := by
      linarith [(Complex.re_le_norm (z - s₀)).trans
        (Complex.dist_eq z s₀ ▸ (Metric.mem_ball.mp hz).le), Complex.sub_re z s₀]
    simp only [F', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.sub_re,
      Complex.one_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hv.le)]
    exact (mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hv.le hz_re)
      ((Real.log_le_sub_one_of_pos hv0).trans (by linarith)) (Real.log_nonneg hv.le)
      (Real.rpow_nonneg hv0.le _)) (hbd v hv.le) (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hv0.le _) hv0.le)).trans_eq
        (by rw [Real.rpow_add hv0, Real.rpow_one]; ring)
  have h_diff : ∀ᵐ v ∂volume.restrict (Ioi (1 : ℝ)),
      ∀ z ∈ Metric.ball s₀ 1, HasDerivAt (F · v) (F' z v) z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v hv z _ ↦ HasDerivAt.mul_const (by
      convert ((hasDerivAt_id' z).sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr
        (zero_lt_one.trans hv).ne')) using 1
      rw [Complex.ofReal_log (zero_lt_one.trans hv).le]; ring) _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (integrableOn_rectHalfMellin hα z).1)
    (integrableOn_rectHalfMellin hα s₀) hF'_meas h_bound
    ((integrableOn_rpow_mul_exp_Ioi_one (s₀.re + 1) hδ).const_mul C) h_diff).2.differentiableAt

/-- Differentiability of `completedRectEpsteinLatticeZeta r₁ r₂` away from $\{0, 1\}$. -/
theorem differentiableOn_completedRectEpsteinLatticeZeta {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    DifferentiableOn ℂ (completedRectEpsteinLatticeZeta r₁ r₂) ({0, 1} : Set ℂ)ᶜ := by
  have hd := differentiable_rectHalfMellin (Real.sqrt_pos.mpr (div_pos hr₁ hr₂))
  intro s hs
  have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
  exact ((((hd s).add ((hd (1 - s)).comp s ((differentiableAt_const 1).sub
    differentiableAt_id))).sub ((differentiableAt_const 1).div differentiableAt_id hs0)).sub
    ((differentiableAt_const 1).div ((differentiableAt_const 1).sub differentiableAt_id)
      (sub_ne_zero.mpr hs1.symm))).differentiableWithinAt

/-- Identification of `completedRectEpsteinLatticeZeta` for $\mathrm{Re}(s) > 1$. -/
theorem completedRectEpsteinLatticeZeta_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) :
    completedRectEpsteinLatticeZeta r₁ r₂ s =
      (Real.pi : ℂ) ^ (-s) * ((r₁ * r₂ : ℝ) : ℂ) ^ (s / 2) * Complex.Gamma s *
        rectEpsteinLatticeZeta r₁ r₂ s := by
  have hα := Real.sqrt_pos.mpr (div_pos hr₁ hr₂)
  let θ : ℝ → ℂ := fun v ↦ ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)
  let h : ℝ → ℂ := (Ioi (1 : ℝ)).indicator θ
  let g : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun v : ℝ ↦ (v : ℂ) ^ (-1 : ℂ) - 1
  have hmellin_θ : mellin θ s = (Real.pi : ℂ) ^ (-s) * ((r₁ * r₂ : ℝ) : ℂ) ^ (s / 2) *
      Complex.Gamma s * rectEpsteinLatticeZeta r₁ r₂ s := by
    let f : ℝ → ℂ := fun t ↦ ((rectThetaSeries r₁ t * rectThetaSeries r₂ t - 1 : ℝ) : ℂ)
    have hm_f : mellin f s = Complex.Gamma s * rectEpsteinLatticeZeta r₁ r₂ s := by
      rw [rectEpsteinLatticeZeta_eq_mellin hr₁ hr₂ hs, ← mul_assoc,
        mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)), one_mul]; rfl
    rw [show θ = fun v ↦ f (Real.pi / √(r₁ * r₂) * v) from funext fun v ↦ by
        simp only [θ, f, rectTwoVarTheta_eq_rectThetaSeries hr₁ hr₂]; ring_nf,
      mellin_comp_mul_left f s (by positivity), smul_eq_mul, hm_f, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg Real.pi_pos.le (by positivity), div_eq_mul_inv,
      Complex.cpow_neg ↑√(r₁ * r₂) s, inv_inv, Real.sqrt_eq_rpow,
      ← Complex.cpow_mul_ofReal_nonneg (mul_pos hr₁ hr₂).le (1 / 2) s,
      show ((1 / 2 : ℝ) : ℂ) * s = s / 2 by push_cast; ring]; ring
  have hconv_h : ∀ z : ℂ, MellinConvergent h z := fun z ↦
    ((integrableOn_indicator_iff (measurableSet_Ioi (a := (1 : ℝ))).nullMeasurableSet).mpr
      ((integrableOn_rectHalfMellin hα z).mono_set inter_subset_left)).congr_fun
      (fun v _ ↦ by simp only [h, θ, indicator_mul_right]; rfl) measurableSet_Ioi
  have hconv_inv : MellinConvergent (fun v : ℝ ↦ (v : ℂ) ^ (-1 : ℂ) * h (1 / v)) s :=
    (MellinConvergent.cpow_smul.mpr (by
      rw [← sub_eq_add_neg, MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0),
        show (s - 1) / (-1 : ℝ) = 1 - s by push_cast; ring]; exact hconv_h (1 - s))).congr_fun
      (fun v _ ↦ by simp only [smul_eq_mul, Real.rpow_neg_one, one_div]) measurableSet_Ioi
  have hmellin_inv :
      mellin (fun v : ℝ ↦ (v : ℂ) ^ (-1 : ℂ) * h (1 / v)) s = mellin h (1 - s) := by
    have h2 := mellin_cpow_smul (fun v : ℝ ↦ h (1 / v)) s (-1 : ℂ)
    rw [show s + (-1 : ℂ) = -(1 - s) by ring, show mellin (fun v : ℝ ↦ h (1 / v)) (-(1 - s)) =
      mellin h (1 - s) by simpa only [one_div, neg_neg] using mellin_comp_inv h (-(1 - s))] at h2
    simpa only [smul_eq_mul] using h2
  have hhasMellin_g : HasMellin g s (-1 / s - 1 / (1 - s)) := by
    have hg1 := hasMellin_cpow_Ioc (-1 : ℂ) (s := s) (by simpa using hs)
    have hg2 := hasMellin_one_Ioc (s := s) (zero_lt_one.trans hs)
    have hsub := hasMellin_sub hg1.1 hg2.1
    rw [hg1.2, hg2.2, ← Set.indicator_sub] at hsub; refine ⟨hsub.1, hsub.2.trans ?_⟩
    have := Complex.ne_zero_of_one_lt_re hs
    have : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, Complex.one_re] at hs; linarith
    have : s + (-1 : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    field_simp; ring
  have hae : ∀ᵐ v : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      θ v = h v + (v : ℂ) ^ (-1 : ℂ) * h (1 / v) + g v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [compl_mem_ae_iff.mpr (Subsingleton.measure_zero (s := {(1 : ℝ)})
      subsingleton_singleton volume)] with v hv1 hv0
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hv1) with hlt | hgt
    · simp only [h, g, indicator_of_notMem (notMem_Ioi.mpr hlt.le),
        indicator_of_mem (mem_Ioc.mpr ⟨hv0, hlt.le⟩),
        indicator_of_mem (mem_Ioi.mpr ((one_lt_div hv0).mpr hlt)), zero_add, θ]
      rw [rectTwoVarTheta_inv hα hv0, Complex.cpow_neg_one, ← Complex.ofReal_inv]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hv0.ne']; ring
    · simp only [h, g, indicator_of_mem (mem_Ioi.mpr hgt),
        indicator_of_notMem (notMem_Ioi.mpr ((div_lt_one hv0).mpr hgt).le),
        indicator_of_notMem (fun hm : v ∈ Ioc 0 1 ↦ not_le_of_gt hgt hm.2), mul_zero, add_zero]
  have hmellin_h : ∀ z : ℂ, mellin h z = ∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (z - 1) * θ v := fun z ↦ by
    rw [mellin, show (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) • h v) = (Ioi (1 : ℝ)).indicator (fun v : ℝ ↦
        (v : ℂ) ^ (z - 1) * θ v) from funext fun v ↦ by
          by_cases hv : v ∈ Ioi (1 : ℝ) <;> simp [h, hv, smul_eq_mul],
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  have hsum_add := hasMellin_add (hasMellin_add (hconv_h s) hconv_inv).1 hhasMellin_g.1
  have hmeq : mellin θ s = mellin (fun v : ℝ ↦ h v + (v : ℂ) ^ (-1 : ℂ) * h (1 / v) + g v) s :=
    integral_congr_ae (by filter_upwards [hae] with v hv; rw [hv])
  rw [completedRectEpsteinLatticeZeta_apply, ← hmellin_h s, ← hmellin_h (1 - s), ← hmellin_inv,
    ← hmellin_θ, hmeq, hsum_add.2, (hasMellin_add (hconv_h s) hconv_inv).2, hhasMellin_g.2]; ring

/-- Analytic continuation of `rectEpsteinLatticeZeta` to $\mathbb{C} \setminus \{1\}$. -/
def rectEpsteinLatticeZetaCont (r₁ r₂ : ℝ) (s : ℂ) : ℂ := (Real.pi : ℂ) ^ s *
  ((r₁ * r₂ : ℝ) : ℂ) ^ (-s / 2) * (Complex.Gamma (s + 1))⁻¹ * (s * ((∫ v in Ioi (1 : ℝ),
    (v : ℂ) ^ (s - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) + (∫ v in Ioi (1 : ℝ),
    (v : ℂ) ^ ((1 - s) - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) - 1 / (1 - s)) - 1)

/-- Unapplied definitional equality for `NumberTheory.rectEpsteinLatticeZetaCont`. -/
theorem rectEpsteinLatticeZetaCont_def : rectEpsteinLatticeZetaCont = fun (r₁ r₂ : ℝ) (s : ℂ) ↦
    (Real.pi : ℂ) ^ s * ((r₁ * r₂ : ℝ) : ℂ) ^ (-s / 2) * (Complex.Gamma (s + 1))⁻¹ * (s *
      ((∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (s - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) +
        (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ ((1 - s) - 1) *
          ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) - 1 / (1 - s)) - 1) := by rfl

/-- Evaluation formula for `NumberTheory.rectEpsteinLatticeZetaCont`. -/
@[grind =] theorem rectEpsteinLatticeZetaCont_apply (r₁ r₂ : ℝ) (s : ℂ) :
    rectEpsteinLatticeZetaCont r₁ r₂ s = (Real.pi : ℂ) ^ s * ((r₁ * r₂ : ℝ) : ℂ) ^ (-s / 2) *
      (Complex.Gamma (s + 1))⁻¹ * (s * ((∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (s - 1) *
        ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) + (∫ v in Ioi (1 : ℝ), (v : ℂ) ^
        ((1 - s) - 1) * ((rectTwoVarTheta √(r₁ / r₂) v - 1 : ℝ) : ℂ)) - 1 / (1 - s)) - 1) := by
  rfl

/-- Completed-zeta formula for `rectEpsteinLatticeZetaCont r₁ r₂ s` ($s \neq 0$). -/
theorem rectEpsteinLatticeZetaCont_eq_of_ne_zero (r₁ r₂ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    rectEpsteinLatticeZetaCont r₁ r₂ s = (Real.pi : ℂ) ^ s * ((r₁ * r₂ : ℝ) : ℂ) ^ (-s / 2) *
      (Complex.Gamma s)⁻¹ * completedRectEpsteinLatticeZeta r₁ r₂ s := by
  rw [rectEpsteinLatticeZetaCont_apply, completedRectEpsteinLatticeZeta_apply,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s,
    show ∀ A B : ℂ, s * (A + B - 1 / (1 - s)) - 1 = s * (A + B - 1 / s - 1 / (1 - s)) from
      fun A B ↦ by linear_combination mul_one_div_cancel hs]; ring

/-- Exact value of `rectEpsteinLatticeZetaCont` at $s = 0$: $Z_{r_1, r_2}(0) = -1$. -/
theorem rectEpsteinLatticeZetaCont_zero (r₁ r₂ : ℝ) :
    rectEpsteinLatticeZetaCont r₁ r₂ 0 = -1 := by
  simp [rectEpsteinLatticeZetaCont_apply, Complex.Gamma_one]

/-- `rectEpsteinLatticeZetaCont` agrees with `rectEpsteinLatticeZeta` for $\mathrm{Re}(s) > 1$. -/
theorem rectEpsteinLatticeZetaCont_eq_of_one_lt_re {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) :
    rectEpsteinLatticeZetaCont r₁ r₂ s = rectEpsteinLatticeZeta r₁ r₂ s := by
  have hcp : ∀ {x : ℝ}, 0 < x → ∀ z : ℂ, (x : ℂ) ^ z * (x : ℂ) ^ (-z) = 1 := fun hx z ↦ by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), add_neg_cancel,
      Complex.cpow_zero]
  have hr : ((r₁ * r₂ : ℝ) : ℂ) ^ (-s / 2) * ((r₁ * r₂ : ℝ) : ℂ) ^ (s / 2) = 1 := by
    simpa [neg_div] using hcp (mul_pos hr₁ hr₂) (-s / 2)
  rw [rectEpsteinLatticeZetaCont_eq_of_ne_zero r₁ r₂ (Complex.ne_zero_of_one_lt_re hs),
    completedRectEpsteinLatticeZeta_eq hr₁ hr₂ hs]
  calc _ = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s)) * (((r₁ * r₂ : ℝ) : ℂ) ^ (-s / 2) *
        ((r₁ * r₂ : ℝ) : ℂ) ^ (s / 2)) * ((Complex.Gamma s)⁻¹ * Complex.Gamma s) *
        rectEpsteinLatticeZeta r₁ r₂ s := by ring
    _ = _ := by rw [hcp Real.pi_pos s, hr, inv_mul_cancel₀
        (Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs))]; ring

/-- `rectEpsteinLatticeZetaCont r₁ r₂` is differentiable on $\mathbb{C} \setminus \{1\}$. -/
theorem differentiableOn_rectEpsteinLatticeZetaCont {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    DifferentiableOn ℂ (rectEpsteinLatticeZetaCont r₁ r₂) ({1} : Set ℂ)ᶜ := by
  have hd := differentiable_rectHalfMellin (Real.sqrt_pos.mpr (div_pos hr₁ hr₂))
  intro s hs
  have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
  exact ((((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (x := s)).mul ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl
      (Complex.ofReal_ne_zero.mpr (mul_pos hr₁ hr₂).ne')) (x := s))).mul
    ((Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) s)).mul
    ((differentiableAt_id.mul (((hd s).add ((hd (1 - s)).comp s ((differentiableAt_const 1).sub
      differentiableAt_id))).sub ((differentiableAt_const 1).div ((differentiableAt_const 1).sub
      differentiableAt_id) (sub_ne_zero.mpr hs1.symm)))).sub_const 1)).differentiableWithinAt

/-- Analytic continuation of `rectEpsteinQuadrantZeta` to $\mathbb{C} \setminus \{1, 1/2\}$. -/
def rectEpsteinQuadrantZetaCont (r₁ r₂ : ℝ) (s : ℂ) : ℂ :=
  (rectEpsteinLatticeZetaCont r₁ r₂ s - 2 * (r₁ : ℂ) ^ (-s) * riemannZeta (2 * s) -
    2 * (r₂ : ℂ) ^ (-s) * riemannZeta (2 * s)) / 4

/-- Unapplied definitional equality for `NumberTheory.rectEpsteinQuadrantZetaCont`. -/
theorem rectEpsteinQuadrantZetaCont_def : rectEpsteinQuadrantZetaCont = fun (r₁ r₂ : ℝ) (s : ℂ) ↦
    (rectEpsteinLatticeZetaCont r₁ r₂ s - 2 * (r₁ : ℂ) ^ (-s) * riemannZeta (2 * s) -
      2 * (r₂ : ℂ) ^ (-s) * riemannZeta (2 * s)) / 4 := by rfl

/-- Evaluation formula for `NumberTheory.rectEpsteinQuadrantZetaCont`. -/
@[grind =] theorem rectEpsteinQuadrantZetaCont_apply (r₁ r₂ : ℝ) (s : ℂ) :
    rectEpsteinQuadrantZetaCont r₁ r₂ s = (rectEpsteinLatticeZetaCont r₁ r₂ s - 2 * (r₁ : ℂ) ^
      (-s) * riemannZeta (2 * s) - 2 * (r₂ : ℂ) ^ (-s) * riemannZeta (2 * s)) / 4 := by rfl

/-- `rectEpsteinQuadrantZetaCont` agrees with `rectEpsteinQuadrantZeta` ($\mathrm{Re}(s) > 1$). -/
theorem rectEpsteinQuadrantZetaCont_eq_of_one_lt_re {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) :
    rectEpsteinQuadrantZetaCont r₁ r₂ s = rectEpsteinQuadrantZeta r₁ r₂ s := by
  rw [rectEpsteinQuadrantZetaCont_apply, rectEpsteinLatticeZetaCont_eq_of_one_lt_re hr₁ hr₂ hs,
    ← rectEpsteinQuadrantZeta_eq hr₁ hr₂ hs]

/-- Differentiability of `rectEpsteinQuadrantZetaCont r₁ r₂` away from $\{1, 1/2\}$. -/
theorem differentiableOn_rectEpsteinQuadrantZetaCont {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    DifferentiableOn ℂ (rectEpsteinQuadrantZetaCont r₁ r₂) ({1, 1 / 2} : Set ℂ)ᶜ := by
  intro s hs
  have hs1 : s ≠ 1 := fun h ↦ hs (by simp [h])
  have hs2 : s ≠ 1 / 2 := fun h ↦ hs (by simp [h])
  have h2s : 2 * s ≠ 1 := fun h ↦ hs2 (eq_of_sub_eq_zero (by linear_combination (1 / 2 : ℂ) * h))
  have hL := ((differentiableOn_rectEpsteinLatticeZetaCont hr₁ hr₂).analyticOnNhd
    isOpen_compl_singleton s (by simp [hs1])).differentiableAt
  have hζ := (differentiableAt_riemannZeta h2s).comp s
    ((differentiableAt_const 2).mul differentiableAt_id)
  exact (((hL.sub (((differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr
    hr₁.ne')) (x := s)).const_mul 2).mul hζ)).sub (((differentiableAt_id.neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hr₂.ne')) (x := s)).const_mul 2).mul
    hζ)).div_const 4).differentiableWithinAt

/-- `rectEpsteinQuadrantZetaCont r₁ r₂` is complex-analytic at every $s \notin \{1, 1/2\}$. -/
theorem analyticAt_rectEpsteinQuadrantZetaCont {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 1 / 2) :
    AnalyticAt ℂ (rectEpsteinQuadrantZetaCont r₁ r₂) s :=
  ((differentiableOn_rectEpsteinQuadrantZetaCont hr₁ hr₂).analyticOnNhd
    (isClosed_singleton.union isClosed_singleton).isOpen_compl) s
    (by simp [hs1, show s ≠ 2⁻¹ by simpa [one_div] using hs2])

/-- Analyticity of `rectEpsteinQuadrantZetaCont r₁ r₂` at $s = -1 / 2$. -/
theorem analyticAt_rectEpsteinQuadrantZetaCont_neg_half {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) : AnalyticAt ℂ (rectEpsteinQuadrantZetaCont r₁ r₂) (-1 / 2) :=
  analyticAt_rectEpsteinQuadrantZetaCont hr₁ hr₂ (by norm_num) (by norm_num)

/-- Analyticity of `rectEpsteinQuadrantZetaCont r₁ r₂` at $s = 0$. -/
theorem analyticAt_rectEpsteinQuadrantZetaCont_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    AnalyticAt ℂ (rectEpsteinQuadrantZetaCont r₁ r₂) 0 :=
  analyticAt_rectEpsteinQuadrantZetaCont hr₁ hr₂ (by norm_num) (by norm_num)

/-- Continuity of `rectEpsteinQuadrantZetaCont r₁ r₂` at $s = -1 / 2$. -/
theorem continuousAt_rectEpsteinQuadrantZetaCont_neg_half {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) : ContinuousAt (rectEpsteinQuadrantZetaCont r₁ r₂) (-1 / 2) :=
  (analyticAt_rectEpsteinQuadrantZetaCont_neg_half hr₁ hr₂).continuousAt

private lemma cpow_pi_sq_div_neg_three_halves {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((Real.pi ^ 2 * (a⁻¹ * b) : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) =
      (((Real.pi ^ 3)⁻¹ * (a * √a) * b ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [show (-(3 / 2 : ℂ)) = ((-3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_cpow (by positivity)]
  congr 1; rw [Real.mul_rpow (pow_pos Real.pi_pos 2).le (by positivity),
    Real.mul_rpow (inv_pos.mpr ha).le hb.le, ← Real.rpow_natCast Real.pi 2,
    ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_natCast Real.pi 3,
    ← Real.rpow_neg Real.pi_pos.le, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
    Real.sqrt_eq_rpow, ← Real.rpow_one_add' ha.le (by norm_num)]; norm_num; ring

private lemma rectEpsteinLatticeZetaCont_neg_half {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    rectEpsteinLatticeZetaCont r₁ r₂ (-1 / 2) = -(Real.pi : ℂ) / (4 * (√(r₁ * r₂) : ℂ)) *
      rectEpsteinLatticeZeta (Real.pi ^ 2 / r₁) (Real.pi ^ 2 / r₂) (3 / 2) := by
  have hπ := Real.pi_pos; have hr₁₂ := mul_pos hr₁ hr₂
  have hG1 : Complex.Gamma (-1 / 2) = -2 * (√Real.pi : ℂ) := by
    have h1 := Complex.Gamma_add_one (-1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq] at h1; linear_combination (-2 : ℂ) * h1.symm
  have hG2 : Complex.Gamma (3 / 2) = (√Real.pi : ℂ) / 2 := by
    have h1 := Complex.Gamma_add_one ((1 / 2 : ℝ) : ℂ) (by norm_num)
    rw [Complex.Gamma_ofReal, Real.Gamma_one_half_eq] at h1
    rw [show (3 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) + 1 by norm_num, h1]; push_cast; ring
  have hR : Real.pi ^ (-1 / 2 : ℝ) * (r₁ * r₂) ^ (1 / 4 : ℝ) * (Real.pi ^ (-3 / 2 : ℝ) *
      (Real.pi ^ 2 / r₁ * (Real.pi ^ 2 / r₂)) ^ (3 / 4 : ℝ)) = Real.pi * (√(r₁ * r₂))⁻¹ := by
    rw [show Real.pi ^ 2 / r₁ * (Real.pi ^ 2 / r₂) = Real.pi ^ 4 * (r₁ * r₂)⁻¹ by
        field_simp [hr₁.ne', hr₂.ne'], Real.mul_rpow (pow_pos hπ 4).le (inv_pos.mpr hr₁₂).le,
      ← Real.rpow_natCast Real.pi 4, ← Real.rpow_mul hπ.le, Real.inv_rpow hr₁₂.le,
      ← Real.rpow_neg hr₁₂.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hr₁₂.le,
      show ((4 : ℕ) : ℝ) * (3 / 4) = 3 by norm_num]
    calc _ = (Real.pi ^ (-1 / 2 : ℝ) * (Real.pi ^ (-3 / 2 : ℝ) * Real.pi ^ (3 : ℝ))) *
          ((r₁ * r₂) ^ (1 / 4 : ℝ) * (r₁ * r₂) ^ (-(3 / 4) : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hπ, ← Real.rpow_add hπ, ← Real.rpow_add hr₁₂]; norm_num
  have hC := congrArg Complex.ofReal hR
  simp only [Complex.ofReal_mul, Complex.ofReal_inv] at hC
  rw [Complex.ofReal_cpow hπ.le, Complex.ofReal_cpow hr₁₂.le, Complex.ofReal_cpow hπ.le,
    Complex.ofReal_cpow (by positivity),
    show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by push_cast; norm_num,
    show ((1 / 4 : ℝ) : ℂ) = -(-1 / 2 : ℂ) / 2 by push_cast; norm_num,
    show ((-3 / 2 : ℝ) : ℂ) = -(3 / 2 : ℂ) by push_cast; norm_num,
    show ((3 / 4 : ℝ) : ℂ) = (3 / 2 : ℂ) / 2 by push_cast; norm_num] at hC
  have hπ0 : (√Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hπ).ne'
  rw [rectEpsteinLatticeZetaCont_eq_of_ne_zero r₁ r₂ (by norm_num),
    ← completedRectEpsteinLatticeZeta_one_sub r₁ r₂ (-1 / 2), show (1 : ℂ) - (-1 / 2 : ℂ) =
    (3 / 2 : ℂ) by norm_num, ← completedRectEpsteinLatticeZeta_dual hr₁ hr₂,
    completedRectEpsteinLatticeZeta_eq (by positivity) (by positivity)
      (by norm_num : (1 : ℝ) < (3 / 2 : ℂ).re), hG1, hG2]
  calc _ = ((Real.pi : ℂ) * (√(r₁ * r₂) : ℂ)⁻¹) * ((-2 * (√Real.pi : ℂ))⁻¹ *
        ((√Real.pi : ℂ) / 2) * rectEpsteinLatticeZeta (Real.pi ^ 2 / r₁)
          (Real.pi ^ 2 / r₂) (3 / 2)) := by rw [← hC]; ring
    _ = _ := by field_simp; ring

/-- Exact value of `rectEpsteinQuadrantZetaCont r₁ r₂ (-1 / 2)` for $r_1, r_2 > 0$. -/
theorem rectEpsteinQuadrantZetaCont_neg_half {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    rectEpsteinQuadrantZetaCont r₁ r₂ (-1 / 2) = -1 / (4 * (Real.pi : ℂ) ^ 2) *
      (1 / 2 * riemannZeta 3 * ((r₁ / √r₂ + r₂ / √r₁ : ℝ) : ℂ) + ((r₁ * r₂ : ℝ) : ℂ) *
        ((∑' p : ℕ × ℕ,
          (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) -
        riemannZeta 2 * ((√r₁ + √r₂ : ℝ) : ℂ)) := by
  have hL32 : rectEpsteinLatticeZeta (Real.pi ^ 2 / r₁) (Real.pi ^ 2 / r₂) (3 / 2) =
      4 * rectEpsteinQuadrantZeta (Real.pi ^ 2 / r₁) (Real.pi ^ 2 / r₂) (3 / 2) +
        2 * ((Real.pi ^ 2 / r₁ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) * riemannZeta 3 +
        2 * ((Real.pi ^ 2 / r₂ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) * riemannZeta 3 := by
    have hQ := rectEpsteinQuadrantZeta_eq (r₁ := Real.pi ^ 2 / r₁) (r₂ := Real.pi ^ 2 / r₂)
      (by positivity) (by positivity) (by norm_num : (1 : ℝ) < (3 / 2 : ℂ).re)
    rw [show (2 : ℂ) * (3 / 2 : ℂ) = 3 by norm_num] at hQ; linear_combination -4 * hQ
  set S : ℝ := ∑' p : ℕ × ℕ,
    (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ)
  have hQ_scale : rectEpsteinQuadrantZeta (Real.pi ^ 2 / r₁) (Real.pi ^ 2 / r₂) (3 / 2) =
      (((Real.pi ^ 3)⁻¹ * (r₁ * r₂ * √(r₁ * r₂)) * S : ℝ) : ℂ) := by
    rw [rectEpsteinQuadrantZeta_apply, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [show Real.pi ^ 2 / r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + Real.pi ^ 2 / r₂ *
          ((p.2 + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 * ((r₁ * r₂)⁻¹ * (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2)) by field_simp [hr₁.ne', hr₂.ne'],
      cpow_pi_sq_div_neg_three_halves (mul_pos hr₁ hr₂) (quadrant_form_pos hr₂ hr₁ p)]
    push_cast; ring
  have hax_pow : ∀ r > 0, ((Real.pi ^ 2 / r : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) =
      (((Real.pi ^ 3)⁻¹ * (r * √r) : ℝ) : ℂ) := fun r hr ↦ by
    rw [show Real.pi ^ 2 / r = Real.pi ^ 2 * (r⁻¹ * 1) by ring,
      cpow_pi_sq_div_neg_three_halves hr zero_lt_one, Real.one_rpow, mul_one]
  rw [rectEpsteinQuadrantZetaCont_apply, show (2 : ℂ) * (-1 / 2 : ℂ) = -1 by norm_num,
    riemannZeta_neg_one, show -(-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_cpow hr₁.le, ← Complex.ofReal_cpow hr₂.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, rectEpsteinLatticeZetaCont_neg_half hr₁ hr₂, hL32, hQ_scale,
    hax_pow r₁ hr₁, hax_pow r₂ hr₂, riemannZeta_two, Real.sqrt_mul hr₁.le]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hr₁).ne', Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr₂).ne']; ring

/-- Real part of `rectEpsteinQuadrantZetaCont r₁ r₂ (-1 / 2)` for $r_1, r_2 > 0$. -/
theorem rectEpsteinQuadrantZetaCont_neg_half_re {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (rectEpsteinQuadrantZetaCont r₁ r₂ (-1 / 2)).re = -1 / (4 * Real.pi ^ 2) *
      (1 / 2 * (riemannZeta 3).re * (r₁ / √r₂ + r₂ / √r₁) + r₁ * r₂ * (∑' p : ℕ × ℕ,
          (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ)) -
        (riemannZeta 2).re * (√r₁ + √r₂)) := by
  have h3 : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := Complex.ext rfl <| by
    have hC : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num),
        Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl
    rw [Complex.ofReal_im, hC, Complex.ofReal_im]
  have h2 : riemannZeta 2 = ((riemannZeta 2).re : ℂ) :=
    Complex.ext rfl (by rw [riemannZeta_two]; norm_cast)
  have hC := rectEpsteinQuadrantZetaCont_neg_half hr₁ hr₂; rw [h3, h2] at hC
  refine (congrArg Complex.re (hC.trans ?_)).trans (Complex.ofReal_re _); push_cast; rfl

/-- Exact value of `rectEpsteinQuadrantZetaCont` at $s = 0$: $Z_{r_1, r_2}^+(0) = 1 / 4$. -/
theorem rectEpsteinQuadrantZetaCont_zero (r₁ r₂ : ℝ) :
    rectEpsteinQuadrantZetaCont r₁ r₂ 0 = 1 / 4 := by
  rw [rectEpsteinQuadrantZetaCont_apply, rectEpsteinLatticeZetaCont_zero]
  simp only [neg_zero, Complex.cpow_zero, mul_one, mul_zero, riemannZeta_zero]; norm_num

/-- Non-vacuity witness for the square lattice $r_1 = r_2 = 1$ at $s = 0$. -/
theorem rectEpsteinQuadrantZetaCont_one_one_zero :
    rectEpsteinQuadrantZetaCont 1 1 0 = 1 / 4 ∧ rectEpsteinQuadrantZetaCont 1 1 0 ≠ 0 := by
  rw [rectEpsteinQuadrantZetaCont_zero]; exact ⟨rfl, by norm_num⟩

/-- Non-vacuity positivity witness for the square-lattice series at $s = 2$. -/
theorem rectEpsteinQuadrantZeta_one_one_two_pos : 0 < (rectEpsteinQuadrantZeta 1 1 2).re := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ (((p.1 + 1 : ℕ) : ℝ) ^ 2 + ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^
      (-2 : ℝ)) := (summable_quadrant_rpow zero_lt_one zero_lt_one one_lt_two).congr (by simp)
  have hC : rectEpsteinQuadrantZeta 1 1 2 = ((∑' p : ℕ × ℕ, (((p.1 + 1 : ℕ) : ℝ) ^ 2 +
      ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [rectEpsteinQuadrantZeta_apply, Complex.ofReal_tsum]; exact tsum_congr fun p ↦ by
      rw [one_mul, one_mul, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [hC, Complex.ofReal_re]; exact hsum.tsum_pos (fun _ ↦ by positivity) (0, 0) (by positivity)

end NumberTheory

end
