module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Legendre-Dual Monomial Phases for the van der Corput $B$-Process

This module develops the Legendre-dual phase transformation for finite-order Graham--Kolesnik
$s$-monomial smooth-scale phases (`CircleMethod.HasMonomialSmoothScaleOrder`), following
S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums* (Cambridge University
Press, 1991), Lemma 3.5.

Given a phase $g : \mathbb{R} \to \mathbb{R}$ satisfying `HasMonomialSmoothScaleOrder` on
$[B, B + h]$ ($0 < B$, $0 < h \le B$, $A > 0$, $0 \le \varepsilon < 1$) with $g'(B) < 0$ (so
$g'(x) < 0$ and $g''(x) > 0$ throughout $[B, B + h]$), the map $x \mapsto -g'(x)$ is strictly
decreasing and maps $(B, B + h)$ diffeomorphically onto $(-g'(B + h), -g'(B))$. Its inverse
`CircleMethod.legendreInv` and Legendre-dual phase `CircleMethod.legendreDualPhase`,
$$\psi(y) = g(x(y)) + y \, x(y), \qquad g'(x(y)) = -y,$$
satisfy $\psi'(y) = x(y)$ and inherit the finite-order monomial smooth-scale condition with dual
exponent $1 / s$ and dual derivative scale $B (A / B')^{1 / s}$ on every compact subinterval
$[B', B' + h'] \subset (-g'(B + h), -g'(B))$ provided $\varepsilon$ is sufficiently small
depending only on the target order $P_1$, exponent $s$, and target tolerance $\varepsilon_1$.

## Main declarations

- `CircleMethod.legendreInv`, `CircleMethod.legendreInv_def`, `CircleMethod.legendreInv_mem_Ioo`,
  `CircleMethod.deriv_legendreInv_eq`, `CircleMethod.legendreInv_unique`,
  `CircleMethod.contDiffOn_legendreInv`, `CircleMethod.deriv_legendreInv`: inverse of $-g'$ on
  $(-g'(B + h), -g'(B))$, its $C^\omega$/smooth regularity, and first derivative formula.
- `CircleMethod.legendreDualPhase`, `CircleMethod.legendreDualPhase_def`,
  `CircleMethod.legendreDualPhase_apply`, `CircleMethod.contDiffOn_legendreDualPhase`,
  `CircleMethod.deriv_legendreDualPhase`, `CircleMethod.iteratedDeriv_succ_legendreDualPhase`:
  Legendre-dual phase $\psi(y) = g(x(y)) + y \, x(y)$, its regularity, and derivative identities.
- `CircleMethod.deriv_neg_bounds_of_hasMonomial`, `CircleMethod.dual_scale_bounds`: two-sided
  scale comparisons for $-g'(B + h)$, $-g'(B)$, $B' / A$, and the dual derivative scale.
- `CircleMethod.hasMonomialSmoothScaleOrder_legendreDualPhase`: Graham--Kolesnik Legendre-dual
  monomial phase theorem proved under standard Lean axioms by dimensionless rescaling and
  inductive Leibniz perturbation estimates.
- `CircleMethod.legendreInv_inv`, `CircleMethod.legendreDualPhase_inv`: non-vacuous benchmark
  evaluations for the reciprocal phase $g(x) = x^{-1}$ ($s = 2$) on $[B, 2B]$.

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace CircleMethod

open Filter
open scoped Topology

/-! ### Definitions of the Legendre inverse and dual phase -/

section Definitions

/-- Inverse of $x \mapsto -g'(x)$ on the open interval $(B, B + h)$, defined via
`Function.invFunOn`. Under the finite-order $s$-monomial phase condition with $g'(B) < 0$ and
$P \ge 2$, this is the unique smooth inverse mapping $(-g'(B + h), -g'(B))$ onto $(B, B + h)$. -/
noncomputable def legendreInv (g : ℝ → ℝ) (B h : ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (fun x ↦ -deriv g x) (Set.Ioo B (B + h)) y

/-- Definitional equality for `CircleMethod.legendreInv`. -/
theorem legendreInv_def (g : ℝ → ℝ) (B h : ℝ) :
    legendreInv g B h = Function.invFunOn (fun x ↦ -deriv g x) (Set.Ioo B (B + h)) := by
  rfl

/-- Legendre-dual phase $\psi(y) = g(x(y)) + y \, x(y)$ associated to a phase $g$ on $[B, B + h]$,
where $x(y) = \mathrm{legendreInv}\;g\;B\;h\;y$ solves $g'(x(y)) = -y$. -/
noncomputable def legendreDualPhase (g : ℝ → ℝ) (B h : ℝ) (y : ℝ) : ℝ :=
  g (legendreInv g B h y) + y * legendreInv g B h y

/-- Definitional equality for `CircleMethod.legendreDualPhase`. -/
theorem legendreDualPhase_def (g : ℝ → ℝ) (B h : ℝ) :
    legendreDualPhase g B h = fun y ↦ g (legendreInv g B h y) + y * legendreInv g B h y := by
  rfl

/-- Pointwise evaluation formula for `CircleMethod.legendreDualPhase`. -/
@[simp, grind =]
theorem legendreDualPhase_apply (g : ℝ → ℝ) (B h y : ℝ) :
    legendreDualPhase g B h y = g (legendreInv g B h y) + y * legendreInv g B h y := by
  rfl

end Definitions

/-! ### Sign extraction, scale bounds, and monotonicity of $-g'$ -/

section MonotonicityAndScales

private lemma monomial_neg_sign_extract {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 1 ≤ P) (hB : 0 < B) (hh0 : 0 ≤ h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
      ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x -
            (-1 : ℝ) * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  have hσ_eq : σ = -1 := by
    rcases hσ with rfl | rfl
    · exfalso
      have h0 := hbd 0 (by omega) B ⟨le_rfl, by linarith⟩
      simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul,
        Nat.cast_zero, add_zero, iteratedDeriv_one] at h0
      have hBB : A * B ^ s * B ^ (-s) = A := by
        rw [mul_assoc, ← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero, mul_one]
      rw [hBB, mul_assoc ε, hBB] at h0
      have hlo : (1 - ε) * A ≤ deriv g B := by linarith [(abs_le.mp h0).1]
      nlinarith
    · rfl
  subst hσ_eq
  exact ⟨hs, hcd, hbd⟩

private lemma neg_deriv_bounds_pointwise {P : ℕ} {g : ℝ → ℝ} {B h s A ε x : ℝ}
    (hP : 1 ≤ P) (hB : 0 < B) (hh0 : 0 ≤ h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hx : x ∈ Set.Icc B (B + h)) :
    (1 - ε) * (A * B ^ s) * x ^ (-s) ≤ -deriv g x ∧
      -deriv g x ≤ (1 + ε) * (A * B ^ s) * x ^ (-s) := by
  rcases monomial_neg_sign_extract hP hB hh0 hA hε1 hg hneg with ⟨_, _, hbd⟩
  have h0 := hbd 0 (by omega) x hx
  simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
    add_zero, iteratedDeriv_one] at h0
  rcases abs_le.mp h0 with ⟨hlo, hhi⟩
  constructor <;> linarith

private lemma iteratedDeriv_two_pos {P : ℕ} {g : ℝ → ℝ} {B h s A ε x : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh0 : 0 ≤ h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hx : x ∈ Set.Icc B (B + h)) :
    (1 - ε) * s * (A * B ^ s) * x ^ (-(s + 1)) ≤ iteratedDeriv 2 g x ∧
      0 < iteratedDeriv 2 g x := by
  rcases monomial_neg_sign_extract (by omega) hB hh0 hA hε1 hg hneg with ⟨hs, _, hbd⟩
  have h1 := hbd 1 (by omega) x hx
  simp only [pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero,
    Nat.cast_one] at h1
  have hge : (1 - ε) * s * (A * B ^ s) * x ^ (-(s + 1)) ≤ iteratedDeriv 2 g x := by
    linarith [(abs_le.mp h1).1]
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hpos : 0 < (1 - ε) * s * (A * B ^ s) * x ^ (-(s + 1)) :=
    mul_pos (mul_pos (mul_pos (by linarith) hs) (mul_pos hA (Real.rpow_pos_of_pos hB s)))
      (Real.rpow_pos_of_pos hx_pos _)
  exact ⟨hge, lt_of_lt_of_le hpos hge⟩

/-- Two-sided derivative-range bounds for a finite-order $s$-monomial phase $g$ on $[B, B + h]$
($0 < B$, $0 \le h \le B$, $A > 0$, $\varepsilon < 1$) with $g'(B) < 0$:
$$(1 - \varepsilon) 2^{-s} A \le -g'(B + h), \qquad
  (1 - \varepsilon) A \le -g'(B) \le (1 + \varepsilon) A.$$ -/
theorem deriv_neg_bounds_of_hasMonomial {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 1 ≤ P) (hB : 0 < B) (hh0 : 0 ≤ h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    (1 - ε) * (2 : ℝ) ^ (-s) * A ≤ -deriv g (B + h) ∧
      (1 - ε) * A ≤ -deriv g B ∧ -deriv g B ≤ (1 + ε) * A := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  have hB_bds := neg_deriv_bounds_pointwise hP hB hh0 hA hε1 hg hneg ⟨le_rfl, by linarith⟩
  have hBB : A * B ^ s * B ^ (-s) = A := by
    rw [mul_assoc, ← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero, mul_one]
  have hBh_bds := neg_deriv_bounds_pointwise hP hB hh0 hA hε1 hg hneg ⟨by linarith, le_rfl⟩
  have hpow : (2 : ℝ) ^ (-s) * B ^ (-s) ≤ (B + h) ^ (-s) := by
    rw [← Real.mul_rpow zero_le_two hB.le]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hlo : (1 - ε) * (2 : ℝ) ^ (-s) * A ≤ -deriv g (B + h) := by
    calc (1 - ε) * (2 : ℝ) ^ (-s) * A
        = (1 - ε) * (2 : ℝ) ^ (-s) * (A * B ^ s * B ^ (-s)) := by rw [hBB]
      _ = (1 - ε) * (A * B ^ s) * ((2 : ℝ) ^ (-s) * B ^ (-s)) := by ring
      _ ≤ (1 - ε) * (A * B ^ s) * (B + h) ^ (-s) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (by linarith) (mul_nonneg hA.le (Real.rpow_nonneg hB.le s)))
      _ ≤ -deriv g (B + h) := hBh_bds.1
  refine ⟨hlo, ?_, ?_⟩
  · have h1 := hB_bds.1; rw [mul_assoc (1 - ε), hBB] at h1; exact h1
  · have h2 := hB_bds.2; rw [mul_assoc (1 + ε), hBB] at h2; exact h2

/-- Explicit two-sided scale comparisons for any dual basepoint
$B' \in [-g'(B + h), -g'(B)]$:
$$(1 - \varepsilon) 2^{-s} \le \frac{B'}{A} \le 1 + \varepsilon, \qquad
  (1 + \varepsilon)^{-1/s} \le \frac{B (A / B')^{1/s}}{B} \le 2 (1 - \varepsilon)^{-1/s}.$$ -/
theorem dual_scale_bounds {P : ℕ} {g : ℝ → ℝ} {B h s A ε B' : ℝ}
    (hP : 1 ≤ P) (hB : 0 < B) (hh0 : 0 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hB' : B' ∈ Set.Icc (-deriv g (B + h)) (-deriv g B)) :
    (1 - ε) * (2 : ℝ) ^ (-s) ≤ B' / A ∧ B' / A ≤ 1 + ε ∧
      (1 + ε) ^ (-(1 / s)) ≤ (B * (A / B') ^ (1 / s)) / B ∧
      (B * (A / B') ^ (1 / s)) / B ≤ 2 * (1 - ε) ^ (-(1 / s)) := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  obtain ⟨hlo_g, _, hhi_g⟩ := deriv_neg_bounds_of_hasMonomial hP hB hh0 hhB hA hε1 hg hneg
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  have hratio_lo : (1 - ε) * (2 : ℝ) ^ (-s) ≤ B' / A := (le_div_iff₀ hA).mpr (hlo_g.trans hB'.1)
  have hratio_hi : B' / A ≤ 1 + ε := (div_le_iff₀ hA).mpr (hB'.2.trans hhi_g)
  have hratio_pos : 0 < B' / A :=
    lt_of_lt_of_le (mul_pos h1m_pos (Real.rpow_pos_of_pos two_pos _)) hratio_lo
  have hB'_pos : 0 < B' := by
    have := mul_pos hratio_pos hA; rwa [div_mul_cancel₀ _ hA.ne'] at this
  have hinv_lo : (1 + ε)⁻¹ ≤ A / B' := by
    rw [show A / B' = (B' / A)⁻¹ by rw [inv_div]]; exact inv_anti₀ hratio_pos hratio_hi
  have hinv_hi : A / B' ≤ ((1 - ε) * (2 : ℝ) ^ (-s))⁻¹ := by
    rw [show A / B' = (B' / A)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (mul_pos h1m_pos (Real.rpow_pos_of_pos two_pos _)) hratio_lo
  have hdual_lo : (1 + ε) ^ (-(1 / s)) ≤ (A / B') ^ (1 / s) := by
    rw [Real.rpow_neg h1p_pos.le, ← Real.inv_rpow h1p_pos.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr h1p_pos.le) hinv_lo (by positivity)
  have hdual_hi : (A / B') ^ (1 / s) ≤ 2 * (1 - ε) ^ (-(1 / s)) := by
    calc (A / B') ^ (1 / s)
        ≤ (((1 - ε) * (2 : ℝ) ^ (-s))⁻¹) ^ (1 / s) :=
          Real.rpow_le_rpow (div_nonneg hA.le hB'_pos.le) hinv_hi (by positivity)
      _ = ((1 - ε)⁻¹ * (2 : ℝ) ^ s) ^ (1 / s) := by
          rw [mul_inv, Real.rpow_neg zero_le_two, inv_inv]
      _ = ((1 - ε)⁻¹) ^ (1 / s) * ((2 : ℝ) ^ s) ^ (1 / s) :=
          Real.mul_rpow (inv_nonneg.mpr h1m_pos.le) (Real.rpow_nonneg zero_le_two s)
      _ = 2 * (1 - ε) ^ (-(1 / s)) := by
          rw [Real.inv_rpow h1m_pos.le, ← Real.rpow_neg h1m_pos.le, ← Real.rpow_mul zero_le_two,
            mul_one_div_cancel hs.ne', Real.rpow_one, mul_comm]
  rw [mul_div_cancel_left₀ _ hB.ne']
  exact ⟨hratio_lo, hratio_hi, hdual_lo, hdual_hi⟩

private lemma continuousOn_neg_deriv {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 1 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    ContinuousOn (fun x ↦ -deriv g x) (Set.Icc B (B + h)) := by
  have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  have hu : UniqueDiffOn ℝ (Set.Icc B (B + h)) := uniqueDiffOn_Icc (by linarith)
  have hcont_within : ContinuousOn (derivWithin g (Set.Icc B (B + h))) (Set.Icc B (B + h)) :=
    (hcd.derivWithin (m := ⊤) hu (by simp)).continuousOn
  have heq : Set.EqOn (deriv g) (derivWithin g (Set.Icc B (B + h))) (Set.Icc B (B + h)) := by
    intro x hx
    have hlo := (neg_deriv_bounds_pointwise hP hB hh.le hA hε1 hg hneg hx).1
    have hpos : 0 < (1 - ε) * (A * B ^ s) * x ^ (-s) :=
      mul_pos (mul_pos (by linarith) (mul_pos hA (Real.rpow_pos_of_pos hB s)))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hB hx.1) _)
    have hdiff : DifferentiableAt ℝ g x := by
      by_contra hnd; linarith [deriv_zero_of_not_differentiableAt hnd]
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hu x hx)).symm
  exact (hcont_within.congr heq).neg

private lemma strictAntiOn_neg_deriv {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    StrictAntiOn (fun x ↦ -deriv g x) (Set.Icc B (B + h)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc B (B + h))
    (continuousOn_neg_deriv (by omega) hB hh hA hε1 hg hneg) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv.fun_neg, ← iteratedDeriv_one, ← iteratedDeriv_succ']
  linarith [(iteratedDeriv_two_pos hP hB hh.le hA hε1 hg hneg ⟨hx.1.le, hx.2.le⟩).2]

private lemma image_Ioo_neg_deriv {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    (fun x ↦ -deriv g x) '' Set.Ioo B (B + h) = Set.Ioo (-deriv g (B + h)) (-deriv g B) := by
  have hanti := strictAntiOn_neg_deriv hP hB hh hA hε1 hg hneg
  have hcont := continuousOn_neg_deriv (by omega) hB hh hA hε1 hg hneg
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hanti ⟨hx.1.le, hx.2.le⟩ ⟨by linarith, le_rfl⟩ hx.2,
      hanti ⟨le_rfl, by linarith⟩ ⟨hx.1.le, hx.2.le⟩ hx.1⟩
  · intro hy
    rcases intermediate_value_Icc' (by linarith : B ≤ B + h) hcont ⟨hy.1.le, hy.2.le⟩ with
      ⟨x, hx, hfx⟩
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
    · rintro rfl; linarith [hy.2]
    · rintro rfl; linarith [hy.1]

end MonotonicityAndScales

/-! ### Regularity and derivative formulas for `legendreInv` and `legendreDualPhase` -/

section Regularity

/-- For $y \in (-g'(B + h), -g'(B))$, the Legendre inverse $x(y)$ lies in the open interval
$(B, B + h)$. -/
theorem legendreInv_mem_Ioo {P : ℕ} {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    legendreInv g B h y ∈ Set.Ioo B (B + h) := by
  have hmem : y ∈ (fun x ↦ -deriv g x) '' Set.Ioo B (B + h) := by
    rw [image_Ioo_neg_deriv hP hB hh hA hε1 hg hneg]; exact hy
  rw [legendreInv_def]
  exact Function.invFunOn_mem hmem

/-- Defining equation of the Legendre inverse: for $y \in (-g'(B + h), -g'(B))$,
$g'(x(y)) = -y$. -/
theorem deriv_legendreInv_eq {P : ℕ} {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    deriv g (legendreInv g B h y) = -y := by
  have hmem : y ∈ (fun x ↦ -deriv g x) '' Set.Ioo B (B + h) := by
    rw [image_Ioo_neg_deriv hP hB hh hA hε1 hg hneg]; exact hy
  have heq : -deriv g (legendreInv g B h y) = y := by
    rw [legendreInv_def]
    exact Function.invFunOn_eq hmem
  linarith

/-- Uniqueness of the Legendre inverse on $(B, B + h)$: if $x \in (B, B + h)$ satisfies
$g'(x) = -y$, then $\mathrm{legendreInv}\;g\;B\;h\;y = x$. -/
theorem legendreInv_unique {P : ℕ} {g : ℝ → ℝ} {B h s A ε x y : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hx : x ∈ Set.Ioo B (B + h)) (heq : deriv g x = -y) :
    legendreInv g B h y = x := by
  have hanti := strictAntiOn_neg_deriv hP hB hh hA hε1 hg hneg
  have hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B) := by
    rw [← image_Ioo_neg_deriv hP hB hh hA hε1 hg hneg]; exact ⟨x, hx, by linarith⟩
  have hmem := legendreInv_mem_Ioo hP hB hh hA hε1 hg hneg hy
  have hd := deriv_legendreInv_eq hP hB hh hA hε1 hg hneg hy
  exact hanti.injOn ⟨hmem.1.le, hmem.2.le⟩ ⟨hx.1.le, hx.2.le⟩ (by linarith)

private lemma contDiffAt_and_hasDerivAt_legendreInv {P : ℕ} {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    ContDiffAt ℝ ⊤ (legendreInv g B h) y ∧
      HasDerivAt (legendreInv g B h) (-(iteratedDeriv 2 g (legendreInv g B h y))⁻¹) y := by
  have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  set x₀ : ℝ := legendreInv g B h y
  have hx₀ : x₀ ∈ Set.Ioo B (B + h) := legendreInv_mem_Ioo hP hB hh hA hε1 hg hneg hy
  have hfx₀ : -deriv g x₀ = y := by
    linarith [deriv_legendreInv_eq hP hB hh hA hε1 hg hneg hy]
  have hcd_d : ContDiffAt ℝ ⊤ (deriv g) x₀ :=
    (hcd.contDiffAt (Icc_mem_nhds hx₀.1 hx₀.2)).derivWithin (m := ⊤) (by simp)
  have hcd_f : ContDiffAt ℝ ⊤ (fun t ↦ -deriv g t) x₀ := hcd_d.neg
  have h2_pos : 0 < iteratedDeriv 2 g x₀ :=
    (iteratedDeriv_two_pos hP hB hh.le hA hε1 hg hneg ⟨hx₀.1.le, hx₀.2.le⟩).2
  have hc_ne : -iteratedDeriv 2 g x₀ ≠ 0 := by linarith
  have hderiv_f : HasDerivAt (fun t ↦ -deriv g t) (-iteratedDeriv 2 g x₀) x₀ := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hcd_d.differentiableAt (by simp)).hasDerivAt.fun_neg
  have hfderiv := hderiv_f.hasFDerivAt_equiv hc_ne
  have hleft : ∀ᶠ t in 𝓝 x₀, legendreInv g B h (-deriv g t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with t ht
    exact legendreInv_unique hP hB hh hA hε1 hg hneg ht (neg_neg (deriv g t)).symm
  have hev : legendreInv g B h =ᶠ[𝓝 y] hcd_f.localInverse hfderiv (by simp) := by
    rw [← hfx₀]
    exact (hcd_f.hasStrictFDerivAt hfderiv (by simp)).localInverse_unique hleft
  have hcd_u : ContDiffAt ℝ ⊤ (legendreInv g B h) y := by
    have hloc := hcd_f.to_localInverse hfderiv (by simp)
    rw [hfx₀] at hloc
    exact hloc.congr_of_eventuallyEq hev
  have hdu : HasDerivAt (legendreInv g B h) (-(iteratedDeriv 2 g x₀)⁻¹) y := by
    have hinv :=
      ((hcd_f.hasStrictDerivAt hderiv_f (by simp)).to_local_left_inverse hc_ne hleft).hasDerivAt
    rw [hfx₀, inv_neg] at hinv
    exact hinv
  exact ⟨hcd_u, hdu⟩

/-- The Legendre inverse `CircleMethod.legendreInv` is $C^\omega$ (hence $C^\infty$) on
$(-g'(B + h), -g'(B))$. -/
theorem contDiffOn_legendreInv {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    ContDiffOn ℝ ⊤ (legendreInv g B h) (Set.Ioo (-deriv g (B + h)) (-deriv g B)) :=
  fun _ hy ↦
    (contDiffAt_and_hasDerivAt_legendreInv hP hB hh hA hε1 hg hneg hy).1.contDiffWithinAt

/-- Derivative of the Legendre inverse: for $y \in (-g'(B + h), -g'(B))$,
$$x'(y) = -\bigl(g''(x(y))\bigr)^{-1}.$$ -/
theorem deriv_legendreInv {P : ℕ} {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    deriv (legendreInv g B h) y = -(iteratedDeriv 2 g (legendreInv g B h y))⁻¹ :=
  (contDiffAt_and_hasDerivAt_legendreInv hP hB hh hA hε1 hg hneg hy).2.deriv

/-- The Legendre-dual phase `CircleMethod.legendreDualPhase` is $C^\omega$ (hence $C^\infty$) on
$(-g'(B + h), -g'(B))$. -/
theorem contDiffOn_legendreDualPhase {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0) :
    ContDiffOn ℝ ⊤ (legendreDualPhase g B h) (Set.Ioo (-deriv g (B + h)) (-deriv g B)) := by
  have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  intro y hy
  have hu := (contDiffAt_and_hasDerivAt_legendreInv hP hB hh hA hε1 hg hneg hy).1
  have hx := legendreInv_mem_Ioo hP hB hh hA hε1 hg hneg hy
  rw [legendreDualPhase_def]
  exact (((hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)).comp y hu).add
    (contDiffAt_id.mul hu)).contDiffWithinAt

/-- First derivative of the Legendre-dual phase: for $y \in (-g'(B + h), -g'(B))$,
$$\psi'(y) = x(y).$$ -/
theorem deriv_legendreDualPhase {P : ℕ} {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    deriv (legendreDualPhase g B h) y = legendreInv g B h y := by
  have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  have hu_d := (contDiffAt_and_hasDerivAt_legendreInv hP hB hh hA hε1 hg hneg hy).2
  have hx := legendreInv_mem_Ioo hP hB hh hA hε1 hg hneg hy
  have hg_d : HasDerivAt g (-y) (legendreInv g B h y) := by
    rw [← deriv_legendreInv_eq hP hB hh hA hε1 hg hneg hy]
    exact ((hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).hasDerivAt
  have hcomp : HasDerivAt (fun w ↦ g (legendreInv g B h w))
      (-y * -(iteratedDeriv 2 g (legendreInv g B h y))⁻¹) y :=
    HasDerivAt.comp y hg_d hu_d
  have hprod : HasDerivAt (fun w ↦ w * legendreInv g B h w)
      (1 * legendreInv g B h y + y * -(iteratedDeriv 2 g (legendreInv g B h y))⁻¹) y :=
    (hasDerivAt_id y).mul hu_d
  have hsum : HasDerivAt (legendreDualPhase g B h) (legendreInv g B h y) y := by
    rw [legendreDualPhase_def]
    convert hcomp.add hprod using 1
    ring
  exact hsum.deriv

/-- Higher-order derivative shift for the Legendre-dual phase: for every $p \in \mathbb{N}$ and
$y \in (-g'(B + h), -g'(B))$,
$$\psi^{(p + 1)}(y) = x^{(p)}(y).$$ -/
theorem iteratedDeriv_succ_legendreDualPhase {P : ℕ} {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (p : ℕ) (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    iteratedDeriv (p + 1) (legendreDualPhase g B h) y =
      iteratedDeriv p (legendreInv g B h) y := by
  rw [iteratedDeriv_succ']
  have hev : deriv (legendreDualPhase g B h) =ᶠ[𝓝 y] legendreInv g B h := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with w hw
    exact deriv_legendreDualPhase hP hB hh hA hε1 hg hneg hw
  exact hev.iteratedDeriv_eq p

end Regularity

/-! ### Local calculus and composition-perturbation estimates -/

section CompositionPerturbation

private lemma contDiffAt_iteratedDeriv_top {f : ℝ → ℝ} :
    ∀ (n : ℕ) {x : ℝ}, ContDiffAt ℝ ⊤ f x → ContDiffAt ℝ ⊤ (iteratedDeriv n f) x
  | 0, _, hf => by simpa only [iteratedDeriv_zero] using hf
  | n + 1, _, hf => by
    rw [iteratedDeriv_succ']
    exact contDiffAt_iteratedDeriv_top n (hf.derivWithin (m := ⊤) (by simp))

private lemma iteratedDeriv_neg_rpow (α : ℝ) :
    ∀ (p : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv p (fun t : ℝ ↦ t ^ (-α)) x =
        (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (α + (i : ℝ))) * x ^ (-(α + (p : ℝ)))
  | 0, _, _ => by simp
  | p + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv p (fun t : ℝ ↦ t ^ (-α)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (α + (i : ℝ))) *
          t ^ (-(α + (p : ℝ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_neg_rpow α p ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := -(α + (p : ℝ))) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, pow_succ, Nat.cast_succ,
      show -(α + (p : ℝ)) - 1 = -(α + ((p : ℝ) + 1)) by ring]
    ring

private lemma rpow_iteratedDeriv_le_sum {α w_lo w : ℝ} (hα : 0 < α) (hw_lo : 0 < w_lo)
    (hw : w_lo ≤ w) {m N : ℕ} (hm : m ≤ N) :
    |iteratedDeriv m (fun t : ℝ ↦ t ^ (-α)) w| ≤
      ∑ k ∈ Finset.range (N + 1),
        (∏ i ∈ Finset.range k, (α + (i : ℝ))) * w_lo ^ (-(α + (k : ℝ))) := by
  have hw_pos : 0 < w := lt_of_lt_of_le hw_lo hw
  rw [iteratedDeriv_neg_rpow α m hw_pos, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity),
    abs_of_pos (Real.rpow_pos_of_pos hw_pos _)]
  have h1 : (∏ i ∈ Finset.range m, (α + (i : ℝ))) * w ^ (-(α + (m : ℝ))) ≤
      (∏ i ∈ Finset.range m, (α + (i : ℝ))) * w_lo ^ (-(α + (m : ℝ))) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hw_lo hw (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      (Finset.prod_nonneg fun i _ ↦ by positivity)
  exact h1.trans (Finset.single_le_sum (f := fun k ↦
    (∏ i ∈ Finset.range k, (α + (i : ℝ))) * w_lo ^ (-(α + (k : ℝ))))
    (fun k _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity)
      (Real.rpow_nonneg hw_lo.le _))
    (Finset.mem_range.mpr (by omega)))

private lemma iteratedDeriv_comp_const_mul_of_nhds {f : ℝ → ℝ} {c : ℝ} :
    ∀ (n : ℕ) {x : ℝ}, (∀ᶠ t in 𝓝 (c * x), ContDiffAt ℝ ⊤ f t) →
      iteratedDeriv n (fun w ↦ f (c * w)) x = c ^ n * iteratedDeriv n f (c * x)
  | 0, _, _ => by simp
  | n + 1, x, h => by
    rw [iteratedDeriv_succ]
    have hnear : ∀ᶠ w in 𝓝 x, ∀ᶠ t in 𝓝 (c * w), ContDiffAt ℝ ⊤ f t :=
      (continuous_const.mul continuous_id).continuousAt.eventually h.eventually_nhds
    have hev : iteratedDeriv n (fun w ↦ f (c * w)) =ᶠ[𝓝 x]
        fun w ↦ c ^ n * iteratedDeriv n f (c * w) :=
      hnear.mono fun w hw ↦ iteratedDeriv_comp_const_mul_of_nhds n hw
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (c * x) :=
      (contDiffAt_iteratedDeriv_top n h.self_of_nhds).differentiableAt (by simp)
    have hcomp' : HasDerivAt (fun w ↦ iteratedDeriv n f (c * w))
        (deriv (iteratedDeriv n f) (c * x) * c) x := by
      have h1 : HasDerivAt (fun w ↦ c * w) c x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
      exact hdiff.hasDerivAt.comp x h1
    have hcomp : HasDerivAt (fun w ↦ c ^ n * iteratedDeriv n f (c * w))
        (c ^ n * (deriv (iteratedDeriv n f) (c * x) * c)) x :=
      hcomp'.const_mul (c ^ n)
    rw [hev.deriv_eq, hcomp.deriv, iteratedDeriv_succ, pow_succ]
    ring

private lemma iteratedDeriv_succ_comp_of_nhds {G U : ℝ → ℝ} {z : ℝ} (k : ℕ)
    (hU : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U w)
    (hG : ∀ᶠ t in 𝓝 (U z), ContDiffAt ℝ ⊤ G t) :
    iteratedDeriv (k + 1) (G ∘ U) z =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i (deriv G ∘ U) z * iteratedDeriv (k - i + 1) U z := by
  rw [iteratedDeriv_succ']
  have hGU : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ G (U w) := hU.self_of_nhds.continuousAt.eventually hG
  have hderiv_ev : deriv (G ∘ U) =ᶠ[𝓝 z] (deriv G ∘ U) * deriv U := by
    filter_upwards [hU, hGU] with w hwU hwG
    exact ((hwG.differentiableAt (by simp)).hasDerivAt.comp w
      (hwU.differentiableAt (by simp)).hasDerivAt).deriv
  rw [hderiv_ev.iteratedDeriv_eq k]
  have hcd1 : ContDiffAt ℝ k (deriv G ∘ U) z :=
    ((hG.self_of_nhds.derivWithin (m := ⊤) (by simp)).comp z hU.self_of_nhds).of_le le_top
  have hcd2 : ContDiffAt ℝ k (deriv U) z :=
    (hU.self_of_nhds.derivWithin (m := ⊤) (by simp)).of_le le_top
  rw [iteratedDeriv_mul hcd1 hcd2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_succ']

private lemma exists_bound_iteratedDeriv_comp :
    ∀ (k : ℕ) (B_G B_U : ℝ), 0 ≤ B_G → 0 ≤ B_U →
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ i ≤ k, ∀ (G₀ U₀ : ℝ → ℝ) (z : ℝ),
          (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U₀ w) →
          (∀ᶠ t in 𝓝 (U₀ z), ContDiffAt ℝ ⊤ G₀ t) →
          (∀ m ≤ i, |iteratedDeriv m G₀ (U₀ z)| ≤ B_G) →
          (∀ m, 1 ≤ m → m ≤ i → |iteratedDeriv m U₀ z| ≤ B_U) →
          |iteratedDeriv i (G₀ ∘ U₀) z| ≤ K
  | 0, B_G, _, hBG, _ =>
    ⟨B_G, hBG, fun i hi G₀ U₀ z _ _ hG _ ↦ by
      obtain rfl := Nat.le_zero.mp hi; simpa using hG 0 le_rfl⟩
  | k + 1, B_G, B_U, hBG, hBU => by
    obtain ⟨K, hK0, hK⟩ := exists_bound_iteratedDeriv_comp k B_G B_U hBG hBU
    set K' : ℝ := max K (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * K * B_U)
    refine ⟨K', le_trans hK0 (le_max_left _ _), fun i hi G₀ U₀ z hU₀ hG₀ hBG₀ hBU₀ ↦ ?_⟩
    by_cases hik : i ≤ k
    · exact (hK i hik G₀ U₀ z hU₀ hG₀ hBG₀ hBU₀).trans (le_max_left _ _)
    · obtain rfl : i = k + 1 := by omega
      rw [iteratedDeriv_succ_comp_of_nhds k hU₀ hG₀]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)).trans
        (le_max_right _ _)
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hA : |iteratedDeriv j (deriv G₀ ∘ U₀) z| ≤ K :=
        hK j hjk (deriv G₀) U₀ z hU₀ (hG₀.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
          (fun m hm ↦ by rw [← iteratedDeriv_succ']; exact hBG₀ (m + 1) (by omega))
          (fun m hm1 hm2 ↦ hBU₀ m hm1 (by omega))
      have hB : |iteratedDeriv (k - j + 1) U₀ z| ≤ B_U := hBU₀ (k - j + 1) (by omega) (by omega)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) hB (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hK0)

private lemma exists_perturbation_iteratedDeriv_comp :
    ∀ (k : ℕ) (B_G B_U : ℝ), 0 ≤ B_G → 0 ≤ B_U →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ i ≤ k, ∀ (a b : ℝ) (G G₀ U U₀ : ℝ → ℝ) (z δ η : ℝ),
          0 ≤ δ → 0 ≤ η →
          U z ∈ Set.Icc a b → U₀ z ∈ Set.Icc a b →
          (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U w) →
          (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U₀ w) →
          (∀ᶠ t in 𝓝 (U z), ContDiffAt ℝ ⊤ G t) →
          (∀ᶠ t in 𝓝 (U₀ z), ContDiffAt ℝ ⊤ G₀ t) →
          (∀ t ∈ Set.Icc a b, ContDiffAt ℝ ⊤ G₀ t) →
          (∀ m ≤ i + 1, ∀ t ∈ Set.Icc a b, |iteratedDeriv m G₀ t| ≤ B_G) →
          (∀ m ≤ i, |iteratedDeriv m G (U z) - iteratedDeriv m G₀ (U z)| ≤ δ) →
          (∀ m, 1 ≤ m → m ≤ i → |iteratedDeriv m U z| ≤ B_U) →
          (∀ m, 1 ≤ m → m ≤ i → |iteratedDeriv m U₀ z| ≤ B_U) →
          (∀ m ≤ i, |iteratedDeriv m U z - iteratedDeriv m U₀ z| ≤ η) →
          |iteratedDeriv i (G ∘ U) z - iteratedDeriv i (G₀ ∘ U₀) z| ≤ C * (δ + η)
  | 0, B_G, _, hBG, _ => by
    refine ⟨1 + B_G, by linarith,
      fun i hi a b G G₀ U U₀ z δ η hδ hη hUz hU₀z _ _ _ _ hG₀_Icc hBG₀ hdiffG _ _ hdiffU ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hi
    simp only [iteratedDeriv_zero, Function.comp_apply]
    have h1 : |G (U z) - G₀ (U z)| ≤ δ := by simpa using hdiffG 0 le_rfl
    have hmvt : |G₀ (U z) - G₀ (U₀ z)| ≤ B_G * |U z - U₀ z| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht ↦ ((hG₀_Icc t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
          (fun t ht ↦ by
            simpa only [Real.norm_eq_abs, ← iteratedDeriv_one] using hBG₀ 1 le_rfl t ht)
          (convex_Icc a b) hU₀z hUz
    have h2 : |U z - U₀ z| ≤ η := by simpa using hdiffU 0 le_rfl
    rw [show G (U z) - G₀ (U₀ z) = (G (U z) - G₀ (U z)) + (G₀ (U z) - G₀ (U₀ z)) by ring]
    calc |(G (U z) - G₀ (U z)) + (G₀ (U z) - G₀ (U₀ z))|
        ≤ |G (U z) - G₀ (U z)| + |G₀ (U z) - G₀ (U₀ z)| := abs_add_le _ _
      _ ≤ δ + B_G * η := by linarith [mul_le_mul_of_nonneg_left h2 hBG]
      _ ≤ (1 + B_G) * (δ + η) := by nlinarith
  | k + 1, B_G, B_U, hBG, hBU => by
    obtain ⟨C, hC0, hC⟩ := exists_perturbation_iteratedDeriv_comp k B_G B_U hBG hBU
    obtain ⟨K, hK0, hK⟩ := exists_bound_iteratedDeriv_comp k B_G B_U hBG hBU
    set C' : ℝ := max C (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (C * B_U + K))
    refine ⟨C', le_trans hC0 (le_max_left _ _),
      fun i hi a b G G₀ U U₀ z δ η hδ hη hUz hU₀z hU hU₀ hG hG₀ hG₀_Icc hBG₀ hdiffG hBU_U hBU_U₀
        hdiffU ↦ ?_⟩
    by_cases hik : i ≤ k
    · exact (hC i hik a b G G₀ U U₀ z δ η hδ hη hUz hU₀z hU hU₀ hG hG₀ hG₀_Icc hBG₀ hdiffG
        hBU_U hBU_U₀ hdiffU).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · obtain rfl : i = k + 1 := by omega
      rw [iteratedDeriv_succ_comp_of_nhds k hU hG, iteratedDeriv_succ_comp_of_nhds k hU₀ hG₀,
        ← Finset.sum_sub_distrib]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hA_d : |iteratedDeriv j (deriv G ∘ U) z - iteratedDeriv j (deriv G₀ ∘ U₀) z| ≤
          C * (δ + η) :=
        hC j hjk a b (deriv G) (deriv G₀) U U₀ z δ η hδ hη hUz hU₀z hU hU₀
          (hG.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
          (hG₀.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
          (fun t ht ↦ (hG₀_Icc t ht).derivWithin (m := ⊤) (by simp))
          (fun m hm t ht ↦ by rw [← iteratedDeriv_succ']; exact hBG₀ (m + 1) (by omega) t ht)
          (fun m hm ↦ by
            rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hdiffG (m + 1) (by omega))
          (fun m hm1 hm2 ↦ hBU_U m hm1 (by omega))
          (fun m hm1 hm2 ↦ hBU_U₀ m hm1 (by omega))
          (fun m hm ↦ hdiffU m (by omega))
      have hA0 : |iteratedDeriv j (deriv G₀ ∘ U₀) z| ≤ K :=
        hK j hjk (deriv G₀) U₀ z hU₀ (hG₀.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
          (fun m hm ↦ by rw [← iteratedDeriv_succ']; exact hBG₀ (m + 1) (by omega) (U₀ z) hU₀z)
          (fun m hm1 hm2 ↦ hBU_U₀ m hm1 (by omega))
      have hB : |iteratedDeriv (k - j + 1) U z| ≤ B_U := hBU_U (k - j + 1) (by omega) (by omega)
      have hB_d : |iteratedDeriv (k - j + 1) U z - iteratedDeriv (k - j + 1) U₀ z| ≤ η :=
        hdiffU (k - j + 1) (by omega)
      set A₁ := iteratedDeriv j (deriv G ∘ U) z
      set A₀ := iteratedDeriv j (deriv G₀ ∘ U₀) z
      set B₁ := iteratedDeriv (k - j + 1) U z
      set B₀ := iteratedDeriv (k - j + 1) U₀ z
      rw [show (k.choose j : ℝ) * A₁ * B₁ - (k.choose j : ℝ) * A₀ * B₀ =
        (k.choose j : ℝ) * ((A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hin : |(A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)| ≤ (C * B_U + K) * (δ + η) := by
        calc |(A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)|
            ≤ |A₁ - A₀| * |B₁| + |A₀| * |B₁ - B₀| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ C * (δ + η) * B_U + K * η :=
              add_le_add (mul_le_mul hA_d hB (abs_nonneg _) (mul_nonneg hC0 (by linarith)))
                (mul_le_mul hA0 hB_d (abs_nonneg _) hK0)
          _ ≤ (C * B_U + K) * (δ + η) := by nlinarith
      calc (k.choose j : ℝ) * |(A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)|
          ≤ (k.choose j : ℝ) * ((C * B_U + K) * (δ + η)) :=
            mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg _)
        _ = (k.choose j : ℝ) * (C * B_U + K) * (δ + η) := by ring

end CompositionPerturbation

/-! ### Dimensionless rescaling and proof of the Legendre-dual monomial theorem -/

section MainTheorem

private lemma mul_mem_Ioo_of_div_mem_Ioo {a b c x : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Ioo (a / c) (b / c)) : c * x ∈ Set.Ioo a b :=
  ⟨by have := mul_lt_mul_of_pos_left hx.1 hc; rwa [mul_div_cancel₀ _ hc.ne'] at this,
   by have := mul_lt_mul_of_pos_left hx.2 hc; rwa [mul_div_cancel₀ _ hc.ne'] at this⟩

private lemma dimless_F_approx {P : ℕ} {g : ℝ → ℝ} {B h s A ε t : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hA : 0 < A) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (ht : t ∈ Set.Ioo 1 (1 + h / B)) {q : ℕ} (hq : q < P) :
    |iteratedDeriv q (fun w ↦ -deriv g (B * w) / A) t -
        iteratedDeriv q (fun w : ℝ ↦ w ^ (-s)) t| ≤
      (∏ i ∈ Finset.range q, (s + (i : ℝ))) * ε := by
  rcases monomial_neg_sign_extract (by omega) hB hh.le hA hε1 hg hneg with ⟨hs, hcd, hbd⟩
  have hBt : B * t ∈ Set.Ioo B (B + h) :=
    ⟨by nlinarith [ht.1], by
      have := mul_lt_mul_of_pos_left ht.2 hB
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hB.ne'] at this⟩
  have hnhd : ∀ᶠ u in 𝓝 (B * t), ContDiffAt ℝ ⊤ (deriv g) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hBt] with u hu
    exact (hcd.contDiffAt (Icc_mem_nhds hu.1 hu.2)).derivWithin (m := ⊤) (by simp)
  have hF_eq : iteratedDeriv q (fun w ↦ -deriv g (B * w) / A) t =
      -(A⁻¹ * B ^ q) * iteratedDeriv (q + 1) g (B * t) := by
    have hfun : (fun w ↦ -deriv g (B * w) / A) = fun w ↦ (-A⁻¹) * deriv g (B * w) := by
      ext w; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul_of_nhds q hnhd,
      ← iteratedDeriv_succ']
    ring
  have ht_pos : 0 < t := by linarith [ht.1]
  rw [hF_eq, iteratedDeriv_neg_rpow s q ht_pos]
  set Q : ℝ := ∏ i ∈ Finset.range q, (s + (i : ℝ))
  have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun i _ ↦ by positivity
  have hpowB : B ^ q * (B ^ s * (B * t) ^ (-(s + (q : ℝ)))) = t ^ (-(s + (q : ℝ))) := by
    rw [Real.mul_rpow hB.le ht_pos.le, ← mul_assoc (B ^ s), ← Real.rpow_add hB,
      show s + -(s + (q : ℝ)) = -(q : ℝ) by ring, ← Real.rpow_natCast B q,
      ← mul_assoc, ← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero, one_mul]
  have hcancel : (A⁻¹ * B ^ q) * ((A * B ^ s) * (B * t) ^ (-(s + (q : ℝ)))) =
      t ^ (-(s + (q : ℝ))) := by
    calc (A⁻¹ * B ^ q) * ((A * B ^ s) * (B * t) ^ (-(s + (q : ℝ))))
        = (A⁻¹ * A) * (B ^ q * (B ^ s * (B * t) ^ (-(s + (q : ℝ))))) := by ring
      _ = t ^ (-(s + (q : ℝ))) := by rw [inv_mul_cancel₀ hA.ne', one_mul, hpowB]
  have hrewrite :
      -(A⁻¹ * B ^ q) * iteratedDeriv (q + 1) g (B * t) - (-1 : ℝ) ^ q * Q * t ^ (-(s + (q : ℝ))) =
      -(A⁻¹ * B ^ q) * (iteratedDeriv (q + 1) g (B * t) -
        (-1 : ℝ) * (-1 : ℝ) ^ q * Q * (A * B ^ s) * (B * t) ^ (-(s + (q : ℝ)))) := by
    rw [← hcancel]; ring
  rw [hrewrite, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ A⁻¹ * B ^ q)]
  have hbd_q := hbd q hq (B * t) ⟨hBt.1.le, hBt.2.le⟩
  have ht_le : t ^ (-(s + (q : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hε_nn : 0 ≤ ε := by
    have h0 := hbd 0 (by omega) B ⟨le_rfl, by linarith⟩
    have hpos : 0 < A * B ^ s * B ^ (-s) :=
      mul_pos (mul_pos hA (Real.rpow_pos_of_pos hB s)) (Real.rpow_pos_of_pos hB _)
    simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one,
      Nat.cast_zero, add_zero] at h0
    nlinarith [abs_nonneg (iteratedDeriv 1 g B - (-1 : ℝ) * (A * B ^ s) * B ^ (-s))]
  calc A⁻¹ * B ^ q * |iteratedDeriv (q + 1) g (B * t) -
          (-1 : ℝ) * (-1 : ℝ) ^ q * Q * (A * B ^ s) * (B * t) ^ (-(s + (q : ℝ)))|
      ≤ A⁻¹ * B ^ q * (ε * Q * (A * B ^ s) * (B * t) ^ (-(s + (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbd_q (by positivity)
    _ = Q * ε * ((A⁻¹ * B ^ q) * ((A * B ^ s) * (B * t) ^ (-(s + (q : ℝ))))) := by ring
    _ = Q * ε * t ^ (-(s + (q : ℝ))) := by rw [hcancel]
    _ ≤ Q * ε * 1 := mul_le_mul_of_nonneg_left ht_le (mul_nonneg hQ_nn hε_nn)
    _ = Q * ε := mul_one _

private lemma dimless_deriv_F_lower {P : ℕ} {g : ℝ → ℝ} {B h s A ε t : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε < 1 / 2)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (ht : t ∈ Set.Ioo 1 (1 + h / B)) :
    s * (2 : ℝ) ^ (-(s + 2)) ≤ |deriv (fun w ↦ -deriv g (B * w) / A) t| := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  have hBt : B * t ∈ Set.Ioo B (B + h) :=
    ⟨by nlinarith [ht.1], by
      have := mul_lt_mul_of_pos_left ht.2 hB
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hB.ne'] at this⟩
  have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  have hnhd : ∀ᶠ u in 𝓝 (B * t), ContDiffAt ℝ ⊤ (deriv g) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hBt] with u hu
    exact (hcd.contDiffAt (Icc_mem_nhds hu.1 hu.2)).derivWithin (m := ⊤) (by simp)
  have hd : deriv (fun w ↦ -deriv g (B * w) / A) t =
      -(A⁻¹ * B) * iteratedDeriv 2 g (B * t) := by
    rw [← iteratedDeriv_one]
    have hfun : (fun w ↦ -deriv g (B * w) / A) = fun w ↦ (-A⁻¹) * deriv g (B * w) := by
      ext w; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul_of_nhds 1 hnhd,
      ← iteratedDeriv_succ', pow_one]
    ring
  rw [hd, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ A⁻¹ * B)]
  have h2 := iteratedDeriv_two_pos hP hB hh.le hA (by linarith) hg hneg ⟨hBt.1.le, hBt.2.le⟩
  rw [abs_of_pos h2.2]
  have ht_pos : 0 < t := by linarith [ht.1]
  have ht_le2 : t ≤ 2 := by have : h / B ≤ 1 := (div_le_one hB).mpr hhB; linarith [ht.2]
  have hpowB : B * (B ^ s * (B * t) ^ (-(s + 1))) = t ^ (-(s + 1)) := by
    rw [Real.mul_rpow hB.le ht_pos.le, ← mul_assoc (B ^ s), ← Real.rpow_add hB,
      show s + -(s + 1) = -1 by ring, ← mul_assoc, Real.rpow_neg_one, mul_inv_cancel₀ hB.ne',
      one_mul]
  have h2_id : (2 : ℝ) ^ (-(s + 2)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s + 1)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]; congr 1; ring
  calc s * (2 : ℝ) ^ (-(s + 2))
      = (1 / 2) * s * (2 : ℝ) ^ (-(s + 1)) := by rw [h2_id]; ring
    _ ≤ (1 - ε) * s * t ^ (-(s + 1)) :=
        mul_le_mul (by nlinarith)
          (Real.rpow_le_rpow_of_nonpos ht_pos ht_le2 (by linarith))
          (Real.rpow_nonneg zero_le_two _) (by nlinarith)
    _ = A⁻¹ * B * ((1 - ε) * s * (A * B ^ s) * (B * t) ^ (-(s + 1))) := by
        calc (1 - ε) * s * t ^ (-(s + 1))
            = (1 - ε) * s * ((A⁻¹ * A) * (B * (B ^ s * (B * t) ^ (-(s + 1))))) := by
              rw [inv_mul_cancel₀ hA.ne', one_mul, hpowB]
          _ = A⁻¹ * B * ((1 - ε) * s * (A * B ^ s) * (B * t) ^ (-(s + 1))) := by ring
    _ ≤ A⁻¹ * B * iteratedDeriv 2 g (B * t) := mul_le_mul_of_nonneg_left h2.1 (by positivity)

private lemma dimless_z_and_U_bounds {P : ℕ} {g : ℝ → ℝ} {B h s A ε z : ℝ}
    (hP : 2 ≤ P) (hB : 0 < B) (hh : 0 < h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε < 1 / 2)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) (hneg : deriv g B < 0)
    (hz : z ∈ Set.Ioo ((-deriv g (B + h)) / A) ((-deriv g B) / A)) :
    z ∈ Set.Icc ((2 : ℝ) ^ (-(s + 1))) 2 ∧
      legendreInv g B h (A * z) / B ∈ Set.Ioo 1 (1 + h / B) ∧
      legendreInv g B h (A * z) / B ∈ Set.Icc ((2 : ℝ) ^ (-(1 / s))) ((2 : ℝ) ^ (1 + 1 / s)) ∧
      z ^ (-(1 / s)) ∈ Set.Icc ((2 : ℝ) ^ (-(1 / s))) ((2 : ℝ) ^ (1 + 1 / s)) := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  have h1s : 0 < 1 / s := one_div_pos.mpr hs
  obtain ⟨hlo_g, _, hhi_g⟩ :=
    deriv_neg_bounds_of_hasMonomial (by omega) hB hh.le hhB hA (by linarith) hg hneg
  have hz_lo : (2 : ℝ) ^ (-(s + 1)) < z := by
    have h1 : (2 : ℝ) ^ (-(s + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
      congr 1; ring
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) ≤ (-deriv g (B + h)) / A := by
      rw [le_div_iff₀ hA]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg zero_le_two _)) hA.le).trans
        hlo_g
    linarith [hz.1]
  have hz_hi : z < 2 := by
    have h2 : (-deriv g B) / A ≤ 1 + ε := (div_le_iff₀ hA).mpr hhi_g
    linarith [hz.2]
  have hz_pos : 0 < z := lt_trans (Real.rpow_pos_of_pos two_pos _) hz_lo
  have hx := legendreInv_mem_Ioo hP hB hh hA (by linarith) hg hneg
    (mul_mem_Ioo_of_div_mem_Ioo hA hz)
  have hU_Ioo : legendreInv g B h (A * z) / B ∈ Set.Ioo 1 (1 + h / B) :=
    ⟨(one_lt_div hB).mpr hx.1, by
      rw [div_lt_iff₀ hB, add_mul, one_mul, div_mul_cancel₀ _ hB.ne']; exact hx.2⟩
  have hU_le2 : legendreInv g B h (A * z) / B ≤ 2 := by
    have : h / B ≤ 1 := (div_le_one hB).mpr hhB; linarith [hU_Ioo.2]
  have ha_le1 : (2 : ℝ) ^ (-(1 / s)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have h2_leb : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + 1 / s) := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hU0_lo : (2 : ℝ) ^ (-(1 / s)) ≤ z ^ (-(1 / s)) :=
    Real.rpow_le_rpow_of_nonpos hz_pos hz_hi.le (by linarith)
  have hU0_hi : z ^ (-(1 / s)) ≤ (2 : ℝ) ^ (1 + 1 / s) := by
    calc z ^ (-(1 / s))
        ≤ ((2 : ℝ) ^ (-(s + 1))) ^ (-(1 / s)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hz_lo.le (by linarith)
      _ = (2 : ℝ) ^ (1 + 1 / s) := by rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp
  exact ⟨⟨hz_lo.le, hz_hi.le⟩, hU_Ioo, ⟨ha_le1.trans hU_Ioo.1.le, hU_le2.trans h2_leb⟩,
    ⟨hU0_lo, hU0_hi⟩⟩

private lemma dimless_leibniz_identity {F F₀ U U₀ : ℝ → ℝ} {z : ℝ} (N : ℕ)
    (hU : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U w) (hU₀ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U₀ w)
    (hF : ∀ᶠ t in 𝓝 (U z), ContDiffAt ℝ ⊤ F t) (hF₀ : ∀ᶠ t in 𝓝 (U₀ z), ContDiffAt ℝ ⊤ F₀ t)
    (hFU : F ∘ U =ᶠ[𝓝 z] id) (hF₀U₀ : F₀ ∘ U₀ =ᶠ[𝓝 z] id) :
    deriv F (U z) * (iteratedDeriv (N + 1) U z - iteratedDeriv (N + 1) U₀ z) =
      -(deriv F (U z) - deriv F₀ (U₀ z)) * iteratedDeriv (N + 1) U₀ z -
        ∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) *
          (iteratedDeriv (j + 1) (deriv F ∘ U) z * iteratedDeriv (N - j) U z -
            iteratedDeriv (j + 1) (deriv F₀ ∘ U₀) z * iteratedDeriv (N - j) U₀ z) := by
  have hderiv_one : ∀ {G V : ℝ → ℝ},
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ V w) → (∀ᶠ t in 𝓝 (V z), ContDiffAt ℝ ⊤ G t) →
      (G ∘ V =ᶠ[𝓝 z] id) → (deriv G ∘ V) * deriv V =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
    intro G V hV hG hGV
    filter_upwards [hGV.eventually_nhds, hV, hV.self_of_nhds.continuousAt.eventually hG] with
      w hw_id hwV hwG
    have h3 := ((hwG.differentiableAt (by simp)).hasDerivAt.comp w
      (hwV.differentiableAt (by simp)).hasDerivAt).deriv
    rw [Filter.EventuallyEq.deriv_eq hw_id, deriv_id] at h3
    exact h3.symm
  have hprod_eq : iteratedDeriv N ((deriv F ∘ U) * deriv U) z =
      iteratedDeriv N ((deriv F₀ ∘ U₀) * deriv U₀) z := by
    rw [(hderiv_one hU hF hFU).iteratedDeriv_eq N, (hderiv_one hU₀ hF₀ hF₀U₀).iteratedDeriv_eq N]
  have hcd_dFU : ContDiffAt ℝ N (deriv F ∘ U) z :=
    ((hF.self_of_nhds.derivWithin (m := ⊤) (by simp)).comp z hU.self_of_nhds).of_le le_top
  have hcd_dU : ContDiffAt ℝ N (deriv U) z :=
    (hU.self_of_nhds.derivWithin (m := ⊤) (by simp)).of_le le_top
  have hcd_dF₀U₀ : ContDiffAt ℝ N (deriv F₀ ∘ U₀) z :=
    ((hF₀.self_of_nhds.derivWithin (m := ⊤) (by simp)).comp z hU₀.self_of_nhds).of_le le_top
  have hcd_dU₀ : ContDiffAt ℝ N (deriv U₀) z :=
    (hU₀.self_of_nhds.derivWithin (m := ⊤) (by simp)).of_le le_top
  rw [iteratedDeriv_mul hcd_dFU hcd_dU, iteratedDeriv_mul hcd_dF₀U₀ hcd_dU₀] at hprod_eq
  have hsub : ∑ i ∈ Finset.range (N + 1),
      ((N.choose i : ℝ) * iteratedDeriv i (deriv F ∘ U) z * iteratedDeriv (N - i + 1) U z -
        (N.choose i : ℝ) * iteratedDeriv i (deriv F₀ ∘ U₀) z * iteratedDeriv (N - i + 1) U₀ z) =
      0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∀ i, iteratedDeriv (N - i) (deriv U) z = iteratedDeriv (N - i + 1) U z :=
      fun i ↦ (iteratedDeriv_succ' (n := N - i) (f := U)).symm ▸ rfl
    have h2 : ∀ i, iteratedDeriv (N - i) (deriv U₀) z = iteratedDeriv (N - i + 1) U₀ z :=
      fun i ↦ (iteratedDeriv_succ' (n := N - i) (f := U₀)).symm ▸ rfl
    simp only [← h1, ← h2]
    exact sub_eq_zero.mpr hprod_eq
  rw [Finset.sum_range_succ'] at hsub
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
    Function.comp_apply, Nat.sub_zero] at hsub
  have hsum_eq :
      ∑ j ∈ Finset.range N,
        ((N.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) (deriv F ∘ U) z *
            iteratedDeriv (N - (j + 1) + 1) U z -
          (N.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) (deriv F₀ ∘ U₀) z *
            iteratedDeriv (N - (j + 1) + 1) U₀ z) =
      ∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) *
        (iteratedDeriv (j + 1) (deriv F ∘ U) z * iteratedDeriv (N - j) U z -
          iteratedDeriv (j + 1) (deriv F₀ ∘ U₀) z * iteratedDeriv (N - j) U₀ z) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [show N - (j + 1) + 1 = N - j by omega]; ring
  linarith [hsub, hsum_eq]

private lemma exists_dimless_inv_deriv_bound (s : ℝ) (hs : 0 < s) :
    ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (B h A ε : ℝ) (g : ℝ → ℝ),
        0 < B → 0 < h → h ≤ B → 0 < A → 0 ≤ ε → ε < 1 / 2 →
        HasMonomialSmoothScaleOrder (max 2 (N + 1)) g B h s A ε →
        deriv g B < 0 →
        ∀ z ∈ Set.Ioo ((-deriv g (B + h)) / A) ((-deriv g B) / A),
          ∀ p ≤ N,
            |iteratedDeriv p (fun w ↦ legendreInv g B h (A * w) / B) z -
              iteratedDeriv p (fun w : ℝ ↦ w ^ (-(1 / s))) z| ≤ M * ε
  | 0 => by
    have h1s : 0 < 1 / s := one_div_pos.mpr hs
    set z_lo : ℝ := (2 : ℝ) ^ (-(s + 1))
    set L₀ : ℝ := (1 / s) * z_lo ^ (-(1 / s + 1))
    have hL₀ : 0 ≤ L₀ := by positivity
    refine ⟨L₀, hL₀, fun B h A ε g hB hh hhB hA _ hε1 hg hneg z hz p hp ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hp
    simp only [iteratedDeriv_zero]
    obtain ⟨hz_Icc, hU_Ioo, _, _⟩ :=
      dimless_z_and_U_bounds (le_max_left 2 1) hB hh hhB hA hε1 hg hneg hz
    set t : ℝ := legendreInv g B h (A * z) / B
    have ht_pos : 0 < t := by linarith [hU_Ioo.1]
    have ht_le2 : t ≤ 2 := by have : h / B ≤ 1 := (div_le_one hB).mpr hhB; linarith [hU_Ioo.2]
    have hFt : -deriv g (B * t) / A = z := by
      rw [mul_div_cancel₀ _ hB.ne',
        deriv_legendreInv_eq (le_max_left 2 1) hB hh hA (by linarith) hg hneg
          (mul_mem_Ioo_of_div_mem_Ioo hA hz), neg_neg, mul_div_cancel_left₀ _ hA.ne']
    have hU₀_F₀ : (t ^ (-s)) ^ (-(1 / s)) = t := by
      rw [← Real.rpow_mul ht_pos.le, neg_mul_neg, mul_one_div_cancel hs.ne', Real.rpow_one]
    have hF₀_mem : t ^ (-s) ∈ Set.Icc z_lo 2 :=
      ⟨(Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos ht_pos ht_le2 (by linarith)),
       (Real.rpow_le_one_of_one_le_of_nonpos hU_Ioo.1.le (by linarith)).trans one_le_two⟩
    have hmvt : |t - z ^ (-(1 / s))| ≤ L₀ * |t ^ (-s) - z| := by
      conv_lhs => rw [← hU₀_F₀]
      have hz_lo_pos : 0 < z_lo := Real.rpow_pos_of_pos two_pos _
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc z_lo 2)
          (fun w hw ↦
            (Real.hasDerivAt_rpow_const (p := -(1 / s))
              (Or.inl (lt_of_lt_of_le hz_lo_pos hw.1).ne')).hasDerivWithinAt)
          (fun w hw ↦ by
            have hw_pos : 0 < w := lt_of_lt_of_le hz_lo_pos hw.1
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos h1s,
              abs_of_pos (Real.rpow_pos_of_pos hw_pos _),
              show -(1 / s) - 1 = -(1 / s + 1) by ring]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hz_lo_pos hw.1 (by linarith)) h1s.le)
          (convex_Icc z_lo 2) hz_Icc hF₀_mem
    have hF_close : |t ^ (-s) - z| ≤ ε := by
      rw [abs_sub_comm, ← hFt]
      simpa using dimless_F_approx (le_max_left 2 1) hB hh hA (by linarith) hg hneg hU_Ioo
        (q := 0) (by omega)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hF_close hL₀)
  | N + 1 => by
    have h1s : 0 < 1 / s := one_div_pos.mpr hs
    obtain ⟨M_N, hM_N0, hM_N⟩ := exists_dimless_inv_deriv_bound s hs N
    set t_lo : ℝ := (2 : ℝ) ^ (-(1 / s))
    set t_hi : ℝ := (2 : ℝ) ^ (1 + 1 / s)
    set z_lo : ℝ := (2 : ℝ) ^ (-(s + 1))
    set B_G : ℝ := ∑ k ∈ Finset.range (N + 3),
      (∏ i ∈ Finset.range k, (s + (i : ℝ))) * t_lo ^ (-(s + (k : ℝ)))
    set B_U₀ : ℝ := ∑ k ∈ Finset.range (N + 2),
      (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) * z_lo ^ (-(1 / s + (k : ℝ)))
    set B_U : ℝ := B_U₀ + M_N
    set D_F : ℝ := ∑ k ∈ Finset.range (N + 2), ∏ i ∈ Finset.range k, (s + (i : ℝ))
    have hBG0 : 0 ≤ B_G := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
    have hBU0 : 0 ≤ B_U₀ := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
    have hBU : 0 ≤ B_U := add_nonneg hBU0 hM_N0
    have hDF0 : 0 ≤ D_F := Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun i _ ↦ by positivity
    obtain ⟨C, hC0, hC⟩ := exists_perturbation_iteratedDeriv_comp N B_G B_U hBG0 hBU
    obtain ⟨K, hK0, hK⟩ := exists_bound_iteratedDeriv_comp N B_G B_U hBG0 hBU
    set c_F : ℝ := s * (2 : ℝ) ^ (-(s + 2))
    have hc_F : 0 < c_F := mul_pos hs (Real.rpow_pos_of_pos two_pos _)
    set R : ℝ := C * (D_F + M_N) * B_U₀ +
      ∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) * (C * (D_F + M_N) * B_U + K * M_N)
    refine ⟨max M_N (R / c_F), le_trans hM_N0 (le_max_left _ _),
      fun B h A ε g hB hh hhB hA hε0 hε1 hg hneg z hz p hp ↦ ?_⟩
    have hgN : HasMonomialSmoothScaleOrder (max 2 (N + 1)) g B h s A ε :=
      hg.mono_order (by omega)
    by_cases hpN : p ≤ N
    · exact (hM_N B h A ε g hB hh hhB hA hε0 hε1 hgN hneg z hz p hpN).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0)
    · obtain rfl : p = N + 1 := by omega
      set F : ℝ → ℝ := fun t ↦ -deriv g (B * t) / A
      set F₀ : ℝ → ℝ := fun t ↦ t ^ (-s)
      set U : ℝ → ℝ := fun w ↦ legendreInv g B h (A * w) / B
      set U₀ : ℝ → ℝ := fun w ↦ w ^ (-(1 / s))
      obtain ⟨hz_Icc, hU_Ioo, hU_Icc, hU₀_Icc⟩ :=
        dimless_z_and_U_bounds (le_max_left 2 _) hB hh hhB hA hε1 hg hneg hz
      have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) :=
        (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
      have hcd_inv := contDiffOn_legendreInv (le_max_left 2 _) hB hh hA (by linarith) hg hneg
      have hU_nhd : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U w := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
        have hw' := isOpen_Ioo.mem_nhds (mul_mem_Ioo_of_div_mem_Ioo hA hw)
        exact ((hcd_inv.contDiffAt hw').comp w (contDiffAt_const.mul contDiffAt_id)).div_const B
      have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hz_Icc.1
      have hU₀_nhd : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ⊤ U₀ w := by
        filter_upwards [isOpen_Ioi.mem_nhds hz_pos] with w hw
        exact Real.contDiffAt_rpow_const_of_ne hw.ne'
      have hF_nhd : ∀ᶠ t in 𝓝 (U z), ContDiffAt ℝ ⊤ F t := by
        filter_upwards [isOpen_Ioo.mem_nhds hU_Ioo] with t ht
        have hBt : B * t ∈ Set.Ioo B (B + h) :=
          ⟨by nlinarith [ht.1], by
            have := mul_lt_mul_of_pos_left ht.2 hB
            rwa [mul_add, mul_one, mul_div_cancel₀ _ hB.ne'] at this⟩
        exact (((hcd.contDiffAt (Icc_mem_nhds hBt.1 hBt.2)).derivWithin (m := ⊤) (by simp)).comp t
          (contDiffAt_const.mul contDiffAt_id)).neg.div_const A
      have ht_lo_pos : 0 < t_lo := Real.rpow_pos_of_pos two_pos _
      have hF₀_Icc : ∀ t ∈ Set.Icc t_lo t_hi, ContDiffAt ℝ ⊤ F₀ t := fun t ht ↦
        Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le ht_lo_pos ht.1).ne'
      have hF₀_nhd : ∀ᶠ t in 𝓝 (U₀ z), ContDiffAt ℝ ⊤ F₀ t := by
        filter_upwards [isOpen_Ioi.mem_nhds (lt_of_lt_of_le ht_lo_pos hU₀_Icc.1)] with t ht
        exact Real.contDiffAt_rpow_const_of_ne ht.ne'
      have hBG₀_bd : ∀ m ≤ N + 1, ∀ t ∈ Set.Icc t_lo t_hi,
          |iteratedDeriv m (deriv F₀) t| ≤ B_G := fun m hm t ht ↦ by
        rw [← iteratedDeriv_succ']
        exact rpow_iteratedDeriv_le_sum hs ht_lo_pos ht.1 (by omega)
      have hBU₀_bd : ∀ m ≤ N + 1, |iteratedDeriv m U₀ z| ≤ B_U₀ := fun m hm ↦
        rpow_iteratedDeriv_le_sum h1s (Real.rpow_pos_of_pos two_pos _) hz_Icc.1 hm
      have hBU_U_bd : ∀ m ≤ N, |iteratedDeriv m U z| ≤ B_U := fun m hm ↦ by
        have hd := hM_N B h A ε g hB hh hhB hA hε0 hε1 hgN hneg z hz m hm
        have h0 := hBU₀_bd m (by omega)
        have htri := abs_sub_abs_le_abs_sub (iteratedDeriv m U z) (iteratedDeriv m U₀ z)
        nlinarith [hM_N0]
      have hDF_bd : ∀ m ≤ N,
          |iteratedDeriv m (deriv F) (U z) - iteratedDeriv m (deriv F₀) (U z)| ≤ D_F * ε :=
        fun m hm ↦ by
          rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
          refine (dimless_F_approx (le_max_left 2 _) hB hh hA (by linarith) hg hneg hU_Ioo
            (q := m + 1) (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hε0)
          exact Finset.single_le_sum (f := fun k ↦ ∏ i ∈ Finset.range k, (s + (i : ℝ)))
            (fun k _ ↦ Finset.prod_nonneg fun i _ ↦ by positivity)
            (Finset.mem_range.mpr (by omega))
      have hFU_id : F ∘ U =ᶠ[𝓝 z] id := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
        change -deriv g (B * (legendreInv g B h (A * w) / B)) / A = w
        rw [mul_div_cancel₀ _ hB.ne',
          deriv_legendreInv_eq (le_max_left 2 _) hB hh hA (by linarith) hg hneg
            (mul_mem_Ioo_of_div_mem_Ioo hA hw), neg_neg, mul_div_cancel_left₀ _ hA.ne']
      have hF₀U₀_id : F₀ ∘ U₀ =ᶠ[𝓝 z] id := by
        filter_upwards [isOpen_Ioi.mem_nhds hz_pos] with w hw
        change (w ^ (-(1 / s))) ^ (-s) = w
        rw [← Real.rpow_mul hw.le, neg_mul_neg, one_div_mul_cancel hs.ne', Real.rpow_one]
      have hsolve := dimless_leibniz_identity N hU_nhd hU₀_nhd hF_nhd hF₀_nhd hFU_id hF₀U₀_id
      have hpert : ∀ j ≤ N,
          |iteratedDeriv j (deriv F ∘ U) z - iteratedDeriv j (deriv F₀ ∘ U₀) z| ≤
            C * (D_F + M_N) * ε := fun j hj ↦ by
        have h1 := hC j hj t_lo t_hi (deriv F) (deriv F₀) U U₀ z (D_F * ε) (M_N * ε)
          (mul_nonneg hDF0 hε0) (mul_nonneg hM_N0 hε0) hU_Icc hU₀_Icc hU_nhd hU₀_nhd
          (hF_nhd.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
          (hF₀_nhd.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
          (fun t ht ↦ (hF₀_Icc t ht).derivWithin (m := ⊤) (by simp))
          (fun m hm t ht ↦ hBG₀_bd m (by omega) t ht) (fun m hm ↦ hDF_bd m (by omega))
          (fun m _ hm2 ↦ hBU_U_bd m (by omega))
          (fun m _ hm2 ↦ (hBU₀_bd m (by omega)).trans (le_add_of_nonneg_right hM_N0))
          (fun m hm ↦ hM_N B h A ε g hB hh hhB hA hε0 hε1 hgN hneg z hz m (by omega))
        linarith
      have h0_term :
          |-(deriv F (U z) - deriv F₀ (U₀ z)) * iteratedDeriv (N + 1) U₀ z| ≤
            C * (D_F + M_N) * B_U₀ * ε := by
        rw [abs_mul, abs_neg]
        have h0p : |deriv F (U z) - deriv F₀ (U₀ z)| ≤ C * (D_F + M_N) * ε := by
          simpa using hpert 0 (Nat.zero_le N)
        calc |deriv F (U z) - deriv F₀ (U₀ z)| * |iteratedDeriv (N + 1) U₀ z|
            ≤ C * (D_F + M_N) * ε * B_U₀ :=
              mul_le_mul h0p (hBU₀_bd (N + 1) le_rfl) (abs_nonneg _)
                (mul_nonneg (mul_nonneg hC0 (add_nonneg hDF0 hM_N0)) hε0)
          _ = C * (D_F + M_N) * B_U₀ * ε := by ring
      have hsum_term :
          |∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) *
              (iteratedDeriv (j + 1) (deriv F ∘ U) z * iteratedDeriv (N - j) U z -
                iteratedDeriv (j + 1) (deriv F₀ ∘ U₀) z * iteratedDeriv (N - j) U₀ z)| ≤
            (∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) * (C * (D_F + M_N) * B_U + K * M_N)) *
              ε := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjN : j + 1 ≤ N := by have := Finset.mem_range.mp hj; omega
        have hNj : N - j ≤ N := by omega
        set A₁ := iteratedDeriv (j + 1) (deriv F ∘ U) z
        set A₀ := iteratedDeriv (j + 1) (deriv F₀ ∘ U₀) z
        set B₁ := iteratedDeriv (N - j) U z
        set B₀ := iteratedDeriv (N - j) U₀ z
        have hA0_b : |A₀| ≤ K :=
          hK (j + 1) hjN (deriv F₀) U₀ z hU₀_nhd
            (hF₀_nhd.mono fun t ht ↦ ht.derivWithin (m := ⊤) (by simp))
            (fun m hm ↦ hBG₀_bd m (by omega) (U₀ z) hU₀_Icc)
            (fun m _ hm2 ↦ (hBU₀_bd m (by omega)).trans (le_add_of_nonneg_right hM_N0))
        have hB_d : |B₁ - B₀| ≤ M_N * ε :=
          hM_N B h A ε g hB hh hhB hA hε0 hε1 hgN hneg z hz (N - j) hNj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          show A₁ * B₁ - A₀ * B₀ = (A₁ - A₀) * B₁ + A₀ * (B₁ - B₀) by ring]
        have hin : |(A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)| ≤ (C * (D_F + M_N) * B_U + K * M_N) * ε := by
          calc |(A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)|
              ≤ |A₁ - A₀| * |B₁| + |A₀| * |B₁ - B₀| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ C * (D_F + M_N) * ε * B_U + K * (M_N * ε) :=
                add_le_add (mul_le_mul (hpert (j + 1) hjN) (hBU_U_bd (N - j) hNj) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hC0 (add_nonneg hDF0 hM_N0)) hε0))
                  (mul_le_mul hA0_b hB_d (abs_nonneg _) hK0)
            _ = (C * (D_F + M_N) * B_U + K * M_N) * ε := by ring
        calc (N.choose (j + 1) : ℝ) * |(A₁ - A₀) * B₁ + A₀ * (B₁ - B₀)|
            ≤ (N.choose (j + 1) : ℝ) * ((C * (D_F + M_N) * B_U + K * M_N) * ε) :=
              mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg _)
          _ = (N.choose (j + 1) : ℝ) * (C * (D_F + M_N) * B_U + K * M_N) * ε := by ring
      have hrhs_le :
          |deriv F (U z)| * |iteratedDeriv (N + 1) U z - iteratedDeriv (N + 1) U₀ z| ≤ R * ε := by
        rw [← abs_mul, hsolve]
        exact (abs_sub _ _).trans (by dsimp [R]; linarith)
      have hdiv : |iteratedDeriv (N + 1) U z - iteratedDeriv (N + 1) U₀ z| ≤ (R / c_F) * ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_F]
        calc |iteratedDeriv (N + 1) U z - iteratedDeriv (N + 1) U₀ z| * c_F
            ≤ |iteratedDeriv (N + 1) U z - iteratedDeriv (N + 1) U₀ z| * |deriv F (U z)| :=
              mul_le_mul_of_nonneg_left
                (dimless_deriv_F_lower (le_max_left 2 _) hB hh hhB hA hε1 hg hneg hU_Ioo)
                (abs_nonneg _)
          _ = |deriv F (U z)| * |iteratedDeriv (N + 1) U z - iteratedDeriv (N + 1) U₀ z| :=
              mul_comm _ _
          _ ≤ R * ε := hrhs_le
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε0)

/-- **Graham--Kolesnik Legendre-dual monomial phase theorem** (Graham--Kolesnik, 1991, Lemma 3.5):
for every target derivative order $P_1 \in \mathbb{N}$, monomial exponent $s > 0$, and target
tolerance $\varepsilon_1 > 0$, there exists $\varepsilon_0 \in (0, 1 / 2)$ such that whenever a
phase $g : \mathbb{R} \to \mathbb{R}$ satisfies `HasMonomialSmoothScaleOrder (max 2 (P₁ + 1))` on
$[B, B + h]$ ($0 < B$, $0 < h \le B$, $A > 0$, $0 \le \varepsilon \le \varepsilon_0$) with
$g'(B) < 0$, its Legendre-dual phase $\psi = \mathrm{legendreDualPhase}\;g\;B\;h$ satisfies
`HasMonomialSmoothScaleOrder P₁` on every compact subinterval
$[B', B' + h'] \subset (-g'(B + h), -g'(B))$ ($B' > 0$, $h' \ge 0$) with dual exponent $1 / s$,
dual derivative scale $B (A / B')^{1 / s}$, and tolerance $\varepsilon_1$. -/
theorem hasMonomialSmoothScaleOrder_legendreDualPhase (P₁ : ℕ) {s ε₁ : ℝ}
    (hs : 0 < s) (hε₁ : 0 < ε₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ (B h A ε : ℝ) (g : ℝ → ℝ),
        0 < B → 0 < h → h ≤ B → 0 < A → 0 ≤ ε → ε ≤ ε₀ →
        HasMonomialSmoothScaleOrder (max 2 (P₁ + 1)) g B h s A ε →
        deriv g B < 0 →
        ∀ (B' h' : ℝ), 0 < B' → 0 ≤ h' →
          Set.Icc B' (B' + h') ⊆ Set.Ioo (-deriv g (B + h)) (-deriv g B) →
          HasMonomialSmoothScaleOrder P₁ (legendreDualPhase g B h) B' h'
            (1 / s) (B * (A / B') ^ (1 / s)) ε₁ := by
  have h1s : 0 < 1 / s := one_div_pos.mpr hs
  obtain ⟨M, hM0, hM⟩ := exists_dimless_inv_deriv_bound s hs P₁
  set c_min : ℝ := (Finset.range (P₁ + 1)).inf' Finset.nonempty_range_add_one
    (fun p ↦ (∏ i ∈ Finset.range p, (1 / s + (i : ℝ))) * (2 : ℝ) ^ (-(1 / s + (p : ℝ))))
  have hc_min_pos : 0 < c_min := by
    rw [Finset.lt_inf'_iff]
    exact fun p _ ↦
      mul_pos (Finset.prod_pos fun i _ ↦ by positivity) (Real.rpow_pos_of_pos two_pos _)
  set ε₀ : ℝ := min (1 / 4) (ε₁ * c_min / (M + 1))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_half : ε₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε₀, hε₀_pos, hε₀_half,
    fun B h A ε g hB hh hhB hA hε0 hεle hg hneg B' h' hB' _ hsub ↦ ?_⟩
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt hεle hε₀_half
  have hcd_dual : ContDiffOn ℝ ⊤ (legendreDualPhase g B h) (Set.Icc B' (B' + h')) :=
    (contDiffOn_legendreDualPhase (le_max_left 2 _) hB hh hA (by linarith) hg hneg).mono hsub
  refine hasMonomialSmoothScaleOrder_iff.mpr
    ⟨h1s, hcd_dual, 1, Or.inl rfl, fun p hp y hy ↦ ?_⟩
  have hy_Ioo : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B) := hsub hy
  have hz_Ioo : y / A ∈ Set.Ioo ((-deriv g (B + h)) / A) ((-deriv g B) / A) :=
    ⟨div_lt_div_of_pos_right hy_Ioo.1 hA, div_lt_div_of_pos_right hy_Ioo.2 hA⟩
  obtain ⟨hz_Icc, _, _, _⟩ :=
    dimless_z_and_U_bounds (le_max_left 2 _) hB hh hhB hA hε_half hg hneg hz_Ioo
  have hz_pos : 0 < y / A := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hz_Icc.1
  have hy_pos : 0 < y := lt_of_lt_of_le hB' hy.1
  rw [iteratedDeriv_succ_legendreDualPhase p (le_max_left 2 _) hB hh hA (by linarith) hg hneg
    hy_Ioo]
  have hcd_inv := contDiffOn_legendreInv (le_max_left 2 _) hB hh hA (by linarith) hg hneg
  have hnhd_inv : ∀ᶠ u in 𝓝 (A * (y / A)), ContDiffAt ℝ ⊤ (legendreInv g B h) u := by
    rw [mul_div_cancel₀ _ hA.ne']
    filter_upwards [isOpen_Ioo.mem_nhds hy_Ioo] with u hu
    exact hcd_inv.contDiffAt (isOpen_Ioo.mem_nhds hu)
  have hinv_eq :
      iteratedDeriv p (legendreInv g B h) y =
        B * (A ^ p)⁻¹ * iteratedDeriv p (fun w ↦ legendreInv g B h (A * w) / B) (y / A) := by
    have hfun : (fun w ↦ legendreInv g B h (A * w) / B) =
        fun w ↦ B⁻¹ * legendreInv g B h (A * w) := by ext w; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul_of_nhds p hnhd_inv,
      mul_div_cancel₀ _ hA.ne']
    field_simp [hB.ne', hA.ne']
  set Q : ℝ := ∏ i ∈ Finset.range p, (1 / s + (i : ℝ))
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ by positivity
  have hA'_B' : B * (A / B') ^ (1 / s) * B' ^ (1 / s) = B * A ^ (1 / s) := by
    rw [mul_assoc, ← Real.mul_rpow (div_nonneg hA.le hB'.le) hB'.le, div_mul_cancel₀ _ hB'.ne']
  have hpow_yA : (y / A) ^ (-(1 / s + (p : ℝ))) =
      y ^ (-(1 / s + (p : ℝ))) * (A ^ (1 / s) * A ^ p) := by
    rw [Real.div_rpow hy_pos.le hA.le, Real.rpow_neg hA.le, div_inv_eq_mul, Real.rpow_add hA,
      Real.rpow_natCast]
  have hscale_U₀ :
      B * (A ^ p)⁻¹ * iteratedDeriv p (fun w : ℝ ↦ w ^ (-(1 / s))) (y / A) =
        1 * (-1 : ℝ) ^ p * Q * (B * (A / B') ^ (1 / s) * B' ^ (1 / s)) *
          y ^ (-(1 / s + (p : ℝ))) := by
    rw [hA'_B', iteratedDeriv_neg_rpow (1 / s) p hz_pos, hpow_yA]
    change B * (A ^ p)⁻¹ *
        ((-1 : ℝ) ^ p * Q * (y ^ (-(1 / s + (p : ℝ))) * (A ^ (1 / s) * A ^ p))) = _
    field_simp [hA.ne']
  have hdiff := hM B h A ε g hB hh hhB hA hε0 hε_half hg hneg (y / A) hz_Ioo p (by omega)
  have hU₀_lb : c_min ≤ Q * (y / A) ^ (-(1 / s + (p : ℝ))) := by
    have h1 : c_min ≤ Q * (2 : ℝ) ^ (-(1 / s + (p : ℝ))) :=
      Finset.inf'_le (f := fun k ↦
        (∏ i ∈ Finset.range k, (1 / s + (i : ℝ))) * (2 : ℝ) ^ (-(1 / s + (k : ℝ))))
        (Finset.mem_range.mpr (by omega))
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hz_pos hz_Icc.2 (by linarith [Nat.cast_nonneg (α := ℝ) p]))
      hQ_pos.le)
  have hMe_le : M * ε ≤ ε₁ * (Q * (y / A) ^ (-(1 / s + (p : ℝ)))) := by
    have h1 : M * ε ≤ (M + 1) * ε₀ := by nlinarith
    have h2 : (M + 1) * ε₀ ≤ ε₁ * c_min := by
      calc (M + 1) * ε₀
          ≤ (M + 1) * (ε₁ * c_min / (M + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = ε₁ * c_min := mul_div_cancel₀ _ (by linarith)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hU₀_lb hε₁.le)
  rw [hinv_eq, ← hscale_U₀, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < B * (A ^ p)⁻¹)]
  calc B * (A ^ p)⁻¹ *
          |iteratedDeriv p (fun w ↦ legendreInv g B h (A * w) / B) (y / A) -
            iteratedDeriv p (fun w : ℝ ↦ w ^ (-(1 / s))) (y / A)|
      ≤ B * (A ^ p)⁻¹ * (M * ε) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ B * (A ^ p)⁻¹ * (ε₁ * (Q * (y / A) ^ (-(1 / s + (p : ℝ))))) :=
        mul_le_mul_of_nonneg_left hMe_le (by positivity)
    _ = ε₁ * Q * (B * (A / B') ^ (1 / s) * B' ^ (1 / s)) * y ^ (-(1 / s + (p : ℝ))) := by
        rw [hA'_B', hpow_yA]; field_simp [hA.ne']

end MainTheorem

/-! ### Non-vacuous benchmark: exact reciprocal phase $g(x) = x^{-1}$ ($s = 2$) -/

section Benchmark

private lemma hasMonomialSmoothScaleOrder_inv {P : ℕ} {B : ℝ} (hB : 0 < B) :
    HasMonomialSmoothScaleOrder P (fun x : ℝ ↦ x⁻¹) B B 2 ((B ^ 2)⁻¹) 0 := by
  have h1 := hasMonomialSmoothScaleOrder_const_mul_rpow (P := P) (c := 1) (θ := -1)
    (B := B) (h := B) (ε := 0) (by norm_num) (by norm_num) (by norm_num) hB le_rfl
  have hA : |(1 : ℝ)| * |(-1 : ℝ)| * B ^ (-1 - 1 : ℝ) = (B ^ 2)⁻¹ := by
    rw [abs_one, abs_neg, abs_one, one_mul, one_mul,
      show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hB.le, Real.rpow_natCast]
  rw [hA, show (1 - (-1 : ℝ)) = 2 by norm_num] at h1
  rcases hasMonomialSmoothScaleOrder_iff.mp h1 with ⟨hs', hcd, σ, hσ, hbd⟩
  refine hasMonomialSmoothScaleOrder_iff.mpr
    ⟨hs', hcd.congr fun x _ ↦ by simp [Real.rpow_neg_one], σ, hσ, fun p hp x hx ↦ ?_⟩
  have hev : (fun t : ℝ ↦ 1 * t ^ (-1 : ℝ)) =ᶠ[𝓝 x] (fun t : ℝ ↦ t⁻¹) :=
    Eventually.of_forall fun t ↦ by simp [Real.rpow_neg_one]
  rw [← hev.iteratedDeriv_eq (p + 1)]
  exact hbd p hp x hx

/-- Benchmark evaluation of `CircleMethod.legendreInv` for the exact reciprocal phase
$g(x) = x^{-1}$ ($s = 2$) on $[B, 2B]$: for every $y \in ((4 B^2)^{-1}, (B^2)^{-1})$,
$$\mathrm{legendreInv}\;(x \mapsto x^{-1})\;B\;B\;y = y^{-1/2}.$$ -/
theorem legendreInv_inv {B y : ℝ} (hB : 0 < B)
    (hy : y ∈ Set.Ioo ((4 * B ^ 2)⁻¹) ((B ^ 2)⁻¹)) :
    legendreInv (fun x : ℝ ↦ x⁻¹) B B y = y ^ (-(1 / 2 : ℝ)) := by
  have hg := hasMonomialSmoothScaleOrder_inv (P := 2) hB
  have hA : 0 < (B ^ 2)⁻¹ := by positivity
  have hneg : deriv (fun x : ℝ ↦ x⁻¹) B < 0 := by
    rw [(hasDerivAt_inv hB.ne').deriv]; exact neg_lt_zero.mpr (by positivity)
  have hy_pos : 0 < y := lt_trans (by positivity) hy.1
  set x : ℝ := y ^ (-(1 / 2 : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hy_pos _
  have hx_sq : x ^ 2 = y⁻¹ := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hy_pos.le]
    norm_num; exact Real.rpow_neg_one y
  have hx_lo : B < x := by
    have hmul := mul_lt_mul_of_pos_left hy.2 (by positivity : 0 < B ^ 2)
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    have hsq : B ^ 2 < x ^ 2 := by
      rw [hx_sq, ← one_div, lt_div_iff₀ hy_pos]; exact hmul
    nlinarith
  have hx_hi : x < B + B := by
    have hmul := mul_lt_mul_of_pos_left hy.1 (by positivity : 0 < 4 * B ^ 2)
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    have hsq : x ^ 2 < (2 * B) ^ 2 := by
      rw [hx_sq, ← one_div, div_lt_iff₀ hy_pos]; linarith
    nlinarith
  refine legendreInv_unique (P := 2) le_rfl hB hB hA (by norm_num) hg hneg ⟨hx_lo, hx_hi⟩ ?_
  rw [(hasDerivAt_inv hx_pos.ne').deriv, hx_sq, inv_inv]

/-- Benchmark evaluation of `CircleMethod.legendreDualPhase` for the exact reciprocal phase
$g(x) = x^{-1}$ ($s = 2$) on $[B, 2B]$: for every $y \in ((4 B^2)^{-1}, (B^2)^{-1})$,
$$\mathrm{legendreDualPhase}\;(x \mapsto x^{-1})\;B\;B\;y = 2 y^{1/2}.$$ -/
theorem legendreDualPhase_inv {B y : ℝ} (hB : 0 < B)
    (hy : y ∈ Set.Ioo ((4 * B ^ 2)⁻¹) ((B ^ 2)⁻¹)) :
    legendreDualPhase (fun x : ℝ ↦ x⁻¹) B B y = 2 * y ^ (1 / 2 : ℝ) := by
  have hy_pos : 0 < y := lt_trans (by positivity) hy.1
  rw [legendreDualPhase_apply, legendreInv_inv hB hy, ← Real.rpow_neg_one,
    ← Real.rpow_mul hy_pos.le, show -(1 / 2 : ℝ) * (-1 : ℝ) = (1 / 2 : ℝ) by norm_num]
  have hy_mul : y * y ^ (-(1 / 2 : ℝ)) = y ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy_pos]; norm_num
  rw [hy_mul]; ring

end Benchmark

end CircleMethod
