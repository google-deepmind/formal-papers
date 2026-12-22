module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Cardinality

/-!
# Desingularized $S^2 \times S^1$ Trigonometric Beta Kernel and Analytic Properties

This module develops the desingularized $S^2 \times S^1$ trigonometric beta kernel and closed-form
right-hand side, proved entirely under standard Lean axioms. Factoring out the finite half-integer
reflection identity removes finite $q$-Pochhammer zeros from the denominator so that every
infinite $q$-Pochhammer denominator has argument norm strictly less than $1$ on the balanced
parameter domain.

## Main declarations

* Square-root helpers: `QCalculus.cpow_half_sq`, `QCalculus.cpow_half_sq_nat`,
  `QCalculus.cpow_half_two_mul`, `QCalculus.cpow_half_ne_zero`, `QCalculus.norm_cpow_half`,
  `QCalculus.norm_cpow_half_lt_one`.
* Desingularized definitions & API: `QCalculus.trigBetaFactor`, `QCalculus.trigBetaKernel`,
  `QCalculus.trigBetaKernelTerm`, `QCalculus.trigBetaLHS`, `QCalculus.trigBetaDesingRHS`,
  with `_apply` and `_def` lemmas.
* Reflection & desingularization: `QCalculus.qPochhammer_half_reflect`,
  `QCalculus.trigBetaFactor_eq_raw`, `QCalculus.trigBetaFactor_eq_raw_of_ne_zero`,
  `QCalculus.trigBetaKernel_eq_raw`, `QCalculus.circleIntegral_raw_eq_trigBetaKernel`,
  `QCalculus.trigBetaDesingRHS_eq_raw`.
* Symmetry, decay, summability, continuity, holomorphy & generic lift:
  `QCalculus.trigBetaKernel_neg_y_inv`, `QCalculus.trigBetaKernelTerm_neg_y`,
  `QCalculus.continuousOn_trigBetaKernel_sphere`, `QCalculus.exists_norm_trigBetaKernelTerm_le`,
  `QCalculus.summable_trigBetaKernelTerm`, `QCalculus.continuousOn_trigBetaLHS`,
  `QCalculus.continuousOn_trigBetaDesingRHS`, `QCalculus.differentiableOn_trigBetaLHS_update`,
  `QCalculus.differentiableOn_trigBetaDesingRHS_update`,
  `QCalculus.trigBetaLHS_eq_desingRHS_of_generic`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace QCalculus

/-! ### Square-Root Helpers -/

section SqrtHelpers

/-- Squaring the principal square root $q^{1/2}$ as an integer power recovers $q$. -/
theorem cpow_half_sq (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ (2 : ℤ) = q := by
  rw [← Complex.cpow_mul_int]; norm_num

/-- Squaring the principal square root $q^{1/2}$ as a natural power recovers $q$. -/
theorem cpow_half_sq_nat (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = q := by
  rw [← zpow_natCast]; exact cpow_half_sq q

/-- Even integer powers of $q^{1/2}$ satisfy $(q^{1/2})^{2n} = q^n$. -/
theorem cpow_half_two_mul (q : ℂ) (n : ℤ) : (q ^ (1 / 2 : ℂ)) ^ (2 * n) = q ^ n := by
  rw [← Complex.cpow_mul_int, show (1 / 2 : ℂ) * ((2 * n : ℤ) : ℂ) = (n : ℂ) by
    push_cast; ring, Complex.cpow_intCast]

/-- The principal square root $q^{1/2}$ is nonzero whenever $q \ne 0$. -/
theorem cpow_half_ne_zero {q : ℂ} (hq : q ≠ 0) : q ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦
  hq (by rw [← cpow_half_sq_nat q, h]; norm_num)

/-- The modulus of the principal square root satisfies
$\lVert q^{1/2} \rVert = \sqrt{\lVert q \rVert}$. -/
theorem norm_cpow_half (q : ℂ) : ‖q ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖q‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (q ^ (1 / 2 : ℂ))), ← norm_pow, cpow_half_sq_nat]

/-- If $\lVert q \rVert < 1$, then $\lVert q^{1/2} \rVert < 1$. -/
theorem norm_cpow_half_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  rw [norm_cpow_half]; exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)

end SqrtHelpers

/-! ### Desingularized Kernel and Right-Hand Side Definitions -/

section Definitions

/-- Desingularized $q$-Pochhammer ratio factor
$(-q^{1/2}/w)^{(-m)_+} (q (q^{1/2})^{|m|}/w; q)_\infty / ((q^{1/2})^{|m|} w; q)_\infty$. -/
noncomputable def trigBetaFactor (q : ℂ) (m : ℤ) (w : ℂ) : ℂ :=
  (-(q ^ (1 / 2 : ℂ)) / w) ^ (-m).toNat *
    (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w) q /
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m.natAbs * w) q)

/-- Pointwise evaluation formula for `QCalculus.trigBetaFactor`. -/
@[simp, grind =]
theorem trigBetaFactor_apply (q : ℂ) (m : ℤ) (w : ℂ) :
    trigBetaFactor q m w =
      (-(q ^ (1 / 2 : ℂ)) / w) ^ (-m).toNat *
        (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w) q /
          TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m.natAbs * w) q) := by
  rw [trigBetaFactor]

/-- Unapplied defining equality for `QCalculus.trigBetaFactor`. -/
theorem trigBetaFactor_def (q : ℂ) (m : ℤ) :
    trigBetaFactor q m = fun w ↦
      (-(q ^ (1 / 2 : ℂ)) / w) ^ (-m).toNat *
        (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ m.natAbs / w) q /
          TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m.natAbs * w) q) :=
  funext fun w ↦ trigBetaFactor_apply q m w

/-- Desingularized $y$-th contour kernel of the $S^2 \times S^1$ trigonometric beta integral. -/
noncomputable def trigBetaKernel (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) (z : ℂ) : ℂ :=
  ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
    ∏ j : Fin 4,
      (trigBetaFactor q (u j + y) (a j * z) * trigBetaFactor q (u j - y) (a j / z))

/-- Pointwise evaluation formula for `QCalculus.trigBetaKernel`. -/
@[simp, grind =]
theorem trigBetaKernel_apply (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℂ) :
    trigBetaKernel q a u y z =
      ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
        ∏ j : Fin 4,
          (trigBetaFactor q (u j + y) (a j * z) * trigBetaFactor q (u j - y) (a j / z)) := by
  rw [trigBetaKernel]

/-- Unapplied defining equality for `QCalculus.trigBetaKernel`. -/
theorem trigBetaKernel_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) :
    trigBetaKernel q a u y = fun z ↦
      ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
        ∏ j : Fin 4,
          (trigBetaFactor q (u j + y) (a j * z) * trigBetaFactor q (u j - y) (a j / z)) :=
  funext fun z ↦ trigBetaKernel_apply q a u y z

/-- The $y$-th unit-circle contour integral summand built from `QCalculus.trigBetaKernel`. -/
noncomputable def trigBetaKernelTerm (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) : ℂ :=
  (4 * Real.pi * Complex.I)⁻¹ *
    circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u y z) 0 1

/-- Defining equality for `QCalculus.trigBetaKernelTerm`. -/
theorem trigBetaKernelTerm_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) :
    trigBetaKernelTerm q a u y =
      (4 * Real.pi * Complex.I)⁻¹ *
        circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u y z) 0 1 := by
  rw [trigBetaKernelTerm]

/-- Bilateral sum of desingularized contour integral terms `QCalculus.trigBetaKernelTerm`. -/
noncomputable def trigBetaLHS (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) : ℂ :=
  ∑' y : ℤ, trigBetaKernelTerm q a u y

/-- Defining equality for `QCalculus.trigBetaLHS`. -/
theorem trigBetaLHS_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    trigBetaLHS q a u = ∑' y : ℤ, trigBetaKernelTerm q a u y := by
  rw [trigBetaLHS]

/-- Desingularized closed-form product right-hand side of the $S^2 \times S^1$ trigonometric beta
integral. -/
noncomputable def trigBetaDesingRHS (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) : ℂ :=
  (-(∏ i : Fin 4, a i) / (q ^ (1 / 2 : ℂ))) ^ (-(∑ i : Fin 4, u i)).toNat *
    (TauCeti.qPochhammerInf
        ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs * ∏ i : Fin 4, a i) q /
      TauCeti.qPochhammerInf
        (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs / ∏ i : Fin 4, a i) q) *
    ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, trigBetaFactor q (u j + u k) (a j * a k)

/-- Defining equality for `QCalculus.trigBetaDesingRHS`. -/
theorem trigBetaDesingRHS_def (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    trigBetaDesingRHS q a u =
      (-(∏ i : Fin 4, a i) / (q ^ (1 / 2 : ℂ))) ^ (-(∑ i : Fin 4, u i)).toNat *
        (TauCeti.qPochhammerInf
            ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs * ∏ i : Fin 4, a i) q /
          TauCeti.qPochhammerInf
            (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs / ∏ i : Fin 4, a i) q) *
        ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, trigBetaFactor q (u j + u k) (a j * a k) := by
  rw [trigBetaDesingRHS]

end Definitions

/-! ### Finite Reflection and Desingularization Identities -/

section Reflection

private lemma sum_reflect_exp (k : ℕ) :
    ∑ j ∈ Finset.range k, ((2 : ℤ) - (k : ℤ) + 2 * (j : ℤ)) = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, ((2 : ℤ) - ((k + 1 : ℕ) : ℤ) + 2 * (j : ℤ)) =
        (∑ j ∈ Finset.range k, ((2 : ℤ) - (k : ℤ) + 2 * (j : ℤ))) - (k : ℤ) := by
      have h : ∀ j ∈ Finset.range k,
          (2 : ℤ) - ((k + 1 : ℕ) : ℤ) + 2 * (j : ℤ) =
            ((2 : ℤ) - (k : ℤ) + 2 * (j : ℤ)) - 1 := fun j _ ↦ by push_cast; ring
      rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [hsplit, ih]; push_cast; ring

private lemma prod_zpow_of_ne_zero {ι : Type*} (t : Finset ι) {x : ℂ} (hx : x ≠ 0)
    (f : ι → ℤ) : ∏ i ∈ t, x ^ f i = x ^ (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private lemma cpow_half_shift {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) :
    (q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ)) * q ^ k = (q ^ (1 / 2 : ℂ)) ^ k := by
  have hs0 : q ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hq0
  rw [show q ^ k = (q ^ (1 / 2 : ℂ)) ^ (2 * (k : ℤ)) by rw [cpow_half_two_mul, zpow_natCast],
    ← zpow_add₀ hs0, show -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) by ring, zpow_natCast]

/-- Finite reflection identity for the $q$-Pochhammer symbol at half-integer shifts:
$(q (q^{1/2})^{-k} / w; q)_k = (-q^{1/2} / w)^k ((q^{1/2})^{-k} w; q)_k$. -/
theorem qPochhammer_half_reflect {q w : ℂ} (hq0 : q ≠ 0) (hw : w ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (q * (q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ)) / w) q k =
      (-(q ^ (1 / 2 : ℂ)) / w) ^ k *
        TauCeti.qPochhammer ((q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ)) * w) q k := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hfactor : ∀ j ∈ Finset.range k,
      1 - q * s ^ (-(k : ℤ)) / w * q ^ j =
        (-(q * s ^ (-(k : ℤ)) * q ^ j / w)) * (1 - s ^ (-(k : ℤ)) * w * q ^ (k - 1 - j)) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hqpow : q * s ^ (-(k : ℤ)) * q ^ j * (s ^ (-(k : ℤ)) * q ^ (k - 1 - j)) = 1 := by
      have hqs : s ^ (-(k : ℤ)) * s ^ (-(k : ℤ)) = q ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ hs0, show -(k : ℤ) + -(k : ℤ) = 2 * (-(k : ℤ)) by ring, cpow_half_two_mul]
      calc q * s ^ (-(k : ℤ)) * q ^ j * (s ^ (-(k : ℤ)) * q ^ (k - 1 - j))
          = (s ^ (-(k : ℤ)) * s ^ (-(k : ℤ))) * (q ^ 1 * q ^ j * q ^ (k - 1 - j)) := by ring
        _ = q ^ (-(k : ℤ)) * q ^ (1 + j + (k - 1 - j)) := by rw [hqs, ← pow_add, ← pow_add]
        _ = q ^ (-(k : ℤ)) * q ^ (k : ℤ) := by
            rw [show 1 + j + (k - 1 - j) = k by omega, zpow_natCast]
        _ = 1 := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
    field_simp [hw]; linear_combination -w * hqpow
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  congr 1
  · have hterm : ∀ j ∈ Finset.range k, -(q * s ^ (-(k : ℤ)) * q ^ j / w) =
        (-(1 : ℂ) / w) * s ^ ((2 : ℤ) - (k : ℤ) + 2 * (j : ℤ)) := fun j _ ↦ by
      rw [show q ^ j = s ^ (2 * (j : ℤ)) by rw [cpow_half_two_mul, zpow_natCast],
        ← cpow_half_sq q, ← zpow_add₀ hs0, ← zpow_add₀ hs0,
        show (2 : ℤ) + -(k : ℤ) + 2 * (j : ℤ) = 2 - (k : ℤ) + 2 * (j : ℤ) by ring]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, prod_zpow_of_ne_zero _ hs0, sum_reflect_exp, zpow_natCast, ← mul_pow]
    congr 1; ring
  · simpa [sub_sub] using (Finset.prod_range_reflect (fun i ↦ 1 - s ^ (-(k : ℤ)) * w * q ^ i) k)

/-- Desingularization identity for a single factor whenever the finite $q$-Pochhammer
denominator $((q^{1/2})^m w; q)_{(-m)_+}$ is nonzero. -/
theorem trigBetaFactor_eq_raw {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) (m : ℤ)
    (hfin : TauCeti.qPochhammer ((q ^ (1 / 2 : ℂ)) ^ m * w) q (-m).toNat ≠ 0) :
    TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ m / w) q /
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m * w) q =
    trigBetaFactor q m w := by
  rw [trigBetaFactor_apply]
  rcases le_or_gt 0 m with hm | hm
  · rw [Int.toNat_eq_zero.mpr (by omega), pow_zero, one_mul, ← zpow_natCast,
      Int.natAbs_of_nonneg hm]
  · set k : ℕ := (-m).toNat
    have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hm_eq : m = -(k : ℤ) := by omega
    have hfin' : TauCeti.qPochhammer ((q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ)) * w) q k ≠ 0 := by
      rwa [← hm_eq]
    rw [show m.natAbs = k by omega, hm_eq,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q * (q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ)) / w) k,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 ((q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ)) * w) k,
      div_mul_eq_mul_div, mul_assoc q, mul_right_comm ((q ^ (1 / 2 : ℂ)) ^ (-(k : ℤ))),
      cpow_half_shift hq0 k, qPochhammer_half_reflect hq0 hw k, mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ hfin']

/-- Corollary of `QCalculus.trigBetaFactor_eq_raw` when the infinite $q$-Pochhammer denominator
$((q^{1/2})^m w; q)_\infty$ is nonzero. -/
theorem trigBetaFactor_eq_raw_of_ne_zero {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (m : ℤ) (hinf : TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m * w) q ≠ 0) :
    TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ m / w) q /
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ m * w) q =
    trigBetaFactor q m w := by
  refine trigBetaFactor_eq_raw hq0 hq1 hw m ?_
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 _ (-m).toNat] at hinf
  exact left_ne_zero_of_mul hinf

/-- Pointwise equality between the raw trigonometric beta integrand and `QCalculus.trigBetaKernel`
whenever all eight finite $q$-Pochhammer denominators are nonzero. -/
theorem trigBetaKernel_eq_raw {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ} {z : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0) (hz : z ≠ 0)
    (hfin₁ : ∀ j : Fin 4,
      TauCeti.qPochhammer ((q ^ (1 / 2 : ℂ)) ^ (u j + y) * (a j * z)) q (-(u j + y)).toNat ≠ 0)
    (hfin₂ : ∀ j : Fin 4,
      TauCeti.qPochhammer ((q ^ (1 / 2 : ℂ)) ^ (u j - y) * (a j / z)) q (-(u j - y)).toNat ≠ 0) :
    ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
      ∏ j : Fin 4,
        (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + y) / (a j * z)) q *
          TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y) * z / a j) q) /
        (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + y) * a j * z) q *
          TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j - y) * a j / z) q) =
    trigBetaKernel q a u y z := by
  rw [trigBetaKernel_apply]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_div_mul_comm]; congr 1
  · rw [mul_assoc ((q ^ (1 / 2 : ℂ)) ^ (u j + y))]
    exact trigBetaFactor_eq_raw hq0 hq1 (mul_ne_zero (ha0 j) hz) (u j + y) (hfin₁ j)
  · rw [← div_div_eq_mul_div, mul_div_assoc ((q ^ (1 / 2 : ℂ)) ^ (u j - y))]
    exact trigBetaFactor_eq_raw hq0 hq1 (div_ne_zero (ha0 j) hz) (u j - y) (hfin₂ j)

private lemma injOn_circleMap_Ioc : Set.InjOn (circleMap (0 : ℂ) 1) (Set.Ioc 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ h
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at this
    linarith
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hθ₁.1, hθ₂.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hθ₁.2, hθ₂.1, Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hreal; exact hreal

/-- The unit-circle contour integral of the raw trigonometric beta integrand equals the
unit-circle contour integral of `QCalculus.trigBetaKernel`. -/
theorem circleIntegral_raw_eq_trigBetaKernel {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0) (y : ℤ) :
    circleIntegral (fun z ↦ z⁻¹ * (((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) /
        (q ^ y * z ^ (4 * y))) *
      ∏ j : Fin 4,
        (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + y) / (a j * z)) q *
          TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y) * z / a j) q) /
        (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + y) * a j * z) q *
          TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j - y) * a j / z) q))) 0 1 =
    circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u y z) 0 1 := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  let badZ : Set ℂ :=
    (⋃ j : Fin 4, ⋃ i ∈ Finset.range (-(u j + y)).toNat, {(s ^ (u j + y) * a j * q ^ i)⁻¹}) ∪
    (⋃ j : Fin 4, ⋃ i ∈ Finset.range (-(u j - y)).toNat, {s ^ (u j - y) * a j * q ^ i})
  have hbadZ_fin : badZ.Finite :=
    (Set.finite_iUnion fun _ ↦ Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ ↦
      Set.finite_singleton _).union
    (Set.finite_iUnion fun _ ↦ Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ ↦
      Set.finite_singleton _)
  let badθ : Set ℝ := Set.Ioc 0 (2 * Real.pi) ∩ (circleMap 0 1) ⁻¹' badZ
  have hbadθ_fin : badθ.Finite := by
    rw [show badθ = ⋃ z ∈ badZ, (Set.Ioc 0 (2 * Real.pi) ∩ (circleMap 0 1) ⁻¹' {z}) by
      ext θ; simp [badθ]]
    exact hbadZ_fin.biUnion fun z _ ↦ Set.Subsingleton.finite fun θ₁ h₁ θ₂ h₂ ↦
      injOn_circleMap_Ioc h₁.1 h₂.1 (by simpa using h₁.2.trans h₂.2.symm)
  simp only [circleIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂volume, θ ∉ badθ := by
    rw [ae_iff]; simpa using hbadθ_fin.countable.measure_zero volume
  filter_upwards [hae] with θ hθ hmem
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem
  have hz_not_bad : circleMap 0 1 θ ∉ badZ := fun h ↦ hθ ⟨hmem, h⟩
  have hz0 : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
  congr 2
  refine trigBetaKernel_eq_raw hq0 hq1 ha0 hz0 ?_ ?_
  · intro j; rw [TauCeti.qPochhammer_ne_zero_iff]; intro i hi hEq
    exact hz_not_bad (Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i,
      Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,
        eq_inv_of_mul_eq_one_right (by linear_combination hEq)⟩⟩⟩))
  · intro j; rw [TauCeti.qPochhammer_ne_zero_iff]; intro i hi hEq
    exact hz_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i,
      Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, ((div_eq_one_iff_eq hz0).mp (by
        rw [show (s ^ (u j - y) * a j * q ^ i) / circleMap 0 1 θ =
          s ^ (u j - y) * (a j / circleMap 0 1 θ) * q ^ i by ring]; exact hEq)).symm⟩⟩⟩))

/-- Equality between the raw product right-hand side and `QCalculus.trigBetaDesingRHS` under
denominator non-vanishing. -/
theorem trigBetaDesingRHS_eq_raw {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q ≠ 0) :
    (TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) * ∏ i : Fin 4, a i) q /
      TauCeti.qPochhammerInf
        (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q) *
      ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j,
        (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + u k) / (a j * a k)) q /
          TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + u k) * (a j * a k)) q) =
    trigBetaDesingRHS q a u := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  set S : ℤ := ∑ i : Fin 4, u i
  set A : ℂ := ∏ i : Fin 4, a i
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i
  rw [trigBetaDesingRHS_def]; congr 1
  · rcases le_or_gt 0 S with hS | hS
    · rw [Int.toNat_eq_zero.mpr (by omega), pow_zero, one_mul, ← zpow_natCast,
        Int.natAbs_of_nonneg hS]
    · set k : ℕ := (-S).toNat
      have hk : (k : ℤ) = -S := Int.toNat_of_nonneg (by omega)
      have hS_eq : S = -(k : ℤ) := by omega
      have hfin_den : TauCeti.qPochhammer (q * s ^ (-(k : ℤ)) / A) q k ≠ 0 := by
        have hden' : TauCeti.qPochhammerInf (q * s ^ (-(k : ℤ)) / A) q ≠ 0 := by rwa [← hS_eq]
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 _ k] at hden'
        exact left_ne_zero_of_mul hden'
      have hfin_num : TauCeti.qPochhammer (s ^ (-(k : ℤ)) * A) q k ≠ 0 := by
        rw [qPochhammer_half_reflect hq0 hA0 k] at hfin_den; exact right_ne_zero_of_mul hfin_den
      rw [show S.natAbs = k by omega, hS_eq,
        TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (s ^ (-(k : ℤ)) * A) k,
        TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q * s ^ (-(k : ℤ)) / A) k,
        mul_right_comm (s ^ (-(k : ℤ))), div_mul_eq_mul_div, mul_assoc q,
        cpow_half_shift hq0 k, qPochhammer_half_reflect hq0 hA0 k, mul_div_mul_comm]
      have hcancel : TauCeti.qPochhammer (s ^ (-(k : ℤ)) * A) q k /
            ((-s / A) ^ k * TauCeti.qPochhammer (s ^ (-(k : ℤ)) * A) q k) = (-A / s) ^ k := by
        rw [mul_comm ((-s / A) ^ k), div_mul_eq_div_div, div_self hfin_num, one_div, ← inv_pow]
        congr 1; field_simp [hs0, hA0]
      rw [hcancel]
  · exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦
      trigBetaFactor_eq_raw_of_ne_zero hq0 hq1 (mul_ne_zero (ha0 j) (ha0 k)) (u j + u k)
        (hden_pair j k (Finset.mem_Ioi.mp hk))

end Reflection

/-! ### Symmetry and Continuity on the Unit Circle -/

section SymmetryAndContinuity

/-- Reflection symmetry of the desingularized kernel under $(y, z) \mapsto (-y, z^{-1})$. -/
theorem trigBetaKernel_neg_y_inv {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (y : ℤ) {z : ℂ} (hz : z ≠ 0) :
    trigBetaKernel q a u (-y) z⁻¹ = trigBetaKernel q a u y z := by
  rw [trigBetaKernel_apply, trigBetaKernel_apply]; congr 1
  · have hq : q ^ y ≠ 0 := zpow_ne_zero _ hq0
    have hz2n : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hz4 : z ^ (4 * y) ≠ 0 := zpow_ne_zero _ hz
    rw [show (z⁻¹) ^ (-2 : ℤ) = z ^ 2 by
          rw [inv_zpow', neg_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast],
      inv_pow z 2, show z ^ (-2 : ℤ) = (z ^ 2)⁻¹ by
          rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast],
      show (z⁻¹) ^ (4 * (-y)) = z ^ (4 * y) by rw [inv_zpow', show -(4 * -y) = 4 * y by ring],
      zpow_neg]
    field_simp [hq, hz2n, hz4]; ring
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← sub_eq_add_neg, sub_neg_eq_add, div_inv_eq_mul, ← div_eq_mul_inv, mul_comm]

/-- Evenness of the desingularized contour summand in the discrete magnetic flux
$y \in \mathbb{Z}$. -/
theorem trigBetaKernelTerm_neg_y {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (y : ℤ) :
    trigBetaKernelTerm q a u (-y) = trigBetaKernelTerm q a u y := by
  rw [trigBetaKernelTerm_def, trigBetaKernelTerm_def]; congr 1
  have hrew : ∀ m : ℤ, circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u m z) 0 1 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * trigBetaKernel q a u m (circleMap 0 1 θ) := fun m ↦ by
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, smul_eq_mul]
    have hz0 : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    field_simp [hz0]
  rw [hrew (-y), hrew y]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Complex.I * trigBetaKernel q a u (-y) (circleMap 0 1 θ)) (2 * Real.pi)
    (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm_inv : circleMap 0 1 (2 * Real.pi - θ) = (circleMap 0 1 θ)⁻¹ := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]
  rw [hcm_inv, trigBetaKernel_neg_y_inv hq0 y (circleMap_ne_center one_ne_zero)]

private lemma continuousOn_trigBetaFactor {q : ℂ} (hq1 : ‖q‖ < 1) (m : ℤ) :
    ContinuousOn (fun w : ℂ ↦ trigBetaFactor q m w) {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
  let D : Set ℂ := {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1}
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  rw [trigBetaFactor_def]
  refine ((continuousOn_const.div continuousOn_id fun w (hw : w ∈ D) ↦ hw.1).pow _).mul ?_
  refine ContinuousOn.div
    ((TauCeti.continuous_qPochhammerInf_left hq1).comp_continuousOn
      (continuousOn_const.div continuousOn_id fun w (hw : w ∈ D) ↦ hw.1))
    ((TauCeti.continuous_qPochhammerInf_left hq1).comp_continuousOn
      (continuousOn_const.mul continuousOn_id))
    fun w (hw : w ∈ D) ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg w)
        (pow_le_one₀ (norm_nonneg _) hs1.le)).trans_lt hw.2)

private lemma continuousOn_trigBetaKernel_prod {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ) (y : ℤ) :
    ContinuousOn (fun p : (Fin 4 → ℂ) × ℂ ↦ p.2⁻¹ * trigBetaKernel q p.1 u y p.2)
      {p : (Fin 4 → ℂ) × ℂ |
        (∀ j : Fin 4, ‖p.1 j‖ < 1) ∧ (∀ j : Fin 4, p.1 j ≠ 0) ∧
        p.2 ∈ Metric.sphere (0 : ℂ) 1} := by
  let S : Set ((Fin 4 → ℂ) × ℂ) :=
    {p | (∀ j : Fin 4, ‖p.1 j‖ < 1) ∧ (∀ j : Fin 4, p.1 j ≠ 0) ∧
      p.2 ∈ Metric.sphere (0 : ℂ) 1}
  have hz1 : ∀ p ∈ S, ‖p.2‖ = 1 := fun p hp ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hp.2.2
  have hz0 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mp (by rw [hz1 p hp]; norm_num)
  rw [show (fun p : (Fin 4 → ℂ) × ℂ ↦ p.2⁻¹ * trigBetaKernel q p.1 u y p.2) = fun p ↦
      p.2⁻¹ * (((1 - q ^ y * p.2 ^ 2) * (1 - q ^ y * p.2 ^ (-2 : ℤ)) / (q ^ y * p.2 ^ (4 * y))) *
        ∏ j : Fin 4, (trigBetaFactor q (u j + y) (p.1 j * p.2) *
          trigBetaFactor q (u j - y) (p.1 j / p.2))) from
    funext fun p ↦ by rw [trigBetaKernel_apply]]
  refine (continuous_snd.continuousOn.inv₀ hz0).mul (ContinuousOn.mul ?_ ?_)
  · refine ((continuousOn_const.sub
        (continuousOn_const.mul (continuous_snd.continuousOn.pow 2))).mul
      (continuousOn_const.sub (continuousOn_const.mul
        (continuous_snd.continuousOn.zpow₀ (-2) fun p hp ↦ Or.inl (hz0 p hp))))).div
      (continuousOn_const.mul
        (continuous_snd.continuousOn.zpow₀ (4 * y) fun p hp ↦ Or.inl (hz0 p hp)))
      fun p hp ↦ mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ (hz0 p hp))
  · refine continuousOn_finsetProd Finset.univ fun j _ ↦ ContinuousOn.mul ?_ ?_
    · exact (continuousOn_trigBetaFactor hq1 (u j + y)).comp
        (((continuous_apply j).comp continuous_fst).continuousOn.mul continuous_snd.continuousOn)
        fun p hp ↦ ⟨mul_ne_zero (hp.2.1 j) (hz0 p hp), by
          rw [norm_mul, hz1 p hp, mul_one]; exact hp.1 j⟩
    · exact (continuousOn_trigBetaFactor hq1 (u j - y)).comp
        (((continuous_apply j).comp continuous_fst).continuousOn.div
          continuous_snd.continuousOn hz0)
        fun p hp ↦ ⟨div_ne_zero (hp.2.1 j) (hz0 p hp), by
          rw [norm_div, hz1 p hp, div_one]; exact hp.1 j⟩

/-- Continuity of $z \mapsto z^{-1} K_y(z; q, a, u)$ on the unit circle. -/
theorem continuousOn_trigBetaKernel_sphere {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (y : ℤ) :
    ContinuousOn (fun z ↦ z⁻¹ * trigBetaKernel q a u y z) (Metric.sphere 0 1) :=
  (continuousOn_trigBetaKernel_prod hq0 hq1 u y).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨ha, ha0, hz⟩

end SymmetryAndContinuity

/-! ### Uniform Geometric Decay and Summability -/

section UniformDecayAndSummability

private lemma exists_pos_norm_qPochhammerInf_ge {q : ℂ} (hq1 : ‖q‖ < 1) {R : ℝ} (hR : R < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, ‖w‖ ≤ R → c ≤ ‖TauCeti.qPochhammerInf w q‖ := by
  by_cases hR0 : 0 ≤ R
  · obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
      ⟨0, by simp [hR0]⟩ (TauCeti.continuous_qPochhammerInf_left hq1).norm.continuousOn
    have hw₀_lt : ‖w₀‖ < 1 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀ : ‖w₀‖ ≤ R).trans_lt hR
    exact ⟨‖TauCeti.qPochhammerInf w₀ q‖,
      norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hw₀_lt),
      fun w hw ↦ hmin (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)⟩
  · exact ⟨1, zero_lt_one, fun w hw ↦ by linarith [norm_nonneg w]⟩

private lemma norm_one_sub_qpow_z2_le {q z : ℂ} (hq1 : ‖q‖ < 1) (hz1 : ‖z‖ = 1) (m : ℕ) :
    ‖1 - q ^ m * z ^ 2‖ * ‖1 - q ^ m * z ^ (-2 : ℤ)‖ ≤ 4 := by
  have hqm : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
  have h1 : ‖1 - q ^ m * z ^ 2‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp only [norm_one, norm_mul, norm_pow, hz1, one_pow, mul_one]
                                linarith)
  have h2 : ‖1 - q ^ m * z ^ (-2 : ℤ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp only [norm_one, norm_mul, norm_pow, norm_zpow, hz1, one_zpow,
                                  mul_one]; linarith)
  nlinarith [norm_nonneg (1 - q ^ m * z ^ 2), norm_nonneg (1 - q ^ m * z ^ (-2 : ℤ))]

private lemma trigBetaKernel_large_y_eq {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (ha0 : ∀ j : Fin 4, a j ≠ 0) {y : ℤ}
    (hy : ∀ j : Fin 4, ((u j).natAbs : ℤ) ≤ y) {z : ℂ} (hz : z ≠ 0) :
    trigBetaKernel q a u y z =
      (q / ∏ j : Fin 4, a j) ^ y *
        ((-(q ^ (1 / 2 : ℂ))) ^ (-(∑ j : Fin 4, u j)) * z ^ (-(∑ j : Fin 4, u j)) *
          ∏ j : Fin 4, (a j) ^ (u j)) *
        ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ))) *
        ∏ j : Fin 4,
          ((TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs / (a j * z)) q /
              TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j + y).natAbs * (a j * z)) q) *
           (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs / (a j / z)) q /
              TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs * (a j / z)) q)) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hns0 : -s ≠ 0 := neg_ne_zero.mpr hs0
  rw [trigBetaKernel_apply]
  have hfac : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      trigBetaFactor q (u j + y) (a j * z) * trigBetaFactor q (u j - y) (a j / z) =
        ((-s) ^ y * (-s) ^ (-u j) * (z ^ y * z ^ (-u j)) * ((a j) ^ (-y) * (a j) ^ (u j))) *
          ((TauCeti.qPochhammerInf (q * s ^ (u j + y).natAbs / (a j * z)) q /
              TauCeti.qPochhammerInf (s ^ (u j + y).natAbs * (a j * z)) q) *
           (TauCeti.qPochhammerInf (q * s ^ (u j - y).natAbs / (a j / z)) q /
              TauCeti.qPochhammerInf (s ^ (u j - y).natAbs * (a j / z)) q)) := by
    intro j _
    have hyj := hy j
    have hpos : 0 ≤ u j + y := by rcases Int.natAbs_eq (u j) with h | h <;> omega
    have hneg : u j - y ≤ 0 := by rcases Int.natAbs_eq (u j) with h | h <;> omega
    have hto2 : ((-(u j - y)).toNat : ℤ) = y - u j := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [trigBetaFactor_apply, trigBetaFactor_apply, Int.toNat_eq_zero.mpr (by omega),
      pow_zero, one_mul]
    have hpow2 : (-s / (a j / z)) ^ (-(u j - y)).toNat =
        (-s) ^ y * (-s) ^ (-u j) * (z ^ y * z ^ (-u j)) * ((a j) ^ (-y) * (a j) ^ (u j)) := by
      rw [← zpow_natCast, hto2, show -s / (a j / z) = (-s * z) / a j by field_simp [hz, ha0 j],
        div_zpow, mul_zpow, sub_eq_add_neg, zpow_add₀ hns0, zpow_add₀ hz, zpow_add₀ (ha0 j),
        div_eq_mul_inv, mul_inv, ← zpow_neg, ← zpow_neg, neg_neg]
    rw [hpow2]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hprod_pre : ∏ j : Fin 4,
        ((-s) ^ y * (-s) ^ (-u j) * (z ^ y * z ^ (-u j)) * ((a j) ^ (-y) * (a j) ^ (u j))) =
      q ^ (2 * y) * (-s) ^ (-(∑ j : Fin 4, u j)) * z ^ (4 * y) * z ^ (-(∑ j : Fin 4, u j)) *
        (∏ j : Fin 4, a j) ^ (-y) * ∏ j : Fin 4, (a j) ^ (u j) := by
    simp only [Finset.prod_mul_distrib, prod_zpow_of_ne_zero _ hns0, prod_zpow_of_ne_zero _ hz,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.prod_zpow]
    have hns4 : (-s) ^ ((4 : ℕ) * y) = q ^ (2 * y) := by
      rw [show ((4 : ℕ) : ℤ) * y = (2 : ℤ) * (2 * y) by ring, zpow_mul,
        show (-s) ^ (2 : ℤ) = q by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, neg_sq, cpow_half_sq_nat]]
    rw [hns4]; push_cast; ring
  rw [hprod_pre]
  have hq2sq : q ^ (2 * y) = (q ^ y) ^ 2 := by rw [two_mul, zpow_add₀ hq0, sq]
  have hqA : q ^ y * (∏ j : Fin 4, a j) ^ (-y) = (q / ∏ j : Fin 4, a j) ^ y := by
    rw [div_zpow, div_eq_mul_inv, zpow_neg]
  have hz40 : z ^ (4 * y) ≠ 0 := zpow_ne_zero _ hz
  have hqy0 : q ^ y ≠ 0 := zpow_ne_zero _ hq0
  rw [← hqA, hq2sq]; field_simp [hqy0, hz40]

/-- Uniform geometric decay bound for `QCalculus.trigBetaKernelTerm`: for fixed $q$
($q \ne 0$, $\lVert q \rVert < 1$), $u \in \mathbb{Z}^4$, $0 < r$, $R < 1$, and
$\theta \in \mathbb{R}$, there exists $C \ge 0$ such that
$\lVert T_y^{\mathrm{des}}(q, a, u) \rVert \le C \theta^{|y|}$ uniformly for all $y \in \mathbb{Z}$
and all $a \in \mathbb{C}^4$ with $r \le \lVert a_j \rVert \le R$ and
$\lVert q \rVert / \lVert \prod_j a_j \rVert \le \theta$. -/
theorem exists_norm_trigBetaKernelTerm_le {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ) {r R θ : ℝ} (hr : 0 < r) (hR : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 4 → ℂ),
      (∀ j : Fin 4, r ≤ ‖a j‖ ∧ ‖a j‖ ≤ R) →
      ‖q‖ / ‖∏ j : Fin 4, a j‖ ≤ θ →
      ∀ y : ℤ, ‖trigBetaKernelTerm q a u y‖ ≤ C * θ ^ y.natAbs := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs1 : ‖s‖ < 1 := norm_cpow_half_lt_one hq1
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨c, hcpos, hc⟩ := exists_pos_norm_qPochhammerInf_ge hq1 hR
  set Bnum : ℝ := (1 + ‖q‖ / r) * Real.exp (‖q‖ * (‖q‖ / r) / (1 - ‖q‖))
  have hratio_le : ∀ (n : ℕ) (w : ℂ), r ≤ ‖w‖ → ‖w‖ ≤ R →
      ‖TauCeti.qPochhammerInf (q * s ^ n / w) q /
        TauCeti.qPochhammerInf (s ^ n * w) q‖ ≤ Bnum / c := fun n w hwr hwR ↦ by
    have harg : ‖q * s ^ n / w‖ ≤ ‖q‖ / r := by
      rw [norm_div, norm_mul, norm_pow]
      exact div_le_div₀ (norm_nonneg q)
        (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg s) hs1.le)) hr hwr
    have hnum : ‖TauCeti.qPochhammerInf (q * s ^ n / w) q‖ ≤ Bnum :=
      (TauCeti.norm_qPochhammerInf_le hq1 _).trans <|
        mul_le_mul ((norm_sub_le _ _).trans (by simp only [norm_one]; linarith))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left harg (norm_nonneg q)) (by linarith)))
          (Real.exp_nonneg _) (by positivity)
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum hcpos
      (hc _ (by rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (norm_nonneg w)
        (pow_le_one₀ (norm_nonneg s) hs1.le)).trans hwR))
  set M : ℕ := Finset.univ.sup (fun j : Fin 4 ↦ (u j).natAbs)
  have hM_ge : ∀ j : Fin 4, (u j).natAbs ≤ M := fun j ↦
    Finset.le_sup (f := fun j ↦ (u j).natAbs) (Finset.mem_univ j)
  set K_tail : ℝ := (1 / 2) * (‖-s‖ ^ (-(∑ j : Fin 4, u j)) *
    (∏ j : Fin 4, (max 1 r⁻¹) ^ (u j).natAbs) * 4 * ((Bnum / c) ^ 2) ^ 4)
  set P_head : ℝ := ∏ j : Fin 4,
    ((max 1 (‖s‖ / r)) ^ (M + (u j).natAbs) * (max 1 (‖s‖ / r)) ^ (M + (u j).natAbs))
  set K_head : ℝ := (1 / 2) * ((4 / ‖q‖ ^ M) * P_head * ((Bnum / c) ^ 2) ^ 4) / ‖q‖ ^ M
  refine ⟨max K_tail K_head, le_trans (by positivity) (le_max_left _ _), fun a ha hθ y ↦ ?_⟩
  have ha0 : ∀ j : Fin 4, a j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (lt_of_lt_of_le hr (ha j).1).ne'
  have hterm_of_sphere : ∀ (m : ℤ) (B : ℝ),
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖trigBetaKernel q a u m z‖ ≤ B) →
      ‖trigBetaKernelTerm q a u m‖ ≤ (1 / 2) * B := fun m B hB ↦ by
    rw [trigBetaKernelTerm_def, norm_mul, show ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹‖ =
        (4 * Real.pi)⁻¹ by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]]
    have hcirc : ‖circleIntegral (fun z ↦ z⁻¹ * trigBetaKernel q a u m z) 0 1‖ ≤
        2 * Real.pi * 1 * B :=
      circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz ↦ by
        have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        rw [norm_mul, norm_inv, hz1, inv_one, one_mul]; exact hB z hz
    exact (mul_le_mul_of_nonneg_left hcirc (by positivity)).trans_eq
      (by field_simp [Real.pi_pos.ne']; ring)
  set m : ℕ := y.natAbs
  rw [show ‖trigBetaKernelTerm q a u y‖ = ‖trigBetaKernelTerm q a u (m : ℤ)‖ by
    rcases le_or_gt 0 y with hy | hy
    · rw [show (m : ℤ) = y from Int.natAbs_of_nonneg hy]
    · rw [← trigBetaKernelTerm_neg_y hq0 y, show (m : ℤ) = -y by omega]]
  have hθ_ge_q : ‖q‖ ≤ θ := by
    have hprod_le : ‖∏ j : Fin 4, a j‖ ≤ 1 := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ (ha j).2.trans hR.le)).trans (by simp)
    have hprod_pos : 0 < ‖∏ j : Fin 4, a j‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j)
    exact ((div_one _).symm.le.trans
      (div_le_div_of_nonneg_left (norm_nonneg q) hprod_pos hprod_le)).trans hθ
  have hθ_nn : 0 ≤ θ := (norm_nonneg q).trans hθ_ge_q
  by_cases hmM : M ≤ m
  · have hB : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖trigBetaKernel q a u (m : ℤ) z‖ ≤
        (‖-s‖ ^ (-(∑ j : Fin 4, u j)) * (∏ j : Fin 4, (max 1 r⁻¹) ^ (u j).natAbs) * 4 *
          ((Bnum / c) ^ 2) ^ 4) * θ ^ m := fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
      rw [trigBetaKernel_large_y_eq hq0 ha0 (fun j ↦ by exact_mod_cast (hM_ge j).trans hmM) hz0]
      simp only [norm_mul, norm_zpow, norm_div, hz1, one_zpow, mul_one, zpow_natCast, norm_pow]
      have hqA_le : (‖q‖ / ‖∏ j : Fin 4, a j‖) ^ m ≤ θ ^ m :=
        pow_le_pow_left₀ (by positivity) hθ m
      have ha_u_le : ‖∏ j : Fin 4, a j ^ u j‖ ≤ ∏ j : Fin 4, (max 1 r⁻¹) ^ (u j).natAbs := by
        rw [norm_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        rw [norm_zpow]
        rcases le_or_gt 0 (u j) with huj | huj
        · rw [show ‖a j‖ ^ u j = ‖a j‖ ^ (u j).natAbs by
            rw [← zpow_natCast, Int.natAbs_of_nonneg huj]]
          exact pow_le_pow_left₀ (norm_nonneg _) ((ha j).2.trans (hR.le.trans (le_max_left _ _))) _
        · rw [show ‖a j‖ ^ u j = ‖a j‖⁻¹ ^ (u j).natAbs by
            have : u j = -((u j).natAbs : ℤ) := by omega
            conv_lhs => rw [this]
            rw [zpow_neg, zpow_natCast, inv_pow]]
          exact pow_le_pow_left₀ (by positivity)
            ((inv_anti₀ hr (ha j).1).trans (le_max_right _ _)) _
      have hqp : ‖∏ j : Fin 4,
          ((TauCeti.qPochhammerInf (q * s ^ (u j + (m : ℤ)).natAbs / (a j * z)) q /
              TauCeti.qPochhammerInf (s ^ (u j + (m : ℤ)).natAbs * (a j * z)) q) *
           (TauCeti.qPochhammerInf (q * s ^ (u j - (m : ℤ)).natAbs / (a j / z)) q /
              TauCeti.qPochhammerInf (s ^ (u j - (m : ℤ)).natAbs * (a j / z)) q))‖ ≤
          ((Bnum / c) ^ 2) ^ 4 := by
        rw [norm_prod]
        calc ∏ j : Fin 4,
              ‖(TauCeti.qPochhammerInf (q * s ^ (u j + (m : ℤ)).natAbs / (a j * z)) q /
                  TauCeti.qPochhammerInf (s ^ (u j + (m : ℤ)).natAbs * (a j * z)) q) *
               (TauCeti.qPochhammerInf (q * s ^ (u j - (m : ℤ)).natAbs / (a j / z)) q /
                  TauCeti.qPochhammerInf (s ^ (u j - (m : ℤ)).natAbs * (a j / z)) q)‖
            ≤ ∏ _j : Fin 4, (Bnum / c) ^ 2 := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun j _ ↦ by
                rw [norm_mul, sq]
                exact mul_le_mul
                  (hratio_le _ (a j * z) (by rw [norm_mul, hz1, mul_one]; exact (ha j).1)
                    (by rw [norm_mul, hz1, mul_one]; exact (ha j).2))
                  (hratio_le _ (a j / z) (by rw [norm_div, hz1, div_one]; exact (ha j).1)
                    (by rw [norm_div, hz1, div_one]; exact (ha j).2))
                  (norm_nonneg _) (by positivity)
          _ = ((Bnum / c) ^ 2) ^ 4 := by simp
      have h1 := mul_le_mul_of_nonneg_left ha_u_le
        (zpow_nonneg (norm_nonneg (-s)) (-(∑ j : Fin 4, u j)))
      have h2 := mul_le_mul (mul_le_mul h1 (norm_one_sub_qpow_z2_le hq1 hz1 m)
        (by positivity) (by positivity)) hqp (norm_nonneg _) (by positivity)
      have h3 := mul_le_mul hqA_le h2 (by positivity) (pow_nonneg hθ_nn m)
      have h3' : (‖q‖ / ‖∏ j, a j‖) ^ m * (‖-s‖ ^ (-∑ j, u j) * ‖∏ j, a j ^ u j‖) *
          (‖1 - q ^ m * z ^ 2‖ * ‖1 - q ^ m * z ^ (-2 : ℤ)‖) *
          ‖∏ j : Fin 4,
            ((TauCeti.qPochhammerInf (q * s ^ (u j + (m : ℤ)).natAbs / (a j * z)) q /
                TauCeti.qPochhammerInf (s ^ (u j + (m : ℤ)).natAbs * (a j * z)) q) *
             (TauCeti.qPochhammerInf (q * s ^ (u j - (m : ℤ)).natAbs / (a j / z)) q /
                TauCeti.qPochhammerInf (s ^ (u j - (m : ℤ)).natAbs * (a j / z)) q))‖ ≤
          (‖-s‖ ^ (-∑ j, u j) * (∏ j, (max 1 r⁻¹) ^ (u j).natAbs) * 4 *
            ((Bnum / c) ^ 2) ^ 4) * θ ^ m := by linarith
      simpa only [s] using h3'
    exact ((hterm_of_sphere (m : ℤ) _ hB).trans_eq (by dsimp only [K_tail]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ_nn m))
  · have hm_le : m ≤ M := le_of_not_ge hmM
    have hB : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖trigBetaKernel q a u (m : ℤ) z‖ ≤
        (4 / ‖q‖ ^ M) * (P_head * ((Bnum / c) ^ 2) ^ 4) := fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [trigBetaKernel_apply, norm_mul]
      have hpre_le : ‖(1 - q ^ (m : ℤ) * z ^ 2) * (1 - q ^ (m : ℤ) * z ^ (-2 : ℤ)) /
          (q ^ (m : ℤ) * z ^ (4 * (m : ℤ)))‖ ≤ 4 / ‖q‖ ^ M := by
        rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_zpow, hz1, one_zpow, mul_one,
          zpow_natCast, zpow_natCast]
        exact div_le_div₀ (by norm_num) (norm_one_sub_qpow_z2_le hq1 hz1 m) (pow_pos hqpos M)
          (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hm_le)
      have hfac_le : ‖∏ j : Fin 4,
          (trigBetaFactor q (u j + (m : ℤ)) (a j * z) *
            trigBetaFactor q (u j - (m : ℤ)) (a j / z))‖ ≤ P_head * ((Bnum / c) ^ 2) ^ 4 := by
        rw [norm_prod, show P_head * ((Bnum / c) ^ 2) ^ 4 =
            ∏ j : Fin 4, ((max 1 (‖s‖ / r)) ^ (M + (u j).natAbs) * (Bnum / c)) *
              ((max 1 (‖s‖ / r)) ^ (M + (u j).natAbs) * (Bnum / c)) by
          simp only [P_head, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]; ring]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        rw [norm_mul]
        have hsingle : ∀ (n : ℤ) (w : ℂ), (-n).toNat ≤ M + (u j).natAbs → r ≤ ‖w‖ → ‖w‖ ≤ R →
            ‖trigBetaFactor q n w‖ ≤ (max 1 (‖s‖ / r)) ^ (M + (u j).natAbs) * (Bnum / c) :=
          fun n w hlen hwr hwR ↦ by
            rw [trigBetaFactor_apply, norm_mul, norm_pow, norm_div, norm_neg]
            exact mul_le_mul ((pow_le_pow_left₀ (by positivity)
              ((div_le_div_of_nonneg_left (norm_nonneg s) hr hwr).trans (le_max_right _ _)) _).trans
              (pow_le_pow_right₀ (le_max_left _ _) hlen))
              (hratio_le _ w hwr hwR) (norm_nonneg _) (by positivity)
        exact mul_le_mul
          (hsingle (u j + (m : ℤ)) (a j * z) (by rcases Int.natAbs_eq (u j) with h | h <;> omega)
            (by rw [norm_mul, hz1, mul_one]; exact (ha j).1)
            (by rw [norm_mul, hz1, mul_one]; exact (ha j).2))
          (hsingle (u j - (m : ℤ)) (a j / z) (by rcases Int.natAbs_eq (u j) with h | h <;> omega)
            (by rw [norm_div, hz1, div_one]; exact (ha j).1)
            (by rw [norm_div, hz1, div_one]; exact (ha j).2))
          (norm_nonneg _) (by positivity)
      exact mul_le_mul hpre_le hfac_le (norm_nonneg _) (by positivity)
    have hqM_le_θ : ‖q‖ ^ M ≤ θ ^ m :=
      (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hm_le).trans
        (pow_le_pow_left₀ (norm_nonneg q) hθ_ge_q m)
    exact ((hterm_of_sphere (m : ℤ) _ hB).trans_eq
      (by dsimp only [K_head]; field_simp [(pow_pos hqpos M).ne'])).trans
      ((mul_le_mul_of_nonneg_left hqM_le_θ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ_nn m)))

private lemma summable_geom_int {C θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun y : ℤ ↦ C * θ ^ y.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using (summable_geometric_of_lt_one hθ0 hθ1).mul_left C

/-- Summability of the bilateral series `y ↦ trigBetaKernelTerm q a u y` throughout the balanced
domain $\lVert q \rVert < \lVert \prod_j a_j \rVert$. -/
theorem summable_trigBetaKernelTerm {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) :
    Summable (fun y : ℤ ↦ trigBetaKernelTerm q a u y) := by
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a j‖)
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a j‖)
  let θ : ℝ := ‖q‖ / ‖∏ j : Fin 4, a j‖
  have hr : 0 < r := (Finset.lt_inf'_iff _).mpr fun j _ ↦ norm_pos_iff.mpr (ha0 j)
  have hR : R < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ ha j
  have hprod_pos : 0 < ‖∏ j : Fin 4, a j‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j)
  obtain ⟨C, _, hC⟩ :=
    exists_norm_trigBetaKernelTerm_le hq0 hq1 u (r := r) (R := R) (θ := θ) hr hR
  exact Summable.of_norm_bounded (summable_geom_int (C := C) (by positivity)
    ((div_lt_one hprod_pos).mpr hbal)) fun y ↦
      hC a (fun j ↦ ⟨Finset.inf'_le _ (Finset.mem_univ j),
        Finset.le_sup' (fun j : Fin 4 ↦ ‖a j‖) (Finset.mem_univ j)⟩) le_rfl y

end UniformDecayAndSummability

/-! ### Continuity, Holomorphicity, and Generic Lift -/

section ContinuityHolomorphyAndLift

private lemma isOpen_annulus_pi (r R : ℝ) :
    IsOpen {a : Fin 4 → ℂ | ∀ j : Fin 4, r < ‖a j‖ ∧ ‖a j‖ < R} := by
  rw [show {a : Fin 4 → ℂ | ∀ j : Fin 4, r < ‖a j‖ ∧ ‖a j‖ < R} =
      ⋂ j : Fin 4, ({a : Fin 4 → ℂ | r < ‖a j‖} ∩ {a : Fin 4 → ℂ | ‖a j‖ < R}) by ext a; simp]
  exact isOpen_iInter_of_finite fun j ↦
    (isOpen_lt continuous_const (continuous_apply j).norm).inter
      (isOpen_lt (continuous_apply j).norm continuous_const)

private lemma continuousOn_trigBetaKernelTerm {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ) (y : ℤ) :
    ContinuousOn (fun a : Fin 4 → ℂ ↦ trigBetaKernelTerm q a u y)
      {a : Fin 4 → ℂ | (∀ j : Fin 4, ‖a j‖ < 1) ∧ (∀ j : Fin 4, a j ≠ 0)} := by
  intro a₀ ha₀
  refine ContinuousAt.continuousWithinAt ?_
  let r : ℝ := (1 / 2) * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖)
  let R : ℝ := (1 + Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖)) / 2
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖) :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ norm_pos_iff.mpr (ha₀.2 j)
  have hsup_lt : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖) < 1 :=
    (Finset.sup'_lt_iff _).mpr fun j _ ↦ ha₀.1 j
  have hr : 0 < r := by positivity
  have hR : R < 1 := by dsimp only [R]; linarith
  let K : Set (Fin 4 → ℂ) := {a | ∀ j : Fin 4, r ≤ ‖a j‖ ∧ ‖a j‖ ≤ R}
  have ha₀_mem : ∀ j : Fin 4, r < ‖a₀ j‖ ∧ ‖a₀ j‖ < R := fun j ↦
    ⟨by have := Finset.inf'_le (fun j : Fin 4 ↦ ‖a₀ j‖) (Finset.mem_univ j)
        dsimp only [r]; linarith,
     by have := Finset.le_sup' (fun j : Fin 4 ↦ ‖a₀ j‖) (Finset.mem_univ j)
        dsimp only [R]; linarith⟩
  have hK_nhds : K ∈ 𝓝 a₀ :=
    Filter.mem_of_superset ((isOpen_annulus_pi r R).mem_nhds ha₀_mem)
      fun a ha j ↦ ⟨(ha j).1.le, (ha j).2.le⟩
  have hK_comp : IsCompact K := by
    rw [show K = Set.pi Set.univ (fun _ : Fin 4 ↦
        Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | r ≤ ‖w‖}) by
      ext a; simp [K, Metric.mem_closedBall, dist_zero_right, and_comm]]
    exact isCompact_univ_pi fun _ ↦
      (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont_joint : ContinuousOn
      (fun p : (Fin 4 → ℂ) × ℂ ↦ p.2⁻¹ * trigBetaKernel q p.1 u y p.2)
      (K ×ˢ Metric.sphere (0 : ℂ) 1) :=
    (continuousOn_trigBetaKernel_prod hq0 hq1 u y).mono fun ⟨a, z⟩ ⟨ha, hz⟩ ↦
      ⟨fun j ↦ (ha j).2.trans_lt hR,
        fun j ↦ norm_ne_zero_iff.mp (lt_of_lt_of_le hr (ha j).1).ne', hz⟩
  have hbd := ((hK_comp.prod (isCompact_sphere 0 1)).image_of_continuousOn
    hcont_joint.norm).isBounded
  obtain ⟨B, hB⟩ := hbd.exists_norm_le
  have hcontK : ContinuousOn (fun a : Fin 4 → ℂ ↦ trigBetaKernelTerm q a u y) K := by
    rw [show (fun a : Fin 4 → ℂ ↦ trigBetaKernelTerm q a u y) =
        fun a ↦ (4 * Real.pi * Complex.I)⁻¹ *
          ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            deriv (circleMap 0 1) θ *
              ((circleMap 0 1 θ)⁻¹ * trigBetaKernel q a u y (circleMap 0 1 θ)) by
      ext a; rw [trigBetaKernelTerm_def, circleIntegral,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]; rfl]
    refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated
      (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_)
    · intro a ha
      refine Continuous.aestronglyMeasurable (((by
          simp only [deriv_circleMap]; exact (continuous_circleMap 0 1).mul continuous_const) :
          Continuous fun θ : ℝ ↦ deriv (circleMap 0 1) θ).mul ?_)
      exact (continuousOn_trigBetaKernel_sphere hq0 hq1
        (fun j ↦ (ha j).2.trans_lt hR)
        (fun j ↦ norm_ne_zero_iff.mp (lt_of_lt_of_le hr (ha j).1).ne') y).comp_continuous
        (continuous_circleMap 0 1) (fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ)
    · intro a ha
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      rw [norm_mul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
        abs_of_nonneg zero_le_one, one_mul]
      have hle := hB ‖(circleMap 0 1 θ)⁻¹ * trigBetaKernel q a u y (circleMap 0 1 θ)‖
        ⟨(a, circleMap 0 1 θ), ⟨ha, circleMap_mem_sphere 0 zero_le_one θ⟩, rfl⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle
    · exact Filter.Eventually.of_forall fun θ ↦ continuousOn_const.mul
        (hcont_joint.comp (continuousOn_id.prodMk continuousOn_const) fun a ha ↦
          ⟨ha, circleMap_mem_sphere 0 zero_le_one θ⟩)
  exact hcontK.continuousAt hK_nhds

/-- Continuity of `QCalculus.trigBetaLHS` on the balanced open parameter domain. -/
theorem continuousOn_trigBetaLHS {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (u : Fin 4 → ℤ) :
    ContinuousOn (fun a : Fin 4 → ℂ ↦ trigBetaLHS q a u)
      {a : Fin 4 → ℂ |
        (∀ j : Fin 4, ‖a j‖ < 1) ∧ (∀ j : Fin 4, a j ≠ 0) ∧ ‖q‖ < ‖∏ j : Fin 4, a j‖} := by
  intro a₀ ⟨ha₀, ha₀0, hbal₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  let r : ℝ := (1 / 2) * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖)
  let R : ℝ := (1 + Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖)) / 2
  let θ : ℝ := (‖q‖ / ‖∏ j : Fin 4, a₀ j‖ + 1) / 2
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖) :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ norm_pos_iff.mpr (ha₀0 j)
  have hsup_lt : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ ‖a₀ j‖) < 1 :=
    (Finset.sup'_lt_iff _).mpr fun j _ ↦ ha₀ j
  have hprod_pos : 0 < ‖∏ j : Fin 4, a₀ j‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha₀0 j)
  have hqdiv_lt : ‖q‖ / ‖∏ j : Fin 4, a₀ j‖ < 1 := (div_lt_one hprod_pos).mpr hbal₀
  have hr : 0 < r := by positivity
  have hR : R < 1 := by dsimp only [R]; linarith
  let V : Set (Fin 4 → ℂ) :=
    {a | (∀ j : Fin 4, r < ‖a j‖ ∧ ‖a j‖ < R) ∧ ‖q‖ / ‖∏ j : Fin 4, a j‖ < θ}
  have hV_open : IsOpen V := by
    have hcont : ContinuousOn (fun a : Fin 4 → ℂ ↦ ‖q‖ / ‖∏ j : Fin 4, a j‖)
        {a : Fin 4 → ℂ | ∀ j : Fin 4, r < ‖a j‖ ∧ ‖a j‖ < R} :=
      continuousOn_const.div
        (continuous_finsetProd Finset.univ fun j _ ↦ continuous_apply j).norm.continuousOn
        fun a ha ↦ norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
          norm_ne_zero_iff.mp (hr.trans (ha j).1).ne')
    rw [show V = {a : Fin 4 → ℂ | ∀ j : Fin 4, r < ‖a j‖ ∧ ‖a j‖ < R} ∩
        (fun a : Fin 4 → ℂ ↦ ‖q‖ / ‖∏ j : Fin 4, a j‖) ⁻¹' Set.Iio θ by ext a; simp [V]]
    exact hcont.isOpen_inter_preimage (isOpen_annulus_pi r R) isOpen_Iio
  have ha₀V : a₀ ∈ V := by
    refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
    · have := Finset.inf'_le (fun j : Fin 4 ↦ ‖a₀ j‖) (Finset.mem_univ j)
      dsimp only [r]; linarith
    · have := Finset.le_sup' (fun j : Fin 4 ↦ ‖a₀ j‖) (Finset.mem_univ j)
      dsimp only [R]; linarith
    · dsimp only [θ]; linarith
  obtain ⟨C, _, hC⟩ :=
    exists_norm_trigBetaKernelTerm_le hq0 hq1 u (r := r) (R := R) (θ := θ) hr hR
  have hcontV : ContinuousOn (fun a : Fin 4 → ℂ ↦ trigBetaLHS q a u) V := by
    rw [show (fun a : Fin 4 → ℂ ↦ trigBetaLHS q a u) =
        fun a ↦ ∑' y : ℤ, trigBetaKernelTerm q a u y from funext fun a ↦ trigBetaLHS_def q a u]
    exact continuousOn_tsum (u := fun y : ℤ ↦ C * θ ^ y.natAbs)
      (fun y ↦ (continuousOn_trigBetaKernelTerm hq0 hq1 u y).mono fun a ha ↦
        ⟨fun j ↦ (ha.1 j).2.trans hR, fun j ↦ norm_ne_zero_iff.mp (hr.trans (ha.1 j).1).ne'⟩)
      (summable_geom_int (by positivity) (by dsimp only [θ]; linarith))
      fun y a ha ↦ hC a (fun j ↦ ⟨(ha.1 j).1.le, (ha.1 j).2.le⟩) ha.2.le y
  exact hcontV.continuousAt (hV_open.mem_nhds ha₀V)

/-- Continuity of `QCalculus.trigBetaDesingRHS` on the balanced open parameter domain. -/
theorem continuousOn_trigBetaDesingRHS {q : ℂ} (hq1 : ‖q‖ < 1) (u : Fin 4 → ℤ) :
    ContinuousOn (fun a : Fin 4 → ℂ ↦ trigBetaDesingRHS q a u)
      {a : Fin 4 → ℂ |
        (∀ j : Fin 4, ‖a j‖ < 1) ∧ (∀ j : Fin 4, a j ≠ 0) ∧ ‖q‖ < ‖∏ j : Fin 4, a j‖} := by
  let U : Set (Fin 4 → ℂ) :=
    {a | (∀ j : Fin 4, ‖a j‖ < 1) ∧ (∀ j : Fin 4, a j ≠ 0) ∧ ‖q‖ < ‖∏ j : Fin 4, a j‖}
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  have hprod_cont : Continuous (fun a : Fin 4 → ℂ ↦ ∏ i : Fin 4, a i) :=
    continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i
  have hprod_ne : ∀ a ∈ U, (∏ i : Fin 4, a i) ≠ 0 := fun a ha ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha.2.1 i
  rw [show (fun a : Fin 4 → ℂ ↦ trigBetaDesingRHS q a u) =
      fun a ↦ (-(∏ i : Fin 4, a i) / (q ^ (1 / 2 : ℂ))) ^ (-(∑ i : Fin 4, u i)).toNat *
        (TauCeti.qPochhammerInf
            ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs * ∏ i : Fin 4, a i) q /
          TauCeti.qPochhammerInf
            (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs / ∏ i : Fin 4, a i) q) *
        ∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, trigBetaFactor q (u j + u k) (a j * a k) from
    funext fun a ↦ trigBetaDesingRHS_def q a u]
  refine ((((hprod_cont.neg.div_const _).pow _).continuousOn).mul (ContinuousOn.div
    ((TauCeti.continuous_qPochhammerInf_left hq1).comp
      (continuous_const.mul hprod_cont)).continuousOn
    ((TauCeti.continuous_qPochhammerInf_left hq1).comp_continuousOn
      (continuousOn_const.div hprod_cont.continuousOn hprod_ne))
    fun a ha ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by
      dsimp only [Pi.div_apply]
      rw [norm_div, norm_mul, norm_pow]
      exact (div_lt_one (norm_pos_iff.mpr (hprod_ne a ha))).mpr
        ((mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (norm_nonneg _) hs1.le)).trans_lt ha.2.2)))).mul ?_
  refine continuousOn_finsetProd Finset.univ fun j _ ↦
    continuousOn_finsetProd (Finset.Ioi j) fun k _ ↦
      (continuousOn_trigBetaFactor hq1 (u j + u k)).comp
        (((continuous_apply j).mul (continuous_apply k)).continuousOn)
        fun a ha ↦ ⟨mul_ne_zero (ha.2.1 j) (ha.2.1 k), by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (ha.1 k).le).trans_lt (ha.1 j)⟩

private lemma differentiableOn_finsetProd {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ} {s : Set ℂ}
    (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ t, f i w) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w from
      funext fun w ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_trigBetaFactor {q : ℂ} (hq1 : ‖q‖ < 1) (m : ℤ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ trigBetaFactor q m w) {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
  let D : Set ℂ := {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1}
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  rw [trigBetaFactor_def]
  refine (((differentiableOn_const _).div differentiableOn_id
    fun w (hw : w ∈ D) ↦ hw.1).pow _).mul ?_
  refine DifferentiableOn.div
    ((TauCeti.differentiable_qPochhammerInf_left hq1).differentiableOn.comp
      ((differentiableOn_const _).div differentiableOn_id fun w (hw : w ∈ D) ↦ hw.1)
      (Set.mapsTo_univ _ _))
    ((TauCeti.differentiable_qPochhammerInf_left hq1).differentiableOn.comp
      ((differentiableOn_const _).mul differentiableOn_id) (Set.mapsTo_univ _ _))
    fun w (hw : w ∈ D) ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg w)
        (pow_le_one₀ (norm_nonneg _) hs1.le)).trans_lt hw.2)

private lemma norm_deriv_le_of_differentiableOn_closedBall {f : ℂ → ℂ} {w₀ : ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.closedBall w₀ (2 * δ)))
    (hbound : ∀ ζ ∈ Metric.closedBall w₀ (2 * δ), ‖f ζ‖ ≤ M) {w : ℂ}
    (hw : w ∈ Metric.ball w₀ δ) : ‖deriv f w‖ ≤ M / δ := by
  have hsub : Metric.closedBall w δ ⊆ Metric.closedBall w₀ (2 * δ) := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall] at hζ ⊢; linarith [dist_triangle ζ w w₀, Metric.mem_ball.mp hw]
  have hcauchy := (hf.mono hsub).circleIntegral_one_div_sub_center_pow_smul hδ 1
  simp only [Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul, iteratedDeriv_one] at hcauchy
  have hcirc : ‖circleIntegral (fun ζ ↦ 1 / (ζ - w) ^ 2 * f ζ) w δ‖ ≤
      2 * Real.pi * δ * (M / δ ^ 2) :=
    circleIntegral.norm_integral_le_of_norm_le_const hδ.le fun ζ hζ ↦ by
      have hdist : ‖ζ - w‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      rw [norm_mul, norm_div, norm_one, norm_pow, hdist]
      exact (mul_le_mul_of_nonneg_left (hbound ζ (hsub (Metric.sphere_subset_closedBall hζ)))
        (by positivity)).trans_eq (by ring)
  rw [hcauchy, show ‖(2 * (Real.pi : ℂ) * Complex.I) * deriv f w‖ =
      2 * Real.pi * ‖deriv f w‖ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]] at hcirc
  exact le_of_mul_le_mul_left
    (hcirc.trans_eq (by field_simp [hδ.ne'])) (by positivity : (0 : ℝ) < 2 * Real.pi)

private lemma differentiableOn_trigBetaKernelTerm_update {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ) (j : Fin 4) {a : Fin 4 → ℂ}
    (ha : ∀ k ∈ Finset.univ.erase j, a k ≠ 0 ∧ ‖a k‖ < 1) (y : ℤ) :
    DifferentiableOn ℂ (fun w ↦ trigBetaKernelTerm q (Function.update a j w) u y)
      {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1} := by
  let D : Set ℂ := {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1}
  have hD_open : IsOpen D := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  intro w₀ hw₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hD_open w₀ hw₀
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall w₀ (2 * δ) ⊆ D := fun w hw ↦
    hball_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by dsimp only [δ]; linarith))
  let F : ℂ → ℝ → ℂ := fun w θ ↦ deriv (circleMap 0 1) θ *
    ((circleMap 0 1 θ)⁻¹ * trigBetaKernel q (Function.update a j w) u y (circleMap 0 1 θ))
  have hF_diff : ∀ θ : ℝ, DifferentiableOn ℂ (fun w ↦ F w θ) D := fun θ ↦ by
    set z : ℂ := circleMap 0 1 θ
    have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
    have hz0 : z ≠ 0 := circleMap_ne_center one_ne_zero
    have hsplit : (fun w ↦ F w θ) = fun w ↦
        (deriv (circleMap 0 1) θ * z⁻¹ *
          ((1 - q ^ y * z ^ 2) * (1 - q ^ y * z ^ (-2 : ℤ)) / (q ^ y * z ^ (4 * y))) *
          ∏ k ∈ Finset.univ.erase j,
            (trigBetaFactor q (u k + y) (a k * z) * trigBetaFactor q (u k - y) (a k / z))) *
        (trigBetaFactor q (u j + y) (w * z) * trigBetaFactor q (u j - y) (w / z)) := by
      ext w; dsimp only [F]
      rw [trigBetaKernel_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self, Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
      ring
    rw [hsplit]
    exact (differentiableOn_const _).mul
      (((differentiableOn_trigBetaFactor hq1 (u j + y)).comp
          (differentiableOn_id.mul_const z) fun w (hw : w ∈ D) ↦
            ⟨mul_ne_zero hw.1 hz0, by rw [norm_mul, hz1, mul_one]; exact hw.2⟩).mul
        ((differentiableOn_trigBetaFactor hq1 (u j - y)).comp
          (differentiableOn_id.div_const z) fun w (hw : w ∈ D) ↦
            ⟨div_ne_zero hw.1 hz0, by rw [norm_div, hz1, div_one]; exact hw.2⟩))
  have hF_joint : ContinuousOn (fun p : ℂ × ℝ ↦ F p.1 p.2)
      (Metric.closedBall w₀ (2 * δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    have hupd_cont : Continuous (fun w : ℂ ↦ Function.update a j w) :=
      continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hkj]; exact continuous_const
    have hder_cont : Continuous (fun p : ℂ × ℝ ↦ deriv (circleMap 0 1) p.2) := by
      simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 1).mul continuous_const).comp continuous_snd
    refine hder_cont.continuousOn.mul ((continuousOn_trigBetaKernel_prod hq0 hq1 u y).comp
      ((hupd_cont.comp continuous_fst).prodMk
        ((continuous_circleMap 0 1).comp continuous_snd)).continuousOn fun ⟨w, θ⟩ ⟨hw, _⟩ ↦ ?_)
    have hwD := hcb_sub hw
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, circleMap_mem_sphere 0 zero_le_one θ⟩
    · by_cases hkj : k = j
      · subst hkj; simpa using hwD.2
      · simp only [Function.comp_apply, Function.update_of_ne hkj]
        exact (ha k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)).2
    · by_cases hkj : k = j
      · subst hkj; simpa using hwD.1
      · simp only [Function.comp_apply, Function.update_of_ne hkj]
        exact (ha k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)).1
  obtain ⟨M, hM_bound⟩ :=
    (((isCompact_closedBall w₀ (2 * δ)).prod isCompact_Icc).image_of_continuousOn
      hF_joint.norm).isBounded.exists_norm_le
  have hF_le : ∀ w ∈ Metric.closedBall w₀ (2 * δ), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖F w θ‖ ≤ max M 0 := fun w hw θ hθ ↦ by
    have hle := hM_bound ‖F w θ‖ ⟨(w, θ), ⟨hw, hθ⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left M 0)
  rw [show (fun w ↦ trigBetaKernelTerm q (Function.update a j w) u y) =
      fun w ↦ (4 * Real.pi * Complex.I)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F w θ by
    ext w; rw [trigBetaKernelTerm_def, circleIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]; rfl]
  refine DifferentiableAt.const_mul ?_ _
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hhasDeriv : HasDerivAt (fun w ↦ ∫ θ, F w θ ∂μ)
      (∫ θ, deriv (fun w' ↦ F w' θ) w₀ ∂μ) w₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := fun w θ ↦ deriv (fun w' ↦ F w' θ) w)
      (bound := fun _ ↦ max M 0 / δ) (s := Metric.ball w₀ δ)
      (Metric.ball_mem_nhds w₀ hδ) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hδ) fun w hw ↦ ?_
      have hw_cb : w ∈ Metric.closedBall w₀ (2 * δ) := by
        rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hw]
      exact ((hF_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨hw_cb, hθ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    · exact ((hF_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨Metric.mem_closedBall_self (by positivity), hθ⟩).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · let step : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * δ⁻¹)⁻¹
      let g : ℕ → ℝ → ℂ := fun n θ ↦ (step n : ℂ)⁻¹ * (F (w₀ + (step n : ℂ)) θ - F w₀ θ)
      refine aestronglyMeasurable_of_tendsto_ae (f := g) Filter.atTop (fun n ↦ ?_)
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      · have hstep_cb : w₀ + (step n : ℂ) ∈ Metric.closedBall w₀ (2 * δ) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hle : step n ≤ δ := (inv_anti₀ (inv_pos.mpr hδ)
            (le_mul_of_one_le_left (inv_nonneg.mpr hδ.le) (by linarith))).trans_eq (inv_inv δ)
          linarith
        exact ((continuousOn_const.mul
          ((hF_joint.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hstep_cb, hθ⟩).sub
           (hF_joint.comp (continuousOn_const.prodMk continuousOn_id)
            fun θ hθ ↦ ⟨Metric.mem_closedBall_self (by positivity), hθ⟩))).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · have hhd := ((hF_diff θ).differentiableAt (hD_open.mem_nhds hw₀)).hasDerivAt
        have hstep_t : Filter.Tendsto (fun n : ℕ ↦ (step n : ℂ)) Filter.atTop (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            simpa [step, Function.comp_def, Complex.ofReal_one] using
              (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop.atTop_add
                  (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
                  (inv_pos.mpr hδ))),
            Filter.Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
        exact (hhd.tendsto_slope_zero.comp hstep_t).congr fun n ↦ by
          simp only [Function.comp_apply, g, smul_eq_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ w hw
      exact norm_deriv_le_of_differentiableOn_closedBall hδ ((hF_diff θ).mono hcb_sub)
        (fun ζ hζ ↦ hF_le ζ hζ θ (Set.Ioc_subset_Icc_self hθ)) hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ w hw
      have hwD : w ∈ D := hcb_sub (by rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hw])
      exact ((hF_diff θ).differentiableAt (hD_open.mem_nhds hwD)).hasDerivAt
  exact hhasDeriv.differentiableAt

/-- Holomorphicity of `QCalculus.trigBetaLHS` in each individual parameter $a_j$ on the open
annulus $\lVert q \rVert / \prod_{k \ne j} \lVert a_k \rVert < \lVert w \rVert < 1$. -/
theorem differentiableOn_trigBetaLHS_update {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ) (j : Fin 4) {a : Fin 4 → ℂ}
    (ha : ∀ k ∈ Finset.univ.erase j, a k ≠ 0 ∧ ‖a k‖ < 1) :
    DifferentiableOn ℂ (fun w ↦ trigBetaLHS q (Function.update a j w) u)
      {w : ℂ | ‖q‖ / ∏ k ∈ Finset.univ.erase j, ‖a k‖ < ‖w‖ ∧ ‖w‖ < 1} := by
  let A : Set ℂ := {w : ℂ | ‖q‖ / ∏ k ∈ Finset.univ.erase j, ‖a k‖ < ‖w‖ ∧ ‖w‖ < 1}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hP_pos : 0 < ∏ k ∈ Finset.univ.erase j, ‖a k‖ :=
    Finset.prod_pos fun k hk ↦ norm_pos_iff.mpr (ha k hk).1
  have herase_ne : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp (by simp)
  intro w₀ hw₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hA_open w₀ hw₀
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall w₀ δ ⊆ A := fun w hw ↦
    hball_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by dsimp only [δ]; linarith))
  obtain ⟨w₁, hw₁, hmin⟩ := (isCompact_closedBall w₀ δ).exists_isMinOn
    ⟨w₀, Metric.mem_closedBall_self hδ.le⟩ continuous_norm.continuousOn
  obtain ⟨w₂, hw₂, hmax⟩ := (isCompact_closedBall w₀ δ).exists_isMaxOn
    ⟨w₀, Metric.mem_closedBall_self hδ.le⟩ continuous_norm.continuousOn
  let r₀ : ℝ := ‖q‖ / ∏ k ∈ Finset.univ.erase j, ‖a k‖
  have hr₀_pos : 0 < r₀ := div_pos (norm_pos_iff.mpr hq0) hP_pos
  have hr₁_gt : r₀ < ‖w₁‖ := (hcb_sub hw₁).1
  have hr₁_pos : 0 < ‖w₁‖ := hr₀_pos.trans hr₁_gt
  let r : ℝ := min ‖w₁‖ ((Finset.univ.erase j).inf' herase_ne (fun k ↦ ‖a k‖))
  let R : ℝ := max ‖w₂‖ ((Finset.univ.erase j).sup' herase_ne (fun k ↦ ‖a k‖))
  let θ : ℝ := ‖q‖ / (‖w₁‖ * ∏ k ∈ Finset.univ.erase j, ‖a k‖)
  have hr : 0 < r := lt_min hr₁_pos
    ((Finset.lt_inf'_iff _).mpr fun k hk ↦ norm_pos_iff.mpr (ha k hk).1)
  have hR : R < 1 := max_lt (hcb_sub hw₂).2 ((Finset.sup'_lt_iff _).mpr fun k hk ↦ (ha k hk).2)
  have hθ1 : θ < 1 := (div_lt_one (mul_pos hr₁_pos hP_pos)).mpr
    (by have := (div_lt_iff₀ hP_pos).mp hr₁_gt; linarith)
  obtain ⟨C, _, hC⟩ :=
    exists_norm_trigBetaKernelTerm_le hq0 hq1 u (r := r) (R := R) (θ := θ) hr hR
  have hunif : TendstoUniformlyOn
      (fun t : Finset ℤ ↦ fun w ↦ ∑ y ∈ t, trigBetaKernelTerm q (Function.update a j w) u y)
      (fun w ↦ trigBetaLHS q (Function.update a j w) u) Filter.atTop (Metric.ball w₀ δ) := by
    rw [show (fun w ↦ trigBetaLHS q (Function.update a j w) u) =
        fun w ↦ ∑' y : ℤ, trigBetaKernelTerm q (Function.update a j w) u y from
      funext fun w ↦ trigBetaLHS_def q (Function.update a j w) u]
    refine tendstoUniformlyOn_tsum (u := fun y : ℤ ↦ C * θ ^ y.natAbs)
      (summable_geom_int (C := C) (by positivity) hθ1) fun y w hw ↦ ?_
    have hw_cb : w ∈ Metric.closedBall w₀ δ := Metric.ball_subset_closedBall hw
    refine hC (Function.update a j w) (fun k ↦ ?_) ?_ y
    · by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]
        exact ⟨(min_le_left _ _).trans (hmin hw_cb), (hmax hw_cb).trans (le_max_left _ _)⟩
      · have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
        rw [Function.update_of_ne hkj]
        exact ⟨(min_le_right _ _).trans (Finset.inf'_le _ hk),
          (Finset.le_sup' (fun k : Fin 4 ↦ ‖a k‖) hk).trans (le_max_right _ _)⟩
    · have hprod_eq : ‖∏ k : Fin 4, Function.update a j w k‖ =
          ‖w‖ * ∏ k ∈ Finset.univ.erase j, ‖a k‖ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
          norm_mul, norm_prod, Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
      rw [hprod_eq]
      exact div_le_div_of_nonneg_left (norm_nonneg q) (mul_pos hr₁_pos hP_pos)
        (mul_le_mul_of_nonneg_right (hmin hw_cb) hP_pos.le)
  have hdiff_ball : DifferentiableOn ℂ (fun w ↦ trigBetaLHS q (Function.update a j w) u)
      (Metric.ball w₀ δ) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun t ↦ DifferentiableOn.fun_sum fun y _ ↦
        (differentiableOn_trigBetaKernelTerm_update hq0 hq1 u j ha y).mono fun w hw ↦
          let hwA := hcb_sub (Metric.ball_subset_closedBall hw)
          ⟨norm_ne_zero_iff.mp (lt_trans hr₀_pos hwA.1).ne', hwA.2⟩)
      Metric.isOpen_ball
  exact hdiff_ball.differentiableAt (Metric.ball_mem_nhds w₀ hδ)

/-- Holomorphicity of `QCalculus.trigBetaDesingRHS` in each individual parameter $a_j$ on the
open annulus $\lVert q \rVert / \prod_{k \ne j} \lVert a_k \rVert < \lVert w \rVert < 1$. -/
theorem differentiableOn_trigBetaDesingRHS_update {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ) (j : Fin 4) {a : Fin 4 → ℂ}
    (ha : ∀ k ∈ Finset.univ.erase j, a k ≠ 0 ∧ ‖a k‖ < 1) :
    DifferentiableOn ℂ (fun w ↦ trigBetaDesingRHS q (Function.update a j w) u)
      {w : ℂ | ‖q‖ / ∏ k ∈ Finset.univ.erase j, ‖a k‖ < ‖w‖ ∧ ‖w‖ < 1} := by
  let A : Set ℂ := {w : ℂ | ‖q‖ / ∏ k ∈ Finset.univ.erase j, ‖a k‖ < ‖w‖ ∧ ‖w‖ < 1}
  have hs1 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := norm_cpow_half_lt_one hq1
  have hP_pos : 0 < ∏ k ∈ Finset.univ.erase j, ‖a k‖ :=
    Finset.prod_pos fun k hk ↦ norm_pos_iff.mpr (ha k hk).1
  have hP_ne : (∏ k ∈ Finset.univ.erase j, a k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ (ha k hk).1
  have hw_ne : ∀ w ∈ A, w ≠ 0 := fun w hw ↦
    norm_ne_zero_iff.mp (lt_trans (div_pos (norm_pos_iff.mpr hq0) hP_pos) hw.1).ne'
  have hprod_eq : ∀ w : ℂ, ∏ i : Fin 4, Function.update a j w i =
      w * ∏ k ∈ Finset.univ.erase j, a k := fun w ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) w a
  have hprod_diff : DifferentiableOn ℂ (fun w ↦ ∏ i : Fin 4, Function.update a j w i) A := by
    simp only [hprod_eq]; exact differentiableOn_id.mul (differentiableOn_const _)
  have hprod_ne : ∀ w ∈ A, (∏ i : Fin 4, Function.update a j w i) ≠ 0 := fun w hw ↦ by
    rw [hprod_eq]; exact mul_ne_zero (hw_ne w hw) hP_ne
  rw [show (fun w ↦ trigBetaDesingRHS q (Function.update a j w) u) =
      fun w ↦ (-(∏ i : Fin 4, Function.update a j w i) / (q ^ (1 / 2 : ℂ))) ^
          (-(∑ i : Fin 4, u i)).toNat *
        (TauCeti.qPochhammerInf
            ((q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs *
              ∏ i : Fin 4, Function.update a j w i) q /
          TauCeti.qPochhammerInf
            (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i).natAbs /
              ∏ i : Fin 4, Function.update a j w i) q) *
        ∏ i : Fin 4, ∏ k ∈ Finset.Ioi i,
          trigBetaFactor q (u i + u k) (Function.update a j w i * Function.update a j w k) from
    funext fun w ↦ trigBetaDesingRHS_def q (Function.update a j w) u]
  refine (((hprod_diff.neg.div_const _).pow _).mul (DifferentiableOn.div
    ((TauCeti.differentiable_qPochhammerInf_left hq1).differentiableOn.comp
      ((differentiableOn_const _).mul hprod_diff) (Set.mapsTo_univ _ _))
    ((TauCeti.differentiable_qPochhammerInf_left hq1).differentiableOn.comp
      ((differentiableOn_const _).div hprod_diff hprod_ne) (Set.mapsTo_univ _ _))
    fun w hw ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by
      dsimp only [Pi.div_apply]
      rw [hprod_eq, norm_div, norm_mul, norm_pow, norm_mul, norm_prod]
      exact (div_lt_one (mul_pos (norm_pos_iff.mpr (hw_ne w hw)) hP_pos)).mpr
        ((mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (norm_nonneg _) hs1.le)).trans_lt ((div_lt_iff₀ hP_pos).mp hw.1))))).mul ?_
  refine differentiableOn_finsetProd Finset.univ fun i _ ↦
    differentiableOn_finsetProd (Finset.Ioi i) fun k hk ↦ ?_
  have hik : i ≠ k := (Finset.mem_Ioi.mp hk).ne
  by_cases hij : i = j
  · subst hij
    have hkm : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    simp only [Function.update_self, Function.update_of_ne hik.symm]
    exact (differentiableOn_trigBetaFactor hq1 (u i + u k)).comp
      (differentiableOn_id.mul_const (a k)) fun w hw ↦
        ⟨mul_ne_zero (hw_ne w hw) (ha k hkm).1, by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg w) (ha k hkm).2.le).trans_lt hw.2⟩
  · by_cases hkj : k = j
    · subst hkj
      have him : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      simp only [Function.update_self, Function.update_of_ne hij]
      exact (differentiableOn_trigBetaFactor hq1 (u i + u k)).comp
        (differentiableOn_id.const_mul (a i)) fun w hw ↦
          ⟨mul_ne_zero (ha i him).1 (hw_ne w hw), by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) hw.2.le).trans_lt (ha i him).2⟩
    · simp only [Function.update_of_ne hij, Function.update_of_ne hkj]
      exact differentiableOn_const _

private lemma exists_ball_avoiding_countable (z : ℂ) {δ : ℝ} (hδ : 0 < δ) {S : Set ℂ}
    (hS : S.Countable) : ∃ w ∈ Metric.ball z δ, w ∉ S := by
  have hun : ¬ (Metric.ball z δ).Countable := by
    intro hc
    have : Countable (Metric.ball z δ) := hc.to_subtype
    let f : Set.Ioo (0 : ℝ) δ → Metric.ball z δ := fun t ↦
      ⟨z + (t.val : ℂ), by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg t.property.1.le]; exact t.property.2⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext <|
      Complex.ofReal_injective (add_left_cancel (congrArg Subtype.val h))
    have hIoo_c : (Set.Ioo (0 : ℝ) δ).Countable := Set.countable_coe_iff.mp hf_inj.countable
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hδ,
      ← Cardinal.mk_real] at hIoo_c
    exact Cardinal.not_countable_real (by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ]; exact hIoo_c)
  by_contra h; push Not at h; exact hun (hS.mono h)

/-- Lifting an identity `trigBetaLHS = trigBetaDesingRHS` from generic parameter tuples
(avoiding all half-integer $q$-resonances $a_j / a_k = (q^{1/2})^n$ and $a_j a_k = (q^{1/2})^n$)
to the entire balanced open parameter domain by continuity and density. -/
theorem trigBetaLHS_eq_desingRHS_of_generic {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (u : Fin 4 → ℤ)
    (hgen : ∀ a : Fin 4 → ℂ,
      (∀ j : Fin 4, ‖a j‖ < 1) → (∀ j : Fin 4, a j ≠ 0) → ‖q‖ < ‖∏ j : Fin 4, a j‖ →
      (∀ j k : Fin 4, j ≠ k → ∀ n : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ n) →
      (∀ j k : Fin 4, ∀ n : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ n) →
      trigBetaLHS q a u = trigBetaDesingRHS q a u)
    {a : Fin 4 → ℂ} (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) :
    trigBetaLHS q a u = trigBetaDesingRHS q a u := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  let U : Set (Fin 4 → ℂ) :=
    {b | (∀ j : Fin 4, ‖b j‖ < 1) ∧ (∀ j : Fin 4, b j ≠ 0) ∧ ‖q‖ < ‖∏ j : Fin 4, b j‖}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {b : Fin 4 → ℂ | ∀ j : Fin 4, ‖b j‖ < 1} := by
      rw [show {b : Fin 4 → ℂ | ∀ j : Fin 4, ‖b j‖ < 1} =
          ⋂ j : Fin 4, {b : Fin 4 → ℂ | ‖b j‖ < 1} by ext b; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j).norm continuous_const
    have h2 : IsOpen {b : Fin 4 → ℂ | ∀ j : Fin 4, b j ≠ 0} := by
      rw [show {b : Fin 4 → ℂ | ∀ j : Fin 4, b j ≠ 0} =
          ⋂ j : Fin 4, {b : Fin 4 → ℂ | b j ≠ 0} by ext b; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (continuous_apply j)
    have h3 : IsOpen {b : Fin 4 → ℂ | ‖q‖ < ‖∏ j : Fin 4, b j‖} :=
      isOpen_lt continuous_const
        (continuous_finsetProd Finset.univ fun j _ ↦ continuous_apply j).norm
    rw [show U = {b | ∀ j : Fin 4, ‖b j‖ < 1} ∩ ({b | ∀ j : Fin 4, b j ≠ 0} ∩
        {b | ‖q‖ < ‖∏ j : Fin 4, b j‖}) by ext b; simp [U]]
    exact h1.inter (h2.inter h3)
  let G : Set (Fin 4 → ℂ) :=
    {b | b ∈ U ∧
      (∀ j k : Fin 4, j ≠ k → ∀ n : ℤ, b j / b k ≠ s ^ n) ∧
      (∀ j k : Fin 4, ∀ n : ℤ, b j * b k ≠ s ^ n)}
  have hsq_count : ({w : ℂ | ∃ n : ℤ, w * w = s ^ n}).Countable := by
    rw [show {w : ℂ | ∃ n : ℤ, w * w = s ^ n} = ⋃ n : ℤ, {w : ℂ | w * w = s ^ n} by ext w; simp]
    refine Set.countable_iUnion fun n ↦ ?_
    set r : ℂ := (s ^ n) ^ (1 / 2 : ℂ)
    exact ((Set.finite_singleton (-r)).insert r).countable.mono fun w hw ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, hw, cpow_half_sq_nat] : w ^ 2 = r ^ 2)
  have hmem_clos : a ∈ closure G := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball_U⟩ := Metric.isOpen_iff.mp hU_open a ⟨ha, ha0, hbal⟩
    let δ : ℝ := min ε δ₀
    have hδ : 0 < δ := lt_min hε hδ₀
    have avoid_step : ∀ (prev : Finset ℂ) (z : ℂ),
        ∃ w ∈ Metric.ball z δ, w ≠ 0 ∧ (∀ n : ℤ, w * w ≠ s ^ n) ∧
          (∀ c ∈ prev, ∀ n : ℤ, w / c ≠ s ^ n ∧ c / w ≠ s ^ n ∧ w * c ≠ s ^ n) := by
      intro prev z
      let bad : Set ℂ := {0} ∪ {w : ℂ | ∃ n : ℤ, w * w = s ^ n} ∪
        (⋃ c ∈ prev, ⋃ n : ℤ, ({c * s ^ n, c / s ^ n, s ^ n / c} : Set ℂ))
      have hbad_c : bad.Countable :=
        ((Set.countable_singleton 0).union hsq_count).union <|
          prev.countable_toSet.biUnion fun _ _ ↦ Set.countable_iUnion fun _ ↦
            (((Set.finite_singleton _).insert _).insert _).countable
      obtain ⟨w, hw_ball, hw_nbad⟩ := exists_ball_avoiding_countable z hδ hbad_c
      have hw0 : w ≠ 0 := fun h ↦ hw_nbad (Or.inl (Or.inl h))
      refine ⟨w, hw_ball, hw0, fun n hn ↦ hw_nbad (Or.inl (Or.inr ⟨n, hn⟩)), fun c hc n ↦ ?_⟩
      have hnc : w ∉ ({c * s ^ n, c / s ^ n, s ^ n / c} : Set ℂ) :=
        fun h ↦ hw_nbad (Or.inr (Set.mem_biUnion hc (Set.mem_iUnion.mpr ⟨n, h⟩)))
      refine ⟨fun h ↦ hnc (Or.inl ?_), fun h ↦ hnc (Or.inr (Or.inl ?_)),
        fun h ↦ hnc (Or.inr (Or.inr ?_))⟩
      · by_cases hc0 : c = 0
        · exfalso; rw [hc0, div_zero] at h; exact zpow_ne_zero _ hs0 h.symm
        · rw [mul_comm]; exact (div_eq_iff hc0).mp h
      · exact (eq_div_iff (zpow_ne_zero _ hs0)).mpr
          (by rw [mul_comm]; exact ((div_eq_iff hw0).mp h).symm)
      · by_cases hc0 : c = 0
        · exfalso; rw [hc0, mul_zero] at h; exact zpow_ne_zero _ hs0 h.symm
        · exact (eq_div_iff hc0).mpr h
    obtain ⟨b0, hb0_ball, _, hb0_sq, _⟩ := avoid_step ∅ (a 0)
    obtain ⟨b1, hb1_ball, _, hb1_sq, hb1_prev⟩ := avoid_step {b0} (a 1)
    obtain ⟨b2, hb2_ball, _, hb2_sq, hb2_prev⟩ := avoid_step {b0, b1} (a 2)
    obtain ⟨b3, hb3_ball, _, hb3_sq, hb3_prev⟩ := avoid_step {b0, b1, b2} (a 3)
    let b : Fin 4 → ℂ := ![b0, b1, b2, b3]
    have hdist_lt : dist a b < δ := (dist_pi_lt_iff hδ).mpr fun j ↦ by
      fin_cases j <;> simpa [b, dist_comm] using ‹_›
    have hpair : ∀ {i j : Fin 4}, i < j → ∀ n : ℤ,
        b j / b i ≠ s ^ n ∧ b i / b j ≠ s ^ n ∧ b j * b i ≠ s ^ n := by
      intro i j hij n
      fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;>
        first | omega | dsimp only [b]
      · exact hb1_prev b0 (by simp) n
      · exact hb2_prev b0 (by simp) n
      · exact hb3_prev b0 (by simp) n
      · exact hb2_prev b1 (by simp) n
      · exact hb3_prev b1 (by simp) n
      · exact hb3_prev b2 (by simp) n
    have hsq : ∀ j : Fin 4, ∀ n : ℤ, b j * b j ≠ s ^ n := by
      intro j n
      fin_cases j
      · exact hb0_sq n
      · exact hb1_sq n
      · exact hb2_sq n
      · exact hb3_sq n
    have hb_U : b ∈ U := hball_U (by
      rw [Metric.mem_ball, dist_comm]; exact hdist_lt.trans_le (min_le_right _ _))
    refine ⟨b, ⟨hb_U, fun j k hjk n ↦ ?_, fun j k n ↦ ?_⟩, hdist_lt.trans_le (min_le_left _ _)⟩
    · rcases lt_or_gt_of_ne hjk with h | h
      · exact (hpair h n).2.1
      · exact (hpair h n).1
    · rcases lt_trichotomy j k with h | rfl | h
      · rw [mul_comm]; exact (hpair h n).2.2
      · exact hsq j n
      · exact (hpair h n).2.2
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem_clos
  have hL_tend := ((continuousOn_trigBetaLHS hq0 hq1 u).continuousAt
    (hU_open.mem_nhds ⟨ha, ha0, hbal⟩)).tendsto.comp hseq_tend
  have hR_tend := ((continuousOn_trigBetaDesingRHS hq1 u).continuousAt
    (hU_open.mem_nhds ⟨ha, ha0, hbal⟩)).tendsto.comp hseq_tend
  exact tendsto_nhds_unique (hL_tend.congr fun n ↦
    let hn := hseq_mem n; hgen (seq n) hn.1.1 hn.1.2.1 hn.1.2.2 hn.2.1 hn.2.2) hR_tend

end ContinuityHolomorphyAndLift

end QCalculus
