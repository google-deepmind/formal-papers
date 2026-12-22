/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.Basic
public import PaperLib.Analysis.VariableExponent.LogHolder

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Maximal Operator Boundedness on Globally Log-Hölder Variable Lebesgue Spaces

This file establishes the Cruz-Uribe–Fiorenza–Neugebauer (2003) / Diening (2004) boundedness
theorem for the uncentered Hardy–Littlewood maximal operator on variable exponent Lebesgue spaces
$L^{p(\cdot)}(\mathbb{R}^d)$ with globally log-Hölder continuous exponents
$p \in \mathscr{P}(\mathbb{R}^d) \cap LH(\mathbb{R}^d)$, together with closure of
$LH(\mathbb{R}^d)$ under Hölder conjugation and corollaries for the Dalmasso–Scotto Gaussian
exponent class $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$:

- **Log-Hölder conjugate closure**: `IsLocalLogHolder.conjExponent`,
  `IsLogHolderAtInf.conjExponent`, and `IsLogHolder.conjExponent`.
- **Cruz-Uribe–Fiorenza–Neugebauer / Diening maximal theorem**: `IsLogHolder.memClassB` and
  `IsLogHolder.memClassB_conjExponent`.
- **Gaussian decay maximal corollaries**: `MemPGammaInf.isLogHolder`,
  `MemPGammaInf.memClassB_of_isLocalLogHolder`, and
  `MemPGammaInf.memClassB_conjExponent_of_isLocalLogHolder`.

## Main declarations

- `MeasureTheory.VariableLebesgue.IsLocalLogHolder.conjExponent`
- `MeasureTheory.VariableLebesgue.IsLogHolderAtInf.conjExponent`
- `MeasureTheory.VariableLebesgue.IsLogHolder.conjExponent`
- `MeasureTheory.VariableLebesgue.IsLogHolder.memClassB`
- `MeasureTheory.VariableLebesgue.IsLogHolder.memClassB_conjExponent`
- `MeasureTheory.VariableLebesgue.MemPGammaInf.isLogHolder`
- `MeasureTheory.VariableLebesgue.MemPGammaInf.memClassB_of_isLocalLogHolder`
- `MeasureTheory.VariableLebesgue.MemPGammaInf.memClassB_conjExponent_of_isLocalLogHolder`

## References

- D. Cruz-Uribe, A. Fiorenza, and C. J. Neugebauer, *The maximal function on variable $L^p$
  spaces*, Ann. Acad. Sci. Fenn. Math. 28 (2003), no. 1, 223–238.
- L. Diening, *Maximal function on generalized Lebesgue spaces $L^{p(\cdot)}$*, Math. Inequal.
  Appl. 7 (2004), no. 2, 245–253.
- E. Dalmasso and R. Scotto, *Riesz potentials on variable Lebesgue spaces with Gaussian
  measure*, Integral Transforms Spec. Funct. 28 (2017), no. 5, 403–414.
* Eduard Navas, Ebner Pineda, Wilfredo O. Urbina, *Boundedness of the Gaussian Riesz Potentials
  on Gaussian variable Lebesgue spaces*, arXiv:2208.11864 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Log-Hölder closure under conjugate exponents -/

section ConjugateLogHolder

private lemma expInfUniv_le_of_isLogHolderAtInf {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP0 p)
    {pInf C₂ : ℝ} (hC₂ : 0 < C₂)
    (hbd : ∀ x : EuclideanSpace ℝ (Fin d), |p x - pInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖)) :
    expInfUniv p ≤ pInf := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := expInfUniv p - pInf
  have hδ : 0 < δ := sub_pos.mpr hlt
  let R : ℝ := Real.exp (C₂ / δ) + 1
  have hR_pos : 0 < R := by positivity
  let i0 : Fin d := ⟨0, hd⟩
  let x0 : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single i0 1
  have hx0_norm : ‖x0‖ = R := by
    simp [x0, norm_smul, Real.norm_of_nonneg hR_pos.le]
  have hlog_gt : C₂ / δ < Real.log (Real.exp 1 + ‖x0‖) := by
    rw [hx0_norm]
    have hexp_lt : Real.exp (C₂ / δ) < Real.exp 1 + R := by
      dsimp only [R]; linarith [Real.exp_pos 1]
    calc C₂ / δ = Real.log (Real.exp (C₂ / δ)) := (Real.log_exp _).symm
      _ < Real.log (Real.exp 1 + R) := Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖x0‖) := (div_pos hC₂ hδ).trans hlog_gt
  have hdiv_lt : C₂ / Real.log (Real.exp 1 + ‖x0‖) < δ := by
    rw [div_lt_iff₀ hlog_pos]
    have hmul := (div_lt_iff₀ hδ).mp hlog_gt
    linarith
  have hpx0 : expInfUniv p ≤ p x0 := hp.expInfUniv_le x0
  have habs : δ ≤ |p x0 - pInf| := by
    dsimp only [δ]; linarith [le_abs_self (p x0 - pInf)]
  linarith [hbd x0]

/-- Local log-Hölder continuity $LH_0(E)$ is preserved under pointwise Hölder conjugation when
$p \in \mathscr{P}(\mathbb{R}^d)$. -/
theorem IsLocalLogHolder.conjExponent {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP p) (hloc : IsLocalLogHolder E p) :
    IsLocalLogHolder E (VariableLebesgue.conjExponent p) := by
  obtain ⟨C₁, hC₁, hbd⟩ := hloc
  let m : ℝ := expInfUniv p
  have hm_gt1 : 1 < m := hp.2.1
  have hm_sub : 0 < m - 1 := sub_pos.mpr hm_gt1
  refine ⟨C₁ / (m - 1) ^ 2, by positivity, fun x hx y hy ↦ ?_⟩
  have hpx : 0 < p x - 1 := sub_pos.mpr (hp.one_lt x)
  have hpy : 0 < p y - 1 := sub_pos.mpr (hp.one_lt y)
  have hmx : m - 1 ≤ p x - 1 := sub_le_sub_right (hp.memP1.memP0.expInfUniv_le x) 1
  have hmy : m - 1 ≤ p y - 1 := sub_le_sub_right (hp.memP1.memP0.expInfUniv_le y) 1
  have hdiff : VariableLebesgue.conjExponent p x - VariableLebesgue.conjExponent p y =
      (p y - p x) / ((p x - 1) * (p y - 1)) := by
    rw [conjExponent_apply, conjExponent_apply]
    field_simp [hpx.ne', hpy.ne']
    ring
  rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hpx hpy)]
  have hden : (m - 1) ^ 2 ≤ (p x - 1) * (p y - 1) := by nlinarith
  calc |p x - p y| / ((p x - 1) * (p y - 1))
      ≤ |p x - p y| / (m - 1) ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm_sub) hden
    _ ≤ (C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖)) / (m - 1) ^ 2 :=
        div_le_div_of_nonneg_right (hbd x hx y hy) (sq_nonneg _)
    _ = (C₁ / (m - 1) ^ 2) / Real.log (Real.exp 1 + 1 / ‖x - y‖) := by ring

/-- Log-Hölder decay at infinity $LH_\infty(\mathbb{R}^d)$ is preserved under pointwise Hölder
conjugation when $p \in \mathscr{P}(\mathbb{R}^d)$. -/
theorem IsLogHolderAtInf.conjExponent {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hinf : IsLogHolderAtInf Set.univ p) :
    IsLogHolderAtInf Set.univ (VariableLebesgue.conjExponent p) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨VariableLebesgue.conjExponent p 0, 1, zero_lt_one, fun x _ ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp
  · obtain ⟨pInf, C₂, hC₂, hbd⟩ := hinf
    have hm_le_inf : expInfUniv p ≤ pInf :=
      expInfUniv_le_of_isLogHolderAtInf hd hp.memP1.memP0 hC₂ fun x ↦ hbd x (mem_univ x)
    have hpInf_gt1 : 1 < pInf := hp.2.1.trans_le hm_le_inf
    have hpInf_sub : 0 < pInf - 1 := sub_pos.mpr hpInf_gt1
    have hm_sub : 0 < expInfUniv p - 1 := sub_pos.mpr hp.2.1
    let C₂' : ℝ := C₂ / ((expInfUniv p - 1) * (pInf - 1))
    refine ⟨pInf / (pInf - 1), C₂', by positivity, fun x _ ↦ ?_⟩
    have hpx : 0 < p x - 1 := sub_pos.mpr (hp.one_lt x)
    have hmx : expInfUniv p - 1 ≤ p x - 1 := sub_le_sub_right (hp.memP1.memP0.expInfUniv_le x) 1
    have hdiff : VariableLebesgue.conjExponent p x - pInf / (pInf - 1) =
        (pInf - p x) / ((p x - 1) * (pInf - 1)) := by
      rw [conjExponent_apply]
      field_simp [hpx.ne', hpInf_sub.ne']
      ring
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hpx hpInf_sub)]
    have hden : (expInfUniv p - 1) * (pInf - 1) ≤ (p x - 1) * (pInf - 1) := by nlinarith
    calc |p x - pInf| / ((p x - 1) * (pInf - 1))
        ≤ |p x - pInf| / ((expInfUniv p - 1) * (pInf - 1)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hm_sub hpInf_sub) hden
      _ ≤ (C₂ / Real.log (Real.exp 1 + ‖x‖)) / ((expInfUniv p - 1) * (pInf - 1)) :=
          div_le_div_of_nonneg_right (hbd x (mem_univ x)) (mul_pos hm_sub hpInf_sub).le
      _ = C₂' / Real.log (Real.exp 1 + ‖x‖) := by dsimp only [C₂']; ring

/-- Global log-Hölder continuity $LH(\mathbb{R}^d)$ is preserved under pointwise Hölder
conjugation when $p \in \mathscr{P}(\mathbb{R}^d)$. -/
theorem IsLogHolder.conjExponent {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hLH : IsLogHolder Set.univ p) :
    IsLogHolder Set.univ (VariableLebesgue.conjExponent p) :=
  ⟨hLH.1.conjExponent hp, hLH.2.conjExponent hp⟩

end ConjugateLogHolder

/-! ### Modular tail and peak estimates for `IsLogHolder.memClassB` -/

section MaximalLogHolderProof

private lemma one_le_log_exp_add_nonneg {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ Real.log (Real.exp 1 + r) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + r) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hr)

private lemma integrable_exp_add_norm_rpow_neg {d : ℕ} {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (Real.exp 1 + ‖y‖) ^ (-r)) volume := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    simpa [finrank_euclideanSpace] using hr
  refine (integrable_one_add_norm (μ := volume) hfin).mono'
    (((continuous_const.add continuous_norm).rpow_const
      (fun y ↦ Or.inl (by change Real.exp 1 + ‖y‖ ≠ 0; positivity))).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have he : 1 + ‖y‖ ≤ Real.exp 1 + ‖y‖ := by linarith [Real.one_le_exp zero_le_one]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [Real.exp_pos 1, norm_nonneg y]) _)]
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h1) he (by linarith)

private lemma lintegral_exp_add_norm_rpow_neg_lt_top {d : ℕ} {r : ℝ} (hr : (d : ℝ) < r) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((Real.exp 1 + ‖y‖) ^ (-r)) < ⊤ := by
  have hint := integrable_exp_add_norm_rpow_neg hr
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y ↦ Real.rpow_nonneg (by linarith [Real.exp_pos 1, norm_nonneg y]) _)]
  exact ENNReal.ofReal_lt_top

private lemma measurable_tail_ennreal {d : ℕ} (N ρMin : ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin)) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_const.add (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).measurable.pow_const
      (-N)).pow_const ρMin)

private lemma lintegral_rpow_le_of_le_one {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) {pInf C₂ N : ℝ} (hpInf : 0 ≤ pInf) (hC₂ : 0 < C₂) (hN : 0 < N)
    (hdecay : ∀ y : EuclideanSpace ℝ (Fin d), |p y - pInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg1 : ∀ y, g y ≤ 1) :
    ∫⁻ y, g y ^ p y ≤
      ENNReal.ofReal (Real.exp (C₂ * N)) * (∫⁻ y, g y ^ pInf) +
        ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := by
  have hpMin : 0 < expInfUniv p := zero_lt_one.trans hp.2.1
  calc ∫⁻ y, g y ^ p y
      ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (C₂ * N)) * g y ^ pInf +
          ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p)) := by
        refine lintegral_mono fun y ↦ ?_
        have hgy_ne_top : g y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 y)
        have hgy_toReal_le1 : (g y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 y)
        have hpt := rpow_le_exp_mul_rpow_add_tail hC₂.le hN hpMin
          (hp.memP1.memP0.expInfUniv_le y) ENNReal.toReal_nonneg hgy_toReal_le1 (hdecay y)
        calc g y ^ p y
            = ENNReal.ofReal ((g y).toReal ^ p y) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hp.memP1.memP0.pos y).le,
                ENNReal.ofReal_toReal hgy_ne_top]
          _ ≤ ENNReal.ofReal (Real.exp (C₂ * N) * (g y).toReal ^ pInf +
                ((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := ENNReal.ofReal_le_ofReal hpt
          _ = ENNReal.ofReal (Real.exp (C₂ * N)) * g y ^ pInf +
                ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := by
              rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le
                  (Real.rpow_nonneg ENNReal.toReal_nonneg _))
                  (Real.rpow_nonneg (Real.rpow_nonneg
                    (by linarith [Real.exp_pos 1, norm_nonneg y]) _) _),
                ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpInf,
                ENNReal.ofReal_toReal hgy_ne_top]
    _ = ENNReal.ofReal (Real.exp (C₂ * N)) * (∫⁻ y, g y ^ pInf) +
          ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := by
        rw [lintegral_add_right _ (measurable_tail_ennreal (d := d) N (expInfUniv p)),
          lintegral_const_mul' (ENNReal.ofReal (Real.exp (C₂ * N))) (fun y ↦ g y ^ pInf)
            ENNReal.ofReal_ne_top]

private lemma lintegral_rpow_expInf_le_of_le_one {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) {pInf C₂ N : ℝ} (hpInf : expInfUniv p ≤ pInf) (hC₂ : 0 < C₂) (hN : 0 < N)
    (hdecay : ∀ y : EuclideanSpace ℝ (Fin d), |p y - pInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg1 : ∀ y, g y ≤ 1) :
    ∫⁻ y, g y ^ pInf ≤
      ENNReal.ofReal (Real.exp (C₂ * N)) * (∫⁻ y, g y ^ p y) +
        ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := by
  have hpMin : 0 < expInfUniv p := zero_lt_one.trans hp.2.1
  have hpInf_nn : 0 ≤ pInf := hpMin.le.trans hpInf
  calc ∫⁻ y, g y ^ pInf
      ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (C₂ * N)) * g y ^ p y +
          ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p)) := by
        refine lintegral_mono fun y ↦ ?_
        have hgy_ne_top : g y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 y)
        have hgy_toReal_le1 : (g y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 y)
        have hpt := rpow_expInf_le_exp_mul_rpow_add_tail hC₂.le hN hpMin hpInf
          ENNReal.toReal_nonneg hgy_toReal_le1 (hdecay y)
        calc g y ^ pInf
            = ENNReal.ofReal ((g y).toReal ^ pInf) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpInf_nn,
                ENNReal.ofReal_toReal hgy_ne_top]
          _ ≤ ENNReal.ofReal (Real.exp (C₂ * N) * (g y).toReal ^ p y +
                ((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := ENNReal.ofReal_le_ofReal hpt
          _ = ENNReal.ofReal (Real.exp (C₂ * N)) * g y ^ p y +
                ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := by
              rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le
                  (Real.rpow_nonneg ENNReal.toReal_nonneg _))
                  (Real.rpow_nonneg (Real.rpow_nonneg
                    (by linarith [Real.exp_pos 1, norm_nonneg y]) _) _),
                ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                  (hp.memP1.memP0.pos y).le,
                ENNReal.ofReal_toReal hgy_ne_top]
    _ = ENNReal.ofReal (Real.exp (C₂ * N)) * (∫⁻ y, g y ^ p y) +
          ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) := by
        rw [lintegral_add_right _ (measurable_tail_ennreal (d := d) N (expInfUniv p)),
          lintegral_const_mul' (ENNReal.ofReal (Real.exp (C₂ * N))) (fun y ↦ g y ^ p y)
            ENNReal.ofReal_ne_top]

private lemma exists_tail_bound_of_le_one {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP p) (hinf : IsLogHolderAtInf Set.univ p) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
        (∀ y, g y ≤ 1) → varModularENNReal p Set.univ g ≤ 1 →
        varModularENNReal p Set.univ (hardyLittlewoodMaximalENNReal g) ≤ ENNReal.ofReal C_tail := by
  obtain ⟨pInf, C₂, hC₂, hdecay⟩ := hinf
  have hpMin : 0 < expInfUniv p := zero_lt_one.trans hp.2.1
  have hpInf_ge : expInfUniv p ≤ pInf :=
    expInfUniv_le_of_isLogHolderAtInf hd hp.memP1.memP0 hC₂ fun x ↦ hdecay x (mem_univ x)
  have hpInf_gt1 : 1 < pInf := hp.2.1.trans_le hpInf_ge
  let N : ℝ := ((d : ℝ) + 1) / expInfUniv p
  have hN : 0 < N := by positivity
  have htail_eq :
      (∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((Real.exp 1 + ‖y‖) ^ (-((d : ℝ) + 1))) := by
    refine lintegral_congr fun y ↦ ?_
    congr 1
    rw [← Real.rpow_mul (by linarith [Real.exp_pos 1, norm_nonneg y])]
    congr 1
    dsimp only [N]
    field_simp [hpMin.ne']
  have htail_lt_top :
      (∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p)) < ⊤ := by
    rw [htail_eq]
    exact lintegral_exp_add_norm_rpow_neg_lt_top (by linarith)
  let T : ℝ :=
    (∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p)).toReal
  have hT_eq : ENNReal.ofReal T =
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (((Real.exp 1 + ‖y‖) ^ (-N)) ^ expInfUniv p) :=
    ENNReal.ofReal_toReal htail_lt_top.ne
  have hT_nn : 0 ≤ T := ENNReal.toReal_nonneg
  obtain ⟨K_inf, hK_inf, hstrong_inf⟩ :=
    lintegral_hardyLittlewoodMaximalENNReal_rpow_le (n := d) hpInf_gt1
  let E₂ : ℝ := Real.exp (C₂ * N)
  let C_tail : ℝ := E₂ * (K_inf * (E₂ + T)) + T + 1
  refine ⟨C_tail, by positivity, fun g hg1 hg_mod ↦ ?_⟩
  rw [varModularENNReal_def, Measure.restrict_univ] at hg_mod ⊢
  have hMg1 : ∀ x, hardyLittlewoodMaximalENNReal g x ≤ 1 :=
    hardyLittlewoodMaximalENNReal_le_const hg1
  have h1 := lintegral_rpow_le_of_le_one hp (zero_le_one.trans hpInf_gt1.le) hC₂ hN
    (fun y ↦ hdecay y (mem_univ y)) hMg1
  have h2 := lintegral_rpow_expInf_le_of_le_one hp hpInf_ge hC₂ hN
    (fun y ↦ hdecay y (mem_univ y)) hg1
  rw [← hT_eq] at h1 h2
  have hstep2 : ∫⁻ y, g y ^ pInf ≤ ENNReal.ofReal E₂ * 1 + ENNReal.ofReal T :=
    h2.trans (add_le_add_left (mul_le_mul_right hg_mod _) _)
  calc ∫⁻ x, hardyLittlewoodMaximalENNReal g x ^ p x
      ≤ ENNReal.ofReal E₂ * (∫⁻ x, hardyLittlewoodMaximalENNReal g x ^ pInf) +
          ENNReal.ofReal T := h1
    _ ≤ ENNReal.ofReal E₂ * (ENNReal.ofReal K_inf * ∫⁻ y, g y ^ pInf) +
          ENNReal.ofReal T :=
        add_le_add_left (mul_le_mul_right (hstrong_inf g) _) _
    _ ≤ ENNReal.ofReal E₂ * (ENNReal.ofReal K_inf * (ENNReal.ofReal E₂ * 1 + ENNReal.ofReal T)) +
          ENNReal.ofReal T :=
        add_le_add_left (mul_le_mul_right (mul_le_mul_right hstep2 _) _) _
    _ ≤ ENNReal.ofReal C_tail := by
        rw [mul_one, ← ENNReal.ofReal_add (Real.exp_pos _).le hT_nn,
          ← ENNReal.ofReal_mul hK_inf.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) hT_nn]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [C_tail]; linarith)

private lemma sub_expInf_mul_neg_log_volume_le {d : ℕ} (hd : 0 < d)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hloc : IsLocalLogHolder Set.univ q) :
    ∃ M_loc : ℝ, 0 ≤ M_loc ∧
      ∀ (Q : AxisCube d), Q.volume < 1 → ∀ x ∈ Q.toSet,
        (q x - expInf q Q.toSet) * (-Real.log Q.volume) ≤ M_loc := by
  obtain ⟨C₁, hC₁, hbd⟩ := hloc
  let c_d : ℝ := max 1 (Real.sqrt d)
  have hc_ge1 : 1 ≤ c_d := le_max_left _ _
  have hc_pos : 0 < c_d := zero_lt_one.trans_le hc_ge1
  have hlogc_nn : 0 ≤ Real.log c_d := Real.log_nonneg hc_ge1
  let M_loc : ℝ := (d : ℝ) * C₁ * (1 + Real.log c_d)
  have hM_loc_nn : 0 ≤ M_loc := by dsimp only [M_loc]; positivity
  refine ⟨M_loc, hM_loc_nn, fun Q hvol x hxQ ↦ ?_⟩
  have hside_lt1 : Q.sideLength < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ Q.volume := by
      rw [Q.volume_def]
      exact one_le_pow₀ hge
    linarith
  have hlog_side_neg : Real.log Q.sideLength < 0 := Real.log_neg Q.sideLength_pos hside_lt1
  have hlog_vol_eq : -Real.log Q.volume = (d : ℝ) * (-Real.log Q.sideLength) := by
    rw [Q.volume_def, Real.log_pow]; ring
  have hlog_vol_pos : 0 < -Real.log Q.volume := by
    rw [hlog_vol_eq]
    exact mul_pos (Nat.cast_pos.mpr hd) (neg_pos.mpr hlog_side_neg)
  have hpt : ∀ y ∈ Q.toSet, (q x - q y) * (-Real.log Q.volume) ≤ M_loc := by
    intro y hyQ
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, zero_mul]; exact hM_loc_nn
    · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hnorm_le : ‖x - y‖ ≤ c_d * Q.sideLength := by
        have htri : ‖x - y‖ ≤ ‖x - Q.center‖ + ‖y - Q.center‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - Q.center) (y - Q.center)
        have hx_c := Q.norm_sub_center_le hxQ
        have hy_c := Q.norm_sub_center_le hyQ
        have hsqrt : Real.sqrt d ≤ c_d := le_max_right _ _
        nlinarith [Q.sideLength_pos]
      let L : ℝ := Real.log (Real.exp 1 + 1 / ‖x - y‖)
      have hL_ge1 : 1 ≤ L := one_le_log_exp_add_nonneg (by positivity)
      have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
      have hside_log_le : -Real.log Q.sideLength ≤ (1 + Real.log c_d) * L := by
        by_cases hsmall : c_d⁻¹ ≤ Q.sideLength
        · have h1 : -Real.log Q.sideLength ≤ Real.log c_d := by
            have := Real.log_le_log (inv_pos.mpr hc_pos) hsmall
            rw [Real.log_inv] at this
            linarith
          nlinarith
        · push Not at hsmall
          have hprod_pos : 0 < c_d⁻¹ * Q.sideLength⁻¹ :=
            mul_pos (inv_pos.mpr hc_pos) (inv_pos.mpr Q.sideLength_pos)
          have hprod_le : c_d⁻¹ * Q.sideLength⁻¹ ≤ Real.exp 1 + 1 / ‖x - y‖ := by
            have hinv : c_d⁻¹ * Q.sideLength⁻¹ ≤ 1 / ‖x - y‖ := by
              rw [one_div, mul_comm, ← mul_inv_rev]
              exact inv_anti₀ hnorm_pos hnorm_le
            linarith [Real.exp_pos 1]
          have hlog_prod : -Real.log c_d + (-Real.log Q.sideLength) ≤ L := by
            have := Real.log_le_log hprod_pos hprod_le
            rw [Real.log_mul (inv_ne_zero hc_pos.ne') (inv_ne_zero Q.sideLength_ne_zero),
              Real.log_inv, Real.log_inv] at this
            linarith
          nlinarith
      have hdiff_le : q x - q y ≤ C₁ / L :=
        (le_abs_self _).trans (hbd x (mem_univ x) y (mem_univ y))
      rw [hlog_vol_eq] at hlog_vol_pos ⊢
      calc (q x - q y) * ((d : ℝ) * (-Real.log Q.sideLength))
          ≤ (C₁ / L) * ((d : ℝ) * ((1 + Real.log c_d) * L)) :=
            mul_le_mul hdiff_le (mul_le_mul_of_nonneg_left hside_log_le (Nat.cast_nonneg d))
              hlog_vol_pos.le (by positivity)
        _ = M_loc := by
            dsimp only [M_loc]
            field_simp [hL_pos.ne']
  rw [← le_div_iff₀ hlog_vol_pos, sub_le_iff_le_add, ← sub_le_iff_le_add', expInf_def]
  refine le_csInf (Q.toSet_nonempty.image q) ?_
  rintro _ ⟨y, hyQ, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlog_vol_pos]
  exact hpt y hyQ

private lemma cubeAverageENNReal_rpow_le_of_one_lt {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP p) (hloc : IsLocalLogHolder Set.univ p) :
    let s : ℝ := (1 + expInfUniv p) / 2
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p y / s
    ∃ A_loc : ℝ, 1 ≤ A_loc ∧
      ∀ h₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
        Measurable h₁ → (∀ y, h₁ y = 0 ∨ 1 ≤ h₁ y) → varModularENNReal p Set.univ h₁ ≤ 1 →
        ∀ (Q : AxisCube d) (x : EuclideanSpace ℝ (Fin d)), x ∈ Q.toSet →
          cubeAverageENNReal Q h₁ ^ p x ≤
            ENNReal.ofReal A_loc * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s := by
  intro s q
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith [hp.2.1]
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hs_lt : s < expInfUniv p := by dsimp only [s]; linarith [hp.2.1]
  have hq : MemP q := hp.div_const hs_pos hs_lt
  have hloc_q : IsLocalLogHolder Set.univ q := by
    obtain ⟨C₁, hC₁, hbd⟩ := hloc
    refine ⟨C₁ / s, by positivity, fun x hx y hy ↦ ?_⟩
    have hdiff : q x - q y = (p x - p y) / s := by dsimp only [q]; ring
    rw [hdiff, abs_div, abs_of_pos hs_pos]
    calc |p x - p y| / s
        ≤ (C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖)) / s :=
          div_le_div_of_nonneg_right (hbd x hx y hy) hs_pos.le
      _ = (C₁ / s) / Real.log (Real.exp 1 + 1 / ‖x - y‖) := by ring
  obtain ⟨M_loc, hM_loc, hsub_log⟩ := sub_expInf_mul_neg_log_volume_le hd hloc_q
  let A_loc : ℝ := Real.exp (M_loc * s)
  have hA_loc : 1 ≤ A_loc := Real.one_le_exp (by positivity)
  refine ⟨A_loc, hA_loc, fun h₁ hh₁_meas hh₁_cases hh₁_mod Q x hxQ ↦ ?_⟩
  rw [varModularENNReal_def, Measure.restrict_univ] at hh₁_mod
  let qMinQ : ℝ := expInf q Q.toSet
  have hqMinQ_gt1 : 1 < qMinQ := hq.2.1.trans_le <| by
    rw [expInfUniv_def, expInf_def]
    refine csInf_le_csInf
      ⟨expInfUniv q, by rintro _ ⟨y, _, rfl⟩; exact hq.memP1.memP0.expInfUniv_le y⟩
      (Q.toSet_nonempty.image q) (fun _ ⟨y, _, hy⟩ ↦ hy ▸ ⟨y, mem_univ y, rfl⟩)
  have hqMinQ_le : qMinQ ≤ q x := hq.memP1.memP0.expInf_le hxQ
  have hpow_le : ∀ y ∈ Q.toSet, h₁ y ^ qMinQ ≤ h₁ y ^ q y := fun y hyQ ↦ by
    rcases hh₁_cases y with hy0 | hy1
    · rw [hy0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hqMinQ_gt1),
        ENNReal.zero_rpow_of_pos (hq.memP1.memP0.pos y)]
    · exact ENNReal.rpow_le_rpow_of_exponent_le hy1 (hq.memP1.memP0.expInf_le hyQ)
  have hjensen : cubeAverageENNReal Q h₁ ^ qMinQ ≤
      hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x :=
    (cubeAverageENNReal_rpow_le Q hqMinQ_gt1.le hh₁_meas.aemeasurable).trans <|
      (cubeAverageENNReal_mono Q hpow_le).trans
        (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal Q hxQ)
  have hpx_eq : p x = q x * s := by dsimp only [q]; exact (div_mul_cancel₀ _ hs_pos.ne').symm
  by_cases havg1 : cubeAverageENNReal Q h₁ ≤ 1
  · have hq_bound : cubeAverageENNReal Q h₁ ^ q x ≤
        hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x :=
      (ENNReal.rpow_le_rpow_of_exponent_ge havg1 hqMinQ_le).trans hjensen
    calc cubeAverageENNReal Q h₁ ^ p x
        = (cubeAverageENNReal Q h₁ ^ q x) ^ s := by rw [hpx_eq, ENNReal.rpow_mul]
      _ ≤ 1 * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s := by
          rw [one_mul]; exact ENNReal.rpow_le_rpow hq_bound hs_pos.le
      _ ≤ ENNReal.ofReal A_loc * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s :=
          mul_le_mul_left (ENNReal.one_le_ofReal.mpr hA_loc) _
  · push Not at havg1
    have hh₁_le_pow : ∀ y, h₁ y ≤ h₁ y ^ p y := fun y ↦ by
      rcases hh₁_cases y with hy0 | hy1
      · simp [hy0]
      · simpa using ENNReal.rpow_le_rpow_of_exponent_le hy1 (hp.memP1.one_le y)
    have hint_le1 : ∫⁻ y in Q.toSet, h₁ y ≤ 1 :=
      ((setLIntegral_le_lintegral Q.toSet h₁).trans (lintegral_mono hh₁_le_pow)).trans hh₁_mod
    have hvol_lt1 : Q.volume < 1 := by
      by_contra hvol_ge1
      push Not at hvol_ge1
      have h1 : cubeAverageENNReal Q h₁ ≤ 1 := by
        rw [cubeAverageENNReal_def]
        calc (ENNReal.ofReal Q.volume)⁻¹ * ∫⁻ y in Q.toSet, h₁ y
            ≤ 1⁻¹ * 1 := mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.one_le_ofReal.mpr hvol_ge1))
              hint_le1
          _ = 1 := by simp
      exact not_le.mpr havg1 h1
    have havg_le_inv : cubeAverageENNReal Q h₁ ≤ (ENNReal.ofReal Q.volume)⁻¹ := by
      rw [cubeAverageENNReal_def]
      simpa using mul_le_mul_right hint_le1 (ENNReal.ofReal Q.volume)⁻¹
    have hdiff_nn : 0 ≤ q x - qMinQ := sub_nonneg.mpr hqMinQ_le
    have hvol_pow_le : ((ENNReal.ofReal Q.volume)⁻¹) ^ (q x - qMinQ) ≤
        ENNReal.ofReal (Real.exp M_loc) := by
      rw [ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_pos Q.volume_pos,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos Q.volume_pos _),
        ← Real.rpow_neg Q.volume_pos.le, neg_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_def_of_pos Q.volume_pos]
      refine Real.exp_le_exp.mpr ?_
      have heq : Real.log Q.volume * (qMinQ - q x) =
          (q x - qMinQ) * (-Real.log Q.volume) := by ring
      rw [heq]
      exact hsub_log Q hvol_lt1 x hxQ
    have hq_bound : cubeAverageENNReal Q h₁ ^ q x ≤
        ENNReal.ofReal (Real.exp M_loc) * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x := by
      have hsplit : q x = qMinQ + (q x - qMinQ) := by ring
      rw [hsplit, ENNReal.rpow_add_of_nonneg _ _ (zero_lt_one.trans hqMinQ_gt1).le hdiff_nn,
        mul_comm]
      exact mul_le_mul'
        ((ENNReal.rpow_le_rpow havg_le_inv hdiff_nn).trans hvol_pow_le) hjensen
    calc cubeAverageENNReal Q h₁ ^ p x
        = (cubeAverageENNReal Q h₁ ^ q x) ^ s := by rw [hpx_eq, ENNReal.rpow_mul]
      _ ≤ (ENNReal.ofReal (Real.exp M_loc) *
            hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x) ^ s :=
          ENNReal.rpow_le_rpow hq_bound hs_pos.le
      _ = ENNReal.ofReal A_loc * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos M_loc), ← Real.exp_mul]

private lemma exists_peak_bound_of_one_le {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP p) (hloc : IsLocalLogHolder Set.univ p) :
    ∃ C_peak : ℝ, 0 < C_peak ∧
      ∀ h₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
        Measurable h₁ → (∀ y, h₁ y = 0 ∨ 1 ≤ h₁ y) → varModularENNReal p Set.univ h₁ ≤ 1 →
        varModularENNReal p Set.univ (hardyLittlewoodMaximalENNReal h₁) ≤
          ENNReal.ofReal C_peak := by
  let s : ℝ := (1 + expInfUniv p) / 2
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p y / s
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith [hp.2.1]
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  obtain ⟨A_loc, hA_loc, hcube⟩ := cubeAverageENNReal_rpow_le_of_one_lt hd hp hloc
  obtain ⟨K_s, hK_s, hstrong_s⟩ := lintegral_hardyLittlewoodMaximalENNReal_rpow_le (n := d) hs_gt1
  refine ⟨A_loc * K_s + 1, by positivity, fun h₁ hh₁_meas hh₁_cases hh₁_mod ↦ ?_⟩
  have hpt : ∀ x, hardyLittlewoodMaximalENNReal h₁ x ^ p x ≤
      ENNReal.ofReal A_loc * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s := by
    intro x
    let B : ℝ≥0∞ :=
      ENNReal.ofReal A_loc * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s
    have hpx_pos : 0 < p x := hp.memP1.memP0.pos x
    have hinv_nn : 0 ≤ (p x)⁻¹ := inv_nonneg.mpr hpx_pos.le
    have hsup : hardyLittlewoodMaximalENNReal h₁ x ≤ B ^ (p x)⁻¹ := by
      rw [hardyLittlewoodMaximalENNReal_def]
      refine iSup₂_le fun Q hxQ ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (hcube h₁ hh₁_meas hh₁_cases hh₁_mod Q x hxQ) hinv_nn
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hpx_pos.ne', ENNReal.rpow_one] at h1
    calc hardyLittlewoodMaximalENNReal h₁ x ^ p x
        ≤ (B ^ (p x)⁻¹) ^ p x := ENNReal.rpow_le_rpow hsup hpx_pos.le
      _ = B := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hpx_pos.ne', ENNReal.rpow_one]
  have hpow_eq : ∀ y, (h₁ y ^ q y) ^ s = h₁ y ^ p y := fun y ↦ by
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp only [q]
    exact div_mul_cancel₀ _ hs_pos.ne'
  rw [varModularENNReal_def, Measure.restrict_univ] at hh₁_mod ⊢
  calc ∫⁻ x, hardyLittlewoodMaximalENNReal h₁ x ^ p x
      ≤ ∫⁻ x, ENNReal.ofReal A_loc * hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A_loc * ∫⁻ x, hardyLittlewoodMaximalENNReal (fun y ↦ h₁ y ^ q y) x ^ s :=
        lintegral_const_mul _ ((measurable_hardyLittlewoodMaximalENNReal _).pow_const s)
    _ ≤ ENNReal.ofReal A_loc * (ENNReal.ofReal K_s * ∫⁻ y, (h₁ y ^ q y) ^ s) :=
        mul_le_mul_right (hstrong_s _) _
    _ ≤ ENNReal.ofReal (A_loc * K_s + 1) := by
        simp_rw [hpow_eq]
        calc ENNReal.ofReal A_loc * (ENNReal.ofReal K_s * ∫⁻ y, h₁ y ^ p y)
            ≤ ENNReal.ofReal A_loc * (ENNReal.ofReal K_s * 1) :=
              mul_le_mul_right (mul_le_mul_right hh₁_mod _) _
          _ = ENNReal.ofReal (A_loc * K_s) := by
              rw [mul_one, ← ENNReal.ofReal_mul (zero_le_one.trans hA_loc)]
          _ ≤ ENNReal.ofReal (A_loc * K_s + 1) := ENNReal.ofReal_le_ofReal (by linarith)

private lemma exists_varModularENNReal_maximal_bound {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemP p) (hLH : IsLogHolder Set.univ p) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
        Measurable h → varModularENNReal p Set.univ h ≤ 1 →
        varModularENNReal p Set.univ (hardyLittlewoodMaximalENNReal h) ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_tail_bound_of_le_one hd hp hLH.2
  obtain ⟨C_peak, hC_peak, hpeak⟩ := exists_peak_bound_of_one_le hd hp hLH.1
  let pMax : ℝ := expSupUniv p
  let C₀ : ℝ := max 1 ((2 : ℝ) ^ pMax * (C_peak + C_tail))
  refine ⟨C₀, le_max_left _ _, fun h hh_meas hh_mod ↦ ?_⟩
  let h₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ if 1 ≤ h y then h y else 0
  let h₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ if h y < 1 then h y else 0
  have hh₁_meas : Measurable h₁ :=
    hh_meas.ite (measurableSet_le measurable_const hh_meas) measurable_const
  have hh₁_cases : ∀ y, h₁ y = 0 ∨ 1 ≤ h₁ y := fun y ↦ by
    dsimp only [h₁]
    by_cases hy : 1 ≤ h y
    · exact Or.inr (by rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hy hnot]; exact hy)
    · exact Or.inl (ite_eq_right_iff.mpr fun hy' ↦ absurd hy' hy)
  have hh₁_le : ∀ y, h₁ y ≤ h y := fun y ↦ by
    dsimp only [h₁]; split_ifs <;> simp
  have hh₂_le : ∀ y, h₂ y ≤ h y := fun y ↦ by
    dsimp only [h₂]; split_ifs <;> simp
  have hh₂_le1 : ∀ y, h₂ y ≤ 1 := fun y ↦ by
    dsimp only [h₂]
    split_ifs with hy
    · exact hy.le
    · exact zero_le_one
  have hh_eq : ∀ y, h y = h₁ y + h₂ y := fun y ↦ by
    dsimp only [h₁, h₂]
    by_cases hy : 1 ≤ h y
    · have hnot : ¬ h y < 1 := not_lt.mpr hy
      simp only [hy, hnot, ↓reduceIte, add_zero]
    · have hlt : h y < 1 := not_le.mp hy
      simp only [hy, hlt, ↓reduceIte, zero_add]
  have hh₁_mod : varModularENNReal p Set.univ h₁ ≤ 1 :=
    (varModularENNReal_mono (fun y ↦ (hp.memP1.memP0.pos y).le) hh₁_le).trans hh_mod
  have hh₂_mod : varModularENNReal p Set.univ h₂ ≤ 1 :=
    (varModularENNReal_mono (fun y ↦ (hp.memP1.memP0.pos y).le) hh₂_le).trans hh_mod
  have hM_sub : ∀ x, hardyLittlewoodMaximalENNReal h x ≤
      hardyLittlewoodMaximalENNReal h₁ x + hardyLittlewoodMaximalENNReal h₂ x := fun x ↦ by
    rw [funext hh_eq]
    exact hardyLittlewoodMaximalENNReal_add_le hh₁_meas.aemeasurable x
  have hrpow_add : ∀ x, hardyLittlewoodMaximalENNReal h x ^ p x ≤
      ENNReal.ofReal ((2 : ℝ) ^ pMax) *
        (hardyLittlewoodMaximalENNReal h₁ x ^ p x + hardyLittlewoodMaximalENNReal h₂ x ^ p x) := by
    intro x
    have hpx_nn : 0 ≤ p x := (hp.memP1.memP0.pos x).le
    set a := hardyLittlewoodMaximalENNReal h₁ x
    set b := hardyLittlewoodMaximalENNReal h₂ x
    have hab_max : a + b ≤ 2 * max a b := by
      calc a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
        _ = 2 * max a b := (two_mul _).symm
    have hmax_pow : max a b ^ p x ≤ a ^ p x + b ^ p x := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact le_add_self
      · rw [max_eq_left hba]; exact le_self_add
    have h2_pow : (2 : ℝ≥0∞) ^ p x ≤ ENNReal.ofReal ((2 : ℝ) ^ pMax) := by
      rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (hp.memP1.memP0.le_expSupUniv x)
    calc hardyLittlewoodMaximalENNReal h x ^ p x
        ≤ (a + b) ^ p x := ENNReal.rpow_le_rpow (hM_sub x) hpx_nn
      _ ≤ (2 * max a b) ^ p x := ENNReal.rpow_le_rpow hab_max hpx_nn
      _ = (2 : ℝ≥0∞) ^ p x * max a b ^ p x := ENNReal.mul_rpow_of_nonneg _ _ hpx_nn
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ pMax) * (a ^ p x + b ^ p x) :=
          mul_le_mul' h2_pow hmax_pow
  rw [varModularENNReal_def, Measure.restrict_univ]
  calc ∫⁻ x, hardyLittlewoodMaximalENNReal h x ^ p x
      ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ pMax) *
          (hardyLittlewoodMaximalENNReal h₁ x ^ p x + hardyLittlewoodMaximalENNReal h₂ x ^ p x) :=
        lintegral_mono hrpow_add
    _ = ENNReal.ofReal ((2 : ℝ) ^ pMax) *
          (varModularENNReal p Set.univ (hardyLittlewoodMaximalENNReal h₁) +
            varModularENNReal p Set.univ (hardyLittlewoodMaximalENNReal h₂)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ ((measurable_hardyLittlewoodMaximalENNReal h₂).pow hp.1),
          varModularENNReal_def, varModularENNReal_def, Measure.restrict_univ]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ pMax) * (ENNReal.ofReal C_peak + ENNReal.ofReal C_tail) :=
        mul_le_mul_right (add_le_add (hpeak h₁ hh₁_meas hh₁_cases hh₁_mod)
          (htail h₂ hh₂_le1 hh₂_mod)) _
    _ ≤ ENNReal.ofReal C₀ := by
        rw [← ENNReal.ofReal_add hC_peak.le hC_tail.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Cruz-Uribe–Fiorenza–Neugebauer / Diening maximal theorem** (2003/2004): every globally
log-Hölder continuous variable exponent $p \in \mathscr{P}(\mathbb{R}^d) \cap LH(\mathbb{R}^d)$
belongs to the maximal-boundedness class $\mathscr{B}(\mathbb{R}^d)$. -/
theorem IsLogHolder.memClassB {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hLH : IsLogHolder Set.univ p) :
    MemClassB p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact memClassB_zero_dim hp
  · obtain ⟨C₀, hC₀, hmod_bd⟩ := exists_varModularENNReal_maximal_bound hd hp hLH
    let pMin : ℝ := expInfUniv p
    have hpMin_gt1 : 1 < pMin := hp.2.1
    have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin_gt1
    let C : ℝ := C₀ ^ (1 / pMin)
    have hC_ge1 : 1 ≤ C := Real.one_le_rpow hC₀ (by positivity)
    have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
    refine ⟨hp, C, hC_pos, fun g _ ↦ ?_⟩
    obtain ⟨h, hh_meas, hh_le, hh_M⟩ := exists_measurable_le_maximal_eq g
    have hh_norm_le : varLpNormENNReal p Set.univ h ≤ varLpNormENNReal p Set.univ g :=
      varLpNormENNReal_mono (fun y ↦ (hp.memP1.memP0.pos y).le) hh_le
    rw [← hh_M]
    refine le_trans ?_ (mul_le_mul_right hh_norm_le (ENNReal.ofReal C))
    have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    have hC_net : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC_ne0) (Or.inl hC_net), varLpNormENNReal_def]
    refine le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hC_ne0) (Or.inl hC_net), mul_comm]
    have hη_meas : Measurable (fun x ↦ h x / η) := hh_meas.div_const η
    have hM_η := hmod_bd (fun x ↦ h x / η) hη_meas hmod
    have hM_div : hardyLittlewoodMaximalENNReal (fun x ↦ h x / η) =
        fun x ↦ hardyLittlewoodMaximalENNReal h x / η := by
      ext x
      simp_rw [ENNReal.div_eq_inv_mul]
      exact hardyLittlewoodMaximalENNReal_const_mul (ENNReal.inv_ne_top.mpr hη0.ne') h x
    refine varLpNormENNReal_le_of_varModularENNReal_le_one
      (ENNReal.mul_pos hC_ne0 hη0.ne')
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC_net) hηtop) ?_
    rw [varModularENNReal_def] at hM_η ⊢
    have hC₀_eq : (ENNReal.ofReal C) ^ pMin = ENNReal.ofReal C₀ := by
      rw [ENNReal.ofReal_rpow_of_pos hC_pos]
      congr 1
      dsimp only [C]
      rw [← Real.rpow_mul (zero_le_one.trans hC₀), one_div_mul_cancel hpMin_pos.ne',
        Real.rpow_one]
    calc ∫⁻ x in Set.univ, (hardyLittlewoodMaximalENNReal h x / (ENNReal.ofReal C * η)) ^ p x
        ≤ ∫⁻ x in Set.univ,
            (ENNReal.ofReal C₀)⁻¹ * hardyLittlewoodMaximalENNReal (fun y ↦ h y / η) x ^ p x := by
          refine setLIntegral_mono' MeasurableSet.univ fun x _ ↦ ?_
          rw [hM_div]
          change (hardyLittlewoodMaximalENNReal h x / (ENNReal.ofReal C * η)) ^ p x ≤
            (ENNReal.ofReal C₀)⁻¹ * (hardyLittlewoodMaximalENNReal h x / η) ^ p x
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hC_ne0) (Or.inl hC_net), mul_assoc,
            ENNReal.mul_rpow_of_nonneg _ _ (hp.memP1.memP0.pos x).le, ENNReal.inv_rpow]
          refine mul_le_mul_left (ENNReal.inv_le_inv.mpr ?_) _
          rw [← hC₀_eq]
          exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hC_ge1)
            (hp.memP1.memP0.expInfUniv_le x)
      _ = (ENNReal.ofReal C₀)⁻¹ *
            ∫⁻ x in Set.univ, hardyLittlewoodMaximalENNReal (fun y ↦ h y / η) x ^ p x :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
            (zero_lt_one.trans_le hC₀)).ne')
      _ ≤ (ENNReal.ofReal C₀)⁻¹ * ENNReal.ofReal C₀ := mul_le_mul_right hM_η _
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hC₀)).ne'
          ENNReal.ofReal_ne_top

end MaximalLogHolderProof

/-! ### Corollaries for conjugate exponents and Dalmasso–Scotto Gaussian decay -/

section Corollaries

/-- Boundedness of the Hardy–Littlewood maximal operator on $L^{p'(\cdot)}(\mathbb{R}^d)$ for
globally log-Hölder continuous exponents $p \in \mathscr{P}(\mathbb{R}^d) \cap LH(\mathbb{R}^d)$. -/
theorem IsLogHolder.memClassB_conjExponent {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hLH : IsLogHolder Set.univ p) :
    MemClassB (VariableLebesgue.conjExponent p) :=
  (hLH.conjExponent hp).memClassB hp.conjExponent

/-- Every exponent $p \in \mathscr{P}(\mathbb{R}^d) \cap
\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ that is locally log-Hölder continuous on
$\mathbb{R}^d$ belongs to $LH(\mathbb{R}^d)$. -/
theorem MemPGammaInf.isLogHolder {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hγ : MemPGammaInf p) (hloc : IsLocalLogHolder Set.univ p) :
    IsLogHolder Set.univ p :=
  ⟨hloc, hγ.isLogHolderAtInf fun x ↦ by
    rw [abs_of_pos (hp.memP1.memP0.pos x)]
    exact hp.memP1.memP0.le_expSupUniv x⟩

/-- Boundedness of the Hardy–Littlewood maximal operator on $L^{p(\cdot)}(\mathbb{R}^d)$ for
locally log-Hölder continuous exponents
$p \in \mathscr{P}(\mathbb{R}^d) \cap \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$. -/
theorem MemPGammaInf.memClassB_of_isLocalLogHolder {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hγ : MemPGammaInf p) (hloc : IsLocalLogHolder Set.univ p) :
    MemClassB p :=
  (hγ.isLogHolder hp hloc).memClassB hp

/-- Boundedness of the Hardy–Littlewood maximal operator on $L^{p'(\cdot)}(\mathbb{R}^d)$ for
locally log-Hölder continuous exponents
$p \in \mathscr{P}(\mathbb{R}^d) \cap \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$. -/
theorem MemPGammaInf.memClassB_conjExponent_of_isLocalLogHolder {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) (hγ : MemPGammaInf p) (hloc : IsLocalLogHolder Set.univ p) :
    MemClassB (VariableLebesgue.conjExponent p) :=
  (hγ.isLogHolder hp hloc).memClassB_conjExponent hp

end Corollaries

end MeasureTheory.VariableLebesgue
