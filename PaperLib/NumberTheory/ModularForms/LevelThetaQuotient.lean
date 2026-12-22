/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-!
# Level-$L$ Dedekind Eta and Jacobi Theta Quotients as Modular Units

Level-$L$ Dedekind-eta and multiplicative Jacobi-theta quotients
$((q^L; q^L)_\infty^2 / (q; q)_\infty^2) \prod_{j=0}^{m-1} \theta_{q^L}(q^{d_j})$
($q = e^{2\pi i \tau}$, $\tau \in \mathbb{H}$, $1 \le d_j < L$) become holomorphic nowhere-zero
modular units with finite-order character on $\Gamma(L)$ after multiplying by an explicit rational
power of $q$, with meromorphic rational-$q$-power asymptotics at every cusp
$\sigma \in \mathrm{SL}(2, \mathbb{Z})$, following Kubert and Lang (*Modular Units*, Springer,
1981, Chs. 2--3) under standard Lean axioms.

## Main definitions

* `ModularForm.etaLevelQuotientSq`: the squared level-$L$ Dedekind eta quotient
  $\eta(L\tau)^2 / \eta(\tau)^2$ on $\mathbb{H}$.
* `ModularForm.levelThetaQuotientExponent`: explicit rational $q$-exponent correcting the
  level-$L$ eta--theta quotient.
* `ModularForm.levelThetaQuotientModularUnit`: the $q$-power-corrected level-$L$ eta--theta
  modular unit on $\mathbb{H}$.
* `ModularForm.levelThetaQuotientCharacter`: finite-order character
  $\Gamma(L) \to \mathbb{C}^\times$ of `ModularForm.levelThetaQuotientModularUnit`.

## Main results

* `ModularForm.mdifferentiable_etaLevelQuotientSq`, `ModularForm.etaLevelQuotientSq_ne_zero`,
  `ModularForm.exists_etaLevelQuotientSq_smul_eq_mul`,
  `ModularForm.qPochhammerInf_level_div_sq_eq_etaLevelQuotientSq`: holomorphy, nonvanishing,
  $\Gamma(L)$-transformation, and $q$-Pochhammer identity for $\eta(L\tau)^2 / \eta(\tau)^2$.
* `ModularForm.qTheta_level_eq_siegelFunction`, `ModularForm.mdifferentiable_siegelFunction_level`,
  `ModularForm.siegelFunction_level_ne_zero`, `ModularForm.exists_siegelFunction_level_smul_eq_mul`:
  Siegel-function representation and $\Gamma(L)$-transformation of level-$L$ theta factors.
* `ModularForm.levelThetaQuotientModularUnit_eq_eta_mul_siegel`,
  `ModularForm.mdifferentiable_levelThetaQuotientModularUnit`,
  `ModularForm.levelThetaQuotientModularUnit_ne_zero`,
  `ModularForm.levelThetaQuotientCharacter_pow`, `ModularForm.levelThetaQuotientModularUnit_smul`:
  Siegel--eta decomposition, holomorphy, nonvanishing, and finite-order modularity on $\Gamma(L)$.
* `ModularForm.exists_rat_tendsto_norm_levelThetaQuotientModularUnit_smul_div_rpow`,
  `ModularForm.exists_tendsto_norm_levelThetaQuotientModularUnit_smul_div_rpow`:
  meromorphic rational-$q$-power asymptotics at every cusp $\sigma \in \mathrm{SL}(2, \mathbb{Z})$.

## References

* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer-Verlag, New York, 1981, Chs. 2--3, `doi:10.1007/978-1-4757-1741-9`.
* D. S. Kubert and S. Lang, *Units in the modular function field*, Math. Ann. 218 (1975),
  67--96, `doi:10.1007/bf01370818`.
* M. Newman, *Construction and application of a class of modular functions*, Proc. London Math.
  Soc. (3) 7 (1957), 334--350, `doi:10.1112/plms/s3-7.1.334`; Part II, Proc. London Math. Soc.
  (3) 9 (1959), 373--387, `doi:10.1112/plms/s3-9.3.373`.
* H. Cohen and F. Strömberg, *Modular Forms: A Classical Approach*, Graduate Studies in
  Mathematics 179, AMS, Providence, RI, 2017, `doi:10.1090/gsm/179`.
* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., GTM 41,
  Springer-Verlag, New York, 1990, `doi:10.1007/978-1-4612-0999-7`.
* Kenny Lau, Ken Ono, *Modularity of Point Counts for the Curves $X^a=Y^b$: New
  Rogers--Ramanujan Identities*, arXiv:2608.05480 (2026) (source licensed under CC0 1.0).

## Tags

modular forms, Dedekind eta, Jacobi theta, Siegel functions, modular units, congruence subgroups
-/

public section

open Complex Filter Matrix
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Real Topology

namespace ModularForm

/-! ### 1. Level-$L$ Dedekind Eta Quotient -/

private lemma eta_sq_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ↑(γ • τ) ^ 2 =
      TauCeti.ModularForm.etaMultiplier γ ^ 2 *
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) *
        ModularForm.eta τ ^ 2 := by
  simpa using TauCeti.ModularForm.eta_smul_zpow_two_mul γ τ 1

private lemma sl2z_denom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) ≠ 0 := by
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.map_apply, algebraMap_int_eq] using
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ

/-- The squared level-$L$ Dedekind eta quotient $\eta(L\tau)^2 / \eta(\tau)^2$ on $\mathbb{H}$. -/
noncomputable def etaLevelQuotientSq (L : ℕ) (τ : ℍ) : ℂ :=
  ModularForm.eta ((L : ℂ) * (τ : ℂ)) ^ 2 / ModularForm.eta (τ : ℂ) ^ 2

/-- Unapplied defining equation for `ModularForm.etaLevelQuotientSq`. -/
theorem etaLevelQuotientSq_def (L : ℕ) : etaLevelQuotientSq L = fun τ : ℍ ↦
    ModularForm.eta ((L : ℂ) * (τ : ℂ)) ^ 2 / ModularForm.eta (τ : ℂ) ^ 2 := by
  ext τ
  rw [etaLevelQuotientSq]

@[simp, grind =] theorem etaLevelQuotientSq_apply (L : ℕ) (τ : ℍ) : etaLevelQuotientSq L τ =
    ModularForm.eta ((L : ℂ) * (τ : ℂ)) ^ 2 / ModularForm.eta (τ : ℂ) ^ 2 := by
  rw [etaLevelQuotientSq]

/-- For $L \ge 1$, $\eta(L\tau)^2 / \eta(\tau)^2$ is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_etaLevelQuotientSq {L : ℕ} (hL : 0 < L) : MDiff (etaLevelQuotientSq L) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have htop : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta ((L : ℂ) * z) ^ 2)
      {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have hLz : (L : ℂ) * z ∈ upperHalfPlaneSet := by
      simpa [UpperHalfPlane.upperHalfPlaneSet, Complex.mul_im] using
        mul_pos (Nat.cast_pos.mpr hL) hz
    exact (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hLz).comp z
      (by fun_prop)).pow 2).differentiableWithinAt
  have hbot : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta z ^ 2) {z : ℂ | 0 < z.im} :=
    fun z hz ↦ ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow
      2).differentiableWithinAt
  refine (htop.div hbot fun z hz ↦ pow_ne_zero 2 (ModularForm.eta_ne_zero hz)).congr fun z hz ↦ ?_
  simp [etaLevelQuotientSq_apply, Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- For $L \ge 1$, $\eta(L\tau)^2 / \eta(\tau)^2$ vanishes nowhere on $\mathbb{H}$. -/
theorem etaLevelQuotientSq_ne_zero {L : ℕ} (hL : 0 < L) (τ : ℍ) : etaLevelQuotientSq L τ ≠ 0 := by
  have hLim : 0 < ((L : ℂ) * (τ : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hL) τ.im_pos
  exact div_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero hLim))
    (pow_ne_zero 2 (ModularForm.eta_ne_zero τ.im_pos))

/-- Twelfth-root-of-unity transformation of `ModularForm.etaLevelQuotientSq` on $\Gamma(L)$. -/
theorem exists_etaLevelQuotientSq_smul_eq_mul {L : ℕ} (hL : 0 < L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma L) :
    ∃ ε : ℂ, ε ^ 12 = 1 ∧ ∀ τ : ℍ, etaLevelQuotientSq L (γ • τ) = ε * etaLevelQuotientSq L τ := by
  have : NeZero L := ⟨hL.ne'⟩
  let γ₀ : CongruenceSubgroup.Gamma0 L := ⟨γ, CongruenceSubgroup.Gamma_le_Gamma0 L hγ⟩
  let γ' : SL(2, ℤ) := TauCeti.conjScaleGamma0 (dvd_refl L) γ₀
  have hε₁ : (TauCeti.ModularForm.etaMultiplier γ' ^ 2) ^ 12 = 1 := by
    rw [← pow_mul]
    exact TauCeti.ModularForm.etaMultiplier_pow_twentyFour γ'
  have hε₂ : (TauCeti.ModularForm.etaMultiplier γ ^ 2) ^ 12 = 1 := by
    rw [← pow_mul]
    exact TauCeti.ModularForm.etaMultiplier_pow_twentyFour γ
  have hε₂₀ : TauCeti.ModularForm.etaMultiplier γ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.ModularForm.etaMultiplier_ne_zero γ)
  refine ⟨TauCeti.ModularForm.etaMultiplier γ' ^ 2 / TauCeti.ModularForm.etaMultiplier γ ^ 2,
    by rw [div_pow, hε₁, hε₂, div_one], fun τ ↦ ?_⟩
  have hc : γ 1 0 = (L : ℤ) * (γ 1 0 / (L : ℤ)) :=
    (Int.mul_ediv_cancel' (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp γ₀.prop)).symm
  have hγ'_eq : γ' = TauCeti.conjScale L γ (γ 1 0 / (L : ℤ)) hc :=
    TauCeti.conjScaleGamma0_apply (dvd_refl L) γ₀
  have hconj : γ' • (TauCeti.scaleGL L • τ) = TauCeti.scaleGL L • (γ • τ) := by
    rw [hγ'_eq, TauCeti.conjScale_smul_scaleGL_smul]
  have hden : ((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * ((L : ℂ) * (τ : ℂ)) +
      ((γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) := by
    have hd := TauCeti.denom_conjScale_scaleGL_smul γ (γ 1 0 / (L : ℤ)) hc τ
    rw [← hγ'_eq, TauCeti.coe_scaleGL_smul] at hd
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.map_apply, algebraMap_int_eq] using hd
  have hscale := eta_sq_smul_eq γ' (TauCeti.scaleGL L • τ)
  have hbase := eta_sq_smul_eq γ τ
  rw [hconj, TauCeti.coe_scaleGL_smul, TauCeti.coe_scaleGL_smul, hden] at hscale
  rw [etaLevelQuotientSq_apply, etaLevelQuotientSq_apply, hscale, hbase]
  field_simp [hε₂₀, sl2z_denom_ne_zero γ τ, pow_ne_zero 2 (ModularForm.eta_ne_zero τ.im_pos)]

private lemma qPochhammerInf_exp_eq_eta {z : ℂ} (hz : 0 < z.im) :
    TauCeti.qPochhammerInf (cexp (2 * π * I * z)) (cexp (2 * π * I * z)) =
      cexp (-(2 * π * I * z / 24)) * ModularForm.eta z := by
  have hq : ‖cexp (2 * π * I * z)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩
  have hself : TauCeti.qPochhammerInf (cexp (2 * π * I * z)) (cexp (2 * π * I * z)) =
      ∏' n : ℕ, (1 - cexp (2 * π * I * z) ^ (n + 1)) := by
    simpa [TauCeti.qPochhammerInf_def] using (TauCeti.tprod_one_sub_pow_mul_eq hq 1).symm
  rw [hself, TauCeti.ModularForm.eta_eq_exp_mul_tprod, ← mul_assoc, ← Complex.exp_add]
  simp

/-- Euler-product relation for $(q^L; q^L)_\infty^2 / (q; q)_\infty^2$ on $\mathbb{H}$. -/
theorem qPochhammerInf_level_div_sq_eq_etaLevelQuotientSq {L : ℕ} (hL : 0 < L) (τ : ℍ) :
    (TauCeti.qPochhammerInf (cexp (2 * π * I * (L : ℂ) * τ))
        (cexp (2 * π * I * (L : ℂ) * τ))) ^ 2 /
      (TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ))) ^ 2 =
      cexp (-2 * π * I * (((L : ℝ) - 1) / 12) * τ) * etaLevelQuotientSq L τ := by
  have hLim : 0 < ((L : ℂ) * (τ : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hL) τ.im_pos
  have harg : 2 * π * I * (L : ℂ) * (τ : ℂ) = 2 * π * I * ((L : ℂ) * (τ : ℂ)) := by ring
  rw [harg, qPochhammerInf_exp_eq_eta hLim, qPochhammerInf_exp_eq_eta τ.im_pos, mul_pow, mul_pow,
    etaLevelQuotientSq_apply, mul_div_mul_comm]
  congr 1
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-! ### 2. Level-$L$ Siegel Factors and Jacobi Theta Factors -/

/-- Explicit representation of $\theta_{q^L}(q^d)$ via the Siegel function $g_{(d/L, 0)}(L\tau)$. -/
theorem qTheta_level_eq_siegelFunction {L : ℕ} (hL : 0 < L) (d : ℕ) (τ : ℂ) :
    TauCeti.qTheta (cexp (2 * π * I * (L : ℂ) * τ)) (cexp (2 * π * I * (d : ℂ) * τ)) =
      -cexp (-(π * I * bernoulliFun 2 ((d : ℝ) / L) * (L : ℂ) * τ)) *
        TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * τ) := by
  have hL₀ : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [TauCeti.ModularForm.siegelFunction_eq_qTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ofReal_zero,
    zero_mul, mul_zero, Complex.exp_zero, mul_one, add_zero]
  have hq : 2 * π * I * ((L : ℂ) * τ) = 2 * π * I * (L : ℂ) * τ := by ring
  have hw : 2 * π * I * ((((d : ℝ) / L : ℝ) : ℂ) * ((L : ℂ) * τ)) = 2 * π * I * (d : ℂ) * τ := by
    push_cast
    field_simp [hL₀]
  have hexp : cexp (-(π * I * bernoulliFun 2 ((d : ℝ) / L) * (L : ℂ) * τ)) *
      cexp (π * I * bernoulliFun 2 ((d : ℝ) / L) * ((L : ℂ) * τ)) = 1 := by
    suffices h0 : -(π * I * bernoulliFun 2 ((d : ℝ) / L) * (L : ℂ) * τ) +
        π * I * bernoulliFun 2 ((d : ℝ) / L) * ((L : ℂ) * τ) = 0 by
      rw [← Complex.exp_add, h0, Complex.exp_zero]
    ring
  rw [hq, hw]
  linear_combination -(TauCeti.qTheta (cexp (2 * π * I * (L : ℂ) * τ))
    (cexp (2 * π * I * (d : ℂ) * τ))) * hexp

/-- For $L \ge 1$, $\tau \mapsto g_{(d/L, 0)}(L\tau)$ is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_siegelFunction_level {L : ℕ} (hL : 0 < L) (d : ℕ) :
    MDiff (fun τ : ℍ ↦
      TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hcomp : DifferentiableOn ℂ
      (fun z : ℂ ↦ TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * z))
      upperHalfPlaneSet :=
    (TauCeti.ModularForm.differentiableOn_siegelFunction _).comp (by fun_prop) fun z hz ↦ by
      simpa [UpperHalfPlane.upperHalfPlaneSet, Complex.mul_im] using
        mul_pos (Nat.cast_pos.mpr hL) hz
  exact hcomp.congr fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

private lemma siegel_index_not_int {L d : ℕ} (hd₁ : 1 ≤ d) (hdL : d < L) :
    ∀ s : Fin 2 → ℤ, (![((d : ℝ) / L), 0] : Fin 2 → ℝ) ≠ fun i ↦ (s i : ℝ) := by
  intro s hs
  have h0 : (d : ℝ) / L = (s 0 : ℝ) := by simpa using congr_fun hs 0
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd₁).trans hdL
  have hdpos : (0 : ℝ) < d := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hd₁
  have hs0_lt : s 0 < 1 := by exact_mod_cast (h0 ▸ (div_lt_one hLpos).mpr (by exact_mod_cast hdL))
  have hs0_gt : (0 : ℤ) < s 0 := by exact_mod_cast (h0 ▸ div_pos hdpos hLpos)
  omega

/-- For $1 \le d < L$, $g_{(d/L, 0)}(L\tau)$ vanishes nowhere on $\mathbb{H}$. -/
theorem siegelFunction_level_ne_zero {L d : ℕ} (hd₁ : 1 ≤ d) (hdL : d < L) (τ : ℍ) :
    TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ)) ≠ 0 := by
  have hL : 0 < L := (lt_of_lt_of_le Nat.zero_lt_one hd₁).trans hdL
  have hLim : 0 < ((L : ℂ) * (τ : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hL) τ.im_pos
  exact TauCeti.ModularForm.siegelFunction_ne_zero (siegel_index_not_int hd₁ hdL) hLim

private lemma dvd_entries_of_mem_Gamma {L : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma L) :
    (L : ℤ) ∣ (γ 0 0 - 1) ∧ (L : ℤ) ∣ γ 0 1 ∧ (L : ℤ) ∣ γ 1 0 ∧ (L : ℤ) ∣ (γ 1 1 - 1) := by
  have hm (i j : Fin 2) := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod L) ↦ M i j)
    (CongruenceSubgroup.map_eq_one_of_mem_Gamma hγ)
  refine ⟨?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hm 0 1),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hm 1 0), ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
      (by simpa using hm 0 0 : ((γ 0 0 : ℤ) : ZMod L) = 1), sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
      (by simpa using hm 1 1 : ((γ 1 1 : ℤ) : ZMod L) = 1), sub_self]

private lemma exists_siegelFunction_level_smul_eq_mul_twelve {L : ℕ} (hL : 0 < L) (d : ℕ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma L) : ∃ ε : ℂ, ε ^ 12 = 1 ∧ ∀ τ : ℍ,
      TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * ↑(γ • τ)) =
        ε * TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ)) := by
  have : NeZero L := ⟨hL.ne'⟩
  have hL₀ : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  obtain ⟨hd00, hd01, _, _⟩ := dvd_entries_of_mem_Gamma hγ
  let γ₀ : CongruenceSubgroup.Gamma0 L := ⟨γ, CongruenceSubgroup.Gamma_le_Gamma0 L hγ⟩
  let γ' : SL(2, ℤ) := TauCeti.conjScaleGamma0 (dvd_refl L) γ₀
  obtain ⟨ε₁, hε₁, htr⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ'
  let k₀ : ℤ := (γ 0 0 - 1) / (L : ℤ)
  let k₁ : ℤ := γ 0 1 / (L : ℤ)
  have hk₀ : (L : ℤ) * k₀ = γ 0 0 - 1 := Int.mul_ediv_cancel' hd00
  have hk₁ : (L : ℤ) * k₁ = γ 0 1 := Int.mul_ediv_cancel' hd01
  let r : Fin 2 → ℝ := ![((d : ℝ) / L), 0]
  let s : Fin 2 → ℤ := ![(d : ℤ) * k₀, (d : ℤ) * γ 0 1]
  have hvec : r ᵥ* (γ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      r + fun i ↦ (s i : ℝ) := by
    ext i
    fin_cases i <;>
      simp only [r, s, γ', γ₀, TauCeti.coe_conjScaleGamma0, vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
        Pi.add_apply, Int.cast_mul, Int.cast_natCast]
    · have hcast : (γ 0 0 : ℝ) = 1 + (L : ℝ) * (k₀ : ℝ) := by
        exact_mod_cast (by linarith : γ 0 0 = 1 + (L : ℤ) * k₀)
      change ((d : ℝ) / L) * (γ 0 0 : ℝ) = (d : ℝ) / L + (d : ℝ) * (k₀ : ℝ)
      rw [hcast]
      field_simp [hL₀]
    · change ((d : ℝ) / L) * ((L : ℝ) * (γ 0 1 : ℝ)) = 0 + (d : ℝ) * (γ 0 1 : ℝ)
      field_simp [hL₀]
      ring
  let ζ : ℂ := ε₁ * (-1 : ℂ) ^ (s 0 * s 1 + s 0 + s 1) *
    cexp (-(π * I * ((s 0 : ℂ) * r 1 - (s 1 : ℂ) * r 0)))
  have hsign : ((-1 : ℂ) ^ (s 0 * s 1 + s 0 + s 1)) ^ 12 = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, show (s 0 * s 1 + s 0 + s 1) * ((12 : ℕ) : ℤ) =
      (2 : ℤ) * ((s 0 * s 1 + s 0 + s 1) * 6) by ring, _root_.zpow_mul]
    norm_num
  have hexp : cexp (-(π * I * ((s 0 : ℂ) * r 1 - (s 1 : ℂ) * r 0))) ^ 12 = 1 := by
    have hL₀C : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hcast₁ : (γ 0 1 : ℂ) = (L : ℂ) * (k₁ : ℂ) := by exact_mod_cast hk₁.symm
    rw [← exp_natCast_mul, show ((12 : ℕ) : ℂ) * -(π * I * ((s 0 : ℂ) * r 1 - (s 1 : ℂ) * r 0))
        = ((6 * (d : ℤ) ^ 2 * k₁ : ℤ) : ℂ) * (2 * π * I) by
      simp only [r, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ofReal_zero, mul_zero, zero_sub, ofReal_div, ofReal_natCast, Int.cast_mul,
        Int.cast_natCast, hcast₁]
      push_cast
      field_simp [hL₀C]
      ring, exp_int_mul_two_pi_mul_I]
  refine ⟨ζ, by simp only [ζ, mul_pow, hε₁, hsign, hexp, mul_one], fun τ ↦ ?_⟩
  have hconj : γ' • (TauCeti.scaleGL L • τ) = TauCeti.scaleGL L • (γ • τ) := by
    dsimp only [γ']
    rw [TauCeti.conjScaleGamma0_apply, TauCeti.conjScale_smul_scaleGL_smul]
  have hsmul := htr r (TauCeti.scaleGL L • τ)
  have hshift := TauCeti.ModularForm.siegelFunction_add_intCast r s (TauCeti.scaleGL L • τ).im_pos
  rw [TauCeti.coe_scaleGL_smul] at hshift
  rw [hconj, TauCeti.coe_scaleGL_smul, TauCeti.coe_scaleGL_smul, hvec, hshift] at hsmul
  simpa only [ζ, r, mul_assoc] using hsmul

/-- Under $\gamma \in \Gamma(L)$ ($L \ge 1$), $g_{(d/L, 0)}(L\tau)$ transforms by a $(12 L)$-th
root of unity. -/
theorem exists_siegelFunction_level_smul_eq_mul {L : ℕ} (hL : 0 < L) (d : ℕ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma L) : ∃ ε : ℂ, ε ^ (12 * L) = 1 ∧ ∀ τ : ℍ,
      TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * ↑(γ • τ)) =
        ε * TauCeti.ModularForm.siegelFunction ![((d : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ)) := by
  obtain ⟨ε, hε, h⟩ := exists_siegelFunction_level_smul_eq_mul_twelve hL d hγ
  exact ⟨ε, by rw [pow_mul, hε, one_pow], h⟩

/-! ### 3. Packaged Level-$L$ Eta--Theta Quotient Modularity -/

/-- Explicit rational $q$-exponent correcting the level-$L$ eta--theta quotient. -/
def levelThetaQuotientExponent (L : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℚ :=
  ((L : ℚ) - 1) / 12 + ((L : ℚ) / 2) * ∑ j : Fin m, (((d j : ℚ) / L) ^ 2 - ((d j : ℚ) / L) + 1 / 6)

/-- Defining formula for `ModularForm.levelThetaQuotientExponent`. -/
theorem levelThetaQuotientExponent_def (L : ℕ) {m : ℕ} (d : Fin m → ℕ) :
    levelThetaQuotientExponent L d = ((L : ℚ) - 1) / 12 +
      ((L : ℚ) / 2) * ∑ j : Fin m, (((d j : ℚ) / L) ^ 2 - ((d j : ℚ) / L) + 1 / 6) := by
  rw [levelThetaQuotientExponent]

/-- The $q$-power-corrected level-$L$ Dedekind-eta and Jacobi-theta quotient on $\mathbb{H}$. -/
noncomputable def levelThetaQuotientModularUnit (L : ℕ) {m : ℕ} (d : Fin m → ℕ) (τ : ℍ) : ℂ :=
  cexp (2 * π * I * (levelThetaQuotientExponent L d : ℂ) * τ) *
    ((TauCeti.qPochhammerInf (cexp (2 * π * I * (L : ℂ) * τ))
        (cexp (2 * π * I * (L : ℂ) * τ))) ^ 2 /
      (TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ))) ^ 2 *
      ∏ j : Fin m, TauCeti.qTheta (cexp (2 * π * I * (L : ℂ) * τ))
        (cexp (2 * π * I * (d j : ℂ) * τ)))

/-- Defining formula for `ModularForm.levelThetaQuotientModularUnit`. -/
theorem levelThetaQuotientModularUnit_def (L : ℕ) {m : ℕ} (d : Fin m → ℕ) (τ : ℍ) :
    levelThetaQuotientModularUnit L d τ =
      cexp (2 * π * I * (levelThetaQuotientExponent L d : ℂ) * τ) *
        ((TauCeti.qPochhammerInf (cexp (2 * π * I * (L : ℂ) * τ))
            (cexp (2 * π * I * (L : ℂ) * τ))) ^ 2 /
          (TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ))) ^ 2 *
          ∏ j : Fin m, TauCeti.qTheta (cexp (2 * π * I * (L : ℂ) * τ))
            (cexp (2 * π * I * (d j : ℂ) * τ))) := by
  rw [levelThetaQuotientModularUnit]

/-- Exact Siegel--eta decomposition of `ModularForm.levelThetaQuotientModularUnit`. -/
theorem levelThetaQuotientModularUnit_eq_eta_mul_siegel {L : ℕ} (hL : 0 < L) {m : ℕ}
    (d : Fin m → ℕ) (τ : ℍ) : levelThetaQuotientModularUnit L d τ =
      (-1 : ℂ) ^ m * etaLevelQuotientSq L τ * ∏ j : Fin m,
        TauCeti.ModularForm.siegelFunction ![((d j : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ)) := by
  rw [levelThetaQuotientModularUnit_def, qPochhammerInf_level_div_sq_eq_etaLevelQuotientSq hL τ]
  have hfactor (j : Fin m) :
      TauCeti.qTheta (cexp (2 * π * I * (L : ℂ) * τ)) (cexp (2 * π * I * (d j : ℂ) * τ)) =
        (-1 : ℂ) * cexp (-(π * I * bernoulliFun 2 ((d j : ℝ) / L) * (L : ℂ) * τ)) *
          TauCeti.ModularForm.siegelFunction ![((d j : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ)) := by
    rw [qTheta_level_eq_siegelFunction hL (d j) τ]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_sum]
  have hexp : cexp (2 * π * I * (levelThetaQuotientExponent L d : ℂ) * τ) *
      cexp (-2 * π * I * (((L : ℝ) - 1) / 12) * τ) *
      cexp (∑ j : Fin m, -(π * I * bernoulliFun 2 ((d j : ℝ) / L) * (L : ℂ) * τ)) = 1 := by
    suffices h0 : 2 * π * I * (levelThetaQuotientExponent L d : ℂ) * (τ : ℂ) +
        -2 * π * I * (((L : ℝ) - 1) / 12) * (τ : ℂ) +
        (∑ j : Fin m, -(π * I * bernoulliFun 2 ((d j : ℝ) / L) * (L : ℂ) * (τ : ℂ))) = 0 by
      rw [← Complex.exp_add, ← Complex.exp_add, h0, Complex.exp_zero]
    simp only [levelThetaQuotientExponent_def, bernoulliFun_two]
    push_cast
    have hsum : (2 * π * I * (((L : ℂ) / 2) *
        ∑ j : Fin m, (((d j : ℂ) / L) ^ 2 - (d j : ℂ) / L + 1 / 6)) * (τ : ℂ)) +
        (∑ j : Fin m, -(π * I * (((d j : ℂ) / L) ^ 2 - (d j : ℂ) / L + 6⁻¹) * (L : ℂ) * (τ : ℂ))) =
        0 := by
      rw [mul_assoc (2 * π * I), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    linear_combination hsum
  linear_combination ((-1 : ℂ) ^ m * etaLevelQuotientSq L τ * ∏ j : Fin m,
    TauCeti.ModularForm.siegelFunction ![((d j : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ))) * hexp

/-- For $L \ge 1$, `ModularForm.levelThetaQuotientModularUnit` is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_levelThetaQuotientModularUnit {L : ℕ} (hL : 0 < L) {m : ℕ}
    (d : Fin m → ℕ) : MDiff (levelThetaQuotientModularUnit L d) := by
  rw [funext (levelThetaQuotientModularUnit_eq_eta_mul_siegel hL d)]
  have hprod (s : Finset (Fin m)) : MDiff (fun τ : ℍ ↦ ∏ j ∈ s,
      TauCeti.ModularForm.siegelFunction ![((d j : ℝ) / L), 0] ((L : ℂ) * (τ : ℂ))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using mdifferentiable_const
    | insert j s hj ih =>
      simpa only [Finset.prod_insert hj, Pi.mul_def] using
        (mdifferentiable_siegelFunction_level hL (d j)).mul ih
  simpa only [Pi.mul_def] using
    (mdifferentiable_const.mul (mdifferentiable_etaLevelQuotientSq hL)).mul (hprod Finset.univ)

/-- For $L \ge 1$ and $1 \le d_j < L$, `ModularForm.levelThetaQuotientModularUnit` is nonzero. -/
theorem levelThetaQuotientModularUnit_ne_zero {L : ℕ} (hL : 0 < L) {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) (τ : ℍ) : levelThetaQuotientModularUnit L d τ ≠ 0 := by
  rw [levelThetaQuotientModularUnit_eq_eta_mul_siegel hL d τ]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) (etaLevelQuotientSq_ne_zero hL τ))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ siegelFunction_level_ne_zero (hd j).1 (hd j).2 τ)

private lemma exists_levelThetaQuotientModularUnit_smul_eq_mul_twelve {L : ℕ} (hL : 0 < L) {m : ℕ}
    (d : Fin m → ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma L) :
    ∃ ε : ℂ, ε ^ 12 = 1 ∧ ∀ τ : ℍ,
      levelThetaQuotientModularUnit L d (γ • τ) = ε * levelThetaQuotientModularUnit L d τ := by
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_etaLevelQuotientSq_smul_eq_mul hL hγ
  choose εf hεf hf using fun j : Fin m ↦ exists_siegelFunction_level_smul_eq_mul_twelve hL (d j) hγ
  refine ⟨ε₀ * ∏ j : Fin m, εf j, ?_, fun τ ↦ ?_⟩
  · rw [mul_pow, hε₀, one_mul, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ ↦ hεf j
  · rw [levelThetaQuotientModularUnit_eq_eta_mul_siegel hL d (γ • τ),
      levelThetaQuotientModularUnit_eq_eta_mul_siegel hL d τ, h₀ τ]
    simp_rw [hf _ τ]
    rw [Finset.prod_mul_distrib]
    ring

private lemma levelThetaQuotientModularUnit_smul_eq_div_mul {L : ℕ} (hL : 0 < L) {m : ℕ}
    {d : Fin m → ℕ} (hd : ∀ j, 1 ≤ d j ∧ d j < L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma L) (τ : ℍ) :
    levelThetaQuotientModularUnit L d (γ • τ) =
      (levelThetaQuotientModularUnit L d (γ • UpperHalfPlane.I) /
        levelThetaQuotientModularUnit L d UpperHalfPlane.I) *
        levelThetaQuotientModularUnit L d τ := by
  obtain ⟨ε, _, hε⟩ := exists_levelThetaQuotientModularUnit_smul_eq_mul_twelve hL d hγ
  rw [hε UpperHalfPlane.I,
    mul_div_cancel_right₀ _ (levelThetaQuotientModularUnit_ne_zero hL hd UpperHalfPlane.I), hε τ]

/-- Finite-order character $\chi : \Gamma(L) \to \mathbb{C}^\times$ of the modular unit. -/
noncomputable def levelThetaQuotientCharacter (L : ℕ) (hL : 0 < L) {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) : CongruenceSubgroup.Gamma L →* ℂˣ where
  toFun γ := Units.mk0 (levelThetaQuotientModularUnit L d (γ • UpperHalfPlane.I) /
      levelThetaQuotientModularUnit L d UpperHalfPlane.I)
    (div_ne_zero (levelThetaQuotientModularUnit_ne_zero hL hd _)
      (levelThetaQuotientModularUnit_ne_zero hL hd _))
  map_one' := by
    ext
    simp [div_self (levelThetaQuotientModularUnit_ne_zero hL hd UpperHalfPlane.I)]
  map_mul' g h := by
    ext
    simp only [Units.val_mul, Units.val_mk0]
    have hg := levelThetaQuotientModularUnit_smul_eq_div_mul hL hd g.prop (h • UpperHalfPlane.I)
    have hsmul : (g * h) • UpperHalfPlane.I = (g : SL(2, ℤ)) • (h • UpperHalfPlane.I) := by
      rw [mul_smul]
      rfl
    have hgI : (g : SL(2, ℤ)) • UpperHalfPlane.I = g • UpperHalfPlane.I := rfl
    rw [hsmul, hg, hgI]
    field_simp [levelThetaQuotientModularUnit_ne_zero hL hd UpperHalfPlane.I]

/-- Value of `ModularForm.levelThetaQuotientCharacter` as the ratio at `UpperHalfPlane.I`. -/
theorem coe_levelThetaQuotientCharacter_apply (L : ℕ) (hL : 0 < L) {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) (γ : CongruenceSubgroup.Gamma L) :
    (levelThetaQuotientCharacter L hL d hd γ : ℂ) =
      levelThetaQuotientModularUnit L d (γ • UpperHalfPlane.I) /
        levelThetaQuotientModularUnit L d UpperHalfPlane.I := by
  rw [levelThetaQuotientCharacter]
  rfl

/-- Every value of `ModularForm.levelThetaQuotientCharacter` is a $(12 L)$-th root of unity. -/
theorem levelThetaQuotientCharacter_pow (L : ℕ) (hL : 0 < L) {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) (γ : CongruenceSubgroup.Gamma L) :
    (levelThetaQuotientCharacter L hL d hd γ : ℂ) ^ (12 * L) = 1 := by
  obtain ⟨ε, hε, hsmul⟩ := exists_levelThetaQuotientModularUnit_smul_eq_mul_twelve hL d γ.prop
  have hval : (levelThetaQuotientCharacter L hL d hd γ : ℂ) = ε := by
    rw [coe_levelThetaQuotientCharacter_apply]
    change levelThetaQuotientModularUnit L d ((γ : SL(2, ℤ)) • UpperHalfPlane.I) /
      levelThetaQuotientModularUnit L d UpperHalfPlane.I = ε
    rw [hsmul UpperHalfPlane.I,
      mul_div_cancel_right₀ _ (levelThetaQuotientModularUnit_ne_zero hL hd UpperHalfPlane.I)]
  rw [hval, pow_mul, hε, one_pow]

/-- Group-unit formulation of `(levelThetaQuotientCharacter L hL d hd γ) ^ (12 * L) = 1`. -/
theorem levelThetaQuotientCharacter_pow_eq_one (L : ℕ) (hL : 0 < L) {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) (γ : CongruenceSubgroup.Gamma L) :
    levelThetaQuotientCharacter L hL d hd γ ^ (12 * L) = 1 := by
  ext
  simpa using levelThetaQuotientCharacter_pow L hL d hd γ

/-- Weight-$0$ modular transformation of `ModularForm.levelThetaQuotientModularUnit`. -/
theorem levelThetaQuotientModularUnit_smul (L : ℕ) (hL : 0 < L) {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) (γ : CongruenceSubgroup.Gamma L) (τ : ℍ) :
    levelThetaQuotientModularUnit L d (γ • τ) =
      (levelThetaQuotientCharacter L hL d hd γ : ℂ) * levelThetaQuotientModularUnit L d τ := by
  rw [coe_levelThetaQuotientCharacter_apply]
  exact levelThetaQuotientModularUnit_smul_eq_div_mul hL hd γ.prop τ

/-- Membership-hypothesis variant of `ModularForm.levelThetaQuotientModularUnit_smul`. -/
theorem levelThetaQuotientModularUnit_smul_of_mem {L : ℕ} (hL : 0 < L) {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 1 ≤ d j ∧ d j < L) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma L) (τ : ℍ) :
    levelThetaQuotientModularUnit L d (γ • τ) =
      (levelThetaQuotientCharacter L hL d hd ⟨γ, hγ⟩ : ℂ) * levelThetaQuotientModularUnit L d τ :=
  levelThetaQuotientModularUnit_smul L hL d hd ⟨γ, hγ⟩ τ

/-! ### 4. Meromorphic Rational-$q$-Power Asymptotics at Every Cusp -/

private noncomputable def cuspAffineShift {a e : ℕ} (ha : 0 < a) (he : 0 < e) (b : ℤ) (τ : ℍ) :
    ℍ :=
  ⟨((a : ℝ) / e : ℝ) * (τ : ℂ) + ((b : ℝ) / e : ℝ), by
    simpa [Complex.add_im, Complex.mul_im] using
      mul_pos (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr he)) τ.im_pos⟩

private lemma tendsto_cuspAffineShift_atImInfty {a e : ℕ} (ha : 0 < a) (he : 0 < e) (b : ℤ) :
    Tendsto (cuspAffineShift ha he b) atImInfty atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  have heq : (UpperHalfPlane.im ∘ cuspAffineShift ha he b) = fun τ : ℍ ↦ ((a : ℝ) / e) * τ.im := by
    ext τ
    simp [cuspAffineShift, ← UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im]
  exact heq ▸ tendsto_comap.const_mul_atTop (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr he))

private lemma norm_exp_cuspAffineShift {a e : ℕ} (ha : 0 < a) (he : 0 < e) (b : ℤ) (τ : ℍ) :
    ‖cexp (2 * π * I * (cuspAffineShift ha he b τ : ℂ))‖ =
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((a : ℝ) / e) := by
  simpa [cuspAffineShift] using
    Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal ((a : ℝ) / e) ((b : ℝ) / e) (τ : ℂ)

private lemma exists_cusp_scale_decomp {L : ℕ} (hL : 0 < L) (σ : SL(2, ℤ)) :
    ∃ (σ' : SL(2, ℤ)) (a e : ℕ) (ha : 0 < a) (he : 0 < e) (b : ℤ), a * e = L ∧
      (∀ τ : ℍ,
        (((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (cuspAffineShift ha he b τ : ℂ) +
          ((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) * (e : ℂ) =
        ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ∧
      (∀ τ : ℍ, (L : ℂ) * (↑(σ • τ) : ℂ) = (↑(σ' • cuspAffineShift ha he b τ) : ℂ)) := by
  -- Step 1: Factor `diag(L, 1) * σ = σ' * upper(a, b; 0, e)` via gcd and Bézout's identity.
  have hdetσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have hp := σ.prop
    rwa [Matrix.det_fin_two] at hp
  let a : ℕ := Int.gcd ((L : ℤ) * σ 0 0) (σ 1 0)
  have ha : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ by
    have hs00 : σ 0 0 = 0 :=
      (mul_eq_zero.mp (Int.gcd_eq_zero_iff.mp ha0).1).resolve_left (Nat.cast_ne_zero.mpr hL.ne')
    rw [hs00, (Int.gcd_eq_zero_iff.mp ha0).2] at hdetσ
    norm_num at hdetσ
  have ha_dvd_L : a ∣ L := Int.ofNat_dvd.mp <| by
    have hcomb : (L : ℤ) = ((L : ℤ) * σ 0 0) * σ 1 1 - ((L : ℤ) * σ 0 1) * σ 1 0 := by
      linear_combination (L : ℤ) * hdetσ.symm
    rw [hcomb]
    exact dvd_sub ((Int.gcd_dvd_left _ _).mul_right _) ((Int.gcd_dvd_right _ _).mul_left _)
  let e : ℕ := L / a
  have hae : a * e = L := Nat.mul_div_cancel' ha_dvd_L
  have he : 0 < e := Nat.pos_of_ne_zero fun he0 ↦ hL.ne' (by rw [← hae, he0, mul_zero])
  let p : ℤ := ((L : ℤ) * σ 0 0) / (a : ℤ)
  let q : ℤ := σ 1 0 / (a : ℤ)
  have hap : (a : ℤ) * p = (L : ℤ) * σ 0 0 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have haq : (a : ℤ) * q = σ 1 0 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hcop : Int.gcd p q = 1 := Nat.mul_left_cancel ha <| by
    calc a * Int.gcd p q = (a : ℤ).natAbs * Int.gcd p q := by simp
      _ = Int.gcd ((a : ℤ) * p) ((a : ℤ) * q) := (Int.gcd_mul_left (a : ℤ) p q).symm
      _ = a * 1 := by rw [hap, haq, mul_one]
  let u : ℤ := Int.gcdA p q
  let v : ℤ := Int.gcdB p q
  have hbez : p * u + q * v = 1 := by
    have h := Int.gcd_eq_gcd_ab p q
    rw [hcop, Nat.cast_one] at h
    exact h.symm
  let σ' : SL(2, ℤ) := ⟨Matrix.of ![![p, -v], ![q, u]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith⟩
  let b : ℤ := u * ((L : ℤ) * σ 0 1) + v * σ 1 1
  have he_eq : -q * ((L : ℤ) * σ 0 1) + p * σ 1 1 = (e : ℤ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne')
    have hLcast : (a : ℤ) * (e : ℤ) = (L : ℤ) := by exact_mod_cast hae
    calc (a : ℤ) * (-q * ((L : ℤ) * σ 0 1) + p * σ 1 1)
        = -((a : ℤ) * q) * ((L : ℤ) * σ 0 1) + ((a : ℤ) * p) * σ 1 1 := by ring
      _ = (L : ℤ) * (σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0) := by rw [hap, haq]; ring
      _ = (a : ℤ) * (e : ℤ) := by rw [hdetσ, mul_one, hLcast]
  have hm01 : (L : ℤ) * σ 0 1 = p * b - v * (e : ℤ) := by
    rw [← he_eq]
    dsimp only [b]
    linear_combination ((L : ℤ) * σ 0 1) * hbez.symm
  have hm11 : σ 1 1 = q * b + u * (e : ℤ) := by
    rw [← he_eq]
    dsimp only [b]
    linear_combination (σ 1 1) * hbez.symm
  -- Step 2: Verify the automorphy-factor relation `j(σ', τ') * e = j(σ, τ)`.
  have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hden (τ : ℍ) :
      (((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (cuspAffineShift ha he b τ : ℂ) +
        ((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) * (e : ℂ) =
      ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) := by
    have h10C : ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (q : ℂ) * (a : ℂ) := by
      exact_mod_cast (by linarith : σ 1 0 = q * (a : ℤ))
    have h11C : ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) =
      (q : ℂ) * (b : ℂ) + (u : ℂ) * (e : ℂ) := by exact_mod_cast hm11
    simp only [σ', cuspAffineShift, coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ofReal_div, ofReal_natCast, ofReal_intCast]
    rw [h10C, h11C]
    field_simp [he_ne]
    ring
  -- Step 3: Deduce the Möbius action intertwining `L * (σ • τ) = σ' • τ'`.
  refine ⟨σ', a, e, ha, he, b, hae, hden, fun τ ↦ ?_⟩
  have hdenσ' := sl2z_denom_ne_zero σ' (cuspAffineShift ha he b τ)
  have h00C : (L : ℂ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) = (p : ℂ) * (a : ℂ) := by
    exact_mod_cast (by linarith : (L : ℤ) * σ 0 0 = p * (a : ℤ))
  have h01C : (L : ℂ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) =
      (p : ℂ) * (b : ℂ) - (v : ℂ) * (e : ℂ) := by exact_mod_cast hm01
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]
  rw [← hden τ, mul_div_assoc']
  have hnum : (L : ℂ) * (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (τ : ℂ) +
      ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) =
      (((σ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (cuspAffineShift ha he b τ : ℂ) +
        ((σ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) * (e : ℂ) := by
    simp only [σ', cuspAffineShift, coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg, ofReal_div, ofReal_natCast,
      ofReal_intCast]
    linear_combination (τ : ℂ) * h00C + h01C - (by field_simp [he_ne]; ring :
      ((p : ℂ) * ((a : ℂ) / (e : ℂ) * (τ : ℂ) + (b : ℂ) / (e : ℂ)) + -(v : ℂ)) * (e : ℂ) =
        (p : ℂ) * (a : ℂ) * (τ : ℂ) + ((p : ℂ) * (b : ℂ) - (v : ℂ) * (e : ℂ)))
  rw [hnum]
  field_simp [hdenσ', he_ne]

private lemma tendsto_norm_eta_sq_div_rpow : Tendsto (fun τ : ℍ ↦ ‖ModularForm.eta τ‖ ^ 2 /
    ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((1 / 12 : ℝ))) atImInfty (𝓝 1) := by
  have hcoe : Tendsto (fun τ : ℍ ↦ (τ : ℂ)) atImInfty (comap Complex.im atTop) := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have heq : (Complex.im ∘ fun τ : ℍ ↦ (τ : ℂ)) = UpperHalfPlane.im :=
      funext fun τ ↦ UpperHalfPlane.coe_im τ
    exact heq ▸ tendsto_comap
  have hlim : Tendsto (fun τ : ℍ ↦ ‖ModularForm.eta (τ : ℂ) / cexp (2 * π * I * (τ : ℂ) / 24)‖ ^ 2)
      atImInfty (𝓝 1) := by
    simpa using (TauCeti.ModularForm.tendsto_eta_div_exp.comp hcoe).norm.pow 2
  refine hlim.congr fun τ ↦ ?_
  rw [norm_div, div_pow]
  congr 1
  rw [← norm_pow, ← exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (2 * π * I * (τ : ℂ) / 24) =
      2 * π * I * (((1 / 12 : ℝ) : ℂ) * (τ : ℂ) + ((0 : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal]

private lemma tendsto_norm_etaLevelQuotientSq_smul_div_rpow {L : ℕ} {σ σ' : SL(2, ℤ)}
    {a e : ℕ} (ha : 0 < a) (he : 0 < e) (b : ℤ)
    (hdenom_rel : ∀ τ : ℍ,
      (((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (cuspAffineShift ha he b τ : ℂ) +
        ((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) * (e : ℂ) =
      ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ))
    (hsmul_rel : ∀ τ : ℍ, (L : ℂ) * (↑(σ • τ) : ℂ) = (↑(σ' • cuspAffineShift ha he b τ) : ℂ)) :
    Tendsto (fun τ : ℍ ↦ ‖etaLevelQuotientSq L (σ • τ)‖ /
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((((a : ℚ) / e - 1) / 12 : ℚ) : ℝ))
      atImInfty (𝓝 (1 / (e : ℝ))) := by
  let τ' : ℍ → ℍ := cuspAffineShift ha he b
  have hτ'_tendsto : Tendsto τ' atImInfty atImInfty := tendsto_cuspAffineShift_atImInfty ha he b
  have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hnorm_eta (τ : ℍ) : ‖etaLevelQuotientSq L (σ • τ)‖ =
      (1 / (e : ℝ)) * (‖ModularForm.eta (τ' τ)‖ ^ 2 / ‖ModularForm.eta τ‖ ^ 2) := by
    rw [etaLevelQuotientSq_apply, hsmul_rel τ, eta_sq_smul_eq σ' (τ' τ), eta_sq_smul_eq σ τ,
      ← hdenom_rel τ]
    have hε₀ : TauCeti.ModularForm.etaMultiplier σ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (TauCeti.ModularForm.etaMultiplier_ne_zero σ)
    have hcancel :
        TauCeti.ModularForm.etaMultiplier σ' ^ 2 *
            (((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ' τ : ℂ) +
              ((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) * ModularForm.eta (τ' τ) ^ 2 /
          (TauCeti.ModularForm.etaMultiplier σ ^ 2 *
            ((((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ' τ : ℂ) +
              ((σ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) * (e : ℂ)) * ModularForm.eta τ ^ 2) =
        (TauCeti.ModularForm.etaMultiplier σ' ^ 2 / TauCeti.ModularForm.etaMultiplier σ ^ 2) *
          (1 / (e : ℂ)) * (ModularForm.eta (τ' τ) ^ 2 / ModularForm.eta τ ^ 2) := by
      field_simp [sl2z_denom_ne_zero σ' (τ' τ), he_ne, hε₀,
        pow_ne_zero 2 (ModularForm.eta_ne_zero τ.im_pos)]
    rw [hcancel, norm_mul, norm_mul, norm_div, norm_div, norm_div, norm_pow, norm_pow,
      norm_pow, norm_pow, TauCeti.ModularForm.norm_etaMultiplier,
      TauCeti.ModularForm.norm_etaMultiplier]
    simp
  have h1 : Tendsto (fun τ : ℍ ↦ ‖ModularForm.eta (τ' τ)‖ ^ 2 /
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (((a : ℝ) / e) * (1 / 12))) atImInfty (𝓝 1) :=
    (tendsto_norm_eta_sq_div_rpow.comp hτ'_tendsto).congr fun τ ↦ by
      dsimp only [Function.comp_apply]
      rw [norm_exp_cuspAffineShift ha he b τ,
        ← Real.rpow_mul (norm_nonneg (cexp (2 * π * I * (τ : ℂ))))]
  have hdiv : Tendsto (fun τ : ℍ ↦ (1 / (e : ℝ)) * ((‖ModularForm.eta (τ' τ)‖ ^ 2 /
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (((a : ℝ) / e) * (1 / 12))) / (‖ModularForm.eta τ‖ ^ 2 /
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((1 / 12 : ℝ))))) atImInfty (𝓝 (1 / (e : ℝ))) := by
    simpa using (h1.div tendsto_norm_eta_sq_div_rpow one_ne_zero).const_mul (1 / (e : ℝ))
  refine hdiv.congr fun τ ↦ ?_
  have hq_pos : 0 < ‖cexp (2 * π * I * (τ : ℂ))‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  rw [hnorm_eta τ, show ((((a : ℚ) / e - 1) / 12 : ℚ) : ℝ) = ((a : ℝ) / e) * (1 / 12) - 1 / 12
    by push_cast; ring, Real.rpow_sub hq_pos]
  field_simp [(Real.rpow_pos_of_pos hq_pos (((a : ℝ) / e) * (1 / 12))).ne',
    (Real.rpow_pos_of_pos hq_pos (1 / 12 : ℝ)).ne',
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero τ.im_pos))]

private lemma siegel_cusp_factor_asymptotics {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (rq₀ : ℚ) (hr0 : r 0 = (rq₀ : ℝ)) :
    ∃ (μ : ℚ) (c : ℝ), 0 < c ∧ Tendsto (fun z : ℍ ↦ ‖TauCeti.ModularForm.siegelFunction r z‖ /
      ‖cexp (2 * π * I * (z : ℂ))‖ ^ (μ : ℝ)) atImInfty (𝓝 c) := by
  let fq : ℚ := Int.fract rq₀
  let r' : Fin 2 → ℝ := ![(fq : ℝ), r 1]
  have hfract : Int.fract (r 0) = (fq : ℝ) := by
    rw [hr0]
    exact (Rat.cast_fract rq₀).symm
  have hr'_not_int : ∀ s : Fin 2 → ℤ, r' ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hr (fun i ↦ s i + ![⌊rq₀⌋, 0] i) <| by
      ext i
      fin_cases i
      · have h0 : (fq : ℝ) = (s 0 : ℝ) := by simpa [r'] using congr_fun hs 0
        change r 0 = ((s 0 + ⌊rq₀⌋ : ℤ) : ℝ)
        rw [hr0, Int.cast_add, ← h0]
        exact_mod_cast (Int.fract_add_floor rq₀).symm
      · simpa [r'] using congr_fun hs 1
  have hnorm_eq (z : ℍ) : ‖TauCeti.ModularForm.siegelFunction r z‖ =
      ‖TauCeti.ModularForm.siegelFunction r' z‖ := by
    simpa [r', hfract] using TauCeti.ModularForm.norm_siegelFunction_fract r z.im_pos
  let μ : ℚ := (fq ^ 2 - fq + 1 / 6) / 2
  have hμ : (μ : ℝ) = bernoulliFun 2 (r' 0) / 2 := by
    simp only [μ, r', bernoulliFun_two, Matrix.cons_val_zero]
    push_cast
    ring
  let c : ℝ := if r' 0 = 0 then ‖1 - cexp (2 * π * I * r' 1)‖ else 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with hz
    · refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
      obtain ⟨m, hm⟩ := (Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff (r' 1)).mp h.symm
      exact hr'_not_int ![0, m] (by ext i; fin_cases i <;> simp_all)
    · exact zero_lt_one
  refine ⟨μ, c, hc_pos, ?_⟩
  rw [hμ]
  exact (TauCeti.ModularForm.tendsto_norm_siegelFunction_div_rpow (by simp [r', fq])
    (by simp [r', fq, Int.fract_lt_one])).congr fun z ↦ (congrArg (· / _) (hnorm_eq z)).symm

/-- Rational-$q$-power asymptotics at every cusp $\sigma \in \mathrm{SL}(2, \mathbb{Z})$. -/
theorem exists_rat_tendsto_norm_levelThetaQuotientModularUnit_smul_div_rpow {L : ℕ} (hL : 0 < L)
    {m : ℕ} {d : Fin m → ℕ} (hd : ∀ j, 1 ≤ d j ∧ d j < L) (σ : SL(2, ℤ)) :
    ∃ (ν : ℚ) (c₀ : ℝ), 0 < c₀ ∧ Tendsto (fun τ : ℍ ↦
      ‖levelThetaQuotientModularUnit L d (σ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (ν : ℝ))
      atImInfty (𝓝 c₀) := by
  -- Step 1: Decompose `L * (σ • τ) = σ' • τ'(τ)` and extract the eta-quotient cusp limit.
  obtain ⟨σ', a, e, ha, he, b, _, hdenom_rel, hsmul_rel⟩ := exists_cusp_scale_decomp hL σ
  let τ' : ℍ → ℍ := cuspAffineShift ha he b
  have hτ'_tendsto : Tendsto τ' atImInfty atImInfty := tendsto_cuspAffineShift_atImInfty ha he b
  have heta_lim :=
    tendsto_norm_etaLevelQuotientSq_smul_div_rpow ha he b hdenom_rel hsmul_rel
  -- Step 2: Obtain the rational-$q$-power cusp limit for each Siegel factor `j : Fin m`.
  let rVec (j : Fin m) : Fin 2 → ℝ :=
    (![((d j : ℝ) / L), 0] : Fin 2 → ℝ) ᵥ* (σ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hrVec_not_int (j : Fin m) (s : Fin 2 → ℤ) : rVec j ≠ fun i ↦ (s i : ℝ) := fun hs ↦ by
    refine siegel_index_not_int (hd j).1 (hd j).2 (s ᵥ* (↑σ'⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) ?_
    have h1 : rVec j ᵥ* (↑σ'⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        ![((d j : ℝ) / L), 0] := by
      simpa [rVec] using SpecialLinearGroup.vecMul_map_mul (Int.castRingHom ℝ)
        (![((d j : ℝ) / L), 0] : Fin 2 → ℝ) σ' σ'⁻¹ |>.symm.trans (by simp)
    rw [← h1, hs]
    ext i
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have hrVec_zero (j : Fin m) : rVec j 0 = (((d j : ℚ) * (σ' 0 0 : ℚ) / L : ℚ) : ℝ) := by
    simp only [rVec, vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, Matrix.map_apply, Int.coe_castRingHom]
    push_cast
    ring
  choose μf cf hcf_pos hcf_lim using fun j : Fin m ↦ siegel_cusp_factor_asymptotics
    (hrVec_not_int j) ((d j : ℚ) * (σ' 0 0 : ℚ) / L) (hrVec_zero j)
  have hj_lim (j : Fin m) : Tendsto (fun τ : ℍ ↦
      ‖TauCeti.ModularForm.siegelFunction ![((d j : ℝ) / L), 0] ((L : ℂ) * ↑(σ • τ))‖ /
        ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((((a : ℚ) / e * μf j : ℚ)) : ℝ)) atImInfty (𝓝 (cf j)) :=
    ((hcf_lim j).comp hτ'_tendsto).congr fun τ ↦ by
      dsimp only [Function.comp_apply]
      rw [hsmul_rel τ, TauCeti.ModularForm.siegelFunction_smul_eq_etaMultiplier_sq_mul σ' _ (τ' τ),
        norm_mul, norm_pow, TauCeti.ModularForm.norm_etaMultiplier, one_pow, one_mul,
        norm_exp_cuspAffineShift ha he b τ,
        ← Real.rpow_mul (norm_nonneg (cexp (2 * π * I * (τ : ℂ))))]
      congr 2
      push_cast
      ring
  -- Step 3: Multiply the eta-quotient and Siegel-factor limits via the Siegel--eta decomposition.
  have hprod_lim (s : Finset (Fin m)) : Tendsto (fun τ : ℍ ↦ ∏ j ∈ s,
      (‖TauCeti.ModularForm.siegelFunction ![((d j : ℝ) / L), 0] ((L : ℂ) * ↑(σ • τ))‖ /
        ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((((a : ℚ) / e * μf j : ℚ)) : ℝ)))
      atImInfty (𝓝 (∏ j ∈ s, cf j)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simpa only [Finset.prod_insert hj] using (hj_lim j).mul ih
  let ν : ℚ := ((a : ℚ) / e - 1) / 12 + ∑ j : Fin m, (a : ℚ) / e * μf j
  refine ⟨ν, (1 / (e : ℝ)) * ∏ j : Fin m, cf j,
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr he)) (Finset.prod_pos fun j _ ↦ hcf_pos j),
    (heta_lim.mul (hprod_lim Finset.univ)).congr fun τ ↦ ?_⟩
  have hq_pos : 0 < ‖cexp (2 * π * I * (τ : ℂ))‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hrpow_prod :
      (∏ j : Fin m, ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((((a : ℚ) / e * μf j : ℚ)) : ℝ)) =
        ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ((∑ j : Fin m, ((a : ℚ) / e * μf j : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_sum, Real.rpow_sum_of_pos hq_pos]
  rw [Finset.prod_div_distrib, hrpow_prod, div_mul_div_comm, ← Real.rpow_add hq_pos,
    levelThetaQuotientModularUnit_eq_eta_mul_siegel hL d (σ • τ), norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  congr 2
  simp [ν, Rat.cast_add]

/-- Real-exponent cusp meromorphicity of `ModularForm.levelThetaQuotientModularUnit`. -/
theorem exists_tendsto_norm_levelThetaQuotientModularUnit_smul_div_rpow {L : ℕ} (hL : 0 < L)
    {m : ℕ} {d : Fin m → ℕ} (hd : ∀ j, 1 ≤ d j ∧ d j < L) (σ : SL(2, ℤ)) :
    ∃ (ν : ℝ) (c₀ : ℝ), 0 < c₀ ∧ Tendsto (fun τ : ℍ ↦
      ‖levelThetaQuotientModularUnit L d (σ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ν)
      atImInfty (𝓝 c₀) := by
  obtain ⟨ν, c₀, hc₀, hlim⟩ :=
    exists_rat_tendsto_norm_levelThetaQuotientModularUnit_smul_div_rpow hL hd σ
  exact ⟨(ν : ℝ), c₀, hc₀, hlim⟩

/-! ### 5. Concrete Non-Vacuity Evaluation at Level $L = 7$, $d = (2, 2, 3)$ -/

/-- At level $L = 7$ and shift tuple $d = (2, 2, 3)$, the modular-unit $q$-exponent is $-1 / 28$. -/
theorem levelThetaQuotientExponent_seven_two_two_three :
    levelThetaQuotientExponent 7 ![2, 2, 3] = -1 / 28 := by
  rw [levelThetaQuotientExponent_def, Fin.sum_univ_three]
  norm_num

/-- Non-vacuity witness: at $L = 7$, $d = (2, 2, 3)$, and $\tau = i$, the unit is nonzero. -/
theorem levelThetaQuotientModularUnit_seven_two_two_three_I_ne_zero :
    levelThetaQuotientModularUnit 7 ![2, 2, 3] UpperHalfPlane.I ≠ 0 := by
  refine levelThetaQuotientModularUnit_ne_zero (by decide) (fun j ↦ ?_) UpperHalfPlane.I
  fin_cases j <;> decide

end ModularForm
