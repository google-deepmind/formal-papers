module

public import PaperLib.NumberTheory.Padics.GrossKoblitz.Uniformizer
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse

import PaperLib.RingTheory.PowerSeries.UltrametricProduct
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Artin--Hasse Exponential and Dwork's Overconvergent Splitting Series

`p`-integrality of the Artin--Hasse exponential `PaperLib.PowerSeries.artinHasseExp` in `ℚ⟦X⟧`
(factored through the canonical `Dwork.artinHasseSeries`),
and definition, formal exponential-differential identities, overconvergent coefficient decay of
radius `p ^ ((p - 1) / p ^ 2)`, Teichmüller root splitting `θ_π(ω_p(x)) = ψ_ζ(x)`, and Gauss-sum
series expansion for Dwork's splitting power series `PaperLib.PadicComplex.dworkThetaSeries`,
together with a concrete dyadic witness at `p = 2`, `ζ = -1`, `π = -2`.

## Main declarations

* `PaperLib.PowerSeries.artinHasseExp`, `PaperLib.PowerSeries.artinHasseExp_eq_artinHasseSeries`,
  `PaperLib.PowerSeries.artinHasseExp_pow_prime_eq`,
  `PaperLib.PowerSeries.not_dvd_den_coeff_artinHasseExp`: the Artin--Hasse exponential in `ℚ⟦X⟧`,
  Dwork's rationality identity `E_p(X)^p = E_p(X^p) exp(p X)`, and `p`-integrality of its
  coefficients.
* `PaperLib.PadicComplex.dworkThetaSeries`,
  `PaperLib.PadicComplex.dworkThetaSeries_mul_exp_X_pow`,
  `PaperLib.PadicComplex.X_mul_derivative_dworkThetaSeries`: Dwork's splitting series
  `θ_π(X) = exp(π(X - X^p))` and its formal identities.
* `PaperLib.PadicComplex.norm_coeff_dworkThetaSeries_le_sq_of_two_le`,
  `PaperLib.PadicComplex.norm_coeff_dworkThetaSeries_le`,
  `PaperLib.PadicComplex.isBoundedPadic_dworkThetaSeries`,
  `PaperLib.PadicComplex.coeff_dworkThetaSeries_mem_adjoin`: overconvergent decay of radius
  `p ^ ((p - 1) / p ^ 2)` and membership of all coefficients in `ℚ_[p](ζ)`.
* `PaperLib.PadicComplex.ultrametricEval_dworkThetaSeries_teichmullerMulChar`,
  `PaperLib.PadicComplex.summable_coeff_dworkThetaSeries_arithProg`,
  `PaperLib.PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq_mul_tsum`: Teichmüller splitting
  `θ_π(ω_p(x)) = ψ_ζ(x)` and Fourier--Teichmüller Gauss-sum series formula.
* `PaperLib.PadicComplex.isPrimitiveRoot_neg_one_two`,
  `PaperLib.PadicComplex.dworkUniformizer_two_neg_one`,
  `PaperLib.PadicComplex.ultrametricEval_dworkThetaSeries_two_one`: concrete `p = 2` witness
  `θ_{-2}(1) = -1`.

## References

* Neelam Saikia, *Values of $p$-adic hypergeometric functions, and $p$-adic analogue of Kummer's
  linear identity*, arXiv:2301.10661 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. The Artin--Hasse Exponential and `p`-Integrality of Coefficients -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section ArtinHasse

private lemma exp_subst_add_of_constantCoeff_zero {K : Type*} [Field K] [CharZero K]
    {f g : PowerSeries K} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp K).subst (f + g) = (exp K).subst f * (exp K).subst g := by
  have hconst_fg : constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hcf : MvPowerSeries.constantCoeff f = 0 := by rwa [← constantCoeff_eq]
  have hcg : MvPowerSeries.constantCoeff g = 0 := by rwa [← constantCoeff_eq]
  have hcfg : MvPowerSeries.constantCoeff (f + g) = 0 := by rwa [← constantCoeff_eq]
  have hc_ef : constantCoeff ((exp K).subst f) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hcf, constantCoeff_exp, map_one]
  have hc_eg : constantCoeff ((exp K).subst g) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hcg, constantCoeff_exp, map_one]
  have hc_efg : constantCoeff ((exp K).subst (f + g)) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hcfg, constantCoeff_exp,
      map_one]
  have hunit_f : IsUnit ((exp K).subst f) := isUnit_iff_constantCoeff.mpr (by simp [hc_ef])
  have hunit_g : IsUnit ((exp K).subst g) := isUnit_iff_constantCoeff.mpr (by simp [hc_eg])
  set U : (PowerSeries K)ˣ := hunit_f.unit * hunit_g.unit
  have hU_val : (U : PowerSeries K) = (exp K).subst f * (exp K).subst g := by simp [U]
  have hderiv_exp (h : PowerSeries K) (hh : constantCoeff h = 0) :
      derivative ((exp K).subst h) = (exp K).subst h * derivative h := by
    rw [derivative_subst (.of_constantCoeff_zero' hh), derivative_exp]
  have hQ_eq : (exp K).subst (f + g) * (↑U⁻¹ : PowerSeries K) = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul, derivative_inv U,
        hU_val, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hderiv_exp _ hf, hderiv_exp _ hg,
        hderiv_exp _ hconst_fg, Derivation.map_add]
      have hmul : ((exp K).subst f * (exp K).subst g) * (↑U⁻¹ : PowerSeries K) = 1 :=
        hU_val ▸ Units.mul_inv U
      linear_combination
        -((exp K).subst (f + g) * (derivative f + derivative g) * (↑U⁻¹ : PowerSeries K)) * hmul
    · rw [map_mul, constantCoeff_one, hc_efg, one_mul]
      have hcU : constantCoeff (U : PowerSeries K) = 1 := by
        rw [hU_val, map_mul, hc_ef, hc_eg, one_mul]
      have h1 := congrArg constantCoeff (Units.mul_inv U)
      rw [map_mul, hcU, one_mul, map_one] at h1
      exact h1
  have hcancel := congrArg (· * (U : PowerSeries K)) hQ_eq
  rw [mul_assoc, Units.inv_mul, mul_one, one_mul, hU_val] at hcancel
  exact hcancel

private lemma exp_subst_nsmul_of_constantCoeff_zero {K : Type*} [Field K] [CharZero K]
    {f : PowerSeries K} (hf : constantCoeff f = 0) (m : ℕ) :
    (exp K).subst (m • f) = (exp K).subst f ^ m := by
  induction m with
  | zero =>
    rw [zero_smul, pow_zero, subst_zero_eq_C_constantCoeff, constantCoeff_exp]
    ext n; cases n <;> simp [coeff_one]
  | succ m ih =>
    have hm0 : constantCoeff (m • f) = 0 := by rw [map_nsmul, hf, smul_zero]
    rw [succ_nsmul, exp_subst_add_of_constantCoeff_zero hm0 hf, ih, pow_succ]

/-- The **Artin--Hasse exponential** `E_p(X) = exp(∑_{k ≥ 0} X^(p^k) / p^k)` in `ℚ⟦X⟧`. -/
noncomputable def artinHasseExp (p : ℕ) : PowerSeries ℚ :=
  if 1 < p then Dwork.artinHasseSeries p
  else
    (exp ℚ).subst
      (mk fun n ↦ ∑ k ∈ Finset.range (n + 1), if p ^ k = n then ((p : ℚ) ^ k)⁻¹ else 0)

/-- Bridge identifying `PaperLib.PowerSeries.artinHasseExp` with `Dwork.artinHasseSeries`
for `1 < p`. -/
theorem artinHasseExp_eq_artinHasseSeries {p : ℕ} (hp : 1 < p) :
    artinHasseExp p = Dwork.artinHasseSeries p := by
  simp [artinHasseExp, hp]

/-- Definitional unfolding of `PowerSeries.artinHasseExp`. -/
theorem artinHasseExp_def (p : ℕ) :
    artinHasseExp p =
      (exp ℚ).subst
        (mk fun n ↦ ∑ k ∈ Finset.range (n + 1), if p ^ k = n then ((p : ℚ) ^ k)⁻¹ else 0) := by
  by_cases hp : 1 < p
  · rw [artinHasseExp_eq_artinHasseSeries hp, Dwork.artinHasseSeries_eq_exp_subst hp,
      Dwork.artinHasseLog_eq_mk_sum hp]
  · simp [artinHasseExp, hp]

section PrimeArtinHasse

variable {p : ℕ} [hp : Fact p.Prime]

@[simp, grind =]
theorem coeff_zero_artinHasseExp : coeff 0 (artinHasseExp p) = 1 := by
  rw [artinHasseExp_eq_artinHasseSeries hp.out.one_lt, Dwork.coeff_artinHasseSeries,
    Dwork.artinHasseCoeff_zero]

@[simp, grind =]
theorem coeff_one_artinHasseExp : coeff 1 (artinHasseExp p) = 1 := by
  rw [artinHasseExp_eq_artinHasseSeries hp.out.one_lt, Dwork.coeff_artinHasseSeries,
    Dwork.artinHasseCoeff_succ hp.out.one_lt 0, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hp.out.one_lt.not_ge]

/-- **Dwork's rationality identity for the Artin--Hasse exponential**:
`E_p(X) ^ p = E_p(X ^ p) * exp(p X)` in `ℚ⟦X⟧`. -/
theorem artinHasseExp_pow_prime_eq :
    artinHasseExp p ^ p = (artinHasseExp p).subst (X ^ p) * (exp ℚ).subst ((p : ℚ) • X) := by
  rw [artinHasseExp_eq_artinHasseSeries hp.out.one_lt,
    Dwork.artinHasseSeries_pow_eq hp.out.one_lt, mul_comm]
  have hres : rescale (p : ℚ) (exp ℚ) = (exp ℚ).subst ((p : ℚ) • X) := by
    rw [rescale_eq_subst, Algebra.smul_def]
  have hexp : expand p hp.out.ne_zero (Dwork.artinHasseSeries p) =
      (Dwork.artinHasseSeries p).subst (X ^ p) := by
    ext n
    rw [coeff_expand, coeff_subst_X_pow hp.out.ne_zero]
    simp
  rw [hres, hexp]

private lemma norm_rat_padic_le_one_iff {q : ℚ} : ‖(q : ℚ_[p])‖ ≤ 1 ↔ ¬ p ∣ q.den := by
  refine ⟨fun h hdvd ↦ ?_, Padic.norm_rat_le_one⟩
  have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := p) q.den).mpr
    (Int.natCast_dvd_natCast.mpr hdvd)
  rw [Int.cast_natCast] at hlt
  exact hlt.ne (PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q h))

/-- **`p`-integrality of the Artin--Hasse exponential**: every coefficient of
`PowerSeries.artinHasseExp p` has reduced denominator not divisible by `p`. -/
theorem not_dvd_den_coeff_artinHasseExp (n : ℕ) :
    ¬ p ∣ (coeff n (artinHasseExp p)).den := by
  rw [← norm_rat_padic_le_one_iff (p := p),
    artinHasseExp_eq_artinHasseSeries hp.out.one_lt, Dwork.coeff_artinHasseSeries,
    ← Dwork.norm_ratCast_padicComplex (p := p)]
  exact Dwork.norm_artinHasseCoeff_le_one n

end PrimeArtinHasse

end ArtinHasse

end PaperLib.PowerSeries

/-! ### 2. Dwork's Splitting Power Series, Overconvergence, and Gauss-Sum Series -/

namespace PaperLib.PadicComplex

open _root_.PadicComplex

section DworkThetaSeries

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- **Dwork's splitting power series** `θ_π(X) = exp(π(X - X^p))` in `ℂ_[p]⟦X⟧`. -/
noncomputable def dworkThetaSeries (π : ℂ_[p]) : PowerSeries ℂ_[p] :=
  (PowerSeries.exp ℂ_[p]).subst (π • (PowerSeries.X - PowerSeries.X ^ p))

variable (p) in
/-- Definitional unfolding of `PadicComplex.dworkThetaSeries`. -/
theorem dworkThetaSeries_def (π : ℂ_[p]) :
    dworkThetaSeries p π =
      (PowerSeries.exp ℂ_[p]).subst (π • (PowerSeries.X - PowerSeries.X ^ p)) := by
  rfl

/-- Formal product identity `θ_π(X) * exp(π X^p) = exp(π X)` in `ℂ_[p]⟦X⟧`. -/
theorem dworkThetaSeries_mul_exp_X_pow (π : ℂ_[p]) :
    dworkThetaSeries p π * (PowerSeries.exp ℂ_[p]).subst (π • PowerSeries.X ^ p) =
      (PowerSeries.exp ℂ_[p]).subst (π • PowerSeries.X) := by
  have hc1 : PowerSeries.constantCoeff
      (π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) = 0 := by
    simp [hp.out.ne_zero]
  have hc2 : PowerSeries.constantCoeff (π • (PowerSeries.X : PowerSeries ℂ_[p]) ^ p) = 0 := by
    simp [hp.out.ne_zero]
  rw [dworkThetaSeries_def, ← PowerSeries.exp_subst_add_of_constantCoeff_zero hc1 hc2,
    ← smul_add, sub_add_cancel]

/-- Logarithmic differential equation
`X * θ_π'(X) = (π • (X - p • X^p)) * θ_π(X)` in `ℂ_[p]⟦X⟧`. -/
theorem X_mul_derivative_dworkThetaSeries (π : ℂ_[p]) :
    PowerSeries.X * PowerSeries.derivative (dworkThetaSeries p π) =
      (π • (PowerSeries.X - (p : ℂ_[p]) • PowerSeries.X ^ p)) * dworkThetaSeries p π := by
  set g : PowerSeries ℂ_[p] := π • (PowerSeries.X - PowerSeries.X ^ p)
  have hg : PowerSeries.HasSubst g := .of_constantCoeff_zero' (by simp [g, hp.out.ne_zero])
  have hdg : PowerSeries.X * PowerSeries.derivative g =
      π • (PowerSeries.X - (p : ℂ_[p]) • PowerSeries.X ^ p) := by
    dsimp only [g]
    rw [Derivation.map_smul, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, mul_smul_comm, mul_sub, mul_one]
    congr 2
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
    ext k; simp [PowerSeries.coeff_X_pow]
  rw [dworkThetaSeries_def, show (PowerSeries.exp ℂ_[p]).subst g = dworkThetaSeries p π from rfl]
  conv_lhs => rw [dworkThetaSeries_def, PowerSeries.derivative_subst hg,
    PowerSeries.derivative_exp]
  rw [← dworkThetaSeries_def, ← mul_assoc, mul_comm PowerSeries.X (dworkThetaSeries p π),
    mul_assoc, hdg, mul_comm]

@[simp, grind =]
theorem coeff_zero_dworkThetaSeries (π : ℂ_[p]) :
    PowerSeries.coeff 0 (dworkThetaSeries p π) = 1 := by
  have hc0 : MvPowerSeries.constantCoeff
      (π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) = 0 := by
    rw [← PowerSeries.constantCoeff_eq]; simp [hp.out.ne_zero]
  rw [dworkThetaSeries_def, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc0,
    PowerSeries.constantCoeff_exp, map_one]

@[simp, grind =]
theorem coeff_one_dworkThetaSeries (π : ℂ_[p]) :
    PowerSeries.coeff 1 (dworkThetaSeries p π) = π := by
  have hc0 : PowerSeries.constantCoeff
      (π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) = 0 := by
    simp [hp.out.ne_zero]
  have h1nep : (1 : ℕ) ≠ p := hp.out.ne_one.symm
  rw [dworkThetaSeries_def, PowerSeries.coeff_one_subst (R := ℂ_[p]) (S := ℂ_[p]) hc0,
    PowerSeries.coeff_exp, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, ite_eq_left rfl, ite_eq_right h1nep, sub_zero, smul_eq_mul,
    mul_one, Nat.factorial_one, Nat.cast_one, div_one, map_one, Algebra.algebraMap_self_apply,
    one_mul]

private lemma dwork_exponent_ineq (k : ℕ) :
    (p - 1) * (k + 2) + 1 + (p - 1) ^ 2 * p ^ k ≤ p ^ (k + 2) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have haux : ∀ m : ℕ, (p - 1) * (m + 2) + 1 ≤ p ^ m * (2 * p - 1) := by
    intro m
    induction m with
    | zero => simp; omega
    | succ m ih =>
      have h1 : 1 ≤ p ^ m * (2 * p - 1) := Nat.mul_pos (pow_pos (by omega) m) (by omega)
      have hpow_step : p ^ m * (2 * p - 1) + (p - 1) * (p ^ m * (2 * p - 1)) =
          p ^ (m + 1) * (2 * p - 1) := by
        have hsum : 1 + (p - 1) = p := by omega
        calc p ^ m * (2 * p - 1) + (p - 1) * (p ^ m * (2 * p - 1))
            = (1 + (p - 1)) * (p ^ m * (2 * p - 1)) := by ring
          _ = p * (p ^ m * (2 * p - 1)) := by rw [hsum]
          _ = p ^ (m + 1) * (2 * p - 1) := by rw [pow_succ', mul_assoc]
      calc (p - 1) * (m + 1 + 2) + 1
          = ((p - 1) * (m + 2) + 1) + (p - 1) := by ring
        _ ≤ p ^ m * (2 * p - 1) + (p - 1) * 1 := by omega
        _ ≤ p ^ m * (2 * p - 1) + (p - 1) * (p ^ m * (2 * p - 1)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) h1) _
        _ = p ^ (m + 1) * (2 * p - 1) := hpow_step
  have hid : p ^ k * (2 * p - 1) + (p - 1) ^ 2 * p ^ k = p ^ (k + 2) := by
    have hsq : (2 * p - 1) + (p - 1) ^ 2 = p ^ 2 := by
      have h1 : 1 ≤ 2 * p := by omega
      have h2 : 1 ≤ p := by omega
      zify [h1, h2]
      ring
    calc p ^ k * (2 * p - 1) + (p - 1) ^ 2 * p ^ k
        = p ^ k * ((2 * p - 1) + (p - 1) ^ 2) := by ring
      _ = p ^ k * p ^ 2 := by rw [hsq]
      _ = p ^ (k + 2) := (pow_add p k 2).symm
  linarith [haux k]

private noncomputable def dworkTailCoeff {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) : ℂ_[p] :=
  -(dworkUniformizer hζ ^ (p ^ (k + 2))) / ((p : ℂ_[p]) ^ (k + 2))

private noncomputable def dworkTailFactor {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    PowerSeries ℂ_[p] :=
  (PowerSeries.rescale (dworkTailCoeff hζ k) (PowerSeries.exp ℂ_[p])).subst
    (PowerSeries.X ^ (p ^ (k + 2))) - 1

private lemma dworkTailFactor_eq_exp_subst {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    1 + dworkTailFactor hζ k =
      (PowerSeries.exp ℂ_[p]).subst (dworkTailCoeff hζ k • PowerSeries.X ^ (p ^ (k + 2))) := by
  have hne : p ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hp.out.ne_zero
  dsimp only [dworkTailFactor]
  rw [add_sub_cancel, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (R := ℂ_[p]) (S := ℂ_[p]) (T := ℂ_[p])
      (PowerSeries.HasSubst.smul_X' _) (.X_pow hne),
    PowerSeries.subst_smul (.X_pow hne), PowerSeries.subst_X (.X_pow hne)]

private lemma constantCoeff_dworkTailFactor {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    PowerSeries.constantCoeff (dworkTailFactor hζ k) = 0 := by
  have hne : p ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hp.out.ne_zero
  dsimp only [dworkTailFactor]
  rw [map_sub, map_one, PowerSeries.constantCoeff_subst_X_pow hne,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
    Algebra.algebraMap_self_apply, sub_self]

private lemma coeff_one_dworkTailFactor {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    PowerSeries.coeff 1 (dworkTailFactor hζ k) = 0 := by
  have hne : p ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hp.out.ne_zero
  have hgt1 : 1 < p ^ (k + 2) := by
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4p : 4 ≤ p ^ (k + 2) := h4.trans (Nat.pow_le_pow_left hp.out.two_le (k + 2))
    omega
  have hndvd : ¬ p ^ (k + 2) ∣ 1 := fun hd ↦ absurd (Nat.le_of_dvd one_pos hd) (not_le.mpr hgt1)
  dsimp only [dworkTailFactor]
  rw [map_sub, PowerSeries.coeff_subst_X_pow hne, ite_eq_right hndvd,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero]

private lemma hasCofiniteOrderTendsto_dworkTailFactor {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    PowerSeries.HasCofiniteOrderTendsto (dworkTailFactor hζ) := by
  rw [PowerSeries.hasCofiniteOrderTendsto_def]
  intro n
  refine (Finset.range (n + 1)).finite_toSet.subset fun k ⟨d, hd_le, hne⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dworkTailFactor] at hne
    exact (hne rfl).elim
  · have hp_ne : p ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hp.out.ne_zero
    dsimp only [dworkTailFactor] at hne
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right hd0, sub_zero,
      PowerSeries.coeff_subst_X_pow hp_ne] at hne
    by_cases hdvd : p ^ (k + 2) ∣ d
    · have hle1 : k + 2 < p ^ (k + 2) := Nat.lt_pow_self hp.out.one_lt
      have hle2 : p ^ (k + 2) ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
      omega
    · rw [ite_eq_right hdvd] at hne
      exact (hne rfl).elim

private lemma dworkThetaSeries_eq_artinHasse_mul_infProd {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    dworkThetaSeries p (dworkUniformizer hζ) =
      PowerSeries.rescale (dworkUniformizer hζ)
        (PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.artinHasseExp p)) *
      PowerSeries.infProdOneAdd (dworkTailFactor hζ) := by
  set π : ℂ_[p] := dworkUniformizer hζ
  let LC : PowerSeries ℂ_[p] :=
    PowerSeries.map (algebraMap ℚ ℂ_[p]) (Dwork.artinHasseLog p)
  have hLC0 : PowerSeries.constantCoeff LC = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Dwork.constantCoeff_artinHasseLog,
      map_zero]
  have hA_eq : PowerSeries.rescale π
      (PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.artinHasseExp p)) =
      (PowerSeries.exp ℂ_[p]).subst (PowerSeries.rescale π LC) := by
    have hmap_exp : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.artinHasseExp p) =
        (PowerSeries.exp ℂ_[p]).subst LC := by
      ext m
      rw [PowerSeries.artinHasseExp_eq_artinHasseSeries hp.out.one_lt,
        Dwork.artinHasseSeries_eq_exp_subst hp.out.one_lt, PowerSeries.coeff_map,
        PowerSeries.coeff_subst_eq_sum_range _ (Dwork.constantCoeff_artinHasseLog p),
        PowerSeries.coeff_subst_eq_sum_range _ hLC0, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_exp, PowerSeries.coeff_exp,
        ← PowerSeries.coeff_map, ← map_pow]
      rfl
    rw [hmap_exp, PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (R := ℂ_[p]) (S := ℂ_[p]) (T := ℂ_[p])
        (.of_constantCoeff_zero' hLC0) (PowerSeries.HasSubst.smul_X' π)]
  rw [hA_eq]
  ext n
  let S : Finset ℕ := Finset.range (n + 1)
  let G : PowerSeries ℂ_[p] :=
    PowerSeries.rescale π LC +
      ∑ k ∈ S, dworkTailCoeff hζ k • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (k + 2))
  have hdvd : PowerSeries.X ^ (n + 1) ∣
      π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p) - G := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    have hd_le : d ≤ n := Nat.lt_succ_iff.mp hd
    dsimp only [G]
    rw [map_sub, map_add, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_rescale, map_sum, smul_eq_mul]
    simp only [LC, PowerSeries.coeff_map, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
      smul_eq_mul]
    by_cases hex : ∃ k : ℕ, p ^ k = d
    · obtain ⟨k, rfl⟩ := hex
      rcases k with _ | _ | k
      · have hsum0 : (∑ j ∈ S, dworkTailCoeff hζ j *
            if (1 : ℕ) = p ^ (j + 2) then (1 : ℂ_[p]) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have h4 : 4 ≤ 2 ^ (j + 2) :=
              le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            have hlt : 1 < p ^ (j + 2) :=
              lt_of_lt_of_le (by omega : 1 < 4)
                (h4.trans (Nat.pow_le_pow_left hp.out.two_le (j + 2)))
            rw [ite_eq_right hlt.ne, mul_zero]
        have h1nep : (1 : ℕ) ≠ p := hp.out.ne_one.symm
        have hc1 : PowerSeries.coeff 1 (Dwork.artinHasseLog p) = 1 := by
          simp
        rw [pow_zero, ite_eq_left rfl, ite_eq_right h1nep, sub_zero, mul_one,
          pow_one, hc1, map_one, mul_one, hsum0, add_zero, sub_self]
      · have hp1 : p ≠ 1 := hp.out.ne_one
        have hsum0 : (∑ j ∈ S, dworkTailCoeff hζ j *
            if p = p ^ (j + 2) then (1 : ℂ_[p]) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ by
              have h' : p ^ 1 = p ^ (j + 2) := (pow_one p).trans h
              have := Nat.pow_right_injective hp.out.two_le h'; omega,
              mul_zero]
        have hcp := Dwork.coeff_artinHasseLog_pow hp.out.one_lt 1
        rw [pow_one] at hcp ⊢
        rw [ite_eq_right hp1, ite_eq_left rfl, zero_sub, mul_neg, mul_one,
          hcp, hsum0, add_zero, map_inv₀, map_pow, map_natCast, pow_one,
          dworkUniformizer_pow_prime hζ]
        have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        field_simp [hp_ne]; ring
      · have hne1 : p ^ (k + 2) ≠ 1 := by
          have h4 : 4 ≤ 2 ^ (k + 2) :=
            le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
          have h4p : 4 ≤ p ^ (k + 2) := h4.trans (Nat.pow_le_pow_left hp.out.two_le (k + 2))
          omega
        have hnep : p ^ (k + 2) ≠ p := fun h ↦ by
          have := Nat.pow_right_injective hp.out.two_le (h.trans (pow_one p).symm); omega
        have hk_mem : k ∈ S := Finset.mem_range.mpr (by
          have hk1 : k + 2 < p ^ (k + 2) := Nat.lt_pow_self hp.out.one_lt (n := k + 2)
          have hpow_le : p ^ (k + 2) ≤ n := by simpa using hd_le
          omega)
        have hsum_k : (∑ j ∈ S, dworkTailCoeff hζ j *
            if p ^ (k + 2) = p ^ (j + 2) then (1 : ℂ_[p]) else 0) = dworkTailCoeff hζ k := by
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
            have hne_exp : p ^ (k + 2) ≠ p ^ (j + 2) := fun h ↦ by
              have hinj := Nat.pow_right_injective hp.out.two_le h
              exact hjk (by omega)
            rw [ite_eq_right hne_exp, mul_zero])
            (fun h ↦ (h hk_mem).elim)]
          simp
        rw [hsum_k, Dwork.coeff_artinHasseLog_pow hp.out.one_lt (k + 2)]
        simp only [hne1, hnep, ↓reduceIte, sub_self, mul_zero, zero_sub, map_inv₀, map_pow,
          map_natCast, dworkTailCoeff, div_eq_mul_inv, neg_mul]
        ring
    · push Not at hex
      have hne1 : d ≠ 1 := fun h1 ↦ hex 0 (by rw [pow_zero, h1])
      have hnep : d ≠ p := fun hp_eq ↦ hex 1 (by rw [pow_one, hp_eq])
      have hsum0 : (∑ j ∈ S, dworkTailCoeff hζ j *
          if d = p ^ (j + 2) then (1 : ℂ_[p]) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ (hex (j + 2) h.symm).elim, mul_zero]
      rw [Dwork.coeff_artinHasseLog_of_forall_ne hex, hsum0]
      simp [hne1, hnep]
  have hc_arg : PowerSeries.constantCoeff
      (π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) = 0 := by
    simp [hp.out.ne_zero]
  have hdvd_exp := PowerSeries.X_pow_dvd_subst_sub_subst hc_arg hdvd (PowerSeries.exp ℂ_[p])
  have heq_exp : PowerSeries.coeff n (dworkThetaSeries p π) =
      PowerSeries.coeff n ((PowerSeries.exp ℂ_[p]).subst G) := by
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hdvd_exp) n (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hc_term (k : ℕ) :
      PowerSeries.constantCoeff
        (dworkTailCoeff hζ k • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (k + 2))) = 0 := by
    rw [PowerSeries.constantCoeff_smul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (pow_ne_zero (k + 2) hp.out.ne_zero), smul_zero]
  have hexp_sum : ∀ m : ℕ,
      (PowerSeries.exp ℂ_[p]).subst
        (PowerSeries.rescale π LC +
          ∑ k ∈ Finset.range m,
            dworkTailCoeff hζ k • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (k + 2))) =
      (PowerSeries.exp ℂ_[p]).subst (PowerSeries.rescale π LC) *
        ∏ k ∈ Finset.range m, (1 + dworkTailFactor hζ k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hc_left : PowerSeries.constantCoeff
          (PowerSeries.rescale π LC +
            ∑ k ∈ Finset.range m,
              dworkTailCoeff hζ k • (PowerSeries.X : PowerSeries ℂ_[p]) ^ (p ^ (k + 2))) = 0 := by
        rw [map_add, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
          pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hLC0, zero_add,
          map_sum]
        exact Finset.sum_eq_zero fun k _ ↦ hc_term k
      rw [Finset.sum_range_succ, ← add_assoc,
        PowerSeries.exp_subst_add_of_constantCoeff_zero hc_left (hc_term m), ih,
        Finset.prod_range_succ, ← dworkTailFactor_eq_exp_subst, mul_assoc]
  rw [heq_exp, hexp_sum (n + 1), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  congr 1
  have hij2 : ij.2 ≤ n := by have := Finset.mem_antidiagonal.mp hij; omega
  symm
  exact PowerSeries.coeff_infProdOneAdd_eq_coeff_prod
    (hasCofiniteOrderTendsto_dworkTailFactor hζ) fun k ⟨d, hd_le, hne⟩ ↦ by
      have hk_lt : k < n + 1 := by
        rcases eq_or_ne d 0 with rfl | hd0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_dworkTailFactor] at hne
          exact (hne rfl).elim
        · have hp_ne : p ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hp.out.ne_zero
          dsimp only [dworkTailFactor] at hne
          rw [map_sub, PowerSeries.coeff_one, ite_eq_right hd0, sub_zero,
            PowerSeries.coeff_subst_X_pow hp_ne] at hne
          by_cases hdvd : p ^ (k + 2) ∣ d
          · have h1 : k + 2 < p ^ (k + 2) := Nat.lt_pow_self hp.out.one_lt
            have h2 : p ^ (k + 2) ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
            omega
          · rw [ite_eq_right hdvd] at hne; exact (hne rfl).elim
      exact Finset.mem_range.mpr hk_lt

private lemma norm_coeff_dworkTailFactor_bounds {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (k d : ℕ) :
    (1 ≤ d → ‖PowerSeries.coeff d (dworkTailFactor hζ k)‖ ≤ ‖ζ - 1‖ ^ 2) ∧
    ‖PowerSeries.coeff d (dworkTailFactor hζ k)‖ ≤
      ((p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))) ^ d := by
  set r : ℝ := ‖ζ - 1‖
  set r₀ : ℝ := (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt))
  have hr_lt : r < 1 := hζ.norm_sub_one_padicComplex_lt_one
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dworkTailFactor, norm_zero,
      pow_zero]
    exact ⟨fun h ↦ by omega, zero_le_one⟩
  have hp_ne : p ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hp.out.ne_zero
  dsimp only [dworkTailFactor]
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right hd0, sub_zero,
    PowerSeries.coeff_subst_X_pow hp_ne]
  by_cases hdvd : p ^ (k + 2) ∣ d
  · rw [ite_eq_left hdvd, Algebra.algebraMap_self_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    set j : ℕ := d / p ^ (k + 2)
    have hj1 : 1 ≤ j :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd) (pow_pos hp.out.pos (k + 2))
    have hd_eq : p ^ (k + 2) * j = d := Nat.mul_div_cancel' hdvd
    have hr_pow : r ^ (p - 1) = (p : ℝ)⁻¹ := by
      rw [show r = ‖ζ - 1‖ from rfl, hζ.norm_sub_one_pow_prime_sub_one, PadicComplex.norm_p]
    have hr_eq_exp : r = Padic.expRadius p := by
      have hexp_eq : Padic.expRadius p = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := by
        rw [Padic.expRadius_def, neg_div]
      rw [show r = ‖ζ - 1‖ from rfl, hζ.norm_sub_one_padicComplex, hexp_eq]
    have hπ_norm : ‖dworkUniformizer hζ‖ = r := by
      rw [norm_dworkUniformizer, ← hζ.norm_sub_one_padicComplex]
    have hineq := dwork_exponent_ineq (p := p) k
    have hsub_le : (p - 1) * (k + 2) ≤ p ^ (k + 2) := by omega
    have hα_norm : ‖dworkTailCoeff hζ k‖ = r ^ (p ^ (k + 2) - (p - 1) * (k + 2)) := by
      dsimp only [dworkTailCoeff]
      rw [norm_div, norm_neg, norm_pow, hπ_norm, norm_pow, PadicComplex.norm_p, ← hr_pow,
        ← pow_mul, div_eq_mul_inv, ← pow_sub₀ r hr_pos.ne' hsub_le]
    have hfac_norm :
        ‖algebraMap ℚ ℂ_[p] (1 / (j.factorial : ℚ))‖ * r ^ (j - 1) ≤ 1 := by
      have hcast : algebraMap ℚ ℂ_[p] (1 / (j.factorial : ℚ)) =
          algebraMap ℚ_[p] ℂ_[p] (((j.factorial : ℚ_[p])⁻¹)) := by
        rw [one_div, map_inv₀, map_natCast, map_inv₀, map_natCast]
      rw [hcast, norm_algebraMap', hr_eq_exp]
      exact Padic.norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one hj1
    have hfac_le : ‖algebraMap ℚ ℂ_[p] (1 / (j.factorial : ℚ))‖ ≤ (r ^ (j - 1))⁻¹ := by
      rw [← one_div, le_div_iff₀ (pow_pos hr_pos _)]
      exact hfac_norm
    have hexp_le : j - 1 ≤ j * (p ^ (k + 2) - (p - 1) * (k + 2)) := by
      have h1 : 1 ≤ p ^ (k + 2) - (p - 1) * (k + 2) := by omega
      calc j - 1 ≤ j * 1 := by omega
        _ ≤ j * (p ^ (k + 2) - (p - 1) * (k + 2)) := Nat.mul_le_mul_left j h1
    have hterm_le :
        ‖dworkTailCoeff hζ k ^ j * algebraMap ℚ ℂ_[p] (1 / (j.factorial : ℚ))‖ ≤
          r ^ (j * (p ^ (k + 2) - (p - 1) * (k + 2)) - (j - 1)) := by
      rw [norm_mul, norm_pow, hα_norm, ← pow_mul, mul_comm _ j]
      calc r ^ (j * (p ^ (k + 2) - (p - 1) * (k + 2))) *
            ‖algebraMap ℚ ℂ_[p] (1 / (j.factorial : ℚ))‖
          ≤ r ^ (j * (p ^ (k + 2) - (p - 1) * (k + 2))) * (r ^ (j - 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hfac_le (pow_nonneg hr_pos.le _)
        _ = r ^ (j * (p ^ (k + 2) - (p - 1) * (k + 2)) - (j - 1)) :=
            (pow_sub₀ r hr_pos.ne' hexp_le).symm
    have hbig_exp :
        1 + j * ((p - 1) ^ 2 * p ^ k) ≤ j * (p ^ (k + 2) - (p - 1) * (k + 2)) - (j - 1) := by
      have h1 : 1 + (p - 1) ^ 2 * p ^ k ≤ p ^ (k + 2) - (p - 1) * (k + 2) := by omega
      have h2 := Nat.mul_le_mul_left j h1
      rw [mul_add, mul_one] at h2
      omega
    refine ⟨fun _ ↦ hterm_le.trans ?_, hterm_le.trans ?_⟩
    · have h2 : 2 ≤ 1 + j * ((p - 1) ^ 2 * p ^ k) := by
        have hp1 : 1 ≤ (p - 1) ^ 2 := Nat.one_le_pow 2 (p - 1) (Nat.sub_pos_of_lt hp.out.one_lt)
        have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
        have hprod : 1 ≤ j * ((p - 1) ^ 2 * p ^ k) :=
          Nat.mul_pos hj1 (Nat.mul_pos hp1 hpk)
        omega
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le (h2.trans hbig_exp)
    · refine (pow_le_pow_of_le_one hr_pos.le hr_lt.le
        ((Nat.le_add_left _ 1).trans hbig_exp)).trans_eq ?_
      have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
      have hp1_ne_r : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
        linarith
      rw [show r = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) from hζ.norm_sub_one_padicComplex,
        ← Real.rpow_natCast _ (j * ((p - 1) ^ 2 * p ^ k)), ← Real.rpow_mul hp_pos_r.le,
        ← Real.rpow_natCast r₀ d, ← Real.rpow_mul hp_pos_r.le]
      congr 1
      rw [← hd_eq]
      push_cast [Nat.cast_sub hp.out.one_lt.le]
      field_simp [hp1_ne_r, hp_pos_r.ne']
      ring
  · rw [ite_eq_right hdvd, norm_zero]
    exact ⟨fun _ ↦ pow_nonneg hr_pos.le 2, pow_nonneg hr₀_pos.le d⟩

/-- For every `n ≥ 2`, the `n`-th coefficient of Dwork's splitting series at
`dworkUniformizer hζ` satisfies `‖coeff n θ_π‖ ≤ ‖ζ - 1‖ ^ 2`. -/
theorem norm_coeff_dworkThetaSeries_le_sq_of_two_le {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖PowerSeries.coeff n (dworkThetaSeries p (dworkUniformizer hζ))‖ ≤ ‖ζ - 1‖ ^ 2 := by
  set ε : ℝ := ‖ζ - 1‖ ^ 2
  have hε0 : 0 ≤ ε := sq_nonneg _
  have hε1 : ε ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ.norm_sub_one_padicComplex_lt_one.le
  set A : PowerSeries ℂ_[p] :=
    PowerSeries.rescale (dworkUniformizer hζ)
      (PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.artinHasseExp p))
  set B : PowerSeries ℂ_[p] := PowerSeries.infProdOneAdd (dworkTailFactor hζ)
  have hA_norm (m : ℕ) : ‖PowerSeries.coeff m A‖ ≤ ‖ζ - 1‖ ^ m := by
    dsimp only [A]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, norm_mul, norm_pow,
      norm_dworkUniformizer hζ, ← hζ.norm_sub_one_padicComplex]
    set q : ℚ := PowerSeries.coeff m (PowerSeries.artinHasseExp p)
    have hq_norm : ‖algebraMap ℚ ℂ_[p] q‖ ≤ 1 := by
      have hqr : algebraMap ℚ ℂ_[p] q = (q : ℂ_[p]) := map_ratCast (algebraMap ℚ ℂ_[p]) q
      rw [hqr, ← PadicInt.GrossKoblitz.toPadicComplex_ofRat q
        (PowerSeries.not_dvd_den_coeff_artinHasseExp m)]
      exact PadicInt.norm_toPadicComplex_le_one _
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) m) hq_norm
  have hB0 : PowerSeries.coeff 0 B = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.constantCoeff_infProdOneAdd_eq_one
      (hasCofiniteOrderTendsto_dworkTailFactor hζ) (constantCoeff_dworkTailFactor hζ)
  have hB_ge2 (d : ℕ) (hd : 1 ≤ d) : ‖PowerSeries.coeff d B‖ ≤ ε := by
    classical
    let s := ((hasCofiniteOrderTendsto_dworkTailFactor hζ).finite_active d).toFinset
    rw [PowerSeries.coeff_infProdOneAdd_eq_coeff_prod
      (hasCofiniteOrderTendsto_dworkTailFactor hζ) (s := s)
      (fun k hk ↦
        ((hasCofiniteOrderTendsto_dworkTailFactor hζ).finite_active d).mem_toFinset.mpr hk)]
    have hprod : ∀ t : Finset ℕ,
        (∀ m, ‖PowerSeries.coeff m (∏ k ∈ t, (1 + dworkTailFactor hζ k))‖ ≤ 1) ∧
        (∀ m, 1 ≤ m → ‖PowerSeries.coeff m (∏ k ∈ t, (1 + dworkTailFactor hζ k))‖ ≤ ε) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
        · rcases eq_or_ne m 0 with rfl | hmz
          · simp [PowerSeries.coeff_one]
          · simp [PowerSeries.coeff_one, hmz]
        · rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right (by omega), norm_zero]
          exact hε0
      | insert a t ha ih =>
        have hfac1 (m : ℕ) : ‖PowerSeries.coeff m (1 + dworkTailFactor hζ a)‖ ≤ 1 := by
          rcases eq_or_ne m 0 with rfl | hmz
          · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dworkTailFactor]
          · rw [map_add, PowerSeries.coeff_one, ite_eq_right hmz, zero_add]
            exact ((norm_coeff_dworkTailFactor_bounds hζ a m).1 (by omega)).trans hε1
        refine ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
        · rw [Finset.prod_insert ha]
          simpa using PowerSeries.norm_coeff_mul_le zero_le_one
            (fun j ↦ by simpa using hfac1 j) (fun j ↦ by simpa using ih.1 j) m
        · rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun ij hij ↦ ?_
          rw [norm_mul]
          rcases eq_or_ne ij.1 0 with hij1 | hij1
          · have hij2 : ij.2 = m := by have := Finset.mem_antidiagonal.mp hij; omega
            rw [hij1, hij2, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_one,
              constantCoeff_dworkTailFactor, add_zero, norm_one, one_mul]
            exact ih.2 m hm
          · rw [map_add, PowerSeries.coeff_one, ite_eq_right hij1, zero_add]
            calc ‖PowerSeries.coeff ij.1 (dworkTailFactor hζ a)‖ *
                  ‖PowerSeries.coeff ij.2 (∏ k ∈ t, (1 + dworkTailFactor hζ k))‖
                ≤ ε * 1 := mul_le_mul ((norm_coeff_dworkTailFactor_bounds hζ a ij.1).1 (by omega))
                    (ih.1 ij.2) (norm_nonneg _) hε0
              _ = ε := mul_one ε
    exact (hprod s).2 d hd
  rw [dworkThetaSeries_eq_artinHasse_mul_infProd hζ, PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun ij hij ↦ ?_
  rw [norm_mul]
  rcases eq_or_ne ij.2 0 with hij2 | hij2
  · have hij1 : ij.1 = n := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [hij2, hij1, hB0, norm_one, mul_one]
    exact (hA_norm n).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hζ.norm_sub_one_padicComplex_lt_one.le hn)
  · calc ‖PowerSeries.coeff ij.1 A‖ * ‖PowerSeries.coeff ij.2 B‖
        ≤ (‖ζ - 1‖ ^ ij.1) * ε :=
          mul_le_mul (hA_norm ij.1) (hB_ge2 ij.2 (by omega)) (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (norm_nonneg _) hζ.norm_sub_one_padicComplex_lt_one.le) hε0
      _ = ε := one_mul ε

/-- **Overconvergent coefficient decay of Dwork's splitting series**: for every `n : ℕ`,
`‖coeff n θ_π‖ ≤ p ^ (-((p - 1) / p ^ 2) * n)`. -/
theorem norm_coeff_dworkThetaSeries_le {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (n : ℕ) :
    ‖PowerSeries.coeff n (dworkThetaSeries p (dworkUniformizer hζ))‖ ≤
      (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ)) := by
  set r₀ : ℝ := (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hr₀_nonneg : 0 ≤ r₀ := (Real.rpow_pos_of_pos hp_pos_r _).le
  have hr₀_pow : r₀ ^ n = (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ)) := by
    rw [← Real.rpow_natCast r₀ n, ← Real.rpow_mul hp_pos_r.le]
  rw [← hr₀_pow, dworkThetaSeries_eq_artinHasse_mul_infProd hζ]
  refine PowerSeries.norm_coeff_mul_le hr₀_nonneg (fun m ↦ ?_) (fun m ↦ ?_) n
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, norm_mul, norm_pow,
      norm_dworkUniformizer hζ]
    set q : ℚ := PowerSeries.coeff m (PowerSeries.artinHasseExp p)
    have hq_norm : ‖algebraMap ℚ ℂ_[p] q‖ ≤ 1 := by
      have hqr : algebraMap ℚ ℂ_[p] q = (q : ℂ_[p]) := map_ratCast (algebraMap ℚ ℂ_[p]) q
      rw [hqr, ← PadicInt.GrossKoblitz.toPadicComplex_ofRat q
        (PowerSeries.not_dvd_den_coeff_artinHasseExp m)]
      exact PadicInt.norm_toPadicComplex_le_one _
    have hπ_le_r₀ : (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) ≤ r₀ := by
      have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
      change (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) ≤ (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hneg1 : -1 / ((p : ℝ) - 1) = -(1 / ((p : ℝ) - 1)) := neg_div _ _
      change -1 / ((p : ℝ) - 1) ≤ -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
      rw [hneg1, neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hp_pos_r) (by linarith)]
      nlinarith
    calc ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ m * ‖algebraMap ℚ ℂ_[p] q‖
        ≤ ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ m * 1 :=
          mul_le_mul_of_nonneg_left hq_norm (by positivity)
      _ = ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ m := mul_one _
      _ ≤ r₀ ^ m := pow_le_pow_left₀ (by positivity) hπ_le_r₀ m
  · exact PowerSeries.norm_coeff_infProdOneAdd_le
      (hasCofiniteOrderTendsto_dworkTailFactor hζ) hr₀_nonneg
      (fun k m ↦ (norm_coeff_dworkTailFactor_bounds hζ k m).2)
      (constantCoeff_dworkTailFactor hζ) m

/-- **Overconvergence of Dwork's splitting series**: `dworkThetaSeries p (dworkUniformizer hζ)`
satisfies `PowerSeries.IsBoundedPadic (p ^ ((p - 1) / p ^ 2))` (`R_0 > 1`). -/
theorem isBoundedPadic_dworkThetaSeries {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    PowerSeries.IsBoundedPadic ((p : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ) ^ 2))
      (dworkThetaSeries p (dworkUniformizer hζ)) := by
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  refine (PowerSeries.isBoundedPadic_iff _ _).mpr ⟨1, zero_le_one, fun n ↦ ?_⟩
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hp_pos_r.le]
  calc ‖PowerSeries.coeff n (dworkThetaSeries p (dworkUniformizer hζ))‖ *
        (p : ℝ) ^ ((((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ))
      ≤ (p : ℝ) ^ (-(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ)) *
          (p : ℝ) ^ ((((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (norm_coeff_dworkThetaSeries_le hζ n)
          (Real.rpow_pos_of_pos hp_pos_r _).le
    _ = 1 := by
        rw [← Real.rpow_add hp_pos_r, show -(((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ) +
          (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (n : ℝ) = 0 by ring, Real.rpow_zero]

/-- Every coefficient of `dworkThetaSeries p (dworkUniformizer hζ)` lies in the cyclotomic
subfield `ℚ_[p](ζ) ⊆ ℂ_[p]`. -/
theorem coeff_dworkThetaSeries_mem_adjoin {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (n : ℕ) :
    PowerSeries.coeff n (dworkThetaSeries p (dworkUniformizer hζ)) ∈
      IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p]) := by
  let K := IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p])
  set π : ℂ_[p] := dworkUniformizer hζ
  have hπ_mem : π ∈ K := dworkUniformizer_mem_adjoin hζ
  set g : PowerSeries ℂ_[p] := π • (PowerSeries.X - PowerSeries.X ^ p)
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g, hp.out.ne_zero]
  have hg_mem (d : ℕ) : PowerSeries.coeff d g ∈ K := by
    dsimp only [g]
    rw [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs <;> simp [K.zero_mem, hπ_mem, K.neg_mem hπ_mem]
  have hg_pow_mem : ∀ k d : ℕ, PowerSeries.coeff d (g ^ k) ∈ K := by
    intro k
    induction k with
    | zero =>
      intro d
      rcases eq_or_ne d 0 with rfl | hdz
      · simp [PowerSeries.coeff_one, K.one_mem]
      · simp [PowerSeries.coeff_one, hdz, K.zero_mem]
    | succ k ih =>
      intro d
      rw [pow_succ, PowerSeries.coeff_mul]
      exact K.toSubfield.sum_mem fun ij _ ↦ K.mul_mem (ih ij.1) (hg_mem ij.2)
  rw [dworkThetaSeries_def, PowerSeries.coeff_subst_eq_sum_range _ hg0]
  refine K.toSubfield.sum_mem fun k _ ↦ ?_
  rw [smul_eq_mul, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  exact K.mul_mem (K.div_mem K.one_mem (K.natCast_mem k.factorial)) (hg_pow_mem k n)

private lemma isBoundedPadic_coe_polynomial {r : ℝ} (hr : 0 ≤ r) (P : Polynomial ℂ_[p]) :
    PowerSeries.IsBoundedPadic r (P : PowerSeries ℂ_[p]) := by
  let S : Finset ℕ := Finset.range (P.natDegree + 1)
  let M : ℝ := ∑ k ∈ S, ‖P.coeff k‖ * r ^ k
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr k)
  refine (PowerSeries.isBoundedPadic_iff r _).mpr ⟨M, hM, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  by_cases hn : n < P.natDegree + 1
  · exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr k))
      (Finset.mem_range.mpr hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    exact hM

private lemma ultrametricEval_coe_polynomial {r : ℝ} (hr : 0 < r) (P : Polynomial ℂ_[p])
    {t : ℂ_[p]} (ht : ‖t‖ < r) :
    PowerSeries.ultrametricEval (P : PowerSeries ℂ_[p]) t = P.eval t := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.coe_add,
      PowerSeries.ultrametricEval_add (isBoundedPadic_coe_polynomial hr.le P)
        (isBoundedPadic_coe_polynomial hr.le Q) ht,
      ihP, ihQ, Polynomial.eval_add]
  | monomial n a =>
    rw [Polynomial.coe_monomial, PowerSeries.ultrametricEval_def, Polynomial.eval_monomial,
      tsum_eq_single n]
    · rw [PowerSeries.coeff_monomial_same]
    · intro k hk
      rw [PowerSeries.coeff_monomial, ite_eq_right hk, zero_mul]

private lemma norm_pow_sub_one_add_mul_sub_one_le_sq {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (a : ℕ) :
    ‖ζ ^ a - (1 + (a : ℂ_[p]) * (ζ - 1))‖ ≤ ‖ζ - 1‖ ^ 2 := by
  have hζ_norm : ‖ζ‖ = 1 := (hζ.isOfFinOrder hp.out.ne_zero).norm_eq_one
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep : ζ ^ (a + 1) - (1 + ((a + 1 : ℕ) : ℂ_[p]) * (ζ - 1)) =
        ζ * (ζ ^ a - (1 + (a : ℂ_[p]) * (ζ - 1))) + (a : ℂ_[p]) * (ζ - 1) ^ 2 := by
      push_cast; ring
    rw [hstep]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, hζ_norm, one_mul]; exact ih
    · rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one ℂ_[p] a)
        (sq_nonneg ‖ζ - 1‖)).trans_eq (one_mul _)

/-- **Dwork's Teichmüller root-splitting evaluation**: for every `x : ZMod p`, evaluating
`dworkThetaSeries p (dworkUniformizer hζ)` at `teichmullerMulChar p x` yields
`AddChar.zmodChar p hζ.pow_eq_one x = ζ ^ x.val`. -/
theorem ultrametricEval_dworkThetaSeries_teichmullerMulChar {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (x : ZMod p) :
    PowerSeries.ultrametricEval (dworkThetaSeries p (dworkUniformizer hζ))
      (teichmullerMulChar p x) = AddChar.zmodChar p hζ.pow_eq_one x := by
  set π : ℂ_[p] := dworkUniformizer hζ
  set θ : PowerSeries ℂ_[p] := dworkThetaSeries p π
  set w : ℂ_[p] := teichmullerMulChar p x
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  set R₀ : ℝ := (p : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ) ^ 2)
  set R₁ : ℝ := (p : ℝ) ^ (1 / (p : ℝ))
  have hR₀_gt1 : 1 < R₀ := Real.one_lt_rpow (by linarith) (by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity)
  have hR₁_gt1 : 1 < R₁ := Real.one_lt_rpow (by linarith) (by positivity)
  set R : ℝ := min R₀ R₁
  have hR_gt1 : 1 < R := lt_min hR₀_gt1 hR₁_gt1
  have hw_le1 : ‖w‖ ≤ 1 := norm_teichmullerMulChar_le_one x
  have hw_lt_R : ‖w‖ < R := hw_le1.trans_lt hR_gt1
  have hw_lt_R₀ : ‖w‖ < R₀ := hw_le1.trans_lt hR₀_gt1
  have hθ_R : PowerSeries.IsBoundedPadic R θ :=
    (isBoundedPadic_dworkThetaSeries hζ).of_le (by linarith) (min_le_left _ _)
  let G : PowerSeries ℂ_[p] := PowerSeries.mk fun m ↦
    ((p : ℂ_[p]) * π) ^ (m + 1) * algebraMap ℚ ℂ_[p] (1 / ((m + 1).factorial : ℚ))
  let P_poly : Polynomial ℂ_[p] := Polynomial.X - Polynomial.X ^ p
  let Q : PowerSeries ℂ_[p] := G.subst (P_poly : PowerSeries ℂ_[p])
  have hP0 : PowerSeries.constantCoeff (P_poly : PowerSeries ℂ_[p]) = 0 := by
    simp [P_poly, hp.out.ne_zero]
  have hθp_eq : θ ^ p - 1 = (P_poly : PowerSeries ℂ_[p]) * Q := by
    have hc_arg : PowerSeries.constantCoeff
        (π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) = 0 := by
      simp [hp.out.ne_zero]
    have hpow : θ ^ p = (PowerSeries.exp ℂ_[p]).subst
        (((p : ℂ_[p]) * π) • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) := by
      rw [show θ = (PowerSeries.exp ℂ_[p]).subst
        (π • (PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p)) from rfl,
        ← PowerSeries.exp_subst_nsmul_of_constantCoeff_zero hc_arg p,
        ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul]
    have hshift : PowerSeries.rescale ((p : ℂ_[p]) * π) (PowerSeries.exp ℂ_[p]) - 1 =
        PowerSeries.X * G := by
      ext m
      rcases m with _ | m
      · have hcX : PowerSeries.coeff 0 (PowerSeries.X * G) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
            zero_mul]
        have hcE : PowerSeries.coeff 0 (PowerSeries.rescale ((p : ℂ_[p]) * π)
            (PowerSeries.exp ℂ_[p]) - 1) = 0 := by
          rw [map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_exp,
            Nat.factorial_zero, Nat.cast_one, div_one, map_one, PowerSeries.coeff_one,
            ite_eq_left rfl, sub_self]
        rw [hcE, hcX]
      · rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero,
          PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk]
    have hsub := congrArg (PowerSeries.subst (P_poly : PowerSeries ℂ_[p])) hshift
    have hP_subst : PowerSeries.HasSubst (P_poly : PowerSeries ℂ_[p]) :=
      .of_constantCoeff_zero' hP0
    have hP_coe : (P_poly : PowerSeries ℂ_[p]) =
        PowerSeries.X - (PowerSeries.X : PowerSeries ℂ_[p]) ^ p := by
      simp [P_poly]
    rw [PowerSeries.subst_sub hP_subst, PowerSeries.subst_one, PowerSeries.subst_mul hP_subst,
      PowerSeries.subst_X hP_subst, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (R := ℂ_[p]) (S := ℂ_[p]) (T := ℂ_[p])
        (PowerSeries.HasSubst.smul_X' _) hP_subst,
      PowerSeries.subst_smul hP_subst, PowerSeries.subst_X hP_subst] at hsub
    rw [hpow, ← hP_coe]
    exact hsub
  have hQ_R₁ : PowerSeries.IsBoundedPadic R₁ Q := by
    refine (PowerSeries.isBoundedPadic_iff R₁ Q).mpr ⟨1, zero_le_one, fun n ↦ ?_⟩
    rw [← Real.rpow_natCast R₁ n, ← Real.rpow_mul hp_pos_r.le]
    have hG_norm (k : ℕ) : ‖PowerSeries.coeff k G‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
      dsimp only [G]
      rw [PowerSeries.coeff_mk, norm_mul, norm_pow, norm_mul, PadicComplex.norm_p,
        norm_dworkUniformizer hζ, mul_pow, mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      have hcast : algebraMap ℚ ℂ_[p] (1 / ((k + 1).factorial : ℚ)) =
          algebraMap ℚ_[p] ℂ_[p] ((((k + 1).factorial : ℚ_[p])⁻¹)) := by
        rw [one_div, map_inv₀, map_natCast, map_inv₀, map_natCast]
      have hexp_eq : Padic.expRadius p = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) := by
        rw [Padic.expRadius_def, neg_div]
      rw [hcast, norm_algebraMap', ← hexp_eq, mul_comm]
      exact Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (k + 1)
    have hPk_norm : ∀ k d : ℕ, ‖PowerSeries.coeff d ((P_poly : PowerSeries ℂ_[p]) ^ k)‖ ≤ 1 := by
      intro k
      induction k with
      | zero =>
        intro d
        rcases eq_or_ne d 0 with rfl | hdz
        · simp [PowerSeries.coeff_one]
        · simp [PowerSeries.coeff_one, hdz]
      | succ k ih =>
        intro d
        rw [pow_succ]
        have hP_coeff_le (j : ℕ) : ‖PowerSeries.coeff j (P_poly : PowerSeries ℂ_[p])‖ ≤ 1 ^ j := by
          have h1 : PowerSeries.coeff j (P_poly : PowerSeries ℂ_[p]) =
              (if j = 1 then 1 else 0) - (if j = p then 1 else 0) := by
            simp only [P_poly, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_pow,
              map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
          rw [h1, one_pow]
          split_ifs <;> simp
        simpa only [one_pow] using PowerSeries.norm_coeff_mul_le zero_le_one
          (fun j ↦ (ih j).trans_eq (one_pow j).symm) hP_coeff_le d
    have hQ_coeff : ‖PowerSeries.coeff n Q‖ ≤ (p : ℝ) ^ (-(1 / (p : ℝ) * (n : ℝ))) := by
      dsimp only [Q]
      rw [PowerSeries.coeff_subst_eq_sum_range _ hP0]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
      rw [smul_eq_mul]
      by_cases hpk : p * k < n
      · have hdeg_le : (P_poly ^ k).natDegree ≤ p * k := by
          calc (P_poly ^ k).natDegree ≤ k * P_poly.natDegree := Polynomial.natDegree_pow_le
            _ ≤ k * p := Nat.mul_le_mul_left k (by
                dsimp only [P_poly]
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
                · rw [Polynomial.natDegree_X]; exact hp.out.pos
                · rw [Polynomial.natDegree_X_pow])
            _ = p * k := mul_comm k p
        rw [← Polynomial.coe_pow, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_le.trans_lt hpk), mul_zero, norm_zero]
        positivity
      · push Not at hpk
        rw [norm_mul]
        calc ‖PowerSeries.coeff k G‖ * ‖PowerSeries.coeff n ((P_poly : PowerSeries ℂ_[p]) ^ k)‖
            ≤ ((p : ℝ)⁻¹) ^ (k + 1) * 1 :=
              mul_le_mul (hG_norm k) (hPk_norm k n) (norm_nonneg _) (by positivity)
          _ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
              rw [mul_one, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_natCast _ (k + 1),
                ← Real.rpow_mul hp_pos_r.le, neg_one_mul]
          _ ≤ (p : ℝ) ^ (-(1 / (p : ℝ) * (n : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              rw [neg_le_neg_iff, one_div_mul_eq_div, div_le_iff₀ hp_pos_r]
              have hpk_r : (n : ℝ) ≤ (p : ℝ) * (k : ℝ) := by exact_mod_cast hpk
              push_cast
              nlinarith
    calc ‖PowerSeries.coeff n Q‖ * (p : ℝ) ^ (1 / (p : ℝ) * (n : ℝ))
        ≤ (p : ℝ) ^ (-(1 / (p : ℝ) * (n : ℝ))) * (p : ℝ) ^ (1 / (p : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ_coeff (by positivity)
      _ = 1 := by rw [← Real.rpow_add hp_pos_r, neg_add_cancel, Real.rpow_zero]
  have hQ_R : PowerSeries.IsBoundedPadic R Q := hQ_R₁.of_le (by linarith) (min_le_right _ _)
  have hP_root : P_poly.IsRoot w := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact sub_eq_zero.mpr (teichmullerMulChar_pow_prime x).symm
  obtain ⟨P_quot, hP_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hP_root
  have hθp_fac : θ ^ p - 1 =
      ((Polynomial.X - Polynomial.C w : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
        ((P_quot : PowerSeries ℂ_[p]) * Q) := by
    rw [hθp_eq, hP_fac, Polynomial.coe_mul, mul_assoc]
  have heval_pow : (PowerSeries.ultrametricEval θ w) ^ p = 1 := by
    have h1 := congrArg (fun F ↦ PowerSeries.ultrametricEval F w) hθp_fac
    have h_lhs : PowerSeries.ultrametricEval (θ ^ p - 1) w =
        (PowerSeries.ultrametricEval θ w) ^ p - 1 := by
      rw [PowerSeries.ultrametricEval_sub (hθ_R.pow (by linarith) p)
        (PowerSeries.IsBoundedPadic.one R) hw_lt_R,
        PowerSeries.ultrametricEval_pow hθ_R hw_lt_R, PowerSeries.ultrametricEval_one]
    have h_rhs : PowerSeries.ultrametricEval
        (((Polynomial.X - Polynomial.C w : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
          ((P_quot : PowerSeries ℂ_[p]) * Q)) w = 0 := by
      rw [PowerSeries.ultrametricEval_mul (isBoundedPadic_coe_polynomial (by linarith) _)
        ((isBoundedPadic_coe_polynomial (by linarith) P_quot).mul (by linarith) hQ_R) hw_lt_R,
        ultrametricEval_coe_polynomial (by linarith) (Polynomial.X - Polynomial.C w) hw_lt_R]
      simp
    rw [h_lhs, h_rhs] at h1
    exact sub_eq_zero.mp h1
  set lam : ℂ_[p] := ζ - 1
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt))
  have hlam_lt : ‖lam‖ < 1 := hζ.norm_sub_one_padicComplex_lt_one
  have hsum_θ : Summable (fun n : ℕ ↦ PowerSeries.coeff n θ * w ^ n) :=
    (isBoundedPadic_dworkThetaSeries hζ).summable hw_lt_R₀
  have htail_θ : ‖PowerSeries.ultrametricEval θ w - (1 + π * w)‖ ≤ ‖lam‖ ^ 2 := by
    have hsplit := (hsum_θ.sum_add_tsum_nat_add 2).symm
    rw [PowerSeries.ultrametricEval_def, hsplit, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      coeff_zero_dworkThetaSeries, coeff_one_dworkThetaSeries, add_sub_cancel_left]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (sq_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff (k + 2) θ‖ * ‖w‖ ^ (k + 2)
        ≤ ‖lam‖ ^ 2 * 1 := mul_le_mul (norm_coeff_dworkThetaSeries_le_sq_of_two_le hζ (by omega))
            (pow_le_one₀ (norm_nonneg w) hw_le1) (pow_nonneg (norm_nonneg w) _) (sq_nonneg _)
      _ = ‖lam‖ ^ 2 := mul_one _
  set a : ℕ := x.val
  have hw_sub_a : ‖w - (a : ℂ_[p])‖ ≤ ‖lam‖ := by
    set z : ℤ_[p] := PadicInt.teichmullerMulChar p x - (a : ℤ_[p])
    have hz_mod : z.toZMod = 0 := by simp [z, a]
    obtain ⟨q, hq⟩ := (PadicInt.toZMod_eq_zero_iff_dvd z).mp hz_mod
    have hw_z : w - (a : ℂ_[p]) = PadicInt.toPadicComplex p z := by simp [w, z]
    rw [hw_z, PadicInt.norm_toPadicComplex, hq, norm_mul, PadicInt.norm_p]
    have hpinv : (p : ℝ)⁻¹ = ‖lam‖ ^ (p - 1) := by
      rw [← PadicComplex.norm_p p, ← hζ.norm_sub_one_pow_prime_sub_one]
    rw [hpinv]
    exact (mul_le_of_le_one_right (pow_nonneg hlam_pos.le _) q.norm_le_one).trans
      (pow_le_of_le_one hlam_pos.le hlam_lt.le (Nat.sub_ne_zero_of_lt hp.out.one_lt))
  have hlin_diff : ‖(1 + π * w) - (1 + (a : ℂ_[p]) * lam)‖ ≤ ‖lam‖ ^ 2 := by
    have hrew : (1 + π * w) - (1 + (a : ℂ_[p]) * lam) =
        π * (w - (a : ℂ_[p])) + (a : ℂ_[p]) * (π - lam) := by ring
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_dworkUniformizer hζ, ← hζ.norm_sub_one_padicComplex, sq]
      exact mul_le_mul_of_nonneg_left hw_sub_a hlam_pos.le
    · rw [norm_mul]
      have hterm2 := mul_le_mul_of_nonneg_left (norm_dworkUniformizer_sub_le hζ)
        (norm_nonneg (a : ℂ_[p]))
      have hterm3 : ‖(a : ℂ_[p])‖ * ‖ζ - 1‖ ^ 2 ≤ 1 * ‖lam‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one ℂ_[p] a)
          (sq_nonneg ‖lam‖)
      exact hterm2.trans (hterm3.trans_eq (one_mul _))
  have hζa_diff : ‖(1 + (a : ℂ_[p]) * lam) - ζ ^ a‖ ≤ ‖lam‖ ^ 2 := by
    rw [norm_sub_rev]
    exact norm_pow_sub_one_add_mul_sub_one_le_sq hζ a
  have htotal_le : ‖PowerSeries.ultrametricEval θ w - ζ ^ a‖ ≤ ‖lam‖ ^ 2 := by
    rw [show PowerSeries.ultrametricEval θ w - ζ ^ a =
      (PowerSeries.ultrametricEval θ w - (1 + π * w)) +
        ((1 + π * w) - (1 + (a : ℂ_[p]) * lam)) +
        ((1 + (a : ℂ_[p]) * lam) - ζ ^ a) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le htail_θ hlin_diff)) hζa_diff)
  have htotal_lt : ‖PowerSeries.ultrametricEval θ w - ζ ^ a‖ < ‖lam‖ :=
    htotal_le.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right hlam_pos hlam_lt)
  rw [AddChar.zmodChar_apply]
  change PowerSeries.ultrametricEval θ w = ζ ^ a
  by_contra hne
  have hζ_norm : ‖ζ‖ = 1 := (hζ.isOfFinOrder hp.out.ne_zero).norm_eq_one
  have hζa_norm : ‖ζ ^ a‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
  have hζa_ne : ζ ^ a ≠ 0 := norm_ne_zero_iff.mp (by rw [hζa_norm]; exact one_ne_zero)
  set ξ : ℂ_[p] := PowerSeries.ultrametricEval θ w / ζ ^ a
  have hξ_pow : ξ ^ p = 1 := by
    rw [div_pow, heval_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, div_one]
  have hξ_ne1 : ξ ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hζa_ne).mp h1)
  have hξ_prim : IsPrimitiveRoot ξ p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hξ_pow hξ_ne1)
  have hdist_eq : ‖PowerSeries.ultrametricEval θ w - ζ ^ a‖ = ‖lam‖ := by
    have hsub : PowerSeries.ultrametricEval θ w - ζ ^ a = (ξ - 1) * ζ ^ a := by
      dsimp only [ξ]; rw [sub_mul, div_mul_cancel₀ _ hζa_ne, one_mul]
    rw [hsub, norm_mul, hζa_norm, mul_one]
    exact hξ_prim.norm_sub_one_eq hζ
  exact htotal_lt.ne hdist_eq

/-- For every `j : ℕ`, the arithmetic-progression coefficient series
`n ↦ coeff (j + (p - 1) * n) (dworkThetaSeries p (dworkUniformizer hζ))` is summable in
`ℂ_[p]`. -/
theorem summable_coeff_dworkThetaSeries_arithProg {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (j : ℕ) :
    Summable (fun n : ℕ ↦
      PowerSeries.coeff (j + (p - 1) * n) (dworkThetaSeries p (dworkUniformizer hζ))) := by
  have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have h1_lt : ‖(1 : ℂ_[p])‖ < (p : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    rw [norm_one]
    exact Real.one_lt_rpow (by linarith) (by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity)
  have hsum_all : Summable (fun m : ℕ ↦
      PowerSeries.coeff m (dworkThetaSeries p (dworkUniformizer hζ))) := by
    simpa using (isBoundedPadic_dworkThetaSeries hζ).summable h1_lt
  have hinj : Function.Injective (fun n : ℕ ↦ j + (p - 1) * n) := fun n₁ n₂ h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.add_left_cancel h)
  exact hsum_all.comp_injective hinj

/-- **Fourier--Teichmüller Gauss-sum series expansion**: for every `j ≤ p - 2`,
`g(ω_p⁻¹ ^ j, ψ_ζ) = (p - 1) * ∑' n, coeff (j + (p - 1) * n) θ_π`. -/
theorem gaussSum_teichmullerMulChar_inv_pow_eq_mul_tsum {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) {j : ℕ} (hj : j ≤ p - 2) :
    gaussSum ((teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one) =
      (p - 1 : ℂ_[p]) * ∑' n : ℕ,
        PowerSeries.coeff (j + (p - 1) * n) (dworkThetaSeries p (dworkUniformizer hζ)) := by
  classical
  set θ : PowerSeries ℂ_[p] := dworkThetaSeries p (dworkUniformizer hζ)
  set ψ : AddChar (ZMod p) ℂ_[p] := AddChar.zmodChar p hζ.pow_eq_one
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hj_lt : j < p - 1 := by have := hp.out.two_le; omega
  have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  set R₀ : ℝ := (p : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ) ^ 2)
  have hR₀_gt1 : 1 < R₀ := Real.one_lt_rpow (by linarith) (by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity)
  have hsum_units (χ : MulChar (ZMod p) ℂ_[p]) (f : ZMod p → ℂ_[p]) :
      (∑ x : ZMod p, χ x * f x) = ∑ u : (ZMod p)ˣ, χ (u : ZMod p) * f (u : ZMod p) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map
      ⟨Units.val, fun _ _ h ↦ Units.ext h⟩))]
    · rw [Finset.sum_map]; rfl
    · intro x _ hx_not
      have hx_nu : ¬ IsUnit x := fun hu ↦ hx_not (Finset.mem_map.mpr ⟨hu.unit, Finset.mem_univ _,
        hu.unit_spec⟩)
      rw [χ.map_nonunit hx_nu, zero_mul]
  rw [gaussSum, hsum_units]
  have hterm_u (u : (ZMod p)ˣ) :
      ((teichmullerMulChar p)⁻¹ ^ j) (u : ZMod p) * ψ (u : ZMod p) =
        ∑' m : ℕ, PowerSeries.coeff m θ *
          (((teichmullerMulChar p)⁻¹ ^ j * teichmullerMulChar p ^ m) (u : ZMod p)) := by
    have hw_lt : ‖teichmullerMulChar p (u : ZMod p)‖ < R₀ :=
      (norm_teichmullerMulChar_le_one _).trans_lt hR₀_gt1
    rw [← ultrametricEval_dworkThetaSeries_teichmullerMulChar hζ (u : ZMod p),
      PowerSeries.ultrametricEval_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hpow : (teichmullerMulChar p ^ m) (u : ZMod p) =
        teichmullerMulChar p (u : ZMod p) ^ m := by
      cases m with
      | zero => simp
      | succ m => rw [MulChar.pow_apply' _ (Nat.succ_ne_zero m)]
    change ((teichmullerMulChar p)⁻¹ ^ j) (u : ZMod p) *
        (PowerSeries.coeff m θ * teichmullerMulChar p (u : ZMod p) ^ m) =
      PowerSeries.coeff m θ *
        (((teichmullerMulChar p)⁻¹ ^ j * teichmullerMulChar p ^ m) (u : ZMod p))
    rw [MulChar.mul_apply, hpow]
    ring
  simp_rw [hterm_u]
  have hsum_u (u : (ZMod p)ˣ) :
      Summable (fun m : ℕ ↦ PowerSeries.coeff m θ *
        (((teichmullerMulChar p)⁻¹ ^ j * teichmullerMulChar p ^ m) (u : ZMod p))) := by
    have hw_lt : ‖teichmullerMulChar p (u : ZMod p)‖ < R₀ :=
      (norm_teichmullerMulChar_le_one _).trans_lt hR₀_gt1
    have hs := ((isBoundedPadic_dworkThetaSeries hζ).summable hw_lt).mul_left
      (((teichmullerMulChar p)⁻¹ ^ j) (u : ZMod p))
    refine hs.congr fun m ↦ ?_
    have hpow : (teichmullerMulChar p ^ m) (u : ZMod p) =
        teichmullerMulChar p (u : ZMod p) ^ m := by
      cases m with
      | zero => simp
      | succ m => rw [MulChar.pow_apply' _ (Nat.succ_ne_zero m)]
    change ((teichmullerMulChar p)⁻¹ ^ j) (u : ZMod p) *
        (PowerSeries.coeff m θ * teichmullerMulChar p (u : ZMod p) ^ m) =
      PowerSeries.coeff m θ *
        (((teichmullerMulChar p)⁻¹ ^ j * teichmullerMulChar p ^ m) (u : ZMod p))
    rw [MulChar.mul_apply, hpow]
    ring
  rw [← Summable.tsum_finsetSum (fun u _ ↦ hsum_u u)]
  simp_rw [← Finset.mul_sum]
  have horth (m : ℕ) :
      (∑ u : (ZMod p)ˣ,
        (((teichmullerMulChar p)⁻¹ ^ j * teichmullerMulChar p ^ m) (u : ZMod p))) =
      if m % (p - 1) = j then (p - 1 : ℂ_[p]) else 0 := by
    set χ : MulChar (ZMod p) ℂ_[p] := (teichmullerMulChar p)⁻¹ ^ j * teichmullerMulChar p ^ m
    have h1 : (∑ u : (ZMod p)ˣ, χ (u : ZMod p)) = ∑ x : ZMod p, χ x := by
      simpa only [mul_one] using (hsum_units χ (fun _ ↦ 1)).symm
    have hχ_one_iff : χ = 1 ↔ m % (p - 1) = j := by
      dsimp only [χ]
      rw [inv_pow, inv_mul_eq_one, eq_comm, pow_eq_pow_iff_modEq,
        orderOf_teichmullerMulChar p, Nat.ModEq, Nat.mod_eq_of_lt hj_lt]
    rw [h1]
    split_ifs with hmod
    · rw [hχ_one_iff.mpr hmod]
      have h1sum : ∑ x : ZMod p, (1 : MulChar (ZMod p) ℂ_[p]) x =
          ∑ _u : (ZMod p)ˣ, (1 : ℂ_[p]) := by
        simp
      rw [h1sum]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        Nat.totient_prime hp.out, nsmul_eq_mul, mul_one,
        Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    · exact MulChar.sum_eq_zero_of_ne_one (mt hχ_one_iff.mp hmod)
  simp_rw [horth]
  let idx : ℕ → ℕ := fun n ↦ j + (p - 1) * n
  have hidx_inj : Function.Injective idx := fun n₁ n₂ h ↦
    Nat.eq_of_mul_eq_mul_left hp1_pos (Nat.add_left_cancel h)
  have hsupp : Function.support
      (fun m : ℕ ↦
        PowerSeries.coeff m θ * (if m % (p - 1) = j then (p - 1 : ℂ_[p]) else 0)) ⊆
      Set.range idx := by
    intro m hm
    rw [Function.mem_support] at hm
    by_contra hm_not
    have hne : m % (p - 1) ≠ j := fun hmod ↦ hm_not ⟨m / (p - 1), by
      dsimp only [idx]; rw [← hmod, Nat.mod_add_div]⟩
    exact hm (by rw [ite_eq_right hne, mul_zero])
  rw [← hidx_inj.tsum_eq hsupp]
  have hmod_idx (n : ℕ) : (idx n) % (p - 1) = j := by
    dsimp only [idx]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
  have hrhs : (∑' n : ℕ, PowerSeries.coeff (idx n) θ *
      (if (idx n) % (p - 1) = j then (p - 1 : ℂ_[p]) else 0)) =
      (p - 1 : ℂ_[p]) * ∑' n : ℕ, PowerSeries.coeff (idx n) θ := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; rw [ite_eq_left (hmod_idx n), mul_comm]
  exact hrhs

/-! ### 3. Concrete Dyadic Witness (`p = 2`) -/

/-- `-1` is a primitive `2`-nd root of unity in `ℂ_[2]`. -/
theorem isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℂ_[2]) 2 := by
  simp

/-- At `p = 2` and `ζ = -1`, Dwork's uniformizer in `ℂ_[2]` equals `-2`. -/
@[simp, grind =]
theorem dworkUniformizer_two_neg_one :
    dworkUniformizer isPrimitiveRoot_neg_one_two = (-2 : ℂ_[2]) := by
  symm
  refine eq_dworkUniformizer_of_isDworkUniformizer isPrimitiveRoot_neg_one_two ?_
  rw [isDworkUniformizer_iff]
  refine ⟨by norm_num, ?_⟩
  rw [show (-1 : ℂ_[2]) - 1 = -2 by norm_num, sub_self, norm_zero]; exact sq_nonneg _

/-- Concrete `2`-adic evaluation of Dwork's non-polynomial splitting series
`θ_{-2}(X) = exp(-2(X - X^2))` at `X = 1`: in `ℂ_[2]`, `θ_{-2}(1) = -1`. -/
theorem ultrametricEval_dworkThetaSeries_two_one :
    PowerSeries.ultrametricEval (dworkThetaSeries 2 (-2 : ℂ_[2])) 1 = -1 := by
  have h := ultrametricEval_dworkThetaSeries_teichmullerMulChar isPrimitiveRoot_neg_one_two 1
  rw [dworkUniformizer_two_neg_one, map_one, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl,
    zmodChar_natCast isPrimitiveRoot_neg_one_two 1, pow_one] at h
  exact h

end DworkThetaSeries

end PaperLib.PadicComplex
