module

public import PaperLib.NumberTheory.ModularForms.EtaQuotient
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Expand

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Cusp Orders (Ligozat's Formula) and Integral `q`-Expansions of Eta Quotients

This module complements `PaperLib.NumberTheory.ModularForms.EtaQuotient` with the cusp-level
and `q`-expansion theory for Dedekind eta quotients
$$\eta_{r, N}(\tau) = \prod_{d \mid N} \eta(d\tau)^{r(d)}$$
on the upper half-plane $\mathbb{H}$:

1. **Ligozat's cusp-order formula and cusp boundedness/vanishing**:
   * `ligozatCuspOrder r N c`: the unnormalized cusp order
     $\sum_{d \mid N} \frac{\gcd(d, c)^2}{24 d}\,r(d)$ at a cusp with denominator $c$;
   * `tendsto_norm_etaQuotient_slash_SL`: exact asymptotic growth/decay
     $\|(\eta_{r,N} \mid_k \gamma)(\tau)\| / \exp(-2\pi \cdot \mathrm{ligozatCuspOrder}(r, N,
     |\gamma_{10}|) \cdot \mathrm{Im}\,\tau) \to C_\gamma > 0$ as
     $\mathrm{Im}\,\tau \to \infty$ for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$;
   * `etaQuotient_isBoundedAt_cusps` and `etaQuotient_isZeroAt_cusps`: boundedness (resp.
     vanishing) at every cusp of $\mathrm{SL}_2(\mathbb{Z})$ (and hence of every arithmetic
     subgroup, such as $\Gamma_0(N)$) whenever $\mathrm{ligozatCuspOrder}(r, N, c) \ge 0$
     (resp. $> 0$) for all $c \mid N$.
2. **Formal integral `q`-expansion at $\infty$**:
   * `eulerProductSeries R`: the formal Euler product $\prod_{n \ge 1} (1 - X^n) \in R\llbracket
     X \rrbracket$ (a unit over every commutative ring $R$);
   * `etaQuotientSeries r N v`: the integral power series
     $X^v \prod_{d \mid N} (\prod_{n \ge 1} (1 - X^{dn}))^{r(d)} \in \mathbb{Z}\llbracket X
     \rrbracket$;
   * `etaQuotient_eq_qParam_zpow_mul_tprod`, `etaQuotient_qExpansion_eq`,
     `etaQuotient_qExpansion_int_coeff`, `etaQuotient_qExpansion_coeff_of_lt`, and
     `etaQuotient_qExpansion_coeff_leading`: when $\sum_{d \mid N} d\,r(d) = 24v$ with
     $v \in \mathbb{N}$, the width-$1$ `q`-expansion of $\eta_{r,N}$ is the image of
     `etaQuotientSeries r N v` in $\mathbb{C}\llbracket X \rrbracket$, so every coefficient is an
     integer, all coefficients below $q^v$ vanish, and the coefficient of $q^v$ equals $1$.

## Main declarations

* `PaperLib.ModularForm.ligozatCuspOrder`,
  `PaperLib.ModularForm.tendsto_norm_etaQuotient_slash_SL`,
  `PaperLib.ModularForm.etaQuotient_isBoundedAt_cusps`,
  `PaperLib.ModularForm.etaQuotient_isZeroAt_cusps`.
* `PaperLib.ModularForm.eulerProductSeries`, `PaperLib.ModularForm.isUnit_eulerProductSeries`,
  `PaperLib.ModularForm.etaQuotientSeries`,
  `PaperLib.ModularForm.etaQuotient_eq_qParam_zpow_mul_tprod`,
  `PaperLib.ModularForm.etaQuotient_qExpansion_eq`,
  `PaperLib.ModularForm.etaQuotient_qExpansion_int_coeff`,
  `PaperLib.ModularForm.etaQuotient_qExpansion_coeff_of_lt`,
  `PaperLib.ModularForm.etaQuotient_qExpansion_coeff_leading`.

## Source correspondence

Reusable number-theory infrastructure for Ligozat's cusp-order formula and integral `q`-expansions
of Dedekind eta quotients (Ligozat 1975; Ono, *The Web of Modularity*, Ch. 1, Theorem 1.65).

## References

* Frits Beukers, Wei-Lun Tsai, Dongxi Ye, *Lucas congruences using modular forms*,
  arXiv:2408.16616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup Topology
open UpperHalfPlane hiding I
open ModularForm
open scoped MatrixGroups ModularForm PowerSeries Real

namespace PaperLib.ModularForm

/-! ### 1. Ligozat's Cusp-Order Formula and Cusp Boundedness / Vanishing -/

/-- Ligozat's unnormalized cusp order at a cusp with denominator `c : ℕ`:
`∑ d ∈ N.divisors, (Nat.gcd d c : ℚ) ^ 2 / (24 * d) * r d`.
Multiplying by the cusp width `N / gcd(N, c ^ 2)` gives the actual vanishing order in the local
cusp parameter `q_{w_c}`. -/
def ligozatCuspOrder (r : ℕ → ℤ) (N c : ℕ) : ℚ :=
  ∑ d ∈ N.divisors, ((Nat.gcd d c : ℚ) ^ 2 / (24 * (d : ℚ))) * (r d : ℚ)

/-- Defining formula for `PaperLib.ModularForm.ligozatCuspOrder`. -/
theorem ligozatCuspOrder_def (r : ℕ → ℤ) (N c : ℕ) :
    ligozatCuspOrder r N c =
      ∑ d ∈ N.divisors, ((Nat.gcd d c : ℚ) ^ 2 / (24 * (d : ℚ))) * (r d : ℚ) := by
  rw [ligozatCuspOrder]

private lemma finset_prod_zpow_const' {ι α : Type*} [CommGroupWithZero α] (s : Finset ι)
    {a : α} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ ha]

private lemma im_ofReal_mul_add_ofReal {r x : ℝ} (hr : 0 < r) (τ : ℍ) :
    0 < ((r : ℂ) * (τ : ℂ) + (x : ℂ)).im := by
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
    zero_mul, add_zero, add_zero]
  exact mul_pos hr τ.im_pos

private lemma coe_SL_entry_C' (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((γ : GL (Fin 2) ℝ) i j : ℝ) : ℂ) = (γ i j : ℂ) := by
  simp

/-- Matrix factorization for a cusp `γ ∈ SL(2, ℤ)` and a divisor `d > 0`:
writing `g = gcd(d, |c|)`, there exist `γ' ∈ SL(2, ℤ)` and `x : ℝ` such that
`d * (γ • τ) = γ' • ((g ^ 2 / d) * τ + x)` and
`‖denom γ' ((g ^ 2 / d) * τ + x)‖ = (g / d) * ‖denom γ τ‖`. -/
private lemma cusp_divisor_factor (d : ℕ) (hd : 0 < d) (γ : SL(2, ℤ)) :
    ∃ (γ' : SL(2, ℤ)) (x : ℝ),
      let g : ℕ := Nat.gcd d (γ 1 0).natAbs
      let r : ℝ := ((g : ℝ) ^ 2) / (d : ℝ)
      (∀ τ : ℍ, (d : ℂ) * ((γ • τ : ℍ) : ℂ) =
        ((γ' • (⟨(r : ℂ) * (τ : ℂ) + (x : ℂ), by
          have hr : 0 < r := div_pos (pow_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hd)) 2)
            (Nat.cast_pos.mpr hd)
          simpa [Complex.add_im, Complex.mul_im] using mul_pos hr τ.im_pos⟩ : ℍ) : ℍ) : ℂ)) ∧
      (∀ τ : ℍ, ‖denom γ' (⟨(r : ℂ) * (τ : ℂ) + (x : ℂ), by
          have hr : 0 < r := div_pos (pow_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hd)) 2)
            (Nat.cast_pos.mpr hd)
          simpa [Complex.add_im, Complex.mul_im] using mul_pos hr τ.im_pos⟩ : ℍ)‖ =
        ((g : ℝ) / (d : ℝ)) * ‖denom γ τ‖) := by
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set d₀ := γ 1 1
  set g : ℕ := Nat.gcd d c.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hdet : a * d₀ - b * c = 1 := by simpa only [Matrix.det_fin_two] using γ.det_coe
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d c.natAbs
  have hg_dvd_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right d c.natAbs)
  set A : ℤ := ((d / g : ℕ) : ℤ) * a
  set C : ℤ := c / (g : ℤ)
  have hcop : IsCoprime A C := by
    have hcop1 : IsCoprime ((d / g : ℕ) : ℤ) C := by
      have h1 : Nat.Coprime (d / g) (c.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hC_abs : C.natAbs = c.natAbs / g := by
        dsimp only [C]; rw [Int.natAbs_ediv_of_dvd hg_dvd_c, Int.natAbs_natCast]
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, hC_abs]
      exact Nat.coprime_iff_gcd_eq_one.mp h1
    have hcop2 : IsCoprime a C := by
      have hcop_ac : IsCoprime a c := ⟨d₀, -b, by linear_combination hdet⟩
      rw [← Int.mul_ediv_cancel' hg_dvd_c] at hcop_ac
      exact hcop_ac.of_mul_right_right
    exact hcop1.mul_left hcop2
  obtain ⟨u, v, huv⟩ := hcop
  set γ' : SL(2, ℤ) := ⟨!![A, -v; C, u], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  set B : ℤ := u * (d : ℤ) * b + v * d₀
  have hd_eq : (d : ℤ) = (g : ℤ) * ((d / g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
  have hc_eq : c = (g : ℤ) * C := (Int.mul_ediv_cancel' hg_dvd_c).symm
  have h00_Z : (d : ℤ) * a = A * (g : ℤ) := by dsimp only [A]; linear_combination a * hd_eq
  have hCd : C * (d : ℤ) = ((d / g : ℕ) : ℤ) * c := by
    rw [hd_eq, hc_eq]; ring
  have h01_Z : (d : ℤ) * b = A * B + (-v) * ((d / g : ℕ) : ℤ) := by
    have h1 : A * u + C * v = 1 := by linear_combination huv
    dsimp only [A, B] at h1 ⊢
    linear_combination -(d : ℤ) * b * h1 - ((d / g : ℕ) : ℤ) * v * hdet + (v * b) * hCd
  have h10_Z : c = C * (g : ℤ) := by linear_combination hc_eq
  have h11_Z : d₀ = C * B + u * ((d / g : ℕ) : ℤ) := by
    have h1 : A * u + C * v = 1 := by linear_combination huv
    dsimp only [A, B] at h1 ⊢
    linear_combination -d₀ * h1 + ((d / g : ℕ) : ℤ) * u * hdet - (u * b) * hCd
  have h00C : (d : ℂ) * (a : ℂ) = (A : ℂ) * (g : ℂ) := by exact_mod_cast h00_Z
  have h01C : (d : ℂ) * (b : ℂ) = (A : ℂ) * (B : ℂ) + ((-v : ℤ) : ℂ) * ((d / g : ℕ) : ℂ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℂ) h01_Z
  have h10C : (c : ℂ) = (C : ℂ) * (g : ℂ) := by exact_mod_cast h10_Z
  have h11C : (d₀ : ℂ) = (C : ℂ) * (B : ℂ) + (u : ℂ) * ((d / g : ℕ) : ℂ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℂ) h11_Z
  set x : ℝ := (B : ℝ) / ((d / g : ℕ) : ℝ)
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hdgR_pos : (0 : ℝ) < ((d / g : ℕ) : ℝ) := Nat.cast_pos.mpr hdg_pos
  have hdgC_ne : (((d / g : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hdg_pos.ne'
  have hdC : (d : ℂ) = (g : ℂ) * ((d / g : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
  have hr_eq : (((g : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) = (g : ℂ) / ((d / g : ℕ) : ℂ) := by
    push_cast; rw [hdC]; field_simp [Nat.cast_ne_zero.mpr hg_pos.ne', hdgC_ne]
  have hγ_C :
      (((γ : GL (Fin 2) ℝ) 0 0 : ℝ) : ℂ) = (a : ℂ) ∧
      (((γ : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = (b : ℂ) ∧
      (((γ : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) = (c : ℂ) ∧
      (((γ : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = (d₀ : ℂ) := by
    refine ⟨coe_SL_entry_C' γ 0 0, coe_SL_entry_C' γ 0 1, coe_SL_entry_C' γ 1 0,
      coe_SL_entry_C' γ 1 1⟩
  have hγ'_C :
      (((γ' : GL (Fin 2) ℝ) 0 0 : ℝ) : ℂ) = (A : ℂ) ∧
      (((γ' : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = ((-v : ℤ) : ℂ) ∧
      (((γ' : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) = (C : ℂ) ∧
      (((γ' : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = (u : ℂ) := by
    refine ⟨coe_SL_entry_C' γ' 0 0, coe_SL_entry_C' γ' 0 1, coe_SL_entry_C' γ' 1 0,
      coe_SL_entry_C' γ' 1 1⟩
  have hr_pos : 0 < (g : ℝ) ^ 2 / (d : ℝ) :=
    div_pos (pow_pos (Nat.cast_pos.mpr hg_pos) 2) (Nat.cast_pos.mpr hd)
  have hden_eq : ∀ τ : ℍ,
      denom γ' (⟨(((g : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x : ℂ),
        im_ofReal_mul_add_ofReal hr_pos τ⟩ : ℍ) =
      (((d / g : ℕ) : ℂ))⁻¹ * denom γ τ := by
    intro τ
    simp only [denom, hγ'_C.2.2.1, hγ'_C.2.2.2, hγ_C.2.2.1, hγ_C.2.2.2,
      hr_eq, x, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
    field_simp [hdgC_ne]
    linear_combination (τ : ℂ) * (-h10C) + (-h11C)
  refine ⟨γ', x, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have hdetγ : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
    have hdetγ' : 0 < ((γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
    rw [show γ • τ = (γ : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdetγ,
      show γ' • _ = (γ' : GL (Fin 2) ℝ) • _ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdetγ',
      hden_eq τ]
    have hden_ne : denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
    have hnum_rel :
        (d : ℂ) * num γ τ =
          ((d / g : ℕ) : ℂ) * num γ' (⟨(((g : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x : ℂ),
            im_ofReal_mul_add_ofReal hr_pos τ⟩ : ℍ) := by
      simp only [num, hγ'_C.1, hγ'_C.2.1, hγ_C.1, hγ_C.2.1, hr_eq, x, Complex.ofReal_div,
        Complex.ofReal_intCast, Complex.ofReal_natCast]
      field_simp [hdgC_ne]
      linear_combination (τ : ℂ) * h00C + h01C
    field_simp [hden_ne, hdgC_ne]
    rw [mul_comm _ (((d / g : ℕ) : ℂ))]
    exact hnum_rel
  · rw [hden_eq τ, norm_mul, norm_inv, Complex.norm_natCast]
    have hg_div : ((d / g : ℕ) : ℝ)⁻¹ = (g : ℝ) / (d : ℝ) := by
      have hdR : (d : ℝ) = (g : ℝ) * ((d / g : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
      rw [hdR]; field_simp [hdgR_pos.ne', (Nat.cast_pos.mpr hg_pos).ne']
    rw [hg_div]

private lemma tendsto_finset_prod' {ι α M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_eta_SL_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ‖η ((γ • τ : ℍ) : ℂ)‖ = ‖denom γ τ‖ ^ (1 / 2 : ℝ) * ‖η (τ : ℂ)‖ := by
  rw [TauCeti.ModularForm.eta_smul, norm_mul, norm_mul,
    TauCeti.ModularForm.norm_etaMultiplier, one_mul]
  congr 1
  have hsq : ‖Complex.sqrt ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))‖ ^ 2 =
      ‖(γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)‖ := by
    rw [← norm_pow, Complex.sq_sqrt]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), hsq]
  congr 1

/-- **Asymptotic norm of `etaQuotient r N ∣[k] γ` at `i∞` (Ligozat's formula)**:
for any `r : ℕ → ℤ`, `N : ℕ`, `k : ℤ` with `∑ d ∈ N.divisors, r d = 2 * k`, and `γ ∈ SL(2, ℤ)`,
there exists a positive constant `C > 0` such that
`‖(etaQuotient r N ∣[k] γ) τ‖ /
  Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im)`
tends to `C` as `τ → atImInfty`. -/
theorem tendsto_norm_etaQuotient_slash_SL {r : ℕ → ℤ} {N : ℕ} {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (γ : SL(2, ℤ)) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun τ : ℍ ↦
        ‖(etaQuotient r N ∣[k] γ) τ‖ /
          Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im))
        atImInfty (𝓝 C) := by
  set c := (γ 1 0).natAbs
  choose γ' x hsmul hden using fun d (hd : d ∈ N.divisors) ↦
    cusp_divisor_factor d (Nat.pos_of_mem_divisors hd) γ
  set C : ℝ := ∏ d ∈ N.divisors, (((Nat.gcd d c : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ r d
  have hC_pos : 0 < C := by
    refine Finset.prod_pos fun d hd ↦ zpow_pos ?_ _
    exact Real.rpow_pos_of_pos
      (div_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left c (Nat.pos_of_mem_divisors hd)))
        (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))) _
  refine ⟨C, hC_pos, ?_⟩
  have hterm_tendsto : ∀ d (hd : d ∈ N.divisors),
      Tendsto (fun τ : ℍ ↦
        ‖∏' n : ℕ, (1 - cexp (2 * π * I *
          ((((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x d hd : ℂ))) ^ (n + 1))‖ ^
            r d)
        atImInfty (𝓝 1) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hr_pos : 0 < (Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) :=
      div_pos (pow_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left c hd_pos)) 2)
        (Nat.cast_pos.mpr hd_pos)
    have hq0 : Tendsto (fun τ : ℍ ↦
        cexp (2 * π * I * ((((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x d hd : ℂ))))
        atImInfty (𝓝 0) :=
      (TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add_iff (x d hd : ℂ)).mpr hr_pos
    have htprod : Tendsto (fun τ : ℍ ↦
        ∏' n : ℕ, (1 - cexp (2 * π * I *
          ((((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x d hd : ℂ))) ^ (n + 1)))
        atImInfty (𝓝 1) := by
      have h := TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℍ ↦ (1 : ℂ)) hq0
        (by simpa only [mul_one] using hq0)
      simpa only [mul_one] using h
    have hnorm : Tendsto (fun τ : ℍ ↦
        ‖∏' n : ℕ, (1 - cexp (2 * π * I *
          ((((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x d hd : ℂ))) ^ (n + 1))‖)
        atImInfty (𝓝 1) := by
      simpa only [norm_one] using htprod.norm
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ r d) 1 :=
      continuousAt_zpow₀ 1 (r d) (Or.inl one_ne_zero)
    have hcomp := hcont.tendsto.comp hnorm
    rw [_root_.one_zpow] at hcomp
    exact hcomp
  have hprod_tendsto :
      Tendsto (fun τ : ℍ ↦
        C * ∏ d ∈ N.divisors.attach,
          ‖∏' n : ℕ, (1 - cexp (2 * π * I *
            ((((Nat.gcd d.val c : ℝ) ^ 2 / (d.val : ℝ) : ℝ) : ℂ) * (τ : ℂ) +
              (x d.val d.property : ℂ))) ^ (n + 1))‖ ^ r d.val)
        atImInfty (𝓝 C) := by
    have hp := tendsto_finset_prod' N.divisors.attach (fun d _ ↦ hterm_tendsto d.val d.property)
    simpa only [Finset.prod_const_one, mul_one] using hp.const_mul C
  refine hprod_tendsto.congr fun τ ↦ ?_
  rw [_root_.ModularForm.SL_slash_apply, norm_mul, norm_zpow, etaQuotient_def, norm_prod]
  have hfac_norm : ∀ d (hd : d ∈ N.divisors),
      ‖η ((d : ℂ) * ((γ • τ : ℍ) : ℂ)) ^ r d‖ =
        (((Nat.gcd d c : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ r d *
        (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d *
        Real.exp (-2 * π * (((Nat.gcd d c : ℝ) ^ 2 / (24 * (d : ℝ))) * (r d : ℝ)) * τ.im) *
        ‖∏' n : ℕ, (1 - cexp (2 * π * I *
          ((((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x d hd : ℂ))) ^ (n + 1))‖ ^
            r d := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hr_pos : 0 < (Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) :=
      div_pos (pow_pos (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left c hd_pos)) 2)
        (Nat.cast_pos.mpr hd_pos)
    set w : ℍ := ⟨(((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * (τ : ℂ) + (x d hd : ℂ),
      im_ofReal_mul_add_ofReal hr_pos τ⟩
    have hw_im : (w : ℂ).im = ((Nat.gcd d c : ℝ) ^ 2 / (d : ℝ)) * τ.im := by
      dsimp only [w]
      rw [UpperHalfPlane.coe_mk, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_im, zero_mul, add_zero, add_zero]
      rfl
    rw [norm_zpow, hsmul d hd τ, norm_eta_SL_smul, hden d hd τ,
      Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _),
      TauCeti.ModularForm.eta_eq_exp_mul_tprod, norm_mul, Complex.norm_exp,
      mul_zpow, mul_zpow, mul_zpow]
    have hexp_re :
        (2 * π * I * (w : ℂ) / 24).re =
          -2 * π * ((Nat.gcd d c : ℝ) ^ 2 / (24 * (d : ℝ))) * τ.im := by
      have hre : (2 * π * I * (w : ℂ) / 24).re = -(2 * π * (w : ℂ).im / 24) := by
        rw [Complex.div_ofNat_re, show 2 * (π : ℂ) * I * (w : ℂ) =
          (((2 * π : ℝ) : ℂ) * I) * (w : ℂ) by push_cast; ring, Complex.mul_re,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre, hw_im]; ring
    have hexp_zpow : ∀ (a : ℝ) (m : ℤ), Real.exp a ^ m = Real.exp ((m : ℝ) * a) := fun a m ↦ by
      rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
    change (((Nat.gcd d c : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ r d *
        (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d *
        (Real.exp (2 * π * I * (w : ℂ) / 24).re ^ r d *
          ‖∏' n : ℕ, (1 - cexp (2 * π * I * (w : ℂ)) ^ (n + 1))‖ ^ r d) = _
    rw [hexp_re, hexp_zpow, ← mul_assoc]
    congr 1
    congr 1
    congr 1
    ring
  have hprod_eq :
      (∏ d ∈ N.divisors, ‖η ((d : ℂ) * ((γ • τ : ℍ) : ℂ)) ^ r d‖) =
        C * (∏ d ∈ N.divisors, (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d) *
        Real.exp (-2 * π * (ligozatCuspOrder r N c : ℝ) * τ.im) *
        ∏ d ∈ N.divisors.attach,
          ‖∏' n : ℕ, (1 - cexp (2 * π * I *
            ((((Nat.gcd d.val c : ℝ) ^ 2 / (d.val : ℝ) : ℝ) : ℂ) * (τ : ℂ) +
              (x d.val d.property : ℂ))) ^ (n + 1))‖ ^ r d.val := by
    rw [← Finset.prod_attach N.divisors, Finset.prod_congr rfl fun d _ ↦ hfac_norm d.val d.property]
    simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hC_eq :
        (∏ d ∈ N.divisors.attach, (((Nat.gcd d.val c : ℝ) / (d.val : ℝ)) ^
            (1 / 2 : ℝ)) ^ r d.val) = C :=
      Finset.prod_attach N.divisors (fun d ↦ (((Nat.gcd d c : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ r d)
    have hD_eq : (∏ d ∈ N.divisors.attach, (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d.val) =
        ∏ d ∈ N.divisors, (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d :=
      Finset.prod_attach N.divisors (fun d ↦ (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d)
    rw [hC_eq, hD_eq]
    congr 1; congr 1; congr 1
    rw [ligozatCuspOrder_def]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul,
      Finset.sum_attach N.divisors
        (fun d ↦ -2 * π * ((Nat.gcd d c : ℝ) ^ 2 / (24 * (d : ℝ)) * (r d : ℝ)) * τ.im)]
  have hden_cancel :
      (∏ d ∈ N.divisors, (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d) * ‖denom γ τ‖ ^ (-k) = 1 := by
    have hdn_pos : 0 < ‖denom γ τ‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
    have hrp_pos : 0 < ‖denom γ τ‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hdn_pos _
    rw [finset_prod_zpow_const' _ hrp_pos.ne', hsum, _root_.zpow_mul, zpow_two, ← sq,
      ← Real.rpow_natCast, ← Real.rpow_mul hdn_pos.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      ← zpow_add₀ hdn_pos.ne', add_neg_cancel, zpow_zero]
  rw [hprod_eq]
  have hexp_ne : Real.exp (-2 * π * (ligozatCuspOrder r N c : ℝ) * τ.im) ≠ 0 :=
    (Real.exp_pos _).ne'
  set P_τ : ℝ := ∏ d ∈ N.divisors.attach,
    ‖∏' n : ℕ, (1 - cexp (2 * π * I *
      ((((Nat.gcd d.val c : ℝ) ^ 2 / (d.val : ℝ) : ℝ) : ℂ) * (τ : ℂ) +
          (x d.val d.property : ℂ))) ^ (n + 1))‖ ^
        r d.val
  set E_τ : ℝ := Real.exp (-2 * π * (ligozatCuspOrder r N c : ℝ) * τ.im)
  set D_τ : ℝ := ∏ d ∈ N.divisors, (‖denom γ τ‖ ^ (1 / 2 : ℝ)) ^ r d
  change C * P_τ = (C * D_τ * E_τ * P_τ * ‖denom γ τ‖ ^ (-k)) / E_τ
  rw [show C * D_τ * E_τ * P_τ * ‖denom γ τ‖ ^ (-k) =
      (C * P_τ * (D_τ * ‖denom γ τ‖ ^ (-k))) * E_τ by ring,
    hden_cancel, mul_one, mul_div_cancel_right₀ _ hexp_ne]

/-- **Ligozat's boundedness criterion at all cusps**: if `∑ d ∈ N.divisors, r d = 2 * k` and
`0 ≤ ligozatCuspOrder r N c` for every `c ∣ N`, then `etaQuotient r N` is bounded at every cusp
of `SL(2, ℤ)` (hence of every arithmetic subgroup `Γ`, such as `Γ₀(N)`). -/
theorem etaQuotient_isBoundedAt_cusps {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hord : ∀ c ∈ N.divisors, 0 ≤ ligozatCuspOrder r N c)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsBoundedAt (etaQuotient r N) k := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  obtain ⟨C, _, htend⟩ := tendsto_norm_etaQuotient_slash_SL hsum γ
  have hgcd_mem : Nat.gcd N (γ 1 0).natAbs ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne N⟩
  have hord_eq : ligozatCuspOrder r N (γ 1 0).natAbs =
      ligozatCuspOrder r N (Nat.gcd N (γ 1 0).natAbs) := by
    simp only [ligozatCuspOrder_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)]
  have hord_nn : (0 : ℝ) ≤ (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) := by
    rw [hord_eq]; exact_mod_cast hord _ hgcd_mem
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : ∀ᶠ τ : ℍ in atImInfty,
      ‖(etaQuotient r N ∣[k] γ) τ‖ /
        Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im) ≤ C + 1 :=
    htend.eventually (ge_mem_nhds (by linarith))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
  refine ⟨C + 1, max A 0, fun τ hτ ↦ ?_⟩
  have h1 := hA τ ((le_max_left A 0).trans hτ)
  have hexp_pos : 0 < Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im) :=
    Real.exp_pos _
  have hexp_le : Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ 2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im := by
      have hτ_nn : 0 ≤ τ.im := τ.im_pos.le
      positivity
    linarith
  calc
    ‖(etaQuotient r N ∣[k] γ) τ‖
        ≤ (C + 1) * Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im) :=
          (div_le_iff₀ hexp_pos).mp h1
    _ ≤ (C + 1) * 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
    _ = C + 1 := mul_one _

/-- **Ligozat's vanishing criterion at all cusps**: if `∑ d ∈ N.divisors, r d = 2 * k` and
`0 < ligozatCuspOrder r N c` for every `c ∣ N`, then `etaQuotient r N` vanishes at every cusp
of `SL(2, ℤ)` (hence of every arithmetic subgroup `Γ`, such as `Γ₀(N)`). -/
theorem etaQuotient_isZeroAt_cusps {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k)
    (hord : ∀ c ∈ N.divisors, 0 < ligozatCuspOrder r N c)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsZeroAt (etaQuotient r N) k := by
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  obtain ⟨C, _, htend⟩ := tendsto_norm_etaQuotient_slash_SL hsum γ
  have hgcd_mem : Nat.gcd N (γ 1 0).natAbs ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne N⟩
  have hord_eq : ligozatCuspOrder r N (γ 1 0).natAbs =
      ligozatCuspOrder r N (Nat.gcd N (γ 1 0).natAbs) := by
    simp only [ligozatCuspOrder_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)]
  have hord_pos : (0 : ℝ) < (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) := by
    rw [hord_eq]; exact_mod_cast hord _ hgcd_mem
  have hexp_zero : Tendsto
      (fun τ : ℍ ↦ Real.exp (-2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) * τ.im))
      atImInfty (𝓝 0) := by
    have him : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := Filter.tendsto_comap
    have h := Real.tendsto_exp_atBot.comp
      (him.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos] :
        -2 * π * (ligozatCuspOrder r N (γ 1 0).natAbs : ℝ) < 0))
    simpa only [Function.comp_def] using h
  have hmul := htend.mul hexp_zero
  rw [mul_zero] at hmul
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hmul.congr fun τ ↦ ?_)
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

/-! ### 2. Formal Integral `q`-Expansion of Eta Quotients at `∞` -/

/-- The formal Euler product `∏_{n ≥ 1} (1 - X ^ n)` in `R⟦X⟧`, defined coefficientwise
as the stabilization of the truncated products `∏ n ∈ range (m + 1), (1 - X ^ (n + 1))`. -/
noncomputable def eulerProductSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun m ↦
    PowerSeries.coeff m (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧))

/-- Defining formula for `PaperLib.ModularForm.eulerProductSeries`. -/
theorem eulerProductSeries_def (R : Type*) [CommRing R] :
    eulerProductSeries R = PowerSeries.mk fun m ↦
      PowerSeries.coeff m (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧)) := by
  rw [eulerProductSeries]

private lemma coeff_prod_one_sub_X_pow_stabilize {R : Type*} [CommRing R] (m M : ℕ) (hM : m ≤ M) :
    PowerSeries.coeff m (∏ n ∈ Finset.range M, (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧)) =
      PowerSeries.coeff m (∏ n ∈ Finset.range m, (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧)) := by
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow',
      ite_eq_right (by omega : ¬ k + 1 ≤ m), sub_zero, ih]

/-- For every `M ≥ m`, the `m`-th coefficient of `eulerProductSeries R` equals the `m`-th
coefficient of the truncated product `∏ n ∈ range M, (1 - X ^ (n + 1))`. -/
theorem coeff_eulerProductSeries_eq_finset {R : Type*} [CommRing R] {m M : ℕ} (hM : m ≤ M) :
    (eulerProductSeries R).coeff m =
      PowerSeries.coeff m (∏ n ∈ Finset.range M, (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧)) := by
  rw [eulerProductSeries_def, PowerSeries.coeff_mk, coeff_prod_one_sub_X_pow_stabilize m (m + 1)
    (Nat.le_succ m), coeff_prod_one_sub_X_pow_stabilize m M hM]

/-- The constant coefficient of `eulerProductSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_eulerProductSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (eulerProductSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_eulerProductSeries_eq_finset (M := 0) le_rfl, Finset.range_zero, Finset.prod_empty,
    PowerSeries.coeff_one, ite_eq_left rfl]

/-- `eulerProductSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_eulerProductSeries (R : Type*) [CommRing R] :
    IsUnit (eulerProductSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_eulerProductSeries]; exact isUnit_one)

/-- `eulerProductSeries` commutes with ring homomorphisms. -/
theorem map_eulerProductSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (eulerProductSeries R).map φ = eulerProductSeries S := by
  ext m
  rw [PowerSeries.coeff_map, coeff_eulerProductSeries_eq_finset (M := m) le_rfl,
    coeff_eulerProductSeries_eq_finset (M := m) le_rfl, ← PowerSeries.coeff_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  simp only [map_sub, map_one, map_pow, PowerSeries.map_X]

/-- The expanded Euler product `∏_{n ≥ 1} (1 - X ^ (d * n))` as a unit in `ℤ⟦X⟧`. -/
noncomputable def eulerProductUnit (d : ℕ) (hd : d ≠ 0) : (PowerSeries ℤ)ˣ :=
  Units.map (PowerSeries.expand (R := ℤ) d hd).toRingHom.toMonoidHom
    (isUnit_eulerProductSeries ℤ).unit

/-- Defining formula for `PaperLib.ModularForm.eulerProductUnit`. -/
theorem eulerProductUnit_val (d : ℕ) (hd : d ≠ 0) :
    (eulerProductUnit d hd).val = PowerSeries.expand d hd (eulerProductSeries ℤ) := by
  rw [eulerProductUnit]
  simp

/-- The formal integral `q`-expansion of `etaQuotient r N` with leading exponent `v : ℕ`:
`X ^ v * ∏ d ∈ N.divisors, (expand d (eulerProductSeries ℤ)) ^ (r d)` in `ℤ⟦X⟧`. -/
noncomputable def etaQuotientSeries (r : ℕ → ℤ) (N : ℕ) (v : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ v * ∏ d ∈ N.divisors.attach,
    ((eulerProductUnit d.val (Nat.pos_of_mem_divisors d.property).ne' ^ r d.val :
        (PowerSeries ℤ)ˣ).val)

/-- Defining formula for `PaperLib.ModularForm.etaQuotientSeries`. -/
theorem etaQuotientSeries_def (r : ℕ → ℤ) (N : ℕ) (v : ℕ) :
    etaQuotientSeries r N v = PowerSeries.X ^ v * ∏ d ∈ N.divisors.attach,
      ((eulerProductUnit d.val (Nat.pos_of_mem_divisors d.property).ne' ^ r d.val :
        (PowerSeries ℤ)ˣ).val) := by
  rw [etaQuotientSeries]

/-- `etaQuotientSeries r N v` vanishes in all degrees `< v`. -/
theorem coeff_etaQuotientSeries_of_lt (r : ℕ → ℤ) (N : ℕ) {v n : ℕ} (hn : n < v) :
    (etaQuotientSeries r N v).coeff n = 0 := by
  rw [etaQuotientSeries_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ v ≤ n)]

/-- The leading coefficient of `etaQuotientSeries r N v` at degree `v` equals `1`. -/
theorem coeff_etaQuotientSeries_self (r : ℕ → ℤ) (N v : ℕ) :
    (etaQuotientSeries r N v).coeff v = 1 := by
  rw [etaQuotientSeries_def, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine Finset.prod_eq_one fun d _ ↦ ?_
  set u : (PowerSeries ℤ)ˣ := eulerProductUnit d.val (Nat.pos_of_mem_divisors d.property).ne'
  have hu1 : PowerSeries.constantCoeff u.val = 1 := by
    rw [eulerProductUnit_val, PowerSeries.constantCoeff_expand, constantCoeff_eulerProductSeries]
  have hmap : Units.map (PowerSeries.constantCoeff : PowerSeries ℤ →+* ℤ).toMonoidHom u = 1 := by
    ext; exact hu1
  have hpow : Units.map (PowerSeries.constantCoeff : PowerSeries ℤ →+* ℤ).toMonoidHom
      (u ^ r d.val) =
      1 := by
    rw [map_zpow, hmap, _root_.one_zpow]
  exact congrArg Units.val hpow

/-- On `ball 0 1`, `∏' n, (1 - q ^ (n + m + 2)) - 1` has analytic order `≥ m + 1` at `0`,
so its `k`-th derivative at `0` vanishes for `1 ≤ k ≤ m`. -/
private lemma iteratedDeriv_tprod_tail_eq_zero (m : ℕ) :
    ∀ k, 1 ≤ k → k ≤ m →
      iteratedDeriv k (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + m + 2))) 0 = 0 := by
  set R : ℂ → ℂ := fun q ↦ ∏' n : ℕ, (1 - q ^ (n + m + 2))
  have hR_diff : DifferentiableOn ℂ R (Metric.ball (0 : ℂ) 1) := by
    have h1 : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * q ^ (m + 1)))
        (Metric.ball (0 : ℂ) 1) :=
      TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
        differentiableOn_id (fun q hq ↦ by simpa using hq) (by fun_prop)
    refine h1.congr fun q _ ↦ tprod_congr fun n ↦ ?_
    rw [← pow_add, show n + 1 + (m + 1) = n + m + 2 by omega]
  have hR_an : AnalyticAt ℂ R 0 :=
    (hR_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self one_pos)
  have hR_sub_an : AnalyticAt ℂ (fun q : ℂ ↦ R q - 1) 0 := hR_an.sub analyticAt_const
  have hbound : ∀ q : ℂ, ‖q‖ < 1 / 2 → ‖R q - 1‖ ≤ 4 * ‖q‖ ^ (m + 2) := by
    intro q hq
    have hq1 : ‖q‖ < 1 := by linarith
    have h1 := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq1 (q ^ (m + 1))
    have hreq : (∏' n : ℕ, (1 - q ^ (n + 1) * q ^ (m + 1))) = R q :=
      tprod_congr fun n ↦ by rw [← pow_add, show n + 1 + (m + 1) = n + m + 2 by omega]
    rw [hreq, norm_pow, ← pow_succ'] at h1
    set y : ℝ := ‖q‖ ^ (m + 2) / (1 - ‖q‖)
    have hy0 : 0 ≤ y := div_nonneg (pow_nonneg (norm_nonneg q) _) (by linarith)
    have hy_le : y ≤ 2 * ‖q‖ ^ (m + 2) := by
      dsimp only [y]; rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (norm_nonneg q) (m + 2)]
    have hy_half : y ≤ 1 / 2 := by
      have h12 : ‖q‖ ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 2 := by
        calc ‖q‖ ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) := pow_le_pow_left₀ (norm_nonneg q) hq.le _
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hexp : Real.exp y - 1 ≤ 2 * y := by
      have hle1 : Real.exp y ≤ (1 - y)⁻¹ := by
        have hstep : 1 - y ≤ (Real.exp y)⁻¹ := by
          have := Real.add_one_le_exp (-y)
          rw [Real.exp_neg] at this; linarith
        exact (le_inv_comm₀ (Real.exp_pos y) (by linarith : 0 < 1 - y)).mpr hstep
      have hdiff : (1 - y)⁻¹ - 1 ≤ 2 * y := by
        rw [inv_eq_one_div, div_sub_one (by linarith : 1 - y ≠ 0),
          div_le_iff₀ (by linarith : 0 < 1 - y)]
        nlinarith
      linarith
    linarith
  have hord : ((m + 1 : ℕ) : ENat) ≤ analyticOrderAt (fun q : ℂ ↦ R q - 1) 0 := by
    by_contra hlt
    push Not at hlt
    have hne_top : analyticOrderAt (fun q : ℂ ↦ R q - 1) 0 ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, analyticOrderAt (fun q : ℂ ↦ R q - 1) 0 = j :=
      ⟨(analyticOrderAt (fun q : ℂ ↦ R q - 1) 0).toNat, (ENat.natCast_toNat hne_top).symm⟩
    have hj_le : j ≤ m := by rw [hj_eq, ENat.natCast_lt_natCast] at hlt; omega
    obtain ⟨g, hg_an, hg0, hfg⟩ := (hR_sub_an.analyticOrderAt_eq_natCast).mp hj_eq
    have hlim_g : Tendsto (fun t : ℝ ↦ (R (t : ℂ) - 1) / (t : ℂ) ^ j) (𝓝[>] 0) (𝓝 (g 0)) := by
      have hcomp : Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] 0) (𝓝 (g 0)) :=
        hg_an.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      refine hcomp.congr' ?_
      have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, R (t : ℂ) - 1 = ((t : ℂ) - 0) ^ j • g (t : ℂ) :=
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).eventually hfg
      filter_upwards [hev_t, self_mem_nhdsWithin] with t ht ht_pos
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)
      rw [ht, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero j ht_ne)]
    have hlim_0 : Tendsto (fun t : ℝ ↦ (R (t : ℂ) - 1) / (t : ℂ) ^ j) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hdom : Tendsto (fun t : ℝ ↦ (4 : ℝ) * t ^ (m + 2 - j)) (𝓝[>] 0) (𝓝 0) := by
        have hpow_t : Tendsto (fun t : ℝ ↦ t ^ (m + 2 - j)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (m + 2 - j))) :=
          ((continuous_pow (M := ℝ) (m + 2 - j)).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [zero_pow (by omega : m + 2 - j ≠ 0)] using hpow_t.const_mul (4 : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ⟨ht0, ht1⟩
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hbt := hbound (t : ℂ) (by simpa [Real.norm_of_nonneg ht0.le] using ht1)
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le] at hbt
      calc ‖R (t : ℂ) - 1‖ / t ^ j ≤ (4 * t ^ (m + 2)) / t ^ j :=
            div_le_div_of_nonneg_right hbt (pow_nonneg ht0.le j)
        _ = 4 * t ^ (m + 2 - j) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ t ht0.ne' (by omega)]
    exact hg0 (tendsto_nhds_unique hlim_g hlim_0)
  have hderiv_sub := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR_sub_an).mp hord
  intro k hk1 hkm
  have h1 := hderiv_sub k (by omega)
  have h2 : iteratedDeriv k (fun q : ℂ ↦ R q - 1) 0 = iteratedDeriv k R 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1; ext q; exact deriv_sub_const (1 : ℂ)
  rw [← h2]; exact h1

private lemma tprod_one_sub_pow_split {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) =
      (∏ n ∈ Finset.range k, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (n + k + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    have hmul : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1) * q ^ k) :=
      TauCeti.multipliable_one_sub_pow_mul hq (q ^ k)
    have h0 := TauCeti.tprod_one_sub_pow_mul_eq hq (q ^ k)
    have hL : (∏' n : ℕ, (1 - q ^ (n + k + 1))) = ∏' n : ℕ, (1 - q ^ (n + 1) * q ^ k) :=
      tprod_congr fun n ↦ by rw [← pow_add, show n + 1 + k = n + k + 1 by omega]
    have hR : (∏' n : ℕ, (1 - q ^ (n + 1) * (q * q ^ k))) =
        ∏' n : ℕ, (1 - q ^ (n + (k + 1) + 1)) :=
      tprod_congr fun n ↦ by
        rw [← pow_succ', ← pow_add, show n + 1 + (k + 1) = n + (k + 1) + 1 by omega]
    rw [hL, h0, hR, ← pow_succ']

/-- The `q`-expansion of the width-`1` function `τ ↦ ∏' n, (1 - q ^ (d * (n + 1)))` is
`PowerSeries.expand d hd (eulerProductSeries ℂ)`. -/
private lemma qExpansion_tprod_one_sub_qParam_pow {d : ℕ} (hd : d ≠ 0) :
    qExpansion 1 (fun τ : ℍ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) =
      PowerSeries.expand d hd (eulerProductSeries ℂ) := by
  set G : ℂ → ℂ := fun q ↦ ∏' n : ℕ, (1 - (q ^ d) ^ (n + 1))
  have hF_diff : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1)))
      (Metric.ball (0 : ℂ) 1) := _root_.ModularForm.differentiableOn_tprod_one_sub_pow
  have hF_an : AnalyticAt ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) 0 :=
    (hF_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self one_pos)
  have hpow_an : AnalyticAt ℂ (fun q : ℂ ↦ q ^ d) 0 := analyticAt_id.pow d
  have hG_an : AnalyticAt ℂ G 0 :=
    AnalyticAt.comp (g := fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (f := fun q : ℂ ↦ q ^ d)
      (by simpa [zero_pow hd] using hF_an) hpow_an
  have hcusp_eq :
      cuspFunction 1
        (fun τ : ℍ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) =ᶠ[𝓝 0] G := by
    refine TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_
      hG_an.continuousAt
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq1
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [Metric.mem_ball, dist_zero_right] using hq1) hq0
    simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
      Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
      Function.Periodic.qParam_right_inv one_ne_zero hq0, G]
    exact tprod_congr fun n ↦ by rw [pow_mul]
  ext m
  rw [UpperHalfPlane.qExpansion_coeff, hcusp_eq.iteratedDeriv_eq]
  set P : ℂ → ℂ := fun q ↦ ∏ n ∈ Finset.range (m + 1), (1 - (q ^ d) ^ (n + 1))
  set R : ℂ → ℂ := fun q ↦ ∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))
  have hfac : G =ᶠ[𝓝 0] (P * R) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    have hqd : ‖q ^ d‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by simpa using hq) hd
    have hsplit := tprod_one_sub_pow_split hqd (m + 1)
    change (∏' n : ℕ, (1 - (q ^ d) ^ (n + 1))) = P q * R q
    rw [hsplit]
    dsimp only [P, R]
    congr 1
  have hR_base_an : AnalyticAt ℂ (fun w : ℂ ↦ ∏' n : ℕ, (1 - w ^ (n + m + 2))) 0 := by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ ∏' n : ℕ, (1 - w ^ (n + 1) * w ^ (m + 1)))
        (Metric.ball (0 : ℂ) 1) :=
      TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
        differentiableOn_id (fun w hw ↦ by simpa using hw) (by fun_prop)
    have hcongr : DifferentiableOn ℂ (fun w : ℂ ↦ ∏' n : ℕ, (1 - w ^ (n + m + 2)))
        (Metric.ball (0 : ℂ) 1) :=
      hdiff.congr fun w _ ↦ tprod_congr fun n ↦ by
        rw [← pow_add, show n + 1 + (m + 1) = n + m + 2 by omega]
    exact (hcongr.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self one_pos)
  have hR_an : AnalyticAt ℂ R 0 :=
    AnalyticAt.comp (g := fun w : ℂ ↦ ∏' n : ℕ, (1 - w ^ (n + m + 2))) (f := fun q : ℂ ↦ q ^ d)
      (by simpa [zero_pow hd] using hR_base_an) hpow_an
  have hR_zero : R 0 = 1 := by
    dsimp only [R]
    have h1 : ∀ n : ℕ, (1 : ℂ) - ((0 : ℂ) ^ d) ^ (n + m + 2) = 1 := fun n ↦ by
      rw [zero_pow hd, zero_pow (by omega), sub_zero]
    simp [h1]
  have hR_deriv_zero : ∀ k, 1 ≤ k → k ≤ m → iteratedDeriv k R 0 = 0 := by
    have hR0_sub : AnalyticAt ℂ (fun w : ℂ ↦ (∏' n : ℕ, (1 - w ^ (n + m + 2))) - 1) 0 :=
      hR_base_an.sub analyticAt_const
    have hord0 : ((m + 1 : ℕ) : ENat) ≤
        analyticOrderAt (fun w : ℂ ↦ (∏' n : ℕ, (1 - w ^ (n + m + 2))) - 1) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR0_sub]
      intro i hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨i', rfl⟩
        have hsub : iteratedDeriv (i' + 1)
            (fun w : ℂ ↦ (∏' n : ℕ, (1 - w ^ (n + m + 2))) - 1) 0 =
            iteratedDeriv (i' + 1) (fun w : ℂ ↦ ∏' n : ℕ, (1 - w ^ (n + m + 2))) 0 := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          congr 1; ext w; exact deriv_sub_const (1 : ℂ)
        rw [hsub]
        exact iteratedDeriv_tprod_tail_eq_zero m (i' + 1) (Nat.succ_pos i') (by omega)
    obtain ⟨g, hg_an, hfg⟩ := (natCast_le_analyticOrderAt hR0_sub).mp hord0
    have hR_sub_an : AnalyticAt ℂ (fun q : ℂ ↦ R q - 1) 0 := hR_an.sub analyticAt_const
    have hordR : ((m + 1 : ℕ) : ENat) ≤ analyticOrderAt (fun q : ℂ ↦ R q - 1) 0 := by
      rw [natCast_le_analyticOrderAt hR_sub_an]
      have hg_comp : AnalyticAt ℂ (fun q : ℂ ↦ g (q ^ d)) 0 :=
        AnalyticAt.comp (g := g) (f := fun q : ℂ ↦ q ^ d) (by simpa [zero_pow hd] using hg_an)
          hpow_an
      refine ⟨fun q ↦ q ^ (d * (m + 1) - (m + 1)) * g (q ^ d),
        (analyticAt_id.pow _).mul hg_comp, ?_⟩
      have hev_pow : ∀ᶠ q : ℂ in 𝓝 0, R q - 1 = (q ^ d - 0) ^ (m + 1) • g (q ^ d) := by
        have ht : Tendsto (fun q : ℂ ↦ q ^ d) (𝓝 0) (𝓝 0) := by
          simpa [zero_pow hd] using (continuous_pow (M := ℂ) d).tendsto 0
        exact ht.eventually hfg
      filter_upwards [hev_pow] with q hq
      rw [hq, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add, ← pow_mul]
      congr 2
      have hdm : m + 1 ≤ d * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (Nat.pos_of_ne_zero hd)
      omega
    have hderiv_sub := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR_sub_an).mp hordR
    intro k hk1 hkm
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hsub : iteratedDeriv (k' + 1) (fun q : ℂ ↦ R q - 1) 0 = iteratedDeriv (k' + 1) R 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1; ext q; exact deriv_sub_const (1 : ℂ)
    rw [← hsub]
    exact hderiv_sub (k' + 1) (by omega)
  have hP_an : AnalyticAt ℂ P 0 := by
    have hfun : P = ∏ n ∈ Finset.range (m + 1), (fun q : ℂ ↦ 1 - (q ^ d) ^ (n + 1)) := by
      ext q; simp [P]
    rw [hfun]
    exact Finset.analyticAt_prod _ fun n _ ↦
      analyticAt_const.sub ((analyticAt_id.pow d).pow (n + 1))
  rw [hfac.iteratedDeriv_eq,
    iteratedDeriv_mul (hP_an.contDiffAt.of_le le_top) (hR_an.contDiffAt.of_le le_top),
    Finset.sum_eq_single m]
  · rw [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, hR_zero, Nat.cast_one, one_mul, mul_one]
    set poly : Polynomial ℂ := ∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (d * (n + 1)))
    have hP_eq : P = fun q : ℂ ↦ poly.eval q := by
      ext q; simp [P, poly, Polynomial.eval_prod, pow_mul]
    have hpoly_ps : (poly : PowerSeries ℂ) =
        PowerSeries.expand d hd
          (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℂ)) := by
      dsimp only [poly]
      change (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
        (∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (d * (n + 1)))) = _
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      simp [pow_mul]
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hP_eq, Polynomial.iteratedDeriv_eval_zero, mul_comm (m.factorial : ℂ)⁻¹,
      mul_assoc, mul_comm (poly.coeff m), ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul,
      ← Polynomial.coeff_coe, hpoly_ps, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs with hdm
    · exact (coeff_eulerProductSeries_eq_finset (M := m + 1)
        ((Nat.div_le_self m d).trans (Nat.le_succ m))).symm
    · rfl
  · intro i hi hne
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hR_deriv_zero (m - i) (by omega) (Nat.sub_le m i), mul_zero]
  · intro hm; exact absurd (Finset.self_mem_range_succ m) hm

/-- **Explicit product formula for `etaQuotient r N` at `∞`**:
when `∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * v`, for every `τ : ℍ`,
`etaQuotient r N τ = (𝕢 1 τ) ^ v * ∏ d ∈ N.divisors,
  (∏' n, (1 - (𝕢 1 τ) ^ (d * (n + 1)))) ^ r d`. -/
theorem etaQuotient_eq_qParam_zpow_mul_tprod {r : ℕ → ℤ} {N : ℕ} {v : ℤ}
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * v) (τ : ℍ) :
    etaQuotient r N τ =
      Function.Periodic.qParam 1 τ ^ v *
        ∏ d ∈ N.divisors,
          (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) ^ r d := by
  rw [etaQuotient_def]
  have hfac : ∀ d ∈ N.divisors,
      η ((d : ℂ) * (τ : ℂ)) ^ r d =
        cexp (2 * π * I * (τ : ℂ) / 24 * (((d : ℤ) * r d : ℤ) : ℂ)) *
          (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) ^ r d := by
    intro d _
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_zpow, ← exp_intCast_mul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1
      refine tprod_congr fun n ↦ ?_
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← exp_natCast_mul]
      congr 2; push_cast; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
  congr 1
  have hcast : ∑ d ∈ N.divisors, (((d : ℤ) * r d : ℤ) : ℂ) = ((24 * v : ℤ) : ℂ) := by
    rw [← Int.cast_sum, hv]
  rw [hcast, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← exp_intCast_mul]
  congr 1; push_cast; ring

/-- **Exact `q`-expansion of `etaQuotient r N` at `∞`**:
when `∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)` with `v : ℕ`, the width-`1` `q`-expansion
of `etaQuotient r N` equals `(etaQuotientSeries r N v).map (Int.castRingHom ℂ)`. -/
theorem etaQuotient_qExpansion_eq {r : ℕ → ℤ} {N v : ℕ}
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)) :
    qExpansion 1 (etaQuotient r N) = (etaQuotientSeries r N v).map (Int.castRingHom ℂ) := by
  have hprod_fun : etaQuotient r N =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) *
        ∏ d ∈ N.divisors.attach,
          (fun τ : ℍ ↦
            (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n + 1)))) ^ r d.val) := by
    ext τ
    rw [etaQuotient_eq_qParam_zpow_mul_tprod hv τ, Pi.mul_apply, Finset.prod_apply, zpow_natCast,
      Finset.prod_attach N.divisors
        (fun d ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) ^ r d)]
  have hfactor_an_qexp : ∀ d ∈ N.divisors.attach,
      AnalyticAt ℂ (cuspFunction 1
        (fun τ : ℍ ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n +
            1)))) ^ r d.val)) 0 ∧
      qExpansion 1
        (fun τ : ℍ ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n + 1)))) ^ r d.val) =
        ((eulerProductUnit d.val (Nat.pos_of_mem_divisors d.property).ne' ^ r d.val :
          (PowerSeries ℤ)ˣ).val).map (Int.castRingHom ℂ) := by
    intro d _
    have hd0 : d.val ≠ 0 := (Nat.pos_of_mem_divisors d.property).ne'
    set f_d : ℍ → ℂ := fun τ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n + 1)))
    set G_d : ℂ → ℂ := fun q ↦ ∏' n : ℕ, (1 - (q ^ d.val) ^ (n + 1))
    have hF_an : AnalyticAt ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) 0 :=
      (_root_.ModularForm.differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball) 0
        (Metric.mem_ball_self one_pos)
    have hG_an : AnalyticAt ℂ G_d 0 :=
      AnalyticAt.comp (g := fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (f := fun q : ℂ ↦ q ^ d.val)
        (by simpa [zero_pow hd0] using hF_an) (analyticAt_id.pow d.val)
    have hG0 : G_d 0 = 1 := by
      dsimp only [G_d]
      have h1 : ∀ n : ℕ, (1 : ℂ) - ((0 : ℂ) ^ d.val) ^ (n + 1) = 1 := fun n ↦ by
        rw [zero_pow hd0, zero_pow (Nat.succ_ne_zero n), sub_zero]
      simp [h1]
    have hG_pow_an : AnalyticAt ℂ (fun q : ℂ ↦ G_d q ^ r d.val) 0 :=
      hG_an.zpow (by rw [hG0]; exact one_ne_zero)
    have hcusp_f : cuspFunction 1 f_d =ᶠ[𝓝 0] G_d := by
      refine TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_
        hG_an.continuousAt
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq1
      have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
        (by simpa [Metric.mem_ball, dist_zero_right] using hq1) hq0
      simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
        Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
        Function.Periodic.qParam_right_inv one_ne_zero hq0, f_d, G_d]
      exact tprod_congr fun n ↦ by rw [pow_mul]
    have hcusp_pow :
        cuspFunction 1 (fun τ : ℍ ↦ f_d τ ^ r d.val) =ᶠ[𝓝 0] (fun q : ℂ ↦ G_d q ^ r d.val) := by
      refine TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_
        hG_pow_an.continuousAt
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq1
      have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
        (by simpa [Metric.mem_ball, dist_zero_right] using hq1) hq0
      simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
        Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
        Function.Periodic.qParam_right_inv one_ne_zero hq0, f_d, G_d]
      congr 1; exact tprod_congr fun n ↦ by rw [pow_mul]
    have hf_an : AnalyticAt ℂ (cuspFunction 1 f_d) 0 := hG_an.congr hcusp_f.symm
    have hpow_an : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ f_d τ ^ r d.val)) 0 :=
      hG_pow_an.congr hcusp_pow.symm
    refine ⟨hpow_an, ?_⟩
    set u_Z : (PowerSeries ℤ)ˣ := eulerProductUnit d.val hd0
    set u_C : (PowerSeries ℂ)ˣ :=
      Units.map (PowerSeries.map (Int.castRingHom ℂ) : PowerSeries ℤ →+* PowerSeries ℂ).toMonoidHom
        u_Z
    have huC_val : u_C.val = qExpansion 1 f_d := by
      rw [qExpansion_tprod_one_sub_qParam_pow hd0]
      change (u_Z.val).map (Int.castRingHom ℂ) = _
      rw [eulerProductUnit_val]
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
      split_ifs
      · rw [← map_eulerProductSeries (Int.castRingHom ℂ), PowerSeries.coeff_map]
      · simp
    have hgoal_u : ((u_Z ^ r d.val : (PowerSeries ℤ)ˣ).val).map (Int.castRingHom ℂ) =
        (u_C ^ r d.val : (PowerSeries ℂ)ˣ).val := by
      have := map_zpow
        (Units.map (PowerSeries.map (Int.castRingHom ℂ) :
          PowerSeries ℤ →+* PowerSeries ℂ).toMonoidHom) u_Z (r d.val)
      exact congrArg Units.val this
    rw [hgoal_u]
    cases hrd : r d.val with
    | ofNat m =>
      have h1 : (fun τ : ℍ ↦ f_d τ ^ (Int.ofNat m)) = f_d ^ m := by ext τ; simp
      change qExpansion 1 (fun τ : ℍ ↦ f_d τ ^ (Int.ofNat m)) = _
      rw [h1, TauCeti.UpperHalfPlane.qExpansion_pow hf_an m, ← huC_val]
      simp
    | negSucc m =>
      have hmul1 : (fun τ : ℍ ↦ f_d τ ^ (Int.negSucc m)) * (f_d ^ (m + 1)) = 1 := by
        ext τ
        have hne : f_d τ ≠ 0 := by
          dsimp only [f_d]
          have hq1 : ‖Function.Periodic.qParam 1 τ ^ d.val‖ < 1 := by
            rw [norm_pow]
            have hlt : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
              simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
            exact pow_lt_one₀ (norm_nonneg _) hlt hd0
          have h := TauCeti.tprod_one_sub_pow_ne_zero hq1
          refine (tprod_congr fun n ↦ by rw [pow_mul]).symm.trans_ne h
        simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Int.negSucc_eq, _root_.zpow_neg]
        exact inv_mul_cancel₀ (pow_ne_zero (m + 1) hne)
      have hpow_an' : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ f_d τ ^ (Int.negSucc m))) 0 := by
        rw [hrd] at hpow_an; exact hpow_an
      have hprod_q := UpperHalfPlane.qExpansion_mul hpow_an'
        (by rw [TauCeti.UpperHalfPlane.cuspFunction_pow hf_an.continuousAt (m + 1)]
            exact hf_an.pow _)
      rw [hmul1, UpperHalfPlane.qExpansion_one,
        TauCeti.UpperHalfPlane.qExpansion_pow hf_an (m + 1), ← huC_val] at hprod_q
      have hmul_u : (u_C ^ Int.negSucc m : (PowerSeries ℂ)ˣ).val * (u_C.val ^ (m + 1)) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_negSucc, inv_mul_cancel,
          Units.val_one]
      have hunit_pow : IsUnit (u_C.val ^ (m + 1)) := (u_C ^ (m + 1)).isUnit
      exact hunit_pow.mul_right_cancel (hprod_q.symm.trans hmul_u.symm)
  have hprod_an_qexp : ∀ s : Finset {d // d ∈ N.divisors},
      (∀ d ∈ s, d ∈ N.divisors.attach) →
      AnalyticAt ℂ (cuspFunction 1 (∏ d ∈ s,
        fun τ : ℍ ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n +
            1)))) ^ r d.val)) 0 ∧
      qExpansion 1 (∏ d ∈ s,
        fun τ : ℍ ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n + 1)))) ^ r d.val) =
      ∏ d ∈ s, qExpansion 1
        (fun τ : ℍ ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d.val * (n +
            1)))) ^ r d.val) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨by rw [TauCeti.UpperHalfPlane.cuspFunction_one]; exact analyticAt_const,
        UpperHalfPlane.qExpansion_one 1⟩
    | cons a t ha ih =>
      have h_a := (hfactor_an_qexp a (hs a (Finset.mem_cons_self a t))).1
      have ⟨h_t_an, h_t_q⟩ := ih fun d hd ↦ hs d (Finset.mem_cons_of_mem hd)
      rw [Finset.prod_cons, Finset.prod_cons]
      refine ⟨?_, ?_⟩
      · rw [UpperHalfPlane.cuspFunction_mul h_a.continuousAt h_t_an.continuousAt]
        exact h_a.mul h_t_an
      · rw [UpperHalfPlane.qExpansion_mul h_a h_t_an, h_t_q]
  have ⟨hP_an, hP_q⟩ := hprod_an_qexp N.divisors.attach (fun _ h ↦ h)
  rw [hprod_fun,
    UpperHalfPlane.qExpansion_mul
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow 1 v) hP_an,
    TauCeti.UpperHalfPlane.qExpansion_qParam_pow one_pos v, hP_q, etaQuotientSeries_def,
    map_mul, map_pow, PowerSeries.map_X, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun d hd ↦ (hfactor_an_qexp d hd).2

/-- **Integrality of `q`-expansion coefficients of `etaQuotient r N`**:
when `∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)` with `v : ℕ`, every `q`-expansion
coefficient of `etaQuotient r N` at `∞` is an integer, equal to
`(etaQuotientSeries r N v).coeff n`. -/
theorem etaQuotient_qExpansion_int_coeff {r : ℕ → ℤ} {N v : ℕ}
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)) (n : ℕ) :
    (qExpansion 1 (etaQuotient r N)).coeff n = ((etaQuotientSeries r N v).coeff n : ℂ) := by
  rw [etaQuotient_qExpansion_eq hv, PowerSeries.coeff_map, Int.coe_castRingHom]

/-- When `∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)` with `v : ℕ`, the `q`-expansion of
`etaQuotient r N` vanishes in all degrees `< v`. -/
theorem etaQuotient_qExpansion_coeff_of_lt {r : ℕ → ℤ} {N v n : ℕ}
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)) (hn : n < v) :
    (qExpansion 1 (etaQuotient r N)).coeff n = 0 := by
  rw [etaQuotient_qExpansion_int_coeff hv, coeff_etaQuotientSeries_of_lt r N hn, Int.cast_zero]

/-- The leading `v`-th `q`-expansion coefficient of `etaQuotient r N` equals `1`. -/
theorem etaQuotient_qExpansion_coeff_leading {r : ℕ → ℤ} {N v : ℕ}
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (v : ℤ)) :
    (qExpansion 1 (etaQuotient r N)).coeff v = 1 := by
  rw [etaQuotient_qExpansion_int_coeff hv, coeff_etaQuotientSeries_self, Int.cast_one]

end PaperLib.ModularForm
