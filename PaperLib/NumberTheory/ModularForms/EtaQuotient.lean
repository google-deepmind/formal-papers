module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Data.Nat.ExactDivisor
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
public import TauCeti.NumberTheory.ModularForms.Fricke.Matrix

import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Kronecker
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# Eta Quotients: Newman's Theorem and Atkin–Lehner / Fricke Transformations

This module defines Dedekind eta quotients
$$\eta_{r, N}(\tau) = \prod_{d \mid N} \eta(d\tau)^{r(d)}$$
on the upper half-plane $\mathbb{H}$ and develops their algebraic transformation theory on top of
the Dedekind eta multiplier `TauCeti.ModularForm.etaMultiplier`:

1. **Holomorphy and nonvanishing on $\mathbb{H}$**: `etaQuotient_ne_zero` and
   `etaQuotient_mdifferentiable`.
2. **Newman's Theorem**: under Newman's arithmetic conditions (`IsNewmanEtaQuotient r N k`:
   $N \ne 0$, $\sum_{d \mid N} r(d) = 2k$, $24 \mid \sum_{d \mid N} d\,r(d)$, and
   $24 \mid \sum_{d \mid N} (N/d)\,r(d)$), we prove:
   * `etaQuotient_slash_of_pos_odd_d`: for every $\gamma \in \Gamma_0(N)$ with $\gamma_{10} > 0$,
     $\gamma_{11} > 0$, and $\gamma_{11}$ odd,
     $(\eta_{r,N} \mid_k \gamma) = \left(\frac{D_{r,N,k}}{\gamma_{11}}\right) \eta_{r,N}$, where
     $D_{r,N,k} = (-1)^{|k|} \prod_{d \mid N,\, 2 \nmid r(d)} d$ (`etaQuotientDisc r N k`);
   * `etaQuotient_slash_Gamma0_of_isSquare`: when `IsSquare (etaQuotientDisc r N k)`,
     $(\eta_{r,N} \mid_k \gamma) = \eta_{r,N}$ for all $\gamma \in \Gamma_0(N)$;
   * `etaQuotient_slash_Gamma0_kronecker`: when $D = D_{r,N,k}$ satisfies
     $D \equiv 0, 1 \pmod{4}$ and $D \mid N$, $(\eta_{r,N} \mid_k \gamma) =
     \left(\frac{D}{\gamma_{11}}\right) \eta_{r,N}$ for all $\gamma \in \Gamma_0(N)$ via
     `TauCeti.kroneckerSym`.
3. **Atkin–Lehner and Fricke transformations**:
   * `atkinLehnerDivisor` and `atkinLehner_divisor_factor`: for any exact divisor $Q \parallel N$,
     any Atkin–Lehner matrix $M$ for $(N, Q)$, and any $d \mid N$, setting
     $d' = Q d / \gcd(Q, d)^2$ gives $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with
     $d \cdot (W \cdot \tau) = \gamma \cdot (d'\tau)$;
   * `etaQuotient_slash_frickeGL`: exact Fricke transformation under
     `TauCeti.frickeGL ℝ N = !![0, -1; N, 0]`;
   * `etaQuotient_slash_atkinLehnerGL`: general Atkin–Lehner transformation of $\eta_{r,N}$
     in terms of $\eta_{r^{(Q)}, N}$ where $r^{(Q)}(d) = r(Q d / \gcd(Q, d)^2)$.

For Ligozat's cusp-order formula, cusp boundedness/vanishing, and integral `q`-expansions of eta
quotients, see `PaperLib.NumberTheory.ModularForms.EtaQuotientCusp`.

## Main declarations

* `ModularForm.etaQuotient`, `ModularForm.etaQuotientDisc`, `ModularForm.IsNewmanEtaQuotient`.
* `ModularForm.etaQuotient_ne_zero`, `ModularForm.etaQuotient_mdifferentiable`.
* `ModularForm.etaQuotient_slash_T`, `ModularForm.etaQuotient_slash_of_pos_odd_d`,
  `ModularForm.etaQuotient_slash_Gamma0_of_isSquare`,
  `ModularForm.etaQuotient_slash_Gamma0_kronecker`.
* `ModularForm.atkinLehnerDivisor`, `ModularForm.atkinLehnerDivisorSL`,
  `ModularForm.atkinLehner_divisor_factor`, `ModularForm.etaQuotient_slash_frickeGL`,
  `ModularForm.etaQuotient_slash_atkinLehnerGL`.

## Source correspondence

Reusable number-theory infrastructure for Dedekind eta quotients (Newman 1957, 1959; Ono,
*The Web of Modularity*, Ch. 1, Theorem 1.64; Köhler, *Eta Products and Theta Series Identities*).

## References

* Frits Beukers, Wei-Lun Tsai, Dongxi Ye, *Lucas congruences using modular forms*,
  arXiv:2408.16616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Real TauCeti.ExactDivisor

namespace ModularForm

/-! ### 1. Core Definitions -/

/-- The Dedekind eta quotient of level `N` and exponent function `r : ℕ → ℤ`:
`η_{r, N}(τ) = ∏ d ∈ N.divisors, η(d * τ) ^ (r d)`. -/
noncomputable def etaQuotient (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) : ℂ :=
  ∏ d ∈ N.divisors, (η ((d : ℂ) * (τ : ℂ))) ^ (r d)

/-- Defining formula for `ModularForm.etaQuotient`. -/
theorem etaQuotient_def (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) :
    etaQuotient r N τ = ∏ d ∈ N.divisors, (η ((d : ℂ) * (τ : ℂ))) ^ (r d) := by
  rw [etaQuotient]

@[simp, grind =]
theorem etaQuotient_zero_exp (N : ℕ) (τ : ℍ) :
    etaQuotient 0 N τ = 1 := by
  simp [etaQuotient_def]

@[simp, grind =]
theorem etaQuotient_zero_level (r : ℕ → ℤ) (τ : ℍ) :
    etaQuotient r 0 τ = 1 := by
  simp [etaQuotient_def]

/-- The Newman discriminant associated with `(r, N, k)`:
`D_{r, N, k} = (-1) ^ k.natAbs * ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1`. -/
def etaQuotientDisc (r : ℕ → ℤ) (N : ℕ) (k : ℤ) : ℤ :=
  (-1 : ℤ) ^ k.natAbs * ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1

/-- Defining formula for `ModularForm.etaQuotientDisc`. -/
theorem etaQuotientDisc_def (r : ℕ → ℤ) (N : ℕ) (k : ℤ) :
    etaQuotientDisc r N k =
      (-1 : ℤ) ^ k.natAbs * ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1 := by
  rw [etaQuotientDisc]

@[simp, grind =]
theorem etaQuotientDisc_zero_exp (N : ℕ) (k : ℤ) :
    etaQuotientDisc 0 N k = (-1 : ℤ) ^ k.natAbs := by
  simp [etaQuotientDisc_def]

@[simp, grind =]
theorem etaQuotientDisc_zero_level (r : ℕ → ℤ) (k : ℤ) :
    etaQuotientDisc r 0 k = (-1 : ℤ) ^ k.natAbs := by
  simp [etaQuotientDisc_def]

/-- Newman's arithmetic conditions for `etaQuotient r N` to transform with weight `k` on
`Γ₀(N)`: `N ≠ 0`, `∑ d ∈ N.divisors, r d = 2 * k`, `24 ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d`,
and `24 ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d`. -/
structure IsNewmanEtaQuotient (r : ℕ → ℤ) (N : ℕ) (k : ℤ) : Prop where
  /-- The level `N` is nonzero. -/
  level_ne_zero : N ≠ 0
  /-- The sum of exponents equals twice the weight. -/
  sum_eq : ∑ d ∈ N.divisors, r d = 2 * k
  /-- The weighted sum `∑ d * r(d)` is divisible by `24`. -/
  dvd_sum_mul : (24 : ℤ) ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d
  /-- The dual weighted sum `∑ (N / d) * r(d)` is divisible by `24`. -/
  dvd_sum_div : (24 : ℤ) ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d

/-! ### 2. Nonvanishing, Holomorphy, and Shared Helpers -/

/-- For a positive natural `d` and `τ : ℍ`, `d * τ` lies in the upper half-plane. -/
theorem im_nat_mul_pos {d : ℕ} (hd : 0 < d) (τ : ℍ) :
    0 < ((d : ℂ) * (τ : ℂ)).im := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simpa [Complex.mul_im] using mul_pos hdR τ.im_pos

private lemma finset_prod_zpow_const {ι α : Type*} [CommGroupWithZero α] (s : Finset ι)
    {a : α} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ ha]

private lemma coe_SL_entry_C (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((γ : GL (Fin 2) ℝ) i j : ℝ) : ℂ) = (γ i j : ℂ) := by
  simp

/-- Every eta quotient is nonvanishing on the upper half-plane `ℍ`. -/
@[simp]
theorem etaQuotient_ne_zero (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) :
    etaQuotient r N τ ≠ 0 := by
  rw [etaQuotient_def]
  refine Finset.prod_ne_zero_iff.mpr fun d hd ↦ ?_
  exact zpow_ne_zero _ (ModularForm.eta_ne_zero (im_nat_mul_pos (Nat.pos_of_mem_divisors hd) τ))

/-- Every eta quotient is holomorphic (`MDifferentiable`) on the upper half-plane `ℍ`. -/
theorem etaQuotient_mdifferentiable (r : ℕ → ℤ) (N : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (etaQuotient r N) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∏ d ∈ N.divisors, (η ((d : ℂ) * z)) ^ (r d)) upperHalfPlaneSet := by
    have hfun : (fun z : ℂ ↦ ∏ d ∈ N.divisors, (η ((d : ℂ) * z)) ^ (r d)) =
        ∏ d ∈ N.divisors, fun z : ℂ ↦ (η ((d : ℂ) * z)) ^ (r d) := by
      ext z; simp
    rw [hfun]
    refine DifferentiableOn.finsetProd fun d hd z hz ↦ ?_
    have hdz : (d : ℂ) * z ∈ upperHalfPlaneSet :=
      im_nat_mul_pos (Nat.pos_of_mem_divisors hd) ⟨z, hz⟩
    have hη : DifferentiableAt ℂ (fun w : ℂ ↦ η ((d : ℂ) * w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hdz).comp z
        (differentiableAt_id.const_mul (d : ℂ))
    exact (hη.zpow (Or.inl (ModularForm.eta_ne_zero hdz))).differentiableWithinAt
  refine hdiff.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, etaQuotient_def]

/-! ### 3. Newman's Theorem -/

/-- Auxiliary `SL(2, ℤ)` matrix `!![a, d * b; c / d, d']` obtained from `γ ∈ Γ₀(N)` and `d ∣ N`. -/
private def gamma0DivisorSL {N d : ℕ} (hd : d ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    SL(2, ℤ) :=
  ⟨!![γ 0 0, (d : ℤ) * γ 0 1; γ 1 0 / (d : ℤ), γ 1 1], by
    have hdN : (d : ℤ) ∣ γ 1 0 :=
      (Int.natCast_dvd_natCast.mpr hd).trans (mem_Gamma0_iff_dvd.mp hγ)
    rw [Matrix.det_fin_two_of]
    have hmul : (d : ℤ) * (γ 1 0 / (d : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hdN
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    linear_combination hdet - γ 0 1 * hmul⟩

private lemma gamma0DivisorSL_entries {N d : ℕ} (hd : d ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    gamma0DivisorSL hd hγ 0 0 = γ 0 0 ∧
    gamma0DivisorSL hd hγ 0 1 = (d : ℤ) * γ 0 1 ∧
    gamma0DivisorSL hd hγ 1 0 = γ 1 0 / (d : ℤ) ∧
    gamma0DivisorSL hd hγ 1 1 = γ 1 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma denom_gamma0DivisorSL {N d : ℕ} (hd_pos : 0 < d) (hd : d ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    denom (gamma0DivisorSL hd hγ) (⟨(d : ℂ) * (τ : ℂ), im_nat_mul_pos hd_pos τ⟩ : ℍ) =
      denom γ τ := by
  have hdN : (d : ℤ) ∣ γ 1 0 :=
    (Int.natCast_dvd_natCast.mpr hd).trans (mem_Gamma0_iff_dvd.mp hγ)
  have hmulC : ((γ 1 0 / (d : ℤ) : ℤ) : ℂ) * (d : ℂ) = (γ 1 0 : ℂ) := by
    exact_mod_cast (mul_comm _ _).trans (Int.mul_ediv_cancel' hdN)
  simp only [denom, coe_SL_entry_C, (gamma0DivisorSL_entries hd hγ).2.2.1,
    (gamma0DivisorSL_entries hd hγ).2.2.2, ← mul_assoc, hmulC]

private lemma nat_mul_smul_eq_gamma0DivisorSL {N d : ℕ} (hd_pos : 0 < d) (hd : d ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    (d : ℂ) * ((γ • τ : ℍ) : ℂ) =
      ((gamma0DivisorSL hd hγ • (⟨(d : ℂ) * (τ : ℂ), im_nat_mul_pos hd_pos τ⟩ : ℍ) : ℍ) : ℂ) := by
  have hdet1 : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  have hdet2 : 0 < ((gamma0DivisorSL hd hγ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  rw [show γ • τ = (γ : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdet1,
    show gamma0DivisorSL hd hγ • _ = (gamma0DivisorSL hd hγ : GL (Fin 2) ℝ) • _ from rfl,
    UpperHalfPlane.coe_smul_of_det_pos hdet2, denom_gamma0DivisorSL hd_pos hd hγ τ,
    mul_div_assoc']
  congr 1
  simp only [num, coe_SL_entry_C, (gamma0DivisorSL_entries hd hγ).1,
    (gamma0DivisorSL_entries hd hγ).2.1, Int.cast_mul, Int.cast_natCast]
  ring

private lemma cexp_twelfth_sum_eq_one {s : Finset ℕ} {f : ℕ → ℤ}
    (h24 : (24 : ℤ) ∣ ∑ d ∈ s, f d) :
    ∏ d ∈ s, cexp (π * I / 12 * (f d : ℂ)) = 1 := by
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  obtain ⟨m, hm⟩ := h24
  have hcast : ∑ d ∈ s, (f d : ℂ) = ((24 * m : ℤ) : ℂ) := by rw [← Int.cast_sum, hm]
  rw [hcast, show π * I / 12 * ((24 * m : ℤ) : ℂ) = (m : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private lemma neg_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : -γ ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd] at hγ ⊢
  simpa using hγ.neg_right

/-- **Newman's Theorem (base case: `γ ∈ Γ₀(N)` with `c > 0`, `d > 0`, `Odd d`)**:
under `IsNewmanEtaQuotient r N k`,
`(etaQuotient r N ∣[k] γ) = (jacobiSym (etaQuotientDisc r N k) (γ 1 1).natAbs : ℂ) •
etaQuotient r N`. -/
theorem etaQuotient_slash_of_pos_odd_d {r : ℕ → ℤ} {N : ℕ} {k : ℤ}
    (hN : IsNewmanEtaQuotient r N k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hc : 0 < γ 1 0) (hd_pos : 0 < γ 1 1) (hd_odd : Odd (γ 1 1)) :
    (etaQuotient r N ∣[k] γ) =
      (jacobiSym (etaQuotientDisc r N k) (γ 1 1).natAbs : ℂ) • etaQuotient r N := by
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set d := γ 1 1
  have hdet : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using γ.det_coe
  have hd_nat_odd : Odd d.natAbs := Int.natAbs_odd.mpr hd_odd
  have hd_eq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
  obtain ⟨c₀, hc₀⟩ := mem_Gamma0_iff_dvd.mp hγ
  have hcop_Nd : Nat.Coprime N d.natAbs := by
    have hcop_cd : IsCoprime c d := ⟨-b, a, by linear_combination hdet⟩
    have hcop_Nd_int : IsCoprime (N : ℤ) d := by
      have : IsCoprime ((N : ℤ) * c₀) d := by rwa [← hc₀]
      exact this.of_mul_left_left
    have h1 := Int.isCoprime_iff_gcd_eq_one.mp hcop_Nd_int
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at h1
    exact Nat.coprime_iff_gcd_eq_one.mpr h1
  ext τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, etaQuotient_def, etaQuotient_def]
  have hfactor : ∀ δ ∈ N.divisors,
      η ((δ : ℂ) * ((γ • τ : ℍ) : ℂ)) ^ r δ =
        ((jacobiSym (c / (δ : ℤ)) d.natAbs : ℂ) *
          cexp (π * I / 12 *
            (((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
              3 * d - 3 - 3 * (c / (δ : ℤ)) * d : ℤ) : ℂ))) ^ r δ *
          Complex.sqrt (denom γ τ) ^ r δ * η ((δ : ℂ) * (τ : ℂ)) ^ r δ := by
    intro δ hδ
    have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
    have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hc_div_pos : 0 < (gamma0DivisorSL hδ_dvd hγ) 1 0 := by
      rw [(gamma0DivisorSL_entries hδ_dvd hγ).2.2.1]
      have hδN : (δ : ℤ) ∣ c :=
        (Int.natCast_dvd_natCast.mpr hδ_dvd).trans (mem_Gamma0_iff_dvd.mp hγ)
      have hmul : (δ : ℤ) * (c / (δ : ℤ)) = c := Int.mul_ediv_cancel' hδN
      have hδZ : (0 : ℤ) < (δ : ℤ) := Int.natCast_pos.mpr hδ_pos
      nlinarith
    set τδ : ℍ := ⟨(δ : ℂ) * (τ : ℂ), im_nat_mul_pos hδ_pos τ⟩
    have hη := TauCeti.ModularForm.eta_smul (gamma0DivisorSL hδ_dvd hγ) τδ
    have hden_eq :
        ((gamma0DivisorSL hδ_dvd hγ 1 0 : ℤ) : ℂ) * (τδ : ℂ) +
          ((gamma0DivisorSL hδ_dvd hγ 1 1 : ℤ) : ℂ) =
          denom (gamma0DivisorSL hδ_dvd hγ) τδ := by
      simp [denom]
    rw [← nat_mul_smul_eq_gamma0DivisorSL hδ_pos hδ_dvd hγ τ, hden_eq,
      denom_gamma0DivisorSL hδ_pos hδ_dvd hγ τ] at hη
    have hmult_eq := TauCeti.ModularForm.etaMultiplier_eq_kroneckerSym_mul_of_c_nonneg_of_odd_d
      (gamma0DivisorSL hδ_dvd hγ) hc_div_pos.le
      (by simpa [(gamma0DivisorSL_entries hδ_dvd hγ).2.2.2] using hd_odd)
    simp only [gamma0DivisorSL_entries] at hmult_eq
    have hkron : (TauCeti.kroneckerSym (c / (δ : ℤ)) d : ℂ) =
        (jacobiSym (c / (δ : ℤ)) d.natAbs : ℂ) := by
      nth_rw 1 [← hd_eq]
      rw [TauCeti.kroneckerSym_eq_jacobiSym (c / (δ : ℤ)) hd_nat_odd]
    have hexp :
        cexp (2 * π * I *
            (((a + d) * (c / (δ : ℤ)) - ((δ : ℤ) * b) * d * ((c / (δ : ℤ)) ^ 2 - 1) +
              3 * d - 3 - 3 * (c / (δ : ℤ)) * d : ℤ) : ℂ) / 24) =
          cexp (π * I / 12 *
            (((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
              3 * d - 3 - 3 * (c / (δ : ℤ)) * d : ℤ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hmult_eq, hkron, hexp] at hη
    rw [hη, mul_zpow, mul_zpow]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hsqrt_ne : Complex.sqrt (denom γ τ) ≠ 0 := by
    intro h0; have hsq := Complex.sq_sqrt (denom γ τ); rw [h0, zero_pow two_ne_zero] at hsq
    exact UpperHalfPlane.denom_ne_zero γ τ hsq.symm
  have hsqrt_prod :
      (∏ δ ∈ N.divisors, Complex.sqrt (denom γ τ) ^ r δ) * (denom γ τ) ^ (-k) = 1 := by
    rw [finset_prod_zpow_const _ hsqrt_ne, hN.sum_eq, _root_.zpow_mul, zpow_two, ← sq,
      Complex.sq_sqrt, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero γ τ), add_neg_cancel, zpow_zero]
  suffices hmult :
      ∏ δ ∈ N.divisors,
        ((jacobiSym (c / (δ : ℤ)) d.natAbs : ℂ) *
          cexp (π * I / 12 *
            (((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
              3 * d - 3 - 3 * (c / (δ : ℤ)) * d : ℤ) : ℂ))) ^ r δ =
        (jacobiSym (etaQuotientDisc r N k) d.natAbs : ℂ) by
    rw [hmult]
    calc
      ((jacobiSym (etaQuotientDisc r N k) d.natAbs : ℂ) *
          ∏ δ ∈ N.divisors, Complex.sqrt (denom γ τ) ^ r δ) *
          (∏ δ ∈ N.divisors, η ((δ : ℂ) * (τ : ℂ)) ^ r δ) *
          denom γ τ ^ (-k)
          = (jacobiSym (etaQuotientDisc r N k) d.natAbs : ℂ) *
              ((∏ δ ∈ N.divisors, Complex.sqrt (denom γ τ) ^ r δ) * denom γ τ ^ (-k)) *
              (∏ δ ∈ N.divisors, η ((δ : ℂ) * (τ : ℂ)) ^ r δ) := by ring
      _ = (jacobiSym (etaQuotientDisc r N k) d.natAbs : ℂ) *
            ∏ δ ∈ N.divisors, η ((δ : ℂ) * (τ : ℂ)) ^ r δ := by rw [hsqrt_prod, mul_one]
  simp_rw [mul_zpow]
  rw [Finset.prod_mul_distrib]
  -- Part A: Exponential product equals `(-1) ^ (k.natAbs * (d.natAbs / 2))`.
  have hexp_prod :
      ∏ δ ∈ N.divisors,
        cexp (π * I / 12 *
          (((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
            3 * d - 3 - 3 * (c / (δ : ℤ)) * d : ℤ) : ℂ)) ^ r δ =
        ((-1 : ℤ) ^ (k.natAbs * (d.natAbs / 2)) : ℂ) := by
    have hrewrite : ∀ δ ∈ N.divisors,
        cexp (π * I / 12 *
          (((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
            3 * d - 3 - 3 * (c / (δ : ℤ)) * d : ℤ) : ℂ)) ^ r δ =
          cexp (π * I / 12 *
            ((r δ * ((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
              3 * d - 3 - 3 * (c / (δ : ℤ)) * d) : ℤ) : ℂ)) := fun δ _ ↦ by
      rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
    rw [Finset.prod_congr rfl hrewrite, ← Complex.exp_sum, ← Finset.mul_sum]
    set S_tot : ℤ := ∑ δ ∈ N.divisors,
      r δ * ((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
        3 * d - 3 - 3 * (c / (δ : ℤ)) * d)
    have h24_diff : (24 : ℤ) ∣ S_tot - 6 * (d - 1) * k := by
      have hdiv_eq : ∀ δ ∈ N.divisors, c / (δ : ℤ) = ((N / δ : ℕ) : ℤ) * c₀ := by
        intro δ hδ
        have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
        have hNmul : (N : ℤ) = (δ : ℤ) * ((N / δ : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hδ)).symm
        change γ 1 0 / (δ : ℤ) = _
        rw [hc₀, hNmul, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]
      have hterm : ∀ δ ∈ N.divisors,
          r δ * ((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
            3 * d - 3 - 3 * (c / (δ : ℤ)) * d) =
          ((a + d - 3 * d) * c₀ - b * d * c₀ * c) * (((N / δ : ℕ) : ℤ) * r δ) +
            (b * d) * ((δ : ℤ) * r δ) + (3 * (d - 1)) * r δ := by
        intro δ hδ
        have hNmul : (N : ℤ) = (δ : ℤ) * ((N / δ : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hδ)).symm
        have hcd := hdiv_eq δ hδ
        have hc_eq : c = (N : ℤ) * c₀ := hc₀
        have hsq : (δ : ℤ) * (c / (δ : ℤ)) ^ 2 = c₀ * c * ((N / δ : ℕ) : ℤ) := by
          rw [hcd, hc_eq, hNmul]; ring
        linear_combination (a + d - 3 * d) * r δ * hcd - b * d * r δ * hsq
      have hS_eq : S_tot =
          ((a + d - 3 * d) * c₀ - b * d * c₀ * c) *
              (∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ) +
            (b * d) * (∑ δ ∈ N.divisors, (δ : ℤ) * r δ) +
            (3 * (d - 1)) * (∑ δ ∈ N.divisors, r δ) := by
        dsimp only [S_tot]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hS_eq, hN.sum_eq]
      have hcancel :
          ((a + d - 3 * d) * c₀ - b * d * c₀ * c) *
              (∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ) +
            (b * d) * (∑ δ ∈ N.divisors, (δ : ℤ) * r δ) +
            (3 * (d - 1)) * (2 * k) - 6 * (d - 1) * k =
          ((a + d - 3 * d) * c₀ - b * d * c₀ * c) *
              (∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ) +
            (b * d) * (∑ δ ∈ N.divisors, (δ : ℤ) * r δ) := by ring
      rw [hcancel]
      exact dvd_add (dvd_mul_of_dvd_right hN.dvd_sum_div _) (dvd_mul_of_dvd_right hN.dvd_sum_mul _)
    have h12_eq : (24 : ℤ) ∣ 6 * (d - 1) * k - 12 * ((k.natAbs * (d.natAbs / 2) : ℕ) : ℤ) := by
      have hd2 : d - 1 = 2 * (d.natAbs / 2 : ℕ) := by
        have := Nat.odd_iff.mp hd_nat_odd; omega
      have hpar : (2 : ℤ) ∣ k - (k.natAbs : ℤ) := by
        rcases le_or_gt 0 k with hk | hk
        · rw [Int.natAbs_of_nonneg hk, sub_self]; exact dvd_zero 2
        · exact ⟨k, by omega⟩
      obtain ⟨t, ht⟩ := hpar
      refine ⟨t * (d.natAbs / 2 : ℕ), ?_⟩
      rw [hd2, Nat.cast_mul]; linear_combination 12 * ((d.natAbs / 2 : ℕ) : ℤ) * ht
    have h24_tot : (24 : ℤ) ∣ S_tot - 12 * ((k.natAbs * (d.natAbs / 2) : ℕ) : ℤ) := by
      simpa [sub_add_sub_cancel] using dvd_add h24_diff h12_eq
    obtain ⟨m, hm⟩ := h24_tot
    have hcast : ∑ δ ∈ N.divisors,
        ((r δ * ((a + d) * (c / (δ : ℤ)) + (δ : ℤ) * b * d * (1 - (c / (δ : ℤ)) ^ 2) +
          3 * d - 3 - 3 * (c / (δ : ℤ)) * d) : ℤ) : ℂ) =
        ((12 * ((k.natAbs * (d.natAbs / 2) : ℕ) : ℤ) + 24 * m : ℤ) : ℂ) := by
      rw [← Int.cast_sum]
      exact congrArg (Int.cast : ℤ → ℂ) (by dsimp only [S_tot] at hm; linarith)
    set n₀ : ℕ := k.natAbs * (d.natAbs / 2)
    have harg : π * I / 12 * ((12 * (n₀ : ℤ) + 24 * m : ℤ) : ℂ) =
        (n₀ : ℂ) * (π * I) + (m : ℂ) * (2 * π * I) := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_ofNat]
      ring
    rw [hcast, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
    push_cast; rfl
  -- Part B: Jacobi symbol product equals `jacobiSym (∏_{2 ∤ r δ} δ) d`.
  have hjac_prod :
      ∏ δ ∈ N.divisors, (jacobiSym (c / (δ : ℤ)) d.natAbs : ℂ) ^ r δ =
        (jacobiSym (∏ δ ∈ N.divisors, if r δ % 2 = 1 then (δ : ℤ) else 1) d.natAbs : ℂ) := by
    have hcop_c : Int.gcd c d.natAbs = 1 := by
      have h1 : Int.gcd c d = 1 :=
        Int.isCoprime_iff_gcd_eq_one.mp ⟨-b, a, by linear_combination hdet⟩
      rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs_gcd_natAbs]
    have hjc_pm : jacobiSym c d.natAbs = 1 ∨ jacobiSym c d.natAbs = -1 :=
      (jacobiSym.trichotomy _ _).resolve_left fun h0 ↦ (jacobiSym.eq_zero_iff.mp h0).2 hcop_c
    have hstep : ∀ δ ∈ N.divisors,
        (jacobiSym (c / (δ : ℤ)) d.natAbs : ℂ) ^ r δ =
          (jacobiSym c d.natAbs : ℂ) ^ r δ *
            ((jacobiSym (if r δ % 2 = 1 then (δ : ℤ) else 1) d.natAbs : ℤ) : ℂ) := by
      intro δ hδ
      have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
      have hδ_dvd_c : (δ : ℤ) ∣ c :=
        (Int.natCast_dvd_natCast.mpr hδ_dvd).trans (mem_Gamma0_iff_dvd.mp hγ)
      have hcop_δ : Int.gcd (δ : ℤ) d.natAbs = 1 := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
        exact Nat.coprime_iff_gcd_eq_one.mp (hcop_Nd.coprime_dvd_left hδ_dvd)
      have hmul_j : jacobiSym (δ : ℤ) d.natAbs * jacobiSym (c / (δ : ℤ)) d.natAbs =
          jacobiSym c d.natAbs := by
        rw [← jacobiSym.mul_left, Int.mul_ediv_cancel' hδ_dvd_c]
      have hjδ_pm : jacobiSym (δ : ℤ) d.natAbs = 1 ∨ jacobiSym (δ : ℤ) d.natAbs = -1 :=
        (jacobiSym.trichotomy _ _).resolve_left fun h0 ↦ (jacobiSym.eq_zero_iff.mp h0).2 hcop_δ
      have hdiv_j : jacobiSym (c / (δ : ℤ)) d.natAbs =
          jacobiSym c d.natAbs * jacobiSym (δ : ℤ) d.natAbs := by
        have hsq : jacobiSym (δ : ℤ) d.natAbs * jacobiSym (δ : ℤ) d.natAbs = 1 := by
          rcases hjδ_pm with h | h <;> simp [h]
        linear_combination jacobiSym (δ : ℤ) d.natAbs * hmul_j +
          jacobiSym (c / (δ : ℤ)) d.natAbs * (-hsq)
      rw [hdiv_j, Int.cast_mul, mul_zpow]
      congr 1
      by_cases hodd : r δ % 2 = 1
      · rw [ite_eq_left hodd]
        have hro : Odd (r δ) := Int.odd_iff.mpr hodd
        rcases hjδ_pm with h | h
        · simp [h]
        · rw [h, Int.cast_neg, Int.cast_one]
          exact hro.neg_one_zpow
      · rw [ite_eq_right hodd, jacobiSym.one_left, Int.cast_one]
        have hre : Even (r δ) := Int.even_iff.mpr (by omega)
        rcases hjδ_pm with h | h
        · simp [h]
        · rw [h, Int.cast_neg, Int.cast_one]
          exact hre.neg_one_zpow
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
    have hjc_ne : (jacobiSym c d.natAbs : ℂ) ≠ 0 := by
      rcases hjc_pm with h | h <;> simp [h]
    have hjc_even : ∏ δ ∈ N.divisors, (jacobiSym c d.natAbs : ℂ) ^ r δ = 1 := by
      rw [finset_prod_zpow_const _ hjc_ne, hN.sum_eq, _root_.zpow_mul, zpow_two]
      rcases hjc_pm with h | h <;> simp [h]
    rw [hjc_even, one_mul, ← Int.cast_prod]
    congr 1
    clear hstep hjc_ne hjc_even
    induction N.divisors using Finset.cons_induction with
    | empty => simp [jacobiSym.one_left]
    | cons x s hx ih => rw [Finset.prod_cons, Finset.prod_cons, jacobiSym.mul_left, ih]
  rw [hjac_prod, hexp_prod, etaQuotientDisc_def, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.at_neg_one hd_nat_odd, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hd_nat_odd),
    ← pow_mul, mul_comm (d.natAbs / 2)]
  push_cast; ring

/-- Translation invariance of a Newman eta quotient: `etaQuotient r N ∣[k] T = etaQuotient r N`. -/
theorem etaQuotient_slash_T {r : ℕ → ℤ} {N : ℕ} {k : ℤ} (hN : IsNewmanEtaQuotient r N k) :
    (etaQuotient r N ∣[k] ModularGroup.T) = etaQuotient r N := by
  ext τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hdenT : denom (ModularGroup.T : SL(2, ℤ)) τ = 1 := by
    simp [denom, ModularGroup.coe_T]
  rw [hdenT, _root_.one_zpow, mul_one, etaQuotient_def, etaQuotient_def]
  have hterm : ∀ d ∈ N.divisors,
      η ((d : ℂ) * ((1 : ℝ) +ᵥ τ : ℍ)) ^ r d =
        cexp (π * I / 12 * (((d : ℤ) * r d : ℤ) : ℂ)) * η ((d : ℂ) * (τ : ℂ)) ^ r d := by
    intro d _
    have harg : (d : ℂ) * ((1 : ℝ) +ᵥ τ : ℍ) = (d : ℂ) * (τ : ℂ) + ((d : ℤ) : ℂ) := by
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]; push_cast; ring
    rw [harg, TauCeti.ModularForm.eta_add_intCast, mul_zpow, ← Complex.exp_intCast_mul]
    congr 2; push_cast; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
    cexp_twelfth_sum_eq_one hN.dvd_sum_mul, one_mul]

/-- Right-multiplying `γ ∈ Γ₀(N)` with `c > 0` by a suitable `T ^ j` yields `γ' ∈ Γ₀(N)` with
the same `c > 0`, `γ' 1 1 > 0`, `Odd (γ' 1 1)`, and `γ' 1 1 ≡ γ 1 1 (mod N)`. -/
private lemma exists_right_shift_pos_odd_d {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (hc : 0 < γ 1 0) :
    ∃ j : ℤ, 0 < (γ * ModularGroup.T ^ j) 1 0 ∧ 0 < (γ * ModularGroup.T ^ j) 1 1 ∧
      Odd ((γ * ModularGroup.T ^ j) 1 1) ∧
      (γ * ModularGroup.T ^ j) ∈ Gamma0 N ∧
      ((γ * ModularGroup.T ^ j) 1 1 : ZMod N) = (γ 1 1 : ZMod N) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hpar : Odd (γ 1 1) ∨ Odd (γ 1 0) := by
    by_contra h
    push Not at h
    have he := (h.1.mul_left (γ 0 0)).sub (h.2.mul_left (γ 0 1))
    rw [hdet] at he
    exact Int.not_even_one he
  set m : ℤ := (γ 1 1).natAbs + 1
  classical
  set j : ℤ := if Odd (γ 1 1) then 2 * m else 2 * m + 1
  have hmul_entries :
      (γ * ModularGroup.T ^ j) 1 0 = γ 1 0 ∧
      (γ * ModularGroup.T ^ j) 1 1 = γ 1 1 + j * γ 1 0 := by
    refine ⟨?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]; ring
  refine ⟨j, hmul_entries.1 ▸ hc, ?_, ?_, ?_, ?_⟩
  · rw [hmul_entries.2]
    have h1 : (γ 1 1).natAbs + 1 ≤ j := by dsimp only [j, m]; split_ifs <;> omega
    have h2 : -(γ 1 1) ≤ (γ 1 1).natAbs := by omega
    nlinarith
  · rw [hmul_entries.2]
    by_cases hd : Odd (γ 1 1)
    · have hj_eq : j = 2 * m := ite_eq_left hd
      rw [hj_eq]
      obtain ⟨t, ht⟩ := hd
      exact ⟨t + m * γ 1 0, by linear_combination ht⟩
    · have hc_odd : Odd (γ 1 0) := hpar.resolve_left hd
      have hd_even : Even (γ 1 1) := Int.not_odd_iff_even.mp hd
      have hj_eq : j = 2 * m + 1 := ite_eq_right hd
      rw [hj_eq]
      exact hd_even.add_odd ((show Odd (2 * m + 1) from ⟨m, rfl⟩).mul hc_odd)
  · rw [mem_Gamma0_iff_dvd, hmul_entries.1]
    exact mem_Gamma0_iff_dvd.mp hγ
  · rw [hmul_entries.2]
    obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
    rw [ht]; push_cast; simp

/-- **Newman's Theorem for trivial nebentypus (`IsSquare (etaQuotientDisc r N k)`)**:
if `IsNewmanEtaQuotient r N k` and `IsSquare (etaQuotientDisc r N k)`, then
`etaQuotient r N ∣[k] γ = etaQuotient r N` for EVERY `γ ∈ Gamma0 N`. -/
theorem etaQuotient_slash_Gamma0_of_isSquare {r : ℕ → ℤ} {N : ℕ} {k : ℤ}
    (hN : IsNewmanEtaQuotient r N k) (hsq : IsSquare (etaQuotientDisc r N k))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (etaQuotient r N ∣[k] γ) = etaQuotient r N := by
  have hk_even : Even k := by
    have hnonneg : 0 ≤ etaQuotientDisc r N k := by
      obtain ⟨s, hs⟩ := hsq; rw [hs]; exact mul_self_nonneg s
    have hprod_pos : 0 < ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1 := by
      refine Finset.prod_pos fun d hd ↦ ?_
      split_ifs
      · exact Int.natCast_pos.mpr (Nat.pos_of_mem_divisors hd)
      · exact one_pos
    rw [etaQuotientDisc_def] at hnonneg
    rcases Int.even_or_odd k with hk | hk
    · exact hk
    · exfalso
      rw [(Int.natAbs_odd.mpr hk).neg_one_pow, neg_one_mul] at hnonneg
      linarith
  set f : ℍ → ℂ := etaQuotient r N
  have hTj (j : ℤ) : (f ∣[k] (ModularGroup.T ^ j)) = f :=
    TauCeti.ModularForm.SL_slash_zpow_eq_self_of_slash_eq (etaQuotient_slash_T hN) j
  have hpos_case (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hcA : 0 < A 1 0) :
      (f ∣[k] A) = f := by
    obtain ⟨j, hc', hd_pos', hd_odd', hA', _⟩ := exists_right_shift_pos_odd_d hA hcA
    have hslash := etaQuotient_slash_of_pos_odd_d hN hA' hc' hd_pos' hd_odd'
    have hcop_D : Int.gcd (etaQuotientDisc r N k) ((A * ModularGroup.T ^ j) 1 1).natAbs = 1 := by
      set d' := ((A * ModularGroup.T ^ j) 1 1).natAbs
      have hdet' : (A * ModularGroup.T ^ j) 0 0 * (A * ModularGroup.T ^ j) 1 1 -
          (A * ModularGroup.T ^ j) 0 1 * (A * ModularGroup.T ^ j) 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using (A * ModularGroup.T ^ j).det_coe
      have hcopN : Nat.Coprime N d' := by
        have hcop_c : IsCoprime ((A * ModularGroup.T ^ j) 1 0) ((A * ModularGroup.T ^ j) 1 1) :=
          ⟨-(A * ModularGroup.T ^ j) 0 1, (A * ModularGroup.T ^ j) 0 0, by linear_combination hdet'⟩
        obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hA'
        rw [ht] at hcop_c
        have hcop_int := Int.isCoprime_iff_gcd_eq_one.mp hcop_c.of_mul_left_left
        exact Nat.coprime_iff_gcd_eq_one.mpr (by
          simpa [Int.gcd_eq_natAbs_gcd_natAbs, d'] using hcop_int)
      rw [etaQuotientDisc_def, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
        ← Nat.coprime_iff_gcd_eq_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
        Int.natAbs_one, one_pow, one_mul, Int.natAbs_prod]
      refine Nat.Coprime.prod_left fun δ hδ ↦ ?_
      split_ifs
      · simpa using hcopN.coprime_dvd_left (Nat.dvd_of_mem_divisors hδ)
      · simp
    obtain ⟨s, hs⟩ := hsq
    have hcop_s : Int.gcd s ((A * ModularGroup.T ^ j) 1 1).natAbs = 1 := by
      rw [hs, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one,
        Int.natAbs_mul, Nat.coprime_mul_iff_left] at hcop_D
      have h1 : s.natAbs.gcd ((A * ModularGroup.T ^ j) 1 1).natAbs = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp hcop_D.1
      rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    have hj1 : jacobiSym (etaQuotientDisc r N k) ((A * ModularGroup.T ^ j) 1 1).natAbs = 1 := by
      rw [hs, ← sq, jacobiSym.sq_one' hcop_s]
    rw [hj1, Int.cast_one, one_smul] at hslash
    calc
      f ∣[k] A
          = (f ∣[k] (A * ModularGroup.T ^ j)) ∣[k] (ModularGroup.T ^ (-j)) := by
            rw [← SlashAction.slash_mul, mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
              mul_one]
      _ = f ∣[k] (ModularGroup.T ^ (-j)) := by rw [hslash]
      _ = f := hTj (-j)
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hpos := hpos_case (-γ) (neg_mem_Gamma0 hγ) (by simpa using neg_pos.mpr hc)
    rw [TauCeti.ModularForm.SL_slash_neg, hk_even.neg_one_zpow, one_smul] at hpos
    exact hpos
  · rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
    · rw [h]; exact hTj _
    · rw [h, TauCeti.ModularForm.SL_slash_neg, hk_even.neg_one_zpow, one_smul]; exact hTj _
  · exact hpos_case γ hγ hc

/-- **Newman's Theorem with Kronecker nebentypus**: if `IsNewmanEtaQuotient r N k`, and
`D = etaQuotientDisc r N k` satisfies `D ≡ 0, 1 (mod 4)` and `D ∣ (N : ℤ)`, then for EVERY
`γ ∈ Gamma0 N`,
`etaQuotient r N ∣[k] γ = (TauCeti.kroneckerSym D (γ 1 1) : ℂ) • etaQuotient r N`. -/
theorem etaQuotient_slash_Gamma0_kronecker {r : ℕ → ℤ} {N : ℕ} {k : ℤ}
    (hN : IsNewmanEtaQuotient r N k)
    (hD_mod : etaQuotientDisc r N k ≡ 0 [ZMOD 4] ∨ etaQuotientDisc r N k ≡ 1 [ZMOD 4])
    (hDN : etaQuotientDisc r N k ∣ (N : ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (etaQuotient r N ∣[k] γ) = (TauCeti.kroneckerSym (etaQuotientDisc r N k) (γ 1 1) : ℂ) •
      etaQuotient r N := by
  set D := etaQuotientDisc r N k
  set f : ℍ → ℂ := etaQuotient r N
  have hD_sign : TauCeti.kroneckerSym D (-1) = (-1 : ℤ) ^ k.natAbs := by
    rw [TauCeti.kroneckerSym_neg_one_right]
    have hprod_pos : 0 < ∏ d ∈ N.divisors, if r d % 2 = 1 then (d : ℤ) else 1 := by
      refine Finset.prod_pos fun d hd ↦ ?_
      split_ifs
      · exact Int.natCast_pos.mpr (Nat.pos_of_mem_divisors hd)
      · exact one_pos
    rcases Int.even_or_odd k with hk | hk
    · have he : Even k.natAbs := Int.natAbs_even.mpr hk
      have hpos : 0 < D := by
        dsimp only [D]; rw [etaQuotientDisc_def, he.neg_one_pow, one_mul]; exact hprod_pos
      rw [he.neg_one_pow, ite_eq_right hpos.not_gt]
    · have ho : Odd k.natAbs := Int.natAbs_odd.mpr hk
      have hneg : D < 0 := by
        dsimp only [D]; rw [etaQuotientDisc_def, ho.neg_one_pow, neg_one_mul]; linarith
      rw [ho.neg_one_pow, ite_eq_left hneg]
  have hD_ne_neg1 : D ≠ -1 := by
    intro h
    rcases hD_mod with h0 | h1
    · rw [h] at h0; revert h0; decide
    · rw [h] at h1; revert h1; decide
  have hD_neg_one_zpow : ((-1 : ℂ) ^ k) = (TauCeti.kroneckerSym D (-1) : ℂ) := by
    rw [hD_sign]
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow, (Int.natAbs_even.mpr hk).neg_one_pow, Int.cast_one]
    · rw [hk.neg_one_zpow, (Int.natAbs_odd.mpr hk).neg_one_pow, Int.cast_neg, Int.cast_one]
  have hTj (j : ℤ) : (f ∣[k] (ModularGroup.T ^ j)) = f :=
    TauCeti.ModularForm.SL_slash_zpow_eq_self_of_slash_eq (etaQuotient_slash_T hN) j
  have hpos_case (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hcA : 0 < A 1 0) :
      (f ∣[k] A) = (TauCeti.kroneckerSym D (A 1 1) : ℂ) • f := by
    obtain ⟨j, hc', hd_pos', hd_odd', hA', hmodN⟩ := exists_right_shift_pos_odd_d hA hcA
    have hslash := etaQuotient_slash_of_pos_odd_d hN hA' hc' hd_pos' hd_odd'
    have hkron_eq :
        jacobiSym D ((A * ModularGroup.T ^ j) 1 1).natAbs = TauCeti.kroneckerSym D (A 1 1) := by
      have h1 : TauCeti.kroneckerSym D ((A * ModularGroup.T ^ j) 1 1) =
          jacobiSym D ((A * ModularGroup.T ^ j) 1 1).natAbs := by
        rw [TauCeti.kroneckerSym_of_odd D hd_odd',
          ite_eq_right (fun h ↦ hd_pos'.not_gt h.2), one_mul]
      rw [← h1]
      refine TauCeti.kroneckerSym_mod_right' hD_mod (Int.modEq_iff_dvd.mpr ?_)
      have hN_dvd : (N : ℤ) ∣ (A 1 1) - (A * ModularGroup.T ^ j) 1 1 :=
        Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmodN.symm).symm
      exact hDN.trans hN_dvd
    rw [show etaQuotientDisc r N k = D from rfl, hkron_eq] at hslash
    calc
      f ∣[k] A
          = (f ∣[k] (A * ModularGroup.T ^ j)) ∣[k] (ModularGroup.T ^ (-j)) := by
            rw [← SlashAction.slash_mul, mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
              mul_one]
      _ = ((TauCeti.kroneckerSym D (A 1 1) : ℂ) • f) ∣[k]
            (ModularGroup.T ^ (-j)) := by rw [hslash]
      _ = (TauCeti.kroneckerSym D (A 1 1) : ℂ) • f := by
            rw [ModularForm.SL_smul_slash, hTj (-j)]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hpos := hpos_case (-γ) (neg_mem_Gamma0 hγ) (by simpa using neg_pos.mpr hc)
    rw [TauCeti.ModularForm.SL_slash_neg] at hpos
    have hkd : TauCeti.kroneckerSym D ((-γ) 1 1) =
        TauCeti.kroneckerSym D (-1) * TauCeti.kroneckerSym D (γ 1 1) := by
      have : (-γ) 1 1 = (-1) * γ 1 1 := by simp
      rw [this, TauCeti.kroneckerSym_mul_right_of_ne_neg_one hD_ne_neg1]
    rw [hkd, Int.cast_mul, ← hD_neg_one_zpow, mul_smul] at hpos
    exact (smul_right_inj (zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0))).mp hpos
  · rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
    · have h11 : γ 1 1 = 1 := by rw [h]; simp [ModularGroup.coe_T_zpow]
      rw [h11, TauCeti.kroneckerSym_one_right, Int.cast_one, one_smul, h]
      exact hTj _
    · have h11 : γ 1 1 = -1 := by rw [h]; simp [ModularGroup.coe_T_zpow]
      rw [h11, ← hD_neg_one_zpow, h, TauCeti.ModularForm.SL_slash_neg, hTj]
  · exact hpos_case γ hγ hc

/-! ### 4. Atkin–Lehner and Fricke Transformations of Eta Quotients -/

/-- The Atkin–Lehner permutation on divisors of `N` induced by an exact divisor `Q ∥ N`:
`atkinLehnerDivisor Q d = Q * d / (Nat.gcd Q d) ^ 2`. -/
def atkinLehnerDivisor (Q d : ℕ) : ℕ :=
  Q * d / Nat.gcd Q d ^ 2

/-- Defining formula for `ModularForm.atkinLehnerDivisor`. -/
theorem atkinLehnerDivisor_def (Q d : ℕ) :
    atkinLehnerDivisor Q d = Q * d / Nat.gcd Q d ^ 2 := by
  rw [atkinLehnerDivisor]

@[simp, grind =]
theorem atkinLehnerDivisor_one (d : ℕ) :
    atkinLehnerDivisor 1 d = d := by
  simp [atkinLehnerDivisor_def]

/-- At `Q = N`, `atkinLehnerDivisor N d = N / d` for every `d ∣ N`. -/
@[simp, grind =]
theorem atkinLehnerDivisor_self {N d : ℕ} (hd : d ∣ N) :
    atkinLehnerDivisor N d = N / d := by
  rw [atkinLehnerDivisor_def, Nat.gcd_eq_right hd]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [sq, mul_comm N d, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hd0)]

private lemma atkinLehnerDivisor_eq_mul {Q d : ℕ} (hQ : 0 < Q) :
    atkinLehnerDivisor Q d = (Q / Nat.gcd Q d) * (d / Nat.gcd Q d) := by
  set g := Nat.gcd Q d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ
  have hQ_eq : Q = g * (Q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)).symm
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d)).symm
  rw [atkinLehnerDivisor_def]
  have hmul : Q * d = g ^ 2 * ((Q / g) * (d / g)) := by
    calc Q * d = (g * (Q / g)) * (g * (d / g)) := by nth_rw 1 [hQ_eq, hd_eq]
      _ = g ^ 2 * ((Q / g) * (d / g)) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hg_pos 2)]

private lemma div_gcd_dvd_div_of_exactDivisor {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    d / Nat.gcd Q d ∣ N / Q := by
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  set g := Nat.gcd Q d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ.pos
  have hcop : Nat.Coprime (d / g) (Q / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have h4 : g * (d / g) ∣ g * ((Q / g) * (N / Q)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d), Nat.mul_div_cancel' hQ.dvd]
    exact hd_dvd
  exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h4)

/-- For `Q ∥ N`, `atkinLehnerDivisor Q` maps `N.divisors` into `N.divisors`. -/
theorem atkinLehnerDivisor_mem_divisors {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    atkinLehnerDivisor Q d ∈ N.divisors := by
  rw [Nat.mem_divisors, atkinLehnerDivisor_eq_mul hQ.pos]
  refine ⟨?_, (Nat.mem_divisors.mp hd).2⟩
  have hmul_dvd : (Q / Nat.gcd Q d) * (d / Nat.gcd Q d) ∣ Q * (N / Q) :=
    mul_dvd_mul (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left Q d))
      (div_gcd_dvd_div_of_exactDivisor hQ hd)
  rwa [Nat.mul_div_cancel' hQ.dvd] at hmul_dvd

/-- `atkinLehnerDivisor Q` is an involution on `N.divisors` when `Q ∥ N`. -/
theorem atkinLehnerDivisor_involutive {Q N d : ℕ} (hQ : Q ∥ N) (hd : d ∈ N.divisors) :
    atkinLehnerDivisor Q (atkinLehnerDivisor Q d) = d := by
  set g := Nat.gcd Q d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ.pos
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_left Q d
  have hQ_eq : Q = g * (Q / g) := (Nat.mul_div_cancel' hg_dvd_Q).symm
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d)).symm
  have hd'_eq : atkinLehnerDivisor Q d = (Q / g) * (d / g) := atkinLehnerDivisor_eq_mul hQ.pos
  have hcop_dg_Q : Nat.Coprime (d / g) Q :=
    hQ.coprime.symm.coprime_dvd_left (div_gcd_dvd_div_of_exactDivisor hQ hd)
  have hgcd' : Nat.gcd Q (atkinLehnerDivisor Q d) = Q / g := by
    rw [hd'_eq, Nat.gcd_comm, hcop_dg_Q.gcd_mul_right_cancel (Q / g), Nat.gcd_comm,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hg_dvd_Q)]
  have hQg_pos : 0 < Q / g := Nat.div_pos (Nat.le_of_dvd hQ.pos hg_dvd_Q) hg_pos
  rw [atkinLehnerDivisor_def, hgcd', hd'_eq]
  have hmul2 : Q * ((Q / g) * (d / g)) = (Q / g) ^ 2 * d := by
    calc Q * ((Q / g) * (d / g)) = (g * (Q / g)) * ((Q / g) * (d / g)) := by nth_rw 1 [hQ_eq]
      _ = (Q / g) ^ 2 * (g * (d / g)) := by ring
      _ = (Q / g) ^ 2 * d := by rw [← hd_eq]
  rw [hmul2, Nat.mul_div_cancel_left _ (pow_pos hQg_pos 2)]

/-- The canonical `SL(2, ℤ)` matrix `γ` intertwining `d * (W • τ) = γ • (d' * τ)` for
`Q ∥ N`, an Atkin–Lehner matrix `M` for `(N, Q)`, and `d ∈ N.divisors`. -/
def atkinLehnerDivisorSL {N Q d : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (hd : d ∈ N.divisors) : SL(2, ℤ) :=
  let g := Nat.gcd Q d
  ⟨!![(g : ℤ) * (M 0 0 / (Q : ℤ)), ((d / g : ℕ) : ℤ) * M 0 1;
      ((N / (Q * (d / g)) : ℕ) : ℤ) * (M 1 0 / (N : ℤ)),
      ((Q / g : ℕ) : ℤ) * (M 1 1 / (Q : ℤ))], by
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ.pos
    have hQ_eq : Q = g * (Q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)).symm
    have hN_eq : N = Q * (N / Q) := (Nat.mul_div_cancel' hQ.dvd).symm
    have hdg_dvd_NQ : d / g ∣ N / Q := div_gcd_dvd_div_of_exactDivisor hQ hd
    have hN_fac : N = Q * (d / g) * (N / (Q * (d / g))) :=
      (Nat.mul_div_cancel' (by rw [hN_eq]; exact Nat.mul_dvd_mul_left Q hdg_dvd_NQ)).symm
    have hM00 : (Q : ℤ) * (M 0 0 / (Q : ℤ)) = M 0 0 := Int.mul_ediv_cancel' hM.dvd_apply_zero_zero
    have hM10 : (N : ℤ) * (M 1 0 / (N : ℤ)) = M 1 0 := Int.mul_ediv_cancel' hM.dvd_apply_one_zero
    have hM11 : (Q : ℤ) * (M 1 1 / (Q : ℤ)) = M 1 1 := Int.mul_ediv_cancel' hM.dvd_apply_one_one
    have hred : (Q : ℤ) * ((M 0 0 / (Q : ℤ)) * (M 1 1 / (Q : ℤ))) -
        ((N / Q : ℕ) : ℤ) * (M 0 1 * (M 1 0 / (N : ℤ))) = 1 := by
      have hQ0 : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne_zero
      have hNZ : (N : ℤ) = (Q : ℤ) * ((N / Q : ℕ) : ℤ) := by exact_mod_cast hN_eq
      have hdet := hM.det_eq
      rw [Matrix.det_fin_two] at hdet
      refine mul_left_cancel₀ hQ0 ?_
      set c' : ℤ := M 1 0 / (N : ℤ)
      have hM10' : (N : ℤ) * c' = M 1 0 := hM10
      rw [← hM00, ← hM11, ← hM10', hNZ] at hdet
      linear_combination hdet
    have hNQ_eq : ((N / Q : ℕ) : ℤ) =
        ((d / g : ℕ) : ℤ) * ((N / (Q * (d / g)) : ℕ) : ℤ) := by
      have : Q * (N / Q) = Q * ((d / g) * (N / (Q * (d / g)))) := by
        rw [← hN_eq, ← mul_assoc]; exact hN_fac
      exact_mod_cast Nat.eq_of_mul_eq_mul_left hQ.pos this
    rw [Matrix.det_fin_two_of]
    have hQZ : (Q : ℤ) = (g : ℤ) * ((Q / g : ℕ) : ℤ) := by exact_mod_cast hQ_eq
    linear_combination hred - ((M 0 0 / (Q : ℤ)) * (M 1 1 / (Q : ℤ))) * hQZ +
      (M 0 1 * (M 1 0 / (N : ℤ))) * hNQ_eq⟩

/-- **Matrix factorization for Atkin–Lehner action on a divisor `d ∣ N`**:
given `Q ∥ N`, an Atkin–Lehner matrix `M` for `(N, Q)`, and `d ∈ N.divisors`, setting
`g = gcd(Q, d)` and `d' = atkinLehnerDivisor Q d`, `γ = atkinLehnerDivisorSL hQ hM hd ∈ SL(2, ℤ)`
satisfies `d * (W • τ) = γ • (d' * τ)` and `denom γ (d' * τ) = g⁻¹ * denom W τ`. -/
theorem atkinLehner_divisor_factor {N Q d : ℕ} (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (hd : d ∈ N.divisors) :
    ∃ γ : SL(2, ℤ),
      γ 0 0 = (Nat.gcd Q d : ℤ) * (M 0 0 / (Q : ℤ)) ∧
      γ 0 1 = ((d / Nat.gcd Q d : ℕ) : ℤ) * M 0 1 ∧
      γ 1 0 = ((N / (Q * (d / Nat.gcd Q d)) : ℕ) : ℤ) * (M 1 0 / (N : ℤ)) ∧
      γ 1 1 = ((Q / Nat.gcd Q d : ℕ) : ℤ) * (M 1 1 / (Q : ℤ)) ∧
      (∀ τ : ℍ, (d : ℂ) * ((TauCeti.atkinLehnerGL hQ.pos hM • τ : ℍ) : ℂ) =
        ((γ • (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
          im_nat_mul_pos (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ :
          ℍ) : ℍ) : ℂ)) ∧
      (∀ τ : ℍ, denom γ
          (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
            im_nat_mul_pos (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ :
            ℍ) = ((Nat.gcd Q d : ℂ))⁻¹ * denom (TauCeti.atkinLehnerGL hQ.pos hM) τ) := by
  set g := Nat.gcd Q d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hQ.pos
  have hQ_eq : Q = g * (Q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left Q d)).symm
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right Q d)).symm
  have hN_eq : N = Q * (N / Q) := (Nat.mul_div_cancel' hQ.dvd).symm
  have hdg_dvd_NQ : d / g ∣ N / Q := div_gcd_dvd_div_of_exactDivisor hQ hd
  have hN_fac : N = Q * (d / g) * (N / (Q * (d / g))) :=
    (Nat.mul_div_cancel' (by rw [hN_eq]; exact Nat.mul_dvd_mul_left Q hdg_dvd_NQ)).symm
  have hM00 : (Q : ℤ) * (M 0 0 / (Q : ℤ)) = M 0 0 := Int.mul_ediv_cancel' hM.dvd_apply_zero_zero
  have hM10 : (N : ℤ) * (M 1 0 / (N : ℤ)) = M 1 0 := Int.mul_ediv_cancel' hM.dvd_apply_one_zero
  have hM11 : (Q : ℤ) * (M 1 1 / (Q : ℤ)) = M 1 1 := Int.mul_ediv_cancel' hM.dvd_apply_one_one
  set γ : SL(2, ℤ) := atkinLehnerDivisorSL hQ hM hd
  have hd'_eq : atkinLehnerDivisor Q d = (Q / g) * (d / g) := atkinLehnerDivisor_eq_mul hQ.pos
  have hgC_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hQC : (Q : ℂ) = (g : ℂ) * ((Q / g : ℕ) : ℂ) := by exact_mod_cast hQ_eq
  have hdC : (d : ℂ) = (g : ℂ) * ((d / g : ℕ) : ℂ) := by exact_mod_cast hd_eq
  have hNC : (N : ℂ) = (Q : ℂ) * ((d / g : ℕ) : ℂ) * ((N / (Q * (d / g)) : ℕ) : ℂ) := by
    exact_mod_cast hN_fac
  have hM00C : (Q : ℂ) * ((M 0 0 / (Q : ℤ) : ℤ) : ℂ) = (M 0 0 : ℂ) := by exact_mod_cast hM00
  have hM10C : (N : ℂ) * ((M 1 0 / (N : ℤ) : ℤ) : ℂ) = (M 1 0 : ℂ) := by exact_mod_cast hM10
  have hM11C : (Q : ℂ) * ((M 1 1 / (Q : ℤ) : ℤ) : ℂ) = (M 1 1 : ℂ) := by exact_mod_cast hM11
  have hγ_entries_C :
      (((γ : GL (Fin 2) ℝ) 0 0 : ℝ) : ℂ) = (g : ℂ) * ((M 0 0 / (Q : ℤ) : ℤ) : ℂ) ∧
      (((γ : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = ((d / g : ℕ) : ℂ) * (M 0 1 : ℂ) ∧
      (((γ : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) =
        ((N / (Q * (d / g)) : ℕ) : ℂ) * ((M 1 0 / (N : ℤ) : ℤ) : ℂ) ∧
      (((γ : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = ((Q / g : ℕ) : ℂ) * ((M 1 1 / (Q : ℤ) : ℤ) : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [coe_SL_entry_C]; change (((g : ℤ) * (M 0 0 / (Q : ℤ)) : ℤ) : ℂ) = _; push_cast; rfl
    · rw [coe_SL_entry_C]; change ((((d / g : ℕ) : ℤ) * M 0 1 : ℤ) : ℂ) = _; push_cast; rfl
    · rw [coe_SL_entry_C]
      change ((((N / (Q * (d / g)) : ℕ) : ℤ) * (M 1 0 / (N : ℤ)) : ℤ) : ℂ) = _; push_cast; rfl
    · rw [coe_SL_entry_C]
      change ((((Q / g : ℕ) : ℤ) * (M 1 1 / (Q : ℤ)) : ℤ) : ℂ) = _; push_cast; rfl
  have hW_entries_C :
      (((TauCeti.atkinLehnerGL hQ.pos hM : GL (Fin 2) ℝ) 0 0 : ℝ) : ℂ) = (M 0 0 : ℂ) ∧
      (((TauCeti.atkinLehnerGL hQ.pos hM : GL (Fin 2) ℝ) 0 1 : ℝ) : ℂ) = (M 0 1 : ℂ) ∧
      (((TauCeti.atkinLehnerGL hQ.pos hM : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) = (M 1 0 : ℂ) ∧
      (((TauCeti.atkinLehnerGL hQ.pos hM : GL (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = (M 1 1 : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [TauCeti.coe_atkinLehnerGL]
  have hden_rel : ∀ τ : ℍ,
      denom γ (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
        im_nat_mul_pos (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ : ℍ) =
      ((g : ℂ))⁻¹ * denom (TauCeti.atkinLehnerGL hQ.pos hM) τ := by
    intro τ
    have h1 : (g : ℂ) *
        denom γ (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
          im_nat_mul_pos (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ : ℍ) =
        denom (TauCeti.atkinLehnerGL hQ.pos hM) τ := by
      simp only [denom, hγ_entries_C.2.2.1, hγ_entries_C.2.2.2, hW_entries_C.2.2.1,
        hW_entries_C.2.2.2, hd'_eq, Nat.cast_mul]
      linear_combination
        (((N / (Q * (d / g)) : ℕ) : ℂ) * ((M 1 0 / (N : ℤ) : ℤ) : ℂ) *
          ((d / g : ℕ) : ℂ) * (τ : ℂ)) * (-hQC) +
        (((M 1 0 / (N : ℤ) : ℤ) : ℂ) * (τ : ℂ)) * (-hNC) + (τ : ℂ) * hM10C +
        ((M 1 1 / (Q : ℤ) : ℤ) : ℂ) * (-hQC) + hM11C
    rw [← h1, inv_mul_cancel_left₀ hgC_ne]
  refine ⟨γ, rfl, rfl, rfl, rfl, fun τ ↦ ?_, hden_rel⟩
  have hdetγ : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  rw [UpperHalfPlane.coe_smul_of_det_pos (TauCeti.val_det_atkinLehnerGL_pos hQ.pos hM),
    show γ • _ = (γ : GL (Fin 2) ℝ) • _ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdetγ,
    hden_rel τ]
  have hdenW_ne : denom (TauCeti.atkinLehnerGL hQ.pos hM) τ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (TauCeti.atkinLehnerGL hQ.pos hM) τ
  have hnum_rel :
      (d : ℂ) * num (TauCeti.atkinLehnerGL hQ.pos hM) τ =
        (g : ℂ) * num γ (⟨(atkinLehnerDivisor Q d : ℂ) * (τ : ℂ),
          im_nat_mul_pos
            (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ hd)) τ⟩ : ℍ) := by
    simp only [num, hγ_entries_C.1, hγ_entries_C.2.1, hW_entries_C.1, hW_entries_C.2.1,
      hd'_eq, Nat.cast_mul]
    linear_combination ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) * hdC +
      ((g : ℂ) * ((d / g : ℕ) : ℂ) * (τ : ℂ)) * (-hM00C) +
      ((g : ℂ) * ((d / g : ℕ) : ℂ) * ((M 0 0 / (Q : ℤ) : ℤ) : ℂ) * (τ : ℂ)) * hQC
  field_simp [hdenW_ne, hgC_ne]
  rw [mul_comm _ (g : ℂ)]
  exact hnum_rel

/-- **Fricke transformation of an eta quotient** under `TauCeti.frickeGL ℝ N = !![0, -1; N, 0]`:
for `∑ d ∈ N.divisors, r d = 2 * k`,
`(etaQuotient r N ∣[k] TauCeti.frickeGL ℝ N) τ =
  (-I) ^ k * (N : ℂ)⁻¹ * (∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d) *
    etaQuotient (fun d ↦ r (N / d)) N τ`. -/
theorem etaQuotient_slash_frickeGL {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (τ : ℍ) :
    (etaQuotient r N ∣[k] TauCeti.frickeGL ℝ N) τ =
      (-I) ^ k * (N : ℂ)⁻¹ *
        (∏ d ∈ N.divisors, ((Real.sqrt (N / d : ℕ) : ℂ)) ^ r d) *
        etaQuotient (fun d ↦ r (N / d)) N τ := by
  have hNpos : 0 < N := NeZero.pos N
  have hdet_pos : 0 < ((TauCeti.frickeGL ℝ N : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    TauCeti.val_det_frickeGL_pos
  rw [ModularForm.slash_apply, UpperHalfPlane.σ_eq_refl_of_det_pos hdet_pos,
    ContinuousAlgEquiv.refl_apply, TauCeti.val_det_frickeGL,
    abs_of_pos (Nat.cast_pos.mpr hNpos), etaQuotient_def, etaQuotient_def]
  have hsmul : ((TauCeti.frickeGL ℝ N • τ : ℍ) : ℂ) = -1 / ((N : ℂ) * (τ : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
    simp [num, denom, TauCeti.coe_frickeGL]
  have hden : denom (TauCeti.frickeGL ℝ N) τ = (N : ℂ) * (τ : ℂ) := by
    simp [denom, TauCeti.coe_frickeGL]
  have hfactor : ∀ d ∈ N.divisors,
      η ((d : ℂ) * ((TauCeti.frickeGL ℝ N • τ : ℍ) : ℂ)) ^ r d =
        cexp (-(π * I / 4)) ^ r d * ((Real.sqrt (N / d : ℕ) : ℂ)) ^ r d *
          Complex.sqrt (τ : ℂ) ^ r d * η (((N / d : ℕ) : ℂ) * (τ : ℂ)) ^ r d := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hNd_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hd_dvd) hd_pos
    have harg : (d : ℂ) * ((TauCeti.frickeGL ℝ N • τ : ℍ) : ℂ) =
        -1 / (((N / d : ℕ) : ℂ) * (τ : ℂ)) := by
      rw [hsmul]
      have hNmul : (N : ℂ) = (d : ℂ) * ((N / d : ℕ) : ℂ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
      rw [hNmul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hNdC : ((N / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNd_pos.ne'
      field_simp [hdC, hNdC, τ.ne_zero]
    set τ' : ℍ := ⟨((N / d : ℕ) : ℂ) * (τ : ℂ), im_nat_mul_pos hNd_pos τ⟩
    have hη : η (-1 / (τ' : ℂ)) =
        cexp (-(π * I / 4)) * Complex.sqrt (τ' : ℂ) * η (τ' : ℂ) := by
      have hs := TauCeti.ModularForm.eta_smul ModularGroup.S τ'
      rw [TauCeti.ModularForm.etaMultiplier_S, UpperHalfPlane.modular_S_smul] at hs
      simpa [ModularGroup.coe_S, neg_div] using hs
    have hsqrt : Complex.sqrt (τ' : ℂ) = (Real.sqrt (N / d : ℕ) : ℂ) * Complex.sqrt (τ : ℂ) := by
      change Complex.sqrt ((((N / d : ℕ) : ℝ) : ℂ) * (τ : ℂ)) = _
      rw [Complex.sqrt, Complex.ofReal_mul_cpow (Nat.cast_nonneg _) (τ : ℂ) 2⁻¹]
      congr 1
      exact Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (Nat.cast_nonneg _))
    rw [harg, show -1 / (((N / d : ℕ) : ℂ) * (τ : ℂ)) = -1 / (τ' : ℂ) from rfl, hη, hsqrt,
      mul_zpow, mul_zpow, mul_zpow]
    ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, hden]
  have hphase : ∏ d ∈ N.divisors, cexp (-(π * I / 4)) ^ r d = (-I) ^ k := by
    rw [finset_prod_zpow_const _ (Complex.exp_ne_zero _), hsum, _root_.zpow_mul, zpow_two,
      ← Complex.exp_add]
    have hpi2 : -(π * I / 4) + -(π * I / 4) = -(π / 2 * I) := by ring
    rw [hpi2, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hsqrt_ne : Complex.sqrt (τ : ℂ) ≠ 0 := by
    intro h0; have hsq := Complex.sq_sqrt (τ : ℂ); rw [h0, zero_pow two_ne_zero] at hsq
    exact τ.ne_zero hsq.symm
  have htau : (∏ d ∈ N.divisors, Complex.sqrt (τ : ℂ) ^ r d) * ((N : ℂ) * (τ : ℂ)) ^ (-k) =
      (N : ℂ) ^ (-k) := by
    rw [finset_prod_zpow_const _ hsqrt_ne, hsum, _root_.zpow_mul, zpow_two, ← sq, Complex.sq_sqrt,
      mul_zpow,
      show (τ : ℂ) ^ k * ((N : ℂ) ^ (-k) * (τ : ℂ) ^ (-k)) =
        (N : ℂ) ^ (-k) * ((τ : ℂ) ^ k * (τ : ℂ) ^ (-k)) by ring,
      ← zpow_add₀ τ.ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have hreindex :
      ∏ d ∈ N.divisors, η (((N / d : ℕ) : ℂ) * (τ : ℂ)) ^ r d =
        ∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (N / d) := by
    refine Finset.prod_bij (fun d _ ↦ N / d)
      (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hNpos.ne'⟩)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hNpos.ne'
        have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hNpos.ne'
        rw [← h1, h, h2])
      (fun d hd ↦ ⟨N / d,
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hNpos.ne'⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hNpos.ne'⟩)
      (fun d hd ↦ by rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hNpos.ne'])
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN_comb : ((N : ℝ) : ℂ) ^ (k - 1) * (N : ℂ) ^ (-k) = (N : ℂ)⁻¹ := by
    rw [Complex.ofReal_natCast, ← zpow_add₀ hN_ne, show k - 1 + -k = -1 by ring,
      _root_.zpow_neg_one]
  rw [hphase, hreindex]
  calc
    (-I) ^ k * (∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d) *
        (∏ d ∈ N.divisors, Complex.sqrt (τ : ℂ) ^ r d) *
        (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (N / d)) *
        ((N : ℝ) : ℂ) ^ (k - 1) * ((N : ℂ) * (τ : ℂ)) ^ (-k)
        = (-I) ^ k * (((N : ℝ) : ℂ) ^ (k - 1) *
            ((∏ d ∈ N.divisors, Complex.sqrt (τ : ℂ) ^ r d) * ((N : ℂ) * (τ : ℂ)) ^ (-k))) *
          (∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d) *
          (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (N / d)) := by ring
    _ = (-I) ^ k * (N : ℂ)⁻¹ *
          (∏ d ∈ N.divisors, (Real.sqrt (N / d : ℕ) : ℂ) ^ r d) *
          (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (N / d)) := by rw [htau, hN_comb]

/-- **General Atkin–Lehner transformation of an eta quotient** under any Atkin–Lehner matrix
`M` for `(N, Q)` (`Q ∥ N`):
for `∑ d ∈ N.divisors, r d = 2 * k`,
`(etaQuotient r N ∣[k] TauCeti.atkinLehnerGL hQ.pos hM) τ` equals an explicit constant times
`etaQuotient (fun d ↦ r (atkinLehnerDivisor Q d)) N τ`. -/
theorem etaQuotient_slash_atkinLehnerGL {r : ℕ → ℤ} {N Q : ℕ} [NeZero N] {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (hQ : Q ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : TauCeti.IsAtkinLehnerMatrix N Q M) (τ : ℍ) :
    (etaQuotient r N ∣[k] TauCeti.atkinLehnerGL hQ.pos hM) τ =
      (Q : ℂ) ^ (k - 1) *
        (∏ d ∈ N.divisors.attach,
          (TauCeti.ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.property) *
            (Real.sqrt (Nat.gcd Q d.val) : ℂ)⁻¹) ^ r d.val) *
        etaQuotient (fun d ↦ r (atkinLehnerDivisor Q d)) N τ := by
  have hdet_pos := TauCeti.val_det_atkinLehnerGL_pos hQ.pos hM
  rw [ModularForm.slash_apply, UpperHalfPlane.σ_eq_refl_of_det_pos hdet_pos,
    ContinuousAlgEquiv.refl_apply, TauCeti.val_det_atkinLehnerGL,
    abs_of_pos (Nat.cast_pos.mpr hQ.pos), etaQuotient_def, etaQuotient_def,
    ← Finset.prod_attach N.divisors
      (fun d ↦ η ((d : ℂ) * ((TauCeti.atkinLehnerGL hQ.pos hM • τ : ℍ) : ℂ)) ^ r d)]
  set W := TauCeti.atkinLehnerGL hQ.pos hM
  have hfactor : ∀ d ∈ N.divisors.attach,
      η ((d.val : ℂ) * ((W • τ : ℍ) : ℂ)) ^ r d.val =
        (TauCeti.ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.property) *
          (Real.sqrt (Nat.gcd Q d.val) : ℂ)⁻¹) ^ r d.val *
        Complex.sqrt (denom W τ) ^ r d.val *
        η ((atkinLehnerDivisor Q d.val : ℂ) * (τ : ℂ)) ^ r d.val := by
    intro d _
    obtain ⟨γ, h00, h01, h10, h11, hsmul, hden⟩ := atkinLehner_divisor_factor hQ hM d.property
    have hγ_eq : γ = atkinLehnerDivisorSL hQ hM d.property := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [atkinLehnerDivisorSL, h00, h01, h10, h11]
    rw [hγ_eq] at hsmul hden
    set g := Nat.gcd Q d.val
    set τ' : ℍ := ⟨(atkinLehnerDivisor Q d.val : ℂ) * (τ : ℂ),
      im_nat_mul_pos (Nat.pos_of_mem_divisors (atkinLehnerDivisor_mem_divisors hQ d.property)) τ⟩
    have hη := TauCeti.ModularForm.eta_smul (atkinLehnerDivisorSL hQ hM d.property) τ'
    have hdenom_eq :
        ((atkinLehnerDivisorSL hQ hM d.property 1 0 : ℤ) : ℂ) * (τ' : ℂ) +
          ((atkinLehnerDivisorSL hQ hM d.property 1 1 : ℤ) : ℂ) =
          denom (atkinLehnerDivisorSL hQ hM d.property) τ' := by
      simp [denom]
    rw [hdenom_eq, hden τ] at hη
    have hsqrt_split :
        Complex.sqrt (((g : ℂ))⁻¹ * denom W τ) =
          (Real.sqrt g : ℂ)⁻¹ * Complex.sqrt (denom W τ) := by
      have hgR_inv : ((g : ℂ))⁻¹ = (((g : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hgR_inv, Complex.sqrt, Complex.ofReal_mul_cpow (inv_nonneg.mpr (Nat.cast_nonneg g))]
      congr 1
      change Complex.sqrt (((g : ℝ)⁻¹ : ℝ) : ℂ) = _
      rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg g))),
        Complex.ofReal_re, Real.sqrt_inv, Complex.ofReal_inv]
    rw [hsmul τ, hη, hsqrt_split]
    rw [show TauCeti.ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.property) *
          ((Real.sqrt g : ℂ)⁻¹ * Complex.sqrt (denom W τ)) *
          η ((atkinLehnerDivisor Q d.val : ℂ) * (τ : ℂ)) =
        (TauCeti.ModularForm.etaMultiplier (atkinLehnerDivisorSL hQ hM d.property) *
          (Real.sqrt g : ℂ)⁻¹) * Complex.sqrt (denom W τ) *
          η ((atkinLehnerDivisor Q d.val : ℂ) * (τ : ℂ)) by ring,
      mul_zpow, mul_zpow]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hsqrt_ne : Complex.sqrt (denom W τ) ≠ 0 := by
    intro h0; have hsq := Complex.sq_sqrt (denom W τ); rw [h0, zero_pow two_ne_zero] at hsq
    exact UpperHalfPlane.denom_ne_zero W τ hsq.symm
  have hden_cancel :
      (∏ d ∈ N.divisors.attach, Complex.sqrt (denom W τ) ^ r d.val) * denom W τ ^ (-k) = 1 := by
    rw [Finset.prod_attach N.divisors (fun d ↦ Complex.sqrt (denom W τ) ^ r d),
      finset_prod_zpow_const _ hsqrt_ne, hsum, _root_.zpow_mul, zpow_two, ← sq,
      Complex.sq_sqrt, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero W τ), add_neg_cancel, zpow_zero]
  have hreindex :
      ∏ d ∈ N.divisors.attach, η ((atkinLehnerDivisor Q d.val : ℂ) * (τ : ℂ)) ^ r d.val =
        ∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (atkinLehnerDivisor Q d) := by
    rw [Finset.prod_attach N.divisors (fun d ↦ η ((atkinLehnerDivisor Q d : ℂ) * (τ : ℂ)) ^ r d)]
    refine Finset.prod_bij (fun d _ ↦ atkinLehnerDivisor Q d)
      (fun d hd ↦ atkinLehnerDivisor_mem_divisors hQ hd)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        rw [← atkinLehnerDivisor_involutive hQ hd₁, h, atkinLehnerDivisor_involutive hQ hd₂])
      (fun d hd ↦ ⟨atkinLehnerDivisor Q d, atkinLehnerDivisor_mem_divisors hQ hd,
        atkinLehnerDivisor_involutive hQ hd⟩)
      (fun d hd ↦ by rw [atkinLehnerDivisor_involutive hQ hd])
  rw [hreindex, Complex.ofReal_natCast]
  calc
    (∏ d ∈ N.divisors.attach, _) *
        (∏ d ∈ N.divisors.attach, Complex.sqrt (denom W τ) ^ r d.val) *
        (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (atkinLehnerDivisor Q d)) *
        (Q : ℂ) ^ (k - 1) * denom W τ ^ (-k)
        = (Q : ℂ) ^ (k - 1) * (∏ d ∈ N.divisors.attach, _) *
            ((∏ d ∈ N.divisors.attach, Complex.sqrt (denom W τ) ^ r d.val) *
              denom W τ ^ (-k)) *
            (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (atkinLehnerDivisor Q d)) := by ring
    _ = (Q : ℂ) ^ (k - 1) * (∏ d ∈ N.divisors.attach, _) *
          (∏ d ∈ N.divisors, η ((d : ℂ) * (τ : ℂ)) ^ r (atkinLehnerDivisor Q d)) := by
        rw [hden_cancel, mul_one]

end ModularForm
