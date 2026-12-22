module

public import TauCeti.FieldTheory.FunctionField.Differential.Comparison

import Mathlib.NumberTheory.FLT.MasonStothers
import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.RingTheory.Kaehler.PBasis

/-!
# Global Height, Divisorial Radicals, and the Mason–Stothers–Silverman Inequality

This module develops the reduced support divisor (`TauCeti.Divisor.radical`), divisorial radical
(`TauCeti.Divisor.functionRadical`), and global height (`TauCeti.Divisor.globalHeight`) on an
algebraic function field of one variable `F / k`, proves local valuation-order bounds for
logarithmic Weil differentials (`TauCeti.logWeilDifferential`) transported along the canonical
Kähler–Weil comparison, establishes the global Mason–Stothers–Silverman unit-sum and homogeneous
`a + b = c` inequalities, and derives the `S`-unit height bound, the function-field Fermat exponent
bound, and the classical polynomial Mason–Stothers theorem over any field `k` together with its
sharpness and positive-characteristic derivative-necessity witnesses.

## Main declarations

* `TauCeti.Divisor.radical`, `TauCeti.Divisor.functionRadical`, `TauCeti.Divisor.globalHeight`:
  reduced support divisor, divisorial radical, and `ℕ`-valued global height on `Fˣ`.
* `TauCeti.logWeilDifferential`: logarithmic Weil differential $\omega_u = u^{-1} d u$ and its
  three sharp local valuation-order bounds at places with separable residue field.
* `TauCeti.Divisor.mason_stothers_unit_sum`, `TauCeti.Divisor.mason_stothers_unit_sum_add`,
  `TauCeti.Divisor.mason_stothers_unit_sum_of_perfectField`,
  `TauCeti.Divisor.mason_stothers_homogeneous`, `TauCeti.D_ne_zero_iff_notMem_range_algebraMap`,
  `TauCeti.D_ne_zero_iff_not_exists_pow_eq`: global Mason–Stothers–Silverman height inequalities
  and explicit Kähler nonvanishing criteria.
* `TauCeti.Divisor.mason_stothers_s_unit`, `TauCeti.Divisor.fermat_exponent_bound`,
  `TauCeti.Divisor.not_exists_fermat_ratFunc`, `TauCeti.Divisor.not_exists_fermat_genus_one`:
  `S`-unit height bound and function-field Fermat exponent bounds.
* `Polynomial.mason_stothers`, `Polynomial.mason_stothers_sharp_X_add_one`,
  `Polynomial.mason_stothers_counterexample_char_p`: classical polynomial Mason–Stothers theorem
  (expressed via `UniqueFactorizationMonoid.radical`), sharpness witness, and `ZMod p`
  counterexample.
-/

public section

noncomputable section

open scoped IntermediateField Polynomial
open KaehlerDifferential UniqueFactorizationMonoid

namespace TauCeti

open AlgebraicGeometry

section FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- The **reduced support divisor** $\mathrm{rad}(D) = \sum_{P \in \mathrm{supp}(D)} P$ of
`D : Divisor k F`, with coefficient `1` on `D.support` and `0` outside. -/
def radical (D : Divisor k F) : Divisor k F := WeilDivisor.ofFinset D.support

/-- Definitional formula for `TauCeti.Divisor.radical`. -/
theorem radical_def (D : Divisor k F) : D.radical = WeilDivisor.ofFinset D.support := by
  rw [radical]

/-- Coefficient of `D.radical` at `P`: `0` when `D.coeff P = 0`, and `1` otherwise. -/
@[simp, grind =] theorem coeff_radical (D : Divisor k F) (P : Place k F) :
    D.radical.coeff P = if D.coeff P = 0 then 0 else 1 := by
  classical
  rw [radical_def, WeilDivisor.coeff_ofFinset]
  by_cases hP : P ∈ D.support
  · rw [ite_eq_left hP, ite_eq_right (WeilDivisor.mem_support_iff.mp hP)]
  · rw [ite_eq_right hP, ite_eq_left (not_not.mp (WeilDivisor.mem_support_iff.not.mp hP))]

/-- A place `P` belongs to `D.radical.support` iff `D.coeff P ≠ 0`. -/
@[grind =] theorem mem_support_radical_iff {D : Divisor k F} {P : Place k F} :
    P ∈ D.radical.support ↔ D.coeff P ≠ 0 := by
  rw [radical_def, WeilDivisor.support_ofFinset, WeilDivisor.mem_support_iff]

/-- The reduced support divisor `D.radical` is effective (`0 ≤ D.radical`). -/
@[simp] theorem radical_nonneg (D : Divisor k F) : 0 ≤ D.radical := by
  rw [radical_def]; exact WeilDivisor.ofFinset_nonneg D.support

/-- The counted support degree `N₀(D) = deg(rad(D))` is nonnegative. -/
theorem degree_radical_nonneg (D : Divisor k F) : 0 ≤ D.radical.degree :=
  degree_nonneg D.radical_nonneg

/-- Negating a divisor preserves its reduced support divisor. -/
@[simp] theorem radical_neg (D : Divisor k F) : (-D).radical = D.radical := by
  classical ext P; simp [coeff_radical]

/-- Subadditivity of the reduced support divisor: `(D + E).radical ≤ D.radical ⊔ E.radical`. -/
theorem radical_add_le_sup (D E : Divisor k F) : (D + E).radical ≤ D.radical ⊔ E.radical := by
  classical
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  rw [WeilDivisor.coeff_sup, coeff_radical, coeff_radical, coeff_radical, WeilDivisor.coeff_add]
  by_cases hD : D.coeff P = 0 <;> by_cases hE : E.coeff P = 0 <;> simp [hD, hE]
  split_ifs <;> omega

/-- The supremum of two reduced support divisors is bounded by their sum:
`D.radical ⊔ E.radical ≤ D.radical + E.radical`. -/
theorem sup_radical_le_add (D E : Divisor k F) : D.radical ⊔ E.radical ≤ D.radical + E.radical := by
  classical
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  rw [WeilDivisor.coeff_sup, WeilDivisor.coeff_add, coeff_radical, coeff_radical]
  by_cases hD : D.coeff P = 0 <;> by_cases hE : E.coeff P = 0 <;> simp [hD, hE]

private lemma radical_zsmul {n : ℤ} (hn : n ≠ 0) (D : Divisor k F) :
    (n • D).radical = D.radical := by
  classical ext P; simp [coeff_radical, mul_eq_zero, hn]

/-- The **divisorial radical** $\mathrm{rad}_{F/k}(u) = \mathrm{rad}(\mathrm{div}(u))$ of `u`. -/
def functionRadical (hF : IsFunctionField k F) (u : Fˣ) : Divisor k F := (principal hF u).radical

/-- Definitional formula for `TauCeti.Divisor.functionRadical`. -/
theorem functionRadical_def (hF : IsFunctionField k F) (u : Fˣ) :
    functionRadical hF u = (principal hF u).radical := by rw [functionRadical]

/-- Coefficient of `functionRadical hF u` at `P`: `0` when `P.ord u = 0`, and `1` otherwise. -/
@[simp, grind =] theorem coeff_functionRadical (hF : IsFunctionField k F) (u : Fˣ)
    (P : Place k F) :
    (functionRadical hF u).coeff P = if P.ord (u : F) = 0 then 0 else 1 := by
  rw [functionRadical_def, coeff_radical, coeff_principal]

/-- A place `P` belongs to `(functionRadical hF u).support` iff `P.ord (u : F) ≠ 0`. -/
@[grind =] theorem mem_support_functionRadical_iff (hF : IsFunctionField k F) {u : Fˣ}
    {P : Place k F} : P ∈ (functionRadical hF u).support ↔ P.ord (u : F) ≠ 0 := by
  rw [functionRadical_def, mem_support_radical_iff, coeff_principal]

/-- Inverting `u : Fˣ` preserves `functionRadical hF u`. -/
@[simp] theorem functionRadical_inv (hF : IsFunctionField k F) (u : Fˣ) :
    functionRadical hF u⁻¹ = functionRadical hF u := by
  rw [functionRadical_def, principal_inv, radical_neg, ← functionRadical_def]

/-- Multiplicative subadditivity of the divisorial radical: `rad(u * v) ≤ rad(u) ⊔ rad(v)`. -/
theorem functionRadical_mul_le_sup (hF : IsFunctionField k F) (u v : Fˣ) :
    functionRadical hF (u * v) ≤ functionRadical hF u ⊔ functionRadical hF v := by
  rw [functionRadical_def, functionRadical_def, functionRadical_def, principal_mul]
  exact radical_add_le_sup _ _

private lemma functionRadical_div_le_sup (hF : IsFunctionField k F) (u v : Fˣ) :
    functionRadical hF (u / v) ≤ functionRadical hF u ⊔ functionRadical hF v := by
  rw [div_eq_mul_inv, ← functionRadical_inv hF v]; exact functionRadical_mul_le_sup hF u v⁻¹

/-- Nonzero integer powers preserve the divisorial radical: `rad(u ^ n) = rad(u)` for `n ≠ 0`. -/
theorem functionRadical_zpow (hF : IsFunctionField k F) (u : Fˣ) {n : ℤ} (hn : n ≠ 0) :
    functionRadical hF (u ^ n) = functionRadical hF u := by
  rw [functionRadical_def, principal_zpow, radical_zsmul hn, ← functionRadical_def]

private lemma functionRadical_pow (hF : IsFunctionField k F) (u : Fˣ) {n : ℕ} (hn : n ≠ 0) :
    functionRadical hF (u ^ n) = functionRadical hF u := by
  simpa using functionRadical_zpow hF u (Int.natCast_ne_zero.mpr hn)

/-- The **global height** $h_{F/k}(u) = \deg((u)_\infty) = \deg((u)_0) \in \mathbb{N}$ of `u : Fˣ`.
Because `0 ≤ (u)_∞`, `0 ≤ deg((u)_∞)` and `Int.toNat` loses no information. -/
def globalHeight (hF : IsFunctionField k F) (u : Fˣ) : ℕ := (degree (poles hF u)).toNat

/-- Definitional formula for `TauCeti.Divisor.globalHeight`. -/
theorem globalHeight_def (hF : IsFunctionField k F) (u : Fˣ) :
    globalHeight hF u = (degree (poles hF u)).toNat := by rw [globalHeight]

/-- Coerced to `ℤ`, `globalHeight hF u` equals the degree of the pole divisor `(u)_∞`. -/
@[simp, grind =] theorem natCast_globalHeight_eq_degree_poles (hF : IsFunctionField k F) (u : Fˣ) :
    (globalHeight hF u : ℤ) = degree (poles hF u) := by
  rw [globalHeight_def]; exact Int.toNat_of_nonneg (degree_nonneg (poles_nonneg hF u))

/-- Coerced to `ℤ`, `globalHeight hF u` equals the degree of the zero divisor `(u)₀`. -/
theorem natCast_globalHeight_eq_degree_zeros (hF : IsFunctionField k F) (u : Fˣ) :
    (globalHeight hF u : ℤ) = degree (zeros hF u) := by
  rw [natCast_globalHeight_eq_degree_poles, degree_zeros_eq_degree_poles]

/-- A nonzero function `u : Fˣ` has global height `0` if and only if `u` is algebraic over `k`. -/
@[simp, grind =] theorem globalHeight_eq_zero_iff_isAlgebraic (hF : IsFunctionField k F) (u : Fˣ) :
    globalHeight hF u = 0 ↔ IsAlgebraic k (u : F) := by
  rw [← Nat.cast_eq_zero (R := ℤ), natCast_globalHeight_eq_degree_poles,
    degree_eq_zero_iff hF (poles_nonneg hF u)]
  refine ⟨fun hp ↦ ?_, fun halg ↦ by ext P; simp [coeff_poles, P.ord_eq_zero_of_isAlgebraic halg]⟩
  have hz : zeros hF u = 0 := (degree_eq_zero_iff hF (zeros_nonneg hF u)).mp
    (by rw [degree_zeros_eq_degree_poles, hp, degree_zero])
  have hprin : principal hF u = 0 := by rw [← zeros_sub_poles hF u, hz, hp, sub_zero]
  exact mem_algebraicClosure_iff.mp ((principal_eq_zero_iff_mem_algebraicClosure hF u).mp hprin)

/-- Over an exact constant field `k` (`IsIntegrallyClosedIn k F`), `globalHeight hF u = 0` holds
if and only if `u` lies in `Set.range (algebraMap k F)`. -/
theorem globalHeight_eq_zero_iff_mem_range_algebraMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (u : Fˣ) :
    globalHeight hF u = 0 ↔ (u : F) ∈ Set.range (algebraMap k F) := by
  rw [globalHeight_eq_zero_iff_isAlgebraic, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]

/-- For `u : Fˣ` transcendental over `k`, `globalHeight hF u = [F : k(u)]`. -/
theorem globalHeight_eq_finrank_adjoin (hF : IsFunctionField k F) {u : Fˣ}
    (hu : Transcendental k (u : F)) : globalHeight hF u = Module.finrank k⟮(u : F)⟯ F := by
  have hcast : (globalHeight hF u : ℤ) = (Module.finrank k⟮(u : F)⟯ F : ℤ) := by
    rw [natCast_globalHeight_eq_degree_poles, degree_poles hF u hu]
  exact_mod_cast hcast

/-- Every `u : Fˣ` transcendental over `k` satisfies `1 ≤ globalHeight hF u`. -/
theorem one_le_globalHeight_of_transcendental (hF : IsFunctionField k F) {u : Fˣ}
    (hu : Transcendental k (u : F)) : 1 ≤ globalHeight hF u := by
  have hne : globalHeight hF u ≠ 0 := by rwa [ne_eq, globalHeight_eq_zero_iff_isAlgebraic]
  omega

/-- Inverting `u : Fˣ` preserves `globalHeight hF u`. -/
@[simp] theorem globalHeight_inv (hF : IsFunctionField k F) (u : Fˣ) :
    globalHeight hF u⁻¹ = globalHeight hF u := by
  have hcast : (globalHeight hF u⁻¹ : ℤ) = (globalHeight hF u : ℤ) := by
    rw [natCast_globalHeight_eq_degree_zeros hF u⁻¹, ← poles_eq_zeros_inv,
      natCast_globalHeight_eq_degree_poles]
  exact_mod_cast hcast

/-- Natural-power scaling `h(u ^ n) = n * h(u)` of global height. -/
@[simp] theorem globalHeight_pow (hF : IsFunctionField k F) (u : Fˣ) (n : ℕ) :
    globalHeight hF (u ^ n) = n * globalHeight hF u := by
  have hcast : (globalHeight hF (u ^ n) : ℤ) = (n * globalHeight hF u : ℕ) := by
    rw [natCast_globalHeight_eq_degree_poles, poles_pow, map_nsmul, nsmul_eq_mul,
      ← natCast_globalHeight_eq_degree_poles, Nat.cast_mul]
  exact_mod_cast hcast

/-- Integer-power scaling `h(u ^ m) = |m| * h(u)` of global height. -/
@[simp] theorem globalHeight_zpow (hF : IsFunctionField k F) (u : Fˣ) (m : ℤ) :
    globalHeight hF (u ^ m) = m.natAbs * globalHeight hF u := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [zpow_natCast, Int.natAbs_natCast, globalHeight_pow]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [hn, zpow_neg, zpow_natCast, globalHeight_inv, globalHeight_pow, Int.natAbs_neg,
      Int.natAbs_natCast]

/-- Multiplicative triangle inequality for global height: `h(u * v) ≤ h(u) + h(v)`. -/
theorem globalHeight_mul_le (hF : IsFunctionField k F) (u v : Fˣ) :
    globalHeight hF (u * v) ≤ globalHeight hF u + globalHeight hF v := by
  have hdeg := degree_le_of_le (D := poles hF (u * v)) (E := poles hF u + poles hF v) <|
    WeilDivisor.le_iff.mpr fun P ↦ by
    rw [coeff_poles, WeilDivisor.coeff_add, coeff_poles, coeff_poles, Units.val_mul,
      P.ord_mul u.ne_zero v.ne_zero]; omega
  rw [degree_add, ← natCast_globalHeight_eq_degree_poles, ← natCast_globalHeight_eq_degree_poles,
    ← natCast_globalHeight_eq_degree_poles] at hdeg
  exact_mod_cast hdeg

/-- Nonarchimedean pole-divisor bound for a nonzero sum: `(u + v)_∞ ≤ (u)_∞ ⊔ (v)_∞`. -/
theorem poles_add_le_sup (hF : IsFunctionField k F) {u v : Fˣ} (huv : (u : F) + v ≠ 0) :
    poles hF (Units.mk0 ((u : F) + v) huv) ≤ poles hF u ⊔ poles hF v :=
  WeilDivisor.le_iff.mpr fun P ↦ by
    rw [coeff_poles, WeilDivisor.coeff_sup, coeff_poles, coeff_poles, Units.val_mk0]
    have hmin := P.min_ord_le_ord_add huv; omega

/-- Additive triangle inequality for global height: `h(u + v) ≤ h(u) + h(v)` when `u + v ≠ 0`. -/
theorem globalHeight_add_le (hF : IsFunctionField k F) {u v : Fˣ} (huv : (u : F) + v ≠ 0) :
    globalHeight hF (Units.mk0 ((u : F) + v) huv) ≤ globalHeight hF u + globalHeight hF v := by
  have hsup_le : poles hF u ⊔ poles hF v ≤ poles hF u + poles hF v :=
    WeilDivisor.le_iff.mpr fun P ↦ by
      rw [WeilDivisor.coeff_sup, WeilDivisor.coeff_add]
      have hu := WeilDivisor.coeff_nonneg (poles_nonneg hF u) P
      have hv := WeilDivisor.coeff_nonneg (poles_nonneg hF v) P; omega
  have hdeg := degree_le_of_le ((poles_add_le_sup hF huv).trans hsup_le)
  rw [degree_add, ← natCast_globalHeight_eq_degree_poles, ← natCast_globalHeight_eq_degree_poles,
    ← natCast_globalHeight_eq_degree_poles] at hdeg
  exact_mod_cast hdeg

end Divisor

/-- The **logarithmic Weil differential** $\omega_u = u^{-1} d u$ of `u : Fˣ` over an exact constant
field `k` when `F / k` admits a separating element, obtained by transporting `(u : F)⁻¹ • D k F u`
along the parameter-independent Kähler–Weil comparison. -/
def logWeilDifferential (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) (u : Fˣ) :
    Module.Dual k ↥(repartitionSpace k F) :=
  let _ := weilDifferentialSpaceModule hF; let _ := hsep.choose_spec.2
  (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hsep.choose_spec.1
    ((u : F)⁻¹ • D k F (u : F)) : Module.Dual k ↥(repartitionSpace k F))

/-- Definitional formula for `TauCeti.logWeilDifferential`. -/
theorem logWeilDifferential_def (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) (u : Fˣ) :
    logWeilDifferential hF hex hsep u =
      let _ := weilDifferentialSpaceModule hF; let _ := hsep.choose_spec.2
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hsep.choose_spec.1
        ((u : F)⁻¹ • D k F (u : F)) : Module.Dual k ↥(repartitionSpace k F)) := by
  rw [logWeilDifferential]

/-- Every logarithmic Weil differential belongs to `weilDifferentialSpace k F`. -/
theorem logWeilDifferential_mem (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) (u : Fˣ) :
    logWeilDifferential hF hex hsep u ∈ weilDifferentialSpace k F := by
  let _ := weilDifferentialSpaceModule hF; let _ := hsep.choose_spec.2
  exact (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hsep.choose_spec.1
    ((u : F)⁻¹ • D k F (u : F))).property

/-- The logarithmic Weil differential `ω_u` is nonzero whenever `d u ≠ 0` in `Ω[F⁄k]`. -/
theorem logWeilDifferential_ne_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u : Fˣ}
    (hDu : D k F (u : F) ≠ 0) : logWeilDifferential hF hex hsep u ≠ 0 := by
  let _ := weilDifferentialSpaceModule hF; let _ := hsep.choose_spec.2
  rw [logWeilDifferential, ne_eq, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
  exact smul_ne_zero (inv_ne_zero u.ne_zero) hDu

/-- In terms of any separating parameter `x`, `ω_u = (u⁻¹ · du/dx) · dx`. -/
theorem logWeilDifferential_eq_of_separating (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (u : Fˣ) :
    logWeilDifferential hF hex hsep u =
      repartitionDualMul hF ((u : F)⁻¹ * derivativeOfSeparating hx (u : F))
        (weilDifferentialOfSeparating hF hx) := by
  let _ := weilDifferentialSpaceModule hF; let _ := hsep.choose_spec.2
  unfold logWeilDifferential
  dsimp only
  rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_eq hF hex hsep.choose_spec.1 hx,
    LinearEquiv.map_smul, kaehlerDifferentialEquivWeilDifferentialOfSeparating_D,
    coe_weilDifferentialSpaceModule_smul, coe_weilDifferentialSpaceModule_smul,
    repartitionDualMul_repartitionDualMul]

private lemma exists_uniformizer_ord_logWeilDifferential (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u : Fˣ}
    (hDu : D k F (u : F) ≠ 0) {P : Place k F} [Algebra.IsSeparable k P.ResidueField] :
    ∃ π : F, P.ord π = 1 ∧ ∃ (hπtr : Transcendental k π) (hπsep : Algebra.IsSeparable k⟮π⟯ F),
      let _ := hπsep; derivativeOfSeparating hπtr (u : F) ≠ 0 ∧
        weilDifferentialOrder hF hex (logWeilDifferential_mem hF hex hsep u)
            (logWeilDifferential_ne_zero hF hex hsep hDu) P =
          P.ord (derivativeOfSeparating hπtr (u : F)) - P.ord (u : F) := by
  obtain ⟨π, hπu⟩ := P.exists_isUniformizer
  have hπ : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπu
  have hπtr : Transcendental k π := P.transcendental_of_ord_ne_zero (by omega)
  have hπsep : Algebra.IsSeparable k⟮π⟯ F := by
    let _ := hsep.choose_spec.2; exact P.isSeparable_adjoin_of_ord_eq_one hπ hF hsep.choose_spec.1
  let _ := hπsep
  have hdu0 : derivativeOfSeparating hπtr (u : F) ≠ 0 := fun h0 ↦
    hDu (by rw [← derivativeOfSeparating_smul_D hπtr (u : F), h0, zero_smul])
  refine ⟨π, hπ, hπtr, hπsep, hdu0, ?_⟩
  rw [weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hF hex _ _
      (weilDifferentialOfSeparating hF hπtr).property
        (coe_weilDifferentialOfSeparating_ne_zero hF hπtr)
      (logWeilDifferential_eq_of_separating hF hex hsep hπtr u) P,
    weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex hπtr hπ,
    add_zero, P.ord_mul (inv_ne_zero u.ne_zero) hdu0, P.ord_inv, neg_add_eq_sub]

/-- Local order bound (a): at a place `P` with separable residue field where `ord_P(u) = 0`,
`0 ≤ v_P(ω_u)`. -/
theorem ord_logWeilDifferential_nonneg_of_ord_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u : Fˣ}
    (hDu : D k F (u : F) ≠ 0) {P : Place k F} [Algebra.IsSeparable k P.ResidueField]
    (hu0 : P.ord (u : F) = 0) :
    0 ≤ weilDifferentialOrder hF hex (logWeilDifferential_mem hF hex hsep u)
      (logWeilDifferential_ne_zero hF hex hsep hDu) P := by
  obtain ⟨π, hπ, hπtr, hπsep, -, hord⟩ :=
    exists_uniformizer_ord_logWeilDifferential hF hex hsep hDu (P := P)
  let _ := hπsep; rw [hord, hu0, sub_zero]
  exact P.mem_integers_iff_ord_nonneg.mp
    (P.derivativeOfSeparating_mem_integers hπ hπtr (P.mem_integers_iff_ord_nonneg.mpr hu0.ge))

/-- Local order bound (b): at any place `P` with separable residue field, every `u : Fˣ` with
`d u ≠ 0` satisfies `-1 ≤ v_P(ω_u)` (at most simple logarithmic poles). -/
theorem neg_one_le_ord_logWeilDifferential (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u : Fˣ}
    (hDu : D k F (u : F) ≠ 0) (P : Place k F) [Algebra.IsSeparable k P.ResidueField] :
    -1 ≤ weilDifferentialOrder hF hex (logWeilDifferential_mem hF hex hsep u)
      (logWeilDifferential_ne_zero hF hex hsep hDu) P := by
  obtain ⟨π, hπ, hπtr, hπsep, hdu0, hord⟩ :=
    exists_uniformizer_ord_logWeilDifferential hF hex hsep hDu (P := P)
  let _ := hπsep
  have hge := (P.mem_filtration_iff_le_ord hdu0).mp
    (P.derivativeOfSeparating_mem_filtration hπ hπtr (P.mem_filtration_ord (u : F)))
  rw [hord]; omega

/-- Local order bound (c): at a place `P` with separable residue field where `0 < ord_P(u - 1)`,
`ord_P(u - 1) - 1 ≤ v_P(ω_u)` and `0 ≤ v_P(ω_u)`. -/
theorem sub_one_le_ord_logWeilDifferential_of_ord_sub_one_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u : Fˣ}
    (hDu : D k F (u : F) ≠ 0) {P : Place k F} [Algebra.IsSeparable k P.ResidueField]
    (hu1 : 0 < P.ord ((u : F) - 1)) :
    P.ord ((u : F) - 1) - 1 ≤ weilDifferentialOrder hF hex
        (logWeilDifferential_mem hF hex hsep u) (logWeilDifferential_ne_zero hF hex hsep hDu) P ∧
      0 ≤ weilDifferentialOrder hF hex (logWeilDifferential_mem hF hex hsep u)
        (logWeilDifferential_ne_zero hF hex hsep hDu) P := by
  obtain ⟨π, hπ, hπtr, hπsep, hdu0, hord⟩ :=
    exists_uniformizer_ord_logWeilDifferential hF hex hsep hDu (P := P)
  let _ := hπsep
  have hu1_ne : (u : F) - 1 ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hu1; omega
  have hu0 : P.ord (u : F) = 0 := by
    rw [show (u : F) = 1 + ((u : F) - 1) by ring,
      P.ord_add_eq_min_of_ord_ne one_ne_zero hu1_ne (by rw [P.ord_one]; omega),
      P.ord_one, min_eq_left hu1.le]
  have hmem := P.derivativeOfSeparating_mem_filtration hπ hπtr (P.mem_filtration_ord ((u : F) - 1))
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero] at hmem
  have hge := (P.mem_filtration_iff_le_ord hdu0).mp hmem
  rw [hord, hu0, sub_zero]; exact ⟨hge, by omega⟩

/-- Over a perfect base field `k`, all three local valuation-order bounds for `ω_u` hold
automatically at every place `P`. -/
theorem ord_logWeilDifferential_bounds_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u : Fˣ}
    (hDu : D k F (u : F) ≠ 0) (P : Place k F) :
    let hsep := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    (P.ord (u : F) = 0 → 0 ≤ weilDifferentialOrder hF hex
      (logWeilDifferential_mem hF hex hsep u) (logWeilDifferential_ne_zero hF hex hsep hDu) P) ∧
    -1 ≤ weilDifferentialOrder hF hex
      (logWeilDifferential_mem hF hex hsep u) (logWeilDifferential_ne_zero hF hex hsep hDu) P ∧
    (0 < P.ord ((u : F) - 1) →
      P.ord ((u : F) - 1) - 1 ≤ weilDifferentialOrder hF hex
          (logWeilDifferential_mem hF hex hsep u) (logWeilDifferential_ne_zero hF hex hsep hDu) P ∧
        0 ≤ weilDifferentialOrder hF hex (logWeilDifferential_mem hF hex hsep u)
          (logWeilDifferential_ne_zero hF hex hsep hDu) P) := by
  have := P.isSeparable_residueField_of_perfectField hF
  intro hsep
  exact ⟨ord_logWeilDifferential_nonneg_of_ord_eq_zero hF hex hsep hDu,
    neg_one_le_ord_logWeilDifferential hF hex hsep hDu P,
    sub_one_le_ord_logWeilDifferential_of_ord_sub_one_pos hF hex hsep hDu⟩

/-- Over an exact constant field `k` of characteristic zero, `d x ≠ 0` in `Ω[F⁄k]` iff
`x ∉ Set.range (algebraMap k F)`. -/
theorem D_ne_zero_iff_notMem_range_algebraMap [CharZero k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (x : F) : D k F x ≠ 0 ↔ x ∉ Set.range (algebraMap k F) := by
  obtain ⟨t, ht, htsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := htsep
  rw [← derivativeOfSeparating_smul_D ht x, ne_eq, smul_eq_zero,
    or_iff_left (D_ne_zero_of_separating ht), derivativeOfSeparating_eq_zero_iff hF hex ht]
  simp only [Set.mem_range]

/-- Over a perfect field `k` of prime characteristic `p`, `d x ≠ 0` in `Ω[F⁄k]` iff `x` is not a
`p`-th power in `F`. -/
theorem D_ne_zero_iff_not_exists_pow_eq [PerfectField k] (_hF : IsFunctionField k F)
    (p : ℕ) [Fact p.Prime] [CharP k p] (x : F) : D k F x ≠ 0 ↔ ¬ ∃ y : F, y ^ p = x := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : ExpChar F p := .prime Fact.out
  have : ExpChar k p := .prime Fact.out
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have hR : ∀ r : k, algebraMap k F r ∈ (frobenius F p).fieldRange := fun r ↦ by
    refine ⟨algebraMap k F ((frobeniusEquiv k p).symm r), ?_⟩
    rw [frobenius_def, ← map_pow]
    congr 1
    exact (frobeniusEquiv k p).apply_symm_apply r
  rw [ne_eq, TauCeti.D_eq_zero_iff_mem_fieldRange_frobenius hR x]
  simp only [RingHom.mem_fieldRange, frobenius_def]

namespace Divisor

private lemma poles_eq_of_add_eq_one (hF : IsFunctionField k F) {u v : Fˣ}
    (huv : (u : F) + v = 1) : poles hF u = poles hF v := by
  have hv_eq : (v : F) = 1 + -(u : F) := by linear_combination huv
  have hu_eq : (u : F) = 1 + -(v : F) := by linear_combination huv
  ext P; rw [coeff_poles, coeff_poles]
  rcases lt_or_ge (P.ord (u : F)) 0 with hu_neg | hu_nonneg
  · rw [hv_eq, P.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr u.ne_zero)
      (by rw [P.ord_one, P.ord_neg]; omega), P.ord_one, P.ord_neg, min_eq_right hu_neg.le]
  · have hv_nonneg : 0 ≤ P.ord (v : F) := by
      by_contra! hv_neg
      have hord_u : P.ord (u : F) = P.ord (v : F) := by
        rw [hu_eq, P.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr v.ne_zero)
          (by rw [P.ord_one, P.ord_neg]; omega), P.ord_one, P.ord_neg, min_eq_right hv_neg.le]
      omega
    omega

/-- Any `u, v : Fˣ` satisfying `(u : F) + v = 1` have `globalHeight hF u = globalHeight hF v`. -/
theorem globalHeight_eq_of_add_eq_one (hF : IsFunctionField k F) {u v : Fˣ}
    (huv : (u : F) + v = 1) : globalHeight hF u = globalHeight hF v := by
  rw [globalHeight_def, globalHeight_def, poles_eq_of_add_eq_one hF huv]

/-- **Mason–Stothers–Silverman Inequality for Algebraic Function Fields (supremum-radical form).**
Let `F / k` be an algebraic function field of genus `g = genus k F` with exact constant field `k`,
separable residue fields at all places, and a separating element. For `u, v : Fˣ` satisfying
`(u : F) + v = 1` and `d u ≠ 0`, `h(u) = h(v)` and `h(u) ≤ 2g - 2 + deg(rad(u) ⊔ rad(v))`. -/
theorem mason_stothers_unit_sum (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [∀ P : Place k F, Algebra.IsSeparable k P.ResidueField]
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u v : Fˣ}
    (huv : (u : F) + v = 1) (hDu : D k F (u : F) ≠ 0) :
    globalHeight hF u = globalHeight hF v ∧ (globalHeight hF u : ℤ) ≤
      2 * (genus k F : ℤ) - 2 + degree (functionRadical hF u ⊔ functionRadical hF v) := by
  classical
  refine ⟨globalHeight_eq_of_add_eq_one hF huv, ?_⟩
  set hmem := logWeilDifferential_mem hF hex hsep u
  set hne := logWeilDifferential_ne_zero hF hex hsep hDu
  have hle : zeros hF v ≤ weilDifferentialDivisor hF hex hmem hne +
      (functionRadical hF u ⊔ functionRadical hF v) := WeilDivisor.le_iff.mpr fun P ↦ by
    rw [coeff_zeros, WeilDivisor.coeff_add, coeff_weilDifferentialDivisor, WeilDivisor.coeff_sup,
      coeff_functionRadical, coeff_functionRadical]
    by_cases hu0 : P.ord (u : F) = 0
    · have hv_nonneg : 0 ≤ P.ord (v : F) := P.mem_integers_iff_ord_nonneg.mp <| by
        rw [show (v : F) = 1 - (u : F) by linear_combination huv]
        exact P.integers.sub_mem P.integers.one_mem (P.mem_integers_iff_ord_nonneg.mpr hu0.ge)
      rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
      · have hω := ord_logWeilDifferential_nonneg_of_ord_eq_zero hF hex hsep hDu hu0
        rw [hu0, ← hv0]; simp only [↓reduceIte, sup_idem, add_zero]; exact hω
      · have hu1_ord : P.ord ((u : F) - 1) = P.ord (v : F) := by
          rw [show (u : F) - 1 = -(v : F) by linear_combination huv, P.ord_neg]
        have hω := (sub_one_le_ord_logWeilDifferential_of_ord_sub_one_pos hF hex hsep hDu
          (hu1_ord ▸ hv_pos)).1
        rw [hu1_ord] at hω; rw [hu0, ite_eq_right hv_pos.ne']; simp only [↓reduceIte]; omega
    · have hω := neg_one_le_ord_logWeilDifferential hF hex hsep hDu P
      have hv_nonpos : P.ord (v : F) ≤ 0 := by
        rw [show (v : F) = 1 + -(u : F) by linear_combination huv,
          P.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr u.ne_zero)
            (by rw [P.ord_one, P.ord_neg]; omega), P.ord_one, P.ord_neg]; omega
      rw [ite_eq_right hu0]; by_cases hv0 : P.ord (v : F) = 0 <;> simp [hv0] <;> omega
  have hdeg := degree_le_of_le hle
  rw [degree_add, degree_weilDifferentialDivisor hF hex hmem hne,
    ← natCast_globalHeight_eq_degree_zeros hF v, ← globalHeight_eq_of_add_eq_one hF huv] at hdeg
  exact hdeg

/-- **Mason–Stothers–Silverman Inequality (additive-radical form)**: under the hypotheses of
`TauCeti.Divisor.mason_stothers_unit_sum`, `h(u) ≤ 2g - 2 + deg(rad(u)) + deg(rad(v))`. -/
theorem mason_stothers_unit_sum_add (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [∀ P : Place k F, Algebra.IsSeparable k P.ResidueField]
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {u v : Fˣ}
    (huv : (u : F) + v = 1) (hDu : D k F (u : F) ≠ 0) : (globalHeight hF u : ℤ) ≤
      2 * (genus k F : ℤ) - 2 + degree (functionRadical hF u) + degree (functionRadical hF v) := by
  have h1 := (mason_stothers_unit_sum hF hex hsep huv hDu).2
  have h2 := degree_le_of_le (sup_radical_le_add (principal hF u) (principal hF v))
  rw [degree_add, ← functionRadical_def, ← functionRadical_def] at h2; omega

/-- Over a perfect base field `k`, the global Mason–Stothers–Silverman inequality holds
automatically without explicit residue-field separability or separating-element hypotheses. -/
theorem mason_stothers_unit_sum_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {u v : Fˣ}
    (huv : (u : F) + v = 1) (hDu : D k F (u : F) ≠ 0) :
    globalHeight hF u = globalHeight hF v ∧
      (globalHeight hF u : ℤ) ≤
        2 * (genus k F : ℤ) - 2 + degree (functionRadical hF u ⊔ functionRadical hF v) ∧
      (globalHeight hF u : ℤ) ≤ 2 * (genus k F : ℤ) - 2 + degree (functionRadical hF u) +
        degree (functionRadical hF v) := by
  have : ∀ P : Place k F, Algebra.IsSeparable k P.ResidueField :=
    fun P ↦ P.isSeparable_residueField_of_perfectField hF
  have hsep := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  obtain ⟨heq, hsup⟩ := mason_stothers_unit_sum hF hex hsep huv hDu
  exact ⟨heq, hsup, mason_stothers_unit_sum_add hF hex hsep huv hDu⟩

/-- **Homogeneous Mason–Stothers–Silverman Inequality**: for `a, b, c : Fˣ` satisfying
`(a : F) + b = c` with `d(a / c) ≠ 0`, both `h(a / c) ≤ 2g - 2 + deg(rad(a / c) ⊔ rad(b / c))`
and `h(a / c) ≤ 2g - 2 + deg(rad(a) ⊔ rad(b) ⊔ rad(c))` hold. -/
theorem mason_stothers_homogeneous (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [∀ P : Place k F, Algebra.IsSeparable k P.ResidueField]
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) {a b c : Fˣ}
    (habc : (a : F) + b = c) (hDac : D k F ((a / c : Fˣ) : F) ≠ 0) :
    globalHeight hF (a / c) = globalHeight hF (b / c) ∧
      (globalHeight hF (a / c) : ℤ) ≤ 2 * (genus k F : ℤ) - 2 +
        degree (functionRadical hF (a / c) ⊔ functionRadical hF (b / c)) ∧
      (globalHeight hF (a / c) : ℤ) ≤ 2 * (genus k F : ℤ) - 2 +
        degree (functionRadical hF a ⊔ functionRadical hF b ⊔ functionRadical hF c) := by
  have hunit : ((a / c : Fˣ) : F) + ((b / c : Fˣ) : F) = 1 := by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, habc, div_self c.ne_zero]
  obtain ⟨heq, h1⟩ := mason_stothers_unit_sum hF hex hsep hunit hDac
  have hdeg := degree_le_of_le <| sup_le
    ((functionRadical_div_le_sup hF a c).trans
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
    ((functionRadical_div_le_sup hF b c).trans
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
  exact ⟨heq, h1, by omega⟩

/-- **`S`-unit height bound**: if `S : Finset (Place k F)` contains all zeros and poles of
`u, v : Fˣ` (`∀ P ∉ S, ord_P(u) = 0 ∧ ord_P(v) = 0`), `(u : F) + v = 1`, and `d u ≠ 0`, then
`h(u) = h(v)` and `h(u) ≤ 2g - 2 + ∑ P ∈ S, deg P`. -/
theorem mason_stothers_s_unit (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [∀ P : Place k F, Algebra.IsSeparable k P.ResidueField]
    (hsep : ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F)
    (S : Finset (Place k F)) {u v : Fˣ} (hS : ∀ P ∉ S, P.ord (u : F) = 0 ∧ P.ord (v : F) = 0)
    (huv : (u : F) + v = 1) (hDu : D k F (u : F) ≠ 0) :
    globalHeight hF u = globalHeight hF v ∧
      (globalHeight hF u : ℤ) ≤ 2 * (genus k F : ℤ) - 2 + ∑ P ∈ S, (P.degree : ℤ) := by
  classical
  obtain ⟨heq, hbound⟩ := mason_stothers_unit_sum hF hex hsep huv hDu
  have hdegS := degree_le_of_le (D := functionRadical hF u ⊔ functionRadical hF v)
    (E := WeilDivisor.ofFinset S) <| WeilDivisor.le_iff.mpr fun P ↦ by
    rw [WeilDivisor.coeff_sup, coeff_functionRadical, coeff_functionRadical,
      WeilDivisor.coeff_ofFinset]
    by_cases hPS : P ∈ S
    · rw [ite_eq_left hPS]; split_ifs <;> omega
    · obtain ⟨huP, hvP⟩ := hS P hPS; simp [hPS, huP, hvP]
  rw [degree_eq_weightedDegree (WeilDivisor.ofFinset S),
    WeilDivisor.weightedDegree_ofFinset] at hdegS
  exact ⟨heq, by omega⟩

/-- **Function-field Fermat exponent bound**: let `1 ≤ n` with `(n : k) ≠ 0`, and suppose
`x, y : Fˣ` satisfy `(x : F) ^ n + (y : F) ^ n = 1` with `d x ≠ 0`. Then `1 ≤ h(x)`,
`h(x) = h(y)`, `(n - 3) * h(x) ≤ 2g - 2`, and `n ≤ max 2 (2g + 1)`. -/
theorem fermat_exponent_bound (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [∀ P : Place k F, Algebra.IsSeparable k P.ResidueField]
    (hsep : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F)
    {n : ℕ} (hn : 1 ≤ n) (hnk : (n : k) ≠ 0) {x y : Fˣ}
    (hxy : (x : F) ^ n + (y : F) ^ n = 1) (hDx : D k F (x : F) ≠ 0) :
    1 ≤ globalHeight hF x ∧ globalHeight hF x = globalHeight hF y ∧
      ((n : ℤ) - 3) * (globalHeight hF x : ℤ) ≤ 2 * (genus k F : ℤ) - 2 ∧
      n ≤ max 2 (2 * genus k F + 1) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hnkF : (n : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]; exact (map_ne_zero (algebraMap k F)).mpr hnk
  have hDu : D k F ((x ^ n : Fˣ) : F) ≠ 0 := by
    rw [Units.val_pow_eq_pow_val, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, smul_smul]
    exact smul_ne_zero (mul_ne_zero hnkF (pow_ne_zero (n - 1) x.ne_zero)) hDx
  have hunit : ((x ^ n : Fˣ) : F) + ((y ^ n : Fˣ) : F) = 1 := by
    simpa only [Units.val_pow_eq_pow_val] using hxy
  have hx_tr : Transcendental k (x : F) := fun halg ↦ by
    obtain ⟨c, hc⟩ := (hF.isAlgebraic_iff_mem_range_algebraMap hF hex).mp halg
    exact hDx (hc ▸ (D k F).map_algebraMap c)
  have hx_pos : 1 ≤ globalHeight hF x := one_le_globalHeight_of_transcendental hF hx_tr
  obtain ⟨heq_pow, hms⟩ := mason_stothers_unit_sum hF hex hsep hunit hDu
  rw [globalHeight_pow, globalHeight_pow] at heq_pow
  have heq : globalHeight hF x = globalHeight hF y := Nat.eq_of_mul_eq_mul_left hn heq_pow
  have hrad_le : functionRadical hF (x ^ n) ⊔ functionRadical hF (y ^ n) ≤
      zeros hF x + zeros hF y + poles hF x := by
    rw [functionRadical_pow hF x hn0, functionRadical_pow hF y hn0]
    refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    rw [WeilDivisor.coeff_sup, coeff_functionRadical, coeff_functionRadical,
      WeilDivisor.coeff_add, WeilDivisor.coeff_add, coeff_zeros, coeff_zeros, coeff_poles]
    rcases lt_trichotomy (P.ord (x : F)) 0 with hx_neg | hx0 | hx_pos_ord
    · have h1 : ((if P.ord (x : F) = 0 then (0 : ℤ) else 1) ⊔
          (if P.ord (y : F) = 0 then 0 else 1)) = 1 := by
        rw [ite_eq_right hx_neg.ne]; by_cases hy0 : P.ord (y : F) = 0 <;> simp [hy0]
      rw [h1]; omega
    · rcases lt_trichotomy (P.ord (y : F)) 0 with hy_neg | hy0 | hy_pos_ord
      · exfalso
        have hyn_int : (y : F) ^ n ∈ P.integers :=
          (show (y : F) ^ n = 1 - (x : F) ^ n by linear_combination hxy) ▸
            P.integers.sub_mem P.integers.one_mem
              (P.integers.pow_mem (P.mem_integers_iff_ord_nonneg.mpr hx0.ge) n)
        have hyn_nonneg : 0 ≤ P.ord ((y : F) ^ n) := P.mem_integers_iff_ord_nonneg.mp hyn_int
        rw [P.ord_pow] at hyn_nonneg
        have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
        nlinarith
      · simp [hx0, hy0]
      · rw [hx0, ite_eq_right hy_pos_ord.ne']; simp only [↓reduceIte]; omega
    · have h1 : ((if P.ord (x : F) = 0 then (0 : ℤ) else 1) ⊔
          (if P.ord (y : F) = 0 then 0 else 1)) = 1 := by
        rw [ite_eq_right hx_pos_ord.ne']; by_cases hy0 : P.ord (y : F) = 0 <;> simp [hy0]
      rw [h1]; omega
  have hdeg_rad := degree_le_of_le hrad_le
  rw [degree_add, degree_add, ← natCast_globalHeight_eq_degree_zeros hF x,
    ← natCast_globalHeight_eq_degree_zeros hF y, ← natCast_globalHeight_eq_degree_poles hF x,
    ← heq] at hdeg_rad
  rw [globalHeight_pow, Nat.cast_mul] at hms
  have hfermat : ((n : ℤ) - 3) * (globalHeight hF x : ℤ) ≤ 2 * (genus k F : ℤ) - 2 := by linarith
  refine ⟨hx_pos, heq, hfermat, ?_⟩
  rcases le_or_gt n 2 with hn2 | hn3
  · exact le_trans hn2 (le_max_left _ _)
  · have h1 : (n : ℤ) - 3 ≤ ((n : ℤ) - 3) * (globalHeight hF x : ℤ) :=
      le_mul_of_one_le_right (by omega) (by exact_mod_cast hx_pos)
    exact le_trans (by omega : n ≤ 2 * genus k F + 1) (le_max_right _ _)

private lemma not_exists_fermat_of_gt [CharZero k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {n : ℕ} (hn : max 2 (2 * genus k F + 1) < n) :
    ¬ ∃ x y : Fˣ,
        ((x : F) ∉ Set.range (algebraMap k F) ∨ (y : F) ∉ Set.range (algebraMap k F)) ∧
        (x : F) ^ n + (y : F) ^ n = 1 := by
  rintro ⟨x, y, hnonconst, hxy⟩
  have : ∀ P : Place k F, Algebra.IsSeparable k P.ResidueField :=
    fun P ↦ P.isSeparable_residueField_of_perfectField hF
  have hsep := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have hx_nonconst : (x : F) ∉ Set.range (algebraMap k F) := hnonconst.elim id fun hy ⟨c, hc⟩ ↦
    hy <| (hF.isAlgebraic_iff_mem_range_algebraMap hF hex).mp
      ⟨Polynomial.X ^ n - Polynomial.C (1 - c ^ n),
        (Polynomial.monic_X_pow_sub_C (1 - c ^ n) (by omega)).ne_zero, by
          simp [show (y : F) ^ n = algebraMap k F (1 - c ^ n) by
            rw [map_sub, map_one, map_pow, hc]; linear_combination hxy]⟩
  have hDx := (D_ne_zero_iff_notMem_range_algebraMap hF hex (x : F)).mpr hx_nonconst
  have hbound := (fermat_exponent_bound hF hex hsep (by omega)
    (Nat.cast_ne_zero.mpr (by omega)) hxy hDx).2.2.2
  omega

/-- In characteristic zero, `x ^ n + y ^ n = 1` in `RatFunc k` admits no nonconstant solutions
for `3 ≤ n`. -/
theorem not_exists_fermat_ratFunc [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ x y : (RatFunc k)ˣ,
        ((x : RatFunc k) ∉ Set.range (algebraMap k (RatFunc k)) ∨
          (y : RatFunc k) ∉ Set.range (algebraMap k (RatFunc k))) ∧
        (x : RatFunc k) ^ n + (y : RatFunc k) ^ n = 1 :=
  not_exists_fermat_of_gt (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc
    (by rw [genus_ratFunc]; omega)

/-- In characteristic zero, `x ^ n + y ^ n = 1` in any genus-one function field `F / k` with exact
constant field `k` admits no nonconstant solutions for `4 ≤ n`. -/
theorem not_exists_fermat_genus_one [CharZero k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ x y : Fˣ,
        ((x : F) ∉ Set.range (algebraMap k F) ∨ (y : F) ∉ Set.range (algebraMap k F)) ∧
        (x : F) ^ n + (y : F) ^ n = 1 :=
  not_exists_fermat_of_gt hF hex (by rw [hg]; omega)

end Divisor

end FunctionField

end TauCeti

namespace Polynomial

section ArbitraryField

variable {k : Type*} [Field k] [DecidableEq k]

/-- **Classical Polynomial Mason–Stothers Theorem over an arbitrary field `k`.**
Let `a, b, c : k[X]` be nonzero polynomials (`a ≠ 0`, `b ≠ 0`, `c ≠ 0`) satisfying `IsCoprime a b`,
`a + b = c`, and `derivative a ≠ 0 ∨ derivative b ≠ 0`. Then
`max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree`. -/
theorem mason_stothers {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (habc : a + b = c)
    (hder : derivative a ≠ 0 ∨ derivative b ≠ 0) :
    max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree := by
  rcases Polynomial.abc ha hb (neg_ne_zero.mpr hc) hab (by linear_combination habc) with
    ⟨ha', hb', hc'⟩ | ⟨hda, hdb, -⟩
  · rw [mul_neg, UniqueFactorizationDomain.radical_neg] at ha' hb' hc'
    rw [natDegree_neg] at hc'
    omega
  · exact (hder.elim (fun h ↦ h hda) (fun h ↦ h hdb)).elim

/-- **Sharpness witness for the `+ 1` polynomial Mason–Stothers bound** over any field `k`:
`a = X + 1`, `b = -X`, `c = 1` are nonzero, coprime, satisfy `a + b = c` and `derivative a ≠ 0`,
and attain equality `max (max 1 1) 0 + 1 = 2 = (radical ((X + 1) * (-X) * 1)).natDegree`. -/
theorem mason_stothers_sharp_X_add_one :
    (X + 1 : k[X]) ≠ 0 ∧ (-X : k[X]) ≠ 0 ∧ (1 : k[X]) ≠ 0 ∧
      IsCoprime (X + 1 : k[X]) (-X : k[X]) ∧ (X + 1 : k[X]) + (-X) = 1 ∧
      derivative (X + 1 : k[X]) ≠ 0 ∧
      max (max (X + 1 : k[X]).natDegree (-X : k[X]).natDegree) (1 : k[X]).natDegree + 1 = 2 ∧
      (radical ((X + 1 : k[X]) * (-X) * 1)).natDegree = 2 := by
  have hx1 : (X + 1 : k[X]) = X + C 1 := by simp
  have hcop : IsCoprime (X + 1 : k[X]) (-X) := ⟨1, 1, by ring⟩
  have hrad_X : radical (X : k[X]) = X := by
    rw [radical_of_prime prime_X, monic_X.normalize_eq_self]
  have hrad_X1 : radical (X + C 1 : k[X]) = X + C 1 := by
    rw [show (X + C 1 : k[X]) = X - C (-1) by simp [sub_neg_eq_add],
      radical_of_prime (prime_X_sub_C (-1)), (monic_X_sub_C (-1)).normalize_eq_self]
  have hrad : radical ((X + 1 : k[X]) * (-X) * 1) = (X + C 1) * X := by
    rw [mul_one, radical_mul hcop.isRelPrime, UniqueFactorizationDomain.radical_neg, hrad_X, hx1,
      hrad_X1]
  refine ⟨hx1 ▸ (monic_X_add_C 1).ne_zero, neg_ne_zero.mpr X_ne_zero, one_ne_zero, hcop,
    by ring, by simp, ?_, ?_⟩
  · rw [hx1, natDegree_X_add_C, natDegree_neg, natDegree_X, natDegree_one]; rfl
  · rw [hrad, natDegree_mul (monic_X_add_C 1).ne_zero X_ne_zero, natDegree_X_add_C, natDegree_X]

end ArbitraryField

section PositiveCharacteristic

/-- **Positive-characteristic derivative-necessity witness** over `ZMod p` for any prime `p`:
`a = X ^ p`, `b = 1 - X ^ p`, `c = 1` are nonzero, coprime, satisfy `a + b = c`, have
`derivative a = 0 ∧ derivative b = 0`, and violate the polynomial Mason–Stothers inequality since
`(radical (a * b * c)).natDegree = 2 < p + 1`. -/
theorem mason_stothers_counterexample_char_p (p : ℕ) [Fact p.Prime] :
    let a : (ZMod p)[X] := X ^ p
    let b : (ZMod p)[X] := 1 - X ^ p
    let c : (ZMod p)[X] := 1
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧ a + b = c ∧
      derivative a = 0 ∧ derivative b = 0 ∧
      max (max a.natDegree b.natDegree) c.natDegree + 1 = p + 1 ∧
      (radical (a * b * c)).natDegree = 2 ∧
      (radical (a * b * c)).natDegree <
        max (max a.natDegree b.natDegree) c.natDegree + 1 := by
  intro a b c
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hb_eq : b = (1 - X) ^ p := by dsimp [b]; rw [sub_pow_char, one_pow]
  have h1X : (1 - X : (ZMod p)[X]) = -(X - C 1) := by simp only [map_one]; ring
  have hcop : IsCoprime a b := ⟨1, 1, by dsimp [a, b]; ring⟩
  have hda : derivative a = 0 := by
    change derivative (X ^ p : (ZMod p)[X]) = 0
    rw [derivative_X_pow, CharP.cast_eq_zero, C_0, zero_mul]
  have hdb : derivative b = 0 := by
    change derivative (1 - X ^ p : (ZMod p)[X]) = 0
    rw [derivative_sub, derivative_one, hda, sub_zero]
  have hrad_X : radical (X : (ZMod p)[X]) = X := by
    rw [radical_of_prime prime_X, monic_X.normalize_eq_self]
  have hrad_X1 : radical (X - C 1 : (ZMod p)[X]) = X - C 1 := by
    rw [radical_of_prime (prime_X_sub_C 1), (monic_X_sub_C 1).normalize_eq_self]
  have hrad : radical (a * b * c) = X * (X - C 1) := by
    rw [show c = 1 from rfl, mul_one, radical_mul hcop.isRelPrime,
      show a = X ^ p from rfl, radical_pow _ hp0, hrad_X, hb_eq,
      radical_pow _ hp0, h1X, UniqueFactorizationDomain.radical_neg, hrad_X1]
  have hdeg_rad : (radical (a * b * c)).natDegree = 2 := by
    rw [hrad, natDegree_mul X_ne_zero (monic_X_sub_C 1).ne_zero, natDegree_X, natDegree_X_sub_C]
  have hdeg_a : a.natDegree = p := by dsimp [a]; simp
  have hdeg_b : b.natDegree = p := by
    rw [hb_eq, h1X, natDegree_pow, natDegree_neg, natDegree_X_sub_C, mul_one]
  have hmax : max (max a.natDegree b.natDegree) c.natDegree + 1 = p + 1 := by
    rw [hdeg_a, hdeg_b, show c.natDegree = 0 from natDegree_one]; omega
  have hp2 : 2 ≤ p := hp.two_le
  exact ⟨pow_ne_zero p X_ne_zero,
    hb_eq ▸ h1X ▸ pow_ne_zero p (neg_ne_zero.mpr (monic_X_sub_C 1).ne_zero),
    one_ne_zero, hcop, by dsimp [a, b, c]; ring, hda, hdb, hmax, hdeg_rad, by omega⟩

end PositiveCharacteristic

end Polynomial
