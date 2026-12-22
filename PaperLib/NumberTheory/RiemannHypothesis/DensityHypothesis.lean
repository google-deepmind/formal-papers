module

public import PaperLib.NumberTheory.LFunctions.DirichletBounds
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Zero-Density Counting Functions and the Density Hypothesis for Dirichlet $L$-Functions

This module defines uniform zero-density counting functions for arbitrary complex Dirichlet
characters (handling both nonprincipal characters $\chi \neq 1$ and principal characters
$\chi = 1$ uniformly), establishes their basic structural properties (monotonicity, antitonicity,
Borel measurability, level and primitive-character invariance, and vanishing in zero-free
half-planes), proves unconditional logarithmic and power upper bounds, and formalizes the
canonical open-conjecture predicate `DirichletDensityHypothesis` together with its implication
from `GeneralizedRiemannHypothesis` and unconditional boundary and sharpness witnesses.

## Main declarations

- `DirichletCharacter.zeroDensityOrder`, `DirichletCharacter.zeroDensityOrder_def`,
  `DirichletCharacter.zeroDensityOrder_one`, `DirichletCharacter.zeroDensityOrder_of_ne_one`,
  `DirichletCharacter.zeroDensityOrder_eq_analyticOrderNatAt_LFunction`,
  `DirichletCharacter.zeroDensityOrder_eq_zero_iff`,
  `DirichletCharacter.zeroDensityOrder_pos_of_eq_zero`,
  `DirichletCharacter.zeroDensityOrder_changeLevel`:
  uniform analytic zero multiplicity for arbitrary Dirichlet characters $\chi$ modulo $q \ge 1$,
  agreeing with `analyticOrderNatAt χ.LFunction` throughout the open critical strip
  $0 < \mathrm{Re}(\rho) < 1$ and invariant under level raising on $\mathrm{Re}(\rho) > 0$.
- `DirichletCharacter.finite_LFunction_zeros_strip`,
  `DirichletCharacter.zeroDensityFinsetFrom`, `DirichletCharacter.zeroDensityFinsetFrom_def`,
  `DirichletCharacter.mem_zeroDensityFinsetFrom`,
  `DirichletCharacter.zeroDensityFinset`, `DirichletCharacter.zeroDensityFinset_def`,
  `DirichletCharacter.mem_zeroDensityFinset`:
  finite sets of critical-strip zeros of $L(s, \chi)$ with $\sigma \le \mathrm{Re}(\rho) < 1$
  and $T_0 \le |\mathrm{Im}(\rho)| \le T$ (or $|\mathrm{Im}(\rho)| \le T$).
- `DirichletCharacter.zeroDensityCountFrom`, `DirichletCharacter.zeroDensityCountFrom_def`,
  `DirichletCharacter.zeroDensityCount`, `DirichletCharacter.zeroDensityCount_def`,
  `DirichletCharacter.zeroDensityCountFrom_zero`,
  `DirichletCharacter.zeroDensitySum`, `DirichletCharacter.zeroDensitySum_def`,
  `DirichletCharacter.zeroDensitySumFrom`, `DirichletCharacter.zeroDensitySumFrom_def`,
  `DirichletCharacter.zeroDensitySumFrom_zero`:
  multiplicity-weighted zero counts $N(\sigma, T, \chi)$ and character-summed zero-density
  functions $\sum_{\chi \bmod l} N(\sigma, T, \chi)$ (and their band variants from height $T_0$).
- `DirichletCharacter.zeroDensityCountFrom_le_zeroDensityCount`,
  `DirichletCharacter.zeroDensitySumFrom_le_zeroDensitySum`,
  `DirichletCharacter.zeroDensitySum_nonneg`, `DirichletCharacter.zeroDensitySumFrom_nonneg`,
  `DirichletCharacter.zeroDensityCountFrom_mono_T`,
  `DirichletCharacter.zeroDensityCountFrom_anti_sigma`,
  `DirichletCharacter.zeroDensityCount_mono_T`, `DirichletCharacter.zeroDensityCount_anti_sigma`,
  `DirichletCharacter.zeroDensitySum_mono_T`, `DirichletCharacter.zeroDensitySum_anti_sigma`,
  `DirichletCharacter.antitone_zeroDensityCount_sigma`,
  `DirichletCharacter.antitone_zeroDensitySum_sigma`,
  `DirichletCharacter.measurable_zeroDensitySum_sigma`:
  comparison, nonnegativity, monotonicity in $T$, antitonicity in $\sigma$, and Borel
  measurability in $\sigma$.
- `DirichletCharacter.zeroDensityFinsetFrom_changeLevel`,
  `DirichletCharacter.zeroDensityCountFrom_changeLevel`,
  `DirichletCharacter.zeroDensityCount_changeLevel`,
  `DirichletCharacter.zeroDensityCountFrom_primitiveCharacter`,
  `DirichletCharacter.zeroDensityCount_primitiveCharacter`,
  `DirichletCharacter.zeroDensityCountFrom_eq_zero_of_one_le`,
  `DirichletCharacter.zeroDensityCount_eq_zero_of_one_le`,
  `DirichletCharacter.zeroDensitySum_eq_zero_of_one_le`,
  `DirichletCharacter.zeroDensitySum_one_eq_zero`,
  `DirichletCharacter.zeroDensityCount_eq_zero_of_quasiRiemannHypothesis`,
  `DirichletCharacter.zeroDensitySum_eq_zero_of_generalizedQuasiRiemannHypothesis`:
  invariance under level change and reduction to the inducing primitive character, plus vanishing
  for $\sigma \ge 1$ and beyond quasi-Riemann abscissas.
- `DirichletCharacter.exists_zeroDensityCount_le_log`,
  `DirichletCharacter.exists_zeroDensitySum_le_log`,
  `DirichletCharacter.exists_zeroDensitySum_half_rpow_le`:
  unconditional $O((T + 1)\log(q(T + 4)))$, $O(l T \log(l(T + 4)))$, and
  $O_\varepsilon((l T)^{1 + \varepsilon})$ zero-count bounds.
- `DirichletCharacter.DensityHypothesis`, `DirichletCharacter.densityHypothesis_def`,
  `DirichletCharacter.densityHypothesis_iff`,
  `DirichletCharacter.densityHypothesis_of_generalizedRiemannHypothesis`,
  `DirichletCharacter.densityHypothesis_at_half`, `DirichletCharacter.densityHypothesis_at_one`,
  `DirichletCharacter.exists_one_le_zeroDensitySum_modOne_half`,
  `DirichletCharacter.not_zeroDensitySum_modOne_half_isBigO_rpow_of_neg`,
  `DirichletCharacter.not_zeroDensitySum_modOne_half_isBigO_inv`,
  `DirichletCharacter.not_exists_zeroDensitySum_modOne_half_le_inv`:
  the Dirichlet density hypothesis predicate, implication from GRH, unconditional endpoint
  witnesses at $\sigma = 1 / 2$ and $\sigma = 1$, and negative sharpness witnesses via Hardy's
  critical-line zero of $\zeta(s)$.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset Asymptotics
open scoped Topology

namespace DirichletCharacter

/-! ### 1. Zero Multiplicity and Finite Zero Sets -/

/-- Analyticity of the deleted Euler factor product `∏ p ∈ N.primeFactors, (1 - χ p * p ^ (-s))`
at every complex point. -/
private lemma analyticAt_prod_one_sub_mul_prime_cpow {M : ℕ} (N : ℕ)
    (χ : DirichletCharacter ℂ M) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-z))) s := by
  have hdiff : Differentiable ℂ
      (fun z : ℂ ↦ ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-z))) :=
    Differentiable.fun_finsetProd fun p hp ↦ by
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact (differentiable_const (1 : ℂ)).sub
        ((differentiable_const (χ p)).mul (differentiable_id.neg.const_cpow (Or.inl hp_ne)))
  exact hdiff.analyticAt s

/-- For a principal character modulo `q` and a point `s` with `0 < s.re` and `s ≠ 1`,
`(1 : DirichletCharacter ℂ q).LFunction s = 0 ↔ riemannZeta s = 0`. -/
private lemma LFunction_one_eq_zero_iff_riemannZeta {q : ℕ} [NeZero q] {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s ≠ 1) :
    (1 : DirichletCharacter ℂ q).LFunction s = 0 ↔ riemannZeta s = 0 := by
  rw [← changeLevel_one (one_dvd q),
    LFunction_changeLevel_eq_zero_iff (1 : DirichletCharacter ℂ 1) (one_dvd q) hs₀.ne' (.inr hs₁),
    LFunction_modOne_eq]

/-- In the open critical strip `0 < ρ.re < 1`, `analyticOrderNatAt zetaEntireCompletion ρ` agrees
with `RiemannZeta.zetaZeroOrder ρ`. -/
private lemma analyticOrderNatAt_zetaEntireCompletion_eq_zetaZeroOrder {ρ : ℂ}
    (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ =
      RiemannZeta.zetaZeroOrder ρ := by
  have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
  have hev : riemannZeta₁ =ᶠ[𝓝 ρ] (fun z : ℂ ↦ z - 1) * riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
    simp only [Pi.mul_apply]
    rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
  have hζ_an : AnalyticAt ℂ riemannZeta ρ :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) ρ hρ1
  have hord_eq : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ =
      analyticOrderAt riemannZeta₁ ρ := by
    rw [TauCeti.LFunctions.analyticOrderAt_zetaEntireCompletion_eq_riemannZeta hlo,
      analyticOrderAt_congr hev, analyticOrderAt_mul hlin_an hζ_an,
      hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add]
  have hm := RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq ρ
  rw [(RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicOrderAt_eq] at hm
  have henat : analyticOrderAt riemannZeta₁ ρ = (RiemannZeta.zetaZeroOrder ρ : ℕ∞) :=
    ENat.map_natCast_injective
      (hm.trans (ENat.map_natCast (Nat.cast : ℕ → ℤ) (RiemannZeta.zetaZeroOrder ρ)).symm)
  rw [analyticOrderNatAt, hord_eq, henat, ENat.toNat_natCast]

/-- Uniform analytic zero multiplicity of `ρ : ℂ` for a complex Dirichlet character `χ` modulo
`q ≥ 1`: equal to `dirichletZeroOrder χ ρ` when `χ ≠ 1` and to
`analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ` when `χ = 1`. -/
noncomputable def zeroDensityOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  let _ : Decidable (χ = 1) := Classical.propDecidable _
  if χ = 1 then analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ
  else dirichletZeroOrder χ ρ

/-- Definitional expansion of `DirichletCharacter.zeroDensityOrder`. -/
theorem zeroDensityOrder_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
    zeroDensityOrder χ ρ =
      let _ : Decidable (χ = 1) := Classical.propDecidable _
      if χ = 1 then analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ
      else dirichletZeroOrder χ ρ :=
  (rfl)

/-- For the principal character modulo `q`, `zeroDensityOrder 1 ρ` is the analytic order of
`TauCeti.LFunctions.zetaEntireCompletion` at `ρ`. -/
@[simp, grind =]
theorem zeroDensityOrder_one {q : ℕ} [NeZero q] (ρ : ℂ) :
    zeroDensityOrder (1 : DirichletCharacter ℂ q) ρ =
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
  simp [zeroDensityOrder]

/-- For a nonprincipal character `χ ≠ 1`, `zeroDensityOrder χ ρ` coincides with
`dirichletZeroOrder χ ρ`. -/
@[simp, grind =]
theorem zeroDensityOrder_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (ρ : ℂ) :
    zeroDensityOrder χ ρ = dirichletZeroOrder χ ρ := by
  simp [zeroDensityOrder, hne]

/-- Throughout the open critical strip `0 < ρ.re < 1`, `zeroDensityOrder χ ρ` agrees with
`analyticOrderNatAt χ.LFunction ρ` for every complex Dirichlet character `χ` (principal or
nonprincipal). -/
theorem zeroDensityOrder_eq_analyticOrderNatAt_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    zeroDensityOrder χ ρ = analyticOrderNatAt χ.LFunction ρ := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [zeroDensityOrder_one]
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
    have hev : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[𝓝 ρ]
        (fun z : ℂ ↦ ∏ p ∈ q.primeFactors,
          (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-z))) * riemannZeta := by
      filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
      have htriv : (1 : DirichletCharacter ℂ q).LFunction z = LFunctionTrivChar q z := rfl
      rw [htriv, LFunctionTrivChar_eq_mul_riemannZeta hz]
      simp only [Pi.mul_apply]
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    have hE_an := analyticAt_prod_one_sub_mul_prime_cpow q (1 : DirichletCharacter ℂ 1) ρ
    have hE_ne :=
      prod_one_sub_mul_prime_cpow_ne_zero (N := q) (1 : DirichletCharacter ℂ 1) hlo.ne'
    have hζ_an : AnalyticAt ℂ riemannZeta ρ :=
      (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) ρ hρ1
    have hord : analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction ρ =
        analyticOrderAt riemannZeta ρ := by
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul hE_an hζ_an,
        hE_an.analyticOrderAt_eq_zero.mpr hE_ne, zero_add]
    rw [analyticOrderNatAt, analyticOrderNatAt, hord,
      TauCeti.LFunctions.analyticOrderAt_zetaEntireCompletion_eq_riemannZeta hlo]
  · rw [zeroDensityOrder_of_ne_one hχ, dirichletZeroOrder_def]

/-- Throughout the open critical strip `0 < ρ.re < 1`, `zeroDensityOrder χ ρ = 0` if and only if
`χ.LFunction ρ ≠ 0`. -/
theorem zeroDensityOrder_eq_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    zeroDensityOrder χ ρ = 0 ↔ χ.LFunction ρ ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
    rw [zeroDensityOrder_one, analyticOrderNatAt_zetaEntireCompletion_eq_zetaZeroOrder hlo hhi,
      RiemannZeta.zetaZeroOrder_eq_zero_iff, ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff hρ1,
      ← LFunction_one_eq_zero_iff_riemannZeta (q := q) hlo hρ1]
  · rw [zeroDensityOrder_of_ne_one hχ, dirichletZeroOrder_eq_zero_iff hχ]

/-- At any critical-strip zero `ρ` (`0 < ρ.re < 1`) of `χ.LFunction`, `zeroDensityOrder χ ρ` is
strictly positive. -/
theorem zeroDensityOrder_pos_of_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hlo : 0 < ρ.re) (hhi : ρ.re < 1) (hρ : χ.LFunction ρ = 0) :
    0 < zeroDensityOrder χ ρ :=
  Nat.pos_of_ne_zero fun h0 ↦ (zeroDensityOrder_eq_zero_iff χ hlo hhi).mp h0 hρ

/-- Level raising preserves `zeroDensityOrder` throughout the open right half-plane
`0 < ρ.re`. -/
theorem zeroDensityOrder_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {ρ : ℂ} (hρ : 0 < ρ.re) :
    zeroDensityOrder (changeLevel hMN χ) ρ = zeroDensityOrder χ ρ := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [changeLevel_one hMN, zeroDensityOrder_one, zeroDensityOrder_one]
  · have hχ' : changeLevel hMN χ ≠ 1 := fun h ↦ hχ ((changeLevel_eq_one_iff hMN).mp h)
    rw [zeroDensityOrder_of_ne_one hχ', zeroDensityOrder_of_ne_one hχ, dirichletZeroOrder_def,
      dirichletZeroOrder_def]
    have hfun : (changeLevel hMN χ).LFunction =
        χ.LFunction * fun z : ℂ ↦ ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-z)) := by
      ext z
      exact LFunction_changeLevel hMN χ (.inl hχ)
    have hE_an := analyticAt_prod_one_sub_mul_prime_cpow N χ ρ
    have hE_ne := prod_one_sub_mul_prime_cpow_ne_zero (N := N) χ hρ.ne'
    rw [analyticOrderNatAt, analyticOrderNatAt, hfun,
      analyticOrderAt_mul (analyticAt_LFunction_of_ne_one hχ ρ) hE_an,
      hE_an.analyticOrderAt_eq_zero.mpr hE_ne, add_zero]

/-- For every complex Dirichlet character `χ` (principal or nonprincipal), the set of critical-strip
zeros of `χ.LFunction` with `σ ≤ ρ.re` and `T₀ ≤ |ρ.im| ≤ T` is finite. -/
theorem finite_LFunction_zeros_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) :
    {ρ : ℂ | χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ σ ≤ ρ.re ∧
      T₀ ≤ |ρ.im| ∧ |ρ.im| ≤ T}.Finite := by
  have hK : IsCompact ((Set.Icc (0 : ℝ) 1) ×ℂ (Set.Icc (-T) T)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  by_cases hχ : χ = 1
  · subst hχ
    refine hK.inter_riemannZetaZeros_finite.subset fun ρ hρ ↦ ?_
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ
    refine ⟨?_, (LFunction_one_eq_zero_iff_riemannZeta hρ.2.1 hρ1).mp hρ.1⟩
    rw [Complex.mem_reProdIm]
    exact ⟨⟨hρ.2.1.le, hρ.2.2.1.le⟩, abs_le.mp hρ.2.2.2.2.2⟩
  · refine (finite_inter_LFunction_zeros hχ hK).subset fun ρ hρ ↦ ⟨?_, hρ.1⟩
    rw [Complex.mem_reProdIm]
    exact ⟨⟨hρ.2.1.le, hρ.2.2.1.le⟩, abs_le.mp hρ.2.2.2.2.2⟩

/-- Finite set of critical-strip zeros `ρ` of `χ.LFunction` with `0 < ρ.re < 1`, `σ ≤ ρ.re`, and
`T₀ ≤ |ρ.im| ≤ T`. -/
noncomputable def zeroDensityFinsetFrom {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) : Finset ℂ :=
  (finite_LFunction_zeros_strip χ σ T₀ T).toFinset

/-- Definitional expansion of `DirichletCharacter.zeroDensityFinsetFrom`. -/
theorem zeroDensityFinsetFrom_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) :
    zeroDensityFinsetFrom χ σ T₀ T = (finite_LFunction_zeros_strip χ σ T₀ T).toFinset :=
  (rfl)

/-- Membership characterization of `DirichletCharacter.zeroDensityFinsetFrom`. -/
@[simp, grind =]
theorem mem_zeroDensityFinsetFrom {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ T₀ T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroDensityFinsetFrom χ σ T₀ T ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ σ ≤ ρ.re ∧ T₀ ≤ |ρ.im| ∧ |ρ.im| ≤ T :=
  (finite_LFunction_zeros_strip χ σ T₀ T).mem_toFinset

/-- Finite set of critical-strip zeros `ρ` of `χ.LFunction` with `0 < ρ.re < 1`, `σ ≤ ρ.re`, and
`|ρ.im| ≤ T`. -/
noncomputable def zeroDensityFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T : ℝ) : Finset ℂ :=
  zeroDensityFinsetFrom χ σ 0 T

/-- Definitional expansion of `DirichletCharacter.zeroDensityFinset`. -/
theorem zeroDensityFinset_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) :
    zeroDensityFinset χ σ T = zeroDensityFinsetFrom χ σ 0 T :=
  (rfl)

/-- Membership characterization of `DirichletCharacter.zeroDensityFinset`. -/
@[simp, grind =]
theorem mem_zeroDensityFinset {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroDensityFinset χ σ T ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T := by
  simp [zeroDensityFinset, abs_nonneg]

/-! ### 2. Zero-Density Counting Functions, Monotonicity, and Measurability -/

/-- Multiplicity-weighted count of critical-strip zeros `ρ` of `χ.LFunction` with `σ ≤ ρ.re < 1`
and `T₀ ≤ |ρ.im| ≤ T`. -/
noncomputable def zeroDensityCountFrom {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) : ℕ :=
  ∑ ρ ∈ zeroDensityFinsetFrom χ σ T₀ T, zeroDensityOrder χ ρ

/-- Definitional expansion of `DirichletCharacter.zeroDensityCountFrom`. -/
theorem zeroDensityCountFrom_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) :
    zeroDensityCountFrom χ σ T₀ T =
      ∑ ρ ∈ zeroDensityFinsetFrom χ σ T₀ T, zeroDensityOrder χ ρ :=
  (rfl)

/-- Multiplicity-weighted zero-density counting function `N(σ, T, χ)` for a complex Dirichlet
character `χ` modulo `q ≥ 1`: total multiplicity of critical-strip zeros `ρ` of `χ.LFunction` with
`σ ≤ ρ.re < 1` and `|ρ.im| ≤ T`. -/
noncomputable def zeroDensityCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T : ℝ) : ℕ :=
  zeroDensityCountFrom χ σ 0 T

/-- Definitional expansion of `DirichletCharacter.zeroDensityCount`. -/
theorem zeroDensityCount_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) :
    zeroDensityCount χ σ T = ∑ ρ ∈ zeroDensityFinset χ σ T, zeroDensityOrder χ ρ :=
  (rfl)

/-- Starting height `0` recovers `zeroDensityCount` from `zeroDensityCountFrom`. -/
@[simp, grind =]
theorem zeroDensityCountFrom_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) :
    zeroDensityCountFrom χ σ 0 T = zeroDensityCount χ σ T :=
  (rfl)

/-- Total zero-density sum `∑ χ : DirichletCharacter ℂ l, N(σ, T, χ)` over all complex Dirichlet
characters modulo `l ≥ 1`. -/
noncomputable def zeroDensitySum (l : ℕ) [NeZero l] (σ T : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ l, (zeroDensityCount χ σ T : ℝ)

/-- Definitional expansion of `DirichletCharacter.zeroDensitySum`. -/
theorem zeroDensitySum_def (l : ℕ) [NeZero l] (σ T : ℝ) :
    zeroDensitySum l σ T = ∑ χ : DirichletCharacter ℂ l, (zeroDensityCount χ σ T : ℝ) :=
  (rfl)

/-- Band zero-density sum `∑ χ : DirichletCharacter ℂ l, zeroDensityCountFrom χ σ T₀ T` over all
complex Dirichlet characters modulo `l ≥ 1`. -/
noncomputable def zeroDensitySumFrom (l : ℕ) [NeZero l] (σ T₀ T : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ l, (zeroDensityCountFrom χ σ T₀ T : ℝ)

/-- Definitional expansion of `DirichletCharacter.zeroDensitySumFrom`. -/
theorem zeroDensitySumFrom_def (l : ℕ) [NeZero l] (σ T₀ T : ℝ) :
    zeroDensitySumFrom l σ T₀ T =
      ∑ χ : DirichletCharacter ℂ l, (zeroDensityCountFrom χ σ T₀ T : ℝ) :=
  (rfl)

/-- Starting height `0` recovers `zeroDensitySum` from `zeroDensitySumFrom`. -/
@[simp, grind =]
theorem zeroDensitySumFrom_zero (l : ℕ) [NeZero l] (σ T : ℝ) :
    zeroDensitySumFrom l σ 0 T = zeroDensitySum l σ T :=
  (rfl)

/-- The band zero count `zeroDensityCountFrom χ σ T₀ T` is bounded above by the full zero count
`zeroDensityCount χ σ T`. -/
theorem zeroDensityCountFrom_le_zeroDensityCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) :
    zeroDensityCountFrom χ σ T₀ T ≤ zeroDensityCount χ σ T := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hL, h0, h1, hσ, _, hT⟩ := mem_zeroDensityFinsetFrom.mp hρ
  exact mem_zeroDensityFinset.mpr ⟨hL, h0, h1, hσ, hT⟩

/-- The band zero-density sum `zeroDensitySumFrom l σ T₀ T` is bounded above by
`zeroDensitySum l σ T`. -/
theorem zeroDensitySumFrom_le_zeroDensitySum (l : ℕ) [NeZero l] (σ T₀ T : ℝ) :
    zeroDensitySumFrom l σ T₀ T ≤ zeroDensitySum l σ T :=
  Finset.sum_le_sum fun χ _ ↦ Nat.cast_le.mpr (zeroDensityCountFrom_le_zeroDensityCount χ σ T₀ T)

/-- `zeroDensitySum l σ T` is always nonnegative. -/
theorem zeroDensitySum_nonneg (l : ℕ) [NeZero l] (σ T : ℝ) :
    0 ≤ zeroDensitySum l σ T :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `zeroDensitySumFrom l σ T₀ T` is always nonnegative. -/
theorem zeroDensitySumFrom_nonneg (l : ℕ) [NeZero l] (σ T₀ T : ℝ) :
    0 ≤ zeroDensitySumFrom l σ T₀ T :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `zeroDensityCountFrom χ σ T₀ T` is monotone nondecreasing in the upper height `T`. -/
theorem zeroDensityCountFrom_mono_T {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ T₀ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zeroDensityCountFrom χ σ T₀ T₁ ≤ zeroDensityCountFrom χ σ T₀ T₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hL, h0, h1, hσ, hT₀, hT₁⟩ := mem_zeroDensityFinsetFrom.mp hρ
  exact mem_zeroDensityFinsetFrom.mpr ⟨hL, h0, h1, hσ, hT₀, hT₁.trans hT⟩

/-- `zeroDensityCountFrom χ σ T₀ T` is antitone nonincreasing in the abscissa `σ`. -/
theorem zeroDensityCountFrom_anti_sigma {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ₁ σ₂ T₀ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zeroDensityCountFrom χ σ₂ T₀ T ≤ zeroDensityCountFrom χ σ₁ T₀ T := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hL, h0, h1, hσ₂, hT₀, hT⟩ := mem_zeroDensityFinsetFrom.mp hρ
  exact mem_zeroDensityFinsetFrom.mpr ⟨hL, h0, h1, hσ.trans hσ₂, hT₀, hT⟩

/-- `zeroDensityCount χ σ T` is monotone nondecreasing in the height `T`. -/
theorem zeroDensityCount_mono_T {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zeroDensityCount χ σ T₁ ≤ zeroDensityCount χ σ T₂ :=
  zeroDensityCountFrom_mono_T χ hT

/-- `zeroDensityCount χ σ T` is antitone nonincreasing in the abscissa `σ`. -/
theorem zeroDensityCount_anti_sigma {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zeroDensityCount χ σ₂ T ≤ zeroDensityCount χ σ₁ T :=
  zeroDensityCountFrom_anti_sigma χ hσ

/-- `zeroDensitySum l σ T` is monotone nondecreasing in the height `T`. -/
theorem zeroDensitySum_mono_T (l : ℕ) [NeZero l] {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zeroDensitySum l σ T₁ ≤ zeroDensitySum l σ T₂ :=
  Finset.sum_le_sum fun χ _ ↦ Nat.cast_le.mpr (zeroDensityCount_mono_T χ hT)

/-- `zeroDensitySum l σ T` is antitone nonincreasing in the abscissa `σ`. -/
theorem zeroDensitySum_anti_sigma (l : ℕ) [NeZero l] {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zeroDensitySum l σ₂ T ≤ zeroDensitySum l σ₁ T :=
  Finset.sum_le_sum fun χ _ ↦ Nat.cast_le.mpr (zeroDensityCount_anti_sigma χ hσ)

/-- For fixed `χ` and `T`, `σ ↦ zeroDensityCount χ σ T` is antitone on `ℝ`. -/
theorem antitone_zeroDensityCount_sigma {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Antitone (fun σ : ℝ ↦ zeroDensityCount χ σ T) :=
  fun _ _ hσ ↦ zeroDensityCount_anti_sigma χ hσ

/-- For fixed `l` and `T`, `σ ↦ zeroDensitySum l σ T` is antitone on `ℝ`. -/
theorem antitone_zeroDensitySum_sigma (l : ℕ) [NeZero l] (T : ℝ) :
    Antitone (fun σ : ℝ ↦ zeroDensitySum l σ T) :=
  fun _ _ hσ ↦ zeroDensitySum_anti_sigma l hσ

/-- For fixed `l` and `T`, `σ ↦ zeroDensitySum l σ T` is Borel measurable on `ℝ`. -/
theorem measurable_zeroDensitySum_sigma (l : ℕ) [NeZero l] (T : ℝ) :
    Measurable (fun σ : ℝ ↦ zeroDensitySum l σ T) :=
  (antitone_zeroDensitySum_sigma l T).measurable

/-! ### 3. Level Invariance, Primitive Reduction, and Zero-Free Vanishing -/

/-- Raising the level of a Dirichlet character does not alter its critical-strip zero finset
`zeroDensityFinsetFrom`. -/
theorem zeroDensityFinsetFrom_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (σ T₀ T : ℝ) :
    zeroDensityFinsetFrom (changeLevel hMN χ) σ T₀ T = zeroDensityFinsetFrom χ σ T₀ T := by
  ext ρ
  simp only [mem_zeroDensityFinsetFrom]
  constructor
  · rintro ⟨hL, h0, h1, hσ, hT₀, hT⟩
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
    exact ⟨(LFunction_changeLevel_eq_zero_iff χ hMN h0.ne' (.inr hρ1)).mp hL, h0, h1, hσ, hT₀, hT⟩
  · rintro ⟨hL, h0, h1, hσ, hT₀, hT⟩
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
    exact ⟨(LFunction_changeLevel_eq_zero_iff χ hMN h0.ne' (.inr hρ1)).mpr hL, h0, h1, hσ, hT₀, hT⟩

/-- Raising the level of a Dirichlet character preserves `zeroDensityCountFrom`. -/
theorem zeroDensityCountFrom_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (σ T₀ T : ℝ) :
    zeroDensityCountFrom (changeLevel hMN χ) σ T₀ T = zeroDensityCountFrom χ σ T₀ T := by
  rw [zeroDensityCountFrom_def, zeroDensityCountFrom_def,
    zeroDensityFinsetFrom_changeLevel hMN χ σ T₀ T]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  exact zeroDensityOrder_changeLevel hMN χ (mem_zeroDensityFinsetFrom.mp hρ).2.1

/-- Raising the level of a Dirichlet character preserves `zeroDensityCount`. -/
theorem zeroDensityCount_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (σ T : ℝ) :
    zeroDensityCount (changeLevel hMN χ) σ T = zeroDensityCount χ σ T :=
  zeroDensityCountFrom_changeLevel hMN χ σ 0 T

/-- Every Dirichlet character has the same band zero count `zeroDensityCountFrom` as its inducing
primitive character. -/
theorem zeroDensityCountFrom_primitiveCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T₀ T : ℝ) :
    @zeroDensityCountFrom _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter σ T₀ T =
      zeroDensityCountFrom χ σ T₀ T := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
  exact (zeroDensityCountFrom_changeLevel χ.conductor_dvd_level χ.primitiveCharacter σ T₀ T).symm

/-- Every Dirichlet character has the same zero count `zeroDensityCount` as its inducing primitive
character. -/
theorem zeroDensityCount_primitiveCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ T : ℝ) :
    @zeroDensityCount _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter σ T =
      zeroDensityCount χ σ T :=
  zeroDensityCountFrom_primitiveCharacter χ σ 0 T

/-- For `1 ≤ σ`, `zeroDensityCountFrom χ σ T₀ T = 0` unconditionally. -/
theorem zeroDensityCountFrom_eq_zero_of_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 ≤ σ) (T₀ T : ℝ) :
    zeroDensityCountFrom χ σ T₀ T = 0 := by
  rw [zeroDensityCountFrom_def]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨_, _, h1, hre, _, _⟩ := mem_zeroDensityFinsetFrom.mp hρ
  linarith

/-- For `1 ≤ σ`, `zeroDensityCount χ σ T = 0` unconditionally. -/
theorem zeroDensityCount_eq_zero_of_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    zeroDensityCount χ σ T = 0 :=
  zeroDensityCountFrom_eq_zero_of_one_le χ hσ 0 T

/-- For `1 ≤ σ`, `zeroDensitySum l σ T = 0` unconditionally. -/
theorem zeroDensitySum_eq_zero_of_one_le (l : ℕ) [NeZero l] {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    zeroDensitySum l σ T = 0 := by
  rw [zeroDensitySum_def]
  refine Finset.sum_eq_zero fun χ _ ↦ ?_
  simp [zeroDensityCount_eq_zero_of_one_le χ hσ T]

/-- At the right boundary `σ = 1`, `zeroDensitySum l 1 T = 0` unconditionally. -/
@[simp, grind =]
theorem zeroDensitySum_one_eq_zero (l : ℕ) [NeZero l] (T : ℝ) :
    zeroDensitySum l 1 T = 0 :=
  zeroDensitySum_eq_zero_of_one_le l le_rfl T

/-- Under `χ.QuasiRiemannHypothesis a`, `zeroDensityCount χ σ T = 0` for every abscissa `σ > a`. -/
theorem zeroDensityCount_eq_zero_of_quasiRiemannHypothesis {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {a σ : ℝ} (h : χ.QuasiRiemannHypothesis a) (hσ : a < σ)
    (T : ℝ) :
    zeroDensityCount χ σ T = 0 := by
  rw [zeroDensityCount_def]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨hL, _, h1, hre, _⟩ := mem_zeroDensityFinset.mp hρ
  have hρ1 : ρ ≠ 1 := fun hEq ↦ by simp [hEq] at h1
  exact False.elim (h.LFunction_ne_zero (hσ.trans_le hre) (.inr hρ1) hL)

/-- Under `GeneralizedQuasiRiemannHypothesis a`, `zeroDensitySum l σ T = 0` for every modulus
`l ≥ 1` and every abscissa `σ > a`. -/
theorem zeroDensitySum_eq_zero_of_generalizedQuasiRiemannHypothesis (l : ℕ) [NeZero l]
    {a σ : ℝ} (h : GeneralizedQuasiRiemannHypothesis a) (hσ : a < σ) (T : ℝ) :
    zeroDensitySum l σ T = 0 := by
  rw [zeroDensitySum_def]
  refine Finset.sum_eq_zero fun χ _ ↦ ?_
  simp [zeroDensityCount_eq_zero_of_quasiRiemannHypothesis (h.dirichlet χ) hσ T]

/-! ### 4. Unconditional Total Zero-Count Bounds -/

/-- Subadditivity of `ℕ`-valued sums over a finite `biUnion`. -/
private lemma sum_biUnion_nat_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    omega

/-- Generic two-sided unit-band covering bound for `ℕ`-weighted zero sums up to height `T ≥ 0`. -/
private lemma sum_le_two_mul_add_one_of_cover {S : Finset ℂ} {f : ℂ → ℕ}
    {U : ℝ → Finset ℂ} {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hcov : ∀ ρ ∈ S, |ρ.im| ≤ T ∧
      (ρ ∈ U (⌊|ρ.im|⌋₊ : ℝ) ∨ ρ ∈ U (-(⌊|ρ.im|⌋₊ : ℝ))))
    (hbd : ∀ t : ℝ, |t| ≤ T → ((∑ ρ ∈ U t, f ρ : ℕ) : ℝ) ≤ M) :
    ((∑ ρ ∈ S, f ρ : ℕ) : ℝ) ≤ 2 * (T + 1) * M := by
  classical
  set N : ℕ := ⌊T⌋₊
  have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT
  let B : ℕ → Finset ℂ := fun k ↦ U (k : ℝ) ∪ U (-(k : ℝ))
  have hsub : S ⊆ (Finset.range (N + 1)).biUnion B := by
    intro ρ hρ
    obtain ⟨him, hor⟩ := hcov ρ hρ
    refine Finset.mem_biUnion.mpr
      ⟨⌊|ρ.im|⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono him)), ?_⟩
    exact Finset.mem_union.mpr hor
  have hnat : ∑ ρ ∈ S, f ρ ≤
      ∑ k ∈ Finset.range (N + 1), ((∑ ρ ∈ U (k : ℝ), f ρ) + (∑ ρ ∈ U (-(k : ℝ)), f ρ)) := by
    calc ∑ ρ ∈ S, f ρ ≤ ∑ ρ ∈ (Finset.range (N + 1)).biUnion B, f ρ :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ ρ ∈ B k, f ρ := sum_biUnion_nat_le _ B f
      _ ≤ _ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [B]
          have hu := Finset.sum_union_inter (s₁ := U (k : ℝ)) (s₂ := U (-(k : ℝ))) (f := f)
          omega
  have hreal : ((∑ ρ ∈ S, f ρ : ℕ) : ℝ) ≤ ∑ _k ∈ Finset.range (N + 1), (2 * M) := by
    calc ((∑ ρ ∈ S, f ρ : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range (N + 1),
            (((∑ ρ ∈ U (k : ℝ), f ρ : ℕ) : ℝ) + ((∑ ρ ∈ U (-(k : ℝ)), f ρ : ℕ) : ℝ)) := by
          exact_mod_cast hnat
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (2 * M) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : (k : ℝ) ≤ T :=
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hN_le
          have h1 := hbd (k : ℝ) (by rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact hk_le)
          have h2 := hbd (-(k : ℝ))
            (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]; exact hk_le)
          linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hreal
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ T + 1 := by push_cast; linarith
  calc ((∑ ρ ∈ S, f ρ : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (2 * M) := hreal
    _ ≤ (T + 1) * (2 * M) := by gcongr
    _ = 2 * (T + 1) * M := by ring

/-- Auxiliary zero-count bound for principal characters via Jensen's ball count for `riemannZeta₁`.
-/
private lemma zeroDensityCount_one_le_log {C_ζ : ℝ} (hC_ζ : 0 < C_ζ)
    (hζ : ∀ t : ℝ,
      ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
        RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤ C_ζ * Real.log (|t| + 2))
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T) :
    (zeroDensityCount (1 : DirichletCharacter ℂ q) 0 T : ℝ) ≤
      (2 * C_ζ) * (T + 1) * Real.log ((q : ℝ) * (T + 4)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  have hrewrite : zeroDensityCount (1 : DirichletCharacter ℂ q) 0 T =
      ∑ ρ ∈ zeroDensityFinset (1 : DirichletCharacter ℂ q) 0 T,
        RiemannZeta.zetaZeroOrder ρ := by
    rw [zeroDensityCount_def]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨_, h0, h1, _, _⟩ := mem_zeroDensityFinset.mp hρ
    rw [zeroDensityOrder_one, analyticOrderNatAt_zetaEntireCompletion_eq_zetaZeroOrder h0 h1]
  rw [hrewrite]
  have hbound := sum_le_two_mul_add_one_of_cover
    (S := zeroDensityFinset (1 : DirichletCharacter ℂ q) 0 T)
    (f := RiemannZeta.zetaZeroOrder)
    (U := fun t : ℝ ↦ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4)
    (T := T) (M := C_ζ * Real.log ((q : ℝ) * (T + 4))) hT (mul_nonneg hC_ζ.le hlog_nn)
    (fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, _, him⟩ := mem_zeroDensityFinset.mp hρ
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
      have hζ₁ : riemannZeta₁ ρ = 0 :=
        (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr
          ((LFunction_one_eq_zero_iff_riemannZeta h0 hρ1).mp hL)
      have hball : ∀ t : ℝ, |ρ.im - t| ≤ 1 →
          ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4 := fun t ht ↦ by
        refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hζ₁⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + (t : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him' : |(ρ - ((2 : ℂ) + (t : ℂ) * I)).im| ≤ 1 := by
          simpa only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero] using ht
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      refine ⟨him, ?_⟩
      have hk_lo : (⌊|ρ.im|⌋₊ : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg ρ.im)
      have hk_hi : |ρ.im| < (⌊|ρ.im|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |ρ.im|
      rcases le_or_gt 0 ρ.im with hnn | hneg
      · left; rw [abs_of_nonneg hnn] at hk_lo hk_hi ⊢
        exact hball _ (abs_le.mpr ⟨by linarith, by linarith⟩)
      · right; rw [abs_of_neg hneg] at hk_lo hk_hi ⊢
        exact hball _ (abs_le.mpr ⟨by linarith, by linarith⟩))
    (fun t ht ↦ (hζ t).trans <| mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])) hC_ζ.le)
  linarith

/-- Auxiliary zero-count bound for nonprincipal characters via primitive reduction and the Jensen
unit-band count `exists_dirichletZeroCount_unit_band_le`. -/
private lemma zeroDensityCount_ne_one_le_log {C_dir : ℝ} (hC_dir : 0 < C_dir)
    (hdir : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
        (dirichletZeroCount χ (t - 1) (t + 1) : ℝ) ≤ C_dir * Real.log ((q : ℝ) * (|t| + 4)))
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {T : ℝ} (hT : 0 ≤ T) :
    (zeroDensityCount χ 0 T : ℝ) ≤
      (2 * C_dir) * (T + 1) * Real.log ((q : ℝ) * (T + 4)) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set q₀ : ℕ := χ.conductor
  set χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ <| by
    rw [← χ.changeLevel_primitiveCharacter]
    exact (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h1
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₀)
  have hq₀_le : (q₀ : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  rw [← zeroDensityCount_primitiveCharacter χ 0 T]
  have hrewrite : zeroDensityCount χ₀ 0 T =
      ∑ ρ ∈ zeroDensityFinset χ₀ 0 T, dirichletZeroOrder χ₀ ρ := by
    rw [zeroDensityCount_def]
    exact Finset.sum_congr rfl fun ρ _ ↦ zeroDensityOrder_of_ne_one hχ₀_ne ρ
  rw [hrewrite]
  have hbound := sum_le_two_mul_add_one_of_cover
    (S := zeroDensityFinset χ₀ 0 T) (f := dirichletZeroOrder χ₀)
    (U := fun t : ℝ ↦ dirichletZeroFinset χ₀ (t - 1) (t + 1))
    (T := T) (M := C_dir * Real.log ((q : ℝ) * (T + 4))) hT (mul_nonneg hC_dir.le hlog_nn)
    (fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, _, him⟩ := mem_zeroDensityFinset.mp hρ
      refine ⟨him, ?_⟩
      have hk_lo : (⌊|ρ.im|⌋₊ : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg ρ.im)
      have hk_hi : |ρ.im| < (⌊|ρ.im|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |ρ.im|
      simp only [mem_dirichletZeroFinset hχ₀_ne]
      rcases le_or_gt 0 ρ.im with hnn | hneg
      · left; rw [abs_of_nonneg hnn] at hk_lo hk_hi ⊢
        exact ⟨hL, h0, h1, by linarith, by linarith⟩
      · right; rw [abs_of_neg hneg] at hk_lo hk_hi ⊢
        exact ⟨hL, h0, h1, by linarith, by linarith⟩)
    (fun t ht ↦ by
      rw [← dirichletZeroCount_def]
      refine (hdir χ₀ hχ₀_prim hχ₀_ne t).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_dir.le
      exact Real.log_le_log (by positivity)
        (mul_le_mul hq₀_le (by linarith) (by positivity) (by linarith)))
  linarith

/-- **Unconditional single-character zero-count bound**: there exists an absolute constant `C > 0`
such that for every modulus `q ≥ 1`, every complex Dirichlet character `χ` modulo `q`, every
`0 < σ`, and every `0 ≤ T`,
`(zeroDensityCount χ σ T : ℝ) ≤ C * (T + 1) * Real.log ((q : ℝ) * (T + 4))`. -/
theorem exists_zeroDensityCount_le_log :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ),
      0 < σ → 0 ≤ T →
        (zeroDensityCount χ σ T : ℝ) ≤ C * (T + 1) * Real.log ((q : ℝ) * (T + 4)) := by
  obtain ⟨C_dir, hC_dir, hdir⟩ := exists_dirichletZeroCount_unit_band_le
  obtain ⟨C_ζ, hC_ζ, hζ⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨2 * max C_dir C_ζ, by positivity, fun {q} _ χ σ T hσ hT ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  have hanti : (zeroDensityCount χ σ T : ℝ) ≤ (zeroDensityCount χ 0 T : ℝ) :=
    Nat.cast_le.mpr (zeroDensityCount_anti_sigma χ hσ.le)
  refine hanti.trans ?_
  by_cases hχ : χ = 1
  · subst hχ
    refine (zeroDensityCount_one_le_log hC_ζ hζ hT).trans ?_
    gcongr
    exact le_max_right _ _
  · refine (zeroDensityCount_ne_one_le_log hC_dir hdir hχ hT).trans ?_
    gcongr
    exact le_max_left _ _

/-- **Unconditional character-summed zero-count bound**: there exists an absolute constant `C > 0`
such that for every modulus `l ≥ 1`, every `0 < σ`, and every `1 ≤ T`,
`zeroDensitySum l σ T ≤ C * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4))`. -/
theorem exists_zeroDensitySum_le_log :
    ∃ C > 0, ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 0 < σ → 1 ≤ T →
      zeroDensitySum l σ T ≤ C * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4)) := by
  obtain ⟨C₀, hC₀, hcnt⟩ := exists_zeroDensityCount_le_log
  refine ⟨2 * C₀, by positivity, fun l _ σ T hσ hT ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  have hcard : (Fintype.card (DirichletCharacter ℂ l) : ℝ) ≤ (l : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.cast_le.mpr (Nat.totient_le l)
  calc zeroDensitySum l σ T
      ≤ ∑ _χ : DirichletCharacter ℂ l, (C₀ * (T + 1) * Real.log ((l : ℝ) * (T + 4))) :=
        Finset.sum_le_sum fun χ _ ↦ hcnt χ σ T hσ (by linarith)
    _ = (Fintype.card (DirichletCharacter ℂ l) : ℝ) *
          (C₀ * (T + 1) * Real.log ((l : ℝ) * (T + 4))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (l : ℝ) * (C₀ * (2 * T) * Real.log ((l : ℝ) * (T + 4))) := by
        gcongr
        linarith
    _ = (2 * C₀) * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4)) := by ring

/-- **Unconditional critical-line power bound**: for every `ε > 0`, there exists `C > 0` such that
for every modulus `l ≥ 1` and every `1 ≤ T`,
`zeroDensitySum l (1 / 2) T ≤ C * ((l : ℝ) * T) ^ (1 + ε)`. -/
theorem exists_zeroDensitySum_half_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (l : ℕ) [NeZero l] (T : ℝ), 1 ≤ T →
      zeroDensitySum l (1 / 2) T ≤ C * ((l : ℝ) * T) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hlog⟩ := exists_zeroDensitySum_le_log
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨C₀ * (Real.log 5 + 1 / ε), by positivity, fun l _ T hT ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  set X : ℝ := (l : ℝ) * T
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith
  have hXpos : 0 < X := by linarith
  have hXε_ge : 1 ≤ X ^ ε := Real.one_le_rpow hX1 hε.le
  have hlogX : Real.log X ≤ (1 / ε) * X ^ ε := by
    have h1 : ε * Real.log X = Real.log (X ^ ε) := (Real.log_rpow hXpos ε).symm
    have h2 : Real.log (X ^ ε) ≤ X ^ ε - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos ε)
    have h3 : ε * Real.log X ≤ X ^ ε := by linarith
    have h4 := (le_div_iff₀' hε).mpr h3
    simpa only [one_div, inv_mul_eq_div] using h4
  have hlog_bound : Real.log ((l : ℝ) * (T + 4)) ≤ (Real.log 5 + 1 / ε) * X ^ ε := by
    have h5X : (l : ℝ) * (T + 4) ≤ 5 * X := by dsimp only [X]; nlinarith
    calc Real.log ((l : ℝ) * (T + 4))
        ≤ Real.log (5 * X) := Real.log_le_log (by positivity) h5X
      _ = Real.log 5 + Real.log X := Real.log_mul (by norm_num) hXpos.ne'
      _ ≤ Real.log 5 * X ^ ε + (1 / ε) * X ^ ε := by nlinarith
      _ = (Real.log 5 + 1 / ε) * X ^ ε := by ring
  have hpow : X * X ^ ε = X ^ (1 + ε) := by
    rw [Real.rpow_add hXpos, Real.rpow_one]
  calc zeroDensitySum l (1 / 2) T
      ≤ C₀ * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4)) := hlog l (1 / 2) T (by norm_num) hT
    _ = C₀ * X * Real.log ((l : ℝ) * (T + 4)) := by dsimp only [X]; ring
    _ ≤ C₀ * X * ((Real.log 5 + 1 / ε) * X ^ ε) := by gcongr
    _ = C₀ * (Real.log 5 + 1 / ε) * (X * X ^ ε) := by ring
    _ = C₀ * (Real.log 5 + 1 / ε) * X ^ (1 + ε) := by rw [hpow]

/-! ### 5. The Density Hypothesis, GRH Implication, and Boundary Witnesses -/

/-- The **Density Hypothesis for Dirichlet $L$-functions**, a classical open conjecture in
analytic number theory weaker than the Generalized Riemann Hypothesis: for every $\varepsilon > 0$
there exists $C > 0$ such that for every modulus $l \ge 1$, every abscissa $\sigma \in [1 / 2, 1]$,
and every height $T \ge 1$,
\[
  \sum_{\chi \bmod l} N(\sigma, T, \chi) \le C\,(l T)^{2 - 2\sigma + \varepsilon}.
\] -/
@[expose]
def DensityHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
      zeroDensitySum l σ T ≤ C * ((l : ℝ) * T) ^ (2 - 2 * σ + ε)

/-- Definitional equality for `DirichletCharacter.DensityHypothesis`. -/
lemma densityHypothesis_def :
    DensityHypothesis =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
          zeroDensitySum l σ T ≤ C * ((l : ℝ) * T) ^ (2 - 2 * σ + ε) :=
  rfl

/-- Unfolding characterization of `DirichletCharacter.DensityHypothesis`. -/
@[simp, grind =]
theorem densityHypothesis_iff :
    DensityHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
          zeroDensitySum l σ T ≤ C * ((l : ℝ) * T) ^ (2 - 2 * σ + ε) :=
  Iff.rfl

/-- The Generalized Riemann Hypothesis implies `DirichletCharacter.DensityHypothesis`. -/
theorem densityHypothesis_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) : DensityHypothesis := by
  intro ε hε
  obtain ⟨C, hC, hhalf⟩ := exists_zeroDensitySum_half_rpow_le hε
  refine ⟨C, hC, fun l _ σ T hσ_lo _ hT ↦ ?_⟩
  rcases eq_or_lt_of_le hσ_lo with rfl | hσ_gt
  · have hexp : (2 - 2 * (1 / 2 : ℝ) + ε) = 1 + ε := by ring
    rw [hexp]
    exact hhalf l T hT
  · rw [zeroDensitySum_eq_zero_of_generalizedQuasiRiemannHypothesis l
      (hGRH.generalizedQuasiRiemannHypothesis le_rfl) hσ_gt T]
    have hlT : (0 : ℝ) < (l : ℝ) * T := mul_pos (Nat.cast_pos.mpr (NeZero.pos l)) (by linarith)
    exact mul_nonneg hC.le (Real.rpow_pos_of_pos hlT _).le

/-- Unconditional positive boundary witness at the left endpoint `σ = 1 / 2`: the density
hypothesis bound holds unconditionally at `σ = 1 / 2` for every `ε > 0`. -/
theorem densityHypothesis_at_half {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : ℝ), 1 ≤ T →
      zeroDensitySum l (1 / 2) T ≤
        C * ((l : ℝ) * T) ^ (2 - 2 * (1 / 2 : ℝ) + ε) := by
  have hexp : (2 - 2 * (1 / 2 : ℝ) + ε) = 1 + ε := by ring
  simpa only [hexp] using exists_zeroDensitySum_half_rpow_le hε

/-- Unconditional positive boundary witness at the right endpoint `σ = 1`: the density hypothesis
bound holds unconditionally at `σ = 1` for every real exponent `ε : ℝ`. -/
theorem densityHypothesis_at_one (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (T : ℝ), 1 ≤ T →
      zeroDensitySum l 1 T ≤
        C * ((l : ℝ) * T) ^ (2 - 2 * (1 : ℝ) + ε) := by
  refine ⟨1, zero_lt_one, fun l _ T hT ↦ ?_⟩
  rw [zeroDensitySum_one_eq_zero, one_mul]
  have hlT : (0 : ℝ) < (l : ℝ) * T := mul_pos (Nat.cast_pos.mpr (NeZero.pos l)) (by linarith)
  exact (Real.rpow_pos_of_pos hlT _).le

/-- Unconditional critical-line lower bound: for all sufficiently large heights `T ≥ T₀`,
`1 ≤ DirichletCharacter.zeroDensitySum 1 (1 / 2) T`, witnessed by the first positive
critical-line zero `riemannZetaCriticalLineZero 0` of `riemannZeta`. -/
theorem exists_one_le_zeroDensitySum_modOne_half :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (1 : ℝ) ≤ zeroDensitySum 1 (1 / 2) T := by
  set ρ₀ : ℂ := riemannZetaCriticalLineZero 0
  set t₀ : ℝ := riemannZetaCriticalLineOrdinate 0
  have hre : ρ₀.re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  have him : ρ₀.im = t₀ := riemannZetaCriticalLineZero_im 0
  have ht₀ : 0 < t₀ := riemannZetaCriticalLineOrdinate_pos 0
  have hζ : riemannZeta ρ₀ = 0 := riemannZeta_criticalLineZero_eq_zero 0
  have hL : (1 : DirichletCharacter ℂ 1).LFunction ρ₀ = 0 := by
    rwa [LFunction_modOne_eq]
  refine ⟨max 1 t₀, le_max_left _ _, fun T hT ↦ ?_⟩
  have hmem : ρ₀ ∈ zeroDensityFinset (1 : DirichletCharacter ℂ 1) (1 / 2) T := by
    refine mem_zeroDensityFinset.mpr ⟨hL, by linarith, by linarith, by linarith, ?_⟩
    rw [him, abs_of_pos ht₀]
    exact (le_max_right _ _).trans hT
  have hord : 1 ≤ zeroDensityOrder (1 : DirichletCharacter ℂ 1) ρ₀ :=
    zeroDensityOrder_pos_of_eq_zero (1 : DirichletCharacter ℂ 1) (by linarith) (by linarith) hL
  have hcnt : 1 ≤ zeroDensityCount (1 : DirichletCharacter ℂ 1) (1 / 2) T := by
    rw [zeroDensityCount_def]
    exact hord.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  have hsum : (zeroDensityCount (1 : DirichletCharacter ℂ 1) (1 / 2) T : ℝ) ≤
      zeroDensitySum 1 (1 / 2) T := by
    rw [zeroDensitySum_def]
    exact Finset.single_le_sum
      (f := fun χ : DirichletCharacter ℂ 1 ↦ (zeroDensityCount χ (1 / 2) T : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (1 : DirichletCharacter ℂ 1))
  exact (Nat.one_le_cast.mpr hcnt).trans hsum

/-- Unconditional negative sharpness witness: for every negative exponent `α < 0`,
`T ↦ DirichletCharacter.zeroDensitySum 1 (1 / 2) T` is not `O(T ^ α)` as `T → +∞`. -/
theorem not_zeroDensitySum_modOne_half_isBigO_rpow_of_neg {α : ℝ} (hα : α < 0) :
    ¬ (fun T : ℝ ↦ zeroDensitySum 1 (1 / 2) T) =O[Filter.atTop]
      (fun T : ℝ ↦ T ^ α) := by
  intro hO
  obtain ⟨T₀, _, hge⟩ := exists_one_le_zeroDensitySum_modOne_half
  have hzero : Tendsto (fun T : ℝ ↦ T ^ α) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hα)
  have hfz : Tendsto (fun T : ℝ ↦ zeroDensitySum 1 (1 / 2) T) atTop (𝓝 0) :=
    hO.trans_tendsto hzero
  have hev_lt : ∀ᶠ T : ℝ in atTop, zeroDensitySum 1 (1 / 2) T < 1 :=
    hfz.eventually (Iio_mem_nhds zero_lt_one)
  have hev_ge : ∀ᶠ T : ℝ in atTop, (1 : ℝ) ≤ zeroDensitySum 1 (1 / 2) T :=
    eventually_atTop.mpr ⟨T₀, hge⟩
  obtain ⟨T, hlt, h1⟩ := (hev_lt.and hev_ge).exists
  linarith

/-- Unconditional negative sharpness witness at exponent `-1`:
`T ↦ DirichletCharacter.zeroDensitySum 1 (1 / 2) T` is not `O(T ^ (-1))` as `T → +∞`. -/
theorem not_zeroDensitySum_modOne_half_isBigO_inv :
    ¬ (fun T : ℝ ↦ zeroDensitySum 1 (1 / 2) T) =O[Filter.atTop]
      (fun T : ℝ ↦ T ^ (-1 : ℝ)) :=
  not_zeroDensitySum_modOne_half_isBigO_rpow_of_neg (by norm_num)

/-- Explicit-constant negative sharpness witness: there is no `C > 0` such that
`DirichletCharacter.zeroDensitySum 1 (1 / 2) T ≤ C * T ^ (-1)` for all `1 ≤ T`. -/
theorem not_exists_zeroDensitySum_modOne_half_le_inv :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      zeroDensitySum 1 (1 / 2) T ≤ C * T ^ (-1 : ℝ) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨T₀, hT₀, hge⟩ := exists_one_le_zeroDensitySum_modOne_half
  set T : ℝ := max T₀ (C + 1)
  have hT1 : 1 ≤ T := hT₀.trans (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ zeroDensitySum 1 (1 / 2) T := hge T (le_max_left _ _)
  have h2 : zeroDensitySum 1 (1 / 2) T ≤ C * T ^ (-1 : ℝ) := hbd T hT1
  rw [Real.rpow_neg_one] at h2
  have h3 : C * T⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hTpos]
    linarith [le_max_right T₀ (C + 1)]
  linarith

end DirichletCharacter
