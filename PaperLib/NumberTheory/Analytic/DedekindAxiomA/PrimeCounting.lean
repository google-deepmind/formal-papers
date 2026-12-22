module

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs

import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation

/-!
# Prime Ideal Counting and the Abstract Prime Number Theorem under Axiom A

Under standard Lean axioms, this module derives the asymptotic prime-ideal counting theorem for any
Dedekind domain `D` with finite quotients (`Ring.HasFiniteQuotients D`) satisfying Knopfmacher's
Axiom A with exponent `ρ > 0`, by transferring from `idealArithmeticSemigroup D`:

1. **Wiener--Ikehara asymptotic for `idealPsi D`**: transfers
   `idealPsi D x / x ^ ρ → 1 / ρ` from
   `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.tendsto_chebyshevPsi_div_rpow` and deduces
   `idealPsi D ~[atTop] fun x ↦ x ^ ρ / ρ`, `idealPsi D =O[atTop] fun x ↦ x ^ ρ`, and a uniform
   upper bound `idealPsi D t ≤ C * t ^ ρ` on `[1, ∞)`.
2. **Passage from `ψ_D` to `ϑ_D`**: combines `PaperLib.IsDedekindDomain.idealPsi_sub_idealTheta_le`
   with `IsAxiomA.idealCount_isBigO_rpow` at `√x` to show `idealPsi D x - idealTheta D x = o(x ^ ρ)`
   and transfers the asymptotic, `O(x ^ ρ)`, and uniform bound to `idealTheta D`.
3. **Abstract Prime Number Theorem under Axiom A**: proves the unconditional Abel summation
   identity `PaperLib.IsDedekindDomain.primeCount_eq_idealTheta_div_log_add_integral`, transfers
   `π_D(x) ~ x ^ ρ / (ρ * log x)` from
   `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.primeCount_isEquivalent`, and deduces the
   remainder integral estimate, `O(x ^ ρ / log x)` bound, and `ρ = 1` specialization.
4. **Witnesses (under standard Lean axioms)**: specializes the abstract prime number theorem to `ℤ`
   and to the ring of integers `𝓞 K` of any number field `K`.

## Main declarations

- `PaperLib.IsDedekindDomain.IsAxiomA.tendsto_idealPsi_div_rpow`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealPsi_isEquivalent`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealPsi_isBigO_rpow`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_idealPsi_le_mul_rpow`: Wiener--Ikehara asymptotic and
  uniform power bound for `idealPsi D`.
- `PaperLib.IsDedekindDomain.IsAxiomA.idealPsi_sub_idealTheta_isLittleO`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealTheta_isEquivalent`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealTheta_isBigO_rpow`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_idealTheta_le_mul_rpow`: removal of higher prime
  powers and asymptotic transfer to `idealTheta D`.
- `PaperLib.IsDedekindDomain.primeCount_eq_idealTheta_div_log_add_integral`,
  `PaperLib.IsDedekindDomain.isLittleO_integral_idealTheta_div_mul_log_sq`,
  `PaperLib.IsDedekindDomain.IsAxiomA.primeCount_sub_idealTheta_div_log_isLittleO`,
  `PaperLib.IsDedekindDomain.IsAxiomA.primeCount_isEquivalent`,
  `PaperLib.IsDedekindDomain.IsAxiomA.primeCount_isBigO_rpow_div_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.primeCount_isBigO_div_log_of_one`: Abel summation bridge,
  remainder integral estimate, and abstract Prime Number Theorem `π_D(x) ~ x ^ ρ / (ρ * log x)`.
- `PaperLib.IsDedekindDomain.primeCount_int_isEquivalent`,
  `PaperLib.IsDedekindDomain.primeCount_ringOfIntegers_isEquivalent`: concrete Prime Number Theorem
  witnesses for `ℤ` and `𝓞 K`.

## References

- J. Knopfmacher, *Abstract Analytic Number Theory*, North-Holland, 1975, Chapters 4 and 6.
* Jihui Chen, *Weighted density bounds for covering systems over Dedekind domains*,
  arXiv:2610.35139 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.IsDedekindDomain

open _root_.IsDedekindDomain
open Asymptotics Filter MeasureTheory
open scoped NumberField Topology

/-! ### Wiener--Ikehara asymptotic for `idealPsi D` -/

section IdealPsiAsymptotics

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with exponent `ρ`, `idealPsi D x / x ^ ρ` tends to `1 / ρ` as `x → ∞`,
transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.tendsto_chebyshevPsi_div_rpow`. -/
theorem IsAxiomA.tendsto_idealPsi_div_rpow {ρ : ℝ} (hA : IsAxiomA D ρ) :
    Tendsto (fun x : ℝ ↦ idealPsi D x / x ^ ρ) atTop (𝓝 (1 / ρ)) := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  simpa only [idealArithmeticSemigroup_chebyshevPsi] using hS.tendsto_chebyshevPsi_div_rpow

/-- Under Axiom A with exponent `ρ`, `idealPsi D x` is asymptotically equivalent to
`x ^ ρ / ρ`. -/
theorem IsAxiomA.idealPsi_isEquivalent {ρ : ℝ} (hA : IsAxiomA D ρ) :
    idealPsi D ~[atTop] fun x : ℝ ↦ x ^ ρ / ρ := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_ne_zero (Real.rpow_pos_of_pos hx ρ).ne' hρ.ne'
  · have hmul := hA.tendsto_idealPsi_div_rpow.mul_const ρ
    rw [one_div_mul_cancel hρ.ne'] at hmul
    refine hmul.congr fun x ↦ ?_
    simp only [Pi.div_apply, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Under Axiom A with exponent `ρ`, `idealPsi D x = O(x ^ ρ)` as `x → ∞`. -/
theorem IsAxiomA.idealPsi_isBigO_rpow {ρ : ℝ} (hA : IsAxiomA D ρ) :
    idealPsi D =O[atTop] fun x : ℝ ↦ x ^ ρ := by
  refine hA.idealPsi_isEquivalent.isBigO.trans ?_
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ ρ) atTop).const_mul_left ρ⁻¹).congr_left fun x ↦ ?_
  rw [inv_mul_eq_div]

/-- Uniform upper bound `idealPsi D t ≤ C * t ^ ρ` on `[1, ∞)` under Axiom A. -/
theorem IsAxiomA.exists_idealPsi_le_mul_rpow {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ C ≥ 0, ∀ t ≥ 1, idealPsi D t ≤ C * t ^ ρ := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  obtain ⟨c, hc0, hc⟩ := hA.idealPsi_isBigO_rpow.exists_nonneg
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hc
  obtain ⟨X, hX⟩ := hc
  set Y : ℝ := max X 1
  refine ⟨max c (idealPsi D Y), le_max_of_le_left hc0, fun t ht ↦ ?_⟩
  have htρ : 0 ≤ t ^ ρ := Real.rpow_nonneg (zero_le_one.trans ht) ρ
  rcases le_or_gt Y t with hYt | htY
  · have hb := hX t ((le_max_left X 1).trans hYt)
    rw [Real.norm_of_nonneg (idealPsi_nonneg D t), Real.norm_of_nonneg htρ] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left c (idealPsi D Y)) htρ)
  · calc idealPsi D t
        ≤ idealPsi D Y := idealPsi_mono D htY.le
      _ ≤ idealPsi D Y * t ^ ρ :=
          le_mul_of_one_le_right (idealPsi_nonneg D Y) (Real.one_le_rpow ht hρ.le)
      _ ≤ max c (idealPsi D Y) * t ^ ρ :=
          mul_le_mul_of_nonneg_right (le_max_right c (idealPsi D Y)) htρ

end IdealPsiAsymptotics

/-! ### Removal of higher prime powers -/

section IdealThetaAsymptotics

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with exponent `ρ`, the higher prime-power gap `ψ_D(x) - ϑ_D(x)` is
`o(x ^ ρ)`. -/
theorem IsAxiomA.idealPsi_sub_idealTheta_isLittleO {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ idealPsi D x - idealTheta D x) =o[atTop] fun x ↦ x ^ ρ := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  have hgap : (fun x ↦ idealPsi D x - idealTheta D x) =O[atTop]
      fun x ↦ (idealCount D (Real.sqrt x) : ℝ) * Real.log x := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hnonneg : 0 ≤ idealPsi D x - idealTheta D x :=
      sub_nonneg.mpr (idealTheta_le_idealPsi D x)
    have hrhs : 0 ≤ (idealCount D (Real.sqrt x) : ℝ) * Real.log x :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs, one_mul]
    exact idealPsi_sub_idealTheta_le D hx
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
      (Real.sqrt_eq_rpow x).symm
  have hcnt : (fun x : ℝ ↦ (idealCount D (Real.sqrt x) : ℝ)) =O[atTop]
      fun x ↦ x ^ (ρ / 2) := by
    refine (hA.idealCount_isBigO_rpow.comp_tendsto hsqrt).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, one_div_mul_eq_div]
  have hprod := hcnt.mul_isLittleO (isLittleO_log_rpow_atTop (half_pos hρ))
  have hrpow : (fun x : ℝ ↦ x ^ (ρ / 2) * x ^ (ρ / 2)) =ᶠ[atTop] fun x : ℝ ↦ x ^ ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx, add_halves]
  exact hgap.trans_isLittleO (hprod.congr' EventuallyEq.rfl hrpow)

/-- Under Axiom A with exponent `ρ`, `idealTheta D x` is asymptotically equivalent to
`x ^ ρ / ρ`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.tendsto_chebyshevTheta_div_rpow`. -/
theorem IsAxiomA.idealTheta_isEquivalent {ρ : ℝ} (hA : IsAxiomA D ρ) :
    idealTheta D ~[atTop] fun x : ℝ ↦ x ^ ρ / ρ := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  have htend : Tendsto (fun x : ℝ ↦ idealTheta D x / x ^ ρ) atTop (𝓝 (1 / ρ)) := by
    simpa only [idealArithmeticSemigroup_chebyshevTheta] using hS.tendsto_chebyshevTheta_div_rpow
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_ne_zero (Real.rpow_pos_of_pos hx ρ).ne' hρ.ne'
  · have hmul := htend.mul_const ρ
    rw [one_div_mul_cancel hρ.ne'] at hmul
    refine hmul.congr fun x ↦ ?_
    simp only [Pi.div_apply, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Under Axiom A with exponent `ρ`, `idealTheta D x = O(x ^ ρ)` as `x → ∞`. -/
theorem IsAxiomA.idealTheta_isBigO_rpow {ρ : ℝ} (hA : IsAxiomA D ρ) :
    idealTheta D =O[atTop] fun x : ℝ ↦ x ^ ρ := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans hA.idealPsi_isBigO_rpow
  rw [one_mul, Real.norm_of_nonneg (idealTheta_nonneg D x),
    Real.norm_of_nonneg (idealPsi_nonneg D x)]
  exact idealTheta_le_idealPsi D x

/-- Uniform upper bound `idealTheta D t ≤ C * t ^ ρ` on `[2, ∞)` under Axiom A. -/
theorem IsAxiomA.exists_idealTheta_le_mul_rpow {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ C ≥ 0, ∀ t ≥ 2, idealTheta D t ≤ C * t ^ ρ := by
  obtain ⟨C, hC0, hC⟩ := hA.exists_idealPsi_le_mul_rpow
  exact ⟨C, hC0, fun t ht ↦ (idealTheta_le_idealPsi D t).trans (hC t (by linarith))⟩

end IdealThetaAsymptotics

/-! ### Abstract Prime Number Theorem under Axiom A -/

section AbstractPNT

/-- **Abel summation relating `π_D` and `ϑ_D`.** For every Dedekind domain `D` with finite
quotients and every real cutoff `x`,
`(primeCount D x : ℝ) = idealTheta D x / Real.log x +
  ∫ t in Set.Ioc 2 x, idealTheta D t / (t * Real.log t ^ 2)`. -/
theorem primeCount_eq_idealTheta_div_log_add_integral (D : Type*) [CommRing D]
    [IsDedekindDomain D] [Ring.HasFiniteQuotients D] (x : ℝ) :
    (primeCount D x : ℝ) =
      idealTheta D x / Real.log x +
        ∫ t in Set.Ioc 2 x, idealTheta D t / (t * Real.log t ^ 2) := by
  let N : HeightOneSpectrum D → ℕ := fun P ↦ Ideal.absNorm P.asIdeal
  let w : HeightOneSpectrum D → ℝ := fun P ↦ Real.log (Ideal.absNorm P.asIdeal)
  let g : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ g t := fun t ht ↦
    Real.differentiableAt_inv_log (by linarith [ht.1] : (0 : ℝ) < t).ne'
      (by linarith [ht.1] : (1 : ℝ) < t).ne' (by linarith [ht.1] : (-1 : ℝ) < t).ne'
  have hint : IntegrableOn (deriv g) (Set.Icc (2 : ℝ) x) := by
    simp only [g, Real.deriv_inv_log, neg_div]
    exact ((TauCeti.Real.continuousOn_inv_div_log_pow 2).neg.mono
      fun t (ht : t ∈ Set.Icc 2 x) ↦ one_lt_two.trans_le ht.1).integrableOn_Icc
  have hsum := TauCeti.summatory_mul_eq_sub_integral_mul_of_le N
    (fun P ↦ two_le_absNorm_asIdeal_real P) w x hdiff hint
  have hL : TauCeti.summatory N (fun P ↦ w P * g (N P)) x = (primeCount D x : ℝ) := by
    rw [TauCeti.summatory_apply, ← primesLE_def, primeCount_def]
    calc ∑ P ∈ primesLE D x, w P * g (N P)
        = ∑ _P ∈ primesLE D x, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          have hlog : Real.log (Ideal.absNorm P.asIdeal : ℝ) ≠ 0 :=
            (Real.log_pos (by linarith [two_le_absNorm_asIdeal_real P])).ne'
          exact mul_inv_cancel₀ hlog
      _ = ((primesLE D x).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hI : ∫ t in Set.Ioc (2 : ℝ) x, deriv g t * TauCeti.summatory N w t =
      -∫ t in Set.Ioc (2 : ℝ) x, idealTheta D t / (t * Real.log t ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    rw [← primeSummatory_def, ← idealTheta_def]
    simp only [g, Real.deriv_inv_log_apply]
    field_simp
  rw [hL, ← primeSummatory_def, ← idealTheta_def, hI, sub_neg_eq_add, inv_mul_eq_div] at hsum
  exact hsum

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Abstract Prime Number Theorem under Axiom A:** under Axiom A with exponent `ρ`,
`π_D(x) ~ x ^ ρ / (ρ * log x)` as `x → ∞`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.primeCount_isEquivalent`. -/
theorem IsAxiomA.primeCount_isEquivalent {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x : ℝ ↦ (primeCount D x : ℝ)) ~[atTop] fun x ↦ x ^ ρ / (ρ * Real.log x) := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  simpa only [idealArithmeticSemigroup_primeCount] using hS.primeCount_isEquivalent

/-- Under Axiom A with exponent `ρ`, `(primeCount D x : ℝ) - idealTheta D x / Real.log x` is
`o(x ^ ρ / Real.log x)`. -/
theorem IsAxiomA.primeCount_sub_idealTheta_div_log_isLittleO {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ (primeCount D x : ℝ) - idealTheta D x / Real.log x) =o[atTop]
      fun x ↦ x ^ ρ / Real.log x := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  have hO : (fun x : ℝ ↦ x ^ ρ / (ρ * Real.log x)) =O[atTop] fun x : ℝ ↦ x ^ ρ / Real.log x := by
    refine ((isBigO_refl (fun x : ℝ ↦ x ^ ρ / Real.log x) atTop).const_mul_left ρ⁻¹).congr_left
      fun x ↦ ?_
    ring
  have h1 : (fun x : ℝ ↦ (primeCount D x : ℝ) - x ^ ρ / (ρ * Real.log x)) =o[atTop]
      fun x ↦ x ^ ρ / Real.log x :=
    hA.primeCount_isEquivalent.isLittleO.trans_isBigO hO
  have h2 : (fun x : ℝ ↦ idealTheta D x / Real.log x - x ^ ρ / (ρ * Real.log x)) =o[atTop]
      fun x ↦ x ^ ρ / Real.log x := by
    have hdiv := hA.idealTheta_isEquivalent.isLittleO.mul_isBigO
      (isBigO_refl (fun x : ℝ ↦ (Real.log x)⁻¹) atTop)
    refine (hdiv.trans_isBigO (hO.congr_left fun x ↦ by ring)).congr (fun x ↦ ?_) fun _ ↦ rfl
    simp only [Pi.sub_apply]
    ring
  refine (h1.sub h2).congr_left fun x ↦ ?_
  ring

/-- Under Axiom A with exponent `ρ`, the Abel-summation remainder integral
`∫ t in Set.Ioc 2 x, idealTheta D t / (t * Real.log t ^ 2)` is `o(x ^ ρ / Real.log x)`. -/
theorem isLittleO_integral_idealTheta_div_mul_log_sq {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ ∫ t in Set.Ioc 2 x, idealTheta D t / (t * Real.log t ^ 2)) =o[atTop]
      fun x ↦ x ^ ρ / Real.log x := by
  refine hA.primeCount_sub_idealTheta_div_log_isLittleO.congr_left fun x ↦ ?_
  rw [primeCount_eq_idealTheta_div_log_add_integral, add_sub_cancel_left]

/-- Under Axiom A with exponent `ρ`, `(primeCount D x : ℝ) = O(x ^ ρ / Real.log x)`. -/
theorem IsAxiomA.primeCount_isBigO_rpow_div_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x : ℝ ↦ (primeCount D x : ℝ)) =O[atTop] fun x ↦ x ^ ρ / Real.log x := by
  refine hA.primeCount_isEquivalent.isBigO.trans ?_
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ ρ / Real.log x) atTop).const_mul_left ρ⁻¹).congr_left
    fun x ↦ ?_
  ring

/-- Specialization of `IsAxiomA.primeCount_isBigO_rpow_div_log` to exponent `ρ = 1`. -/
theorem IsAxiomA.primeCount_isBigO_div_log_of_one (hA : IsAxiomA D 1) :
    (fun x : ℝ ↦ (primeCount D x : ℝ)) =O[atTop] fun x ↦ x / Real.log x := by
  simpa only [Real.rpow_one] using hA.primeCount_isBigO_rpow_div_log

end AbstractPNT

/-! ### Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Under standard Lean axioms Prime Number Theorem witness for `ℤ`:
`(primeCount ℤ x : ℝ) ~[atTop] fun x ↦ x / Real.log x`. -/
theorem primeCount_int_isEquivalent :
    (fun x : ℝ ↦ (primeCount ℤ x : ℝ)) ~[atTop] fun x ↦ x / Real.log x := by
  simpa only [Real.rpow_one, one_mul] using isAxiomA_int.primeCount_isEquivalent

/-- Under standard Lean axioms Prime Number Theorem witness for the ring of integers `𝓞 K` of any
number field `K`: `(primeCount (𝓞 K) x : ℝ) ~[atTop] fun x ↦ x / Real.log x`. -/
theorem primeCount_ringOfIntegers_isEquivalent (K : Type*) [Field K] [NumberField K] :
    (fun x : ℝ ↦ (primeCount (𝓞 K) x : ℝ)) ~[atTop] fun x ↦ x / Real.log x := by
  simpa only [Real.rpow_one, one_mul] using (isAxiomA_ringOfIntegers K).primeCount_isEquivalent

end Witnesses

end PaperLib.IsDedekindDomain
