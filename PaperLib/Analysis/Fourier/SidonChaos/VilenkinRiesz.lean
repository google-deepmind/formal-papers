module

public import PaperLib.Analysis.Fourier.SidonChaos.RadonConvolution
public import PaperLib.Analysis.Fourier.SidonChaos.VilenkinGroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Generalized Product Measures and Riesz--Rademacher Products on `VilenkinGroup p`

This module constructs generalized single-coordinate product probability measures on the `p`-adic
Vilenkin group `G_p = ℕ → ZMod p` (`1 < p`) as weak-$^*$ limits in `StrongDual ℂ C(G_p, ℂ)`, and
specializes them to complex Riesz--Rademacher product measures.

1. **Generalized product weights and functionals**: partial product densities
   `MeasureTheory.vilenkinProdDensity`, local factors `MeasureTheory.vilenkinProdLocalCoeff`,
   stabilized Haar Fourier integrals
   `MeasureTheory.integral_vilenkinProdDensity_mul_conj_vilenkinChar`, weak-$^*$ limit functional
   `MeasureTheory.vilenkinProdFunctional`, and `MeasureTheory.vilenkinProdMeasure`.
2. **Complex Riesz--Rademacher products**: weights `MeasureTheory.rieszRademacherWeight`,
   nonnegativity `MeasureTheory.rieszRademacherWeight_nonneg`, sum normalization
   `MeasureTheory.sum_rieszRademacherWeight`, four-branch local coefficients
   `MeasureTheory.rieszRademacherLocalCoeff`, functional `MeasureTheory.rieszRademacherFunctional`,
   probability measure `MeasureTheory.rieszRademacherMeasure`, and Fourier--Vilenkin--Crestenson
   formula `MeasureTheory.addFourierStieltjes_rieszRademacherFunctional`.
3. **Non-vacuity witness**: explicit verification for `p = 3`, `j = fun _ ↦ 1`, and
   `a = fun _ ↦ Complex.I` (`MeasureTheory.rieszRademacherMeasure_witness_three`).

## Main declarations

* `MeasureTheory.vilenkinProdDensity`, `MeasureTheory.vilenkinProdLocalCoeff`,
  `MeasureTheory.integral_vilenkinProdDensity_eq_one`,
  `MeasureTheory.integral_vilenkinProdDensity_mul_conj_vilenkinChar`
* `MeasureTheory.vilenkinProdFunctional`, `MeasureTheory.vilenkinProdFunctional_tendsto`,
  `MeasureTheory.vilenkinProdFunctional_apply_one`, `MeasureTheory.norm_vilenkinProdFunctional`,
  `MeasureTheory.isProbabilityMeasure_vilenkinProdMeasure`,
  `MeasureTheory.vilenkinProdFunctional_apply_eq_integral`,
  `MeasureTheory.addFourierStieltjes_vilenkinProdFunctional`, `MeasureTheory.vilenkinProdMeasure`
* `MeasureTheory.rieszRademacherWeight`, `MeasureTheory.rieszRademacherWeight_nonneg`,
  `MeasureTheory.sum_rieszRademacherWeight`, `MeasureTheory.rieszRademacherLocalCoeff`,
  `MeasureTheory.rieszRademacherFunctional`, `MeasureTheory.rieszRademacherMeasure`,
  `MeasureTheory.norm_rieszRademacherFunctional`, `MeasureTheory.rieszRademacherFunctional_tendsto`,
  `MeasureTheory.addFourierStieltjes_rieszRademacherFunctional`
* `MeasureTheory.rieszRademacherMeasure_witness_three`,
  `MeasureTheory.rieszRademacherMeasure_witness_two`

## References

* Anna Kazakova, *Sidon-type inequalities for $p$-adic analogues of Rademacher chaos*,
  arXiv:2604.27181 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace MeasureTheory

/-! ### 1. Generalized Single-Coordinate Product Measures -/

section ProductDensity

/-- Partial product density `ρ_n(g) = ∏ k < n, w k (g k)` on `VilenkinGroup p`. -/
@[expose] def vilenkinProdDensity (p : ℕ) (w : ℕ → ZMod p → ℝ) (n : ℕ)
    (g : VilenkinGroup p) : ℂ :=
  ∏ k ∈ Finset.range n, ((w k (g k) : ℝ) : ℂ)

theorem vilenkinProdDensity_def (p : ℕ) (w : ℕ → ZMod p → ℝ) (n : ℕ) (g : VilenkinGroup p) :
    vilenkinProdDensity p w n g = ∏ k ∈ Finset.range n, ((w k (g k) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem vilenkinProdDensity_zero (p : ℕ) (w : ℕ → ZMod p → ℝ) (g : VilenkinGroup p) :
    vilenkinProdDensity p w 0 g = 1 := by
  simp [vilenkinProdDensity]

@[simp, grind =]
theorem vilenkinProdDensity_succ (p : ℕ) (w : ℕ → ZMod p → ℝ) (n : ℕ) (g : VilenkinGroup p) :
    vilenkinProdDensity p w (n + 1) g =
      vilenkinProdDensity p w n g * ((w n (g n) : ℝ) : ℂ) := by
  simp [vilenkinProdDensity, Finset.prod_range_succ]

private lemma vilenkinProdDensity_eq_ofReal (p : ℕ) (w : ℕ → ZMod p → ℝ) (n : ℕ)
    (g : VilenkinGroup p) :
    vilenkinProdDensity p w n g = ((∏ k ∈ Finset.range n, w k (g k) : ℝ) : ℂ) := by
  rw [vilenkinProdDensity_def, Complex.ofReal_prod]

/-- Under `∀ k a, 0 ≤ w k a`, every partial product density `vilenkinProdDensity p w n` is
real and nonnegative. -/
theorem vilenkinProdDensity_nonneg_im_zero {p : ℕ} {w : ℕ → ZMod p → ℝ}
    (hw_nonneg : ∀ k a, 0 ≤ w k a) (n : ℕ) (g : VilenkinGroup p) :
    0 ≤ (vilenkinProdDensity p w n g).re ∧ (vilenkinProdDensity p w n g).im = 0 := by
  rw [vilenkinProdDensity_eq_ofReal, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_nonneg fun k _ ↦ hw_nonneg k (g k), rfl⟩

/-- Continuity of each partial product density `vilenkinProdDensity p w n` on `VilenkinGroup p`. -/
@[continuity, fun_prop]
theorem continuous_vilenkinProdDensity {p : ℕ} (w : ℕ → ZMod p → ℝ) (n : ℕ) :
    Continuous (vilenkinProdDensity p w n) := by
  have hfun : vilenkinProdDensity p w n =
      fun g ↦ ∏ k ∈ Finset.range n, ((w k (g k) : ℝ) : ℂ) :=
    rfl
  rw [hfun]
  refine continuous_finsetProd _ fun k _ ↦ ?_
  have hcomp : (fun g : VilenkinGroup p ↦ ((w k (g k) : ℝ) : ℂ)) =
      (fun a : ZMod p ↦ ((w k a : ℝ) : ℂ)) ∘ (fun g ↦ g k) :=
    rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_apply k)

/-- Integrability of `vilenkinProdDensity p w n` with respect to `vilenkinHaar p`. -/
theorem integrable_vilenkinProdDensity {p : ℕ} [NeZero p] (w : ℕ → ZMod p → ℝ) (n : ℕ) :
    Integrable (vilenkinProdDensity p w n) (vilenkinHaar p) :=
  (continuous_vilenkinProdDensity w n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- If each coordinate weight averages to `1`, i.e., `∑ a : ZMod p, w k a = p`, then every
partial product density integrates to `1` against `vilenkinHaar p`. -/
theorem integral_vilenkinProdDensity_eq_one {p : ℕ} [NeZero p] {w : ℕ → ZMod p → ℝ}
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (n : ℕ) :
    ∫ g, vilenkinProdDensity p w n g ∂(vilenkinHaar p) = 1 := by
  simp_rw [vilenkinProdDensity_def]
  rw [integral_prod_vilenkinHaar n (fun k a ↦ ((w k a : ℝ) : ℂ))]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hsum_c : ∑ a : ZMod p, ((w k a : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_sum, hw_sum k, Complex.ofReal_natCast]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [hsum_c, inv_mul_cancel₀ hp0]

/-- Local Fourier coefficient `p⁻¹ ∑ a : ZMod p, w k a * conj(exp(2πi l val(a) / p))` at
coordinate `k` and digit `l`. -/
@[expose] def vilenkinProdLocalCoeff (p : ℕ) [NeZero p] (w : ℕ → ZMod p → ℝ) (k l : ℕ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, (w k a : ℂ) *
    star (Complex.exp (2 * Real.pi * Complex.I * ((l * a.val : ℕ) : ℂ) / (p : ℂ)))

theorem vilenkinProdLocalCoeff_def (p : ℕ) [NeZero p] (w : ℕ → ZMod p → ℝ) (k l : ℕ) :
    vilenkinProdLocalCoeff p w k l =
      (p : ℂ)⁻¹ * ∑ a : ZMod p, (w k a : ℂ) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((l * a.val : ℕ) : ℂ) / (p : ℂ))) :=
  rfl

private lemma exp_two_pi_I_mul_div_eq_walshRoot_pow (p n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) = QMC.walshRoot p ^ n := by
  rw [QMC.walshRoot_def, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Express `vilenkinProdLocalCoeff` using `QMC.walshRoot`. -/
theorem vilenkinProdLocalCoeff_eq_walshRoot (p : ℕ) [NeZero p] (w : ℕ → ZMod p → ℝ) (k l : ℕ) :
    vilenkinProdLocalCoeff p w k l =
      (p : ℂ)⁻¹ * ∑ a : ZMod p, (w k a : ℂ) * star (QMC.walshRoot p ^ (l * a.val)) := by
  rw [vilenkinProdLocalCoeff_def]
  simp_rw [exp_two_pi_I_mul_div_eq_walshRoot_pow]

/-- Under `∑ a : ZMod p, w k a = p`, the zeroth local Fourier coefficient equals `1`. -/
theorem vilenkinProdLocalCoeff_zero {p : ℕ} [NeZero p] {w : ℕ → ZMod p → ℝ}
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (k : ℕ) :
    vilenkinProdLocalCoeff p w k 0 = 1 := by
  rw [vilenkinProdLocalCoeff_def]
  have hsum : ∑ a : ZMod p, (w k a : ℂ) *
      star (Complex.exp (2 * Real.pi * Complex.I * ((0 * a.val : ℕ) : ℂ) / (p : ℂ))) =
      (p : ℂ) := by
    simp only [zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, star_one, mul_one]
    rw [← Complex.ofReal_sum, hw_sum k, Complex.ofReal_natCast]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [hsum, inv_mul_cancel₀ hp0]

/-- Exact Haar Fourier coefficient of `vilenkinProdDensity p w n` at `vilenkinChar p m` once
`QMC.digitLen p m ≤ n`. -/
theorem integral_vilenkinProdDensity_mul_conj_vilenkinChar {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) {m n : ℕ}
    (hmn : QMC.digitLen p m ≤ n) :
    ∫ g, vilenkinProdDensity p w n g * star (vilenkinChar p m g) ∂(vilenkinHaar p) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, vilenkinProdLocalCoeff p w k (QMC.digit p m k) := by
  let φ : ℕ → ZMod p → ℂ := fun k a ↦
    (w k a : ℂ) *
      star (Complex.exp (2 * Real.pi * Complex.I * ((QMC.digit p m k * a.val : ℕ) : ℂ) /
        (p : ℂ)))
  have hintegrand : (fun g ↦ vilenkinProdDensity p w n g * star (vilenkinChar p m g)) =
      fun g ↦ ∏ k ∈ Finset.range n, φ k (g k) := by
    ext g
    rw [vilenkinProdDensity_def, vilenkinChar_eq_prod_of_le hp hmn g, star_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [φ]
    congr 2
    rw [vilenkinCoordChar_eq_walshRoot_pow, ← pow_mul, mul_comm (g k).val,
      exp_two_pi_I_mul_div_eq_walshRoot_pow]
  rw [hintegrand, integral_prod_vilenkinHaar]
  have hsub : QMC.nonzeroDigitPositions p m ⊆ Finset.range n := fun k hk ↦ by
    rw [QMC.nonzeroDigitPositions_def, Finset.mem_filter] at hk
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hk.1).trans_le hmn)
  have hprod_eq : ∏ k ∈ Finset.range n, ((p : ℂ)⁻¹ * ∑ a : ZMod p, φ k a) =
      ∏ k ∈ Finset.range n, vilenkinProdLocalCoeff p w k (QMC.digit p m k) :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [vilenkinProdLocalCoeff_def]
  rw [hprod_eq]
  refine (Finset.prod_subset hsub fun k _ hknot ↦ ?_).symm
  rw [QMC.mem_nonzeroDigitPositions hp] at hknot
  push Not at hknot
  rw [hknot, vilenkinProdLocalCoeff_zero hw_sum k]

end ProductDensity

section ProductMeasure

private def vilenkinProdApprox {p : ℕ} [NeZero p] (w : ℕ → ZMod p → ℝ) (n : ℕ) :
    StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  ComplexRadon.ofDensity (vilenkinHaar p) (vilenkinProdDensity p w n)
    (integrable_vilenkinProdDensity w n)

private lemma addFourierStieltjes_vilenkinProdApprox {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) {m n : ℕ}
    (hmn : QMC.digitLen p m ≤ n) :
    addFourierStieltjes (vilenkinProdApprox w n) (vilenkinDualChar p m) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, vilenkinProdLocalCoeff p w k (QMC.digit p m k) := by
  rw [addFourierStieltjes_eq_apply_conj, vilenkinProdApprox, ComplexRadon.ofDensity_apply]
  have hfun : (fun g ↦
      (⟨fun x ↦ star (addCharContinuousMap (vilenkinDualChar p m) x),
        (addCharContinuousMap (vilenkinDualChar p m)).continuous.star⟩ :
        C(VilenkinGroup p, ℂ)) g * vilenkinProdDensity p w n g) =
      fun g ↦ vilenkinProdDensity p w n g * star (vilenkinChar p m g) := by
    ext g
    simp only [ContinuousMap.coe_mk]
    rw [mul_comm, addCharContinuousMap_apply, vilenkinDualChar_apply]
  rw [hfun]
  exact integral_vilenkinProdDensity_mul_conj_vilenkinChar hp hw_sum hmn

private lemma existsUnique_vilenkinProdFunctional {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    ∃! μ : StrongDual ℂ C(VilenkinGroup p, ℂ),
      ‖μ‖ ≤ 1 ∧
      (∀ f : C(VilenkinGroup p, ℂ),
        Tendsto (fun n ↦ vilenkinProdApprox w n f) atTop (𝓝 (μ f))) ∧
      (∀ m : ℕ, addFourierStieltjes μ (vilenkinDualChar p m) =
        ∏ k ∈ QMC.nonzeroDigitPositions p m, vilenkinProdLocalCoeff p w k (QMC.digit p m k)) := by
  classical
  have hbound : ∀ n : ℕ, ‖vilenkinProdApprox w n‖ ≤ 1 := fun n ↦
    norm_ofDensity_le_one_of_nonneg (vilenkinHaar p) (vilenkinProdDensity p w n)
      (integrable_vilenkinProdDensity w n) (vilenkinProdDensity_nonneg_im_zero hw_nonneg n)
      (integral_vilenkinProdDensity_eq_one hw_sum n)
  let mOf : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) → ℕ :=
    fun γ ↦ Classical.choose (exists_vilenkinDualChar_eq hp γ)
  let c : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) → ℂ := fun γ ↦
    ∏ k ∈ QMC.nonzeroDigitPositions p (mOf γ),
      vilenkinProdLocalCoeff p w k (QMC.digit p (mOf γ) k)
  have hmOf_spec : ∀ γ, γ = vilenkinDualChar p (mOf γ) :=
    fun γ ↦ Classical.choose_spec (exists_vilenkinDualChar_eq hp γ)
  have hmOf_dual : ∀ m : ℕ, mOf (vilenkinDualChar p m) = m := fun m ↦
    (vilenkinDualChar_injective hp (hmOf_spec (vilenkinDualChar p m))).symm
  have hc_dual : ∀ m : ℕ, c (vilenkinDualChar p m) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, vilenkinProdLocalCoeff p w k (QMC.digit p m k) :=
    fun m ↦ by simp only [c, hmOf_dual m]
  have hchar : ∀ γ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))),
      Tendsto (fun n ↦ addFourierStieltjes (vilenkinProdApprox w n) γ) atTop (𝓝 (c γ)) := by
    intro γ
    rw [hmOf_spec γ, hc_dual (mOf γ)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (QMC.digitLen p (mOf γ))] with n hn
    exact (addFourierStieltjes_vilenkinProdApprox hp hw_sum hn).symm
  obtain ⟨μ, hμ_spec, hμ_uniq⟩ :=
    exists_weakStar_limit_of_tendsto_char (vilenkinProdApprox w) hbound c hchar
  refine ⟨μ, ⟨hμ_spec.1, hμ_spec.2.1, fun m ↦ ?_⟩, fun ν ⟨hν1, hν2, hν3⟩ ↦ ?_⟩
  · rw [hμ_spec.2.2 (vilenkinDualChar p m), hc_dual m]
  · refine hμ_uniq ν ⟨hν1, hν2, fun γ ↦ ?_⟩
    rw [hmOf_spec γ, hν3 (mOf γ), hc_dual (mOf γ)]

/-- Weak-$^*$ limit functional on `C(VilenkinGroup p, ℂ)` of the generalized single-coordinate
product densities `vilenkinProdDensity p w n` (`1 < p`). -/
def vilenkinProdFunctional (p : ℕ) [NeZero p] (hp : 1 < p) (w : ℕ → ZMod p → ℝ)
    (hw_nonneg : ∀ k a, 0 ≤ w k a) (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  Classical.choose (existsUnique_vilenkinProdFunctional hp hw_nonneg hw_sum).exists

/-- Weak-$^*$ convergence of `vilenkinProdDensity p w n * vilenkinHaar p` to
`vilenkinProdFunctional p hp w hw_nonneg hw_sum`. -/
theorem vilenkinProdFunctional_tendsto {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (f : C(VilenkinGroup p, ℂ)) :
    Tendsto (fun n ↦ ∫ g, f g * vilenkinProdDensity p w n g ∂(vilenkinHaar p))
      atTop (𝓝 (vilenkinProdFunctional p hp w hw_nonneg hw_sum f)) :=
  (Classical.choose_spec (existsUnique_vilenkinProdFunctional hp hw_nonneg hw_sum).exists).2.1 f

/-- Uniqueness of the weak-$^*$ limit functional `vilenkinProdFunctional`. -/
theorem eq_vilenkinProdFunctional_of_tendsto {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) {ν : StrongDual ℂ C(VilenkinGroup p, ℂ)}
    (hν : ∀ f : C(VilenkinGroup p, ℂ),
      Tendsto (fun n ↦ ∫ g, f g * vilenkinProdDensity p w n g ∂(vilenkinHaar p))
        atTop (𝓝 (ν f))) :
    ν = vilenkinProdFunctional p hp w hw_nonneg hw_sum := by
  ext f
  exact tendsto_nhds_unique (hν f) (vilenkinProdFunctional_tendsto hp hw_nonneg hw_sum f)

/-- Fourier--Vilenkin--Crestenson coefficients of `vilenkinProdFunctional`. -/
theorem addFourierStieltjes_vilenkinProdFunctional {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (m : ℕ) :
    addFourierStieltjes (vilenkinProdFunctional p hp w hw_nonneg hw_sum)
        (vilenkinDualChar p m) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, vilenkinProdLocalCoeff p w k (QMC.digit p m k) :=
  (Classical.choose_spec (existsUnique_vilenkinProdFunctional hp hw_nonneg hw_sum).exists).2.2 m

private lemma vilenkinProdFunctional_prob_props {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    let μ := vilenkinProdFunctional p hp w hw_nonneg hw_sum
    μ 1 = 1 ∧ ‖μ‖ = 1 ∧
      (∀ f : C(VilenkinGroup p, ℝ), 0 ≤ f →
        0 ≤ (μ (f.realToRCLike ℂ)).re ∧ (μ (f.realToRCLike ℂ)).im = 0) ∧
      IsProbabilityMeasure (ComplexRadon.totalVariationMeasure μ) :=
  weakStar_limit_prob_props (vilenkinHaar p) (vilenkinProdDensity p w)
    (integrable_vilenkinProdDensity w) (vilenkinProdDensity_nonneg_im_zero hw_nonneg)
    (integral_vilenkinProdDensity_eq_one hw_sum) (fun _ ↦ rfl)
    (vilenkinProdFunctional_tendsto hp hw_nonneg hw_sum)

/-- Normalization `μ 1 = 1` for `vilenkinProdFunctional`. -/
@[simp, grind =]
theorem vilenkinProdFunctional_apply_one {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    vilenkinProdFunctional p hp w hw_nonneg hw_sum 1 = 1 :=
  (vilenkinProdFunctional_prob_props hp hw_nonneg hw_sum).1

/-- Total variation norm `‖μ‖ = 1` for `vilenkinProdFunctional`. -/
@[simp, grind =]
theorem norm_vilenkinProdFunctional {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    ‖vilenkinProdFunctional p hp w hw_nonneg hw_sum‖ = 1 :=
  (vilenkinProdFunctional_prob_props hp hw_nonneg hw_sum).2.1

/-- Positivity of `vilenkinProdFunctional` on nonnegative real continuous functions. -/
theorem vilenkinProdFunctional_nonneg {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (f : C(VilenkinGroup p, ℝ)) (hf : 0 ≤ f) :
    0 ≤ (vilenkinProdFunctional p hp w hw_nonneg hw_sum (f.realToRCLike ℂ)).re ∧
      (vilenkinProdFunctional p hp w hw_nonneg hw_sum (f.realToRCLike ℂ)).im = 0 :=
  (vilenkinProdFunctional_prob_props hp hw_nonneg hw_sum).2.2.1 f hf

/-- The total-variation measure of `vilenkinProdFunctional` is a Borel probability measure on
`VilenkinGroup p`. -/
instance isProbabilityMeasure_vilenkinProdMeasure {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    IsProbabilityMeasure
      (ComplexRadon.totalVariationMeasure (vilenkinProdFunctional p hp w hw_nonneg hw_sum)) :=
  (vilenkinProdFunctional_prob_props hp hw_nonneg hw_sum).2.2.2

/-- Integral representation of `vilenkinProdFunctional` against its total-variation probability
measure. -/
theorem vilenkinProdFunctional_apply_eq_integral {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (f : C(VilenkinGroup p, ℂ)) :
    vilenkinProdFunctional p hp w hw_nonneg hw_sum f =
      ∫ g, f g ∂(ComplexRadon.totalVariationMeasure
        (vilenkinProdFunctional p hp w hw_nonneg hw_sum)) :=
  apply_eq_integral_totalVariationMeasure_of_apply_one_eq_one
    (vilenkinProdFunctional_apply_one hp hw_nonneg hw_sum)
    (norm_vilenkinProdFunctional hp hw_nonneg hw_sum).le f

/-- The Borel probability measure on `VilenkinGroup p` representing the generalized
single-coordinate product measure `vilenkinProdFunctional`. -/
@[expose] def vilenkinProdMeasure (p : ℕ) [NeZero p] (hp : 1 < p) (w : ℕ → ZMod p → ℝ)
    (hw_nonneg : ∀ k a, 0 ≤ w k a) (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    ProbabilityMeasure (VilenkinGroup p) :=
  ⟨ComplexRadon.totalVariationMeasure (vilenkinProdFunctional p hp w hw_nonneg hw_sum),
    isProbabilityMeasure_vilenkinProdMeasure hp hw_nonneg hw_sum⟩

theorem vilenkinProdMeasure_def (p : ℕ) [NeZero p] (hp : 1 < p) (w : ℕ → ZMod p → ℝ)
    (hw_nonneg : ∀ k a, 0 ≤ w k a) (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    vilenkinProdMeasure p hp w hw_nonneg hw_sum =
      ⟨ComplexRadon.totalVariationMeasure (vilenkinProdFunctional p hp w hw_nonneg hw_sum),
        isProbabilityMeasure_vilenkinProdMeasure hp hw_nonneg hw_sum⟩ :=
  rfl

@[simp, grind =]
theorem coe_vilenkinProdMeasure {p : ℕ} [NeZero p] (hp : 1 < p) {w : ℕ → ZMod p → ℝ}
    (hw_nonneg : ∀ k a, 0 ≤ w k a) (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) :
    (vilenkinProdMeasure p hp w hw_nonneg hw_sum : Measure (VilenkinGroup p)) =
      ComplexRadon.totalVariationMeasure (vilenkinProdFunctional p hp w hw_nonneg hw_sum) :=
  rfl

/-- Integral form of the Fourier--Vilenkin--Crestenson coefficients of `vilenkinProdMeasure`. -/
theorem integral_conj_vilenkinChar_vilenkinProdMeasure {p : ℕ} [NeZero p] (hp : 1 < p)
    {w : ℕ → ZMod p → ℝ} (hw_nonneg : ∀ k a, 0 ≤ w k a)
    (hw_sum : ∀ k, ∑ a : ZMod p, w k a = p) (m : ℕ) :
    ∫ g, star (vilenkinChar p m g) ∂(vilenkinProdMeasure p hp w hw_nonneg hw_sum :
        Measure (VilenkinGroup p)) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, vilenkinProdLocalCoeff p w k (QMC.digit p m k) := by
  let χstar : C(VilenkinGroup p, ℂ) :=
    ⟨fun g ↦ star (addCharContinuousMap (vilenkinDualChar p m) g),
      (addCharContinuousMap (vilenkinDualChar p m)).continuous.star⟩
  have hχ : (fun g ↦ star (vilenkinChar p m g)) = fun g ↦ χstar g := by
    ext g
    simp [χstar, vilenkinDualChar_apply]
  have h1 : ∫ g, star (vilenkinChar p m g) ∂(vilenkinProdMeasure p hp w hw_nonneg hw_sum :
      Measure (VilenkinGroup p)) =
      vilenkinProdFunctional p hp w hw_nonneg hw_sum χstar := by
    rw [coe_vilenkinProdMeasure, vilenkinProdFunctional_apply_eq_integral hp hw_nonneg hw_sum χstar]
    simp_rw [hχ]
  rw [h1, ← addFourierStieltjes_eq_apply_conj,
    addFourierStieltjes_vilenkinProdFunctional hp hw_nonneg hw_sum m]

end ProductMeasure

/-! ### 2. Complex Riesz--Rademacher Product Measures -/

section RieszRademacher

/-- Single-coordinate Riesz--Rademacher weight
`w_k(x) = 1 + (1/2) * (a_k exp(2πi j_k val(x) / p) + star (a_k exp(2πi j_k val(x) / p)))`. -/
@[expose] def rieszRademacherWeight (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k : ℕ) (x : ZMod p) : ℝ :=
  (1 + (1 / 2 : ℂ) *
    (a k * Complex.exp (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ)) +
      star (a k * Complex.exp
        (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))))).re

theorem rieszRademacherWeight_def (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k : ℕ) (x : ZMod p) :
    rieszRademacherWeight p j a k x =
      (1 + (1 / 2 : ℂ) *
        (a k * Complex.exp (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ)) +
          star (a k * Complex.exp
            (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))))).re :=
  rfl

private lemma one_add_half_add_star_re (z : ℂ) :
    (1 + (1 / 2 : ℂ) * (z + star z)).re = 1 + z.re := by
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re]
  norm_num
  ring

private lemma one_add_half_add_star_im (z : ℂ) :
    (1 + (1 / 2 : ℂ) * (z + star z)).im = 0 := by
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.star_def, Complex.conj_im]
  norm_num

/-- Real-part form `1 + Re(a_k exp(2πi j_k val(x) / p))` of `rieszRademacherWeight`. -/
theorem rieszRademacherWeight_eq_one_add_re (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k : ℕ)
    (x : ZMod p) :
    rieszRademacherWeight p j a k x =
      1 + (a k * Complex.exp
        (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))).re := by
  rw [rieszRademacherWeight_def]
  exact one_add_half_add_star_re _

/-- Coordinate-character evaluation form `1 + Re(a_k χ_k(g)^{j_k})` of `rieszRademacherWeight`. -/
theorem rieszRademacherWeight_eval_coord (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k : ℕ)
    (g : VilenkinGroup p) :
    rieszRademacherWeight p j a k (g k) = 1 + (a k * vilenkinCoordChar p k g ^ j k).re := by
  rw [rieszRademacherWeight_eq_one_add_re, vilenkinCoordChar_eq_walshRoot_pow, ← pow_mul,
    mul_comm (g k).val, exp_two_pi_I_mul_div_eq_walshRoot_pow]

/-- Nonnegativity of `rieszRademacherWeight` when `‖a k‖ ≤ 1`. -/
theorem rieszRademacherWeight_nonneg {p : ℕ} (j : ℕ → ℕ) {a : ℕ → ℂ} {k : ℕ}
    (ha : ‖a k‖ ≤ 1) (x : ZMod p) :
    0 ≤ rieszRademacherWeight p j a k x := by
  rw [rieszRademacherWeight_eq_one_add_re]
  have hexp_norm : ‖Complex.exp
      (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ) =
        ((2 * Real.pi * ((j k * x.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm : ‖a k * Complex.exp
      (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))‖ ≤ 1 := by
    rw [norm_mul, hexp_norm, mul_one]
    exact ha
  have hre : -1 ≤ (a k * Complex.exp
      (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))).re := by
    have habs : |(a k * Complex.exp
        (2 * Real.pi * Complex.I * ((j k * x.val : ℕ) : ℂ) / (p : ℂ))).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans hnorm
    exact (abs_le.mp habs).1
  linarith

private lemma sum_zmod_val_eq_sum_range {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ x : ZMod p, f x.val = ∑ r ∈ Finset.range p, f r := by
  refine Finset.sum_nbij' (fun x : ZMod p ↦ x.val) (fun r : ℕ ↦ (r : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro r _
    exact Finset.mem_univ _
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro r hr
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)
  · intro _ _
    rfl

private lemma sum_walshRoot_mul_zmod {p : ℕ} [NeZero p] (m : ℕ) :
    ∑ x : ZMod p, QMC.walshRoot p ^ (m * x.val) = if p ∣ m then (p : ℂ) else 0 := by
  rw [sum_zmod_val_eq_sum_range (fun r ↦ QMC.walshRoot p ^ (m * r))]
  simp_rw [pow_mul]
  exact QMC.sum_walshRoot_pow (Nat.pos_of_ne_zero (NeZero.ne p))

/-- Sum normalization `∑ x : ZMod p, rieszRademacherWeight p j a k x = p` whenever
`1 ≤ j k ∧ j k < p`. -/
theorem sum_rieszRademacherWeight {p : ℕ} [NeZero p] {j : ℕ → ℕ} (a : ℕ → ℂ) {k : ℕ}
    (hj : 1 ≤ j k ∧ j k < p) :
    ∑ x : ZMod p, rieszRademacherWeight p j a k x = p := by
  simp_rw [rieszRademacherWeight_eq_one_add_re, exp_two_pi_I_mul_div_eq_walshRoot_pow,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hre : ∑ x : ZMod p, (a k * QMC.walshRoot p ^ (j k * x.val)).re =
      (a k * ∑ x : ZMod p, QMC.walshRoot p ^ (j k * x.val)).re := by
    rw [← Complex.re_sum, Finset.mul_sum]
  have hndvd : ¬ p ∣ j k := Nat.not_dvd_of_pos_of_lt hj.1 hj.2
  rw [hre, sum_walshRoot_mul_zmod, ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd),
    mul_zero, Complex.zero_re, add_zero]

/-- Explicit four-branch local Fourier coefficient formula for the complex Riesz--Rademacher
product measure at coordinate `k` and nonzero digit `l`. -/
@[expose] def rieszRademacherLocalCoeff (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k l : ℕ) : ℂ :=
  if (2 * j k) % p = 0 then (if l = j k then ((a k).re : ℂ) else 0)
  else (if l = j k then a k / 2 else 0) + (if (j k + l) % p = 0 then star (a k) / 2 else 0)

theorem rieszRademacherLocalCoeff_def (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k l : ℕ) :
    rieszRademacherLocalCoeff p j a k l =
      if (2 * j k) % p = 0 then (if l = j k then ((a k).re : ℂ) else 0)
      else (if l = j k then a k / 2 else 0) + (if (j k + l) % p = 0 then star (a k) / 2 else 0) :=
  rfl

private lemma ofReal_rieszRademacherWeight (p : ℕ) (j : ℕ → ℕ) (a : ℕ → ℂ) (k : ℕ)
    (x : ZMod p) :
    ((rieszRademacherWeight p j a k x : ℝ) : ℂ) =
      1 + (a k / 2) * QMC.walshRoot p ^ (j k * x.val) +
        (star (a k) / 2) * star (QMC.walshRoot p ^ (j k * x.val)) := by
  let z : ℂ := a k * QMC.walshRoot p ^ (j k * x.val)
  have hz_eq : ((rieszRademacherWeight p j a k x : ℝ) : ℂ) = 1 + (1 / 2 : ℂ) * (z + star z) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, rieszRademacherWeight_eq_one_add_re,
        exp_two_pi_I_mul_div_eq_walshRoot_pow, one_add_half_add_star_re]
    · rw [Complex.ofReal_im, one_add_half_add_star_im]
  rw [hz_eq]
  dsimp only [z]
  rw [star_mul']
  ring

/-- Local Fourier coefficient identity linking `vilenkinProdLocalCoeff` of `rieszRademacherWeight`
to `rieszRademacherLocalCoeff` for nonzero digits `1 ≤ l ∧ l < p`. -/
theorem vilenkinProdLocalCoeff_rieszRademacherWeight {p : ℕ} [NeZero p] {j : ℕ → ℕ}
    (a : ℕ → ℂ) {k l : ℕ} (hj : 1 ≤ j k ∧ j k < p) (hl : 1 ≤ l ∧ l < p) :
    vilenkinProdLocalCoeff p (rieszRademacherWeight p j a) k l =
      rieszRademacherLocalCoeff p j a k l := by
  have hppos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hstar_l : ∀ x : ZMod p,
      star (QMC.walshRoot p ^ (l * x.val)) = QMC.walshRoot p ^ ((p - l) * x.val) := by
    intro x
    rw [pow_mul, star_pow, QMC.star_walshRoot_pow hppos l, Nat.mod_eq_of_lt hl.2,
      ← pow_mul]
  have hsum1 : ∑ x : ZMod p, star (QMC.walshRoot p ^ (l * x.val)) = 0 := by
    simp_rw [hstar_l]
    rw [sum_walshRoot_mul_zmod (p - l),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))]
  have hsum2 : ∑ x : ZMod p, QMC.walshRoot p ^ (j k * x.val) *
      star (QMC.walshRoot p ^ (l * x.val)) =
      if l = j k then (p : ℂ) else 0 := by
    have hterm : ∀ x : ZMod p,
        QMC.walshRoot p ^ (j k * x.val) * star (QMC.walshRoot p ^ (l * x.val)) =
          QMC.walshRoot p ^ ((j k + (p - l)) * x.val) := by
      intro x
      rw [hstar_l, ← pow_add, ← add_mul]
    simp_rw [hterm]
    rw [sum_walshRoot_mul_zmod]
    have hdvd_iff : p ∣ j k + (p - l) ↔ l = j k := by
      constructor
      · rintro ⟨q, hq⟩
        have hpos : 0 < j k + (p - l) := by omega
        have hlt2 : j k + (p - l) < 2 * p := by omega
        have hq1 : q = 1 := by nlinarith
        subst hq1
        omega
      · intro hlj
        subst hlj
        exact ⟨1, by omega⟩
    by_cases hlj : l = j k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdvd_iff.mpr hlj) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlj h)]
    · rw [ite_eq_right_iff.mpr (fun hd ↦ absurd (hdvd_iff.mp hd) hlj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlj)]
  have hsum3 : ∑ x : ZMod p, star (QMC.walshRoot p ^ (j k * x.val)) *
      star (QMC.walshRoot p ^ (l * x.val)) =
      if (j k + l) % p = 0 then (p : ℂ) else 0 := by
    have hterm : ∀ x : ZMod p,
        star (QMC.walshRoot p ^ (j k * x.val)) * star (QMC.walshRoot p ^ (l * x.val)) =
          star (QMC.walshRoot p ^ ((j k + l) * x.val)) := by
      intro x
      rw [← star_mul', ← pow_add, ← add_mul]
    simp_rw [hterm, ← star_sum, sum_walshRoot_mul_zmod, Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> simp
  have hexpand : vilenkinProdLocalCoeff p (rieszRademacherWeight p j a) k l =
      (if l = j k then a k / 2 else 0) +
        (if (j k + l) % p = 0 then star (a k) / 2 else 0) := by
    rw [vilenkinProdLocalCoeff_eq_walshRoot]
    simp_rw [ofReal_rieszRademacherWeight, add_mul, one_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum1, hsum2, hsum3, zero_add]
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    split_ifs <;> simp <;> field_simp [hp0]
  rw [hexpand, rieszRademacherLocalCoeff_def]
  by_cases h2j : (2 * j k) % p = 0
  · have h2j_eq : 2 * j k = p := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2j
      have hpos : 0 < 2 * j k := by omega
      have hlt2 : 2 * j k < 2 * p := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1
      linarith
    have hmod_iff : (j k + l) % p = 0 ↔ l = j k := by
      rw [← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨q, hq⟩
        have hpos : 0 < j k + l := by omega
        have hlt2 : j k + l < 2 * p := by omega
        have hq1 : q = 1 := by nlinarith
        subst hq1
        omega
      · intro hlj
        subst hlj
        exact ⟨1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2j h)]
    by_cases hlj : l = j k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlj h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hmod_iff.mpr hlj) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlj h)]
      apply Complex.ext <;> simp
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlj),
        ite_eq_right_iff.mpr (fun hm ↦ absurd (hmod_iff.mp hm) hlj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlj), add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2j)]

/-- Weak-$^*$ limit functional on `C(VilenkinGroup p, ℂ)` of the complex Riesz--Rademacher
product weights. -/
@[expose] def rieszRademacherFunctional {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    StrongDual ℂ C(VilenkinGroup p, ℂ) :=
  vilenkinProdFunctional p hp (rieszRademacherWeight p j a)
    (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
    (fun k ↦ sum_rieszRademacherWeight a (hj k))

theorem rieszRademacherFunctional_def {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    rieszRademacherFunctional hp hj ha =
      vilenkinProdFunctional p hp (rieszRademacherWeight p j a)
        (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
        (fun k ↦ sum_rieszRademacherWeight a (hj k)) :=
  rfl

/-- Total variation norm `‖ρ‖ = 1` for `rieszRademacherFunctional`. -/
@[simp, grind =]
theorem norm_rieszRademacherFunctional {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    ‖rieszRademacherFunctional hp hj ha‖ = 1 :=
  norm_vilenkinProdFunctional hp (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
    (fun k ↦ sum_rieszRademacherWeight a (hj k))

/-- Normalization `ρ 1 = 1` for `rieszRademacherFunctional`. -/
@[simp, grind =]
theorem rieszRademacherFunctional_apply_one {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    rieszRademacherFunctional hp hj ha 1 = 1 :=
  vilenkinProdFunctional_apply_one hp (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
    (fun k ↦ sum_rieszRademacherWeight a (hj k))

/-- Weak-$^*$ convergence of partial Riesz--Rademacher densities to `rieszRademacherFunctional`. -/
theorem rieszRademacherFunctional_tendsto {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1)
    (f : C(VilenkinGroup p, ℂ)) :
    Tendsto (fun n ↦
        ∫ g, f g * vilenkinProdDensity p (rieszRademacherWeight p j a) n g ∂(vilenkinHaar p))
      atTop (𝓝 (rieszRademacherFunctional hp hj ha f)) :=
  vilenkinProdFunctional_tendsto hp (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
    (fun k ↦ sum_rieszRademacherWeight a (hj k)) f

/-- Exact Fourier--Vilenkin--Crestenson coefficient formula for `rieszRademacherFunctional`. -/
theorem addFourierStieltjes_rieszRademacherFunctional {p : ℕ} [NeZero p] (hp : 1 < p)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (m : ℕ) :
    addFourierStieltjes (rieszRademacherFunctional hp hj ha) (vilenkinDualChar p m) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, rieszRademacherLocalCoeff p j a k (QMC.digit p m k) := by
  rw [rieszRademacherFunctional_def, addFourierStieltjes_vilenkinProdFunctional]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : QMC.digit p m k ≠ 0 := (QMC.mem_nonzeroDigitPositions hp).mp hk
  have hlt : QMC.digit p m k < p := QMC.digit_lt (by omega) m k
  exact vilenkinProdLocalCoeff_rieszRademacherWeight a (hj k) ⟨Nat.pos_of_ne_zero hne, hlt⟩

/-- The Borel probability measure on `VilenkinGroup p` representing the complex Riesz--Rademacher
product functional `rieszRademacherFunctional`. -/
@[expose] def rieszRademacherMeasure {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    ProbabilityMeasure (VilenkinGroup p) :=
  vilenkinProdMeasure p hp (rieszRademacherWeight p j a)
    (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
    (fun k ↦ sum_rieszRademacherWeight a (hj k))

theorem rieszRademacherMeasure_def {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    rieszRademacherMeasure hp hj ha =
      vilenkinProdMeasure p hp (rieszRademacherWeight p j a)
        (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
        (fun k ↦ sum_rieszRademacherWeight a (hj k)) :=
  rfl

@[simp, grind =]
theorem coe_rieszRademacherMeasure {p : ℕ} [NeZero p] (hp : 1 < p) {j : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) :
    (rieszRademacherMeasure hp hj ha : Measure (VilenkinGroup p)) =
      ComplexRadon.totalVariationMeasure (rieszRademacherFunctional hp hj ha) :=
  rfl

/-- Integral representation of `rieszRademacherFunctional` against `rieszRademacherMeasure`. -/
theorem rieszRademacherFunctional_apply_eq_integral {p : ℕ} [NeZero p] (hp : 1 < p)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1)
    (f : C(VilenkinGroup p, ℂ)) :
    rieszRademacherFunctional hp hj ha f =
      ∫ g, f g ∂(rieszRademacherMeasure hp hj ha : Measure (VilenkinGroup p)) :=
  vilenkinProdFunctional_apply_eq_integral hp (fun k x ↦ rieszRademacherWeight_nonneg j (ha k) x)
    (fun k ↦ sum_rieszRademacherWeight a (hj k)) f

/-- Integral form of the Fourier--Vilenkin--Crestenson coefficients of `rieszRademacherMeasure`. -/
theorem integral_conj_vilenkinChar_rieszRademacherMeasure {p : ℕ} [NeZero p] (hp : 1 < p)
    {j : ℕ → ℕ} (hj : ∀ k, 1 ≤ j k ∧ j k < p) {a : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) (m : ℕ) :
    ∫ g, star (vilenkinChar p m g) ∂(rieszRademacherMeasure hp hj ha :
        Measure (VilenkinGroup p)) =
      ∏ k ∈ QMC.nonzeroDigitPositions p m, rieszRademacherLocalCoeff p j a k (QMC.digit p m k) := by
  rw [rieszRademacherMeasure_def, integral_conj_vilenkinChar_vilenkinProdMeasure]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : QMC.digit p m k ≠ 0 := (QMC.mem_nonzeroDigitPositions hp).mp hk
  have hlt : QMC.digit p m k < p := QMC.digit_lt (by omega) m k
  exact vilenkinProdLocalCoeff_rieszRademacherWeight a (hj k) ⟨Nat.pos_of_ne_zero hne, hlt⟩

end RieszRademacher

/-! ### 3. Non-Vacuity Witness on `VilenkinGroup 3` -/

section Witness

private lemma nonzeroDigitPositions_of_pos_lt {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) :
    QMC.nonzeroDigitPositions p m = {0} := by
  have hlen : QMC.digitLen p m = 1 := by
    rw [QMC.digitLen_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
      Nat.log_eq_zero_iff.mpr (Or.inl hmp)]
  rw [QMC.nonzeroDigitPositions_def, hlen, Finset.range_one]
  ext k
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun hk ↦ hk.1
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rw [QMC.digit_def, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hmp]
    omega

private lemma nonzeroDigitPositions_two_digits {p m : ℕ} (hp : 1 < p) (hlo : p ≤ m)
    (hhi : m < p ^ 2) (hd0 : m % p ≠ 0) :
    QMC.nonzeroDigitPositions p m = {0, 1} := by
  have hlog : Nat.log p m = 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hlo) (by simpa using hhi)
  have hlen : QMC.digitLen p m = 2 := by
    rw [QMC.digitLen_def, ite_eq_right_iff.mpr (fun h ↦ by omega), hlog]
  rw [QMC.nonzeroDigitPositions_def, hlen]
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, _⟩; omega
  · rintro (rfl | rfl)
    · refine ⟨by decide, ?_⟩
      simpa [QMC.digit_def] using hd0
    · refine ⟨by decide, ?_⟩
      have hq0 : 0 < m / p := Nat.div_pos hlo (by omega)
      have hqp : m / p < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [sq] using hhi)
      rw [QMC.digit_def, pow_one, Nat.mod_eq_of_lt hqp]
      omega

/-- Positive non-vacuity witness on `VilenkinGroup 3` with `j = fun _ ↦ 1` and
`a = fun _ ↦ Complex.I`, verifying unit norm, probability total mass, and explicit complex
conjugate-asymmetric Fourier--Vilenkin--Crestenson coefficients at `m = 0, 1, 2, 4, 5`. -/
theorem rieszRademacherMeasure_witness_three :
    let hp : 1 < (3 : ℕ) := by decide
    let j : ℕ → ℕ := fun _ ↦ 1
    let hj : ∀ k, 1 ≤ j k ∧ j k < 3 := fun _ ↦ ⟨le_rfl, by decide⟩
    let a : ℕ → ℂ := fun _ ↦ Complex.I
    let ha : ∀ k, ‖a k‖ ≤ 1 := fun _ ↦ by simp [a]
    let μ := rieszRademacherFunctional hp hj ha
    let ρ := rieszRademacherMeasure hp hj ha
    ‖μ‖ = 1 ∧ μ 1 = 1 ∧ (ρ : Measure (VilenkinGroup 3)) Set.univ = 1 ∧
      addFourierStieltjes μ (vilenkinDualChar 3 0) = 1 ∧
      addFourierStieltjes μ (vilenkinDualChar 3 1) = Complex.I / 2 ∧
      addFourierStieltjes μ (vilenkinDualChar 3 2) = -Complex.I / 2 ∧
      addFourierStieltjes μ (vilenkinDualChar 3 4) = (-1 : ℂ) / 4 ∧
      addFourierStieltjes μ (vilenkinDualChar 3 5) = (1 : ℂ) / 4 := by
  intro hp j hj a ha μ ρ
  have hc1 : ∀ k, rieszRademacherLocalCoeff 3 j a k 1 = Complex.I / 2 := fun k ↦ by
    rw [rieszRademacherLocalCoeff_def]
    simp [j, a]
  have hc2 : ∀ k, rieszRademacherLocalCoeff 3 j a k 2 = -Complex.I / 2 := fun k ↦ by
    rw [rieszRademacherLocalCoeff_def]
    simp [j, a]
  refine ⟨norm_rieszRademacherFunctional hp hj ha,
    rieszRademacherFunctional_apply_one hp hj ha, measure_univ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [addFourierStieltjes_rieszRademacherFunctional]
    simp
  · rw [addFourierStieltjes_rieszRademacherFunctional,
      nonzeroDigitPositions_of_pos_lt (by decide : 0 < 1) (by decide : 1 < 3),
      Finset.prod_singleton]
    have hd : QMC.digit 3 1 0 = 1 := by simp [QMC.digit_def]
    rw [hd, hc1]
  · rw [addFourierStieltjes_rieszRademacherFunctional,
      nonzeroDigitPositions_of_pos_lt (by decide : 0 < 2) (by decide : 2 < 3),
      Finset.prod_singleton]
    have hd : QMC.digit 3 2 0 = 2 := by simp [QMC.digit_def]
    rw [hd, hc2]
  · rw [addFourierStieltjes_rieszRademacherFunctional,
      nonzeroDigitPositions_two_digits hp (by decide) (by decide) (by decide),
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    have hd0 : QMC.digit 3 4 0 = 1 := by simp [QMC.digit_def]
    have hd1 : QMC.digit 3 4 1 = 1 := by simp [QMC.digit_def]
    rw [hd0, hd1, hc1, hc1]
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (Complex.I / 2) * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      _ = (-1 : ℂ) / 4 := by rw [hi]
  · rw [addFourierStieltjes_rieszRademacherFunctional,
      nonzeroDigitPositions_two_digits hp (by decide) (by decide) (by decide),
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    have hd0 : QMC.digit 3 5 0 = 2 := by simp [QMC.digit_def]
    have hd1 : QMC.digit 3 5 1 = 1 := by simp [QMC.digit_def]
    rw [hd0, hd1, hc2, hc1]
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (-Complex.I / 2) * (Complex.I / 2) = -(Complex.I * Complex.I) / 4 := by ring
      _ = (1 : ℂ) / 4 := by rw [hi]; ring

/-- Positive non-vacuity witness on `VilenkinGroup 2` with `j = fun _ ↦ 1` and
`a = fun _ ↦ (1 : ℂ) / 2 + Complex.I / 2`, exercising the self-conjugate `(2 * j k) % p = 0`
branch of `rieszRademacherLocalCoeff` where only `Re(a k)` contributes. -/
theorem rieszRademacherMeasure_witness_two :
    let hp : 1 < (2 : ℕ) := by decide
    let j : ℕ → ℕ := fun _ ↦ 1
    let hj : ∀ k, 1 ≤ j k ∧ j k < 2 := fun _ ↦ ⟨le_rfl, by decide⟩
    let a : ℕ → ℂ := fun _ ↦ (1 : ℂ) / 2 + Complex.I / 2
    let ha : ∀ k, ‖a k‖ ≤ 1 := fun _ ↦ by
      have hre : (a 0).re = 1 / 2 := by simp [a]
      have him : (a 0).im = 1 / 2 := by simp [a]
      have hsq : ‖a 0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        norm_num
      nlinarith [norm_nonneg (a 0)]
    let μ := rieszRademacherFunctional hp hj ha
    ‖μ‖ = 1 ∧ μ 1 = 1 ∧
      addFourierStieltjes μ (vilenkinDualChar 2 1) = (1 : ℂ) / 2 := by
  intro hp j hj a ha μ
  refine ⟨norm_rieszRademacherFunctional hp hj ha,
    rieszRademacherFunctional_apply_one hp hj ha, ?_⟩
  rw [addFourierStieltjes_rieszRademacherFunctional,
    nonzeroDigitPositions_of_pos_lt (by decide : 0 < 1) (by decide : 1 < 2),
    Finset.prod_singleton]
  have hd : QMC.digit 2 1 0 = 1 := by simp [QMC.digit_def]
  rw [hd, rieszRademacherLocalCoeff_def]
  simp [j, a]

end Witness

end MeasureTheory
