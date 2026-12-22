module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Periodic Mixed Sobolev Spaces and Second-Difference Bounds

This module defines periodic Sobolev spaces of dominating mixed smoothness `H^s_mix(𝕋^d)` on the
canonical `d`-dimensional unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with normalized
Haar probability measure `volume`, proves their norm equivalence with the periodic mixed Besov
spaces `S^s_{2,2} B(𝕋^d)` from `PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic`, establishes
the continuous embedding `H^s_mix(𝕋^d) ↪ C(𝕋^d)` for `s > 1 / 2`, and proves the aliased multiplier
estimate and the `H^2_mix` periodic second-difference (Faber–Schauder) `L²` bound.

## Main definitions

- `UnitAddTorus.mixedSobolevWeight`, `UnitAddTorus.mixedSobolevENorm`,
  `UnitAddTorus.MemMixedSobolev`, `UnitAddTorus.mixedSobolevUnitBall`: mixed Sobolev Fourier
  weight `w_s(k) = ∏ i, (1 + k_i ^ 2) ^ s`, extended-valued `H^s_mix(𝕋^d)` norm, membership
  predicate, and continuous unit ball.
- `UnitAddTorus.faberGridSize`, `UnitAddTorus.mixedFaberGridBox`,
  `UnitAddTorus.univarFaberDiffSymbol`, `UnitAddTorus.mixedSecondDiffCoeff`: dyadic grid box,
  univariate periodic second-difference Fourier symbol
  `μ_j(m) = -(1 / 2) * (e_m(2^{-(j + 1)}) - 1) ^ 2`, and tensorized second-difference functional
  `d_{j, k}(f)`.

## Main theorems

- `UnitAddTorus.mixedBesovENorm_two_two_le_mixedSobolevENorm`,
  `UnitAddTorus.mixedSobolevENorm_le_mixedBesovENorm_two_two`,
  `UnitAddTorus.memMixedSobolev_iff_memMixedBesov_two_two`: norm equivalence
  `H^s_mix(𝕋^d) ≍ S^s_{2,2} B(𝕋^d)` for all `s : ℝ` and every dyadic decomposition of unity `φ`.
- `UnitAddTorus.hasSum_mFourier_of_memMixedSobolev`,
  `UnitAddTorus.mixedSobolev_continuous_embedding`: absolute Fourier convergence and the continuous
  embedding `H^s_mix(𝕋^d) ↪ C(𝕋^d)` for `s > 1 / 2`.
- `UnitAddTorus.sum_aliased_multiplier_sq_le`, `UnitAddTorus.tsum_univarFaberDiffSymbol_div_le`,
  `UnitAddTorus.mixedSobolev_two_secondDiff_l2_bound`,
  `UnitAddTorus.mixedSobolev_two_secondDiff_l2_sqrt_bound`: aliased multiplier bound and `H^2_mix`
  second-difference `L²` estimates.
- `UnitAddTorus.memMixedSobolev_const`, `UnitAddTorus.memMixedSobolev_of_smooth`,
  `UnitAddTorus.not_memMixedSobolev_lacunaryCosine`: positive and negative membership witnesses.

## References

* Bernd Käßemodel, Tino Ullrich, *Quantum integration in Besov spaces with mixed smoothness*,
  arXiv:2610.17204 (2026) (source licensed under CC BY 4.0).
-/

open scoped BigOperators ENNReal Real ComplexConjugate
open MeasureTheory Filter Topology AddCircle UnitAddTorus

namespace UnitAddTorus

public section

variable {d : ℕ}

/-! ### Auxiliary Infinite-Sum and Harmonic-Analysis Helpers -/

private theorem tsum_pi_prod_ennreal {ι : Type*} :
    ∀ (d : ℕ) (a : Fin d → ι → ℝ≥0∞),
      (∑' x : Fin d → ι, ∏ i : Fin d, a i (x i)) = ∏ i : Fin d, ∑' y : ι, a i y
  | 0, _ => by simp [tsum_fintype]
  | d + 1, a => by
      let e : (ι × (Fin d → ι)) ≃ (Fin (d + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
      rw [← e.tsum_eq]
      have hbody (p : ι × (Fin d → ι)) :
          (∏ i : Fin (d + 1), a i (e p i)) = a 0 p.1 * ∏ i : Fin d, a i.succ (p.2 i) := by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hbody, tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_pi_prod_ennreal d (fun i ↦ a i.succ), Fin.prod_univ_succ]

private theorem tsum_pi_prod_real {ι : Type*} :
    ∀ (d : ℕ) (a : Fin d → ι → ℝ), (∀ i y, 0 ≤ a i y) → (∀ i, Summable (a i)) →
      Summable (fun x : Fin d → ι ↦ ∏ i : Fin d, a i (x i)) ∧
        (∑' x : Fin d → ι, ∏ i : Fin d, a i (x i)) = ∏ i : Fin d, ∑' y : ι, a i y
  | 0, _, _, _ => ⟨hasSum_fintype _ |>.summable, by simp [tsum_fintype]⟩
  | d + 1, a, hnn, hsum => by
      have ih := tsum_pi_prod_real d (fun i ↦ a i.succ) (fun i ↦ hnn i.succ) (fun i ↦ hsum i.succ)
      let e : (ι × (Fin d → ι)) ≃ (Fin (d + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
      have hprod_sum : Summable (fun p : ι × (Fin d → ι) ↦
          a 0 p.1 * ∏ i : Fin d, a i.succ (p.2 i)) :=
        (hsum 0).mul_of_nonneg ih.1 (hnn 0) (fun z ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (z i))
      have hbody (p : ι × (Fin d → ι)) :
          (∏ i : Fin (d + 1), a i (e p i)) = a 0 p.1 * ∏ i : Fin d, a i.succ (p.2 i) := by
        rw [Fin.prod_univ_succ]; rfl
      refine ⟨(e.summable_iff).1 (hprod_sum.congr fun p ↦ (hbody p).symm), ?_⟩
      rw [← e.tsum_eq]; simp_rw [hbody]
      rw [hprod_sum.tsum_prod' (fun y ↦ ih.1.mul_left (a 0 y))]
      simp_rw [tsum_mul_left, tsum_mul_right, ih.2, Fin.prod_univ_succ]

private theorem tsum_cauchy_schwarz_of_nonneg {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {u v : α → ℝ} (hu : ∀ a, 0 ≤ u a)
    (hv : ∀ a, 0 ≤ v a) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑' a, ENNReal.ofReal (u a ^ 2) ≤ ENNReal.ofReal A)
    (h2 : ∑' a, ENNReal.ofReal (v a ^ 2) ≤ ENNReal.ofReal B) :
    Summable (fun a ↦ u a * v a) ∧ (∑' a, u a * v a) ^ 2 ≤ A * B := by
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count
    (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2)
    (measurable_of_countable fun a ↦ ENNReal.ofReal (u a)).aemeasurable
    (measurable_of_countable fun a ↦ ENNReal.ofReal (v a)).aemeasurable
  simp_rw [lintegral_count] at hhold
  have hsq : (∑' a, ENNReal.ofReal (u a * v a)) ^ (2 : ℝ) ≤ ENNReal.ofReal (A * B) := by
    have hmul : ∀ a, ENNReal.ofReal (u a * v a) = ENNReal.ofReal (u a) * ENNReal.ofReal (v a) :=
      fun a ↦ ENNReal.ofReal_mul (hu a)
    have h1' : ∑' a, ENNReal.ofReal (u a) ^ (2 : ℝ) ≤ ENNReal.ofReal A :=
      (le_of_eq (tsum_congr fun a ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (hu a) (by norm_num), Real.rpow_two])).trans h1
    have h2' : ∑' a, ENNReal.ofReal (v a) ^ (2 : ℝ) ≤ ENNReal.ofReal B :=
      (le_of_eq (tsum_congr fun a ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (hv a) (by norm_num), Real.rpow_two])).trans h2
    calc (∑' a, ENNReal.ofReal (u a * v a)) ^ (2 : ℝ)
        = (∑' a, ENNReal.ofReal (u a) * ENNReal.ofReal (v a)) ^ (2 : ℝ) := by simp_rw [hmul]
      _ ≤ ((∑' a, ENNReal.ofReal (u a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑' a, ENNReal.ofReal (v a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hhold (by norm_num)
      _ = (∑' a, ENNReal.ofReal (u a) ^ (2 : ℝ)) * (∑' a, ENNReal.ofReal (v a) ^ (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal B := mul_le_mul' h1' h2'
      _ = ENNReal.ofReal (A * B) := (ENNReal.ofReal_mul hA).symm
  have hfin : ∑' a, ENNReal.ofReal (u a * v a) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsq
    exact ENNReal.ofReal_lt_top.not_ge hsq
  have hsum : Summable (fun a ↦ u a * v a) :=
    ENNReal.summable_toReal hfin |>.congr fun a ↦ ENNReal.toReal_ofReal (mul_nonneg (hu a) (hv a))
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB),
    ENNReal.ofReal_pow (tsum_nonneg fun a ↦ mul_nonneg (hu a) (hv a)), ← ENNReal.rpow_two,
    ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (hu a) (hv a)) hsum]
  exact hsq

private theorem norm_fourier_eq_one (m : ℤ) (t : UnitAddCircle) :
    ‖AddCircle.fourier m t‖ = 1 := by
  rw [AddCircle.fourier_apply, Circle.norm_coe]

private theorem norm_mFourier_eq_one (m : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier m x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ norm_fourier_eq_one (m i) (x i)

private theorem fourier_add_arg (m : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier m (x + y) = AddCircle.fourier m x * AddCircle.fourier m y := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_add,
    toCircle_add, Circle.coe_mul]

private theorem fourier_int_mul_div_self {N : ℕ} (hN : 1 ≤ N) (r q : ℤ) (k : ℕ) :
    AddCircle.fourier (r + (N : ℤ) * q) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) =
      AddCircle.fourier r (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) := by
  rw [AddCircle.fourier_add, mul_eq_left₀ (fun h0 ↦ by
    have := norm_fourier_eq_one r (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)
    rw [h0, norm_zero] at this; norm_num at this), AddCircle.fourier_coe_apply]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : 2 * ↑Real.pi * Complex.I * ↑((N : ℤ) * q) * ↑((k : ℝ) / (N : ℝ)) / (1 : ℝ) =
      ↑(q * (k : ℤ)) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hN0]
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

private theorem sum_fourier_div_eq {N : ℕ} (hN : 1 ≤ N) {r₁ r₂ : ℕ} (hr₁ : r₁ < N) (hr₂ : r₂ < N) :
    ∑ k ∈ Finset.range N,
      AddCircle.fourier (r₁ : ℤ) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) *
        conj (AddCircle.fourier (r₂ : ℤ) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) =
      if r₁ = r₂ then (N : ℂ) else 0 := by
  let ω : ℂ := AddCircle.fourier ((r₁ : ℤ) - (r₂ : ℤ)) (((1 : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)
  have hω_exp : ω = Complex.exp (2 * ↑Real.pi * Complex.I * ↑((r₁ : ℤ) - (r₂ : ℤ)) *
      ↑((1 : ℝ) / (N : ℝ)) / ↑(1 : ℝ)) := AddCircle.fourier_coe_apply
  have hterm (k : ℕ) :
      AddCircle.fourier (r₁ : ℤ) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) *
        conj (AddCircle.fourier (r₂ : ℤ) (((k : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) = ω ^ k := by
    rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add, ← sub_eq_add_neg,
      AddCircle.fourier_coe_apply, hω_exp, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  by_cases heq : r₁ = r₂
  · subst heq; have hω : ω = 1 := by simp [ω]
    simp [hω]
  · rw [ite_eq_right heq]
    have hω_ne : ω ≠ 1 := by
      intro h1; rw [hω_exp, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : (((r₁ : ℤ) - (r₂ : ℤ) : ℝ) / (N : ℝ)) = (m : ℝ) := by
        have hpiI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hm' : (((r₁ : ℤ) - (r₂ : ℤ) : ℂ) / (N : ℂ)) * (2 * ↑Real.pi * Complex.I) =
            (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by convert hm using 1; push_cast; ring
        exact_mod_cast mul_right_cancel₀ hpiI hm'
      have hdiv : ((r₁ : ℤ) - (r₂ : ℤ) : ℝ) = (m : ℝ) * (N : ℝ) := by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0] at hre; linarith
      have hint : (r₁ : ℤ) - (r₂ : ℤ) = m * (N : ℤ) := by exact_mod_cast hdiv
      have habs : |(r₁ : ℤ) - (r₂ : ℤ)| < (N : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      rw [hint, abs_mul, abs_of_pos (by omega : (0 : ℤ) < N)] at habs
      have hm0 : m = 0 := by nlinarith [abs_nonneg m]
      rw [hm0, zero_mul] at hint; omega
    have hω_pow : ω ^ N = 1 := by
      rw [hω_exp, ← Complex.exp_natCast_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : (N : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((r₁ : ℤ) - (r₂ : ℤ)) *
          ↑((1 : ℝ) / (N : ℝ)) / ↑(1 : ℝ)) =
          ↑((r₁ : ℤ) - (r₂ : ℤ)) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hN0]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]

private theorem discrete_parseval {d : ℕ} (N : Fin d → ℕ) (hN : ∀ i, 1 ≤ N i)
    (A : (Fin d → ℕ) → ℂ) :
    let R : Finset (Fin d → ℕ) := Fintype.piFinset fun i ↦ Finset.range (N i)
    ∑ k ∈ R, ‖∑ r ∈ R, A r * ∏ i : Fin d,
        AddCircle.fourier (r i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)‖ ^ 2 =
      (∏ i : Fin d, (N i : ℝ)) * ∑ r ∈ R, ‖A r‖ ^ 2 := by
  intro R
  have hC : ((∑ k ∈ R, ‖∑ r ∈ R, A r * ∏ i : Fin d,
        AddCircle.fourier (r i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)‖ ^ 2 : ℝ) : ℂ) =
      (((∏ i : Fin d, (N i : ℝ)) * ∑ r ∈ R, ‖A r‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hsq (k : Fin d → ℕ) :
        ((‖∑ r ∈ R, A r * ∏ i : Fin d,
            AddCircle.fourier (r i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)‖ : ℂ) ^ 2) =
          ∑ r₁ ∈ R, ∑ r₂ ∈ R, A r₁ * conj (A r₂) * ∏ i : Fin d,
            (AddCircle.fourier (r₁ i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) *
              conj (AddCircle.fourier (r₂ i : ℤ)
                (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle))) := by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [map_mul, map_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hinner (r₁ : Fin d → ℕ) (hr₁ : r₁ ∈ R) (r₂ : Fin d → ℕ) (hr₂ : r₂ ∈ R) :
        ∑ k ∈ R, A r₁ * conj (A r₂) * ∏ i : Fin d,
          (AddCircle.fourier (r₁ i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) *
            conj (AddCircle.fourier (r₂ i : ℤ)
              (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle))) =
          if r₁ = r₂ then (∏ i : Fin d, (N i : ℂ)) * ((‖A r₁‖ : ℂ) ^ 2) else 0 := by
      rw [← Finset.mul_sum]
      have hps := (Finset.prod_univ_sum (t := fun i ↦ Finset.range (N i)) (f := fun i k ↦
        AddCircle.fourier (r₁ i : ℤ) (((k : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) *
          conj (AddCircle.fourier (r₂ i : ℤ)
            (((k : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)))).symm
      rw [show R = Fintype.piFinset (fun i ↦ Finset.range (N i)) from rfl, hps]
      have hfactor : ∏ i : Fin d, ∑ k ∈ Finset.range (N i),
          AddCircle.fourier (r₁ i : ℤ) (((k : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) *
            conj (AddCircle.fourier (r₂ i : ℤ) (((k : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)) =
          ∏ i : Fin d, (if r₁ i = r₂ i then (N i : ℂ) else 0) :=
        Finset.prod_congr rfl fun i _ ↦ sum_fourier_div_eq (hN i)
          (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr₁) i))
          (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr₂) i))
      rw [hfactor]
      by_cases heq : r₁ = r₂
      · subst heq; simp only [↓reduceIte, Complex.mul_conj']; ring
      · rw [ite_eq_right heq]
        obtain ⟨i, hi⟩ : ∃ i, r₁ i ≠ r₂ i := Function.ne_iff.1 heq
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
    calc ∑ r₁ ∈ R, ∑ r₂ ∈ R, ∑ k ∈ R, A r₁ * conj (A r₂) * ∏ i : Fin d,
            (AddCircle.fourier (r₁ i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) *
              conj (AddCircle.fourier (r₂ i : ℤ)
                (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)))
        = ∑ r₁ ∈ R, ∑ r₂ ∈ R,
            if r₁ = r₂ then (∏ i : Fin d, (N i : ℂ)) * ((‖A r₁‖ : ℂ) ^ 2) else 0 :=
          Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦
            hinner r₁ hr₁ r₂ hr₂
      _ = ∑ r₁ ∈ R, (∏ i : Fin d, (N i : ℂ)) * ((‖A r₁‖ : ℂ) ^ 2) :=
          Finset.sum_congr rfl fun r₁ hr₁ ↦ by simp only [Finset.sum_ite_eq, hr₁, ↓reduceIte]
      _ = (∏ i : Fin d, (N i : ℂ)) * ∑ r₁ ∈ R, ((‖A r₁‖ : ℂ) ^ 2) := (Finset.mul_sum _ _ _).symm
  exact_mod_cast hC

/-! ### Periodic Mixed Sobolev Spaces `H^s_mix(𝕋^d)` -/

section MixedSobolevSpace

/-- Mixed Sobolev Fourier weight `w_s(k) = ∏ i, (1 + k_i ^ 2) ^ s` for `s : ℝ` and
`k : Fin d → ℤ`. -/
noncomputable def mixedSobolevWeight (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ^ s

/-- Definitional unfolding of `mixedSobolevWeight`. -/
theorem mixedSobolevWeight_def (s : ℝ) (k : Fin d → ℤ) :
    mixedSobolevWeight s k = ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ^ s := by rfl

/-- Positivity of `mixedSobolevWeight s k`. -/
theorem mixedSobolevWeight_pos (s : ℝ) (k : Fin d → ℤ) : 0 < mixedSobolevWeight s k :=
  Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) s

/-- Nonnegativity of `mixedSobolevWeight s k`. -/
theorem mixedSobolevWeight_nonneg (s : ℝ) (k : Fin d → ℤ) : 0 ≤ mixedSobolevWeight s k :=
  (mixedSobolevWeight_pos s k).le

/-- The mixed Sobolev weight at the zero frequency is `1`. -/
@[simp]
theorem mixedSobolevWeight_zero_freq (s : ℝ) : mixedSobolevWeight s (0 : Fin d → ℤ) = 1 := by
  simp [mixedSobolevWeight_def]

/-- The mixed Sobolev weight at smoothness `0` is `1`. -/
@[simp]
theorem mixedSobolevWeight_zero_smooth (k : Fin d → ℤ) : mixedSobolevWeight 0 k = 1 := by
  simp [mixedSobolevWeight_def]

/-- Monotonicity of `mixedSobolevWeight s k` in the smoothness parameter `s`. -/
theorem mixedSobolevWeight_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (k : Fin d → ℤ) :
    mixedSobolevWeight s₁ k ≤ mixedSobolevWeight s₂ k :=
  Finset.prod_le_prod₀ (g := fun i ↦ (1 + (k i : ℝ) ^ 2) ^ s₂)
    (fun i _ ↦ Real.rpow_nonneg (by positivity) s₁) fun i _ ↦
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (k i : ℝ)]) hs

/-- Extended-valued periodic mixed Sobolev norm
`‖f‖_{H^s_mix(𝕋^d)} = (∑' k, w_s(k) * ‖f̂(k)‖²) ^ (1 / 2) ∈ [0, ∞]`. -/
noncomputable def mixedSobolevENorm (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) : ℝ≥0∞ :=
  (∑' k : Fin d → ℤ,
    ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2)) ^
      (1 / 2 : ℝ)

/-- Definitional unfolding of `mixedSobolevENorm`. -/
theorem mixedSobolevENorm_def (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedSobolevENorm s f =
      (∑' k : Fin d → ℤ,
        ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2)) ^
          (1 / 2 : ℝ) := by rfl

/-- Squared periodic mixed Sobolev norm as an `ℝ≥0∞` Fourier series. -/
theorem mixedSobolevENorm_sq (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    (mixedSobolevENorm s f) ^ (2 : ℝ) =
      ∑' k : Fin d → ℤ,
        ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2) := by
  rw [mixedSobolevENorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one]

/-- Membership predicate `f ∈ H^s_mix(𝕋^d)`: `f ∈ L¹(𝕋^d)` with finite `H^s_mix` norm. -/
def MemMixedSobolev (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable f volume ∧ mixedSobolevENorm s f ≠ ⊤

/-- Characterization of `MemMixedSobolev`. -/
@[simp, grind =]
theorem memMixedSobolev_iff (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    MemMixedSobolev s f ↔ Integrable f volume ∧ mixedSobolevENorm s f ≠ ⊤ := by rfl

/-- The continuous unit ball `{f ∈ C(𝕋^d) : ‖f‖_{H^s_mix} ≤ 1}` of `H^s_mix(𝕋^d)`. -/
def mixedSobolevUnitBall (s : ℝ) : Set (UnitAddTorus (Fin d) → ℝ) :=
  {f | Continuous f ∧ mixedSobolevENorm s f ≤ 1}

/-- Membership characterization for `mixedSobolevUnitBall`. -/
@[simp, grind =]
theorem mem_mixedSobolevUnitBall_iff (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    f ∈ mixedSobolevUnitBall s ↔ Continuous f ∧ mixedSobolevENorm s f ≤ 1 := by rfl

/-- The mixed Sobolev norm of the zero function is `0`. -/
@[simp]
theorem mixedSobolevENorm_zero (s : ℝ) :
    mixedSobolevENorm s (0 : UnitAddTorus (Fin d) → ℝ) = 0 := by
  rw [mixedSobolevENorm_def]
  have hterm (k : Fin d → ℤ) :
      ENNReal.ofReal (mixedSobolevWeight s k *
        ‖mFourierCoeff (fun x : UnitAddTorus (Fin d) ↦ ((0 : UnitAddTorus (Fin d) → ℝ) x : ℂ))
          k‖ ^ 2) = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
  simp_rw [hterm, tsum_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Positive homogeneity of `mixedSobolevENorm`. -/
theorem mixedSobolevENorm_smul (s : ℝ) (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedSobolevENorm s (c • f) = ENNReal.ofReal |c| * mixedSobolevENorm s f := by
  rw [mixedSobolevENorm_def, mixedSobolevENorm_def]
  have hfun : (fun x : UnitAddTorus (Fin d) ↦ ((c • f) x : ℂ)) =
      (c : ℂ) • (fun x ↦ (f x : ℂ)) := by ext x; simp
  have hterm (k : Fin d → ℤ) :
      ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff (fun x ↦ ((c • f) x : ℂ)) k‖ ^ 2) =
        ENNReal.ofReal (|c| ^ 2) *
          ENNReal.ofReal (mixedSobolevWeight s k * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2) := by
    rw [hfun, mFourierCoeff_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← mul_assoc, mul_comm (mixedSobolevWeight s k), mul_assoc,
      ENNReal.ofReal_mul (sq_nonneg |c|)]
  simp_rw [hterm, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_pow (abs_nonneg c), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

/-- Monotonicity of `mixedSobolevENorm` in the smoothness parameter `s`. -/
theorem mixedSobolevENorm_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedSobolevENorm s₁ f ≤ mixedSobolevENorm s₂ f := by
  rw [mixedSobolevENorm_def, mixedSobolevENorm_def]
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mixedSobolevWeight_mono hs k) (sq_nonneg _)

/-- Triangle inequality for `mixedSobolevENorm` on `L¹(𝕋^d)`. -/
theorem mixedSobolevENorm_add_le (s : ℝ) {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    mixedSobolevENorm s (f + g) ≤ mixedSobolevENorm s f + mixedSobolevENorm s g := by
  have hnorm_eq (h : UnitAddTorus (Fin d) → ℝ) :
      mixedSobolevENorm s h = eLpNorm (fun k : Fin d → ℤ ↦
        Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff (fun x ↦ (h x : ℂ)) k‖)
        2 Measure.count := by
    rw [mixedSobolevENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (measurable_of_countable _).aestronglyMeasurable, ENNReal.toReal_ofNat, lintegral_count]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hnn : 0 ≤ Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff (fun x ↦ (h x : ℂ)) k‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.rpow_two,
      mul_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s k)]
  rw [hnorm_eq (f + g), hnorm_eq f, hnorm_eq g]
  refine (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_).trans
    (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hfun : (fun x : UnitAddTorus (Fin d) ↦ ((f + g) x : ℂ)) =
      (fun x ↦ (f x : ℂ)) + (fun x ↦ (g x : ℂ)) := by ext x; simp
  have htri : ‖mFourierCoeff (fun x ↦ ((f + g) x : ℂ)) k‖ ≤
      ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ + ‖mFourierCoeff (fun x ↦ (g x : ℂ)) k‖ := by
    rw [hfun, mFourierCoeff_add hf.ofReal hg.ofReal]; exact norm_add_le _ _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    Pi.add_apply, Real.norm_of_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
  exact (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_eq (mul_add _ _ _)

end MixedSobolevSpace

/-! ### Norm Equivalence `H^s_mix(𝕋^d) ≍ S^s_{2,2} B(𝕋^d)` -/

section SobolevBesovEquivalence

private theorem four_rpow_bounds_of_dyadic_ne_zero {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {n : ℕ} {x : ℝ} (hne : φ n x ≠ 0) (s : ℝ) :
    min ((5 : ℝ) ^ (-s)) ((4 : ℝ) ^ s) * (1 + x ^ 2) ^ s ≤ (4 : ℝ) ^ ((n : ℝ) * s) ∧
      (4 : ℝ) ^ ((n : ℝ) * s) ≤ max ((4 : ℝ) ^ s) ((5 : ℝ) ^ (-s)) * (1 + x ^ 2) ^ s := by
  have hb := hφ.mem_tsupport_bounds (subset_tsupport (φ n) hne)
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h1x_pos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hupper : (1 + x ^ 2) / 5 ≤ (4 : ℝ) ^ n := by
    have hhi : |x| ≤ 2 * (2 : ℝ) ^ n := by
      have h2 := hb.2; rw [zpow_add_one₀ two_ne_zero, zpow_natCast, mul_comm] at h2; exact h2
    have hsq : x ^ 2 ≤ 4 * (4 : ℝ) ^ n := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (2 * (2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhi 2
        _ = 4 * (4 : ℝ) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)]
  have hlower : (4 : ℝ) ^ n ≤ 4 * (1 + x ^ 2) := by
    by_cases hn : n = 0
    · subst hn; norm_num; nlinarith [sq_nonneg x]
    · have hlo := hb.1; rw [ite_eq_right hn] at hlo
      have h2lo : (2 : ℝ) ^ n ≤ 2 * |x| := by
        have h' : (2 : ℝ) ^ ((n : ℤ) - 1) * 2 = (2 : ℝ) ^ n := by
          rw [← zpow_add_one₀ two_ne_zero, sub_add_cancel, zpow_natCast]
        linarith
      have hsq : (4 : ℝ) ^ n ≤ 4 * x ^ 2 := by
        calc (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
          _ ≤ (2 * |x|) ^ 2 := pow_le_pow_left₀ (by positivity) h2lo 2
          _ = 4 * x ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      linarith
  have h5eq : ((1 + x ^ 2) / 5) ^ s = (5 : ℝ) ^ (-s) * (1 + x ^ 2) ^ s := by
    rw [Real.div_rpow h1x_pos.le (by norm_num), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
  have h4eq : (4 * (1 + x ^ 2)) ^ s = (4 : ℝ) ^ s * (1 + x ^ 2) ^ s :=
    Real.mul_rpow (by norm_num) h1x_pos.le
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
  rcases le_total 0 s with hs | hs
  · have hA := (Real.rpow_le_rpow h4n_pos.le hlower hs).trans_eq h4eq
    have hB := h5eq.symm.trans_le (Real.rpow_le_rpow (by positivity) hupper hs)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg h1x_pos.le s)).trans hB,
      hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1x_pos.le s))⟩
  · have hA := h4eq.symm.trans_le (Real.rpow_le_rpow_of_nonpos h4n_pos hlower hs)
    have hB := (Real.rpow_le_rpow_of_nonpos (by positivity) hupper hs).trans_eq h5eq
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg h1x_pos.le s)).trans hA,
      hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1x_pos.le s))⟩

private theorem tsum_dyadic_weight_1d_bounds {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ,
      ENNReal.ofReal (c₁ * (1 + x ^ 2) ^ s) ≤
        (∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n x) ^ 2)) ∧
      (∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n x) ^ 2)) ≤
        ENNReal.ofReal (c₂ * (1 + x ^ 2) ^ s) := by
  obtain ⟨M, hMpos, hM⟩ := hφ.exists_abs_le
  set cLo : ℝ := min ((5 : ℝ) ^ (-s)) ((4 : ℝ) ^ s)
  set cHi : ℝ := max ((4 : ℝ) ^ s) ((5 : ℝ) ^ (-s))
  have hcLo_pos : 0 < cLo :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hcHi_pos : 0 < cHi := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨cLo / 3, 3 * M ^ 2 * cHi, by positivity, by positivity, fun x ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |x| ≤ (2 : ℝ) ^ N := by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    exact ⟨N, hN.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)⟩
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun n ↦ φ n x ≠ 0
  have hzero_outside (n : ℕ) (hn : n ∉ S) : φ n x = 0 := by
    by_contra hne
    have hlt : n < N + 1 := by
      by_contra hge
      exact hne (hφ.eq_zero_of_abs_le (by omega)
        (hN.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega))))
    exact hn (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hne⟩)
  rw [tsum_eq_sum (s := S) fun n hn ↦ by rw [hzero_outside n hn]; simp,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (sq_nonneg _)]
  have hcard : (S.card : ℝ) ≤ 3 := by
    exact_mod_cast hφ.card_nonzero_le_three x (Finset.range (N + 1))
  have hsum_one : ∑ n ∈ S, φ n x = 1 := by
    rw [← hφ.sum_finset_eq_one hN]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun n _ hns ↦ hzero_outside n hns
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    have hcs : (1 : ℝ) ≤ 3 * ∑ n ∈ S, (φ n x) ^ 2 := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := S) (f := fun n ↦ φ n x)
      rw [hsum_one, one_pow] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hlow : cLo * (1 + x ^ 2) ^ s * ∑ n ∈ S, (φ n x) ^ 2 ≤
        ∑ n ∈ S, (4 : ℝ) ^ ((n : ℝ) * s) * (φ n x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
        (four_rpow_bounds_of_dyadic_ne_zero hφ (Finset.mem_filter.1 hn).2 s).1 (sq_nonneg _)
    nlinarith [mul_nonneg hcLo_pos.le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2) s)]
  · refine ENNReal.ofReal_le_ofReal ?_
    have hterm (n : ℕ) (hn : n ∈ S) :
        (4 : ℝ) ^ ((n : ℝ) * s) * (φ n x) ^ 2 ≤ M ^ 2 * cHi * (1 + x ^ 2) ^ s := by
      have h1 := (four_rpow_bounds_of_dyadic_ne_zero hφ (Finset.mem_filter.1 hn).2 s).2
      have h2 : (φ n x) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n x) 2
      have h3 : 0 ≤ cHi * (1 + x ^ 2) ^ s :=
        mul_nonneg hcHi_pos.le (Real.rpow_nonneg (by positivity) s)
      exact (mul_le_mul h1 h2 (sq_nonneg _) h3).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

private theorem mixedBesovENorm_two_two_sq_eq {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    (mixedBesovENorm φ s 2 2 f) ^ (2 : ℝ) =
      ∑' k : Fin d → ℤ,
        ENNReal.ofReal (‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2) *
          ∏ i : Fin d,
            ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n (k i : ℝ)) ^ 2) := by
  rw [mixedBesovENorm_of_ne_top _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat,
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hterm (j : Fin d → ℕ) :
      (mixedBesovBlockTerm φ s 2 f j) ^ (2 : ℝ) =
        ∑' k : Fin d → ℤ,
          ENNReal.ofReal (‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2) *
            ∏ i : Fin d, ENNReal.ofReal ((4 : ℝ) ^ ((j i : ℝ) * s) * (φ (j i) (k i : ℝ)) ^ 2) := by
    rw [mixedBesovBlockTerm_def, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      eLpNorm_two_mixedDyadicBlock_sq hφ, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _),
      ← ENNReal.ofReal_prod_of_nonneg (f := fun i : Fin d ↦
        (4 : ℝ) ^ ((j i : ℝ) * s) * (φ (j i) (k i : ℝ)) ^ 2)
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hpow : ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * s)) ^ (2 : ℝ) =
        ∏ i : Fin d, (4 : ℝ) ^ ((j i : ℝ) * s) := by
      rw [← Real.rpow_mul zero_le_two, Finset.sum_mul, Finset.sum_mul,
        Real.rpow_sum_of_pos two_pos]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; ring_nf
    rw [hpow, Finset.prod_mul_distrib]; ring
  simp_rw [hterm]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.tsum_mul_left, tsum_pi_prod_ennreal d
    (fun i (n : ℕ) ↦ ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n (k i : ℝ)) ^ 2))]

private theorem ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ (2 : ℝ) ≤ b ^ (2 : ℝ)) : a ≤ b := by
  have hrpow := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hrpow

/-- Upper norm comparison `‖f‖_{S^s_{2,2} B} ≤ C * ‖f‖_{H^s_mix}` for every `s : ℝ` and every
dyadic decomposition of unity `φ`. -/
theorem mixedBesovENorm_two_two_le_mixedSobolevENorm {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin d) → ℝ,
      mixedBesovENorm φ s 2 2 f ≤ ENNReal.ofReal C * mixedSobolevENorm s f := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := tsum_dyadic_weight_1d_bounds hφ s
  refine ⟨Real.sqrt (c₂ ^ d), Real.sqrt_pos.2 (pow_pos hc₂ d), fun f ↦ ennreal_le_of_sq_le ?_⟩
  rw [mixedBesovENorm_two_two_sq_eq hφ, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    mixedSobolevENorm_sq, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
    Real.rpow_two, Real.sq_sqrt (pow_nonneg hc₂.le d), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  have hprod : ∏ i : Fin d,
        ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n (k i : ℝ)) ^ 2) ≤
      ENNReal.ofReal (c₂ ^ d * mixedSobolevWeight s k) := by
    calc ∏ i : Fin d, ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n (k i : ℝ)) ^ 2)
        ≤ ∏ i : Fin d, ENNReal.ofReal (c₂ * (1 + (k i : ℝ) ^ 2) ^ s) :=
          Finset.prod_le_prod fun i _ ↦ (hbd (k i : ℝ)).2
      _ = ENNReal.ofReal (c₂ ^ d * mixedSobolevWeight s k) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
              mul_nonneg hc₂.le (Real.rpow_nonneg (by positivity) s),
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            mixedSobolevWeight_def]
  exact (mul_le_mul_right hprod _).trans_eq <| by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hc₂.le d)]
    congr 1; ring

/-- Lower norm comparison `‖f‖_{H^s_mix} ≤ C * ‖f‖_{S^s_{2,2} B}` for every `s : ℝ` and every
dyadic decomposition of unity `φ`. -/
theorem mixedSobolevENorm_le_mixedBesovENorm_two_two {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin d) → ℝ,
      mixedSobolevENorm s f ≤ ENNReal.ofReal C * mixedBesovENorm φ s 2 2 f := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := tsum_dyadic_weight_1d_bounds hφ s
  refine ⟨Real.sqrt ((c₁⁻¹) ^ d), Real.sqrt_pos.2 (pow_pos (inv_pos.2 hc₁) d),
    fun f ↦ ennreal_le_of_sq_le ?_⟩
  rw [mixedSobolevENorm_sq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    mixedBesovENorm_two_two_sq_eq hφ, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _)
      (by norm_num), Real.rpow_two, Real.sq_sqrt (pow_nonneg (inv_nonneg.2 hc₁.le) d),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  have hprod : ENNReal.ofReal (c₁ ^ d * mixedSobolevWeight s k) ≤
      ∏ i : Fin d, ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n (k i : ℝ)) ^ 2) := by
    calc ENNReal.ofReal (c₁ ^ d * mixedSobolevWeight s k)
        = ∏ i : Fin d, ENNReal.ofReal (c₁ * (1 + (k i : ℝ) ^ 2) ^ s) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
              mul_nonneg hc₁.le (Real.rpow_nonneg (by positivity) s),
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            mixedSobolevWeight_def]
      _ ≤ ∏ i : Fin d, ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * s) * (φ n (k i : ℝ)) ^ 2) :=
          Finset.prod_le_prod fun i _ ↦ (hbd (k i : ℝ)).1
  have hmul := mul_le_mul_right hprod
    (ENNReal.ofReal ((c₁⁻¹) ^ d) * ENNReal.ofReal (‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2))
  refine le_trans ?_ (by simpa only [mul_assoc] using hmul)
  rw [← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hc₁.le) d)]
  have hcancel : (c₁⁻¹) ^ d * c₁ ^ d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hc₁.ne', one_pow]
  exact le_of_eq <| congrArg ENNReal.ofReal <| by
    calc mixedSobolevWeight s k * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2
        = ((c₁⁻¹) ^ d * c₁ ^ d) * mixedSobolevWeight s k *
            ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by rw [hcancel, one_mul]
      _ = (c₁⁻¹) ^ d * (‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 *
            (c₁ ^ d * mixedSobolevWeight s k)) := by ring

/-- **Norm equivalence**: `f ∈ H^s_mix(𝕋^d)` if and only if `f ∈ S^s_{2,2} B(𝕋^d)` for any
smooth dyadic decomposition of unity `φ`. -/
theorem memMixedSobolev_iff_memMixedBesov_two_two {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (s : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    MemMixedSobolev s f ↔ MemMixedBesov φ s 2 2 f := by
  rw [memMixedSobolev_iff, memMixedBesov_iff]
  refine and_congr_right fun _ ↦ ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨C, _, hC⟩ := mixedBesovENorm_two_two_le_mixedSobolevENorm (d := d) hφ s
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hC f)
  · obtain ⟨C, _, hC⟩ := mixedSobolevENorm_le_mixedBesovENorm_two_two (d := d) hφ s
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hC f)

end SobolevBesovEquivalence

/-! ### Continuous Embedding `H^s_mix(𝕋^d) ↪ C(𝕋^d)` for `s > 1 / 2` -/

section SobolevContinuousEmbedding

/-- For `s > 1 / 2`, the univariate reciprocal weight series `∑_{k ∈ ℤ} (1 + k²) ^ (-s)` is
summable. -/
theorem summable_one_add_sq_rpow_neg {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ (-s) := by
  have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * s))⁻¹ :=
    Real.summable_nat_rpow_inv.2 (by linarith)
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-s) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
      (hp.comp_injective (add_left_injective 1))
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-s)
        ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = (((n + 1 : ℕ) : ℝ) ^ (2 * s))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
            show (2 : ℕ) * (-s) = -(2 * s) by push_cast; ring, Real.rpow_neg hpos.le]
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hnat, by simpa using hnat⟩

/-- For `s > 1 / 2`, the multivariate reciprocal mixed Sobolev weight `w_s(k)⁻¹` is summable over
`Fin d → ℤ`. -/
theorem summable_inv_mixedSobolevWeight {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun k : Fin d → ℤ ↦ (mixedSobolevWeight s k)⁻¹ := by
  have heq : (fun k : Fin d → ℤ ↦ (mixedSobolevWeight s k)⁻¹) =
      fun k : Fin d → ℤ ↦ ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ^ (-s) := by
    ext k; rw [mixedSobolevWeight_def, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.rpow_neg (by positivity) s).symm
  rw [heq]
  exact (tsum_pi_prod_real d (fun _ (k : ℤ) ↦ (1 + (k : ℝ) ^ 2) ^ (-s))
    (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
    (fun _ ↦ summable_one_add_sq_rpow_neg hs)).1

/-- For `s > 1 / 2` and `‖f‖_{H^s_mix} < ∞`, the Fourier coefficients of `f` are absolutely
summable with `ℓ¹` norm bounded by `(∑' k, w_s(k)⁻¹) ^ (1 / 2) * ‖f‖_{H^s_mix}`. -/
theorem summable_norm_mFourierCoeff_of_mixedSobolevENorm_ne_top {s : ℝ} (hs : 1 / 2 < s)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : mixedSobolevENorm s f ≠ ⊤) :
    Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖) ∧
      ∑' k : Fin d → ℤ, ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ≤
        Real.sqrt (∑' k : Fin d → ℤ, (mixedSobolevWeight s k)⁻¹) *
          (mixedSobolevENorm s f).toReal := by
  set W : ℝ := ∑' k : Fin d → ℤ, (mixedSobolevWeight s k)⁻¹
  have hWsum := summable_inv_mixedSobolevWeight (d := d) hs
  have hWnn : 0 ≤ W := tsum_nonneg fun k ↦ inv_nonneg.2 (mixedSobolevWeight_nonneg s k)
  have hcs := tsum_cauchy_schwarz_of_nonneg
    (u := fun k : Fin d → ℤ ↦ Real.sqrt (mixedSobolevWeight s k)⁻¹)
    (v := fun k : Fin d → ℤ ↦
      Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hWnn (sq_nonneg (mixedSobolevENorm s f).toReal)
    (le_of_eq <| by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ inv_nonneg.2 (mixedSobolevWeight_nonneg s k))
        hWsum]
      exact tsum_congr fun k ↦ by rw [Real.sq_sqrt (inv_nonneg.2 (mixedSobolevWeight_nonneg s k))])
    (le_of_eq <| by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf, ← ENNReal.rpow_two,
        mixedSobolevENorm_sq]
      exact tsum_congr fun k ↦ by rw [mul_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s k)])
  have hprod_eq (k : Fin d → ℤ) :
      Real.sqrt (mixedSobolevWeight s k)⁻¹ *
          (Real.sqrt (mixedSobolevWeight s k) * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖) =
        ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ := by
    rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.2 (mixedSobolevWeight_nonneg s k)),
      inv_mul_cancel₀ (mixedSobolevWeight_pos s k).ne', Real.sqrt_one, one_mul]
  refine ⟨hcs.1.congr hprod_eq, ?_⟩
  have hsq : (∑' k : Fin d → ℤ, ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖) ^ 2 ≤
      (Real.sqrt W * (mixedSobolevENorm s f).toReal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hWnn, ← tsum_congr hprod_eq]; exact hcs.2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)

/-- Pointwise Fourier inversion for continuous functions in `H^s_mix(𝕋^d)` with `s > 1 / 2`. -/
theorem hasSum_mFourier_of_memMixedSobolev {s : ℝ} (hs : 1 / 2 < s)
    {f : UnitAddTorus (Fin d) → ℝ} (hf_cont : Continuous f) (hf : mixedSobolevENorm s f ≠ ⊤)
    (x : UnitAddTorus (Fin d)) :
    HasSum (fun k : Fin d → ℤ ↦ mFourierCoeff (fun z ↦ (f z : ℂ)) k * mFourier k x) (f x : ℂ) := by
  have hsum_norm := (summable_norm_mFourierCoeff_of_mixedSobolevENorm_ne_top hs hf).1
  let term : (Fin d → ℤ) → C(UnitAddTorus (Fin d), ℂ) := fun k ↦
    mFourierCoeff (fun z ↦ (f z : ℂ)) k • mFourier k
  have hsum_C : Summable term := Summable.of_norm_bounded hsum_norm fun k ↦
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z ↦ by simp [term, norm_mFourier_eq_one]
  let g : C(UnitAddTorus (Fin d), ℂ) := ∑' k, term k
  have hfc_eq (m : Fin d → ℤ) :
      mFourierCoeff (fun z ↦ g z) m = mFourierCoeff (fun z ↦ (f z : ℂ)) m := by
    let L : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun h ↦ mFourierCoeff (fun z ↦ h z) m
          map_add' := fun h₁ h₂ ↦ mFourierCoeff_add
            (h₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (h₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) m
          map_smul' := fun c h ↦ by
            simpa [Pi.smul_def] using mFourierCoeff_smul (f := fun z ↦ h z) c m }
        1 fun h ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [one_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hvol : (volume : Measure (UnitAddTorus (Fin d))).real Set.univ = 1 := by
            rw [Measure.real, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, measure_univ,
              ENNReal.toReal_one]
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const ‖h‖) (Eventually.of_forall fun z ↦ ?_)).trans_eq (by
              rw [integral_const, smul_eq_mul, hvol, one_mul])
          simp [norm_mFourier_eq_one, ContinuousMap.norm_coe_le_norm]
    have hL : HasSum (fun k ↦ L (term k)) (L g) := L.hasSum hsum_C.hasSum
    have hterm_fc (k : Fin d → ℤ) :
        L (term k) = if k = m then mFourierCoeff (fun z ↦ (f z : ℂ)) m else 0 := by
      change mFourierCoeff (mFourierCoeff (fun z ↦ (f z : ℂ)) k • (fun z ↦ mFourier k z)) m = _
      rw [mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      by_cases hkm : k = m
      · subst hkm; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hkm), ite_eq_right hkm, smul_zero]
    simp_rw [hterm_fc] at hL
    exact hL.unique (hasSum_ite_eq m (mFourierCoeff (fun z ↦ (f z : ℂ)) m))
  have hgf : (fun z ↦ g z) = fun z ↦ (f z : ℂ) :=
    eq_of_mFourierCoeff_eq_of_continuous g.continuous (by fun_prop) hfc_eq
  simpa [term, g, congr_fun hgf x] using (ContinuousMap.evalCLM ℂ x).hasSum hsum_C.hasSum

/-- **Continuous embedding `H^s_mix(𝕋^d) ↪ C(𝕋^d)`**: for `s > 1 / 2`, there exists `C > 0`
(depending only on `d` and `s`) such that every continuous `f` with `‖f‖_{H^s_mix} < ∞` satisfies
`|f(x)| ≤ C * ‖f‖_{H^s_mix}` for all `x ∈ 𝕋^d`. -/
theorem mixedSobolev_continuous_embedding {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin d) → ℝ, Continuous f → mixedSobolevENorm s f ≠ ⊤ →
      ∀ x : UnitAddTorus (Fin d), |f x| ≤ C * (mixedSobolevENorm s f).toReal := by
  set W : ℝ := ∑' k : Fin d → ℤ, (mixedSobolevWeight s k)⁻¹
  have hWpos : 0 < W := by
    have h0 : (1 : ℝ) ≤ W := by
      simpa using (summable_inv_mixedSobolevWeight (d := d) hs).le_tsum (0 : Fin d → ℤ)
        (fun k _ ↦ inv_nonneg.2 (mixedSobolevWeight_nonneg s k))
    linarith
  refine ⟨Real.sqrt W, Real.sqrt_pos.2 hWpos, fun f hf_cont hf x ↦ ?_⟩
  have hinv := hasSum_mFourier_of_memMixedSobolev hs hf_cont hf x
  obtain ⟨hsum_norm, hle⟩ := summable_norm_mFourierCoeff_of_mixedSobolevENorm_ne_top hs hf
  have hterm_norm (k : Fin d → ℤ) :
      ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k * mFourier k x‖ =
        ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k‖ := by
    rw [norm_mul, norm_mFourier_eq_one, mul_one]
  calc |f x| = ‖(f x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑' k : Fin d → ℤ, mFourierCoeff (fun z ↦ (f z : ℂ)) k * mFourier k x‖ := by
        rw [hinv.tsum_eq]
    _ ≤ ∑' k : Fin d → ℤ, ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k * mFourier k x‖ :=
        norm_tsum_le_tsum_norm (hsum_norm.congr fun k ↦ (hterm_norm k).symm)
    _ = ∑' k : Fin d → ℤ, ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k‖ := tsum_congr hterm_norm
    _ ≤ Real.sqrt W * (mixedSobolevENorm s f).toReal := hle

end SobolevContinuousEmbedding

/-! ### Aliased Multiplier Estimate and `H^2_mix` Second-Difference Bound -/

section SecondDifferenceBounds

/-- Univariate grid size `N(j) = 1` for `j < 0` and `2 ^ j.toNat` for `j ≥ 0`. -/
def faberGridSize (j : ℤ) : ℕ :=
  if j < 0 then 1 else 2 ^ j.toNat

/-- Definitional unfolding of `faberGridSize`. -/
theorem faberGridSize_def (j : ℤ) :
    faberGridSize j = if j < 0 then 1 else 2 ^ j.toNat := by rfl

/-- `faberGridSize j` is always at least `1`. -/
theorem one_le_faberGridSize (j : ℤ) : 1 ≤ faberGridSize j := by
  rw [faberGridSize_def]; split_ifs
  · exact le_rfl
  · exact Nat.one_le_two_pow

/-- Multivariate dyadic grid box `𝔹_j = ∏ i, {0, ..., N(j_i) - 1}` for `j : Fin d → ℤ`. -/
def mixedFaberGridBox (j : Fin d → ℤ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (faberGridSize (j i))

/-- Definitional unfolding of `mixedFaberGridBox`. -/
theorem mixedFaberGridBox_def (j : Fin d → ℤ) :
    mixedFaberGridBox j = Fintype.piFinset fun i ↦ Finset.range (faberGridSize (j i)) := by rfl

/-- Membership characterization for `mixedFaberGridBox`. -/
@[simp, grind =]
theorem mem_mixedFaberGridBox {j : Fin d → ℤ} {k : Fin d → ℕ} :
    k ∈ mixedFaberGridBox j ↔ ∀ i : Fin d, k i < faberGridSize (j i) := by
  simp [mixedFaberGridBox_def, Fintype.mem_piFinset, Finset.mem_range]

/-- Univariate periodic Faber–Schauder second-difference Fourier symbol:
`μ_j(m) = 1` for `j < 0`, and `-(1 / 2) * (e_m(2^{-(j + 1)}) - 1)²` for `j ≥ 0`. -/
noncomputable def univarFaberDiffSymbol (j : ℤ) (m : ℤ) : ℂ :=
  if j < 0 then 1 else -(1 / 2 : ℂ) *
    (AddCircle.fourier m ((((2 : ℝ) ^ (j.toNat + 1))⁻¹ : ℝ) : UnitAddCircle) - 1) ^ 2

/-- Definitional unfolding of `univarFaberDiffSymbol`. -/
theorem univarFaberDiffSymbol_def (j : ℤ) (m : ℤ) :
    univarFaberDiffSymbol j m = if j < 0 then 1 else -(1 / 2 : ℂ) *
      (AddCircle.fourier m ((((2 : ℝ) ^ (j.toNat + 1))⁻¹ : ℝ) : UnitAddCircle) - 1) ^ 2 := by rfl

/-- Exact modulus `‖μ_j(m)‖ = 2 * sin²(π m / 2^{j + 1})` for `j ≥ 0`. -/
theorem norm_univarFaberDiffSymbol {j : ℤ} (hj : 0 ≤ j) (m : ℤ) :
    ‖univarFaberDiffSymbol j m‖ =
      2 * (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j.toNat + 1))) ^ 2 := by
  rw [univarFaberDiffSymbol_def, ite_eq_right (not_lt.2 hj), norm_mul, norm_pow, norm_neg,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  set θ : ℝ := Real.pi * (m : ℝ) / (2 : ℝ) ^ (j.toNat + 1)
  have hsq : ‖AddCircle.fourier m ((((2 : ℝ) ^ (j.toNat + 1))⁻¹ : ℝ) : UnitAddCircle) - 1‖ ^ 2 =
      4 * (Real.sin θ) ^ 2 := by
    rw [AddCircle.fourier_coe_apply]
    have h2θ : (2 * ↑Real.pi * Complex.I * (m : ℂ) * ↑(((2 : ℝ) ^ (j.toNat + 1))⁻¹) / (1 : ℝ)) =
        ↑(2 * θ) * Complex.I := by simp only [θ]; push_cast; ring
    rw [h2θ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ), Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  rw [hsq]; ring

/-- Univariate stencil index set `{0}` when `j < 0`, and `{0, 1, 2}` when `j ≥ 0`. -/
def faberStencilIdx (j : ℤ) : Finset ℕ := if j < 0 then {0} else {0, 1, 2}

/-- Univariate stencil weight: `1` when `j < 0`; and `-(1 / 2), 1, -(1 / 2)` for `ℓ = 0, 1, 2`
when `j ≥ 0`. -/
noncomputable def faberStencilWeight (j : ℤ) (ℓ : ℕ) : ℝ :=
  if j < 0 then 1 else if ℓ = 1 then 1 else -(1 / 2 : ℝ)

/-- Tensorized periodic second-difference (Faber–Schauder) functional `d_{j, k}(f)` on `𝕋^d`
(`(3)`). -/
noncomputable def mixedSecondDiffCoeff (j : Fin d → ℤ) (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∑ ℓ ∈ Fintype.piFinset (fun i : Fin d ↦ faberStencilIdx (j i)),
    (∏ i : Fin d, faberStencilWeight (j i) (ℓ i)) *
      f (fun i : Fin d ↦
        (((k i : ℝ) + (ℓ i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : UnitAddCircle))

/-- Definitional unfolding of `mixedSecondDiffCoeff`. -/
theorem mixedSecondDiffCoeff_def (j : Fin d → ℤ) (k : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedSecondDiffCoeff j k f =
      ∑ ℓ ∈ Fintype.piFinset (fun i : Fin d ↦ faberStencilIdx (j i)),
        (∏ i : Fin d, faberStencilWeight (j i) (ℓ i)) *
          f (fun i : Fin d ↦
            (((k i : ℝ) + (ℓ i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : UnitAddCircle)) := by rfl

private theorem univar_stencil_fourier_eq (j m : ℤ) (k : ℕ) :
    ∑ ℓ ∈ faberStencilIdx j, (faberStencilWeight j ℓ : ℂ) *
      AddCircle.fourier m ((((k : ℝ) + (ℓ : ℝ) / 2) / (faberGridSize j : ℝ) : ℝ) : UnitAddCircle) =
      univarFaberDiffSymbol j m *
        AddCircle.fourier m (((k : ℝ) / (faberGridSize j : ℝ) : ℝ) : UnitAddCircle) := by
  rw [faberStencilIdx, univarFaberDiffSymbol_def, faberGridSize_def]
  split_ifs with hj
  · simp [faberStencilWeight, hj]
  · simp only [faberStencilWeight, ite_eq_right hj,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    have hstep (ℓ : ℕ) :
        ((((k : ℝ) + (ℓ : ℝ) / 2) / ((2 ^ j.toNat : ℕ) : ℝ) : ℝ) : UnitAddCircle) =
          (((k : ℝ) / ((2 ^ j.toNat : ℕ) : ℝ) : ℝ) : UnitAddCircle) +
            (((ℓ : ℝ) * ((2 : ℝ) ^ (j.toNat + 1))⁻¹ : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_add]; congr 1; push_cast [pow_succ]; ring
    set z : ℂ := AddCircle.fourier m ((((2 : ℝ) ^ (j.toNat + 1))⁻¹ : ℝ) : UnitAddCircle)
    set b : ℂ := AddCircle.fourier m (((k : ℝ) / ((2 ^ j.toNat : ℕ) : ℝ) : ℝ) : UnitAddCircle)
    have h0 : AddCircle.fourier m
        ((((k : ℝ) + ((0 : ℕ) : ℝ) / 2) / ((2 ^ j.toNat : ℕ) : ℝ) : ℝ) : UnitAddCircle) = b := by
      rw [hstep 0]; simp [b]
    have h1 : AddCircle.fourier m
        ((((k : ℝ) + ((1 : ℕ) : ℝ) / 2) / ((2 ^ j.toNat : ℕ) : ℝ) : ℝ) : UnitAddCircle) =
        b * z := by rw [hstep 1, fourier_add_arg]; simp [b, z]
    have h2 : AddCircle.fourier m
        ((((k : ℝ) + ((2 : ℕ) : ℝ) / 2) / ((2 ^ j.toNat : ℕ) : ℝ) : ℝ) : UnitAddCircle) =
        b * (z * z) := by
      rw [hstep 2, fourier_add_arg]; congr 1
      rw [show ((2 : ℕ) : ℝ) * ((2 : ℝ) ^ (j.toNat + 1))⁻¹ =
          ((2 : ℝ) ^ (j.toNat + 1))⁻¹ + ((2 : ℝ) ^ (j.toNat + 1))⁻¹ by push_cast; ring,
        QuotientAddGroup.mk_add, fourier_add_arg]
    simp only [Nat.zero_ne_one, ↓reduceIte, OfNat.ofNat_ne_one, h0, h1, h2]; push_cast; ring

/-- Fourier series representation of `mixedSecondDiffCoeff j k f` for continuous functions in
`H^s_mix(𝕋^d)` with `s > 1 / 2`. -/
theorem mixedSecondDiffCoeff_eq_tsum_mFourierCoeff {s : ℝ} (hs : 1 / 2 < s)
    (j : Fin d → ℤ) (k : Fin d → ℕ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf : mixedSobolevENorm s f ≠ ⊤) :
    (mixedSecondDiffCoeff j k f : ℂ) =
      ∑' m : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (f z : ℂ)) m *
          (∏ i : Fin d, univarFaberDiffSymbol (j i) (m i)) *
          ∏ i : Fin d,
            AddCircle.fourier (m i)
              (((k i : ℝ) / (faberGridSize (j i) : ℝ) : ℝ) : UnitAddCircle) := by
  rw [mixedSecondDiffCoeff_def]; push_cast
  let L : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦ faberStencilIdx (j i)
  have hsum_ℓ (ℓ : Fin d → ℕ) :
      HasSum (fun m : Fin d → ℤ ↦
          ((∏ i : Fin d, (faberStencilWeight (j i) (ℓ i) : ℂ)) *
            (mFourierCoeff (fun z ↦ (f z : ℂ)) m *
              mFourier m (fun i : Fin d ↦
                (((k i : ℝ) + (ℓ i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : UnitAddCircle)))))
        ((∏ i : Fin d, (faberStencilWeight (j i) (ℓ i) : ℂ)) *
          (f (fun i : Fin d ↦
            (((k i : ℝ) + (ℓ i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : UnitAddCircle)) : ℂ)) :=
    (hasSum_mFourier_of_memMixedSobolev hs hf_cont hf _).mul_left _
  rw [← (hasSum_sum (s := L) fun ℓ _ ↦ hsum_ℓ ℓ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hps := (Finset.prod_univ_sum (t := fun i ↦ faberStencilIdx (j i)) (f := fun i ℓ ↦
    (faberStencilWeight (j i) ℓ : ℂ) *
      AddCircle.fourier (m i)
        ((((k i : ℝ) + (ℓ : ℝ) / 2) / (faberGridSize (j i) : ℝ) : ℝ) : UnitAddCircle))).symm
  calc ∑ ℓ ∈ L, (∏ i : Fin d, (faberStencilWeight (j i) (ℓ i) : ℂ)) *
          (mFourierCoeff (fun z ↦ (f z : ℂ)) m *
            mFourier m (fun i : Fin d ↦
              (((k i : ℝ) + (ℓ i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : UnitAddCircle)))
      = mFourierCoeff (fun z ↦ (f z : ℂ)) m *
          ∑ ℓ ∈ L, ∏ i : Fin d, ((faberStencilWeight (j i) (ℓ i) : ℂ) *
            AddCircle.fourier (m i)
              ((((k i : ℝ) + (ℓ i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : ℝ) :
                UnitAddCircle)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp only [mFourier, ContinuousMap.coe_mk]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
    _ = mFourierCoeff (fun z ↦ (f z : ℂ)) m *
          ∏ i : Fin d, ∑ ℓ ∈ faberStencilIdx (j i), (faberStencilWeight (j i) ℓ : ℂ) *
            AddCircle.fourier (m i)
              ((((k i : ℝ) + (ℓ : ℝ) / 2) / (faberGridSize (j i) : ℝ) : ℝ) : UnitAddCircle) := by
        rw [show L = Fintype.piFinset (fun i ↦ faberStencilIdx (j i)) from rfl, hps]
    _ = mFourierCoeff (fun z ↦ (f z : ℂ)) m *
          (∏ i : Fin d, univarFaberDiffSymbol (j i) (m i)) *
          ∏ i : Fin d,
            AddCircle.fourier (m i)
              (((k i : ℝ) / (faberGridSize (j i) : ℝ) : ℝ) : UnitAddCircle) := by
        simp_rw [univar_stencil_fourier_eq, Finset.prod_mul_distrib]; ring

private def intModDivEquiv (N : Fin d → ℕ) (hN : ∀ i, 1 ≤ N i) :
    ↥(Fintype.piFinset fun i : Fin d ↦ Finset.range (N i)) × (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun p i := (p.1.val i : ℤ) + (N i : ℤ) * p.2 i
  invFun m :=
    ⟨⟨fun i ↦ (m i % (N i : ℤ)).toNat, Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 <| by
        have hNi : (0 : ℤ) < N i := Int.natCast_pos.2 (by have := hN i; omega)
        exact Int.ofNat_lt.1 (by rw [Int.toNat_of_nonneg (Int.emod_nonneg (m i) hNi.ne')]
                                 exact Int.emod_lt_of_pos (m i) hNi)⟩,
     fun i ↦ m i / (N i : ℤ)⟩
  left_inv := fun ⟨⟨r, hr⟩, q⟩ ↦ by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i
      have hri : r i < N i := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr) i)
      have hmod : ((r i : ℤ) + (N i : ℤ) * q i) % (N i : ℤ) = (r i : ℤ) := by
        rw [Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 hri)]
      simp [hmod]
    · ext i
      have hri : r i < N i := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr) i)
      have hNi : (0 : ℤ) < N i := Int.natCast_pos.2 (by have := hN i; omega)
      have hdiv : ((r i : ℤ) + (N i : ℤ) * q i) / (N i : ℤ) = q i := by
        rw [Int.add_mul_ediv_left _ _ hNi.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 hri), zero_add]
      simp [hdiv]
  right_inv m := by
    ext i; dsimp only
    have hNi : (0 : ℤ) < N i := Int.natCast_pos.2 (by have := hN i; omega)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (m i) hNi.ne'), Int.emod_add_mul_ediv]

private theorem shift_injective (N : Fin d → ℕ) (hN : ∀ i, 1 ≤ N i) (r : Fin d → ℕ) :
    Function.Injective (fun (q : Fin d → ℤ) i ↦ (r i : ℤ) + (N i : ℤ) * q i) := by
  intro q₁ q₂ hq; ext i
  have hi := congr_fun hq i
  have hNi : (N i : ℤ) ≠ 0 := by have := hN i; omega
  exact mul_left_cancel₀ hNi (by linarith)

private theorem aliased_row_bound {s : ℝ} (N : Fin d → ℕ) (hN : ∀ i, 1 ≤ N i)
    (μ : Fin d → ℤ → ℂ) (B : Fin d → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hμ : ∀ i : Fin d, ∀ r : ℕ, r < N i →
      ∑' q : ℤ, ENNReal.ofReal (‖μ i ((r : ℤ) + (N i : ℤ) * q)‖ ^ 2 /
        (1 + (((r : ℤ) + (N i : ℤ) * q : ℤ) : ℝ) ^ 2) ^ s) ≤ ENNReal.ofReal (B i))
    {f : UnitAddTorus (Fin d) → ℝ} (hf : mixedSobolevENorm s f ≠ ⊤)
    {r : Fin d → ℕ} (hr : r ∈ Fintype.piFinset fun i : Fin d ↦ Finset.range (N i)) :
    let shift : (Fin d → ℤ) → Fin d → ℤ := fun q i ↦ (r i : ℤ) + (N i : ℤ) * q i
    Summable (fun q : Fin d → ℤ ↦
      mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q) * ∏ i : Fin d, μ i (shift q i)) ∧
    ‖∑' q : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q) * ∏ i : Fin d, μ i (shift q i)‖ ^ 2 ≤
      (∏ i : Fin d, B i) *
        (∑' q : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s (shift q) *
          ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q)‖ ^ 2)).toReal := by
  intro shift
  set E_r : ℝ≥0∞ := ∑' q : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s (shift q) *
    ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q)‖ ^ 2)
  have hE_ne_top : E_r ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)
    ((tsum_comp_le_tsum_of_injective (shift_injective N hN r)
      (fun k ↦ ENNReal.ofReal (mixedSobolevWeight s k *
        ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k‖ ^ 2))).trans_eq (mixedSobolevENorm_sq s f).symm)
  have hBprod_le : ∑' q : Fin d → ℤ,
      ENNReal.ofReal (‖∏ i : Fin d, μ i (shift q i)‖ ^ 2 / mixedSobolevWeight s (shift q)) ≤
      ENNReal.ofReal (∏ i : Fin d, B i) := by
    have hterm (q : Fin d → ℤ) :
        ENNReal.ofReal (‖∏ i : Fin d, μ i (shift q i)‖ ^ 2 / mixedSobolevWeight s (shift q)) =
          ∏ i : Fin d, ENNReal.ofReal (‖μ i (shift q i)‖ ^ 2 /
            (1 + ((shift q i : ℤ) : ℝ) ^ 2) ^ s) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) s)]
      congr 1; rw [norm_prod, ← Finset.prod_pow, mixedSobolevWeight_def, Finset.prod_div_distrib]
    simp_rw [hterm]
    rw [tsum_pi_prod_ennreal d (fun i q ↦ ENNReal.ofReal (‖μ i ((r i : ℤ) + (N i : ℤ) * q)‖ ^ 2 /
      (1 + (((r i : ℤ) + (N i : ℤ) * q : ℤ) : ℝ) ^ 2) ^ s))]
    exact (Finset.prod_le_prod fun i _ ↦
      hμ i (r i) (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr) i))).trans_eq
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hB i).symm
  have hcs := tsum_cauchy_schwarz_of_nonneg
    (u := fun q : Fin d → ℤ ↦
      ‖∏ i : Fin d, μ i (shift q i)‖ / Real.sqrt (mixedSobolevWeight s (shift q)))
    (v := fun q : Fin d → ℤ ↦
      Real.sqrt (mixedSobolevWeight s (shift q)) * ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q)‖)
    (fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ hB i) ENNReal.toReal_nonneg
    ((le_of_eq (tsum_congr fun q ↦ by
      rw [div_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s _)])).trans hBprod_le)
    (le_of_eq <| by
      rw [ENNReal.ofReal_toReal hE_ne_top]
      exact tsum_congr fun q ↦ by rw [mul_pow, Real.sq_sqrt (mixedSobolevWeight_nonneg s _)])
  have hprod_eq (q : Fin d → ℤ) :
      (‖∏ i : Fin d, μ i (shift q i)‖ / Real.sqrt (mixedSobolevWeight s (shift q))) *
          (Real.sqrt (mixedSobolevWeight s (shift q)) *
            ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q)‖) =
        ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q) * ∏ i : Fin d, μ i (shift q i)‖ := by
    rw [norm_mul]; field_simp [(Real.sqrt_pos.2 (mixedSobolevWeight_pos s (shift q))).ne']
  have hsum_norm : Summable (fun q : Fin d → ℤ ↦
      ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift q) * ∏ i : Fin d, μ i (shift q i)‖) :=
    hcs.1.congr hprod_eq
  refine ⟨hsum_norm.of_norm, ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hsum_norm) 2).trans
    (by rw [← tsum_congr hprod_eq]; exact hcs.2)

/-- **Aliased multiplier estimate** (`(1)`): for any `s: ℝ`,
positive grid sizes `N_i ≥ 1`, and multipliers `μ_i: ℤ → ℂ` with aliased `H^s` bounds `B_i ≥ 0`,
the discrete `ℓ²` energy on `∏ i, {0,..., N_i - 1}` is bounded by
`(∏ i, N_i * B_i) * ‖f‖_{H^s_mix}²`. -/
theorem sum_aliased_multiplier_sq_le {s : ℝ} (N : Fin d → ℕ)
    (hN : ∀ i, 1 ≤ N i) (μ : Fin d → ℤ → ℂ) (B : Fin d → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hμ : ∀ i : Fin d, ∀ r : ℕ, r < N i →
      ∑' q : ℤ, ENNReal.ofReal (‖μ i ((r : ℤ) + (N i : ℤ) * q)‖ ^ 2 /
        (1 + (((r : ℤ) + (N i : ℤ) * q : ℤ) : ℝ) ^ 2) ^ s) ≤ ENNReal.ofReal (B i))
    {f : UnitAddTorus (Fin d) → ℝ} (hf : mixedSobolevENorm s f ≠ ⊤) :
    ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (N i)),
      ‖∑' m : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (f z : ℂ)) m * (∏ i : Fin d, μ i (m i)) *
          ∏ i : Fin d,
            AddCircle.fourier (m i) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)‖ ^ 2 ≤
      (∏ i : Fin d, (N i : ℝ) * B i) * (mixedSobolevENorm s f).toReal ^ 2 := by
  let R : Finset (Fin d → ℕ) := Fintype.piFinset fun i ↦ Finset.range (N i)
  let shift (r : Fin d → ℕ) (q : Fin d → ℤ) : Fin d → ℤ := fun i ↦ (r i : ℤ) + (N i : ℤ) * q i
  let A : (Fin d → ℕ) → ℂ := fun r ↦
    ∑' q : Fin d → ℤ,
      mFourierCoeff (fun z ↦ (f z : ℂ)) (shift r q) * ∏ i : Fin d, μ i (shift r q i)
  let e := intModDivEquiv N hN
  have hS_r (r : Fin d → ℕ) (hr : r ∈ R) := aliased_row_bound N hN μ B hB hμ hf hr
  have htsum_eq_dft (k : Fin d → ℕ) :
      ∑' m : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (f z : ℂ)) m * (∏ i : Fin d, μ i (m i)) *
          ∏ i : Fin d, AddCircle.fourier (m i) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) =
        ∑ r ∈ R, A r * ∏ i : Fin d,
          AddCircle.fourier (r i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) := by
    let g : ↥R → (Fin d → ℤ) → ℂ := fun r q ↦
      (mFourierCoeff (fun z ↦ (f z : ℂ)) (shift r.val q) * ∏ i : Fin d, μ i (shift r.val q i)) *
        ∏ i : Fin d,
          AddCircle.fourier (r.val i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)
    have hrow (r : ↥R) : HasSum (g r)
        (A r.val * ∏ i : Fin d,
          AddCircle.fourier (r.val i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)) :=
      (hS_r r.val r.property).1.hasSum.mul_right _
    have hsumm_p : Summable (fun p : ↥R × (Fin d → ℤ) ↦ g p.1 p.2) := by
      refine Summable.of_norm ?_
      rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
      refine ⟨fun r ↦ (hS_r r.val r.property).1.norm.congr fun q ↦ ?_,
        hasSum_fintype _ |>.summable⟩
      simp only [g, shift, norm_mul, norm_prod, norm_fourier_eq_one, Finset.prod_const_one, mul_one]
    rw [← e.tsum_eq]
    have hbody (p : ↥R × (Fin d → ℤ)) :
        mFourierCoeff (fun z ↦ (f z : ℂ)) (e p) * (∏ i : Fin d, μ i (e p i)) *
            ∏ i : Fin d,
              AddCircle.fourier (e p i) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) =
          g p.1 p.2 := by
      change (mFourierCoeff (fun z ↦ (f z : ℂ)) (shift p.1.val p.2) *
          ∏ i : Fin d, μ i (shift p.1.val p.2 i)) *
          ∏ i : Fin d,
            AddCircle.fourier (shift p.1.val p.2 i)
              (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle) = _
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ fourier_int_mul_div_self (hN i) _ _ _
    simp_rw [hbody]
    rw [hsumm_p.tsum_prod' (fun r ↦ (hrow r).summable), tsum_fintype]
    simp_rw [fun r ↦ (hrow r).tsum_eq, Finset.univ_eq_attach]
    exact Finset.sum_attach (s := R) (f := fun r ↦ A r *
      ∏ i : Fin d, AddCircle.fourier (r i : ℤ) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle))
  simp_rw [htsum_eq_dft]
  rw [discrete_parseval N hN A]
  have hE_ne_top (r : Fin d → ℕ) :
      (∑' q : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s (shift r q) *
        ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift r q)‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)
      ((tsum_comp_le_tsum_of_injective (shift_injective N hN r) (fun k ↦ ENNReal.ofReal
        (mixedSobolevWeight s k * ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k‖ ^ 2))).trans_eq
        (mixedSobolevENorm_sq s f).symm)
  have hsum_A : ∑ r ∈ R, ‖A r‖ ^ 2 ≤ (∏ i : Fin d, B i) * (mixedSobolevENorm s f).toReal ^ 2 := by
    calc ∑ r ∈ R, ‖A r‖ ^ 2
        ≤ (∏ i : Fin d, B i) * ∑ r ∈ R,
            (∑' q : Fin d → ℤ, ENNReal.ofReal (mixedSobolevWeight s (shift r q) *
              ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift r q)‖ ^ 2)).toReal := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr ↦ (hS_r r hr).2
      _ = (∏ i : Fin d, B i) * (mixedSobolevENorm s f).toReal ^ 2 := by
          congr 1
          rw [← ENNReal.toReal_sum (fun r _ ↦ hE_ne_top r), ← ENNReal.toReal_pow,
            ← ENNReal.rpow_two, mixedSobolevENorm_sq]
          congr 1
          rw [← e.tsum_eq, tsum_prod', tsum_fintype, Finset.univ_eq_attach]
          exact (Finset.sum_attach (s := R) (f := fun r ↦ ∑' q : Fin d → ℤ,
            ENNReal.ofReal (mixedSobolevWeight s (shift r q) *
              ‖mFourierCoeff (fun z ↦ (f z : ℂ)) (shift r q)‖ ^ 2))).symm
  calc (∏ i : Fin d, (N i : ℝ)) * ∑ r ∈ R, ‖A r‖ ^ 2
      ≤ (∏ i : Fin d, (N i : ℝ)) * ((∏ i : Fin d, B i) * (mixedSobolevENorm s f).toReal ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_A (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = (∏ i : Fin d, (N i : ℝ) * B i) * (mixedSobolevENorm s f).toReal ^ 2 := by
        rw [Finset.prod_mul_distrib]; ring

private theorem tsum_one_div_succ_pow_four_le_two :
    ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤ ENNReal.ofReal 2 := by
  have htel (N : ℕ) : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    cases N with
    | zero => simp
    | succ m =>
        have hstep : ∑ n ∈ Finset.range (m + 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            2 - (((m + 1 : ℕ) : ℝ))⁻¹ := by
          induction m with
          | zero => norm_num
          | succ k ihk =>
              rw [Finset.sum_range_succ]
              have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
              have hbound : (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
                  (((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹ := by
                push_cast; rw [inv_sub_inv hk.ne' hk1.ne',
                  show ((k : ℝ) + 2 - ((k : ℝ) + 1)) = 1 by ring, one_div]
                exact inv_anti₀ (mul_pos hk hk1) (by nlinarith)
              linarith
        linarith [show (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ by positivity]
  have hsq_le : ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ENNReal.ofReal 2 := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    exact (Finset.sum_le_sum_of_subset hN).trans <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact ENNReal.ofReal_le_ofReal (htel N)
  refine (tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_).trans hsq_le
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hn
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])

private theorem tsum_int_one_div_one_add_sq_sq_le_five :
    ∑' q : ℤ, ENNReal.ofReal (1 / (1 + (q : ℝ) ^ 2) ^ 2) ≤ ENNReal.ofReal 5 := by
  let e : ℤ ≃ (Unit ⊕ (Bool × ℕ)) :=
    { toFun := fun q ↦
        if q = 0 then Sum.inl ()
        else if 0 < q then Sum.inr (true, (q - 1).toNat)
        else Sum.inr (false, (-q - 1).toNat)
      invFun := fun
        | Sum.inl () => 0
        | Sum.inr (true, n) => (n : ℤ) + 1
        | Sum.inr (false, n) => -((n : ℤ) + 1)
      left_inv := fun q ↦ by dsimp only; split_ifs <;> dsimp only <;> omega
      right_inv := fun
        | Sum.inl () => by simp
        | Sum.inr (false, n) => by
            dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2; omega
        | Sum.inr (true, n) => by
            dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2; omega }
  rw [← e.symm.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    tsum_fintype, tsum_prod', tsum_bool]
  have h0 : ∑ _u : Unit, ENNReal.ofReal (1 / (1 + (e.symm (Sum.inl ()) : ℝ) ^ 2) ^ 2) =
      ENNReal.ofReal 1 := by simp [e]
  have hside (b : Bool) :
      ∑' n : ℕ, ENNReal.ofReal (1 / (1 + (e.symm (Sum.inr (b, n)) : ℝ) ^ 2) ^ 2) ≤
        ENNReal.ofReal 2 := by
    refine (tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_).trans
      tsum_one_div_succ_pow_four_le_two
    have hsq : (e.symm (Sum.inr (b, n)) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      cases b
      · simp [e]; ring
      · simp [e]
    rw [hsq, one_div]
    exact inv_anti₀ (by positivity)
      ((by ring : ((n + 1 : ℕ) : ℝ) ^ 4 = (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2).trans_le
        (pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2))
  rw [h0]
  exact (add_le_add le_rfl (add_le_add (hside false) (hside true))).trans_eq <| by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private theorem univarFaberDiffSymbol_small_bound (j : ℕ) (m : ℤ) :
    ‖univarFaberDiffSymbol (j : ℤ) m‖ ^ 2 / (1 + (m : ℝ) ^ 2) ^ 2 ≤
      64 * (2 : ℝ) ^ (-(4 * (j : ℤ))) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpow4 : (((2 : ℝ) ^ j) ^ 4)⁻¹ = (2 : ℝ) ^ (-(4 * (j : ℤ))) := by
    rw [zpow_neg, show (4 * (j : ℤ)) = ((j * 4 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
  rw [norm_univarFaberDiffSymbol (Int.natCast_nonneg j), Int.toNat_natCast]
  have hsin : |Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))| ≤
      2 * |(m : ℝ)| / (2 : ℝ) ^ j := by
    have h2j1 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    calc |Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))|
        ≤ |Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1)| := Real.abs_sin_le_abs
      _ = Real.pi / 2 * |(m : ℝ)| / (2 : ℝ) ^ j := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h2j1, pow_succ]; ring
      _ ≤ 2 * |(m : ℝ)| / (2 : ℝ) ^ j := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)) h2j_pos.le
  have hnum : (2 * (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2) ^ 2 ≤
      64 * ((m : ℝ) ^ 2) ^ 2 / ((2 : ℝ) ^ j) ^ 4 := by
    have hsin2 : (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2 ≤
        4 * (m : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 2 := by
      calc (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2
          = |Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |(m : ℝ)| / (2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
        _ = 4 * |(m : ℝ)| ^ 2 / ((2 : ℝ) ^ j) ^ 2 := by rw [div_pow, mul_pow]; ring
        _ = 4 * (m : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 2 := by rw [sq_abs]
    calc (2 * (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2) ^ 2
        ≤ (2 * (4 * (m : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsin2 zero_le_two) 2
      _ = 64 * ((m : ℝ) ^ 2) ^ 2 / ((2 : ℝ) ^ j) ^ 4 := by ring
  have hdiv_le : ((m : ℝ) ^ 2) ^ 2 / (1 + (m : ℝ) ^ 2) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2)
  calc (2 * (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2) ^ 2 / (1 + (m : ℝ) ^ 2) ^ 2
      ≤ (64 * ((m : ℝ) ^ 2) ^ 2 / ((2 : ℝ) ^ j) ^ 4) / (1 + (m : ℝ) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 64 * (((2 : ℝ) ^ j) ^ 4)⁻¹ * (((m : ℝ) ^ 2) ^ 2 / (1 + (m : ℝ) ^ 2) ^ 2) := by ring
    _ ≤ 64 * (((2 : ℝ) ^ j) ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = 64 * (2 : ℝ) ^ (-(4 * (j : ℤ))) := by rw [mul_one, hpow4]

private theorem univarFaberDiffSymbol_tail_bound (j : ℕ) {m : ℤ} {n : ℕ}
    (habs : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j ≤ |(m : ℝ)|) :
    ‖univarFaberDiffSymbol (j : ℤ) m‖ ^ 2 / (1 + (m : ℝ) ^ 2) ^ 2 ≤
      4 * (2 : ℝ) ^ (-(4 * (j : ℤ))) * (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
  have hpow4 : (((2 : ℝ) ^ j) ^ 4)⁻¹ = (2 : ℝ) ^ (-(4 * (j : ℤ))) := by
    rw [zpow_neg, show (4 * (j : ℤ)) = ((j * 4 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
  rw [norm_univarFaberDiffSymbol (Int.natCast_nonneg j), Int.toNat_natCast]
  have hnum : (2 * (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2) ^ 2 ≤ 4 := by
    nlinarith [Real.sin_sq_le_one (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1)),
      sq_nonneg (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1)))]
  have hden : (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) ^ 4 ≤ (1 + (m : ℝ) ^ 2) ^ 2 := by
    have hsq : (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) ^ 2 ≤ 1 + (m : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) habs 2).trans (by rw [sq_abs]; linarith)
    exact (by ring : (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) ^ 4 =
      ((((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) ^ 2) ^ 2).trans_le (pow_le_pow_left₀ (sq_nonneg _) hsq 2)
  calc (2 * (Real.sin (Real.pi * (m : ℝ) / (2 : ℝ) ^ (j + 1))) ^ 2) ^ 2 / (1 + (m : ℝ) ^ 2) ^ 2
      ≤ 4 / (1 + (m : ℝ) ^ 2) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 4 / (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) ^ 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 4 * (2 : ℝ) ^ (-(4 * (j : ℤ))) * (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
        rw [← hpow4, mul_pow, div_eq_mul_inv, mul_inv]; ring

/-- **Univariate aliased second-difference decay** (`(2)`):
for every `j: ℕ` and `0 ≤ r < 2 ^ j`,
`∑_{q ∈ ℤ} |μ_j(r + 2^j q)|² / (1 + (r + 2^j q)²)² ≤ 144 * 2^(-4 j)`. -/
theorem tsum_univarFaberDiffSymbol_div_le (j : ℕ) {r : ℕ} (hr : r < 2 ^ j) :
    ∑' q : ℤ,
      ENNReal.ofReal (‖univarFaberDiffSymbol (j : ℤ) ((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * q)‖ ^ 2 /
        (1 + (((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * q : ℤ) : ℝ) ^ 2) ^ 2) ≤
      ENNReal.ofReal (144 * (2 : ℝ) ^ (-(4 * (j : ℤ)))) := by
  let f : ℤ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (‖univarFaberDiffSymbol (j : ℤ) ((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * q)‖ ^ 2 /
      (1 + (((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * q : ℤ) : ℝ) ^ 2) ^ 2)
  let e : ℤ ≃ (Bool ⊕ (Bool × ℕ)) :=
    { toFun := fun q ↦
        if q = 0 then Sum.inl true
        else if q = -1 then Sum.inl false
        else if 0 < q then Sum.inr (true, (q - 1).toNat)
        else Sum.inr (false, (-q - 2).toNat)
      invFun := fun
        | Sum.inl true => 0
        | Sum.inl false => -1
        | Sum.inr (true, n) => (n : ℤ) + 1
        | Sum.inr (false, n) => -((n : ℤ) + 2)
      left_inv := fun q ↦ by dsimp only; split_ifs <;> dsimp only <;> omega
      right_inv := fun
        | Sum.inl b => by cases b <;> simp
        | Sum.inr (false, n) => by
            dsimp only
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            congr 2; omega
        | Sum.inr (true, n) => by
            dsimp only
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            congr 2; omega }
  change ∑' q : ℤ, f q ≤ _
  rw [← e.symm.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    tsum_bool, tsum_prod', tsum_bool]
  have hsmall (b : Bool) : f (e.symm (Sum.inl b)) ≤
      ENNReal.ofReal (64 * (2 : ℝ) ^ (-(4 * (j : ℤ)))) :=
    ENNReal.ofReal_le_ofReal (univarFaberDiffSymbol_small_bound j _)
  have htail (b : Bool) : ∑' n : ℕ, f (e.symm (Sum.inr (b, n))) ≤
      ENNReal.ofReal (8 * (2 : ℝ) ^ (-(4 * (j : ℤ)))) := by
    have hterm (n : ℕ) : f (e.symm (Sum.inr (b, n))) ≤
        ENNReal.ofReal (4 * (2 : ℝ) ^ (-(4 * (j : ℤ)))) *
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (univarFaberDiffSymbol_tail_bound j ?_)
      cases b
      · simp only [e, Equiv.coe_fn_symm_mk]
        have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hr.le
        have hle : (((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * -((n : ℤ) + 2) : ℤ) : ℝ) ≤
            -(((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j) := by push_cast; nlinarith
        exact (by linarith : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j ≤
          -(((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * -((n : ℤ) + 2) : ℤ) : ℝ)).trans (neg_le_abs _)
      · simp only [e, Equiv.coe_fn_symm_mk]
        have hge : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j ≤
            (((r : ℤ) + ((2 ^ j : ℕ) : ℤ) * ((n : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
        exact hge.trans (le_abs_self _)
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul_right tsum_one_div_succ_pow_four_le_two _).trans_eq <| by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have h2p : 0 ≤ (2 : ℝ) ^ (-(4 * (j : ℤ))) := zpow_nonneg zero_le_two _
  refine (add_le_add (add_le_add (hsmall false) (hsmall true))
    (add_le_add (htail false) (htail true))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **`H^2_mix` second-difference `L²` bound** (`(3)`):
for every `j: Fin d → ℤ` with `∀ i, -1 ≤ j i`, and every continuous `f` with
`‖f‖_{H^2_mix} < ∞`,
`2 ^ (3 * ∑ i, j i) * ∑ k ∈ 𝔹_j, |d_{j, k}(f)|² ≤ 144 ^ d * ‖f‖_{H^2_mix}²`. -/
theorem mixedSobolev_two_secondDiff_l2_bound (j : Fin d → ℤ) (hj : ∀ i : Fin d, -1 ≤ j i)
    {f : UnitAddTorus (Fin d) → ℝ} (hf_cont : Continuous f) (hf : mixedSobolevENorm 2 f ≠ ⊤) :
    (2 : ℝ) ^ (3 * ∑ i : Fin d, j i) *
        ∑ k ∈ mixedFaberGridBox j, |mixedSecondDiffCoeff j k f| ^ 2 ≤
      (144 : ℝ) ^ d * (mixedSobolevENorm 2 f).toReal ^ 2 := by
  let N : Fin d → ℕ := fun i ↦ faberGridSize (j i)
  let B : Fin d → ℝ := fun i ↦ if j i < 0 then 5 else 144 * (2 : ℝ) ^ (-(4 * (j i).toNat : ℤ))
  have hB (i : Fin d) : 0 ≤ B i := by dsimp only [B]; split_ifs <;> positivity
  have hμ (i : Fin d) (r : ℕ) (hr : r < N i) :
      ∑' q : ℤ, ENNReal.ofReal (‖univarFaberDiffSymbol (j i) ((r : ℤ) + (N i : ℤ) * q)‖ ^ 2 /
        (1 + (((r : ℤ) + (N i : ℤ) * q : ℤ) : ℝ) ^ 2) ^ (2 : ℝ)) ≤ ENNReal.ofReal (B i) := by
    dsimp only [B, N] at hr ⊢
    by_cases hneg : j i < 0
    · rw [ite_eq_left hneg]
      have hNi : faberGridSize (j i) = 1 := by rw [faberGridSize_def, ite_eq_left hneg]
      have hr0 : r = 0 := by rw [hNi] at hr; omega
      subst hr0
      refine (le_of_eq (tsum_congr fun q ↦ ?_)).trans tsum_int_one_div_one_add_sq_sq_le_five
      rw [hNi, univarFaberDiffSymbol_def, ite_eq_left hneg]; simp
    · rw [ite_eq_right hneg]
      have hjeq : ((j i).toNat : ℤ) = j i := Int.toNat_of_nonneg (not_lt.1 hneg)
      have hNi : faberGridSize (j i) = 2 ^ (j i).toNat := by
        rw [faberGridSize_def, ite_eq_right hneg]
      rw [hNi] at hr ⊢
      simpa only [hjeq, Real.rpow_two] using tsum_univarFaberDiffSymbol_div_le (j i).toNat hr
  have hali := sum_aliased_multiplier_sq_le (s := 2) N
    (fun i ↦ one_le_faberGridSize (j i)) (fun i ↦ univarFaberDiffSymbol (j i)) B hB hμ hf
  have hsum_eq :
      ∑ k ∈ mixedFaberGridBox j, |mixedSecondDiffCoeff j k f| ^ 2 =
        ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (N i)),
          ‖∑' m : Fin d → ℤ,
            mFourierCoeff (fun z ↦ (f z : ℂ)) m *
              (∏ i : Fin d, univarFaberDiffSymbol (j i) (m i)) *
              ∏ i : Fin d,
                AddCircle.fourier (m i) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)‖ ^ 2 := by
    rw [mixedFaberGridBox_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mixedSecondDiffCoeff_eq_tsum_mFourierCoeff (s := 2) (by norm_num) j k hf_cont hf,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hsum_eq]
  have hprod_le : (2 : ℝ) ^ (3 * ∑ i : Fin d, j i) * (∏ i : Fin d, (N i : ℝ) * B i) ≤
      (144 : ℝ) ^ d := by
    have hpow_prod : (2 : ℝ) ^ (3 * ∑ i : Fin d, j i) = ∏ i : Fin d, (2 : ℝ) ^ (3 * j i) := by
      rw [Finset.mul_sum, ← Real.rpow_intCast]; push_cast; rw [Real.rpow_sum_of_pos two_pos]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show (3 : ℝ) * (j i : ℝ) = ((3 * j i : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    rw [hpow_prod, ← Finset.prod_mul_distrib,
      show (144 : ℝ) ^ d = ∏ _i : Fin d, (144 : ℝ) by simp]
    refine Finset.prod_le_prod₀ (g := fun _ ↦ (144 : ℝ)) (fun i _ ↦ by positivity) fun i _ ↦ ?_
    dsimp only [N, B]
    by_cases hneg : j i < 0
    · have hji : j i = -1 := by have := hj i; omega
      rw [ite_eq_left hneg, faberGridSize_def, ite_eq_left hneg, hji]; norm_num
    · have hjeq : ((j i).toNat : ℤ) = j i := Int.toNat_of_nonneg (not_lt.1 hneg)
      rw [ite_eq_right hneg, faberGridSize_def, ite_eq_right hneg]
      have hcast : ((2 ^ (j i).toNat : ℕ) : ℝ) = (2 : ℝ) ^ (j i) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hjeq]
      rw [hcast, hjeq]
      exact le_of_eq <| calc
        (2 : ℝ) ^ (3 * j i) * ((2 : ℝ) ^ j i * (144 * (2 : ℝ) ^ (-(4 * j i))))
            = 144 * ((2 : ℝ) ^ (3 * j i) * (2 : ℝ) ^ j i * (2 : ℝ) ^ (-(4 * j i))) := by ring
        _ = 144 * (2 : ℝ) ^ (3 * j i + j i + -(4 * j i)) := by
            rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
        _ = 144 := by rw [show 3 * j i + j i + -(4 * j i) = 0 by ring, zpow_zero, mul_one]
  calc (2 : ℝ) ^ (3 * ∑ i : Fin d, j i) *
        ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (N i)),
          ‖∑' m : Fin d → ℤ,
            mFourierCoeff (fun z ↦ (f z : ℂ)) m *
              (∏ i : Fin d, univarFaberDiffSymbol (j i) (m i)) *
              ∏ i : Fin d,
                AddCircle.fourier (m i) (((k i : ℝ) / (N i : ℝ) : ℝ) : UnitAddCircle)‖ ^ 2
      ≤ ((2 : ℝ) ^ (3 * ∑ i : Fin d, j i) * (∏ i : Fin d, (N i : ℝ) * B i)) *
          (mixedSobolevENorm 2 f).toReal ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hali (zpow_nonneg zero_le_two _)
    _ ≤ (144 : ℝ) ^ d * (mixedSobolevENorm 2 f).toReal ^ 2 :=
        mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)

/-- Square-root form of the `H^2_mix` second-difference `L²` bound:
`2 ^ (3 * (∑ i, j i) / 2) * (∑ k ∈ 𝔹_j, |d_{j, k}(f)|²) ^ (1 / 2) ≤ 12 ^ d * ‖f‖_{H^2_mix}`. -/
theorem mixedSobolev_two_secondDiff_l2_sqrt_bound (j : Fin d → ℤ) (hj : ∀ i : Fin d, -1 ≤ j i)
    {f : UnitAddTorus (Fin d) → ℝ} (hf_cont : Continuous f) (hf : mixedSobolevENorm 2 f ≠ ⊤) :
    (2 : ℝ) ^ ((3 : ℝ) * (∑ i : Fin d, (j i : ℝ)) / 2) *
        Real.sqrt (∑ k ∈ mixedFaberGridBox j, |mixedSecondDiffCoeff j k f| ^ 2) ≤
      (12 : ℝ) ^ d * (mixedSobolevENorm 2 f).toReal := by
  have hsq : ((2 : ℝ) ^ ((3 : ℝ) * (∑ i : Fin d, (j i : ℝ)) / 2) *
        Real.sqrt (∑ k ∈ mixedFaberGridBox j, |mixedSecondDiffCoeff j k f| ^ 2)) ^ 2 ≤
      ((12 : ℝ) ^ d * (mixedSobolevENorm 2 f).toReal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
      show (3 : ℝ) * (∑ i : Fin d, (j i : ℝ)) / 2 * (2 : ℕ) =
        ((3 * ∑ i : Fin d, j i : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, show ((12 : ℝ) ^ d) ^ 2 = (144 : ℝ) ^ d by
        rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num]
    exact mixedSobolev_two_secondDiff_l2_bound j hj hf_cont hf
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) ENNReal.toReal_nonneg)

end SecondDifferenceBounds

/-! ### Positive and Negative Witnesses -/

section SobolevWitnesses

/-- **Positive witness**: every constant function belongs to `H^s_mix(𝕋^d)` for every `s : ℝ`. -/
theorem memMixedSobolev_const (s : ℝ) (c : ℝ) :
    MemMixedSobolev s (fun _ : UnitAddTorus (Fin d) ↦ c) :=
  (memMixedSobolev_iff_memMixedBesov_two_two isDyadicUnityDecomp_canonical s _).2
    (memMixedBesov_const isDyadicUnityDecomp_canonical s 2 (by norm_num) c)

/-- **Positive witness**: every smooth periodic function belongs to `H^s_mix(𝕋^d)` for every
`s : ℝ`. -/
theorem memMixedSobolev_of_smooth (s : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : (fun x ↦ (f x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    MemMixedSobolev s f :=
  (memMixedSobolev_iff_memMixedBesov_two_two isDyadicUnityDecomp_canonical s f).2
    (memMixedBesov_of_smooth isDyadicUnityDecomp_canonical s 2 (by norm_num) hf)

/-- **Negative witness**: the continuous lacunary cosine series `lacunaryCosine` on
`UnitAddTorus (Fin 1)` does not belong to `H^2_mix(𝕋)`. -/
theorem not_memMixedSobolev_lacunaryCosine :
    ¬ MemMixedSobolev 2 lacunaryCosine := fun h ↦
  not_memMixedBesov_lacunaryCosine
    ((memMixedSobolev_iff_memMixedBesov_two_two isDyadicUnityDecomp_canonical 2 _).1 h)

end SobolevWitnesses

end

end UnitAddTorus
