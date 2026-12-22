module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.NumberField.LandauAbelSummation
import PaperLib.NumberTheory.NumberField.LandauForwardDiff
import PaperLib.NumberTheory.NumberField.LandauMellinIntegral
import PaperLib.NumberTheory.NumberField.LandauRieszContour
import PaperLib.NumberTheory.NumberField.LandauRieszSplit
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus

/-!
# Riesz-Mean Contour Shifts and Landau's Remainder Bound

This module completes the proof of Landau's ideal-counting theorem (Landau 1918, 1949;
Narkiewicz 1974) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_landau_of_support_empty`:
  proving
  $$\mathcal{H}_K^{\mathfrak{m}}(x; c) - \rho_K^{\mathfrak{m}}\, x
    = O\!\left(x^{1 - \frac{2}{d + 1}}\right) \qquad (x \to \infty)$$
  for every number field $K$ of degree $d \ge 2$ and every modulus $\mathfrak{m}$ with empty
  finite support ($\mathfrak{m}_0 = (1)$, including $\mathfrak{m} = (1)$ and
  $\mathfrak{m} = \mathfrak{m}_\infty^{\mathrm{full}}$).

## Main results

* `PaperLib.NumberField.isBigO_rayClassIdealCountingFunction_sub_landau_of_support_empty`:
  Landau–Narkiewicz $O(x^{1 - 2 / (d + 1)})$ remainder bound for $d \ge 2$ and
  $\mathfrak{m}.\mathrm{support} = \emptyset$.

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter MeasureTheory PaperLib.LSeries Real Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField

namespace PaperLib.NumberField

section LandauMainProof

private noncomputable def realIterStep (n : ℕ) (h : ℝ) : ℕ → ℝ → ℝ
  | 0, y => if (n : ℝ) ≤ y then 1 else 0
  | m + 1, y => ∫ u in (0 : ℝ)..h, realIterStep n h m (y + u)

private lemma realIterStep_props (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    Monotone (realIterStep n h m) ∧
      (∀ y : ℝ, 0 ≤ realIterStep n h m y ∧ realIterStep n h m y ≤ h ^ m) ∧
      (∀ y : ℝ, (n : ℝ) ≤ y → realIterStep n h m y = h ^ m) ∧
      (∀ y : ℝ, iterIntervalIntegral m h (fun t : ℝ ↦ if (n : ℝ) ≤ t then (1 : ℂ) else 0) y =
        (realIterStep n h m y : ℂ)) := by
  induction m with
  | zero =>
      refine ⟨fun y₁ y₂ hy ↦ by
          dsimp only [realIterStep]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (h1.trans hy) h2
          · exact zero_le_one
          · exact le_rfl,
        fun y ↦ by dsimp only [realIterStep]; split_ifs <;> norm_num,
        fun y hy ↦ by simp [realIterStep, hy],
        fun y ↦ by
          dsimp only [realIterStep, iterIntervalIntegral_zero]
          split_ifs with h1 <;> simp [h1]⟩
  | succ m ih =>
      obtain ⟨ih_mono, ih_bd, ih_ge, ih_eq⟩ := ih
      have hint (y : ℝ) : IntervalIntegrable (fun u : ℝ ↦ realIterStep n h m (y + u)) volume 0 h :=
        (ih_mono.comp (monotone_const.add monotone_id)).intervalIntegrable
      refine ⟨fun y₁ y₂ hy ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
      · simp only [realIterStep]
        exact intervalIntegral.integral_mono_on hh (hint y₁) (hint y₂) fun u _ ↦
          ih_mono (by linarith)
      · simp only [realIterStep]
        constructor
        · exact intervalIntegral.integral_nonneg hh fun u _ ↦ (ih_bd (y + u)).1
        · have hle : ∫ u in (0 : ℝ)..h, realIterStep n h m (y + u) ≤
              ∫ _u in (0 : ℝ)..h, h ^ m :=
            intervalIntegral.integral_mono_on hh (hint y) intervalIntegrable_const fun u _ ↦
              (ih_bd (y + u)).2
          refine hle.trans_eq ?_
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, pow_succ']
      · simp only [realIterStep]
        have hcongr : ∫ u in (0 : ℝ)..h, realIterStep n h m (y + u) =
            ∫ _u in (0 : ℝ)..h, h ^ m := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hh] at hu
          exact ih_ge (y + u) (by linarith [hu.1])
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, pow_succ']
      · simp only [realIterStep, iterIntervalIntegral_succ]
        have hcongr : ∫ u in (0 : ℝ)..h, iterIntervalIntegral m h
              (fun t : ℝ ↦ if (n : ℝ) ≤ t then (1 : ℂ) else 0) (y + u) =
            ∫ u in (0 : ℝ)..h, (realIterStep n h m (y + u) : ℂ) :=
          intervalIntegral.integral_congr fun u _ ↦ ih_eq (y + u)
        rw [hcongr, intervalIntegral.integral_ofReal]

private lemma normCoeff_rayClassCoeff_eq_ofReal {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (n : ℕ) :
    ∃ u : ℝ, 0 ≤ u ∧ (normCoeff K (rayClassCoeff 𝔪 c)) n = (u : ℂ) := by
  classical
  refine ⟨∑ I ∈ Ideal.absNormFiber (𝓞 K) n,
    (if ∃ (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))),
        idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c then (1 : ℝ) else 0),
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num, ?_⟩
  rw [normCoeff_eq_sum_absNormFiber]
  push_cast
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [rayClassCoeff_apply]
  split_ifs <;> simp

private lemma riesz_fwdDiff_sandwich
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (c : RayClassGroup 𝔪)
    {r : ℕ} (hr : 1 ≤ r) {x h : ℝ} (hh : 0 < h) (hx : (r : ℝ) * h ≤ x) :
    let R_r : ℝ → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (normCoeff K (rayClassCoeff 𝔪 c)) n * (((y - (n : ℝ)) ^ r : ℝ) : ℂ)
    (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h)).re ≤
        h ^ r * (rayClassIdealCountingFunction 𝔪 c x : ℝ) ∧
      h ^ r * (rayClassIdealCountingFunction 𝔪 c x : ℝ) ≤
        (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x).re := by
  classical
  dsimp only
  let R_r (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
    (normCoeff K (rayClassCoeff 𝔪 c)) n * (((y - (n : ℝ)) ^ r : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := by omega
  have hrep : ∀ {x' : ℝ} {M : ℕ}, 0 ≤ x' → ⌊x' + (r : ℝ) * h⌋₊ ≤ M →
      ((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x' =
        ∑ n ∈ Finset.Icc 1 M,
          (normCoeff K (rayClassCoeff 𝔪 c)) n * (realIterStep n h r x' : ℂ) := by
    intro x' M hx' hxM
    have hR_eq : ∀ j ≤ r,
        R_r (x' + (j : ℝ) * h) = ∑ n ∈ Finset.Icc 1 M,
          (normCoeff K (rayClassCoeff 𝔪 c)) n *
            ((max ((x' + (j : ℝ) * h) - (n : ℝ)) 0 ^ r : ℝ) : ℂ) := fun j hj ↦ by
      set y : ℝ := x' + (j : ℝ) * h
      have hy_nn : 0 ≤ y := by positivity
      have hy_le : y ≤ x' + (r : ℝ) * h := by
        have : (j : ℝ) * h ≤ (r : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le
        linarith
      have hfl_le : ⌊y⌋₊ ≤ M := (Nat.floor_mono hy_le).trans hxM
      have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hfl_le
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_le : (n : ℝ) ≤ y :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy_nn)
        rw [max_eq_left (sub_nonneg.mpr hn_le)]
      · intro n hnM hn_not
        have hgt : ⌊y⌋₊ < n := by
          rw [Finset.mem_Icc] at hn_not
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnM).1
          omega
        have hlt_real : y < (n : ℝ) := (Nat.floor_lt hy_nn).mp hgt
        rw [max_eq_right (sub_nonpos.mpr hlt_real.le), zero_pow hr_ne]
        simp
    have hfd_sum : realFwdDiff r h R_r x' =
        realFwdDiff r h (fun y ↦ ∑ n ∈ Finset.Icc 1 M,
          (normCoeff K (rayClassCoeff 𝔪 c)) n * ((max (y - (n : ℝ)) 0 ^ r : ℝ) : ℂ)) x' := by
      rw [realFwdDiff_def, realFwdDiff_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hR_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hfd_sum, realFwdDiff_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [realFwdDiff_const_mul, mul_left_comm, realFwdDiff_max_sub_pow_eq_integral hr hh,
      (realIterStep_props n hh.le r).2.2.2]
  have hx_nn : 0 ≤ x := by linarith [show 0 ≤ (r : ℝ) * h by positivity]
  have hcount : (rayClassIdealCountingFunction 𝔪 c x : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (normCoeff K (rayClassCoeff 𝔪 c)) n :=
    rayClassIdealCountingFunction_eq_sum_Icc_normCoeff 𝔪 c hx_nn
  let u (n : ℕ) : ℝ := ((normCoeff K (rayClassCoeff 𝔪 c)) n).re
  have hu_spec : ∀ n : ℕ, 0 ≤ u n ∧ (normCoeff K (rayClassCoeff 𝔪 c)) n = (u n : ℂ) := fun n ↦ by
    obtain ⟨v, hv_nn, hv_eq⟩ := normCoeff_rayClassCoeff_eq_ofReal 𝔪 c n
    have hvu : u n = v := by dsimp only [u]; rw [hv_eq]; simp
    exact ⟨hvu ▸ hv_nn, hvu ▸ hv_eq⟩
  have hcount_re : (rayClassIdealCountingFunction 𝔪 c x : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n := by
    have := congrArg Complex.re hcount
    simpa [u] using this
  constructor
  · have hx'_nn : 0 ≤ x - (r : ℝ) * h := sub_nonneg.mpr hx
    have hfl_le : ⌊(x - (r : ℝ) * h) + (r : ℝ) * h⌋₊ ≤ ⌊x⌋₊ := by
      rw [sub_add_cancel]
    rw [hrep hx'_nn hfl_le]
    have hre_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (normCoeff K (rayClassCoeff 𝔪 c)) n * (realIterStep n h r (x - (r : ℝ) * h) : ℂ)).re =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u n * realIterStep n h r (x - (r : ℝ) * h) := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [(hu_spec n).2, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq, hcount_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [mul_comm (h ^ r)]
    exact mul_le_mul_of_nonneg_left ((realIterStep_props n hh.le r).2.1 _).2 (hu_spec n).1
  · rw [hrep hx_nn le_rfl]
    have hre_eq : (∑ n ∈ Finset.Icc 1 ⌊x + (r : ℝ) * h⌋₊,
        (normCoeff K (rayClassCoeff 𝔪 c)) n * (realIterStep n h r x : ℂ)).re =
        ∑ n ∈ Finset.Icc 1 ⌊x + (r : ℝ) * h⌋₊, u n * realIterStep n h r x := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [(hu_spec n).2, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq, hcount_re, Finset.mul_sum]
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + (r : ℝ) * h⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono
        (by linarith [show 0 ≤ (r : ℝ) * h by positivity]))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
      mul_nonneg (hu_spec n).1 ((realIterStep_props n hh.le r).2.1 _).1).trans_eq' ?_
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_nn)
    rw [(realIterStep_props n hh.le r).2.2.1 x hn_le, mul_comm]

private lemma card_rayClassCharacter_eq_of_support_empty {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅) :
    let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
    let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
    Fintype.card (RayClassCharacter 𝔪) = Fintype.card (RayClassGroup 𝔪) := by
  classical
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
  have h := rayClassCharacter_normCoeff_orthog hsupp (1 : RayClassGroup 𝔪) 1
  have hnf : Ideal.absNormFiber (𝓞 K) 1 = {1} := Ideal.absNormFiber_one (𝓞 K)
  have h1 : ∀ χ : RayClassCharacter 𝔪,
      (χ (1 : RayClassGroup 𝔪) : ℂ)⁻¹ *
        (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) 1 = 1 := by
    intro χ
    rw [map_one, Units.val_one, inv_one, one_mul, normCoeff_eq_sum_absNormFiber, hnf,
      Finset.sum_singleton]
    simp [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
  have h2 : (normCoeff K (rayClassCoeff 𝔪 (1 : RayClassGroup 𝔪))) 1 = 1 := by
    rw [normCoeff_eq_sum_absNormFiber, hnf, Finset.sum_singleton, rayClassCoeff_apply]
    have hcop : 𝔪.IsCoprimeTo ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) :=
      Modulus.isCoprimeTo_iff.mpr ⟨one_ne_zero, fun _ hv ↦ by simp [hsupp] at hv⟩
    have hid : idealClass 𝔪 ⟨1, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ = 1 := by
      change idealClass 𝔪 1 = 1; exact map_one _
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨hcop, hid⟩ h0]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h2] at h
  have hcard_ne : (Fintype.card (RayClassGroup 𝔪) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hC : (Fintype.card (RayClassCharacter 𝔪) : ℂ) = (Fintype.card (RayClassGroup 𝔪) : ℂ) := by
    rw [inv_mul_eq_one₀ hcard_ne] at h
    exact h.symm
  exact_mod_cast hC

/-- **Landau–Narkiewicz ideal-counting remainder bound** for every number field $K$ of degree
$d = [K : \mathbb{Q}] \ge 2$ and every modulus $\mathfrak{m}$ with empty finite support
($\mathfrak{m}_0 = (1)$):
$$\mathcal{H}_K^{\mathfrak{m}}(x; c) - \rho_K^{\mathfrak{m}}\, x
  = O\!\left(x^{1 - \frac{2}{d + 1}}\right) \qquad (x \to \infty).$$ -/
theorem isBigO_rayClassIdealCountingFunction_sub_landau_of_support_empty
    {K : Type*} [Field K] [NumberField K] (hd : 2 ≤ Module.finrank ℚ K)
    {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅) (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c x : ℝ) - rayClassIdealMainTerm 𝔪 * x)
      =O[atTop] fun x : ℝ ↦ x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  classical
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
  set d : ℕ := Module.finrank ℚ K
  let r : ℕ := d + 1
  have hr : 1 ≤ r := by omega
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set θ : ℝ := 1 - 2 / ((d : ℝ) + 1)
  have hθ_pos : 0 < θ := by
    have : 2 / ((d : ℝ) + 1) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by
    have : 0 < 2 / ((d : ℝ) + 1) := by positivity
    dsimp only [θ]; linarith
  let C_lg_fn : RayClassCharacter 𝔪 → ℝ := fun χ ↦
    (landau_sum_tail_tsum_bound hd (PrimitiveRayClassCharacter.of χ)).choose
  let C_sm_fn : RayClassCharacter 𝔪 → ℝ := fun χ ↦
    (landau_sum_small_n_bound hd (PrimitiveRayClassCharacter.of χ)).choose
  let C_lg_max : ℝ := Finset.univ.sup' Finset.univ_nonempty C_lg_fn
  let C_sm_max : ℝ := Finset.univ.sup' Finset.univ_nonempty C_sm_fn
  have hC_lg_pos : 0 < C_lg_max := by
    obtain ⟨χ₀, _⟩ := Finset.univ_nonempty (α := RayClassCharacter 𝔪)
    exact lt_of_lt_of_le
      (landau_sum_tail_tsum_bound hd (PrimitiveRayClassCharacter.of χ₀)).choose_spec.1
      (Finset.le_sup' C_lg_fn (Finset.mem_univ χ₀))
  have hC_sm_pos : 0 < C_sm_max := by
    obtain ⟨χ₀, _⟩ := Finset.univ_nonempty (α := RayClassCharacter 𝔪)
    exact lt_of_lt_of_le
      (landau_sum_small_n_bound hd (PrimitiveRayClassCharacter.of χ₀)).choose_spec.1
      (Finset.le_sup' C_sm_fn (Finset.mem_univ χ₀))
  let C₀ : ℂ := ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
    ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * heckeLFunctionC χ 0
  let α_d : ℝ := 1 / 2 - 1 / (2 * (d : ℝ))
  have hα_pos : 0 < α_d := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [α_d]; linarith
  let exp_lg : ℝ := -1 / 2 - 3 / (2 * (d : ℝ))
  have hexp_lg_neg : exp_lg < 0 := by
    have : 0 < 3 / (2 * (d : ℝ)) := by positivity
    dsimp only [exp_lg]; linarith
  let B : ℝ := ((r : ℝ) / 2) * |rayClassIdealMainTerm 𝔪| + ‖C₀‖ +
    (2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)
  have hB_nn : 0 ≤ B := by positivity
  let X₀ : ℝ := max 4 ((2 * (r : ℝ)) ^ (((d : ℝ) + 1) / 2))
  refine IsBigO.of_bound B (eventually_atTop.mpr ⟨X₀, fun x hx ↦ ?_⟩)
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set h : ℝ := x ^ θ
  have hh_ge1 : 1 ≤ h := Real.one_le_rpow hx1 hθ_pos.le
  have hh_pos : 0 < h := zero_lt_one.trans_le hh_ge1
  have hrh : (r : ℝ) * h ≤ x / 2 := by
    have hpow_bd : (2 * (r : ℝ)) ^ (((d : ℝ) + 1) / 2) ≤ x := (le_max_right _ _).trans hx
    have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    have h2r_le : 2 * (r : ℝ) ≤ x ^ (2 / ((d : ℝ) + 1)) := by
      have h_eq : (2 * (r : ℝ)) =
          ((2 * (r : ℝ)) ^ (((d : ℝ) + 1) / 2)) ^ (2 / ((d : ℝ) + 1)) := by
        rw [← Real.rpow_mul hr_pos.le]
        have hexp : (((d : ℝ) + 1) / 2) * (2 / ((d : ℝ) + 1)) = 1 := by
          field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
        rw [hexp, Real.rpow_one]
      rw [h_eq]
      exact Real.rpow_le_rpow (by positivity) hpow_bd (by positivity)
    have hx_split : x = x ^ (2 / ((d : ℝ) + 1)) * h := by
      dsimp only [h, θ]
      rw [← Real.rpow_add hx_pos, show 2 / ((d : ℝ) + 1) + (1 - 2 / ((d : ℝ) + 1)) = 1 by ring,
        Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_right h2r_le hh_pos.le]
  set N : ℕ := ⌊h⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff _).mpr hh_ge1
  have hN_le : (N : ℝ) ≤ h := Nat.floor_le hh_pos.le
  have hh_le_2N : h ≤ 2 * (N : ℝ) := by
    have h1 : h < (N : ℝ) + 1 := Nat.lt_floor_add_one h
    have h2 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    linarith
  have hhalf_le_N : h / 2 ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hrh_le_x : (r : ℝ) * h ≤ x := by linarith
  let R_r (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
    (normCoeff K (rayClassCoeff 𝔪 c)) n * (((y - (n : ℝ)) ^ r : ℝ) : ℂ)
  have hbound_x' : ∀ x' : ℝ, x - (r : ℝ) * h ≤ x' → x' ≤ x →
      ‖((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x' -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x' : ℂ) +
            (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ)) * (h : ℂ) ^ r‖ ≤
        (‖C₀‖ + (2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) *
          h ^ (r + 1) := by
    intro x' hx'1 hx'2
    let tailTerm (χ : RayClassCharacter 𝔪) (n : ℕ) (y : ℝ) : ℂ :=
      if 1 ≤ n then
        ((normCoeff K (PrimitiveRayClassCharacter.of
            χ).character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction) n / (n : ℂ) ^ (r + 1)) *
          ((n * y : ℝ) : ℂ) ^ r *
          landauMellinIntegral (PrimitiveRayClassCharacter.of χ) r (-1 / 2) (n * y)
      else 0
    have hR_shift : ∀ j ≤ r,
        R_r (x' + (j : ℝ) * h) =
          (rayClassIdealMainTerm 𝔪 : ℂ) / ((r + 1 : ℕ) : ℂ) *
              ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ (r + 1) +
            C₀ * ((x' + (j : ℝ) * h : ℝ) : ℂ) ^ r +
            (r.factorial : ℂ) * ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
              ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
                ∑' n : ℕ, tailTerm χ n (x' + (j : ℝ) * h) := fun j _hj ↦ by
      have hy_ge1 : 1 ≤ x' + (j : ℝ) * h := by
        have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
        linarith [hx'1, hrh]
      exact rieszSum_eq_contour_shift_neg_half hsupp c hy_ge1
    have hfd_shift :
        realFwdDiff r h R_r x' =
          realFwdDiff r h (fun y : ℝ ↦
              (rayClassIdealMainTerm 𝔪 : ℂ) / ((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ (r + 1)) x' +
            realFwdDiff r h (fun y : ℝ ↦ C₀ * (y : ℂ) ^ r) x' +
            realFwdDiff r h (fun y : ℝ ↦
              (r.factorial : ℂ) * ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
                ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * ∑' n : ℕ, tailTerm χ n y) x' := by
      have heq : realFwdDiff r h R_r x' = realFwdDiff r h (fun y : ℝ ↦
          (rayClassIdealMainTerm 𝔪 : ℂ) / ((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ (r + 1) +
            C₀ * (y : ℂ) ^ r +
            (r.factorial : ℂ) * ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
              ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * ∑' n : ℕ, tailTerm χ n y) x' := by
        rw [realFwdDiff_def, realFwdDiff_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hR_shift j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [heq, realFwdDiff_add, realFwdDiff_add]
    have hmain_fd :
        ((r.factorial : ℂ))⁻¹ *
          realFwdDiff r h (fun y : ℝ ↦
            (rayClassIdealMainTerm 𝔪 : ℂ) / ((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ (r + 1)) x' =
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x' : ℂ) +
            (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ)) * (h : ℂ) ^ r := by
      rw [realFwdDiff_const_mul, realFwdDiff_pow_succ]
      have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
      have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [Nat.factorial_succ r, Nat.cast_mul]
      field_simp [hrfac, hr1]
    have hC0_fd :
        ((r.factorial : ℂ))⁻¹ * realFwdDiff r h (fun y : ℝ ↦ C₀ * (y : ℂ) ^ r) x' =
          C₀ * (h : ℂ) ^ r := by
      rw [realFwdDiff_const_mul, realFwdDiff_pow_self]
      have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
      field_simp [hrfac]
    have herr_fd :
        ((r.factorial : ℂ))⁻¹ *
          realFwdDiff r h (fun y : ℝ ↦
            (r.factorial : ℂ) * ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
              ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ * ∑' n : ℕ, tailTerm χ n y) x' =
          ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
            ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
              ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
                ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0) := by
      rw [realFwdDiff_const_mul, realFwdDiff_finset_sum]
      have hrfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hrfac, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [realFwdDiff_const_mul]
      congr 1
      refine realFwdDiff_tsum_split h x' (tailTerm χ) (fun y ↦ by simp [tailTerm]) fun j _hj ↦ ?_
      have hy_ge1 : 1 ≤ x' + (j : ℝ) * h := by
        have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
        linarith [hx'1, hrh]
      exact (landau_sum_tail_tsum_bound hd (PrimitiveRayClassCharacter.of χ)).choose_spec.2.1
        (x' + (j : ℝ) * h) hy_ge1
    rw [hfd_shift, mul_add, mul_add, hmain_fd, hC0_fd, herr_fd]
    have hdiff_simp :
        (((rayClassIdealMainTerm 𝔪 : ℂ) * (x' : ℂ) +
              (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ)) * (h : ℂ) ^ r +
            C₀ * (h : ℂ) ^ r +
            ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
              ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
                ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
                  ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0)) -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x' : ℂ) +
            (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ)) * (h : ℂ) ^ r =
        C₀ * (h : ℂ) ^ r +
          ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
            ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
              ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
                ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0) := by ring
    rw [hdiff_simp]
    have hchi_bd : ∀ χ : RayClassCharacter 𝔪,
        ‖(χ c : ℂ)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
            ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0)‖ ≤
          ((2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) * h ^ (r + 1) := by
      intro χ
      have hunit : ‖(χ c : ℂ)⁻¹‖ = 1 := by
        let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
        have hpow : (χ c : ℂ) ^ Fintype.card (RayClassGroup 𝔪) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
        have hnorm1 : ‖(χ c : ℂ)‖ = 1 := by
          have h1 : ‖(χ c : ℂ)‖ ^ Fintype.card (RayClassGroup 𝔪) = 1 := by
            rw [← norm_pow, hpow, norm_one]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ‖(χ c : ℂ)‖ ^ Fintype.card (RayClassGroup 𝔪) < 1 :=
              pow_lt_one₀ (norm_nonneg _) hlt Fintype.card_pos.ne'
            linarith
          · have : 1 < ‖(χ c : ℂ)‖ ^ Fintype.card (RayClassGroup 𝔪) :=
              one_lt_pow₀ hgt Fintype.card_pos.ne'
            linarith
        rw [norm_inv, hnorm1, inv_one]
      rw [norm_mul, hunit, one_mul]
      have hsm_raw := (landau_sum_small_n_bound hd
        (PrimitiveRayClassCharacter.of χ)).choose_spec.2 hx2 hh_pos hrh hN1 hx'1 hx'2
      have hsm_le_max : C_sm_fn χ ≤ C_sm_max := Finset.le_sup' C_sm_fn (Finset.mem_univ χ)
      have hlog_le : Real.log N ≤ (N : ℝ) ^ α_d / α_d :=
        Real.log_le_rpow_div (Nat.cast_nonneg N) hα_pos
      have hN_pow_le : (N : ℝ) ^ α_d ≤ h ^ α_d :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le hα_pos.le
      have h_pow_le : h ^ α_d ≤ h := by
        have h1 : 0 < 1 / (2 * (d : ℝ)) := by positivity
        exact Real.rpow_le_self_of_one_le hh_ge1 (by dsimp only [α_d]; linarith)
      have hxh_eq : x ^ α_d * h ^ α_d = h := by
        rw [← Real.mul_rpow hx_pos.le hh_pos.le]
        dsimp only [h, θ, α_d]
        have h1 : x * x ^ (1 - 2 / ((d : ℝ) + 1)) = x ^ (2 * (d : ℝ) / ((d : ℝ) + 1)) := by
          nth_rw 1 [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]
          congr 1; field_simp; ring
        rw [h1, ← Real.rpow_mul hx_pos.le]
        congr 1; field_simp; ring
      have hsm_term : 1 + Real.log N + x ^ α_d * (N : ℝ) ^ α_d ≤ (2 + 1 / α_d) * h := by
        have h1 : x ^ α_d * (N : ℝ) ^ α_d ≤ h := by
          calc x ^ α_d * (N : ℝ) ^ α_d ≤ x ^ α_d * h ^ α_d := by gcongr
            _ = h := hxh_eq
        have h2 : Real.log N ≤ (1 / α_d) * h := by
          calc Real.log N ≤ (N : ℝ) ^ α_d / α_d := hlog_le
            _ ≤ h ^ α_d / α_d := by gcongr
            _ ≤ h / α_d := by gcongr
            _ = (1 / α_d) * h := by ring
        linarith
      have hsm_bd : ‖∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x'‖ ≤
          (2 + 1 / α_d) * C_sm_max * h ^ (r + 1) := by
        refine hsm_raw.trans ?_
        calc C_sm_fn χ * h ^ r * (1 + Real.log N + x ^ α_d * (N : ℝ) ^ α_d)
            ≤ C_sm_max * h ^ r * ((2 + 1 / α_d) * h) := by gcongr
          _ = (2 + 1 / α_d) * C_sm_max * h ^ (r + 1) := by rw [pow_succ]; ring
      have hlg_raw := (landau_sum_tail_tsum_bound hd
        (PrimitiveRayClassCharacter.of χ)).choose_spec.2.2 hx2 hh_pos hrh hN1 hx'1 hx'2
      have hlg_le_max : C_lg_fn χ ≤ C_lg_max := Finset.le_sup' C_lg_fn (Finset.mem_univ χ)
      have hN_tail : (N : ℝ) ^ exp_lg ≤ (2 : ℝ) ^ (-exp_lg) * h ^ exp_lg := by
        have h1 : (N : ℝ) ^ exp_lg ≤ (h / 2) ^ exp_lg :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le_N hexp_lg_neg.le
        refine h1.trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hh_pos.le (by positivity),
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul two_pos.le, neg_one_mul, mul_comm]
      have hx_tail : x ^ ((r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) * h ^ exp_lg =
          h ^ (r + 1) := by
        dsimp only [h, θ, exp_lg]
        rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos,
          ← Real.rpow_natCast (x ^ (1 - 2 / ((d : ℝ) + 1))) (r + 1), ← Real.rpow_mul hx_pos.le]
        congr 1
        dsimp only [r]
        push_cast
        field_simp [hd_pos.ne']
        ring
      have hlg_bd : ‖∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0‖ ≤
          C_lg_max * (2 : ℝ) ^ (-exp_lg) * h ^ (r + 1) := by
        refine hlg_raw.trans ?_
        calc C_lg_fn χ * x ^ ((r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) *
              (N : ℝ) ^ exp_lg
            ≤ C_lg_max * x ^ ((r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) *
                ((2 : ℝ) ^ (-exp_lg) * h ^ exp_lg) := by gcongr
          _ = C_lg_max * (2 : ℝ) ^ (-exp_lg) *
                (x ^ ((r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2) / (d : ℝ)) * h ^ exp_lg) := by ring
          _ = C_lg_max * (2 : ℝ) ^ (-exp_lg) * h ^ (r + 1) := by rw [hx_tail]
      exact (norm_add_le _ _).trans ((add_le_add hsm_bd hlg_bd).trans_eq (by ring))
    have hcard_pos : (0 : ℝ) < (Fintype.card (RayClassGroup 𝔪) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have havg_bd : ‖((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
        ∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
            ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0)‖ ≤
        ((2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) * h ^ (r + 1) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_bd : ‖∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
            ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0)‖ ≤
          (Fintype.card (RayClassCharacter 𝔪) : ℝ) *
            (((2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) * h ^ (r + 1)) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun χ _ ↦ hchi_bd χ).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_eq : Fintype.card (RayClassCharacter 𝔪) = Fintype.card (RayClassGroup 𝔪) :=
        card_rayClassCharacter_eq_of_support_empty hsupp
      rw [hcard_eq] at hsum_bd
      calc (Fintype.card (RayClassGroup 𝔪) : ℝ)⁻¹ *
            ‖∑ χ : RayClassCharacter 𝔪, (χ c : ℂ)⁻¹ *
              ((∑ n ∈ Finset.Icc 1 N, realFwdDiff r h (tailTerm χ n) x') +
                ∑' n : ℕ, if N < n then realFwdDiff r h (tailTerm χ n) x' else 0)‖
          ≤ (Fintype.card (RayClassGroup 𝔪) : ℝ)⁻¹ *
              ((Fintype.card (RayClassGroup 𝔪) : ℝ) *
                (((2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) *
                  h ^ (r + 1))) := by gcongr
        _ = ((2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) * h ^ (r + 1) := by
            field_simp [hcard_pos.ne']
    have hC0_bd : ‖C₀ * (h : ℂ) ^ r‖ ≤ ‖C₀‖ * h ^ (r + 1) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh_pos.le, pow_succ]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hh_ge1)
        (norm_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hC0_bd havg_bd).trans_eq (by ring))
  have hsand := riesz_fwdDiff_sandwich c hr hh_pos hrh_le_x
  have hbx := hbound_x' x (by linarith [show 0 ≤ (r : ℝ) * h by positivity]) le_rfl
  have hbx_lo := hbound_x' (x - (r : ℝ) * h) le_rfl
    (by linarith [show 0 ≤ (r : ℝ) * h by positivity])
  have hup_err :
      (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x).re - rayClassIdealMainTerm 𝔪 * x * h ^ r ≤
        B * h ^ (r + 1) := by
    have h1 : (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x -
        ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r).re ≤
        ‖((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r‖ :=
      Complex.re_le_norm _
    have htri : ‖((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r‖ ≤
        (‖C₀‖ + (2 + 1 / α_d) * C_sm_max + C_lg_max * (2 : ℝ) ^ (-exp_lg)) * h ^ (r + 1) +
          ((r : ℝ) / 2) * |rayClassIdealMainTerm 𝔪| * h ^ (r + 1) := by
      have heq : ((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x -
            ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r =
          (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x -
            ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ) +
              (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ)) * (h : ℂ) ^ r) +
            (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ) ^ (r + 1) := by
        rw [pow_succ]; ring
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add hbx ?_)
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
        Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
        Real.norm_eq_abs]
      ring_nf; exact le_rfl
    have hre_eq : (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x -
        ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r).re =
        (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r x).re -
          rayClassIdealMainTerm 𝔪 * x * h ^ r := by
      simp [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_pow]
    rw [← hre_eq]
    exact h1.trans (htri.trans_eq (by dsimp only [B]; ring))
  have hlo_err :
      -(B * h ^ (r + 1)) ≤
        (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h)).re -
          rayClassIdealMainTerm 𝔪 * x * h ^ r := by
    have h1 : -‖((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h) -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r‖ ≤
        (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h) -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have htri : ‖((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h) -
          ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r‖ ≤ B * h ^ (r + 1) := by
      have heq : ((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h) -
            ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r =
          (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h) -
            ((rayClassIdealMainTerm 𝔪 : ℂ) * ((x - (r : ℝ) * h : ℝ) : ℂ) +
              (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ)) * (h : ℂ) ^ r) -
            (rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ) ^ (r + 1) := by
        push_cast; rw [pow_succ]; ring
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      have hterm2 : ‖(rayClassIdealMainTerm 𝔪 : ℂ) * ((r : ℂ) / 2) * (h : ℂ) ^ (r + 1)‖ ≤
          ((r : ℝ) / 2) * |rayClassIdealMainTerm 𝔪| * h ^ (r + 1) := by
        rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
          Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
          Real.norm_eq_abs]
        ring_nf; exact le_rfl
      exact (add_le_add hbx_lo hterm2).trans_eq (by dsimp only [B]; ring)
    have hre_eq : (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h) -
        ((rayClassIdealMainTerm 𝔪 : ℂ) * (x : ℂ)) * (h : ℂ) ^ r).re =
        (((r.factorial : ℂ))⁻¹ * realFwdDiff r h R_r (x - (r : ℝ) * h)).re -
          rayClassIdealMainTerm 𝔪 * x * h ^ r := by
      simp [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_pow]
    rw [← hre_eq]
    exact (neg_le_neg htri).trans h1
  have hhr_pos : 0 < h ^ r := pow_pos hh_pos r
  have hmain_abs :
      |((rayClassIdealCountingFunction 𝔪 c x : ℝ) - rayClassIdealMainTerm 𝔪 * x) * h ^ r| ≤
        B * h ^ (r + 1) := by
    rw [abs_le, sub_mul]
    exact ⟨hlo_err.trans (by linarith [hsand.1]), (by linarith [hsand.2] : _ ≤ _).trans hup_err⟩
  rw [abs_mul, abs_of_pos hhr_pos] at hmain_abs
  have hdiv : |(rayClassIdealCountingFunction 𝔪 c x : ℝ) - rayClassIdealMainTerm 𝔪 * x| ≤ B * h :=
    (mul_le_mul_iff_left₀ hhr_pos).mp (hmain_abs.trans_eq (by rw [pow_succ h r]; ring))
  simpa [Real.norm_eq_abs, h, θ, Real.norm_of_nonneg hh_pos.le] using hdiv

end LandauMainProof

end PaperLib.NumberField
