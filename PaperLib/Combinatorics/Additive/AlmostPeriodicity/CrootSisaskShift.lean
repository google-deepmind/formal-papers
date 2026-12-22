module

public import PaperLib.Combinatorics.Additive.BohrConvolution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.ZMod.Basic

/-!
# Translated-Subset Croot–Sisask $L^{2m}$ and Schoen–Sisask $L^\infty$ Almost-Periodicity

This module establishes translated-subset forms of the Croot–Sisask $L^{2m}$ and Schoen–Sisask
$L^\infty$ almost-periodicity theorems directly on the expectation-normalized operators of
`PaperLib.Combinatorics.Additive.BohrConvolution` (`AddChar.indicatorFun`,
`AddChar.normalizedIndicator`, `AddChar.IsProbDist`, `AddChar.expectInner`, `AddChar.expectLpNorm`,
`AddChar.expectLinfNorm`, `AddChar.expectConv`, `AddChar.diffConv`, `AddChar.iterExpectConv`, and
`AddChar.translateFun`).

Rather than weakening the almost-period set to a subset of `B - B`, the main theorems return a
large fiber `T ⊆ B` together with a basepoint `t₀ ∈ T` so that the translated subset
`X = T.image (fun b ↦ b - t₀) ⊆ B - B` satisfies the quantitative $L^{2m}$ and iterated $L^\infty$
almost-periodicity bounds, together with inner-product stability under probability kernels.

## Main results

* `PaperLib.AddChar.crootSisask_shift_even`: even-exponent Croot–Sisask $L^{2m}$ almost-periodicity
  returning a large fiber `T ⊆ B` and basepoint `t₀ ∈ T`.
* `PaperLib.AddChar.schoenSisask_linfty_shift`: Schoen–Sisask $L^\infty$ iterated-translation
  almost-periodicity for `diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂))
  (indicatorFun S)` with a translated fiber `T.image (fun b ↦ b - t₀)`.
* `PaperLib.AddChar.schoenSisask_linfty_shift_exp`: exponential-density form of
  `PaperLib.AddChar.schoenSisask_linfty_shift` with explicit constant `6400`.
* `PaperLib.AddChar.schoenSisask_linfty_shift_inner`: inner-product stability consequences of
  $L^\infty$ difference-convolution stability, both unsmoothed and smoothed against any probability
  distribution `ν`.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), no. 6, 1367–1396.
* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, Forum Math. Sigma 4 (2016), e5.
* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace PaperLib.AddChar

/-! ### Private $L^p$, $L^\infty$, and Convolution Helpers -/

section Helpers

private lemma expectLpNorm_nonneg {G : Type*} [Fintype G] (p : ℕ) (f : G → ℝ) :
    0 ≤ expectLpNorm p f := by
  rw [expectLpNorm_def]
  exact Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) p) _

private lemma expectLpNorm_zero {G : Type*} [Fintype G] {p : ℕ} (hp : 1 ≤ p) :
    expectLpNorm p (0 : G → ℝ) = 0 := by
  have hp_ne : ((p : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  simp [expectLpNorm_def, hp_ne, show p ≠ 0 by omega]

private lemma expectLpNorm_neg {G : Type*} [Fintype G] (p : ℕ) (f : G → ℝ) :
    expectLpNorm p (-f) = expectLpNorm p f := by
  simp [expectLpNorm_def]

private lemma pow_expectLpNorm_eq {G : Type*} [Fintype G] {p : ℕ} (hp : 1 ≤ p) (f : G → ℝ) :
    expectLpNorm p f ^ p = 𝔼 x : G, |f x| ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ 𝔼 x : G, |f x| ^ p :=
    Finset.expect_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) p
  rw [expectLpNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma expectLpNorm_translate {G : Type*} [AddCommGroup G] [Fintype G]
    (p : ℕ) (t : G) (f : G → ℝ) :
    expectLpNorm p (translateFun f t) = expectLpNorm p f := by
  rw [expectLpNorm_def, expectLpNorm_def]
  congr 1
  exact Fintype.expect_equiv (Equiv.subRight t) _ _ fun x ↦ by simp [translateFun_apply]

private lemma expectLpNorm_add_le {G : Type*} [Fintype G] {p : ℕ} (hp : 1 ≤ p) (f g : G → ℝ) :
    expectLpNorm p (f + g) ≤ expectLpNorm p f + expectLpNorm p g := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rcases isEmpty_or_nonempty G with hG | hG
  · simp [expectLpNorm_def, hp_pos.ne']
  · have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hGrpow : 0 < (Fintype.card G : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_pos_of_pos hGpos _
    have hmink := Real.Lp_add_le (Finset.univ : Finset G) f g hp_real
    have hdiv := div_le_div_of_nonneg_right hmink hGrpow.le
    rw [add_div] at hdiv
    have hnorm : ∀ h : G → ℝ,
        expectLpNorm p h =
          (∑ x : G, |h x| ^ (p : ℝ)) ^ (1 / (p : ℝ)) / (Fintype.card G : ℝ) ^ (1 / (p : ℝ)) := by
      intro h
      rw [expectLpNorm_def, Fintype.expect_eq_sum_div_card, one_div,
        Real.div_rpow (Finset.sum_nonneg fun x _ ↦ pow_nonneg (abs_nonneg _) p) hGpos.le]
      simp_rw [Real.rpow_natCast]
    have hfg := hnorm (f + g)
    simp only [Pi.add_apply] at hfg
    rw [← hfg, ← hnorm f, ← hnorm g] at hdiv
    exact hdiv

private lemma expectLpNorm_sub_le {G : Type*} [Fintype G] {p : ℕ} (hp : 1 ≤ p) (f g : G → ℝ) :
    expectLpNorm p (f - g) ≤ expectLpNorm p f + expectLpNorm p g := by
  rw [sub_eq_add_neg]
  exact (expectLpNorm_add_le hp f (-g)).trans_eq (by rw [expectLpNorm_neg])

private lemma expectLpNorm_sub_comm {G : Type*} [Fintype G] (p : ℕ) (f g : G → ℝ) :
    expectLpNorm p (f - g) = expectLpNorm p (g - f) := by
  rw [← expectLpNorm_neg p (g - f), neg_sub]

private lemma expectLpNorm_sum_le {ι G : Type*} [Fintype G] (s : Finset ι) {p : ℕ} (hp : 1 ≤ p)
    (F : ι → G → ℝ) :
    expectLpNorm p (∑ i ∈ s, F i) ≤ ∑ i ∈ s, expectLpNorm p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectLpNorm_zero hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (expectLpNorm_add_le hp (F a) (∑ i ∈ s, F i)).trans (add_le_add le_rfl ih)

private lemma expectLinfNorm_le_iff {G : Type*} [Fintype G] [Nonempty G] {f : G → ℝ} {c : ℝ} :
    expectLinfNorm f ≤ c ↔ ∀ x : G, |f x| ≤ c := by
  rw [expectLinfNorm_def, Finset.sup'_le_iff]
  simp

private lemma mem_neg_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {x : G} :
    x ∈ -A ↔ -x ∈ A :=
  ⟨fun h ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h; simpa using hy,
    fun h ↦ Finset.mem_neg.mpr ⟨-x, h, neg_neg x⟩⟩

private lemma normalizedIndicator_neg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) :
    normalizedIndicator (-A) x = normalizedIndicator A (-x) := by
  by_cases hx : x ∈ -A
  · have hnx : -x ∈ A := mem_neg_iff.mp hx
    rw [normalizedIndicator_eq_of_mem hx, normalizedIndicator_eq_of_mem hnx, Finset.card_neg]
  · have hnx : -x ∉ A := by rwa [mem_neg_iff] at hx
    rw [normalizedIndicator_eq_zero_of_notMem hx, normalizedIndicator_eq_zero_of_notMem hnx]

private lemma diffConv_normalizedIndicator_eq_expectConv_neg {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (A : Finset G) (g : G → ℝ) :
    diffConv (normalizedIndicator A) g = expectConv (normalizedIndicator (-A)) g := by
  ext x
  rw [diffConv_apply, expectConv_apply]
  refine (Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_).symm
  simp only [Equiv.neg_apply, normalizedIndicator_neg, sub_eq_add_neg]

private lemma diffConv_diffConv {G : Type*} [AddCommGroup G] [Fintype G] (μ₁ μ₂ g : G → ℝ) :
    diffConv (diffConv μ₁ μ₂) g = expectConv μ₁ (diffConv μ₂ g) := by
  ext x
  simp only [diffConv_apply, expectConv_apply]
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight z) _ _ fun y ↦ ?_
  simp only [Equiv.coe_addRight]
  have harg : x + y = x - z + (y + z) := by abel
  rw [harg]
  ring

private lemma diffConv_expectConv {G : Type*} [AddCommGroup G] [Fintype G] (α h g : G → ℝ) :
    diffConv (expectConv α h) g = diffConv α (diffConv h g) := by
  ext x
  simp only [diffConv_apply, expectConv_apply]
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.subRight z) _ _ fun y ↦ ?_
  change α z * h (y - z) * g (x + y) = α z * (h (y - z) * g (x + z + (y - z)))
  have harg : x + y = x + z + (y - z) := by abel
  rw [harg]
  ring

private lemma diffConv_sub_right {G : Type*} [AddCommGroup G] [Fintype G] (f g₁ g₂ : G → ℝ) :
    diffConv f (g₁ - g₂) = diffConv f g₁ - diffConv f g₂ := by
  ext x
  simp only [diffConv_apply, Pi.sub_apply, mul_sub]
  exact Finset.expect_sub_distrib Finset.univ _ _

private lemma expectConv_sub_right {G : Type*} [AddCommGroup G] [Fintype G] (f g₁ g₂ : G → ℝ) :
    expectConv f (g₁ - g₂) = expectConv f g₁ - expectConv f g₂ := by
  ext x
  simp only [expectConv_apply, Pi.sub_apply, mul_sub]
  exact Finset.expect_sub_distrib Finset.univ _ _

private lemma translateFun_expectConv {G : Type*} [AddCommGroup G] [Fintype G]
    (t : G) (f g : G → ℝ) :
    translateFun (expectConv f g) t = expectConv f (translateFun g t) := by
  ext x
  simp only [translateFun_apply, expectConv_apply]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [show x - t - y = x - y - t by abel]

private lemma isProbDist_iterExpectConv {G : Type*} [AddCommGroup G] [Fintype G]
    {μ : G → ℝ} (hμ : IsProbDist μ) : ∀ {k : ℕ}, 1 ≤ k → IsProbDist (iterExpectConv k μ)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa [iterExpectConv_one] using hμ
  | k + 2, _ => by
    rw [iterExpectConv_add_one (by omega)]
    exact isProbDist_expectConv hμ (isProbDist_iterExpectConv hμ (by omega))

private lemma abs_diffConv_le_expectLinfNorm {G : Type*} [AddCommGroup G] [Fintype G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (f : G → ℝ) (x : G) :
    |diffConv μ f x| ≤ expectLinfNorm f := by
  obtain ⟨hμ_nn, hμ_sum⟩ := (isProbDist_def μ).mp hμ
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have habs : |diffConv μ f x| ≤ 𝔼 y : G, |μ y * f (x + y)| := by
    rw [diffConv_apply, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
      abs_of_pos hG_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hG_pos.le
  calc |diffConv μ f x|
      ≤ 𝔼 y : G, |μ y * f (x + y)| := habs
    _ = 𝔼 y : G, μ y * |f (x + y)| := Finset.expect_congr rfl fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (hμ_nn y)]
    _ ≤ 𝔼 y : G, μ y * expectLinfNorm f := Finset.expect_le_expect fun y _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_expectLinfNorm f (x + y)) (hμ_nn y)
    _ = (𝔼 y : G, μ y) * expectLinfNorm f := (Finset.expect_mul Finset.univ μ _).symm
    _ = expectLinfNorm f := by rw [hμ_sum, one_mul]

private lemma abs_expectConv_le_rpow_mul_expectLpNorm {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} {q : ℝ} (hpq : Real.HolderConjugate q (p : ℝ))
    (f g : G → ℝ) (x : G) :
    |expectConv f g x| ≤ (𝔼 y : G, |f y| ^ q) ^ q⁻¹ * expectLpNorm p g := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hholder := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
    (fun y : G ↦ |f y|) (fun y : G ↦ |g (x - y)|) hpq
  have hinv_add : q⁻¹ + (p : ℝ)⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have habs_conv : |expectConv f g x| ≤
      (∑ y : G, |f y| * |g (x - y)|) / (Fintype.card G : ℝ) := by
    rw [expectConv_apply, Fintype.expect_eq_sum_div_card, abs_div, abs_of_pos hG_pos]
    refine div_le_div_of_nonneg_right ?_ hG_pos.le
    calc |∑ y : G, f y * g (x - y)|
        ≤ ∑ y : G, |f y * g (x - y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : G, |f y| * |g (x - y)| := Finset.sum_congr rfl fun y _ ↦ abs_mul _ _
  have hG_split : (Fintype.card G : ℝ) =
      (Fintype.card G : ℝ) ^ q⁻¹ * (Fintype.card G : ℝ) ^ ((p : ℝ)⁻¹) := by
    rw [← Real.rpow_add hG_pos, hinv_add, Real.rpow_one]
  have hf_eq : (∑ y : G, |(|f y|)| ^ q) ^ (1 / q) / (Fintype.card G : ℝ) ^ q⁻¹ =
      (𝔼 y : G, |f y| ^ q) ^ q⁻¹ := by
    simp_rw [abs_abs, one_div]
    rw [Fintype.expect_eq_sum_div_card,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_pos.le]
  have hg_eq : (∑ y : G, |(|g (x - y)|)| ^ (p : ℝ)) ^ (1 / (p : ℝ)) /
      (Fintype.card G : ℝ) ^ ((p : ℝ)⁻¹) = expectLpNorm p g := by
    simp_rw [abs_abs, one_div, Real.rpow_natCast]
    rw [expectLpNorm_def, Fintype.expect_eq_sum_div_card,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) p) hG_pos.le]
    congr 2
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  calc |expectConv f g x|
      ≤ (∑ y : G, |f y| * |g (x - y)|) / (Fintype.card G : ℝ) := habs_conv
    _ ≤ ((∑ y : G, |(|f y|)| ^ q) ^ (1 / q) *
          (∑ y : G, |(|g (x - y)|)| ^ (p : ℝ)) ^ (1 / (p : ℝ))) / (Fintype.card G : ℝ) :=
        div_le_div_of_nonneg_right hholder hG_pos.le
    _ = ((∑ y : G, |(|f y|)| ^ q) ^ (1 / q) / (Fintype.card G : ℝ) ^ q⁻¹) *
        ((∑ y : G, |(|g (x - y)|)| ^ (p : ℝ)) ^ (1 / (p : ℝ)) /
          (Fintype.card G : ℝ) ^ ((p : ℝ)⁻¹)) := by
        rw [div_mul_div_comm, ← hG_split]
    _ = (𝔼 y : G, |f y| ^ q) ^ q⁻¹ * expectLpNorm p g := by rw [hf_eq, hg_eq]

private lemma rpow_normalizedIndicator_mul_expectLpNorm_indicatorFun {G : Type*} [Fintype G]
    {A S : Finset G} (hA : A.Nonempty) {p : ℕ} (hp : 2 ≤ p) {q : ℝ}
    (hpq : Real.HolderConjugate q (p : ℝ)) :
    (𝔼 y : G, |normalizedIndicator A y| ^ q) ^ q⁻¹ * expectLpNorm p (indicatorFun S) =
      ((#S : ℝ) / (#A : ℝ)) ^ ((p : ℝ)⁻¹) := by
  classical
  have hG_ne : Nonempty G := ⟨hA.choose⟩
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hq_pos : 0 < q := hpq.pos
  have hA_norm : (𝔼 y : G, |normalizedIndicator A y| ^ q) ^ q⁻¹ =
      ((Fintype.card G : ℝ) / (#A : ℝ)) ^ ((p : ℝ)⁻¹) := by
    have hsum : ∑ y : G, |normalizedIndicator A y| ^ q =
        (#A : ℝ) * ((Fintype.card G : ℝ) / (#A : ℝ)) ^ q := by
      have hpt : ∀ y : G, |normalizedIndicator A y| ^ q =
          if y ∈ A then ((Fintype.card G : ℝ) / (#A : ℝ)) ^ q else 0 := fun y ↦ by
        by_cases hy : y ∈ A
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, normalizedIndicator_eq_of_mem hy,
            abs_of_pos (div_pos hG_pos hA_pos)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, normalizedIndicator_eq_zero_of_notMem hy,
            abs_zero, Real.zero_rpow hq_pos.ne']
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hexp : 𝔼 y : G, |normalizedIndicator A y| ^ q =
        ((Fintype.card G : ℝ) / (#A : ℝ)) ^ (q - 1) := by
      rw [Fintype.expect_eq_sum_div_card, hsum]
      have hratio : (#A : ℝ) / (Fintype.card G : ℝ) = ((Fintype.card G : ℝ) / (#A : ℝ))⁻¹ := by
        rw [inv_div]
      rw [mul_div_right_comm, hratio, Real.rpow_sub (div_pos hG_pos hA_pos), Real.rpow_one,
        mul_comm, ← div_eq_mul_inv]
    rw [hexp, ← Real.rpow_mul (div_pos hG_pos hA_pos).le]
    congr 1
    have hinv : q⁻¹ + (p : ℝ)⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hsub : (q - 1) * q⁻¹ = 1 - q⁻¹ := by field_simp [hq_ne]
    linarith
  have hS_norm : expectLpNorm p (indicatorFun S) =
      ((#S : ℝ) / (Fintype.card G : ℝ)) ^ ((p : ℝ)⁻¹) := by
    rw [expectLpNorm_def, ← expect_indicatorFun S]
    congr 1
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ S
    · rw [indicatorFun_eq_one_of_mem hy, abs_one, one_pow]
    · rw [indicatorFun_eq_zero_of_notMem hy, abs_zero, zero_pow (by omega)]
  rw [hA_norm, hS_norm,
    ← Real.mul_rpow (div_pos hG_pos hA_pos).le (div_nonneg (Nat.cast_nonneg _) hG_pos.le)]
  congr 1
  field_simp [hG_pos.ne', hA_pos.ne']

end Helpers

/-! ### Croot–Sisask $L^{2m}$ Almost-Periodicity with Translated Fiber -/

section CrootSisaskShiftEven

private lemma rpow_expect_le_expect_rpow_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (z : α → ℝ) (hz : ∀ a ∈ s, 0 ≤ z a) {r : ℝ} (hr : 1 ≤ r) :
    (𝔼 a ∈ s, z a) ^ r ≤ 𝔼 a ∈ s, z a ^ r := by
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let w : α → ℝ := fun _ ↦ (#s : ℝ)⁻¹
  have hw0 : ∀ a ∈ s, 0 ≤ w a := fun _ _ ↦ inv_nonneg.mpr hs_pos.le
  have hw1 : ∑ a ∈ s, w a = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne']
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw0 hw1 hz hr
  have hlhs : ∑ a ∈ s, w a * z a = 𝔼 a ∈ s, z a := by
    rw [← Finset.mul_sum, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  have hrhs : ∑ a ∈ s, w a * z a ^ r = 𝔼 a ∈ s, z a ^ r := by
    rw [← Finset.mul_sum, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hmean

private def oddDblFact (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)

private lemma oddDblFact_eq_factorial_div (m : ℕ) :
    oddDblFact m = (Nat.factorial (2 * m) : ℝ) / (2 ^ m * Nat.factorial m) := by
  induction m with
  | zero => simp [oddDblFact]
  | succ m ih =>
    have hsucc : oddDblFact (m + 1) = oddDblFact m * (2 * (m : ℝ) + 1) := by
      simp [oddDblFact, Finset.prod_range_succ]
    rw [hsucc, ih, show 2 * (m + 1) = 2 * m + 2 by ring,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    push_cast
    have hne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    field_simp [hne]; ring

private lemma oddDblFact_le_two_mul_pow (m : ℕ) :
    oddDblFact m ≤ (2 * (m : ℝ)) ^ m := by
  unfold oddDblFact
  calc ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)
      ≤ ∏ _j ∈ Finset.range m, (2 * (m : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ by
          have hlt : j < m := Finset.mem_range.mp hj
          exact_mod_cast (show 2 * j + 1 ≤ 2 * m by omega)
    _ = (2 * (m : ℝ)) ^ m := by rw [Finset.prod_const, Finset.card_range]

private lemma choose_two_mul_mul_oddDblFact_le {m k : ℕ} (hkm : k ≤ m) :
    ((2 * m).choose (2 * k) : ℝ) * oddDblFact (m - k) ≤
      oddDblFact m * (m.choose k : ℝ) := by
  have hodd_pos : ∀ r : ℕ, 0 < oddDblFact r := fun r ↦
    Finset.prod_pos fun _ _ ↦ by positivity
  have hch1 : ((2 * m).choose (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
      (Nat.factorial (2 * (m - k)) : ℝ) = (Nat.factorial (2 * m) : ℝ) := by
    rw [← show 2 * m - 2 * k = 2 * (m - k) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * m)
  have hch2 : (m.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ) =
      (Nat.factorial m : ℝ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hfact (r : ℕ) : (Nat.factorial (2 * r) : ℝ) =
      oddDblFact r * (2 ^ r * (Nat.factorial r : ℝ)) := by
    rw [oddDblFact_eq_factorial_div, div_mul_cancel₀ _ (by positivity)]
  have hdf : (2 : ℝ) ^ k * (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast (Nat.doubleFactorial_two_mul k ▸ Nat.doubleFactorial_le_factorial (2 * k))
  have hpos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) *
      (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ)) := by
    have := Nat.factorial_pos (2 * k); have := Nat.factorial_pos (m - k); positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have hpow : (2 : ℝ) ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
  calc (((2 * m).choose (2 * k) : ℝ) * oddDblFact (m - k)) *
        ((Nat.factorial (2 * k) : ℝ) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ)))
      = ((2 * m).choose (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
          (oddDblFact (m - k) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ))) := by ring
    _ = oddDblFact m * (m.choose k : ℝ) *
          ((2 ^ k * (Nat.factorial k : ℝ)) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ))) := by
        rw [← hfact (m - k), hch1, hfact m, ← hch2, hpow]; ring
    _ ≤ (oddDblFact m * (m.choose k : ℝ)) *
          ((Nat.factorial (2 * k) : ℝ) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ))) := by
        gcongr
        exact mul_nonneg (hodd_pos m).le (Nat.cast_nonneg _)

private lemma add_pow_two_mul_add_sub_pow_two_mul_avg (a b : ℝ) (m : ℕ) :
    ((a + b) ^ (2 * m) + (a - b) ^ (2 * m)) / 2 =
      ∑ k ∈ Finset.range (m + 1),
        ((2 * m).choose (2 * k) : ℝ) * a ^ (2 * (m - k)) * b ^ (2 * k) := by
  have hexp : (a + b) ^ (2 * m) + (a - b) ^ (2 * m) =
      ∑ j ∈ Finset.range (2 * m + 1),
        ((2 * m).choose j : ℝ) * a ^ (2 * m - j) * (b ^ j + (-b) ^ j) := by
    rw [add_comm a b, sub_eq_add_neg, add_comm a (-b), add_pow b a (2 * m),
      add_pow (-b) a (2 * m), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_even : ∀ (f : ℕ → ℝ) (_ : ∀ k, f (2 * k + 1) = 0) (n : ℕ),
      ∑ j ∈ Finset.range (2 * n + 1), f j = ∑ k ∈ Finset.range (n + 1), f (2 * k) := by
    intro f hodd n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, hodd n, add_zero]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  have hodd (k : ℕ) :
      ((2 * m).choose (2 * k + 1) : ℝ) * a ^ (2 * m - (2 * k + 1)) *
        (b ^ (2 * k + 1) + (-b) ^ (2 * k + 1)) = 0 := by
    have hneg : (-b) ^ (2 * k + 1) = -(b ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, mul_neg, ← pow_mul, ← pow_succ]
    rw [hneg, add_neg_cancel, mul_zero]
  rw [hexp, hsum_even _ hodd m, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heven : (-b) ^ (2 * k) = b ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [show 2 * m - 2 * k = 2 * (m - k) by omega, heven]; ring

private lemma expect_fin_succ_units_real {n : ℕ} (y : Fin (n + 1) → ℝ) (Φ : ℝ → ℝ) :
    (𝔼 ω : Fin (n + 1) → ℤˣ, Φ (∑ i, ω i • y i)) =
      𝔼 ε : Fin n → ℤˣ,
        (Φ (∑ i, ε i • y i.succ + y 0) + Φ (∑ i, ε i • y i.succ - y 0)) / 2 := by
  have hunits : ∀ g : ℤˣ → ℝ, (𝔼 δ : ℤˣ, g δ) = (g 1 + g (-1)) / 2 := fun g ↦ by
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    rw [Fintype.expect_eq_sum_div_card, Fintype.card, UnitsInt.univ, Finset.sum_pair hne,
      Finset.card_pair hne]
    norm_num
  let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv fun _ ↦ ℤˣ
  have hcons : ∀ φ : (Fin (n + 1) → ℤˣ) → ℝ,
      (𝔼 ω : Fin (n + 1) → ℤˣ, φ ω) =
        𝔼 ε : Fin n → ℤˣ, (φ (Fin.cons 1 ε) + φ (Fin.cons (-1) ε)) / 2 := fun φ ↦ by
    rw [← Fintype.expect_equiv e (fun p ↦ φ (e p)) φ fun _ ↦ rfl,
      ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    exact Finset.expect_congr rfl fun ε _ ↦ hunits fun δ ↦ φ (Fin.cons δ ε)
  rw [hcons]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [sub_eq_add_neg, add_comm]

private lemma expect_abs_sum_units_smul_pow_two_mul_le_fin {n : ℕ} (m : ℕ) (v : Fin n → ℝ) :
    (𝔼 σ : Fin n → ℤˣ, |∑ i : Fin n, σ i • v i| ^ (2 * m)) ≤
      oddDblFact m * (∑ i : Fin n, v i ^ 2) ^ m := by
  have hpow : ∀ (n k : ℕ) (b : Fin n → ℝ),
      (𝔼 ε : Fin n → ℤˣ, (∑ i, ε i • b i) ^ (2 * k)) ≤
        oddDblFact k * (∑ i, b i ^ 2) ^ k := by
    intro n
    induction n with
    | zero =>
      intro k b
      cases k <;> simp [oddDblFact, zero_pow (by omega : 2 * (_ + 1) ≠ 0)]
    | succ n ih =>
      intro k b
      rw [expect_fin_succ_units_real b fun s : ℝ ↦ s ^ (2 * k)]
      set b' : Fin n → ℝ := fun i ↦ b i.succ
      set A : ℝ := ∑ i : Fin n, b' i ^ 2
      have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simp_rw [add_pow_two_mul_add_sub_pow_two_mul_avg _ _ k, Finset.expect_sum_comm]
      calc ∑ j ∈ Finset.range (k + 1),
            𝔼 ε : Fin n → ℤˣ,
              ((2 * k).choose (2 * j) : ℝ) * (∑ i, ε i • b' i) ^ (2 * (k - j)) * b 0 ^ (2 * j)
          ≤ ∑ j ∈ Finset.range (k + 1),
              ((2 * k).choose (2 * j) : ℝ) * b 0 ^ (2 * j) *
                (oddDblFact (k - j) * A ^ (k - j)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have heq : (𝔼 ε : Fin n → ℤˣ,
                ((2 * k).choose (2 * j) : ℝ) * (∑ i, ε i • b' i) ^ (2 * (k - j)) * b 0 ^ (2 * j)) =
                ((2 * k).choose (2 * j) : ℝ) * b 0 ^ (2 * j) *
                  𝔼 ε : Fin n → ℤˣ, (∑ i, ε i • b' i) ^ (2 * (k - j)) := by
              rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun _ _ ↦ by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left (ih (k - j) b') (by rw [pow_mul]; positivity)
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              oddDblFact k * ((b 0 ^ 2) ^ j * A ^ (k - j) * (k.choose j : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hch := choose_two_mul_mul_oddDblFact_le
              (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
            calc ((2 * k).choose (2 * j) : ℝ) * b 0 ^ (2 * j) *
                  (oddDblFact (k - j) * A ^ (k - j))
                = (((2 * k).choose (2 * j) : ℝ) * oddDblFact (k - j)) *
                    ((b 0 ^ 2) ^ j * A ^ (k - j)) := by rw [pow_mul]; ring
              _ ≤ (oddDblFact k * (k.choose j : ℝ)) * ((b 0 ^ 2) ^ j * A ^ (k - j)) :=
                  mul_le_mul_of_nonneg_right hch (by positivity)
              _ = oddDblFact k * ((b 0 ^ 2) ^ j * A ^ (k - j) * (k.choose j : ℝ)) := by ring
        _ = oddDblFact k * (∑ i : Fin (n + 1), b i ^ 2) ^ k := by
            rw [← Finset.mul_sum, ← add_pow (b 0 ^ 2) A k, Fin.sum_univ_succ (fun i ↦ b i ^ 2)]
  have heq : (𝔼 σ : Fin n → ℤˣ, |∑ i : Fin n, σ i • v i| ^ (2 * m)) =
      𝔼 σ : Fin n → ℤˣ, (∑ i : Fin n, σ i • v i) ^ (2 * m) :=
    Finset.expect_congr rfl fun _ _ ↦ by rw [pow_mul, sq_abs, ← pow_mul]
  rw [heq]
  exact hpow n m v

private lemma markov_half_card {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (Φ : α → ℝ) (hΦ : ∀ a ∈ s, 0 ≤ Φ a) {M : ℝ} (hM : 0 ≤ M)
    (hE : 𝔼 a ∈ s, Φ a ≤ M) :
    (#s : ℝ) / 2 ≤ (#(s.filter (fun a ↦ Φ a ≤ 2 * M)) : ℝ) := by
  classical
  let good : Finset α := s.filter (fun a ↦ Φ a ≤ 2 * M)
  let bad : Finset α := s.filter (fun a ↦ ¬ Φ a ≤ 2 * M)
  have hbad_eq : bad = s \ good := by
    ext a
    simp [good, bad, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hpart : #good + #bad = #s := by
    rw [hbad_eq, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s)]
  by_contra hlt
  push Not at hlt
  have hbad_gt : (#s : ℝ) / 2 < (#bad : ℝ) := by
    have hcast : (#good : ℝ) + (#bad : ℝ) = (#s : ℝ) := by exact_mod_cast hpart
    linarith
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hbad_pos : (0 : ℝ) < (#bad : ℝ) := by linarith
  have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbad_pos)
  have hsum_bad : (#bad : ℝ) * (2 * M) < ∑ a ∈ bad, Φ a := by
    have hconst : (#bad : ℝ) * (2 * M) = ∑ _a ∈ bad, (2 * M) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hbad_ne fun a ha ↦ ?_
    exact lt_of_not_ge (Finset.mem_filter.mp ha).2
  have hsum_le : ∑ a ∈ bad, Φ a ≤ ∑ a ∈ s, Φ a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) (fun a ha _ ↦ hΦ a ha)
  have htot : ∑ a ∈ s, Φ a ≤ M * (#s : ℝ) := by
    rwa [Finset.expect_eq_sum_div_card, div_le_iff₀ hs_pos] at hE
  have hmul : M * (#s : ℝ) ≤ (#bad : ℝ) * (2 * M) := by
    calc M * (#s : ℝ) = ((#s : ℝ) / 2) * (2 * M) := by ring
      _ ≤ (#bad : ℝ) * (2 * M) := mul_le_mul_of_nonneg_right hbad_gt.le (by positivity)
  linarith

private lemma crootSisask_expect_x_rademacher_even {G : Type*} [AddCommGroup G] [Fintype G]
    {r m : ℕ} (hm : 1 ≤ m) (f : G → ℝ) (a a' : Fin r → G) :
    𝔼 x : G, 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ (2 * m) ≤
      (8 * (m : ℝ) * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m) := by
  have hm2 : 1 ≤ 2 * m := by omega
  let h : Fin r → G → ℝ := fun i x ↦ (f (x - a i) - f (x - a' i)) ^ 2
  have hpt : 𝔼 x : G, 𝔼 σ : Fin r → ℤˣ,
        |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ (2 * m) ≤
      (2 * (m : ℝ)) ^ m * 𝔼 x : G, (∑ i : Fin r, h i x) ^ m := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ ↦ ?_
    let v : Fin r → ℝ := fun i ↦ f (x - a i) - f (x - a' i)
    calc 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • v i| ^ (2 * m)
        ≤ oddDblFact m * (∑ i : Fin r, h i x) ^ m :=
          expect_abs_sum_units_smul_pow_two_mul_le_fin m v
      _ ≤ (2 * (m : ℝ)) ^ m * (∑ i : Fin r, h i x) ^ m :=
          mul_le_mul_of_nonneg_right (oddDblFact_le_two_mul_pow m)
            (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) m)
  have hsum_lp : 𝔼 x : G, (∑ i : Fin r, h i x) ^ m = expectLpNorm m (∑ i : Fin r, h i) ^ m := by
    rw [pow_expectLpNorm_eq hm]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hterm : ∀ i : Fin r, expectLpNorm m (h i) ≤ 4 * expectLpNorm (2 * m) f ^ 2 := fun i ↦ by
    have heq : expectLpNorm m (h i) =
        expectLpNorm (2 * m) (translateFun f (a i) - translateFun f (a' i)) ^ 2 := by
      have hinner : 𝔼 x : G, |h i x| ^ m =
          𝔼 x : G, |(translateFun f (a i) - translateFun f (a' i)) x| ^ (2 * m) := by
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        simp only [h, Pi.sub_apply, translateFun_apply]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← pow_mul]
      rw [expectLpNorm_def, hinner, expectLpNorm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)]
      congr 1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hm_ne]
    have hsub : expectLpNorm (2 * m) (translateFun f (a i) - translateFun f (a' i)) ≤
        2 * expectLpNorm (2 * m) f := by
      calc expectLpNorm (2 * m) (translateFun f (a i) - translateFun f (a' i))
          ≤ expectLpNorm (2 * m) (translateFun f (a i)) +
              expectLpNorm (2 * m) (translateFun f (a' i)) := expectLpNorm_sub_le hm2 _ _
        _ = expectLpNorm (2 * m) f + expectLpNorm (2 * m) f := by
            rw [expectLpNorm_translate, expectLpNorm_translate]
        _ = 2 * expectLpNorm (2 * m) f := by ring
    rw [heq]
    calc expectLpNorm (2 * m) (translateFun f (a i) - translateFun f (a' i)) ^ 2
        ≤ (2 * expectLpNorm (2 * m) f) ^ 2 :=
          pow_le_pow_left₀ (expectLpNorm_nonneg _ _) hsub 2
      _ = 4 * expectLpNorm (2 * m) f ^ 2 := by ring
  have hmink : expectLpNorm m (∑ i : Fin r, h i) ≤
      (4 * (r : ℝ)) * expectLpNorm (2 * m) f ^ 2 := by
    calc expectLpNorm m (∑ i : Fin r, h i)
        ≤ ∑ i : Fin r, expectLpNorm m (h i) := expectLpNorm_sum_le Finset.univ hm h
      _ ≤ ∑ _i : Fin r, (4 * expectLpNorm (2 * m) f ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (4 * (r : ℝ)) * expectLpNorm (2 * m) f ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hrpow : 𝔼 x : G, (∑ i : Fin r, h i x) ^ m ≤
      (4 * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m) := by
    rw [hsum_lp]
    calc expectLpNorm m (∑ i : Fin r, h i) ^ m
        ≤ ((4 * (r : ℝ)) * expectLpNorm (2 * m) f ^ 2) ^ m :=
          pow_le_pow_left₀ (expectLpNorm_nonneg _ _) hmink m
      _ = (4 * (r : ℝ)) ^ m * (expectLpNorm (2 * m) f ^ 2) ^ m := mul_pow _ _ m
      _ = (4 * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m) := by rw [← pow_mul]
  calc 𝔼 x : G, 𝔼 σ : Fin r → ℤˣ, |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ (2 * m)
      ≤ (2 * (m : ℝ)) ^ m * 𝔼 x : G, (∑ i : Fin r, h i x) ^ m := hpt
    _ ≤ (2 * (m : ℝ)) ^ m * ((4 * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = ((2 * (m : ℝ)) * (4 * (r : ℝ))) ^ m * expectLpNorm (2 * m) f ^ (2 * m) := by
        rw [← mul_assoc, ← mul_pow]
    _ = (8 * (m : ℝ) * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m) := by ring

private lemma expect_avgTrans_eq_expectConv {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) {r : ℕ} (hr : 1 ≤ r) (f : G → ℝ) (x : G) :
    𝔼 a ∈ Fintype.piFinset (fun _ : Fin r ↦ A), (𝔼 i : Fin r, f (x - a i)) =
      expectConv (normalizedIndicator A) f x := by
  classical
  have hFin_ne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  let Ar : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A)
  have hAr_card : (#Ar : ℝ) = (#A : ℝ) ^ r := by exact_mod_cast Fintype.card_piFinset_const A r
  have hA_ne_zero : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  have hsingle : ∀ i : Fin r,
      𝔼 a ∈ Ar, f (x - a i) = expectConv (normalizedIndicator A) f x := fun i ↦ by
    have hsum_fib : ∑ a ∈ Ar, f (x - a i) =
        ∑ y ∈ A, (#(Ar.filter fun a ↦ a i = y) : ℝ) * f (x - y) := by
      have hmaps : ∀ a ∈ Ar, (fun b : Fin r → G ↦ b i) a ∈ A :=
        fun a ha ↦ Fintype.mem_piFinset.mp ha i
      have hfib : (∑ y ∈ A, ∑ a ∈ Ar with a i = y, f (x - a i)) = ∑ a ∈ Ar, f (x - a i) :=
        Finset.sum_fiberwise_of_maps_to hmaps (fun a ↦ f (x - a i))
      rw [← hfib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
        Finset.sum_const, nsmul_eq_mul]
    have hfib_card : ∀ y ∈ A, (#(Ar.filter fun a ↦ a i = y) : ℝ) = (#A : ℝ) ^ (r - 1) :=
      fun y hy ↦ by
        exact_mod_cast (show #(Ar.filter fun a ↦ a i = y) = #A ^ (r - 1) by
          simpa only [Fintype.card_fin] using Fintype.card_filter_piFinset_const_eq_of_mem A i hy)
    have hsum_eq : ∑ a ∈ Ar, f (x - a i) = (#A : ℝ) ^ (r - 1) * ∑ y ∈ A, f (x - y) := by
      rw [hsum_fib, Finset.sum_congr rfl fun y hy ↦ by rw [hfib_card y hy], ← Finset.mul_sum]
    have hr_split : (#A : ℝ) ^ r = (#A : ℝ) * (#A : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
    have hconv : expectConv (normalizedIndicator A) f x = (∑ y ∈ A, f (x - y)) / (#A : ℝ) := by
      have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
      have hpt : ∀ y : G, normalizedIndicator A y * f (x - y) =
          if y ∈ A then ((Fintype.card G : ℝ) / (#A : ℝ)) * f (x - y) else 0 := fun y ↦ by
        by_cases hy : y ∈ A
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, normalizedIndicator_eq_of_mem hy]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, normalizedIndicator_eq_zero_of_notMem hy,
            zero_mul]
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      field_simp [hG_pos.ne', hA_ne_zero]
    rw [Finset.expect_eq_sum_div_card, hsum_eq, hAr_card, hr_split, hconv]
    field_simp [hA_ne_zero]
  rw [Finset.expect_comm]
  calc 𝔼 i : Fin r, 𝔼 a ∈ Ar, f (x - a i)
      = 𝔼 _i : Fin r, expectConv (normalizedIndicator A) f x :=
        Finset.expect_congr rfl fun i _ ↦ hsingle i
    _ = expectConv (normalizedIndicator A) f x := Finset.expect_const Finset.univ_nonempty _

private lemma crootSisask_expect_avgTrans_even_le {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    (f : G → ℝ) :
    let r : ℕ := ⌈128 * (m : ℝ) * ε⁻¹ ^ 2⌉₊
    let Ar : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A)
    let avgTrans : (Fin r → G) → G → ℝ := fun a x ↦ 𝔼 i : Fin r, f (x - a i)
    𝔼 a ∈ Ar, expectLpNorm (2 * m) (avgTrans a - expectConv (normalizedIndicator A) f) ^ (2 * m) ≤
      ((ε / 2) ^ (2 * m) / 2) * expectLpNorm (2 * m) f ^ (2 * m) := by
  classical
  intro r Ar avgTrans
  have hm2 : 1 ≤ 2 * m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr1 : 1 ≤ r := hr_pos
  have hr_ge : 128 * (m : ℝ) * ε⁻¹ ^ 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hFin_ne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hAr_ne : Ar.Nonempty := hA.piFinset_const
  have hswap : ∀ σ : Fin r → ℤˣ,
      𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G, |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ (2 * m) =
      𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
        |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ (2 * m) := fun σ ↦ by
    let swapF : (Fin r → G) × (Fin r → G) → (Fin r → G) × (Fin r → G) := fun q ↦
      (fun i ↦ if σ i = 1 then q.1 i else q.2 i, fun i ↦ if σ i = 1 then q.2 i else q.1 i)
    have hinv : Function.Involutive swapF := fun ⟨a, a'⟩ ↦ by
      ext i <;> by_cases h : σ i = 1 <;> simp [swapF, h]
    let e := hinv.toPerm
    have he_mem : ∀ q ∈ Ar ×ˢ Ar, e q ∈ Ar ×ˢ Ar := fun ⟨a, a'⟩ hq ↦ by
      obtain ⟨ha, ha'⟩ := Finset.mem_product.mp hq
      rw [Finset.mem_product]
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      · by_cases h : σ i = 1 <;> simp [e, swapF, h, Fintype.mem_piFinset.mp ha i,
          Fintype.mem_piFinset.mp ha' i]
      · by_cases h : σ i = 1 <;> simp [e, swapF, h, Fintype.mem_piFinset.mp ha i,
          Fintype.mem_piFinset.mp ha' i]
    have he_sum : ∑ q ∈ Ar ×ˢ Ar,
          𝔼 x : G, |∑ i : Fin r, (f (x - q.1 i) - f (x - q.2 i))| ^ (2 * m) =
        ∑ q ∈ Ar ×ˢ Ar,
          𝔼 x : G, |∑ i : Fin r, σ i • (f (x - q.1 i) - f (x - q.2 i))| ^ (2 * m) := by
      refine Finset.sum_bij' (fun q _ ↦ e q) (fun q _ ↦ e q) he_mem he_mem
        (fun q _ ↦ hinv q) (fun q _ ↦ hinv q) fun ⟨a, a'⟩ _ ↦ ?_
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      refine congrArg (fun z : ℝ ↦ |z| ^ (2 * m)) ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (σ i) with h1 | hn1
      · simp [e, swapF, h1]
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [e, swapF, hn1, hne, Units.smul_def]
    rw [← Finset.expect_product' Ar Ar, ← Finset.expect_product' Ar Ar,
      Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, he_sum]
  have hpair_x : 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
        |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ (2 * m) ≤
      (8 * (m : ℝ) * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m) := by
    have hconst : (𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
          |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ (2 * m)) =
        𝔼 σ : Fin r → ℤˣ, 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
          |∑ i : Fin r, σ i • (f (x - a i) - f (x - a' i))| ^ (2 * m) :=
      (Finset.expect_const (s := (Finset.univ : Finset (Fin r → ℤˣ)))
        Finset.univ_nonempty _).symm.trans (Finset.expect_congr rfl fun σ _ ↦ hswap σ)
    rw [hconst, Finset.expect_comm]
    refine (Finset.expect_le_expect fun a _ ↦ ?_).trans (Finset.expect_const hAr_ne _).le
    rw [Finset.expect_comm]
    refine (Finset.expect_le_expect fun a' _ ↦ ?_).trans (Finset.expect_const hAr_ne _).le
    rw [Finset.expect_comm]
    exact crootSisask_expect_x_rademacher_even hm f a a'
  have hpair_lp : 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, expectLpNorm (2 * m) (avgTrans a - avgTrans a') ^ (2 * m) ≤
      ((ε / 2) ^ (2 * m) / 2) * expectLpNorm (2 * m) f ^ (2 * m) := by
    have hrewrite : ∀ a a' : Fin r → G,
        expectLpNorm (2 * m) (avgTrans a - avgTrans a') ^ (2 * m) =
        ((r : ℝ)⁻¹) ^ (2 * m) *
          𝔼 x : G, |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ (2 * m) := by
      intro a a'
      rw [pow_expectLpNorm_eq hm2, Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      have hdiff : (avgTrans a - avgTrans a') x =
          (r : ℝ)⁻¹ * ∑ i : Fin r, (f (x - a i) - f (x - a' i)) := by
        simp only [Pi.sub_apply, avgTrans, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
          div_eq_inv_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_real_pos.le), mul_pow]
    simp_rw [hrewrite, ← Finset.mul_expect]
    have hratio : ((r : ℝ)⁻¹) ^ (2 * m) * (8 * (m : ℝ) * (r : ℝ)) ^ m ≤
        (ε / 2) ^ (2 * m) / 2 := by
      have h8m : 8 * (m : ℝ) / (r : ℝ) ≤ (ε / 2) ^ 2 / 2 := by
        rw [div_le_iff₀ hr_real_pos]
        have h_id : ((ε / 2) ^ 2 / 2) * (128 * (m : ℝ) * ε⁻¹ ^ 2) = 16 * (m : ℝ) := by
          field_simp [hε.ne']
          ring
        have hmul : ((ε / 2) ^ 2 / 2) * (128 * (m : ℝ) * ε⁻¹ ^ 2) ≤
            ((ε / 2) ^ 2 / 2) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hr_ge (by positivity)
        linarith
      have hprod : ((r : ℝ)⁻¹) ^ (2 * m) * (8 * (m : ℝ) * (r : ℝ)) ^ m =
          (8 * (m : ℝ) / (r : ℝ)) ^ m := by
        rw [pow_mul, ← mul_pow]
        congr 1
        field_simp [hr_real_pos.ne']
      rw [hprod]
      calc (8 * (m : ℝ) / (r : ℝ)) ^ m
          ≤ ((ε / 2) ^ 2 / 2) ^ m := pow_le_pow_left₀ (by positivity) h8m m
        _ = ((ε / 2) ^ 2) ^ m * (1 / 2 : ℝ) ^ m := by
            rw [div_eq_mul_one_div, mul_pow]
        _ = (ε / 2) ^ (2 * m) * (1 / 2 : ℝ) ^ m := by rw [← pow_mul]
        _ ≤ (ε / 2) ^ (2 * m) * (1 / 2 : ℝ) ^ 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
        _ = (ε / 2) ^ (2 * m) / 2 := by rw [pow_one, mul_one_div]
    calc ((r : ℝ)⁻¹) ^ (2 * m) * 𝔼 a ∈ Ar, 𝔼 a' ∈ Ar, 𝔼 x : G,
          |∑ i : Fin r, (f (x - a i) - f (x - a' i))| ^ (2 * m)
        ≤ ((r : ℝ)⁻¹) ^ (2 * m) *
            ((8 * (m : ℝ) * (r : ℝ)) ^ m * expectLpNorm (2 * m) f ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hpair_x (by positivity)
      _ = (((r : ℝ)⁻¹) ^ (2 * m) * (8 * (m : ℝ) * (r : ℝ)) ^ m) *
            expectLpNorm (2 * m) f ^ (2 * m) := by ring
      _ ≤ ((ε / 2) ^ (2 * m) / 2) * expectLpNorm (2 * m) f ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hratio (pow_nonneg (expectLpNorm_nonneg _ _) _)
  have hjensen : ∀ a ∈ Ar,
      expectLpNorm (2 * m) (avgTrans a - expectConv (normalizedIndicator A) f) ^ (2 * m) ≤
      𝔼 a' ∈ Ar, expectLpNorm (2 * m) (avgTrans a - avgTrans a') ^ (2 * m) := fun a _ ↦ by
    rw [pow_expectLpNorm_eq hm2]
    simp_rw [pow_expectLpNorm_eq hm2]
    rw [Finset.expect_comm]
    refine Finset.expect_le_expect fun x _ ↦ ?_
    have havg : avgTrans a x - expectConv (normalizedIndicator A) f x =
        𝔼 a' ∈ Ar, (avgTrans a x - avgTrans a' x) := by
      rw [Finset.expect_sub_distrib, Finset.expect_const hAr_ne,
        expect_avgTrans_eq_expectConv hA hr1 f x]
    have habs : |avgTrans a x - expectConv (normalizedIndicator A) f x| ≤
        𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x| := by
      have hcard_abs : |(#Ar : ℝ)| = (#Ar : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [havg, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div, hcard_abs]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    have h2m_real : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hm2
    calc |avgTrans a x - expectConv (normalizedIndicator A) f x| ^ (2 * m)
        ≤ (𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x|) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) habs (2 * m)
      _ = (𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x|) ^ ((2 * m : ℕ) : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ 𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x| ^ ((2 * m : ℕ) : ℝ) :=
          rpow_expect_le_expect_rpow_finset Ar hAr_ne _ (fun _ _ ↦ abs_nonneg _) h2m_real
      _ = 𝔼 a' ∈ Ar, |avgTrans a x - avgTrans a' x| ^ (2 * m) :=
          Finset.expect_congr rfl fun _ _ ↦ Real.rpow_natCast _ _
  exact (Finset.expect_le_expect hjensen).trans hpair_lp

/-- **Translated-subset Croot–Sisask $L^{2m}$ almost-periodicity theorem.** For nonempty subsets
`A, B` of a finite abelian group `G` satisfying `#(A + B) ≤ K * #A` with `1 ≤ K`, any `f : G → ℝ`,
`0 < ε`, and `1 ≤ m`, there exist a fiber `T ⊆ B` and a basepoint `t₀ ∈ T` of cardinality at least
`#B / (2 * K ^ ⌈128 * m * ε⁻¹ ^ 2⌉₊)` such that every shift `t ∈ T.image (fun b ↦ b - t₀)` is an
`ε`-$L^{2m}$-almost-period of `expectConv (normalizedIndicator A) f`. -/
theorem crootSisask_shift_even {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : (#(A + B) : ℝ) ≤ K * (#A : ℝ)) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    (f : G → ℝ) :
    ∃ (T : Finset G) (t₀ : G), T ⊆ B ∧ t₀ ∈ T ∧
      (#B : ℝ) / (2 * K ^ ⌈128 * (m : ℝ) * ε⁻¹ ^ 2⌉₊) ≤ (#T : ℝ) ∧
      ∀ t ∈ T.image (fun b ↦ b - t₀),
        expectLpNorm (2 * m)
          (translateFun (expectConv (normalizedIndicator A) f) t -
            expectConv (normalizedIndicator A) f) ≤
          ε * expectLpNorm (2 * m) f := by
  classical
  have hm2 : 1 ≤ 2 * m := by omega
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr hm2
  let r : ℕ := ⌈128 * (m : ℝ) * ε⁻¹ ^ 2⌉₊
  let Ar : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A)
  let avgTrans : (Fin r → G) → G → ℝ := fun a x ↦ 𝔼 i : Fin r, f (x - a i)
  let g : G → ℝ := expectConv (normalizedIndicator A) f
  have hAr_ne : Ar.Nonempty := hA.piFinset_const
  have hAr_card : (#Ar : ℝ) = (#A : ℝ) ^ r := by
    exact_mod_cast Fintype.card_piFinset_const A r
  have hE := crootSisask_expect_avgTrans_even_le hA hε hm f
  let M : ℝ := ((ε / 2) ^ (2 * m) / 2) * expectLpNorm (2 * m) f ^ (2 * m)
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (pow_nonneg (expectLpNorm_nonneg _ _) _)
  have hgood_card := markov_half_card Ar hAr_ne
    (fun a ↦ expectLpNorm (2 * m) (avgTrans a - g) ^ (2 * m))
    (fun _ _ ↦ pow_nonneg (expectLpNorm_nonneg _ _) _) hM_nn hE
  let good : Finset (Fin r → G) :=
    Ar.filter fun a ↦ expectLpNorm (2 * m) (avgTrans a - g) ^ (2 * m) ≤ 2 * M
  have hgood_lp : ∀ a ∈ good, expectLpNorm (2 * m) (avgTrans a - g) ≤
      (ε / 2) * expectLpNorm (2 * m) f := fun a ha ↦ by
    have hpow : expectLpNorm (2 * m) (avgTrans a - g) ^ (2 * m) ≤
        ((ε / 2) * expectLpNorm (2 * m) f) ^ (2 * m) := by
      have h2M : 2 * M = ((ε / 2) * expectLpNorm (2 * m) f) ^ (2 * m) := by
        dsimp [M]
        rw [mul_pow]
        ring
      rw [← h2M]
      exact (Finset.mem_filter.mp ha).2
    have hle := Real.rpow_le_rpow (pow_nonneg (expectLpNorm_nonneg _ _) _)
      (by simpa only [← Real.rpow_natCast] using hpow) (inv_nonneg.mpr h2m_pos.le)
    rw [← Real.rpow_natCast, Real.rpow_rpow_inv (expectLpNorm_nonneg _ _) h2m_pos.ne',
      Real.rpow_rpow_inv (mul_nonneg (by positivity) (expectLpNorm_nonneg _ _)) h2m_pos.ne'] at hle
    exact hle
  have hgood_ge : ((#A : ℝ) ^ r) / 2 ≤ (#good : ℝ) := by
    simpa only [hAr_card] using hgood_card
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hK_pos : 0 < K := by linarith
  let ABr : Finset (Fin r → G) := Fintype.piFinset (fun _ : Fin r ↦ A + B)
  let φ : (Fin r → G) × G → (Fin r → G) := fun q i ↦ q.1 i + q.2
  have hAB_ne : (A + B).Nonempty := hA.add hB
  have hABr_ne : ABr.Nonempty := hAB_ne.piFinset_const
  have hABr_card : (#ABr : ℝ) = (#(A + B) : ℝ) ^ r := by
    exact_mod_cast Fintype.card_piFinset_const (A + B) r
  have hmaps : ∀ q ∈ good ×ˢ B, φ q ∈ ABr := fun ⟨a, b⟩ hq ↦ by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    have haAr := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.add_mem_add (haAr i) hb
  have hfib_sum : ∑ s ∈ ABr, (#((good ×ˢ B).filter fun q ↦ φ q = s) : ℝ) =
      (#good : ℝ) * (#B : ℝ) := by
    have hnat : ∑ s ∈ ABr, #((good ×ˢ B).filter fun q ↦ φ q = s) = #(good ×ˢ B) :=
      (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [Finset.card_product] at hnat
    exact_mod_cast hnat
  have hs₀ : ∃ s₀ ∈ ABr, (#B : ℝ) / (2 * K ^ r) ≤
      (#((good ×ˢ B).filter fun q ↦ φ q = s₀) : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hABr_ne hnot
    rw [Finset.sum_const, nsmul_eq_mul, hfib_sum, hABr_card] at hlt
    have hABr_le : (#(A + B) : ℝ) ^ r ≤ K ^ r * (#A : ℝ) ^ r := by
      calc (#(A + B) : ℝ) ^ r ≤ (K * (#A : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hK r
        _ = K ^ r * (#A : ℝ) ^ r := mul_pow K (#A : ℝ) r
    have hupper : (#(A + B) : ℝ) ^ r * ((#B : ℝ) / (2 * K ^ r)) ≤
        ((#A : ℝ) ^ r / 2) * (#B : ℝ) := by
      calc (#(A + B) : ℝ) ^ r * ((#B : ℝ) / (2 * K ^ r))
          ≤ (K ^ r * (#A : ℝ) ^ r) * ((#B : ℝ) / (2 * K ^ r)) :=
            mul_le_mul_of_nonneg_right hABr_le (by positivity)
        _ = ((#A : ℝ) ^ r / 2) * (#B : ℝ) := by field_simp [hK_pos.ne']
    have hlower : ((#A : ℝ) ^ r / 2) * (#B : ℝ) ≤ (#good : ℝ) * (#B : ℝ) :=
      mul_le_mul_of_nonneg_right hgood_ge (by positivity)
    linarith
  obtain ⟨s₀, _, hs₀_ge⟩ := hs₀
  let T : Finset G := B.filter fun b ↦ (fun i ↦ s₀ i - b) ∈ good
  have hfib_eq_T : #((good ×ˢ B).filter fun q ↦ φ q = s₀) = #T := by
    refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ hq
      obtain ⟨hq_mem, hq_eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq_mem
      have ha_eq : a = fun i ↦ s₀ i - b := by
        ext i
        exact eq_sub_of_add_eq (congrFun hq_eq i)
      exact Finset.mem_filter.mpr ⟨hb, ha_eq ▸ ha⟩
    · intro ⟨a₁, b₁⟩ hq₁ ⟨a₂, b₂⟩ hq₂ hb_eq
      dsimp at hb_eq
      subst hb_eq
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      have ha_eq : a₁ = a₂ := by
        ext i
        exact add_right_cancel ((congrFun h1 i).trans (congrFun h2 i).symm)
      subst ha_eq
      rfl
    · intro b hb
      obtain ⟨hbB, hag⟩ := Finset.mem_filter.mp hb
      refine ⟨(fun i ↦ s₀ i - b, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hag, hbB⟩, ?_⟩, rfl⟩
      ext i
      exact sub_add_cancel (s₀ i) b
  have hT_ge : (#B : ℝ) / (2 * K ^ r) ≤ (#T : ℝ) := by rwa [← hfib_eq_T]
  have hT_pos : (0 : ℝ) < (#T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast hT_pos)
  let t₀ : G := hT_ne.choose
  have ht₀ : t₀ ∈ T := hT_ne.choose_spec
  refine ⟨T, t₀, Finset.filter_subset _ B, ht₀, hT_ge, ?_⟩
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
  let a : Fin r → G := fun i ↦ s₀ i - b
  let a₀ : Fin r → G := fun i ↦ s₀ i - t₀
  have ha : a ∈ good := (Finset.mem_filter.mp hb).2
  have ha₀ : a₀ ∈ good := (Finset.mem_filter.mp ht₀).2
  have hshift_a : translateFun (avgTrans a) b = avgTrans s₀ := by
    ext x
    simp only [translateFun_apply, avgTrans, a]
    refine Finset.expect_congr rfl fun i _ ↦ ?_
    rw [show x - b - (s₀ i - b) = x - s₀ i by abel]
  have hshift_a₀ : translateFun (avgTrans a₀) t₀ = avgTrans s₀ := by
    ext x
    simp only [translateFun_apply, avgTrans, a₀]
    refine Finset.expect_congr rfl fun i _ ↦ ?_
    rw [show x - t₀ - (s₀ i - t₀) = x - s₀ i by abel]
  have htrans_eq : translateFun (translateFun g (b - t₀) - g) t₀ =
      translateFun g b - translateFun g t₀ := by
    ext x
    simp only [translateFun_apply, Pi.sub_apply]
    rw [show x - t₀ - (b - t₀) = x - b by abel]
  have hsplit : translateFun g b - translateFun g t₀ =
      translateFun (g - avgTrans a) b + translateFun (avgTrans a₀ - g) t₀ := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, translateFun_apply]
    have h1 : avgTrans a (x - b) = avgTrans s₀ x := by
      simpa only [translateFun_apply] using congrFun hshift_a x
    have h2 : avgTrans a₀ (x - t₀) = avgTrans s₀ x := by
      simpa only [translateFun_apply] using congrFun hshift_a₀ x
    linarith
  calc expectLpNorm (2 * m) (translateFun g (b - t₀) - g)
      = expectLpNorm (2 * m) (translateFun (translateFun g (b - t₀) - g) t₀) :=
        (expectLpNorm_translate (2 * m) t₀ _).symm
    _ = expectLpNorm (2 * m) (translateFun g b - translateFun g t₀) := by rw [htrans_eq]
    _ = expectLpNorm (2 * m)
          (translateFun (g - avgTrans a) b + translateFun (avgTrans a₀ - g) t₀) := by rw [hsplit]
    _ ≤ expectLpNorm (2 * m) (translateFun (g - avgTrans a) b) +
          expectLpNorm (2 * m) (translateFun (avgTrans a₀ - g) t₀) := expectLpNorm_add_le hm2 _ _
    _ = expectLpNorm (2 * m) (avgTrans a - g) + expectLpNorm (2 * m) (avgTrans a₀ - g) := by
        rw [expectLpNorm_translate, expectLpNorm_translate, expectLpNorm_sub_comm (2 * m) g _]
    _ ≤ (ε / 2) * expectLpNorm (2 * m) f + (ε / 2) * expectLpNorm (2 * m) f :=
        add_le_add (hgood_lp a ha) (hgood_lp a₀ ha₀)
    _ = ε * expectLpNorm (2 * m) f := by ring

end CrootSisaskShiftEven

/-! ### Schoen–Sisask $L^\infty$ Almost-Periodicity and Inner-Product Stability -/

section SchoenSisaskLinftyShift

private lemma expectLinfNorm_diffConv_normalizedIndicator_sub_le {G : Type*} [AddCommGroup G]
    [Fintype G] {X : Finset G} (hX : X.Nonempty) {F : G → ℝ} {δ : ℝ}
    (hF : ∀ t ∈ X, expectLinfNorm (translateFun F (-t) - F) ≤ δ) :
    expectLinfNorm (diffConv (normalizedIndicator X) F - F) ≤ δ := by
  rw [expectLinfNorm_le_iff]
  intro x
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : (diffConv (normalizedIndicator X) F - F) x =
      𝔼 t : G, normalizedIndicator X t * (translateFun F (-t) - F) x := by
    rw [Pi.sub_apply, diffConv_apply]
    have hconst : F x = 𝔼 t : G, normalizedIndicator X t * F x := by
      rw [← Finset.expect_mul, expect_normalizedIndicator_eq_one hX, one_mul]
    conv_lhs => rhs; rw [hconst]
    rw [← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    simp only [Pi.sub_apply, translateFun_apply, sub_neg_eq_add]
    ring
  have habs : |(diffConv (normalizedIndicator X) F - F) x| ≤
      𝔼 t : G, |normalizedIndicator X t * (translateFun F (-t) - F) x| := by
    rw [hdiff, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
      abs_of_pos hG_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hG_pos.le
  have hpt : ∀ t : G, |normalizedIndicator X t * (translateFun F (-t) - F) x| ≤
      normalizedIndicator X t * δ := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (normalizedIndicator_nonneg X t)]
    by_cases ht : t ∈ X
    · exact mul_le_mul_of_nonneg_left
        ((abs_apply_le_expectLinfNorm (translateFun F (-t) - F) x).trans (hF t ht))
        (normalizedIndicator_nonneg X t)
    · rw [normalizedIndicator_eq_zero_of_notMem ht, zero_mul, zero_mul]
  calc |(diffConv (normalizedIndicator X) F - F) x|
      ≤ 𝔼 t : G, |normalizedIndicator X t * (translateFun F (-t) - F) x| := habs
    _ ≤ 𝔼 t : G, normalizedIndicator X t * δ := Finset.expect_le_expect fun t _ ↦ hpt t
    _ = (𝔼 t : G, normalizedIndicator X t) * δ := (Finset.expect_mul _ _ _).symm
    _ = δ := by rw [expect_normalizedIndicator_eq_one hX, one_mul]

private lemma expectLinfNorm_diffConv_iterExpectConv_sub_le {G : Type*} [AddCommGroup G]
    [Fintype G] {X : Finset G} (hX : X.Nonempty) {F : G → ℝ} {δ : ℝ}
    (hF : ∀ t ∈ X, expectLinfNorm (translateFun F (-t) - F) ≤ δ) :
    ∀ {k : ℕ}, 1 ≤ k →
      expectLinfNorm (diffConv (iterExpectConv k (normalizedIndicator X)) F - F) ≤ (k : ℝ) * δ
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    rw [iterExpectConv_one, Nat.cast_one, one_mul]
    exact expectLinfNorm_diffConv_normalizedIndicator_sub_le hX hF
  | k + 2, _ => by
    have hk1 : 1 ≤ k + 1 := by omega
    have ih := expectLinfNorm_diffConv_iterExpectConv_sub_le hX hF hk1
    have hsplit : diffConv (iterExpectConv (k + 2) (normalizedIndicator X)) F - F =
        diffConv (normalizedIndicator X)
          (diffConv (iterExpectConv (k + 1) (normalizedIndicator X)) F - F) +
          (diffConv (normalizedIndicator X) F - F) := by
      rw [iterExpectConv_add_one hk1, diffConv_expectConv, diffConv_sub_right]
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have htri : expectLinfNorm (diffConv (iterExpectConv (k + 2) (normalizedIndicator X)) F - F) ≤
        expectLinfNorm (diffConv (normalizedIndicator X)
          (diffConv (iterExpectConv (k + 1) (normalizedIndicator X)) F - F)) +
          expectLinfNorm (diffConv (normalizedIndicator X) F - F) := by
      rw [hsplit, expectLinfNorm_le_iff]
      intro x
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_apply_le_expectLinfNorm _ x) (abs_apply_le_expectLinfNorm _ x))
    have hstep1 : expectLinfNorm (diffConv (normalizedIndicator X)
          (diffConv (iterExpectConv (k + 1) (normalizedIndicator X)) F - F)) ≤
        expectLinfNorm (diffConv (iterExpectConv (k + 1) (normalizedIndicator X)) F - F) := by
      rw [expectLinfNorm_le_iff]
      intro x
      exact abs_diffConv_le_expectLinfNorm (isProbDist_normalizedIndicator hX) _ x
    have hstep2 := expectLinfNorm_diffConv_normalizedIndicator_sub_le hX hF
    calc expectLinfNorm (diffConv (iterExpectConv (k + 2) (normalizedIndicator X)) F - F)
        ≤ expectLinfNorm (diffConv (iterExpectConv (k + 1) (normalizedIndicator X)) F - F) + δ :=
          htri.trans (add_le_add hstep1 hstep2)
      _ ≤ ((k + 1 : ℕ) : ℝ) * δ + δ := add_le_add ih le_rfl
      _ = ((k + 2 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **Translated-subset Schoen–Sisask $L^\infty$ almost-periodicity theorem.** For nonempty subsets
`A₁, A₂, B, S ⊆ G` with `#(A₂ + B) ≤ K * #A₂` (`1 ≤ K`), `0 < ε`, and `1 ≤ k`, there exist a large
fiber `T ⊆ B` and a basepoint `t₀ ∈ T` such that the $k$-fold iterated convolution of the
translated fiber `X = T.image (fun b ↦ b - t₀)` stabilizes
`F = diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂)) (indicatorFun S)` within
`ε` in `expectLinfNorm`. -/
theorem schoenSisask_linfty_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A₁ A₂ B S : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hB : B.Nonempty) (hS : S.Nonempty)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : (#(A₂ + B) : ℝ) ≤ K * (#A₂ : ℝ))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (T : Finset G) (t₀ : G), T ⊆ B ∧ t₀ ∈ T ∧
      (#B : ℝ) / (2 * K ^ (max 1
        ⌈128 * (max 1 ⌈Real.log (2 / min ((#A₁ : ℝ) / (#S : ℝ)) 1) / 2⌉₊ : ℝ) *
          (Real.exp 1 * k / ε) ^ 2⌉₊)) ≤ (#T : ℝ) ∧
      expectLinfNorm
        (diffConv (iterExpectConv k (normalizedIndicator (T.image fun b ↦ b - t₀)))
            (diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂))
              (indicatorFun S)) -
          diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂))
            (indicatorFun S)) ≤ ε := by
  have hA₁_pos : (0 : ℝ) < (#A₁ : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let η : ℝ := min ((#A₁ : ℝ) / (#S : ℝ)) 1
  have hη_pos : 0 < η := lt_min (div_pos hA₁_pos hS_pos) zero_lt_one
  have hη_le_ratio : η ≤ (#A₁ : ℝ) / (#S : ℝ) := min_le_left _ _
  let m : ℕ := max 1 ⌈Real.log (2 / η) / 2⌉₊
  have hm : 1 ≤ m := le_max_left 1 _
  let p : ℕ := 2 * m
  have hp2 : 2 ≤ p := by omega
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hlog_le_p : Real.log (2 / η) ≤ (p : ℝ) := by
    have hceil : Real.log (2 / η) / 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.log (2 / η) / 2⌉₊)
    have hp_cast : (p : ℝ) = 2 * (m : ℝ) := by dsimp [p]; push_cast; rfl
    linarith
  let ε' : ℝ := ε / (Real.exp 1 * (k : ℝ))
  have hε' : 0 < ε' := div_pos hε (mul_pos (Real.exp_pos 1) hk_pos)
  have hε'_inv : (ε')⁻¹ = Real.exp 1 * (k : ℝ) / ε := by simp only [ε', inv_div]
  have hneg_add : -(A₂ + B) = -A₂ + (-B) := by
    ext x
    simp only [Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨s, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, (neg_add a b).symm⟩
    · rintro ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, neg_add a b⟩
  have hK_neg : (#((-A₂) + (-B)) : ℝ) ≤ K * (#(-A₂) : ℝ) := by
    rw [← hneg_add, Finset.card_neg, Finset.card_neg]
    exact hK
  obtain ⟨T', t₀', hT'_sub, ht₀', hT'_card, hT'_lp⟩ :=
    crootSisask_shift_even hA₂.neg hB.neg hK1 hK_neg hε' hm (indicatorFun S)
  let T : Finset G := -T'
  let t₀ : G := -t₀'
  have hT_sub : T ⊆ B := fun b hb ↦ by
    have hnb : -b ∈ -B := hT'_sub (mem_neg_iff.mp hb)
    simpa only [mem_neg_iff, neg_neg] using hnb
  have ht₀ : t₀ ∈ T := by simpa only [T, t₀, mem_neg_iff, neg_neg] using ht₀'
  have hr_pos : 1 ≤ ⌈128 * (m : ℝ) * (ε')⁻¹ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hmax_eq : max 1 ⌈128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊ =
      ⌈128 * (m : ℝ) * (ε')⁻¹ ^ 2⌉₊ := by rw [← hε'_inv]; exact max_eq_right hr_pos
  have hT_card : (#B : ℝ) / (2 * K ^ (max 1
      ⌈128 * (max 1 ⌈Real.log (2 / η) / 2⌉₊ : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊)) ≤
      (#T : ℝ) := by
    have hm_cast : (m : ℝ) = (max 1 ⌈Real.log (2 / η) / 2⌉₊ : ℝ) := by dsimp [m]; push_cast; rfl
    rw [← hm_cast, hmax_eq]
    simpa only [T, Finset.card_neg] using hT'_card
  refine ⟨T, t₀, hT_sub, ht₀, hT_card, ?_⟩
  let X : Finset G := T.image fun b ↦ b - t₀
  have hX_ne : X.Nonempty := ⟨t₀ - t₀, Finset.mem_image_of_mem _ ht₀⟩
  let F : G → ℝ :=
    diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂)) (indicatorFun S)
  let H : G → ℝ := expectConv (normalizedIndicator (-A₂)) (indicatorFun S)
  have hF_eq : F = expectConv (normalizedIndicator A₁) H := by
    dsimp [F, H]; rw [diffConv_diffConv, diffConv_normalizedIndicator_eq_expectConv_neg]
  let q : ℝ := Real.conjExponent (p : ℝ)
  have hpq : Real.HolderConjugate q (p : ℝ) := (Real.HolderConjugate.conjExponent hp_gt1).symm
  have hholder_norm :
      (𝔼 y : G, |normalizedIndicator A₁ y| ^ q) ^ q⁻¹ * expectLpNorm p (indicatorFun S) ≤
        Real.exp 1 := by
    rw [rpow_normalizedIndicator_mul_expectLpNorm_indicatorFun hA₁ hp2 hpq]
    have hratio_le : (#S : ℝ) / (#A₁ : ℝ) ≤ η⁻¹ := by
      rw [← inv_div (#A₁ : ℝ) (#S : ℝ)]; exact inv_anti₀ hη_pos hη_le_ratio
    have heta_exp : η⁻¹ ≤ Real.exp (p : ℝ) := by
      have h1 : η⁻¹ ≤ 2 / η := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right one_le_two hη_pos.le
      have h2 : 2 / η ≤ Real.exp (p : ℝ) := by
        rw [← Real.exp_log (div_pos zero_lt_two hη_pos)]; exact Real.exp_le_exp.mpr hlog_le_p
      exact h1.trans h2
    calc ((#S : ℝ) / (#A₁ : ℝ)) ^ ((p : ℝ)⁻¹)
        ≤ (Real.exp (p : ℝ)) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hA₁_pos.le)
            (hratio_le.trans heta_exp) (inv_nonneg.mpr (by linarith))
      _ = Real.exp 1 := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_inv_cancel₀ (by linarith)]
  have hsup_t : ∀ t ∈ X, expectLinfNorm (translateFun F (-t) - F) ≤ ε / (k : ℝ) := fun t ht ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have hneg_mem : -(b - t₀) ∈ T'.image (fun b' ↦ b' - t₀') := by
      refine Finset.mem_image.mpr ⟨-b, mem_neg_iff.mp hb, ?_⟩
      dsimp [t₀]; abel
    rw [expectLinfNorm_le_iff]
    intro x
    have hsub_eq : translateFun F (-(b - t₀)) - F =
        expectConv (normalizedIndicator A₁) (translateFun H (-(b - t₀)) - H) := by
      rw [hF_eq, translateFun_expectConv, expectConv_sub_right]
    rw [hsub_eq]
    calc |expectConv (normalizedIndicator A₁) (translateFun H (-(b - t₀)) - H) x|
        ≤ (𝔼 y : G, |normalizedIndicator A₁ y| ^ q) ^ q⁻¹ *
            expectLpNorm p (translateFun H (-(b - t₀)) - H) :=
          abs_expectConv_le_rpow_mul_expectLpNorm hpq _ _ x
      _ ≤ (𝔼 y : G, |normalizedIndicator A₁ y| ^ q) ^ q⁻¹ *
            (ε' * expectLpNorm p (indicatorFun S)) :=
          mul_le_mul_of_nonneg_left (hT'_lp _ hneg_mem)
            (Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      _ = ε' * ((𝔼 y : G, |normalizedIndicator A₁ y| ^ q) ^ q⁻¹ *
            expectLpNorm p (indicatorFun S)) := by ring
      _ ≤ ε' * Real.exp 1 := mul_le_mul_of_nonneg_left hholder_norm hε'.le
      _ = ε / (k : ℝ) := by dsimp [ε']; field_simp [hk_pos.ne']
  have hiter := expectLinfNorm_diffConv_iterExpectConv_sub_le hX_ne hsup_t hk
  rwa [mul_div_cancel₀ _ hk_pos.ne'] at hiter

/-- Exponential-density form of `PaperLib.AddChar.schoenSisask_linfty_shift`, holding
unconditionally for all `0 < ε` and `1 ≤ k` with explicit constant `6400`. -/
theorem schoenSisask_linfty_shift_exp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A₁ A₂ B S : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hB : B.Nonempty) (hS : S.Nonempty)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : (#(A₂ + B) : ℝ) ≤ K * (#A₂ : ℝ))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (T : Finset G) (t₀ : G), T ⊆ B ∧ t₀ ∈ T ∧
      Real.exp (-6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
        Real.log (2 / min ((#A₁ : ℝ) / (#S : ℝ)) 1) * Real.log (2 * K)) * (#B : ℝ) ≤
        (#T : ℝ) ∧
      expectLinfNorm
        (diffConv (iterExpectConv k (normalizedIndicator (T.image fun b ↦ b - t₀)))
            (diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂))
              (indicatorFun S)) -
          diffConv (diffConv (normalizedIndicator A₁) (normalizedIndicator A₂))
            (indicatorFun S)) ≤ ε := by
  have hA₁_pos : (0 : ℝ) < (#A₁ : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let η : ℝ := min ((#A₁ : ℝ) / (#S : ℝ)) 1
  have hη_pos : 0 < η := lt_min (div_pos hA₁_pos hS_pos) zero_lt_one
  have hη_le : η ≤ 1 := min_le_right _ _
  have h2_div_η : 2 ≤ 2 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
  have hL_ge : 1 / 2 < Real.log (2 / η) := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    exact lt_of_lt_of_le h1 (Real.log_le_log zero_lt_two h2_div_η)
  have hlogK_pos : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  by_cases hε1 : 1 ≤ ε
  · let t₀ : G := hB.choose
    have ht₀ : t₀ ∈ B := hB.choose_spec
    let X : Finset G := B.image fun b ↦ b - t₀
    have hX_ne : X.Nonempty := hB.image _
    refine ⟨B, t₀, subset_rfl, ht₀, ?_, ?_⟩
    · have hexp_le : Real.exp (-6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
          Real.log (2 / η) * Real.log (2 * K)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hL_nn : 0 ≤ Real.log (2 / η) := by linarith
        have hpos : 0 ≤ 6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
            Real.log (2 / η) * Real.log (2 * K) := by positivity
        linarith
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hexp_le
    · rw [expectLinfNorm_le_iff]
      intro x
      have hrange : ∀ {μ : G → ℝ} (_hμ : IsProbDist μ) {g : G → ℝ}
          (_hg0 : ∀ y, 0 ≤ g y) (_hg1 : ∀ y, g y ≤ 1) (y : G),
          0 ≤ diffConv μ g y ∧ diffConv μ g y ≤ 1 := by
        intro μ hμ g hg0 hg1 y
        obtain ⟨hμ_nn, hμ_sum⟩ := (isProbDist_def μ).mp hμ
        refine ⟨diffConv_nonneg hμ_nn hg0 y, ?_⟩
        calc diffConv μ g y = 𝔼 z : G, μ z * g (y + z) := diffConv_apply μ g y
          _ ≤ 𝔼 z : G, μ z * 1 := Finset.expect_le_expect fun z _ ↦
              mul_le_mul_of_nonneg_left (hg1 (y + z)) (hμ_nn z)
          _ = 1 := by simp [hμ_sum]
      have hdiff_prob := isProbDist_diffConv (isProbDist_normalizedIndicator hA₁)
        (isProbDist_normalizedIndicator hA₂)
      have hF_bd := hrange hdiff_prob (indicatorFun_nonneg S) (indicatorFun_le_one S)
      have hiter_prob := isProbDist_iterExpectConv (isProbDist_normalizedIndicator hX_ne) hk
      have hKF_bd := hrange hiter_prob (fun y ↦ (hF_bd y).1) (fun y ↦ (hF_bd y).2) x
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith [(hF_bd x).1, (hF_bd x).2, hKF_bd.1, hKF_bd.2]
  · push Not at hε1
    obtain ⟨T, t₀, hT_sub, ht₀, hT_card, hT_linf⟩ :=
      schoenSisask_linfty_shift hA₁ hA₂ hB hS hK1 hK hε hk
    refine ⟨T, t₀, hT_sub, ht₀, ?_, hT_linf⟩
    let m : ℕ := max 1 ⌈Real.log (2 / η) / 2⌉₊
    let r : ℕ := max 1 ⌈128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊
    have hm_le_3L : (m : ℝ) ≤ 3 * Real.log (2 / η) := by
      rcases le_or_gt ⌈Real.log (2 / η) / 2⌉₊ 1 with h1 | h1
      · rw [show m = 1 from max_eq_left h1]; norm_num; linarith
      · rw [show m = ⌈Real.log (2 / η) / 2⌉₊ from max_eq_right h1.le]
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.log (2 / η) / 2 by linarith)
        linarith
    have h1_lt_εinv : 1 < ε⁻¹ := (one_lt_inv₀ hε).mpr hε1
    have h128_gt : 512 < 128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 1 _
      have hexp_sq : (4 : ℝ) < (Real.exp 1) ^ 2 := by have := Real.exp_one_gt_two; nlinarith
      have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_ge
      have hε_sq : (1 : ℝ) < ε⁻¹ ^ 2 := by nlinarith
      have hterm_gt : 4 < (Real.exp 1 * (k : ℝ) / ε) ^ 2 := by
        rw [div_eq_mul_inv, mul_pow, mul_pow]
        calc (4 : ℝ) < (Real.exp 1) ^ 2 := hexp_sq
          _ ≤ (Real.exp 1) ^ 2 * (k : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hk_sq
          _ ≤ (Real.exp 1) ^ 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 :=
              le_mul_of_one_le_right (by positivity) hε_sq.le
      calc (512 : ℝ) = 128 * 1 * 4 := by norm_num
        _ ≤ 128 * (m : ℝ) * 4 := by gcongr
        _ < 128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 := by gcongr
    have hr_ge1 : 1 ≤ r := le_max_left 1 _
    have hr_eq : r = ⌈128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊ :=
      max_eq_right (Nat.ceil_pos.mpr (by linarith))
    have hr_le : (r : ℝ) ≤ 6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by
      have hlt := Nat.ceil_lt_add_one
        (show 0 ≤ 128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 by linarith)
      have hexp_sq : (Real.exp 1) ^ 2 < 9 := by
        have h3 := Real.exp_one_lt_three; have h0 := Real.exp_pos 1; nlinarith
      have hquad : (Real.exp 1 * (k : ℝ) / ε) ^ 2 ≤ 9 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 := by
        rw [div_eq_mul_inv, mul_pow, mul_pow]; gcongr
      have hprod_le : 128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 ≤
          3456 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by
        have h1 : 128 * (m : ℝ) * (Real.exp 1 * (k : ℝ) / ε) ^ 2 ≤
            128 * (3 * Real.log (2 / η)) * (9 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2) := by gcongr
        linarith
      have h1_le_term : 1 ≤ 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by
        have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_ge
        have hε_sq : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h1_lt_εinv.le
        have h2L : (1 : ℝ) ≤ 2 * Real.log (2 / η) := by linarith
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * (2 * Real.log (2 / η)) := by gcongr
          _ = 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) := by ring
      rw [hr_eq]; linarith
    have h2_le_2pow : (2 : ℝ) ≤ 2 ^ r := le_self_pow₀ (by norm_num) (by omega)
    have hdenom : 2 * K ^ r ≤
        Real.exp (6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K)) := by
      calc 2 * K ^ r ≤ 2 ^ r * K ^ r := mul_le_mul_of_nonneg_right h2_le_2pow (by positivity)
        _ = (2 * K) ^ r := (mul_pow 2 K r).symm
        _ = Real.exp ((r : ℝ) * Real.log (2 * K)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
        _ ≤ Real.exp (6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K)) := by
            rw [Real.exp_le_exp]; exact mul_le_mul_of_nonneg_right hr_le hlogK_pos.le
    have hexp_inv : Real.exp (-6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
          Real.log (2 / η) * Real.log (2 * K)) =
        (Real.exp (6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
          Real.log (2 / η) * Real.log (2 * K)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have hr_cast : r = max 1 ⌈128 * (max 1 ⌈Real.log (2 / η) / 2⌉₊ : ℝ) *
        (Real.exp 1 * (k : ℝ) / ε) ^ 2⌉₊ := by dsimp [r, m]; push_cast; rfl
    calc Real.exp (-6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / η) * Real.log (2 * K)) *
            (#B : ℝ)
        = (#B : ℝ) / Real.exp (6400 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 *
            Real.log (2 / η) * Real.log (2 * K)) := by
          rw [hexp_inv, mul_comm, ← div_eq_mul_inv (#B : ℝ)]
      _ ≤ (#B : ℝ) / (2 * K ^ r) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom
      _ ≤ (#T : ℝ) := by rw [hr_cast]; exact hT_card

/-- Inner-product stability from $L^\infty$ difference-convolution stability: if
`expectLinfNorm (diffConv (iterExpectConv k (normalizedIndicator X)) (diffConv h g) -
diffConv h g) ≤ ε`, then `expectInner (expectConv (iterExpectConv k (normalizedIndicator X)) h) g`
is within `ε` of `expectInner h g`, and the same bound persists after convolving with any
probability distribution `ν`. -/
theorem schoenSisask_linfty_shift_inner {G : Type*} [AddCommGroup G] [Fintype G]
    {ν : G → ℝ} (hν : IsProbDist ν) {X : Finset G} {h g : G → ℝ} {k : ℕ} {ε : ℝ}
    (hlinf : expectLinfNorm
      (diffConv (iterExpectConv k (normalizedIndicator X)) (diffConv h g) - diffConv h g) ≤ ε) :
    |expectInner (expectConv (iterExpectConv k (normalizedIndicator X)) h) g -
      expectInner h g| ≤ ε ∧
    |expectInner (expectConv ν (expectConv (iterExpectConv k (normalizedIndicator X)) h)) g -
      expectInner (expectConv ν h) g| ≤ ε := by
  obtain ⟨hν_nn, hν_sum⟩ := (isProbDist_def ν).mp hν
  let α : G → ℝ := iterExpectConv k (normalizedIndicator X)
  let D : G → ℝ := diffConv α (diffConv h g) - diffConv h g
  have hdiff_zero : ∀ f₁ f₂ : G → ℝ, diffConv f₁ f₂ 0 = expectInner f₁ f₂ := fun f₁ f₂ ↦ by
    simp [diffConv_apply, expectInner_def]
  constructor
  · have heq : expectInner (expectConv α h) g - expectInner h g = D 0 := by
      rw [← hdiff_zero, ← hdiff_zero, diffConv_expectConv]; rfl
    rw [heq]
    exact (abs_apply_le_expectLinfNorm D 0).trans hlinf
  · have heq : expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv ν h) g =
        expectInner D ν := by
      rw [expectInner_expectConv_left, expectInner_expectConv_left, diffConv_expectConv,
        expectInner_comm ν (diffConv α (diffConv h g)), expectInner_comm ν (diffConv h g),
        ← expectInner_sub_left]
    have hL1 : expectLpNorm 1 ν = 1 := by
      rw [expectLpNorm_one]
      calc 𝔼 x : G, |ν x| = 𝔼 x : G, ν x :=
            Finset.expect_congr rfl fun x _ ↦ abs_of_nonneg (hν_nn x)
        _ = 1 := hν_sum
    rw [heq]
    calc |expectInner D ν|
        ≤ expectLinfNorm D * expectLpNorm 1 ν :=
          abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one D ν
      _ = expectLinfNorm D := by rw [hL1, mul_one]
      _ ≤ ε := hlinf

end SchoenSisaskLinftyShift

/-! ### Non-Vacuity Witnesses on `ZMod 4` -/

section Witnesses

/-- Non-vacuity witness on `ZMod 4` for `PaperLib.AddChar.crootSisask_shift_even`: for
`A = B = {0, 1}` with doubling `K = 3 / 2`, proper difference set `B - B ≠ Finset.univ`, and
nonzero `f = indicatorFun {0, 1}`, the translated-subset Croot–Sisask lemma produces a fiber
`T ⊆ B` and basepoint `t₀ ∈ T` whose shifted subset gives `(1 / 2)`-$L^2$-almost-periods. -/
private theorem crootSisask_shift_even_zmodFour_witness :
    let A : Finset (ZMod 4) := {0, 1}
    let B : Finset (ZMod 4) := {0, 1}
    let f : ZMod 4 → ℝ := indicatorFun A
    B - B ≠ Finset.univ ∧ 0 < expectLpNorm 2 f ∧
      ∃ (T : Finset (ZMod 4)) (t₀ : ZMod 4), T ⊆ B ∧ t₀ ∈ T ∧
        (#B : ℝ) / (2 * (3 / 2 : ℝ) ^ ⌈128 * (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 2⌉₊) ≤ (#T : ℝ) ∧
        ∀ t ∈ T.image (fun b ↦ b - t₀),
          expectLpNorm (2 * 1)
            (translateFun (expectConv (normalizedIndicator A) f) t -
              expectConv (normalizedIndicator A) f) ≤
            (1 / 2 : ℝ) * expectLpNorm (2 * 1) f := by
  intro A B f
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hB : B.Nonempty := ⟨0, by simp [B]⟩
  have hne : B - B ≠ Finset.univ := by decide
  have hf_pos : 0 < expectLpNorm 2 f := by
    rw [expectLpNorm_def]
    refine Real.rpow_pos_of_pos ?_ _
    have hsum : 𝔼 x : ZMod 4, |indicatorFun A x| ^ 2 = (#A : ℝ) / (Fintype.card (ZMod 4) : ℝ) := by
      rw [← expect_indicatorFun A]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [indicatorFun_eq_one_of_mem hx, abs_one, one_pow]
      · rw [indicatorFun_eq_zero_of_notMem hx, abs_zero, zero_pow two_ne_zero]
    rw [hsum]
    exact div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hK : (#(A + B) : ℝ) ≤ (3 / 2 : ℝ) * (#A : ℝ) := by
    have hAB : A + B = {0, 1, 2} := by decide
    have hcA : #A = 2 := by decide
    have hcAB : #(A + B) = 3 := by rw [hAB]; decide
    rw [hcAB, hcA]; norm_num
  have hcs := crootSisask_shift_even hA hB (by norm_num) hK (ε := (1 / 2 : ℝ)) (by norm_num)
    (m := 1) le_rfl f
  simpa only [Nat.cast_one] using And.intro hne (And.intro hf_pos hcs)

/-- Non-vacuity witness on `ZMod 4` combining `PaperLib.AddChar.schoenSisask_linfty_shift_exp` and
`PaperLib.AddChar.schoenSisask_linfty_shift_inner` on the genuine proper subset `A = B = S = {0, 1}`
with doubling `K = 3 / 2`, accuracy `ε = 1 / 2`, iteration `k = 2`, and smoothing distribution
`ν = normalizedIndicator A`. -/
private theorem schoenSisask_linfty_shift_zmodFour_witness :
    let A : Finset (ZMod 4) := {0, 1}
    let h : ZMod 4 → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
    let g : ZMod 4 → ℝ := indicatorFun A
    A - A ≠ Finset.univ ∧
      ∃ (T : Finset (ZMod 4)) (t₀ : ZMod 4), T ⊆ A ∧ t₀ ∈ T ∧
        Real.exp (-6400 * (2 : ℝ) ^ 2 * (1 / 2 : ℝ)⁻¹ ^ 2 *
          Real.log (2 / min ((#A : ℝ) / (#A : ℝ)) 1) * Real.log (2 * (3 / 2 : ℝ))) *
          (#A : ℝ) ≤ (#T : ℝ) ∧
        |expectInner (expectConv (iterExpectConv 2
            (normalizedIndicator (T.image fun b ↦ b - t₀))) h) g -
          expectInner h g| ≤ 1 / 2 ∧
        |expectInner (expectConv (normalizedIndicator A)
            (expectConv (iterExpectConv 2
              (normalizedIndicator (T.image fun b ↦ b - t₀))) h)) g -
          expectInner (expectConv (normalizedIndicator A) h) g| ≤ 1 / 2 := by
  intro A h g
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hne : A - A ≠ Finset.univ := by decide
  have hK : (#(A + A) : ℝ) ≤ (3 / 2 : ℝ) * (#A : ℝ) := by
    have hAA : A + A = {0, 1, 2} := by decide
    have hcA : #A = 2 := by decide
    have hcAA : #(A + A) = 3 := by rw [hAA]; decide
    rw [hcAA, hcA]; norm_num
  obtain ⟨T, t₀, hT_sub, ht₀, hT_card, hT_linf⟩ :=
    schoenSisask_linfty_shift_exp hA hA hA hA (by norm_num) hK (ε := (1 / 2 : ℝ)) (by norm_num)
      (k := 2) (by norm_num)
  have hinner := schoenSisask_linfty_shift_inner (isProbDist_normalizedIndicator hA) hT_linf
  exact ⟨hne, T, t₀, hT_sub, ht₀, hT_card, hinner.1, hinner.2⟩

end Witnesses

end PaperLib.AddChar
