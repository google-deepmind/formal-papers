module

public import PaperLib.Analysis.CantorDyadicGroup.FejerMean

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dyadic Martingales, Hardy Spaces `H_p(G)`, and Dyadic `p`-Atoms

This file develops dyadic martingales adapted to the coset filtration of `CantorDyadicGroup`,
martingale Walsh–Fourier partial sums and Walsh–Fejér means, the dyadic maximal function,
the martingale Hardy spaces `H_p(G)` (`0 < p ≤ 1`), dyadic `p`-atoms, and `ℓ^p`-summable
atomic series.

## Main declarations

* `CantorDyadicGroup.IsDyadicMartingale`, `CantorDyadicGroup.isDyadicMartingale_def`,
  `CantorDyadicGroup.IsDyadicMartingale.setIntegral_dyadicCoset_eq`,
  `CantorDyadicGroup.IsDyadicMartingale.walshPartialSum_two_pow_eq`,
  `CantorDyadicGroup.IsDyadicMartingale.walshCoeff_eq`,
  `CantorDyadicGroup.isDyadicMartingale_walshPartialSum_two_pow`: dyadic martingales adapted to
  the coset filtration of `CantorDyadicGroup` and consistency across dyadic levels.
* `CantorDyadicGroup.martingaleWalshCoeff`, `CantorDyadicGroup.martingalePartialSum`,
  `CantorDyadicGroup.martingaleFejerMean`,
  `CantorDyadicGroup.IsDyadicMartingale.martingalePartialSum_eq`,
  `CantorDyadicGroup.IsDyadicMartingale.martingaleFejerMean_eq`,
  `CantorDyadicGroup.IsDyadicMartingale.martingalePartialSum_two_pow_eq`,
  `CantorDyadicGroup.martingaleWalshCoeff_walshPartialSum_two_pow`: Walsh–Fourier coefficients,
  partial sums, and Walsh–Fejér means of dyadic martingales.
* `CantorDyadicGroup.dyadicMaximal`, `CantorDyadicGroup.eDyadicHardyQuasiNorm`,
  `CantorDyadicGroup.MemDyadicHardy`, `CantorDyadicGroup.IsDyadicHardyAtom`,
  `CantorDyadicGroup.isDyadicHardyAtom_const_one`, `CantorDyadicGroup.IsDyadicHardyAtom.integrable`,
  `CantorDyadicGroup.eDyadicHardyQuasiNorm_atom_le_one`,
  `CantorDyadicGroup.IsDyadicHardyAtom.memDyadicHardy`,
  `CantorDyadicGroup.eDyadicHardyQuasiNorm_martingalePartialSum_two_pow_le`,
  `CantorDyadicGroup.memDyadicHardy_of_summable_atoms`: the dyadic maximal operator, the
  `H_p(G)` quasi-norm (`0 < p ≤ 1`), dyadic `p`-atoms, and `ℓ^p`-summable atomic series.

## References

* F. Weisz, *Martingale Hardy Spaces and their Applications in Fourier Analysis*, Lecture Notes
  in Mathematics 1568, Springer, 1994, Chapter 2.
* F. Weisz, *Summability of Multi-Dimensional Fourier Series and Hardy Spaces*, Kluwer Academic
  Publishers, 2002, Chapter 2.
* L.-E. Persson, G. Tephnadze, and F. Weisz, *Martingale Hardy Spaces and Summability of
  One-Dimensional Vilenkin–Fourier Series*, Birkhäuser, 2022.
* Davit Baramidze, Lars-Erik Persson, George Tephnadze, *Some new restricted maximal operators
  of Fejér means of Walsh-Fourier series in the space $H_{1/2}$*, arXiv:2302.12997 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace CantorDyadicGroup

/-! ### 1. Dyadic Martingales and Martingale Walsh–Fejér Means -/

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private def dyadicFlipCoord (r : ℕ) : CantorDyadicGroup := ofSeq fun i ↦ if i = r then 1 else 0

private theorem disjoint_dyadicCoset_succ (r : ℕ) (z : CantorDyadicGroup) :
    Disjoint (dyadicCoset (r + 1) z) (dyadicCoset (r + 1) (z + dyadicFlipCoord r)) := by
  rw [disjoint_left]; intro y hy0 hy1
  have h0 := mem_dyadicCoset_iff.mp hy0 r (Nat.lt_succ_self r)
  have h1 := mem_dyadicCoset_iff.mp hy1 r (Nat.lt_succ_self r)
  simp only [add_apply, dyadicFlipCoord, ofSeq_apply, ↓reduceIte, h0] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrArg (fun a : ZMod 2 ↦ a - z r) h1.symm)

private theorem dyadicCoset_eq_union_succ (r : ℕ) (z : CantorDyadicGroup) :
    dyadicCoset r z = dyadicCoset (r + 1) z ∪ dyadicCoset (r + 1) (z + dyadicFlipCoord r) := by
  ext y; simp only [mem_dyadicCoset_iff, mem_union, add_apply, dyadicFlipCoord, ofSeq_apply]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases zmod2_cases (y r - z r) with hr | hr
    · refine Or.inl fun i hi ↦ ?_
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact sub_eq_zero.mp hr
      · exact hy i hlt
    · refine Or.inr fun i hi ↦ ?_
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · simp only [↓reduceIte]; simpa [add_comm] using congrArg (· + z i) hr
      · simp only [hlt.ne, ↓reduceIte, add_zero]; exact hy i hlt
  · rintro (hy | hy) i hi
    · exact hy i (Nat.lt_succ_of_lt hi)
    · simpa [hi.ne] using hy i (Nat.lt_succ_of_lt hi)

private theorem setIntegral_dyadicCoset_eq_sum_succ {g : CantorDyadicGroup → ℝ}
    (hg : Integrable g haar) (r : ℕ) (z : CantorDyadicGroup) :
    ∫ y in dyadicCoset r z, g y ∂haar = (∫ y in dyadicCoset (r + 1) z, g y ∂haar) +
      ∫ y in dyadicCoset (r + 1) (z + dyadicFlipCoord r), g y ∂haar := by
  rw [dyadicCoset_eq_union_succ r z, setIntegral_union (disjoint_dyadicCoset_succ r z)
    (measurableSet_dyadicCoset _ _) hg.integrableOn hg.integrableOn]

private theorem setIntegral_dyadicCoset_of_isCosetConst {m : ℕ} {g : CantorDyadicGroup → ℝ}
    (hg : IsCosetConst m g) (x : CantorDyadicGroup) :
    ∫ y in dyadicCoset m x, g y ∂haar = (2 : ℝ)⁻¹ ^ m * g x := by
  rw [setIntegral_congr_fun (measurableSet_dyadicCoset m x) (fun _ hy ↦ hg hy),
    setIntegral_const, smul_eq_mul, haarReal_dyadicCoset]

private theorem integrable_mul_walsh_of_integrable {g : CantorDyadicGroup → ℝ}
    (hg : Integrable g haar) (k : ℕ) : Integrable (fun y ↦ g y * walsh k y) haar := by
  simpa [mul_comm] using hg.bdd_mul (c := 1) (measurable_walsh k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- A sequence `F : ℕ → CantorDyadicGroup → ℝ` is a dyadic martingale if each `F n` is constant
on level-`n` dyadic cosets and `∫_{K_n(x)} F_{n+1} dλ = 2⁻ⁿ F_n(x)` for all `n` and `x`. -/
@[expose] def IsDyadicMartingale (F : ℕ → CantorDyadicGroup → ℝ) : Prop :=
  (∀ n, IsCosetConst n (F n)) ∧
    (∀ n x, ∫ y in dyadicCoset n x, F (n + 1) y ∂haar = (2 : ℝ)⁻¹ ^ n * F n x)

theorem isDyadicMartingale_def (F : ℕ → CantorDyadicGroup → ℝ) :
    IsDyadicMartingale F = ((∀ n, IsCosetConst n (F n)) ∧
      (∀ n x, ∫ y in dyadicCoset n x, F (n + 1) y ∂haar = (2 : ℝ)⁻¹ ^ n * F n x)) := rfl

theorem IsDyadicMartingale.isCosetConst {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) (n : ℕ) : IsCosetConst n (F n) := hF.1 n

theorem IsDyadicMartingale.integrable {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) (n : ℕ) : Integrable (F n) haar := (hF.isCosetConst n).integrable

private theorem IsDyadicMartingale.setIntegral_dyadicCoset_succ_eq
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : IsDyadicMartingale F) :
    ∀ (d m : ℕ) (x : CantorDyadicGroup),
      ∫ y in dyadicCoset m x, F (m + d + 1) y ∂haar = ∫ y in dyadicCoset m x, F (m + d) y ∂haar
  | 0, m, x => by
    simp only [Nat.add_zero]
    rw [hF.2 m x, setIntegral_dyadicCoset_of_isCosetConst (hF.isCosetConst m) x]
  | d + 1, m, x => by
    rw [setIntegral_dyadicCoset_eq_sum_succ (hF.integrable _) m x,
      setIntegral_dyadicCoset_eq_sum_succ (hF.integrable _) m x,
      show m + (d + 1) + 1 = (m + 1) + d + 1 by omega, show m + (d + 1) = (m + 1) + d by omega,
      hF.setIntegral_dyadicCoset_succ_eq d (m + 1) x,
      hF.setIntegral_dyadicCoset_succ_eq d (m + 1) (x + dyadicFlipCoord m)]

/-- Martingale consistency across dyadic levels: for `m ≤ n`, the integral of `F n` over any
level-`m` coset `dyadicCoset m x` equals `2⁻ᵐ * F m x`. -/
theorem IsDyadicMartingale.setIntegral_dyadicCoset_eq {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) {m n : ℕ} (hmn : m ≤ n) (x : CantorDyadicGroup) :
    ∫ y in dyadicCoset m x, F n y ∂haar = (2 : ℝ)⁻¹ ^ m * F m x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using setIntegral_dyadicCoset_of_isCosetConst (hF.isCosetConst m) x
  | succ k ih =>
    rw [← Nat.add_assoc, hF.setIntegral_dyadicCoset_succ_eq k m x, ih (Nat.le_add_right m k)]

private theorem integral_eq_sum_dyadicEnumCoset {g : CantorDyadicGroup → ℝ}
    (hg : Integrable g haar) (m : ℕ) :
    ∫ y, g y ∂haar = ∑ j : Fin (2 ^ m), ∫ y in dyadicEnumCoset m j, g y ∂haar := by
  have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin (2 ^ m))), dyadicEnumCoset m j) = Set.univ := by
    simpa using iUnion_dyadicEnumCoset m
  rw [← setIntegral_univ, ← huniv, integral_biUnion_finset Finset.univ
    (fun j _ ↦ by rw [dyadicEnumCoset_eq_dyadicCoset]; exact measurableSet_dyadicCoset m _)
    (fun j _ k _ hjk ↦ pairwise_disjoint_dyadicEnumCoset m hjk) (fun _ _ ↦ hg.integrableOn)]

/-- For `k < 2 ^ m` and `m ≤ n`, the `k`-th Walsh–Fourier coefficient of `F n` equals that of
`F m`. -/
theorem IsDyadicMartingale.walshCoeff_eq {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) {k m n : ℕ} (hkm : k < 2 ^ m) (hmn : m ≤ n) :
    walshCoeff (F n) k = walshCoeff (F m) k := by
  rw [walshCoeff_def, walshCoeff_def,
    integral_eq_sum_dyadicEnumCoset (integrable_mul_walsh_of_integrable (hF.integrable n) k) m,
    integral_eq_sum_dyadicEnumCoset (integrable_mul_walsh_of_integrable (hF.integrable m) k) m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dyadicEnumCoset_eq_dyadicCoset]; set a := dyadicEnumRep m j
  have hcongr : ∀ g : CantorDyadicGroup → ℝ,
      ∫ y in dyadicCoset m a, g y * walsh k y ∂haar =
        ∫ y in dyadicCoset m a, g y * walsh k a ∂haar := fun g ↦
    setIntegral_congr_fun (measurableSet_dyadicCoset m a) fun _ hy ↦ by
      rw [isCosetConst_walsh hkm hy]
  rw [hcongr (F n), hcongr (F m), integral_mul_const, integral_mul_const,
    hF.setIntegral_dyadicCoset_eq hmn a,
    setIntegral_dyadicCoset_of_isCosetConst (hF.isCosetConst m) a]

/-- For `m ≤ n`, the `2 ^ m`-th Walsh–Fourier partial sum of `F n` recovers `F m`. -/
theorem IsDyadicMartingale.walshPartialSum_two_pow_eq {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) {m n : ℕ} (hmn : m ≤ n) (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ m) (F n) x = F m x := by
  rw [walshPartialSum_def, Finset.sum_congr rfl fun k hk ↦ by
      rw [hF.walshCoeff_eq (Finset.mem_range.mp hk) hmn],
    ← (hF.isCosetConst m).eq_sum_walshCoeff_mul_walsh x]

/-- For any `haar`-integrable `f`, the sequence `n ↦ walshPartialSum (2 ^ n) f` is a dyadic
martingale. -/
theorem isDyadicMartingale_walshPartialSum_two_pow {f : CantorDyadicGroup → ℝ}
    (_hf : Integrable f haar) : IsDyadicMartingale (fun n x ↦ walshPartialSum (2 ^ n) f x) := by
  refine ⟨fun n ↦ ?_, fun n x ↦ ?_⟩
  · simpa [walshPartialSum_def] using IsCosetConst.finset_sum (Finset.range (2 ^ n)) fun k hk ↦
      (isCosetConst_walsh (Finset.mem_range.mp hk)).smul (walshCoeff f k)
  · have hsplit : ∀ y, walshPartialSum (2 ^ (n + 1)) f y =
        (∑ k ∈ Finset.range (2 ^ n), walshCoeff f k * walsh k y) +
          ∑ r ∈ Finset.range (2 ^ n), walshCoeff f (2 ^ n + r) * walsh (2 ^ n + r) y := fun y ↦ by
      rw [walshPartialSum_def, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]
    simp_rw [hsplit]
    rw [integral_add
        (integrable_finsetSum _ fun k _ ↦ ((integrable_walsh k).const_mul _).integrableOn)
        (integrable_finsetSum _ fun r _ ↦ ((integrable_walsh _).const_mul _).integrableOn),
      integral_finsetSum _ fun k _ ↦ ((integrable_walsh k).const_mul _).integrableOn,
      integral_finsetSum _ fun r _ ↦ ((integrable_walsh _).const_mul _).integrableOn]
    have hlow : ∑ k ∈ Finset.range (2 ^ n),
        ∫ y in dyadicCoset n x, walshCoeff f k * walsh k y ∂haar =
        (2 : ℝ)⁻¹ ^ n * walshPartialSum (2 ^ n) f x := by
      rw [walshPartialSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_const_mul,
        setIntegral_dyadicCoset_of_isCosetConst (isCosetConst_walsh (Finset.mem_range.mp hk)) x]
      ring
    have hhigh : ∑ r ∈ Finset.range (2 ^ n),
        ∫ y in dyadicCoset n x, walshCoeff f (2 ^ n + r) * walsh (2 ^ n + r) y ∂haar = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      have hk_hi : 2 ^ n + r < 2 ^ (n + 1) := by
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      have hz := setIntegral_dyadicCoset_walsh_eq_zero (n := n + 1)
        (Nat.le_add_left 1 n) (by simp) hk_hi x
      simp only [Nat.add_sub_cancel] at hz; rw [integral_const_mul, hz, mul_zero]
    rw [hlow, hhigh, add_zero]

/-- The `k`-th Walsh–Fourier coefficient
`\widehat{F}(k) := \widehat{F_{\lfloor\log_2 k\rfloor+1}}(k)` of a dyadic martingale `F`
(using `Nat.log 2 0 = 0`, so at `k = 0` this evaluates `walshCoeff (F 1) 0`). -/
@[expose] noncomputable def martingaleWalshCoeff (F : ℕ → CantorDyadicGroup → ℝ) (k : ℕ) : ℝ :=
  walshCoeff (F (Nat.log 2 k + 1)) k

theorem martingaleWalshCoeff_def (F : ℕ → CantorDyadicGroup → ℝ) (k : ℕ) :
    martingaleWalshCoeff F k = walshCoeff (F (Nat.log 2 k + 1)) k := rfl

@[simp] theorem martingaleWalshCoeff_zero (k : ℕ) : martingaleWalshCoeff 0 k = 0 := by
  simp [martingaleWalshCoeff_def, walshCoeff_def]

/-- The `n`-th Walsh–Fourier partial sum `S_n F(x) = ∑_{k < n} \widehat{F}(k) w_k(x)` of a
dyadic martingale `F`. -/
@[expose] noncomputable def martingalePartialSum (n : ℕ) (F : ℕ → CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) : ℝ :=
  ∑ k ∈ Finset.range n, martingaleWalshCoeff F k * walsh k x

theorem martingalePartialSum_def (n : ℕ) (F : ℕ → CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) :
    martingalePartialSum n F x = ∑ k ∈ Finset.range n, martingaleWalshCoeff F k * walsh k x := rfl

@[simp] theorem martingalePartialSum_zero (n : ℕ) (x : CantorDyadicGroup) :
    martingalePartialSum n 0 x = 0 := by
  simp [martingalePartialSum_def]

/-- The `n`-th Walsh–Fejér mean `\sigma_n F(x) = n⁻¹ * ∑_{k < n} S_{k+1} F(x)` of a dyadic
martingale `F`. -/
@[expose] noncomputable def martingaleFejerMean (n : ℕ) (F : ℕ → CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, martingalePartialSum (k + 1) F x

theorem martingaleFejerMean_def (n : ℕ) (F : ℕ → CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) :
    martingaleFejerMean n F x =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, martingalePartialSum (k + 1) F x := rfl

@[simp] theorem martingaleFejerMean_zero (n : ℕ) (x : CantorDyadicGroup) :
    martingaleFejerMean n 0 x = 0 := by
  simp [martingaleFejerMean_def]

private theorem lt_two_pow_min_log_succ {k m : ℕ} (hkm : k < 2 ^ m) :
    k < 2 ^ min (Nat.log 2 k + 1) m := by
  rcases le_total (Nat.log 2 k + 1) m with h | h
  · rw [min_eq_left h]; exact Nat.lt_pow_succ_log_self (by decide) k
  · rw [min_eq_right h]; exact hkm

/-- For `n ≤ 2 ^ m`, the `n`-th Walsh partial sum of a dyadic martingale `F` equals `S_n(F_m)`. -/
theorem IsDyadicMartingale.martingalePartialSum_eq {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) {n m : ℕ} (hnm : n ≤ 2 ^ m) (x : CantorDyadicGroup) :
    martingalePartialSum n F x = walshPartialSum n (F m) x := by
  rw [martingalePartialSum_def, walshPartialSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hr := lt_two_pow_min_log_succ ((Finset.mem_range.mp hk).trans_le hnm)
  rw [martingaleWalshCoeff_def, hF.walshCoeff_eq hr (min_le_left _ _),
    ← hF.walshCoeff_eq hr (min_le_right _ _)]

/-- For `n ≤ 2 ^ m`, the `n`-th Walsh–Fejér mean of a dyadic martingale `F` equals
`\sigma_n(F_m)`. -/
theorem IsDyadicMartingale.martingaleFejerMean_eq {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) {n m : ℕ} (hnm : n ≤ 2 ^ m) (x : CantorDyadicGroup) :
    martingaleFejerMean n F x = walshFejerMean n (F m) x := by
  rw [martingaleFejerMean_def, walshFejerMean_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    hF.martingalePartialSum_eq ((Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans hnm) x

/-- For every `k : ℕ`, `S_{2^k} F = F_k` on any dyadic martingale `F`. -/
theorem IsDyadicMartingale.martingalePartialSum_two_pow_eq {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) (k : ℕ) (x : CantorDyadicGroup) :
    martingalePartialSum (2 ^ k) F x = F k x := by
  rw [hF.martingalePartialSum_eq le_rfl x, hF.walshPartialSum_two_pow_eq le_rfl x]

/-- For any `haar`-integrable `f`, the martingale Walsh coefficients of `(S_{2^n} f)_{n ≥ 0}`
coincide with `\widehat{f}(k)`. -/
theorem martingaleWalshCoeff_walshPartialSum_two_pow {f : CantorDyadicGroup → ℝ}
    (_hf : Integrable f haar) (k : ℕ) :
    martingaleWalshCoeff (fun n x ↦ walshPartialSum (2 ^ n) f x) k = walshCoeff f k := by
  rw [martingaleWalshCoeff_def, walshCoeff_def]
  have hsum : (fun x ↦ walshPartialSum (2 ^ (Nat.log 2 k + 1)) f x * walsh k x) =
      fun x ↦ ∑ j ∈ Finset.range (2 ^ (Nat.log 2 k + 1)),
        walshCoeff f j * (walsh j x * walsh k x) := by
    funext x; simp [walshPartialSum_def, Finset.sum_mul, mul_assoc]
  rw [hsum, integral_finsetSum _ fun j _ ↦
    (integrable_mul_walsh_of_integrable (integrable_walsh j) k).const_mul _]
  have hterm : ∀ j ∈ Finset.range (2 ^ (Nat.log 2 k + 1)),
      ∫ x, walshCoeff f j * (walsh j x * walsh k x) ∂haar =
        if j = k then walshCoeff f k else 0 := fun j _ ↦ by
    rw [integral_const_mul, integral_walsh_mul_walsh]; split_ifs with hjk <;> simp [hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_range.mpr (Nat.lt_pow_succ_log_self (by decide) k)) h]

/-! ### 2. Dyadic Maximal Function, Hardy Space `H_p(G)`, and Dyadic `p`-Atoms -/

/-- The dyadic maximal function `F^*(x) = \sup_{n \in \mathbb{N}} |F_n(x)|` in `ℝ≥0∞`. -/
@[expose] noncomputable def dyadicMaximal (F : ℕ → CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal |F n x|

theorem dyadicMaximal_def (F : ℕ → CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    dyadicMaximal F x = ⨆ n : ℕ, ENNReal.ofReal |F n x| := rfl

@[simp] theorem dyadicMaximal_zero (x : CantorDyadicGroup) : dyadicMaximal 0 x = 0 := by
  simp [dyadicMaximal_def]

/-- The `p`-th power integral `∫⁻ x, (F^*(x))^p ∂haar` defining the `H_p(G)` quasi-norm. -/
@[expose] noncomputable def eDyadicHardyQuasiNorm (p : ℝ) (F : ℕ → CantorDyadicGroup → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, dyadicMaximal F x ^ p ∂haar

theorem eDyadicHardyQuasiNorm_def (p : ℝ) (F : ℕ → CantorDyadicGroup → ℝ) :
    eDyadicHardyQuasiNorm p F = ∫⁻ x, dyadicMaximal F x ^ p ∂haar := rfl

@[simp] theorem eDyadicHardyQuasiNorm_zero {p : ℝ} (hp : 0 < p) :
    eDyadicHardyQuasiNorm p 0 = 0 := by
  simp [eDyadicHardyQuasiNorm_def, ENNReal.zero_rpow_of_pos hp]

/-- Membership in the dyadic martingale Hardy space `H_p(G)`: `F` is a dyadic martingale with
`∫⁻ x, (F^*(x))^p ∂haar < ∞`. -/
@[expose] def MemDyadicHardy (p : ℝ) (F : ℕ → CantorDyadicGroup → ℝ) : Prop :=
  IsDyadicMartingale F ∧ eDyadicHardyQuasiNorm p F < ∞

theorem memDyadicHardy_def (p : ℝ) (F : ℕ → CantorDyadicGroup → ℝ) :
    MemDyadicHardy p F = (IsDyadicMartingale F ∧ eDyadicHardyQuasiNorm p F < ∞) := rfl

/-- A measurable function `a : CantorDyadicGroup → ℝ` is a dyadic `p`-atom if either `a ≡ 1`
or there exist `M : ℕ` and `x₀ : CantorDyadicGroup` such that `a` vanishes outside
`dyadicCoset M x₀`, has zero Haar integral on `dyadicCoset M x₀`, and satisfies
`|a x| ≤ 2 ^ (M / p)` everywhere. -/
@[expose] def IsDyadicHardyAtom (p : ℝ) (a : CantorDyadicGroup → ℝ) : Prop :=
  (a = fun _ ↦ 1) ∨
    ∃ (M : ℕ) (x₀ : CantorDyadicGroup),
      Measurable a ∧ (∀ x ∉ dyadicCoset M x₀, a x = 0) ∧
        (∫ x in dyadicCoset M x₀, a x ∂haar = 0) ∧
        (∀ x, |a x| ≤ (2 : ℝ) ^ ((M : ℝ) / p))

theorem isDyadicHardyAtom_def (p : ℝ) (a : CantorDyadicGroup → ℝ) :
    IsDyadicHardyAtom p a = ((a = fun _ ↦ 1) ∨
      ∃ (M : ℕ) (x₀ : CantorDyadicGroup), Measurable a ∧ (∀ x ∉ dyadicCoset M x₀, a x = 0) ∧
        (∫ x in dyadicCoset M x₀, a x ∂haar = 0) ∧
        (∀ x, |a x| ≤ (2 : ℝ) ^ ((M : ℝ) / p))) := rfl

/-- The constant function `1` is a dyadic `p`-atom for every `p : ℝ`. -/
theorem isDyadicHardyAtom_const_one (p : ℝ) : IsDyadicHardyAtom p (fun _ ↦ 1) := Or.inl rfl

/-- Every dyadic `p`-atom is `haar`-integrable. -/
theorem IsDyadicHardyAtom.integrable {p : ℝ} {a : CantorDyadicGroup → ℝ}
    (ha : IsDyadicHardyAtom p a) : Integrable a haar := by
  rcases ha with rfl | ⟨M, _, hmeas, _, _, hbdd⟩
  · exact integrable_const 1
  · exact Integrable.of_bound hmeas.aestronglyMeasurable ((2 : ℝ) ^ ((M : ℝ) / p))
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)

private theorem walshPartialSum_two_pow_eq_two_pow_mul_setIntegral {f : CantorDyadicGroup → ℝ}
    (hf : Integrable f haar) (n : ℕ) (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ n) f x = (2 : ℝ) ^ n * ∫ t in dyadicCoset n x, f t ∂haar := by
  rw [walshPartialSum_eq_integral hf (2 ^ n) x]
  have hker : ∀ t, f t * dirichletKernel (2 ^ n) (x + t) =
      (dyadicCoset n x).indicator (fun s ↦ (2 : ℝ) ^ n * f s) t := fun t ↦ by
    rw [dirichletKernel_two_pow]
    have hmem : x + t ∈ dyadicSubgroup n ↔ t ∈ dyadicCoset n x := by
      rw [mem_dyadicSubgroup_iff, mem_dyadicCoset_iff]
      refine forall₂_congr fun i _ ↦ ?_; rw [add_apply]
      rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (t i) with ht | ht <;>
        simp [hx, ht, show (1 : ZMod 2) + 1 = 0 by decide]
    by_cases ht : t ∈ dyadicCoset n x
    · simp [ht, hmem.mpr ht, mul_comm]
    · rw [indicator_of_notMem ht, ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mp h) ht, mul_zero]
  simp_rw [hker]; rw [integral_indicator (measurableSet_dyadicCoset n x), integral_const_mul]

private theorem walshPartialSum_two_pow_atom_eq_zero_of_lt {M n : ℕ} (hnm : n < M)
    {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ} (ha_int : Integrable a haar)
    (hsupp : ∀ x ∉ dyadicCoset M x₀, a x = 0)
    (hmean : ∫ x in dyadicCoset M x₀, a x ∂haar = 0) (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ n) a x = 0 := by
  rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral ha_int n x]
  have hsub : dyadicCoset M x₀ ⊆ dyadicCoset n x₀ := dyadicCoset_antitone x₀ hnm.le
  rcases disjoint_or_eq_dyadicCoset n x x₀ with hdisj | heq
  · rw [setIntegral_congr_fun (measurableSet_dyadicCoset n x)
      (fun t ht ↦ hsupp t fun htM ↦ disjoint_left.mp hdisj ht (hsub htM))]; simp
  · rw [heq]
    have hdiff := setIntegral_sdiff (measurableSet_dyadicCoset M x₀) ha_int.integrableOn hsub
    rw [setIntegral_congr_fun ((measurableSet_dyadicCoset n x₀).diff
      (measurableSet_dyadicCoset M x₀)) (fun t ht ↦ hsupp t ht.2)] at hdiff
    simp only [integral_zero, hmean, sub_zero] at hdiff; rw [← hdiff, mul_zero]

private theorem walshPartialSum_two_pow_atom_eq_zero_of_not_mem {M n : ℕ}
    {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ} (ha_int : Integrable a haar)
    (hsupp : ∀ x ∉ dyadicCoset M x₀, a x = 0)
    (hmean : ∫ x in dyadicCoset M x₀, a x ∂haar = 0)
    {x : CantorDyadicGroup} (hx : x ∉ dyadicCoset M x₀) :
    walshPartialSum (2 ^ n) a x = 0 := by
  rcases lt_or_ge n M with hnm | hMn
  · exact walshPartialSum_two_pow_atom_eq_zero_of_lt hnm ha_int hsupp hmean x
  · rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral ha_int n x]
    have hdisj : Disjoint (dyadicCoset M x) (dyadicCoset M x₀) :=
      (disjoint_or_eq_dyadicCoset M x x₀).resolve_right fun heq ↦
        hx (heq ▸ self_mem_dyadicCoset M x)
    rw [setIntegral_congr_fun (measurableSet_dyadicCoset n x)
      (fun t ht ↦ hsupp t fun htM ↦ disjoint_left.mp hdisj (dyadicCoset_antitone x hMn ht) htM)]
    simp

private theorem abs_walshPartialSum_two_pow_atom_le {M : ℕ}
    {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ} (ha_int : Integrable a haar)
    (hsupp : ∀ x ∉ dyadicCoset M x₀, a x = 0)
    (hmean : ∫ x in dyadicCoset M x₀, a x ∂haar = 0)
    {B : ℝ} (hbdd : ∀ x, |a x| ≤ B) (n : ℕ) (x : CantorDyadicGroup) :
    |walshPartialSum (2 ^ n) a x| ≤ B := by
  rcases lt_or_ge n M with hnm | hMn
  · rw [walshPartialSum_two_pow_atom_eq_zero_of_lt hnm ha_int hsupp hmean x, abs_zero]
    exact (abs_nonneg (a x)).trans (hbdd x)
  · rw [walshPartialSum_two_pow_eq_two_pow_mul_setIntegral ha_int n x, abs_mul,
      abs_of_pos (by positivity)]
    have hle : |∫ t in dyadicCoset n x, a t ∂haar| ≤ B * haar.real (dyadicCoset n x) :=
      abs_integral_le_integral_abs.trans ((setIntegral_mono_on ha_int.integrableOn.abs
        (integrableOn_const (hs := measure_ne_top haar _)) (measurableSet_dyadicCoset n x)
        fun t _ ↦ hbdd t).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
    rw [haarReal_dyadicCoset, ← mul_assoc, mul_comm ((2 : ℝ) ^ n) B, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]

private theorem walshPartialSum_two_pow_const_one (n : ℕ) (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ n) (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [walshPartialSum_def]
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      walshCoeff (fun _ ↦ (1 : ℝ)) k * walsh k x = if k = 0 then 1 else 0 := fun k _ ↦ by
    rw [walshCoeff_const]; split_ifs with hk <;> simp [hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.two_pow_pos n)) h]

/-- Every dyadic `p`-atom `a` satisfies `eDyadicHardyQuasiNorm p (S_{2^n} a) ≤ 1` for `p > 0`. -/
theorem eDyadicHardyQuasiNorm_atom_le_one {p : ℝ} (hp : 0 < p)
    {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom p a) :
    eDyadicHardyQuasiNorm p (fun n x ↦ walshPartialSum (2 ^ n) a x) ≤ 1 := by
  have ha_int : Integrable a haar := ha.integrable
  rcases ha with rfl | ⟨M, x₀, _, hsupp, hmean, hbdd⟩
  · simp [eDyadicHardyQuasiNorm_def, dyadicMaximal_def, walshPartialSum_two_pow_const_one]
  · have hpt : ∀ x, dyadicMaximal (fun n y ↦ walshPartialSum (2 ^ n) a y) x ^ p ≤
        (dyadicCoset M x₀).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((M : ℝ) / p)) ^ p) x := fun x ↦ by
      by_cases hx : x ∈ dyadicCoset M x₀
      · rw [indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
          (abs_walshPartialSum_two_pow_atom_le ha_int hsupp hmean hbdd n x)) hp.le
      · rw [indicator_of_notMem hx]
        simp [dyadicMaximal_def,
          walshPartialSum_two_pow_atom_eq_zero_of_not_mem ha_int hsupp hmean hx,
          ENNReal.zero_rpow_of_pos hp]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_indicator (measurableSet_dyadicCoset M x₀), lintegral_const,
      Measure.restrict_apply_univ, ← ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp.ne', ENNReal.rpow_natCast, haar_dyadicCoset,
      ENNReal.ofReal_ofNat, ← mul_pow,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.ofNat_ne_top, one_pow]

/-- Every dyadic `p`-atom `a` generates a martingale `(S_{2^n} a)_{n ≥ 0}` in `H_p(G)` (`p > 0`). -/
theorem IsDyadicHardyAtom.memDyadicHardy {p : ℝ} (hp0 : 0 < p) {a : CantorDyadicGroup → ℝ}
    (ha : IsDyadicHardyAtom p a) : MemDyadicHardy p (fun n x ↦ walshPartialSum (2 ^ n) a x) :=
  ⟨isDyadicMartingale_walshPartialSum_two_pow ha.integrable,
    (eDyadicHardyQuasiNorm_atom_le_one hp0 ha).trans_lt ENNReal.one_lt_top⟩

/-- Truncating a dyadic martingale `F` at `S_{2^k} F = F_k` does not increase its `H_p(G)`
quasi-norm (`p > 0`). -/
theorem eDyadicHardyQuasiNorm_martingalePartialSum_two_pow_le {p : ℝ} (hp : 0 < p)
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : IsDyadicMartingale F) (k : ℕ) :
    eDyadicHardyQuasiNorm p
        (fun n x ↦ walshPartialSum (2 ^ n) (martingalePartialSum (2 ^ k) F) x) ≤
      eDyadicHardyQuasiNorm p F := by
  have hmin : ∀ n x,
      walshPartialSum (2 ^ n) (martingalePartialSum (2 ^ k) F) x = F (min n k) x := fun n x ↦ by
    rw [show martingalePartialSum (2 ^ k) F = F k from
      funext fun y ↦ hF.martingalePartialSum_two_pow_eq k y]
    rcases le_total n k with hnk | hkn
    · rw [min_eq_left hnk, hF.walshPartialSum_two_pow_eq hnk x]
    · rw [min_eq_right hkn, walshPartialSum_def,
        ← ((hF.isCosetConst k).mono hkn).eq_sum_walshCoeff_mul_walsh x]
  refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp.le
  simp_rw [dyadicMaximal_def, hmin]
  exact iSup_le fun n ↦ le_iSup (fun m ↦ ENNReal.ofReal |F m x|) (min n k)

private theorem abs_walshPartialSum_two_pow_atom_le_two_pow_div {p : ℝ} (hp : 0 < p)
    {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom p a) (n : ℕ) (x : CantorDyadicGroup) :
    |walshPartialSum (2 ^ n) a x| ≤ (2 : ℝ) ^ ((n : ℝ) / p) := by
  have ha_int : Integrable a haar := ha.integrable
  rcases ha with rfl | ⟨M, x₀, _, hsupp, hmean, hbdd⟩
  · rw [walshPartialSum_two_pow_const_one, abs_one]
    exact Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg n) hp.le)
  · rcases lt_or_ge n M with hnm | hMn
    · rw [walshPartialSum_two_pow_atom_eq_zero_of_lt hnm ha_int hsupp hmean x, abs_zero]; positivity
    · exact (abs_walshPartialSum_two_pow_atom_le ha_int hsupp hmean hbdd n x).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hMn) hp.le))

private theorem summable_abs_of_summable_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {c : ι → ℝ} (hc : Summable (fun k ↦ |c k| ^ p)) : Summable (fun k ↦ |c k|) := by
  refine Summable.of_norm_bounded_eventually (g := fun k ↦ |c k| ^ p) hc ?_
  filter_upwards [hc.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)] with k hk
  rw [Real.norm_eq_abs, abs_abs]
  have hle1 : |c k| ≤ 1 := by by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hp0]
  simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle1 hp0.le hp1

private theorem ennreal_tsum_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0∞) :
    (∑' k, u k) ^ p ≤ ∑' k, u k ^ p := by
  have hfin : ∀ s : Finset ℕ, (∑ k ∈ s, u k) ^ p ≤ ∑ k ∈ s, u k ^ p := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow (u a) (∑ k ∈ s, u k) hp0.le hp1).trans
        (add_le_add_right ih _)
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  exact (ENNReal.le_rpow_inv_iff hp0).mp (iSup_le fun s ↦ (ENNReal.le_rpow_inv_iff hp0).mpr
    ((hfin s).trans (le_iSup (fun t : Finset ℕ ↦ ∑ k ∈ t, u k ^ p) s)))

/-- Conversely, every `ℓ^p`-summable linear combination of dyadic `p`-atoms (`0 < p ≤ 1`) defines
a dyadic martingale in `H_p(G)` with `‖F‖_{H_p}^p ≤ ∑_k |c_k|^p`. -/
theorem memDyadicHardy_of_summable_atoms {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {c : ℕ → ℝ} {a : ℕ → CantorDyadicGroup → ℝ}
    (ha : ∀ k, IsDyadicHardyAtom p (a k)) (hc : Summable (fun k ↦ |c k| ^ p)) :
    ∃ F : ℕ → CantorDyadicGroup → ℝ, MemDyadicHardy p F ∧
      (∀ n x, HasSum (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) (F n x)) ∧
      eDyadicHardyQuasiNorm p F ≤ ∑' k, ENNReal.ofReal (|c k| ^ p) := by
  have hc_abs : Summable (fun k ↦ |c k|) := summable_abs_of_summable_rpow hp0 hp1 hc
  let F : ℕ → CantorDyadicGroup → ℝ := fun n x ↦ ∑' k, c k * walshPartialSum (2 ^ n) (a k) x
  have hsum_term : ∀ n x, Summable (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) := fun n x ↦
    Summable.of_norm_bounded (g := fun k ↦ |c k| * (2 : ℝ) ^ ((n : ℝ) / p))
      (hc_abs.mul_right _) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_walshPartialSum_two_pow_atom_le_two_pow_div hp0 (ha k) n x) (abs_nonneg _)
  have hhas : ∀ n x, HasSum (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) (F n x) :=
    fun n x ↦ (hsum_term n x).hasSum
  have hmart : IsDyadicMartingale F := by
    refine ⟨fun n x y hy ↦ tsum_congr fun k ↦ ?_, fun n x ↦ ?_⟩
    · have hc_k := (isDyadicMartingale_walshPartialSum_two_pow (ha k).integrable).isCosetConst n hy
      dsimp only at hc_k; rw [hc_k]
    · have htsum_int := hasSum_integral_of_dominated_convergence
        (fun k _ ↦ |c k| * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / p))
        (fun k ↦ (((isDyadicMartingale_walshPartialSum_two_pow (ha k).integrable).integrable
          (n + 1)).const_mul _).integrableOn.aestronglyMeasurable)
        (fun k ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_walshPartialSum_two_pow_atom_le_two_pow_div hp0 (ha k) (n + 1) y) (abs_nonneg _))
        (Filter.Eventually.of_forall fun _ ↦ hc_abs.mul_right _)
        (integrable_const (μ := haar.restrict (dyadicCoset n x)) _)
        (Filter.Eventually.of_forall fun y ↦ hhas (n + 1) y)
      rw [htsum_int.tsum_eq.symm]
      have hstep : ∀ k, ∫ y in dyadicCoset n x, c k * walshPartialSum (2 ^ (n + 1)) (a k) y ∂haar =
          (2 : ℝ)⁻¹ ^ n * (c k * walshPartialSum (2 ^ n) (a k) x) := fun k ↦ by
        rw [integral_const_mul,
          (isDyadicMartingale_walshPartialSum_two_pow (ha k).integrable).2 n x]; ring
      simp_rw [hstep, tsum_mul_left]; rfl
  have hnorm : eDyadicHardyQuasiNorm p F ≤ ∑' k, ENNReal.ofReal (|c k| ^ p) := by
    have hmax_le : ∀ x, dyadicMaximal F x ≤ ∑' k, ENNReal.ofReal |c k| *
        dyadicMaximal (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) x := fun x ↦ iSup_le fun n ↦ by
      have habs : |F n x| ≤ ∑' k, |c k| * |walshPartialSum (2 ^ n) (a k) x| := by
        simpa [Real.norm_eq_abs, abs_mul] using norm_tsum_le_tsum_norm (hsum_term n x).norm
      have hnn : Summable (fun k ↦ |c k| * |walshPartialSum (2 ^ n) (a k) x|) := by
        simpa [Real.norm_eq_abs, abs_mul] using (hsum_term n x).norm
      refine (ENNReal.ofReal_le_ofReal habs).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hnn]
      refine tsum_le_tsum fun k ↦ ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (le_iSup (fun m ↦ ENNReal.ofReal |walshPartialSum (2 ^ m) (a k) x|) n) zero_le
    have hmeas_max : ∀ k,
        Measurable (fun x ↦ dyadicMaximal (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) x) :=
      fun k ↦ Measurable.iSup fun m ↦
        ((isDyadicMartingale_walshPartialSum_two_pow (ha k).integrable).isCosetConst
          m).measurable.norm.ennreal_ofReal
    calc eDyadicHardyQuasiNorm p F
        ≤ ∫⁻ x, (∑' k, ENNReal.ofReal |c k| *
            dyadicMaximal (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) x) ^ p ∂haar :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hmax_le x) hp0.le
      _ ≤ ∫⁻ x, ∑' k, (ENNReal.ofReal |c k| *
            dyadicMaximal (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) x) ^ p ∂haar :=
          lintegral_mono fun x ↦ ennreal_tsum_rpow_le hp0 hp1 _
      _ = ∑' k, ENNReal.ofReal (|c k| ^ p) *
            eDyadicHardyQuasiNorm p (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) := by
          rw [lintegral_tsum fun k ↦ ((hmeas_max k).const_mul _).pow_const p |>.aemeasurable]
          refine tsum_congr fun k ↦ ?_
          have hmul : ∀ x, (ENNReal.ofReal |c k| *
                dyadicMaximal (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) x) ^ p =
              ENNReal.ofReal (|c k| ^ p) *
                dyadicMaximal (fun m y ↦ walshPartialSum (2 ^ m) (a k) y) x ^ p := fun x ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
          simp_rw [hmul]; rw [lintegral_const_mul _ ((hmeas_max k).pow_const p)]; rfl
      _ ≤ ∑' k, ENNReal.ofReal (|c k| ^ p) := by
          simpa using tsum_le_tsum fun k ↦
            mul_le_mul_of_nonneg_left (eDyadicHardyQuasiNorm_atom_le_one hp0 (ha k)) zero_le
  exact ⟨F, ⟨hmart, hnorm.trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hc]; exact ENNReal.ofReal_lt_top)⟩,
    hhas, hnorm⟩

end CantorDyadicGroup
