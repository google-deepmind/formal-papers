module

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Walsh–Fourier Coefficients, Partial Sums, Dirichlet Kernels, and $L^1$ Density

Foundational Walsh–Fourier theory on `[0, 1)` equipped with normalized Lebesgue measure
`volume.restrict (Set.Ico (0 : ℝ) 1)` (identified with `MeasureTheory.unitIntervalVolume`), built on
top of `PaperLib.Analysis.HarmonicAnalysis.WalshRademacher`.

## Main declarations

* `MeasureTheory.unitIntervalVolume_eq_restrict_Ico`,
  `MeasureTheory.integral_walshFun_mul_walshFun`, `MeasureTheory.walshFun_mul_rademacherFun_eq`:
  unit-interval Lebesgue measure identification, $L^2([0, 1))$ orthonormality on `[0, 1)`, and
  dyadic shift factorization.
* `MeasureTheory.dyadicBlock`, `MeasureTheory.mem_dyadicBlock_iff`,
  `MeasureTheory.mem_dyadicBlock_iff_rademacherFun`: the unique level-$m$ dyadic interval
  containing $x \in [0, 1)$ and its Rademacher-sign characterization.
* `MeasureTheory.walshCoeff`, `MeasureTheory.walshFunPartialSum`, `MeasureTheory.walshSpec`,
  `MeasureTheory.walshPoly`: Walsh–Fourier coefficients, partial sums, Walsh spectrum, and Walsh
  polynomials, including `MeasureTheory.walshFunPartialSum_eq_of_walshSpec_disjoint_Ico` and
  `MeasureTheory.walshFunPartialSum_eq_self_of_finset_sum_lt`.
* `MeasureTheory.walshFunDirichletKernel`,
  `MeasureTheory.walshFunPartialSum_eq_integral_dirichletKernel`,
  `MeasureTheory.walshFunDirichletKernel_two_pow`,
  `MeasureTheory.walshFunPartialSum_two_pow_eq_setAverage`: Walsh–Dirichlet kernel representation
  and exact $2^m$-th partial-sum dyadic average formula.
* `MeasureTheory.integral_sq_walshFunPartialSum`, `MeasureTheory.hasSum_sq_walshCoeff`,
  `MeasureTheory.bessel_walshCoeff_le`, `MeasureTheory.tendsto_eLpNorm_walshFunPartialSum_sub`,
  `MeasureTheory.exists_walshPoly_integral_abs_sub_lt`: Parseval/Bessel estimates, $L^2$
  convergence, and $L^1([0, 1))$ density of Walsh polynomials.

## References

* Ushangi Goginava, *de la Vallée Poussin Means of Walsh-Fourier Expansions*, arXiv:2605.05135
  (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

section UnitIntervalAndBlocks

/-- `unitIntervalVolume` equals Lebesgue measure restricted to `Set.Ico (0 : ℝ) 1`. -/
theorem unitIntervalVolume_eq_restrict_Ico :
    unitIntervalVolume = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [unitIntervalVolume_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ico

/-- Integrability with respect to `unitIntervalVolume` is equivalent to `IntegrableOn` on
`Set.Ico (0 : ℝ) 1`. -/
theorem integrable_unitIntervalVolume_iff {f : ℝ → ℝ} :
    Integrable f unitIntervalVolume ↔ IntegrableOn f (Set.Ico (0 : ℝ) 1) volume := by
  rw [unitIntervalVolume_eq_restrict_Ico, IntegrableOn]

/-- Integral with respect to `unitIntervalVolume` equals set integral on `Set.Ico (0 : ℝ) 1`. -/
theorem integral_unitIntervalVolume_eq {f : ℝ → ℝ} :
    ∫ x, f x ∂unitIntervalVolume = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  rw [unitIntervalVolume_eq_restrict_Ico]

/-- Orthonormality of the Walsh functions with respect to Lebesgue measure on `[0, 1)`. -/
theorem integral_walshFun_mul_walshFun (m n : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, walshFun m x * walshFun n x = if m = n then 1 else 0 := by
  have hinner := inner_walshL2 m n
  rw [L2.inner_def] at hinner
  have hcongr : (fun x ↦ ⟪walshL2 m x, walshL2 n x⟫_ℝ) =ᵐ[unitIntervalVolume]
      fun x ↦ walshFun m x * walshFun n x := by
    filter_upwards [coeFn_walshL2 m, coeFn_walshL2 n] with x h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, integral_unitIntervalVolume_eq] at hinner
  exact hinner

/-- Dyadic block index identity: for `u < 2 ^ r`, `w_{2^r + u}(x) = r_{r + 1}(x) * w_u(x)`. -/
theorem walshFun_mul_rademacherFun_eq {r u : ℕ} (hu : u < 2 ^ r) (x : ℝ) :
    walshFun (2 ^ r + u) x = rademacherFun (r + 1) x * walshFun u x := by
  have hlt : 2 ^ r + u < 2 ^ (r + 1) := by rw [pow_succ]; omega
  rw [walshFun_eq_prod_range hlt, walshFun_eq_prod_range hu, Finset.prod_range_succ, mul_comm]
  congr 1
  · have hdiv : (2 ^ r + u) / 2 ^ r = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hu]
    simp [hdiv]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : 2 ^ r = 2 ^ i * (2 ^ (r - 1 - i) * 2) := by
      rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
    have hdiv : (2 ^ r + u) / 2 ^ i % 2 = u / 2 ^ i % 2 := by
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]; omega
    rw [hdiv]

/-- Cancellation form `r_{r + 1}(x) * w_{2^r + u}(x) = w_u(x)` for `u < 2 ^ r`. -/
theorem rademacherFun_mul_walshFun_eq {r u : ℕ} (hu : u < 2 ^ r) (x : ℝ) :
    rademacherFun (r + 1) x * walshFun (2 ^ r + u) x = walshFun u x := by
  rw [walshFun_mul_rademacherFun_eq hu, ← mul_assoc, ← sq, rademacherFun_sq, one_mul]

/-- The unique level-`m` dyadic interval `dyadicIco m ⌊2^m * x⌋₊` containing `x ∈ [0, 1)`. -/
def dyadicBlock (m : ℕ) (x : ℝ) : Set ℝ :=
  dyadicIco m ⌊(2 : ℝ) ^ m * x⌋₊

theorem dyadicBlock_def (m : ℕ) (x : ℝ) :
    dyadicBlock m x = dyadicIco m ⌊(2 : ℝ) ^ m * x⌋₊ := (rfl)

/-- At level `0`, `dyadicBlock 0 x = Set.Ico 0 1` whenever `x ∈ [0, 1)`. -/
theorem dyadicBlock_zero {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    dyadicBlock 0 x = Set.Ico (0 : ℝ) 1 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx.2
  simp [dyadicBlock_def, dyadicIco_def, hfl]

/-- Measurability of `dyadicBlock m x`. -/
@[measurability] theorem measurableSet_dyadicBlock (m : ℕ) (x : ℝ) :
    MeasurableSet (dyadicBlock m x) := by
  rw [dyadicBlock_def, dyadicIco_def]; exact measurableSet_Ico

private lemma natFloor_two_pow_mul_lt {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊(2 : ℝ) ^ m * x⌋₊ < 2 ^ m := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [Nat.floor_lt (mul_nonneg hpos.le hx.1)]
  exact_mod_cast (mul_lt_of_lt_one_right hpos hx.2 : (2 : ℝ) ^ m * x < (2 : ℝ) ^ m)

/-- For `x ∈ [0, 1)`, `dyadicBlock m x ⊆ Set.Ico (0 : ℝ) 1`. -/
theorem dyadicBlock_subset_Ico {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    dyadicBlock m x ⊆ Set.Ico (0 : ℝ) 1 := by
  intro y hy
  rw [dyadicBlock_def, dyadicIco_def, Set.mem_Ico] at hy
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlt : (⌊(2 : ℝ) ^ m * x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast natFloor_two_pow_mul_lt hx
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hpos.le).trans hy.1,
    hy.2.trans_le ((div_le_one hpos).2 hlt)⟩

/-- Membership characterization of `dyadicBlock m x` for `x ∈ [0, 1)`. -/
theorem mem_dyadicBlock_iff {m : ℕ} {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    y ∈ dyadicBlock m x ↔
      y ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊(2 : ℝ) ^ m * y⌋₊ = ⌊(2 : ℝ) ^ m * x⌋₊ := by
  constructor
  · intro hy
    have hyIco := dyadicBlock_subset_Ico hx hy
    have h2y : 0 ≤ (2 : ℝ) ^ m * y := mul_nonneg (by positivity) hyIco.1
    rw [dyadicBlock_def, mem_dyadicIco_iff] at hy
    refine ⟨hyIco, ?_⟩
    rw [← Int.ofNat_inj, Int.natCast_floor_eq_floor h2y]
    exact hy
  · rintro ⟨hy, hfl⟩
    have h2y : 0 ≤ (2 : ℝ) ^ m * y := mul_nonneg (by positivity) hy.1
    rw [dyadicBlock_def, mem_dyadicIco_iff, ← Int.natCast_floor_eq_floor h2y, hfl]

/-- Every `x ∈ [0, 1)` belongs to `dyadicBlock m x`. -/
theorem mem_dyadicBlock_self {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ dyadicBlock m x :=
  (mem_dyadicBlock_iff hx).2 ⟨hx, rfl⟩

/-- Volume of `dyadicBlock m x` is `ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹)`. -/
theorem volume_dyadicBlock (m : ℕ) (x : ℝ) :
    volume (dyadicBlock m x) = ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
  rw [dyadicBlock_def, dyadicIco_def, Real.volume_Ico]
  congr 1; field_simp; ring

/-- Real volume of `dyadicBlock m x` is `((2 : ℝ) ^ m)⁻¹`. -/
theorem volume_real_dyadicBlock (m : ℕ) (x : ℝ) :
    volume.real (dyadicBlock m x) = ((2 : ℝ) ^ m)⁻¹ := by
  rw [measureReal_def, volume_dyadicBlock, ENNReal.toReal_ofReal (by positivity)]

private lemma natFloor_two_pow_succ_div_two (m : ℕ) (x : ℝ) :
    ⌊(2 : ℝ) ^ (m + 1) * x⌋₊ / 2 = ⌊(2 : ℝ) ^ m * x⌋₊ := by
  have hmul : (2 : ℝ) ^ (m + 1) * x = ((2 : ℝ) ^ m * x) * (2 : ℕ) := by
    rw [pow_succ', Nat.cast_ofNat]; ring
  rw [hmul, Nat.mul_cast_floor_div_cancel (by norm_num)]

private lemma rademacherFun_eq_iff_floor_mod_two {r : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rademacherFun (r + 1) x = rademacherFun (r + 1) y ↔
      ⌊(2 : ℝ) ^ (r + 1) * x⌋₊ % 2 = ⌊(2 : ℝ) ^ (r + 1) * y⌋₊ % 2 := by
  have hx' : 0 ≤ (2 : ℝ) ^ (r + 1) * x := mul_nonneg (by positivity) hx
  have hy' : 0 ≤ (2 : ℝ) ^ (r + 1) * y := mul_nonneg (by positivity) hy
  rw [rademacherFun_def, rademacherFun_def,
    ← Int.natCast_floor_eq_floor hx', ← Int.natCast_floor_eq_floor hy', zpow_natCast, zpow_natCast]
  have hpow : ∀ a : ℕ, (-1 : ℝ) ^ a = if a % 2 = 0 then 1 else -1 := fun a ↦ by
    rw [← Nat.div_add_mod a 2, pow_add, pow_mul]; norm_num
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
  rw [hpow, hpow]
  rcases Nat.mod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (r + 1) * x⌋₊ with hx0 | hx0 <;>
    rcases Nat.mod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (r + 1) * y⌋₊ with hy0 | hy0 <;>
    simp [hx0, hy0] <;> norm_num

/-- Characterization of `y ∈ dyadicBlock m x` via agreement of the first `m` Rademacher
functions `r_{r + 1}` for `x, y ∈ [0, 1)`. -/
theorem mem_dyadicBlock_iff_rademacherFun {m : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    y ∈ dyadicBlock m x ↔ ∀ r < m, rademacherFun (r + 1) x = rademacherFun (r + 1) y := by
  rw [mem_dyadicBlock_iff hx, and_iff_right hy, eq_comm]
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.floor_eq_zero.2 hx.2, Nat.floor_eq_zero.2 hy.2,
      true_iff]
    intro r hr; omega
  | succ m ih =>
    constructor
    · intro h r hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
      · refine ih.1 ?_ r hlt
        have hd := congrArg (· / 2) h
        rwa [natFloor_two_pow_succ_div_two m x, natFloor_two_pow_succ_div_two m y] at hd
      · exact (rademacherFun_eq_iff_floor_mod_two hx.1 hy.1).2 (congrArg (· % 2) h)
    · intro h
      have hdiv : ⌊(2 : ℝ) ^ (m + 1) * x⌋₊ / 2 = ⌊(2 : ℝ) ^ (m + 1) * y⌋₊ / 2 := by
        rw [natFloor_two_pow_succ_div_two m x, natFloor_two_pow_succ_div_two m y]
        exact ih.2 fun r hr ↦ h r (Nat.lt_succ_of_lt hr)
      have hmod : ⌊(2 : ℝ) ^ (m + 1) * x⌋₊ % 2 = ⌊(2 : ℝ) ^ (m + 1) * y⌋₊ % 2 :=
        (rademacherFun_eq_iff_floor_mod_two hx.1 hy.1).1 (h m (Nat.lt_succ_self m))
      omega

end UnitIntervalAndBlocks

section CoefficientsAndPartialSums

/-- The `n`-th Walsh–Fourier coefficient `∫ x in [0, 1), f x * w_n x`. -/
def walshCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, f x * walshFun n x

theorem walshCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    walshCoeff f n = ∫ x in Set.Ico (0 : ℝ) 1, f x * walshFun n x := (rfl)

@[simp, grind =] theorem walshCoeff_zero_fun (n : ℕ) : walshCoeff (fun _ ↦ 0) n = 0 := by
  simp [walshCoeff_def]

theorem walshCoeff_neg (f : ℝ → ℝ) (n : ℕ) :
    walshCoeff (fun x ↦ -f x) n = -walshCoeff f n := by
  simp only [walshCoeff_def, neg_mul, integral_neg]

theorem walshCoeff_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    walshCoeff (fun x ↦ c * f x) n = c * walshCoeff f n := by
  simp only [walshCoeff_def, mul_assoc, integral_const_mul]

private lemma integrableOn_mul_walshFun {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) :
    IntegrableOn (fun x ↦ f x * walshFun n x) (Set.Ico (0 : ℝ) 1) volume :=
  hf.norm.mono' (hf.1.mul (measurable_walshFun n).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one, Real.norm_eq_abs])

theorem walshCoeff_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) :
    walshCoeff (fun x ↦ f x + g x) n = walshCoeff f n + walshCoeff g n := by
  simp only [walshCoeff_def, add_mul]
  exact integral_add (integrableOn_mul_walshFun hf n) (integrableOn_mul_walshFun hg n)

theorem walshCoeff_sub {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) :
    walshCoeff (fun x ↦ f x - g x) n = walshCoeff f n - walshCoeff g n := by
  simp only [walshCoeff_def, sub_mul]
  exact integral_sub (integrableOn_mul_walshFun hf n) (integrableOn_mul_walshFun hg n)

theorem walshCoeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) :
    walshCoeff (fun x ↦ ∑ i ∈ s, g i x) n = ∑ i ∈ s, walshCoeff (g i) n := by
  simp only [walshCoeff_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ integrableOn_mul_walshFun (hg i hi) n

theorem walshCoeff_congr_ae {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g) (n : ℕ) :
    walshCoeff f n = walshCoeff g n := by
  refine integral_congr_ae (hfg.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]

theorem abs_walshCoeff_le (f : ℝ → ℝ) (n : ℕ) :
    |walshCoeff f n| ≤ ∫ x in Set.Ico (0 : ℝ) 1, |f x| := by
  rw [walshCoeff_def, ← Real.norm_eq_abs]
  calc ‖∫ x in Set.Ico (0 : ℝ) 1, f x * walshFun n x‖
      ≤ ∫ x in Set.Ico (0 : ℝ) 1, ‖f x * walshFun n x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ico (0 : ℝ) 1, |f x| :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one])

@[simp, grind =] theorem walshCoeff_walshFun (m n : ℕ) :
    walshCoeff (walshFun m) n = if m = n then 1 else 0 :=
  integral_walshFun_mul_walshFun m n

/-- For `f ∈ L²(unitIntervalVolume)`, `walshCoeff f n = ⟪walshL2 n, hf.toLp f⟫_ℝ`. -/
theorem walshCoeff_eq_inner_walshL2 {f : ℝ → ℝ} (hf : MemLp f 2 unitIntervalVolume) (n : ℕ) :
    walshCoeff f n = ⟪walshL2 n, hf.toLp f⟫_ℝ := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪walshL2 n x, hf.toLp f x⟫_ℝ) =ᵐ[unitIntervalVolume]
      fun x ↦ f x * walshFun n x := by
    filter_upwards [coeFn_walshL2 n, hf.coeFn_toLp] with x h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr, integral_unitIntervalVolume_eq, walshCoeff_def]

/-- The `n`-th Walsh–Fourier partial sum `S_n(f; x) = ∑_{k=0}^{n-1} walshCoeff f k * w_k(x)`. -/
def walshFunPartialSum (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, walshCoeff f k * walshFun k x

theorem walshFunPartialSum_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshFunPartialSum f n x = ∑ k ∈ Finset.range n, walshCoeff f k * walshFun k x := (rfl)

@[simp, grind =] theorem walshFunPartialSum_zero_index (f : ℝ → ℝ) (x : ℝ) :
    walshFunPartialSum f 0 x = 0 := by
  simp [walshFunPartialSum_def]

@[simp, grind =] theorem walshFunPartialSum_zero_fun (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun _ ↦ 0) n x = 0 := by
  simp [walshFunPartialSum_def]

theorem walshFunPartialSum_succ (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshFunPartialSum f (n + 1) x = walshFunPartialSum f n x + walshCoeff f n * walshFun n x := by
  simp [walshFunPartialSum_def, Finset.sum_range_succ]

theorem walshFunPartialSum_neg (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ -f y) n x = -walshFunPartialSum f n x := by
  simp only [walshFunPartialSum_def, walshCoeff_neg, neg_mul, Finset.sum_neg_distrib]

theorem walshFunPartialSum_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ c * f y) n x = c * walshFunPartialSum f n x := by
  simp only [walshFunPartialSum_def, walshCoeff_const_mul, mul_assoc, Finset.mul_sum]

theorem walshFunPartialSum_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ f y + g y) n x =
      walshFunPartialSum f n x + walshFunPartialSum g n x := by
  simp only [walshFunPartialSum_def, walshCoeff_add hf hg, add_mul, Finset.sum_add_distrib]

theorem walshFunPartialSum_sub {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ f y - g y) n x =
      walshFunPartialSum f n x - walshFunPartialSum g n x := by
  simp only [walshFunPartialSum_def, walshCoeff_sub hf hg, sub_mul, Finset.sum_sub_distrib]

theorem walshFunPartialSum_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ ∑ i ∈ s, g i y) n x = ∑ i ∈ s, walshFunPartialSum (g i) n x := by
  simp only [walshFunPartialSum_def, walshCoeff_finset_sum s g hg, Finset.sum_mul]
  exact Finset.sum_comm

theorem walshFunPartialSum_congr_ae {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g) (n : ℕ) (x : ℝ) :
    walshFunPartialSum f n x = walshFunPartialSum g n x := by
  simp only [walshFunPartialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [walshCoeff_congr_ae hfg k]

@[fun_prop] theorem measurable_walshFunPartialSum (f : ℝ → ℝ) (n : ℕ) :
    Measurable (walshFunPartialSum f n) := by
  rw [show walshFunPartialSum f n = fun x ↦ ∑ k ∈ Finset.range n, walshCoeff f k * walshFun k x from
    rfl]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_walshFun k)

theorem integrableOn_walshFunPartialSum (f : ℝ → ℝ) (n : ℕ) :
    IntegrableOn (walshFunPartialSum f n) (Set.Ico (0 : ℝ) 1) volume := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const (C := ∑ k ∈ Finset.range n, |walshCoeff f k|)
    (hs := hfin)).mono' (measurable_walshFunPartialSum f n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, walshFunPartialSum_def]
  calc |∑ k ∈ Finset.range n, walshCoeff f k * walshFun k x|
      ≤ ∑ k ∈ Finset.range n, |walshCoeff f k * walshFun k x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, |walshCoeff f k| := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_walshFun, mul_one]

@[simp, grind =] theorem walshCoeff_walshFunPartialSum (f : ℝ → ℝ) (n k : ℕ) :
    walshCoeff (walshFunPartialSum f n) k = if k < n then walshCoeff f k else 0 := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hint_j : ∀ j, IntegrableOn (fun x ↦ walshCoeff f j * walshFun j x * walshFun k x)
      (Set.Ico (0 : ℝ) 1) volume := fun j ↦
    (integrableOn_const (C := |walshCoeff f j|) (hs := hfin)).mono'
      (((measurable_const.mul (measurable_walshFun j)).mul
        (measurable_walshFun k)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one, le_refl])
  have heq : (fun x ↦ walshFunPartialSum f n x * walshFun k x) =
      fun x ↦ ∑ j ∈ Finset.range n, walshCoeff f j * walshFun j x * walshFun k x := by
    ext x; simp [walshFunPartialSum_def, Finset.sum_mul]
  rw [walshCoeff_def, heq, integral_finsetSum _ fun j _ ↦ hint_j j]
  have hterm : ∀ j ∈ Finset.range n,
      (∫ x in Set.Ico (0 : ℝ) 1, walshCoeff f j * walshFun j x * walshFun k x) =
        if j = k then walshCoeff f j else 0 := fun j _ ↦ by
    simp only [mul_assoc, integral_const_mul, integral_walshFun_mul_walshFun j k]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_range.2 hk) h)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ k from fun hjk ↦ hk (hjk ▸ Finset.mem_range.1 hj)]]
    simp [hk]

theorem abs_walshFunPartialSum_le (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |walshFunPartialSum f n x| ≤ (n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y| := by
  rw [walshFunPartialSum_def]
  calc |∑ k ∈ Finset.range n, walshCoeff f k * walshFun k x|
      ≤ ∑ k ∈ Finset.range n, |walshCoeff f k * walshFun k x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, |walshCoeff f k| := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_walshFun, mul_one]
    _ ≤ ∑ _ ∈ Finset.range n, ∫ y in Set.Ico (0 : ℝ) 1, |f y| :=
        Finset.sum_le_sum fun k _ ↦ abs_walshCoeff_le f k
    _ = (n : ℝ) * ∫ y in Set.Ico (0 : ℝ) 1, |f y| := by simp

/-- The Walsh spectrum `{k : ℕ | walshCoeff f k ≠ 0}`. -/
def walshSpec (f : ℝ → ℝ) : Set ℕ := {k : ℕ | walshCoeff f k ≠ 0}

theorem walshSpec_def (f : ℝ → ℝ) : walshSpec f = {k : ℕ | walshCoeff f k ≠ 0} := (rfl)

@[simp, grind =] theorem mem_walshSpec {f : ℝ → ℝ} {k : ℕ} :
    k ∈ walshSpec f ↔ walshCoeff f k ≠ 0 := Iff.rfl

/-- If `walshSpec f` is disjoint from `[a, b)`, then `S_b(f; x) = S_a(f; x)` everywhere. -/
theorem walshFunPartialSum_eq_of_walshSpec_disjoint_Ico {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hdisj : ∀ k, a ≤ k → k < b → k ∉ walshSpec f) (x : ℝ) :
    walshFunPartialSum f b x = walshFunPartialSum f a x := by
  rw [walshFunPartialSum_def, walshFunPartialSum_def,
    ← Finset.sum_subset (Finset.range_mono hab) fun k hkb hka ↦ ?_]
  rw [Finset.mem_range] at hkb hka
  have hk : k ∉ walshSpec f := hdisj k (not_lt.1 hka) hkb
  rw [mem_walshSpec, not_not] at hk
  rw [hk, zero_mul]

/-- If `n ≤ k` for every `k ∈ walshSpec f`, then `S_n(f; x) = 0`. -/
theorem walshFunPartialSum_eq_zero_of_forall_mem_walshSpec {f : ℝ → ℝ} {n : ℕ}
    (hspec : ∀ k ∈ walshSpec f, n ≤ k) (x : ℝ) :
    walshFunPartialSum f n x = 0 := by
  rw [← walshFunPartialSum_zero_index f x]
  exact walshFunPartialSum_eq_of_walshSpec_disjoint_Ico (Nat.zero_le n)
    (fun k _ hkn hk ↦ (Nat.not_lt_of_ge (hspec k hk)) hkn) x

/-- Walsh polynomial `∑ k < N, c k * w_k(x)`. -/
def walshPoly (c : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, c k * walshFun k x

theorem walshPoly_def (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    walshPoly c N x = ∑ k ∈ Finset.range N, c k * walshFun k x := (rfl)

@[fun_prop] theorem measurable_walshPoly (c : ℕ → ℝ) (N : ℕ) :
    Measurable (walshPoly c N) := by
  rw [show walshPoly c N = fun x ↦ ∑ k ∈ Finset.range N, c k * walshFun k x from rfl]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_walshFun k)

theorem integrableOn_walshPoly (c : ℕ → ℝ) (N : ℕ) :
    IntegrableOn (walshPoly c N) (Set.Ico (0 : ℝ) 1) volume := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const (C := ∑ k ∈ Finset.range N, |c k|)
    (hs := hfin)).mono' (measurable_walshPoly c N).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, walshPoly_def]
  calc |∑ k ∈ Finset.range N, c k * walshFun k x|
      ≤ ∑ k ∈ Finset.range N, |c k * walshFun k x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range N, |c k| := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_walshFun, mul_one]

@[simp, grind =] theorem walshCoeff_walshPoly (c : ℕ → ℝ) (N k : ℕ) :
    walshCoeff (walshPoly c N) k = if k < N then c k else 0 := by
  have heq : walshPoly c N = fun x ↦ ∑ j ∈ Finset.range N, c j * walshFun j x := rfl
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [heq, walshCoeff_finset_sum (Finset.range N) (fun j x ↦ c j * walshFun j x)
    (fun j _ ↦ (integrableOn_const (C := |c j|) (hs := hfin)).mono'
      (measurable_const.mul (measurable_walshFun j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one, le_refl]))]
  have hterm : ∀ j ∈ Finset.range N, walshCoeff (fun x ↦ c j * walshFun j x) k =
      if j = k then c j else 0 := fun j _ ↦ by
    rw [walshCoeff_const_mul, walshCoeff_walshFun]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_range.2 hk) h)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ k from fun hjk ↦ hk (hjk ▸ Finset.mem_range.1 hj)]]
    simp [hk]

theorem walshFunPartialSum_walshPoly_of_le (c : ℕ → ℝ) {N n : ℕ} (hNn : N ≤ n) (x : ℝ) :
    walshFunPartialSum (walshPoly c N) n x = walshPoly c N x := by
  rw [walshFunPartialSum_def]
  simp only [walshCoeff_walshPoly]
  rw [← Finset.sum_subset (Finset.range_mono hNn) fun k _ hkn ↦ by
    rw [Finset.mem_range] at hkn; simp [hkn]]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]

/-- Coefficients of a general finite Walsh sum over `Finset ι`. -/
theorem walshCoeff_finset_sum_walshFun {ι : Type*} (s : Finset ι) (c : ι → ℝ) (ν : ι → ℕ)
    (k : ℕ) :
    walshCoeff (fun x ↦ ∑ i ∈ s, c i * walshFun (ν i) x) k =
      ∑ i ∈ s, if ν i = k then c i else 0 := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [walshCoeff_finset_sum s (fun i x ↦ c i * walshFun (ν i) x) fun i _ ↦
    (integrableOn_const (C := |c i|) (hs := hfin)).mono'
      (measurable_const.mul (measurable_walshFun (ν i))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one, le_refl])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [walshCoeff_const_mul, walshCoeff_walshFun]
  split_ifs <;> ring

/-- Partial sums of a general finite Walsh sum over `Finset ι`. -/
theorem walshFunPartialSum_finset_sum_walshFun {ι : Type*} (s : Finset ι) (c : ι → ℝ) (ν : ι → ℕ)
    (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ ∑ i ∈ s, c i * walshFun (ν i) y) n x =
      ∑ i ∈ s, if ν i < n then c i * walshFun (ν i) x else 0 := by
  rw [walshFunPartialSum_def]
  simp_rw [walshCoeff_finset_sum_walshFun s c ν, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ν i < n
  · rw [Finset.sum_eq_single (ν i) (fun k _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_range.2 hi) h)]
    simp [hi]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      simp [show ν i ≠ k from fun heq ↦ hi (heq ▸ Finset.mem_range.1 hk)]]
    simp [hi]

/-- Recovery of a finite Walsh sum `P = ∑ i ∈ s, c i * w_{ν i}` when `S_n` includes all
frequencies `ν i < n`. -/
theorem walshFunPartialSum_eq_self_of_finset_sum_lt {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ν : ι → ℕ) {n : ℕ} (hν : ∀ i ∈ s, ν i < n) (x : ℝ) :
    walshFunPartialSum (fun y ↦ ∑ i ∈ s, c i * walshFun (ν i) y) n x =
      ∑ i ∈ s, c i * walshFun (ν i) x := by
  rw [walshFunPartialSum_finset_sum_walshFun]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hν i hi]

end CoefficientsAndPartialSums

section DirichletKernelAndL2Density

/-- The `n`-th Walsh–Dirichlet kernel `D_n(x, y) = ∑ k < n, w_k(x) * w_k(y)`. -/
def walshFunDirichletKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, walshFun k x * walshFun k y

theorem walshFunDirichletKernel_def (n : ℕ) (x y : ℝ) :
    walshFunDirichletKernel n x y = ∑ k ∈ Finset.range n, walshFun k x * walshFun k y := (rfl)

@[simp, grind =] theorem walshFunDirichletKernel_zero (x y : ℝ) :
    walshFunDirichletKernel 0 x y = 0 := by
  simp [walshFunDirichletKernel_def]

theorem walshFunDirichletKernel_comm (n : ℕ) (x y : ℝ) :
    walshFunDirichletKernel n x y = walshFunDirichletKernel n y x := by
  simp only [walshFunDirichletKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem abs_walshFunDirichletKernel_le (n : ℕ) (x y : ℝ) :
    |walshFunDirichletKernel n x y| ≤ n := by
  rw [walshFunDirichletKernel_def]
  calc |∑ k ∈ Finset.range n, walshFun k x * walshFun k y|
      ≤ ∑ k ∈ Finset.range n, |walshFun k x * walshFun k y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _ ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_walshFun, abs_walshFun, mul_one]
    _ = n := by simp

@[fun_prop] theorem measurable_walshFunDirichletKernel_right (n : ℕ) (x : ℝ) :
    Measurable (walshFunDirichletKernel n x) := by
  rw [show walshFunDirichletKernel n x =
      fun y ↦ ∑ k ∈ Finset.range n, walshFun k x * walshFun k y from rfl]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_walshFun k)

/-- Integral representation `S_n(f; x) = ∫ y in [0, 1), f y * D_n(x, y)`. -/
theorem walshFunPartialSum_eq_integral_dirichletKernel {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshFunPartialSum f n x = ∫ y in Set.Ico (0 : ℝ) 1, f y * walshFunDirichletKernel n x y := by
  rw [walshFunPartialSum_def]
  simp only [walshCoeff_def, walshFunDirichletKernel_def, Finset.mul_sum]
  have hint : ∀ k ∈ Finset.range n,
      IntegrableOn (fun y ↦ f y * (walshFun k x * walshFun k y)) (Set.Ico (0 : ℝ) 1) volume :=
    fun k _ ↦ by
      have heq : (fun y ↦ f y * (walshFun k x * walshFun k y)) =
          fun y ↦ walshFun k x * (f y * walshFun k y) := funext fun y ↦ by ring
      rw [heq]; exact (integrableOn_mul_walshFun hf k).const_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (fun y ↦ f y * (walshFun k x * walshFun k y)) =
      fun y ↦ walshFun k x * (f y * walshFun k y) := funext fun y ↦ by ring
  rw [heq, integral_const_mul, mul_comm (walshFun k x)]

/-- Exact dyadic-block evaluation of `walshFunDirichletKernel (2 ^ m)` for `x, y ∈ [0, 1)`. -/
theorem walshFunDirichletKernel_two_pow (m : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    walshFunDirichletKernel (2 ^ m) x y = (dyadicBlock m x).indicator (fun _ ↦ (2 : ℝ) ^ m) y := by
  let k : ℕ := ⌊(2 : ℝ) ^ m * x⌋₊
  have hk : k < 2 ^ m := natFloor_two_pow_mul_lt hx
  have h2x : 0 ≤ (2 : ℝ) ^ m * x := mul_nonneg (by positivity) hx.1
  have hxk : x ∈ dyadicIco m k := (mem_dyadicIco_iff m k x).mpr (by
    dsimp [k]; rw [← Int.natCast_floor_eq_floor h2x])
  rw [walshFunDirichletKernel_def, dyadicBlock_def]
  have hsum : ∑ n ∈ Finset.range (2 ^ m), walshFun n x * walshFun n y =
      ∑ n ∈ Finset.range (2 ^ m), walshSign m k n * walshFun n y :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [walshFun_on_dyadicIco hxk (Finset.mem_range.1 hn)]
  rw [hsum, sum_walshSign_mul_walshFun hk hy]

/-- Exact `2 ^ m`-th partial sum formula `S_{2^m}(f; x) = 2^m * ∫ y in dyadicBlock m x, f y` for
`x ∈ [0, 1)`. -/
theorem walshFunPartialSum_two_pow_eq_setAverage {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    walshFunPartialSum f (2 ^ m) x = (2 : ℝ) ^ m * ∫ y in dyadicBlock m x, f y := by
  rw [walshFunPartialSum_eq_integral_dirichletKernel hf]
  have hcongr : Set.EqOn (fun y ↦ f y * walshFunDirichletKernel (2 ^ m) x y)
      ((dyadicBlock m x).indicator (fun y ↦ (2 : ℝ) ^ m * f y)) (Set.Ico (0 : ℝ) 1) := by
    intro y hy
    dsimp only
    rw [walshFunDirichletKernel_two_pow m hx hy]
    by_cases hyb : y ∈ dyadicBlock m x
    · simp [Set.indicator_of_mem hyb, mul_comm]
    · simp [Set.indicator_of_notMem hyb]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr,
    setIntegral_indicator (measurableSet_dyadicBlock m x),
    Set.inter_eq_self_of_subset_right (dyadicBlock_subset_Ico hx),
    integral_const_mul]

/-- Exact `L²` norm squared of `walshFunPartialSum f n` on `[0, 1)` for any integrable `f`. -/
theorem integral_sq_walshFunPartialSum (f : ℝ → ℝ) (n : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, walshFunPartialSum f n x ^ 2 =
      ∑ k ∈ Finset.range n, walshCoeff f k ^ 2 := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hint_term : ∀ j k, IntegrableOn
      (fun x ↦ (walshCoeff f j * walshCoeff f k) * (walshFun j x * walshFun k x))
      (Set.Ico (0 : ℝ) 1) volume := fun j k ↦
    (integrableOn_const (C := |walshCoeff f j * walshCoeff f k|)
      (hs := hfin)).mono' (measurable_const.mul ((measurable_walshFun j).mul
        (measurable_walshFun k))).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one, le_refl])
  have heq : (fun x ↦ walshFunPartialSum f n x ^ 2) =
      fun x ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (walshCoeff f j * walshCoeff f k) * (walshFun j x * walshFun k x) := by
    ext x
    rw [walshFunPartialSum_def, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_term j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_term j k]
  have hinner : ∀ k ∈ Finset.range n,
      (∫ x in Set.Ico (0 : ℝ) 1, (walshCoeff f j * walshCoeff f k) *
        (walshFun j x * walshFun k x)) =
      if j = k then walshCoeff f j ^ 2 else 0 := fun k _ ↦ by
    rw [integral_const_mul, integral_walshFun_mul_walshFun j k]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single j
    (fun k _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hj h)]
  simp

/-- **Parseval's identity** for Walsh–Fourier coefficients of `f ∈ L²(unitIntervalVolume)`. -/
theorem hasSum_sq_walshCoeff {f : ℝ → ℝ} (hf : MemLp f 2 unitIntervalVolume) :
    HasSum (fun k : ℕ ↦ walshCoeff f k ^ 2) (∫ x in Set.Ico (0 : ℝ) 1, f x ^ 2) := by
  let fL2 := hf.toLp f
  have hinner := walshHilbertBasis.hasSum_inner_mul_inner fL2 fL2
  have hnorm_sq : ⟪fL2, fL2⟫_ℝ = ∫ x in Set.Ico (0 : ℝ) 1, f x ^ 2 := by
    rw [L2.inner_def]
    have hcongr : (fun x ↦ ⟪fL2 x, fL2 x⟫_ℝ) =ᵐ[unitIntervalVolume] fun x ↦ f x ^ 2 := by
      filter_upwards [hf.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx, sq]
    rw [integral_congr_ae hcongr, integral_unitIntervalVolume_eq]
  rw [hnorm_sq] at hinner
  refine hinner.congr_fun fun k ↦ ?_
  dsimp only [fL2]
  rw [coe_walshHilbertBasis, walshCoeff_eq_inner_walshL2 hf k, sq]
  congr 1; exact real_inner_comm _ _

/-- **Bessel's inequality** for Walsh–Fourier coefficients of `f ∈ L²(unitIntervalVolume)`. -/
theorem bessel_walshCoeff_le {f : ℝ → ℝ} (hf : MemLp f 2 unitIntervalVolume) (n : ℕ) :
    ∑ k ∈ Finset.range n, walshCoeff f k ^ 2 ≤ ∫ x in Set.Ico (0 : ℝ) 1, f x ^ 2 := by
  have h := hasSum_sq_walshCoeff hf
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _

/-- `L²([0, 1))` convergence of `walshFunPartialSum f n` to `f` for `f ∈ L²(unitIntervalVolume)`. -/
theorem tendsto_eLpNorm_walshFunPartialSum_sub {f : ℝ → ℝ} (hf : MemLp f 2 unitIntervalVolume) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ f x - walshFunPartialSum f n x) 2 unitIntervalVolume)
      Filter.atTop (𝓝 0) := by
  let fL2 := hf.toLp f
  have hlim := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm
    (fun n ↦ ∑ k ∈ Finset.range n, (walshHilbertBasis.repr fL2 k) • walshHilbertBasis k)
    f hf).1 (walshHilbertBasis.hasSum_repr fL2).tendsto_sum_nat)
  refine hlim.congr fun n ↦ ?_
  rw [← eLpNorm_neg (fun x ↦ f x - walshFunPartialSum f n x)]
  refine eLpNorm_congr_ae ?_
  have hae : (⇑(∑ k ∈ Finset.range n,
      (walshHilbertBasis.repr fL2 k) • walshHilbertBasis k) : ℝ → ℝ) =ᵐ[unitIntervalVolume]
      walshFunPartialSum f n := by
    have hsum := Lp.coeFn_finsetSum (Finset.range n)
      (fun k ↦ (walshHilbertBasis.repr fL2 k) • walshHilbertBasis k)
    have hsmul : ∀ k, (⇑((walshHilbertBasis.repr fL2 k) • walshHilbertBasis k) : ℝ → ℝ)
        =ᵐ[unitIntervalVolume] fun x ↦ walshCoeff f k * walshFun k x := fun k ↦ by
      have hk := Lp.coeFn_smul (walshHilbertBasis.repr fL2 k) (walshHilbertBasis k)
      filter_upwards [hk, coeFn_walshL2 k] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, coe_walshHilbertBasis, hx2,
        walshHilbertBasis.repr_apply_apply fL2 k, coe_walshHilbertBasis,
        walshCoeff_eq_inner_walshL2 hf k]
    filter_upwards [hsum, ae_all_iff.2 hsmul] with x hxs hxk
    rw [hxs, Finset.sum_apply, walshFunPartialSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ hxk k
  filter_upwards [hae] with x hx
  simp only [Pi.sub_apply, Pi.neg_apply, neg_sub, hx]

/-- **$L^1([0, 1))$ density of Walsh polynomials**: every integrable function on `[0, 1)` can be
approximated arbitrarily closely in `L¹([0, 1))` by a Walsh polynomial. -/
theorem exists_walshPoly_integral_abs_sub_lt {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ),
      ∫ x in Set.Ico (0 : ℝ) 1, |f x - walshPoly c N x| < ε := by
  let trunc : ℕ → ℝ → ℝ := fun M x ↦ max (-(M : ℝ)) (min (M : ℝ) (f x))
  have htrunc_meas : ∀ M, AEStronglyMeasurable (trunc M) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    fun M ↦ (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hf.1
  have hdiff_tendsto : ∀ x, Tendsto (fun M : ℕ ↦ |f x - trunc M x|) Filter.atTop (𝓝 0) := by
    intro x
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge |f x|
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M₀, fun M hM ↦ ?_⟩)
    have hle : |f x| ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
    have hbounds := abs_le.1 hle
    simp only [trunc, min_eq_right hbounds.2, max_eq_right hbounds.1, sub_self, abs_zero]
  have hbound : ∀ M : ℕ, ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      ‖|f x - trunc M x|‖ ≤ 2 * |f x| := fun M ↦ Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hle_abs : |trunc M x| ≤ |f x| := by
      dsimp [trunc]
      rcases le_total |f x| (M : ℝ) with hMle | hMle
      · have hb := abs_le.1 hMle
        rw [min_eq_right hb.2, max_eq_right hb.1]
      · exact (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans hMle
    exact (abs_sub (f x) (trunc M x)).trans (by linarith)
  have hlim_trunc : Tendsto (fun M : ℕ ↦ ∫ x in Set.Ico (0 : ℝ) 1, |f x - trunc M x|)
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |f x|)
      (fun M ↦ (hf.1.sub (htrunc_meas M)).norm) (hf.norm.const_mul 2) hbound
      (Eventually.of_forall hdiff_tendsto)
  obtain ⟨M, hM₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim_trunc).2 (ε / 2) (half_pos hε))
  have hM := hM₀ M le_rfl
  let g : ℝ → ℝ := trunc M
  have hg_memLp : MemLp g 2 unitIntervalVolume := by
    have hg_meas : AEStronglyMeasurable g unitIntervalVolume := by
      rw [unitIntervalVolume_eq_restrict_Ico]; exact htrunc_meas M
    refine MemLp.of_bound hg_meas (M : ℝ) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [g, trunc]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hlim_L2 := tendsto_eLpNorm_walshFunPartialSum_sub hg_memLp
  have hlim_real : Tendsto (fun n ↦ (eLpNorm (fun x ↦ g x - walshFunPartialSum g n x)
      2 unitIntervalVolume).toReal) Filter.atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_L2
    dsimp only [Function.comp_def] at hcomp
    rwa [ENNReal.toReal_zero] at hcomp
  obtain ⟨N, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim_real).2 (ε / 2) (half_pos hε))
  have hN := hN₀ N le_rfl
  refine ⟨N, walshCoeff g, ?_⟩
  have hpoly_eq : walshPoly (walshCoeff g) N = walshFunPartialSum g N := by
    ext x; rw [walshPoly_def, walshFunPartialSum_def]
  rw [hpoly_eq]
  have hint_g : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume :=
    integrable_unitIntervalVolume_iff.1 (hg_memLp.integrable one_le_two)
  have hint_1 : IntegrableOn (fun x ↦ |f x - g x|) (Set.Ico (0 : ℝ) 1) volume :=
    (hf.sub hint_g).norm
  have hint_2 : IntegrableOn (fun x ↦ |g x - walshFunPartialSum g N x|)
      (Set.Ico (0 : ℝ) 1) volume :=
    (hint_g.sub (integrableOn_walshFunPartialSum g N)).norm
  have hL1_le_L2 : ∫ x in Set.Ico (0 : ℝ) 1, |g x - walshFunPartialSum g N x| ≤
      (eLpNorm (fun x ↦ g x - walshFunPartialSum g N x) 2 unitIntervalVolume).toReal := by
    have he1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := unitIntervalVolume)
      (f := fun x ↦ g x - walshFunPartialSum g N x) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hsub_meas : AEStronglyMeasurable (fun x ↦ g x - walshFunPartialSum g N x)
        unitIntervalVolume :=
      hg_memLp.aestronglyMeasurable.sub (measurable_walshFunPartialSum g N).aestronglyMeasurable
    have he_eq : eLpNorm (fun x ↦ g x - walshFunPartialSum g N x) 1 unitIntervalVolume =
        ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |g x - walshFunPartialSum g N x|) := by
      rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_unitIntervalVolume_eq,
        lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_eq_abs],
        ← ofReal_integral_eq_lintegral_ofReal (integrable_unitIntervalVolume_iff.2 hint_2)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact hsub_meas
    rw [he_eq] at he1
    have hps_memLp : MemLp (walshFunPartialSum g N) 2 unitIntervalVolume :=
      MemLp.of_bound (measurable_walshFunPartialSum g N).aestronglyMeasurable
        (∑ k ∈ Finset.range N, |walshCoeff g k|) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, walshFunPartialSum_def]
          calc |∑ k ∈ Finset.range N, walshCoeff g k * walshFun k x|
              ≤ ∑ k ∈ Finset.range N, |walshCoeff g k * walshFun k x| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ Finset.range N, |walshCoeff g k| :=
                Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_walshFun, mul_one])
    have hfin : eLpNorm (fun x ↦ g x - walshFunPartialSum g N x) 2 unitIntervalVolume ≠ ∞ :=
      (hg_memLp.sub hps_memLp).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin he1
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _)] at hto
  calc ∫ x in Set.Ico (0 : ℝ) 1, |f x - walshFunPartialSum g N x|
      ≤ ∫ x in Set.Ico (0 : ℝ) 1, (|f x - g x| + |g x - walshFunPartialSum g N x|) := by
        refine integral_mono (hf.sub (integrableOn_walshFunPartialSum g N)).norm
          (hint_1.add hint_2) fun x ↦ ?_
        simpa only [sub_add_sub_cancel] using abs_sub_le (f x) (g x) (walshFunPartialSum g N x)
    _ = (∫ x in Set.Ico (0 : ℝ) 1, |f x - g x|) +
          ∫ x in Set.Ico (0 : ℝ) 1, |g x - walshFunPartialSum g N x| :=
        integral_add hint_1 hint_2
    _ < ε / 2 + ε / 2 := add_lt_add hM (hL1_le_L2.trans_lt hN)
    _ = ε := add_halves ε

end DirichletKernelAndL2Density

section Witnesses

/-- Positive witness: `walshFunPartialSum (walshFun 0) n x = 1` for all `n ≥ 1`. -/
theorem walshFunPartialSum_walshFun_zero_of_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    walshFunPartialSum (walshFun 0) n x = 1 := by
  rw [walshFunPartialSum_def]
  have hterm : ∀ k ∈ Finset.range n, walshCoeff (walshFun 0) k * walshFun k x =
      if k = 0 then 1 else 0 := fun k _ ↦ by
    rw [walshCoeff_walshFun]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single 0
    (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_range.2 hn) h)]
  simp

/-- Positive witness: `walshCoeff (rademacherFun (k + 1)) (2 ^ k) = 1`. -/
theorem walshCoeff_rademacherFun_two_pow (k : ℕ) :
    walshCoeff (rademacherFun (k + 1)) (2 ^ k) = 1 := by
  have heq : rademacherFun (k + 1) = walshFun (2 ^ k) := by
    ext x; exact (walshFun_two_pow k x).symm
  rw [heq, walshCoeff_walshFun]
  simp

/-- Negative witness: `0 ∉ walshSpec (walshFun 1)` (`w_1` has zero mean on `[0, 1)`). -/
theorem zero_notMem_walshSpec_walshFun_one : 0 ∉ walshSpec (walshFun 1) := by
  rw [mem_walshSpec, walshCoeff_walshFun]; norm_num

end Witnesses

end MeasureTheory
