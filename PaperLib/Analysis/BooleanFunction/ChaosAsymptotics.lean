module

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral
public import PaperLib.Probability.Distributions.HermiteLpNorm
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Asymptotics of Elementary Symmetric Walsh Chaos and Optimal Hypercontractive Constants

Elementary symmetric Rademacher chaos on $\{0, 1\}^n$, its exact three-term recurrence matching
probabilists' Hermite polynomials, the central limit theorem for normalized Rademacher sums via
Lévy's continuity theorem, exact $L^p$ convergence to $\|h_d\|_{L^p(\gamma)}$ for all $p > 0$,
Gaussian Hermite hypercontractivity and Larsson-Cohn's limit for $q \ge 2$, and the optimal
dimension-free homogeneous Walsh chaos constant $C_{p, q}(d)$.

## Main declarations
- Chaos & recurrence: `rademacherSum`, `elemSymmRaw`, `elemSymmWalshChaosReal`,
  `elemSymmWalshChaos`, `mul_elemSymmRaw_add_two`, `cubeLpNorm_two_elemSymmWalshChaosReal`,
  `cubeLpNormC_two_elemSymmWalshChaos`, `isWalshHomogeneous_elemSymmWalshChaos`.
- Polynomial family & Hermite limit: `elemSymmPoly`, `eval_elemSymmPoly_rademacherSum`,
  `tendsto_coeff_elemSymmPoly`, `tendsto_pow_div_factorial_mul_choose`,
  `elemSymmWalshChaosReal_sub_normHermite_eq_sum`.
- Rademacher CLT & $L^p$ convergence: `charFun_map_rademacherSum_div_sqrt`,
  `tendsto_cos_div_sqrt_pow`, `tendsto_map_rademacherSum_div_sqrt`,
  `tendsto_cubeExpect_comp_rademacherSum_div_sqrt`,
  `tendsto_cubeExpect_abs_normHermite_rpow_rademacherSum`,
  `tendsto_cubeLpNorm_elemSymmWalshChaosReal`, `tendsto_cubeLpNormC_elemSymmWalshChaos`.
- Gaussian Hermite asymptotics: `normHermiteLpNorm_le_rpow_of_two_le`,
  `tendsto_normHermiteLpNorm_rpow_one_div`.
- Optimal Walsh chaos constant: `walshChaosRatioSet`, `optimalWalshChaosConst`,
  `HasFourierDegreeLEC.cubeLpNormC_le_sqrt_two_mul`, `bddAbove_walshChaosRatioSet`,
  `optimalWalshChaosConst_le_iff`, `cubeLpNormC_le_optimalWalshChaosConst_mul`,
  `normHermiteLpNorm_div_le_optimalWalshChaosConst`,
  `eventually_exists_isWalshHomogeneous_gt_of_lt_sub_one`,
  `eventually_exists_isWalshHomogeneous_gt_of_lt_div`,
  `tendsto_optimalWalshChaosConst_rpow_one_div_of_le_sub_one`,
  `tendsto_optimalWalshChaosConst_rpow_one_div_of_le_div`,
  `tendsto_optimalWalshChaosConst_two_rpow_one_div`.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators BooleanFunction BoundedContinuousFunction Topology

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Elementary Symmetric Rademacher Chaos and Exact Recurrence -/

section ElemSymmChaos

/-- The Rademacher coordinate sum $S_n(x) := \sum_{i \in \mathrm{Fin}\,n} \sigma(x_i)$. -/
def rademacherSum (n : ℕ) (x : Ω[Fin n]) : ℝ := ∑ i : Fin n, σ (x i)

lemma rademacherSum_def (n : ℕ) (x : Ω[Fin n]) : rademacherSum n x = ∑ i : Fin n, σ (x i) := rfl

@[simp, grind =] lemma rademacherSum_zero (x : Ω[Fin 0]) : rademacherSum 0 x = 0 := by
  simp [rademacherSum_def]

lemma rademacherSum_eq_sum_walshChar (n : ℕ) (x : Ω[Fin n]) :
    rademacherSum n x = ∑ i : Fin n, walshChar ({i} : Finset (Fin n)) x := by
  simp [rademacherSum_def, walshChar_singleton]

/-- Unnormalized degree-$d$ elementary symmetric Rademacher chaos on $n$ variables. -/
def elemSymmRaw (n d : ℕ) (x : Ω[Fin n]) : ℝ :=
  ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), walshChar S x

lemma elemSymmRaw_def (n d : ℕ) (x : Ω[Fin n]) : elemSymmRaw n d x =
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), walshChar S x := rfl

@[simp, grind =] lemma elemSymmRaw_zero (n : ℕ) (x : Ω[Fin n]) : elemSymmRaw n 0 x = 1 := by
  simp [elemSymmRaw_def]

@[simp, grind =] lemma elemSymmRaw_one (n : ℕ) (x : Ω[Fin n]) :
    elemSymmRaw n 1 x = rademacherSum n x := by
  rw [elemSymmRaw_def, rademacherSum_eq_sum_walshChar, Finset.powersetCard_one, Finset.sum_map]; rfl

lemma elemSymmRaw_eq_zero_of_lt {n d : ℕ} (hd : n < d) (x : Ω[Fin n]) : elemSymmRaw n d x = 0 := by
  rw [elemSymmRaw_def, Finset.powersetCard_eq_empty.mpr (by simpa using hd), Finset.sum_empty]

@[simp, grind =] lemma fourierCoeff_elemSymmRaw (n d : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (elemSymmRaw n d) S = if S.card = d then 1 else 0 := by
  change fourierCoeff
    (fun x ↦ ∑ T ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), walshChar T x) S = _
  rw [fourierCoeff_sum]; simp_rw [fourierCoeff_walshChar]; split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) hm)]; simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_powersetCard.mp hT).2)]

/-- `elemSymmRaw n d` has Walsh–Fourier degree at most $d$. -/
theorem hasFourierDegreeLE_elemSymmRaw (n d : ℕ) : HasFourierDegreeLE d (elemSymmRaw n d) := by
  rw [hasFourierDegreeLE_iff]; intro S hS; rw [fourierCoeff_elemSymmRaw]; simp [Nat.ne_of_gt hS]

/-- The Rademacher sum `rademacherSum n` has Walsh–Fourier degree at most $1$. -/
theorem hasFourierDegreeLE_rademacherSum (n : ℕ) : HasFourierDegreeLE 1 (rademacherSum n) :=
  (funext fun x ↦ (elemSymmRaw_one n x).symm) ▸ hasFourierDegreeLE_elemSymmRaw n 1

/-- Second moment of `elemSymmRaw n d`: $\mathbb{E}[E_{n, d}^2] = \binom{n}{d}$. -/
theorem cubeExpect_elemSymmRaw_sq (n d : ℕ) :
    cubeExpect (fun x ↦ elemSymmRaw n d x ^ 2) = (n.choose d : ℝ) := by
  rw [parseval]; simp_rw [fourierCoeff_elemSymmRaw]
  simp_rw [show ∀ S : Finset (Fin n), (if S.card = d then (1 : ℝ) else 0) ^ 2 =
      if S.card = d then 1 else 0 from fun _ ↦ by split_ifs <;> norm_num,
    Finset.sum_boole, Finset.univ_filter_card_eq, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact $L^2$ norm of the Rademacher sum: $\|S_n\|_2 = \sqrt{n}$. -/
theorem cubeLpNorm_two_rademacherSum (n : ℕ) : cubeLpNorm 2 (rademacherSum n) = Real.sqrt n := by
  rw [← Real.sqrt_sq (cubeLpNorm_nonneg 2 _), cubeLpNorm_two_sq,
    show rademacherSum n = elemSymmRaw n 1 from funext fun x ↦ (elemSymmRaw_one n x).symm,
    cubeExpect_elemSymmRaw_sq, Nat.choose_one_right]

private lemma boolSign_mul_walshChar_of_mem {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∈ S) (x : Ω[Fin n]) : σ (x i) * walshChar S x = walshChar (S.erase i) x := by
  rw [walshChar_def, walshChar_def, ← Finset.mul_prod_erase S _ hi, ← mul_assoc]
  cases x i <;> simp [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

private lemma sum_powersetCard_erase_insert {n k : ℕ} (i : Fin n) (f : Finset (Fin n) → ℝ) :
    (∑ S ∈ (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter (i ∈ ·),
      f (S.erase i)) =
    ∑ U ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (i ∉ ·), f U :=
  Finset.sum_bij' (fun S _ ↦ S.erase i) (fun U _ ↦ insert i U)
    (fun S hS ↦ by
      obtain ⟨hSc, hiS⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hiS, (Finset.mem_powersetCard.mp hSc).2]; rfl⟩,
        Finset.notMem_erase i S⟩)
    (fun U hU ↦ by
      obtain ⟨hUc, hiU⟩ := Finset.mem_filter.mp hU
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hiU, (Finset.mem_powersetCard.mp hUc).2]⟩,
        Finset.mem_insert_self i U⟩)
    (fun _ hS ↦ Finset.insert_erase (Finset.mem_filter.mp hS).2)
    (fun _ hU ↦ Finset.erase_insert (Finset.mem_filter.mp hU).2) (fun _ _ ↦ rfl)

/-- **Exact three-term algebraic recurrence** for elementary symmetric Rademacher chaos:
$(d + 2)\,E_{n, d+2}(x) = S_n(x)\,E_{n, d+1}(x) - (n - d)\,E_{n, d}(x)$. -/
theorem mul_elemSymmRaw_add_two (n d : ℕ) (x : Ω[Fin n]) :
    ((d + 2 : ℕ) : ℝ) * elemSymmRaw n (d + 2) x =
      rademacherSum n x * elemSymmRaw n (d + 1) x - ((n : ℝ) - (d : ℝ)) * elemSymmRaw n d x := by
  let P (k : ℕ) := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hprod : rademacherSum n x * elemSymmRaw n (d + 1) x =
      ∑ i : Fin n, ((∑ S ∈ (P (d + 1)).filter (i ∈ ·), walshChar (S.erase i) x) +
        (∑ S ∈ (P (d + 1)).filter (i ∉ ·), walshChar (insert i S) x)) := by
    rw [rademacherSum_def, elemSymmRaw_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin n) ↦ i ∈ S)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ hS ↦ boolSign_mul_walshChar_of_mem (Finset.mem_filter.mp hS).2 x)
      (Finset.sum_congr rfl fun _ hS ↦ (walshChar_insert (Finset.mem_filter.mp hS).2 x).symm)
  have hterm1 : (∑ i : Fin n, ∑ S ∈ (P (d + 1)).filter (i ∈ ·), walshChar (S.erase i) x) =
      ((n : ℝ) - (d : ℝ)) * elemSymmRaw n d x := by
    dsimp only [P]
    simp_rw [sum_powersetCard_erase_insert (f := fun U ↦ walshChar U x), Finset.sum_filter]
    rw [Finset.sum_comm, elemSymmRaw_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hc : U.card = d := (Finset.mem_powersetCard.mp hU).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [show Finset.univ.filter (fun i : Fin n ↦ i ∉ U) = Uᶜ by ext; simp,
      Finset.card_compl, Fintype.card_fin, hc, Nat.cast_sub (hc ▸ by simpa using U.card_le_univ)]
  have hterm2 : (∑ i : Fin n, ∑ S ∈ (P (d + 1)).filter (i ∉ ·), walshChar (insert i S) x) =
      ((d + 2 : ℕ) : ℝ) * elemSymmRaw n (d + 2) x := by
    have hbij : ∀ i : Fin n, (∑ S ∈ (P (d + 1)).filter (i ∉ ·), walshChar (insert i S) x) =
        ∑ T ∈ (P (d + 2)).filter (i ∈ ·), walshChar T x := fun i ↦ by
      dsimp only [P]
      rw [← sum_powersetCard_erase_insert (k := d + 1) i (fun U ↦ walshChar (insert i U) x)]
      exact Finset.sum_congr rfl fun _ hT ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]
    simp_rw [hbij, Finset.sum_filter]; rw [Finset.sum_comm, elemSymmRaw_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]
  rw [hprod, Finset.sum_add_distrib, hterm1, hterm2]; ring

/-- Real-valued $L^2$-normalized elementary symmetric Walsh chaos of degree $d$ on $n$ variables:
$e_{n, d}(x) := \binom{n}{d}^{-1/2} \sum_{|S| = d} \chi_S(x)$. -/
def elemSymmWalshChaosReal (n d : ℕ) (x : Ω[Fin n]) : ℝ :=
  (Real.sqrt (n.choose d : ℝ))⁻¹ * elemSymmRaw n d x

lemma elemSymmWalshChaosReal_def (n d : ℕ) (x : Ω[Fin n]) :
    elemSymmWalshChaosReal n d x = (Real.sqrt (n.choose d : ℝ))⁻¹ * elemSymmRaw n d x := rfl

@[simp, grind =] lemma elemSymmWalshChaosReal_zero (n : ℕ) (x : Ω[Fin n]) :
    elemSymmWalshChaosReal n 0 x = 1 := by simp [elemSymmWalshChaosReal_def]

lemma elemSymmWalshChaosReal_eq_zero_of_lt {n d : ℕ} (hd : n < d) (x : Ω[Fin n]) :
    elemSymmWalshChaosReal n d x = 0 := by
  simp [elemSymmWalshChaosReal_def, elemSymmRaw_eq_zero_of_lt hd]

/-- `elemSymmWalshChaosReal n d` has Walsh–Fourier degree at most $d$. -/
theorem hasFourierDegreeLE_elemSymmWalshChaosReal (n d : ℕ) :
    HasFourierDegreeLE d (elemSymmWalshChaosReal n d) :=
  (hasFourierDegreeLE_elemSymmRaw n d).smul _

/-- Unit $L^2$ normalization of `elemSymmWalshChaosReal n d` whenever $d \le n$. -/
theorem cubeLpNorm_two_elemSymmWalshChaosReal {n d : ℕ} (hd : d ≤ n) :
    cubeLpNorm 2 (elemSymmWalshChaosReal n d) = 1 := by
  have hpos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [← Real.sqrt_sq (cubeLpNorm_nonneg 2 _), cubeLpNorm_two_sq,
    show (fun x : Ω[Fin n] ↦ elemSymmWalshChaosReal n d x ^ 2) =
      fun x ↦ (n.choose d : ℝ)⁻¹ * elemSymmRaw n d x ^ 2 from funext fun x ↦ by
        rw [elemSymmWalshChaosReal_def, mul_pow, inv_pow, Real.sq_sqrt hpos.le],
    cubeExpect_smul, cubeExpect_elemSymmRaw_sq, inv_mul_cancel₀ hpos.ne', Real.sqrt_one]

/-- Complex-valued $L^2$-normalized elementary symmetric Walsh chaos of degree $d$. -/
def elemSymmWalshChaos (n d : ℕ) (x : Ω[Fin n]) : ℂ := (elemSymmWalshChaosReal n d x : ℂ)

lemma elemSymmWalshChaos_def (n d : ℕ) (x : Ω[Fin n]) :
    elemSymmWalshChaos n d x = (elemSymmWalshChaosReal n d x : ℂ) := rfl

lemma cubeLpNormC_elemSymmWalshChaos_eq (p : ℝ) (n d : ℕ) :
    cubeLpNormC p (elemSymmWalshChaos n d) = cubeLpNorm p (elemSymmWalshChaosReal n d) :=
  cubeLpNormC_ofReal_eq_cubeLpNorm p (elemSymmWalshChaosReal n d)

/-- `elemSymmWalshChaos n d` is a homogeneous Walsh polynomial of degree $d$. -/
theorem isWalshHomogeneous_elemSymmWalshChaos (n d : ℕ) :
    IsWalshHomogeneous d (elemSymmWalshChaos n d) := isWalshHomogeneous_iff.mpr fun S hS ↦ by
  change fourierCoeffC (fun x ↦ (elemSymmWalshChaosReal n d x : ℂ)) S = 0
  rw [fourierCoeffC_ofReal]
  have : fourierCoeff (elemSymmWalshChaosReal n d) S = 0 := by
    change fourierCoeff (fun x ↦ (Real.sqrt (n.choose d : ℝ))⁻¹ * elemSymmRaw n d x) S = 0
    rw [fourierCoeff_smul, fourierCoeff_elemSymmRaw]; simp [hS]
  rw [this, Complex.ofReal_zero]

/-- Unit complex $L^2$ normalization of `elemSymmWalshChaos n d` whenever $d \le n$. -/
theorem cubeLpNormC_two_elemSymmWalshChaos {n d : ℕ} (hd : d ≤ n) :
    cubeLpNormC 2 (elemSymmWalshChaos n d) = 1 := by
  rw [cubeLpNormC_elemSymmWalshChaos_eq, cubeLpNorm_two_elemSymmWalshChaosReal hd]

/-- Nonvanishing of `elemSymmWalshChaos n d` whenever $d \le n$. -/
theorem elemSymmWalshChaos_ne_zero {n d : ℕ} (hd : d ≤ n) : elemSymmWalshChaos n d ≠ 0 := fun h ↦ by
  have h1 := cubeLpNormC_two_elemSymmWalshChaos hd
  rw [h, cubeLpNormC_zero two_pos] at h1; norm_num at h1

end ElemSymmChaos

/-! ### Polynomial Family and Coefficient Convergence to `TauCeti.hermiteℝ` -/

section ElemSymmPoly

/-- Recursive polynomial family matching the probabilists' Hermite recurrence with finite-$n$
correction factor $1 - d / n$. -/
def elemSymmPoly (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | d + 2 => Polynomial.X * elemSymmPoly n (d + 1) -
      Polynomial.C (((d + 1 : ℕ) : ℝ) * (1 - (d : ℝ) / (n : ℝ))) * elemSymmPoly n d

@[simp, grind =] lemma elemSymmPoly_zero (n : ℕ) : elemSymmPoly n 0 = 1 := rfl

@[simp, grind =] lemma elemSymmPoly_one (n : ℕ) : elemSymmPoly n 1 = Polynomial.X := rfl

lemma elemSymmPoly_add_two (n d : ℕ) :
    elemSymmPoly n (d + 2) = Polynomial.X * elemSymmPoly n (d + 1) -
      Polynomial.C (((d + 1 : ℕ) : ℝ) * (1 - (d : ℝ) / (n : ℝ))) * elemSymmPoly n d := rfl

/-- Degree bound $\deg P_{n, d} \le d$ for all $n, d \in \mathbb{N}$. -/
theorem natDegree_elemSymmPoly_le (n d : ℕ) : (elemSymmPoly n d).natDegree ≤ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih => match d with
    | 0 | 1 => simp
    | d + 2 =>
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_X]; have := ih (d + 1) (by omega); omega))
        ((Polynomial.natDegree_C_mul_le _ _).trans ((ih d (by omega)).trans (by omega))))

lemma coeff_elemSymmPoly_eq_zero_of_lt {n d k : ℕ} (hk : d < k) :
    (elemSymmPoly n d).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_elemSymmPoly_le n d).trans_lt hk)

private lemma natCast_rpow_div_two (n d : ℕ) : (n : ℝ) ^ ((d : ℝ) / 2) = Real.sqrt n ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring

/-- Exact evaluation identity linking `elemSymmPoly n d` to `elemSymmRaw n d`:
for $n \ge 1$ and $d \in \mathbb{N}$,
$P_{n, d}(S_n(x) / \sqrt{n}) = \frac{d!}{n^{d / 2}}\,E_{n, d}(x)$. -/
theorem eval_elemSymmPoly_rademacherSum {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (x : Ω[Fin n]) :
    (elemSymmPoly n d).eval (rademacherSum n x / Real.sqrt n) =
      (d.factorial : ℝ) / (n : ℝ) ^ ((d : ℝ) / 2) * elemSymmRaw n d x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  induction d using Nat.strong_induction_on with
  | ind d ih => match d with
    | 0 => simp
    | 1 => rw [elemSymmPoly_one, Polynomial.eval_X, Nat.factorial_one, elemSymmRaw_one,
        natCast_rpow_div_two, pow_one, Nat.cast_one, one_div, inv_mul_eq_div]
    | d + 2 =>
      rw [elemSymmPoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, ih (d + 1) (by omega), ih d (by omega)]
      simp_rw [natCast_rpow_div_two]
      have hpow_ne : Real.sqrt n ^ d ≠ 0 := pow_ne_zero d hsq_pos.ne'
      rw [Nat.factorial_succ (d + 1), Nat.factorial_succ d]; push_cast
      rw [show Real.sqrt n ^ (d + 2) = Real.sqrt n ^ d * (n : ℝ) by rw [pow_add, hsq_sq],
        pow_succ (Real.sqrt n) d,
        show (1 : ℝ) - (d : ℝ) / (n : ℝ) = ((n : ℝ) - (d : ℝ)) / (n : ℝ) by
          field_simp [hn_pos.ne']]
      calc _ = ((d : ℝ) + 1) * (d.factorial : ℝ) / (Real.sqrt n ^ d * (n : ℝ)) *
              (rademacherSum n x * elemSymmRaw n (d + 1) x -
                ((n : ℝ) - (d : ℝ)) * elemSymmRaw n d x) := by
            field_simp [hn_pos.ne', hsq_pos.ne', hpow_ne]; rw [hsq_sq]; ring
        _ = _ := by rw [← mul_elemSymmRaw_add_two n d x]; push_cast; ring

private lemma hermiteℝ_eq_zero_deg : TauCeti.hermiteℝ 0 = 1 :=
  Polynomial.funext fun _ ↦ by simp [TauCeti.eval_hermiteℝ]

private lemma hermiteℝ_eq_one_deg : TauCeti.hermiteℝ 1 = Polynomial.X :=
  Polynomial.funext fun _ ↦ by simp [TauCeti.eval_hermiteℝ]

private lemma hermiteℝ_add_two (d : ℕ) :
    TauCeti.hermiteℝ (d + 2) = Polynomial.X * TauCeti.hermiteℝ (d + 1) -
      Polynomial.C ((d + 1 : ℕ) : ℝ) * TauCeti.hermiteℝ d :=
  Polynomial.funext fun _ ↦ by
    rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_add_two]; simp

/-- Coefficientwise convergence of `elemSymmPoly n d` to `TauCeti.hermiteℝ d` as $n \to \infty$. -/
theorem tendsto_coeff_elemSymmPoly (d k : ℕ) :
    Tendsto (fun n : ℕ ↦ (elemSymmPoly n d).coeff k) atTop
      (𝓝 ((TauCeti.hermiteℝ d).coeff k)) := by
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih => match d with
    | 0 => simp only [elemSymmPoly_zero, hermiteℝ_eq_zero_deg]; exact tendsto_const_nhds
    | 1 => simp only [elemSymmPoly_one, hermiteℝ_eq_one_deg]; exact tendsto_const_nhds
    | d + 2 =>
      have hterm1 : Tendsto (fun n : ℕ ↦ (Polynomial.X * elemSymmPoly n (d + 1)).coeff k) atTop
          (𝓝 ((Polynomial.X * TauCeti.hermiteℝ (d + 1)).coeff k)) := by
        cases k with
        | zero => simp
        | succ k => simpa only [Polynomial.coeff_X_mul] using ih (d + 1) (by omega) k
      have hfac : Tendsto (fun n : ℕ ↦ ((d + 1 : ℕ) : ℝ) * (1 - (d : ℝ) / (n : ℝ))) atTop
          (𝓝 ((d + 1 : ℕ) : ℝ)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))).const_mul ((d + 1 : ℕ) : ℝ)
      simpa only [elemSymmPoly_add_two, hermiteℝ_add_two, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul] using hterm1.sub (hfac.mul (ih d (by omega) k))

/-- Asymptotic normalization ratio: $n^d / (d!\,\binom{n}{d}) \to 1$ as $n \to \infty$. -/
theorem tendsto_pow_div_factorial_mul_choose (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d / ((d.factorial : ℝ) * (n.choose d : ℝ))) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range d, (1 - (k : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    have h1 : ∀ k ∈ Finset.range d,
        Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := fun k _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    simpa using tendsto_finsetProd (Finset.range d) h1
  refine (by simpa using hprod.inv₀ one_ne_zero :
    Tendsto (fun n : ℕ ↦ (∏ k ∈ Finset.range d, (1 - (k : ℝ) / (n : ℝ)))⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hn)
  have hdesc : ((d.factorial : ℝ) * (n.choose d : ℝ)) =
      ∏ k ∈ Finset.range d, ((n : ℝ) - (k : ℝ)) := by
    have h := congr_arg (Nat.cast (R := ℝ))
      ((Nat.descFactorial_eq_factorial_mul_choose n d).symm.trans
        (Nat.descFactorial_eq_prod_range n d))
    push_cast at h; rw [h]
    exact Finset.prod_congr rfl fun k hk ↦
      Nat.cast_sub ((Finset.mem_range.mp hk).le.trans (le_of_max_le_left hn))
  rw [show ∏ k ∈ Finset.range d, (1 - (k : ℝ) / (n : ℝ)) =
      ((d.factorial : ℝ) * (n.choose d : ℝ)) / (n : ℝ) ^ d by
    rw [hdesc, show (n : ℝ) ^ d = ∏ _k ∈ Finset.range d, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by field_simp [hn_pos.ne'], inv_div]

/-- Exact expansion of the difference between `elemSymmWalshChaosReal n d` and
`normHermite d (S_n / √n)` as a polynomial of degree $\le d$ in $S_n / \sqrt{n}$. -/
theorem elemSymmWalshChaosReal_sub_normHermite_eq_sum {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (x : Ω[Fin n]) :
    elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n) =
      ∑ k ∈ Finset.range (d + 1),
        ((Real.sqrt ((n : ℝ) ^ d / ((d.factorial : ℝ) * (n.choose d : ℝ))) *
            (elemSymmPoly n d).coeff k - (TauCeti.hermiteℝ d).coeff k) /
          Real.sqrt (d.factorial : ℝ)) * (rademacherSum n x / Real.sqrt n) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hch_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  set y : ℝ := rademacherSum n x / Real.sqrt n
  have hchaos : elemSymmWalshChaosReal n d x =
      Real.sqrt ((n : ℝ) ^ d / ((d.factorial : ℝ) * (n.choose d : ℝ))) *
        ((elemSymmPoly n d).eval y / Real.sqrt (d.factorial : ℝ)) := by
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hsqrt_pow : Real.sqrt ((n : ℝ) ^ d) = (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [elemSymmWalshChaosReal_def, Real.sqrt_div (pow_nonneg hn_pos.le d), hsqrt_pow,
      Real.sqrt_mul hfac_pos.le, eval_elemSymmPoly_rademacherSum hn d x]
    field_simp [hpow_pos.ne', (Real.sqrt_pos.mpr hfac_pos).ne', (Real.sqrt_pos.mpr hch_pos).ne']
    rw [Real.sq_sqrt hfac_pos.le]
  rw [hchaos, normHermite_eq_eval_hermiteℝ,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_elemSymmPoly_le n d)) y,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_degree_le.mpr (TauCeti.degree_hermiteℝ d).le)) y,
    Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ElemSymmPoly

/-! ### Central Limit Theorem for Normalized Rademacher Sums -/

section RademacherCLT

/-- Characteristic function of the pushforward of `uniformCubeMeasure (Fin n)` under
$S_n / \sqrt{n}$: $\varphi_n(t) = (\cos(t / \sqrt{n}))^n$. -/
theorem charFun_map_rademacherSum_div_sqrt (n : ℕ) (t : ℝ) :
    charFun ((uniformCubeMeasure (Fin n)).map (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n))
        t = ((Real.cos (t / Real.sqrt n) : ℝ) : ℂ) ^ n := by
  let S : Ω[Fin n] → ℝ := fun x ↦ rademacherSum n x / Real.sqrt n
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_uniformCubeMeasure_eq_cubeExpectC, cubeExpectC_def, Fintype.card_fin]
  have hexp : ∀ x : Ω[Fin n], Complex.exp ((t : ℂ) * (S x : ℂ) * Complex.I) =
      ∏ i : Fin n, Complex.exp (((t / Real.sqrt n : ℝ) : ℂ) * (σ (x i) : ℂ) * Complex.I) := by
    intro x; rw [← Complex.exp_sum]; congr 1; dsimp [S]; rw [rademacherSum_def]; push_cast
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu : (@Finset.univ Ω[Fin n] instFintypeBoolCube) = (@Finset.univ Ω[Fin n] Pi.instFintype) :=
    by ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  have hsum : (@Finset.sum Ω[Fin n] ℂ _ (@Finset.univ Ω[Fin n] instFintypeBoolCube)
        (fun x ↦ Complex.exp ((t : ℂ) * (S x : ℂ) * Complex.I))) =
      ∏ _i : Fin n, ∑ b : Bool,
        Complex.exp (((t / Real.sqrt n : ℝ) : ℂ) * (σ b : ℂ) * Complex.I) := by
    rw [hu, Finset.sum_congr rfl fun x _ ↦ hexp x]
    exact (Fintype.prod_sum fun (_ : Fin n) (b : Bool) ↦
      Complex.exp (((t / Real.sqrt n : ℝ) : ℂ) * (σ b : ℂ) * Complex.I)).symm
  rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
  congr 1; rw [Fintype.sum_bool, Complex.ofReal_cos, Complex.cos]
  simp only [CommunicationComplexity.boolSign_true, CommunicationComplexity.boolSign_false,
    Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_mul, add_comm]

/-- Classical trigonometric limit $(\cos(t / \sqrt{n}))^n \to e^{-t^2 / 2}$ as $n \to \infty$. -/
theorem tendsto_cos_div_sqrt_pow (t : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.cos (t / Real.sqrt n) ^ n) atTop (𝓝 (Real.exp (-t ^ 2 / 2))) := by
  by_cases ht : t = 0
  · subst ht; simp
  have hu0 : Tendsto (fun n : ℕ ↦ t / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hcos : Tendsto (fun n : ℕ ↦ Real.cos (t / Real.sqrt n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hu0
  have hv_ne : ∀ᶠ n : ℕ in atTop, t / (2 * Real.sqrt n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero ht (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne')
  have hsin : Tendsto (fun n : ℕ ↦ Real.sin (t / (2 * Real.sqrt n)) / (t / (2 * Real.sqrt n)))
      atTop (𝓝 1) :=
    (by simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero :
      Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [div_div, mul_comm (2 : ℝ), zero_div] using hu0.div_const 2) hv_ne)
  let h : ℕ → ℝ := fun n ↦ Real.cos (t / Real.sqrt n) - 1
  have hh_eq : ∀ n, h n = -2 * Real.sin (t / (2 * Real.sqrt n)) ^ 2 := fun n ↦ by
    dsimp [h]; rw [show t / Real.sqrt n = 2 * (t / (2 * Real.sqrt n)) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (t / (2 * Real.sqrt n))]
  have hh_ne : ∀ᶠ n : ℕ in atTop, h n ≠ 0 := by
    filter_upwards [hsin.eventually (isOpen_ne.mem_nhds one_ne_zero), hv_ne] with n hsn _
    rw [hh_eq n]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 fun h0 ↦ hsn (by simp [h0]))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 + h n) / h n) atTop (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
      simpa using ((hasDerivAt_id 0).const_add (1 : ℝ)).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    exact (by simpa [slope_def_field, Real.log_one, smul_eq_mul, div_eq_inv_mul] using
      hd.tendsto_slope_zero : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [h, sub_self] using hcos.sub (tendsto_const_nhds (x := (1 : ℝ)))) hh_ne)
  have hnh : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop (𝓝 (-t ^ 2 / 2)) := by
    refine (by simpa using tendsto_const_nhds.mul (hsin.pow 2) : Tendsto (fun n : ℕ ↦
        (-t ^ 2 / 2) * (Real.sin (t / (2 * Real.sqrt n)) / (t / (2 * Real.sqrt n))) ^ 2)
        atTop (𝓝 (-t ^ 2 / 2))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hh_eq n]; field_simp [ht, (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.cos (t / Real.sqrt n)))
      atTop (𝓝 (-t ^ 2 / 2)) := by
    refine (by simpa using hlog.mul hnh : Tendsto (fun n : ℕ ↦
      (Real.log (1 + h n) / h n) * ((n : ℝ) * h n)) atTop (𝓝 (-t ^ 2 / 2))).congr' ?_
    filter_upwards [hh_ne] with n hne
    rw [show 1 + h n = Real.cos (t / Real.sqrt n) by dsimp [h]; ring]; field_simp [hne]
  refine ((Real.continuous_exp.tendsto _).comp harg).congr' ?_
  filter_upwards [hcos.eventually (Ioi_mem_nhds zero_lt_one)] with n hpos
  change Real.exp ((n : ℝ) * Real.log (Real.cos (t / Real.sqrt n))) = _
  rw [Real.exp_natCast_mul, Real.exp_log hpos]

/-- **Central limit theorem for normalized Rademacher sums** (weak convergence in
`ProbabilityMeasure ℝ`): the law of $S_n / \sqrt{n}$ converges weakly to `gaussianReal 0 1`. -/
theorem tendsto_map_rademacherSum_div_sqrt :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨(uniformCubeMeasure (Fin n)).map
        (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n),
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
          inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  change Tendsto (fun n : ℕ ↦ charFun ((uniformCubeMeasure (Fin n)).map
    (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n)) t)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  simp_rw [charFun_map_rademacherSum_div_sqrt]
  rw [show charFun (gaussianReal 0 1) t = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) by
    rw [charFun_gaussianReal, Complex.ofReal_exp]; congr 1; simp; ring]
  exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_cos_div_sqrt_pow t)).congr
    fun _ ↦ by simp only [Function.comp_apply, Complex.ofReal_pow]

/-- Weak convergence on any bounded continuous $g : \mathbb{R} \to \mathbb{R}$:
$\mathbb{E}[g(S_n / \sqrt{n})] \to \int g\,d\gamma$ as $n \to \infty$. -/
theorem tendsto_cubeExpect_comp_rademacherSum_div_sqrt {g : ℝ → ℝ} (hg : Continuous g)
    (hbdd : ∃ C : ℝ, ∀ y : ℝ, |g y| ≤ C) :
    Tendsto (fun n : ℕ ↦ cubeExpect (fun x : Ω[Fin n] ↦ g (rademacherSum n x / Real.sqrt n)))
      atTop (𝓝 (∫ y : ℝ, g y ∂gaussianReal 0 1)) := by
  obtain ⟨C, hC⟩ := hbdd
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg C fun y ↦ by
    simpa [Real.norm_eq_abs] using hC y
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_map_rademacherSum_div_sqrt f).congr fun n ↦ ?_
  change ∫ y : ℝ, g y ∂((uniformCubeMeasure (Fin n)).map
      (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n)) = _
  rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
    integral_uniformCubeMeasure_eq_cubeExpect]

end RademacherCLT

/-! ### Uniform Hypercontractive Moment Bounds and Exact $L^p$ Convergence -/

section UniformMomentsAndLpConvergence

/-- Uniform hypercontractive bound: for $n \ge 1$ and $r \ge 2$,
$\|S_n / \sqrt{n}\|_r \le \sqrt{r - 1}$. -/
theorem cubeLpNorm_rademacherSum_div_sqrt_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 2 ≤ r) :
    cubeLpNorm r (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n) ≤ Real.sqrt (r - 1) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hfn : (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n) =
      fun x ↦ (Real.sqrt n)⁻¹ * rademacherSum n x := funext fun x ↦ by ring
  have h2 : cubeLpNorm 2 (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n) = 1 := by
    rw [hfn, cubeLpNorm_smul two_pos, abs_of_pos (inv_pos.mpr hsq),
      cubeLpNorm_two_rademacherSum, inv_mul_cancel₀ hsq.ne']
  simpa only [h2, mul_one, Nat.cast_one, ← Real.sqrt_eq_rpow] using
    (hfn ▸ (hasFourierDegreeLE_rademacherSum n).smul _ :
      HasFourierDegreeLE 1 (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n)).cubeLpNorm_le_two
      hr

/-- Uniform hypercontractive bound for elementary symmetric Walsh chaos: for $d \le n$ and
$r \ge 2$, $\|e_{n, d}\|_r \le (r - 1)^{d / 2}$. -/
theorem cubeLpNorm_elemSymmWalshChaosReal_le {n d : ℕ} (hd : d ≤ n) {r : ℝ} (hr : 2 ≤ r) :
    cubeLpNorm r (elemSymmWalshChaosReal n d) ≤ (r - 1) ^ ((d : ℝ) / 2) := by
  simpa only [cubeLpNorm_two_elemSymmWalshChaosReal hd, mul_one] using
    (hasFourierDegreeLE_elemSymmWalshChaosReal n d).cubeLpNorm_le_two hr

private lemma cubeLpNorm_sum_le {ι α : Type*} [Fintype ι] {r : ℝ} (hr : 1 ≤ r) (s : Finset α)
    (f : α → Ω[ι] → ℝ) : cubeLpNorm r (fun x ↦ ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, cubeLpNorm r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (cubeLpNorm_zero (zero_lt_one.trans_le hr)).le
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + fun x ↦ ∑ b ∈ s, f b x from
      funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cubeLpNorm_add_le hr (f a) _).trans (add_le_add le_rfl ih)

private lemma cubeLpNorm_pow_rademacherSum_div_sqrt_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    cubeLpNorm r (fun x : Ω[Fin n] ↦ (rademacherSum n x / Real.sqrt n) ^ k) ≤
      Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k := by
  cases k with
  | zero => simp only [pow_zero, cubeLpNorm_const hr, abs_one, le_refl]
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hpow_eq : cubeLpNorm r (fun x : Ω[Fin n] ↦ (rademacherSum n x / Real.sqrt n) ^ (k + 1)) =
        cubeLpNorm (((k + 1 : ℕ) : ℝ) * r)
          (fun x : Ω[Fin n] ↦ rademacherSum n x / Real.sqrt n) ^ (k + 1) := by
      rw [cubeLpNorm_def, cubeLpNorm_def,
        show (fun x : Ω[Fin n] ↦ |(rademacherSum n x / Real.sqrt n) ^ (k + 1)| ^ r) =
          fun x ↦ |rademacherSum n x / Real.sqrt n| ^ (((k + 1 : ℕ) : ℝ) * r) from funext fun x ↦
            by rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)],
        ← Real.rpow_natCast, ← Real.rpow_mul
          (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; field_simp [hk_pos.ne', hr.ne']
    rw [hpow_eq]
    exact pow_le_pow_left₀ (cubeLpNorm_nonneg _ _)
      ((cubeLpNorm_mono (mul_pos hk_pos hr) (le_max_right 2 _) _).trans
        (cubeLpNorm_rademacherSum_div_sqrt_le hn (le_max_left 2 _))) (k + 1)

private lemma exists_bound_cubeExpect_abs_normHermite_rpow (d : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      cubeExpect
        (fun x : Ω[Fin n] ↦ |normHermite d (rademacherSum n x / Real.sqrt n)| ^ q) ≤ B := by
  set r : ℝ := max 1 q
  have hr1 : 1 ≤ r := le_max_left _ _; have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let M : ℝ := (Real.sqrt (d.factorial : ℝ))⁻¹ * ∑ k ∈ Finset.range (d + 1),
      |(TauCeti.hermiteℝ d).coeff k| * Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨M ^ q, Real.rpow_nonneg hM_nn q, fun n hn ↦ ?_⟩
  have hdeg := Polynomial.natDegree_le_iff_degree_le.mpr (TauCeti.degree_hermiteℝ d).le
  have hnorm_r : cubeLpNorm r
      (fun x : Ω[Fin n] ↦ normHermite d (rademacherSum n x / Real.sqrt n)) ≤ M := by
    rw [show (fun x : Ω[Fin n] ↦ normHermite d (rademacherSum n x / Real.sqrt n)) =
        fun x ↦ (Real.sqrt (d.factorial : ℝ))⁻¹ * ∑ k ∈ Finset.range (d + 1),
          (TauCeti.hermiteℝ d).coeff k * (rademacherSum n x / Real.sqrt n) ^ k from funext fun x ↦
          by rw [normHermite_eq_eval_hermiteℝ,
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), div_eq_inv_mul],
      cubeLpNorm_smul hr_pos, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((cubeLpNorm_sum_le hr1 _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by
        rw [cubeLpNorm_smul hr_pos]
        exact mul_le_mul_of_nonneg_left
          (cubeLpNorm_pow_rademacherSum_div_sqrt_le hn k hr_pos) (abs_nonneg _))) (by positivity)
  rw [← cubeLpNorm_rpow hq]
  exact Real.rpow_le_rpow (cubeLpNorm_nonneg _ _)
    ((cubeLpNorm_mono hq (le_max_right 1 q) _).trans hnorm_r) hq.le

private lemma sub_min_le_sq_div {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M) :
    0 ≤ a - min a M ∧ a - min a M ≤ a ^ 2 / M := by
  refine ⟨sub_nonneg.mpr (min_le_left a M), ?_⟩
  rcases le_or_gt a M with h | h
  · rw [min_eq_left h, sub_self]; positivity
  · rw [min_eq_right h.le, le_div_iff₀ hM]; nlinarith

/-- Convergence of the $p$-th absolute moment of `normHermite d (S_n / √n)` to
$\int |h_d|^p\,d\gamma$ for every $p > 0$ and $d \in \mathbb{N}$. -/
theorem tendsto_cubeExpect_abs_normHermite_rpow_rademacherSum {p : ℝ} (hp : 0 < p) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ cubeExpect (fun x : Ω[Fin n] ↦
        |normHermite d (rademacherSum n x / Real.sqrt n)| ^ p))
      atTop (𝓝 (∫ y : ℝ, |normHermite d y| ^ p ∂gaussianReal 0 1)) := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_cubeExpect_abs_normHermite_rpow d (q := 2 * p) (by linarith)
  set g : ℝ → ℝ := fun y ↦ |normHermite d y| ^ p
  have hg_nn : ∀ y, 0 ≤ g y := fun _ ↦ by positivity
  have hg_int := integrable_abs_normHermite_rpow_gaussianReal hp.le d
  have hg2_eq : ∀ y, g y ^ 2 = |normHermite d y| ^ (2 * p) := fun _ ↦ by
    dsimp [g]; rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), mul_comm]
  have hg2_int : Integrable (fun y ↦ g y ^ 2) (gaussianReal 0 1) := by
    simp_rw [hg2_eq]; exact integrable_abs_normHermite_rpow_gaussianReal (by linarith) d
  set G : ℝ := ∫ y, g y ^ 2 ∂gaussianReal 0 1
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_atTop]; intro ε hε
  set M : ℝ := (2 * (B + G + 1)) / ε; have hM : 0 < M := div_pos (by linarith) hε
  have htail : (B + G) / M < ε / 2 := by
    rw [div_lt_iff₀ hM]; dsimp [M]
    linarith [show ε / 2 * (2 * (B + G + 1) / ε) = B + G + 1 by field_simp [hε.ne']]
  let gM : ℝ → ℝ := fun y ↦ min (g y) M
  have hgM_c : Continuous gM :=
    (((continuous_normHermite d).abs).rpow_const fun _ ↦ Or.inr hp.le).min continuous_const
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_cubeExpect_comp_rademacherSum_div_sqrt hgM_c
    ⟨M, fun y ↦ by rw [abs_of_nonneg (le_min (hg_nn y) hM.le)]; exact min_le_right _ _⟩)
    (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  let S : Ω[Fin n] → ℝ := fun x ↦ rademacherSum n x / Real.sqrt n
  have hdistM : |cubeExpect (fun x ↦ gM (S x)) - ∫ y, gM y ∂gaussianReal 0 1| < ε / 2 := by
    simpa [Real.dist_eq, S] using hN₀ n (le_of_max_le_left hn)
  have hdisc : |cubeExpect (fun x ↦ g (S x)) - cubeExpect (fun x ↦ gM (S x))| ≤ B / M := by
    rw [← cubeExpect_sub, abs_of_nonneg
      (cubeExpect_nonneg fun _ ↦ (sub_min_le_sq_div (hg_nn _) hM).1)]
    refine (cubeExpect_mono fun _ ↦ (sub_min_le_sq_div (hg_nn _) hM).2).trans ?_
    simp_rw [hg2_eq, div_eq_inv_mul]; rw [cubeExpect_smul]
    exact (mul_le_mul_of_nonneg_left (hB n (le_of_max_le_right hn)) (by positivity)).trans_eq
      (by ring)
  have hgM_i : Integrable gM (gaussianReal 0 1) :=
    hg_int.mono' hgM_c.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn y) hM.le)]; exact min_le_left _ _)
  have hcont : |∫ y, g y ∂gaussianReal 0 1 - ∫ y, gM y ∂gaussianReal 0 1| ≤ G / M := by
    rw [← integral_sub hg_int hgM_i, abs_of_nonneg
      (integral_nonneg fun y ↦ (sub_min_le_sq_div (hg_nn y) hM).1)]
    exact (integral_mono (hg_int.sub hgM_i) (hg2_int.div_const M)
      fun y ↦ (sub_min_le_sq_div (hg_nn y) hM).2).trans_eq (integral_div M _)
  rw [Real.dist_eq]
  have h1 := abs_sub_le (cubeExpect fun x ↦ g (S x)) (cubeExpect fun x ↦ gM (S x))
    (∫ y, g y ∂gaussianReal 0 1)
  have h2 := abs_sub_le (cubeExpect fun x ↦ gM (S x)) (∫ y, gM y ∂gaussianReal 0 1)
    (∫ y, g y ∂gaussianReal 0 1)
  rw [abs_sub_comm (∫ y, gM y ∂gaussianReal 0 1)] at h2
  change |cubeExpect (fun x ↦ g (S x)) - ∫ y, g y ∂gaussianReal 0 1| < ε
  linarith [show B / M + G / M = (B + G) / M by ring]

private lemma tendsto_cubeLpNorm_elemSymmWalshChaosReal_sub_normHermite (d : ℕ) {r : ℝ}
    (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ cubeLpNorm r (fun x : Ω[Fin n] ↦
        elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n)))
      atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let δ : ℕ → ℕ → ℝ := fun n k ↦
    (Real.sqrt ((n : ℝ) ^ d / ((d.factorial : ℝ) * (n.choose d : ℝ))) *
      (elemSymmPoly n d).coeff k - (TauCeti.hermiteℝ d).coeff k) / Real.sqrt (d.factorial : ℝ)
  have hδ : ∀ k, Tendsto (fun n ↦ |δ n k|) atTop (𝓝 0) := fun k ↦ by
    have hc := (Real.continuous_sqrt.tendsto 1).comp (tendsto_pow_div_factorial_mul_choose d)
    simpa only [δ, Function.comp_def, Real.sqrt_one, one_mul, sub_self, zero_div, abs_zero] using
      (((hc.mul (tendsto_coeff_elemSymmPoly d k)).sub
        (tendsto_const_nhds (x := (TauCeti.hermiteℝ d).coeff k))).div_const _).abs
  have hupper : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (d + 1),
      |δ n k| * Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (d + 1)) fun k _ ↦
      (by simpa using (hδ k).mul_const (Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k) :
        Tendsto (fun n : ℕ ↦ |δ n k| * Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k) atTop (𝓝 0))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ cubeLpNorm_nonneg _ _) ?_ hupper
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  rw [show (fun x : Ω[Fin n] ↦
      elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n)) =
      fun x ↦ ∑ k ∈ Finset.range (d + 1), δ n k * (rademacherSum n x / Real.sqrt n) ^ k from
    funext fun x ↦ elemSymmWalshChaosReal_sub_normHermite_eq_sum (le_of_max_le_right hn)
      (le_of_max_le_left hn) x]
  refine (cubeLpNorm_sum_le hr _ _).trans (Finset.sum_le_sum fun k _ ↦ by
    rw [cubeLpNorm_smul hr_pos]
    exact mul_le_mul_of_nonneg_left
      (cubeLpNorm_pow_rademacherSum_div_sqrt_le (le_of_max_le_right hn) k hr_pos) (abs_nonneg _))

private lemma abs_rpow_sub_abs_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ |a - b| ^ p := by
  have h1 := (Real.rpow_le_rpow (abs_nonneg a) (by simpa using abs_add_le b (a - b)) hp0.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg b) (abs_nonneg (a - b)) hp0.le hp1)
  have h2 := (Real.rpow_le_rpow (abs_nonneg b)
    (by simpa [abs_sub_comm b a] using abs_add_le a (b - a)) hp0.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg a) (abs_nonneg (a - b)) hp0.le hp1)
  rw [abs_le]; constructor <;> linarith

/-- **Exact $L^p$ convergence of real elementary symmetric Walsh chaos**: for every $p > 0$ and
$d \in \mathbb{N}$, $\|e_{n, d}\|_p \to \|h_d\|_{L^p(\gamma)}$ as $n \to \infty$. -/
theorem tendsto_cubeLpNorm_elemSymmWalshChaosReal {p : ℝ} (hp : 0 < p) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ cubeLpNorm p (elemSymmWalshChaosReal n d))
      atTop (𝓝 (normHermiteLpNorm p d)) := by
  have hmom := tendsto_cubeExpect_abs_normHermite_rpow_rademacherSum hp d
  have hcont_inv : Continuous fun t : ℝ ↦ t ^ (1 / p) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
  let fn (n : ℕ) := elemSymmWalshChaosReal n d
  let gn (n : ℕ) := fun x : Ω[Fin n] ↦ normHermite d (rademacherSum n x / Real.sqrt n)
  rcases le_or_gt 1 p with hp1 | hp1
  · have hg_lim : Tendsto (fun n ↦ cubeLpNorm p (gn n)) atTop (𝓝 (normHermiteLpNorm p d)) := by
      rw [normHermiteLpNorm_def]
      simpa only [Function.comp_def, cubeLpNorm_def, gn] using (hcont_inv.tendsto _).comp hmom
    have hzero : Tendsto (fun n ↦ cubeLpNorm p (fn n) - cubeLpNorm p (gn n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        have hfg := cubeLpNorm_add_le hp1 (gn n) (fun x ↦ fn n x - gn n x)
        have hgf := cubeLpNorm_add_le hp1 (fn n) (fun x ↦ -(fn n x - gn n x))
        rw [show gn n + (fun x ↦ fn n x - gn n x) = fn n from funext fun _ ↦ by simp] at hfg
        rw [show fn n + (fun x ↦ -(fn n x - gn n x)) = gn n from funext fun _ ↦ by simp,
          cubeLpNorm_neg] at hgf
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩)
        (tendsto_cubeLpNorm_elemSymmWalshChaosReal_sub_normHermite d hp1)
    simpa [fn] using hzero.add hg_lim
  · have hpow_lim : Tendsto (fun n ↦ cubeLpNorm 1 (fun x ↦ fn n x - gn n x) ^ p) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.zero_rpow hp.ne', fn, gn] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr hp.le).tendsto 0).comp
          (tendsto_cubeLpNorm_elemSymmWalshChaosReal_sub_normHermite d le_rfl)
    have hzero : Tendsto (fun n ↦ cubeExpect (fun x ↦ |fn n x| ^ p) -
        cubeExpect (fun x ↦ |gn n x| ^ p)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, ← cubeExpect_sub]
        exact (abs_cubeExpect_le _).trans <|
          (cubeExpect_mono fun _ ↦ abs_rpow_sub_abs_rpow_le hp hp1.le _ _).trans <|
            (cubeLpNorm_rpow hp _).symm.trans_le
              (Real.rpow_le_rpow (cubeLpNorm_nonneg _ _) (cubeLpNorm_mono hp hp1.le _) hp.le))
        hpow_lim
    rw [normHermiteLpNorm_def]
    simpa only [Function.comp_def, cubeLpNorm_def, fn] using
      (hcont_inv.tendsto _).comp (by simpa [gn] using hzero.add hmom)

/-- **Exact $L^p$ convergence of complex elementary symmetric Walsh chaos**: for every $p > 0$
and $d \in \mathbb{N}$, $\|e_{n, d}\|_p \to \|h_d\|_{L^p(\gamma)}$ as $n \to \infty$. -/
theorem tendsto_cubeLpNormC_elemSymmWalshChaos {p : ℝ} (hp : 0 < p) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ cubeLpNormC p (elemSymmWalshChaos n d))
      atTop (𝓝 (normHermiteLpNorm p d)) := by
  simp_rw [cubeLpNormC_elemSymmWalshChaos_eq]; exact tendsto_cubeLpNorm_elemSymmWalshChaosReal hp d

end UniformMomentsAndLpConvergence

/-! ### Gaussian Hermite Hypercontractivity and Exact Larsson-Cohn Limit -/

section GaussianHermiteAsymptotics

/-- **Gaussian Hermite hypercontractivity upper bound**: for $q \ge 2$ and every $d \in \mathbb{N}$,
$\|h_d\|_{L^q(\gamma)} \le (q - 1)^{d / 2}$. -/
theorem normHermiteLpNorm_le_rpow_of_two_le {q : ℝ} (hq : 2 ≤ q) (d : ℕ) :
    normHermiteLpNorm q d ≤ (q - 1) ^ ((d : ℝ) / 2) := by
  refine le_of_tendsto (tendsto_cubeLpNorm_elemSymmWalshChaosReal (by linarith) d) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  exact cubeLpNorm_elemSymmWalshChaosReal_le hn hq

/-- **Exact Larsson-Cohn root-scale limit** for $q \ge 2$:
$\|h_d\|_{L^q(\gamma)}^{1 / d} \to \sqrt{q - 1}$ as $d \to \infty$. -/
theorem tendsto_normHermiteLpNorm_rpow_one_div {q : ℝ} (hq : 2 ≤ q) :
    Tendsto (fun d : ℕ ↦ normHermiteLpNorm q d ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt (q - 1))) :=
  tendsto_normHermiteLpNorm_rpow_one_div_of_le (by linarith : 1 < q)
    (Eventually.of_forall fun d ↦ normHermiteLpNorm_le_rpow_of_two_le hq d)

end GaussianHermiteAsymptotics

/-! ### Optimal Walsh Chaos Constants and Sharp Asymptotic Thresholds -/

section OptimalWalshChaosConst

/-- Set of $L^q / L^p$ norm ratios attained by nonzero complex homogeneous degree-$d$ Walsh
polynomials across all finite dimensions $n \in \mathbb{N}$. -/
def walshChaosRatioSet (p q : ℝ) (d : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (h : Ω[Fin n] → ℂ),
    IsWalshHomogeneous d h ∧ h ≠ 0 ∧ r = cubeLpNormC q h / cubeLpNormC p h}

lemma walshChaosRatioSet_def (p q : ℝ) (d : ℕ) : walshChaosRatioSet p q d =
    {r : ℝ | ∃ (n : ℕ) (h : Ω[Fin n] → ℂ),
      IsWalshHomogeneous d h ∧ h ≠ 0 ∧ r = cubeLpNormC q h / cubeLpNormC p h} := rfl

@[simp, grind =] lemma mem_walshChaosRatioSet_iff {p q r : ℝ} {d : ℕ} :
    r ∈ walshChaosRatioSet p q d ↔ ∃ (n : ℕ) (h : Ω[Fin n] → ℂ),
      IsWalshHomogeneous d h ∧ h ≠ 0 ∧ r = cubeLpNormC q h / cubeLpNormC p h := Iff.rfl

/-- Dimension-free optimal hypercontractive constant $C_{p, q}(d) := \sup_{n, h} \|h\|_q / \|h\|_p$
for complex homogeneous degree-$d$ Walsh polynomials. -/
def optimalWalshChaosConst (p q : ℝ) (d : ℕ) : ℝ := sSup (walshChaosRatioSet p q d)

lemma optimalWalshChaosConst_def (p q : ℝ) (d : ℕ) :
    optimalWalshChaosConst p q d = sSup (walshChaosRatioSet p q d) := rfl

private lemma cubeLpNormC_walshChar_eq_one {ι : Type*} [Fintype ι] (r : ℝ) (S : Finset ι) :
    cubeLpNormC r (fun x : Ω[ι] ↦ (walshChar S x : ℂ)) = 1 := by
  rw [cubeLpNormC_ofReal_eq_cubeLpNorm, cubeLpNorm_def]
  simp only [abs_walshChar, Real.one_rpow, cubeExpect_const]

private lemma walshChar_univ_ne_zero (d : ℕ) :
    (fun x : Ω[Fin d] ↦ (walshChar (Finset.univ : Finset (Fin d)) x : ℂ)) ≠ 0 := by
  intro hw; have h1 := cubeLpNormC_walshChar_eq_one 1 (Finset.univ : Finset (Fin d))
  rw [hw, cubeLpNormC_zero zero_lt_one] at h1; norm_num at h1

/-- `walshChaosRatioSet p q d` is nonempty for all $p, q \in \mathbb{R}$ and $d \in \mathbb{N}$. -/
theorem nonempty_walshChaosRatioSet (p q : ℝ) (d : ℕ) : (walshChaosRatioSet p q d).Nonempty :=
  ⟨_, d, _, isWalshHomogeneous_walshChar (by simp), walshChar_univ_ne_zero d, rfl⟩

/-- Complex bounded-degree $(2, r)$ moment bound: for Fourier degree $\le d$ and $r \ge 2$,
$\|h\|_r \le \sqrt{2}\,(r - 1)^{d / 2}\,\|h\|_2$. -/
theorem HasFourierDegreeLEC.cubeLpNormC_le_sqrt_two_mul {ι : Type*} [Fintype ι]
    {d : ℕ} {h : Ω[ι] → ℂ} (hh : HasFourierDegreeLEC d h) {r : ℝ} (hr : 2 ≤ r) :
    cubeLpNormC r h ≤ Real.sqrt 2 * (r - 1) ^ ((d : ℝ) / 2) * cubeLpNormC 2 h := by
  let hre : Ω[ι] → ℝ := fun x ↦ (h x).re; let him : Ω[ι] → ℝ := fun x ↦ (h x).im
  have hre_d : HasFourierDegreeLE d hre := hasFourierDegreeLE_iff.mpr fun S hS ↦ by
    rw [← fourierCoeffC_re_eq, hasFourierDegreeLEC_iff.mp hh S hS, Complex.zero_re]
  have him_d : HasFourierDegreeLE d him := hasFourierDegreeLE_iff.mpr fun S hS ↦ by
    rw [← fourierCoeffC_im_eq, hasFourierDegreeLEC_iff.mp hh S hS, Complex.zero_im]
  have htri : cubeLpNormC r h ≤ cubeLpNorm r hre + cubeLpNorm r him := by
    conv_lhs => rw [show h = (fun x ↦ (hre x : ℂ)) + fun x ↦ Complex.I * (him x : ℂ) from
      funext fun x ↦ by simp [hre, him, mul_comm Complex.I]]
    exact (cubeLpNormC_add_le (by linarith) _ _).trans_eq (by
      rw [cubeLpNormC_ofReal_eq_cubeLpNorm, cubeLpNormC_smul (by linarith), Complex.norm_I, one_mul,
        cubeLpNormC_ofReal_eq_cubeLpNorm])
  have h2_sum : cubeLpNorm 2 hre ^ 2 + cubeLpNorm 2 him ^ 2 = cubeLpNormC 2 h ^ 2 := by
    rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq, cubeLpNormC_two_sq, ← cubeExpect_add]
    exact congr_arg cubeExpect (funext fun x ↦ by
      have := Complex.normSq_eq_norm_sq (h x); rw [Complex.normSq_apply] at this; linarith)
  have hcs : cubeLpNorm 2 hre + cubeLpNorm 2 him ≤ Real.sqrt 2 * cubeLpNormC 2 h := by
    have : (cubeLpNorm 2 hre + cubeLpNorm 2 him) ^ 2 ≤ (Real.sqrt 2 * cubeLpNormC 2 h) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, ← h2_sum]
      nlinarith [sq_nonneg (cubeLpNorm 2 hre - cubeLpNorm 2 him)]
    nlinarith [add_nonneg (cubeLpNorm_nonneg 2 hre) (cubeLpNorm_nonneg 2 him),
      mul_nonneg (Real.sqrt_nonneg 2) (cubeLpNormC_nonneg 2 h)]
  have hmul := mul_le_mul_of_nonneg_left hcs
    (Real.rpow_nonneg (by linarith : 0 ≤ r - 1) ((d : ℝ) / 2))
  linarith [hre_d.cubeLpNorm_le_two hr, him_d.cubeLpNorm_le_two hr]

/-- `walshChaosRatioSet p q d` is bounded above for all $p, q > 0$ and $d \in \mathbb{N}$. -/
theorem bddAbove_walshChaosRatioSet {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (d : ℕ) :
    BddAbove (walshChaosRatioSet p q d) := by
  set Aq : ℝ := Real.sqrt 2 * (max 2 q - 1) ^ ((d : ℝ) / 2)
  set C4 : ℝ := Real.sqrt 2 * (3 : ℝ) ^ ((d : ℝ) / 2)
  have hAq_nn : 0 ≤ Aq := mul_nonneg (Real.sqrt_nonneg 2)
    (Real.rpow_nonneg (by linarith [le_max_left 2 q]) _)
  have hC4_pos : 0 < C4 := by positivity
  have h2q : ∀ (n : ℕ) (h : Ω[Fin n] → ℂ), IsWalshHomogeneous d h →
      cubeLpNormC q h ≤ Aq * cubeLpNormC 2 h := fun _ h hh ↦
    (cubeLpNormC_mono hq (le_max_right 2 q) h).trans
      ((HasFourierDegreeLEC.of_isWalshHomogeneous hh).cubeLpNormC_le_sqrt_two_mul (le_max_left 2 q))
  rcases le_or_gt 2 p with hp2 | hp2
  · refine ⟨Aq, fun _ ⟨n, h, hh, hne, hr⟩ ↦ ?_⟩
    exact hr ▸ (div_le_iff₀ ((cubeLpNormC_pos_iff hp).mpr hne)).mpr
      ((h2q n h hh).trans (mul_le_mul_of_nonneg_left (cubeLpNormC_mono two_pos hp2 h) hAq_nn))
  · set θ : ℝ := 2 * (2 - p) / (4 - p)
    have h4p : 0 < 4 - p := by linarith
    have hθ0 : 0 < θ := div_pos (by linarith) h4p
    have h1mθ : 1 - θ = p / (4 - p) := by dsimp [θ]; field_simp [h4p.ne']; ring
    have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ]; exact div_pos hp h4p
    have hexp : 1 / (2 : ℝ) = (1 - θ) / p + θ / 4 := by
      rw [h1mθ]; dsimp [θ]; field_simp [hp.ne', h4p.ne']; ring
    refine ⟨Aq * C4 ^ (θ / (1 - θ)), ?_⟩; rintro _ ⟨n, h, hh, hne, rfl⟩
    have hp_pos : 0 < cubeLpNormC p h := (cubeLpNormC_pos_iff hp).mpr hne
    have h2_pos : 0 < cubeLpNormC 2 h := (cubeLpNormC_pos_iff two_pos).mpr hne
    have h4 : cubeLpNormC 4 h ≤ C4 * cubeLpNormC 2 h := by
      simpa [C4, show (4 : ℝ) - 1 = 3 by norm_num] using
        (HasFourierDegreeLEC.of_isWalshHomogeneous hh).cubeLpNormC_le_sqrt_two_mul
          (r := 4) (by norm_num)
    have hstep := (cubeLpNormC_le_rpow_mul_rpow hp (by norm_num) hθ0.le (by linarith) hexp h).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cubeLpNormC_nonneg 4 h) h4 hθ0.le)
        (Real.rpow_nonneg hp_pos.le _)).trans_eq (by rw [Real.mul_rpow hC4_pos.le h2_pos.le]))
    have hcancel : cubeLpNormC 2 h ^ (1 - θ) ≤ C4 ^ θ * cubeLpNormC p h ^ (1 - θ) :=
      le_of_mul_le_mul_right (by
        rw [← Real.rpow_add h2_pos, sub_add_cancel, Real.rpow_one]; linarith) (by positivity)
    have h2_le := Real.rpow_le_rpow (by positivity) hcancel (by positivity : 0 ≤ 1 / (1 - θ))
    rw [← Real.rpow_mul h2_pos.le, mul_one_div_cancel h1mθ_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC4_pos.le,
      ← Real.rpow_mul hp_pos.le, mul_one_div_cancel h1mθ_pos.ne', Real.rpow_one,
      mul_one_div] at h2_le
    exact (div_le_iff₀ hp_pos).mpr
      ((h2q n h hh).trans ((mul_le_mul_of_nonneg_left h2_le hAq_nn).trans_eq (by ring)))

/-- `optimalWalshChaosConst p q d` is nonnegative for all $p, q \in \mathbb{R}$ and $d$. -/
theorem optimalWalshChaosConst_nonneg (p q : ℝ) (d : ℕ) : 0 ≤ optimalWalshChaosConst p q d :=
  Real.sSup_nonneg fun _ ⟨_, h, _, _, hr⟩ ↦
    hr ▸ div_nonneg (cubeLpNormC_nonneg q h) (cubeLpNormC_nonneg p h)

/-- `optimalWalshChaosConst p q d ≥ 1` for all $p, q > 0$ and $d \in \mathbb{N}$. -/
theorem one_le_optimalWalshChaosConst {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (d : ℕ) :
    1 ≤ optimalWalshChaosConst p q d :=
  le_csSup (bddAbove_walshChaosRatioSet hp hq d) ⟨d, _, isWalshHomogeneous_walshChar (by simp),
    walshChar_univ_ne_zero d, by
      rw [cubeLpNormC_walshChar_eq_one q, cubeLpNormC_walshChar_eq_one p, div_one]⟩

/-- Exact characterization of upper bounds on `optimalWalshChaosConst p q d`. -/
theorem optimalWalshChaosConst_le_iff {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (d : ℕ) :
    optimalWalshChaosConst p q d ≤ C ↔
      ∀ (n : ℕ) (h : Ω[Fin n] → ℂ),
        IsWalshHomogeneous d h → h ≠ 0 → cubeLpNormC q h ≤ C * cubeLpNormC p h := by
  rw [optimalWalshChaosConst_def,
    csSup_le_iff (bddAbove_walshChaosRatioSet hp hq d) (nonempty_walshChaosRatioSet p q d)]
  exact ⟨fun hsup n h hh hne ↦ (div_le_iff₀ ((cubeLpNormC_pos_iff hp).mpr hne)).mp
      (hsup _ ⟨n, h, hh, hne, rfl⟩),
    fun hle _ ⟨n, h, hh, hne, hr⟩ ↦
      hr ▸ (div_le_iff₀ ((cubeLpNormC_pos_iff hp).mpr hne)).mpr (hle n h hh hne)⟩

/-- Diagonal identity: $C_{p, p}(d) = 1$ for every $p > 0$ and $d \in \mathbb{N}$. -/
@[simp] theorem optimalWalshChaosConst_self {p : ℝ} (hp : 0 < p) (d : ℕ) :
    optimalWalshChaosConst p p d = 1 :=
  le_antisymm ((optimalWalshChaosConst_le_iff hp hp d).mpr fun _ h _ _ ↦ by rw [one_mul])
    (one_le_optimalWalshChaosConst hp hp d)

/-- Dimension-free optimal hypercontractive inequality over any finite index type `[Fintype ι]`:
for $p, q > 0$ and homogeneous degree-$d$ $h$, $\|h\|_q \le C_{p, q}(d)\,\|h\|_p$. -/
theorem cubeLpNormC_le_optimalWalshChaosConst_mul {ι : Type*} [Fintype ι]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {d : ℕ} {h : Ω[ι] → ℂ} (hh : IsWalshHomogeneous d h) :
    cubeLpNormC q h ≤ optimalWalshChaosConst p q d * cubeLpNormC p h := by
  by_cases h0 : h = 0
  · subst h0; simp [cubeLpNormC_zero hp, cubeLpNormC_zero hq]
  · let e := Fintype.equivFin ι
    let eΩ : Ω[Fin (Fintype.card ι)] ≃ Ω[ι] :=
      ⟨(· ∘ e), (· ∘ e.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
    have hne' : (fun x ↦ h (eΩ x)) ≠ 0 := fun hz ↦ h0 (funext fun y ↦ by
      simpa using congr_fun hz (eΩ.symm y))
    have hbound := (optimalWalshChaosConst_le_iff hp hq d).mp le_rfl (Fintype.card ι)
      (fun x ↦ h (eΩ x)) (hh.comp_equiv e) hne'
    rwa [cubeLpNormC_comp_equiv eΩ q h, cubeLpNormC_comp_equiv eΩ p h] at hbound

/-- Gaussian Hermite lower bound: $\|h_d\|_{L^q(\gamma)} / \|h_d\|_{L^p(\gamma)} \le C_{p, q}(d)$
for all $p, q > 0$ and $d \in \mathbb{N}$. -/
theorem normHermiteLpNorm_div_le_optimalWalshChaosConst {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (d : ℕ) : normHermiteLpNorm q d / normHermiteLpNorm p d ≤ optimalWalshChaosConst p q d := by
  refine le_of_tendsto ((tendsto_cubeLpNormC_elemSymmWalshChaos hq d).div
    (tendsto_cubeLpNormC_elemSymmWalshChaos hp d) (normHermiteLpNorm_pos hp d).ne') ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  exact (div_le_iff₀ ((cubeLpNormC_pos_iff hp).mpr (elemSymmWalshChaos_ne_zero hn))).mpr
    (cubeLpNormC_le_optimalWalshChaosConst_mul hp hq (isWalshHomogeneous_elemSymmWalshChaos n d))

private lemma exists_elemSymmWalshChaos_gt_of_lt {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (d : ℕ)
    (hstrict : a * normHermiteLpNorm p d < normHermiteLpNorm q d) :
    ∃ (n : ℕ) (h : Ω[Fin n] → ℂ),
      IsWalshHomogeneous d h ∧ h ≠ 0 ∧ a * cubeLpNormC p h < cubeLpNormC q h := by
  have hdiff := (tendsto_cubeLpNormC_elemSymmWalshChaos hq d).sub
    ((tendsto_cubeLpNormC_elemSymmWalshChaos hp d).const_mul a)
  obtain ⟨n, hn_gt, hnd⟩ :=
    ((hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))).and (eventually_ge_atTop d)).exists
  exact ⟨n, elemSymmWalshChaos n d, isWalshHomogeneous_elemSymmWalshChaos n d,
    elemSymmWalshChaos_ne_zero hnd, sub_pos.mp hn_gt⟩

private lemma rpow_lt_normHermiteLpNorm_of_sqrt_lt {q b : ℝ} {d : ℕ} (hb : 0 ≤ b) (hd : 1 ≤ d)
    (hlt : Real.sqrt b < normHermiteLpNorm q d ^ (1 / (d : ℝ))) :
    b ^ ((d : ℝ) / 2) < normHermiteLpNorm q d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 := Real.rpow_lt_rpow (Real.sqrt_nonneg b) hlt hd_pos
  rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hb, ← Real.rpow_mul (normHermiteLpNorm_nonneg q d),
    one_div_mul_cancel hd_pos.ne', Real.rpow_one,
    show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring] at h1

/-- **Asymptotic sharpness below $\sqrt{q - 1}$** ($0 < p \le 2$, $1 < q$): for $0 \le c < q - 1$,
eventually there is nonzero homogeneous degree-$d$ $h$ with $c^{d/2}\,\|h\|_p < \|h\|_q$. -/
theorem eventually_exists_isWalshHomogeneous_gt_of_lt_sub_one {p q c : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hc0 : 0 ≤ c) (hc : c < q - 1) :
    ∀ᶠ d : ℕ in atTop, ∃ (n : ℕ) (h : Ω[Fin n] → ℂ),
      IsWalshHomogeneous d h ∧ h ≠ 0 ∧ c ^ ((d : ℝ) / 2) * cubeLpNormC p h < cubeLpNormC q h := by
  filter_upwards [eventually_lt_normHermiteLpNorm_rpow_one_div hq (Real.sqrt_lt_sqrt hc0 hc),
    eventually_ge_atTop 1] with d hd_lt hd1
  have hp_le1 : normHermiteLpNorm p d ≤ 1 := by
    simpa [normHermiteLpNorm_two_eq_one d] using normHermiteLpNorm_mono hp hp2 d
  exact exists_elemSymmWalshChaos_gt_of_lt hp (zero_lt_one.trans hq) d
    ((mul_le_of_le_one_right (Real.rpow_nonneg hc0 _) hp_le1).trans_lt
      (rpow_lt_normHermiteLpNorm_of_sqrt_lt hc0 hd1 hd_lt))

/-- **Asymptotic sharpness below $\sqrt{(q - 1) / (p - 1)}$** ($2 \le p$, $1 < q$): for
$0 \le c < (q - 1) / (p - 1)$, eventually there is nonzero homogeneous degree-$d$ $h$ with
$c^{d / 2}\,\|h\|_p < \|h\|_q$. -/
theorem eventually_exists_isWalshHomogeneous_gt_of_lt_div {p q c : ℝ}
    (hp : 2 ≤ p) (hq : 1 < q) (hc0 : 0 ≤ c) (hc : c < (q - 1) / (p - 1)) :
    ∀ᶠ d : ℕ in atTop, ∃ (n : ℕ) (h : Ω[Fin n] → ℂ),
      IsWalshHomogeneous d h ∧ h ≠ 0 ∧ c ^ ((d : ℝ) / 2) * cubeLpNormC p h < cubeLpNormC q h := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hsqrt := Real.sqrt_lt_sqrt (mul_nonneg hc0 hp1_pos.le) ((lt_div_iff₀ hp1_pos).mp hc)
  filter_upwards [eventually_lt_normHermiteLpNorm_rpow_one_div hq hsqrt,
    eventually_ge_atTop 1] with d hd_lt hd1
  have hpow := rpow_lt_normHermiteLpNorm_of_sqrt_lt (mul_nonneg hc0 hp1_pos.le) hd1 hd_lt
  rw [Real.mul_rpow hc0 hp1_pos.le] at hpow
  exact exists_elemSymmWalshChaos_gt_of_lt (by linarith) (zero_lt_one.trans hq) d
    ((mul_le_mul_of_nonneg_left (normHermiteLpNorm_le_rpow_of_two_le hp d)
      (Real.rpow_nonneg hc0 _)).trans_lt hpow)

private lemma tendsto_const_rpow_one_div {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ ↦ C ^ (1 / (d : ℝ))) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using
    ((Real.continuous_const_rpow hC.ne').tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))

/-- Squeeze helper (with constant factor $C > 0$) for $0 < p \le 2$, $1 < q$: if eventually
$C_{p, q}(d) \le C\,(q - 1)^{d / 2}$, then $C_{p, q}(d)^{1 / d} \to \sqrt{q - 1}$. -/
theorem tendsto_optimalWalshChaosConst_rpow_one_div_of_le_mul_sub_one
    {p q C : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hC : 0 < C)
    (hle : ∀ᶠ d : ℕ in atTop, optimalWalshChaosConst p q d ≤ C * (q - 1) ^ ((d : ℝ) / 2)) :
    Tendsto (fun d : ℕ ↦ optimalWalshChaosConst p q d ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt (q - 1))) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_rpow_div_sqrt_rpow_one_div hq)
    (by simpa using (tendsto_const_rpow_one_div hC).mul_const (Real.sqrt (q - 1))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hp_le1 : normHermiteLpNorm p d ≤ 1 := by
      simpa [normHermiteLpNorm_two_eq_one d] using normHermiteLpNorm_mono hp hp2 d
    have hlow : normHermiteLpNorm q d ≤ optimalWalshChaosConst p q d :=
      ((le_div_iff₀ (normHermiteLpNorm_pos hp d)).mpr
        (mul_le_of_le_one_right (normHermiteLpNorm_nonneg q d) hp_le1)).trans
        (normHermiteLpNorm_div_le_optimalWalshChaosConst hp (zero_lt_one.trans hq) d)
    exact Real.rpow_le_rpow (by positivity)
      ((rpow_div_sqrt_le_normHermiteLpNorm hq hd).trans hlow) (by positivity)
  · filter_upwards [hle, eventually_ge_atTop 1] with d hd_le hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    refine (Real.rpow_le_rpow (optimalWalshChaosConst_nonneg p q d) hd_le (by positivity)).trans_eq
      (by rw [Real.mul_rpow hC.le (Real.rpow_nonneg hq1_pos.le _), ← Real.rpow_mul hq1_pos.le,
        Real.sqrt_eq_rpow, show (d : ℝ) / 2 * (1 / (d : ℝ)) = 1 / 2 by field_simp [hd_pos.ne'],
        one_div])

/-- Squeeze helper for $0 < p \le 2$, $1 < q$: if eventually
$C_{p, q}(d) \le (q - 1)^{d / 2}$, then $C_{p, q}(d)^{1 / d} \to \sqrt{q - 1}$. -/
theorem tendsto_optimalWalshChaosConst_rpow_one_div_of_le_sub_one
    {p q : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hq : 1 < q)
    (hle : ∀ᶠ d : ℕ in atTop, optimalWalshChaosConst p q d ≤ (q - 1) ^ ((d : ℝ) / 2)) :
    Tendsto (fun d : ℕ ↦ optimalWalshChaosConst p q d ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt (q - 1))) :=
  tendsto_optimalWalshChaosConst_rpow_one_div_of_le_mul_sub_one hp hp2 hq zero_lt_one
    (by simpa only [one_mul] using hle)

/-- Squeeze helper for $2 \le p$, $1 < q$: if eventually
$C_{p, q}(d) \le ((q - 1) / (p - 1))^{d / 2}$, then
$C_{p, q}(d)^{1 / d} \to \sqrt{(q - 1) / (p - 1)}$. -/
theorem tendsto_optimalWalshChaosConst_rpow_one_div_of_le_div
    {p q : ℝ} (hp : 2 ≤ p) (hq : 1 < q)
    (hle : ∀ᶠ d : ℕ in atTop,
      optimalWalshChaosConst p q d ≤ ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2)) :
    Tendsto (fun d : ℕ ↦ optimalWalshChaosConst p q d ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt ((q - 1) / (p - 1)))) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hlower_lim : Tendsto (fun d : ℕ ↦ (((q - 1) ^ ((d : ℝ) / 2) /
      Real.sqrt (Real.exp 1 * (d : ℝ))) / (p - 1) ^ ((d : ℝ) / 2)) ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt ((q - 1) / (p - 1)))) := by
    have hquot := (tendsto_rpow_div_sqrt_rpow_one_div hq).div_const (Real.sqrt (p - 1))
    rw [← Real.sqrt_div hq1_pos.le] at hquot; refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [Real.div_rpow (div_nonneg (Real.rpow_nonneg hq1_pos.le _) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hp1_pos.le _), ← Real.rpow_mul hp1_pos.le,
      show (d : ℝ) / 2 * (1 / (d : ℝ)) = 1 / 2 by field_simp [hd_pos.ne'], ← Real.sqrt_eq_rpow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hlow := (div_le_div₀ (normHermiteLpNorm_nonneg q d)
      (rpow_div_sqrt_le_normHermiteLpNorm hq hd) (normHermiteLpNorm_pos (by linarith) d)
      (normHermiteLpNorm_le_rpow_of_two_le hp d)).trans
      (normHermiteLpNorm_div_le_optimalWalshChaosConst (by linarith) (zero_lt_one.trans hq) d)
    exact Real.rpow_le_rpow (by positivity) hlow (by positivity)
  · filter_upwards [hle, eventually_ge_atTop 1] with d hd_le hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    exact (Real.rpow_le_rpow (optimalWalshChaosConst_nonneg p q d) hd_le (by positivity)).trans_eq
      (by rw [← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; congr 1; field_simp [hd_pos.ne'])

/-- **Unconditional root-scale limit at $p = 2 \le q$**:
$C_{2, q}(d)^{1 / d} \to \sqrt{q - 1}$ as $d \to \infty$. -/
theorem tendsto_optimalWalshChaosConst_two_rpow_one_div {q : ℝ} (hq : 2 ≤ q) :
    Tendsto (fun d : ℕ ↦ optimalWalshChaosConst 2 q d ^ (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt (q - 1))) :=
  tendsto_optimalWalshChaosConst_rpow_one_div_of_le_mul_sub_one two_pos le_rfl
    (by linarith : 1 < q) (Real.sqrt_pos.mpr zero_lt_two) (Eventually.of_forall fun d ↦
      (optimalWalshChaosConst_le_iff two_pos (by linarith) d).mpr fun _ _ hh _ ↦ by
        simpa [mul_assoc] using
          (HasFourierDegreeLEC.of_isWalshHomogeneous hh).cubeLpNormC_le_sqrt_two_mul hq)

end OptimalWalshChaosConst

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the 3-dimensional hypercube: `elemSymmWalshChaos 3 2 ≠ 0`. -/
theorem elemSymmWalshChaos_ne_zero_three_two : elemSymmWalshChaos 3 2 ≠ 0 :=
  elemSymmWalshChaos_ne_zero (by decide)

/-- Concrete $L^2$-normalization witness at $(n, d) = (3, 2)$. -/
theorem cubeLpNormC_two_elemSymmWalshChaos_three_two :
    cubeLpNormC 2 (elemSymmWalshChaos 3 2) = 1 :=
  cubeLpNormC_two_elemSymmWalshChaos (by decide)

/-- Sharpness witness showing $d \le n$ cannot be dropped in
`cubeLpNorm_two_elemSymmWalshChaosReal`: $\|e_{2, 3}\|_2 = 0 \ne 1$. -/
theorem cubeLpNorm_two_elemSymmWalshChaosReal_two_three_ne_one :
    cubeLpNorm 2 (elemSymmWalshChaosReal 2 3) ≠ 1 := by
  rw [show elemSymmWalshChaosReal 2 3 = 0 from
    funext fun x ↦ elemSymmWalshChaosReal_eq_zero_of_lt (by decide) x, cubeLpNorm_zero two_pos]
  norm_num

/-- Strict expansion witness for `optimalWalshChaosConst`: $1 < C_{2, 4}(1)$. -/
theorem one_lt_optimalWalshChaosConst_two_four_one : 1 < optimalWalshChaosConst 2 4 1 :=
  one_lt_normHermiteLpNorm_four_one.trans_le (by
    simpa [normHermiteLpNorm_two_eq_one] using
      normHermiteLpNorm_div_le_optimalWalshChaosConst (p := 2) (q := 4) two_pos (by norm_num) 1)

/-- Strict expansion witness below $p = 2$: $1 < C_{1, 2}(1)$. -/
theorem one_lt_optimalWalshChaosConst_one_two_one : 1 < optimalWalshChaosConst 1 2 1 :=
  ((one_lt_div (normHermiteLpNorm_pos zero_lt_one 1)).mpr normHermiteLpNorm_one_one_lt_one).trans_le
    (by simpa [normHermiteLpNorm_two_eq_one] using
      normHermiteLpNorm_div_le_optimalWalshChaosConst (p := 1) (q := 2) zero_lt_one two_pos 1)

end Witnesses

end BooleanFunction
