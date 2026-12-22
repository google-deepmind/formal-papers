module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poincaré Inverse-Power Asymptotic Expansions

Foundational calculus of Poincaré inverse-power asymptotic expansions
$p(k) \sim k^r \sum_{j=0}^\infty c_j k^{-j}$ as $k \to \infty$, including coefficient uniqueness,
upward exponent shift, $\mathbb{R}$-subalgebra structure, formal reciprocal closure, smooth and
real-analytic composition at $0$ via Taylor's theorem, index shift invariance, and exponential
power ratios.

## Main declarations

* `AsymptoticRecurrence.HasInvPowAsymptotic`, `AsymptoticRecurrence.IsAsymptoticInvPow`,
  `AsymptoticRecurrence.asymptoticInvPowSubalgebra`, `AsymptoticRecurrence.invAsympCoeff`:
  Poincaré expansions, uniqueness, exponent shift, subalgebra, and reciprocal closure.
* `AsymptoticRecurrence.hasInvPowAsymptotic_comp_inv_of_contDiffAt`,
  `AsymptoticRecurrence.isAsymptoticInvPow_comp_inv_of_contDiffAt`,
  `AsymptoticRecurrence.isAsymptoticInvPow_comp_inv_of_analyticAt`,
  `AsymptoticRecurrence.IsAsymptoticInvPow.shift`,
  `AsymptoticRecurrence.IsAsymptoticInvPow.pred`,
  `AsymptoticRecurrence.isAsymptoticInvPow_exp_mul_one_sub_inv_rpow`: smooth/analytic
  composition, index-shift invariance, and $(1 - 1/(k + 1))^\alpha e^c$.

## References

* David Levin, *Behaviour Preserving Extensions of Univariate and Bivariate Functions*,
  arXiv:2410.09423 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AsymptoticRecurrence

open Filter Asymptotics
open scoped Nat Topology

/-! ### 1. Poincaré inverse-power asymptotic expansions -/

/-- Poincaré inverse-power asymptotic expansion of order `r : ℤ` with coefficients `c : ℕ → ℝ`:
`p k - ∑ j < N, c j * k^(r - j) = O(k^(r - N))` as `k → ∞` for every `N : ℕ`. -/
@[expose] def HasInvPowAsymptotic (p : ℕ → ℝ) (r : ℤ) (c : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, (fun k : ℕ ↦ p k - ∑ j ∈ Finset.range N, c j * (k : ℝ) ^ (r - (j : ℤ)))
    =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ)))

/-- Unfolding formula for `AsymptoticRecurrence.HasInvPowAsymptotic`. -/
theorem hasInvPowAsymptotic_def (p : ℕ → ℝ) (r : ℤ) (c : ℕ → ℝ) :
    HasInvPowAsymptotic p r c =
      ∀ N : ℕ, (fun k : ℕ ↦ p k - ∑ j ∈ Finset.range N, c j * (k : ℝ) ^ (r - (j : ℤ)))
        =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ))) := rfl

/-- Logical equivalence unfolding `AsymptoticRecurrence.HasInvPowAsymptotic`. -/
theorem hasInvPowAsymptotic_iff (p : ℕ → ℝ) (r : ℤ) (c : ℕ → ℝ) :
    HasInvPowAsymptotic p r c ↔
      ∀ N : ℕ, (fun k : ℕ ↦ p k - ∑ j ∈ Finset.range N, c j * (k : ℝ) ^ (r - (j : ℤ)))
        =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ))) := Iff.rfl

/-- Existence of a Poincaré inverse-power asymptotic expansion for `p : ℕ → ℝ`. -/
@[expose] def IsAsymptoticInvPow (p : ℕ → ℝ) : Prop :=
  ∃ (r : ℤ) (c : ℕ → ℝ), HasInvPowAsymptotic p r c

/-- Unfolding formula for `AsymptoticRecurrence.IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_def (p : ℕ → ℝ) :
    IsAsymptoticInvPow p = ∃ (r : ℤ) (c : ℕ → ℝ), HasInvPowAsymptotic p r c := rfl

/-- Characterization of `AsymptoticRecurrence.IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_iff (p : ℕ → ℝ) :
    IsAsymptoticInvPow p ↔ ∃ (r : ℤ) (c : ℕ → ℝ), HasInvPowAsymptotic p r c := Iff.rfl

private lemma isBigO_zpow_of_le (a b : ℤ) (hab : a ≤ b) :
    (fun k : ℕ ↦ (k : ℝ) ^ a) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (zpow_nonneg (by positivity : (0 : ℝ) ≤ k) _)]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hk) hab

private lemma isBigO_zpow_mul {f : ℕ → ℝ} {a : ℤ} (b : ℤ)
    (hf : f =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ a)) :
    (fun k : ℕ ↦ (k : ℝ) ^ b * f k) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (b + a)) :=
  ((isBigO_refl (fun k : ℕ ↦ (k : ℝ) ^ b) atTop).mul hf).congr' EventuallyEq.rfl (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (zpow_add₀ (by positivity : (k : ℝ) ≠ 0) b a).symm)

private lemma hasInvPowAsymptotic_zpow_mul {p : ℕ → ℝ} {r : ℤ} {c : ℕ → ℝ} (b : ℤ)
    (hp : HasInvPowAsymptotic p r c) :
    HasInvPowAsymptotic (fun k : ℕ ↦ (k : ℝ) ^ b * p k) (b + r) c := fun N ↦ by
  refine (isBigO_zpow_mul b (hp N)).congr' ?_
    (Eventually.of_forall fun k ↦ by rw [show b + (r - (N : ℤ)) = b + r - (N : ℤ) by ring])
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [mul_sub, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_left_comm, ← zpow_add₀ (by positivity : (k : ℝ) ≠ 0),
      show b + (r - (j : ℤ)) = b + r - (j : ℤ) by ring]

private lemma tendsto_inv_natCast_zero : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun _ ↦ rfl)

private lemma tendsto_zpow_neg_one_zero :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℤ)) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg_one] using tendsto_inv_natCast_zero

private lemma tendsto_zpow_neg_zero {m : ℤ} (hm : m < 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m) Filter.atTop (𝓝 0) := by
  have h1 : (fun k : ℕ ↦ (k : ℝ) ^ m) =ᶠ[atTop] fun k : ℕ ↦ ((k : ℝ) ^ ((-m : ℤ) : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← Real.rpow_intCast (k : ℝ) m, ← Real.rpow_neg (by positivity), Int.cast_neg, neg_neg]
  exact Tendsto.congr' h1.symm ((tendsto_rpow_atTop (by exact_mod_cast neg_pos.mpr hm)).comp
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- Uniqueness of Poincaré asymptotic coefficients for a fixed leading exponent `r : ℤ`. -/
theorem HasInvPowAsymptotic.coeff_unique {p : ℕ → ℝ} {r : ℤ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : HasInvPowAsymptotic p r c₁) (h₂ : HasInvPowAsymptotic p r c₂) : c₁ = c₂ := by
  ext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hsum : (fun k : ℕ ↦
        (p k - ∑ i ∈ Finset.range (j + 1), c₂ i * (k : ℝ) ^ (r - (i : ℤ))) -
        (p k - ∑ i ∈ Finset.range (j + 1), c₁ i * (k : ℝ) ^ (r - (i : ℤ)))) =ᶠ[atTop]
        (fun k : ℕ ↦ (c₁ j - c₂ j) * (k : ℝ) ^ (r - (j : ℤ))) :=
      Eventually.of_forall fun k ↦ by
        dsimp only
        have hpre : ∑ i ∈ Finset.range j, c₁ i * (k : ℝ) ^ (r - (i : ℤ)) =
            ∑ i ∈ Finset.range j, c₂ i * (k : ℝ) ^ (r - (i : ℤ)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hpre]; ring
    obtain ⟨C, hC⟩ := isBigO_iff.mp (((h₂ (j + 1)).sub (h₁ (j + 1))).congr' hsum EventuallyEq.rfl)
    by_contra hne
    have hpos : 0 < |c₁ j - c₂ j| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hC
    obtain ⟨M, hM⟩ := exists_nat_gt (C / |c₁ j - c₂ j|)
    let k : ℕ := max 1 (max K M)
    have hk1 : (0 : ℝ) < (k : ℝ) := by have : 1 ≤ k := le_max_left _ _; positivity
    have hkC := hK k (le_trans (le_max_left K M) (le_max_right 1 _))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg hk1.le _)] at hkC
    rw [show (k : ℝ) ^ (r - ((j + 1 : ℕ) : ℤ)) = (k : ℝ)⁻¹ * (k : ℝ) ^ (r - (j : ℤ)) by
      rw [← zpow_neg_one, ← zpow_add₀ hk1.ne',
        show -1 + (r - (j : ℤ)) = r - ((j + 1 : ℕ) : ℤ) by push_cast; ring], ← mul_assoc] at hkC
    have hdiv := le_of_mul_le_mul_right hkC (zpow_pos hk1 _)
    have hklt : C / |c₁ j - c₂ j| < (k : ℝ) :=
      hM.trans_le (by exact_mod_cast le_trans (le_max_right K M) (le_max_right 1 _))
    rw [div_lt_iff₀ hpos] at hklt
    have hklt' : C * (k : ℝ)⁻¹ < |c₁ j - c₂ j| := by
      rw [mul_inv_lt_iff₀ hk1]; simpa [mul_comm] using hklt
    linarith

/-- Shifting the reference exponent upward from `r` to `r' ≥ r` preserves Poincaré
asymptoticity by prepending `(r' - r).toNat` zero coefficients. -/
theorem HasInvPowAsymptotic.shift_le {p : ℕ → ℝ} {r r' : ℤ} {c : ℕ → ℝ}
    (hp : HasInvPowAsymptotic p r c) (hrr' : r ≤ r') :
    HasInvPowAsymptotic p r'
      (fun j ↦ if j < (r' - r).toNat then 0 else c (j - (r' - r).toNat)) := by
  let d : ℕ := (r' - r).toNat
  have hdr : r' - (d : ℤ) = r := by dsimp [d]; omega
  intro N
  rcases le_or_gt N d with hNd | hdN
  · refine ((by simpa using hp 0 : p =O[atTop] _).trans
      (isBigO_zpow_of_le r (r' - (N : ℤ)) (by omega))).congr'
      (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hzero : ∑ j ∈ Finset.range N,
        (if j < d then (0 : ℝ) else c (j - d)) * (k : ℝ) ^ (r' - (j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [show j < d from lt_of_lt_of_le (Finset.mem_range.mp hj) hNd]
    dsimp only; rw [hzero, sub_zero]
  · let M : ℕ := N - d
    refine (hp M).congr' (Eventually.of_forall fun k ↦ ?_)
      (Eventually.of_forall fun k ↦ by rw [show r - (M : ℤ) = r' - (N : ℤ) by dsimp [M]; omega])
    dsimp only; congr 1
    have hhead : ∑ j ∈ Finset.range d,
        (if j < d then (0 : ℝ) else c (j - d)) * (k : ℝ) ^ (r' - (j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.mp hj]
    symm
    rw [show N = d + M by dsimp [M]; omega, Finset.sum_range_add, hhead, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hnot : ¬(d + j < (r' - r).toNat) := by dsimp [d]; omega
      simp only [hnot, ↓reduceIte, show d + j - (r' - r).toNat = j by dsimp [d]; omega]
      rw [show r' - ((d + j : ℕ) : ℤ) = r - (j : ℤ) by push_cast; omega]

/-- Congruence of `HasInvPowAsymptotic` under `Filter.EventuallyEq Filter.atTop`. -/
theorem HasInvPowAsymptotic.congr {p₁ p₂ : ℕ → ℝ} {r : ℤ} {c : ℕ → ℝ}
    (hp : HasInvPowAsymptotic p₁ r c) (heq : p₁ =ᶠ[Filter.atTop] p₂) :
    HasInvPowAsymptotic p₂ r c := fun N ↦
  (hp N).congr' (heq.mono fun k hk ↦ by simp [hk]) EventuallyEq.rfl

/-- Congruence of `IsAsymptoticInvPow` under `Filter.EventuallyEq Filter.atTop`. -/
theorem IsAsymptoticInvPow.congr {p₁ p₂ : ℕ → ℝ} (hp : IsAsymptoticInvPow p₁)
    (heq : p₁ =ᶠ[Filter.atTop] p₂) : IsAsymptoticInvPow p₂ :=
  let ⟨r, c, h⟩ := hp; ⟨r, c, h.congr heq⟩

/-- Scalar multiplication preserves `HasInvPowAsymptotic`. -/
theorem HasInvPowAsymptotic.smul {p : ℕ → ℝ} {r : ℤ} {c : ℕ → ℝ}
    (hp : HasInvPowAsymptotic p r c) (a : ℝ) : HasInvPowAsymptotic (a • p) r (a • c) := fun N ↦ by
  refine ((hp N).const_mul_left a).congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]

/-- Negation preserves `HasInvPowAsymptotic`. -/
theorem HasInvPowAsymptotic.neg {p : ℕ → ℝ} {r : ℤ} {c : ℕ → ℝ}
    (hp : HasInvPowAsymptotic p r c) : HasInvPowAsymptotic (-p) r (-c) := by
  simpa [neg_one_smul] using hp.smul (-1)

/-- Addition of sequences with a common exponent `r` preserves `HasInvPowAsymptotic`. -/
theorem HasInvPowAsymptotic.add {p₁ p₂ : ℕ → ℝ} {r : ℤ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : HasInvPowAsymptotic p₁ r c₁) (h₂ : HasInvPowAsymptotic p₂ r c₂) :
    HasInvPowAsymptotic (p₁ + p₂) r (c₁ + c₂) := fun N ↦ by
  refine ((h₁ N).add (h₂ N)).congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Subtraction of sequences with a common exponent `r` preserves `HasInvPowAsymptotic`. -/
theorem HasInvPowAsymptotic.sub {p₁ p₂ : ℕ → ℝ} {r : ℤ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : HasInvPowAsymptotic p₁ r c₁) (h₂ : HasInvPowAsymptotic p₂ r c₂) :
    HasInvPowAsymptotic (p₁ - p₂) r (c₁ - c₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Any integer power `fun k : ℕ ↦ (k : ℝ) ^ m` admits a Poincaré expansion at order `m`. -/
theorem hasInvPowAsymptotic_zpow (m : ℤ) :
    HasInvPowAsymptotic (fun k : ℕ ↦ (k : ℝ) ^ m) m (fun j ↦ if j = 0 then 1 else 0) := fun N ↦ by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using isBigO_refl (fun k : ℕ ↦ (k : ℝ) ^ m) atTop
  · refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN),
      Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])]; simp

/-- Any constant sequence `fun _ ↦ a` admits a Poincaré expansion at order `0`. -/
theorem hasInvPowAsymptotic_const (a : ℝ) :
    HasInvPowAsymptotic (fun _ ↦ a) 0 (fun j ↦ if j = 0 then a else 0) := by
  convert (hasInvPowAsymptotic_zpow 0).smul a with k j <;> simp

/-- The zero sequence admits a Poincaré expansion at order `0`. -/
theorem hasInvPowAsymptotic_zero : HasInvPowAsymptotic 0 0 0 := by
  convert hasInvPowAsymptotic_const 0 with j; simp

/-- The constant-`1` sequence admits a Poincaré expansion at order `0`. -/
theorem hasInvPowAsymptotic_one : HasInvPowAsymptotic 1 0 (fun j ↦ if j = 0 then 1 else 0) :=
  hasInvPowAsymptotic_const 1

/-- Constant sequences lie in `IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_const (a : ℝ) : IsAsymptoticInvPow (fun _ ↦ a) :=
  ⟨0, _, hasInvPowAsymptotic_const a⟩

/-- The zero sequence lies in `IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_zero : IsAsymptoticInvPow 0 := ⟨0, 0, hasInvPowAsymptotic_zero⟩

/-- The constant-`1` sequence lies in `IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_one : IsAsymptoticInvPow 1 := ⟨0, _, hasInvPowAsymptotic_one⟩

/-- Integer powers `fun k : ℕ ↦ (k : ℝ) ^ m` lie in `IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_zpow (m : ℤ) : IsAsymptoticInvPow (fun k : ℕ ↦ (k : ℝ) ^ m) :=
  ⟨m, _, hasInvPowAsymptotic_zpow m⟩

/-- Natural-number powers `fun k : ℕ ↦ (k : ℝ) ^ m` lie in `IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_natCast_pow (m : ℕ) : IsAsymptoticInvPow (fun k : ℕ ↦ (k : ℝ) ^ m) := by
  simpa only [zpow_natCast] using isAsymptoticInvPow_zpow (m : ℤ)

private lemma sum_range_triangle (f : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (N - m), f m n =
      ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (j + 1), f m (j - m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (N + 1 - m), f m n =
        ∑ m ∈ Finset.range N, (∑ n ∈ Finset.range (N - m), f m n + f m (N - m)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [show N + 1 - m = (N - m) + 1 by have := Finset.mem_range.mp hm; omega,
          Finset.sum_range_succ]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.sum_range_one, hsplit,
      Finset.sum_add_distrib, ih,
      Finset.sum_range_succ (fun j ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m)) N,
      Finset.sum_range_succ (fun m ↦ f m (N - m)) N, Nat.sub_self]; ring

/-- Multiplication of Poincaré expansions adds exponents and Cauchy-convolves coefficients. -/
theorem HasInvPowAsymptotic.mul {p₁ p₂ : ℕ → ℝ} {r₁ r₂ : ℤ} {c₁ c₂ : ℕ → ℝ}
    (h₁ : HasInvPowAsymptotic p₁ r₁ c₁) (h₂ : HasInvPowAsymptotic p₂ r₂ c₂) :
    HasInvPowAsymptotic (p₁ * p₂) (r₁ + r₂)
      (fun j ↦ ∑ m ∈ Finset.range (j + 1), c₁ m * c₂ (j - m)) := fun N ↦ by
  let P₁ : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.range N, c₁ m * (k : ℝ) ^ (r₁ - (m : ℤ))
  let P₂ : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range N, c₂ n * (k : ℝ) ^ (r₂ - (n : ℤ))
  have hP₁ : P₁ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ r₁) :=
    IsBigO.fun_sum fun m _ ↦ (isBigO_zpow_of_le _ r₁ (by omega)).const_mul_left _
  have hpow : ∀ (a b : ℤ), (fun k : ℕ ↦ (k : ℝ) ^ a * (k : ℝ) ^ b) =ᶠ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (a + b)) := fun a b ↦ by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (zpow_add₀ (by positivity : (k : ℝ) ≠ 0) a b).symm
  have hP₁R₂ : (fun k ↦ P₁ k * (p₂ k - P₂ k)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (r₁ + r₂ - (N : ℤ))) :=
    (hP₁.mul (h₂ N)).congr' EventuallyEq.rfl
      (by simpa [add_sub_assoc] using hpow r₁ (r₂ - (N : ℤ)))
  have hR₁p₂ : (fun k ↦ (p₁ k - P₁ k) * p₂ k) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (r₁ + r₂ - (N : ℤ))) :=
    ((h₁ N).mul (by simpa using h₂ 0 : p₂ =O[atTop] _)).congr' EventuallyEq.rfl
      (by simpa [show r₁ - (N : ℤ) + r₂ = r₁ + r₂ - (N : ℤ) by omega] using hpow (r₁ - (N : ℤ)) r₂)
  have htail : (fun k : ℕ ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico (N - m) N,
      (c₁ m * c₂ n) * (k : ℝ) ^ (r₁ + r₂ - ((m + n : ℕ) : ℤ))) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (r₁ + r₂ - (N : ℤ))) :=
    IsBigO.fun_sum fun m _ ↦ IsBigO.fun_sum fun n hn ↦
      (isBigO_zpow_of_le _ _ (by have := (Finset.mem_Ico.mp hn).1; omega)).const_mul_left _
  have htrunc : (fun k : ℕ ↦ P₁ k * P₂ k - ∑ j ∈ Finset.range N,
        (∑ m ∈ Finset.range (j + 1), c₁ m * c₂ (j - m)) * (k : ℝ) ^ (r₁ + r₂ - (j : ℤ)))
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r₁ + r₂ - (N : ℤ))) := by
    refine htail.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hsplit : P₁ k * P₂ k = ∑ m ∈ Finset.range N, (∑ n ∈ Finset.range (N - m),
          (c₁ m * c₂ n) * (k : ℝ) ^ (r₁ + r₂ - ((m + n : ℕ) : ℤ)) +
          ∑ n ∈ Finset.Ico (N - m) N, (c₁ m * c₂ n) * (k : ℝ) ^ (r₁ + r₂ - ((m + n : ℕ) : ℤ))) := by
      dsimp only [P₁, P₂]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le N m)]
      have hterm : ∀ n, c₁ m * (k : ℝ) ^ (r₁ - (m : ℤ)) * (c₂ n * (k : ℝ) ^ (r₂ - (n : ℤ))) =
          c₁ m * c₂ n * (k : ℝ) ^ (r₁ + r₂ - ((m + n : ℕ) : ℤ)) := fun n ↦ by
        rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity : (k : ℝ) ≠ 0),
          show r₁ - (m : ℤ) + (r₂ - (n : ℤ)) = r₁ + r₂ - ((m + n : ℕ) : ℤ) by push_cast; ring]
      simp_rw [hterm]
    rw [hsplit, Finset.sum_add_distrib, sum_range_triangle]
    have hdiag : ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (j + 1),
        (c₁ m * c₂ (j - m)) * (k : ℝ) ^ (r₁ + r₂ - ((m + (j - m) : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range N,
          (∑ m ∈ Finset.range (j + 1), c₁ m * c₂ (j - m)) * (k : ℝ) ^ (r₁ + r₂ - (j : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    rw [hdiag, add_sub_cancel_left]
  exact ((htrunc.add hP₁R₂).add hR₁p₂).congr'
    (Eventually.of_forall fun k ↦ by simp only [Pi.mul_apply]; ring) EventuallyEq.rfl

/-- Scalar multiplication preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.smul {p : ℕ → ℝ} (hp : IsAsymptoticInvPow p) (a : ℝ) :
    IsAsymptoticInvPow (a • p) := let ⟨_, _, h⟩ := hp; ⟨_, _, h.smul a⟩

/-- Negation preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.neg {p : ℕ → ℝ} (hp : IsAsymptoticInvPow p) :
    IsAsymptoticInvPow (-p) := let ⟨_, _, h⟩ := hp; ⟨_, _, h.neg⟩

/-- Addition preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.add {p₁ p₂ : ℕ → ℝ} (h₁ : IsAsymptoticInvPow p₁)
    (h₂ : IsAsymptoticInvPow p₂) : IsAsymptoticInvPow (p₁ + p₂) := by
  rcases h₁ with ⟨r₁, _, hc₁⟩; rcases h₂ with ⟨r₂, _, hc₂⟩
  exact ⟨max r₁ r₂, _, (hc₁.shift_le (le_max_left r₁ r₂)).add (hc₂.shift_le (le_max_right r₁ r₂))⟩

/-- Subtraction preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.sub {p₁ p₂ : ℕ → ℝ} (h₁ : IsAsymptoticInvPow p₁)
    (h₂ : IsAsymptoticInvPow p₂) : IsAsymptoticInvPow (p₁ - p₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Multiplication preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.mul {p₁ p₂ : ℕ → ℝ} (h₁ : IsAsymptoticInvPow p₁)
    (h₂ : IsAsymptoticInvPow p₂) : IsAsymptoticInvPow (p₁ * p₂) :=
  let ⟨r₁, _, hc₁⟩ := h₁; let ⟨r₂, _, hc₂⟩ := h₂; ⟨r₁ + r₂, _, hc₁.mul hc₂⟩

/-- The `ℝ`-subalgebra of `ℕ → ℝ` consisting of sequences admitting Poincaré inverse-power
asymptotic expansions. -/
noncomputable def asymptoticInvPowSubalgebra : Subalgebra ℝ (ℕ → ℝ) where
  carrier := {p | IsAsymptoticInvPow p}
  mul_mem' := fun hp hq ↦ hp.mul hq
  one_mem' := isAsymptoticInvPow_one
  add_mem' := fun hp hq ↦ hp.add hq
  zero_mem' := isAsymptoticInvPow_zero
  algebraMap_mem' a := isAsymptoticInvPow_const a

/-- Membership characterization for `AsymptoticRecurrence.asymptoticInvPowSubalgebra`. -/
@[simp]
theorem mem_asymptoticInvPowSubalgebra_iff (p : ℕ → ℝ) :
    p ∈ asymptoticInvPowSubalgebra ↔ IsAsymptoticInvPow p := Iff.rfl

/-- Formal reciprocal coefficient sequence for a Poincaré asymptotic expansion with `c 0 ≠ 0`. -/
noncomputable def invAsympCoeff (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => (c 0)⁻¹
  | n + 1 => -(c 0)⁻¹ * ∑ j : Fin (n + 1), invAsympCoeff c j.val * c (n + 1 - j.val)
termination_by n => n
decreasing_by exact j.isLt

private lemma sum_invAsympCoeff_mul (c : ℕ → ℝ) (hc0 : c 0 ≠ 0) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), invAsympCoeff c j * c (m - j)) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => rw [Finset.sum_range_one, Nat.sub_zero, invAsympCoeff, inv_mul_cancel₀ hc0]; simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.sub_self, invAsympCoeff,
      Fin.sum_univ_eq_sum_range (fun j ↦ invAsympCoeff c j * c (n + 1 - j))]
    rw [neg_mul, neg_mul, mul_right_comm, inv_mul_cancel₀ hc0, one_mul, add_neg_cancel]

private lemma hasInvPowAsymptotic_truncSum (d : ℕ → ℝ) (N : ℕ) :
    HasInvPowAsymptotic (fun k : ℕ ↦ ∑ j ∈ Finset.range N, d j * (k : ℝ) ^ (-(j : ℤ))) 0
      (fun j ↦ if j < N then d j else 0) := fun M ↦ by
  rcases le_or_gt M N with hMN | hNM
  · refine (IsBigO.fun_sum fun j (hj : j ∈ Finset.Ico M N) ↦
      (isBigO_zpow_of_le (-(j : ℤ)) ((0 : ℤ) - (M : ℤ))
        (by have := (Finset.mem_Ico.mp hj).1; omega)).const_mul_left (d j)).congr'
      (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    dsimp only
    have h1 : ∑ j ∈ Finset.range M,
        (if j < N then d j else 0) * (k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) =
        ∑ j ∈ Finset.range M, d j * (k : ℝ) ^ (-(j : ℤ)) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [lt_of_lt_of_le (Finset.mem_range.mp hj) hMN]
    rw [h1, ← Finset.sum_range_add_sum_Ico (fun j ↦ d j * (k : ℝ) ^ (-(j : ℤ))) hMN]; ring
  · refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    dsimp only
    have h1 : ∑ j ∈ Finset.range M,
        (if j < N then d j else 0) * (k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) =
        ∑ j ∈ Finset.range N, d j * (k : ℝ) ^ (-(j : ℤ)) := by
      have htail : ∑ j ∈ Finset.Ico N M,
          (if j < N then d j else 0) * (k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp only [show ¬(j < N) by have := (Finset.mem_Ico.mp hj).1; omega, ↓reduceIte, zero_mul]
      rw [← Finset.sum_range_add_sum_Ico _ hNM.le, htail, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.mem_range.mp hj, ↓reduceIte, zero_sub]
    rw [h1, sub_self]

/-- Reciprocal of a sequence with `HasInvPowAsymptotic p r c` and `c 0 ≠ 0`. -/
theorem HasInvPowAsymptotic.inv {p : ℕ → ℝ} {r : ℤ} {c : ℕ → ℝ}
    (hp : HasInvPowAsymptotic p r c) (hc0 : c 0 ≠ 0) :
    HasInvPowAsymptotic p⁻¹ (-r) (invAsympCoeff c) := by
  let q : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-r) * p k
  have hq : HasInvPowAsymptotic q 0 c := by
    have h := hasInvPowAsymptotic_zpow_mul (-r) hp; rwa [neg_add_cancel] at h
  have hq_tendsto : Tendsto q atTop (𝓝 (c 0)) := by
    have hq1 := hq 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_sub, neg_zero,
      zpow_zero, mul_one, Nat.cast_one] at hq1
    simpa only [zero_add, sub_add_cancel] using
      (hq1.trans_tendsto tendsto_zpow_neg_one_zero).add_const (c 0)
  have hq_inv_bound : q⁻¹ =O[atTop] (1 : ℕ → ℝ) := by
    refine IsBigO.of_bound (2 * |c 0|⁻¹) ?_
    filter_upwards [hq_tendsto.eventually
      (Metric.ball_mem_nhds (c 0) (by positivity : 0 < |c 0| / 2))] with k hk
    have hball : |c 0 - q k| < |c 0| / 2 := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using Metric.mem_ball.mp hk
    have hhalf : |c 0| / 2 ≤ |q k| := by linarith [abs_sub_abs_le_abs_sub (c 0) (q k)]
    simp only [Pi.inv_apply, Real.norm_eq_abs, Pi.one_apply, abs_one, mul_one, abs_inv]
    rw [inv_le_iff_one_le_mul₀' (lt_of_lt_of_le (by positivity) hhalf)]
    calc (1 : ℝ) = 2 * |c 0|⁻¹ * (|c 0| / 2) := by field_simp [hc0]
      _ ≤ 2 * |c 0|⁻¹ * |q k| := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = |q k| * (2 * |c 0|⁻¹) := mul_comm _ _
  have hqinv : HasInvPowAsymptotic q⁻¹ 0 (invAsympCoeff c) := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact hq_inv_bound.congr' (Eventually.of_forall fun _ ↦ by simp)
        (Eventually.of_forall fun _ ↦ by simp)
    · let D : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range N, invAsympCoeff c j * (k : ℝ) ^ (-(j : ℤ))
      have hmul := (hq.mul (hasInvPowAsymptotic_truncSum (invAsympCoeff c) N)) N
      have hconv : (fun k : ℕ ↦ ∑ j ∈ Finset.range N,
          (∑ m ∈ Finset.range (j + 1),
            c m * (if j - m < N then invAsympCoeff c (j - m) else 0)) *
            (k : ℝ) ^ ((0 : ℤ) + 0 - (j : ℤ))) =ᶠ[atTop] 1 := by
        filter_upwards [eventually_ge_atTop 1] with k _
        have hid : ∑ j ∈ Finset.range N,
            (∑ m ∈ Finset.range (j + 1),
              c m * (if j - m < N then invAsympCoeff c (j - m) else 0)) *
              (k : ℝ) ^ ((0 : ℤ) + 0 - (j : ℤ)) =
            ∑ j ∈ Finset.range N, (if j = 0 then (1 : ℝ) else 0) * (k : ℝ) ^ (-(j : ℤ)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjN : j < N := Finset.mem_range.mp hj
            have hinner : (∑ m ∈ Finset.range (j + 1),
                c m * (if j - m < N then invAsympCoeff c (j - m) else 0)) =
                ∑ l ∈ Finset.range (j + 1), invAsympCoeff c l * c (j - l) := by
              rw [← Finset.sum_range_reflect (fun l ↦ invAsympCoeff c l * c (j - l)) (j + 1)]
              exact Finset.sum_congr rfl fun m hm ↦ by
                have hmle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                simp only [Nat.add_sub_cancel, show j - m < N by omega, ↓reduceIte, mul_comm,
                  Nat.sub_sub_self hmle]
            rw [hinner, sum_invAsympCoeff_mul c hc0 j]; simp
        rw [hid, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN),
          Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])]; simp
      have hmul1 : (fun k : ℕ ↦ q k * D k - 1) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ ((0 : ℤ) - (N : ℤ))) :=
        hmul.congr' (hconv.mono fun k hk ↦ by simp only [Pi.mul_apply] at hk ⊢; rw [hk]; rfl)
          (Eventually.of_forall fun k ↦ by congr 1)
      refine ((hq_inv_bound.mul hmul1).neg_left).congr' ?_ (Eventually.of_forall fun k ↦ by simp)
      filter_upwards [hq_tendsto.eventually_ne hc0] with k hqk
      simp only [Pi.inv_apply, D, zero_sub]; field_simp [hqk]; ring
  intro N
  refine (hasInvPowAsymptotic_zpow_mul (-r) hqinv N).congr' ?_
    (Eventually.of_forall fun k ↦ by rw [add_zero])
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Pi.inv_apply, q, mul_inv, zpow_neg, inv_inv, add_zero]
  rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero r (by positivity : (k : ℝ) ≠ 0)), one_mul]

/-- Any `IsAsymptoticInvPow` sequence converging to a nonzero limit `L ≠ 0` has an
`IsAsymptoticInvPow` reciprocal `p⁻¹`. -/
theorem IsAsymptoticInvPow.inv_of_tendsto_ne_zero {p : ℕ → ℝ} {L : ℝ}
    (hp : IsAsymptoticInvPow p) (hL : Tendsto p Filter.atTop (𝓝 L)) (hL0 : L ≠ 0) :
    IsAsymptoticInvPow p⁻¹ := by
  rcases hp with ⟨r, c, hc⟩
  have hr : 0 ≤ r := by
    by_contra hrn
    exact hL0 (tendsto_nhds_unique hL ((by simpa using hc 0 : p =O[atTop] _).trans_tendsto
      (tendsto_zpow_neg_zero (not_le.mp hrn))))
  let m : ℕ := r.toNat
  have hm : (m : ℤ) = r := Int.toNat_of_nonneg hr
  have hczero : ∀ j < m, c j = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm
      have hpre : ∀ k : ℕ, ∑ i ∈ Finset.range (j + 1), c i * (k : ℝ) ^ (r - (i : ℤ)) =
          c j * (k : ℝ) ^ (r - (j : ℤ)) := fun k ↦ by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
          have hij := Finset.mem_range.mp hi; rw [ih i hij (hij.trans hjm), zero_mul]), zero_add]
      have hc1 : (fun k : ℕ ↦ p k - c j * (k : ℝ) ^ (r - (j : ℤ))) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (r - ((j + 1 : ℕ) : ℤ))) :=
        (hc (j + 1)).congr'
          (Eventually.of_forall fun k ↦ by dsimp only; rw [hpre k]) EventuallyEq.rfl
      have hdiv : (fun k : ℕ ↦ p k * (k : ℝ) ^ (-(r - (j : ℤ))) - c j) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℤ)) := by
        refine (isBigO_zpow_mul (-(r - (j : ℤ))) hc1).congr' ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with k hk
          rw [mul_sub, mul_left_comm, ← zpow_add₀ (by positivity : (k : ℝ) ≠ 0), neg_add_cancel,
            zpow_zero, mul_one]; ring
        · filter_upwards with k
          rw [show -(r - (j : ℤ)) + (r - ((j + 1 : ℕ) : ℤ)) = (-1 : ℤ) by push_cast; ring]
      linarith [tendsto_nhds_unique (hdiv.trans_tendsto tendsto_zpow_neg_one_zero)
        ((hL.mul (tendsto_zpow_neg_zero (by omega))).sub_const (c j))]
  have hc0 : HasInvPowAsymptotic p 0 (fun n ↦ c (m + n)) := fun N ↦
    (hc (m + N)).congr' (Eventually.of_forall fun k ↦ by
      dsimp only; congr 1
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun j hj ↦ by
        rw [hczero j (Finset.mem_range.mp hj), zero_mul]), zero_add]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [show r - ((m + n : ℕ) : ℤ) = (0 : ℤ) - (n : ℤ) by push_cast; omega])
      (Eventually.of_forall fun k ↦ by rw [show r - ((m + N : ℕ) : ℤ) = (0 : ℤ) - (N : ℤ) by
        push_cast; omega])
  have hc00 : c (m + 0) = L := by
    have h1 := hc0 1
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.cast_zero, zero_sub,
      neg_zero, zpow_zero, mul_one, Nat.cast_one] at h1
    have hlim : Tendsto p atTop (𝓝 (c (m + 0))) := by
      simpa only [zero_add, add_zero, sub_add_cancel] using
        (h1.trans_tendsto tendsto_zpow_neg_one_zero).add_const (c (m + 0))
    exact (tendsto_nhds_unique hL hlim).symm
  exact ⟨0, _, hc0.inv (hc00.symm ▸ hL0)⟩

/-! ### 2. Smooth and analytic composition criteria and concrete expansions -/

private lemma taylorWithinEval_eq_sum_iteratedDeriv {f : ℝ → ℝ} (N : ℕ) {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ)) (hs_uniq : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ N f s) (x : ℝ) :
    taylorWithinEval f N s 0 x =
      ∑ j ∈ Finset.range (N + 1), ((j ! : ℝ)⁻¹ * iteratedDeriv j f 0) * x ^ j := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcf : ContDiffAt ℝ j f 0 := (hf.contDiffAt hs).of_le
    (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  simp only [sub_zero, smul_eq_mul,
    iteratedDerivWithin_eq_iteratedDeriv hs_uniq hcf (mem_of_mem_nhds hs)]; ring

/-- Smooth composition criterion: if `f : ℝ → ℝ` is $C^\infty$ at `0`, then
`fun k : ℕ ↦ f ((k : ℝ)⁻¹)` admits an order-`0` Poincaré expansion with Taylor coefficients. -/
theorem hasInvPowAsymptotic_comp_inv_of_contDiffAt {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0) :
    HasInvPowAsymptotic (fun k : ℕ ↦ f ((k : ℝ)⁻¹)) 0
      (fun j ↦ (j ! : ℝ)⁻¹ * iteratedDeriv j f 0) := fun N ↦ by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn (WithTop.coe_le_coe.mpr le_top)
    fun h ↦ absurd (WithTop.coe_inj.mp h) WithTop.coe_ne_top
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let s : Set ℝ := Metric.ball 0 δ
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
  have hfs : ContDiffOn ℝ N f s := hu_cd.mono hball
  have hlo : (fun x : ℝ ↦ f x - taylorWithinEval f N s 0 x) =o[𝓝[s] 0] (fun x : ℝ ↦ x ^ N) := by
    simpa only [sub_zero] using taylor_isLittleO (convex_ball 0 δ) (Metric.mem_ball_self hδ_pos) hfs
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[s] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_natCast_zero, tendsto_inv_natCast_zero.eventually hs_nhds⟩
  have hcomp : (fun k : ℕ ↦ f ((k : ℝ)⁻¹) - taylorWithinEval f N s 0 ((k : ℝ)⁻¹)) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ N) := (hlo.comp_tendsto htend).isBigO
  have hlast : (fun k : ℕ ↦ ((N ! : ℝ)⁻¹ * iteratedDeriv N f 0) * ((k : ℝ)⁻¹) ^ N) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ N) :=
    (isBigO_refl (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ N) atTop).const_mul_left _
  refine (hcomp.add hlast).congr' ?_ (Eventually.of_forall fun k ↦ by
    dsimp only; rw [inv_pow, ← zpow_natCast, ← zpow_neg, zero_sub])
  filter_upwards [eventually_ge_atTop 1] with k _
  rw [taylorWithinEval_eq_sum_iteratedDeriv N hs_nhds Metric.isOpen_ball.uniqueDiffOn hfs,
    Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range N, ((j ! : ℝ)⁻¹ * iteratedDeriv j f 0) * ((k : ℝ)⁻¹) ^ j =
      ∑ j ∈ Finset.range N, ((j ! : ℝ)⁻¹ * iteratedDeriv j f 0) * (k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, ← zpow_natCast, ← zpow_neg, zero_sub]
  rw [← hsum]; ring

/-- Smooth composition criterion for `IsAsymptoticInvPow` under `C^∞` regularity at `0`. -/
theorem isAsymptoticInvPow_comp_inv_of_contDiffAt {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0) :
    IsAsymptoticInvPow (fun k : ℕ ↦ f ((k : ℝ)⁻¹)) :=
  ⟨0, _, hasInvPowAsymptotic_comp_inv_of_contDiffAt hf⟩

/-- Smooth composition criterion for `IsAsymptoticInvPow` under `ContDiffAt ℝ ⊤ f 0`. -/
theorem isAsymptoticInvPow_comp_inv_of_contDiffAt_top {f : ℝ → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    IsAsymptoticInvPow (fun k : ℕ ↦ f ((k : ℝ)⁻¹)) :=
  isAsymptoticInvPow_comp_inv_of_contDiffAt (hf.of_le le_top)

/-- Analytic composition criterion for `IsAsymptoticInvPow` under `AnalyticAt ℝ f 0`. -/
theorem isAsymptoticInvPow_comp_inv_of_analyticAt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    IsAsymptoticInvPow (fun k : ℕ ↦ f ((k : ℝ)⁻¹)) :=
  isAsymptoticInvPow_comp_inv_of_contDiffAt hf.contDiffAt

private lemma isBigO_zpow_offset (f : ℕ → ℕ) (δ m : ℤ)
    (hf_eq : ∀ᶠ k in Filter.atTop, (f k : ℤ) = (k : ℤ) + δ) :
    (fun k : ℕ ↦ ((f k : ℝ)) ^ m) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ m) := by
  refine IsBigO.of_bound (max (2 ^ (-m)) (2 ^ m)) ?_
  filter_upwards [hf_eq, eventually_ge_atTop (max 2 (2 * δ.natAbs))] with k hfk hk
  have hd : 2 * δ.natAbs ≤ k := le_trans (le_max_right _ _) hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by have : 2 ≤ k := le_trans (le_max_left _ _) hk; positivity
  have hfk_eq : (f k : ℝ) = (k : ℝ) + (δ : ℝ) := by exact_mod_cast hfk
  have hfk_pos : (0 : ℝ) < (f k : ℝ) := by exact_mod_cast (hfk.symm ▸ (by omega : (0 : ℤ) < k + δ))
  have hlo : 2⁻¹ * (k : ℝ) ≤ (f k : ℝ) := by
    have : -(k : ℝ) ≤ 2 * (δ : ℝ) := by exact_mod_cast (by omega : -((k : ℤ)) ≤ 2 * δ)
    rw [hfk_eq]; linarith
  have hhi : (f k : ℝ) ≤ 2 * (k : ℝ) := by
    have : (δ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : δ ≤ (k : ℤ))
    rw [hfk_eq]; linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hfk_pos.le _),
    abs_of_nonneg (zpow_nonneg hk0.le _)]
  rcases le_total m 0 with hm | hm
  · have hinv : (f k : ℝ) ^ m ≤ (2⁻¹ * (k : ℝ)) ^ m := by
      simpa only [zpow_neg, inv_inv] using inv_anti₀ (zpow_pos (by positivity) (-m))
        (zpow_le_zpow_left₀ (neg_nonneg.mpr hm) (by positivity) hlo)
    calc (f k : ℝ) ^ m ≤ (2⁻¹ * (k : ℝ)) ^ m := hinv
      _ = 2 ^ (-m) * (k : ℝ) ^ m := by rw [mul_zpow, inv_zpow, zpow_neg]
      _ ≤ max (2 ^ (-m)) (2 ^ m) * (k : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hk0.le _)
  · calc (f k : ℝ) ^ m ≤ (2 * (k : ℝ)) ^ m := zpow_le_zpow_left₀ hm hfk_pos.le hhi
      _ = 2 ^ m * (k : ℝ) ^ m := by rw [mul_zpow]
      _ ≤ max (2 ^ (-m)) (2 ^ m) * (k : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hk0.le _)

private lemma isAsymptoticInvPow_comp_offset {p : ℕ → ℝ} (hp : IsAsymptoticInvPow p)
    (f : ℕ → ℕ) (δ : ℤ) (hf_top : Tendsto f Filter.atTop Filter.atTop)
    (hf_eq : ∀ᶠ k in Filter.atTop, (f k : ℤ) = (k : ℤ) + δ) :
    IsAsymptoticInvPow (p ∘ f) := by
  rcases hp with ⟨r, c, hc⟩
  let g : ℤ → ℝ → ℝ := fun m u ↦ (1 + (δ : ℝ) * u) ^ m
  let b : ℕ → ℕ → ℝ := fun j l ↦ (l ! : ℝ)⁻¹ * iteratedDeriv l (g (r - (j : ℤ))) 0
  have hb : ∀ j : ℕ, HasInvPowAsymptotic (fun k : ℕ ↦ g (r - (j : ℤ)) ((k : ℝ)⁻¹)) 0 (b j) :=
    fun j ↦ hasInvPowAsymptotic_comp_inv_of_contDiffAt
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).zpow (by norm_num)).contDiffAt)
  let c' : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), c j * b j (m - j)
  refine ⟨r, c', fun N ↦ ?_⟩
  have h1 := ((hc N).comp_tendsto hf_top).trans (isBigO_zpow_offset f δ (r - (N : ℤ)) hf_eq)
  have hterm : ∀ j ∈ Finset.range N,
      (fun k : ℕ ↦ ((f k : ℝ)) ^ (r - (j : ℤ)) -
        ∑ l ∈ Finset.range (N - j), b j l * (k : ℝ) ^ (r - (j : ℤ) - (l : ℤ)))
        =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ))) := fun j hj ↦ by
    have hjN : j < N := Finset.mem_range.mp hj
    refine (isBigO_zpow_mul (r - (j : ℤ)) (hb j (N - j))).congr' ?_
      (Eventually.of_forall fun k ↦ by
        rw [show r - (j : ℤ) + (0 - ((N - j : ℕ) : ℤ)) = r - (N : ℤ) by omega])
    filter_upwards [hf_eq, eventually_ge_atTop (max 1 (2 * δ.natAbs + 1))] with k hfk hk
    have hk0 : (k : ℝ) ≠ 0 := by have : 1 ≤ k := le_trans (le_max_left _ _) hk; positivity
    have hfk_mul : ((f k : ℝ)) ^ (r - (j : ℤ)) =
        (k : ℝ) ^ (r - (j : ℤ)) * g (r - (j : ℤ)) ((k : ℝ)⁻¹) := by
      simp only [g, ← mul_zpow]; congr 1
      rw [show (f k : ℝ) = (k : ℝ) + (δ : ℝ) by exact_mod_cast hfk]; field_simp [hk0]
    rw [hfk_mul, mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [mul_left_comm, ← zpow_add₀ hk0,
        show r - (j : ℤ) + (0 - (l : ℤ)) = r - (j : ℤ) - (l : ℤ) by ring]
  have h2 : (fun k : ℕ ↦ ∑ j ∈ Finset.range N, c j * ((f k : ℝ)) ^ (r - (j : ℤ)) -
      ∑ m ∈ Finset.range N, c' m * (k : ℝ) ^ (r - (m : ℤ)))
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ))) := by
    refine (IsBigO.fun_sum fun j hj ↦ (hterm j hj).const_mul_left (c j)).congr'
      (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hreidx : ∑ j ∈ Finset.range N, c j *
        ∑ l ∈ Finset.range (N - j), b j l * (k : ℝ) ^ (r - (j : ℤ) - (l : ℤ)) =
        ∑ m ∈ Finset.range N, c' m * (k : ℝ) ^ (r - (m : ℤ)) := by
      have htri := sum_range_triangle
        (fun j l ↦ c j * b j l * (k : ℝ) ^ (r - ((j + l : ℕ) : ℤ))) N
      have hL : ∑ j ∈ Finset.range N, c j *
          ∑ l ∈ Finset.range (N - j), b j l * (k : ℝ) ^ (r - (j : ℤ) - (l : ℤ)) =
          ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (N - j),
            c j * b j l * (k : ℝ) ^ (r - ((j + l : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [show r - (j : ℤ) - (l : ℤ) = r - ((j + l : ℕ) : ℤ) by push_cast; ring]; ring
      have hR : ∑ m ∈ Finset.range N, c' m * (k : ℝ) ^ (r - (m : ℤ)) =
          ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
            c j * b j (m - j) * (k : ℝ) ^ (r - ((j + (m - j) : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          simp only [c', Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hL, htri, ← hR]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hreidx]
  exact (h1.add h2).congr'
    (Eventually.of_forall fun k ↦ by dsimp [Function.comp]; ring) EventuallyEq.rfl

/-- Forward shift `fun k ↦ p (k + s)` preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.shift {p : ℕ → ℝ} (hp : IsAsymptoticInvPow p) (s : ℕ) :
    IsAsymptoticInvPow (fun k ↦ p (k + s)) :=
  isAsymptoticInvPow_comp_offset hp (fun k ↦ k + s) s (tendsto_add_atTop_nat s)
    (Eventually.of_forall fun k ↦ by push_cast; rfl)

/-- Backward one-step shift `fun k ↦ p (k - 1)` preserves `IsAsymptoticInvPow`. -/
theorem IsAsymptoticInvPow.pred {p : ℕ → ℝ} (hp : IsAsymptoticInvPow p) :
    IsAsymptoticInvPow (fun k ↦ p (k - 1)) :=
  isAsymptoticInvPow_comp_offset hp (fun k ↦ k - 1) (-1) (tendsto_sub_atTop_nat 1)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; omega)

private lemma isAsymptoticInvPow_one_sub_inv_rpow (α : ℝ) :
    IsAsymptoticInvPow (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 1)) ^ α) := by
  let f : ℝ → ℝ := fun u ↦ (1 + u) ^ (-α)
  have hf_eq : f =ᶠ[𝓝 0] (fun u : ℝ ↦ Real.exp (Real.log (1 + u) * (-α))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    simp only [f, Real.rpow_def_of_pos (by linarith [(abs_lt.mp hu).1] : 0 < 1 + u)]
  have hf_an : AnalyticAt ℝ f 0 :=
    ((((analyticAt_const.add analyticAt_id).log (by norm_num)).mul
      analyticAt_const).rexp').congr hf_eq.symm
  refine (isAsymptoticInvPow_comp_inv_of_analyticAt hf_an).congr ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : 1 - 1 / ((k : ℝ) + 1) = (1 + (k : ℝ)⁻¹)⁻¹ := by field_simp [hk0.ne']; ring
  rw [h1, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-- The sequence `fun k : ℕ ↦ Real.exp c * (1 - 1 / ((k : ℝ) + 1)) ^ α` satisfies
`IsAsymptoticInvPow` for all `c α : ℝ`. -/
theorem isAsymptoticInvPow_exp_mul_one_sub_inv_rpow (c α : ℝ) :
    IsAsymptoticInvPow (fun k : ℕ ↦ Real.exp c * (1 - 1 / ((k : ℝ) + 1)) ^ α) :=
  ((isAsymptoticInvPow_one_sub_inv_rpow α).smul (Real.exp c)).congr
    (Eventually.of_forall fun _ ↦ by rw [Pi.smul_apply, smul_eq_mul])

end AsymptoticRecurrence

end
