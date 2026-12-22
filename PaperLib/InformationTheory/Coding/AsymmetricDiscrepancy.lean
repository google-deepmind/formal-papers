module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Asymmetric Channel Discrepancy and Maximum-Likelihood Decoding

This module develops the metric-like discrepancy theory for the Binary Asymmetric Channel (BAC)
with crossover probabilities $p = \mathbb{P}(Y = 1 \mid X = 0)$ and
$q = \mathbb{P}(Y = 0 \mid X = 1)$ following Cotardo and Ravagnani
(*IEEE Trans. on Inf. Theory*, 68(5), 2941–2950, 2022) and Firer and Walker
(*IEEE Trans. on Inf. Theory*, 62(3), 1150–1156, 2015):

1. **Binary mismatch counts (`InformationTheory.bacMismatchCount`)**: for binary words
   $y, x \in \mathbb{F}_2^\iota$ and bits $a, b \in \mathbb{F}_2$, `bacMismatchCount a b y x`
   counts the coordinates $i \in \iota$ with $y_i = a$ and $x_i = b$, accompanied by its
   symmetry, coordinate-sum identities relating the four counts to $\lvert\iota\rvert$, Hamming
   weights, and Hamming distance, coordinate-wise triangle inequalities, and the weight-difference
   bound `natAbs_hammingNorm_sub_le_hammingDist`.
2. **Discrepancy weight (`InformationTheory.bacDiscrepancyWeight`)**: the logarithmic asymmetry
   factor $w_{p,q} = \log_{q / (1 - p)}(p / (1 - q))$, with its symmetric evaluation $w_{p,p} = 1$,
   positivity for $p, q > 0$ with $p + q < 1$, and the standard channel bounds $w_{p,q} \ge 1$
   (with equality iff $p = q$) when $0 < p \le q$ and $p + q < 1$.
3. **BAC discrepancy (`InformationTheory.bacDiscrepancy`)**: the asymmetric quasi-metric
   $\delta_{p,q}(y, x) = w_{p,q}\,d_{1,0}(y, x) + d_{0,1}(y, x)$, including definiteness, the
   triangle inequality, reduction to Hamming distance when $p = q$, lower bounds in terms of
   Hamming distance and weight differences, constant-weight symmetry, and boundary evaluations at
   $0$ and $1$.
4. **Transition probability and ML equivalence (`InformationTheory.bacTransitionProb`)**: the
   memoryless BAC likelihood $P_{p,q}(y \mid x)$, positivity, normalization to $1$, factorization
   as a $y$-dependent constant times $(q / (1 - p))^{\delta_{p,q}(y, x)}$, and the strict and
   non-strict maximum-likelihood equivalence between maximizing $P_{p,q}(y \mid x)$ and minimizing
   $\delta_{p,q}(y, x)$.
5. **Minimum discrepancy (`Set.bacMinDiscrepancy`)**: the minimum BAC discrepancy of a binary
   code $C \subseteq \mathbb{F}_2^\iota$, non-negativity, attainment for nontrivial codes, Hamming
   minimum-distance comparison, and concrete witnesses on $\mathbb{F}_2^3$.

## Main declarations

* `InformationTheory.bacMismatchCount`, `InformationTheory.bacMismatchCount_def`,
  `InformationTheory.bacMismatchCount_self_of_ne`, `InformationTheory.bacMismatchCount_comm`,
  `InformationTheory.bacMismatchCount_le_card`,
  `InformationTheory.bacMismatchCount_zero_zero_add_zero_one_add_hammingNorm`,
  `InformationTheory.bacMismatchCount_zero_zero_add_zero_one`,
  `InformationTheory.bacMismatchCount_one_zero_add_one_one`,
  `InformationTheory.bacMismatchCount_zero_zero_add_one_zero_add_hammingNorm`,
  `InformationTheory.bacMismatchCount_zero_zero_add_one_zero`,
  `InformationTheory.bacMismatchCount_zero_one_add_one_one`,
  `InformationTheory.bacMismatchCount_sum_eq_card`,
  `InformationTheory.bacMismatchCount_one_zero_add_zero_one`,
  `InformationTheory.bacMismatchCount_zero_zero_add_one_one_add_hammingDist`,
  `InformationTheory.bacMismatchCount_one_zero_add_hammingNorm`,
  `InformationTheory.natAbs_hammingNorm_sub_le_hammingDist`,
  `InformationTheory.bacMismatchCount_one_zero_one_right`,
  `InformationTheory.bacMismatchCount_zero_one_one_right`,
  `InformationTheory.bacMismatchCount_zero_one_zero_right`,
  `InformationTheory.bacMismatchCount_one_zero_zero_right`,
  `InformationTheory.bacMismatchCount_one_zero_triangle`,
  `InformationTheory.bacMismatchCount_zero_one_triangle`,
  `InformationTheory.bacMismatchCount_comp`.
* `InformationTheory.bacDiscrepancyWeight`, `InformationTheory.bacDiscrepancyWeight_def`,
  `InformationTheory.bacDiscrepancyWeight_self`, `InformationTheory.bacDiscrepancyWeight_pos`,
  `InformationTheory.one_le_bacDiscrepancyWeight`,
  `InformationTheory.bacDiscrepancyWeight_eq_one_iff`,
  `InformationTheory.one_lt_bacDiscrepancyWeight_of_lt`,
  `InformationTheory.rpow_bacDiscrepancyWeight`.
* `InformationTheory.bacDiscrepancy`, `InformationTheory.bacDiscrepancy_def`,
  `InformationTheory.bacDiscrepancy_self`, `InformationTheory.bacDiscrepancy_nonneg`,
  `InformationTheory.bacDiscrepancy_eq_zero_iff`, `InformationTheory.bacDiscrepancy_pos_iff`,
  `InformationTheory.bacDiscrepancy_eq_hammingDist`,
  `InformationTheory.hammingDist_le_bacDiscrepancy`,
  `InformationTheory.natAbs_hammingNorm_sub_le_bacDiscrepancy`,
  `InformationTheory.abs_hammingNorm_sub_le_bacDiscrepancy`,
  `InformationTheory.bacDiscrepancy_eq_of_hammingNorm_eq`,
  `InformationTheory.mul_hammingNorm_sub_le_bacDiscrepancy`,
  `InformationTheory.bacDiscrepancy_triangle`,
  `InformationTheory.bacDiscrepancy_one_right`, `InformationTheory.bacDiscrepancy_zero_right`,
  `InformationTheory.bacDiscrepancy_zero_left`, `InformationTheory.bacDiscrepancy_comp`.
* `InformationTheory.bacTransitionProb`, `InformationTheory.bacTransitionProb_def`,
  `InformationTheory.bacTransitionProb_pos`, `InformationTheory.bacTransitionProb_eq_prod`,
  `InformationTheory.sum_bacTransitionProb_eq_one`,
  `InformationTheory.bacTransitionProb_eq_const_mul_rpow`,
  `InformationTheory.bacTransitionProb_le_iff_bacDiscrepancy_le_of_pos`,
  `InformationTheory.bacTransitionProb_lt_iff_bacDiscrepancy_lt_of_pos`,
  `InformationTheory.bacTransitionProb_le_iff_bacDiscrepancy_le`,
  `InformationTheory.bacTransitionProb_lt_iff_bacDiscrepancy_lt`.
* `Set.bacMinDiscrepancy`, `Set.bacMinDiscrepancy_def`,
  `Set.bacMinDiscrepancy_eq_zero_of_subsingleton`, `Set.bacMinDiscrepancy_empty`,
  `Set.bacMinDiscrepancy_singleton`, `Set.bacMinDiscrepancy_nonneg`,
  `Set.bacMinDiscrepancy_le`, `Set.le_bacMinDiscrepancy_of_forall`,
  `Set.le_bacMinDiscrepancy_iff`, `Set.exists_bacDiscrepancy_eq_bacMinDiscrepancy`,
  `Set.bacMinDiscrepancy_pos_iff`, `Set.bacMinDiscrepancy_eq_zero_iff`,
  `Set.hammingMinDist_le_bacMinDiscrepancy`,
  `Set.bacMinDiscrepancy_self_eq_hammingMinDist`,
  `Set.bacMinDiscrepancy_le_of_subset`, `Set.bacMinDiscrepancy_pair`.
* `InformationTheory.bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen`,
  `InformationTheory.bac_ml_reverses_hamming_witness`,
  `InformationTheory.bacDiscrepancy_asymmetry_witness`,
  `InformationTheory.hammingMinDist_lt_bacMinDiscrepancy_witness`,
  `InformationTheory.bacDiscrepancyWeight_lt_one_sharpness_witness`,
  `InformationTheory.bacDiscrepancy_eq_zero_boundary_witness`.

## References

* Allison Beemer, Jessalyn Bolkema, *SASH: Decoding Community Structure in Graphs*,
  arXiv:2507.16583 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Binary mismatch counts and coordinate-sum identities -/

namespace InformationTheory

section MismatchCount

open Finset

variable {ι : Type*} [Fintype ι]

/-- The number of coordinates `i : ι` where `y i = a` and `x i = b`. -/
def bacMismatchCount (a b : ZMod 2) (y x : ι → ZMod 2) : ℕ :=
  #{i | y i = a ∧ x i = b}

/-- Definitional unfolding of `InformationTheory.bacMismatchCount`. -/
theorem bacMismatchCount_def (a b : ZMod 2) (y x : ι → ZMod 2) :
    bacMismatchCount a b y x = #{i | y i = a ∧ x i = b} := by
  rfl

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  match c with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma zmod_two_mismatch_triangle {u v : ZMod 2} (huv : u ≠ v) (a b c : ZMod 2) :
    (if a = u ∧ c = v then 1 else 0) ≤
      (if a = u ∧ b = v then 1 else 0) + (if b = u ∧ c = v then 1 else 0) := by
  by_cases ha : a = u ∧ c = v
  · rcases zmod_two_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one v with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
      simp_all
  · simp [ha]

private lemma card_univ_eq_sum_ones : Fintype.card ι = ∑ _i : ι, (1 : ℕ) := by
  simp

/-- Equal words have zero mismatch count whenever `a ≠ b`. -/
@[simp, grind =]
theorem bacMismatchCount_self_of_ne {a b : ZMod 2} (hab : a ≠ b) (x : ι → ZMod 2) :
    bacMismatchCount a b x x = 0 := by
  rw [bacMismatchCount_def, card_eq_zero, filter_eq_empty_iff]
  intro i _ ⟨ha, hb⟩
  exact hab (ha.symm.trans hb)

/-- Swapping the bit values and the two words leaves `bacMismatchCount` unchanged. -/
theorem bacMismatchCount_comm (a b : ZMod 2) (y x : ι → ZMod 2) :
    bacMismatchCount a b y x = bacMismatchCount b a x y := by
  simp only [bacMismatchCount_def, and_comm]

/-- Every mismatch count is bounded by the total number of coordinates. -/
theorem bacMismatchCount_le_card (a b : ZMod 2) (y x : ι → ZMod 2) :
    bacMismatchCount a b y x ≤ Fintype.card ι :=
  card_le_univ _

/-- Total coordinates equal `d_{0,0}(y, x) + d_{0,1}(y, x) + wt(y)`. -/
theorem bacMismatchCount_zero_zero_add_zero_one_add_hammingNorm (y x : ι → ZMod 2) :
    bacMismatchCount 0 0 y x + bacMismatchCount 0 1 y x + hammingNorm y = Fintype.card ι := by
  simp only [bacMismatchCount_def, hammingNorm, card_filter, ← sum_add_distrib,
    card_univ_eq_sum_ones]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (y i) with hy | hy <;>
    rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    simp [hy, hx]

/-- The `(0, 0)` and `(0, 1)` mismatch counts sum to `Fintype.card ι - hammingNorm y`. -/
theorem bacMismatchCount_zero_zero_add_zero_one (y x : ι → ZMod 2) :
    bacMismatchCount 0 0 y x + bacMismatchCount 0 1 y x = Fintype.card ι - hammingNorm y := by
  have h := bacMismatchCount_zero_zero_add_zero_one_add_hammingNorm y x
  omega

/-- The `(1, 0)` and `(1, 1)` mismatch counts sum to `hammingNorm y`. -/
theorem bacMismatchCount_one_zero_add_one_one (y x : ι → ZMod 2) :
    bacMismatchCount 1 0 y x + bacMismatchCount 1 1 y x = hammingNorm y := by
  simp only [bacMismatchCount_def, hammingNorm, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (y i) with hy | hy <;>
    rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    simp [hy, hx]

/-- Total coordinates equal `d_{0,0}(y, x) + d_{1,0}(y, x) + wt(x)`. -/
theorem bacMismatchCount_zero_zero_add_one_zero_add_hammingNorm (y x : ι → ZMod 2) :
    bacMismatchCount 0 0 y x + bacMismatchCount 1 0 y x + hammingNorm x = Fintype.card ι := by
  rw [bacMismatchCount_comm 0 0, bacMismatchCount_comm 1 0]
  exact bacMismatchCount_zero_zero_add_zero_one_add_hammingNorm x y

/-- The `(0, 0)` and `(1, 0)` mismatch counts sum to `Fintype.card ι - hammingNorm x`. -/
theorem bacMismatchCount_zero_zero_add_one_zero (y x : ι → ZMod 2) :
    bacMismatchCount 0 0 y x + bacMismatchCount 1 0 y x = Fintype.card ι - hammingNorm x := by
  have h := bacMismatchCount_zero_zero_add_one_zero_add_hammingNorm y x
  omega

/-- The `(0, 1)` and `(1, 1)` mismatch counts sum to `hammingNorm x`. -/
theorem bacMismatchCount_zero_one_add_one_one (y x : ι → ZMod 2) :
    bacMismatchCount 0 1 y x + bacMismatchCount 1 1 y x = hammingNorm x := by
  rw [bacMismatchCount_comm 0 1, bacMismatchCount_comm 1 1]
  exact bacMismatchCount_one_zero_add_one_one x y

/-- The four mismatch counts partition the coordinate space `ι`. -/
theorem bacMismatchCount_sum_eq_card (y x : ι → ZMod 2) :
    bacMismatchCount 0 0 y x + bacMismatchCount 0 1 y x +
      bacMismatchCount 1 0 y x + bacMismatchCount 1 1 y x = Fintype.card ι := by
  have h0 := bacMismatchCount_zero_zero_add_zero_one_add_hammingNorm y x
  have h1 := bacMismatchCount_one_zero_add_one_one y x
  omega

/-- The `(1, 0)` and `(0, 1)` mismatch counts sum to the Hamming distance `hammingDist y x`. -/
theorem bacMismatchCount_one_zero_add_zero_one (y x : ι → ZMod 2) :
    bacMismatchCount 1 0 y x + bacMismatchCount 0 1 y x = hammingDist y x := by
  simp only [bacMismatchCount_def, hammingDist, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (y i) with hy | hy <;>
    rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    simp [hy, hx]

/-- Agreement counts `d_{0,0}(y, x) + d_{1,1}(y, x)` plus `hammingDist y x` equal
`Fintype.card ι`. -/
theorem bacMismatchCount_zero_zero_add_one_one_add_hammingDist (y x : ι → ZMod 2) :
    bacMismatchCount 0 0 y x + bacMismatchCount 1 1 y x + hammingDist y x = Fintype.card ι := by
  have hs := bacMismatchCount_sum_eq_card y x
  have hd := bacMismatchCount_one_zero_add_zero_one y x
  omega

/-- The Hamming weight balance identity `d_{1,0}(y, x) + wt(x) = d_{0,1}(y, x) + wt(y)`. -/
theorem bacMismatchCount_one_zero_add_hammingNorm (y x : ι → ZMod 2) :
    bacMismatchCount 1 0 y x + hammingNorm x = bacMismatchCount 0 1 y x + hammingNorm y := by
  have hy := bacMismatchCount_one_zero_add_one_one y x
  have hx := bacMismatchCount_zero_one_add_one_one y x
  omega

/-- The absolute difference of Hamming weights is bounded by the Hamming distance. -/
theorem natAbs_hammingNorm_sub_le_hammingDist (y x : ι → ZMod 2) :
    ((hammingNorm y : ℤ) - (hammingNorm x : ℤ)).natAbs ≤ hammingDist y x := by
  have hb := bacMismatchCount_one_zero_add_hammingNorm y x
  have hd := bacMismatchCount_one_zero_add_zero_one y x
  omega

/-- No coordinate has `x i = 0` when `x = 1`. -/
@[simp]
theorem bacMismatchCount_one_zero_one_right (y : ι → ZMod 2) :
    bacMismatchCount 1 0 y 1 = 0 := by
  rw [bacMismatchCount_def, card_eq_zero, filter_eq_empty_iff]
  intro i _ ⟨_, hx⟩
  exact one_ne_zero (hx.symm.trans rfl).symm

/-- Against the all-ones word, `bacMismatchCount 0 1 y 1` counts the zero coordinates of `y`. -/
@[simp]
theorem bacMismatchCount_zero_one_one_right (y : ι → ZMod 2) :
    bacMismatchCount 0 1 y 1 = Fintype.card ι - hammingNorm y := by
  have h := bacMismatchCount_one_zero_add_hammingNorm y 1
  have hw : hammingNorm (1 : ι → ZMod 2) = Fintype.card ι := by
    simp only [hammingNorm, Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true, filter_true,
      card_univ]
  rw [bacMismatchCount_one_zero_one_right, zero_add, hw] at h
  have hle := hammingNorm_le_card_fintype (x := y)
  omega

/-- No coordinate has `x i = 1` when `x = 0`. -/
@[simp]
theorem bacMismatchCount_zero_one_zero_right (y : ι → ZMod 2) :
    bacMismatchCount 0 1 y 0 = 0 := by
  rw [bacMismatchCount_def, card_eq_zero, filter_eq_empty_iff]
  intro i _ ⟨_, hx⟩
  exact zero_ne_one (hx.symm.trans rfl).symm

/-- Against the zero word, `bacMismatchCount 1 0 y 0` equals `hammingNorm y`. -/
@[simp]
theorem bacMismatchCount_one_zero_zero_right (y : ι → ZMod 2) :
    bacMismatchCount 1 0 y 0 = hammingNorm y := by
  have h := bacMismatchCount_one_zero_add_hammingNorm y 0
  rw [bacMismatchCount_zero_one_zero_right, hammingNorm_zero, add_zero, zero_add] at h
  exact h

/-- The `(1, 0)` mismatch count satisfies the oriented triangle inequality. -/
theorem bacMismatchCount_one_zero_triangle (x y z : ι → ZMod 2) :
    bacMismatchCount 1 0 x z ≤ bacMismatchCount 1 0 x y + bacMismatchCount 1 0 y z := by
  simp only [bacMismatchCount_def, card_filter, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ zmod_two_mismatch_triangle one_ne_zero (x i) (y i) (z i)

/-- The `(0, 1)` mismatch count satisfies the oriented triangle inequality. -/
theorem bacMismatchCount_zero_one_triangle (x y z : ι → ZMod 2) :
    bacMismatchCount 0 1 x z ≤ bacMismatchCount 0 1 x y + bacMismatchCount 0 1 y z := by
  simp only [bacMismatchCount_def, card_filter, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ zmod_two_mismatch_triangle zero_ne_one (x i) (y i) (z i)

/-- Relabeling coordinates along a finite equivalence preserves mismatch counts. -/
theorem bacMismatchCount_comp {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (a b : ZMod 2) (y x : ι → ZMod 2) :
    bacMismatchCount a b (y ∘ e) (x ∘ e) = bacMismatchCount a b y x := by
  simp only [bacMismatchCount_def, Function.comp_apply]
  exact card_equiv e (by simp)

end MismatchCount

/-! ### BAC discrepancy weight and channel discrepancy -/

section DiscrepancyWeight

/-- The logarithmic asymmetry weight `log_{q / (1 - p)} (p / (1 - q))` of a binary asymmetric
channel with `0 → 1` crossover probability `p` and `1 → 0` crossover probability `q`. -/
noncomputable def bacDiscrepancyWeight (p q : ℝ) : ℝ :=
  Real.logb (q / (1 - p)) (p / (1 - q))

/-- Definitional unfolding of `InformationTheory.bacDiscrepancyWeight`. -/
theorem bacDiscrepancyWeight_def (p q : ℝ) :
    bacDiscrepancyWeight p q = Real.logb (q / (1 - p)) (p / (1 - q)) := by
  rfl

/-- For any symmetric crossover probability `p ∉ {0, 1, 1/2}`, the discrepancy weight is `1`. -/
theorem bacDiscrepancyWeight_self {p : ℝ} (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) (hp₂ : 2 * p ≠ 1) :
    bacDiscrepancyWeight p p = 1 := by
  rw [bacDiscrepancyWeight_def, Real.logb_self_eq_one_iff]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.symm
  refine ⟨div_ne_zero hp₀ h1p, ?_, ?_⟩
  · intro h
    rw [div_eq_one_iff_eq h1p] at h
    exact hp₂ (by linarith)
  · intro h
    rw [div_eq_iff h1p] at h
    linarith

/-- The discrepancy weight is strictly positive when `0 < p`, `0 < q`, and `p + q < 1`. -/
theorem bacDiscrepancyWeight_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    0 < bacDiscrepancyWeight p q := by
  rw [bacDiscrepancyWeight_def]
  refine Real.logb_pos_of_base_lt_one ?_ ?_ ?_ ?_
  · exact div_pos hq (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)
  · exact div_pos hp (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

/-- In the normalized BAC regime `0 < p ≤ q` with `p + q < 1`, the discrepancy weight satisfies
`1 ≤ bacDiscrepancyWeight p q`. -/
theorem one_le_bacDiscrepancyWeight {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) :
    1 ≤ bacDiscrepancyWeight p q := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hq : 0 < q := hp.trans_le hpq
  have hb₀ : 0 < q / (1 - p) := div_pos hq h1p
  have hb₁ : q / (1 - p) < 1 := (div_lt_one h1p).mpr (by linarith)
  have ha₀ : 0 < p / (1 - q) := div_pos hp h1q
  have hab : p / (1 - q) ≤ q / (1 - p) := by
    rw [div_le_div_iff₀ h1q h1p]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (by linarith : 0 ≤ 1 - p - q)]
  have hlog : Real.logb (q / (1 - p)) (q / (1 - p)) ≤
      Real.logb (q / (1 - p)) (p / (1 - q)) :=
    (Real.logb_le_logb_of_base_lt_one hb₀ hb₁ hb₀ ha₀).mpr hab
  have hself : Real.logb (q / (1 - p)) (q / (1 - p)) = 1 :=
    Real.logb_self_eq_one_iff.mpr ⟨hb₀.ne', hb₁.ne, by linarith⟩
  rw [bacDiscrepancyWeight_def]
  linarith

/-- For `0 < p`, `0 < q`, and `p + q < 1`, the discrepancy weight equals `1` if and only if
`p = q`. -/
theorem bacDiscrepancyWeight_eq_one_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    bacDiscrepancyWeight p q = 1 ↔ p = q := by
  constructor
  · intro h
    have h1p : 0 < 1 - p := by linarith
    have h1q : 0 < 1 - q := by linarith
    have hb₀ : 0 < q / (1 - p) := div_pos hq h1p
    have hb₁ : q / (1 - p) < 1 := (div_lt_one h1p).mpr (by linarith)
    have ha₀ : 0 < p / (1 - q) := div_pos hp h1q
    rw [bacDiscrepancyWeight_def, Real.logb_eq_iff_rpow_eq hb₀ hb₁.ne ha₀, Real.rpow_one,
      div_eq_div_iff h1p.ne' h1q.ne'] at h
    have hfac : (q - p) * (1 - p - q) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hqp | hsum
    · linarith
    · linarith
  · rintro rfl
    exact bacDiscrepancyWeight_self hp.ne' (by linarith) (by linarith)

/-- When `0 < p < q` and `p + q < 1`, the discrepancy weight is strictly greater than `1`. -/
theorem one_lt_bacDiscrepancyWeight_of_lt {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hpq1 : p + q < 1) :
    1 < bacDiscrepancyWeight p q :=
  lt_of_le_of_ne (one_le_bacDiscrepancyWeight hp hpq.le hpq1) fun h ↦
    hpq.ne ((bacDiscrepancyWeight_eq_one_iff hp (hp.trans hpq) hpq1).mp h.symm)

/-- Raising `q / (1 - p)` to `bacDiscrepancyWeight p q` recovers `p / (1 - q)`. -/
theorem rpow_bacDiscrepancyWeight {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    (q / (1 - p)) ^ bacDiscrepancyWeight p q = p / (1 - q) := by
  have hb₀ : 0 < q / (1 - p) := div_pos hq (by linarith)
  have hb₁ : q / (1 - p) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ha₀ : 0 < p / (1 - q) := div_pos hp (by linarith)
  rw [bacDiscrepancyWeight_def]
  exact Real.rpow_logb hb₀ hb₁.ne ha₀

end DiscrepancyWeight

section Discrepancy

variable {ι : Type*} [Fintype ι]

/-- The binary asymmetric channel discrepancy from `y` to `x`, defined as
`bacDiscrepancyWeight p q * d_{1,0}(y, x) + d_{0,1}(y, x)`. -/
noncomputable def bacDiscrepancy (p q : ℝ) (y x : ι → ZMod 2) : ℝ :=
  bacDiscrepancyWeight p q * (bacMismatchCount 1 0 y x : ℝ) + (bacMismatchCount 0 1 y x : ℝ)

/-- Definitional unfolding of `InformationTheory.bacDiscrepancy`. -/
theorem bacDiscrepancy_def (p q : ℝ) (y x : ι → ZMod 2) :
    bacDiscrepancy p q y x =
      bacDiscrepancyWeight p q * (bacMismatchCount 1 0 y x : ℝ) +
        (bacMismatchCount 0 1 y x : ℝ) := by
  rfl

/-- The discrepancy from any word to itself is `0`. -/
@[simp, grind =]
theorem bacDiscrepancy_self (p q : ℝ) (x : ι → ZMod 2) : bacDiscrepancy p q x x = 0 := by
  simp [bacDiscrepancy_def]

/-- BAC discrepancy is non-negative whenever `0 < p`, `0 < q`, and `p + q < 1`. -/
theorem bacDiscrepancy_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    (y x : ι → ZMod 2) : 0 ≤ bacDiscrepancy p q y x := by
  rw [bacDiscrepancy_def]
  have hw := (bacDiscrepancyWeight_pos hp hq hpq).le
  positivity

/-- For `0 < p`, `0 < q`, and `p + q < 1`, the BAC discrepancy vanishes if and only if
`y = x`. -/
theorem bacDiscrepancy_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    {y x : ι → ZMod 2} : bacDiscrepancy p q y x = 0 ↔ y = x := by
  constructor
  · intro h
    rw [bacDiscrepancy_def] at h
    have hw : 0 < bacDiscrepancyWeight p q := bacDiscrepancyWeight_pos hp hq hpq
    have h1 : 0 ≤ bacDiscrepancyWeight p q * (bacMismatchCount 1 0 y x : ℝ) := by positivity
    have h2 : 0 ≤ (bacMismatchCount 0 1 y x : ℝ) := by positivity
    have hd10 : bacMismatchCount 1 0 y x = 0 := by
      have hm : bacDiscrepancyWeight p q * (bacMismatchCount 1 0 y x : ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp hm with hw0 | hc
      · exact absurd hw0 hw.ne'
      · exact Nat.cast_eq_zero.mp hc
    have hd01 : bacMismatchCount 0 1 y x = 0 := by
      have hm : (bacMismatchCount 0 1 y x : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp hm
    rw [← hammingDist_eq_zero, ← bacMismatchCount_one_zero_add_zero_one, hd10, hd01]
  · rintro rfl
    exact bacDiscrepancy_self p q y

/-- For `0 < p`, `0 < q`, and `p + q < 1`, the BAC discrepancy is strictly positive if and
only if `y ≠ x`. -/
theorem bacDiscrepancy_pos_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    {y x : ι → ZMod 2} : 0 < bacDiscrepancy p q y x ↔ y ≠ x := by
  rw [lt_iff_le_and_ne, and_iff_right (bacDiscrepancy_nonneg hp hq hpq y x), ne_comm,
    ne_eq, bacDiscrepancy_eq_zero_iff hp hq hpq]

/-- For symmetric crossover probabilities `p ∉ {0, 1, 1/2}`, BAC discrepancy coincides with
Hamming distance. -/
theorem bacDiscrepancy_eq_hammingDist {p : ℝ} (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) (hp₂ : 2 * p ≠ 1)
    (y x : ι → ZMod 2) : bacDiscrepancy p p y x = (hammingDist y x : ℝ) := by
  rw [bacDiscrepancy_def, bacDiscrepancyWeight_self hp₀ hp₁ hp₂, one_mul,
    ← Nat.cast_add, bacMismatchCount_one_zero_add_zero_one]

/-- When `0 < p ≤ q` and `p + q < 1`, Hamming distance bounds BAC discrepancy from below. -/
theorem hammingDist_le_bacDiscrepancy {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    (y x : ι → ZMod 2) : (hammingDist y x : ℝ) ≤ bacDiscrepancy p q y x := by
  rw [← bacMismatchCount_one_zero_add_zero_one, Nat.cast_add, bacDiscrepancy_def]
  have hw := one_le_bacDiscrepancyWeight hp hpq hpq1
  nlinarith [Nat.cast_nonneg (α := ℝ) (bacMismatchCount 1 0 y x)]

/-- When `0 < p ≤ q` and `p + q < 1`, the absolute difference of Hamming weights bounds BAC
discrepancy from below. -/
theorem natAbs_hammingNorm_sub_le_bacDiscrepancy {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) (y x : ι → ZMod 2) :
    (((hammingNorm y : ℤ) - (hammingNorm x : ℤ)).natAbs : ℝ) ≤ bacDiscrepancy p q y x := by
  have h1 : (((hammingNorm y : ℤ) - (hammingNorm x : ℤ)).natAbs : ℝ) ≤
      (hammingDist y x : ℝ) := by
    exact_mod_cast natAbs_hammingNorm_sub_le_hammingDist y x
  exact h1.trans (hammingDist_le_bacDiscrepancy hp hpq hpq1 y x)

/-- Real absolute-value form of the Hamming-weight difference lower bound on BAC discrepancy. -/
theorem abs_hammingNorm_sub_le_bacDiscrepancy {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) (y x : ι → ZMod 2) :
    |(hammingNorm y : ℝ) - (hammingNorm x : ℝ)| ≤ bacDiscrepancy p q y x := by
  have hd : (hammingDist y x : ℝ) ≤ bacDiscrepancy p q y x :=
    hammingDist_le_bacDiscrepancy hp hpq hpq1 y x
  have hb : (bacMismatchCount 1 0 y x : ℝ) + (hammingNorm x : ℝ) =
      (bacMismatchCount 0 1 y x : ℝ) + (hammingNorm y : ℝ) := by
    exact_mod_cast bacMismatchCount_one_zero_add_hammingNorm y x
  have hsum : (bacMismatchCount 1 0 y x : ℝ) + (bacMismatchCount 0 1 y x : ℝ) =
      (hammingDist y x : ℝ) := by
    exact_mod_cast bacMismatchCount_one_zero_add_zero_one y x
  rw [abs_sub_le_iff]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bacMismatchCount 1 0 y x),
    Nat.cast_nonneg (α := ℝ) (bacMismatchCount 0 1 y x)]

/-- For words of equal Hamming weight, twice the BAC discrepancy equals
`(bacDiscrepancyWeight p q + 1) * hammingDist y x`, and the discrepancy is symmetric. -/
theorem bacDiscrepancy_eq_of_hammingNorm_eq (p q : ℝ) {y x : ι → ZMod 2}
    (hwt : hammingNorm y = hammingNorm x) :
    2 * bacDiscrepancy p q y x = (bacDiscrepancyWeight p q + 1) * (hammingDist y x : ℝ) ∧
      bacDiscrepancy p q y x = bacDiscrepancy p q x y := by
  have hb := bacMismatchCount_one_zero_add_hammingNorm y x
  have hd := bacMismatchCount_one_zero_add_zero_one y x
  have hc1 := bacMismatchCount_comm 1 0 y x
  have hc0 := bacMismatchCount_comm 0 1 y x
  have heq : bacMismatchCount 1 0 y x = bacMismatchCount 0 1 y x := by omega
  constructor
  · rw [bacDiscrepancy_def, ← hd, heq]
    push_cast
    ring
  · rw [bacDiscrepancy_def, bacDiscrepancy_def, ← hc1, ← hc0, heq]

/-- When `hammingNorm x ≤ hammingNorm y` and `0 < p`, `0 < q`, `p + q < 1`, BAC discrepancy is
at least `bacDiscrepancyWeight p q * (hammingNorm y - hammingNorm x)`. -/
theorem mul_hammingNorm_sub_le_bacDiscrepancy {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) {y x : ι → ZMod 2}
    (hwt : hammingNorm x ≤ hammingNorm y) :
    bacDiscrepancyWeight p q * ((hammingNorm y : ℝ) - (hammingNorm x : ℝ)) ≤
      bacDiscrepancy p q y x := by
  have hb := bacMismatchCount_one_zero_add_hammingNorm y x
  have hw := (bacDiscrepancyWeight_pos hp hq hpq).le
  have hdiff : (hammingNorm y : ℝ) - (hammingNorm x : ℝ) ≤ (bacMismatchCount 1 0 y x : ℝ) := by
    have hnat : hammingNorm y - hammingNorm x ≤ bacMismatchCount 1 0 y x := by omega
    have hle : ((hammingNorm y - hammingNorm x : ℕ) : ℝ) ≤ (bacMismatchCount 1 0 y x : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hwt] at hle
  rw [bacDiscrepancy_def]
  have hd01 : 0 ≤ (bacMismatchCount 0 1 y x : ℝ) := by positivity
  nlinarith

/-- For `0 < p`, `0 < q`, and `p + q < 1`, BAC discrepancy satisfies the oriented triangle
inequality `bacDiscrepancy p q x z ≤ bacDiscrepancy p q x y + bacDiscrepancy p q y z`. -/
theorem bacDiscrepancy_triangle {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    (x y z : ι → ZMod 2) :
    bacDiscrepancy p q x z ≤ bacDiscrepancy p q x y + bacDiscrepancy p q y z := by
  have h10 : (bacMismatchCount 1 0 x z : ℝ) ≤
      (bacMismatchCount 1 0 x y : ℝ) + (bacMismatchCount 1 0 y z : ℝ) := by
    exact_mod_cast bacMismatchCount_one_zero_triangle x y z
  have h01 : (bacMismatchCount 0 1 x z : ℝ) ≤
      (bacMismatchCount 0 1 x y : ℝ) + (bacMismatchCount 0 1 y z : ℝ) := by
    exact_mod_cast bacMismatchCount_zero_one_triangle x y z
  have hw := (bacDiscrepancyWeight_pos hp hq hpq).le
  rw [bacDiscrepancy_def, bacDiscrepancy_def, bacDiscrepancy_def]
  nlinarith

/-- Evaluation of BAC discrepancy against the all-ones word on the right. -/
theorem bacDiscrepancy_one_right (p q : ℝ) (y : ι → ZMod 2) :
    bacDiscrepancy p q y 1 = (Fintype.card ι : ℝ) - (hammingNorm y : ℝ) := by
  rw [bacDiscrepancy_def, bacMismatchCount_one_zero_one_right,
    bacMismatchCount_zero_one_one_right, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_sub hammingNorm_le_card_fintype]

/-- Evaluation of BAC discrepancy against the zero word on the right. -/
theorem bacDiscrepancy_zero_right (p q : ℝ) (y : ι → ZMod 2) :
    bacDiscrepancy p q y 0 = bacDiscrepancyWeight p q * (hammingNorm y : ℝ) := by
  rw [bacDiscrepancy_def, bacMismatchCount_one_zero_zero_right,
    bacMismatchCount_zero_one_zero_right, Nat.cast_zero, add_zero]

/-- Evaluation of BAC discrepancy from the zero word on the left. -/
theorem bacDiscrepancy_zero_left (p q : ℝ) (x : ι → ZMod 2) :
    bacDiscrepancy p q 0 x = (hammingNorm x : ℝ) := by
  rw [bacDiscrepancy_def, bacMismatchCount_comm 1 0, bacMismatchCount_zero_one_zero_right,
    bacMismatchCount_comm 0 1, bacMismatchCount_one_zero_zero_right, Nat.cast_zero, mul_zero,
    zero_add]

/-- Relabeling coordinates along a finite equivalence preserves BAC discrepancy. -/
theorem bacDiscrepancy_comp {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (p q : ℝ) (y x : ι → ZMod 2) :
    bacDiscrepancy p q (y ∘ e) (x ∘ e) = bacDiscrepancy p q y x := by
  rw [bacDiscrepancy_def, bacDiscrepancy_def, bacMismatchCount_comp, bacMismatchCount_comp]

end Discrepancy

/-! ### Transition probabilities and maximum-likelihood equivalence -/

section TransitionProb

variable {ι : Type*} [Fintype ι]

/-- The memoryless binary asymmetric channel transition probability `P_{p,q}(y | x)` with
`0 → 1` crossover probability `p` and `1 → 0` crossover probability `q`. -/
noncomputable def bacTransitionProb (p q : ℝ) (y x : ι → ZMod 2) : ℝ :=
  p ^ bacMismatchCount 1 0 y x * (1 - p) ^ bacMismatchCount 0 0 y x *
    q ^ bacMismatchCount 0 1 y x * (1 - q) ^ bacMismatchCount 1 1 y x

/-- Definitional unfolding of `InformationTheory.bacTransitionProb`. -/
theorem bacTransitionProb_def (p q : ℝ) (y x : ι → ZMod 2) :
    bacTransitionProb p q y x =
      p ^ bacMismatchCount 1 0 y x * (1 - p) ^ bacMismatchCount 0 0 y x *
        q ^ bacMismatchCount 0 1 y x * (1 - q) ^ bacMismatchCount 1 1 y x := by
  rfl

/-- Every transition probability is strictly positive when `0 < p < 1` and `0 < q < 1`. -/
theorem bacTransitionProb_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (y x : ι → ZMod 2) : 0 < bacTransitionProb p q y x := by
  rw [bacTransitionProb_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  positivity

private lemma pow_bacMismatchCount_eq_prod (a b : ZMod 2) (r : ℝ) (y x : ι → ZMod 2) :
    r ^ bacMismatchCount a b y x = ∏ i : ι, if y i = a ∧ x i = b then r else 1 := by
  rw [bacMismatchCount_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Coordinatewise product representation of `bacTransitionProb`. -/
theorem bacTransitionProb_eq_prod (p q : ℝ) (y x : ι → ZMod 2) :
    bacTransitionProb p q y x =
      ∏ i : ι, if x i = 0 then (if y i = 1 then p else 1 - p)
        else (if y i = 0 then q else 1 - q) := by
  rw [bacTransitionProb_def, pow_bacMismatchCount_eq_prod, pow_bacMismatchCount_eq_prod,
    pow_bacMismatchCount_eq_prod, pow_bacMismatchCount_eq_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod_two_eq_zero_or_one (y i) with hy | hy <;>
    simp [hx, hy]

/-- For every input word `x`, the transition probabilities `bacTransitionProb p q · x` sum to
`1` over all output words `y`. -/
theorem sum_bacTransitionProb_eq_one [DecidableEq ι] (p q : ℝ) (x : ι → ZMod 2) :
    ∑ y : ι → ZMod 2, bacTransitionProb p q y x = 1 := by
  simp_rw [bacTransitionProb_eq_prod]
  rw [← Fintype.prod_sum fun i b ↦
    if x i = 0 then (if b = 1 then p else 1 - p) else (if b = 0 then q else 1 - q)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair h01]
  by_cases hxi : x i = 0 <;> simp [hxi, h01, h01.symm]

/-- Exact factorization of the BAC transition probability as a `y`-only prefactor times
`(q / (1 - p)) ^ bacDiscrepancy p q y x`. -/
theorem bacTransitionProb_eq_const_mul_rpow {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) (y x : ι → ZMod 2) :
    bacTransitionProb p q y x =
      (1 - p) ^ (Fintype.card ι - hammingNorm y) * (1 - q) ^ hammingNorm y *
        (q / (1 - p)) ^ bacDiscrepancy p q y x := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hb₀ : 0 < q / (1 - p) := div_pos hq h1p
  have h00 : bacMismatchCount 0 0 y x + bacMismatchCount 0 1 y x =
      Fintype.card ι - hammingNorm y :=
    bacMismatchCount_zero_zero_add_zero_one y x
  have h11 : bacMismatchCount 1 0 y x + bacMismatchCount 1 1 y x = hammingNorm y :=
    bacMismatchCount_one_zero_add_one_one y x
  have hpow00 : (1 - p) ^ bacMismatchCount 0 0 y x * (1 - p) ^ bacMismatchCount 0 1 y x =
      (1 - p) ^ (Fintype.card ι - hammingNorm y) := by
    rw [← pow_add, h00]
  have hpow11 : (1 - q) ^ bacMismatchCount 1 1 y x * (1 - q) ^ bacMismatchCount 1 0 y x =
      (1 - q) ^ hammingNorm y := by
    rw [← pow_add, add_comm, h11]
  have hdiscr : (q / (1 - p)) ^ bacDiscrepancy p q y x =
      (p / (1 - q)) ^ bacMismatchCount 1 0 y x * (q / (1 - p)) ^ bacMismatchCount 0 1 y x := by
    rw [bacDiscrepancy_def, Real.rpow_add hb₀, Real.rpow_mul hb₀.le,
      rpow_bacDiscrepancyWeight hp hq hpq, Real.rpow_natCast, Real.rpow_natCast]
  rw [bacTransitionProb_def, hdiscr, div_pow, div_pow]
  have h1p_pow : (1 - p) ^ bacMismatchCount 0 1 y x ≠ 0 := pow_ne_zero _ h1p.ne'
  have h1q_pow : (1 - q) ^ bacMismatchCount 1 0 y x ≠ 0 := pow_ne_zero _ h1q.ne'
  calc
    p ^ bacMismatchCount 1 0 y x * (1 - p) ^ bacMismatchCount 0 0 y x *
        q ^ bacMismatchCount 0 1 y x * (1 - q) ^ bacMismatchCount 1 1 y x
      = ((1 - p) ^ bacMismatchCount 0 0 y x * (1 - p) ^ bacMismatchCount 0 1 y x) *
          ((1 - q) ^ bacMismatchCount 1 1 y x * (1 - q) ^ bacMismatchCount 1 0 y x) *
          ((p ^ bacMismatchCount 1 0 y x / (1 - q) ^ bacMismatchCount 1 0 y x) *
            (q ^ bacMismatchCount 0 1 y x / (1 - p) ^ bacMismatchCount 0 1 y x)) := by
          field_simp
    _ = (1 - p) ^ (Fintype.card ι - hammingNorm y) * (1 - q) ^ hammingNorm y *
          ((p ^ bacMismatchCount 1 0 y x / (1 - q) ^ bacMismatchCount 1 0 y x) *
            (q ^ bacMismatchCount 0 1 y x / (1 - p) ^ bacMismatchCount 0 1 y x)) := by
          rw [hpow00, hpow11]

/-- General positive-rate maximum-likelihood comparison equivalence for BAC decoding. -/
theorem bacTransitionProb_le_iff_bacDiscrepancy_le_of_pos {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) (y x₁ x₂ : ι → ZMod 2) :
    bacTransitionProb p q y x₂ ≤ bacTransitionProb p q y x₁ ↔
      bacDiscrepancy p q y x₁ ≤ bacDiscrepancy p q y x₂ := by
  have hc : 0 < (1 - p) ^ (Fintype.card ι - hammingNorm y) * (1 - q) ^ hammingNorm y := by
    have h1p : 0 < 1 - p := by linarith
    have h1q : 0 < 1 - q := by linarith
    positivity
  have hb₀ : 0 < q / (1 - p) := div_pos hq (by linarith)
  have hb₁ : q / (1 - p) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [bacTransitionProb_eq_const_mul_rpow hp hq hpq y x₂,
    bacTransitionProb_eq_const_mul_rpow hp hq hpq y x₁, mul_le_mul_iff_right₀ hc,
    Real.rpow_le_rpow_left_iff_of_base_lt_one hb₀ hb₁]

/-- General strict positive-rate maximum-likelihood equivalence for BAC decoding. -/
theorem bacTransitionProb_lt_iff_bacDiscrepancy_lt_of_pos {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) (y x₁ x₂ : ι → ZMod 2) :
    bacTransitionProb p q y x₂ < bacTransitionProb p q y x₁ ↔
      bacDiscrepancy p q y x₁ < bacDiscrepancy p q y x₂ := by
  have hc : 0 < (1 - p) ^ (Fintype.card ι - hammingNorm y) * (1 - q) ^ hammingNorm y := by
    have h1p : 0 < 1 - p := by linarith
    have h1q : 0 < 1 - q := by linarith
    positivity
  have hb₀ : 0 < q / (1 - p) := div_pos hq (by linarith)
  have hb₁ : q / (1 - p) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [bacTransitionProb_eq_const_mul_rpow hp hq hpq y x₂,
    bacTransitionProb_eq_const_mul_rpow hp hq hpq y x₁, mul_lt_mul_iff_right₀ hc,
    Real.rpow_lt_rpow_left_iff_of_base_lt_one hb₀ hb₁]

/-- Maximum-likelihood decoding equivalence on the normalized BAC (`0 < p ≤ q`, `p + q < 1`):
`x₁` is at least as likely as `x₂` given `y` if and only if `bacDiscrepancy p q y x₁ ≤
bacDiscrepancy p q y x₂`. -/
theorem bacTransitionProb_le_iff_bacDiscrepancy_le {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) (y x₁ x₂ : ι → ZMod 2) :
    bacTransitionProb p q y x₂ ≤ bacTransitionProb p q y x₁ ↔
      bacDiscrepancy p q y x₁ ≤ bacDiscrepancy p q y x₂ :=
  bacTransitionProb_le_iff_bacDiscrepancy_le_of_pos hp (hp.trans_le hpq) hpq1 y x₁ x₂

/-- Strict maximum-likelihood decoding equivalence on the normalized BAC (`0 < p ≤ q`,
`p + q < 1`). -/
theorem bacTransitionProb_lt_iff_bacDiscrepancy_lt {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) (y x₁ x₂ : ι → ZMod 2) :
    bacTransitionProb p q y x₂ < bacTransitionProb p q y x₁ ↔
      bacDiscrepancy p q y x₁ < bacDiscrepancy p q y x₂ :=
  bacTransitionProb_lt_iff_bacDiscrepancy_lt_of_pos hp (hp.trans_le hpq) hpq1 y x₁ x₂

end TransitionProb

end InformationTheory

/-! ### Minimum BAC discrepancy of binary codes -/

namespace Set

open InformationTheory

variable {ι : Type*} [Fintype ι]

/-- The minimum BAC discrepancy between distinct codewords of `C`, or `0` when `C` contains at
most one codeword. -/
noncomputable def bacMinDiscrepancy (p q : ℝ) (C : Set (ι → ZMod 2)) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bacDiscrepancy p q y x = d}

/-- Definitional unfolding of `Set.bacMinDiscrepancy`. -/
theorem bacMinDiscrepancy_def (p q : ℝ) (C : Set (ι → ZMod 2)) :
    bacMinDiscrepancy p q C =
      sInf {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bacDiscrepancy p q y x = d} := by
  rfl

private lemma bacMinDiscrepancy_set_finite (p q : ℝ) (C : Set (ι → ZMod 2)) :
    ({d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bacDiscrepancy p q y x = d}).Finite := by
  refine (Set.finite_range fun z : (ι → ZMod 2) × (ι → ZMod 2) ↦
    bacDiscrepancy p q z.2 z.1).subset ?_
  rintro d ⟨x, _, y, _, _, rfl⟩
  exact ⟨(x, y), rfl⟩

/-- A code with at most one word has minimum BAC discrepancy `0`. -/
theorem bacMinDiscrepancy_eq_zero_of_subsingleton (p q : ℝ) {C : Set (ι → ZMod 2)}
    (hC : C.Subsingleton) : bacMinDiscrepancy p q C = 0 := by
  rw [bacMinDiscrepancy_def]
  have hempty : {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bacDiscrepancy p q y x = d} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)
  rw [hempty, Real.sInf_empty]

@[simp]
theorem bacMinDiscrepancy_empty (p q : ℝ) :
    bacMinDiscrepancy p q (∅ : Set (ι → ZMod 2)) = 0 :=
  bacMinDiscrepancy_eq_zero_of_subsingleton p q Set.subsingleton_empty

@[simp]
theorem bacMinDiscrepancy_singleton (p q : ℝ) (x : ι → ZMod 2) :
    bacMinDiscrepancy p q ({x} : Set (ι → ZMod 2)) = 0 :=
  bacMinDiscrepancy_eq_zero_of_subsingleton p q Set.subsingleton_singleton

/-- Minimum BAC discrepancy is non-negative when `0 < p`, `0 < q`, and `p + q < 1`. -/
theorem bacMinDiscrepancy_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    (C : Set (ι → ZMod 2)) : 0 ≤ bacMinDiscrepancy p q C := by
  rw [bacMinDiscrepancy_def]
  refine Real.sInf_nonneg ?_
  rintro d ⟨x, _, y, _, _, rfl⟩
  exact bacDiscrepancy_nonneg hp hq hpq y x

/-- Minimum BAC discrepancy bounds the discrepancy between any pair of distinct codewords. -/
theorem bacMinDiscrepancy_le (p q : ℝ) {C : Set (ι → ZMod 2)} {x y : ι → ZMod 2}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    bacMinDiscrepancy p q C ≤ bacDiscrepancy p q y x := by
  rw [bacMinDiscrepancy_def]
  exact csInf_le (bacMinDiscrepancy_set_finite p q C).bddBelow ⟨x, hx, y, hy, hxy, rfl⟩

/-- If `d` bounds the BAC discrepancy between every pair of distinct codewords of a nontrivial
code `C`, then `d ≤ bacMinDiscrepancy p q C`. -/
theorem le_bacMinDiscrepancy_of_forall (p q : ℝ) {C : Set (ι → ZMod 2)} (hC : C.Nontrivial)
    {d : ℝ} (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bacDiscrepancy p q y x) :
    d ≤ bacMinDiscrepancy p q C := by
  rw [bacMinDiscrepancy_def]
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  refine le_csInf ⟨_, x, hx, y, hy, hxy, rfl⟩ ?_
  rintro _ ⟨x', hx', y', hy', hne, rfl⟩
  exact hd x' hx' y' hy' hne

/-- Lower-bound characterization of `bacMinDiscrepancy` for nontrivial codes. -/
theorem le_bacMinDiscrepancy_iff (p q : ℝ) {C : Set (ι → ZMod 2)} (hC : C.Nontrivial)
    {d : ℝ} :
    d ≤ bacMinDiscrepancy p q C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bacDiscrepancy p q y x :=
  ⟨fun hd _ hx _ hy hxy ↦ hd.trans (bacMinDiscrepancy_le p q hx hy hxy),
    le_bacMinDiscrepancy_of_forall p q hC⟩

/-- Every nontrivial finite-length binary code attains its minimum BAC discrepancy. -/
theorem exists_bacDiscrepancy_eq_bacMinDiscrepancy (p q : ℝ) {C : Set (ι → ZMod 2)}
    (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ bacDiscrepancy p q y x = bacMinDiscrepancy p q C := by
  rw [bacMinDiscrepancy_def]
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  let S : Set ℝ := {d : ℝ | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ bacDiscrepancy p q v u = d}
  have hfin : S.Finite := bacMinDiscrepancy_set_finite p q C
  have hne : hfin.toFinset.Nonempty := ⟨_, hfin.mem_toFinset.mpr ⟨x, hx, y, hy, hxy, rfl⟩⟩
  have hm_mem : hfin.toFinset.min' hne ∈ S := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hm_eq : sInf S = hfin.toFinset.min' hne := by
    apply le_antisymm
    · exact csInf_le hfin.bddBelow hm_mem
    · refine le_csInf ⟨_, x, hx, y, hy, hxy, rfl⟩ fun d hd ↦ ?_
      exact Finset.min'_le _ d (hfin.mem_toFinset.mpr hd)
  obtain ⟨u, hu, v, hv, huv, heq⟩ := hm_mem
  exact ⟨u, hu, v, hv, huv, heq.trans hm_eq.symm⟩

/-- Minimum BAC discrepancy is strictly positive if and only if `C` is nontrivial. -/
@[simp]
theorem bacMinDiscrepancy_pos_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    {C : Set (ι → ZMod 2)} : 0 < bacMinDiscrepancy p q C ↔ C.Nontrivial := by
  constructor
  · intro h
    refine not_subsingleton_iff.mp fun hs ↦ ?_
    exact h.ne' (bacMinDiscrepancy_eq_zero_of_subsingleton p q hs)
  · intro hC
    obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_bacDiscrepancy_eq_bacMinDiscrepancy p q hC
    rw [← hmin]
    exact (bacDiscrepancy_pos_iff hp hq hpq).mpr hxy.symm

/-- Minimum BAC discrepancy vanishes if and only if `C` contains at most one word. -/
@[simp]
theorem bacMinDiscrepancy_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    {C : Set (ι → ZMod 2)} : bacMinDiscrepancy p q C = 0 ↔ C.Subsingleton := by
  have h := not_congr (bacMinDiscrepancy_pos_iff hp hq hpq (C := C))
  rw [Set.not_nontrivial_iff] at h
  refine ⟨fun h0 ↦ h.mp (by linarith), fun hs ↦ bacMinDiscrepancy_eq_zero_of_subsingleton p q hs⟩

/-- When `0 < p ≤ q` and `p + q < 1`, the minimum Hamming distance bounds the minimum BAC
discrepancy from below. -/
theorem hammingMinDist_le_bacMinDiscrepancy {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) (C : Set (ι → ZMod 2)) :
    (C.hammingMinDist : ℝ) ≤ bacMinDiscrepancy p q C := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [hammingMinDist_eq_zero_of_subsingleton hs, Nat.cast_zero,
      bacMinDiscrepancy_eq_zero_of_subsingleton p q hs]
  · obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_bacDiscrepancy_eq_bacMinDiscrepancy p q hC
    have h1 : (C.hammingMinDist : ℝ) ≤ (hammingDist y x : ℝ) := by
      exact_mod_cast hammingMinDist_le hy hx hxy.symm
    exact hmin ▸ h1.trans (hammingDist_le_bacDiscrepancy hp hpq hpq1 y x)

/-- For symmetric crossover probabilities `p ∉ {0, 1, 1/2}`, minimum BAC discrepancy equals
minimum Hamming distance. -/
theorem bacMinDiscrepancy_self_eq_hammingMinDist {p : ℝ}
    (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) (hp₂ : 2 * p ≠ 1) (C : Set (ι → ZMod 2)) :
    bacMinDiscrepancy p p C = (C.hammingMinDist : ℝ) := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [bacMinDiscrepancy_eq_zero_of_subsingleton p p hs,
      hammingMinDist_eq_zero_of_subsingleton hs, Nat.cast_zero]
  · apply le_antisymm
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_hammingMinDist hC
      rw [← hdist, hammingDist_comm, ← bacDiscrepancy_eq_hammingDist hp₀ hp₁ hp₂ y x]
      exact bacMinDiscrepancy_le p p hx hy hxy
    · obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_bacDiscrepancy_eq_bacMinDiscrepancy p p hC
      rw [← hmin, bacDiscrepancy_eq_hammingDist hp₀ hp₁ hp₂ y x, hammingDist_comm]
      exact_mod_cast hammingMinDist_le hx hy hxy

/-- Enlarging a nontrivial code can only decrease its minimum BAC discrepancy. -/
theorem bacMinDiscrepancy_le_of_subset (p q : ℝ) {C D : Set (ι → ZMod 2)}
    (hC : C.Nontrivial) (hCD : C ⊆ D) :
    bacMinDiscrepancy p q D ≤ bacMinDiscrepancy p q C := by
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_bacDiscrepancy_eq_bacMinDiscrepancy p q hC
  exact hmin ▸ bacMinDiscrepancy_le p q (hCD hx) (hCD hy) hxy

/-- Minimum BAC discrepancy of a two-element set `{x, y}` is `min (δ(y, x)) (δ(x, y))`. -/
theorem bacMinDiscrepancy_pair (p q : ℝ) (x y : ι → ZMod 2) :
    bacMinDiscrepancy p q ({x, y} : Set (ι → ZMod 2)) =
      min (bacDiscrepancy p q y x) (bacDiscrepancy p q x y) := by
  by_cases hxy : x = y
  · subst hxy
    simp [bacMinDiscrepancy_singleton]
  · have hnt : ({x, y} : Set (ι → ZMod 2)).Nontrivial := ⟨x, by simp, y, by simp, hxy⟩
    apply le_antisymm
    · exact le_min (bacMinDiscrepancy_le p q (by simp) (by simp) hxy)
        (bacMinDiscrepancy_le p q (by simp) (by simp) (Ne.symm hxy))
    · refine le_bacMinDiscrepancy_of_forall p q hnt
        (d := min (bacDiscrepancy p q y x) (bacDiscrepancy p q x y)) ?_
      intro u hu v hv huv
      simp only [mem_insert_iff, mem_singleton_iff] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · rw [hu, hv]
        exact min_le_left _ _
      · rw [hu, hv]
        exact min_le_right _ _
      · exact absurd (hu.trans hv.symm) huv

end Set

/-! ### Non-vacuity and sharpness witnesses on `Fin 3 → ZMod 2` -/

namespace InformationTheory

section Witnesses

/-- Exact weight evaluation `bacDiscrepancyWeight (1 / 15) (7 / 15) = 3`. -/
theorem bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen :
    bacDiscrepancyWeight (1 / 15) (7 / 15) = 3 := by
  rw [bacDiscrepancyWeight_def]
  have hb : (7 / 15 : ℝ) / (1 - 1 / 15) = 1 / 2 := by norm_num
  have ha : (1 / 15 : ℝ) / (1 - 7 / 15) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [hb, ha, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Concrete non-vacuity witness on `Fin 3 → ZMod 2`: at `p = 1/15`, `q = 7/15`, maximum-likelihood
BAC decoding of `(1, 0, 0)` strictly prefers `(1, 1, 1)` over `(0, 0, 0)` even though
`hammingDist (1, 0, 0) 0 = 1 < 2 = hammingDist (1, 0, 0) 1`. -/
theorem bac_ml_reverses_hamming_witness :
    let w : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    hammingDist w (0 : Fin 3 → ZMod 2) < hammingDist w (1 : Fin 3 → ZMod 2) ∧
      bacDiscrepancy (1 / 15) (7 / 15) w 1 < bacDiscrepancy (1 / 15) (7 / 15) w 0 ∧
      bacTransitionProb (1 / 15) (7 / 15) w 0 < bacTransitionProb (1 / 15) (7 / 15) w 1 := by
  intro w
  have hd0 : hammingDist w (0 : Fin 3 → ZMod 2) = 1 := by decide
  have hd1 : hammingDist w (1 : Fin 3 → ZMod 2) = 2 := by decide
  have hm10_0 : bacMismatchCount 1 0 w 0 = 1 := by decide
  have hm01_0 : bacMismatchCount 0 1 w 0 = 0 := by decide
  have hm10_1 : bacMismatchCount 1 0 w 1 = 0 := by decide
  have hm01_1 : bacMismatchCount 0 1 w 1 = 2 := by decide
  have hdisc0 : bacDiscrepancy (1 / 15) (7 / 15) w 0 = 3 := by
    rw [bacDiscrepancy_def, bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen, hm10_0, hm01_0]
    norm_num
  have hdisc1 : bacDiscrepancy (1 / 15) (7 / 15) w 1 = 2 := by
    rw [bacDiscrepancy_def, bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen, hm10_1, hm01_1]
    norm_num
  have hdisc_lt : bacDiscrepancy (1 / 15) (7 / 15) w 1 <
      bacDiscrepancy (1 / 15) (7 / 15) w 0 := by
    linarith
  have hml := (bacTransitionProb_lt_iff_bacDiscrepancy_lt
    (p := 1 / 15) (q := 7 / 15) (by norm_num) (by norm_num) (by norm_num) w 1 0).mpr hdisc_lt
  exact ⟨by omega, hdisc_lt, hml⟩

/-- Concrete asymmetry witness: `bacDiscrepancy (1/15) (7/15) 1 0 = 9` while
`bacDiscrepancy (1/15) (7/15) 0 1 = 3` on `Fin 3 → ZMod 2`. -/
theorem bacDiscrepancy_asymmetry_witness :
    bacDiscrepancy (1 / 15) (7 / 15) (1 : Fin 3 → ZMod 2) 0 = 9 ∧
      bacDiscrepancy (1 / 15) (7 / 15) (0 : Fin 3 → ZMod 2) 1 = 3 := by
  have h10 : bacDiscrepancy (1 / 15) (7 / 15) (1 : Fin 3 → ZMod 2) 0 = 9 := by
    rw [bacDiscrepancy_zero_right, bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen]
    have hwt : hammingNorm (1 : Fin 3 → ZMod 2) = 3 := by decide
    rw [hwt]
    norm_num
  have h01 : bacDiscrepancy (1 / 15) (7 / 15) (0 : Fin 3 → ZMod 2) 1 = 3 := by
    rw [bacDiscrepancy_one_right, hammingNorm_zero]
    norm_num
  exact ⟨h10, h01⟩

/-- Concrete nontrivial code witness on `Fin 3 → ZMod 2`: the constant-weight code
`{(1, 0, 0), (0, 1, 0)}` has minimum Hamming distance `2` and minimum BAC discrepancy `4` at
`p = 1/15`, `q = 7/15`. -/
theorem hammingMinDist_lt_bacMinDiscrepancy_witness :
    let w₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    let w₂ : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
    let C : Set (Fin 3 → ZMod 2) := {w₁, w₂}
    C.Nontrivial ∧
      C.hammingMinDist = 2 ∧
      C.bacMinDiscrepancy (1 / 15) (7 / 15) = 4 ∧
      (C.hammingMinDist : ℝ) < C.bacMinDiscrepancy (1 / 15) (7 / 15) := by
  intro w₁ w₂ C
  have hne : w₁ ≠ w₂ := by decide
  have hnt : C.Nontrivial := ⟨w₁, by simp [C], w₂, by simp [C], hne⟩
  have hdist : hammingDist w₁ w₂ = 2 := by decide
  have hmin_h : C.hammingMinDist = 2 := by
    dsimp only [C]
    rw [Set.hammingMinDist_pair, hdist]
  have hm10_ab : bacMismatchCount 1 0 w₂ w₁ = 1 := by decide
  have hm01_ab : bacMismatchCount 0 1 w₂ w₁ = 1 := by decide
  have hm10_ba : bacMismatchCount 1 0 w₁ w₂ = 1 := by decide
  have hm01_ba : bacMismatchCount 0 1 w₁ w₂ = 1 := by decide
  have hdisc_ab : bacDiscrepancy (1 / 15) (7 / 15) w₂ w₁ = 4 := by
    rw [bacDiscrepancy_def, bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen,
      hm10_ab, hm01_ab]
    norm_num
  have hdisc_ba : bacDiscrepancy (1 / 15) (7 / 15) w₁ w₂ = 4 := by
    rw [bacDiscrepancy_def, bacDiscrepancyWeight_one_div_fifteen_seven_div_fifteen,
      hm10_ba, hm01_ba]
    norm_num
  have hmin_b : C.bacMinDiscrepancy (1 / 15) (7 / 15) = 4 := by
    dsimp only [C]
    rw [Set.bacMinDiscrepancy_pair, hdisc_ab, hdisc_ba, min_self]
  refine ⟨hnt, hmin_h, hmin_b, ?_⟩
  rw [hmin_h, hmin_b]
  norm_num

/-- Sharpness witness showing `p ≤ q` cannot be dropped in `one_le_bacDiscrepancyWeight` or
`hammingDist_le_bacDiscrepancy`: at `p = 7/15`, `q = 1/15`, `bacDiscrepancyWeight (7/15) (1/15) =
1/3 < 1` and `bacDiscrepancy (7/15) (1/15) 1 0 = 1 < 3 = hammingDist 1 0`. -/
theorem bacDiscrepancyWeight_lt_one_sharpness_witness :
    bacDiscrepancyWeight (7 / 15) (1 / 15) = 1 / 3 ∧
      bacDiscrepancy (7 / 15) (1 / 15) (1 : Fin 3 → ZMod 2) 0 <
        (hammingDist (1 : Fin 3 → ZMod 2) 0 : ℝ) := by
  have hw : bacDiscrepancyWeight (7 / 15) (1 / 15) = 1 / 3 := by
    rw [bacDiscrepancyWeight_def]
    have hb : (1 / 15 : ℝ) / (1 - 7 / 15) = 1 / 8 := by norm_num
    have ha : (7 / 15 : ℝ) / (1 - 1 / 15) = (1 / 8 : ℝ) ^ (1 / 3 : ℝ) := by
      have h8 : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hb, ha, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlt : bacDiscrepancy (7 / 15) (1 / 15) (1 : Fin 3 → ZMod 2) 0 <
      (hammingDist (1 : Fin 3 → ZMod 2) 0 : ℝ) := by
    rw [bacDiscrepancy_zero_right, hw]
    have hwt : hammingNorm (1 : Fin 3 → ZMod 2) = 3 := by decide
    have hd : hammingDist (1 : Fin 3 → ZMod 2) 0 = 3 := by decide
    rw [hwt, hd]
    norm_num
  exact ⟨hw, hlt⟩

/-- Sharpness witness showing `p + q < 1` cannot be relaxed to `p + q ≤ 1`: at `p = 1/3`,
`q = 2/3`, `bacDiscrepancyWeight (1/3) (2/3) = 0` and `bacDiscrepancy (1/3) (2/3) 1 0 = 0`
even though `(1 : Fin 3 → ZMod 2) ≠ 0`. -/
theorem bacDiscrepancy_eq_zero_boundary_witness :
    bacDiscrepancyWeight (1 / 3) (2 / 3) = 0 ∧
      bacDiscrepancy (1 / 3) (2 / 3) (1 : Fin 3 → ZMod 2) 0 = 0 ∧
      (1 : Fin 3 → ZMod 2) ≠ 0 := by
  have hw : bacDiscrepancyWeight (1 / 3) (2 / 3) = 0 := by
    rw [bacDiscrepancyWeight_def]
    have hb : (2 / 3 : ℝ) / (1 - 1 / 3) = 1 := by norm_num
    rw [hb, Real.logb_one_left]
  have hd : bacDiscrepancy (1 / 3) (2 / 3) (1 : Fin 3 → ZMod 2) 0 = 0 := by
    rw [bacDiscrepancy_zero_right, hw, zero_mul]
  have hne : (1 : Fin 3 → ZMod 2) ≠ 0 := by decide
  exact ⟨hw, hd, hne⟩

end Witnesses

end InformationTheory
