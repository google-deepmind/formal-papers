module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.SymmDiff

/-!
# Delsarte's Linear Programming Bound, Walsh–Fourier Covering, and the First MRRW Bound

This module develops Delsarte's general $q$-ary linear programming bound via Krawtchouk positivity
and `TauCeti.hammingLPBound`, the Navon–Samorodnitsky Walsh–Fourier spectral covering bound on the
binary hypercube, and the First McEliece–Rodemich–Rumsey–Welch (MRRW) asymptotic upper bound for
binary error-correcting codes:

1. **General $q$-ary Delsarte linear programming bound (`CodingTheory.delsarte_lp_bound`)**: proves
   weak duality `CodingTheory.hammingLPBound_le_of_krawtchouk_le` against `TauCeti.hammingLPBound`,
   bounds `|B|` for any finite code `B ⊆ ι → Ω` (`Nonempty Ω`) of minimum Hamming distance `≥ d`
   from any nonnegative Krawtchouk expansion `P(w) = ∑ j, α j * K_j(w)` with `α 0 > 0` and
   `P(w) ≤ 0` for `d ≤ w ≤ |ι|`, and includes an equality witness (`4 = 4`) for the length-`3`
   even-weight code in `Fin 3 → ZMod 2`.
2. **Walsh–Fourier spectral covering bound on the hypercube
   (`CodingTheory.hypercube_spectral_code_bound` and
   `CodingTheory.hypercube_spectral_code_bound_supp`)**: introduces the hypercube adjacency
   operator `CodingTheory.hypercubeAdjSum` on `(ι → ZMod 2) → ℝ` and proves
   Navon–Samorodnitsky's upper bound on codes of minimum distance `≥ d` from nonnegative
   functions satisfying `μ * f ≤ hypercubeAdjSum f` on their support.
3. **First MRRW rate, entropy tangent bound, and First MRRW Theorem**: defines `Real.mrrwFirstRate`
   as `Real.lp1Bound 2`, proves the weighted AM–GM binary entropy tangent bound
   `Real.rpow_two_qaryEntropyBase_le`, constructs the $k$-layer spherical test function
   `CodingTheory.sphericalLayerTestFn`, and proves `CodingTheory.mrrw_first_bound_zmod_two`,
   `CodingTheory.mrrw_first_bound`, and `Finset.mrrw_first_bound_symmDiff`.

## Main declarations

- `CodingTheory.hammingLPBound_le_of_krawtchouk_le`, `CodingTheory.delsarte_lp_bound`,
  `CodingTheory.delsarte_lp_bound_evenWeight_fin_three`
- `CodingTheory.hypercubeAdjSum`, `CodingTheory.hypercubeAdjSum_def`,
  `CodingTheory.hypercubeAdjSum_apply`, `CodingTheory.hypercube_spectral_code_bound`,
  `CodingTheory.hypercube_spectral_code_bound_supp`
- `Real.mrrwFirstRate`, `Real.mrrwFirstRate_eq_lp1Bound`, `Real.mrrwFirstRate_def`,
  `Real.mrrwFirstRate_zero`, `Real.mrrwFirstRate_inv_two`, `Real.mrrwFirstRate_half`,
  `Real.mrrwFirstRate_nonneg`, `Real.mrrwFirstRate_le_one`, `Real.mrrwFirstRate_continuousOn`,
  `Real.mrrwFirstRate_strictAntiOn`, `Real.rpow_two_qaryEntropyBase_le`
- `CodingTheory.sphericalLayerTestFn`, `CodingTheory.sphericalLayerTestFn_def`,
  `CodingTheory.sphericalLayerTestFn_apply`, `CodingTheory.sphericalLayerTestFn_nonneg`,
  `CodingTheory.exists_sphericalLayerTestFn_pos`,
  `CodingTheory.mul_cos_le_hypercubeAdjSum_sphericalLayerTestFn`
- `CodingTheory.mrrw_first_bound_zmod_two`, `CodingTheory.mrrw_first_bound`,
  `Finset.mrrw_first_bound_symmDiff`

## References

* Philippe Delsarte, *An algebraic approach to the association schemes of coding theory*,
  Philips Res. Rep. Suppl. (1973).
* Robert J. McEliece, Eugene R. Rodemich, Howard Rumsey, and Lloyd R. Welch,
  *New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities*,
  IEEE Trans. Inform. Theory 23 (1977), 157–166.
* Michael Navon and Alex Samorodnitsky,
  *Linear programming bounds for codes via a covering argument*,
  Discrete Comput. Geom. 41 (2009), 199–209.
* Florence J. MacWilliams and Neil J. A. Sloane,
  *The Theory of Error-Correcting Codes*, North-Holland, 1977.
-/

public section

open Filter Finset
open scoped Topology symmDiff

/-! ### 1. General $q$-ary Delsarte Linear Programming Bound -/

namespace CodingTheory

open TauCeti

section DelsarteLP

/-- **Weak duality for the Hamming linear program with Krawtchouk multipliers**: for `1 ≤ q`,
any Krawtchouk coefficients `α : ℕ → ℝ` with `0 < α 0`, `∀ j ∈ Finset.Icc 1 n, 0 ≤ α j`, and
`P(w) = ∑ j ≤ n, α j * K_j(w) ≤ 0` for `d ≤ w ≤ n` satisfy `hammingLPBound q n d ≤ P(0) / α 0`. -/
theorem hammingLPBound_le_of_krawtchouk_le {q n d : ℕ} (hq : 1 ≤ q) {α : ℕ → ℝ}
    (hα0 : 0 < α 0) (hα_nonneg : ∀ j ∈ Finset.Icc 1 n, 0 ≤ α j)
    (hpoly : ∀ w ∈ Finset.Icc d n,
      ∑ j ∈ Finset.range (n + 1), α j * (krawtchouk q n j w : ℝ) ≤ 0) :
    hammingLPBound q n d ≤
      (∑ j ∈ Finset.range (n + 1), α j * (krawtchouk q n j 0 : ℝ)) / α 0 := by
  obtain ⟨B₀, hB₀, -⟩ := exists_sum_eq_hammingLPBound hq n d
  rw [hammingLPBound_def]
  refine csSup_le ⟨∑ i, B₀ i, B₀, hB₀, rfl⟩ ?_
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨hB0, hBvan, hBnn, hBdual⟩ := isHammingLPFeasible_iff.mp hB
  let P : ℕ → ℝ := fun w ↦ ∑ j ∈ Finset.range (n + 1), α j * (krawtchouk q n j w : ℝ)
  let S : ℝ :=
    ∑ j ∈ Finset.range (n + 1), α j * ∑ i : Fin (n + 1), B i * (krawtchouk q n j i.val : ℝ)
  have hS_lower : α 0 * ∑ i : Fin (n + 1), B i ≤ S := by
    have hsplit :
        S = α 0 * ∑ i : Fin (n + 1), B i * (krawtchouk q n 0 i.val : ℝ) +
          ∑ j ∈ Finset.Ico 1 (n + 1),
            α j * ∑ i : Fin (n + 1), B i * (krawtchouk q n j i.val : ℝ) := by
      dsimp [S]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have hj0 :
        α 0 * ∑ i : Fin (n + 1), B i * (krawtchouk q n 0 i.val : ℝ) =
          α 0 * ∑ i : Fin (n + 1), B i := by
      simp [krawtchouk_zero]
    have hrest :
        0 ≤ ∑ j ∈ Finset.Ico 1 (n + 1),
          α j * ∑ i : Fin (n + 1), B i * (krawtchouk q n j i.val : ℝ) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj.1, Nat.lt_succ_iff.mp hj.2⟩
      exact mul_nonneg (hα_nonneg j hj_mem) (hBdual ⟨j, hj.2⟩)
    rw [hsplit, hj0]
    linarith
  have hS_eq : S = ∑ i : Fin (n + 1), B i * P i.val := by
    dsimp [S, P]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_upper : S ≤ P 0 := by
    rw [hS_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
      Fin.val_zero, hB0, one_mul]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), B i * P i.val ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hi_ne : i ≠ 0 := Finset.ne_of_mem_erase hi
      have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi_ne)
      rcases lt_or_ge i.val d with hid | hdi
      · simp [hBvan i hi1 hid]
      · exact mul_nonpos_of_nonneg_of_nonpos (hBnn i)
          (hpoly i.val (Finset.mem_Icc.mpr ⟨hdi, Nat.lt_succ_iff.mp i.isLt⟩))
    linarith
  rw [mul_comm] at hS_lower
  exact (le_div_iff₀ hα0).mpr (hS_lower.trans hS_upper)

/-- **General $q$-ary Delsarte linear programming bound**: for any finite code `B ⊆ ι → Ω` over a
nonempty finite alphabet `Ω` with pairwise Hamming distance at least `d` between distinct codewords,
and any nonnegative Krawtchouk coefficients `α` on `0, …, |ι|` with `0 < α 0` whose Krawtchouk
polynomial evaluation `P(w) = ∑ j ≤ |ι|, α j * K_j(w)` is nonpositive for all `d ≤ w ≤ |ι|`,
one has `|B| ≤ P(0) / α 0`. -/
theorem delsarte_lp_bound {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {B : Finset (ι → Ω)} {d : ℕ} {α : ℕ → ℝ}
    (hB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ hammingDist x y)
    (hα0 : 0 < α 0)
    (hα_nonneg : ∀ j ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ α j)
    (hpoly : ∀ w ∈ Finset.Icc d (Fintype.card ι),
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (krawtchouk (Fintype.card Ω) (Fintype.card ι) j w : ℝ) ≤ 0) :
    (B.card : ℝ) ≤
      (∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (krawtchouk (Fintype.card Ω) (Fintype.card ι) j 0 : ℝ)) / α 0 := by
  have hcard_le :
      (B.card : ℝ) ≤ (maxHammingCodeCard (Fintype.card Ω) (Fintype.card ι) d : ℝ) := by
    exact_mod_cast card_le_maxHammingCodeCard hB rfl rfl
  exact hcard_le.trans ((maxHammingCodeCard_le_hammingLPBound Fintype.card_pos _ _).trans
    (hammingLPBound_le_of_krawtchouk_le Fintype.card_pos hα0 hα_nonneg hpoly))

/-- **Sharpness witness for `CodingTheory.delsarte_lp_bound`**: on `Fin 3 → ZMod 2`, the even-weight
binary parity-check code `B = {x | ∑ i, x i = 0}` has size `4`, minimum distance `≥ 2`, and
attains equality (`4 = 4`) in Delsarte's LP bound with `α 0 = 1`, `α 1 = 1`, and `α j = 0` for
`j ≥ 2`. -/
theorem delsarte_lp_bound_evenWeight_fin_three :
    ∃ (B : Finset (Fin 3 → ZMod 2)) (α : ℕ → ℝ),
      B = (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ ∑ i, x i = 0) ∧
      α = (fun j ↦ if j ≤ 1 then 1 else 0) ∧
      B.card = 4 ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 2 ≤ hammingDist x y) ∧
      0 < α 0 ∧
      (∀ j ∈ Finset.Icc 1 (Fintype.card (Fin 3)), 0 ≤ α j) ∧
      (∀ w ∈ Finset.Icc 2 (Fintype.card (Fin 3)),
        ∑ j ∈ Finset.range (Fintype.card (Fin 3) + 1),
          α j * (krawtchouk (Fintype.card (ZMod 2)) (Fintype.card (Fin 3)) j w : ℝ) ≤ 0) ∧
      (B.card : ℝ) =
        (∑ j ∈ Finset.range (Fintype.card (Fin 3) + 1),
          α j * (krawtchouk (Fintype.card (ZMod 2)) (Fintype.card (Fin 3)) j 0 : ℝ)) / α 0 := by
  let B : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun x ↦ ∑ i, x i = 0
  let α : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 0
  have hcard : B.card = 4 := by decide
  have hdist : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 2 ≤ hammingDist x y := by decide
  have hα0 : 0 < α 0 := by norm_num [α]
  have hα_nn : ∀ j ∈ Finset.Icc 1 (Fintype.card (Fin 3)), 0 ≤ α j := by
    intro j _
    dsimp [α]
    split_ifs <;> norm_num
  have hpoly : ∀ w ∈ Finset.Icc 2 (Fintype.card (Fin 3)),
      ∑ j ∈ Finset.range (Fintype.card (Fin 3) + 1),
        α j * (krawtchouk (Fintype.card (ZMod 2)) (Fintype.card (Fin 3)) j w : ℝ) ≤ 0 := by
    intro w hw
    rw [Fintype.card_fin] at hw ⊢
    rw [ZMod.card]
    rw [Finset.mem_Icc] at hw
    have hw_cases : w = 2 ∨ w = 3 := by omega
    rcases hw_cases with rfl | rfl
    · simp [α, Finset.sum_range_succ, krawtchouk_def]
      norm_num
    · simp [α, Finset.sum_range_succ, krawtchouk_def]
  have hlp := delsarte_lp_bound hdist hα0 hα_nn hpoly
  have hrhs :
      (∑ j ∈ Finset.range (Fintype.card (Fin 3) + 1),
        α j * (krawtchouk (Fintype.card (ZMod 2)) (Fintype.card (Fin 3)) j 0 : ℝ)) / α 0 = 4 := by
    rw [Fintype.card_fin, ZMod.card]
    simp [α, Finset.sum_range_succ, krawtchouk_def]
    norm_num
  have hlhs : (B.card : ℝ) = 4 := by exact_mod_cast hcard
  refine ⟨B, α, rfl, rfl, hcard, hdist, hα0, hα_nn, hpoly, ?_⟩
  linarith [hlp, hrhs, hlhs]

end DelsarteLP

/-! ### 2. Walsh–Fourier Spectral Covering Bound on the Hypercube -/

section SpectralCovering

/-- The hypercube adjacency operator `(A f)(x) = ∑ i, f (x + e_i)` on `(ι → ZMod 2) → ℝ`. -/
@[expose]
def hypercubeAdjSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  ∑ i : ι, f (x + Pi.single i 1)

/-- Definitional expansion of `CodingTheory.hypercubeAdjSum`. -/
theorem hypercubeAdjSum_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    hypercubeAdjSum f x = ∑ i : ι, f (x + Pi.single i 1) :=
  rfl

/-- Evaluation of `CodingTheory.hypercubeAdjSum` at a point `x : ι → ZMod 2`. -/
@[simp, grind =]
theorem hypercubeAdjSum_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    hypercubeAdjSum f x = ∑ i : ι, f (x + Pi.single i 1) :=
  rfl

private def walshChar {ι : Type*} [Fintype ι] (z x : ι → ZMod 2) : ℝ :=
  ∏ i : ι, if z i ≠ 0 ∧ x i ≠ 0 then -1 else 1

private lemma walshChar_comm {ι : Type*} [Fintype ι] (z x : ι → ZMod 2) :
    walshChar z x = walshChar x z := by
  simp only [walshChar, and_comm]

private lemma walshChar_zero_left {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    walshChar 0 x = 1 := by
  simp [walshChar]

private lemma zmod_two_walsh_factor_add (a b c : ZMod 2) :
    (if a ≠ 0 ∧ b + c ≠ 0 then (-1 : ℝ) else 1) =
      (if a ≠ 0 ∧ b ≠ 0 then (-1 : ℝ) else 1) * (if a ≠ 0 ∧ c ≠ 0 then (-1 : ℝ) else 1) := by
  have hz1 : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1ne : (1 : ZMod 2) ≠ 0 := by decide
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0 <;> by_cases hc : c = 0
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · have hb1 : b = 1 := hz1 b hb
      have hc1 : c = 1 := hz1 c hc
      subst hb1 hc1
      simp [ha, h11, h1ne]

private lemma walshChar_add {ι : Type*} [Fintype ι] (z x y : ι → ZMod 2) :
    walshChar z (x + y) = walshChar z x * walshChar z y := by
  simp only [walshChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact zmod_two_walsh_factor_add (z i) (x i) (y i)

private lemma sum_walshChar {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, walshChar z x =
      if z = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have hprod :
      ∑ x : ι → ZMod 2, walshChar z x =
        ∏ i : ι, ∑ a : ZMod 2, (if z i ≠ 0 ∧ a ≠ 0 then (-1 : ℝ) else 1) :=
    (Fintype.prod_sum fun i a ↦ if z i ≠ 0 ∧ a ≠ 0 then (-1 : ℝ) else 1).symm
  rw [hprod]
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, ne_eq, Pi.zero_apply, not_true_eq_false, false_and,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      Finset.prod_const]
    norm_num
  · simp only [hz, ↓reduceIte]
    have hex : ∃ i : ι, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp only [hi₀, ne_eq, not_false_eq_true, true_and, huniv]
    rw [Finset.sum_pair (by decide)]
    norm_num

private lemma sum_walshChar_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) :
    ∑ i : ι, walshChar z (Pi.single i 1) =
      (Fintype.card ι : ℝ) - 2 * (hammingNorm z : ℝ) := by
  have hterm : ∀ i : ι,
      walshChar z (Pi.single i (1 : ZMod 2)) = if z i ≠ 0 then (-1 : ℝ) else 1 := fun i ↦ by
    rw [walshChar]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  have hite : ∀ i : ι,
      (if z i ≠ 0 then (-1 : ℝ) else 1) = 1 - 2 * (if z i ≠ 0 then (1 : ℝ) else 0) :=
    fun i ↦ by split_ifs <;> norm_num
  simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum]
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  simp

private lemma zmod_two_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h (x i)

private lemma zmod_two_neg_eq {ι : Type*} (x : ι → ZMod 2) : -x = x := by
  ext i
  have h : ∀ a : ZMod 2, -a = a := by decide
  exact h (x i)

private def walshTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) : ℝ :=
  ∑ x : ι → ZMod 2, f x * walshChar y x

private lemma walshTransform_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) :
    walshTransform f 0 = ∑ x : ι → ZMod 2, f x := by
  simp [walshTransform, walshChar_zero_left]

private lemma walshTransform_autocorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) :
    walshTransform (fun z ↦ ∑ x : ι → ZMod 2, f x * f (x + z)) y =
      walshTransform f y ^ 2 := by
  dsimp only [walshTransform]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ι → ZMod 2,
      ∑ z : ι → ZMod 2, f x * f (x + z) * walshChar y z =
        f x * walshChar y x * ∑ u : ι → ZMod 2, f u * walshChar y u := fun x ↦ by
    have hstep :
        ∑ z : ι → ZMod 2, f x * f (x + z) * walshChar y z =
          f x * ∑ z : ι → ZMod 2, f (x + z) * walshChar y z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    have hsub : ∀ z : ι → ZMod 2,
        f (x + z) * walshChar y z = f (x + z) * walshChar y (x + (x + z)) := fun z ↦ by
      rw [← add_assoc, zmod_two_add_self, zero_add]
    have hre :
        ∑ z : ι → ZMod 2, f (x + z) * walshChar y z =
          ∑ u : ι → ZMod 2, f u * walshChar y (x + u) := by
      simp_rw [hsub]
      exact Equiv.sum_comp (Equiv.addLeft x) (fun u ↦ f u * walshChar y (x + u))
    rw [hstep, hre, mul_assoc]
    congr 1
    simp_rw [walshChar_add]
    calc
      ∑ u : ι → ZMod 2, f u * (walshChar y x * walshChar y u)
          = ∑ u : ι → ZMod 2, walshChar y x * (f u * walshChar y u) :=
        Finset.sum_congr rfl fun u _ ↦ by ring
      _ = walshChar y x * ∑ u : ι → ZMod 2, f u * walshChar y u := (Finset.mul_sum _ _ _).symm
  simp_rw [hinner, ← Finset.sum_mul, sq]

private lemma walshTransform_hypercubeAdjSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) :
    walshTransform (hypercubeAdjSum h) y =
      ((Fintype.card ι : ℝ) - 2 * (hammingNorm y : ℝ)) * walshTransform h y := by
  dsimp only [walshTransform]
  simp_rw [hypercubeAdjSum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ i : ι,
      ∑ z : ι → ZMod 2, h (z + Pi.single i (1 : ZMod 2)) * walshChar y z =
        walshChar y (Pi.single i 1) * ∑ w : ι → ZMod 2, h w * walshChar y w := fun i ↦ by
    set e : ι → ZMod 2 := Pi.single i (1 : ZMod 2)
    have hsub : ∀ z : ι → ZMod 2,
        h (z + e) * walshChar y z = h (z + e) * walshChar y ((z + e) + e) := fun z ↦ by
      rw [add_assoc, zmod_two_add_self, add_zero]
    have hre :
        ∑ z : ι → ZMod 2, h (z + e) * walshChar y z =
          ∑ w : ι → ZMod 2, h w * walshChar y (w + e) := by
      simp_rw [hsub]
      exact Equiv.sum_comp (Equiv.addRight e) (fun w ↦ h w * walshChar y (w + e))
    rw [hre]
    simp_rw [walshChar_add]
    calc
      ∑ w : ι → ZMod 2, h w * (walshChar y w * walshChar y e)
          = ∑ w : ι → ZMod 2, walshChar y e * (h w * walshChar y w) :=
        Finset.sum_congr rfl fun w _ ↦ by ring
      _ = walshChar y e * ∑ w : ι → ZMod 2, h w * walshChar y w := (Finset.mul_sum _ _ _).symm
  simp_rw [hinner, ← Finset.sum_mul, sum_walshChar_single]

/-- **Navon–Samorodnitsky hypercube spectral covering bound**: for any nonnegative function
`f : (ι → ZMod 2) → ℝ` with `∃ x, 0 < f x` and `μ * f x ≤ hypercubeAdjSum f x` wherever
`f x ≠ 0`, every code `B` in `ι → ZMod 2` of minimum Hamming distance `≥ d ≥ 0` with
`|ι| - 2 * d < μ` satisfies `|B| ≤ (2 * d / (μ - (|ι| - 2 * d))) * ((∑ f) ^ 2 / ∑ f ^ 2)`. -/
theorem hypercube_spectral_code_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ZMod 2) → ℝ} {μ d : ℝ} {B : Finset (ι → ZMod 2)}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_pos : ∃ x, 0 < f x)
    (heig : ∀ x, f x ≠ 0 → μ * f x ≤ hypercubeAdjSum f x)
    (hd0 : 0 ≤ d) (hμ : (Fintype.card ι : ℝ) - 2 * d < μ)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ (hammingDist x y : ℝ)) :
    (B.card : ℝ) ≤
      (2 * d / (μ - ((Fintype.card ι : ℝ) - 2 * d))) *
        ((∑ x, f x) ^ 2 / ∑ x, f x ^ 2) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hf_sq_pos : 0 < ∑ x : ι → ZMod 2, f x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := hf_pos
    exact lt_of_lt_of_le (sq_pos_of_pos hx₀)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (f x)) (Finset.mem_univ x₀))
  have hden_pos : 0 < μ - (n - 2 * d) := sub_pos.mpr hμ
  by_cases hBne : B.Nonempty
  · have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
    have hμf : ∀ x : ι → ZMod 2, μ * f x ≤ hypercubeAdjSum f x := fun x ↦ by
      by_cases hx : f x = 0
      · rw [hx, mul_zero, hypercubeAdjSum_apply]
        exact Finset.sum_nonneg fun i _ ↦ hf_nn _
      · exact heig x hx
    let h : (ι → ZMod 2) → ℝ := fun z ↦ ∑ x : ι → ZMod 2, f x * f (x + z)
    have hh_nn : ∀ z, 0 ≤ h z := fun z ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf_nn x) (hf_nn (x + z))
    have hh_zero : h 0 = ∑ x : ι → ZMod 2, f x ^ 2 := by
      simp [h, sq]
    have hh_eig : ∀ z, μ * h z ≤ hypercubeAdjSum h z := fun z ↦ by
      dsimp [hypercubeAdjSum, h]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      have h1 : μ * f (x + z) ≤ ∑ i : ι, f (x + z + Pi.single i 1) := hμf (x + z)
      have h2 := mul_le_mul_of_nonneg_left h1 (hf_nn x)
      calc
        μ * (f x * f (x + z)) = f x * (μ * f (x + z)) := by ring
        _ ≤ f x * ∑ i : ι, f (x + z + Pi.single i 1) := h2
        _ = f x * ∑ i : ι, f (x + (z + Pi.single i 1)) := by simp only [add_assoc]
    let c : (ι → ZMod 2) → ℝ := fun z ↦ hypercubeAdjSum h z - (n - 2 * d) * h z
    have hc_nn : ∀ z, 0 ≤ c z := fun z ↦ by
      have h1 : (n - 2 * d) * h z ≤ μ * h z :=
        mul_le_mul_of_nonneg_right hμ.le (hh_nn z)
      linarith [hh_eig z]
    have hc_zero : (μ - (n - 2 * d)) * ∑ x : ι → ZMod 2, f x ^ 2 ≤ c 0 := by
      rw [← hh_zero]
      dsimp only [c]
      linarith [hh_eig 0]
    have hh_walsh : ∀ y : ι → ZMod 2,
        walshTransform h y = walshTransform f y ^ 2 := fun y ↦
      walshTransform_autocorr f y
    have hAh_walsh : ∀ y : ι → ZMod 2,
        walshTransform (hypercubeAdjSum h) y =
          (n - 2 * (hammingNorm y : ℝ)) * walshTransform f y ^ 2 := fun y ↦ by
      rw [walshTransform_hypercubeAdjSum h y, hh_walsh y]
    have hc_walsh : ∀ y : ι → ZMod 2,
        ∑ z : ι → ZMod 2, c z * walshChar z y =
          (2 * d - 2 * (hammingNorm y : ℝ)) * walshTransform f y ^ 2 := fun y ↦ by
      have hh_y : ∑ z : ι → ZMod 2, h z * walshChar z y = walshTransform f y ^ 2 := by
        simpa [walshTransform, walshChar_comm] using hh_walsh y
      have hAh_y : ∑ z : ι → ZMod 2, hypercubeAdjSum h z * walshChar z y =
          (n - 2 * (hammingNorm y : ℝ)) * walshTransform f y ^ 2 := by
        simpa [walshTransform, walshChar_comm] using hAh_walsh y
      simp_rw [c, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        hAh_y, hh_y]
      ring
    have hlow : c 0 * (B.card : ℝ) ^ 2 ≤
        ∑ z : ι → ZMod 2, c z * (∑ b ∈ B, walshChar z b) ^ 2 := by
      have h0 : c 0 * (B.card : ℝ) ^ 2 = c 0 * (∑ b ∈ B, walshChar 0 b) ^ 2 := by
        simp [walshChar_zero_left]
      rw [h0]
      exact Finset.single_le_sum
        (f := fun z ↦ c z * (∑ b ∈ B, walshChar z b) ^ 2)
        (fun z _ ↦ mul_nonneg (hc_nn z) (sq_nonneg _)) (Finset.mem_univ 0)
    have hup :
        ∑ z : ι → ZMod 2, c z * (∑ b ∈ B, walshChar z b) ^ 2 ≤
          (B.card : ℝ) * (2 * d * (∑ x : ι → ZMod 2, f x) ^ 2) := by
      have hexp :
          ∑ z : ι → ZMod 2, c z * (∑ b ∈ B, walshChar z b) ^ 2 =
            ∑ b₁ ∈ B, ∑ b₂ ∈ B,
              (2 * d - 2 * (hammingNorm (b₁ + b₂) : ℝ)) *
                walshTransform f (b₁ + b₂) ^ 2 := by
        have h1 : ∀ z : ι → ZMod 2,
            c z * (∑ b ∈ B, walshChar z b) ^ 2 =
              ∑ b₁ ∈ B, ∑ b₂ ∈ B, c z * walshChar z (b₁ + b₂) := fun z ↦ by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [walshChar_add]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ ↦ hc_walsh (b₁ + b₂)
      rw [hexp]
      have hdiag : ∀ b₁ ∈ B,
          ∑ b₂ ∈ B, (2 * d - 2 * (hammingNorm (b₁ + b₂) : ℝ)) *
              walshTransform f (b₁ + b₂) ^ 2 ≤
            2 * d * (∑ x : ι → ZMod 2, f x) ^ 2 := fun b₁ hb₁ ↦ by
        rw [← Finset.add_sum_erase _ _ hb₁]
        have hself :
            (2 * d - 2 * (hammingNorm (b₁ + b₁) : ℝ)) *
                walshTransform f (b₁ + b₁) ^ 2 =
              2 * d * (∑ x : ι → ZMod 2, f x) ^ 2 := by
          rw [zmod_two_add_self, hammingNorm_zero, walshTransform_zero]
          ring
        have hoff :
            ∑ b₂ ∈ B.erase b₁,
              (2 * d - 2 * (hammingNorm (b₁ + b₂) : ℝ)) *
                walshTransform f (b₁ + b₂) ^ 2 ≤ 0 := by
          refine Finset.sum_nonpos fun b₂ hb₂ ↦ ?_
          have hne : b₁ ≠ b₂ := (Finset.mem_erase.mp hb₂).1.symm
          have hb₂B : b₂ ∈ B := (Finset.mem_erase.mp hb₂).2
          have hd_le : d ≤ (hammingNorm (b₁ + b₂) : ℝ) := by
            have hd := hB b₁ hb₁ b₂ hb₂B hne
            rwa [hammingDist_eq_hammingNorm, zmod_two_neg_eq] at hd
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith
      calc
        ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            (2 * d - 2 * (hammingNorm (b₁ + b₂) : ℝ)) * walshTransform f (b₁ + b₂) ^ 2
            ≤ ∑ _b₁ ∈ B, (2 * d * (∑ x : ι → ZMod 2, f x) ^ 2) :=
          Finset.sum_le_sum hdiag
        _ = (B.card : ℝ) * (2 * d * (∑ x : ι → ZMod 2, f x) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcomb :
        (μ - (n - 2 * d)) * (∑ x : ι → ZMod 2, f x ^ 2) * (B.card : ℝ) ^ 2 ≤
          (B.card : ℝ) * (2 * d * (∑ x : ι → ZMod 2, f x) ^ 2) :=
      (mul_le_mul_of_nonneg_right hc_zero (sq_nonneg _)).trans (hlow.trans hup)
    have hmul :
        (B.card : ℝ) * ((μ - (n - 2 * d)) * ∑ x : ι → ZMod 2, f x ^ 2) ≤
          2 * d * (∑ x : ι → ZMod 2, f x) ^ 2 := by
      have hpos : 0 < (B.card : ℝ) := hBpos
      nlinarith
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hden_pos hf_sq_pos)]
    exact hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    simp only [hBne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (by linarith) hden_pos.le)
      (div_nonneg (sq_nonneg _) hf_sq_pos.le)

/-- Support-size corollary of `CodingTheory.hypercube_spectral_code_bound`: replacing
`(∑ f)^2 / ∑ f^2` by `|(supp f)|` via Cauchy–Schwarz yields
`|B| ≤ (2 * d / (μ - (|ι| - 2 * d))) * |(Finset.univ.filter fun x ↦ f x ≠ 0)|`. -/
theorem hypercube_spectral_code_bound_supp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ZMod 2) → ℝ} {μ d : ℝ} {B : Finset (ι → ZMod 2)}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_pos : ∃ x, 0 < f x)
    (heig : ∀ x, f x ≠ 0 → μ * f x ≤ hypercubeAdjSum f x)
    (hd0 : 0 ≤ d) (hμ : (Fintype.card ι : ℝ) - 2 * d < μ)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ (hammingDist x y : ℝ)) :
    (B.card : ℝ) ≤
      (2 * d / (μ - ((Fintype.card ι : ℝ) - 2 * d))) *
        ((Finset.univ.filter fun x ↦ f x ≠ 0).card : ℝ) := by
  let S : Finset (ι → ZMod 2) := Finset.univ.filter fun x ↦ f x ≠ 0
  have hf_sq_pos : 0 < ∑ x : ι → ZMod 2, f x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := hf_pos
    exact lt_of_lt_of_le (sq_pos_of_pos hx₀)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (f x)) (Finset.mem_univ x₀))
  have hsum_f : ∑ x : ι → ZMod 2, f x = ∑ x ∈ S, 1 * f x := by
    simp_rw [one_mul]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    exact hx
  have hsum_f_sq : ∑ x : ι → ZMod 2, f x ^ 2 = ∑ x ∈ S, f x ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    simp [hx]
  have hcs : (∑ x : ι → ZMod 2, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x : ι → ZMod 2, f x ^ 2 := by
    rw [hsum_f, hsum_f_sq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) f
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hratio : (∑ x : ι → ZMod 2, f x) ^ 2 / ∑ x : ι → ZMod 2, f x ^ 2 ≤ (S.card : ℝ) :=
    (div_le_iff₀ hf_sq_pos).mpr (by linarith)
  have hpref : 0 ≤ 2 * d / (μ - ((Fintype.card ι : ℝ) - 2 * d)) :=
    div_nonneg (by linarith) (sub_pos.mpr hμ).le
  exact (hypercube_spectral_code_bound hf_nn hf_pos heig hd0 hμ hB).trans
    (mul_le_mul_of_nonneg_left hratio hpref)

end SpectralCovering

end CodingTheory

/-! ### 3. First MRRW Rate, Entropy Tangent Bound, and First MRRW Theorem -/

namespace Real

section MRRWRate

/-- The First McEliece–Rodemich–Rumsey–Welch (MRRW) asymptotic rate function
`R_MRRW(δ) = H_2(1 / 2 - √(δ (1 - δ)))`, defined canonically via `Real.lp1Bound 2 δ`. -/
@[expose, pp_nodot]
noncomputable def mrrwFirstRate (δ : ℝ) : ℝ :=
  lp1Bound 2 δ

/-- Bridge to the general real-parameter first LP bound `Real.lp1Bound 2`. -/
theorem mrrwFirstRate_eq_lp1Bound (δ : ℝ) :
    mrrwFirstRate δ = lp1Bound 2 δ :=
  rfl

/-- Definitional expansion of `Real.mrrwFirstRate`. -/
theorem mrrwFirstRate_def (δ : ℝ) :
    mrrwFirstRate δ = qaryEntropyBase 2 (1 / 2 - sqrt (δ * (1 - δ))) := by
  rw [mrrwFirstRate_eq_lp1Bound, lp1Bound_def, lp1Arg_def, ← qaryEntropyReal_natCast 2]
  have harg :
      ((2 : ℝ) - 1 - (2 - 2) * δ - 2 * sqrt ((2 - 1) * δ * (1 - δ))) / 2 =
        1 / 2 - sqrt (δ * (1 - δ)) := by
    have hrad : ((2 : ℝ) - 1) * δ * (1 - δ) = δ * (1 - δ) := by ring
    rw [hrad]; ring
  rw [harg]
  simp

/-- At relative distance `δ = 0`, `mrrwFirstRate 0 = 1`. -/
@[simp, grind =]
theorem mrrwFirstRate_zero : mrrwFirstRate 0 = 1 := by
  rw [mrrwFirstRate_eq_lp1Bound]
  exact lp1Bound_zero (by norm_num)

/-- At relative distance `δ = 2⁻¹`, `mrrwFirstRate 2⁻¹ = 0`. -/
@[simp, grind =]
theorem mrrwFirstRate_inv_two : mrrwFirstRate 2⁻¹ = 0 := by
  rw [mrrwFirstRate_eq_lp1Bound, show (2⁻¹ : ℝ) = (2 - 1) / 2 by norm_num]
  exact lp1Bound_plotkinThreshold (by norm_num)

/-- At relative distance `δ = 1 / 2`, `mrrwFirstRate (1 / 2) = 0`. -/
@[grind =]
theorem mrrwFirstRate_half : mrrwFirstRate (1 / 2) = 0 := by simp

/-- On `[0, 1 / 2]`, `mrrwFirstRate` is nonnegative. -/
theorem mrrwFirstRate_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    0 ≤ mrrwFirstRate δ := by
  rw [mrrwFirstRate_eq_lp1Bound]
  exact lp1Bound_nonneg (by norm_num) ⟨hδ0, hδ1.trans_eq (by norm_num)⟩

/-- On `[0, 1 / 2]`, `mrrwFirstRate` is at most `1`. -/
theorem mrrwFirstRate_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    mrrwFirstRate δ ≤ 1 := by
  rw [mrrwFirstRate_eq_lp1Bound]
  exact lp1Bound_le_one (by norm_num) ⟨hδ0, hδ1.trans_eq (by norm_num)⟩

/-- On `[0, 1 / 2]`, `mrrwFirstRate` is continuous. -/
theorem mrrwFirstRate_continuousOn : ContinuousOn mrrwFirstRate (Set.Icc 0 (1 / 2)) :=
  (lp1Bound_continuousOn 2 (Set.Icc 0 (1 / 2))).congr fun _ _ ↦ rfl

/-- On `[0, 1 / 2]`, `mrrwFirstRate` is strictly decreasing. -/
theorem mrrwFirstRate_strictAntiOn : StrictAntiOn mrrwFirstRate (Set.Icc 0 (1 / 2)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hq : (1 : ℝ) / 2 = (2 - 1) / 2 := by norm_num
  exact lp1Bound_strictAntiOn (by norm_num)
    ⟨hδ₁.1, hδ₁.2.trans_eq hq⟩ ⟨hδ₂.1, hδ₂.2.trans_eq hq⟩ hlt

/-- **Weighted AM–GM binary entropy tangent bound**: for all `x ∈ (0, 1)` and `z > 0`,
`2 ^ H_2(x) ≤ (1 + z) * z ^ (-x)`. -/
theorem rpow_two_qaryEntropyBase_le {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    (2 : ℝ) ^ qaryEntropyBase 2 x ≤ (1 + z) * z ^ (-x) := by
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  have heq : (2 : ℝ) ^ qaryEntropyBase 2 x = x ^ (-x) * (1 - x) ^ (-(1 - x)) := by
    refine log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
    rw [log_rpow (by norm_num), log_mul (by positivity) (by positivity),
      log_rpow hx0, log_rpow hx1_pos, qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, logb]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, log_one]
    field_simp [hlog2]
    ring
  have hamgm := geom_mean_le_arith_mean2_weighted hx0.le hx1_pos.le
    (div_nonneg hz.le hx0.le) (div_nonneg zero_le_one hx1_pos.le) (by ring)
  have harith : x * (z / x) + (1 - x) * (1 / (1 - x)) = 1 + z := by
    field_simp [hx0.ne', hx1_pos.ne']
    ring
  have hgeom : (z / x) ^ x * (1 / (1 - x)) ^ (1 - x) =
      z ^ x * (x ^ (-x) * (1 - x) ^ (-(1 - x))) := by
    rw [div_rpow hz.le hx0.le, one_div, inv_rpow hx1_pos.le, div_eq_mul_inv,
      ← rpow_neg hx0.le, ← rpow_neg hx1_pos.le]
    ring
  rw [harith, hgeom] at hamgm
  have hmul := mul_le_mul_of_nonneg_right hamgm (rpow_nonneg hz.le (-x))
  have hzx : z ^ x * (x ^ (-x) * (1 - x) ^ (-(1 - x))) * z ^ (-x) =
      x ^ (-x) * (1 - x) ^ (-(1 - x)) := by
    calc
      z ^ x * (x ^ (-x) * (1 - x) ^ (-(1 - x))) * z ^ (-x)
          = (z ^ x * z ^ (-x)) * (x ^ (-x) * (1 - x) ^ (-(1 - x))) := by ring
      _ = z ^ (x + -x) * (x ^ (-x) * (1 - x) ^ (-(1 - x))) := by rw [← rpow_add hz]
      _ = x ^ (-x) * (1 - x) ^ (-(1 - x)) := by simp
  rw [hzx, ← heq] at hmul
  exact hmul

end MRRWRate

end Real

namespace CodingTheory

open TauCeti

section MRRWFirstBound

/-- The $k$-layer spherical test function on `ι → ZMod 2`, supported on Hamming weights
`a + 1 ≤ hammingNorm x ≤ a + k` with binomial inverse square-root normalization and discrete
Dirichlet sine profile. -/
@[expose]
noncomputable def sphericalLayerTestFn {ι : Type*} [Fintype ι] (a k : ℕ)
    (x : ι → ZMod 2) : ℝ :=
  if a + 1 ≤ hammingNorm x ∧ hammingNorm x ≤ a + k then
    ((Fintype.card ι).choose (hammingNorm x) : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.sin (Real.pi * ((hammingNorm x - a : ℕ) : ℝ) / ((k : ℝ) + 1))
  else 0

/-- Definitional expansion of `CodingTheory.sphericalLayerTestFn`. -/
theorem sphericalLayerTestFn_def {ι : Type*} [Fintype ι] (a k : ℕ) (x : ι → ZMod 2) :
    sphericalLayerTestFn a k x =
      if a + 1 ≤ hammingNorm x ∧ hammingNorm x ≤ a + k then
        ((Fintype.card ι).choose (hammingNorm x) : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.sin (Real.pi * ((hammingNorm x - a : ℕ) : ℝ) / ((k : ℝ) + 1))
      else 0 :=
  rfl

/-- Evaluation of `CodingTheory.sphericalLayerTestFn` at `x : ι → ZMod 2`. -/
@[simp, grind =]
theorem sphericalLayerTestFn_apply {ι : Type*} [Fintype ι] (a k : ℕ) (x : ι → ZMod 2) :
    sphericalLayerTestFn a k x =
      if a + 1 ≤ hammingNorm x ∧ hammingNorm x ≤ a + k then
        ((Fintype.card ι).choose (hammingNorm x) : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.sin (Real.pi * ((hammingNorm x - a : ℕ) : ℝ) / ((k : ℝ) + 1))
      else 0 :=
  rfl

/-- `CodingTheory.sphericalLayerTestFn` is nonnegative everywhere. -/
theorem sphericalLayerTestFn_nonneg {ι : Type*} [Fintype ι] (a k : ℕ) (x : ι → ZMod 2) :
    0 ≤ sphericalLayerTestFn a k x := by
  rw [sphericalLayerTestFn_apply]
  split_ifs with h
  · refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hta : ((hammingNorm x - a : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (by omega : hammingNorm x - a ≤ k + 1)
    calc
      Real.pi * ((hammingNorm x - a : ℕ) : ℝ) / ((k : ℝ) + 1)
          = Real.pi * (((hammingNorm x - a : ℕ) : ℝ) / ((k : ℝ) + 1)) := by ring
      _ ≤ Real.pi * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hk1).mpr hta) Real.pi_pos.le
      _ = Real.pi := mul_one _
  · exact le_rfl

/-- Whenever `1 ≤ k` and `a + k ≤ |ι|`, `CodingTheory.sphericalLayerTestFn` takes a strictly
positive value at any word of Hamming weight `a + 1`. -/
theorem exists_sphericalLayerTestFn_pos {ι : Type*} [Fintype ι] {a k : ℕ} (hk : 1 ≤ k)
    (hak : a + k ≤ Fintype.card ι) :
    ∃ x : ι → ZMod 2, 0 < sphericalLayerTestFn a k x := by
  classical
  have hle : a + 1 ≤ (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
  let x : ι → ZMod 2 := fun i ↦ if i ∈ S then 1 else 0
  have hx_norm : hammingNorm x = a + 1 := by
    rw [hammingNorm]
    have hfilt : (Finset.univ.filter fun i : ι ↦ x i ≠ 0) = S := by
      ext i
      simp [x]
    rw [hfilt, hScard]
  refine ⟨x, ?_⟩
  rw [sphericalLayerTestFn_apply, hx_norm]
  split_ifs with hmem
  · have hch_pos : 0 < ((Fintype.card ι).choose (a + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsin_pos : 0 < Real.sin (Real.pi * (((a + 1 - a : ℕ) : ℝ)) / ((k : ℝ) + 1)) := by
      rw [show a + 1 - a = 1 by omega, Nat.cast_one, mul_one]
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by
        exact_mod_cast (by omega : 1 < k + 1)
      exact div_lt_self Real.pi_pos hk1
    exact mul_pos (Real.rpow_pos_of_pos hch_pos _) hsin_pos
  · exact absurd ⟨le_rfl, by omega⟩ hmem

private lemma hypercubeAdjSum_of_hammingNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → ℝ) (x : ι → ZMod 2) :
    hypercubeAdjSum (fun y ↦ g (hammingNorm y)) x =
      (hammingNorm x : ℝ) * g (hammingNorm x - 1) +
        ((Fintype.card ι - hammingNorm x : ℕ) : ℝ) * g (hammingNorm x + 1) := by
  let D : Finset ι := Finset.univ.filter fun i : ι ↦ x i ≠ 0
  have hDcard : D.card = hammingNorm x := rfl
  have hDcCard : (Finset.univ \ D).card = Fintype.card ι - hammingNorm x := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, hDcard]
  have hzmod_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hzmod_add : (1 : ZMod 2) + 1 = 0 := by decide
  have h1 : ∀ i ∈ D, hammingNorm (x + Pi.single i 1) = hammingNorm x - 1 := by
    intro i hi
    have hi_ne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hi_one : x i = 1 := hzmod_one (x i) hi_ne
    have hfilt : (Finset.univ.filter fun j : ι ↦
        (x + (Pi.single i (1 : ZMod 2) : ι → ZMod 2)) j ≠ 0) = D.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D]
      by_cases hji : j = i
      · subst hji
        rw [Pi.add_apply, Pi.single_eq_same, hi_one, hzmod_add]
        simp
      · rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
        exact ⟨fun h ↦ ⟨hji, h⟩, fun h ↦ h.2⟩
    rw [hammingNorm, hfilt, Finset.card_erase_of_mem hi, hDcard]
  have h2 : ∀ i ∈ Finset.univ \ D, hammingNorm (x + Pi.single i 1) = hammingNorm x + 1 := by
    intro i hi
    have hiD : i ∉ D := (Finset.mem_sdiff.mp hi).2
    have hi_zero : x i = 0 := by
      simpa [D] using hiD
    have hfilt : (Finset.univ.filter fun j : ι ↦
        (x + (Pi.single i (1 : ZMod 2) : ι → ZMod 2)) j ≠ 0) = insert i D := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, D]
      by_cases hji : j = i
      · subst hji
        rw [Pi.add_apply, Pi.single_eq_same, hi_zero, zero_add]
        simp
      · rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun heq ↦ absurd heq hji) id⟩
    rw [hammingNorm, hfilt, Finset.card_insert_of_notMem hiD, hDcard]
  rw [hypercubeAdjSum_apply, ← Finset.sum_sdiff (Finset.subset_univ D)]
  have hsum1 : ∑ i ∈ D, g (hammingNorm (x + Pi.single i 1)) =
      (hammingNorm x : ℝ) * g (hammingNorm x - 1) := by
    calc
      ∑ i ∈ D, g (hammingNorm (x + Pi.single i 1))
          = ∑ _i ∈ D, g (hammingNorm x - 1) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [h1 i hi]
      _ = (hammingNorm x : ℝ) * g (hammingNorm x - 1) := by
        rw [Finset.sum_const, hDcard, nsmul_eq_mul]
  have hsum2 : ∑ i ∈ Finset.univ \ D, g (hammingNorm (x + Pi.single i 1)) =
      ((Fintype.card ι - hammingNorm x : ℕ) : ℝ) * g (hammingNorm x + 1) := by
    calc
      ∑ i ∈ Finset.univ \ D, g (hammingNorm (x + Pi.single i 1))
          = ∑ _i ∈ Finset.univ \ D, g (hammingNorm x + 1) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [h2 i hi]
      _ = ((Fintype.card ι - hammingNorm x : ℕ) : ℝ) * g (hammingNorm x + 1) := by
        rw [Finset.sum_const, hDcCard, nsmul_eq_mul]
  rw [hsum1, hsum2, add_comm]

private lemma choose_mul_rpow_prev {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (j : ℝ) * (n.choose (j - 1) : ℝ) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt ((j : ℝ) * ((n - j + 1 : ℕ) : ℝ)) * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hch_prev : 0 < (n.choose (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_curr : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hid : (j : ℝ) * (n.choose j : ℝ) = ((n - j + 1 : ℕ) : ℝ) * (n.choose (j - 1) : ℝ) := by
    have h := Nat.choose_succ_right_eq n (j - 1)
    rw [Nat.sub_add_cancel hj1, show n - (j - 1) = n - j + 1 by omega] at h
    have hnat : j * n.choose j = (n - j + 1) * n.choose (j - 1) := by
      rw [mul_comm j, mul_comm (n - j + 1)]
      exact h
    exact_mod_cast hnat
  rw [Real.rpow_neg hch_prev.le, Real.rpow_neg hch_curr.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq :
      ((j : ℝ) * (Real.sqrt (n.choose (j - 1)))⁻¹) ^ 2 =
        (Real.sqrt ((j : ℝ) * ((n - j + 1 : ℕ) : ℝ)) * (Real.sqrt (n.choose j))⁻¹) ^ 2 := by
    rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hch_prev.le,
      Real.sq_sqrt hch_curr.le, Real.sq_sqrt (by positivity)]
    field_simp [hch_prev.ne', hch_curr.ne']
    nlinarith [hid]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private lemma choose_mul_rpow_next {n j : ℕ} (hjn : j ≤ n) :
    ((n - j : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hjn with rfl | hjlt
  · simp
  · have hch_next : 0 < (n.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjlt)
    have hch_curr : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
    have hid : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
      have h := Nat.choose_succ_right_eq n j
      have hnat : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
        rw [mul_comm (j + 1), mul_comm (n - j)]
        exact h
      exact_mod_cast hnat
    rw [Real.rpow_neg hch_next.le, Real.rpow_neg hch_curr.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsq :
        (((n - j : ℕ) : ℝ) * (Real.sqrt (n.choose (j + 1)))⁻¹) ^ 2 =
          (Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) * (Real.sqrt (n.choose j))⁻¹) ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hch_next.le,
        Real.sq_sqrt hch_curr.le, Real.sq_sqrt (by positivity)]
      field_simp [hch_next.ne', hch_curr.ne']
      nlinarith [hid]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- **Spectral lower bound for the $k$-layer spherical test function**: if `1 ≤ k`, `a + k ≤ |ι|`,
and `m₀` bounds both `√(j * (|ι| - j + 1))` and `√((j + 1) * (|ι| - j))` from below for every
`j ∈ Icc (a + 1) (a + k)`, then `(2 * m₀ * cos (π / (k + 1))) * f x ≤ hypercubeAdjSum f x`
for every `x : ι → ZMod 2` in the support of `f = sphericalLayerTestFn a k`. -/
theorem mul_cos_le_hypercubeAdjSum_sphericalLayerTestFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a k : ℕ} {m₀ : ℝ} (hk : 1 ≤ k) (hak : a + k ≤ Fintype.card ι)
    (hm₀_le : ∀ j ∈ Finset.Icc (a + 1) (a + k),
      m₀ ≤ Real.sqrt ((j : ℝ) * ((Fintype.card ι - j + 1 : ℕ) : ℝ)) ∧
        m₀ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) * ((Fintype.card ι - j : ℕ) : ℝ)))
    {x : ι → ZMod 2} (hx : sphericalLayerTestFn a k x ≠ 0) :
    (2 * m₀ * Real.cos (Real.pi / ((k : ℝ) + 1))) * sphericalLayerTestFn a k x ≤
      hypercubeAdjSum (sphericalLayerTestFn a k) x := by
  set n : ℕ := Fintype.card ι
  set j : ℕ := hammingNorm x
  have hj_mem : a + 1 ≤ j ∧ j ≤ a + k := by
    by_contra hnot
    apply hx
    rw [sphericalLayerTestFn_apply]
    split_ifs with h
    · exact absurd h hnot
    · rfl
  have hj1 : 1 ≤ j := by omega
  have hjn : j ≤ n := by omega
  have hm₀_j := hm₀_le j (Finset.mem_Icc.mpr hj_mem)
  set θ : ℝ := Real.pi / ((k : ℝ) + 1)
  let g : ℕ → ℝ := fun w ↦
    if a + 1 ≤ w ∧ w ≤ a + k then
      (n.choose w : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (Real.pi * ((w - a : ℕ) : ℝ) / ((k : ℝ) + 1))
    else 0
  have hfg : sphericalLayerTestFn a k = fun y ↦ g (hammingNorm y) := rfl
  rw [hfg, hypercubeAdjSum_of_hammingNorm g x]
  change (2 * m₀ * Real.cos θ) * g j ≤ (j : ℝ) * g (j - 1) + ((n - j : ℕ) : ℝ) * g (j + 1)
  set t : ℕ := j - a
  have ht1 : 1 ≤ t := by omega
  have htk : t ≤ k := by omega
  have hg_curr : g j = (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin ((t : ℝ) * θ) := by
    dsimp [g, t, θ]
    simp only [hj_mem, and_self, ↓reduceIte]
    congr 2; ring
  have hg_prev : g (j - 1) =
      (n.choose (j - 1) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) - 1) * θ) := by
    dsimp [g, θ]
    by_cases hja : j = a + 1
    · have hnot : ¬ (a + 1 ≤ j - 1 ∧ j - 1 ≤ a + k) := by omega
      have ht_eq : (t : ℝ) = 1 := by exact_mod_cast (by omega : t = 1)
      simp only [hnot, ↓reduceIte, ht_eq, sub_self, zero_mul, Real.sin_zero, mul_zero]
    · have hmem : a + 1 ≤ j - 1 ∧ j - 1 ≤ a + k := by omega
      have hsub : ((j - 1 - a : ℕ) : ℝ) = (t : ℝ) - 1 := by
        have : j - 1 - a = t - 1 := by omega
        rw [this, Nat.cast_sub ht1, Nat.cast_one]
      simp only [hmem, and_self, ↓reduceIte, hsub]
      congr 2; ring
  have hg_next : g (j + 1) =
      (n.choose (j + 1) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) + 1) * θ) := by
    dsimp [g, θ]
    by_cases hjk : j = a + k
    · have hnot : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ a + k) := by omega
      have ht_eq : (t : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : t = k)
      have hpi : ((t : ℝ) + 1) * (Real.pi / ((k : ℝ) + 1)) = Real.pi := by
        rw [ht_eq]
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      simp only [hnot, ↓reduceIte, hpi, Real.sin_pi, mul_zero]
    · have hmem : a + 1 ≤ j + 1 ∧ j + 1 ≤ a + k := by omega
      have hadd : ((j + 1 - a : ℕ) : ℝ) = (t : ℝ) + 1 := by
        have : j + 1 - a = t + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [hmem, and_self, ↓reduceIte, hadd]
      congr 2; ring
  have hsin_prev_nn : 0 ≤ Real.sin (((t : ℝ) - 1) * θ) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
    · have : (0 : ℝ) ≤ (t : ℝ) - 1 := by
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        linarith
      exact mul_nonneg this (by positivity)
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle : (t : ℝ) - 1 ≤ (k : ℝ) + 1 := by
        have : (t : ℝ) ≤ k := by exact_mod_cast htk
        linarith
      calc
        ((t : ℝ) - 1) * θ = (((t : ℝ) - 1) / ((k : ℝ) + 1)) * Real.pi := by dsimp [θ]; ring
        _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right ((div_le_one hk1).mpr hle) Real.pi_pos.le
        _ = Real.pi := one_mul _
  have hsin_next_nn : 0 ≤ Real.sin (((t : ℝ) + 1) * θ) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (t : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (t : ℝ) ≤ k := by exact_mod_cast htk
      linarith
    calc
      ((t : ℝ) + 1) * θ = (((t : ℝ) + 1) / ((k : ℝ) + 1)) * Real.pi := by dsimp [θ]; ring
      _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right ((div_le_one hk1).mpr hle) Real.pi_pos.le
      _ = Real.pi := one_mul _
  have hch_nn : 0 ≤ (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [hg_curr, hg_prev, hg_next, ← mul_assoc _ _ (Real.sin (((t : ℝ) - 1) * θ)),
    ← mul_assoc _ _ (Real.sin (((t : ℝ) + 1) * θ)), choose_mul_rpow_prev hj1 hjn,
    choose_mul_rpow_next hjn]
  have hbound1 :
      m₀ * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) - 1) * θ) ≤
        Real.sqrt ((j : ℝ) * ((n - j + 1 : ℕ) : ℝ)) *
          (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) - 1) * θ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₀_j.1 hch_nn) hsin_prev_nn
  have hbound2 :
      m₀ * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) + 1) * θ) ≤
        Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) *
          (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) + 1) * θ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₀_j.2 hch_nn) hsin_next_nn
  have htrig :
      Real.sin (((t : ℝ) - 1) * θ) + Real.sin (((t : ℝ) + 1) * θ) =
        2 * Real.cos θ * Real.sin ((t : ℝ) * θ) := by
    rw [sub_mul, one_mul, add_mul, one_mul, Real.sin_sub, Real.sin_add]
    ring
  have hid :
      (2 * m₀ * Real.cos θ) * ((n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin ((t : ℝ) * θ)) =
        m₀ * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) - 1) * θ) +
          m₀ * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (((t : ℝ) + 1) * θ) := by
    calc
      (2 * m₀ * Real.cos θ) * ((n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin ((t : ℝ) * θ))
          = m₀ * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.cos θ * Real.sin ((t : ℝ) * θ)) := by
            ring
      _ = m₀ * (n.choose j : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.sin (((t : ℝ) - 1) * θ) + Real.sin (((t : ℝ) + 1) * θ)) := by rw [htrig]
      _ = _ := by ring
  linarith

/-- **First MRRW Bound on `(ι → ZMod 2)`**: for any `0 < δ < 1 / 2` and `ε > 0`, there exists
`N₀` such that for every finite coordinate set `ι` with `N₀ ≤ |ι|` and every code `B` in
`ι → ZMod 2` of pairwise distance `≥ δ * |ι|`, one has `|B| ≤ 2 ^ ((R_MRRW(δ) + ε) * |ι|)`. -/
theorem mrrw_first_bound_zmod_two {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι],
      N₀ ≤ Fintype.card ι →
      ∀ B : Finset (ι → ZMod 2),
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ * (Fintype.card ι : ℝ) ≤ (hammingDist x y : ℝ)) →
        (B.card : ℝ) ≤ (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε) * (Fintype.card ι : ℝ)) := by
  set ρ₀ : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
  have hδ1m : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
  have hδ_lt_quarter : δ * (1 - δ) < (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (δ * (1 - δ)) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr hδ_lt_quarter
  have hsqrt_pos : 0 < Real.sqrt (δ * (1 - δ)) := Real.sqrt_pos.mpr hδ1m
  have hρ₀0 : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀1 : ρ₀ < 1 / 2 := by dsimp [ρ₀]; linarith
  have hρ₀_eq : 2 * Real.sqrt (ρ₀ * (1 - ρ₀)) = 1 - 2 * δ := by
    have hprod : ρ₀ * (1 - ρ₀) = (1 / 2 - δ) ^ 2 := by
      dsimp [ρ₀]
      have hsq : Real.sqrt (δ * (1 - δ)) ^ 2 = δ * (1 - δ) := Real.sq_sqrt hδ1m.le
      nlinarith [hsq]
    rw [hprod, Real.sqrt_sq (by linarith)]
    ring
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp ((Real.qaryEntropyBase_continuous 2).continuousAt (x := ρ₀))
      (ε / 2) (half_pos hε)
  set ρ : ℝ := ρ₀ + min ((1 / 2 - ρ₀) / 2) (η / 2)
  have hρ_gt : ρ₀ < ρ := by
    dsimp [ρ]
    have hmin : 0 < min ((1 / 2 - ρ₀) / 2) (η / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hρ_lt : ρ < 1 / 2 := by
    dsimp [ρ]
    have hmin : min ((1 / 2 - ρ₀) / 2) (η / 2) ≤ (1 / 2 - ρ₀) / 2 := min_le_left _ _
    linarith
  have hρ0 : 0 < ρ := hρ₀0.trans hρ_gt
  have hρ_ent : Real.qaryEntropyBase 2 ρ < Real.mrrwFirstRate δ + ε / 2 := by
    have hdist : dist ρ ρ₀ < η := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have hmin : min ((1 / 2 - ρ₀) / 2) (η / 2) ≤ η / 2 := min_le_right _ _
      linarith
    have hdist2 := hη hdist
    rw [Real.dist_eq, abs_lt] at hdist2
    rw [Real.mrrwFirstRate_def]
    change Real.qaryEntropyBase 2 ρ < Real.qaryEntropyBase 2 ρ₀ + ε / 2
    linarith
  have hprod_lt : ρ₀ * (1 - ρ₀) < ρ * (1 - ρ) := by nlinarith
  have h2r_gt : 1 - 2 * δ < 2 * Real.sqrt (ρ * (1 - ρ)) := by
    rw [← hρ₀_eq]
    exact mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (mul_nonneg hρ₀0.le (by linarith)) hprod_lt) two_pos
  set γ : ℝ := 2 * Real.sqrt (ρ * (1 - ρ)) - (1 - 2 * δ)
  have hγ_pos : 0 < γ := sub_pos.mpr h2r_gt
  have htend_cos :
      Tendsto (fun k : ℕ ↦ 2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ * (1 - ρ)))
        atTop (nhds (2 * Real.sqrt (ρ * (1 - ρ)))) := by
    have harg : Tendsto (fun k : ℕ ↦ Real.pi / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcos : Tendsto (fun k : ℕ ↦ Real.cos (Real.pi / ((k : ℝ) + 1))) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.cos_zero] using
        Real.continuous_cos.continuousAt.tendsto.comp harg
    simpa [mul_one] using (tendsto_const_nhds.mul hcos).mul tendsto_const_nhds
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      (1 - 2 * δ) + 2 * γ / 3 <
        2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ * (1 - ρ)) :=
    htend_cos.eventually (lt_mem_nhds (by dsimp [γ]; linarith))
  rw [Filter.eventually_atTop] at hk_ev
  obtain ⟨k₀, hk₀⟩ := hk_ev
  set k : ℕ := max k₀ 2
  have hk_ge : 2 ≤ k := le_max_right _ _
  have hk1 : 1 ≤ k := by omega
  have hcos_gt :
      (1 - 2 * δ) + 2 * γ / 3 <
        2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ * (1 - ρ)) :=
    hk₀ k (le_max_left _ _)
  have hcos_pos : 0 < Real.cos (Real.pi / ((k : ℝ) + 1)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / ((k : ℝ) + 1) by positivity]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge
      nlinarith [Real.pi_pos]
  let ρ' : ℕ → ℝ := fun n ↦ ρ - (k : ℝ) / n
  have htend_ρ' : Tendsto ρ' atTop (nhds ρ) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have htend_μ :
      Tendsto (fun n : ℕ ↦
        2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ' n * (1 - ρ)))
        atTop (nhds (2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ * (1 - ρ)))) := by
    refine tendsto_const_nhds.mul ?_
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      (htend_ρ'.mul tendsto_const_nhds))
  have hn_ev1 : ∀ᶠ n : ℕ in atTop,
      (1 - 2 * δ) + γ / 2 ≤
        2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ' n * (1 - ρ)) :=
    (htend_μ.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hn_ev2 : ∀ᶠ n : ℕ in atTop, 0 < ρ' n :=
    htend_ρ'.eventually (lt_mem_nhds hρ0)
  have hn_ev3 : ∀ᶠ n : ℕ in atTop, (k : ℝ) + 1 ≤ ρ * (n : ℝ) :=
    (Filter.Tendsto.const_mul_atTop hρ0 (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (Filter.eventually_ge_atTop ((k : ℝ) + 1))
  have hn_ev := (hn_ev1.and (hn_ev2.and hn_ev3)).and (Filter.eventually_ge_atTop 1)
  rw [Filter.eventually_atTop] at hn_ev
  obtain ⟨N₁, hN₁⟩ := hn_ev
  set C : ℝ := 4 * δ / γ
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((ε / 2) * (n : ℝ))) atTop atTop := by
    have hbase : 1 < (2 : ℝ) ^ (ε / 2) := Real.one_lt_rpow (by norm_num) (half_pos hε)
    have h1 := tendsto_pow_atTop_atTop_of_one_lt hbase
    refine h1.congr fun n ↦ ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (ε / 2)) n, ← Real.rpow_mul (by norm_num)]
  have hn_evC := hpow_atTop.eventually (Filter.eventually_ge_atTop C)
  rw [Filter.eventually_atTop] at hn_evC
  obtain ⟨N₂, hN₂⟩ := hn_evC
  refine ⟨max N₁ N₂, fun {ι} _ hn B hB ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card ι
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨⟨hμ_ge, hρ'_pos, hρn_ge⟩, hn_pos⟩ := hN₁ n hn1
  have hC_le : C ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := hN₂ n hn2
  set b : ℕ := ⌊ρ * (n : ℝ)⌋₊
  have hb_ge : k + 1 ≤ b := Nat.le_floor (by push_cast; exact hρn_ge)
  have hb_le : b ≤ n := Nat.floor_le_of_le (by nlinarith [show (0 : ℝ) ≤ n by positivity])
  set a : ℕ := b - k
  have hak_eq : a + k = b := Nat.sub_add_cancel (by omega)
  have hak : a + k ≤ n := hak_eq.le.trans hb_le
  let f : (ι → ZMod 2) → ℝ := sphericalLayerTestFn a k
  have hf_nn : ∀ x, 0 ≤ f x := sphericalLayerTestFn_nonneg a k
  have hf_pos : ∃ x, 0 < f x := exists_sphericalLayerTestFn_pos hk1 hak
  set m₀ : ℝ := Real.sqrt (ρ' n * (1 - ρ)) * (n : ℝ)
  have hm₀_nn : 0 ≤ m₀ := by positivity
  have hm₀_le : ∀ j ∈ Finset.Icc (a + 1) (a + k),
      m₀ ≤ Real.sqrt ((j : ℝ) * ((n - j + 1 : ℕ) : ℝ)) ∧
        m₀ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjn : j ≤ n := hj.2.trans hak
    have hlt_b : ρ * (n : ℝ) - 1 < (b : ℝ) := by
      linarith [Nat.lt_floor_add_one (ρ * (n : ℝ))]
    have hj_lo : ρ' n * (n : ℝ) ≤ (j : ℝ) := by
      have ha1 : (a + 1 : ℝ) = (b : ℝ) - (k : ℝ) + 1 := by
        have hka : k ≤ b := by omega
        have hcast : (a : ℝ) = (b : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hka]
        linarith
      have hj_ge : (a + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hρ'n : ρ' n * (n : ℝ) = ρ * (n : ℝ) - (k : ℝ) := by
        dsimp [ρ']
        field_simp [hn_ne]
      linarith
    have hnj_lo : (1 - ρ) * (n : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
      have hb_le_r : (b : ℝ) ≤ ρ * (n : ℝ) := Nat.floor_le (by positivity)
      have hj_le_b : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hj.2.trans hak_eq.le)
      rw [Nat.cast_sub hjn]
      linarith
    have hsq_le : m₀ ^ 2 ≤ (j : ℝ) * ((n - j : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ'_pos.le (by linarith))]
      have hid : ρ' n * (1 - ρ) * (n : ℝ) ^ 2 = (ρ' n * (n : ℝ)) * ((1 - ρ) * (n : ℝ)) := by
        ring
      rw [hid]
      exact mul_le_mul hj_lo hnj_lo (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
    have h1 : m₀ ^ 2 ≤ (j : ℝ) * ((n - j + 1 : ℕ) : ℝ) := by
      refine hsq_le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact_mod_cast (by omega : n - j ≤ n - j + 1)
    have h2 : m₀ ^ 2 ≤ ((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) := by
      refine hsq_le.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      exact_mod_cast (by omega : j ≤ j + 1)
    exact ⟨(Real.le_sqrt_of_sq_le h1), (Real.le_sqrt_of_sq_le h2)⟩
  set μ : ℝ := 2 * m₀ * Real.cos (Real.pi / ((k : ℝ) + 1))
  have heig : ∀ x, f x ≠ 0 → μ * f x ≤ hypercubeAdjSum f x := fun x hx ↦
    mul_cos_le_hypercubeAdjSum_sphericalLayerTestFn hk1 hak hm₀_le hx
  have hμ_ge : (n : ℝ) - 2 * (δ * (n : ℝ)) + (γ / 2) * (n : ℝ) ≤ μ := by
    have hμ_eq :
        μ = (2 * Real.cos (Real.pi / ((k : ℝ) + 1)) * Real.sqrt (ρ' n * (1 - ρ))) * (n : ℝ) := by
      dsimp [μ, m₀]
      ring
    rw [hμ_eq]
    have hmul := mul_le_mul_of_nonneg_right hμ_ge (by positivity : (0 : ℝ) ≤ (n : ℝ))
    linarith
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hμ_gt : (n : ℝ) - 2 * (δ * (n : ℝ)) < μ := by
    have : 0 < (γ / 2) * (n : ℝ) := mul_pos (half_pos hγ_pos) hn_pos_r
    linarith
  have hspec := hypercube_spectral_code_bound_supp hf_nn hf_pos heig
    (mul_nonneg hδ0.le (Nat.cast_nonneg _)) hμ_gt hB
  have hpref_le : 2 * (δ * (n : ℝ)) / (μ - ((n : ℝ) - 2 * (δ * (n : ℝ)))) ≤ C := by
    have hden_ge : (γ / 2) * (n : ℝ) ≤ μ - ((n : ℝ) - 2 * (δ * (n : ℝ))) := by linarith
    have hden_pos : 0 < (γ / 2) * (n : ℝ) := mul_pos (half_pos hγ_pos) hn_pos_r
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (δ * (n : ℝ))) hden_pos hden_ge
    refine hdiv.trans_eq ?_
    dsimp [C]
    field_simp [hn_pos_r.ne', hγ_pos.ne']
    ring
  have hsupp_le : ((Finset.univ.filter fun x ↦ f x ≠ 0).card : ℝ) ≤
      (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε / 2) * (n : ℝ)) := by
    have hsub :
        (Finset.univ.filter fun x : ι → ZMod 2 ↦ f x ≠ 0) ⊆
          hammingBall (0 : ι → ZMod 2) b := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [mem_hammingBall, hammingDist_zero_left]
      by_contra hgt
      apply hx.2
      rw [show f x = sphericalLayerTestFn a k x from rfl, sphericalLayerTestFn_apply]
      split_ifs with h
      · omega
      · rfl
    have hcard_le : ((Finset.univ.filter fun x ↦ f x ≠ 0).card : ℝ) ≤
        (hammingBallVolume 2 n b : ℝ) := by
      have hle := Finset.card_le_card hsub
      rw [card_hammingBall, ZMod.card] at hle
      exact_mod_cast hle
    have hvol_le : (hammingBallVolume 2 n b : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ρ) := by
      have h1m : (1 : ℝ) - 1 / (2 : ℕ) = 1 / 2 := by norm_num
      exact hammingBallVolume_floor_le_rpow_qaryEntropyBase (q := 2) (by decide) hn_pos
        ⟨hρ0.le, hρ_lt.le.trans_eq h1m.symm⟩
    have hexp_le :
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ρ) ≤
          (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε / 2) * (n : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h := mul_le_mul_of_nonneg_right hρ_ent.le (Nat.cast_nonneg n)
      linarith
    exact hcard_le.trans (hvol_le.trans hexp_le)
  calc
    (B.card : ℝ)
        ≤ (2 * (δ * (n : ℝ)) / (μ - ((n : ℝ) - 2 * (δ * (n : ℝ))))) *
            ((Finset.univ.filter fun x ↦ f x ≠ 0).card : ℝ) := hspec
    _ ≤ C * (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε / 2) * (n : ℝ)) :=
      mul_le_mul hpref_le hsupp_le (Nat.cast_nonneg _) (div_nonneg (by positivity) hγ_pos.le)
    _ ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring

/-- **First McEliece–Rodemich–Rumsey–Welch (MRRW) bound** for arbitrary binary alphabets `Ω`
(`Fintype.card Ω = 2`): for every `δ ∈ (0, 1 / 2)` and `ε > 0`, there exists `N₀` such that every
binary code `B ⊆ ι → Ω` of block length `|ι| ≥ N₀` and pairwise Hamming distance at least `δ * |ι|`
satisfies `|B| ≤ 2 ^ ((R_MRRW(δ) + ε) * |ι|)`. -/
theorem mrrw_first_bound {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq Ω],
      N₀ ≤ Fintype.card ι → Fintype.card Ω = 2 →
      ∀ B : Finset (ι → Ω),
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ * (Fintype.card ι : ℝ) ≤ (hammingDist x y : ℝ)) →
        (B.card : ℝ) ≤ (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε) * (Fintype.card ι : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := mrrw_first_bound_zmod_two hδ0 hδ1 hε
  refine ⟨N₀, fun {ι Ω} _ _ _ hι hΩ B hB ↦ ?_⟩
  classical
  let σ : Ω ≃ ZMod 2 := Fintype.equivOfCardEq (by simp [hΩ])
  let B' : Finset (ι → ZMod 2) := B.image fun x i ↦ σ (x i)
  have hB' : ∀ u ∈ B', ∀ v ∈ B', u ≠ v → δ * (Fintype.card ι : ℝ) ≤ (hammingDist u v : ℝ) := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (by subst h; rfl)
    rw [hammingDist_comp (fun _ ↦ σ) (fun _ ↦ σ.injective)]
    exact hB x hx y hy hxy
  have hcard : B'.card = B.card :=
    Finset.card_image_of_injective B fun x y hxy ↦ funext fun i ↦ σ.injective (congrFun hxy i)
  simpa [hcard] using hN₀ hι B' hB'

end MRRWFirstBound

end CodingTheory

namespace Finset

/-- **First MRRW bound for set families under symmetric difference**: for every `δ ∈ (0, 1 / 2)`
and `ε > 0`, there exists `N₀` such that every family `ℱ` of subsets of a finite ground set `ι`
with `|ι| ≥ N₀` and `#(A ∆ B) ≥ δ * |ι|` for distinct `A, B ∈ ℱ` satisfies
`#ℱ ≤ 2 ^ ((R_MRRW(δ) + ε) * |ι|)`. -/
theorem mrrw_first_bound_symmDiff {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
      N₀ ≤ Fintype.card ι →
      ∀ ℱ : Finset (Finset ι),
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → δ * (Fintype.card ι : ℝ) ≤ (#(A ∆ B) : ℝ)) →
        (#ℱ : ℝ) ≤ (2 : ℝ) ^ ((Real.mrrwFirstRate δ + ε) * (Fintype.card ι : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := CodingTheory.mrrw_first_bound_zmod_two hδ0 hδ1 hε
  refine ⟨N₀, fun {ι} _ _ hι ℱ hℱ ↦ ?_⟩
  let enc : Finset ι → (ι → ZMod 2) := fun A i ↦ if i ∈ A then 1 else 0
  have henc_inj : Function.Injective enc := by
    intro A B hAB
    ext i
    have h := congrFun hAB i
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [enc, hiA, hiB] at h ⊢
  have henc_dist : ∀ A B : Finset ι, hammingDist (enc A) (enc B) = #(A ∆ B) := fun A B ↦ by
    rw [hammingDist]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, enc]
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
  let C : Finset (ι → ZMod 2) := ℱ.image enc
  have hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ * (Fintype.card ι : ℝ) ≤ (hammingDist x y : ℝ) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h ↦ hxy (by subst h; rfl)
    rw [henc_dist A B]
    exact hℱ A hA B hB hAB
  have hcard : C.card = #ℱ := Finset.card_image_of_injective ℱ henc_inj
  simpa [hcard] using hN₀ hι C hC

end Finset
