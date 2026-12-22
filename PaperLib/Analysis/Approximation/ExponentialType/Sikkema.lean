module

public import PaperLib.Analysis.Approximation.ExponentialType.PeanoTaylor
public import PaperLib.Analysis.Approximation.ExponentialType.PolyGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Sikkema's Pointwise Asymptotic Expansion Theorem

This module establishes Sikkema's theorem (1970) on pointwise Taylor-moment asymptotic expansions
for sequences of positive linear operators on real intervals, together with its `(q + 2)`-th order
big-`O` refinement, its arbitrary polynomial-growth extension when all central moments decay at the
half-integer rate `O(n^{-⌊(s + 1) / 2⌋})`, and a concrete sharpness benchmark for the classical
Bernstein operator at `x = 1 / 2`.

## Main declarations

* `Real.exists_abs_sub_taylorWithinEval_le`, `Real.exists_abs_sub_taylorWithinEval_closure_le`:
  global two-scale polynomial domination of the Peano Taylor remainder
  `f t - taylorWithinEval f q I x t` on convex subsets of `ℝ` by `ε * |t - x| ^ q + K * (t - x) ^ M`
  for even `M ≥ q`.
* `PositiveLinearMap.sikkema_asymptotic_even`: Sikkema's little-`o` asymptotic expansion of even
  order `q` with remainder `=o[atTop] (n ^ (q / 2))⁻¹` under central-moment decay for `s ≤ q + 2`.
* `PositiveLinearMap.sikkema_bigO_of_add_two`, `PositiveLinearMap.sikkema_bigO_even`: big-`O`
  remainder refinement `=O[atTop] (n ^ (q / 2 + 1))⁻¹` under `(q + 2)`-th pointwise iterated
  differentiability.
* `PositiveLinearMap.sikkema_asymptotic_all_moments`,
  `PositiveLinearMap.sikkema_asymptotic_two_mul`,
  `PositiveLinearMap.sikkema_asymptotic_of_isPolyGrowthOn`,
  `PositiveLinearMap.sikkema_asymptotic_of_isOpen`,
  `PositiveLinearMap.sikkema_bigO_all_moments`: asymptotic expansions for functions of arbitrary
  polynomial growth when every central moment decays as `O(n^{-⌊(s + 1) / 2⌋})`.
* `PositiveLinearMap.bernsteinExpTypeOp_polyCentralMomentFun_four_half`,
  `PositiveLinearMap.bernsteinExpTypeOp_quartic_sikkema_bigO`,
  `PositiveLinearMap.bernsteinExpTypeOp_quartic_not_isLittleO`,
  `PositiveLinearMap.bernsteinExpTypeOp_quartic_sikkema_sharpness`: explicit Bernstein fourth
  central moment at `1 / 2` and sharpness of the `O(n^{-(q / 2 + 1)})` vs `o(n^{-(q / 2 + 1)})`
  remainder rate for `f(t) = (t - 1 / 2) ^ 4` at `x = 1 / 2` and `q = 2`.

## References

* Ulrich Abel, *Simultaneous approximation by operators of exponential type*, arXiv:2309.09099
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology Nat Polynomial

/-! ### 1. Two-Scale Global Polynomial Domination of Taylor Remainders -/

private lemma abs_pow_le_one_add_abs_pow_aux {r s : ℕ} (hrs : r ≤ s) (t : ℝ) :
    |t| ^ r ≤ 1 + |t| ^ s := by
  by_cases ht : |t| ≤ 1
  · linarith [pow_le_one₀ (abs_nonneg t) ht (n := r), pow_nonneg (abs_nonneg t) s]
  · push Not at ht
    linarith [pow_le_pow_right₀ ht.le hrs]

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with hab | hba
    · simp only [max_eq_right hab]; linarith
    · simp only [max_eq_left hba]; linarith
  have hpow : (max a b) ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with hab | hba
    · simp only [max_eq_right hab, le_add_iff_nonneg_left, pow_nonneg ha]
    · simp only [max_eq_left hba, le_add_iff_nonneg_right, pow_nonneg hb]
  calc
    (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (by positivity) hmax n
    _ = 2 ^ n * (max a b) ^ n := mul_pow 2 (max a b) n
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left hpow (by positivity)

namespace Real

/-- Global two-scale polynomial domination of the Taylor remainder on a convex subset `I ⊆ ℝ`:
if `f` has polynomial growth of even order `twoK ≥ q` on `I` and satisfies the local Peano Taylor
hypothesis of order `q` at `x ∈ I` (continuity within `I` at `x` when `q = 0`, or `q`-th pointwise
iterated differentiability within `I` at `x` when `1 ≤ q`), then for every `ε > 0` there exists
`K ≥ 0` such that `|f t - taylorWithinEval f q I x t| ≤ ε * |t - x| ^ q + K * (t - x) ^ twoK` for
all `t ∈ I`. -/
theorem exists_abs_sub_taylorWithinEval_le {I : Set ℝ} {x : ℝ} {q twoK : ℕ} {f : ℝ → ℝ}
    (hconv : Convex ℝ I) (hx : x ∈ I) (h2K_even : Even twoK) (hqK : q ≤ twoK)
    (hf_growth : IsPolyGrowthOn I twoK f)
    (hq0 : q = 0 → ContinuousWithinAt f I x)
    (hq_pos : 1 ≤ q → HasIteratedDerivOrderWithinAt q f I x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 0, ∀ t ∈ I,
      |f t - taylorWithinEval f q I x t| ≤ ε * |t - x| ^ q + K * (t - x) ^ twoK := by
  have hpeano : (fun t ↦ f t - taylorWithinEval f q I x t) =o[𝓝[I] x] fun t ↦ (t - x) ^ q := by
    rcases eq_or_ne q 0 with rfl | hq_ne
    · exact peano_taylor_zero_isLittleO (hq0 rfl)
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne
      exact peano_taylor_isLittleO hconv hx hq1 (hq_pos hq1)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hpeano.def hε)
  obtain ⟨M, hM0, hM⟩ := isPolyGrowthOn_iff_exists_bound.mp hf_growth
  let Cf : ℝ := M * (1 + (2 : ℝ) ^ twoK * |x| ^ twoK + (2 : ℝ) ^ twoK)
  let CT : ℝ := ∑ k ∈ Finset.range (q + 1), (k ! : ℝ)⁻¹ * |iteratedDerivWithin k f I x|
  let C : ℝ := Cf + CT
  have hC0 : 0 ≤ C := add_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
  have hglob : ∀ t ∈ I, |f t - taylorWithinEval f q I x t| ≤ C * (1 + |t - x| ^ twoK) := by
    intro t ht
    have ht_abs : |t| ≤ |t - x| + |x| := by simpa only [sub_add_cancel] using abs_add_le (t - x) x
    have ht_pow : |t| ^ twoK ≤ (2 : ℝ) ^ twoK * (|t - x| ^ twoK + |x| ^ twoK) :=
      (pow_le_pow_left₀ (abs_nonneg t) ht_abs twoK).trans
        (add_pow_le_two_pow_mul (abs_nonneg (t - x)) (abs_nonneg x) twoK)
    have hf_le : |f t| ≤ Cf * (1 + |t - x| ^ twoK) := by
      have h1 : 1 + |t| ^ twoK ≤
          (1 + (2 : ℝ) ^ twoK * |x| ^ twoK + (2 : ℝ) ^ twoK) * (1 + |t - x| ^ twoK) := by
        have hA : 0 ≤ 1 + (2 : ℝ) ^ twoK * |x| ^ twoK := by positivity
        have hB : 0 ≤ (2 : ℝ) ^ twoK := by positivity
        have hY : 0 ≤ |t - x| ^ twoK := by positivity
        linarith [ht_pow, mul_nonneg hA hY]
      calc
        |f t| ≤ M * (1 + |t| ^ twoK) := hM t ht
        _ ≤ M * ((1 + (2 : ℝ) ^ twoK * |x| ^ twoK + (2 : ℝ) ^ twoK) * (1 + |t - x| ^ twoK)) :=
          mul_le_mul_of_nonneg_left h1 hM0
        _ = Cf * (1 + |t - x| ^ twoK) := by ring
    have hT_le : |taylorWithinEval f q I x t| ≤ CT * (1 + |t - x| ^ twoK) := by
      rw [taylor_within_apply]
      calc
        |∑ k ∈ Finset.range (q + 1),
            ((k ! : ℝ)⁻¹ * (t - x) ^ k) • iteratedDerivWithin k f I x|
          ≤ ∑ k ∈ Finset.range (q + 1),
              |((k ! : ℝ)⁻¹ * (t - x) ^ k) • iteratedDerivWithin k f I x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (q + 1),
              ((k ! : ℝ)⁻¹ * |iteratedDerivWithin k f I x|) * (1 + |t - x| ^ twoK) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ twoK := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hqK
          have hk0 : (0 : ℝ) ≤ (k ! : ℝ)⁻¹ := by positivity
          simp only [smul_eq_mul, abs_mul, abs_pow, abs_of_nonneg hk0]
          calc
            (k ! : ℝ)⁻¹ * |t - x| ^ k * |iteratedDerivWithin k f I x|
              = ((k ! : ℝ)⁻¹ * |iteratedDerivWithin k f I x|) * |t - x| ^ k := by ring
            _ ≤ ((k ! : ℝ)⁻¹ * |iteratedDerivWithin k f I x|) * (1 + |t - x| ^ twoK) :=
              mul_le_mul_of_nonneg_left (abs_pow_le_one_add_abs_pow_aux hk_le (t - x))
                (by positivity)
        _ = CT * (1 + |t - x| ^ twoK) := (Finset.sum_mul _ _ _).symm
    calc
      |f t - taylorWithinEval f q I x t| ≤ |f t| + |taylorWithinEval f q I x t| := abs_sub _ _
      _ ≤ Cf * (1 + |t - x| ^ twoK) + CT * (1 + |t - x| ^ twoK) := add_le_add hf_le hT_le
      _ = C * (1 + |t - x| ^ twoK) := by ring
  let K : ℝ := C * ((δ ^ twoK)⁻¹ + 1)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun t ht ↦ ?_⟩
  by_cases hlt : |t - x| < δ
  · have hmem : t ∈ Metric.ball x δ ∩ I := ⟨by simpa [Real.dist_eq] using hlt, ht⟩
    have hloc : |f t - taylorWithinEval f q I x t| ≤ ε * |t - x| ^ q := by
      simpa [Real.norm_eq_abs, abs_pow] using hball hmem
    linarith [mul_nonneg hK0 (h2K_even.pow_nonneg (t - x))]
  · push Not at hlt
    have h1_le : 1 ≤ (δ ^ twoK)⁻¹ * |t - x| ^ twoK := by
      rw [← div_eq_inv_mul, one_le_div (pow_pos hδ twoK)]
      exact pow_le_pow_left₀ hδ.le hlt twoK
    have hrem : |f t - taylorWithinEval f q I x t| ≤ K * (t - x) ^ twoK := by
      calc
        |f t - taylorWithinEval f q I x t| ≤ C * (1 + |t - x| ^ twoK) := hglob t ht
        _ ≤ C * (((δ ^ twoK)⁻¹ + 1) * |t - x| ^ twoK) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
        _ = K * |t - x| ^ twoK := by ring
        _ = K * (t - x) ^ twoK := by rw [h2K_even.pow_abs (t - x)]
    have hnonneg : 0 ≤ ε * |t - x| ^ q := by positivity
    linarith

/-- Even-power Taylor remainder domination on `closure I` for a convex subset `I ⊆ ℝ`: when both
`q` and `twoK` are even with `q ≤ twoK`, the upper bound is the nonnegative even polynomial
`ε * (t - x) ^ q + K * (t - x) ^ twoK` across `closure I`. -/
theorem exists_abs_sub_taylorWithinEval_closure_le {I : Set ℝ} {x : ℝ} {q twoK : ℕ}
    {f : ℝ → ℝ} (hconv : Convex ℝ I) (hx : x ∈ closure I)
    (hq_even : Even q) (h2K_even : Even twoK) (hqK : q ≤ twoK)
    (hf_growth : IsPolyGrowthOn (closure I) twoK f)
    (hq0 : q = 0 → ContinuousWithinAt f (closure I) x)
    (hq_pos : 1 ≤ q → HasIteratedDerivOrderWithinAt q f (closure I) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 0, ∀ t ∈ closure I,
      |f t - taylorWithinEval f q (closure I) x t| ≤
        ε * (t - x) ^ q + K * (t - x) ^ twoK := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_sub_taylorWithinEval_le hconv.closure hx h2K_even hqK
    hf_growth hq0 hq_pos hε
  exact ⟨K, hK0, fun t ht ↦ by simpa only [hq_even.pow_abs] using hK t ht⟩

end Real

/-! ### 2. Sikkema's Pointwise Asymptotic Expansion Theorem -/

private lemma inv_pow_isLittleO_inv_pow {a b : ℕ} (hab : a < b) :
    (fun n : ℕ ↦ ((n : ℝ) ^ b)⁻¹) =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ a)⁻¹ := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt c⁻¹
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr ((le_max_right N 1).trans hn)
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hgt : c⁻¹ < (n : ℝ) ^ (b - a) :=
    (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))).trans_le
      (le_self_pow₀ hn1 (Nat.sub_ne_zero_of_lt hab))
  have hinv_le : ((n : ℝ) ^ (b - a))⁻¹ ≤ c := (inv_lt_of_inv_lt₀ hc hgt).le
  have hsplit : ((n : ℝ) ^ b)⁻¹ = ((n : ℝ) ^ (b - a))⁻¹ * ((n : ℝ) ^ a)⁻¹ := by
    conv_lhs => rw [show b = (b - a) + a by omega]
    rw [pow_add, mul_inv]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn0.le b)),
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn0.le a)), hsplit]
  exact mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (pow_nonneg hn0.le a))

private lemma inv_pow_isBigO_inv_pow {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ ((n : ℝ) ^ b)⁻¹) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ a)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn0.le b)),
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn0.le a))]
  exact inv_anti₀ (pow_pos hn0 a) (pow_le_pow_right₀ hn1 hab)

namespace PositiveLinearMap

private lemma coe_finset_sum_polyGrowth_apply {I : Set ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → ContinuousMap.polyGrowthSubalgebra I) (t : I) :
    ((∑ i ∈ s, g i : ContinuousMap.polyGrowthSubalgebra I) : C(I, ℝ)) t =
      ∑ i ∈ s, (g i : C(I, ℝ)) t := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, add_apply, ih]

private lemma abs_evalOn_sub_taylor_sum_le {I : Set ℝ}
    (L : ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ))
    (F : ContinuousMap.polyGrowthSubalgebra (closure I))
    {f : ℝ → ℝ} (hF : ∀ t : closure I, (F : C(closure I, ℝ)) t = f t)
    (x : ℝ) (q twoK : ℕ) {ε K : ℝ}
    (hbound : ∀ t ∈ closure I,
      |f t - taylorWithinEval f q (closure I) x t| ≤ ε * (t - x) ^ q + K * (t - x) ^ twoK) :
    |L.evalOn F x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            L.polyCentralMomentFun s x| ≤
      ε * L.polyCentralMomentFun q x + K * L.polyCentralMomentFun twoK x := by
  let T : ContinuousMap.polyGrowthSubalgebra (closure I) :=
    ∑ s ∈ Finset.range (q + 1),
      (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) •
        ContinuousMap.polyGrowthCenterShift (closure I) x ^ s
  let W : ContinuousMap.polyGrowthSubalgebra (closure I) :=
    ε • ContinuousMap.polyGrowthCenterShift (closure I) x ^ q +
      K • ContinuousMap.polyGrowthCenterShift (closure I) x ^ twoK
  have hLHS :
      L.evalOn (F - T) x =
        L.evalOn F x -
          ∑ s ∈ Finset.range (q + 1),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              L.polyCentralMomentFun s x := by
    rw [L.evalOn_sub, L.evalOn_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [L.evalOn_smul, ← L.polyCentralMomentFun_def]
  have hRHS :
      L.evalOn W x = ε * L.polyCentralMomentFun q x + K * L.polyCentralMomentFun twoK x := by
    rw [L.evalOn_add, L.evalOn_smul, L.evalOn_smul, ← L.polyCentralMomentFun_def,
      ← L.polyCentralMomentFun_def]
  rw [← hLHS, ← hRHS]
  refine L.abs_evalOn_le_of_le (fun t ↦ ?_) x
  have hT_eval : (T : C(closure I, ℝ)) t = taylorWithinEval f q (closure I) x t.val := by
    rw [coe_finset_sum_polyGrowth_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [SetLike.val_smul, Subalgebra.coe_pow, smul_apply,
      FunLike.coe_pow, Pi.pow_apply, ContinuousMap.coe_polyGrowthCenterShift_apply,
      smul_eq_mul, div_eq_inv_mul]
    ring
  have hW_eval : (W : C(closure I, ℝ)) t = ε * (t.val - x) ^ q + K * (t.val - x) ^ twoK := by
    simp only [W, Subalgebra.coe_add, SetLike.val_smul, Subalgebra.coe_pow,
      add_apply, smul_apply, FunLike.coe_pow, Pi.pow_apply,
      ContinuousMap.coe_polyGrowthCenterShift_apply, smul_eq_mul]
  rw [AddSubgroupClass.coe_sub, sub_apply, hF t, hT_eval, hW_eval]
  exact hbound t.val t.property

private theorem sikkema_asymptotic_core {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (F : ContinuousMap.polyGrowthSubalgebra (closure I))
    {f : ℝ → ℝ} (hF : ∀ t : closure I, (F : C(closure I, ℝ)) t = f t)
    {q twoK : ℕ} (hq : Even q) (h2K : Even twoK) (hqK : q + 2 ≤ twoK)
    (hmom_q : (fun n : ℕ ↦ (L n).polyCentralMomentFun q x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (q / 2))⁻¹)
    (hmom_2K : (fun n : ℕ ↦ (L n).polyCentralMomentFun twoK x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (twoK / 2))⁻¹)
    (hf_growth : Real.IsPolyGrowthOn (closure I) twoK f)
    (hf_cont_x : ContinuousWithinAt f (closure I) x)
    (hf_deriv : HasIteratedDerivOrderWithinAt q f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn F x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2))⁻¹ := by
  have h2K_littleO := hmom_2K.trans_isLittleO
    (inv_pow_isLittleO_inv_pow (a := q / 2) (b := twoK / 2) (by omega))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hmom_q.exists_pos
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let ε : ℝ := c / (2 * C₁)
  have hε : 0 < ε := by positivity
  obtain ⟨K, _, hbound⟩ := Real.exists_abs_sub_taylorWithinEval_closure_le hconv
    (subset_closure hx) hq h2K (by omega) hf_growth (fun _ ↦ hf_cont_x) (fun _ ↦ hf_deriv) hε
  filter_upwards [hC₁.bound, (h2K_littleO.const_mul_left K).def (half_pos hc)] with n hn_q hn_2K
  have hrem := abs_evalOn_sub_taylor_sum_le (L n) F hF x q twoK hbound
  have hμq_nonneg : 0 ≤ (L n).polyCentralMomentFun q x :=
    (L n).polyCentralMomentFun_even_nonneg hq x
  have hq_term : ε * (L n).polyCentralMomentFun q x ≤ (c / 2) * ‖((n : ℝ) ^ (q / 2))⁻¹‖ := by
    have hn_q' : (L n).polyCentralMomentFun q x ≤ C₁ * ‖((n : ℝ) ^ (q / 2))⁻¹‖ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hμq_nonneg] using hn_q
    calc
      ε * (L n).polyCentralMomentFun q x
        ≤ ε * (C₁ * ‖((n : ℝ) ^ (q / 2))⁻¹‖) := mul_le_mul_of_nonneg_left hn_q' hε.le
      _ = (c / 2) * ‖((n : ℝ) ^ (q / 2))⁻¹‖ := by dsimp only [ε]; field_simp
  have h2K_term : K * (L n).polyCentralMomentFun twoK x ≤ (c / 2) * ‖((n : ℝ) ^ (q / 2))⁻¹‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hn_2K)
  rw [Real.norm_eq_abs]
  linarith

private theorem sikkema_bigO_core {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (F : ContinuousMap.polyGrowthSubalgebra (closure I))
    {f : ℝ → ℝ} (hF : ∀ t : closure I, (F : C(closure I, ℝ)) t = f t)
    {q twoK : ℕ} (hq : Even q) (h2K : Even twoK) (hq2K : q + 2 ≤ twoK)
    (hmom_q1 : (fun n : ℕ ↦ (L n).polyCentralMomentFun (q + 1) x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹)
    (hmom_q2 : (fun n : ℕ ↦ (L n).polyCentralMomentFun (q + 2) x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹)
    (hmom_2K : (fun n : ℕ ↦ (L n).polyCentralMomentFun twoK x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (twoK / 2))⁻¹)
    (hf_growth : Real.IsPolyGrowthOn (closure I) twoK f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (q + 2) f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn F x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹ := by
  have hq2_even : Even (q + 2) := hq.add even_two
  obtain ⟨K, hK0, hbound⟩ := Real.exists_abs_sub_taylorWithinEval_closure_le hconv
    (subset_closure hx) hq2_even h2K hq2K hf_growth (by omega) (fun _ ↦ hf_deriv) zero_lt_one
  have h2K_bigO := hmom_2K.trans
    (inv_pow_isBigO_inv_pow (a := q / 2 + 1) (b := twoK / 2) (by omega))
  have hrem_q2 :
      (fun n : ℕ ↦
        (L n).evalOn F x -
          ∑ s ∈ Finset.range (q + 3),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              (L n).polyCentralMomentFun s x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹ := by
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans
      ((hmom_q2.const_mul_left 1).add (h2K_bigO.const_mul_left K))
    have hnonneg : 0 ≤ 1 * (L n).polyCentralMomentFun (q + 2) x +
        K * (L n).polyCentralMomentFun twoK x :=
      add_nonneg
        (mul_nonneg zero_le_one ((L n).polyCentralMomentFun_even_nonneg hq2_even x))
        (mul_nonneg hK0 ((L n).polyCentralMomentFun_even_nonneg h2K x))
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact abs_evalOn_sub_taylor_sum_le (L n) F hF x (q + 2) twoK hbound
  have hsum_eq :
      (fun n : ℕ ↦
        (L n).evalOn F x -
          ∑ s ∈ Finset.range (q + 1),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              (L n).polyCentralMomentFun s x) =
      fun n : ℕ ↦
        ((L n).evalOn F x -
          ∑ s ∈ Finset.range (q + 3),
            (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
              (L n).polyCentralMomentFun s x) +
        (iteratedDerivWithin (q + 1) f (closure I) x / ((q + 1).factorial : ℝ)) *
          (L n).polyCentralMomentFun (q + 1) x +
        (iteratedDerivWithin (q + 2) f (closure I) x / ((q + 2).factorial : ℝ)) *
          (L n).polyCentralMomentFun (q + 2) x := by
    ext n
    conv_rhs => rw [show q + 3 = (q + 1) + 1 + 1 from rfl, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring
  rw [hsum_eq]
  exact (hrem_q2.add (hmom_q1.const_mul_left _)).add (hmom_q2.const_mul_left _)

/-- **Sikkema's Pointwise Asymptotic Expansion Theorem** (little-`o` part): for an even integer
`q`, a convex subset `I ⊆ ℝ`, `x ∈ I`, and positive linear operators `L n` whose central moments of
orders `s ≤ q + 2` decay as `O(n^{-⌊(s + 1) / 2⌋})`, every continuous function `f` on `closure I`
of polynomial growth order `q` possessing a `q`-th iterated derivative within `closure I` at `x`
satisfies `(L n)(f)(x) = ∑_{s = 0}^q (D_{closure I}^s f(x) / s!) μ_{n, s}(x) + o(n^{-q / 2})`. -/
theorem sikkema_asymptotic_even {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    {q : ℕ} (hq : Even q)
    (hmom : ∀ s ≤ q + 2, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) q f)
    (hf_deriv : HasIteratedDerivOrderWithinAt q f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2))⁻¹ := by
  have hq_div : (q + 1) / 2 = q / 2 := by obtain ⟨p, rfl⟩ := hq; omega
  have hq2_div : (q + 2 + 1) / 2 = (q + 2) / 2 := by obtain ⟨p, rfl⟩ := hq; omega
  exact sikkema_asymptotic_core hconv hx (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth)
    (fun t ↦ ContinuousMap.coe_ofPolyGrowthOn_apply hf_cont hf_growth t)
    hq (hq.add even_two) le_rfl
    (by simpa only [hq_div] using hmom q (Nat.le_add_right q 2))
    (by simpa only [hq2_div] using hmom (q + 2) le_rfl)
    (hf_growth.mono_deg (Nat.le_add_right q 2)) (hf_cont x (subset_closure hx)) hf_deriv

/-- **Sikkema's Pointwise Asymptotic Expansion Theorem** (big-`O` refinement at growth `q + 2`):
under central-moment decay for `s ≤ q + 2` and `(q + 2)`-th iterated differentiability of `f`
within `closure I` at `x`, the even-order-`q` remainder improves from `o(n^{-q / 2})` to
`O(n^{-(q / 2 + 1)})`. -/
theorem sikkema_bigO_of_add_two {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    {q : ℕ} (hq : Even q)
    (hmom : ∀ s ≤ q + 2, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) (q + 2) f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (q + 2) f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹ := by
  have hq1_div : (q + 1 + 1) / 2 = q / 2 + 1 := by obtain ⟨p, rfl⟩ := hq; omega
  have hq2_div : (q + 2 + 1) / 2 = q / 2 + 1 := by obtain ⟨p, rfl⟩ := hq; omega
  have hq2_half : (q + 2) / 2 = q / 2 + 1 := by obtain ⟨p, rfl⟩ := hq; omega
  exact sikkema_bigO_core hconv hx (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth)
    (fun t ↦ ContinuousMap.coe_ofPolyGrowthOn_apply hf_cont hf_growth t)
    hq (hq.add even_two) le_rfl
    (by simpa only [hq1_div] using hmom (q + 1) (by omega))
    (by simpa only [hq2_div] using hmom (q + 2) le_rfl)
    (by simpa only [hq2_div, hq2_half] using hmom (q + 2) le_rfl)
    hf_growth hf_deriv

/-- Big-`O` refinement of Sikkema's theorem for functions presented with polynomial growth order `q`
rather than `q + 2`. -/
theorem sikkema_bigO_even {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    {q : ℕ} (hq : Even q)
    (hmom : ∀ s ≤ q + 2, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) q f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (q + 2) f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹ := by
  have heq : ContinuousMap.ofPolyGrowthOn hf_cont hf_growth =
      ContinuousMap.ofPolyGrowthOn hf_cont (hf_growth.mono_deg (Nat.le_add_right q 2)) := by
    apply Subtype.ext; ext t; simp
  rw [heq]
  exact sikkema_bigO_of_add_two hconv hx hq hmom hf_cont
    (hf_growth.mono_deg (Nat.le_add_right q 2)) hf_deriv

/-! ### 3. Arbitrary Polynomial-Growth Extension When All Moments Decay -/

/-- Asymptotic expansion of even order `q` directly for any element
`f : ContinuousMap.polyGrowthSubalgebra (closure I)` when all central moments decay at the
half-integer rate `O(n^{-⌊(s + 1) / 2⌋})`. -/
theorem sikkema_asymptotic_all_moments {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hmom : ∀ s : ℕ, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    (f : ContinuousMap.polyGrowthSubalgebra (closure I)) {q : ℕ} (hq : Even q)
    (hf_deriv : HasIteratedDerivOrderWithinAt q
      (fun t ↦ @dite ℝ (t ∈ closure I) (Classical.propDecidable _)
        (fun ht ↦ (f : C(closure I, ℝ)) ⟨t, ht⟩) (fun _ ↦ 0))
      (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn f x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s
            (fun t ↦ @dite ℝ (t ∈ closure I) (Classical.propDecidable _)
              (fun ht ↦ (f : C(closure I, ℝ)) ⟨t, ht⟩) (fun _ ↦ 0))
            (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2))⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ @dite ℝ (t ∈ closure I) (Classical.propDecidable _)
    (fun ht ↦ (f : C(closure I, ℝ)) ⟨t, ht⟩) (fun _ ↦ 0)
  obtain ⟨m, M, hM0, hM⟩ := ContinuousMap.mem_polyGrowthSubalgebra_iff.mp f.property
  have hg_m : Real.IsPolyGrowthOn (closure I) m g :=
    Real.isPolyGrowthOn_iff_exists_bound.mpr ⟨M, hM0, fun t ht ↦ by
      simpa only [g, ht, ↓reduceDIte] using hM ⟨t, ht⟩⟩
  let twoK : ℕ := 2 * max m (q + 2)
  have hg_cont : ContinuousOn g (closure I) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : (closure I).domRestrict g = (f : C(closure I, ℝ)) := by
      ext y; simp [g, Set.domRestrict, y.property]
    rw [hrestrict]
    exact (f : C(closure I, ℝ)).continuous
  have hq_div : (q + 1) / 2 = q / 2 := by obtain ⟨p, rfl⟩ := hq; omega
  have h2K_div : (twoK + 1) / 2 = twoK / 2 := by omega
  exact sikkema_asymptotic_core hconv hx f (fun t ↦ by simp only [t.property, ↓reduceDIte])
    hq (even_two_mul (max m (q + 2))) (by omega)
    (by simpa only [hq_div] using hmom q)
    (by simpa only [h2K_div] using hmom twoK)
    (hg_m.mono_deg (by omega)) (hg_cont x (subset_closure hx)) hf_deriv

/-- Degree-`2 * q` specialization of `sikkema_asymptotic_all_moments` for arbitrary `q : ℕ` and
`f : ContinuousMap.polyGrowthSubalgebra (closure I)` with remainder `=o[atTop] (n ^ q)⁻¹`. -/
theorem sikkema_asymptotic_two_mul {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hmom : ∀ s : ℕ, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (q : ℕ)
    (hf_deriv : HasIteratedDerivOrderWithinAt (2 * q)
      (fun t ↦ @dite ℝ (t ∈ closure I) (Classical.propDecidable _)
        (fun ht ↦ (f : C(closure I, ℝ)) ⟨t, ht⟩) (fun _ ↦ 0))
      (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn f x -
        ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDerivWithin s
            (fun t ↦ @dite ℝ (t ∈ closure I) (Classical.propDecidable _)
              (fun ht ↦ (f : C(closure I, ℝ)) ⟨t, ht⟩) (fun _ ↦ 0))
            (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  simpa only [Nat.mul_div_right q two_pos] using
    sikkema_asymptotic_all_moments hconv hx hmom f (even_two_mul q) hf_deriv

/-- Asymptotic expansion of order `2 * q` for a real function `f : ℝ → ℝ` of arbitrary polynomial
growth order `m` on `closure I` when all central moments decay as `O(n^{-⌊(s + 1) / 2⌋})`. -/
theorem sikkema_asymptotic_of_isPolyGrowthOn {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hmom : ∀ s : ℕ, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    (q : ℕ) {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (2 * q) f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  let twoK : ℕ := 2 * max m (2 * q + 2)
  have hq_div : (2 * q + 1) / 2 = q := by omega
  have h2K_div : (twoK + 1) / 2 = twoK / 2 := by omega
  have hcore := sikkema_asymptotic_core hconv hx
    (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth)
    (fun t ↦ ContinuousMap.coe_ofPolyGrowthOn_apply hf_cont hf_growth t)
    (even_two_mul q) (even_two_mul (max m (2 * q + 2))) (by omega)
    (by simpa only [hq_div, Nat.mul_div_right q two_pos] using hmom (2 * q))
    (by simpa only [h2K_div] using hmom twoK)
    (hf_growth.mono_deg (by omega)) (hf_cont x (subset_closure hx)) hf_deriv
  simpa only [Nat.mul_div_right q two_pos] using hcore

/-- Open-interval specialization of `sikkema_asymptotic_of_isPolyGrowthOn`: when `I` is an open
convex set and `x ∈ I`, whole-line iterated derivatives `iteratedDeriv s f x` replace
`iteratedDerivWithin s f (closure I) x`. -/
theorem sikkema_asymptotic_of_isOpen {I : Set ℝ} (hconv : Convex ℝ I) (hopen : IsOpen I)
    {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hmom : ∀ s : ℕ, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    (q : ℕ) {m : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderAt (2 * q) f x) :
    (fun n : ℕ ↦
      (L n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (2 * q + 1),
          (iteratedDeriv s f x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  have hnhds : closure I ∈ 𝓝 x := mem_of_superset (hopen.mem_nhds hx) subset_closure
  have hf_within : HasIteratedDerivOrderWithinAt (2 * q) f (closure I) x :=
    (hasIteratedDerivOrderWithinAt_closure_iff hopen hx).mpr hf_deriv
  have h := sikkema_asymptotic_of_isPolyGrowthOn hconv hx hmom q hf_cont hf_growth hf_within
  simpa only [iteratedDerivWithin_eq_iteratedDeriv_of_mem_nhds _ f hnhds] using h

/-- Big-`O` remainder refinement `O(n^{-(q / 2 + 1)})` for a function `f` of arbitrary polynomial
growth order `m` on `closure I` possessing a `(q + 2)`-th iterated derivative within `closure I`
at `x`, when all central moments decay as `O(n^{-⌊(s + 1) / 2⌋})`. -/
theorem sikkema_bigO_all_moments {I : Set ℝ} (hconv : Convex ℝ I) {x : ℝ} (hx : x ∈ I)
    {L : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hmom : ∀ s : ℕ, (fun n : ℕ ↦ (L n).polyCentralMomentFun s x) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹)
    {q m : ℕ} (hq : Even q) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure I))
    (hf_growth : Real.IsPolyGrowthOn (closure I) m f)
    (hf_deriv : HasIteratedDerivOrderWithinAt (q + 2) f (closure I) x) :
    (fun n : ℕ ↦
      (L n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) x -
        ∑ s ∈ Finset.range (q + 1),
          (iteratedDerivWithin s f (closure I) x / (s.factorial : ℝ)) *
            (L n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (q / 2 + 1))⁻¹ := by
  let twoK : ℕ := 2 * max m (q + 2)
  have hq1_div : (q + 1 + 1) / 2 = q / 2 + 1 := by obtain ⟨p, rfl⟩ := hq; omega
  have hq2_div : (q + 2 + 1) / 2 = q / 2 + 1 := by obtain ⟨p, rfl⟩ := hq; omega
  have h2K_div : (twoK + 1) / 2 = twoK / 2 := by omega
  exact sikkema_bigO_core hconv hx
    (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth)
    (fun t ↦ ContinuousMap.coe_ofPolyGrowthOn_apply hf_cont hf_growth t)
    hq (even_two_mul (max m (q + 2))) (by omega)
    (by simpa only [hq1_div] using hmom (q + 1))
    (by simpa only [hq2_div] using hmom (q + 2))
    (by simpa only [h2K_div] using hmom twoK)
    (hf_growth.mono_deg (by omega)) hf_deriv

/-! ### 4. Bernstein Central Moments and Sharpness Benchmark at `x = 1 / 2` -/

private noncomputable def bernsteinRawPoly (n : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 =>
      Polynomial.X * bernsteinRawPoly n k +
        Polynomial.C ((n : ℝ)⁻¹) * Polynomial.X * (1 - Polynomial.X) *
          Polynomial.derivative (bernsteinRawPoly n k)

private lemma bernsteinExpTypeOp_evalOn_monomial_eq_eval {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).evalOn
        (ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) k) x =
      (bernsteinRawPoly n k).eval x := by
  induction k generalizing x with
  | zero =>
    rw [ContinuousMap.polyGrowthMonomial_zero, evalOn_of_mem _ _ hx, bernsteinExpTypeOp_one]
    simp [bernsteinRawPoly]
  | succ k ih =>
    have hev : (bernsteinExpTypeOp n).evalOn
        (ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) k) =ᶠ[𝓝 x]
        fun y ↦ (bernsteinRawPoly n k).eval y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ ih hy
    have hd_op := hasDerivAt_bernsteinExpTypeOp_evalOn hn
      (ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) k) hx
    have hd_eq : ((n : ℝ) / (x * (1 - x))) *
        (bernsteinExpTypeOp n).evalOn
          (ContinuousMap.polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x *
            ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) k) x =
        (Polynomial.derivative (bernsteinRawPoly n k)).eval x :=
      hd_op.unique (((bernsteinRawPoly n k).hasDerivAt x).congr_of_eventuallyEq hev)
    rw [ContinuousMap.polyGrowthCenterShift_mul_eq_sub, ContinuousMap.polyGrowthMonomial_mul,
      Nat.add_comm 1 k, (bernsteinExpTypeOp n).evalOn_sub, (bernsteinExpTypeOp n).evalOn_smul,
      ih hx] at hd_eq
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [bernsteinRawPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    field_simp at hd_eq ⊢
    linarith

private lemma bernsteinExpTypeOp_polyCentralMomentFun_eq_sum_eval {n : ℕ} (hn : 1 ≤ n) (s : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).polyCentralMomentFun s x =
      ∑ k ∈ Finset.range (s + 1),
        (s.choose k : ℝ) * (-x) ^ (s - k) * (bernsteinRawPoly n k).eval x := by
  rw [(bernsteinExpTypeOp n).polyCentralMomentFun_eq_sum s x]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bernsteinExpTypeOp_evalOn_monomial_eq_eval hn k hx]

private lemma bernsteinRawPoly_eval_le_four (n : ℕ) (x : ℝ) :
    (bernsteinRawPoly n 0).eval x = 1 ∧
      (bernsteinRawPoly n 1).eval x = x ∧
      (bernsteinRawPoly n 2).eval x = x ^ 2 + (n : ℝ)⁻¹ * x * (1 - x) ∧
      (bernsteinRawPoly n 3).eval x =
        x * (x ^ 2 + (n : ℝ)⁻¹ * x * (1 - x)) +
          (n : ℝ)⁻¹ * x * (1 - x) * (2 * x + (n : ℝ)⁻¹ * (1 - 2 * x)) ∧
      (bernsteinRawPoly n 4).eval (1 / 2) =
        (1 / 16 : ℝ) + (3 / 8 : ℝ) * (n : ℝ)⁻¹ + (3 / 16 : ℝ) * (n : ℝ)⁻¹ ^ 2 -
          (1 / 8 : ℝ) * (n : ℝ)⁻¹ ^ 3 := by
  simp only [bernsteinRawPoly, Polynomial.derivative_zero, Polynomial.derivative_one,
    Polynomial.derivative_X, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_zero]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma bernsteinExpTypeOp_polyCentralMomentFun_two_aux {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).polyCentralMomentFun 2 x = x * (1 - x) / (n : ℝ) := by
  obtain ⟨h0, h1, h2, _, _⟩ := bernsteinRawPoly_eval_le_four n x
  rw [bernsteinExpTypeOp_polyCentralMomentFun_eq_sum_eval hn 2 hx,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  norm_num [Nat.choose]; ring

private lemma bernsteinExpTypeOp_polyCentralMomentFun_three_half {n : ℕ} (hn : 1 ≤ n) :
    (bernsteinExpTypeOp n).polyCentralMomentFun 3 (1 / 2) = 0 := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨h0, h1, h2, h3, _⟩ := bernsteinRawPoly_eval_le_four n (1 / 2)
  rw [bernsteinExpTypeOp_polyCentralMomentFun_eq_sum_eval hn 3 hx, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3]
  norm_num [Nat.choose]; ring

/-- Exact fourth central moment of the classical Bernstein operator at the midpoint `1 / 2` for
`1 ≤ n`: `(B_n((t - 1 / 2)^4))(1 / 2) = 3 / (16 * n ^ 2) - 1 / (8 * n ^ 3)`. -/
theorem bernsteinExpTypeOp_polyCentralMomentFun_four_half {n : ℕ} (hn : 1 ≤ n) :
    (bernsteinExpTypeOp n).polyCentralMomentFun 4 (1 / 2) =
      3 / (16 * (n : ℝ) ^ 2) - 1 / (8 * (n : ℝ) ^ 3) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨h0, h1, h2, h3, h4⟩ := bernsteinRawPoly_eval_le_four n (1 / 2)
  rw [bernsteinExpTypeOp_polyCentralMomentFun_eq_sum_eval hn 4 hx,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4]
  norm_num [Nat.choose]; ring

private lemma bernsteinExpTypeOp_hmom_half :
    ∀ s ≤ 4, (fun n : ℕ ↦ (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  intro s hs
  interval_cases s
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rw [polyCentralMomentFun_zero _ hx (bernsteinExpTypeOp_one n)]; norm_num
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [bernsteinExpTypeOp_polyCentralMomentFun_one hn hx]; simp
  · refine Asymptotics.IsBigO.of_bound (1 / 4) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [bernsteinExpTypeOp_polyCentralMomentFun_two_aux hn hx, show (2 + 1) / 2 = 1 from rfl,
      pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [bernsteinExpTypeOp_polyCentralMomentFun_three_half hn]; simp
  · refine Asymptotics.IsBigO.of_bound (3 / 16) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnonneg : 0 ≤ (bernsteinExpTypeOp n).polyCentralMomentFun 4 (1 / 2) :=
      (bernsteinExpTypeOp n).polyCentralMomentFun_even_nonneg (by decide) (1 / 2)
    have hval := bernsteinExpTypeOp_polyCentralMomentFun_four_half hn
    have hsub_nonneg : 0 ≤ 1 / (8 * (n : ℝ) ^ 3) := by positivity
    rw [show (4 + 1) / 2 = 2 from rfl, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hnonneg, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn0.le 2)), hval]
    have heq : (3 / 16 : ℝ) * ((n : ℝ) ^ 2)⁻¹ = 3 / (16 * (n : ℝ) ^ 2) := by ring
    linarith

private lemma bernsteinExpTypeOp_quartic_remainder_eq {m : ℕ}
    (hf_cont : ContinuousOn (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) m
      (fun t : ℝ ↦ (t - 1 / 2) ^ 4))
    {n : ℕ} (hn : 1 ≤ n) :
    (bernsteinExpTypeOp n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
        ∑ s ∈ Finset.range 3,
          (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
            (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
            (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2) =
      3 / (16 * (n : ℝ) ^ 2) - 1 / (8 * (n : ℝ) ^ 3) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hnhds : closure (Set.Ioo (0 : ℝ) 1) ∈ 𝓝 (1 / 2 : ℝ) :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) subset_closure
  have hf_eq : ContinuousMap.ofPolyGrowthOn hf_cont hf_growth =
      ContinuousMap.polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) ^ 4 := by
    apply Subtype.ext; ext t; simp
  have hsum_zero :
      ∑ s ∈ Finset.range 3,
        (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
          (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
          (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_lt : s < 4 := by have := Finset.mem_range.mp hs; omega
    have hderiv0 : iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
        (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_nhds s _ hnhds,
        ← iteratedDerivWithin_univ,
        show (fun t : ℝ ↦ (t - 1 / 2) ^ 4) = fun t ↦ Real.centerShift (1 / 2) t ^ 4 * 1 by
          ext t; simp,
        iteratedDerivWithin_centerShift_pow_mul uniqueDiffOn_univ (mem_univ _) 4
          (hasIteratedDerivOrderWithinAt_const 1),
        Nat.choose_eq_zero_of_lt hs_lt]
      simp
    rw [hderiv0, zero_div, zero_mul]
  rw [hf_eq, ← (bernsteinExpTypeOp n).polyCentralMomentFun_def, hsum_zero, sub_zero]
  exact bernsteinExpTypeOp_polyCentralMomentFun_four_half hn

/-- Concrete benchmark for `sikkema_bigO_even` on `Set.Ioo (0 : ℝ) 1`: for the classical Bernstein
operator `bernsteinExpTypeOp n`, expansion center `x = 1 / 2`, even truncation order `q = 2`, and
`f(t) = (t - 1 / 2) ^ 4`, the order-`2` Sikkema remainder is `=O[atTop] (n ^ 2)⁻¹`. -/
theorem bernsteinExpTypeOp_quartic_sikkema_bigO
    (hf_cont : ContinuousOn (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 2
      (fun t : ℝ ↦ (t - 1 / 2) ^ 4)) :
    (fun n : ℕ ↦
      (bernsteinExpTypeOp n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
        ∑ s ∈ Finset.range 3,
          (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
            (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
            (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2))
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hf_smooth : ContDiff ℝ (4 : ℕ) (fun t : ℝ ↦ (t - 1 / 2) ^ 4) :=
    (Real.contDiff_centerShift (1 / 2)).pow 4
  have hf_deriv : HasIteratedDerivOrderWithinAt (2 + 2) (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
      (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) :=
    (hasIteratedDerivOrderWithinAt_closure_iff isOpen_Ioo hx).mpr
      (HasIteratedDerivOrderAt.of_contDiff hf_smooth)
  simpa using sikkema_bigO_even (convex_Ioo 0 1) hx (q := 2) (by decide)
    bernsteinExpTypeOp_hmom_half hf_cont hf_growth hf_deriv

/-- Sharpness of the remainder exponent in Sikkema's theorem: for `bernsteinExpTypeOp n`,
`x = 1 / 2`, `q = 2`, and `f(t) = (t - 1 / 2) ^ 4`, the order-`2` Sikkema remainder is **not**
`=o[atTop] (n ^ 2)⁻¹` (so the general `=o[atTop] (n ^ (q / 2))⁻¹` rate cannot be improved to
`=o[atTop] (n ^ (q / 2 + 1))⁻¹` even for `C^∞` polynomials). -/
theorem bernsteinExpTypeOp_quartic_not_isLittleO {m : ℕ}
    (hf_cont : ContinuousOn (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (closure (Set.Ioo (0 : ℝ) 1)))
    (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) m
      (fun t : ℝ ↦ (t - 1 / 2) ^ 4)) :
    ¬ ((fun n : ℕ ↦
        (bernsteinExpTypeOp n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
          ∑ s ∈ Finset.range 3,
            (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
              (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
              (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2))
      =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  intro hlittle
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlittle.def (show (0 : ℝ) < 1 / 16 by norm_num))
  let n : ℕ := max N 3
  have hbound := hN n (le_max_left N 3)
  have hn3 : 3 ≤ n := le_max_right N 3
  rw [bernsteinExpTypeOp_quartic_remainder_eq hf_cont hf_growth (by omega)] at hbound
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hcub : 1 / (8 * (n : ℝ) ^ 3) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hlow : 7 / (48 * (n : ℝ) ^ 2) ≤ 3 / (16 * (n : ℝ) ^ 2) - 1 / (8 * (n : ℝ) ^ 3) := by
    have hsplit : 3 / (16 * (n : ℝ) ^ 2) - 1 / (24 * (n : ℝ) ^ 2) = 7 / (48 * (n : ℝ) ^ 2) := by
      ring
    linarith
  have hnonneg : 0 ≤ 3 / (16 * (n : ℝ) ^ 2) - 1 / (8 * (n : ℝ) ^ 3) :=
    le_trans (by positivity) hlow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn_pos.le 2))] at hbound
  have hrhs : (1 / 16 : ℝ) * ((n : ℝ) ^ 2)⁻¹ = 1 / (16 * (n : ℝ) ^ 2) := by ring
  have hstrict : 1 / (16 * (n : ℝ) ^ 2) < 7 / (48 * (n : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hn_pos 2]
  linarith

/-- Unconditional joint benchmark witness on `Set.Ioo (0 : ℝ) 1` certifying that the hypotheses of
`bernsteinExpTypeOp_quartic_sikkema_bigO` and `bernsteinExpTypeOp_quartic_not_isLittleO` are
inhabited at growth order `2`, yielding `=O[atTop] (n ^ 2)⁻¹` and `¬ =o[atTop] (n ^ 2)⁻¹`. -/
theorem bernsteinExpTypeOp_quartic_sikkema_sharpness :
    ∃ (hf_cont : ContinuousOn (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (closure (Set.Ioo (0 : ℝ) 1)))
      (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 2
        (fun t : ℝ ↦ (t - 1 / 2) ^ 4)),
      ((fun n : ℕ ↦
          (bernsteinExpTypeOp n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
            ∑ s ∈ Finset.range 3,
              (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
                (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
                (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2))
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ¬ ((fun n : ℕ ↦
          (bernsteinExpTypeOp n).evalOn (ContinuousMap.ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
            ∑ s ∈ Finset.range 3,
              (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
                (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
                (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2))
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have hf_cont : ContinuousOn (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (closure (Set.Ioo (0 : ℝ) 1)) :=
    ((continuous_id.sub continuous_const).pow 4).continuousOn
  have hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 2
      (fun t : ℝ ↦ (t - 1 / 2) ^ 4) := by
    rw [closure_Ioo_zero_one, Real.isPolyGrowthOn_of_isBounded isCompact_Icc.isBounded]
    exact (isCompact_Icc.image ((continuous_id.sub continuous_const).pow 4)).isBounded
  exact ⟨hf_cont, hf_growth, bernsteinExpTypeOp_quartic_sikkema_bigO hf_cont hf_growth,
    bernsteinExpTypeOp_quartic_not_isLittleO hf_cont hf_growth⟩

end PositiveLinearMap
