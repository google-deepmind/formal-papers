module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Peano Differentiability, Least-Squares Projections, and General Orthogonal Derivatives

Develops $n$-th order Peano differentiability on $\mathbb{R}$, the exact $L^2([0, 1])$
least-squares affine projection characterization of the first-order Legendre derivative, the general
$n$-th order orthogonal derivative limit theorem for compactly supported finite Borel measures and
unbounded finite-moment measures (for Peano-differentiable and $C^n$ functions), and classical
specializations to shifted Legendre, Legendre, Gegenbauer, and Jacobi polynomials together with
positive exactness and parameter-sharpness witnesses.

## Main declarations

* `Real.HasPeanoDerivAt`, `Real.hasPeanoDerivAt_def`, `Real.hasPeanoDerivAt_iff`,
  `Real.HasPeanoDerivAt.eq`, `Real.HasPeanoDerivAt.continuousAt`,
  `ContDiffAt.hasPeanoDerivAt`, `HasDerivAt.hasPeanoDerivAt`, `Polynomial.hasPeanoDerivAt`.
* `Real.leastSquaresLinearDerivApprox`, `Real.leastSquaresLinearDerivApprox_def`,
  `Real.integral_sq_sub_affine_eq`, `Real.integral_sq_sub_affine_ge`,
  `Real.integral_sq_sub_affine_eq_iff`, `Real.tendsto_leastSquaresLinearDerivApprox`.
* `MeasureTheory.orthogonalDerivApprox`, `MeasureTheory.orthogonalDerivApprox_def`,
  `MeasureTheory.orthogonalDerivApprox_eval_eq_of_natDegree_le`,
  `MeasureTheory.tendsto_orthogonalDerivApprox_of_ae_abs_le`,
  `MeasureTheory.tendsto_orthogonalDerivApprox_of_hasFiniteMoments`,
  `MeasureTheory.tendsto_orthogonalDerivApprox_of_contDiffAt_of_ae_abs_le`,
  `MeasureTheory.tendsto_orthogonalDerivApprox_of_contDiffAt_of_hasFiniteMoments`.
* `Polynomial.tendsto_shiftedLegendreDerivApprox`, `Polynomial.tendsto_legendreDerivApprox`,
  `Polynomial.tendsto_gegenbauerDerivApprox`, `Polynomial.tendsto_jacobiDerivApprox`.
* `Polynomial.legendreDerivApprox_two_sq`, `Polynomial.gegenbauerDerivApprox_zero_param_sharpness`.

## References

* Enno Diekema, *An extension of the orthogonal derivative with adjustable precision*,
  arXiv:2105.13019 (2021) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Asymptotics Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Peano Differentiability -/

namespace Real

/-- A real function `f : ℝ → ℝ` has `n`-th order Peano derivative `fn` at `x` if there exist
lower-order coefficients `c : Fin n → ℝ` such that
`f(x + t) - (∑ k < n, (c k / k!) t^k + (fn / n!) t^n) = o(t^n)` as `t → 0`. -/
@[expose]
def HasPeanoDerivAt (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (fn : ℝ) : Prop :=
  ∃ c : Fin n → ℝ,
    (fun t : ℝ ↦
      f (x + t) - (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
        fn / (n ! : ℝ) * t ^ n)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n)

/-- Definitional characterization of `Real.HasPeanoDerivAt`. -/
lemma hasPeanoDerivAt_def (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (fn : ℝ) :
    HasPeanoDerivAt f x n fn =
      ∃ c : Fin n → ℝ,
        (fun t : ℝ ↦
          f (x + t) - (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
            fn / (n ! : ℝ) * t ^ n)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n) :=
  rfl

/-- Equivalence characterization of `Real.HasPeanoDerivAt`. -/
lemma hasPeanoDerivAt_iff (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (fn : ℝ) :
    HasPeanoDerivAt f x n fn ↔
      ∃ c : Fin n → ℝ,
        (fun t : ℝ ↦
          f (x + t) - (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
            fn / (n ! : ℝ) * t ^ n)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n) :=
  Iff.rfl

private lemma eq_zero_of_isLittleO_pow {n : ℕ} {g : ℝ → ℝ}
    (hg : g =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n)) : g 0 = 0 := by
  rcases n with _ | n
  · refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    obtain ⟨s, hs, hb⟩ := (hg.bound hε).exists_mem
    simpa using hb 0 (mem_of_mem_nhds hs)
  · obtain ⟨s, hs, hb⟩ := (hg.bound zero_lt_one).exists_mem
    have h0 := hb 0 (mem_of_mem_nhds hs)
    simp only [zero_pow (Nat.succ_ne_zero n), norm_zero, mul_zero, norm_le_zero_iff] at h0
    exact h0

private lemma eq_zero_of_sum_isLittleO_pow {n : ℕ} {a : ℕ → ℝ}
    (h : (fun t : ℝ ↦ ∑ k ∈ range (n + 1), a k * t ^ k) =o[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ n)) :
    ∀ m ≤ n, a m = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hdiv : Tendsto
        (fun t : ℝ ↦ (∑ k ∈ range (n + 1), a k * t ^ k) / t ^ n * t ^ (n - m))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (∑ k ∈ range (n + 1), a k * t ^ k) / t ^ n)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := (h.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
      simpa [zero_mul] using h0.mul
        (((continuous_pow (n - m)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    have hsum_lim : Tendsto (fun t : ℝ ↦
        ∑ k ∈ range (n + 1), if k < m then (0 : ℝ) else a k * t ^ (k - m))
        (𝓝[≠] (0 : ℝ)) (𝓝 (a m)) := by
      have hterm : ∀ k ∈ range (n + 1),
          Tendsto (fun t : ℝ ↦ if k < m then (0 : ℝ) else a k * t ^ (k - m))
            (𝓝[≠] (0 : ℝ)) (𝓝 (if k = m then a m else 0)) := fun k _ ↦ by
        by_cases hkm : k < m
        · simp [hkm, hkm.ne]
        · by_cases heq : k = m
          · subst heq; simp
          · simp only [hkm, ↓reduceIte, heq]
            have hc : Tendsto (fun t : ℝ ↦ a k * t ^ (k - m)) (𝓝 (0 : ℝ))
                (𝓝 (a k * (0 : ℝ) ^ (k - m))) :=
              tendsto_const_nhds.mul ((continuous_pow (k - m)).continuousAt (x := (0 : ℝ))).tendsto
            simpa [zero_pow (show k - m ≠ 0 by omega)] using hc.mono_left nhdsWithin_le_nhds
      have hsingle : ∑ k ∈ range (n + 1), (if k = m then a m else (0 : ℝ)) = a m := by
        rw [Finset.sum_ite_eq' (range (n + 1)) m (fun _ ↦ a m)]
        simp [mem_range.mpr (Nat.lt_succ_of_le hm)]
      simpa [hsingle] using tendsto_finsetSum (range (n + 1)) hterm
    have h_eq : (fun t : ℝ ↦ (∑ k ∈ range (n + 1), a k * t ^ k) / t ^ n * t ^ (n - m)) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ ∑ k ∈ range (n + 1), if k < m then (0 : ℝ) else a k * t ^ (k - m)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
      rw [div_mul_eq_mul_div, mul_comm _ (t ^ (n - m)), mul_sum, sum_div]
      refine sum_congr rfl fun k hk ↦ ?_
      by_cases hkm : k < m
      · simp [ih k hkm (Nat.lt_succ_iff.mp (mem_range.mp hk)), hkm]
      · simp only [hkm, ↓reduceIte]
        rw [show t ^ n = t ^ (n - m) * t ^ m by rw [← pow_add, Nat.sub_add_cancel hm],
          show t ^ k = t ^ (k - m) * t ^ m by
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_not_lt hkm)]]
        field_simp [pow_ne_zero m ht, pow_ne_zero (n - m) ht]
    exact tendsto_nhds_unique (hsum_lim.congr' h_eq.symm) hdiv

/-- Uniqueness of the `n`-th Peano derivative. -/
theorem HasPeanoDerivAt.eq {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {fn₁ fn₂ : ℝ}
    (h₁ : HasPeanoDerivAt f x n fn₁) (h₂ : HasPeanoDerivAt f x n fn₂) : fn₁ = fn₂ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  have hdiff : (fun t : ℝ ↦
      (∑ k : Fin n, (c₂ k - c₁ k) / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
        (fn₂ - fn₁) / (n ! : ℝ) * t ^ n)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n) := by
    refine (hc₁.sub hc₂).congr_left fun t ↦ ?_
    simp only [sub_div, sub_mul, sum_sub_distrib]; ring
  let a : ℕ → ℝ := fun k ↦
    if hk : k < n then (c₂ ⟨k, hk⟩ - c₁ ⟨k, hk⟩) / ((k : ℕ)! : ℝ)
    else if k = n then (fn₂ - fn₁) / (n ! : ℝ) else 0
  have hrew : (fun t : ℝ ↦
      ∑ k : Fin n, (c₂ k - c₁ k) / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + (fn₂ - fn₁) / (n ! : ℝ) * t ^ n) =
      fun t : ℝ ↦ ∑ k ∈ range (n + 1), a k * t ^ k := by
    ext t
    rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have hfin : ∑ k : Fin n, (c₂ k - c₁ k) / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) =
        ∑ k : Fin n, a k * t ^ (k : ℕ) := sum_congr rfl fun k _ ↦ by simp [a, k.isLt]
    rw [hfin]; simp [a]
  rw [hrew] at hdiff
  have han := eq_zero_of_sum_isLittleO_pow hdiff n le_rfl
  simp only [a, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at han
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  exact ((div_eq_zero_iff.mp han).resolve_right hfac |> sub_eq_zero.mp).symm

/-- A function with an `n`-th order Peano derivative at `x` is continuous at `x`. -/
theorem HasPeanoDerivAt.continuousAt {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {fn : ℝ}
    (h : HasPeanoDerivAt f x n fn) : ContinuousAt f x := by
  obtain ⟨c, hc⟩ := h
  let P : ℝ → ℝ := fun t ↦ ∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) +
    fn / (n ! : ℝ) * t ^ n
  have hPcont : Continuous P :=
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow _)).add
      (continuous_const.mul (continuous_pow n))
  have h_tend0 : Tendsto (fun t : ℝ ↦ f (x + t) - P t) (𝓝 (0 : ℝ)) (𝓝 0) := by
    rcases n with _ | n
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hc.bound (half_pos hε)] with t ht
      have ht' : |f (x + t) - P t| ≤ (ε / 2) * 1 := by simpa [P] using ht
      simpa [Real.dist_eq] using ht'.trans_lt (by linarith)
    · exact hc.tendsto_zero_of_tendsto (by
        simpa [zero_pow (Nat.succ_ne_zero n)] using
          ((continuous_pow (n + 1)).continuousAt (x := (0 : ℝ))).tendsto)
  have h_fx : f x = P 0 := sub_eq_zero.mp (by simpa using eq_zero_of_isLittleO_pow hc)
  have h_fcont0 : Tendsto (fun t : ℝ ↦ f (x + t)) (𝓝 (0 : ℝ)) (𝓝 (f x)) := by
    simpa [sub_add_cancel, h_fx] using h_tend0.add hPcont.continuousAt.tendsto
  have hmap : Filter.map (fun t : ℝ ↦ x + t) (𝓝 (0 : ℝ)) = 𝓝 x := by simp
  rw [ContinuousAt, ← hmap]; exact h_fcont0

end Real

/-- Every `ContDiffAt ℝ n f x` function has `n`-th order Peano derivative `iteratedDeriv n f x`. -/
theorem ContDiffAt.hasPeanoDerivAt {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) : Real.HasPeanoDerivAt f x n (iteratedDeriv n f x) := by
  obtain ⟨u, hu_nhds, hu_on⟩ := hf.contDiffOn (m := (n : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let B : Set ℝ := Metric.ball x r
  have hxB : x ∈ B := Metric.mem_ball_self hr_pos
  have htaylor := taylor_isLittleO (convex_ball x r) hxB (hu_on.mono hr_sub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hxB)] at htaylor
  have ht_add : Tendsto (fun t : ℝ ↦ x + t) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto (0 : ℝ)
  refine ⟨fun k ↦ iteratedDeriv k f x, ?_⟩
  refine (htaylor.comp_tendsto ht_add).congr' (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ by simp)
  dsimp only [Function.comp_apply]
  rw [taylor_within_apply, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hsum : ∑ k : Fin n, iteratedDeriv k f x / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) =
      ∑ k : Fin n, (((k : ℕ)! : ℝ)⁻¹ * (x + t - x) ^ (k : ℕ)) •
        iteratedDerivWithin (k : ℕ) f B x := sum_congr rfl fun k _ ↦ by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hxB, add_sub_cancel_left, smul_eq_mul,
      div_eq_mul_inv]; ring
  dsimp only [B] at hsum
  rw [hsum, iteratedDerivWithin_of_isOpen Metric.isOpen_ball hxB, add_sub_cancel_left,
    smul_eq_mul, div_eq_mul_inv]
  ring_nf

/-- Every `HasDerivAt f f' x` function has first-order Peano derivative `f'`. -/
theorem HasDerivAt.hasPeanoDerivAt {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) : Real.HasPeanoDerivAt f x 1 f' := by
  refine ⟨fun _ ↦ f x, ?_⟩
  refine (hasDerivAt_iff_isLittleO_nhds_zero.mp hf).congr (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [Fin.sum_univ_one, Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      mul_one, Nat.factorial_one, pow_one, smul_eq_mul]; ring
  · simp

/-- Every real polynomial `p : ℝ[X]` has `n`-th order Peano derivative
`(Polynomial.derivative^[n] p).eval x` at `x`. -/
theorem Polynomial.hasPeanoDerivAt (p : ℝ[X]) (x : ℝ) (n : ℕ) :
    Real.HasPeanoDerivAt (fun y ↦ p.eval y) x n ((Polynomial.derivative^[n] p).eval x) := by
  have hcd : ContDiff ℝ ⊤ (fun y : ℝ ↦ p.eval y) := by
    have hrew : (fun y : ℝ ↦ p.eval y) =
        fun y ↦ ∑ k ∈ range (p.natDegree + 1), p.coeff k * y ^ k := by
      ext y; rw [eval_eq_sum_range]
    rw [hrew]; fun_prop
  have hiter : ∀ (m : ℕ) (q : ℝ[X]) (y : ℝ),
      iteratedDeriv m (fun z ↦ q.eval z) y = (Polynomial.derivative^[m] q).eval y := by
    intro m; induction m with
    | zero => intro q y; simp
    | succ m ih =>
      intro q y
      have hderiv : deriv (fun z ↦ q.eval z) = fun z ↦ q.derivative.eval z := by
        ext z; exact (Polynomial.hasDerivAt q z).deriv
      rw [iteratedDeriv_succ', hderiv, ih q.derivative y, Function.iterate_succ_apply]
  simpa [hiter n p x] using
    ContDiffAt.hasPeanoDerivAt (n := n) ((hcd.contDiffAt (x := x)).of_le (by simp))

/-! ### 2. Least-Squares Linear Projection Derivative -/

namespace Real

/-- First-order least-squares linear projection derivative approximation of `f` at `x` with step
`h`: `(6 / h) * ∫ u in 0..1, f (x + u * h) * (2 * u - 1)`. -/
@[expose]
def leastSquaresLinearDerivApprox (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (6 / h) * ∫ u in (0 : ℝ)..1, f (x + u * h) * (2 * u - 1)

/-- Definitional formula for `Real.leastSquaresLinearDerivApprox`. -/
lemma leastSquaresLinearDerivApprox_def (f : ℝ → ℝ) (x h : ℝ) :
    leastSquaresLinearDerivApprox f x h =
      (6 / h) * ∫ u in (0 : ℝ)..1, f (x + u * h) * (2 * u - 1) :=
  rfl

private lemma integral_two_mul_sub_one_sq :
    ∫ u in (0 : ℝ)..1, (2 * u - 1) ^ 2 = (1 / 3 : ℝ) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 3 / 6) ((2 * u - 1) ^ 2) u := fun u _ ↦
    ((((hasDerivAt_id u).const_mul 2 |>.sub_const 1).pow 3).div_const 6).congr_deriv (by
      simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ (2 * u - 1) ^ 2).intervalIntegrable 0 1)]
  norm_num

private lemma integral_two_mul_sub_one :
    ∫ u in (0 : ℝ)..1, (2 * u - 1) = (0 : ℝ) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * u - 1) u := fun u _ ↦
    ((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u - 1).intervalIntegrable 0 1)]
  norm_num

/-- Exact Pythagorean identity for the `L²([0, 1])` affine projection residual of `u ↦ f(x + u*h)`.
-/
theorem integral_sq_sub_affine_eq {f : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0)
    (hf1 : IntervalIntegrable (fun u ↦ f (x + u * h)) volume 0 1)
    (hf2 : IntervalIntegrable (fun u ↦ (f (x + u * h)) ^ 2) volume 0 1) (a b : ℝ) :
    let b₀ := leastSquaresLinearDerivApprox f x h
    let a₀ := (∫ u in (0 : ℝ)..1, f (x + u * h)) - b₀ * (x + h / 2)
    ∫ u in (0 : ℝ)..1, (f (x + u * h) - (a + b * (x + u * h))) ^ 2 =
      (∫ u in (0 : ℝ)..1, (f (x + u * h) - (a₀ + b₀ * (x + u * h))) ^ 2) +
        (a₀ - a + (b₀ - b) * (x + h / 2)) ^ 2 + h ^ 2 / 12 * (b₀ - b) ^ 2 := by
  intro b₀ a₀
  let g : ℝ → ℝ := fun u ↦ f (x + u * h)
  let psi : ℝ → ℝ := fun u ↦ 2 * u - 1
  have hpsi_cont : Continuous psi := by fun_prop
  let α₀ : ℝ := ∫ u in (0 : ℝ)..1, g u
  let β₀ : ℝ := b₀ * h / 2
  let α : ℝ := a + b * (x + h / 2)
  let β : ℝ := b * h / 2
  let L₀ : ℝ → ℝ := fun u ↦ a₀ + b₀ * (x + u * h)
  let L : ℝ → ℝ := fun u ↦ a + b * (x + u * h)
  have hL₀_eq : ∀ u, L₀ u = α₀ + β₀ * psi u := fun u ↦ by dsimp only [L₀, α₀, β₀, a₀, psi]; ring
  have hL_eq : ∀ u, L u = α + β * psi u := fun u ↦ by dsimp only [L, α, β, psi]; ring
  have hβ₀_eq : β₀ = 3 * ∫ u in (0 : ℝ)..1, g u * psi u := by
    dsimp only [β₀, b₀, leastSquaresLinearDerivApprox_def, g, psi]
    rw [mul_assoc, mul_comm (∫ u in (0 : ℝ)..1, f (x + u * h) * (2 * u - 1)) h, ← mul_assoc,
      div_mul_cancel₀ _ hh]; ring
  have hL₀_cont : Continuous L₀ := by fun_prop
  have hL₀_int : IntervalIntegrable L₀ volume 0 1 := hL₀_cont.intervalIntegrable 0 1
  have h_res_int : IntervalIntegrable (fun u ↦ g u - L₀ u) volume 0 1 := hf1.sub hL₀_int
  have h_orth1 : ∫ u in (0 : ℝ)..1, (g u - L₀ u) = 0 := by
    have hL₀_val : ∫ u in (0 : ℝ)..1, L₀ u = α₀ := by
      simp_rw [hL₀_eq]
      rw [intervalIntegral.integral_add (f := fun _ ↦ α₀) (g := fun u ↦ β₀ * psi u)
          intervalIntegrable_const ((hpsi_cont.const_mul β₀).intervalIntegrable 0 1),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul, integral_two_mul_sub_one, mul_zero, add_zero]
    rw [intervalIntegral.integral_sub hf1 hL₀_int, hL₀_val, sub_self]
  have h_orth2 : ∫ u in (0 : ℝ)..1, (g u - L₀ u) * psi u = 0 := by
    have hL₀psi_val : ∫ u in (0 : ℝ)..1, L₀ u * psi u = β₀ / 3 := by
      rw [show (fun u ↦ L₀ u * psi u) = fun u ↦ α₀ * psi u + β₀ * psi u ^ 2 from
          funext fun u ↦ by rw [hL₀_eq]; ring,
        intervalIntegral.integral_add (f := fun u ↦ α₀ * psi u) (g := fun u ↦ β₀ * psi u ^ 2)
          ((hpsi_cont.const_mul α₀).intervalIntegrable 0 1)
          (((hpsi_cont.pow 2).const_mul β₀).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, integral_two_mul_sub_one, mul_zero, zero_add,
        intervalIntegral.integral_const_mul, integral_two_mul_sub_one_sq]; ring
    rw [show (fun u ↦ (g u - L₀ u) * psi u) = fun u ↦ g u * psi u - L₀ u * psi u from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (hf1.mul_continuousOn hpsi_cont.continuousOn)
        ((by fun_prop : Continuous fun u ↦ L₀ u * psi u).intervalIntegrable 0 1),
      hL₀psi_val, hβ₀_eq]; ring
  have h_cross : ∫ u in (0 : ℝ)..1, (g u - L₀ u) * (L₀ u - L u) = 0 := by
    rw [show (fun u ↦ (g u - L₀ u) * (L₀ u - L u)) =
          fun u ↦ (α₀ - α) * (g u - L₀ u) + (β₀ - β) * ((g u - L₀ u) * psi u) from
        funext fun u ↦ by rw [hL₀_eq, hL_eq]; ring,
      intervalIntegral.integral_add (h_res_int.const_mul _)
        ((h_res_int.mul_continuousOn hpsi_cont.continuousOn).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h_orth1, h_orth2, mul_zero, mul_zero, add_zero]
  have h_diff_sq : ∫ u in (0 : ℝ)..1, (L₀ u - L u) ^ 2 = (α₀ - α) ^ 2 + (β₀ - β) ^ 2 / 3 := by
    rw [show (fun u ↦ (L₀ u - L u) ^ 2) =
          fun u ↦ ((α₀ - α) ^ 2 + 2 * (α₀ - α) * (β₀ - β) * psi u) + (β₀ - β) ^ 2 * psi u ^ 2
        from funext fun u ↦ by rw [hL₀_eq, hL_eq]; ring,
      intervalIntegral.integral_add (f := fun u ↦ (α₀ - α) ^ 2 + 2 * (α₀ - α) * (β₀ - β) * psi u)
        (g := fun u ↦ (β₀ - β) ^ 2 * psi u ^ 2)
        (intervalIntegrable_const.add ((hpsi_cont.const_mul _).intervalIntegrable 0 1))
        (((hpsi_cont.pow 2).const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_add (f := fun _ ↦ (α₀ - α) ^ 2)
        (g := fun u ↦ 2 * (α₀ - α) * (β₀ - β) * psi u)
        intervalIntegrable_const ((hpsi_cont.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one, mul_zero, add_zero,
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one_sq]; ring
  have h_res_sq_int : IntervalIntegrable (fun u ↦ (g u - L₀ u) ^ 2) volume 0 1 := by
    rw [show (fun u ↦ (g u - L₀ u) ^ 2) = fun u ↦ g u ^ 2 - g u * (2 * L₀ u) + L₀ u ^ 2 from
      funext fun _ ↦ by ring]
    exact (hf2.sub (hf1.mul_continuousOn (continuous_const.mul hL₀_cont).continuousOn)).add
      ((hL₀_cont.pow 2).intervalIntegrable 0 1)
  have h_cross_int : IntervalIntegrable (fun u ↦ 2 * ((g u - L₀ u) * (L₀ u - L u))) volume 0 1 :=
    (h_res_int.mul_continuousOn
      (by fun_prop : Continuous fun u ↦ L₀ u - L u).continuousOn).const_mul 2
  rw [show (fun u ↦ (f (x + u * h) - (a + b * (x + u * h))) ^ 2) =
        fun u ↦ ((g u - L₀ u) ^ 2 + 2 * ((g u - L₀ u) * (L₀ u - L u))) + (L₀ u - L u) ^ 2 from
      funext fun _ ↦ by dsimp only [g, L₀, L]; ring,
    intervalIntegral.integral_add (h_res_sq_int.add h_cross_int)
      ((by fun_prop : Continuous fun u ↦ (L₀ u - L u) ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_add h_res_sq_int h_cross_int,
    intervalIntegral.integral_const_mul, h_cross, mul_zero, add_zero, h_diff_sq,
    show α₀ - α = a₀ - a + (b₀ - b) * (x + h / 2) by dsimp only [α₀, α, a₀]; ring,
    show (β₀ - β) ^ 2 / 3 = h ^ 2 / 12 * (b₀ - b) ^ 2 by dsimp only [β₀, β]; ring]
  dsimp only [g, L₀]; ring

/-- **Least-squares optimality** of the affine fit with intercept `a₀` and slope
`b₀ = leastSquaresLinearDerivApprox f x h` on `[0, 1]`. -/
theorem integral_sq_sub_affine_ge {f : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0)
    (hf1 : IntervalIntegrable (fun u ↦ f (x + u * h)) volume 0 1)
    (hf2 : IntervalIntegrable (fun u ↦ (f (x + u * h)) ^ 2) volume 0 1) (a b : ℝ) :
    let b₀ := leastSquaresLinearDerivApprox f x h
    let a₀ := (∫ u in (0 : ℝ)..1, f (x + u * h)) - b₀ * (x + h / 2)
    ∫ u in (0 : ℝ)..1, (f (x + u * h) - (a₀ + b₀ * (x + u * h))) ^ 2 ≤
      ∫ u in (0 : ℝ)..1, (f (x + u * h) - (a + b * (x + u * h))) ^ 2 := by
  intro b₀ a₀
  have heq := integral_sq_sub_affine_eq hh hf1 hf2 a b
  dsimp only [a₀, b₀] at heq ⊢; rw [heq]
  have h1 : 0 ≤ ((∫ u in (0 : ℝ)..1, f (x + u * h)) - leastSquaresLinearDerivApprox f x h *
      (x + h / 2) - a + (leastSquaresLinearDerivApprox f x h - b) * (x + h / 2)) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ h ^ 2 / 12 * (leastSquaresLinearDerivApprox f x h - b) ^ 2 := by positivity
  linarith

/-- Uniqueness of the `L²([0, 1])` least-squares affine minimizer `(a₀, b₀)`. -/
theorem integral_sq_sub_affine_eq_iff {f : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0)
    (hf1 : IntervalIntegrable (fun u ↦ f (x + u * h)) volume 0 1)
    (hf2 : IntervalIntegrable (fun u ↦ (f (x + u * h)) ^ 2) volume 0 1) (a b : ℝ) :
    let b₀ := leastSquaresLinearDerivApprox f x h
    let a₀ := (∫ u in (0 : ℝ)..1, f (x + u * h)) - b₀ * (x + h / 2)
    (∫ u in (0 : ℝ)..1, (f (x + u * h) - (a + b * (x + u * h))) ^ 2 =
        ∫ u in (0 : ℝ)..1, (f (x + u * h) - (a₀ + b₀ * (x + u * h))) ^ 2) ↔
      a = a₀ ∧ b = b₀ := by
  intro b₀ a₀
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hpy := integral_sq_sub_affine_eq hh hf1 hf2 a b
    dsimp only [a₀, b₀] at heq hpy ⊢; rw [hpy] at heq
    have h1 : 0 ≤ ((∫ u in (0 : ℝ)..1, f (x + u * h)) - leastSquaresLinearDerivApprox f x h *
        (x + h / 2) - a + (leastSquaresLinearDerivApprox f x h - b) * (x + h / 2)) ^ 2 :=
      sq_nonneg _
    have h2 : 0 ≤ h ^ 2 / 12 * (leastSquaresLinearDerivApprox f x h - b) ^ 2 := by positivity
    have hb_term : h ^ 2 / 12 * (leastSquaresLinearDerivApprox f x h - b) ^ 2 = 0 := by linarith
    have ha_term : ((∫ u in (0 : ℝ)..1, f (x + u * h)) - leastSquaresLinearDerivApprox f x h *
        (x + h / 2) - a + (leastSquaresLinearDerivApprox f x h - b) * (x + h / 2)) ^ 2 = 0 := by
      linarith
    have hb_eq : b = leastSquaresLinearDerivApprox f x h := by
      have h12 : (0 : ℝ) < h ^ 2 / 12 := div_pos (sq_pos_of_ne_zero hh) (by norm_num)
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hb_term).resolve_left h12.ne'))).symm
    have ha_eq : a = (∫ u in (0 : ℝ)..1, f (x + u * h)) -
        leastSquaresLinearDerivApprox f x h * (x + h / 2) := by
      rw [hb_eq, sub_self, zero_mul, add_zero] at ha_term
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ha_term)).symm
    exact ⟨ha_eq, hb_eq⟩
  · rintro ⟨rfl, rfl⟩; rfl

end Real

/-! ### 3. General Orthogonal Derivative Theorem -/

namespace MeasureTheory

/-- The `n`-th order orthogonal derivative approximation of `f` at `x` with step `h` associated
with a measure `μ`, polynomial `p : ℝ[X]` of degree `n`, and squared norm `hNorm = ∫ p² dμ`:
`(p.leadingCoeff * n! / hNorm) * (1 / h^n) * ∫ u, f (x + h * u) * p(u) dμ`. -/
@[expose]
def orthogonalDerivApprox (μ : Measure ℝ) (p : ℝ[X]) (hNorm : ℝ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (p.leadingCoeff * (p.natDegree ! : ℝ) / hNorm) * (1 / h ^ p.natDegree) *
    ∫ u, f (x + h * u) * p.eval u ∂μ

/-- Definitional formula for `MeasureTheory.orthogonalDerivApprox`. -/
lemma orthogonalDerivApprox_def (μ : Measure ℝ) (p : ℝ[X]) (hNorm : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    orthogonalDerivApprox μ p hNorm f x h =
      (p.leadingCoeff * (p.natDegree ! : ℝ) / hNorm) * (1 / h ^ p.natDegree) *
        ∫ u, f (x + h * u) * p.eval u ∂μ :=
  rfl

private lemma abs_le_one_add_sq (u : ℝ) : |u| ≤ 1 + u ^ 2 := by
  rcases le_total |u| 1 with hu | hu <;> [linarith [sq_nonneg u]; nlinarith [sq_abs u]]

private lemma abs_eval_le_sum_mul_pow (p : ℝ[X]) (x u : ℝ) :
    |p.eval u| ≤
      (∑ j ∈ range (p.natDegree + 1), |p.coeff j|) * (2 + |x| + u ^ 2) ^ p.natDegree := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ range (p.natDegree + 1),
      |p.coeff j * u ^ j| ≤ |p.coeff j| * (2 + |x| + u ^ 2) ^ p.natDegree := fun j hj ↦ by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg u)
      (le_trans (abs_le_one_add_sq u) (by linarith [abs_nonneg x])) j).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x, sq_nonneg u])
        (Nat.lt_succ_iff.mp (mem_range.mp hj)))) (abs_nonneg _)
  exact (Finset.sum_le_sum hterm).trans_eq (sum_mul ..).symm

private lemma abs_growth_le_quad {f : ℝ → ℝ} {C₀ : ℝ} {M : ℕ}
    (hC : ∀ y : ℝ, |f y| ≤ C₀ * (1 + |y|) ^ M) {x h u : ℝ} (hh : |h| ≤ 1) :
    |f (x + h * u)| ≤ max C₀ 0 * (2 + |x| + u ^ 2) ^ M := by
  have hxy : 1 + |x + h * u| ≤ 2 + |x| + u ^ 2 := calc
    1 + |x + h * u| ≤ 1 + (|x| + |h * u|) := by gcongr; exact abs_add_le _ _
    _ = 1 + |x| + |h| * |u| := by rw [abs_mul]; ring
    _ ≤ 1 + |x| + 1 * |u| := by gcongr
    _ ≤ 1 + |x| + (1 + u ^ 2) := by gcongr; linarith [abs_le_one_add_sq u]
    _ = 2 + |x| + u ^ 2 := by ring
  exact (hC _).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy M) (le_max_right _ _)))

private lemma integral_pow_mul_eval_eq {μ : Measure ℝ} {p : ℝ[X]} {n : ℕ}
    (hμ : HasFiniteMoments μ) (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    (hNorm : ℝ) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0) :
    ∫ u, u ^ n * p.eval u ∂μ = hNorm / p.leadingCoeff := by
  let r : ℝ[X] := p - C p.leadingCoeff * X ^ n
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [degree_eq_natDegree hr0, Nat.cast_lt]
      refine lt_of_le_of_ne
        (natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le n))
          |>.mpr hp_deg.le) fun heq ↦ ?_
      have hlc := leadingCoeff_ne_zero.mpr hr0
      rw [leadingCoeff, heq] at hlc
      apply hlc; dsimp only [r]
      rw [coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, ← hp_deg, coeff_natDegree, sub_self]
  have hp_eq : p = C p.leadingCoeff * X ^ n + r := by dsimp only [r]; ring
  have h1 := integrable_mul_eval_of_hasFiniteMoments hμ (C p.leadingCoeff * X ^ n) p
  have h2 := integrable_mul_eval_of_hasFiniteMoments hμ r p
  have hp_eval : ∀ u : ℝ, p.eval u = (C p.leadingCoeff * X ^ n).eval u + r.eval u := fun u ↦ by
    rw [← eval_add, ← hp_eq]
  have hsplit : (fun u : ℝ ↦ (p.eval u) ^ 2) =
      fun u ↦ (C p.leadingCoeff * X ^ n).eval u * p.eval u + r.eval u * p.eval u :=
    funext fun u ↦ by simp only [hp_eval u, sq]; ring
  rw [hhNorm, hsplit, integral_add h1 h2, horth r hr_deg, add_zero]
  have hpull : ∫ u, (C p.leadingCoeff * X ^ n).eval u * p.eval u ∂μ =
      p.leadingCoeff * ∫ u, u ^ n * p.eval u ∂μ := by
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, integral_const_mul]
  rw [hpull, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hp_ne)]

private lemma integrable_taylorPoly_mul_eval {μ : Measure ℝ} {p : ℝ[X]} {n : ℕ}
    (hμ : HasFiniteMoments μ) (c : Fin n → ℝ) (fn h : ℝ) :
    Integrable (fun u : ℝ ↦
      (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * (h * u) ^ (k : ℕ) +
        fn / (n ! : ℝ) * (h * u) ^ n) * p.eval u) μ := by
  let Q : ℝ[X] := ∑ k : Fin n, C (c k / ((k : ℕ)! : ℝ) * h ^ (k : ℕ)) * X ^ (k : ℕ) +
    C (fn / (n ! : ℝ) * h ^ n) * X ^ n
  have hQ : (fun u : ℝ ↦
      (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * (h * u) ^ (k : ℕ) +
        fn / (n ! : ℝ) * (h * u) ^ n) * p.eval u) = fun u : ℝ ↦ Q.eval u * p.eval u := by
    ext u
    simp only [Q, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    congr 1; congr 1
    · exact sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    · rw [mul_pow]; ring
  rw [hQ]; exact integrable_mul_eval_of_hasFiniteMoments hμ Q p

private lemma integral_taylorPoly_mul_eval {μ : Measure ℝ} {p : ℝ[X]} {n : ℕ}
    (hμ : HasFiniteMoments μ) (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    (c : Fin n → ℝ) (fn : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (p.leadingCoeff * (n ! : ℝ) / hNorm) * (1 / h ^ n) *
      ∫ u, (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * (h * u) ^ (k : ℕ) +
        fn / (n ! : ℝ) * (h * u) ^ n) * p.eval u ∂μ = fn := by
  let Q : ℝ[X] := ∑ k : Fin n, C (c k / ((k : ℕ)! : ℝ) * h ^ (k : ℕ)) * X ^ (k : ℕ)
  have hQ_deg : Q.degree < (n : WithBot ℕ) := (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦
      (degree_C_mul_X_pow_le (k : ℕ) _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt))
  have hQ_eval : ∀ u : ℝ, Q.eval u = ∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * (h * u) ^ (k : ℕ) :=
    fun u ↦ by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  have hrew : (fun u : ℝ ↦
      (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * (h * u) ^ (k : ℕ) +
        fn / (n ! : ℝ) * (h * u) ^ n) * p.eval u) =
      fun u ↦ Q.eval u * p.eval u + (fn / (n ! : ℝ) * h ^ n) * (u ^ n * p.eval u) := by
    ext u; rw [← hQ_eval u, mul_pow]; ring
  have h1 := integrable_mul_eval_of_hasFiniteMoments hμ Q p
  have h2 : Integrable (fun u : ℝ ↦ (fn / (n ! : ℝ) * h ^ n) * (u ^ n * p.eval u)) μ := by
    simpa only [eval_pow, eval_X, mul_assoc] using
      (integrable_mul_eval_of_hasFiniteMoments hμ (X ^ n) p).const_mul (fn / (n ! : ℝ) * h ^ n)
  rw [hrew, integral_add h1 h2, horth Q hQ_deg, zero_add, integral_const_mul,
    integral_pow_mul_eval_eq hμ hp_ne hp_deg hNorm hhNorm horth]
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hhn : h ^ n ≠ 0 := pow_ne_zero n hh
  field_simp [hhNorm_pos.ne', hlc, hfac, hhn]

/-- **Exactness of orthogonal derivative formulas on polynomials of degree `≤ n`**: for any
finite-moment measure `μ`, orthogonal degree-`n` polynomial `p`, and polynomial `Q : ℝ[X]` with
`Q.natDegree ≤ n`, `orthogonalDerivApprox μ p hNorm (fun y ↦ Q.eval y) x h` equals the exact
`n`-th derivative `(Polynomial.derivative^[n] Q).eval x` for every `h ≠ 0`. -/
theorem orthogonalDerivApprox_eval_eq_of_natDegree_le {μ : Measure ℝ} {p Q : ℝ[X]} {n : ℕ}
    (hμ : HasFiniteMoments μ) (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    (hQ : Q.natDegree ≤ n) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    orthogonalDerivApprox μ p hNorm (fun y ↦ Q.eval y) x h =
      (derivative^[n] Q).eval x := by
  rw [orthogonalDerivApprox_def, hp_deg]
  have h_tay : ∀ t : ℝ, Q.eval (x + t) =
      ∑ k ∈ range (n + 1), (derivative^[k] Q).eval x / (k ! : ℝ) * t ^ k := by
    intro t
    have hev := (Q.taylor x).eval_eq_sum_range' (lt_of_le_of_lt
      (by rwa [natDegree_taylor]) (Nat.lt_succ_self n)) t
    rw [taylor_eval, add_comm t x] at hev
    rw [hev]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [taylor_coeff]
    have hhasse : ((k ! : ℝ) * (hasseDeriv k Q).eval x) = (derivative^[k] Q).eval x := by
      have hf := congrArg (eval x) (congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) Q)
      simpa [nsmul_eq_mul, eval_natCast] using hf
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [← hhasse]; field_simp [hk_ne]
  have hfun : (fun u : ℝ ↦ Q.eval (x + h * u) * p.eval u) =
      fun u : ℝ ↦ (∑ k : Fin n, ((derivative^[k] Q).eval x / ((k : ℕ)! : ℝ)) * (h * u) ^ (k : ℕ) +
        ((derivative^[n] Q).eval x / (n ! : ℝ)) * (h * u) ^ n) * p.eval u := by
    ext u; rw [h_tay (h * u), Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  rw [hfun]
  exact integral_taylorPoly_mul_eval hμ hp_ne hp_deg hhNorm_pos hhNorm horth
    (fun k ↦ (derivative^[k] Q).eval x) ((derivative^[n] Q).eval x) hh

private lemma tendsto_orthogonalDerivApprox_of_ae_abs_le_aux {μ : Measure ℝ} {p : ℝ[X]} {n : ℕ}
    [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ᵐ u ∂μ, |u| ≤ R)
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    {f : ℝ → ℝ} {x fn : ℝ} (hf : Real.HasPeanoDerivAt f x n fn)
    (hf_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun u ↦ f (x + h * u)) μ)
    {δ M : ℝ} (hδ : 0 < δ) (hM : ∀ y ∈ Set.Icc (x - R * δ) (x + R * δ), |f y| ≤ M) :
    Tendsto (orthogonalDerivApprox μ p hNorm f x) (𝓝[≠] 0) (𝓝 fn) := by
  have hμ : HasFiniteMoments μ := hasFiniteMoments_of_ae_abs_le hsupp
  obtain ⟨c, hc⟩ := hf
  let P : ℝ → ℝ := fun t ↦ ∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + fn / (n ! : ℝ) * t ^ n
  let rem : ℝ → ℝ := fun t ↦ f (x + t) - P t
  let K : ℝ := |p.leadingCoeff * (n ! : ℝ) / hNorm| * (∫ u, |u| ^ n * |p.eval u| ∂μ) + 1
  have hK_pos : 0 < K := by
    have hI : 0 ≤ ∫ u, |u| ^ n * |p.eval u| ∂μ :=
      integral_nonneg fun u ↦ mul_nonneg (pow_nonneg (abs_nonneg u) n) (abs_nonneg _)
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s_o, hs_o, hbound_o⟩ := (hc.bound (div_pos hε hK_pos)).exists_mem
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hs_o
  have hδ₀_pos : 0 < min δ (η / (R + 1)) := lt_min hδ (div_pos hη_pos (by linarith))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ₀_pos),
    hf_meas] with h hh_ne hh_ball hf_m
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
  have hh_le_δ : |h| ≤ δ := hh_ball.le.trans (min_le_left _ _)
  have hh_le_η : |h| * R < η := calc
    |h| * R ≤ |h| * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg h)
    _ < (η / (R + 1)) * (R + 1) :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le hh_ball (min_le_right _ _)) (by linarith)
    _ = η := div_mul_cancel₀ _ (by linarith)
  have hf_int : Integrable (fun u : ℝ ↦ f (x + h * u) * p.eval u) μ := by
    refine ((integrable_eval_of_hasFiniteMoments hμ p).norm.const_mul M).mono'
      (hf_m.mul p.continuous.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with u hu
    have hhu : |h * u| ≤ R * δ := by
      rw [abs_mul, mul_comm R δ]; exact mul_le_mul hh_le_δ hu (abs_nonneg u) hδ.le
    rw [abs_le] at hhu; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hM _ ⟨by linarith [hhu.1], by linarith [hhu.2]⟩) (abs_nonneg _)
  have hP_int := integrable_taylorPoly_mul_eval (p := p) hμ c fn h
  have hrem_int : Integrable (fun u : ℝ ↦ rem (h * u) * p.eval u) μ :=
    (hf_int.sub hP_int).congr (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.sub_apply, rem, P]; ring)
  have hsplit : (fun u : ℝ ↦ f (x + h * u) * p.eval u) =
      fun u : ℝ ↦ P (h * u) * p.eval u + rem (h * u) * p.eval u := funext fun _ ↦ by
    dsimp only [rem]; ring
  rw [orthogonalDerivApprox_def, hp_deg, hsplit, integral_add hP_int hrem_int, mul_add,
    integral_taylorPoly_mul_eval hμ hp_ne hp_deg hhNorm_pos hhNorm horth c fn hh_ne,
    Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul]
  have hrem_le : |∫ u, rem (h * u) * p.eval u ∂μ| ≤
      (ε / K) * |h| ^ n * ∫ u, |u| ^ n * |p.eval u| ∂μ := by
    have h_ae : ∀ᵐ u ∂μ,
        ‖rem (h * u) * p.eval u‖ ≤ (ε / K) * |h| ^ n * (|u| ^ n * |p.eval u|) := by
      filter_upwards [hsupp] with u hu
      have hb := hbound_o (h * u) (hη_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (abs_nonneg h)) hh_le_η))
      simp only [Real.norm_eq_abs, norm_pow] at hb
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |rem (h * u)| * |p.eval u| ≤ ((ε / K) * |h * u| ^ n) * |p.eval u| :=
            mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = (ε / K) * |h| ^ n * (|u| ^ n * |p.eval u|) := by rw [abs_mul, mul_pow]; ring
    have hint_rhs : Integrable (fun u : ℝ ↦ (ε / K) * |h| ^ n * (|u| ^ n * |p.eval u|)) μ := by
      let Q1 : ℝ[X] := (1 + X ^ 2) ^ n
      have hq : Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ n * |p.eval u|) μ :=
        (integrable_mul_eval_of_hasFiniteMoments hμ Q1 p).norm.congr
          (Eventually.of_forall fun u ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            simp only [Q1, eval_pow, eval_add, eval_one, eval_X, abs_pow,
              abs_of_nonneg (by positivity : 0 ≤ 1 + u ^ 2)])
      refine (hq.const_mul ((ε / K) * |h| ^ n)).mono'
        ((((continuous_abs.pow n).mul p.continuous.abs).const_mul _).aestronglyMeasurable) ?_
      filter_upwards with u; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg u) (abs_le_one_add_sq u) n) (abs_nonneg _)) (by positivity)
    have hnorm := norm_integral_le_integral_norm (μ := μ) (fun u : ℝ ↦ rem (h * u) * p.eval u)
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans
      ((integral_mono_ae hrem_int.norm hint_rhs h_ae).trans_eq (integral_const_mul _ _))
  have h1hn : |1 / h ^ n| = (|h| ^ n)⁻¹ := by rw [one_div, abs_inv, abs_pow]
  have hhn_pos : 0 < |h| ^ n := pow_pos (abs_pos.mpr hh_ne) n
  calc |p.leadingCoeff * (n ! : ℝ) / hNorm| * |1 / h ^ n| * |∫ u, rem (h * u) * p.eval u ∂μ|
      ≤ |p.leadingCoeff * (n ! : ℝ) / hNorm| * (|h| ^ n)⁻¹ *
          ((ε / K) * |h| ^ n * ∫ u, |u| ^ n * |p.eval u| ∂μ) := by
        rw [h1hn]; exact mul_le_mul_of_nonneg_left hrem_le (by positivity)
    _ = (ε / K) * (|p.leadingCoeff * (n ! : ℝ) / hNorm| * ∫ u, |u| ^ n * |p.eval u| ∂μ) := by
        field_simp [hhn_pos.ne']
    _ < (ε / K) * K := by gcongr; dsimp only [K]; linarith
    _ = ε := div_mul_cancel₀ _ hK_pos.ne'

/-- **General Orthogonal Derivative Theorem (compactly supported measure)**:
If `μ` is a finite Borel measure on `ℝ` supported `μ`-a.e. on `[-R, R]`, `p : ℝ[X]` is nonzero of
degree `n`, `hNorm = ∫ p² dμ > 0`, `p` is `μ`-orthogonal to all polynomials of degree `< n`,
`f` is `StronglyMeasurable` and bounded on `[x - R * δ, x + R * δ]` (`δ > 0`), and `f` has `n`-th
order Peano derivative `fn` at `x`, then `orthogonalDerivApprox μ p hNorm f x h → fn` as
`h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_orthogonalDerivApprox_of_ae_abs_le {μ : Measure ℝ} {p : ℝ[X]} {n : ℕ}
    [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ᵐ u ∂μ, |u| ≤ R)
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    {f : ℝ → ℝ} {x fn : ℝ} (hf : Real.HasPeanoDerivAt f x n fn)
    (hf_meas : StronglyMeasurable f)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - R * δ) (x + R * δ), |f y| ≤ M) :
    Tendsto (orthogonalDerivApprox μ p hNorm f x) (𝓝[≠] 0) (𝓝 fn) := by
  obtain ⟨δ, hδ, M, hM⟩ := hbdd
  exact tendsto_orthogonalDerivApprox_of_ae_abs_le_aux hR hsupp hp_ne hp_deg hhNorm_pos hhNorm horth
    hf (Eventually.of_forall fun h ↦ (hf_meas.measurable.comp
      (continuous_const.add (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable)
    hδ hM

private lemma peano_rem_div_bound {f : ℝ → ℝ} {x fn : ℝ} {n : ℕ} (c : Fin n → ℝ)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hb₁ : ∀ t : ℝ, |t| < δ₁ →
      |f (x + t) - (∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + fn / (n ! : ℝ) * t ^ n)| ≤
        |t| ^ n)
    {C₀ : ℝ} {M : ℕ} (hC : ∀ y : ℝ, |f y| ≤ C₀ * (1 + |y|) ^ M)
    {h : ℝ} (hh_ne : h ≠ 0) (hh_le : |h| ≤ 1) (u : ℝ) :
    let P := fun t : ℝ ↦ ∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + fn / (n ! : ℝ) * t ^ n
    let A₀ := ∑ k : Fin n, |c k / ((k : ℕ)! : ℝ)| * δ₁ ^ (k : ℕ) + |fn / (n ! : ℝ)| * δ₁ ^ n
    |(f (x + h * u) - P (h * u)) / h ^ n| ≤
      (1 + (max C₀ 0 + A₀) / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n) := by
  intro P A₀
  have h_base : 1 ≤ 2 + |x| + u ^ 2 := by linarith [abs_nonneg x, sq_nonneg u]
  have hA0_nn : 0 ≤ A₀ := add_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hdiv_nn : 0 ≤ (max C₀ 0 + A₀) / δ₁ ^ n :=
    div_nonneg (add_nonneg (le_max_right _ _) hA0_nn) (pow_nonneg hδ₁.le n)
  have h1A : 1 ≤ 1 + (max C₀ 0 + A₀) / δ₁ ^ n := by linarith
  by_cases hhu : |h * u| < δ₁
  · have hb := hb₁ (h * u) hhu
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hh_ne) n)]
    calc |f (x + h * u) - P (h * u)| ≤ |h * u| ^ n := hb
      _ = |h| ^ n * |u| ^ n := by rw [abs_mul, mul_pow]
      _ ≤ |h| ^ n * (2 + |x| + u ^ 2) ^ n := by
        gcongr; exact le_trans (abs_le_one_add_sq u) (by linarith [abs_nonneg x])
      _ ≤ |h| ^ n * ((1 + (max C₀ 0 + A₀) / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n)) := by
        gcongr
        exact (pow_le_pow_right₀ h_base (Nat.le_add_left n M)).trans
          (le_mul_of_one_le_left (pow_nonneg (by positivity) _) h1A)
      _ = _ := by ring
  · have hhu_ge : δ₁ ≤ |h| * |u| := by rw [← abs_mul]; exact not_lt.mp hhu
    have h_inv_h : |h|⁻¹ ≤ |u| / δ₁ := by
      rw [le_div_iff₀ hδ₁, inv_mul_le_iff₀ (abs_pos.mpr hh_ne)]; exact hhu_ge
    have hu_n_le : |u| ^ n ≤ (2 + |x| + u ^ 2) ^ (M + n) :=
      (pow_le_pow_left₀ (abs_nonneg u)
        (le_trans (abs_le_one_add_sq u) (by linarith [abs_nonneg x])) n).trans
        (pow_le_pow_right₀ h_base (Nat.le_add_left n M))
    have hf_bd : |f (x + h * u)| / |h| ^ n ≤
        (max C₀ 0 / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n) := by
      have h1 := abs_growth_le_quad hC hh_le (x := x) (u := u)
      have h2 : (|h| ^ n)⁻¹ ≤ (|u| / δ₁) ^ n := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) h_inv_h n
      have h3 : |u| ^ n ≤ (2 + |x| + u ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg u)
        (le_trans (abs_le_one_add_sq u) (by linarith [abs_nonneg x])) n
      calc |f (x + h * u)| / |h| ^ n = |f (x + h * u)| * (|h| ^ n)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (max C₀ 0 * (2 + |x| + u ^ 2) ^ M) * ((|u| / δ₁) ^ n) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (max C₀ 0 / δ₁ ^ n) * ((2 + |x| + u ^ 2) ^ M * |u| ^ n) := by rw [div_pow]; ring
        _ ≤ (max C₀ 0 / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n) := by rw [pow_add]; gcongr
    have hP_bd : |P (h * u)| / |h| ^ n ≤ (A₀ / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n) := by
      have hk_term : ∀ (k : ℕ) (hk : k ≤ n),
          |h * u| ^ k / |h| ^ n ≤ δ₁ ^ k / δ₁ ^ n * (2 + |x| + u ^ 2) ^ (M + n) := fun k hk ↦ by
        have hk_pow : |h * u| ^ k / |h| ^ n = (|h|⁻¹) ^ (n - k) * |u| ^ k := by
          rw [abs_mul, mul_pow, inv_pow,
            show |h| ^ n = |h| ^ (n - k) * |h| ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
          field_simp [pow_ne_zero k (abs_pos.mpr hh_ne).ne',
            pow_ne_zero (n - k) (abs_pos.mpr hh_ne).ne']
        have h1 : (|h|⁻¹) ^ (n - k) * |u| ^ k ≤ (|u| / δ₁) ^ (n - k) * |u| ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h_inv_h (n - k))
            (pow_nonneg (abs_nonneg u) k)
        have h2 : (|u| / δ₁) ^ (n - k) * |u| ^ k = (δ₁ ^ k / δ₁ ^ n) * |u| ^ n := by
          rw [div_pow, show δ₁ ^ n = δ₁ ^ (n - k) * δ₁ ^ k by rw [← pow_add, Nat.sub_add_cancel hk],
            show |u| ^ n = |u| ^ (n - k) * |u| ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
          field_simp [hδ₁.ne']
        rw [hk_pow]; exact h1.trans (h2.le.trans (by gcongr))
      have hP_abs : |P (h * u)| ≤ ∑ k : Fin n, |c k / ((k : ℕ)! : ℝ)| * |h * u| ^ (k : ℕ) +
          |fn / (n ! : ℝ)| * |h * u| ^ n := (abs_add_le _ _).trans (add_le_add
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
          rw [abs_mul, abs_pow])) (by rw [abs_mul, abs_pow]))
      refine (div_le_div_of_nonneg_right hP_abs (pow_nonneg (abs_nonneg h) n)).trans ?_
      rw [add_div, sum_div]
      have hsum : ∑ k : Fin n, |c k / ((k : ℕ)! : ℝ)| * |h * u| ^ (k : ℕ) / |h| ^ n ≤
          ∑ k : Fin n, |c k / ((k : ℕ)! : ℝ)| *
            (δ₁ ^ (k : ℕ) / δ₁ ^ n * (2 + |x| + u ^ 2) ^ (M + n)) :=
        sum_le_sum fun k _ ↦ by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hk_term (k : ℕ) k.isLt.le) (abs_nonneg _)
      have htop : |fn / (n ! : ℝ)| * |h * u| ^ n / |h| ^ n ≤
          |fn / (n ! : ℝ)| * (δ₁ ^ n / δ₁ ^ n * (2 + |x| + u ^ 2) ^ (M + n)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hk_term n le_rfl) (abs_nonneg _)
      refine (add_le_add hsum htop).trans_eq ?_
      dsimp only [A₀]; rw [add_div, sum_div, add_mul, sum_mul]
      exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ by ring) (by ring)
    calc |(f (x + h * u) - P (h * u)) / h ^ n| = |f (x + h * u) - P (h * u)| / |h| ^ n := by
          rw [abs_div, abs_pow]
      _ ≤ (|f (x + h * u)| + |P (h * u)|) / |h| ^ n :=
        div_le_div_of_nonneg_right (abs_sub _ _) (pow_nonneg (abs_nonneg h) n)
      _ = |f (x + h * u)| / |h| ^ n + |P (h * u)| / |h| ^ n := add_div _ _ _
      _ ≤ (max C₀ 0 / δ₁ ^ n + A₀ / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n) := by
        rw [add_mul]; exact add_le_add hf_bd hP_bd
      _ ≤ (1 + (max C₀ 0 + A₀) / δ₁ ^ n) * (2 + |x| + u ^ 2) ^ (M + n) := by
        rw [← add_div]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg (by positivity) _)

/-- **General Orthogonal Derivative Theorem (unbounded finite-moment measure)**:
If `μ` has finite moments of all orders, `p : ℝ[X]` is nonzero of degree `n`,
`hNorm = ∫ p² dμ > 0`, `p` is `μ`-orthogonal to all polynomials of degree `< n`, `f` is
`StronglyMeasurable` with polynomial growth `|f y| ≤ C * (1 + |y|) ^ M`, and `f` has `n`-th
order Peano derivative `fn` at `x`, then `orthogonalDerivApprox μ p hNorm f x h → fn` as
`h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_orthogonalDerivApprox_of_hasFiniteMoments {μ : Measure ℝ} {p : ℝ[X]} {n : ℕ}
    (hμ : HasFiniteMoments μ) (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    {f : ℝ → ℝ} {x fn : ℝ} (hf : Real.HasPeanoDerivAt f x n fn)
    (hf_meas : StronglyMeasurable f)
    (hgrowth : ∃ C₀ : ℝ, ∃ M : ℕ, ∀ y : ℝ, |f y| ≤ C₀ * (1 + |y|) ^ M) :
    Tendsto (orthogonalDerivApprox μ p hNorm f x) (𝓝[≠] 0) (𝓝 fn) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨C₀, M, hC⟩ := hgrowth
  let P : ℝ → ℝ := fun t ↦
    ∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + fn / (n ! : ℝ) * t ^ n
  let rem : ℝ → ℝ := fun t ↦ f (x + t) - P t
  have hPcont : Continuous P :=
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow _)).add
      (continuous_const.mul (continuous_pow n))
  obtain ⟨s_o, hs_o, hbound_o⟩ := (hc.bound (by norm_num : (0 : ℝ) < 1)).exists_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hs_o
  let A₀ : ℝ := ∑ k : Fin n, |c k / ((k : ℕ)! : ℝ)| * δ₁ ^ (k : ℕ) + |fn / (n ! : ℝ)| * δ₁ ^ n
  let A : ℝ := 1 + (max C₀ 0 + A₀) / δ₁ ^ n
  let Cp : ℝ := ∑ j ∈ range (p.natDegree + 1), |p.coeff j|
  let Q : ℝ[X] := C (A * Cp) * (C (2 + |x|) + X ^ 2) ^ (M + n + p.natDegree)
  have hF_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (fun u : ℝ ↦ rem (h * u) / h ^ n * p.eval u) μ :=
    Eventually.of_forall fun h ↦ by
      have hf_m : StronglyMeasurable (fun u : ℝ ↦ f (x + h * u)) :=
        (hf_meas.measurable.comp
          (continuous_const.add (continuous_const.mul continuous_id)).measurable).stronglyMeasurable
      have hP_m : StronglyMeasurable (fun u : ℝ ↦ P (h * u)) :=
        (hPcont.comp (continuous_const.mul continuous_id)).stronglyMeasurable
      exact ((hf_m.sub hP_m).measurable.div_const (h ^ n)).stronglyMeasurable.mul
        p.continuous.stronglyMeasurable |>.aestronglyMeasurable
  have h_le1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh; exact hh.le
  have h_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ u ∂μ,
      ‖rem (h * u) / h ^ n * p.eval u‖ ≤ Q.eval u := by
    filter_upwards [self_mem_nhdsWithin, h_le1] with h hh_ne hh_le
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh_ne
    refine Eventually.of_forall fun u ↦ ?_
    have hb₁ : ∀ t : ℝ, |t| < δ₁ → |rem t| ≤ |t| ^ n := fun t ht ↦ by
      simpa [rem, P, Real.norm_eq_abs, norm_pow, one_mul] using
        hbound_o t (hδ₁_sub (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]))
    have hrem := peano_rem_div_bound c hδ₁_pos hb₁ hC hh_ne hh_le u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |rem (h * u) / h ^ n| * |p.eval u|
        ≤ (A * (2 + |x| + u ^ 2) ^ (M + n)) * (Cp * (2 + |x| + u ^ 2) ^ p.natDegree) :=
          mul_le_mul hrem (abs_eval_le_sum_mul_pow p x u) (abs_nonneg _) (by positivity)
      _ = Q.eval u := by
        simp only [Q, eval_mul, eval_C, eval_pow, eval_add, eval_X, pow_add]; ring
  have h_lim : ∀ᵐ u ∂μ,
      Tendsto (fun h : ℝ ↦ rem (h * u) / h ^ n * p.eval u) (𝓝[≠] 0) (𝓝 0) := by
    refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu
      have hrem0 : rem 0 = 0 := by simpa [rem, P] using Real.eq_zero_of_isLittleO_pow hc
      simp [hrem0]
    · have hmul_t : Tendsto (fun h : ℝ ↦ h * u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc0 : Tendsto (fun h : ℝ ↦ h * u) (𝓝 (0 : ℝ)) (𝓝 (0 * u)) :=
            (continuous_id.mul continuous_const).continuousAt.tendsto
          rw [zero_mul] at hc0; exact hc0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh ⊢; exact mul_ne_zero hh hu
      have hdiv0 : Tendsto (fun t : ℝ ↦ rem t / t ^ n) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
        (hc.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
      have hlim_prod := (hdiv0.comp hmul_t).mul (tendsto_const_nhds (x := u ^ n * p.eval u))
      rw [zero_mul] at hlim_prod
      refine hlim_prod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
      dsimp only [Function.comp_apply]
      rw [mul_pow]; field_simp [hh, hu]
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun u ↦ Q.eval u) hF_meas h_bound
    (integrable_eval_of_hasFiniteMoments hμ Q) h_lim
  rw [integral_zero] at hdom
  have h_approx_tend := (tendsto_const_nhds (x := fn)).add
    ((tendsto_const_nhds (x := p.leadingCoeff * (n ! : ℝ) / hNorm)).mul hdom)
  rw [mul_zero, add_zero] at h_approx_tend
  refine h_approx_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h_le1] with h hh_ne hh_le
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh_ne
  have hf_int : Integrable (fun u : ℝ ↦ f (x + h * u) * p.eval u) μ := by
    let Qp : ℝ[X] := C (max C₀ 0 * Cp) * (C (2 + |x|) + X ^ 2) ^ (M + p.natDegree)
    refine (integrable_eval_of_hasFiniteMoments hμ Qp).mono'
      (((hf_meas.measurable.comp (continuous_const.add
        (continuous_const.mul continuous_id)).measurable).stronglyMeasurable).mul
        p.continuous.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |f (x + h * u)| * |p.eval u|
        ≤ (max C₀ 0 * (2 + |x| + u ^ 2) ^ M) * (Cp * (2 + |x| + u ^ 2) ^ p.natDegree) :=
          mul_le_mul (abs_growth_le_quad hC hh_le) (abs_eval_le_sum_mul_pow p x u)
            (abs_nonneg _) (by positivity)
      _ = Qp.eval u := by
        simp only [Qp, eval_mul, eval_C, eval_pow, eval_add, eval_X, pow_add]; ring
  have hP_int := integrable_taylorPoly_mul_eval (p := p) hμ c fn h
  have hrem_int : Integrable (fun u : ℝ ↦ rem (h * u) * p.eval u) μ :=
    (hf_int.sub hP_int).congr (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.sub_apply, rem, P]; ring)
  have hsplit : (fun u : ℝ ↦ f (x + h * u) * p.eval u) =
      fun u : ℝ ↦ P (h * u) * p.eval u + rem (h * u) * p.eval u := funext fun _ ↦ by
    dsimp only [rem]; ring
  rw [orthogonalDerivApprox_def, hp_deg, hsplit, integral_add hP_int hrem_int, mul_add,
    integral_taylorPoly_mul_eval hμ hp_ne hp_deg hhNorm_pos hhNorm horth c fn hh_ne]
  congr 1
  rw [show (fun u : ℝ ↦ rem (h * u) / h ^ n * p.eval u) =
      fun u : ℝ ↦ (1 / h ^ n) * (rem (h * u) * p.eval u) from funext fun _ ↦ by ring,
    integral_const_mul, ← mul_assoc]

/-- **`ContDiffAt` corollary on compactly supported measures**: if `μ` is finite and supported
`μ`-a.e. on `[-R, R]`, `p` is orthogonal of degree `n` with `hNorm > 0`, and `ContDiffAt ℝ n f x`,
then `orthogonalDerivApprox μ p hNorm f x h → iteratedDeriv n f x` as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_orthogonalDerivApprox_of_contDiffAt_of_ae_abs_le {μ : Measure ℝ} {p : ℝ[X]}
    {n : ℕ} [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ᵐ u ∂μ, |u| ≤ R)
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ n f x) :
    Tendsto (orthogonalDerivApprox μ p hNorm f x) (𝓝[≠] 0) (𝓝 (iteratedDeriv n f x)) := by
  obtain ⟨u, hu_nhds, hu_on⟩ := hf.contDiffOn (m := (n : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hf_cont : ContinuousOn f (Set.Icc (x - r₀) (x + r₀)) :=
    (hu_on.continuousOn).mono fun y hy ↦ hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [r₀] at hy; constructor <;> linarith [hy.1, hy.2])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let δ : ℝ := r₀ / (R + 1)
  have hδ_pos : 0 < δ := div_pos hr₀_pos (by linarith)
  have hRδ_le : R * δ ≤ r₀ :=
    (mul_le_mul_of_nonneg_right (by linarith : R ≤ R + 1) hδ_pos.le).trans_eq
      (mul_div_cancel₀ _ (by linarith))
  have hM' : ∀ y ∈ Set.Icc (x - R * δ) (x + R * δ), |f y| ≤ M := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmeas : ∀ᶠ h in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun u ↦ f (x + h * u)) μ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hcont_on : ContinuousOn (fun u ↦ f (x + h * u)) (Set.Icc (-R) R) :=
      hf_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun u hu ↦ by
          have hhu : |h * u| ≤ R * δ := by
            rw [abs_mul, mul_comm R δ]
            exact mul_le_mul hh.le (abs_le.mpr hu) (abs_nonneg u) hδ_pos.le
          rw [abs_le] at hhu; exact ⟨by linarith [hhu.1], by linarith [hhu.2]⟩
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Set.Icc (-R) R)
      (hsupp.mono fun _ hu ↦ abs_le.mp hu)]
    exact hcont_on.aestronglyMeasurable measurableSet_Icc
  exact tendsto_orthogonalDerivApprox_of_ae_abs_le_aux hR hsupp hp_ne hp_deg hhNorm_pos hhNorm
    horth hf.hasPeanoDerivAt hmeas hδ_pos hM'

/-- **`ContDiffAt` corollary on finite-moment measures**: if `μ` has finite moments, `p` is
orthogonal of degree `n` with `hNorm > 0`, `ContDiffAt ℝ n f x`, and `f` is `StronglyMeasurable`
with polynomial growth, then `orthogonalDerivApprox μ p hNorm f x h → iteratedDeriv n f x` as
`h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_orthogonalDerivApprox_of_contDiffAt_of_hasFiniteMoments {μ : Measure ℝ}
    {p : ℝ[X]} {n : ℕ} (hμ : HasFiniteMoments μ) (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    {hNorm : ℝ} (hhNorm_pos : 0 < hNorm) (hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ)
    (horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0)
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ n f x) (hf_meas : StronglyMeasurable f)
    (hgrowth : ∃ C : ℝ, ∃ M : ℕ, ∀ y : ℝ, |f y| ≤ C * (1 + |y|) ^ M) :
    Tendsto (orthogonalDerivApprox μ p hNorm f x) (𝓝[≠] 0) (𝓝 (iteratedDeriv n f x)) :=
  tendsto_orthogonalDerivApprox_of_hasFiniteMoments hμ hp_ne hp_deg hhNorm_pos hhNorm horth
    hf.hasPeanoDerivAt hf_meas hgrowth

end MeasureTheory

/-! ### 4. Least-Squares Convergence & Classical Orthogonal Derivative Specializations -/

namespace Real

/-- Convergence of the first-order least-squares linear projection derivative approximation
`leastSquaresLinearDerivApprox f x h → f'` as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_leastSquaresLinearDerivApprox {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasPeanoDerivAt f x 1 f') (hf_meas : StronglyMeasurable f)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - δ) (x + δ), |f y| ≤ M) :
    Tendsto (leastSquaresLinearDerivApprox f x) (𝓝[≠] 0) (𝓝 f') := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun u hu ↦ abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  let p : ℝ[X] := C (2 : ℝ) * X - C 1
  have hp_deg : p.natDegree = 1 := by
    dsimp only [p]; rw [natDegree_sub_C, natDegree_C_mul_X _ two_ne_zero]
  have hp_ne : p ≠ 0 := by intro h0; have he := congrArg (eval 0) h0; simp [p] at he
  have hp_lc : p.leadingCoeff = 2 := by
    dsimp only [p]
    rw [leadingCoeff_sub_of_degree_lt (by
      rw [degree_C one_ne_zero, degree_C_mul_X two_ne_zero]; exact zero_lt_one),
      leadingCoeff_C_mul_X]
  have hNorm : (1 / 3 : ℝ) = ∫ u, (p.eval u) ^ 2 ∂μ := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      show (fun u : ℝ ↦ (p.eval u) ^ 2) = fun u : ℝ ↦ (2 * u - 1) ^ 2 from
        funext fun u ↦ by simp [p], integral_two_mul_sub_one_sq]
  have horth : ∀ q : ℝ[X], q.degree < (1 : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0 := by
    intro q hq
    have hq_nat : q.natDegree = 0 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · have hlt : q.natDegree < 1 := by
          rw [degree_eq_natDegree hq0] at hq; exact Nat.cast_lt.mp hq
        omega
    rw [eq_C_of_natDegree_eq_zero hq_nat, ← intervalIntegral.integral_of_le zero_le_one,
      show (fun u : ℝ ↦ (C (q.coeff 0)).eval u * p.eval u) =
          fun u : ℝ ↦ q.coeff 0 * (2 * u - 1) from funext fun u ↦ by simp [p],
      intervalIntegral.integral_const_mul, integral_two_mul_sub_one, mul_zero]
  have hbdd' : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - 1 * δ) (x + 1 * δ), |f y| ≤ M := by
    simpa only [one_mul] using hbdd
  refine (tendsto_orthogonalDerivApprox_of_ae_abs_le (R := 1) zero_le_one hsupp hp_ne hp_deg
    (by norm_num) hNorm horth hf hf_meas hbdd').congr fun h ↦ ?_
  rw [orthogonalDerivApprox_def, hp_deg, hp_lc, leastSquaresLinearDerivApprox_def,
    show ∫ u, f (x + h * u) * p.eval u ∂μ = ∫ u in (0 : ℝ)..1, f (x + u * h) * (2 * u - 1) by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_congr fun u _ ↦ by simp [p, mul_comm h u],
    Nat.factorial_one, Nat.cast_one, mul_one]; ring

end Real

namespace Polynomial

private lemma ae_abs_le_one_restrict_Ioc {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioc a b)), |u| ≤ (1 : ℝ) := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun u hu ↦ abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

private lemma ae_abs_le_one_weighted {W : ℝ → ℝ} :
    ∀ᵐ u ∂(weightedIntervalMeasure W (-1) 1), |u| ≤ (1 : ℝ) :=
  (ae_iff.mpr (weightedIntervalMeasure_compl_Icc_eq_zero W (-1) 1)).mono fun _ hu ↦
    abs_le.mpr hu

private lemma choose_add_sub_one_eq_gamma' {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Ring.choose ((n : ℝ) + s - 1) n = Real.Gamma ((n : ℝ) + s) / ((n ! : ℝ) * Real.Gamma s) := by
  have h1 : (n ! : ℝ) * Ring.choose ((n : ℝ) + s - 1) n = (ascPochhammer ℝ n).eval s := by
    have h : (n ! : ℝ) * Ring.multichoose s n = (ascPochhammer ℕ n).smeval s := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s
    (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := n)
  rw [add_comm s (n : ℝ), ← h1] at h2
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, (Real.Gamma_pos_of_pos hs).ne'] at h2 ⊢
  linarith

private lemma legendre_orth_Ioc (n : ℕ) :
    let p : ℝ[X] := (legendre n).map (algebraMap ℚ ℝ)
    (p ≠ 0 ∧ p.natDegree = n ∧
      (2 / (2 * (n : ℝ) + 1)) = ∫ u, (p.eval u) ^ 2 ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)) ∧
      ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) →
        ∫ u, q.eval u * p.eval u ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)) = 0) := by
  intro p
  refine ⟨fun h0 ↦ ?_, natDegree_map_legendre n, ?_, fun q hq ↦ ?_⟩
  · have he := congrArg (eval (1 : ℝ)) h0; dsimp only [p] at he
    rw [eval_map, ← aeval_def, aeval_one_legendre, eval_zero] at he; exact one_ne_zero he
  · have hrew : (fun u : ℝ ↦ (p.eval u) ^ 2) =
        fun u : ℝ ↦ aeval u (legendre n) * aeval u (legendre n) := by
      ext u; dsimp only [p]; rw [eval_map, ← aeval_def, sq]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hrew,
      integral_aeval_legendre_mul]; simp
  · have hrew : (fun u : ℝ ↦ q.eval u * p.eval u) =
        fun u : ℝ ↦ (1 - u) ^ (0 : ℝ) * (1 + u) ^ (0 : ℝ) * q.eval u *
          (jacobiPoly ℝ 0 0 n).eval u := by
      ext u; dsimp only [p]; rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, eval_map,
        ← aeval_def, aeval_legendre_eq_eval_jacobiPoly]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hrew,
      integral_jacobiWeight_mul_poly_eq_zero (by norm_num) (by norm_num) n hq]

private lemma integral_Ioc_aeval_shiftedLegendre_mul (m k : ℕ) :
    ∫ u in (0 : ℝ)..1, aeval u (shiftedLegendre m) * aeval u (shiftedLegendre k) =
      if m = k then (2 * (m : ℝ) + 1)⁻¹ else 0 := by
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun s : ℝ ↦ aeval s (legendre m) * aeval s (legendre k)) (a := (0 : ℝ)) (b := 1) (-2) 1
  rw [mul_zero, zero_add, mul_one, show (-2 : ℝ) + 1 = -1 by norm_num, smul_eq_mul,
    intervalIntegral.integral_symm (-1) 1, integral_aeval_legendre_mul] at hsub
  have hrew : ∫ u in (0 : ℝ)..1, aeval u (shiftedLegendre m) * aeval u (shiftedLegendre k) =
      ∫ u in (0 : ℝ)..1, aeval (-2 * u + 1) (legendre m) * aeval (-2 * u + 1) (legendre k) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [aeval_shiftedLegendre_eq_legendre, aeval_shiftedLegendre_eq_legendre,
        show 1 - 2 * u = -2 * u + 1 by ring]
  rw [hrew]; apply mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0); rw [hsub]
  split_ifs with hmk
  · subst hmk; field_simp
  · simp

private lemma shiftedLegendre_orth_Ioc (n : ℕ) :
    let p : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)
    (p ≠ 0 ∧ p.natDegree = n ∧ p.leadingCoeff = (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) ∧
      (1 / (2 * (n : ℝ) + 1)) = ∫ u, (p.eval u) ^ 2 ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) →
        ∫ u, q.eval u * p.eval u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) = 0) := by
  intro p
  have hp_deg : p.natDegree = n := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre]
  refine ⟨fun h0 ↦ ?_, hp_deg, ?_, ?_, fun q hq ↦ ?_⟩
  · have he := congrArg (eval 1) h0
    have h1 : p.eval 1 = (-1 : ℝ) ^ n := by
      dsimp only [p]; rw [eval_map, ← algebraMap_int_eq, ← aeval_def,
        aeval_shiftedLegendre_eq_legendre, show (1 - 2 * 1 : ℝ) = -1 by norm_num,
        aeval_neg_one_legendre]
    rw [h1, eval_zero] at he; exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) he
  · rw [leadingCoeff_map_of_injective Int.cast_injective, leadingCoeff, natDegree_shiftedLegendre,
      coeff_shiftedLegendre, Nat.choose_self, Nat.cast_one, mul_one, two_mul]; simp
  · have hrew : (fun u : ℝ ↦ (p.eval u) ^ 2) =
        fun u : ℝ ↦ aeval u (shiftedLegendre n) * aeval u (shiftedLegendre n) := by
      ext u; dsimp only [p]; rw [eval_map, ← algebraMap_int_eq, ← aeval_def, sq]
    rw [← intervalIntegral.integral_of_le zero_le_one, hrew,
      integral_Ioc_aeval_shiftedLegendre_mul]; simp
  · have hrew1 : (fun u : ℝ ↦ q.eval u * p.eval u) =
        fun u : ℝ ↦ q.eval u * aeval (1 - 2 * u) (legendre n) := by
      ext u; dsimp only [p]
      rw [eval_map, ← algebraMap_int_eq, ← aeval_def, aeval_shiftedLegendre_eq_legendre]
    rw [← intervalIntegral.integral_of_le zero_le_one, hrew1]
    have hsub := intervalIntegral.smul_integral_comp_mul_add
      (f := fun s : ℝ ↦ q.eval ((1 - s) / 2) * aeval s (legendre n)) (a := (0 : ℝ)) (b := 1) (-2) 1
    rw [mul_zero, zero_add, mul_one, show (-2 : ℝ) + 1 = -1 by norm_num, smul_eq_mul,
      intervalIntegral.integral_symm (-1) 1] at hsub
    have hcon : ∫ u in (0 : ℝ)..1,
          q.eval ((1 - (-2 * u + 1)) / 2) * aeval (-2 * u + 1) (legendre n) =
        ∫ u in (0 : ℝ)..1, q.eval u * aeval (1 - 2 * u) (legendre n) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [show (1 - (-2 * u + 1)) / 2 = u by ring, show -2 * u + 1 = 1 - 2 * u by ring]
    let q' : ℝ[X] := q.comp (C (2 : ℝ)⁻¹ * (1 - X))
    have hq'_deg : q'.degree < (n : WithBot ℕ) := by
      rcases eq_or_ne q' 0 with hq'0 | hq'0
      · simp [hq'0]
      · have hq0 : q ≠ 0 := fun h0 ↦ hq'0 (by simp [q', h0])
        have h1 : (C (2 : ℝ)⁻¹ * (1 - X)).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by
          rw [show (1 - X : ℝ[X]) = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C])
        have h2 : q.natDegree < n := by rwa [degree_eq_natDegree hq0, Nat.cast_lt] at hq
        rw [degree_eq_natDegree hq'0, Nat.cast_lt]
        exact (natDegree_comp_le).trans_lt (by nlinarith)
    have hj : ∫ s in (-1 : ℝ)..1, q.eval ((1 - s) / 2) * aeval s (legendre n) = 0 := by
      have hrew2 : (fun s : ℝ ↦ q.eval ((1 - s) / 2) * aeval s (legendre n)) =
          fun s : ℝ ↦ (1 - s) ^ (0 : ℝ) * (1 + s) ^ (0 : ℝ) * q'.eval s *
            (jacobiPoly ℝ 0 0 n).eval s := by
        ext s; rw [aeval_legendre_eq_eval_jacobiPoly]
        simp only [q', Real.rpow_zero, one_mul, eval_comp, eval_mul, eval_C, eval_sub, eval_one,
          eval_X]
        rw [show (2 : ℝ)⁻¹ * (1 - s) = (1 - s) / 2 by ring]
      rw [hrew2, integral_jacobiWeight_mul_poly_eq_zero (by norm_num) (by norm_num) n hq'_deg]
    rw [← hcon]; rw [hj, neg_zero] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)

/-- **Shifted Legendre orthogonal derivative theorem** on `[x, x + h]` as `h → 0⁺`:
for any function `f` with `n`-th order Peano derivative `fn` at `x` that is `StronglyMeasurable`
and bounded on `[x, x + δ]` (`δ > 0`),
`(-1)^n * (Γ(2n + 2) / Γ(n + 1)) * (1 / h^(n + 1)) * ∫ u in x..x+h, f u * P̃_n((u - x)/h) → fn`
as `h → 0` along `𝓝[>] 0`. -/
theorem tendsto_shiftedLegendreDerivApprox {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {fn : ℝ}
    (hf : Real.HasPeanoDerivAt f x n fn) (hf_meas : StronglyMeasurable f)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc x (x + δ), |f y| ≤ M) :
    Tendsto (fun h : ℝ ↦ (-1 : ℝ) ^ n * (Real.Gamma (2 * (n : ℝ) + 2) / Real.Gamma ((n : ℝ) + 1)) *
        (1 / h ^ (n + 1)) * ∫ u in x..(x + h), f u * aeval ((u - x) / h) (shiftedLegendre n))
      (𝓝[>] 0) (𝓝 fn) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨δ, hδ, M, hM⟩ := hbdd
  let P : ℝ → ℝ := fun t ↦
    ∑ k : Fin n, c k / ((k : ℕ)! : ℝ) * t ^ (k : ℕ) + fn / (n ! : ℝ) * t ^ n
  have hP_cont : Continuous (fun y : ℝ ↦ P (y - x)) :=
    ((continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow _)).add
      (continuous_const.mul (continuous_pow n))).comp (continuous_id.sub continuous_const)
  let g : ℝ → ℝ := fun y ↦ if x ≤ y then f y else P (y - x)
  have hg_peano : Real.HasPeanoDerivAt g x n fn := ⟨c, by
    rw [isLittleO_iff]; intro ε hε
    obtain ⟨s, hs, hb⟩ := (hc.bound hε).exists_mem
    filter_upwards [hs] with t ht
    by_cases ht0 : 0 ≤ t
    · simpa [g, show x ≤ x + t by linarith, P] using hb t ht
    · rw [show g (x + t) - P t = 0 by simp [g, show ¬(x ≤ x + t) by linarith], norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _)⟩
  have hg_meas : StronglyMeasurable g :=
    StronglyMeasurable.ite measurableSet_Ici hf_meas hP_cont.stronglyMeasurable
  have hg_bdd : ∃ δ' > 0, ∃ M' : ℝ, ∀ y ∈ Set.Icc (x - 1 * δ') (x + 1 * δ'), |g y| ≤ M' := by
    obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
    refine ⟨δ, hδ, max M MP, fun y hy ↦ ?_⟩
    rw [one_mul] at hy
    by_cases hxy : x ≤ y
    · simpa [g, hxy] using (hM y ⟨hxy, hy.2⟩).trans (le_max_left _ _)
    · simpa [g, hxy, Real.norm_eq_abs] using
        (hMP y ⟨hy.1, (not_le.mp hxy).le⟩).trans (le_max_right _ _)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hsupp := ae_abs_le_one_restrict_Ioc (a := (0 : ℝ)) (b := 1) (by norm_num) le_rfl
  let p : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)
  obtain ⟨hp_ne, hp_deg, hp_lc, hNorm, horth⟩ := shiftedLegendre_orth_Ioc n
  refine ((tendsto_orthogonalDerivApprox_of_ae_abs_le (R := 1) zero_le_one hsupp hp_ne hp_deg
    (by positivity) hNorm horth hg_peano hg_meas hg_bdd).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := hh
  have hh_ne : h ≠ 0 := hh_pos.ne'
  rw [orthogonalDerivApprox_def, hp_deg, hp_lc]
  have hconst : (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) * (n ! : ℝ) / (1 / (2 * (n : ℝ) + 1)) =
      (-1 : ℝ) ^ n * (Real.Gamma (2 * (n : ℝ) + 2) / Real.Gamma ((n : ℝ) + 1)) := by
    have hch : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
      exact_mod_cast (by
        simpa [Nat.two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
    have hfac : ((2 * n + 1)! : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [show 2 * (n : ℝ) + 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, hfac, ← hch]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have hI : ∫ u, g (x + h * u) * p.eval u ∂μ =
      (1 / h) * ∫ u in x..(x + h), f u * aeval ((u - x) / h) (shiftedLegendre n) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.smul_integral_comp_mul_add
      (f := fun u : ℝ ↦ f u * aeval ((u - x) / h) (shiftedLegendre n)) (a := (0 : ℝ)) (b := 1) h x
    rw [mul_zero, zero_add, mul_one, add_comm h x, smul_eq_mul] at hsub
    have hcon : ∫ u in (0 : ℝ)..1, g (x + h * u) * p.eval u =
        ∫ u in (0 : ℝ)..1, f (h * u + x) * aeval ((h * u + x - x) / h) (shiftedLegendre n) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u ∂volume, u ≠ (0 : ℝ) by rw [ae_iff]; simp] with u _ hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hxy : x ≤ x + h * u := by nlinarith [hu.1, hh_pos]
      dsimp only [p]
      rw [show g (x + h * u) = f (h * u + x) by simp [g, hxy, add_comm],
        eval_map, ← algebraMap_int_eq, ← aeval_def,
        show (h * u + x - x) / h = u by field_simp [hh_ne]; ring]
    rw [hcon, ← hsub]; field_simp [hh_ne]
  rw [hconst, hI, pow_succ]; ring

/-- **Legendre orthogonal derivative theorem** on `[-1, 1]` as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_legendreDerivApprox {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {fn : ℝ}
    (hf : Real.HasPeanoDerivAt f x n fn) (hf_meas : StronglyMeasurable f)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - δ) (x + δ), |f y| ≤ M) :
    Tendsto (fun h : ℝ ↦
        (((legendre n).leadingCoeff : ℝ) * (n ! : ℝ) / (2 / (2 * (n : ℝ) + 1))) *
          (1 / h ^ n) * ∫ u in (-1 : ℝ)..1, f (x + h * u) * aeval u (legendre n))
      (𝓝[≠] 0) (𝓝 fn) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hsupp := ae_abs_le_one_restrict_Ioc (a := (-1 : ℝ)) (b := 1) le_rfl le_rfl
  obtain ⟨hp_ne, hp_deg, hNorm, horth⟩ := legendre_orth_Ioc n
  have hbdd' : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - 1 * δ) (x + 1 * δ), |f y| ≤ M := by
    simpa only [one_mul] using hbdd
  refine (tendsto_orthogonalDerivApprox_of_ae_abs_le (R := 1) zero_le_one hsupp hp_ne hp_deg
    (by positivity) hNorm horth hf hf_meas hbdd').congr fun h ↦ ?_
  rw [orthogonalDerivApprox_def, hp_deg,
    leadingCoeff_map_of_injective (RingHom.injective _) _,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [eval_map, aeval_def]
  rfl

private lemma integrableOn_Ioc_gegenbauerWeight {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (α - 1 / 2)) (Set.Ioc (-1 : ℝ) 1) volume := by
  have hj := intervalIntegrable_jacobiWeight_mul (α := α - 1 / 2) (β := α - 1 / 2)
    (by linarith) (by linarith) (f := fun _ ↦ (1 : ℝ)) continuousOn_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hj
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hj ⊢
  refine hj.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  simp only [mul_one, show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
  exact (Real.mul_rpow (sub_pos.mpr hu.2).le (by linarith [hu.1])).symm

/-- **Gegenbauer orthogonal derivative theorem** on `[-1, 1]` with weight
`(1 - u^2)^(α - 1/2)` (`0 < α`) as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_gegenbauerDerivApprox {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    {fn : ℝ} (hf : Real.HasPeanoDerivAt f x n fn) (hf_meas : StronglyMeasurable f)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - δ) (x + δ), |f y| ≤ M) :
    Tendsto (fun h : ℝ ↦
        ((2 : ℝ) ^ ((n : ℝ) + 2 * α - 1) * (n ! : ℝ) * Real.Gamma α *
          Real.Gamma ((n : ℝ) + α + 1) / (Real.pi * Real.Gamma ((n : ℝ) + 2 * α))) *
          (1 / h ^ n) *
          ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (α - 1 / 2) *
            (f (x + h * u) * (gegenbauerPoly ℝ α n).eval u))
      (𝓝[≠] 0) (𝓝 fn) := by
  let W : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (α - 1 / 2)
  let μ : Measure ℝ := weightedIntervalMeasure W (-1) 1
  have hW_meas : AEMeasurable W (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (α - 1 / 2)).aemeasurable
  have hW_nonneg : ∀ᵐ u ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), 0 ≤ W u :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun _ hu ↦ Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
  have hfin : IsFiniteMeasure μ :=
    isFiniteMeasure_weightedIntervalMeasure (integrableOn_Ioc_gegenbauerWeight hα)
  have hsupp := ae_abs_le_one_weighted (W := W)
  let p : ℝ[X] := gegenbauerPoly ℝ α n
  have hp_deg : p.natDegree = n := natDegree_gegenbauerPoly hα n
  have hp_ne : p ≠ 0 := by
    intro h0; have he := congrArg (eval 1) h0; rw [eval_zero] at he
    exact (eval_one_gegenbauerPoly_pos hα n).ne' he
  let hNorm : ℝ :=
    Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((n : ℝ) + 2 * α) /
      ((n ! : ℝ) * ((n : ℝ) + α) * (Real.Gamma α) ^ 2)
  have hhNorm_pos : 0 < hNorm := by
    have hΓ1 : 0 < Real.Gamma ((n : ℝ) + 2 * α) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hΓ2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hnα : 0 < (n : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity
  have hhNorm : hNorm = ∫ u, (p.eval u) ^ 2 ∂μ := by
    rw [integral_weightedIntervalMeasure_eq_intervalIntegral (by norm_num) hW_meas hW_nonneg]
    exact (integral_gegenbauerPoly_sq hα n).symm
  have horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0 := by
    intro q hq
    rw [integral_weightedIntervalMeasure_eq_intervalIntegral (by norm_num) hW_meas hW_nonneg]
    have hcon : ∫ u in (-1 : ℝ)..1, W u * (q.eval u * p.eval u) =
        (Ring.choose ((n : ℝ) + 2 * α - 1) n / Ring.choose ((n : ℝ) + α - 1 / 2) n) *
          ∫ u in (-1 : ℝ)..1, (1 - u) ^ (α - 1 / 2) * (1 + u) ^ (α - 1 / 2) * q.eval u *
            (jacobiPoly ℝ (α - 1 / 2) (α - 1 / 2) n).eval u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u ∂volume, u ≠ (1 : ℝ) by rw [ae_iff]; simp] with u _ hu
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu; dsimp only [W, p]
      rw [gegenbauerPoly_eq_C_mul_jacobiPoly hα n, eval_mul, eval_C,
        show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
        Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1])]; ring
    rw [hcon, integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) n hq, mul_zero]
  have hbdd' : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - 1 * δ) (x + 1 * δ), |f y| ≤ M := by
    simpa only [one_mul] using hbdd
  refine (tendsto_orthogonalDerivApprox_of_ae_abs_le (R := 1) zero_le_one hsupp hp_ne hp_deg
    hhNorm_pos hhNorm horth hf hf_meas hbdd').congr fun h ↦ ?_
  rw [orthogonalDerivApprox_def, hp_deg,
    integral_weightedIntervalMeasure_eq_intervalIntegral (by norm_num) hW_meas hW_nonneg]
  have hlc : p.leadingCoeff = 2 ^ n * Ring.choose ((n : ℝ) + α - 1) n := by
    dsimp only [p]; rw [leadingCoeff, hp_deg, coeff_gegenbauerPoly_self]
  have hΓ_step : Real.Gamma ((n : ℝ) + α + 1) = ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α) :=
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2pow : (2 : ℝ) ^ n / (2 : ℝ) ^ (1 - 2 * α) = (2 : ℝ) ^ ((n : ℝ) + 2 * α - 1) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_sub two_pos]; congr 1; ring
  have hconst : p.leadingCoeff * (n ! : ℝ) / hNorm =
      (2 : ℝ) ^ ((n : ℝ) + 2 * α - 1) * (n ! : ℝ) * Real.Gamma α *
        Real.Gamma ((n : ℝ) + α + 1) / (Real.pi * Real.Gamma ((n : ℝ) + 2 * α)) := by
    rw [hlc, choose_add_sub_one_eq_gamma' hα n, hΓ_step]; dsimp only [hNorm]; rw [← h2pow]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, (Real.Gamma_pos_of_pos hα).ne',
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        0 < (n : ℝ) + 2 * α)).ne',
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) + α ≠ 0), Real.pi_pos.ne',
      (Real.rpow_pos_of_pos two_pos (1 - 2 * α)).ne']
  rw [hconst]

/-- **Jacobi orthogonal derivative theorem** on `[-1, 1]` with weight
`(1 - u)^α * (1 + u)^β` (`-1 < α`, `-1 < β`) as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_jacobiDerivApprox {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℝ}
    {x : ℝ} {n : ℕ} {fn : ℝ} (hf : Real.HasPeanoDerivAt f x n fn)
    (hf_meas : StronglyMeasurable f)
    (hbdd : ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Set.Icc (x - δ) (x + δ), |f y| ≤ M) :
    Tendsto (fun h : ℝ ↦
        ((n ! : ℝ) * Real.Gamma (α + β + 2 * (n : ℝ) + 2) /
          ((2 : ℝ) ^ ((n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + α + 1) *
            Real.Gamma ((n : ℝ) + β + 1))) *
          (1 / h ^ n) *
          ∫ u in (-1 : ℝ)..1, (1 - u) ^ α * (1 + u) ^ β *
            (f (x + h * u) * (jacobiPoly ℝ α β n).eval u))
      (𝓝[≠] 0) (𝓝 fn) := by
  let W : ℝ → ℝ := fun u ↦ (1 - u) ^ α * (1 + u) ^ β
  let μ : Measure ℝ := weightedIntervalMeasure W (-1) 1
  have hW_int : IntegrableOn W (Set.Ioc (-1 : ℝ) 1) volume := by
    simpa [W, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      intervalIntegrable_jacobiWeight_mul hα hβ (f := fun _ ↦ (1 : ℝ)) continuousOn_const
  have hW_meas : AEMeasurable W (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (((measurable_const.sub measurable_id).pow_const α).mul
      ((measurable_const.add measurable_id).pow_const β)).aemeasurable
  have hW_nonneg : ∀ᵐ u ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), 0 ≤ W u :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hu ↦ mul_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _) (Real.rpow_nonneg (by linarith [hu.1]) _))
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_weightedIntervalMeasure hW_int
  have hsupp := ae_abs_le_one_weighted (W := W)
  have hreg : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let p : ℝ[X] := jacobiPoly ℝ α β n
  have hp_deg : p.natDegree = n := natDegree_jacobiPoly α β n hreg
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hc := coeff_jacobiPoly_self_ne_zero α β n hreg
    rw [show jacobiPoly ℝ α β n = p from rfl, h0, coeff_zero] at hc; exact hc rfl
  let hNorm : ℝ := ∫ u, (p.eval u) ^ 2 ∂μ
  have hhNorm_eq : hNorm =
      ∫ u in (-1 : ℝ)..1, (1 - u) ^ α * (1 + u) ^ β * ((jacobiPoly ℝ α β n).eval u) ^ 2 := by
    dsimp only [hNorm, W]
    rw [integral_weightedIntervalMeasure_eq_intervalIntegral (by norm_num) hW_meas hW_nonneg]
  have hhNorm_pos : 0 < hNorm := by
    rw [hhNorm_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [integral_jacobiPoly_zero_sq hα hβ, ProbabilityTheory.beta]
      exact mul_pos (Real.rpow_pos_of_pos two_pos _) (div_pos (mul_pos
        (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by linarith)))
    · rw [integral_jacobiPoly_sq hα hβ n (Or.inl hn0)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      exact mul_pos (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith))
        (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
          (Real.Gamma_pos_of_pos (by linarith))) (mul_pos
          (Real.Gamma_pos_of_pos (by linarith)) (Nat.cast_pos.mpr n.factorial_pos)))
  have horth : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → ∫ u, q.eval u * p.eval u ∂μ = 0 :=
    fun q hq ↦ by
      rw [integral_weightedIntervalMeasure_eq_intervalIntegral (by norm_num) hW_meas hW_nonneg]
      simpa [W, p, mul_assoc] using integral_jacobiWeight_mul_poly_eq_zero hα hβ n hq
  refine (tendsto_orthogonalDerivApprox_of_ae_abs_le (R := 1) zero_le_one hsupp hp_ne hp_deg
    hhNorm_pos rfl horth hf hf_meas (by simpa only [one_mul] using hbdd)).congr fun h ↦ ?_
  rw [orthogonalDerivApprox_def, hp_deg,
    integral_weightedIntervalMeasure_eq_intervalIntegral (by norm_num) hW_meas hW_nonneg]
  have hlc : p.leadingCoeff = Ring.choose (α + β + 2 * n) n / 2 ^ n := by
    dsimp only [p]; rw [leadingCoeff, hp_deg, coeff_jacobiPoly_self]
  have hconst : p.leadingCoeff * (n ! : ℝ) / hNorm = (n ! : ℝ) *
      Real.Gamma (α + β + 2 * (n : ℝ) + 2) / ((2 : ℝ) ^ ((n : ℝ) + α + β + 1) *
        Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1)) := by
    rw [hhNorm_eq, hlc]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [integral_jacobiPoly_zero_sq hα hβ, ProbabilityTheory.beta,
        show α + 1 + (β + 1) = α + β + 2 by ring]
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, pow_zero, div_one,
        Ring.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one]
      field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne',
        (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne',
        (Real.Gamma_pos_of_pos (by linarith : 0 < α + β + 2)).ne',
        (Real.rpow_pos_of_pos two_pos (α + β + 1)).ne']
    · rw [integral_jacobiPoly_sq hα hβ n (Or.inl hn0)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hΓ_n : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hch_gamma : Ring.choose (α + β + 2 * (n : ℝ)) n =
          Real.Gamma (α + β + 2 * (n : ℝ) + 1) /
            ((n ! : ℝ) * Real.Gamma ((n : ℝ) + α + β + 1)) := by
        rw [show α + β + 2 * (n : ℝ) = (n : ℝ) + ((n : ℝ) + α + β + 1) - 1 by ring,
          choose_add_sub_one_eq_gamma' (by linarith : 0 < (n : ℝ) + α + β + 1) n]
        congr 2; ring
      have hΓ_step : Real.Gamma (α + β + 2 * (n : ℝ) + 2) =
          (2 * (n : ℝ) + α + β + 1) * Real.Gamma (α + β + 2 * (n : ℝ) + 1) := by
        rw [show α + β + 2 * (n : ℝ) + 2 = (α + β + 2 * (n : ℝ) + 1) + 1 by ring,
          Real.Gamma_add_one (by linarith : α + β + 2 * (n : ℝ) + 1 ≠ 0)]; ring
      have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ (α + β + 1) = (2 : ℝ) ^ ((n : ℝ) + α + β + 1) := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]; congr 1; ring
      rw [hch_gamma, hΓ_step, ← h2pow]
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
        (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + α + 1)).ne',
        (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + β + 1)).ne', hΓ_n,
        (Real.Gamma_pos_of_pos (by linarith : 0 < α + β + 2 * (n : ℝ) + 1)).ne',
        (by linarith : 2 * (n : ℝ) + α + β + 1 ≠ 0),
        (Real.rpow_pos_of_pos two_pos (α + β + 1)).ne', (by positivity : (2 : ℝ) ^ n ≠ 0)]
  rw [hconst]

/-! ### 5. Exactness and Parameter-Sharpness Witnesses -/

/-- **Positive exact witness**: applying the degree-`2` Legendre orthogonal derivative formula to
`f(y) = y ^ 2` recovers the exact second derivative `2` identically for every `x : ℝ` and `h ≠ 0`.
-/
theorem legendreDerivApprox_two_sq (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (((legendre 2).leadingCoeff : ℝ) * (2 ! : ℝ) / (2 / (2 * (2 : ℝ) + 1))) * (1 / h ^ 2) *
        ∫ u in (-1 : ℝ)..1, (x + h * u) ^ 2 * aeval u (legendre 2) = 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ : HasFiniteMoments μ :=
    hasFiniteMoments_of_ae_abs_le (ae_abs_le_one_restrict_Ioc le_rfl le_rfl)
  obtain ⟨hp_ne, hp_deg, hNorm, horth⟩ := legendre_orth_Ioc 2
  have hNorm' : (2 / (2 * (2 : ℝ) + 1)) =
      ∫ u, ((legendre 2).map (algebraMap ℚ ℝ)).eval u ^ 2 ∂μ := by simpa using hNorm
  have hexact := orthogonalDerivApprox_eval_eq_of_natDegree_le hμ hp_ne hp_deg (by norm_num)
    hNorm' horth (Q := X ^ 2) (by simp) x hh
  rw [orthogonalDerivApprox_def, hp_deg, leadingCoeff_map_of_injective (RingHom.injective _) _,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hexact
  have hder : (derivative^[2] (X ^ 2 : ℝ[X])).eval x = 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_X_sq]; simp
  rw [hder] at hexact; simpa [eval_map, aeval_def] using hexact

/-- **Sharpness witness for `0 < α` in Gegenbauer derivative**: at the boundary parameter `α = 0`
and degree `n = 1`, `gegenbauerPoly ℝ 0 1 = 0`, its `L²` norm vanishes, and
`orthogonalDerivApprox` produces `0` instead of `1` on `f(y) = y`. -/
theorem gegenbauerDerivApprox_zero_param_sharpness (h : ℝ) :
    gegenbauerPoly ℝ 0 1 = 0 ∧
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ ((0 : ℝ) - 1 / 2) *
          ((gegenbauerPoly ℝ 0 1).eval u) ^ 2 = 0 ∧
      orthogonalDerivApprox (weightedIntervalMeasure (fun u ↦ (1 - u ^ 2) ^ ((0 : ℝ) - 1 / 2))
          (-1) 1) (gegenbauerPoly ℝ 0 1) 0 (fun y ↦ y) 0 h ≠ 1 := by
  have hg0 : gegenbauerPoly ℝ 0 1 = 0 := gegenbauerPoly_zero_param_succ ℝ 0
  exact ⟨hg0, by simp [hg0], by simp [orthogonalDerivApprox_def, hg0]⟩

end Polynomial
