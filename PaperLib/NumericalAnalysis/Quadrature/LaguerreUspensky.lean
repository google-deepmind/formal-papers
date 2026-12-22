module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre
public import PaperLib.NumericalAnalysis.Quadrature.ProductGaussLaguerre

import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation
import PaperLib.NumericalAnalysis.Quadrature.TwoPointHermite
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Uspensky–Szegő Convergence of Exponentially Weighted Gauss–Laguerre Quadrature

Proves Uspensky's (1928) / Szegő's (Theorem 15.2.2) convergence theorems for 1D and 2D
exponentially scaled Gauss–Laguerre quadrature under arbitrary exponential decay rate `r > 0`,
extending `Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn` and
`Quadrature.tendsto_gaussLaguerreExpQuad_prod_of_continuousOn` from `r = 1` to any `0 < r`:

1. **Polynomial moment and exponential weight bounds**: proves via squared-nodal Hermite
   remainder polynomials and generalized Rolle multiplicity reduction that
   `∑ i : Fin n, w_i * μ_i ^ k ≤ k!` for all `n, k : ℕ`, and deduces the uniform exponential
   moment bound `∑ i : Fin n, w_i * exp (β * μ_i) ≤ (1 - β)⁻¹` for `0 ≤ β < 1`.
2. **1D and 2D Uspensky–Szegő convergence for arbitrary `r > 0`**: proves convergence of
   `gaussLaguerreExpQuad 0 _ n f` to `∫ x in Ioi 0, f x` whenever `f` is continuous on `[0, ∞)`
   and `x ↦ exp (r * x) * f x` is bounded on `[0, ∞)` for some `0 < r`, together with the 2D
   tensor-product generalization along `Filter.atTop ×ˢ Filter.atTop`.
3. **Sharpness at `β = 1` (`r = 0`) and explicit `n = 1` witness**: proves
   `2 * n ≤ ∑ i : Fin n, 𝒜_i`, showing that `0 < r` and `β < 1` are sharp, and verifies the
   explicit `n = 1` exponential weight bound at `β = 1 / 2`.

## Main declarations

* `Quadrature.sum_gaussLaguerreWeight_pow_eq_factorial`: polynomial moment exactness
  `∑ i : Fin n, w_i * μ_i ^ k = k!` for `k < 2 * n`.
* `Quadrature.sum_gaussLaguerreWeight_pow_le_factorial`: polynomial moment bound
  `∑ i : Fin n, w_i * μ_i ^ k ≤ k!`.
* `Quadrature.sum_gaussLaguerreWeight_exp_mul_le`: uniform exponential moment bound
  `∑ i : Fin n, w_i * exp (β * μ_i) ≤ (1 - β)⁻¹` for `0 ≤ β < 1`.
* `Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le`,
  `Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le_nat`: 1D Uspensky–Szegő
  quadrature convergence for arbitrary exponential decay rate `0 < r`.
* `Quadrature.tendsto_gaussLaguerreExpQuad_prod_of_continuousOn_of_exp_mul_le`,
  `Quadrature.tendsto_gaussLaguerreExpQuad_prod_of_continuousOn_of_exp_mul_le_nat`: 2D product
  Uspensky–Szegő quadrature convergence for arbitrary exponential decay rates `0 < r₁, r₂`.
* `Quadrature.le_sum_gaussLaguerreExpWeight_zero`,
  `Quadrature.sum_gaussLaguerreWeight_exp_mul_witness_one`: linear divergence `2 * n ≤ ∑ i, 𝒜_i`
  at `β = 1` (`r = 0`) and explicit `n = 1` witness.

## Formalization notes

None.

## References

* Xiao Yue, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Zheng Ma, George K. Karagiannidis,
  *On the Ergodic Rate of Cognitive Radio Inspired Uplink Multiple Access*, arXiv:2204.05825
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Nat Polynomial Topology

namespace Quadrature

section MomentBounds

private abbrev lagNode := gaussLaguerreNode 0

private abbrev lagWt := gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos)

private abbrev lagExpWt := gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos)

private lemma filter_length_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a ↦ !p a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := filter_length_add_not p l
    cases hpa : p a <;> simp [hpa] <;> omega

private lemma integral_Ioi_pow_mul_exp_neg (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k ! : ℝ) := by
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (r := 1) (by positivity) one_pos
  rw [div_one, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial] at hgam
  refine (setIntegral_congr_fun measurableSet_Ioi fun x (_ : 0 < x) ↦ ?_).trans hgam
  rw [one_mul, add_sub_cancel_right, Real.rpow_natCast]

private lemma iteratedDeriv_eval_eq_zero_of_sq_dvd {p : ℝ[X]} {μ : ℝ}
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ 2 ∣ p) {j : ℕ} (hj : j < 2) :
    iteratedDeriv j (fun t ↦ p.eval t) μ = 0 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [iteratedDeriv_zero]
    have hdvd1 : Polynomial.X - Polynomial.C μ ∣ p :=
      (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hdvd
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd1 (by simp)
  · rw [congrFun (p.iteratedDeriv 1) μ]
    have hdvd1 : Polynomial.X - Polynomial.C μ ∣ Polynomial.derivative^[1] p := by
      simpa using Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd 1 hdvd
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd1 (by simp)

private lemma iteratedDeriv_monic_eq_factorial {m : ℝ[X]} (hm : m.Monic) {d : ℕ}
    (hd : m.natDegree = d) (c : ℝ) :
    iteratedDeriv d (fun t ↦ m.eval t) c = (d.factorial : ℝ) := by
  let p₀ : ℝ[X] := m - Polynomial.X ^ d
  have hp₀_deg : p₀.degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    simp only [p₀, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hj with hjd | hgt
    · have hmc : m.coeff j = m.leadingCoeff := by rw [Polynomial.leadingCoeff, hd, hjd]
      simp [hmc, hm.leadingCoeff, hjd]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Nat.ne_of_gt hgt]
  have hp₀_der : Polynomial.derivative^[d] p₀ = 0 := by
    rcases eq_or_ne p₀ 0 with h0 | hne
    · simp [h0]
    · apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hp₀_deg
      exact hp₀_deg
  have hiter_add : ∀ k (a b : ℝ[X]),
      Polynomial.derivative^[k] (a + b) =
        Polynomial.derivative^[k] a + Polynomial.derivative^[k] b := fun k ↦ by
    induction k with
    | zero => intro a b; rfl
    | succ k ih => intro a b; simp [Function.iterate_succ_apply, ih]
  have hm_eq : m = Polynomial.X ^ d + p₀ := by simp [p₀]
  rw [congrFun (m.iteratedDeriv d) c, hm_eq, hiter_add, hp₀_der, add_zero,
    Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self]
  simp

private lemma modByMonic_nodal_sq_eval_le {n k : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ((Polynomial.X ^ k : ℝ[X]) %ₘ (Lagrange.nodal Finset.univ (lagNode n) ^ 2)).eval x ≤ x ^ k := by
  set μ := lagNode n
  set ω : ℝ[X] := Lagrange.nodal Finset.univ μ
  set m : ℝ[X] := ω ^ 2
  set q : ℝ[X] := (Polynomial.X ^ k : ℝ[X]) %ₘ m
  have hμ_mono : StrictMono μ := strictMono_gaussLaguerreNode (neg_lt_zero.mpr one_pos) n
  have hm_monic : m.Monic := (Polynomial.monic_prod_X_sub_C μ Finset.univ).pow 2
  have hm_natDeg : m.natDegree = 2 * n := by rw [Polynomial.natDegree_pow]; simp [ω]
  have hdvd_m : ∀ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) ^ 2 ∣ m := fun i ↦
    pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) 2
  set rPoly : ℝ[X] := Polynomial.X ^ k - q
  have hm_dvd_r : m ∣ rPoly := ⟨(Polynomial.X ^ k : ℝ[X]) /ₘ m,
    by linear_combination -(Polynomial.modByMonic_add_div (Polynomial.X ^ k : ℝ[X]) m)⟩
  by_cases hx_mem : ∃ i : Fin n, x = μ i
  · obtain ⟨i, rfl⟩ := hx_mem
    have h0 := iteratedDeriv_eval_eq_zero_of_sq_dvd ((hdvd_m i).trans hm_dvd_r) (j := 0) (by omega)
    simp only [iteratedDeriv_zero, rPoly, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero] at h0
    exact h0.ge
  · push Not at hx_mem
    have hm_x_pos : 0 < m.eval x := by
      have hω_ne : ω.eval x ≠ 0 := by
        simp only [ω, Lagrange.nodal, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hx_mem i)
      simpa [m, Polynomial.eval_pow] using sq_pos_of_ne_zero hω_ne
    set κ : ℝ := rPoly.eval x / m.eval x
    set H : ℝ[X] := rPoly - Polynomial.C κ * m
    set h : ℝ → ℝ := fun t ↦ H.eval t
    set i₀ : Fin n := ⟨0, hn⟩
    set i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    set a : ℝ := min x (μ i₀)
    set b : ℝ := max x (μ i₁)
    have ha_pos : 0 < a := lt_min hx (gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) n i₀)
    have hab : a < b := by
      rcases lt_or_gt_of_ne (hx_mem i₀) with hlt | hgt
      · exact (min_lt_of_left_lt hlt).trans_le
          ((hμ_mono.monotone (Nat.zero_le _)).trans (le_max_right x (μ i₁)))
      · exact (min_le_right x (μ i₀)).trans_lt (lt_max_of_lt_left hgt)
    have hμ_Icc : ∀ i : Fin n, μ i ∈ Set.Icc a b := fun i ↦
      ⟨(min_le_right _ _).trans (hμ_mono.monotone (Nat.zero_le i.val)),
        (hμ_mono.monotone (Nat.le_sub_one_of_lt i.isLt)).trans (le_max_right _ _)⟩
    let L₁ : List (ℝ × ℕ) :=
      ((List.finRange n).filter (fun i ↦ decide (μ i < x))).map (fun i ↦ (μ i, 2))
    let L₂ : List (ℝ × ℕ) :=
      ((List.finRange n).filter (fun i ↦ decide (x < μ i))).map (fun i ↦ (μ i, 2))
    let roots : List (ℝ × ℕ) := L₁ ++ ((x, 1) :: L₂)
    have hpair : roots.Pairwise (fun p q ↦ p.1 < q.1) := by
      refine List.pairwise_append.mpr
        ⟨(List.Pairwise.filter _ (List.pairwise_lt_finRange n)).map _ fun _ _ h ↦ hμ_mono h,
         List.pairwise_cons.mpr ⟨fun p hp ↦ ?_,
           (List.Pairwise.filter _ (List.pairwise_lt_finRange n)).map _ fun _ _ h ↦ hμ_mono h⟩,
         fun p hp q hq ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        exact of_decide_eq_true (List.mem_filter.mp hi).2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        have hix : μ i < x := of_decide_eq_true (List.mem_filter.mp hi).2
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hix
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
          exact hix.trans (of_decide_eq_true (List.mem_filter.mp hj).2)
    have hcd_H : ContDiff ℝ ⊤ h := by
      simpa [h, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        H.contDiff_aeval (𝕜 := ℝ) ⊤
    have hcd_rPoly : ContDiff ℝ ⊤ (fun t : ℝ ↦ rPoly.eval t) := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        rPoly.contDiff_aeval (𝕜 := ℝ) ⊤
    have hcd_m : ContDiff ℝ ⊤ (fun t : ℝ ↦ m.eval t) := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        m.contDiff_aeval (𝕜 := ℝ) ⊤
    have hnode_deriv : ∀ (i : Fin n) {j : ℕ}, j < 2 →
        iteratedDerivWithin j h (Set.Icc a b) (μ i) = 0 := fun i {j} hj ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hcd_H.of_le le_top).contDiffAt (hμ_Icc i)]
      have hsub_fn : h = (fun t ↦ rPoly.eval t) - fun t ↦ κ * m.eval t := by ext t; simp [h, H]
      rw [hsub_fn, iteratedDeriv_sub (hcd_rPoly.of_le le_top).contDiffAt
          (contDiff_const.mul (hcd_m.of_le le_top)).contDiffAt,
        iteratedDeriv_const_mul κ (hcd_m.of_le le_top).contDiffAt,
        iteratedDeriv_eval_eq_zero_of_sq_dvd ((hdvd_m i).trans hm_dvd_r) hj,
        iteratedDeriv_eval_eq_zero_of_sq_dvd (hdvd_m i) hj, mul_zero, sub_zero]
    have hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
        ∀ j < p.2, iteratedDerivWithin j h (Set.Icc a b) p.1 = 0 := by
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp1
        exact ⟨hμ_Icc i, by norm_num, fun j hj ↦ hnode_deriv i hj⟩
      · rcases List.mem_cons.mp hp2 with rfl | hp3
        · refine ⟨⟨min_le_left _ _, le_max_left _ _⟩, le_rfl, fun j hj ↦ ?_⟩
          obtain rfl : j = 0 := by omega
          simp [iteratedDerivWithin_zero, h, H, κ, div_mul_cancel₀ _ hm_x_pos.ne']
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp3
          exact ⟨hμ_Icc i, by norm_num, fun j hj ↦ hnode_deriv i hj⟩
    have hlen : ((List.finRange n).filter (fun i ↦ decide (μ i < x))).length +
        ((List.finRange n).filter (fun i ↦ decide (x < μ i))).length = n := by
      have hpart := filter_length_add_not (fun i : Fin n ↦ decide (μ i < x)) (List.finRange n)
      have hnot : (List.finRange n).filter (fun i ↦ !decide (μ i < x)) =
          (List.finRange n).filter (fun i ↦ decide (x < μ i)) := by
        refine List.filter_congr fun i _ ↦ ?_
        cases lt_or_gt_of_ne (hx_mem i).symm with
        | inl hlt => simp [hlt, not_lt.mpr hlt.le]
        | inr hgt => simp [hgt, not_lt.mpr hgt.le]
      rw [hnot] at hpart; simpa using hpart
    have hmult : 2 * n + 1 ≤ (roots.map Prod.snd).sum := by
      have hmap1 : L₁.map Prod.snd =
          List.replicate ((List.finRange n).filter (fun i ↦ decide (μ i < x))).length 2 := by
        simp [L₁, List.map_map, Function.comp_def]
      have hmap2 : L₂.map Prod.snd =
          List.replicate ((List.finRange n).filter (fun i ↦ decide (x < μ i))).length 2 := by
        simp [L₂, List.map_map, Function.comp_def]
      simp only [roots, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hmap1, hmap2, List.sum_replicate, smul_eq_mul]
      omega
    obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_multiplicity hab
      (hcd_H.contDiffOn.of_le le_top) roots hpair hmem hmult
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hcd_H.of_le le_top).contDiffAt hc_mem] at hc_zero
    have hq_der : Polynomial.derivative^[2 * n] q = 0 := by
      rcases eq_or_ne q 0 with h0 | hne
      · simp [h0]
      · apply Polynomial.iterate_derivative_eq_zero
        have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k : ℝ[X]) hm_monic
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hm_monic.ne_zero,
          hm_natDeg, Nat.cast_lt] at hlt
        exact hlt
    have hcd_xk : ContDiff ℝ ⊤ (fun t : ℝ ↦ (Polynomial.X ^ k : ℝ[X]).eval t) := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        (Polynomial.X ^ k : ℝ[X]).contDiff_aeval (𝕜 := ℝ) ⊤
    have hcd_q : ContDiff ℝ ⊤ (fun t : ℝ ↦ q.eval t) := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        q.contDiff_aeval (𝕜 := ℝ) ⊤
    have hcd_qm : ContDiff ℝ ⊤ ((fun t : ℝ ↦ q.eval t) + (fun t : ℝ ↦ κ * m.eval t)) :=
      hcd_q.add (contDiff_const.mul hcd_m)
    have hH_split : h = (fun t ↦ (Polynomial.X ^ k : ℝ[X]).eval t) -
        ((fun t ↦ q.eval t) + (fun t ↦ κ * m.eval t)) := by
      ext t; simp only [h, H, rPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Pi.sub_apply, Pi.add_apply]; ring
    rw [hH_split] at hc_zero
    rw [iteratedDeriv_sub (hcd_xk.of_le le_top).contDiffAt (hcd_qm.of_le le_top).contDiffAt,
      iteratedDeriv_add (hcd_q.of_le le_top).contDiffAt
        (contDiff_const.mul (hcd_m.of_le le_top)).contDiffAt,
      iteratedDeriv_const_mul κ (hcd_m.of_le le_top).contDiffAt,
      congrFun ((Polynomial.X ^ k : ℝ[X]).iteratedDeriv (2 * n)) c,
      congrFun (q.iteratedDeriv (2 * n)) c, hq_der,
      iteratedDeriv_monic_eq_factorial hm_monic hm_natDeg c,
      Polynomial.iterate_derivative_X_pow_eq_C_mul] at hc_zero
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero, zero_add, sub_eq_zero] at hc_zero
    have hc_nonneg : 0 ≤ (Nat.descFactorial k (2 * n) : ℝ) * c ^ (k - 2 * n) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha_pos.le.trans hc_mem.1) _)
    have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (2 * n).factorial_pos
    have hκ_nonneg : 0 ≤ κ := by nlinarith
    have hr_nonneg : 0 ≤ rPoly.eval x :=
      (div_nonneg_iff.mp hκ_nonneg).resolve_right (fun hle ↦ by linarith [hle.2]) |>.1
    simp only [rPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_nonneg]
      at hr_nonneg
    exact hr_nonneg

/-- **Polynomial moment exactness for Gauss–Laguerre quadrature**: whenever `k < 2 * n`,
`∑ i : Fin n, w_i * μ_i ^ k = k!`. -/
theorem sum_gaussLaguerreWeight_pow_eq_factorial {n k : ℕ} (hk : k < 2 * n) :
    ∑ i : Fin n, gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i *
      gaussLaguerreNode 0 n i ^ k = (k ! : ℝ) := by
  have hdeg : (Polynomial.X ^ k : ℝ[X]).degree < 2 * n := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast hk
  have hex := integral_poly_mul_laguerreWeight_eq_sum (α := 0) (neg_lt_zero.mpr one_pos) n hdeg
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Real.rpow_zero, one_mul,
    integral_Ioi_pow_mul_exp_neg] at hex
  exact hex.symm

/-- **Polynomial moment bound for Gauss–Laguerre quadrature**: for all `n, k : ℕ`,
`∑ i : Fin n, w_i * μ_i ^ k ≤ k!`, with equality whenever `k < 2 * n`. -/
theorem sum_gaussLaguerreWeight_pow_le_factorial (n k : ℕ) :
    ∑ i : Fin n, gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i *
      gaussLaguerreNode 0 n i ^ k ≤ (k ! : ℝ) := by
  by_cases hk : k < 2 * n
  · exact (sum_gaussLaguerreWeight_pow_eq_factorial hk).le
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · set μ := lagNode n
      set m : ℝ[X] := (Lagrange.nodal Finset.univ μ) ^ 2
      set q : ℝ[X] := (Polynomial.X ^ k : ℝ[X]) %ₘ m
      have hm_monic : m.Monic := (Polynomial.monic_prod_X_sub_C μ Finset.univ).pow 2
      have hm_natDeg : m.natDegree = 2 * n := by rw [Polynomial.natDegree_pow]; simp
      have hq_deg : q.degree < 2 * n := by
        have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k : ℝ[X]) hm_monic
        rwa [Polynomial.degree_eq_natDegree hm_monic.ne_zero, hm_natDeg] at hlt
      have hm_dvd_r : m ∣ Polynomial.X ^ k - q := ⟨(Polynomial.X ^ k : ℝ[X]) /ₘ m,
        by linear_combination -(Polynomial.modByMonic_add_div (Polynomial.X ^ k : ℝ[X]) m)⟩
      have hq_at : ∀ i : Fin n, q.eval (μ i) = μ i ^ k := fun i ↦ by
        have hdvd_i : (Polynomial.X - Polynomial.C (μ i)) ^ 2 ∣ Polynomial.X ^ k - q :=
          (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) 2).trans hm_dvd_r
        have h0 := iteratedDeriv_eval_eq_zero_of_sq_dvd hdvd_i (j := 0) (by omega)
        simp only [iteratedDeriv_zero, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero] at h0
        exact h0.symm
      have hsum_eq : ∑ i : Fin n, lagWt n i * μ i ^ k =
          ∫ x in Set.Ioi (0 : ℝ), q.eval x * Real.exp (-x) := by
        have hex := integral_poly_mul_laguerreWeight_eq_sum (α :=
          0) (neg_lt_zero.mpr one_pos) n hq_deg
        simp only [Real.rpow_zero, one_mul] at hex
        rw [hex]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hq_at i]
      have hq_int : IntegrableOn (fun x : ℝ ↦ q.eval x * Real.exp (-x)) (Set.Ioi 0) := by
        simpa [Real.rpow_zero, one_mul] using
          Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (neg_lt_zero.mpr one_pos) q
      have hxk_int : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Set.Ioi 0) := by
        simpa [Real.rpow_zero, one_mul] using
          Polynomial.integrableOn_poly_mul_laguerreWeight (α := 0) (neg_lt_zero.mpr one_pos)
            (Polynomial.X ^ k)
      rw [hsum_eq, ← integral_Ioi_pow_mul_exp_neg k]
      refine setIntegral_mono_on hq_int hxk_int measurableSet_Ioi fun x (hx : 0 < x) ↦
        mul_le_mul_of_nonneg_right (modByMonic_nodal_sq_eval_le hn hx) (Real.exp_pos _).le

private lemma finset_sum_tsum_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hs : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' k : ℕ, f i k = ∑' k : ℕ, ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)),
      ← (hs a (Finset.mem_insert_self a s)).tsum_add
        (summable_sum fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))]
    refine tsum_congr fun k ↦ ?_; rw [Finset.sum_insert ha]

/-- **Uniform exponential moment bound for Gauss–Laguerre quadrature**: for every `0 ≤ β < 1` and
every `n : ℕ`, `∑ i : Fin n, w_i * exp (β * μ_i) ≤ (1 - β)⁻¹`. -/
theorem sum_gaussLaguerreWeight_exp_mul_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ i : Fin n, gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) n i *
      Real.exp (β * gaussLaguerreNode 0 n i) ≤ (1 - β)⁻¹ := by
  let term : Fin n → ℕ → ℝ := fun i k ↦ lagWt n i * ((β * lagNode n i) ^ k / (k ! : ℝ))
  have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin n)), Summable (term i) := fun i _ ↦
    (Real.summable_pow_div_factorial (β * lagNode n i)).mul_left (lagWt n i)
  have hexp_eq : ∑ i : Fin n, lagWt n i * Real.exp (β * lagNode n i) =
      ∑' k : ℕ, ∑ i : Fin n, term i k := by
    have h1 : ∀ i : Fin n, lagWt n i * Real.exp (β * lagNode n i) = ∑' k : ℕ, term i k := fun i ↦ by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    simp_rw [h1]; exact finset_sum_tsum_eq Finset.univ term hsumm
  have hterm_le : ∀ k : ℕ, ∑ i : Fin n, term i k ≤ β ^ k := fun k ↦ by
    have hfac : ∑ i : Fin n, term i k =
        (β ^ k / (k ! : ℝ)) * ∑ i : Fin n, lagWt n i * lagNode n i ^ k := by
      simp only [term, mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    calc (β ^ k / (k ! : ℝ)) * ∑ i : Fin n, lagWt n i * lagNode n i ^ k
        ≤ (β ^ k / (k ! : ℝ)) * (k ! : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_gaussLaguerreWeight_pow_le_factorial n k) (by positivity)
      _ = β ^ k := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  rw [hexp_eq, ← tsum_geometric_of_lt_one hβ0 hβ1]
  exact (summable_sum hsumm).tsum_le_tsum hterm_le (summable_geometric_of_lt_one hβ0 hβ1)

end MomentBounds

section UspenskyConvergence

private def expCutoff (M x : ℝ) : ℝ := max 0 (min 1 (M + 1 - x))

private lemma continuous_expCutoff (M : ℝ) : Continuous (expCutoff M) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

private lemma expCutoff_nonneg (M x : ℝ) : 0 ≤ expCutoff M x := le_max_left _ _

private lemma expCutoff_le_one (M x : ℝ) : expCutoff M x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma expCutoff_eq_one_of_le {M x : ℝ} (hx : x ≤ M) : expCutoff M x = 1 := by
  have h1 : 1 ≤ M + 1 - x := by linarith
  simp [expCutoff, min_eq_left h1]

private lemma expCutoff_eq_zero_of_le {M x : ℝ} (hx : M + 1 ≤ x) : expCutoff M x = 0 := by
  have h0 : M + 1 - x ≤ 0 := by linarith
  simp [expCutoff, max_eq_left ((min_le_right _ _).trans h0)]

private lemma exp_sub_cutoff_mul_le {r₀ β C₀ M x : ℝ} (hr₀ : 0 < r₀) (hβ : β = 1 - r₀ / 2)
    (hC₀ : 0 ≤ C₀) {y : ℝ} (hy_bound : |Real.exp (r₀ * x) * y| ≤ C₀) :
    |Real.exp x * y - expCutoff M x * (Real.exp x * y)| ≤
      C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (β * x) := by
  have hfactor : Real.exp x * y - expCutoff M x * (Real.exp x * y) =
      (1 - expCutoff M x) * (Real.exp x * y) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (sub_nonneg.mpr (expCutoff_le_one M x))]
  rcases le_or_gt x M with hle | hgt
  · rw [expCutoff_eq_one_of_le hle, sub_self, zero_mul]; positivity
  · have h1 : 1 - expCutoff M x ≤ 1 := sub_le_self 1 (expCutoff_nonneg M x)
    have hexp_eq : Real.exp x * y =
        Real.exp (-(r₀ / 2) * x) * Real.exp (β * x) * (Real.exp (r₀ * x) * y) := by
      have harg : -(r₀ / 2) * x + β * x + r₀ * x = x := by rw [hβ]; ring
      calc Real.exp x * y = Real.exp (-(r₀ / 2) * x + β * x + r₀ * x) * y := by rw [harg]
        _ = Real.exp (-(r₀ / 2) * x) * Real.exp (β * x) * (Real.exp (r₀ * x) * y) := by
            rw [Real.exp_add, Real.exp_add]; ring
    have htail : Real.exp (-(r₀ / 2) * x) ≤ Real.exp (-(r₀ / 2) * M) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 - expCutoff M x) * |Real.exp x * y|
        ≤ 1 * |Real.exp x * y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = Real.exp (-(r₀ / 2) * x) * Real.exp (β * x) * |Real.exp (r₀ * x) * y| := by
          rw [one_mul, hexp_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-(r₀ / 2) * M) * Real.exp (β * x) * C₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le)
            hy_bound (abs_nonneg _) (by positivity)
      _ = C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (β * x) := by ring

private lemma exp_add_sub_cutoff_mul_le {r₀ β C₀ M x y : ℝ} (hr₀ : 0 < r₀) (hβ : β = 1 - r₀ / 2)
    (hC₀ : 0 ≤ C₀) {z : ℝ} (hz_bound : |Real.exp (r₀ * x + r₀ * y) * z| ≤ C₀)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (x + y) * z - expCutoff M x * expCutoff M y * (Real.exp (x + y) * z)| ≤
      C₀ * Real.exp (-(r₀ / 2) * M) * (Real.exp (β * x) * Real.exp (β * y)) := by
  have hprod_le : expCutoff M x * expCutoff M y ≤ 1 := by
    simpa using mul_le_mul (expCutoff_le_one M x) (expCutoff_le_one M y)
      (expCutoff_nonneg M y) zero_le_one
  have hfactor : Real.exp (x + y) * z - expCutoff M x * expCutoff M y * (Real.exp (x + y) * z) =
      (1 - expCutoff M x * expCutoff M y) * (Real.exp (x + y) * z) := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (sub_nonneg.mpr hprod_le)]
  by_cases hxy : x ≤ M ∧ y ≤ M
  · rw [expCutoff_eq_one_of_le hxy.1, expCutoff_eq_one_of_le hxy.2, mul_one, sub_self, zero_mul]
    positivity
  · have hM_lt : M < x + y := by
      by_cases hxM : x ≤ M
      · have hyM : M < y := lt_of_not_ge fun hle ↦ hxy ⟨hxM, hle⟩; linarith
      · push Not at hxM; linarith
    have h1 : 1 - expCutoff M x * expCutoff M y ≤ 1 :=
      sub_le_self 1 (mul_nonneg (expCutoff_nonneg M x) (expCutoff_nonneg M y))
    have hexp_eq : Real.exp (x + y) * z =
        Real.exp (-(r₀ / 2) * (x + y)) * (Real.exp (β * x) * Real.exp (β * y)) *
          (Real.exp (r₀ * x + r₀ * y) * z) := by
      have harg : -(r₀ / 2) * (x + y) + (β * x + β * y) + (r₀ * x + r₀ * y) = x + y := by
        rw [hβ]; ring
      calc Real.exp (x + y) * z
          = Real.exp (-(r₀ / 2) * (x + y) + (β * x + β * y) + (r₀ * x + r₀ * y)) * z := by
              rw [harg]
        _ = Real.exp (-(r₀ / 2) * (x + y)) * (Real.exp (β * x) * Real.exp (β * y)) *
              (Real.exp (r₀ * x + r₀ * y) * z) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    have htail : Real.exp (-(r₀ / 2) * (x + y)) ≤ Real.exp (-(r₀ / 2) * M) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 - expCutoff M x * expCutoff M y) * |Real.exp (x + y) * z|
        ≤ 1 * |Real.exp (x + y) * z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = Real.exp (-(r₀ / 2) * (x + y)) * (Real.exp (β * x) * Real.exp (β * y)) *
            |Real.exp (r₀ * x + r₀ * y) * z| := by
          rw [one_mul, hexp_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-(r₀ / 2) * M) * (Real.exp (β * x) * Real.exp (β * y)) * C₀ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right htail (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
            hz_bound (abs_nonneg _) (by positivity)
      _ = C₀ * Real.exp (-(r₀ / 2) * M) * (Real.exp (β * x) * Real.exp (β * y)) := by ring

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) = a⁻¹ := by
  have h := (integral_Ioi_comp_div ha (fun x ↦ Real.exp (-(a * x)))).symm
  have hrew : (fun u : ℝ ↦ (1 / a) * Real.exp (-(a * (u / a)))) =
      fun u : ℝ ↦ (1 / a) * Real.exp (-u) := by ext u; rw [mul_div_cancel₀ u ha.ne']
  rw [h, hrew, integral_const_mul]
  have h1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    simpa [Polynomial.eval_one, Real.rpow_zero, one_mul] using integral_Ioi_pow_mul_exp_neg 0
  rw [h1, mul_one, one_div]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t))) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
    (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi

private def cutoffExpBCF (r₀ C₀ M : ℝ) (hr₀1 : r₀ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hbound : ∀ x ∈ Set.Ici (0 : ℝ), |Real.exp (r₀ * x) * f x| ≤ C₀) :
    BoundedContinuousFunction ℝ ℝ :=
  let g : ℝ → ℝ := fun x ↦ expCutoff M x * (Real.exp (max x 0) * f (max x 0))
  have hg_cont : Continuous g :=
    (continuous_expCutoff M).mul
      ((Real.continuous_exp.comp (continuous_id.max continuous_const)).mul
        (hf_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0))
  let B : ℝ := Real.exp ((1 - r₀) * (M + 1)) * C₀
  have hg_bd : ∀ x : ℝ, |g x| ≤ B := fun x ↦ by
    rcases le_or_gt (M + 1) x with hge | hlt
    · simp only [g, expCutoff_eq_zero_of_le hge, zero_mul, abs_zero]; positivity
    · set u := max x 0
      have hu0 : 0 ≤ u := le_max_right x 0
      have huM : u ≤ M + 1 := max_le hlt.le (by linarith)
      have hexp : Real.exp u ≤ Real.exp ((1 - r₀) * (M + 1)) * Real.exp (r₀ * u) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc |g x| = expCutoff M x * (Real.exp u * |f u|) := by
            dsimp only [g]
            rw [abs_mul, abs_mul, abs_of_nonneg (expCutoff_nonneg M x),
              abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 * (Real.exp ((1 - r₀) * (M + 1)) * (Real.exp (r₀ * u) * |f u|)) := by
            refine mul_le_mul (expCutoff_le_one M x) ?_ (by positivity) zero_le_one
            calc Real.exp u * |f u|
                ≤ Real.exp ((1 - r₀) * (M + 1)) * Real.exp (r₀ * u) * |f u| :=
                  mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
              _ = Real.exp ((1 - r₀) * (M + 1)) * (Real.exp (r₀ * u) * |f u|) := by ring
        _ ≤ B := by
            rw [one_mul]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hbound u hu0
  { toContinuousMap := ⟨g, hg_cont⟩
    map_bounded' := ⟨B + B, fun x y ↦
      (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hg_bd x) (hg_bd y)))⟩ }

private def cutoffExpProdBCF (r₀ C₀ M : ℝ) (hr₀1 : r₀ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hbound : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (r₀ * x + r₀ * y) * F x y| ≤ C₀) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  let g : ℝ × ℝ → ℝ := fun p ↦
    expCutoff M p.1 * expCutoff M p.2 *
      (Real.exp (max p.1 0 + max p.2 0) * F (max p.1 0) (max p.2 0))
  have hg_cont : Continuous g :=
    ((continuous_expCutoff M).comp continuous_fst |>.mul
        ((continuous_expCutoff M).comp continuous_snd)).mul
      ((Real.continuous_exp.comp
          ((continuous_fst.max continuous_const).add (continuous_snd.max continuous_const))).mul
        (hF_cont.comp_continuous
          ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
          fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩))
  let B : ℝ := Real.exp (2 * (1 - r₀) * (M + 1)) * C₀
  have hg_bd : ∀ p : ℝ × ℝ, |g p| ≤ B := fun p ↦ by
    rcases le_or_gt (M + 1) p.1 with hge1 | hlt1
    · simp only [g, expCutoff_eq_zero_of_le hge1, zero_mul, abs_zero]; positivity
    · rcases le_or_gt (M + 1) p.2 with hge2 | hlt2
      · simp only [g, expCutoff_eq_zero_of_le hge2, mul_zero, zero_mul, abs_zero]; positivity
      · set u := max p.1 0; set v := max p.2 0
        have hu0 : 0 ≤ u := le_max_right p.1 0; have hv0 : 0 ≤ v := le_max_right p.2 0
        have huM : u ≤ M + 1 := max_le hlt1.le (by linarith)
        have hvM : v ≤ M + 1 := max_le hlt2.le (by linarith)
        have hexp : Real.exp (u + v) ≤
            Real.exp (2 * (1 - r₀) * (M + 1)) * Real.exp (r₀ * u + r₀ * v) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc |g p| = expCutoff M p.1 * expCutoff M p.2 * (Real.exp (u + v) * |F u v|) := by
              dsimp only [g]
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (expCutoff_nonneg M p.1),
                abs_of_nonneg (expCutoff_nonneg M p.2), abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 * (Real.exp (2 * (1 - r₀) * (M + 1)) *
                (Real.exp (r₀ * u + r₀ * v) * |F u v|)) := by
              refine mul_le_mul
                ((mul_le_mul (expCutoff_le_one M p.1) (expCutoff_le_one M p.2)
                  (expCutoff_nonneg M p.2) zero_le_one).trans_eq (mul_one 1))
                ?_ (by positivity) zero_le_one
              calc Real.exp (u + v) * |F u v|
                  ≤ Real.exp (2 * (1 - r₀) * (M + 1)) * Real.exp (r₀ * u + r₀ * v) * |F u v| :=
                    mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
                _ = Real.exp (2 * (1 - r₀) * (M + 1)) *
                      (Real.exp (r₀ * u + r₀ * v) * |F u v|) := by ring
          _ ≤ B := by
              rw [one_mul]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hbound u hu0 v hv0
  { toContinuousMap := ⟨g, hg_cont⟩
    map_bounded' := ⟨B + B, fun p q ↦
      (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hg_bd p) (hg_bd q)))⟩ }

private lemma cutoffExpProdBCF_apply (r₀ C₀ M : ℝ) (hr₀1 : r₀ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hbound : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (r₀ * x + r₀ * y) * F x y| ≤ C₀) (x y : ℝ) :
    cutoffExpProdBCF r₀ C₀ M hr₀1 hC₀ hM hF_cont hbound (x, y) =
      expCutoff M x * expCutoff M y *
        (Real.exp (max x 0 + max y 0) * F (max x 0) (max y 0)) := by
  simp only [cutoffExpProdBCF, BoundedContinuousFunction.coe_mk]

/-- **1D Uspensky–Szegő convergence for arbitrary exponential decay rate `r > 0`**: if `f : ℝ → ℝ`
is continuous on `[0, ∞)` and `x ↦ exp (r * x) * f x` is bounded on `[0, ∞)` for some `0 < r`,
then `(n + 1)`-point exponentially scaled Gauss–Laguerre quadrature converges to
`∫ x in Ioi 0, f x` as `n → ∞`. -/
theorem tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), |Real.exp (r * x) * f x| ≤ C) :
    Filter.Tendsto
      (fun n : ℕ ↦ gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) (n + 1) f)
      Filter.atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) := by
  obtain ⟨C, hC⟩ := hbound
  set C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set r₀ : ℝ := min r 1
  have hr₀_pos : 0 < r₀ := lt_min hr zero_lt_one
  have hr₀1 : r₀ ≤ 1 := min_le_right r 1
  have hC₀_bd : ∀ x ∈ Set.Ici (0 : ℝ), |Real.exp (r₀ * x) * f x| ≤ C₀ := fun x hx ↦ by
    have hexp : Real.exp (r₀ * x) ≤ Real.exp (r * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left r 1) hx)
    calc |Real.exp (r₀ * x) * f x| = Real.exp (r₀ * x) * |f x| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (r * x) * |f x| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = |Real.exp (r * x) * f x| := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ C₀ := (hC x hx).trans (le_max_left C 1)
  have hr₀_half_pos : 0 < r₀ / 2 := half_pos hr₀_pos
  have hr₀_half_le : r₀ / 2 ≤ 1 / 2 := by linarith
  set β : ℝ := 1 - r₀ / 2
  have hβ0 : 0 ≤ β := by simp only [β]; linarith
  have hβ1 : β < 1 := by simp only [β]; linarith
  have h1β : 0 < 1 - β := by simp only [β]; linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim : Filter.Tendsto (fun M : ℝ ↦ C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹)
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun M : ℝ ↦ -(r₀ / 2) * M) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul C₀).mul_const (1 - β)⁻¹
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have htail_lt : C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ < ε / 3 := by
    have hle : C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ ≤
        C₀ * Real.exp (-(r₀ / 2) * M₀) * (1 - β)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [le_max_left M₀ 0])) hC₀_pos.le) (inv_nonneg.mpr h1β.le)
    have hM₀' := hM₀ M₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM₀'
    exact hle.trans_lt hM₀'
  let gM := cutoffExpBCF r₀ C₀ M hr₀1 hC₀_pos.le hM_nonneg hf_cont hC₀_bd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_gaussLaguerreQuad_of_bounded_continuous gM) (ε / 3) (by positivity)
  have hint_f : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_neg_mul_Ioi hr₀_pos).const_mul C₀).mono'
      ((hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs]; have hbd := hC₀_bd x hx.le
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hbd
    calc |f x| = (Real.exp (r₀ * x) * |f x|) * Real.exp (-(r₀ * x)) := by
          rw [mul_comm, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ C₀ * Real.exp (-(r₀ * x)) := mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
  have hexp_neg_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
  have hint_g : IntegrableOn (fun x : ℝ ↦ gM x * Real.exp (-x)) (Set.Ioi (0 : ℝ)) :=
    hexp_neg_int.bdd_mul gM.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ gM.norm_coe_le_norm x)
  have hint_diff : |(∫ x in Set.Ioi (0 : ℝ), f x) - ∫ x, gM x ∂(ProbabilityTheory.expMeasure 1)| ≤
      C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ := by
    rw [integral_expMeasure_eq_Ioi one_pos]; simp only [one_mul]
    rw [← integral_sub hint_f hint_g]
    calc |∫ x in Set.Ioi (0 : ℝ), (f x - gM x * Real.exp (-x))|
        ≤ ∫ x in Set.Ioi (0 : ℝ), ‖f x - gM x * Real.exp (-x)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ x in Set.Ioi (0 : ℝ),
            (C₀ * Real.exp (-(r₀ / 2) * M)) * Real.exp (-((1 - β) * x)) := by
          refine setIntegral_mono_on (hint_f.sub hint_g).norm
            ((integrableOn_exp_neg_mul_Ioi h1β).const_mul _) measurableSet_Ioi
            fun x (hx : 0 < x) ↦ ?_
          rw [Real.norm_eq_abs]
          have hgm : gM x = expCutoff M x * (Real.exp x * f x) := by
            simp only [gM, cutoffExpBCF, BoundedContinuousFunction.coe_mk, max_eq_left hx.le]
          have hsub_eq : f x - gM x * Real.exp (-x) =
              (Real.exp x * f x - expCutoff M x * (Real.exp x * f x)) * Real.exp (-x) := by
            rw [hgm, sub_mul]
            have h1 : Real.exp x * f x * Real.exp (-x) = f x := by
              rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            rw [h1]
          rw [hsub_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |Real.exp x * f x - expCutoff M x * (Real.exp x * f x)| * Real.exp (-x)
              ≤ (C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (β * x)) * Real.exp (-x) :=
                mul_le_mul_of_nonneg_right
                  (exp_sub_cutoff_mul_le hr₀_pos (by simp only [β]) hC₀_pos.le (hC₀_bd x hx.le))
                  (Real.exp_pos _).le
            _ = (C₀ * Real.exp (-(r₀ / 2) * M)) * Real.exp (-((1 - β) * x)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring_nf
      _ = C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ := by
          rw [integral_const_mul, integral_Ioi_exp_neg_mul h1β]
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hquad_diff : |gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) (n + 1) f -
      ∑ i : Fin (n + 1), lagWt (n + 1) i * gM (lagNode (n + 1) i)| ≤
      C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ := by
    rw [gaussLaguerreExpQuad_def, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin (n + 1),
          (lagExpWt (n + 1) i * f (lagNode (n + 1) i) - lagWt (n + 1) i * gM (lagNode (n + 1) i))|
        ≤ ∑ i : Fin (n + 1),
            |lagExpWt (n + 1) i * f (lagNode (n + 1) i) -
              lagWt (n + 1) i * gM (lagNode (n + 1) i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n + 1), lagWt (n + 1) i *
            (C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (β * lagNode (n + 1) i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hμ : 0 < lagNode (n + 1) i :=
            gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (n + 1) i
          have hw : 0 < lagWt (n + 1) i :=
            gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (n + 1) i
          have hgm_val : gM (lagNode (n + 1) i) =
              expCutoff M (lagNode (n + 1) i) *
                (Real.exp (lagNode (n + 1) i) * f (lagNode (n + 1) i)) := by
            simp only [gM, cutoffExpBCF, BoundedContinuousFunction.coe_mk, max_eq_left hμ.le]
          have hterm : lagExpWt (n + 1) i * f (lagNode (n + 1) i) -
              lagWt (n + 1) i * gM (lagNode (n + 1) i) =
              lagWt (n + 1) i * (Real.exp (lagNode (n + 1) i) * f (lagNode (n + 1) i) -
                expCutoff M (lagNode (n + 1) i) *
                  (Real.exp (lagNode (n + 1) i) * f (lagNode (n + 1) i))) := by
            dsimp only [lagExpWt]
            rw [gaussLaguerreExpWeight_zero, hgm_val]; ring
          rw [hterm, abs_mul, abs_of_pos hw]
          exact mul_le_mul_of_nonneg_left
            (exp_sub_cutoff_mul_le hr₀_pos (by simp only [β]) hC₀_pos.le (hC₀_bd _ hμ.le)) hw.le
      _ = C₀ * Real.exp (-(r₀ / 2) * M) *
            ∑ i : Fin (n + 1), lagWt (n + 1) i * Real.exp (β * lagNode (n + 1) i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_gaussLaguerreWeight_exp_mul_le hβ0 hβ1 (n + 1))
            (by positivity)
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  rw [abs_sub_comm (∫ x in Set.Ioi (0 : ℝ), f x) (∫ x, gM x ∂(ProbabilityTheory.expMeasure 1))]
    at hint_diff
  let A := gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) (n + 1) f
  let B := ∑ i : Fin (n + 1), lagWt (n + 1) i * gM (lagNode (n + 1) i)
  let C1 := ∫ x, gM x ∂(ProbabilityTheory.expMeasure 1)
  let D := ∫ x in Set.Ioi (0 : ℝ), f x
  change |A - D| < ε
  have htri : |A - D| ≤ |A - B| + (|B - C1| + |C1 - D|) := by
    have h1 : A - D = (A - B) + ((B - C1) + (C1 - D)) := by ring
    calc |A - D| = |(A - B) + ((B - C1) + (C1 - D))| := by rw [h1]
      _ ≤ |A - B| + |(B - C1) + (C1 - D)| := abs_add_le _ _
      _ ≤ |A - B| + (|B - C1| + |C1 - D|) := add_le_add_right (abs_add_le _ _) _
  linarith [htri, hquad_diff, hmid, hint_diff, htail_lt]

/-- **1D Uspensky–Szegő convergence along unshifted `n : ℕ`**. -/
theorem tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le_nat {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), |Real.exp (r * x) * f x| ≤ C) :
    Filter.Tendsto
      (fun n : ℕ ↦ gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n f)
      Filter.atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp
    (tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le hr hf_cont hbound)

/-- **2D product Uspensky–Szegő convergence for arbitrary decay rates `r₁, r₂ > 0`**: if
`F : ℝ → ℝ → ℝ` is continuous on `[0, ∞) × [0, ∞)` and `(x, y) ↦ exp (r₁ * x + r₂ * y) * F x y`
is bounded on `[0, ∞)²`, then the tensor-product `(n + 1) × (m + 1)` exponentially scaled
Gauss–Laguerre quadrature sum converges to `∫ x in Ioi 0, ∫ y in Ioi 0, F x y` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_gaussLaguerreExpQuad_prod_of_continuousOn_of_exp_mul_le {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (r₁ * x + r₂ * y) * F x y| ≤ C) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∑ i : Fin (p.1 + 1), ∑ j : Fin (p.2 + 1),
        gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.1 + 1) i *
          gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) (p.2 + 1) j *
          F (gaussLaguerreNode 0 (p.1 + 1) i) (gaussLaguerreNode 0 (p.2 + 1) j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y)) := by
  obtain ⟨C, hC⟩ := hbound
  set C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set r₀ : ℝ := min (min r₁ r₂) 1
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁ hr₂) zero_lt_one
  have hr₀1 : r₀ ≤ 1 := min_le_right _ 1
  have hr₀_r₁ : r₀ ≤ r₁ := (min_le_left _ 1).trans (min_le_left r₁ r₂)
  have hr₀_r₂ : r₀ ≤ r₂ := (min_le_left _ 1).trans (min_le_right r₁ r₂)
  have hC₀_bd : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (r₀ * x + r₀ * y) * F x y| ≤ C₀ := fun x hx y hy ↦ by
    have hexp : Real.exp (r₀ * x + r₀ * y) ≤ Real.exp (r₁ * x + r₂ * y) :=
      Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hr₀_r₁ hx)
        (mul_le_mul_of_nonneg_right hr₀_r₂ hy))
    calc |Real.exp (r₀ * x + r₀ * y) * F x y| = Real.exp (r₀ * x + r₀ * y) * |F x y| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (r₁ * x + r₂ * y) * |F x y| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = |Real.exp (r₁ * x + r₂ * y) * F x y| := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ C₀ := (hC x hx y hy).trans (le_max_left C 1)
  have hr₀_half_pos : 0 < r₀ / 2 := half_pos hr₀_pos
  have hr₀_half_le : r₀ / 2 ≤ 1 / 2 := by linarith
  set β : ℝ := 1 - r₀ / 2
  have hβ0 : 0 ≤ β := by simp only [β]; linarith
  have hβ1 : β < 1 := by simp only [β]; linarith
  have h1β : 0 < 1 - β := by simp only [β]; linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim : Filter.Tendsto (fun M : ℝ ↦ C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹)
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun M : ℝ ↦ -(r₀ / 2) * M) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa using (((Real.tendsto_exp_atBot.comp h1).const_mul C₀).mul_const (1 - β)⁻¹).mul_const
      (1 - β)⁻¹
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have htail_lt : C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹ < ε / 3 := by
    have hle : C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹ ≤
        C₀ * Real.exp (-(r₀ / 2) * M₀) * (1 - β)⁻¹ * (1 - β)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [le_max_left M₀ 0])) hC₀_pos.le) (inv_nonneg.mpr h1β.le))
        (inv_nonneg.mpr h1β.le)
    have hM₀' := hM₀ M₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM₀'
    exact hle.trans_lt hM₀'
  let GM := cutoffExpProdBCF r₀ C₀ M hr₀1 hC₀_pos.le hM_nonneg hF_cont hC₀_bd
  obtain ⟨_, hN₁, _, hN₂, hN_prod⟩ := Filter.eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_gaussLaguerreQuad_prod GM) (ε / 3) (by positivity))
  let μ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hint_GM_prod : Integrable GM (μ.prod μ) :=
    Integrable.of_bound GM.continuous.aestronglyMeasurable ‖GM‖
      (Filter.Eventually.of_forall fun q ↦ GM.norm_coe_le_norm q)
  have hpt_F : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      |F x y| ≤ C₀ * Real.exp (-(r₀ * x)) * Real.exp (-(r₀ * y)) := by
    intro x y hx hy
    have hbd := hC₀_bd x hx y hy
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hbd
    have harg : r₀ * x + r₀ * y + (-(r₀ * x) + -(r₀ * y)) = 0 := by ring
    calc |F x y| = (Real.exp (r₀ * x + r₀ * y) * |F x y|) *
            (Real.exp (-(r₀ * x)) * Real.exp (-(r₀ * y))) := by
          rw [← Real.exp_add, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, harg,
            Real.exp_zero, mul_one]
      _ ≤ C₀ * (Real.exp (-(r₀ * x)) * Real.exp (-(r₀ * y))) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = C₀ * Real.exp (-(r₀ * x)) * Real.exp (-(r₀ * y)) := by ring
  have hint_slice : ∀ x ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun y : ℝ ↦ F x y) (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    have hcont_y : ContinuousOn (fun y : ℝ ↦ F x y) (Set.Ioi 0) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y (hy : 0 < y) ↦ ⟨hx.le, hy.le⟩)
    refine ((integrableOn_exp_neg_mul_Ioi hr₀_pos).const_mul (C₀ * Real.exp (-(r₀ * x)))).mono'
      (hcont_y.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_eq_abs]; exact hpt_F hx.le hy.le
  have hexp_neg_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun y _ ↦ by simp) measurableSet_Ioi
  have hint_GM_slice : ∀ x : ℝ,
      IntegrableOn (fun y : ℝ ↦ GM (x, y) * Real.exp (-x) * Real.exp (-y)) (Set.Ioi 0) :=
    fun x ↦
      hexp_neg_int.bdd_mul
        ((GM.continuous.comp (Continuous.prodMk_right x)).mul_const
          (Real.exp (-x))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (GM.norm_coe_le_norm (x, y)) (Real.exp_pos _).le)
  have hint_outer_F : IntegrableOn (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), F x y) (Set.Ioi 0) := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), F x y)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hsm_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        rw [Measure.prod_restrict]
        exact (hF_cont.mono (Set.prod_mono Set.Ioi_subset_Ici_self
          Set.Ioi_subset_Ici_self)).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      exact hsm_prod.integral_prod_right'
    refine ((integrableOn_exp_neg_mul_Ioi hr₀_pos).const_mul (C₀ * r₀⁻¹)).mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs]
    calc |∫ y in Set.Ioi (0 : ℝ), F x y|
        ≤ ∫ y in Set.Ioi (0 : ℝ), ‖F x y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ y in Set.Ioi (0 : ℝ), C₀ * Real.exp (-(r₀ * x)) * Real.exp (-(r₀ * y)) :=
          setIntegral_mono_on (hint_slice x hx).norm
            ((integrableOn_exp_neg_mul_Ioi hr₀_pos).const_mul _) measurableSet_Ioi
            fun y (hy : 0 < y) ↦ (Real.norm_eq_abs _).trans_le (hpt_F hx.le hy.le)
      _ = C₀ * r₀⁻¹ * Real.exp (-(r₀ * x)) := by
          rw [integral_const_mul, integral_Ioi_exp_neg_mul hr₀_pos]; ring
  have hint_outer_GM : IntegrableOn
      (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), GM (x, y) * Real.exp (-x) * Real.exp (-y))
      (Set.Ioi 0) := by
    have h0' : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := hexp_neg_int
    have hcont_outer : Continuous (fun x : ℝ ↦ ∫ y, GM (x, y) ∂μ) :=
      continuous_of_dominated
        (fun x ↦ (GM.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
        (fun x ↦ Filter.Eventually.of_forall fun y ↦ GM.norm_coe_le_norm (x, y))
        (integrable_const ‖GM‖)
        (Filter.Eventually.of_forall fun y ↦ GM.continuous.comp (Continuous.prodMk_left y))
    have hsm : AEStronglyMeasurable
        (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), GM (x, y) * Real.exp (-x) * Real.exp (-y))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have h_eq : (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), GM (x, y) * Real.exp (-x) * Real.exp (-y)) =
          fun x : ℝ ↦ (∫ y, GM (x, y) ∂μ) * Real.exp (-x) := by
        ext x; rw [integral_expMeasure_eq_Ioi one_pos]; simp only [one_mul]
        rw [← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      rw [h_eq]
      exact (hcont_outer.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
    refine (h0'.const_mul ‖GM‖).mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs]
    have h1 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) = 1 := by
      simpa using integral_Ioi_exp_neg_mul zero_lt_one
    calc |∫ y in Set.Ioi (0 : ℝ), GM (x, y) * Real.exp (-x) * Real.exp (-y)|
        ≤ ∫ y in Set.Ioi (0 : ℝ), ‖GM (x, y) * Real.exp (-x) * Real.exp (-y)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ y in Set.Ioi (0 : ℝ), (‖GM‖ * Real.exp (-x)) * Real.exp (-y) := by
          refine setIntegral_mono_on (hint_GM_slice x).norm (h0'.const_mul _) measurableSet_Ioi
            fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (GM.norm_coe_le_norm (x, y)) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = ‖GM‖ * Real.exp (-x) := by rw [integral_const_mul, h1, mul_one]
  have hint_diff :
      |(∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y) -
        ∫ q : ℝ × ℝ, GM q ∂(μ.prod μ)| ≤
      C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹ := by
    have hGM_int : ∫ q : ℝ × ℝ, GM q ∂(μ.prod μ) =
        ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), GM (x,
          y) * Real.exp (-x) * Real.exp (-y) := by
      rw [integral_prod GM hint_GM_prod, integral_expMeasure_eq_Ioi one_pos]; simp only [one_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [integral_expMeasure_eq_Ioi one_pos]; simp only [one_mul]
      rw [← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    rw [hGM_int, ← integral_sub hint_outer_F hint_outer_GM]
    calc |∫ x in Set.Ioi (0 : ℝ),
          ((∫ y in Set.Ioi (0 : ℝ), F x y) -
            ∫ y in Set.Ioi (0 : ℝ), GM (x, y) * Real.exp (-x) * Real.exp (-y))|
        ≤ ∫ x in Set.Ioi (0 : ℝ),
            ‖(∫ y in Set.Ioi (0 : ℝ), F x y) -
              ∫ y in Set.Ioi (0 : ℝ), GM (x, y) * Real.exp (-x) * Real.exp (-y)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ x in Set.Ioi (0 : ℝ),
            (C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹) * Real.exp (-((1 - β) * x)) := by
          refine setIntegral_mono_on (hint_outer_F.sub hint_outer_GM).norm
            ((integrableOn_exp_neg_mul_Ioi h1β).const_mul _) measurableSet_Ioi
            fun x (hx : 0 < x) ↦ ?_
          rw [Real.norm_eq_abs, ← integral_sub (hint_slice x hx) (hint_GM_slice x)]
          calc |∫ y in Set.Ioi (0 : ℝ), (F x y - GM (x, y) * Real.exp (-x) * Real.exp (-y))|
              ≤ ∫ y in Set.Ioi (0 : ℝ), ‖F x y - GM (x, y) * Real.exp (-x) * Real.exp (-y)‖ :=
                (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
            _ ≤ ∫ y in Set.Ioi (0 : ℝ),
                  (C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (-((1 - β) * x))) *
                    Real.exp (-((1 - β) * y)) := by
                refine setIntegral_mono_on ((hint_slice x hx).sub (hint_GM_slice x)).norm
                  ((integrableOn_exp_neg_mul_Ioi h1β).const_mul _) measurableSet_Ioi
                  fun y (hy : 0 < y) ↦ ?_
                rw [Real.norm_eq_abs]
                have hgm : GM (x, y) =
                    expCutoff M x * expCutoff M y * (Real.exp (x + y) * F x y) := by
                  rw [cutoffExpProdBCF_apply, max_eq_left hx.le, max_eq_left hy.le]
                have hsub_eq : F x y - GM (x, y) * Real.exp (-x) * Real.exp (-y) =
                    (Real.exp (x + y) * F x y -
                      expCutoff M x * expCutoff M y * (Real.exp (x + y) * F x y)) *
                      (Real.exp (-x) * Real.exp (-y)) := by
                  rw [hgm, sub_mul, Real.exp_add]
                  have h1 : Real.exp x * Real.exp y * F x y * (Real.exp (-x) * Real.exp (-y)) =
                      F x y := by
                    calc Real.exp x * Real.exp y * F x y * (Real.exp (-x) * Real.exp (-y))
                        = F x y * (Real.exp x * Real.exp (-x)) * (Real.exp y * Real.exp (-y)) := by
                          ring
                      _ = F x y := by
                          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
                            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
                  rw [h1]; ring
                rw [hsub_eq, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
                have hpt := exp_add_sub_cutoff_mul_le (β := β) (M := M) hr₀_pos
                  (by simp only [β]) hC₀_pos.le (hC₀_bd x hx.le y hy.le) hx.le hy.le
                calc |Real.exp (x + y) * F x y -
                        expCutoff M x * expCutoff M y * (Real.exp (x + y) * F x y)| *
                        (Real.exp (-x) * Real.exp (-y))
                    ≤ (C₀ * Real.exp (-(r₀ / 2) * M) * (Real.exp (β * x) * Real.exp (β * y))) *
                        (Real.exp (-x) * Real.exp (-y)) :=
                      mul_le_mul_of_nonneg_right hpt (by positivity)
                  _ = (C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (-((1 - β) * x))) *
                        Real.exp (-((1 - β) * y)) := by
                      have hx1 : Real.exp (β * x) * Real.exp (-x) = Real.exp (-((1 - β) * x)) := by
                        rw [← Real.exp_add]; congr 1; ring
                      have hy1 : Real.exp (β * y) * Real.exp (-y) = Real.exp (-((1 - β) * y)) := by
                        rw [← Real.exp_add]; congr 1; ring
                      calc C₀ * Real.exp (-(r₀ / 2) * M) * (Real.exp (β * x) * Real.exp (β * y)) *
                            (Real.exp (-x) * Real.exp (-y))
                          = C₀ * Real.exp (-(r₀ / 2) * M) *
                              ((Real.exp (β * x) * Real.exp (-x)) *
                                (Real.exp (β * y) * Real.exp (-y))) := by ring
                        _ = (C₀ * Real.exp (-(r₀ / 2) * M) * Real.exp (-((1 - β) * x))) *
                              Real.exp (-((1 - β) * y)) := by rw [hx1, hy1]; ring
            _ = (C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹) * Real.exp (-((1 - β) * x)) := by
                rw [integral_const_mul, integral_Ioi_exp_neg_mul h1β]; ring
      _ = C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹ := by
          rw [integral_const_mul, integral_Ioi_exp_neg_mul h1β]
  refine Filter.eventually_prod_iff.mpr ⟨_, hN₁, _, hN₂, fun {n} hn {m} hm ↦ ?_⟩
  have hquad_diff :
      |(∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          lagExpWt (n + 1) i * lagExpWt (m + 1) j * F (lagNode (n + 1) i) (lagNode (m + 1) j)) -
        (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          lagWt (n + 1) i * lagWt (m + 1) j * GM (lagNode (n + 1) i, lagNode (m + 1) j))| ≤
      C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹ := by
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin (n + 1),
          |∑ j : Fin (m + 1),
            (lagExpWt (n + 1) i * lagExpWt (m + 1) j * F (lagNode (n + 1) i) (lagNode (m + 1) j) -
            lagWt (n + 1) i * lagWt (m + 1) j * GM (lagNode (n + 1) i, lagNode (m + 1) j))|
        ≤ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
            |lagExpWt (n + 1) i * lagExpWt (m + 1) j * F (lagNode (n + 1) i) (lagNode (m + 1) j) -
            lagWt (n + 1) i * lagWt (m + 1) j * GM (lagNode (n + 1) i, lagNode (m + 1) j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
            lagWt (n + 1) i * lagWt (m + 1) j *
              (C₀ * Real.exp (-(r₀ / 2) * M) *
                (Real.exp (β * lagNode (n + 1) i) * Real.exp (β * lagNode (m + 1) j))) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hμi : 0 < lagNode (n + 1) i :=
            gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (n + 1) i
          have hμj : 0 < lagNode (m + 1) j :=
            gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) (m + 1) j
          have hwi : 0 < lagWt (n + 1) i :=
            gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (n + 1) i
          have hwj : 0 < lagWt (m + 1) j :=
            gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (m + 1) j
          have hgm_val : GM (lagNode (n + 1) i, lagNode (m + 1) j) =
              expCutoff M (lagNode (n + 1) i) * expCutoff M (lagNode (m + 1) j) *
                (Real.exp (lagNode (n + 1) i + lagNode (m + 1) j) *
                  F (lagNode (n + 1) i) (lagNode (m + 1) j)) := by
            rw [cutoffExpProdBCF_apply, max_eq_left hμi.le, max_eq_left hμj.le]
          have hterm :
              lagExpWt (n + 1) i * lagExpWt (m + 1) j * F (lagNode (n + 1) i) (lagNode (m + 1) j) -
              lagWt (n + 1) i * lagWt (m + 1) j * GM (lagNode (n + 1) i, lagNode (m + 1) j) =
              (lagWt (n + 1) i * lagWt (m + 1) j) *
                (Real.exp (lagNode (n + 1) i + lagNode (m + 1) j) *
                  F (lagNode (n + 1) i) (lagNode (m + 1) j) -
                expCutoff M (lagNode (n + 1) i) * expCutoff M (lagNode (m + 1) j) *
                  (Real.exp (lagNode (n + 1) i + lagNode (m + 1) j) *
                    F (lagNode (n + 1) i) (lagNode (m + 1) j))) := by
            dsimp only [lagExpWt]
            rw [gaussLaguerreExpWeight_zero, gaussLaguerreExpWeight_zero, hgm_val, Real.exp_add]
            ring
          rw [hterm, abs_mul, abs_of_pos (mul_pos hwi hwj)]
          exact mul_le_mul_of_nonneg_left
            (exp_add_sub_cutoff_mul_le (β := β) (M := M) hr₀_pos (by simp only [β]) hC₀_pos.le
              (hC₀_bd _ hμi.le _ hμj.le) hμi.le hμj.le)
            (mul_pos hwi hwj).le
      _ = ∑ i : Fin (n + 1),
            (C₀ * Real.exp (-(r₀ / 2) * M) * (lagWt (n + 1) i * Real.exp (β * lagNode (n + 1) i))) *
            (∑ j : Fin (m + 1), lagWt (m + 1) j * Real.exp (β * lagNode (m + 1) j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = C₀ * Real.exp (-(r₀ / 2) * M) *
            (∑ i : Fin (n + 1), lagWt (n + 1) i * Real.exp (β * lagNode (n + 1) i)) *
            (∑ j : Fin (m + 1), lagWt (m + 1) j * Real.exp (β * lagNode (m + 1) j)) := by
          rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
      _ ≤ C₀ * Real.exp (-(r₀ / 2) * M) * (1 - β)⁻¹ * (1 - β)⁻¹ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (sum_gaussLaguerreWeight_exp_mul_le hβ0 hβ1 (n + 1))
              (by positivity))
            (sum_gaussLaguerreWeight_exp_mul_le hβ0 hβ1 (m + 1))
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg
              (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) (m + 1) j).le
              (Real.exp_pos _).le)
            (by positivity)
  have hmid := hN_prod hn hm
  rw [Real.dist_eq] at hmid ⊢
  rw [abs_sub_comm (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y)
    (∫ q : ℝ × ℝ, GM q ∂(μ.prod μ))] at hint_diff
  let A := ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    lagExpWt (n + 1) i * lagExpWt (m + 1) j * F (lagNode (n + 1) i) (lagNode (m + 1) j)
  let B := ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    lagWt (n + 1) i * lagWt (m + 1) j * GM (lagNode (n + 1) i, lagNode (m + 1) j)
  let C1 := ∫ q : ℝ × ℝ, GM q ∂(μ.prod μ)
  let D := ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y
  change |A - D| < ε
  have htri : |A - D| ≤ |A - B| + (|B - C1| + |C1 - D|) := by
    have h1 : A - D = (A - B) + ((B - C1) + (C1 - D)) := by ring
    calc |A - D| = |(A - B) + ((B - C1) + (C1 - D))| := by rw [h1]
      _ ≤ |A - B| + |(B - C1) + (C1 - D)| := abs_add_le _ _
      _ ≤ |A - B| + (|B - C1| + |C1 - D|) := add_le_add_right (abs_add_le _ _) _
  linarith [htri, hquad_diff, hmid, hint_diff, htail_lt]

/-- **2D product Uspensky–Szegő convergence along unshifted `p : ℕ × ℕ`**. -/
theorem tendsto_gaussLaguerreExpQuad_prod_of_continuousOn_of_exp_mul_le_nat {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |Real.exp (r₁ * x + r₂ * y) * F x y| ≤ C) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∑ i : Fin p.1, ∑ j : Fin p.2,
        gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) p.1 i *
          gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) p.2 j *
          F (gaussLaguerreNode 0 p.1 i) (gaussLaguerreNode 0 p.2 j))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), F x y)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨_, hN₁, _, hN₂, hP⟩ := Filter.eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp
      (tendsto_gaussLaguerreExpQuad_prod_of_continuousOn_of_exp_mul_le hr₁ hr₂ hF_cont hbound)
      ε hε)
  obtain ⟨N₁, hN₁'⟩ := Filter.eventually_atTop.mp hN₁
  obtain ⟨N₂, hN₂'⟩ := Filter.eventually_atTop.mp hN₂
  refine Filter.eventually_prod_iff.mpr
    ⟨_, Filter.eventually_ge_atTop (N₁ + 1), _, Filter.eventually_ge_atTop (N₂ + 1),
      fun {n} hn {m} hm ↦ ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact hP (hN₁' n' (by omega)) (hN₂' m' (by omega))

end UspenskyConvergence

section SharpnessAndWitnesses

/-- **Sharpness at `β = 1` (`r = 0`)**: for every `n : ℕ`, the sum of the `n`-point exponentially
scaled Gauss–Laguerre weights satisfies `2 * n ≤ ∑ i : Fin n, 𝒜_i`, so `∑ i, w_i * exp (β * μ_i)`
diverges linearly to `+∞` at `β = 1`. -/
theorem le_sum_gaussLaguerreExpWeight_zero (n : ℕ) :
    (2 * n : ℝ) ≤ ∑ i : Fin n, gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i := by
  have hexp_ge : ∀ x : ℝ, 0 ≤ x →
      ∑ k ∈ Finset.range (2 * n), x ^ k / (k ! : ℝ) ≤ Real.exp x := fun x hx ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact Summable.sum_le_tsum (Finset.range (2 * n))
      (fun k _ ↦ by positivity) (Real.summable_pow_div_factorial x)
  calc (2 * n : ℝ)
      = ∑ k ∈ Finset.range (2 * n), (1 : ℝ) := by simp
    _ = ∑ k ∈ Finset.range (2 * n),
          (k ! : ℝ)⁻¹ * (∑ i : Fin n, lagWt n i * lagNode n i ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hdeg : (Polynomial.X ^ k : ℝ[X]).degree < 2 * n := by
          rw [Polynomial.degree_X_pow]; exact_mod_cast Finset.mem_range.mp hk
        have hex := integral_poly_mul_laguerreWeight_eq_sum (α :=
          0) (neg_lt_zero.mpr one_pos) n hdeg
        simp only [Polynomial.eval_pow, Polynomial.eval_X, Real.rpow_zero, one_mul,
          integral_Ioi_pow_mul_exp_neg] at hex
        rw [← hex, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    _ = ∑ i : Fin n, lagWt n i * ∑ k ∈ Finset.range (2 * n), lagNode n i ^ k / (k ! : ℝ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ i : Fin n, lagWt n i * Real.exp (lagNode n i) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hexp_ge (lagNode n i) (gaussLaguerreNode_pos (neg_lt_zero.mpr one_pos) n i).le)
          (gaussLaguerreWeight_pos (neg_lt_zero.mpr one_pos) n i).le
    _ = ∑ i : Fin n, gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i := by
        refine Finset.sum_congr rfl fun i _ ↦ (gaussLaguerreExpWeight_zero n i).symm

/-- **Concrete `n = 1` witness**: at `n = 1` and `β = 1 / 2`, the exponential weight sum
satisfies `∑ i : Fin 1, w_i * exp ((1 / 2) * μ_i) ≤ (1 - 1 / 2)⁻¹`. -/
theorem sum_gaussLaguerreWeight_exp_mul_witness_one :
    ∑ i : Fin 1, gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) 1 i *
      Real.exp ((1 / 2 : ℝ) * gaussLaguerreNode 0 1 i) ≤ (1 - (1 / 2 : ℝ))⁻¹ :=
  sum_gaussLaguerreWeight_exp_mul_le (by norm_num) (by norm_num) 1

end SharpnessAndWitnesses

end Quadrature
