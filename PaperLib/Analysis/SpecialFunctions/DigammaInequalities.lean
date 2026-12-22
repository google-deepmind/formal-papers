module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Concavity, Half-Step Inequality, and Normalizing-Constant Monotonicity for Real Digamma

Develops elementary real-variable inequalities for `Real.digamma` (`ψ = Γ' / Γ`) on `(0, ∞)` from
its asymptotic recurrence `ψ(z + n) - ψ(z) = ∑_{k=0}^{n-1} (z + k)⁻¹` and `|ψ(x) - log x| ≤ 1 / x`:

1. **Limit representation**: `ψ(z) = lim_{n → ∞} (log (z + n) - ∑_{k=0}^{n-1} (z + k)⁻¹)` for
   `0 < z`.
2. **Concavity and strict monotonicity**: `ConcaveOn ℝ (Set.Ioi 0) Real.digamma` and
   `StrictMonoOn Real.digamma (Set.Ioi 0)`.
3. **Half-step lower bound**: `1 / (2 * z) < Real.digamma (z + 1 / 2) - Real.digamma z` for `0 < z`.
4. **Student-t normalizing constant monotonicity**: the function
   `ν ↦ 2 * Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))` is strictly
   increasing on `(0, ∞)`.

## Main declarations

* `Real.tendsto_log_add_sub_sum_inv_digamma`: limit representation of `Real.digamma z` on `(0, ∞)`.
* `Real.concaveOn_digamma`: concavity of `Real.digamma` on `Set.Ioi (0 : ℝ)`.
* `Real.strictMonoOn_digamma`: strict monotonicity of `Real.digamma` on `Set.Ioi (0 : ℝ)`.
* `Real.digamma_add_half_sub_digamma_gt`: strict half-step lower bound
  `1 / (2 * z) < Real.digamma (z + 1 / 2) - Real.digamma z` for `0 < z`.
* `Real.strictMonoOn_gamma_add_half_div_sqrt_mul_gamma`: strict monotonicity of
  `z ↦ Real.Gamma (z + 1 / 2) / (√z * Real.Gamma z)` on `(0, ∞)`.
* `Real.strictMonoOn_halfStudentNormConst`: strict monotonicity of the half-Student normalizing
  constant in the degrees-of-freedom parameter `ν > 0`.

## References

* Z. Derbazi, *Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions*,
  arXiv:2605.11973 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set Topology

namespace Real

private noncomputable def digammaApprox (n : ℕ) (z : ℝ) : ℝ :=
  Real.log (z + n) - ∑ k ∈ range n, (z + k)⁻¹

private lemma not_neg_natCast_of_pos {z : ℝ} (hz : 0 < z) (m : ℕ) : z ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma concaveOn_log_add_nat (n : ℕ) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ Real.log (z + n)) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.log (continuousOn_id.add continuousOn_const) fun z hz ↦ ?_
    rw [Set.mem_Ioi] at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro z hz
    rw [interior_Ioi, Set.mem_Ioi] at hz
    have hpos : z + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (x + n)) (z + (n : ℝ))⁻¹ z := by
      simpa using ((hasDerivAt_id z).add_const (n : ℝ)).log hpos
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi, Set.mem_Ioi] at hx hy
    have hxp : x + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hyp : y + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdx : HasDerivAt (fun z : ℝ ↦ Real.log (z + n)) (x + (n : ℝ))⁻¹ x := by
      simpa using ((hasDerivAt_id x).add_const (n : ℝ)).log hxp
    have hdy : HasDerivAt (fun z : ℝ ↦ Real.log (z + n)) (y + (n : ℝ))⁻¹ y := by
      simpa using ((hasDerivAt_id y).add_const (n : ℝ)).log hyp
    rw [hdx.deriv, hdy.deriv]
    exact inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (add_le_add_left hxy (n : ℝ))

private lemma concaveOn_neg_inv_add_nat (k : ℕ) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ -(z + k)⁻¹) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) ?_)
    intro z hz
    rw [Set.mem_Ioi] at hz
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro z hz
    rw [interior_Ioi, Set.mem_Ioi] at hz
    have hpos : z + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) * (x + (k : ℝ))⁻¹)
        ((-1 : ℝ) * (-1 / (z + (k : ℝ)) ^ 2)) z := by
      simpa using (((hasDerivAt_id z).add_const (k : ℝ)).inv hpos).const_mul (-1 : ℝ)
    have hfun : (fun x : ℝ ↦ -(x + (k : ℝ))⁻¹) = fun x : ℝ ↦ (-1 : ℝ) * (x + (k : ℝ))⁻¹ := by
      ext x; ring
    rw [hfun]
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi, Set.mem_Ioi] at hx hy
    have hxp : x + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hyp : y + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfun : (fun z : ℝ ↦ -(z + (k : ℝ))⁻¹) = fun z : ℝ ↦ (-1 : ℝ) * (z + (k : ℝ))⁻¹ := by
      ext z; ring
    rw [hfun]
    have hdx : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) * (z + (k : ℝ))⁻¹)
        ((-1 : ℝ) * (-1 / (x + (k : ℝ)) ^ 2)) x := by
      simpa using (((hasDerivAt_id x).add_const (k : ℝ)).inv hxp).const_mul (-1 : ℝ)
    have hdy : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) * (z + (k : ℝ))⁻¹)
        ((-1 : ℝ) * (-1 / (y + (k : ℝ)) ^ 2)) y := by
      simpa using (((hasDerivAt_id y).add_const (k : ℝ)).inv hyp).const_mul (-1 : ℝ)
    rw [hdx.deriv, hdy.deriv]
    simp only [neg_mul, one_mul, neg_div, neg_neg, one_div]
    have hsq : (x + (k : ℝ)) ^ 2 ≤ (y + (k : ℝ)) ^ 2 := by
      have hxpos : 0 ≤ x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    exact inv_anti₀ (sq_pos_of_ne_zero hxp) hsq

private lemma concaveOn_digammaApprox (n : ℕ) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (digammaApprox n) := by
  have hsum : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ ∑ k ∈ range n, -(z + k)⁻¹) := by
    induction n with
    | zero =>
      simpa using concaveOn_const (0 : ℝ) (convex_Ioi (0 : ℝ))
    | succ m ih =>
      have heq : (fun z : ℝ ↦ ∑ k ∈ range (m + 1), -(z + k)⁻¹) =
          (fun z : ℝ ↦ ∑ k ∈ range m, -(z + k)⁻¹) + (fun z : ℝ ↦ -(z + (m : ℕ))⁻¹) := by
        ext z
        simp only [Pi.add_apply, Finset.sum_range_succ]
      rw [heq]
      exact ih.add (concaveOn_neg_inv_add_nat m)
  have heq : digammaApprox n =
      (fun z : ℝ ↦ Real.log (z + n)) + (fun z : ℝ ↦ ∑ k ∈ range n, -(z + k)⁻¹) := by
    ext z; simp [digammaApprox, sub_eq_add_neg]
  rw [heq]
  exact (concaveOn_log_add_nat n).add hsum

/-- Limit representation of `Real.digamma z` for `0 < z`:
`lim_{n → ∞} (log (z + n) - ∑_{k=0}^{n-1} (z + k)⁻¹) = Real.digamma z`. -/
theorem tendsto_log_add_sub_sum_inv_digamma {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ ↦ Real.log (z + n) - ∑ k ∈ range n, (z + k)⁻¹) atTop
      (𝓝 (Real.digamma z)) := by
  have hbound : ∀ n : ℕ,
      ‖(Real.log (z + n) - ∑ k ∈ range n, (z + k)⁻¹) - Real.digamma z‖ ≤ 1 / (z + n) := by
    intro n
    have hzn : 0 < z + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrec := Real.digamma_apply_add_nat (not_neg_natCast_of_pos hz) n
    have heq : Real.log (z + n) - ∑ k ∈ range n, (z + k)⁻¹ - Real.digamma z =
        -(Real.digamma (z + n) - Real.log (z + n)) := by linarith
    rw [Real.norm_eq_abs, heq, abs_neg]
    exact Real.abs_digamma_sub_log_le hzn
  have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (z + n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_left atTop z tendsto_natCast_atTop_atTop
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)

/-- `Real.digamma` is concave on `(0, ∞)`. -/
theorem concaveOn_digamma : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.digamma := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlim_lhs : Tendsto (fun n : ℕ ↦ a * digammaApprox n x + b * digammaApprox n y)
      atTop (𝓝 (a * Real.digamma x + b * Real.digamma y)) :=
    ((tendsto_log_add_sub_sum_inv_digamma hx).const_mul a).add
      ((tendsto_log_add_sub_sum_inv_digamma hy).const_mul b)
  have hxy : a • x + b • y ∈ Set.Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
  have hlim_rhs : Tendsto (fun n : ℕ ↦ digammaApprox n (a • x + b • y))
      atTop (𝓝 (Real.digamma (a • x + b • y))) :=
    tendsto_log_add_sub_sum_inv_digamma hxy
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun n ↦ (concaveOn_digammaApprox n).2 hx hy ha hb hab)

/-- `Real.digamma` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_digamma : StrictMonoOn Real.digamma (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hgap : ∀ n : ℕ, 1 ≤ n →
      (x + 0)⁻¹ - (y + 0)⁻¹ ≤ digammaApprox n y - digammaApprox n x := by
    intro n hn
    have hlog : Real.log (x + n) ≤ Real.log (y + n) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hsum : ∑ k ∈ range n, ((y + k)⁻¹ - (x + k)⁻¹) ≤ (y + 0)⁻¹ - (x + 0)⁻¹ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_comm]
      have hnonpos :
          ∑ k ∈ range m, ((y + ((k + 1 : ℕ) : ℝ))⁻¹ - (x + ((k + 1 : ℕ) : ℝ))⁻¹) ≤ 0 := by
        refine Finset.sum_nonpos fun k _ ↦ ?_
        have hxk : 0 < x + ((k + 1 : ℕ) : ℝ) := by positivity
        have hle : (y + ((k + 1 : ℕ) : ℝ))⁻¹ ≤ (x + ((k + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ hxk (by linarith)
        linarith
      linarith
    simp only [digammaApprox]
    linarith [Finset.sum_sub_distrib (s := range n) (f := fun k : ℕ ↦ (y + k)⁻¹)
      (g := fun k : ℕ ↦ (x + k)⁻¹)]
  have hlim : Tendsto (fun n : ℕ ↦ digammaApprox n y - digammaApprox n x)
      atTop (𝓝 (Real.digamma y - Real.digamma x)) :=
    (tendsto_log_add_sub_sum_inv_digamma hy).sub (tendsto_log_add_sub_sum_inv_digamma hx)
  have hle_lim : x⁻¹ - y⁻¹ ≤ Real.digamma y - Real.digamma x := by
    have h0 : x⁻¹ - y⁻¹ = (x + 0)⁻¹ - (y + 0)⁻¹ := by simp
    rw [h0]
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hgap⟩)
  have hpos : 0 < x⁻¹ - y⁻¹ := sub_pos.mpr (inv_strictAnti₀ hx0 hxy)
  linarith

/-- Strict half-step lower bound for `Real.digamma`: for all `0 < z`,
`1 / (2 * z) < Real.digamma (z + 1 / 2) - Real.digamma z`. -/
theorem digamma_add_half_sub_digamma_gt {z : ℝ} (hz : 0 < z) :
    1 / (2 * z) < Real.digamma (z + 1 / 2) - Real.digamma z := by
  have hz_half : 0 < z + 1 / 2 := by linarith
  set δ : ℝ := 1 / (2 * z * (z + 1 / 2)) - 1 / (2 * z * (z + 1))
  have hδ_pos : 0 < δ := by
    simp only [δ]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
  have htelescope : ∀ n : ℕ, ∑ k ∈ range n,
      (1 / (2 * (z + k)) - 1 / (2 * (z + (k + 1 : ℕ)))) =
        1 / (2 * z) - 1 / (2 * (z + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hstep : ∀ n : ℕ, 1 ≤ n →
      1 / (2 * z) - 1 / (2 * (z + n)) + δ ≤ digammaApprox n (z + 1 / 2) - digammaApprox n z := by
    intro n hn
    have hlog : Real.log (z + n) ≤ Real.log (z + 1 / 2 + n) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hterm : ∀ k : ℕ,
        1 / (2 * (z + k)) - 1 / (2 * (z + (k + 1 : ℕ))) ≤ (z + k)⁻¹ - (z + 1 / 2 + k)⁻¹ := by
      intro k
      have hk0 : 0 < z + (k : ℝ) := by positivity
      have hk1 : 0 < z + 1 / 2 + (k : ℝ) := by positivity
      have hk2 : 0 < z + ((k + 1 : ℕ) : ℝ) := by positivity
      have hid1 : (z + (k : ℝ))⁻¹ - (z + 1 / 2 + (k : ℝ))⁻¹ =
          1 / (2 * (z + (k : ℝ)) * (z + 1 / 2 + (k : ℝ))) := by
        field_simp [hk0.ne', hk1.ne']; ring
      have hid2 : 1 / (2 * (z + (k : ℝ))) - 1 / (2 * (z + ((k + 1 : ℕ) : ℝ))) =
          1 / (2 * (z + (k : ℝ)) * (z + ((k + 1 : ℕ) : ℝ))) := by
        push_cast; field_simp [hk0.ne', hk2.ne']; ring
      rw [hid1, hid2]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsum_k0 :
        1 / (2 * z) - 1 / (2 * (z + (m + 1 : ℕ))) + δ ≤
          ∑ k ∈ range (m + 1), ((z + k)⁻¹ - (z + 1 / 2 + k)⁻¹) := by
      rw [← htelescope (m + 1), Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero]
      have h0 : 1 / (2 * z) - 1 / (2 * (z + (1 : ℕ))) + δ =
          (z)⁻¹ - (z + 1 / 2)⁻¹ := by
        simp only [δ]; push_cast; field_simp [hz.ne', hz_half.ne']; ring
      linarith [Finset.sum_le_sum fun k (_ : k ∈ range m) ↦ hterm (k + 1)]
    have hdiff : digammaApprox (m + 1) (z + 1 / 2) - digammaApprox (m + 1) z =
        (Real.log (z + 1 / 2 + (m + 1 : ℕ)) - Real.log (z + (m + 1 : ℕ))) +
          ∑ k ∈ range (m + 1), ((z + k)⁻¹ - (z + 1 / 2 + k)⁻¹) := by
      simp only [digammaApprox]
      linarith [Finset.sum_sub_distrib (s := range (m + 1)) (f := fun k : ℕ ↦ (z + k)⁻¹)
        (g := fun k : ℕ ↦ (z + 1 / 2 + k)⁻¹)]
    linarith
  have hlim_lhs : Tendsto (fun n : ℕ ↦ 1 / (2 * z) - 1 / (2 * (z + n)) + δ)
      atTop (𝓝 (1 / (2 * z) - 0 + δ)) := by
    refine (tendsto_const_nhds.sub ?_).add tendsto_const_nhds
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_atTop_add_const_left atTop z tendsto_natCast_atTop_atTop).const_mul_atTop
      zero_lt_two
  have hlim_rhs : Tendsto (fun n : ℕ ↦ digammaApprox n (z + 1 / 2) - digammaApprox n z)
      atTop (𝓝 (Real.digamma (z + 1 / 2) - Real.digamma z)) :=
    (tendsto_log_add_sub_sum_inv_digamma hz_half).sub (tendsto_log_add_sub_sum_inv_digamma hz)
  have hge := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_atTop.mpr ⟨1, hstep⟩)
  linarith

/-- The half-Student normalizing constant
`ν ↦ 2 * Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))`
is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_halfStudentNormConst :
    StrictMonoOn
      (fun ν : ℝ ↦ 2 * Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)))
      (Set.Ioi (0 : ℝ)) := by
  set c : ℝ → ℝ :=
    fun ν ↦ 2 * Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))
  have hc_pos : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 < c ν := by
    intro ν (hν : 0 < ν)
    have h1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < √(ν * Real.pi) := Real.sqrt_pos.mpr (mul_pos hν Real.pi_pos)
    positivity
  set g : ℝ → ℝ := fun ν ↦ Real.log (c ν)
  have hg_eq : ∀ ν ∈ Set.Ioi (0 : ℝ),
      g ν = Real.log 2 + Real.log (Real.Gamma ((ν + 1) / 2)) -
        (1 / 2) * Real.log ν - (1 / 2) * Real.log Real.pi - Real.log (Real.Gamma (ν / 2)) := by
    intro ν (hν : 0 < ν)
    have h1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < √(ν * Real.pi) := Real.sqrt_pos.mpr (mul_pos hν Real.pi_pos)
    simp only [g, c]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) h1.ne',
      Real.log_mul h3.ne' h2.ne',
      Real.log_sqrt (mul_nonneg hν.le Real.pi_pos.le),
      Real.log_mul hν.ne' Real.pi_pos.ne']
    ring
  have hg_deriv : ∀ ν ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g
        ((1 / 2) * (Real.digamma (ν / 2 + 1 / 2) - Real.digamma (ν / 2) - 1 / (2 * (ν / 2))))
        ν := by
    intro ν (hν : 0 < ν)
    have hν2 : 0 < ν / 2 := by linarith
    have hν12 : 0 < (ν + 1) / 2 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) ((x + 1) / 2))
        (Real.digamma ((ν + 1) / 2) * (1 / 2)) ν := by
      have h1 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma ((ν + 1) / 2)) ((ν + 1) / 2) :=
        Real.hasDerivAt_log_Gamma (not_neg_natCast_of_pos hν12)
      have hlin : HasDerivAt (fun x : ℝ ↦ (x + 1) / 2) (1 / 2) ν :=
        ((hasDerivAt_id ν).add_const (1 : ℝ)).div_const (2 : ℝ)
      exact (h1.scomp ν hlin).congr_deriv
        (by simp only [smul_eq_mul]; ring :
          (1 / 2 : ℝ) • Real.digamma ((ν + 1) / 2) = Real.digamma ((ν + 1) / 2) * (1 / 2))
    have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) (x / 2))
        (Real.digamma (ν / 2) * (1 / 2)) ν := by
      have h2 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (ν / 2)) (ν / 2) :=
        Real.hasDerivAt_log_Gamma (not_neg_natCast_of_pos hν2)
      have hlin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) ν :=
        (hasDerivAt_id ν).div_const (2 : ℝ)
      exact (h2.scomp ν hlin).congr_deriv
        (by simp only [smul_eq_mul]; ring :
          (1 / 2 : ℝ) • Real.digamma (ν / 2) = Real.digamma (ν / 2) * (1 / 2))
    have hd3 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x) ((1 / 2) * ν⁻¹) ν :=
      (Real.hasDerivAt_log hν.ne').const_mul (1 / 2)
    have htot : HasDerivAt
        (fun x : ℝ ↦ Real.log 2 + (Real.log ∘ Real.Gamma) ((x + 1) / 2) -
          (1 / 2) * Real.log x - (1 / 2) * Real.log Real.pi -
          (Real.log ∘ Real.Gamma) (x / 2))
        (0 + Real.digamma ((ν + 1) / 2) * (1 / 2) - (1 / 2) * ν⁻¹ - 0 -
          Real.digamma (ν / 2) * (1 / 2)) ν :=
      ((((hasDerivAt_const ν (Real.log 2)).add hd1).sub hd3).sub
        (hasDerivAt_const ν ((1 / 2) * Real.log Real.pi))).sub hd2
    have hcongr : Set.EqOn g
        (fun x : ℝ ↦ Real.log 2 + (Real.log ∘ Real.Gamma) ((x + 1) / 2) -
          (1 / 2) * Real.log x - (1 / 2) * Real.log Real.pi -
          (Real.log ∘ Real.Gamma) (x / 2)) (Set.Ioi 0) :=
      fun x hx ↦ hg_eq x hx
    refine (htot.congr_of_eventuallyEq
      (hcongr.eventuallyEq_of_mem (Ioi_mem_nhds hν))).congr_deriv ?_
    have heq_arg : (ν + 1) / 2 = ν / 2 + 1 / 2 := by ring
    rw [heq_arg]
    field_simp [hν.ne']
    ring
  have hg_mono : StrictMonoOn g (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro ν hν
      exact (hg_deriv ν hν).continuousAt.continuousWithinAt
    · intro ν hν
      rw [interior_Ioi, Set.mem_Ioi] at hν
      have hν2 : 0 < ν / 2 := by linarith
      rw [(hg_deriv ν hν).deriv]
      linarith [digamma_add_half_sub_digamma_gt hν2]
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hlog_lt : Real.log (c ν₁) < Real.log (c ν₂) := hg_mono hν₁ hν₂ hlt
  exact (Real.log_lt_log_iff (hc_pos ν₁ hν₁) (hc_pos ν₂ hν₂)).mp hlog_lt

end Real
