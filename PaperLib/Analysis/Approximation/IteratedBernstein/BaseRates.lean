module

public import PaperLib.Analysis.Approximation.IteratedBernstein.CentralMoments
public import PaperLib.Analysis.Approximation.IteratedBernstein.WeightedSobolev

/-!
# Bernstein Remainder Contraction and Base-Order Rates on $W_1([0, 1])$ and $W_2([0, 1])$

Pointwise and uniform properties of the single-step Bernstein remainder operator
$(I - B_m) f(x) = f(x) - B_m^{[0, 1]} f(x)$ on $[0, 1]$: endpoint vanishing, linearity, affine
annihilation, reflection equivariance, $C^\infty$ smoothness of $B_m^{[0, 1]} f$, uniform
contraction $\|B_m f\|_{C([0, 1])} \le \|f\|_{C([0, 1])}$ and iterate stability
$\|(I - B_m)^p f\|_{C([0, 1])} \le 2^p \|f\|_{C([0, 1])}$, together with the sharp base-case
Ditzian--Totik convergence bounds $\|(I - B_m) f\|_{C([0, 1])} \le \frac{4}{\sqrt{m}}
\|f\|_{W_1([0, 1])}$ ($r = 1$) and $\|(I - B_m) f\|_{C([0, 1])} \le \frac{1}{(\sqrt{m})^2}
\|f\|_{W_2([0, 1])}$ ($r = 2$).

## Main declarations
- `Approximation.bernsteinRemainder`, `Approximation.bernsteinRemainder_zero_fun`,
  `Approximation.bernsteinRemainder_const`, `Approximation.bernsteinRemainder_at_zero`,
  `Approximation.bernsteinRemainder_at_one`, `Approximation.bernsteinRemainder_succ_at_one`:
  single-step remainder $(I - B_m) f$ and endpoint / constant normal forms.
- `Approximation.bernsteinRemainder_add`, `Approximation.bernsteinRemainder_sub`,
  `Approximation.bernsteinRemainder_smul`, `Approximation.bernsteinRemainder_affine`,
  `Approximation.bernsteinRemainder_unit_one_sub`: algebraic linearity, affine annihilation, and
  reflection equivariance.
- `Approximation.contDiff_intervalBernsteinApprox_unit`,
  `Approximation.continuousOn_bernsteinRemainder`,
  `Approximation.intervalSupNorm_intervalBernsteinApprox_unit_le`,
  `Approximation.intervalSupNorm_bernsteinRemainder_le`,
  `Approximation.intervalSupNorm_iterate_bernsteinRemainder_le`: smoothness and $C([0, 1])$
  stability of $B_m$ and $(I - B_m)^p$.
- `Approximation.intervalSupNorm_bernsteinRemainder_le_of_sobolev_one`,
  `Approximation.intervalSupNorm_bernsteinRemainder_le_of_sobolev_two`: base convergence rates on
  $W_1([0, 1])$ and $W_2([0, 1])$.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Approximation

/-! ### Single-Step Bernstein Remainder Operator on $[0, 1]$ -/

/-- The single-step Bernstein remainder $(I - B_m) f(x) = f(x) - B_m^{[0, 1]} f(x)$ on $[0, 1]$. -/
noncomputable def bernsteinRemainder (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - Polynomial.intervalBernsteinApprox 0 1 m f x

/-- Definitional unfolding of `Approximation.bernsteinRemainder`. -/
lemma bernsteinRemainder_def (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinRemainder m f x = f x - Polynomial.intervalBernsteinApprox 0 1 m f x := rfl

/-- Vanishing of `bernsteinRemainder` on the identically zero function. -/
@[simp]
theorem bernsteinRemainder_zero_fun (m : ℕ) (x : ℝ) :
    bernsteinRemainder m (fun _ ↦ 0) x = 0 := by
  simp [bernsteinRemainder_def]

/-- Vanishing of `bernsteinRemainder` on constant functions. -/
@[simp]
theorem bernsteinRemainder_const (m : ℕ) (c x : ℝ) :
    bernsteinRemainder m (fun _ ↦ c) x = 0 := by
  simp [bernsteinRemainder_def]

/-- Left-endpoint interpolation normal form `(I - B_m) f(0) = 0`. -/
@[simp]
theorem bernsteinRemainder_at_zero (m : ℕ) (f : ℝ → ℝ) :
    bernsteinRemainder m f 0 = 0 := by
  simp [bernsteinRemainder_def]

/-- Right-endpoint interpolation `(I - B_m) f(1) = 0` for $m \ge 1$. -/
theorem bernsteinRemainder_at_one {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) :
    bernsteinRemainder m f 1 = 0 := by
  rw [bernsteinRemainder_def,
    Polynomial.intervalBernsteinApprox_right zero_lt_one (Nat.ne_of_gt hm), sub_self]

/-- Simp right-endpoint normal form `(I - B_{m + 1}) f(1) = 0`. -/
@[simp]
theorem bernsteinRemainder_succ_at_one (m : ℕ) (f : ℝ → ℝ) :
    bernsteinRemainder (m + 1) f 1 = 0 := by
  exact bernsteinRemainder_at_one (Nat.succ_pos m) f

/-- Additivity of `bernsteinRemainder m`. -/
theorem bernsteinRemainder_add (m : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    bernsteinRemainder m (fun t ↦ f t + g t) x =
      bernsteinRemainder m f x + bernsteinRemainder m g x := by
  rw [bernsteinRemainder_def, bernsteinRemainder_def, bernsteinRemainder_def,
    intervalBernsteinApprox_unit_eq_eval, intervalBernsteinApprox_unit_eq_eval,
    intervalBernsteinApprox_unit_eq_eval]
  have hadd : (fun t ↦ f t + g t) = f + g := rfl
  rw [hadd, map_add, Polynomial.eval_add]
  ring

/-- Subtraction linearity of `bernsteinRemainder m`. -/
theorem bernsteinRemainder_sub (m : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    bernsteinRemainder m (fun t ↦ f t - g t) x =
      bernsteinRemainder m f x - bernsteinRemainder m g x := by
  rw [bernsteinRemainder_def, bernsteinRemainder_def, bernsteinRemainder_def,
    intervalBernsteinApprox_unit_eq_eval, intervalBernsteinApprox_unit_eq_eval,
    intervalBernsteinApprox_unit_eq_eval]
  have hsub : (fun t ↦ f t - g t) = f - g := rfl
  rw [hsub, map_sub, Polynomial.eval_sub]
  ring

/-- Scalar homogeneity of `bernsteinRemainder m`. -/
theorem bernsteinRemainder_smul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinRemainder m (fun t ↦ c * f t) x = c * bernsteinRemainder m f x := by
  rw [bernsteinRemainder_def, bernsteinRemainder_def,
    intervalBernsteinApprox_unit_eq_eval, intervalBernsteinApprox_unit_eq_eval]
  have hsmul : (fun t ↦ c * f t) = c • f := rfl
  rw [hsmul, map_smul, Polynomial.eval_smul, smul_eq_mul]
  ring

/-- Exact annihilation of affine functions by `bernsteinRemainder m` when $m \ge 1$. -/
theorem bernsteinRemainder_affine {m : ℕ} (hm : 1 ≤ m) (α β x : ℝ) :
    bernsteinRemainder m (fun t ↦ α * t + β) x = 0 := by
  rw [bernsteinRemainder_def, intervalBernsteinApprox_unit_eq_eval,
    PaperLib.Polynomial.bernsteinOperator_affine (Nat.ne_of_gt hm)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Reflection equivariance $(I - B_m)(f \circ (1 - \cdot))(x) = (I - B_m) f(1 - x)$ for
$m \ge 1$. -/
theorem bernsteinRemainder_unit_one_sub {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinRemainder m (fun t ↦ f (1 - t)) x = bernsteinRemainder m f (1 - x) := by
  rw [bernsteinRemainder_def, bernsteinRemainder_def, intervalBernsteinApprox_unit_one_sub hm]

/-! ### Smoothness and Uniform Contraction on $C([0, 1])$ -/

/-- Arbitrary-order $C^n$ smoothness on $\mathbb{R}$ of the polynomial function
`Polynomial.intervalBernsteinApprox 0 1 m f`. -/
theorem contDiff_intervalBernsteinApprox_unit {n : WithTop ℕ∞} (m : ℕ) (f : ℝ → ℝ) :
    ContDiff ℝ n (Polynomial.intervalBernsteinApprox 0 1 m f) := by
  have heq : Polynomial.intervalBernsteinApprox 0 1 m f = fun x ↦
      ∑ ν ∈ Finset.range (m + 1),
        f (if m = 0 then 0 else 0 + (ν : ℝ) / m * (1 - 0)) *
          ((m.choose ν : ℝ) * (x - 0) ^ ν * (1 - x) ^ (m - ν) / (1 - 0) ^ m) := by
    ext x
    rw [Polynomial.intervalBernsteinApprox_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Polynomial.intervalBernstein_apply zero_lt_one]
  rw [heq]
  refine ContDiff.sum fun ν _ ↦ contDiff_const.mul ?_
  exact (((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow ν)).mul
    ((contDiff_const.sub contDiff_id).pow (m - ν))).div_const _)

/-- Continuity of `bernsteinRemainder m f` on $[0, 1]$ whenever $f$ is continuous on $[0, 1]$. -/
theorem continuousOn_bernsteinRemainder (m : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (bernsteinRemainder m f) (Set.Icc 0 1) := by
  have heq : bernsteinRemainder m f =
      fun x ↦ f x - Polynomial.intervalBernsteinApprox 0 1 m f x := by
    ext x
    exact bernsteinRemainder_def m f x
  rw [heq]
  exact hf.sub (contDiff_intervalBernsteinApprox_unit (n := 0) m f).continuous.continuousOn

/-- Uniform contraction $\|B_m^{[0, 1]} f\|_{C([0, 1])} \le \|f\|_{C([0, 1])}$ for continuous $f$
on $[0, 1]$. -/
theorem intervalSupNorm_intervalBernsteinApprox_unit_le (m : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    intervalSupNorm 0 1 (Polynomial.intervalBernsteinApprox 0 1 m f) ≤ intervalSupNorm 0 1 f := by
  refine intervalSupNorm_le (intervalSupNorm_nonneg 0 1 f) fun x hx ↦ ?_
  refine (abs_intervalBernsteinApprox_unit_le m f hx).trans ?_
  rw [Polynomial.intervalBernsteinApprox_apply]
  calc ∑ ν ∈ Finset.range (m + 1),
          |f (if m = 0 then 0 else 0 + (ν : ℝ) / m * (1 - 0))| *
            Polynomial.intervalBernstein 0 1 m ν x
      ≤ ∑ ν ∈ Finset.range (m + 1),
          intervalSupNorm 0 1 f * Polynomial.intervalBernstein 0 1 m ν x := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        refine mul_le_mul_of_nonneg_right (abs_le_intervalSupNorm hf ?_)
          (Polynomial.intervalBernstein_nonneg zero_lt_one m ν hx)
        split_ifs with hm0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          have hνm : (ν : ℝ) ≤ m :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hν))
          exact ⟨by positivity, by linarith [(div_le_one hm_pos).mpr hνm]⟩
    _ = intervalSupNorm 0 1 f * ∑ ν ∈ Finset.range (m + 1),
          Polynomial.intervalBernstein 0 1 m ν x := (Finset.mul_sum _ _ _).symm
    _ = intervalSupNorm 0 1 f := by rw [Polynomial.sum_intervalBernstein, mul_one]

/-- Single-step remainder bound $\|(I - B_m) f\|_{C([0, 1])} \le 2 \|f\|_{C([0, 1])}$ for
continuous $f$ on $[0, 1]$. -/
theorem intervalSupNorm_bernsteinRemainder_le (m : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    intervalSupNorm 0 1 (bernsteinRemainder m f) ≤ 2 * intervalSupNorm 0 1 f := by
  have hB_cont : ContinuousOn (Polynomial.intervalBernsteinApprox 0 1 m f) (Set.Icc 0 1) :=
    (contDiff_intervalBernsteinApprox_unit (n := 0) m f).continuous.continuousOn
  refine intervalSupNorm_le (mul_nonneg zero_le_two (intervalSupNorm_nonneg 0 1 f)) fun x hx ↦ ?_
  rw [bernsteinRemainder_def]
  have hB_le := (abs_le_intervalSupNorm hB_cont hx).trans
    (intervalSupNorm_intervalBernsteinApprox_unit_le m hf)
  have hf_le := abs_le_intervalSupNorm hf hx
  calc |f x - Polynomial.intervalBernsteinApprox 0 1 m f x|
      ≤ |f x| + |Polynomial.intervalBernsteinApprox 0 1 m f x| := abs_sub _ _
    _ ≤ 2 * intervalSupNorm 0 1 f := by linarith

/-- Continuity on $[0, 1]$ of every iterate `(bernsteinRemainder m)^[p] f`. -/
theorem continuousOn_iterate_bernsteinRemainder (m p : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn ((bernsteinRemainder m)^[p] f) (Set.Icc 0 1) := by
  induction p generalizing f with
  | zero => exact hf
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      exact continuousOn_bernsteinRemainder m (ih hf)

/-- Iterated remainder stability $\|(I - B_m)^p f\|_{C([0, 1])} \le 2^p \|f\|_{C([0, 1])}$ for
continuous $f$ on $[0, 1]$. -/
theorem intervalSupNorm_iterate_bernsteinRemainder_le (m p : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    intervalSupNorm 0 1 ((bernsteinRemainder m)^[p] f) ≤ (2 : ℝ) ^ p * intervalSupNorm 0 1 f := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      calc intervalSupNorm 0 1 (bernsteinRemainder m ((bernsteinRemainder m)^[p] f))
          ≤ 2 * intervalSupNorm 0 1 ((bernsteinRemainder m)^[p] f) :=
            intervalSupNorm_bernsteinRemainder_le m (continuousOn_iterate_bernsteinRemainder m p hf)
        _ ≤ 2 * ((2 : ℝ) ^ p * intervalSupNorm 0 1 f) :=
            mul_le_mul_of_nonneg_left (ih hf) zero_le_two
        _ = (2 : ℝ) ^ (p + 1) * intervalSupNorm 0 1 f := by
            rw [pow_succ']
            ring

/-! ### Base Convergence Rates on $W_1([0, 1])$ and $W_2([0, 1])$ -/

private lemma nonpos_Icc_of_nonpos_Ioo {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (h_oo : ∀ v ∈ Set.Ioo (0 : ℝ) 1, g v ≤ 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ 0 := by
  intro u hu
  let v : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * u + (1 / ((n : ℝ) + 2)) * (1 / 2)
  have hv_oo : ∀ n : ℕ, v n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [v]
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2_pos
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hv_tend : Tendsto v atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiff : v n - u = (1 / 2 - u) / ((n : ℝ) + 2) := by
      dsimp only [v]
      field_simp [hn2_pos.ne']
      ring
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hn2_pos, div_lt_iff₀ hn2_pos]
    have h1 : |1 / 2 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h3 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hv_within : Tendsto v atTop (𝓝[Set.Icc 0 1] u) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hv_tend, Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hv_oo n)⟩
  have hgv : Tendsto (g ∘ v) atTop (𝓝 (g u)) := (hg u hu).tendsto.comp hv_within
  exact le_of_tendsto hgv (Eventually.of_forall fun n ↦ h_oo (v n) (hv_oo n))

private lemma inv_ditzianTotikWeight_le_sqrt_two_sum {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 / ditzianTotikWeight 0 1 s ≤
      Real.sqrt 2 * ((Real.sqrt s)⁻¹ + (Real.sqrt (1 - s))⁻¹) := by
  have hs_pos : 0 < s := hs.1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  rw [ditzianTotikWeight_def, sub_zero, Real.sqrt_mul hs_pos.le]
  rcases le_or_gt s (1 / 2) with hle | hgt
  · have h12 : 1 / Real.sqrt (1 - s) ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr h1s_pos), ← Real.sqrt_mul zero_le_two]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hterm : 1 / (Real.sqrt s * Real.sqrt (1 - s)) ≤ Real.sqrt 2 * (Real.sqrt s)⁻¹ := by
      calc 1 / (Real.sqrt s * Real.sqrt (1 - s))
          = (1 / Real.sqrt (1 - s)) * (Real.sqrt s)⁻¹ := by ring
        _ ≤ Real.sqrt 2 * (Real.sqrt s)⁻¹ :=
            mul_le_mul_of_nonneg_right h12 (inv_nonneg.mpr (Real.sqrt_nonneg s))
    exact hterm.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.sqrt_nonneg 2))
  · have h12 : 1 / Real.sqrt s ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hs_pos), ← Real.sqrt_mul zero_le_two]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hterm : 1 / (Real.sqrt s * Real.sqrt (1 - s)) ≤ Real.sqrt 2 * (Real.sqrt (1 - s))⁻¹ := by
      calc 1 / (Real.sqrt s * Real.sqrt (1 - s))
          = (1 / Real.sqrt s) * (Real.sqrt (1 - s))⁻¹ := by ring
        _ ≤ Real.sqrt 2 * (Real.sqrt (1 - s))⁻¹ :=
            mul_le_mul_of_nonneg_right h12 (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact hterm.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.sqrt_nonneg 2))

private lemma abs_integral_inv_ditzianTotikWeight_le {x v : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    |∫ s in x..v, 1 / ditzianTotikWeight 0 1 s| ≤ 4 * |v - x| / ditzianTotikWeight 0 1 x := by
  let a : ℝ := min x v
  let b : ℝ := max x v
  have ha0 : 0 < a := lt_min hx.1 hv.1
  have hab : a ≤ b := min_le_max
  have hb1 : b < 1 := max_lt hx.2 hv.2
  have hrew : |∫ s in x..v, 1 / ditzianTotikWeight 0 1 s| =
      ∫ s in a..b, 1 / ditzianTotikWeight 0 1 s := by
    rcases le_total x v with hxv | hvx
    · dsimp only [a, b]
      rw [min_eq_left hxv, max_eq_right hxv]
      exact abs_of_nonneg (intervalIntegral.integral_nonneg hxv fun s _ ↦
        div_nonneg zero_le_one (ditzianTotikWeight_nonneg 0 1 s))
    · dsimp only [a, b]
      rw [min_eq_right hvx, max_eq_left hvx, intervalIntegral.integral_symm v x, abs_neg]
      exact abs_of_nonneg (intervalIntegral.integral_nonneg hvx fun s _ ↦
        div_nonneg zero_le_one (ditzianTotikWeight_nonneg 0 1 s))
  rw [hrew]
  let G : ℝ → ℝ := fun s ↦ 2 * Real.sqrt 2 * (Real.sqrt s - Real.sqrt (1 - s))
  let g : ℝ → ℝ := fun s ↦ Real.sqrt 2 * ((Real.sqrt s)⁻¹ + (Real.sqrt (1 - s))⁻¹)
  have hG_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt G (g s) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
    have hs1 : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_lt hs.2 hb1)
    have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs0.ne'
    have hd2 : HasDerivAt (fun t ↦ Real.sqrt (1 - t)) (-(1 / (2 * Real.sqrt (1 - s)))) s := by
      have hc := (Real.hasDerivAt_sqrt hs1.ne').comp s
        ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      exact hc.congr_deriv (by ring)
    refine ((hd1.sub hd2).const_mul (2 * Real.sqrt 2)).congr_deriv ?_
    dsimp only [g]
    have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
    have hs1s : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr hs1).ne'
    field_simp [hss, hs1s]
    ring
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact continuousOn_id.sqrt.inv₀ fun s hs ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le ha0 hs.1)).ne'
    · exact (continuousOn_const.sub continuousOn_id).sqrt.inv₀ fun s hs ↦
        (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_lt hs.2 hb1))).ne'
  have hwt_cont : ContinuousOn (fun s ↦ 1 / ditzianTotikWeight 0 1 s) (Set.Icc a b) := by
    refine continuousOn_const.div ?_ fun s hs ↦
      (ditzianTotikWeight_pos_of_mem_Ioo ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩).ne'
    exact ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).sqrt.continuousOn
  have hmono : ∫ s in a..b, 1 / ditzianTotikWeight 0 1 s ≤ G b - G a := by
    calc ∫ s in a..b, 1 / ditzianTotikWeight 0 1 s
        ≤ ∫ s in a..b, g s :=
          intervalIntegral.integral_mono_on hab (hwt_cont.intervalIntegrable_of_Icc hab)
            (hg_cont.intervalIntegrable_of_Icc hab) fun s hs ↦
              inv_ditzianTotikWeight_le_sqrt_two_sum
                ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
      _ = G b - G a := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
          (hg_cont.intervalIntegrable_of_Icc hab)
  have hba_eq : b - a = |v - x| := by
    dsimp only [a, b]
    rcases le_total x v with hxv | hvx
    · rw [min_eq_left hxv, max_eq_right hxv, abs_of_nonneg (sub_nonneg.mpr hxv)]
    · rw [min_eq_right hvx, max_eq_left hvx, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvx)]
  have hsqrt_x_le : Real.sqrt x ≤ Real.sqrt b + Real.sqrt a := by
    have hxb : x ≤ b := le_max_left x v
    exact (Real.sqrt_le_sqrt hxb).trans (le_add_of_nonneg_right (Real.sqrt_nonneg a))
  have hsqrt_1x_le : Real.sqrt (1 - x) ≤ Real.sqrt (1 - a) + Real.sqrt (1 - b) := by
    have hax : a ≤ x := min_le_left x v
    exact (Real.sqrt_le_sqrt (sub_le_sub_left hax 1)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg (1 - b)))
  have hdiff1 : Real.sqrt b - Real.sqrt a ≤ |v - x| / Real.sqrt x := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hx.1)]
    have hprod : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      nlinarith [Real.sq_sqrt (ha0.le.trans hab), Real.sq_sqrt ha0.le]
    calc (Real.sqrt b - Real.sqrt a) * Real.sqrt x
        ≤ (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) :=
          mul_le_mul_of_nonneg_left hsqrt_x_le (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
      _ = |v - x| := hprod.trans hba_eq
  have hdiff2 : Real.sqrt (1 - a) - Real.sqrt (1 - b) ≤ |v - x| / Real.sqrt (1 - x) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hx.2))]
    have hprod : (Real.sqrt (1 - a) - Real.sqrt (1 - b)) *
        (Real.sqrt (1 - a) + Real.sqrt (1 - b)) = b - a := by
      nlinarith [Real.sq_sqrt (sub_pos.mpr (lt_of_le_of_lt hab hb1)).le,
        Real.sq_sqrt (sub_pos.mpr hb1).le]
    calc (Real.sqrt (1 - a) - Real.sqrt (1 - b)) * Real.sqrt (1 - x)
        ≤ (Real.sqrt (1 - a) - Real.sqrt (1 - b)) *
            (Real.sqrt (1 - a) + Real.sqrt (1 - b)) :=
          mul_le_mul_of_nonneg_left hsqrt_1x_le
            (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_left hab 1)))
      _ = |v - x| := hprod.trans hba_eq
  have hsum_sqrt : Real.sqrt x + Real.sqrt (1 - x) ≤ Real.sqrt 2 := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_diff : 0 ≤ (Real.sqrt x - Real.sqrt (1 - x)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hx.1.le, Real.sq_sqrt (sub_pos.mpr hx.2).le]
  have hinv_sum : 1 / Real.sqrt x + 1 / Real.sqrt (1 - x) ≤
      Real.sqrt 2 / ditzianTotikWeight 0 1 x := by
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    have hs1x : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx.2)).ne'
    have hwt_eq : ditzianTotikWeight 0 1 x = Real.sqrt x * Real.sqrt (1 - x) := by
      rw [ditzianTotikWeight_def, sub_zero, Real.sqrt_mul hx.1.le]
    rw [hwt_eq, div_add_div _ _ hsx hs1x]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have hG_sub : G b - G a = 2 * Real.sqrt 2 *
      ((Real.sqrt b - Real.sqrt a) + (Real.sqrt (1 - a) - Real.sqrt (1 - b))) := by
    dsimp only [G]
    ring
  calc ∫ s in a..b, 1 / ditzianTotikWeight 0 1 s
      ≤ G b - G a := hmono
    _ ≤ 2 * Real.sqrt 2 * (|v - x| / Real.sqrt x + |v - x| / Real.sqrt (1 - x)) := by
        rw [hG_sub]
        exact mul_le_mul_of_nonneg_left (add_le_add hdiff1 hdiff2) (by positivity)
    _ = 2 * Real.sqrt 2 * |v - x| * (1 / Real.sqrt x + 1 / Real.sqrt (1 - x)) := by ring
    _ ≤ 2 * Real.sqrt 2 * |v - x| * (Real.sqrt 2 / ditzianTotikWeight 0 1 x) :=
        mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    _ = 4 * |v - x| / ditzianTotikWeight 0 1 x := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc 2 * Real.sqrt 2 * |v - x| * (Real.sqrt 2 / ditzianTotikWeight 0 1 x)
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * |v - x| / ditzianTotikWeight 0 1 x := by ring
          _ = 4 * |v - x| / ditzianTotikWeight 0 1 x := by
              rw [hsq2]
              ring

/-- Base-case convergence rate $r = 1$: for all $m \ge 1$ and $f \in W_1([0, 1])$,
$\|(I - B_m) f\|_{C([0, 1])} \le \frac{4}{\sqrt{m}} \|f\|_{W_1([0, 1])}$. -/
theorem intervalSupNorm_bernsteinRemainder_le_of_sobolev_one {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 1 f) :
    intervalSupNorm 0 1 (bernsteinRemainder m f) ≤
      4 / Real.sqrt m * ditzianTotikSobolevNorm 0 1 1 f := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrhs_nn : 0 ≤ 4 / Real.sqrt m * ditzianTotikSobolevNorm 0 1 1 f :=
    mul_nonneg (by positivity) (ditzianTotikSobolevNorm_nonneg 0 1 1 f)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact hf'.2.1
  refine intervalSupNorm_le hrhs_nn fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hrhs_nn
  by_cases hx1 : x = 1
  · subst hx1
    rw [bernsteinRemainder_at_one hm, abs_zero]
    exact hrhs_nn
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  have hwt_pos : 0 < ditzianTotikWeight 0 1 x := ditzianTotikWeight_pos_of_mem_Ioo hx_oo
  have hinc_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |f u - f x| ≤ 4 * ditzianTotikSeminorm 0 1 1 f * |u - x| / ditzianTotikWeight 0 1 x := by
    suffices hnp : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |f u - f x| - 4 * ditzianTotikSeminorm 0 1 1 f * |u - x| / ditzianTotikWeight 0 1 x ≤ 0 by
      intro u hu
      linarith [hnp u hu]
    refine nonpos_Icc_of_nonpos_Ioo ?_ fun v hv ↦ ?_
    · exact (hf_cont.sub continuousOn_const).abs.sub
        ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs).div_const _)
    · have hinc := abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hf hx_oo hv
      simp only [Nat.sub_self, iteratedDeriv_zero, pow_one] at hinc
      have hint := abs_integral_inv_ditzianTotikWeight_le hx_oo hv
      have hmul := mul_le_mul_of_nonneg_left hint (ditzianTotikSeminorm_nonneg 0 1 1 f)
      have heq : ditzianTotikSeminorm 0 1 1 f * (4 * |v - x| / ditzianTotikWeight 0 1 x) =
          4 * ditzianTotikSeminorm 0 1 1 f * |v - x| / ditzianTotikWeight 0 1 x := by ring
      linarith [hinc.trans hmul]
  have hrem_sum : bernsteinRemainder m f x =
      ∑ k : Fin (m + 1), (f x - f ((k : ℝ) / m)) * (bernsteinPolynomial ℝ m k).eval x := by
    have hpart : ∑ k : Fin (m + 1), (bernsteinPolynomial ℝ m k).eval x = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (bernsteinPolynomial ℝ m k).eval x),
        ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
    rw [bernsteinRemainder_def, intervalBernsteinApprox_unit_eq_eval,
      PaperLib.Polynomial.eval_bernsteinOperator]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpart, mul_one]
  rw [hrem_sum]
  have hsemi_le : ditzianTotikSeminorm 0 1 1 f ≤ ditzianTotikSobolevNorm 0 1 1 f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  calc |∑ k : Fin (m + 1), (f x - f ((k : ℝ) / m)) * (bernsteinPolynomial ℝ m k).eval x|
      ≤ ∑ k : Fin (m + 1), |(f x - f ((k : ℝ) / m)) * (bernsteinPolynomial ℝ m k).eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (m + 1),
          (4 * ditzianTotikSeminorm 0 1 1 f / ditzianTotikWeight 0 1 x) *
            (|x - (k : ℝ) / m| * (bernsteinPolynomial ℝ m k).eval x) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_cc : (k : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := (bernstein.z k).property
        have hb_nn : 0 ≤ (bernsteinPolynomial ℝ m k).eval x :=
          Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2
        rw [abs_mul, abs_of_nonneg hb_nn, abs_sub_comm (f x)]
        have hk_inc := hinc_Icc ((k : ℝ) / m) hk_cc
        rw [abs_sub_comm ((k : ℝ) / m) x] at hk_inc
        have hrew_k : 4 * ditzianTotikSeminorm 0 1 1 f * |x - (k : ℝ) / m| /
            ditzianTotikWeight 0 1 x =
            (4 * ditzianTotikSeminorm 0 1 1 f / ditzianTotikWeight 0 1 x) *
              |x - (k : ℝ) / m| := by ring
        rw [← mul_assoc, ← hrew_k]
        exact mul_le_mul_of_nonneg_right hk_inc hb_nn
    _ = (4 * ditzianTotikSeminorm 0 1 1 f / ditzianTotikWeight 0 1 x) *
          ∑ k : Fin (m + 1), |x - (k : ℝ) / m| * (bernsteinPolynomial ℝ m k).eval x :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * ditzianTotikSeminorm 0 1 1 f / ditzianTotikWeight 0 1 x) *
          Real.sqrt (x * (1 - x) / m) :=
        mul_le_mul_of_nonneg_left
          (PaperLib.Polynomial.sum_abs_sub_mul_bernsteinPolynomial_le (Nat.ne_of_gt hm) hx)
          (div_nonneg (mul_nonneg (by norm_num) (ditzianTotikSeminorm_nonneg 0 1 1 f))
            hwt_pos.le)
    _ = 4 / Real.sqrt m * ditzianTotikSeminorm 0 1 1 f := by
        have hsqrt_eq : Real.sqrt (x * (1 - x) / m) = ditzianTotikWeight 0 1 x / Real.sqrt m := by
          rw [Real.sqrt_div (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)), ditzianTotikWeight_def,
            sub_zero]
        rw [hsqrt_eq]
        field_simp [hwt_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
    _ ≤ 4 / Real.sqrt m * ditzianTotikSobolevNorm 0 1 1 f :=
        mul_le_mul_of_nonneg_left hsemi_le (by positivity)

/-- Base-case convergence rate $r = 2$: for all $m \ge 1$ and $f \in W_2([0, 1])$,
$\|(I - B_m) f\|_{C([0, 1])} \le \frac{1}{(\sqrt{m})^2} \|f\|_{W_2([0, 1])}$. -/
theorem intervalSupNorm_bernsteinRemainder_le_of_sobolev_two {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 2 f) :
    intervalSupNorm 0 1 (bernsteinRemainder m f) ≤
      1 / (Real.sqrt m) ^ 2 * ditzianTotikSobolevNorm 0 1 2 f := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrhs_nn : 0 ≤ 1 / (Real.sqrt m) ^ 2 * ditzianTotikSobolevNorm 0 1 2 f :=
    mul_nonneg (by positivity) (ditzianTotikSobolevNorm_nonneg 0 1 2 f)
  have hf_orig := hf
  rw [inDitzianTotikSobolev_def] at hf
  rcases hf with ⟨_, hf_cont, hf_cd1, _⟩
  have hf_cd1' : ContDiffOn ℝ 1 f (Set.Ioo 0 1) := hf_cd1
  refine intervalSupNorm_le hrhs_nn fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hrhs_nn
  by_cases hx1 : x = 1
  · subst hx1
    rw [bernsteinRemainder_at_one hm, abs_zero]
    exact hrhs_nn
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  have hx_prod_pos : 0 < x * (1 - x) := mul_pos hx_oo.1 (sub_pos.mpr hx_oo.2)
  have htay_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |f u - f x - deriv f x * (u - x)| ≤
        (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * (u - x) ^ 2 := by
    suffices hnp : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |f u - f x - deriv f x * (u - x)| -
          (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * (u - x) ^ 2 ≤ 0 by
      intro u hu
      linarith [hnp u hu]
    refine nonpos_Icc_of_nonpos_Ioo ?_ fun v hv ↦ ?_
    · exact ((hf_cont.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).abs.sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    · have hψ_cont : ContinuousOn (fun s ↦ 1 / ditzianTotikWeight 0 1 s ^ 2) (Set.Ioo 0 1) := by
        refine continuousOn_const.div ?_ fun s hs ↦
          pow_ne_zero 2 (ditzianTotikWeight_pos_of_mem_Ioo hs).ne'
        exact (((continuous_id.sub continuous_const).mul
          (continuous_const.sub continuous_id)).sqrt.pow 2).continuousOn
      have hmaj := abs_sub_deriv_le_taylorIntegralRem hx_oo hv hf_cd1' hψ_cont
        (fun s _ ↦ div_nonneg zero_le_one (pow_nonneg (ditzianTotikWeight_nonneg 0 1 s) 2))
        fun t ht ↦ by
          have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
            Set.Icc_subset_Ioo (lt_min hx_oo.1 hv.1) (max_lt hx_oo.2 hv.2) ht
          have hinc :=
            abs_iteratedDeriv_sub_le_integral_of_inDitzianTotikSobolev hf_orig hx_oo ht_oo
          have h21 : (2 : ℕ) - 1 = 1 := rfl
          rw [h21, iteratedDeriv_one] at hinc
          exact hinc
      have hrem := taylorIntegralRem_inv_weight_sq_le hx_oo hv
      have hmul := mul_le_mul_of_nonneg_left hrem (ditzianTotikSeminorm_nonneg 0 1 2 f)
      have heq : ditzianTotikSeminorm 0 1 2 f * ((v - x) ^ 2 / (x * (1 - x))) =
          (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * (v - x) ^ 2 := by ring
      linarith [hmaj.trans hmul]
  let g_rem : ℝ → ℝ := fun u ↦ f u - f x - deriv f x * (u - x)
  have hrem_eq : bernsteinRemainder m f x = -Polynomial.intervalBernsteinApprox 0 1 m g_rem x := by
    have hf_split : f = fun u ↦ g_rem u + (deriv f x * u + (f x - deriv f x * x)) := by
      ext u
      dsimp only [g_rem]
      ring
    conv_lhs => rw [hf_split]
    rw [bernsteinRemainder_add, bernsteinRemainder_affine hm, add_zero, bernsteinRemainder_def]
    have hg_x : g_rem x = 0 := by
      dsimp only [g_rem]
      ring
    rw [hg_x, zero_sub]
  rw [hrem_eq, abs_neg]
  have hdom : Polynomial.intervalBernsteinApprox 0 1 m (fun u ↦ |g_rem u|) x ≤
      (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * bernsteinCentralMoment m 2 x := by
    have hdiff_nn : 0 ≤ Polynomial.intervalBernsteinApprox 0 1 m
        (fun u ↦ (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * (u - x) ^ 2 - |g_rem u|) x :=
      intervalBernsteinApprox_unit_nonneg (fun u hu ↦ sub_nonneg.mpr (htay_Icc u hu)) hx
    have hlin : Polynomial.intervalBernsteinApprox 0 1 m
          (fun u ↦ (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * (u - x) ^ 2 - |g_rem u|) x =
        (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * bernsteinCentralMoment m 2 x -
          Polynomial.intervalBernsteinApprox 0 1 m (fun u ↦ |g_rem u|) x := by
      rw [intervalBernsteinApprox_unit_eq_eval, intervalBernsteinApprox_unit_eq_eval,
        bernsteinCentralMoment_def, PaperLib.Polynomial.eval_bernsteinOperator,
        PaperLib.Polynomial.eval_bernsteinOperator,
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          ((ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * ((j : ℝ) / m - x) ^ 2 -
            |g_rem ((j : ℝ) / m)|) * (bernsteinPolynomial ℝ m j).eval x),
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          |g_rem ((j : ℝ) / m)| * (bernsteinPolynomial ℝ m j).eval x)]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linarith
  have hsemi_le : ditzianTotikSeminorm 0 1 2 f ≤ ditzianTotikSobolevNorm 0 1 2 f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  calc |Polynomial.intervalBernsteinApprox 0 1 m g_rem x|
      ≤ Polynomial.intervalBernsteinApprox 0 1 m (fun u ↦ |g_rem u|) x :=
        abs_intervalBernsteinApprox_unit_le m g_rem hx
    _ ≤ (ditzianTotikSeminorm 0 1 2 f / (x * (1 - x))) * bernsteinCentralMoment m 2 x := hdom
    _ = 1 / (Real.sqrt m) ^ 2 * ditzianTotikSeminorm 0 1 2 f := by
        rw [bernsteinCentralMoment_two hm, Real.sq_sqrt hm_pos.le]
        field_simp [hx_prod_pos.ne', hm_pos.ne']
    _ ≤ 1 / (Real.sqrt m) ^ 2 * ditzianTotikSobolevNorm 0 1 2 f :=
        mul_le_mul_of_nonneg_left hsemi_le (by positivity)

end Approximation
