module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Higher-Derivative van der Corput Exponential Sum Bounds

This module proves the Graham--Kolesnik higher-derivative van der Corput exponential sum bounds in
`CircleMethod` with an explicit absolute constant $C = 28$ uniform across all derivative orders
$q \ge 0$:

- **Higher-derivative van der Corput bound quantity** (`CircleMethod.vdcRhs`,
  `CircleMethod.vdcRhs_def`, `CircleMethod.vdcRhs_zero_left`, `CircleMethod.vdcRhs_one_left`,
  `CircleMethod.vdcRhs_nonneg`, `CircleMethod.one_le_vdcRhs`): for $Q = 2^q$,
  $$V_q(N; \alpha, \lambda) = N (\alpha^2 \lambda)^{\frac{1}{4Q - 2}}
    + N^{1 - \frac{1}{2Q}} \alpha^{\frac{1}{2Q}}
    + N^{\left(\frac{Q - 1}{Q}\right)^2} \lambda^{-\frac{1}{2Q}}.$$
- **Uniform higher-derivative van der Corput theorems**
  (`CircleMethod.norm_sum_Ioc_stdExp_le_vanDerCorput_of_Ioo`,
  `CircleMethod.norm_sum_Ioc_stdExp_le_vanDerCorput`,
  `CircleMethod.norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput`,
  `CircleMethod.exists_const_norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput`): for any $C^{q+2}$ phase
  $f$ on $[M, M + L]$ ($L \le N$) satisfying $\lambda \le |f^{(q+2)}(t)| \le \alpha \lambda$ on
  $(M, M + L)$ with $\lambda > 0$ and $\alpha \ge 1$, the exponential sum
  $\sum_{n = M + 1}^{M + L} \mathrm{e}(f(n))$ has modulus at most $28 \, V_q(N; \alpha, \lambda)$.
- **Quadratic, cubic, and constant-phase witnesses**
  (`CircleMethod.norm_sum_Ioc_stdExp_quadratic_le`, `CircleMethod.norm_sum_Ioc_stdExp_cubic_le`,
  `CircleMethod.not_pos_le_abs_iteratedDeriv_const_on_Ioo`,
  `CircleMethod.norm_sum_Ioc_two_mul_stdExp_const`).

## Main declarations

- `CircleMethod.vdcRhs`, `CircleMethod.vdcRhs_def`, `CircleMethod.vdcRhs_zero_left`,
  `CircleMethod.vdcRhs_one_left`, `CircleMethod.vdcRhs_nonneg`, `CircleMethod.one_le_vdcRhs`:
  three-term higher-derivative van der Corput bound quantity and algebraic API.
- `CircleMethod.norm_sum_Ioc_stdExp_le_vanDerCorput_of_Ioo`,
  `CircleMethod.norm_sum_Ioc_stdExp_le_vanDerCorput`: higher-derivative van der Corput bounds on
  $(M, M + L]$ under interior or closed-interval derivative bounds.
- `CircleMethod.norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput`,
  `CircleMethod.exists_const_norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput`: dyadic $(N, 2N]$
  specialization and uniform absolute-constant formulation.
- `CircleMethod.norm_sum_Ioc_stdExp_quadratic_le`, `CircleMethod.norm_sum_Ioc_stdExp_cubic_le`,
  `CircleMethod.not_pos_le_abs_iteratedDeriv_const_on_Ioo`,
  `CircleMethod.norm_sum_Ioc_two_mul_stdExp_const`: quadratic ($q = 0$) and cubic ($q = 1$)
  specializations and constant-phase non-applicability witnesses.

## References

* Jean-Marc Deshouillers, Mehdi Hassani, Mohammad Nasiri-Zare, *On a question of Luca and
  Schinzel over Segal-Piatetski-Shapiro sequences*, arXiv:2104.11701 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Higher-derivative van der Corput bound quantity -/

section VdcRhs

/-- Three-term Graham--Kolesnik higher-derivative van der Corput bound quantity
$$V_q(N; \alpha, \lambda) = N (\alpha^2 \lambda)^{\frac{1}{4Q - 2}}
  + N^{1 - \frac{1}{2Q}} \alpha^{\frac{1}{2Q}}
  + N^{\left(\frac{Q - 1}{Q}\right)^2} \lambda^{-\frac{1}{2Q}}$$
with $Q = 2^q$. -/
noncomputable def vdcRhs (q N : ℕ) (α lam : ℝ) : ℝ :=
  (N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * (2 : ℝ) ^ q - 2)) +
    (N : ℝ) ^ (1 - 1 / (2 * (2 : ℝ) ^ q)) * α ^ (1 / (2 * (2 : ℝ) ^ q)) +
    (N : ℝ) ^ ((((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q) ^ 2) * lam ^ (-1 / (2 * (2 : ℝ) ^ q))

/-- Definitional equality for `CircleMethod.vdcRhs`. -/
theorem vdcRhs_def (q N : ℕ) (α lam : ℝ) :
    vdcRhs q N α lam =
      (N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * (2 : ℝ) ^ q - 2)) +
        (N : ℝ) ^ (1 - 1 / (2 * (2 : ℝ) ^ q)) * α ^ (1 / (2 * (2 : ℝ) ^ q)) +
        (N : ℝ) ^ ((((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q) ^ 2) * lam ^ (-1 / (2 * (2 : ℝ) ^ q)) := by
  rfl

/-- Evaluation of `CircleMethod.vdcRhs` at $q = 0$ ($Q = 1$). -/
@[simp, grind =]
theorem vdcRhs_zero_left (N : ℕ) (α lam : ℝ) :
    vdcRhs 0 N α lam =
      (N : ℝ) * (α ^ 2 * lam) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ)) := by
  rw [vdcRhs_def]
  norm_num

/-- Evaluation of `CircleMethod.vdcRhs` at $q = 1$ ($Q = 2$). -/
@[simp, grind =]
theorem vdcRhs_one_left (N : ℕ) (α lam : ℝ) :
    vdcRhs 1 N α lam =
      (N : ℝ) * (α ^ 2 * lam) ^ (1 / 6 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) * α ^ (1 / 4 : ℝ) +
        (N : ℝ) ^ (1 / 4 : ℝ) * lam ^ (-(1 / 4 : ℝ)) := by
  rw [vdcRhs_def]
  norm_num

/-- Nonnegativity of `CircleMethod.vdcRhs` for $\alpha \ge 0$ and $\lambda \ge 0$. -/
theorem vdcRhs_nonneg {q N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) :
    0 ≤ vdcRhs q N α lam := by
  rw [vdcRhs_def]
  positivity

/-- Lower bound $1 \le V_q(N; \alpha, \lambda)$ whenever $N \ge 1$, $\alpha \ge 1$, and
$\lambda > 0$. -/
theorem one_le_vdcRhs {q N : ℕ} {α lam : ℝ} (hN : 1 ≤ N) (hα : 1 ≤ α) (hlam : 0 < lam) :
    1 ≤ vdcRhs q N α lam := by
  rw [vdcRhs_def]
  have hQ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hexp1 : 0 ≤ 1 - 1 / (2 * (2 : ℝ) ^ q) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hmid : 1 ≤ (N : ℝ) ^ (1 - 1 / (2 * (2 : ℝ) ^ q)) * α ^ (1 / (2 * (2 : ℝ) ^ q)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hN1 hexp1)
      (Real.one_le_rpow hα (by positivity))
  have ht1 : 0 ≤ (N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * (2 : ℝ) ^ q - 2)) := by positivity
  have ht3 : 0 ≤ (N : ℝ) ^ ((((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q) ^ 2) *
      lam ^ (-1 / (2 * (2 : ℝ) ^ q)) := by positivity
  linarith

end VdcRhs

/-! ### Interior regularity and base case $q = 0$ -/

section HigherDerivProof

private lemma norm_sum_Ioc_peel_two {M L : ℕ} (hL : 3 ≤ L) (φ : ℕ → ℝ) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (φ n)‖ ≤
      2 + ‖∑ n ∈ Finset.Ioc (M + 1) (M + 1 + (L - 2)), stdExp (φ n)‖ := by
  have hset : Finset.Ioc M (M + L) =
      insert (M + 1) (insert (M + L) (Finset.Ioc (M + 1) (M + 1 + (L - 2)))) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have h1 := norm_add_le (stdExp (φ (M + 1)))
    (stdExp (φ (M + L)) + ∑ n ∈ Finset.Ioc (M + 1) (M + 1 + (L - 2)), stdExp (φ n))
  have h2 := norm_add_le (stdExp (φ (M + L)))
    (∑ n ∈ Finset.Ioc (M + 1) (M + 1 + (L - 2)), stdExp (φ n))
  rw [norm_stdExp] at h1 h2
  linarith

private lemma continuousOn_iteratedDeriv_Ioo {a b : ℝ} {k m : ℕ} {f : ℝ → ℝ} (hmk : m ≤ k)
    (hcd : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) f (Set.Icc a b)) :
    ContinuousOn (iteratedDeriv m f) (Set.Ioo a b) :=
  ((hcd.mono Set.Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin
    (by exact_mod_cast hmk) isOpen_Ioo.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm

private lemma differentiableOn_iteratedDeriv_Ioo {a b : ℝ} {k m : ℕ} {f : ℝ → ℝ} (hmk : m < k)
    (hcd : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) f (Set.Icc a b)) :
    DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioo a b) :=
  ((hcd.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin
    (by exact_mod_cast hmk) isOpen_Ioo.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨
      (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hlt0 : f x < 0 := by
      by_contra! hge0
      have hgt0 : 0 < f x := lt_of_le_of_ne hge0 (hne x hx).symm
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rw [abs_of_neg hlt0] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hgt0 : 0 < f x := by
      by_contra! hle0
      have hlt0 : f x < 0 := lt_of_le_of_ne hle0 (hne x hx)
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rwa [abs_of_pos hgt0] at hb

private lemma exists_second_deriv_eq_second_diff_of_Ioo {M L m : ℕ} {f : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 2) (M + L - 2))
    (hcd : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ),
      (f ((m + 2 : ℕ) : ℝ) - f ((m + 1 : ℕ) : ℝ)) -
        (f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)) = iteratedDeriv 2 f c := by
  rw [Finset.mem_Ico] at hm
  set U : Set ℝ := Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ)
  have hcd_at : ∀ x ∈ U, ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) f x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hm_lt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hm_lo : (M : ℝ) < (m : ℝ) := by exact_mod_cast (show M < m by omega)
  have hm2_hi : ((m + 1 : ℕ) : ℝ) + 1 < ((M + L : ℕ) : ℝ) := by
    exact_mod_cast (show m + 2 < M + L by omega)
  have hh_cont : ContinuousOn (fun t ↦ f (t + 1) - f t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcd.continuousOn.comp (f := fun t : ℝ ↦ t + 1)
      (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩).sub
      (hcd.continuousOn.mono (Set.Icc_subset_Icc hm_lo.le (by linarith)))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ f (x + 1) - f x) (deriv f (t + 1) - deriv f t) t := fun t ht ↦ by
    have ht0 : t ∈ U := ⟨lt_trans hm_lo ht.1, by linarith [ht.2]⟩
    have ht1 : t + 1 ∈ U := ⟨by linarith [ht0.1], by linarith [ht.2]⟩
    exact ((((hcd_at (t + 1) ht1).differentiableAt (by decide)).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (((hcd_at t ht0).differentiableAt (by decide)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f (x + 1) - f x)
    (fun t ↦ deriv f (t + 1) - deriv f t) hm_lt1 hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ U := fun y hy ↦
    ⟨by linarith [hξ.1, hy.1], by linarith [hξ.2, hy.2]⟩
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (iteratedDeriv 1 f)
    (by linarith : ξ < ξ + 1) ((continuousOn_iteratedDeriv_Ioo (by decide) hcd).mono hξ_sub)
    ((differentiableOn_iteratedDeriv_Ioo (by decide) hcd).mono
      (Set.Ioo_subset_Icc_self.trans hξ_sub))
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [iteratedDeriv_one] at hslope2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hslope2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  linarith

private lemma kusmin_zone_partition_bound {M₁ M₂ : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 θ : ℝ}
    (hMN : M₁ + 2 < M₂) (hlam2 : 0 < lam2) (hθ_pos : 0 < θ) (hθ_quarter : θ ≤ 1 / 4)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hmono_pair : ∀ n₁ ∈ Finset.Ico (M₁ + 1) M₂, ∀ n₂ ∈ Finset.Ico (M₁ + 1) M₂,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2) :
    ∃ Kcard : ℕ, (Kcard : ℝ) ≤ ((M₂ - M₁ : ℕ) : ℝ) * U2 + 3 ∧
      ‖∑ n ∈ Finset.Ico (M₁ + 1) M₂, stdExp (φ n)‖ ≤
        (Kcard : ℝ) * ((2 * θ / lam2 + 1) + (1 + 1 / θ)) := by
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hM_mem : M₁ + 1 ∈ Finset.Ico (M₁ + 1) M₂ := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hN_mem : M₂ - 1 ∈ Finset.Ico (M₁ + 1) M₂ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hU2_pos : 0 < U2 := by
    have h := hmono_pair (M₁ + 1) hM_mem (M₁ + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (by omega)
    rw [show M₁ + 2 - (M₁ + 1) = 1 by omega, Nat.cast_one, one_mul, one_mul] at h
    linarith
  set k₀ : ℤ := ⌊Δ (M₁ + 1)⌋
  set k₁ : ℤ := ⌊Δ (M₂ - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M₁ + 1) M₂, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M₁ + 1) hM_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (M₂ - 1) hN_mem (by omega)).1
    have hd1 : (0 : ℝ) ≤ ((n - (M₁ + 1) : ℕ) : ℝ) * lam2 := by positivity
    have hd2 : (0 : ℝ) ≤ ((M₂ - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le _).trans (by linarith),
      (by linarith : Δ n ≤ Δ (M₂ - 1)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (M₂ - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by exact_mod_cast (hk_range _ hM_mem).1.trans (hk_range _ hM_mem).2
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M₁ + 1) M₂).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M₁ + 1) M₂).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro a _; rw [Finset.disjoint_biUnion_right]; intro b _
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge a (b + 1) with hlt | hge
    · linarith [hnB.2.2, hnG.2.1, show (a : ℝ) ≤ b by exact_mod_cast Int.le_of_lt_add_one hlt]
    · linarith [hnB.2.1, hnG.2.2, show (b : ℝ) + 1 ≤ a by exact_mod_cast hge]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦ by
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · linarith [hna.2.2, hnb.2.1, hθ_quarter, show (a : ℝ) + 1 ≤ b by exact_mod_cast hlt]
    · linarith [hna.2.1, hnb.2.2, hθ_quarter, show (b : ℝ) + 1 ≤ a by exact_mod_cast hgt]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦ by
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · linarith [hna.2.2, hnb.2.1, hθ_pos, show (a : ℝ) + 1 ≤ b by exact_mod_cast hlt]
    · linarith [hna.2.1, hnb.2.2, hθ_pos, show (b : ℝ) + 1 ≤ a by exact_mod_cast hgt]
  have hpart : Finset.Ico (M₁ + 1) M₂ = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, by rintro (⟨_, _, hn, _⟩ | ⟨_, _, hn, _⟩) <;> exact hn⟩
    obtain ⟨hlo, hhi⟩ := hk_range n hn
    set m : ℤ := ⌊Δ n⌋
    have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
    have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
    have hm_k₀ : k₀ ≤ m := Int.le_floor.mpr hlo
    have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
    by_cases hleft : Δ n ≤ (m : ℝ) + θ
    · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
    · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
      · have hm1_k₁ : m + 1 ≤ k₁ := by
          by_contra! hgt
          linarith [hθ_quarter, show (k₁ : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast hgt]
        exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
          ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne; set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne; have hv_mem := Finset.max'_mem (Bset k) hne
      have hsub : Bset k ⊆ Finset.Icc u v := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have huv : u ≤ v := Finset.min'_le _ _ hv_mem
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      linarith [(le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2] :
        ((v - u : ℕ) : ℝ) * lam2 ≤ 2 * θ)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M₁ + 1) M₂, ∀ n₂ ∈ Finset.Ico (M₁ + 1) M₂,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      linarith [(hmono_pair n₁ hn₁ n₂ hn₂ hle).1,
        show (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 by positivity]
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_mem := Finset.min'_mem (Gopen k) hne; have hv_mem := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hv_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
      have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico (M₁ + 1) M₂ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
      rw [hG_eq]
      refine norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_) (Or.inl ?_)
      · rw [Finset.mem_Ico] at hn
        have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hn_bd.1.le, hn_bd.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
        rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  refine ⟨Ks.card, ?_, ?_⟩
  · have hdiff := (hmono_pair (M₁ + 1) hM_mem (M₂ - 1) hN_mem (by omega)).2
    have hlen : ((M₂ - 1 - (M₁ + 1) : ℕ) : ℝ) ≤ ((M₂ - M₁ : ℕ) : ℝ) := by
      exact_mod_cast (show M₂ - 1 - (M₁ + 1) ≤ M₂ - M₁ by omega)
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    have hk0_gt : Δ (M₁ + 1) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (M₂ - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (M₂ - 1))]
    rw [hcard_eq]; push_cast; nlinarith
  · rw [hpart, Finset.sum_union hdisj_BG, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
    have hB : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤ (Ks.card : ℝ) * (2 * θ / lam2 + 1) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦
        ((norm_sum_le _ _).trans_eq (by simp)).trans (hB_card k hk))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hG : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ (Ks.card : ℝ) * (1 + 1 / θ) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ hG_sum k hk)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith [norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
      (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))]

private lemma norm_sum_stdExp_inc_second_deriv {M₁ M₂ : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M₁ + 2 < M₂) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M₁ + 1) (M₂ - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M₁ + 1) (M₂ - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (φ n)‖ ≤
      9 * ((M₂ - M₁ : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt lam2 by positivity]
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_diff : ∀ (d n₁ : ℕ), M₁ + 1 ≤ n₁ → n₁ + d < M₂ →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂
      obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico (M₁ + 1) (M₂ - 1) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← Nat.add_assoc]; push_cast
      exact ⟨by linarith [hstep_lo _ hmem], by linarith [hstep_hi _ hmem]⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M₁ + 1) M₂, ∀ n₂ ∈ Finset.Ico (M₁ + 1) M₂,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem : M₁ + 1 ∈ Finset.Ico (M₁ + 1) (M₂ - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo (M₁ + 1) hmem, hstep_hi (M₁ + 1) hmem]
  have hsqrt_lt_one : Real.sqrt lam2 < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hsqrt_pos.le
    rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  obtain ⟨Kcard, hKcard_le, hIco_norm⟩ :=
    kusmin_zone_partition_bound hMN hlam2 hθ_pos hθ_quarter hΔ_def hmono_pair
  have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
    rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul]
    exact (mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le).trans_eq
      (Real.mul_self_sqrt hlam2.le)
  have hfactor : (2 * θ / lam2 + 1) + (1 + 1 / θ) ≤ 9 / Real.sqrt lam2 := by
    have h6 : (6 : ℝ) ≤ 6 / Real.sqrt lam2 := by
      rw [show 6 / Real.sqrt lam2 = 6 * (1 / Real.sqrt lam2) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 1 / Real.sqrt lam2 + 2 / Real.sqrt lam2 + 6 / Real.sqrt lam2 =
      9 / Real.sqrt lam2 by ring]
  rw [show Finset.Ioc M₁ M₂ = insert M₂ (Finset.Ico (M₁ + 1) M₂) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have htri := norm_add_le (stdExp (φ M₂)) (∑ n ∈ Finset.Ico (M₁ + 1) M₂, stdExp (φ n))
  rw [norm_stdExp] at htri
  have hK1 := mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg Kcard)
  have hK2 := mul_le_mul_of_nonneg_right hKcard_le (by positivity : 0 ≤ 9 / Real.sqrt lam2)
  linarith [hone_le_inv_sqrt, show (((M₂ - M₁ : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) +
    1 / Real.sqrt lam2 = 9 * ((M₂ - M₁ : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2
    by ring]

private lemma norm_sum_Ioc_stdExp_le_vanDerCorput_zero {M N L : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hLN : L ≤ N) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv 2 f t| ∧ |iteratedDeriv 2 f t| ≤ α * lam) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖ ≤ 28 * vdcRhs 0 N α lam := by
  by_cases hN0 : N = 0
  · subst hN0
    have hL0 : L = 0 := Nat.eq_zero_of_le_zero hLN
    subst hL0
    rw [add_zero, Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (vdcRhs_nonneg (by linarith) hlam.le)
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hR_ge1 : 1 ≤ vdcRhs 0 N α lam := one_le_vdcRhs hN1 hα hlam
  by_cases hL4 : L ≤ 4
  · calc ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖
        ≤ (L : ℝ) := (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
      _ ≤ 4 := by exact_mod_cast hL4
      _ ≤ 28 * vdcRhs 0 N α lam := by linarith
  push Not at hL4
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hrpow_t1 : (α ^ 2 * lam) ^ (1 / 2 : ℝ) = α * Real.sqrt lam := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq (by linarith)]
  have hrpow_t3 : lam ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam := by
    rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, one_div]
  by_cases hU_big : Real.sqrt lam ≤ α * lam
  · have h1 : 1 ≤ α * Real.sqrt lam := by
      have := (one_le_div hsqrt_pos).mpr hU_big
      rwa [show α * lam / Real.sqrt lam = α * (lam / Real.sqrt lam) by ring,
        Real.div_sqrt] at this
    calc ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖
        ≤ (L : ℝ) := (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
      _ ≤ (N : ℝ) := by exact_mod_cast hLN
      _ ≤ (N : ℝ) * (α * Real.sqrt lam) := le_mul_of_one_le_right (Nat.cast_nonneg N) h1
      _ = (N : ℝ) * (α ^ 2 * lam) ^ (1 / 2 : ℝ) := by rw [hrpow_t1]
      _ ≤ 28 * vdcRhs 0 N α lam := by
          rw [vdcRhs_zero_left]
          nlinarith [show 0 ≤ (N : ℝ) * (α ^ 2 * lam) ^ (1 / 2 : ℝ) by positivity,
            show 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) by positivity,
            show 0 ≤ lam ^ (-(1 / 2 : ℝ)) by positivity]
  push Not at hU_big
  have hpeel := norm_sum_Ioc_peel_two (M := M) (L := L) (by omega) (fun n ↦ f n)
  set M₁ : ℕ := M + 1
  set M₂ : ℕ := M + 1 + (L - 2)
  have hM₁₂ : M₁ + 2 < M₂ := by dsimp [M₁, M₂]; omega
  have hIco_eq : Finset.Ico (M₁ + 1) (M₂ - 1) = Finset.Ico (M + 2) (M + L - 2) := by
    ext m; simp only [Finset.mem_Ico]; dsimp [M₁, M₂]; omega
  have hlt_ML : (M : ℝ) < ((M + L : ℕ) : ℝ) := by exact_mod_cast (show M < M + L by omega)
  have hsign := const_sign_of_continuousOn_Ioo hlt_ML hlam
    (continuousOn_iteratedDeriv_Ioo le_rfl hcd) hderiv
  have hS'_le : ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (f n)‖ ≤
      9 * ((M₂ - M₁ : ℕ) : ℝ) * (α * lam) / Real.sqrt lam + 28 / Real.sqrt lam := by
    rcases hsign with hpos | hneg
    · exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ f n)
        (Δ := fun n ↦ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) hM₁₂ hlam hU_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff_of_Ioo (hIco_eq ▸ hm) hcd
          rw [heq]; exact (hpos c hc).1)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff_of_Ioo (hIco_eq ▸ hm) hcd
          rw [heq]; exact (hpos c hc).2)
    · rw [show ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (f n)‖ =
          ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (-f n)‖ by
        rw [← norm_star, star_sum]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (f n)]
      exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ -f n)
        (Δ := fun n ↦ (-f ((n + 1 : ℕ) : ℝ)) - (-f (n : ℝ))) hM₁₂ hlam hU_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff_of_Ioo (hIco_eq ▸ hm) hcd
          linarith [(hneg c hc).2])
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff_of_Ioo (hIco_eq ▸ hm) hcd
          linarith [(hneg c hc).1])
  have hlen : ((M₂ - M₁ : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show M₂ - M₁ ≤ N by dsimp [M₁, M₂]; omega)
  have ht1 : 9 * ((M₂ - M₁ : ℕ) : ℝ) * (α * lam) / Real.sqrt lam ≤
      9 * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / 2 : ℝ)) := by
    rw [hrpow_t1, show 9 * ((M₂ - M₁ : ℕ) : ℝ) * (α * lam) / Real.sqrt lam =
        9 * ((M₂ - M₁ : ℕ) : ℝ) * (α * (lam / Real.sqrt lam)) by ring, Real.div_sqrt,
      show 9 * ((N : ℝ) * (α * Real.sqrt lam)) = 9 * (N : ℝ) * (α * Real.sqrt lam) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num)) (by positivity)
  have ht2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num))
      (Real.one_le_rpow hα (by norm_num))
  have ht3 : 28 / Real.sqrt lam = 28 * lam ^ (-(1 / 2 : ℝ)) := by rw [hrpow_t3]; ring
  rw [vdcRhs_zero_left]
  linarith [hpeel, hS'_le, ht1, ht2, ht3,
    show 0 ≤ (N : ℝ) * (α ^ 2 * lam) ^ (1 / 2 : ℝ) by positivity,
    show 0 ≤ lam ^ (-(1 / 2 : ℝ)) by positivity]

/-! ### Inductive step $q \to q + 1$: differencing, power sums, and shift balancing -/

private lemma contDiffOn_and_deriv_shift_sub {q M L L' h : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hL : L = L' + 2) (hh1 : 1 ≤ h) (hhL' : h < L')
    (hcd : ContDiffOn ℝ ((q + 3 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (q + 3) f t| ∧ |iteratedDeriv (q + 3) f t| ≤ α * lam) :
    ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun t ↦ f (t + h) - f t)
        (Set.Icc ((M + 1 : ℕ) : ℝ) ((M + 1 + (L' - h) : ℕ) : ℝ)) ∧
      ∀ t ∈ Set.Ioo ((M + 1 : ℕ) : ℝ) ((M + 1 + (L' - h) : ℕ) : ℝ),
        (h : ℝ) * lam ≤ |iteratedDeriv (q + 2) (fun z ↦ f (z + h) - f z) t| ∧
          |iteratedDeriv (q + 2) (fun z ↦ f (z + h) - f z) t| ≤ α * ((h : ℝ) * lam) := by
  set U : Set ℝ := Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ)
  have hcd_at2 : ∀ x ∈ U, ContDiffAt ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f x := fun x hx ↦
    (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast Nat.le_succ (q + 2))
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
  have hsub_seg : ∀ t ∈ Set.Icc ((M + 1 : ℕ) : ℝ) ((M + 1 + (L' - h) : ℕ) : ℝ),
      Set.Icc t (t + h) ⊆ U := fun t ht y hy ↦ by
    have hlo : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self M
    have hhi : ((M + 1 + (L' - h) : ℕ) : ℝ) + h < ((M + L : ℕ) : ℝ) := by
      exact_mod_cast (show M + 1 + (L' - h) + h < M + L by omega)
    exact ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hy.2]⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htU : t ∈ U := hsub_seg t ht ⟨le_rfl, by linarith⟩
    have hthU : t + h ∈ U := hsub_seg t ht ⟨by linarith, le_rfl⟩
    have hshift : ContDiffAt ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun z : ℝ ↦ f (z + h)) t :=
      (hcd_at2 (t + h) hthU).comp t (contDiff_id.add contDiff_const).contDiffAt
    exact (hshift.sub (hcd_at2 t htU)).contDiffWithinAt
  · have ht_Icc : t ∈ Set.Icc ((M + 1 : ℕ) : ℝ) ((M + 1 + (L' - h) : ℕ) : ℝ) := ⟨ht.1.le, ht.2.le⟩
    have htU : t ∈ U := hsub_seg t ht_Icc ⟨le_rfl, by linarith⟩
    have hthU : t + h ∈ U := hsub_seg t ht_Icc ⟨by linarith, le_rfl⟩
    have hshift : ContDiffAt ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun z : ℝ ↦ f (z + h)) t :=
      (hcd_at2 (t + h) hthU).comp t (contDiff_id.add contDiff_const).contDiffAt
    have hdiff_eq : iteratedDeriv (q + 2) (fun z ↦ f (z + h) - f z) t =
        iteratedDeriv (q + 2) f (t + h) - iteratedDeriv (q + 2) f t := by
      rw [iteratedDeriv_fun_sub hshift (hcd_at2 t htU), iteratedDeriv_comp_add_const]
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv (q + 2) f)
      (by linarith : t < t + h)
      ((continuousOn_iteratedDeriv_Ioo (Nat.le_succ (q + 2)) hcd).mono (hsub_seg t ht_Icc))
      ((differentiableOn_iteratedDeriv_Ioo (Nat.lt_succ_self (q + 2)) hcd).mono
        (Set.Ioo_subset_Icc_self.trans (hsub_seg t ht_Icc)))
    have hξU : ξ ∈ U := hsub_seg t ht_Icc ⟨hξ.1.le, hξ.2.le⟩
    have hd_succ : iteratedDeriv (q + 3) f ξ = deriv (iteratedDeriv (q + 2) f) ξ := by
      rw [show q + 3 = (q + 2) + 1 from rfl, iteratedDeriv_succ]
    have hmvt : iteratedDeriv (q + 2) f (t + h) - iteratedDeriv (q + 2) f t =
        (h : ℝ) * iteratedDeriv (q + 3) f ξ := by
      rw [show t + (h : ℝ) - t = (h : ℝ) by ring, eq_div_iff hh_pos.ne'] at hslope
      rw [hd_succ]; linarith
    obtain ⟨hlo, hhi⟩ := hderiv ξ hξU
    rw [hdiff_eq, hmvt, abs_mul, abs_of_pos hh_pos]
    exact ⟨mul_le_mul_of_nonneg_left hlo hh_pos.le,
      (mul_le_mul_of_nonneg_left hhi hh_pos.le).trans_eq (by ring)⟩

private lemma sum_Ico_rpow_pos_le {H : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ ρ ≤ (H : ℝ) * (H : ℝ) ^ ρ := by
  calc ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ ρ
      ≤ ∑ _h ∈ Finset.Ico 1 H, (H : ℝ) ^ ρ := Finset.sum_le_sum fun h hh ↦ by
        rw [Finset.mem_Ico] at hh
        exact Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast hh.2.le) hρ
    _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) ^ ρ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (H : ℝ) * (H : ℝ) ^ ρ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)

private lemma sum_Ico_rpow_neg_le {H : ℕ} {σ : ℝ} (hH : 1 ≤ H) (hσ0 : 0 < σ)
    (hσ_half : σ ≤ 1 / 2) :
    ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-σ) ≤ 2 * (H : ℝ) ^ (1 - σ) := by
  by_cases hH1 : H = 1
  · subst hH1; simp
  have hH2 : 2 ≤ H := by omega
  have hstep : ∀ h : ℕ, 2 ≤ h →
      (h : ℝ) ^ (-σ) ≤ 2 * ((h : ℝ) ^ (1 - σ) - ((h - 1 : ℕ) : ℝ) ^ (1 - σ)) := fun h hh2 ↦ by
    set a : ℝ := ((h - 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < h - 1 by omega)
    have hab : a < (h : ℝ) := by dsimp [a]; exact_mod_cast (show h - 1 < h by omega)
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - σ)) (Set.Icc a (h : ℝ)) :=
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')
    have hderiv : ∀ x ∈ Set.Ioo a (h : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans ha_pos hx.1
      simpa [show 1 - σ - 1 = -σ by ring] using
        Real.hasDerivAt_rpow_const (x := x) (p := 1 - σ) (Or.inl hx_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - σ))
      (fun x : ℝ ↦ (1 - σ) * x ^ (-σ)) hab hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans ha_pos hξ.1
    have hdiff_eq : (h : ℝ) ^ (1 - σ) - a ^ (1 - σ) = (1 - σ) * ξ ^ (-σ) := by
      rw [show (h : ℝ) - a = 1 by dsimp [a]; rw [Nat.cast_sub (by omega)]; push_cast; ring,
        div_one] at hslope
      exact hslope.symm
    have hξ_ge : (h : ℝ) ^ (-σ) ≤ ξ ^ (-σ) := by
      rw [Real.rpow_neg (Nat.cast_nonneg h), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos σ) (Real.rpow_le_rpow hξ_pos.le hξ.2.le hσ0.le)
    have hhalf : (1 / 2 : ℝ) * (h : ℝ) ^ (-σ) ≤ (1 - σ) * ξ ^ (-σ) :=
      mul_le_mul (by linarith) hξ_ge (by positivity) (by linarith)
    linarith
  have htele : ∀ K : ℕ, 2 ≤ K →
      ∑ h ∈ Finset.Ico 2 K, ((h : ℝ) ^ (1 - σ) - ((h - 1 : ℕ) : ℝ) ^ (1 - σ)) =
        ((K - 1 : ℕ) : ℝ) ^ (1 - σ) - 1 := by
    intro K hK; induction K with
    | zero => omega
    | succ r ih =>
      by_cases hr2 : r = 1
      · subst hr2; simp
      · rw [show Finset.Ico 2 (r + 1) = insert r (Finset.Ico 2 r) by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]
        ring
  rw [show Finset.Ico 1 H = insert 1 (Finset.Ico 2 H) by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  have hsum2 : ∑ h ∈ Finset.Ico 2 H, (h : ℝ) ^ (-σ) ≤
      2 * (((H - 1 : ℕ) : ℝ) ^ (1 - σ) - 1) :=
    (Finset.sum_le_sum fun h hh ↦ hstep h (Finset.mem_Ico.mp hh).1).trans_eq
      (by rw [← Finset.mul_sum, htele H hH2])
  have hle_H : ((H - 1 : ℕ) : ℝ) ^ (1 - σ) ≤ (H : ℝ) ^ (1 - σ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le H 1) (by linarith)
  linarith

private lemma weyl_inner_term_le {q M N L L' H h : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hL : L = L' + 2) (hH_pos : (0 : ℝ) < H) (hh : h ∈ Finset.Ico 1 H)
    (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((q + 3 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (q + 3) f t| ∧ |iteratedDeriv (q + 3) f t| ≤ α * lam)
    (ih : ∀ {M₀ N₀ L₀ : ℕ} {g : ℝ → ℝ} {lam₀ α₀ : ℝ},
      L₀ ≤ N₀ → 0 < lam₀ → 1 ≤ α₀ →
      ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) g (Set.Icc (M₀ : ℝ) ((M₀ + L₀ : ℕ) : ℝ)) →
      (∀ t ∈ Set.Ioo (M₀ : ℝ) ((M₀ + L₀ : ℕ) : ℝ),
        lam₀ ≤ |iteratedDeriv (q + 2) g t| ∧ |iteratedDeriv (q + 2) g t| ≤ α₀ * lam₀) →
      ‖∑ n ∈ Finset.Ioc M₀ (M₀ + L₀), stdExp (g n)‖ ≤ 28 * vdcRhs q N₀ α₀ lam₀)
    (hL'_le_N : L' ≤ N) :
    let Q : ℝ := (2 : ℝ) ^ (q + 1)
    (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
      stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f m))).re ≤
      28 * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * (h : ℝ) ^ (1 / (2 * Q - 2)) +
        (N : ℝ) ^ (1 - 1 / Q) * α ^ (1 / Q) +
        (N : ℝ) ^ ((1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (h : ℝ) ^ (-1 / Q)) := by
  intro Q
  set Q₀ : ℝ := (2 : ℝ) ^ q
  have hQ_eq : Q = 2 * Q₀ := by dsimp [Q, Q₀]; rw [pow_succ, mul_comm]
  rw [Finset.mem_Ico] at hh
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
  have hw_nn : 0 ≤ 1 - (h : ℝ) / H :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hh.2.le) hH_pos.le)
  have hw_le1 : 1 - (h : ℝ) / H ≤ 1 := sub_le_self _ (by positivity)
  have hre_le : (∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
        stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f m))).re ≤
      ‖∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
        stdExp (f ((m + h : ℕ) : ℝ) - f m)‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_stdExp, ← stdExp_add, sub_eq_add_neg]
  have hnorm_ih : ‖∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
        stdExp (f ((m + h : ℕ) : ℝ) - f m)‖ ≤
      28 * vdcRhs q N α ((h : ℝ) * lam) := by
    by_cases hhL' : h < L'
    · obtain ⟨hcd_g, hderiv_g⟩ := contDiffOn_and_deriv_shift_sub hL hh.1 hhL' hcd hderiv
      rw [show M + 1 + L' - h = (M + 1) + (L' - h) by omega]
      refine (ih (g := fun t ↦ f (t + h) - f t) (by omega : L' - h ≤ N)
        (mul_pos hh_pos hlam) hα hcd_g hderiv_g).trans_eq' ?_
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.cast_add]
    · rw [show Finset.Ioc (M + 1) (M + 1 + L' - h) = ∅ by
        ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega,
        Finset.sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) (vdcRhs_nonneg (by linarith) (by positivity))
  have hvdc_rewrite : vdcRhs q N α ((h : ℝ) * lam) =
      (N : ℝ) * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * (h : ℝ) ^ (1 / (2 * Q - 2)) +
        (N : ℝ) ^ (1 - 1 / Q) * α ^ (1 / Q) +
        (N : ℝ) ^ ((1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (h : ℝ) ^ (-1 / Q) := by
    rw [vdcRhs_def]
    change (N : ℝ) * (α ^ 2 * ((h : ℝ) * lam)) ^ (1 / (4 * Q₀ - 2)) +
        (N : ℝ) ^ (1 - 1 / (2 * Q₀)) * α ^ (1 / (2 * Q₀)) +
        (N : ℝ) ^ (((Q₀ - 1) / Q₀) ^ 2) * ((h : ℝ) * lam) ^ (-1 / (2 * Q₀)) = _
    have he1 : 4 * Q₀ - 2 = 2 * Q - 2 := by rw [hQ_eq]; ring
    have he2 : 2 * Q₀ = Q := hQ_eq.symm
    have he3 : (Q₀ - 1) / Q₀ = 1 - 2 / Q := by
      rw [hQ_eq]; field_simp [show Q₀ ≠ 0 by positivity]
    rw [he1, he2, he3, show α ^ 2 * ((h : ℝ) * lam) = (α ^ 2 * lam) * (h : ℝ) by ring,
      Real.mul_rpow (by positivity) hh_pos.le, Real.mul_rpow hh_pos.le hlam.le]
    ring
  calc (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
          stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f m))).re
      ≤ (1 - (h : ℝ) / H) * (28 * vdcRhs q N α ((h : ℝ) * lam)) :=
        mul_le_mul_of_nonneg_left (hre_le.trans hnorm_ih) hw_nn
    _ ≤ 1 * (28 * vdcRhs q N α ((h : ℝ) * lam)) :=
        mul_le_mul_of_nonneg_right hw_le1
          (mul_nonneg (by norm_num) (vdcRhs_nonneg (by linarith) (by positivity)))
    _ = _ := by rw [one_mul, hvdc_rewrite]

private lemma weyl_step_sq_le {q M N L L' H : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hN1 : 1 ≤ N) (hLN : L ≤ N) (hL : L = L' + 2) (hH1 : 1 ≤ H) (hHN : H ≤ N)
    (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((q + 3 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (q + 3) f t| ∧ |iteratedDeriv (q + 3) f t| ≤ α * lam)
    (ih : ∀ {M₀ N₀ L₀ : ℕ} {g : ℝ → ℝ} {lam₀ α₀ : ℝ},
      L₀ ≤ N₀ → 0 < lam₀ → 1 ≤ α₀ →
      ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) g (Set.Icc (M₀ : ℝ) ((M₀ + L₀ : ℕ) : ℝ)) →
      (∀ t ∈ Set.Ioo (M₀ : ℝ) ((M₀ + L₀ : ℕ) : ℝ),
        lam₀ ≤ |iteratedDeriv (q + 2) g t| ∧ |iteratedDeriv (q + 2) g t| ≤ α₀ * lam₀) →
      ‖∑ n ∈ Finset.Ioc M₀ (M₀ + L₀), stdExp (g n)‖ ≤ 28 * vdcRhs q N₀ α₀ lam₀) :
    let Q : ℝ := (2 : ℝ) ^ (q + 1)
    ‖∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L'), stdExp (f m)‖ ^ 2 ≤
      2 * ((N : ℝ) ^ 2 * (H : ℝ)⁻¹) +
        4 * 28 * ((N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) *
          (H : ℝ) ^ (1 / (2 * Q - 2))) +
        4 * 28 * ((N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q)) +
        8 * 28 * ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (H : ℝ) ^ (-1 / Q)) := by
  intro Q
  have hQ_ge2 : 2 ≤ Q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    dsimp [Q]; rw [pow_succ]; linarith
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hL'_le_N : L' ≤ N := by omega
  have hwvdc := norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := M + 1) (M₂ := M + 1 + L')
    (ξ := fun m ↦ stdExp (f m)) hH1
  rw [Nat.add_sub_cancel_left] at hwvdc
  have hLH_le : ((L' : ℝ) + H) / H ≤ 2 * (N : ℝ) / H :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show L' + H ≤ 2 * N by omega)) hH_pos.le
  have hdiag : ((L' : ℝ) + H) / H * ∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L'), ‖stdExp (f m)‖ ^ 2 ≤
      2 * ((N : ℝ) ^ 2 * (H : ℝ)⁻¹) := by
    rw [show ∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L'), ‖stdExp (f m)‖ ^ 2 = (L' : ℝ) by
      simp [Nat.card_Ioc]]
    exact (mul_le_mul hLH_le (Nat.cast_le (α := ℝ).mpr hL'_le_N) (Nat.cast_nonneg L')
      (by positivity)).trans_eq (by ring)
  have hsum_pos := sum_Ico_rpow_pos_le (H := H) (ρ := 1 / (2 * Q - 2))
    (div_nonneg zero_le_one (by linarith))
  have hsum_one : ∑ _h ∈ Finset.Ico 1 H, (1 : ℝ) ≤ (H : ℝ) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_le H 1
  have hsum_neg : ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-1 / Q) ≤ 2 * (H : ℝ) ^ (1 - 1 / Q) := by
    simpa [neg_div] using sum_Ico_rpow_neg_le hH1 (div_pos one_pos (by linarith))
      (one_div_le_one_div_of_le two_pos hQ_ge2)
  set A1 : ℝ := (N : ℝ) * (α ^ 2 * lam) ^ (1 / (2 * Q - 2))
  set A2 : ℝ := (N : ℝ) ^ (1 - 1 / Q) * α ^ (1 / Q)
  set A3 : ℝ := (N : ℝ) ^ ((1 - 2 / Q) ^ 2) * lam ^ (-1 / Q)
  have hsum_all : ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
          stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f m))).re ≤
      28 * (A1 * ((H : ℝ) * (H : ℝ) ^ (1 / (2 * Q - 2))) + A2 * (H : ℝ) +
        A3 * (2 * (H : ℝ) ^ (1 - 1 / Q))) := by
    calc _ ≤ ∑ h ∈ Finset.Ico 1 H, 28 * (A1 * (h : ℝ) ^ (1 / (2 * Q - 2)) + A2 * 1 +
              A3 * (h : ℝ) ^ (-1 / Q)) :=
            Finset.sum_le_sum fun h hh ↦
              (weyl_inner_term_le hL hH_pos hh hlam hα hcd hderiv ih hL'_le_N).trans_eq
                (by dsimp [A1, A2, A3]; ring)
      _ = 28 * (A1 * (∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (1 / (2 * Q - 2))) +
            A2 * (∑ _h ∈ Finset.Ico 1 H, (1 : ℝ)) +
            A3 * (∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-1 / Q))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hsum_pos (by positivity))
            (mul_le_mul_of_nonneg_left hsum_one (by positivity)))
          (mul_le_mul_of_nonneg_left hsum_neg (by positivity))) (by norm_num)
  have h2LH_le : 2 * ((L' : ℝ) + H) / H ≤ 4 * (N : ℝ) / H :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast (show 2 * (L' + H) ≤ 4 * N by omega)) hH_pos.le
  have hoff : (2 * ((L' : ℝ) + H) / H) *
        ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
          stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f m))).re ≤
      (4 * (N : ℝ) / H) *
        (28 * (A1 * ((H : ℝ) * (H : ℝ) ^ (1 / (2 * Q - 2))) + A2 * (H : ℝ) +
          A3 * (2 * (H : ℝ) ^ (1 - 1 / Q)))) := by
    by_cases hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc (M + 1) (M + 1 + L' - h),
          stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f m))).re
    · exact mul_le_mul h2LH_le hsum_all hsum_nn (by positivity)
    · push Not at hsum_nn
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_nn.le).trans (by positivity)
  have hN_A2 : (N : ℝ) ^ (2 - 1 / Q) = (N : ℝ) * (N : ℝ) ^ (1 - 1 / Q) := by
    conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hN_A3 : (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) = (N : ℝ) * (N : ℝ) ^ ((1 - 2 / Q) ^ 2) := by
    conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]
  have hH_A3 : (H : ℝ) ^ (-1 / Q) = (H : ℝ) ^ (1 - 1 / Q) / (H : ℝ) := by
    conv_rhs => rhs; rw [← Real.rpow_one (H : ℝ)]
    rw [← Real.rpow_sub hH_pos]; congr 1; ring
  have halg : (4 * (N : ℝ) / H) *
        (28 * (A1 * ((H : ℝ) * (H : ℝ) ^ (1 / (2 * Q - 2))) + A2 * (H : ℝ) +
          A3 * (2 * (H : ℝ) ^ (1 - 1 / Q)))) =
      4 * 28 * ((N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) *
        (H : ℝ) ^ (1 / (2 * Q - 2))) +
        4 * 28 * ((N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q)) +
        8 * 28 * ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (H : ℝ) ^ (-1 / Q)) := by
    rw [hN_A2, hN_A3, hH_A3]; dsimp [A1, A2, A3]
    field_simp [hH_pos.ne']; ring
  rw [halg] at hoff
  linarith [hwvdc, hdiag, hoff]

private lemma sq_le_twenty_six_mul_add_sq {R₁ R₂ R₃ S' : ℝ}
    (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (h3 : 0 ≤ R₃)
    (hsq : S' ^ 2 ≤ 676 * (R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2)) :
    S' ^ 2 ≤ (26 * (R₁ + R₂ + R₃)) ^ 2 := by
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]

private lemma tb_tc_at_x₂_le {N : ℕ} {Q α lam : ℝ}
    (hN1 : 1 ≤ N) (hQ : 2 ≤ Q) (hlam : 0 < lam) (hα : 1 ≤ α) :
    let x₂ : ℝ := (N : ℝ) ^ (-(8 * (Q - 1) ^ 2 / (Q * (3 * Q - 2)))) *
      α ^ (-(2 * Q / (3 * Q - 2))) * lam⁻¹
    (N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * x₂ ^ (1 / (2 * Q - 2)) ≤
        (N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q) ∧
      (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * x₂ ^ (-1 / Q) ≤
        (N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q) := by
  intro x₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hα_pos : 0 < α := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hQ1_pos : 0 < Q - 1 := by linarith
  have h3Q_pos : 0 < 3 * Q - 2 := by linarith
  set pN : ℝ := -(8 * (Q - 1) ^ 2 / (Q * (3 * Q - 2)))
  set pα : ℝ := -(2 * Q / (3 * Q - 2))
  have hx₂_rpow : ∀ r : ℝ, x₂ ^ r = ((N : ℝ) ^ (pN * r) * α ^ (pα * r)) * lam ^ (-r) := fun r ↦ by
    dsimp [x₂]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hα_pos.le _))
        (inv_nonneg.mpr hlam.le),
      Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hα_pos.le _),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hα_pos.le,
      ← Real.rpow_neg_one lam, ← Real.rpow_mul hlam.le, neg_one_mul]
  have hdom_le : (N : ℝ) ^ ((6 * Q ^ 2 - 8 * Q + 4) / (Q * (3 * Q - 2))) * α ^ (2 / (3 * Q - 2)) ≤
      (N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q) := by
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_)
      (Real.rpow_le_rpow_of_exponent_le hα ?_) (by positivity) (by positivity)
    · rw [show 2 - 1 / Q = (2 * Q - 1) / Q by field_simp [hQ_pos.ne'],
        div_le_div_iff₀ (mul_pos hQ_pos h3Q_pos) hQ_pos]
      nlinarith
    · rw [div_le_div_iff₀ h3Q_pos hQ_pos]; linarith
  refine ⟨?_, ?_⟩
  · rw [hx₂_rpow (1 / (2 * Q - 2)), Real.mul_rpow (sq_nonneg α) hlam.le,
      ← Real.rpow_natCast α 2, ← Real.rpow_mul hα_pos.le, ← Real.rpow_natCast (N : ℝ) 2,
      show (N : ℝ) ^ ((2 : ℕ) : ℝ) *
          (α ^ ((2 : ℕ) * (1 / (2 * Q - 2))) * lam ^ (1 / (2 * Q - 2))) *
          (((N : ℝ) ^ (pN * (1 / (2 * Q - 2))) * α ^ (pα * (1 / (2 * Q - 2)))) *
            lam ^ (-(1 / (2 * Q - 2)))) =
        ((N : ℝ) ^ ((2 : ℕ) : ℝ) * (N : ℝ) ^ (pN * (1 / (2 * Q - 2)))) *
          (α ^ ((2 : ℕ) * (1 / (2 * Q - 2))) * α ^ (pα * (1 / (2 * Q - 2)))) *
          (lam ^ (1 / (2 * Q - 2)) * lam ^ (-(1 / (2 * Q - 2)))) by ring,
      ← Real.rpow_add hN_pos, ← Real.rpow_add hα_pos, ← Real.rpow_add hlam,
      add_neg_cancel, Real.rpow_zero, mul_one]
    refine hdom_le.trans_eq' ?_
    set D : ℝ := 3 * Q - 2
    set D₁ : ℝ := Q - 1
    have hQne : Q ≠ 0 := hQ_pos.ne'
    have hDne : D ≠ 0 := h3Q_pos.ne'
    have hD₁ne : D₁ ≠ 0 := hQ1_pos.ne'
    congr 1
    · congr 1; dsimp [pN]
      rw [show 2 * Q - 2 = 2 * D₁ by dsimp [D₁]; ring, show Q - 1 = D₁ from rfl,
        show 3 * Q - 2 = D from rfl]
      field_simp; dsimp [D, D₁]; ring
    · congr 1; dsimp [pα]
      rw [show 2 * Q - 2 = 2 * D₁ by dsimp [D₁]; ring, show 3 * Q - 2 = D from rfl]
      field_simp; dsimp [D, D₁]; ring
  · rw [hx₂_rpow (-1 / Q),
      show (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) *
          (((N : ℝ) ^ (pN * (-1 / Q)) * α ^ (pα * (-1 / Q))) * lam ^ (-(-1 / Q))) =
        ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * (N : ℝ) ^ (pN * (-1 / Q))) *
          α ^ (pα * (-1 / Q)) * (lam ^ (-1 / Q) * lam ^ (-(-1 / Q))) by ring,
      ← Real.rpow_add hN_pos, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]
    refine hdom_le.trans_eq' ?_
    set D : ℝ := 3 * Q - 2
    set D₁ : ℝ := Q - 1
    have hQne : Q ≠ 0 := hQ_pos.ne'
    have hDne : D ≠ 0 := h3Q_pos.ne'
    congr 1
    · congr 1; dsimp [pN]
      rw [show Q - 1 = D₁ from rfl, show 3 * Q - 2 = D from rfl]
      field_simp; dsimp [D, D₁]; ring
    · congr 1; dsimp [pα]
      rw [show 3 * Q - 2 = D from rfl]
      field_simp

private lemma balance_mid_or_large_sq_le {N : ℕ} {Q α lam x₁ x₂ R₁ R₂ R₃ S' : ℝ}
    (hN1 : 1 ≤ N) (hQ : 2 ≤ Q) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hx₁_pos : 0 < x₁) (hx₂_pos : 0 < x₂) (hx_ge1 : 1 ≤ max x₁ x₂)
    (hR₂_sq : R₂ ^ 2 = (N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q))
    (hR₃_sq : R₃ ^ 2 = (N : ℝ) ^ (2 * ((Q - 1) / Q) ^ 2) * lam ^ (-1 / Q))
    (hTA_x₁ : (N : ℝ) ^ 2 * x₁⁻¹ = R₁ ^ 2)
    (hTB_x₁ : (N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * x₁ ^ (1 / (2 * Q - 2)) = R₁ ^ 2)
    (hTB_x₂ : (N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * x₂ ^ (1 / (2 * Q - 2)) ≤ R₂ ^ 2)
    (hTC_x₂ : (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * x₂ ^ (-1 / Q) ≤ R₂ ^ 2)
    (hH_bound : ∀ H : ℕ, 1 ≤ H → H ≤ N →
      S' ^ 2 ≤
        2 * ((N : ℝ) ^ 2 * (H : ℝ)⁻¹) +
          4 * 28 * ((N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) *
            (H : ℝ) ^ (1 / (2 * Q - 2))) +
          4 * 28 * ((N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q)) +
          8 * 28 * ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (H : ℝ) ^ (-1 / Q))) :
    S' ^ 2 ≤ 676 * (R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hQ_pos : 0 < Q := by linarith
  have h2Q2_pos : 0 < 2 * Q - 2 := by linarith
  set T_A : ℝ → ℝ := fun x ↦ (N : ℝ) ^ 2 * x⁻¹
  set T_B : ℝ → ℝ := fun x ↦
    (N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * x ^ (1 / (2 * Q - 2))
  set T_C : ℝ → ℝ := fun x ↦
    (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * x ^ (-1 / Q)
  set xstar : ℝ := max x₁ x₂
  have hxstar_pos : 0 < xstar := lt_of_lt_of_le hx₁_pos (le_max_left _ _)
  have hTA_anti : ∀ {u v : ℝ}, 0 < u → u ≤ v → T_A v ≤ T_A u := fun hu huv ↦
    mul_le_mul_of_nonneg_left (inv_anti₀ hu huv) (sq_nonneg _)
  have hTB_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → T_B u ≤ T_B v := fun hu huv ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv (by positivity)) (by positivity)
  have hTC_anti : ∀ {u v : ℝ}, 0 < u → u ≤ v → T_C v ≤ T_C u := fun hu huv ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show -1 / Q = -(1 / Q) by ring, Real.rpow_neg (lt_of_lt_of_le hu huv).le,
      Real.rpow_neg hu.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_le_rpow hu.le huv (by positivity))
  by_cases hx_le_N : xstar ≤ N
  · set H : ℕ := ⌊xstar⌋₊
    have hH1 : 1 ≤ H := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ xstar by simpa using hx_ge1)
    have hHN : H ≤ N := Nat.floor_le_of_le hx_le_N
    have hH_le_x : (H : ℝ) ≤ xstar := Nat.floor_le hxstar_pos.le
    have hhalf_le_H : xstar / 2 ≤ (H : ℝ) := by
      have hH_ge1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH1
      linarith [Nat.lt_floor_add_one xstar]
    have hTA_H : T_A H ≤ 2 * R₁ ^ 2 :=
      (hTA_anti (by positivity) hhalf_le_H).trans
        ((by dsimp [T_A]; ring : T_A (xstar / 2) = 2 * T_A xstar).trans_le
          ((mul_le_mul_of_nonneg_left (hTA_anti hx₁_pos (le_max_left _ _)) zero_le_two).trans_eq
            (by rw [show T_A x₁ = R₁ ^ 2 from hTA_x₁])))
    have hTB_H : T_B H ≤ R₁ ^ 2 + R₂ ^ 2 := by
      have h1 : T_B H ≤ T_B xstar := hTB_mono (Nat.cast_nonneg H) hH_le_x
      rcases le_total x₂ x₁ with hle | hle
      · rw [show xstar = x₁ from max_eq_left hle, show T_B x₁ = R₁ ^ 2 from hTB_x₁] at h1
        linarith [sq_nonneg R₂]
      · rw [show xstar = x₂ from max_eq_right hle] at h1
        linarith [h1.trans hTB_x₂, sq_nonneg R₁]
    have hTC_H : T_C H ≤ 2 * R₂ ^ 2 := by
      have h2_pow : (2 : ℝ) ^ (1 / Q) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ (by linarith) hQ_pos.le)
      have hhalf_TC : T_C (xstar / 2) ≤ 2 * T_C xstar := by
        dsimp [T_C]
        rw [show xstar / 2 = xstar * (2 : ℝ)⁻¹ by ring,
          Real.mul_rpow hxstar_pos.le (by norm_num),
          ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two,
          show (-1 : ℝ) * (-1 / Q) = 1 / Q by ring,
          show (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) *
            (xstar ^ (-1 / Q) * (2 : ℝ) ^ (1 / Q)) =
            (2 : ℝ) ^ (1 / Q) *
              ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * xstar ^ (-1 / Q)) by ring]
        exact mul_le_mul_of_nonneg_right h2_pow (by positivity)
      exact (hTC_anti (by positivity) hhalf_le_H).trans
        (hhalf_TC.trans ((mul_le_mul_of_nonneg_left
          (hTC_anti hx₂_pos (le_max_right _ _)) zero_le_two).trans
          (mul_le_mul_of_nonneg_left hTC_x₂ zero_le_two)))
    have hmain' : S' ^ 2 ≤ 2 * T_A H + 4 * 28 * T_B H + 4 * 28 * R₂ ^ 2 + 8 * 28 * T_C H := by
      simpa only [T_A, T_B, T_C, hR₂_sq.symm] using hH_bound H hH1 hHN
    linarith [sq_nonneg R₁, sq_nonneg R₂, sq_nonneg R₃]
  · push Not at hx_le_N
    have hTA_N : T_A N ≤ R₂ ^ 2 := by
      have hN_eq : T_A N = (N : ℝ) := by dsimp [T_A]; field_simp [hN_pos.ne']
      rw [hN_eq, hR₂_sq]
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) * 1 := by rw [Real.rpow_one, mul_one]
        _ ≤ (N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN_ge1
            (by have : 1 / Q ≤ 1 := div_le_one_of_le₀ (by linarith) hQ_pos.le; linarith))
            (Real.one_le_rpow hα (by positivity)) zero_le_one (by positivity)
    have hTB_N : T_B N ≤ R₁ ^ 2 + R₂ ^ 2 := by
      rcases le_total x₂ x₁ with hle | hle
      · rw [show xstar = x₁ from max_eq_left hle] at hx_le_N
        linarith [(hTB_mono hN_pos.le hx_le_N.le).trans_eq hTB_x₁, sq_nonneg R₂]
      · rw [show xstar = x₂ from max_eq_right hle] at hx_le_N
        linarith [(hTB_mono hN_pos.le hx_le_N.le).trans hTB_x₂, sq_nonneg R₁]
    have hTC_N : T_C N ≤ R₃ ^ 2 := by
      dsimp [T_C]; rw [hR₃_sq,
        show (N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (N : ℝ) ^ (-1 / Q) =
          ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * (N : ℝ) ^ (-1 / Q)) * lam ^ (-1 / Q) by ring,
        ← Real.rpow_add hN_pos]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_) (by positivity)
      have hdiff : 2 * ((Q - 1) / Q) ^ 2 - (1 + (1 - 2 / Q) ^ 2 + -1 / Q) = (Q - 2) / Q ^ 2 := by
        field_simp [hQ_pos.ne']; ring
      linarith [div_nonneg (by linarith : 0 ≤ Q - 2) (sq_nonneg Q)]
    have hmain' : S' ^ 2 ≤ 2 * T_A N + 4 * 28 * T_B N + 4 * 28 * R₂ ^ 2 + 8 * 28 * T_C N := by
      simpa only [T_A, T_B, T_C, hR₂_sq.symm] using hH_bound N hN1 le_rfl
    linarith [sq_nonneg R₁, sq_nonneg R₂, sq_nonneg R₃]

private lemma balance_sq_le {N : ℕ} {Q α lam S S' : ℝ}
    (hN1 : 1 ≤ N) (hQ : 2 ≤ Q) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hS_triv : S ≤ N) (hS_peel : S ≤ 2 + S')
    (hH_bound : ∀ H : ℕ, 1 ≤ H → H ≤ N →
      S' ^ 2 ≤
        2 * ((N : ℝ) ^ 2 * (H : ℝ)⁻¹) +
          4 * 28 * ((N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) *
            (H : ℝ) ^ (1 / (2 * Q - 2))) +
          4 * 28 * ((N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q)) +
          8 * 28 * ((N : ℝ) ^ (1 + (1 - 2 / Q) ^ 2) * lam ^ (-1 / Q) * (H : ℝ) ^ (-1 / Q))) :
    S ≤ 28 * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * Q - 2)) +
      (N : ℝ) ^ (1 - 1 / (2 * Q)) * α ^ (1 / (2 * Q)) +
      (N : ℝ) ^ (((Q - 1) / Q) ^ 2) * lam ^ (-1 / (2 * Q))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hα_pos : 0 < α := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hQ1_pos : 0 < Q - 1 := by linarith
  have h2Q1_pos : 0 < 2 * Q - 1 := by linarith
  have h4Q2_pos : 0 < 4 * Q - 2 := by linarith
  have hμ_pos : 0 < α ^ 2 * lam := by positivity
  set R₁ : ℝ := (N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * Q - 2))
  set R₂ : ℝ := (N : ℝ) ^ (1 - 1 / (2 * Q)) * α ^ (1 / (2 * Q))
  set R₃ : ℝ := (N : ℝ) ^ (((Q - 1) / Q) ^ 2) * lam ^ (-1 / (2 * Q))
  have hR₁_nn : 0 ≤ R₁ := by positivity
  have hR₂_ge1 : 1 ≤ R₂ :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hN_ge1 (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))))
      (Real.one_le_rpow hα (by positivity))
  have hR₂_nn : 0 ≤ R₂ := zero_le_one.trans hR₂_ge1
  have hR₃_nn : 0 ≤ R₃ := by positivity
  have hR_ge1 : 1 ≤ R₁ + R₂ + R₃ := by linarith
  have hR₁_sq : R₁ ^ 2 = (N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 1)) := by
    dsimp [R₁]; rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hμ_pos.le]
    congr 2; push_cast
    rw [show 4 * Q - 2 = 2 * (2 * Q - 1) by ring]; field_simp [h2Q1_pos.ne']
  have hR₂_sq : R₂ ^ 2 = (N : ℝ) ^ (2 - 1 / Q) * α ^ (1 / Q) := by
    dsimp [R₂]; rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα_pos.le]
    congr 1
    · congr 1; push_cast; field_simp [hQ_pos.ne']
    · congr 1; push_cast; field_simp [hQ_pos.ne']
  have hR₃_sq : R₃ ^ 2 = (N : ℝ) ^ (2 * ((Q - 1) / Q) ^ 2) * lam ^ (-1 / Q) := by
    dsimp [R₃]; rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; field_simp [hQ_pos.ne']
  set x₁ : ℝ := (α ^ 2 * lam) ^ (-(1 / (2 * Q - 1)))
  set x₂ : ℝ := (N : ℝ) ^ (-(8 * (Q - 1) ^ 2 / (Q * (3 * Q - 2)))) *
    α ^ (-(2 * Q / (3 * Q - 2))) * lam⁻¹
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₂_pos : 0 < x₂ := by positivity
  have hTA_x₁ : (N : ℝ) ^ 2 * x₁⁻¹ = R₁ ^ 2 := by
    dsimp [x₁]; rw [← Real.rpow_neg hμ_pos.le, neg_neg, hR₁_sq]
  have hTB_x₁ :
      (N : ℝ) ^ 2 * (α ^ 2 * lam) ^ (1 / (2 * Q - 2)) * x₁ ^ (1 / (2 * Q - 2)) = R₁ ^ 2 := by
    dsimp [x₁]; rw [← Real.rpow_mul hμ_pos.le, mul_assoc, ← Real.rpow_add hμ_pos, hR₁_sq]
    congr 2; rw [show 2 * Q - 2 = 2 * (Q - 1) by ring]; field_simp [hQ1_pos.ne', h2Q1_pos.ne']; ring
  obtain ⟨hTB_x₂_raw, hTC_x₂_raw⟩ := tb_tc_at_x₂_le hN1 hQ hlam hα
  by_cases hx_lt1 : max x₁ x₂ < 1
  · have hx₁_lt1 : x₁ < 1 := (le_max_left x₁ x₂).trans_lt hx_lt1
    have hμ_ge1 : 1 ≤ α ^ 2 * lam := by
      by_contra! hlt
      have : 1 ≤ x₁ := by
        dsimp [x₁]; rw [Real.rpow_neg hμ_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hμ_pos _)).mpr
          (Real.rpow_le_one hμ_pos.le hlt.le (by positivity))
      linarith
    have hN_le_R₁ : (N : ℝ) ≤ R₁ :=
      le_mul_of_one_le_right hN_pos.le (Real.one_le_rpow hμ_ge1 (by positivity))
    exact hS_triv.trans (hN_le_R₁.trans (by linarith))
  push Not at hx_lt1
  have hsq676 := balance_mid_or_large_sq_le hN1 hQ hlam hα hx₁_pos hx₂_pos hx_lt1 hR₂_sq hR₃_sq
    hTA_x₁ hTB_x₁ (hTB_x₂_raw.trans_eq hR₂_sq.symm) (hTC_x₂_raw.trans_eq hR₂_sq.symm) hH_bound
  have hsq26 := sq_le_twenty_six_mul_add_sq hR₁_nn hR₂_nn hR₃_nn hsq676
  have hS'_le : S' ≤ 26 * (R₁ + R₂ + R₃) := le_of_sq_le_sq hsq26 (by positivity)
  linarith [hS_peel, hR_ge1]

end HigherDerivProof

/-! ### Main higher-derivative van der Corput theorems -/

section MainTheorems

/-- **Higher-derivative van der Corput theorem on open interior** (Graham--Kolesnik): for every
$q \ge 0$, integers $M, N, L$ with $L \le N$, real parameters $\lambda > 0$ and $\alpha \ge 1$, and
every $C^{q+2}$ phase $f$ on $[M, M + L]$ satisfying $\lambda \le |f^{(q+2)}(t)| \le \alpha \lambda$
on $(M, M + L)$,
$$\left|\sum_{n = M + 1}^{M + L} \mathrm{e}(f(n))\right| \le 28 \, V_q(N; \alpha, \lambda).$$ -/
theorem norm_sum_Ioc_stdExp_le_vanDerCorput_of_Ioo {q M N L : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hLN : L ≤ N) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Ioo (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (q + 2) f t| ∧ |iteratedDeriv (q + 2) f t| ≤ α * lam) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖ ≤ 28 * vdcRhs q N α lam := by
  induction q generalizing M N L f lam α with
  | zero => exact norm_sum_Ioc_stdExp_le_vanDerCorput_zero hLN hlam hα hcd hderiv
  | succ q ih =>
    by_cases hN0 : N = 0
    · subst hN0
      have hL0 : L = 0 := Nat.eq_zero_of_le_zero hLN
      subst hL0
      rw [add_zero, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) (vdcRhs_nonneg (by linarith) hlam.le)
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    by_cases hL2 : L ≤ 2
    · have hR_ge1 := one_le_vdcRhs (q := q + 1) hN1 hα hlam
      calc ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖
          ≤ (L : ℝ) := (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
        _ ≤ 2 := by exact_mod_cast hL2
        _ ≤ 28 * vdcRhs (q + 1) N α lam := by linarith
    push Not at hL2
    set L' : ℕ := L - 2
    have hL_eq : L = L' + 2 := by dsimp [L']; omega
    have hpeel := norm_sum_Ioc_peel_two (M := M) (L := L) (by omega) (fun n ↦ f n)
    have htriv : ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖ ≤ (N : ℝ) := by
      calc ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖
          ≤ (L : ℝ) := (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
        _ ≤ (N : ℝ) := by exact_mod_cast hLN
    rw [vdcRhs_def]
    exact balance_sq_le hN1
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith)
      hlam hα htriv hpeel
      (fun H hH1 hHN ↦ weyl_step_sq_le hN1 hLN hL_eq hH1 hHN hlam hα hcd hderiv ih)

/-- **Higher-derivative van der Corput theorem on closed intervals** (Graham--Kolesnik): for every
$q \ge 0$, integers $M, N, L$ with $L \le N$, real parameters $\lambda > 0$ and $\alpha \ge 1$, and
every $C^{q+2}$ phase $f$ on $[M, M + L]$ satisfying $\lambda \le |f^{(q+2)}(t)| \le \alpha \lambda$
on $[M, M + L]$,
$$\left|\sum_{n = M + 1}^{M + L} \mathrm{e}(f(n))\right| \le 28 \, V_q(N; \alpha, \lambda).$$ -/
theorem norm_sum_Ioc_stdExp_le_vanDerCorput {q M N L : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hLN : L ≤ N) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (q + 2) f t| ∧ |iteratedDeriv (q + 2) f t| ≤ α * lam) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖ ≤ 28 * vdcRhs q N α lam :=
  norm_sum_Ioc_stdExp_le_vanDerCorput_of_Ioo hLN hlam hα hcd
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))

/-- **Higher-derivative van der Corput theorem on dyadic intervals $(N, 2N]$**: for every $q \ge 0$,
$N \in \mathbb{N}$, $\lambda > 0$, $\alpha \ge 1$, and $C^{q+2}$ phase $f$ on $[N, 2N]$ satisfying
$\lambda \le |f^{(q+2)}(t)| \le \alpha \lambda$ on $[N, 2N]$,
$$\left|\sum_{n = N + 1}^{2N} \mathrm{e}(f(n))\right| \le 28 \, V_q(N; \alpha, \lambda).$$ -/
theorem norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput {q N : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc (N : ℝ) (2 * (N : ℝ))))
    (hderiv : ∀ t ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)),
      lam ≤ |iteratedDeriv (q + 2) f t| ∧ |iteratedDeriv (q + 2) f t| ≤ α * lam) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), stdExp (f n)‖ ≤ 28 * vdcRhs q N α lam := by
  have hcast : ((N + N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [two_mul]
  exact norm_sum_Ioc_stdExp_le_vanDerCorput le_rfl hlam hα
    (by rwa [hcast]) (by rwa [hcast])

/-- **Uniform absolute-constant higher-derivative van der Corput theorem on $(N, 2N]$**: there
exists an absolute constant $C > 0$ uniform in $q, N, f, \lambda, \alpha$ such that for all
$q, N \in \mathbb{N}$, $\lambda > 0$, $\alpha \ge 1$, and $f \in C^{q+2}([N, 2N])$ satisfying
$\lambda \le |f^{(q+2)}(t)| \le \alpha \lambda$ on $[N, 2N]$,
$$\left|\sum_{n = N + 1}^{2N} \mathrm{e}(f(n))\right| \le C \left(
  N (\alpha^2 \lambda)^{\frac{1}{4 \cdot 2^q - 2}}
  + N^{1 - \frac{1}{2 \cdot 2^q}} \alpha^{\frac{1}{2 \cdot 2^q}}
  + N^{\left(\frac{2^q - 1}{2^q}\right)^2} \lambda^{-\frac{1}{2 \cdot 2^q}}
\right).$$ -/
theorem exists_const_norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) (f : ℝ → ℝ) (lam α : ℝ),
      0 < lam → 1 ≤ α →
      ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc (N : ℝ) (2 * (N : ℝ))) →
      (∀ t ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)),
        lam ≤ |iteratedDeriv (q + 2) f t| ∧ |iteratedDeriv (q + 2) f t| ≤ α * lam) →
      ‖∑ n ∈ Finset.Ioc N (2 * N), stdExp (f n)‖ ≤
        C * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / (4 * (2 : ℝ) ^ q - 2)) +
          (N : ℝ) ^ (1 - 1 / (2 * (2 : ℝ) ^ q)) * α ^ (1 / (2 * (2 : ℝ) ^ q)) +
          (N : ℝ) ^ ((((2 : ℝ) ^ q - 1) / (2 : ℝ) ^ q) ^ 2) *
            lam ^ (-1 / (2 * (2 : ℝ) ^ q))) :=
  ⟨28, by norm_num, fun q N f lam α hlam hα hcd hderiv ↦ by
    rw [← vdcRhs_def]
    exact norm_sum_Ioc_two_mul_stdExp_le_vanDerCorput hlam hα hcd hderiv⟩

end MainTheorems

/-! ### Concrete quadratic, cubic, and constant-phase witnesses -/

section Witnesses

/-- Quadratic phase specialization ($q = 0$): for $f(t) = \gamma t^2 + \beta t + c_0$ with
$\gamma \ne 0$ and $L \le N$, $|f''(t)| = 2|\gamma| > 0$ identically and
$$\left|\sum_{n = M + 1}^{M + L} \mathrm{e}(\gamma n^2 + \beta n + c_0)\right|
  \le 28 \Bigl(N (2|\gamma|)^{1/2} + N^{1/2} + (2|\gamma|)^{-1/2}\Bigr).$$ -/
theorem norm_sum_Ioc_stdExp_quadratic_le {M N L : ℕ} {γ β c₀ : ℝ} (hLN : L ≤ N) (hγ : γ ≠ 0) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (γ * (n : ℝ) ^ 2 + β * (n : ℝ) + c₀)‖ ≤
      28 * ((N : ℝ) * (2 * |γ|) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) + (2 * |γ|) ^ (-(1 / 2 : ℝ))) := by
  set f : ℝ → ℝ := fun t ↦ γ * t ^ 2 + β * t + c₀
  have hd1 : deriv f = fun t ↦ 2 * γ * t + β := funext fun t ↦ by
    have h := (((hasDerivAt_pow 2 t).const_mul γ).add
      ((hasDerivAt_id t).const_mul β)).add_const c₀
    exact h.deriv.trans (by ring)
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 f t = 2 * γ := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_id t).const_mul (2 * γ)).add_const β).deriv.trans (by ring)
  have hlam : 0 < 2 * |γ| := mul_pos two_pos (abs_pos.mpr hγ)
  have hcd : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := by dsimp [f]; fun_prop
  have hmain := norm_sum_Ioc_stdExp_le_vanDerCorput (q := 0) (M := M) (N := N) (L := L)
    (f := f) (lam := 2 * |γ|) (α := 1) hLN hlam le_rfl hcd.contDiffOn
    (fun t _ ↦ by
      rw [hd2 t, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul]
      exact ⟨le_rfl, le_rfl⟩)
  simpa [f, vdcRhs_zero_left] using hmain

/-- Cubic phase specialization ($q = 1$): for $f(t) = \gamma t^3 + \beta t^2 + \delta t + c_0$ with
$\gamma \ne 0$ and $L \le N$, $|f^{(3)}(t)| = 6|\gamma| > 0$ identically and
$$\left|\sum_{n = M + 1}^{M + L} \mathrm{e}(\gamma n^3 + \beta n^2 + \delta n + c_0)\right|
  \le 28 \Bigl(N (6|\gamma|)^{1/6} + N^{3/4} + N^{1/4} (6|\gamma|)^{-1/4}\Bigr).$$ -/
theorem norm_sum_Ioc_stdExp_cubic_le {M N L : ℕ} {γ β δ c₀ : ℝ} (hLN : L ≤ N) (hγ : γ ≠ 0) :
    ‖∑ n ∈ Finset.Ioc M (M + L),
        stdExp (γ * (n : ℝ) ^ 3 + β * (n : ℝ) ^ 2 + δ * (n : ℝ) + c₀)‖ ≤
      28 * ((N : ℝ) * (6 * |γ|) ^ (1 / 6 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) * (6 * |γ|) ^ (-(1 / 4 : ℝ))) := by
  set f : ℝ → ℝ := fun t ↦ γ * t ^ 3 + β * t ^ 2 + δ * t + c₀
  have hd1 : deriv f = fun t ↦ 3 * γ * t ^ 2 + 2 * β * t + δ := funext fun t ↦ by
    have h := ((((hasDerivAt_pow 3 t).const_mul γ).add
      ((hasDerivAt_pow 2 t).const_mul β)).add ((hasDerivAt_id t).const_mul δ)).add_const c₀
    exact h.deriv.trans (by push_cast; ring)
  have hd2 : deriv (deriv f) = fun t ↦ 6 * γ * t + 2 * β := funext fun t ↦ by
    rw [hd1]
    have h := (((hasDerivAt_pow 2 t).const_mul (3 * γ)).add
      ((hasDerivAt_id t).const_mul (2 * β))).add_const δ
    exact h.deriv.trans (by push_cast; ring)
  have hd3 : ∀ t : ℝ, iteratedDeriv 3 f t = 6 * γ := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]
    exact (((hasDerivAt_id t).const_mul (6 * γ)).add_const (2 * β)).deriv.trans (by ring)
  have hlam : 0 < 6 * |γ| := mul_pos (by norm_num) (abs_pos.mpr hγ)
  have hcd : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) f := by dsimp [f]; fun_prop
  have hmain := norm_sum_Ioc_stdExp_le_vanDerCorput (q := 1) (M := M) (N := N) (L := L)
    (f := f) (lam := 6 * |γ|) (α := 1) hLN hlam le_rfl hcd.contDiffOn
    (fun t _ ↦ by
      rw [hd3 t, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), one_mul]
      exact ⟨le_rfl, le_rfl⟩)
  simpa [f, vdcRhs_one_left] using hmain

/-- Constant-phase non-applicability witness: on any nonempty open interval $(a, b)$ ($a < b$), no
constant phase $t \mapsto c$ admits a positive lower bound $\lambda > 0$ on $|f^{(q+2)}(t)|$. -/
theorem not_pos_le_abs_iteratedDeriv_const_on_Ioo {q : ℕ} {a b c lam : ℝ} (hab : a < b)
    (hlam : 0 < lam) :
    ¬ ∀ t ∈ Set.Ioo a b, lam ≤ |iteratedDeriv (q + 2) (fun _ : ℝ ↦ c) t| := by
  intro hbd
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hlo := hbd ((a + b) / 2) hmid
  simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    abs_zero] at hlo
  linarith

/-- Uncancelled constant-phase dyadic sum: for every $N \in \mathbb{N}$ and $c \in \mathbb{R}$,
$\bigl|\sum_{n = N + 1}^{2N} \mathrm{e}(c)\bigr| = N$. -/
theorem norm_sum_Ioc_two_mul_stdExp_const (N : ℕ) (c : ℝ) :
    ‖∑ _n ∈ Finset.Ioc N (2 * N), stdExp c‖ = (N : ℝ) := by
  rw [Finset.sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, norm_stdExp, mul_one]

end Witnesses

end CircleMethod
