module

public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Barrier
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence

/-!
# Tychonoff Maximum Principles, Whole-Space Comparison, Uniqueness, and Gaussian Blow-Up

Building on `PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Barrier`, this
module establishes the short-slab and multi-step whole-space Tychonoff maximum principles,
quantitative a priori subsolution and solution bounds, whole-space comparison and Cauchy uniqueness
for non-divergence parabolic operators and the heat equation, and the upward-blowing Gaussian heat
profile up to its critical blow-up horizon `t = (4 α)⁻¹`.

## Main declarations

* `TauCeti.PDE.nonpos_of_hasTychonoffUpperBoundOn_short_slab`,
  `TauCeti.PDE.nonpos_of_hasTychonoffUpperBoundOn`: short-slab and whole-slab Tychonoff maximum
  principles for `c ≤ 0`.
* `TauCeti.PDE.le_exp_mul_of_hasTychonoffUpperBoundOn`,
  `TauCeti.PDE.abs_le_exp_mul_of_hasTychonoffGrowthOn`,
  `TauCeti.PDE.le_of_hasTychonoffUpperBoundOn_sub`: quantitative Tychonoff a priori bounds and
  whole-space comparison principle.
* `TauCeti.PDE.laplacian_eq_sum_fderiv_fderiv_single`,
  `TauCeti.PDE.sum_one_mul_fderiv_fderiv_single_eq_laplacian`: coordinate-trace identities
  identifying the Euclidean Laplacian `Δ` with the identity-matrix second-derivative contraction.
* `TauCeti.PDE.eq_of_hasTychonoffGrowthOn_sub`, `TauCeti.PDE.eq_of_hasTychonoffGrowthOn`,
  `TauCeti.PDE.eq_of_deriv_sub_laplacian_eq_of_hasTychonoffGrowthOn`,
  `TauCeti.PDE.eq_of_deriv_eq_laplacian_of_hasTychonoffGrowthOn`: Tychonoff Cauchy uniqueness for
  general non-divergence parabolic operators and the heat equation.
* `TauCeti.PDE.upwardGaussianHeat`, `TauCeti.PDE.hasDerivAt_upwardGaussianHeat`,
  `TauCeti.PDE.hasTychonoffGrowthOn_upwardGaussianHeat`,
  `TauCeti.PDE.eq_upwardGaussianHeat_of_hasTychonoffGrowthOn`,
  `TauCeti.PDE.not_bddAbove_upwardGaussianHeat`,
  `TauCeti.PDE.tendsto_upwardGaussianHeat_origin_atTop`,
  `TauCeti.PDE.tendsto_upwardGaussianHeat_atTop`,
  `TauCeti.PDE.tendsto_upwardGaussianHeat_atTop_of_ne_zero`: upward-Gaussian heat solution with
  unbounded Tychonoff growth and finite-time blow-up at `t = (4 α)⁻¹`.

## References

* Roy Burson, *The Navier-Stokes Equation and Helmholtz Decomposition*, arXiv:2302.14852 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace Laplacian Matrix RealInnerProductSpace Set
open scoped Topology ContDiff

/-! ### Tychonoff maximum principles, quantitative bounds, and comparison -/

section ComparisonAndUniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T τ Lam β γ : ℝ}

private theorem not_forall_sub_mul_tychonoffBarrier_le {K μ κ ε t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, c t x ≤ 0)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hμ : 0 < μ) (hκ : κ = 4 * max Lam 0 * μ + 3 * max β 0 + 1)
    (hK : K = 4 * (Fintype.card ι : ℝ) * max Lam 0 * μ + 2 * μ * max β 0 + 1)
    (hτ : κ * τ ≤ 1 / 2) (hε : 0 < ε) (ht₀ : t₀ ∈ Ioo 0 τ)
    (hw₀ : 0 < u t₀ x₀ - ε * tychonoffBarrier K μ κ t₀ x₀) :
    ¬ ∀ s ∈ Icc 0 t₀, ∀ y, u s y - ε * tychonoffBarrier K μ κ s y ≤
      u t₀ x₀ - ε * tychonoffBarrier K μ κ t₀ x₀ := by
  intro hglob
  have hκ_pos : 0 < κ := by rw [hκ]; positivity
  have hθ_ne : 1 - κ * t₀ ≠ 0 := by linarith [mul_lt_mul_of_pos_left ht₀.2 hκ_pos]
  set f : EuclideanSpace ℝ ι → ℝ := u t₀ + (-ε) • tychonoffBarrier K μ κ t₀
  have hf_eq : ∀ y, f y = u t₀ y - ε * tychonoffBarrier K μ κ t₀ y := fun y ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hfmax : IsLocalMax f x₀ := Filter.Eventually.of_forall fun y ↦ by
    rw [hf_eq, hf_eq]; exact hglob t₀ ⟨ht₀.1.le, le_rfl⟩ y
  have hΨcd := (contDiff_two_tychonoffBarrier (ι := ι) K μ κ t₀).contDiffAt (x := x₀)
  have hLf : ∑ i, ∑ j, a t₀ x₀ i j * fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x₀ (b t₀ x₀) ≤ 0 := by
    rw [hfmax.fderiv_eq_zero, _root_.zero_apply, add_zero]
    exact sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (ha ht₀ x₀)
      ((hcd ht₀ x₀).add (hΨcd.const_smul (-ε))) hfmax
  rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd ht₀ x₀) hΨcd] at hLf
  have hΨd : HasDerivAt (fun s ↦ ε * tychonoffBarrier K μ κ s x₀)
      (ε * deriv (fun s ↦ tychonoffBarrier K μ κ s x₀) t₀) t₀ := by
    rw [deriv_tychonoffBarrier hθ_ne x₀]; exact (hasDerivAt_tychonoffBarrier hθ_ne x₀).const_mul ε
  have hg := (hdiff ht₀ x₀).hasDerivAt.fun_sub hΨd
  have hleft : IsLocalMaxOn (fun s ↦ u s x₀ - ε * tychonoffBarrier K μ κ s x₀) (Iic t₀) t₀ :=
    Filter.mem_of_superset (Icc_mem_nhdsLE ht₀.1) fun s hs ↦ hglob s hs x₀
  have htime := hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt
  have hcz := mul_nonpos_of_nonpos_of_nonneg (hc ht₀ x₀) hw₀.le
  have hbar := tychonoffBarrier_le_deriv_sub hμ hκ hK hτ ht₀ (hLam ht₀ x₀) (hb ht₀ x₀)
    (hc ht₀ x₀)
  linarith [mul_pos hε (tychonoffBarrier_pos K μ κ t₀ x₀),
    mul_le_mul_of_nonneg_left hbar hε.le, hsub ht₀ x₀]

/-- **Short-slab Tychonoff maximum principle (`c ≤ 0`).** If `u t x ≤ M * exp (A * ‖x‖ ^ 2)` on
`[0, τ]` (`0 ≤ M`, `0 ≤ A`) with `(4 * max Lam 0 * (A + 1) + 3 * max β 0 + 1) * τ ≤ 1 / 2`, then
every classical subsolution of `P u ≤ 0` with `c ≤ 0` and `u 0 ≤ 0` satisfies `u ≤ 0` on
`[0, τ] × ℝⁿ`. -/
theorem nonpos_of_hasTychonoffUpperBoundOn_short_slab {M A : ℝ}
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, c t x ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ univ)) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hu : ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, u t x ≤ M * Real.exp (A * ‖x‖ ^ 2))
    (hτ : (4 * max Lam 0 * (A + 1) + 3 * max β 0 + 1) * τ ≤ 1 / 2)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hinit : ∀ x, u 0 x ≤ 0) : ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, u t x ≤ 0 := by
  set μ : ℝ := A + 1
  set κ : ℝ := 4 * max Lam 0 * μ + 3 * max β 0 + 1
  set K : ℝ := 4 * (Fintype.card ι : ℝ) * max Lam 0 * μ + 2 * μ * max β 0 + 1
  have hμ : 0 < μ := by simp only [μ]; linarith
  have hκ_pos : 0 < κ := by simp only [κ]; positivity
  intro t ht x
  refine TauCeti.le_of_continuousOn_of_forall_mem_Ico_le hcont (mem_univ x) (hinit x)
    (fun t₁ ht₁ ↦ ?_) ht
  refine le_of_forall_pos_mul_le (C := tychonoffBarrier K μ κ t₁ x) fun ε hε ↦ ?_
  rw [zero_add]; by_contra hlt
  set w : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ u p.1 p.2 - ε * tychonoffBarrier K μ κ p.1 p.2
  have hw₁ : 0 < w (t₁, x) := by simp only [w]; linarith
  obtain ⟨R, _, hout⟩ :=
    exists_pos_sub_mul_tychonoffBarrier_add_one_neg (K := K) hM hA rfl hκ_pos.le hτ hε hu
  have hsub_t₁ : Icc 0 t₁ ⊆ Icc 0 τ := Icc_subset_Icc_right ht₁.2.le
  have hxR : x ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hx_out
    exact (hout (hsub_t₁ ⟨ht₁.1, le_rfl⟩) x (le_of_not_ge hx_out)).not_gt hw₁
  have hden : ∀ s ∈ Icc 0 t₁, 1 - κ * s ≠ 0 := fun s hs ↦ by
    linarith [mul_le_mul_of_nonneg_left (hs.2.trans ht₁.2.le) hκ_pos.le]
  have hwcont : ContinuousOn w (Icc 0 t₁ ×ˢ Metric.closedBall 0 R) :=
    (hcont.mono (prod_mono hsub_t₁ (subset_univ _))).sub
      (continuousOn_const.mul ((continuousOn_uncurry_tychonoffBarrier K μ κ hden).mono
        (prod_mono le_rfl (subset_univ _))))
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, -⟩, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R)).exists_isMaxOn
      ⟨(t₁, x), ⟨ht₁.1, le_rfl⟩, hxR⟩ hwcont
  have hw₀ : 0 < w (t₀, x₀) := hw₁.trans_le (hmax ⟨⟨ht₁.1, le_rfl⟩, hxR⟩)
  have hglob : ∀ s ∈ Icc 0 t₀, ∀ y, w (s, y) ≤ w (t₀, x₀) := fun s hs y ↦ by
    have hs₁ : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans ht₀.2⟩
    by_cases hy : ‖y‖ ≤ R
    · exact hmax ⟨hs₁, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    · exact ((hout (hsub_t₁ hs₁) y (le_of_not_ge hy)).trans hw₀).le
  rcases ht₀.1.eq_or_lt with h0 | hpos
  · subst h0
    exact (show w (0, x₀) < 0 by
      simp only [w]; linarith [hinit x₀, mul_pos hε (tychonoffBarrier_pos K μ κ 0 x₀)]).not_gt hw₀
  · exact not_forall_sub_mul_tychonoffBarrier_le ha hLam hb hc hcd hdiff hsub hμ rfl rfl hτ hε
      ⟨hpos, ht₀.2.trans_lt ht₁.2⟩ hw₀ hglob

/-- **Whole-slab Tychonoff maximum principle (`c ≤ 0`).** On `[0, T] × ℝⁿ` for any `T : ℝ`, a
classical subsolution of `P u ≤ 0` with `c ≤ 0`, `u 0 ≤ 0`, and `HasTychonoffUpperBoundOn u T`
satisfies `u ≤ 0` everywhere on `[0, T] × ℝⁿ`. -/
theorem nonpos_of_hasTychonoffUpperBoundOn
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hu : HasTychonoffUpperBoundOn u T)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hinit : ∀ x, u 0 x ≤ 0) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ 0 := by
  rcases le_or_gt T 0 with hT | hT
  · intro t ht x; rcases hT.lt_or_eq with hneg | rfl
    · linarith [ht.1, ht.2]
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hinit x
  obtain ⟨M, hM, A, hA, hub⟩ := hasTychonoffUpperBoundOn_iff.mp hu
  set κ : ℝ := 4 * max Lam 0 * (A + 1) + 3 * max β 0 + 1
  have hκ_pos : 0 < κ := by simp only [κ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * κ * T) 1)
  have hN_pos : (0 : ℝ) < N := by linarith [(le_max_right (2 * κ * T) 1).trans_lt hN]
  set δ : ℝ := T / N
  have hδ_pos : 0 < δ := div_pos hT hN_pos
  have hNδ : (N : ℝ) * δ = T := mul_div_cancel₀ T hN_pos.ne'
  have hκδ : κ * δ ≤ 1 / 2 := by
    simp only [δ]; rw [← mul_div_assoc, div_le_iff₀ hN_pos]
    linarith [(le_max_left (2 * κ * T) 1).trans_lt hN]
  have hslab : ∀ k ≤ N, ∀ ⦃t⦄, t ∈ Icc 0 ((k : ℝ) * δ) → ∀ x, u t x ≤ 0 := by
    intro k; induction k with
    | zero =>
      intro _ t ht x; simp only [Nat.cast_zero, zero_mul] at ht
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hinit x
    | succ k ih =>
      intro hk1
      have ihk := ih (Nat.le_of_succ_le hk1)
      set t₀ : ℝ := (k : ℝ) * δ
      have ht₀_nonneg : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      have ht₀_δ_le : t₀ + δ ≤ T := by
        have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk1
        calc t₀ + δ = ((k + 1 : ℕ) : ℝ) * δ := by simp only [t₀]; push_cast; ring
          _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hkN hδ_pos.le
          _ = T := hNδ
      have hmem_Ioo : ∀ ⦃s⦄, s ∈ Ioo 0 δ → s + t₀ ∈ Ioo 0 T := fun _ hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hstep := nonpos_of_hasTychonoffUpperBoundOn_short_slab
        (a := fun s y ↦ a (s + t₀) y) (b := fun s y ↦ b (s + t₀) y)
        (c := fun s y ↦ c (s + t₀) y) (u := fun s y ↦ u (s + t₀) y)
        (fun _ hs y ξ ↦ ha (hmem_Ioo hs) y ξ) (fun _ hs y ξ ↦ hLam (hmem_Ioo hs) y ξ)
        (fun _ hs y ↦ hb (hmem_Ioo hs) y) (fun _ hs y ↦ hc (hmem_Ioo hs) y)
        (continuousOn_uncurry_add_time hcont ht₀_nonneg ht₀_δ_le) hM hA
        (fun _ hs y ↦ hub ⟨by linarith [hs.1], by linarith [hs.2]⟩ y) hκδ
        (fun _ hs y ↦ hcd (hmem_Ioo hs) y)
        (differentiableAt_add_time hdiff ht₀_nonneg ht₀_δ_le)
        (fun s hs y ↦ by
          rw [deriv_comp_add_const (fun r ↦ u r y) t₀ s]; exact hsub (hmem_Ioo hs) y)
        (fun y ↦ by simpa only [zero_add] using ihk ⟨ht₀_nonneg, le_rfl⟩ y)
      intro t ht x
      rcases le_or_gt t t₀ with hle | hgt
      · exact ihk ⟨ht.1, hle⟩ x
      · have hs : t - t₀ ∈ Icc 0 δ := ⟨by linarith, by
          have ht2 : t ≤ t₀ + δ := by
            simpa only [t₀, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ht.2
          linarith⟩
        simpa only [sub_add_cancel] using hstep hs x
  exact fun _ ht x ↦ hslab N le_rfl (by rwa [hNδ]) x

/-- **Quantitative Tychonoff subsolution a priori bound.** Under `0 ≤ ξᵀ a(t, x) ξ ≤ Lam * ‖ξ‖ ^ 2`,
`‖b(t, x)‖ ≤ β * (1 + ‖x‖)`, `c(t, x) ≤ γ` (`0 ≤ γ`), `HasTychonoffUpperBoundOn u T`, `P u ≤ F`
(`0 ≤ F`), and `u 0 ≤ M₀` (`0 ≤ M₀`), one has `u(t, x) ≤ exp (γ * t) * (M₀ + t * F)` on
`[0, T] × ℝⁿ`. -/
theorem le_exp_mul_of_hasTychonoffUpperBoundOn {M₀ F : ℝ}
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ) (hM₀ : 0 ≤ M₀) (hF : 0 ≤ F)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hu : HasTychonoffUpperBoundOn u T)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x + F)
    (hinit : ∀ x, u 0 x ≤ M₀) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ Real.exp (γ * t) * (M₀ + t * F) := by
  set w : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun t ↦ (fun _ ↦ -(M₀ + t * F)) + Real.exp (-(γ * t)) • u t
  have hw : ∀ t x, w t x = Real.exp (-(γ * t)) * u t x - (M₀ + t * F) := fun t x ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hwcont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) :=
    ContinuousOn.congr (((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      Real.exp (-(γ * p.1))).continuousOn.mul hcont).sub
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ M₀ + p.1 * F).continuousOn)
      fun p _ ↦ hw p.1 p.2
  have hw_tych : HasTychonoffUpperBoundOn w T := by
    obtain ⟨Mu, hMu, A, hA, hub⟩ := hasTychonoffUpperBoundOn_iff.mp hu
    refine hasTychonoffUpperBoundOn_iff.mpr ⟨Mu, hMu, A, hA, fun t ht x ↦ ?_⟩
    have he1 : Real.exp (-(γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hMF : 0 ≤ M₀ + t * F := by nlinarith [ht.1]
    have h1 := mul_le_mul_of_nonneg_left (hub ht x) (Real.exp_pos (-(γ * t))).le
    have h2 := mul_le_mul_of_nonneg_right he1 (by positivity : 0 ≤ Mu * Real.exp (A * ‖x‖ ^ 2))
    rw [hw]; linarith
  have hwle := nonpos_of_hasTychonoffUpperBoundOn (u := w) (c := fun t x ↦ c t x - γ)
    ha hLam hb (fun _ ht x ↦ sub_nonpos.mpr (hc ht x)) hwcont hw_tych
    (fun t ht x ↦ contDiffAt_const.add ((hcd ht x).const_smul (Real.exp (-(γ * t)))))
    (fun t ht x ↦ by simp only [hw]; fun_prop (disch := exact hdiff ht x))
    (fun t ht x ↦ deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_of_eq_exp_neg_mul_mul_sub hw
      (hc ht x) (mul_nonneg hγ ht.1.le) (add_nonneg hM₀ (mul_nonneg ht.1.le hF)) hF (hcd ht x)
      (hdiff ht x) (hsub ht x))
    (fun x ↦ by simpa [hw] using hinit x)
  intro t ht x
  have h := hwle ht x
  rwa [hw, sub_nonpos, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h

/-- **Two-sided Tychonoff solution bound.** Under `HasTychonoffGrowthOn u T`, `|P u| ≤ F` on
`(0, T) × ℝⁿ`, and `|u 0 x| ≤ M₀`, one has `|u(t, x)| ≤ exp (γ * t) * (M₀ + t * F)` on
`[0, T] × ℝⁿ`. -/
theorem abs_le_exp_mul_of_hasTychonoffGrowthOn {M₀ F : ℝ}
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)) (hu : HasTychonoffGrowthOn u T)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)| ≤ F)
    (hinit : ∀ x, |u 0 x| ≤ M₀) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ Real.exp (γ * t) * (M₀ + t * F) := by
  intro t ht x
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hinit 0)
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa using hinit x
  have hF : 0 ≤ F := (abs_nonneg _).trans (hP ⟨half_pos ht₀, by linarith [ht.2]⟩ 0)
  have hle := le_exp_mul_of_hasTychonoffUpperBoundOn ha hLam hb hc hγ hM₀ hF hcont
    hu.hasTychonoffUpperBoundOn hcd hdiff
    (fun _ hs y ↦ by linarith [(abs_le.mp (hP hs y)).2]) (fun y ↦ (abs_le.mp (hinit y)).2) ht x
  have hge := le_exp_mul_of_hasTychonoffUpperBoundOn (u := -u) ha hLam hb hc hγ hM₀ hF
    (hcont.neg.congr fun _ _ ↦ by simp [Function.uncurry_def]) hu.neg.hasTychonoffUpperBoundOn
    (fun _ hs y ↦ (hcd hs y).neg) (fun _ hs y ↦ (hdiff hs y).neg)
    (fun _ hs y ↦ by
      simp only [Pi.neg_apply, deriv.fun_neg]; rw [sum_mul_fderiv_fderiv_add_fderiv_neg]
      linarith [(abs_le.mp (hP hs y)).1])
    (fun y ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hinit y)).1]) ht x
  simp only [Pi.neg_apply] at hge
  exact abs_le.mpr ⟨by linarith, hle⟩

/-- **Tychonoff whole-space comparison principle.** Suppose `0 ≤ ξᵀ a(t, x) ξ ≤ Lam * ‖ξ‖ ^ 2`,
`‖b(t, x)‖ ≤ β * (1 + ‖x‖)`, and `c(t, x) ≤ γ` on `(0, T) × ℝⁿ` (with no sign assumption on `γ`).
If `P u ≤ P v` on `(0, T) × ℝⁿ`, `u 0 ≤ v 0`, and `HasTychonoffUpperBoundOn (u - v) T`, then
`u ≤ v` on `[0, T] × ℝⁿ`. -/
theorem le_of_hasTychonoffUpperBoundOn_sub
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (huv : HasTychonoffUpperBoundOn (u - v) T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x) ≤
      deriv (fun s ↦ v s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (v t) x (b t x) + c t x * v t x))
    (hinit : ∀ x, u 0 x ≤ v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ v t x := by
  set w : ℝ → EuclideanSpace ℝ ι → ℝ := fun t ↦ u t + (-1 : ℝ) • v t
  have hw : ∀ t x, w t x = u t x - v t x := fun t x ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw_eq : w = u - v := funext fun t ↦ funext fun x ↦ hw t x
  have h := le_exp_mul_of_hasTychonoffUpperBoundOn (u := w) (γ := max γ 0) (M₀ := 0) (F := 0)
    ha hLam hb (fun _ ht x ↦ (hc ht x).trans (le_max_left _ _)) (le_max_right _ _) le_rfl le_rfl
    ((hucont.sub hvcont).congr fun p _ ↦ hw p.1 p.2) (hw_eq ▸ huv)
    (fun _ ht x ↦ (hucd ht x).add ((hvcd ht x).const_smul (-1 : ℝ)))
    (fun _ ht x ↦ by simp only [hw]; exact (hudiff ht x).sub (hvdiff ht x))
    (fun _ ht x ↦ by
      rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hucd ht x) (hvcd ht x)]
      simp only [hw]; rw [deriv_fun_sub (hudiff ht x) (hvdiff ht x)]; linarith [hP ht x])
    (fun x ↦ by simpa [hw] using hinit x)
  intro t ht x
  have hle := h ht x
  rw [hw, mul_zero, add_zero, mul_zero] at hle; linarith

/-! ### Tychonoff Cauchy uniqueness -/

/-- **Tychonoff Cauchy uniqueness (difference-growth form).** Two classical solutions of
`P u = P v` on `(0, T) × ℝⁿ`, continuous on `[0, T] × ℝⁿ`, agreeing at `t = 0`, and satisfying
`HasTychonoffGrowthOn (u - v) T`, coincide everywhere on `[0, T] × ℝⁿ`. -/
theorem eq_of_hasTychonoffGrowthOn_sub
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (huv : HasTychonoffGrowthOn (u - v) T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x) =
      deriv (fun s ↦ v s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (v t) x (b t x) + c t x * v t x))
    (hinit : ∀ x, u 0 x = v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x := fun _ ht x ↦
  le_antisymm
    (le_of_hasTychonoffUpperBoundOn_sub ha hLam hb hc hucont hvcont
      huv.hasTychonoffUpperBoundOn hucd hvcd hudiff hvdiff (fun _ hs y ↦ (hP hs y).le)
      (fun y ↦ (hinit y).le) ht x)
    (le_of_hasTychonoffUpperBoundOn_sub ha hLam hb hc hvcont hucont
      (neg_sub u v ▸ huv.neg.hasTychonoffUpperBoundOn) hvcd hucd hvdiff hudiff
      (fun _ hs y ↦ (hP hs y).ge) (fun y ↦ (hinit y).ge) ht x)

/-- **Tychonoff Cauchy uniqueness theorem.** Two classical solutions of `P u = P v` on
`(0, T) × ℝⁿ`, continuous on `[0, T] × ℝⁿ`, with `u 0 = v 0` and individual bounds
`HasTychonoffGrowthOn u T` and `HasTychonoffGrowthOn v T`, are equal on `[0, T] × ℝⁿ`. -/
theorem eq_of_hasTychonoffGrowthOn
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (hLam : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι),
      (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hu : HasTychonoffGrowthOn u T) (hv : HasTychonoffGrowthOn v T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x) =
      deriv (fun s ↦ v s x) t -
      (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (v t) x (b t x) + c t x * v t x))
    (hinit : ∀ x, u 0 x = v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x :=
  eq_of_hasTychonoffGrowthOn_sub ha hLam hb hc hucont hvcont (hu.sub hv) hucd hvcd hudiff hvdiff
    hP hinit

/-- On `EuclideanSpace ℝ ι`, the coordinate trace of the second Fréchet derivative equals `Δ f`. -/
theorem laplacian_eq_sum_fderiv_fderiv_single (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun ι ℝ)) x]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Contracting the second Fréchet derivative against the identity matrix yields `Δ f`. -/
theorem sum_one_mul_fderiv_fderiv_single_eq_laplacian (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = Δ f x := by
  rw [laplacian_eq_sum_fderiv_fderiv_single]
  simp [Matrix.one_apply]

end ComparisonAndUniqueness

section PureHeatUniqueness

variable {ι : Type*} [Fintype ι] {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T : ℝ}

/-- **Tychonoff Cauchy uniqueness for `∂ₜu - Δu = ∂ₜv - Δv`.** -/
theorem eq_of_deriv_sub_laplacian_eq_of_hasTychonoffGrowthOn
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hu : HasTychonoffGrowthOn u T) (hv : HasTychonoffGrowthOn v T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ u s x) t - Δ (u t) x = deriv (fun s ↦ v s x) t - Δ (v t) x)
    (hinit : ∀ x, u 0 x = v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x := by
  classical
  refine eq_of_hasTychonoffGrowthOn
    (a := fun _ _ ↦ (1 : Matrix ι ι ℝ)) (b := 0) (c := 0) (Lam := 1) (β := 0) (γ := 0)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    hucont hvcont hu hv hucd hvcd hudiff hvdiff (fun t ht x ↦ ?_) hinit
  simpa [sum_one_mul_fderiv_fderiv_single_eq_laplacian] using hheat ht x

/-- **Tychonoff Cauchy uniqueness for the homogeneous heat equation `∂ₜu = Δu`.** -/
theorem eq_of_deriv_eq_laplacian_of_hasTychonoffGrowthOn
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hu : HasTychonoffGrowthOn u T) (hv : HasTychonoffGrowthOn v T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hu_heat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x)
    (hv_heat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = Δ (v t) x)
    (hinit : ∀ x, u 0 x = v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x :=
  eq_of_deriv_sub_laplacian_eq_of_hasTychonoffGrowthOn hucont hvcont hu hv hucd hvcd hudiff hvdiff
    (fun _ ht x ↦ by rw [hu_heat ht x, hv_heat ht x, sub_self, sub_self]) hinit

end PureHeatUniqueness

/-! ### Upward-Gaussian heat solution and finite-time blow-up at the Tychonoff horizon -/

section UpwardGaussianHeat

variable {ι : Type*} [Fintype ι]

/-- Explicit upward-Gaussian solution `(1 - 4 * α * t) ^ (-card ι / 2) * exp (α * ‖x‖ ^ 2 /
(1 - 4 * α * t))` of the heat equation, blowing up at `t = (4 α)⁻¹`. -/
def upwardGaussianHeat (α : ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 - 4 * α * t) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * t))

/-- Unfolding formula for `upwardGaussianHeat`. -/
theorem upwardGaussianHeat_def (α t : ℝ) (x : EuclideanSpace ℝ ι) :
    upwardGaussianHeat α t x = (1 - 4 * α * t) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * t)) := by rfl

/-- At `t = 0`, `upwardGaussianHeat α` reduces to the initial Gaussian `x ↦ exp (α * ‖x‖ ^ 2)`. -/
@[simp, grind =]
theorem upwardGaussianHeat_zero (α : ℝ) (x : EuclideanSpace ℝ ι) :
    upwardGaussianHeat α 0 x = Real.exp (α * ‖x‖ ^ 2) := by simp [upwardGaussianHeat_def]

/-- Value of `upwardGaussianHeat α t` at the spatial origin `x = 0`. -/
@[simp, grind =]
theorem upwardGaussianHeat_origin (α t : ℝ) :
    upwardGaussianHeat α t (0 : EuclideanSpace ℝ ι) =
      (1 - 4 * α * t) ^ (-(Fintype.card ι : ℝ) / 2) := by simp [upwardGaussianHeat_def]

/-- `upwardGaussianHeat α t` is an even function of the spatial variable `x`. -/
@[simp, grind =]
theorem upwardGaussianHeat_neg (α t : ℝ) (x : EuclideanSpace ℝ ι) :
    upwardGaussianHeat α t (-x) = upwardGaussianHeat α t x := by simp [upwardGaussianHeat_def]

/-- Before blow-up (`0 < 1 - 4 * α * t`), `upwardGaussianHeat` is strictly positive. -/
theorem upwardGaussianHeat_pos {α t : ℝ} (ht : 0 < 1 - 4 * α * t) (x : EuclideanSpace ℝ ι) :
    0 < upwardGaussianHeat α t x := by rw [upwardGaussianHeat_def]; positivity

/-- `upwardGaussianHeat α t` is smooth (`C^k` for every `k`, including `∞`) in `x`. -/
theorem contDiff_upwardGaussianHeat (α t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (upwardGaussianHeat (ι := ι) α t) :=
  contDiff_const.mul
    (((contDiff_const.mul (contDiff_norm_sq (E := EuclideanSpace ℝ ι) ℝ)).div_const _).exp)

/-- Spatial Laplacian of `upwardGaussianHeat α t`. -/
theorem laplacian_upwardGaussianHeat (α t : ℝ) (x : EuclideanSpace ℝ ι) :
    Δ (upwardGaussianHeat α t : EuclideanSpace ℝ ι → ℝ) x =
      (4 * α ^ 2 * ‖x‖ ^ 2 / (1 - 4 * α * t) ^ 2 +
        2 * (Fintype.card ι : ℝ) * α / (1 - 4 * α * t)) * upwardGaussianHeat α t x := by
  set c : ℝ := (1 - 4 * α * t) ^ (-(Fintype.card ι : ℝ) / 2)
  set σ : ℝ := α / (1 - 4 * α * t)
  set ρ : ℝ → ℝ := fun r ↦ c * Real.exp (σ * r)
  have hρ : ∀ r, HasDerivAt ρ (σ * ρ r) r := fun r ↦
    ((((hasDerivAt_id r).const_mul σ).exp).const_mul c).congr_deriv (by simp only [ρ, id_eq]; ring)
  have hdρ : deriv ρ = fun r ↦ σ * ρ r := funext fun r ↦ (hρ r).deriv
  have hddρ : deriv (deriv ρ) = fun r ↦ σ ^ 2 * ρ r := by
    rw [hdρ]; funext r; rw [((hρ r).const_mul σ).deriv]; ring
  have hfun : (upwardGaussianHeat α t : EuclideanSpace ℝ ι → ℝ) = fun y ↦ ρ (‖y‖ ^ 2) := by
    funext y; simp only [upwardGaussianHeat_def, ρ, c, σ, div_mul_eq_mul_div]
  have hρc : ContDiff ℝ 2 ρ := contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  rw [hfun, hρc.contDiffAt.laplacian_comp_norm_sq, finrank_euclideanSpace, hddρ, hdρ]
  dsimp only
  simp only [σ, div_pow]; ring

/-- **Exact heat equation for `upwardGaussianHeat`.** For `0 < 1 - 4 * α * t`,
`s ↦ upwardGaussianHeat α s x` has time derivative `Δ (upwardGaussianHeat α t) x` at `t`. -/
theorem hasDerivAt_upwardGaussianHeat {α t : ℝ} (ht : 0 < 1 - 4 * α * t)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ upwardGaussianHeat α s x)
      (Δ (upwardGaussianHeat α t : EuclideanSpace ℝ ι → ℝ) x) t := by
  set p : ℝ := -(Fintype.card ι : ℝ) / 2
  have hsub : HasDerivAt (fun s ↦ 1 - 4 * α * s) (-(4 * α)) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_id t).const_mul (4 * α))).congr_deriv (by ring)
  have hpow : HasDerivAt (fun s ↦ (1 - 4 * α * s) ^ p)
      (-(4 * α) * p * (1 - 4 * α * t) ^ p / (1 - 4 * α * t)) t :=
    (hsub.rpow_const (p := p) (Or.inl ht.ne')).congr_deriv (by rw [Real.rpow_sub_one ht.ne']; ring)
  have hexp : HasDerivAt (fun s ↦ Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * s)))
      ((4 * α ^ 2 * ‖x‖ ^ 2 / (1 - 4 * α * t) ^ 2) *
        Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * t))) t := by
    have hinv : HasDerivAt (fun s ↦ (1 - 4 * α * s)⁻¹) (4 * α / (1 - 4 * α * t) ^ 2) t :=
      (hsub.fun_inv ht.ne').congr_deriv (by ring)
    rw [show (fun s ↦ Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * s))) =
      fun s ↦ Real.exp (α * ‖x‖ ^ 2 * (1 - 4 * α * s)⁻¹) from
      funext fun s ↦ by simp [div_eq_mul_inv]]
    exact ((hinv.const_mul (α * ‖x‖ ^ 2)).exp).congr_deriv (by simp only [div_eq_mul_inv]; ring)
  rw [show (fun s ↦ upwardGaussianHeat α s x) =
      fun s ↦ (1 - 4 * α * s) ^ p * Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * s)) from
    funext fun s ↦ upwardGaussianHeat_def α s x]
  refine (hpow.fun_mul hexp).congr_deriv ?_
  rw [laplacian_upwardGaussianHeat, upwardGaussianHeat_def]
  field_simp [ht.ne']; simp only [p, neg_div]; ring

/-- `upwardGaussianHeat` is differentiable in time whenever `0 < 1 - 4 * α * t`. -/
theorem differentiableAt_upwardGaussianHeat {α t : ℝ} (ht : 0 < 1 - 4 * α * t)
    (x : EuclideanSpace ℝ ι) : DifferentiableAt ℝ (fun s ↦ upwardGaussianHeat α s x) t :=
  (hasDerivAt_upwardGaussianHeat ht x).differentiableAt

/-- `upwardGaussianHeat` solves `∂ₜ u = Δ u` for `0 < 1 - 4 * α * t`. -/
theorem deriv_upwardGaussianHeat_eq_laplacian {α t : ℝ} (ht : 0 < 1 - 4 * α * t)
    (x : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ upwardGaussianHeat α s x) t =
      Δ (upwardGaussianHeat α t : EuclideanSpace ℝ ι → ℝ) x :=
  (hasDerivAt_upwardGaussianHeat ht x).deriv

/-- `upwardGaussianHeat` solves `∂ₜ u = ∑ᵢ ∂ᵢ∂ᵢ u` in coordinates for `0 < 1 - 4 * α * t`. -/
theorem deriv_upwardGaussianHeat_eq_sum_fderiv_fderiv [DecidableEq ι] {α t : ℝ}
    (ht : 0 < 1 - 4 * α * t) (x : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ upwardGaussianHeat α s x) t =
      ∑ i, fderiv ℝ (fderiv ℝ (upwardGaussianHeat α t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [deriv_upwardGaussianHeat_eq_laplacian ht x, laplacian_eq_sum_fderiv_fderiv_single]

/-- `upwardGaussianHeat α` is jointly `C^k` (including `C^∞`) in space and time on `s ×ˢ univ`
whenever `0 < 1 - 4 * α * t` on `s` (in particular on `[0, (4 * α)⁻¹) × ℝⁿ` for `0 < α`). -/
theorem contDiffOn_uncurry_upwardGaussianHeat {s : Set ℝ} (α : ℝ)
    (hs : ∀ t ∈ s, 0 < 1 - 4 * α * t) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (Function.uncurry (upwardGaussianHeat (ι := ι) α)) (s ×ˢ univ) := by
  have hne : ∀ p ∈ s ×ˢ (univ : Set (EuclideanSpace ℝ ι)), 1 - 4 * α * p.1 ≠ 0 :=
    fun p hp ↦ (hs p.1 hp.1).ne'
  have hbase : ContDiffOn ℝ k (fun p : ℝ × EuclideanSpace ℝ ι ↦ 1 - 4 * α * p.1) (s ×ˢ univ) :=
    (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn
  have hpow := hbase.rpow_const_of_ne (p := -(Fintype.card ι : ℝ) / 2) hne
  have hnorm : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have hexp := ((((contDiff_const (c := α)).mul hnorm).contDiffOn).div hbase hne).exp
  exact (hpow.mul hexp).congr fun p _ ↦ upwardGaussianHeat_def α p.1 p.2

/-- For `0 < α` and `4 * α * T < 1`, `upwardGaussianHeat α` is continuous on `[0, T] × ℝⁿ`. -/
theorem continuousOn_uncurry_upwardGaussianHeat {α T : ℝ} (hα : 0 < α) (hT : 4 * α * T < 1) :
    ContinuousOn (Function.uncurry (upwardGaussianHeat (ι := ι) α)) (Icc 0 T ×ˢ univ) :=
  (contDiffOn_uncurry_upwardGaussianHeat α
    (fun _ ht ↦ by linarith [mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 4 * α)])
    (k := 0)).continuousOn

/-- For `0 < α` and `4 * α * T < 1`, `upwardGaussianHeat α` satisfies `HasTychonoffGrowthOn` on
`[0, T] × ℝⁿ`. -/
theorem hasTychonoffGrowthOn_upwardGaussianHeat {α T : ℝ} (hα : 0 < α) (hT : 4 * α * T < 1) :
    HasTychonoffGrowthOn (upwardGaussianHeat (ι := ι) α) T := by
  rw [hasTychonoffGrowthOn_iff]
  rcases lt_or_ge T 0 with hneg | _
  · exact ⟨0, le_rfl, 0, le_rfl, fun _ ht _ ↦ by linarith [ht.1, ht.2]⟩
  have hθT : 0 < 1 - 4 * α * T := by linarith
  set p : ℝ := (Fintype.card ι : ℝ) / 2
  have hp : 0 ≤ p := by simp only [p]; positivity
  refine ⟨(1 - 4 * α * T) ^ (-(Fintype.card ι : ℝ) / 2), by positivity,
    α / (1 - 4 * α * T), by positivity, fun t ht x ↦ ?_⟩
  have hθ_le : 1 - 4 * α * T ≤ 1 - 4 * α * t := by
    linarith [mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 4 * α)]
  have hθt : 0 < 1 - 4 * α * t := hθT.trans_le hθ_le
  rw [abs_of_pos (upwardGaussianHeat_pos hθt x), upwardGaussianHeat_def]
  have hpow_le : (1 - 4 * α * t) ^ (-(Fintype.card ι : ℝ) / 2) ≤
      (1 - 4 * α * T) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [show -(Fintype.card ι : ℝ) / 2 = -p by simp only [p]; ring,
      Real.rpow_neg hθt.le, Real.rpow_neg hθT.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hθT p) (Real.rpow_le_rpow hθT.le hθ_le hp)
  have hexp_le : Real.exp (α * ‖x‖ ^ 2 / (1 - 4 * α * t)) ≤
      Real.exp (α / (1 - 4 * α * T) * ‖x‖ ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) hθT hθ_le)
  exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)

/-- In positive spatial dimension (including `[Nontrivial ι]`), `upwardGaussianHeat α` (`0 < α`) is
not bounded above on `[0, T] × ℝⁿ` (`0 ≤ T`), showing that Tychonoff uniqueness strictly extends
bounded-solution uniqueness. -/
theorem not_bddAbove_upwardGaussianHeat [Nonempty ι] {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ¬ BddAbove (Function.uncurry (upwardGaussianHeat (ι := ι) α) '' (Icc 0 T ×ˢ univ)) := by
  rintro ⟨B, hB⟩
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ ι) zero_le_one
  set r : ℝ := (max B 0 + 1) / α + 1
  have hr₁ : 1 ≤ r := by linarith [show 0 ≤ (max B 0 + 1) / α by positivity]
  have hle : upwardGaussianHeat α 0 (r • e) ≤ B :=
    hB ⟨(0, r • e), ⟨⟨le_rfl, hT⟩, mem_univ _⟩, rfl⟩
  rw [upwardGaussianHeat_zero, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)] at hle
  have hr_sq : r ≤ r ^ 2 := by nlinarith
  have h1 : (max B 0 + 1) / α < r := by simp only [r]; linarith
  have h2 : max B 0 + 1 < α * r := by rwa [div_lt_iff₀ hα, mul_comm] at h1
  have hαr : max B 0 + 1 < α * r ^ 2 := h2.trans_le (mul_le_mul_of_nonneg_left hr_sq hα.le)
  linarith [Real.add_one_le_exp (α * r ^ 2), le_max_left B 0]

/-- **Finite-time blow-up at the critical Tychonoff horizon `t = (4 α)⁻¹`.** For `0 < α` and
nonempty `ι`, `upwardGaussianHeat α t 0 → +∞` as `t → ((4 * α)⁻¹)⁻`. -/
theorem tendsto_upwardGaussianHeat_origin_atTop [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t ↦ upwardGaussianHeat (ι := ι) α t 0) (𝓝[<] (4 * α)⁻¹) atTop := by
  simp only [upwardGaussianHeat_origin]
  have hexp_neg : -(Fintype.card ι : ℝ) / 2 < 0 := by
    linarith [show 0 < (Fintype.card ι : ℝ) from Nat.cast_pos.mpr Fintype.card_pos]
  have hθ : Tendsto (fun t : ℝ ↦ 1 - 4 * α * t) (𝓝[<] (4 * α)⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ 1 - 4 * α * t) := by fun_prop
      have hlim := (hcont.tendsto (4 * α)⁻¹).mono_left (nhdsWithin_le_nhds (s := Iio (4 * α)⁻¹))
      rwa [mul_inv_cancel₀ (by positivity : 4 * α ≠ 0), sub_self] at hlim
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < (4 * α)⁻¹)
      change 0 < 1 - 4 * α * t
      have h4α : 0 < 4 * α := by positivity
      have hmul := mul_lt_mul_of_pos_left ht h4α
      rw [mul_inv_cancel₀ h4α.ne'] at hmul; linarith
  exact (tendsto_rpow_neg_nhdsGT_zero hexp_neg).comp hθ

/-- **Pointwise finite-time blow-up at `t = (4 α)⁻¹` across all of `ℝⁿ`.** For `0 < α`, nonempty
`ι`, and every `x : EuclideanSpace ℝ ι`, `upwardGaussianHeat α t x → +∞` as `t → ((4 * α)⁻¹)⁻`. -/
theorem tendsto_upwardGaussianHeat_atTop [Nonempty ι] {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ upwardGaussianHeat (ι := ι) α t x) (𝓝[<] (4 * α)⁻¹) atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_upwardGaussianHeat_origin_atTop (ι := ι) hα)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < (4 * α)⁻¹)
  have h4α : 0 < 4 * α := by positivity
  have hmul := mul_lt_mul_of_pos_left ht h4α
  rw [mul_inv_cancel₀ h4α.ne'] at hmul
  have hden : 0 < 1 - 4 * α * t := by linarith
  rw [upwardGaussianHeat_origin, upwardGaussianHeat_def]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- **Finite-time blow-up at `t = (4 α)⁻¹` at every nonzero spatial point `x ≠ 0`** (covering
arbitrary finite index types `ι`, including `card ι = 0` vacuously). -/
theorem tendsto_upwardGaussianHeat_atTop_of_ne_zero {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    Tendsto (fun t ↦ upwardGaussianHeat (ι := ι) α t x) (𝓝[<] (4 * α)⁻¹) atTop := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (Subsingleton.elim x 0)
  exact tendsto_upwardGaussianHeat_atTop hα x

/-- **Tychonoff uniqueness characterization of `upwardGaussianHeat`.** For `0 < α` and
`4 * α * T < 1`, `upwardGaussianHeat α` is the unique classical solution of `∂ₜ u = Δ u` in the
two-sided Tychonoff growth class on `[0, T] × ℝⁿ` with initial datum `x ↦ exp (α * ‖x‖ ^ 2)`. -/
theorem eq_upwardGaussianHeat_of_hasTychonoffGrowthOn {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {α T : ℝ} (hα : 0 < α) (hT : 4 * α * T < 1)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hugrowth : HasTychonoffGrowthOn u T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x)
    (hinit : ∀ x, u 0 x = Real.exp (α * ‖x‖ ^ 2)) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = upwardGaussianHeat α t x := by
  have hden : ∀ ⦃t⦄, t ∈ Ioo 0 T → 0 < 1 - 4 * α * t := fun t ht ↦ by
    linarith [mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ 4 * α)]
  exact eq_of_deriv_eq_laplacian_of_hasTychonoffGrowthOn hucont
    (continuousOn_uncurry_upwardGaussianHeat hα hT) hugrowth
    (hasTychonoffGrowthOn_upwardGaussianHeat hα hT) hucd
    (fun _ _ _ ↦ (contDiff_upwardGaussianHeat α _).contDiffAt) hudiff
    (fun _ ht x ↦ differentiableAt_upwardGaussianHeat (hden ht) x) huheat
    (fun _ ht x ↦ deriv_upwardGaussianHeat_eq_laplacian (hden ht) x)
    (fun x ↦ (hinit x).trans (upwardGaussianHeat_zero α x).symm)

end UpwardGaussianHeat

end PDE

end TauCeti

end
