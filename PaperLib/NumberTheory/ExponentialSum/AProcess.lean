module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder

import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weyl--van der Corput $A$-Process for Graham--Kolesnik Exponent Pairs

This module establishes the shifted-difference monomial-scale stability lemma and the
Weyl--van der Corput $A$-process step for finite-order Graham--Kolesnik exponent pairs
(`CircleMethod.IsGKExponentPair`) in `CircleMethod`:

- **Shifted-difference monomial phase stability**
  (`CircleMethod.HasMonomialSmoothScaleOrder.shift_sub`):
  if $g$ satisfies `HasMonomialSmoothScaleOrder (P₁ + 1) g B h s A ε`, then for any integer shift
  $r \ge 1$ satisfying $\lfloor B + h \rfloor - r - \lfloor B \rfloor \ge 4$ and
  $\varepsilon + r (s + P_1) / B \le \varepsilon_1$, the forward difference
  $g_r(x) = g(x + r) - g(x)$ satisfies `HasMonomialSmoothScaleOrder P₁` on the interior integer
  subinterval $[B', B' + h']$ with $B' = \lfloor B \rfloor + 1$,
  $B' + h' = \lfloor B + h \rfloor - r - 1$, monomial exponent $s + 1$, derivative scale
  $r s A B^s (B')^{-(s + 1)}$, and tolerance $\varepsilon_1$.
- **Weyl--van der Corput $A$-process** (`CircleMethod.IsGKExponentPair.aProcess`): if
  $(\kappa, \lambda)$ is a Graham--Kolesnik exponent pair, then
  $$\left(\frac{\kappa}{2\kappa + 2},\; \frac{\kappa + \lambda + 1}{2\kappa + 2}\right)$$
  is also a Graham--Kolesnik exponent pair.
- **Iterated exponent-pair witnesses** (`CircleMethod.isGKExponentPair_one_sixth_two_thirds`,
  `CircleMethod.isGKExponentPair_one_fourteenth_eleven_fourteenths`): unconditional finite-order
  Graham--Kolesnik exponent pairs $A(1/2, 1/2) = (1/6, 2/3)$ and $A^2(1/2, 1/2) = (1/14, 11/14)$
  under standard Lean axioms.

## Main declarations

- `CircleMethod.HasMonomialSmoothScaleOrder.shift_sub`: finite-order $s$-monomial phase stability
  under integer forward differencing on an interior shifted subinterval.
- `CircleMethod.IsGKExponentPair.aProcess`: Weyl--van der Corput $A$-process step for
  `CircleMethod.IsGKExponentPair`.
- `CircleMethod.isGKExponentPair_one_sixth_two_thirds`: witness for
  `IsGKExponentPair (1 / 6) (2 / 3)`.
- `CircleMethod.isGKExponentPair_one_fourteenth_eleven_fourteenths`: witness for
  `IsGKExponentPair (1 / 14) (11 / 14)`.

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Shifted-difference monomial phase stability -/

section ShiftSub

private lemma contDiffAt_iteratedDeriv_top {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ⊤ g t) :
    ∀ k : ℕ, ContDiffAt ℝ ⊤ (iteratedDeriv k g) t
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiffAt_iteratedDeriv_top hg k).derivWithin (by simp)

private lemma rpow_neg_shift_sub_abs_le {B x t r q : ℝ}
    (hB : 0 < B) (hBx : B < x) (hxt : x ≤ t) (htr : t ≤ x + r) (hq : 0 ≤ q) :
    |t ^ (-q) - x ^ (-q)| ≤ r * q / B * x ^ (-q) := by
  have hx_pos : 0 < x := hB.trans hBx
  rcases hxt.eq_or_lt with rfl | hlt
  · simp only [sub_self, abs_zero]
    have hr0 : 0 ≤ r := by linarith
    exact mul_nonneg (div_nonneg (mul_nonneg hr0 hq) hB.le) (Real.rpow_nonneg hx_pos.le _)
  · have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (-q)) (Set.Icc x t) := fun y hy ↦
      (Real.hasDerivAt_rpow_const
        (Or.inl (hx_pos.trans_le hy.1).ne')).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo x t,
        HasDerivAt (fun z : ℝ ↦ z ^ (-q)) ((-q) * y ^ (-q - 1)) y := fun y hy ↦
      Real.hasDerivAt_rpow_const (Or.inl (hx_pos.trans hy.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (-q))
      (fun y ↦ (-q) * y ^ (-q - 1)) hlt hcont hderiv
    have hdiff : t ^ (-q) - x ^ (-q) = (-q) * ξ ^ (-q - 1) * (t - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hξ_pow : ξ ^ (-q - 1) ≤ x ^ (-q - 1) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hξ.1.le (by linarith)
    have hx_pow_eq : x ^ (-q - 1) = x⁻¹ * x ^ (-q) := by
      rw [show -q - 1 = -1 + -q by ring, Real.rpow_add hx_pos, Real.rpow_neg_one]
    have hx_inv : x⁻¹ ≤ B⁻¹ := inv_anti₀ hB hBx.le
    have hξ_pos : 0 < ξ ^ (-q - 1) := Real.rpow_pos_of_pos (hx_pos.trans hξ.1) _
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg hq, abs_of_pos hξ_pos,
      abs_of_pos (sub_pos.mpr hlt)]
    have hbound1 : q * ξ ^ (-q - 1) ≤ q * (B⁻¹ * x ^ (-q)) := by
      refine mul_le_mul_of_nonneg_left (hξ_pow.trans ?_) hq
      rw [hx_pow_eq]
      exact mul_le_mul_of_nonneg_right hx_inv (Real.rpow_nonneg hx_pos.le _)
    have htx : t - x ≤ r := by linarith
    calc q * ξ ^ (-q - 1) * (t - x)
        ≤ q * (B⁻¹ * x ^ (-q)) * r :=
          mul_le_mul hbound1 htx (sub_pos.mpr hlt).le
            (mul_nonneg hq (mul_nonneg (inv_nonneg.mpr hB.le) (Real.rpow_nonneg hx_pos.le _)))
      _ = r * q / B * x ^ (-q) := by rw [div_eq_mul_inv]; ring

private lemma prod_range_succ_shift (s : ℝ) (p : ℕ) :
    ∏ i ∈ Finset.range (p + 1), (s + (i : ℝ)) = s * ∏ i ∈ Finset.range p, (s + 1 + (i : ℝ)) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring

/-- Shifted-difference stability of `CircleMethod.HasMonomialSmoothScaleOrder`: if $g$ satisfies
the $s$-monomial phase condition to order $P_1 + 1$ on $[B, B + h]$ ($B > 0$, $A \ge 0$,
$\varepsilon \ge 0$), and $r \ge 1$ is an integer shift satisfying
$\lfloor B + h \rfloor - r - \lfloor B \rfloor \ge 4$ and
$\varepsilon + r (s + P_1) / B \le \varepsilon_1$, then the difference
$x \mapsto g(x + r) - g(x)$ satisfies `HasMonomialSmoothScaleOrder` of order $P_1$ on the interior
interval $[B', B' + h']$ where $B' = \lfloor B \rfloor + 1$ and
$B' + h' = \lfloor B + h \rfloor - r - 1$, with exponent $s + 1$, derivative scale
$r s A B^s (B')^{-(s + 1)}$, and tolerance $\varepsilon_1$. -/
theorem HasMonomialSmoothScaleOrder.shift_sub {P₁ r : ℕ} {g : ℝ → ℝ} {B h s A ε ε₁ : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hr : 1 ≤ r)
    (hgap : 4 ≤ ⌊B + h⌋₊ - r - ⌊B⌋₊)
    (htol : ε + (r : ℝ) * (s + (P₁ : ℝ)) / B ≤ ε₁)
    (hg : HasMonomialSmoothScaleOrder (P₁ + 1) g B h s A ε) :
    HasMonomialSmoothScaleOrder P₁ (fun x ↦ g (x + (r : ℝ)) - g x)
      ((⌊B⌋₊ : ℝ) + 1) (((⌊B + h⌋₊ - r - 1 : ℕ) : ℝ) - ((⌊B⌋₊ : ℝ) + 1))
      (s + 1) ((r : ℝ) * s * A * B ^ s * ((⌊B⌋₊ : ℝ) + 1) ^ (-(s + 1))) ε₁ := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  set M₀ : ℕ := ⌊B⌋₊
  set N : ℕ := ⌊B + h⌋₊
  set B' : ℝ := (M₀ : ℝ) + 1
  set h' : ℝ := ((N - r - 1 : ℕ) : ℝ) - B'
  set g_r : ℝ → ℝ := fun x ↦ g (x + (r : ℝ)) - g x
  set A_r : ℝ := (r : ℝ) * s * A * B ^ s * B' ^ (-(s + 1))
  have hM₀_r_N : M₀ + r + 4 ≤ N := by omega
  have hBh_nn : 0 ≤ B + h := by
    by_contra! hneg
    have hfl0 : N = 0 := Nat.floor_of_nonpos hneg.le
    omega
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le hBh_nn
  have hB_lt_B' : B < B' := Nat.lt_floor_add_one B
  have hB'_pos : 0 < B' := hB.trans hB_lt_B'
  have hB'_h'_eq : B' + h' = ((N - r - 1 : ℕ) : ℝ) := by dsimp [h']; ring
  have h_top_lt : B' + h' + (r : ℝ) < B + h := by
    rw [hB'_h'_eq]
    have hnat : (N - r - 1 : ℕ) + r = N - 1 := by omega
    have hcast : ((N - r - 1 : ℕ) : ℝ) + (r : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    linarith
  have hsub_Ioo : ∀ x ∈ Set.Icc B' (B' + h'), ∀ t ∈ Set.Icc x (x + (r : ℝ)),
      t ∈ Set.Ioo B (B + h) := fun x hx t ht ↦
    ⟨lt_of_lt_of_le (hB_lt_B'.trans_le hx.1) ht.1,
      lt_of_le_of_lt (ht.2.trans (add_le_add hx.2 le_rfl)) h_top_lt⟩
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hcd_at : ∀ t ∈ Set.Ioo B (B + h), ContDiffAt ℝ ⊤ g t :=
    fun t ht ↦ hcd.contDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hcd_gr : ContDiffOn ℝ ⊤ g_r (Set.Icc B' (B' + h')) := fun x hx ↦ by
    have hx0 : x ∈ Set.Ioo B (B + h) := hsub_Ioo x hx x ⟨le_rfl, by linarith⟩
    have hxr : x + (r : ℝ) ∈ Set.Ioo B (B + h) := hsub_Ioo x hx (x + (r : ℝ)) ⟨by linarith, le_rfl⟩
    have h1 : ContDiffAt ℝ ⊤ (fun t ↦ g (t + (r : ℝ))) x :=
      (hcd_at (x + (r : ℝ)) hxr).comp x (contDiffAt_id.add contDiffAt_const)
    exact (h1.sub (hcd_at x hx0)).contDiffWithinAt
  have hneg_σ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  refine hasMonomialSmoothScaleOrder_iff.mpr ⟨by linarith, hcd_gr, -σ, hneg_σ, fun p hp x hx ↦ ?_⟩
  have hx_mem : x ∈ Set.Ioo B (B + h) := hsub_Ioo x hx x ⟨le_rfl, by linarith⟩
  have hxr_mem : x + (r : ℝ) ∈ Set.Ioo B (B + h) :=
    hsub_Ioo x hx (x + (r : ℝ)) ⟨by linarith, le_rfl⟩
  have hcd_shift : ContDiffAt ℝ (p + 1 : ℕ) (fun t ↦ g (t + (r : ℝ))) x :=
    ((hcd_at (x + (r : ℝ)) hxr_mem).comp x (contDiffAt_id.add contDiffAt_const)).of_le le_top
  have hcd_x : ContDiffAt ℝ (p + 1 : ℕ) g x := (hcd_at x hx_mem).of_le le_top
  have hderiv_sub : iteratedDeriv (p + 1) g_r x =
      iteratedDeriv (p + 1) g (x + (r : ℝ)) - iteratedDeriv (p + 1) g x := by
    have h1 := iteratedDeriv_fun_sub hcd_shift hcd_x
    have h2 := congrFun (iteratedDeriv_comp_add_const (p + 1) g (r : ℝ)) x
    dsimp [g_r]
    rw [h1, h2]
  have hF_cd : ContDiffOn ℝ 1 (iteratedDeriv (p + 1) g) (Set.Icc x (x + (r : ℝ))) := fun t ht ↦
    ((contDiffAt_iteratedDeriv_top (hcd_at t (hsub_Ioo x hx t ht)) (p + 1)).of_le
      le_top).contDiffWithinAt
  have hftc : ∫ t in x..(x + (r : ℝ)), iteratedDeriv (p + 2) g t =
      iteratedDeriv (p + 1) g (x + (r : ℝ)) - iteratedDeriv (p + 1) g x := by
    have hsucc : deriv (iteratedDeriv (p + 1) g) = iteratedDeriv (p + 2) g :=
      (iteratedDeriv_succ (n := p + 1) (f := g)).symm
    rw [← hsucc]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc hF_cd (by linarith)
  have hAr_eq : A_r * B' ^ (s + 1) = (r : ℝ) * s * A * B ^ s := by
    dsimp [A_r]
    rw [mul_assoc ((r : ℝ) * s * A * B ^ s), ← Real.rpow_add hB'_pos,
      neg_add_cancel, Real.rpow_zero, mul_one]
  set Q : ℝ := ∏ i ∈ Finset.range p, (s + 1 + (i : ℝ))
  set M_const : ℝ := Q * (s * (A * B ^ s))
  set c : ℝ := (-σ) * (-1 : ℝ) ^ p * M_const * x ^ (-(s + 1 + (p : ℝ)))
  have hc_int : ∫ _ in x..(x + (r : ℝ)), c =
      (-σ) * (-1 : ℝ) ^ p * Q * (A_r * B' ^ (s + 1)) * x ^ (-(s + 1 + (p : ℝ))) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, hAr_eq]
    dsimp [c, M_const]
    ring
  have hint_g2 : IntervalIntegrable (iteratedDeriv (p + 2) g) MeasureTheory.volume
      x (x + (r : ℝ)) :=
    (ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht ↦
      (contDiffAt_iteratedDeriv_top (hcd_at t (hsub_Ioo x hx t ht)) (p + 2)).continuousAt
        |>.continuousWithinAt)
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) MeasureTheory.volume x (x + (r : ℝ)) :=
    continuousOn_const.intervalIntegrable_of_Icc (by linarith)
  have hdiff_eq : iteratedDeriv (p + 1) g_r x -
      (-σ) * (-1 : ℝ) ^ p * Q * (A_r * B' ^ (s + 1)) * x ^ (-(s + 1 + (p : ℝ))) =
      ∫ t in x..(x + (r : ℝ)), (iteratedDeriv (p + 2) g t - c) := by
    rw [hderiv_sub, ← hftc, ← hc_int, intervalIntegral.integral_sub hint_g2 hint_c]
  have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun i _ ↦ by positivity
  have hM_const_nn : 0 ≤ M_const :=
    mul_nonneg hQ_nn (mul_nonneg hs.le (mul_nonneg hA (Real.rpow_nonneg hB.le s)))
  have hσ_abs : |(-σ) * (-1 : ℝ) ^ p| = 1 := by
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rcases hσ with rfl | rfl <;> simp
  have hBx : B < x := hB_lt_B'.trans_le hx.1
  have hx_pos : 0 < x := hB.trans hBx
  have hsp_le : s + 1 + (p : ℝ) ≤ s + (P₁ : ℝ) := by
    have : (p : ℝ) + 1 ≤ (P₁ : ℝ) := by exact_mod_cast hp
    linarith
  have hintegrand_bd : ∀ t ∈ Set.uIoc x (x + (r : ℝ)),
      ‖iteratedDeriv (p + 2) g t - c‖ ≤ ε₁ * M_const * x ^ (-(s + 1 + (p : ℝ))) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : x ≤ x + (r : ℝ))] at ht
    have ht_Icc : t ∈ Set.Icc x (x + (r : ℝ)) := ⟨ht.1.le, ht.2⟩
    have ht_Ioo : t ∈ Set.Ioo B (B + h) := hsub_Ioo x hx t ht_Icc
    have hbd_t := hbd (p + 1) (by omega) t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    have hmain_t : σ * (-1 : ℝ) ^ (p + 1) * (∏ i ∈ Finset.range (p + 1), (s + (i : ℝ))) *
          (A * B ^ s) * t ^ (-(s + ((p + 1 : ℕ) : ℝ))) =
        (-σ) * (-1 : ℝ) ^ p * M_const * t ^ (-(s + 1 + (p : ℝ))) := by
      rw [prod_range_succ_shift s p, pow_succ', Nat.cast_succ]
      dsimp [M_const, Q]
      ring_nf
    have hrhs_t : ε * (∏ i ∈ Finset.range (p + 1), (s + (i : ℝ))) *
          (A * B ^ s) * t ^ (-(s + ((p + 1 : ℕ) : ℝ))) =
        ε * M_const * t ^ (-(s + 1 + (p : ℝ))) := by
      rw [prod_range_succ_shift s p, Nat.cast_succ]
      dsimp [M_const, Q]
      ring_nf
    have h1 : |iteratedDeriv (p + 2) g t -
        (-σ) * (-1 : ℝ) ^ p * M_const * t ^ (-(s + 1 + (p : ℝ)))| ≤
        ε * M_const * x ^ (-(s + 1 + (p : ℝ))) := by
      rw [hmain_t, hrhs_t] at hbd_t
      have ht_le_x : t ^ (-(s + 1 + (p : ℝ))) ≤ x ^ (-(s + 1 + (p : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hx_pos ht.1.le (by linarith [Nat.cast_nonneg (α := ℝ) p])
      refine hbd_t.trans ?_
      exact mul_le_mul_of_nonneg_left ht_le_x (mul_nonneg hε0 hM_const_nn)
    have h2 : |(-σ) * (-1 : ℝ) ^ p * M_const * t ^ (-(s + 1 + (p : ℝ))) - c| ≤
        ((r : ℝ) * (s + (P₁ : ℝ)) / B) * M_const * x ^ (-(s + 1 + (p : ℝ))) := by
      dsimp [c]
      rw [show (-σ) * (-1 : ℝ) ^ p * M_const * t ^ (-(s + 1 + (p : ℝ))) -
          (-σ) * (-1 : ℝ) ^ p * M_const * x ^ (-(s + 1 + (p : ℝ))) =
        ((-σ) * (-1 : ℝ) ^ p) * (M_const *
          (t ^ (-(s + 1 + (p : ℝ))) - x ^ (-(s + 1 + (p : ℝ))))) by ring,
        abs_mul, hσ_abs, one_mul, abs_mul, abs_of_nonneg hM_const_nn]
      have hmvt := rpow_neg_shift_sub_abs_le hB hBx ht.1.le ht.2
        (by linarith [Nat.cast_nonneg (α := ℝ) p] : 0 ≤ s + 1 + (p : ℝ))
      have hr_le : (r : ℝ) * (s + 1 + (p : ℝ)) / B ≤ (r : ℝ) * (s + (P₁ : ℝ)) / B := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsp_le hr_nn) hB.le
      calc M_const * |t ^ (-(s + 1 + (p : ℝ))) - x ^ (-(s + 1 + (p : ℝ)))|
          ≤ M_const * ((r : ℝ) * (s + 1 + (p : ℝ)) / B * x ^ (-(s + 1 + (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left hmvt hM_const_nn
        _ ≤ M_const * ((r : ℝ) * (s + (P₁ : ℝ)) / B * x ^ (-(s + 1 + (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr_le (Real.rpow_nonneg hx_pos.le _)) hM_const_nn
        _ = ((r : ℝ) * (s + (P₁ : ℝ)) / B) * M_const * x ^ (-(s + 1 + (p : ℝ))) := by ring
    have htri := abs_sub_le (iteratedDeriv (p + 2) g t)
      ((-σ) * (-1 : ℝ) ^ p * M_const * t ^ (-(s + 1 + (p : ℝ)))) c
    have hsum : (ε + (r : ℝ) * (s + (P₁ : ℝ)) / B) * M_const * x ^ (-(s + 1 + (p : ℝ))) ≤
        ε₁ * M_const * x ^ (-(s + 1 + (p : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htol hM_const_nn)
        (Real.rpow_nonneg hx_pos.le _)
    rw [Real.norm_eq_abs]
    linarith
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hintegrand_bd
  rw [Real.norm_eq_abs, ← hdiff_eq, add_sub_cancel_left, abs_of_nonneg hr_nn] at hnorm_int
  refine hnorm_int.trans_eq ?_
  dsimp [M_const, Q]
  rw [hAr_eq]
  ring

end ShiftSub

/-! ### Weyl--van der Corput $A$-process for Graham--Kolesnik exponent pairs -/

section AProcess

private lemma sum_Ico_inv_le_one_add_log {H : ℕ} (hH : 1 ≤ H) :
    ∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹ ≤ 1 + Real.log H := by
  rcases eq_or_lt_of_le hH with rfl | hH2
  · simp
  have hsub : Finset.Ico 1 H = Finset.Icc 1 (H - 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hsub]
  have hharm : (∑ r ∈ Finset.Icc 1 (H - 1), (r : ℝ)⁻¹) = (harmonic (H - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  have h1 : (harmonic (H - 1) : ℝ) ≤ 1 + Real.log ((H - 1 : ℕ) : ℝ) :=
    harmonic_le_one_add_log (H - 1)
  have h2 : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le H 1)
  linarith

private lemma sum_Ico_rpow_le {H : ℕ} {κ : ℝ} (hH : 1 ≤ H) (hκ : 0 ≤ κ) :
    ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ ≤ (H : ℝ) ^ (κ + 1) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ
      ≤ ∑ _r ∈ Finset.Ico 1 H, (H : ℝ) ^ κ := Finset.sum_le_sum fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        exact Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast hr.2.le) hκ
    _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) ^ κ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (H : ℝ) * (H : ℝ) ^ κ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1)
          (Real.rpow_nonneg hH_pos.le κ)
    _ = (H : ℝ) ^ (κ + 1) := by
        rw [Real.rpow_add_one hH_pos.ne', mul_comm]

private lemma norm_sum_Ioc_shift_sub_le (g : ℝ → ℝ) {M₀ N r : ℕ} (hgap : 4 ≤ N - r - M₀) :
    ‖∑ m ∈ Finset.Ioc M₀ (N - r), stdExp (g (m + r : ℕ)) * star (stdExp (g m))‖ ≤
      2 + ‖∑ m ∈ Finset.Ioc (M₀ + 1) (N - r - 1), stdExp (g ((m : ℝ) + (r : ℝ)) - g m)‖ := by
  have hMrN : M₀ + r + 4 ≤ N := by omega
  have hpart : Finset.Ioc M₀ (N - r) =
      insert (M₀ + 1) (insert (N - r) (Finset.Ioc (M₀ + 1) (N - r - 1))) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hmem1 : M₀ + 1 ∉ insert (N - r) (Finset.Ioc (M₀ + 1) (N - r - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
  have hmem2 : N - r ∉ Finset.Ioc (M₀ + 1) (N - r - 1) := by
    simp only [Finset.mem_Ioc]; omega
  have hrewrite : ∀ m : ℕ,
      stdExp (g (m + r : ℕ)) * star (stdExp (g m)) = stdExp (g ((m : ℝ) + (r : ℝ)) - g m) :=
    fun m ↦ by rw [star_stdExp, ← stdExp_add, Nat.cast_add, sub_eq_add_neg]
  rw [hpart, Finset.sum_insert hmem1, Finset.sum_insert hmem2]
  have hnorm1 : ‖stdExp (g ((M₀ + 1 : ℕ) + r : ℕ)) * star (stdExp (g (M₀ + 1 : ℕ)))‖ = 1 := by
    rw [norm_mul, norm_star, norm_stdExp, norm_stdExp, mul_one]
  have hnorm2 : ‖stdExp (g ((N - r : ℕ) + r : ℕ)) * star (stdExp (g (N - r : ℕ)))‖ = 1 := by
    rw [norm_mul, norm_star, norm_stdExp, norm_stdExp, mul_one]
  have hsum_eq : ∑ m ∈ Finset.Ioc (M₀ + 1) (N - r - 1),
        stdExp (g (m + r : ℕ)) * star (stdExp (g m)) =
      ∑ m ∈ Finset.Ioc (M₀ + 1) (N - r - 1), stdExp (g ((m : ℝ) + (r : ℝ)) - g m) :=
    Finset.sum_congr rfl fun m _ ↦ hrewrite m
  have htri1 := norm_add_le
    (stdExp (g ((M₀ + 1 : ℕ) + r : ℕ)) * star (stdExp (g (M₀ + 1 : ℕ))))
    (stdExp (g ((N - r : ℕ) + r : ℕ)) * star (stdExp (g (N - r : ℕ))) +
      ∑ m ∈ Finset.Ioc (M₀ + 1) (N - r - 1), stdExp (g (m + r : ℕ)) * star (stdExp (g m)))
  have htri2 := norm_add_le
    (stdExp (g ((N - r : ℕ) + r : ℕ)) * star (stdExp (g (N - r : ℕ))))
    (∑ m ∈ Finset.Ioc (M₀ + 1) (N - r - 1), stdExp (g (m + r : ℕ)) * star (stdExp (g m)))
  rw [hnorm1, hsum_eq] at htri1
  rw [hnorm2, hsum_eq] at htri2
  rw [hsum_eq]
  linarith

private lemma aProcess_small_A_case {κ lam s ε : ℝ} {P : ℕ}
    (hκ0 : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam) (hs : 0 < s) (hP : 2 ≤ P)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {B h A : ℝ} {g : ℝ → ℝ}
    (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε)
    (hA_le : A ≤ max 1 (Real.log (2 * B))) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      ((18 * ((1 + ε) * s) + 112 * (1 + ε)) /
          Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
        1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3) *
        max 1 ((2 ^ (lam / (κ + 1)) / (lam / (κ + 1))) ^ (1 / 2 : ℝ)) *
        (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2)) + A⁻¹) := by
  set κ' : ℝ := κ / (2 * κ + 2)
  set lam' : ℝ := (κ + lam + 1) / (2 * κ + 2)
  set δ : ℝ := lam / (κ + 1)
  set K_vdc : ℝ :=
    (18 * ((1 + ε) * s) + 112 * (1 + ε)) / Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
      1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3
  set K_log : ℝ := max 1 ((2 ^ δ / δ) ^ (1 / 2 : ℝ))
  have hc12_pos : 0 < (1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)) hs
  have hc11_pos : 0 < (1 - ε) * (2 : ℝ) ^ (-s) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)
  have hKvdc_nn : 0 ≤ K_vdc := by dsimp [K_vdc]; positivity
  have hKlog_ge1 : 1 ≤ K_log := le_max_left _ _
  have h2κ2_pos : 0 < 2 * κ + 2 := by linarith
  have hκ'_nn : 0 ≤ κ' := div_nonneg hκ0 h2κ2_pos.le
  have hκ'_le_half : κ' ≤ 1 / 2 := (div_le_div_iff₀ h2κ2_pos zero_lt_two).mpr (by linarith)
  have hhalf_le_lam' : 1 / 2 ≤ lam' := (div_le_div_iff₀ zero_lt_two h2κ2_pos).mpr (by linarith)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  have hvdc := norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder hP hB hh1 hhB hA
    hε0 hε1 hg
  have hAB_le : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ ≤ K_log * (A ^ κ' * B ^ lam' + A⁻¹) := by
    have hAinv_le : A⁻¹ ≤ K_log * A⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hA.le) hKlog_ge1
    rcases le_or_gt A 1 with hA1 | hA1
    · have hApow : A ^ (1 / 2 : ℝ) ≤ A ^ κ' := Real.rpow_le_rpow_of_exponent_ge hA hA1 hκ'_le_half
      have hBpow : B ^ (1 / 2 : ℝ) ≤ B ^ lam' := Real.rpow_le_rpow_of_exponent_le hB hhalf_le_lam'
      have hmul : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ A ^ κ' * B ^ lam' :=
        mul_le_mul hApow hBpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hA.le _)
      have hmul2 : A ^ κ' * B ^ lam' ≤ K_log * (A ^ κ' * B ^ lam') :=
        le_mul_of_one_le_left (by positivity) hKlog_ge1
      linarith
    · have hlog_pos : 0 < Real.log (2 * B) := Real.log_pos (by linarith)
      have hA_log : A ≤ Real.log (2 * B) := by
        rcases le_total 1 (Real.log (2 * B)) with h1 | h1
        · rwa [max_eq_right h1] at hA_le
        · rw [max_eq_left h1] at hA_le; linarith
      have hlog_rpow : Real.log (2 * B) ≤ (2 * B) ^ δ / δ :=
        Real.log_le_rpow_div (by linarith) hδ_pos
      have hAhalf : A ^ (1 / 2 : ℝ) ≤ ((2 * B) ^ δ / δ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hA.le (hA_log.trans hlog_rpow) (by norm_num)
      have hpow_eq : ((2 * B) ^ δ / δ) ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) =
          (2 ^ δ / δ) ^ (1 / 2 : ℝ) * B ^ lam' := by
        have hB_pos : 0 < B := by linarith
        rw [Real.mul_rpow zero_le_two hB_pos.le, mul_div_right_comm,
          Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two δ) hδ_pos.le)
            (Real.rpow_nonneg hB_pos.le δ),
          mul_assoc, ← Real.rpow_mul hB_pos.le, ← Real.rpow_add hB_pos]
        congr 2
        dsimp [δ, lam']
        field_simp
        ring
      have hAκ'_ge1 : 1 ≤ A ^ κ' := Real.one_le_rpow hA1.le hκ'_nn
      have hB_lam_nn : 0 ≤ B ^ lam' := Real.rpow_nonneg (by linarith) _
      have h1 : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ (2 ^ δ / δ) ^ (1 / 2 : ℝ) * B ^ lam' :=
        (mul_le_mul_of_nonneg_right hAhalf (Real.rpow_nonneg (by linarith) _)).trans_eq hpow_eq
      have h2 : (2 ^ δ / δ) ^ (1 / 2 : ℝ) * B ^ lam' ≤ K_log * B ^ lam' :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hB_lam_nn
      have h3 : K_log * B ^ lam' ≤ K_log * (A ^ κ' * B ^ lam') :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB_lam_nn hAκ'_ge1)
          (zero_le_one.trans hKlog_ge1)
      linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
      ≤ K_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := hvdc
    _ ≤ K_vdc * (K_log * (A ^ κ' * B ^ lam' + A⁻¹)) :=
        mul_le_mul_of_nonneg_left hAB_le hKvdc_nn
    _ = K_vdc * K_log * (A ^ κ' * B ^ lam' + A⁻¹) := by ring

private lemma aProcess_vdc_branch {κ lam s ε ε₁ C₁ η : ℝ} {P₁ : ℕ}
    (hκ0 : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam) (hs : 0 < s)
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ ε₁ / 3) (hη_le : η ≤ ε₁ / (3 * (s + (P₁ : ℝ))))
    (hC₁ : 0 < C₁)
    (hbound₁ : ∀ (B' h' A' : ℝ) (g' : ℝ → ℝ),
      1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' → HasMonomialSmoothScaleOrder P₁ g' B' h' (s + 1) A' ε₁ →
        ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, stdExp (g' n)‖ ≤ C₁ * (A' ^ κ * B' ^ lam + A'⁻¹))
    {B h A : ℝ} {g : ℝ → ℝ}
    (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA1 : 1 < A) (hlog_lt_A : Real.log (2 * B) < A)
    (hg : HasMonomialSmoothScaleOrder (P₁ + 1) g B h s A ε)
    (hη4 : η ≤ 1 / 4)
    (hH_ge4 : 4 ≤ ⌊(B ^ (1 + κ - lam) / A ^ κ) ^ (1 / (κ + 1))⌋₊)
    (hH_le_ηB : ((⌊(B ^ (1 + κ - lam) / A ^ κ) ^ (1 / (κ + 1))⌋₊ : ℝ)) ≤ η * B)
    (hgap_big : 2 * ⌊(B ^ (1 + κ - lam) / A ^ κ) ^ (1 / (κ + 1))⌋₊ < ⌊B + h⌋₊ - ⌊B⌋₊) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      Real.sqrt (24 + 6 * C₁ * s ^ κ * (2 : ℝ) ^ lam + 24 * C₁ * (2 : ℝ) ^ (s + 1) / s) *
        (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2)) + A⁻¹) := by
  set M₀ : ℕ := ⌊B⌋₊
  set N : ℕ := ⌊B + h⌋₊
  set H_real : ℝ := (B ^ (1 + κ - lam) / A ^ κ) ^ (1 / (κ + 1))
  set H : ℕ := ⌊H_real⌋₊
  set κ' : ℝ := κ / (2 * κ + 2)
  set lam' : ℝ := (κ + lam + 1) / (2 * κ + 2)
  have hB_pos : 0 < B := by linarith
  have hA_pos : 0 < A := by linarith
  have hκ1_pos : 0 < κ + 1 := by linarith
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hH_real_pos : 0 < H_real :=
    Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hB_pos _) (Real.rpow_pos_of_pos hA_pos _)) _
  have hH_real_eq : H_real = B ^ ((1 + κ - lam) / (κ + 1)) * A ^ (-κ / (κ + 1)) := by
    dsimp [H_real]
    rw [div_eq_mul_inv,
      Real.mul_rpow (Real.rpow_nonneg hB_pos.le _)
        (inv_nonneg.mpr (Real.rpow_nonneg hA_pos.le _)),
      ← Real.rpow_neg hA_pos.le, ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA_pos.le]
    congr 2 <;> ring
  have hB2_Hreal : B ^ 2 / H_real = (A ^ κ' * B ^ lam') ^ 2 := by
    have hinv_H : H_real⁻¹ = B ^ (-((1 + κ - lam) / (κ + 1))) * A ^ (κ / (κ + 1)) := by
      rw [hH_real_eq, mul_inv, ← Real.rpow_neg hB_pos.le, ← Real.rpow_neg hA_pos.le,
        neg_div, neg_neg]
    rw [div_eq_mul_inv, hinv_H, ← Real.rpow_natCast B 2, Nat.cast_ofNat,
      mul_pow, ← Real.rpow_natCast (A ^ κ') 2, ← Real.rpow_natCast (B ^ lam') 2,
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le]
    have hB_exp : B ^ (2 : ℝ) * B ^ (-((1 + κ - lam) / (κ + 1))) = B ^ (lam' * 2) := by
      rw [← Real.rpow_add hB_pos]
      congr 1; dsimp [lam']; field_simp; ring
    calc B ^ (2 : ℝ) * (B ^ (-((1 + κ - lam) / (κ + 1))) * A ^ (κ / (κ + 1)))
        = A ^ (κ / (κ + 1)) * (B ^ (2 : ℝ) * B ^ (-((1 + κ - lam) / (κ + 1)))) := by ring
      _ = A ^ (κ' * 2) * B ^ (lam' * 2) := by
          rw [hB_exp]; congr 2; dsimp [κ']; field_simp
  have hH_lt : H_real ≤ 2 * (H : ℝ) := by
    have h1 : H_real < (H : ℝ) + 1 := Nat.lt_floor_add_one H_real
    have h2 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    linarith
  have hB2_H : B ^ 2 / (H : ℝ) ≤ 2 * (A ^ κ' * B ^ lam') ^ 2 := by
    rw [← hB2_Hreal]
    calc B ^ 2 / (H : ℝ)
        = (B ^ 2 / H_real) * (H_real / (H : ℝ)) := by field_simp [hH_pos.ne', hH_real_pos.ne']
      _ ≤ (B ^ 2 / H_real) * 2 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hH_pos).mpr hH_lt) (by positivity)
      _ = 2 * (B ^ 2 / H_real) := by ring
  have hB_le_sq : B ≤ (A ^ κ' * B ^ lam') ^ 2 := by
    have hA_ge1 : 1 ≤ (A ^ κ') ^ 2 :=
      one_le_pow₀ (Real.one_le_rpow hA1.le (div_nonneg hκ0 (by linarith)))
    have hlam'_ge_half : 1 / 2 ≤ lam' :=
      (div_le_div_iff₀ zero_lt_two (by linarith)).mpr (by linarith)
    have hB_half : B ^ (1 / 2 : ℝ) ≤ B ^ lam' := Real.rpow_le_rpow_of_exponent_le hB hlam'_ge_half
    have hB_sq : B ≤ (B ^ lam') ^ 2 := by
      calc B = (B ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
        _ ≤ (B ^ lam') ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hB_pos.le _) hB_half 2
    rw [mul_pow]
    exact hB_sq.trans (le_mul_of_one_le_left (sq_nonneg _) hA_ge1)
  have hN_le_2B : ((N - M₀ : ℕ) : ℝ) ≤ 2 * B := by
    have hN_le : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have h1 : ((N - M₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N M₀
    linarith
  have hH_le_B : (H : ℝ) ≤ B := hH_le_ηB.trans (by nlinarith [hη4, hB_pos])
  have hpref_le : (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) ≤ 3 * B / (H : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hH_pos.le
  have hdiag_le : (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
      ∑ n ∈ Finset.Ioc M₀ N, ‖stdExp (g n)‖ ^ 2 ≤ 12 * (A ^ κ' * B ^ lam') ^ 2 := by
    have hsum1 : ∑ n ∈ Finset.Ioc M₀ N, ‖stdExp (g n)‖ ^ 2 = ((N - M₀ : ℕ) : ℝ) := by
      simp [norm_stdExp, Nat.card_Ioc]
    rw [hsum1]
    calc (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) * ((N - M₀ : ℕ) : ℝ)
        ≤ (3 * B / (H : ℝ)) * (2 * B) :=
          mul_le_mul hpref_le hN_le_2B (Nat.cast_nonneg _) (by positivity)
      _ = 6 * (B ^ 2 / (H : ℝ)) := by ring
      _ ≤ 6 * (2 * (A ^ κ' * B ^ lam') ^ 2) := mul_le_mul_of_nonneg_left hB2_H (by norm_num)
      _ = 12 * (A ^ κ' * B ^ lam') ^ 2 := by ring
  have hr_bd : ∀ r ∈ Finset.Ico 1 H,
      (∑ m ∈ Finset.Ioc M₀ (N - r), stdExp (g (m + r : ℕ)) * star (stdExp (g m))).re ≤
        2 + C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) +
          C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    have hr1 : 1 ≤ r := hr.1
    have hr_lt_H : r < H := hr.2
    have hgap : 4 ≤ N - r - M₀ := by omega
    have hr_le_ηB : (r : ℝ) ≤ η * B :=
      (show (r : ℝ) ≤ (H : ℝ) by exact_mod_cast hr_lt_H.le).trans hH_le_ηB
    have htol : ε + (r : ℝ) * (s + (P₁ : ℝ)) / B ≤ ε₁ := by
      have hsP_pos : 0 < s + (P₁ : ℝ) := by positivity
      have h1 : (r : ℝ) * (s + (P₁ : ℝ)) / B ≤ (η * B) * (s + (P₁ : ℝ)) / B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le_ηB hsP_pos.le) hB_pos.le
      have h2 : (η * B) * (s + (P₁ : ℝ)) / B = η * (s + (P₁ : ℝ)) := by field_simp [hB_pos.ne']
      have h3 : η * (s + (P₁ : ℝ)) ≤ ε₁ / 3 := by
        calc η * (s + (P₁ : ℝ)) ≤ (ε₁ / (3 * (s + (P₁ : ℝ)))) * (s + (P₁ : ℝ)) :=
              mul_le_mul_of_nonneg_right hη_le hsP_pos.le
          _ = ε₁ / 3 := by field_simp [hsP_pos.ne']
      linarith [hε_le, h1, h2, h3]
    set B' : ℝ := (M₀ : ℝ) + 1
    set h' : ℝ := ((N - r - 1 : ℕ) : ℝ) - B'
    set A_r : ℝ := (r : ℝ) * s * A * B ^ s * B' ^ (-(s + 1))
    have hshift := hg.shift_sub hB_pos hA_pos.le hε0 hr1 hgap htol
    have hB'_ge1 : 1 ≤ B' := by dsimp [B']; linarith [Nat.cast_nonneg (α := ℝ) M₀]
    have hB'_pos : 0 < B' := by linarith
    have hB_lt_B' : B < B' := Nat.lt_floor_add_one B
    have hB'_le_2B : B' ≤ 2 * B := by
      have hM₀_le_B : (M₀ : ℝ) ≤ B := Nat.floor_le hB_pos.le
      dsimp [B']; linarith
    have hh'1 : 1 ≤ h' := by
      have hM₀_r_N : M₀ + r + 4 ≤ N := by omega
      have hnat : M₀ + 1 + 1 ≤ N - r - 1 := by omega
      have hcast : (M₀ : ℝ) + 1 + 1 ≤ ((N - r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp [h', B']; linarith
    have hh'B' : h' ≤ B' := by
      have hN_le : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
      have hnat : ((N - r - 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast (Nat.sub_le (N - r) 1).trans (Nat.sub_le N r)
      dsimp [h', B']; linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hAr_pos : 0 < A_r := by dsimp [A_r]; positivity
    have hsub_bd :=
      hbound₁ B' h' A_r (fun x ↦ g (x + (r : ℝ)) - g x) hB'_ge1 hh'1 hh'B' hAr_pos hshift
    have hfl_B' : ⌊B'⌋₊ = M₀ + 1 := by
      rw [show B' = ((M₀ + 1 : ℕ) : ℝ) by dsimp [B']; push_cast; ring, Nat.floor_natCast]
    have hfl_B'h' : ⌊B' + h'⌋₊ = N - r - 1 := by
      rw [show B' + h' = ((N - r - 1 : ℕ) : ℝ) by dsimp [h']; ring, Nat.floor_natCast]
    rw [hfl_B', hfl_B'h'] at hsub_bd
    have hAr_le : A_r ≤ (r : ℝ) * s * A * B⁻¹ := by
      have hpow : B' ^ (-(s + 1)) ≤ B ^ (-(s + 1)) :=
        Real.rpow_le_rpow_of_nonpos hB_pos hB_lt_B'.le (by linarith)
      have hBs : B ^ s * B ^ (-(s + 1)) = B⁻¹ := by
        rw [← Real.rpow_add hB_pos, show s + -(s + 1) = -1 by ring, Real.rpow_neg_one]
      dsimp [A_r]
      calc (r : ℝ) * s * A * B ^ s * B' ^ (-(s + 1))
          ≤ (r : ℝ) * s * A * B ^ s * B ^ (-(s + 1)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (r : ℝ) * s * A * B⁻¹ := by rw [mul_assoc _ (B ^ s), hBs]
    have hAr_κ : A_r ^ κ ≤ (r : ℝ) ^ κ * s ^ κ * A ^ κ * B ^ (-κ) := by
      calc A_r ^ κ ≤ ((r : ℝ) * s * A * B⁻¹) ^ κ :=
            Real.rpow_le_rpow hAr_pos.le hAr_le hκ0
        _ = (r : ℝ) ^ κ * s ^ κ * A ^ κ * B ^ (-κ) := by
            rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hB_pos.le),
              Real.mul_rpow (by positivity) hA_pos.le,
              Real.mul_rpow hr_pos.le hs.le, ← Real.rpow_neg_one B,
              ← Real.rpow_mul hB_pos.le, neg_one_mul]
    have hB'_lam : B' ^ lam ≤ (2 : ℝ) ^ lam * B ^ lam := by
      calc B' ^ lam ≤ (2 * B) ^ lam :=
            Real.rpow_le_rpow hB'_pos.le hB'_le_2B (by linarith)
        _ = (2 : ℝ) ^ lam * B ^ lam := Real.mul_rpow zero_le_two hB_pos.le
    have hterm1 :
        A_r ^ κ * B' ^ lam ≤ (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) := by
      have hB_exp : B ^ (-κ) * B ^ lam = B ^ (lam - κ) := by
        rw [← Real.rpow_add hB_pos, neg_add_eq_sub]
      calc A_r ^ κ * B' ^ lam
          ≤ ((r : ℝ) ^ κ * s ^ κ * A ^ κ * B ^ (-κ)) * ((2 : ℝ) ^ lam * B ^ lam) :=
            mul_le_mul hAr_κ hB'_lam (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * (B ^ (-κ) * B ^ lam) := by ring
        _ = (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) := by rw [hB_exp]
    have hterm2 : A_r⁻¹ ≤ ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ := by
      have hB'_pow : B' ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) * B ^ (s + 1) := by
        calc B' ^ (s + 1) ≤ (2 * B) ^ (s + 1) :=
              Real.rpow_le_rpow hB'_pos.le hB'_le_2B (by linarith)
          _ = (2 : ℝ) ^ (s + 1) * B ^ (s + 1) := Real.mul_rpow zero_le_two hB_pos.le
      have hB_exp : B ^ (-s) * B ^ (s + 1) = B := by
        rw [← Real.rpow_add hB_pos, show -s + (s + 1) = 1 by ring, Real.rpow_one]
      have hAr_inv_eq : A_r⁻¹ = (r : ℝ)⁻¹ * s⁻¹ * A⁻¹ * B ^ (-s) * B' ^ (s + 1) := by
        dsimp [A_r]
        rw [mul_inv, mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hB_pos.le,
          ← Real.rpow_neg hB'_pos.le, neg_neg]
      rw [hAr_inv_eq]
      calc (r : ℝ)⁻¹ * s⁻¹ * A⁻¹ * B ^ (-s) * B' ^ (s + 1)
          ≤ (r : ℝ)⁻¹ * s⁻¹ * A⁻¹ * B ^ (-s) * ((2 : ℝ) ^ (s + 1) * B ^ (s + 1)) :=
            mul_le_mul_of_nonneg_left hB'_pow (by positivity)
        _ = ((2 : ℝ) ^ (s + 1) / s) * ((B ^ (-s) * B ^ (s + 1)) / A) * (r : ℝ)⁻¹ := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ := by rw [hB_exp]
    have hre : (∑ m ∈ Finset.Ioc M₀ (N - r), stdExp (g (m + r : ℕ)) * star (stdExp (g m))).re ≤
        2 + C₁ * (A_r ^ κ * B' ^ lam + A_r⁻¹) :=
      (Complex.re_le_norm _).trans ((norm_sum_Ioc_shift_sub_le g hgap).trans (by linarith))
    have hsum_terms : C₁ * (A_r ^ κ * B' ^ lam + A_r⁻¹) ≤
        C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) +
          C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₁.le
      linarith
    linarith
  have hoff_sum : ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
        (∑ m ∈ Finset.Ioc M₀ (N - r), stdExp (g (m + r : ℕ)) * star (stdExp (g m))).re ≤
      2 * (H : ℝ) +
        C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) +
        C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (2 * A) := by
    have hw_nn : ∀ r ∈ Finset.Ico 1 H, 0 ≤ 1 - (r : ℝ) / (H : ℝ) := fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      exact sub_nonneg.mpr ((div_le_one hH_pos).mpr (by exact_mod_cast hr.2.le))
    have hw_le : ∀ r ∈ Finset.Ico 1 H, 1 - (r : ℝ) / (H : ℝ) ≤ 1 := fun r hr ↦ by
      have hr0 : 0 ≤ (r : ℝ) / (H : ℝ) := by positivity
      linarith
    have hstep1 : ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
          (∑ m ∈ Finset.Ioc M₀ (N - r), stdExp (g (m + r : ℕ)) * star (stdExp (g m))).re ≤
        ∑ r ∈ Finset.Ico 1 H,
          (2 + C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) +
            C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hterm_le := mul_le_mul_of_nonneg_left (hr_bd r hr) (hw_nn r hr)
      have hr_bd_pos : 0 ≤ 2 + C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) +
          C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ := by
        rw [Finset.mem_Ico] at hr
        positivity
      exact hterm_le.trans (mul_le_of_le_one_left hr_bd_pos (hw_le r hr))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hstep1
    have hs1 : ∑ _r ∈ Finset.Ico 1 H, (2 : ℝ) ≤ 2 * (H : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
      linarith
    have hs2 : ∑ r ∈ Finset.Ico 1 H,
          C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) ≤
        C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) := by
      have hfac : ∑ r ∈ Finset.Ico 1 H,
            C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (r : ℝ) ^ κ * A ^ κ * B ^ (lam - κ) =
          (C₁ * (s ^ κ * (2 : ℝ) ^ lam) * A ^ κ * B ^ (lam - κ)) *
            ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hfac]
      calc (C₁ * (s ^ κ * (2 : ℝ) ^ lam) * A ^ κ * B ^ (lam - κ)) *
            ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ
          ≤ (C₁ * (s ^ κ * (2 : ℝ) ^ lam) * A ^ κ * B ^ (lam - κ)) * (H : ℝ) ^ (κ + 1) :=
            mul_le_mul_of_nonneg_left (sum_Ico_rpow_le (by omega) hκ0) (by positivity)
        _ = C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) := by ring
    have hs3 : ∑ r ∈ Finset.Ico 1 H, C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ ≤
        C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (2 * A) := by
      have hfac : ∑ r ∈ Finset.Ico 1 H, C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (r : ℝ)⁻¹ =
          (C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A)) * ∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
      have hlog_H : 1 + Real.log (H : ℝ) ≤ 2 * A := by
        have hH_2B : (H : ℝ) ≤ 2 * B := hH_le_B.trans (by linarith)
        have h1 : Real.log (H : ℝ) ≤ Real.log (2 * B) := Real.log_le_log hH_pos hH_2B
        linarith
      rw [hfac]
      exact mul_le_mul_of_nonneg_left ((sum_Ico_inv_le_one_add_log (by omega)).trans hlog_H)
        (by positivity)
    linarith
  have hH_pow_eq : H_real ^ κ * A ^ κ * B ^ (1 + lam - κ) = (A ^ κ' * B ^ lam') ^ 2 := by
    rw [hH_real_eq, Real.mul_rpow (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hA_pos.le _),
      ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA_pos.le,
      mul_pow, ← Real.rpow_natCast (A ^ κ') 2, ← Real.rpow_natCast (B ^ lam') 2,
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le]
    have hA_comb : A ^ (-κ / (κ + 1) * κ) * A ^ κ = A ^ (κ' * 2) := by
      rw [← Real.rpow_add hA_pos]
      congr 1; dsimp [κ']; field_simp; ring
    have hB_comb : B ^ ((1 + κ - lam) / (κ + 1) * κ) * B ^ (1 + lam - κ) = B ^ (lam' * 2) := by
      rw [← Real.rpow_add hB_pos]
      congr 1; dsimp [lam']; field_simp; ring
    calc B ^ ((1 + κ - lam) / (κ + 1) * κ) * A ^ (-κ / (κ + 1) * κ) * A ^ κ * B ^ (1 + lam - κ)
        = (A ^ (-κ / (κ + 1) * κ) * A ^ κ) *
            (B ^ ((1 + κ - lam) / (κ + 1) * κ) * B ^ (1 + lam - κ)) := by ring
      _ = A ^ (κ' * 2) * B ^ (lam' * 2) := by rw [hA_comb, hB_comb]
  have hoff_mul_pref : (2 * (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ)) *
      (2 * (H : ℝ) +
        C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) +
        C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (2 * A)) ≤
      (12 + 6 * C₁ * s ^ κ * (2 : ℝ) ^ lam + 24 * C₁ * (2 : ℝ) ^ (s + 1) / s) *
        (A ^ κ' * B ^ lam') ^ 2 := by
    have hp2 : 2 * (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) ≤ 6 * B / (H : ℝ) := by
      calc 2 * (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ)
          = 2 * ((((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ)) := mul_div_assoc _ _ _
        _ ≤ 2 * (3 * B / (H : ℝ)) := mul_le_mul_of_nonneg_left hpref_le zero_le_two
        _ = 6 * B / (H : ℝ) := by ring
    have hsum_nn : 0 ≤ 2 * (H : ℝ) +
        C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) +
        C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (2 * A) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hp2 hsum_nn
    have hexpand : (6 * B / (H : ℝ)) * (2 * (H : ℝ) +
          C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) +
          C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (2 * A)) =
        12 * B +
          (6 * C₁ * s ^ κ * (2 : ℝ) ^ lam) * ((H : ℝ) ^ κ * A ^ κ * B ^ (1 + lam - κ)) +
          (12 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (B ^ 2 / (H : ℝ)) := by
      have hH_pow_div : (H : ℝ) ^ (κ + 1) / (H : ℝ) = (H : ℝ) ^ κ := by
        rw [Real.rpow_add_one hH_pos.ne', mul_div_cancel_right₀ _ hH_pos.ne']
      have hB_pow : B * B ^ (lam - κ) = B ^ (1 + lam - κ) := by
        conv_lhs => lhs; rw [← Real.rpow_one B]
        rw [← Real.rpow_add hB_pos, show (1 : ℝ) + (lam - κ) = 1 + lam - κ by ring]
      calc (6 * B / (H : ℝ)) * (2 * (H : ℝ) +
            C₁ * (s ^ κ * (2 : ℝ) ^ lam) * (H : ℝ) ^ (κ + 1) * A ^ κ * B ^ (lam - κ) +
            C₁ * ((2 : ℝ) ^ (s + 1) / s) * (B / A) * (2 * A))
          = 12 * B * ((H : ℝ) / (H : ℝ)) +
              6 * C₁ * (s ^ κ * (2 : ℝ) ^ lam) * ((H : ℝ) ^ (κ + 1) / (H : ℝ)) * A ^ κ *
                (B * B ^ (lam - κ)) +
              12 * C₁ * ((2 : ℝ) ^ (s + 1) / s) * (A / A) * (B ^ 2 / (H : ℝ)) := by ring
        _ = 12 * B +
              (6 * C₁ * s ^ κ * (2 : ℝ) ^ lam) * ((H : ℝ) ^ κ * A ^ κ * B ^ (1 + lam - κ)) +
              (12 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (B ^ 2 / (H : ℝ)) := by
            rw [div_self hH_pos.ne', div_self hA_pos.ne', hH_pow_div, hB_pow]; ring
    have hHκ_le : (H : ℝ) ^ κ ≤ H_real ^ κ :=
      Real.rpow_le_rpow hH_pos.le (Nat.floor_le hH_real_pos.le) hκ0
    have hterm_κ : (H : ℝ) ^ κ * A ^ κ * B ^ (1 + lam - κ) ≤ (A ^ κ' * B ^ lam') ^ 2 := by
      rw [← hH_pow_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHκ_le (by positivity))
        (Real.rpow_nonneg hB_pos.le _)
    have hA1_le : 12 * B ≤ 12 * (A ^ κ' * B ^ lam') ^ 2 := by linarith
    have hA2_le : (6 * C₁ * s ^ κ * (2 : ℝ) ^ lam) * ((H : ℝ) ^ κ * A ^ κ * B ^ (1 + lam - κ)) ≤
        (6 * C₁ * s ^ κ * (2 : ℝ) ^ lam) * (A ^ κ' * B ^ lam') ^ 2 :=
      mul_le_mul_of_nonneg_left hterm_κ (by positivity)
    have hA3_le : (12 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (B ^ 2 / (H : ℝ)) ≤
        (24 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (A ^ κ' * B ^ lam') ^ 2 := by
      calc (12 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (B ^ 2 / (H : ℝ))
          ≤ (12 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (2 * (A ^ κ' * B ^ lam') ^ 2) :=
            mul_le_mul_of_nonneg_left hB2_H (by positivity)
        _ = (24 * C₁ * (2 : ℝ) ^ (s + 1) / s) * (A ^ κ' * B ^ lam') ^ 2 := by ring
    linarith
  have hvdc := norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := M₀) (M₂ := N) (H := H)
    (ξ := fun m ↦ stdExp (g m)) (by omega)
  have hsq_bd : ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (g n)‖ ^ 2 ≤
      (24 + 6 * C₁ * s ^ κ * (2 : ℝ) ^ lam + 24 * C₁ * (2 : ℝ) ^ (s + 1) / s) *
        (A ^ κ' * B ^ lam') ^ 2 := by
    have hoff_pos : 0 ≤ 2 * (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) := by positivity
    have h2 : (2 * (((N - M₀ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ)) *
          ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
            (∑ m ∈ Finset.Ioc M₀ (N - r),
              stdExp (g (m + r : ℕ)) * star (stdExp (g m))).re ≤
        (12 + 6 * C₁ * s ^ κ * (2 : ℝ) ^ lam + 24 * C₁ * (2 : ℝ) ^ (s + 1) / s) *
          (A ^ κ' * B ^ lam') ^ 2 :=
      (mul_le_mul_of_nonneg_left hoff_sum hoff_pos).trans hoff_mul_pref
    linarith
  set K_sq : ℝ := 24 + 6 * C₁ * s ^ κ * (2 : ℝ) ^ lam + 24 * C₁ * (2 : ℝ) ^ (s + 1) / s
  have hK_sq_nn : 0 ≤ K_sq := by dsimp [K_sq]; positivity
  have hnorm_le : ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (g n)‖ ≤ Real.sqrt K_sq * (A ^ κ' * B ^ lam') := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK_sq_nn]
    exact hsq_bd
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (inv_nonneg.mpr hA_pos.le)) (Real.sqrt_nonneg _))

/-- Weyl--van der Corput $A$-process for finite-order Graham--Kolesnik exponent pairs: if
$(\kappa, \lambda)$ is a Graham--Kolesnik exponent pair (`CircleMethod.IsGKExponentPair`), then
$$A(\kappa, \lambda) = \left(\frac{\kappa}{2\kappa + 2},\;
\frac{\kappa + \lambda + 1}{2\kappa + 2}\right)$$
is also a Graham--Kolesnik exponent pair. -/
theorem IsGKExponentPair.aProcess {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) :
    IsGKExponentPair (κ / (2 * κ + 2)) ((κ + lam + 1) / (2 * κ + 2)) := by
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ0, hκ1, hlam0, hlam1, hbound⟩
  set κ' : ℝ := κ / (2 * κ + 2)
  set lam' : ℝ := (κ + lam + 1) / (2 * κ + 2)
  have h2κ2_pos : 0 < 2 * κ + 2 := by linarith
  have hκ'_nn : 0 ≤ κ' := div_nonneg hκ0 h2κ2_pos.le
  have hκ'_le : κ' ≤ 1 / 2 := (div_le_div_iff₀ h2κ2_pos zero_lt_two).mpr (by linarith)
  have hlam'_ge : 1 / 2 ≤ lam' := (div_le_div_iff₀ zero_lt_two h2κ2_pos).mpr (by linarith)
  have hlam'_le : lam' ≤ 1 := (div_le_one h2κ2_pos).mpr (by linarith)
  rw [isGKExponentPair_iff]
  refine ⟨hκ'_nn, hκ'_le, hlam'_ge, hlam'_le, fun s hs ↦ ?_⟩
  obtain ⟨P₁, hP₁, ε₁, hε₁0, hε₁1, C₁, hC₁, hbound₁⟩ := hbound (s + 1) (by linarith)
  set P : ℕ := P₁ + 1
  set ε : ℝ := min (ε₁ / 3) (1 / 4)
  set η : ℝ := min (1 / 4) (ε₁ / (3 * (s + (P₁ : ℝ))))
  have hP : 2 ≤ P := by omega
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ ε₁ / 3 := min_le_left _ _
  have hsP_pos : 0 < s + (P₁ : ℝ) := by positivity
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη_le : η ≤ ε₁ / (3 * (s + (P₁ : ℝ))) := min_le_right _ _
  set δ : ℝ := lam / (κ + 1)
  set K_vdc : ℝ :=
    (18 * ((1 + ε) * s) + 112 * (1 + ε)) / Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
      1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3
  set K_log : ℝ := max 1 ((2 ^ δ / δ) ^ (1 / 2 : ℝ))
  set B₀ : ℝ := max 2 ((1 / η) ^ ((κ + 1) / lam))
  set K_sq : ℝ := 24 + 6 * C₁ * s ^ κ * (2 : ℝ) ^ lam + 24 * C₁ * (2 : ℝ) ^ (s + 1) / s
  set C : ℝ := max (K_vdc * K_log) (max (2 * B₀) (max 4 (Real.sqrt K_sq)))
  have hB₀_ge2 : 2 ≤ B₀ := le_max_left _ _
  have hC_pos : 0 < C := by
    have : (4 : ℝ) ≤ C :=
      (le_max_left 4 _).trans ((le_max_right (2 * B₀) _).trans (le_max_right _ _))
    linarith
  refine ⟨P, hP, ε, hε0, hε1, C, hC_pos, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hsum_ge1 : 1 ≤ A ^ κ' * B ^ lam' + A⁻¹ := by
    rcases le_or_gt 1 A with hA1 | hA1
    · have : 1 ≤ A ^ κ' * B ^ lam' :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1 hκ'_nn)
          (Real.one_le_rpow hB (by linarith))
      linarith [inv_nonneg.mpr hA.le]
    · linarith [(one_le_inv₀ hA).mpr hA1.le, show 0 ≤ A ^ κ' * B ^ lam' by positivity]
  have htriv_card : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
  have htriv_2B : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ 2 * B := by
    have h1 : ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) ≤ (⌊B + h⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊
    have h2 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    linarith
  by_cases hA_small : A ≤ max 1 (Real.log (2 * B))
  · have hcase1 := aProcess_small_A_case hκ0 hlam0 hs hP hε0.le (hε1.trans (by norm_num))
      hB hh1 hhB hA hg hA_small
    have hC1 : K_vdc * K_log ≤ C := le_max_left _ _
    exact hcase1.trans (mul_le_mul_of_nonneg_right hC1 (by linarith))
  push Not at hA_small
  have hA1 : 1 < A := (le_max_left 1 _).trans_lt hA_small
  have hlog_lt_A : Real.log (2 * B) < A := (le_max_right 1 _).trans_lt hA_small
  by_cases hB_small : B < B₀
  · have hC2 : 2 * B₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
        ≤ 2 * B := htriv_2B
      _ ≤ 2 * B₀ := by linarith
      _ ≤ C * 1 := by linarith
      _ ≤ C * (A ^ κ' * B ^ lam' + A⁻¹) := mul_le_mul_of_nonneg_left hsum_ge1 hC_pos.le
  push Not at hB_small
  set H_real : ℝ := (B ^ (1 + κ - lam) / A ^ κ) ^ (1 / (κ + 1))
  have hB_pos : 0 < B := by linarith
  have hH_real_nn : 0 ≤ H_real := by dsimp [H_real]; positivity
  by_cases hH_small : H_real < 4
  · have hB_eq : B = H_real ^ (1 / 2 : ℝ) * (A ^ κ' * B ^ lam') := by
      have hH_eq : H_real = B ^ ((1 + κ - lam) / (κ + 1)) * A ^ (-κ / (κ + 1)) := by
        dsimp [H_real]
        rw [div_eq_mul_inv,
          Real.mul_rpow (Real.rpow_nonneg hB_pos.le _)
            (inv_nonneg.mpr (Real.rpow_nonneg hA.le _)),
          ← Real.rpow_neg hA.le, ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
        congr 2 <;> ring
      rw [hH_eq, Real.mul_rpow (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hA.le _),
        ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
      have hB_comb : B ^ ((1 + κ - lam) / (κ + 1) * (1 / 2 : ℝ)) * B ^ lam' = B := by
        rw [← Real.rpow_add hB_pos]
        conv_rhs => rw [← Real.rpow_one B]
        congr 1; dsimp [lam']; field_simp; ring
      have hA_comb : A ^ (-κ / (κ + 1) * (1 / 2 : ℝ)) * A ^ κ' = 1 := by
        rw [← Real.rpow_add hA]
        conv_rhs => rw [← Real.rpow_zero A]
        congr 1; dsimp [κ']; field_simp; ring
      calc B
          = 1 * B := (one_mul B).symm
        _ = (A ^ (-κ / (κ + 1) * (1 / 2 : ℝ)) * A ^ κ') *
              (B ^ ((1 + κ - lam) / (κ + 1) * (1 / 2 : ℝ)) * B ^ lam') := by rw [hA_comb, hB_comb]
        _ = B ^ ((1 + κ - lam) / (κ + 1) * (1 / 2 : ℝ)) *
              A ^ (-κ / (κ + 1) * (1 / 2 : ℝ)) * (A ^ κ' * B ^ lam') := by ring
    have hH_half_le : H_real ^ (1 / 2 : ℝ) ≤ 2 := by
      calc H_real ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hH_real_nn hH_small.le (by norm_num)
        _ = 2 := by norm_num
    have h2B_le : 2 * B ≤ 4 * (A ^ κ' * B ^ lam') := by
      calc 2 * B = 2 * (H_real ^ (1 / 2 : ℝ) * (A ^ κ' * B ^ lam')) := by conv_lhs => rw [hB_eq]
        _ ≤ 2 * (2 * (A ^ κ' * B ^ lam')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_half_le (by positivity))
              zero_le_two
        _ = 4 * (A ^ κ' * B ^ lam') := by ring
    have h4_le_C : (4 : ℝ) ≤ C :=
      (le_max_left 4 _).trans ((le_max_right (2 * B₀) _).trans (le_max_right _ _))
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
        ≤ 2 * B := htriv_2B
      _ ≤ 4 * (A ^ κ' * B ^ lam') := h2B_le
      _ ≤ C * (A ^ κ' * B ^ lam') := mul_le_mul_of_nonneg_right h4_le_C (by positivity)
      _ ≤ C * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr hA.le)) hC_pos.le
  push Not at hH_small
  set H : ℕ := ⌊H_real⌋₊
  have hH_ge4 : 4 ≤ H := Nat.le_floor hH_small
  have hH_le_ηB : (H : ℝ) ≤ η * B := by
    have hη_B_base : (1 / η) ^ ((κ + 1) / lam) ≤ B := (le_max_right 2 _).trans hB_small
    have hinv_le : B ^ (-(lam / (κ + 1))) ≤ η := by
      have h1 : ((1 / η) ^ ((κ + 1) / lam)) ^ (lam / (κ + 1)) ≤ B ^ (lam / (κ + 1)) :=
        Real.rpow_le_rpow (by positivity) hη_B_base (by positivity)
      rw [← Real.rpow_mul (by positivity),
        show ((κ + 1) / lam) * (lam / (κ + 1)) = 1 by
          field_simp [show lam ≠ 0 by linarith],
        Real.rpow_one] at h1
      rw [Real.rpow_neg hB_pos.le]
      exact (inv_anti₀ (by positivity) h1).trans_eq (by rw [one_div, inv_inv])
    have hB_exp : B ^ ((1 + κ - lam) / (κ + 1)) ≤ η * B := by
      have hsplit : B ^ ((1 + κ - lam) / (κ + 1)) = B * B ^ (-(lam / (κ + 1))) := by
        conv_lhs => rw [show (1 + κ - lam) / (κ + 1) = 1 + -(lam / (κ + 1)) by field_simp; ring]
        rw [Real.rpow_add hB_pos, Real.rpow_one]
      rw [hsplit, mul_comm η B]
      exact mul_le_mul_of_nonneg_left hinv_le hB_pos.le
    have hA_exp : A ^ (-κ / (κ + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA1.le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hH_eq : H_real = B ^ ((1 + κ - lam) / (κ + 1)) * A ^ (-κ / (κ + 1)) := by
      dsimp [H_real]
      rw [div_eq_mul_inv,
        Real.mul_rpow (Real.rpow_nonneg hB_pos.le _)
          (inv_nonneg.mpr (Real.rpow_nonneg hA.le _)),
        ← Real.rpow_neg hA.le, ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
      congr 2 <;> ring
    have hH_le_Hreal : (H : ℝ) ≤ H_real := Nat.floor_le hH_real_nn
    calc (H : ℝ) ≤ H_real := hH_le_Hreal
      _ = B ^ ((1 + κ - lam) / (κ + 1)) * A ^ (-κ / (κ + 1)) := hH_eq
      _ ≤ B ^ ((1 + κ - lam) / (κ + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hA_exp (Real.rpow_nonneg hB_pos.le _)
      _ = B ^ ((1 + κ - lam) / (κ + 1)) := mul_one _
      _ ≤ η * B := hB_exp
  by_cases hgap_small : ⌊B + h⌋₊ - ⌊B⌋₊ ≤ 2 * H
  · have hH_real_le : H_real ≤ A ^ κ' * B ^ lam' := by
      have hH_eq : H_real = B ^ ((1 + κ - lam) / (κ + 1)) * A ^ (-κ / (κ + 1)) := by
        dsimp [H_real]
        rw [div_eq_mul_inv,
          Real.mul_rpow (Real.rpow_nonneg hB_pos.le _)
            (inv_nonneg.mpr (Real.rpow_nonneg hA.le _)),
          ← Real.rpow_neg hA.le, ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
        congr 2 <;> ring
      have hA_exp : A ^ (-κ / (κ + 1)) ≤ A ^ κ' :=
        Real.rpow_le_rpow_of_exponent_le hA1.le
          ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hκ'_nn)
      have hB_exp : B ^ ((1 + κ - lam) / (κ + 1)) ≤ B ^ lam' := by
        refine Real.rpow_le_rpow_of_exponent_le hB ?_
        rw [sub_nonneg.symm]
        have hnum : 1 + κ - 3 * lam ≤ 0 := by linarith
        have hdiff : lam' - (1 + κ - lam) / (κ + 1) = -(1 + κ - 3 * lam) / (2 * κ + 2) := by
          dsimp [lam']; field_simp; ring
        linarith [show 0 ≤ -(1 + κ - 3 * lam) / (2 * κ + 2) from
          div_nonneg (by linarith) h2κ2_pos.le]
      rw [hH_eq, mul_comm (B ^ _)]
      exact mul_le_mul hA_exp hB_exp (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hA.le _)
    have h4_le_C : (4 : ℝ) ≤ C :=
      (le_max_left 4 _).trans ((le_max_right (2 * B₀) _).trans (le_max_right _ _))
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
        ≤ ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) := htriv_card
      _ ≤ 2 * (H : ℝ) := by exact_mod_cast hgap_small
      _ ≤ 2 * H_real := mul_le_mul_of_nonneg_left (Nat.floor_le hH_real_nn) zero_le_two
      _ ≤ 2 * (A ^ κ' * B ^ lam') := mul_le_mul_of_nonneg_left hH_real_le zero_le_two
      _ ≤ C * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul (by linarith) (le_add_of_nonneg_right (inv_nonneg.mpr hA.le))
            (by positivity) hC_pos.le
  push Not at hgap_small
  have hvdc_res := aProcess_vdc_branch hκ0 hlam0 hs hε0.le hε_le hη_le hC₁ hbound₁ hB hh1 hhB hA1
    hlog_lt_A hg hη4 hH_ge4 hH_le_ηB hgap_small
  have hC_sqrt : Real.sqrt K_sq ≤ C :=
    (le_max_right 4 (Real.sqrt K_sq)).trans ((le_max_right (2 * B₀) _).trans (le_max_right _ _))
  exact hvdc_res.trans (mul_le_mul_of_nonneg_right hC_sqrt (by positivity))

/-- Benchmark witness for `CircleMethod.IsGKExponentPair`: applying the Weyl--van der Corput
$A$-process to van der Corput's pair $(1/2, 1/2)$ gives the Graham--Kolesnik exponent pair
$(1/6, 2/3)$. -/
theorem isGKExponentPair_one_sixth_two_thirds : IsGKExponentPair (1 / 6) (2 / 3) := by
  rw [show (1 / 6 : ℝ) = (1 / 2) / (2 * (1 / 2) + 2) by norm_num,
    show (2 / 3 : ℝ) = (1 / 2 + 1 / 2 + 1) / (2 * (1 / 2) + 2) by norm_num]
  exact isGKExponentPair_half_half.aProcess

/-- Benchmark witness for `CircleMethod.IsGKExponentPair`: applying the Weyl--van der Corput
$A$-process a second time ($A^2(1/2, 1/2)$) gives the Graham--Kolesnik exponent pair
$(1/14, 11/14)$. -/
theorem isGKExponentPair_one_fourteenth_eleven_fourteenths :
    IsGKExponentPair (1 / 14) (11 / 14) := by
  rw [show (1 / 14 : ℝ) = (1 / 6) / (2 * (1 / 6) + 2) by norm_num,
    show (11 / 14 : ℝ) = (1 / 6 + 2 / 3 + 1) / (2 * (1 / 6) + 2) by norm_num]
  exact isGKExponentPair_one_sixth_two_thirds.aProcess

end AProcess

end CircleMethod
