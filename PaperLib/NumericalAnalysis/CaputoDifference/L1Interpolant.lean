module

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Weights

/-!
# Piecewise-Linear Grid Interpolant and Exact Caputo Evaluation

Develops the continuous piecewise-linear temporal grid interpolant $\Pi_{\Delta t} u$ and
proves exactness of the Lin–Xu L1 Caputo finite-difference operator
$({}^C D_{0^+}^\alpha \Pi_{\Delta t} u)((k + 1)\Delta t) = \delta_t^\alpha u^{k+1}$
on real Banach spaces for $\alpha \in (0, 1)$ and $\Delta t > 0$:
1. Piecewise-linear grid interpolant `NumericalAnalysis.CaputoL1.caputoL1Interp`, node
   interpolation, affine subinterval agreement, and Fréchet derivative on open grid cells.
2. Global continuity on $\mathbb{R}$ for all $\Delta t \in \mathbb{R}$.
3. Exact evaluation of the left-sided Caputo fractional derivative of $\Pi_{\Delta t} u$ at
   grid nodes $(k + 1)\Delta t$ on any real Banach space.

## Main declarations

- `NumericalAnalysis.CaputoL1.caputoL1Interp`, `NumericalAnalysis.CaputoL1.caputoL1Interp_def`:
  continuous piecewise-linear grid interpolant $\Pi_{\Delta t} u : \mathbb{R} \to E$.
- `NumericalAnalysis.CaputoL1.caputoL1Interp_natCast_mul`,
  `NumericalAnalysis.CaputoL1.caputoL1Interp_eq_on_Icc`,
  `NumericalAnalysis.CaputoL1.hasDerivAt_caputoL1Interp`,
  `NumericalAnalysis.CaputoL1.deriv_caputoL1Interp_of_mem_Ioo`,
  `NumericalAnalysis.CaputoL1.continuous_caputoL1Interp`: node interpolation, subinterval affine
  formula, interior slope, and global continuity.
- `NumericalAnalysis.CaputoL1.caputoDeriv_caputoL1Interp_eq_caputoL1Diff`: exact Caputo
  evaluation $({}^C D_{0^+}^\alpha \Pi_{\Delta t} u)((k + 1)\Delta t) = \delta_t^\alpha u^{k+1}$
  on real Banach spaces.

## References

* Wenyuan Li, Anatoly Alikhanov, Yalchin Efendiev, Wing Tat Leung, *Partially Explicit Time
  Discretization for Nonlinear Time Fractional Diffusion Equations*, arXiv:2110.13248 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NumericalAnalysis.CaputoL1

/-! ### Piecewise-Linear Grid Interpolant and Exact Caputo Evaluation -/

section GridInterpolantDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Continuous piecewise-linear temporal grid interpolant $\Pi_{\Delta t} u : \mathbb{R} \to E$,
equal to $u^0$ for $t \le 0$ or $\Delta t \le 0$ and to
$u^j + \frac{t - j\Delta t}{\Delta t}(u^{j+1} - u^j)$ for $t > 0$, $\Delta t > 0$, and
$j = \lfloor t / \Delta t \rfloor$. -/
noncomputable def caputoL1Interp (dt : ℝ) (u : ℕ → E) (t : ℝ) : E :=
  if t ≤ 0 ∨ dt ≤ 0 then u 0
  else
    let j : ℕ := ⌊t / dt⌋₊
    u j + ((t - (j : ℝ) * dt) / dt) • (u (j + 1) - u j)

/-- Definitional unfolding of `NumericalAnalysis.CaputoL1.caputoL1Interp`. -/
lemma caputoL1Interp_def (dt : ℝ) (u : ℕ → E) (t : ℝ) :
    caputoL1Interp dt u t =
      if t ≤ 0 ∨ dt ≤ 0 then u 0
      else
        let j : ℕ := ⌊t / dt⌋₊
        u j + ((t - (j : ℝ) * dt) / dt) • (u (j + 1) - u j) := by
  rw [caputoL1Interp]

/-- Whenever $\Delta t \le 0$, `caputoL1Interp dt u t = u 0`. -/
@[grind =] theorem caputoL1Interp_of_nonpos_left {dt : ℝ} (hdt : dt ≤ 0) (u : ℕ → E) (t : ℝ) :
    caputoL1Interp dt u t = u 0 := by
  rw [caputoL1Interp_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Or.inr hdt))

/-- Whenever $t \le 0$, `caputoL1Interp dt u t = u 0`. -/
@[grind =] theorem caputoL1Interp_of_nonpos_right (dt : ℝ) (u : ℕ → E) {t : ℝ} (ht : t ≤ 0) :
    caputoL1Interp dt u t = u 0 := by
  rw [caputoL1Interp_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Or.inl ht))

@[simp, grind =] theorem caputoL1Interp_zero_right (dt : ℝ) (u : ℕ → E) :
    caputoL1Interp dt u 0 = u 0 :=
  caputoL1Interp_of_nonpos_right dt u le_rfl

/-- At every grid node $t = j \Delta t$ ($\Delta t > 0$, $j \in \mathbb{N}$),
$(\Pi_{\Delta t} u)(j \Delta t) = u^j$. -/
@[simp, grind =] theorem caputoL1Interp_natCast_mul {dt : ℝ} (hdt : 0 < dt)
    (u : ℕ → E) (j : ℕ) :
    caputoL1Interp dt u ((j : ℝ) * dt) = u j := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · have ht : 0 < (j : ℝ) * dt := mul_pos (Nat.cast_pos.mpr hj) hdt
    have hcond : ¬ ((j : ℝ) * dt ≤ 0 ∨ dt ≤ 0) := by
      push Not; exact ⟨ht, hdt⟩
    have hfloor : ⌊((j : ℝ) * dt) / dt⌋₊ = j := by
      rw [mul_div_cancel_right₀ (j : ℝ) hdt.ne', Nat.floor_natCast]
    rw [caputoL1Interp_def]
    split_ifs
    simp [hfloor]

/-- On every closed grid interval $[j\Delta t, (j + 1)\Delta t]$ ($\Delta t > 0$),
`caputoL1Interp dt u` agrees with the affine interpolant between $u^j$ and $u^{j+1}$. -/
theorem caputoL1Interp_eq_on_Icc {dt : ℝ} (hdt : 0 < dt) (u : ℕ → E) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) :
    caputoL1Interp dt u t = u j + ((t - (j : ℝ) * dt) / dt) • (u (j + 1) - u j) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt1
  · simp [hdt]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · have hcast : ((j : ℝ) + 1) * dt = ((j + 1 : ℕ) : ℝ) * dt := by push_cast; rfl
      rw [hcast, caputoL1Interp_natCast_mul hdt u (j + 1), ← hcast]
      have hdiff : (((j : ℝ) + 1) * dt - (j : ℝ) * dt) / dt = 1 := by field_simp [hdt.ne']; ring
      rw [hdiff, one_smul, add_sub_cancel]
    · have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) hdt.le) hlt1
      have hcond : ¬ (t ≤ 0 ∨ dt ≤ 0) := by push Not; exact ⟨ht_pos, hdt⟩
      have hfloor : ⌊t / dt⌋₊ = j := by
        rw [Nat.floor_eq_iff (div_nonneg ht_pos.le hdt.le)]
        exact ⟨(le_div_iff₀ hdt).mpr ht.1, (div_lt_iff₀ hdt).mpr hlt2⟩
      rw [caputoL1Interp_def]
      split_ifs
      simp [hfloor]

end GridInterpolantDefs

section NormedInterpolant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On each open grid interval $(j\Delta t, (j + 1)\Delta t)$ ($\Delta t > 0$),
`caputoL1Interp dt u` has Fréchet derivative $(\Delta t)^{-1} • (u^{j+1} - u^j)$. -/
theorem hasDerivAt_caputoL1Interp {dt : ℝ} (hdt : 0 < dt) (u : ℕ → E) (j : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) :
    HasDerivAt (caputoL1Interp dt u) (dt⁻¹ • (u (j + 1) - u j)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - (j : ℝ) * dt) / dt) dt⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const ((j : ℝ) * dt)).div_const dt
  have haff : HasDerivAt (fun s : ℝ ↦ u j + ((s - (j : ℝ) * dt) / dt) • (u (j + 1) - u j))
      (dt⁻¹ • (u (j + 1) - u j)) t := by
    simpa using (hlin.smul_const (u (j + 1) - u j)).const_add (u j)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact caputoL1Interp_eq_on_Icc hdt u j (Ioo_subset_Icc_self hs)

/-- Derivative formula $(\Pi_{\Delta t} u)'(t) = (\Delta t)^{-1} • (u^{j+1} - u^j)$ on the open
grid interval $(j\Delta t, (j + 1)\Delta t)$ ($\Delta t > 0$). -/
theorem deriv_caputoL1Interp_of_mem_Ioo {dt : ℝ} (hdt : 0 < dt) (u : ℕ → E) (j : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) :
    deriv (caputoL1Interp dt u) t = dt⁻¹ • (u (j + 1) - u j) :=
  (hasDerivAt_caputoL1Interp hdt u j ht).deriv

/-- Global continuity of the piecewise-linear grid interpolant $\Pi_{\Delta t} u : \mathbb{R} \to E$
for all $\Delta t \in \mathbb{R}$ and $u : \mathbb{N} \to E$. -/
theorem continuous_caputoL1Interp (dt : ℝ) (u : ℕ → E) :
    Continuous (caputoL1Interp dt u) := by
  rcases le_or_gt dt 0 with hdt | hdt
  · have heq : caputoL1Interp dt u = fun _ ↦ u 0 := funext fun t ↦
      caputoL1Interp_of_nonpos_left hdt u t
    rw [heq]; exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro t₀
    have hpiece : ∀ j : ℕ, ContinuousOn (caputoL1Interp dt u)
        (Icc ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) := by
      intro j
      have haff : ContinuousOn
          (fun s : ℝ ↦ u j + ((s - (j : ℝ) * dt) / dt) • (u (j + 1) - u j))
          (Icc ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) :=
        continuousOn_const.add
          (((continuousOn_id.sub continuousOn_const).div_const dt).smul continuousOn_const)
      exact haff.congr fun s hs ↦ caputoL1Interp_eq_on_Icc hdt u j hs
    rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ u 0) t₀).congr ?_
      filter_upwards [Iio_mem_nhds ht₀] with s hs
      exact (caputoL1Interp_of_nonpos_right dt u (mem_Iio.mp hs).le).symm
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, ?_⟩
      · exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ u 0) (Iic 0) 0).congr
          (fun s hs ↦ caputoL1Interp_of_nonpos_right dt u hs) (caputoL1Interp_zero_right dt u)
      · have hm0 : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) * dt) ((((0 : ℕ) : ℝ) + 1) * dt) := by
          simp [hdt.le]
        have hc0 := (hpiece 0).continuousWithinAt hm0
        rw [Nat.cast_zero, zero_mul, zero_add, one_mul] at hc0
        exact hc0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hdt)
    · let m : ℕ := ⌊t₀ / dt⌋₊
      have hm_le : (m : ℝ) * dt ≤ t₀ :=
        (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht₀.le hdt.le))
      have hm_lt : t₀ < ((m : ℝ) + 1) * dt :=
        (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t₀ / dt))
      rcases eq_or_lt_of_le hm_le with heq | hgt
      · rcases m with _ | j
        · simp only [Nat.cast_zero, zero_mul] at heq
          linarith
        · rw [← heq, continuousAt_iff_continuous_left_right]
          have hcast : ((j + 1 : ℕ) : ℝ) * dt = ((j : ℝ) + 1) * dt := by push_cast; ring
          refine ⟨?_, ?_⟩
          · have hleft := (hpiece j).continuousWithinAt
              (⟨by linarith, le_rfl⟩ :
                ((j : ℝ) + 1) * dt ∈ Icc ((j : ℝ) * dt) (((j : ℝ) + 1) * dt))
            rw [← hcast] at hleft
            exact hleft.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by rw [hcast]; linarith))
          · have hright := (hpiece (j + 1)).continuousWithinAt
              (⟨le_rfl, by linarith⟩ :
                ((j + 1 : ℕ) : ℝ) * dt ∈
                  Icc (((j + 1 : ℕ) : ℝ) * dt) ((((j + 1 : ℕ) : ℝ) + 1) * dt))
            exact hright.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
      · exact (hpiece m).continuousAt (Icc_mem_nhds hgt hm_lt)

private lemma integrableOn_caputoL1Interp_piece {α dt : ℝ} (hα1 : α < 1) (hdt : 0 < dt)
    (u : ℕ → E) {j k : ℕ} :
    IntegrableOn
      (fun t ↦ ((((k : ℝ) + 1) * dt - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        deriv (caputoL1Interp dt u) t)
      (Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) := by
  have hsub_int : IntervalIntegrable
      (fun t : ℝ ↦ (((k : ℝ) + 1) * dt - t) ^ (-α)) volume
      ((j : ℝ) * dt) (((j : ℝ) + 1) * dt) := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-α)) volume
        (((k : ℝ) + 1) * dt - ((j : ℝ) + 1) * dt) (((k : ℝ) + 1) * dt - (j : ℝ) * dt) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 := (h0.comp_sub_left (((k : ℝ) + 1) * dt)).symm
    simpa [sub_sub_cancel] using h1
  have hscalar : IntegrableOn
      (fun t : ℝ ↦ (((k : ℝ) + 1) * dt - t) ^ (1 - α - 1) / Real.Gamma (1 - α))
      (Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (((k : ℝ) + 1) * dt - t) ^ (-α))
        (Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hsub_int
    have h2 : Integrable (fun t : ℝ ↦ (((k : ℝ) + 1) * dt - t) ^ (-α) / Real.Gamma (1 - α))
        (volume.restrict (Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt))) :=
      h1.div_const (Real.Gamma (1 - α))
    simpa [IntegrableOn, show 1 - α - 1 = -α by ring] using h2
  have hconst : IntegrableOn
      (fun t : ℝ ↦ ((((k : ℝ) + 1) * dt - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        (dt⁻¹ • (u (j + 1) - u j)))
      (Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt)) :=
    hscalar.smul_const _
  refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [deriv_caputoL1Interp_of_mem_Ioo hdt u j ht]

end NormedInterpolant

section BanachInterpolant

private lemma integral_sub_rpow_grid {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    {j k : ℕ} (hjk : j ≤ k) :
    ∫ t in Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt), (((k : ℝ) + 1) * dt - t) ^ (-α) =
      dt ^ (1 - α) / (1 - α) * caputoL1Weight α (k - j) := by
  have h1α : 0 < 1 - α := by linarith
  have hle : (j : ℝ) * dt ≤ ((j : ℝ) + 1) * dt := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hmul := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ ↦ (((k : ℝ) + 1) * dt - t) ^ (-α)) (a := (j : ℝ)) (b := (j : ℝ) + 1) hdt.ne'
  simp only [smul_eq_mul] at hmul
  have hcongr1 : (∫ t in ((j : ℝ) * dt)..(((j : ℝ) + 1) * dt),
      (((k : ℝ) + 1) * dt - t) ^ (-α)) =
    dt * ∫ s in (j : ℝ)..((j : ℝ) + 1), (((k : ℝ) + 1 - s) * dt) ^ (-α) := by
    have h1 : (∫ s in (j : ℝ)..((j : ℝ) + 1), (((k : ℝ) + 1) * dt - s * dt) ^ (-α)) =
        ∫ s in (j : ℝ)..((j : ℝ) + 1), (((k : ℝ) + 1 - s) * dt) ^ (-α) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [sub_mul]
    calc (∫ t in ((j : ℝ) * dt)..(((j : ℝ) + 1) * dt), (((k : ℝ) + 1) * dt - t) ^ (-α))
        = dt * (dt⁻¹ * ∫ t in ((j : ℝ) * dt)..(((j : ℝ) + 1) * dt),
            (((k : ℝ) + 1) * dt - t) ^ (-α)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul]
      _ = dt * ∫ s in (j : ℝ)..((j : ℝ) + 1), (((k : ℝ) + 1) * dt - s * dt) ^ (-α) := by
            rw [← hmul]
      _ = dt * ∫ s in (j : ℝ)..((j : ℝ) + 1), (((k : ℝ) + 1 - s) * dt) ^ (-α) := by
            rw [h1]
  rw [hcongr1]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (u * dt) ^ (-α)) ((k : ℝ) + 1) (a := (j : ℝ)) (b := (j : ℝ) + 1)
  have ha : (k : ℝ) + 1 - ((j : ℝ) + 1) = ((k - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]; ring
  have hb : (k : ℝ) + 1 - (j : ℝ) = ((k - j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hjk]; ring
  have hshift := intervalIntegral.integral_comp_add_left
    (fun u : ℝ ↦ (u * dt) ^ (-α)) ((k - j : ℕ) : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [add_zero] at hshift
  rw [hsub, ha, hb, ← hshift, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hfactor : ∫ s in Ioo (0 : ℝ) 1, ((((k - j : ℕ) : ℝ) + s) * dt) ^ (-α) =
      dt ^ (-α) * ∫ s in Ioo (0 : ℝ) 1, (((k - j : ℕ) : ℝ) + s) ^ (-α) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hks : 0 ≤ ((k - j : ℕ) : ℝ) + s := add_nonneg (Nat.cast_nonneg _) hs.1.le
    rw [Real.mul_rpow hks hdt.le, mul_comm]
  have hwt := caputoL1Weight_eq_integral hα0 hα1 (k - j)
  have hdt_pow : dt * dt ^ (-α) = dt ^ (1 - α) := by
    calc dt * dt ^ (-α) = dt ^ (1 : ℝ) * dt ^ (-α) := by rw [Real.rpow_one]
      _ = dt ^ (1 - α) := by rw [← Real.rpow_add hdt]; ring_nf
  rw [hfactor, ← mul_assoc, hdt_pow]
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hint_eq : ∫ s in Ioo (0 : ℝ) 1, (((k - j : ℕ) : ℝ) + s) ^ (-α) =
      caputoL1Weight α (k - j) / (1 - α) := by
    rw [hwt]; field_simp [h1α_ne]
  rw [hint_eq]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Exactness of the L1 Caputo difference on piecewise-linear grid interpolants**: on a real
Banach space $E$, for $\alpha \in (0, 1)$, $\Delta t > 0$, $u : \mathbb{N} \to E$, and
$k \in \mathbb{N}$,
$({}^C D_{0^+}^\alpha \Pi_{\Delta t} u)((k + 1)\Delta t) = \delta_t^\alpha u^{k+1}$. -/
theorem caputoDeriv_caputoL1Interp_eq_caputoL1Diff {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdt : 0 < dt) (u : ℕ → E) (k : ℕ) :
    MeasureTheory.caputoDeriv α 0 (caputoL1Interp dt u) (((k : ℝ) + 1) * dt) =
      caputoL1Diff α dt u k := by
  have h1α : 0 < 1 - α := by linarith
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let K : ℝ → E := fun t ↦
    ((((k : ℝ) + 1) * dt - t) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
      deriv (caputoL1Interp dt u) t
  have hadj : ∀ j < k + 1,
      IntervalIntegrable K volume ((j : ℝ) * dt) (((j + 1 : ℕ) : ℝ) * dt) := by
    intro j _
    have hcast : ((j + 1 : ℕ) : ℝ) * dt = ((j : ℝ) + 1) * dt := by push_cast; rfl
    rw [hcast, intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact integrableOn_caputoL1Interp_piece hα1 hdt u
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
  change ∫ t in Ioo 0 (((k : ℝ) + 1) * dt), K t = caputoL1Diff α dt u k
  have hk_cast : ((k : ℝ) + 1) * dt = ((k + 1 : ℕ) : ℝ) * dt := by push_cast; rfl
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * dt),
    show (0 : ℝ) = ((0 : ℕ) : ℝ) * dt by simp, hk_cast,
    ← intervalIntegral.sum_integral_adjacent_intervals hadj,
    caputoL1Diff_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj_cast : ((j + 1 : ℕ) : ℝ) * dt = ((j : ℝ) + 1) * dt := by push_cast; rfl
  rw [hj_cast, intervalIntegral.integral_of_le (by linarith : (j : ℝ) * dt ≤ ((j : ℝ) + 1) * dt),
    integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ t in Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt), K t =
      ∫ t in Ioo ((j : ℝ) * dt) (((j : ℝ) + 1) * dt),
        ((((k : ℝ) + 1) * dt - t) ^ (-α) / Real.Gamma (1 - α)) • (dt⁻¹ • (u (j + 1) - u j)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [K]
    rw [show 1 - α - 1 = -α by ring, deriv_caputoL1Interp_of_mem_Ioo hdt u j ht]
  rw [hcongr, integral_smul_const, integral_div, integral_sub_rpow_grid hα0 hα1 hdt hjk,
    smul_smul, smul_smul]
  congr 1
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  have hrpow : dt ^ (1 - α) * dt⁻¹ = (dt ^ α)⁻¹ := by
    calc dt ^ (1 - α) * dt⁻¹
        = dt ^ (1 - α) * dt ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = dt ^ (-α) := by rw [← Real.rpow_add hdt]; ring_nf
      _ = (dt ^ α)⁻¹ := Real.rpow_neg hdt.le α
  rw [caputoL1Scale_def, hG2]
  have hdtα : dt ^ α ≠ 0 := (Real.rpow_pos_of_pos hdt α).ne'
  calc dt ^ (1 - α) / (1 - α) * caputoL1Weight α (k - j) / Real.Gamma (1 - α) * dt⁻¹
      = (dt ^ (1 - α) * dt⁻¹) / ((1 - α) * Real.Gamma (1 - α)) * caputoL1Weight α (k - j) := by
        field_simp [h1α.ne', hG1.ne']
    _ = ((1 - α) * Real.Gamma (1 - α) * dt ^ α)⁻¹ * caputoL1Weight α (k - j) := by
        rw [hrpow]
        field_simp [h1α.ne', hG1.ne', hdtα]

end BanachInterpolant

end NumericalAnalysis.CaputoL1
