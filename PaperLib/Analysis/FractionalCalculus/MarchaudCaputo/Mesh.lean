module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Equivalence

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Linear Uniform-Mesh Interpolation and Exact L1 Caputo Quadrature

Constructs the continuous piecewise-linear interpolant `MeasureTheory.piecewiseLinearMesh` over a
uniform time grid $t_k = k \Delta t$ ($\Delta t > 0$) and proves that both the classical Caputo
fractional derivative and the regularized Marchaud–Caputo fractional derivative evaluate at every
grid point $t_N = N \Delta t$ to the classical L1 finite-difference quadrature sum:
$$\bigl({}^C D_{0^+}^\alpha I_{\Delta t} v\bigr)(N \Delta t)
  = \bigl(D_{0^+, \mathrm{MC}}^\alpha I_{\Delta t} v\bigr)(N \Delta t)
  = \frac{\Delta t^{-\alpha}}{\Gamma(2 - \alpha)} \sum_{k = 0}^{N - 1}
    (v_{k + 1} - v_k)\bigl((N - k)^{1 - \alpha} - (N - k - 1)^{1 - \alpha}\bigr).$$

## Main declarations

* `MeasureTheory.piecewiseLinearMesh`: continuous piecewise-linear uniform-mesh interpolant on
  $[0, \infty)$ extended constantly by $v_0$ on $(-\infty, 0]$.
* `MeasureTheory.continuous_piecewiseLinearMesh`,
  `MeasureTheory.hasDerivAt_piecewiseLinearMesh`: global continuity and open-cell differentiability.
* `MeasureTheory.caputoDeriv_piecewiseLinearMesh`: exact L1 finite-difference quadrature identity
  for `MeasureTheory.caputoDeriv` at $N \Delta t$ for all $\alpha < 1$.
* `MeasureTheory.marchaudCaputoDeriv_piecewiseLinearMesh`: equality of
  `MeasureTheory.marchaudCaputoDeriv` and `MeasureTheory.caputoDeriv` on uniform-mesh piecewise
  linear interpolants at $N \Delta t$ for $0 < \alpha < 1$.
* `MeasureTheory.caputoDeriv_piecewiseLinearMesh_linear`: concrete linear benchmark evaluation
  yielding $(N \Delta t)^{1 - \alpha} / \Gamma(2 - \alpha)$.

## References

* Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari,
  *Parameter estimation in generalized fractional neuronal models*, arXiv:2606.09328 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Real Topology

namespace MeasureTheory

/-! ### 1. Piecewise-Linear Uniform-Mesh Interpolant and Regularity -/

/-- Continuous piecewise-linear uniform-mesh interpolant on `[0, ∞)` with step size `Δt` and nodal
values `v : ℕ → ℝ`, extended constantly by `v 0` on `(-∞, 0]` (and when `Δt ≤ 0`). -/
noncomputable def piecewiseLinearMesh (Δt : ℝ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  if Δt ≤ 0 ∨ t ≤ 0 then v 0
  else
    let k : ℕ := Nat.floor (t / Δt)
    v k + (v (k + 1) - v k) * (t / Δt - (k : ℝ))

/-- Definitional unfolding of `MeasureTheory.piecewiseLinearMesh`. -/
lemma piecewiseLinearMesh_def (Δt : ℝ) (v : ℕ → ℝ) (t : ℝ) :
    piecewiseLinearMesh Δt v t =
      if Δt ≤ 0 ∨ t ≤ 0 then v 0
      else
        let k : ℕ := Nat.floor (t / Δt)
        v k + (v (k + 1) - v k) * (t / Δt - (k : ℝ)) := rfl

/-- Constant extension of `piecewiseLinearMesh` on `(-∞, 0]`. -/
@[grind =] theorem piecewiseLinearMesh_of_nonpos {Δt t : ℝ} (ht : t ≤ 0) (v : ℕ → ℝ) :
    piecewiseLinearMesh Δt v t = v 0 := by
  simp [piecewiseLinearMesh_def, ht]

@[simp, grind =] theorem piecewiseLinearMesh_zero (Δt : ℝ) (v : ℕ → ℝ) :
    piecewiseLinearMesh Δt v 0 = v 0 :=
  piecewiseLinearMesh_of_nonpos le_rfl v

/-- Nodal interpolation property `piecewiseLinearMesh Δt v (k * Δt) = v k` for `0 < Δt`. -/
@[simp, grind =] theorem piecewiseLinearMesh_nat_mul {Δt : ℝ} (hΔt : 0 < Δt) (v : ℕ → ℝ) (k : ℕ) :
    piecewiseLinearMesh Δt v ((k : ℝ) * Δt) = v k := by
  rcases eq_zero_or_pos k with rfl | hk
  · simp
  · have ht : 0 < (k : ℝ) * Δt := mul_pos (Nat.cast_pos.mpr hk) hΔt
    have hcond : ¬ (Δt ≤ 0 ∨ (k : ℝ) * Δt ≤ 0) := by
      push Not
      exact ⟨hΔt, ht⟩
    rw [piecewiseLinearMesh_def, ite_eq_right hcond]
    simp [mul_div_cancel_right₀ _ hΔt.ne']

/-- Closed-cell affine representation of `piecewiseLinearMesh` on `[k * Δt, (k + 1) * Δt]`. -/
theorem piecewiseLinearMesh_eq_on_Icc {Δt t : ℝ} (hΔt : 0 < Δt) (v : ℕ → ℝ) {k : ℕ}
    (ht : t ∈ Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) :
    piecewiseLinearMesh Δt v t = v k + (v (k + 1) - v k) * (t / Δt - (k : ℝ)) := by
  rcases ht.1.eq_or_lt with rfl | hlt1
  · rw [piecewiseLinearMesh_nat_mul hΔt v k, mul_div_cancel_right₀ _ hΔt.ne', sub_self, mul_zero,
      add_zero]
  · rcases ht.2.eq_or_lt with rfl | hlt2
    · rw [piecewiseLinearMesh_nat_mul hΔt v (k + 1), mul_div_cancel_right₀ _ hΔt.ne']
      push_cast
      ring
    · have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hΔt.le) hlt1
      have hcond : ¬ (Δt ≤ 0 ∨ t ≤ 0) := by
        push Not
        exact ⟨hΔt, ht_pos⟩
      have hdiv_ge : (k : ℝ) ≤ t / Δt := (le_div_iff₀ hΔt).mpr ht.1
      have hdiv_lt : t / Δt < (k : ℝ) + 1 := by
        rw [div_lt_iff₀ hΔt]
        exact_mod_cast hlt2
      have hfloor : Nat.floor (t / Δt) = k :=
        Nat.floor_eq_iff (div_nonneg ht_pos.le hΔt.le) |>.mpr ⟨hdiv_ge, hdiv_lt⟩
      rw [piecewiseLinearMesh_def, ite_eq_right hcond, hfloor]

/-- Global continuity of `piecewiseLinearMesh Δt v` for `0 < Δt`. -/
theorem continuous_piecewiseLinearMesh {Δt : ℝ} (hΔt : 0 < Δt) (v : ℕ → ℝ) :
    Continuous (piecewiseLinearMesh Δt v) := by
  rw [continuous_iff_continuousAt]
  let L : ℕ → ℝ → ℝ := fun k s ↦ v k + (v (k + 1) - v k) * (s / Δt - (k : ℝ))
  have hL_cont : ∀ k : ℕ, Continuous (L k) := fun k ↦ by
    dsimp only [L]
    fun_prop
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀_neg | rfl | ht₀_pos
  · refine (continuousAt_const (y := v 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht₀_neg] with s hs
    exact piecewiseLinearMesh_of_nonpos (le_of_lt hs) v
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · refine continuousWithinAt_const.congr
        (fun s hs ↦ piecewiseLinearMesh_of_nonpos hs v) (piecewiseLinearMesh_zero Δt v)
    · have heq : EqOn (piecewiseLinearMesh Δt v) (L 0) (Icc 0 Δt) := fun s hs ↦ by
        have hs' : s ∈ Icc (((0 : ℕ) : ℝ) * Δt) (((0 + 1 : ℕ) : ℝ) * Δt) := by simpa using hs
        exact piecewiseLinearMesh_eq_on_Icc hΔt v hs'
      have hc0 : ContinuousWithinAt (piecewiseLinearMesh Δt v) (Icc 0 Δt) 0 :=
        ((hL_cont 0).continuousWithinAt).congr heq (heq ⟨le_rfl, hΔt.le⟩)
      exact hc0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hΔt)
  · set k : ℕ := Nat.floor (t₀ / Δt)
    have hdiv_nn : 0 ≤ t₀ / Δt := div_nonneg ht₀_pos.le hΔt.le
    have hk_le : (k : ℝ) * Δt ≤ t₀ := (le_div_iff₀ hΔt).mp (Nat.floor_le hdiv_nn)
    have hk_lt : t₀ < ((k + 1 : ℕ) : ℝ) * Δt := by
      have hlt : t₀ / Δt < (k : ℝ) + 1 := Nat.lt_floor_add_one (t₀ / Δt)
      have hlt' : t₀ < ((k : ℝ) + 1) * Δt := (div_lt_iff₀ hΔt).mp hlt
      exact_mod_cast hlt'
    rcases hk_le.eq_or_lt with h_eq | hk_strict
    · have hk_pos : 0 < k := by
        by_contra hk0
        have hk_zero : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk_zero, Nat.cast_zero, zero_mul] at h_eq
        linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hkm : k = m + 1 := hm
      have ht₀_eq : t₀ = ((m + 1 : ℕ) : ℝ) * Δt := by rw [← h_eq, hkm]
      rw [ht₀_eq, continuousAt_iff_continuous_left_right]
      have hm_lt : (m : ℝ) * Δt < ((m + 1 : ℕ) : ℝ) * Δt := by
        push_cast; linarith
      refine ⟨?_, ?_⟩
      · have heq_l : EqOn (piecewiseLinearMesh Δt v) (L m)
            (Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt)) :=
          fun s hs ↦ piecewiseLinearMesh_eq_on_Icc hΔt v hs
        have hcl : ContinuousWithinAt (piecewiseLinearMesh Δt v)
            (Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt)) (((m + 1 : ℕ) : ℝ) * Δt) :=
          ((hL_cont m).continuousWithinAt).congr heq_l (heq_l ⟨hm_lt.le, le_rfl⟩)
        exact hcl.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hm_lt)
      · have hr_lt : ((m + 1 : ℕ) : ℝ) * Δt < ((m + 1 + 1 : ℕ) : ℝ) * Δt := by
          push_cast; linarith
        have heq_r : EqOn (piecewiseLinearMesh Δt v) (L (m + 1))
            (Icc (((m + 1 : ℕ) : ℝ) * Δt) (((m + 1 + 1 : ℕ) : ℝ) * Δt)) :=
          fun s hs ↦ piecewiseLinearMesh_eq_on_Icc hΔt v hs
        have hcr : ContinuousWithinAt (piecewiseLinearMesh Δt v)
            (Icc (((m + 1 : ℕ) : ℝ) * Δt) (((m + 1 + 1 : ℕ) : ℝ) * Δt))
            (((m + 1 : ℕ) : ℝ) * Δt) :=
          ((hL_cont (m + 1)).continuousWithinAt).congr heq_r (heq_r ⟨le_rfl, hr_lt.le⟩)
        exact hcr.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr_lt)
    · refine (hL_cont k).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hk_strict hk_lt] with s hs
      exact piecewiseLinearMesh_eq_on_Icc hΔt v hs

/-- Open-cell differentiability of `piecewiseLinearMesh Δt v` on `(k * Δt, (k + 1) * Δt)`. -/
theorem hasDerivAt_piecewiseLinearMesh {Δt t : ℝ} (hΔt : 0 < Δt) (v : ℕ → ℝ) {k : ℕ}
    (ht : t ∈ Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) :
    HasDerivAt (piecewiseLinearMesh Δt v) ((v (k + 1) - v k) / Δt) t := by
  have hd_aff : HasDerivAt (fun s : ℝ ↦ v k + (v (k + 1) - v k) * (s / Δt - (k : ℝ)))
      ((v (k + 1) - v k) / Δt) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / Δt - (k : ℝ)) (1 / Δt) t :=
      ((hasDerivAt_id t).div_const Δt).sub_const (k : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ v k + (v (k + 1) - v k) * (s / Δt - (k : ℝ)))
        ((v (k + 1) - v k) * (1 / Δt)) t :=
      (h1.const_mul (v (k + 1) - v k)).const_add (v k)
    exact h2.congr_deriv (by ring)
  refine hd_aff.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact piecewiseLinearMesh_eq_on_Icc hΔt v hs

/-! ### 2. Exact L1 Caputo and Marchaud–Caputo Quadrature Identities -/

private lemma integrableOn_and_setIntegral_Ioo_nat_mul_eq_sum {Δt : ℝ} (hΔt : 0 < Δt)
    {g : ℝ → ℝ} : ∀ (N : ℕ),
      (∀ k < N, IntegrableOn g (Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt))) →
      IntegrableOn g (Ioo 0 ((N : ℝ) * Δt)) ∧
        (∫ s in Ioo 0 ((N : ℝ) * Δt), g s) =
          ∑ k ∈ Finset.range N, ∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), g s
  | 0, _ => by simp
  | 1, hg => by
    have h0 := hg 0 Nat.zero_lt_one
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at h0 ⊢
    simpa [Finset.range_one] using h0
  | m + 2, hg => by
    have hm_ih := integrableOn_and_setIntegral_Ioo_nat_mul_eq_sum hΔt (m + 1)
      fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)
    have hcell : IntegrableOn g (Ioo (((m + 1 : ℕ) : ℝ) * Δt) (((m + 2 : ℕ) : ℝ) * Δt)) :=
      hg (m + 1) (Nat.lt_succ_self _)
    have hcell_Ico : IntegrableOn g (Ico (((m + 1 : ℕ) : ℝ) * Δt) (((m + 2 : ℕ) : ℝ) * Δt)) :=
      (integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr hcell
    have ha_pos : 0 < ((m + 1 : ℕ) : ℝ) * Δt :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hΔt
    have hab : ((m + 1 : ℕ) : ℝ) * Δt < ((m + 2 : ℕ) : ℝ) * Δt := by
      gcongr; norm_num
    have hunion : Ioo 0 (((m + 2 : ℕ) : ℝ) * Δt) =
        Ioo 0 (((m + 1 : ℕ) : ℝ) * Δt) ∪ Ico (((m + 1 : ℕ) : ℝ) * Δt) (((m + 2 : ℕ) : ℝ) * Δt) :=
      (Ioo_union_Ico_eq_Ioo ha_pos hab.le).symm
    have hdisj : Disjoint (Ioo 0 (((m + 1 : ℕ) : ℝ) * Δt))
        (Ico (((m + 1 : ℕ) : ℝ) * Δt) (((m + 2 : ℕ) : ℝ) * Δt)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    refine ⟨by rw [hunion]; exact hm_ih.1.union hcell_Ico, ?_⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hm_ih.1 hcell_Ico,
      integral_Ico_eq_integral_Ioo, hm_ih.2, ← Finset.sum_range_succ]

private lemma integrableOn_sub_rpow_cell {p a b T : ℝ} (hp : -1 < p) (hab : a ≤ b) (hbT : b ≤ T) :
    IntegrableOn (fun s : ℝ ↦ (T - s) ^ p) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (T - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ p) volume a T := by
    simpa [sub_self] using (h0.comp_sub_left T).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hab.trans hbT)).mp h1).mono_set
    (Ioo_subset_Ioo_right hbT)

private lemma integral_sub_rpow_cell {p a b T : ℝ} (hp : -1 < p) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ s in Ioo a b, (T - s) ^ p) = ((T - a) ^ (p + 1) - (T - b) ^ (p + 1)) / (p + 1) := by
  have hall : ∀ c ≤ T, (∫ s in Ioo c T, (T - s) ^ p) = (T - c) ^ (p + 1) / (p + 1) :=
    fun c hcT ↦ by
      rcases hcT.eq_or_lt with rfl | hlt
      · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcT,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) T, sub_self,
          integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · rcases hbT.eq_or_lt with rfl | hbT_lt
    · rw [hall a hab_lt.le, sub_self, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
    · have hunion : Ioo a T = Ioo a b ∪ Ico b T := (Ioo_union_Ico_eq_Ioo hab_lt hbT_lt.le).symm
      have hdisj : Disjoint (Ioo a b) (Ico b T) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      have hint_ab := integrableOn_sub_rpow_cell hp hab_lt.le hbT_lt.le
      have hint_bT_Ioo := integrableOn_sub_rpow_cell hp hbT_lt.le le_rfl
      have hint_bT_Ico : IntegrableOn (fun s : ℝ ↦ (T - s) ^ p) (Ico b T) :=
        (integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr hint_bT_Ioo
      have hsum : (∫ s in Ioo a T, (T - s) ^ p) =
          (∫ s in Ioo a b, (T - s) ^ p) + ∫ s in Ioo b T, (T - s) ^ p := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ico hint_ab hint_bT_Ico,
          integral_Ico_eq_integral_Ioo]
      rw [hall a (hab_lt.le.trans hbT_lt.le), hall b hbT_lt.le] at hsum
      linarith [sub_div ((T - a) ^ (p + 1)) ((T - b) ^ (p + 1)) (p + 1)]

/-- **Exact L1 Caputo finite-difference quadrature identity**: for $\alpha < 1$, $\Delta t > 0$,
$v : \mathbb{N} \to \mathbb{R}$, and $N \in \mathbb{N}$, the classical Caputo fractional derivative
of the piecewise-linear interpolant `piecewiseLinearMesh Δt v` at $N \Delta t$ equals the L1
quadrature sum. -/
theorem caputoDeriv_piecewiseLinearMesh {α Δt : ℝ} (hα : α < 1) (hΔt : 0 < Δt)
    (v : ℕ → ℝ) (N : ℕ) :
    caputoDeriv α 0 (piecewiseLinearMesh Δt v) ((N : ℝ) * Δt) =
      (Δt ^ (-α) / Real.Gamma (2 - α)) *
        ∑ k ∈ Finset.range N, (v (k + 1) - v k) *
          (((N - k : ℕ) : ℝ) ^ (1 - α) - ((N - k - 1 : ℕ) : ℝ) ^ (1 - α)) := by
  let f : ℝ → ℝ := piecewiseLinearMesh Δt v
  set T : ℝ := (N : ℝ) * Δt
  let g : ℝ → ℝ := fun s ↦ ((T - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv f s
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α_pos).ne'
  have hG2_eq : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α_pos.ne']
  have hcell_eq : ∀ k < N, ∀ s ∈ Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt),
      g s = (((v (k + 1) - v k) / Δt) / Real.Gamma (1 - α)) * (T - s) ^ (-α) := by
    intro k _ s hs
    dsimp only [g, f]
    rw [(hasDerivAt_piecewiseLinearMesh hΔt v hs).deriv, show (1 - α) - 1 = -α by ring]
    ring
  have hcell_int : ∀ k < N,
      IntegrableOn g (Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) := by
    intro k hk
    have hk1 : ((k + 1 : ℕ) : ℝ) * Δt ≤ T := by
      dsimp only [T]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hΔt.le
    have hab : (k : ℝ) * Δt ≤ ((k + 1 : ℕ) : ℝ) * Δt := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔt.le
    have hbase : IntegrableOn
        (fun s ↦ (((v (k + 1) - v k) / Δt) / Real.Gamma (1 - α)) * (T - s) ^ (-α))
        (Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) :=
      (integrableOn_sub_rpow_cell (p := -α) (by linarith) hab hk1).const_mul _
    exact IntegrableOn.congr_fun hbase (fun s hs ↦ (hcell_eq k hk s hs).symm) measurableSet_Ioo
  have hsplit := (integrableOn_and_setIntegral_Ioo_nat_mul_eq_sum hΔt N hcell_int).2
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  simp only [smul_eq_mul]
  change (∫ s in Ioo 0 ((N : ℝ) * Δt), g s) = _
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  have hk1_le : k + 1 ≤ N := Nat.succ_le_of_lt hk_lt
  have hab : (k : ℝ) * Δt ≤ ((k + 1 : ℕ) : ℝ) * Δt :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔt.le
  have hbT : ((k + 1 : ℕ) : ℝ) * Δt ≤ T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk1_le) hΔt.le
  have hint_val : (∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), g s) =
      (((v (k + 1) - v k) / Δt) / Real.Gamma (1 - α)) *
        (((T - (k : ℝ) * Δt) ^ (1 - α) - (T - ((k + 1 : ℕ) : ℝ) * Δt) ^ (1 - α)) / (1 - α)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (hcell_eq k hk_lt), integral_const_mul,
      integral_sub_rpow_cell (by linarith : -1 < -α) hab hbT, show -α + 1 = 1 - α by ring]
  have hTa : (T - (k : ℝ) * Δt) ^ (1 - α) = ((N - k : ℕ) : ℝ) ^ (1 - α) * Δt ^ (1 - α) := by
    have hsub : T - (k : ℝ) * Δt = ((N - k : ℕ) : ℝ) * Δt := by
      dsimp only [T]
      rw [Nat.cast_sub hk_lt.le]; ring
    rw [hsub, Real.mul_rpow (Nat.cast_nonneg _) hΔt.le]
  have hTb : (T - ((k + 1 : ℕ) : ℝ) * Δt) ^ (1 - α) =
      ((N - k - 1 : ℕ) : ℝ) ^ (1 - α) * Δt ^ (1 - α) := by
    have hsub : T - ((k + 1 : ℕ) : ℝ) * Δt = ((N - k - 1 : ℕ) : ℝ) * Δt := by
      dsimp only [T]
      rw [Nat.sub_sub, Nat.cast_sub hk1_le]; ring
    rw [hsub, Real.mul_rpow (Nat.cast_nonneg _) hΔt.le]
  have hΔt_pow : Δt ^ (1 - α) / Δt = Δt ^ (-α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one Δt, ← Real.rpow_add hΔt]
    congr 1; ring
  rw [hint_val, hTa, hTb, hG2_eq]
  have hfactor : (((v (k + 1) - v k) / Δt) / Real.Gamma (1 - α)) *
        ((((N - k : ℕ) : ℝ) ^ (1 - α) * Δt ^ (1 - α) -
          ((N - k - 1 : ℕ) : ℝ) ^ (1 - α) * Δt ^ (1 - α)) / (1 - α)) =
      ((Δt ^ (1 - α) / Δt) / ((1 - α) * Real.Gamma (1 - α))) *
        ((v (k + 1) - v k) *
          (((N - k : ℕ) : ℝ) ^ (1 - α) - ((N - k - 1 : ℕ) : ℝ) ^ (1 - α))) := by
    field_simp [hΔt.ne', h1α_pos.ne', hG1]
  rw [hfactor, hΔt_pow]

private lemma marchaudCaputo_cell_eq {α Δt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt)
    (v : ℕ → ℝ) {N k : ℕ} (hk : k < N) :
    let f : ℝ → ℝ := piecewiseLinearMesh Δt v
    let T : ℝ := (N : ℝ) * Δt
    let bTerm : ℕ → ℝ := fun j ↦ (T - (j : ℝ) * Δt) ^ (-α) * (v N - v j)
    IntegrableOn (fun s ↦ (T - s) ^ (-1 - α) * (f T - f s))
        (Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) ∧
      α * (∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt),
          (T - s) ^ (-1 - α) * (f T - f s)) =
        (∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), (T - s) ^ (-α) * deriv f s) +
          bTerm (k + 1) - bTerm k := by
  intro f T bTerm
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  let mSlope : ℝ := (v (k + 1) - v k) / Δt
  set a : ℝ := (k : ℝ) * Δt
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * Δt
  have hab : a < b := by
    dsimp only [a, b]; gcongr; exact Nat.lt_succ_self k
  have hb_sub_a : b - a = Δt := by
    dsimp only [a, b]; push_cast; ring
  have hfT : f T = v N := piecewiseLinearMesh_nat_mul hΔt v N
  set c_k : ℝ := (v N - v k) - mSlope * (T - a)
  have hdecomp : ∀ s ∈ Ioo a b,
      (T - s) ^ (-1 - α) * (f T - f s) = c_k * (T - s) ^ (-1 - α) + mSlope * (T - s) ^ (-α) := by
    intro s hs
    have hts : 0 < T - s := by
      have hbT : b ≤ T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hΔt.le
      linarith [hs.2]
    have hfs : f s = v k + mSlope * (s - a) := by
      dsimp only [f, mSlope, a]
      rw [piecewiseLinearMesh_eq_on_Icc hΔt v (Ioo_subset_Icc_self hs)]
      field_simp [hΔt.ne']
    have hdiff_f : f T - f s = c_k + mSlope * (T - s) := by
      rw [hfT, hfs]; dsimp only [c_k]; ring
    have hpow_mul : (T - s) ^ (-1 - α) * (T - s) = (T - s) ^ (-α) := by
      calc (T - s) ^ (-1 - α) * (T - s)
          = (T - s) ^ (-1 - α) * (T - s) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (T - s) ^ (-α) := by rw [← Real.rpow_add hts]; congr 1; ring
    rw [hdiff_f, mul_add, mul_comm ((T - s) ^ (-1 - α)) c_k,
      show (T - s) ^ (-1 - α) * (mSlope * (T - s)) =
        mSlope * ((T - s) ^ (-1 - α) * (T - s)) by ring, hpow_mul]
  have hgCap_eq : ∀ s ∈ Ioo a b, (T - s) ^ (-α) * deriv f s = mSlope * (T - s) ^ (-α) := by
    intro s hs
    dsimp only [f, mSlope]
    rw [(hasDerivAt_piecewiseLinearMesh hΔt v hs).deriv, mul_comm]
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with hk_last | hk_lt_N
  · have hk_last' : k + 1 = N := hk_last
    have hb_eq_T : b = T := by
      dsimp only [b, T]; rw [hk_last']
    have hTa : T - a = Δt := by rw [← hb_eq_T, hb_sub_a]
    have hck_zero : c_k = 0 := by
      dsimp only [c_k, mSlope]
      rw [hTa, div_mul_cancel₀ _ hΔt.ne', hk_last']
      ring
    have hgMC_last : ∀ s ∈ Ioo a b,
        (T - s) ^ (-1 - α) * (f T - f s) = mSlope * (T - s) ^ (-α) := by
      intro s hs
      rw [hdecomp s hs, hck_zero, zero_mul, zero_add]
    have hint_p : IntegrableOn (fun s ↦ mSlope * (T - s) ^ (-α)) (Ioo a b) :=
      (integrableOn_sub_rpow_cell (by linarith) hab.le hb_eq_T.le).const_mul mSlope
    refine ⟨IntegrableOn.congr_fun hint_p (fun s hs ↦ (hgMC_last s hs).symm)
      measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hgMC_last,
      setIntegral_congr_fun measurableSet_Ioo hgCap_eq,
      integral_const_mul, integral_sub_rpow_cell (by linarith : -1 < -α) hab.le hb_eq_T.le,
      show -α + 1 = 1 - α by ring, hb_eq_T, sub_self,
      Real.zero_rpow h1α_pos.ne', sub_zero]
    have hbN : bTerm (k + 1) = 0 := by
      dsimp only [bTerm]; rw [hk_last']; simp
    have hbk : bTerm k = (v N - v k) * Δt ^ (-α) := by
      dsimp only [bTerm]; rw [show T - (k : ℝ) * Δt = Δt from hTa, mul_comm]
    have hm_pow : mSlope * Δt ^ (1 - α) = (v N - v k) * Δt ^ (-α) := by
      dsimp only [mSlope]
      rw [hk_last', div_mul_eq_mul_div, mul_div_assoc,
        div_eq_mul_inv, ← Real.rpow_neg_one Δt, ← Real.rpow_add hΔt,
        show (1 - α) + -1 = -α by ring]
    rw [hbN, hbk, show T - a = Δt from hTa]
    have halg : α * (mSlope * (Δt ^ (1 - α) / (1 - α))) =
        mSlope * (Δt ^ (1 - α) / (1 - α)) - mSlope * Δt ^ (1 - α) := by
      field_simp [h1α_pos.ne']; ring
    linarith [halg, hm_pow]
  · have hb_lt_T : b < T := by
      dsimp only [b, T]; gcongr
    have hTb_pos : 0 < T - b := sub_pos.mpr hb_lt_T
    have hTa_pos : 0 < T - a := by linarith [hab]
    have hint_1 : IntegrableOn (fun s ↦ c_k * (T - s) ^ (-1 - α)) (Ioo a b) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl (by linarith [hs.2]))
    have hint_2 : IntegrableOn (fun s ↦ mSlope * (T - s) ^ (-α)) (Ioo a b) :=
      (integrableOn_sub_rpow_cell (by linarith) hab.le hb_lt_T.le).const_mul mSlope
    refine ⟨IntegrableOn.congr_fun (hint_1.add hint_2) (fun s hs ↦ (hdecomp s hs).symm)
      measurableSet_Ioo, ?_⟩
    have hint_rpow1 : (∫ s in Ioo a b, (T - s) ^ (-1 - α)) =
        ((T - a) ^ (-α) - (T - b) ^ (-α)) / (-α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-1 - α)) T]
      have h0_not_mem : (0 : ℝ) ∉ uIcc (T - b) (T - a) := by
        rw [uIcc_of_le (by linarith : T - b ≤ T - a)]
        intro hmem
        linarith [hmem.1]
      rw [integral_rpow (Or.inr ⟨by linarith [hα0], h0_not_mem⟩),
        show -1 - α + 1 = -α by ring]
    rw [setIntegral_congr_fun measurableSet_Ioo hdecomp, integral_add hint_1 hint_2,
      integral_const_mul, integral_const_mul, hint_rpow1,
      setIntegral_congr_fun measurableSet_Ioo hgCap_eq, integral_const_mul,
      integral_sub_rpow_cell (by linarith : -1 < -α) hab.le hb_lt_T.le,
      show -α + 1 = 1 - α by ring]
    have hTa_split : (T - a) ^ (1 - α) = (T - a) * (T - a) ^ (-α) := by
      rw [sub_eq_add_neg 1 α, Real.rpow_add hTa_pos 1 (-α), Real.rpow_one]
    have hTb_split : (T - b) ^ (1 - α) = (T - b) * (T - b) ^ (-α) := by
      rw [sub_eq_add_neg 1 α, Real.rpow_add hTb_pos 1 (-α), Real.rpow_one]
    have hck_a : c_k + mSlope * (T - a) = v N - v k := by
      dsimp only [c_k]; ring
    have hck_b : c_k + mSlope * (T - b) = v N - v (k + 1) := by
      dsimp only [c_k, mSlope]
      have h1 : (T - b) - (T - a) = -Δt := by linarith [hb_sub_a]
      calc (v N - v k) - (v (k + 1) - v k) / Δt * (T - a) +
            (v (k + 1) - v k) / Δt * (T - b)
          = (v N - v k) + (v (k + 1) - v k) / Δt * ((T - b) - (T - a)) := by ring
        _ = (v N - v k) + (v (k + 1) - v k) / Δt * (-Δt) := by rw [h1]
        _ = v N - v (k + 1) := by field_simp [hΔt.ne']; ring
    have hb1 : bTerm (k + 1) = (T - b) ^ (-α) * (v N - v (k + 1)) := rfl
    have hb0 : bTerm k = (T - a) ^ (-α) * (v N - v k) := rfl
    rw [hb1, hb0, ← hck_b, ← hck_a]
    have halg1 : α * (c_k * (((T - a) ^ (-α) - (T - b) ^ (-α)) / (-α))) =
        c_k * ((T - b) ^ (-α) - (T - a) ^ (-α)) := by
      field_simp [hα0.ne']; ring
    have halg2 : α * (mSlope * (((T - a) ^ (1 - α) - (T - b) ^ (1 - α)) / (1 - α))) =
        mSlope * (((T - a) ^ (1 - α) - (T - b) ^ (1 - α)) / (1 - α)) -
          mSlope * ((T - a) ^ (1 - α) - (T - b) ^ (1 - α)) := by
      field_simp [h1α_pos.ne']; ring
    rw [mul_add, halg1, halg2, hTa_split, hTb_split]
    ring

/-- **Marchaud–Caputo / Caputo equivalence on uniform piecewise-linear meshes**: for
$0 < \alpha < 1$, $\Delta t > 0$, $v : \mathbb{N} \to \mathbb{R}$, and $N \in \mathbb{N}$,
`marchaudCaputoDeriv` and `caputoDeriv` coincide at $N \Delta t$ on `piecewiseLinearMesh Δt v`. -/
theorem marchaudCaputoDeriv_piecewiseLinearMesh {α Δt : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΔt : 0 < Δt) (v : ℕ → ℝ) (N : ℕ) :
    marchaudCaputoDeriv α 0 (piecewiseLinearMesh Δt v) ((N : ℝ) * Δt) =
      caputoDeriv α 0 (piecewiseLinearMesh Δt v) ((N : ℝ) * Δt) := by
  rcases eq_zero_or_pos N with rfl | hN
  · simp [caputoDeriv_def]
  · let f : ℝ → ℝ := piecewiseLinearMesh Δt v
    set T : ℝ := (N : ℝ) * Δt
    have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr hN) hΔt
    let bTerm : ℕ → ℝ := fun j ↦ (T - (j : ℝ) * Δt) ^ (-α) * (v N - v j)
    let gMC : ℝ → ℝ := fun s ↦ (T - s) ^ (-1 - α) * (f T - f s)
    let gCap : ℝ → ℝ := fun s ↦ (T - s) ^ (-α) * deriv f s
    have hcell_cap_int : ∀ k < N,
        IntegrableOn gCap (Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) := by
      intro k hk
      have hab : (k : ℝ) * Δt ≤ ((k + 1 : ℕ) : ℝ) * Δt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔt.le
      have hbT : ((k + 1 : ℕ) : ℝ) * Δt ≤ T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hΔt.le
      have hbase : IntegrableOn (fun s ↦ (T - s) ^ (-α) * ((v (k + 1) - v k) / Δt))
          (Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) :=
        (integrableOn_sub_rpow_cell (p := -α) (by linarith) hab hbT).mul_const _
      refine IntegrableOn.congr_fun hbase (fun s hs ↦ ?_) measurableSet_Ioo
      dsimp only [gCap, f]
      rw [(hasDerivAt_piecewiseLinearMesh hΔt v hs).deriv]
    have hsplit_mc := (integrableOn_and_setIntegral_Ioo_nat_mul_eq_sum hΔt N
      fun k hk ↦ (marchaudCaputo_cell_eq hα0 hα1 hΔt v hk).1).2
    have hsplit_cap := (integrableOn_and_setIntegral_Ioo_nat_mul_eq_sum hΔt N hcell_cap_int).2
    have htel : ∑ k ∈ Finset.range N, (bTerm (k + 1) - bTerm k) = bTerm N - bTerm 0 :=
      Finset.sum_range_sub bTerm N
    have hbN_zero : bTerm N = 0 := by
      dsimp only [bTerm]; simp
    have hb0_eq : bTerm 0 = (T - 0) ^ (-α) * (f T - f 0) := by
      dsimp only [bTerm, f]
      rw [Nat.cast_zero, zero_mul, piecewiseLinearMesh_nat_mul hΔt v N,
        piecewiseLinearMesh_zero Δt v]
    have hsum_id : α * (∫ s in Ioo 0 T, gMC s) =
        (∫ s in Ioo 0 T, gCap s) + bTerm N - bTerm 0 := by
      dsimp only [T, gMC, gCap] at hsplit_mc hsplit_cap ⊢
      rw [hsplit_mc, hsplit_cap, Finset.mul_sum]
      calc ∑ k ∈ Finset.range N, α * (∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt),
              (T - s) ^ (-1 - α) * (f T - f s))
          = ∑ k ∈ Finset.range N,
              ((∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), (T - s) ^ (-α) * deriv f s) +
                (bTerm (k + 1) - bTerm k)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [(marchaudCaputo_cell_eq hα0 hα1 hΔt v (Finset.mem_range.mp hk)).2, add_sub_assoc]
        _ = (∑ k ∈ Finset.range N,
              ∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), (T - s) ^ (-α) * deriv f s) +
              (bTerm N - bTerm 0) := by
            rw [Finset.sum_add_distrib, htel]
        _ = (∑ k ∈ Finset.range N,
              ∫ s in Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), (T - s) ^ (-α) * deriv f s) +
              bTerm N - bTerm 0 := by ring
    have hraw_eq : marchaudCaputoRaw α 0 f T = ∫ s in Ioo 0 T, gCap s := by
      rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr hT_pos)]
      simp only [smul_eq_mul]
      change (T - 0) ^ (-α) * (f T - f 0) + α * (∫ s in Ioo 0 T, gMC s) = _
      rw [hsum_id, hbN_zero, hb0_eq]
      ring
    rw [marchaudCaputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def]
    simp only [smul_eq_mul]
    change (Real.Gamma (1 - α))⁻¹ * marchaudCaputoRaw α 0 f T = _
    rw [hraw_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [gCap]
    rw [show (1 - α) - 1 = -α by ring]
    ring

/-! ### 3. Linear Benchmark Witness -/

/-- **Linear benchmark witness for L1 quadrature**: on the linear nodal sequence
$v_k = k \Delta t$, the L1 Caputo finite-difference quadrature telescopes to the exact power rule
$(N \Delta t)^{1 - \alpha} / \Gamma(2 - \alpha)$ for all $\alpha < 1$, $\Delta t > 0$, and
$N \in \mathbb{N}$. -/
theorem caputoDeriv_piecewiseLinearMesh_linear {α Δt : ℝ} (hα : α < 1) (hΔt : 0 < Δt) (N : ℕ) :
    caputoDeriv α 0 (piecewiseLinearMesh Δt (fun k ↦ (k : ℝ) * Δt)) ((N : ℝ) * Δt) =
      ((N : ℝ) * Δt) ^ (1 - α) / Real.Gamma (2 - α) := by
  rw [caputoDeriv_piecewiseLinearMesh hα hΔt (fun k ↦ (k : ℝ) * Δt) N]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  let g : ℕ → ℝ := fun k ↦ ((N - k : ℕ) : ℝ) ^ (1 - α)
  have hsum : (∑ k ∈ Finset.range N, ((((k + 1 : ℕ) : ℝ) * Δt) - ((k : ℝ) * Δt)) *
        (((N - k : ℕ) : ℝ) ^ (1 - α) - ((N - k - 1 : ℕ) : ℝ) ^ (1 - α))) =
      Δt * (N : ℝ) ^ (1 - α) := by
    have hcongr : (∑ k ∈ Finset.range N, ((((k + 1 : ℕ) : ℝ) * Δt) - ((k : ℝ) * Δt)) *
          (((N - k : ℕ) : ℝ) ^ (1 - α) - ((N - k - 1 : ℕ) : ℝ) ^ (1 - α))) =
        ∑ k ∈ Finset.range N, Δt * (g k - g (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      rw [Nat.sub_sub]
      push_cast
      ring
    rw [hcongr, ← Finset.mul_sum, Finset.sum_range_sub' g N]
    dsimp only [g]
    rw [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Real.zero_rpow h1α_pos.ne', sub_zero]
  rw [hsum]
  have hpow : Δt ^ (-α) * (Δt * (N : ℝ) ^ (1 - α)) = ((N : ℝ) * Δt) ^ (1 - α) := by
    calc Δt ^ (-α) * (Δt * (N : ℝ) ^ (1 - α))
        = (Δt ^ (-α) * Δt ^ (1 : ℝ)) * (N : ℝ) ^ (1 - α) := by rw [Real.rpow_one]; ring
      _ = Δt ^ (1 - α) * (N : ℝ) ^ (1 - α) := by
          rw [← Real.rpow_add hΔt, show -α + 1 = 1 - α by ring]
      _ = ((N : ℝ) * Δt) ^ (1 - α) := by
          rw [mul_comm, ← Real.mul_rpow (Nat.cast_nonneg N) hΔt.le]
  calc (Δt ^ (-α) / Real.Gamma (2 - α)) * (Δt * (N : ℝ) ^ (1 - α))
      = (Δt ^ (-α) * (Δt * (N : ℝ) ^ (1 - α))) / Real.Gamma (2 - α) := by ring
    _ = ((N : ℝ) * Δt) ^ (1 - α) / Real.Gamma (2 - α) := by rw [hpow]

end MeasureTheory
