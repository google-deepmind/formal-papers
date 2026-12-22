module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.ClassicalSolutions

import PaperLib.Analysis.PDE.SemilinearParabolicODE.DuhamelRegularity
import PaperLib.Analysis.PDE.SemilinearParabolicODE.EnergyBounds
import PaperLib.Analysis.PDE.SemilinearParabolicODE.MildSolutions
import PaperLib.Analysis.PDE.SemilinearParabolicODE.SpectralBasis
import PaperLib.Analysis.PDE.SemilinearParabolicODE.SpectralSemigroup
import Mathlib.Tactic.Linarith

/-!
# Henry Local and Global Well-Posedness for Coupled Parabolic--ODE Systems

Unconditional local and global classical well-posedness theorems (D.~Henry, *Geometric Theory of
Semilinear Parabolic Equations*, Lecture Notes in Mathematics, vol.~840, Springer, 1981,
Definition~3.3.1, Theorem~3.3.3, Theorem~3.3.4, §3.3 Exercise~1, and Theorem~3.5.2) proved under
standard Lean axioms for the one-dimensional semilinear parabolic--ODE system on $(0, l)$
($l > 0$, $a \neq 0$, $c \in \mathbb{R}$):
$$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y), \qquad
  \dot{y} = c^2 y + f_2(t, x, y), \qquad x(0, t) = x(l, t) = 0,$$
together with single-datum global well-posedness criteria and the forward-complete evolution
cocycle `SemilinearParabolicODE.coupledParabolicODEFlow`.

## Main declarations

* `SemilinearParabolicODE.henry_local_wellposedness_coupledParabolicODE`: local classical existence
  and overlapping-interval uniqueness theorem.
* `SemilinearParabolicODE.henry_local_existence_coupledParabolicODE`,
  `SemilinearParabolicODE.henry_local_uniqueness_coupledParabolicODE`: projections of local
  existence and uniqueness.
* `SemilinearParabolicODE.henry_global_wellposedness_coupledParabolicODE`: global classical
  existence theorem under boundedness on bounded sets and linear growth along finite-interval
  solutions.
* `SemilinearParabolicODE.henry_global_wellposedness_unique_coupledParabolicODE`: global existence
  plus uniqueness on `[t₀, ∞)`.
* `SemilinearParabolicODE.global_wellposedness_of_apriori_bound`,
  `SemilinearParabolicODE.global_wellposedness_of_linear_growth`: single-datum a priori boundedness
  and global linear-growth criteria.
* `SemilinearParabolicODE.coupledParabolicODEFlow`,
  `SemilinearParabolicODE.coupledParabolicODEFlow_isSol`,
  `SemilinearParabolicODE.coupledParabolicODEFlow_init`,
  `SemilinearParabolicODE.coupledParabolicODEFlow_eq_of_isSol`,
  `SemilinearParabolicODE.coupledParabolicODEFlow_cocycle`,
  `SemilinearParabolicODE.coupledParabolicODEFlow_autonomous_shift`: forward-complete evolution
  cocycle and autonomous semigroup invariance.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace SemilinearParabolicODE

open Filter MeasureTheory PaperLib.SemilinearParabolicODE Set TauCeti
open scoped Real Topology InnerProductSpace

/-! ### 1. Private Regularity-Bootstrapping and Gluing Helpers -/

private def pickUpper (T_lim : WithTop ℝ) (t : ℝ) : ℝ :=
  match T_lim with
  | ⊤ => t + 1
  | (T_r : ℝ) => (t + T_r) / 2

private lemma lt_pickUpper {T_lim : WithTop ℝ} {t : ℝ} (ht : (t : WithTop ℝ) < T_lim) :
    t < pickUpper T_lim t := by
  cases T_lim with
  | top => dsimp [pickUpper]; linarith
  | coe T_r =>
    dsimp [pickUpper]
    have htr : t < T_r := WithTop.coe_lt_coe.mp ht
    linarith

private lemma pickUpper_lt {T_lim : WithTop ℝ} {t : ℝ} (ht : (t : WithTop ℝ) < T_lim) :
    (pickUpper T_lim t : WithTop ℝ) < T_lim := by
  cases T_lim with
  | top => exact WithTop.coe_lt_top _
  | coe T_r =>
    dsimp [pickUpper]
    have htr : t < T_r := WithTop.coe_lt_coe.mp ht
    exact WithTop.coe_lt_coe.mpr (by linarith)

/-- Bootstrapping a mild solution to a classical solution via `1/2`-Hölder smoothing, local Hölder
propagation of the forcing, `C¹` Duhamel regularity, and 1D elliptic `H²`-regularity. -/
private lemma isMild_implies_isClassical
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0) {T : WithTop ℝ}
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hmild : IsMildCoupledParabolicODESol hl a c t₀ T f₁ f₂ x₀ y₀ x y) :
    IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y := by
  obtain ⟨ht₀T, hx_cont, hy_cont, hduhamel⟩ := (isMildCoupledParabolicODESol_iff ..).mp hmild
  have hinit := hduhamel t₀ le_rfl ht₀T
  have hx_init : x t₀ = x₀ := by
    rw [hinit.1, dirichletDuhamel_init]
  have hy_init : y t₀ = y₀ := by
    rw [hinit.2]
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero]
  let g₁ : ℝ → DirichletH10Space l := fun s ↦ f₁ s (x s) (y s)
  let g₂ : ℝ → ℝ := fun s ↦ f₂ s (x s) (y s)
  obtain ⟨hg₁_cont, hg₂_cont⟩ := continuousOn_forcing_of_isLocHolderLocLipCoupledOn
    (S := {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T}) hf_reg (fun _ h ↦ h.1) hx_cont hy_cont
  have hlocal : ∀ tStar : ℝ, t₀ < tStar → (tStar : WithTop ℝ) < T →
      ContDiffAt ℝ 1 x tStar ∧ ContDiffAt ℝ 1 y tStar ∧
      ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
        ((x tStar).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
        dirichletH10ToL2L l (deriv x tStar) =
          a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) + dirichletH10ToL2L l (g₁ tStar) ∧
        deriv y tStar = c ^ 2 * y tStar + g₂ tStar := by
    intro tStar ht₀ htT
    let T_hi : ℝ := pickUpper T tStar
    have ht_hi : tStar < T_hi := lt_pickUpper htT
    have hThi_T : (T_hi : WithTop ℝ) < T := pickUpper_lt htT
    have ht₀_hi : t₀ < T_hi := ht₀.trans ht_hi
    have hIcc_sub : Icc t₀ T_hi ⊆ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} := fun s hs ↦
      ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hThi_T⟩
    have hIco_sub : Ico t₀ T_hi ⊆ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T} :=
      Ico_subset_Icc_self.trans hIcc_sub
    have hg₁_Icc : ContinuousOn g₁ (Icc t₀ T_hi) := hg₁_cont.mono hIcc_sub
    have hg₂_Icc : ContinuousOn g₂ (Icc t₀ T_hi) := hg₂_cont.mono hIcc_sub
    -- Part A: `y` regularity and ODE at `tStar`.
    have hy_eq_on : ∀ s ∈ Icc t₀ T_hi, y s = scalarDuhamel c t₀ y₀ g₂ s := fun s hs ↦ by
      rw [scalarDuhamel_def]
      exact (hduhamel s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt hThi_T)).2
    have hy_ev : y =ᶠ[𝓝 tStar] scalarDuhamel c t₀ y₀ g₂ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht₀ ht_hi) fun s hs ↦
        hy_eq_on s (Ioo_subset_Icc_self hs)
    have hy_cd : ContDiffAt ℝ 1 y tStar :=
      ((contDiffOn_scalarDuhamel ht₀_hi hg₂_Icc).contDiffAt
        (Ioo_mem_nhds ht₀ ht_hi)).congr_of_eventuallyEq hy_ev
    have hy_deriv : deriv y tStar = c ^ 2 * y tStar + g₂ tStar := by
      rw [hy_ev.deriv_eq, (hasDerivAt_scalarDuhamel ht₀_hi hg₂_Icc ⟨ht₀, ht_hi⟩).deriv,
        ← hy_eq_on tStar ⟨ht₀.le, ht_hi.le⟩]
    -- Part B: `1/2`-Hölder regularity of `(x, y)` on compact subintervals of `(t₀, T_hi)`.
    have hholder : ∀ a₀ b₀ : ℝ, t₀ < a₀ → a₀ < b₀ → b₀ < T_hi →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s₁ ∈ Icc a₀ b₀, ∀ s₂ ∈ Icc a₀ b₀,
          ‖x s₁ - x s₂‖ + |y s₁ - y s₂| ≤ C * Real.sqrt |s₁ - s₂| := by
      intro a₀ b₀ ha₀ hab hb₀
      have hIcc_b₀ : Icc t₀ b₀ ⊆ Icc t₀ T_hi := Icc_subset_Icc_right hb₀.le
      obtain ⟨C₁, hC₁, hbd₁⟩ := dirichletDuhamel_holder_half hl a t₀ a₀ b₀ ha₀ hab x₀
        (hg₁_Icc.mono hIcc_b₀)
      obtain ⟨C₂, hC₂, hbd₂⟩ := scalarDuhamel_lipschitzOn (c := c) (y₀ := y₀) ha₀ hab
        (hg₂_Icc.mono hIcc_b₀)
      refine ⟨C₁ + C₂ * Real.sqrt (b₀ - a₀), by positivity, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      have hs₁_sub : s₁ ∈ Icc t₀ T_hi := ⟨ha₀.le.trans hs₁.1, hs₁.2.trans hb₀.le⟩
      have hs₂_sub : s₂ ∈ Icc t₀ T_hi := ⟨ha₀.le.trans hs₂.1, hs₂.2.trans hb₀.le⟩
      have hx₁ := (hduhamel s₁ hs₁_sub.1 ((WithTop.coe_le_coe.mpr hs₁_sub.2).trans_lt hThi_T)).1
      have hx₂ := (hduhamel s₂ hs₂_sub.1 ((WithTop.coe_le_coe.mpr hs₂_sub.2).trans_lt hThi_T)).1
      have hy₁ := hy_eq_on s₁ hs₁_sub
      have hy₂ := hy_eq_on s₂ hs₂_sub
      have h1 : ‖x s₁ - x s₂‖ ≤ C₁ * Real.sqrt |s₁ - s₂| := by
        rw [hx₁, hx₂]; exact hbd₁ s₁ hs₁ s₂ hs₂
      have h2_lip : |y s₁ - y s₂| ≤ C₂ * |s₁ - s₂| := by
        rw [hy₁, hy₂]; exact hbd₂ s₁ hs₁ s₂ hs₂
      have hdiff_le : |s₁ - s₂| ≤ b₀ - a₀ := by
        rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      have hsqrt_mul : |s₁ - s₂| ≤ Real.sqrt (b₀ - a₀) * Real.sqrt |s₁ - s₂| :=
        calc |s₁ - s₂| = Real.sqrt |s₁ - s₂| * Real.sqrt |s₁ - s₂| :=
              (Real.mul_self_sqrt (abs_nonneg _)).symm
          _ ≤ Real.sqrt (b₀ - a₀) * Real.sqrt |s₁ - s₂| :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiff_le) (Real.sqrt_nonneg _)
      have h2 : |y s₁ - y s₂| ≤ C₂ * Real.sqrt (b₀ - a₀) * Real.sqrt |s₁ - s₂| := by
        calc |y s₁ - y s₂| ≤ C₂ * |s₁ - s₂| := h2_lip
          _ ≤ C₂ * (Real.sqrt (b₀ - a₀) * Real.sqrt |s₁ - s₂|) :=
            mul_le_mul_of_nonneg_left hsqrt_mul hC₂
          _ = C₂ * Real.sqrt (b₀ - a₀) * Real.sqrt |s₁ - s₂| := by ring
      linarith
    -- Part C: Local Hölder continuity of `g₁` near `tStar`, `C¹` regularity and elliptic `H²` lift.
    obtain ⟨t₁, t₂, ht₀₁, ht₁Star, htStar₂, ht₂hi, γ, hγ, K, hK, hg₁_holder⟩ :=
      exists_holderOn_forcing_of_holder_state hf_reg ht₀ ht_hi
        (hx_cont.mono hIco_sub) (hy_cont.mono hIco_sub) hholder
    have ht₁₂ : t₁ < t₂ := ht₁Star.trans htStar₂
    have hIcc₁₂ : Icc t₁ t₂ ⊆ Icc t₀ T_hi := Icc_subset_Icc ht₀₁.le ht₂hi.le
    have hx_restart : ∀ s ∈ Icc t₁ t₂, x s = dirichletDuhamel hl a t₁ (x t₁) g₁ s := by
      intro s hs
      have hs_Icc : s ∈ Icc t₀ T_hi := hIcc₁₂ hs
      have ht₁_Icc : t₁ ∈ Icc t₀ T_hi := hIcc₁₂ ⟨le_rfl, ht₁₂.le⟩
      have hxs := (hduhamel s hs_Icc.1 ((WithTop.coe_le_coe.mpr hs_Icc.2).trans_lt hThi_T)).1
      have hxt₁ := (hduhamel t₁ ht₁_Icc.1 ((WithTop.coe_le_coe.mpr ht₁_Icc.2).trans_lt hThi_T)).1
      rw [hxs, hxt₁]
      exact dirichletDuhamel_restart hl a t₀ t₁ s ht₀₁.le hs.1 x₀
        (hg₁_Icc.mono (Icc_subset_Icc_right hs_Icc.2))
    obtain ⟨hdu_cd, hdu_modal⟩ := contDiffOn_and_modal_deriv_dirichletDuhamel hl ht₁₂ hγ hK (x t₁)
      (hg₁_Icc.mono hIcc₁₂) hg₁_holder
    have hx_ev : x =ᶠ[𝓝 tStar] dirichletDuhamel hl a t₁ (x t₁) g₁ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht₁Star htStar₂) fun s hs ↦
        hx_restart s (Ioo_subset_Icc_self hs)
    have hx_cd : ContDiffAt ℝ 1 x tStar :=
      (hdu_cd.contDiffAt (Ioo_mem_nhds ht₁Star htStar₂)).congr_of_eventuallyEq hx_ev
    have hmodal_tStar : ∀ k : ℕ, ⟪deriv x tStar - g₁ tStar, dirichletSinMode hl k⟫_ℝ =
        -(a ^ 2 * dirichletEigVal l k) * ⟪x tStar, dirichletSinMode hl k⟫_ℝ := by
      intro k
      have hk := (hdu_modal tStar ⟨ht₁Star, htStar₂⟩).2 k
      rw [hx_ev.deriv_eq, hx_restart tStar ⟨ht₁Star.le, htStar₂.le⟩, ← dirichletDecayRate_def]
      exact hk
    obtain ⟨w, hw_low, hw_lap⟩ := exists_wkp_of_modal_laplacian hl ha (x tStar)
      (deriv x tStar - g₁ tStar) hmodal_tStar
    have hpde : dirichletH10ToL2L l (deriv x tStar) =
        a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) + dirichletH10ToL2L l (g₁ tStar) := by
      rw [hw_lap, map_sub, sub_add_cancel]
    exact ⟨hx_cd, hy_cd, w, hw_low, hpde, hy_deriv⟩
  rw [isClassicalCoupledParabolicODESol_iff]
  refine ⟨ht₀T, hx_init, hy_init, hx_cont, fun t ht ↦ (hlocal t ht.1 ht.2).1.contDiffWithinAt,
    hy_cont, fun t ht ↦ (hlocal t ht.1 ht.2).2.1.contDiffWithinAt,
    fun t ht₀ htT ↦ (hlocal t ht₀ htT).2.2⟩

/-- Gluing a directed family of classical solutions on `[t₀, T₁)` for all `T₁ < T_lim` into a
single classical solution on `[t₀, T_lim)`. -/
private lemma exists_classical_of_forall_lt
    {l a c t₀ : ℝ} (hl : 0 < l) {T_lim : WithTop ℝ} (ht₀_lim : (t₀ : WithTop ℝ) < T_lim)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    {x₀ : DirichletH10Space l} {y₀ : ℝ}
    (hsub : ∀ T₁ : ℝ, t₀ < T₁ → (T₁ : WithTop ℝ) < T_lim →
      ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T₁ : WithTop ℝ) f₁ f₂ x₀ y₀ x y) :
    ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l a c t₀ T_lim f₁ f₂ x₀ y₀ x y := by
  let x : ℝ → DirichletH10Space l := fun t ↦
    if ht : t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim then
      (hsub (pickUpper T_lim t) (ht.1.trans_lt (lt_pickUpper ht.2)) (pickUpper_lt ht.2)).choose t
    else x₀
  let y : ℝ → ℝ := fun t ↦
    if ht : t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim then
      (hsub (pickUpper T_lim t) (ht.1.trans_lt (lt_pickUpper ht.2))
        (pickUpper_lt ht.2)).choose_spec.choose t
    else y₀
  have hagree : ∀ {T₁ : ℝ} {x₁ : ℝ → DirichletH10Space l} {y₁ : ℝ → ℝ},
      (T₁ : WithTop ℝ) < T_lim →
      IsClassicalCoupledParabolicODESol l a c t₀ (T₁ : WithTop ℝ) f₁ f₂ x₀ y₀ x₁ y₁ →
      ∀ t : ℝ, t₀ ≤ t → t < T₁ → x t = x₁ t ∧ y t = y₁ t := by
    intro T₁ x₁ y₁ hT₁_lim hsol₁ t ht₀ htT₁
    have ht_lim : (t : WithTop ℝ) < T_lim := (WithTop.coe_lt_coe.mpr htT₁).trans hT₁_lim
    have ht : t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim := ⟨ht₀, ht_lim⟩
    have hsol_t := (hsub (pickUpper T_lim t) (ht₀.trans_lt (lt_pickUpper ht_lim))
      (pickUpper_lt ht_lim)).choose_spec.choose_spec
    have hu := classical_uniqueness_coupledParabolicODE hl hf_reg hsol_t hsol₁ ht₀
      (WithTop.coe_lt_coe.mpr (lt_pickUpper ht_lim)) (WithTop.coe_lt_coe.mpr htT₁)
    dsimp only [x, y]
    simp only [ht]
    exact hu
  have hT₀ : t₀ < pickUpper T_lim t₀ := lt_pickUpper ht₀_lim
  obtain ⟨x_init, y_init, hsol_init⟩ := hsub (pickUpper T_lim t₀) hT₀ (pickUpper_lt ht₀_lim)
  have hinit_eq := hagree (pickUpper_lt ht₀_lim) hsol_init t₀ le_rfl hT₀
  have hx_init : x t₀ = x₀ := hinit_eq.1.trans hsol_init.init_x
  have hy_init : y t₀ = y₀ := hinit_eq.2.trans hsol_init.init_y
  have hcont_xy : ContinuousOn x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} ∧
      ContinuousOn y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} := by
    have hpt : ∀ tStar ∈ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim},
        ContinuousWithinAt x {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} tStar ∧
        ContinuousWithinAt y {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} tStar := by
      intro tStar ⟨ht₀_s, ht_lim⟩
      let T₁ : ℝ := pickUpper T_lim tStar
      have ht_T₁ : tStar < T₁ := lt_pickUpper ht_lim
      have hT₁_lim : (T₁ : WithTop ℝ) < T_lim := pickUpper_lt ht_lim
      obtain ⟨x₁, y₁, hsol₁⟩ := hsub T₁ (ht₀_s.trans_lt ht_T₁) hT₁_lim
      have hS_inter : {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} ∩ Iio T₁ =
          {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (T₁ : WithTop ℝ)} := by
        ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Iio, WithTop.coe_lt_coe]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (WithTop.coe_lt_coe.mpr h.2).trans hT₁_lim⟩,
          h.2⟩⟩
      have hmem : Iio T₁ ∈ 𝓝 tStar := Iio_mem_nhds ht_T₁
      have hmem_w : Iio T₁ ∈ 𝓝[{t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim}] tStar :=
        nhdsWithin_le_nhds hmem
      have hx₁_c : ContinuousWithinAt x₁ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} tStar := by
        rw [← continuousWithinAt_inter' hmem_w, hS_inter]
        exact hsol₁.continuousOn_x tStar ⟨ht₀_s, WithTop.coe_lt_coe.mpr ht_T₁⟩
      have hy₁_c : ContinuousWithinAt y₁ {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} tStar := by
        rw [← continuousWithinAt_inter' hmem_w, hS_inter]
        exact hsol₁.continuousOn_y tStar ⟨ht₀_s, WithTop.coe_lt_coe.mpr ht_T₁⟩
      have hev_mem : {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim} ∩ Iio T₁ ∈
          𝓝[{t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim}] tStar :=
        inter_mem_nhdsWithin _ hmem
      have hx_eq : x =ᶠ[𝓝[{t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim}] tStar] x₁ :=
        Filter.eventuallyEq_of_mem hev_mem fun s hs ↦ (hagree hT₁_lim hsol₁ s hs.1.1 hs.2).1
      have hy_eq : y =ᶠ[𝓝[{t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < T_lim}] tStar] y₁ :=
        Filter.eventuallyEq_of_mem hev_mem fun s hs ↦ (hagree hT₁_lim hsol₁ s hs.1.1 hs.2).2
      have hval := hagree hT₁_lim hsol₁ tStar ht₀_s ht_T₁
      exact ⟨hx₁_c.congr_of_eventuallyEq hx_eq hval.1, hy₁_c.congr_of_eventuallyEq hy_eq hval.2⟩
    exact ⟨fun t ht ↦ (hpt t ht).1, fun t ht ↦ (hpt t ht).2⟩
  have hinterior : ∀ tStar : ℝ, t₀ < tStar → (tStar : WithTop ℝ) < T_lim →
      ContDiffAt ℝ 1 x tStar ∧ ContDiffAt ℝ 1 y tStar ∧
      ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
        ((x tStar).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
        dirichletH10ToL2L l (deriv x tStar) =
          a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) +
            dirichletH10ToL2L l (f₁ tStar (x tStar) (y tStar)) ∧
        deriv y tStar = c ^ 2 * y tStar + f₂ tStar (x tStar) (y tStar) := by
    intro tStar ht₀_s ht_lim
    let T₁ : ℝ := pickUpper T_lim tStar
    have ht_T₁ : tStar < T₁ := lt_pickUpper ht_lim
    have hT₁_lim : (T₁ : WithTop ℝ) < T_lim := pickUpper_lt ht_lim
    obtain ⟨x₁, y₁, hsol₁⟩ := hsub T₁ (ht₀_s.trans ht_T₁) hT₁_lim
    have hIoo_eq : {t : ℝ | t₀ < t ∧ (t : WithTop ℝ) < (T₁ : WithTop ℝ)} = Ioo t₀ T₁ := by
      ext s; simp [mem_Ioo]
    have hmem : Ioo t₀ T₁ ∈ 𝓝 tStar := Ioo_mem_nhds ht₀_s ht_T₁
    have hx_ev : x =ᶠ[𝓝 tStar] x₁ :=
      Filter.eventuallyEq_of_mem hmem fun s hs ↦ (hagree hT₁_lim hsol₁ s hs.1.le hs.2).1
    have hy_ev : y =ᶠ[𝓝 tStar] y₁ :=
      Filter.eventuallyEq_of_mem hmem fun s hs ↦ (hagree hT₁_lim hsol₁ s hs.1.le hs.2).2
    have hx_cd : ContDiffAt ℝ 1 x tStar := by
      have hc := hsol₁.contDiffOn_x
      rw [hIoo_eq] at hc
      exact (hc.contDiffAt hmem).congr_of_eventuallyEq hx_ev
    have hy_cd : ContDiffAt ℝ 1 y tStar := by
      have hc := hsol₁.contDiffOn_y
      rw [hIoo_eq] at hc
      exact (hc.contDiffAt hmem).congr_of_eventuallyEq hy_ev
    obtain ⟨w, hw_low, hw_pde, hw_ode⟩ :=
      hsol₁.evolution_at ht₀_s (WithTop.coe_lt_coe.mpr ht_T₁)
    have hval := hagree hT₁_lim hsol₁ tStar ht₀_s.le ht_T₁
    refine ⟨hx_cd, hy_cd, w, ?_, ?_, ?_⟩
    · rw [hval.1]; exact hw_low
    · rw [hx_ev.deriv_eq, hval.1, hval.2]; exact hw_pde
    · rw [hy_ev.deriv_eq, hval.1, hval.2]; exact hw_ode
  refine ⟨x, y, (isClassicalCoupledParabolicODESol_iff ..).mpr
    ⟨ht₀_lim, hx_init, hy_init, hcont_xy.1,
      fun t ht ↦ (hinterior t ht.1 ht.2).1.contDiffWithinAt, hcont_xy.2,
      fun t ht ↦ (hinterior t ht.1 ht.2).2.1.contDiffWithinAt,
      fun t ht₀ htT ↦ (hinterior t ht₀ htT).2.2⟩⟩

/-! ### 2. Henry Local and Global Well-Posedness Theorems -/

/-- **Henry local well-posedness and $H_0^1$-regularity** for the coupled parabolic--ODE system
$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y)$, $\dot{y} = c^2 y + f_2(t, x, y)$ on
$(0, l)$ ($l > 0$, $a \neq 0$, $c \in \mathbb{R}$) under local Hölder-in-time and local
Lipschitz-in-state forcing on $[t_0, \infty)$:
(a) local classical existence on $[t_0, T)$ for some $T > t_0$, and
(b) uniqueness on overlapping intervals $[t_0, T_1) \cap [t_0, T_2)$.
(D.~Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981,
Definition~3.3.1, Theorem~3.3.3 ($\alpha = 0$ after $u = A_0^{1/2} x$), and Theorem~3.5.2.) -/
theorem henry_local_wellposedness_coupledParabolicODE
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂) :
    (∀ (x₀ : DirichletH10Space l) (y₀ : ℝ),
      ∃ T : ℝ, t₀ < T ∧
        ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
          IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y) ∧
    (∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T₁ T₂ : WithTop ℝ)
        (x₁ x₂ : ℝ → DirichletH10Space l) (y₁ y₂ : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l a c t₀ T₁ f₁ f₂ x₀ y₀ x₁ y₁ →
      IsClassicalCoupledParabolicODESol l a c t₀ T₂ f₁ f₂ x₀ y₀ x₂ y₂ →
      ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ →
        x₁ t = x₂ t ∧ y₁ t = y₂ t) := by
  refine ⟨fun x₀ y₀ ↦ ?_, fun _ _ _ _ _ _ _ _ h₁ h₂ _ ht₀ ht₁ ht₂ ↦
    classical_uniqueness_coupledParabolicODE hl hf_reg h₁ h₂ ht₀ ht₁ ht₂⟩
  obtain ⟨T, hT, x, y, hmild⟩ := local_mild_existence (c := c) hl hf_reg x₀ y₀
  exact ⟨T, hT, x, y, isMild_implies_isClassical hl ha hf_reg hmild⟩

/-- **Local classical existence** for coupled parabolic--ODE systems under local
Hölder-in-time and local Lipschitz-in-state forcing on `[t₀, ∞)`. -/
theorem henry_local_existence_coupledParabolicODE
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    ∃ T : ℝ, t₀ < T ∧
      ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y :=
  (henry_local_wellposedness_coupledParabolicODE (c := c) hl ha hf_reg).1 x₀ y₀

/-- **Uniqueness on overlapping intervals** for classical solutions of coupled parabolic--ODE
systems under local Hölder-in-time and local Lipschitz-in-state forcing on `[t₀, ∞)`. -/
theorem henry_local_uniqueness_coupledParabolicODE
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    {x₀ : DirichletH10Space l} {y₀ : ℝ} {T₁ T₂ : WithTop ℝ}
    {x₁ x₂ : ℝ → DirichletH10Space l} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsClassicalCoupledParabolicODESol l a c t₀ T₁ f₁ f₂ x₀ y₀ x₁ y₁)
    (h₂ : IsClassicalCoupledParabolicODESol l a c t₀ T₂ f₁ f₂ x₀ y₀ x₂ y₂)
    {t : ℝ} (ht₀ : t₀ ≤ t) (ht₁ : (t : WithTop ℝ) < T₁) (ht₂ : (t : WithTop ℝ) < T₂) :
    x₁ t = x₂ t ∧ y₁ t = y₂ t :=
  (henry_local_wellposedness_coupledParabolicODE (c := c) hl ha hf_reg).2
    x₀ y₀ T₁ T₂ x₁ x₂ y₁ y₂ h₁ h₂ t ht₀ ht₁ ht₂

/-- **Henry global well-posedness under boundedness and linear growth** along finite-interval
solutions: for $l > 0$, $a \neq 0$, $c \in \mathbb{R}$, $t_0 \in \mathbb{R}$, and
$(x_0, y_0) \in H_0^1(0, l) \times \mathbb{R}$, if $(f_1, f_2)$ is locally Hölder-in-time and
locally Lipschitz-in-state on $[t_0, \infty)$, bounded on bounded sets on $[t_0, \infty)$, and
satisfies linear growth $\|f_1(t, x, y)\|_{H_0^1} + |f_2(t, x, y)| \le C(1 + \|x\| + |y|)$
along every finite-interval classical solution on $[t_0, T)$ from $(x_0, y_0)$, then there exists
a global classical solution $(x, y)$ on $[t_0, \infty)$.
(D.~Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981,
Theorem~3.3.4, §3.3 Exercise~1, and Theorem~3.5.2.) -/
theorem henry_global_wellposedness_coupledParabolicODE
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hf_growth : ∀ T : ℝ, t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|)) :
    ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x y := by
  let S : Set ℝ := {T : ℝ | t₀ < T ∧ ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
    IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y}
  have hS_ne : S.Nonempty := by
    obtain ⟨T, hT, x, y, hsol⟩ := henry_local_existence_coupledParabolicODE (c := c) hl ha hf_reg
      x₀ y₀
    exact ⟨T, hT, x, y, hsol⟩
  by_cases hbdd : BddAbove S
  · exfalso
    let TStar : ℝ := sSup S
    have ht₀_TStar : t₀ < TStar := by
      obtain ⟨T₀, hT₀⟩ := hS_ne
      exact hT₀.1.trans_le (le_csSup hbdd hT₀)
    have hsub_TStar : ∀ T₁ : ℝ, t₀ < T₁ → (T₁ : WithTop ℝ) < (TStar : WithTop ℝ) →
        ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
          IsClassicalCoupledParabolicODESol l a c t₀ (T₁ : WithTop ℝ) f₁ f₂ x₀ y₀ x y := by
      intro T₁ hT₁ hT₁_lt
      obtain ⟨T₂, hT₂_mem, hT₁₂⟩ := exists_lt_of_lt_csSup hS_ne (WithTop.coe_lt_coe.mp hT₁_lt)
      obtain ⟨_, x₂, y₂, hsol₂⟩ := hT₂_mem
      exact ⟨x₂, y₂, hsol₂.mono (WithTop.coe_lt_coe.mpr hT₁) (WithTop.coe_le_coe.mpr hT₁₂.le)⟩
    obtain ⟨x, y, hsol⟩ := exists_classical_of_forall_lt hl (WithTop.coe_lt_coe.mpr ht₀_TStar)
      hf_reg hsub_TStar
    obtain ⟨C, hC, hlin⟩ := hf_growth TStar ht₀_TStar x y hsol
    obtain ⟨R, _, hR, _, hR_bd⟩ :=
      apriori_bound_of_linear_growth_coupledParabolicODE hl ht₀_TStar hsol hC hlin
    obtain ⟨M, hM, hMbd⟩ := (isBoundedOnBoundedCoupledOn_iff ..).mp hf_bdd t₀ TStar R hR
    have hf_M : ∀ s ∈ Ico t₀ TStar, ‖f₁ s (x s) (y s)‖ + |f₂ s (x s) (y s)| ≤ M := by
      intro s hs
      have hbd_s := hR_bd s hs.1 hs.2
      exact hMbd s ⟨hs.1, hs.1, hs.2.le⟩ (x s) hbd_s.1 (y s) hbd_s.2.1
    have hmild : IsMildCoupledParabolicODESol hl a c t₀ (TStar : WithTop ℝ) f₁ f₂ x₀ y₀ x y :=
      isClassical_implies_isMild hl hf_reg hsol
    have hIco_eq : {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (TStar : WithTop ℝ)} = Ico t₀ TStar := by
      ext s; simp [mem_Ico]
    have hx_cont : ContinuousOn x (Ico t₀ TStar) := hIco_eq ▸ hsol.continuousOn_x
    have hy_cont : ContinuousOn y (Ico t₀ TStar) := hIco_eq ▸ hsol.continuousOn_y
    obtain ⟨hg₁_cont, _⟩ := continuousOn_forcing_of_isLocHolderLocLipCoupledOn
      (S := Ico t₀ TStar) hf_reg (fun _ hs ↦ hs.1) hx_cont hy_cont
    obtain ⟨xStar, hx_du_lim⟩ :=
      tendsto_dirichletDuhamel_left hl a t₀ TStar ht₀_TStar x₀ hg₁_cont hM
      (fun s hs ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hf_M s hs))
    have hx_lim : Tendsto x (𝓝[<] TStar) (𝓝 xStar) := by
      have hm_eq := ((isMildCoupledParabolicODESol_iff ..).mp hmild).2.2.2
      have hev : dirichletDuhamel hl a t₀ x₀ (fun s ↦ f₁ s (x s) (y s)) =ᶠ[𝓝[<] TStar] x :=
        Filter.eventuallyEq_of_mem (Ico_mem_nhdsLT ht₀_TStar) fun s hs ↦
          (hm_eq s hs.1 (WithTop.coe_lt_coe.mpr hs.2)).1.symm
      exact hx_du_lim.congr' hev
    obtain ⟨yStar, hy_lim⟩ := tendsto_y_of_bounded_coupledParabolicODE ht₀_TStar hsol
      (R := R) (M := M) (fun t ht₀ htT ↦
        ⟨(hR_bd t ht₀ htT).2.1,
          (le_add_of_nonneg_left (norm_nonneg _)).trans (hf_M t ⟨ht₀, htT⟩)⟩)
    have hf_reg_TStar : IsLocHolderLocLipCoupledOn l (Set.Ici TStar) f₁ f₂ :=
      hf_reg.mono (Set.Ici_subset_Ici.mpr ht₀_TStar.le)
    obtain ⟨T₂, hT₂, x₂, y₂, hmild₂⟩ := local_mild_existence (c := c) hl hf_reg_TStar xStar yStar
    have hmild_ext := mild_concat hl ht₀_TStar hT₂ hf_reg hmild hx_lim hy_lim hmild₂
    have hsol_ext := isMild_implies_isClassical hl ha hf_reg hmild_ext
    have hT₂_mem : T₂ ∈ S := ⟨ht₀_TStar.trans hT₂, _, _, hsol_ext⟩
    exact not_lt_of_ge (le_csSup hbdd hT₂_mem) hT₂
  · refine exists_classical_of_forall_lt hl (WithTop.coe_lt_top t₀) hf_reg fun T₁ hT₁ _ ↦ ?_
    have hnot_ub : ¬ T₁ ∈ upperBounds S := fun hub ↦ hbdd ⟨T₁, hub⟩
    rw [mem_upperBounds] at hnot_ub
    push Not at hnot_ub
    obtain ⟨T₂, hT₂_mem, hT₁₂⟩ := hnot_ub
    obtain ⟨_, x₂, y₂, hsol₂⟩ := hT₂_mem
    exact ⟨x₂, y₂, hsol₂.mono (WithTop.coe_lt_coe.mpr hT₁) (WithTop.coe_le_coe.mpr hT₁₂.le)⟩

/-- **Global classical existence and uniqueness on `[t₀, ∞)`**: any two global classical
solutions from the same initial datum `(x₀, y₀)` agree on `[t₀, ∞)`. -/
theorem henry_global_wellposedness_unique_coupledParabolicODE
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hf_growth : ∀ T : ℝ, t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|)) :
    ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x y ∧
      ∀ (x' : ℝ → DirichletH10Space l) (y' : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x' y' →
        ∀ t : ℝ, t₀ ≤ t → x' t = x t ∧ y' t = y t := by
  obtain ⟨x, y, hsol⟩ :=
    henry_global_wellposedness_coupledParabolicODE hl ha x₀ y₀ hf_reg hf_bdd hf_growth
  refine ⟨x, y, hsol, fun x' y' hsol' t ht₀ ↦ ?_⟩
  exact henry_local_uniqueness_coupledParabolicODE hl ha hf_reg hsol' hsol ht₀
    (WithTop.coe_lt_top t) (WithTop.coe_lt_top t)

/-! ### 3. Single-Datum Criteria and Forward-Complete Evolution Cocycle -/

/-- **A priori `H₀¹ × ℝ` boundedness criterion**: if `(f₁, f₂)` is locally Hölder--Lipschitz and
bounded on bounded sets on `[t₀, ∞)`, and every finite-interval classical solution from `(x₀, y₀)`
remains uniformly bounded in `H₀¹(0, l) × ℝ`, then a unique global classical solution exists on
`[t₀, ∞)`. -/
theorem global_wellposedness_of_apriori_bound
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (x₀ : DirichletH10Space l) (y₀ : ℝ)
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hbound : ∀ T : ℝ, t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, t₀ ≤ t → t < T → ‖x t‖ ≤ R ∧ |y t| ≤ R) :
    ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x y ∧
      ∀ (x' : ℝ → DirichletH10Space l) (y' : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x' y' →
        ∀ t : ℝ, t₀ ≤ t → x' t = x t ∧ y' t = y t := by
  refine henry_global_wellposedness_unique_coupledParabolicODE hl ha x₀ y₀ hf_reg hf_bdd ?_
  intro T hT x y hsol
  obtain ⟨R, hR, hxy⟩ := hbound T hT x y hsol
  rw [isBoundedOnBoundedCoupledOn_iff] at hf_bdd
  obtain ⟨M, hM, hMbd⟩ := hf_bdd t₀ T R hR
  refine ⟨M, hM, fun t ht₀ htT ↦ ?_⟩
  have h1 := hMbd t ⟨ht₀, ht₀, htT.le⟩ (x t) (hxy t ht₀ htT).1 (y t) (hxy t ht₀ htT).2
  have hge : 1 ≤ 1 + ‖x t‖ + |y t| := by
    have hx := norm_nonneg (x t)
    have hy := abs_nonneg (y t)
    linarith
  exact h1.trans (le_mul_of_one_le_right hM hge)

/-- **Global linear-growth criterion**: if `(f₁, f₂)` is locally Hölder--Lipschitz on `[t₀, ∞)`
and satisfies a linear growth bound on every compact `[t₀, T]`, then every initial datum
`(x₀, y₀)` admits a unique global classical solution on `[t₀, ∞)`. -/
theorem global_wellposedness_of_linear_growth
    {l a c t₀ : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l (Set.Ici t₀) f₁ f₂)
    (hf_lin : ∀ T : ℝ, t₀ < T →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ Set.Icc t₀ T, ∀ (u : DirichletH10Space l) (r : ℝ),
          ‖f₁ t u r‖ + |f₂ t u r| ≤ C * (1 + ‖u‖ + |r|))
    (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    ∃ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x y ∧
      ∀ (x' : ℝ → DirichletH10Space l) (y' : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀ x' y' →
        ∀ t : ℝ, t₀ ≤ t → x' t = x t ∧ y' t = y t := by
  have hf_bdd : IsBoundedOnBoundedCoupledOn l (Set.Ici t₀) f₁ f₂ := by
    rw [isBoundedOnBoundedCoupledOn_iff]
    intro T₁ T₂ R hR
    obtain ⟨C, hC, hCbd⟩ :=
      hf_lin (max (t₀ + 1) T₂) (lt_of_lt_of_le (lt_add_one t₀) (le_max_left (t₀ + 1) T₂))
    refine ⟨C * (1 + 2 * R), by positivity, fun t ⟨ht₀, _, htT₂⟩ u hu r hr ↦ ?_⟩
    have htmax : t ∈ Set.Icc t₀ (max (t₀ + 1) T₂) := ⟨ht₀, htT₂.trans (le_max_right _ _)⟩
    have h1 := hCbd t htmax u r
    have hlin : 1 + ‖u‖ + |r| ≤ 1 + 2 * R := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlin hC)
  refine henry_global_wellposedness_unique_coupledParabolicODE hl ha x₀ y₀ hf_reg hf_bdd ?_
  intro T hT x y _
  obtain ⟨C, hC, hCbd⟩ := hf_lin T hT
  exact ⟨C, hC, fun t ht₀ htT ↦ hCbd t ⟨ht₀, htT.le⟩ (x t) (y t)⟩

/-- **Forward-complete global evolution cocycle** `(t, t₀, x₀, y₀) ↦ Φ(t; t₀, x₀, y₀)`
in `H₀¹(0, l) × ℝ` associated to a globally well-posed coupled parabolic--ODE system on `ℝ`. -/
def coupledParabolicODEFlow
    {l a c : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂)
    (hf_growth : ∀ t₀ : ℝ, ∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T : ℝ), t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|))
    (t t₀ : ℝ) (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    DirichletH10Space l × ℝ :=
  let h := henry_global_wellposedness_coupledParabolicODE (c := c) hl ha x₀ y₀
    (hf_reg.mono (Set.subset_univ _)) (hf_bdd.mono (Set.subset_univ _)) (hf_growth t₀ x₀ y₀)
  (h.choose t, h.choose_spec.choose t)

/-- For every `(t₀, x₀, y₀)`, `t ↦ coupledParabolicODEFlow ... t t₀ x₀ y₀` is a global classical
solution on `[t₀, ∞)` with initial datum `(x₀, y₀)`. -/
theorem coupledParabolicODEFlow_isSol
    {l a c : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂)
    (hf_growth : ∀ t₀ : ℝ, ∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T : ℝ), t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|))
    (t₀ : ℝ) (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    IsClassicalCoupledParabolicODESol l a c t₀ ⊤ f₁ f₂ x₀ y₀
      (fun t ↦ (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t t₀ x₀ y₀).1)
      (fun t ↦ (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t t₀ x₀ y₀).2) := by
  let h := henry_global_wellposedness_coupledParabolicODE (c := c) hl ha x₀ y₀
    (hf_reg.mono (Set.subset_univ _)) (hf_bdd.mono (Set.subset_univ _)) (hf_growth t₀ x₀ y₀)
  exact h.choose_spec.choose_spec

/-- Initial condition `Φ(t₀; t₀, x₀, y₀) = (x₀, y₀)`. -/
theorem coupledParabolicODEFlow_init
    {l a c : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂)
    (hf_growth : ∀ t₀ : ℝ, ∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T : ℝ), t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|))
    (t₀ : ℝ) (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t₀ t₀ x₀ y₀ = (x₀, y₀) := by
  have hsol := coupledParabolicODEFlow_isSol hl ha hf_reg hf_bdd hf_growth t₀ x₀ y₀
  exact Prod.ext hsol.init_x hsol.init_y

/-- Any classical solution on `[t₀, T)` agrees with `coupledParabolicODEFlow` on `[t₀, T)`. -/
theorem coupledParabolicODEFlow_eq_of_isSol
    {l a c : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂)
    (hf_growth : ∀ t₀ : ℝ, ∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T : ℝ), t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|))
    {t₀ : ℝ} {T : WithTop ℝ} {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l a c t₀ T f₁ f₂ x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ ≤ t) (htT : (t : WithTop ℝ) < T) :
    (x t, y t) = coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t t₀ x₀ y₀ := by
  have hflow := coupledParabolicODEFlow_isSol hl ha hf_reg hf_bdd hf_growth t₀ x₀ y₀
  have hu := henry_local_uniqueness_coupledParabolicODE hl ha
    (hf_reg.mono (Set.subset_univ _)) hsol hflow ht₀ htT (WithTop.coe_lt_top t)
  exact Prod.ext hu.1 hu.2

/-- **Cocycle property**: `Φ(t; t₁, Φ(t₁; t₀, x₀, y₀)) = Φ(t; t₀, x₀, y₀)` for `t₀ ≤ t₁ ≤ t`. -/
theorem coupledParabolicODEFlow_cocycle
    {l a c : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l}
    {f₂ : ℝ → DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂)
    (hf_bdd : IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂)
    (hf_growth : ∀ t₀ : ℝ, ∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T : ℝ), t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ) f₁ f₂ x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|))
    {t₀ t₁ t : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁t : t₁ ≤ t)
    (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t t₁
        (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t₁ t₀ x₀ y₀).1
        (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t₁ t₀ x₀ y₀).2 =
      coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t t₀ x₀ y₀ := by
  have hflow := coupledParabolicODEFlow_isSol hl ha hf_reg hf_bdd hf_growth t₀ x₀ y₀
  have hrestart := hflow.restart ht₀₁ (WithTop.coe_lt_top t₁)
  exact (coupledParabolicODEFlow_eq_of_isSol hl ha hf_reg hf_bdd hf_growth
    hrestart ht₁t (WithTop.coe_lt_top t)).symm

/-- **Autonomous semigroup invariance**: when `(f₁, f₂)` does not depend on `t`,
`Φ(t + τ; t₀ + τ, x₀, y₀) = Φ(t; t₀, x₀, y₀)` for all `τ ∈ ℝ` and `t ≥ t₀`. -/
theorem coupledParabolicODEFlow_autonomous_shift
    {l a c : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    {g₁ : DirichletH10Space l → ℝ → DirichletH10Space l}
    {g₂ : DirichletH10Space l → ℝ → ℝ}
    (hf_reg : IsLocHolderLocLipCoupledOn l Set.univ (fun _ ↦ g₁) (fun _ ↦ g₂))
    (hf_bdd : IsBoundedOnBoundedCoupledOn l Set.univ (fun _ ↦ g₁) (fun _ ↦ g₂))
    (hf_growth : ∀ t₀ : ℝ, ∀ (x₀ : DirichletH10Space l) (y₀ : ℝ) (T : ℝ), t₀ < T →
      ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
        IsClassicalCoupledParabolicODESol l a c t₀ (T : WithTop ℝ)
          (fun _ ↦ g₁) (fun _ ↦ g₂) x₀ y₀ x y →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ t : ℝ, t₀ ≤ t → t < T →
            ‖g₁ (x t) (y t)‖ + |g₂ (x t) (y t)| ≤ C * (1 + ‖x t‖ + |y t|))
    (τ t₀ t : ℝ) (ht : t₀ ≤ t) (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth (t + τ) (t₀ + τ) x₀ y₀ =
      coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth t t₀ x₀ y₀ := by
  have hflow_shift := coupledParabolicODEFlow_isSol hl ha hf_reg hf_bdd hf_growth (t₀ + τ) x₀ y₀
  have hsol_orig :
      IsClassicalCoupledParabolicODESol l a c t₀ ⊤ (fun _ ↦ g₁) (fun _ ↦ g₂) x₀ y₀
        (fun s ↦ (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth (s + τ) (t₀ + τ) x₀ y₀).1)
        (fun s ↦ (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth
          (s + τ) (t₀ + τ) x₀ y₀).2) := by
    have hiff := isClassicalCoupledParabolicODESol_shift_iff l a c (t₀ + τ) τ ⊤
      (fun _ ↦ g₁) (fun _ ↦ g₂) x₀ y₀
      (fun s ↦ (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth s (t₀ + τ) x₀ y₀).1)
      (fun s ↦ (coupledParabolicODEFlow hl ha hf_reg hf_bdd hf_growth s (t₀ + τ) x₀ y₀).2)
    have h1 := hiff.mpr hflow_shift
    rw [add_sub_cancel_right, WithTop.map_top] at h1
    exact h1
  exact coupledParabolicODEFlow_eq_of_isSol hl ha hf_reg hf_bdd hf_growth
    hsol_orig ht (WithTop.coe_lt_top t)

end SemilinearParabolicODE

end
