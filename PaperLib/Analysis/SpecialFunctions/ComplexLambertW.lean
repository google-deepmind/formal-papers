module

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Indexed Complex Branches of the Lambert $W$ Function

This module defines the Corless--Gonnet--Hare--Jeffrey--Knuth branch domains
`Complex.lambertWBranchDomain` ($D_z$, $z \in \mathbb{Z}$) and the indexed complex branches
`Complex.lambertW` ($W_z \colon \mathbb{C} \to \mathbb{C}$) of the Lambert $W$ function via
counter-clockwise branch numbering with `Complex.arg w ∈ (-π, π]`. Using a purely one-dimensional
calculus analysis of the polar radial profile along the rays $\mathrm{Im}(w) + \arg w = \theta$, we
prove that the branch domains cover $\mathbb{C}$, that $w \mapsto w e^w$ maps $D_0$ bijectively onto
$\mathbb{C}$ and maps $D_z \setminus \{0\}$ bijectively onto $\mathbb{C} \setminus \{0\}$ for every
$z \in \mathbb{Z}$, and establish the complete inverse-function API, special values, compatibility
with `Real.lambertW` ($W_0$) and `Real.lambertWNeg` ($W_{-1}$), conjugation symmetries, and concrete
complex witnesses.

## Main declarations

* `Complex.lambertWBranchDomain`, `Complex.lambertWBranchDomain_def`,
  `Complex.mem_lambertWBranchDomain_zero_iff`, `Complex.mem_lambertWBranchDomain_neg_one_iff`,
  `Complex.mem_lambertWBranchDomain_of_ne_iff`,
  `Complex.mem_lambertWBranchDomain_of_im_ne_zero_iff`: branch domains $D_z \subseteq \mathbb{C}$
  and membership characterizations.
* `Complex.exists_mem_lambertWBranchDomain`, `Complex.iUnion_lambertWBranchDomain`: exhaustive
  covering $\bigcup_{z \in \mathbb{Z}} D_z = \mathbb{C}$.
* `Complex.injOn_mul_exp_lambertWBranchDomain`,
  `Complex.surjOn_mul_exp_lambertWBranchDomain_zero`,
  `Complex.surjOn_mul_exp_lambertWBranchDomain`,
  `Complex.bijOn_mul_exp_lambertWBranchDomain_zero`,
  `Complex.bijOn_mul_exp_lambertWBranchDomain_of_ne`: injectivity, surjectivity, and branch
  bijections of $w \mapsto w e^w$ on $D_z$.
* `Complex.lambertW`, `Complex.lambertW_def`, `Complex.lambertW_mem_branchDomain`,
  `Complex.lambertW_mul_exp`, `Complex.lambertW_mul_exp_of_ne_zero`,
  `Complex.lambertW_zero_mul_exp`, `Complex.lambertW_mul_exp_self`, `Complex.lambertW_eq_iff`,
  `Complex.mul_exp_eq_iff_exists_lambertW`, `Complex.lambertW_ne_zero`: the $z$-th branch $W_z$,
  its left/right inverse laws, branch-wise characterization, and complete complex root
  parameterization.
* `Complex.lambertW_zero_zero`, `Complex.lambertW_zero_exp_one`,
  `Complex.lambertW_zero_neg_exp_neg_one`, `Complex.lambertW_neg_one_neg_exp_neg_one`,
  `Complex.lambertW_zero_ofReal`, `Complex.lambertW_neg_one_ofReal`,
  `Complex.lambertW_conj_of_im_ne_zero`, `Complex.lambertW_neg_one_ofReal_of_lt`: special values,
  compatibility with `Real.lambertW` and `Real.lambertWNeg`, and conjugation symmetry off and along
  the branch cut.
* `Complex.mem_lambertWBranchDomain_zero_one_sub_I`, `Complex.lambertW_zero_one_sub_I`,
  `Complex.lambertW_one_exp_one_im_pos`, `Complex.lambertW_one_exp_one_ne_one`: concrete witnesses
  at $w = 1 - i$ and $u = e$.

## References

* Douglas R. Anderson, *Equilibrium stability for a continuous time scale with discrete uniform
  gaps*, arXiv:2606.02635 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-! ### Branch domains and exhaustive covering of `ℂ` -/

/-- The Corless--Gonnet--Hare--Jeffrey--Knuth branch domain $D_z \subseteq \mathbb{C}$
($z \in \mathbb{Z}$) for the $z$-th branch of the Lambert $W$ function, indexed counter-clockwise
with `Complex.arg w ∈ (-π, π]`. -/
def lambertWBranchDomain (z : ℤ) : Set ℂ :=
  if z = 0 then
    {w : ℂ | (w.im = 0 ∧ -1 ≤ w.re) ∨
      (w.im ≠ 0 ∧ -Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ Real.pi)}
  else if z = -1 then
    {w : ℂ | (w.im = 0 ∧ w.re ≤ -1) ∨
      (w.im ≠ 0 ∧ -3 * Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ -Real.pi)}
  else
    {w : ℂ | w.im ≠ 0 ∧
      (2 * (z : ℝ) - 1) * Real.pi < w.im + w.arg ∧
      w.im + w.arg ≤ (2 * (z : ℝ) + 1) * Real.pi}

/-- Definitional unfolding of `Complex.lambertWBranchDomain`. -/
theorem lambertWBranchDomain_def (z : ℤ) :
    lambertWBranchDomain z =
      if z = 0 then
        {w : ℂ | (w.im = 0 ∧ -1 ≤ w.re) ∨
          (w.im ≠ 0 ∧ -Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ Real.pi)}
      else if z = -1 then
        {w : ℂ | (w.im = 0 ∧ w.re ≤ -1) ∨
          (w.im ≠ 0 ∧ -3 * Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ -Real.pi)}
      else
        {w : ℂ | w.im ≠ 0 ∧
          (2 * (z : ℝ) - 1) * Real.pi < w.im + w.arg ∧
          w.im + w.arg ≤ (2 * (z : ℝ) + 1) * Real.pi} := by
  rfl

/-- Membership characterization for the principal branch domain $D_0$. -/
@[simp, grind =]
theorem mem_lambertWBranchDomain_zero_iff {w : ℂ} :
    w ∈ lambertWBranchDomain 0 ↔
      (w.im = 0 ∧ -1 ≤ w.re) ∨
        (w.im ≠ 0 ∧ -Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ Real.pi) := by
  simp [lambertWBranchDomain]

/-- Membership characterization for the lower branch domain $D_{-1}$. -/
@[simp, grind =]
theorem mem_lambertWBranchDomain_neg_one_iff {w : ℂ} :
    w ∈ lambertWBranchDomain (-1) ↔
      (w.im = 0 ∧ w.re ≤ -1) ∨
        (w.im ≠ 0 ∧ -3 * Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ -Real.pi) := by
  simp [lambertWBranchDomain]

/-- Membership characterization for non-real-axis branch domains $D_z$ ($z \notin \{0, -1\}$). -/
theorem mem_lambertWBranchDomain_of_ne_iff {z : ℤ} (hz₀ : z ≠ 0) (hz₁ : z ≠ -1) {w : ℂ} :
    w ∈ lambertWBranchDomain z ↔
      w.im ≠ 0 ∧
        (2 * (z : ℝ) - 1) * Real.pi < w.im + w.arg ∧
        w.im + w.arg ≤ (2 * (z : ℝ) + 1) * Real.pi := by
  simp [lambertWBranchDomain, hz₀, hz₁]

/-- Uniform membership characterization for non-real points across all branches $z \in \mathbb{Z}$:
when $\mathrm{Im}(w) \neq 0$, $w \in D_z$ if and only if
$(2z - 1)\pi < \mathrm{Im}(w) + \arg w \le (2z + 1)\pi$. -/
theorem mem_lambertWBranchDomain_of_im_ne_zero_iff {z : ℤ} {w : ℂ} (hw : w.im ≠ 0) :
    w ∈ lambertWBranchDomain z ↔
      (2 * (z : ℝ) - 1) * Real.pi < w.im + w.arg ∧
      w.im + w.arg ≤ (2 * (z : ℝ) + 1) * Real.pi := by
  by_cases hz₀ : z = 0
  · subst hz₀
    simp [hw]
  · by_cases hz₁ : z = -1
    · subst hz₁
      rw [mem_lambertWBranchDomain_neg_one_iff]
      push_cast
      constructor
      · rintro (⟨h0, _⟩ | ⟨_, hlo, hhi⟩)
        · exact absurd h0 hw
        · exact ⟨by linarith, by linarith⟩
      · rintro ⟨hlo, hhi⟩
        exact Or.inr ⟨hw, by linarith, by linarith⟩
    · simp [mem_lambertWBranchDomain_of_ne_iff hz₀ hz₁, hw]

private lemma zero_mem_lambertWBranchDomain_iff {z : ℤ} :
    (0 : ℂ) ∈ lambertWBranchDomain z ↔ z = 0 := by
  by_cases hz₀ : z = 0
  · subst hz₀
    simp
  · refine iff_of_false ?_ hz₀
    by_cases hz₁ : z = -1
    · subst hz₁
      simp
    · simp [mem_lambertWBranchDomain_of_ne_iff hz₀ hz₁]

/-- Every complex number belongs to at least one Lambert $W$ branch domain $D_z$. -/
theorem exists_mem_lambertWBranchDomain (w : ℂ) : ∃ z : ℤ, w ∈ lambertWBranchDomain z := by
  by_cases him : w.im = 0
  · rcases le_total (-1) w.re with hre | hre
    · exact ⟨0, mem_lambertWBranchDomain_zero_iff.mpr (Or.inl ⟨him, hre⟩)⟩
    · exact ⟨-1, mem_lambertWBranchDomain_neg_one_iff.mpr (Or.inl ⟨him, hre⟩)⟩
  · set θ : ℝ := w.im + w.arg
    set t : ℝ := θ / (2 * Real.pi) - 1 / 2
    let z : ℤ := ⌈t⌉
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hle : t ≤ (z : ℝ) := Int.le_ceil t
    have hlt : (z : ℝ) < t + 1 := Int.ceil_lt_add_one t
    refine ⟨z, (mem_lambertWBranchDomain_of_im_ne_zero_iff him).mpr ⟨?_, ?_⟩⟩
    · have h1 : (z : ℝ) - 1 / 2 < θ / (2 * Real.pi) := by
        dsimp [t] at hlt
        linarith
      have h2 : ((z : ℝ) - 1 / 2) * (2 * Real.pi) < θ := (lt_div_iff₀ hpi).mp h1
      linarith
    · have h1 : θ / (2 * Real.pi) ≤ (z : ℝ) + 1 / 2 := by
        dsimp [t] at hle
        linarith
      have h2 : θ ≤ ((z : ℝ) + 1 / 2) * (2 * Real.pi) := (div_le_iff₀ hpi).mp h1
      linarith

/-- The Lambert $W$ branch domains cover the entire complex plane:
$\bigcup_{z \in \mathbb{Z}} D_z = \mathbb{C}$. -/
@[simp]
theorem iUnion_lambertWBranchDomain : (⋃ z : ℤ, lambertWBranchDomain z) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun w ↦ Set.mem_iUnion.mpr (exists_mem_lambertWBranchDomain w)

/-! ### Polar decomposition and phase identification for `w * exp w` -/

private lemma mul_exp_eq_polar (w : ℂ) :
    w * exp w =
      ((‖w‖ * Real.exp w.re : ℝ) : ℂ) * exp (((w.im + w.arg : ℝ) : ℂ) * I) := by
  have hw : w = (‖w‖ : ℂ) * exp ((w.arg : ℂ) * I) := (norm_mul_exp_arg_mul_I w).symm
  have hexp : exp w = ((Real.exp w.re : ℝ) : ℂ) * exp ((w.im : ℂ) * I) := by
    conv_lhs => rw [← re_add_im w]
    rw [exp_add, ofReal_exp]
  calc w * exp w
      = ((‖w‖ : ℂ) * exp ((w.arg : ℂ) * I)) * exp w := by
        nth_rw 1 [hw]
    _ = ((‖w‖ : ℂ) * exp ((w.arg : ℂ) * I)) *
          (((Real.exp w.re : ℝ) : ℂ) * exp ((w.im : ℂ) * I)) := by
        rw [hexp]
    _ = ((‖w‖ : ℂ) * ((Real.exp w.re : ℝ) : ℂ)) *
          (exp ((w.im : ℂ) * I) * exp ((w.arg : ℂ) * I)) := by ring
    _ = ((‖w‖ * Real.exp w.re : ℝ) : ℂ) * exp (((w.im + w.arg : ℝ) : ℂ) * I) := by
        rw [← ofReal_mul, ← exp_add]
        congr 2
        push_cast
        ring

private lemma exp_add_two_pi_int_mul_I (α : ℝ) (z : ℤ) :
    exp (((α + 2 * (z : ℝ) * Real.pi : ℝ) : ℂ) * I) = exp ((α : ℂ) * I) := by
  have hshift :
      (((α + 2 * (z : ℝ) * Real.pi : ℝ) : ℂ) * I) =
        (α : ℂ) * I + (z : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    ring
  rw [hshift]
  exact exp_periodic.int_mul z ((α : ℂ) * I)

private lemma arg_mul_exp_mul_I_sub_two_pi_int {r θ : ℝ} (hr : 0 < r) (z : ℤ)
    (hlo : (2 * (z : ℝ) - 1) * Real.pi < θ) (hhi : θ ≤ (2 * (z : ℝ) + 1) * Real.pi) :
    (((r : ℂ) * exp ((θ : ℂ) * I))).arg = θ - 2 * (z : ℝ) * Real.pi := by
  set α : ℝ := θ - 2 * (z : ℝ) * Real.pi
  have hα : α ∈ Ioc (-Real.pi) Real.pi := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hθ : θ = α + 2 * (z : ℝ) * Real.pi := by dsimp [α]; ring
  rw [hθ, exp_add_two_pi_int_mul_I, exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr hα

private lemma im_add_arg_eq_of_mem_branchDomain {z : ℤ} {w : ℂ}
    (hw : w ∈ lambertWBranchDomain z) (him : w.im ≠ 0) :
    w.im + w.arg = (w * exp w).arg + 2 * (z : ℝ) * Real.pi ∧
      ‖w * exp w‖ = ‖w‖ * Real.exp w.re := by
  have hw0 : w ≠ 0 := fun h ↦ him (by simp [h])
  have hr : 0 < ‖w‖ * Real.exp w.re := mul_pos (norm_pos_iff.mpr hw0) (Real.exp_pos w.re)
  obtain ⟨hlo, hhi⟩ := (mem_lambertWBranchDomain_of_im_ne_zero_iff him).mp hw
  have hpol := mul_exp_eq_polar w
  have harg : (w * exp w).arg = (w.im + w.arg) - 2 * (z : ℝ) * Real.pi := by
    rw [hpol]
    exact arg_mul_exp_mul_I_sub_two_pi_int hr z hlo hhi
  refine ⟨by linarith, ?_⟩
  rw [hpol, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    norm_exp_ofReal_mul_I, mul_one]

private lemma arg_pos_and_lt_pi_of_im_pos {w : ℂ} (him : 0 < w.im) :
    0 < w.arg ∧ w.arg < Real.pi := by
  have hnonneg : 0 ≤ w.arg := arg_nonneg_iff.mpr him.le
  have hne : w.arg ≠ 0 := fun h0 ↦ him.ne' (arg_eq_zero_iff.mp h0).2
  exact ⟨ lt_of_le_of_ne' hnonneg hne, arg_lt_pi_iff.mpr (Or.inr him.ne') ⟩

private lemma im_add_arg_pos_of_im_pos {w : ℂ} (him : 0 < w.im) : 0 < w.im + w.arg := by
  linarith [(arg_pos_and_lt_pi_of_im_pos him).1]

private lemma im_add_arg_neg_of_im_neg {w : ℂ} (him : w.im < 0) : w.im + w.arg < 0 := by
  linarith [arg_neg_iff.mpr him]

private lemma im_add_arg_ne_zero_of_im_ne_zero {w : ℂ} (him : w.im ≠ 0) :
    w.im + w.arg ≠ 0 := by
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact (im_add_arg_neg_of_im_neg hneg).ne
  · exact (im_add_arg_pos_of_im_pos hpos).ne'

private lemma im_pos_iff_im_add_arg_pos {w : ℂ} (him : w.im ≠ 0) :
    0 < w.im ↔ 0 < w.im + w.arg := by
  constructor
  · exact im_add_arg_pos_of_im_pos
  · intro hpos
    rcases lt_or_gt_of_ne him with hneg | hpos'
    · linarith [im_add_arg_neg_of_im_neg hneg]
    · exact hpos'

private lemma arg_conj_of_im_ne_zero {w : ℂ} (him : w.im ≠ 0) :
    (starRingEnd ℂ w).arg = -w.arg := by
  rw [arg_conj]
  split_ifs with hpi
  · exact absurd (arg_eq_pi_iff.mp hpi).2 him
  · rfl

private lemma im_add_arg_conj_of_im_ne_zero {w : ℂ} (him : w.im ≠ 0) :
    (starRingEnd ℂ w).im + (starRingEnd ℂ w).arg = -(w.im + w.arg) := by
  rw [conj_im, arg_conj_of_im_ne_zero him]
  ring

/-! ### One-dimensional calculus of the polar radial profile -/

private def radialProfile (θ φ : ℝ) : ℝ :=
  (θ - φ) / Real.sin φ * Real.exp ((θ - φ) * Real.cos φ / Real.sin φ)

private def radialLogProfile (θ φ : ℝ) : ℝ :=
  Real.log ((θ - φ) / Real.sin φ) + (θ - φ) * Real.cos φ / Real.sin φ

private lemma radialProfile_eq_exp_radialLogProfile {θ φ : ℝ}
    (hφ : φ ∈ Ioo 0 (min Real.pi θ)) :
    radialProfile θ φ = Real.exp (radialLogProfile θ φ) := by
  have hφ_pos : 0 < φ := hφ.1
  have hφ_pi : φ < Real.pi := hφ.2.trans_le (min_le_left _ _)
  have hφ_θ : φ < θ := hφ.2.trans_le (min_le_right _ _)
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_pi
  have hdiv : 0 < (θ - φ) / Real.sin φ := div_pos (sub_pos.mpr hφ_θ) hsin
  dsimp [radialProfile, radialLogProfile]
  rw [Real.exp_add, Real.exp_log hdiv]

private lemma hasDerivAt_radialLogProfile {θ φ : ℝ} (hφ : φ ∈ Ioo 0 (min Real.pi θ)) :
    HasDerivAt (radialLogProfile θ)
      (-(Real.sin φ ^ 4 + (Real.sin φ * Real.cos φ + (θ - φ)) ^ 2) /
        ((θ - φ) * Real.sin φ ^ 2)) φ := by
  have hφ_pos : 0 < φ := hφ.1
  have hφ_pi : φ < Real.pi := hφ.2.trans_le (min_le_left _ _)
  have hφ_θ : φ < θ := hφ.2.trans_le (min_le_right _ _)
  have hy : 0 < θ - φ := sub_pos.mpr hφ_θ
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_pi
  have hsub : HasDerivAt (fun t : ℝ ↦ θ - t) (-1) φ := by
    simpa using (hasDerivAt_id' φ).const_sub θ
  have hquot : HasDerivAt (fun t : ℝ ↦ (θ - t) / Real.sin t)
      (((-1) * Real.sin φ - (θ - φ) * Real.cos φ) / Real.sin φ ^ 2) φ :=
    hsub.div (Real.hasDerivAt_sin φ) hs.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((θ - t) / Real.sin t))
      ((((-1) * Real.sin φ - (θ - φ) * Real.cos φ) / Real.sin φ ^ 2) /
        ((θ - φ) / Real.sin φ)) φ :=
    hquot.log (div_pos hy hs).ne'
  have hmul : HasDerivAt (fun t : ℝ ↦ (θ - t) * Real.cos t)
      ((-1) * Real.cos φ + (θ - φ) * (-Real.sin φ)) φ :=
    hsub.mul (Real.hasDerivAt_cos φ)
  have hcot : HasDerivAt (fun t : ℝ ↦ (θ - t) * Real.cos t / Real.sin t)
      ((((-1) * Real.cos φ + (θ - φ) * (-Real.sin φ)) * Real.sin φ -
        (θ - φ) * Real.cos φ * Real.cos φ) / Real.sin φ ^ 2) φ :=
    hmul.div (Real.hasDerivAt_sin φ) hs.ne'
  have hsum : HasDerivAt (radialLogProfile θ)
      ((((-1) * Real.sin φ - (θ - φ) * Real.cos φ) / Real.sin φ ^ 2) /
          ((θ - φ) / Real.sin φ) +
        (((-1) * Real.cos φ + (θ - φ) * (-Real.sin φ)) * Real.sin φ -
          (θ - φ) * Real.cos φ * Real.cos φ) / Real.sin φ ^ 2) φ :=
    hlog.add hcot
  convert hsum using 1
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  field_simp [hy.ne', hs.ne']
  linear_combination (-(Real.sin φ ^ 2) + (θ - φ) ^ 2) * hsc

private lemma continuousOn_radialLogProfile (θ : ℝ) :
    ContinuousOn (radialLogProfile θ) (Ioo 0 (min Real.pi θ)) :=
  fun _ hφ ↦ (hasDerivAt_radialLogProfile hφ).continuousAt.continuousWithinAt

private lemma continuousOn_radialProfile (θ : ℝ) :
    ContinuousOn (radialProfile θ) (Ioo 0 (min Real.pi θ)) := by
  refine (Real.continuous_exp.comp_continuousOn (continuousOn_radialLogProfile θ)).congr ?_
  intro φ hφ
  exact radialProfile_eq_exp_radialLogProfile hφ

private lemma strictAntiOn_radialLogProfile {θ : ℝ} :
    StrictAntiOn (radialLogProfile θ) (Ioo 0 (min Real.pi θ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (min Real.pi θ))
    (continuousOn_radialLogProfile θ) fun φ hφ ↦ ?_
  rw [interior_Ioo] at hφ
  rw [(hasDerivAt_radialLogProfile hφ).deriv]
  have hy : 0 < θ - φ := sub_pos.mpr (hφ.2.trans_le (min_le_right _ _))
  have hs : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans_le (min_le_left _ _))
  have hnum : 0 < Real.sin φ ^ 4 + (Real.sin φ * Real.cos φ + (θ - φ)) ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (by positivity)

private lemma strictAntiOn_radialProfile {θ : ℝ} :
    StrictAntiOn (radialProfile θ) (Ioo 0 (min Real.pi θ)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  rw [radialProfile_eq_exp_radialLogProfile hφ₁, radialProfile_eq_exp_radialLogProfile hφ₂]
  exact Real.exp_lt_exp.mpr (strictAntiOn_radialLogProfile hφ₁ hφ₂ hlt)

private lemma image_Ioo_of_strictAntiOn_tendsto {a b L : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hanti : StrictAntiOn f (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) atTop) (hb : Tendsto f (𝓝[<] b) (𝓝 L)) :
    f '' Ioo a b = Ioi L := by
  ext r
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨φ, ⟨hφa, hφb⟩, rfl⟩
    set m : ℝ := (φ + b) / 2
    have hm_gt : φ < m := by dsimp [m]; linarith
    have hm_lt : m < b := by dsimp [m]; linarith
    have hm_mem : m ∈ Ioo a b := ⟨hφa.trans hm_gt, hm_lt⟩
    have hfm_lt : f m < f φ := hanti ⟨hφa, hφb⟩ hm_mem hm_gt
    have hev : ∀ᶠ ψ in 𝓝[<] b, f ψ ≤ f m := by
      filter_upwards [Ioo_mem_nhdsLT hm_lt] with ψ hψ
      exact (hanti hm_mem ⟨hm_mem.1.trans hψ.1, hψ.2⟩ hψ.1).le
    have hL_le : L ≤ f m := le_of_tendsto hb hev
    exact hL_le.trans_lt hfm_lt
  · intro hr
    have ha_ev : ∀ᶠ φ in 𝓝[>] a, φ ∈ Ioo a b ∧ r < f φ :=
      (eventually_of_mem (Ioo_mem_nhdsGT hab) fun _ h ↦ h).and
        (ha.eventually (eventually_gt_atTop r))
    obtain ⟨φ₁, hφ₁_mem, hφ₁_gt⟩ := ha_ev.exists
    have hb_ev : ∀ᶠ φ in 𝓝[<] b, φ ∈ Ioo φ₁ b ∧ f φ < r :=
      (eventually_of_mem (Ioo_mem_nhdsLT hφ₁_mem.2) fun _ h ↦ h).and
        (hb.eventually (Iio_mem_nhds hr))
    obtain ⟨φ₂, hφ₂_mem, hφ₂_lt⟩ := hb_ev.exists
    have hsub : Icc φ₁ φ₂ ⊆ Ioo a b := fun ψ hψ ↦
      ⟨hφ₁_mem.1.trans_le hψ.1, hψ.2.trans_lt hφ₂_mem.2⟩
    obtain ⟨φ, hφ_icc, hφ_eq⟩ :=
      intermediate_value_Icc' hφ₂_mem.1.le (hcont.mono hsub) ⟨hφ₂_lt.le, hφ₁_gt.le⟩
    exact ⟨φ, hsub hφ_icc, hφ_eq⟩

private lemma tendsto_radialProfile_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (radialProfile θ) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set B : ℝ := max 1 M
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set δ : ℝ := min (min (Real.pi / 3) (θ / 2)) (θ / (4 * B))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with φ hφ
  have hφ_pos : 0 < φ := hφ.1
  have hφ_pi3 : φ < Real.pi / 3 :=
    hφ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hφ_θ2 : φ < θ / 2 :=
    hφ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hφ_B : φ < θ / (4 * B) := hφ.2.trans_le (min_le_right _ _)
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (hφ_pi3.trans (by linarith))
  have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ_pos.le
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy_gt : θ / 2 < θ - φ := by linarith
  have hy_pos : 0 < θ - φ := by linarith
  have hexp_ge : 1 ≤ Real.exp ((θ - φ) * Real.cos φ / Real.sin φ) :=
    Real.one_le_exp (by positivity)
  have hdiv_ge : B ≤ (θ - φ) / Real.sin φ := by
    have h4B : 4 * B * φ < θ := (lt_div_iff₀' (by positivity)).mp hφ_B
    rw [le_div_iff₀ hsin_pos]
    have hBsin : B * Real.sin φ ≤ B * φ := mul_le_mul_of_nonneg_left hsin_le hB.le
    linarith
  calc M ≤ B := le_max_right 1 M
    _ ≤ (θ - φ) / Real.sin φ := hdiv_ge
    _ = (θ - φ) / Real.sin φ * 1 := (mul_one _).symm
    _ ≤ radialProfile θ φ :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)

private lemma tendsto_radialProfile_lt_pi {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi) :
    Tendsto (radialProfile θ) (𝓝[<] θ) (𝓝 0) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hcontAt : ContinuousAt (radialProfile θ) θ := by
    refine ContinuousAt.mul ?_ (Real.continuous_exp.continuousAt.comp ?_)
    · exact (continuousAt_const.sub continuousAt_id).div Real.continuous_sin.continuousAt hsin
    · exact ((continuousAt_const.sub continuousAt_id).mul
        Real.continuous_cos.continuousAt).div Real.continuous_sin.continuousAt hsin
  have hval : radialProfile θ θ = 0 := by simp [radialProfile]
  rw [← hval]
  exact hcontAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_radialProfile_pi :
    Tendsto (radialProfile Real.pi) (𝓝[<] Real.pi) (𝓝 (Real.exp (-1))) := by
  have hinv : Tendsto (fun t : ℝ ↦ t / Real.sin t) (𝓝[≠] 0) (𝓝 1) := by
    have h := Real.tendsto_sin_div_nhdsNE_zero.inv₀ one_ne_zero
    simpa [inv_div] using h
  have hsub₀ : Tendsto (fun φ : ℝ ↦ Real.pi - φ) (𝓝[<] Real.pi) (𝓝 0) := by
    have h : Tendsto (fun φ : ℝ ↦ Real.pi - φ) (𝓝 Real.pi) (𝓝 (Real.pi - Real.pi)) :=
      (continuous_const.sub continuous_id).tendsto Real.pi
    simpa using h.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun φ : ℝ ↦ Real.pi - φ) (𝓝[<] Real.pi) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub₀ ?_
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    exact sub_ne_zero.mpr (mem_Iio.mp hφ).ne'
  have hratio : Tendsto (fun φ : ℝ ↦ (Real.pi - φ) / Real.sin (Real.pi - φ))
      (𝓝[<] Real.pi) (𝓝 1) := hinv.comp hsub
  have hcos : Tendsto (fun φ : ℝ ↦ Real.cos (Real.pi - φ)) (𝓝[<] Real.pi) (𝓝 1) := by
    have hc0 : Real.cos 0 = 1 := Real.cos_zero
    rw [← hc0]
    exact (Real.continuous_cos.tendsto 0).comp hsub₀
  have hexp : Tendsto (fun φ : ℝ ↦ Real.exp
      (-(((Real.pi - φ) / Real.sin (Real.pi - φ)) * Real.cos (Real.pi - φ))))
      (𝓝[<] Real.pi) (𝓝 (Real.exp (-1))) := by
    have harg : Tendsto
        (fun φ : ℝ ↦ -(((Real.pi - φ) / Real.sin (Real.pi - φ)) * Real.cos (Real.pi - φ)))
        (𝓝[<] Real.pi) (𝓝 (-1)) := by
      simpa using (hratio.mul hcos).neg
    exact (Real.continuous_exp.tendsto (-1)).comp harg
  have hprod : Tendsto (fun φ : ℝ ↦ ((Real.pi - φ) / Real.sin (Real.pi - φ)) *
      Real.exp (-(((Real.pi - φ) / Real.sin (Real.pi - φ)) * Real.cos (Real.pi - φ))))
      (𝓝[<] Real.pi) (𝓝 (Real.exp (-1))) := by
    simpa using hratio.mul hexp
  refine hprod.congr fun φ ↦ ?_
  dsimp [radialProfile]
  have hsin_eq : Real.sin φ = Real.sin (Real.pi - φ) := by rw [Real.sin_pi_sub]
  have hcos_eq : Real.cos φ = -Real.cos (Real.pi - φ) := by rw [Real.cos_pi_sub, neg_neg]
  rw [hsin_eq, hcos_eq]
  congr 2
  ring

private lemma tendsto_radialProfile_gt_pi {θ : ℝ} (hθ : Real.pi < θ) :
    Tendsto (radialProfile θ) (𝓝[<] Real.pi) (𝓝 0) := by
  have hupper : Tendsto (fun φ : ℝ ↦ 16 / (θ - Real.pi) * (Real.pi - φ))
      (𝓝[<] Real.pi) (𝓝 0) := by
    have h0 : Tendsto (fun φ : ℝ ↦ 16 / (θ - Real.pi) * (Real.pi - φ))
        (𝓝 Real.pi) (𝓝 (16 / (θ - Real.pi) * (Real.pi - Real.pi))) :=
      continuous_const.mul (continuous_const.sub continuous_id) |>.tendsto Real.pi
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hy : 0 < θ - φ := by linarith [hφ.2]
    dsimp [radialProfile]
    positivity
  · have hlt_pi : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    filter_upwards [Ioo_mem_nhdsLT hlt_pi] with φ hφ
    have hφ_pos : 0 < φ := by linarith [Real.pi_pos, hφ.1]
    have ht_pos : 0 < Real.pi - φ := sub_pos.mpr hφ.2
    have ht_lt : Real.pi - φ ≤ Real.pi / 3 := by linarith [hφ.1]
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ.2
    have hsin_le : Real.sin φ ≤ Real.pi - φ := by
      rw [← Real.sin_pi_sub]
      exact Real.sin_le ht_pos.le
    have hcos_ge : 1 / 2 ≤ -Real.cos φ := by
      rw [← Real.cos_pi_sub, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht_pos.le (by linarith [Real.pi_pos]) ht_lt
    have hc_pos : 0 < -Real.cos φ := by linarith
    have hy_gt : θ - Real.pi < θ - φ := by linarith [hφ.2]
    have hy_pos : 0 < θ - φ := (sub_pos.mpr hθ).trans hy_gt
    set s : ℝ := (θ - φ) * (-Real.cos φ) / Real.sin φ
    have hs_pos : 0 < s := by positivity
    have hhalf : s / 2 < Real.exp (s / 2) := by
      linarith [Real.add_one_le_exp (s / 2)]
    have hexp_gt : s ^ 2 / 4 < Real.exp s := by
      have hsq := sq_lt_sq' (by linarith) hhalf
      have h2 : (Real.exp (s / 2)) ^ 2 = Real.exp s := by
        rw [sq, ← Real.exp_add]
        ring_nf
      linarith
    have hexp_neg : Real.exp (-s) < 4 / s ^ 2 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos s) (by positivity)]
      linarith
    have hprof_eq : radialProfile θ φ = ((θ - φ) / Real.sin φ) * Real.exp (-s) := by
      dsimp [radialProfile, s]
      congr 2
      ring
    have hstep1 : radialProfile θ φ ≤ 4 * Real.sin φ / ((θ - φ) * (-Real.cos φ) ^ 2) := by
      rw [hprof_eq]
      have hmul : ((θ - φ) / Real.sin φ) * Real.exp (-s) <
          ((θ - φ) / Real.sin φ) * (4 / s ^ 2) :=
        mul_lt_mul_of_pos_left hexp_neg (by positivity)
      have hid : ((θ - φ) / Real.sin φ) * (4 / s ^ 2) =
          4 * Real.sin φ / ((θ - φ) * (-Real.cos φ) ^ 2) := by
        dsimp [s]
        field_simp [hsin_pos.ne', hc_pos.ne', hy_pos.ne']
      exact (hmul.trans_eq hid).le
    have hden : (θ - Real.pi) / 4 ≤ (θ - φ) * (-Real.cos φ) ^ 2 := by
      have hcsq : 1 / 4 ≤ (-Real.cos φ) ^ 2 := by nlinarith
      nlinarith [sub_pos.mpr hθ]
    refine hstep1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * Real.sin φ ≤ 16 / (θ - Real.pi) * (Real.pi - φ) * ((θ - Real.pi) / 4) := by
      have hθpi : θ - Real.pi ≠ 0 := (sub_pos.mpr hθ).ne'
      have hrew : 16 / (θ - Real.pi) * (Real.pi - φ) * ((θ - Real.pi) / 4) =
          4 * (Real.pi - φ) := by
        field_simp [hθpi]
        ring
      rw [hrew]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hden (by positivity))

private lemma image_radialProfile_of_ne_pi {θ : ℝ} (hθ : 0 < θ) (hne : θ ≠ Real.pi) :
    radialProfile θ '' Ioo 0 (min Real.pi θ) = Ioi 0 := by
  have hmin_pos : 0 < min Real.pi θ := lt_min Real.pi_pos hθ
  refine image_Ioo_of_strictAntiOn_tendsto hmin_pos (continuousOn_radialProfile θ)
    strictAntiOn_radialProfile (tendsto_radialProfile_zero hθ) ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_right hlt.le]
    exact tendsto_radialProfile_lt_pi hθ hlt
  · rw [min_eq_left hgt.le]
    exact tendsto_radialProfile_gt_pi hgt

private lemma image_radialProfile_pi :
    radialProfile Real.pi '' Ioo 0 Real.pi = Ioi (Real.exp (-1)) := by
  have h := image_Ioo_of_strictAntiOn_tendsto (lt_min Real.pi_pos Real.pi_pos)
    (continuousOn_radialProfile Real.pi) strictAntiOn_radialProfile
    (tendsto_radialProfile_zero Real.pi_pos) (by simpa [min_self] using tendsto_radialProfile_pi)
  simpa [min_self] using h

/-! ### Phase-fixed existence, uniqueness, and branch bijections -/

private lemma radialProfile_arg_of_im_pos {w : ℂ} (him : 0 < w.im) :
    w.arg ∈ Ioo 0 (min Real.pi (w.im + w.arg)) ∧
      w.re = w.im * Real.cos w.arg / Real.sin w.arg ∧
      ‖w‖ * Real.exp w.re = radialProfile (w.im + w.arg) w.arg := by
  obtain ⟨harg_pos, harg_pi⟩ := arg_pos_and_lt_pi_of_im_pos him
  have hmem : w.arg ∈ Ioo 0 (min Real.pi (w.im + w.arg)) :=
    ⟨harg_pos, lt_min harg_pi (by linarith)⟩
  have hsin_pos : 0 < Real.sin w.arg := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_pi
  have hnorm : ‖w‖ = w.im / Real.sin w.arg := by
    rw [eq_div_iff hsin_pos.ne']
    exact norm_mul_sin_arg w
  have hre : w.re = w.im * Real.cos w.arg / Real.sin w.arg := by
    rw [← norm_mul_cos_arg w, hnorm, div_mul_eq_mul_div]
  refine ⟨hmem, hre, ?_⟩
  dsimp [radialProfile]
  have him_eq : w.im + w.arg - w.arg = w.im := by ring
  rw [him_eq, hnorm, hre]

private def mkUpperPoint (θ φ : ℝ) : ℂ :=
  (((θ - φ) / Real.sin φ : ℝ) : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)

private lemma mkUpperPoint_spec {θ φ : ℝ} (hφ : φ ∈ Ioo 0 (min Real.pi θ)) :
    0 < (mkUpperPoint θ φ).im ∧
      (mkUpperPoint θ φ).im + (mkUpperPoint θ φ).arg = θ ∧
      mkUpperPoint θ φ * exp (mkUpperPoint θ φ) =
        ((radialProfile θ φ : ℝ) : ℂ) * exp ((θ : ℂ) * I) := by
  have hφ_pos : 0 < φ := hφ.1
  have hφ_pi : φ < Real.pi := hφ.2.trans_le (min_le_left _ _)
  have hφ_θ : φ < θ := hφ.2.trans_le (min_le_right _ _)
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_pi
  have hr_pos : 0 < (θ - φ) / Real.sin φ := div_pos (sub_pos.mpr hφ_θ) hsin_pos
  have him : (mkUpperPoint θ φ).im = θ - φ := by
    simp only [mkUpperPoint, mul_im, ofReal_re, ofReal_im, add_im, mul_zero, zero_add,
      I_re, I_im, mul_one, add_zero, zero_mul]
    exact div_mul_cancel₀ (θ - φ) hsin_pos.ne'
  have hre : (mkUpperPoint θ φ).re = (θ - φ) * Real.cos φ / Real.sin φ := by
    simp only [mkUpperPoint, mul_re, ofReal_re, ofReal_im, add_re, mul_re, I_re, I_im,
      mul_zero, sub_zero, add_zero, zero_mul]
    exact div_mul_eq_mul_div (θ - φ) (Real.sin φ) (Real.cos φ)
  have harg : (mkUpperPoint θ φ).arg = φ := by
    dsimp [mkUpperPoint]
    rw [ofReal_cos, ofReal_sin]
    exact arg_mul_cos_add_sin_mul_I hr_pos ⟨by linarith [Real.pi_pos], hφ_pi.le⟩
  have hnorm : ‖mkUpperPoint θ φ‖ = (θ - φ) / Real.sin φ := by
    have hexp_eq : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) = exp ((φ : ℂ) * I) := by
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    dsimp [mkUpperPoint]
    rw [hexp_eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      norm_exp_ofReal_mul_I, mul_one]
  have hsum : (mkUpperPoint θ φ).im + (mkUpperPoint θ φ).arg = θ := by
    rw [him, harg]
    ring
  refine ⟨by rw [him]; exact sub_pos.mpr hφ_θ, hsum, ?_⟩
  rw [mul_exp_eq_polar, hsum, hnorm, hre]
  rfl

private lemma eq_of_im_pos_of_im_add_arg_eq {w₁ w₂ : ℂ} (him₁ : 0 < w₁.im) (him₂ : w₂.im ≠ 0)
    (hθ : w₁.im + w₁.arg = w₂.im + w₂.arg)
    (hr : ‖w₁‖ * Real.exp w₁.re = ‖w₂‖ * Real.exp w₂.re) : w₁ = w₂ := by
  have him₂_pos : 0 < w₂.im := (im_pos_iff_im_add_arg_pos him₂).mpr
    (hθ ▸ im_add_arg_pos_of_im_pos him₁)
  obtain ⟨hmem₁, hre₁, hprof₁⟩ := radialProfile_arg_of_im_pos him₁
  obtain ⟨hmem₂, hre₂, hprof₂⟩ := radialProfile_arg_of_im_pos him₂_pos
  rw [← hθ] at hmem₂ hprof₂
  have harg_eq : w₁.arg = w₂.arg :=
    strictAntiOn_radialProfile.injOn hmem₁ hmem₂ (hprof₁.symm.trans (hr.trans hprof₂))
  have him_eq : w₁.im = w₂.im := by linarith
  have hre_eq : w₁.re = w₂.re := by rw [hre₁, hre₂, him_eq, harg_eq]
  exact Complex.ext hre_eq him_eq

private lemma eq_of_im_ne_zero_of_im_add_arg_eq {w₁ w₂ : ℂ} (him₁ : w₁.im ≠ 0)
    (him₂ : w₂.im ≠ 0) (hθ : w₁.im + w₁.arg = w₂.im + w₂.arg)
    (hr : ‖w₁‖ * Real.exp w₁.re = ‖w₂‖ * Real.exp w₂.re) : w₁ = w₂ := by
  rcases lt_or_gt_of_ne him₁ with hneg | hpos
  · apply (starRingEnd ℂ).injective
    refine eq_of_im_pos_of_im_add_arg_eq (by simp [hneg]) (by simp [him₂]) ?_ ?_
    · rw [im_add_arg_conj_of_im_ne_zero him₁, im_add_arg_conj_of_im_ne_zero him₂, hθ]
    · simpa [norm_conj, conj_re] using hr
  · exact eq_of_im_pos_of_im_add_arg_eq hpos him₂ hθ hr

private lemma exp_neg_one_lt_norm_mul_exp_of_abs_im_add_arg_eq_pi {w : ℂ} (him : w.im ≠ 0)
    (hπ : w.im + w.arg = Real.pi ∨ w.im + w.arg = -Real.pi) :
    Real.exp (-1) < ‖w * exp w‖ := by
  have hnorm_eq : ‖w * exp w‖ = ‖w‖ * Real.exp w.re := by
    have hw0 : w ≠ 0 := fun h ↦ him (by simp [h])
    have hr : 0 < ‖w‖ * Real.exp w.re := mul_pos (norm_pos_iff.mpr hw0) (Real.exp_pos w.re)
    rw [mul_exp_eq_polar w, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm_eq]
  rcases hπ with hpos_pi | hneg_pi
  · have him_pos : 0 < w.im := (im_pos_iff_im_add_arg_pos him).mpr (hpos_pi ▸ Real.pi_pos)
    obtain ⟨hmem, _, hprof⟩ := radialProfile_arg_of_im_pos him_pos
    rw [hpos_pi, min_self] at hmem
    rw [hprof, hpos_pi]
    have himg : radialProfile Real.pi w.arg ∈ radialProfile Real.pi '' Ioo 0 Real.pi :=
      ⟨w.arg, hmem, rfl⟩
    rwa [image_radialProfile_pi, mem_Ioi] at himg
  · have him_conj_pos : 0 < (starRingEnd ℂ w).im := by
      have hconj_θ := im_add_arg_conj_of_im_ne_zero him
      rw [hneg_pi, neg_neg] at hconj_θ
      exact (im_pos_iff_im_add_arg_pos (by simp [him])).mpr (hconj_θ ▸ Real.pi_pos)
    obtain ⟨hmem, _, hprof⟩ := radialProfile_arg_of_im_pos him_conj_pos
    have hconj_θ : (starRingEnd ℂ w).im + (starRingEnd ℂ w).arg = Real.pi := by
      rw [im_add_arg_conj_of_im_ne_zero him, hneg_pi, neg_neg]
    rw [hconj_θ, min_self] at hmem
    have hnorm_conj : ‖w‖ * Real.exp w.re = radialProfile Real.pi (starRingEnd ℂ w).arg := by
      rw [hconj_θ] at hprof
      simpa [norm_conj, conj_re] using hprof
    rw [hnorm_conj]
    have himg :
        radialProfile Real.pi (starRingEnd ℂ w).arg ∈ radialProfile Real.pi '' Ioo 0 Real.pi :=
      ⟨(starRingEnd ℂ w).arg, hmem, rfl⟩
    rwa [image_radialProfile_pi, mem_Ioi] at himg

private lemma exists_im_pos_mul_exp_eq {θ r : ℝ} (hθ : 0 < θ)
    (hr : (θ ≠ Real.pi ∧ 0 < r) ∨ (θ = Real.pi ∧ Real.exp (-1) < r)) :
    ∃ w : ℂ, 0 < w.im ∧ w.im + w.arg = θ ∧
      w * exp w = ((r : ℝ) : ℂ) * exp ((θ : ℂ) * I) := by
  have himg : r ∈ radialProfile θ '' Ioo 0 (min Real.pi θ) := by
    rcases hr with ⟨hne, hr_pos⟩ | ⟨rfl, hr_gt⟩
    · rwa [image_radialProfile_of_ne_pi hθ hne, mem_Ioi]
    · simpa [min_self, image_radialProfile_pi] using hr_gt
  obtain ⟨φ, hφ, hprof⟩ := himg
  obtain ⟨him, hsum, hmul⟩ := mkUpperPoint_spec hφ
  exact ⟨mkUpperPoint θ φ, him, hsum, by rw [hmul, hprof]⟩

private lemma exists_im_ne_zero_mul_exp_eq {θ r : ℝ} (hθ : θ ≠ 0)
    (hr : (θ ≠ Real.pi ∧ θ ≠ -Real.pi ∧ 0 < r) ∨
      ((θ = Real.pi ∨ θ = -Real.pi) ∧ Real.exp (-1) < r)) :
    ∃ w : ℂ, w.im ≠ 0 ∧ w.im + w.arg = θ ∧
      w * exp w = ((r : ℝ) : ℂ) * exp ((θ : ℂ) * I) := by
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have hpos' : 0 < -θ := neg_pos.mpr hneg
    have hr' : (-θ ≠ Real.pi ∧ 0 < r) ∨ (-θ = Real.pi ∧ Real.exp (-1) < r) := by
      rcases hr with ⟨_, hne_neg, hr0⟩ | ⟨hpi, hr1⟩
      · exact Or.inl ⟨fun h ↦ hne_neg (by linarith), hr0⟩
      · rcases hpi with rfl | rfl
        · linarith [Real.pi_pos]
        · exact Or.inr ⟨neg_neg Real.pi, hr1⟩
    obtain ⟨w', hw'_pos, hw'_sum, hw'_mul⟩ := exists_im_pos_mul_exp_eq hpos' hr'
    refine ⟨starRingEnd ℂ w', by simp [hw'_pos.ne'], ?_, ?_⟩
    · rw [im_add_arg_conj_of_im_ne_zero hw'_pos.ne', hw'_sum, neg_neg]
    · have hconj : starRingEnd ℂ (w' * exp w') =
          starRingEnd ℂ w' * exp (starRingEnd ℂ w') := by
        rw [map_mul, exp_conj]
      rw [← hconj, hw'_mul, map_mul, conj_ofReal, ← exp_conj]
      congr 2
      simp
  · have hr' : (θ ≠ Real.pi ∧ 0 < r) ∨ (θ = Real.pi ∧ Real.exp (-1) < r) := by
      rcases hr with ⟨hne, _, hr0⟩ | ⟨hpi, hr1⟩
      · exact Or.inl ⟨hne, hr0⟩
      · rcases hpi with rfl | rfl
        · exact Or.inr ⟨rfl, hr1⟩
        · linarith [Real.pi_pos]
    obtain ⟨w, hw_pos, hw_sum, hw_mul⟩ := exists_im_pos_mul_exp_eq hpos hr'
    exact ⟨w, hw_pos.ne', hw_sum, hw_mul⟩

private lemma mul_exp_of_im_eq_zero {w : ℂ} (him : w.im = 0) :
    w * exp w = ((w.re * Real.exp w.re : ℝ) : ℂ) := by
  have hw : (w.re : ℂ) = w := by apply Complex.ext <;> simp [him]
  conv_lhs => rw [← hw]
  rw [← ofReal_exp, ← ofReal_mul]

private lemma not_real_and_nonreal_mul_exp_eq {z : ℤ} {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ lambertWBranchDomain z) (hw₂ : w₂ ∈ lambertWBranchDomain z)
    (him₁ : w₁.im = 0) (him₂ : w₂.im ≠ 0) : w₁ * exp w₁ ≠ w₂ * exp w₂ := by
  intro heq
  have hz : z = 0 ∨ z = -1 := by
    by_contra h
    push Not at h
    exact (mem_lambertWBranchDomain_of_ne_iff h.1 h.2 |>.mp hw₁).1 him₁
  set c : ℝ := w₁.re * Real.exp w₁.re
  have hu_real : w₁ * exp w₁ = (c : ℂ) := mul_exp_of_im_eq_zero him₁
  have hw₂_nz : w₂ ≠ 0 := fun h ↦ him₂ (by simp [h])
  have hc_nz : c ≠ 0 := by
    intro hc0
    apply mul_ne_zero hw₂_nz (exp_ne_zero w₂)
    rw [← heq, hu_real, hc0, ofReal_zero]
  obtain ⟨hθ_eq, _⟩ := im_add_arg_eq_of_mem_branchDomain hw₂ him₂
  rw [← heq, hu_real] at hθ_eq
  rcases lt_or_gt_of_ne hc_nz with hc_neg | hc_pos
  · have harg_c : ((c : ℂ)).arg = Real.pi := arg_ofReal_of_neg hc_neg
    rw [harg_c] at hθ_eq
    have hπ : w₂.im + w₂.arg = Real.pi ∨ w₂.im + w₂.arg = -Real.pi := by
      rcases hz with rfl | rfl
      · exact Or.inl (by push_cast at hθ_eq; linarith)
      · exact Or.inr (by push_cast at hθ_eq; linarith)
    have hgt : Real.exp (-1) < ‖w₂ * exp w₂‖ :=
      exp_neg_one_lt_norm_mul_exp_of_abs_im_add_arg_eq_pi him₂ hπ
    rw [← heq, hu_real, norm_real, Real.norm_eq_abs, abs_of_neg hc_neg] at hgt
    linarith [Real.neg_exp_neg_one_le_mul_exp w₁.re]
  · have harg_c : ((c : ℂ)).arg = 0 := arg_ofReal_of_nonneg hc_pos.le
    rw [harg_c, zero_add] at hθ_eq
    rcases hz with rfl | rfl
    · exact im_add_arg_ne_zero_of_im_ne_zero him₂ (by simpa using hθ_eq)
    · have hw₁_le : w₁.re ≤ -1 := by
        simpa [him₁] using mem_lambertWBranchDomain_neg_one_iff.mp hw₁
      have hc_lt : c < 0 := mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos w₁.re)
      linarith

/-- On every branch domain $D_z$ ($z \in \mathbb{Z}$), the map $w \mapsto w e^w$ is injective. -/
theorem injOn_mul_exp_lambertWBranchDomain (z : ℤ) :
    Set.InjOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain z) := by
  intro w₁ hw₁ w₂ hw₂ heq
  dsimp only at heq
  by_cases him₁ : w₁.im = 0
  · by_cases him₂ : w₂.im = 0
    · have hre_eq : w₁.re * Real.exp w₁.re = w₂.re * Real.exp w₂.re := by
        apply ofReal_injective
        rw [← mul_exp_of_im_eq_zero him₁, ← mul_exp_of_im_eq_zero him₂, heq]
      by_cases hz₀ : z = 0
      · subst hz₀
        have h1 : -1 ≤ w₁.re := by simpa [him₁] using hw₁
        have h2 : -1 ≤ w₂.re := by simpa [him₂] using hw₂
        have hre : w₁.re = w₂.re := by
          rw [← Real.lambertW_mul_exp_self h1, hre_eq, Real.lambertW_mul_exp_self h2]
        exact Complex.ext hre (him₁.trans him₂.symm)
      · by_cases hz₁ : z = -1
        · subst hz₁
          have h1 : w₁.re ≤ -1 := by simpa [him₁] using hw₁
          have h2 : w₂.re ≤ -1 := by simpa [him₂] using hw₂
          have hre : w₁.re = w₂.re := by
            rw [← Real.lambertWNeg_mul_exp_self h1, hre_eq, Real.lambertWNeg_mul_exp_self h2]
          exact Complex.ext hre (him₁.trans him₂.symm)
        · exact absurd him₁ (mem_lambertWBranchDomain_of_ne_iff hz₀ hz₁ |>.mp hw₁).1
    · exact absurd heq (not_real_and_nonreal_mul_exp_eq hw₁ hw₂ him₁ him₂)
  · by_cases him₂ : w₂.im = 0
    · exact absurd heq.symm (not_real_and_nonreal_mul_exp_eq hw₂ hw₁ him₂ him₁)
    · obtain ⟨hθ₁, hnorm₁⟩ := im_add_arg_eq_of_mem_branchDomain hw₁ him₁
      obtain ⟨hθ₂, hnorm₂⟩ := im_add_arg_eq_of_mem_branchDomain hw₂ him₂
      rw [heq] at hθ₁ hnorm₁
      exact eq_of_im_ne_zero_of_im_add_arg_eq him₁ him₂
        (hθ₁.trans hθ₂.symm) (hnorm₁.symm.trans hnorm₂)

/-- The map $w \mapsto w e^w$ maps the principal branch domain $D_0$ onto $\mathbb{C}$. -/
theorem surjOn_mul_exp_lambertWBranchDomain_zero :
    Set.SurjOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain 0) Set.univ := by
  intro u _
  by_cases hu_im : u.im = 0
  · have hu_real : (u.re : ℂ) = u := by apply Complex.ext <;> simp [hu_im]
    rcases le_or_gt (-Real.exp (-1)) u.re with hge | hlt
    · refine ⟨(Real.lambertW u.re : ℂ), ?_, ?_⟩
      · exact mem_lambertWBranchDomain_zero_iff.mpr
          (Or.inl ⟨ofReal_im _, by simpa using Real.lambertW_ge_neg_one hge⟩)
      · dsimp only
        rw [← ofReal_exp, ← ofReal_mul, Real.lambertW_mul_exp hge, hu_real]
    · have hu_neg : u.re < 0 := hlt.trans (neg_lt_zero.mpr (Real.exp_pos (-1)))
      have hr_gt : Real.exp (-1) < ‖u‖ := by
        rw [← hu_real, norm_real, Real.norm_eq_abs, abs_of_neg hu_neg]
        linarith
      obtain ⟨w, hw_im, hw_θ, hw_mul⟩ := exists_im_ne_zero_mul_exp_eq Real.pi_pos.ne'
        (Or.inr ⟨Or.inl rfl, hr_gt⟩)
      refine ⟨w, mem_lambertWBranchDomain_zero_iff.mpr
        (Or.inr ⟨hw_im, by linarith [Real.pi_pos], hw_θ.le⟩), ?_⟩
      dsimp only
      have harg_u : u.arg = Real.pi := by rw [← hu_real]; exact arg_ofReal_of_neg hu_neg
      rw [hw_mul, ← harg_u]
      exact norm_mul_exp_arg_mul_I u
  · have hu_nz : u ≠ 0 := fun h ↦ hu_im (by simp [h])
    have harg_nz : u.arg ≠ 0 := fun h ↦ hu_im (arg_eq_zero_iff.mp h).2
    have harg_ne_pi : u.arg ≠ Real.pi := fun h ↦ hu_im (arg_eq_pi_iff.mp h).2
    have harg_ne_neg_pi : u.arg ≠ -Real.pi := (neg_pi_lt_arg u).ne'
    obtain ⟨w, hw_im, hw_θ, hw_mul⟩ := exists_im_ne_zero_mul_exp_eq harg_nz
      (Or.inl ⟨harg_ne_pi, harg_ne_neg_pi, norm_pos_iff.mpr hu_nz⟩)
    refine ⟨w, mem_lambertWBranchDomain_zero_iff.mpr
      (Or.inr ⟨hw_im, by linarith [neg_pi_lt_arg u], by linarith [arg_le_pi u]⟩), ?_⟩
    dsimp only
    rw [hw_mul]
    exact norm_mul_exp_arg_mul_I u

/-- For every branch index $z \in \mathbb{Z}$, $w \mapsto w e^w$ maps $D_z$ onto
$\mathbb{C} \setminus \{0\}$. -/
theorem surjOn_mul_exp_lambertWBranchDomain (z : ℤ) :
    Set.SurjOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain z) {0}ᶜ := by
  by_cases hz₀ : z = 0
  · subst hz₀
    exact surjOn_mul_exp_lambertWBranchDomain_zero.mono subset_rfl (Set.subset_univ _)
  · intro u hu
    have hu_nz : u ≠ 0 := mem_compl_singleton_iff.mp hu
    have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_nz
    by_cases hz₁ : z = -1
    · subst hz₁
      by_cases harg_pi : u.arg = Real.pi
      · obtain ⟨hu_re_neg, hu_im_zero⟩ := arg_eq_pi_iff.mp harg_pi
        have hu_real : (u.re : ℂ) = u := by apply Complex.ext <;> simp [hu_im_zero]
        rcases le_or_gt (-Real.exp (-1)) u.re with hge | hlt
        · refine ⟨(Real.lambertWNeg u.re : ℂ), ?_, ?_⟩
          · exact mem_lambertWBranchDomain_neg_one_iff.mpr
              (Or.inl ⟨ofReal_im _, by simpa using Real.lambertWNeg_le_neg_one hge hu_re_neg⟩)
          · dsimp only
            rw [← ofReal_exp, ← ofReal_mul, Real.lambertWNeg_mul_exp hge hu_re_neg, hu_real]
        · have hr_gt : Real.exp (-1) < ‖u‖ := by
            rw [← hu_real, norm_real, Real.norm_eq_abs, abs_of_neg hu_re_neg]
            linarith
          have hneg_pi_nz : (-Real.pi : ℝ) ≠ 0 := neg_ne_zero.mpr Real.pi_pos.ne'
          obtain ⟨w, hw_im, hw_θ, hw_mul⟩ := exists_im_ne_zero_mul_exp_eq hneg_pi_nz
            (Or.inr ⟨Or.inr rfl, hr_gt⟩)
          refine ⟨w, mem_lambertWBranchDomain_neg_one_iff.mpr
            (Or.inr ⟨hw_im, by linarith [Real.pi_pos], hw_θ.le⟩), ?_⟩
          dsimp only
          have hexp_eq : exp (((-Real.pi : ℝ) : ℂ) * I) = exp ((u.arg : ℂ) * I) := by
            have hper := exp_add_two_pi_int_mul_I u.arg (-1)
            rw [harg_pi] at hper ⊢
            convert hper using 2
            push_cast
            ring
          rw [hw_mul, hexp_eq]
          exact norm_mul_exp_arg_mul_I u
      · have harg_lt : u.arg < Real.pi := lt_of_le_of_ne (arg_le_pi u) harg_pi
        set θ : ℝ := u.arg - 2 * Real.pi
        have hθ_lo : -3 * Real.pi < θ := by dsimp [θ]; linarith [neg_pi_lt_arg u]
        have hθ_hi : θ < -Real.pi := by dsimp [θ]; linarith
        have hθ_nz : θ ≠ 0 := by linarith [Real.pi_pos]
        obtain ⟨w, hw_im, hw_θ, hw_mul⟩ := exists_im_ne_zero_mul_exp_eq hθ_nz
          (Or.inl ⟨by linarith [Real.pi_pos], hθ_hi.ne, hr_pos⟩)
        refine ⟨w, mem_lambertWBranchDomain_neg_one_iff.mpr
          (Or.inr ⟨hw_im, by linarith, hw_θ.le.trans hθ_hi.le⟩), ?_⟩
        dsimp only
        have hexp_eq : exp ((θ : ℂ) * I) = exp ((u.arg : ℂ) * I) := by
          have hper := exp_add_two_pi_int_mul_I u.arg (-1)
          convert hper using 2
          dsimp [θ]
          push_cast
          ring
        rw [hw_mul, hexp_eq]
        exact norm_mul_exp_arg_mul_I u
    · set θ : ℝ := u.arg + 2 * (z : ℝ) * Real.pi
      have hθ_lo : (2 * (z : ℝ) - 1) * Real.pi < θ := by
        dsimp [θ]
        linarith [neg_pi_lt_arg u]
      have hθ_hi : θ ≤ (2 * (z : ℝ) + 1) * Real.pi := by
        dsimp [θ]
        linarith [arg_le_pi u]
      have hθ_abs : Real.pi < θ ∨ θ < -Real.pi := by
        rcases lt_or_gt_of_ne hz₀ with hz_neg | hz_pos
        · have hz_le : z ≤ -2 := by omega
          have hz_real : (z : ℝ) ≤ -2 := by exact_mod_cast hz_le
          right
          have h2z : (2 * (z : ℝ) + 1) * Real.pi ≤ -3 * Real.pi := by nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        · have hz_ge : 1 ≤ z := by omega
          have hz_real : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge
          left
          have h2z : Real.pi ≤ (2 * (z : ℝ) - 1) * Real.pi := by nlinarith [Real.pi_pos]
          linarith
      have hθ_nz : θ ≠ 0 := by
        rcases hθ_abs with hgt | hlt <;> linarith [Real.pi_pos]
      have hθ_ne_pi : θ ≠ Real.pi ∧ θ ≠ -Real.pi := by
        rcases hθ_abs with hgt | hlt
        · exact ⟨hgt.ne', by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith [Real.pi_pos], hlt.ne⟩
      obtain ⟨w, hw_im, hw_θ, hw_mul⟩ := exists_im_ne_zero_mul_exp_eq hθ_nz
        (Or.inl ⟨hθ_ne_pi.1, hθ_ne_pi.2, hr_pos⟩)
      refine ⟨w, (mem_lambertWBranchDomain_of_ne_iff hz₀ hz₁).mpr
        ⟨hw_im, by linarith, by linarith⟩, ?_⟩
      dsimp only
      rw [hw_mul, exp_add_two_pi_int_mul_I]
      exact norm_mul_exp_arg_mul_I u

/-- The map $w \mapsto w e^w$ is a bijection from $D_0$ onto $\mathbb{C}$. -/
theorem bijOn_mul_exp_lambertWBranchDomain_zero :
    Set.BijOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain 0) Set.univ :=
  ⟨mapsTo_univ _ _, injOn_mul_exp_lambertWBranchDomain 0,
    surjOn_mul_exp_lambertWBranchDomain_zero⟩

/-- For every nonzero branch index $z \neq 0$, $w \mapsto w e^w$ is a bijection from $D_z$ onto
$\mathbb{C} \setminus \{0\}$. -/
theorem bijOn_mul_exp_lambertWBranchDomain_of_ne {z : ℤ} (hz : z ≠ 0) :
    Set.BijOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain z) {0}ᶜ := by
  refine ⟨fun w hw ↦ ?_, injOn_mul_exp_lambertWBranchDomain z,
    surjOn_mul_exp_lambertWBranchDomain z⟩
  dsimp only
  rw [mem_compl_singleton_iff, ne_eq, mul_exp_eq_zero_iff]
  rintro rfl
  exact hz (zero_mem_lambertWBranchDomain_iff.mp hw)

/-! ### Complex branches `Complex.lambertW` and inverse laws -/

/-- The $z$-th complex branch $W_z \colon \mathbb{C} \to \mathbb{C}$ ($z \in \mathbb{Z}$) of the
Lambert $W$ function, defined as the inverse of $w \mapsto w e^w$ on
`Complex.lambertWBranchDomain z`. -/
def lambertW (z : ℤ) (u : ℂ) : ℂ :=
  Function.invFunOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain z) u

/-- Definitional unfolding of `Complex.lambertW`. -/
theorem lambertW_def (z : ℤ) (u : ℂ) :
    lambertW z u = Function.invFunOn (fun w : ℂ ↦ w * exp w) (lambertWBranchDomain z) u := by
  rfl

/-- Whenever $z = 0$ or $u \neq 0$, $W_z(u)$ lies in the $z$-th branch domain $D_z$. -/
theorem lambertW_mem_branchDomain {z : ℤ} {u : ℂ} (hu : z = 0 ∨ u ≠ 0) :
    lambertW z u ∈ lambertWBranchDomain z := by
  rcases hu with rfl | hu
  · exact Function.invFunOn_mem (surjOn_mul_exp_lambertWBranchDomain_zero (mem_univ u))
  · exact Function.invFunOn_mem (surjOn_mul_exp_lambertWBranchDomain z hu)

/-- Right-inverse functional equation: whenever $z = 0$ or $u \neq 0$,
$W_z(u) e^{W_z(u)} = u$. -/
theorem lambertW_mul_exp {z : ℤ} {u : ℂ} (hu : z = 0 ∨ u ≠ 0) :
    lambertW z u * exp (lambertW z u) = u := by
  rcases hu with rfl | hu
  · exact Function.invFunOn_eq (surjOn_mul_exp_lambertWBranchDomain_zero (mem_univ u))
  · exact Function.invFunOn_eq (surjOn_mul_exp_lambertWBranchDomain z hu)

/-- For every branch index $z \in \mathbb{Z}$ and nonzero $u \in \mathbb{C}$,
$W_z(u) e^{W_z(u)} = u$. -/
theorem lambertW_mul_exp_of_ne_zero (z : ℤ) {u : ℂ} (hu : u ≠ 0) :
    lambertW z u * exp (lambertW z u) = u :=
  lambertW_mul_exp (Or.inr hu)

/-- Unconditional defining functional equation on the principal branch: for all $u \in \mathbb{C}$,
$W_0(u) e^{W_0(u)} = u$. -/
theorem lambertW_zero_mul_exp (u : ℂ) : lambertW 0 u * exp (lambertW 0 u) = u :=
  lambertW_mul_exp (Or.inl rfl)

/-- Left-inverse property on each branch domain: for every $w \in D_z$, $W_z(w e^w) = w$. -/
theorem lambertW_mul_exp_self {z : ℤ} {w : ℂ} (hw : w ∈ lambertWBranchDomain z) :
    lambertW z (w * exp w) = w := by
  have hu : z = 0 ∨ w * exp w ≠ 0 := by
    by_cases hw0 : w = 0
    · subst hw0
      exact Or.inl (zero_mem_lambertWBranchDomain_iff.mp hw)
    · exact Or.inr (mul_ne_zero hw0 (exp_ne_zero w))
  exact injOn_mul_exp_lambertWBranchDomain z
    (lambertW_mem_branchDomain hu) hw (lambertW_mul_exp hu)

/-- Characterization of $W_z(u)$ within its branch domain: whenever $z = 0$ or $u \neq 0$, and
$w \in D_z$, $W_z(u) = w$ if and only if $w e^w = u$. -/
theorem lambertW_eq_iff {z : ℤ} {u w : ℂ} (hu : z = 0 ∨ u ≠ 0)
    (hw : w ∈ lambertWBranchDomain z) : lambertW z u = w ↔ w * exp w = u := by
  constructor
  · rintro rfl
    exact lambertW_mul_exp hu
  · rintro rfl
    exact lambertW_mul_exp_self hw

/-- Complete branch parameterization of all complex solutions to $w e^w = u$. -/
theorem mul_exp_eq_iff_exists_lambertW {u w : ℂ} :
    w * exp w = u ↔ ∃ z : ℤ, (z = 0 ∨ u ≠ 0) ∧ w = lambertW z u := by
  constructor
  · rintro rfl
    by_cases hw0 : w = 0
    · subst hw0
      refine ⟨0, Or.inl rfl, ?_⟩
      simpa using (lambertW_mul_exp_self (z := 0) (w := 0) (by simp)).symm
    · obtain ⟨z, hz⟩ := exists_mem_lambertWBranchDomain w
      exact ⟨z, Or.inr (mul_ne_zero hw0 (exp_ne_zero w)), (lambertW_mul_exp_self hz).symm⟩
  · rintro ⟨z, hu, rfl⟩
    exact lambertW_mul_exp hu

/-! ### Special values, real-branch compatibility, and conjugation symmetry -/

/-- Value of the principal complex branch at zero: $W_0(0) = 0$. -/
@[simp, grind =]
theorem lambertW_zero_zero : lambertW 0 0 = 0 := by
  simpa using lambertW_mul_exp_self (z := 0) (w := 0) (by simp)

/-- Value of the principal complex branch at $e$: $W_0(e) = 1$. -/
@[simp, grind =]
theorem lambertW_zero_exp_one : lambertW 0 (exp 1) = 1 := by
  simpa using lambertW_mul_exp_self (z := 0) (w := 1) (by simp)

/-- Nonvanishing of all branches away from zero: if $u \neq 0$, then $W_z(u) \neq 0$. -/
theorem lambertW_ne_zero (z : ℤ) {u : ℂ} (hu : u ≠ 0) : lambertW z u ≠ 0 := by
  intro h0
  apply hu
  have h := lambertW_mul_exp_of_ne_zero z hu
  simpa [h0] using h.symm

/-- Value of the principal complex branch at the branch point $-e^{-1}$:
$W_0(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertW_zero_neg_exp_neg_one : lambertW 0 (-exp (-1)) = -1 := by
  simpa using lambertW_mul_exp_self (z := 0) (w := -1) (by simp)

/-- Value of the $z = -1$ complex branch at the branch point $-e^{-1}$:
$W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertW_neg_one_neg_exp_neg_one : lambertW (-1) (-exp (-1)) = -1 := by
  simpa using lambertW_mul_exp_self (z := -1) (w := -1) (by simp)

/-- Compatibility of `Complex.lambertW 0` with `Real.lambertW` on $[-e^{-1}, \infty)$. -/
theorem lambertW_zero_ofReal {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    lambertW 0 (x : ℂ) = (Real.lambertW x : ℂ) := by
  have hw : (Real.lambertW x : ℂ) ∈ lambertWBranchDomain 0 :=
    mem_lambertWBranchDomain_zero_iff.mpr
      (Or.inl ⟨ofReal_im _, by simpa using Real.lambertW_ge_neg_one hx⟩)
  refine (lambertW_eq_iff (Or.inl rfl) hw).mpr ?_
  rw [← ofReal_exp, ← ofReal_mul, Real.lambertW_mul_exp hx]

/-- Compatibility of `Complex.lambertW (-1)` with `Real.lambertWNeg` on $[-e^{-1}, 0)$. -/
theorem lambertW_neg_one_ofReal {x : ℝ} (hx₁ : -Real.exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertW (-1) (x : ℂ) = (Real.lambertWNeg x : ℂ) := by
  have hu : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx₂.ne
  have hw : (Real.lambertWNeg x : ℂ) ∈ lambertWBranchDomain (-1) :=
    mem_lambertWBranchDomain_neg_one_iff.mpr
      (Or.inl ⟨ofReal_im _, by simpa using Real.lambertWNeg_le_neg_one hx₁ hx₂⟩)
  refine (lambertW_eq_iff (Or.inr hu) hw).mpr ?_
  rw [← ofReal_exp, ← ofReal_mul, Real.lambertWNeg_mul_exp hx₁ hx₂]

/-- Complex conjugation symmetry off the real axis: for $\mathrm{Im}(u) \neq 0$,
$W_{-z}(\overline{u}) = \overline{W_z(u)}$. -/
theorem lambertW_conj_of_im_ne_zero (z : ℤ) {u : ℂ} (hu : u.im ≠ 0) :
    lambertW (-z) (starRingEnd ℂ u) = starRingEnd ℂ (lambertW z u) := by
  have hu_nz : u ≠ 0 := fun h ↦ hu (by simp [h])
  have hconj_nz : starRingEnd ℂ u ≠ 0 := map_ne_zero_iff (starRingEnd ℂ)
    (starRingEnd ℂ).injective |>.mpr hu_nz
  set w : ℂ := lambertW z u
  have hw_mem : w ∈ lambertWBranchDomain z := lambertW_mem_branchDomain (Or.inr hu_nz)
  have hw_eq : w * exp w = u := lambertW_mul_exp_of_ne_zero z hu_nz
  have hw_im : w.im ≠ 0 := by
    intro him0
    have hu_im0 : u.im = 0 := by
      rw [← hw_eq, mul_exp_of_im_eq_zero him0, ofReal_im]
    exact hu hu_im0
  obtain ⟨hθ_eq, _⟩ := im_add_arg_eq_of_mem_branchDomain hw_mem hw_im
  rw [hw_eq] at hθ_eq
  have harg_lt : u.arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hu)
  have harg_gt : -Real.pi < u.arg := neg_pi_lt_arg u
  have hconj_mem : starRingEnd ℂ w ∈ lambertWBranchDomain (-z) := by
    refine (mem_lambertWBranchDomain_of_im_ne_zero_iff (by simp [hw_im])).mpr ?_
    rw [im_add_arg_conj_of_im_ne_zero hw_im, hθ_eq, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  refine (lambertW_eq_iff (Or.inr hconj_nz) hconj_mem).mpr ?_
  rw [exp_conj, ← map_mul, hw_eq]

/-- Conjugation relation along the branch cut $(-\infty, -e^{-1})$: for real $x < -e^{-1}$,
$W_{-1}(x) = \overline{W_0(x)}$. -/
theorem lambertW_neg_one_ofReal_of_lt {x : ℝ} (hx : x < -Real.exp (-1)) :
    lambertW (-1) (x : ℂ) = starRingEnd ℂ (lambertW 0 (x : ℂ)) := by
  have hx_neg : x < 0 := hx.trans (neg_lt_zero.mpr (Real.exp_pos (-1)))
  have hu_nz : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_neg.ne
  set w : ℂ := lambertW 0 (x : ℂ)
  have hw_mem : w ∈ lambertWBranchDomain 0 := lambertW_mem_branchDomain (Or.inl rfl)
  have hw_eq : w * exp w = (x : ℂ) := lambertW_zero_mul_exp (x : ℂ)
  have hw_im : w.im ≠ 0 := by
    intro him0
    have hx_eq : w.re * Real.exp w.re = x := by
      apply ofReal_injective
      rw [← mul_exp_of_im_eq_zero him0, hw_eq]
    exact Real.not_exists_mul_exp_eq_of_lt hx ⟨w.re, hx_eq⟩
  obtain ⟨hθ_eq, _⟩ := im_add_arg_eq_of_mem_branchDomain hw_mem hw_im
  rw [hw_eq, arg_ofReal_of_neg hx_neg] at hθ_eq
  have hθ_pi : w.im + w.arg = Real.pi := by push_cast at hθ_eq; linarith
  have hconj_mem : starRingEnd ℂ w ∈ lambertWBranchDomain (-1) := by
    refine mem_lambertWBranchDomain_neg_one_iff.mpr (Or.inr ⟨by simp [hw_im], ?_, ?_⟩)
    · rw [im_add_arg_conj_of_im_ne_zero hw_im, hθ_pi]
      linarith [Real.pi_pos]
    · rw [im_add_arg_conj_of_im_ne_zero hw_im, hθ_pi]
  refine (lambertW_eq_iff (Or.inr hu_nz) hconj_mem).mpr ?_
  rw [exp_conj, ← map_mul, hw_eq, conj_ofReal]

/-! ### Concrete complex witnesses -/

/-- The non-real point $1 - i$ lies in the principal branch domain $D_0$. -/
theorem mem_lambertWBranchDomain_zero_one_sub_I : 1 - I ∈ lambertWBranchDomain 0 := by
  have him : (1 - I).im = -1 := by simp
  have hre : 0 < (1 - I).re := by simp
  have habs : |(1 - I).arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine mem_lambertWBranchDomain_zero_iff.mpr (Or.inr ⟨by simp, ?_, ?_⟩)
  · rw [him]
    linarith
  · rw [him]
    linarith

/-- Concrete non-real evaluation on the principal branch:
$W_0\bigl((1 - i) e^{1 - i}\bigr) = 1 - i$. -/
theorem lambertW_zero_one_sub_I : lambertW 0 ((1 - I) * exp (1 - I)) = 1 - I :=
  lambertW_mul_exp_self mem_lambertWBranchDomain_zero_one_sub_I

/-- On the $z = 1$ branch at $u = e$, $\mathrm{Im}\bigl(W_1(e)\bigr) > 0$. -/
theorem lambertW_one_exp_one_im_pos : 0 < (lambertW 1 (exp 1)).im := by
  have hmem : lambertW 1 (exp 1) ∈ lambertWBranchDomain 1 :=
    lambertW_mem_branchDomain (Or.inr (exp_ne_zero 1))
  obtain ⟨_, hlo, _⟩ :=
    (mem_lambertWBranchDomain_of_ne_iff one_ne_zero (by decide)).mp hmem
  have harg : (lambertW 1 (exp 1)).arg ≤ Real.pi := arg_le_pi _
  push_cast at hlo
  linarith

/-- Branch separation witness at $u = e$: $W_1(e) \neq 1$. -/
theorem lambertW_one_exp_one_ne_one : lambertW 1 (exp 1) ≠ 1 := by
  intro h
  have him := lambertW_one_exp_one_im_pos
  rw [h, one_im] at him
  exact lt_irrefl 0 him

end Complex

end
