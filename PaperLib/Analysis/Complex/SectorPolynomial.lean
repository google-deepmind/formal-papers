module

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Sqrt

/-!
# Phragmén–Lindelöf on Rotated Sectors, Carathéodory Bounds, and Polynomial Rigidity

This module develops rotated complex sectors, the Phragmén–Lindelöf principle on arbitrary rotated
open sectors of half-opening angle `0 < δ ≤ π`, a Carathéodory-type polynomial growth estimate for
holomorphic functions of nonnegative real part on truncated sectors, polynomial rigidity for entire
functions of growth order strictly less than `1 / 2` mapping an open sector into a strict sector
`closedSector ϖ` (`ϖ < π / 2`), and sectorial real-part lower bounds for polynomials together with
non-vacuity and sharpness witnesses.

## Main declarations

- `Complex.rotatedOpenSector`, `Complex.rotatedClosedSector`,
  `Complex.rotatedOpenSector_zero`, `Complex.isOpen_rotatedOpenSector`,
  `Complex.closure_rotatedOpenSector_eq_rotatedClosedSector`: rotated open and closed complex
  sectors and their basic topological properties.
- `Complex.phragmenLindelof_rotatedSector`: the Phragmén–Lindelöf maximum modulus principle on
  `Complex.rotatedOpenSector α δ` for `0 < δ ≤ π` and sub-critical exponential-of-power growth
  `ρ < π / (2 * δ)`.
- `Complex.exists_norm_le_pow_of_re_nonneg_on_sector`: Carathéodory sector growth bound
  `‖f z‖ ≤ C * ‖z‖ ^ (π / (2 * α))` on a half-angle closed subsector from `0 ≤ (f z).re` on a
  truncated open sector `{z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α}`.
- `Complex.exists_polynomial_of_orderLE_lt_half_mapsTo_sector`: any entire function of growth order
  strictly less than `1 / 2` mapping large points of an open sector into `Complex.closedSector ϖ`
  (`0 ≤ ϖ < π / 2`) is a polynomial.
- `Complex.re_pos_and_mem_closedSector_of_coeff_angle_bound`,
  `Complex.exists_re_ge_mul_norm_pow_of_polynomial_sector`: coefficient-angle criterion for
  sectorial polynomials and asymptotic lower bound `c * ‖z‖ ^ P.natDegree ≤ (P.eval z).re`.
- `Complex.X_add_X_sq_sector_witness`, `Complex.exists_entire_orderLE_one_mapsTo_sector_not_poly`,
  `Complex.cos_sqrt_orderLE_half_witness`, `Complex.cos_sqrt_neg_mapsTo_closedSector_zero_witness`,
  `Complex.cexp_not_mapsTo_closedSector_witness`, `Complex.exists_entire_orderLE_lt_half_not_poly`:
  non-vacuity and sharpness witnesses.

## References

* Maksim V. Kukushkin, *Abstract evolution equations with an operator function in the second
  term*, arXiv:2207.04392 (2022) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### Rotated sectors and the Phragmén–Lindelöf principle -/

section RotatedSectors

/-- The rotated open sector of central direction `α` and half-opening angle `δ`, consisting of
all `z ≠ 0` such that `|(z * exp (-α * I)).arg| < δ`. -/
def rotatedOpenSector (α δ : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ |(z * Complex.exp (-(α : ℂ) * Complex.I)).arg| < δ}

/-- Definitional formula for `Complex.rotatedOpenSector`. -/
theorem rotatedOpenSector_def (α δ : ℝ) :
    rotatedOpenSector α δ =
      {z : ℂ | z ≠ 0 ∧ |(z * Complex.exp (-(α : ℂ) * Complex.I)).arg| < δ} := by
  rw [rotatedOpenSector]

/-- Membership characterization for `Complex.rotatedOpenSector`. -/
@[simp, grind =]
theorem mem_rotatedOpenSector_iff {α δ : ℝ} {z : ℂ} :
    z ∈ rotatedOpenSector α δ ↔
      z ≠ 0 ∧ |(z * Complex.exp (-(α : ℂ) * Complex.I)).arg| < δ := by
  rw [rotatedOpenSector, Set.mem_ofPred_eq]

/-- The rotated closed sector of central direction `α` and half-opening angle `δ`. -/
def rotatedClosedSector (α δ : ℝ) : Set ℂ :=
  {z : ℂ | z = 0 ∨ |(z * Complex.exp (-(α : ℂ) * Complex.I)).arg| ≤ δ}

/-- Definitional formula for `Complex.rotatedClosedSector`. -/
theorem rotatedClosedSector_def (α δ : ℝ) :
    rotatedClosedSector α δ =
      {z : ℂ | z = 0 ∨ |(z * Complex.exp (-(α : ℂ) * Complex.I)).arg| ≤ δ} := by
  rw [rotatedClosedSector]

/-- Membership characterization for `Complex.rotatedClosedSector`. -/
@[simp, grind =]
theorem mem_rotatedClosedSector_iff {α δ : ℝ} {z : ℂ} :
    z ∈ rotatedClosedSector α δ ↔
      z = 0 ∨ |(z * Complex.exp (-(α : ℂ) * Complex.I)).arg| ≤ δ := by
  rw [rotatedClosedSector, Set.mem_ofPred_eq]

/-- At angle `0`, `Complex.rotatedOpenSector` coincides with `Complex.openSector`. -/
@[simp]
theorem rotatedOpenSector_zero (δ : ℝ) : rotatedOpenSector 0 δ = openSector δ := by
  ext z; simp [mem_openSector_iff]

/-- At angle `0`, `Complex.rotatedClosedSector` coincides with `Complex.closedSector`. -/
@[simp]
theorem rotatedClosedSector_zero (δ : ℝ) : rotatedClosedSector 0 δ = closedSector δ := by
  ext z; simp [mem_closedSector_iff]

/-- Rotation by `exp (-α * I)` maps `Complex.rotatedOpenSector α δ` onto `Complex.openSector δ`. -/
theorem mul_exp_neg_mem_openSector_iff {α δ : ℝ} {z : ℂ} :
    z * Complex.exp (-(α : ℂ) * Complex.I) ∈ openSector δ ↔ z ∈ rotatedOpenSector α δ := by
  simp [mem_openSector_iff, Complex.exp_ne_zero]

/-- Rotation by `exp (-α * I)` maps `Complex.rotatedClosedSector α δ` onto
`Complex.closedSector δ`. -/
theorem mul_exp_neg_mem_closedSector_iff {α δ : ℝ} {z : ℂ} :
    z * Complex.exp (-(α : ℂ) * Complex.I) ∈ closedSector δ ↔ z ∈ rotatedClosedSector α δ := by
  simp [mem_closedSector_iff, Complex.exp_ne_zero]

private noncomputable def rotateHomeomorph (α : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := z * Complex.exp ((α : ℂ) * Complex.I)
  invFun z := z * Complex.exp (-(α : ℂ) * Complex.I)
  left_inv z := by dsimp only; rw [mul_assoc, ← Complex.exp_add]; simp
  right_inv z := by dsimp only; rw [mul_assoc, ← Complex.exp_add]; simp
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

private lemma rotateHomeomorph_image_openSector (α δ : ℝ) :
    rotateHomeomorph α '' openSector δ = rotatedOpenSector α δ := by
  ext z; rw [(rotateHomeomorph α).image_eq_preimage_symm]; exact mul_exp_neg_mem_openSector_iff

private lemma rotateHomeomorph_image_closedSector (α δ : ℝ) :
    rotateHomeomorph α '' closedSector δ = rotatedClosedSector α δ := by
  ext z; rw [(rotateHomeomorph α).image_eq_preimage_symm]; exact mul_exp_neg_mem_closedSector_iff

/-- Every rotated open sector `Complex.rotatedOpenSector α δ` is an open subset of `ℂ`. -/
theorem isOpen_rotatedOpenSector (α δ : ℝ) : IsOpen (rotatedOpenSector α δ) := by
  rw [← rotateHomeomorph_image_openSector α δ, (rotateHomeomorph α).isOpen_image]
  exact isOpen_openSector δ

/-- Every rotated closed sector `Complex.rotatedClosedSector α δ` is a closed subset of `ℂ`. -/
theorem isClosed_rotatedClosedSector (α δ : ℝ) : IsClosed (rotatedClosedSector α δ) := by
  rw [← rotateHomeomorph_image_closedSector α δ, (rotateHomeomorph α).isClosed_image]
  exact isClosed_closedSector δ

/-- For `δ > 0`, the closure of `Complex.rotatedOpenSector α δ` equals
`Complex.rotatedClosedSector α δ`. -/
theorem closure_rotatedOpenSector_eq_rotatedClosedSector (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    closure (rotatedOpenSector α δ) = rotatedClosedSector α δ := by
  rw [← rotateHomeomorph_image_openSector α δ, ← (rotateHomeomorph α).image_closure,
    closure_openSector_eq_closedSector hδ, rotateHomeomorph_image_closedSector]

private lemma abs_arg_eq_arccos_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
  rw [← Complex.cos_arg hz, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

/-- For `0 < θ < π`, the complement of `Complex.rotatedOpenSector π (π - θ)` equals
`Complex.closedSector θ`. -/
theorem compl_rotatedOpenSector_pi_eq_closedSector {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < Real.pi) :
    (rotatedOpenSector Real.pi (Real.pi - θ))ᶜ = closedSector θ := by
  ext z
  rw [Set.mem_compl_iff, mem_rotatedOpenSector_iff, mem_closedSector_iff]
  by_cases hz : z = 0
  · subst hz; simp
  have hexp_neg : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hcos_neg : Real.cos ((-z).arg) = -Real.cos z.arg := by
    rw [Complex.cos_arg (neg_ne_zero.mpr hz), Complex.cos_arg hz, Complex.neg_re, norm_neg,
      neg_div]
  have hcos_sub : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
  have hnot_open : ¬ (z ≠ 0 ∧ |(z * Complex.exp (-(Real.pi : ℂ) * Complex.I)).arg| <
      Real.pi - θ) ↔ Real.pi - θ ≤ |(-z).arg| := by
    rw [hexp_neg, mul_neg_one]; simp [hz]
  rw [hnot_open, or_iff_right hz]
  constructor
  · intro h
    have hcos_le : Real.cos |(-z).arg| ≤ Real.cos (Real.pi - θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Complex.abs_arg_le_pi _) h
    rw [Real.cos_abs, hcos_neg, hcos_sub] at hcos_le
    have hcos_ge : Real.cos θ ≤ Real.cos |z.arg| := by rw [Real.cos_abs]; linarith
    have harc := Real.arccos_le_arccos hcos_ge
    rwa [Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _),
      Real.arccos_cos hθ₀.le hθ.le] at harc
  · intro h
    have hcos_le : Real.cos θ ≤ Real.cos |z.arg| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.le h
    rw [Real.cos_abs] at hcos_le
    have hcos_neg_le : Real.cos |(-z).arg| ≤ Real.cos (Real.pi - θ) := by
      rw [Real.cos_abs, hcos_neg, hcos_sub]; linarith
    have harc := Real.arccos_le_arccos hcos_neg_le
    rwa [Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _),
      Real.arccos_cos (by linarith) (by linarith)] at harc

private lemma arg_exp_of_abs_le_pi {s : ℝ} (hs : |s| ≤ Real.pi) (hs_neg : s ≠ -Real.pi) :
    (Complex.exp ((s : ℂ) * Complex.I)).arg = s := by
  have hlo : -Real.pi < s := lt_of_le_of_ne (neg_le_of_abs_le hs) hs_neg.symm
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨hlo, le_of_abs_le hs⟩

private lemma exp_mem_openSector_iff {δ : ℝ} (hδ : δ ≤ Real.pi) (ζ : ℂ)
    (hζ : ζ.im ∈ Set.Icc (-δ) δ) :
    Complex.exp ζ ∈ openSector δ ↔ ζ.im ∈ Set.Ioo (-δ) δ := by
  have him_abs : |ζ.im| ≤ δ := abs_le.mpr hζ
  have hexp_eq : Complex.exp ζ =
      ((Real.exp ζ.re : ℝ) : ℂ) * Complex.exp ((ζ.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← re_add_im ζ]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [mem_openSector_iff, and_iff_right (Complex.exp_ne_zero ζ), hexp_eq,
    Complex.arg_ofReal_mul (Real.exp_pos ζ.re)]
  by_cases him_neg : ζ.im = -Real.pi
  · have hδπ : δ = Real.pi := by linarith [hζ.1]
    have hneg_exp : Complex.exp ((ζ.im : ℂ) * Complex.I) = -1 := by
      rw [him_neg]; push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hneg_exp, Complex.arg_neg_one, abs_of_pos Real.pi_pos, hδπ, him_neg]
    simp
  · rw [arg_exp_of_abs_le_pi (him_abs.trans hδ) him_neg, abs_lt, Set.mem_Ioo]

private lemma phragmenLindelof_openSector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {δ C : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ Real.pi) {g : ℂ → E}
    (hgc : ContinuousOn g (closure (openSector δ)))
    (hgd : DifferentiableOn ℂ g (openSector δ))
    (hgb : ∀ z ∈ frontier (openSector δ), ‖g z‖ ≤ C)
    (hgrowth : ∃ ρ < Real.pi / (2 * δ), ∃ B : ℝ,
      g =O[cobounded ℂ ⊓ 𝓟 (openSector δ)] fun z ↦ Real.exp (B * ‖z‖ ^ ρ)) :
    ∀ z ∈ openSector δ, ‖g z‖ ≤ C := by
  intro z hz
  have hmaps : MapsTo Complex.exp (Complex.im ⁻¹' Set.Ioo (-δ) δ) (openSector δ) := fun ζ hζ ↦
    (exp_mem_openSector_iff hδ ζ (Set.Ioo_subset_Icc_self hζ)).mpr hζ
  have hdiff : DiffContOnCl ℂ (g ∘ Complex.exp) (Complex.im ⁻¹' Set.Ioo (-δ) δ) :=
    DiffContOnCl.comp ⟨hgd, hgc⟩ differentiable_exp.diffContOnCl hmaps
  have hbd_end : ∀ s : ℝ, s = -δ ∨ s = δ → ∀ ζ : ℂ, ζ.im = s → ‖g (Complex.exp ζ)‖ ≤ C := by
    intro s hs ζ hζ
    let γ : ℝ → ℂ := fun t ↦ (ζ.re : ℂ) + (t : ℂ) * Complex.I
    have hγs : γ s = ζ := by dsimp only [γ]; rw [← hζ, re_add_im]
    have htend : Tendsto γ (𝓝[Set.Ioo (-δ) δ] s) (𝓝 ζ) := by
      rw [← hγs]
      exact Tendsto.mono_left (Continuous.tendsto (by fun_prop) s) nhdsWithin_le_nhds
    have hmem_ev : ∀ᶠ t : ℝ in 𝓝[Set.Ioo (-δ) δ] s, Complex.exp (γ t) ∈ openSector δ :=
      eventually_nhdsWithin_of_forall fun t ht ↦ hmaps (by simpa [γ, Set.mem_preimage] using ht)
    have hne_bot : (𝓝[Set.Ioo (-δ) δ] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (by linarith)]; rcases hs with rfl | rfl <;> constructor <;> linarith)
    have hexp_cl : Complex.exp ζ ∈ closure (openSector δ) :=
      mem_closure_of_tendsto (Complex.continuous_exp.continuousAt.tendsto.comp htend) hmem_ev
    have hexp_not : Complex.exp ζ ∉ openSector δ := by
      rw [exp_mem_openSector_iff hδ ζ]
      · rcases hs with rfl | rfl <;> simp [hζ]
      · rcases hs with rfl | rfl <;> simp [hζ, hδ₀.le]
    exact hgb _ (by rw [(isOpen_openSector δ).frontier_eq]; exact ⟨hexp_cl, hexp_not⟩)
  have hgrowth_strip : ∃ c < Real.pi / (δ - -δ), ∃ B',
      (g ∘ Complex.exp) =O[comap (_root_.abs ∘ Complex.re) atTop ⊓
        𝓟 (Complex.im ⁻¹' Set.Ioo (-δ) δ)]
        fun ζ ↦ Real.exp (B' * Real.exp (c * |ζ.re|)) := by
    rcases hgrowth with ⟨ρ, hρ, B, hO⟩
    refine ⟨max ρ 0, ?_, max B 0, ?_⟩
    · rw [sub_neg_eq_add, ← two_mul]; exact max_lt hρ (div_pos Real.pi_pos (by positivity))
    · rw [← comap_comap, comap_abs_atTop, comap_sup, inf_sup_right]
      refine IsBigO.sup ?_ ?_
      · have h0_mem : (0 : ℂ) ∈ closure (openSector δ) := by
          rw [closure_openSector_eq_closedSector hδ₀]; exact zero_mem_closedSector δ
        have hc0 : ContinuousWithinAt g (openSector δ) 0 := (hgc 0 h0_mem).mono subset_closure
        refine ((hc0.tendsto.comp
          (tendsto_exp_comap_re_atBot.inf hmaps.tendsto)).isBigO_one ℝ).trans
          (isBigO_of_le _ fun ζ ↦ ?_)
        rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_le_exp_iff]
        exact mul_nonneg (le_max_right B 0) (Real.exp_pos _).le
      · refine (hO.comp_tendsto (tendsto_exp_comap_re_atTop.inf hmaps.tendsto)).trans
          (IsBigO.of_norm_eventuallyLE ?_)
        simp only [EventuallyLE, eventually_inf_principal, eventually_comap, Function.comp_apply,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx ζ hζ _
        rw [Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        have hre_nonneg : 0 ≤ ζ.re := by linarith
        have hexp_le : Real.exp (ζ.re * ρ) ≤ Real.exp (max ρ 0 * |ζ.re|) := by
          rw [abs_of_nonneg hre_nonneg, Real.exp_le_exp, mul_comm ζ.re ρ]
          exact mul_le_mul_of_nonneg_right (le_max_left ρ 0) hre_nonneg
        exact (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hexp_le (le_max_right B 0))
  have hlog_im : (Complex.log z).im ∈ Set.Icc (-δ) δ := by
    rw [Complex.log_im]; exact abs_le.mp ((mem_openSector_iff.mp hz).2.le)
  have hstrip := PhragmenLindelof.horizontal_strip (f := g ∘ Complex.exp) hdiff hgrowth_strip
    (fun ζ hζ ↦ hbd_end (-δ) (Or.inl rfl) ζ hζ)
    (fun ζ hζ ↦ hbd_end δ (Or.inr rfl) ζ hζ) hlog_im.1 hlog_im.2
  simpa [Function.comp_apply, Complex.exp_log (mem_openSector_iff.mp hz).1] using hstrip

/-- **Phragmén–Lindelöf principle in an arbitrary rotated open sector.**
If `f : ℂ → E` is continuous on `closure (rotatedOpenSector α δ)`, complex differentiable on
`rotatedOpenSector α δ` (`0 < δ ≤ π`), bounded by `C` on `frontier (rotatedOpenSector α δ)`, and
satisfies `f =O[cobounded ℂ ⊓ 𝓟 (rotatedOpenSector α δ)] fun z ↦ Real.exp (B * ‖z‖ ^ ρ)` for
some `ρ < π / (2 * δ)` and `B : ℝ`, then `‖f z‖ ≤ C` for every `z ∈ rotatedOpenSector α δ`. -/
theorem phragmenLindelof_rotatedSector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α δ C : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ Real.pi) {f : ℂ → E}
    (hfc : ContinuousOn f (closure (rotatedOpenSector α δ)))
    (hfd : DifferentiableOn ℂ f (rotatedOpenSector α δ))
    (hfb : ∀ z ∈ frontier (rotatedOpenSector α δ), ‖f z‖ ≤ C)
    (hgrowth : ∃ ρ < Real.pi / (2 * δ), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 (rotatedOpenSector α δ)] fun z ↦ Real.exp (B * ‖z‖ ^ ρ)) :
    ∀ z ∈ rotatedOpenSector α δ, ‖f z‖ ≤ C := by
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  let g : ℂ → E := fun w ↦ f (w * u)
  have hmaps_open : MapsTo (fun w : ℂ ↦ w * u) (openSector δ) (rotatedOpenSector α δ) := by
    intro w hw; rw [mem_openSector_iff] at hw
    refine mem_rotatedOpenSector_iff.mpr ⟨mul_ne_zero hw.1 hu_ne, ?_⟩
    have hmul : w * u * Complex.exp (-(α : ℂ) * Complex.I) = w := by
      dsimp only [u]; rw [mul_assoc, ← Complex.exp_add]; simp
    rw [hmul]; exact hw.2
  have hmaps_cl : MapsTo (fun w : ℂ ↦ w * u)
      (closure (openSector δ)) (closure (rotatedOpenSector α δ)) := fun w hw ↦ by
    rw [← rotateHomeomorph_image_openSector α δ, ← (rotateHomeomorph α).image_closure]
    exact mem_image_of_mem _ hw
  have hgc : ContinuousOn g (closure (openSector δ)) :=
    hfc.comp ((continuous_id.mul continuous_const).continuousOn) hmaps_cl
  have hgd : DifferentiableOn ℂ g (openSector δ) :=
    hfd.comp (differentiableOn_id.mul_const u) hmaps_open
  have hgb : ∀ w ∈ frontier (openSector δ), ‖g w‖ ≤ C := fun w hw ↦ by
    have hw_fr : w * u ∈ frontier (rotatedOpenSector α δ) := by
      rw [← rotateHomeomorph_image_openSector α δ, ← (rotateHomeomorph α).image_frontier]
      exact mem_image_of_mem _ hw
    exact hfb (w * u) hw_fr
  have hgrowth_g : ∃ ρ < Real.pi / (2 * δ), ∃ B : ℝ,
      g =O[cobounded ℂ ⊓ 𝓟 (openSector δ)] fun w ↦ Real.exp (B * ‖w‖ ^ ρ) := by
    rcases hgrowth with ⟨ρ, hρ, B, hO⟩
    refine ⟨ρ, hρ, B, ?_⟩
    have ht : Tendsto (fun w : ℂ ↦ w * u) (cobounded ℂ ⊓ 𝓟 (openSector δ))
        (cobounded ℂ ⊓ 𝓟 (rotatedOpenSector α δ)) :=
      tendsto_inf.mpr ⟨(tendsto_mul_right_cobounded hu_ne).mono_left inf_le_left,
        hmaps_open.tendsto.mono_left inf_le_right⟩
    exact (hO.comp_tendsto ht).congr_right fun w ↦ by simp [hu_norm]
  intro z hz
  have hle := phragmenLindelof_openSector hδ₀ hδ hgc hgd hgb hgrowth_g _
    (mul_exp_neg_mem_openSector_iff.mpr hz)
  have hmul : z * Complex.exp (-(α : ℂ) * Complex.I) * u = z := by
    dsimp only [u]; rw [mul_assoc, ← Complex.exp_add]; simp
  simpa only [g, hmul] using hle

end RotatedSectors

/-! ### Carathéodory growth bounds on sectors -/

section CaratheodorySector

private lemma re_pos_of_im_zero_of_abs_arg_lt_pi {w : ℂ} (hw0 : w ≠ 0)
    (hw : |w.arg| < Real.pi) (him : w.im = 0) : 0 < w.re := by
  rcases lt_trichotomy w.re 0 with hlt | heq | hgt
  · exfalso; rw [Complex.arg_eq_pi_iff.mpr ⟨hlt, him⟩, abs_of_pos Real.pi_pos] at hw; linarith
  · exact False.elim (hw0 (Complex.ext heq him))
  · exact hgt

private lemma re_div_norm_lt_add_ofReal {w : ℂ} {a : ℝ} (ha : 0 < a) (hw : w.im ≠ 0) :
    w.re / ‖w‖ < (a + w.re) / ‖(a : ℂ) + w‖ := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hw (by simp [h])
  have haw0 : 0 < ‖(a : ℂ) + w‖ := norm_pos_iff.mpr fun h ↦ hw (by
    simpa using congrArg Complex.im h)
  rw [div_lt_div_iff₀ hw0 haw0]
  have hsq1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq2 : ‖(a : ℂ) + w‖ ^ 2 = (a + w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hwim2 : 0 < w.im ^ 2 := sq_pos_of_ne_zero hw
  rcases lt_or_ge w.re 0 with hwr | hwr
  · rcases le_or_gt 0 (a + w.re) with haw | haw
    · nlinarith
    · have h1 : ((a + w.re) * ‖w‖) ^ 2 < (w.re * ‖(a : ℂ) + w‖) ^ 2 := by
        rw [mul_pow, mul_pow, hsq1, hsq2]
        nlinarith [mul_pos (mul_pos ha (show 0 < -(a + 2 * w.re) by linarith)) hwim2]
      have hneg_sum : (a + w.re) * ‖w‖ + w.re * ‖(a : ℂ) + w‖ < 0 :=
        add_neg (mul_neg_of_neg_of_pos haw hw0) (mul_neg_of_neg_of_pos hwr haw0)
      nlinarith
  · have h1 : (w.re * ‖(a : ℂ) + w‖) ^ 2 < ((a + w.re) * ‖w‖) ^ 2 := by
      rw [mul_pow, mul_pow, hsq1, hsq2]
      nlinarith [mul_pos (mul_pos ha (show 0 < a + 2 * w.re by linarith)) hwim2]
    have hpos_sum : 0 < w.re * ‖(a : ℂ) + w‖ + (a + w.re) * ‖w‖ := by positivity
    nlinarith

private lemma add_ofReal_mem_sector_and_norm_ge {α a : ℝ} (hα₀ : 0 < α) (hα : α < Real.pi)
    (ha : 0 < a) {w : ℂ} (hw0 : w ≠ 0) (hw : |w.arg| < α) :
    (a : ℂ) + w ≠ 0 ∧ |((a : ℂ) + w).arg| < α ∧
      a * min 1 (Real.sin (Real.pi - α)) ≤ ‖(a : ℂ) + w‖ := by
  have haw_ne : (a : ℂ) + w ≠ 0 := by
    by_cases him : w.im = 0
    · have hre_pos := re_pos_of_im_zero_of_abs_arg_lt_pi hw0 (hw.trans hα) him
      intro h0; have hre := congrArg Complex.re h0; simp only [add_re, ofReal_re, zero_re] at hre
      linarith
    · intro h0; have him0 := congrArg Complex.im h0
      simp only [add_im, ofReal_im, zero_im, zero_add] at him0; exact him him0
  refine ⟨haw_ne, ?_, ?_⟩
  · by_cases him : w.im = 0
    · have hre_pos := re_pos_of_im_zero_of_abs_arg_lt_pi hw0 (hw.trans hα) him
      have harg0 : ((a : ℂ) + w).arg = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [him]⟩
      simpa [harg0] using hα₀
    · have hcos_lt : Real.cos α < w.re / ‖w‖ := by
        rw [← Complex.cos_arg hw0, ← Real.cos_abs w.arg]
        exact Real.strictAntiOn_cos ⟨abs_nonneg _, hw.le.trans hα.le⟩ ⟨hα₀.le, hα.le⟩ hw
      have hratio : Real.cos α < ((a : ℂ) + w).re / ‖(a : ℂ) + w‖ := by
        simpa using hcos_lt.trans (re_div_norm_lt_add_ofReal ha him)
      rw [abs_arg_eq_arccos_of_ne_zero haw_ne]
      have hle_one : ((a : ℂ) + w).re / ‖(a : ℂ) + w‖ ≤ 1 :=
        (div_le_one (norm_pos_iff.mpr haw_ne)).mpr (Complex.re_le_norm _)
      simpa [Real.arccos_cos hα₀.le hα.le] using Real.strictAntiOn_arccos
        ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩
        ⟨(Real.neg_one_le_cos α).trans hratio.le, hle_one⟩ hratio
  · by_cases hre : 0 ≤ w.re
    · exact (mul_le_of_le_one_right ha.le (min_le_left _ _)).trans
        ((by simp [hre] : a ≤ ((a : ℂ) + w).re).trans (Complex.re_le_norm _))
    · push Not at hre
      have hcos_neg : Real.cos w.arg < 0 := by
        rw [Complex.cos_arg hw0]; exact div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hw0)
      have harg_gt : Real.pi / 2 < |w.arg| := by
        rw [← Real.cos_abs] at hcos_neg; by_contra hle; push Not at hle
        have hcn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], hle⟩
        linarith
      have hsin_le : Real.sin (Real.pi - α) ≤ |Real.sin w.arg| := by
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi w),
          ← Real.sin_pi_sub |w.arg|]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsq : ‖(a : ℂ) + w‖ ^ 2 = a ^ 2 * Real.sin w.arg ^ 2 +
          (a * Real.cos w.arg + ‖w‖) ^ 2 := by
        have hns : ‖(a : ℂ) + w‖ ^ 2 = (a + w.re) ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        have hre_eq : w.re = ‖w‖ * Real.cos w.arg := by rw [Complex.norm_mul_cos_arg]
        have him_eq : w.im = ‖w‖ * Real.sin w.arg := by rw [Complex.norm_mul_sin_arg]
        have hsc := Real.sin_sq_add_cos_sq w.arg
        rw [hns, hre_eq, him_eq]; nlinarith [sq_nonneg a, sq_nonneg ‖w‖]
      have hsin_pos : 0 < Real.sin (Real.pi - α) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsq_ge : (a * Real.sin (Real.pi - α)) ^ 2 ≤ ‖(a : ℂ) + w‖ ^ 2 := by
        rw [hsq, mul_pow]
        have hsin_sq : Real.sin (Real.pi - α) ^ 2 ≤ Real.sin w.arg ^ 2 := by
          nlinarith [sq_abs (Real.sin w.arg)]
        nlinarith [sq_nonneg a, sq_nonneg (a * Real.cos w.arg + ‖w‖)]
      have hle_sin : a * Real.sin (Real.pi - α) ≤ ‖(a : ℂ) + w‖ := by
        nlinarith [norm_nonneg ((a : ℂ) + w)]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans hle_sin

private lemma sin_sub_gt_mul_sin_of_Ioc {α r t : ℝ} (hα₀ : 0 < α) (hα : α < Real.pi)
    (hr : r ≤ 1 / 2) (ht₀ : 0 < t) (ht : t ≤ α / 2) :
    r * Real.sin α < Real.sin (α - t) := by
  have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ hα
  have hsin_half_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half_lt : Real.cos (α / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhalf_lt : (1 / 2 : ℝ) * Real.sin α < Real.sin (α / 2) := by
    have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      simpa [mul_div_cancel₀] using Real.sin_two_mul (α / 2)
    rw [h2]; nlinarith
  have hr_le : r * Real.sin α ≤ (1 / 2 : ℝ) * Real.sin α :=
    mul_le_mul_of_nonneg_right hr hsin_α_pos.le
  rcases le_or_gt (α - t) (Real.pi / 2) with hpi2 | hpi2
  · exact (hr_le.trans_lt hhalf_lt).trans_le
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi2 (by linarith))
  · have hmono : Real.sin α ≤ Real.sin (α - t) := by
      rw [← Real.sin_pi_sub α, ← Real.sin_pi_sub (α - t)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith

private lemma cos_lt_div_sqrt_of_lt {x y s c : ℝ} (hs : 0 < s) (hy : 0 < y)
    (hsc : c ^ 2 + s ^ 2 = 1) (hxy : y * c < x * s) :
    c < x / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hsq_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsqrt_sq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hsq_pos.le
  rw [lt_div_iff₀ hsqrt_pos]
  rcases le_or_gt 0 c with hc | hc
  · have hx_pos : 0 < x := by nlinarith
    have hsq1 : (y * c) ^ 2 < (x * s) ^ 2 := pow_lt_pow_left₀ hxy (by positivity) two_ne_zero
    have hsq2 : (c * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 < x ^ 2 := by rw [mul_pow, hsqrt_sq]; nlinarith
    have hpos_sum : 0 < c * Real.sqrt (x ^ 2 + y ^ 2) + x := by positivity
    nlinarith
  · rcases le_or_gt 0 x with hx | hx
    · exact (mul_neg_of_neg_of_pos hc hsqrt_pos).trans_le hx
    · have hxy_neg : -(x * s) < -(y * c) := neg_lt_neg hxy
      have hsq1 : (-(x * s)) ^ 2 < (-(y * c)) ^ 2 :=
        pow_lt_pow_left₀ hxy_neg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hs.le))
          two_ne_zero
      have hsq2 : (-x) ^ 2 < (-(c * Real.sqrt (x ^ 2 + y ^ 2))) ^ 2 := by
        rw [neg_sq, neg_sq, mul_pow, hsqrt_sq]; nlinarith
      have hpos_sum : 0 < (-x) + -(c * Real.sqrt (x ^ 2 + y ^ 2)) := by
        linarith [mul_neg_of_neg_of_pos hc hsqrt_pos]
      nlinarith

private lemma exists_sub_ofReal_abs_arg_le {α : ℝ} (hα₀ : 0 < α) (hα : α < Real.pi) :
    ∃ α₀ : ℝ, 0 ≤ α₀ ∧ α₀ < α ∧ ∀ {a : ℝ} {z : ℂ},
      0 < a → 2 * a ≤ ‖z‖ → |z.arg| ≤ α / 2 →
      z - (a : ℂ) ≠ 0 ∧ |(z - (a : ℂ)).arg| ≤ α₀ ∧
        a ≤ ‖z - (a : ℂ)‖ ∧ ‖z - (a : ℂ)‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    (Real.cos p.2 - p.1) / Real.sqrt ((Real.cos p.2 - p.1) ^ 2 + Real.sin p.2 ^ 2)
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (α / 2)
  have hden_pos : ∀ p ∈ K, 0 < (Real.cos p.2 - p.1) ^ 2 + Real.sin p.2 ^ 2 := fun p hp ↦ by
    have h1 : 1 / 2 ≤ ‖Complex.exp ((p.2 : ℂ) * Complex.I) - (p.1 : ℂ)‖ := by
      have h := norm_sub_norm_le (Complex.exp ((p.2 : ℂ) * Complex.I)) (p.1 : ℂ)
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hp.1.1] at h
      linarith [hp.1.2]
    have hsq : ‖Complex.exp ((p.2 : ℂ) * Complex.I) - (p.1 : ℂ)‖ ^ 2 =
        (Real.cos p.2 - p.1) ^ 2 + Real.sin p.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
      simp [Complex.sub_re, Complex.sub_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, sq]
    nlinarith
  have hcont : ContinuousOn Φ K := fun p hp ↦ ContinuousAt.continuousWithinAt <|
    ((Real.continuous_cos.comp continuous_snd).sub continuous_fst).continuousAt.div
      (((((Real.continuous_cos.comp continuous_snd).sub continuous_fst).pow 2).add
        ((Real.continuous_sin.comp continuous_snd).pow 2)).sqrt.continuousAt)
      (ne_of_gt (Real.sqrt_pos.mpr (hden_pos p hp)))
  obtain ⟨p₀, hp₀, hp₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by linarith⟩⟩ hcont
  let c₀ : ℝ := Φ p₀
  have hc₀_gt : Real.cos α < c₀ := by
    rcases hp₀ with ⟨⟨hr0, hr1⟩, ⟨ht0, ht1⟩⟩
    dsimp only [c₀, Φ]
    rcases hr0.eq_or_lt with hr_eq | hr_pos
    · rw [← hr_eq, sub_zero, Real.cos_sq_add_sin_sq, Real.sqrt_one, div_one]
      exact Real.strictAntiOn_cos ⟨ht0, ht1.trans (by linarith)⟩ ⟨hα₀.le, hα.le⟩ (by linarith)
    · rcases ht0.eq_or_lt with ht_eq | ht_pos
      · rw [← ht_eq, Real.cos_zero, Real.sin_zero]
        norm_num [Real.sqrt_sq (show 0 ≤ 1 - p₀.1 by linarith)]
        rw [div_self (by linarith), ← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα₀.le, hα.le⟩ hα₀
      · have hsin_sub := sin_sub_gt_mul_sin_of_Ioc hα₀ hα hr1 ht_pos ht1
        rw [Real.sin_sub] at hsin_sub
        exact cos_lt_div_sqrt_of_lt (Real.sin_pos_of_pos_of_lt_pi hα₀ hα)
          (Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith))
          (Real.cos_sq_add_sin_sq α) (by linarith)
  have hc₀_le : c₀ ≤ 1 := by
    have h00 : Φ (0, 0) = 1 := by simp [Φ]
    exact h00 ▸ hp₀_min ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by linarith⟩⟩
  refine ⟨Real.arccos c₀, Real.arccos_nonneg c₀, ?_, ?_⟩
  · simpa [Real.arccos_cos hα₀.le hα.le] using Real.strictAntiOn_arccos
      ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩
      ⟨(Real.neg_one_le_cos α).trans hc₀_gt.le, hc₀_le⟩ hc₀_gt
  · intro a z ha hz_norm hz_arg
    have hz_pos : 0 < ‖z‖ := by linarith
    have hw_low : a ≤ ‖z - (a : ℂ)‖ := by
      have h1 := norm_sub_norm_le z (a : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at h1; linarith
    have hw_ne : z - (a : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ha hw_low)
    have hw_up : ‖z - (a : ℂ)‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
      have h1 := norm_sub_le z (a : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at h1; linarith
    have hmin : c₀ ≤ Φ (a / ‖z‖, |z.arg|) := hp₀_min
      ⟨⟨div_nonneg ha.le hz_pos.le, (div_le_iff₀ hz_pos).mpr (by linarith)⟩,
        ⟨abs_nonneg _, hz_arg⟩⟩
    have hphi_eq : Φ (a / ‖z‖, |z.arg|) = (z - (a : ℂ)).re / ‖z - (a : ℂ)‖ := by
      have hre_z : z.re = ‖z‖ * Real.cos |z.arg| := by
        rw [Real.cos_abs, Complex.norm_mul_cos_arg]
      have him_sq : z.im ^ 2 = (‖z‖ * Real.sin |z.arg|) ^ 2 := by
        rw [mul_pow, ← Complex.norm_mul_sin_arg z, mul_pow]
        rcases abs_cases z.arg with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hsq_z : ‖z - (a : ℂ)‖ ^ 2 =
          ‖z‖ ^ 2 * ((Real.cos |z.arg| - a / ‖z‖) ^ 2 + Real.sin |z.arg| ^ 2) := by
        have h1 : ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        rw [h1, hre_z, him_sq]; field_simp [hz_pos.ne']
      have hsqrt_eq : Real.sqrt ((Real.cos |z.arg| - a / ‖z‖) ^ 2 + Real.sin |z.arg| ^ 2) =
          ‖z - (a : ℂ)‖ / ‖z‖ := by
        rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) hz_pos.le), div_pow, hsq_z,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 hz_pos.ne')]
      dsimp only [Φ]; rw [hsqrt_eq, Complex.sub_re, Complex.ofReal_re, hre_z]
      field_simp [hz_pos.ne', (norm_pos_iff.mpr hw_ne).ne']
    refine ⟨hw_ne, ?_, hw_low, hw_up⟩
    rw [abs_arg_eq_arccos_of_ne_zero hw_ne]
    exact Real.arccos_le_arccos (hphi_eq ▸ hmin)

private lemma sq_norm_add_one_sub_sq_norm_sub_one (ζ : ℂ) :
    ‖ζ + 1‖ ^ 2 - ‖ζ - 1‖ ^ 2 = 4 * ζ.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, sub_re, one_re,
    add_im, sub_im, one_im]
  ring

/-- **Carathéodory sector growth bound.** If `f : ℂ → ℂ` is complex differentiable on
`{z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α}` (`0 ≤ R₀`, `0 < α < π`) with `0 ≤ (f z).re` there, then
there exists `C > 0` such that `‖f z‖ ≤ C * ‖z‖ ^ (π / (2 * α))` for every `z` with
`2 * (R₀ + 1) / min 1 (Real.sin (Real.pi - α)) ≤ ‖z‖` and `|z.arg| ≤ α / 2`. -/
theorem exists_norm_le_pow_of_re_nonneg_on_sector {R₀ α : ℝ} (hR₀ : 0 ≤ R₀) (hα₀ : 0 < α)
    (hα : α < Real.pi) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f {z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α})
    (hre : ∀ z ∈ ({z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α} : Set ℂ), 0 ≤ (f z).re) :
    ∃ C > 0, ∀ z ∈ ({z : ℂ |
        2 * (R₀ + 1) / min 1 (Real.sin (Real.pi - α)) ≤ ‖z‖ ∧ |z.arg| ≤ α / 2} : Set ℂ),
      ‖f z‖ ≤ C * ‖z‖ ^ (Real.pi / (2 * α)) := by
  let m : ℝ := min 1 (Real.sin (Real.pi - α))
  have hm_pos : 0 < m :=
    lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  let a : ℝ := (R₀ + 1) / m
  have ha_ge_one : 1 ≤ a := (one_le_div hm_pos).mpr (by
    have hm_le : m ≤ 1 := min_le_left _ _; linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge_one
  let p : ℝ := 2 * α / Real.pi
  let q : ℝ := Real.pi / (2 * α)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p * q = 1 := by dsimp only [p, q]; field_simp
  have hmaps_rhp : ∀ ζ : ℂ, 0 < ζ.re →
      (a : ℂ) + ζ ^ (p : ℂ) ∈ ({z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α} : Set ℂ) := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
    have hζ_arg : |ζ.arg| < Real.pi / 2 := abs_lt.mpr
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hζ),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hζ)⟩
    have hpow_ne : ζ ^ (p : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hζ0]; exact Complex.exp_ne_zero _
    have hpow_arg : |(ζ ^ (p : ℂ)).arg| < α := by
      rw [Complex.cpow_def_of_ne_zero hζ0]
      have him : (Complex.log ζ * (p : ℂ)).im = p * ζ.arg := by simp [Complex.log_im, mul_comm]
      have him_abs : |p * ζ.arg| < α := by
        rw [abs_mul, abs_of_pos hp_pos]
        calc p * |ζ.arg| < (2 * α / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left hζ_arg hp_pos
          _ = α := by field_simp
      have him_lt_pi : |p * ζ.arg| < Real.pi := him_abs.trans hα
      have hexp_eq : Complex.exp (Complex.log ζ * (p : ℂ)) =
          ((Real.exp (Complex.log ζ * (p : ℂ)).re : ℝ) : ℂ) *
            Complex.exp (((p * ζ.arg : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← re_add_im (Complex.log ζ * (p : ℂ)), him]
        rw [Complex.exp_add, Complex.ofReal_exp]
      rw [hexp_eq, Complex.arg_ofReal_mul (Real.exp_pos _),
        arg_exp_of_abs_le_pi him_lt_pi.le (ne_of_gt (neg_lt_of_abs_lt him_lt_pi))]
      exact him_abs
    obtain ⟨_, harg_add, hnorm_add⟩ :=
      add_ofReal_mem_sector_and_norm_ge hα₀ hα ha_pos hpow_ne hpow_arg
    refine ⟨?_, harg_add⟩
    calc R₀ < R₀ + 1 := by linarith
      _ = a * m := by dsimp only [a]; field_simp [hm_pos.ne']
      _ ≤ ‖(a : ℂ) + ζ ^ (p : ℂ)‖ := hnorm_add
  let g : ℂ → ℂ := fun ζ ↦ f ((a : ℂ) + ζ ^ (p : ℂ))
  have hg_diff : DifferentiableOn ℂ g {ζ : ℂ | 0 < ζ.re} := fun ζ hζ ↦ by
    have hcpow : DifferentiableAt ℂ (fun ξ : ℂ ↦ (a : ℂ) + ξ ^ (p : ℂ)) ζ :=
      (differentiableAt_id.cpow_const (Or.inl hζ)).const_add (a : ℂ)
    have hopen : IsOpen {z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α} := by
      have heq : ({z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < α} : Set ℂ) = truncatedSector α R₀ := by
        ext z; simp only [Set.mem_ofPred_eq, mem_truncatedSector_iff, mem_openSector_iff]
        exact ⟨fun ⟨hr, ha⟩ ↦ ⟨hr, norm_pos_iff.mp (hR₀.trans_lt hr), ha⟩,
          fun ⟨hr, _, ha⟩ ↦ ⟨hr, ha⟩⟩
      rw [heq]; exact isOpen_truncatedSector α R₀
    exact ((hfd.differentiableAt (hopen.mem_nhds (hmaps_rhp ζ hζ))).comp
      ζ hcpow).differentiableWithinAt
  let F : ℂ → ℂ := fun u ↦ g (cayleyCaratheodoryKernel u)
  let F₀ : ℂ → ℂ := fun u ↦ F u - ((F 0).im : ℂ) * Complex.I
  have hF₀_cara : IsCaratheodoryOnDisc F₀ := by
    rw [isCaratheodoryOnDisc_iff]
    have hκ_maps : MapsTo cayleyCaratheodoryKernel (ball (0 : ℂ) 1) {ζ : ℂ | 0 < ζ.re} :=
      fun u hu ↦ isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hu
    refine ⟨(hg_diff.comp (isCaratheodoryOnDisc_iff.mp
      isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1 hκ_maps).sub (differentiableOn_const _),
      fun u hu ↦ by simpa [F₀, F] using hre _ (hmaps_rhp _ (hκ_maps hu))⟩
  obtain ⟨α₀, hα₀_nonneg, hα₀_lt, hsub_bound⟩ := exists_sub_ofReal_abs_arg_le hα₀ hα
  have hcos_pos : 0 < Real.cos (q * α₀) := Real.cos_pos_of_mem_Ioo ⟨by
    have hqα : 0 ≤ q * α₀ := mul_nonneg hq_pos.le hα₀_nonneg; linarith, by
    calc q * α₀ < (Real.pi / (2 * α)) * α := mul_lt_mul_of_pos_left hα₀_lt hq_pos
      _ = Real.pi / 2 := by field_simp⟩
  let C₀ : ℝ := 4 * ‖F 0‖ / Real.cos (q * α₀) * (3 / 2 : ℝ) ^ q
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
  rcases hz with ⟨hz_norm, hz_arg⟩
  obtain ⟨hw_ne, hw_arg, hw_ge_a, hw_le⟩ :=
    hsub_bound ha_pos (by dsimp only [a]; rwa [← mul_div_assoc]) hz_arg
  let w : ℂ := z - (a : ℂ)
  let ζ : ℂ := w ^ (q : ℂ)
  have hlogw_lt_pi2 : |q * w.arg| < Real.pi / 2 := by
    calc |q * w.arg| = q * |w.arg| := by rw [abs_mul, abs_of_pos hq_pos]
      _ ≤ q * α₀ := mul_le_mul_of_nonneg_left hw_arg hq_pos.le
      _ < (Real.pi / (2 * α)) * α := mul_lt_mul_of_pos_left hα₀_lt hq_pos
      _ = Real.pi / 2 := by field_simp
  have hlogw_lt_pi : |q * w.arg| < Real.pi := hlogw_lt_pi2.trans (by linarith [Real.pi_pos])
  have hζ_def : ζ = Complex.exp (Complex.log w * (q : ℂ)) := Complex.cpow_def_of_ne_zero hw_ne _
  have hlog_ζ : Complex.log ζ = Complex.log w * (q : ℂ) := by
    rw [hζ_def]; refine Complex.log_exp ?_ ?_ <;>
      · have him : (Complex.log w * (q : ℂ)).im = q * w.arg := by simp [Complex.log_im, mul_comm]
        rw [him]; linarith [(abs_lt.mp hlogw_lt_pi).1, (abs_lt.mp hlogw_lt_pi).2]
  have ha_plus_ζ : (a : ℂ) + ζ ^ (p : ℂ) = z := by
    have hζ_ne : ζ ≠ 0 := by rw [hζ_def]; exact Complex.exp_ne_zero _
    rw [Complex.cpow_def_of_ne_zero hζ_ne, hlog_ζ, mul_assoc, ← Complex.ofReal_mul,
      show q * p = 1 by rw [mul_comm, hpq], Complex.ofReal_one, mul_one, Complex.exp_log hw_ne]
    simp
  have hζ_arg : |ζ.arg| ≤ q * α₀ := by
    have harg_eq : ζ.arg = q * w.arg := by
      rw [← Complex.log_im, hlog_ζ]; simp [Complex.log_im, mul_comm]
    rw [harg_eq, abs_mul, abs_of_pos hq_pos]; exact mul_le_mul_of_nonneg_left hw_arg hq_pos.le
  have hqα_lt : q * α₀ < Real.pi / 2 := by
    calc q * α₀ < (Real.pi / (2 * α)) * α := mul_lt_mul_of_pos_left hα₀_lt hq_pos
      _ = Real.pi / 2 := by field_simp
  have hζ_re_ge : Real.cos (q * α₀) * ‖ζ‖ ≤ ζ.re := by
    rw [← Complex.norm_mul_cos_arg ζ, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ζ)
    rw [← Real.cos_abs ζ.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hqα_lt.le.trans (half_le_self Real.pi_pos.le)) hζ_arg
  have hζ_norm : ‖ζ‖ = ‖w‖ ^ q := Complex.norm_cpow_real w q
  have hζ_ge_one : 1 ≤ ‖ζ‖ := hζ_norm ▸ Real.one_le_rpow (ha_ge_one.trans hw_ge_a) hq_pos.le
  have hζ_re_pos : 0 < ζ.re := lt_of_lt_of_le (by positivity) hζ_re_ge
  let u : ℂ := (ζ - 1) / (ζ + 1)
  have hζ_add_ne : ζ + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hu_ball : u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hζ_add_ne)]
    nlinarith [sq_norm_add_one_sub_sq_norm_sub_one ζ,
      norm_nonneg (ζ - 1), norm_pos_iff.mpr hζ_add_ne]
  have hκ_u : cayleyCaratheodoryKernel u = ζ := by
    rw [cayleyCaratheodoryKernel_apply]; dsimp only [u]; field_simp [hζ_add_ne]; ring
  have hF_bound := hF₀_cara.norm_le_re_zero_mul_one_add_div_one_sub (by simp [F₀]) hu_ball
  have hF_norm : ‖F u‖ ≤ ‖F 0‖ * (1 + (1 + ‖u‖) / (1 - ‖u‖)) := by
    have htri := norm_add_le (F₀ u) (((F 0).im : ℂ) * Complex.I)
    have him_norm : ‖((F 0).im : ℂ) * Complex.I‖ ≤ ‖F 0‖ := by
      simpa [norm_mul, Complex.norm_I] using Complex.abs_im_le_norm (F 0)
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
    have hpos_div : 0 ≤ (1 + ‖u‖) / (1 - ‖u‖) := div_nonneg (by positivity) (by linarith)
    have hF0_re : (F₀ 0).re = (F 0).re := by simp [F₀]
    rw [hF0_re] at hF_bound
    nlinarith [Complex.re_le_norm (F 0), show ‖F u‖ ≤ ‖F₀ u‖ + ‖((F 0).im : ℂ) * Complex.I‖ by
      simpa [F₀] using htri]
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
  have h1u_sq : 1 - ‖u‖ ^ 2 = 4 * ζ.re / ‖ζ + 1‖ ^ 2 := by
    dsimp only [u]; rw [norm_div, div_pow]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ_add_ne)]
    linarith [sq_norm_add_one_sub_sq_norm_sub_one ζ]
  have hdiv_bound : 1 + (1 + ‖u‖) / (1 - ‖u‖) ≤ ‖ζ + 1‖ ^ 2 / ζ.re := by
    have h1u_pos : 0 < 1 - ‖u‖ := by linarith
    have h1u2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    calc 1 + (1 + ‖u‖) / (1 - ‖u‖) = 2 * (1 + ‖u‖) / ((1 - ‖u‖) * (1 + ‖u‖)) := by
          field_simp [h1u_pos.ne', (by linarith [norm_nonneg u] : 0 < 1 + ‖u‖).ne']; ring
      _ ≤ 4 / (1 - ‖u‖ ^ 2) := by
          rw [show (1 - ‖u‖) * (1 + ‖u‖) = 1 - ‖u‖ ^ 2 by ring]; gcongr; linarith
      _ = ‖ζ + 1‖ ^ 2 / ζ.re := by rw [h1u_sq]; field_simp [hζ_re_pos.ne']
  have hζ1_bound : ‖ζ + 1‖ ^ 2 / ζ.re ≤ (4 / Real.cos (q * α₀)) * ‖ζ‖ := by
    have hnorm1 : ‖ζ + 1‖ ≤ 2 * ‖ζ‖ := by
      have := norm_add_le ζ 1; simp only [norm_one] at this; linarith
    calc ‖ζ + 1‖ ^ 2 / ζ.re ≤ (2 * ‖ζ‖) ^ 2 / (Real.cos (q * α₀) * ‖ζ‖) := by gcongr
      _ = (4 / Real.cos (q * α₀)) * ‖ζ‖ := by
          field_simp [hcos_pos.ne', (lt_of_lt_of_le zero_lt_one hζ_ge_one).ne']; ring
  have hζ_le_z : ‖ζ‖ ≤ (3 / 2 : ℝ) ^ q * ‖z‖ ^ q := by
    rw [hζ_norm, ← Real.mul_rpow (by norm_num) (norm_nonneg z)]
    exact Real.rpow_le_rpow (norm_nonneg w) hw_le hq_pos.le
  rw [show f z = F u by dsimp only [F, g]; rw [hκ_u, ha_plus_ζ]]
  calc ‖F u‖ ≤ ‖F 0‖ * (1 + (1 + ‖u‖) / (1 - ‖u‖)) := hF_norm
    _ ≤ ‖F 0‖ * ((4 / Real.cos (q * α₀)) * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left (hdiv_bound.trans hζ1_bound) (norm_nonneg _)
    _ ≤ ‖F 0‖ * ((4 / Real.cos (q * α₀)) * ((3 / 2 : ℝ) ^ q * ‖z‖ ^ q)) := by gcongr
    _ = C₀ * ‖z‖ ^ q := by dsimp only [C₀]; ring
    _ ≤ max C₀ 1 * ‖z‖ ^ q := by gcongr; exact le_max_left _ _

end CaratheodorySector

/-! ### Entire functions of sub-half order mapping into a sector -/

section SubHalfOrderPolynomial

/-- **Polynomial rigidity for entire functions of order `< 1 / 2` mapping an open sector into a
strict closed sector.** If `φ : ℂ → ℂ` is entire (`Differentiable ℂ φ`), satisfies
`∃ A < (1 / 2 : ℝ), TauCeti.OrderLE φ A`, and maps `{z ∈ openSector γ | R₀ < ‖z‖}` (`γ > 0`,
`R₀ ≥ 0`) into `closedSector ϖ` (`0 ≤ ϖ < π / 2`), then `φ` is a polynomial:
`∃ P : Polynomial ℂ, ∀ z, φ z = P.eval z`. -/
theorem exists_polynomial_of_orderLE_lt_half_mapsTo_sector {φ : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) (horder : ∃ A < (1 / 2 : ℝ), TauCeti.OrderLE φ A)
    {γ ϖ R₀ : ℝ} (hγ : 0 < γ) (_hϖ₀ : 0 ≤ ϖ) (hϖ : ϖ < Real.pi / 2) (hR₀ : 0 ≤ R₀)
    (hmaps : ∀ z ∈ openSector γ, R₀ < ‖z‖ → φ z ∈ closedSector ϖ) :
    ∃ P : Polynomial ℂ, ∀ z, φ z = P.eval z := by
  let γ' : ℝ := min γ (Real.pi / 2)
  have hγ'_pos : 0 < γ' := lt_min hγ Real.pi_div_two_pos
  have hγ'_lt_pi : γ' < Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  have hre_nonneg : ∀ z ∈ ({z : ℂ | R₀ < ‖z‖ ∧ |z.arg| < γ'} : Set ℂ), 0 ≤ (φ z).re := by
    intro z hz
    have hz_open : z ∈ openSector γ := openSector_mono (min_le_left _ _)
      (mem_openSector_iff.mpr ⟨norm_pos_iff.mp (hR₀.trans_lt hz.1), hz.2⟩)
    rcases mem_closedSector_iff.mp (hmaps z hz_open hz.1) with h0 | harg
    · simp [h0]
    · rw [← Complex.norm_mul_cos_arg (φ z)]
      have harg_le := abs_le.mp (harg.trans hϖ.le)
      exact mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨harg_le.1, harg_le.2⟩)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_le_pow_of_re_nonneg_on_sector hR₀ hγ'_pos hγ'_lt_pi
    hφ.differentiableOn hre_nonneg
  let R_thresh : ℝ := 2 * (R₀ + 1) / min 1 (Real.sin (Real.pi - γ'))
  let R₁ : ℝ := max 2 R_thresh
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let N : ℕ := Nat.ceil (Real.pi / (2 * γ'))
  have hN_ge : Real.pi / (2 * γ') ≤ (N : ℝ) := Nat.le_ceil _
  let δ : ℝ := Real.pi - γ' / 2
  have hδ₀ : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < Real.pi := by dsimp only [δ]; linarith
  let g : ℂ → ℂ := fun z ↦ φ z / (z - 1) ^ N
  have h1_notMem_compl : ∀ z ∈ closure (rotatedOpenSector Real.pi δ), z - 1 ≠ 0 := fun z hz h0 ↦ by
    have hz1 : z = 1 := sub_eq_zero.mp h0
    subst hz1
    rw [closure_rotatedOpenSector_eq_rotatedClosedSector Real.pi hδ₀,
      mem_rotatedClosedSector_iff] at hz
    rcases hz with h1 | harg
    · exact one_ne_zero h1
    · have hexp_neg : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [one_mul, hexp_neg, Complex.arg_neg_one, abs_of_pos Real.pi_pos] at harg
      linarith
  have hg_cont : ContinuousOn g (closure (rotatedOpenSector Real.pi δ)) := fun z hz ↦
    ((hφ.continuous.continuousAt).div (((continuous_id.sub continuous_const).pow N).continuousAt)
      (pow_ne_zero N (h1_notMem_compl z hz))).continuousWithinAt
  have hg_diff : DifferentiableOn ℂ g (rotatedOpenSector Real.pi δ) := fun z hz ↦
    ((hφ z).div ((differentiableAt_id.sub_const 1).pow N)
      (pow_ne_zero N (h1_notMem_compl z (subset_closure hz)))).differentiableWithinAt
  let K : Set ℂ := closedBall (0 : ℂ) R₁ ∩ closure (rotatedOpenSector Real.pi δ)
  have h0_K : (0 : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr (by simpa using hR₁_pos.le), by
    rw [closure_rotatedOpenSector_eq_rotatedClosedSector Real.pi hδ₀]
    exact mem_rotatedClosedSector_iff.mpr (Or.inl rfl)⟩
  obtain ⟨z₀, _, hz₀_max⟩ := ((isCompact_closedBall (0 : ℂ) R₁).inter_right
    isClosed_closure).exists_isMaxOn ⟨0, h0_K⟩ (hg_cont.norm.mono inter_subset_right)
  let M : ℝ := max ‖g z₀‖ (C₁ * 2 ^ N)
  have hsector_pow_bound : ∀ z : ℂ, R₁ ≤ ‖z‖ → z ∉ rotatedOpenSector Real.pi δ →
      ‖φ z‖ ≤ C₁ * ‖z‖ ^ N := fun z hzR hz_not ↦ by
    have hz_closed : z ∈ closedSector (γ' / 2) := by
      rwa [← compl_rotatedOpenSector_pi_eq_closedSector (half_pos hγ'_pos) (by linarith)]
    have hz_arg : |z.arg| ≤ γ' / 2 :=
      (mem_closedSector_iff.mp hz_closed).resolve_left (norm_pos_iff.mp (hR₁_pos.trans_le hzR))
    have h1 := hC₁ z ⟨(le_max_right 2 R_thresh).trans hzR, hz_arg⟩
    have h2 : ‖z‖ ^ (Real.pi / (2 * γ')) ≤ ‖z‖ ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_left 2 R_thresh]) hN_ge
    rw [Real.rpow_natCast] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁_pos.le)
  have hgb : ∀ z ∈ frontier (rotatedOpenSector Real.pi δ), ‖g z‖ ≤ M := fun z hz ↦ by
    by_cases hzR : ‖z‖ ≤ R₁
    · exact (hz₀_max ⟨mem_closedBall_zero_iff.mpr hzR, frontier_subset_closure hz⟩).trans
        (le_max_left _ _)
    · push Not at hzR
      have hz_not : z ∉ rotatedOpenSector Real.pi δ := by
        rw [(isOpen_rotatedOpenSector Real.pi δ).frontier_eq] at hz; exact hz.2
      have hφ_le := hsector_pow_bound z hzR.le hz_not
      have hz1_ge : ‖z‖ / 2 ≤ ‖z - 1‖ := by
        have h1 := norm_sub_norm_le z 1; rw [norm_one] at h1; linarith [le_max_left 2 R_thresh]
      have hpow_ge : (‖z‖ / 2) ^ N ≤ ‖(z - 1) ^ N‖ := by
        rw [norm_pow]; exact pow_le_pow_left₀ (by positivity) hz1_ge N
      have hg_le : ‖g z‖ ≤ C₁ * 2 ^ N := by
        dsimp only [g]; rw [norm_div]
        calc ‖φ z‖ / ‖(z - 1) ^ N‖ ≤ (C₁ * ‖z‖ ^ N) / (‖z‖ / 2) ^ N :=
              div_le_div₀ (by positivity) hφ_le (pow_pos (by linarith) N) hpow_ge
          _ = C₁ * 2 ^ N := by
              rw [div_pow]; field_simp [(pow_pos (by linarith : 0 < ‖z‖) N).ne']
      exact hg_le.trans (le_max_right _ _)
  have hgrowth : ∃ ρ < Real.pi / (2 * δ), ∃ B : ℝ,
      g =O[cobounded ℂ ⊓ 𝓟 (rotatedOpenSector Real.pi δ)] fun z ↦ Real.exp (B * ‖z‖ ^ ρ) := by
    rcases horder with ⟨A, hA, hO⟩
    let ρ : ℝ := (A + 1 / 2) / 2
    have hhalf_lt : (1 / 2 : ℝ) < Real.pi / (2 * δ) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    refine ⟨ρ, (show ρ < 1 / 2 by dsimp only [ρ]; linarith).trans hhalf_lt, 1, ?_⟩
    have hg_bigO : g =O[cobounded ℂ] φ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_cobounded_le_norm (2 : ℝ)] with z hz
      have hz1 : 1 ≤ ‖z - 1‖ := by have h1 := norm_sub_norm_le z 1; rw [norm_one] at h1; linarith
      dsimp only [g]; rw [norm_div, one_mul, norm_pow]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hz1)
    simpa only [one_mul] using (hg_bigO.trans (hO.isBigO (by dsimp only [ρ]; linarith))).mono
      inf_le_left
  have hpl := phragmenLindelof_rotatedSector hδ₀ hδ_lt.le hg_cont hg_diff hgb hgrowth
  have hbigO_pow : φ =O[cobounded ℂ] (· ^ N) := by
    refine IsBigO.of_bound (max (M * 2 ^ N) C₁) ?_
    filter_upwards [eventually_cobounded_le_norm R₁] with z hz
    rw [norm_pow]
    by_cases hmem : z ∈ rotatedOpenSector Real.pi δ
    · have hz1_le : ‖z - 1‖ ≤ 2 * ‖z‖ := by
        have h1 := norm_sub_le z 1; rw [norm_one] at h1; linarith [le_max_left 2 R_thresh]
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
      have hφ_z : ‖φ z‖ ≤ M * 2 ^ N * ‖z‖ ^ N := by
        calc ‖φ z‖ = ‖g z‖ * ‖z - 1‖ ^ N := by
              dsimp only [g]
              rw [← norm_pow, ← norm_mul, div_mul_cancel₀ _ (pow_ne_zero N (h1_notMem_compl z
                (subset_closure hmem)))]
          _ ≤ M * (2 * ‖z‖) ^ N := mul_le_mul (hpl z hmem)
              (pow_le_pow_left₀ (norm_nonneg _) hz1_le N) (by positivity) hM0
          _ = M * 2 ^ N * ‖z‖ ^ N := by rw [mul_pow]; ring
      exact hφ_z.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hsector_pow_bound z hz hmem).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨P, _, hP⟩ := hφ.exists_eq_polynomial_eval_of_isBigO_pow hbigO_pow
  exact ⟨P, fun z ↦ congrFun hP z⟩

end SubHalfOrderPolynomial

/-! ### Polynomial sectorial lower bounds -/

section PolynomialSectorBounds

private lemma mem_closedSector_iff_re_nonneg_and_abs_im_mul_cos_le {ϖ : ℝ} (hϖ₀ : 0 ≤ ϖ)
    (hϖ : ϖ < Real.pi / 2) (w : ℂ) :
    w ∈ closedSector ϖ ↔ 0 ≤ w.re ∧ |w.im| * Real.cos ϖ ≤ w.re * Real.sin ϖ := by
  have hcos_pos : 0 < Real.cos ϖ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hϖ⟩
  have hsin_nonneg : 0 ≤ Real.sin ϖ := Real.sin_nonneg_of_nonneg_of_le_pi hϖ₀ (by linarith)
  constructor
  · intro hw
    rcases mem_closedSector_iff.mp hw with rfl | harg
    · simp
    · by_cases hw0 : w = 0
      · simp [hw0]
      · have hre_ge : Real.cos ϖ * ‖w‖ ≤ w.re := by
          rw [← Complex.norm_mul_cos_arg w, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
          rw [← Real.cos_abs w.arg]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (hϖ.le.trans (half_le_self Real.pi_pos.le)) harg
        have hre_nonneg : 0 ≤ w.re := (mul_nonneg hcos_pos.le (norm_nonneg w)).trans hre_ge
        have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hsq : (Real.cos ϖ * ‖w‖) ^ 2 ≤ w.re ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hcos_pos.le (norm_nonneg w)) hre_ge 2
        rw [mul_pow, hnorm_sq] at hsq
        have hsc := Real.sin_sq_add_cos_sq ϖ
        have him_sq : (|w.im| * Real.cos ϖ) ^ 2 ≤ (w.re * Real.sin ϖ) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; nlinarith
        exact ⟨hre_nonneg, abs_le_of_sq_le_sq' him_sq (mul_nonneg hre_nonneg hsin_nonneg) |>.2⟩
  · rintro ⟨hre, him⟩
    by_cases hw0 : w = 0
    · exact mem_closedSector_iff.mpr (Or.inl hw0)
    · refine mem_closedSector_iff.mpr (Or.inr ?_)
      have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsq : (|w.im| * Real.cos ϖ) ^ 2 ≤ (w.re * Real.sin ϖ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hcos_pos.le) him 2
      rw [mul_pow, mul_pow, sq_abs] at hsq
      have hsc := Real.sin_sq_add_cos_sq ϖ
      have hcos_sq : (‖w‖ * Real.cos ϖ) ^ 2 ≤ w.re ^ 2 := by rw [mul_pow, hnorm_sq]; nlinarith
      have hcos_le : ‖w‖ * Real.cos ϖ ≤ w.re :=
        (abs_le_of_sq_le_sq' hcos_sq hre).2
      have hratio : Real.cos ϖ ≤ w.re / ‖w‖ := by
        rwa [le_div_iff₀ (norm_pos_iff.mpr hw0), mul_comm]
      rw [abs_arg_eq_arccos_of_ne_zero hw0]
      simpa [Real.arccos_cos hϖ₀ (by linarith)] using Real.arccos_le_arccos hratio

private lemma closedSector_sum_mem {ι : Type*} (s : Finset ι) {ϖ : ℝ} (hϖ₀ : 0 ≤ ϖ)
    (hϖ : ϖ < Real.pi / 2) {f : ι → ℂ} (hf : ∀ i ∈ s, f i ∈ closedSector ϖ) :
    (∑ i ∈ s, f i) ∈ closedSector ϖ := by
  rw [mem_closedSector_iff_re_nonneg_and_abs_im_mul_cos_le hϖ₀ hϖ]
  have hterm : ∀ i ∈ s, 0 ≤ (f i).re ∧ |(f i).im| * Real.cos ϖ ≤ (f i).re * Real.sin ϖ :=
    fun i hi ↦ (mem_closedSector_iff_re_nonneg_and_abs_im_mul_cos_le hϖ₀ hϖ (f i)).mp (hf i hi)
  refine ⟨by rw [Complex.re_sum]; exact Finset.sum_nonneg fun i hi ↦ (hterm i hi).1, ?_⟩
  rw [Complex.im_sum, Complex.re_sum, Finset.sum_mul]
  have hcos_nonneg : 0 ≤ Real.cos ϖ := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hϖ⟩).le
  calc |∑ i ∈ s, (f i).im| * Real.cos ϖ
      ≤ (∑ i ∈ s, |(f i).im|) * Real.cos ϖ :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcos_nonneg
    _ = ∑ i ∈ s, |(f i).im| * Real.cos ϖ := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ s, (f i).re * Real.sin ϖ := Finset.sum_le_sum fun i hi ↦ (hterm i hi).2

private lemma closedSector_re_ge_cos_mul_norm {ϖ : ℝ} (hϖ : ϖ < Real.pi / 2)
    {w : ℂ} (hw : w ∈ closedSector ϖ) : Real.cos ϖ * ‖w‖ ≤ w.re := by
  rcases mem_closedSector_iff.mp hw with rfl | harg
  · simp
  · rw [← Complex.norm_mul_cos_arg w, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    rw [← Real.cos_abs w.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hϖ.le.trans (half_le_self Real.pi_pos.le)) harg

private lemma coeff_mul_pow_mem_closedSector {c z : ℂ} {k : ℕ} {γ ϖ : ℝ} (hϖ : ϖ < Real.pi / 2)
    (hc : c = 0 ∨ |c.arg| + k * γ ≤ ϖ) (hz : z ∈ closedSector γ) :
    c * z ^ k ∈ closedSector ϖ := by
  rcases hc with rfl | hc_arg
  · simp
  · by_cases hc0 : c = 0
    · simp [hc0]
    by_cases hz0 : z = 0
    · subst hz0
      rcases eq_or_ne k 0 with rfl | hk0
      · exact mem_closedSector_iff.mpr (Or.inr (by simpa using hc_arg))
      · simp [hk0]
    · have hz_arg : |z.arg| ≤ γ := (mem_closedSector_iff.mp hz).resolve_left hz0
      have hangle_le : |c.arg + (k : ℝ) * z.arg| ≤ ϖ := by
        calc |c.arg + (k : ℝ) * z.arg| ≤ |c.arg| + |(k : ℝ) * z.arg| := abs_add_le _ _
          _ = |c.arg| + (k : ℝ) * |z.arg| := by rw [abs_mul, Nat.abs_cast]
          _ ≤ |c.arg| + (k : ℝ) * γ := by gcongr
          _ ≤ ϖ := hc_arg
      have hangle_lt_pi : |c.arg + (k : ℝ) * z.arg| < Real.pi :=
        hangle_le.trans_lt (hϖ.trans (half_lt_self Real.pi_pos))
      have hprod_eq : c * z ^ k = ((‖c‖ * ‖z‖ ^ k : ℝ) : ℂ) *
          Complex.exp (((c.arg + (k : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c, ← Complex.norm_mul_exp_arg_mul_I z]
        rw [mul_pow, ← exp_natCast_mul]
        calc (‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I) *
              ((‖z‖ : ℂ) ^ k * Complex.exp ((k : ℂ) * ((z.arg : ℂ) * Complex.I)))
            = ((‖c‖ : ℂ) * (‖z‖ : ℂ) ^ k) *
                (Complex.exp ((c.arg : ℂ) * Complex.I) *
                  Complex.exp ((k : ℂ) * ((z.arg : ℂ) * Complex.I))) := by ring
          _ = ((‖c‖ * ‖z‖ ^ k : ℝ) : ℂ) *
                Complex.exp (((c.arg + (k : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; push_cast; ring_nf
      have hpos_norm : 0 < ‖c‖ * ‖z‖ ^ k :=
        mul_pos (norm_pos_iff.mpr hc0) (pow_pos (norm_pos_iff.mpr hz0) k)
      refine mem_closedSector_iff.mpr (Or.inr ?_)
      rw [hprod_eq, Complex.arg_ofReal_mul hpos_norm,
        arg_exp_of_abs_le_pi hangle_lt_pi.le (ne_of_gt (neg_lt_of_abs_lt hangle_lt_pi))]
      exact hangle_le

/-- **Coefficient angle criterion for sectorial polynomials.** If `P : Polynomial ℂ` has
`1 ≤ P.natDegree`, `0 ≤ γ`, and `P.coeff k = 0 ∨ |(P.coeff k).arg| + k * γ < π / 2` for all
`k ≤ P.natDegree`, then there exist `ϖ < π / 2`, `c > 0`, and `R₁ > 0` such that
`P.eval z ∈ closedSector ϖ` for all `z ∈ closedSector γ` and
`c * ‖z‖ ^ P.natDegree ≤ (P.eval z).re` for all `z ∈ closedSector γ` with `R₁ ≤ ‖z‖`. -/
theorem re_pos_and_mem_closedSector_of_coeff_angle_bound {P : Polynomial ℂ}
    (hdeg : 1 ≤ P.natDegree) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcoeff : ∀ k ≤ P.natDegree, P.coeff k = 0 ∨ |(P.coeff k).arg| + k * γ < Real.pi / 2) :
    ∃ ϖ < Real.pi / 2, ∃ c > 0, ∃ R₁ > 0,
      (∀ z ∈ closedSector γ, P.eval z ∈ closedSector ϖ) ∧
      (∀ z ∈ closedSector γ, R₁ ≤ ‖z‖ → c * ‖z‖ ^ P.natDegree ≤ (P.eval z).re) := by
  let θ : ℕ → ℝ := fun k ↦ if P.coeff k = 0 then 0 else |(P.coeff k).arg| + k * γ
  have hne : (Finset.range (P.natDegree + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let ϖ : ℝ := Finset.sup' (Finset.range (P.natDegree + 1)) hne θ
  have hϖ₀ : 0 ≤ ϖ := by
    have h0 : 0 ≤ θ 0 := by dsimp only [θ]; split_ifs with h <;> [exact le_rfl; positivity]
    exact h0.trans (Finset.le_sup' θ (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have hϖ : ϖ < Real.pi / 2 := (Finset.sup'_lt_iff hne).mpr fun k hk ↦ by
    dsimp only [θ]; split_ifs with h
    · exact Real.pi_div_two_pos
    · exact (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).resolve_left h
  have hterm_mem : ∀ z ∈ closedSector γ, ∀ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * z ^ k ∈ closedSector ϖ := fun z hz k hk ↦ by
    refine coeff_mul_pow_mem_closedSector hϖ ?_ hz
    by_cases hck : P.coeff k = 0
    · exact Or.inl hck
    · exact Or.inr (by simpa [θ, hck] using Finset.le_sup' θ hk)
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hcos_pos : 0 < Real.cos ϖ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hϖ⟩
  refine ⟨ϖ, hϖ, Real.cos ϖ * ‖P.leadingCoeff‖,
    mul_pos hcos_pos (norm_pos_iff.mpr hlead_ne), 1, zero_lt_one, ?_, ?_⟩
  · intro z hz
    rw [Polynomial.eval_eq_sum_range]
    exact closedSector_sum_mem (Finset.range (P.natDegree + 1)) hϖ₀ hϖ (hterm_mem z hz)
  · intro z hz _
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Complex.add_re, Complex.re_sum,
      Polynomial.coeff_natDegree]
    have hrest_nonneg : 0 ≤ ∑ k ∈ Finset.range P.natDegree, (P.coeff k * z ^ k).re :=
      Finset.sum_nonneg fun k hk ↦
        ((mem_closedSector_iff_re_nonneg_and_abs_im_mul_cos_le hϖ₀ hϖ _).mp
          (hterm_mem z hz k (Finset.mem_range.mpr
            ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self _))))).1
    have hlead_re := closedSector_re_ge_cos_mul_norm hϖ
      (hterm_mem z hz P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    rw [Polynomial.coeff_natDegree, norm_mul, norm_pow, ← mul_assoc] at hlead_re
    linarith

/-- **Asymptotic sectorial real-part lower bound for polynomials.** For any polynomial
`P : Polynomial ℂ` with `1 ≤ P.natDegree` and any `γ : ℝ` such that `P.eval z ∈ closedSector ϖ`
for some `ϖ < π / 2` and all `z ∈ closedSector γ` with `‖z‖ ≥ R₀` (`R₀ ≥ 0`), there exist
`c > 0` and `R₁ ≥ 0` such that `c * ‖z‖ ^ P.natDegree ≤ (P.eval z).re` for all
`z ∈ closedSector γ` with `R₁ ≤ ‖z‖`. -/
theorem exists_re_ge_mul_norm_pow_of_polynomial_sector {P : Polynomial ℂ}
    (hdeg : 1 ≤ P.natDegree) {γ : ℝ}
    (hsec : ∃ ϖ < Real.pi / 2, ∃ R₀ ≥ 0,
      ∀ z ∈ closedSector γ, R₀ ≤ ‖z‖ → P.eval z ∈ closedSector ϖ) :
    ∃ c > 0, ∃ R₁ ≥ 0,
      ∀ z ∈ closedSector γ, R₁ ≤ ‖z‖ → c * ‖z‖ ^ P.natDegree ≤ (P.eval z).re := by
  rcases hsec with ⟨ϖ, hϖ, R₀, hR₀, hmaps⟩
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
  let n : ℕ := P.natDegree
  let B : ℝ := ∑ k ∈ Finset.range n, ‖P.coeff k‖
  let R₁ : ℝ := max R₀ (max 1 (2 * B / ‖P.leadingCoeff‖))
  have hR₁_nonneg : 0 ≤ R₁ := hR₀.trans (le_max_left _ _)
  have hR₁_ge1 : 1 ≤ R₁ := (le_max_left _ _).trans (le_max_right _ _)
  let ϖ' : ℝ := max ϖ 0
  have hϖ'₀ : 0 ≤ ϖ' := le_max_right _ _
  have hϖ' : ϖ' < Real.pi / 2 := max_lt hϖ Real.pi_div_two_pos
  have hcos_pos : 0 < Real.cos ϖ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hϖ'⟩
  refine ⟨Real.cos ϖ' * ‖P.leadingCoeff‖ / 2, by positivity, R₁, hR₁_nonneg, fun z hz hRz ↦ ?_⟩
  have hz_ge1 : 1 ≤ ‖z‖ := hR₁_ge1.trans hRz
  have hQ_le : ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ ≤ B * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖P.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖P.coeff k‖ * ‖z‖ ^ k := by simp [norm_pow]
      _ ≤ ∑ k ∈ Finset.range n, ‖P.coeff k‖ * ‖z‖ ^ (n - 1) := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz_ge1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
            (norm_nonneg _)
      _ = B * ‖z‖ ^ (n - 1) := by rw [← Finset.sum_mul]
  have hQ_half : ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ ≤
      (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ n := by
    have h2B : 2 * B ≤ ‖P.leadingCoeff‖ * ‖z‖ := by
      rw [mul_comm ‖P.leadingCoeff‖]
      exact (div_le_iff₀ hlead_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hRz)
    have hpow_succ : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg]
    calc ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ ≤ B * ‖z‖ ^ (n - 1) := hQ_le
      _ ≤ ((1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (n - 1) := by gcongr; linarith
      _ = (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ n := by rw [hpow_succ]; ring
  have hP_norm : (1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ n ≤ ‖P.eval z‖ := by
    have heq : P.eval z = P.leadingCoeff * z ^ n + ∑ k ∈ Finset.range n, P.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]; ring
    rw [heq]
    have htri := norm_sub_norm_le (P.leadingCoeff * z ^ n)
      (-∑ k ∈ Finset.range n, P.coeff k * z ^ k)
    simp only [sub_neg_eq_add, norm_neg, norm_mul, norm_pow] at htri
    linarith
  have hre_ge := closedSector_re_ge_cos_mul_norm hϖ'
    (closedSector_mono (le_max_left ϖ 0) (hmaps z hz ((le_max_left _ _).trans hRz)))
  calc Real.cos ϖ' * ‖P.leadingCoeff‖ / 2 * ‖z‖ ^ n
      = Real.cos ϖ' * ((1 / 2 : ℝ) * ‖P.leadingCoeff‖ * ‖z‖ ^ n) := by ring
    _ ≤ Real.cos ϖ' * ‖P.eval z‖ := mul_le_mul_of_nonneg_left hP_norm hcos_pos.le
    _ ≤ (P.eval z).re := hre_ge

end PolynomialSectorBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive non-vacuity witness:** `P = X + X ^ 2` on `closedSector (π / 8)` satisfies the
coefficient angle bound of `Complex.re_pos_and_mem_closedSector_of_coeff_angle_bound`, maps
`closedSector (π / 8)` into `closedSector (π / 4)` (`π / 4 < π / 2`), and obeys the global
lower bound `Real.cos (π / 4) * ‖z‖ ^ 2 ≤ (P.eval z).re` on `closedSector (π / 8)`. -/
theorem X_add_X_sq_sector_witness :
    let P : Polynomial ℂ := Polynomial.X + Polynomial.X ^ 2
    1 ≤ P.natDegree ∧
      (∀ k ≤ P.natDegree, P.coeff k = 0 ∨ |(P.coeff k).arg| + k * (Real.pi / 8) < Real.pi / 2) ∧
      (∀ z ∈ closedSector (Real.pi / 8), P.eval z ∈ closedSector (Real.pi / 4)) ∧
      (∀ z ∈ closedSector (Real.pi / 8), Real.cos (Real.pi / 4) * ‖z‖ ^ 2 ≤ (P.eval z).re) := by
  intro P
  have hdeg : P.natDegree = 2 := by
    dsimp only [P]; rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hcoeff : ∀ k ≤ P.natDegree,
      P.coeff k = 0 ∨ |(P.coeff k).arg| + k * (Real.pi / 8) < Real.pi / 2 := fun k hk ↦ by
    rw [hdeg] at hk; interval_cases k
    · exact Or.inl (by simp [P])
    · exact Or.inr (by simp [P]; linarith [Real.pi_pos])
    · exact Or.inr (by simp [P, Polynomial.coeff_X]; linarith [Real.pi_pos])
  have hϖ₀ : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hϖ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hterm : ∀ z ∈ closedSector (Real.pi / 8), ∀ k : ℕ, k = 1 ∨ k = 2 →
      (1 : ℂ) * z ^ k ∈ closedSector (Real.pi / 4) := fun z hz k hk ↦ by
    refine coeff_mul_pow_mem_closedSector hϖ (Or.inr ?_) hz
    rcases hk with rfl | rfl <;> simp <;> linarith
  refine ⟨by omega, hcoeff, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [show P.eval z = ∑ i ∈ ({1, 2} : Finset ℕ), (1 : ℂ) * z ^ i by simp [P]]
    exact closedSector_sum_mem {1, 2} hϖ₀ hϖ fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hterm z hz i hi
  · have h1_re : 0 ≤ ((1 : ℂ) * z ^ 1).re :=
      ((mem_closedSector_iff_re_nonneg_and_abs_im_mul_cos_le hϖ₀ hϖ _).mp
        (hterm z hz 1 (Or.inl rfl))).1
    have h2_re : Real.cos (Real.pi / 4) * ‖z‖ ^ 2 ≤ ((1 : ℂ) * z ^ 2).re := by
      simpa [norm_pow] using closedSector_re_ge_cos_mul_norm hϖ (hterm z hz 2 (Or.inr rfl))
    rw [show P.eval z = (1 : ℂ) * z ^ 1 + (1 : ℂ) * z ^ 2 by simp [P], Complex.add_re]; linarith

/-- **Sharpness witness for `OrderLE < 1 / 2`:** `φ(z) = 2 + exp (-z)` is entire, satisfies
`TauCeti.OrderLE φ 1` (and no order `< 1`), maps `openSector (π / 2)` into
`closedSector (π / 6)` (`π / 6 < π / 2`), and is not a polynomial. -/
theorem exists_entire_orderLE_one_mapsTo_sector_not_poly :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧ TauCeti.OrderLE φ 1 ∧
      (¬ ∃ A < (1 : ℝ), TauCeti.OrderLE φ A) ∧
      (∀ z ∈ openSector (Real.pi / 2), φ z ∈ closedSector (Real.pi / 6)) ∧
      (¬ ∃ P : Polynomial ℂ, ∀ z, φ z = P.eval z) := by
  let φ : ℂ → ℂ := fun z ↦ 2 + Complex.exp (-z)
  have hdiff : Differentiable ℂ φ := (differentiable_const 2).add differentiable_id.neg.cexp
  have hord1 : TauCeti.OrderLE φ 1 := (TauCeti.orderLE_const 2 1).add (by
    simpa using (TauCeti.orderLE_cexp_iff.mpr le_rfl).comp_mul_add (-1) 0)
  have hno_lt : ¬ ∃ A < (1 : ℝ), TauCeti.OrderLE φ A := by
    rintro ⟨A, hA, hOA⟩
    have h_neg : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (-z)) A := by
      simpa [φ] using hOA.sub (TauCeti.orderLE_const 2 A)
    linarith [TauCeti.orderLE_cexp_iff.mp (by simpa using h_neg.comp_mul_add (-1) 0)]
  have hmaps : ∀ z ∈ openSector (Real.pi / 2), φ z ∈ closedSector (Real.pi / 6) := fun z hz ↦ by
    have hz_re : 0 < z.re := by
      rw [← Complex.norm_mul_cos_arg z]
      exact mul_pos (norm_pos_iff.mpr (mem_openSector_iff.mp hz).1)
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp (mem_openSector_iff.mp hz).2))
    have hnsq : ‖φ z - 2‖ ^ 2 < 1 := by
      rw [show φ z - 2 = Complex.exp (-z) by simp [φ]]
      exact pow_lt_one₀ (norm_nonneg _)
        (by rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith) two_ne_zero
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnsq
    have hsq : ((φ z).re - 2) ^ 2 + (φ z).im ^ 2 < 1 := by
      have hre2 : (φ z - 2).re = (φ z).re - 2 := by simp
      have him2 : (φ z - 2).im = (φ z).im := by simp
      rw [hre2, him2, ← sq, ← sq] at hnsq; exact hnsq
    have hre_pos : 0 ≤ (φ z).re := by nlinarith [sq_nonneg (φ z).im]
    have hdiff_id : (φ z).re ^ 2 - 3 * (φ z).im ^ 2 =
        (2 * (φ z).re - 3) ^ 2 + 3 * (1 - (((φ z).re - 2) ^ 2 + (φ z).im ^ 2)) := by ring
    have h3im : 3 * (φ z).im ^ 2 ≤ (φ z).re ^ 2 := by nlinarith [sq_nonneg (2 * (φ z).re - 3)]
    rw [mem_closedSector_iff_re_nonneg_and_abs_im_mul_cos_le (by positivity)
      (by linarith [Real.pi_pos])]
    refine ⟨hre_pos, ?_⟩
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq_ineq : (|(φ z).im| * (Real.sqrt 3 / 2)) ^ 2 ≤ ((φ z).re * (1 / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (abs_le_of_sq_le_sq' hsq_ineq (mul_nonneg hre_pos (by norm_num))).2
  exact ⟨φ, hdiff, hord1, hno_lt, hmaps, fun ⟨P, hP⟩ ↦
    hno_lt ⟨0, zero_lt_one, (funext hP : φ = P.eval) ▸ P.orderLE_eval⟩⟩

private lemma radius_ofScalars_eq_top {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ 1 / (n.factorial : ℝ)) :
    (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤ := by
  refine eq_top_iff.mpr (ENNReal.le_of_forall_nnreal_lt fun r _ ↦
    (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm
      (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.val_nonneg n))
        (fun n ↦ ?_) (Real.summable_pow_div_factorial (r : ℝ))))
  simp only [FormalMultilinearSeries.ofScalars_norm, div_eq_mul_inv, mul_comm ((r : ℝ) ^ n)]
  exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hc n) (pow_nonneg r.val_nonneg n)

private lemma differentiable_and_iteratedDeriv_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hrad : (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤)
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    Differentiable ℂ f ∧ ∀ n : ℕ, iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  have hfeq : f = FormalMultilinearSeries.ofScalarsSum (E := ℂ) c := by
    ext z; rw [FormalMultilinearSeries.ofScalars_sum_eq]; exact (hsum z).tsum_eq.symm
  have hpos : (0 : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    rw [hrad]; exact ENNReal.zero_lt_top
  have hps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ⊤ := by
    rw [hfeq, ← hrad]; exact (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hpos
  have hdiff : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    have huniv : Metric.eball (0 : ℂ) ⊤ = Set.univ := by ext z; simp
    exact huniv ▸ hps.differentiableOn
  exact ⟨hdiff, fun n ↦ by
    rw [hfeq]; exact FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hpos n⟩

private lemma cos_sqrt_hasSum (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((2 * n).factorial : ℂ)) * z ^ n)
      (Complex.cos (Complex.sqrt z)) := by
  refine (Complex.hasSum_cos (Complex.sqrt z)).congr_fun fun n ↦ ?_
  rw [pow_mul, Complex.sq_sqrt]; ring

private lemma cos_sqrt_neg_hasSum (z : ℂ) :
    HasSum (fun n : ℕ ↦ (1 / ((2 * n).factorial : ℂ)) * z ^ n)
      (Complex.cos (Complex.sqrt (-z))) := by
  refine (cos_sqrt_hasSum (-z)).congr_fun fun n ↦ ?_
  calc (1 : ℂ) / ((2 * n).factorial : ℂ) * z ^ n
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) / ((2 * n).factorial : ℂ) * z ^ n := by
        rw [← mul_pow]; norm_num
    _ = (-1 : ℂ) ^ n / ((2 * n).factorial : ℂ) * (-z) ^ n := by rw [neg_pow]; ring

private lemma cos_sqrt_neg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    Complex.cos (Complex.sqrt (-((x : ℂ)))) = ((Real.cosh (Real.sqrt x) : ℝ) : ℂ) := by
  have hsum_real : HasSum (fun n : ℕ ↦ x ^ n / ((2 * n).factorial : ℝ))
      (Real.cosh (Real.sqrt x)) := by
    refine (Real.hasSum_cosh (Real.sqrt x)).congr_fun fun n ↦ ?_
    rw [pow_mul, Real.sq_sqrt hx]
  have h2 := Complex.ofRealCLM.hasSum hsum_real
  have h1' : HasSum (fun n : ℕ ↦ ((x ^ n / ((2 * n).factorial : ℝ) : ℝ) : ℂ))
      (Complex.cos (Complex.sqrt (-((x : ℂ))))) := by
    refine (cos_sqrt_neg_hasSum (x : ℂ)).congr_fun fun n ↦ ?_
    push_cast; ring
  exact h1'.unique h2

/-- **Sharpness witness at order `1 / 2`:** `ψ(z) = Complex.cos (Complex.sqrt z)` is entire,
satisfies `TauCeti.OrderLE ψ (1 / 2)` and `¬ ∃ A < 1 / 2, TauCeti.OrderLE ψ A`, and is not a
polynomial. -/
theorem cos_sqrt_orderLE_half_witness :
    let ψ : ℂ → ℂ := fun z ↦ Complex.cos (Complex.sqrt z)
    Differentiable ℂ ψ ∧ TauCeti.OrderLE ψ (1 / 2) ∧
      (¬ ∃ A < (1 / 2 : ℝ), TauCeti.OrderLE ψ A) ∧
      (¬ ∃ P : Polynomial ℂ, ∀ z, ψ z = P.eval z) := by
  let ψ : ℂ → ℂ := fun z ↦ Complex.cos (Complex.sqrt z)
  let c : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / ((2 * n).factorial : ℂ)
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ 1 / (n.factorial : ℝ) := fun n ↦ by
    dsimp only [c]; rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  obtain ⟨hdiff, _⟩ :=
    differentiable_and_iteratedDeriv_of_hasSum (radius_ofScalars_eq_top hc_le) cos_sqrt_hasSum
  have hord : TauCeti.OrderLE ψ (1 / 2) := TauCeti.orderLE_def.mpr fun A' hA' ↦ by
    have hle : ∀ z : ℂ, ‖ψ z‖ ≤ Real.exp (‖z‖ ^ (1 / 2 : ℝ)) := fun z ↦ by
      have hsum_abs := (cos_sqrt_hasSum z).summable.norm
      have htsum := norm_tsum_le_tsum_norm hsum_abs
      rw [(cos_sqrt_hasSum z).tsum_eq] at htsum
      have hle_exp : ∑' n : ℕ, ‖c n * z ^ n‖ ≤
          ∑' n : ℕ, (‖z‖ ^ (1 / 2 : ℝ)) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
        refine hsum_abs.tsum_le_tsum (fun n ↦ ?_) (Real.hasSum_cosh (‖z‖ ^ (1 / 2 : ℝ))).summable
        have hrpow : (‖z‖ ^ (1 / 2 : ℝ)) ^ (2 * n) = ‖z‖ ^ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), Nat.cast_mul,
            Nat.cast_ofNat, show (1 / 2 : ℝ) * (2 * (n : ℝ)) = (n : ℝ) by ring, Real.rpow_natCast]
        rw [norm_mul, norm_pow, hrpow]; dsimp only [c]
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
          div_mul_eq_mul_div, one_mul]
      have hcosh_le : ∑' n : ℕ, (‖z‖ ^ (1 / 2 : ℝ)) ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
          Real.exp (‖z‖ ^ (1 / 2 : ℝ)) := by
        rw [← Real.cosh_eq_tsum, Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (norm_nonneg z) (1 / 2 : ℝ)] :
          -(‖z‖ ^ (1 / 2 : ℝ)) ≤ ‖z‖ ^ (1 / 2 : ℝ))]
      exact htsum.trans (hle_exp.trans hcosh_le)
    have hO1 : ψ =O[cobounded ℂ] fun z ↦ Real.exp (1 * ‖z‖ ^ (1 / 2 : ℝ)) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hle z)
    exact hO1.trans (TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) 1 hA')
  have hno_lt : ¬ ∃ A < (1 / 2 : ℝ), TauCeti.OrderLE ψ A := by
    rintro ⟨A, hA, hOA⟩
    let B : ℝ := (max A 0 + 1 / 2) / 2
    have hAB : A < B := by dsimp only [B]; linarith [le_max_left A 0]
    have hB_half : B < 1 / 2 := by
      dsimp only [B]; linarith [max_lt hA (by norm_num : (0 : ℝ) < 1 / 2)]
    have hht : Tendsto (fun x : ℝ ↦ -(x : ℂ)) atTop (cobounded ℂ) :=
      Filter.tendsto_neg_cobounded.comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
    have hbigO : (fun x : ℝ ↦ Real.exp (x ^ (1 / 2 : ℝ))) =O[atTop]
        fun x : ℝ ↦ Real.exp (x ^ B) := by
      have hlow : (fun x : ℝ ↦ Real.exp (x ^ (1 / 2 : ℝ))) =O[atTop]
          fun x : ℝ ↦ ψ (-((x : ℂ))) := by
        refine IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hval : ‖ψ (-((x : ℂ)))‖ = Real.cosh (Real.sqrt x) := by
          dsimp only [ψ]
          rw [cos_sqrt_neg_ofReal_eq hx, Complex.norm_real,
            Real.norm_of_nonneg (Real.cosh_pos _).le]
        rw [hval, Real.cosh_eq, Real.sqrt_eq_rpow]
        linarith [Real.exp_pos (-(x ^ (1 / 2 : ℝ)))]
      have hup : (fun x : ℝ ↦ ψ (-((x : ℂ)))) =O[atTop] fun x : ℝ ↦ Real.exp (x ^ B) := by
        refine ((hOA.isBigO hAB).comp_tendsto hht).congr' .rfl ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        simp [Function.comp_apply, abs_of_nonneg hx]
      exact hlow.trans hup
    rw [Real.isBigO_exp_comp_exp_comp] at hbigO
    have hsub_atTop : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) - x ^ B) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (1 - x ^ (B - 1 / 2))) atTop atTop := by
        refine (tendsto_rpow_atTop (by norm_num)).atTop_mul_pos zero_lt_one ?_
        simpa using tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - B))
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mul_sub, mul_one, ← Real.rpow_add hx, add_sub_cancel]
    exact not_isBoundedUnder_of_tendsto_atTop hsub_atTop hbigO
  exact ⟨hdiff, hord, hno_lt, fun ⟨P, hP⟩ ↦
    hno_lt ⟨0, by norm_num, (funext hP : ψ = P.eval) ▸ P.orderLE_eval⟩⟩

/-- **Sharpness witness at order `1 / 2` on the ray `closedSector 0`:**
`ψ(z) = Complex.cos (Complex.sqrt (-z))` is entire, satisfies `TauCeti.OrderLE ψ (1 / 2)` (and
no order `< 1 / 2`), maps `closedSector 0` into `closedSector 0`, and is not a polynomial. -/
theorem cos_sqrt_neg_mapsTo_closedSector_zero_witness :
    let ψ : ℂ → ℂ := fun z ↦ Complex.cos (Complex.sqrt (-z))
    Differentiable ℂ ψ ∧ TauCeti.OrderLE ψ (1 / 2) ∧
      (¬ ∃ A < (1 / 2 : ℝ), TauCeti.OrderLE ψ A) ∧
      (∀ z ∈ closedSector 0, ψ z ∈ closedSector 0) ∧
      (¬ ∃ P : Polynomial ℂ, ∀ z, ψ z = P.eval z) := by
  let ψ : ℂ → ℂ := fun z ↦ Complex.cos (Complex.sqrt (-z))
  obtain ⟨hdiff0, hord0, hno_lt0, _⟩ := cos_sqrt_orderLE_half_witness
  have hord : TauCeti.OrderLE ψ (1 / 2) := by simpa [ψ] using hord0.comp_mul_add (-1) 0
  have hno_lt : ¬ ∃ A < (1 / 2 : ℝ), TauCeti.OrderLE ψ A := by
    rintro ⟨A, hA, hOA⟩
    have hc := hOA.comp_mul_add (-1) 0
    rw [show (fun z : ℂ ↦ ψ (-1 * z + 0)) = fun z : ℂ ↦ Complex.cos (Complex.sqrt z) from
      funext fun z ↦ by simp [ψ]] at hc
    exact hno_lt0 ⟨A, hA, hc⟩
  have hmaps : ∀ z ∈ closedSector 0, ψ z ∈ closedSector 0 := fun z hz ↦ by
    rw [closedSector_zero_eq, Set.mem_ofPred_eq] at hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz.2
    dsimp only [ψ]
    rw [hz_eq, cos_sqrt_neg_ofReal_eq hz.1, closedSector_zero_eq, Set.mem_ofPred_eq]
    exact ⟨(Real.cosh_pos _).le, by simp⟩
  exact ⟨hdiff0.comp differentiable_id.neg, hord, hno_lt, hmaps,
    fun ⟨P, hP⟩ ↦ hno_lt ⟨0, by norm_num, (funext hP : ψ = P.eval) ▸ P.orderLE_eval⟩⟩

/-- **Sharpness witness for `Complex.exp`:** `Complex.exp` is entire with
`TauCeti.OrderLE Complex.exp 1` (and no order `< 1`), and fails to map `{z ∈ openSector γ |
R₀ < ‖z‖}` into `closedSector ϖ` for any `γ > 0`, `ϖ < π / 2`, and `R₀ : ℝ`. -/
theorem cexp_not_mapsTo_closedSector_witness :
    Differentiable ℂ Complex.exp ∧ TauCeti.OrderLE Complex.exp 1 ∧
      (¬ ∃ A < (1 : ℝ), TauCeti.OrderLE Complex.exp A) ∧
      ∀ {γ ϖ R₀ : ℝ}, 0 < γ → ϖ < Real.pi / 2 →
        ¬ ∀ z ∈ openSector γ, R₀ < ‖z‖ → Complex.exp z ∈ closedSector ϖ := by
  refine ⟨differentiable_exp, TauCeti.orderLE_cexp_iff.mpr le_rfl,
    fun ⟨A, hA, hOA⟩ ↦ by linarith [TauCeti.orderLE_cexp_iff.mp hOA], ?_⟩
  intro γ ϖ R₀ hγ hϖ hmaps
  let θ : ℝ := min γ (Real.pi / 2) / 2
  have hθ_pos : 0 < θ := half_pos (lt_min hγ Real.pi_div_two_pos)
  have hθ_lt_γ : θ < γ :=
    lt_of_lt_of_le (half_lt_self (lt_min hγ Real.pi_div_two_pos)) (min_le_left _ _)
  have hθ_lt_pi : θ < Real.pi / 2 :=
    lt_of_lt_of_le (half_lt_self (lt_min hγ Real.pi_div_two_pos)) (min_le_right _ _)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (max R₀ 0 * Real.sin θ / Real.pi)
  let t : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / Real.sin θ
  have ht_gt : max R₀ 0 < t := by
    dsimp only [t]; rw [lt_div_iff₀ hsin_pos]
    have h1 : (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k + 1)
    have h2 : max R₀ 0 * Real.sin θ < (k : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hk
    nlinarith [Real.pi_pos]
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
  let z : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : R₀ < ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact lt_of_le_of_lt (le_max_left _ _) ht_gt
  have hmem := hmaps z ((ofReal_mul_mem_openSector_iff ht_pos).mpr
    (exp_mul_I_mem_openSector (by rwa [abs_of_pos hθ_pos]))) hz_norm
  have hzim : z.im = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp only [z]
    rw [Complex.exp_mul_I, Complex.mul_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, add_zero, mul_one, zero_mul, zero_add]
    dsimp only [t]; field_simp [hsin_pos.ne']
  have hexp_z : Complex.exp z = -(Real.exp z.re : ℂ) := by
    conv_lhs => rw [← re_add_im z, hzim]
    rw [Complex.exp_add, Complex.ofReal_exp]
    push_cast
    rw [show ((2 * (k : ℂ) + 1) * ↑Real.pi) * Complex.I =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I by ring,
      Complex.exp_add, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_pi_mul_I, mul_neg_one]
  rw [hexp_z] at hmem
  exact neg_ofReal_notMem_closedSector (Real.exp_pos _) (hϖ.trans (half_lt_self Real.pi_pos)) hmem

/-- **Sharpness witness for the sectorial range hypothesis:** the entire function
`φ(z) = ∑' n : ℕ, z ^ n / (n !) ^ 3` has growth order at most `1 / 3 < 1 / 2`, yet is not a
polynomial. -/
theorem exists_entire_orderLE_lt_half_not_poly :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧ TauCeti.OrderLE φ (1 / 3) ∧
      (¬ ∃ P : Polynomial ℂ, ∀ z, φ z = P.eval z) := by
  let c : ℕ → ℂ := fun n ↦ 1 / ((n.factorial : ℂ) ^ 3)
  let φ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ n
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ 1 / (n.factorial : ℝ) := fun n ↦ by
    dsimp only [c]; rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (le_self_pow₀ (by exact_mod_cast Nat.factorial_pos n) (by norm_num))
  have hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ c n * z ^ n) (φ z) := fun z ↦
    Summable.hasSum (Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun n ↦ by
      rw [norm_mul, norm_pow, mul_comm, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hc_le n)
        (pow_nonneg (norm_nonneg z) n))
  obtain ⟨hdiff, hderiv⟩ :=
    differentiable_and_iteratedDeriv_of_hasSum (radius_ofScalars_eq_top hc_le) hsum
  have hord : TauCeti.OrderLE φ (1 / 3) := TauCeti.orderLE_def.mpr fun A' hA' ↦ by
    have hbound : ∀ z : ℂ, ‖φ z‖ ≤ Real.exp (3 * ‖z‖ ^ (1 / 3 : ℝ)) := fun z ↦ by
      let r : ℝ := ‖z‖ ^ (1 / 3 : ℝ)
      let u : ℕ → ℝ := fun n ↦ r ^ n / (n.factorial : ℝ)
      have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦
        div_nonneg (pow_nonneg (Real.rpow_nonneg (norm_nonneg z) _) n) (Nat.cast_nonneg _)
      have hu_sum : HasSum u (Real.exp r) :=
        Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp r
      have hle_exp : ∀ n, u n ≤ Real.exp r := fun n ↦
        hu_sum.tsum_eq ▸ hu_sum.summable.le_tsum n (fun m _ ↦ hu_nonneg m)
      have hterm_eq : ∀ n : ℕ, ‖c n * z ^ n‖ = u n ^ 3 := fun n ↦ by
        dsimp only [c, u, r]
        rw [norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_natCast, div_pow,
          ← pow_mul, ← Real.rpow_natCast (‖z‖ ^ (1 / 3 : ℝ)) (n * 3),
          ← Real.rpow_mul (norm_nonneg z), show (1 / 3 : ℝ) * ((n * 3 : ℕ) : ℝ) = (n : ℝ) by
            push_cast; ring, Real.rpow_natCast]; ring
      have hterm_le : ∀ n : ℕ, u n ^ 3 ≤ Real.exp r ^ 2 * u n := fun n ↦ by
        calc u n ^ 3 = u n ^ 2 * u n := by ring
          _ ≤ Real.exp r ^ 2 * u n := by gcongr; exact hle_exp n
      have hsum_u3 : Summable fun n : ℕ ↦ u n ^ 3 :=
        Summable.of_nonneg_of_le (fun n ↦ pow_nonneg (hu_nonneg n) 3) hterm_le
          (hu_sum.summable.mul_left (Real.exp r ^ 2))
      have htsum : ‖φ z‖ ≤ ∑' n : ℕ, u n ^ 3 :=
        (norm_tsum_le_tsum_norm (hsum z).summable.norm).trans_eq (by simp_rw [hterm_eq])
      have hcube : ∑' n : ℕ, u n ^ 3 ≤ Real.exp (3 * r) := by
        calc ∑' n : ℕ, u n ^ 3 ≤ ∑' n : ℕ, Real.exp r ^ 2 * u n :=
              hsum_u3.tsum_le_tsum hterm_le (hu_sum.summable.mul_left _)
          _ = Real.exp r ^ 2 * ∑' n : ℕ, u n := tsum_mul_left
          _ = Real.exp r ^ 3 := by rw [hu_sum.tsum_eq]; ring
          _ = Real.exp (3 * r) := by rw [← Real.exp_natCast_mul]; simp [Nat.cast_ofNat]
      exact htsum.trans hcube
    have hO3 : φ =O[cobounded ℂ] fun z ↦ Real.exp (3 * ‖z‖ ^ (1 / 3 : ℝ)) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hbound z)
    exact hO3.trans (TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) 3 hA')
  have hnot_poly : ¬ ∃ P : Polynomial ℂ, ∀ z, φ z = P.eval z := by
    rintro ⟨P, hP⟩
    have hzero : iteratedDeriv (P.natDegree + 1) φ 0 = 0 := by
      rw [(funext hP : φ = P.eval)]
      simp [Polynomial.iteratedDeriv_eval_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree)]
    rw [hderiv (P.natDegree + 1)] at hzero
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (div_ne_zero one_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
      hzero
  exact ⟨φ, hdiff, hord, hnot_poly⟩

end Witnesses

end Complex
