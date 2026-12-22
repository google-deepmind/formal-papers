module

public import PaperLib.Analysis.Bifurcation.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.DSlope.Integral
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Hadamard Divided-Slope Desingularization and Scalar Bifurcation Normal Forms
Hadamard divided-slope desingularization for parametrized Banach-space-valued maps and the scalar
saddle-node, transcritical, and pitchfork normal-form theorems.

## Main declarations
- `dividedSlope`, `dividedSlope_def`, `dividedSlope_apply`, `dividedSlope_zero_right`,
  `dividedSlope_eq_dslope`, `eq_smul_dividedSlope`, `eq_mul_dividedSlope`,
  `apply_eq_zero_iff_dividedSlope_eq_zero`, `dividedSlope_eq_div_of_ne_zero`,
  `contDiffOn_dividedSlope`, `exists_rect_contDiffOn_dividedSlope`, `deriv_dividedSlope_fst_zero`,
  `deriv_dividedSlope_fst_zero_eq_fderiv`, `iteratedDeriv_dividedSlope_snd_zero`,
  `deriv_dividedSlope_snd_zero`, `deriv_deriv_dividedSlope_snd_zero`, `dividedSlope_neg_snd_of_odd`,
  `dividedSlope_neg_snd_of_odd_on`, `deriv_deriv_snd_zero_of_odd`.
- `exists_saddleNode_branch`, `exists_saddleNode_sign_deriv`, `exists_saddleNode_supercritical`,
  `exists_saddleNode_subcritical`.
- `exists_secondary_branch_of_dividedSlope`, `isBifurcationPoint_of_dividedSlope`,
  `exists_transcritical_branch`, `deriv_deriv_secondary_branch_of_pitchfork`,
  `secondary_branch_even_of_odd`, `pitchfork_roots_neg_eq_of_odd`, `exists_pitchfork_supercritical`,
  `exists_pitchfork_subcritical`.
- `exists_perturbed_saddleNode_witness`, `exists_perturbed_transcritical_witness`,
  `exists_supercritical_pitchfork_witness`, `exists_subcritical_pitchfork_witness`.

## References

* Jorge L. Ocampo-Espindola, István Z. Kiss, Christian Bick, Kyle C. A. Wedgwood, *Strong
  coupling yields abrupt synchronization transitions in coupled oscillators*, arXiv:2402.16471
  (2024) (source licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology unitInterval
namespace Bifurcation
section DividedSlope
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Hadamard divided slope** `∫ t in (0 : ℝ)..1, deriv (fun y ↦ f (p.1, y)) (t * p.2)`. -/
noncomputable def dividedSlope (f : ℝ × ℝ → F) (p : ℝ × ℝ) : F :=
  ∫ t in (0 : ℝ)..1, deriv (fun y ↦ f (p.1, y)) (t * p.2)

/-- Defining integral formula for `Bifurcation.dividedSlope`. -/
theorem dividedSlope_def (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    dividedSlope f p = ∫ t in (0 : ℝ)..1, deriv (fun y ↦ f (p.1, y)) (t * p.2) := by rfl

/-- Evaluation of `Bifurcation.dividedSlope` at `(μ, u)`. -/
theorem dividedSlope_apply (f : ℝ × ℝ → F) (μ u : ℝ) :
    dividedSlope f (μ, u) = ∫ t in (0 : ℝ)..1, deriv (fun y ↦ f (μ, y)) (t * u) := by rfl

/-- Boundary trace of `Bifurcation.dividedSlope` at `u = 0` in a complete normed space. -/
@[simp, grind =] theorem dividedSlope_zero_right [CompleteSpace F] (f : ℝ × ℝ → F) (μ : ℝ) :
    dividedSlope f (μ, 0) = deriv (fun y ↦ f (μ, y)) 0 := by simp [dividedSlope]

/-- Bridge from `Bifurcation.dividedSlope` to `dslope` for `C¹` `f` when `{μ} × [0, u] ⊆ U`. -/
theorem dividedSlope_eq_dslope [CompleteSpace F] {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {μ u : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, t * u) ∈ U) :
    dividedSlope f (μ, u) = dslope (fun y ↦ f (μ, y)) 0 u := by
  have hslice : ContDiffOn ℝ 1 (fun y ↦ f (μ, y)) ((fun y : ℝ ↦ (μ, y)) ⁻¹' U) :=
    hf.comp (by fun_prop : ContDiff ℝ 1 (fun y : ℝ ↦ (μ, y))).contDiffOn fun _ hy ↦ hy
  have hseg' : segment ℝ (0 : ℝ) u ⊆ (fun y : ℝ ↦ (μ, y)) ⁻¹' U := by
    rw [segment_eq_image' ℝ (0 : ℝ) u]; rintro _ ⟨t, ht, rfl⟩; simpa using hseg t ht
  rw [TauCeti.dslope_eq_integral_deriv (hU.preimage (by fun_prop)) hslice hseg', dividedSlope]; simp

/-- **Hadamard factorization:** `f (μ, u) = u • dividedSlope f (μ, u)` when `f (μ, 0) = 0`. -/
theorem eq_smul_dividedSlope [CompleteSpace F] {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {μ u : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, t * u) ∈ U)
    (hf0 : f (μ, 0) = 0) : f (μ, u) = u • dividedSlope f (μ, u) := by
  rw [dividedSlope_eq_dslope hU hf hseg]
  simpa [hf0] using (sub_smul_dslope (fun y ↦ f (μ, y)) 0 u).symm

/-- Scalar specialization of Hadamard factorization: `f (μ, u) = u * dividedSlope f (μ, u)`. -/
theorem eq_mul_dividedSlope {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {μ u : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, t * u) ∈ U) (hf0 : f (μ, 0) = 0) :
    f (μ, u) = u * dividedSlope f (μ, u) := eq_smul_dividedSlope hU hf hseg hf0

/-- Zero-set factorization (`f (μ, 0) = 0`): `f (μ, u) = 0 ↔ u = 0 ∨ dividedSlope f (μ, u) = 0`. -/
theorem apply_eq_zero_iff_dividedSlope_eq_zero {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {μ u : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, t * u) ∈ U)
    (hf0 : f (μ, 0) = 0) : f (μ, u) = 0 ↔ u = 0 ∨ dividedSlope f (μ, u) = 0 := by
  rw [eq_mul_dividedSlope hU hf hseg hf0, mul_eq_zero]

/-- Quotient formula (`u ≠ 0`, `f (μ, 0) = 0`): `dividedSlope f (μ, u) = f (μ, u) / u`. -/
theorem dividedSlope_eq_div_of_ne_zero {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {μ u : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, t * u) ∈ U) (hf0 : f (μ, 0) = 0)
    (hu : u ≠ 0) : dividedSlope f (μ, u) = f (μ, u) / u := by
  rw [eq_div_iff hu, mul_comm, ← eq_mul_dividedSlope hU hf hseg hf0]

/-- **`C^k` regularity of `Bifurcation.dividedSlope`** on open sets star-shaped toward `u = 0`. -/
theorem contDiffOn_dividedSlope {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {k : ℕ∞} (hU : IsOpen U)
    (hstar : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t * p.2) ∈ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f U) : ContDiffOn ℝ k (dividedSlope f) U := by
  have hg : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) U :=
    (hf.fderiv_of_isOpen hU (WithTop.coe_le_coe.mpr le_rfl)).clm_apply contDiffOn_const
  have hcomp : ContDiffOn ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ fderiv ℝ f (q.1.1, q.2 * q.1.2) (0, 1))
      ((fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2)) ⁻¹' U) :=
    hg.comp (by fun_prop : ContDiff ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2))).contDiffOn
      fun _ hq ↦ hq
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    (integrable_const (1 : ℝ)) continuous_subtypeVal (hU.preimage (by fun_prop)) hcomp
    (fun p hp t ↦ hstar p hp t.val t.property)).congr fun p hp ↦ ?_
  rw [dividedSlope, TauCeti.intervalIntegral_eq_integral_unitInterval]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  have hdiff := (hf.contDiffAt (hU.mem_nhds (hstar p hp t.val t.property))).differentiableAt
      (by simp)
  rw [one_smul, (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun μ y ↦ f (μ, y)) hdiff).deriv]; rfl

/-- Local open rectangle around `(μ₀, 0)` inside `Ω` with `C^k` regularity and factorization. -/
theorem exists_rect_contDiffOn_dividedSlope [CompleteSpace F] {f : ℝ × ℝ → F} {Ω : Set (ℝ × ℝ)}
    {μ₀ : ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω) (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0) :
    ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ), Ioo (μ₀ - δ₁) (μ₀ + δ₁) ×ˢ Ioo (-δ₂) δ₂ ⊆ Ω ∧
      ContDiffOn ℝ k (dividedSlope f) (Ioo (μ₀ - δ₁) (μ₀ + δ₁) ×ˢ Ioo (-δ₂) δ₂) ∧
      ∀ μ ∈ Ioo (μ₀ - δ₁) (μ₀ + δ₁), ∀ u ∈ Ioo (-δ₂) δ₂, f (μ, u) = u • dividedSlope f (μ, u) := by
  have hnhds : Ω ∈ 𝓝 (μ₀, (0 : ℝ)) := hΩ.mem_nhds hmem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
  obtain ⟨δ₁, hδ₁, hA_sub⟩ := Metric.mem_nhds_iff.mp hA; obtain ⟨δ₂, hδ₂, hB_sub⟩ :=
    Metric.mem_nhds_iff.mp hB
  set W := Ioo (μ₀ - δ₁) (μ₀ + δ₁) ×ˢ Ioo (-δ₂) δ₂; have hW_sub : W ⊆ Ω := fun ⟨_, _⟩ ⟨hμ, hu⟩ ↦
    hAB ⟨hA_sub (by rwa [Real.ball_eq_Ioo]), hB_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩
  have hW_star : ∀ p ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t * p.2) ∈ W := fun ⟨_, u⟩ ⟨hμ, hu⟩ _ ht ↦
    ⟨hμ, by nlinarith [hu.1, hu.2, ht.1, ht.2], by nlinarith [hu.1, hu.2, ht.1, ht.2]⟩
  exact ⟨δ₁, hδ₁, δ₂, hδ₂, hW_sub, contDiffOn_dividedSlope (isOpen_Ioo.prod isOpen_Ioo) hW_star
    (hf.mono hW_sub), fun μ hμ u hu ↦ eq_smul_dividedSlope (isOpen_Ioo.prod isOpen_Ioo)
    ((hf.mono hW_sub).of_le (WithTop.coe_le_coe.mpr le_add_self))
    (fun t ht ↦ hW_star (μ, u) ⟨hμ, hu⟩ t ht) (hf0 μ (hW_sub ⟨hμ, by linarith, by linarith⟩))⟩

/-- Parameter derivative of `Bifurcation.dividedSlope` along `u = 0` at `μ₀`. -/
theorem deriv_dividedSlope_fst_zero [CompleteSpace F] (f : ℝ × ℝ → F) (μ₀ : ℝ) :
    deriv (fun μ ↦ dividedSlope f (μ, 0)) μ₀ = deriv (fun μ ↦ deriv (fun y ↦ f (μ, y)) 0) μ₀ := by
  rw [funext (dividedSlope_zero_right f)]

/-- Mixed-Fréchet-derivative form of `deriv (fun μ ↦ dividedSlope f (μ, 0)) μ₀` for `C²` maps. -/
theorem deriv_dividedSlope_fst_zero_eq_fderiv [CompleteSpace F] {f : ℝ × ℝ → F} {μ₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f (μ₀, 0)) :
    deriv (fun μ ↦ dividedSlope f (μ, 0)) μ₀ = fderiv ℝ (fderiv ℝ f) (μ₀, 0) (1, 0) (0, 1) := by
  rw [deriv_dividedSlope_fst_zero, deriv_deriv_comm (by simpa using hf)]
  exact TauCeti.deriv_deriv_slice_left hf (by simp)

private lemma hasDerivAt_integral_weighted_dilation {h : ℝ → F} {V : Set ℝ} {w : ℝ → ℝ} {u : ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 1 h V) (hw : ContDiff ℝ 1 w)
    (hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t * u ∈ V) :
    HasDerivAt (fun v ↦ ∫ t in (0 : ℝ)..1, w t • h (t * v))
      (∫ t in (0 : ℝ)..1, (w t * t) • deriv h (t * u)) u := by
  set G : ℝ × ℝ → F := fun q ↦ w q.2 • h (q.2 * q.1)
  set W : Set (ℝ × ℝ) := (fun q : ℝ × ℝ ↦ q.2 * q.1) ⁻¹' V; have hW : IsOpen W :=
    hV.preimage (by fun_prop)
  have hGW : ContDiffOn ℝ 1 G W := (hw.comp contDiff_snd).contDiffOn.smul
    (hh.comp (by fun_prop : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2 * q.1)).contDiffOn fun _ hq ↦ hq)
  have hsub : {u} ×ˢ Set.uIcc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨u', t⟩ ⟨hu', ht⟩; have h1 : u' = u := mem_singleton_iff.mp hu'; rw [h1]; exact hseg t ht
  refine ((TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hW hGW hsub).2).congr_deriv
    (intervalIntegral.integral_congr fun t ht ↦ ?_)
  have hdh := ((hh.contDiffAt (hV.mem_nhds (hseg t ht))).differentiableAt one_ne_zero).hasDerivAt
  have hcomp : HasDerivAt (fun v ↦ h (t * v)) (t • deriv h (t * u)) u :=
    HasDerivAt.scomp (h := fun v : ℝ ↦ t * v) u hdh (by simpa using (hasDerivAt_id u).const_mul t)
  exact (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun v s ↦ G (v, s))
    ((hGW.contDiffAt (hW.mem_nhds (hsub (mk_mem_prod (mem_singleton u) ht)))).differentiableAt
      one_ne_zero)).unique (by simpa only [G, Pi.smul_def, smul_smul] using hcomp.const_smul (w t))

private lemma iteratedDeriv_integral_dilation {h : ℝ → F} {V : Set ℝ} (hV : IsOpen V) (m : ℕ)
    (hh : ContDiffOn ℝ (m : ℕ) h V) (u : ℝ) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t * u ∈ V) :
    iteratedDeriv m (fun v ↦ ∫ t in (0 : ℝ)..1, h (t * v)) u =
      ∫ t in (0 : ℝ)..1, t ^ m • iteratedDeriv m h (t * u) := by
  induction m generalizing u with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc.image (by fun_prop : Continuous fun t : ℝ ↦ t * u)
      ).exists_thickening_subset_open hV (by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht)
    have hev : iteratedDeriv m (fun v ↦ ∫ t in (0 : ℝ)..1, h (t * v)) =ᶠ[𝓝 u]
        fun v ↦ ∫ t in (0 : ℝ)..1, t ^ m • iteratedDeriv m h (t * v) := by
      filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
      refine ih (hh.of_le (by norm_cast; omega)) v fun t ht ↦
        hth (Metric.mem_thickening_iff.mpr ⟨t * u, ⟨t, ht, rfl⟩, ?_⟩)
      rw [Metric.mem_ball, Real.dist_eq] at hv; rw [Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg ht.1]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hv
    have hhm : ContDiffOn ℝ 1 (iteratedDeriv m h) V :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hV.uniqueDiffOn).mp hh).2.congr
        fun x hx ↦ (iteratedDerivWithin_of_isOpen hV hx).symm
    rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_integral_weighted_dilation hV hhm
      (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t ^ m) (u := u)
      fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; exact hseg t ht).deriv]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [pow_succ, iteratedDeriv_succ]

/-- **Higher spatial jet formula:** `(m + 1)⁻¹ • iteratedDeriv (m + 1) (fun y ↦ f (μ₀, y)) 0`. -/
theorem iteratedDeriv_dividedSlope_snd_zero [CompleteSpace F] {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)}
    {μ₀ : ℝ} {m : ℕ} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    (hmem : (μ₀, (0 : ℝ)) ∈ U) : iteratedDeriv m (fun u ↦ dividedSlope f (μ₀, u)) 0 =
      ((m : ℝ) + 1)⁻¹ • iteratedDeriv (m + 1) (fun y ↦ f (μ₀, y)) 0 := by
  set V : Set ℝ := (fun y : ℝ ↦ (μ₀, y)) ⁻¹' U; have hV : IsOpen V := hU.preimage (by fun_prop)
  have hg : ContDiffOn ℝ (m + 1 : ℕ) (fun y ↦ f (μ₀, y)) V :=
    hf.comp (by fun_prop : ContDiff ℝ (m + 1 : ℕ) (fun y : ℝ ↦ (μ₀, y))).contDiffOn fun _ hy ↦ hy
  rw [show (fun u ↦ dividedSlope f (μ₀, u)) =
      fun u ↦ ∫ t in (0 : ℝ)..1, deriv (fun y ↦ f (μ₀, y)) (t * u) from rfl,
    iteratedDeriv_integral_dilation hV m (hg.deriv_of_isOpen hV (by norm_cast)) 0
      (fun t _ ↦ by simpa [V] using hmem)]
  simp only [mul_zero, intervalIntegral.integral_smul_const, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero, one_div, ← iteratedDeriv_succ']

/-- **First spatial jet formula for `Bifurcation.dividedSlope` (`m = 1`).** -/
theorem deriv_dividedSlope_snd_zero [CompleteSpace F] {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {μ₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hmem : (μ₀, (0 : ℝ)) ∈ U) :
    deriv (fun u ↦ dividedSlope f (μ₀, u)) 0 = (2 : ℝ)⁻¹ • deriv (deriv (fun y ↦ f (μ₀, y))) 0 := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one, show (1 : ℝ) + 1 = 2 by norm_num] using
    iteratedDeriv_dividedSlope_snd_zero (m := 1) hU hf hmem

/-- **Second spatial jet formula for `Bifurcation.dividedSlope` (`m = 2`).** -/
theorem deriv_deriv_dividedSlope_snd_zero [CompleteSpace F] {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)}
    {μ₀ : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (hmem : (μ₀, (0 : ℝ)) ∈ U) :
    deriv (deriv (fun u ↦ dividedSlope f (μ₀, u))) 0 =
      (3 : ℝ)⁻¹ • iteratedDeriv 3 (fun y ↦ f (μ₀, y)) 0 := by
  have h := iteratedDeriv_dividedSlope_snd_zero (m := 2) hU hf hmem
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h; rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

/-- **Symmetry transport.** Globally odd `y ↦ f (μ, y)` gives even `u ↦ dividedSlope f (μ, u)`. -/
theorem dividedSlope_neg_snd_of_odd {f : ℝ × ℝ → F} {μ u : ℝ} (hodd : ∀ y, f (μ, -y) = -f (μ, y)) :
    dividedSlope f (μ, -u) = dividedSlope f (μ, u) := by
  rw [dividedSlope, dividedSlope]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd := deriv_comp_neg (fun y ↦ f (μ, y)) (t * u)
  rw [show (fun y ↦ f (μ, -y)) = fun y ↦ -f (μ, y) from funext hodd, deriv.fun_neg] at hd
  simpa [mul_neg] using neg_inj.mp hd.symm

/-- **Local symmetry transport** on open `U` containing `{μ} × [0, u]`. -/
theorem dividedSlope_neg_snd_of_odd_on {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {μ u : ℝ} (hU : IsOpen U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, t * u) ∈ U) (hodd : ∀ y, (μ, y) ∈ U → f (μ, -y) = -f (μ, y)) :
    dividedSlope f (μ, -u) = dividedSlope f (μ, u) := by
  rw [dividedSlope, dividedSlope]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hev : (fun y ↦ f (μ, -y)) =ᶠ[𝓝 (t * u)] fun y ↦ -f (μ, y) := by
    filter_upwards [(hU.preimage (by fun_prop : Continuous fun y : ℝ ↦ (μ, y))).mem_nhds
      (hseg t ht)] with y hy using hodd y hy
  dsimp only; rw [mul_neg]; refine neg_inj.mp ((deriv_comp_neg (fun y ↦ f (μ, y)) _).symm.trans ?_)
  rw [hev.deriv_eq, deriv.fun_neg]

/-- Local odd symmetry in the second variable forces `deriv (deriv (fun y ↦ f (μ₀, y))) 0 = 0`. -/
theorem deriv_deriv_snd_zero_of_odd {f : ℝ × ℝ → F} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} (hΩ : IsOpen Ω)
    (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hodd : ∀ y, (μ₀, y) ∈ Ω → f (μ₀, -y) = -f (μ₀, y)) :
    deriv (deriv (fun y ↦ f (μ₀, y))) 0 = 0 := by
  set g : ℝ → F := fun y ↦ f (μ₀, y); have hev : (fun y ↦ g (-y)) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ -g y := by
    filter_upwards [(hΩ.preimage (by fun_prop : Continuous fun y : ℝ ↦ (μ₀, y))).mem_nhds hmem]
      with y hy using hodd y hy
  have h1 : deriv (deriv (fun y ↦ g (-y))) 0 = deriv (deriv g) 0 := by
    simpa using TauCeti.deriv_deriv_comp_mul_left (-1 : ℝ) g 0
  have hd1 : deriv (fun y ↦ g (-y)) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ -deriv g y :=
    hev.deriv.mono fun y hy ↦ by rw [hy, deriv.fun_neg]
  have h2 : deriv (deriv (fun y ↦ g (-y))) 0 = -deriv (deriv g) 0 := by
    rw [hd1.deriv_eq, deriv.fun_neg]
  exact smul_right_injective F (two_ne_zero' ℝ)
    (by simpa [two_smul] using eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2))
end DividedSlope
section PrivateHelpers
private lemma hasDerivAt_comp_pair_at {g : ℝ × ℝ → ℝ} {α β : ℝ → ℝ} {x₀ a b : ℝ}
    (hg : DifferentiableAt ℝ g (α x₀, β x₀)) (hα : HasDerivAt α a x₀) (hβ : HasDerivAt β b x₀) :
    HasDerivAt (fun x ↦ g (α x, β x)) (deriv (fun μ ↦ g (μ, β x₀)) (α x₀) * a +
      deriv (fun y ↦ g (α x₀, y)) (β x₀) * b) x₀ := by
  have hc : HasDerivAt (fun x ↦ g (α x, β x)) (fderiv ℝ g (α x₀, β x₀) (a, b)) x₀ := by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (f := fun x ↦ (α x, β x)) x₀
      hg.hasFDerivAt (HasDerivAt.prodMk hα hβ)
  have hg_μ : fderiv ℝ g (α x₀, β x₀) (1, 0) = deriv (fun μ ↦ g (μ, β x₀)) (α x₀) :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ y ↦ g (μ, y)) hg).deriv.symm
  have hg_y : fderiv ℝ g (α x₀, β x₀) (0, 1) = deriv (fun y ↦ g (α x₀, y)) (β x₀) :=
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun μ y ↦ g (μ, y)) hg).deriv.symm
  refine hc.congr_deriv (by rw [show ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) +
    b • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul, hg_μ, hg_y]; simp [mul_comm])

private lemma deriv_snd_along_implicitCurve_at {f : ℝ × ℝ → ℝ} {μCurve : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f (μCurve x, x)) (hμC : DifferentiableAt ℝ μCurve x)
    (hzero : ∀ᶠ y in 𝓝 x, f (μCurve y, y) = 0) :
    deriv (fun y ↦ f (μCurve x, y)) x = -deriv (fun μ ↦ f (μ, x)) (μCurve x) * deriv μCurve x := by
  have h := (hasDerivAt_comp_pair_at (β := fun y ↦ y) hf hμC.hasDerivAt (hasDerivAt_id x)).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero); linarith

private lemma exists_ift_first_coord {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ x₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (μ₀, x₀) = 0) (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ μCurve x₀ = μ₀ ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), μCurve x ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (μ, x) = 0 ↔ μ = μCurve x) ∧
        deriv μCurve x₀ = -deriv (fun x ↦ f (μ₀, x)) x₀ / deriv (fun μ ↦ f (μ, x₀)) μ₀ := by
  set g : ℝ × ℝ → ℝ := fun q ↦ f (q.2, q.1); have hS := hΩ.preimage continuous_swap
  have hg : ContDiffOn ℝ k g (Prod.swap ⁻¹' Ω) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ hq
  have hn : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hk) (by decide)
  have hgAt : ContDiffAt ℝ k g (x₀, μ₀) := hg.contDiffAt (hS.mem_nhds hmem)
  have hval_r : (fderiv ℝ g (x₀, μ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      deriv (fun μ ↦ f (μ, x₀)) μ₀ := by simpa [g, spatialFDeriv_apply] using
    (hasFDerivAt_timeSlice (hgAt.differentiableAt hn)).hasDerivAt.deriv.symm
  have hinv : (fderiv ℝ g (x₀, μ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨Units.mk0 _ (hval_r.symm ▸ hμ) • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (by simp)⟩
  obtain ⟨U, hU, hxU, hψc⟩ := hg.exists_isOpen_contDiffOn_implicitFunction hS hmem hn hinv
  set ψ := hgAt.implicitFunction hn hinv; have hψ0 : ψ x₀ = μ₀ :=
    hgAt.implicitFunction_apply_self hn hinv
  have hev_iff : ∀ᶠ v : ℝ × ℝ in 𝓝 (x₀, μ₀), g v = 0 ↔ ψ v.1 = v.2 := by
    simpa [g, hf0] using hgAt.eventually_apply_eq_iff_implicitFunction hn hinv
  have hnhds : Prod.swap ⁻¹' Ω ∩ {v : ℝ × ℝ | g v = 0 ↔ ψ v.1 = v.2} ∈ 𝓝 (x₀, μ₀) :=
    Filter.inter_mem (hS.mem_nhds hmem) hev_iff
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
  obtain ⟨η, hη, hB_sub⟩ := Metric.mem_nhds_iff.mp hB
  have hpre : ψ ⁻¹' Metric.ball μ₀ η ∈ 𝓝 x₀ := hψ0 ▸
    (hgAt.contDiffAt_implicitFunction hn hinv).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (ψ x₀) hη)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hU.mem_nhds hxU) hA) hpre)
  have hIoo (c r : ℝ) : Ioo (c - r) (c + r) = Metric.ball c r := (Real.ball_eq_Ioo c r).symm
  refine ⟨ε, hε, η, hη, ?_, ψ, hIoo x₀ ε ▸ hψc.mono fun x hx ↦ (hε_sub hx).1.1, hψ0,
    fun x hx ↦ by rw [hIoo] at hx ⊢; exact (hε_sub hx).2, fun μ hμ' x hx' ↦ ?_, ?_⟩
  · rintro ⟨μ, x⟩ ⟨hμ', hx'⟩; dsimp only at hμ' hx'; rw [hIoo] at hμ' hx'
    exact (@hAB (x, μ) ⟨(hε_sub hx').1.2, hB_sub hμ'⟩).1
  · rw [hIoo] at hμ' hx'; simpa [g, eq_comm] using (@hAB (x, μ) ⟨(hε_sub hx').1.2, hB_sub hμ'⟩).2
  · have hzero : ∀ᶠ x in 𝓝 x₀, f (ψ x, x) = 0 := by
      filter_upwards [Ioo_mem_nhds (sub_lt_self x₀ hε) (lt_add_of_pos_right x₀ hε)] with x hx
      rw [hIoo] at hx; exact (@hAB (x, ψ x) ⟨(hε_sub hx).1.2, hB_sub (hε_sub hx).2⟩).2.mpr rfl
    have hrel := deriv_snd_along_implicitCurve_at (μCurve := ψ) (x := x₀)
      (hψ0.symm ▸ (hf.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt hn)
      ((hgAt.contDiffAt_implicitFunction hn hinv).differentiableAt hn) hzero
    rw [hψ0] at hrel; rw [eq_div_iff hμ]; linarith

private lemma deriv_deriv_implicitCurve_of_deriv_eq_zero {f : ℝ × ℝ → ℝ} {μCurve : ℝ → ℝ}
    {μ₀ x₀ : ℝ} (hf : ContDiffAt ℝ 2 f (μ₀, x₀)) (hμC : ContDiffAt ℝ 2 μCurve x₀)
    (hpt : μCurve x₀ = μ₀) (hzero : ∀ᶠ x in 𝓝 x₀, f (μCurve x, x) = 0)
    (hd0 : deriv μCurve x₀ = 0) (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0) : deriv (deriv μCurve) x₀ =
      -deriv (deriv (fun x ↦ f (μ₀, x))) x₀ / deriv (fun μ ↦ f (μ, x₀)) μ₀ := by
  set γ : ℝ → ℝ × ℝ := fun x ↦ (μCurve x, x); have hγ0 : γ x₀ = (μ₀, x₀) := Prod.ext hpt rfl
  have hγ : ContDiffAt ℝ 2 γ x₀ := hμC.prodMk contDiffAt_id
  have hcomp2 := TauCeti.iteratedDeriv_two_comp (hγ0 ▸ hf) hγ
  have hzero' : (f ∘ γ) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := hzero
  rw [hzero'.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_const', deriv_const'] at hcomp2
  have hdγ : deriv γ x₀ = (0, 1) := by
    rw [(HasDerivAt.prodMk ((hμC.differentiableAt (by norm_num)).hasDerivAt)
      (hasDerivAt_id x₀) : HasDerivAt γ (deriv μCurve x₀, 1) x₀).deriv, hd0]
  have hd2γ : iteratedDeriv 2 γ x₀ = (deriv (deriv μCurve) x₀, 0) := by
    have hev_dγ : deriv γ =ᶠ[𝓝 x₀] fun x ↦ (deriv μCurve x, (1 : ℝ)) := by
      filter_upwards [(hμC.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with x hx
      exact (HasDerivAt.prodMk ((hx.differentiableAt one_ne_zero).hasDerivAt)
        (hasDerivAt_id x) : HasDerivAt γ (deriv μCurve x, 1) x).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dγ.deriv_eq]
    exact (HasDerivAt.prodMk (((hμC.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt) (hasDerivAt_const x₀ (1 : ℝ)) :
        HasDerivAt (fun x ↦ (deriv μCurve x, (1 : ℝ))) (deriv (deriv μCurve) x₀, 0) x₀).deriv
  have hslice2 : fderiv ℝ (fderiv ℝ f) (μ₀, x₀) (0, 1) (0, 1) =
      deriv (deriv (fun x ↦ f (μ₀, x))) x₀ := by
    have hs := TauCeti.fderiv_fderiv_slice_right_apply hf 1 1
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hs.symm
  have hf_μ : fderiv ℝ f (μ₀, x₀) (1, 0) = deriv (fun μ ↦ f (μ, x₀)) μ₀ :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ x ↦ f (μ, x))
      (hf.differentiableAt (by norm_num))).deriv.symm
  rw [hγ0, hdγ, hd2γ, hslice2, show ((deriv (deriv μCurve) x₀, (0 : ℝ)) : ℝ × ℝ) =
    deriv (deriv μCurve) x₀ • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, hf_μ, smul_eq_mul] at hcomp2
  rw [eq_div_iff hμ]; linarith

private lemma exists_turning_point_pos {ψ : ℝ → ℝ} {x₀ μ₀ ε : ℝ} (hε : 0 < ε)
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (x₀ - ε) (x₀ + ε))) (hψ0 : ψ x₀ = μ₀) (hd0 : deriv ψ x₀ = 0)
    (hdd : 0 < deriv (deriv ψ) x₀) :
    ∃ ε' ∈ Ioo 0 ε, (∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), x ≠ x₀ → μ₀ < ψ x) ∧
      ∃ η_raw > (0 : ℝ), ∀ μ ∈ Ioo μ₀ (μ₀ + η_raw), ∃ x₁ ∈ Ioo (x₀ - ε') x₀,
        ∃ x₂ ∈ Ioo x₀ (x₀ + ε'), {x ∈ Ioo (x₀ - ε') (x₀ + ε') | ψ x = μ} = {x₁, x₂} := by
  have hψ1 : ContDiffOn ℝ 1 (deriv ψ) _ := hψ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (((hψ1.continuousOn_deriv_of_isOpen isOpen_Ioo
    le_rfl).continuousAt (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
      x₀ ∈ Ioo (x₀ - ε) (x₀ + ε)))).eventually (lt_mem_nhds hdd))
  set ε' := min (ε / 2) (δ / 2); have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hδ)
  have hε'_le_ε : ε' ≤ ε / 2 := min_le_left _ _; have hsub_Ioo : Icc (x₀ - ε') (x₀ + ε') ⊆
    Ioo (x₀ - ε) (x₀ + ε) := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd_mono : StrictMonoOn (deriv ψ) (Icc (x₀ - ε') (x₀ + ε')) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hψ1.continuousOn.mono hsub_Ioo) fun x hx ↦ by
      have hx' := interior_subset hx; apply hδ_ball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx'.1, min_le_right (ε / 2) (δ / 2)],
        by linarith [hx'.2, min_le_right (ε / 2) (δ / 2)]⟩
  have hx0_Icc : x₀ ∈ Icc (x₀ - ε') (x₀ + ε') := ⟨by linarith, by linarith⟩
  have hcontL := hψ.continuousOn.mono fun x (hx : x ∈ Icc (x₀ - ε') x₀) ↦
    hsub_Ioo ⟨hx.1, by linarith [hx.2]⟩
  have hcontR := hψ.continuousOn.mono fun x (hx : x ∈ Icc x₀ (x₀ + ε')) ↦
    hsub_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hanti : StrictAntiOn ψ (Icc (x₀ - ε') x₀) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hcontL fun x hx ↦ by
      rw [interior_Icc] at hx; simpa [hd0] using hd_mono ⟨hx.1.le, by linarith [hx.2]⟩ hx0_Icc hx.2
  have hmono : StrictMonoOn ψ (Icc x₀ (x₀ + ε')) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hcontR fun x hx ↦ by
      rw [interior_Icc] at hx; simpa [hd0] using hd_mono hx0_Icc ⟨by linarith [hx.1], hx.2.le⟩ hx.1
  have hgt : ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), x ≠ x₀ → μ₀ < ψ x := fun x hx hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · simpa [hψ0] using hanti ⟨hx.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · simpa [hψ0] using hmono ⟨le_rfl, by linarith⟩ ⟨hgt'.le, hx.2⟩ hgt'
  set dL := ψ (x₀ - ε') - μ₀; set dR := ψ (x₀ + ε') - μ₀
  refine ⟨ε', ⟨hε'_pos, by linarith⟩, hgt, min dL dR,
    lt_min (sub_pos.mpr (hgt (x₀ - ε') ⟨le_rfl, by linarith⟩ (by linarith)))
      (sub_pos.mpr (hgt (x₀ + ε') ⟨by linarith, le_rfl⟩ (by linarith))), fun μ hμ ↦ ?_⟩
  obtain ⟨x₁, hx₁_Icc, hx₁_eq⟩ := intermediate_value_Icc' (by linarith : x₀ - ε' ≤ x₀) hcontL
    ⟨hψ0 ▸ hμ.1.le, (by linarith [hμ.2, min_le_left dL dR] : μ ≤ ψ (x₀ - ε'))⟩
  obtain ⟨x₂, hx₂_Icc, hx₂_eq⟩ := intermediate_value_Icc (by linarith : x₀ ≤ x₀ + ε') hcontR
    ⟨hψ0 ▸ hμ.1.le, (by linarith [hμ.2, min_le_right dL dR] : μ ≤ ψ (x₀ + ε'))⟩
  have hx₁_Ioo : x₁ ∈ Ioo (x₀ - ε') x₀ := ⟨lt_of_le_of_ne hx₁_Icc.1 fun h ↦ by
      linarith [show ψ (x₀ - ε') = μ from h ▸ hx₁_eq, hμ.2, min_le_left dL dR],
    lt_of_le_of_ne hx₁_Icc.2 fun h ↦ by linarith [show μ₀ = μ from hψ0 ▸ h ▸ hx₁_eq, hμ.1]⟩
  have hx₂_Ioo : x₂ ∈ Ioo x₀ (x₀ + ε') := ⟨lt_of_le_of_ne hx₂_Icc.1 fun h ↦ by
      linarith [show μ₀ = μ from hψ0 ▸ h.symm ▸ hx₂_eq, hμ.1],
    lt_of_le_of_ne hx₂_Icc.2 fun h ↦ by
      linarith [show ψ (x₀ + ε') = μ from h ▸ hx₂_eq, hμ.2, min_le_right dL dR]⟩
  refine ⟨x₁, hx₁_Ioo, x₂, hx₂_Ioo, ?_⟩; ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]; refine ⟨fun ⟨hx_Ioo, hx_eq⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x x₀ with hlt | rfl | hgt'
    · exact Or.inl (hanti.injOn ⟨hx_Ioo.1.le, hlt.le⟩ hx₁_Icc (hx_eq.trans hx₁_eq.symm))
    · exact absurd (hψ0.symm.trans hx_eq) hμ.1.ne
    · exact Or.inr (hmono.injOn ⟨hgt'.le, hx_Ioo.2.le⟩ hx₂_Icc (hx_eq.trans hx₂_eq.symm))
  · rintro (rfl | rfl); exacts [⟨⟨hx₁_Ioo.1, by linarith [hx₁_Ioo.2]⟩, hx₁_eq⟩,
      ⟨⟨by linarith [hx₂_Ioo.1], hx₂_Ioo.2⟩, hx₂_eq⟩]

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  have hp {c : ℝ} (hc : 0 < c) : Real.sign (c * b) = Real.sign b := by
    rcases lt_trichotomy b 0 with hb | rfl | hb; · rw [Real.sign_of_neg hb, Real.sign_of_neg
      (mul_neg_of_pos_of_neg hc hb)]
    · simp
    · rw [Real.sign_of_pos hb, Real.sign_of_pos (mul_pos hc hb)]
  rcases lt_trichotomy a 0 with ha | rfl | ha; · rw [Real.sign_of_neg ha,
    show a * b = -((-a) * b) by ring, Real.sign_neg, hp (neg_pos.mpr ha), neg_one_mul]
  · simp
  · rw [Real.sign_of_pos ha, hp ha, one_mul]

private lemma neg_of_sign_eq_neg_one {r : ℝ} (h : Real.sign r = -1) : r < 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr; · exact hr
  · simp at h
  · rw [Real.sign_of_pos hr] at h; norm_num at h

private lemma shrink_saddleNode_sign {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μCurve : ℝ → ℝ}
    {μ₀ x₀ ε₀ : ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f Ω) (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0)
    (hxx : deriv (deriv (fun x ↦ f (μ₀, x))) x₀ ≠ 0) (hε₀ : 0 < ε₀)
    (hμC : ContDiffOn ℝ k μCurve (Ioo (x₀ - ε₀) (x₀ + ε₀))) (hμC0 : μCurve x₀ = μ₀)
    (hd1 : deriv μCurve x₀ = 0) (hd2 : deriv (deriv μCurve) x₀ =
      -deriv (deriv (fun x ↦ f (μ₀, x))) x₀ / deriv (fun μ ↦ f (μ, x₀)) μ₀)
    (hstab : ∀ x ∈ Ioo (x₀ - ε₀) (x₀ + ε₀),
      deriv (fun y ↦ f (μCurve x, y)) x = -deriv (fun μ ↦ f (μ, x)) (μCurve x) * deriv μCurve x) :
    ∃ ε ∈ Ioo 0 ε₀, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), x ≠ x₀ → deriv (fun y ↦ f (μCurve x, y)) x ≠ 0 ∧
      Real.sign (deriv (fun y ↦ f (μCurve x, y)) x) =
        Real.sign (deriv (deriv (fun y ↦ f (μ₀, y))) x₀) * Real.sign (x - x₀) := by
  have hk2 : (2 : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hk
  have hIoo := Ioo_mem_nhds (sub_lt_self x₀ hε₀) (lt_add_of_pos_right x₀ hε₀)
  have hfμ_c : ContinuousOn (fun p ↦ fderiv ℝ f p (1, 0)) Ω :=
    ((hf.of_le (le_trans (by norm_num) hk2)).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
      continuousOn_const
  have hpair_c := (hμC.continuousOn.continuousAt hIoo).prodMk continuousAt_id
  have hdf_c : ContinuousAt (fun x ↦ deriv (fun μ ↦ f (μ, x)) (μCurve x)) x₀ :=
    (ContinuousAt.comp (hfμ_c.continuousAt (hΩ.mem_nhds (by rwa [hμC0]))) hpair_c).congr (by
      filter_upwards [hpair_c.preimage_mem_nhds (hΩ.mem_nhds (by rwa [hμC0]))] with x hx
      exact (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ y ↦ f (μ, y))
        (((hf.contDiffAt (hΩ.mem_nhds hx)).of_le hk2).differentiableAt (by norm_num))).deriv.symm)
  have hd_diff := (((hμC.of_le hk2).deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt
    hIoo).differentiableAt one_ne_zero
  set q : ℝ → ℝ := fun x ↦ -deriv (fun μ ↦ f (μ, x)) (μCurve x) * dslope (deriv μCurve) x₀ x
  have hq0 : q x₀ = deriv (deriv (fun y ↦ f (μ₀, y))) x₀ := by
    simp only [q, hμC0, dslope_same, hd2]; field_simp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((continuousAt_const.mul (hdf_c.neg.mul
    (continuousAt_dslope_same.mpr hd_diff))).eventually (lt_mem_nhds (hq0 ▸ mul_self_pos.mpr hxx)))
  refine ⟨min (ε₀ / 2) δ, ⟨lt_min (half_pos hε₀) hδ,
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)⟩, fun x hx hne ↦ ?_⟩
  have hfac : deriv (fun y ↦ f (μCurve x, y)) x = q x * (x - x₀) := by
    rw [hstab x ⟨by linarith [hx.1, min_le_left (ε₀ / 2) δ],
      by linarith [hx.2, min_le_left (ε₀ / 2) δ]⟩,
      ← show (x - x₀) * dslope (deriv μCurve) x₀ x = deriv μCurve x by
        simpa [hd1] using sub_smul_dslope (deriv μCurve) x₀ x]; dsimp only [q]; ring
  have hq_pos : 0 < q x₀ * q x := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
    ⟨by linarith [hx.1, min_le_right (ε₀ / 2) δ], by linarith [hx.2, min_le_right (ε₀ / 2) δ]⟩)
  have hq_sgn := (eq_inv_of_mul_eq_one_right ((real_sign_mul _ _).symm.trans
    (Real.sign_of_pos hq_pos))).trans (Real.inv_sign _)
  exact ⟨hfac ▸ mul_ne_zero (fun hz ↦ by simp [hz] at hq_pos) (sub_ne_zero.mpr hne),
    by rw [hfac, real_sign_mul, hq_sgn, hq0]⟩

private lemma hasDerivAt_spatialDeriv_along_transcritical {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {uBranch : ℝ → ℝ} {μ₀ : ℝ} (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω)
    (hf2 : ContDiffOn ℝ 2 f Ω) (huu : deriv (deriv (fun u ↦ f (μ₀, u))) 0 ≠ 0)
    (huB0 : uBranch μ₀ = 0) (huB_deriv : HasDerivAt uBranch (-2 *
      deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ / deriv (deriv (fun u ↦ f (μ₀, u))) 0) μ₀) :
    HasDerivAt (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) (deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀)
        μ₀ ∧ HasDerivAt (fun μ ↦ deriv (fun u ↦ f (μ, u)) (uBranch μ))
        (-deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) μ₀ := by
  set fy : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (0, 1); have hfy_c1 : ContDiffOn ℝ 1 fy Ω :=
    (hf2.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hfy_eq : ∀ p ∈ Ω, fy p = deriv (fun u ↦ f (p.1, u)) p.2 := fun p hp ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun μ u ↦ f (μ, u))
      ((hf2.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num))).deriv.symm
  have hev_fst : (fun μ ↦ fy (μ, 0)) =ᶠ[𝓝 μ₀] fun μ ↦ deriv (fun u ↦ f (μ, u)) 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (hΩ.mem_nhds hmem)] with μ hμΩ using hfy_eq (μ, 0) hμΩ
  have hev_snd : (fun u ↦ fy (μ₀, u)) =ᶠ[𝓝 (0 : ℝ)] deriv (fun u ↦ f (μ₀, u)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (hΩ.mem_nhds hmem)] with u huΩ using hfy_eq (μ₀, u) huΩ
  have hc := hasDerivAt_comp_pair_at (α := fun μ ↦ μ)
    (huB0.symm ▸ (hfy_c1.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt one_ne_zero)
    (hasDerivAt_id μ₀) huB_deriv
  have hev_comp : (fun μ ↦ deriv (fun u ↦ f (μ, u)) (uBranch μ)) =ᶠ[𝓝 μ₀]
      fun μ ↦ fy (μ, uBranch μ) := by
    filter_upwards [((HasDerivAt.prodMk (hasDerivAt_id μ₀) huB_deriv).continuousAt
      ).preimage_mem_nhds (hΩ.mem_nhds (by rwa [id_eq, huB0]))] with μ hμΩ using
      (hfy_eq (μ, uBranch μ) hμΩ).symm
  refine ⟨(hf2.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt_deriv_snd.hasDerivAt,
    (hc.congr_of_eventuallyEq hev_comp).congr_deriv (by
      simp only [huB0, hev_fst.deriv_eq, hev_snd.deriv_eq]; field_simp; ring)⟩
end PrivateHelpers
section SaddleNode
/-- **Saddle-node (fold) bifurcation theorem:** `C^k` fold graph, curvature, and stability. -/
theorem exists_saddleNode_branch {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ x₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (μ₀, x₀) = 0) (hx0 : deriv (fun x ↦ f (μ₀, x)) x₀ = 0)
    (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0) (hxx : deriv (deriv (fun x ↦ f (μ₀, x))) x₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ μCurve x₀ = μ₀ ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), μCurve x ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (μ, x) = 0 ↔ μ = μCurve x) ∧
        deriv μCurve x₀ = 0 ∧ deriv (deriv μCurve) x₀ = -deriv (deriv (fun x ↦ f (μ₀, x))) x₀ /
          deriv (fun μ ↦ f (μ, x₀)) μ₀ ∧ deriv (deriv μCurve) x₀ ≠ 0 ∧ (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε),
          deriv (fun y ↦ f (μCurve x, y)) x = -deriv (fun μ ↦ f (μ, x)) (μCurve x) *
            deriv μCurve x) := by
  obtain ⟨ε, hε, η, hη, hsub, μCurve, hμC, hμC0, hμC_mem, hiff, hd1⟩ :=
    exists_ift_first_coord hΩ hmem (le_trans (by norm_num) hk) hf hf0 hμ
  rw [hx0, neg_zero, zero_div] at hd1; have hk2 : (2 : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hk
  have hIoo := Ioo_mem_nhds (sub_lt_self x₀ hε) (lt_add_of_pos_right x₀ hε)
  have hd2 := deriv_deriv_implicitCurve_of_deriv_eq_zero ((hf.contDiffAt (hΩ.mem_nhds hmem)).of_le
    hk2) ((hμC.contDiffAt hIoo).of_le hk2) hμC0
    (eventually_of_mem hIoo fun x hx ↦ (hiff (μCurve x) (hμC_mem x hx) x hx).mpr rfl) hd1 hμ
  refine ⟨ε, hε, η, hη, hsub, μCurve, hμC, hμC0, hμC_mem, hiff, hd1, hd2,
    hd2 ▸ div_ne_zero (neg_ne_zero.mpr hxx) hμ, fun x hx ↦ deriv_snd_along_implicitCurve_at
      (((hf.contDiffAt (hΩ.mem_nhds (hsub ⟨hμC_mem x hx, hx⟩))).of_le hk2).differentiableAt
        (by norm_num)) (((hμC.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le hk2).differentiableAt
        (by norm_num)) (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        (hiff (μCurve y) (hμC_mem y hy) y hy).mpr rfl)⟩

/-- **Saddle-node linearized stability sign law across the fold.** -/
theorem exists_saddleNode_sign_deriv {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ x₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (μ₀, x₀) = 0) (hx0 : deriv (fun x ↦ f (μ₀, x)) x₀ = 0)
    (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0) (hxx : deriv (deriv (fun x ↦ f (μ₀, x))) x₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ μCurve x₀ = μ₀ ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (μ, x) = 0 ↔ μ = μCurve x) ∧
        ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), x ≠ x₀ → deriv (fun y ↦ f (μCurve x, y)) x ≠ 0 ∧
          Real.sign (deriv (fun y ↦ f (μCurve x, y)) x) =
            Real.sign (deriv (deriv (fun y ↦ f (μ₀, y))) x₀) * Real.sign (x - x₀) := by
  obtain ⟨ε₀, hε₀, η, hη, hsub₀, μCurve, hμC, hμC0, -, hiff, hd1, hd2, -, hstab⟩ :=
    exists_saddleNode_branch hΩ hmem hk hf hf0 hx0 hμ hxx
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hsign⟩ :=
    shrink_saddleNode_sign hΩ hmem hk hf hμ hxx hε₀ hμC hμC0 hd1 hd2 hstab
  have hsubε : Ioo (x₀ - ε) (x₀ + ε) ⊆ Ioo (x₀ - ε₀) (x₀ + ε₀) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨ε, hε_pos, η, hη, (prod_mono Subset.rfl hsubε).trans hsub₀, μCurve, hμC.mono hsubε,
    hμC0, fun μ hμ' x hx ↦ hiff μ hμ' x (hsubε hx), hsign⟩

/-- **Supercritical (right-opening) saddle-node turning point and stability exchange.** -/
theorem exists_saddleNode_supercritical {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ x₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (μ₀, x₀) = 0) (hx0 : deriv (fun x ↦ f (μ₀, x)) x₀ = 0)
    (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0)
    (hturn : 0 < -deriv (deriv (fun x ↦ f (μ₀, x))) x₀ / deriv (fun μ ↦ f (μ, x₀)) μ₀) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ μCurve x₀ = μ₀ ∧
        deriv μCurve x₀ = 0 ∧ 0 < deriv (deriv μCurve) x₀ ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), x ≠ x₀ → μ₀ < μCurve x) ∧
        (∀ μ ∈ Ioo (μ₀ - η) μ₀, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (μ, x) ≠ 0) ∧
        {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (μ₀, x) = 0} = {x₀} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo μ₀ (μ₀ + η₀), ∃ x₁ ∈ Ioo (x₀ - ε) x₀, ∃ x₂ ∈ Ioo x₀ (x₀ + ε),
          {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (μ, x) = 0} = {x₁, x₂}) ∧ (∀ x₁ ∈ Ioo (x₀ - ε) x₀,
          ∀ x₂ ∈ Ioo x₀ (x₀ + ε), deriv (fun y ↦ f (μCurve x₁, y)) x₁ *
            deriv (fun y ↦ f (μCurve x₂, y)) x₂ < 0) := by
  have hxx : deriv (deriv (fun x ↦ f (μ₀, x))) x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hturn
  obtain ⟨ε₀, hε₀, η, hη, hsub₀, μCurve, hμC, hμC0, -, hiff, hd1, hd2, -, hstab_eq⟩ :=
    exists_saddleNode_branch hΩ hmem hk hf hf0 hx0 hμ hxx
  obtain ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, hsign⟩ :=
    shrink_saddleNode_sign hΩ hmem hk hf hμ hxx hε₀ hμC hμC0 hd1 hd2 hstab_eq
  have hε₁_sub : Ioo (x₀ - ε₁) (x₀ + ε₁) ⊆ Ioo (x₀ - ε₀) (x₀ + ε₀) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ε, ⟨hε_pos, hε_lt₁⟩, hgt_μ₀, η_raw, hη_raw_pos, htwo_raw⟩ := exists_turning_point_pos
    hε₁_pos ((hμC.mono hε₁_sub).of_le (WithTop.coe_le_coe.mpr hk)) hμC0 hd1 (hd2 ▸ hturn)
  have hs₁ : Ioo (x₀ - ε) (x₀ + ε) ⊆ Ioo (x₀ - ε₁) (x₀ + ε₁) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs₀ := hs₁.trans hε₁_sub; set η₀ := min (η / 2) η_raw
  have hη₀_lt : η₀ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  refine ⟨ε, hε_pos, η, hη, (prod_mono Subset.rfl hs₀).trans hsub₀, μCurve, hμC.mono hs₀, hμC0,
    hd1, hd2 ▸ hturn, fun x hx hne ↦ hgt_μ₀ x (Ioo_subset_Icc_self hx) hne, ?_, ?_,
    ⟨η₀, ⟨lt_min (half_pos hη) hη_raw_pos, hη₀_lt⟩, ?_⟩, ?_⟩
  · intro μ hμ' x hx hfx; have heq := (hiff μ ⟨hμ'.1, by linarith [hμ'.2]⟩ x (hs₀ hx)).mp hfx
    rcases eq_or_ne x x₀ with rfl | hne; · exact hμ'.2.ne (hμC0 ▸ heq)
    linarith [hμ'.2, heq, hgt_μ₀ x (Ioo_subset_Icc_self hx) hne]
  · ext x; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; refine ⟨fun ⟨hx, hfx⟩ ↦ ?_, ?_⟩
    · have heq := (hiff μ₀ ⟨by linarith, by linarith⟩ x (hs₀ hx)).mp hfx
      by_contra hne; linarith [hgt_μ₀ x (Ioo_subset_Icc_self hx) hne]
    · rintro rfl; exact ⟨⟨by linarith, by linarith⟩, hf0⟩
  · intro μ hμ'; obtain ⟨x₁, hx₁, x₂, hx₂, hset⟩ := htwo_raw μ
      ⟨hμ'.1, lt_of_lt_of_le hμ'.2 (add_le_add_right (min_le_right _ _) μ₀)⟩
    refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩; rw [← hset]; ext x; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by
      rw [hiff μ ⟨by linarith [hμ'.1], by linarith [hμ'.2, hη₀_lt]⟩ x (hs₀ hx), eq_comm]
  · intro x₁ hx₁ x₂ hx₂
    have h₁ := (hsign x₁ (hs₁ ⟨hx₁.1, by linarith [hx₁.2]⟩) hx₁.2.ne).2
    have h₂ := (hsign x₂ (hs₁ ⟨by linarith [hx₂.1], hx₂.2⟩) hx₂.1.ne').2
    refine neg_of_sign_eq_neg_one (by
      rw [real_sign_mul, h₁, h₂, Real.sign_of_neg (sub_neg.mpr hx₁.2),
        Real.sign_of_pos (sub_pos.mpr hx₂.1)]
      rcases Real.sign_apply_eq_of_ne_zero _ hxx with hs | hs <;> rw [hs] <;> ring)

/-- **Subcritical (left-opening) saddle-node turning point and stability exchange.** -/
theorem exists_saddleNode_subcritical {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ x₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (μ₀, x₀) = 0) (hx0 : deriv (fun x ↦ f (μ₀, x)) x₀ = 0)
    (hμ : deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0)
    (hturn : -deriv (deriv (fun x ↦ f (μ₀, x))) x₀ / deriv (fun μ ↦ f (μ, x₀)) μ₀ < 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ μCurve x₀ = μ₀ ∧
        deriv μCurve x₀ = 0 ∧ deriv (deriv μCurve) x₀ < 0 ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), x ≠ x₀ → μCurve x < μ₀) ∧
        (∀ μ ∈ Ioo μ₀ (μ₀ + η), ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (μ, x) ≠ 0) ∧
        {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (μ₀, x) = 0} = {x₀} ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo (μ₀ - η₀) μ₀, ∃ x₁ ∈ Ioo (x₀ - ε) x₀, ∃ x₂ ∈ Ioo x₀ (x₀ + ε),
          {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (μ, x) = 0} = {x₁, x₂}) ∧ (∀ x₁ ∈ Ioo (x₀ - ε) x₀,
          ∀ x₂ ∈ Ioo x₀ (x₀ + ε), deriv (fun y ↦ f (μCurve x₁, y)) x₁ *
            deriv (fun y ↦ f (μCurve x₂, y)) x₂ < 0) := by
  set g : ℝ × ℝ → ℝ := fun p ↦ f (-p.1, p.2); set Ω' : Set (ℝ × ℝ) := (fun p ↦ (-p.1, p.2)) ⁻¹' Ω
  have hg : ContDiffOn ℝ k g Ω' :=
    hf.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ h ↦ h
  have hgμ_eq : deriv (fun μ ↦ g (μ, x₀)) (-μ₀) = -deriv (fun μ ↦ f (μ, x₀)) μ₀ := by
    simpa [g] using deriv_comp_neg (fun μ ↦ f (μ, x₀)) (-μ₀)
  have hgxx_eq : deriv (deriv (fun x ↦ g (-μ₀, x))) x₀ = deriv (deriv (fun x ↦ f (μ₀, x))) x₀ := by
    simp [g]
  obtain ⟨ε, hε, η, hη, hsub', νCurve, hνC, hνC0, hdν1, hdν2, hν_gt, hno, huniq0,
      ⟨η₀, hη₀, htwo⟩, hstab⟩ := exists_saddleNode_supercritical (hΩ.preimage (by fun_prop))
    (by simpa [Ω'] using hmem) hk hg (by simpa [g] using hf0) (by simpa [g] using hx0)
    (hgμ_eq ▸ neg_ne_zero.mpr hμ) (by rw [hgxx_eq, hgμ_eq, div_neg]; linarith)
  refine ⟨ε, hε, η, hη, fun ⟨μ, x⟩ ⟨hμ_in, hx_in⟩ ↦ by simpa [Ω'] using hsub' (show (-μ, x) ∈
    Ioo (-μ₀ - η) (-μ₀ + η) ×ˢ Ioo (x₀ - ε) (x₀ + ε) from ⟨⟨by linarith [hμ_in.2],
      by linarith [hμ_in.1]⟩, hx_in⟩), fun x ↦ -νCurve x, hνC.neg, by simp [hνC0],
    by simp [deriv.fun_neg, hdν1], ?_, fun x hx hne ↦ by linarith [hν_gt x hx hne],
    fun μ hμ_in x hx ↦ by simpa [g] using hno (-μ) ⟨by linarith [hμ_in.2],
      by linarith [hμ_in.1]⟩ x hx, by simpa [g] using huniq0, ⟨η₀, hη₀, fun μ hμ_in ↦ ?_⟩,
    fun x₁ hx₁ x₂ hx₂ ↦ by simpa [g] using hstab x₁ hx₁ x₂ hx₂⟩
  · rw [show deriv (fun x ↦ -νCurve x) = fun x ↦ -deriv νCurve x from funext fun _ ↦ deriv.fun_neg,
      deriv.fun_neg]; linarith
  · obtain ⟨x₁, hx₁, x₂, hx₂, hset⟩ := htwo (-μ) ⟨by linarith [hμ_in.2], by linarith [hμ_in.1]⟩
    exact ⟨x₁, hx₁, x₂, hx₂, by simpa [g] using hset⟩
end SaddleNode
section TranscriticalAndPitchfork
/-- **Universal secondary-branch bifurcation theorem via Hadamard divided slope.** -/
theorem exists_secondary_branch_of_dividedSlope {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ}
    {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω) (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0)
    (hdu0 : deriv (fun u ↦ f (μ₀, u)) 0 = 0)
    (htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧ μCurve 0 = μ₀ ∧
        (∀ u ∈ Ioo (-ε) ε, μCurve u ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧ (∀ u ∈ Ioo (-ε) ε,
          f (μCurve u, u) = 0) ∧ (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ u ∈ Ioo (-ε) ε,
          dividedSlope f (μ, u) = 0 ↔ μ = μCurve u) ∧ (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          ∀ u ∈ Ioo (-ε) ε, f (μ, u) = 0 ↔ u = 0 ∨ μ = μCurve u) ∧ deriv μCurve 0 =
          -deriv (deriv (fun u ↦ f (μ₀, u))) 0 /
            (2 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hW_sub, hG_c, hW_fac⟩ :=
    exists_rect_contDiffOn_dividedSlope hΩ hmem hf hf0
  obtain ⟨ε, hε, η, hη, hsub_W, μCurve, hμC, hμC0, hμC_mem, hG_iff, hd_μC⟩ :=
    exists_ift_first_coord (isOpen_Ioo.prod isOpen_Ioo)
      (⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ :
        (μ₀, (0 : ℝ)) ∈ Ioo (μ₀ - δ₁) (μ₀ + δ₁) ×ˢ Ioo (-δ₂) δ₂) hk hG_c
      (by rw [dividedSlope_zero_right, hdu0]) (by rwa [deriv_dividedSlope_fst_zero])
  simp only [zero_sub, zero_add] at hsub_W hμC hμC_mem hG_iff
  have hf2 : ContDiffOn ℝ 2 f Ω := hf.of_le (WithTop.coe_le_coe.mpr (add_le_add_left hk 1))
  rw [deriv_dividedSlope_fst_zero, deriv_dividedSlope_snd_zero hΩ hf2 hmem, smul_eq_mul,
    show -((2 : ℝ)⁻¹ * deriv (deriv (fun u ↦ f (μ₀, u))) 0) /
        deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ = -deriv (deriv (fun u ↦ f (μ₀, u))) 0 /
        (2 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) by field_simp] at hd_μC
  have hfac_sub μ (hμ : μ ∈ Ioo (μ₀ - η) (μ₀ + η)) u (hu : u ∈ Ioo (-ε) ε) :
      f (μ, u) = u * dividedSlope f (μ, u) :=
    let h_in_W := hsub_W (mk_mem_prod hμ hu); hW_fac μ h_in_W.1 u h_in_W.2
  refine ⟨ε, hε, η, hη, hsub_W.trans hW_sub, μCurve, hμC, hμC0, hμC_mem, ?_, hG_iff,
    fun μ hμ u hu ↦ by rw [hfac_sub μ hμ u hu, mul_eq_zero, hG_iff μ hμ u hu], hd_μC⟩
  intro u hu; rw [hfac_sub (μCurve u) (hμC_mem u hu) u hu,
    (hG_iff (μCurve u) (hμC_mem u hu) u hu).mpr rfl, mul_zero]

/-- **Bifurcation point criterion via Hadamard divided slope.** -/
theorem isBifurcationPoint_of_dividedSlope {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hk : 1 ≤ k) (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0) (hdu0 : deriv (fun u ↦ f (μ₀, u)) 0 = 0)
    (htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ ≠ 0) : IsBifurcationPoint f μ₀ := by
  obtain ⟨ε, hε, -, -, -, μCurve, hμC, hμC0, -, hsol, -, -, -⟩ :=
    exists_secondary_branch_of_dividedSlope hΩ hmem hk hf hf0 hdu0 htrans
  have hIoo : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  exact IsBifurcationPoint.of_real_curve (hf0 μ₀ hmem) (hμC.continuousOn.continuousAt hIoo)
    continuousAt_id hμC0 rfl
    (eventually_nhdsWithin_iff.mpr (eventually_of_mem hIoo fun s hs hs0 ↦ ⟨hsol s hs, hs0⟩))

/-- **Transcritical bifurcation theorem:** `C^k` inverse branch and strict stability exchange. -/
theorem exists_transcritical_branch {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hk : 1 ≤ k) (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0) (hdu0 : deriv (fun u ↦ f (μ₀, u)) 0 = 0)
    (htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ ≠ 0)
    (huu : deriv (deriv (fun u ↦ f (μ₀, u))) 0 ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε ⊆ Ω ∧
      ∃ uBranch : ℝ → ℝ, ContDiffOn ℝ k uBranch (Ioo (μ₀ - η) (μ₀ + η)) ∧ uBranch μ₀ = 0 ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), uBranch μ ∈ Ioo (-ε) ε) ∧ (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          μ ≠ μ₀ → uBranch μ ≠ 0) ∧ (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), f (μ, uBranch μ) = 0) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ u ∈ Ioo (-ε) ε, f (μ, u) = 0 ↔ u = 0 ∨ u = uBranch μ) ∧
        deriv uBranch μ₀ = -2 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ /
          deriv (deriv (fun u ↦ f (μ₀, u))) 0 ∧ deriv uBranch μ₀ ≠ 0 ∧
        HasDerivAt (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) (deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0)
          μ₀) μ₀ ∧ HasDerivAt (fun μ ↦ deriv (fun u ↦ f (μ, u)) (uBranch μ)) (-deriv (fun μ ↦
          deriv (fun u ↦ f (μ, u)) 0) μ₀) μ₀ ∧ (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), μ ≠ μ₀ →
          deriv (fun u ↦ f (μ, u)) 0 * deriv (fun u ↦ f (μ, u)) (uBranch μ) < 0) := by
  obtain ⟨ε₀, hε₀, η₀, hη₀, hsub₀, μCurve, hμC, hμC0, -, -, -, hzero_iff, hd_μC⟩ :=
    exists_secondary_branch_of_dividedSlope hΩ hmem hk hf hf0 hdu0 htrans
  set a := deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀
  set b := deriv (deriv (fun u ↦ f (μ₀, u))) 0; have hd_μC_ne : deriv μCurve 0 ≠ 0 :=
    hd_μC ▸ div_ne_zero (neg_ne_zero.mpr huu) (mul_ne_zero two_ne_zero htrans)
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  let e : ℝ ≃L[ℝ] ℝ := Units.mk0 (deriv μCurve 0) hd_μC_ne • ContinuousLinearEquiv.refl ℝ ℝ
  have he : (e : ℝ →L[ℝ] ℝ) = fderiv ℝ μCurve 0 :=
    ContinuousLinearMap.ext_ring (by simp [e])
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘ_sub, hΘ_symm_c⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hμC isOpen_Ioo h0_mem (WithTop.coe_le_coe.mpr hk) he
  obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp (Θ.open_source.mem_nhds h0Θ)
  have hε_sub_src : Ioo (-ε) ε ⊆ Θ.source :=
    fun u hu ↦ hε_ball (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  have hε_sub_ε₀ := hε_sub_src.trans hΘ_sub
  have hμ0_tgt : μ₀ ∈ Θ.target := by rw [← hμC0, ← hΘ_coe]; exact Θ.map_source h0Θ
  have hsymm0 : Θ.symm μ₀ = 0 := by have hl := Θ.left_inv h0Θ; rwa [hΘ_coe, hμC0] at hl
  have hpre_ε : Θ.symm ⁻¹' Ioo (-ε) ε ∈ 𝓝 μ₀ := (Θ.continuousAt_symm hμ0_tgt).preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (by rw [hsymm0]; exact ⟨by linarith, by linarith⟩))
  have hn0 : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := fun h0' ↦ absurd (WithTop.coe_inj.mp h0' ▸ hk) (by decide)
  have hsymm_diff := ((hΘ_symm_c.contDiffAt (Θ.open_target.mem_nhds hμ0_tgt)).differentiableAt
    hn0).hasDerivAt
  have hμC_diff : HasDerivAt μCurve (deriv μCurve 0) (Θ.symm μ₀) :=
    hsymm0.symm ▸ ((hμC.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt hn0).hasDerivAt
  have hid : (fun μ ↦ μCurve (Θ.symm μ)) =ᶠ[𝓝 μ₀] id := by
    filter_upwards [Θ.open_target.mem_nhds hμ0_tgt] with μ hμt; simpa [hΘ_coe] using Θ.right_inv hμt
  have hprod_d : deriv μCurve 0 * deriv Θ.symm μ₀ = 1 := ((HasDerivAt.comp μ₀ hμC_diff
    hsymm_diff).congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id μ₀)
  have hd_uB : deriv Θ.symm μ₀ = -2 * a / b := by
    rw [eq_inv_of_mul_eq_one_right hprod_d, hd_μC]; change (-b / (2 * a))⁻¹ = -2 * a / b; field_simp
  have hf2 : ContDiffOn ℝ 2 f Ω := hf.of_le (WithTop.coe_le_coe.mpr (add_le_add_left hk 1))
  set φ₀ : ℝ → ℝ := fun μ ↦ deriv (fun u ↦ f (μ, u)) 0
  set φ₁ : ℝ → ℝ := fun μ ↦ deriv (fun u ↦ f (μ, u)) (Θ.symm μ)
  obtain ⟨hφ₀_d, hφ₁_d⟩ := hasDerivAt_spatialDeriv_along_transcritical hΩ hmem hf2 huu hsymm0
    (hd_uB ▸ hsymm_diff)
  have hev_dslope : ∀ᶠ μ in 𝓝 μ₀, dslope φ₀ μ₀ μ * dslope φ₁ μ₀ μ < 0 :=
    ((continuousAt_dslope_same.mpr hφ₀_d.differentiableAt).mul
      (continuousAt_dslope_same.mpr hφ₁_d.differentiableAt)).eventually (gt_mem_nhds (by
        simp only [Pi.mul_apply, dslope_same, hφ₁_d.deriv]
        nlinarith [sq_pos_of_ne_zero htrans]))
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem
    (Filter.inter_mem (Ioo_mem_nhds (sub_lt_self μ₀ hη₀) (lt_add_of_pos_right μ₀ hη₀))
      (Θ.open_target.mem_nhds hμ0_tgt)) hpre_ε) hev_dslope)
  have hη_mem μ (hμ : μ ∈ Ioo (μ₀ - η) (μ₀ + η)) :
      ((μ ∈ Ioo (μ₀ - η₀) (μ₀ + η₀) ∧ μ ∈ Θ.target) ∧ Θ.symm μ ∈ Ioo (-ε) ε) ∧
        dslope φ₀ μ₀ μ * dslope φ₁ μ₀ μ < 0 := hη_ball (by rwa [Real.ball_eq_Ioo])
  refine ⟨ε, hε, η, hη, fun ⟨μ, u⟩ ⟨hμ, hu⟩ ↦ hsub₀ ⟨(hη_mem μ hμ).1.1.1, hε_sub_ε₀ hu⟩,
    Θ.symm, hΘ_symm_c.mono fun μ hμ ↦ (hη_mem μ hμ).1.1.2, hsymm0,
    fun μ hμ ↦ (hη_mem μ hμ).1.2, ?_, ?_, ?_, hd_uB,
    hd_uB ▸ div_ne_zero (mul_ne_zero (by norm_num) htrans) huu, hφ₀_d, hφ₁_d, ?_⟩
  · intro μ hμ hne hz; exact hne (hμC0 ▸ hz ▸ hΘ_coe ▸ Θ.right_inv (hη_mem μ hμ).1.1.2).symm
  · intro μ hμ; have hr := Θ.right_inv (hη_mem μ hμ).1.1.2; rw [hΘ_coe] at hr
    exact (hzero_iff μ (hη_mem μ hμ).1.1.1 _ (hε_sub_ε₀ (hη_mem μ hμ).1.2)).mpr (Or.inr hr.symm)
  · intro μ hμ u hu; rw [hzero_iff μ (hη_mem μ hμ).1.1.1 u (hε_sub_ε₀ hu)]
    exact or_congr_right ⟨fun hμ_eq ↦ (hμ_eq ▸ hΘ_coe ▸ Θ.left_inv (hε_sub_src hu)).symm,
      fun h ↦ by subst h; simpa [hΘ_coe] using (Θ.right_inv (hη_mem μ hμ).1.1.2).symm⟩
  · intro μ hμ hne; change φ₀ μ * φ₁ μ < 0
    rw [show φ₀ μ = (μ - μ₀) * dslope φ₀ μ₀ μ by simpa [φ₀, hdu0] using
      (sub_smul_dslope φ₀ μ₀ μ).symm, show φ₁ μ = (μ - μ₀) * dslope φ₁ μ₀ μ by
      simpa [φ₁, hsymm0, hdu0] using (sub_smul_dslope φ₁ μ₀ μ).symm]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), (hη_mem μ hμ).2]

/-- **Pitchfork second-derivative formula** along any `C²` curve solving `dividedSlope f = 0`. -/
theorem deriv_deriv_secondary_branch_of_pitchfork {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {μCurve : ℝ → ℝ} {μ₀ : ℝ} (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hf : ContDiffOn ℝ 3 f Ω)
    (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0)
    (htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ ≠ 0)
    (huu0 : deriv (deriv (fun u ↦ f (μ₀, u))) 0 = 0)
    (huuu : iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 ≠ 0) (hμC : ContDiffAt ℝ 2 μCurve 0)
    (hμC0 : μCurve 0 = μ₀) (hzero : ∀ᶠ u in 𝓝 (0 : ℝ), dividedSlope f (μCurve u, u) = 0) :
    deriv μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = -iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 /
        (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) ∧ deriv (deriv μCurve) 0 ≠ 0 := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, -, hG_c, -⟩ := exists_rect_contDiffOn_dividedSlope (k := 2) hΩ hmem
    (hf.of_le (by norm_num : (((2 : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ 3)) hf0
  have hmemW : (μ₀, (0 : ℝ)) ∈ Ioo (μ₀ - δ₁) (μ₀ + δ₁) ×ˢ Ioo (-δ₂) δ₂ :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hGAt2 := hG_c.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmemW)
  have hG_μ : deriv (fun μ ↦ dividedSlope f (μ, 0)) μ₀ ≠ 0 := by rwa [deriv_dividedSlope_fst_zero]
  have hrel := deriv_snd_along_implicitCurve_at (hμC0.symm ▸ hGAt2.differentiableAt (by norm_num))
    (hμC.differentiableAt (by norm_num)) hzero
  rw [hμC0, deriv_dividedSlope_snd_zero hΩ (hf.of_le (by norm_num)) hmem, huu0, smul_zero] at hrel
  have hd1 : deriv μCurve 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hG_μ
  have hd2 := deriv_deriv_implicitCurve_of_deriv_eq_zero hGAt2 hμC hμC0 hzero hd1 hG_μ
  rw [deriv_deriv_dividedSlope_snd_zero hΩ hf hmem, deriv_dividedSlope_fst_zero, smul_eq_mul,
    show -((3 : ℝ)⁻¹ * iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0) /
        deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ = -iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 /
        (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) by field_simp] at hd2
  exact ⟨hd1, hd2, hd2 ▸ div_ne_zero (neg_ne_zero.mpr huuu) (mul_ne_zero (by norm_num) htrans)⟩

/-- **Even symmetry of the secondary bifurcation branch under odd spatial symmetry.** -/
theorem secondary_branch_even_of_odd {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μCurve : ℝ → ℝ}
    {μ₀ ε η : ℝ} (hΩ : IsOpen Ω) (hsub : Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε ⊆ Ω)
    (hodd : ∀ μ u, (μ, u) ∈ Ω → f (μ, -u) = -f (μ, u))
    (hμC_mem : ∀ u ∈ Ioo (-ε) ε, μCurve u ∈ Ioo (μ₀ - η) (μ₀ + η)) (hG_iff :
      ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ u ∈ Ioo (-ε) ε, dividedSlope f (μ, u) = 0 ↔ μ = μCurve u) :
    ∀ u ∈ Ioo (-ε) ε, μCurve (-u) = μCurve u := fun u hu ↦ by
  have hμ_in := hμC_mem u hu; have heven := dividedSlope_neg_snd_of_odd_on (u := u) hΩ (fun t
    ⟨ht0, ht1⟩ ↦ hsub ⟨hμ_in, by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩) (hodd _)
  rw [(hG_iff (μCurve u) hμ_in u hu).mpr rfl] at heven
  exact ((hG_iff (μCurve u) hμ_in (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).mp heven).symm

/-- If an odd function `g` on `(-ε, ε)` has root set `{0, u₁, u₂}`, then `u₁ = -u₂`. -/
theorem pitchfork_roots_neg_eq_of_odd {g : ℝ → ℝ} {ε u₁ u₂ : ℝ}
    (hodd : ∀ u ∈ Ioo (-ε) ε, g (-u) = -g u)
    (hroots : {u ∈ Ioo (-ε) ε | g u = 0} = {0, u₁, u₂}) : u₁ = -u₂ := by
  have hneg {x : ℝ} (hx : x ∈ ({0, u₁, u₂} : Set ℝ)) : -x ∈ ({0, u₁, u₂} : Set ℝ) := by
    rw [← hroots] at hx ⊢
    exact ⟨⟨neg_lt_neg hx.1.2, neg_lt.mp hx.1.1⟩, by rw [hodd x hx.1, hx.2, neg_zero]⟩
  have h1 := hneg (Or.inr (Or.inl rfl)); have h2 := hneg (Or.inr (Or.inr rfl))
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> linarith

/-- **Supercritical pitchfork bifurcation theorem:** curvature and `1`-to-`3` multiplicity. -/
theorem exists_pitchfork_supercritical {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0) (hdu0 : deriv (fun u ↦ f (μ₀, u)) 0 = 0)
    (htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ ≠ 0)
    (huu0 : deriv (deriv (fun u ↦ f (μ₀, u))) 0 = 0) (hpitch : 0 <
      -iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 /
        (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀)) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧ μCurve 0 = μ₀ ∧ deriv μCurve 0 = 0 ∧
        deriv (deriv μCurve) 0 = -iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 /
          (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) ∧ 0 < deriv (deriv μCurve) 0 ∧
        (∀ u ∈ Ioo (-ε) ε, u ≠ 0 → μ₀ < μCurve u) ∧
        (∀ μ ∈ Ioc (μ₀ - η) μ₀, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0}) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo μ₀ (μ₀ + η₀), ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε,
          {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0, u₁, u₂}) := by
  have huuu : iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 ≠ 0 := fun h0 ↦ by simp [h0] at hpitch
  obtain ⟨ε₀, hε₀, η, hη, hsub₀, μCurve, hμC, hμC0, hμC_mem, -, hG_iff, hzero_iff, -⟩ :=
    exists_secondary_branch_of_dividedSlope hΩ hmem (le_trans (by norm_num) hk) hf hf0 hdu0 htrans
  have hf3 : ContDiffOn ℝ 3 f Ω := hf.of_le (WithTop.coe_le_coe.mpr (add_le_add_left hk 1))
  have hk2 : (2 : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hk
  have h00 : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  have hIoo0_nhds := isOpen_Ioo.mem_nhds h00
  obtain ⟨hd1, hd2, -⟩ := deriv_deriv_secondary_branch_of_pitchfork
    hΩ hmem hf3 hf0 htrans huu0 huuu ((hμC.contDiffAt hIoo0_nhds).of_le hk2) hμC0
    (by filter_upwards [hIoo0_nhds] with u hu using (hG_iff (μCurve u) (hμC_mem u hu) u hu).mpr rfl)
  have hIoo_zero : Ioo ((0 : ℝ) - ε₀) ((0 : ℝ) + ε₀) = Ioo (-ε₀) ε₀ := by simp
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hgt_μ₀, η_raw, hη_raw_pos, htwo_raw⟩ := exists_turning_point_pos hε₀
    (hIoo_zero.symm ▸ hμC.of_le hk2) hμC0 hd1 (hd2 ▸ hpitch)
  simp only [zero_sub, zero_add] at hgt_μ₀ htwo_raw; set η₀ := min (η / 2) η_raw
  have hIoo_sub₀ : Ioo (-ε) ε ⊆ Ioo (-ε₀) ε₀ := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hη₀_lt : η₀ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  refine ⟨ε, hε_pos, η, hη, (prod_mono Subset.rfl hIoo_sub₀).trans hsub₀, μCurve,
    hμC.mono hIoo_sub₀, hμC0, hd1, hd2, hd2 ▸ hpitch,
    fun u hu hne ↦ hgt_μ₀ u (Ioo_subset_Icc_self hu) hne, ?_,
    ⟨η₀, ⟨lt_min (half_pos hη) hη_raw_pos, hη₀_lt⟩, ?_⟩⟩
  · intro μ hμ_in; have hμ_Ioo : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := ⟨hμ_in.1, by linarith [hμ_in.2]⟩
    ext u; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; refine ⟨fun ⟨hu, hfu⟩ ↦ ?_, ?_⟩
    · rcases (hzero_iff μ hμ_Ioo u (hIoo_sub₀ hu)).mp hfu with rfl | hμ_eq; · rfl
      by_contra hne; linarith [hμ_in.2, hμ_eq, hgt_μ₀ u (Ioo_subset_Icc_self hu) hne]
    · rintro rfl; exact ⟨⟨by linarith, by linarith⟩, hf0 μ (hsub₀ ⟨hμ_Ioo, h00⟩)⟩
  · intro μ hμ; obtain ⟨u₁, hu₁, u₂, hu₂, hset⟩ := htwo_raw μ
      ⟨hμ.1, lt_of_lt_of_le hμ.2 (add_le_add_right (min_le_right _ _) μ₀)⟩
    have hμ_Ioo : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := ⟨by linarith [hμ.1], by linarith [hμ.2, hη₀_lt]⟩
    have hu₁_mem : u₁ ∈ {x ∈ Ioo (-ε) ε | μCurve x = μ} := by rw [hset]; exact Or.inl rfl
    have hu₂_mem : u₂ ∈ {x ∈ Ioo (-ε) ε | μCurve x = μ} := by rw [hset]; exact Or.inr rfl
    refine ⟨u₁, hu₁, u₂, hu₂, ?_⟩; ext u; simp only [Set.mem_ofPred_eq, mem_insert_iff,
      mem_singleton_iff]; refine ⟨fun ⟨hu, hfu⟩ ↦ ?_, ?_⟩
    · rcases (hzero_iff μ hμ_Ioo u (hIoo_sub₀ hu)).mp hfu with rfl | hμ_eq; · exact Or.inl rfl
      have hmem_pair : u ∈ ({u₁, u₂} : Set ℝ) := by rw [← hset]; exact ⟨hu, hμ_eq.symm⟩
      exact Or.inr (by simpa using hmem_pair)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by linarith, by linarith⟩, hf0 μ (hsub₀ ⟨hμ_Ioo, h00⟩)⟩
      · exact ⟨hu₁_mem.1, (hzero_iff μ hμ_Ioo _ (hIoo_sub₀ hu₁_mem.1)).mpr (Or.inr hu₁_mem.2.symm)⟩
      · exact ⟨hu₂_mem.1, (hzero_iff μ hμ_Ioo _ (hIoo_sub₀ hu₂_mem.1)).mpr (Or.inr hu₂_mem.2.symm)⟩

/-- **Subcritical pitchfork bifurcation theorem:** curvature and `3`-to-`1` multiplicity. -/
theorem exists_pitchfork_subcritical {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, (0 : ℝ)) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ Ω → f (μ, 0) = 0) (hdu0 : deriv (fun u ↦ f (μ₀, u)) 0 = 0)
    (htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ ≠ 0)
    (huu0 : deriv (deriv (fun u ↦ f (μ₀, u))) 0 = 0) (hpitch :
      -iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 /
        (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) < 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧ μCurve 0 = μ₀ ∧ deriv μCurve 0 = 0 ∧
        deriv (deriv μCurve) 0 = -iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 /
          (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀) ∧ deriv (deriv μCurve) 0 < 0 ∧
        (∀ u ∈ Ioo (-ε) ε, u ≠ 0 → μCurve u < μ₀) ∧
        (∀ μ ∈ Ico μ₀ (μ₀ + η), {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0}) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo (μ₀ - η₀) μ₀, ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε,
          {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0, u₁, u₂}) := by
  set g : ℝ × ℝ → ℝ := fun p ↦ f (-p.1, p.2); set Ω' : Set (ℝ × ℝ) := (fun p ↦ (-p.1, p.2)) ⁻¹' Ω
  have hg : ContDiffOn ℝ (k + 1 : ℕ∞) g Ω' :=
    hf.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ h ↦ h
  have hgtrans_eq : deriv (fun μ ↦ deriv (fun u ↦ g (μ, u)) 0) (-μ₀) =
      -deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) μ₀ := by
    simpa [g] using deriv_comp_neg (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) (-μ₀)
  have hguuu_eq : iteratedDeriv 3 (fun u ↦ g (-μ₀, u)) 0 = iteratedDeriv 3 (fun u ↦ f (μ₀, u)) 0 :=
    by simp [g]
  obtain ⟨ε, hε, η, hη, hsub', νCurve, hνC, hνC0, hdν1, hdν2, hdν_pos, hν_gt, htriv,
      ⟨η₀, hη₀, htwo⟩⟩ := exists_pitchfork_supercritical (hΩ.preimage (by fun_prop))
    (by simpa [Ω'] using hmem) hk hg (fun μ hμ ↦ hf0 (-μ) hμ) (by simpa [g] using hdu0)
    (hgtrans_eq ▸ neg_ne_zero.mpr htrans) (by simpa [g] using huu0)
    (by rw [hguuu_eq, hgtrans_eq, mul_neg, div_neg]; linarith)
  have hd_neg_curve : deriv (deriv (fun u ↦ -νCurve u)) 0 = -deriv (deriv νCurve) 0 := by
    rw [show deriv (fun u ↦ -νCurve u) = fun u ↦ -deriv νCurve u from funext fun _ ↦ deriv.fun_neg,
      deriv.fun_neg]
  refine ⟨ε, hε, η, hη, fun ⟨μ, u⟩ ⟨hμ_in, hu_in⟩ ↦ by simpa [Ω'] using hsub' (show (-μ, u) ∈
    Ioo (-μ₀ - η) (-μ₀ + η) ×ˢ Ioo (-ε) ε from ⟨⟨by linarith [hμ_in.2], by linarith [hμ_in.1]⟩,
      hu_in⟩), fun u ↦ -νCurve u, hνC.neg, by simp [hνC0], by simp [deriv.fun_neg, hdν1],
    by rw [hd_neg_curve, hdν2, hguuu_eq, hgtrans_eq, mul_neg, div_neg, neg_neg],
    by linarith [hd_neg_curve, hdν_pos], fun u hu hne ↦ by linarith [hν_gt u hu hne],
    fun μ hμ_in ↦ by simpa [g] using htriv (-μ) ⟨by linarith [hμ_in.2], by linarith [hμ_in.1]⟩,
    ⟨η₀, hη₀, fun μ hμ_in ↦ ?_⟩⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hset⟩ := htwo (-μ) ⟨by linarith [hμ_in.2], by linarith [hμ_in.1]⟩
  exact ⟨u₁, hu₁, u₂, hu₂, by simpa [g] using hset⟩
end TranscriticalAndPitchfork
section Witnesses
private lemma cubic_normalForm_jets (m s a c : ℝ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ m * p.1 + s * p.1 * p.2 + a * p.2 ^ 2 + c * p.2 ^ 3
    ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) f univ ∧ f (0, 0) = 0 ∧ (m = 0 → ∀ μ : ℝ, f (μ, 0) = 0) ∧
      deriv (fun μ ↦ f (μ, 0)) 0 = m ∧ deriv (fun u ↦ f (0, u)) 0 = 0 ∧
      deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) 0 = s ∧
      deriv (deriv (fun u ↦ f (0, u))) 0 = 2 * a ∧
      iteratedDeriv 3 (fun u ↦ f (0, u)) 0 = 6 * c := by
  intro f
  have hd1 : ∀ μ : ℝ, deriv (fun u ↦ f (μ, u)) = fun u ↦ s * μ + 2 * a * u + 3 * c * u ^ 2 := by
    intro μ; ext u; have hd : HasDerivAt (fun y : ℝ ↦ m * μ + s * μ * y + a * y ^ 2 + c * y ^ 3)
        (0 + s * μ * 1 + a * (2 * u ^ (2 - 1)) + c * (3 * u ^ (3 - 1))) u :=
      (((hasDerivAt_const u (m * μ)).add ((hasDerivAt_id u).const_mul (s * μ))).add
        ((hasDerivAt_pow 2 u).const_mul a)).add ((hasDerivAt_pow 3 u).const_mul c)
    rw [show (fun y : ℝ ↦ f (μ, y)) = fun y ↦ m * μ + s * μ * y + a * y ^ 2 + c * y ^ 3 from rfl,
      hd.deriv]; ring
  have hd2 : deriv (deriv (fun u ↦ f (0, u))) = fun u ↦ 2 * a + 6 * c * u := by
    rw [hd1 0]; ext u; have hd : HasDerivAt (fun y : ℝ ↦ s * 0 + 2 * a * y + 3 * c * y ^ 2)
        (0 + 2 * a * 1 + 3 * c * (2 * u ^ (2 - 1))) u :=
      ((hasDerivAt_const u (s * 0)).add ((hasDerivAt_id u).const_mul (2 * a))).add
        ((hasDerivAt_pow 2 u).const_mul (3 * c)); rw [hd.deriv]; ring
  refine ⟨by fun_prop, by simp [f], fun hm μ ↦ by simp [f, hm],
    by rw [show (fun μ : ℝ ↦ f (μ, 0)) = fun μ ↦ m * μ by ext μ; simp [f] ]; simp,
    by rw [hd1 0]; ring, ?_, by rw [hd2]; ring, ?_⟩
  · rw [show (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) = fun μ ↦ s * μ by ext μ; rw [hd1 μ]; ring]; simp
  · have hd : HasDerivAt (fun y : ℝ ↦ 2 * a + 6 * c * y) (0 + 6 * c * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (2 * a)).add ((hasDerivAt_id (0 : ℝ)).const_mul (6 * c))
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2, hd.deriv]; ring

/-- Smooth perturbed saddle-node witness `f(μ, x) = μ - x^2 - x^3` at `(0, 0)`. -/
theorem exists_perturbed_saddleNode_witness : let f : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2 ^ 2 - p.2 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) μCurve (Ioo (-ε) ε) ∧
      μCurve 0 = 0 ∧ deriv μCurve 0 = 0 ∧ 0 < deriv (deriv μCurve) 0 ∧
      (∀ μ ∈ Ioo (-η) 0, ∀ x ∈ Ioo (-ε) ε, f (μ, x) ≠ 0) ∧ (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo 0 η₀,
        ∃ x₁ ∈ Ioo (-ε) 0, ∃ x₂ ∈ Ioo 0 ε, {x ∈ Ioo (-ε) ε | f (μ, x) = 0} = {x₁, x₂}) := by
  intro f; obtain ⟨hf, hf00, -, hμ_val, hx0, -, hxx, -⟩ := cubic_normalForm_jets 1 0 (-1) (-1)
  rw [show (fun p : ℝ × ℝ ↦ 1 * p.1 + 0 * p.1 * p.2 + (-1) * p.2 ^ 2 + (-1) * p.2 ^ 3) = f by
    ext p; dsimp only [f]; ring] at hf hf00 hμ_val hx0 hxx
  obtain ⟨ε, hε, η, hη, -, μCurve, hμC, hμC0, hd1, hd2, -, hno, -, htwo, -⟩ :=
    exists_saddleNode_supercritical (f := f) (Ω := univ) (μ₀ := 0) (x₀ := 0) (k := ⊤) isOpen_univ
      (mem_univ _) (by decide) (hf.of_le le_rfl) hf00 hx0 (by rw [hμ_val]; exact one_ne_zero)
      (by rw [hxx, hμ_val]; norm_num)
  simp only [zero_sub, zero_add] at hμC hno htwo
  exact ⟨ε, hε, η, hη, μCurve, hμC, hμC0, hd1, hd2, hno, htwo⟩

/-- Smooth perturbed transcritical witness `f(μ, u) = μ * u - u^2 + u^3` at `(0, 0)`. -/
theorem exists_perturbed_transcritical_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 - p.2 ^ 2 + p.2 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ uBranch : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) uBranch (Ioo (-η) η) ∧ uBranch 0 = 0 ∧ deriv uBranch 0 = 1 ∧
      (∀ μ ∈ Ioo (-η) η, μ ≠ 0 → uBranch μ ≠ 0 ∧ f (μ, uBranch μ) = 0 ∧
        deriv (fun u ↦ f (μ, u)) 0 * deriv (fun u ↦ f (μ, u)) (uBranch μ) < 0) := by
  intro f; obtain ⟨hf, -, hf0, -, hdu0, htrans_val, huu_val, -⟩ := cubic_normalForm_jets 0 1 (-1) 1
  rw [show (fun p : ℝ × ℝ ↦ 0 * p.1 + 1 * p.1 * p.2 + (-1) * p.2 ^ 2 + 1 * p.2 ^ 3) = f by
    ext p; dsimp only [f]; ring] at hf hf0 hdu0 htrans_val huu_val
  obtain ⟨ε, hε, η, hη, -, uBranch, huB, huB0, -, huB_ne, huB_zero, -, hd_uB, -, -, -, hstab⟩ :=
    exists_transcritical_branch (Ω := univ) (μ₀ := 0) (k := ⊤) isOpen_univ (mem_univ _) (by decide)
      hf (fun μ _ ↦ hf0 rfl μ) hdu0 (by rw [htrans_val]; exact one_ne_zero)
      (by rw [huu_val]; norm_num)
  simp only [zero_sub, zero_add] at huB huB_ne huB_zero hstab; rw [htrans_val, huu_val] at hd_uB
  norm_num at hd_uB; exact ⟨ε, hε, η, hη, uBranch, huB, huB0, hd_uB,
    fun μ hμ hne ↦ ⟨huB_ne μ hμ hne, huB_zero μ hμ, hstab μ hμ hne⟩⟩

/-- Smooth supercritical pitchfork witness `f(μ, u) = μ * u - u^3` at `(0, 0)`. -/
theorem exists_supercritical_pitchfork_witness : let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 - p.2 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) μCurve (Ioo (-ε) ε) ∧
      μCurve 0 = 0 ∧ deriv μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = 2 ∧
      (∀ μ ∈ Ioc (-η) 0, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0}) ∧ (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo 0 η₀,
        ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0, u₁, u₂}) := by
  intro f; obtain ⟨hf, -, hf0, -, hdu0, htr, huu, huuu⟩ := cubic_normalForm_jets 0 1 0 (-1)
  rw [show (fun p : ℝ × ℝ ↦ 0 * p.1 + 1 * p.1 * p.2 + 0 * p.2 ^ 2 + (-1) * p.2 ^ 3) = f by
    ext p; dsimp only [f]; ring] at hf hf0 hdu0 htr huu huuu
  obtain ⟨ε, hε, η, hη, -, μCurve, hμC, hμC0, hd1, hd2, -, -, htriv, htwo⟩ :=
    exists_pitchfork_supercritical (Ω := univ) (μ₀ := 0) (k := ⊤) isOpen_univ (mem_univ _)
      (by decide) hf (fun μ _ ↦ hf0 rfl μ) hdu0 (by rw [htr]; exact one_ne_zero)
      (by rw [huu]; ring) (by rw [huuu, htr]; norm_num)
  simp only [zero_sub, zero_add] at htriv htwo; rw [huuu, htr] at hd2; norm_num at hd2
  exact ⟨ε, hε, η, hη, μCurve, hμC, hμC0, hd1, hd2, htriv, htwo⟩

/-- Smooth subcritical pitchfork witness `f(μ, u) = μ * u + u^3` at `(0, 0)`. -/
theorem exists_subcritical_pitchfork_witness : let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 + p.2 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) μCurve (Ioo (-ε) ε) ∧
      μCurve 0 = 0 ∧ deriv μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = -2 ∧
      (∀ μ ∈ Ico 0 η, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0}) ∧ (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo (-η₀) 0,
        ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0, u₁, u₂}) := by
  intro f; obtain ⟨hf, -, hf0, -, hdu0, htr, huu, huuu⟩ := cubic_normalForm_jets 0 1 0 1
  rw [show (fun p : ℝ × ℝ ↦ 0 * p.1 + 1 * p.1 * p.2 + 0 * p.2 ^ 2 + 1 * p.2 ^ 3) = f by
    ext p; dsimp only [f]; ring] at hf hf0 hdu0 htr huu huuu
  obtain ⟨ε, hε, η, hη, -, μCurve, hμC, hμC0, hd1, hd2, -, -, htriv, htwo⟩ :=
    exists_pitchfork_subcritical (Ω := univ) (μ₀ := 0) (k := ⊤) isOpen_univ (mem_univ _)
      (by decide) hf (fun μ _ ↦ hf0 rfl μ) hdu0 (by rw [htr]; exact one_ne_zero)
      (by rw [huu]; ring) (by rw [huuu, htr]; norm_num)
  simp only [zero_sub, zero_add] at htriv htwo; rw [huuu, htr] at hd2; norm_num at hd2
  exact ⟨ε, hε, η, hη, μCurve, hμC, hμC0, hd1, hd2, htriv, htwo⟩
end Witnesses
end Bifurcation
end
