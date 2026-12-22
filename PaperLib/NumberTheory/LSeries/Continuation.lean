module

public import PaperLib.NumberTheory.LSeries.Dilate
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LSeries.Continuation

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Algebra, Quotient Factorizations, and Differential Calculus of Analytic Continuations

This module defines the canonical entire extension `LSeries.entireExtension` of a Dirichlet series
(agreeing with `LSeries a` on its open right half-plane of absolute convergence when
`LSeries.HasEntireExtension a` holds, and `0` otherwise), establishes the algebraic, functorial,
quotient, and differential closure of connected-domain continuations `LSeries.IsContinuationOn` and
global entire extensions `LSeries.HasEntireExtension` / `LSeries.entireExtension`, proves the
meromorphic pole obstruction to entireness, and exhibits both negative (`1` / `ζ`, with a simple
pole at `s = 1`) and positive (`n ↦ (-1) ^ (n + 1)`, with value `Real.log 2` at `s = 1`) canonical
witnesses.

## Main declarations

- `LSeries.entireExtension`: canonical entire extension $\mathcal{E}(a) : \mathbb{C} \to \mathbb{C}$
  of $L(a, \cdot)$ when `LSeries.HasEntireExtension a` holds, defaulting to `0` otherwise, with
  characterization API `HasEntireExtension.differentiable_entireExtension`,
  `HasEntireExtension.entireExtension_eq_LSeries`, `HasEntireExtension.entireExtension_eq`, and
  `entireExtension_of_not_hasEntireExtension`.
- `LSeries.IsContinuationOn.mono`, `LSeries.IsContinuationOn.congr_coeff`,
  `LSeries.IsContinuationOn.congr_fun`, `LSeries.IsContinuationOn.neg`,
  `LSeries.IsContinuationOn.smul`, `LSeries.IsContinuationOn.dilate`,
  `LSeries.IsContinuationOn.mul_natCast_cpow_neg`, `LSeries.IsContinuationOn.star`,
  `LSeries.IsContinuationOn.iteratedDeriv`, `LSeries.IsContinuationOn.deriv`,
  `LSeries.IsContinuationOn.add`, `LSeries.IsContinuationOn.sub`,
  `LSeries.IsContinuationOn.convolution`, `LSeries.IsContinuationOn.of_convolution_div`: closure of
  `LSeries.IsContinuationOn` under restriction, unary operations, binary operations on convex open
  domains, and division by nonvanishing continuations.
- `LSeries.entireExtension_zero`, `LSeries.entireExtension_delta`, `LSeries.entireExtension_add`,
  `LSeries.entireExtension_neg`, `LSeries.entireExtension_sub`, `LSeries.entireExtension_smul`,
  `LSeries.entireExtension_convolution`, `LSeries.entireExtension_dilate`,
  `LSeries.entireExtension_mul_natCast_cpow_neg`, `LSeries.entireExtension_star`,
  `LSeries.entireExtension_iteratedDeriv`, `LSeries.entireExtension_logMul`: $\mathbb{C}$-algebra,
  dilation, twisting, conjugation, and differential calculus of `LSeries.entireExtension`.
- `LSeries.not_hasEntireExtension_of_meromorphicOrderAt_lt_zero`,
  `LSeries.not_hasEntireExtension_one`, `LSeries.not_hasEntireExtension_zeta`,
  `LSeries.hasEntireExtension_neg_one_pow_add_one`,
  `LSeries.entireExtension_neg_one_pow_add_one_of_ne_one`,
  `LSeries.entireExtension_neg_one_pow_add_one_one`: meromorphic pole obstruction to
  `HasEntireExtension`, non-entireness of $\zeta$, and entire extension of the alternating Dirichlet
  eta series taking value $\log 2$ at $s = 1$.
-/

@[expose] public section

open Filter
open scoped LSeries.notation Topology

namespace LSeries

/-! ### Canonical Entire Extension -/

/-- Canonical entire extension of `LSeries a`: the unique entire function agreeing with `LSeries a`
on `{s : ℂ | abscissaOfAbsConv a < s.re}` when `HasEntireExtension a` holds, and `0` otherwise. -/
noncomputable def entireExtension (a : ℕ → ℂ) : ℂ → ℂ :=
  have := Classical.propDecidable (HasEntireExtension a)
  if h : HasEntireExtension a then h.exists_extension.choose else 0

/-- Definitional unfolding of `LSeries.entireExtension`. -/
theorem entireExtension_def (a : ℕ → ℂ) :
    entireExtension a =
      (have := Classical.propDecidable (HasEntireExtension a)
      if h : HasEntireExtension a then h.exists_extension.choose else 0) :=
  rfl

/-- When `a` has an entire extension, `entireExtension a` is entire (`Differentiable ℂ`). -/
theorem HasEntireExtension.differentiable_entireExtension {a : ℕ → ℂ} (h : HasEntireExtension a) :
    Differentiable ℂ (entireExtension a) := by
  rw [entireExtension_def, dite_eq_left h]
  exact h.exists_extension.choose_spec.1

/-- When `a` has an entire extension, `entireExtension a` is analytic on all of `ℂ`. -/
theorem HasEntireExtension.analyticOnNhd_entireExtension {a : ℕ → ℂ} (h : HasEntireExtension a) :
    AnalyticOnNhd ℂ (entireExtension a) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr h.differentiable_entireExtension

/-- On the open half-plane of absolute convergence, `entireExtension a` agrees with `LSeries a`. -/
theorem HasEntireExtension.entireExtension_eq_LSeries {a : ℕ → ℂ} (h : HasEntireExtension a)
    {s : ℂ} (hs : abscissaOfAbsConv a < s.re) :
    entireExtension a s = LSeries a s := by
  rw [entireExtension_def, dite_eq_left h]
  exact h.exists_extension.choose_spec.2 hs

/-- When `a` has an entire extension, `entireExtension a` continues `LSeries a` to `Set.univ`. -/
theorem HasEntireExtension.isContinuationOn_entireExtension {a : ℕ → ℂ}
    (h : HasEntireExtension a) :
    IsContinuationOn a (entireExtension a) Set.univ := by
  obtain ⟨σ, hσ, -⟩ := EReal.exists_between_coe_real h.abscissa_lt_top
  exact ⟨isOpen_univ, isPreconnected_univ, h.analyticOnNhd_entireExtension,
    ⟨σ, Set.mem_univ _, by simpa using hσ⟩,
    fun _ _ hs ↦ h.entireExtension_eq_LSeries hs⟩

/-- Uniqueness characterization of `entireExtension a`: any entire function `F` agreeing with
`LSeries a` on `{s : ℂ | abscissaOfAbsConv a < s.re}` equals `entireExtension a`. -/
theorem HasEntireExtension.entireExtension_eq {a : ℕ → ℂ} {F : ℂ → ℂ} (h : HasEntireExtension a)
    (hF : Differentiable ℂ F)
    (hFa : ∀ ⦃s : ℂ⦄, abscissaOfAbsConv a < s.re → F s = LSeries a s) :
    entireExtension a = F :=
  HasEntireExtension.unique h.differentiable_entireExtension hF h.abscissa_lt_top
    (fun {_} hs ↦ h.entireExtension_eq_LSeries hs) (fun {_} hs ↦ hFa hs)

/-- Real-cutoff uniqueness characterization of `entireExtension a`: any entire function `F`
agreeing with `LSeries a` on `{s : ℂ | c < s.re}` for some `c : ℝ` equals `entireExtension a`. -/
theorem HasEntireExtension.entireExtension_eq_of_eq_on_lt_re {a : ℕ → ℂ} {F : ℂ → ℂ} {c : ℝ}
    (h : HasEntireExtension a) (hF : Differentiable ℂ F)
    (hFa : ∀ ⦃s : ℂ⦄, c < s.re → F s = LSeries a s) :
    entireExtension a = F := by
  obtain ⟨σ, hσ, -⟩ := EReal.exists_between_coe_real h.abscissa_lt_top
  let z₀ : ℂ := ((max σ c + 1 : ℝ) : ℂ)
  have hev : entireExtension a =ᶠ[𝓝 z₀] F := by
    refine eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | max σ c < z.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_, fun z hz ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, z₀, Complex.ofReal_re]
      linarith
    · have hza : abscissaOfAbsConv a < z.re :=
        hσ.trans (by exact_mod_cast (le_max_left σ c).trans_lt hz)
      exact (h.entireExtension_eq_LSeries hza).trans (hFa ((le_max_right σ c).trans_lt hz)).symm
  exact h.analyticOnNhd_entireExtension.eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF) hev

/-- When `a` does not have an entire extension, `entireExtension a` defaults to `0`. -/
theorem entireExtension_of_not_hasEntireExtension {a : ℕ → ℂ} (h : ¬ HasEntireExtension a) :
    entireExtension a = 0 := by
  rw [entireExtension_def]
  exact dite_eq_right h

/-! ### Private Helpers for Derivatives and Convex Domains -/

private lemma analyticOnNhd_iteratedDeriv {F : ℂ → ℂ} {U : Set ℂ}
    (hF : AnalyticOnNhd ℂ F U) (m : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv m F) U := by
  induction m with
  | zero => simpa using hF
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact fun z hz ↦ (ih z hz).deriv

private lemma convex_re_gt_ereal (σ : EReal) :
    Convex ℝ {z : ℂ | σ < z.re} := by
  cases σ with
  | bot =>
    have hEq : {z : ℂ | (⊥ : EReal) < z.re} = Set.univ := by ext; simp
    rw [hEq]
    exact convex_univ
  | top =>
    have hEq : {z : ℂ | (⊤ : EReal) < z.re} = ∅ := by ext; simp
    rw [hEq]
    exact convex_empty
  | coe r =>
    have hEq : {z : ℂ | (r : EReal) < z.re} = {z : ℂ | r < z.re} :=
      Set.ext fun _ ↦ EReal.coe_lt_coe_iff
    rw [hEq]
    exact convex_halfSpace_re_gt r

private lemma isContinuationOn_of_convex_bound {c : ℕ → ℂ} {H : ℂ → ℂ} {U : Set ℂ} {B : EReal}
    (hopen : IsOpen U) (hconv : Convex ℝ U) (hH : AnalyticOnNhd ℂ H U)
    (hc_abs : abscissaOfAbsConv c ≤ B) (hs₁ : ∃ s ∈ U, B < s.re)
    (hH_eq : ∀ ⦃z : ℂ⦄, z ∈ U → B < z.re → H z = LSeries c z) :
    IsContinuationOn c H U := by
  obtain ⟨s₁, hs₁U, hs₁B⟩ := hs₁
  refine ⟨hopen, hconv.isPreconnected, hH, ⟨s₁, hs₁U, hc_abs.trans_lt hs₁B⟩, fun s hsU hcs ↦ ?_⟩
  let W : Set ℂ := U ∩ {z : ℂ | abscissaOfAbsConv c < z.re}
  have hW_conn : IsPreconnected W :=
    (hconv.inter (convex_re_gt_ereal (abscissaOfAbsConv c))).isPreconnected
  have hHW : AnalyticOnNhd ℂ H W := hH.mono Set.inter_subset_left
  have hLW : AnalyticOnNhd ℂ (LSeries c) W := (LSeries_analyticOnNhd c).mono Set.inter_subset_right
  have hev : H =ᶠ[𝓝 s₁] LSeries c :=
    eventuallyEq_of_mem ((hopen.inter (Complex.isOpen_re_gt_EReal B)).mem_nhds ⟨hs₁U, hs₁B⟩)
      fun z hz ↦ hH_eq hz.1 hz.2
  exact hHW.eqOn_of_preconnected_of_eventuallyEq hLW hW_conn ⟨hs₁U, hc_abs.trans_lt hs₁B⟩
    hev ⟨hsU, hcs⟩

/-! ### Algebraic, Functorial, and Differential Closure of `IsContinuationOn` -/

namespace IsContinuationOn

/-- Off-zero coefficient congruence transfers `IsContinuationOn a F U` to `b`. -/
theorem congr_coeff {a b : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U)
    (hab : ∀ {n}, n ≠ 0 → a n = b n) :
    IsContinuationOn b F U := by
  have habs : abscissaOfAbsConv a = abscissaOfAbsConv b := abscissaOfAbsConv_congr hab
  refine ⟨h.isOpen, h.isPreconnected, h.analyticOnNhd, ?_, fun s hsU hs ↦ ?_⟩
  · obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
    exact ⟨s₀, hs₀U, habs ▸ hs₀⟩
  · exact (h.eq_LSeries hsU (habs.symm ▸ hs)).trans (LSeries_congr hab s)

/-- Restricting a continuation `IsContinuationOn a F U` to an open preconnected subset `V ⊆ U`
meeting the half-plane of absolute convergence yields `IsContinuationOn a F V`. -/
theorem mono {a : ℕ → ℂ} {F : ℂ → ℂ} {U V : Set ℂ} (h : IsContinuationOn a F U)
    (hVU : V ⊆ U) (hopen : IsOpen V) (hconn : IsPreconnected V)
    (hex : ∃ s ∈ V, abscissaOfAbsConv a < s.re) :
    IsContinuationOn a F V :=
  ⟨hopen, hconn, h.analyticOnNhd.mono hVU, hex, fun _ hsV hsa ↦ h.eq_LSeries (hVU hsV) hsa⟩

/-- Replacing `F` by a function `F₁` agreeing with `F` on `U` preserves `IsContinuationOn`. -/
theorem congr_fun {a : ℕ → ℂ} {F F₁ : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U)
    (hF : Set.EqOn F F₁ U) :
    IsContinuationOn a F₁ U :=
  ⟨h.isOpen, h.isPreconnected,
    fun z hz ↦ (h.analyticOnNhd z hz).congr
      (eventuallyEq_of_mem (h.isOpen.mem_nhds hz) fun _ hw ↦ hF hw),
    h.exists_mem_abscissaOfAbsConv_lt_re,
    fun _ hsU hsa ↦ (hF hsU).symm.trans (h.eq_LSeries hsU hsa)⟩

end IsContinuationOn

/-- Off-zero coefficient congruence for `IsContinuationOn`. -/
theorem isContinuationOn_congr {a b : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ}
    (hab : ∀ {n}, n ≠ 0 → a n = b n) :
    IsContinuationOn a F U ↔ IsContinuationOn b F U :=
  ⟨fun h ↦ h.congr_coeff hab, fun h ↦ h.congr_coeff fun hn ↦ (hab hn).symm⟩

/-- Pointwise agreement on `U` preserves `IsContinuationOn` in both directions. -/
theorem isContinuationOn_congr_fun {a : ℕ → ℂ} {F F₁ : ℂ → ℂ} {U : Set ℂ}
    (hF : Set.EqOn F F₁ U) :
    IsContinuationOn a F U ↔ IsContinuationOn a F₁ U :=
  ⟨fun h ↦ h.congr_fun hF, fun h ↦ h.congr_fun hF.symm⟩

namespace IsContinuationOn

/-- Negating a continuation `F` of `LSeries a` on `U` continues `LSeries (-a)` to `U`. -/
theorem neg {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U) :
    IsContinuationOn (-a) (-F) U := by
  obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
  have habs : abscissaOfAbsConv (-a) = abscissaOfAbsConv a :=
    congrArg sInf <| congrArg _ <| Set.ext fun _ ↦ LSeriesSummable.neg_iff
  refine ⟨h.isOpen, h.isPreconnected, h.analyticOnNhd.neg,
    ⟨s₀, hs₀U, habs.symm ▸ hs₀⟩, fun s hsU hsa ↦ ?_⟩
  rw [Pi.neg_apply, LSeries_neg, h.eq_LSeries hsU (habs ▸ hsa)]

/-- Scaling a continuation `F` of `LSeries a` on `U` by `c : ℂ` continues `LSeries (c • a)` to
`U`. -/
theorem smul {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U) (c : ℂ) :
    IsContinuationOn (c • a) (c • F) U := by
  obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
  have han : AnalyticOnNhd ℂ (c • F) U :=
    fun z hz ↦ analyticAt_const.smul (h.analyticOnNhd z hz)
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : abscissaOfAbsConv 0 = ⊥ :=
      le_bot_iff.mp <| abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _ _ ↦
        LSeriesSummable_zero
    exact ⟨h.isOpen, h.isPreconnected, han, ⟨s₀, hs₀U, by simp [hzero]⟩, fun _ _ _ ↦ by simp⟩
  · have habs : abscissaOfAbsConv (c • a) = abscissaOfAbsConv a :=
      congrArg sInf <| congrArg _ <| Set.ext fun _ ↦ LSeriesSummable.smul_iff hc
    refine ⟨h.isOpen, h.isPreconnected, han, ⟨s₀, hs₀U, habs.symm ▸ hs₀⟩, fun s hsU hsa ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, LSeries_smul, h.eq_LSeries hsU (habs ▸ hsa)]

/-- Dilating a continuation `F` of `LSeries a` on `U` by `q ≠ 0` multiplies `F s` by `q ^ (-s)`. -/
theorem dilate {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U)
    {q : ℕ} (hq : q ≠ 0) :
    IsContinuationOn (LSeries.dilate q a) (fun s ↦ (q : ℂ) ^ (-s) * F s) U := by
  obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
  have hq_diff : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) :=
    differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq))
  have hq_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) U :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hq_diff).mono (Set.subset_univ U)
  refine ⟨h.isOpen, h.isPreconnected, hq_an.mul h.analyticOnNhd,
    ⟨s₀, hs₀U, (abscissaOfAbsConv_dilate hq a).symm ▸ hs₀⟩, fun s hsU hsa ↦ ?_⟩
  rw [LSeries_dilate hq, h.eq_LSeries hsU (abscissaOfAbsConv_dilate hq a ▸ hsa)]

/-- Twisting a continuation `F` of `LSeries a` on `U` by `n ^ (-z)` translates the continuation to
`{s | s + z ∈ U}` via `s ↦ F (s + z)`. -/
theorem mul_natCast_cpow_neg {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U)
    (z : ℂ) :
    IsContinuationOn (fun n ↦ a n * (n : ℂ) ^ (-z)) (fun s ↦ F (s + z)) {s | s + z ∈ U} := by
  obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
  have himg : (fun w : ℂ ↦ w - z) '' U = {s : ℂ | s + z ∈ U} := by
    ext s
    exact ⟨fun ⟨w, hwU, hws⟩ ↦ by simpa [← hws] using hwU,
      fun hs ↦ ⟨s + z, hs, add_sub_cancel_right s z⟩⟩
  refine ⟨h.isOpen.preimage (continuous_id.add continuous_const),
    himg ▸ h.isPreconnected.image _ (continuous_id.sub continuous_const).continuousOn,
    ((h.analyticOnNhd.differentiableOn.comp (differentiable_id.add_const z).differentiableOn
      fun _ hs ↦ hs).analyticOnNhd (h.isOpen.preimage (continuous_id.add continuous_const))),
    ⟨s₀ - z, by simpa using hs₀U, ?_⟩, fun s hsU hsa ↦ ?_⟩
  · rw [TauCeti.LSeries.abscissaOfAbsConv_mul_natCast_cpow_neg, Complex.sub_re, EReal.coe_sub]
    exact EReal.sub_lt_sub_of_lt_of_le hs₀ le_rfl (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  · rw [TauCeti.LSeries.abscissaOfAbsConv_mul_natCast_cpow_neg] at hsa
    rw [TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
      h.eq_LSeries hsU (by
        simpa [Complex.add_re, EReal.coe_add] using
          (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot z.re)) (.inl (EReal.coe_ne_top z.re))).mp hsa)]

/-- Schwarz reflection of a continuation `F` of `LSeries a` on `U` continues `LSeries (star a)` to
`{s | starRingEnd ℂ s ∈ U}` via `s ↦ starRingEnd ℂ (F (starRingEnd ℂ s))`. -/
theorem star {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U) :
    IsContinuationOn (Star.star a) (fun s ↦ starRingEnd ℂ (F (starRingEnd ℂ s)))
      {s | starRingEnd ℂ s ∈ U} := by
  obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
  have himg : (starRingEnd ℂ) '' U = {s : ℂ | starRingEnd ℂ s ∈ U} := by
    ext s
    exact ⟨fun ⟨w, hwU, hws⟩ ↦ by simpa [← hws] using hwU,
      fun hs ↦ ⟨starRingEnd ℂ s, hs, Complex.conj_conj s⟩⟩
  have hopen' : IsOpen {s : ℂ | starRingEnd ℂ s ∈ U} :=
    h.isOpen.preimage Complex.continuous_conj
  have han' : AnalyticOnNhd ℂ (fun s ↦ starRingEnd ℂ (F (starRingEnd ℂ s)))
      {s | starRingEnd ℂ s ∈ U} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs ↦ by
        have hd := (h.analyticOnNhd (starRingEnd ℂ s) hs).differentiableAt.conj_conj
        simpa [Function.comp_def] using hd.differentiableWithinAt)
      hopen'
  refine ⟨hopen', himg ▸ h.isPreconnected.image _ Complex.continuous_conj.continuousOn, han',
    ⟨starRingEnd ℂ s₀, by simpa using hs₀U, by simpa using hs₀⟩, fun s hsU hsa ↦ ?_⟩
  rw [TauCeti.LSeries.abscissaOfAbsConv_star] at hsa
  have hval := h.eq_LSeries hsU (by simpa using hsa)
  have hstar_s := TauCeti.LSeries.LSeries_star a (starRingEnd ℂ s)
  simp only [Complex.conj_conj, Complex.star_def] at hstar_s
  rw [hval, hstar_s]

/-- Taking `(-1) ^ m` times the `m`-th complex derivative of a continuation `F` of `LSeries a` on
`U` continues `LSeries (LSeries.logMul^[m] a)` to `U`. -/
theorem iteratedDeriv {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U) (m : ℕ) :
    IsContinuationOn (LSeries.logMul^[m] a) (fun s ↦ (-1) ^ m * _root_.iteratedDeriv m F s) U := by
  obtain ⟨s₀, hs₀U, hs₀⟩ := h.exists_mem_abscissaOfAbsConv_lt_re
  refine ⟨h.isOpen, h.isPreconnected,
    (fun z hz ↦ analyticAt_const.mul (analyticOnNhd_iteratedDeriv h.analyticOnNhd m z hz)),
    ⟨s₀, hs₀U, by simpa using hs₀⟩, fun s hsU hsa ↦ ?_⟩
  rw [abscissaOfAbsConv_logPowMul] at hsa
  have heq : _root_.iteratedDeriv m F s = _root_.iteratedDeriv m (LSeries a) s :=
    (h.eventuallyEq_LSeries hsU hsa).iteratedDeriv_eq m
  rw [heq, LSeries_iteratedDeriv m hsa, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_mul]

/-- Negating the complex derivative of a continuation `F` of `LSeries a` on `U` continues
`LSeries (LSeries.logMul a)` to `U`. -/
theorem deriv {a : ℕ → ℂ} {F : ℂ → ℂ} {U : Set ℂ} (h : IsContinuationOn a F U) :
    IsContinuationOn (LSeries.logMul a) (fun s ↦ -_root_.deriv F s) U := by
  simpa [iteratedDeriv_one] using h.iteratedDeriv 1

/-- On a convex open set `U` containing a point where both `a` and `b` converge absolutely, adding
continuations `F` and `G` continues `LSeries (a + b)` to `U`. -/
theorem add {a b : ℕ → ℂ} {F G : ℂ → ℂ} {U : Set ℂ} (hF : IsContinuationOn a F U)
    (hconv : Convex ℝ U) (hG : IsContinuationOn b G U)
    (hs₁ : ∃ s ∈ U, max (abscissaOfAbsConv a) (abscissaOfAbsConv b) < s.re) :
    IsContinuationOn (a + b) (F + G) U :=
  isContinuationOn_of_convex_bound hF.isOpen hconv (hF.analyticOnNhd.add hG.analyticOnNhd)
    (abscissaOfAbsConv_binop_le LSeriesSummable.add a b) hs₁ fun z hzU hz ↦ by
      have ha : abscissaOfAbsConv a < z.re := (le_max_left _ _).trans_lt hz
      have hb : abscissaOfAbsConv b < z.re := (le_max_right _ _).trans_lt hz
      rw [Pi.add_apply, hF.eq_LSeries hzU ha, hG.eq_LSeries hzU hb,
        LSeries_add (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha)
          (LSeriesSummable_of_abscissaOfAbsConv_lt_re hb)]

/-- On a convex open set `U` containing a point where both `a` and `b` converge absolutely,
subtracting continuations `F` and `G` continues `LSeries (a - b)` to `U`. -/
theorem sub {a b : ℕ → ℂ} {F G : ℂ → ℂ} {U : Set ℂ} (hF : IsContinuationOn a F U)
    (hconv : Convex ℝ U) (hG : IsContinuationOn b G U)
    (hs₁ : ∃ s ∈ U, max (abscissaOfAbsConv a) (abscissaOfAbsConv b) < s.re) :
    IsContinuationOn (a - b) (F - G) U :=
  isContinuationOn_of_convex_bound hF.isOpen hconv (hF.analyticOnNhd.sub hG.analyticOnNhd)
    (abscissaOfAbsConv_binop_le LSeriesSummable.sub a b) hs₁ fun z hzU hz ↦ by
      have ha : abscissaOfAbsConv a < z.re := (le_max_left _ _).trans_lt hz
      have hb : abscissaOfAbsConv b < z.re := (le_max_right _ _).trans_lt hz
      rw [Pi.sub_apply, hF.eq_LSeries hzU ha, hG.eq_LSeries hzU hb,
        LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha)
          (LSeriesSummable_of_abscissaOfAbsConv_lt_re hb)]

/-- On a convex open set `U` containing a point where both `a` and `b` converge absolutely,
multiplying continuations `F` and `G` continues `LSeries (a ⍟ b)` to `U`. -/
theorem convolution {a b : ℕ → ℂ} {F G : ℂ → ℂ} {U : Set ℂ} (hF : IsContinuationOn a F U)
    (hconv : Convex ℝ U) (hG : IsContinuationOn b G U)
    (hs₁ : ∃ s ∈ U, max (abscissaOfAbsConv a) (abscissaOfAbsConv b) < s.re) :
    IsContinuationOn (a ⍟ b) (F * G) U :=
  isContinuationOn_of_convex_bound hF.isOpen hconv (hF.analyticOnNhd.mul hG.analyticOnNhd)
    (abscissaOfAbsConv_convolution_le a b) hs₁ fun z hzU hz ↦ by
      have ha : abscissaOfAbsConv a < z.re := (le_max_left _ _).trans_lt hz
      have hb : abscissaOfAbsConv b < z.re := (le_max_right _ _).trans_lt hz
      rw [Pi.mul_apply, hF.eq_LSeries hzU ha, hG.eq_LSeries hzU hb, LSeries_convolution ha hb]

/-- **Quotient continuation of a Dirichlet convolution factor**: if `U` is convex, `F` continues
`LSeries (a ⍟ b)` to `U`, `G` continues `LSeries b` to `U` and never vanishes on `U`, and `U`
contains a point where both `a` and `b` converge absolutely, then `F / G` continues `LSeries a` to
`U`. -/
theorem of_convolution_div {a b : ℕ → ℂ} {F G : ℂ → ℂ} {U : Set ℂ}
    (hconv : Convex ℝ U) (hF : IsContinuationOn (a ⍟ b) F U) (hG : IsContinuationOn b G U)
    (hs₁ : ∃ s ∈ U, max (abscissaOfAbsConv a) (abscissaOfAbsConv b) < s.re)
    (hG0 : ∀ s ∈ U, G s ≠ 0) :
    IsContinuationOn a (F / G) U :=
  isContinuationOn_of_convex_bound hG.isOpen hconv (hF.analyticOnNhd.div hG.analyticOnNhd hG0)
    (le_max_left (abscissaOfAbsConv a) (abscissaOfAbsConv b)) hs₁ fun z hzU hz ↦ by
      have ha : abscissaOfAbsConv a < z.re := (le_max_left _ _).trans_lt hz
      have hb : abscissaOfAbsConv b < z.re := (le_max_right _ _).trans_lt hz
      have hab : abscissaOfAbsConv (a ⍟ b) < z.re :=
        (abscissaOfAbsConv_convolution_le a b).trans_lt hz
      rw [Pi.div_apply, hF.eq_LSeries hzU hab, LSeries_convolution ha hb,
        ← hG.eq_LSeries hzU hb, mul_div_cancel_right₀ _ (hG0 z hzU)]

end IsContinuationOn

/-! ### Algebra and Calculus of Entire Extensions -/

private lemma IsContinuationOn.hasEntireExtension_of_univ {a : ℕ → ℂ} {F : ℂ → ℂ}
    (h : IsContinuationOn a F Set.univ) :
    HasEntireExtension a :=
  .of_extension h.abscissaOfAbsConv_lt_top
    (Complex.analyticOnNhd_univ_iff_differentiable.mp h.analyticOnNhd)
    fun {_} hs ↦ h.eq_LSeries (Set.mem_univ _) hs

private lemma IsContinuationOn.entireExtension_eq_of_univ {a : ℕ → ℂ} {F : ℂ → ℂ}
    (h : IsContinuationOn a F Set.univ) :
    entireExtension a = F :=
  h.hasEntireExtension_of_univ.entireExtension_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mp h.analyticOnNhd)
    fun {_} hs ↦ h.eq_LSeries (Set.mem_univ _) hs

private lemma exists_mem_univ_max_abscissa_lt_re {a b : ℕ → ℂ}
    (ha : HasEntireExtension a) (hb : HasEntireExtension b) :
    ∃ s ∈ (Set.univ : Set ℂ), max (abscissaOfAbsConv a) (abscissaOfAbsConv b) < s.re := by
  obtain ⟨σ, hσ, -⟩ := EReal.exists_between_coe_real (max_lt ha.abscissa_lt_top hb.abscissa_lt_top)
  exact ⟨σ, Set.mem_univ _, by simpa using hσ⟩

/-- Off-zero coefficient congruence preserves `HasEntireExtension`. -/
theorem hasEntireExtension_congr {a b : ℕ → ℂ} (hab : ∀ {n}, n ≠ 0 → a n = b n) :
    HasEntireExtension a ↔ HasEntireExtension b :=
  ⟨fun ha ↦ (ha.isContinuationOn_entireExtension.congr_coeff hab).hasEntireExtension_of_univ,
    fun hb ↦ (hb.isContinuationOn_entireExtension.congr_coeff
      fun hn ↦ (hab hn).symm).hasEntireExtension_of_univ⟩

/-- Off-zero coefficient congruence preserves `entireExtension`. -/
theorem entireExtension_congr {a b : ℕ → ℂ} (hab : ∀ {n}, n ≠ 0 → a n = b n) :
    entireExtension a = entireExtension b := by
  by_cases ha : HasEntireExtension a
  · exact ((ha.isContinuationOn_entireExtension.congr_coeff hab).entireExtension_eq_of_univ).symm
  · have hb : ¬ HasEntireExtension b := mt (hasEntireExtension_congr hab).mpr ha
    rw [entireExtension_of_not_hasEntireExtension ha, entireExtension_of_not_hasEntireExtension hb]

/-- The zero sequence has an entire extension. -/
theorem hasEntireExtension_zero : HasEntireExtension 0 :=
  hasEntireExtension_of_support_finite (by simp)

/-- The canonical entire extension of the zero sequence is `0`. -/
@[simp]
theorem entireExtension_zero : entireExtension 0 = 0 :=
  hasEntireExtension_zero.entireExtension_eq (differentiable_const 0) fun _ _ ↦ by simp

/-- The canonical entire extension of `LSeries.delta` is the constant function `1`. -/
@[simp]
theorem entireExtension_delta : entireExtension LSeries.delta = 1 :=
  hasEntireExtension_delta.entireExtension_eq (differentiable_const 1) fun s _ ↦ by
    simp [LSeries_delta]

/-- For a finitely supported coefficient sequence `a`, `entireExtension a` is the finite Dirichlet
polynomial `fun s ↦ ∑ n ∈ ha.toFinset, LSeries.term a s n`. -/
theorem hasEntireExtension_support_finite_entireExtension {a : ℕ → ℂ}
    (ha : (Function.support a).Finite) :
    entireExtension a = fun s ↦ ∑ n ∈ ha.toFinset, LSeries.term a s n := by
  classical
  exact (hasEntireExtension_of_support_finite ha).entireExtension_eq
    (differentiable_sum_term a ha.toFinset) fun _ _ ↦
      (tsum_eq_sum fun n hn ↦ by
        simp [LSeries.term_def,
          Function.notMem_support.mp fun h ↦ hn (ha.mem_toFinset.mpr h)]).symm

/-- Adding two sequences with entire extensions yields a sequence with an entire extension. -/
theorem HasEntireExtension.add {a b : ℕ → ℂ} (ha : HasEntireExtension a)
    (hb : HasEntireExtension b) :
    HasEntireExtension (a + b) :=
  (ha.isContinuationOn_entireExtension.add convex_univ hb.isContinuationOn_entireExtension
    (exists_mem_univ_max_abscissa_lt_re ha hb)).hasEntireExtension_of_univ

/-- The canonical entire extension of `a + b` is `entireExtension a + entireExtension b` when both
`a` and `b` have entire extensions. -/
theorem entireExtension_add {a b : ℕ → ℂ} (ha : HasEntireExtension a)
    (hb : HasEntireExtension b) :
    entireExtension (a + b) = entireExtension a + entireExtension b :=
  (ha.isContinuationOn_entireExtension.add convex_univ hb.isContinuationOn_entireExtension
    (exists_mem_univ_max_abscissa_lt_re ha hb)).entireExtension_eq_of_univ

/-- Negating a sequence with an entire extension yields a sequence with an entire extension. -/
theorem HasEntireExtension.neg {a : ℕ → ℂ} (ha : HasEntireExtension a) :
    HasEntireExtension (-a) :=
  ha.isContinuationOn_entireExtension.neg.hasEntireExtension_of_univ

/-- A negated sequence `-a` has an entire extension if and only if `a` does. -/
@[simp]
theorem hasEntireExtension_neg_iff {a : ℕ → ℂ} :
    HasEntireExtension (-a) ↔ HasEntireExtension a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, HasEntireExtension.neg⟩

/-- `entireExtension` commutes unconditionally with negation. -/
@[simp]
theorem entireExtension_neg (a : ℕ → ℂ) : entireExtension (-a) = -entireExtension a := by
  by_cases ha : HasEntireExtension a
  · exact ha.isContinuationOn_entireExtension.neg.entireExtension_eq_of_univ
  · rw [entireExtension_of_not_hasEntireExtension (mt hasEntireExtension_neg_iff.mp ha),
      entireExtension_of_not_hasEntireExtension ha, neg_zero]

/-- Subtracting two sequences with entire extensions yields a sequence with an entire extension. -/
theorem HasEntireExtension.sub {a b : ℕ → ℂ} (ha : HasEntireExtension a)
    (hb : HasEntireExtension b) :
    HasEntireExtension (a - b) :=
  (ha.isContinuationOn_entireExtension.sub convex_univ hb.isContinuationOn_entireExtension
    (exists_mem_univ_max_abscissa_lt_re ha hb)).hasEntireExtension_of_univ

/-- The canonical entire extension of `a - b` is `entireExtension a - entireExtension b` when both
`a` and `b` have entire extensions. -/
theorem entireExtension_sub {a b : ℕ → ℂ} (ha : HasEntireExtension a)
    (hb : HasEntireExtension b) :
    entireExtension (a - b) = entireExtension a - entireExtension b :=
  (ha.isContinuationOn_entireExtension.sub convex_univ hb.isContinuationOn_entireExtension
    (exists_mem_univ_max_abscissa_lt_re ha hb)).entireExtension_eq_of_univ

/-- Scaling a sequence with an entire extension by `c : ℂ` preserves `HasEntireExtension`. -/
theorem HasEntireExtension.smul {a : ℕ → ℂ} (ha : HasEntireExtension a) (c : ℂ) :
    HasEntireExtension (c • a) :=
  (ha.isContinuationOn_entireExtension.smul c).hasEntireExtension_of_univ

/-- For a nonzero scalar `c : ℂ`, `c • a` has an entire extension if and only if `a` does. -/
theorem hasEntireExtension_smul_iff {c : ℂ} (hc : c ≠ 0) {a : ℕ → ℂ} :
    HasEntireExtension (c • a) ↔ HasEntireExtension a :=
  ⟨fun h ↦ by simpa [hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- `entireExtension` commutes unconditionally with complex scalar multiplication. -/
@[simp]
theorem entireExtension_smul (c : ℂ) (a : ℕ → ℂ) :
    entireExtension (c • a) = c • entireExtension a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases ha : HasEntireExtension a
  · exact (ha.isContinuationOn_entireExtension.smul c).entireExtension_eq_of_univ
  · rw [entireExtension_of_not_hasEntireExtension (mt (hasEntireExtension_smul_iff hc).mp ha),
      entireExtension_of_not_hasEntireExtension ha, smul_zero]

/-- Dirichlet convolution of two sequences with entire extensions has an entire extension. -/
theorem HasEntireExtension.convolution {a b : ℕ → ℂ} (ha : HasEntireExtension a)
    (hb : HasEntireExtension b) :
    HasEntireExtension (a ⍟ b) :=
  (ha.isContinuationOn_entireExtension.convolution convex_univ hb.isContinuationOn_entireExtension
    (exists_mem_univ_max_abscissa_lt_re ha hb)).hasEntireExtension_of_univ

/-- The canonical entire extension of `a ⍟ b` is `entireExtension a * entireExtension b` when both
`a` and `b` have entire extensions. -/
theorem entireExtension_convolution {a b : ℕ → ℂ} (ha : HasEntireExtension a)
    (hb : HasEntireExtension b) :
    entireExtension (a ⍟ b) = entireExtension a * entireExtension b :=
  (ha.isContinuationOn_entireExtension.convolution convex_univ hb.isContinuationOn_entireExtension
    (exists_mem_univ_max_abscissa_lt_re ha hb)).entireExtension_eq_of_univ

/-- Dilating a sequence with an entire extension by `q ≠ 0` preserves `HasEntireExtension`. -/
theorem HasEntireExtension.dilate {a : ℕ → ℂ} (ha : HasEntireExtension a) {q : ℕ} (hq : q ≠ 0) :
    HasEntireExtension (LSeries.dilate q a) :=
  (ha.isContinuationOn_entireExtension.dilate hq).hasEntireExtension_of_univ

/-- For `q ≠ 0`, `LSeries.dilate q a` has an entire extension if and only if `a` does. -/
@[simp]
theorem hasEntireExtension_dilate_iff {q : ℕ} (hq : q ≠ 0) {a : ℕ → ℂ} :
    HasEntireExtension (LSeries.dilate q a) ↔ HasEntireExtension a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.dilate hq⟩
  have hfin : abscissaOfAbsConv a < ⊤ := by simpa [hq] using h.abscissa_lt_top
  have hdiff :
      Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ s * entireExtension (LSeries.dilate q a) s) :=
    (differentiable_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq))).mul
      h.differentiable_entireExtension
  refine .of_extension hfin hdiff fun {s} hs ↦ ?_
  rw [h.entireExtension_eq_LSeries (by simpa [hq] using hs), LSeries_dilate hq, ← mul_assoc,
    ← Complex.cpow_add s (-s) (Nat.cast_ne_zero.mpr hq), add_neg_cancel, Complex.cpow_zero, one_mul]

/-- For `q ≠ 0`, `entireExtension (LSeries.dilate q a)` multiplies `entireExtension a s` by
`q ^ (-s)`. -/
theorem entireExtension_dilate {q : ℕ} (hq : q ≠ 0) (a : ℕ → ℂ) :
    entireExtension (LSeries.dilate q a) = fun s ↦ (q : ℂ) ^ (-s) * entireExtension a s := by
  by_cases ha : HasEntireExtension a
  · exact (ha.isContinuationOn_entireExtension.dilate hq).entireExtension_eq_of_univ
  · rw [entireExtension_of_not_hasEntireExtension (mt (hasEntireExtension_dilate_iff hq).mp ha),
      entireExtension_of_not_hasEntireExtension ha]
    ext s
    simp

/-- Twisting a sequence with an entire extension by `n ^ (-z)` preserves `HasEntireExtension`. -/
theorem HasEntireExtension.mul_natCast_cpow_neg {a : ℕ → ℂ} (ha : HasEntireExtension a) (z : ℂ) :
    HasEntireExtension (fun n ↦ a n * (n : ℂ) ^ (-z)) :=
  IsContinuationOn.hasEntireExtension_of_univ
    (ha.isContinuationOn_entireExtension.mul_natCast_cpow_neg z)

/-- Twisting `a` by `n ^ (-z)` preserves and reflects `HasEntireExtension`. -/
@[simp]
theorem hasEntireExtension_mul_natCast_cpow_neg_iff (a : ℕ → ℂ) (z : ℂ) :
    HasEntireExtension (fun n ↦ a n * (n : ℂ) ^ (-z)) ↔ HasEntireExtension a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_natCast_cpow_neg z⟩
  refine (hasEntireExtension_congr (a := fun n ↦ a n * (n : ℂ) ^ (-z) * (n : ℂ) ^ (- -z)) ?_).mp
    (h.mul_natCast_cpow_neg (-z))
  intro n hn
  rw [TauCeti.LSeries.mul_natCast_cpow_neg_mul_natCast_cpow_neg hn, add_neg_cancel, neg_zero,
    Complex.cpow_zero, mul_one]

/-- Twisting `a` by `n ^ (-z)` translates `entireExtension a` from `s` to `s + z`. -/
theorem entireExtension_mul_natCast_cpow_neg (a : ℕ → ℂ) (z : ℂ) :
    entireExtension (fun n ↦ a n * (n : ℂ) ^ (-z)) = fun s ↦ entireExtension a (s + z) := by
  by_cases ha : HasEntireExtension a
  · exact IsContinuationOn.entireExtension_eq_of_univ
      (ha.isContinuationOn_entireExtension.mul_natCast_cpow_neg z)
  · rw [entireExtension_of_not_hasEntireExtension
      (mt (hasEntireExtension_mul_natCast_cpow_neg_iff a z).mp ha),
      entireExtension_of_not_hasEntireExtension ha]
    rfl

/-- Conjugating a sequence with an entire extension preserves `HasEntireExtension`. -/
theorem HasEntireExtension.star {a : ℕ → ℂ} (ha : HasEntireExtension a) :
    HasEntireExtension (star a) :=
  IsContinuationOn.hasEntireExtension_of_univ ha.isContinuationOn_entireExtension.star

/-- Coefficientwise complex conjugation preserves and reflects `HasEntireExtension`. -/
@[simp]
theorem hasEntireExtension_star_iff (a : ℕ → ℂ) :
    HasEntireExtension (star a) ↔ HasEntireExtension a :=
  ⟨fun h ↦ star_star a ▸ h.star, HasEntireExtension.star⟩

/-- The canonical entire extension of `star a` is the Schwarz reflection of `entireExtension a`. -/
theorem entireExtension_star (a : ℕ → ℂ) :
    entireExtension (star a) = fun s ↦ starRingEnd ℂ (entireExtension a (starRingEnd ℂ s)) := by
  by_cases ha : HasEntireExtension a
  · exact IsContinuationOn.entireExtension_eq_of_univ ha.isContinuationOn_entireExtension.star
  · rw [entireExtension_of_not_hasEntireExtension (mt (hasEntireExtension_star_iff a).mp ha),
      entireExtension_of_not_hasEntireExtension ha]
    ext s
    simp

/-- Iterated logarithmic multiplication preserves `HasEntireExtension`. -/
theorem HasEntireExtension.iteratedDeriv {a : ℕ → ℂ} (ha : HasEntireExtension a) (m : ℕ) :
    HasEntireExtension (LSeries.logMul^[m] a) :=
  (ha.isContinuationOn_entireExtension.iteratedDeriv m).hasEntireExtension_of_univ

/-- For a sequence `a` with an entire extension, `entireExtension (LSeries.logMul^[m] a)` equals
`fun s ↦ (-1) ^ m * iteratedDeriv m (entireExtension a) s`. -/
theorem entireExtension_iteratedDeriv {a : ℕ → ℂ} (ha : HasEntireExtension a) (m : ℕ) :
    entireExtension (LSeries.logMul^[m] a) =
      fun s ↦ (-1) ^ m * _root_.iteratedDeriv m (entireExtension a) s :=
  (ha.isContinuationOn_entireExtension.iteratedDeriv m).entireExtension_eq_of_univ

/-- Pointwise multiplication by `Complex.log` preserves `HasEntireExtension`. -/
theorem HasEntireExtension.logMul {a : ℕ → ℂ} (ha : HasEntireExtension a) :
    HasEntireExtension (LSeries.logMul a) :=
  ha.isContinuationOn_entireExtension.deriv.hasEntireExtension_of_univ

/-- For a sequence `a` with an entire extension, `entireExtension (LSeries.logMul a)` equals
`-deriv (entireExtension a)`. -/
theorem entireExtension_logMul {a : ℕ → ℂ} (ha : HasEntireExtension a) :
    entireExtension (LSeries.logMul a) = -_root_.deriv (entireExtension a) :=
  ha.isContinuationOn_entireExtension.deriv.entireExtension_eq_of_univ

/-! ### Meromorphic Pole Obstruction and Riemann / Alternating Zeta Witnesses -/

/-- **Meromorphic pole obstruction to entireness**: if `U` is an open neighborhood of `s₀` and `M`
continues `LSeries a` to `U \ {s₀}` with `meromorphicOrderAt M s₀ < 0`, then `a` has no entire
extension. -/
theorem not_hasEntireExtension_of_meromorphicOrderAt_lt_zero {a : ℕ → ℂ} {M : ℂ → ℂ}
    {U : Set ℂ} {s₀ : ℂ} (hU : IsOpen U) (hs₀ : s₀ ∈ U)
    (hcont : IsContinuationOn a M (U \ {s₀})) (hord : meromorphicOrderAt M s₀ < 0) :
    ¬ HasEntireExtension a := by
  intro ha
  have hEq : Set.EqOn M (entireExtension a) (U \ {s₀}) :=
    hcont.eqOn_of_subset ha.isContinuationOn_entireExtension (Set.subset_univ _)
  have hmem : U \ {s₀} ∈ 𝓝[≠] s₀ :=
    mem_nhdsWithin.mpr ⟨U, hU, hs₀, Set.Subset.rfl⟩
  have hev : M =ᶠ[𝓝[≠] s₀] entireExtension a :=
    eventually_of_mem hmem fun z hz ↦ hEq hz
  have hnonneg : 0 ≤ meromorphicOrderAt (entireExtension a) s₀ :=
    (ha.analyticOnNhd_entireExtension s₀ (Set.mem_univ s₀)).meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr hev] at hord
  exact not_lt_of_ge hnonneg hord

/-- The Riemann zeta function has meromorphic order `-1` (a simple pole) at `s = 1`. -/
theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = -1 := by
  have hev : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] fun s ↦ (s - 1) ^ (-1 : ℤ) • riemannZeta₁ s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [zpow_neg_one, smul_eq_mul, riemannZeta_eq_inv_sub_mul hs]
  have h1 : AnalyticAt ℂ riemannZeta₁ 1 :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_riemannZeta₁) 1 trivial
  have hmero : MeromorphicAt riemannZeta 1 :=
    MeromorphicAt.congr (by fun_prop) hev.symm
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, meromorphicOrderAt_eq_int_iff hmero]
  exact ⟨riemannZeta₁, h1, by simp, hev⟩

/-- `riemannZeta` is an analytic continuation of `LSeries 1` to the punctured plane
`Set.univ \ {1}`. -/
theorem isContinuationOn_one_riemannZeta :
    IsContinuationOn 1 riemannZeta (Set.univ \ {1}) := by
  have hopen : IsOpen (Set.univ \ {(1 : ℂ)}) := isOpen_univ.sdiff isClosed_singleton
  have hconn : IsPreconnected (Set.univ \ {(1 : ℂ)}) := by
    rw [← Set.compl_eq_univ_sdiff]
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  have han : AnalyticOnNhd ℂ riemannZeta (Set.univ \ {1}) := by
    rw [← Set.compl_eq_univ_sdiff]
    exact differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton
  refine ⟨hopen, hconn, han, ⟨2, ⟨trivial, by norm_num⟩, ?_⟩, fun s _ hsa ↦ ?_⟩
  · rw [abscissaOfAbsConv_one, show (2 : ℂ).re = 2 by norm_num]
    exact_mod_cast one_lt_two
  · rw [abscissaOfAbsConv_one] at hsa
    exact (LSeries_one_eq_riemannZeta (EReal.coe_lt_coe_iff.mp hsa)).symm

/-- The constant-one sequence `1 : ℕ → ℂ` does not have an entire extension. -/
theorem not_hasEntireExtension_one : ¬ HasEntireExtension 1 :=
  not_hasEntireExtension_of_meromorphicOrderAt_lt_zero isOpen_univ (Set.mem_univ 1)
    isContinuationOn_one_riemannZeta (by rw [meromorphicOrderAt_riemannZeta_one]; decide)

open scoped ArithmeticFunction.zeta in
/-- The arithmetic zeta function `ζ` does not have an entire extension. -/
theorem not_hasEntireExtension_zeta : ¬ HasEntireExtension ↗ζ := by
  have hcongr : HasEntireExtension (1 : ℕ → ℂ) ↔ HasEntireExtension ↗ζ :=
    hasEntireExtension_congr fun {_} hn ↦ by simp [hn]
  exact mt hcongr.mpr not_hasEntireExtension_one

private lemma hasDerivAt_one_sub_two_cpow_one_sub (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (1 - w))
      ((2 : ℂ) ^ (1 - z) * Complex.log 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ (1 - w))
      ((2 : ℂ) ^ (1 - z) * Complex.log 2 * (-1)) z :=
    h1.const_cpow (Or.inl two_ne_zero)
  simpa using h2.const_sub (1 : ℂ)

private noncomputable def alternatingZetaEntire : ℂ → ℂ :=
  fun s ↦ dslope (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (1 - w)) 1 s * riemannZeta₁ s

private lemma differentiable_alternatingZetaEntire :
    Differentiable ℂ alternatingZetaEntire := by
  have hg_diff : Differentiable ℂ (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (1 - w)) :=
    fun z ↦ (hasDerivAt_one_sub_two_cpow_one_sub z).differentiableAt
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (1 - w)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hg_diff
  have hdslope : Differentiable ℂ (dslope (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (1 - w)) 1) :=
    Complex.analyticOnNhd_univ_iff_differentiable.mp (hg_an.dslope 1)
  exact hdslope.mul differentiable_riemannZeta₁

private lemma alternatingZetaEntire_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    alternatingZetaEntire s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  simp only [alternatingZetaEntire, dslope_of_ne _ hs, slope_def_field, sub_self,
    Complex.cpow_zero, riemannZeta_eq_inv_sub_mul hs]
  ring

/-- The alternating coefficient sequence `fun n ↦ (-1 : ℂ) ^ (n + 1)` has an entire extension. -/
theorem hasEntireExtension_neg_one_pow_add_one :
    HasEntireExtension (fun n ↦ (-1 : ℂ) ^ (n + 1)) := by
  have hfin : abscissaOfAbsConv (fun n ↦ (-1 : ℂ) ^ (n + 1)) < ⊤ :=
    (abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by simp⟩).trans_lt (EReal.coe_lt_top 1)
  refine .of_extension_of_eq_on_lt_re (F := alternatingZetaEntire) (c := 1) hfin
    differentiable_alternatingZetaEntire fun {s} hs ↦ ?_
  have hs1 : s ≠ 1 := fun hEq ↦ by simp [hEq] at hs
  rw [alternatingZetaEntire_of_ne_one hs1,
    TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hs]

private lemma entireExtension_neg_one_pow_add_one_eq :
    entireExtension (fun n ↦ (-1 : ℂ) ^ (n + 1)) = alternatingZetaEntire := by
  refine hasEntireExtension_neg_one_pow_add_one.entireExtension_eq_of_eq_on_lt_re (c := 1)
    differentiable_alternatingZetaEntire fun s hs ↦ ?_
  have hs1 : s ≠ 1 := fun hEq ↦ by simp [hEq] at hs
  rw [alternatingZetaEntire_of_ne_one hs1,
    TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hs]

/-- Away from `s = 1`, the entire extension of `fun n ↦ (-1 : ℂ) ^ (n + 1)` equals
`(1 - 2 ^ (1 - s)) * riemannZeta s`. -/
theorem entireExtension_neg_one_pow_add_one_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    entireExtension (fun n ↦ (-1 : ℂ) ^ (n + 1)) s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [entireExtension_neg_one_pow_add_one_eq, alternatingZetaEntire_of_ne_one hs]

/-- At `s = 1`, the entire extension of `fun n ↦ (-1 : ℂ) ^ (n + 1)` takes the value
`Real.log 2`. -/
theorem entireExtension_neg_one_pow_add_one_one :
    entireExtension (fun n ↦ (-1 : ℂ) ^ (n + 1)) 1 = Real.log 2 := by
  rw [entireExtension_neg_one_pow_add_one_eq, alternatingZetaEntire, dslope_same,
    (hasDerivAt_one_sub_two_cpow_one_sub 1).deriv, riemannZeta₁_one, mul_one, sub_self,
    Complex.cpow_zero, one_mul, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    ← Complex.natCast_log, Nat.cast_ofNat]

end LSeries
