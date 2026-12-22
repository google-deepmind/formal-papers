/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Riesz Transforms on $L^p$ Spaces

This module extends the directional Riesz transforms `TauCeti.rieszTransform` from $L^2(E, F)$ to
$L^p(E, F)$ for all $1 < p < \infty$, where $E$ is a nontrivial finite-dimensional real inner
product space and $F$ is a complex Hilbert space. Using the Mihlin--Hörmander $L^p$ bound from
`TauCeti.Analysis.Fourier.RieszTransform.Basic` and `LinearMap.strongTypeExtension` from
`TauCeti.MeasureTheory.Function.Lp.Operator.Extension`, we obtain a unique continuous
$\mathbb{C}$-linear operator `MeasureTheory.rieszTransformLp` agreeing almost everywhere with the
spectral $L^2$ Riesz transform on $L^2 \cap L^p$ and on Schwartz functions.

We also establish:
* `MeasureTheory.conjugateMax`, the symmetric exponent quantity $\max(p, p / (p - 1))$ for $p > 1$;
* $L^p$--$L^{p'}$ skew-adjointness of `MeasureTheory.rieszTransformLp`;
* the real-valued $L^p$ Riesz transform `MeasureTheory.rieszTransformRealLp`, its compatibility
  with `rieszTransformLp ℂ` via `TauCeti.star_rieszTransform_apply`, and its real skew-adjoint
  duality.

All results in this module are proved under standard Lean axioms.

## References

* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace InnerProductSpace
open FourierTransform

namespace MeasureTheory

/-! ### The conjugate maximum exponent -/

/-- The symmetric conjugate maximum $p^* = \max(p, p / (p - 1))$ associated with an exponent
$p > 1$. -/
def conjugateMax (p : ℝ) : ℝ :=
  max p (p / (p - 1))

/-- Definitional expansion of `conjugateMax`. -/
theorem conjugateMax_def (p : ℝ) : conjugateMax p = max p (p / (p - 1)) := by
  rfl

/-- For $p \ge 2$, the conjugate maximum equals $p$. -/
theorem conjugateMax_of_ge_two {p : ℝ} (hp : 2 ≤ p) : conjugateMax p = p := by
  rw [conjugateMax_def, max_eq_left]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- For $1 < p \le 2$, the conjugate maximum equals $p / (p - 1)$. -/
theorem conjugateMax_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    conjugateMax p = p / (p - 1) := by
  rw [conjugateMax_def, max_eq_right]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- At $p = 2$, the conjugate maximum equals $2$. -/
@[simp]
theorem conjugateMax_two : conjugateMax 2 = 2 :=
  conjugateMax_of_ge_two le_rfl

/-- For every $p > 1$, the conjugate maximum is at least $2$. -/
theorem two_le_conjugateMax {p : ℝ} (hp : 1 < p) : 2 ≤ conjugateMax p := by
  rcases le_total 2 p with hp2 | hp2
  · rw [conjugateMax_of_ge_two hp2]
    exact hp2
  · rw [conjugateMax_of_le_two hp hp2, le_div_iff₀ (by linarith)]
    linarith

/-- The conjugate maximum is invariant under passing to the Hölder conjugate $p / (p - 1)$. -/
theorem conjugateMax_conj {p : ℝ} (hp : 1 < p) :
    conjugateMax (p / (p - 1)) = conjugateMax p := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hsub : p / (p - 1) - 1 = 1 / (p - 1) := by
    field_simp
    ring
  have hdiv : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
    rw [hsub]
    field_simp
  rw [conjugateMax_def, hdiv, max_comm, conjugateMax_def]

/-- Hölder conjugate exponents in $(1, \infty)$ have the same `conjugateMax`. -/
theorem conjugateMax_eq_conj {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    conjugateMax p.toReal = conjugateMax q.toReal := by
  have hq_top : q ≠ ∞ := by
    intro hq
    have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq
    exact hp.ne' hp1
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hinv_enn : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpq.ne_zero
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpq.symm.ne_zero
  have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have h := congrArg ENNReal.toReal hinv_enn
    rwa [ENNReal.toReal_add hp_inv_top hq_inv_top, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hpq.symm.ne_zero hq_top
  have hq_eq : q.toReal = p.toReal / (p.toReal - 1) := by
    have hp0 : p.toReal ≠ 0 := by linarith
    have hp1 : p.toReal - 1 ≠ 0 := by linarith
    have hq0 : q.toReal ≠ 0 := hq_pos.ne'
    field_simp at hinv ⊢
    linarith
  rw [hq_eq, conjugateMax_conj hp_real]

/-! ### Extension of the Riesz transform to $L^p$ -/

section ComplexLp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma eLpNorm_rieszTransform_le_choose {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (v : E) (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (TauCeti.rieszTransform F v f) p volume ≤
      ((TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := F) hp hp_top).choose *
        ‖v‖₊ : ℝ≥0) * eLpNorm f p volume := by
  simpa [ENNReal.coe_mul] using
    (TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := F) hp hp_top).choose_spec v f

variable (F) in
/-- The directional **Riesz transform** $R_v$ on $L^p(E, F)$ for $1 < p < \infty$, constructed as
the unique continuous $\mathbb{C}$-linear extension of the spectral $L^2$ Riesz transform from
$L^2 \cap L^p$. -/
def rieszTransformLp (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  (TauCeti.rieszTransform F v).toLinearMap.strongTypeExtension
    ((TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := F) hp hp_top).choose * ‖v‖₊)
    fun f _ ↦ eLpNorm_rieszTransform_le_choose hp hp_top v f

/-- On $L^2 \cap L^p$, `rieszTransformLp` agrees almost everywhere with the spectral $L^2$ Riesz
transform `TauCeti.rieszTransform`. -/
theorem rieszTransformLp_apply_of_memLp (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp F 2 (volume : Measure E)) (hf : MemLp f p volume) :
    (rieszTransformLp F v p hp hp_top (hf.toLp f) : E → F) =ᵐ[volume]
      TauCeti.rieszTransform F v f :=
  LinearMap.strongTypeExtension_apply_of_memLp _ _ _ hp_top f hf

/-- On Schwartz functions, `rieszTransformLp` agrees almost everywhere with the spectral $L^2$
Riesz transform. -/
theorem rieszTransformLp_toLp (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : 𝓢(E, F)) :
    (rieszTransformLp F v p hp hp_top (u.toLp p (volume : Measure E)) : E → F) =ᵐ[volume]
      TauCeti.rieszTransform F v (u.toLp 2 (volume : Measure E)) := by
  let u2 : Lp F 2 (volume : Measure E) := u.toLp 2 (volume : Measure E)
  let up : Lp F p (volume : Measure E) := u.toLp p (volume : Measure E)
  have hu2 : (u2 : E → F) =ᵐ[volume] u := u.coeFn_toLp (by norm_num) (volume : Measure E)
  have hup : (up : E → F) =ᵐ[volume] u :=
    u.coeFn_toLp (zero_lt_one.trans hp).ne' (volume : Measure E)
  have hmem : MemLp (u2 : E → F) p (volume : Measure E) :=
    (Lp.memLp up).ae_eq (hup.trans hu2.symm)
  have heq : hmem.toLp u2 = up :=
    Lp.ext (hmem.coeFn_toLp.trans (hu2.trans hup.symm))
  have h := rieszTransformLp_apply_of_memLp v p hp hp_top u2 hmem
  rwa [heq] at h

/-- Any uniform $L^p$ estimate on $L^2$ passes to the operator norm of `rieszTransformLp`. -/
theorem norm_rieszTransformLp_le (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {M : ℝ≥0}
    (hM : ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (TauCeti.rieszTransform F v f) p volume ≤ M * eLpNorm f p volume) :
    ‖rieszTransformLp F v p hp hp_top‖ ≤ M := by
  have heq : rieszTransformLp F v p hp hp_top =
      (TauCeti.rieszTransform F v).toLinearMap.strongTypeExtension M fun f _ ↦ hM f :=
    LinearMap.strongTypeExtension_unique_of_ae _ M (fun f _ ↦ hM f) hp_top _
      (rieszTransformLp_apply_of_memLp v p hp hp_top)
  rw [heq]
  exact LinearMap.norm_strongTypeExtension_le _ M fun f _ ↦ hM f

/-- A continuous $\mathbb{C}$-linear operator on $L^p(E, F)$ equals `rieszTransformLp` if and only
if it agrees almost everywhere with `TauCeti.rieszTransform` on $L^2 \cap L^p$. -/
theorem eq_rieszTransformLp_iff (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (T : Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E)) :
    T = rieszTransformLp F v p hp hp_top ↔
      ∀ (f : Lp F 2 (volume : Measure E)) (hf : MemLp f p volume),
        (T (hf.toLp f) : E → F) =ᵐ[volume] TauCeti.rieszTransform F v f :=
  ⟨by rintro rfl f hf; exact rieszTransformLp_apply_of_memLp v p hp hp_top f hf,
    LinearMap.strongTypeExtension_unique_of_ae _ _ _ hp_top T⟩

/-- At $p = 2$, `rieszTransformLp` recovers `TauCeti.rieszTransform`. -/
@[simp]
theorem rieszTransformLp_two (v : E) (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) :
    rieszTransformLp F v 2 hp hp_top = TauCeti.rieszTransform F v := by
  symm
  rw [eq_rieszTransformLp_iff]
  intro f hf
  have heq : hf.toLp f = f := Lp.ext hf.coeFn_toLp
  rw [heq]

/-- On $L^2(E, F)$, the Fourier transform of `rieszTransformLp F v 2` agrees almost everywhere
with pointwise scalar multiplication by the Riesz symbol `-i ⟪ξ, v⟫ / ‖ξ‖`. -/
theorem coeFn_fourier_rieszTransformLp_two (v : E)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (f : Lp F 2 (volume : Measure E)) :
    ((𝓕 (rieszTransformLp F v 2 hp hp_top f) : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume]
      fun ξ ↦ (-Complex.I * ((inner ℝ ξ v / ‖ξ‖ : ℝ) : ℂ)) •
        ((𝓕 f : Lp F 2 (volume : Measure E)) : E → F) ξ := by
  rw [rieszTransformLp_two, TauCeti.fourier_rieszTransform]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp v) (𝓕 f),
    TauCeti.coeFn_rieszSymbolLp v] with ξ h₁ h₂
  rw [h₁]
  change (TauCeti.rieszSymbolLp v : E → ℂ) ξ • (𝓕 f : Lp F 2 (volume : Measure E)) ξ = _
  rw [h₂, TauCeti.rieszSymbol_apply]

/-- The Riesz transform in the zero direction is zero. -/
@[simp]
theorem rieszTransformLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformLp F (0 : E) p hp hp_top = 0 := by
  symm
  rw [eq_rieszTransformLp_iff]
  intro f hf
  rw [TauCeti.rieszTransform_zero]
  simp only [zero_apply]
  exact Filter.EventuallyEq.rfl

/-- Additivity of `rieszTransformLp` in the direction vector. -/
theorem rieszTransformLp_add (v w : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformLp F (v + w) p hp hp_top =
      rieszTransformLp F v p hp hp_top + rieszTransformLp F w p hp hp_top := by
  symm
  rw [eq_rieszTransformLp_iff]
  intro f hf
  rw [add_apply, TauCeti.rieszTransform_add, add_apply]
  filter_upwards [Lp.coeFn_add (rieszTransformLp F v p hp hp_top (hf.toLp f))
      (rieszTransformLp F w p hp hp_top (hf.toLp f)),
    Lp.coeFn_add (TauCeti.rieszTransform F v f) (TauCeti.rieszTransform F w f),
    rieszTransformLp_apply_of_memLp v p hp hp_top f hf,
    rieszTransformLp_apply_of_memLp w p hp hp_top f hf] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄]

/-- Real homogeneity of `rieszTransformLp` in the direction vector. -/
theorem rieszTransformLp_smul (c : ℝ) (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformLp F (c • v) p hp hp_top = (c : ℂ) • rieszTransformLp F v p hp hp_top := by
  symm
  rw [eq_rieszTransformLp_iff]
  intro f hf
  rw [smul_apply, TauCeti.rieszTransform_smul, smul_apply]
  filter_upwards [Lp.coeFn_smul (c : ℂ) (rieszTransformLp F v p hp hp_top (hf.toLp f)),
    Lp.coeFn_smul (c : ℂ) (TauCeti.rieszTransform F v f),
    rieszTransformLp_apply_of_memLp v p hp hp_top f hf] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃]

omit [Nontrivial E] [CompleteSpace F] in
private theorem continuous_integral_inner_right {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f : Lp F p (volume : Measure E)) :
    Continuous fun g : Lp F q (volume : Measure E) ↦ ∫ x, ⟪f x, g x⟫_ℂ := by
  have heq : (fun g : Lp F q (volume : Measure E) ↦ ∫ x, ⟪f x, g x⟫_ℂ) =
      (Lp.memLp f).innerLpCLM ℂ :=
    funext fun g ↦ ((Lp.memLp f).innerLpCLM_apply g).symm
  rw [heq]
  exact ((Lp.memLp f).innerLpCLM ℂ).continuous

omit [Nontrivial E] [CompleteSpace F] in
private theorem continuous_integral_inner_left {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (g : Lp F q (volume : Measure E)) :
    Continuous fun f : Lp F p (volume : Measure E) ↦ ∫ x, ⟪f x, g x⟫_ℂ := by
  have heq : (fun f : Lp F p (volume : Measure E) ↦ ∫ x, ⟪f x, g x⟫_ℂ) =
      fun f ↦ star (∫ x, ⟪g x, f x⟫_ℂ) := by
    ext f
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (inner_conj_symm (𝕜 := ℂ) (x := f x) (y := g x)).symm
  rw [heq]
  exact continuous_star.comp (continuous_integral_inner_right g)

/-- $L^p$--$L^{p'}$ skew-adjoint duality for the complex Hilbert-space-valued Riesz transform. -/
theorem integral_inner_rieszTransformLp (v : E) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (f : Lp F p (volume : Measure E)) (g : Lp F q (volume : Measure E)) :
    ∫ x, ⟪rieszTransformLp F v p hp hp_top f x, g x⟫_ℂ =
      - ∫ x, ⟪f x, rieszTransformLp F v q hq hq_top g x⟫_ℂ := by
  -- First prove the identity for `f ∈ L^p ∩ L^2` and `g ∈ L^q ∩ L^2`, then extend by density.
  have hdense : ∀ (f₀ : Lp F p (volume : Measure E)) (hf₀ : MemLp f₀ 2 volume)
      (g₀ : Lp F q (volume : Measure E)) (hg₀ : MemLp g₀ 2 volume),
      ∫ x, ⟪rieszTransformLp F v p hp hp_top f₀ x, g₀ x⟫_ℂ =
        - ∫ x, ⟪f₀ x, rieszTransformLp F v q hq hq_top g₀ x⟫_ℂ := by
    intro f₀ hf₀ g₀ hg₀
    set f₂ : Lp F 2 (volume : Measure E) := hf₀.toLp f₀
    set g₂ : Lp F 2 (volume : Measure E) := hg₀.toLp g₀
    have hf₂p : MemLp (f₂ : E → F) p volume := (Lp.memLp f₀).ae_eq hf₀.coeFn_toLp.symm
    have hg₂q : MemLp (g₂ : E → F) q volume := (Lp.memLp g₀).ae_eq hg₀.coeFn_toLp.symm
    have hfeq : hf₂p.toLp f₂ = f₀ := Lp.ext (hf₂p.coeFn_toLp.trans hf₀.coeFn_toLp)
    have hgeq : hg₂q.toLp g₂ = g₀ := Lp.ext (hg₂q.coeFn_toLp.trans hg₀.coeFn_toLp)
    have hRf : (rieszTransformLp F v p hp hp_top f₀ : E → F) =ᵐ[volume]
        TauCeti.rieszTransform F v f₂ := by
      have h := rieszTransformLp_apply_of_memLp v p hp hp_top f₂ hf₂p
      rwa [hfeq] at h
    have hRg : (rieszTransformLp F v q hq hq_top g₀ : E → F) =ᵐ[volume]
        TauCeti.rieszTransform F v g₂ := by
      have h := rieszTransformLp_apply_of_memLp v q hq hq_top g₂ hg₂q
      rwa [hgeq] at h
    have hL : ∫ x, ⟪rieszTransformLp F v p hp hp_top f₀ x, g₀ x⟫_ℂ =
        ⟪TauCeti.rieszTransform F v f₂, g₂⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hRf, hg₀.coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂]
    have hR : ∫ x, ⟪f₀ x, rieszTransformLp F v q hq hq_top g₀ x⟫_ℂ =
        ⟪f₂, TauCeti.rieszTransform F v g₂⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf₀.coeFn_toLp, hRg] with x h₁ h₂
      rw [h₁, h₂]
    rw [hL, hR, ← ContinuousLinearMap.adjoint_inner_right, TauCeti.adjoint_rieszTransform,
      neg_apply, inner_neg_right]
  have hstep1 : ∀ (f₀ : Lp F p (volume : Measure E)) (hf₀ : MemLp f₀ 2 volume)
      (g : Lp F q (volume : Measure E)),
      ∫ x, ⟪rieszTransformLp F v p hp hp_top f₀ x, g x⟫_ℂ =
        - ∫ x, ⟪f₀ x, rieszTransformLp F v q hq hq_top g x⟫_ℂ := fun f₀ hf₀ ↦
    funext_iff.1 <|
      (continuous_integral_inner_right (rieszTransformLp F v p hp hp_top f₀)).ext_on
        (Lp.dense_setOf_memLp hq_top 2)
        (continuous_neg.comp
          ((continuous_integral_inner_right f₀).comp
            (rieszTransformLp F v q hq hq_top).continuous))
        (fun g₀ hg₀ ↦ hdense f₀ hf₀ g₀ hg₀)
  exact funext_iff.1
    (((continuous_integral_inner_left g).comp (rieszTransformLp F v p hp hp_top).continuous).ext_on
      (Lp.dense_setOf_memLp hp_top 2)
      (continuous_neg.comp (continuous_integral_inner_left (rieszTransformLp F v q hq hq_top g)))
      (fun f₀ hf₀ ↦ hstep1 f₀ hf₀ g)) f

end ComplexLp

/-! ### Real-valuedness and real $L^p$ Riesz transforms -/

section RealLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The directional **real Riesz transform** $R_v$ on $L^p(E, \mathbb{R})$ for $1 < p < \infty$,
defined by conjugating the complex scalar Riesz transform with the real-to-complex embedding and
taking the real part. -/
def rieszTransformRealLp (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E) :=
  (Complex.reCLM.compLpL p (volume : Measure E)).comp
    (((rieszTransformLp ℂ v p hp hp_top).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL p (volume : Measure E)))

/-- Definitional expansion of `rieszTransformRealLp`. -/
theorem rieszTransformRealLp_def (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformRealLp v p hp hp_top =
      (Complex.reCLM.compLpL p (volume : Measure E)).comp
        (((rieszTransformLp ℂ v p hp hp_top).restrictScalars ℝ).comp
          (Complex.ofRealCLM.compLpL p (volume : Measure E))) := by
  rfl

omit [Nontrivial E] in
private theorem coeFn_compLpL_ofReal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure E)) :
    (Complex.ofRealCLM.compLpL p (volume : Measure E) f : E → ℂ) =ᵐ[volume]
      fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

omit [Nontrivial E] in
private theorem coeFn_compLpL_re {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure E)) :
    (Complex.reCLM.compLpL p (volume : Measure E) f : E → ℝ) =ᵐ[volume]
      fun x ↦ (f x).re :=
  Complex.reCLM.coeFn_compLp f

/-- Embedding a real $L^p$ function into $L^p(E, \mathbb{C})$ intertwines `rieszTransformRealLp`
and `rieszTransformLp ℂ`; in particular, `rieszTransformLp ℂ` preserves real-valued functions. -/
theorem compLpL_ofReal_rieszTransformRealLp (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p (volume : Measure E)) :
    Complex.ofRealCLM.compLpL p (volume : Measure E) (rieszTransformRealLp v p hp hp_top f) =
      rieszTransformLp ℂ v p hp hp_top (Complex.ofRealCLM.compLpL p (volume : Measure E) f) := by
  let lhs : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℂ p (volume : Measure E) :=
    (Complex.ofRealCLM.compLpL p volume).comp (rieszTransformRealLp v p hp hp_top)
  let rhs : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℂ p (volume : Measure E) :=
    ((rieszTransformLp ℂ v p hp hp_top).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL p volume)
  change lhs f = rhs f
  refine congrArg (fun T : Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℂ p (volume : Measure E) ↦ T f) <|
    Lp.continuousLinearMap_ext_of_memLp hp_top (r := 2) fun g hg ↦ ?_
  set g₂ : Lp ℝ 2 (volume : Measure E) := hg.toLp g
  set w₂ : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLpL 2 volume g₂
  have hw₂_star : star w₂ = w₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star w₂, coeFn_compLpL_ofReal g₂] with x h₁ h₂
    rw [h₁, Pi.star_apply, h₂, Complex.star_def, Complex.conj_ofReal]
  have hRw₂_star : star (TauCeti.rieszTransform ℂ v w₂) = TauCeti.rieszTransform ℂ v w₂ := by
    rw [TauCeti.star_rieszTransform_apply, hw₂_star]
  have hRw₂_im : ∀ᵐ x ∂(volume : Measure E), (TauCeti.rieszTransform ℂ v w₂ x).im = 0 := by
    filter_upwards [Lp.coeFn_star (TauCeti.rieszTransform ℂ v w₂)] with x hx
    have h := congrArg Complex.im (show star (TauCeti.rieszTransform ℂ v w₂ x) =
        TauCeti.rieszTransform ℂ v w₂ x by rw [← Pi.star_apply, ← hx, hRw₂_star])
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hw₂p : MemLp (w₂ : E → ℂ) p volume := by
    have hgp : MemLp (g₂ : E → ℝ) p volume := (Lp.memLp g).ae_eq hg.coeFn_toLp.symm
    exact (Complex.ofRealCLM.comp_memLp' hgp).ae_eq (coeFn_compLpL_ofReal g₂).symm
  have hweq : hw₂p.toLp w₂ = Complex.ofRealCLM.compLpL p volume g := by
    apply Lp.ext
    filter_upwards [hw₂p.coeFn_toLp, coeFn_compLpL_ofReal g₂, hg.coeFn_toLp,
      coeFn_compLpL_ofReal g] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  have hRp : (rhs g : E → ℂ) =ᵐ[volume] TauCeti.rieszTransform ℂ v w₂ := by
    have h := rieszTransformLp_apply_of_memLp v p hp hp_top w₂ hw₂p
    rwa [hweq] at h
  apply Lp.ext
  filter_upwards [coeFn_compLpL_ofReal (rieszTransformRealLp v p hp hp_top g),
    coeFn_compLpL_re (rhs g), hRp, hRw₂_im] with x h₁ h₂ h₃ h₄
  change (Complex.ofRealCLM.compLpL p volume (rieszTransformRealLp v p hp hp_top g) :
      E → ℂ) x = (rhs g : E → ℂ) x
  rw [h₁]
  have hre : (rieszTransformRealLp v p hp hp_top g : E → ℝ) x = ((rhs g : E → ℂ) x).re := h₂
  rw [hre]
  exact Complex.ext rfl (by simp [h₃, h₄])

/-- Pointwise a.e. compatibility between `rieszTransformRealLp` and `rieszTransformLp ℂ`. -/
theorem ofReal_rieszTransformRealLp_ae (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ p (volume : Measure E)) :
    (fun x ↦ ((rieszTransformRealLp v p hp hp_top f x : ℝ) : ℂ)) =ᵐ[volume]
      rieszTransformLp ℂ v p hp hp_top (Complex.ofRealCLM.compLpL p (volume : Measure E) f) :=
  (coeFn_compLpL_ofReal (rieszTransformRealLp v p hp hp_top f)).symm.trans
    (Filter.EventuallyEq.of_eq
      (congrArg (fun u : Lp ℂ p (volume : Measure E) ↦ (u : E → ℂ))
        (compLpL_ofReal_rieszTransformRealLp v p hp hp_top f)))

/-- On $L^2 \cap L^p$, `rieszTransformRealLp` agrees almost everywhere with the real part of the
spectral $L^2$ Riesz transform (whose imaginary part vanishes a.e.). -/
theorem rieszTransformRealLp_apply_of_memLp (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℝ 2 (volume : Measure E)) (hf : MemLp f p volume) :
    (rieszTransformRealLp v p hp hp_top (hf.toLp f) : E → ℝ) =ᵐ[volume]
      rieszTransformRealLp v 2 (by norm_num) ENNReal.ofNat_ne_top f := by
  have h1 := ofReal_rieszTransformRealLp_ae v p hp hp_top (hf.toLp f)
  have h2 := ofReal_rieszTransformRealLp_ae v 2 (by norm_num) ENNReal.ofNat_ne_top f
  set w₂ : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLpL 2 volume f
  have hw₂p : MemLp (w₂ : E → ℂ) p volume :=
    (Complex.ofRealCLM.comp_memLp' hf).ae_eq (coeFn_compLpL_ofReal f).symm
  have hweq : hw₂p.toLp w₂ = Complex.ofRealCLM.compLpL p volume (hf.toLp f) := by
    apply Lp.ext
    filter_upwards [hw₂p.coeFn_toLp, coeFn_compLpL_ofReal f, hf.coeFn_toLp,
      coeFn_compLpL_ofReal (hf.toLp f)] with x a b c d
    rw [a, b, ← c, d]
  have h3 : (rieszTransformLp ℂ v p hp hp_top
      (Complex.ofRealCLM.compLpL p volume (hf.toLp f)) : E → ℂ) =ᵐ[volume]
      TauCeti.rieszTransform ℂ v w₂ := by
    have h := rieszTransformLp_apply_of_memLp v p hp hp_top w₂ hw₂p
    rwa [hweq] at h
  rw [rieszTransformLp_two] at h2
  filter_upwards [h1, h2, h3] with x hx₁ hx₂ hx₃
  exact Complex.ofReal_injective (hx₁.trans (hx₃.trans hx₂.symm))

/-- The real Riesz transform in the zero direction is zero. -/
@[simp]
theorem rieszTransformRealLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformRealLp (E := E) 0 p hp hp_top = 0 := by
  ext f
  simp [rieszTransformRealLp_def]

/-- Additivity of `rieszTransformRealLp` in the direction vector. -/
theorem rieszTransformRealLp_add (v w : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformRealLp (v + w) p hp hp_top =
      rieszTransformRealLp v p hp hp_top + rieszTransformRealLp w p hp hp_top := by
  ext1 f
  simp [rieszTransformRealLp_def, rieszTransformLp_add]

/-- Real homogeneity of `rieszTransformRealLp` in the direction vector. -/
theorem rieszTransformRealLp_smul (c : ℝ) (v : E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszTransformRealLp (c • v) p hp hp_top = c • rieszTransformRealLp v p hp hp_top := by
  ext1 f
  change Complex.reCLM.compLpL p volume
      (rieszTransformLp ℂ (c • v) p hp hp_top (Complex.ofRealCLM.compLpL p volume f)) =
    c • Complex.reCLM.compLpL p volume
      (rieszTransformLp ℂ v p hp hp_top (Complex.ofRealCLM.compLpL p volume f))
  rw [rieszTransformLp_smul, smul_apply, Complex.coe_smul, map_smul]

/-- $L^p$--$L^{p'}$ skew-adjoint duality for the real Riesz transform. -/
theorem integral_mul_rieszTransformRealLp (v : E) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (f : Lp ℝ p (volume : Measure E)) (g : Lp ℝ q (volume : Measure E)) :
    ∫ x, rieszTransformRealLp v p hp hp_top f x * g x =
      - ∫ x, f x * rieszTransformRealLp v q hq hq_top g x := by
  have hC := integral_inner_rieszTransformLp (F := ℂ) v hp hp_top hq hq_top
    (Complex.ofRealCLM.compLpL p volume f) (Complex.ofRealCLM.compLpL q volume g)
  have hL : ∫ x, ⟪rieszTransformLp ℂ v p hp hp_top
      (Complex.ofRealCLM.compLpL p volume f) x,
      (Complex.ofRealCLM.compLpL q volume g) x⟫_ℂ =
      ((∫ x, rieszTransformRealLp v p hp hp_top f x * g x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ofReal_rieszTransformRealLp_ae v p hp hp_top f,
      coeFn_compLpL_ofReal g] with x h₁ h₂
    rw [← h₁, h₂, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
  have hR : ∫ x, ⟪(Complex.ofRealCLM.compLpL p volume f) x,
      rieszTransformLp ℂ v q hq hq_top (Complex.ofRealCLM.compLpL q volume g) x⟫_ℂ =
      ((∫ x, f x * rieszTransformRealLp v q hq hq_top g x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_compLpL_ofReal f,
      ofReal_rieszTransformRealLp_ae v q hq hq_top g] with x h₁ h₂
    rw [h₁, ← h₂, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
  rw [hL, hR, ← Complex.ofReal_neg] at hC
  exact Complex.ofReal_injective hC

end RealLp

end MeasureTheory
