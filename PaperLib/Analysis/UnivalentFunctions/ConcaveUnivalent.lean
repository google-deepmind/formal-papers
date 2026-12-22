module

public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.ConcaveCoeffBound
import PaperLib.Analysis.UnivalentFunctions.ExteriorConcave
import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Sqrt

/-!
# Concave Univalent Functions with a Simple Pole, Wirths' Disc Bound, and Extremal Sharpness

This module develops complex-analytic theory (under standard Lean axioms) for concave univalent
functions $f \in \mathrm{Co}(p)$ on `Metric.ball (0 : ℂ) 1` with a simple pole at $p \in (0, 1)$,
including the full Avkhadiev--Pommerenke--Wirths (2004) coefficient theorem and its corollaries:

1. **Riemann-sphere pole extension and concave univalent classes**:
   `Complex.onePointExtendAtPole`, `Complex.IsConcaveUnivalent`,
   `Complex.IsNormalizedConcaveUnivalent`, affine invariance, $f'(0) \ne 0$, nonemptiness of the
   omitted set via Liouville's theorem, and Wirths' (2003) bound
   $(p / (1 + p)^2) |f'(0)| \le \|w - f(0)\|$.
2. **Concave extremal family** `Complex.concaveExtremal`: derivative, Taylor series and exact
   coefficients $(1 - p^{2n}) / ((1 - p^2) p^{n-1})$, Bohr majorant sum on $[0, p)$, slit
   complement $[-p / (1 - p)^2, -p / (1 + p)^2]$, `IsNormalizedConcaveUnivalent`, and frontier
   distance.
3. **Elementary base case and sharpness counterexamples**: $n \le 1$ bound and five
   counterexamples dropping injectivity, pole order $-1$, pole location $p$, $f(0) = 0$, or
   $f'(0) = 1$.
4. **Avkhadiev--Pommerenke--Wirths (2004)**
   (`Complex.norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent`) and its affine and Bohr
   majorant corollaries, proved unconditionally under standard Lean axioms via exterior analytic
   concavity (`PaperLib.Analysis.UnivalentFunctions.ExteriorConcave`) and the Schur--Wiener
   coefficient bound (`PaperLib.Analysis.UnivalentFunctions.ConcaveCoeffBound`).

## References

* Molla Basir Ahamed, Taimur Rahman, *Bohr inequality and Bohr-Rogosinski inequality for
  $K$-Quasiconformal harmonic mappings*, arXiv:2508.00012 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### One-point Riemann-sphere extension at a pole -/

section OnePointExtension

/-- Extension of `f : ℂ → ℂ` to `OnePoint ℂ` sending `p` to `OnePoint.infty` and every `z ≠ p` to
`OnePoint.some (f z)`. -/
noncomputable def onePointExtendAtPole (f : ℂ → ℂ) (p : ℂ) (z : ℂ) : OnePoint ℂ :=
  if z = p then OnePoint.infty else OnePoint.some (f z)

/-- Function-level definitional identity for `Complex.onePointExtendAtPole`. -/
theorem onePointExtendAtPole_def (f : ℂ → ℂ) (p : ℂ) :
    onePointExtendAtPole f p =
      fun z ↦ if z = p then OnePoint.infty else OnePoint.some (f z) := by
  rfl

/-- Pointwise evaluation formula for `Complex.onePointExtendAtPole`. -/
@[simp, grind =] theorem onePointExtendAtPole_apply (f : ℂ → ℂ) (p z : ℂ) :
    onePointExtendAtPole f p z = if z = p then OnePoint.infty else OnePoint.some (f z) := by rfl

/-- At the pole `p`, `Complex.onePointExtendAtPole f p p` equals `OnePoint.infty`. -/
theorem onePointExtendAtPole_self (f : ℂ → ℂ) (p : ℂ) :
    onePointExtendAtPole f p p = OnePoint.infty := by simp [onePointExtendAtPole_apply]

/-- Away from `p`, `Complex.onePointExtendAtPole f p z` equals `OnePoint.some (f z)`. -/
theorem onePointExtendAtPole_of_ne (f : ℂ → ℂ) {p z : ℂ} (hz : z ≠ p) :
    onePointExtendAtPole f p z = OnePoint.some (f z) := by simp [onePointExtendAtPole_apply, hz]

/-- `Complex.onePointExtendAtPole f p` is injective on `s` iff `f` is injective on `s \ {p}`. -/
theorem injOn_onePointExtendAtPole_iff {f : ℂ → ℂ} {p : ℂ} {s : Set ℂ} :
    Set.InjOn (onePointExtendAtPole f p) s ↔ Set.InjOn f (s \ {p}) := by
  constructor
  · intro hinj z₁ hz₁ z₂ hz₂ hfeq
    exact hinj hz₁.1 hz₂.1 (by
      rw [onePointExtendAtPole_of_ne f hz₁.2, onePointExtendAtPole_of_ne f hz₂.2, hfeq])
  · intro hinj z₁ hz₁ z₂ hz₂ heq
    by_cases h1 : z₁ = p <;> by_cases h2 : z₂ = p
    · exact h1.trans h2.symm
    · rw [h1, onePointExtendAtPole_self, onePointExtendAtPole_of_ne f h2] at heq
      exact absurd heq (OnePoint.infty_ne_coe _)
    · rw [onePointExtendAtPole_of_ne f h1, h2, onePointExtendAtPole_self] at heq
      exact absurd heq.symm (OnePoint.infty_ne_coe _)
    · rw [onePointExtendAtPole_of_ne f h1, onePointExtendAtPole_of_ne f h2,
        OnePoint.some_eq_iff] at heq; exact hinj ⟨hz₁, h1⟩ ⟨hz₂, h2⟩ heq

end OnePointExtension

/-! ### Concave univalent maps with a simple pole and Wirths' (2.1) disc bound -/

section ConcaveUnivalentClass

/-- Predicate defining concave univalent functions with a simple pole at `p ∈ (0, 1)`:
`f` is complex differentiable and injective on `Metric.ball 0 1 \ {(p : ℂ)}`, has a simple pole
at `(p : ℂ)`, and has real-convex complement `(f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ`. -/
def IsConcaveUnivalent (p : ℝ) (f : ℂ → ℂ) : Prop :=
  p ∈ Set.Ioo (0 : ℝ) 1 ∧ DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
    MeromorphicAt f (p : ℂ) ∧ meromorphicOrderAt f (p : ℂ) = (-1 : ℤ) ∧
    Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) ∧ Convex ℝ (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ

/-- Definitional formula for `Complex.IsConcaveUnivalent`. -/
theorem isConcaveUnivalent_def (p : ℝ) (f : ℂ → ℂ) :
    IsConcaveUnivalent p f ↔
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
        MeromorphicAt f (p : ℂ) ∧ meromorphicOrderAt f (p : ℂ) = (-1 : ℤ) ∧
        Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
        Convex ℝ (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ := Iff.rfl

/-- Definitional characterization of `Complex.IsConcaveUnivalent`. -/
@[simp, grind =] theorem isConcaveUnivalent_iff {p : ℝ} {f : ℂ → ℂ} :
    IsConcaveUnivalent p f ↔
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
        MeromorphicAt f (p : ℂ) ∧ meromorphicOrderAt f (p : ℂ) = (-1 : ℤ) ∧
        Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
        Convex ℝ (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ := Iff.rfl

/-- The pole parameter `p` of a concave univalent map belongs to `Set.Ioo 0 1`. -/
theorem IsConcaveUnivalent.mem_Ioo {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) :
    p ∈ Set.Ioo (0 : ℝ) 1 := hf.1

/-- Holomorphicity of a concave univalent map on `Metric.ball 0 1 \ {(p : ℂ)}`. -/
theorem IsConcaveUnivalent.differentiableOn {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) :
    DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) := hf.2.1

private lemma ball_pole_subset_ball_sdiff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.ball (0 : ℂ) p ⊆ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} := fun _ hz ↦ by
  rw [mem_ball_zero_iff] at hz
  refine ⟨mem_ball_zero_iff.mpr (hz.trans hp.2), fun hzp ↦ ?_⟩
  rw [hzp, Complex.norm_real, Real.norm_of_nonneg hp.1.le] at hz; exact lt_irrefl p hz

private lemma zero_mem_ball_sdiff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} :=
  ball_pole_subset_ball_sdiff hp (mem_ball_self hp.1)

private lemma pole_mem_ball {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (p : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp.1.le]; exact hp.2

/-- Every `f` satisfying `IsConcaveUnivalent p f` is holomorphic on `Metric.ball 0 p`. -/
theorem IsConcaveUnivalent.differentiableOn_ball_pole {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) : DifferentiableOn ℂ f (Metric.ball 0 p) :=
  hf.differentiableOn.mono (ball_pole_subset_ball_sdiff hf.mem_Ioo)

/-- Every `f` satisfying `IsConcaveUnivalent p f` is meromorphic at `(p : ℂ)`. -/
theorem IsConcaveUnivalent.meromorphicAt {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) :
    MeromorphicAt f (p : ℂ) := hf.2.2.1

/-- Every `f` satisfying `IsConcaveUnivalent p f` has meromorphic order `-1` at `(p : ℂ)`. -/
theorem IsConcaveUnivalent.meromorphicOrderAt_eq {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) : meromorphicOrderAt f (p : ℂ) = (-1 : ℤ) := hf.2.2.2.1

/-- Injectivity of a concave univalent map on `Metric.ball 0 1 \ {(p : ℂ)}`. -/
theorem IsConcaveUnivalent.injOn {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) :
    Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) := hf.2.2.2.2.1

/-- Equivalently, `Complex.onePointExtendAtPole f (p : ℂ)` is injective on `Metric.ball 0 1`. -/
theorem IsConcaveUnivalent.injOn_onePointExtendAtPole {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) :
    Set.InjOn (onePointExtendAtPole f (p : ℂ)) (Metric.ball 0 1) :=
  injOn_onePointExtendAtPole_iff.mpr hf.injOn

/-- Convexity of the complement `(f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ`. -/
theorem IsConcaveUnivalent.convex_compl_image {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) :
    Convex ℝ (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ := hf.2.2.2.2.2

/-- `Complex.IsConcaveUnivalent` depends only on `Metric.ball 0 1 \ {(p : ℂ)}`. -/
theorem IsConcaveUnivalent.congr {p : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsConcaveUnivalent p f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1 \ {(p : ℂ)})) : IsConcaveUnivalent p f₂ := by
  have hmem : Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} ∈ 𝓝[≠] (p : ℂ) := mem_nhdsWithin.mpr
    ⟨Metric.ball 0 1, isOpen_ball, pole_mem_ball hf.mem_Ioo, fun _ hz ↦ ⟨hz.1, hz.2⟩⟩
  have hev : f₁ =ᶠ[𝓝[≠] (p : ℂ)] f₂ := Filter.eventually_of_mem hmem fun _ hz ↦ heq hz
  refine ⟨hf.mem_Ioo, hf.differentiableOn.congr heq.symm, hf.meromorphicAt.congr hev,
    (meromorphicOrderAt_congr hev).symm.trans hf.meromorphicOrderAt_eq, hf.injOn.congr heq, ?_⟩
  rw [Set.image_congr fun z hz ↦ (heq hz).symm]; exact hf.convex_compl_image

private lemma meromorphicAt_simplePole_iff_exists {f : ℂ → ℂ} {p : ℂ} :
    (MeromorphicAt f p ∧ meromorphicOrderAt f p = (-1 : ℤ)) ↔
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h p ∧ h p ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] p, f z = (z - p)⁻¹ * h z := by
  constructor
  · rintro ⟨hm, ho⟩; obtain ⟨h, han, hne, hev⟩ := (meromorphicOrderAt_eq_int_iff hm).mp ho
    exact ⟨h, han, hne, hev.mono fun _ hz ↦ by simpa [zpow_neg_one, smul_eq_mul] using hz⟩
  · rintro ⟨h, han, hne, hev⟩
    have hm : MeromorphicAt f p := ((((MeromorphicAt.id p).sub (MeromorphicAt.const p p)).inv).mul
      han.meromorphicAt).congr (hev.mono fun _ hz ↦ hz.symm)
    refine ⟨hm, (meromorphicOrderAt_eq_int_iff hm).mpr ⟨h, han, hne, hev.mono fun _ hz ↦ ?_⟩⟩
    simpa [zpow_neg_one, smul_eq_mul] using hz

/-- Adding a complex constant preserves `Complex.IsConcaveUnivalent`. -/
theorem IsConcaveUnivalent.add_const {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) (c : ℂ) :
    IsConcaveUnivalent p (fun z ↦ f z + c) := by
  obtain ⟨h, han, hne, hev⟩ := meromorphicAt_simplePole_iff_exists.mp
    ⟨hf.meromorphicAt, hf.meromorphicOrderAt_eq⟩
  have hev1 : ∀ᶠ z in 𝓝[≠] (p : ℂ), f z + c = (z - (p : ℂ))⁻¹ * (h z + (z - (p : ℂ)) * c) := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzne
    have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hzne; rw [hz]; field_simp [hzp]
  obtain ⟨hm, ho⟩ := meromorphicAt_simplePole_iff_exists.mpr
    ⟨_, han.add ((analyticAt_id.sub analyticAt_const).mul analyticAt_const), by simpa using hne,
      hev1⟩
  have him : ((fun z ↦ f z + c) '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ =
      (fun w ↦ c + w) '' (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    exact ⟨fun hw ↦ ⟨w - c, fun z hz hfz ↦ hw z hz (by linear_combination hfz), by ring⟩,
      fun ⟨u, hu, huw⟩ z hz hfz ↦ hu z hz (by linear_combination hfz - huw)⟩
  refine ⟨hf.mem_Ioo, hf.differentiableOn.add_const c, hm, ho, fun z₁ hz₁ z₂ hz₂ heq ↦
    hf.injOn hz₁ hz₂ (by linear_combination heq), ?_⟩
  rw [him]; exact hf.convex_compl_image.translate c

/-- Subtracting a complex constant preserves `Complex.IsConcaveUnivalent`. -/
theorem IsConcaveUnivalent.sub_const {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) (c : ℂ) :
    IsConcaveUnivalent p (fun z ↦ f z - c) := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

/-- Multiplying by a nonzero complex constant preserves `Complex.IsConcaveUnivalent`. -/
theorem IsConcaveUnivalent.const_mul {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f)
    {c : ℂ} (hc : c ≠ 0) : IsConcaveUnivalent p (fun z ↦ c * f z) := by
  obtain ⟨h, han, hne, hev⟩ := meromorphicAt_simplePole_iff_exists.mp
    ⟨hf.meromorphicAt, hf.meromorphicOrderAt_eq⟩
  have h1 : AnalyticAt ℂ (fun z ↦ c * h z) (p : ℂ) := analyticAt_const.mul han
  obtain ⟨hm, ho⟩ := (meromorphicAt_simplePole_iff_exists (f := fun z ↦ c * f z)).mpr
    ⟨_, h1, mul_ne_zero hc hne, hev.mono fun z hz ↦ by rw [hz]; ring⟩
  have him : ((fun z ↦ c * f z) '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ =
      (fun w ↦ c * w) '' (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    exact ⟨fun hw ↦ ⟨c⁻¹ * w, fun z hz hfz ↦ hw z hz (by rw [hfz, mul_inv_cancel_left₀ hc]),
        mul_inv_cancel_left₀ hc w⟩,
      fun ⟨u, hu, huw⟩ z hz hfz ↦ hu z hz (mul_left_cancel₀ hc (hfz.trans huw.symm))⟩
  refine ⟨hf.mem_Ioo, hf.differentiableOn.const_mul c, hm, ho, fun z₁ hz₁ z₂ hz₂ heq ↦
    hf.injOn hz₁ hz₂ (mul_left_cancel₀ hc heq), ?_⟩
  rw [him]; exact hf.convex_compl_image.linear_image (LinearMap.mul ℂ ℂ c |>.restrictScalars ℝ)

/-- For every concave univalent function `f` with pole at `p ∈ (0, 1)`, `deriv f 0 ≠ 0`. -/
theorem IsConcaveUnivalent.deriv_zero_ne_zero {p : ℝ} {f : ℂ → ℂ} (hf : IsConcaveUnivalent p f) :
    deriv f 0 ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn_ball_pole isOpen_ball
    (hf.injOn.mono (ball_pole_subset_ball_sdiff hf.mem_Ioo)) (mem_ball_self hf.mem_Ioo.1)

/-- The image `f '' (Metric.ball 0 1 \ {(p : ℂ)})` of a concave univalent map omits at least one
complex value. -/
theorem IsConcaveUnivalent.nonempty_compl_image {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) : (f '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
  let S : Set ℂ := Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}
  let h : ℂ → ℂ := Function.invFunOn f S
  have hgd : Differentiable ℂ h := by
    rw [← differentiableOn_univ, ← hne]
    exact DifferentiableOn.invFunOn hf.differentiableOn (isOpen_ball.sdiff isClosed_singleton)
      hf.injOn
  have hgb : Bornology.IsBounded (Set.range h) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz, rfl⟩ : w ∈ f '' S := hne.symm ▸ Set.mem_univ w
    dsimp only [h]; rw [hf.injOn.leftInvOn_invFunOn hz]; exact hz.1
  have hhalf : ((p / 2 : ℝ) : ℂ) ∈ S := by
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hf.mem_Ioo.1])]
      linarith [hf.mem_Ioo.2]
    · have := congrArg Complex.re heq; simp at this; linarith [hf.mem_Ioo.1]
  have heq := Differentiable.apply_eq_apply_of_bounded hgd hgb (f 0) (f ((p / 2 : ℝ) : ℂ))
  dsimp only [h] at heq
  rw [hf.injOn.leftInvOn_invFunOn (zero_mem_ball_sdiff hf.mem_Ioo),
    hf.injOn.leftInvOn_invFunOn hhalf] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re, Complex.ofReal_re] at hre; linarith [hf.mem_Ioo.1]

/-- **Wirths' (2003) omitted-value bound (2.1):** if `f` is concave univalent with simple pole at
`p ∈ (0, 1)` and `w ∉ f '' (Metric.ball 0 1 \ {(p : ℂ)})`, then
`p / (1 + p) ^ 2 * ‖deriv f 0‖ ≤ ‖w - f 0‖`. -/
theorem IsConcaveUnivalent.norm_sub_le_of_notMem_image {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) {w : ℂ} (hw : w ∉ f '' (Metric.ball 0 1 \ {(p : ℂ)})) :
    (p / (1 + p) ^ 2) * ‖deriv f 0‖ ≤ ‖w - f 0‖ := by
  have hp := hf.mem_Ioo; have hS0 := zero_mem_ball_sdiff hp; have hd0 := hf.deriv_zero_ne_zero
  let g : ℂ → ℂ := fun z ↦ (f z - f 0) / deriv f 0
  let w₀ : ℂ := (w - f 0) / deriv f 0
  have hw₀_notMem : w₀ ∉ g '' (Metric.ball 0 1 \ {(p : ℂ)}) := fun ⟨z, hz, hgz⟩ ↦
    hw ⟨z, hz, by linear_combination (div_left_inj₀ hd0).mp hgz⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_notMem ⟨0, hS0, hg0.trans h0.symm⟩
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}, w₀ - g z ≠ 0 :=
    fun z hz h0 ↦ hw₀_notMem ⟨z, hz, (sub_eq_zero.mp h0).symm⟩
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1 \ {(p : ℂ)}) :=
    (hf.differentiableOn.sub_const (f 0)).div_const (deriv f 0)
  have hg_inj : Set.InjOn g (Metric.ball 0 1 \ {(p : ℂ)}) := fun z₁ hz₁ z₂ hz₂ hgz ↦
    hf.injOn hz₁ hz₂ (by linear_combination (div_left_inj₀ hd0).mp hgz)
  have hS_open : IsOpen (Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hg_deriv0 : deriv g 0 = 1 := by
    have hdf0 := (hf.differentiableOn.differentiableAt (hS_open.mem_nhds hS0)).hasDerivAt
    rw [((hdf0.sub_const (f 0)).div_const _).deriv, div_self hd0]
  let F : ℂ → ℂ := fun z ↦ if z = (p : ℂ) then -w₀ else w₀ * g z / (w₀ - g z)
  have hF_at : F (p : ℂ) = -w₀ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hF_ne : ∀ z ≠ (p : ℂ), F z = w₀ * g z / (w₀ - g z) :=
    fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hz
  have hF_diff_pole : DifferentiableAt ℂ F (p : ℂ) := by
    obtain ⟨h, han, hne, hev⟩ := meromorphicAt_simplePole_iff_exists.mp
      ⟨hf.meromorphicAt, hf.meromorphicOrderAt_eq⟩
    let h₁ : ℂ → ℂ := fun z ↦ (h z - (z - (p : ℂ)) * f 0) / deriv f 0
    have han₁ : AnalyticAt ℂ h₁ (p : ℂ) := (han.sub
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)).div analyticAt_const hd0
    have h₁p_ne : h₁ (p : ℂ) ≠ 0 := by simpa [h₁] using div_ne_zero hne hd0
    let G : ℂ → ℂ := fun z ↦ w₀ * h₁ z / (w₀ * (z - (p : ℂ)) - h₁ z)
    have hden_an : AnalyticAt ℂ (fun z ↦ w₀ * (z - (p : ℂ)) - h₁ z) (p : ℂ) :=
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).sub han₁
    have hden_p : w₀ * ((p : ℂ) - (p : ℂ)) - h₁ (p : ℂ) ≠ 0 := by
      simpa using neg_ne_zero.mpr h₁p_ne
    have hFG_ne : F =ᶠ[𝓝[≠] (p : ℂ)] G := by
      filter_upwards [hev, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hden_an.continuousAt.eventually_ne hden_p)] with z hfz hzne hGden
      have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
      have hgz : g z = (z - (p : ℂ))⁻¹ * h₁ z := by
        dsimp only [g, h₁]; rw [hfz]; field_simp [hd0, hzp]
      have hw₀g : w₀ - g z ≠ 0 := by
        rw [hgz]; intro h0; apply hGden
        have hmul : (z - (p : ℂ)) * (w₀ - (z - (p : ℂ))⁻¹ * h₁ z) = 0 := by rw [h0, mul_zero]
        have hid : w₀ * (z - (p : ℂ)) - h₁ z =
            (z - (p : ℂ)) * (w₀ - (z - (p : ℂ))⁻¹ * h₁ z) := by field_simp [hzp]
        exact hid.trans hmul
      rw [hF_ne z hzne, hgz]; dsimp only [G]; field_simp [hzp, hw₀g, hGden]
    have hFG_nhds : F =ᶠ[𝓝 (p : ℂ)] G := by
      filter_upwards [eventually_nhdsWithin_iff.mp hFG_ne] with z hz
      rcases eq_or_ne z (p : ℂ) with rfl | hne
      · rw [hF_at]; dsimp only [G]; rw [sub_self, mul_zero, zero_sub]; field_simp [h₁p_ne]
      · exact hz hne
    exact ((analyticAt_const.mul han₁).div hden_an hden_p).differentiableAt.congr_of_eventuallyEq
      hFG_nhds
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hzp : z = (p : ℂ)
    · rw [hzp]; exact hF_diff_pole.differentiableWithinAt
    · have hzS : z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} := ⟨hz, hzp⟩
      have hdq := ((hg_diff.differentiableAt (hS_open.mem_nhds hzS)).const_mul w₀).div
        ((hg_diff.differentiableAt (hS_open.mem_nhds hzS)).const_sub w₀) (hden_ne z hzS)
      exact (hdq.congr_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hzS) fun u hu ↦
        hF_ne u hu.2)).differentiableWithinAt
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    have hne_pole : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ (p : ℂ) → F z ≠ -w₀ := fun z hz hzp hFeq ↦ by
      rw [hF_ne z hzp, div_eq_iff (hden_ne z ⟨hz, hzp⟩)] at hFeq
      exact hw₀_ne (sq_eq_zero_iff.mp (by linear_combination hFeq))
    intro z₁ hz₁ z₂ hz₂ hFeq
    by_cases h1 : z₁ = (p : ℂ) <;> by_cases h2 : z₂ = (p : ℂ)
    · exact h1.trans h2.symm
    · exfalso; rw [h1, hF_at] at hFeq; exact hne_pole z₂ hz₂ h2 hFeq.symm
    · exfalso; rw [h2, hF_at] at hFeq; exact hne_pole z₁ hz₁ h1 hFeq
    · have hz₁S : z₁ ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} := ⟨hz₁, h1⟩
      have hz₂S : z₂ ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} := ⟨hz₂, h2⟩
      rw [hF_ne z₁ h1, hF_ne z₂ h2, div_eq_div_iff (hden_ne z₁ hz₁S) (hden_ne z₂ hz₂S)] at hFeq
      exact hg_inj hz₁S hz₂S (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hFeq :
        w₀ ^ 2 * (g z₁ - g z₂) = 0)).resolve_left (pow_ne_zero 2 hw₀_ne)))
  have hF0 : F 0 = 0 := by rw [hF_ne 0 hS0.2, hg0, mul_zero, zero_div]
  have hF_deriv0 : deriv F 0 = 1 := by
    have hev : F =ᶠ[𝓝 (0 : ℂ)] fun u ↦ w₀ * g u / (w₀ - g u) :=
      Filter.eventually_of_mem (hS_open.mem_nhds hS0) fun u hu ↦ hF_ne u hu.2
    have hdg0 : HasDerivAt g 1 0 :=
      hg_deriv0 ▸ (hg_diff.differentiableAt (hS_open.mem_nhds hS0)).hasDerivAt
    have hdF := (hdg0.const_mul w₀).fun_div (hdg0.const_sub w₀) (hden_ne 0 hS0)
    rw [hev.deriv_eq, hdF.deriv, hg0]; field_simp [hw₀_ne]; ring
  have hnorm := (norm_bounds_of_isSchlicht
    (isSchlicht_iff.mpr ⟨hF_diff, hF_inj, hF0, hF_deriv0⟩) (pole_mem_ball hp)).1
  rw [hF_at, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.1.le,
    show ‖w₀‖ = ‖w - f 0‖ / ‖deriv f 0‖ from norm_div _ _,
    le_div_iff₀ (norm_pos_iff.mpr hd0)] at hnorm; exact hnorm

/-- **Wirths' (2003) Koebe-disc inclusion (2.1):** every concave univalent map `f` with simple
pole at `p ∈ (0, 1)` covers `Metric.ball (f 0) (p / (1 + p) ^ 2 * ‖deriv f 0‖)`. -/
theorem IsConcaveUnivalent.ball_koebe_subset_image {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) :
    Metric.ball (f 0) (p / (1 + p) ^ 2 * ‖deriv f 0‖) ⊆ f '' (Metric.ball 0 1 \ {(p : ℂ)}) := by
  intro w hw; by_contra hnot
  have hle := hf.norm_sub_le_of_notMem_image hnot
  rw [Metric.mem_ball, dist_eq_norm] at hw; linarith

/-- **Wirths' (2003) frontier-distance bound (2.1):** for every concave univalent map `f`,
`p / (1 + p) ^ 2 * ‖deriv f 0‖ ≤
Metric.infDist (f 0) (frontier (f '' (Metric.ball 0 1 \ {(p : ℂ)})))`. -/
theorem IsConcaveUnivalent.le_infDist_frontier {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) :
    p / (1 + p) ^ 2 * ‖deriv f 0‖ ≤
      Metric.infDist (f 0) (frontier (f '' (Metric.ball 0 1 \ {(p : ℂ)}))) := by
  have hf0 : f 0 ∈ f '' (Metric.ball 0 1 \ {(p : ℂ)}) :=
    ⟨0, zero_mem_ball_sdiff hf.mem_Ioo, rfl⟩
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl hf0]
  refine (Metric.le_infDist hf.nonempty_compl_image).mpr fun w hw ↦ ?_
  rw [dist_comm, dist_eq_norm]; exact hf.norm_sub_le_of_notMem_image hw

end ConcaveUnivalentClass

/-! ### Normalized concave univalent class -/

section NormalizedConcaveUnivalentClass

/-- Normalized concave univalent class $\mathrm{Co}(p)$: concave univalent maps with simple pole
at `p ∈ (0, 1)` satisfying $f(0) = 0$ and $f'(0) = 1$. -/
def IsNormalizedConcaveUnivalent (p : ℝ) (f : ℂ → ℂ) : Prop :=
  IsConcaveUnivalent p f ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- Definitional formula for `Complex.IsNormalizedConcaveUnivalent`. -/
theorem isNormalizedConcaveUnivalent_def (p : ℝ) (f : ℂ → ℂ) :
    IsNormalizedConcaveUnivalent p f ↔ IsConcaveUnivalent p f ∧ f 0 = 0 ∧ deriv f 0 = 1 := Iff.rfl

/-- Definitional characterization of `Complex.IsNormalizedConcaveUnivalent`. -/
@[simp, grind =] theorem isNormalizedConcaveUnivalent_iff {p : ℝ} {f : ℂ → ℂ} :
    IsNormalizedConcaveUnivalent p f ↔ IsConcaveUnivalent p f ∧ f 0 = 0 ∧ deriv f 0 = 1 := Iff.rfl

/-- Every normalized concave univalent map is concave univalent. -/
theorem IsNormalizedConcaveUnivalent.isConcaveUnivalent {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) : IsConcaveUnivalent p f := hf.1

/-- Every normalized concave univalent map vanishes at `0`. -/
theorem IsNormalizedConcaveUnivalent.map_zero {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) : f 0 = 0 := hf.2.1

/-- Every normalized concave univalent map has derivative `1` at `0`. -/
theorem IsNormalizedConcaveUnivalent.deriv_zero {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) : deriv f 0 = 1 := hf.2.2

/-- `Complex.IsNormalizedConcaveUnivalent` is preserved by agreement on
`Metric.ball 0 1 \ {(p : ℂ)}`. -/
theorem IsNormalizedConcaveUnivalent.congr {p : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1 \ {(p : ℂ)})) : IsNormalizedConcaveUnivalent p f₂ := by
  have h0 := zero_mem_ball_sdiff hf.isConcaveUnivalent.mem_Ioo
  have hnhds : Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_ball.sdiff isClosed_singleton).mem_nhds h0
  exact ⟨hf.isConcaveUnivalent.congr heq, (heq h0).symm.trans hf.map_zero,
    (heq.eventuallyEq_of_mem hnhds).deriv_eq.symm.trans hf.deriv_zero⟩

/-- Normalized Wirths omitted-value bound: if `f ∈ Co(p)` omits `w`,
then `p / (1 + p) ^ 2 ≤ ‖w‖`. -/
theorem IsNormalizedConcaveUnivalent.norm_le_of_notMem_image {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) {w : ℂ}
    (hw : w ∉ f '' (Metric.ball 0 1 \ {(p : ℂ)})) : p / (1 + p) ^ 2 ≤ ‖w‖ := by
  simpa [hf.map_zero, hf.deriv_zero] using hf.isConcaveUnivalent.norm_sub_le_of_notMem_image hw

/-- Normalized Wirths Koebe-disc inclusion: `Metric.ball 0 (p / (1 + p) ^ 2)` is contained in
`f '' (Metric.ball 0 1 \ {(p : ℂ)})` for `f ∈ Co(p)`. -/
theorem IsNormalizedConcaveUnivalent.ball_koebe_subset_image {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) :
    Metric.ball 0 (p / (1 + p) ^ 2) ⊆ f '' (Metric.ball 0 1 \ {(p : ℂ)}) := by
  simpa [hf.map_zero, hf.deriv_zero] using hf.isConcaveUnivalent.ball_koebe_subset_image

/-- Normalized Wirths frontier-distance bound:
`p / (1 + p) ^ 2 ≤ Metric.infDist 0 (frontier (f '' (Metric.ball 0 1 \ {(p : ℂ)})))`. -/
theorem IsNormalizedConcaveUnivalent.le_infDist_frontier {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) :
    p / (1 + p) ^ 2 ≤ Metric.infDist 0 (frontier (f '' (Metric.ball 0 1 \ {(p : ℂ)}))) := by
  simpa [hf.map_zero, hf.deriv_zero] using hf.isConcaveUnivalent.le_infDist_frontier

end NormalizedConcaveUnivalentClass

/-! ### Concave extremal function $k_p(z) = z / ((1 - z / p)(1 - p z))$ -/

section ConcaveExtremal

/-- The concave extremal function $k_p(z) = z / ((1 - z / p)(1 - p z))$ for $p \in (0, 1)$. -/
noncomputable def concaveExtremal (p : ℝ) (z : ℂ) : ℂ :=
  z / ((1 - z / (p : ℂ)) * (1 - (p : ℂ) * z))

/-- Function-level definitional identity for `Complex.concaveExtremal`. -/
theorem concaveExtremal_def (p : ℝ) :
    concaveExtremal p = fun z ↦ z / ((1 - z / (p : ℂ)) * (1 - (p : ℂ) * z)) := by rfl

/-- Pointwise evaluation formula for `Complex.concaveExtremal`. -/
@[simp, grind =] theorem concaveExtremal_apply (p : ℝ) (z : ℂ) :
    concaveExtremal p z = z / ((1 - z / (p : ℂ)) * (1 - (p : ℂ) * z)) := by rfl

/-- Every concave extremal function vanishes at `0`. -/
theorem concaveExtremal_zero (p : ℝ) : concaveExtremal p 0 = 0 := by simp [concaveExtremal_apply]

private lemma one_sub_div_ne_zero {p : ℝ} (hp : p ≠ 0) {z : ℂ} (hz : z ≠ (p : ℂ)) :
    1 - z / (p : ℂ) ≠ 0 := fun h0 ↦
  hz ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hp)).mp (by linear_combination -h0))

private lemma one_sub_mul_ne_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - (p : ℂ) * z ≠ 0 := by
  refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
  nlinarith [mem_ball_zero_iff.mp hz, hp.1.le, hp.2, norm_nonneg z]

/-- Derivative of `Complex.concaveExtremal p` wherever `1 - z / p ≠ 0` and `1 - p * z ≠ 0`. -/
theorem hasDerivAt_concaveExtremal {p : ℝ} (hp : p ≠ 0) {z : ℂ}
    (hz1 : 1 - z / (p : ℂ) ≠ 0) (hz2 : 1 - (p : ℂ) * z ≠ 0) :
    HasDerivAt (concaveExtremal p)
      ((1 - z ^ 2) / ((1 - z / (p : ℂ)) ^ 2 * (1 - (p : ℂ) * z) ^ 2)) z := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w / (p : ℂ)) (-(p : ℂ)⁻¹) z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).div_const (p : ℂ)).const_sub 1
  have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - (p : ℂ) * w) (-(p : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (p : ℂ)).const_sub 1
  have hd := (hasDerivAt_id z).fun_div (hd1.fun_mul hd2) (mul_ne_zero hz1 hz2)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [concaveExtremal_apply])).congr_deriv ?_
  dsimp only [id_eq]; field_simp [hpC, hz1, hz2]; ring

/-- At `0`, the derivative of `Complex.concaveExtremal p` (`p ≠ 0`) equals `1`. -/
theorem deriv_concaveExtremal_zero {p : ℝ} (hp : p ≠ 0) : deriv (concaveExtremal p) 0 = 1 := by
  simpa using (hasDerivAt_concaveExtremal hp (z := 0) (by simp) (by simp)).deriv

/-- Taylor series expansion of `Complex.concaveExtremal p` on `Metric.ball (0 : ℂ) p` for
`p ∈ (0, 1)`. -/
theorem hasSum_concaveExtremal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) p) :
    HasSum (fun n : ℕ ↦
        (((1 - p ^ (2 * (n + 1))) / ((1 - p ^ 2) * p ^ n) : ℝ) : ℂ) * z ^ (n + 1))
      (concaveExtremal p z) := by
  have hp0 : 0 < p := hp.1; have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have h1mp2 : (1 - (p : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show 1 - p ^ 2 ≠ 0 by nlinarith [hp.2])
  have hz_div : ‖z / (p : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp0.le, div_lt_one hp0]
    exact mem_ball_zero_iff.mp hz
  have hp_mul : ‖(p : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le]
    nlinarith [mem_ball_zero_iff.mp hz, hp.2, norm_nonneg z]
  have hden1 : 1 - z / (p : ℂ) ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz_div).ne_zero
  have hden2 : 1 - (p : ℂ) * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hp_mul).ne_zero
  have hdiff := (((hasSum_geometric_of_norm_lt_one hz_div).mul_left (z / (p : ℂ))).sub
    ((hasSum_geometric_of_norm_lt_one hp_mul).mul_left ((p : ℂ) * z))).mul_left
    ((p : ℂ) / (1 - (p : ℂ) ^ 2))
  have hsum_eq : (p : ℂ) / (1 - (p : ℂ) ^ 2) *
      (z / (p : ℂ) * (1 - z / (p : ℂ))⁻¹ - (p : ℂ) * z * (1 - (p : ℂ) * z)⁻¹) =
      concaveExtremal p z := by
    have ha : z / (p : ℂ) * (1 - z / (p : ℂ))⁻¹ = (1 - z / (p : ℂ))⁻¹ - 1 :=
      (by ring : _ = (1 - (1 - z / (p : ℂ))) * (1 - z / (p : ℂ))⁻¹).trans
        (by rw [sub_mul, one_mul, mul_inv_cancel₀ hden1])
    have hb : (p : ℂ) * z * (1 - (p : ℂ) * z)⁻¹ = (1 - (p : ℂ) * z)⁻¹ - 1 :=
      (by ring : _ = (1 - (1 - (p : ℂ) * z)) * (1 - (p : ℂ) * z)⁻¹).trans
        (by rw [sub_mul, one_mul, mul_inv_cancel₀ hden2])
    have hid : (1 - (p : ℂ) * z) - (1 - z / (p : ℂ)) = (1 - (p : ℂ) ^ 2) / (p : ℂ) * z := by
      field_simp [hpC]; ring
    rw [show z / (p : ℂ) * (1 - z / (p : ℂ))⁻¹ - (p : ℂ) * z * (1 - (p : ℂ) * z)⁻¹ =
      (1 - z / (p : ℂ))⁻¹ - (1 - (p : ℂ) * z)⁻¹ by rw [ha, hb]; ring,
      inv_sub_inv hden1 hden2, hid, concaveExtremal_apply]; field_simp [hpC, h1mp2]
  rw [hsum_eq] at hdiff; refine hdiff.congr_fun fun n ↦ ?_
  have halg : (p : ℂ) / (1 - (p : ℂ) ^ 2) *
      (z / (p : ℂ) * (z / (p : ℂ)) ^ n - (p : ℂ) * z * ((p : ℂ) * z) ^ n) =
      ((1 - (p : ℂ) ^ (2 * (n + 1))) / ((1 - (p : ℂ) ^ 2) * (p : ℂ) ^ n)) * z ^ (n + 1) := by
    rw [← pow_succ', ← pow_succ', div_pow, mul_pow, pow_mul]; field_simp [hpC, h1mp2]; ring
  rw [halg]; push_cast; rfl

private lemma differentiableOn_concaveExtremal_ball_pole {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (concaveExtremal p) (Metric.ball 0 p) := fun _ hz ↦
  let hS := ball_pole_subset_ball_sdiff hp hz
  (hasDerivAt_concaveExtremal hp.1.ne' (one_sub_div_ne_zero hp.1.ne' hS.2)
    (one_sub_mul_ne_zero hp hS.1)).differentiableAt.differentiableWithinAt

/-- Zeroth Taylor coefficient of `Complex.concaveExtremal p` at `0` is `0`. -/
theorem taylorCoeffZero_concaveExtremal_zero (p : ℝ) :
    taylorCoeffZero (concaveExtremal p) 0 = 0 := by
  rw [taylorCoeffZero_zero, concaveExtremal_zero]

/-- Exact `(n + 1)`-th Taylor coefficient of `Complex.concaveExtremal p` at `0` (`p ∈ (0, 1)`). -/
theorem taylorCoeffZero_concaveExtremal_succ {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    taylorCoeffZero (concaveExtremal p) (n + 1) =
      (((1 - p ^ (2 * (n + 1))) / ((1 - p ^ 2) * p ^ n) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hp.1; have h1mp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.2]
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then 0 else (((1 - p ^ (2 * m)) / ((1 - p ^ 2) * p ^ (m - 1)) : ℝ) : ℂ)
  let ps : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let r₀ : ℝ≥0 := ⟨p / 2, by positivity⟩
  have hps_rad : (r₀ : ℝ≥0∞) ≤ ps.radius := by
    refine ps.le_radius_of_bound (p / (1 - p ^ 2)) (r := r₀) fun m ↦ ?_
    cases m with
    | zero =>
      simp only [ps, c, FormalMultilinearSeries.ofScalars_norm, ↓reduceIte, norm_zero, pow_zero,
        mul_one]; positivity
    | succ k =>
      have hcoef_nn : 0 ≤ (1 - p ^ (2 * (k + 1))) / ((1 - p ^ 2) * p ^ k) :=
        div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp.2.le))
          (mul_nonneg h1mp2.le (pow_nonneg hp0.le k))
      simp only [ps, c, FormalMultilinearSeries.ofScalars_norm, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hcoef_nn, r₀]
      calc ((1 - p ^ (2 * (k + 1))) / ((1 - p ^ 2) * p ^ k)) * (p / 2) ^ (k + 1)
          ≤ (1 / ((1 - p ^ 2) * p ^ k)) * (p / 2) ^ (k + 1) := by
            gcongr; linarith [pow_nonneg hp0.le (2 * (k + 1))]
        _ = (p / (1 - p ^ 2)) * ((1 / 2 : ℝ) ^ (k + 1)) := by
            rw [div_pow, div_pow, one_pow, pow_succ p k]; field_simp [hp0.ne', h1mp2.ne']
        _ ≤ p / (1 - p ^ 2) :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hps_ball : HasFPowerSeriesOnBall (concaveExtremal p) ps 0 r₀ :=
    { r_le := hps_rad, r_pos := by exact_mod_cast half_pos hp0
      hasSum := fun {y} hy ↦ by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
        have hy_lt : ‖y‖ < p / 2 := NNReal.coe_lt_coe.mp hy
        have hsum_shift : HasSum (fun m : ℕ ↦ c (m + 1) * y ^ (m + 1))
            (concaveExtremal p (0 + y) - ∑ k ∈ Finset.range 1, c k * y ^ k) := by
          simpa [c] using hasSum_concaveExtremal hp (mem_ball_zero_iff.mpr (by linarith [hp0]))
        refine ((hasSum_nat_add_iff' 1).mp hsum_shift).congr_fun fun m ↦ ?_; simp [ps, mul_comm] }
  have han := (differentiableOn_concaveExtremal_ball_pole hp).analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self hp0))
  have heq := han.hasFPowerSeriesAt.eq_formalMultilinearSeries hps_ball.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  simpa [taylorCoeffZero_def, c] using congrFun heq (n + 1)

/-- Exact `n`-th Taylor coefficient (`1 ≤ n`) of `Complex.concaveExtremal p` at `0` for
`p ∈ (0, 1)`. -/
theorem taylorCoeffZero_concaveExtremal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    taylorCoeffZero (concaveExtremal p) n =
      (((1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1)) : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using taylorCoeffZero_concaveExtremal_succ hp k

private lemma summable_norm_taylorCoeffZero_concaveExtremal {p r : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) p) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero (concaveExtremal p) n‖ * r ^ n) ∧
      HasSum (fun n : ℕ ↦ ‖taylorCoeffZero (concaveExtremal p) (n + 1)‖ * r ^ (n + 1))
        (r / ((1 - r / p) * (1 - p * r))) := by
  have h1mp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) p := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
  have hsumR : HasSum
      (fun n : ℕ ↦ ((1 - p ^ (2 * (n + 1))) / ((1 - p ^ 2) * p ^ n)) * r ^ (n + 1))
      (concaveExtremal p (r : ℂ)).re := by
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.reCLM.hasSum (hasSum_concaveExtremal hp hr_ball)
  have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero (concaveExtremal p) (n + 1)‖ * r ^ (n + 1)) =
      fun n : ℕ ↦ ((1 - p ^ (2 * (n + 1))) / ((1 - p ^ 2) * p ^ n)) * r ^ (n + 1) := by
    ext n; rw [taylorCoeffZero_concaveExtremal_succ hp n, Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1.le hp.2.le))
      (mul_nonneg h1mp2.le (pow_nonneg hp.1.le n))
  have hreal : (concaveExtremal p (r : ℂ)).re = r / ((1 - r / p) * (1 - p * r)) := by
    rw [concaveExtremal_apply]
    have hEq : (r : ℂ) / ((1 - (r : ℂ) / (p : ℂ)) * (1 - (p : ℂ) * (r : ℂ))) =
        ((r / ((1 - r / p) * (1 - p * r)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hEq, Complex.ofReal_re]
  rw [← hterm, hreal] at hsumR; exact ⟨(summable_nat_add_iff 1).mp hsumR.summable, hsumR⟩

/-- Exact Bohr majorant sum of `Complex.concaveExtremal p` on `[0, p)`:
`bohrMajorantSum (concaveExtremal p) r = r / ((1 - r / p) * (1 - p * r))`. -/
theorem bohrMajorantSum_concaveExtremal_eq {p r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) p) :
    bohrMajorantSum (concaveExtremal p) r = r / ((1 - r / p) * (1 - p * r)) := by
  obtain ⟨hsummable, hsumR⟩ := summable_norm_taylorCoeffZero_concaveExtremal hp hr
  rw [bohrMajorantSum_def, hsummable.tsum_eq_zero_add, taylorCoeffZero_concaveExtremal_zero,
    norm_zero, zero_mul, zero_add, hsumR.tsum_eq]

private lemma im_add_inv_eq_zero_imp {z : ℂ} (hz1 : ‖z‖ < 1) (him : (z + z⁻¹).im = 0) :
    z.im = 0 := by
  have hns_lt : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have him_eq : (z + z⁻¹).im = z.im * (1 - (Complex.normSq z)⁻¹) := by
    rw [Complex.add_im, Complex.inv_im]; ring
  rw [him_eq, mul_eq_zero] at him
  refine him.resolve_right fun h0 ↦ ?_
  have hns1 : Complex.normSq z = 1 := inv_eq_one.mp (by linarith)
  linarith

private lemma abs_add_inv_gt_two_of_norm_lt_one {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1) :
    2 < |r + r⁻¹| := by
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · have hdiv : r + r⁻¹ + 2 = (1 + r) ^ 2 / r := by field_simp [hr0]; ring
    have hneg_div : (1 + r) ^ 2 / r < 0 :=
      div_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [(abs_lt.mp hr1).1])) hneg
    rw [abs_of_neg (by linarith)]; linarith
  · have hdiv : r + r⁻¹ - 2 = (1 - r) ^ 2 / r := by field_simp [hr0]; ring
    have hpos_div : 0 < (1 - r) ^ 2 / r :=
      div_pos (sq_pos_of_pos (by linarith [(abs_lt.mp hr1).2])) hpos
    rw [abs_of_pos (by linarith)]; linarith

private lemma slit_inv_mem_Icc_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} :
    x ∈ Set.Icc (-p / (1 - p) ^ 2) (-p / (1 + p) ^ 2) ↔
      x < 0 ∧ p + p⁻¹ + x⁻¹ ∈ Set.Icc (-2 : ℝ) 2 := by
  have hp0 : 0 < p := hp.1
  have hneg_lo : -p / (1 - p) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hp0) (sq_pos_of_pos (by linarith [hp.2]))
  have hneg_hi : -p / (1 + p) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hp0) (sq_pos_of_pos (by linarith))
  have hid1 : -(1 - p) ^ 2 / p = 2 - (p + p⁻¹) := by field_simp [hp0.ne']; ring
  have hid2 : -(1 + p) ^ 2 / p = -2 - (p + p⁻¹) := by field_simp [hp0.ne']; ring
  constructor
  · intro hx; have hx_neg : x < 0 := lt_of_le_of_lt hx.2 hneg_hi
    have hhi : x⁻¹ ≤ -(1 - p) ^ 2 / p := by
      simpa [neg_div, inv_neg, inv_div] using (inv_le_inv_of_neg hx_neg hneg_lo).mpr hx.1
    have hlo : -(1 + p) ^ 2 / p ≤ x⁻¹ := by
      simpa [neg_div, inv_neg, inv_div] using (inv_le_inv_of_neg hneg_hi hx_neg).mpr hx.2
    exact ⟨hx_neg, by linarith, by linarith⟩
  · rintro ⟨hx_neg, hlo, hhi⟩
    have hhi' : x⁻¹ ≤ (-p / (1 - p) ^ 2)⁻¹ := by
      simpa [neg_div, inv_neg, inv_div] using (show x⁻¹ ≤ -(1 - p) ^ 2 / p by linarith)
    have hlo' : (-p / (1 + p) ^ 2)⁻¹ ≤ x⁻¹ := by
      simpa [neg_div, inv_neg, inv_div] using (show -(1 + p) ^ 2 / p ≤ x⁻¹ by linarith)
    exact ⟨(inv_le_inv_of_neg hx_neg hneg_lo).mp hhi',
      (inv_le_inv_of_neg hneg_hi hx_neg).mp hlo'⟩

/-- Exact slit complement of `Complex.concaveExtremal p`: for `p ∈ (0, 1)`,
`(concaveExtremal p '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ =
(fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-p / (1 - p) ^ 2) (-p / (1 + p) ^ 2)`. -/
theorem compl_image_concaveExtremal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (concaveExtremal p '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ =
      (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-p / (1 - p) ^ 2) (-p / (1 + p) ^ 2) := by
  have hp0 : 0 < p := hp.1; have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  ext w; constructor
  · intro hw; by_contra hnot_slit; apply hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, zero_mem_ball_sdiff hp, concaveExtremal_zero p⟩
    · let ζ : ℂ := (p : ℂ) + (p : ℂ)⁻¹ + w⁻¹
      have hζ_not_Icc : ∀ t ∈ Set.Icc (-2 : ℝ) 2, ζ ≠ (t : ℂ) := fun t ht hζt ↦ by
        have hw_inv : w⁻¹ = ((t - (p + p⁻¹) : ℝ) : ℂ) := by
          simpa using (show w⁻¹ = (t : ℂ) - ((p : ℂ) + (p : ℂ)⁻¹) by linear_combination hζt)
        have htp_neg : t - (p + p⁻¹) < 0 := by
          have hid : p + p⁻¹ - 2 = (1 - p) ^ 2 / p := by field_simp [hp0.ne']; ring
          have : 2 < p + p⁻¹ := by
            linarith [div_pos (sq_pos_of_pos (by linarith [hp.2] : 0 < 1 - p)) hp0]
          linarith [ht.2]
        exact hnot_slit ⟨_, (slit_inv_mem_Icc_iff hp).mpr ⟨inv_lt_zero.mpr htp_neg, by
            rw [inv_inv]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
          by simpa [inv_inv] using (congrArg Inv.inv hw_inv).symm⟩
      let s : ℂ := Complex.sqrt (ζ ^ 2 - 4)
      let z₁ : ℂ := (ζ + s) / 2; let z₂ : ℂ := (ζ - s) / 2
      have hz_prod : z₁ * z₂ = 1 := by
        dsimp only [z₁, z₂]; linear_combination -(Complex.sq_sqrt (ζ ^ 2 - 4)) / 4
      have hz₁_eq : z₁ + z₁⁻¹ = ζ := by
        rw [inv_eq_of_mul_eq_one_right hz_prod]; dsimp only [z₁, z₂]; ring
      have hz₂_eq : z₂ + z₂⁻¹ = ζ := by
        rw [inv_eq_of_mul_eq_one_left hz_prod]; dsimp only [z₁, z₂]; ring
      have hnorm_ne_one : ‖z₁‖ ≠ 1 := fun h1 ↦ by
        have hns1 : Complex.normSq z₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
        have hsum_real : ζ = ((2 * z₁.re : ℝ) : ℂ) := by
          rw [← hz₁_eq, show z₁⁻¹ = starRingEnd ℂ z₁ by simp [Complex.inv_def, hns1],
            Complex.add_conj]
        have := abs_le.mp ((Complex.abs_re_le_norm z₁).trans h1.le)
        exact hζ_not_Icc (2 * z₁.re) ⟨by linarith, by linarith⟩ hsum_real
      have hex_z : ∃ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ z + z⁻¹ = ζ := by
        rcases lt_or_gt_of_ne hnorm_ne_one with hlt | hgt
        · exact ⟨z₁, mem_ball_zero_iff.mpr hlt, left_ne_zero_of_mul_eq_one hz_prod, hz₁_eq⟩
        · have hnorm_prod : ‖z₁‖ * ‖z₂‖ = 1 := by rw [← norm_mul, hz_prod, norm_one]
          refine ⟨z₂, mem_ball_zero_iff.mpr ?_, right_ne_zero_of_mul_eq_one hz_prod, hz₂_eq⟩
          rw [(inv_eq_of_mul_eq_one_right hnorm_prod).symm]; exact inv_lt_one_of_one_lt₀ hgt
      obtain ⟨z, hz_ball, hz0, hz_sum⟩ := hex_z
      have hzp : z ≠ (p : ℂ) := fun h ↦ hw0 <| inv_eq_zero.mp
        (by rw [h] at hz_sum; dsimp only [ζ] at hz_sum; linear_combination -hz_sum)
      refine ⟨z, ⟨hz_ball, hzp⟩, ?_⟩
      have hwinv_eq : w⁻¹ = ((1 - z / (p : ℂ)) * (1 - (p : ℂ) * z)) / z := by
        have h1 : w⁻¹ = z + z⁻¹ - ((p : ℂ) + (p : ℂ)⁻¹) := by
          dsimp only [ζ] at hz_sum; linear_combination -hz_sum
        rw [h1]; field_simp [hz0, hpC]; ring
      have hconc := congrArg Inv.inv hwinv_eq; rw [inv_inv, inv_div] at hconc; exact hconc.symm
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hfz⟩
    obtain ⟨hx_neg, hlo, hhi⟩ := (slit_inv_mem_Icc_iff hp).mp hx
    have hz0 : z ≠ 0 := fun h ↦ by
      rw [h, concaveExtremal_zero] at hfz; exact hx_neg.ne (Complex.ofReal_eq_zero.mp hfz.symm)
    have hsum_eq : z + z⁻¹ = ((p + p⁻¹ + x⁻¹ : ℝ) : ℂ) := by
      have hinv := congrArg Inv.inv hfz; dsimp only at hinv
      rw [concaveExtremal_apply, inv_div] at hinv
      have h1 : z + z⁻¹ - ((p : ℂ) + (p : ℂ)⁻¹) =
          ((1 - z / (p : ℂ)) * (1 - (p : ℂ) * z)) / z := by field_simp [hz0, hpC]; ring
      push_cast; linear_combination h1.trans hinv
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl <|
      im_add_inv_eq_zero_imp (mem_ball_zero_iff.mp hz.1) (by rw [hsum_eq, Complex.ofReal_im])
    have hre_eq : z.re + (z.re)⁻¹ = p + p⁻¹ + x⁻¹ := by
      have h1 := congrArg Complex.re hsum_eq; rw [hz_real] at h1
      simpa [← Complex.ofReal_inv, ← Complex.ofReal_add] using h1
    have hzr0 : z.re ≠ 0 := fun h0 ↦ hz0 (by rw [hz_real, h0, ofReal_zero])
    have hzr1 : |z.re| < 1 := by
      simpa [Complex.norm_real] using (hz_real ▸ mem_ball_zero_iff.mp hz.1 : ‖(z.re : ℂ)‖ < 1)
    have hgt2 : 2 < |p + p⁻¹ + x⁻¹| := hre_eq ▸ abs_add_inv_gt_two_of_norm_lt_one hzr0 hzr1
    linarith [abs_le.mpr ⟨hlo, hhi⟩]

/-- For every `p ∈ (0, 1)`, `Complex.concaveExtremal p` satisfies
`Complex.IsConcaveUnivalent p`. -/
theorem isConcaveUnivalent_concaveExtremal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsConcaveUnivalent p (concaveExtremal p) := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.ne'
  have hdiff : DifferentiableOn ℂ (concaveExtremal p) (Metric.ball 0 1 \ {(p : ℂ)}) := fun _ hz ↦
    (hasDerivAt_concaveExtremal hp.1.ne' (one_sub_div_ne_zero hp.1.ne' hz.2)
      (one_sub_mul_ne_zero hp hz.1)).differentiableAt.differentiableWithinAt
  have hmero : MeromorphicAt (concaveExtremal p) (p : ℂ) ∧
      meromorphicOrderAt (concaveExtremal p) (p : ℂ) = (-1 : ℤ) := by
    let h : ℂ → ℂ := fun z ↦ -(p : ℂ) * z / (1 - (p : ℂ) * z)
    have h1p2 : 1 - (p : ℂ) * (p : ℂ) ≠ 0 := by
      exact_mod_cast (show 1 - p * p ≠ 0 by nlinarith [hp.1, hp.2])
    have han : AnalyticAt ℂ h (p : ℂ) := (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) h1p2
    have hev : ∀ᶠ z in 𝓝[≠] (p : ℂ), concaveExtremal p z = (z - (p : ℂ))⁻¹ * h z := by
      filter_upwards [self_mem_nhdsWithin] with z hzne
      have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
      have hid : (1 - z / (p : ℂ)) * (1 - (p : ℂ) * z) =
          -(z - (p : ℂ)) / (p : ℂ) * (1 - (p : ℂ) * z) := by field_simp [hpC]; ring
      dsimp only [concaveExtremal, h]; rw [hid]; field_simp [hpC, hzp]
    exact meromorphicAt_simplePole_iff_exists.mpr
      ⟨h, han, div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpC) hpC) h1p2, hev⟩
  have hinj : Set.InjOn (concaveExtremal p) (Metric.ball 0 1 \ {(p : ℂ)}) := by
    intro z₁ hz₁ z₂ hz₂ h
    simp only [concaveExtremal_apply] at h
    rw [div_eq_div_iff (mul_ne_zero (one_sub_div_ne_zero hp.1.ne' hz₁.2)
        (one_sub_mul_ne_zero hp hz₁.1))
      (mul_ne_zero (one_sub_div_ne_zero hp.1.ne' hz₂.2) (one_sub_mul_ne_zero hp hz₂.1))] at h
    have hfac : (z₁ - z₂) * (1 - z₁ * z₂) = 0 := by
      have hmul : (p : ℂ) * ((z₁ - z₂) * (1 - z₁ * z₂)) = 0 := by
        calc (p : ℂ) * ((z₁ - z₂) * (1 - z₁ * z₂))
            = z₁ * ((1 - z₂ / (p : ℂ)) * (1 - (p : ℂ) * z₂)) * (p : ℂ) -
              z₂ * ((1 - z₁ / (p : ℂ)) * (1 - (p : ℂ) * z₁)) * (p : ℂ) := by
              field_simp [hpC]; ring
          _ = 0 := by linear_combination (p : ℂ) * h
      exact (mul_eq_zero.mp hmul).resolve_left hpC
    rcases mul_eq_zero.mp hfac with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso; have hn : ‖z₁ * z₂‖ = 1 := by rw [(sub_eq_zero.mp hprod).symm, norm_one]
      rw [norm_mul] at hn
      nlinarith [mem_ball_zero_iff.mp hz₁.1, mem_ball_zero_iff.mp hz₂.1,
        norm_nonneg z₁, norm_nonneg z₂]
  have hconv : Convex ℝ (concaveExtremal p '' (Metric.ball 0 1 \ {(p : ℂ)}))ᶜ := by
    rw [compl_image_concaveExtremal hp]
    exact (convex_Icc _ _).linear_image Complex.ofRealLI.toLinearMap
  exact ⟨hp, hdiff, hmero.1, hmero.2, hinj, hconv⟩

/-- For every `p ∈ (0, 1)`, `Complex.concaveExtremal p` belongs to `Co(p)`. -/
theorem isNormalizedConcaveUnivalent_concaveExtremal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsNormalizedConcaveUnivalent p (concaveExtremal p) :=
  ⟨isConcaveUnivalent_concaveExtremal hp, concaveExtremal_zero p,
    deriv_concaveExtremal_zero hp.1.ne'⟩

/-- Exact frontier distance of `Complex.concaveExtremal p` (`p ∈ (0, 1)`), attaining equality in
Wirths' bound (2.1). -/
theorem infDist_frontier_concaveExtremal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.infDist 0 (frontier (concaveExtremal p '' (Metric.ball 0 1 \ {(p : ℂ)}))) =
      p / (1 + p) ^ 2 := by
  have h0_mem : (0 : ℂ) ∈ concaveExtremal p '' (Metric.ball 0 1 \ {(p : ℂ)}) :=
    ⟨0, zero_mem_ball_sdiff hp, concaveExtremal_zero p⟩
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl h0_mem, compl_image_concaveExtremal hp]
  have hmem : ((-p / (1 + p) ^ 2 : ℝ) : ℂ) ∈
      (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-p / (1 - p) ^ 2) (-p / (1 + p) ^ 2) := by
    refine ⟨-p / (1 + p) ^ 2, ⟨?_, le_rfl⟩, rfl⟩
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos (by linarith [hp.1]))
      (sq_pos_of_pos (by linarith [hp.2]))]; nlinarith [hp.1]
  have hneg : -p / (1 + p) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) (sq_pos_of_pos (by linarith [hp.1]))
  refine le_antisymm ?_ ?_
  · have hle := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hmem
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg] at hle
    exact hle.trans_eq (by ring)
  · refine (Metric.le_infDist ⟨_, hmem⟩).mpr ?_; rintro _ ⟨x, hx, rfl⟩
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (lt_of_le_of_lt hx.2 hneg)]
    linarith [show x ≤ -(p / (1 + p) ^ 2) by simpa [neg_div] using hx.2]

/-- Positive non-vacuity witness for `Complex.IsNormalizedConcaveUnivalent`. -/
theorem exists_isNormalizedConcaveUnivalent :
    ∃ (p : ℝ) (f : ℂ → ℂ), IsNormalizedConcaveUnivalent p f :=
  ⟨1 / 2, concaveExtremal (1 / 2), isNormalizedConcaveUnivalent_concaveExtremal (by norm_num)⟩

/-- Negative non-tautology witness for `Complex.IsNormalizedConcaveUnivalent`. -/
theorem exists_not_isNormalizedConcaveUnivalent :
    ∃ (p : ℝ) (f : ℂ → ℂ), ¬ IsNormalizedConcaveUnivalent p f :=
  ⟨1 / 2, fun z ↦ z ^ 2, fun hf ↦ one_ne_zero (hf.deriv_zero.symm.trans (by simp))⟩

end ConcaveExtremal

/-! ### standard Lean axioms base case and hypothesis-sharpness counterexamples -/

section BaseCaseAndSharpness

/-- standard Lean axioms base case (`n ≤ 1`) of the Avkhadiev--Pommerenke--Wirths coefficient bound.
-/
theorem norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent_le_one {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) {n : ℕ} (hn : n ≤ 1) :
    ‖taylorCoeffZero f n‖ ≤ (1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1)) := by
  have hp := hf.isConcaveUnivalent.mem_Ioo
  rcases Nat.le_iff_lt_or_eq.mp hn with hn0 | rfl
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0; simp [hf.map_zero]
  · simp [hf.deriv_zero, div_self (show 1 - p ^ 2 ≠ 0 by nlinarith [hp.1, hp.2])]

private lemma iteratedDeriv_two_add_mul_sq_zero_concave (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (a : ℂ) : taylorCoeffZero (fun z ↦ f z + a * z ^ 2) 2 = taylorCoeffZero f 2 + a := by
  have hd_sq : deriv (fun z : ℂ ↦ a * z ^ 2) = fun z : ℂ ↦ a * (2 * z) := by
    ext z; simp [((hasDerivAt_pow 2 z).const_mul a).deriv]
  have h1 : iteratedDeriv 2 (fun z : ℂ ↦ a * z ^ 2) 0 = 2 * a := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd_sq]; simp [mul_comm]
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_fun_add hf.contDiffAt (by fun_prop), h1]
  norm_num [Nat.factorial]; ring

private lemma hasDerivAt_concaveExtremal_zero {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (concaveExtremal p) 1 0 := by
  simpa using hasDerivAt_concaveExtremal hp (z := 0) (by simp) (by simp)

/-- Hypothesis-sharpness counterexample dropping univalence `Set.InjOn` and convexity:
`f z = concaveExtremal (1 / 2) z + (4 / 5) * z ^ 2` violates the `n = 2` bound `5 / 2`. -/
theorem exists_not_injOn_violating_concave :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}) ∧
      MeromorphicAt f ((1 / 2 : ℝ) : ℂ) ∧
      meromorphicOrderAt f ((1 / 2 : ℝ) : ℂ) = (-1 : ℤ) ∧
      f 0 = 0 ∧ deriv f 0 = 1 ∧
      ¬ Set.InjOn f (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}) ∧
      (1 - (1 / 2 : ℝ) ^ (2 * 2)) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (2 - 1)) <
        ‖taylorCoeffZero f 2‖ := by
  let p : ℝ := 1 / 2; have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [p]
  have hconc := isConcaveUnivalent_concaveExtremal hp
  let f : ℂ → ℂ := fun z ↦ concaveExtremal p z + (4 / 5 : ℂ) * z ^ 2
  have hmero : MeromorphicAt f (p : ℂ) ∧ meromorphicOrderAt f (p : ℂ) = (-1 : ℤ) := by
    obtain ⟨h, han, hne, hev⟩ := meromorphicAt_simplePole_iff_exists.mp
      ⟨hconc.meromorphicAt, hconc.meromorphicOrderAt_eq⟩
    have han1 : AnalyticAt ℂ (fun z ↦ h z + (z - (p : ℂ)) * ((4 / 5 : ℂ) * z ^ 2)) (p : ℂ) :=
      han.add ((analyticAt_id.sub analyticAt_const).mul
        (analyticAt_const.mul (analyticAt_id.pow 2)))
    refine meromorphicAt_simplePole_iff_exists.mpr ⟨_, han1, by simpa using hne, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzne
    have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hzne; dsimp only [f]; rw [hz]; field_simp [hzp]
  have hf_deriv0 : deriv f 0 = 1 := by
    have hd2 : HasDerivAt (fun z : ℂ ↦ (4 / 5 : ℂ) * z ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul (4 / 5 : ℂ)
    simpa [f] using ((hasDerivAt_concaveExtremal_zero hp.1.ne').fun_add hd2).deriv
  have hnot_inj : ¬ Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) := fun hinj ↦ by
    have hm1 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} :=
      ⟨mem_ball_zero_iff.mpr (by norm_num),
        fun h ↦ by have := congrArg Complex.re h; norm_num [p] at this⟩
    have h0 := hinj hm1 (zero_mem_ball_sdiff hp) (by dsimp only [f, concaveExtremal, p]; norm_num)
    norm_num at h0
  have htc : taylorCoeffZero f 2 = (5 / 2 + 4 / 5 : ℝ) := by
    rw [show f = _ from rfl, iteratedDeriv_two_add_mul_sq_zero_concave _
      (hconc.differentiableOn_ball_pole.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hp.1))) _,
      taylorCoeffZero_concaveExtremal hp (n := 2) (by norm_num)]; norm_num [p]
  refine ⟨f, hconc.differentiableOn.add ((differentiableOn_pow 2).const_mul _),
    hmero.1, hmero.2, by simp [f], hf_deriv0, hnot_inj, ?_⟩
  rw [htc, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num

/-- Hypothesis-sharpness counterexample dropping `meromorphicOrderAt f p = -1`:
`f z = z / (1 - 2 * z) ^ 2` has pole order `-2 ≠ -1` at `1 / 2` and violates `5 / 2`. -/
theorem exists_ne_neg_one_meromorphicOrderAt_violating_concave :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}) ∧
      MeromorphicAt f ((1 / 2 : ℝ) : ℂ) ∧
      meromorphicOrderAt f ((1 / 2 : ℝ) : ℂ) ≠ (-1 : ℤ) ∧
      f 0 = 0 ∧ deriv f 0 = 1 ∧
      (1 - (1 / 2 : ℝ) ^ (2 * 2)) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (2 - 1)) <
        ‖taylorCoeffZero f 2‖ := by
  let pC : ℂ := ((1 / 2 : ℝ) : ℂ); let f : ℂ → ℂ := fun z ↦ z / (1 - 2 * z) ^ 2
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {pC}, 1 - 2 * z ≠ 0 := fun z hz h0 ↦
    hz.2 (by simpa [pC] using (show z = 1 / 2 by linear_combination -h0 / 2))
  have hhd : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {pC},
      HasDerivAt f ((1 + 2 * z) / (1 - 2 * z) ^ 3) z := fun z hz ↦ by
    have hne := hden_ne z hz
    have dlin : HasDerivAt (fun w : ℂ ↦ 1 - 2 * w) (-2) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub 1
    refine (((hasDerivAt_id z).div (dlin.pow 2) (pow_ne_zero 2 hne)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [id_eq, Pi.pow_apply]; field_simp [hne]; ring
  have hmero : MeromorphicAt f pC ∧ meromorphicOrderAt f pC = (-2 : ℤ) := by
    let h : ℂ → ℂ := fun z ↦ z / 4
    have han : AnalyticAt ℂ h pC := analyticAt_id.div analyticAt_const (by norm_num)
    have hev : ∀ᶠ z in 𝓝[≠] pC, f z = (z - pC) ^ (-2 : ℤ) • h z := by
      filter_upwards [self_mem_nhdsWithin] with z hzne
      have hzp : z - pC ≠ 0 := sub_ne_zero.mpr hzne
      dsimp only [f, h, pC]; rw [zpow_neg, zpow_two, smul_eq_mul]; push_cast
      field_simp [hzp]; ring
    have hm : MeromorphicAt f pC :=
      ((((MeromorphicAt.id pC).sub (MeromorphicAt.const pC pC)).zpow (-2)).smul
        han.meromorphicAt).congr (hev.mono fun _ hz ↦ hz.symm)
    exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).mpr ⟨h, han, by simp [h, pC], hev⟩⟩
  have h0S : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {pC} := ⟨mem_ball_self one_pos, by simp [pC]⟩
  have htc : taylorCoeffZero f 2 = 4 := by
    have hev : deriv f =ᶠ[𝓝 0] fun z ↦ (1 + 2 * z) / (1 - 2 * z) ^ 3 :=
      Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h0S)
        fun z hz ↦ (hhd z hz).deriv
    have hnum := ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_add 1
    have hlin := ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 1
    have hquo : HasDerivAt (fun z : ℂ ↦ (1 + 2 * z) / (1 - 2 * z) ^ 3) 8 0 :=
      (hnum.fun_div (hlin.pow 3) (by norm_num)).congr_deriv (by norm_num)
    rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hquo.deriv]
    norm_num [Nat.factorial]
  refine ⟨f, fun z hz ↦ (hhd z hz).differentiableAt.differentiableWithinAt, hmero.1,
    by rw [hmero.2]; simp, by simp [f], by simpa using (hhd 0 h0S).deriv,
    by rw [htc, Complex.norm_ofNat]; norm_num⟩

/-- Hypothesis-sharpness counterexample shifting the pole from `1 / 2` to `1 / 4`. -/
theorem exists_pole_shift_violating_concave :
    ∃ f : ℂ → ℂ, IsNormalizedConcaveUnivalent (1 / 4) f ∧
      (1 - (1 / 2 : ℝ) ^ (2 * 2)) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (2 - 1)) <
        ‖taylorCoeffZero f 2‖ := by
  have hp : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨concaveExtremal (1 / 4), isNormalizedConcaveUnivalent_concaveExtremal hp, ?_⟩
  rw [taylorCoeffZero_concaveExtremal hp (n := 2) (by norm_num), Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]; norm_num

/-- Hypothesis-sharpness counterexample dropping `f 0 = 0` at `n = 0`. -/
theorem exists_map_zero_ne_zero_violating_concave :
    ∃ f : ℂ → ℂ, IsConcaveUnivalent (1 / 2) f ∧ deriv f 0 = 1 ∧
      (1 - (1 / 2 : ℝ) ^ (2 * 0)) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (0 - 1)) <
        ‖taylorCoeffZero f 0‖ :=
  ⟨fun z ↦ 1 + concaveExtremal (1 / 2) z, by
    simpa [add_comm] using
      (isConcaveUnivalent_concaveExtremal (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).add_const 1,
    ((hasDerivAt_concaveExtremal_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_add 1).deriv,
    by simp⟩

/-- Hypothesis-sharpness counterexample dropping `deriv f 0 = 1` at `n = 1`. -/
theorem exists_deriv_zero_ne_one_violating_concave :
    ∃ f : ℂ → ℂ, IsConcaveUnivalent (1 / 2) f ∧ f 0 = 0 ∧
      (1 - (1 / 2 : ℝ) ^ (2 * 1)) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (1 - 1)) <
        ‖taylorCoeffZero f 1‖ := by
  have hderiv0 : deriv (fun z ↦ 2 * concaveExtremal (1 / 2) z) 0 = 2 := by
    simpa using
      ((hasDerivAt_concaveExtremal_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul 2).deriv
  refine ⟨fun z ↦ 2 * concaveExtremal (1 / 2) z,
    (isConcaveUnivalent_concaveExtremal
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).const_mul (by norm_num), by simp, ?_⟩
  rw [taylorCoeffZero_one, hderiv0, Complex.norm_ofNat]; norm_num

end BaseCaseAndSharpness

/-! ### Avkhadiev--Pommerenke--Wirths (2004) coefficient theorem and corollaries -/

section AvkhadievPommerenkeWirths

/-- **Avkhadiev--Pommerenke--Wirths coefficient theorem (2004):** every normalized concave
univalent function `f ∈ Co(p)` (`p ∈ (0, 1)`) satisfies
`|f^{(n)}(0) / n!| ≤ (1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1))` for every `n ≥ 1`.
Reference: F. G. Avkhadiev, Ch. Pommerenke, K.-J. Wirths, Math. Nachr. 271 (2004), 3--9, Thm. 1.
-/
theorem norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent
    {p : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedConcaveUnivalent p f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1)) := by
  have hc := hf.isConcaveUnivalent
  have hp := hc.mem_Ioo
  have hp_Ioo : p ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hp_Icc : p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], hp.2.le⟩
  have h1p2_ne : (1 : ℂ) - (p : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - p ^ 2 ≠ 0 by nlinarith [hp.1, hp.2])
  let μ₁ : ℂ → ℂ := fun ζ ↦ (ζ + (p : ℂ)) / (1 + (p : ℂ) * ζ)
  let μ₂ : ℂ → ℂ := fun z ↦ (z - (p : ℂ)) / (1 - (p : ℂ) * z)
  let F : ℂ → ℂ := fun ζ ↦ f (μ₁ ζ)
  have hμ₁_eq : μ₁ = diskMoebiusAdd p := funext fun ζ ↦ by simp [μ₁, diskMoebiusAdd_apply, add_comm]
  have hμ₂_eq : μ₂ = -diskMoebiusSub p := funext fun z ↦ by simp [μ₂, diskMoebiusSub_apply]; ring
  have hden₁_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 + (p : ℂ) * ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hlt : ‖(p : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
      nlinarith [mem_ball_zero_iff.mp hζ, hp.1, hp.2, norm_nonneg ζ]
    have : ‖(p : ℂ) * ζ‖ = 1 := by rw [show (p : ℂ) * ζ = -1 by linear_combination h0]; simp
    linarith
  have hden₂_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (p : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖(p : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
      nlinarith [mem_ball_zero_iff.mp hz, hp.1, hp.2, norm_nonneg z]
    have : ‖(p : ℂ) * z‖ = 1 := by rw [show (p : ℂ) * z = 1 by linear_combination -h0]; simp
    linarith
  have hμ₁_maps : Set.MapsTo μ₁ (Metric.ball 0 1) (Metric.ball 0 1) := by
    rw [hμ₁_eq]; exact mapsTo_ball_diskMoebiusAdd hp_Ioo
  have hμ₂_maps : Set.MapsTo μ₂ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [hμ₂_eq, Pi.neg_apply, mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp (mapsTo_ball_diskMoebiusSub hp_Ioo hz)
  have hμ₁_diff : DifferentiableOn ℂ μ₁ (Metric.ball 0 1) := by
    rw [hμ₁_eq]; exact (isDiskSchur_diskMoebiusAdd hp_Icc).differentiableOn
  have hμ₁_ne_p : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, μ₁ ζ ≠ (p : ℂ) := fun ζ hζ hEq ↦ by
    dsimp only [μ₁] at hEq
    rw [div_eq_iff (hden₁_ne ζ hζ.1)] at hEq
    exact hζ.2 ((mul_eq_zero.mp (show ζ * (1 - (p : ℂ) ^ 2) = 0 by
      linear_combination hEq)).resolve_right h1p2_ne)
  have hμ₂_μ₁ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ₂ (μ₁ ζ) = ζ := fun ζ hζ ↦ by
    have h1 := hden₁_ne ζ hζ
    have hnum : μ₁ ζ - (p : ℂ) = ζ * (1 - (p : ℂ) ^ 2) / (1 + (p : ℂ) * ζ) := by
      dsimp only [μ₁]; rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
    have hden : 1 - (p : ℂ) * μ₁ ζ = (1 - (p : ℂ) ^ 2) / (1 + (p : ℂ) * ζ) := by
      dsimp only [μ₁]; rw [eq_div_iff h1, sub_mul, mul_div_assoc', div_mul_cancel₀ _ h1]; ring
    dsimp only [μ₂]; rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h1p2_ne]
  have hμ₁_μ₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, μ₁ (μ₂ z) = z := fun z hz ↦ by
    have h1 := hden₂_ne z hz
    have hnum : μ₂ z + (p : ℂ) = z * (1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) := by
      dsimp only [μ₂]; rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
    have hden : 1 + (p : ℂ) * μ₂ z = (1 - (p : ℂ) ^ 2) / (1 - (p : ℂ) * z) := by
      dsimp only [μ₂]; rw [eq_div_iff h1, add_mul, mul_div_assoc', div_mul_cancel₀ _ h1]; ring
    dsimp only [μ₁]; rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h1p2_ne]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1 \ {0}) :=
    hc.differentiableOn.comp (hμ₁_diff.mono Set.sdiff_subset) fun ζ hζ ↦
      ⟨hμ₁_maps hζ.1, hμ₁_ne_p ζ hζ⟩
  have hF_inj : Set.InjOn F (Metric.ball 0 1 \ {0}) := fun ζ₁ hζ₁ ζ₂ hζ₂ hEq ↦ by
    have h1 := hc.injOn ⟨hμ₁_maps hζ₁.1, hμ₁_ne_p ζ₁ hζ₁⟩ ⟨hμ₁_maps hζ₂.1, hμ₁_ne_p ζ₂ hζ₂⟩ hEq
    simpa [hμ₂_μ₁ ζ₁ hζ₁.1, hμ₂_μ₁ ζ₂ hζ₂.1] using congrArg μ₂ h1
  obtain ⟨g, hg_an, hgp, hf_ev⟩ := (meromorphicOrderAt_eq_int_iff hc.meromorphicAt).mp
    hc.meromorphicOrderAt_eq
  let G : ℂ → ℂ := fun ζ ↦ ((1 + (p : ℂ) * ζ) / (1 - (p : ℂ) ^ 2)) * g (μ₁ ζ)
  have hμ₁_an0 : AnalyticAt ℂ μ₁ 0 := hμ₁_diff.analyticAt (isOpen_ball.mem_nhds (by simp))
  have hμ₁_0 : μ₁ 0 = (p : ℂ) := by simp [μ₁]
  have hG_an0 : AnalyticAt ℂ G 0 :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div analyticAt_const h1p2_ne).mul
      ((hμ₁_0 ▸ hg_an).comp hμ₁_an0)
  have hG0_ne : G 0 ≠ 0 := by
    dsimp only [G]; rw [hμ₁_0, mul_zero, add_zero]
    exact mul_ne_zero (div_ne_zero one_ne_zero h1p2_ne) hgp
  have hF_ev0 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), F ζ = (ζ - 0) ^ (-1 : ℤ) • G ζ := by
    have h0b : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    have hμ₁_tend : Tendsto μ₁ (𝓝[≠] (0 : ℂ)) (𝓝[≠] (p : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hμ₁_0 ▸ hμ₁_an0.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0b),
        self_mem_nhdsWithin] with ζ hζ hζ0
      exact hμ₁_ne_p ζ ⟨hζ, hζ0⟩
    filter_upwards [hμ₁_tend.eventually hf_ev,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0b),
      self_mem_nhdsWithin] with ζ hζ_eq hζ_ball hζ0
    have hden := hden₁_ne ζ hζ_ball
    have hsub : μ₁ ζ - (p : ℂ) = ζ * (1 - (p : ℂ) ^ 2) / (1 + (p : ℂ) * ζ) := by
      dsimp only [μ₁]; rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]; ring
    dsimp only [F, G]; rw [hζ_eq, hsub]
    simp only [sub_zero, zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hF_mero : MeromorphicAt F 0 := by
    have h1 : MeromorphicAt (fun ζ : ℂ ↦ (ζ - 0) ^ (-1 : ℤ)) 0 :=
      ((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow (-1)
    exact (h1.fun_mul hG_an0.meromorphicAt).congr (by
      filter_upwards [hF_ev0] with ζ hζ; simpa [smul_eq_mul] using hζ.symm)
  have hF_ord : meromorphicOrderAt F 0 = (-1 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hF_mero).mpr ⟨G, hG_an0, hG0_ne, hF_ev0⟩
  have hF_img : F '' (Metric.ball 0 1 \ {0}) = f '' (Metric.ball 0 1 \ {(p : ℂ)}) := by
    ext w; constructor
    · rintro ⟨ζ, hζ, rfl⟩; exact ⟨μ₁ ζ, ⟨hμ₁_maps hζ.1, hμ₁_ne_p ζ hζ⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨μ₂ z, ⟨hμ₂_maps hz.1, div_ne_zero (sub_ne_zero.mpr hz.2) (hden₂_ne z hz.1)⟩, ?_⟩
      dsimp only [F]; rw [hμ₁_μ₂ z hz.1]
  have hF_conv : Convex ℝ (F '' (Metric.ball 0 1 \ {0}))ᶜ := by
    rw [hF_img]; exact hc.convex_compl_image
  have hconc : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
      0 ≤ (-(1 + w * deriv (deriv F) w / deriv F w)).re := fun w hw ↦
    re_neg_one_add_mul_deriv_div_nonneg_of_convex_compl hF_diff hF_inj hF_mero hF_ord hF_conv hw
  exact norm_taylorCoeffZero_le_of_exterior_concave hp hc.differentiableOn hc.injOn
    hc.meromorphicAt hc.meromorphicOrderAt_eq hf.deriv_zero hconc hn

/-- Extension of the Avkhadiev--Pommerenke--Wirths coefficient bound to all `n : ℕ`. -/
theorem norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent_all {p : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ (1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1)) := by
  rcases n with _ | n
  · exact norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent_le_one hf (Nat.zero_le 1)
  · exact norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent hf (Nat.succ_pos n)

/-- **Affine-normalized Avkhadiev--Pommerenke--Wirths bound:** for any concave univalent `f`
with simple pole at `p ∈ (0, 1)` and `n ≥ 1`,
`|f^{(n)}(0) / n!| ≤ ((1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1))) * |f'(0)|`. -/
theorem norm_taylorCoeffZero_le_mul_norm_deriv_of_isConcaveUnivalent {p : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveUnivalent p f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤
      ((1 - p ^ (2 * n)) / ((1 - p ^ 2) * p ^ (n - 1))) * ‖deriv f 0‖ := by
  have hd0 := hf.deriv_zero_ne_zero; let g : ℂ → ℂ := fun z ↦ (f z - f 0) / deriv f 0
  have hg_conc : IsConcaveUnivalent p g :=
    ((hf.sub_const (f 0)).const_mul (inv_ne_zero hd0)).congr fun z _ ↦ by dsimp [g]; ring
  have hg_deriv0 : deriv g 0 = 1 := by
    have hS := (isOpen_ball.sdiff isClosed_singleton).mem_nhds (zero_mem_ball_sdiff hf.mem_Ioo)
    have hdf0 := (hf.differentiableOn.differentiableAt hS).hasDerivAt
    rw [((hdf0.sub_const (f 0)).div_const _).deriv, div_self hd0]
  have han := hf.differentiableOn_ball_pole.analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self hf.mem_Ioo.1))
  have hsub : iteratedDeriv n (fun z ↦ f z - f 0) 0 = iteratedDeriv n f 0 := by
    rw [iteratedDeriv_fun_sub han.contDiffAt contDiffAt_const, iteratedDeriv_const]
    simp [show n ≠ 0 by omega]
  have htc_g : taylorCoeffZero g n = taylorCoeffZero f n / deriv f 0 := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def]; dsimp [g]
    rw [iteratedDeriv_div_const, hsub, div_right_comm]
  have hbound := norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent
    ⟨hg_conc, by simp [g], hg_deriv0⟩ hn
  rw [htc_g, norm_div] at hbound; exact (div_le_iff₀ (norm_pos_iff.mpr hd0)).mp hbound

/-- **Bohr majorant bound on `[0, p)`:** every `f ∈ Co(p)` satisfies
`bohrMajorantSum f r ≤ r / ((1 - r / p) * (1 - p * r))` for all `r ∈ [0, p)`. -/
theorem IsNormalizedConcaveUnivalent.bohrMajorantSum_le {p r : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedConcaveUnivalent p f) (hr : r ∈ Set.Ico (0 : ℝ) p) :
    bohrMajorantSum f r ≤ r / ((1 - r / p) * (1 - p * r)) := by
  have hp := hf.isConcaveUnivalent.mem_Ioo
  have h1mp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  obtain ⟨hsum_ext, _⟩ := summable_norm_taylorCoeffZero_concaveExtremal hp hr
  have hle_term : ∀ n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n ≤
      ‖taylorCoeffZero (concaveExtremal p) n‖ * r ^ n := fun n ↦ by
    cases n with
    | zero => simp [hf.map_zero]
    | succ k =>
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr.1 (k + 1))
      have h1 := norm_taylorCoeffZero_le_of_isNormalizedConcaveUnivalent hf (Nat.succ_pos k)
      have h2 : ‖taylorCoeffZero (concaveExtremal p) (k + 1)‖ =
          (1 - p ^ (2 * (k + 1))) / ((1 - p ^ 2) * p ^ k) := by
        rw [taylorCoeffZero_concaveExtremal_succ hp k, Complex.norm_real, Real.norm_of_nonneg]
        exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1.le hp.2.le))
          (mul_nonneg h1mp2.le (pow_nonneg hp.1.le k))
      simpa [Nat.add_sub_cancel] using h1.trans_eq h2.symm
  have hsum_f := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n)) hle_term hsum_ext
  rw [bohrMajorantSum_def, ← bohrMajorantSum_concaveExtremal_eq hp hr, bohrMajorantSum_def]
  exact hsum_f.tsum_le_tsum hle_term hsum_ext

end AvkhadievPommerenkeWirths

end Complex
