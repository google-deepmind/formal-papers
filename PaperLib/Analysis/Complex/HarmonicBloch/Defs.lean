module

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Harmonic $\alpha$-Bloch Spaces on the Open Unit Disc

Constructs the harmonic $\alpha$-Bloch spaces `Complex.HarmonicBlochSpace α`
($\alpha \in \mathbb{R}$) and the little harmonic $\alpha$-Bloch subspaces
`Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace α` on `Metric.ball (0 : ℂ) 1` (normalized to
`0` outside the disc), together with the extended seminorm and norm, normed vector space structure,
constants, pointwise conjugation involution, harmonic monomials (`0 ≤ α`), isometric embedding of
`Complex.DiskBlochSpace`, and the non-Bloch witness `z ↦ (1 - z)⁻¹` for `α ≤ 1` (`α < 2`).

## Main declarations

* `Complex.harmonicBlochWeight`, `Complex.harmonicBlochESeminorm`, `Complex.harmonicBlochENorm`,
  `Complex.SatisfiesHarmonicBlochBound`, `Complex.SatisfiesLittleHarmonicBlochBound`:
  the harmonic $\alpha$-Bloch weight $(1 - |z|^2)^\alpha (|f_z(z)| + |f_{\bar z}(z)|)$, extended
  seminorm and norm in `ℝ≥0∞`, and the big/little harmonic Bloch boundedness predicates.
* `Complex.HarmonicBlochSpace`, `Complex.HarmonicBlochSpace.mkOfHarmonicOnNhd`,
  `Complex.HarmonicBlochSpace.seminorm`, `Complex.HarmonicBlochSpace.instNormedAddCommGroup`,
  `Complex.HarmonicBlochSpace.instNormedSpaceComplex`,
  `Complex.HarmonicBlochSpace.instNormedSpaceReal`:
  the carrier type, constructor from `HarmonicOnNhd` functions, real-valued seminorm, and complex
  and real normed vector space structures with norm `‖f‖ = ‖f 0‖ + f.seminorm`.
* `Complex.HarmonicBlochSpace.const`, `Complex.HarmonicBlochSpace.conjMap`,
  `Complex.HarmonicBlochSpace.monomial`, `Complex.HarmonicBlochSpace.conjMonomial`,
  `Complex.HarmonicBlochSpace.symmMonomial`, `Complex.HarmonicBlochSpace.ofDiskBlochSpace`,
  `Complex.HarmonicBlochSpace.littleHarmonicBlochSubmodule`,
  `Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace`,
  `Complex.HarmonicBlochSpace.not_satisfiesHarmonicBlochBound_inv_one_sub`:
  constant functions, conjugate-linear isometric conjugation involution, harmonic monomials for
  `0 ≤ α`, isometric embedding from `Complex.DiskBlochSpace`, closedness of the little harmonic
  $\alpha$-Bloch subspace, and the non-membership witness `z ↦ (1 - z)⁻¹`.

## References

* Y. Estaremi, S. Esmaeili, A. Ebadian, *Essential norm of composition operators Harmonic Bloch
  spaces*, arXiv:2202.04326 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### Harmonic Bloch weight, extended norms, and boundedness predicates -/

section WeightAndBounds

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma one_sub_norm_sq_le_one (z : ℂ) : 1 - ‖z‖ ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg ‖z‖]

private lemma eventuallyEq_on_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

private lemma planarWirtingerDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    show (fun w ↦ c * f w) = c • f from rfl, fderiv_const_smul_field c]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDerivBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
  change TauCeti.conjWirtingerDeriv (c • f) z 1 = c * planarWirtingerDerivBar f z
  rw [TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, planarWirtingerDerivBar_apply]

private lemma planarWirtingerDeriv_neg (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ -f w) z = -planarWirtingerDeriv f z := by
  simpa using planarWirtingerDeriv_const_mul (-1 : ℂ) f z

private lemma planarWirtingerDerivBar_neg (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ -f w) z = -planarWirtingerDerivBar f z := by
  simpa using planarWirtingerDerivBar_const_mul (-1 : ℂ) f z

private lemma planarWirtingerDeriv_star (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ star (f w)) z = star (planarWirtingerDerivBar f z) := by
  by_cases hf : DifferentiableAt ℝ f z
  · have hcomp : fderiv ℝ (fun w ↦ star (f w)) z =
        conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
      rw [show (fun w ↦ star (f w)) = ⇑conjCLE.toContinuousLinearMap ∘ f from rfl,
        fderiv_comp z conjCLE.toContinuousLinearMap.differentiableAt hf,
        conjCLE.toContinuousLinearMap.fderiv]
    rw [planarWirtingerDeriv_eq_fderiv, hcomp, planarWirtingerDerivBar_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      Complex.star_def, map_mul, map_add, map_inv₀, map_ofNat, conj_I]
    ring
  · have hns : ¬ DifferentiableAt ℝ (fun w ↦ star (f w)) z := fun h ↦ by
      have hff : f = conjCLE ∘ (fun w ↦ star (f w)) := funext fun w ↦ by simp
      exact hf (hff ▸ conjCLE.differentiableAt.comp z h)
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hns, fderiv_zero_of_not_differentiableAt hf]
    simp

private lemma planarWirtingerDerivBar_star (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ star (f w)) z = star (planarWirtingerDeriv f z) := by
  by_cases hf : DifferentiableAt ℝ f z
  · have hcomp : fderiv ℝ (fun w ↦ star (f w)) z =
        conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
      rw [show (fun w ↦ star (f w)) = ⇑conjCLE.toContinuousLinearMap ∘ f from rfl,
        fderiv_comp z conjCLE.toContinuousLinearMap.differentiableAt hf,
        conjCLE.toContinuousLinearMap.fderiv]
    rw [planarWirtingerDerivBar_eq_fderiv, hcomp, planarWirtingerDeriv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      Complex.star_def, map_mul, map_sub, map_inv₀, map_ofNat, conj_I]
    ring
  · have hns : ¬ DifferentiableAt ℝ (fun w ↦ star (f w)) z := fun h ↦ by
      have hff : f = conjCLE ∘ (fun w ↦ star (f w)) := funext fun w ↦ by simp
      exact hf (hff ▸ conjCLE.differentiableAt.comp z h)
    rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hns, fderiv_zero_of_not_differentiableAt hf]
    simp

/-- The harmonic $\alpha$-Bloch pointwise weight
$(1 - |z|^2)^\alpha \bigl(|\partial_z f(z)| + |\partial_{\bar z} f(z)|\bigr)$ of `f : ℂ → ℂ`
at `z : ℂ`. -/
noncomputable def harmonicBlochWeight (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ α * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖)

/-- Function-level unfolding of `Complex.harmonicBlochWeight`. -/
lemma harmonicBlochWeight_def (α : ℝ) (f : ℂ → ℂ) :
    harmonicBlochWeight α f = fun z ↦
      (1 - ‖z‖ ^ 2) ^ α * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) :=
  rfl

/-- Pointwise evaluation of `Complex.harmonicBlochWeight`. -/
@[simp, grind =]
lemma harmonicBlochWeight_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicBlochWeight α f z =
      (1 - ‖z‖ ^ 2) ^ α * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) :=
  rfl

/-- Nonnegativity of `harmonicBlochWeight α f z` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
lemma harmonicBlochWeight_nonneg (α : ℝ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ harmonicBlochWeight α f z := by
  rw [harmonicBlochWeight_apply]
  exact mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α) (by positivity)

/-- Expression of `harmonicBlochWeight` in terms of `Complex.maxDirectionalStretch`. -/
lemma harmonicBlochWeight_eq_mul_maxDirectionalStretch (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicBlochWeight α f z = (1 - ‖z‖ ^ 2) ^ α * maxDirectionalStretch f z :=
  rfl

/-- Congruence of `harmonicBlochWeight` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
lemma harmonicBlochWeight_congr (α : ℝ) {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α f z = harmonicBlochWeight α g z := by
  have hev := eventuallyEq_on_ball heq hz
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, hev.planarWirtingerDeriv,
    hev.planarWirtingerDerivBar]

private lemma harmonicBlochWeight_add_le (α : ℝ) {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    harmonicBlochWeight α (fun w ↦ f₁ w + f₂ w) z ≤
      harmonicBlochWeight α f₁ z + harmonicBlochWeight α f₂ z := by
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, harmonicBlochWeight_apply,
    planarWirtingerDeriv_add h₁ h₂, planarWirtingerDerivBar_add h₁ h₂]
  have h1 : ‖planarWirtingerDeriv f₁ z + planarWirtingerDeriv f₂ z‖ ≤
      ‖planarWirtingerDeriv f₁ z‖ + ‖planarWirtingerDeriv f₂ z‖ :=
    norm_add_le _ _
  have h2 : ‖planarWirtingerDerivBar f₁ z + planarWirtingerDerivBar f₂ z‖ ≤
      ‖planarWirtingerDerivBar f₁ z‖ + ‖planarWirtingerDerivBar f₂ z‖ :=
    norm_add_le _ _
  nlinarith [Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α]

private lemma harmonicBlochWeight_const_mul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicBlochWeight α (fun w ↦ c * f w) z = ‖c‖ * harmonicBlochWeight α f z := by
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, planarWirtingerDeriv_const_mul,
    planarWirtingerDerivBar_const_mul, norm_mul, norm_mul]
  ring

private lemma continuousOn_harmonicBlochWeight (α : ℝ) {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    ContinuousOn (harmonicBlochWeight α f) (ball (0 : ℂ) 1) := by
  intro z hz
  have hfderiv : ContinuousAt (fderiv ℝ f) z :=
    ((hf z hz).1.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hd : ContinuousAt (planarWirtingerDeriv f) z := by
    have hfun : planarWirtingerDeriv f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) :=
      funext (planarWirtingerDeriv_eq_fderiv f)
    rw [hfun]
    exact continuousAt_const.mul ((hfderiv.clm_apply continuousAt_const).sub
      (continuousAt_const.mul (hfderiv.clm_apply continuousAt_const)))
  have hdb : ContinuousAt (planarWirtingerDerivBar f) z := by
    have hfun : planarWirtingerDerivBar f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) :=
      funext (planarWirtingerDerivBar_eq_fderiv f)
    rw [hfun]
    exact continuousAt_const.mul ((hfderiv.clm_apply continuousAt_const).add
      (continuousAt_const.mul (hfderiv.clm_apply continuousAt_const)))
  have hwt : ContinuousAt (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ α) z :=
    ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).rpow_const
      (Or.inl (one_sub_norm_sq_pos hz).ne'))
  exact (hwt.mul (hd.norm.add hdb.norm)).continuousWithinAt

/-- The extended harmonic $\alpha$-Bloch seminorm in `ℝ≥0∞`:
`⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (harmonicBlochWeight α f z)`. -/
noncomputable def harmonicBlochESeminorm (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (harmonicBlochWeight α f z)

/-- Definitional unfolding of `Complex.harmonicBlochESeminorm`. -/
lemma harmonicBlochESeminorm_def (α : ℝ) (f : ℂ → ℂ) :
    harmonicBlochESeminorm α f =
      ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (harmonicBlochWeight α f z) :=
  rfl

/-- Upper-bound characterization of `Complex.harmonicBlochESeminorm`. -/
lemma harmonicBlochESeminorm_le_iff {α : ℝ} {f : ℂ → ℂ} {C : ℝ≥0∞} :
    harmonicBlochESeminorm α f ≤ C ↔
      ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal (harmonicBlochWeight α f z) ≤ C := by
  rw [harmonicBlochESeminorm_def, iSup_le_iff]
  exact ⟨fun h z hz ↦ h ⟨z, hz⟩, fun h z ↦ h z.val z.property⟩

/-- The extended harmonic $\alpha$-Bloch norm in `ℝ≥0∞`:
`‖f 0‖ₑ + harmonicBlochESeminorm α f`. -/
noncomputable def harmonicBlochENorm (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ‖f 0‖ₑ + harmonicBlochESeminorm α f

/-- Definitional unfolding of `Complex.harmonicBlochENorm`. -/
lemma harmonicBlochENorm_def (α : ℝ) (f : ℂ → ℂ) :
    harmonicBlochENorm α f = ‖f 0‖ₑ + harmonicBlochESeminorm α f :=
  rfl

/-- Explicit supremum expression for `Complex.harmonicBlochENorm`. -/
lemma harmonicBlochENorm_eq (α : ℝ) (f : ℂ → ℂ) :
    harmonicBlochENorm α f =
      ‖f 0‖ₑ + ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (harmonicBlochWeight α f z) :=
  rfl

/-- Finiteness of `harmonicBlochENorm` is equivalent to finiteness of `harmonicBlochESeminorm`. -/
lemma harmonicBlochENorm_lt_top_iff {α : ℝ} {f : ℂ → ℂ} :
    harmonicBlochENorm α f < ⊤ ↔ harmonicBlochESeminorm α f < ⊤ := by
  rw [harmonicBlochENorm_def, ENNReal.add_lt_top]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨eNorm_lt_top, h⟩⟩

/-- Predicate stating that `f : ℂ → ℂ` has uniformly bounded harmonic $\alpha$-Bloch weight on
`Metric.ball (0 : ℂ) 1`. -/
def SatisfiesHarmonicBlochBound (α : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight α f z ≤ C

/-- Definitional characterization of `Complex.SatisfiesHarmonicBlochBound`. -/
@[simp, grind =]
lemma satisfiesHarmonicBlochBound_iff {α : ℝ} {f : ℂ → ℂ} :
    SatisfiesHarmonicBlochBound α f ↔
      ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight α f z ≤ C :=
  Iff.rfl

/-- Bounded-range characterization of `Complex.SatisfiesHarmonicBlochBound`. -/
lemma satisfiesHarmonicBlochBound_iff_bddAbove {α : ℝ} {f : ℂ → ℂ} :
    SatisfiesHarmonicBlochBound α f ↔
      BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ harmonicBlochWeight α f z) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z.val z.property⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun z hz ↦ hC ⟨⟨z, hz⟩, rfl⟩⟩⟩

/-- Equivalence between `SatisfiesHarmonicBlochBound` and finiteness of
`harmonicBlochESeminorm`. -/
lemma satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top {α : ℝ} {f : ℂ → ℂ} :
    SatisfiesHarmonicBlochBound α f ↔ harmonicBlochESeminorm α f < ⊤ := by
  constructor
  · rintro ⟨C, hC⟩
    refine lt_of_le_of_lt (b := ENNReal.ofReal C)
      (harmonicBlochESeminorm_le_iff.mpr fun z hz ↦ ?_) ENNReal.ofReal_lt_top
    exact ENNReal.ofReal_le_ofReal (hC z hz)
  · intro hlt
    refine ⟨(harmonicBlochESeminorm α f).toReal, fun z hz ↦ ?_⟩
    have hle : ENNReal.ofReal (harmonicBlochWeight α f z) ≤ harmonicBlochESeminorm α f := by
      rw [harmonicBlochESeminorm_def]
      exact le_iSup (fun w : ball (0 : ℂ) 1 ↦ ENNReal.ofReal (harmonicBlochWeight α f w)) ⟨z, hz⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle

/-- Congruence of `SatisfiesHarmonicBlochBound` for functions agreeing on `Metric.ball (0 : ℂ) 1`.
-/
lemma SatisfiesHarmonicBlochBound.congr {α : ℝ} {f g : ℂ → ℂ}
    (hf : SatisfiesHarmonicBlochBound α f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    SatisfiesHarmonicBlochBound α g := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun z hz ↦ by rw [← harmonicBlochWeight_congr α heq hz]; exact hC z hz⟩

/-- Predicate stating that `f : ℂ → ℂ` satisfies the little harmonic $\alpha$-Bloch vanishing
condition
$\lim_{|z| \to 1^-} (1 - |z|^2)^\alpha (|\partial_z f(z)| + |\partial_{\bar z} f(z)|) = 0$. -/
def SatisfiesLittleHarmonicBlochBound (α : ℝ) (f : ℂ → ℂ) : Prop :=
  Tendsto (harmonicBlochWeight α f) (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 (0 : ℝ))

/-- Definitional unfolding of `Complex.SatisfiesLittleHarmonicBlochBound`. -/
lemma satisfiesLittleHarmonicBlochBound_def (α : ℝ) (f : ℂ → ℂ) :
    SatisfiesLittleHarmonicBlochBound α f ↔
      Tendsto (harmonicBlochWeight α f) (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 (0 : ℝ)) :=
  Iff.rfl

/-- Filter-limit characterization of `Complex.SatisfiesLittleHarmonicBlochBound`. -/
lemma satisfiesLittleHarmonicBlochBound_iff_tendsto {α : ℝ} {f : ℂ → ℂ} :
    SatisfiesLittleHarmonicBlochBound α f ↔
      Tendsto (harmonicBlochWeight α f) (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 (0 : ℝ)) :=
  Iff.rfl

/-- Annular $\varepsilon$-$r$ characterization of `Complex.SatisfiesLittleHarmonicBlochBound`. -/
theorem satisfiesLittleHarmonicBlochBound_iff_forall_lt {α : ℝ} {f : ℂ → ℂ} :
    SatisfiesLittleHarmonicBlochBound α f ↔
      ∀ ε > 0, ∃ r ∈ Ico (0 : ℝ) 1,
        ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → harmonicBlochWeight α f z < ε := by
  constructor
  · intro h ε hε
    have hmem : {z : ℂ | harmonicBlochWeight α f z ∈ ball (0 : ℝ) ε} ∈
        Filter.comap norm (𝓝[<] (1 : ℝ)) :=
      h (ball_mem_nhds 0 hε)
    rcases Filter.mem_comap.mp hmem with ⟨U, hU, hsub⟩
    rcases nhdsLT_basis (1 : ℝ) |>.mem_iff.mp hU with ⟨r₀, hr₀, hIoo⟩
    have hrmax : max r₀ 0 < 1 := max_lt hr₀ one_pos
    refine ⟨(max r₀ 0 + 1) / 2, ⟨by positivity, by linarith⟩, fun z hz hrz ↦ ?_⟩
    have hr₀_lt : r₀ < ‖z‖ := by
      have h1 : r₀ ≤ max r₀ 0 := le_max_left _ _
      have h2 : max r₀ 0 < (max r₀ 0 + 1) / 2 := by linarith
      linarith
    have hz_mem : z ∈ norm ⁻¹' U := hIoo ⟨hr₀_lt, mem_ball_zero_iff.mp hz⟩
    exact lt_of_abs_lt (by simpa [Real.dist_eq] using hsub hz_mem)
  · intro h
    rw [satisfiesLittleHarmonicBlochBound_iff_tendsto, Metric.tendsto_nhds]
    intro ε hε
    rcases h ε hε with ⟨r, hr, hbd⟩
    refine Filter.mem_comap.mpr ⟨Ico r 1, Ico_mem_nhdsLT hr.2, fun z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
    have hnn : 0 ≤ harmonicBlochWeight α f z := harmonicBlochWeight_nonneg α f hz_ball
    change dist (harmonicBlochWeight α f z) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hbd z hz_ball hz.1

/-- Congruence of `SatisfiesLittleHarmonicBlochBound` for functions agreeing on
`Metric.ball (0 : ℂ) 1`. -/
lemma SatisfiesLittleHarmonicBlochBound.congr {α : ℝ} {f g : ℂ → ℂ}
    (hf : SatisfiesLittleHarmonicBlochBound α f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    SatisfiesLittleHarmonicBlochBound α g := by
  rw [satisfiesLittleHarmonicBlochBound_iff_forall_lt] at hf ⊢
  intro ε hε
  rcases hf ε hε with ⟨r, hr, hbd⟩
  exact ⟨r, hr, fun z hz hrz ↦ by
    rw [← harmonicBlochWeight_congr α heq hz]
    exact hbd z hz hrz⟩

/-- Every harmonic function on `Metric.ball (0 : ℂ) 1` satisfying the little harmonic
$\alpha$-Bloch condition satisfies `SatisfiesHarmonicBlochBound`. -/
theorem SatisfiesLittleHarmonicBlochBound.satisfiesHarmonicBlochBound {α : ℝ} {f : ℂ → ℂ}
    (hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf_lit : SatisfiesLittleHarmonicBlochBound α f) :
    SatisfiesHarmonicBlochBound α f := by
  rcases (satisfiesLittleHarmonicBlochBound_iff_forall_lt.mp hf_lit) 1 one_pos with
    ⟨r, hr, htail⟩
  have hcont : ContinuousOn (harmonicBlochWeight α f) (closedBall (0 : ℂ) r) :=
    (continuousOn_harmonicBlochWeight α hf_harm).mono (closedBall_subset_ball hr.2)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont
  refine ⟨max M 1, fun z hz ↦ ?_⟩
  by_cases hzr : ‖z‖ ≤ r
  · have hzb : harmonicBlochWeight α f z ≤ M := by
      refine (le_abs_self _).trans ?_
      simpa only [Real.norm_eq_abs] using hM z (mem_closedBall_zero_iff.mpr hzr)
    exact hzb.trans (le_max_left _ _)
  · exact (htail z hz (not_le.mp hzr).le).le.trans (le_max_right _ _)

end WeightAndBounds

/-! ### The Harmonic $\alpha$-Bloch Space `HarmonicBlochSpace α` -/

/-- The harmonic $\alpha$-Bloch space $\mathcal{HB}(\alpha)$ of complex-valued harmonic functions
on `Metric.ball (0 : ℂ) 1` satisfying `SatisfiesHarmonicBlochBound α`, canonically extended by `0`
outside `Metric.ball (0 : ℂ) 1`. -/
structure HarmonicBlochSpace (α : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Harmonicity on `Metric.ball (0 : ℂ) 1`. -/
  harmonicOnNhd' : HarmonicOnNhd toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Existence of a finite harmonic $\alpha$-Bloch bound on `Metric.ball (0 : ℂ) 1`. -/
  satisfiesBound' : SatisfiesHarmonicBlochBound α toFun

namespace HarmonicBlochSpace

section Core

variable {α : ℝ}

/-- Function-like coercion evaluating `f : HarmonicBlochSpace α` on `ℂ`. -/
instance instFunLike : FunLike (HarmonicBlochSpace α) ℂ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
lemma toFun_eq_coe (f : HarmonicBlochSpace α) : f.toFun = (f : ℂ → ℂ) :=
  rfl

/-- Extensionality for `HarmonicBlochSpace α` on `ℂ`. -/
@[ext]
theorem ext {f g : HarmonicBlochSpace α} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Every element of `HarmonicBlochSpace α` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma apply_eq_zero_of_notMem (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Extensionality for `HarmonicBlochSpace α` on `Metric.ball (0 : ℂ) 1`. -/
theorem ext_on_ball {f g : HarmonicBlochSpace α} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

/-- Every element of `HarmonicBlochSpace α` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
lemma harmonicOnNhd (f : HarmonicBlochSpace α) : HarmonicOnNhd f (ball (0 : ℂ) 1) :=
  f.harmonicOnNhd'

/-- Every element of `HarmonicBlochSpace α` is continuous on `Metric.ball (0 : ℂ) 1`. -/
lemma continuousOn (f : HarmonicBlochSpace α) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.harmonicOnNhd.continuousOn

/-- Every element of `HarmonicBlochSpace α` is $C^2$ on `Metric.ball (0 : ℂ) 1`. -/
lemma contDiffOn (f : HarmonicBlochSpace α) : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1) :=
  f.harmonicOnNhd.contDiffOn

/-- Every element of `HarmonicBlochSpace α` is real-analytic on `Metric.ball (0 : ℂ) 1`. -/
lemma analyticOnNhd (f : HarmonicBlochSpace α) : AnalyticOnNhd ℝ f (ball (0 : ℂ) 1) :=
  f.harmonicOnNhd.analyticOnNhd

/-- Every element of `HarmonicBlochSpace α` is `ℝ`-differentiable on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn_real (f : HarmonicBlochSpace α) : DifferentiableOn ℝ f (ball (0 : ℂ) 1) :=
  f.contDiffOn.differentiableOn two_ne_zero

/-- Every element of `HarmonicBlochSpace α` is `ℝ`-differentiable at each point of
`Metric.ball (0 : ℂ) 1`. -/
lemma differentiableAt_real (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ f z :=
  f.differentiableOn_real.differentiableAt (isOpen_ball.mem_nhds hz)

/-- Every `f : HarmonicBlochSpace α` satisfies `SatisfiesHarmonicBlochBound α`. -/
lemma satisfiesBound (f : HarmonicBlochSpace α) : SatisfiesHarmonicBlochBound α f :=
  f.satisfiesBound'

/-- Upper boundedness of `harmonicBlochWeight α f` on `Metric.ball (0 : ℂ) 1`. -/
lemma bddAbove_weight (f : HarmonicBlochSpace α) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ harmonicBlochWeight α f z) :=
  satisfiesHarmonicBlochBound_iff_bddAbove.mp f.satisfiesBound

/-- Construct an element of `HarmonicBlochSpace α` from any function harmonic on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesHarmonicBlochBound α`, normalizing it to `0` outside
the disc. -/
noncomputable def mkOfHarmonicOnNhd (α : ℝ) (g : ℂ → ℂ)
    (hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1)) (hg_bd : SatisfiesHarmonicBlochBound α g) :
    HarmonicBlochSpace α where
  toFun z := by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0
  harmonicOnNhd' z hz := by
    refine (harmonicAt_congr_nhds ?_).mpr (hg_harm z hz)
    refine eventuallyEq_on_ball (fun w hw ↦ ?_) hz
    classical simp [hw]
  eq_zero_of_notMem' _ hz := by classical simp [hz]
  satisfiesBound' := by
    refine hg_bd.congr fun _ hz ↦ ?_
    classical simp [hz]

/-- Definitional unfolding of `mkOfHarmonicOnNhd`. -/
lemma mkOfHarmonicOnNhd_def (α : ℝ) (g : ℂ → ℂ)
    (hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1)) (hg_bd : SatisfiesHarmonicBlochBound α g)
    (z : ℂ) :
    mkOfHarmonicOnNhd α g hg_harm hg_bd z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0 :=
  rfl

/-- Evaluation of `mkOfHarmonicOnNhd` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma mkOfHarmonicOnNhd_of_mem (α : ℝ) (g : ℂ → ℂ)
    (hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1)) (hg_bd : SatisfiesHarmonicBlochBound α g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd α g hg_harm hg_bd z = g z := by
  classical simp [mkOfHarmonicOnNhd_def, hz]

/-- `planarWirtingerDeriv` of `mkOfHarmonicOnNhd` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
lemma planarWirtingerDeriv_mkOfHarmonicOnNhd_of_mem (α : ℝ) (g : ℂ → ℂ)
    (hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1)) (hg_bd : SatisfiesHarmonicBlochBound α g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (mkOfHarmonicOnNhd α g hg_harm hg_bd) z = planarWirtingerDeriv g z :=
  (eventuallyEq_on_ball (fun _ hw ↦ mkOfHarmonicOnNhd_of_mem α g hg_harm hg_bd hw)
    hz).planarWirtingerDeriv

/-- `planarWirtingerDerivBar` of `mkOfHarmonicOnNhd` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
lemma planarWirtingerDerivBar_mkOfHarmonicOnNhd_of_mem (α : ℝ) (g : ℂ → ℂ)
    (hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1)) (hg_bd : SatisfiesHarmonicBlochBound α g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (mkOfHarmonicOnNhd α g hg_harm hg_bd) z =
      planarWirtingerDerivBar g z :=
  (eventuallyEq_on_ball (fun _ hw ↦ mkOfHarmonicOnNhd_of_mem α g hg_harm hg_bd hw)
    hz).planarWirtingerDerivBar

end Core

/-! ### Seminorm and Normed Vector Space Structure -/

section NormedSpace

variable {α : ℝ}

/-- The harmonic $\alpha$-Bloch seminorm
$\||f\||_{\mathcal{HB}(\alpha)} = \sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha
(|\partial_z f(z)| + |\partial_{\bar z} f(z)|)$. -/
noncomputable def seminorm (f : HarmonicBlochSpace α) : ℝ :=
  ⨆ z : ball (0 : ℂ) 1, harmonicBlochWeight α f z

/-- Definitional unfolding of `HarmonicBlochSpace.seminorm`. -/
lemma seminorm_def (f : HarmonicBlochSpace α) :
    f.seminorm = ⨆ z : ball (0 : ℂ) 1, harmonicBlochWeight α f z :=
  rfl

/-- Nonnegativity of `HarmonicBlochSpace.seminorm`. -/
lemma seminorm_nonneg (f : HarmonicBlochSpace α) : 0 ≤ f.seminorm :=
  (harmonicBlochWeight_nonneg α f (mem_ball_self one_pos)).trans
    (le_ciSup f.bddAbove_weight ⟨0, mem_ball_self one_pos⟩)

/-- Pointwise bound on `harmonicBlochWeight α f z` by `f.seminorm`. -/
lemma harmonicBlochWeight_le_seminorm (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : harmonicBlochWeight α f z ≤ f.seminorm :=
  le_ciSup f.bddAbove_weight ⟨z, hz⟩

/-- Characterization of `f.seminorm ≤ C` via uniform pointwise weight bounds on
`Metric.ball (0 : ℂ) 1`. -/
lemma seminorm_le_iff (f : HarmonicBlochSpace α) {C : ℝ} :
    f.seminorm ≤ C ↔ ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight α f z ≤ C :=
  ⟨fun h z hz ↦ (f.harmonicBlochWeight_le_seminorm hz).trans h, fun h ↦ by
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    exact ciSup_le fun z ↦ h z.val z.property⟩

private lemma linear_comb_weight_bound (a b : ℂ) (f g : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (fun w ↦ a * f w + b * g w) z ≤
      ‖a‖ * f.seminorm + ‖b‖ * g.seminorm := by
  have h1 := harmonicBlochWeight_add_le α hz ((f.differentiableAt_real hz).const_mul a)
    ((g.differentiableAt_real hz).const_mul b)
  rw [harmonicBlochWeight_const_mul, harmonicBlochWeight_const_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left (f.harmonicBlochWeight_le_seminorm hz) (norm_nonneg a),
    mul_le_mul_of_nonneg_left (g.harmonicBlochWeight_le_seminorm hz) (norm_nonneg b)]

/-- Zero element of `HarmonicBlochSpace α`. -/
noncomputable instance instZero : Zero (HarmonicBlochSpace α) where
  zero := ⟨0, harmonicOnNhd_const 0, fun _ _ ↦ rfl, ⟨0, fun _ _ ↦ by simp⟩⟩

/-- Pointwise addition on `HarmonicBlochSpace α`. -/
noncomputable instance instAdd : Add (HarmonicBlochSpace α) where
  add f g :=
    ⟨fun z ↦ f z + g z, f.harmonicOnNhd.add g.harmonicOnNhd,
      fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
      ⟨f.seminorm + g.seminorm, fun _ hz ↦ by simpa using linear_comb_weight_bound 1 1 f g hz⟩⟩

/-- Pointwise negation on `HarmonicBlochSpace α`. -/
noncomputable instance instNeg : Neg (HarmonicBlochSpace α) where
  neg f :=
    ⟨fun z ↦ -f z, f.harmonicOnNhd.neg, fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
      ⟨f.seminorm, fun z hz ↦ by
        rw [harmonicBlochWeight_apply, planarWirtingerDeriv_neg, planarWirtingerDerivBar_neg,
          norm_neg, norm_neg]
        exact f.harmonicBlochWeight_le_seminorm hz⟩⟩

/-- Pointwise subtraction on `HarmonicBlochSpace α`. -/
noncomputable instance instSub : Sub (HarmonicBlochSpace α) where
  sub f g :=
    ⟨fun z ↦ f z - g z, f.harmonicOnNhd.sub g.harmonicOnNhd,
      fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
      ⟨f.seminorm + g.seminorm, fun _ hz ↦ by
        simpa [sub_eq_add_neg] using linear_comb_weight_bound 1 (-1) f g hz⟩⟩

/-- Pointwise `ℂ`-scalar multiplication on `HarmonicBlochSpace α`. -/
noncomputable instance instSMulComplex : SMul ℂ (HarmonicBlochSpace α) where
  smul c f :=
    ⟨fun z ↦ c * f z,
      f.harmonicOnNhd.comp_CLM ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ),
      fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
      ⟨‖c‖ * f.seminorm, fun _ hz ↦ by simpa using linear_comb_weight_bound c 0 f f hz⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `HarmonicBlochSpace α`. -/
noncomputable instance instSMulReal : SMul ℝ (HarmonicBlochSpace α) where
  smul r f := (r : ℂ) • f

@[simp, grind =]
lemma zero_apply (z : ℂ) : (0 : HarmonicBlochSpace α) z = 0 :=
  rfl

@[simp, grind =]
lemma add_apply (f g : HarmonicBlochSpace α) (z : ℂ) : (f + g) z = f z + g z :=
  rfl

@[simp, grind =]
lemma neg_apply (f : HarmonicBlochSpace α) (z : ℂ) : (-f) z = -f z :=
  rfl

@[simp, grind =]
lemma sub_apply (f g : HarmonicBlochSpace α) (z : ℂ) : (f - g) z = f z - g z :=
  rfl

@[simp, grind =]
lemma smul_apply (c : ℂ) (f : HarmonicBlochSpace α) (z : ℂ) : (c • f) z = c * f z :=
  rfl

@[simp, grind =]
lemma real_smul_apply (r : ℝ) (f : HarmonicBlochSpace α) (z : ℂ) : (r • f) z = (r : ℂ) * f z :=
  rfl

/-- Additive commutative group structure on `HarmonicBlochSpace α`. -/
noncomputable instance instAddCommGroup : AddCommGroup (HarmonicBlochSpace α) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

/-- The harmonic $\alpha$-Bloch seminorm of `0` vanishes. -/
@[simp]
lemma seminorm_zero : (0 : HarmonicBlochSpace α).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun _ _ ↦ by
    change harmonicBlochWeight α (0 : ℂ → ℂ) _ ≤ 0
    simp) (seminorm_nonneg _)

/-- The harmonic $\alpha$-Bloch seminorm is invariant under negation. -/
@[simp]
lemma seminorm_neg (f : HarmonicBlochSpace α) : (-f).seminorm = f.seminorm := by
  simp only [seminorm_def]
  congr 1
  ext z
  change harmonicBlochWeight α (fun w ↦ -f w) z.val = harmonicBlochWeight α f z.val
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_neg, planarWirtingerDerivBar_neg,
    norm_neg, norm_neg]
  rfl

/-- Subadditivity of `HarmonicBlochSpace.seminorm`. -/
lemma seminorm_add_le (f g : HarmonicBlochSpace α) : (f + g).seminorm ≤ f.seminorm + g.seminorm :=
  (seminorm_le_iff _).mpr fun z hz ↦ by
    have hbd := linear_comb_weight_bound 1 1 f g hz
    rw [show (fun w ↦ (1 : ℂ) * f w + (1 : ℂ) * g w) = (f + g : ℂ → ℂ) from
        funext fun _ ↦ by simp,
      norm_one, one_mul, one_mul] at hbd
    exact hbd

/-- Absolute homogeneity `(c • f).seminorm = ‖c‖ * f.seminorm`. -/
lemma seminorm_smul (c : ℂ) (f : HarmonicBlochSpace α) : (c • f).seminorm = ‖c‖ * f.seminorm := by
  refine le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ ?_) ?_
  · have hbd := linear_comb_weight_bound c 0 f f hz
    rw [show (fun w ↦ c * f w + 0 * f w) = (c • f : ℂ → ℂ) from funext fun _ ↦ by simp,
      norm_zero, zero_mul, add_zero] at hbd
    exact hbd
  · by_cases hc : c = 0
    · simp [hc, seminorm_nonneg]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← le_div_iff₀' hcpos, seminorm_le_iff]
    intro z hz
    rw [le_div_iff₀' hcpos, ← harmonicBlochWeight_const_mul]
    exact (c • f).harmonicBlochWeight_le_seminorm hz

/-- Normed additive commutative group structure on `HarmonicBlochSpace α` with norm
`‖f‖ = ‖f 0‖ + f.seminorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HarmonicBlochSpace α) where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f 0‖ + f.seminorm
  dist f g := ‖(-f + g) 0‖ + (-f + g).seminorm
  dist_self f := by simp
  dist_comm f g := by rw [show -f + g = -(-g + f) by abel, neg_apply, norm_neg, seminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, add_apply]
    linarith [norm_add_le ((-f + g) 0) ((-g + h) 0), seminorm_add_le (-f + g) (-g + h)]
  eq_of_dist_eq_zero {f g} h := by
    have h0 : (-f + g) 0 = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg])
    have hsem : (-f + g).seminorm = 0 := by
      linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg]
    have hfderiv : ∀ w ∈ ball (0 : ℂ) 1, fderiv ℝ (-f + g : ℂ → ℂ) w = 0 := fun w hw ↦ by
      have hwt : harmonicBlochWeight α (-f + g) w ≤ 0 :=
        ((-f + g).harmonicBlochWeight_le_seminorm hw).trans_eq hsem
      have hpow : 0 < (1 - ‖w‖ ^ 2) ^ α := Real.rpow_pos_of_pos (one_sub_norm_sq_pos hw) α
      have hsum : ‖planarWirtingerDeriv (-f + g) w‖ +
          ‖planarWirtingerDerivBar (-f + g) w‖ ≤ 0 :=
        nonpos_of_mul_nonpos_right hwt hpow
      exact norm_eq_zero.mp (le_antisymm
        ((TauCeti.norm_fderiv_le_norm_wirtingerDeriv_add_norm_conjWirtingerDeriv _ w).trans hsum)
        (norm_nonneg _))
    refine neg_add_eq_zero.mp <| ext_on_ball fun z hz ↦ ?_
    have hconst : (-f + g) z = (-f + g) 0 :=
      (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
        (-f + g).differentiableOn_real
        (fun w hw ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw)
            ((-f + g).differentiableAt_real hw)]
          exact hfderiv w hw)
        hz (mem_ball_self one_pos)
    exact hconst.trans h0
  dist_eq _ _ := rfl

/-- Complex normed vector space structure on `HarmonicBlochSpace α`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (HarmonicBlochSpace α) where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _
  norm_smul_le c f := by
    change ‖(c • f) 0‖ + (c • f).seminorm ≤ ‖c‖ * (‖f 0‖ + f.seminorm)
    rw [smul_apply, norm_mul, seminorm_smul, mul_add]

/-- Real normed vector space structure on `HarmonicBlochSpace α`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (HarmonicBlochSpace α) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp
  norm_smul_le r f := by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖
    simpa only [Complex.norm_real] using norm_smul_le (r : ℂ) f

/-- Scalar compatibility between `ℝ` and `ℂ` on `HarmonicBlochSpace α`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (HarmonicBlochSpace α) where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_assoc]

/-- Definitional unfolding of `‖f‖` on `HarmonicBlochSpace α`. -/
lemma norm_def (f : HarmonicBlochSpace α) :
    ‖f‖ = ‖f 0‖ + ⨆ z : ball (0 : ℂ) 1, harmonicBlochWeight α f z :=
  rfl

/-- Decomposition `‖f‖ = ‖f 0‖ + f.seminorm` on `HarmonicBlochSpace α`. -/
lemma norm_eq_norm_zero_add_seminorm (f : HarmonicBlochSpace α) : ‖f‖ = ‖f 0‖ + f.seminorm :=
  rfl

/-- Pointwise bound `harmonicBlochWeight α f z ≤ ‖f‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicBlochWeight_le_norm (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : harmonicBlochWeight α f z ≤ ‖f‖ := by
  rw [norm_eq_norm_zero_add_seminorm]
  linarith [norm_nonneg (f 0), f.harmonicBlochWeight_le_seminorm hz]

/-- Characterization of `‖f‖ ≤ C` via pointwise weight bounds on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_le_iff (f : HarmonicBlochSpace α) {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight α f z ≤ C - ‖f 0‖ := by
  rw [norm_eq_norm_zero_add_seminorm, ← le_sub_iff_add_le', f.seminorm_le_iff]

/-- Evaluation at `0` is bounded by `‖f‖`. -/
lemma norm_apply_zero_le (f : HarmonicBlochSpace α) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq_norm_zero_add_seminorm]
  linarith [f.seminorm_nonneg]

/-- Compatibility between `‖f‖` and `Complex.harmonicBlochENorm α f`. -/
theorem ofReal_norm_eq_harmonicBlochENorm (f : HarmonicBlochSpace α) :
    ENNReal.ofReal ‖f‖ = harmonicBlochENorm α f := by
  have hsem : ENNReal.ofReal f.seminorm = harmonicBlochESeminorm α f := by
    have hlt := satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top.mp f.satisfiesBound
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_toReal hlt.ne]
      refine ENNReal.ofReal_le_ofReal ((f.seminorm_le_iff).mpr fun z hz ↦ ?_)
      have hle : ENNReal.ofReal (harmonicBlochWeight α f z) ≤ harmonicBlochESeminorm α f := by
        rw [harmonicBlochESeminorm_def]
        exact le_iSup (fun w : ball (0 : ℂ) 1 ↦ ENNReal.ofReal (harmonicBlochWeight α f w))
          ⟨z, hz⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
    · refine harmonicBlochESeminorm_le_iff.mpr fun z hz ↦ ?_
      exact ENNReal.ofReal_le_ofReal (f.harmonicBlochWeight_le_seminorm hz)
  rw [norm_eq_norm_zero_add_seminorm, ENNReal.ofReal_add (norm_nonneg _) f.seminorm_nonneg,
    ofReal_norm, hsem, harmonicBlochENorm_def]

/-- Recovery of `‖f‖` as `(harmonicBlochENorm α f).toReal`. -/
theorem norm_eq_harmonicBlochENorm_toReal (f : HarmonicBlochSpace α) :
    ‖f‖ = (harmonicBlochENorm α f).toReal := by
  rw [← ofReal_norm_eq_harmonicBlochENorm, ENNReal.toReal_ofReal (norm_nonneg f)]

end NormedSpace

/-! ### Constants, conjugation, harmonic monomials, holomorphic embedding, and little Bloch -/

section ConstructionsAndExamples

variable {α : ℝ}

/-- Constant function `z ↦ c` on `Metric.ball (0 : ℂ) 1` in `HarmonicBlochSpace α`. -/
noncomputable def const (α : ℝ) (c : ℂ) : HarmonicBlochSpace α :=
  mkOfHarmonicOnNhd α (fun _ ↦ c) (harmonicOnNhd_const c) ⟨0, fun _ _ ↦ by simp⟩

/-- Definitional unfolding of `HarmonicBlochSpace.const`. -/
lemma const_def (α : ℝ) (c : ℂ) (z : ℂ) :
    const α c z = by classical exact if z ∈ ball (0 : ℂ) 1 then c else 0 :=
  rfl

/-- Evaluation of `HarmonicBlochSpace.const` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma const_apply_of_mem (α : ℝ) (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    const α c z = c :=
  mkOfHarmonicOnNhd_of_mem α _ _ _ hz

/-- The harmonic $\alpha$-Bloch seminorm of a constant function is `0`. -/
@[simp]
lemma seminorm_const (α : ℝ) (c : ℂ) : (const α c).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    have hev := eventuallyEq_on_ball (fun _ hw ↦ const_apply_of_mem α c hw) hz
    rw [harmonicBlochWeight_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_const, planarWirtingerDerivBar_const]
    simp) (seminorm_nonneg _)

/-- The norm of `const α c` equals `‖c‖`. -/
@[simp]
lemma norm_const (α : ℝ) (c : ℂ) : ‖const α c‖ = ‖c‖ := by
  rw [norm_eq_norm_zero_add_seminorm, const_apply_of_mem α c (mem_ball_self one_pos),
    seminorm_const, add_zero]

/-- Subtracting a constant leaves `HarmonicBlochSpace.seminorm` unchanged. -/
lemma seminorm_sub_const (f : HarmonicBlochSpace α) (c : ℂ) :
    (f - const α c).seminorm = f.seminorm := by
  simp only [seminorm_def]
  congr 1
  ext z
  have hsub : EqOn (⇑(f - const α c)) (fun w ↦ f w - c) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by rw [sub_apply, const_apply_of_mem α c hw]
  have h1 : planarWirtingerDeriv (⇑(f - const α c)) z.val = planarWirtingerDeriv f z.val := by
    rw [(eventuallyEq_on_ball hsub z.property).planarWirtingerDeriv, planarWirtingerDeriv_sub_const]
  have h2 : planarWirtingerDerivBar (⇑(f - const α c)) z.val = planarWirtingerDerivBar f z.val := by
    rw [(eventuallyEq_on_ball hsub z.property).planarWirtingerDerivBar,
        planarWirtingerDerivBar_sub_const]
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, h1, h2]

/-- Adding a constant leaves `HarmonicBlochSpace.seminorm` unchanged. -/
lemma seminorm_add_const (f : HarmonicBlochSpace α) (c : ℂ) :
    (f + const α c).seminorm = f.seminorm := by
  have heq : f + const α c = f - const α (-c) := ext_on_ball fun z hz ↦ by
    simp [hz, sub_eq_add_neg]
  rw [heq, seminorm_sub_const]

/-- Nontriviality of `HarmonicBlochSpace α` for every `α : ℝ`. -/
instance instNontrivial : Nontrivial (HarmonicBlochSpace α) where
  exists_pair_ne := ⟨const α 1, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [const_apply_of_mem α 1 (mem_ball_self one_pos)] at h0⟩

/-- Any element of `HarmonicBlochSpace α` with vanishing seminorm equals `const α (f 0)`. -/
theorem eq_const_of_seminorm_eq_zero {f : HarmonicBlochSpace α} (h : f.seminorm = 0) :
    f = const α (f 0) := by
  refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
  rw [norm_eq_norm_zero_add_seminorm, sub_apply,
    const_apply_of_mem α (f 0) (mem_ball_self one_pos), sub_self, norm_zero, zero_add,
    seminorm_sub_const, h]

private lemma harmonicOnNhd_star (f : HarmonicBlochSpace α) :
    HarmonicOnNhd (fun z ↦ star (f z)) (ball (0 : ℂ) 1) := by
  change HarmonicOnNhd (conjCLE ∘ f) (ball (0 : ℂ) 1)
  exact (harmonicOnNhd_comp_CLE_iff conjCLE).mpr f.harmonicOnNhd

private lemma satisfiesBound_star (f : HarmonicBlochSpace α) :
    SatisfiesHarmonicBlochBound α (fun z ↦ star (f z)) := by
  rcases f.satisfiesBound with ⟨C, hC⟩
  refine ⟨C, fun z hz ↦ ?_⟩
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_star, planarWirtingerDerivBar_star,
    norm_star, norm_star, add_comm]
  exact hC z hz

/-- Pointwise complex conjugation as a conjugate-linear isometric involution
`HarmonicBlochSpace α ≃ₗᵢ⋆[ℂ] HarmonicBlochSpace α`. -/
noncomputable def conjMap (α : ℝ) : HarmonicBlochSpace α ≃ₗᵢ⋆[ℂ] HarmonicBlochSpace α where
  toFun f :=
    ⟨fun z ↦ star (f z), by exact harmonicOnNhd_star f,
      fun z hz ↦ by rw [f.apply_eq_zero_of_notMem hz, star_zero], by exact satisfiesBound_star f⟩
  map_add' f g := by ext z; exact star_add (f z) (g z)
  map_smul' c f := by
    ext z
    change star (c * f z) = starRingEnd ℂ c * star (f z)
    rw [starRingEnd_apply, star_mul']
  invFun f :=
    ⟨fun z ↦ star (f z), by exact harmonicOnNhd_star f,
      fun z hz ↦ by rw [f.apply_eq_zero_of_notMem hz, star_zero], by exact satisfiesBound_star f⟩
  left_inv _ := by ext z; exact star_star _
  right_inv _ := by ext z; exact star_star _
  norm_map' f := by
    have hsem : (⟨fun z ↦ star (f z), harmonicOnNhd_star f,
        fun z hz ↦ by rw [f.apply_eq_zero_of_notMem hz, star_zero],
        satisfiesBound_star f⟩ : HarmonicBlochSpace α).seminorm = f.seminorm := by
      simp only [seminorm_def]
      congr 1
      ext z
      change harmonicBlochWeight α (fun w ↦ star (f w)) z.val = harmonicBlochWeight α f z.val
      rw [harmonicBlochWeight_apply, planarWirtingerDeriv_star, planarWirtingerDerivBar_star,
        norm_star, norm_star, add_comm]
      rfl
    exact congrArg₂ (· + ·) (norm_star (f 0)) hsem

/-- Definitional unfolding of `HarmonicBlochSpace.conjMap`. -/
lemma conjMap_def (α : ℝ) (f : HarmonicBlochSpace α) :
    (conjMap α f : ℂ → ℂ) = fun z ↦ star (f z) :=
  rfl

/-- Pointwise evaluation of `HarmonicBlochSpace.conjMap`. -/
@[simp, grind =]
lemma conjMap_apply (α : ℝ) (f : HarmonicBlochSpace α) (z : ℂ) : conjMap α f z = star (f z) :=
  rfl

/-- The inverse of `conjMap α` equals `conjMap α`. -/
lemma conjMap_symm (α : ℝ) : (conjMap α).symm = conjMap α := by
  ext f z
  rfl

/-- `conjMap α` preserves norms. -/
lemma norm_conjMap (α : ℝ) (f : HarmonicBlochSpace α) : ‖conjMap α f‖ = ‖f‖ :=
  (conjMap α).norm_map f

/-- The holomorphic monomial `z ↦ z ^ n` in `HarmonicBlochSpace α` for `0 ≤ α`. -/
noncomputable def monomial {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : HarmonicBlochSpace α :=
  mkOfHarmonicOnNhd α (fun z : ℂ ↦ z ^ n)
    (by exact fun _ _ ↦ AnalyticAt.harmonicAt (analyticAt_id.pow n))
    ⟨n, fun z hz ↦ by
      rw [harmonicBlochWeight_apply, planarWirtingerDeriv_pow, planarWirtingerDerivBar_pow,
        norm_zero, add_zero, norm_mul, Complex.norm_natCast, norm_pow]
      have hr : (1 - ‖z‖ ^ 2) ^ α ≤ 1 :=
        Real.rpow_le_one (one_sub_norm_sq_pos hz).le (one_sub_norm_sq_le_one z) hα
      have hzpow : ‖z‖ ^ (n - 1) ≤ 1 :=
        pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      calc (1 - ‖z‖ ^ 2) ^ α * ((n : ℝ) * ‖z‖ ^ (n - 1))
          ≤ 1 * ((n : ℝ) * 1) :=
            mul_le_mul hr (mul_le_mul_of_nonneg_left hzpow (Nat.cast_nonneg n))
              (by positivity) zero_le_one
        _ = n := by ring⟩

/-- Definitional unfolding of `HarmonicBlochSpace.monomial`. -/
lemma monomial_def {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (z : ℂ) :
    monomial hα n z = by classical exact if z ∈ ball (0 : ℂ) 1 then z ^ n else 0 :=
  rfl

/-- Evaluation of `HarmonicBlochSpace.monomial` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma monomial_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial hα n z = z ^ n :=
  mkOfHarmonicOnNhd_of_mem α _ _ _ hz

/-- The antiholomorphic monomial `z ↦ (star z) ^ n` in `HarmonicBlochSpace α` for `0 ≤ α`. -/
noncomputable def conjMonomial {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : HarmonicBlochSpace α :=
  conjMap α (monomial hα n)

/-- Definitional unfolding of `HarmonicBlochSpace.conjMonomial`. -/
lemma conjMonomial_def {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (z : ℂ) :
    conjMonomial hα n z = star (monomial hα n z) :=
  rfl

/-- Evaluation of `HarmonicBlochSpace.conjMonomial` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma conjMonomial_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjMonomial hα n z = (star z) ^ n := by
  rw [conjMonomial_def, monomial_apply_of_mem hα n hz, star_pow]

/-- The symmetric harmonic monomial `z ↦ z ^ n + (star z) ^ n` in `HarmonicBlochSpace α` for
`0 ≤ α`. -/
noncomputable def symmMonomial {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : HarmonicBlochSpace α :=
  monomial hα n + conjMonomial hα n

/-- Definitional unfolding of `HarmonicBlochSpace.symmMonomial`. -/
lemma symmMonomial_def {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    symmMonomial hα n = monomial hα n + conjMonomial hα n :=
  rfl

/-- Evaluation of `HarmonicBlochSpace.symmMonomial` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma symmMonomial_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    symmMonomial hα n z = z ^ n + (star z) ^ n := by
  rw [symmMonomial_def, add_apply, monomial_apply_of_mem hα n hz,
    conjMonomial_apply_of_mem hα n hz]

/-- Holomorphic Wirtinger derivative of `monomial hα n` inside `Metric.ball (0 : ℂ) 1`. -/
lemma planarWirtingerDeriv_monomial_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (monomial hα n) z = (n : ℂ) * z ^ (n - 1) := by
  rw [(eventuallyEq_on_ball (fun _ hw ↦ monomial_apply_of_mem hα n hw) hz).planarWirtingerDeriv,
    planarWirtingerDeriv_pow]

/-- Antiholomorphic Wirtinger derivative of `monomial hα n` inside `Metric.ball (0 : ℂ) 1`. -/
lemma planarWirtingerDerivBar_monomial_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (monomial hα n) z = 0 := by
  rw [(eventuallyEq_on_ball (fun _ hw ↦ monomial_apply_of_mem hα n hw) hz).planarWirtingerDerivBar,
    planarWirtingerDerivBar_pow]

/-- Holomorphic Wirtinger derivative of `conjMonomial hα n` inside `Metric.ball (0 : ℂ) 1`. -/
lemma planarWirtingerDeriv_conjMonomial_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (conjMonomial hα n) z = 0 := by
  rw [show (conjMonomial hα n : ℂ → ℂ) = fun w ↦ star (monomial hα n w) from
      funext fun _ ↦ conjMap_apply _ _ _,
    planarWirtingerDeriv_star, planarWirtingerDerivBar_monomial_of_mem hα n hz, star_zero]

/-- Antiholomorphic Wirtinger derivative of `conjMonomial hα n` inside `Metric.ball (0 : ℂ) 1`. -/
lemma planarWirtingerDerivBar_conjMonomial_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (conjMonomial hα n) z = (n : ℂ) * (star z) ^ (n - 1) := by
  rw [show (conjMonomial hα n : ℂ → ℂ) = fun w ↦ star (monomial hα n w) from
      funext fun _ ↦ conjMap_apply _ _ _,
    planarWirtingerDerivBar_star, planarWirtingerDeriv_monomial_of_mem hα n hz,
    star_mul', star_natCast, star_pow]

/-- Holomorphic Wirtinger derivative of `symmMonomial hα n` inside `Metric.ball (0 : ℂ) 1`. -/
lemma planarWirtingerDeriv_symmMonomial_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (symmMonomial hα n) z = (n : ℂ) * z ^ (n - 1) := by
  rw [symmMonomial_def, show (⇑(monomial hα n + conjMonomial hα n)) =
      fun w ↦ monomial hα n w + conjMonomial hα n w from rfl,
    planarWirtingerDeriv_add ((monomial hα n).differentiableAt_real hz)
      ((conjMonomial hα n).differentiableAt_real hz),
    planarWirtingerDeriv_monomial_of_mem hα n hz,
    planarWirtingerDeriv_conjMonomial_of_mem hα n hz, add_zero]

/-- Antiholomorphic Wirtinger derivative of `symmMonomial hα n` inside `Metric.ball (0 : ℂ) 1`. -/
lemma planarWirtingerDerivBar_symmMonomial_of_mem {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (symmMonomial hα n) z = (n : ℂ) * (star z) ^ (n - 1) := by
  rw [symmMonomial_def, show (⇑(monomial hα n + conjMonomial hα n)) =
      fun w ↦ monomial hα n w + conjMonomial hα n w from rfl,
    planarWirtingerDerivBar_add ((monomial hα n).differentiableAt_real hz)
      ((conjMonomial hα n).differentiableAt_real hz),
    planarWirtingerDerivBar_monomial_of_mem hα n hz,
    planarWirtingerDerivBar_conjMonomial_of_mem hα n hz, zero_add]

@[simp]
lemma seminorm_monomial_zero {α : ℝ} (hα : 0 ≤ α) : (monomial hα 0).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_monomial_of_mem hα 0 hz,
      planarWirtingerDerivBar_monomial_of_mem hα 0 hz]
    simp) (seminorm_nonneg _)

@[simp]
lemma norm_monomial_zero {α : ℝ} (hα : 0 ≤ α) : ‖monomial hα 0‖ = 1 := by
  rw [norm_eq_norm_zero_add_seminorm, monomial_apply_of_mem hα 0 (mem_ball_self one_pos),
    pow_zero, norm_one, seminorm_monomial_zero, add_zero]

@[simp]
lemma seminorm_monomial_one {α : ℝ} (hα : 0 ≤ α) : (monomial hα 1).seminorm = 1 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_monomial_of_mem hα 1 hz,
      planarWirtingerDerivBar_monomial_of_mem hα 1 hz]
    simp only [Nat.cast_one, tsub_self, pow_zero, mul_one, norm_one, norm_zero, add_zero]
    exact Real.rpow_le_one (one_sub_norm_sq_pos hz).le (one_sub_norm_sq_le_one z) hα)
    (by
      have h0 := (monomial hα 1).harmonicBlochWeight_le_seminorm (mem_ball_self one_pos)
      rw [harmonicBlochWeight_apply, planarWirtingerDeriv_monomial_of_mem hα 1
        (mem_ball_self one_pos), planarWirtingerDerivBar_monomial_of_mem hα 1
        (mem_ball_self one_pos)] at h0
      simpa using h0)

@[simp]
lemma norm_monomial_one {α : ℝ} (hα : 0 ≤ α) : ‖monomial hα 1‖ = 1 := by
  rw [norm_eq_norm_zero_add_seminorm, monomial_apply_of_mem hα 1 (mem_ball_self one_pos),
    pow_one, norm_zero, seminorm_monomial_one, zero_add]

@[simp]
lemma seminorm_conjMonomial_zero {α : ℝ} (hα : 0 ≤ α) : (conjMonomial hα 0).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_conjMonomial_of_mem hα 0 hz,
      planarWirtingerDerivBar_conjMonomial_of_mem hα 0 hz]
    simp) (seminorm_nonneg _)

@[simp]
lemma norm_conjMonomial_zero {α : ℝ} (hα : 0 ≤ α) : ‖conjMonomial hα 0‖ = 1 := by
  rw [conjMonomial, norm_conjMap, norm_monomial_zero]

@[simp]
lemma seminorm_conjMonomial_one {α : ℝ} (hα : 0 ≤ α) : (conjMonomial hα 1).seminorm = 1 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_conjMonomial_of_mem hα 1 hz,
      planarWirtingerDerivBar_conjMonomial_of_mem hα 1 hz]
    simp only [norm_zero, Nat.cast_one, tsub_self, pow_zero, mul_one, norm_one, zero_add]
    exact Real.rpow_le_one (one_sub_norm_sq_pos hz).le (one_sub_norm_sq_le_one z) hα)
    (by
      have h0 := (conjMonomial hα 1).harmonicBlochWeight_le_seminorm (mem_ball_self one_pos)
      rw [harmonicBlochWeight_apply, planarWirtingerDeriv_conjMonomial_of_mem hα 1
        (mem_ball_self one_pos), planarWirtingerDerivBar_conjMonomial_of_mem hα 1
        (mem_ball_self one_pos)] at h0
      simpa using h0)

@[simp]
lemma norm_conjMonomial_one {α : ℝ} (hα : 0 ≤ α) : ‖conjMonomial hα 1‖ = 1 := by
  rw [conjMonomial, norm_conjMap, norm_monomial_one]

@[simp]
lemma seminorm_symmMonomial_zero {α : ℝ} (hα : 0 ≤ α) : (symmMonomial hα 0).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_symmMonomial_of_mem hα 0 hz,
      planarWirtingerDerivBar_symmMonomial_of_mem hα 0 hz]
    simp) (seminorm_nonneg _)

@[simp]
lemma norm_symmMonomial_zero {α : ℝ} (hα : 0 ≤ α) : ‖symmMonomial hα 0‖ = 2 := by
  rw [norm_eq_norm_zero_add_seminorm, symmMonomial_apply_of_mem hα 0 (mem_ball_self one_pos),
    pow_zero, star_zero, pow_zero, seminorm_symmMonomial_zero, add_zero]
  norm_num

@[simp]
lemma seminorm_symmMonomial_one {α : ℝ} (hα : 0 ≤ α) : (symmMonomial hα 1).seminorm = 2 :=
  le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_symmMonomial_of_mem hα 1 hz,
      planarWirtingerDerivBar_symmMonomial_of_mem hα 1 hz]
    simp only [Nat.cast_one, tsub_self, pow_zero, mul_one, norm_one]
    have hle := Real.rpow_le_one (one_sub_norm_sq_pos hz).le (one_sub_norm_sq_le_one z) hα
    linarith)
    (by
      have h0 := (symmMonomial hα 1).harmonicBlochWeight_le_seminorm (mem_ball_self one_pos)
      rw [harmonicBlochWeight_apply, planarWirtingerDeriv_symmMonomial_of_mem hα 1
        (mem_ball_self one_pos), planarWirtingerDerivBar_symmMonomial_of_mem hα 1
        (mem_ball_self one_pos)] at h0
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h0)

@[simp]
lemma norm_symmMonomial_one {α : ℝ} (hα : 0 ≤ α) : ‖symmMonomial hα 1‖ = 2 := by
  rw [norm_eq_norm_zero_add_seminorm, symmMonomial_apply_of_mem hα 1 (mem_ball_self one_pos),
    pow_one, star_zero, pow_one, add_zero, norm_zero, seminorm_symmMonomial_one, zero_add]

private lemma harmonicOnNhd_ofDiskBloch (f : DiskBlochSpace) :
    HarmonicOnNhd f (ball (0 : ℂ) 1) :=
  fun z hz ↦ AnalyticAt.harmonicAt (f.analyticOnNhd z hz)

private lemma satisfiesBound_ofDiskBloch (f : DiskBlochSpace) :
    SatisfiesHarmonicBlochBound 1 f := by
  rcases f.satisfiesBlochBound with ⟨C, hC⟩
  refine ⟨C, fun z hz ↦ ?_⟩
  have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_of_differentiableAt hdf,
    planarWirtingerDerivBar_of_differentiableAt hdf, norm_zero, add_zero, Real.rpow_one]
  exact hC z hz

/-- Isometric `ℂ`-linear embedding of the analytic Bloch space `Complex.DiskBlochSpace` into
`HarmonicBlochSpace 1`. -/
noncomputable def ofDiskBlochSpace : DiskBlochSpace →ₗᵢ[ℂ] HarmonicBlochSpace 1 where
  toFun f := ⟨f, by exact harmonicOnNhd_ofDiskBloch f,
    fun _ hz ↦ f.apply_eq_zero_of_notMem hz, by exact satisfiesBound_ofDiskBloch f⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    change ‖f 0‖ + (⟨f, harmonicOnNhd_ofDiskBloch f, fun _ hz ↦ f.apply_eq_zero_of_notMem hz,
      satisfiesBound_ofDiskBloch f⟩ : HarmonicBlochSpace 1).seminorm = ‖f 0‖ + f.seminorm
    congr 1
    simp only [seminorm_def, DiskBlochSpace.seminorm_def]
    congr 1
    ext z
    have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds z.property)
    change harmonicBlochWeight 1 f z.val = (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z.val‖
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_of_differentiableAt hdf,
      planarWirtingerDerivBar_of_differentiableAt hdf, norm_zero, add_zero, Real.rpow_one]

/-- Pointwise evaluation of `HarmonicBlochSpace.ofDiskBlochSpace`. -/
@[simp, grind =]
lemma ofDiskBlochSpace_apply (f : DiskBlochSpace) (z : ℂ) : ofDiskBlochSpace f z = f z :=
  rfl

/-- The little harmonic $\alpha$-Bloch submodule
$\mathcal{HB}_0(\alpha) \subseteq \mathcal{HB}(\alpha)$. -/
noncomputable def littleHarmonicBlochSubmodule (α : ℝ) : Submodule ℂ (HarmonicBlochSpace α) where
  carrier := {f : HarmonicBlochSpace α | SatisfiesLittleHarmonicBlochBound α f}
  zero_mem' := by
    rw [mem_ofPred_eq, satisfiesLittleHarmonicBlochBound_iff_forall_lt]
    intro ε hε
    refine ⟨0, ⟨le_rfl, one_pos⟩, fun z _ _ ↦ ?_⟩
    change harmonicBlochWeight α (0 : ℂ → ℂ) z < ε
    simpa using hε
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, satisfiesLittleHarmonicBlochBound_iff_forall_lt] at hf hg ⊢
    intro ε hε
    rcases hf (ε / 2) (half_pos hε) with ⟨r₁, hr₁, hb₁⟩
    rcases hg (ε / 2) (half_pos hε) with ⟨r₂, hr₂, hb₂⟩
    refine ⟨max r₁ r₂, ⟨le_max_of_le_left hr₁.1, max_lt hr₁.2 hr₂.2⟩, fun z hz hrz ↦ ?_⟩
    have htri := harmonicBlochWeight_add_le α hz (f.differentiableAt_real hz)
      (g.differentiableAt_real hz)
    have h1 := hb₁ z hz ((le_max_left r₁ r₂).trans hrz)
    have h2 := hb₂ z hz ((le_max_right r₁ r₂).trans hrz)
    exact htri.trans_lt (by linarith)
  smul_mem' c {f} hf := by
    rw [mem_ofPred_eq, satisfiesLittleHarmonicBlochBound_iff_forall_lt] at hf ⊢
    intro ε hε
    by_cases hc : c = 0
    · refine ⟨0, ⟨le_rfl, one_pos⟩, fun z _ _ ↦ ?_⟩
      change harmonicBlochWeight α (fun w ↦ c * f w) z < ε
      simpa [hc] using hε
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rcases hf (ε / ‖c‖) (div_pos hε hcpos) with ⟨r, hr, hb⟩
    refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
    change harmonicBlochWeight α (fun w ↦ c * f w) z < ε
    rw [harmonicBlochWeight_const_mul]
    exact (mul_lt_mul_of_pos_left (hb z hz hrz) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')

/-- Membership characterization for `HarmonicBlochSpace.littleHarmonicBlochSubmodule`. -/
@[simp, grind =]
lemma mem_littleHarmonicBlochSubmodule_iff {α : ℝ} {f : HarmonicBlochSpace α} :
    f ∈ littleHarmonicBlochSubmodule α ↔ SatisfiesLittleHarmonicBlochBound α f :=
  Iff.rfl

/-- The little harmonic $\alpha$-Bloch subspace is norm-closed in `HarmonicBlochSpace α`. -/
theorem isClosed_littleHarmonicBlochSubmodule (α : ℝ) :
    IsClosed (littleHarmonicBlochSubmodule α : Set (HarmonicBlochSpace α)) := by
  refine closure_subset_iff_isClosed.mp fun f hf ↦ ?_
  rw [SetLike.mem_coe, mem_littleHarmonicBlochSubmodule_iff,
    satisfiesLittleHarmonicBlochBound_iff_forall_lt]
  intro ε hε
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  rw [SetLike.mem_coe, mem_littleHarmonicBlochSubmodule_iff,
    satisfiesLittleHarmonicBlochBound_iff_forall_lt] at hg_mem
  rcases hg_mem (ε / 2) (half_pos hε) with ⟨r, hr, hg_bd⟩
  refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
  have hf_eq : (fun w ↦ (f - g) w + g w) = f := funext fun w ↦ by simp
  have htri : harmonicBlochWeight α f z ≤
      harmonicBlochWeight α (f - g) z + harmonicBlochWeight α g z := by
    have h := harmonicBlochWeight_add_le α hz ((f - g).differentiableAt_real hz)
      (g.differentiableAt_real hz)
    rwa [hf_eq] at h
  have hdiff : harmonicBlochWeight α (f - g) z < ε / 2 :=
    ((f - g).harmonicBlochWeight_le_norm hz).trans_lt (by simpa [dist_eq_norm] using hfg)
  linarith [hg_bd z hz hrz]

/-- The little harmonic $\alpha$-Bloch Banach space $\mathcal{HB}_0(\alpha)$. -/
abbrev LittleHarmonicBlochSpace (α : ℝ) :=
  ↥(littleHarmonicBlochSubmodule α)

/-- Sharp non-Bloch witness: `z ↦ (1 - z)⁻¹` fails `SatisfiesHarmonicBlochBound α` for all
`α < 2`. -/
theorem not_satisfiesHarmonicBlochBound_inv_one_sub_of_lt_two {α : ℝ} (hα : α < 2) :
    ¬ SatisfiesHarmonicBlochBound α (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rintro ⟨C, hC⟩
  have hδ : 0 < 2 - α := sub_pos.mpr hα
  have hone : 1 < (2 : ℝ) ^ (2 - α) := Real.one_lt_rpow one_lt_two hδ
  set c₀ : ℝ := min (1 : ℝ) ((2 : ℝ) ^ α)
  have hc₀ : 0 < c₀ := lt_min one_pos (Real.rpow_pos_of_pos zero_lt_two α)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((max C 0 + 1) / c₀) hone
  set n : ℕ := max k 1
  have hn1 : 1 ≤ n := le_max_right k 1
  have hn_lt : (max C 0 + 1) / c₀ < ((2 : ℝ) ^ (2 - α)) ^ n :=
    hk.trans_le (pow_le_pow_right₀ hone.le (le_max_left k 1))
  set r : ℝ := 1 - ((2 : ℝ)⁻¹) ^ n
  have hr_half : 1 / 2 ≤ r := by
    have hpow_le : ((2 : ℝ)⁻¹) ^ n ≤ 2⁻¹ := by
      simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hn1
    dsimp only [r]
    linarith
  have hr_nn : 0 ≤ r := by linarith
  have h1mr_pos : 0 < 1 - r := by
    have : 0 < ((2 : ℝ)⁻¹) ^ n := by positivity
    dsimp only [r]
    linarith
  have hr_lt1 : r < 1 := by linarith
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_nn]
    exact hr_lt1
  have h1mr_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact h1mr_pos.ne'
  have hd : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) (((1 - (r : ℂ)) ^ 2)⁻¹) (r : ℂ) := by
    simpa [neg_div, neg_neg, one_div] using ((hasDerivAt_id (r : ℂ)).const_sub 1).fun_inv h1mr_ne
  have hle := hC (r : ℂ) hr_mem
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_of_hasDerivAt hd,
    planarWirtingerDerivBar_of_hasDerivAt hd, norm_zero, add_zero, Complex.norm_of_nonneg hr_nn,
    norm_inv, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg h1mr_pos.le] at hle
  have hc₀_le : c₀ ≤ (1 + r) ^ α := by
    rcases le_or_gt 0 α with hα0 | hα0
    · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith) hα0)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        hα0.le)
  have hpow_eq : (1 - r) ^ α * ((1 - r) ^ 2)⁻¹ = ((2 : ℝ) ^ (2 - α)) ^ n := by
    have h1mr_eq : 1 - r = ((2 : ℝ) ^ n)⁻¹ := by
      dsimp only [r]
      rw [inv_pow]
      ring
    rw [← Real.rpow_natCast (1 - r) 2, ← Real.rpow_neg h1mr_pos.le, ← Real.rpow_add h1mr_pos,
      show α + -(2 : ℕ) = -(2 - α) by push_cast; ring, h1mr_eq, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) (2 - α), Real.rpow_mul zero_le_two,
      Real.rpow_natCast]
  have hwt_eq : (1 - r ^ 2) ^ α * ((1 - r) ^ 2)⁻¹ = (1 + r) ^ α * ((2 : ℝ) ^ (2 - α)) ^ n := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring,
      Real.mul_rpow (by linarith) h1mr_pos.le, mul_assoc, hpow_eq]
  rw [hwt_eq] at hle
  have hbig : max C 0 + 1 < (1 + r) ^ α * ((2 : ℝ) ^ (2 - α)) ^ n := by
    have hmul : c₀ * ((max C 0 + 1) / c₀) < (1 + r) ^ α * ((2 : ℝ) ^ (2 - α)) ^ n := by
      have h1 : c₀ * ((max C 0 + 1) / c₀) < c₀ * ((2 : ℝ) ^ (2 - α)) ^ n :=
        mul_lt_mul_of_pos_left hn_lt hc₀
      have h2 : c₀ * ((2 : ℝ) ^ (2 - α)) ^ n ≤ (1 + r) ^ α * ((2 : ℝ) ^ (2 - α)) ^ n :=
        mul_le_mul_of_nonneg_right hc₀_le (by positivity)
      exact h1.trans_le h2
    rwa [mul_div_cancel₀ _ hc₀.ne'] at hmul
  linarith [le_max_left C 0]

/-- Non-Bloch witness: `z ↦ (1 - z)⁻¹` fails `SatisfiesHarmonicBlochBound α` for `α ≤ 1`. -/
theorem not_satisfiesHarmonicBlochBound_inv_one_sub {α : ℝ} (hα : α ≤ 1) :
    ¬ SatisfiesHarmonicBlochBound α (fun z : ℂ ↦ (1 - z)⁻¹) :=
  not_satisfiesHarmonicBlochBound_inv_one_sub_of_lt_two (by linarith)

end ConstructionsAndExamples

end HarmonicBlochSpace

end Complex
