module

public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import PaperLib.Geometry.SubRiemannian.KoranyiGauge
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Topology.MetricSpace.Holder

import PaperLib.Geometry.Metric.HopfRinow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Contact.Pullback

/-!
# The Sub-Riemannian Heisenberg Metric on `Nil`, Ball–Box Equivalence, and Dimension 4

Sub-Riemannian Carnot–Carathéodory geometry of Thurston's model geometry `TauCeti.Nil`
(`Nil.toHeisenberg : Nil ≃* HeisenbergGroup ℝ`): the rank-two contact distribution
`Nil.horizontalDistribution = ker(dz - x dy)`, parabolic Carnot dilations `Nil.dilation`, global
Chow–Rashevskii connectivity, two-sided Ball–Box / Korányi comparison `d_K / 3 ≤ d_CC ≤ 6 d_K`,
square-root vertical scaling, local `1/2`-Hölder versus non-Lipschitz regularity, and the complete,
doubling, proper, geodesic metric space `Nil.WithSubRiemannianMetric` of Assouad dimension `4` with
Pansu–Semmes bi-Lipschitz non-embeddability into `ℝ^d` (`d ≤ 3`).

## Main declarations

- `TauCeti.Nil.horizontalDistribution`, `TauCeti.Nil.isContactDistribution_horizontalDistribution`,
  `TauCeti.Nil.not_isInvolutiveDistribution_horizontalDistribution`, `TauCeti.Nil.dilation`,
  `TauCeti.Nil.subRiemannianEDist`, `TauCeti.Nil.subRiemannianEDist_mul_left`,
  `TauCeti.Nil.subRiemannianEDist_dilation`: contact structure, Carnot dilations, and invariance.
- `TauCeti.Nil.subRiemannianEDist_one_mk_le`, `TauCeti.Nil.subRiemannianEDist_ne_top`,
  `TauCeti.Nil.subRiemannianEDist_le_six_mul_koranyiNorm`,
  `TauCeti.Nil.koranyiNorm_div_three_le_subRiemannianEDist`,
  `TauCeti.Nil.holderOnWith_closedBall_toSubRiemannian`,
  `TauCeti.Nil.not_locallyLipschitz_subRiemannianEDist`: Ball–Box bounds and Hölder regularity.
- `TauCeti.Nil.WithSubRiemannianMetric`, `TauCeti.Nil.toWithKoranyi`,
  `TauCeti.Nil.biLipschitzWith_toWithKoranyi`, `TauCeti.Nil.WithSubRiemannianMetric.homeomorphProd`,
  `TauCeti.Nil.instIsGeodesicSpaceWithSubRiemannianMetric`,
  `TauCeti.Nil.assouadDim_univ_withSubRiemannianMetric`,
  `TauCeti.Nil.not_exists_biLipschitzWith_withSubRiemannianMetric_euclideanSpace`: geodesicity,
  Assouad dimension `4`, and Pansu–Semmes non-embeddability into `ℝ^d` (`d ≤ 3`).
-/
public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace TauCeti.Nil

section HorizontalContactDistribution
/-- Horizontal contact distribution `ker(dz - x dy)` on `TauCeti.Nil` (`v₃ = p.x * v₂`). -/
@[expose] def horizontalDistribution (p : Nil) : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  Submodule.comap (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).toLinearMap
    (standardContactDistribution ℝ (toProd p))

/-- Definitional unfolding of `TauCeti.Nil.horizontalDistribution`. -/
lemma horizontalDistribution_def (p : Nil) :
    horizontalDistribution p =
      Submodule.comap (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p).toLinearMap
        (standardContactDistribution ℝ (toProd p)) := rfl

/-- Coordinate characterization `v₃ = p.x * v₂` of membership in `Nil.horizontalDistribution p`. -/
@[simp, grind =] lemma mem_horizontalDistribution_iff {p : Nil}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p} :
    v ∈ horizontalDistribution p ↔
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 =
        p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 := by
  rw [horizontalDistribution_def, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    mem_standardContactDistribution, fst_toProd]
  rfl

/-- On `Nil.horizontalDistribution p`, the Riemannian norm squared reduces to `v₁ ^ 2 + v₂ ^ 2`. -/
theorem norm_sq_of_mem_horizontalDistribution {p : Nil}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p} (hv : v ∈ horizontalDistribution p) :
    ‖v‖ ^ 2 = (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 ^ 2 +
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, mem_horizontalDistribution_iff.mp hv]; ring

/-- Norm formula `‖v‖ = √(v₁ ^ 2 + v₂ ^ 2)` for horizontal tangent vectors on `Nil`. -/
theorem norm_of_mem_horizontalDistribution {p : Nil}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p} (hv : v ∈ horizontalDistribution p) :
    ‖v‖ = √((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 ^ 2 +
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_of_mem_horizontalDistribution hv]

/-- `Nil.horizontalDistribution` is a contact distribution of every regularity class `C^n`. -/
theorem isContactDistribution_horizontalDistribution {n : ℕ∞ω} [ENat.LEInfty n] :
    IsContactDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) n horizontalDistribution := by
  have hker : (SmoothForm.mpullback toProdDiffeomorph toProdDiffeomorph.contMDiff
      standardContactForm).kerDistribution = horizontalDistribution := by
    ext p v
    rw [SmoothForm.mem_kerDistribution, SmoothForm.mpullback_apply, coe_toProdDiffeomorph,
      mem_horizontalDistribution_iff]
    have hv : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd p (![v] i)) =
        ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd p v] := by ext i; fin_cases i; rfl
    rw [hv, standardContactForm_apply, mfderiv_toProd_apply, fst_toProd, sub_eq_zero]
  exact hker ▸ ((Diffeomorph.isContactForm_mpullback_iff toProdDiffeomorph
    standardContactForm).2 isContactForm_standardContactForm).isContactDistribution_kerDistribution

/-- `Nil.horizontalDistribution` has rank `2` at every point `p : Nil`. -/
@[simp] theorem finrank_horizontalDistribution (p : Nil) :
    Module.finrank ℝ (horizontalDistribution p) = 2 := by
  have h := (isContactDistribution_horizontalDistribution (n := ∞)).finrank_add_one p
  have hE : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  omega

/-- `Nil.horizontalDistribution` is bracket-generating and not involutive. -/
theorem not_isInvolutiveDistribution_horizontalDistribution :
    ¬ IsInvolutiveDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution :=
  (isContactDistribution_horizontalDistribution (n := ∞)).not_isInvolutiveDistribution (by simp)
end HorizontalContactDistribution

section DilationAndInvariance
/-- Parabolic Carnot dilation `δ_r : Nil →* Nil` transported from
`TauCeti.HeisenbergGroup.dilation` along `Nil.toHeisenberg`, sending `(x, y, z)` to
`(r x, r y, r ^ 2 z)`. -/
@[expose] def dilation (r : ℝ) : Nil →* Nil :=
  (toHeisenberg.symm.toMonoidHom.comp (HeisenbergGroup.dilation r)).comp
    toHeisenberg.toMonoidHom

/-- Definitional unfolding of `TauCeti.Nil.dilation`. -/
lemma dilation_def (r : ℝ) (p : Nil) : dilation r p = mk (r * p.x) (r * p.y) (r ^ 2 * p.z) := by
  ext <;> simp only [dilation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  · rw [← x_toHeisenberg (toHeisenberg.symm _), toHeisenberg.apply_symm_apply,
      HeisenbergGroup.dilation_x, x_toHeisenberg, x_mk]
  · rw [← y_toHeisenberg (toHeisenberg.symm _), toHeisenberg.apply_symm_apply,
      HeisenbergGroup.dilation_y, y_toHeisenberg, y_mk]
  · rw [← z_toHeisenberg (toHeisenberg.symm _), toHeisenberg.apply_symm_apply,
      HeisenbergGroup.dilation_z, z_toHeisenberg, z_mk]

/-- First coordinate of `Nil.dilation r p`. -/
@[simp, grind =] lemma x_dilation (r : ℝ) (p : Nil) : (dilation r p).x = r * p.x := by
  rw [dilation_def, x_mk]

/-- Second coordinate of `Nil.dilation r p`. -/
@[simp, grind =] lemma y_dilation (r : ℝ) (p : Nil) : (dilation r p).y = r * p.y := by
  rw [dilation_def, y_mk]

/-- Third coordinate of `Nil.dilation r p`. -/
@[simp, grind =] lemma z_dilation (r : ℝ) (p : Nil) : (dilation r p).z = r ^ 2 * p.z := by
  rw [dilation_def, z_mk]

/-- Dilation by `1` is the identity endomorphism of `Nil`. -/
@[simp] lemma dilation_one : dilation 1 = MonoidHom.id Nil := by ext <;> simp

/-- Carnot dilations compose multiplicatively: `dilation (r * s) = (dilation r).comp (dilation s)`.
-/
lemma dilation_mul (r s : ℝ) : dilation (r * s) = (dilation r).comp (dilation s) := by
  ext <;> simp <;> ring

/-- Iterated Carnot dilation `dilation r (dilation s p) = dilation (r * s) p`. -/
@[simp] lemma dilation_dilation (r s : ℝ) (p : Nil) :
    dilation r (dilation s p) = dilation (r * s) p := by rw [dilation_mul, MonoidHom.comp_apply]

/-- Dilation by `0` sends every element of `Nil` to `1`. -/
@[simp] lemma dilation_zero (p : Nil) : dilation 0 p = 1 := by ext <;> simp

/-- `Nil.toHeisenberg` intertwines `Nil.dilation r` with `HeisenbergGroup.dilation r`. -/
@[simp] theorem toHeisenberg_dilation (r : ℝ) (p : Nil) :
    toHeisenberg (dilation r p) = HeisenbergGroup.dilation r (toHeisenberg p) :=
  toHeisenberg.apply_symm_apply _

private def xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def linearPart (p : Nil) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  xL.prod (yL.prod (zL + p.x • yL))

private def dilationLinear (r : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (r • xL).prod ((r • yL).prod ((r ^ 2) • zL))

private lemma coe_dilation (r : ℝ) : ⇑(dilation r) = toProd.symm ∘ dilationLinear r ∘ toProd := by
  funext p; ext <;> simp [dilationLinear, xL, yL, zL]

/-- Every Carnot dilation `Nil.dilation r` is `C^n` smooth (`n : ℕ∞ω`). -/
theorem contMDiff_dilation {n : ℕ∞ω} (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) n (dilation r) := by
  rw [coe_dilation]
  exact contMDiff_toProd_symm.comp ((dilationLinear r).contDiff.contMDiff.comp contMDiff_toProd)

private lemma tangentSpaceCastModel_mfderiv_dilation (r : ℝ) (q : Nil)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (dilation r q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (dilation r) q v) =
      dilationLinear r (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q v) := by
  rw [← fderiv_toProd_conj_apply (dilation r) q v]
  have hfun : (toProd ∘ dilation r ∘ toProd.symm) = dilationLinear r := by
    funext s
    ext <;> simp [dilationLinear, xL, yL, zL, fst_toProd, fst_snd_toProd, snd_snd_toProd]
  rw [hfun, (dilationLinear r).hasFDerivAt.fderiv]

private lemma tangentSpaceCastModel_mfderiv_mul_left (p q : Nil)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (p * q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q v) =
      linearPart p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q v) := by
  rw [← fderiv_toProd_conj_apply (p * ·) q v]
  have hf : HasFDerivAt (toProd ∘ (p * ·) ∘ toProd.symm) (linearPart p) (toProd q) := by
    have hfun : (toProd ∘ (p * ·) ∘ toProd.symm) =
        fun r ↦ (p.x, p.y, p.z) + linearPart p r := by
      funext r
      ext <;> simp [linearPart, xL, yL, zL, x_mul, y_mul, z_mul,
        fst_toProd, fst_snd_toProd, snd_snd_toProd]; ring
    rw [hfun]
    exact (linearPart p).hasFDerivAt.const_add (p.x, p.y, p.z)
  rw [hf.fderiv]

/-- Left translations preserve `Nil.horizontalDistribution`. -/
theorem mfderiv_mul_left_mem_horizontalDistribution (p q : Nil)
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q} (hv : v ∈ horizontalDistribution q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q v ∈ horizontalDistribution (p * q) := by
  rw [mem_horizontalDistribution_iff, tangentSpaceCastModel_mfderiv_mul_left]
  simp only [linearPart, xL, yL, zL, x_mul, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    Function.comp_apply, smul_eq_mul]
  rw [mem_horizontalDistribution_iff.mp hv]; ring

private lemma norm_mfderiv_mul_left (p q : Nil) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    ‖mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (p * ·) q v‖ = ‖v‖ := by
  have hcongr : ∀ (f g : Nil → Nil), f = g →
      ‖mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f q v‖ =
        ‖mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g q v‖ := by
    rintro f _ rfl; rfl
  rw [hcongr (p * ·) (toIsom p) (funext fun r ↦ (toIsom_apply p r).symm)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact (toIsom p).inner_mfderiv q v v

/-- Carnot dilations preserve `Nil.horizontalDistribution`. -/
theorem mfderiv_dilation_mem_horizontalDistribution (r : ℝ) (q : Nil)
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q} (hv : v ∈ horizontalDistribution q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (dilation r) q v ∈
      horizontalDistribution (dilation r q) := by
  rw [mem_horizontalDistribution_iff, tangentSpaceCastModel_mfderiv_dilation]
  simp only [dilationLinear, xL, yL, zL, x_dilation, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    Function.comp_apply, smul_eq_mul]
  rw [mem_horizontalDistribution_iff.mp hv]; ring

private lemma norm_mfderiv_dilation_of_mem_horizontalDistribution (r : ℝ) (q : Nil)
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q} (hv : v ∈ horizontalDistribution q) :
    ‖mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (dilation r) q v‖ = |r| * ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [norm_sq_of_mem_horizontalDistribution (mfderiv_dilation_mem_horizontalDistribution r q hv),
      tangentSpaceCastModel_mfderiv_dilation, mul_pow, sq_abs,
      norm_sq_of_mem_horizontalDistribution hv]
    simp only [dilationLinear, xL, yL, zL, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
      Function.comp_apply, smul_eq_mul]
    ring

/-- The sub-Riemannian Carnot–Carathéodory extended distance on `TauCeti.Nil`. -/
@[expose] def subRiemannianEDist (p q : Nil) : ℝ≥0∞ :=
  Manifold.carnotCaratheodoryEDist 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution p q

/-- Definitional unfolding of `TauCeti.Nil.subRiemannianEDist`. -/
lemma subRiemannianEDist_def (p q : Nil) :
    subRiemannianEDist p q =
      Manifold.carnotCaratheodoryEDist 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution p q := rfl

/-- Vanishing of `Nil.subRiemannianEDist` on the diagonal. -/
@[simp] lemma subRiemannianEDist_self (p : Nil) : subRiemannianEDist p p = 0 :=
  Manifold.carnotCaratheodoryEDist_self p

/-- Symmetry of `Nil.subRiemannianEDist`. -/
lemma subRiemannianEDist_comm (p q : Nil) : subRiemannianEDist p q = subRiemannianEDist q p :=
  Manifold.carnotCaratheodoryEDist_comm p q

/-- Triangle inequality for `Nil.subRiemannianEDist`. -/
lemma subRiemannianEDist_triangle (p q r : Nil) :
    subRiemannianEDist p r ≤ subRiemannianEDist p q + subRiemannianEDist q r :=
  Manifold.carnotCaratheodoryEDist_triangle p q r

private lemma subRiemannianEDist_map_le {F : Nil → Nil} {c : ℝ≥0} (hc : 0 < c)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 F)
    (hhor : ∀ q, ∀ v ∈ horizontalDistribution q,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F q v ∈ horizontalDistribution (F q))
    (hnorm : ∀ q, ∀ v ∈ horizontalDistribution q,
      ‖mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F q v‖ ≤ (c : ℝ) * ‖v‖)
    (p q : Nil) :
    subRiemannianEDist (F p) (F q) ≤ (c : ℝ≥0∞) * subRiemannianEDist p q := by
  refine le_of_forall_gt fun b hb ↦ ?_
  have hc_pos : (0 : ℝ≥0∞) < c := ENNReal.coe_pos.mpr hc
  have hdiv : subRiemannianEDist p q < b / c :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hc_pos.ne') (Or.inl ENNReal.coe_ne_top)).mpr
      (by simpa [mul_comm] using hb)
  obtain ⟨η, h0, h1, hη, hηhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hdiv
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η := hη.mdifferentiable one_ne_zero
  have hFd : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) F := hF.mdifferentiable one_ne_zero
  have hcomp_hor :
      Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution (F ∘ η) :=
    Manifold.isHorizontalCurve_iff.mpr fun t ↦ by
      rw [mfderiv_comp t (hFd (η t)) (hηd t), ContinuousLinearMap.comp_apply]
      exact hhor (η t) _ (Manifold.isHorizontalCurve_iff.mp hηhor t)
  have hpath : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) (F ∘ η) 0 1 ≤
      (c : ℝ≥0∞) * Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [mfderiv_comp t (hFd (η t)) (hηd t), ContinuousLinearMap.comp_apply]
    have hn := hnorm (η t) _ (Manifold.isHorizontalCurve_iff.mp hηhor t)
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    simpa using hn
  have hle : subRiemannianEDist (F p) (F q) ≤
      Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) (F ∘ η) 0 1 :=
    Manifold.carnotCaratheodoryEDist_le_pathELength (hF.comp hη).contMDiffOn
      (hcomp_hor.isHorizontalCurveOn ((hF.comp hη).mdifferentiable one_ne_zero) (Icc 0 1))
      (by simp [h0]) (by simp [h1]) zero_le_one
  have hmul_lt :
      (c : ℝ≥0∞) * Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 < (c : ℝ≥0∞) * (b / c) :=
    mul_comm (c : ℝ≥0∞) _ ▸ mul_comm (c : ℝ≥0∞) (b / c) ▸
      ENNReal.mul_lt_mul_left hc_pos.ne' ENNReal.coe_ne_top hlen
  exact (hle.trans hpath).trans_lt (hmul_lt.trans_eq
    (ENNReal.mul_div_cancel hc_pos.ne' ENNReal.coe_ne_top))

/-- Left-translation invariance of `Nil.subRiemannianEDist`. -/
@[simp] theorem subRiemannianEDist_mul_left (p q q' : Nil) :
    subRiemannianEDist (p * q) (p * q') = subRiemannianEDist q q' := by
  have hle (a b b' : Nil) : subRiemannianEDist (a * b) (a * b') ≤ subRiemannianEDist b b' := by
    have hfun : (a * · : Nil → Nil) = toIsom a := funext fun r ↦ (toIsom_apply a r).symm
    have hca : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (a * ·) :=
      hfun ▸ (toIsom a).contMDiff.of_le (by simp)
    simpa using subRiemannianEDist_map_le (c := 1) zero_lt_one hca
      (fun x _ hv ↦ mfderiv_mul_left_mem_horizontalDistribution a x hv)
      (fun x v _ ↦ by simp [norm_mfderiv_mul_left]) b b'
  exact le_antisymm (hle p q q') (by simpa [inv_mul_cancel_left] using hle p⁻¹ (p * q) (p * q'))

/-- Reduction of `Nil.subRiemannianEDist p q` to distance from `1` to `p⁻¹ * q`. -/
theorem subRiemannianEDist_eq_one_inv_mul (p q : Nil) :
    subRiemannianEDist p q = subRiemannianEDist 1 (p⁻¹ * q) := by
  simpa [mul_inv_cancel_left] using (subRiemannianEDist_mul_left p⁻¹ p q).symm

/-- Carnot dilation homogeneity `d_CC(δ_r p, δ_r q) = |r| * d_CC(p, q)` for all `r : ℝ`. -/
theorem subRiemannianEDist_dilation (r : ℝ) (p q : Nil) :
    subRiemannianEDist (dilation r p) (dilation r q) =
      ENNReal.ofReal |r| * subRiemannianEDist p q := by
  have hle {s : ℝ} (hs : s ≠ 0) (a b : Nil) :
      subRiemannianEDist (dilation s a) (dilation s b) ≤
        ENNReal.ofReal |s| * subRiemannianEDist a b := by
    have hpos : (0 : ℝ≥0) < ⟨|s|, abs_nonneg s⟩ := by exact_mod_cast abs_pos.mpr hs
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg s)]
    exact subRiemannianEDist_map_le (c := ⟨|s|, abs_nonneg s⟩) hpos (contMDiff_dilation s)
      (fun x _ hv ↦ mfderiv_dilation_mem_horizontalDistribution s x hv)
      (fun x _ hv ↦ (norm_mfderiv_dilation_of_mem_horizontalDistribution s x hv).le) a b
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · refine le_antisymm (hle hr p q) ?_
    have hinv := hle (inv_ne_zero hr) (dilation r p) (dilation r q)
    rw [dilation_dilation, dilation_dilation, inv_mul_cancel₀ hr, dilation_one,
      MonoidHom.id_apply, MonoidHom.id_apply, abs_inv] at hinv
    have habs_pos : 0 < |r| := abs_pos.mpr hr
    calc ENNReal.ofReal |r| * subRiemannianEDist p q
        ≤ ENNReal.ofReal |r| * (ENNReal.ofReal |r|⁻¹ *
            subRiemannianEDist (dilation r p) (dilation r q)) :=
          mul_le_mul_of_nonneg_left hinv bot_le
      _ = (ENNReal.ofReal |r| * ENNReal.ofReal |r|⁻¹) *
            subRiemannianEDist (dilation r p) (dilation r q) := (mul_assoc _ _ _).symm
      _ = subRiemannianEDist (dilation r p) (dilation r q) := by
          rw [← ENNReal.ofReal_mul habs_pos.le, mul_inv_cancel₀ habs_pos.ne', ENNReal.ofReal_one,
            one_mul]
end DilationAndInvariance

section ChowRashevskiiAndBallBox
private lemma tangentSpaceCastModel_curveVelocity_toProd_symm_comp {g : ℝ → ℝ × ℝ × ℝ}
    {w : ℝ × ℝ × ℝ} {t : ℝ} (hg : HasDerivAt g w t) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm (g t))
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm ∘ g) t) = w := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd.symm (g t) := by
    rw [← coe_toProdDiffeomorph_symm]
    exact (toProdDiffeomorph.symm.mdifferentiable (by simp)) (g t)
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm (g t)))
    (hsymm.curveVelocity_comp_mfderiv hg)
  exact hcast.trans (tangentSpaceCastModel_mfderiv_toProd_symm (g t) w)

private lemma deriv_toProd_comp {γ : ℝ → Nil} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) :
    deriv (toProd ∘ γ) t =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd (γ t) := by
    rw [← coe_toProdDiffeomorph]; exact (toProdDiffeomorph.mdifferentiable (by simp)) (γ t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hp uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  rwa [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ,
    TauCeti.Manifold.curveVelocity_eq_deriv, mfderiv_toProd_apply] at hmap

private lemma subRiemannianEDist_one_mk_plane_le (a b : ℝ) (hab : a = 0 ∨ b = 0) :
    subRiemannianEDist 1 (mk a b 0) ≤ ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t * a, t * b, 0); let γ : ℝ → Nil := toProd.symm ∘ g
  have hg_s : ContDiff ℝ 1 g := by fun_prop
  have hsymm_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 toProd.symm := by
    rw [← coe_toProdDiffeomorph_symm]; exact toProdDiffeomorph.symm.contMDiff.of_le (by simp)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ := hsymm_s.comp hg_s.contMDiff
  have hvel (t : ℝ) : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) = (a, b, 0) :=
    tangentSpaceCastModel_curveVelocity_toProd_symm_comp
      (((by simpa using (hasDerivAt_id t).mul_const a : HasDerivAt (fun s ↦ s * a) a t)).prodMk
        (((by simpa using (hasDerivAt_id t).mul_const b : HasDerivAt (fun s ↦ s * b) b t)).prodMk
          (hasDerivAt_const t (0 : ℝ))))
  have hhor : Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution γ :=
    Manifold.isHorizontalCurve_iff_curveVelocity.mpr fun t ↦ by
      rw [mem_horizontalDistribution_iff, hvel t]; rcases hab with rfl | rfl <;> simp [γ, g]
  have hnorm (t : ℝ) :
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t 1‖ₑ = ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
    rw [← ofReal_norm]; change ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ = _
    rw [← TauCeti.Manifold.curveVelocity_apply,
      norm_of_mem_horizontalDistribution (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      hvel t]
  have hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 = ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]; simp_rw [hnorm]; simp
  rw [subRiemannianEDist_def, ← hlen]
  exact Manifold.carnotCaratheodoryEDist_le_pathELength hγ.contMDiffOn
    (hhor.isHorizontalCurveOn (hγ.mdifferentiable one_ne_zero) (Icc 0 1))
    (by ext <;> simp [γ, g]) (by ext <;> simp [γ, g]) zero_le_one

private lemma subRiemannianEDist_one_mk_x_le (a : ℝ) :
    subRiemannianEDist 1 (mk a 0 0) ≤ ENNReal.ofReal |a| := by
  simpa [Real.sqrt_sq_eq_abs] using subRiemannianEDist_one_mk_plane_le a 0 (Or.inr rfl)

private lemma subRiemannianEDist_one_mk_y_le (b : ℝ) :
    subRiemannianEDist 1 (mk 0 b 0) ≤ ENNReal.ofReal |b| := by
  simpa [Real.sqrt_sq_eq_abs] using subRiemannianEDist_one_mk_plane_le 0 b (Or.inl rfl)

private lemma subRiemannianEDist_self_mul_right (p q : Nil) :
    subRiemannianEDist p (p * q) = subRiemannianEDist 1 q := by
  simpa using subRiemannianEDist_mul_left p 1 q

/-- Commutator-loop upper bound `subRiemannianEDist 1 (mk 0 0 c) ≤ ENNReal.ofReal (4 * √|c|)`. -/
theorem subRiemannianEDist_one_mk_zero_zero_le (c : ℝ) :
    subRiemannianEDist 1 (mk 0 0 c) ≤ ENNReal.ofReal (4 * √|c|) := by
  let s : ℝ := √|c|; have hs : 0 ≤ s := Real.sqrt_nonneg |c|
  have hs2 : s ^ 2 = |c| := Real.sq_sqrt (abs_nonneg c); have h_abs_s : |s| = s := abs_of_nonneg hs
  have h4 : ENNReal.ofReal s + ENNReal.ofReal s + ENNReal.ofReal s + ENNReal.ofReal s =
      ENNReal.ofReal (4 * s) := by
    rw [← ENNReal.ofReal_add hs hs, ← ENNReal.ofReal_add (by positivity) hs,
      ← ENNReal.ofReal_add (by positivity) hs]; congr 1; ring
  have hprod4 (u₁ u₂ u₃ u₄ : Nil) :
      subRiemannianEDist 1 (u₁ * u₂ * u₃ * u₄) ≤ subRiemannianEDist 1 u₁ +
        subRiemannianEDist 1 u₂ + subRiemannianEDist 1 u₃ + subRiemannianEDist 1 u₄ := by
    have h1 := subRiemannianEDist_triangle 1 (u₁ * u₂ * u₃) (u₁ * u₂ * u₃ * u₄)
    have h2 := subRiemannianEDist_triangle 1 (u₁ * u₂) (u₁ * u₂ * u₃)
    have h3 := subRiemannianEDist_triangle 1 u₁ (u₁ * u₂)
    rw [subRiemannianEDist_self_mul_right] at h1 h2 h3
    exact h1.trans (add_le_add_left (h2.trans (add_le_add_left h3 _)) _)
  rcases le_or_gt 0 c with hc | hc
  · have hcomm : mk 0 0 c = mk s 0 0 * mk 0 s 0 * mk (-s) 0 0 * mk 0 (-s) 0 := by
      ext <;> simp; linarith [hs2, abs_of_nonneg hc]
    rw [hcomm]; exact (hprod4 _ _ _ _).trans ((add_le_add (add_le_add (add_le_add
      (by simpa [h_abs_s] using subRiemannianEDist_one_mk_x_le s)
      (by simpa [h_abs_s] using subRiemannianEDist_one_mk_y_le s))
      (by simpa [abs_neg, h_abs_s] using subRiemannianEDist_one_mk_x_le (-s)))
      (by simpa [abs_neg, h_abs_s] using subRiemannianEDist_one_mk_y_le (-s))).trans_eq h4)
  · have hcomm : mk 0 0 c = mk 0 s 0 * mk s 0 0 * mk 0 (-s) 0 * mk (-s) 0 0 := by
      ext <;> simp; linarith [hs2, abs_of_neg hc]
    rw [hcomm]; exact (hprod4 _ _ _ _).trans ((add_le_add (add_le_add (add_le_add
      (by simpa [h_abs_s] using subRiemannianEDist_one_mk_y_le s)
      (by simpa [h_abs_s] using subRiemannianEDist_one_mk_x_le s))
      (by simpa [abs_neg, h_abs_s] using subRiemannianEDist_one_mk_y_le (-s)))
      (by simpa [abs_neg, h_abs_s] using subRiemannianEDist_one_mk_x_le (-s))).trans_eq h4)

/-- Explicit Ball–Box coordinate upper bound from `1` to `mk x y z`:
`subRiemannianEDist 1 (mk x y z) ≤ ENNReal.ofReal (|x| + |y| + 4 * √|z - x * y|)`. -/
theorem subRiemannianEDist_one_mk_le (x y z : ℝ) :
    subRiemannianEDist 1 (mk x y z) ≤ ENNReal.ofReal (|x| + |y| + 4 * √|z - x * y|) := by
  have hfac : mk x y z = mk x 0 0 * mk 0 y 0 * mk 0 0 (z - x * y) := by ext <;> simp
  let p₁ := mk x 0 0; let p₂ := p₁ * mk 0 y 0
  have htri := (subRiemannianEDist_triangle 1 p₂ (p₂ * mk 0 0 (z - x * y))).trans
    (add_le_add_left (subRiemannianEDist_triangle 1 p₁ p₂) _)
  rw [subRiemannianEDist_self_mul_right, subRiemannianEDist_self_mul_right] at htri; rw [hfac]
  refine htri.trans ((add_le_add (add_le_add (subRiemannianEDist_one_mk_x_le x)
    (subRiemannianEDist_one_mk_y_le y)) (subRiemannianEDist_one_mk_zero_zero_le _)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (abs_nonneg x) (abs_nonneg y),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Global Korányi upper bound `d_CC(p, q) ≤ 6 * ‖p⁻¹ * q‖_K` on `Nil`. -/
theorem subRiemannianEDist_le_six_mul_koranyiNorm (p q : Nil) :
    subRiemannianEDist p q ≤
      ENNReal.ofReal (6 * HeisenbergGroup.koranyiNorm (toHeisenberg (p⁻¹ * q))) := by
  rw [subRiemannianEDist_eq_one_inv_mul p q]
  set u : Nil := p⁻¹ * q; set hu : HeisenbergGroup ℝ := toHeisenberg u; rw [← mk_x_y_z u]
  refine (subRiemannianEDist_one_mk_le u.x u.y u.z).trans (ENNReal.ofReal_le_ofReal ?_)
  have hx : |u.x| ≤ HeisenbergGroup.koranyiNorm hu := by
    simpa [hu] using HeisenbergGroup.abs_x_le_koranyiNorm hu
  have hy : |u.y| ≤ HeisenbergGroup.koranyiNorm hu := by
    simpa [hu] using HeisenbergGroup.abs_y_le_koranyiNorm hu
  have hbz_eq : u.z - u.x * u.y = HeisenbergGroup.balancedZ hu - hu.x * hu.y / 2 := by
    rw [HeisenbergGroup.balancedZ_def]; simp [hu]; ring
  have hbz_le : |HeisenbergGroup.balancedZ hu| ≤
      (1 / 4 : ℝ) * HeisenbergGroup.koranyiNorm hu ^ 2 := by
    linarith [HeisenbergGroup.four_mul_abs_balancedZ_le_sq_koranyiNorm hu]
  have hxy_le : |hu.x * hu.y / 2| ≤ (1 / 4 : ℝ) * HeisenbergGroup.koranyiNorm hu ^ 2 := by
    have h2 : |hu.x * hu.y| ≤ (hu.x ^ 2 + hu.y ^ 2) / 2 := by
      rw [abs_mul]; linarith [sq_nonneg (|hu.x| - |hu.y|), sq_abs hu.x, sq_abs hu.y]
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    linarith [HeisenbergGroup.sq_add_sq_le_sq_koranyiNorm hu]
  have hdiff_le : |u.z - u.x * u.y| ≤ HeisenbergGroup.koranyiNorm hu ^ 2 := by
    have htri := abs_sub (HeisenbergGroup.balancedZ hu) (hu.x * hu.y / 2)
    rw [← hbz_eq] at htri; linarith [sq_nonneg (HeisenbergGroup.koranyiNorm hu)]
  have hsqrt_le : √|u.z - u.x * u.y| ≤ HeisenbergGroup.koranyiNorm hu :=
    (Real.sqrt_le_sqrt hdiff_le).trans_eq (Real.sqrt_sq (HeisenbergGroup.koranyiNorm_nonneg hu))
  linarith

/-- Global Chow–Rashevskii horizontal connectivity on `Nil`: `subRiemannianEDist p q < ⊤`. -/
theorem subRiemannianEDist_lt_top (p q : Nil) : subRiemannianEDist p q < ⊤ :=
  (subRiemannianEDist_le_six_mul_koranyiNorm p q).trans_lt ENNReal.ofReal_lt_top

/-- The sub-Riemannian extended distance on `Nil` is finite for every pair of points. -/
@[simp] theorem subRiemannianEDist_ne_top (p q : Nil) : subRiemannianEDist p q ≠ ⊤ :=
  (subRiemannianEDist_lt_top p q).ne

private lemma coord_bounds_of_isHorizontalCurve {η : ℝ → Nil} {q : Nil} {L : ℝ}
    (h0 : η 0 = 1) (h1 : η 1 = q) (hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 η)
    (hhor : Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution η)
    (hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 ≤ ENNReal.ofReal L) (hL : 0 ≤ L) :
    q.x ^ 2 + q.y ^ 2 ≤ 2 * L ^ 2 ∧ |q.x| ≤ L ∧ |q.y| ≤ L ∧ |q.z| ≤ L ^ 2 := by
  let g : ℝ → ℝ × ℝ × ℝ := toProd ∘ η
  have hp_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 toProd := by
    rw [← coe_toProdDiffeomorph]; exact toProdDiffeomorph.contMDiff.of_le (by simp)
  have hg_c1 : ContDiff ℝ 1 g := (hp_s.comp hη).contDiff
  have hgx_c1 : ContDiff ℝ 1 (fun t ↦ (g t).1) := contDiff_fst.comp hg_c1
  have hgy_c1 : ContDiff ℝ 1 (fun t ↦ (g t).2.1) := contDiff_fst.comp (contDiff_snd.comp hg_c1)
  have hgz_c1 : ContDiff ℝ 1 (fun t ↦ (g t).2.2) := contDiff_snd.comp (contDiff_snd.comp hg_c1)
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η := hη.mdifferentiable one_ne_zero
  let vx : ℝ → ℝ := deriv (fun t ↦ (g t).1); let vy : ℝ → ℝ := deriv (fun t ↦ (g t).2.1)
  let vz : ℝ → ℝ := deriv (fun t ↦ (g t).2.2); let spd : ℝ → ℝ := fun t ↦ √(vx t ^ 2 + vy t ^ 2)
  have hvx_cont : Continuous vx := hgx_c1.continuous_deriv le_rfl
  have hvy_cont : Continuous vy := hgy_c1.continuous_deriv le_rfl
  have hvz_cont : Continuous vz := hgz_c1.continuous_deriv le_rfl
  have hspd_cont : Continuous spd := by dsimp [spd]; fun_prop
  have hderiv_g (t : ℝ) : deriv g t = (vx t, vy t, vz t) :=
    (((hgx_c1.differentiable one_ne_zero t).hasDerivAt).prodMk
      (((hgy_c1.differentiable one_ne_zero t).hasDerivAt).prodMk
        ((hgz_c1.differentiable one_ne_zero t).hasDerivAt))).deriv
  have hhor_eq (t : ℝ) : vz t = (g t).1 * vy t := by
    have hm := mem_horizontalDistribution_iff.mp
      (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t)
    rw [← deriv_toProd_comp (hηd t)] at hm
    change (deriv g t).2.2 = (η t).x * (deriv g t).2.1 at hm
    rw [← fst_toProd (η t)] at hm
    change (deriv g t).2.2 = (g t).1 * (deriv g t).2.1 at hm
    rwa [hderiv_g t] at hm
  have hspd_eq (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t 1‖ = spd t := by
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ = spd t
    rw [← TauCeti.Manifold.curveVelocity_apply,
      norm_of_mem_horizontalDistribution (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      ← deriv_toProd_comp (hηd t)]
    change √((deriv g t).1 ^ 2 + (deriv g t).2.1 ^ 2) = spd t; rw [hderiv_g t]
  have hint_spd : ∫ t in (0 : ℝ)..1, spd t ≤ L := by
    have h_ofReal : ENNReal.ofReal (∫ t in (0 : ℝ)..1, spd t) =
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
        ofReal_integral_eq_lintegral_ofReal hspd_cont.integrableOn_Icc
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
        Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      exact lintegral_congr fun t ↦ by rw [← hspd_eq t, ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp (h_ofReal.trans_le hlen)
  have habs_vx (t : ℝ) : |vx t| ≤ spd t := Real.abs_le_sqrt (by nlinarith [sq_nonneg (vy t)])
  have habs_vy (t : ℝ) : |vy t| ≤ spd t := Real.abs_le_sqrt (by nlinarith [sq_nonneg (vx t)])
  have hg0 : g 0 = (0, 0, 0) := by
    ext <;> simp [g, h0, fst_toProd, fst_snd_toProd, snd_snd_toProd, x_one, y_one, z_one]
  have hgx_bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |(g s).1| ≤ L := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hgx_c1.differentiable one_ne_zero t) (hvx_cont.intervalIntegrable 0 s)
    have h0x : (g 0).1 = 0 := by rw [hg0]
    rw [h0x, sub_zero] at hftc; rw [← hftc]
    calc |∫ t in (0 : ℝ)..s, vx t|
        ≤ ∫ t in (0 : ℝ)..s, |vx t| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ t in (0 : ℝ)..s, spd t :=
          intervalIntegral.integral_mono_on hs.1 (hvx_cont.norm.intervalIntegrable 0 s)
            (hspd_cont.intervalIntegrable 0 s) fun t _ ↦ habs_vx t
      _ ≤ ∫ t in (0 : ℝ)..1, spd t := by
          rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le zero_le_one]
          exact setIntegral_mono_set hspd_cont.integrableOn_Ioc
            (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
      _ ≤ L := hint_spd
  have hqx : |q.x| ≤ L := (show (g 1).1 = q.x by simp [g, h1]) ▸ hgx_bound 1 ⟨zero_le_one, le_rfl⟩
  have hqy : |q.y| ≤ L := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hgy_c1.differentiable one_ne_zero t) (hvy_cont.intervalIntegrable 0 1)
    have h0y : (g 0).2.1 = 0 := by rw [hg0]
    have h1y : (g 1).2.1 = q.y := by simp [g, h1]
    rw [h0y, h1y, sub_zero] at hftc; rw [← hftc]
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one (hvy_cont.norm.intervalIntegrable 0 1)
        (hspd_cont.intervalIntegrable 0 1) fun t _ ↦ habs_vy t).trans hint_spd)
  have hqz : |q.z| ≤ L ^ 2 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hgz_c1.differentiable one_ne_zero t) (hvz_cont.intervalIntegrable 0 1)
    have h0z : (g 0).2.2 = 0 := by rw [hg0]
    have h1z : (g 1).2.2 = q.z := by simp [g, h1]
    rw [h0z, h1z, sub_zero] at hftc; rw [← hftc]
    have hdom_cont : Continuous (fun t ↦ L * spd t) := continuous_const.mul hspd_cont
    calc |∫ t in (0 : ℝ)..1, vz t|
        ≤ ∫ t in (0 : ℝ)..1, |vz t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, L * spd t :=
          intervalIntegral.integral_mono_on zero_le_one (hvz_cont.norm.intervalIntegrable 0 1)
            (hdom_cont.intervalIntegrable 0 1) fun t ht ↦ by
              rw [hhor_eq t, abs_mul]
              exact mul_le_mul (hgx_bound t ht) (habs_vy t) (abs_nonneg _) hL
      _ = L * ∫ t in (0 : ℝ)..1, spd t := intervalIntegral.integral_const_mul L _
      _ ≤ L * L := mul_le_mul_of_nonneg_left hint_spd hL
      _ = L ^ 2 := (sq L).symm
  have hqxy : q.x ^ 2 + q.y ^ 2 ≤ 2 * L ^ 2 := by
    have hx2 : q.x ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqx 2
    have hy2 : q.y ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqy 2
    linarith
  exact ⟨hqxy, hqx, hqy, hqz⟩

private lemma exists_horizontal_coord_bounds_of_lt {q : Nil} {b : ℝ≥0∞}
    (hb : subRiemannianEDist 1 q < b) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) < b ∧
      q.x ^ 2 + q.y ^ 2 ≤ 2 * (r : ℝ) ^ 2 ∧ |q.x| ≤ r ∧ |q.y| ≤ r ∧ |q.z| ≤ (r : ℝ) ^ 2 := by
  obtain ⟨r, hlt_r, hr_b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨η, h0, h1, hη, hhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hlt_r
  exact ⟨r, hr_b, coord_bounds_of_isHorizontalCurve h0 h1 hη hhor
    (hlen.le.trans_eq ENNReal.ofReal_coe_nnreal.symm) r.coe_nonneg⟩

/-- Stokes / area lower bound `ENNReal.ofReal √|z| ≤ subRiemannianEDist 1 (mk 0 0 z)`. -/
theorem sqrt_abs_le_subRiemannianEDist_one_mk_zero_zero (z : ℝ) :
    ENNReal.ofReal √|z| ≤ subRiemannianEDist 1 (mk 0 0 z) := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨r, hr_b, -, -, -, hz⟩ := exists_horizontal_coord_bounds_of_lt hb
  simp only [z_mk] at hz
  have hsqrt : √|z| ≤ (r : ℝ) := (Real.sqrt_le_sqrt hz).trans_eq (Real.sqrt_sq r.coe_nonneg)
  exact ((ENNReal.ofReal_le_ofReal hsqrt).trans_eq ENNReal.ofReal_coe_nnreal).trans_lt hr_b

/-- Global Korányi lower bound `‖p⁻¹ * q‖_K / 3 ≤ d_CC(p, q)` on `Nil`. -/
theorem koranyiNorm_div_three_le_subRiemannianEDist (p q : Nil) :
    ENNReal.ofReal (HeisenbergGroup.koranyiNorm (toHeisenberg (p⁻¹ * q)) / 3) ≤
      subRiemannianEDist p q := by
  rw [subRiemannianEDist_eq_one_inv_mul p q]
  set u : Nil := p⁻¹ * q; set hu : HeisenbergGroup ℝ := toHeisenberg u
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨r, hr_b, hxy, hx, hy, hz⟩ := exists_horizontal_coord_bounds_of_lt hb
  have hL : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hbz_le : |HeisenbergGroup.balancedZ hu| ≤ (3 / 2 : ℝ) * (r : ℝ) ^ 2 := by
    have hbz_eq : HeisenbergGroup.balancedZ hu = u.z - u.x * u.y / 2 := by
      rw [HeisenbergGroup.balancedZ_def]; simp [hu]
    have htri := abs_sub u.z (u.x * u.y / 2)
    rw [← hbz_eq, abs_div, abs_of_pos (zero_lt_two' ℝ), abs_mul] at htri
    have hmul : |u.x| * |u.y| ≤ (r : ℝ) ^ 2 := by
      simpa [sq] using mul_le_mul hx hy (abs_nonneg _) hL
    linarith
  have hxy_hu : (hu.x ^ 2 + hu.y ^ 2) ^ 2 ≤ 4 * (r : ℝ) ^ 4 := by
    have hxy' : hu.x ^ 2 + hu.y ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by simpa [hu] using hxy
    linarith [pow_le_pow_left₀ (by positivity) hxy' 2]
  have h16_bz : 16 * HeisenbergGroup.balancedZ hu ^ 2 ≤ 36 * (r : ℝ) ^ 4 := by
    have hsq : HeisenbergGroup.balancedZ hu ^ 2 ≤ ((3 / 2 : ℝ) * (r : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbz_le 2
    linarith
  have h40 : (hu.x ^ 2 + hu.y ^ 2) ^ 2 + 16 * HeisenbergGroup.balancedZ hu ^ 2 ≤
      (3 * (r : ℝ)) ^ 4 := by
    linarith [show 0 ≤ (r : ℝ) ^ 4 by positivity,
      show (3 * (r : ℝ)) ^ 4 = 81 * (r : ℝ) ^ 4 by ring]
  have hkor_le : HeisenbergGroup.koranyiNorm hu ≤ 3 * (r : ℝ) := by
    rw [HeisenbergGroup.koranyiNorm_def]
    refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h40)).trans_eq ?_
    rw [show (3 * (r : ℝ)) ^ 4 = ((3 * (r : ℝ)) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hdiv : HeisenbergGroup.koranyiNorm hu / 3 ≤ r := by linarith
  exact ((ENNReal.ofReal_le_ofReal hdiv).trans_eq ENNReal.ofReal_coe_nnreal).trans_lt hr_b

/-- Definiteness of `Nil.subRiemannianEDist`: `subRiemannianEDist p q = 0 ↔ p = q`. -/
@[simp] theorem subRiemannianEDist_eq_zero_iff {p q : Nil} :
    subRiemannianEDist p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ subRiemannianEDist_self p⟩
  have h0 : HeisenbergGroup.koranyiNorm (toHeisenberg (p⁻¹ * q)) / 3 ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp
      ((koranyiNorm_div_three_le_subRiemannianEDist p q).trans_eq h))
  have hk0 : HeisenbergGroup.koranyiNorm (toHeisenberg (p⁻¹ * q)) = 0 :=
    le_antisymm (by linarith) (HeisenbergGroup.koranyiNorm_nonneg _)
  exact inv_mul_eq_one.mp (toHeisenberg.injective
    ((HeisenbergGroup.koranyiNorm_eq_zero_iff.mp hk0).trans toHeisenberg.map_one.symm))
end ChowRashevskiiAndBallBox

section SubRiemannianMetricAndDimension
/-- `TauCeti.Nil` equipped with its Carnot–Carathéodory sub-Riemannian metric. -/
@[expose] def WithSubRiemannianMetric : Type :=
  Manifold.WithCarnotCaratheodory 𝓘(ℝ, ℝ × ℝ × ℝ) Nil horizontalDistribution

/-- Wraps a point of `Nil` into `WithSubRiemannianMetric`. -/
@[expose] def toSubRiemannian : Nil ≃ WithSubRiemannianMetric where
  toFun := Manifold.WithCarnotCaratheodory.toCC
  invFun := Manifold.WithCarnotCaratheodory.ofCC
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extracts the underlying point of `Nil` from `WithSubRiemannianMetric`. -/
@[expose] def ofSubRiemannian : WithSubRiemannianMetric ≃ Nil where
  toFun := Manifold.WithCarnotCaratheodory.ofCC
  invFun := Manifold.WithCarnotCaratheodory.toCC
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse of `Nil.toSubRiemannian` is `Nil.ofSubRiemannian`. -/
@[simp] lemma toSubRiemannian_symm : toSubRiemannian.symm = ofSubRiemannian := rfl

/-- Inverse of `Nil.ofSubRiemannian` is `Nil.toSubRiemannian`. -/
@[simp] lemma ofSubRiemannian_symm : ofSubRiemannian.symm = toSubRiemannian := rfl

/-- Left-inverse simplification for `Nil.ofSubRiemannian` and `Nil.toSubRiemannian`. -/
@[simp, grind =] lemma ofSubRiemannian_toSubRiemannian (p : Nil) :
    ofSubRiemannian (toSubRiemannian p) = p := rfl

/-- Right-inverse simplification for `Nil.toSubRiemannian` and `Nil.ofSubRiemannian`. -/
@[simp, grind =] lemma toSubRiemannian_ofSubRiemannian (p : WithSubRiemannianMetric) :
    toSubRiemannian (ofSubRiemannian p) = p := rfl

/-- `WithSubRiemannianMetric` is nonempty. -/
instance instNonemptyWithSubRiemannianMetric : Nonempty WithSubRiemannianMetric :=
  ⟨toSubRiemannian 1⟩

/-- `WithSubRiemannianMetric` is nontrivial (`toSubRiemannian 1 ≠ toSubRiemannian (mk 1 0 0)`). -/
instance instNontrivialWithSubRiemannianMetric : Nontrivial WithSubRiemannianMetric :=
  ⟨toSubRiemannian 1, toSubRiemannian (mk 1 0 0), fun h ↦ by
    have hx := congrArg Nil.x (toSubRiemannian.injective h); norm_num at hx⟩

/-- Genuine `MetricSpace` on `Nil.WithSubRiemannianMetric` induced by `Nil.subRiemannianEDist`. -/
instance instMetricSpaceWithSubRiemannianMetric :
    MetricSpace WithSubRiemannianMetric :=
  @EMetricSpace.toMetricSpace _
    { Manifold.WithCarnotCaratheodory.instPseudoEMetricSpace (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (M := Nil) (D := horizontalDistribution) with
      eq_of_edist_eq_zero := fun h ↦
        ofSubRiemannian.injective (subRiemannianEDist_eq_zero_iff.mp h) }
    (fun x y ↦ subRiemannianEDist_ne_top x.ofCC y.ofCC)

/-- Real-valued distance on `WithSubRiemannianMetric` is `(subRiemannianEDist x y).toReal`. -/
lemma dist_withSubRiemannianMetric_def (x y : WithSubRiemannianMetric) :
    dist x y = (subRiemannianEDist (ofSubRiemannian x) (ofSubRiemannian y)).toReal := by
  rw [dist_edist]; rfl

/-- Distance between `toSubRiemannian p` and `toSubRiemannian q` in `WithSubRiemannianMetric`. -/
@[simp, grind =] lemma dist_toSubRiemannian (p q : Nil) :
    dist (toSubRiemannian p) (toSubRiemannian q) = (subRiemannianEDist p q).toReal := by
  rw [dist_edist]; rfl

/-- Extended distance on `WithSubRiemannianMetric` agrees with `Nil.subRiemannianEDist`. -/
@[simp, grind =] lemma edist_withSubRiemannianMetric_eq (x y : WithSubRiemannianMetric) :
    edist x y = subRiemannianEDist (ofSubRiemannian x) (ofSubRiemannian y) := by
  rw [edist_dist, dist_withSubRiemannianMetric_def,
    ENNReal.ofReal_toReal (subRiemannianEDist_ne_top _ _)]

/-- Left translation by any `p : Nil` acts as an isometry of `WithSubRiemannianMetric`. -/
theorem isometry_mul_left_withSubRiemannianMetric (p : Nil) :
    Isometry (fun x : WithSubRiemannianMetric ↦ toSubRiemannian (p * ofSubRiemannian x)) :=
  Isometry.of_dist_eq fun x y ↦ by simp [dist_withSubRiemannianMetric_def]

/-- `Nil.WithSubRiemannianMetric` is a `TauCeti.IsLengthSpace`. -/
instance instIsLengthSpaceWithSubRiemannianMetric :
    TauCeti.IsLengthSpace WithSubRiemannianMetric :=
  ⟨fun x y ↦ Manifold.WithCarnotCaratheodory.instIsLengthSpace.edist_eq_iInf x y⟩

/-- Canonical equivalence `WithSubRiemannianMetric ≃ HeisenbergGroup.WithKoranyiMetric`. -/
@[expose] def toWithKoranyi : WithSubRiemannianMetric ≃ HeisenbergGroup.WithKoranyiMetric :=
  ofSubRiemannian.trans (toHeisenberg.toEquiv.trans HeisenbergGroup.toKoranyi)

/-- Evaluation of `Nil.toWithKoranyi` via `Nil.toHeisenberg` and `HeisenbergGroup.toKoranyi`. -/
@[simp, grind =] lemma toWithKoranyi_apply (x : WithSubRiemannianMetric) :
    toWithKoranyi x = HeisenbergGroup.toKoranyi (toHeisenberg (ofSubRiemannian x)) := rfl

/-- Evaluation of `Nil.toWithKoranyi.symm`. -/
@[simp, grind =] lemma toWithKoranyi_symm_apply (y : HeisenbergGroup.WithKoranyiMetric) :
    toWithKoranyi.symm y =
      toSubRiemannian (toHeisenberg.symm (HeisenbergGroup.ofKoranyi y)) := rfl

/-- Two-sided real-distance comparison `(1 / 3) * dist_K ≤ dist_CC ≤ 6 * dist_K` on
`WithSubRiemannianMetric`. -/
theorem dist_toWithKoranyi_div_three_le_and_le_six_mul (x y : WithSubRiemannianMetric) :
    dist (toWithKoranyi x) (toWithKoranyi y) / 3 ≤ dist x y ∧
      dist x y ≤ 6 * dist (toWithKoranyi x) (toWithKoranyi y) := by
  set p := ofSubRiemannian x; set q := ofSubRiemannian y
  have hdk : dist (toWithKoranyi x) (toWithKoranyi y) =
      HeisenbergGroup.koranyiNorm (toHeisenberg (p⁻¹ * q)) := by
    rw [toWithKoranyi_apply, toWithKoranyi_apply, HeisenbergGroup.dist_toKoranyi,
      ← map_inv, ← map_mul]
  have hk_nn : 0 ≤ HeisenbergGroup.koranyiNorm (toHeisenberg (p⁻¹ * q)) :=
    HeisenbergGroup.koranyiNorm_nonneg _
  rw [hdk, dist_withSubRiemannianMetric_def]
  refine ⟨?_, ?_⟩
  · have htr := ENNReal.toReal_mono (subRiemannianEDist_ne_top p q)
      (koranyiNorm_div_three_le_subRiemannianEDist p q)
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (subRiemannianEDist_le_six_mul_koranyiNorm p q)
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- The canonical bijection `toWithKoranyi : WithSubRiemannianMetric ≃ WithKoranyiMetric` is
`(6, 3)`-bi-Lipschitz (`dist x y ≤ 6 * dist (f x) (f y)` and `dist (f x) (f y) ≤ 3 * dist x y`). -/
theorem biLipschitzWith_toWithKoranyi : BiLipschitzWith 6 3 toWithKoranyi := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  obtain ⟨hlo, hhi⟩ := dist_toWithKoranyi_div_three_le_and_le_six_mul x y
  exact ⟨by push_cast; exact hhi, by push_cast; linarith⟩

/-- The inverse bijection `toWithKoranyi.symm : WithKoranyiMetric ≃ WithSubRiemannianMetric` is
`(3, 6)`-bi-Lipschitz. -/
theorem biLipschitzWith_toWithKoranyi_symm : BiLipschitzWith 3 6 toWithKoranyi.symm :=
  toWithKoranyi.biLipschitzWith_symm biLipschitzWith_toWithKoranyi

/-- Coordinate homeomorphism `WithSubRiemannianMetric ≃ₜ ℝ × ℝ × ℝ`: the Carnot–Carathéodory
topology on `Nil` coincides with the standard manifold topology of `ℝ³`. -/
@[expose] def WithSubRiemannianMetric.homeomorphProd : WithSubRiemannianMetric ≃ₜ ℝ × ℝ × ℝ :=
  { toEquiv := ofSubRiemannian.trans toProd
    continuous_toFun :=
      (HeisenbergGroup.WithKoranyiMetric.homeomorphProd.continuous.comp
        biLipschitzWith_toWithKoranyi.continuous).congr fun x ↦ by
          simp [Function.comp_apply, Prod.ext_iff]
    continuous_invFun :=
      (biLipschitzWith_toWithKoranyi_symm.continuous.comp
        HeisenbergGroup.WithKoranyiMetric.homeomorphProd.symm.continuous).congr fun r ↦ by
          apply ofSubRiemannian.injective; apply toHeisenberg.injective
          ext <;> simp [Function.comp_apply] }

/-- Forward evaluation of `WithSubRiemannianMetric.homeomorphProd`. -/
@[simp] lemma WithSubRiemannianMetric.homeomorphProd_apply (x : WithSubRiemannianMetric) :
    WithSubRiemannianMetric.homeomorphProd x = toProd (ofSubRiemannian x) := rfl

/-- Inverse evaluation of `WithSubRiemannianMetric.homeomorphProd`. -/
@[simp] lemma WithSubRiemannianMetric.homeomorphProd_symm_apply (r : ℝ × ℝ × ℝ) :
    WithSubRiemannianMetric.homeomorphProd.symm r = toSubRiemannian (toProd.symm r) := rfl

/-- `Nil.WithSubRiemannianMetric` is a complete metric space. -/
instance instCompleteSpaceWithSubRiemannianMetric : CompleteSpace WithSubRiemannianMetric :=
  (biLipschitzWith_toWithKoranyi.isUniformInducing.completeSpace_congr
    toWithKoranyi.surjective).mpr inferInstance

/-- `Nil.WithSubRiemannianMetric` is metric doubling. -/
instance instIsDoublingWithSubRiemannianMetric : Metric.IsDoubling WithSubRiemannianMetric :=
  biLipschitzWith_toWithKoranyi.isDoubling

/-- `Nil.WithSubRiemannianMetric` is a proper metric space (compact closed balls). -/
instance instProperSpaceWithSubRiemannianMetric : ProperSpace WithSubRiemannianMetric :=
  Metric.properSpace_of_completeSpace_of_isDoubling

/-- **Sub-Riemannian Hopf–Rinow geodesicity of `Nil`**: every pair of points in
`Nil.WithSubRiemannianMetric` is joined by a shortest geodesic segment. -/
instance instIsGeodesicSpaceWithSubRiemannianMetric :
    TauCeti.IsGeodesicSpace WithSubRiemannianMetric :=
  TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace

/-- **Mitchell–Pansu metric dimension of `Nil`**: the global Assouad dimension of
`Nil.WithSubRiemannianMetric` equals `4` (strictly exceeding its topological dimension `3`). -/
theorem assouadDim_univ_withSubRiemannianMetric :
    Metric.assouadDim (univ : Set WithSubRiemannianMetric) = 4 := by
  rw [← biLipschitzWith_toWithKoranyi.assouadDim_range, toWithKoranyi.surjective.range_eq,
    HeisenbergGroup.assouadDim_univ_withKoranyiMetric]

/-- **Pansu–Semmes bi-Lipschitz non-embeddability**: for every `d ≤ 3`, there exists no
bi-Lipschitz map from `Nil.WithSubRiemannianMetric` into `EuclideanSpace ℝ (Fin d)`. -/
theorem not_exists_biLipschitzWith_withSubRiemannianMetric_euclideanSpace {d : ℕ} (hd : d ≤ 3) :
    ¬ ∃ (K₁ K₂ : ℝ≥0) (f : WithSubRiemannianMetric → EuclideanSpace ℝ (Fin d)),
      BiLipschitzWith K₁ K₂ f := by
  rintro ⟨K₁, K₂, f, hf⟩
  exact HeisenbergGroup.not_exists_biLipschitzWith_withKoranyiMetric_euclideanSpace hd
    ⟨3 * K₁, K₂ * 6, f ∘ toWithKoranyi.symm, hf.comp biLipschitzWith_toWithKoranyi_symm⟩
end SubRiemannianMetricAndDimension

section HolderAndNonLipschitz
/-- Quantitative local `1/2`-Hölder upper bound for `Nil.subRiemannianEDist` on Euclidean closed
balls `Metric.closedBall (0 : ℝ × ℝ × ℝ) R` (`0 ≤ R`). -/
theorem subRiemannianEDist_le_mul_sqrt_dist_on_closedBall {R : ℝ} (hR : 0 ≤ R) {p q : Nil}
    (hp : toProd p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R)
    (hq : toProd q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R) :
    subRiemannianEDist p q ≤
      ENNReal.ofReal ((4 * √R + 4 * √(1 + R)) * √(dist (toProd p) (toProd q))) := by
  set d : ℝ := dist (toProd p) (toProd q); have hd_nn : 0 ≤ d := dist_nonneg
  have hnorm_d : ‖toProd q - toProd p‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hdx : |q.x - p.x| ≤ d := by
    simpa [Prod.fst_sub, fst_toProd, Real.norm_eq_abs] using (norm_prod_le_iff.mp hnorm_d.le).1
  have hdy : |q.y - p.y| ≤ d := by
    simpa [Prod.snd_sub, Prod.fst_sub, fst_snd_toProd, Real.norm_eq_abs] using
      (norm_prod_le_iff.mp (norm_prod_le_iff.mp hnorm_d.le).2).1
  have hdz : |q.z - p.z| ≤ d := by
    simpa [Prod.snd_sub, snd_snd_toProd, Real.norm_eq_abs] using
      (norm_prod_le_iff.mp (norm_prod_le_iff.mp hnorm_d.le).2).2
  have hqx_R : |q.x| ≤ R := by
    have hq0 : ‖toProd q‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq
    simpa [fst_toProd, Real.norm_eq_abs] using (norm_prod_le_iff.mp hq0).1
  have hd_2R : d ≤ 2 * R := by
    have htri := dist_triangle (toProd p) 0 (toProd q); rw [dist_comm 0 (toProd q)] at htri
    linarith [Metric.mem_closedBall.mp hp, Metric.mem_closedBall.mp hq]
  have hd_sqrt : d ≤ √(2 * R) * √d :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_nn]; nlinarith)
      (by positivity)
  have h2R_le : 2 * √(2 * R) ≤ 4 * √R := by
    have hsqrt2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Real.sqrt_mul (by norm_num)]; nlinarith [Real.sqrt_nonneg R]
  set u : Nil := p⁻¹ * q
  have hux : u.x = q.x - p.x := by simp [u, sub_eq_add_neg, add_comm]
  have huy : u.y = q.y - p.y := by simp [u, sub_eq_add_neg, add_comm]
  have huz_diff : u.z - u.x * u.y = (q.z - p.z) - q.x * (q.y - p.y) := by
    simp only [u, x_mul, y_mul, z_mul, x_inv, y_inv, z_inv]; ring
  have harea : |u.z - u.x * u.y| ≤ (1 + R) * d := by
    have htri := abs_sub (q.z - p.z) (q.x * (q.y - p.y))
    rw [← huz_diff, abs_mul] at htri; linarith [mul_le_mul hqx_R hdy (abs_nonneg _) hR]
  have hsqrt_area : √|u.z - u.x * u.y| ≤ √(1 + R) * √d :=
    (Real.sqrt_le_sqrt harea).trans_eq (Real.sqrt_mul (by positivity) d)
  rw [subRiemannianEDist_eq_one_inv_mul p q]; change subRiemannianEDist 1 u ≤ _; rw [← mk_x_y_z u]
  refine (subRiemannianEDist_one_mk_le u.x u.y u.z).trans (ENNReal.ofReal_le_ofReal ?_)
  have hx_bound : |u.x| ≤ d := hux ▸ hdx; have hy_bound : |u.y| ≤ d := huy ▸ hdy
  nlinarith [Real.sqrt_nonneg d]

/-- On every Euclidean closed ball `Metric.closedBall (0 : ℝ × ℝ × ℝ) R`, the map
`toSubRiemannian ∘ toProd.symm : ℝ × ℝ × ℝ → WithSubRiemannianMetric` is `1/2`-Hölder continuous. -/
theorem holderOnWith_closedBall_toSubRiemannian (R : ℝ≥0) :
    HolderOnWith (⟨4 * √(R : ℝ) + 4 * √(1 + (R : ℝ)), by positivity⟩ : ℝ≥0) (1 / 2 : ℝ≥0)
      (fun r : ℝ × ℝ × ℝ ↦ toSubRiemannian (toProd.symm r))
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) R) := by
  refine HolderOnWith.of_dist_le fun a ha b hb ↦ ?_
  have hed := subRiemannianEDist_le_mul_sqrt_dist_on_closedBall R.coe_nonneg
    (p := toProd.symm a) (q := toProd.symm b) (by simpa using ha) (by simpa using hb)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [ENNReal.toReal_ofReal (by positivity), Equiv.apply_symm_apply, Equiv.apply_symm_apply] at htr
  rw [dist_toSubRiemannian]; refine htr.trans_eq ?_
  change (4 * √(R : ℝ) + 4 * √(1 + (R : ℝ))) * √(dist a b) =
    (4 * √(R : ℝ) + 4 * √(1 + (R : ℝ))) * dist a b ^ (((1 / 2 : ℝ≥0) : ℝ))
  congr 1; rw [Real.sqrt_eq_rpow]; push_cast; rfl

/-- **Failure of local Lipschitz continuity of `Nil.subRiemannianEDist`**: at every `p : Nil`, for
every Lipschitz constant `K : ℝ≥0` and radius `δ > 0`, there exists `q : Nil` within Euclidean
distance `< δ` of `p` such that `K * dist_Euc(q, p) < d_CC(p, q)`. -/
theorem not_locallyLipschitz_subRiemannianEDist (p : Nil) (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Nil, dist (toProd q) (toProd p) < δ ∧
      ENNReal.ofReal ((K : ℝ) * dist (toProd q) (toProd p)) < subRiemannianEDist p q := by
  let ε : ℝ := min (√δ / 2) (1 / ((K : ℝ) + 2))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_sq_lt_δ : ε ^ 2 < δ := by
    have h2 : ε ^ 2 ≤ (√δ / 2) ^ 2 := pow_le_pow_left₀ hε_pos.le (min_le_left _ _) 2
    have h3 : (√δ / 2) ^ 2 = δ / 4 := by rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
    linarith
  have hK_ε : (K : ℝ) * ε < 1 := by
    have h2 : (K : ℝ) * ε ≤ (K : ℝ) * (1 / ((K : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) K.coe_nonneg
    have h3 : (K : ℝ) * (1 / ((K : ℝ) + 2)) < 1 := by
      rw [mul_one_div]; exact (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  let q : Nil := p * mk 0 0 (ε ^ 2)
  have hdist_euc : dist (toProd q) (toProd p) = ε ^ 2 := by
    have hsub : toProd q - toProd p = (0, 0, ε ^ 2) := by ext <;> simp [q]
    rw [dist_eq_norm, hsub, Prod.norm_mk, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
      abs_of_pos (sq_pos_of_pos hε_pos), max_eq_right (sq_pos_of_pos hε_pos).le,
      max_eq_right (sq_pos_of_pos hε_pos).le]
  refine ⟨q, hdist_euc ▸ hε_sq_lt_δ, ?_⟩
  have hcc_ge : ENNReal.ofReal ε ≤ subRiemannianEDist p q := by
    have h1 := sqrt_abs_le_subRiemannianEDist_one_mk_zero_zero (ε ^ 2)
    rw [abs_of_pos (sq_pos_of_pos hε_pos), Real.sqrt_sq hε_pos.le] at h1
    simpa only [q, subRiemannianEDist_self_mul_right] using h1
  exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (hdist_euc ▸ by nlinarith) |>.trans_le hcc_ge
end HolderAndNonLipschitz

end TauCeti.Nil
