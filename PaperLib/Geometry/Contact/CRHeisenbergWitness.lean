module

public import PaperLib.Geometry.Contact.CRStructure
public import TauCeti.Geometry.Contact.Standard

import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Three-Dimensional Heisenberg CR Witness

Non-degenerate `3`-dimensional witness for `CRGeometry.SmoothCRStructure` and
`CRGeometry.IsStrictlyPseudoconvexForm`: the standard Heisenberg CR structure on `ℝ × ℝ × ℝ`
spanned by
`Z = ∂_x - i (∂_y + x ∂_z)` together with the standard contact form `η = dz - x dy`.

## Main declarations

- `CRGeometry.heisenbergCRStructure`: integrable `3`-dimensional Heisenberg CR structure on
  `ℝ × ℝ × ℝ`.
- `CRGeometry.heisenbergContactForm`, `CRGeometry.heisenbergContactForm_apply`: standard contact
  `1`-form `dz - x dy`.
- `CRGeometry.isStrictlyPseudoconvexForm_heisenberg`: proof that `heisenbergContactForm` is strictly
  pseudoconvex for `heisenbergCRStructure`.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace CRGeometry

section HeisenbergWitness

private abbrev H3 := ℝ × ℝ × ℝ
local notation "J3" => 𝓘(ℝ, H3)

private def hX0 (p : H3) : TangentSpace J3 p :=
  (NormedSpace.fromTangentSpace p).symm (1, 0, 0)

private def hY0 (p : H3) : TangentSpace J3 p :=
  (NormedSpace.fromTangentSpace p).symm (0, 1, p.1)

private def hZ0 (p : H3) : ℂ ⊗[ℝ] TangentSpace J3 p :=
  (1 : ℂ) ⊗ₜ[ℝ] hX0 p - Complex.I ⊗ₜ[ℝ] hY0 p

private theorem hZ0_re_tmul (c : ℂ) (p : H3) :
    TauCeti.realPart (TangentSpace J3 p) (c • hZ0 p) = c.re • hX0 p + c.im • hY0 p := by
  rw [hZ0, smul_sub, map_sub, TauCeti.realPart_smul, TauCeti.realPart_smul]
  simp only [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul]; module

private theorem hZ0_im_tmul (c : ℂ) (p : H3) :
    TauCeti.imaginaryPart (TangentSpace J3 p) (c • hZ0 p) = c.im • hX0 p - c.re • hY0 p := by
  rw [hZ0, smul_sub, map_sub, TauCeti.imaginaryPart_smul, TauCeti.imaginaryPart_smul]
  simp only [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul]; module

private theorem hZ0_re (c : ℂ) (p : H3) :
    NormedSpace.fromTangentSpace p (TauCeti.realPart (TangentSpace J3 p) (c • hZ0 p)) =
      (c.re, c.im, c.im * p.1) := by
  rw [hZ0_re_tmul, map_add, map_smul, map_smul, hX0, hY0,
    NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  change (c.re • (1, 0, 0) + c.im • (0, 1, p.1) : H3) = _; ext <;> simp

private theorem hZ0_im (c : ℂ) (p : H3) :
    NormedSpace.fromTangentSpace p (TauCeti.imaginaryPart (TangentSpace J3 p) (c • hZ0 p)) =
      (c.im, -c.re, -c.re * p.1) := by
  rw [hZ0_im_tmul, map_sub, map_smul, map_smul, hX0, hY0,
    NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  change (c.im • (1, 0, 0) - c.re • (0, 1, p.1) : H3) = _; ext <;> simp

private theorem hZ0_ne_zero (p : H3) : hZ0 p ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun z ↦ NormedSpace.fromTangentSpace p
    (TauCeti.realPart (TangentSpace J3 p) z)) h
  rw [← one_smul ℂ (hZ0 p), hZ0_re, map_zero, map_zero] at h1; simp at h1

private theorem hX0_contMDiff : ContMDiff 𝓘(ℝ, H3) 𝓘(ℝ, H3).tangent ∞ (T% hX0) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := H3) (n := ∞) (V := hX0)).2
    (contDiff_const : ContDiff ℝ ∞ (fun _ : H3 ↦ ((1, 0, 0) : H3)))

private theorem hY0_contMDiff : ContMDiff 𝓘(ℝ, H3) 𝓘(ℝ, H3).tangent ∞ (T% hY0) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := H3) (n := ∞) (V := hY0)).2
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst) :
      ContDiff ℝ ∞ (fun p : H3 ↦ ((0, 1, p.1) : H3)))

private theorem fderiv_h3_fst {p : H3} {f : H3 → H3} (hf : DifferentiableAt ℝ f p) (v : H3) :
    (fderiv ℝ f p v).1 = fderiv ℝ (fun q ↦ (f q).1) p v :=
  congrArg (fun L : H3 →L[ℝ] ℝ ↦ L v)
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp p hf.hasFDerivAt).fderiv.symm

private theorem fderiv_h3_snd_fst {p : H3} {f : H3 → H3} (hf : DifferentiableAt ℝ f p) (v : H3) :
    (fderiv ℝ f p v).2.1 = fderiv ℝ (fun q ↦ (f q).2.1) p v :=
  congrArg (fun L : H3 →L[ℝ] ℝ ↦ L v)
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp
      p hf.hasFDerivAt).fderiv.symm

private theorem fderiv_h3_snd_snd {p : H3} {f : H3 → H3} (hf : DifferentiableAt ℝ f p) (v : H3) :
    (fderiv ℝ f p v).2.2 = fderiv ℝ (fun q ↦ (f q).2.2) p v :=
  congrArg (fun L : H3 →L[ℝ] ℝ ↦ L v)
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp
      p hf.hasFDerivAt).fderiv.symm

private theorem fderiv_mul_fst {p : H3} {f : H3 → ℝ} (hf : DifferentiableAt ℝ f p) (v : H3) :
    fderiv ℝ (fun q : H3 ↦ f q * q.1) p v = fderiv ℝ f p v * p.1 + f p * v.1 := by
  have hpr := congrArg (fun L : H3 →L[ℝ] ℝ ↦ L v) (hf.hasFDerivAt.mul hasFDerivAt_fst).fderiv
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst'] at hpr
  change fderiv ℝ (fun q : H3 ↦ f q * q.1) p v = _ at hpr; linarith

private theorem mlieBracket_h3 (a b : H3 → H3) (p : H3) :
    NormedSpace.fromTangentSpace p
      (mlieBracket J3 (fun q : H3 ↦ (NormedSpace.fromTangentSpace q).symm (a q))
        (fun q : H3 ↦ (NormedSpace.fromTangentSpace q).symm (b q)) p) =
      lieBracket ℝ a b p := by
  have ha' : (fun q : H3 ↦ (NormedSpace.fromTangentSpace q).symm (a q)) = a :=
    funext fun q ↦ NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q (a q)
  have hb' : (fun q : H3 ↦ (NormedSpace.fromTangentSpace q).symm (b q)) = b :=
    funext fun q ↦ NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q (b q)
  rw [ha', hb', NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) p]
  exact congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := H3) (V := a) (W := b)) p

private theorem heisenberg_involutive :
    IsInvolutiveComplexDistribution J3 (fun p ↦ Submodule.span ℂ {hZ0 p}) := by
  rw [isInvolutiveComplexDistribution_iff]
  intro U hU Z W hZre _ hWre _ hZD hWD p hp
  have hcoeff {V : Π q : H3, ℂ ⊗[ℝ] TangentSpace J3 q}
      (hVD : ∀ q ∈ U, V q ∈ Submodule.span ℂ {hZ0 q}) {q : H3} (hq : q ∈ U) :
      V q = ((NormedSpace.fromTangentSpace q (TauCeti.realPart _ (V q))).1 +
        Complex.I * (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (V q))).2.1 : ℂ) •
        hZ0 q := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hVD q hq)
    rw [← hc, hZ0_re]; congr 1; exact Complex.ext (by simp) (by simp)
  let c₁ : H3 → ℝ := fun q ↦ (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (Z q))).1
  let c₂ : H3 → ℝ := fun q ↦ (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (Z q))).2.1
  let d₁ : H3 → ℝ := fun q ↦ (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (W q))).1
  let d₂ : H3 → ℝ := fun q ↦ (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (W q))).2.1
  let Z' : Π q : H3, ℂ ⊗[ℝ] TangentSpace J3 q := fun q ↦ (c₁ q + Complex.I * c₂ q) • hZ0 q
  let W' : Π q : H3, ℂ ⊗[ℝ] TangentSpace J3 q := fun q ↦ (d₁ q + Complex.I * d₂ q) • hZ0 q
  rw [complexMlieBracket_congr
    (eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hcoeff hZD hq)
    (eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hcoeff hWD hq)]
  let u₁ : H3 → H3 := fun q ↦ (c₁ q, c₂ q, c₂ q * q.1)
  let u₂ : H3 → H3 := fun q ↦ (c₂ q, -c₁ q, -c₁ q * q.1)
  let v₁ : H3 → H3 := fun q ↦ (d₁ q, d₂ q, d₂ q * q.1)
  let v₂ : H3 → H3 := fun q ↦ (d₂ q, -d₁ q, -d₁ q * q.1)
  have hu₁ : (fun q ↦ TauCeti.realPart (TangentSpace J3 q) (Z' q)) =
      fun q ↦ (NormedSpace.fromTangentSpace q).symm (u₁ q) :=
    funext fun q ↦ (NormedSpace.fromTangentSpace q).injective <| by
      rw [NormedSpace.fromTangentSpace_symm_apply, hZ0_re]
      simp [u₁, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]; rfl
  have hu₂ : (fun q ↦ TauCeti.imaginaryPart (TangentSpace J3 q) (Z' q)) =
      fun q ↦ (NormedSpace.fromTangentSpace q).symm (u₂ q) :=
    funext fun q ↦ (NormedSpace.fromTangentSpace q).injective <| by
      rw [NormedSpace.fromTangentSpace_symm_apply, hZ0_im]
      simp [u₂, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]; rfl
  have hv₁ : (fun q ↦ TauCeti.realPart (TangentSpace J3 q) (W' q)) =
      fun q ↦ (NormedSpace.fromTangentSpace q).symm (v₁ q) :=
    funext fun q ↦ (NormedSpace.fromTangentSpace q).injective <| by
      rw [NormedSpace.fromTangentSpace_symm_apply, hZ0_re]
      simp [v₁, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]; rfl
  have hv₂ : (fun q ↦ TauCeti.imaginaryPart (TangentSpace J3 q) (W' q)) =
      fun q ↦ (NormedSpace.fromTangentSpace q).symm (v₂ q) :=
    funext fun q ↦ (NormedSpace.fromTangentSpace q).injective <| by
      rw [NormedSpace.fromTangentSpace_symm_apply, hZ0_im]
      simp [v₂, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]; rfl
  have hZrep := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
    ((hZre p hp).mdifferentiableAt (hU.mem_nhds hp))
  have hWrep := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
    ((hWre p hp).mdifferentiableAt (hU.mem_nhds hp))
  have hc₁ : DifferentiableAt ℝ c₁ p :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt.comp p hZrep
  have hc₂ : DifferentiableAt ℝ c₂ p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp p hZrep
  have hd₁ : DifferentiableAt ℝ d₁ p :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt.comp p hWrep
  have hd₂ : DifferentiableAt ℝ d₂ p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp p hWrep
  have hlie3 (a b : H3 → H3) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
      (ha3 : ∀ q, (a q).2.2 = (a q).2.1 * q.1) (hb3 : ∀ q, (b q).2.2 = (b q).2.1 * q.1) :
      (lieBracket ℝ a b p).2.2 = (lieBracket ℝ a b p).2.1 * p.1 +
        ((a p).1 * (b p).2.1 - (b p).1 * (a p).2.1) := by
    have ha2 : DifferentiableAt ℝ (fun q ↦ (a q).2.1) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp p ha
    have hb2 : DifferentiableAt ℝ (fun q ↦ (b q).2.1) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp p hb
    have hbb : (fderiv ℝ b p (a p)).2.2 =
        fderiv ℝ (fun q ↦ (b q).2.1) p (a p) * p.1 + (b p).2.1 * (a p).1 := by
      rw [fderiv_h3_snd_snd hb, show (fun q ↦ (b q).2.2) = fun q ↦ (b q).2.1 * q.1 from funext hb3]
      exact fderiv_mul_fst hb2 (a p)
    have haa : (fderiv ℝ a p (b p)).2.2 =
        fderiv ℝ (fun q ↦ (a q).2.1) p (b p) * p.1 + (a p).2.1 * (b p).1 := by
      rw [fderiv_h3_snd_snd ha, show (fun q ↦ (a q).2.2) = fun q ↦ (a q).2.1 * q.1 from funext ha3]
      exact fderiv_mul_fst ha2 (b p)
    rw [lieBracket_eq]
    change (fderiv ℝ b p (a p)).2.2 - (fderiv ℝ a p (b p)).2.2 =
      ((fderiv ℝ b p (a p)).2.1 - (fderiv ℝ a p (b p)).2.1) * p.1 +
        ((a p).1 * (b p).2.1 - (b p).1 * (a p).2.1)
    rw [hbb, haa, fderiv_h3_snd_fst hb, fderiv_h3_snd_fst ha]; ring
  have hu₁d : DifferentiableAt ℝ u₁ p := hc₁.prodMk (hc₂.prodMk (hc₂.mul differentiableAt_fst))
  have hu₂d : DifferentiableAt ℝ u₂ p :=
    hc₂.prodMk (hc₁.neg.prodMk (hc₁.neg.mul differentiableAt_fst))
  have hv₁d : DifferentiableAt ℝ v₁ p := hd₁.prodMk (hd₂.prodMk (hd₂.mul differentiableAt_fst))
  have hv₂d : DifferentiableAt ℝ v₂ p :=
    hd₂.prodMk (hd₁.neg.prodMk (hd₁.neg.mul differentiableAt_fst))
  have h11 := hlie3 u₁ v₁ hu₁d hv₁d (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h22 := hlie3 u₂ v₂ hu₂d hv₂d (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h12 := hlie3 u₁ v₂ hu₁d hv₂d (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h21 := hlie3 u₂ v₁ hu₂d hv₁d (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hre_val : NormedSpace.fromTangentSpace p
      (TauCeti.realPart (TangentSpace J3 p) (complexMlieBracket J3 Z' W' p)) =
      lieBracket ℝ u₁ v₁ p - lieBracket ℝ u₂ v₂ p := by
    rw [realPart_complexMlieBracket, hu₁, hu₂, hv₁, hv₂, map_sub, mlieBracket_h3, mlieBracket_h3]
  have him_val : NormedSpace.fromTangentSpace p
      (TauCeti.imaginaryPart (TangentSpace J3 p) (complexMlieBracket J3 Z' W' p)) =
      lieBracket ℝ u₁ v₂ p + lieBracket ℝ u₂ v₁ p := by
    rw [imaginaryPart_complexMlieBracket, hu₁, hu₂, hv₁, hv₂, map_add, mlieBracket_h3,
      mlieBracket_h3]
  let α : ℝ := (lieBracket ℝ u₁ v₁ p - lieBracket ℝ u₂ v₂ p).1
  let β : ℝ := (lieBracket ℝ u₁ v₁ p - lieBracket ℝ u₂ v₂ p).2.1
  have hre_3 : (lieBracket ℝ u₁ v₁ p - lieBracket ℝ u₂ v₂ p).2.2 = β * p.1 := by
    change (lieBracket ℝ u₁ v₁ p).2.2 - (lieBracket ℝ u₂ v₂ p).2.2 =
      ((lieBracket ℝ u₁ v₁ p).2.1 - (lieBracket ℝ u₂ v₂ p).2.1) * p.1
    rw [h11, h22]; dsimp only [u₁, u₂, v₁, v₂]; ring
  have hlin {f g : H3 → H3} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
      (lieBracket ℝ f g p).1 = fderiv ℝ (fun q ↦ (g q).1) p (f p) -
        fderiv ℝ (fun q ↦ (f q).1) p (g p) ∧
      (lieBracket ℝ f g p).2.1 = fderiv ℝ (fun q ↦ (g q).2.1) p (f p) -
        fderiv ℝ (fun q ↦ (f q).2.1) p (g p) :=
    ⟨by change (fderiv ℝ g p (f p)).1 - (fderiv ℝ f p (g p)).1 = _
        rw [fderiv_h3_fst hg, fderiv_h3_fst hf],
     by change (fderiv ℝ g p (f p)).2.1 - (fderiv ℝ f p (g p)).2.1 = _
        rw [fderiv_h3_snd_fst hg, fderiv_h3_snd_fst hf]⟩
  have him_12 : (lieBracket ℝ u₁ v₂ p + lieBracket ℝ u₂ v₁ p).1 = β ∧
      (lieBracket ℝ u₁ v₂ p + lieBracket ℝ u₂ v₁ p).2.1 = -α := by
    change (lieBracket ℝ u₁ v₂ p).1 + (lieBracket ℝ u₂ v₁ p).1 =
        (lieBracket ℝ u₁ v₁ p).2.1 - (lieBracket ℝ u₂ v₂ p).2.1 ∧
      (lieBracket ℝ u₁ v₂ p).2.1 + (lieBracket ℝ u₂ v₁ p).2.1 =
        -((lieBracket ℝ u₁ v₁ p).1 - (lieBracket ℝ u₂ v₂ p).1)
    rw [(hlin hu₁d hv₂d).1, (hlin hu₂d hv₁d).1, (hlin hu₁d hv₁d).2, (hlin hu₂d hv₂d).2,
      (hlin hu₁d hv₂d).2, (hlin hu₂d hv₁d).2, (hlin hu₁d hv₁d).1, (hlin hu₂d hv₂d).1]
    have hf_neg {g : H3 → ℝ} (w : H3) : fderiv ℝ (fun q ↦ -g q) p w = -fderiv ℝ g p w :=
      congrArg (fun L : H3 →L[ℝ] ℝ ↦ L w) (fderiv_neg (f := g) (x := p))
    change fderiv ℝ d₂ p (u₁ p) - fderiv ℝ c₁ p (v₂ p) +
        (fderiv ℝ d₁ p (u₂ p) - fderiv ℝ c₂ p (v₁ p)) =
      fderiv ℝ d₂ p (u₁ p) - fderiv ℝ c₂ p (v₁ p) -
        (fderiv ℝ (fun q ↦ -d₁ q) p (u₂ p) - fderiv ℝ (fun q ↦ -c₁ q) p (v₂ p)) ∧
      fderiv ℝ (fun q ↦ -d₁ q) p (u₁ p) - fderiv ℝ c₂ p (v₂ p) +
        (fderiv ℝ d₂ p (u₂ p) - fderiv ℝ (fun q ↦ -c₁ q) p (v₁ p)) =
      -(fderiv ℝ d₁ p (u₁ p) - fderiv ℝ c₁ p (v₁ p) -
        (fderiv ℝ d₂ p (u₂ p) - fderiv ℝ c₂ p (v₂ p)))
    rw [hf_neg, hf_neg, hf_neg, hf_neg]
    have hbasis (f : H3 → ℝ) (a b : ℝ) :
        fderiv ℝ f p (a, b, b * p.1) =
          a * fderiv ℝ f p (1, 0, 0) + b * fderiv ℝ f p (0, 1, p.1) := by
      have heq : (a, b, b * p.1) = a • ((1, 0, 0) : H3) + b • ((0, 1, p.1) : H3) := by
        ext <;> simp
      rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hu1e : u₁ p = (c₁ p, c₂ p, c₂ p * p.1) := rfl
    have hu2e : u₂ p = (c₂ p, -c₁ p, (-c₁ p) * p.1) := by simp [u₂, neg_mul]
    have hv1e : v₁ p = (d₁ p, d₂ p, d₂ p * p.1) := rfl
    have hv2e : v₂ p = (d₂ p, -d₁ p, (-d₁ p) * p.1) := by simp [v₂, neg_mul]
    rw [hu1e, hu2e, hv1e, hv2e]; simp only [hbasis]; constructor <;> ring
  have him_3 : (lieBracket ℝ u₁ v₂ p + lieBracket ℝ u₂ v₁ p).2.2 = -α * p.1 := by
    change (lieBracket ℝ u₁ v₂ p).2.2 + (lieBracket ℝ u₂ v₁ p).2.2 = -α * p.1
    have h22' : (lieBracket ℝ u₁ v₂ p).2.2 + (lieBracket ℝ u₂ v₁ p).2.2 =
        ((lieBracket ℝ u₁ v₂ p).2.1 + (lieBracket ℝ u₂ v₁ p).2.1) * p.1 := by
      rw [h12, h21]; dsimp only [u₁, u₂, v₁, v₂]; ring
    have him2 : (lieBracket ℝ u₁ v₂ p).2.1 + (lieBracket ℝ u₂ v₁ p).2.1 = -α := him_12.2
    rw [h22', him2]
  have hmem : complexMlieBracket J3 Z' W' p = ((α : ℂ) + Complex.I * (β : ℂ)) • hZ0 p := by
    apply complexification_ext
    · apply (NormedSpace.fromTangentSpace p).injective
      rw [hre_val, hZ0_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      exact Prod.ext rfl (Prod.ext rfl (by simpa [mul_comm] using hre_3))
    · apply (NormedSpace.fromTangentSpace p).injective
      rw [him_val, hZ0_im]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      exact Prod.ext him_12.1 (Prod.ext him_12.2 (by simpa [mul_comm] using him_3))
  rw [hmem]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- The standard integrable `3`-dimensional Heisenberg CR structure on `ℝ × ℝ × ℝ` spanned by
`Z = ∂_x - i (∂_y + x ∂_z)`. -/
def heisenbergCRStructure : SmoothCRStructure 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  subbundle p := Submodule.span ℂ {hZ0 p}
  crDim := 1
  disjoint_conj p z hz hconj := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hconj
    have hre := congrArg (fun w ↦ NormedSpace.fromTangentSpace p
      (TauCeti.realPart (TangentSpace J3 p) w)) hd
    have him := congrArg (fun w ↦ NormedSpace.fromTangentSpace p
      (TauCeti.imaginaryPart (TangentSpace J3 p) w)) hd
    rw [realPart_tmulConj, hZ0_re, hZ0_re] at hre
    rw [imaginaryPart_tmulConj, map_neg, hZ0_im, hZ0_im] at him
    have h1 : d.re = c.re := congrArg Prod.fst hre
    have h2 : -d.re = c.re := by simpa using congrArg (fun q : H3 ↦ q.2.1) him
    have h3 : d.im = c.im := congrArg (fun q : H3 ↦ q.2.1) hre
    have h4 : d.im = -c.im := by simpa using congrArg Prod.fst him
    have hc0 : c = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)
    rw [hc0, zero_smul]
  exists_localFrame _ := ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ ↦ hZ0,
    fun _ ↦ by
      have heq : (fun y : H3 ↦ TauCeti.realPart (TangentSpace J3 y) (hZ0 y)) = hX0 :=
        funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <| by
          simpa [hX0] using hZ0_re 1 y
      exact hX0_contMDiff.contMDiffOn.congr fun y _ ↦
        TotalSpace.ext rfl (heq_of_eq (congrFun heq y)),
    fun _ ↦ by
      have heq : (fun y : H3 ↦ TauCeti.imaginaryPart (TangentSpace J3 y) (hZ0 y)) = -hY0 :=
        funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <| by
          have h := hZ0_im 1 y
          simp only [one_smul, Complex.one_im, Complex.one_re, neg_mul] at h
          rw [h, Pi.neg_apply, map_neg]; simp [hY0]
      exact hY0_contMDiff.neg_section.contMDiffOn.congr fun y _ ↦
        TotalSpace.ext rfl (heq_of_eq (congrFun heq y)),
    fun y _ ↦ linearIndependent_unique_iff.2 (hZ0_ne_zero y),
    fun y _ ↦ by simp⟩
  involutive := heisenberg_involutive

/-- The standard pseudohermitian contact `1`-form `η = dz - x dy` on `ℝ × ℝ × ℝ`. -/
def heisenbergContactForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  TauCeti.standardContactForm

/-- Pointwise evaluation formula for `heisenbergContactForm`. -/
@[simp, grind =]
theorem heisenbergContactForm_apply (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    heisenbergContactForm.val p ![v] = v.2.2 - p.1 * v.2.1 :=
  TauCeti.standardContactForm_apply p v

/-- The standard Heisenberg contact form `dz - x dy` is strictly pseudoconvex for
`heisenbergCRStructure`, providing a genuine `3`-dimensional witness. -/
theorem isStrictlyPseudoconvexForm_heisenberg :
    IsStrictlyPseudoconvexForm heisenbergContactForm heisenbergCRStructure.toAlmostCRStructure := by
  have hker : ∀ p : H3,
      heisenbergCRStructure.realSubbundle p = heisenbergContactForm.kerDistribution p := fun p ↦ by
    ext v
    simp only [AlmostCRStructure.mem_realSubbundle_iff, SmoothForm.mem_kerDistribution,
      heisenbergContactForm_apply, sub_eq_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have h := hZ0_re c p; rw [NormedSpace.fromTangentSpace_apply] at h; rw [h]; ring
    · intro hv
      refine ⟨(v.1 + Complex.I * v.2.1 : ℂ) • hZ0 p,
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
      apply (NormedSpace.fromTangentSpace p).injective
      rw [hZ0_re, NormedSpace.fromTangentSpace_apply]; ext <;> simp [hv, mul_comm]
  have hpseudo : IsPseudohermitianForm heisenbergContactForm
      heisenbergCRStructure.toAlmostCRStructure :=
    (isPseudohermitianForm_iff _ _).mpr ⟨fun p h0 ↦ by
      have h1 := TauCeti.standardContactForm_apply_standardReebField p
      rw [← heisenbergContactForm, h0] at h1; norm_num at h1, hker⟩
  rw [isStrictlyPseudoconvexForm_iff]
  refine ⟨hpseudo, fun p u hu ↦ ?_⟩
  have hu_ker : u.val.2.2 = p.1 * u.val.2.1 := by
    have h0 := hpseudo.apply_coe_eq_zero u; rw [heisenbergContactForm_apply, sub_eq_zero] at h0
    exact h0
  have hJu_eq : NormedSpace.fromTangentSpace p (heisenbergCRStructure.J p u).val =
      (-u.val.2.1, u.val.1, p.1 * u.val.1) := by
    have hz : (u.val.1 + Complex.I * u.val.2.1 : ℂ) • hZ0 p ∈ heisenbergCRStructure.subbundle p :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hre : TauCeti.realPart (TangentSpace J3 p)
        ((u.val.1 + Complex.I * u.val.2.1 : ℂ) • hZ0 p) = u.val := by
      apply (NormedSpace.fromTangentSpace p).injective
      rw [hZ0_re, NormedSpace.fromTangentSpace_apply]; ext <;> simp [hu_ker, mul_comm]
    have hJ := heisenbergCRStructure.J_realPart_of_mem_subbundle hz
    have heq : (⟨TauCeti.realPart (TangentSpace J3 p)
        ((u.val.1 + Complex.I * u.val.2.1 : ℂ) • hZ0 p),
        heisenbergCRStructure.realPart_mem_realSubbundle hz⟩ :
        heisenbergCRStructure.realSubbundle p) = u := Subtype.ext hre
    rw [heq] at hJ; rw [hJ, map_neg, hZ0_im]; ext <;> simp; ring
  have hlevi : leviForm heisenbergContactForm heisenbergCRStructure.toAlmostCRStructure p u u =
      (1 / 2 : ℝ) * (u.val.1 * u.val.1 + u.val.2.1 * u.val.2.1) := by
    rw [leviForm_def, heisenbergContactForm, TauCeti.mextDeriv_standardContactForm_apply,
      show (heisenbergCRStructure.J p u).val.1 = -u.val.2.1 from congrArg Prod.fst hJu_eq,
      show (heisenbergCRStructure.J p u).val.2.1 = u.val.1 from
        congrArg (fun q : H3 ↦ q.2.1) hJu_eq]; ring
  rw [hlevi]
  have hne : u.val.1 ≠ 0 ∨ u.val.2.1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hu; ext1
    apply (NormedSpace.fromTangentSpace p).injective
    rw [Submodule.coe_zero, map_zero, NormedSpace.fromTangentSpace_apply]
    exact Prod.ext h0.1 (Prod.ext h0.2 (by rw [hu_ker, h0.2, mul_zero]; rfl))
  rcases hne with ha | hb
  · nlinarith [mul_self_pos.mpr ha, mul_self_nonneg u.val.2.1]
  · nlinarith [mul_self_nonneg u.val.1, mul_self_pos.mpr hb]

end HeisenbergWitness

end CRGeometry
