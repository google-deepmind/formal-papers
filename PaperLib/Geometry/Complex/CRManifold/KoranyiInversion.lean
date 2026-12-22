/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.CRManifold.KoranyiCalculus

/-!
# Real CR Constancy and Korányi CR Inversion on `CRHeisenberg 1`

This module proves that every real-valued $C^2$ CR function on a preconnected open subset of
`CRHeisenberg 1` is constant, and develops the **Korányi CR inversion**
$\iota(z, t) = \bigl(-z / (t + i |z|^2),\; -t / (t^2 + |z|^4)\bigr)$ on `CRHeisenberg 1 \ {1}` as
an order-four smooth partial diffeomorphism and analytic CR map inverting `koranyiNorm` with
horizontal $(1, 0)$ derivative $(Z \iota_1)(p) = -\overline{u(p)} / u(p)^2$.

## Main definitions

- `CRHeisenberg.koranyiInversion`: the totalized Korányi CR inversion on `CRHeisenberg 1`.
- `CRHeisenberg.koranyiInversionPartialDiffeomorph`: `koranyiInversion` packaged as a `C^k`
  `PartialDiffeomorph` on `{1}ᶜ`.

## Main results

- `CRHeisenberg.is_const_of_contMDiffOn_two_crZBar1_eq_zero`: constancy of real-valued $C^2$ CR
  functions on preconnected open sets.
- `CRHeisenberg.complexPotential_koranyiInversion`, `CRHeisenberg.koranyiNorm_koranyiInversion`,
  `CRHeisenberg.koranyiInversion_koranyiInversion`, `CRHeisenberg.iterate_four_koranyiInversion`:
  algebraic and norm-inversion identities for Korányi inversion.
- `CRHeisenberg.contMDiffOn_koranyiInversion`, `CRHeisenberg.isAnalyticCRMapOn_koranyiInversion`,
  `CRHeisenberg.crZ1_zCoord_koranyiInversion`: smoothness, analytic CR map property, and $(1, 0)$
  CR derivative formula on `{1}ᶜ`.

## References

- A. Korányi and H. M. Reimann, *Quasiconformal mappings on the Heisenberg group*, Invent. Math.
  80 (1985), 309–338.
- A. Korányi and H. M. Reimann, *Foundations for the theory of quasiconformal mappings on the
  Heisenberg group*, Adv. Math. 111 (1995), 1–87.
- J. Cygan, *Subadditivity of homogeneous norms on certain nilpotent Lie groups*, Proc. Amer.
  Math. Soc. 83 (1981), 69–70.
- W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford University Press, 1999.
- L. Capogna, D. Danielli, S. D. Pauls, and J. T. Tyson, *An Introduction to the Heisenberg Group
  and the Sub-Riemannian Isoperimetric Problem*, Birkhäuser, 2007.
* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).

## Tags

Heisenberg group, CR manifold, Koranyi inversion, CR map
-/

public section

open Filter Function Topology
open scoped ContDiff Manifold

namespace CRHeisenberg

/-! ### Constancy of Real-Valued `C²` CR Functions on Connected Open Sets -/

section RealCRConstancy

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

private lemma euclid3_decomp (w : Euclid3) :
    w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by ext i; fin_cases i <;> simp

/-- Every real-valued $C^2$ function on a preconnected open set `U ⊆ CRHeisenberg 1` annihilated by
`crZBar1` is constant on `U`. -/
theorem is_const_of_contMDiffOn_two_crZBar1_eq_zero {U : Set (CRHeisenberg 1)}
    {f : CRHeisenberg 1 → ℝ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) 2 f U)
    (hcr : ∀ p ∈ U, crZBar1 (fun q ↦ (f q : ℂ)) p = 0) :
    ∀ p ∈ U, ∀ q ∈ U, f p = f q := by
  -- Step 1: Pass to Euclidean coordinates `V = euclidCoords 1 '' U` and check differentiability.
  let V : Set Euclid3 := euclidCoords 1 '' U
  have hV_open : IsOpen V := (euclidCoords 1).isOpenMap U hU
  have hV_conn : IsPreconnected V := hconn.image _ (euclidCoords 1).continuous.continuousOn
  let fE : Euclid3 → ℝ := f ∘ (euclidCoords 1).symm
  have hfE_diff : DifferentiableOn ℝ fE V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp
      (((hf.contMDiffAt (hU.mem_nhds hp)).of_le one_le_two).mdifferentiableAt
        one_ne_zero))).differentiableWithinAt
  -- Step 2: Vanishing of `crZBar1` and real-valuedness imply `crZ1`, `vertTC`, `leftXC`, `leftYC`
  -- all vanish, hence `fderiv ℝ fE` vanishes on `V`.
  have hfE_zero : V.EqOn (fderiv ℝ fE) 0 := by
    rintro _ ⟨p, hp, rfl⟩
    have hf2 : ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) 2 f p := hf.contMDiffAt (hU.mem_nhds hp)
    have hfC2 : ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 (fun q ↦ (f q : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.of_le le_top).contMDiff.contMDiffAt.comp p hf2
    have hzb_ev : crZBar1 (fun q ↦ (f q : ℂ)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
      eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hcr q hq
    have hz_ev : crZ1 (fun q ↦ (f q : ℂ)) =ᶠ[𝓝 p] fun _ ↦ 0 :=
      eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ by
        have hs := star_crZBar1 (fun r ↦ (f r : ℂ)) q
        rw [hcr q hq, star_zero] at hs; simpa using hs.symm
    have hcomm := crZ1_crZBar1_sub_crZBar1_crZ1 hfC2
    rw [crZ1_def, Filter.EventuallyEq.crZ_eq hzb_ev 0, crZBar1_def,
      Filter.EventuallyEq.crZBar_eq hz_ev 0, crZ_const, crZBar_const, sub_self] at hcomm
    have hT0 : vertTC (fun q ↦ (f q : ℂ)) p = 0 :=
      (mul_eq_zero.mp hcomm.symm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hX0 : leftXC 0 (fun q ↦ (f q : ℂ)) p = 0 := by
      rw [leftXC_eq_crZ_add_crZBar, crZ_eq_crZ1, crZBar_eq_crZBar1, hz_ev.self_of_nhds,
        hcr p hp, add_zero]
    have hY0 : leftYC 0 (fun q ↦ (f q : ℂ)) p = 0 := by
      rw [leftYC_eq_I_mul_crZ_sub_crZBar, crZ_eq_crZ1, crZBar_eq_crZBar1, hz_ev.self_of_nhds,
        hcr p hp, sub_self, mul_zero]
    have hfC1 := (hfC2.of_le one_le_two).mdifferentiableAt one_ne_zero
    have hdfE := (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp
      ((hf2.of_le one_le_two).mdifferentiableAt one_ne_zero)
    have hC_fderiv : ∀ w : Euclid3,
        fderiv ℝ ((fun q : CRHeisenberg 1 ↦ (f q : ℂ)) ∘ (euclidCoords 1).symm)
          (euclidCoords 1 p) w = (fderiv ℝ fE (euclidCoords 1 p) w : ℂ) := fun w ↦ by
      rw [show (fun q : CRHeisenberg 1 ↦ (f q : ℂ)) ∘ (euclidCoords 1).symm =
        Complex.ofRealCLM ∘ fE from rfl,
        (Complex.ofRealCLM.hasFDerivAt.comp _ hdfE.hasFDerivAt).fderiv]; rfl
    have he2 : fderiv ℝ fE (euclidCoords 1 p) (EuclideanSpace.single 2 1) = 0 :=
      Complex.ofReal_injective <| by
        rw [← hC_fderiv, ← vertTC_eq_fderiv_euclidCoords hfC1, hT0, Complex.ofReal_zero]
    have he0 : fderiv ℝ fE (euclidCoords 1 p) (EuclideanSpace.single 0 1) = 0 :=
      Complex.ofReal_injective <| by
        have hx := leftXC_zero_eq_fderiv_euclidCoords hfC1
        rw [hX0, hC_fderiv, hC_fderiv, he2, Complex.ofReal_zero, mul_zero, add_zero] at hx
        exact hx.symm.trans Complex.ofReal_zero.symm
    have he1 : fderiv ℝ fE (euclidCoords 1 p) (EuclideanSpace.single 1 1) = 0 :=
      Complex.ofReal_injective <| by
        have hy := leftYC_zero_eq_fderiv_euclidCoords hfC1
        rw [hY0, hC_fderiv, hC_fderiv, he2, Complex.ofReal_zero, mul_zero, sub_zero] at hy
        exact hy.symm.trans Complex.ofReal_zero.symm
    ext w
    rw [euclid3_decomp w, map_add, map_add, map_smul, map_smul, map_smul, he0, he1, he2]; simp
  -- Step 3: Conclude `fE` is constant on the preconnected open set `V`.
  intro p hp q hq
  simpa [fE] using hV_open.is_const_of_fderiv_eq_zero hV_conn hfE_diff hfE_zero
    ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

end RealCRConstancy

/-! ### Korányi CR Inversion on `CRHeisenberg 1 \ {1}` -/

section KoranyiInversion

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-- The **Korányi CR inversion**
$\iota(z, t) = \bigl(-z / (t + i |z|^2),\; -t / (t^2 + |z|^4)\bigr)$ on `CRHeisenberg 1`. -/
@[expose] noncomputable def koranyiInversion (p : CRHeisenberg 1) : CRHeisenberg 1 :=
  mk1 (-p.zCoord / p.complexPotential) (-p.vert / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4))

/-- Definitional unfolding of `CRHeisenberg.koranyiInversion`. -/
theorem koranyiInversion_def (p : CRHeisenberg 1) :
    koranyiInversion p =
      mk1 (-p.zCoord / p.complexPotential) (-p.vert / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4)) := rfl

@[simp, grind =] theorem zCoord_koranyiInversion (p : CRHeisenberg 1) :
    (koranyiInversion p).zCoord = -p.zCoord / p.complexPotential := by simp [koranyiInversion_def]

@[simp, grind =] theorem vert_koranyiInversion (p : CRHeisenberg 1) :
    (koranyiInversion p).vert = -p.vert / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) := by
  simp [koranyiInversion_def]

@[simp, grind =] theorem koranyiInversion_one : koranyiInversion 1 = 1 := by apply ext1 <;> simp

/-- Under Korányi inversion, `(koranyiInversion p).complexPotential = -(p.complexPotential)⁻¹`. -/
@[simp, grind =] theorem complexPotential_koranyiInversion (p : CRHeisenberg 1) :
    (koranyiInversion p).complexPotential = -(p.complexPotential)⁻¹ := by
  have hw_sq : ‖-p.zCoord / p.complexPotential‖ ^ 2 =
      ‖p.zCoord‖ ^ 2 / Complex.normSq p.complexPotential := by
    rw [norm_div, norm_neg, div_pow, Complex.sq_norm p.complexPotential]
  rw [complexPotential_def, zCoord_koranyiInversion, vert_koranyiInversion, hw_sq,
    ← normSq_complexPotential p, Complex.inv_def]
  apply Complex.ext <;> simp [div_eq_mul_inv, sq]

@[simp, grind =] theorem koranyiInversion_eq_one_iff {p : CRHeisenberg 1} :
    koranyiInversion p = 1 ↔ p = 1 := by
  rw [← complexPotential_eq_zero_iff, complexPotential_koranyiInversion, neg_eq_zero, inv_eq_zero,
    complexPotential_eq_zero_iff]

/-- `koranyiInversion` maps `{1}ᶜ` into `{1}ᶜ`. -/
theorem koranyiInversion_ne_one {p : CRHeisenberg 1} (hp : p ≠ 1) : koranyiInversion p ≠ 1 :=
  mt koranyiInversion_eq_one_iff.mp hp

/-- Korányi inversion inverts `koranyiNorm`:
`koranyiNorm (koranyiInversion p) = (koranyiNorm p)⁻¹`. -/
theorem koranyiNorm_koranyiInversion (p : CRHeisenberg 1) :
    koranyiNorm (koranyiInversion p) = (koranyiNorm p)⁻¹ := by
  have hnorm : ∀ q : CRHeisenberg 1, koranyiNorm q = √‖q.complexPotential‖ := fun q ↦ by
    rw [koranyiNorm_eq_zCoord, show ‖q.complexPotential‖ = √(q.vert ^ 2 + ‖q.zCoord‖ ^ 4) by
      rw [Complex.norm_def, normSq_complexPotential], add_comm]
  rw [hnorm, hnorm, complexPotential_koranyiInversion, norm_neg, norm_inv, Real.sqrt_inv]

/-- Applying `koranyiInversion` twice equals `dilation (-1)` (`(z, t) ↦ (-z, t)`). -/
@[simp, grind =] theorem koranyiInversion_koranyiInversion (p : CRHeisenberg 1) :
    koranyiInversion (koranyiInversion p) = dilation (-1) p := by
  by_cases hp : p = 1
  · subst hp; simp
  · have hu : p.complexPotential ≠ 0 := mt complexPotential_eq_zero_iff.mp hp
    apply ext1
    · rw [zCoord_koranyiInversion, zCoord_koranyiInversion, complexPotential_koranyiInversion,
        zCoord_dilation]
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      field_simp [hu]
    · have hre := congrArg Complex.re (complexPotential_koranyiInversion (koranyiInversion p))
      rw [complexPotential_re, complexPotential_koranyiInversion, neg_inv, neg_neg, inv_inv] at hre
      simpa using hre

/-- `koranyiInversion` commutes with `dilation (-1)`. -/
theorem koranyiInversion_dilation_neg_one (p : CRHeisenberg 1) :
    koranyiInversion (dilation (-1) p) = dilation (-1) (koranyiInversion p) := by
  have hcp : (dilation (-1) p).complexPotential = p.complexPotential := by
    simp [complexPotential_def]
  exact ext1 (by simp [hcp, neg_div]) (by simp)

@[simp, grind =] theorem koranyiInversion_dilation_neg_one_koranyiInversion (p : CRHeisenberg 1) :
    koranyiInversion (dilation (-1) (koranyiInversion p)) = p := by
  rw [← koranyiInversion_dilation_neg_one, koranyiInversion_koranyiInversion, dilation_dilation]
  norm_num

/-- `koranyiInversion` has order four on `CRHeisenberg 1`. -/
@[simp] theorem iterate_four_koranyiInversion (p : CRHeisenberg 1) :
    (koranyiInversion^[4]) p = p := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    koranyiInversion_koranyiInversion, dilation_dilation]; norm_num

/-- `koranyiInversion` is $C^k$ on `{1}ᶜ` for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiffOn_koranyiInversion {k : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) k koranyiInversion {1}ᶜ := fun p hp ↦ by
  have hu : p.complexPotential ≠ 0 := mt complexPotential_eq_zero_iff.mp hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hEq : koranyiInversion = (complexProdDiffeomorph k).symm ∘
      fun q : CRHeisenberg 1 ↦ (-q.zCoord * (q.complexPotential)⁻¹,
        (-(q.complexPotential)⁻¹).re) := by
    funext q; apply ext1
    · simp [div_eq_mul_inv]
    · dsimp only [Function.comp_apply]
      rw [complexProdDiffeomorph_symm_apply, vert_mk1, ← complexPotential_koranyiInversion,
        complexPotential_re]
  rw [hEq]
  refine (complexProdDiffeomorph k).symm.contMDiffAt.comp p ?_
  rw [contMDiffAt_iff_contDiffAt_complexProd]
  have hz := (contMDiffAt_iff_contDiffAt_complexProd (p := p)).mp
    (contMDiff_zCoord (k := k)).contMDiffAt
  have hcp := (contMDiffAt_iff_contDiffAt_complexProd (p := p)).mp
    (contMDiff_complexPotential (k := k)).contMDiffAt
  have hinv := hcp.inv (by simpa using hu)
  exact ((hz.neg).mul hinv).prodMk (Complex.reCLM.contDiff.contDiffAt.comp _ hinv.neg)

private lemma contMDiff_dilation (r : ℝ) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) k (dilation r : CRHeisenberg 1 → CRHeisenberg 1) :=
  fun p ↦ by
    rw [show (dilation r : CRHeisenberg 1 → CRHeisenberg 1) = (complexProdDiffeomorph k).symm ∘
      fun q : CRHeisenberg 1 ↦ (r • q.zCoord, r ^ 2 * q.vert) by funext q; apply ext1 <;> simp]
    refine (complexProdDiffeomorph k).symm.contMDiffAt.comp p ?_
    rw [contMDiffAt_iff_contDiffAt_complexProd, show (fun zt : ℂ × ℝ ↦
        (r • (mk1 zt.1 zt.2).zCoord, r ^ 2 * (mk1 zt.1 zt.2).vert)) =
        fun zt : ℂ × ℝ ↦ ((r : ℂ) * zt.1, r ^ 2 * zt.2) by funext zt; simp [Complex.real_smul]]
    exact ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt

/-- `koranyiInversion` bundled as a `C^k` `PartialDiffeomorph` of `CRHeisenberg 1` on `{1}ᶜ`. -/
@[expose] noncomputable def koranyiInversionPartialDiffeomorph (k : ℕ∞ω) :
    PartialDiffeomorph 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) (CRHeisenberg 1) (CRHeisenberg 1) k where
  toFun := koranyiInversion
  invFun q := koranyiInversion (dilation (-1) q)
  source := {1}ᶜ
  target := {1}ᶜ
  map_source' _ hp := koranyiInversion_ne_one hp
  map_target' _ hq := koranyiInversion_ne_one fun h1 ↦ hq <| by
    simpa [dilation_dilation] using congrArg (dilation (-1)) h1
  left_inv' _ _ := by
    rw [koranyiInversion_dilation_neg_one, koranyiInversion_koranyiInversion, dilation_dilation]
    norm_num
  right_inv' _ _ := by rw [koranyiInversion_koranyiInversion, dilation_dilation]; norm_num
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun := contMDiffOn_koranyiInversion
  contMDiffOn_invFun := by
    exact contMDiffOn_koranyiInversion.comp (contMDiff_dilation (-1)).contMDiffOn
      fun _ hq h1 ↦ hq (by simpa [dilation_dilation] using congrArg (dilation (-1)) h1)

@[simp] theorem koranyiInversionPartialDiffeomorph_source (k : ℕ∞ω) :
    (koranyiInversionPartialDiffeomorph k).source = {1}ᶜ := rfl

@[simp] theorem koranyiInversionPartialDiffeomorph_target (k : ℕ∞ω) :
    (koranyiInversionPartialDiffeomorph k).target = {1}ᶜ := rfl

@[simp] theorem koranyiInversionPartialDiffeomorph_apply (k : ℕ∞ω) (p : CRHeisenberg 1) :
    koranyiInversionPartialDiffeomorph k p = koranyiInversion p := rfl

@[simp] theorem koranyiInversionPartialDiffeomorph_symm_apply (k : ℕ∞ω) (p : CRHeisenberg 1) :
    (koranyiInversionPartialDiffeomorph k).symm p = koranyiInversion (dilation (-1) p) := rfl

private lemma mdiff_neg_zCoord (p : CRHeisenberg 1) :
    MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) (fun q : CRHeisenberg 1 ↦ -q.zCoord) p := by
  rw [mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)]
  exact ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp
    ((contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p)).neg

/-- `koranyiInversion` is an analytic CR map on `{1}ᶜ`. -/
theorem isAnalyticCRMapOn_koranyiInversion : IsAnalyticCRMapOn {1}ᶜ koranyiInversion := by
  refine ⟨contMDiffOn_koranyiInversion, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hu : p.complexPotential ≠ 0 := mt complexPotential_eq_zero_iff.mp hp
    have hdu := (contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
    rw [show zCoord ∘ koranyiInversion = fun q ↦ -q.zCoord / q.complexPotential from
      funext zCoord_koranyiInversion, crZBar1_div (mdiff_neg_zCoord p) hdu hu, crZBar1_def,
      crZBar_neg 0, crZBar_eq_crZBar1, crZBar1_zCoord, crZBar1_complexPotential]; simp
  · have hu : p.complexPotential ≠ 0 := mt complexPotential_eq_zero_iff.mp hp
    have hdu := (contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
    rw [show complexPotential ∘ koranyiInversion = fun q ↦ -(q.complexPotential)⁻¹ from
      funext complexPotential_koranyiInversion, crZBar1_def, crZBar_neg 0,
      crZBar_inv 0 hdu hu, crZBar_eq_crZBar1, crZBar1_complexPotential]; simp

/-- Horizontal `(1, 0)` CR derivative of `koranyiInversion` at `p ≠ 1`:
`crZ1 (zCoord ∘ koranyiInversion) p = -star p.complexPotential / p.complexPotential ^ 2`. -/
theorem crZ1_zCoord_koranyiInversion {p : CRHeisenberg 1} (hp : p ≠ 1) :
    crZ1 (zCoord ∘ koranyiInversion) p = -star p.complexPotential / p.complexPotential ^ 2 := by
  have hu : p.complexPotential ≠ 0 := mt complexPotential_eq_zero_iff.mp hp
  have hdu := (contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
  rw [show zCoord ∘ koranyiInversion = fun q ↦ -q.zCoord / q.complexPotential from
    funext zCoord_koranyiInversion, crZ1_div (mdiff_neg_zCoord p) hdu hu, crZ1_def, crZ_neg 0,
    crZ_eq_crZ1, crZ1_zCoord, crZ1_complexPotential]
  congr 1
  have hcp := complexPotential_eq_vert_add_mul_conj p
  have hscp : star p.complexPotential = (p.vert : ℂ) - Complex.I * (p.zCoord * star p.zCoord) := by
    rw [hcp]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj]; ring
  rw [hscp, hcp]; ring

end KoranyiInversion

end CRHeisenberg
