module

public import PaperLib.Analysis.Quaternion.SliceRegular.Representation

import Mathlib.Analysis.Complex.RealDeriv

/-!
# Gentili--Struppa Extension Lemma for Quaternionic Slice-Regular Functions

This module develops the Gentili--Struppa Extension Lemma on top of
`PaperLib.Analysis.Quaternion.SliceRegular.Representation`, providing the canonical
representation-formula extension operator `Quaternion.sliceExtend` from a single complex slice
$\iota_I(\mathbb{C})$ to all of $\mathbb{H}$:

- **Canonical slice extension (`Quaternion.sliceExtend`)**: extends any slice datum
  $\varphi : \mathbb{C} \to \mathbb{H}$ along $I \in \mathbb{H}$ via the Gentili--Struppa formula
  $\mathrm{ext}_I(\varphi)(q) = \tfrac{1}{2}(\varphi(z) + \varphi(\bar{z})) +
  \tfrac{1}{2} I_q (I (\varphi(\bar{z}) - \varphi(z)))$, agreeing with $\varphi$ on
  $\iota_I(\mathbb{C})$ whenever $I \in \mathbb{S}$.
- **Extension Lemma**: any $\varphi : \mathbb{C} \to \mathbb{H}$ satisfying the
  Cullen--Cauchy--Riemann equation on $U_I$ (in particular, any orthogonal splitting
  $\iota_I \circ F + (\iota_I \circ G) J$ or single-slice holomorphic map $\iota_I \circ F$)
  extends via `Quaternion.sliceExtend` to a left slice-regular function on any axially symmetric
  domain $U$.
- **Norm bound and uniqueness**: the pointwise estimate
  $\|\mathrm{ext}_I(\varphi)(q)\| \le \|\varphi(z)\| + \|\varphi(\bar{z})\|$ gives the uniform
  factor-$2$ supremum bound on axially symmetric sets, and on axially symmetric slice domains the
  extension is the unique left slice-regular function extending $\varphi$ from $U_I$.

## Main declarations

- `Quaternion.sliceExtend`: canonical Gentili--Struppa extension operator from a slice to
  $\mathbb{H}$.
- `Quaternion.sliceExtend_sliceEmbed`: $\mathrm{ext}_I(\varphi)(\iota_I(z)) = \varphi(z)$ for
  $I \in \mathbb{S}$.
- `Quaternion.isLeftSliceRegularOn_sliceExtend`,
  `Quaternion.isLeftSliceRegularOn_sliceExtend_split`,
  `Quaternion.isLeftSliceRegularOn_sliceExtend_sliceEmbed`: Gentili--Struppa Extension Lemma.
- `Quaternion.norm_sliceExtend_le_add`, `Quaternion.norm_sliceExtend_le`: norm estimates for
  slice extensions.
- `Quaternion.sliceExtend_eqOn_of_isLeftSliceRegularOn`: uniqueness of the slice-regular
  extension on axially symmetric slice domains.

## References

* Michael Parfenov, *On Decompositions of H-holomorphic functions into quaternionic power
  series*, arXiv:2407.21474 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology PaperLib.Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### Gentili--Struppa extension operator and Extension Lemma -/

section SliceExtension

/-- Canonical Gentili--Struppa representation-formula extension of a slice function
$\varphi : \mathbb{C} \to \mathbb{H}$ along $I \in \mathbb{H}$ to all of $\mathbb{H}$:
$\mathrm{ext}_I(\varphi)(q) = \tfrac{1}{2}(\varphi(z) + \varphi(\bar{z})) +
\tfrac{1}{2} I_q (I (\varphi(\bar{z}) - \varphi(z)))$ where $z = \mathrm{Re}(q) +
i \|\mathrm{Im}(q)\|$ and $I_q = \|\mathrm{Im}(q)\|^{-1} \mathrm{Im}(q)$ (which vanishes on
$\mathbb{R}$). -/
noncomputable def sliceExtend (I : ℍ) (φ : ℂ → ℍ) (q : ℍ) : ℍ :=
  let z : ℂ := ⟨q.re, ‖q.im‖⟩
  let Iq : ℍ := ‖q.im‖⁻¹ • q.im
  (2⁻¹ : ℝ) • (φ z + φ (star z)) + (2⁻¹ : ℝ) • (Iq * (I * (φ (star z) - φ z)))

/-- Definitional unfolding of `Quaternion.sliceExtend`. -/
theorem sliceExtend_def (I : ℍ) (φ : ℂ → ℍ) (q : ℍ) :
    sliceExtend I φ q =
      (2⁻¹ : ℝ) • (φ ⟨q.re, ‖q.im‖⟩ + φ (star ⟨q.re, ‖q.im‖⟩)) +
        (2⁻¹ : ℝ) • ((‖q.im‖⁻¹ • q.im) * (I * (φ (star ⟨q.re, ‖q.im‖⟩) - φ ⟨q.re, ‖q.im‖⟩))) :=
  rfl

/-- Evaluation of `Quaternion.sliceExtend` at a real quaternion ($\mathrm{Im}(q) = 0$). -/
theorem sliceExtend_of_im_eq_zero {I : ℍ} {φ : ℂ → ℍ} {q : ℍ} (hq : q.im = 0) :
    sliceExtend I φ q = φ (q.re : ℂ) := by
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) = (q.re : ℂ) := Complex.ext rfl (by simp [hq])
  rw [sliceExtend_def, hz, hq]
  simp only [smul_zero, zero_mul, add_zero, Complex.star_def, Complex.conj_ofReal,
    ← two_smul ℝ, smul_smul]
  norm_num

/-- Along the real axis, `Quaternion.sliceExtend I φ` agrees with $\varphi$. -/
@[simp, grind =]
theorem sliceExtend_coe_real (I : ℍ) (φ : ℂ → ℍ) (t : ℝ) :
    sliceExtend I φ (t : ℍ) = φ (t : ℂ) := by
  simpa using sliceExtend_of_im_eq_zero (I := I) (φ := φ) (q := (t : ℍ)) (im_coe t)

/-- Extending a constant slice function produces the same constant everywhere on $\mathbb{H}$. -/
@[simp]
theorem sliceExtend_const (I : ℍ) (c q : ℍ) :
    sliceExtend I (fun _ ↦ c) q = c := by
  simp only [sliceExtend_def, sub_self, mul_zero, smul_zero, add_zero, ← two_smul ℝ, smul_smul]
  norm_num

/-- Evaluation of `Quaternion.sliceExtend I φ` along any complex slice $K \in \mathbb{S}$. -/
theorem sliceExtend_sliceEmbed_eq (I : ℍ) (φ : ℂ → ℍ) {K : ℍ}
    (hK : K ∈ imaginaryUnitSphere) (w : ℂ) :
    sliceExtend I φ (sliceEmbed K w) =
      (2⁻¹ : ℝ) • (φ w + φ (star w)) +
        (2⁻¹ : ℝ) • (K * (I * (φ (star w) - φ w))) := by
  have hpos : ∀ {L : ℍ}, L ∈ imaginaryUnitSphere → ∀ {u : ℂ}, 0 < u.im →
      sliceExtend I φ (sliceEmbed L u) =
        (2⁻¹ : ℝ) • (φ u + φ (star u)) +
          (2⁻¹ : ℝ) • (L * (I * (φ (star u) - φ u))) := by
    intro L hL u hu
    have him : (sliceEmbed L u).im = u.im • L := im_sliceEmbed hL u
    have hnorm : ‖(sliceEmbed L u).im‖ = u.im := by
      rw [him, norm_smul, norm_eq_one_of_mem_imaginaryUnitSphere hL, mul_one,
        Real.norm_eq_abs, abs_of_pos hu]
    have hcoord : (⟨(sliceEmbed L u).re, ‖(sliceEmbed L u).im‖⟩ : ℂ) = u :=
      Complex.ext (by simp [re_sliceEmbed hL]) (by simp [hnorm])
    have hunit : ‖(sliceEmbed L u).im‖⁻¹ • (sliceEmbed L u).im = L := by
      rw [hnorm, him, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
    rw [sliceExtend_def, hcoord, hunit]
  rcases lt_trichotomy w.im 0 with hwlt | hw0 | hwgt
  · have hsw : 0 < (star w).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    calc sliceExtend I φ (sliceEmbed K w)
        = sliceExtend I φ (sliceEmbed (-K) (star w)) := by rw [sliceEmbed_neg_left, star_star]
      _ = (2⁻¹ : ℝ) • (φ (star w) + φ (star (star w))) +
            (2⁻¹ : ℝ) • ((-K) * (I * (φ (star (star w)) - φ (star w)))) :=
          hpos (neg_mem_imaginaryUnitSphere_iff.mpr hK) hsw
      _ = (2⁻¹ : ℝ) • (φ w + φ (star w)) + (2⁻¹ : ℝ) • (K * (I * (φ (star w) - φ w))) := by
          rw [star_star, add_comm (φ (star w)) (φ w), ← neg_sub (φ (star w)) (φ w),
            mul_neg, neg_mul_neg]
  · have him0 : (sliceEmbed K w).im = 0 := by simp [im_sliceEmbed hK, hw0]
    have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw0])
    have hstar_w : star w = w := by rw [← hw_eq]; simp
    rw [sliceExtend_of_im_eq_zero him0, re_sliceEmbed hK, hw_eq, hstar_w, sub_self, mul_zero,
      mul_zero, smul_zero, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  · exact hpos hK hwgt

/-- On the reference slice $\iota_I(\mathbb{C})$ for $I \in \mathbb{S}$,
`Quaternion.sliceExtend I φ` recovers $\varphi$. -/
@[simp, grind =]
theorem sliceExtend_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (φ : ℂ → ℍ) (z : ℂ) :
    sliceExtend I φ (sliceEmbed I z) = φ z := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  rw [sliceExtend_sliceEmbed_eq I φ hI z, ← mul_assoc, hII, neg_one_mul, neg_sub, ← smul_add]
  have hsum : φ z + φ (star z) + (φ z - φ (star z)) = (2 : ℝ) • φ z := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

/-- Non-vacuity identity: extending $\iota_I$ along $I \in \mathbb{S}$ recovers the identity map
on $\mathbb{H}$. -/
theorem sliceExtend_sliceEmbed_id {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (q : ℍ) :
    sliceExtend I (sliceEmbed I) q = q := by
  obtain ⟨K, hK, hKq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  rw [← hKq, sliceExtend_sliceEmbed_eq I (sliceEmbed I) hK z]
  have h1 : sliceEmbed I z + sliceEmbed I (star z) = (2 : ℝ) • (z.re : ℍ) := by
    simp only [sliceEmbed_def, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_smul,
      two_smul]
    abel
  have h2 : sliceEmbed I (star z) - sliceEmbed I z = (-2 * z.im) • I := by
    simp only [sliceEmbed_def, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_smul]
    have : (-2 * z.im) • I = -(z.im • I) - z.im • I := by
      rw [neg_mul, neg_smul, two_mul, add_smul, neg_add_rev, sub_eq_add_neg]
    rw [this]
    abel
  rw [h1, h2, mul_smul_comm, hII, mul_smul_comm, smul_smul, smul_smul, mul_neg_one, smul_neg,
    ← neg_smul, sliceEmbed_def]
  have hhalf : (2⁻¹ : ℝ) * 2 = 1 := by norm_num
  have hhalf2 : -(2⁻¹ * (-2 * z.im)) = z.im := by ring
  rw [hhalf, hhalf2, one_smul]

private lemma ext_clm_complex_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : ℂ →L[ℝ] E} (h1 : L₁ 1 = L₂ 1) (hI : L₁ Complex.I = L₂ Complex.I) : L₁ = L₂ := by
  ext1 z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  rw [hz, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, hI]

private lemma hasFDerivAt_sliceRightMulCLM_of_cullen {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    {φ : ℂ → ℍ} {z : ℂ} (hdiff : DifferentiableAt ℝ φ z)
    (hcr : fderiv ℝ φ z 1 + I * fderiv ℝ φ z Complex.I = 0) :
    HasFDerivAt φ (sliceRightMulCLM I (fderiv ℝ φ z 1)) z := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  set b : ℍ := fderiv ℝ φ z 1
  have h1 : I * fderiv ℝ φ z Complex.I = -b := eq_neg_of_add_eq_zero_right hcr
  have hLI : fderiv ℝ φ z Complex.I = I * b := by
    calc fderiv ℝ φ z Complex.I
        = -((-1 : ℍ) * fderiv ℝ φ z Complex.I) := by simp
      _ = -(I * (I * fderiv ℝ φ z Complex.I)) := by rw [← mul_assoc, hII]
      _ = I * b := by rw [h1, mul_neg, neg_neg]
  have hL : fderiv ℝ φ z = sliceRightMulCLM I b :=
    ext_clm_complex_real (by simp [b]) (by simp [hLI])
  exact hL ▸ hdiff.hasFDerivAt

/-- **Gentili--Struppa Extension Lemma**: if $U \subseteq \mathbb{H}$ is axially symmetric,
$I \in \mathbb{S}$, and $\varphi : \mathbb{C} \to \mathbb{H}$ satisfies the
Cullen--Cauchy--Riemann equation at every $z \in U_I$, then `Quaternion.sliceExtend I φ` is left
slice regular on $U$. -/
theorem isLeftSliceRegularOn_sliceExtend {U : Set ℍ} (hsym : IsAxiallySymmetric U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {φ : ℂ → ℍ}
    (hφ : ∀ z ∈ slicePreimage I U,
      DifferentiableAt ℝ φ z ∧ fderiv ℝ φ z 1 + I * fderiv ℝ φ z Complex.I = 0) :
    IsLeftSliceRegularOn (sliceExtend I φ) U := by
  intro K hK w hw
  have hwI : w ∈ slicePreimage I U := (slicePreimage_eq_of_isAxiallySymmetric hsym hK hI) ▸ hw
  have hswI : star w ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hwI
  have hb₁ : HasFDerivAt φ (sliceRightMulCLM I (fderiv ℝ φ w 1)) w :=
    hasFDerivAt_sliceRightMulCLM_of_cullen hI (hφ w hwI).1 (hφ w hwI).2
  have hb₂ : HasFDerivAt φ (sliceRightMulCLM I (fderiv ℝ φ (star w) 1)) (star w) :=
    hasFDerivAt_sliceRightMulCLM_of_cullen hI (hφ (star w) hswI).1 (hφ (star w) hswI).2
  set ψ : ℂ → ℍ := fun u ↦ φ (star u)
  set Lφ : ℂ →L[ℝ] ℍ := sliceRightMulCLM I (fderiv ℝ φ w 1)
  set Lψ : ℂ →L[ℝ] ℍ :=
    (sliceRightMulCLM I (fderiv ℝ φ (star w) 1)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hψ_fd : HasFDerivAt ψ Lψ w := HasFDerivAt.comp w hb₂ Complex.conjCLE.hasFDerivAt
  have hα_fd : HasFDerivAt (fun u ↦ (2⁻¹ : ℝ) • (φ u + ψ u)) ((2⁻¹ : ℝ) • (Lφ + Lψ)) w :=
    (hb₁.add hψ_fd).const_smul (2⁻¹ : ℝ)
  have hβ_fd : HasFDerivAt (fun u ↦ (2⁻¹ : ℝ) • (K * (I * (ψ u - φ u))))
      ((2⁻¹ : ℝ) • ((ContinuousLinearMap.mul ℝ ℍ K).comp
        ((ContinuousLinearMap.mul ℝ ℍ I).comp (Lψ - Lφ)))) w := by
    have hsub : HasFDerivAt (fun u ↦ ψ u - φ u) (Lψ - Lφ) w := hψ_fd.sub hb₁
    have hIsub := (ContinuousLinearMap.mul ℝ ℍ I).hasFDerivAt.comp w hsub
    have hKIsub := (ContinuousLinearMap.mul ℝ ℍ K).hasFDerivAt.comp w hIsub
    exact hKIsub.const_smul (2⁻¹ : ℝ)
  set LK : ℂ →L[ℝ] ℍ :=
    (2⁻¹ : ℝ) • (Lφ + Lψ) +
      (2⁻¹ : ℝ) • ((ContinuousLinearMap.mul ℝ ℍ K).comp
        ((ContinuousLinearMap.mul ℝ ℍ I).comp (Lψ - Lφ)))
  have hsum_fd : HasFDerivAt
      (fun u : ℂ ↦ (2⁻¹ : ℝ) • (φ u + ψ u) + (2⁻¹ : ℝ) • (K * (I * (ψ u - φ u)))) LK w :=
    hα_fd.add hβ_fd
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  have hKK : K * K = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hK
  have hLK_eq : LK = sliceRightMulCLM K (LK 1) := by
    refine ext_clm_complex_real (by simp) ?_
    simp only [LK, Lφ, Lψ, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_one, Complex.conj_I, sliceRightMulCLM_apply, sliceEmbed_one, sliceEmbed_neg,
      sliceEmbed_I, one_mul, neg_mul]
    simp only [mul_add, mul_smul_comm, mul_sub, mul_neg, neg_mul, ← mul_assoc, hII, hKK,
      one_mul, neg_neg, sub_neg_eq_add, ← smul_add]
    exact congrArg ((2⁻¹ : ℝ) • ·) (by abel)
  exact ⟨LK 1, hasLeftSliceDerivAt_iff.mpr (hLK_eq ▸
    hsum_fd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
      sliceExtend_sliceEmbed_eq I φ hK u))⟩

/-- **Extension Lemma (orthogonal-splitting form)**: if $U \subseteq \mathbb{H}$ is open and
axially symmetric, $I, J \in \mathbb{S}$ satisfy $\langle I, J \rangle = 0$, and
$F, G : \mathbb{C} \to \mathbb{C}$ are holomorphic on $U_I$, then the slice extension of
$w \mapsto \iota_I(F(w)) + \iota_I(G(w)) J$ along $I$ is left slice regular on $U$. -/
theorem isLeftSliceRegularOn_sliceExtend_split {U : Set ℍ} (hopen : IsOpen U)
    (hsym : IsAxiallySymmetric U) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (slicePreimage I U))
    (hG : DifferentiableOn ℂ G (slicePreimage I U)) :
    IsLeftSliceRegularOn
      (sliceExtend I (fun w ↦ sliceEmbed I (F w) + sliceEmbed I (G w) * J)) U := by
  set φ : ℂ → ℍ := fun w ↦ sliceEmbed I (F w) + sliceEmbed I (G w) * J
  refine isLeftSliceRegularOn_sliceExtend hsym hI fun z hz ↦ ?_
  have hopenI : IsOpen (slicePreimage I U) := isOpen_slicePreimage I hopen
  have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hopenI.mem_nhds hz)
  have hGz : DifferentiableAt ℂ G z := hG.differentiableAt (hopenI.mem_nhds hz)
  have hslice : HasLeftSliceDerivAt (sliceExtend I φ) I z
      (sliceEmbed I (deriv F z) + sliceEmbed I (deriv G z) * J) :=
    (hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit hI hJ hIJ
      (fun w ↦ sliceExtend_sliceEmbed hI φ w)).mpr ⟨hFz.hasDerivAt, hGz.hasDerivAt⟩
  have hcr := (exists_hasLeftSliceDerivAt_iff_cullen_cauchy_riemann hI).mp ⟨_, hslice⟩
  have hfun : (fun w ↦ sliceExtend I φ (sliceEmbed I w)) = φ :=
    funext fun w ↦ sliceExtend_sliceEmbed hI φ w
  simpa [hfun] using hcr

/-- **Extension Lemma (single-slice form)**: if $U \subseteq \mathbb{H}$ is open and axially
symmetric, $I \in \mathbb{S}$, and $F : \mathbb{C} \to \mathbb{C}$ is holomorphic on $U_I$, then
`Quaternion.sliceExtend I (fun w ↦ sliceEmbed I (F w))` is left slice regular on $U$. -/
theorem isLeftSliceRegularOn_sliceExtend_sliceEmbed {U : Set ℍ} (hopen : IsOpen U)
    (hsym : IsAxiallySymmetric U) {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (slicePreimage I U)) :
    IsLeftSliceRegularOn (sliceExtend I (fun w ↦ sliceEmbed I (F w))) U := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  simpa using isLeftSliceRegularOn_sliceExtend_split hopen hsym hI hJ hIJ hF
    (differentiableOn_const (0 : ℂ))

/-- Pointwise norm estimate for `Quaternion.sliceExtend`:
$\|\mathrm{ext}_I(\varphi)(q)\| \le \|\varphi(z)\| + \|\varphi(\bar{z})\|$ where
$z = \mathrm{Re}(q) + i \|\mathrm{Im}(q)\|$. -/
theorem norm_sliceExtend_le_add {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    (φ : ℂ → ℍ) (q : ℍ) :
    ‖sliceExtend I φ q‖ ≤ ‖φ ⟨q.re, ‖q.im‖⟩‖ + ‖φ (star ⟨q.re, ‖q.im‖⟩)‖ := by
  obtain ⟨K, hK, hKq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  rw [← hKq, sliceExtend_sliceEmbed_eq I φ hK z]
  have h1 : ‖(2⁻¹ : ℝ) • (φ z + φ (star z))‖ ≤ (2⁻¹ : ℝ) * (‖φ z‖ + ‖φ (star z)‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have h2 : ‖(2⁻¹ : ℝ) • (K * (I * (φ (star z) - φ z)))‖ ≤
      (2⁻¹ : ℝ) * (‖φ (star z)‖ + ‖φ z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul,
      norm_eq_one_of_mem_imaginaryUnitSphere hK, norm_eq_one_of_mem_imaginaryUnitSphere hI,
      one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  linarith [norm_add_le ((2⁻¹ : ℝ) • (φ z + φ (star z)))
    ((2⁻¹ : ℝ) • (K * (I * (φ (star z) - φ z))))]

/-- Uniform supremum bound for `Quaternion.sliceExtend`: if $U \subseteq \mathbb{H}$ is axially
symmetric, $I \in \mathbb{S}$, and $\|\varphi(z)\| \le M$ on $U_I$, then
$\|\mathrm{ext}_I(\varphi)(q)\| \le 2 M$ for every $q \in U$. -/
theorem norm_sliceExtend_le {U : Set ℍ} (hsym : IsAxiallySymmetric U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {φ : ℂ → ℍ} {M : ℝ}
    (hM : ∀ z ∈ slicePreimage I U, ‖φ z‖ ≤ M) {q : ℍ} (hq : q ∈ U) :
    ‖sliceExtend I φ q‖ ≤ 2 * M := by
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hz : z ∈ slicePreimage I U := hsym hq (sliceEmbed_re_norm_im_mem_sAxialSphere hI q)
  have hsz : star z ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hz
  linarith [norm_sliceExtend_le_add hI φ q, hM z hz, hM (star z) hsz]

/-- **Uniqueness of slice extension**: if $f : \mathbb{H} \to \mathbb{H}$ is left slice regular on
an axially symmetric slice domain $U$ and $f(\iota_I(z)) = \varphi(z)$ for all $z \in U_I$, then
`Quaternion.sliceExtend I φ` agrees with $f$ on $U$. -/
theorem sliceExtend_eqOn_of_isLeftSliceRegularOn {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) {φ : ℂ → ℍ}
    (hφ : ∀ z ∈ slicePreimage I U, f (sliceEmbed I z) = φ z) :
    Set.EqOn (sliceExtend I φ) f U := by
  intro q hq
  obtain ⟨K, hK, hKq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hzK : z ∈ slicePreimage K U := by simpa [mem_slicePreimage_iff, z, hKq] using hq
  have hzI : z ∈ slicePreimage I U := (slicePreimage_eq_of_isAxiallySymmetric hsym hK hI) ▸ hzK
  have hszI : star z ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hzI
  rw [← hKq, sliceExtend_sliceEmbed_eq I φ hK z,
    leftSliceRegular_representation_formula hdom hsym hf hK hI hzK, hφ z hzI, hφ (star z) hszI]

end SliceExtension

end Quaternion
