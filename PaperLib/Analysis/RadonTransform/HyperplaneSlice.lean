module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Hyperplane Radon Transforms, Backprojection Duality, and Fourier Slice Projections

This module develops orthogonal hyperplanes $H_\omega = (\mathbb{R}\omega)^\perp \le \mathbb{R}^n$,
the measure-preserving orthogonal slice decomposition, the hyperplane Radon transform
$R f(\omega, s)$, antipodal symmetry, planar perpendicular line reductions and the open unit-disk
chord profile, $L^1$ slice contractivity, the Slice Fubini theorem, spherical backprojection
$R^* \varrho$ and adjoint duality, the Fourier slice projection identity in unitary and
angular-frequency conventions, and the Radon slice factorization of the continuous ridgelet
transform.

## Main declarations

- `MeasureTheory.orthogonalHyperplane`, `MeasureTheory.orthogonalSliceLinearEquiv`,
  `MeasureTheory.orthogonalSliceEquiv`, `MeasureTheory.orthogonalSliceMeasurableEquiv`,
  `MeasureTheory.integral_comp_orthogonalSlice`: orthogonal hyperplane geometry, measure-preserving
  slice decompositions, and Slice Fubini integration.
- `MeasureTheory.radonTransform`, `MeasureTheory.perpUnit2`,
  `MeasureTheory.orthogonalHyperplaneEquivReal`,
  `MeasureTheory.radonTransform_indicator_unitBall_two`, `MeasureTheory.dualRadonTransform`:
  hyperplane Radon transform, planar unit-disk chord profile, and spherical backprojection duality.
- `MeasureTheory.angularFourier1D`, `MeasureTheory.angularFourierEuclidean`,
  `MeasureTheory.fourier_radonTransform`, `MeasureTheory.angularFourier1D_radonTransform`,
  `MeasureTheory.ridgeletTransform`: Fourier slice projection and continuous ridgelet factorization.

## References

* Sombuddha Bhattacharyya, Tuhin Mondal, Suman Kumar Sahoo, *The Momentum Light Ray Transform*,
  arXiv:2510.18450 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section HyperplaneRadonProjection

open InnerProductSpace Module
open scoped Pointwise

variable {n : ℕ}

/-- The orthogonal hyperplane $H_u = (\mathbb{R} \cdot u)^\perp =
\{y \in \mathbb{R}^n \mid \langle y, u \rangle = 0\}$ perpendicular to $u \in \mathbb{R}^n$. -/
noncomputable def orthogonalHyperplane (u : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ u)ᗮ

/-- Definitional unfolding of `MeasureTheory.orthogonalHyperplane`. -/
lemma orthogonalHyperplane_def (u : EuclideanSpace ℝ (Fin n)) :
    orthogonalHyperplane u = (ℝ ∙ u)ᗮ := rfl

/-- Membership in `orthogonalHyperplane`: $y \in H_u \iff \langle y, u \rangle = 0$. -/
@[simp, grind =] theorem mem_orthogonalHyperplane_iff (u y : EuclideanSpace ℝ (Fin n)) :
    y ∈ orthogonalHyperplane u ↔ ⟪y, u⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left

/-- Reversing the normal direction leaves the orthogonal hyperplane $H_{-u} = H_u$ invariant. -/
@[simp] theorem orthogonalHyperplane_neg (u : EuclideanSpace ℝ (Fin n)) :
    orthogonalHyperplane (-u) = orthogonalHyperplane u := by
  ext y; simp [inner_neg_right]

/-- Canonical $\mathbb{R}$-linear isometric equivalence $H_{-u} \simeq_{\ell i}[\mathbb{R}] H_u$
acting as the identity on ambient vectors in $\mathbb{R}^n$. -/
noncomputable def orthogonalHyperplaneNegEquiv (u : EuclideanSpace ℝ (Fin n)) :
    ↥(orthogonalHyperplane (-u)) ≃ₗᵢ[ℝ] ↥(orthogonalHyperplane u) where
  toFun y := ⟨y.val, orthogonalHyperplane_neg u ▸ y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val, (orthogonalHyperplane_neg u).symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Definitional unfolding of `MeasureTheory.orthogonalHyperplaneNegEquiv` on ambient vectors. -/
lemma orthogonalHyperplaneNegEquiv_def (u : EuclideanSpace ℝ (Fin n)) :
    (fun y ↦ (orthogonalHyperplaneNegEquiv u y : EuclideanSpace ℝ (Fin n))) = Subtype.val := rfl

/-- Ambient vector evaluation of `MeasureTheory.orthogonalHyperplaneNegEquiv`. -/
@[simp, grind =] theorem orthogonalHyperplaneNegEquiv_apply (u : EuclideanSpace ℝ (Fin n))
    (y : ↥(orthogonalHyperplane (-u))) :
    (orthogonalHyperplaneNegEquiv u y : EuclideanSpace ℝ (Fin n)) = y.val := rfl

/-- Ambient vector evaluation of the inverse of `MeasureTheory.orthogonalHyperplaneNegEquiv`. -/
@[simp, grind =] theorem orthogonalHyperplaneNegEquiv_symm_apply (u : EuclideanSpace ℝ (Fin n))
    (y : ↥(orthogonalHyperplane u)) :
    ((orthogonalHyperplaneNegEquiv u).symm y : EuclideanSpace ℝ (Fin n)) = y.val := rfl

/-- For any unit vector $u \in \mathbb{R}^n$ ($\|u\| = 1$) and $x \in \mathbb{R}^n$, the residual
$x - \langle x, u \rangle u$ lies in $H_u$. -/
theorem sub_inner_smul_mem_orthogonalHyperplane (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    x - ⟪x, u⟫_ℝ • u ∈ orthogonalHyperplane u := by
  rw [mem_orthogonalHyperplane_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]

/-- For a unit vector $u \in \mathbb{R}^n$ ($\|u\| = 1$), $s \in \mathbb{R}$, and $y \in H_u$, the
inner product $\langle s u + y, u \rangle$ recovers $s$. -/
@[simp] theorem inner_smul_add_orthogonalHyperplane (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (s : ℝ) (y : ↥(orthogonalHyperplane u)) :
    ⟪s • u + y.val, u⟫_ℝ = s := by
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu,
    one_pow, mul_one, (mem_orthogonalHyperplane_iff u y.val).mp y.property, add_zero]

/-- Isometric slice equivalence $\mathbb{R} \oplus_2 H_u \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$
sending $(s, y) \mapsto s u + y$ for unit $u \in \mathbb{R}^n$. -/
noncomputable def orthogonalSliceLinearEquiv (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × orthogonalHyperplane u) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun sy := (WithLp.ofLp sy).1 • u + (WithLp.ofLp sy).2.val
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Submodule.coe_smul_of_tower, mul_smul, RingHom.id_apply, smul_add]
  invFun x := WithLp.toLp 2
    (⟪x, u⟫_ℝ, ⟨x - ⟪x, u⟫_ℝ • u, sub_inner_smul_mem_orthogonalHyperplane u hu x⟩)
  left_inv sy := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (inner_smul_add_orthogonalHyperplane u hu _ _) (Subtype.ext ?_)
    dsimp only; rw [inner_smul_add_orthogonalHyperplane u hu, add_sub_cancel_left]
  right_inv x := by simp
  norm_map' sy := by
    have h_orth : ⟪(WithLp.ofLp sy).1 • u, (WithLp.ofLp sy).2.val⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        (mem_orthogonalHyperplane_iff u _).mp (WithLp.ofLp sy).2.property, mul_zero]
    have h1 : ‖(WithLp.ofLp sy).1 • u + (WithLp.ofLp sy).2.val‖ ^ 2 =
        ‖(WithLp.ofLp sy).1‖ ^ 2 + ‖(WithLp.ofLp sy).2‖ ^ 2 := by
      rw [norm_add_sq_real, h_orth, mul_zero, add_zero, norm_smul, hu, mul_one, Submodule.norm_coe]
    have h2 : ‖sy‖ ^ 2 = ‖(WithLp.ofLp sy).1‖ ^ 2 + ‖(WithLp.ofLp sy).2‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (x := sy)
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (h1.trans h2.symm)

/-- Function-level unfolding of `MeasureTheory.orthogonalSliceLinearEquiv`. -/
lemma orthogonalSliceLinearEquiv_def (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (orthogonalSliceLinearEquiv u hu :
      WithLp 2 (ℝ × orthogonalHyperplane u) → EuclideanSpace ℝ (Fin n)) =
      fun sy ↦ (WithLp.ofLp sy).1 • u + (WithLp.ofLp sy).2.val := rfl

/-- Pointwise evaluation of `MeasureTheory.orthogonalSliceLinearEquiv`. -/
@[simp, grind =]
theorem orthogonalSliceLinearEquiv_apply (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (sy : WithLp 2 (ℝ × orthogonalHyperplane u)) :
    orthogonalSliceLinearEquiv u hu sy = (WithLp.ofLp sy).1 • u + (WithLp.ofLp sy).2.val := rfl

/-- Pointwise evaluation of the inverse of `MeasureTheory.orthogonalSliceLinearEquiv`. -/
@[simp, grind =]
theorem orthogonalSliceLinearEquiv_symm_apply (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp ((orthogonalSliceLinearEquiv u hu).symm x) =
      (⟪x, u⟫_ℝ, ⟨x - ⟪x, u⟫_ℝ • u, sub_inner_smul_mem_orthogonalHyperplane u hu x⟩) := rfl

/-- Continuous $\mathbb{R}$-linear orthogonal slice equivalence
$(\mathbb{R} \times H_u) \simeq_L[\mathbb{R}] \mathbb{R}^n$ sending $(s, y) \mapsto s u + y$. -/
noncomputable def orthogonalSliceEquiv (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (ℝ × orthogonalHyperplane u) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (orthogonalHyperplane u)).symm.trans
    (orthogonalSliceLinearEquiv u hu).toContinuousLinearEquiv

/-- Definitional unfolding of `MeasureTheory.orthogonalSliceEquiv`. -/
lemma orthogonalSliceEquiv_def (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    orthogonalSliceEquiv u hu =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (orthogonalHyperplane u)).symm.trans
        (orthogonalSliceLinearEquiv u hu).toContinuousLinearEquiv := rfl

/-- Pointwise evaluation of `MeasureTheory.orthogonalSliceEquiv`. -/
@[simp, grind =] theorem orthogonalSliceEquiv_apply (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (sy : ℝ × orthogonalHyperplane u) :
    orthogonalSliceEquiv u hu sy = sy.1 • u + sy.2.val := rfl

/-- Pointwise evaluation of the inverse of `MeasureTheory.orthogonalSliceEquiv`. -/
@[simp, grind =]
theorem orthogonalSliceEquiv_symm_apply (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (orthogonalSliceEquiv u hu).symm x =
      (⟪x, u⟫_ℝ, ⟨x - ⟪x, u⟫_ℝ • u, sub_inner_smul_mem_orthogonalHyperplane u hu x⟩) := rfl

/-- Measurable orthogonal slice equivalence $(\mathbb{R} \times H_u) \simeq_m \mathbb{R}^n$ sending
$(s, y) \mapsto s u + y$. -/
noncomputable def orthogonalSliceMeasurableEquiv (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (ℝ × orthogonalHyperplane u) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.toLp 2 (ℝ × orthogonalHyperplane u)).trans
    (orthogonalSliceLinearEquiv u hu).toHomeomorph.toMeasurableEquiv

/-- Definitional unfolding of `MeasureTheory.orthogonalSliceMeasurableEquiv`. -/
lemma orthogonalSliceMeasurableEquiv_def (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    orthogonalSliceMeasurableEquiv u hu =
      (MeasurableEquiv.toLp 2 (ℝ × orthogonalHyperplane u)).trans
        (orthogonalSliceLinearEquiv u hu).toHomeomorph.toMeasurableEquiv := rfl

/-- Pointwise evaluation of `MeasureTheory.orthogonalSliceMeasurableEquiv`. -/
@[simp, grind =]
theorem orthogonalSliceMeasurableEquiv_apply (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (sy : ℝ × orthogonalHyperplane u) :
    orthogonalSliceMeasurableEquiv u hu sy = sy.1 • u + sy.2.val := rfl

/-- Pointwise evaluation of the inverse of `MeasureTheory.orthogonalSliceMeasurableEquiv`. -/
@[simp, grind =]
theorem orthogonalSliceMeasurableEquiv_symm_apply (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (orthogonalSliceMeasurableEquiv u hu).symm x =
      (⟪x, u⟫_ℝ, ⟨x - ⟪x, u⟫_ℝ • u, sub_inner_smul_mem_orthogonalHyperplane u hu x⟩) := rfl

/-- The orthogonal slice bijection $\mathbb{R} \times H_u \simeq_m \mathbb{R}^n$ preserves
Lebesgue product volume and $n$-dimensional Lebesgue volume. -/
theorem measurePreserving_orthogonalSliceMeasurableEquiv
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    MeasurePreserving (orthogonalSliceMeasurableEquiv u hu) (volume.prod volume) volume :=
  (WithLp.volume_preserving_toLp ℝ ↥(orthogonalHyperplane u)).trans
    (orthogonalSliceLinearEquiv u hu).measurePreserving

private lemma integrable_comp_orthogonalSliceMeasurableEquiv {E : Type*} [NormedAddCommGroup E]
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : Integrable f volume) :
    Integrable (fun sy : ℝ × ↥(orthogonalHyperplane u) ↦
      f (orthogonalSliceMeasurableEquiv u hu sy)) (volume.prod volume) :=
  ((measurePreserving_orthogonalSliceMeasurableEquiv u hu).integrable_comp_emb
    (orthogonalSliceMeasurableEquiv u hu).measurableEmbedding).mpr hf

/-- For any unit vector $u \in \mathbb{R}^n$ ($\|u\| = 1$) and Bochner integrable
$f : \mathbb{R}^n \to E$, for almost every $s \in \mathbb{R}$ the hyperplane slice
$y \mapsto f(s u + y)$ is Bochner integrable on $H_u$. -/
theorem ae_integrable_comp_orthogonalSlice {E : Type*} [NormedAddCommGroup E]
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f volume) :
    ∀ᵐ s : ℝ ∂volume, Integrable (fun y : ↥(orthogonalHyperplane u) ↦ f (s • u + y.val)) volume :=
  (integrable_comp_orthogonalSliceMeasurableEquiv u hu hf).prod_right_ae

/-- For any unit vector $u \in \mathbb{R}^n$ ($\|u\| = 1$) and Bochner integrable
$f : \mathbb{R}^n \to E$, the slice integral $s \mapsto \int_{H_u} f(s u + y)\,dy$ is Bochner
integrable on $\mathbb{R}$. -/
theorem integrable_comp_orthogonalSlice_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f volume) :
    Integrable (fun s : ℝ ↦ ∫ y : ↥(orthogonalHyperplane u), f (s • u + y.val)) volume :=
  (integrable_comp_orthogonalSliceMeasurableEquiv u hu hf).integral_prod_left

/-- For any unit vector $u \in \mathbb{R}^n$ ($\|u\| = 1$) and Bochner integrable
$f : \mathbb{R}^n \to E$, $\int_{\mathbb{R}^n} f(x)\,dx =
\int_{\mathbb{R}} \int_{H_u} f(s u + y)\,dy\,ds$. -/
theorem integral_comp_orthogonalSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f volume) :
    ∫ x, f x = ∫ s : ℝ, ∫ y : ↥(orthogonalHyperplane u), f (s • u + y.val) := by
  rw [← (measurePreserving_orthogonalSliceMeasurableEquiv u hu).integral_comp' f,
    integral_prod _ (integrable_comp_orthogonalSliceMeasurableEquiv u hu hf)]; rfl

/-- The hyperplane Radon transform $R f(\omega, s) = \int_{H_\omega} f(s \omega + y)\,dy$ over the
affine hyperplane orthogonal to $\omega \in \mathbb{R}^n$ at signed offset $s \in \mathbb{R}$. -/
noncomputable def radonTransform (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℂ :=
  ∫ y : ↥(orthogonalHyperplane ω), f (s • ω + y.val)

/-- Function-level unfolding of `MeasureTheory.radonTransform`. -/
lemma radonTransform_def (f : EuclideanSpace ℝ (Fin n) → ℂ) (ω : EuclideanSpace ℝ (Fin n)) :
    radonTransform f ω = fun s : ℝ ↦ ∫ y : ↥(orthogonalHyperplane ω), f (s • ω + y.val) := rfl

/-- Pointwise evaluation of `MeasureTheory.radonTransform`. -/
@[simp, grind =] theorem radonTransform_apply (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    radonTransform f ω s = ∫ y : ↥(orthogonalHyperplane ω), f (s • ω + y.val) := rfl

/-- Reversing both $\omega \in \mathbb{R}^n$ and $s \in \mathbb{R}$ preserves slice integrability
between $H_{-\omega}$ and $H_\omega$. -/
theorem integrable_orthogonalHyperplane_neg_iff (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Integrable (fun y : ↥(orthogonalHyperplane (-ω)) ↦ f ((-s) • (-ω) + y.val)) volume ↔
      Integrable (fun y : ↥(orthogonalHyperplane ω) ↦ f (s • ω + y.val)) volume := by
  let e := (orthogonalHyperplaneNegEquiv ω).toHomeomorph.toMeasurableEquiv
  have hcongr : (fun y : ↥(orthogonalHyperplane (-ω)) ↦ f ((-s) • (-ω) + y.val)) =
      (fun y : ↥(orthogonalHyperplane ω) ↦ f (s • ω + y.val)) ∘ e := by
    ext y; simp [e, LinearIsometryEquiv.coe_toHomeomorph, smul_neg, neg_smul]
  rw [hcongr]
  exact (orthogonalHyperplaneNegEquiv ω).measurePreserving.integrable_comp_emb e.measurableEmbedding

/-- Antipodal symmetry of the hyperplane Radon transform: $R f(-\omega, -s) = R f(\omega, s)$. -/
theorem radonTransform_neg (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    radonTransform f (-ω) (-s) = radonTransform f ω s := by
  let e := (orthogonalHyperplaneNegEquiv ω).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := (orthogonalHyperplaneNegEquiv ω).measurePreserving
  rw [radonTransform_apply, radonTransform_apply,
    ← hmp.integral_comp' (fun y : ↥(orthogonalHyperplane ω) ↦ f (s • ω + y.val))]
  congr 1 with y; simp [e, LinearIsometryEquiv.coe_toHomeomorph, smul_neg, neg_smul]

/-- The Radon transform of the identically zero function vanishes everywhere. -/
theorem radonTransform_zero (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    radonTransform (0 : EuclideanSpace ℝ (Fin n) → ℂ) ω s = 0 := by simp [radonTransform_apply]

/-- If $f$ and $g$ are Bochner integrable along $s \omega + H_\omega$, then
$R(f + g)(\omega, s) = R f(\omega, s) + R g(\omega, s)$. -/
theorem radonTransform_add {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (hf : Integrable (fun y : ↥(orthogonalHyperplane ω) ↦ f (s • ω + y.val)) volume)
    (hg : Integrable (fun y : ↥(orthogonalHyperplane ω) ↦ g (s • ω + y.val)) volume) :
    radonTransform (f + g) ω s = radonTransform f ω s + radonTransform g ω s := by
  simp only [radonTransform_apply, Pi.add_apply]; exact integral_add hf hg

/-- Complex homogeneity $R(c \cdot f)(\omega, s) = c \, R f(\omega, s)$ of `radonTransform`. -/
theorem radonTransform_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    radonTransform (c • f) ω s = c * radonTransform f ω s := by
  simp only [radonTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Counterclockwise perpendicular $\omega^\perp = (-\omega_1, \omega_0)$ on $\mathbb{R}^2$. -/
def perpUnit2 (ω : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun | 0 => -ω.ofLp 1 | 1 => ω.ofLp 0

/-- Definitional unfolding of `MeasureTheory.perpUnit2`. -/
lemma perpUnit2_def (ω : EuclideanSpace ℝ (Fin 2)) :
    perpUnit2 ω = WithLp.toLp 2 fun | 0 => -ω.ofLp 1 | 1 => ω.ofLp 0 := rfl

/-- Zeroth coordinate $-\omega_1$ of `MeasureTheory.perpUnit2`. -/
@[simp, grind =] theorem perpUnit2_ofLp_zero (ω : EuclideanSpace ℝ (Fin 2)) :
    (perpUnit2 ω).ofLp 0 = -ω.ofLp 1 := rfl

/-- First coordinate $\omega_0$ of `MeasureTheory.perpUnit2`. -/
@[simp, grind =] theorem perpUnit2_ofLp_one (ω : EuclideanSpace ℝ (Fin 2)) :
    (perpUnit2 ω).ofLp 1 = ω.ofLp 0 := rfl

private lemma norm_sq_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma inner_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Rotating $\omega \in \mathbb{R}^2$ by $\pi/2$ preserves the Euclidean norm:
$\|\omega^\perp\| = \|\omega\|$. -/
@[simp, grind =] theorem norm_perpUnit2 (ω : EuclideanSpace ℝ (Fin 2)) : ‖perpUnit2 ω‖ = ‖ω‖ := by
  have hsq : ‖perpUnit2 ω‖ ^ 2 = ‖ω‖ ^ 2 := by
    rw [norm_sq_two, norm_sq_two, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Orthogonality $\langle \omega^\perp, \omega \rangle = 0$ on $\mathbb{R}^2$. -/
@[simp, grind =]
theorem inner_perpUnit2_left (ω : EuclideanSpace ℝ (Fin 2)) : ⟪perpUnit2 ω, ω⟫_ℝ = 0 := by
  rw [inner_two, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring

/-- Orthogonality $\langle \omega, \omega^\perp \rangle = 0$ on $\mathbb{R}^2$. -/
@[simp, grind =]
theorem inner_perpUnit2_right (ω : EuclideanSpace ℝ (Fin 2)) : ⟪ω, perpUnit2 ω⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perpUnit2_left]

/-- For a unit vector $\omega \in \mathbb{R}^2$ ($\|\omega\| = 1$), $t \mapsto t\,\omega^\perp$
defines an $\mathbb{R}$-linear isometric equivalence $\mathbb{R} \simeq_{\ell i}[\mathbb{R}]
H_\omega$. -/
noncomputable def orthogonalHyperplaneEquivReal (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1) :
    ℝ ≃ₗᵢ[ℝ] ↥(orthogonalHyperplane ω) where
  toFun t := ⟨t • perpUnit2 ω, by
    rw [mem_orthogonalHyperplane_iff, inner_smul_left, RCLike.conj_to_real,
      inner_perpUnit2_left, mul_zero]⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' c a := Subtype.ext (mul_smul c a _)
  invFun y := -y.val.ofLp 0 * ω.ofLp 1 + y.val.ofLp 1 * ω.ofLp 0
  left_inv t := by
    have h1 : ω.ofLp 0 ^ 2 + ω.ofLp 1 ^ 2 = 1 := by
      linarith [norm_sq_two ω, sq_eq_one_iff.mpr (Or.inl hω)]
    simp only [PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
    linear_combination t * h1
  right_inv y := by
    have h1 : ω.ofLp 0 ^ 2 + ω.ofLp 1 ^ 2 = 1 := by
      linarith [norm_sq_two ω, sq_eq_one_iff.mpr (Or.inl hω)]
    have hy : y.val.ofLp 0 * ω.ofLp 0 + y.val.ofLp 1 * ω.ofLp 1 = 0 := by
      linarith [(mem_orthogonalHyperplane_iff ω y.val).mp y.property, inner_two y.val ω]
    apply Subtype.ext; ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
        perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
    · linear_combination y.val.ofLp 0 * h1 - ω.ofLp 0 * hy
    · linear_combination y.val.ofLp 1 * h1 - ω.ofLp 1 * hy
  norm_map' t := by dsimp; rw [norm_smul, norm_perpUnit2, hω, mul_one, Real.norm_eq_abs]

/-- Definitional unfolding of `MeasureTheory.orthogonalHyperplaneEquivReal` on ambient vectors. -/
lemma orthogonalHyperplaneEquivReal_def (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1) :
    (fun t : ℝ ↦ (orthogonalHyperplaneEquivReal ω hω t : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ t • perpUnit2 ω := rfl

/-- Ambient vector evaluation of `MeasureTheory.orthogonalHyperplaneEquivReal`. -/
@[simp, grind =]
theorem orthogonalHyperplaneEquivReal_apply (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1)
    (t : ℝ) :
    (orthogonalHyperplaneEquivReal ω hω t : EuclideanSpace ℝ (Fin 2)) = t • perpUnit2 ω := rfl

/-- Pointwise evaluation of the inverse of `MeasureTheory.orthogonalHyperplaneEquivReal`. -/
@[simp, grind =]
theorem orthogonalHyperplaneEquivReal_symm_apply (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1)
    (y : ↥(orthogonalHyperplane ω)) :
    (orthogonalHyperplaneEquivReal ω hω).symm y =
      -y.val.ofLp 0 * ω.ofLp 1 + y.val.ofLp 1 * ω.ofLp 0 := rfl

private lemma mem_unitBall_two_add_perpUnit2_iff (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1)
    (s t : ℝ) :
    s • ω + t • perpUnit2 ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      s ^ 2 + t ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hnsq : ‖s • ω + t • perpUnit2 ω‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_right, norm_smul,
      norm_smul, norm_perpUnit2, hω, RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs]; ring
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (s • ω + t • perpUnit2 ω)],
    fun h ↦ by nlinarith [norm_nonneg (s • ω + t • perpUnit2 ω)]⟩

private lemma mem_unitBall_two_add_perpUnit2_iff_mem_Ioo (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    s • ω + t • perpUnit2 ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      t ∈ Set.Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2)) := by
  have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [abs_le.mp hs]
  rw [mem_unitBall_two_add_perpUnit2_iff ω hω s t, Set.mem_Ioo, ← abs_lt]
  refine ⟨fun h ↦ Real.sqrt_sq_eq_abs t ▸ Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith), fun h ↦ ?_⟩
  have hsq := sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] :
    |t| < |Real.sqrt (1 - s ^ 2)|)
  rw [Real.sq_sqrt hnn] at hsq; linarith

private lemma indicator_unitBall_two_slice_eq_Ioo (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1)
    {s : ℝ} (hs : |s| ≤ 1) :
    (fun t : ℝ ↦ Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℂ))
        (s • ω + t • perpUnit2 ω)) =
      Set.indicator (Set.Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2)))
        (fun _ ↦ (1 : ℂ)) := by
  ext t
  by_cases ht : t ∈ Set.Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2))
  · rw [Set.indicator_of_mem ((mem_unitBall_two_add_perpUnit2_iff_mem_Ioo ω hω hs t).mpr ht),
      Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem
      (mt (mem_unitBall_two_add_perpUnit2_iff_mem_Ioo ω hω hs t).mp ht), Set.indicator_of_notMem ht]

private lemma indicator_unitBall_two_slice_eq_zero_of_le_abs (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) {s : ℝ} (hs : 1 ≤ |s|) :
    (fun t : ℝ ↦ Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℂ))
      (s • ω + t • perpUnit2 ω)) = fun _ ↦ (0 : ℂ) := by
  funext t
  refine Set.indicator_of_notMem (f := fun _ ↦ (1 : ℂ)) fun hm ↦ ?_
  rw [mem_unitBall_two_add_perpUnit2_iff ω hω s t] at hm
  have hs2 : 1 ≤ |s| ^ 2 := by nlinarith
  rw [sq_abs] at hs2; nlinarith [sq_nonneg t]

/-- The complex indicator $\mathbf{1}_{B(0, 1)}$ of the open unit disk in $\mathbb{R}^2$ is
integrable. -/
theorem integrable_indicator_unitBall_two :
    Integrable (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) volume :=
  (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball

/-- Every line slice $t \mapsto \mathbf{1}_{B(0, 1)}(s \omega + t \omega^\perp)$ ($\|\omega\| = 1$)
is integrable on $\mathbb{R}$. -/
theorem integrable_indicator_unitBall_two_slice (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1)
    (s : ℝ) :
    Integrable (fun t : ℝ ↦
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℂ))
        (s • ω + t • perpUnit2 ω)) volume := by
  by_cases hs : |s| ≤ 1
  · rw [indicator_unitBall_two_slice_eq_Ioo ω hω hs]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  · rw [indicator_unitBall_two_slice_eq_zero_of_le_abs ω hω (le_of_not_ge hs)]
    exact integrable_zero _ _ _

/-- For $\|\omega\| = 1$ in $\mathbb{R}^2$ and $p \in \mathbb{R}$, $y \mapsto f(p \omega + y)$ is
integrable on $H_\omega$ iff $s \mapsto f(p \omega + s \omega^\perp)$ is integrable on
$\mathbb{R}$. -/
theorem integrable_orthogonalHyperplane_two_iff (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1) (p : ℝ) :
    Integrable (fun y : ↥(orthogonalHyperplane ω) ↦ f (p • ω + y.val)) volume ↔
      Integrable (fun s : ℝ ↦ f (p • ω + s • perpUnit2 ω)) volume := by
  let e := (orthogonalHyperplaneEquivReal ω hω).toHomeomorph.toMeasurableEquiv
  exact ((orthogonalHyperplaneEquivReal ω hω).measurePreserving.integrable_comp_emb
    e.measurableEmbedding (g := fun y ↦ f (p • ω + y.val))).symm

/-- Planar line-integral representation $R f(\omega, p) = \int_{\mathbb{R}} f(p \omega +
s \omega^\perp)\,ds$ for unit $\omega \in \mathbb{R}^2$. -/
theorem radonTransform_two_eq_integral (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1) (p : ℝ) :
    radonTransform f ω p = ∫ s : ℝ, f (p • ω + s • perpUnit2 ω) := by
  let e := (orthogonalHyperplaneEquivReal ω hω).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (orthogonalHyperplaneEquivReal ω hω).measurePreserving
  rw [radonTransform_apply,
    ← hmp.integral_comp' (fun y : ↥(orthogonalHyperplane ω) ↦ f (p • ω + y.val))]
  rfl

/-- For unit $\omega \in \mathbb{R}^2$ and $|s| \le 1$, the Radon transform of the open unit-disk
indicator $\mathbf{1}_{B(0, 1)}$ evaluates to $2\sqrt{1 - s^2}$. -/
theorem radonTransform_indicator_unitBall_two_of_abs_le (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) {s : ℝ} (hs : |s| ≤ 1) :
    radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω s = ((2 * Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) := by
  rw [radonTransform_two_eq_integral _ ω hω s, indicator_unitBall_two_slice_eq_Ioo ω hω hs,
    integral_indicator measurableSet_Ioo, setIntegral_const, Complex.real_smul, mul_one,
    Measure.real_def, Real.volume_Ioo]
  have heq : Real.sqrt (1 - s ^ 2) - -Real.sqrt (1 - s ^ 2) = 2 * Real.sqrt (1 - s ^ 2) := by ring
  rw [heq, ENNReal.toReal_ofReal (by positivity)]

/-- For unit $\omega \in \mathbb{R}^2$ and $|s| \ge 1$, $R(\mathbf{1}_{B(0, 1)})(\omega, s) = 0$. -/
theorem radonTransform_indicator_unitBall_two_of_le_abs (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) {s : ℝ} (hs : 1 ≤ |s|) :
    radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω s = 0 := by
  rw [radonTransform_two_eq_integral _ ω hω s,
    indicator_unitBall_two_slice_eq_zero_of_le_abs ω hω hs, integral_zero ℝ ℂ]

/-- Full chord profile of the open unit-disk indicator $\mathbf{1}_{B(0, 1)} : \mathbb{R}^2 \to
\mathbb{C}$: $2\sqrt{1 - s^2}$ for $|s| \le 1$ and $0$ for $|s| > 1$. -/
theorem radonTransform_indicator_unitBall_two (ω : EuclideanSpace ℝ (Fin 2)) (hω : ‖ω‖ = 1)
    (s : ℝ) :
    radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω s =
      if |s| ≤ 1 then ((2 * Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) else 0 := by
  split_ifs with hs
  · exact radonTransform_indicator_unitBall_two_of_abs_le ω hω hs
  · exact radonTransform_indicator_unitBall_two_of_le_abs ω hω (le_of_not_ge hs)

/-- For unit $\omega \in \mathbb{R}^2$ and $|s| \le 1$,
$R(\mathbf{1}_{B(0, 1)})(\omega, s)^2 = 4(1 - s^2)$. -/
theorem sq_radonTransform_indicator_unitBall_two_of_abs_le (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) {s : ℝ} (hs : |s| ≤ 1) :
    radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω s ^ 2 = ((4 * (1 - s ^ 2) : ℝ) : ℂ) := by
  rw [radonTransform_indicator_unitBall_two_of_abs_le ω hω hs, ← Complex.ofReal_pow, mul_pow,
    Real.sq_sqrt (by nlinarith [abs_le.mp hs])]
  congr 1; ring

/-- For unit $\omega \in \mathbb{R}^2$, the unit-disk Radon slice profile is continuous on
$\mathbb{R}$. -/
theorem continuous_radonTransform_indicator_unitBall_two (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) :
    Continuous (radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω) := by
  have hfun : radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω = fun s ↦ ((2 * Real.sqrt (max 0 (1 - s ^ 2)) : ℝ) : ℂ) := by
    ext s; rw [radonTransform_indicator_unitBall_two ω hω s]; split_ifs with hs
    · rw [max_eq_right (by nlinarith [abs_le.mp hs])]
    · have hs2 : 1 ≤ |s| ^ 2 := by nlinarith [le_of_not_ge hs]
      rw [sq_abs] at hs2
      rw [max_eq_left (by linarith), Real.sqrt_zero, mul_zero, Complex.ofReal_zero]
  rw [hfun]; fun_prop

/-- For unit $\omega \in \mathbb{R}^2$, the unit-disk Radon slice profile has compact support. -/
theorem hasCompactSupport_radonTransform_indicator_unitBall_two (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) :
    HasCompactSupport (radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro s hs; rw [Function.mem_support] at hs; by_contra hc
  have habs : 1 ≤ |s| := by
    rw [Set.mem_Icc, not_and_or] at hc
    rcases hc with h1 | h2 <;> [exact le_abs.mpr (Or.inr (by linarith));
      exact le_abs.mpr (Or.inl (by linarith))]
  exact hs (radonTransform_indicator_unitBall_two_of_le_abs ω hω habs)

/-- Central slice $R(\mathbf{1}_{B(0, 1)})(\omega, 0) = 2$ for unit $\omega \in \mathbb{R}^2$. -/
theorem radonTransform_indicator_unitBall_two_zero (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) :
    radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω 0 = 2 := by
  rw [radonTransform_indicator_unitBall_two_of_abs_le ω hω (by norm_num)]; norm_num

/-- Nonvanishing $R(\mathbf{1}_{B(0, 1)})(\omega, 0) \neq 0$ for unit $\omega \in \mathbb{R}^2$. -/
theorem radonTransform_indicator_unitBall_two_ne_zero (ω : EuclideanSpace ℝ (Fin 2))
    (hω : ‖ω‖ = 1) :
    radonTransform (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ (1 : ℂ))) ω 0 ≠ 0 := by
  rw [radonTransform_indicator_unitBall_two_zero ω hω]; norm_num

/-- Non-vacuity witness: there exist $f \in L^1(\mathbb{R}^2; \mathbb{C})$ and unit
$\omega \in \mathbb{R}^2$ with $R f(\omega, 0) \neq 0$. -/
theorem exists_radonTransform_ne_zero :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)),
      Integrable f volume ∧ ‖ω‖ = 1 ∧ radonTransform f ω 0 ≠ 0 := by
  have hω : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  exact ⟨_, _, integrable_indicator_unitBall_two, hω,
    radonTransform_indicator_unitBall_two_ne_zero _ hω⟩

/-- Integrating $s \mapsto R f(\omega, s)$ over $\mathbb{R}$ recovers $\int_{\mathbb{R}^n} f(x)\,dx$
for unit $\omega$. -/
theorem integral_radonTransform (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) :
    ∫ s : ℝ, radonTransform f ω s = ∫ x, f x :=
  (integral_comp_orthogonalSlice ω hω hf).symm

/-- For $f \in L^1(\mathbb{R}^n)$ and unit $\omega$, $s \mapsto R f(\omega, s)$ belongs to
$L^1(\mathbb{R})$. -/
theorem integrable_radonTransform (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) :
    Integrable (radonTransform f ω) volume :=
  (integrable_comp_orthogonalSliceMeasurableEquiv ω hω hf).integral_prod_left

/-- $L^1$ slice contractivity $\int_{\mathbb{R}} \|R f(\omega, s)\|\,ds \le
\int_{\mathbb{R}^n} \|f(x)\|\,dx$ for unit $\omega \in \mathbb{R}^n$. -/
theorem norm_radonTransform_integral_le (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) :
    ∫ s : ℝ, ‖radonTransform f ω s‖ ≤ ∫ x, ‖f x‖ := by
  have hf_comp := integrable_comp_orthogonalSliceMeasurableEquiv ω hω hf.norm
  rw [integral_comp_orthogonalSlice ω hω hf.norm]
  exact integral_mono (integrable_radonTransform ω hω hf).norm hf_comp.integral_prod_left
    fun _ ↦ norm_integral_le_integral_norm _

/-- Cone-volume formula $\sigma(A) = n\,\mathrm{vol}((0, 1) \cdot A)$ for canonical spherical
surface measure on $\mathbb{S}^{n-1} \subset \mathbb{R}^n$. -/
theorem toSphere_volume_apply
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hs : MeasurableSet s) :
    Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) s =
      n * volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  rw [Measure.toSphere_apply' volume hs, finrank_euclideanSpace, Fintype.card_fin]

/-- Spherical $L^1$ bound for $\|R f(\omega, s)\|_e$ over $\mathbb{S}^{n-1} \times \mathbb{R}$. -/
theorem lintegral_sphere_radonTransform_le
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) :
    (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ s : ℝ, ‖radonTransform f ω.val s‖ₑ) ∂Measure.toSphere volume) ≤
      (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ) *
        ∫⁻ x, ‖f x‖ₑ := by
  have h_pt : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ s : ℝ, ‖radonTransform f ω.val s‖ₑ) ≤ ∫⁻ x, ‖f x‖ₑ := fun ω ↦ by
    have hω : ‖ω.val‖ = 1 := by simp
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_radonTransform ω.val hω hf),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf]
    exact ENNReal.ofReal_le_ofReal (norm_radonTransform_integral_le ω.val hω hf)
  refine (lintegral_mono h_pt).trans_eq ?_
  rw [lintegral_const, mul_comm]

/-- Finiteness of the iterated Lebesgue integral of $\|R f(\omega, s)\|_e$ over
$\mathbb{S}^{n-1} \times \mathbb{R}$ for $f \in L^1(\mathbb{R}^n)$. -/
theorem lintegral_sphere_radonTransform_lt_top
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) :
    (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ s : ℝ, ‖radonTransform f ω.val s‖ₑ) ∂Measure.toSphere volume) < ⊤ :=
  (lintegral_sphere_radonTransform_le hf).trans_lt
    (ENNReal.mul_lt_top (measure_lt_top _ _) hf.hasFiniteIntegral)

/-- If $\|\omega\| = 1$ and $x \mapsto f(x)\,g(\langle x, \omega \rangle)$ is integrable on
$\mathbb{R}^n$, then $s \mapsto R f(\omega, s)\,g(s)$ is integrable on $\mathbb{R}$. -/
theorem integrable_radonTransform_mul (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {g : ℝ → ℂ}
    (hfg : Integrable (fun x ↦ f x * g ⟪x, ω⟫_ℝ) volume) :
    Integrable (fun s : ℝ ↦ radonTransform f ω s * g s) volume := by
  refine (integrable_comp_orthogonalSliceMeasurableEquiv ω hω hfg).integral_prod_left.congr
    (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [orthogonalSliceMeasurableEquiv_apply]
  simp_rw [inner_smul_add_orthogonalHyperplane ω hω s]
  rw [radonTransform_apply, integral_mul_const]

/-- Weighted Radon slice identity: $\int_{\mathbb{R}} R f(\omega, s)\,g(s)\,ds =
\int_{\mathbb{R}^n} f(x)\,g(\langle x, \omega \rangle)\,dx$ for unit $\omega$. -/
theorem integral_radonTransform_mul (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {g : ℝ → ℂ}
    (hfg : Integrable (fun x ↦ f x * g ⟪x, ω⟫_ℝ) volume) :
    ∫ s : ℝ, radonTransform f ω s * g s = ∫ x, f x * g ⟪x, ω⟫_ℝ := by
  rw [integral_comp_orthogonalSlice ω hω hfg]; congr 1 with s
  simp_rw [inner_smul_add_orthogonalHyperplane ω hω s]
  rw [radonTransform_apply, ← integral_mul_const]

/-- Weighted Radon slice identity for $f \in L^1(\mathbb{R}^n)$ and bounded measurable
$g \colon \mathbb{R} \to \mathbb{C}$. -/
theorem integral_radonTransform_mul_of_bdd (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    {g : ℝ → ℂ} (hg_meas : Measurable g) {M : ℝ} (hg_bdd : ∀ s, ‖g s‖ ≤ M) :
    ∫ s : ℝ, radonTransform f ω s * g s = ∫ x, f x * g ⟪x, ω⟫_ℝ :=
  integral_radonTransform_mul ω hω
    (hf.mul_bdd (hg_meas.comp (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hg_bdd ⟪x, ω⟫_ℝ))

end HyperplaneRadonProjection

section DualRadonBackprojection

open InnerProductSpace

variable {n : ℕ}

/-- Dual Radon transform (spherical backprojection)
$R^* \varrho(x) = \int_{\mathbb{S}^{n-1}} \varrho(\omega, \langle x, \omega \rangle)\,d\sigma$. -/
noncomputable def dualRadonTransform
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ρ ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume

/-- Function-level unfolding of `MeasureTheory.dualRadonTransform`. -/
lemma dualRadonTransform_def (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ) :
    dualRadonTransform ρ = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ρ ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume := rfl

/-- Pointwise evaluation of `MeasureTheory.dualRadonTransform`. -/
@[simp, grind =] theorem dualRadonTransform_apply
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dualRadonTransform ρ x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ρ ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume := rfl

/-- Spherical backprojection of the zero profile is identically zero. -/
theorem dualRadonTransform_zero (x : EuclideanSpace ℝ (Fin n)) :
    dualRadonTransform (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ) x = 0 := by
  simp [dualRadonTransform_apply]

/-- Additivity $R^*(\varrho_1 + \varrho_2)(x) = R^* \varrho_1(x) + R^* \varrho_2(x)$ under
$\sigma$-integrability on $\mathbb{S}^{n-1}$. -/
theorem dualRadonTransform_add
    {ρ₁ ρ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ}
    (x : EuclideanSpace ℝ (Fin n))
    (h₁ : Integrable (fun ω ↦ ρ₁ ω ⟪x, ω.val⟫_ℝ) (Measure.toSphere volume))
    (h₂ : Integrable (fun ω ↦ ρ₂ ω ⟪x, ω.val⟫_ℝ) (Measure.toSphere volume)) :
    dualRadonTransform (ρ₁ + ρ₂) x = dualRadonTransform ρ₁ x + dualRadonTransform ρ₂ x := by
  simp only [dualRadonTransform_apply, Pi.add_apply]; exact integral_add h₁ h₂

/-- Complex homogeneity $R^*(c \cdot \varrho)(x) = c \, R^* \varrho(x)$ of `dualRadonTransform`. -/
theorem dualRadonTransform_smul (c : ℂ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dualRadonTransform (c • ρ) x = c * dualRadonTransform ρ x := by
  simp only [dualRadonTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Uniform bound $\|R^* \varrho(x)\| \le M \cdot \sigma(\mathbb{S}^{n-1})$ for profiles bounded by
$M$ on $\mathbb{S}^{n-1} \times \mathbb{R}$. -/
theorem norm_dualRadonTransform_le
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ}
    {M : ℝ} (hM : ∀ ω s, ‖ρ ω s‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖dualRadonTransform ρ x‖ ≤
      M * (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ).toReal := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (integrable_const M)
    (.of_forall fun ω ↦ hM ω ⟪x, ω.val⟫_ℝ)).trans_eq ?_)
  rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]

/-- Adjoint duality $\int_{\mathbb{R}^n} f(x) (R^* \varrho)(x)\,dx =
\int_{\mathbb{S}^{n-1}} \int_{\mathbb{R}} R f(\omega, s)\,\varrho(\omega, s)\,ds\,d\sigma(\omega)$
under joint integrability on $\mathbb{R}^n \times \mathbb{S}^{n-1}$. -/
theorem integral_mul_dualRadonTransform
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ}
    (hfρ : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f p.1 * ρ p.2 ⟪p.1, p.2.val⟫_ℝ) (volume.prod (Measure.toSphere volume))) :
    ∫ x, f x * dualRadonTransform ρ x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ s : ℝ, radonTransform f ω.val s * ρ ω s) ∂Measure.toSphere volume := by
  have h_lhs : ∫ x, f x * dualRadonTransform ρ x =
      ∫ x, ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f x * ρ ω ⟪x, ω.val⟫_ℝ ∂Measure.toSphere volume := by
    congr 1 with x; rw [dualRadonTransform_apply, ← integral_const_mul]
  rw [h_lhs, ← integral_prod _ hfρ, integral_prod_symm _ hfρ]
  exact integral_congr_ae (hfρ.prod_left_ae.mono fun ω hω_int ↦
    (integral_radonTransform_mul (g := ρ ω) ω.val (by simp) hω_int).symm)

/-- Adjoint duality for $f \in L^1(\mathbb{R}^n)$ and jointly measurable bounded
$\varrho \colon \mathbb{S}^{n-1} \times \mathbb{R} \to \mathbb{C}$. -/
theorem integral_mul_dualRadonTransform_of_bdd
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℂ}
    (hρ_meas : Measurable (Function.uncurry ρ)) {M : ℝ} (hρ_bdd : ∀ ω s, ‖ρ ω s‖ ≤ M) :
    ∫ x, f x * dualRadonTransform ρ x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ s : ℝ, radonTransform f ω.val s * ρ ω s) ∂Measure.toSphere volume := by
  apply integral_mul_dualRadonTransform
  have h_map_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (p.2, ⟪p.1, p.2.val⟫_ℝ)) :=
    measurable_snd.prodMk (Continuous.measurable (by fun_prop))
  exact (hf.comp_fst _).mul_bdd (hρ_meas.comp h_map_meas).aestronglyMeasurable
    (.of_forall fun p ↦ hρ_bdd p.2 ⟪p.1, p.2.val⟫_ℝ)

end DualRadonBackprojection

section FourierSliceProjection

open Real InnerProductSpace
open scoped FourierTransform

variable {n : ℕ}

/-- One-dimensional angular-frequency Fourier transform
$\widehat{g}_{\mathrm{ang}}(\sigma) = \int_{\mathbb{R}} g(s)\,e^{-i s \sigma}\,ds$. -/
noncomputable def angularFourier1D (g : ℝ → ℂ) (σ : ℝ) : ℂ :=
  ∫ s : ℝ, g s * Complex.exp (-Complex.I * s * σ)

/-- Function-level unfolding of `MeasureTheory.angularFourier1D`. -/
lemma angularFourier1D_def (g : ℝ → ℂ) :
    angularFourier1D g = fun σ : ℝ ↦ ∫ s : ℝ, g s * Complex.exp (-Complex.I * s * σ) := rfl

/-- Pointwise evaluation of `MeasureTheory.angularFourier1D`. -/
@[simp, grind =] theorem angularFourier1D_apply (g : ℝ → ℂ) (σ : ℝ) :
    angularFourier1D g σ = ∫ s : ℝ, g s * Complex.exp (-Complex.I * s * σ) := rfl

/-- Euclidean angular-frequency Fourier transform
$\widehat{f}_{\mathrm{ang}}(\xi) = \int_{\mathbb{R}^n} f(x)\,e^{-i \langle x, \xi \rangle}\,dx$. -/
noncomputable def angularFourierEuclidean (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)

/-- Function-level unfolding of `MeasureTheory.angularFourierEuclidean`. -/
lemma angularFourierEuclidean_def (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    angularFourierEuclidean f = fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) := rfl

/-- Pointwise evaluation of `MeasureTheory.angularFourierEuclidean`. -/
@[simp, grind =] theorem angularFourierEuclidean_apply (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean f ξ =
      ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) := rfl

/-- Bridge $\widehat{g}_{\mathrm{ang}}(\sigma) = (\mathcal{F} g)(\sigma / (2\pi))$ to Mathlib's
unitary $2\pi$-normalized Fourier transform on $\mathbb{R}$. -/
theorem angularFourier1D_eq_fourier (g : ℝ → ℂ) (σ : ℝ) :
    angularFourier1D g σ = 𝓕 g (σ / (2 * π)) := by
  rw [angularFourier1D_apply, Real.fourier_real_eq]; congr 1 with s
  rw [mul_comm (g s)]; congr 2
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [h2pi]

/-- Bridge $\widehat{f}_{\mathrm{ang}}(\xi) = (\mathcal{F} f)((2\pi)^{-1} \xi)$ to Mathlib's
unitary $2\pi$-normalized Fourier transform on $\mathbb{R}^n$. -/
theorem angularFourierEuclidean_eq_fourier (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [angularFourierEuclidean_apply, Real.fourier_eq']; congr 1 with x
  rw [mul_comm (f x)]; congr 1
  rw [inner_smul_right]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  congr 1; push_cast; field_simp [h2pi]

/-- Unitary Fourier slice identity $\mathcal{F}(R f(\omega, \cdot))(\sigma) =
(\mathcal{F} f)(\sigma \omega)$ for unit $\omega \in \mathbb{R}^n$ and $f \in L^1(\mathbb{R}^n)$. -/
theorem fourier_radonTransform (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) (σ : ℝ) :
    𝓕 (radonTransform f ω) σ = 𝓕 f (σ • ω) := by
  rw [Real.fourier_real_eq, Real.fourier_eq]
  have h_comm : ∫ s : ℝ, 𝐞 (-(s * σ)) • radonTransform f ω s =
      ∫ s : ℝ, radonTransform f ω s * (𝐞 (-(s * σ)) : ℂ) := by
    congr 1 with s; rw [Circle.smul_def, smul_eq_mul, mul_comm]
  have h_meas : Measurable fun s : ℝ ↦ (𝐞 (-(s * σ)) : ℂ) := Continuous.measurable (by fun_prop)
  have h_bdd : ∀ s : ℝ, ‖(𝐞 (-(s * σ)) : ℂ)‖ ≤ 1 := fun s ↦ le_of_eq (Circle.norm_coe _)
  rw [h_comm, integral_radonTransform_mul_of_bdd ω hω hf h_meas h_bdd]
  congr 1 with x; rw [inner_smul_right, Circle.smul_def, smul_eq_mul, mul_comm, mul_comm ⟪x, ω⟫_ℝ σ]

/-- Angular-frequency Fourier slice identity
$\widehat{R f(\omega, \cdot)}_{\mathrm{ang}}(\sigma) = \widehat{f}_{\mathrm{ang}}(\sigma \omega)$
for unit $\omega \in \mathbb{R}^n$ and $f \in L^1(\mathbb{R}^n)$. -/
theorem angularFourier1D_radonTransform (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) (σ : ℝ) :
    angularFourier1D (radonTransform f ω) σ = angularFourierEuclidean f (σ • ω) := by
  rw [angularFourier1D_apply, angularFourierEuclidean_apply]
  have h_meas : Measurable fun s : ℝ ↦ Complex.exp (-Complex.I * s * σ) :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).measurable
  have h_bdd : ∀ s : ℝ, ‖Complex.exp (-Complex.I * s * σ)‖ ≤ 1 := fun s ↦ by
    have h_eq : -Complex.I * (s : ℂ) * (σ : ℂ) = (-(s * σ) : ℝ) * Complex.I := by push_cast; ring
    rw [h_eq, Complex.norm_exp_ofReal_mul_I]
  rw [integral_radonTransform_mul_of_bdd ω hω hf h_meas h_bdd]
  congr 1 with x; push_cast [inner_smul_right]; ring_nf

/-- Continuous ridgelet transform $\mathcal{R}_\psi f(a, b, \omega)$ supported on $a > 0$. -/
noncomputable def ridgeletTransform (ψ : ℝ → ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (a b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Set.Ioi (0 : ℝ)).indicator (fun a ↦ ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ∫ x : EuclideanSpace ℝ (Fin n), f x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a))) a

/-- Function-level unfolding of `MeasureTheory.ridgeletTransform`. -/
lemma ridgeletTransform_def (ψ : ℝ → ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    ridgeletTransform ψ f = fun (a b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) ↦
      (Set.Ioi (0 : ℝ)).indicator (fun a ↦ ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin n), f x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a))) a := rfl

/-- Pointwise evaluation of `MeasureTheory.ridgeletTransform`. -/
@[simp, grind =] theorem ridgeletTransform_apply (ψ : ℝ → ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (a b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    ridgeletTransform ψ f a b ω =
      (Set.Ioi (0 : ℝ)).indicator (fun a ↦ ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin n), f x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a))) a := rfl

/-- Evaluation of `ridgeletTransform` at positive scale $a > 0$. -/
theorem ridgeletTransform_of_pos (ψ : ℝ → ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    ridgeletTransform ψ f a b ω = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ x : EuclideanSpace ℝ (Fin n), f x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a)) := by
  rw [ridgeletTransform_apply]; exact Set.indicator_of_mem ha _

/-- Vanishing of `ridgeletTransform` at nonpositive scale $a \le 0$. -/
theorem ridgeletTransform_of_nonpos (ψ : ℝ → ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    {a : ℝ} (ha : a ≤ 0) (b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    ridgeletTransform ψ f a b ω = 0 := by
  rw [ridgeletTransform_apply]; exact Set.indicator_of_notMem (not_lt.mpr ha) _

/-- Additivity of `ridgeletTransform` for $a > 0$ under integrability of the ridgelet integrands. -/
theorem ridgeletTransform_add (ψ : ℝ → ℂ) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    {a : ℝ} (ha : 0 < a) (b : ℝ) (ω : EuclideanSpace ℝ (Fin n))
    (hf : Integrable (fun x ↦ f x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a))) volume)
    (hg : Integrable (fun x ↦ g x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a))) volume) :
    ridgeletTransform ψ (f + g) a b ω =
      ridgeletTransform ψ f a b ω + ridgeletTransform ψ g a b ω := by
  rw [ridgeletTransform_of_pos ψ (f + g) ha, ridgeletTransform_of_pos ψ f ha,
    ridgeletTransform_of_pos ψ g ha, ← mul_add]
  congr 1; simp only [Pi.add_apply, add_mul]; exact integral_add hf hg

/-- Complex homogeneity $\mathcal{R}_\psi(c \cdot f)(a, b, \omega) = c\,\mathcal{R}_\psi f(a, b,
\omega)$ for $a > 0$. -/
theorem ridgeletTransform_smul (ψ : ℝ → ℂ) (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    ridgeletTransform ψ (c • f) a b ω = c * ridgeletTransform ψ f a b ω := by
  rw [ridgeletTransform_of_pos ψ (c • f) ha, ridgeletTransform_of_pos ψ f ha]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

/-- Bound $\|\mathcal{R}_\psi f(a, b, \omega)\| \le a^{-1/2} M \int_{\mathbb{R}^n} \|f(x)\|\,dx$
for $a > 0$, $f \in L^1(\mathbb{R}^n)$, and $\|\psi\| \le M$. -/
theorem norm_ridgeletTransform_le {ψ : ℝ → ℂ} {M : ℝ} (hM : ∀ t, ‖ψ t‖ ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    ‖ridgeletTransform ψ f a b ω‖ ≤ a ^ (-(1 / 2 : ℝ)) * M * ∫ x, ‖f x‖ := by
  rw [ridgeletTransform_of_pos ψ f ha, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
    (Real.rpow_nonneg ha.le _)
  rw [← integral_const_mul]
  by_cases hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖f x * starRingEnd ℂ (ψ ((⟪x, ω⟫_ℝ - b) / a))‖) volume
  · refine integral_mono hint (hf.norm.const_mul M) fun x ↦ ?_
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · rw [integral_undef hint]
    exact integral_nonneg fun x ↦ mul_nonneg ((norm_nonneg (ψ 0)).trans (hM 0)) (norm_nonneg _)

/-- Radon slice factorization $\mathcal{R}_\psi f(a, b, \omega) = a^{-1/2} \int_{\mathbb{R}}
R f(\omega, s)\,\overline{\psi((s - b)/a)}\,ds$ for unit $\omega \in \mathbb{R}^n$, $a > 0$,
$f \in L^1(\mathbb{R}^n)$, and bounded measurable $\psi$. -/
theorem ridgeletTransform_eq_radonTransform_integral
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    {ψ : ℝ → ℂ} (hψ_meas : Measurable ψ) {M : ℝ} (hψ_bdd : ∀ t, ‖ψ t‖ ≤ M)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ridgeletTransform ψ f a b ω =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ s : ℝ, radonTransform f ω s * starRingEnd ℂ (ψ ((s - b) / a)) := by
  rw [ridgeletTransform_of_pos ψ f ha]; congr 1
  have h_meas : Measurable fun s : ℝ ↦ starRingEnd ℂ (ψ ((s - b) / a)) :=
    Complex.continuous_conj.measurable.comp
      (hψ_meas.comp ((measurable_id.sub_const b).div_const a))
  exact (integral_radonTransform_mul_of_bdd (g := fun s : ℝ ↦ starRingEnd ℂ (ψ ((s - b) / a)))
    ω hω hf h_meas (fun s ↦ (RCLike.norm_conj _).trans_le (hψ_bdd _))).symm

end FourierSliceProjection

end MeasureTheory
