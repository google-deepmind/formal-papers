module

public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.PeterWeyl
public import PaperLib.RepresentationTheory.PositiveDefinite.Defs

import PaperLib.RepresentationTheory.PositiveDefinite.Basic

/-!
# Operator-Valued Fourier Convolution, Involution, and Bochner Synthesis

Operator-valued Fourier anti-multiplicativity on `TauCeti.continuousConv`, adjoint compatibility
with `TauCeti.convInvolution`, Bochner trace-summable positive operator families, single-block
Fourier synthesis and inversion, and uniform noncommutative Bochner synthesis in `C(G, ℂ)`.

## Main declarations

* `TauCeti.IrrepModel.fourierOp_continuousConv`,
  `TauCeti.IrrepModel.fourierOp_convInvolution`: operator-valued Fourier anti-multiplicativity on
  `TauCeti.continuousConv` and adjoint preservation on `TauCeti.convInvolution`.
* `TauCeti.IsBochnerPositiveFamily`, `TauCeti.isBochnerPositiveFamily_iff`,
  `TauCeti.isBochnerPositiveFamily_zero`, `TauCeti.IsBochnerPositiveFamily.add`,
  `TauCeti.isBochnerPositiveFamily_single_id_addCircle`,
  `TauCeti.not_isBochnerPositiveFamily_neg_id_addCircle`,
  `TauCeti.not_isBochnerPositiveFamily_const_id_addCircle`: Bochner trace-summable positive
  operator families over irreducible unitary models and `AddCircle` witnesses.
* `TauCeti.bochnerTerm`, `TauCeti.bochnerTerm_apply`, `TauCeti.fourierOp_bochnerTerm`,
  `TauCeti.fourierOp_bochnerTerm_self`, `TauCeti.fourierOp_bochnerTerm_of_ne`: single-block
  Fourier synthesis and Schur inversion.
* `TauCeti.bochnerSynthesis`, `TauCeti.bochnerSynthesis_def`, `TauCeti.summable_bochnerTerm`,
  `TauCeti.hasSum_bochnerTerm`, `TauCeti.bochnerSynthesis_apply`,
  `TauCeti.isPositiveType_bochnerSynthesis`, `TauCeti.fourierOp_bochnerSynthesis`: uniform
  noncommutative Bochner synthesis in `C(G, ℂ)`, positivity, and Fourier inversion.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace

namespace TauCeti

/-! ### Operator-valued Fourier transform of convolution and involution -/

section FourierConvAndInvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private noncomputable def fourierOpCM (m : IrrepModel ℂ G) :
    C(G, ℂ) →L[ℂ] (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :=
  LinearMap.mkContinuous
    { toFun F := m.fourierOp F
      map_add' F₁ F₂ := m.fourierOp_add (integrable_continuousMap G F₁)
        (integrable_continuousMap G F₂)
      map_smul' c F := m.fourierOp_smul c F }
    1 fun F ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, IrrepModel.fourierOp_def]
      simpa using norm_integral_le_of_norm_le_const (C := ‖F‖) (μ := haarProb G)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, m.isUnitary.adjoint_eq_inv]
          exact (mul_le_of_le_one_right (norm_nonneg _) (m.isUnitary.norm_le_one x⁻¹)).trans
            (F.norm_coe_le_norm x))

/-- **Operator-valued Fourier anti-multiplicativity under `continuousConv`:**
`m.fourierOp (continuousConv f₁ f₂) = (m.fourierOp f₂).comp (m.fourierOp f₁)`. -/
theorem IrrepModel.fourierOp_continuousConv (m : IrrepModel ℂ G) (f₁ f₂ : C(G, ℂ)) :
    m.fourierOp (continuousConv f₁ f₂) = (m.fourierOp f₂).comp (m.fourierOp f₁) := by
  let Ψ : C(G, C(G, ℂ)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ f₁ p.1 * f₂ (p.1⁻¹ * p.2), by fun_prop⟩
  have hintΨ : Integrable Ψ (haarProb G) := integrable_continuousMap G Ψ
  have h12 : continuousConv f₁ f₂ = ∫ z, Ψ z ∂haarProb G := by
    ext x; rw [continuousConv_apply_eq_integral_inv_mul]
    simpa [Ψ] using (ContinuousMap.evalCLM ℂ x).integral_comp_comm hintΨ
  have hL : ∀ z : G, fourierOpCM m (Ψ z) =
      m.fourierOp f₂ ∘L (f₁ z • (m.rep z).adjoint) := fun z ↦ by
    change m.fourierOp (Ψ z) = _
    have haeΨ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (Ψ z)
    have hae₂ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) f₂
    have hΨlp : ContinuousMap.toLp 2 (haarProb G) ℂ (Ψ z) =
        f₁ z • leftRegularLp ℂ G z (ContinuousMap.toLp 2 (haarProb G) ℂ f₂) := by
      have hΨeq : Ψ z = f₁ z • f₂.comp (ContinuousMap.mulLeft z⁻¹) := by
        ext x; simp [Ψ, smul_eq_mul]
      rw [hΨeq, map_smul, leftRegularLp_toLp]
    rw [← m.fourierOp_congr_ae haeΨ, hΨlp, m.fourierOp_congr_ae (Lp.coeFn_smul _ _),
      m.fourierOp_smul, m.fourierOp_leftRegularLp, m.fourierOp_congr_ae hae₂,
      ContinuousLinearMap.comp_smul]
  change fourierOpCM m (continuousConv f₁ f₂) = _
  rw [h12, ← (fourierOpCM m).integral_comp_comm hintΨ,
    integral_congr_ae (Eventually.of_forall hL)]
  let R : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℂ]
      (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :=
    ContinuousLinearMap.compL ℂ _ _ _ (m.fourierOp f₂)
  change ∫ z, R (f₁ z • (m.rep z).adjoint) ∂haarProb G = R (m.fourierOp f₁)
  rw [IrrepModel.fourierOp_def,
    ← R.integral_comp_comm (m.integrable_smul_adjoint (integrable_continuousMap G f₁))]

/-- **Operator-valued Fourier compatibility with `convInvolution`:**
`m.fourierOp (convInvolution f) = (m.fourierOp f).adjoint`. -/
@[simp] theorem IrrepModel.fourierOp_convInvolution (m : IrrepModel ℂ G) (f : C(G, ℂ)) :
    m.fourierOp (convInvolution f) = (m.fourierOp f).adjoint := by
  have hint : Integrable f (haarProb G) := integrable_continuousMap G f
  have hint_inv : Integrable (convInvolution f) (haarProb G) :=
    integrable_continuousMap G (convInvolution f)
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [m.inner_fourierOp_right hint_inv u v, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (m.fourierOp f u) v, m.inner_fourierOp_right hint v u,
    ← integral_conj, ← integral_inv_eq_self (μ := haarProb G)
      (fun x : G ↦ (convInvolution f) x * ⟪m.rep x u, v⟫_ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [convInvolution_apply, RCLike.star_def, map_mul, m.isUnitary.inner_map_left x⁻¹ u v,
    inv_inv, inner_conj_symm]

end FourierConvAndInvolution

/-! ### Bochner trace-summable positive operator families and uniform synthesis -/

section AlgebraicPosType

variable {G : Type*} [Group G]

private lemma trace_rep_comp_isPositiveType_and_norm_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hu : π.IsUnitary) {T : V →L[ℂ] V} (hT : T.IsPositive) :
    Group.IsPositiveType (fun x : G ↦ LinearMap.trace ℂ V (π x ∘L T).toLinearMap) ∧
      ∀ x : G, ‖LinearMap.trace ℂ V (π x ∘L T).toLinearMap‖ ≤
        (LinearMap.trace ℂ V T.toLinearMap).re := by
  let hTsym : T.toLinearMap.IsSymmetric := hT.isSymmetric
  have hfin : Module.finrank ℂ V = Module.finrank ℂ V := rfl
  let b := hTsym.eigenvectorBasis hfin
  let lam := hTsym.eigenvalues hfin
  have hlam_nn : ∀ a : Fin (Module.finrank ℂ V), 0 ≤ lam a :=
    hT.toLinearMap.nonneg_eigenvalues hfin
  have htr : ∀ x : G, LinearMap.trace ℂ V (π x ∘L T).toLinearMap =
      ∑ a, (lam a : ℂ) * ⟪b a, π x (b a)⟫_ℂ := fun x ↦ by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ⟪b a, π x (T.toLinearMap (b a))⟫_ℂ = _
    rw [hTsym.apply_eigenvectorBasis hfin a, map_smul, inner_smul_right]; rfl
  refine ⟨?_, fun x ↦ ?_⟩
  · have hfun : (fun x : G ↦ LinearMap.trace ℂ V (π x ∘L T).toLinearMap) =
        ∑ a : Fin (Module.finrank ℂ V), lam a • fun x : G ↦ ⟪b a, π x (b a)⟫_ℂ := by
      ext x; rw [htr x]; simp [Complex.real_smul]
    rw [hfun]
    exact Group.IsPositiveType.sum Finset.univ fun a _ ↦
      (hu.isPositiveType_inner (b a)).smul_of_nonneg (hlam_nn a)
  · have htrT : (LinearMap.trace ℂ V T.toLinearMap).re = ∑ a, lam a := by
      change RCLike.re (LinearMap.trace ℂ V T.toLinearMap) = _
      exact hTsym.re_trace_eq_sum_eigenvalues hfin
    rw [htr x, htrT]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn a)]
    refine mul_le_of_le_one_right (hlam_nn a) ?_
    calc ‖⟪b a, π x (b a)⟫_ℂ‖ ≤ ‖b a‖ * ‖π x (b a)‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hu.norm_map, b.orthonormal.1 a, mul_one]

private lemma isPositiveType_of_tendsto {α : Type*} {l : Filter α} [NeBot l]
    {F : α → G → ℂ} {φ : G → ℂ} (hF : ∀ a, Group.IsPositiveType (F a))
    (htend : ∀ x : G, Tendsto (fun a ↦ F a x) l (𝓝 (φ x))) :
    Group.IsPositiveType φ := by
  rw [Group.isPositiveType_iff]; intro n g c
  have htend_quad : Tendsto
      (fun a ↦ ∑ p : Fin n, ∑ q : Fin n, c p * star (c q) * F a ((g q)⁻¹ * g p)) l
      (𝓝 (∑ p : Fin n, ∑ q : Fin n, c p * star (c q) * φ ((g q)⁻¹ * g p))) :=
    tendsto_finsetSum Finset.univ fun p _ ↦ tendsto_finsetSum Finset.univ fun q _ ↦
      (htend ((g q)⁻¹ * g p)).const_mul _
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp htend_quad)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun a ↦ ((hF a) n g c).1.symm)),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend_quad)
      (Eventually.of_forall fun a ↦ ((hF a) n g c).2)⟩

end AlgebraicPosType

section BochnerSynthesis

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- An operator family `A` over irreducible unitary models `models` is *Bochner trace-summable
positive* if each `A i` is positive and `i ↦ (models i).dim * (tr (A i)).re` is summable. -/
def IsBochnerPositiveFamily (models : ι → IrrepModel ℂ G)
    (A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) : Prop :=
  (∀ i : ι, (A i).IsPositive) ∧
    Summable fun i : ι ↦ ((models i).dim : ℝ) *
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim)) (A i).toLinearMap).re

/-- Characterization of `TauCeti.IsBochnerPositiveFamily`. -/
@[simp, grind =] theorem isBochnerPositiveFamily_iff {models : ι → IrrepModel ℂ G}
    {A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)} :
    IsBochnerPositiveFamily models A ↔ (∀ i : ι, (A i).IsPositive) ∧
      Summable fun i : ι ↦ ((models i).dim : ℝ) *
        (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim)) (A i).toLinearMap).re :=
  Iff.rfl

/-- The zero operator family is Bochner trace-summable positive. -/
theorem isBochnerPositiveFamily_zero (models : ι → IrrepModel ℂ G) :
    IsBochnerPositiveFamily models (fun _ ↦ 0) :=
  ⟨fun _ ↦ ContinuousLinearMap.isPositive_zero, by simp⟩

/-- Pointwise addition preserves `IsBochnerPositiveFamily`. -/
theorem IsBochnerPositiveFamily.add {models : ι → IrrepModel ℂ G}
    {A B : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hA : IsBochnerPositiveFamily models A) (hB : IsBochnerPositiveFamily models B) :
    IsBochnerPositiveFamily models (fun i ↦ A i + B i) :=
  ⟨fun i ↦ (hA.1 i).add (hB.1 i), (hA.2.add hB.2).congr fun i ↦ by
    rw [ContinuousLinearMap.toLinearMap_add, map_add, Complex.add_re, mul_add]⟩

/-- Single-block Fourier synthesis term `x ↦ (m.dim : ℂ) * tr(m.rep x ∘L T)` in `C(G, ℂ)`. -/
noncomputable def bochnerTerm (m : IrrepModel ℂ G)
    (T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) : C(G, ℂ) where
  toFun x := (m.dim : ℂ) *
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim)) (m.rep x ∘L T).toLinearMap
  continuous_toFun := continuous_const.mul <|
    (((traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).continuous.comp
      (m.continuous_rep.clm_comp continuous_const))).congr fun _ ↦ traceCLM_apply _

/-- Pointwise evaluation of `TauCeti.bochnerTerm`. -/
@[simp, grind =] theorem bochnerTerm_apply (m : IrrepModel ℂ G)
    (T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) (x : G) :
    bochnerTerm m T x = (m.dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim)) (m.rep x ∘L T).toLinearMap := by
  rw [bochnerTerm]; rfl

/-- Noncommutative Bochner synthesis `∑' i, bochnerTerm (models i) (A i) : C(G, ℂ)` attached to an
operator family `A` over `models`. -/
noncomputable def bochnerSynthesis (models : ι → IrrepModel ℂ G)
    (A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) : C(G, ℂ) :=
  ∑' i : ι, bochnerTerm (models i) (A i)

/-- Definitional unfolding of `TauCeti.bochnerSynthesis`. -/
theorem bochnerSynthesis_def (models : ι → IrrepModel ℂ G)
    (A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    bochnerSynthesis models A = ∑' i : ι, bochnerTerm (models i) (A i) := by
  rw [bochnerSynthesis]

private lemma sum_bochnerTerm_eq_fourierSynthesis (models : ι → IrrepModel ℂ G) (S : Finset ι)
    (A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    ∑ i ∈ S, bochnerTerm (models i) (A i) = fourierSynthesis models S A := by
  ext x; rw [sum_apply, fourierSynthesis_apply]
  exact Finset.sum_congr rfl fun i _ ↦ bochnerTerm_apply (models i) (A i) x

/-- **Single-block Fourier inversion for `bochnerTerm`:**
`(models j).fourierOp (bochnerTerm (models i) T) = if hj : j = i then hj ▸ T else 0`. -/
theorem fourierOp_bochnerTerm [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) [DecidableEq ι] (i j : ι)
    (T : EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models i).dim)) :
    (models j).fourierOp (bochnerTerm (models i) T) =
      if hj : j = i then hj ▸ T else 0 := by
  let F : ∀ r : ι,
      EuclideanSpace ℂ (Fin (models r).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models r).dim) :=
    fun r ↦ if hr : r = i then hr ▸ T else 0
  have hsyn : bochnerTerm (models i) T = fourierSynthesis models {i} F := by
    rw [← sum_bochnerTerm_eq_fourierSynthesis, Finset.sum_singleton]; simp [F]
  rw [hsyn, fourierOp_fourierSynthesis h {i} F j]
  split_ifs with h1 <;> simp_all [F]

/-- Diagonal Fourier inversion: `(models i).fourierOp (bochnerTerm (models i) T) = T`. -/
@[simp] theorem fourierOp_bochnerTerm_self [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (i : ι)
    (T : EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models i).dim)) :
    (models i).fourierOp (bochnerTerm (models i) T) = T := by
  classical
  simpa using fourierOp_bochnerTerm h i i T

/-- Synthesis orthogonality of `bochnerTerm` at distinct skeleton indices `j ≠ i`. -/
theorem fourierOp_bochnerTerm_of_ne [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {i j : ι} (hji : j ≠ i)
    (T : EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models i).dim)) :
    (models j).fourierOp (bochnerTerm (models i) T) = 0 := by
  classical
  simpa [hji] using fourierOp_bochnerTerm h i j T

/-- **Weierstrass $M$-test in `C(G, ℂ)` for `bochnerTerm`.** Every Bochner trace-summable positive
family defines an unconditionally norm-summable series of continuous functions in `C(G, ℂ)`. -/
theorem summable_bochnerTerm [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hA : IsBochnerPositiveFamily models A) :
    Summable fun i : ι ↦ bochnerTerm (models i) (A i) := by
  refine Summable.of_norm_bounded hA.2 fun i ↦ ?_
  have htr_nn : 0 ≤ (LinearMap.trace ℂ _ (A i).toLinearMap).re :=
    (Complex.nonneg_iff.mp (hA.1 i).toLinearMap.trace_nonneg).1
  refine (ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg _) htr_nn)).mpr fun x ↦ ?_
  rw [bochnerTerm_apply, norm_mul, RCLike.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((trace_rep_comp_isPositiveType_and_norm_le (models i).isUnitary (hA.1 i)).2 x)
    (Nat.cast_nonneg _)

/-- Unconditional uniform convergence (`HasSum` in `C(G, ℂ)`) of `bochnerTerm` to
`bochnerSynthesis models A`. -/
theorem hasSum_bochnerTerm [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hA : IsBochnerPositiveFamily models A) :
    HasSum (fun i : ι ↦ bochnerTerm (models i) (A i)) (bochnerSynthesis models A) := by
  rw [bochnerSynthesis_def]; exact (summable_bochnerTerm hA).hasSum

/-- Pointwise evaluation of `bochnerSynthesis models A` as an unconditionally convergent complex
series when `IsBochnerPositiveFamily models A` holds. -/
theorem bochnerSynthesis_apply [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hA : IsBochnerPositiveFamily models A) (x : G) :
    bochnerSynthesis models A x = ∑' i : ι, ((models i).dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        ((models i).rep x ∘L A i).toLinearMap := by
  have hpt : HasSum (fun i : ι ↦ (ContinuousMap.evalCLM ℂ x) (bochnerTerm (models i) (A i)))
      ((ContinuousMap.evalCLM ℂ x) (bochnerSynthesis models A)) :=
    (hasSum_bochnerTerm hA).mapL (ContinuousMap.evalCLM ℂ x)
  exact hpt.tsum_eq.symm

/-- **Noncommutative Bochner synthesis produces a continuous function of positive type.** -/
theorem isPositiveType_bochnerSynthesis [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hA : IsBochnerPositiveFamily models A) :
    Group.IsPositiveType (bochnerSynthesis models A) := by
  refine isPositiveType_of_tendsto (l := atTop)
    (F := fun S : Finset ι ↦ fun x : G ↦ ∑ i ∈ S, bochnerTerm (models i) (A i) x) ?_ ?_
  · intro S
    have hfun : (fun x : G ↦ ∑ i ∈ S, bochnerTerm (models i) (A i) x) =
        ∑ i ∈ S, ((models i).dim : ℝ) •
          fun x : G ↦ LinearMap.trace ℂ _ ((models i).rep x ∘L A i).toLinearMap := by
      ext x; simp [bochnerTerm_apply, Complex.real_smul]
    rw [hfun]
    exact Group.IsPositiveType.sum S fun i _ ↦
      (trace_rep_comp_isPositiveType_and_norm_le (models i).isUnitary (hA.1 i)).1.smul_of_nonneg
        (Nat.cast_nonneg _)
  · intro x
    have hpt : HasSum (fun i : ι ↦ bochnerTerm (models i) (A i) x)
        (bochnerSynthesis models A x) :=
      (hasSum_bochnerTerm hA).mapL (ContinuousMap.evalCLM ℂ x)
    exact hpt

/-- **Fourier inversion for `bochnerSynthesis`.** Over any irreducible skeleton
`h : IsIrrepSkeleton models`, the `j`-th operator-valued Fourier coefficient of
`bochnerSynthesis models A` recovers `A j`. -/
theorem fourierOp_bochnerSynthesis [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models)
    {A : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hA : IsBochnerPositiveFamily models A) (j : ι) :
    (models j).fourierOp (bochnerSynthesis models A) = A j := by
  classical
  have htend_four : HasSum
      (fun i : ι ↦ fourierOpCM (models j) (bochnerTerm (models i) (A i)))
      (fourierOpCM (models j) (bochnerSynthesis models A)) :=
    (hasSum_bochnerTerm hA).mapL (fourierOpCM (models j))
  have htend_atTop : Tendsto
      (fun S : Finset ι ↦ ∑ i ∈ S, fourierOpCM (models j) (bochnerTerm (models i) (A i)))
      atTop (𝓝 (fourierOpCM (models j) (bochnerSynthesis models A))) := htend_four
  have hev : (fun S : Finset ι ↦ ∑ i ∈ S, fourierOpCM (models j) (bochnerTerm (models i) (A i)))
      =ᶠ[atTop] fun _ ↦ A j := by
    filter_upwards [Filter.eventually_ge_atTop {j}] with S hS
    rw [← map_sum]
    have hm : fourierOpCM (models j) (∑ i ∈ S, bochnerTerm (models i) (A i)) =
        (models j).fourierOp (fourierSynthesis models S A) := by
      rw [sum_bochnerTerm_eq_fourierSynthesis]; rfl
    rw [hm, fourierOp_fourierSynthesis h S A j,
      ite_eq_left_iff.mpr fun hj ↦ absurd (hS (Finset.mem_singleton_self j)) hj]
  exact tendsto_nhds_unique htend_atTop (tendsto_const_nhds.congr' hev.symm)

end BochnerSynthesis

/-! ### Domain-authentic `[Nontrivial]` witnesses for `IsBochnerPositiveFamily` -/

section BochnerPositiveFamilyWitnesses

/-- Positivity witness `(0 : ℝ) < 1` for `AddCircle (1 : ℝ)` Bochner-family examples. -/
local instance instFactZeroLtOneSynthesis : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- **Positive `[Nontrivial]` witness for `IsBochnerPositiveFamily`:** the single-mode identity
operator at mode `1 : ℤ` on `Multiplicative (AddCircle (1 : ℝ))` is Bochner trace-summable
positive and nonzero. -/
theorem isBochnerPositiveFamily_single_id_addCircle :
    IsBochnerPositiveFamily (fourierIrrepModel (1 : ℝ))
      (fun n : ℤ ↦ if n = 1 then ContinuousLinearMap.id ℂ _ else 0) := by
  refine ⟨fun n ↦ ?_, summable_of_ne_finset_zero (s := ({1} : Finset ℤ)) fun n hn ↦ ?_⟩
  · dsimp only
    split_ifs
    · rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.coe_id]
      exact LinearMap.isPositive_id
    · exact ContinuousLinearMap.isPositive_zero
  · have hne : n ≠ 1 := by simpa using hn
    simp [hne]

/-- **Negative `[Nontrivial]` witness (positivity failure):** the single-mode `-id` family at mode
`0 : ℤ` on `Multiplicative (AddCircle (1 : ℝ))` is trace-summable yet fails
`IsBochnerPositiveFamily`. -/
theorem not_isBochnerPositiveFamily_neg_id_addCircle :
    ¬ IsBochnerPositiveFamily (fourierIrrepModel (1 : ℝ))
      (fun n : ℤ ↦ if n = 0 then -ContinuousLinearMap.id ℂ _ else 0) := by
  intro hB
  set v := (fourierIrrepModel (1 : ℝ) 0).basis ⟨0, (fourierIrrepModel (1 : ℝ) 0).dim_pos⟩
  have hpos := (hB.1 0).re_inner_nonneg_left v
  simp only [↓reduceIte, neg_apply, ContinuousLinearMap.id_apply,
    inner_neg_left, map_neg, RCLike.re_to_complex] at hpos
  have hnorm : ‖v‖ = 1 := (fourierIrrepModel (1 : ℝ) 0).basis.orthonormal.1 _
  have hre : (⟪v, v⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  linarith

/-- **Negative `[Nontrivial]` witness (trace-summability failure):** the constant-identity family
on `Multiplicative (AddCircle (1 : ℝ))` has every operator positive self-adjoint yet fails
`IsBochnerPositiveFamily` because its weighted trace sum diverges over `ℤ`. -/
theorem not_isBochnerPositiveFamily_const_id_addCircle :
    ¬ IsBochnerPositiveFamily (fourierIrrepModel (1 : ℝ))
      (fun _ : ℤ ↦ ContinuousLinearMap.id ℂ _) := by
  intro hB
  have h1 : Summable (fun _ : ℤ ↦ (1 : ℝ)) := hB.2.congr fun n ↦ by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin,
      fourierIrrepModel_dim]
    norm_num
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1.tendsto_cofinite_zero
  exact one_ne_zero h01

end BochnerPositiveFamilyWitnesses

end TauCeti

end
