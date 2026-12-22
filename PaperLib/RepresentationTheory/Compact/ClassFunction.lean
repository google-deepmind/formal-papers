module

public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Central Reynolds Averaging, Continuous Convolution, and Uniform Character Completeness

Continuous class functions, central Reynolds averaging, the continuous convolution Banach
$*$-algebra and its center, matrix-coefficient and character convolution orthogonality, uniform
character completeness, conjugacy separation, and abelian/non-abelian witnesses on compact groups.

## Main declarations

* `TauCeti.IsClassFunction`, `TauCeti.classFunctionSubmodule`,
  `TauCeti.classFunctionStarSubalgebra`, `TauCeti.conjAverage`, `TauCeti.conjAverage_eq_self_iff`,
  `TauCeti.toLp_conjAverage_eq_starProjection`.
* `TauCeti.continuousConv`, `TauCeti.continuousConv_assoc`, `TauCeti.convInvolution`,
  `TauCeti.convInvolution_continuousConv`, `TauCeti.forall_continuousConv_comm_iff_isClassFunction`.
* `ContRepresentation.continuousConv_matrixCoeff_of_isEmpty_equiv`,
  `ContRepresentation.continuousConv_matrixCoeff_self`,
  `ContRepresentation.conjAverage_matrixCoeff`, `ContRepresentation.continuousConv_character_self`.
* `TauCeti.characterSpan`, `TauCeti.IsIrrepSkeleton.exists_mem_span_character_norm_sub_lt`,
  `TauCeti.IsIrrepSkeleton.exists_conj_eq_iff_forall_character_eq`,
  `TauCeti.IsIrrepSkeleton.isConj_iff_forall_character_eq`.
* `TauCeti.permDirac`, `TauCeti.not_isClassFunction_permDirac_swap01`,
  `TauCeti.continuousConv_permDirac_swap01_swap12_ne`, `TauCeti.isClassFunction_fourier_one`,
  `TauCeti.fourier_one_ne_const`, `TauCeti.continuousConv_comm_addCircle_one`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti
/-! ### Continuous class functions and central Reynolds projection -/
section IsClassFunction
variable {G E : Type*} [Group G]
/-- A function `f : G → E` on a group `G` is a *class function* if `f (h * g * h⁻¹) = f g` for all
`g, h : G`. -/
def IsClassFunction (f : G → E) : Prop := ∀ g h : G, f (h * g * h⁻¹) = f g

/-- Characterization of `TauCeti.IsClassFunction`. -/
@[simp, grind =] theorem isClassFunction_iff {f : G → E} :
    IsClassFunction f ↔ ∀ g h : G, f (h * g * h⁻¹) = f g := (Iff.rfl)

/-- Constant maps on a group are class functions. -/
theorem isClassFunction_const (v : E) : IsClassFunction (fun _ : G ↦ v) := fun _ _ ↦ rfl

/-- On a commutative group every function is a class function. -/
theorem isClassFunction_of_commGroup {H : Type*} [CommGroup H] (f : H → E) : IsClassFunction f :=
  fun g h ↦ by rw [mul_comm h g, mul_inv_cancel_right]

/-- Postcomposing a class function with any map preserves `IsClassFunction`. -/
theorem IsClassFunction.comp {F : Type*} {f : G → E} (hf : IsClassFunction f) (φ : E → F) :
    IsClassFunction (φ ∘ f) := fun g h ↦ congrArg φ (hf g h)

/-- Precomposing a class function with a group homomorphism preserves `IsClassFunction`. -/
theorem IsClassFunction.comp_monoidHom {H : Type*} [Group H] {f : G → E}
    (hf : IsClassFunction f) (ψ : H →* G) : IsClassFunction (f ∘ ψ) := fun g h ↦ by
  change f (ψ (h * g * h⁻¹)) = f (ψ g); rw [map_mul, map_mul, map_inv]; exact hf (ψ g) (ψ h)

/-- A class function takes equal values on conjugate group elements. -/
theorem IsClassFunction.apply_eq_of_isConj {f : G → E} (hf : IsClassFunction f) {g₁ g₂ : G}
    (hconj : IsConj g₁ g₂) : f g₁ = f g₂ := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hconj; exact (hf g₁ u).symm

/-- A function `f : G → E` is a class function iff `f (x * y) = f (y * x)` for all `x, y : G`. -/
theorem isClassFunction_iff_mul_comm {f : G → E} :
    IsClassFunction f ↔ ∀ x y : G, f (x * y) = f (y * x) :=
  ⟨fun hf x y ↦ by simpa [mul_assoc] using hf (y * x) x,
    fun h g u ↦ by simpa [mul_assoc] using h (u * g) u⁻¹⟩

/-- Precomposing a class function with group inversion yields a class function. -/
theorem IsClassFunction.comp_inv {f : G → E} (hf : IsClassFunction f) :
    IsClassFunction (fun g ↦ f g⁻¹) := fun g h ↦ by
  change f (h * g * h⁻¹)⁻¹ = f g⁻¹
  rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group, hf g⁻¹ h]

/-- The zero function on a group is a class function. -/
theorem IsClassFunction.zero [Zero E] : IsClassFunction (0 : G → E) := fun _ _ ↦ rfl

/-- Pointwise sum of two class functions is a class function. -/
theorem IsClassFunction.add [Add E] {f₁ f₂ : G → E}
    (hf₁ : IsClassFunction f₁) (hf₂ : IsClassFunction f₂) : IsClassFunction (f₁ + f₂) :=
  fun g h ↦ congrArg₂ (· + ·) (hf₁ g h) (hf₂ g h)

/-- Pointwise negation of a class function is a class function. -/
theorem IsClassFunction.neg [Neg E] {f : G → E} (hf : IsClassFunction f) : IsClassFunction (-f) :=
  fun g h ↦ congrArg Neg.neg (hf g h)

/-- Pointwise difference of two class functions is a class function. -/
theorem IsClassFunction.sub [Sub E] {f₁ f₂ : G → E}
    (hf₁ : IsClassFunction f₁) (hf₂ : IsClassFunction f₂) : IsClassFunction (f₁ - f₂) :=
  fun g h ↦ congrArg₂ (· - ·) (hf₁ g h) (hf₂ g h)

/-- Pointwise scalar multiple of a class function is a class function. -/
theorem IsClassFunction.smul {R : Type*} [SMul R E] {f : G → E} (c : R) (hf : IsClassFunction f) :
    IsClassFunction (c • f) := fun g h ↦ congrArg (c • ·) (hf g h)

/-- Pointwise product of two class functions is a class function. -/
theorem IsClassFunction.mul [Mul E] {f₁ f₂ : G → E}
    (hf₁ : IsClassFunction f₁) (hf₂ : IsClassFunction f₂) : IsClassFunction (f₁ * f₂) :=
  fun g h ↦ congrArg₂ (· * ·) (hf₁ g h) (hf₂ g h)

/-- Pointwise `⋆`-involution of a class function is a class function. -/
theorem IsClassFunction.star [Star E] {f : G → E} (hf : IsClassFunction f) :
    IsClassFunction (star f) := fun g h ↦ congrArg Star.star (hf g h)
end IsClassFunction
section ContinuousClassFunctionSubstructures
variable (𝕜 G E : Type*) [Group G] [TopologicalSpace G]
/-- The `𝕜`-submodule `C_cl(G, E) ⊆ C(G, E)` of continuous `E`-valued class functions on `G`. -/
def classFunctionSubmodule [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] : Submodule 𝕜 C(G, E) where
  carrier := {f | IsClassFunction f}
  zero_mem' := IsClassFunction.zero
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  smul_mem' c _ hf := hf.smul c

variable {𝕜 G E} in
/-- Membership characterization for `TauCeti.classFunctionSubmodule`. -/
@[simp, grind =] theorem mem_classFunctionSubmodule_iff [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] {f : C(G, E)} :
    f ∈ classFunctionSubmodule 𝕜 G E ↔ IsClassFunction f := (Iff.rfl)

/-- Continuous class functions into a commutative topological `⋆`-algebra `A` form a pointwise
`⋆`-subalgebra of `C(G, A)`. -/
def classFunctionStarSubalgebra [CommSemiring 𝕜] [StarRing 𝕜]
    {A : Type*} [CommSemiring A] [StarRing A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [ContinuousStar A] [Algebra 𝕜 A] [StarModule 𝕜 A] : StarSubalgebra 𝕜 C(G, A) where
  carrier := {f | IsClassFunction f}
  mul_mem' hf₁ hf₂ := hf₁.mul hf₂
  one_mem' _ _ := rfl
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  zero_mem' := IsClassFunction.zero
  algebraMap_mem' _ _ _ := rfl
  star_mem' hf := hf.star

variable {𝕜 G} in
/-- Membership characterization for `TauCeti.classFunctionStarSubalgebra`. -/
@[simp, grind =] theorem mem_classFunctionStarSubalgebra_iff [CommSemiring 𝕜] [StarRing 𝕜]
    {A : Type*} [CommSemiring A] [StarRing A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [ContinuousStar A] [Algebra 𝕜 A] [StarModule 𝕜 A] {f : C(G, A)} :
    f ∈ classFunctionStarSubalgebra 𝕜 G (A := A) ↔ IsClassFunction f := (Iff.rfl)

/-- `classFunctionSubmodule 𝕜 G E` is closed in `C(G, E)` whenever `E` is `T2`. -/
theorem isClosed_classFunctionSubmodule [Semiring 𝕜] [TopologicalSpace E] [T2Space E]
    [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] :
    IsClosed (classFunctionSubmodule 𝕜 G E : Set C(G, E)) := by
  rw [show (classFunctionSubmodule 𝕜 G E : Set C(G, E)) =
      ⋂ (g : G) (h : G), {f : C(G, E) | f (h * g * h⁻¹) = f g} by ext f; simp [IsClassFunction]]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun h ↦
    isClosed_eq (continuous_eval_const (h * g * h⁻¹)) (continuous_eval_const g)

/-- On a commutative topological group, every continuous map lies in `classFunctionSubmodule`. -/
theorem classFunctionSubmodule_eq_top_of_commGroup {H : Type*} [CommGroup H] [TopologicalSpace H]
    [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] : classFunctionSubmodule 𝕜 H E = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ isClassFunction_of_commGroup f
end ContinuousClassFunctionSubstructures
section ConjAverage
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
private noncomputable def conjCurry {F : Type*} [TopologicalSpace F] (f : C(G, F)) :
    C(G, C(G, F)) := ContinuousMap.curry
  ⟨fun p ↦ f (p.2 * p.1 * p.2⁻¹), f.continuous.comp
    ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)⟩

private noncomputable def conjCurryCLM : C(G, E) →L[𝕜] C(G, C(G, E)) :=
  LinearMap.mkContinuous
    { toFun := conjCurry G, map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦
        (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ f.norm_coe_le_norm _

/-- The *central Reynolds averaging operator* `conjAverage G : C(G, E) →L[𝕜] C(G, E)` on a compact
topological group `G`, sending `f` to `g ↦ ∫ h, f (h * g * h⁻¹) ∂haarProb G`. -/
noncomputable def conjAverage : C(G, E) →L[𝕜] C(G, E) :=
  ((haarAverage G (𝕜 := 𝕜) (V := E)).compLeftContinuous 𝕜 G).comp
    (conjCurryCLM G (𝕜 := 𝕜) (E := E))

/-- Pointwise Bochner integral formula for `TauCeti.conjAverage`. -/
theorem conjAverage_apply_apply (f : C(G, E)) (g : G) :
    conjAverage G (𝕜 := 𝕜) f g = ∫ h, f (h * g * h⁻¹) ∂haarProb G := by
  change haarAverage G (𝕜 := 𝕜) (conjCurry G f g) = _; rw [haarAverage_apply]; rfl

/-- Evaluation of `TauCeti.conjAverage` in terms of `TauCeti.haarAverage`. -/
theorem conjAverage_apply_eq_haarAverage (f : C(G, E)) (g : G) :
    conjAverage G (𝕜 := 𝕜) f g = haarAverage G (𝕜 := 𝕜) ⟨fun h ↦ f (h * g * h⁻¹),
      f.continuous.comp ((continuous_id.mul continuous_const).mul continuous_id.inv)⟩ := (rfl)

/-- Central Reynolds averaging is contractive in the supremum norm on `C(G, E)`. -/
theorem norm_conjAverage_apply_le (f : C(G, E)) : ‖conjAverage G (𝕜 := 𝕜) f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun g ↦
    (norm_haarAverage_apply_le G (conjCurry G f g)).trans
      ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ f.norm_coe_le_norm _)

/-- The operator norm of `TauCeti.conjAverage` is at most `1`. -/
theorem norm_conjAverage_le_one : ‖conjAverage G (𝕜 := 𝕜) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_conjAverage_apply_le G f

/-- Central Reynolds averaging fixes constant continuous functions. -/
@[simp] theorem conjAverage_const [CompleteSpace E] (v : E) :
    conjAverage G (𝕜 := 𝕜) (ContinuousMap.const G v) = ContinuousMap.const G v := by
  ext g; rw [conjAverage_apply_eq_haarAverage]; exact haarAverage_const G v

/-- On a complete nontrivial normed space `E`, `TauCeti.conjAverage` has operator norm `1`. -/
theorem norm_conjAverage_eq_one [CompleteSpace E] [Nontrivial E] :
    ‖conjAverage G (𝕜 := 𝕜) (E := E)‖ = 1 := by
  refine le_antisymm (norm_conjAverage_le_one G) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : ‖ContinuousMap.const G v‖ = ‖v‖ := by
    rw [← (ContinuousMap.linearIsometryBoundedOfCompact G E 𝕜).norm_map]
    exact BoundedContinuousFunction.norm_const_eq v
  simpa [conjAverage_const, hnorm, norm_ne_zero_iff.mpr hv] using
    (conjAverage G (𝕜 := 𝕜) (E := E)).ratio_le_opNorm (ContinuousMap.const G v)
variable {G}
/-- For every `f : C(G, E)`, `conjAverage G f` is a continuous class function. -/
theorem isClassFunction_conjAverage (f : C(G, E)) :
    IsClassFunction (conjAverage G (𝕜 := 𝕜) f) := fun g u ↦ by
  have hcomp : conjCurry G f (u * g * u⁻¹) = (conjCurry G f g).comp (ContinuousMap.mulRight u) := by
    ext h; simp [conjCurry, mul_assoc]
  exact (congrArg (haarAverage G (𝕜 := 𝕜)) hcomp).trans
    (haarAverage_comp_mulRight G (conjCurry G f g) u)

/-- The image of any continuous map under `conjAverage G` lies in `classFunctionSubmodule`. -/
theorem conjAverage_mem_classFunctionSubmodule (f : C(G, E)) :
    conjAverage G (𝕜 := 𝕜) f ∈ classFunctionSubmodule 𝕜 G E := isClassFunction_conjAverage f

/-- A continuous class function into a complete normed space is fixed by `conjAverage G`. -/
theorem IsClassFunction.conjAverage_eq [CompleteSpace E] {f : C(G, E)} (hf : IsClassFunction f) :
    conjAverage G (𝕜 := 𝕜) f = f := by
  ext g
  exact (congrArg (haarAverage G (𝕜 := 𝕜)) (ContinuousMap.ext (hf g))).trans
    (haarAverage_const G (f g))

/-- Fixed-point characterization of `TauCeti.conjAverage`: for complete `E`, `conjAverage G f = f`
holds iff `f` is a class function. -/
@[simp] theorem conjAverage_eq_self_iff [CompleteSpace E] {f : C(G, E)} :
    conjAverage G (𝕜 := 𝕜) f = f ↔ IsClassFunction f :=
  ⟨fun h ↦ h ▸ isClassFunction_conjAverage f, fun hf ↦ hf.conjAverage_eq⟩

/-- Idempotence of `TauCeti.conjAverage` on continuous functions. -/
@[simp] theorem conjAverage_conjAverage [CompleteSpace E] (f : C(G, E)) :
    conjAverage G (𝕜 := 𝕜) (conjAverage G (𝕜 := 𝕜) f) = conjAverage G (𝕜 := 𝕜) f :=
  (isClassFunction_conjAverage f).conjAverage_eq

/-- Operator idempotence `conjAverage G ∘L conjAverage G = conjAverage G`. -/
@[simp] theorem conjAverage_comp_self [CompleteSpace E] :
    (conjAverage G (𝕜 := 𝕜) (E := E)).comp (conjAverage G (𝕜 := 𝕜) (E := E)) =
      conjAverage G (𝕜 := 𝕜) (E := E) :=
  ContinuousLinearMap.ext (conjAverage_conjAverage (G := G) (𝕜 := 𝕜))

/-- `conjAverage G` is a `𝕜`-linear projection onto `classFunctionSubmodule 𝕜 G E`. -/
theorem isProj_classFunctionSubmodule_conjAverage [CompleteSpace E] :
    LinearMap.IsProj (classFunctionSubmodule 𝕜 G E)
      (conjAverage G (𝕜 := 𝕜) (E := E)).toLinearMap :=
  ⟨conjAverage_mem_classFunctionSubmodule, fun _ hf ↦ IsClassFunction.conjAverage_eq hf⟩
end ConjAverage
section ConjAverageL2Bridge
variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
private noncomputable def conjTranslate (f : C(G, 𝕜)) : C(G, C(G, 𝕜)) :=
  ContinuousMap.curry ⟨fun p : G × G ↦ f (p.1 * p.2 * p.1⁻¹),
    f.continuous.comp ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)⟩

private theorem conjTranslate_toLp (f : C(G, 𝕜)) (h : G) :
    ContinuousMap.toLp 2 (haarProb G) 𝕜 (conjTranslate f h) =
      conjLpₗᵢ 𝕜 h (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) := by
  rw [show conjTranslate f h = f.comp ⟨fun g ↦ h * g * h⁻¹,
      (continuous_const.mul continuous_id).mul continuous_const⟩ from ContinuousMap.ext fun _ ↦ rfl,
    conjLpₗᵢ_apply]
  exact (Lp.compMeasurePreserving_toLp 𝕜 f _ (measurePreserving_conj (haarProb G) h)).symm

/-- **The `L²` orthogonal-projection bridge for central Reynolds averaging.** -/
theorem toLp_conjAverage_eq_starProjection (f : C(G, 𝕜)) :
    ContinuousMap.toLp 2 (haarProb G) 𝕜 (conjAverage G (𝕜 := 𝕜) f) =
      (classFunctionLp 𝕜 𝕜 2 (haarProb G)).starProjection
        (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (toLp_mem_classFunctionLp 2 _ (isClassFunction_conjAverage f)) fun w hw ↦ ?_
  let ψ : G → Lp 𝕜 2 (haarProb G) := fun h ↦ conjLpₗᵢ 𝕜 h (ContinuousMap.toLp 2 (haarProb G) 𝕜 f)
  have hint_cm : Integrable (conjTranslate f) (haarProb G) :=
    integrable_continuousMap G (conjTranslate f)
  have heq_cm : conjAverage G (𝕜 := 𝕜) f = ∫ h, conjTranslate f h ∂haarProb G := by
    ext g; rw [conjAverage_apply_apply]
    simpa [conjTranslate] using (ContinuousMap.evalCLM 𝕜 g).integral_comp_comm hint_cm
  have heq_lp : ContinuousMap.toLp 2 (haarProb G) 𝕜 (conjAverage G (𝕜 := 𝕜) f) =
      ∫ h, ψ h ∂haarProb G := by
    rw [heq_cm, ← (ContinuousMap.toLp 2 (haarProb G) 𝕜).integral_comp_comm hint_cm]
    exact integral_congr_ae (Filter.Eventually.of_forall (conjTranslate_toLp f))
  have hint_lp : Integrable ψ (haarProb G) :=
    (integrable_continuousMap G ⟨_, (ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜).continuous.comp
      (conjTranslate f).continuous⟩).congr (Filter.Eventually.of_forall (conjTranslate_toLp f))
  have hconst : ∀ h : G, ⟪w, ψ h⟫_𝕜 = ⟪w, ContinuousMap.toLp 2 (haarProb G) 𝕜 f⟫_𝕜 := fun h ↦ by
    conv_lhs => rw [← conjLpₗᵢ_apply_of_mem_classFunctionLp hw h]
    exact (conjLpₗᵢ (E := 𝕜) (p := 2) (μ := haarProb G) 𝕜 h).toLinearIsometry.inner_map_map _ _
  have hinner : ⟪w, ContinuousMap.toLp 2 (haarProb G) 𝕜 f -
      ContinuousMap.toLp 2 (haarProb G) 𝕜 (conjAverage G (𝕜 := 𝕜) f)⟫_𝕜 = 0 := by
    rw [inner_sub_right, heq_lp, ← integral_inner hint_lp w,
      integral_congr_ae (Filter.Eventually.of_forall hconst)]; simp
  rw [← inner_conj_symm, hinner, map_zero]
end ConjAverageL2Bridge
/-! ### Continuous convolution Banach $*$-algebra and center -/
section ConvInvolution
variable {𝕜 G : Type*} [Star 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜]
  [Group G] [TopologicalSpace G] [ContinuousInv G]
/-- The *convolution involution* `f^\vee : C(G, 𝕜)` sending `x` to `star (f x⁻¹)`. -/
def convInvolution (f : C(G, 𝕜)) : C(G, 𝕜) :=
  ⟨fun x ↦ star (f x⁻¹), continuous_star.comp (f.continuous.comp continuous_inv)⟩

/-- Definitional unfolding of `TauCeti.convInvolution`. -/
theorem convInvolution_def (f : C(G, 𝕜)) : convInvolution f =
    ⟨fun x ↦ star (f x⁻¹), continuous_star.comp (f.continuous.comp continuous_inv)⟩ := (rfl)

/-- Pointwise evaluation of `TauCeti.convInvolution`. -/
@[simp, grind =] theorem convInvolution_apply (f : C(G, 𝕜)) (x : G) :
    convInvolution f x = star (f x⁻¹) := (rfl)

/-- Continuous class functions are closed under `TauCeti.convInvolution`. -/
theorem IsClassFunction.convInvolution {f : C(G, 𝕜)} (hf : IsClassFunction f) :
    IsClassFunction (TauCeti.convInvolution f) := fun g h ↦ by
  rw [convInvolution_apply, convInvolution_apply, show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group,
    hf g⁻¹ h]
end ConvInvolution
section ConvInvolutionLinear
variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [ContinuousInv G]
/-- Convolution involution fixes `0`. -/
@[simp, grind =] theorem convInvolution_zero : convInvolution (0 : C(G, 𝕜)) = 0 := by ext; simp

/-- Additivity of `TauCeti.convInvolution`. -/
@[simp, grind =] theorem convInvolution_add (f₁ f₂ : C(G, 𝕜)) :
    convInvolution (f₁ + f₂) = convInvolution f₁ + convInvolution f₂ := by ext; simp

/-- Conjugate-linearity of `TauCeti.convInvolution` under scalar multiplication. -/
@[simp, grind =] theorem convInvolution_smul (c : 𝕜) (f : C(G, 𝕜)) :
    convInvolution (c • f) = star c • convInvolution f := by ext; simp

/-- Involutivity `(f^\vee)^\vee = f` of `TauCeti.convInvolution`. -/
@[simp, grind =] theorem convInvolution_convInvolution (f : C(G, 𝕜)) :
    convInvolution (convInvolution f) = f := by ext; simp

/-- Uniform-norm isometry `‖convInvolution f‖ = ‖f‖`. -/
@[simp] theorem norm_convInvolution [CompactSpace G] (f : C(G, 𝕜)) : ‖convInvolution f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ by
    rw [convInvolution_apply, norm_star]; exact f.norm_coe_le_norm x⁻¹) ?_
  conv_lhs => rw [← convInvolution_convInvolution f]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ by
    rw [convInvolution_apply, norm_star]; exact (convInvolution f).norm_coe_le_norm x⁻¹
end ConvInvolutionLinear
section ContinuousConvolution
variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
/-- Continuous convolution `f₁ * f₂ : C(G, 𝕜)` of two continuous scalar functions on `G`. -/
noncomputable def continuousConv (f₁ f₂ : C(G, 𝕜)) : C(G, 𝕜) :=
  convolutionCLM f₁ (ContinuousMap.toLp 2 (haarProb G) 𝕜 f₂)

/-- Definitional unfolding of `TauCeti.continuousConv`. -/
theorem continuousConv_def (f₁ f₂ : C(G, 𝕜)) :
    continuousConv f₁ f₂ = convolutionCLM f₁ (ContinuousMap.toLp 2 (haarProb G) 𝕜 f₂) := (rfl)

/-- Left-zero absorption for `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_zero_left (f : C(G, 𝕜)) :
    continuousConv (0 : C(G, 𝕜)) f = 0 := by simp [continuousConv_def]

/-- Right-zero absorption for `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_zero_right (f : C(G, 𝕜)) :
    continuousConv f (0 : C(G, 𝕜)) = 0 := by simp [continuousConv_def]

/-- Left additivity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_add_left (f₁ f₂ g : C(G, 𝕜)) :
    continuousConv (f₁ + f₂) g = continuousConv f₁ g + continuousConv f₂ g := by
  simp [continuousConv_def]

/-- Right additivity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_add_right (f g₁ g₂ : C(G, 𝕜)) :
    continuousConv f (g₁ + g₂) = continuousConv f g₁ + continuousConv f g₂ := by
  simp [continuousConv_def]

/-- Left scalar homogeneity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_smul_left (c : 𝕜) (f g : C(G, 𝕜)) :
    continuousConv (c • f) g = c • continuousConv f g := by simp [continuousConv_def]

/-- Right scalar homogeneity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_smul_right (c : 𝕜) (f g : C(G, 𝕜)) :
    continuousConv f (c • g) = c • continuousConv f g := by simp [continuousConv_def]

/-- Left negation linearity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_neg_left (f g : C(G, 𝕜)) :
    continuousConv (-f) g = -continuousConv f g := by
  simpa using continuousConv_smul_left (-1 : 𝕜) f g

/-- Right negation linearity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_neg_right (f g : C(G, 𝕜)) :
    continuousConv f (-g) = -continuousConv f g := by
  simpa using continuousConv_smul_right (-1 : 𝕜) f g

/-- Left subtraction linearity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_sub_left (f₁ f₂ g : C(G, 𝕜)) :
    continuousConv (f₁ - f₂) g = continuousConv f₁ g - continuousConv f₂ g := by
  rw [sub_eq_add_neg, continuousConv_add_left, continuousConv_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `TauCeti.continuousConv`. -/
@[simp, grind =] theorem continuousConv_sub_right (f g₁ g₂ : C(G, 𝕜)) :
    continuousConv f (g₁ - g₂) = continuousConv f g₁ - continuousConv f g₂ := by
  rw [sub_eq_add_neg, continuousConv_add_right, continuousConv_neg_right, ← sub_eq_add_neg]

/-- Right-variable integral formula `(f₁ * f₂)(x) = ∫ y, f₁ (x * y⁻¹) * f₂ y ∂haarProb G`. -/
theorem continuousConv_apply_eq_integral_mul_inv (f₁ f₂ : C(G, 𝕜)) (x : G) :
    continuousConv f₁ f₂ x = ∫ y, f₁ (x * y⁻¹) * f₂ y ∂haarProb G := by
  rw [continuousConv_def, convolutionCLM_apply_apply]; refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (haarProb G) (𝕜 := 𝕜) f₂] with y hy
  exact congrArg (f₁ (x * y⁻¹) * ·) hy

/-- Left-variable integral formula `(f₁ * f₂)(x) = ∫ z, f₁ z * f₂ (z⁻¹ * x) ∂haarProb G`. -/
theorem continuousConv_apply_eq_integral_inv_mul (f₁ f₂ : C(G, 𝕜)) (x : G) :
    continuousConv f₁ f₂ x = ∫ z, f₁ z * f₂ (z⁻¹ * x) ∂haarProb G :=
  convolutionCLM_toLp_apply f₁ f₂ x

/-- The `L²` class of `continuousConv f₁ f₂` equals `convolutionOperator f₁` on `f₂`. -/
theorem toLp_continuousConv (f₁ f₂ : C(G, 𝕜)) :
    ContinuousMap.toLp 2 (haarProb G) 𝕜 (continuousConv f₁ f₂) =
      convolutionOperator f₁ (ContinuousMap.toLp 2 (haarProb G) 𝕜 f₂) :=
  (convolutionOperator_apply f₁ _).symm

/-- Submultiplicativity `‖continuousConv f₁ f₂‖ ≤ ‖f₁‖ * ‖f₂‖` in the uniform norm on `C(G, 𝕜)`. -/
theorem norm_continuousConv_le (f₁ f₂ : C(G, 𝕜)) : ‖continuousConv f₁ f₂‖ ≤ ‖f₁‖ * ‖f₂‖ := by
  have hmass : measureUnivNNReal (haarProb G) = 1 :=
    ENNReal.coe_inj.1 (by simp [coe_measureUnivNNReal])
  have hop : ‖(ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜)‖ ≤ 1 := by
    simpa [hmass] using ContinuousMap.toLp_norm_le (E := 𝕜) (p := 2) (𝕜 := 𝕜) (haarProb G)
  have hlp : ‖ContinuousMap.toLp (E := 𝕜) 2 (haarProb G) 𝕜 f₂‖ ≤ ‖f₂‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hop (norm_nonneg f₂)).trans (one_mul _).le)
  exact (norm_convolutionCLM_apply_le f₁ _).trans (mul_le_mul_of_nonneg_left hlp (norm_nonneg f₁))

/-- Associativity of continuous convolution on `C(G, 𝕜)` via Bochner integration in `C(G, 𝕜)`. -/
theorem continuousConv_assoc (f₁ f₂ f₃ : C(G, 𝕜)) :
    continuousConv (continuousConv f₁ f₂) f₃ = continuousConv f₁ (continuousConv f₂ f₃) := by
  ext x
  let Ψ : C(G, C(G, 𝕜)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ f₁ p.1 * f₂ (p.1⁻¹ * p.2), by fun_prop⟩
  have hint : Integrable Ψ (haarProb G) := integrable_continuousMap G Ψ
  have h12 : continuousConv f₁ f₂ = ∫ z, Ψ z ∂haarProb G := by
    ext w; rw [continuousConv_apply_eq_integral_inv_mul]
    simpa [Ψ] using (ContinuousMap.evalCLM 𝕜 w).integral_comp_comm hint
  let L : C(G, 𝕜) →L[𝕜] 𝕜 := LinearMap.mkContinuous
    { toFun := fun F ↦ continuousConv F f₃ x, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
    ‖f₃‖ fun F ↦ ((continuousConv F f₃).norm_coe_le_norm x).trans
      (by simpa [mul_comm] using norm_continuousConv_le F f₃)
  change L (continuousConv f₁ f₂) = _
  rw [h12, ← L.integral_comp_comm hint, continuousConv_apply_eq_integral_inv_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change continuousConv (Ψ z) f₃ x = f₁ z * continuousConv f₂ f₃ (z⁻¹ * x)
  rw [continuousConv_apply_eq_integral_mul_inv, continuousConv_apply_eq_integral_mul_inv,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [Ψ, mul_assoc])

/-- Anti-multiplicativity `(f₁ * f₂)^\vee = f₂^\vee * f₁^\vee` of `TauCeti.convInvolution`. -/
@[simp] theorem convInvolution_continuousConv (f₁ f₂ : C(G, 𝕜)) :
    convInvolution (continuousConv f₁ f₂) =
      continuousConv (convInvolution f₂) (convInvolution f₁) := by
  ext x
  rw [convInvolution_apply, continuousConv_apply_eq_integral_mul_inv,
    continuousConv_apply_eq_integral_inv_mul, RCLike.star_def, ← integral_conj,
    ← integral_inv_eq_self (fun z ↦ convInvolution f₂ z * convInvolution f₁ (z⁻¹ * x))
      (haarProb G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  beta_reduce; simp only [map_mul, convInvolution_apply, RCLike.star_def, inv_inv]
  rw [show (y * x)⁻¹ = x⁻¹ * y⁻¹ by group, mul_comm]

/-- Continuous class functions are closed under `TauCeti.continuousConv`. -/
theorem IsClassFunction.continuousConv {f₁ f₂ : C(G, 𝕜)}
    (hf₁ : IsClassFunction f₁) (hf₂ : IsClassFunction f₂) :
    IsClassFunction (TauCeti.continuousConv f₁ f₂) := fun x h ↦ by
  rw [continuousConv_apply_eq_integral_mul_inv, continuousConv_apply_eq_integral_mul_inv,
    ← (measurePreserving_conj (haarProb G) h).integral_comp
      ((Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)).measurableEmbedding
      (fun y ↦ f₁ (h * x * h⁻¹ * y⁻¹) * f₂ y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change f₁ (h * x * h⁻¹ * (h * u * h⁻¹)⁻¹) * f₂ (h * u * h⁻¹) = f₁ (x * u⁻¹) * f₂ u
  rw [show h * x * h⁻¹ * (h * u * h⁻¹)⁻¹ = h * (x * u⁻¹) * h⁻¹ by group, hf₁ _ h, hf₂ u h]

/-- Any continuous class function `k : C(G, 𝕜)` commutes under `continuousConv` with every
`f : C(G, 𝕜)`. -/
theorem IsClassFunction.continuousConv_comm_all {k : C(G, 𝕜)} (hk : IsClassFunction k)
    (f : C(G, 𝕜)) : TauCeti.continuousConv k f = TauCeti.continuousConv f k := by
  ext x; rw [continuousConv_apply_eq_integral_mul_inv, continuousConv_apply_eq_integral_inv_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change k (x * y⁻¹) * f y = f y * k (y⁻¹ * x)
  rw [show k (x * y⁻¹) = k (y⁻¹ * x) by simpa [mul_assoc] using hk (y⁻¹ * x) y, mul_comm]

/-- **Center theorem for `(C(G, 𝕜), continuousConv)`.** A continuous kernel `k : C(G, 𝕜)` commutes
with every `f : C(G, 𝕜)` under `continuousConv` iff `k` is a class function. -/
theorem forall_continuousConv_comm_iff_isClassFunction {k : C(G, 𝕜)} :
    (∀ f : C(G, 𝕜), continuousConv k f = continuousConv f k) ↔ IsClassFunction k := by
  refine ⟨fun hc ↦ ?_, fun hk ↦ hk.continuousConv_comm_all⟩
  have hkey : ∀ a y : G, k (a * y⁻¹) = k (y⁻¹ * a) := fun a ↦ by
    let δ : C(G, 𝕜) := ⟨fun y ↦ k (a * y⁻¹) - k (y⁻¹ * a), by fun_prop⟩
    have h0 : ContinuousMap.toLp 2 (haarProb G) 𝕜 δ = 0 := by
      apply (inner_self_eq_zero (𝕜 := 𝕜)).mp; rw [ContinuousMap.inner_toLp]
      have hcomm := DFunLike.congr_fun (hc (star δ)) a
      rw [continuousConv_apply_eq_integral_mul_inv,
        continuousConv_apply_eq_integral_inv_mul] at hcomm
      have hi₁ : Integrable (fun y ↦ k (a * y⁻¹) * (star δ) y) (haarProb G) :=
        integrable_continuousMap G
          ⟨_, (k.continuous.comp (continuous_const.mul continuous_inv)).mul (star δ).continuous⟩
      have hi₂ : Integrable (fun y ↦ k (y⁻¹ * a) * (star δ) y) (haarProb G) :=
        integrable_continuousMap G
          ⟨_, (k.continuous.comp (continuous_inv.mul continuous_const)).mul (star δ).continuous⟩
      have hsub : ∫ y, (k (a * y⁻¹) - k (y⁻¹ * a)) * (star δ) y ∂haarProb G = 0 := by
        simp_rw [sub_mul]; rw [integral_sub hi₁ hi₂, sub_eq_zero]
        exact hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))
      exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)).trans hsub
    have hδ0 : δ = 0 := ContinuousMap.toLp_injective (E := 𝕜) (𝕜 := 𝕜) (p := 2) (haarProb G)
      (h0.trans (map_zero _).symm)
    exact fun y ↦ sub_eq_zero.mp (DFunLike.congr_fun hδ0 y)
  exact fun g h ↦ by simpa [mul_assoc] using hkey (h * g) h

/-- Continuous convolution is commutative on continuous class functions. -/
theorem IsClassFunction.continuousConv_comm {f₁ f₂ : C(G, 𝕜)} (hf₁ : IsClassFunction f₁) :
    TauCeti.continuousConv f₁ f₂ = TauCeti.continuousConv f₂ f₁ := hf₁.continuousConv_comm_all f₂

/-- On a commutative compact group, continuous convolution is commutative on all of `C(G, 𝕜)`. -/
theorem continuousConv_comm_of_commGroup {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (f₁ f₂ : C(H, 𝕜)) :
    continuousConv f₁ f₂ = continuousConv f₂ f₁ :=
  (isClassFunction_of_commGroup f₁).continuousConv_comm
end ContinuousConvolution
end TauCeti
/-! ### Matrix-coefficient and character convolution orthogonality and uniform completeness -/
namespace ContRepresentation
open TauCeti
section CharacterClassFunction
variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
/-- Every character of a finite-dimensional continuous representation is a class function. -/
theorem isClassFunction_character (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    IsClassFunction (character π hπ) := fun g h ↦ character_conj π hπ g h
end CharacterClassFunction
section CharacterInvolution
variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [ContinuousInv G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
/-- **`convInvolution`-self-adjointness of unitary characters.** -/
@[simp] theorem convInvolution_character (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (huπ : IsUnitary π) : convInvolution (character π hπ) = character π hπ := by
  ext x; rw [convInvolution_apply, character_apply_inv π hπ huπ, RCLike.star_def, RCLike.conj_conj]

/-- **`convInvolution`-self-adjointness of scaled unitary characters `d_π • χ_π`.** -/
theorem convInvolution_finrank_smul_character (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π) :
    convInvolution ((Module.finrank 𝕜 V : 𝕜) • character π hπ) =
      (Module.finrank 𝕜 V : 𝕜) • character π hπ := by
  rw [convInvolution_smul, convInvolution_character π hπ huπ]; simp
end CharacterInvolution
section MatrixCoeffAndCharacterConvolution
variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
omit [FiniteDimensional 𝕜 V] in
private lemma continuousConv_matrixCoeff_eq_sum (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (hunitary : IsUnitary π) {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ 𝕜 V) (v₁ w₁ : V)
    (f : C(G, 𝕜)) (x : G) : continuousConv (matrixCoeff π hπ v₁ w₁) f x =
      ∑ m, matrixCoeff π hπ (e m) w₁ x *
        ⟪matrixCoeffLp π hπ (e m) v₁, ContinuousMap.toLp 2 (haarProb G) 𝕜 f⟫_𝕜 := by
  have hcm : (⟨fun y : G ↦ matrixCoeff π hπ v₁ w₁ (x * y⁻¹) * f y, by fun_prop⟩ : C(G, 𝕜)) =
      ∑ m, matrixCoeff π hπ (e m) w₁ x • (f * star (matrixCoeff π hπ (e m) v₁)) := by
    ext y
    simp only [ContinuousMap.coe_mk, sum_apply, smul_apply,
      mul_apply, ContinuousMap.star_apply, smul_eq_mul, RCLike.star_def]
    rw [matrixCoeff_apply_mul_eq_sum π hπ e v₁ w₁ x y⁻¹, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [matrixCoeff_apply_inv hπ hunitary v₁ (e m) y]; ring
  calc continuousConv (matrixCoeff π hπ v₁ w₁) f x
      = haarAverage G (𝕜 := 𝕜) ⟨fun y ↦ matrixCoeff π hπ v₁ w₁ (x * y⁻¹) * f y, by fun_prop⟩ := by
          rw [continuousConv_apply_eq_integral_mul_inv, haarAverage_apply]; rfl
    _ = ∑ m, matrixCoeff π hπ (e m) w₁ x *
          haarAverage G (𝕜 := 𝕜) (f * star (matrixCoeff π hπ (e m) v₁)) := by
          rw [hcm, map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul]
    _ = ∑ m, matrixCoeff π hπ (e m) w₁ x *
          ⟪matrixCoeffLp π hπ (e m) v₁, ContinuousMap.toLp 2 (haarProb G) 𝕜 f⟫_𝕜 :=
          Finset.sum_congr rfl fun m _ ↦ congrArg (matrixCoeff π hπ (e m) w₁ x * ·) <| by
            rw [haarAverage_apply, matrixCoeffLp_def, ContinuousMap.inner_toLp]; rfl

private lemma continuousConv_sum_left {κ : Type*} (s : Finset κ) (F : κ → C(G, 𝕜)) (g : C(G, 𝕜)) :
    continuousConv (∑ m ∈ s, F m) g = ∑ m ∈ s, continuousConv (F m) g :=
  map_sum (AddMonoidHom.mk' (continuousConv · g) fun _ _ ↦ continuousConv_add_left _ _ g) F s

private lemma continuousConv_sum_right {κ : Type*} (f : C(G, 𝕜)) (s : Finset κ) (G' : κ → C(G, 𝕜)) :
    continuousConv f (∑ m ∈ s, G' m) = ∑ m ∈ s, continuousConv f (G' m) := by
  simp only [continuousConv_def, map_sum]

private lemma star_continuousConv_star_star (f₁ f₂ : C(G, 𝕜)) :
    star (continuousConv (star f₁) (star f₂)) = continuousConv f₁ f₂ := by
  ext x
  rw [ContinuousMap.star_apply, continuousConv_apply_eq_integral_mul_inv,
    continuousConv_apply_eq_integral_mul_inv, RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [RCLike.star_def])

/-- **Matrix-coefficient convolution orthogonality across inequivalent irreducibles.** -/
theorem continuousConv_matrixCoeff_of_isEmpty_equiv (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (huπ : IsUnitary π)
    (huρ : IsUnitary ρ) (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv π ρ)) (v₁ w₁ : V) (v₂ w₂ : W) :
    continuousConv (matrixCoeff π hπ v₁ w₁) (matrixCoeff ρ hρ v₂ w₂) = 0 := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let _ : NormedSpace ℝ W := .restrictScalars ℝ 𝕜 W
  ext x
  rw [continuousConv_matrixCoeff_eq_sum π hπ huπ (stdOrthonormalBasis 𝕜 V) v₁ w₁
    (matrixCoeff ρ hρ v₂ w₂) x, zero_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [← matrixCoeffLp_def, schur_orthogonality π hπ ρ hρ huρ hirrπ hirrρ hne, mul_zero]

/-- **Character convolution orthogonality across inequivalent irreducibles.** -/
theorem continuousConv_character_of_isEmpty_equiv (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (huπ : IsUnitary π)
    (huρ : IsUnitary ρ) (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv π ρ)) :
    continuousConv (character π hπ) (character ρ hρ) = 0 := by
  set eV := stdOrthonormalBasis 𝕜 V; set eW := stdOrthonormalBasis 𝕜 W
  have hstar : continuousConv (star (character π hπ)) (star (character ρ hρ)) = 0 := by
    rw [star_character π hπ eV, star_character ρ hρ eW, continuousConv_sum_left]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [continuousConv_sum_right]
    exact Finset.sum_eq_zero fun j _ ↦
      continuousConv_matrixCoeff_of_isEmpty_equiv π hπ ρ hρ huπ huρ hirrπ hirrρ hne
        (eV i) (eV i) (eW j) (eW j)
  rw [← star_continuousConv_star_star (character π hπ) (character ρ hρ), hstar, star_zero]

/-- **Matrix-coefficient self-convolution identity.** -/
theorem continuousConv_matrixCoeff_self [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) (v₁ w₁ v₂ w₂ : V) :
    continuousConv (matrixCoeff π hπ v₁ w₁) (matrixCoeff π hπ v₂ w₂) =
      ((Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪v₁, w₂⟫_𝕜) • matrixCoeff π hπ v₂ w₁ := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let _ : NormedSpace ℝ V := .restrictScalars ℝ 𝕜 V; set e := stdOrthonormalBasis 𝕜 V
  ext x
  rw [continuousConv_matrixCoeff_eq_sum π hπ huπ e v₁ w₁ (matrixCoeff π hπ v₂ w₂) x,
    smul_apply, smul_eq_mul]
  have hsum : ∑ m, matrixCoeff π hπ (e m) w₁ x *
      ⟪matrixCoeffLp π hπ (e m) v₁, matrixCoeffLp π hπ v₂ w₂⟫_𝕜 =
      ((Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪v₁, w₂⟫_𝕜) *
        ∑ m, (starRingEnd 𝕜) ⟪e m, v₂⟫_𝕜 * ⟪π x (e m), w₁⟫_𝕜 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [schur_orthogonality_self π hπ huπ hirrπ (e m) v₁ v₂ w₂, matrixCoeff_apply]; ring
  simp only [← matrixCoeffLp_def]; rw [hsum]; congr 1
  have hv₂ : v₂ = ∑ m, ⟪e m, v₂⟫_𝕜 • e m := (e.sum_repr' v₂).symm
  calc ∑ m, (starRingEnd 𝕜) ⟪e m, v₂⟫_𝕜 * ⟪π x (e m), w₁⟫_𝕜
      = ⟪π x (∑ m, ⟪e m, v₂⟫_𝕜 • e m), w₁⟫_𝕜 := by simp [map_sum, sum_inner, inner_smul_left]
    _ = matrixCoeff π hπ v₂ w₁ x := by rw [← hv₂, matrixCoeff_apply]

/-- **Central Reynolds average of an irreducible matrix coefficient.** -/
theorem conjAverage_matrixCoeff [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (huπ : IsUnitary π) (hirrπ : Representation.IsIrreducible π.toRepresentation) (v₁ w₁ : V) :
    conjAverage G (𝕜 := 𝕜) (matrixCoeff π hπ v₁ w₁) =
      ((Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪v₁, w₁⟫_𝕜) • star (character π hπ) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let _ : NormedSpace ℝ V := .restrictScalars ℝ 𝕜 V; set e := stdOrthonormalBasis 𝕜 V
  ext g
  let F : C(G, 𝕜) := ⟨fun h ↦ matrixCoeff π hπ v₁ w₁ (h * g * h⁻¹), by fun_prop⟩
  have hcm : F.comp (Homeomorph.inv G).toContinuousMap = ∑ a, ∑ b, ⟪π g (e a), e b⟫_𝕜 •
      (matrixCoeff π hπ v₁ (e a) * star (matrixCoeff π hπ w₁ (e b))) := by
    ext h
    have h1 : (F.comp (Homeomorph.inv G).toContinuousMap) h = ⟪π g (π h v₁), π h w₁⟫_𝕜 := by
      change matrixCoeff π hπ v₁ w₁ (h⁻¹ * g * h⁻¹⁻¹) = _
      have hm : π (h⁻¹ * g * h⁻¹⁻¹) v₁ = π h⁻¹ (π g (π h v₁)) := by simp [map_mul]
      rw [matrixCoeff_apply, hm, huπ.inner_map_left, inv_inv]
    rw [h1, ← e.sum_repr' (π h v₁), ← e.sum_repr' (π h w₁), map_sum (π g), sum_inner]
    simp only [sum_apply, smul_apply, mul_apply,
      ContinuousMap.star_apply, smul_eq_mul, RCLike.star_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(π g : V →L[𝕜] V).map_smul, inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_right, matrixCoeff_apply, matrixCoeff_apply,
      ← inner_conj_symm (π h v₁) (e a), ← inner_conj_symm (π h w₁) (e b), RCLike.conj_conj]; ring
  rw [(conjAverage_apply_eq_haarAverage G _ g).trans (haarAverage_comp_inv G F).symm, hcm, map_sum]
  have hrow : ∀ a, haarAverage G (𝕜 := 𝕜) (∑ b, ⟪π g (e a), e b⟫_𝕜 •
      (matrixCoeff π hπ v₁ (e a) * star (matrixCoeff π hπ w₁ (e b)))) =
      ((Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪v₁, w₁⟫_𝕜) * ⟪π g (e a), e a⟫_𝕜 := fun a ↦ by
    rw [map_sum]
    have hterm : ∀ b, haarAverage G (𝕜 := 𝕜) (⟪π g (e a), e b⟫_𝕜 •
        (matrixCoeff π hπ v₁ (e a) * star (matrixCoeff π hπ w₁ (e b)))) =
        ⟪π g (e a), e b⟫_𝕜 * ((Module.finrank 𝕜 V : 𝕜)⁻¹ *
          ((starRingEnd 𝕜) ⟪w₁, v₁⟫_𝕜 * ⟪e b, e a⟫_𝕜)) := fun b ↦ by
      rw [map_smul, smul_eq_mul, haarAverage_apply,
        ← schur_orthogonality_self π hπ huπ hirrπ w₁ (e b) v₁ (e a),
        matrixCoeffLp_def, matrixCoeffLp_def, ContinuousMap.inner_toLp]; rfl
    simp_rw [hterm]; rw [Finset.sum_eq_single a]
    · have hea : ⟪e a, e a⟫_𝕜 = 1 := by simp [e.orthonormal.1 a]
      rw [hea, mul_one, ← inner_conj_symm v₁ w₁]; ring
    · intro b _ hba; rw [e.orthonormal.2 hba, mul_zero, mul_zero, mul_zero]
    · simp
  simp_rw [hrow, ← Finset.mul_sum]
  rw [smul_apply, smul_eq_mul, star_character π hπ e, sum_apply]
  simp only [matrixCoeff_apply]

/-- Convolving an irreducible unitary character against any continuous class function yields a
scalar multiple of that character. -/
theorem exists_continuousConv_character_eq_smul [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) {k : C(G, 𝕜)}
    (hk : IsClassFunction k) : ∃ c : 𝕜, continuousConv (character π hπ) k = c • character π hπ := by
  set e := stdOrthonormalBasis 𝕜 V
  obtain ⟨c, hc⟩ := TauCeti.ContRepresentation.exists_forall_inner_matrixCoeffLp_eq hπ huπ hirrπ
    (toLp_mem_classFunctionLp 2 (star k) hk.star)
  refine ⟨star c, ?_⟩
  have hstar : continuousConv (star (character π hπ)) (star k) = c • star (character π hπ) := by
    rw [star_character π hπ e, continuousConv_sum_left]
    have hdiag : ∀ i, continuousConv (matrixCoeff π hπ (e i) (e i)) (star k) =
        c • matrixCoeff π hπ (e i) (e i) := fun i ↦ by
      ext x
      rw [continuousConv_matrixCoeff_eq_sum π hπ huπ e (e i) (e i) (star k) x,
        smul_apply, smul_eq_mul]
      simp_rw [hc _ (e i)]; rw [Finset.sum_eq_single i]
      · have hei : ⟪e i, e i⟫_𝕜 = 1 := by simp [e.orthonormal.1 i]
        rw [hei, mul_one, mul_comm]
      · intro m _ hmi; rw [e.orthonormal.2 (Ne.symm hmi), mul_zero, mul_zero]
      · simp
    simp_rw [hdiag, ← Finset.smul_sum]
  rw [← star_continuousConv_star_star (character π hπ) k, hstar, star_smul, star_star]

/-- **Character self-convolution identity:** `χ_π * χ_π = (finrank 𝕜 V)⁻¹ • χ_π`. -/
theorem continuousConv_character_self [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) :
    continuousConv (character π hπ) (character π hπ) =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ • character π hπ := by
  set e := stdOrthonormalBasis 𝕜 V
  have hstar : continuousConv (star (character π hπ)) (star (character π hπ)) =
      (Module.finrank 𝕜 V : 𝕜)⁻¹ • star (character π hπ) := by
    rw [star_character π hπ e, continuousConv_sum_left]
    have hinner_sum : ∀ i,
        continuousConv (matrixCoeff π hπ (e i) (e i)) (∑ j, matrixCoeff π hπ (e j) (e j)) =
          (Module.finrank 𝕜 V : 𝕜)⁻¹ • matrixCoeff π hπ (e i) (e i) := fun i ↦ by
      rw [continuousConv_sum_right]; simp_rw [continuousConv_matrixCoeff_self π hπ huπ hirrπ]
      rw [Finset.sum_eq_single i]
      · have hei : ⟪e i, e i⟫_𝕜 = 1 := by simp [e.orthonormal.1 i]
        rw [hei, mul_one]
      · intro j _ hji; rw [e.orthonormal.2 (Ne.symm hji), mul_zero, zero_smul]
      · simp
    simp_rw [hinner_sum, ← Finset.smul_sum]
  rw [← star_continuousConv_star_star (character π hπ) (character π hπ), hstar, star_smul,
    star_star, show star ((Module.finrank 𝕜 V : 𝕜)⁻¹) = (Module.finrank 𝕜 V : 𝕜)⁻¹ by simp]

/-- **Central idempotence of scaled irreducible characters `e_π := finrank 𝕜 V • χ_π`.** -/
theorem continuousConv_finrank_smul_character_self [IsAlgClosed 𝕜] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (huπ : IsUnitary π)
    (hirrπ : Representation.IsIrreducible π.toRepresentation) :
    continuousConv ((Module.finrank 𝕜 V : 𝕜) • character π hπ)
        ((Module.finrank 𝕜 V : 𝕜) • character π hπ) =
      (Module.finrank 𝕜 V : 𝕜) • character π hπ := by
  have hd : (Module.finrank 𝕜 V : 𝕜) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirrπ
  rw [continuousConv_smul_left, continuousConv_smul_right,
    continuousConv_character_self π hπ huπ hirrπ, smul_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- **Pairwise convolution orthogonality of scaled irreducible characters.** -/
theorem continuousConv_finrank_smul_character_of_isEmpty_equiv (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ) (huπ : IsUnitary π)
    (huρ : IsUnitary ρ) (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hirrρ : Representation.IsIrreducible ρ.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv π ρ)) :
    continuousConv ((Module.finrank 𝕜 V : 𝕜) • character π hπ)
        ((Module.finrank 𝕜 W : 𝕜) • character ρ hρ) = 0 := by
  rw [continuousConv_smul_left, continuousConv_smul_right,
    continuousConv_character_of_isEmpty_equiv π hπ ρ hρ huπ huρ hirrπ hirrρ hne,
    smul_zero, smul_zero]
end MatrixCoeffAndCharacterConvolution
end ContRepresentation

namespace TauCeti
section CharacterSpan
variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
/-- The `𝕜`-linear span inside `C(G, 𝕜)` of the irreducible characters of `models`. -/
noncomputable def characterSpan (models : ι → IrrepModel 𝕜 G) : Submodule 𝕜 C(G, 𝕜) :=
  Submodule.span 𝕜
    (Set.range fun i : ι ↦ ContRepresentation.character (models i).rep (models i).continuous_rep)

/-- Definitional unfolding of `TauCeti.characterSpan`. -/
theorem characterSpan_def (models : ι → IrrepModel 𝕜 G) :
    characterSpan models = Submodule.span 𝕜 (Set.range fun i : ι ↦
      ContRepresentation.character (models i).rep (models i).continuous_rep) := (rfl)

/-- Each character of a model in `models` belongs to `characterSpan models`. -/
theorem character_mem_characterSpan (models : ι → IrrepModel 𝕜 G) (i : ι) :
    ContRepresentation.character (models i).rep (models i).continuous_rep ∈
      characterSpan models := Submodule.subset_span ⟨i, rfl⟩

/-- Every element of `characterSpan models` is a continuous class function. -/
theorem characterSpan_le_classFunctionSubmodule (models : ι → IrrepModel 𝕜 G) :
    characterSpan models ≤ classFunctionSubmodule 𝕜 G 𝕜 := by
  rw [characterSpan_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩; exact ContRepresentation.isClassFunction_character _ _
end CharacterSpan
section UniformCharacterCompleteness
variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

namespace IsIrrepSkeleton
variable {models : ι → IrrepModel 𝕜 G}
private lemma convolutionCLM_mem_characterSpan [MeasurableSpace G] [BorelSpace G] [IsAlgClosed 𝕜]
    {k : C(G, 𝕜)} (hk : IsClassFunction k) {u : classFunctionLp 𝕜 𝕜 2 (haarProb G)}
    (hu : u ∈ Submodule.span 𝕜 (Set.range (characterFamily models))) :
    convolutionCLM k (u : Lp 𝕜 2 (haarProb G)) ∈ characterSpan models := by
  induction hu using Submodule.span_induction with
  | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy; rw [coe_characterFamily, ContRepresentation.characterLp_def]
      change continuousConv k
        (ContRepresentation.character (models i).rep (models i).continuous_rep) ∈ _
      rw [hk.continuousConv_comm_all]
      obtain ⟨c, hc⟩ := ContRepresentation.exists_continuousConv_character_eq_smul
        (models i).rep (models i).continuous_rep (models i).isUnitary (models i).isIrreducible hk
      rw [hc]; exact Submodule.smul_mem _ c (character_mem_characterSpan models i)
  | zero => rw [ZeroMemClass.coe_zero, map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [AddMemClass.coe_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [SetLike.val_smul, map_smul]; exact Submodule.smul_mem _ c hx

private lemma conjAverage_continuousConv_of_isClassFunction [MeasurableSpace G] [BorelSpace G]
    (k : C(G, 𝕜)) {F : C(G, 𝕜)} (hF : IsClassFunction F) :
    conjAverage G (𝕜 := 𝕜) (continuousConv k F) =
      continuousConv (conjAverage G (𝕜 := 𝕜) k) F := by
  ext x
  let Φ : C(G, C(G, 𝕜)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ k (p.1 * x * p.2⁻¹ * p.1⁻¹) * F p.2, by fun_prop⟩
  have hint : Integrable Φ (haarProb G) := integrable_continuousMap G Φ
  have hinner_eq : ∀ h : G, continuousConv k F (h * x * h⁻¹) = haarAverage G (𝕜 := 𝕜) (Φ h) :=
    fun h ↦ by
      rw [continuousConv_apply_eq_integral_mul_inv, haarAverage_apply,
        ← (measurePreserving_conj (haarProb G) h).integral_comp
          ((Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)).measurableEmbedding
          (fun y ↦ k (h * x * h⁻¹ * y⁻¹) * F y)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      change k (h * x * h⁻¹ * (h * u * h⁻¹)⁻¹) * F (h * u * h⁻¹) = k (h * x * u⁻¹ * h⁻¹) * F u
      rw [show h * x * h⁻¹ * (h * u * h⁻¹)⁻¹ = h * x * u⁻¹ * h⁻¹ by group, hF u h]
  have hcm : (⟨fun h ↦ continuousConv k F (h * x * h⁻¹), by fun_prop⟩ : C(G, 𝕜)) =
      (ContinuousMap.ofClass (haarAverage G (𝕜 := 𝕜) (V := 𝕜))).comp Φ :=
    ContinuousMap.ext hinner_eq
  rw [conjAverage_apply_eq_haarAverage G (continuousConv k F) x, hcm,
    (haarAverage G (𝕜 := 𝕜) (V := 𝕜)).haarAverage_comp_comm G Φ]
  have hint_avg : haarAverage G (𝕜 := 𝕜) Φ =
      ⟨fun u ↦ conjAverage G (𝕜 := 𝕜) k (x * u⁻¹) * F u, by fun_prop⟩ := by
    ext u; rw [haarAverage_apply]
    refine ((ContinuousMap.evalCLM 𝕜 u).integral_comp_comm hint).symm.trans ?_
    change ∫ h, k (h * x * u⁻¹ * h⁻¹) * F u ∂haarProb G = conjAverage G (𝕜 := 𝕜) k (x * u⁻¹) * F u
    rw [integral_mul_const, conjAverage_apply_apply]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by simp [mul_assoc])
  rw [hint_avg, haarAverage_apply, continuousConv_apply_eq_integral_mul_inv]; rfl

/-- **Uniform completeness of irreducible characters (supremum-norm $\varepsilon$-form).** -/
theorem exists_mem_span_character_norm_sub_lt [IsAlgClosed 𝕜] (h : IsIrrepSkeleton models)
    (F : C(G, 𝕜)) (hF : IsClassFunction F) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ Submodule.span 𝕜 (Set.range fun i : ι ↦
      ContRepresentation.character (models i).rep (models i).continuous_rep), ‖P - F‖ < ε := by
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨k, -, hle⟩ :=
    exists_isMollifier_norm_convolutionCLM_toLp_sub_le 𝕜 F (half_pos hε) Filter.univ_mem
  let K : C(G, 𝕜) := conjAverage G (𝕜 := 𝕜) k
  let F_cl : classFunctionLp 𝕜 𝕜 2 (haarProb G) :=
    ⟨ContinuousMap.toLp 2 (haarProb G) 𝕜 F, toLp_mem_classFunctionLp 2 F hF⟩
  have hdense : (Submodule.span 𝕜 (Set.range (characterFamily models))).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr (orthogonal_span_characterFamily_eq_bot h)
  have hF_mem : F_cl ∈
      (Submodule.span 𝕜 (Set.range (characterFamily models))).topologicalClosure :=
    hdense ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hF_mem
  obtain ⟨u, hu, hdist⟩ := hF_mem (ε / 2 / (‖K‖ + 1)) (div_pos (half_pos hε) (by positivity))
  refine ⟨convolutionCLM K (u : Lp 𝕜 2 (haarProb G)),
    convolutionCLM_mem_characterSpan (isClassFunction_conjAverage k) hu, ?_⟩
  have hu_norm : ‖(u : Lp 𝕜 2 (haarProb G)) - ContinuousMap.toLp 2 (haarProb G) 𝕜 F‖ <
      ε / 2 / (‖K‖ + 1) := by rwa [Subtype.dist_eq, dist_comm, dist_eq_norm] at hdist
  have h1 : ‖convolutionCLM K (u : Lp 𝕜 2 (haarProb G)) -
      convolutionCLM K (ContinuousMap.toLp 2 (haarProb G) 𝕜 F)‖ < ε / 2 := by
    rw [← map_sub]
    calc ‖convolutionCLM K ((u : Lp 𝕜 2 (haarProb G)) - ContinuousMap.toLp 2 (haarProb G) 𝕜 F)‖
        ≤ (‖K‖ + 1) * ‖(u : Lp 𝕜 2 (haarProb G)) - ContinuousMap.toLp 2 (haarProb G) 𝕜 F‖ :=
          (norm_convolutionCLM_apply_le K _).trans (by gcongr; linarith)
      _ < (‖K‖ + 1) * (ε / 2 / (‖K‖ + 1)) := by gcongr
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  have h2 : ‖convolutionCLM K (ContinuousMap.toLp 2 (haarProb G) 𝕜 F) - F‖ ≤ ε / 2 := by
    have heq : convolutionCLM K (ContinuousMap.toLp 2 (haarProb G) 𝕜 F) - F =
        conjAverage G (𝕜 := 𝕜) (convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 F) - F) := by
      rw [map_sub, hF.conjAverage_eq]
      exact congrArg (· - F) (conjAverage_continuousConv_of_isClassFunction k hF).symm
    rw [heq]; exact (norm_conjAverage_apply_le G _).trans hle
  calc ‖convolutionCLM K (u : Lp 𝕜 2 (haarProb G)) - F‖
      ≤ ‖convolutionCLM K (u : Lp 𝕜 2 (haarProb G)) -
          convolutionCLM K (ContinuousMap.toLp 2 (haarProb G) 𝕜 F)‖ +
          ‖convolutionCLM K (ContinuousMap.toLp 2 (haarProb G) 𝕜 F) - F‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = ε := add_halves ε

/-- **Uniform completeness of irreducible characters (topological-closure form).** -/
theorem topologicalClosure_span_character_eq_classFunctionSubmodule [IsAlgClosed 𝕜]
    (h : IsIrrepSkeleton models) :
    (characterSpan models).topologicalClosure = classFunctionSubmodule 𝕜 G 𝕜 := by
  refine SetLike.ext' (Set.Subset.antisymm ?_ fun F hF ↦ ?_)
  · rw [Submodule.topologicalClosure_coe]
    exact (isClosed_classFunctionSubmodule 𝕜 G 𝕜).closure_subset_iff.mpr
      (characterSpan_le_classFunctionSubmodule models)
  · rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨P, hP, hlt⟩ := h.exists_mem_span_character_norm_sub_lt F hF hε
    refine ⟨P, hP, ?_⟩; rwa [dist_comm, dist_eq_norm]

/-- **Conjugacy separation by irreducible characters on compact Hausdorff groups.** -/
theorem exists_conj_eq_iff_forall_character_eq [T2Space G] [IsAlgClosed 𝕜]
    (h : IsIrrepSkeleton models) (g₁ g₂ : G) :
    (∃ u : G, u * g₁ * u⁻¹ = g₂) ↔
      ∀ i : ι, ContRepresentation.character (models i).rep (models i).continuous_rep g₁ =
        ContRepresentation.character (models i).rep (models i).continuous_rep g₂ := by
  refine ⟨fun ⟨u, hu⟩ i ↦ by rw [← hu, ContRepresentation.character_conj], fun hchar ↦ ?_⟩
  by_contra hnot
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  set O₁ : Set G := Set.range (fun u : G ↦ u * g₁ * u⁻¹)
  set O₂ : Set G := Set.range (fun u : G ↦ u * g₂ * u⁻¹)
  have hO₁ : IsClosed O₁ := (isCompact_range (by fun_prop)).isClosed
  have hO₂ : IsClosed O₂ := (isCompact_range (by fun_prop)).isClosed
  have hdisj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩; refine hnot ⟨u₂⁻¹ * u₁, ?_⟩
    have hconj : u₂ * g₂ * u₂⁻¹ = u₁ * g₁ * u₁⁻¹ := hu₂
    calc (u₂⁻¹ * u₁) * g₁ * (u₂⁻¹ * u₁)⁻¹ = u₂⁻¹ * (u₁ * g₁ * u₁⁻¹) * u₂ := by group
      _ = u₂⁻¹ * (u₂ * g₂ * u₂⁻¹) * u₂ := by rw [← hconj]
      _ = g₂ := by group
  obtain ⟨uR, huR₀, huR₁, -⟩ := exists_continuous_zero_one_of_isClosed hO₁ hO₂ hdisj
  let u : C(G, 𝕜) := ⟨fun x ↦ (uR x : 𝕜), RCLike.continuous_ofReal.comp uR.continuous⟩
  let F : C(G, 𝕜) := conjAverage G (𝕜 := 𝕜) u
  have hFg₁ : F g₁ = 0 := by
    rw [conjAverage_apply_eq_haarAverage, show (⟨fun x ↦ u (x * g₁ * x⁻¹), _⟩ : C(G, 𝕜)) =
      ContinuousMap.const G 0 by ext x; simp [u, huR₀ ⟨x, rfl⟩], haarAverage_const]
  have hFg₂ : F g₂ = 1 := by
    rw [conjAverage_apply_eq_haarAverage, show (⟨fun x ↦ u (x * g₂ * x⁻¹), _⟩ : C(G, 𝕜)) =
      ContinuousMap.const G 1 by ext x; simp [u, huR₁ ⟨x, rfl⟩], haarAverage_const]
  obtain ⟨P, hP, hPnorm⟩ := h.exists_mem_span_character_norm_sub_lt F
    (isClassFunction_conjAverage u) (by norm_num : (0 : ℝ) < 1 / 3)
  have hPeq : P g₁ = P g₂ := Submodule.span_induction (p := fun Q _ ↦ Q g₁ = Q g₂)
    (by rintro _ ⟨i, rfl⟩; exact hchar i) rfl (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ _ hx ↦ by simp [hx]) hP
  have h1 : ‖P g₁ - F g₁‖ < 1 / 3 := ((P - F).norm_coe_le_norm g₁).trans_lt hPnorm
  have h2 : ‖P g₂ - F g₂‖ < 1 / 3 := ((P - F).norm_coe_le_norm g₂).trans_lt hPnorm
  rw [hFg₁, sub_zero, hPeq] at h1; rw [hFg₂] at h2
  have htri : (1 : ℝ) ≤ ‖P g₂ - 1‖ + ‖P g₂‖ := by
    calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖(1 - P g₂) + P g₂‖ := by ring_nf
      _ ≤ ‖P g₂ - 1‖ + ‖P g₂‖ := by simpa [norm_sub_rev] using norm_add_le (1 - P g₂) (P g₂)
  linarith

/-- `IsConj` formulation of conjugacy separation by irreducible characters on Hausdorff `G`. -/
theorem isConj_iff_forall_character_eq [T2Space G] [IsAlgClosed 𝕜]
    (h : IsIrrepSkeleton models) (g₁ g₂ : G) : IsConj g₁ g₂ ↔
      ∀ i : ι, ContRepresentation.character (models i).rep (models i).continuous_rep g₁ =
        ContRepresentation.character (models i).rep (models i).continuous_rep g₂ := by
  rw [isConj_iff]
  exact ⟨fun ⟨u, hu⟩ i ↦ by rw [← hu, ContRepresentation.character_conj],
    (h.exists_conj_eq_iff_forall_character_eq g₁ g₂).mpr⟩
end IsIrrepSkeleton
end UniformCharacterCompleteness
/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/
section Witnesses
/-- Discrete topology on `Equiv.Perm (Fin 3)` for compact-group witnesses. -/
local instance instTopologicalSpacePermFinThree : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `DiscreteTopology` instance for the discrete topology on `Equiv.Perm (Fin 3)`. -/
local instance instDiscreteTopologyPermFinThree : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3)` for compact-group witnesses. -/
local instance instMeasurableSpacePermFinThree : MeasurableSpace (Equiv.Perm (Fin 3)) :=
  borel (Equiv.Perm (Fin 3))

/-- `BorelSpace` instance for the Borel measurable space on `Equiv.Perm (Fin 3)`. -/
local instance instBorelSpacePermFinThree : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- The Dirac point-mass indicator `δ_σ : C(Equiv.Perm (Fin 3), ℂ)` on discrete `S_3`. -/
def permDirac (σ : Equiv.Perm (Fin 3)) : C(Equiv.Perm (Fin 3), ℂ) :=
  ⟨fun g ↦ if g = σ then 1 else 0, continuous_of_discreteTopology⟩

/-- Definitional unfolding of `TauCeti.permDirac`. -/
theorem permDirac_def (σ : Equiv.Perm (Fin 3)) :
    permDirac σ = ⟨fun g ↦ if g = σ then 1 else 0, continuous_of_discreteTopology⟩ := (rfl)

/-- Pointwise evaluation of `TauCeti.permDirac`. -/
@[simp, grind =] theorem permDirac_apply (σ g : Equiv.Perm (Fin 3)) :
    permDirac σ g = if g = σ then 1 else 0 := (rfl)

/-- **Negative witness for `IsClassFunction` on `S_3`:** `permDirac (Equiv.swap 0 1)` is continuous
on `Equiv.Perm (Fin 3)` but is not a class function. -/
theorem not_isClassFunction_permDirac_swap01 :
    ¬ IsClassFunction (permDirac (Equiv.swap 0 1)) := by
  intro hcl
  have heq := hcl (Equiv.swap 0 1) (Equiv.swap 1 2)
  have hne : Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ ≠
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) := by decide
  simp only [permDirac_apply, hne, ↓reduceIte] at heq; exact zero_ne_one heq

/-- **Negative witness for convolution commutativity on `S_3`:** `permDirac (Equiv.swap 0 1)` and
`permDirac (Equiv.swap 1 2)` do not commute under `continuousConv`. -/
theorem continuousConv_permDirac_swap01_swap12_ne :
    continuousConv (permDirac (Equiv.swap 0 1)) (permDirac (Equiv.swap 1 2)) ≠
      continuousConv (permDirac (Equiv.swap 1 2)) (permDirac (Equiv.swap 0 1)) := by
  intro heq
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; set τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have heval := DFunLike.congr_fun heq (σ * τ)
  rw [continuousConv_apply_eq_integral_mul_inv, continuousConv_apply_eq_integral_mul_inv,
    integral_haarProb_eq_inv_mul_sum, integral_haarProb_eq_inv_mul_sum] at heval
  have h₁ : ∑ y : Equiv.Perm (Fin 3), permDirac σ (σ * τ * y⁻¹) * permDirac τ y = 1 := by
    rw [Finset.sum_eq_single τ]
    · simp [show σ * τ * τ⁻¹ = σ by group]
    · intro y _ hy; simp [hy]
    · simp
  have h₂ : ∑ y : Equiv.Perm (Fin 3), permDirac τ (σ * τ * y⁻¹) * permDirac σ y = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      by_cases hy : y = σ
      · subst hy; simp [show σ * τ * σ⁻¹ ≠ τ by decide]
      · simp [hy]
  rw [h₁, h₂, mul_one, mul_zero] at heval
  exact inv_ne_zero (by exact_mod_cast Nat.card_pos.ne') heval

/-- Existential summary of the non-abelian `S_3` negative witness. -/
theorem exists_not_isClassFunction_and_continuousConv_ne_permFinThree :
    ∃ f₁ f₂ : C(Equiv.Perm (Fin 3), ℂ),
      ¬ IsClassFunction f₁ ∧ continuousConv f₁ f₂ ≠ continuousConv f₂ f₁ :=
  ⟨permDirac (Equiv.swap 0 1), permDirac (Equiv.swap 1 2),
    not_isClassFunction_permDirac_swap01, continuousConv_permDirac_swap01_swap12_ne⟩

/-- Positivity witness `(0 : ℝ) < 1` for `AddCircle (1 : ℝ)` class-function examples. -/
local instance instFactZeroLtOneReal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- **Positive witness on `Multiplicative (AddCircle (1 : ℝ))`:** the fundamental Fourier character
`fourier 1` is a continuous class function. -/
theorem isClassFunction_fourier_one : IsClassFunction
    (ContRepresentation.character (fourierRep (1 : ℝ) 1) (continuous_fourierRep (1 : ℝ) 1)) :=
  ContRepresentation.isClassFunction_character _ _

/-- The fundamental Fourier character `fourier 1` on `AddCircle (1 : ℝ)` is non-constant. -/
theorem fourier_one_ne_const (c : ℂ) :
    (AddCircle.fourier (T := (1 : ℝ)) 1 : C(AddCircle (1 : ℝ), ℂ)) ≠ ContinuousMap.const _ c := by
  intro heq
  have h0 := DFunLike.congr_fun heq (0 : AddCircle (1 : ℝ))
  have hhalf := DFunLike.congr_fun heq ((2⁻¹ : ℝ) : AddCircle (1 : ℝ))
  have hf0 : AddCircle.fourier (T := (1 : ℝ)) 1 (0 : AddCircle (1 : ℝ)) = 1 := by simp
  have hfhalf : AddCircle.fourier (T := (1 : ℝ)) 1 ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rw [AddCircle.fourier_coe_apply,
      show (2 * ↑Real.pi * Complex.I * (1 : ℤ) * (2⁻¹ : ℝ) / (1 : ℝ) : ℂ) =
      ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [hf0, ContinuousMap.const_apply] at h0; rw [hfhalf, ContinuousMap.const_apply, ← h0] at hhalf
  norm_num at hhalf

/-- On `Multiplicative (AddCircle (1 : ℝ))`, continuous convolution is commutative. -/
theorem continuousConv_comm_addCircle_one (f₁ f₂ : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) :
    continuousConv f₁ f₂ = continuousConv f₂ f₁ := continuousConv_comm_of_commGroup f₁ f₂
end Witnesses
end TauCeti
