module

public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Augmented Normed Modules, Subdivision Measure Spaces, and Integral Module Categories

Foundational definitions and categorical structures for normed and Banach modules over augmented
associative algebras and their integral module categories $\mathscr{N}^p_\Lambda$ and
$\mathscr{A}^p_\Lambda$:

1. **Augmented normed and Banach modules (`NormedSpace.NormedAugmentedModule`)**:
   Given a normed field `𝕜`, an associative unital `𝕜`-algebra `Λ`, and an augmentation character
   `τ : Λ →ₐ[𝕜] 𝕜`, a normed `(Λ, τ)`-module `M` satisfies `‖a • m‖ = ‖τ a‖ * ‖m‖` for all
   `a : Λ` and `m : M`. We provide canonical instances on the base field `𝕜`, scalar-restricted
   normed spaces `NormedSpace.AugmentedModule τ M`, metric completions
   `UniformSpace.Completion M`, and $\ell^p$-normed finite-dimensional algebras
   `NormedSpace.AlgebraLpSpace b τ p`.
2. **Subdivision measure spaces (`MeasureTheory.SubdivisionMeasureSpace`)**:
   Compact real intervals `[c, d]` equipped with an interior split point `ξ ∈ (c, d)`,
   order-preserving bijections `κLeft : [c, d] ≃o [c, ξ]` and `κRight : [c, d] ≃o [ξ, d]`, and a
   finite atomless Borel measure `μ` of full support that scales proportionally under `κLeft` and
   `κRight`, together with the canonical Lebesgue instance `SubdivisionMeasureSpace.lebesgue`.
3. **Integral normed and Banach module categories (`NormedSpace.IntegralNormedModule`,
   `NormedSpace.IntegralNormedHom`, `NormedSpace.IntegralBanachModule`)**:
   Objects $(N, v, \delta)$ and morphisms in $\mathscr{N}^p_\Lambda$ and $\mathscr{A}^p_\Lambda$,
   their `CategoryTheory.Category` instances, and non-vacuity witnesses.

## Main declarations

* `NormedSpace.NormedAugmentedModule`, `NormedSpace.norm_augmented_smul`,
  `NormedSpace.AugmentedModule`, `NormedSpace.AlgebraLpSpace`.
* `MeasureTheory.SubdivisionMeasureSpace`, `MeasureTheory.SubdivisionMeasureSpace.lebesgue`.
* `NormedSpace.IntegralNormedModule`, `NormedSpace.IntegralNormedHom`,
  `NormedSpace.IntegralBanachModule`, `NormedSpace.exists_integralBanachModule_real`.

## References

* Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, Yucheng Wang, *Normed modules and The Stieltjes
  integrations of functions defined on finite-dimensional algebras*, arXiv:2406.00161 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace NormedSpace

/-- A normed `(Λ, τ)`-module over an augmented `𝕜`-algebra `(Λ, τ : Λ →ₐ[𝕜] 𝕜)` is a normed
`𝕜`-vector space equipped with a compatible left `Λ`-module action satisfying
`‖a • m‖ = ‖τ a‖ * ‖m‖` for all `a : Λ` and `m : M`. -/
class NormedAugmentedModule (𝕜 : Type*) (Λ : Type*) [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (M : Type*) [NormedAddCommGroup M] [NormedSpace 𝕜 M] [Module Λ M]
    [IsScalarTower 𝕜 Λ M] : Prop where
  /-- Compatibility of the norm with the left `Λ`-action via the augmentation character `τ`. -/
  norm_smul_eq : ∀ (a : Λ) (m : M), ‖a • m‖ = ‖τ a‖ * ‖m‖

variable {𝕜 : Type*} {Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]

/-- Rewrites the norm of a `Λ`-scalar multiple in a `NormedAugmentedModule` via `τ`. -/
theorem norm_augmented_smul {τ : Λ →ₐ[𝕜] 𝕜} {M : Type*} [NormedAddCommGroup M]
    [NormedSpace 𝕜 M] [Module Λ M] [IsScalarTower 𝕜 Λ M] [NormedAugmentedModule 𝕜 Λ τ M]
    (a : Λ) (m : M) : ‖a • m‖ = ‖τ a‖ * ‖m‖ :=
  NormedAugmentedModule.norm_smul_eq a m

/-- Any `𝕜`-normed space `M` becomes a normed `(Λ, τ)`-module by restricting scalars along
`τ : Λ →ₐ[𝕜] 𝕜`. -/
def AugmentedModule (_τ : Λ →ₐ[𝕜] 𝕜) (M : Type*) : Type _ := M

namespace AugmentedModule

variable {τ : Λ →ₐ[𝕜] 𝕜} {M : Type*}

/-- Canonical identity equivalence from `AugmentedModule τ M` to `M`. -/
def toUnderlying : AugmentedModule τ M ≃ M := Equiv.refl M

/-- Canonical identity equivalence from `M` to `AugmentedModule τ M`. -/
def ofUnderlying : M ≃ AugmentedModule τ M := Equiv.refl M

@[simp]
theorem toUnderlying_ofUnderlying (m : M) : toUnderlying (ofUnderlying (τ := τ) m) = m := rfl

@[simp]
theorem ofUnderlying_toUnderlying (m : AugmentedModule τ M) :
    ofUnderlying (toUnderlying m) = m := rfl

instance [NormedAddCommGroup M] : NormedAddCommGroup (AugmentedModule τ M) :=
  inferInstanceAs (NormedAddCommGroup M)

instance [NormedAddCommGroup M] [NormedSpace 𝕜 M] : NormedSpace 𝕜 (AugmentedModule τ M) :=
  inferInstanceAs (NormedSpace 𝕜 M)

instance [NormedAddCommGroup M] [CompleteSpace M] : CompleteSpace (AugmentedModule τ M) :=
  inferInstanceAs (CompleteSpace M)

instance [NormedAddCommGroup M] [NormedSpace 𝕜 M] : Module Λ (AugmentedModule τ M) :=
  Module.compHom (AugmentedModule τ M) τ.toRingHom

@[simp]
theorem toUnderlying_zero [NormedAddCommGroup M] :
    toUnderlying (0 : AugmentedModule τ M) = 0 := rfl

@[simp]
theorem ofUnderlying_zero [NormedAddCommGroup M] :
    ofUnderlying (τ := τ) (0 : M) = 0 := rfl

@[simp]
theorem toUnderlying_add [NormedAddCommGroup M] (x y : AugmentedModule τ M) :
    toUnderlying (x + y) = toUnderlying x + toUnderlying y := rfl

@[simp]
theorem ofUnderlying_add [NormedAddCommGroup M] (x y : M) :
    ofUnderlying (τ := τ) (x + y) = ofUnderlying (τ := τ) x + ofUnderlying (τ := τ) y := rfl

@[simp]
theorem toUnderlying_neg [NormedAddCommGroup M] (x : AugmentedModule τ M) :
    toUnderlying (-x) = -toUnderlying x := rfl

@[simp]
theorem ofUnderlying_neg [NormedAddCommGroup M] (x : M) :
    ofUnderlying (τ := τ) (-x) = -ofUnderlying (τ := τ) x := rfl

@[simp]
theorem toUnderlying_sub [NormedAddCommGroup M] (x y : AugmentedModule τ M) :
    toUnderlying (x - y) = toUnderlying x - toUnderlying y := rfl

@[simp]
theorem ofUnderlying_sub [NormedAddCommGroup M] (x y : M) :
    ofUnderlying (τ := τ) (x - y) = ofUnderlying (τ := τ) x - ofUnderlying (τ := τ) y := rfl

@[simp]
theorem toUnderlying_smul_𝕜 [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    (k : 𝕜) (m : AugmentedModule τ M) :
    toUnderlying (k • m) = k • toUnderlying m := rfl

@[simp]
theorem ofUnderlying_smul_𝕜 [NormedAddCommGroup M] [NormedSpace 𝕜 M] (k : 𝕜) (m : M) :
    ofUnderlying (τ := τ) (k • m) = k • ofUnderlying (τ := τ) m := rfl

@[simp]
theorem toUnderlying_smul [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    (a : Λ) (m : AugmentedModule τ M) :
    toUnderlying (a • m) = τ a • toUnderlying m := rfl

theorem ofUnderlying_smul [NormedAddCommGroup M] [NormedSpace 𝕜 M] (a : Λ) (m : M) :
    ofUnderlying (τ := τ) (τ a • m) = a • ofUnderlying (τ := τ) m := rfl

@[simp]
theorem norm_toUnderlying [NormedAddCommGroup M] (m : AugmentedModule τ M) :
    ‖toUnderlying m‖ = ‖m‖ := rfl

@[simp]
theorem norm_ofUnderlying [NormedAddCommGroup M] (m : M) :
    ‖ofUnderlying (τ := τ) m‖ = ‖m‖ := rfl

instance [NormedAddCommGroup M] [NormedSpace 𝕜 M] : IsScalarTower 𝕜 Λ (AugmentedModule τ M) where
  smul_assoc k a m := by
    change τ (k • a) • toUnderlying m = k • (τ a • toUnderlying m)
    rw [map_smul, smul_assoc]

instance [NormedAddCommGroup M] [NormedSpace 𝕜 M] :
    NormedAugmentedModule 𝕜 Λ τ (AugmentedModule τ M) where
  norm_smul_eq a m := by
    change ‖τ a • toUnderlying m‖ = ‖τ a‖ * ‖toUnderlying m‖
    exact norm_smul (τ a) (toUnderlying m)

@[simp]
theorem norm_smul_eq [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    (a : Λ) (m : AugmentedModule τ M) :
    ‖a • m‖ = ‖τ a‖ * ‖m‖ :=
  norm_augmented_smul a m

instance [NormedAddCommGroup M] [NormedSpace 𝕜 M] :
    ContinuousConstSMul Λ (AugmentedModule τ M) where
  continuous_const_smul a := by
    have hc : Continuous (fun m : M ↦ τ a • m) := continuous_const_smul (τ a)
    exact hc

instance [NormedAddCommGroup M] [NormedSpace 𝕜 M] :
    UniformContinuousConstSMul Λ (AugmentedModule τ M) :=
  uniformContinuousConstSMul_of_continuousConstSMul Λ (AugmentedModule τ M)

end AugmentedModule

/-- The base field `𝕜` is canonically a normed `(𝕜, id)`-module over itself. -/
instance instNormedAugmentedModuleSelf :
    NormedAugmentedModule 𝕜 𝕜 (AlgHom.id 𝕜 𝕜) 𝕜 where
  norm_smul_eq a m := by simp

section Completion

/-- Any `NormedAugmentedModule 𝕜 Λ τ M` has uniformly continuous scalar multiplication by `Λ`. -/
theorem uniformContinuousConstSMul_of_normedAugmentedModule (τ : Λ →ₐ[𝕜] 𝕜) (M : Type*)
    [NormedAddCommGroup M] [NormedSpace 𝕜 M] [Module Λ M] [IsScalarTower 𝕜 Λ M]
    [NormedAugmentedModule 𝕜 Λ τ M] :
    UniformContinuousConstSMul Λ M :=
  @uniformContinuousConstSMul_of_continuousConstSMul Λ M _ _ _ _ ⟨fun a ↦
    AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun m ↦ a • m
         map_zero' := smul_zero a
         map_add' := fun x y ↦ smul_add a x y } : M →+ M) ‖τ a‖ fun m ↦
      (norm_augmented_smul (𝕜 := 𝕜) (τ := τ) a m).le⟩

variable {τ : Λ →ₐ[𝕜] 𝕜} {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  [Module Λ M] [IsScalarTower 𝕜 Λ M] [NormedAugmentedModule 𝕜 Λ τ M]
  [UniformContinuousConstSMul Λ M]

noncomputable instance instNormedAugmentedModuleCompletion :
    NormedAugmentedModule 𝕜 Λ τ (UniformSpace.Completion M) where
  norm_smul_eq a x := by
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (continuous_norm.comp (continuous_const_smul a))
        (continuous_const.mul continuous_norm)
    | ih m =>
      rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, norm_augmented_smul (𝕜 := 𝕜) (τ := τ)]

theorem completion_norm_smul_eq (a : Λ) (x : UniformSpace.Completion M) :
    ‖a • x‖ = ‖τ a‖ * ‖x‖ :=
  norm_augmented_smul (𝕜 := 𝕜) (τ := τ) a x

end Completion

section AlgebraLp

/-- A finite-dimensional `𝕜`-algebra `Λ` equipped with an explicit `n`-element `𝕜`-basis `b`,
the $\ell^p$-norm `‖∑ i, k_i b_i‖_p = (∑ i, ‖k_i‖^p)^(1/p)`, and the left `Λ`-action
`a₁ • a₂ = τ a₁ • a₂`. -/
def AlgebraLpSpace {n : ℕ} (_b : Module.Basis (Fin n) 𝕜 Λ) (_τ : Λ →ₐ[𝕜] 𝕜)
    (p : ℝ≥0∞) : Type _ :=
  PiLp p (fun _ : Fin n ↦ 𝕜)

namespace AlgebraLpSpace

variable {n : ℕ} {b : Module.Basis (Fin n) 𝕜 Λ} {τ : Λ →ₐ[𝕜] 𝕜} {p : ℝ≥0∞}

noncomputable instance [Fact (1 ≤ p)] : NormedAddCommGroup (AlgebraLpSpace b τ p) :=
  inferInstanceAs (NormedAddCommGroup (PiLp p (fun _ : Fin n ↦ 𝕜)))

noncomputable instance [Fact (1 ≤ p)] : NormedSpace 𝕜 (AlgebraLpSpace b τ p) :=
  inferInstanceAs (NormedSpace 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)))

noncomputable instance [Fact (1 ≤ p)] [CompleteSpace 𝕜] : CompleteSpace (AlgebraLpSpace b τ p) :=
  inferInstanceAs (CompleteSpace (PiLp p (fun _ : Fin n ↦ 𝕜)))

noncomputable instance [Fact (1 ≤ p)] : Module Λ (AlgebraLpSpace b τ p) :=
  Module.compHom (AlgebraLpSpace b τ p) τ.toRingHom

@[simp]
theorem smul_def [Fact (1 ≤ p)] (a : Λ) (x : AlgebraLpSpace b τ p) :
    a • x = τ a • x := rfl

noncomputable instance [Fact (1 ≤ p)] : IsScalarTower 𝕜 Λ (AlgebraLpSpace b τ p) where
  smul_assoc k a x := by
    change τ (k • a) • x = k • (τ a • x)
    rw [map_smul, smul_assoc]

noncomputable instance [Fact (1 ≤ p)] : NormedAugmentedModule 𝕜 Λ τ (AlgebraLpSpace b τ p) where
  norm_smul_eq a x := by
    rw [smul_def, norm_smul]

noncomputable instance [Fact (1 ≤ p)] :
    UniformContinuousConstSMul Λ (AlgebraLpSpace b τ p) :=
  uniformContinuousConstSMul_of_normedAugmentedModule τ (AlgebraLpSpace b τ p)

theorem norm_smul_eq [Fact (1 ≤ p)] (a : Λ) (x : AlgebraLpSpace b τ p) :
    ‖a • x‖ = ‖τ a‖ * ‖x‖ :=
  norm_augmented_smul a x

/-- Coordinate equivalence between `AlgebraLpSpace b τ p` and `Fin n → 𝕜`. -/
def toFunEquiv : AlgebraLpSpace b τ p ≃ (Fin n → 𝕜) :=
  WithLp.equiv p (Fin n → 𝕜)

/-- Linear equivalence identifying `AlgebraLpSpace b τ p` with `Λ` via the basis `b`. -/
noncomputable def linearEquivAlgebra [Fact (1 ≤ p)] : AlgebraLpSpace b τ p ≃ₗ[𝕜] Λ :=
  (WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).trans b.equivFun.symm

/-- Explicit $\ell^p$-norm formula on `AlgebraLpSpace b τ p` for `1 ≤ p < ∞`. -/
theorem norm_eq_sum_rpow [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : AlgebraLpSpace b τ p) :
    ‖x‖ = (∑ i : Fin n, ‖toFunEquiv x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' hp
  exact PiLp.norm_eq_sum (p := p) hp0 x

end AlgebraLpSpace

end AlgebraLp

end NormedSpace

namespace MeasureTheory

/-- A compact real interval `[c, d]` equipped with an interior split point `ξ ∈ (c, d)`,
order-preserving bijections `κLeft : [c, d] ≃o [c, ξ]` and `κRight : [c, d] ≃o [ξ, d]`,
and a finite atomless Borel measure `μ` of full support that scales proportionally under
`κLeft` and `κRight`. -/
structure SubdivisionMeasureSpace where
  /-- Left endpoint `c` of the interval `[c, d]`. -/
  leftEnd : ℝ
  /-- Interior subdivision point `ξ ∈ (c, d)`. -/
  splitPt : ℝ
  /-- Right endpoint `d` of the interval `[c, d]`. -/
  rightEnd : ℝ
  /-- Proof that `c < ξ`. -/
  left_lt_split : leftEnd < splitPt
  /-- Proof that `ξ < d`. -/
  split_lt_right : splitPt < rightEnd
  /-- Order-preserving bijection `[c, d] ≃o [c, ξ]`. -/
  κLeft : Icc leftEnd rightEnd ≃o Icc leftEnd splitPt
  /-- Order-preserving bijection `[c, d] ≃o [ξ, d]`. -/
  κRight : Icc leftEnd rightEnd ≃o Icc splitPt rightEnd
  /-- Finite atomless Borel measure on `[c, d]`. -/
  measure : Measure (Icc leftEnd rightEnd)
  /-- Finiteness of `measure`. -/
  isFiniteMeasure : IsFiniteMeasure measure
  /-- Atomlessness of `measure`. -/
  nullSingleton : NullSingletonClass measure
  /-- Full open positivity of `measure`. -/
  isOpenPosMeasure : measure.IsOpenPosMeasure
  /-- Left proportional scaling factor. -/
  weightLeft : ℝ
  /-- Right proportional scaling factor. -/
  weightRight : ℝ
  /-- Positivity of `weightLeft`. -/
  weightLeft_pos : 0 < weightLeft
  /-- Positivity of `weightRight`. -/
  weightRight_pos : 0 < weightRight
  /-- Sum of proportional scaling factors equals `1`. -/
  weightLeft_add_weightRight : weightLeft + weightRight = 1
  /-- Pullback of `measure` under `κLeft` equals `weightLeft • measure`. -/
  comap_κLeft :
    Measure.comap (fun x : Icc leftEnd rightEnd ↦
      (⟨(κLeft x : ℝ), (κLeft x).property.1, (κLeft x).property.2.trans split_lt_right.le⟩ :
        Icc leftEnd rightEnd)) measure =
      ENNReal.ofReal weightLeft • measure
  /-- Pullback of `measure` under `κRight` equals `weightRight • measure`. -/
  comap_κRight :
    Measure.comap (fun x : Icc leftEnd rightEnd ↦
      (⟨(κRight x : ℝ), left_lt_split.le.trans (κRight x).property.1, (κRight x).property.2⟩ :
        Icc leftEnd rightEnd)) measure =
      ENNReal.ofReal weightRight • measure

namespace SubdivisionMeasureSpace

attribute [instance] isFiniteMeasure nullSingleton isOpenPosMeasure

/-- Ambient left-to-right inclusion of `[c, ξ]` into `[c, d]`. -/
def leftIncl (I : SubdivisionMeasureSpace) :
    Icc I.leftEnd I.splitPt → Icc I.leftEnd I.rightEnd :=
  fun y ↦ ⟨y.val, y.property.1, y.property.2.trans I.split_lt_right.le⟩

/-- Ambient left-to-right inclusion of `[ξ, d]` into `[c, d]`. -/
def rightIncl (I : SubdivisionMeasureSpace) :
    Icc I.splitPt I.rightEnd → Icc I.leftEnd I.rightEnd :=
  fun y ↦ ⟨y.val, I.left_lt_split.le.trans y.property.1, y.property.2⟩

/-- Self-map of `[c, d]` onto `[c, ξ]` induced by `κLeft`. -/
def leftSelfMap (I : SubdivisionMeasureSpace) :
    Icc I.leftEnd I.rightEnd → Icc I.leftEnd I.rightEnd :=
  fun x ↦ I.leftIncl (I.κLeft x)

/-- Self-map of `[c, d]` onto `[ξ, d]` induced by `κRight`. -/
def rightSelfMap (I : SubdivisionMeasureSpace) :
    Icc I.leftEnd I.rightEnd → Icc I.leftEnd I.rightEnd :=
  fun x ↦ I.rightIncl (I.κRight x)

@[simp]
theorem leftSelfMap_apply (I : SubdivisionMeasureSpace) (x : Icc I.leftEnd I.rightEnd) :
    (I.leftSelfMap x : ℝ) = (I.κLeft x : ℝ) := rfl

@[simp]
theorem rightSelfMap_apply (I : SubdivisionMeasureSpace) (x : Icc I.leftEnd I.rightEnd) :
    (I.rightSelfMap x : ℝ) = (I.κRight x : ℝ) := rfl

theorem left_lt_right (I : SubdivisionMeasureSpace) : I.leftEnd < I.rightEnd :=
  I.left_lt_split.trans I.split_lt_right

theorem measure_univ_pos (I : SubdivisionMeasureSpace) : 0 < I.measure univ :=
  isOpen_univ.measure_pos I.measure ⟨⟨I.leftEnd, le_rfl, I.left_lt_right.le⟩, mem_univ _⟩

theorem measure_univ_ne_zero (I : SubdivisionMeasureSpace) : I.measure univ ≠ 0 :=
  I.measure_univ_pos.ne'

theorem measure_univ_ne_top (I : SubdivisionMeasureSpace) : I.measure univ ≠ ⊤ :=
  measure_ne_top I.measure univ

theorem real_measure_univ_pos (I : SubdivisionMeasureSpace) : 0 < I.measure.real univ :=
  ENNReal.toReal_pos I.measure_univ_ne_zero I.measure_univ_ne_top

theorem continuous_leftSelfMap (I : SubdivisionMeasureSpace) : Continuous I.leftSelfMap := by
  refine Continuous.subtype_mk (continuous_subtypeVal.comp ?_) _
  exact I.κLeft.continuous

theorem continuous_rightSelfMap (I : SubdivisionMeasureSpace) : Continuous I.rightSelfMap := by
  refine Continuous.subtype_mk (continuous_subtypeVal.comp ?_) _
  exact I.κRight.continuous

theorem injective_leftSelfMap (I : SubdivisionMeasureSpace) :
    Function.Injective I.leftSelfMap := by
  intro x y hxy
  refine I.κLeft.injective (Subtype.ext ?_)
  simpa using congrArg Subtype.val hxy

theorem injective_rightSelfMap (I : SubdivisionMeasureSpace) :
    Function.Injective I.rightSelfMap := by
  intro x y hxy
  refine I.κRight.injective (Subtype.ext ?_)
  simpa using congrArg Subtype.val hxy

theorem measurableEmbedding_leftSelfMap (I : SubdivisionMeasureSpace) :
    MeasurableEmbedding I.leftSelfMap :=
  (I.continuous_leftSelfMap.isClosedEmbedding I.injective_leftSelfMap).measurableEmbedding

theorem measurableEmbedding_rightSelfMap (I : SubdivisionMeasureSpace) :
    MeasurableEmbedding I.rightSelfMap :=
  (I.continuous_rightSelfMap.isClosedEmbedding I.injective_rightSelfMap).measurableEmbedding

/-- Order isomorphism rescaling `[c, d]` affinely onto `[c, ξ]`. -/
noncomputable def affineLeftOrderIso (c ξ d : ℝ) (hcξ : c < ξ) (hξd : ξ < d) :
    Icc c d ≃o Icc c ξ where
  toFun x := ⟨c + ((ξ - c) / (d - c)) * (x.val - c), Set.mem_Icc.mpr (by
    have hcd : 0 < d - c := by linarith
    have hxmem := Set.mem_Icc.mp x.property
    have hx0 : 0 ≤ x.val - c := sub_nonneg.mpr hxmem.1
    have hx1 : x.val - c ≤ d - c := sub_le_sub_right hxmem.2 c
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((ξ - c) / (d - c)) * (x.val - c) := by positivity
      linarith
    · have hmul : ((ξ - c) / (d - c)) * (x.val - c) ≤ ((ξ - c) / (d - c)) * (d - c) :=
        mul_le_mul_of_nonneg_left hx1 (by positivity)
      rw [div_mul_cancel₀ _ hcd.ne'] at hmul
      linarith)⟩
  invFun y := ⟨c + ((d - c) / (ξ - c)) * (y.val - c), Set.mem_Icc.mpr (by
    have hcd : 0 < d - c := sub_pos.mpr (hcξ.trans hξd)
    have hcξ0 : 0 < ξ - c := by linarith
    have hymem := Set.mem_Icc.mp y.property
    have hy0 : 0 ≤ y.val - c := sub_nonneg.mpr hymem.1
    have hy1 : y.val - c ≤ ξ - c := sub_le_sub_right hymem.2 c
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((d - c) / (ξ - c)) * (y.val - c) := by positivity
      linarith
    · have hmul : ((d - c) / (ξ - c)) * (y.val - c) ≤ ((d - c) / (ξ - c)) * (ξ - c) :=
        mul_le_mul_of_nonneg_left hy1 (by positivity)
      rw [div_mul_cancel₀ _ hcξ0.ne'] at hmul
      linarith)⟩
  left_inv x := by
    ext
    have hcd : (d - c) ≠ 0 := by linarith
    have hcξ0 : (ξ - c) ≠ 0 := by linarith
    field_simp
    ring
  right_inv y := by
    ext
    have hcd : (d - c) ≠ 0 := by linarith
    have hcξ0 : (ξ - c) ≠ 0 := by linarith
    field_simp
    ring
  map_rel_iff' {x₁ x₂} := by
    have hpos : 0 < (ξ - c) / (d - c) :=
      div_pos (sub_pos.mpr hcξ) (sub_pos.mpr (hcξ.trans hξd))
    rw [← Subtype.coe_le_coe (x := x₁) (y := x₂)]
    exact (add_le_add_iff_left c).trans
      ((mul_le_mul_iff_right₀ hpos).trans (sub_le_sub_iff_right c))

/-- Order isomorphism rescaling `[c, d]` affinely onto `[ξ, d]`. -/
noncomputable def affineRightOrderIso (c ξ d : ℝ) (hcξ : c < ξ) (hξd : ξ < d) :
    Icc c d ≃o Icc ξ d where
  toFun x := ⟨ξ + ((d - ξ) / (d - c)) * (x.val - c), Set.mem_Icc.mpr (by
    have hcd : 0 < d - c := by linarith
    have hxmem := Set.mem_Icc.mp x.property
    have hx0 : 0 ≤ x.val - c := sub_nonneg.mpr hxmem.1
    have hx1 : x.val - c ≤ d - c := sub_le_sub_right hxmem.2 c
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((d - ξ) / (d - c)) * (x.val - c) := by positivity
      linarith
    · have hmul : ((d - ξ) / (d - c)) * (x.val - c) ≤ ((d - ξ) / (d - c)) * (d - c) :=
        mul_le_mul_of_nonneg_left hx1 (by positivity)
      rw [div_mul_cancel₀ _ hcd.ne'] at hmul
      linarith)⟩
  invFun y := ⟨c + ((d - c) / (d - ξ)) * (y.val - ξ), Set.mem_Icc.mpr (by
    have hcd : 0 < d - c := sub_pos.mpr (hcξ.trans hξd)
    have hξd0 : 0 < d - ξ := by linarith
    have hymem := Set.mem_Icc.mp y.property
    have hy0 : 0 ≤ y.val - ξ := sub_nonneg.mpr hymem.1
    have hy1 : y.val - ξ ≤ d - ξ := sub_le_sub_right hymem.2 ξ
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((d - c) / (d - ξ)) * (y.val - ξ) := by positivity
      linarith
    · have hmul : ((d - c) / (d - ξ)) * (y.val - ξ) ≤ ((d - c) / (d - ξ)) * (d - ξ) :=
        mul_le_mul_of_nonneg_left hy1 (by positivity)
      rw [div_mul_cancel₀ _ hξd0.ne'] at hmul
      linarith)⟩
  left_inv x := by
    ext
    have hcd : (d - c) ≠ 0 := by linarith
    have hξd0 : (d - ξ) ≠ 0 := by linarith
    field_simp
    ring
  right_inv y := by
    ext
    have hcd : (d - c) ≠ 0 := by linarith
    have hξd0 : (d - ξ) ≠ 0 := by linarith
    field_simp
    ring
  map_rel_iff' {x₁ x₂} := by
    have hpos : 0 < (d - ξ) / (d - c) :=
      div_pos (sub_pos.mpr hξd) (sub_pos.mpr (hcξ.trans hξd))
    rw [← Subtype.coe_le_coe (x := x₁) (y := x₂)]
    exact (add_le_add_iff_left ξ).trans
      ((mul_le_mul_iff_right₀ hpos).trans (sub_le_sub_iff_right c))

private theorem comap_subtype_affine_volume {c d : ℝ} (_hcd : c ≤ d) (a b : ℝ) (ha : 0 < a)
    (f : Icc c d → Icc c d) (hf : ∀ x : Icc c d, (f x : ℝ) = a * x.val + b) :
    Measure.comap f (volume.comap (Subtype.val : Icc c d → ℝ)) =
      ENNReal.ofReal a • (volume.comap (Subtype.val : Icc c d → ℝ)) := by
  let μ : Measure (Icc c d) := volume.comap Subtype.val
  have hEmb : MeasurableEmbedding (Subtype.val : Icc c d → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hEmb.comap_apply volume univ, Subtype.coe_image_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hf_cont : Continuous f := by
    have hc : Continuous (fun x : Icc c d ↦ a * x.val + b) := by fun_prop
    refine continuous_induced_rng.2 ?_
    simpa only [Function.comp_def, hf] using hc
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext
    have := congrArg Subtype.val hxy
    rw [hf x, hf y] at this
    exact mul_left_cancel₀ ha.ne' (add_right_cancel this)
  have hf_emb : MeasurableEmbedding f := (hf_cont.isClosedEmbedding hf_inj).measurableEmbedding
  have : IsFiniteMeasure (Measure.comap f μ) := by
    refine ⟨?_⟩
    rw [hf_emb.comap_apply μ univ]
    exact measure_lt_top μ (f '' univ)
  refine Measure.ext_of_Iic (Measure.comap f μ) (ENNReal.ofReal a • μ) fun x ↦ ?_
  have himg_x : (Subtype.val : Icc c d → ℝ) '' Iic x = Icc c x.val := by
    ext r
    simp only [mem_image, mem_Iic, mem_Icc, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨⟨hcr, _⟩, hrx⟩ ↦ ⟨hcr, hrx⟩,
      fun ⟨hcr, hrx⟩ ↦ ⟨⟨hcr, hrx.trans (Set.mem_Icc.mp x.property).2⟩, hrx⟩⟩
  have himg_fx : (Subtype.val : Icc c d → ℝ) '' (f '' Iic x) = Icc (a * c + b) (a * x.val + b) := by
    ext r
    simp only [mem_image, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨y, ⟨z, hzx, rfl⟩, rfl⟩
      rw [hf z]
      have hcz : c ≤ z.val := (Set.mem_Icc.mp z.property).1
      have hzx' : z.val ≤ x.val := hzx
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hcz ha.le],
        by linarith [mul_le_mul_of_nonneg_left hzx' ha.le]⟩
    · rintro ⟨hr1, hr2⟩
      have hcu : c ≤ (r - b) / a := (le_div_iff₀ ha).mpr (by linarith)
      have hux : (r - b) / a ≤ x.val := (div_le_iff₀ ha).mpr (by linarith)
      have hud : (r - b) / a ≤ d := hux.trans (Set.mem_Icc.mp x.property).2
      let u : Icc c d := ⟨(r - b) / a, Set.mem_Icc.mpr ⟨hcu, hud⟩⟩
      refine ⟨f u, ⟨u, hux, rfl⟩, ?_⟩
      rw [hf u]
      change a * ((r - b) / a) + b = r
      rw [mul_div_cancel₀ _ ha.ne']
      ring
  rw [hf_emb.comap_apply μ (Iic x)]
  simp only [μ, smul_apply, smul_eq_mul, hEmb.comap_apply volume (f '' Iic x),
    hEmb.comap_apply volume (Iic x), himg_fx, himg_x, Real.volume_Icc,
    ← ENNReal.ofReal_mul ha.le]
  congr 1
  rw [mul_sub]
  ring

/-- The split point `ξ` as an element of `[c, d]`. -/
def splitPtMem (I : SubdivisionMeasureSpace) : Icc I.leftEnd I.rightEnd :=
  ⟨I.splitPt, I.left_lt_split.le, I.split_lt_right.le⟩

@[simp]
theorem splitPtMem_coe (I : SubdivisionMeasureSpace) : (I.splitPtMem : ℝ) = I.splitPt := rfl

theorem range_leftSelfMap (I : SubdivisionMeasureSpace) :
    range I.leftSelfMap = Iic I.splitPtMem := by
  ext y
  simp only [mem_range, mem_Iic, ← Subtype.coe_le_coe (x := y) (y := I.splitPtMem),
    splitPtMem_coe]
  constructor
  · rintro ⟨x, rfl⟩
    exact (Set.mem_Icc.mp (I.κLeft x).property).2
  · intro hy
    refine ⟨I.κLeft.symm ⟨y.val, (Set.mem_Icc.mp y.property).1, hy⟩, Subtype.ext ?_⟩
    simp [leftSelfMap, leftIncl]

theorem range_rightSelfMap (I : SubdivisionMeasureSpace) :
    range I.rightSelfMap = Ici I.splitPtMem := by
  ext y
  simp only [mem_range, mem_Ici, ← Subtype.coe_le_coe (x := I.splitPtMem) (y := y),
    splitPtMem_coe]
  constructor
  · rintro ⟨x, rfl⟩
    exact (Set.mem_Icc.mp (I.κRight x).property).1
  · intro hy
    refine ⟨I.κRight.symm ⟨y.val, hy, (Set.mem_Icc.mp y.property).2⟩, Subtype.ext ?_⟩
    simp [rightSelfMap, rightIncl]

theorem inter_range_leftSelfMap_rightSelfMap (I : SubdivisionMeasureSpace) :
    range I.leftSelfMap ∩ range I.rightSelfMap = {I.splitPtMem} := by
  rw [I.range_leftSelfMap, I.range_rightSelfMap, Iic_inter_Ici, Icc_self]

theorem union_range_leftSelfMap_rightSelfMap (I : SubdivisionMeasureSpace) :
    range I.leftSelfMap ∪ range I.rightSelfMap = univ := by
  rw [I.range_leftSelfMap, I.range_rightSelfMap, Iic_union_Ici]

/-- Continuous total left-inverse of `I.leftSelfMap` obtained by clamping to `[c, ξ]`. -/
def leftInvSelf (I : SubdivisionMeasureSpace) :
    Icc I.leftEnd I.rightEnd → Icc I.leftEnd I.rightEnd :=
  fun y ↦
    let z : Icc I.leftEnd I.splitPt :=
      ⟨min y.val I.splitPt, le_min (Set.mem_Icc.mp y.property).1 I.left_lt_split.le,
        min_le_right _ _⟩
    let x := I.κLeft.symm z
    ⟨x.val, (Set.mem_Icc.mp x.property).1, (Set.mem_Icc.mp x.property).2⟩

/-- Continuous total left-inverse of `I.rightSelfMap` obtained by clamping to `[ξ, d]`. -/
def rightInvSelf (I : SubdivisionMeasureSpace) :
    Icc I.leftEnd I.rightEnd → Icc I.leftEnd I.rightEnd :=
  fun y ↦
    let z : Icc I.splitPt I.rightEnd :=
      ⟨max I.splitPt y.val, le_max_left _ _,
        max_le I.split_lt_right.le (Set.mem_Icc.mp y.property).2⟩
    let x := I.κRight.symm z
    ⟨x.val, (Set.mem_Icc.mp x.property).1, (Set.mem_Icc.mp x.property).2⟩

theorem continuous_leftInvSelf (I : SubdivisionMeasureSpace) : Continuous I.leftInvSelf := by
  refine Continuous.subtype_mk (continuous_subtypeVal.comp (I.κLeft.symm.continuous.comp ?_)) _
  exact Continuous.subtype_mk ((continuous_subtypeVal).min continuous_const) _

theorem continuous_rightInvSelf (I : SubdivisionMeasureSpace) : Continuous I.rightInvSelf := by
  refine Continuous.subtype_mk (continuous_subtypeVal.comp (I.κRight.symm.continuous.comp ?_)) _
  exact Continuous.subtype_mk (continuous_const.max continuous_subtypeVal) _

@[simp]
theorem leftInvSelf_leftSelfMap (I : SubdivisionMeasureSpace) (x : Icc I.leftEnd I.rightEnd) :
    I.leftInvSelf (I.leftSelfMap x) = x := by
  have hz : (⟨min (I.leftSelfMap x : ℝ) I.splitPt,
      le_min (Set.mem_Icc.mp (I.leftSelfMap x).property).1 I.left_lt_split.le,
      min_le_right _ _⟩ : Icc I.leftEnd I.splitPt) = I.κLeft x :=
    Subtype.ext (min_eq_left (Set.mem_Icc.mp (I.κLeft x).property).2)
  exact Subtype.ext
    (congrArg Subtype.val ((congrArg I.κLeft.symm hz).trans (I.κLeft.symm_apply_apply x)))

@[simp]
theorem rightInvSelf_rightSelfMap (I : SubdivisionMeasureSpace) (x : Icc I.leftEnd I.rightEnd) :
    I.rightInvSelf (I.rightSelfMap x) = x := by
  have hz : (⟨max I.splitPt (I.rightSelfMap x : ℝ),
      le_max_left _ _,
      max_le I.split_lt_right.le (Set.mem_Icc.mp (I.rightSelfMap x).property).2⟩ :
        Icc I.splitPt I.rightEnd) = I.κRight x :=
    Subtype.ext (max_eq_right (Set.mem_Icc.mp (I.κRight x).property).1)
  exact Subtype.ext
    (congrArg Subtype.val ((congrArg I.κRight.symm hz).trans (I.κRight.symm_apply_apply x)))

theorem leftSelfMap_leftInvSelf_of_mem (I : SubdivisionMeasureSpace)
    {y : Icc I.leftEnd I.rightEnd} (hy : y ∈ range I.leftSelfMap) :
    I.leftSelfMap (I.leftInvSelf y) = y := by
  rcases hy with ⟨x, rfl⟩
  rw [I.leftInvSelf_leftSelfMap]

theorem rightSelfMap_rightInvSelf_of_mem (I : SubdivisionMeasureSpace)
    {y : Icc I.leftEnd I.rightEnd} (hy : y ∈ range I.rightSelfMap) :
    I.rightSelfMap (I.rightInvSelf y) = y := by
  rcases hy with ⟨x, rfl⟩
  rw [I.rightInvSelf_rightSelfMap]

theorem comap_leftSelfMap (I : SubdivisionMeasureSpace) :
    Measure.comap I.leftSelfMap I.measure = ENNReal.ofReal I.weightLeft • I.measure :=
  I.comap_κLeft

theorem comap_rightSelfMap (I : SubdivisionMeasureSpace) :
    Measure.comap I.rightSelfMap I.measure = ENNReal.ofReal I.weightRight • I.measure :=
  I.comap_κRight

/-- Canonical Lebesgue `SubdivisionMeasureSpace` on `[c, d]` split at `ξ ∈ (c, d)`. -/
noncomputable def lebesgue (c ξ d : ℝ) (hcξ : c < ξ) (hξd : ξ < d) :
    SubdivisionMeasureSpace where
  leftEnd := c
  splitPt := ξ
  rightEnd := d
  left_lt_split := hcξ
  split_lt_right := hξd
  κLeft := affineLeftOrderIso c ξ d hcξ hξd
  κRight := affineRightOrderIso c ξ d hcξ hξd
  measure := volume.comap (Subtype.val : Icc c d → ℝ)
  isFiniteMeasure := by
    have hEmb : MeasurableEmbedding (Subtype.val : Icc c d → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Icc
    refine ⟨?_⟩
    rw [hEmb.comap_apply volume univ, Subtype.coe_image_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  nullSingleton := by
    have hEmb : MeasurableEmbedding (Subtype.val : Icc c d → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Icc
    refine ⟨fun x ↦ ?_⟩
    rw [hEmb.comap_apply volume {x}, Set.image_singleton, Real.volume_singleton]
  isOpenPosMeasure := by
    have hEmb : MeasurableEmbedding (Subtype.val : Icc c d → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Icc
    refine ⟨fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
    rw [hEmb.comap_apply volume U]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hcd : c < d := hcξ.trans hξd
    have hsub : Icc (max c (x.val - ε / 2)) (min d (x.val + ε / 2)) ⊆ Subtype.val '' U := by
      intro r hr
      have hrmem := Set.mem_Icc.mp hr
      have hrc : c ≤ r := (le_max_left c _).trans hrmem.1
      have hrd : r ≤ d := hrmem.2.trans (min_le_left d _)
      refine ⟨⟨r, Set.mem_Icc.mpr ⟨hrc, hrd⟩⟩, hball ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : x.val - ε / 2 ≤ r := (le_max_right c _).trans hrmem.1
      have h2 : r ≤ x.val + ε / 2 := hrmem.2.trans (min_le_right d _)
      constructor <;> linarith
    refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
    rw [Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]
    exact max_lt (lt_min hcd (by linarith [(Set.mem_Icc.mp x.property).1]))
      (lt_min (by linarith [(Set.mem_Icc.mp x.property).2]) (by linarith))
  weightLeft := (ξ - c) / (d - c)
  weightRight := (d - ξ) / (d - c)
  weightLeft_pos := div_pos (sub_pos.mpr hcξ) (sub_pos.mpr (hcξ.trans hξd))
  weightRight_pos := div_pos (sub_pos.mpr hξd) (sub_pos.mpr (hcξ.trans hξd))
  weightLeft_add_weightRight := by
    have hne : d - c ≠ 0 := (sub_pos.mpr (hcξ.trans hξd)).ne'
    field_simp
    ring
  comap_κLeft := by
    refine comap_subtype_affine_volume (hcξ.trans hξd).le ((ξ - c) / (d - c))
      (c - ((ξ - c) / (d - c)) * c)
      (div_pos (sub_pos.mpr hcξ) (sub_pos.mpr (hcξ.trans hξd))) _ fun x ↦ ?_
    change c + ((ξ - c) / (d - c)) * (x.val - c) =
      ((ξ - c) / (d - c)) * x.val + (c - ((ξ - c) / (d - c)) * c)
    ring
  comap_κRight := by
    refine comap_subtype_affine_volume (hcξ.trans hξd).le ((d - ξ) / (d - c))
      (ξ - ((d - ξ) / (d - c)) * c)
      (div_pos (sub_pos.mpr hξd) (sub_pos.mpr (hcξ.trans hξd))) _ fun x ↦ ?_
    change ξ + ((d - ξ) / (d - c)) * (x.val - c) =
      ((d - ξ) / (d - c)) * x.val + (ξ - ((d - ξ) / (d - c)) * c)
    ring

@[simp]
theorem lebesgue_weightLeft (c ξ d : ℝ) (hcξ : c < ξ) (hξd : ξ < d) :
    (lebesgue c ξ d hcξ hξd).weightLeft = (ξ - c) / (d - c) := rfl

@[simp]
theorem lebesgue_weightRight (c ξ d : ℝ) (hcξ : c < ξ) (hξd : ξ < d) :
    (lebesgue c ξ d hcξ hξd).weightRight = (d - ξ) / (d - c) := rfl

@[simp]
theorem lebesgue_measure (c ξ d : ℝ) (hcξ : c < ξ) (hξd : ξ < d) :
    (lebesgue c ξ d hcξ hξd).measure = volume.comap (Subtype.val : Icc c d → ℝ) := rfl

/-- Midpoint split coordinate obtained by pulling back `I₂.splitPtMem` along `κ`. -/
noncomputable def pullbackSplitPt (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (_hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) : ℝ :=
  (κ.symm I₂.splitPtMem).val

theorem pullbackSplitPt_gt (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    c < pullbackSplitPt I₂ hcd κ := by
  have hleft_eq : (κ ⟨c, le_rfl, hcd⟩).val = I₂.leftEnd := by
    apply le_antisymm _ (Set.mem_Icc.mp (κ ⟨c, le_rfl, hcd⟩).property).1
    let bot₂ : Icc I₂.leftEnd I₂.rightEnd := ⟨I₂.leftEnd, le_rfl, I₂.left_lt_right.le⟩
    have hc_le : (⟨c, le_rfl, hcd⟩ : Icc c d) ≤ κ.symm bot₂ :=
      (Set.mem_Icc.mp (κ.symm bot₂).property).1
    have hκ_le := κ.monotone hc_le
    rw [κ.apply_symm_apply] at hκ_le
    exact hκ_le
  have hlt : κ ⟨c, le_rfl, hcd⟩ < κ (κ.symm I₂.splitPtMem) := by
    rw [← Subtype.coe_lt_coe, hleft_eq, κ.apply_symm_apply, splitPtMem_coe]
    exact I₂.left_lt_split
  exact κ.lt_iff_lt.mp hlt

theorem pullbackSplitPt_lt (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    pullbackSplitPt I₂ hcd κ < d := by
  have hright_eq : (κ ⟨d, hcd, le_rfl⟩).val = I₂.rightEnd := by
    apply le_antisymm (Set.mem_Icc.mp (κ ⟨d, hcd, le_rfl⟩).property).2 _
    let top₂ : Icc I₂.leftEnd I₂.rightEnd := ⟨I₂.rightEnd, I₂.left_lt_right.le, le_rfl⟩
    have h_le_d : κ.symm top₂ ≤ (⟨d, hcd, le_rfl⟩ : Icc c d) :=
      (Set.mem_Icc.mp (κ.symm top₂).property).2
    have hκ_le := κ.monotone h_le_d
    rw [κ.apply_symm_apply] at hκ_le
    exact hκ_le
  have hlt : κ (κ.symm I₂.splitPtMem) < κ ⟨d, hcd, le_rfl⟩ := by
    rw [← Subtype.coe_lt_coe, hright_eq, κ.apply_symm_apply, splitPtMem_coe]
    exact I₂.split_lt_right
  exact κ.lt_iff_lt.mp hlt

/-- Left-half order isomorphism induced by `κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd`. -/
noncomputable def pullbackLeftSubIso (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    Icc c (pullbackSplitPt I₂ hcd κ) ≃o Icc I₂.leftEnd I₂.splitPt where
  toFun x := ⟨(κ ⟨x.val, x.property.1, x.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩).val,
    (Set.mem_Icc.mp (κ ⟨x.val, x.property.1,
      x.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩).property).1, by
      have hle : (⟨x.val, x.property.1,
        x.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩ : Icc c d) ≤
          κ.symm I₂.splitPtMem := x.property.2
      have hκ : κ ⟨x.val, x.property.1, x.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩ ≤
          κ (κ.symm I₂.splitPtMem) := κ.monotone hle
      rw [κ.apply_symm_apply] at hκ
      exact hκ⟩
  invFun y := ⟨(κ.symm ⟨y.val, y.property.1, y.property.2.trans I₂.split_lt_right.le⟩).val,
    (Set.mem_Icc.mp (κ.symm ⟨y.val, y.property.1,
      y.property.2.trans I₂.split_lt_right.le⟩).property).1, by
      have hle : (⟨y.val, y.property.1, y.property.2.trans I₂.split_lt_right.le⟩ :
          Icc I₂.leftEnd I₂.rightEnd) ≤ I₂.splitPtMem := y.property.2
      exact κ.symm.monotone hle⟩
  left_inv x := by
    exact Subtype.ext (congrArg (Subtype.val : Icc c d → ℝ)
      (κ.symm_apply_apply ⟨x.val, x.property.1,
        x.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩))
  right_inv y := by
    exact Subtype.ext (congrArg (Subtype.val : Icc I₂.leftEnd I₂.rightEnd → ℝ)
      (κ.apply_symm_apply ⟨y.val, y.property.1, y.property.2.trans I₂.split_lt_right.le⟩))
  map_rel_iff' {a b} := by
    change (κ ⟨a.val, a.property.1, a.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩).val ≤
        (κ ⟨b.val, b.property.1, b.property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩).val ↔ a ≤ b
    rw [Subtype.coe_le_coe, κ.le_iff_le]
    rfl

/-- Right-half order isomorphism induced by `κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd`. -/
noncomputable def pullbackRightSubIso (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    Icc (pullbackSplitPt I₂ hcd κ) d ≃o Icc I₂.splitPt I₂.rightEnd where
  toFun x := ⟨(κ ⟨x.val, (pullbackSplitPt_gt I₂ hcd κ).le.trans x.property.1, x.property.2⟩).val, by
    have hle : κ.symm I₂.splitPtMem ≤
        ⟨x.val, (pullbackSplitPt_gt I₂ hcd κ).le.trans x.property.1, x.property.2⟩ := x.property.1
    have hκ := κ.monotone hle
    rw [κ.apply_symm_apply] at hκ
    exact hκ,
    (Set.mem_Icc.mp (κ ⟨x.val, (pullbackSplitPt_gt I₂ hcd κ).le.trans x.property.1,
      x.property.2⟩).property).2⟩
  invFun y := ⟨(κ.symm ⟨y.val, I₂.left_lt_split.le.trans y.property.1, y.property.2⟩).val, by
    have hle : I₂.splitPtMem ≤ ⟨y.val, I₂.left_lt_split.le.trans y.property.1, y.property.2⟩ :=
      y.property.1
    exact κ.symm.monotone hle,
    (Set.mem_Icc.mp (κ.symm ⟨y.val, I₂.left_lt_split.le.trans y.property.1,
      y.property.2⟩).property).2⟩
  left_inv x := by
    exact Subtype.ext (congrArg (Subtype.val : Icc c d → ℝ)
      (κ.symm_apply_apply ⟨x.val, (pullbackSplitPt_gt I₂ hcd κ).le.trans x.property.1,
        x.property.2⟩))
  right_inv y := by
    exact Subtype.ext (congrArg (Subtype.val : Icc I₂.leftEnd I₂.rightEnd → ℝ)
      (κ.apply_symm_apply ⟨y.val, I₂.left_lt_split.le.trans y.property.1, y.property.2⟩))
  map_rel_iff' {a b} := by
    change (κ ⟨a.val, (pullbackSplitPt_gt I₂ hcd κ).le.trans a.property.1, a.property.2⟩).val ≤
        (κ ⟨b.val, (pullbackSplitPt_gt I₂ hcd κ).le.trans b.property.1, b.property.2⟩).val ↔ a ≤ b
    rw [Subtype.coe_le_coe, κ.le_iff_le]
    rfl

/-- Pull back a `SubdivisionMeasureSpace` `I₂` along an order isomorphism
`κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd`. -/
noncomputable def pullbackOrderIso (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) : SubdivisionMeasureSpace where
  leftEnd := c
  splitPt := pullbackSplitPt I₂ hcd κ
  rightEnd := d
  left_lt_split := pullbackSplitPt_gt I₂ hcd κ
  split_lt_right := pullbackSplitPt_lt I₂ hcd κ
  κLeft := κ.trans (I₂.κLeft.trans (pullbackLeftSubIso I₂ hcd κ).symm)
  κRight := κ.trans (I₂.κRight.trans (pullbackRightSubIso I₂ hcd κ).symm)
  measure := Measure.comap κ I₂.measure
  isFiniteMeasure := ⟨by
    have hκ_emb : MeasurableEmbedding κ :=
      { toEquiv := κ.toEquiv
        continuous_toFun := OrderIso.continuous κ
        continuous_invFun := OrderIso.continuous κ.symm :
          Icc c d ≃ₜ Icc I₂.leftEnd I₂.rightEnd }.measurableEmbedding
    rw [hκ_emb.comap_apply I₂.measure univ]
    exact measure_lt_top I₂.measure (κ '' univ)⟩
  nullSingleton := ⟨fun x ↦ by
    have hκ_emb : MeasurableEmbedding κ :=
      { toEquiv := κ.toEquiv
        continuous_toFun := OrderIso.continuous κ
        continuous_invFun := OrderIso.continuous κ.symm :
          Icc c d ≃ₜ Icc I₂.leftEnd I₂.rightEnd }.measurableEmbedding
    rw [hκ_emb.comap_apply I₂.measure {x}, image_singleton]
    exact measure_singleton (κ x)⟩
  isOpenPosMeasure := ⟨fun U hUo ⟨x, hxU⟩ ↦ by
    let κHomeo : Icc c d ≃ₜ Icc I₂.leftEnd I₂.rightEnd :=
      { toEquiv := κ.toEquiv
        continuous_toFun := OrderIso.continuous κ
        continuous_invFun := OrderIso.continuous κ.symm }
    have hκ_emb : MeasurableEmbedding κ := κHomeo.measurableEmbedding
    rw [hκ_emb.comap_apply I₂.measure U]
    exact (κHomeo.isOpen_image.mpr hUo).measure_ne_zero I₂.measure
      ⟨κ x, mem_image_of_mem κ hxU⟩⟩
  weightLeft := I₂.weightLeft
  weightRight := I₂.weightRight
  weightLeft_pos := I₂.weightLeft_pos
  weightRight_pos := I₂.weightRight_pos
  weightLeft_add_weightRight := I₂.weightLeft_add_weightRight
  comap_κLeft := by
    have hκ_cont : Continuous κ := OrderIso.continuous κ
    have hκ_emb : MeasurableEmbedding κ :=
      { toEquiv := κ.toEquiv
        continuous_toFun := hκ_cont
        continuous_invFun := OrderIso.continuous κ.symm :
          Icc c d ≃ₜ Icc I₂.leftEnd I₂.rightEnd }.measurableEmbedding
    let κL := pullbackLeftSubIso I₂ hcd κ
    let g : Icc c d → Icc c d := fun x ↦
      ⟨(κL.symm (I₂.κLeft (κ x))).val, (κL.symm (I₂.κLeft (κ x))).property.1,
        (κL.symm (I₂.κLeft (κ x))).property.2.trans (pullbackSplitPt_lt I₂ hcd κ).le⟩
    have hg_inj : Function.Injective g := fun a b hab ↦
      κ.injective (I₂.κLeft.injective (κL.symm.injective
        (Subtype.ext (congrArg (Subtype.val : Icc c d → ℝ) hab))))
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (continuous_subtypeVal.comp
        ((OrderIso.continuous κL.symm).comp ((OrderIso.continuous I₂.κLeft).comp hκ_cont))) _
    have hg_emb : MeasurableEmbedding g := (hg_cont.isClosedEmbedding hg_inj).measurableEmbedding
    have hg_comm : ∀ x : Icc c d, κ (g x) = I₂.leftSelfMap (κ x) := fun x ↦
      Subtype.ext (congrArg Subtype.val (κ.apply_symm_apply ⟨(I₂.κLeft (κ x)).val,
        (I₂.κLeft (κ x)).property.1, (I₂.κLeft (κ x)).property.2.trans I₂.split_lt_right.le⟩))
    refine Measure.ext fun s _ ↦ ?_
    change Measure.comap g (Measure.comap κ I₂.measure) s =
      (ENNReal.ofReal I₂.weightLeft • Measure.comap κ I₂.measure) s
    rw [hg_emb.comap_apply, hκ_emb.comap_apply, smul_apply, smul_eq_mul, hκ_emb.comap_apply]
    have himg : κ '' (g '' s) = I₂.leftSelfMap '' (κ '' s) := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨κ x, ⟨x, hxs, rfl⟩, (hg_comm x).symm⟩
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨g x, ⟨x, hxs, rfl⟩, hg_comm x⟩
    rw [himg]
    have hL_inj : Function.Injective I₂.leftSelfMap := fun a b hab ↦
      I₂.κLeft.injective (Subtype.ext (congrArg (Subtype.val : Icc I₂.leftEnd I₂.rightEnd → ℝ) hab))
    have hL_emb : MeasurableEmbedding I₂.leftSelfMap :=
      (I₂.continuous_leftSelfMap.isClosedEmbedding hL_inj).measurableEmbedding
    have hcomap₂ := congrArg (fun μ : Measure (Icc I₂.leftEnd I₂.rightEnd) ↦ μ (κ '' s))
      I₂.comap_leftSelfMap
    rwa [hL_emb.comap_apply, smul_apply, smul_eq_mul] at hcomap₂
  comap_κRight := by
    have hκ_cont : Continuous κ := OrderIso.continuous κ
    have hκ_emb : MeasurableEmbedding κ :=
      { toEquiv := κ.toEquiv
        continuous_toFun := hκ_cont
        continuous_invFun := OrderIso.continuous κ.symm :
          Icc c d ≃ₜ Icc I₂.leftEnd I₂.rightEnd }.measurableEmbedding
    let κR := pullbackRightSubIso I₂ hcd κ
    let g : Icc c d → Icc c d := fun x ↦
      ⟨(κR.symm (I₂.κRight (κ x))).val,
        (pullbackSplitPt_gt I₂ hcd κ).le.trans (κR.symm (I₂.κRight (κ x))).property.1,
        (κR.symm (I₂.κRight (κ x))).property.2⟩
    have hg_inj : Function.Injective g := fun a b hab ↦
      κ.injective (I₂.κRight.injective (κR.symm.injective
        (Subtype.ext (congrArg (Subtype.val : Icc c d → ℝ) hab))))
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (continuous_subtypeVal.comp
        ((OrderIso.continuous κR.symm).comp ((OrderIso.continuous I₂.κRight).comp hκ_cont))) _
    have hg_emb : MeasurableEmbedding g := (hg_cont.isClosedEmbedding hg_inj).measurableEmbedding
    have hg_comm : ∀ x : Icc c d, κ (g x) = I₂.rightSelfMap (κ x) := fun x ↦
      Subtype.ext (congrArg Subtype.val (κ.apply_symm_apply ⟨(I₂.κRight (κ x)).val,
        I₂.left_lt_split.le.trans (I₂.κRight (κ x)).property.1, (I₂.κRight (κ x)).property.2⟩))
    refine Measure.ext fun s _ ↦ ?_
    change Measure.comap g (Measure.comap κ I₂.measure) s =
      (ENNReal.ofReal I₂.weightRight • Measure.comap κ I₂.measure) s
    rw [hg_emb.comap_apply, hκ_emb.comap_apply, smul_apply, smul_eq_mul, hκ_emb.comap_apply]
    have himg : κ '' (g '' s) = I₂.rightSelfMap '' (κ '' s) := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨κ x, ⟨x, hxs, rfl⟩, (hg_comm x).symm⟩
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨g x, ⟨x, hxs, rfl⟩, hg_comm x⟩
    rw [himg]
    have hR_inj : Function.Injective I₂.rightSelfMap := fun a b hab ↦
      I₂.κRight.injective
        (Subtype.ext (congrArg (Subtype.val : Icc I₂.leftEnd I₂.rightEnd → ℝ) hab))
    have hR_emb : MeasurableEmbedding I₂.rightSelfMap :=
      (I₂.continuous_rightSelfMap.isClosedEmbedding hR_inj).measurableEmbedding
    have hcomap₂ := congrArg (fun μ : Measure (Icc I₂.leftEnd I₂.rightEnd) ↦ μ (κ '' s))
      I₂.comap_rightSelfMap
    rwa [hR_emb.comap_apply, smul_apply, smul_eq_mul] at hcomap₂

@[simp]
theorem pullbackOrderIso_measure (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    (pullbackOrderIso I₂ hcd κ).measure = Measure.comap κ I₂.measure := rfl

@[simp]
theorem pullbackOrderIso_weightLeft (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    (pullbackOrderIso I₂ hcd κ).weightLeft = I₂.weightLeft := rfl

@[simp]
theorem pullbackOrderIso_weightRight (I₂ : SubdivisionMeasureSpace) {c d : ℝ} (hcd : c ≤ d)
    (κ : Icc c d ≃o Icc I₂.leftEnd I₂.rightEnd) :
    (pullbackOrderIso I₂ hcd κ).weightRight = I₂.weightRight := rfl

end SubdivisionMeasureSpace

end MeasureTheory

namespace NormedSpace

section IntegralCategories

/-- An object `(N, v, δ)` of the integral normed module category $\mathscr{N}^p_\Lambda$:
a normed `(Λ, τ)`-module `N`, a distinguished element `point : N`, and a continuous `Λ`-linear
merge map `merge : (Fin (2 ^ n) → N) →L[𝕜] N` preserving `point` and satisfying the
non-expansive weighted $\ell^p$ contraction bound. -/
structure IntegralNormedModule (𝕜 : Type*) (Λ : Type*) [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ) (weights : (Fin n → Bool) → ℝ) where
  /-- Underlying normed module carrier. -/
  carrier : Type*
  /-- Normed additive commutative group structure on `carrier`. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- Normed `𝕜`-vector space structure on `carrier`. -/
  [normedSpace : NormedSpace 𝕜 carrier]
  /-- Left `Λ`-module structure on `carrier`. -/
  [moduleAlgebra : Module Λ carrier]
  /-- Scalar tower compatibility between `𝕜`, `Λ`, and `carrier`. -/
  [isScalarTower : IsScalarTower 𝕜 Λ carrier]
  /-- Augmented norm compatibility on `carrier`. -/
  [normedAugmented : NormedAugmentedModule 𝕜 Λ τ carrier]
  /-- Distinguished element `v ∈ N`. -/
  point : carrier
  /-- Continuous `𝕜`-linear merge map `δ : N^{2^n} → N`. -/
  merge : ((Fin n → Bool) → carrier) →L[𝕜] carrier
  /-- `Λ`-linearity of `merge`. -/
  merge_smul : ∀ (a : Λ) (x : (Fin n → Bool) → carrier), merge (a • x) = a • merge x
  /-- Preservation of the distinguished element `δ(v, …, v) = v`. -/
  merge_point : merge (fun _ ↦ point) = point
  /-- Non-expansiveness of `merge` with respect to the weighted $\ell^p$ norm. -/
  merge_norm_le : ∀ x : (Fin n → Bool) → carrier,
    ‖merge x‖ ≤ (∑ δ : Fin n → Bool, weights δ * ‖x δ‖ ^ p) ^ (1 / p)

attribute [instance] IntegralNormedModule.normedAddCommGroup IntegralNormedModule.normedSpace
  IntegralNormedModule.moduleAlgebra IntegralNormedModule.isScalarTower
  IntegralNormedModule.normedAugmented

instance {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ] {τ : Λ →ₐ[𝕜] 𝕜}
    {n : ℕ} {p : ℝ} {weights : (Fin n → Bool) → ℝ} :
    CoeSort (IntegralNormedModule 𝕜 Λ τ n p weights) (Type _) :=
  ⟨IntegralNormedModule.carrier⟩

/-- Morphism `(N, v, δ) ⟶ (N', v', δ')` in the integral normed module category
$\mathscr{N}^p_\Lambda$. -/
@[ext]
structure IntegralNormedHom {𝕜 : Type*} {Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    {τ : Λ →ₐ[𝕜] 𝕜} {n : ℕ} {p : ℝ} {weights : (Fin n → Bool) → ℝ}
    (N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights) where
  /-- Underlying continuous `𝕜`-linear map. -/
  toContinuousLinearMap : N₁ →L[𝕜] N₂
  /-- Compatibility with the left `Λ`-action. -/
  map_smul_algebra : ∀ (a : Λ) (x : N₁), toContinuousLinearMap (a • x) = a • toContinuousLinearMap x
  /-- Preservation of the distinguished element. -/
  map_point : toContinuousLinearMap N₁.point = N₂.point
  /-- Commutativity with the merge maps. -/
  map_merge : ∀ x : (Fin n → Bool) → N₁,
    toContinuousLinearMap (N₁.merge x) = N₂.merge (fun δ ↦ toContinuousLinearMap (x δ))

namespace IntegralNormedHom

variable {𝕜 : Type*} {Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
  {τ : Λ →ₐ[𝕜] 𝕜} {n : ℕ} {p : ℝ} {weights : (Fin n → Bool) → ℝ}

instance {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights} :
    FunLike (IntegralNormedHom N₁ N₂) N₁ N₂ where
  coe f := f.toContinuousLinearMap
  coe_injective _ _ h :=
    IntegralNormedHom.ext (ContinuousLinearMap.ext fun x ↦ congrFun h x)

@[ext]
theorem ext_apply {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    {f g : IntegralNormedHom N₁ N₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toContinuousLinearMap {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (f : IntegralNormedHom N₁ N₂) :
    (f.toContinuousLinearMap : N₁ → N₂) = f := rfl

@[simp]
theorem apply_point {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (f : IntegralNormedHom N₁ N₂) :
    f N₁.point = N₂.point := f.map_point

@[simp]
theorem apply_merge {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (f : IntegralNormedHom N₁ N₂) (x : (Fin n → Bool) → N₁) :
    f (N₁.merge x) = N₂.merge (fun δ ↦ f (x δ)) := f.map_merge x

@[simp]
theorem apply_smul_algebra {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (f : IntegralNormedHom N₁ N₂) (a : Λ) (x : N₁) :
    f (a • x) = a • f x := f.map_smul_algebra a x

/-- Identity morphism in $\mathscr{N}^p_\Lambda$. -/
def id (N : IntegralNormedModule 𝕜 Λ τ n p weights) : IntegralNormedHom N N where
  toContinuousLinearMap := ContinuousLinearMap.id 𝕜 N
  map_smul_algebra _ _ := rfl
  map_point := rfl
  map_merge _ := rfl

/-- Composition of morphisms in $\mathscr{N}^p_\Lambda$. -/
def comp {N₁ N₂ N₃ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (g : IntegralNormedHom N₂ N₃) (f : IntegralNormedHom N₁ N₂) : IntegralNormedHom N₁ N₃ where
  toContinuousLinearMap := g.toContinuousLinearMap.comp f.toContinuousLinearMap
  map_smul_algebra a x := by simp
  map_point := by simp
  map_merge x := by simp

@[simp]
theorem id_apply (N : IntegralNormedModule 𝕜 Λ τ n p weights) (x : N) :
    id N x = x := rfl

@[simp]
theorem comp_apply {N₁ N₂ N₃ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (g : IntegralNormedHom N₂ N₃) (f : IntegralNormedHom N₁ N₂) (x : N₁) :
    comp g f x = g (f x) := rfl

instance instCategory : CategoryTheory.Category (IntegralNormedModule 𝕜 Λ τ n p weights) where
  Hom N₁ N₂ := IntegralNormedHom N₁ N₂
  id := id
  comp f g := comp g f
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

@[simp]
theorem category_id (N : IntegralNormedModule 𝕜 Λ τ n p weights) :
    (𝟙 N : IntegralNormedHom N N) = id N := rfl

@[simp]
theorem category_comp {N₁ N₂ N₃ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    (f ≫ g : IntegralNormedHom N₁ N₃) = comp g f := rfl

end IntegralNormedHom

/-- An object of the integral Banach module category $\mathscr{A}^p_\Lambda$: an object of
$\mathscr{N}^p_\Lambda$ whose underlying normed `(Λ, τ)`-module is complete. -/
structure IntegralBanachModule (𝕜 : Type*) (Λ : Type*) [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ) (weights : (Fin n → Bool) → ℝ)
    extends IntegralNormedModule 𝕜 Λ τ n p weights where
  /-- Completeness of the underlying normed module. -/
  [complete : CompleteSpace carrier]

attribute [instance] IntegralBanachModule.complete

instance {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ] {τ : Λ →ₐ[𝕜] 𝕜}
    {n : ℕ} {p : ℝ} {weights : (Fin n → Bool) → ℝ} :
    CoeSort (IntegralBanachModule 𝕜 Λ τ n p weights) (Type _) :=
  ⟨fun N ↦ N.toIntegralNormedModule.carrier⟩

instance {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ] {τ : Λ →ₐ[𝕜] 𝕜}
    {n : ℕ} {p : ℝ} {weights : (Fin n → Bool) → ℝ} :
    CategoryTheory.Category (IntegralBanachModule 𝕜 Λ τ n p weights) where
  Hom N₁ N₂ := IntegralNormedHom N₁.toIntegralNormedModule N₂.toIntegralNormedModule
  id N := IntegralNormedHom.id N.toIntegralNormedModule
  comp f g := IntegralNormedHom.comp g f
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

/-- Non-vacuity witness: `(ℝ, 1, average)` is an object of $\mathscr{A}^1_{\mathbb{R}}$ with
uniform dyadic weights `2⁻¹`. -/
theorem exists_integralBanachModule_real :
    Nonempty (IntegralBanachModule.{0, 0, 0} ℝ ℝ (AlgHom.id ℝ ℝ) 1 1 (fun _ ↦ (2 : ℝ)⁻¹)) := by
  let mergeCLM : ((Fin 1 → Bool) → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ δ : Fin 1 → Bool, (2 : ℝ)⁻¹ * x δ
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun k x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        ring
      cont := by fun_prop }
  refine ⟨{ toIntegralNormedModule :=
    { carrier := ℝ
      point := 1
      merge := mergeCLM
      merge_smul := fun a x ↦ by
        change mergeCLM (a • x) = a * mergeCLM x
        simp [smul_eq_mul]
      merge_point := by simp [mergeCLM]
      merge_norm_le := fun x ↦ by
        simp only [mergeCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          Real.norm_eq_abs, Real.rpow_one, one_div, inv_one]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)] } }⟩

end IntegralCategories

end NormedSpace
