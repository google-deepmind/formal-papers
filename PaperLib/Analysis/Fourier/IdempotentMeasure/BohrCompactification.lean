module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import PaperLib.Analysis.Fourier.IdempotentMeasure.CohenTheorem
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The Bohr Compactification of Discrete `ℝ` and the Eberlein–Hahn–Banach Criterion

This module constructs the canonical Bohr compactification `BohrReal` of the discrete additive
group `ℝ`, establishes Pontryagin duality for `BohrReal`, proves density of the canonical real-line
embedding `realToBohr : ℝ → BohrReal`, derives the Eberlein / Hahn–Banach Fourier–Stieltjes
extension criterion on `BohrReal`, and bridges it with Cohen's Idempotent Measure Theorem.

## Main declarations

* `BohrReal`: the Bohr compactification of discrete `ℝ`, realized as the closed subgroup of
  `ℝ → Circle` consisting of all algebraic additive characters, with its compact Hausdorff
  topological group structure and Borel measurable space.
* `BohrReal.bohrEvalChar`, `BohrReal.bohrEvalCharHom`, `BohrReal.bohrEvalCharEquiv`: evaluation
  characters `χ ↦ χ t` and the isomorphism `Multiplicative ℝ ≃* PontryaginDual BohrReal`.
* `BohrReal.realToBohr`, `BohrReal.realToBohrHom`, `BohrReal.denseRange_realToBohr`: the
  canonical continuous injective embedding `x ↦ (t ↦ Real.fourierChar (x * t))` and its density
  in `BohrReal`.
* `BohrReal.charSpan_bohrEvalChar_topologicalClosure_eq_top`: Stone–Weierstrass density of
  trigonometric polynomials in `C(BohrReal, ℂ)`.
* `BohrReal.trigPolyBohr`, `BohrReal.norm_trigPolyBohr_eq_iSup_real`: finite trigonometric
  polynomials on `BohrReal` and equality of their uniform norm with their real-line supremum.
* `BohrReal.strongDual_ext_fourierStieltjes`,
  `BohrReal.exists_strongDual_fourierStieltjes_eq_of_bound`,
  `BohrReal.exists_strongDual_fourierStieltjes_eq_iff`,
  `BohrReal.exists_strongDual_fourierStieltjes_eq_iff_iSup_real`: uniqueness and Eberlein /
  Hahn–Banach characterization of Fourier–Stieltjes transforms on `BohrReal`.
* `BohrReal.mem_addCosetRing_of_fourierStieltjes_indicator`,
  `BohrReal.mem_addCosetRing_of_iSup_real_bound`: Bohr + Cohen coset-ring criteria for subsets
  of `ℝ`.
* `BohrReal.instNontrivial`, `BohrReal.exists_strongDual_fourierStieltjes_const_one`,
  `BohrReal.exists_strongDual_fourierStieltjes_indicator_zero`,
  `BohrReal.not_exists_strongDual_fourierStieltjes_coe_real`: nontriviality, positive, and
  negative witnesses.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Pointwise

/-! ### The Bohr compactification `BohrReal` -/

/-- The Bohr compactification of the discrete additive group `ℝ`, realized as the group of all
algebraic additive characters `χ : ℝ → Circle` (`χ 0 = 1` and `χ (x + y) = χ x * χ y`) endowed
with the topology of pointwise convergence (subspace of `ℝ → Circle`). -/
structure BohrReal where
  /-- The underlying character `ℝ → Circle`. -/
  toFun : ℝ → Circle
  /-- An additive character maps `0` to `1`. -/
  map_zero' : toFun 0 = 1
  /-- An additive character converts addition to multiplication. -/
  map_add' : ∀ x y : ℝ, toFun (x + y) = toFun x * toFun y

namespace BohrReal

/-- Coercion of a character in `BohrReal` to a circle-valued function `ℝ → Circle`. -/
instance : FunLike BohrReal ℝ Circle where
  coe := BohrReal.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {χ ψ : BohrReal} (h : ∀ t : ℝ, χ t = ψ t) : χ = ψ :=
  DFunLike.ext χ ψ h

@[simp]
theorem coe_mk (f : ℝ → Circle) (h0 : f 0 = 1) (hadd : ∀ x y : ℝ, f (x + y) = f x * f y)
    (t : ℝ) :
    (⟨f, h0, hadd⟩ : BohrReal) t = f t :=
  rfl

@[simp]
theorem map_zero (χ : BohrReal) : χ 0 = 1 :=
  χ.map_zero'

@[simp]
theorem map_add (χ : BohrReal) (x y : ℝ) : χ (x + y) = χ x * χ y :=
  χ.map_add' x y

@[simp]
theorem map_neg (χ : BohrReal) (t : ℝ) : χ (-t) = (χ t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← χ.map_add, neg_add_cancel, χ.map_zero]

@[simp]
theorem map_sub (χ : BohrReal) (x y : ℝ) : χ (x - y) = χ x / χ y := by
  rw [sub_eq_add_neg, χ.map_add, χ.map_neg, div_eq_mul_inv]

/-- Pointwise commutative group structure on `BohrReal`. -/
instance : CommGroup BohrReal where
  one := ⟨fun _ ↦ 1, rfl, fun _ _ ↦ (mul_one 1).symm⟩
  mul χ ψ := ⟨fun t ↦ χ t * ψ t, by simp, fun x y ↦ by simp [mul_mul_mul_comm]⟩
  inv χ := ⟨fun t ↦ (χ t)⁻¹, by simp, fun x y ↦ by simp [mul_comm]⟩
  div χ ψ :=
    ⟨fun t ↦ χ t / ψ t, by simp, fun x y ↦ by rw [map_add, map_add, div_mul_div_comm]⟩
  mul_assoc _ _ _ := BohrReal.ext fun t ↦ mul_assoc _ _ _
  one_mul _ := BohrReal.ext fun t ↦ one_mul _
  mul_one _ := BohrReal.ext fun t ↦ mul_one _
  inv_mul_cancel χ := BohrReal.ext fun t ↦ inv_mul_cancel (χ t)
  mul_comm _ _ := BohrReal.ext fun t ↦ mul_comm _ _
  div_eq_mul_inv _ _ := BohrReal.ext fun t ↦ div_eq_mul_inv _ _

@[simp]
theorem one_apply (t : ℝ) : (1 : BohrReal) t = 1 :=
  rfl

@[simp]
theorem mul_apply (χ ψ : BohrReal) (t : ℝ) : (χ * ψ) t = χ t * ψ t :=
  rfl

@[simp]
theorem inv_apply (χ : BohrReal) (t : ℝ) : χ⁻¹ t = (χ t)⁻¹ :=
  rfl

@[simp]
theorem div_apply (χ ψ : BohrReal) (t : ℝ) : (χ / ψ) t = χ t / ψ t :=
  rfl

/-- The pointwise-convergence topology on `BohrReal`, induced by the inclusion into `ℝ → Circle`. -/
instance : TopologicalSpace BohrReal :=
  TopologicalSpace.induced (fun χ : BohrReal ↦ (χ : ℝ → Circle)) inferInstance

/-- The coercion `BohrReal → (ℝ → Circle)` is topologically inducing. -/
theorem isInducing_coeFun : IsInducing (fun χ : BohrReal ↦ (χ : ℝ → Circle)) :=
  ⟨rfl⟩

@[continuity, fun_prop]
theorem continuous_coeFun : Continuous (fun χ : BohrReal ↦ (χ : ℝ → Circle)) :=
  isInducing_coeFun.continuous

@[continuity, fun_prop]
theorem continuous_eval (t : ℝ) : Continuous (fun χ : BohrReal ↦ χ t) :=
  (continuous_apply t).comp continuous_coeFun

/-- The image of `BohrReal` in `ℝ → Circle` is closed in the product topology. -/
theorem isClosed_range_coeFun :
    IsClosed (Set.range (fun χ : BohrReal ↦ (χ : ℝ → Circle))) := by
  have hrange : Set.range (fun χ : BohrReal ↦ (χ : ℝ → Circle)) =
      {f : ℝ → Circle | f 0 = 1} ∩
        ⋂ (x : ℝ) (y : ℝ), {f : ℝ → Circle | f (x + y) = f x * f y} := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨χ, hχ⟩ ↦ hχ ▸ ⟨χ.map_zero, fun x y ↦ χ.map_add x y⟩,
      fun ⟨h0, hadd⟩ ↦ ⟨⟨f, h0, hadd⟩, rfl⟩⟩
  rw [hrange]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  exact isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y))

/-- The coercion `BohrReal → (ℝ → Circle)` is a closed embedding into `ℝ → Circle`. -/
theorem isClosedEmbedding_coeFun :
    IsClosedEmbedding (fun χ : BohrReal ↦ (χ : ℝ → Circle)) where
  toIsInducing := isInducing_coeFun
  injective := DFunLike.coe_injective
  isClosed_range := isClosed_range_coeFun

/-- `BohrReal` is Hausdorff as a subspace of the Hausdorff product space `ℝ → Circle`. -/
instance : T2Space BohrReal :=
  isClosedEmbedding_coeFun.isEmbedding.t2Space

/-- `BohrReal` is compact as a closed subset of the Tychonoff compact product `ℝ → Circle`. -/
instance : CompactSpace BohrReal :=
  isClosedEmbedding_coeFun.compactSpace

/-- `BohrReal` is a topological group under pointwise multiplication and inversion. -/
instance : IsTopologicalGroup BohrReal where
  continuous_mul := by
    rw [isInducing_coeFun.continuous_iff]
    exact continuous_pi fun t ↦
      ((continuous_eval t).comp continuous_fst).mul ((continuous_eval t).comp continuous_snd)
  continuous_inv := by
    rw [isInducing_coeFun.continuous_iff]
    exact continuous_pi fun t ↦ (continuous_eval t).inv

/-- The Borel measurable space on `BohrReal`. -/
instance : MeasurableSpace BohrReal := borel BohrReal

/-- `BohrReal` carries its Borel sigma-algebra. -/
instance : BorelSpace BohrReal := ⟨rfl⟩

/-! ### Evaluation characters and real-line embedding -/

/-- The canonical evaluation character `χ ↦ χ t` on `BohrReal` for `t : ℝ`. -/
def bohrEvalChar (t : ℝ) : PontryaginDual BohrReal where
  toFun χ := χ t
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_eval t

/-- Definitional unfolding of `bohrEvalChar`. -/
theorem bohrEvalChar_def (t : ℝ) :
    bohrEvalChar t =
      { toFun := fun χ ↦ χ t
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_eval t } :=
  rfl

@[simp, grind =]
theorem bohrEvalChar_apply (t : ℝ) (χ : BohrReal) : bohrEvalChar t χ = χ t :=
  rfl

@[simp]
theorem bohrEvalChar_zero : bohrEvalChar 0 = 1 :=
  PontryaginDual.ext fun χ ↦ χ.map_zero

theorem bohrEvalChar_add (s t : ℝ) : bohrEvalChar (s + t) = bohrEvalChar s * bohrEvalChar t :=
  PontryaginDual.ext fun χ ↦ χ.map_add s t

theorem bohrEvalChar_neg (t : ℝ) : bohrEvalChar (-t) = (bohrEvalChar t)⁻¹ :=
  PontryaginDual.ext fun χ ↦ χ.map_neg t

/-- The evaluation map as a group homomorphism `Multiplicative ℝ →* PontryaginDual BohrReal`. -/
def bohrEvalCharHom : Multiplicative ℝ →* PontryaginDual BohrReal where
  toFun t := bohrEvalChar t.toAdd
  map_one' := bohrEvalChar_zero
  map_mul' s t := bohrEvalChar_add s.toAdd t.toAdd

@[simp, grind =]
theorem bohrEvalCharHom_apply (t : Multiplicative ℝ) :
    bohrEvalCharHom t = bohrEvalChar t.toAdd :=
  rfl

/-- The canonical continuous embedding `ℝ → BohrReal`, sending `x` to
`t ↦ Real.fourierChar (x * t)`. -/
def realToBohr (x : ℝ) : BohrReal where
  toFun t := Real.fourierChar (x * t)
  map_zero' := by simp
  map_add' t₁ t₂ := by rw [mul_add, AddChar.map_add_eq_mul]

/-- Definitional unfolding of `realToBohr`. -/
theorem realToBohr_def (x : ℝ) :
    realToBohr x =
      ⟨fun t ↦ Real.fourierChar (x * t), by simp,
        fun t₁ t₂ ↦ by rw [mul_add, AddChar.map_add_eq_mul]⟩ :=
  rfl

@[simp, grind =]
theorem realToBohr_apply (x t : ℝ) : realToBohr x t = Real.fourierChar (x * t) :=
  rfl

@[simp]
theorem realToBohr_zero : realToBohr 0 = 1 := by ext t; simp

theorem realToBohr_add (x y : ℝ) : realToBohr (x + y) = realToBohr x * realToBohr y := by
  ext t; simp [add_mul, AddChar.map_add_eq_mul]

theorem realToBohr_neg (x : ℝ) : realToBohr (-x) = (realToBohr x)⁻¹ := by
  ext t; simp [neg_mul, AddChar.map_neg_eq_inv]

/-- The real-line embedding as a group homomorphism `Multiplicative ℝ →* BohrReal`. -/
def realToBohrHom : Multiplicative ℝ →* BohrReal where
  toFun x := realToBohr x.toAdd
  map_one' := realToBohr_zero
  map_mul' x y := realToBohr_add x.toAdd y.toAdd

@[simp, grind =]
theorem realToBohrHom_apply (x : Multiplicative ℝ) : realToBohrHom x = realToBohr x.toAdd :=
  rfl

@[continuity, fun_prop]
theorem continuous_realToBohr : Continuous realToBohr := by
  rw [isInducing_coeFun.continuous_iff]
  exact continuous_pi fun t ↦ Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)

private theorem eq_zero_of_forall_fourierChar_mul_eq_one {u : ℝ}
    (hu : ∀ x : ℝ, Real.fourierChar (x * u) = 1) : u = 0 := by
  by_contra hne
  have hval := hu (2 * u)⁻¹
  have hmul : (2 * u)⁻¹ * u = (2 : ℝ)⁻¹ := by field_simp [hne]
  rw [hmul, Real.fourierChar_apply'] at hval
  have hpi : 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi := by ring
  rw [hpi] at hval
  exact Circle.exp_pi_ne_one hval

/-- The embedding `realToBohr : ℝ → BohrReal` is injective. -/
theorem realToBohr_injective : Function.Injective realToBohr := by
  intro x y hxy
  have hdiff : ∀ t : ℝ, Real.fourierChar (t * (x - y)) = 1 := fun t ↦ by
    have ht : Real.fourierChar (x * t) = Real.fourierChar (y * t) := DFunLike.congr_fun hxy t
    have hmul : t * (x - y) = x * t + -(y * t) := by ring
    rw [hmul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, ht, mul_inv_cancel]
  exact sub_eq_zero.mp (eq_zero_of_forall_fourierChar_mul_eq_one hdiff)

/-- The evaluation character map `bohrEvalChar : ℝ → PontryaginDual BohrReal` is injective. -/
theorem bohrEvalChar_injective : Function.Injective bohrEvalChar := by
  intro s t hst
  have hdiff : ∀ x : ℝ, Real.fourierChar (x * (s - t)) = 1 := fun x ↦ by
    have hx : Real.fourierChar (x * s) = Real.fourierChar (x * t) :=
      DFunLike.congr_fun hst (realToBohr x)
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hx, mul_inv_cancel]
  exact sub_eq_zero.mp (eq_zero_of_forall_fourierChar_mul_eq_one hdiff)

/-- The evaluation characters `bohrEvalChar t` separate points of `BohrReal`. -/
theorem bohrEvalChar_separatesPoints (χ₁ χ₂ : BohrReal) (h : χ₁ ≠ χ₂) :
    ∃ t : ℝ, bohrEvalChar t χ₁ ≠ bohrEvalChar t χ₂ := by
  by_contra hall; push Not at hall; exact h (BohrReal.ext hall)

/-- **Stone–Weierstrass density on `BohrReal`.** The `⋆`-subalgebra of `C(BohrReal, ℂ)` spanned by
the evaluation characters `bohrEvalChar t` is dense in `C(BohrReal, ℂ)`. -/
theorem charSpan_bohrEvalChar_topologicalClosure_eq_top :
    (PontryaginDual.charSpan bohrEvalCharHom.range).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (PontryaginDual.charSpan bohrEvalCharHom.range) fun χ₁ χ₂ hne ↦ by
      obtain ⟨t, ht⟩ := bohrEvalChar_separatesPoints χ₁ χ₂ hne
      exact ⟨_, ⟨PontryaginDual.toContinuousMapℂ (bohrEvalChar t),
        PontryaginDual.mem_charSpan_of_mem ⟨Multiplicative.ofAdd t, rfl⟩, rfl⟩,
        Circle.coe_injective.ne ht⟩

/-- Every continuous character of `BohrReal` is an evaluation character `bohrEvalChar t`. -/
theorem bohrEvalChar_surjective : Function.Surjective bohrEvalChar := by
  have htop : bohrEvalCharHom.range = ⊤ := by
    refine PontryaginDual.subgroup_eq_top_of_separatesPoints bohrEvalCharHom.range
      fun χ₁ χ₂ hne ↦ ?_
    obtain ⟨t, ht⟩ := bohrEvalChar_separatesPoints χ₁ χ₂ hne
    exact ⟨bohrEvalChar t, ⟨Multiplicative.ofAdd t, rfl⟩, ht⟩
  intro γ
  have hmem : γ ∈ bohrEvalCharHom.range := by rw [htop]; trivial
  obtain ⟨t, rfl⟩ := hmem
  exact ⟨t.toAdd, rfl⟩

/-- Canonical group isomorphism `Multiplicative ℝ ≃* PontryaginDual BohrReal` given by
evaluation characters. -/
def bohrEvalCharEquiv : Multiplicative ℝ ≃* PontryaginDual BohrReal :=
  MulEquiv.ofBijective bohrEvalCharHom
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (bohrEvalChar_injective h),
      fun γ ↦ let ⟨t, ht⟩ := bohrEvalChar_surjective γ; ⟨Multiplicative.ofAdd t, ht⟩⟩

@[simp, grind =]
theorem bohrEvalCharEquiv_apply (t : Multiplicative ℝ) :
    bohrEvalCharEquiv t = bohrEvalChar t.toAdd :=
  rfl

/-- **Density of `ℝ` inside its Bohr compactification.** The image of `realToBohr : ℝ → BohrReal`
is dense in `BohrReal`. -/
theorem denseRange_realToBohr : DenseRange realToBohr := by
  let K : Subgroup BohrReal := realToBohrHom.range.topologicalClosure
  have : IsClosed (K : Set BohrReal) := realToBohrHom.range.isClosed_topologicalClosure
  have hK_top : K = ⊤ := by
    by_contra hne
    have hex : ∃ χ : BohrReal, χ ∉ K := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun χ _ ↦ hall χ)
    obtain ⟨χ, hχ⟩ := hex
    have : T2Space (BohrReal ⧸ K) := inferInstance
    have hq_ne : (χ : BohrReal ⧸ K) ≠ 1 := fun h1 ↦ hχ ((QuotientGroup.eq_one_iff χ).mp h1)
    obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_character_apply_ne hq_ne
    let γ : PontryaginDual BohrReal :=
      { toFun g := ψ (g : BohrReal ⧸ K)
        map_one' := by simp
        map_mul' _ _ := by simp
        continuous_toFun := (map_continuous ψ).comp QuotientGroup.continuous_mk }
    obtain ⟨t, ht⟩ := bohrEvalChar_surjective γ
    have hvan : ∀ x : ℝ, Real.fourierChar (x * t) = 1 := fun x ↦ by
      have hxK : realToBohr x ∈ K :=
        Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd x, rfl⟩
      have hq1 : ((realToBohr x : BohrReal) : BohrReal ⧸ K) = 1 :=
        (QuotientGroup.eq_one_iff (realToBohr x)).mpr hxK
      calc
        Real.fourierChar (x * t) = bohrEvalChar t (realToBohr x) := rfl
        _ = γ (realToBohr x) := by rw [ht]
        _ = ψ ((realToBohr x : BohrReal) : BohrReal ⧸ K) := rfl
        _ = 1 := by rw [hq1, map_one]
    have hγ1 : γ = 1 := by
      rw [← ht, eq_zero_of_forall_fourierChar_mul_eq_one hvan, bohrEvalChar_zero]
    have hψχ : ψ (χ : BohrReal ⧸ K) = 1 := by change γ χ = 1; rw [hγ1, PontryaginDual.one_apply]
    exact hψ (by rw [hψχ, map_one])
  rw [DenseRange, dense_iff_closure_eq]
  have hrange : Set.range realToBohr = (realToBohrHom.range : Set BohrReal) := by
    ext χ
    simp only [Set.mem_range, SetLike.mem_coe, MonoidHom.mem_range, realToBohrHom_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.ofAdd x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x.toAdd, hx⟩⟩
  rw [hrange]
  exact congrArg (fun S : Subgroup BohrReal ↦ (S : Set BohrReal)) hK_top

/-! ### Trigonometric polynomials and the Eberlein–Hahn–Banach criterion -/

/-- The `ℂ`-linear map sending a finitely supported coefficient function `a : ℝ →₀ ℂ` to the
trigonometric polynomial `χ ↦ ∑ t ∈ a.support, a t * (χ (-t) : ℂ)` on `BohrReal`. -/
def trigPolyBohrLM : (ℝ →₀ ℂ) →ₗ[ℂ] C(BohrReal, ℂ) :=
  Finsupp.linearCombination ℂ fun t : ℝ ↦ PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹

/-- The trigonometric polynomial on `BohrReal` associated with `a : ℝ →₀ ℂ`, given by
`trigPolyBohr a χ = ∑ t ∈ a.support, a t * (χ (-t) : ℂ)`. -/
def trigPolyBohr (a : ℝ →₀ ℂ) : C(BohrReal, ℂ) :=
  trigPolyBohrLM a

/-- Definitional unfolding of `trigPolyBohr`. -/
theorem trigPolyBohr_def (a : ℝ →₀ ℂ) :
    trigPolyBohr a =
      Finsupp.linearCombination ℂ
        (fun t : ℝ ↦ PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹) a :=
  rfl

@[simp, grind =]
theorem trigPolyBohr_apply (a : ℝ →₀ ℂ) (χ : BohrReal) :
    trigPolyBohr a χ = ∑ t ∈ a.support, a t * (χ (-t) : ℂ) := by
  change (Finsupp.linearCombination ℂ
    (fun t : ℝ ↦ PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹) a) χ = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, FunLike.coe_sum]
  simp only [Finset.sum_apply, smul_apply, smul_eq_mul,
    PontryaginDual.toContinuousMapℂ_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by congr 2; exact (χ.map_neg t).symm

@[simp]
theorem trigPolyBohr_single (t : ℝ) (c : ℂ) :
    trigPolyBohr (Finsupp.single t c) = c • PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹ := by
  simp [trigPolyBohr, trigPolyBohrLM]

theorem trigPolyBohr_apply_realToBohr (a : ℝ →₀ ℂ) (x : ℝ) :
    trigPolyBohr a (realToBohr x) = ∑ t ∈ a.support, a t * (Real.fourierChar (-(x * t)) : ℂ) := by
  simp only [trigPolyBohr_apply, realToBohr_apply, mul_neg]

/-- Evaluation of any `μ : StrongDual ℂ C(BohrReal, ℂ)` on `trigPolyBohr a` is the weighted sum
of its Fourier–Stieltjes coefficients. -/
theorem strongDual_trigPolyBohr (μ : StrongDual ℂ C(BohrReal, ℂ)) (a : ℝ →₀ ℂ) :
    μ (trigPolyBohr a) =
      ∑ t ∈ a.support, a t * MeasureTheory.fourierStieltjes μ (bohrEvalChar t) := by
  change μ (Finsupp.linearCombination ℂ
    (fun t : ℝ ↦ PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹) a) = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [map_smul, smul_eq_mul, MeasureTheory.fourierStieltjes_apply]

/-- The uniform norm of a continuous function on `BohrReal` equals the supremum of its values
along the dense embedded real line `realToBohr`. -/
theorem norm_eq_iSup_realToBohr (f : C(BohrReal, ℂ)) :
    ‖f‖ = ⨆ x : ℝ, ‖f (realToBohr x)‖ := by
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖f (realToBohr x)‖) :=
    ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm (realToBohr x)⟩
  apply le_antisymm
  · set C : ℝ := ⨆ x : ℝ, ‖f (realToBohr x)‖
    have hC0 : 0 ≤ C := le_trans (norm_nonneg (f (realToBohr 0))) (le_ciSup hbdd 0)
    rw [ContinuousMap.norm_le f hC0]
    intro χ
    exact denseRange_realToBohr.induction_on χ (isClosed_le f.continuous.norm continuous_const)
      fun x ↦ le_ciSup hbdd x
  · exact ciSup_le fun x ↦ f.norm_coe_le_norm (realToBohr x)

/-- The uniform norm of `trigPolyBohr a` on `BohrReal` equals the real-line supremum
`⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖`. -/
theorem norm_trigPolyBohr_eq_iSup_real (a : ℝ →₀ ℂ) :
    ‖trigPolyBohr a‖ =
      ⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖ := by
  rw [norm_eq_iSup_realToBohr]
  simp_rw [trigPolyBohr_apply_realToBohr]
  have hcomp := Equiv.iSup_comp
    (g := fun x : ℝ ↦ ‖∑ t ∈ a.support, a t * (Real.fourierChar (-(x * t)) : ℂ)‖) (Equiv.neg ℝ)
  simpa only [Equiv.neg_apply, neg_mul, neg_neg] using hcomp.symm

/-- **Uniqueness of Fourier–Stieltjes transforms on `BohrReal`.** A continuous linear functional on
`C(BohrReal, ℂ)` is uniquely determined by its values on all evaluation characters. -/
theorem strongDual_ext_fourierStieltjes {μ₁ μ₂ : StrongDual ℂ C(BohrReal, ℂ)}
    (h : ∀ t : ℝ, MeasureTheory.fourierStieltjes μ₁ (bohrEvalChar t) =
      MeasureTheory.fourierStieltjes μ₂ (bohrEvalChar t)) :
    μ₁ = μ₂ := by
  refine MeasureTheory.eq_of_fourierStieltjes_eq fun γ ↦ ?_
  obtain ⟨t, rfl⟩ := bohrEvalChar_surjective γ
  exact h t

/-- **Hahn–Banach / Eberlein Fourier–Stieltjes extension theorem on `BohrReal`.** If `F : ℝ → ℂ`
satisfies `‖∑ t ∈ a.support, a t * F t‖ ≤ M * ‖trigPolyBohr a‖` for every `a : ℝ →₀ ℂ` with
`0 ≤ M`, then `F` is the Fourier–Stieltjes transform of a `μ : StrongDual ℂ C(BohrReal, ℂ)` with
`‖μ‖ ≤ M`. -/
theorem exists_strongDual_fourierStieltjes_eq_of_bound {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a : ℝ →₀ ℂ, ‖∑ t ∈ a.support, a t * F t‖ ≤ M * ‖trigPolyBohr a‖) :
    ∃ μ : StrongDual ℂ C(BohrReal, ℂ),
      ‖μ‖ ≤ M ∧ ∀ t : ℝ, MeasureTheory.fourierStieltjes μ (bohrEvalChar t) = F t := by
  let φ : (ℝ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ F
  have hφ : ∀ a : ℝ →₀ ℂ, φ a = ∑ t ∈ a.support, a t * F t := fun a ↦ by
    simp [φ, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  have hker : LinearMap.ker trigPolyBohrLM ≤ LinearMap.ker φ := fun a ha ↦ by
    rw [LinearMap.mem_ker] at ha ⊢
    have h0 := hbound a
    rw [← hφ a] at h0
    change ‖φ a‖ ≤ M * ‖trigPolyBohrLM a‖ at h0
    rw [ha, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  let L₀ : LinearMap.range trigPolyBohrLM →ₗ[ℂ] ℂ :=
    ((LinearMap.ker trigPolyBohrLM).liftQ φ hker).comp
      trigPolyBohrLM.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ a : ℝ →₀ ℂ, L₀ ⟨trigPolyBohr a, ⟨a, rfl⟩⟩ = φ a := fun a ↦ by
    change ((LinearMap.ker trigPolyBohrLM).liftQ φ hker)
      (trigPolyBohrLM.quotKerEquivRange.symm ⟨trigPolyBohrLM a, ⟨a, rfl⟩⟩) = φ a
    have hq : trigPolyBohrLM.quotKerEquivRange.symm ⟨trigPolyBohrLM a, ⟨a, rfl⟩⟩ =
        Submodule.Quotient.mk a := by
      apply trigPolyBohrLM.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hq, Submodule.liftQ_apply]
  let L : StrongDual ℂ (LinearMap.range trigPolyBohrLM) :=
    L₀.mkContinuous M fun p ↦ by
      rcases p with ⟨f, ⟨a, rfl⟩⟩
      change ‖L₀ ⟨trigPolyBohr a, ⟨a, rfl⟩⟩‖ ≤ M * ‖trigPolyBohr a‖
      rw [hL₀ a, hφ a]
      exact hbound a
  obtain ⟨μ, hμ_ext, hμ_norm⟩ := exists_extension_norm_eq (LinearMap.range trigPolyBohrLM) L
  refine ⟨μ, hμ_norm ▸ LinearMap.mkContinuous_norm_le L₀ hM _, fun t ↦ ?_⟩
  have hmem : PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹ ∈
      LinearMap.range trigPolyBohrLM := ⟨Finsupp.single t 1, by simp [trigPolyBohrLM]⟩
  have heval := hμ_ext ⟨PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹, hmem⟩
  have hsingle : (⟨PontryaginDual.toContinuousMapℂ (bohrEvalChar t)⁻¹, hmem⟩ :
      LinearMap.range trigPolyBohrLM) =
      ⟨trigPolyBohr (Finsupp.single t 1), ⟨Finsupp.single t 1, rfl⟩⟩ := by ext; simp
  rw [MeasureTheory.fourierStieltjes_apply, heval, hsingle]
  change L₀ ⟨trigPolyBohr (Finsupp.single t 1), ⟨Finsupp.single t 1, rfl⟩⟩ = F t
  rw [hL₀, hφ]; simp

/-- **Eberlein's criterion on `BohrReal`.** For `F : ℝ → ℂ` and `0 ≤ M`, `F` is the
Fourier–Stieltjes transform of a `μ : StrongDual ℂ C(BohrReal, ℂ)` with `‖μ‖ ≤ M` if and only if
`‖∑ t ∈ a.support, a t * F t‖ ≤ M * ‖trigPolyBohr a‖` for every `a : ℝ →₀ ℂ`. -/
theorem exists_strongDual_fourierStieltjes_eq_iff {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) :
    (∃ μ : StrongDual ℂ C(BohrReal, ℂ),
        ‖μ‖ ≤ M ∧ ∀ t : ℝ, MeasureTheory.fourierStieltjes μ (bohrEvalChar t) = F t) ↔
      ∀ a : ℝ →₀ ℂ, ‖∑ t ∈ a.support, a t * F t‖ ≤ M * ‖trigPolyBohr a‖ := by
  constructor
  · rintro ⟨μ, hμ, hF⟩ a
    have hsum : ∑ t ∈ a.support, a t * F t = μ (trigPolyBohr a) := by
      rw [strongDual_trigPolyBohr]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hF t]
    rw [hsum]
    exact (μ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hμ (norm_nonneg _))
  · exact exists_strongDual_fourierStieltjes_eq_of_bound hM

/-- **Real-line Eberlein criterion.** For `F : ℝ → ℂ` and `0 ≤ M`, `F` is the Fourier–Stieltjes
transform of a `μ : StrongDual ℂ C(BohrReal, ℂ)` with `‖μ‖ ≤ M` if and only if every finite
trigonometric polynomial bound holds along the real line `ℝ`. -/
theorem exists_strongDual_fourierStieltjes_eq_iff_iSup_real {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) :
    (∃ μ : StrongDual ℂ C(BohrReal, ℂ),
        ‖μ‖ ≤ M ∧ ∀ t : ℝ, MeasureTheory.fourierStieltjes μ (bohrEvalChar t) = F t) ↔
      ∀ a : ℝ →₀ ℂ,
        ‖∑ t ∈ a.support, a t * F t‖ ≤
          M * ⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖ := by
  rw [exists_strongDual_fourierStieltjes_eq_iff hM]
  simp_rw [norm_trigPolyBohr_eq_iSup_real]

/-! ### Nontriviality, positive, and negative witnesses -/

/-- `BohrReal` is nontrivial: `realToBohr 0 ≠ realToBohr 1`. -/
instance instNontrivial : Nontrivial BohrReal :=
  ⟨⟨realToBohr 0, realToBohr 1, fun h ↦ zero_ne_one (realToBohr_injective h)⟩⟩

/-- Positive witness: the constant function `1` is the Fourier–Stieltjes transform of the Dirac
evaluation functional at `1 : BohrReal`, with operator norm `1`. -/
theorem exists_strongDual_fourierStieltjes_const_one :
    ∃ μ : StrongDual ℂ C(BohrReal, ℂ),
      ‖μ‖ = 1 ∧ ∀ t : ℝ, MeasureTheory.fourierStieltjes μ (bohrEvalChar t) = 1 := by
  refine ⟨ContinuousMap.evalCLM ℂ (1 : BohrReal), ?_, fun t ↦ ?_⟩
  · apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [one_mul]; exact f.norm_coe_le_norm 1
    · simpa using (ContinuousMap.evalCLM ℂ (1 : BohrReal)).le_opNorm (1 : C(BohrReal, ℂ))
  · rw [MeasureTheory.fourierStieltjes_apply]; simp

/-- Positive witness: the indicator of `{0}` on `ℝ` is the Fourier–Stieltjes transform of normalized
Haar measure `TauCeti.haarProb BohrReal`, with operator norm at most `1`. -/
theorem exists_strongDual_fourierStieltjes_indicator_zero :
    ∃ μ : StrongDual ℂ C(BohrReal, ℂ),
      ‖μ‖ ≤ 1 ∧ MeasureTheory.fourierStieltjes μ (bohrEvalChar 0) = 1 ∧
        ∀ t : ℝ, t ≠ 0 → MeasureTheory.fourierStieltjes μ (bohrEvalChar t) = 0 := by
  let m := TauCeti.haarProb BohrReal
  have hint : ∀ f : C(BohrReal, ℂ), Integrable f m := fun f ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let μ₀ : C(BohrReal, ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := ∫ χ, f χ ∂m
      map_add' f g := integral_add (hint f) (hint g)
      map_smul' c f := by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  let μ : StrongDual ℂ C(BohrReal, ℂ) := μ₀.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    calc
      ‖μ₀ f‖ ≤ ∫ χ, ‖f χ‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ _χ, ‖f‖ ∂m := integral_mono (hint f).norm (integrable_const _)
            (fun χ ↦ f.norm_coe_le_norm χ)
      _ = ‖f‖ := by simp [m]
  refine ⟨μ, LinearMap.mkContinuous_norm_le μ₀ zero_le_one _, ?_, fun t ht ↦ ?_⟩
  · rw [MeasureTheory.fourierStieltjes_apply]
    change ∫ χ, ((bohrEvalChar 0)⁻¹ χ : ℂ) ∂m = 1; simp [m]
  · rw [MeasureTheory.fourierStieltjes_apply]
    change ∫ χ, ((bohrEvalChar t)⁻¹ χ : ℂ) ∂m = 0
    have hne : (bohrEvalChar t)⁻¹ ≠ 1 := fun h1 ↦ ht <| by
      rw [inv_eq_one, ← bohrEvalChar_zero] at h1; exact bohrEvalChar_injective h1
    rw [PontryaginDual.integral_haarProb_eq_ite]; simp [hne]

/-- Negative witness: the unbounded function `t ↦ (t : ℂ)` is not the Fourier–Stieltjes transform
of any continuous linear functional on `C(BohrReal, ℂ)` (and violates the Eberlein bound for every
`M ≥ 0`). -/
theorem not_exists_strongDual_fourierStieltjes_coe_real :
    ¬ ∃ μ : StrongDual ℂ C(BohrReal, ℂ),
      ∀ t : ℝ, MeasureTheory.fourierStieltjes μ (bohrEvalChar t) = (t : ℂ) := by
  rintro ⟨μ, hμ⟩
  have hle := MeasureTheory.norm_fourierStieltjes_le μ (bohrEvalChar (‖μ‖ + 1))
  rw [hμ (‖μ‖ + 1), Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  linarith

/-! ### Bohr + Cohen coset-ring corollaries -/

private lemma preimage_bohrEvalChar_mem_addCosetRing
    {S : Set (PontryaginDual BohrReal)} (hS : S ∈ Subgroup.cosetRing (PontryaginDual BohrReal)) :
    bohrEvalChar ⁻¹' S ∈ AddSubgroup.cosetRing ℝ := by
  refine Subgroup.cosetRing_induction
    (P := fun U ↦ bohrEvalChar ⁻¹' U ∈ AddSubgroup.cosetRing ℝ)
    (fun a H ↦ ?_) AddSubgroup.empty_mem_cosetRing (fun _ ih ↦ AddSubgroup.compl_mem_cosetRing ih)
    (fun _ _ ih₁ ih₂ ↦ AddSubgroup.inter_mem_cosetRing ih₁ ih₂) hS
  by_cases hne : (bohrEvalChar ⁻¹' (a • (H : Set (PontryaginDual BohrReal)))).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let K : AddSubgroup ℝ :=
      { carrier := {t : ℝ | bohrEvalChar t ∈ H}
        add_mem' hx hy := by
          change bohrEvalChar (_ + _) ∈ H; rw [bohrEvalChar_add]; exact H.mul_mem hx hy
        zero_mem' := by change bohrEvalChar 0 ∈ H; rw [bohrEvalChar_zero]; exact H.one_mem
        neg_mem' hx := by
          change bohrEvalChar (-_) ∈ H; rw [bohrEvalChar_neg]; exact H.inv_mem hx }
    have heq : bohrEvalChar ⁻¹' (a • (H : Set (PontryaginDual BohrReal))) = t₀ +ᵥ (K : Set ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe, K] at ht₀ ⊢
      change a⁻¹ * bohrEvalChar t ∈ H ↔ bohrEvalChar (-t₀ + t) ∈ H
      rw [bohrEvalChar_add, bohrEvalChar_neg]
      exact ⟨fun ht ↦ by simpa [mul_assoc] using H.mul_mem (H.inv_mem ht₀) ht,
        fun ht ↦ by simpa [mul_assoc] using H.mul_mem ht₀ ht⟩
    rw [heq]
    exact AddSubgroup.coset_mem_cosetRing t₀ K
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact AddSubgroup.empty_mem_cosetRing

/-- **Bohr + Cohen coset-ring theorem (Fourier–Stieltjes indicator form).** If `T : Set ℝ` is the
indicator set of a Fourier–Stieltjes transform `μ : StrongDual ℂ C(BohrReal, ℂ)` evaluated along
`bohrEvalChar`, then `T` belongs to `AddSubgroup.cosetRing ℝ`. -/
theorem mem_addCosetRing_of_fourierStieltjes_indicator
    {T : Set ℝ} {μ : StrongDual ℂ C(BohrReal, ℂ)}
    (hμ : ∀ t : ℝ, MeasureTheory.fourierStieltjes μ (bohrEvalChar t) =
      by classical exact if t ∈ T then (1 : ℂ) else 0) :
    T ∈ AddSubgroup.cosetRing ℝ := by
  classical
  have hμ_idem : MeasureTheory.IsIdempotentMeasure μ := fun γ ↦ by
    obtain ⟨t, rfl⟩ := bohrEvalChar_surjective γ; rw [hμ t]; split_ifs <;> simp
  have hS : {γ : PontryaginDual BohrReal | MeasureTheory.fourierStieltjes μ γ = 1} ∈
      Subgroup.cosetRing (PontryaginDual BohrReal) :=
    MeasureTheory.mem_cosetRing_of_isIdempotentMeasure hμ_idem
  have hT_eq : bohrEvalChar ⁻¹'
      {γ : PontryaginDual BohrReal | MeasureTheory.fourierStieltjes μ γ = 1} = T := by
    ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hμ t]; split_ifs with h <;> simp [h]
  exact hT_eq ▸ preimage_bohrEvalChar_mem_addCosetRing hS

/-- **Bohr + Cohen coset-ring theorem (real-line Eberlein bound form).** If `T : Set ℝ` and
`0 ≤ M` satisfy the uniform real-line trigonometric polynomial bound
`‖∑ t ∈ a.support, if t ∈ T then a t else 0‖ ≤`
`M * ⨆ x, ‖∑ t ∈ a.support, a t * Real.fourierChar (x * t)‖`
for all `a : ℝ →₀ ℂ`, then `T` belongs to `AddSubgroup.cosetRing ℝ`. -/
theorem mem_addCosetRing_of_iSup_real_bound
    {T : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a : ℝ →₀ ℂ,
      ‖((by classical exact ∑ t ∈ a.support, if t ∈ T then a t else 0) : ℂ)‖ ≤
        M * ⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖) :
    T ∈ AddSubgroup.cosetRing ℝ := by
  classical
  let F : ℝ → ℂ := fun t ↦ if t ∈ T then (1 : ℂ) else 0
  have hbound' : ∀ a : ℝ →₀ ℂ,
      ‖∑ t ∈ a.support, a t * F t‖ ≤
        M * ⨆ x : ℝ, ‖∑ t ∈ a.support, a t * (Real.fourierChar (x * t) : ℂ)‖ := fun a ↦ by
    have hsum : ∑ t ∈ a.support, a t * F t = ∑ t ∈ a.support, (if t ∈ T then a t else 0) :=
      Finset.sum_congr rfl fun t _ ↦ by dsimp only [F]; split_ifs <;> simp
    rw [hsum]
    exact hbound a
  obtain ⟨μ, -, hμ⟩ := (exists_strongDual_fourierStieltjes_eq_iff_iSup_real hM).mpr hbound'
  exact mem_addCosetRing_of_fourierStieltjes_indicator hμ

end BohrReal
