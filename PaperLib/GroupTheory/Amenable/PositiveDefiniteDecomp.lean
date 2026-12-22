/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.GroupTheory.Amenable.MeanConvolution
public import PaperLib.Topology.Algebra.Group.BohrCompactification
public import TauCeti.Analysis.PositiveDefinite.PontryaginMeasure

import TauCeti.Analysis.Bochner.DiscreteGroup
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Null Functions, Discrete Wiener Lemma, and Positive-Definite Decomposition

On a topological group `G`, a function `f : TauCeti.ComplexUCB G` is **mean-null**
(`TopologicalGroup.IsMeanNull f`) if every left-invariant mean on `G` annihilates its pointwise
modulus `TauCeti.ComplexUCB.normUCB f`. By the Cauchy–Schwarz inequality `(μ h) ^ 2 ≤ μ (h ^ 2)`,
mean-nullness is equivalent to `μ (normUCB f ^ 2) = 0` for every left-invariant mean `μ`, forms a
translation-invariant (and, on discrete abelian groups, inversion-invariant) ideal inside
`ComplexUCB G`, and annihilates complex mean convolution from either side.

For an arbitrary (not necessarily countable) discrete abelian group `G` and a finite inner regular
Borel measure `σ` on the compact dual `PontryaginDual (Multiplicative G)` with no point masses
(`NullSingletonClass σ.toMeasure`), **Discrete Wiener's Lemma**
(`TopologicalGroup.isMeanNull_pontryaginMeasureTransform_of_nullSingletonClass`) proves that the
Fourier–Stieltjes transform `σ.pontryaginMeasureTransform` is mean-null via uniform Cesàro box
averages and compactness of the dual group.

Combining Bochner's theorem (`isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq`)
with the atomic/diffuse decomposition (`MeasureTheory.Measure.atomicPart_add_diffusePart`) yields
the **Bochner–Wiener Decomposition**
(`TopologicalGroup.exists_bohrContinuous_add_isMeanNull_of_isPositiveDefiniteSub`): every
positive-definite `φ : G → ℂ` splits as `η ∘ AddBohrCompactification.of G` for
`η : C(AddBohrCompactification G, ℂ)` with absolutely summable nonnegative real Haar Fourier
coefficients plus a mean-null remainder `ψ : ComplexUCB (Multiplicative G)`. Finally, we prove
that the mean autocorrelation `UCB.meanConv μ (UCB.addIndicator B) (UCB.addIndicator (-B))` is
positive definite for every subset `B : Set G` and left-invariant mean `μ`, and give concrete
`[Nontrivial]` witnesses on `ℤ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `TauCeti.ComplexUCB.normUCB`: pointwise modulus `x ↦ ‖f x‖` in `TauCeti.UCB G`.
- `TauCeti.ComplexUCB.ofBounded`: constructor for bounded complex functions on discrete groups.
- `TauCeti.UCB.indicator`, `TauCeti.UCB.addIndicator`: indicator functions of subsets of discrete
  multiplicative and additive groups.
- `TopologicalGroup.IsMeanNull`: the predicate that every left-invariant mean annihilates
  `ComplexUCB.normUCB f`.
- `TopologicalGroup.pontryaginTransformUCB`: Fourier–Stieltjes transform of a finite Borel measure
  on `PontryaginDual (Multiplicative G)` viewed in `ComplexUCB (Multiplicative G)`.

## Main results

- `TauCeti.Mean.sq_apply_le_apply_sq`, `TauCeti.Mean.norm_toComplexMean_le_apply_normUCB`:
  Cauchy–Schwarz inequality and complex triangle inequality for means.
- `TopologicalGroup.IsMeanNull.of_sq_zero`, `TopologicalGroup.isMeanNull_iff_forall_sq_eq_zero`,
  `TopologicalGroup.IsMeanNull.apply_toComplexMean_eq_zero`,
  `TopologicalGroup.IsMeanNull.meanConv_eq_zero`,
  `TopologicalGroup.isMeanNull_indicator_singleton_of_infinite`: ideal, `L²`, singleton, and
  mean-convolution annihilation properties of mean-null functions.
- `TopologicalGroup.apply_normUCB_pontryaginTransformUCB_sq_eq_zero_of_nullSingletonClass`,
  `TopologicalGroup.isMeanNull_pontryaginMeasureTransform_of_nullSingletonClass`:
  Discrete Wiener's Lemma on arbitrary discrete abelian groups.
- `TopologicalGroup.exists_bohrContinuous_add_isMeanNull_of_isPositiveDefiniteSub`:
  Bochner–Wiener Decomposition into a Bohr-continuous part with nonnegative summable Haar Fourier
  spectrum and a mean-null remainder.
- `TopologicalGroup.isPositiveDefiniteSub_meanCorr_self`,
  `TopologicalGroup.isPositiveDefiniteSub_meanConv_invComp`,
  `TopologicalGroup.isPositiveDefiniteSub_meanConv_indicator_neg`: positive definiteness of mean
  autocorrelations and indicator convolutions.
- `TopologicalGroup.isMeanNull_addIndicator_singleton_zero_int`,
  `TopologicalGroup.not_isMeanNull_one_int`,
  `TopologicalGroup.isPositiveDefiniteSub_one_and_bohrDecomp_int`,
  `TopologicalGroup.isPositiveDefiniteSub_diracZero_and_nullDecomp_int`,
  `TopologicalGroup.not_isMeanNull_pontryaginTransformUCB_dirac_int`: concrete `[Nontrivial]`
  witnesses and sharpness examples on `ℤ`.

## References

- W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons, New York, 1990,
  doi:10.1002/9781118165621.
- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 115, Springer-Verlag, New York, 1979,
  doi:10.1007/978-1-4419-8638-2.
- A. L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs 29, American Mathematical
  Society, 1988, doi:10.1090/surv/029.
* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).

## Tags

amenable group, mean-null function, Wiener lemma, Bochner theorem, Bohr compactification,
positive definite function, mean autocorrelation
-/

public section
noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ComplexOrder Pointwise

/-! ### Pointwise norm, discrete constructors, indicators, and mean Cauchy–Schwarz -/

namespace TauCeti.ComplexUCB

section NormUCB

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The pointwise modulus `x ↦ ‖f x‖` of `f : ComplexUCB G`, as a nonnegative element of `UCB G`. -/
def normUCB (f : ComplexUCB G) : UCB G :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ‖(f : G →ᵇ ℂ) x‖)
      (continuous_norm.comp (f : G →ᵇ ℂ).continuous) ‖f‖ fun x ↦ by
        simpa using (f : G →ᵇ ℂ).norm_coe_le_norm x,
    mem_ucb_iff.2 fun ε hε ↦ (mem_complexUCB_iff.1 f.property ε hε).mono fun u hu x ↦
      (abs_norm_sub_norm_le _ _).trans_lt (hu x)⟩

/-- Definitional characterization of `ComplexUCB.normUCB`. -/
theorem normUCB_def (f : ComplexUCB G) :
    (normUCB f : G →ᵇ ℝ) =
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ‖(f : G →ᵇ ℂ) x‖)
        (continuous_norm.comp (f : G →ᵇ ℂ).continuous) ‖f‖ fun x ↦ by
          simpa using (f : G →ᵇ ℂ).norm_coe_le_norm x := by
  rfl

@[simp, grind =] theorem normUCB_apply (f : ComplexUCB G) (x : G) :
    (normUCB f : G →ᵇ ℝ) x = ‖(f : G →ᵇ ℂ) x‖ := by
  rfl

/-- `ComplexUCB.normUCB f` is pointwise nonnegative. -/
theorem normUCB_nonneg (f : ComplexUCB G) : 0 ≤ normUCB f :=
  UCB.le_def.2 fun _ ↦ by simp

@[simp] theorem normUCB_zero : normUCB (0 : ComplexUCB G) = 0 :=
  UCB.ext fun _ ↦ by simp

@[simp] theorem normUCB_one : normUCB (1 : ComplexUCB G) = 1 :=
  UCB.ext fun _ ↦ by simp

@[simp] theorem normUCB_smul (c : ℂ) (f : ComplexUCB G) :
    normUCB (c • f) = ‖c‖ • normUCB f :=
  UCB.ext fun _ ↦ by simp

@[simp] theorem normUCB_neg (f : ComplexUCB G) : normUCB (-f) = normUCB f :=
  UCB.ext fun _ ↦ by simp

/-- Pointwise triangle inequality for `ComplexUCB.normUCB`. -/
theorem normUCB_add_le (f g : ComplexUCB G) : normUCB (f + g) ≤ normUCB f + normUCB g :=
  UCB.le_def.2 fun x ↦ by simpa using norm_add_le ((f : G →ᵇ ℂ) x) ((g : G →ᵇ ℂ) x)

@[simp] theorem normUCB_mul (f g : ComplexUCB G) : normUCB (f * g) = normUCB f * normUCB g :=
  UCB.ext fun _ ↦ by simp

@[simp] theorem normUCB_leftTranslation (g : G) (f : ComplexUCB G) :
    normUCB (leftTranslation g f) = UCB.leftTranslation g (normUCB f) :=
  UCB.ext fun _ ↦ by simp

/-- The real part is bounded above by the pointwise modulus. -/
theorem re_le_normUCB (f : ComplexUCB G) : re f ≤ normUCB f :=
  UCB.le_def.2 fun x ↦ by simpa using Complex.re_le_norm ((f : G →ᵇ ℂ) x)

/-- The imaginary part is bounded above by the pointwise modulus. -/
theorem im_le_normUCB (f : ComplexUCB G) : im f ≤ normUCB f :=
  UCB.le_def.2 fun x ↦ by simpa using Complex.im_le_norm ((f : G →ᵇ ℂ) x)

/-- The pointwise modulus of `ofReal f` equals `|f|` for every `f : UCB G`. -/
theorem normUCB_ofReal_apply (f : UCB G) (x : G) :
    (normUCB (ofReal f) : G →ᵇ ℝ) x = |(f : G →ᵇ ℝ) x| := by
  simp [Real.norm_eq_abs]

/-- `ComplexUCB.normUCB` preserves the supremum norm. -/
theorem norm_normUCB (f : ComplexUCB G) : ‖normUCB f‖ = ‖f‖ :=
  le_antisymm
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ by
      simpa using (f : G →ᵇ ℂ).norm_coe_le_norm x)
    ((BoundedContinuousFunction.norm_le (norm_nonneg (normUCB f))).2 fun x ↦ by
      simpa using (normUCB f : G →ᵇ ℝ).norm_coe_le_norm x)

end NormUCB

section DiscreteComplexUCB

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Construct an element of `ComplexUCB G` on a discrete group `G` from a bounded `f : G → ℂ`. -/
def ofBounded (f : G → ℂ) (C : ℝ) (hC : ∀ x : G, ‖f x‖ ≤ C) : ComplexUCB G :=
  ofReal (UCB.ofBounded (fun x ↦ (f x).re) C fun x ↦ by
      simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f x)).trans (hC x)) +
    I • ofReal (UCB.ofBounded (fun x ↦ (f x).im) C fun x ↦ by
      simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (f x)).trans (hC x))

/-- Definitional unfolding of `ComplexUCB.ofBounded`. -/
theorem ofBounded_def (f : G → ℂ) (C : ℝ) (hC : ∀ x : G, ‖f x‖ ≤ C) :
    ofBounded f C hC =
      ofReal (UCB.ofBounded (fun x ↦ (f x).re) C fun x ↦ by
          simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f x)).trans (hC x)) +
        I • ofReal (UCB.ofBounded (fun x ↦ (f x).im) C fun x ↦ by
          simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (f x)).trans (hC x)) := by
  rfl

@[simp, grind =] theorem ofBounded_apply (f : G → ℂ) (C : ℝ) (hC : ∀ x : G, ‖f x‖ ≤ C) (x : G) :
    (ofBounded f C hC : G →ᵇ ℂ) x = f x :=
  Complex.ext (by simp [ofBounded_def]) (by simp [ofBounded_def])

/-- The supremum norm of `ComplexUCB.ofBounded f C hC` is at most `C` when `0 ≤ C`. -/
theorem norm_ofBounded_le (f : G → ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x : G, ‖f x‖ ≤ C) :
    ‖ofBounded f C hC‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC0).2 fun x ↦ by simpa using hC x

@[simp] theorem normUCB_invComp (f : ComplexUCB G) :
    normUCB (invComp f) = UCB.invComp (normUCB f) :=
  UCB.ext fun _ ↦ by simp

end DiscreteComplexUCB

end TauCeti.ComplexUCB

namespace TauCeti.UCB

section DiscreteIndicator

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The indicator function `1_A` of a subset `A : Set G` on a discrete group `G`, in `UCB G`. -/
def indicator (A : Set G) : UCB G :=
  (discreteAlgEquiv G).symm (BoundedContinuousFunction.indicator A (isClopen_discrete A))

/-- Definitional unfolding of `UCB.indicator`. -/
theorem indicator_def (A : Set G) :
    indicator A =
      (discreteAlgEquiv G).symm (BoundedContinuousFunction.indicator A (isClopen_discrete A)) := by
  rfl

@[simp, grind =] theorem indicator_apply (A : Set G) (x : G) :
    (indicator A : G →ᵇ ℝ) x = A.indicator 1 x := by
  simp [indicator_def]

/-- `UCB.indicator A` is pointwise nonnegative. -/
theorem indicator_nonneg (A : Set G) : 0 ≤ indicator A :=
  le_def.2 fun x ↦ by
    change 0 ≤ (indicator A : G →ᵇ ℝ) x
    rw [indicator_apply]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- `UCB.indicator A` is pointwise bounded above by `1`. -/
theorem indicator_le_one (A : Set G) : indicator A ≤ 1 :=
  le_def.2 fun x ↦ by
    change (indicator A : G →ᵇ ℝ) x ≤ 1
    rw [indicator_apply]
    by_cases hx : x ∈ A <;> simp [hx]

@[simp] theorem invComp_indicator (A : Set G) : invComp (indicator A) = indicator A⁻¹ :=
  ext fun x ↦ by
    rw [invComp_apply, indicator_apply, indicator_apply]
    by_cases hx : x⁻¹ ∈ A <;> simp [hx]

@[simp] theorem leftTranslation_indicator (g : G) (A : Set G) :
    leftTranslation g (indicator A) = indicator (g • A) :=
  ext fun x ↦ by
    rw [leftTranslation_apply, indicator_apply, indicator_apply]
    by_cases hx : g⁻¹ * x ∈ A
    · have hmem : x ∈ g • A := ⟨g⁻¹ * x, hx, by simp⟩
      simp [hx, hmem]
    · have hmem : x ∉ g • A := by
        rintro ⟨y, hy, rfl⟩
        exact hx (by simpa using hy)
      simp [hx, hmem]

end DiscreteIndicator

section AddDiscreteIndicator

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- Indicator function of `B : Set G` on a discrete additive group in `UCB (Multiplicative G)`. -/
def addIndicator (B : Set G) : UCB (Multiplicative G) :=
  indicator (Multiplicative.toAdd ⁻¹' B)

/-- Definitional unfolding of `UCB.addIndicator`. -/
theorem addIndicator_def (B : Set G) :
    addIndicator B = indicator (Multiplicative.toAdd ⁻¹' B) := by
  rfl

@[simp, grind =] theorem addIndicator_apply (B : Set G) (x : Multiplicative G) :
    (addIndicator B : Multiplicative G →ᵇ ℝ) x = B.indicator 1 x.toAdd := by
  rw [addIndicator_def, indicator_apply]
  by_cases hx : x.toAdd ∈ B <;> simp [hx]

/-- `UCB.addIndicator B` is pointwise nonnegative. -/
theorem addIndicator_nonneg (B : Set G) : 0 ≤ addIndicator B :=
  indicator_nonneg _

@[simp] theorem invComp_addIndicator (B : Set G) :
    invComp (addIndicator B) = addIndicator (-B) :=
  ext fun x ↦ by
    rw [invComp_apply, addIndicator_apply, addIndicator_apply]
    by_cases hx : -x.toAdd ∈ B <;> simp [hx]

end AddDiscreteIndicator

end TauCeti.UCB

namespace TauCeti.Mean

section CauchySchwarz

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Cauchy–Schwarz inequality for means**: `(μ h) ^ 2 ≤ μ (h ^ 2)` for every mean `μ` and
`h : UCB G`. -/
theorem sq_apply_le_apply_sq (μ : Mean G) (h : UCB G) : (μ h) ^ 2 ≤ μ (h ^ 2) := by
  have hnonneg : 0 ≤ (h - μ h • (1 : UCB G)) ^ 2 := UCB.le_def.2 fun x ↦ by
    change 0 ≤ ((h - μ h • (1 : UCB G)) ^ 2 : G →ᵇ ℝ) x
    simp [sq_nonneg]
  have hexpand : (h - μ h • (1 : UCB G)) ^ 2 =
      h ^ 2 - (2 * μ h) • h + ((μ h) ^ 2) • (1 : UCB G) := UCB.ext fun x ↦ by
    simp only [SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
      SetLike.val_smul, OneMemClass.coe_one, FunLike.coe_pow, FunLike.coe_sub, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_one, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul]
    ring
  have hpos := map_nonneg μ hnonneg
  rw [hexpand, map_add, map_sub, map_smul, map_smul, map_one] at hpos
  simp only [smul_eq_mul] at hpos
  linarith

/-- Triangle inequality for complexified means: `‖μ.toComplexMean f‖ ≤ μ (ComplexUCB.normUCB f)`. -/
theorem norm_toComplexMean_le_apply_normUCB (μ : Mean G) (f : ComplexUCB G) :
    ‖μ.toComplexMean f‖ ≤ μ (ComplexUCB.normUCB f) := by
  obtain ⟨c, hc, hcM⟩ := Complex.exists_norm_eq_mul_self (μ.toComplexMean f)
  have hre : ‖μ.toComplexMean f‖ = μ (ComplexUCB.re (c • f)) := by
    have hsmul : μ.toComplexMean (c • f) = (‖μ.toComplexMean f‖ : ℂ) := by
      rw [map_smul, smul_eq_mul, ← hcM]
    simpa [hsmul] using congrArg Complex.re (μ.toComplexMean_apply (c • f))
  calc ‖μ.toComplexMean f‖ = μ (ComplexUCB.re (c • f)) := hre
    _ ≤ μ (ComplexUCB.normUCB (c • f)) := OrderHomClass.mono μ (ComplexUCB.re_le_normUCB (c • f))
    _ = μ (ComplexUCB.normUCB f) := by rw [ComplexUCB.normUCB_smul, hc, one_smul]

end CauchySchwarz

end TauCeti.Mean

/-! ### Mean-null functions and annihilation of mean convolution -/

namespace TopologicalGroup

open TauCeti

section IsMeanNull

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A function `f : ComplexUCB G` is **mean-null** if every left-invariant mean on `G` annihilates
its pointwise modulus `ComplexUCB.normUCB f`. -/
def IsMeanNull (f : ComplexUCB G) : Prop :=
  ∀ μ : Mean G, μ.IsLeftInvariant → μ (ComplexUCB.normUCB f) = 0

/-- Definitional unfolding of `TopologicalGroup.IsMeanNull`. -/
theorem isMeanNull_def (f : ComplexUCB G) :
    IsMeanNull f = (∀ μ : Mean G, μ.IsLeftInvariant → μ (ComplexUCB.normUCB f) = 0) := by
  rfl

/-- Characterization of `TopologicalGroup.IsMeanNull`. -/
theorem isMeanNull_iff {f : ComplexUCB G} :
    IsMeanNull f ↔ ∀ μ : Mean G, μ.IsLeftInvariant → μ (ComplexUCB.normUCB f) = 0 :=
  Iff.rfl

/-- The zero function is mean-null. -/
theorem isMeanNull_zero : IsMeanNull (0 : ComplexUCB G) :=
  fun _ _ ↦ by simp

/-- Mean-nullness is inherited by any function pointwise dominated in norm. -/
theorem IsMeanNull.of_le_normUCB {f g : ComplexUCB G}
    (hfg : ComplexUCB.normUCB f ≤ ComplexUCB.normUCB g) (hg : IsMeanNull g) : IsMeanNull f :=
  fun μ hμ ↦ le_antisymm ((OrderHomClass.mono μ hfg).trans_eq (hg μ hμ))
    (map_nonneg μ (ComplexUCB.normUCB_nonneg f))

/-- Mean-null functions are closed under addition. -/
theorem IsMeanNull.add {f g : ComplexUCB G} (hf : IsMeanNull f) (hg : IsMeanNull g) :
    IsMeanNull (f + g) := fun μ hμ ↦
  le_antisymm ((OrderHomClass.mono μ (ComplexUCB.normUCB_add_le f g)).trans_eq
    (by rw [map_add, hf μ hμ, hg μ hμ, add_zero])) (map_nonneg μ (ComplexUCB.normUCB_nonneg _))

/-- Mean-null functions are closed under complex scalar multiplication. -/
theorem IsMeanNull.smul (c : ℂ) {f : ComplexUCB G} (hf : IsMeanNull f) : IsMeanNull (c • f) :=
  fun μ hμ ↦ by rw [ComplexUCB.normUCB_smul, map_smul, hf μ hμ, smul_zero]

/-- Mean-null functions are closed under negation. -/
theorem IsMeanNull.neg {f : ComplexUCB G} (hf : IsMeanNull f) : IsMeanNull (-f) := fun μ hμ ↦ by
  rw [ComplexUCB.normUCB_neg, hf μ hμ]

/-- Mean-null functions are closed under subtraction. -/
theorem IsMeanNull.sub {f g : ComplexUCB G} (hf : IsMeanNull f) (hg : IsMeanNull g) :
    IsMeanNull (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Mean-null functions form a left ideal in `ComplexUCB G`. -/
theorem IsMeanNull.mul_left (f : ComplexUCB G) {g : ComplexUCB G} (hg : IsMeanNull g) :
    IsMeanNull (f * g) := fun μ hμ ↦ by
  have hle : ComplexUCB.normUCB (f * g) ≤ ‖f‖ • ComplexUCB.normUCB g := UCB.le_def.2 fun x ↦ by
    change ‖(f : G →ᵇ ℂ) x * (g : G →ᵇ ℂ) x‖ ≤ ‖f‖ * ‖(g : G →ᵇ ℂ) x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((f : G →ᵇ ℂ).norm_coe_le_norm x) (norm_nonneg _)
  exact le_antisymm ((OrderHomClass.mono μ hle).trans_eq (by rw [map_smul, hg μ hμ, smul_zero]))
    (map_nonneg μ (ComplexUCB.normUCB_nonneg _))

/-- Mean-null functions form a right ideal in `ComplexUCB G`. -/
theorem IsMeanNull.mul_right {f : ComplexUCB G} (hf : IsMeanNull f) (g : ComplexUCB G) :
    IsMeanNull (f * g) := by
  rw [mul_comm]
  exact hf.mul_left g

/-- Mean-null functions are invariant under left translation. -/
theorem IsMeanNull.leftTranslation (g : G) {f : ComplexUCB G} (hf : IsMeanNull f) :
    IsMeanNull (ComplexUCB.leftTranslation g f) := fun μ hμ ↦ by
  rw [ComplexUCB.normUCB_leftTranslation, hμ.apply_leftTranslation, hf μ hμ]

/-- **Mean-nullness from vanishing `L²`-mean**: `μ (normUCB f ^ 2) = 0` implies `IsMeanNull f`. -/
theorem IsMeanNull.of_sq_zero {f : ComplexUCB G}
    (h : ∀ μ : Mean G, μ.IsLeftInvariant → μ (ComplexUCB.normUCB f ^ 2) = 0) :
    IsMeanNull f := fun μ hμ ↦
  sq_eq_zero_iff.1 (le_antisymm ((μ.sq_apply_le_apply_sq _).trans_eq (h μ hμ)) (sq_nonneg _))

/-- Every mean-null function has vanishing squared-modulus mean under left-invariant means. -/
theorem IsMeanNull.apply_sq_eq_zero {f : ComplexUCB G} (hf : IsMeanNull f) {μ : Mean G}
    (hμ : μ.IsLeftInvariant) : μ (ComplexUCB.normUCB f ^ 2) = 0 := by
  have hle : ComplexUCB.normUCB f ^ 2 ≤ ‖f‖ • ComplexUCB.normUCB f := UCB.le_def.2 fun x ↦ by
    change ‖(f : G →ᵇ ℂ) x‖ ^ 2 ≤ ‖f‖ * ‖(f : G →ᵇ ℂ) x‖
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((f : G →ᵇ ℂ).norm_coe_le_norm x) (norm_nonneg _)
  have hnonneg : 0 ≤ ComplexUCB.normUCB f ^ 2 := UCB.le_def.2 fun x ↦ by
    change 0 ≤ ‖(f : G →ᵇ ℂ) x‖ ^ 2
    exact sq_nonneg _
  exact le_antisymm ((OrderHomClass.mono μ hle).trans_eq (by rw [map_smul, hf μ hμ, smul_zero]))
    (map_nonneg μ hnonneg)

/-- Mean-nullness is equivalent to vanishing of `μ (normUCB f ^ 2)` for all left-invariant means. -/
theorem isMeanNull_iff_forall_sq_eq_zero {f : ComplexUCB G} :
    IsMeanNull f ↔ ∀ μ : Mean G, μ.IsLeftInvariant → μ (ComplexUCB.normUCB f ^ 2) = 0 :=
  ⟨fun hf _ hμ ↦ hf.apply_sq_eq_zero hμ, IsMeanNull.of_sq_zero⟩

/-- Every left-invariant complexified mean vanishes on a mean-null function. -/
theorem IsMeanNull.apply_toComplexMean_eq_zero {f : ComplexUCB G} (hf : IsMeanNull f)
    {μ : Mean G} (hμ : μ.IsLeftInvariant) : μ.toComplexMean f = 0 :=
  norm_le_zero_iff.1 ((μ.norm_toComplexMean_le_apply_normUCB f).trans_eq (hf μ hμ))

/-- On an amenable topological group, the constant function `1` is not mean-null. -/
theorem not_isMeanNull_one [Amenable G] : ¬ IsMeanNull (1 : ComplexUCB G) := fun h ↦ by
  obtain ⟨μ, hμ⟩ := Amenable.exists_isLeftInvariant (G := G)
  have h1 := h μ hμ
  simp at h1

end IsMeanNull

section IsMeanNullDiscrete

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Mean correlation with a mean-null left factor vanishes identically. -/
theorem IsMeanNull.meanCorr_left_eq_zero {ψ : ComplexUCB G} (hψ : IsMeanNull ψ)
    {ν : Mean G} (hν : ν.IsLeftInvariant) (f : ComplexUCB G) : ComplexUCB.meanCorr ν ψ f = 0 :=
  ComplexUCB.ext fun s ↦ by
    simpa using (hψ.mul_right (ComplexUCB.leftTranslation s f)).apply_toComplexMean_eq_zero hν

/-- Mean correlation with a mean-null right factor vanishes identically. -/
theorem IsMeanNull.meanCorr_right_eq_zero {ψ : ComplexUCB G} (hψ : IsMeanNull ψ)
    {ν : Mean G} (hν : ν.IsLeftInvariant) (f : ComplexUCB G) : ComplexUCB.meanCorr ν f ψ = 0 :=
  ComplexUCB.ext fun s ↦ by
    simpa using ((hψ.leftTranslation s).mul_left f).apply_toComplexMean_eq_zero hν

/-- Mean convolution with a mean-null left factor vanishes identically. -/
theorem IsMeanNull.meanConv_left_eq_zero {ψ : ComplexUCB G} (hψ : IsMeanNull ψ)
    {ν : Mean G} (hν : ν.IsLeftInvariant) (f : ComplexUCB G) : ComplexUCB.meanConv ν ψ f = 0 := by
  rw [ComplexUCB.meanConv_eq_meanCorr_invComp]
  exact hψ.meanCorr_left_eq_zero hν _

/-- On an infinite discrete group, every singleton indicator function is mean-null. -/
theorem isMeanNull_indicator_singleton_of_infinite [Infinite G] (x₀ : G) :
    IsMeanNull (ComplexUCB.ofReal (UCB.indicator ({x₀} : Set G))) := by
  classical
  intro μ hμ
  have hnorm : ComplexUCB.normUCB (ComplexUCB.ofReal (UCB.indicator ({x₀} : Set G))) =
      UCB.indicator ({x₀} : Set G) := UCB.ext fun x ↦ by
    rw [ComplexUCB.normUCB_ofReal_apply, UCB.indicator_apply]
    by_cases hx : x = x₀ <;> simp [hx]
  rw [hnorm]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (map_nonneg μ (UCB.indicator_nonneg _))
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : 0 < (n : ℝ) := lt_trans (div_pos one_pos hε) hn
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq G n
  have hsum_le : ∑ g ∈ S, UCB.leftTranslation g (UCB.indicator ({x₀} : Set G)) ≤ 1 :=
    UCB.le_def.2 fun x ↦ by
      have hlhs : ((∑ g ∈ S, UCB.leftTranslation g (UCB.indicator ({x₀} : Set G)) : UCB G) :
          G →ᵇ ℝ) x = ∑ g ∈ S, if g⁻¹ * x = x₀ then (1 : ℝ) else 0 := by
        rw [AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun g _ ↦ by
          rw [UCB.leftTranslation_apply, UCB.indicator_apply, Set.indicator_apply]
          simp
      have hrhs : ((1 : UCB G) : G →ᵇ ℝ) x = 1 := by simp
      rw [hlhs, hrhs]
      by_cases hmem : x * x₀⁻¹ ∈ S
      · rw [Finset.sum_eq_single (x * x₀⁻¹)]
        · simp
        · intro g _ hne
          exact ite_eq_right_iff.2 fun h ↦
            (hne (by have := eq_mul_of_inv_mul_eq h; simp [this])).elim
        · intro h
          exact (h hmem).elim
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro g hg
          exact ite_eq_right_iff.2 fun h ↦
            (hmem (by have := eq_mul_of_inv_mul_eq h; simpa [this] using hg)).elim
  have hμsum : (n : ℝ) * μ (UCB.indicator ({x₀} : Set G)) ≤ 1 := by
    have h1 := OrderHomClass.mono μ hsum_le
    rw [map_sum, Mean.map_one] at h1
    have h2 : ∑ g ∈ S, μ (UCB.leftTranslation g (UCB.indicator ({x₀} : Set G))) =
        (n : ℝ) * μ (UCB.indicator ({x₀} : Set G)) := by
      simp_rw [hμ.apply_leftTranslation]
      rw [Finset.sum_const, nsmul_eq_mul, hScard]
    linarith
  have hinv : μ (UCB.indicator ({x₀} : Set G)) ≤ 1 / (n : ℝ) := (le_div_iff₀ hn0).2 (by linarith)
  have hlt : 1 / (n : ℝ) < ε := (div_lt_iff₀ hn0).2 (by have := (div_lt_iff₀ hε).1 hn; linarith)
  linarith

end IsMeanNullDiscrete

section IsMeanNullCommDiscrete

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- On a commutative discrete group, mean-nullness is preserved by `ComplexUCB.invComp`. -/
theorem IsMeanNull.invComp {f : ComplexUCB G} (hf : IsMeanNull f) :
    IsMeanNull (ComplexUCB.invComp f) := fun μ hμ ↦ by
  rw [ComplexUCB.normUCB_invComp, ← Mean.invConj_apply, hf μ.invConj hμ.invConj]

/-- Mean convolution with a mean-null right factor vanishes on a commutative discrete group. -/
theorem IsMeanNull.meanConv_right_eq_zero {ψ : ComplexUCB G} (hψ : IsMeanNull ψ)
    {ν : Mean G} (hν : ν.IsLeftInvariant) (f : ComplexUCB G) : ComplexUCB.meanConv ν f ψ = 0 := by
  rw [ComplexUCB.meanConv_eq_meanCorr_invComp]
  exact hψ.invComp.meanCorr_right_eq_zero hν f

/-- **Annihilation of mean convolution by mean-null functions**: on a commutative discrete group,
convolving a mean-null function with any bounded function on either side under any left-invariant
mean yields `0`. -/
theorem IsMeanNull.meanConv_eq_zero {ψ : ComplexUCB G} (hψ : IsMeanNull ψ)
    {ν : Mean G} (hν : ν.IsLeftInvariant) (f : ComplexUCB G) :
    ComplexUCB.meanConv ν f ψ = 0 ∧ ComplexUCB.meanConv ν ψ f = 0 :=
  ⟨hψ.meanConv_right_eq_zero hν f, hψ.meanConv_left_eq_zero hν f⟩

end IsMeanNullCommDiscrete

/-! ### Discrete Wiener's Lemma -/

section DiscreteWienerDef

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]

/-- The Fourier–Stieltjes transform of a finite Borel measure on `PontryaginDual (Multiplicative G)`
viewed as an element of `ComplexUCB (Multiplicative G)`. -/
def pontryaginTransformUCB
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) : ComplexUCB (Multiplicative G) :=
  ComplexUCB.ofBounded (fun x ↦ σ.pontryaginMeasureTransform x.toAdd) (σ.toMeasure.real Set.univ)
    fun x ↦ σ.norm_pontryaginMeasureTransform_le x.toAdd

/-- Definitional unfolding of `TopologicalGroup.pontryaginTransformUCB`. -/
theorem pontryaginTransformUCB_def (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) :
    pontryaginTransformUCB σ =
      ComplexUCB.ofBounded (fun x ↦ σ.pontryaginMeasureTransform x.toAdd)
        (σ.toMeasure.real Set.univ) fun x ↦ σ.norm_pontryaginMeasureTransform_le x.toAdd := by
  rfl

@[simp, grind =] theorem pontryaginTransformUCB_apply
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) (x : Multiplicative G) :
    (pontryaginTransformUCB σ : Multiplicative G →ᵇ ℂ) x =
      σ.pontryaginMeasureTransform x.toAdd := by
  simp [pontryaginTransformUCB_def]

@[simp] theorem pontryaginTransformUCB_add
    [OpensMeasurableSpace (PontryaginDual (Multiplicative G))]
    (σ₁ σ₂ : FiniteMeasure (PontryaginDual (Multiplicative G))) :
    pontryaginTransformUCB (σ₁ + σ₂) =
      pontryaginTransformUCB σ₁ + pontryaginTransformUCB σ₂ :=
  ComplexUCB.ext fun _ ↦ by simp

end DiscreteWienerDef

section DiscreteWiener

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]

private lemma exists_isOpen_mem_measureReal_lt {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsFiniteMeasure m] [m.InnerRegular]
    [NullSingletonClass m] (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ m.real U < ε := by
  have hcomp_meas : MeasurableSet ({x}ᶜ : Set X) := isClosed_singleton.isOpen_compl.measurableSet
  obtain ⟨C, hCsub, hCcomp, hClt⟩ :=
    (Measure.InnerRegular.innerRegular (μ := m)).exists_subset_lt_add isCompact_empty
      hcomp_meas (measure_ne_top m _) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨Cᶜ, hCcomp.isClosed.isOpen_compl, fun hxC ↦ hCsub hxC rfl, ?_⟩
  have h1 : m C + m Cᶜ = m univ := by
    rw [← measure_union disjoint_compl_right hCcomp.isClosed.measurableSet.compl, union_compl_self]
  have h2 : m {x} + m {x}ᶜ = m univ := by
    rw [← measure_union disjoint_compl_right hcomp_meas, union_compl_self]
  rw [measure_singleton, zero_add] at h2
  have hmU : m Cᶜ < ENNReal.ofReal ε :=
    (ENNReal.add_lt_add_iff_left (measure_ne_top m C)).1 ((h1.trans h2.symm).symm ▸ hClt)
  rw [measureReal_def, ← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmU

private lemma exists_symm_open_nhds_one_measureReal_smul_lt {K : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {m : Measure K} [IsFiniteMeasure m] [m.InnerRegular]
    [NullSingletonClass m] {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set K, IsOpen V ∧ (1 : K) ∈ V ∧ V⁻¹ = V ∧ ∀ χ : K, m.real (χ • V) < ε := by
  have hlocal : ∀ χ : K, ∃ U W : Set K,
      IsOpen U ∧ χ ∈ U ∧ m.real U < ε ∧ IsOpen W ∧ (1 : K) ∈ W ∧ W * W ⊆ χ⁻¹ • U := fun χ ↦ by
    obtain ⟨U, hUo, hχU, hmU⟩ := exists_isOpen_mem_measureReal_lt (m := m) χ hε
    obtain ⟨W, hWo, h1W, hWW⟩ := exists_open_nhds_one_mul_subset
      ((hUo.smul χ⁻¹).mem_nhds ⟨χ, hχU, by simp⟩)
    exact ⟨U, W, hUo, hχU, hmU, hWo, h1W, hWW⟩
  choose U W hUo hχU hmU hWo h1W hWW using hlocal
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun χ ↦ χ • W χ)
    (fun χ ↦ (hWo χ).smul χ) fun χ _ ↦ mem_iUnion.2 ⟨χ, 1, h1W χ, by simp⟩
  let V₀ : Set K := ⋂ j ∈ S, W j
  let V : Set K := V₀ ∩ V₀⁻¹
  have hV₀_open : IsOpen V₀ := isOpen_biInter_finset fun j _ ↦ hWo j
  have h1V₀ : (1 : K) ∈ V₀ := mem_iInter₂.2 fun j _ ↦ h1W j
  refine ⟨V, hV₀_open.inter hV₀_open.inv, ⟨h1V₀, by simpa using h1V₀⟩,
    by ext x; simp [V, and_comm], fun χ ↦ ?_⟩
  obtain ⟨j, hjS, w, hw, rfl⟩ := mem_iUnion₂.1 (hS (mem_univ χ))
  have hsub : (j * w) • V ⊆ U j := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, huU, hwu⟩ := hWW j (Set.mul_mem_mul hw ((mem_iInter₂.1 hv.1) j hjS))
    have : j * (w * v) = u := by
      calc j * (w * v) = j * (j⁻¹ * u) := by rw [← hwu]; rfl
        _ = u := by simp
    simpa [smul_eq_mul, mul_assoc, this] using huU
  exact (measureReal_mono hsub (measure_ne_top m _)).trans_lt (hmU j)

omit [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
private lemma exists_finset_pos_subset_of_mem_nhds_one
    {V : Set (PontryaginDual (Multiplicative G))}
    (hV : V ∈ 𝓝 (1 : PontryaginDual (Multiplicative G))) :
    ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ ξ : PontryaginDual (Multiplicative G),
        (∀ x ∈ F, ‖(ξ (Multiplicative.ofAdd x) : ℂ) - 1‖ < δ) → ξ ∈ V := by
  classical
  have hind : IsInducing ((⇑) : PontryaginDual (Multiplicative G) → Multiplicative G → Circle) :=
    (ContinuousMonoidHom.isClosedEmbedding_coe (A := Multiplicative G) (B := Circle)).isInducing
  rw [hind.nhds_eq_comap] at hV
  obtain ⟨t, ht, htsub⟩ := mem_comap.1 hV
  rw [nhds_pi] at ht
  obtain ⟨I, hIfin, s, hs, hst⟩ := Filter.mem_pi.1 ht
  have hball : ∀ i : Multiplicative G, ∃ r : ℝ, 0 < r ∧ Metric.ball (1 : Circle) r ⊆ s i :=
    fun i ↦ Metric.mem_nhds_iff.1 (by simpa using hs i)
  choose r hr_pos hr_sub using hball
  let F : Finset G := hIfin.toFinset.image Multiplicative.toAdd
  let δ : ℝ := if hne : hIfin.toFinset.Nonempty then hIfin.toFinset.inf' hne r else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      exact fun i _ ↦ hr_pos i
    · exact one_pos
  refine ⟨F, δ, hδ_pos, fun ξ hξ ↦ htsub (hst fun i hi ↦ hr_sub i ?_)⟩
  have hi' : i ∈ hIfin.toFinset := hIfin.mem_toFinset.2 hi
  have hne : hIfin.toFinset.Nonempty := ⟨i, hi'⟩
  have hδ_le : δ ≤ r i := by
    simp only [δ, hne, ↓reduceDIte]
    exact Finset.inf'_le r hi'
  have hdist : dist (ξ i) (1 : Circle) < δ := by
    change dist ((ξ i : Circle) : ℂ) (1 : ℂ) < δ
    rw [dist_eq_norm]
    exact hξ i.toAdd (Finset.mem_image_of_mem Multiplicative.toAdd hi')
  exact hdist.trans_le hδ_le

private lemma norm_cesaro_geom_le_one (z : Circle) {N : ℕ} (hN : 0 < N) :
    ‖((N : ℂ)⁻¹ * ∑ k : Fin N, (z : ℂ) ^ (k : ℕ))‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (z : ℂ) ^ (k : ℕ)‖
      ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖(z : ℂ) ^ (k : ℕ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNpos.le)
    _ = (N : ℝ)⁻¹ * N := by simp
    _ = 1 := inv_mul_cancel₀ hNpos.ne'

private lemma norm_cesaro_geom_le_two_div (z : Circle) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖(z : ℂ) - 1‖) :
    ‖((N : ℂ)⁻¹ * ∑ k : Fin N, (z : ℂ) ^ (k : ℕ))‖ ≤ 2 / ((N : ℝ) * δ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : (∑ k : Fin N, (z : ℂ) ^ (k : ℕ)) * ((z : ℂ) - 1) = (z : ℂ) ^ N - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (z : ℂ) ^ k), geom_sum_mul]
  have hmul_le : ‖∑ k : Fin N, (z : ℂ) ^ (k : ℕ)‖ * ‖(z : ℂ) - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum]
    calc ‖(z : ℂ) ^ N - 1‖ ≤ ‖(z : ℂ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        simp only [norm_pow, Circle.norm_coe, one_pow, norm_one]
        norm_num
  have hsum_le : ‖∑ k : Fin N, (z : ℂ) ^ (k : ℕ)‖ ≤ 2 / δ :=
    (le_div_iff₀ hδ).2 ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans hmul_le)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (z : ℂ) ^ (k : ℕ)‖
      ≤ (N : ℝ)⁻¹ * (2 / δ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hNpos.le)
    _ = 2 / ((N : ℝ) * δ) := by field_simp

omit [DiscreteTopology G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
private lemma norm_prod_cesaro_le_one (F : Finset G) {N : ℕ} (hN : 0 < N)
    (ξ : PontryaginDual (Multiplicative G)) :
    ‖∏ x ∈ F, ((N : ℂ)⁻¹ * ∑ k : Fin N, (ξ (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ))‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    (fun x _ ↦ norm_cesaro_geom_le_one (ξ (Multiplicative.ofAdd x)) hN)

omit [DiscreteTopology G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
private lemma norm_prod_cesaro_le_two_div (F : Finset G) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (ξ : PontryaginDual (Multiplicative G)) {x₀ : G} (hx₀ : x₀ ∈ F)
    (hfar : δ ≤ ‖(ξ (Multiplicative.ofAdd x₀) : ℂ) - 1‖) :
    ‖∏ x ∈ F, ((N : ℂ)⁻¹ * ∑ k : Fin N, (ξ (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ))‖ ≤
      2 / ((N : ℝ) * δ) := by
  classical
  rw [norm_prod, ← Finset.mul_prod_erase F _ hx₀]
  have h1 := norm_cesaro_geom_le_two_div (ξ (Multiplicative.ofAdd x₀)) hN hδ hfar
  have h2 : ∏ x ∈ F.erase x₀,
      ‖((N : ℂ)⁻¹ * ∑ k : Fin N, (ξ (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      (fun x _ ↦ norm_cesaro_geom_le_one (ξ (Multiplicative.ofAdd x)) hN)
  calc _ ≤ ‖((N : ℂ)⁻¹ * ∑ k : Fin N, (ξ (Multiplicative.ofAdd x₀) : ℂ) ^ (k : ℕ))‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ 2 / ((N : ℝ) * δ) := by simpa using h1

omit [DiscreteTopology G] [BorelSpace (PontryaginDual (Multiplicative G))] in
private lemma norm_pontryaginMeasureTransform_sq_eq_iterated_integral
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) (h : G) :
    ((‖σ.pontryaginMeasureTransform h‖ ^ 2 : ℝ) : ℂ) =
      ∫ χ, (∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd h) : Circle) : ℂ) ∂σ.toMeasure)
        ∂σ.toMeasure := by
  have hconj : star (σ.pontryaginMeasureTransform h) =
      ∫ ψ, (((ψ⁻¹) (Multiplicative.ofAdd h) : Circle) : ℂ) ∂σ.toMeasure := by
    rw [FiniteMeasure.pontryaginMeasureTransform_apply, RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun ψ ↦ by
      dsimp only
      rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj])
  calc ((‖σ.pontryaginMeasureTransform h‖ ^ 2 : ℝ) : ℂ)
      = σ.pontryaginMeasureTransform h * star (σ.pontryaginMeasureTransform h) := by
          rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    _ = (∫ χ, (χ (Multiplicative.ofAdd h) : ℂ) ∂σ.toMeasure) *
          (∫ ψ, (((ψ⁻¹) (Multiplicative.ofAdd h) : Circle) : ℂ) ∂σ.toMeasure) := by
          rw [hconj, FiniteMeasure.pontryaginMeasureTransform_apply]
    _ = ∫ χ, (χ (Multiplicative.ofAdd h) : ℂ) *
          (∫ ψ, (((ψ⁻¹) (Multiplicative.ofAdd h) : Circle) : ℂ) ∂σ.toMeasure) ∂σ.toMeasure := by
          rw [integral_mul_const]
    _ = ∫ χ, (∫ ψ, (χ (Multiplicative.ofAdd h) : ℂ) *
          (((ψ⁻¹) (Multiplicative.ofAdd h) : Circle) : ℂ) ∂σ.toMeasure) ∂σ.toMeasure :=
          integral_congr_ae (.of_forall fun χ ↦ by dsimp only; rw [integral_const_mul])
    _ = ∫ χ, (∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd h) : Circle) : ℂ) ∂σ.toMeasure)
          ∂σ.toMeasure :=
          integral_congr_ae (.of_forall fun χ ↦ integral_congr_ae (.of_forall fun ψ ↦ by
            dsimp only
            rw [PontryaginDual.mul_apply, Circle.coe_mul]))

omit [DiscreteTopology G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
private lemma cesaroBox_character_factor (F : Finset G) (N : ℕ) [DecidableEq G]
    (ξ : PontryaginDual (Multiplicative G)) :
    (((N ^ F.card : ℕ) : ℂ)⁻¹ *
        ∑ n : F → Fin N, (ξ (Multiplicative.ofAdd (∑ x : F, (n x : ℕ) • (x : G))) : ℂ)) =
      ∏ x ∈ F, ((N : ℂ)⁻¹ * ∑ k : Fin N, (ξ (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ)) := by
  have hterm (n : F → Fin N) :
      (ξ (Multiplicative.ofAdd (∑ x : F, (n x : ℕ) • (x : G))) : ℂ) =
        ∏ x : F, (ξ (Multiplicative.ofAdd (x : G)) : ℂ) ^ (n x : ℕ) := by
    have haux : ∀ s : Finset F,
        ((ξ (Multiplicative.ofAdd (∑ x ∈ s, (n x : ℕ) • (x : G))) : Circle) : ℂ) =
          ∏ x ∈ s, (ξ (Multiplicative.ofAdd (x : G)) : ℂ) ^ (n x : ℕ) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, ofAdd_add, map_mul, Circle.coe_mul, ih, Finset.prod_cons,
          ofAdd_nsmul, map_pow, Circle.coe_pow]
    exact haux Finset.univ
  have hprod_sum :
      (∑ n : F → Fin N, ∏ x : F, (ξ (Multiplicative.ofAdd (x : G)) : ℂ) ^ (n x : ℕ)) =
        ∏ x : F, ∑ k : Fin N, (ξ (Multiplicative.ofAdd (x : G)) : ℂ) ^ (k : ℕ) :=
    (Fintype.prod_sum fun (x : F) (k : Fin N) ↦
      (ξ (Multiplicative.ofAdd (x : G)) : ℂ) ^ (k : ℕ)).symm
  rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), hprod_sum, Finset.prod_mul_distrib,
    Finset.prod_const, ← Finset.prod_coe_sort F]
  simp

omit [DiscreteTopology G] in
private lemma cesaroBox_sq_eq_iterated_integral [DecidableEq G]
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) (F : Finset G) (N : ℕ) (g : G) :
    ((((N ^ F.card : ℕ) : ℝ)⁻¹ *
        ∑ n : F → Fin N,
          ‖σ.pontryaginMeasureTransform (g + ∑ x : F, (n x : ℕ) • (x : G))‖ ^ 2 : ℝ) : ℂ) =
      ∫ χ, (∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) *
        (∏ x ∈ F, ((N : ℂ)⁻¹ *
          ∑ k : Fin N, ((χ * ψ⁻¹) (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ))) ∂σ.toMeasure)
        ∂σ.toMeasure := by
  set m := σ.toMeasure
  let a : (F → Fin N) → G := fun n ↦ ∑ x : F, (n x : ℕ) • (x : G)
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [norm_pontryaginMeasureTransform_sq_eq_iterated_integral σ]
  have hint_inner (χ : PontryaginDual (Multiplicative G)) (n : F → Fin N) :
      Integrable (fun ψ : PontryaginDual (Multiplicative G) ↦
        (((χ * ψ⁻¹) (Multiplicative.ofAdd (g + a n)) : Circle) : ℂ)) m :=
    (integrable_const (1 : ℝ)).mono'
      ((TauCeti.PontryaginDual.continuous_coe_eval_const _).comp
        (continuous_const.mul continuous_inv)).aestronglyMeasurable (.of_forall fun _ ↦ by simp)
  have hint_outer (n : F → Fin N) :
      Integrable (fun χ : PontryaginDual (Multiplicative G) ↦
        ∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd (g + a n)) : Circle) : ℂ) ∂m) m := by
    have heq : (fun χ : PontryaginDual (Multiplicative G) ↦
          ∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd (g + a n)) : Circle) : ℂ) ∂m) =
        fun χ ↦ (χ (Multiplicative.ofAdd (g + a n)) : ℂ) *
          ∫ ψ, (((ψ⁻¹) (Multiplicative.ofAdd (g + a n)) : Circle) : ℂ) ∂m := by
      ext χ
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ψ ↦ by
        dsimp only
        rw [PontryaginDual.mul_apply, Circle.coe_mul])
    rw [heq]
    exact (TauCeti.PontryaginDual.integrable_coe_eval (μ := m) _).mul_const _
  rw [← integral_finsetSum _ (fun n _ ↦ hint_outer n), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  dsimp only
  rw [← integral_finsetSum _ (fun n _ ↦ hint_inner χ n), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ψ ↦ ?_)
  dsimp only
  have hfactor : ∀ n : F → Fin N,
      (((χ * ψ⁻¹) (Multiplicative.ofAdd (g + a n)) : Circle) : ℂ) =
        (((χ * ψ⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) *
          (((χ * ψ⁻¹) (Multiplicative.ofAdd (a n)) : Circle) : ℂ) := fun n ↦ by
    rw [ofAdd_add, map_mul, Circle.coe_mul]
  simp_rw [hfactor, ← Finset.mul_sum]
  calc (((N ^ F.card : ℕ) : ℂ)⁻¹) * ((((χ * ψ⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) *
        ∑ n : F → Fin N, (((χ * ψ⁻¹) (Multiplicative.ofAdd (a n)) : Circle) : ℂ))
      = (((χ * ψ⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) *
        ((((N ^ F.card : ℕ) : ℂ)⁻¹) * ∑ n : F → Fin N,
          (((χ * ψ⁻¹) (Multiplicative.ofAdd (a n)) : Circle) : ℂ)) := by ring
    _ = _ := by rw [cesaroBox_character_factor F N (χ * ψ⁻¹)]

omit [DiscreteTopology G] in
private lemma norm_integral_cesaro_kernel_le (m : Measure (PontryaginDual (Multiplicative G)))
    [IsFiniteMeasure m] {V : Set (PontryaginDual (Multiplicative G))} (hVopen : IsOpen V)
    (hVsymm : V⁻¹ = V) {ε δ : ℝ} (hδ : 0 < δ) {F : Finset G} {N : ℕ} (hN : 0 < N)
    (hmV : ∀ χ : PontryaginDual (Multiplicative G), m.real (χ • V) < ε)
    (hWsub : ∀ ξ : PontryaginDual (Multiplicative G),
      (∀ x ∈ F, ‖(ξ (Multiplicative.ofAdd x) : ℂ) - 1‖ < δ) → ξ ∈ V)
    (g : G) (χ : PontryaginDual (Multiplicative G)) :
    ‖∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) *
        (∏ x ∈ F, ((N : ℂ)⁻¹ *
          ∑ k : Fin N, ((χ * ψ⁻¹) (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ))) ∂m‖ ≤
      ε + 2 * m.real univ / ((N : ℝ) * δ) := by
  let P : PontryaginDual (Multiplicative G) → ℂ := fun ξ ↦
    ∏ x ∈ F, ((N : ℂ)⁻¹ * ∑ k : Fin N, (ξ (Multiplicative.ofAdd x) : ℂ) ^ (k : ℕ))
  have hP_cont : Continuous P := continuous_finsetProd F fun x _ ↦
    continuous_const.mul <| continuous_finsetSum univ fun k _ ↦
      (TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd x)).pow (k : ℕ)
  have hinner_int : Integrable (fun ψ : PontryaginDual (Multiplicative G) ↦ ‖P (χ * ψ⁻¹)‖) m := by
    have hcont : Continuous (fun ψ ↦ ‖P (χ * ψ⁻¹)‖) :=
      continuous_norm.comp (hP_cont.comp (continuous_const.mul continuous_inv))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun ψ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_prod_cesaro_le_one F hN (χ * ψ⁻¹)
  have hinner_le :
      ‖∫ ψ, (((χ * ψ⁻¹) (Multiplicative.ofAdd g) : Circle) : ℂ) * P (χ * ψ⁻¹) ∂m‖ ≤
        ∫ ψ, ‖P (χ * ψ⁻¹)‖ ∂m :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ψ ↦ by
      dsimp only
      rw [norm_mul, Circle.norm_coe, one_mul]))
  have hχV_meas : MeasurableSet (χ • V) := (hVopen.smul χ).measurableSet
  have hsplit : (∫ ψ, ‖P (χ * ψ⁻¹)‖ ∂m) =
      (∫ ψ in χ • V, ‖P (χ * ψ⁻¹)‖ ∂m) + (∫ ψ in (χ • V)ᶜ, ‖P (χ * ψ⁻¹)‖ ∂m) :=
    (integral_add_compl hχV_meas hinner_int).symm
  have hpart1 : (∫ ψ in χ • V, ‖P (χ * ψ⁻¹)‖ ∂m) ≤ ε :=
    calc (∫ ψ in χ • V, ‖P (χ * ψ⁻¹)‖ ∂m)
        ≤ ∫ _ψ in χ • V, (1 : ℝ) ∂m :=
          setIntegral_mono_on hinner_int.integrableOn (integrableOn_const (measure_ne_top m _))
            hχV_meas fun ψ _ ↦ norm_prod_cesaro_le_one F hN (χ * ψ⁻¹)
      _ = m.real (χ • V) := by simp
      _ ≤ ε := (hmV χ).le
  have hpart2 : (∫ ψ in (χ • V)ᶜ, ‖P (χ * ψ⁻¹)‖ ∂m) ≤ 2 * m.real univ / ((N : ℝ) * δ) := by
    have hfar_on : ∀ ψ ∈ (χ • V)ᶜ, ‖P (χ * ψ⁻¹)‖ ≤ 2 / ((N : ℝ) * δ) := fun ψ hψ ↦ by
      have hnotV : χ * ψ⁻¹ ∉ V := fun hmem ↦ hψ <|
        ⟨(χ * ψ⁻¹)⁻¹, by rw [← hVsymm]; exact Set.inv_mem_inv.2 hmem, by simp [smul_eq_mul]⟩
      have hnotW : ¬ ∀ x ∈ F, ‖((χ * ψ⁻¹) (Multiplicative.ofAdd x) : ℂ) - 1‖ < δ :=
        fun hW ↦ hnotV (hWsub (χ * ψ⁻¹) hW)
      push Not at hnotW
      obtain ⟨x₀, hx₀, hfar⟩ := hnotW
      exact norm_prod_cesaro_le_two_div F hN hδ (χ * ψ⁻¹) hx₀ hfar
    calc (∫ ψ in (χ • V)ᶜ, ‖P (χ * ψ⁻¹)‖ ∂m)
        ≤ ∫ _ψ in (χ • V)ᶜ, (2 / ((N : ℝ) * δ)) ∂m :=
          setIntegral_mono_on hinner_int.integrableOn (integrableOn_const (measure_ne_top m _))
            hχV_meas.compl hfar_on
      _ = m.real (χ • V)ᶜ * (2 / ((N : ℝ) * δ)) := by simp
      _ ≤ m.real univ * (2 / ((N : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _) (measure_ne_top m _))
            (by positivity)
      _ = 2 * m.real univ / ((N : ℝ) * δ) := by ring
  exact hinner_le.trans (hsplit.le.trans (add_le_add hpart1 hpart2))

/-- **Discrete Wiener's Lemma (`L²`-mean form)**: for any finite inner regular atomless Borel
measure `σ` on `PontryaginDual (Multiplicative G)` and any left-invariant mean `μ` on
`Multiplicative G`, the squared modulus of the Fourier–Stieltjes transform of `σ` has zero mean. -/
theorem apply_normUCB_pontryaginTransformUCB_sq_eq_zero_of_nullSingletonClass
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular] [NullSingletonClass σ.toMeasure]
    {μ : Mean (Multiplicative G)} (hμ : μ.IsLeftInvariant) :
    μ (ComplexUCB.normUCB (pontryaginTransformUCB σ) ^ 2) = 0 := by
  classical
  set m := σ.toMeasure
  set f : UCB (Multiplicative G) := ComplexUCB.normUCB (pontryaginTransformUCB σ) ^ 2
  have hf_apply (x : Multiplicative G) :
      (f : Multiplicative G →ᵇ ℝ) x = ‖σ.pontryaginMeasureTransform x.toAdd‖ ^ 2 := by simp [f]
  have hf_nonneg : 0 ≤ f := UCB.le_def.2 fun x ↦ by
    change (0 : ℝ) ≤ (f : Multiplicative G →ᵇ ℝ) x
    rw [hf_apply]
    exact sq_nonneg _
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (map_nonneg μ hf_nonneg)
  -- Step 1: dispose of the zero-measure case, then choose uniform small neighborhoods on the dual.
  by_cases hm0 : m.real univ = 0
  · have hf0 : f = 0 := UCB.ext fun x ↦ by
      have h0 : ‖σ.pontryaginMeasureTransform x.toAdd‖ = 0 := by
        have h := σ.norm_pontryaginMeasureTransform_le x.toAdd
        rw [hm0] at h
        exact le_antisymm h (norm_nonneg _)
      simp [hf_apply, h0]
    rw [hf0, map_zero]
    linarith
  have hm_pos : 0 < m.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hm0)
  let ε : ℝ := η / (2 * m.real univ)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨V, hVopen, h1V, hVsymm, hmV⟩ :=
    exists_symm_open_nhds_one_measureReal_smul_lt (m := m) hε
  -- Step 2: build a pointwise basic neighborhood and a multidimensional Cesàro box average.
  obtain ⟨F, δ, hδ, hWsub⟩ := exists_finset_pos_subset_of_mem_nhds_one (hVopen.mem_nhds h1V)
  obtain ⟨N, hNgt⟩ := exists_nat_gt (2 * m.real univ / (δ * ε))
  have hNpos : 0 < (N : ℝ) := lt_trans (div_pos (by positivity) (by positivity)) hNgt
  have hN : 0 < N := Nat.cast_pos.1 hNpos
  have htail : 2 * m.real univ / ((N : ℝ) * δ) < ε :=
    (div_lt_iff₀ (by positivity)).2 (by have h1 := (div_lt_iff₀ (by positivity)).1 hNgt; linarith)
  let a : (F → Fin N) → G := fun n ↦ ∑ x : F, (n x : ℕ) • (x : G)
  let M : ℕ := N ^ F.card
  have hMpos : 0 < (M : ℝ) := by positivity
  let avg : UCB (Multiplicative G) :=
    ((M : ℝ)⁻¹) • ∑ n : F → Fin N, UCB.leftTranslation (Multiplicative.ofAdd (-a n)) f
  have hμ_avg : μ avg = μ f := by
    have hcard : Fintype.card (F → Fin N) = M := by simp [M]
    have hsum : ∑ n : F → Fin N, μ (UCB.leftTranslation (Multiplicative.ofAdd (-a n)) f) =
        (M : ℝ) * μ f := by
      simp_rw [hμ.apply_leftTranslation]
      simp [hcard]
    rw [show μ avg = (M : ℝ)⁻¹ * ∑ n : F → Fin N,
        μ (UCB.leftTranslation (Multiplicative.ofAdd (-a n)) f) by
      simp only [avg, map_smul, map_sum, smul_eq_mul], hsum, inv_mul_cancel_left₀ hMpos.ne']
  -- Step 3: bound the Cesàro box average uniformly via the iterated integral kernel estimate.
  have hbound : ∀ y : Multiplicative G,
      (avg : Multiplicative G →ᵇ ℝ) y ≤ (ε + 2 * m.real univ / ((N : ℝ) * δ)) * m.real univ := by
    intro y
    set g : G := y.toAdd
    have havg_val : (avg : Multiplicative G →ᵇ ℝ) y =
        (M : ℝ)⁻¹ * ∑ n : F → Fin N, ‖σ.pontryaginMeasureTransform (g + a n)‖ ^ 2 := by
      simp only [avg, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, FunLike.coe_smul,
        FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [UCB.leftTranslation_apply, hf_apply]
      have hadd : ((Multiplicative.ofAdd (-a n))⁻¹ * y).toAdd = g + a n := by
        change -(-a n) + g = g + a n
        rw [neg_neg, add_comm]
      rw [hadd]
    have havg_nonneg : 0 ≤ (avg : Multiplicative G →ᵇ ℝ) y := by
      rw [havg_val]
      exact mul_nonneg (inv_nonneg.2 hMpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnorm_lhs : ‖(((avg : Multiplicative G →ᵇ ℝ) y : ℝ) : ℂ)‖ =
        (avg : Multiplicative G →ᵇ ℝ) y := by
      rw [Complex.norm_real, Real.norm_of_nonneg havg_nonneg]
    rw [← hnorm_lhs, havg_val, cesaroBox_sq_eq_iterated_integral σ F N g]
    exact norm_integral_le_of_norm_le_const (.of_forall fun χ ↦
      norm_integral_cesaro_kernel_le m hVopen hVsymm hδ hN hmV hWsub g χ)
  -- Step 4: conclude `μ f ≤ η` by monotonicity of `μ`.
  have hμle : μ f ≤ (ε + 2 * m.real univ / ((N : ℝ) * δ)) * m.real univ := by
    rw [← hμ_avg]
    exact μ.apply_le_of_forall_le hbound
  have h2ε : (ε + 2 * m.real univ / ((N : ℝ) * δ)) * m.real univ ≤ 2 * ε * m.real univ := by
    nlinarith
  have hη_eq : 2 * ε * m.real univ = η := by
    dsimp only [ε]
    field_simp [hm_pos.ne']
  linarith

/-- **Discrete Wiener's Lemma**: on any (not necessarily countable) discrete abelian group `G`, the
Fourier–Stieltjes transform of every finite inner regular Borel measure on
`PontryaginDual (Multiplicative G)` with zero singleton masses is mean-null. -/
theorem isMeanNull_pontryaginMeasureTransform_of_nullSingletonClass
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ.toMeasure.InnerRegular] [NullSingletonClass σ.toMeasure] :
    IsMeanNull (pontryaginTransformUCB σ) :=
  IsMeanNull.of_sq_zero fun _ hμ ↦
    apply_normUCB_pontryaginTransformUCB_sq_eq_zero_of_nullSingletonClass σ hμ

end DiscreteWiener

/-! ### Bochner–Wiener Decomposition -/

section BochnerWiener

private lemma innerRegular_diffusePart {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] [m.InnerRegular] : m.diffusePart.InnerRegular := by
  rw [Measure.diffusePart_def]
  exact ⟨((Measure.InnerRegular.innerRegular (μ := m)).mono (fun _ hs ↦ hs.1)
    (fun _ h ↦ h)).restrict_of_measure_ne_top (measure_ne_top m _)⟩

private lemma summable_measureReal_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : Measure X) [IsFiniteMeasure m] :
    Summable (fun x : X ↦ m.real {x}) := by
  refine summable_of_sum_le (c := m.real univ) (fun _ ↦ measureReal_nonneg) fun S ↦ ?_
  have hdisj : (S : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ hne ↦ disjoint_singleton.2 hne
  rw [← measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
  exact measureReal_mono (subset_univ _) (measure_ne_top m _)

private lemma atomicPart_pontryaginMeasureTransform_eq_tsum {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (m : Measure (PontryaginDual (Multiplicative G))) [IsFiniteMeasure m] (g : G) :
    ∫ χ, (χ (Multiplicative.ofAdd g) : ℂ) ∂m.atomicPart =
      ∑' χ : PontryaginDual (Multiplicative G),
        (m.real {χ} : ℂ) * (χ (Multiplicative.ofAdd g) : ℂ) := by
  have _ : Countable m.positiveSingletons := (Measure.countable_positiveSingletons m).to_subtype
  rw [Measure.atomicPart_eq_sum_dirac, integral_sum_dirac (fun x ↦ measure_ne_top m _)]
  have hsub := tsum_subtype (m.positiveSingletons)
    (fun χ : PontryaginDual (Multiplicative G) ↦
      (m.real {χ} : ℂ) * (χ (Multiplicative.ofAdd g) : ℂ))
  have hterm : (fun x : m.positiveSingletons ↦
      (m {(x : PontryaginDual (Multiplicative G))}).toReal •
        ((x : PontryaginDual (Multiplicative G)) (Multiplicative.ofAdd g) : ℂ)) =
      fun x : m.positiveSingletons ↦
        (m.real {(x : PontryaginDual (Multiplicative G))} : ℂ) *
          ((x : PontryaginDual (Multiplicative G)) (Multiplicative.ofAdd g) : ℂ) := by
    ext x
    rw [Complex.real_smul, measureReal_def]
  rw [hterm, hsub]
  refine tsum_congr fun χ ↦ ?_
  by_cases hχ : χ ∈ m.positiveSingletons
  · simp [hχ]
  · have hm0 : m {χ} = 0 := by simpa [Measure.mem_positiveSingletons_iff] using hχ
    simp [hχ, measureReal_def, hm0]

private lemma exists_continuous_tsum_haarCharacterCMap {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {c : PontryaginDual (Multiplicative K) → ℝ} (hc_nonneg : ∀ γ, 0 ≤ c γ)
    (hc_sum : Summable c) :
    ∃ η : C(K, ℂ),
      (∀ z : K, η z = ∑' γ : PontryaginDual (Multiplicative K),
        (c γ : ℂ) * (γ (Multiplicative.ofAdd z) : ℂ)) ∧
      (∀ γ : PontryaginDual (Multiplicative K),
        TopologicalAddGroup.haarFourierCoeff η γ = (c γ : ℂ)) := by
  let F : PontryaginDual (Multiplicative K) → C(K, ℂ) := fun γ ↦
    (c γ : ℂ) • TopologicalAddGroup.haarCharacterCMap γ
  have hF_norm : ∀ γ, ‖F γ‖ ≤ c γ := fun γ ↦
    (ContinuousMap.norm_le _ (hc_nonneg γ)).2 fun z ↦ by
      simp [F, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg γ)]
  have hF_sum : Summable F :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_norm hc_sum)
  let η : C(K, ℂ) := ∑' γ, F γ
  refine ⟨η, fun z ↦ ?_, fun γ₀ ↦ ?_⟩
  · simpa [η, F] using ((ContinuousMap.evalCLM (R := ℂ) z).hasSum hF_sum.hasSum).tsum_eq.symm
  · let Llin : C(K, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ TopologicalAddGroup.haarFourierCoeff f γ₀
        map_add' := fun f₁ f₂ ↦ TopologicalAddGroup.haarFourierCoeff_add
          (f₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (f₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) γ₀
        map_smul' := fun a f ↦ by simp [TopologicalAddGroup.haarFourierCoeff_smul] }
    let L : C(K, ℂ) →L[ℂ] ℂ := Llin.mkContinuous 1 fun f ↦ by
      have h1 := TopologicalAddGroup.norm_haarFourierCoeff_le_integral_norm (f : K → ℂ) γ₀
      have h2 : ∫ x, ‖f x‖ ∂(TopologicalAddGroup.addHaarProb K) ≤ ‖f‖ :=
        calc ∫ x, ‖f x‖ ∂(TopologicalAddGroup.addHaarProb K)
            ≤ ∫ _x, ‖f‖ ∂(TopologicalAddGroup.addHaarProb K) :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
                (.of_forall fun x ↦ f.norm_coe_le_norm x)
          _ = ‖f‖ := by simp
      simpa [Llin] using h1.trans h2
    have hL := (L.hasSum hF_sum.hasSum).tsum_eq.symm
    change L η = (c γ₀ : ℂ)
    rw [hL, tsum_eq_single γ₀]
    · change TopologicalAddGroup.haarFourierCoeff
        ((c γ₀ : ℂ) • (TopologicalAddGroup.haarCharacterCMap γ₀ : K → ℂ)) γ₀ = (c γ₀ : ℂ)
      rw [TopologicalAddGroup.haarFourierCoeff_smul,
        TopologicalAddGroup.haarFourierCoeff_char_self, mul_one]
    · intro γ hne
      change TopologicalAddGroup.haarFourierCoeff
        ((c γ : ℂ) • (TopologicalAddGroup.haarCharacterCMap γ : K → ℂ)) γ₀ = 0
      rw [TopologicalAddGroup.haarFourierCoeff_smul,
        TopologicalAddGroup.haarFourierCoeff_char_of_ne hne, mul_zero]

/-- **Bochner–Wiener Decomposition on Discrete Abelian Groups**: every positive-definite function
`φ : G → ℂ` on an arbitrary discrete abelian group `G` splits as the pullback
`η ∘ AddBohrCompactification.of G` of a continuous function `η : C(AddBohrCompactification G, ℂ)`
whose Haar Fourier coefficients are nonnegative real and absolutely summable, plus a mean-null
function `ψ : ComplexUCB (Multiplicative G)`. -/
theorem exists_bohrContinuous_add_isMeanNull_of_isPositiveDefiniteSub
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {φ : G → ℂ} (hφ : IsPositiveDefiniteSub φ) :
    ∃ (η : C(AddBohrCompactification G, ℂ)) (ψ : ComplexUCB (Multiplicative G)),
      IsMeanNull ψ ∧
      (∀ g : G, φ g = η (AddBohrCompactification.of G g) +
        (ψ : Multiplicative G →ᵇ ℂ) (Multiplicative.ofAdd g)) ∧
      (∀ χ' : PontryaginDual (Multiplicative (AddBohrCompactification G)),
        0 ≤ (TopologicalAddGroup.haarFourierCoeff η χ').re ∧
        (TopologicalAddGroup.haarFourierCoeff η χ').im = 0) ∧
      Summable (fun χ' : PontryaginDual (Multiplicative (AddBohrCompactification G)) ↦
        ‖TopologicalAddGroup.haarFourierCoeff η χ'‖) := by
  -- Step 1: represent `φ` by its Bochner measure `σ` and split `σ = σ_at + σ_df`.
  let _ : MeasurableSpace (PontryaginDual (Multiplicative G)) :=
    borel (PontryaginDual (Multiplicative G))
  have _ : BorelSpace (PontryaginDual (Multiplicative G)) := ⟨rfl⟩
  obtain ⟨σ, hreg, hσ⟩ := (isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq φ).1 hφ
  set m := σ.toMeasure
  let σ_at : FiniteMeasure (PontryaginDual (Multiplicative G)) := ⟨m.atomicPart, inferInstance⟩
  let σ_df : FiniteMeasure (PontryaginDual (Multiplicative G)) := ⟨m.diffusePart, inferInstance⟩
  have hsum_meas : σ_at + σ_df = σ := by
    ext s
    exact congrArg (fun ν : Measure _ ↦ ν s) (Measure.atomicPart_add_diffusePart m)
  have hφ_split : ∀ g : G,
      φ g = σ_at.pontryaginMeasureTransform g + σ_df.pontryaginMeasureTransform g := fun g ↦ by
    rw [← hσ, ← hsum_meas, FiniteMeasure.pontryaginMeasureTransform_add]
    rfl
  -- Step 2: apply Discrete Wiener's Lemma to the diffuse component `σ_df`.
  have _ : σ_df.toMeasure.InnerRegular := innerRegular_diffusePart m
  have _ : NullSingletonClass σ_df.toMeasure := Measure.diffusePart_nullSingletonClass m
  let ψ : ComplexUCB (Multiplicative G) := pontryaginTransformUCB σ_df
  have hψ_null : IsMeanNull ψ := isMeanNull_pontryaginMeasureTransform_of_nullSingletonClass σ_df
  -- Step 3: assemble the atomic part as a convergent Haar character series on `bG`.
  let e := AddBohrCompactification.charEquiv G
  let c : PontryaginDual (Multiplicative (AddBohrCompactification G)) → ℝ :=
    fun χ' ↦ m.real {e χ'}
  have hc_nonneg : ∀ χ', 0 ≤ c χ' := fun _ ↦ measureReal_nonneg
  have hc_sum : Summable c := (summable_measureReal_singleton m).comp_injective e.injective
  obtain ⟨η, hη_eval, hη_coeff⟩ :=
    exists_continuous_tsum_haarCharacterCMap (K := AddBohrCompactification G) hc_nonneg hc_sum
  refine ⟨η, ψ, hψ_null, fun g ↦ ?_, fun χ' ↦ ?_, ?_⟩
  · rw [hφ_split g, pontryaginTransformUCB_apply, toAdd_ofAdd]
    congr 1
    have hat : σ_at.pontryaginMeasureTransform g =
        ∫ χ, (χ (Multiplicative.ofAdd g) : ℂ) ∂m.atomicPart :=
      σ_at.pontryaginMeasureTransform_apply g
    rw [hat, atomicPart_pontryaginMeasureTransform_eq_tsum m g,
      hη_eval (AddBohrCompactification.of G g)]
    symm
    have hterm : ∀ χ',
        (c χ' : ℂ) * (χ' (Multiplicative.ofAdd (AddBohrCompactification.of G g)) : ℂ) =
          (m.real {e χ'} : ℂ) * ((e χ') (Multiplicative.ofAdd g) : ℂ) := fun χ' ↦ by
      congr 2
      exact (AddBohrCompactification.charEquiv_apply χ' (Multiplicative.ofAdd g)).symm
    simp_rw [hterm]
    exact e.toEquiv.tsum_eq fun χ ↦ (m.real {χ} : ℂ) * (χ (Multiplicative.ofAdd g) : ℂ)
  · rw [hη_coeff χ']
    exact ⟨by simpa using hc_nonneg χ', by simp⟩
  · have hnorm_eq : (fun χ' ↦ ‖TopologicalAddGroup.haarFourierCoeff η χ'‖) = c := by
      ext χ'
      rw [hη_coeff χ', Complex.norm_real, Real.norm_of_nonneg (hc_nonneg χ')]
    rw [hnorm_eq]
    exact hc_sum

end BochnerWiener

/-! ### Mean autocorrelation positivity -/

section MeanAutocorrelationPositivity

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Mean autocorrelation positivity**: for any bounded real function `f : UCB (Multiplicative G)`
and any left-invariant mean `μ` on `Multiplicative G`, the mean self-correlation
`g ↦ (UCB.meanCorr μ f f) (ofAdd g)` is positive definite on `G`. -/
theorem isPositiveDefiniteSub_meanCorr_self {μ : Mean (Multiplicative G)} (hμ : μ.IsLeftInvariant)
    (f : UCB (Multiplicative G)) :
    IsPositiveDefiniteSub (fun g : G ↦
      ((UCB.meanCorr μ f f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) : ℂ)) := by
  refine isPositiveDefiniteSub_iff_forall_sum_nonneg.2 fun n c v ↦ ?_
  -- Step 1: form the linear combination `h` of translates of `f` and expand `|h|^2`.
  let h : ComplexUCB (Multiplicative G) :=
    ∑ i : Fin n, c i • ComplexUCB.leftTranslation (Multiplicative.ofAdd (-v i))
      (ComplexUCB.ofReal f)
  have hnonneg : 0 ≤ ComplexUCB.normUCB h ^ 2 := UCB.le_def.2 fun _ ↦ by simp
  have hlt_apply (a : G) (x : Multiplicative G) :
      (UCB.leftTranslation (Multiplicative.ofAdd (-a)) f : Multiplicative G →ᵇ ℝ) x =
        (f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd a * x) := by
    rw [UCB.leftTranslation_apply, ofAdd_neg, inv_inv]
  have hclt_apply (a : G) (x : Multiplicative G) :
      (ComplexUCB.leftTranslation (Multiplicative.ofAdd (-a)) (ComplexUCB.ofReal f) :
        Multiplicative G →ᵇ ℂ) x =
        ((f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd a * x) : ℂ) := by
    rw [ComplexUCB.leftTranslation_apply, ComplexUCB.ofReal_apply, ofAdd_neg, inv_inv]
  have hsq_eq : ComplexUCB.ofReal (ComplexUCB.normUCB h ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (c i * conj (c j)) • ComplexUCB.ofReal
          (UCB.leftTranslation (Multiplicative.ofAdd (-v i)) f *
            UCB.leftTranslation (Multiplicative.ofAdd (-v j)) f) := ComplexUCB.ext fun x ↦ by
    have hval : (h : Multiplicative G →ᵇ ℂ) x =
        ∑ i : Fin n, c i * ((f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (v i) * x) : ℂ) := by
      simp only [h, AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum, Finset.sum_apply,
        SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hclt_apply]
    have hlhs : (ComplexUCB.ofReal (ComplexUCB.normUCB h ^ 2) : Multiplicative G →ᵇ ℂ) x =
        (h : Multiplicative G →ᵇ ℂ) x * conj ((h : Multiplicative G →ᵇ ℂ) x) := by
      rw [ComplexUCB.ofReal_apply]
      have hsq : ((ComplexUCB.normUCB h ^ 2 : UCB (Multiplicative G)) : Multiplicative G →ᵇ ℝ) x =
          ‖(h : Multiplicative G →ᵇ ℂ) x‖ ^ 2 := by simp
      rw [hsq, Complex.mul_conj', Complex.ofReal_pow]
    have hrhs : ((∑ i : Fin n, ∑ j : Fin n,
        (c i * conj (c j)) • ComplexUCB.ofReal
          (UCB.leftTranslation (Multiplicative.ofAdd (-v i)) f *
            UCB.leftTranslation (Multiplicative.ofAdd (-v j)) f) :
          ComplexUCB (Multiplicative G)) : Multiplicative G →ᵇ ℂ) x =
        ∑ i : Fin n, ∑ j : Fin n,
          (c i * conj (c j)) *
            (((f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (v i) * x) : ℂ) *
              ((f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (v j) * x) : ℂ)) := by
      simp only [AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum, Finset.sum_apply,
        SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ComplexUCB.ofReal_apply, MulMemClass.coe_mul, FunLike.coe_mul,
        Pi.mul_apply, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hlt_apply, hlt_apply]
    rw [hlhs, hrhs, hval, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [map_mul, Complex.conj_ofReal]
      ring
  -- Step 2: rewrite each product as a left translate and apply positivity and left-invariance.
  have hshift (i j : Fin n) :
      UCB.leftTranslation (Multiplicative.ofAdd (-v i)) f *
          UCB.leftTranslation (Multiplicative.ofAdd (-v j)) f =
        UCB.leftTranslation (Multiplicative.ofAdd (-v i))
          (f * UCB.leftTranslation (Multiplicative.ofAdd (v i - v j)) f) := UCB.ext fun x ↦ by
    have hmul : (Multiplicative.ofAdd (v i - v j))⁻¹ * (Multiplicative.ofAdd (v i) * x) =
        Multiplicative.ofAdd (v j) * x := by
      apply Multiplicative.toAdd.injective
      change -(v i - v j) + (v i + x.toAdd) = v j + x.toAdd
      abel
    simp only [MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply,
      UCB.leftTranslation_apply, ofAdd_neg, inv_inv, hmul]
  have h0 : 0 ≤ μ.toComplexMean (ComplexUCB.ofReal (ComplexUCB.normUCB h ^ 2)) :=
    μ.toComplexMean.map_nonneg hnonneg
  rw [hsq_eq, map_sum] at h0
  refine le_of_le_of_eq h0 (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, ComplexMean.apply_ofReal, Mean.toMean_toComplexMean, hshift i j,
    hμ.apply_leftTranslation, UCB.meanCorr_apply]

/-- Mean convolution `UCB.meanConv μ f (UCB.invComp f)` is positive definite for every bounded real
function `f` and left-invariant mean `μ`. -/
theorem isPositiveDefiniteSub_meanConv_invComp {μ : Mean (Multiplicative G)}
    (hμ : μ.IsLeftInvariant) (f : UCB (Multiplicative G)) :
    IsPositiveDefiniteSub (fun g : G ↦
      ((UCB.meanConv μ f (UCB.invComp f) : Multiplicative G →ᵇ ℝ)
        (Multiplicative.ofAdd g) : ℂ)) := by
  simpa [UCB.meanConv_eq_meanCorr_invComp] using isPositiveDefiniteSub_meanCorr_self hμ f

/-- **Mean autocorrelation positivity for set indicators**: for any subset `B : Set G` of a discrete
abelian group `G` and any left-invariant mean `μ` on `Multiplicative G`, the mean convolution
`UCB.meanConv μ (UCB.addIndicator B) (UCB.addIndicator (-B))` is positive definite on `G`. -/
theorem isPositiveDefiniteSub_meanConv_indicator_neg {μ : Mean (Multiplicative G)}
    (hμ : μ.IsLeftInvariant) (B : Set G) :
    IsPositiveDefiniteSub (fun g : G ↦
      ((UCB.meanConv μ (UCB.addIndicator B) (UCB.addIndicator (-B)) : Multiplicative G →ᵇ ℝ)
        (Multiplicative.ofAdd g) : ℂ)) := by
  have h := isPositiveDefiniteSub_meanConv_invComp hμ (UCB.addIndicator B)
  rwa [UCB.invComp_addIndicator] at h

end MeanAutocorrelationPositivity

/-! ### Concrete `[Nontrivial]` witnesses and sharpness examples on `ℤ` -/

section IntegerWitnesses

/-- Positive witness: on the nontrivial infinite group `ℤ`, the indicator `1_{0}` is mean-null. -/
theorem isMeanNull_addIndicator_singleton_zero_int :
    IsMeanNull (ComplexUCB.ofReal (UCB.addIndicator ({0} : Set ℤ))) := by
  have hset : (Multiplicative.toAdd ⁻¹' ({0} : Set ℤ)) = {(1 : Multiplicative ℤ)} := by
    ext x
    exact ⟨fun h ↦ by simpa using congrArg Multiplicative.ofAdd h,
      fun h ↦ by rw [Set.mem_singleton_iff] at h; subst h; rfl⟩
  rw [UCB.addIndicator_def, hset]
  exact isMeanNull_indicator_singleton_of_infinite (1 : Multiplicative ℤ)

/-- Negative witness: on `Multiplicative ℤ`, the constant function `1` is not mean-null. -/
theorem not_isMeanNull_one_int : ¬ IsMeanNull (1 : ComplexUCB (Multiplicative ℤ)) :=
  not_isMeanNull_one

/-- Active Bohr–null decomposition witness on `ℤ`: the constant function `1` is positive definite
with purely Bohr-continuous decomposition `η = 1`, `ψ = 0`, and nonnegative summable Haar Fourier
spectrum supported at the trivial character. -/
theorem isPositiveDefiniteSub_one_and_bohrDecomp_int :
    IsPositiveDefiniteSub (fun _ : ℤ ↦ (1 : ℂ)) ∧
      IsMeanNull (0 : ComplexUCB (Multiplicative ℤ)) ∧
      (∀ g : ℤ, (1 : ℂ) = (1 : C(AddBohrCompactification ℤ, ℂ)) (AddBohrCompactification.of ℤ g) +
        ((0 : ComplexUCB (Multiplicative ℤ)) : Multiplicative ℤ →ᵇ ℂ) (Multiplicative.ofAdd g)) ∧
      (∀ χ' : PontryaginDual (Multiplicative (AddBohrCompactification ℤ)),
        0 ≤ (TopologicalAddGroup.haarFourierCoeff
            (1 : C(AddBohrCompactification ℤ, ℂ)) χ').re ∧
        (TopologicalAddGroup.haarFourierCoeff
            (1 : C(AddBohrCompactification ℤ, ℂ)) χ').im = 0) ∧
      Summable (fun χ' : PontryaginDual (Multiplicative (AddBohrCompactification ℤ)) ↦
        ‖TopologicalAddGroup.haarFourierCoeff (1 : C(AddBohrCompactification ℤ, ℂ)) χ'‖) := by
  classical
  have h1_char : ((1 : C(AddBohrCompactification ℤ, ℂ)) : AddBohrCompactification ℤ → ℂ) =
      TopologicalAddGroup.haarCharacterCMap (1 : PontryaginDual (Multiplicative
        (AddBohrCompactification ℤ))) := by
    ext z
    simp
  have hcoeff (χ' : PontryaginDual (Multiplicative (AddBohrCompactification ℤ))) :
      TopologicalAddGroup.haarFourierCoeff (1 : C(AddBohrCompactification ℤ, ℂ)) χ' =
        if χ' = 1 then 1 else 0 := by
    rw [h1_char]
    by_cases h : χ' = 1
    · subst h
      simp
    · rw [ite_eq_right_iff.2 fun hc ↦ (h hc).elim]
      exact TopologicalAddGroup.haarFourierCoeff_char_of_ne (Ne.symm h)
  refine ⟨isPositiveDefiniteSub_const zero_le_one, isMeanNull_zero, fun _ ↦ by simp,
    fun χ' ↦ ?_, ?_⟩
  · rw [hcoeff χ']
    split_ifs <;> simp
  · refine summable_of_ne_finset_zero (s := {(1 : PontryaginDual (Multiplicative
      (AddBohrCompactification ℤ)))}) fun χ' hχ' ↦ ?_
    have hne : χ' ≠ 1 := by simpa using hχ'
    rw [hcoeff χ', ite_eq_right_iff.2 fun hc ↦ (hne hc).elim, norm_zero]

private lemma isPositiveDefiniteSub_diracZero_int :
    IsPositiveDefiniteSub (fun n : ℤ ↦ if n = 0 then (1 : ℂ) else 0) := by
  refine isPositiveDefiniteSub_iff_forall_sum_nonneg.2 fun n c v ↦ ?_
  let S : Finset ℤ := Finset.univ.image v
  have hdisj : (S : Set ℤ).PairwiseDisjoint
      (fun a : ℤ ↦ Finset.univ.filter (fun i : Fin n ↦ v i = a)) := fun a _ b _ hab ↦
    Finset.disjoint_left.2 fun i hi1 hi2 ↦
      hab ((Finset.mem_filter.1 hi1).2.symm.trans (Finset.mem_filter.1 hi2).2)
  have hdom : S.biUnion (fun a ↦ Finset.univ.filter (fun i : Fin n ↦ v i = a)) = Finset.univ := by
    ext i
    simp [S]
  have hrewrite : (∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * (if v i - v j = 0 then (1 : ℂ) else 0)) =
      ∑ a ∈ S, ((‖∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = a), c i‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ a ∈ S,
        ((‖∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = a), c i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = a),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ v j = a), c i * conj (c j) := fun a _ ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hterm]
    have hinner : ∀ a ∈ S, ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = a),
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ v j = a), c i * conj (c j)) =
          ∑ j : Fin n, c i * conj (c j) * (if v i - v j = 0 then (1 : ℂ) else 0) := by
      intro a _ i hi
      have hvi : v i = a := (Finset.mem_filter.1 hi).2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hvj : v j = a
      · simp only [hvi, hvj, sub_self, ↓reduceIte, mul_one]
      · have hsub : v i - v j ≠ 0 := by omega
        simp only [hvj, ↓reduceIte, hsub, mul_zero]
    calc (∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * (if v i - v j = 0 then (1 : ℂ) else 0))
        = ∑ i ∈ S.biUnion (fun a ↦ Finset.univ.filter (fun i : Fin n ↦ v i = a)),
            ∑ j : Fin n, c i * conj (c j) * (if v i - v j = 0 then (1 : ℂ) else 0) := by
          rw [hdom]
      _ = ∑ a ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = a),
            ∑ j : Fin n, c i * conj (c j) * (if v i - v j = 0 then (1 : ℂ) else 0) :=
          Finset.sum_biUnion hdisj
      _ = ∑ a ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = a),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ v j = a), c i * conj (c j) :=
          Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun i hi ↦ (hinner a ha i hi).symm
  rw [hrewrite]
  exact Finset.sum_nonneg fun a _ ↦
    Complex.nonneg_iff.2 ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, by rw [Complex.ofReal_im]⟩

/-- Active purely mean-null positive-definite witness on `ℤ`: the Kronecker delta `δ_0` is positive
definite and decomposes with `η = 0` and nonzero mean-null part `ψ = 1_{0}`. -/
theorem isPositiveDefiniteSub_diracZero_and_nullDecomp_int :
    IsPositiveDefiniteSub (fun n : ℤ ↦ if n = 0 then (1 : ℂ) else 0) ∧
      IsMeanNull (ComplexUCB.ofReal (UCB.addIndicator ({0} : Set ℤ))) ∧
      ComplexUCB.ofReal (UCB.addIndicator ({0} : Set ℤ)) ≠ 0 ∧
      (∀ g : ℤ, (if g = 0 then (1 : ℂ) else 0) =
        (0 : C(AddBohrCompactification ℤ, ℂ)) (AddBohrCompactification.of ℤ g) +
          ((ComplexUCB.ofReal (UCB.addIndicator ({0} : Set ℤ))) :
            Multiplicative ℤ →ᵇ ℂ) (Multiplicative.ofAdd g)) := by
  have hne : ComplexUCB.ofReal (UCB.addIndicator ({0} : Set ℤ)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : ComplexUCB (Multiplicative ℤ) ↦
      (f : Multiplicative ℤ →ᵇ ℂ) (Multiplicative.ofAdd (0 : ℤ))) h
    simp at h0
  refine ⟨isPositiveDefiniteSub_diracZero_int, isMeanNull_addIndicator_singleton_zero_int,
    hne, fun g ↦ ?_⟩
  by_cases hg : g = 0 <;> simp [hg]

/-- Sharpness witness for Discrete Wiener's Lemma: the Dirac point mass at `1` on
`PontryaginDual (Multiplicative ℤ)` is finite and inner regular, fails `NullSingletonClass`, and
has Fourier–Stieltjes transform `1`, which is not mean-null. -/
theorem not_isMeanNull_pontryaginTransformUCB_dirac_int :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℤ)) :=
      borel (PontryaginDual (Multiplicative ℤ))
    have _ : BorelSpace (PontryaginDual (Multiplicative ℤ)) := ⟨rfl⟩
    let δ : FiniteMeasure (PontryaginDual (Multiplicative ℤ)) :=
      ⟨Measure.dirac (1 : PontryaginDual (Multiplicative ℤ)), inferInstance⟩
    δ.toMeasure.InnerRegular ∧ ¬ NullSingletonClass δ.toMeasure ∧
      ¬ IsMeanNull (pontryaginTransformUCB δ) := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℤ)) :=
    borel (PontryaginDual (Multiplicative ℤ))
  have _ : BorelSpace (PontryaginDual (Multiplicative ℤ)) := ⟨rfl⟩
  let δ : FiniteMeasure (PontryaginDual (Multiplicative ℤ)) :=
    ⟨Measure.dirac (1 : PontryaginDual (Multiplicative ℤ)), inferInstance⟩
  have hreg : δ.toMeasure.InnerRegular := by
    refine ⟨fun U hU r hr ↦ ?_⟩
    by_cases h1 : (1 : PontryaginDual (Multiplicative ℤ)) ∈ U
    · refine ⟨{1}, singleton_subset_iff.2 h1, isCompact_singleton, ?_⟩
      simpa [δ, h1] using hr
    · exfalso
      have h0 : δ.toMeasure U = 0 := by simp [δ, Measure.dirac_apply' _ hU, h1]
      rw [h0] at hr
      exact not_lt_zero hr
  have hnot_null : ¬ NullSingletonClass δ.toMeasure := fun h ↦ by
    have h0 := @measure_singleton _ _ δ.toMeasure h 1
    simp [δ] at h0
  have htr : pontryaginTransformUCB δ = (1 : ComplexUCB (Multiplicative ℤ)) :=
    ComplexUCB.ext fun x ↦ by
      rw [pontryaginTransformUCB_apply]
      simp [δ]
  exact ⟨hreg, hnot_null, htr ▸ not_isMeanNull_one_int⟩

end IntegerWitnesses

end TopologicalGroup
