/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Boundary Polydisk Hardy Hilbert Spaces and $H^1(\mathbb{D})$ Boundary Characterization

Develops the boundary Fourier theory of `UnitAddTorus.PolydiskHardySpace d` on `UnitAddTorus d`
with normalized Haar probability measure `UnitAddTorus.torusMeasure d`, its interior power series
extension to the open unit polydisk $\{z : d \to \mathbb{C} \mid \forall i,\, \|z_i\| < 1\}$, and
the Poisson / F. and M. Riesz boundary Fourier characterization of `Complex.DiskHardySpace 1`.

## Main declarations

* `UnitAddTorus.torusMeasure`, `UnitAddTorus.instIsProbabilityMeasureTorusMeasure`,
  `UnitAddTorus.hardySubmodule`, `UnitAddTorus.PolydiskHardySpace`,
  `UnitAddTorus.isClosed_hardySubmodule`, `UnitAddTorus.instCompleteSpacePolydiskHardySpace`,
  `UnitAddTorus.mFourierBasis_natCast_mem_hardySubmodule`, `UnitAddTorus.mem_hardySubmodule_iff`,
  `UnitAddTorus.mFourierLp_natCast_smul_mem_hardySubmodule`,
  `UnitAddTorus.multiplicationOperator_mFourierLp_natCast_mem_hardySubmodule`.
* `UnitAddTorus.hardyBasis`, `UnitAddTorus.coe_hardyBasis`,
  `UnitAddTorus.instSeparableSpacePolydiskHardySpace`, `UnitAddTorus.hardyBasis_repr`,
  `UnitAddTorus.PolydiskHardySpace.mFourierCoeff_eq_zero_of_neg`,
  `UnitAddTorus.PolydiskHardySpace.norm_mFourierCoeff_le`,
  `UnitAddTorus.hardyBasis_repr_orthogonalProjectionOnto`,
  `UnitAddTorus.mFourierCoeff_hardySubmodule_starProjection`,
  `UnitAddTorus.mFourierBasis_neg_one_zero_notMem_hardySubmodule`,
  `UnitAddTorus.hardySubmodule_fin_two_lt_top`.
* `UnitAddTorus.PolydiskHardySpace.diskFunction`, `UnitAddTorus.PolydiskHardySpace.szegoKernelSeq`,
  `UnitAddTorus.PolydiskHardySpace.norm_sq_szegoKernelSeq`,
  `UnitAddTorus.PolydiskHardySpace.summable_norm_repr_mul_prod_pow`,
  `UnitAddTorus.PolydiskHardySpace.hasSum_diskFunction`,
  `UnitAddTorus.PolydiskHardySpace.norm_diskFunction_le`, `UnitAddTorus.PolydiskHardySpace.evalCLM`,
  `UnitAddTorus.PolydiskHardySpace.ext_of_diskFunction_eq`.
* `Complex.DiskHardySpace.fourierCoeff_boundaryLp_neg`,
  `Complex.DiskHardySpace.mem_range_boundaryLp_one_iff`,
  `Complex.DiskHardySpace.existsUnique_boundaryLp_one_eq`,
  `Complex.DiskHardySpace.eq_const_of_ae_im_eq_zero_of_mem_range_boundaryLp_one`.

## References

* Shunhua Sun, Anjian Xu, *Characterizations of functions in wandering subspaces of the Bergman
  Shift via the Hardy space of the Bidisc*, arXiv:2209.08981 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### Part 1: Boundary Polydisk Hardy Hilbert Space (`namespace UnitAddTorus`) -/

namespace UnitAddTorus

section TorusMeasureAndFourier

/-- Normalized product Haar probability measure on `UnitAddTorus d`, definitionally equal to the
measure underlying `UnitAddTorus.mFourierBasis` and `UnitAddTorus.mFourierLp`. -/
abbrev torusMeasure (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ : d ↦ AddCircle.haarAddCircle

/-- Normalized product Haar measure on `UnitAddTorus d` is a probability measure. -/
instance instIsProbabilityMeasureTorusMeasure (d : Type*) [Fintype d] :
    IsProbabilityMeasure (torusMeasure d) := inferInstance

variable {d : Type*} [Fintype d]

/-- Definitional integral formula for `UnitAddTorus.mFourierCoeff` with respect to
`UnitAddTorus.torusMeasure`. -/
theorem mFourierCoeff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus d → E) (n : d → ℤ) :
    mFourierCoeff f n = ∫ t, mFourier (-n) t • f t ∂torusMeasure d := rfl

private lemma mFourierBasis_repr_torus (f : Lp ℂ 2 (torusMeasure d)) (n : d → ℤ) :
    (mFourierBasis (d := d)).repr f n = mFourierCoeff (f : UnitAddTorus d → ℂ) n :=
  mFourierBasis_repr f n

/-- Functions agreeing almost everywhere with respect to `torusMeasure d` have identical
multivariate Fourier coefficients. -/
theorem mFourierCoeff_congr_ae_torusMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus d → E} (h : f =ᵐ[torusMeasure d] g) (n : d → ℤ) :
    mFourierCoeff f n = mFourierCoeff g n :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Heterogeneous `Lp` multiplication by `mFourierLp ∞ n` acts pointwise almost everywhere by
multiplying with `mFourier n`. -/
theorem coeFn_mFourierLp_smul {p : ℝ≥0∞} (n : d → ℤ) (f : Lp ℂ p (torusMeasure d)) :
    ⇑(mFourierLp ∞ n • f : Lp ℂ p (torusMeasure d)) =ᵐ[torusMeasure d]
      fun x ↦ mFourier n x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := p) (mFourierLp ∞ n) f,
    coeFn_mFourierLp (d := d) ∞ n] with x h hn
  rw [h, Pi.smul_apply', hn, smul_eq_mul]

/-- Multiplying an `Lᵖ` function on `UnitAddTorus d` by `mFourierLp ∞ n` shifts its multivariate
Fourier coefficients by `n`. -/
@[simp]
theorem mFourierCoeff_mFourierLp_smul {p : ℝ≥0∞} (n : d → ℤ)
    (f : Lp ℂ p (torusMeasure d)) (m : d → ℤ) :
    mFourierCoeff (mFourierLp ∞ n • f : Lp ℂ p (torusMeasure d)) m =
      mFourierCoeff f (m - n) := by
  rw [mFourierCoeff_congr_ae_torusMeasure (coeFn_mFourierLp_smul n f),
    mFourierCoeff_def, mFourierCoeff_def]
  refine congrArg (integral _) (funext fun x ↦ ?_)
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mFourier_add,
    show -m + n = -(m - n) by ext i; simp [sub_eq_add_neg, add_comm]]

end TorusMeasureAndFourier

section HardySubmoduleAndBasis

/-- The closed complex subspace of `Lp ℂ 2 (torusMeasure d)` generated by the nonnegative
multi-index Fourier modes `α ↦ mFourierBasis (fun i ↦ (α i : ℤ))` for `α : d → ℕ`. -/
def hardySubmodule (d : Type*) [Fintype d] : Submodule ℂ (Lp ℂ 2 (torusMeasure d)) :=
  (Submodule.span ℂ (Set.range (fun α : d → ℕ ↦
    mFourierBasis (d := d) (fun i ↦ (α i : ℤ))))).topologicalClosure

/-- The boundary polydisk Hardy Hilbert space $H^2(\mathbb{T}^d)$, equipped with the norm and
inner product inherited from `Lp ℂ 2 (torusMeasure d)`. -/
abbrev PolydiskHardySpace (d : Type*) [Fintype d] := ↥(hardySubmodule d)

/-- Definitional characterization of `UnitAddTorus.hardySubmodule` as the topological closure of
the complex span of nonnegative multi-index Fourier modes. -/
theorem hardySubmodule_def (d : Type*) [Fintype d] :
    hardySubmodule d =
      (Submodule.span ℂ (Set.range (fun α : d → ℕ ↦
        mFourierBasis (d := d) (fun i ↦ (α i : ℤ))))).topologicalClosure := by rfl

/-- The boundary polydisk Hardy submodule is norm-closed in `Lp ℂ 2 (torusMeasure d)`. -/
theorem isClosed_hardySubmodule (d : Type*) [Fintype d] :
    IsClosed (hardySubmodule d : Set (Lp ℂ 2 (torusMeasure d))) :=
  Submodule.isClosed_topologicalClosure _

/-- `PolydiskHardySpace d` is a complete complex Hilbert space. -/
instance instCompleteSpacePolydiskHardySpace (d : Type*) [Fintype d] :
    CompleteSpace (PolydiskHardySpace d) :=
  (isClosed_hardySubmodule d).completeSpace_coe

/-- Every nonnegative multi-index Fourier mode belongs to `hardySubmodule d`. -/
theorem mFourierBasis_natCast_mem_hardySubmodule {d : Type*} [Fintype d] (α : d → ℕ) :
    mFourierBasis (d := d) (fun i ↦ (α i : ℤ)) ∈ hardySubmodule d :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, rfl⟩)

/-- **Fourier support characterization of $H^2(\mathbb{T}^d)$**: an element `f` of
`Lp ℂ 2 (torusMeasure d)` belongs to `hardySubmodule d` if and only if every Fourier coefficient
with at least one negative coordinate vanishes. -/
theorem mem_hardySubmodule_iff {d : Type*} [Fintype d] (f : Lp ℂ 2 (torusMeasure d)) :
    f ∈ hardySubmodule d ↔
      ∀ n : d → ℤ, (∃ i, n i < 0) → mFourierCoeff (f : UnitAddTorus d → ℂ) n = 0 := by
  refine ⟨fun hf n ⟨i, hi⟩ ↦ ?_, fun hf ↦ ?_⟩
  · let c := innerSL ℂ (mFourierBasis (d := d) n)
    have hle : hardySubmodule d ≤ c.ker := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) c.isClosed_ker
      rintro _ ⟨α, rfl⟩
      have hne : n ≠ fun j ↦ (α j : ℤ) := fun h ↦ by have hi' := congrFun h i; omega
      exact (orthonormal_iff_ite.mp (mFourierBasis (d := d)).orthonormal n _).trans
        (ite_eq_right hne)
    have hker : (mFourierBasis (d := d)).repr f n = 0 := by
      simpa only [LinearMap.mem_ker, c, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        ← HilbertBasis.repr_apply_apply] using hle hf
    rwa [mFourierBasis_repr_torus] at hker
  · refine (isClosed_hardySubmodule d).mem_of_tendsto ((mFourierBasis (d := d)).hasSum_repr f)
      (Eventually.of_forall fun s ↦ (hardySubmodule d).sum_mem fun n _ ↦ ?_)
    by_cases hn : ∀ i, 0 ≤ n i
    · rw [← (funext fun i ↦ Int.toNat_of_nonneg (hn i) :
        (fun i ↦ (((n i).toNat : ℕ) : ℤ)) = n)]
      exact (hardySubmodule d).smul_mem _
        (mFourierBasis_natCast_mem_hardySubmodule fun i ↦ (n i).toNat)
    · push Not at hn
      rw [mFourierBasis_repr_torus, hf n hn, zero_smul]
      exact (hardySubmodule d).zero_mem

/-- Pointwise `Lp` multiplication by a nonnegative multi-index Fourier monomial preserves
`hardySubmodule d`. -/
theorem mFourierLp_natCast_smul_mem_hardySubmodule {d : Type*} [Fintype d] (α : d → ℕ)
    {f : Lp ℂ 2 (torusMeasure d)} (hf : f ∈ hardySubmodule d) :
    (mFourierLp ∞ (fun i ↦ (α i : ℤ)) • f : Lp ℂ 2 (torusMeasure d)) ∈ hardySubmodule d := by
  rw [mem_hardySubmodule_iff] at hf ⊢
  rintro n ⟨i, hi⟩
  rw [mFourierCoeff_mFourierLp_smul]
  exact hf (n - fun j ↦ (α j : ℤ)) ⟨i, by simp only [Pi.sub_apply]; omega⟩

/-- Applying `Lp.multiplicationOperator` with a nonnegative multi-index Fourier monomial preserves
`hardySubmodule d`. -/
theorem multiplicationOperator_mFourierLp_natCast_mem_hardySubmodule {d : Type*} [Fintype d]
    (α : d → ℕ) {f : Lp ℂ 2 (torusMeasure d)} (hf : f ∈ hardySubmodule d) :
    Lp.multiplicationOperator (mFourierLp ∞ (fun i ↦ (α i : ℤ))) f ∈ hardySubmodule d := by
  rw [Lp.multiplicationOperator_apply]
  exact mFourierLp_natCast_smul_mem_hardySubmodule α hf

private def hardyMode {d : Type*} [Fintype d] (α : d → ℕ) : PolydiskHardySpace d :=
  ⟨mFourierBasis (fun i ↦ (α i : ℤ)), mFourierBasis_natCast_mem_hardySubmodule α⟩

private theorem coe_hardyMode {d : Type*} [Fintype d] (α : d → ℕ) :
    (hardyMode α : Lp ℂ 2 (torusMeasure d)) = mFourierBasis (fun i ↦ (α i : ℤ)) := rfl

private theorem orthonormal_hardyMode (d : Type*) [Fintype d] :
    Orthonormal ℂ (hardyMode (d := d)) :=
  ((hardySubmodule d).subtypeₗᵢ.orthonormal_comp_iff).mp <|
    (mFourierBasis (d := d)).orthonormal.comp (fun α : d → ℕ ↦ fun i ↦ (α i : ℤ))
      (fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i))

private theorem orthogonal_span_hardyMode_eq_bot (d : Type*) [Fintype d] :
    (Submodule.span ℂ (Set.range (hardyMode (d := d))))ᗮ = ⊥ := by
  refine le_antisymm (fun x hx ↦ Subtype.ext ?_) bot_le
  simp only [Submodule.coe_zero]
  refine (mFourierBasis (d := d)).repr.injective ?_
  rw [map_zero]
  refine lp.ext (funext fun n ↦ ?_)
  simp only [FunLike.coe_zero, Pi.zero_apply, mFourierBasis_repr_torus]
  by_cases hn : ∀ i, 0 ≤ n i
  · let α : d → ℕ := fun i ↦ (n i).toNat
    have hα : (fun i ↦ (α i : ℤ)) = n := funext fun i ↦ Int.toNat_of_nonneg (hn i)
    rw [← hα, ← mFourierBasis_repr_torus, HilbertBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal _ _).mp hx (hardyMode α) (Submodule.subset_span ⟨α, rfl⟩)
  · push Not at hn
    exact (mem_hardySubmodule_iff x.val).mp x.property n hn

/-- The `(d → ℕ)`-indexed orthonormal monomial Hilbert basis of `PolydiskHardySpace d`. -/
def hardyBasis (d : Type*) [Fintype d] : HilbertBasis (d → ℕ) ℂ (PolydiskHardySpace d) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hardyMode d) (orthogonal_span_hardyMode_eq_bot d)

private theorem hardyBasis_apply {d : Type*} [Fintype d] (α : d → ℕ) :
    hardyBasis d α = hardyMode α :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) α

/-- Coercing `hardyBasis d α` to ambient `L²` recovers `mFourierBasis (fun i ↦ (α i : ℤ))`. -/
@[simp]
theorem coe_hardyBasis {d : Type*} [Fintype d] (α : d → ℕ) :
    (hardyBasis d α : Lp ℂ 2 (torusMeasure d)) = mFourierBasis (fun i ↦ (α i : ℤ)) := by
  rw [hardyBasis_apply, coe_hardyMode]

/-- `PolydiskHardySpace d` is nontrivial for every finite index type `d`. -/
instance instNontrivialPolydiskHardySpace (d : Type*) [Fintype d] :
    Nontrivial (PolydiskHardySpace d) :=
  ⟨⟨hardyBasis d 0, 0, fun h ↦ by
    have hnorm := congrArg norm h
    rw [(hardyBasis d).orthonormal.1 0, norm_zero] at hnorm
    exact one_ne_zero hnorm⟩⟩

/-- `PolydiskHardySpace d` is a separable complex Hilbert space for every finite index type `d`. -/
instance instSeparableSpacePolydiskHardySpace (d : Type*) [Fintype d] :
    TopologicalSpace.SeparableSpace (PolydiskHardySpace d) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure (Submodule.span ℂ (Set.range (hardyBasis d)) : Set (PolydiskHardySpace d)) =
      Set.univ := by
    rw [← Submodule.topologicalClosure_coe, (hardyBasis d).dense_span, Submodule.top_coe]
  exact hcl ▸ ((Set.countable_range (hardyBasis d)).isSeparable.span (R := ℂ)).closure

/-- Coordinates in `hardyBasis d` coincide with nonnegative ambient Fourier coefficients. -/
theorem hardyBasis_repr {d : Type*} [Fintype d] (f : PolydiskHardySpace d) (α : d → ℕ) :
    (hardyBasis d).repr f α =
      mFourierCoeff (f : UnitAddTorus d → ℂ) (fun i ↦ (α i : ℤ)) := by
  rw [HilbertBasis.repr_apply_apply, ← (hardySubmodule d).subtypeₗᵢ.inner_map_map]
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_hardyBasis,
    ← HilbertBasis.repr_apply_apply]
  exact mFourierBasis_repr_torus f.val (fun i ↦ (α i : ℤ))

/-- Orthogonal projection onto `hardySubmodule d` preserves every nonnegative Fourier
coefficient. -/
theorem hardyBasis_repr_orthogonalProjectionOnto {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (torusMeasure d)) (α : d → ℕ) :
    (hardyBasis d).repr ((hardySubmodule d).orthogonalProjectionOnto f) α =
      mFourierCoeff (f : UnitAddTorus d → ℂ) (fun i ↦ (α i : ℤ)) := by
  rw [HilbertBasis.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    coe_hardyBasis, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr_torus]

/-- Every Fourier coefficient of `f : PolydiskHardySpace d` at a multi-index with a negative
coordinate vanishes. -/
theorem PolydiskHardySpace.mFourierCoeff_eq_zero_of_neg {d : Type*} [Fintype d]
    (f : PolydiskHardySpace d) {n : d → ℤ} (hn : ∃ i, n i < 0) :
    mFourierCoeff (f : UnitAddTorus d → ℂ) n = 0 :=
  (mem_hardySubmodule_iff f.val).mp f.property n hn

/-- Every nonnegative Fourier coefficient of `f : PolydiskHardySpace d` has modulus at most
`‖f‖`. -/
theorem PolydiskHardySpace.norm_mFourierCoeff_le {d : Type*} [Fintype d]
    (f : PolydiskHardySpace d) (α : d → ℕ) :
    ‖mFourierCoeff (f : UnitAddTorus d → ℂ) (fun i ↦ (α i : ℤ))‖ ≤ ‖f‖ := by
  rw [← hardyBasis_repr, ← (hardyBasis d).repr.norm_map f]
  exact lp.norm_apply_le_norm two_ne_zero _ α

/-- Orthogonal projection `(hardySubmodule d).starProjection` retains Fourier coefficients with
all coordinates nonnegative and annihilates all others. -/
@[simp]
theorem mFourierCoeff_hardySubmodule_starProjection {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (torusMeasure d)) (n : d → ℤ) :
    mFourierCoeff ((hardySubmodule d).starProjection f : UnitAddTorus d → ℂ) n =
      if ∀ i, 0 ≤ n i then mFourierCoeff (f : UnitAddTorus d → ℂ) n else 0 := by
  rw [← Submodule.coe_orthogonalProjectionOnto_apply]
  split_ifs with hn
  · rw [← (funext fun i ↦ Int.toNat_of_nonneg (hn i) :
      (fun i ↦ (((n i).toNat : ℕ) : ℤ)) = n), ← hardyBasis_repr,
      hardyBasis_repr_orthogonalProjectionOnto]
  · push Not at hn
    exact PolydiskHardySpace.mFourierCoeff_eq_zero_of_neg _ hn

/-- Concrete separation witness on the bidisk torus: the mixed mode `mFourierBasis ![-1, 0]` does
not belong to `hardySubmodule (Fin 2)`. -/
theorem mFourierBasis_neg_one_zero_notMem_hardySubmodule :
    mFourierBasis (d := Fin 2) ![-1, 0] ∉ hardySubmodule (Fin 2) := fun hmem ↦ by
  have hzero := (mem_hardySubmodule_iff _).mp hmem ![-1, 0] ⟨0, by simp⟩
  have hone : mFourierCoeff (mFourierBasis (d := Fin 2) ![-1, 0] : UnitAddTorus (Fin 2) → ℂ)
      ![-1, 0] = 1 := by
    rw [← mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same]
  exact one_ne_zero (hone.symm.trans hzero)

/-- `hardySubmodule (Fin 2)` is a strict subspace of `Lp ℂ 2 (torusMeasure (Fin 2))`. -/
theorem hardySubmodule_fin_two_lt_top : hardySubmodule (Fin 2) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    mFourierBasis_neg_one_zero_notMem_hardySubmodule (htop ▸ Submodule.mem_top)

end HardySubmoduleAndBasis

/-! ### Interior Polydisk Extension (`namespace UnitAddTorus.PolydiskHardySpace`) -/

namespace PolydiskHardySpace

section DiskFunction

variable {d : Type*} [Fintype d]

/-- The interior polydisk power series `z ↦ ∑' α : d → ℕ, (hardyBasis d).repr f α * ∏ i, z i ^ α i`
associated to a boundary Hardy function `f : PolydiskHardySpace d`. -/
def diskFunction (f : PolydiskHardySpace d) (z : d → ℂ) : ℂ :=
  ∑' α : d → ℕ, (hardyBasis d).repr f α * ∏ i, z i ^ α i

/-- Definitional formula for `PolydiskHardySpace.diskFunction`. -/
theorem diskFunction_def (f : PolydiskHardySpace d) (z : d → ℂ) :
    f.diskFunction z = ∑' α : d → ℕ, (hardyBasis d).repr f α * ∏ i, z i ^ α i := by rfl

/-- Expansion of `PolydiskHardySpace.diskFunction` directly in terms of `mFourierCoeff`. -/
theorem diskFunction_eq_tsum_mFourierCoeff (f : PolydiskHardySpace d) (z : d → ℂ) :
    f.diskFunction z = ∑' α : d → ℕ,
      mFourierCoeff (f : UnitAddTorus d → ℂ) (fun i ↦ (α i : ℤ)) * ∏ i, z i ^ α i := by
  simp_rw [diskFunction_def, hardyBasis_repr]

private lemma hasSum_prod_pow_of_lt_one (ι : Type*) [Fintype ι] :
    ∀ {q : ι → ℝ}, (∀ i, 0 ≤ q i) → (∀ i, q i < 1) →
      HasSum (fun α : ι → ℕ ↦ ∏ i, q i ^ α i) (∏ i, (1 - q i)⁻¹) := by
  refine Fintype.induction_empty_option
    (P := fun κ _ ↦ ∀ {q : κ → ℝ}, (∀ i, 0 ≤ q i) → (∀ i, q i < 1) →
      HasSum (fun α : κ → ℕ ↦ ∏ i, q i ^ α i) (∏ i, (1 - q i)⁻¹)) ?_ ?_ ?_ ι
  · intro α β _ e ih q hq0 hq1
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have hbase := ih (q := q ∘ e) (fun i ↦ hq0 (e i)) (fun i ↦ hq1 (e i))
    let eArr : (β → ℕ) ≃ (α → ℕ) :=
      { toFun := fun γ i ↦ γ (e i), invFun := fun δ j ↦ δ (e.symm j)
        left_inv := fun γ ↦ funext fun _ ↦ by simp, right_inv := fun δ ↦ funext fun _ ↦ by simp }
    rw [← e.prod_comp (fun j ↦ (1 - q j)⁻¹)]
    exact (eArr.hasSum_iff.mpr hbase).congr_fun fun γ ↦ (e.prod_comp (fun j ↦ q j ^ γ j)).symm
  · intro _ _ _; simp
  · intro α _ ih q hq0 hq1
    have hhead := hasSum_geometric_of_lt_one (hq0 none) (hq1 none)
    have htail := ih (fun j ↦ hq0 (some j)) (fun j ↦ hq1 (some j))
    have hprod := HasSum.mul hhead htail
      (summable_mul_of_summable_norm hhead.summable.norm htail.summable.norm)
    let eOpt : (Option α → ℕ) ≃ ℕ × (α → ℕ) :=
      { toFun := fun γ ↦ (γ none, fun j ↦ γ (some j)), invFun := fun p o ↦ Option.casesOn o p.1 p.2
        left_inv := fun γ ↦ funext fun o ↦ by cases o <;> rfl, right_inv := fun _ ↦ by ext <;> rfl }
    rw [Fintype.prod_option]
    exact (eOpt.hasSum_iff.mpr hprod).congr_fun fun γ ↦ Fintype.prod_option fun o ↦ q o ^ γ o

private lemma norm_sq_prod_conj_pow (z : d → ℂ) (α : d → ℕ) :
    ‖∏ i, (starRingEnd ℂ (z i)) ^ α i‖ ^ 2 = ∏ i, (‖z i‖ ^ 2) ^ α i := by
  rw [norm_prod, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [norm_pow, Complex.norm_conj, ← pow_mul, ← pow_mul, mul_comm]

/-- For `z : d → ℂ` in the open unit polydisk (`∀ i, ‖z i‖ < 1`), the conjugate monomial family
`α ↦ ∏ i, conj (z i) ^ α i` belongs to `lp (fun _ : d → ℕ ↦ ℂ) 2`. -/
def szegoKernelSeq {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) : lp (fun _ : d → ℕ ↦ ℂ) 2 :=
  ⟨fun α ↦ ∏ i, (starRingEnd ℂ (z i)) ^ α i, memℓp_gen <| by
    have hsum := hasSum_prod_pow_of_lt_one d (q := fun i ↦ ‖z i‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (fun i ↦ by nlinarith [norm_nonneg (z i), hz i])
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_prod_conj_pow] using hsum.summable⟩

@[simp] theorem szegoKernelSeq_apply {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) (α : d → ℕ) :
    szegoKernelSeq hz α = ∏ i, (starRingEnd ℂ (z i)) ^ α i := by rfl

/-- The squared `ℓ²`-norm of `szegoKernelSeq hz` equals `∏ i, (1 - ‖z i‖ ^ 2)⁻¹`. -/
theorem norm_sq_szegoKernelSeq {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    ‖szegoKernelSeq hz‖ ^ 2 = ∏ i, (1 - ‖z i‖ ^ 2)⁻¹ := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (szegoKernelSeq hz)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, szegoKernelSeq_apply, norm_sq_prod_conj_pow] at h
  exact h.trans (hasSum_prod_pow_of_lt_one d (q := fun i ↦ ‖z i‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (fun i ↦ by nlinarith [norm_nonneg (z i), hz i])).tsum_eq

private lemma sqrt_prod_inv_eq_prod_rpow_neg_half {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    √(∏ i, (1 - ‖z i‖ ^ 2)⁻¹) = ∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hpos : ∀ i, 0 < 1 - ‖z i‖ ^ 2 := fun i ↦ by nlinarith [norm_nonneg (z i), hz i]
  have hprod_sqrt : ∀ s : Finset d,
      √(∏ i ∈ s, (1 - ‖z i‖ ^ 2)⁻¹) = ∏ i ∈ s, √((1 - ‖z i‖ ^ 2)⁻¹) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.sqrt_mul (inv_nonneg.mpr (hpos a).le), ih]
  rw [hprod_sqrt]; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg (hpos i).le]

/-- At every point `z` of the open unit polydisk, the power series of `f.diskFunction z` is
absolutely summable. -/
theorem summable_norm_repr_mul_prod_pow (f : PolydiskHardySpace d) {z : d → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) :
    Summable fun α : d → ℕ ↦ ‖(hardyBasis d).repr f α * ∏ i, z i ^ α i‖ := by
  have hc : Summable fun α : d → ℕ ↦ ‖(hardyBasis d).repr f α‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((hardyBasis d).repr f)).summable (by norm_num)
  have hk : Summable fun α : d → ℕ ↦ ‖szegoKernelSeq hz α‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (szegoKernelSeq hz)).summable (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) (hc.add hk)
  have hnorm_eq : ‖∏ i, z i ^ α i‖ = ‖szegoKernelSeq hz α‖ := by
    simp only [szegoKernelSeq_apply, norm_prod, norm_pow, Complex.norm_conj]
  rw [norm_mul, hnorm_eq]; nlinarith [sq_nonneg (‖(hardyBasis d).repr f α‖ - ‖szegoKernelSeq hz α‖)]

/-- On the open unit polydisk, `f.diskFunction z` is the unconditional sum of its monomial
series. -/
theorem hasSum_diskFunction (f : PolydiskHardySpace d) {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    HasSum (fun α : d → ℕ ↦ (hardyBasis d).repr f α * ∏ i, z i ^ α i) (f.diskFunction z) :=
  (f.summable_norm_repr_mul_prod_pow hz).of_norm.hasSum

/-- **Cauchy–Schwarz reproducing-kernel bound** on the open unit polydisk:
`‖f.diskFunction z‖ ≤ ‖f‖ * ∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ))`. -/
theorem norm_diskFunction_le (f : PolydiskHardySpace d) {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    ‖f.diskFunction z‖ ≤ ‖f‖ * ∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hinner : ⟪szegoKernelSeq hz, (hardyBasis d).repr f⟫_ℂ = f.diskFunction z := by
    rw [lp.inner_eq_tsum, diskFunction_def]; exact tsum_congr fun α ↦ by
      simp only [szegoKernelSeq_apply, RCLike.inner_apply, map_prod, map_pow,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hknorm : ‖szegoKernelSeq hz‖ = ∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← sqrt_prod_inv_eq_prod_rpow_neg_half hz, ← norm_sq_szegoKernelSeq hz,
      Real.sqrt_sq (norm_nonneg _)]
  calc ‖f.diskFunction z‖ = ‖⟪szegoKernelSeq hz, (hardyBasis d).repr f⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖szegoKernelSeq hz‖ * ‖(hardyBasis d).repr f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ * ∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [LinearIsometryEquiv.norm_map, hknorm, mul_comm]

@[simp] theorem diskFunction_zero (z : d → ℂ) : (0 : PolydiskHardySpace d).diskFunction z = 0 := by
  simp only [diskFunction_def, map_zero, FunLike.coe_zero, Pi.zero_apply, zero_mul, tsum_zero]

/-- On the open unit polydisk, `diskFunction` is additive in `f`. -/
theorem diskFunction_add (f g : PolydiskHardySpace d) {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    (f + g).diskFunction z = f.diskFunction z + g.diskFunction z :=
  ((f + g).hasSum_diskFunction hz).unique <| by
    simpa only [map_add, FunLike.coe_add, Pi.add_apply, add_mul] using
      (f.hasSum_diskFunction hz).add (g.hasSum_diskFunction hz)

/-- `diskFunction` commutes with complex scalar multiplication at every point. -/
theorem diskFunction_smul (c : ℂ) (f : PolydiskHardySpace d) (z : d → ℂ) :
    (c • f).diskFunction z = c * f.diskFunction z := by
  simp only [diskFunction_def, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    tsum_mul_left]

@[simp] theorem diskFunction_hardyBasis (α : d → ℕ) (z : d → ℂ) :
    (hardyBasis d α).diskFunction z = ∏ i, z i ^ α i := by
  classical
  rw [diskFunction_def, tsum_eq_single α fun β hβ ↦ by
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hβ, zero_mul]]
  rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, one_mul]

@[simp] theorem diskFunction_apply_zero (f : PolydiskHardySpace d) :
    f.diskFunction 0 = (hardyBasis d).repr f 0 := by
  rw [diskFunction_def, tsum_eq_single 0 fun α hα ↦ ?_]
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    have hprod : (∏ j : d, (0 : ℂ) ^ α j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [hprod]

/-- Bounded complex-linear interior point-evaluation functional `f ↦ f.diskFunction z` on
`PolydiskHardySpace d` for `z` in the open unit polydisk. -/
def evalCLM {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) : PolydiskHardySpace d →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.diskFunction z, map_add' := fun f g ↦ diskFunction_add f g hz,
      map_smul' := fun c f ↦ diskFunction_smul c f z }
    (∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ)))
    (fun f ↦ (f.norm_diskFunction_le hz).trans_eq (mul_comm _ _))

@[simp] theorem evalCLM_apply {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) (f : PolydiskHardySpace d) :
    evalCLM hz f = f.diskFunction z := by rfl

/-- Operator-norm bound for `PolydiskHardySpace.evalCLM`. -/
theorem norm_evalCLM_le {z : d → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    ‖evalCLM (d := d) hz‖ ≤ ∏ i, (1 - ‖z i‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
  LinearMap.mkContinuous_norm_le _
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by nlinarith [norm_nonneg (z i), hz i]) _) _

private lemma fourier_one_pow (k : ℕ) (x : UnitAddCircle) :
    (AddCircle.fourier (T := 1) (1 : ℤ) x : ℂ) ^ k = AddCircle.fourier (T := 1) (k : ℤ) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← AddCircle.fourier_add]; congr 2

/-- **Interior uniqueness for `PolydiskHardySpace`**: if two boundary Hardy functions have the same
interior `diskFunction` throughout the open unit polydisk, then they are equal in
`PolydiskHardySpace d`. -/
theorem ext_of_diskFunction_eq {f g : PolydiskHardySpace d}
    (h : ∀ z : d → ℂ, (∀ i, ‖z i‖ < 1) → f.diskFunction z = g.diskFunction z) : f = g := by
  suffices hzero : ∀ u : PolydiskHardySpace d,
      (∀ z : d → ℂ, (∀ i, ‖z i‖ < 1) → u.diskFunction z = 0) → u = 0 by
    refine sub_eq_zero.mp (hzero (f - g) fun z hz ↦ ?_)
    have hfg : ((f - g) + g).diskFunction z = g.diskFunction z := by
      rw [sub_add_cancel]; exact h z hz
    rw [diskFunction_add (f - g) g hz] at hfg
    exact add_right_cancel (hfg.trans (zero_add _).symm)
  intro u hu; let z₀ : d → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hz₀ : ∀ i : d, ‖z₀ i‖ < 1 := fun _ ↦ by norm_num [z₀]
  let S : (d → ℕ) → C(UnitAddTorus d, ℂ) := fun β ↦
    ((hardyBasis d).repr u β * ∏ i : d, (1 / 2 : ℂ) ^ β i) • mFourier (fun i ↦ (β i : ℤ))
  have hS_sum : Summable S :=
    Summable.of_norm_bounded (u.summable_norm_repr_mul_prod_pow hz₀) fun β ↦ by
      rw [norm_smul, mFourier_norm, mul_one]
  have hS_eq_zero : ∑' β : d → ℕ, S β = 0 := by
    ext θ; rw [tsum_apply hS_sum θ, zero_apply]
    let zθ : d → ℂ := fun i ↦ (1 / 2 : ℂ) * AddCircle.fourier (T := 1) (1 : ℤ) (θ i)
    have hzθ : ∀ i : d, ‖zθ i‖ < 1 := fun i ↦ by
      simp only [zθ, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]; norm_num
    rw [← hu zθ hzθ, diskFunction_def]; exact tsum_congr fun β ↦ by
      simp only [S, zθ, smul_apply, smul_eq_mul, mFourier, ContinuousMap.coe_mk,
        mul_pow, Finset.prod_mul_distrib, fourier_one_pow, mul_assoc]
  have hLp_sum : Summable (fun β : d → ℕ ↦
      ((hardyBasis d).repr u β * ∏ i : d, (1 / 2 : ℂ) ^ β i) •
        mFourierBasis (d := d) (fun i ↦ (β i : ℤ))) :=
    Summable.of_norm_bounded (u.summable_norm_repr_mul_prod_pow hz₀) fun β ↦ by
      rw [norm_smul, (mFourierBasis (d := d)).orthonormal.1 _, mul_one]
  have hLp_zero : (∑' β : d → ℕ, ((hardyBasis d).repr u β * ∏ i : d, (1 / 2 : ℂ) ^ β i) •
      mFourierBasis (d := d) (fun i ↦ (β i : ℤ))) = 0 := by
    have hmap := congrArg (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ) hS_eq_zero
    rw [map_zero, ContinuousLinearMap.map_tsum _ hS_sum] at hmap
    exact Eq.trans (tsum_congr fun β ↦ by simp only [S, coe_mFourierBasis, map_smul]; rfl) hmap
  refine (hardyBasis d).repr.injective ?_
  rw [map_zero]; refine lp.ext (funext fun α ↦ ?_); simp only [FunLike.coe_zero, Pi.zero_apply]
  have hpair := congrArg (innerSL ℂ (mFourierBasis (d := d) (fun i ↦ (α i : ℤ)))) hLp_zero
  rw [map_zero, ContinuousLinearMap.map_tsum _ hLp_sum, tsum_eq_single α (fun β hβ ↦ by
    have hne : (fun i ↦ (α i : ℤ)) ≠ (fun i ↦ (β i : ℤ)) := fun h ↦
      hβ (funext fun i ↦ Int.ofNat.inj (congrFun h i)).symm
    rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
      (orthonormal_iff_ite.mp (mFourierBasis (d := d)).orthonormal _ _).trans (ite_eq_right hne),
      mul_zero]), innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
    inner_self_eq_one_of_norm_eq_one ((mFourierBasis (d := d)).orthonormal.1 _), mul_one] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))

end DiskFunction
end PolydiskHardySpace
end UnitAddTorus

/-! ### Part 2: Boundary Fourier Characterization of $H^1(\mathbb{D})$ -/

namespace Complex.DiskHardySpace

/-- Canonical witness `Fact ((1 : ℝ) ≤ 1)` enabling `DiskHardySpace 1` and `boundaryLp 1` without
caller boilerplate. -/
instance instFactOneLeOne : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

section NegativeModes

/-- Every negative boundary Fourier coefficient of `boundaryLp p f` vanishes
($1 \le p < \infty$). -/
theorem fourierCoeff_boundaryLp_neg (p : ℝ) [Fact (1 ≤ p)] {n : ℤ} (hn : n < 0)
    (f : DiskHardySpace p) :
    AddCircle.fourierCoeff (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) n = 0 := by
  set μ := PolydiscHardyCore.unitCircleMeasure; set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)
  let χ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ AddCircle.fourier (T := 1) (-n) θ
  have hχ_norm : ∀ θ : AddCircle (1 : ℝ), ‖χ θ‖ = 1 := fun θ ↦ by
    simp only [χ, AddCircle.fourier_apply, Circle.norm_coe]
  have hχ_cont : Continuous χ := (AddCircle.fourier (T := 1) (-n)).continuous
  let uFn : ℝ → Lp ℂ q μ := fun r ↦
    if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0
  let bv : Lp ℂ q μ := boundaryLp p f
  have hfc_eq : ∀ v : Lp ℂ q μ, AddCircle.fourierCoeff (v : AddCircle (1 : ℝ) → ℂ) n =
      ∫ θ, (v : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ := fun v ↦ by
    let vf : AddCircle (1 : ℝ) → ℂ := (v : AddCircle (1 : ℝ) → ℂ)
    change AddCircle.fourierCoeff vf n = ∫ θ, vf θ * χ θ ∂PolydiscHardyCore.unitCircleMeasure
    rw [AddCircle.fourierCoeff, PolydiscHardyCore.unitCircleMeasure_def]
    exact congrArg (integral _) (funext fun θ ↦ by dsimp only [χ]; rw [smul_eq_mul, mul_comm])
  have hlim_lhs : Tendsto (fun r : ℝ ↦ ∫ θ, (uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ, (bv : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun r ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_radialSliceLp_boundaryLp p f))
    have hint_mul : ∀ v : Lp ℂ q μ, Integrable (fun θ ↦ (v : AddCircle (1 : ℝ) → ℂ) θ * χ θ) μ :=
      fun v ↦ Integrable.mono' ((Lp.memLp v).integrable hq1).norm
        (((Lp.memLp v).integrable hq1).aestronglyMeasurable.mul hχ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun θ ↦ by rw [norm_mul, hχ_norm, mul_one])
    rw [← integral_sub (hint_mul (uFn r)) (hint_mul bv)]
    calc ‖∫ θ, ((uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ -
            (bv : AddCircle (1 : ℝ) → ℂ) θ * χ θ) ∂μ‖
        ≤ ∫ θ, ‖((uFn r - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ :=
          (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
            ((Lp.coeFn_sub (uFn r) bv).mono fun _ hθ ↦ by
              dsimp only; rw [← sub_mul, norm_mul, hχ_norm, mul_one, hθ, Pi.sub_apply]))
      _ = (eLpNorm (uFn r - bv : Lp ℂ q μ) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ ‖uFn r - bv‖ := by
          rw [Lp.norm_def]; exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  rw [hfc_eq bv]; refine tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩; symm
  have hcongr_r : ∫ θ, (uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ =
      ∫ θ, f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * χ θ ∂μ := by
    dsimp only [uFn]; rw [dite_eq_left ⟨hr0.le, hr1⟩]
    exact integral_congr_ae ((radialSliceLp_ae_eq r hr0.le hr1 f).mono fun _ hθ ↦ by
      dsimp only at hθ ⊢; rw [hθ])
  rw [hcongr_r]
  let term : ℕ → AddCircle (1 : ℝ) → ℂ :=
    fun k θ ↦ (taylorCoeffCLM p k f * (r : ℂ) ^ k) * PolydiscHardyCore.circleChar θ ^ k * χ θ
  have hball : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1
  have hsum_enorm : ∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ ≠ ∞ := by
    have hpt : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ =
        ENNReal.ofReal (‖taylorCoeffCLM p k f‖ * r ^ k) := fun k ↦ by
      have he : ∀ θ, ‖term k θ‖ₑ = ENNReal.ofReal (‖taylorCoeffCLM p k f‖ * r ^ k) := fun θ ↦ by
        dsimp only [term]; rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
          PolydiscHardyCore.norm_circleChar, one_pow, mul_one, hχ_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hr0.le]
      simp_rw [he, lintegral_const, measure_univ, mul_one]
    simp_rw [hpt, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le k))
      (summable_norm_taylorCoeff_mul_pow f hr0.le hr1)]; exact ENNReal.ofReal_ne_top
  have htsum_eq :
      (fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) * χ θ) =
      fun θ ↦ ∑' k : ℕ, term k θ := funext fun θ ↦ by
    rw [← (hasSum_taylorCoeffCLM_mul_pow f (hball θ)).tsum_eq, ← tsum_mul_right]
    exact congrArg tsum (funext fun k ↦ by dsimp only [term]; rw [mul_pow]; ring)
  rw [htsum_eq, integral_tsum (f := term)
    (fun k ↦ ((continuous_const.mul (PolydiscHardyCore.continuous_circleChar.pow k)).mul
      hχ_cont).aestronglyMeasurable) hsum_enorm]
  have hterm_zero : ∀ k : ℕ, ∫ θ, term k θ ∂μ = 0 := fun k ↦ by
    have heq : (fun θ : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.circleChar θ ^ k * χ θ) =
        fun θ ↦ (AddCircle.fourier (T := 1) ((k : ℤ) - n) θ : ℂ) := funext fun θ ↦ by
      dsimp only [χ]; rw [PolydiscHardyCore.circleChar_pow, sub_eq_add_neg, AddCircle.fourier_add]
    rw [show term k = fun θ ↦ (taylorCoeffCLM p k f * (r : ℂ) ^ k) *
          (PolydiscHardyCore.circleChar θ ^ k * χ θ) from funext fun _ ↦ mul_assoc _ _ _,
      integral_const_mul, heq]; dsimp only [μ]; rw [PolydiscHardyCore.unitCircleMeasure_def]
    have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((k : ℤ) - n))
    rw [Pi.single_eq_of_ne (by omega)] at hc
    rw [show ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) ((k : ℤ) - n) θ : ℂ)
        ∂AddCircle.haarAddCircle =
            0 by simpa [AddCircle.fourierCoeff, AddCircle.fourier_neg, smul_eq_mul] using hc,
      mul_zero]
  simp_rw [hterm_zero, tsum_zero]

end NegativeModes

section H1BoundaryCharacterization

private lemma integrable_haar_of_lp_one
    (g : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) :
    Integrable (g : AddCircle (1 : ℝ) → ℂ) (AddCircle.haarAddCircle (T := 1)) := by
  let gf : AddCircle (1 : ℝ) → ℂ := (g : AddCircle (1 : ℝ) → ℂ)
  have hm : MemLp gf (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure := Lp.memLp g
  rwa [ENNReal.ofReal_one, PolydiscHardyCore.unitCircleMeasure_def, memLp_one_iff_integrable] at hm

private lemma integral_norm_eq_norm_of_lp_one
    (g : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) :
    ∫ ψ, ‖(g : AddCircle (1 : ℝ) → ℂ) ψ‖ ∂PolydiscHardyCore.unitCircleMeasure = ‖g‖ := by
  let gf : AddCircle (1 : ℝ) → ℂ := (g : AddCircle (1 : ℝ) → ℂ)
  have hint : Integrable gf PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]; exact integrable_haar_of_lp_one g
  have heLp : eLpNorm gf (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure =
      eLpNorm gf 1 PolydiscHardyCore.unitCircleMeasure := by rw [ENNReal.ofReal_one]
  change ∫ ψ, ‖gf ψ‖ ∂PolydiscHardyCore.unitCircleMeasure = ‖g‖
  rw [Lp.norm_def, heLp, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma norm_fourierCoeff_le_integral_norm {gf : AddCircle (1 : ℝ) → ℂ} (m : ℤ) :
    ‖AddCircle.fourierCoeff gf m‖ ≤ ∫ ψ, ‖gf ψ‖ ∂PolydiscHardyCore.unitCircleMeasure := by
  rw [AddCircle.fourierCoeff, ← PolydiscHardyCore.unitCircleMeasure_def]
  refine (norm_integral_le_integral_norm _).trans_eq (congrArg (integral _) (funext fun _ ↦ ?_))
  rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

private lemma poisson_series_eq_of_neg_fourierCoeff_zero {gf : AddCircle (1 : ℝ) → ℂ}
    (hg_int : Integrable gf PolydiscHardyCore.unitCircleMeasure)
    (hg_neg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff gf n = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    (∑' k : ℕ, AddCircle.fourierCoeff gf (k : ℤ) * ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ k) =
      ∫ ψ, PolydiscHardyCore.poissonKernel r (θ - ψ) • gf ψ
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let μ := PolydiscHardyCore.unitCircleMeasure
  have hpt_sum : ∀ ψ : AddCircle (1 : ℝ),
      HasSum (fun m : ℤ ↦ (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (θ - ψ)) * gf ψ)
        (PolydiscHardyCore.poissonKernel r (θ - ψ) • gf ψ) := fun ψ ↦ by
    rw [Complex.real_smul]
    exact (PolydiscHardyCore.hasSum_poissonKernel hr0 hr1 (θ - ψ)).mul_right _
  have hint_sum : HasSum
      (fun m : ℤ ↦ ∫ ψ, (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (θ - ψ)) * gf ψ ∂μ)
      (∫ ψ, PolydiscHardyCore.poissonKernel r (θ - ψ) • gf ψ ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun (m : ℤ) ψ ↦ r ^ m.natAbs * ‖gf ψ‖)
      (fun m ↦ ((continuous_const.mul ((AddCircle.fourier (T := 1) m).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun _ ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
          AddCircle.fourier_apply, Circle.norm_coe, mul_one, le_rfl])
      (Eventually.of_forall fun _ ↦ (PolydiscHardyCore.summable_rpow_natAbs hr0 hr1).mul_right _)
      ?_ (Eventually.of_forall hpt_sum)
    rw [show (fun ψ : AddCircle (1 : ℝ) ↦ ∑' m : ℤ, r ^ m.natAbs * ‖gf ψ‖) =
      fun ψ ↦ (∑' m : ℤ, r ^ m.natAbs) * ‖gf ψ‖ from funext fun _ ↦ tsum_mul_right]
    exact hg_int.norm.const_mul _
  have hterm_int : ∀ m : ℤ,
      ∫ ψ, (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (θ - ψ)) * gf ψ ∂μ =
        (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T :=
            1) m θ) * AddCircle.fourierCoeff gf m := fun m ↦ by
    have hrew : ∀ ψ : AddCircle (1 : ℝ),
        (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (θ - ψ)) * gf ψ =
          (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m θ) *
            (AddCircle.fourier (T := 1) (-m) ψ • gf ψ) := fun ψ ↦ by
      have hfour : (AddCircle.fourier (T := 1) m (θ - ψ) : ℂ) =
          AddCircle.fourier (T := 1) m θ * AddCircle.fourier (T := 1) (-m) ψ := by
        rw [← PolydiscHardyCore.circleChar_zpow, ← PolydiscHardyCore.circleChar_zpow,
          ← PolydiscHardyCore.circleChar_zpow, sub_eq_add_neg, PolydiscHardyCore.circleChar_add,
          mul_zpow, PolydiscHardyCore.circleChar_neg, ← PolydiscHardyCore.circleChar_inv,
          inv_zpow, zpow_neg]
      rw [hfour, smul_eq_mul]; ring
    simp_rw [hrew]; rw [integral_const_mul, AddCircle.fourierCoeff]
    dsimp only [μ]; rw [PolydiscHardyCore.unitCircleMeasure_def]
  simp_rw [hterm_int] at hint_sum
  have hnat_sum : HasSum
      (fun k : ℕ ↦ AddCircle.fourierCoeff gf (k : ℤ) *
          ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ k)
      (∫ ψ, PolydiscHardyCore.poissonKernel r (θ - ψ) • gf ψ ∂μ) := by
    have hcomp := (Function.Injective.hasSum_iff Int.ofNat_injective (fun m hm ↦ by
      have hm_neg : m < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge; exact hm ⟨k, rfl⟩
      rw [hg_neg m hm_neg, mul_zero])).mpr hint_sum
    refine hcomp.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def, Int.ofNat_eq_natCast]
    rw [Int.natAbs_natCast, ← PolydiscHardyCore.circleChar_pow, mul_pow]; push_cast; ring
  have hsumm : Summable fun k : ℕ ↦
      ‖AddCircle.fourierCoeff gf (k : ℤ) * ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_integral_norm (k : ℤ))
        (pow_nonneg hr0 k)) ((summable_geometric_of_lt_one hr0 hr1).mul_left (∫ ψ, ‖gf ψ‖ ∂μ))
  exact hsumm.of_norm.hasSum.unique hnat_sum

private lemma radialMean_one_le_of_poisson_eq {F : ℂ → ℂ} {gf : AddCircle (1 : ℝ) → ℂ}
    (hF_cont : ContinuousOn F (Metric.ball (0 : ℂ) 1))
    (hg_int : Integrable gf PolydiscHardyCore.unitCircleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpoisson : ∀ θ : AddCircle (1 : ℝ), F ((r : ℂ) * PolydiscHardyCore.circleChar θ) =
      ∫ ψ, PolydiscHardyCore.poissonKernel r (θ - ψ) • gf ψ ∂PolydiscHardyCore.unitCircleMeasure) :
    radialMean 1 F r ≤ ∫ ψ, ‖gf ψ‖ ∂PolydiscHardyCore.unitCircleMeasure := by
  let μ := PolydiscHardyCore.unitCircleMeasure
  let P : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (PolydiscHardyCore.poissonKernel r (p.1 - p.2))
  have hP_meas : Measurable P := ENNReal.measurable_ofReal.comp
    ((PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp
      (continuous_fst.sub continuous_snd)).measurable
  have hP_lint_theta : ∀ ψ : AddCircle (1 : ℝ), ∫⁻ θ, P (θ, ψ) ∂μ = 1 := fun ψ ↦ by
    have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.poissonKernel r (θ - ψ) :=
      (PolydiscHardyCore.continuous_poissonKernel hr0 hr1).comp (continuous_id.sub continuous_const)
    have hint1 : ∫ θ, PolydiscHardyCore.poissonKernel r (θ - ψ) ∂μ = 1 := by
      rw [show (fun θ : AddCircle (1 : ℝ) ↦ PolydiscHardyCore.poissonKernel r (θ - ψ)) =
        fun θ ↦ PolydiscHardyCore.poissonKernel r (ψ - θ) from funext fun θ ↦ by
          rw [← PolydiscHardyCore.poissonKernel_neg r (θ - ψ), neg_sub]]
      exact PolydiscHardyCore.integral_poissonKernel_sub hr0 hr1 ψ
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun θ ↦ PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 (θ - ψ)),
      hint1, ENNReal.ofReal_one]
  have hpt_enorm : ∀ θ : AddCircle (1 : ℝ),
      ‖F ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ≤ ∫⁻ ψ, P (θ, ψ) * ‖gf ψ‖ₑ ∂μ := fun θ ↦ by
    rw [hpoisson θ]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ψ ↦ ?_)
    rw [eNorm_smul, Real.eNorm_eq_ofReal (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 (θ - ψ))]
  have hlint_le : (∫⁻ θ, ‖F ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ∂μ) ≤
      ENNReal.ofReal (∫ ψ, ‖gf ψ‖ ∂μ) := by
    calc (∫⁻ θ, ‖F ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ∂μ)
        ≤ ∫⁻ θ, ∫⁻ ψ, P (θ, ψ) * ‖gf ψ‖ₑ ∂μ ∂μ := lintegral_mono hpt_enorm
      _ = ∫⁻ ψ, ∫⁻ θ, P (θ, ψ) * ‖gf ψ‖ₑ ∂μ ∂μ := lintegral_lintegral_swap
          (hP_meas.aemeasurable.mul hg_int.aestronglyMeasurable.eNorm.comp_snd)
      _ = ∫⁻ ψ, ‖gf ψ‖ₑ ∂μ := lintegral_congr fun ψ ↦ by
          have hmeas : Measurable (fun θ : AddCircle (1 : ℝ) ↦ P (θ, ψ)) :=
            hP_meas.comp (measurable_id.prodMk measurable_const)
          rw [lintegral_mul_const _ hmeas, hP_lint_theta ψ, one_mul]
      _ = ENNReal.ofReal (∫ ψ, ‖gf ψ‖ ∂μ) := (ofReal_integral_norm_eq_lintegral_eNorm hg_int).symm
  have hF_slice_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖F ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖) :=
    (hF_cont.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      fun θ ↦ by
        change (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1).norm
  have hofReal_mean : ENNReal.ofReal (radialMean 1 F r) =
      ∫⁻ θ, ‖F ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ∂μ := by
    rw [radialMean_def]; simp only [Real.rpow_one]
    rw [ofReal_integral_eq_lintegral_ofReal
      (hF_slice_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp
    (hofReal_mean.trans_le hlint_le)

/-- **Boundary Fourier characterization of $H^1(\mathbb{D})$**: an element `g` of
`Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure` lies in `Set.range (boundaryLp 1)`
if and only if all of its negative Fourier coefficients vanish. -/
theorem mem_range_boundaryLp_one_iff
    (g : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure) :
    g ∈ Set.range (boundaryLp 1) ↔
      ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n = 0 := by
  refine ⟨fun ⟨f, hf⟩ n hn ↦ hf ▸ fourierCoeff_boundaryLp_neg 1 hn f, fun hg_neg ↦ ?_⟩
  let gf : AddCircle (1 : ℝ) → ℂ := (g : AddCircle (1 : ℝ) → ℂ)
  have hg_haar : Integrable gf (AddCircle.haarAddCircle (T := 1)) := integrable_haar_of_lp_one g
  have hg_int : Integrable gf PolydiscHardyCore.unitCircleMeasure := by
    rwa [PolydiscHardyCore.unitCircleMeasure_def]
  let a : ℕ → ℂ := fun k ↦ AddCircle.fourierCoeff gf (k : ℤ)
  let pSeries : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ pSeries.radius := by
    simpa using pSeries.le_radius_of_bound ‖g‖ (r := 1) fun k ↦ by
      rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
      exact (norm_fourierCoeff_le_integral_norm (k : ℤ)).trans_eq
        (integral_norm_eq_norm_of_lp_one g)
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, a k * w ^ k
  have hp_sum : pSeries.sum = F := funext fun w ↦ by
    rw [FormalMultilinearSeries.sum]; exact tsum_congr fun k ↦ by simp [pSeries, mul_comm]
  have hFP : HasFPowerSeriesOnBall F pSeries 0 1 :=
    hp_sum ▸ (pSeries.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have han : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa using hFP.analyticAt_of_mem (y := w)
      (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hw)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := han.differentiableOn
  have hmean_le : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → radialMean 1 F r ≤ ‖g‖ := fun r ⟨hr0, hr1⟩ ↦
    (radialMean_one_le_of_poisson_eq hF_diff.continuousOn hg_int hr0 hr1 fun θ ↦
      poisson_series_eq_of_neg_fourierCoeff_zero hg_int hg_neg hr0 hr1 θ).trans_eq
      (integral_norm_eq_norm_of_lp_one g)
  let f : DiskHardySpace 1 := mkOfDifferentiableOn F hF_diff ⟨‖g‖, hmean_le⟩
  have hf_taylor : ∀ k : ℕ, taylorCoeffCLM 1 k f = a k := by
    let fSeries := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ taylorCoeffCLM 1 k f)
    let r₀ : NNReal := ⟨1 / 2, by norm_num⟩
    have hfrad : (r₀ : ℝ≥0∞) ≤ fSeries.radius :=
      fSeries.le_radius_of_bound (3 * ‖f‖) (r := r₀) fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm]
        have hb := norm_taylorCoeff_le_of_radius f k (r := 1 / 2) (by norm_num) (by norm_num)
        rw [← taylorCoeffCLM_eq_iteratedDeriv] at hb
        have h12 : (((1 / 2 : ℝ)⁻¹ ^ k) * ((1 / 2 : ℝ) ^ k)) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        calc ‖taylorCoeffCLM 1 k f‖ * (r₀ : ℝ) ^ k
            ≤ (((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ^ (1 / (1 : ℝ)) *
                (1 / 2 : ℝ)⁻¹ ^ k * ‖f‖) * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hb (by positivity)
          _ = 3 * ‖f‖ * (((1 / 2 : ℝ)⁻¹ ^ k) * ((1 / 2 : ℝ) ^ k)) := by
              rw [div_one, Real.rpow_one,
                show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num]; ring
          _ = 3 * ‖f‖ := by rw [h12, mul_one]
    have hrpos : (0 : ℝ≥0∞) < r₀ :=
      ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (by norm_num : (0 : ℝ) < 1 / 2))
    have hf_fp1 : HasFPowerSeriesAt f fSeries 0 :=
      (((fSeries.hasFPowerSeriesOnBall (hrpos.trans_le hfrad)).mono hrpos hfrad).hasFPowerSeriesAt
        ).congr <| by
          filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
          simpa [FormalMultilinearSeries.sum, fSeries, FormalMultilinearSeries.ofScalars_apply_eq,
            smul_eq_mul, mul_comm] using (hasSum_taylorCoeffCLM_mul_pow f hw).tsum_eq
    have hf_fp2 : HasFPowerSeriesAt f pSeries 0 := hFP.hasFPowerSeriesAt.congr <| by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      exact (mkOfDifferentiableOn_apply_of_mem hF_diff ⟨‖g‖, hmean_le⟩ hw).symm
    have hser_eq : fSeries = pSeries := hf_fp1.eq_formalMultilinearSeries hf_fp2
    exact fun k ↦ by
      simpa [fSeries, pSeries, FormalMultilinearSeries.ofScalars_apply_eq] using
        congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s k (fun _ ↦ 1)) hser_eq
  let bvf : AddCircle (1 : ℝ) → ℂ := (boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ)
  have hfc_all : ∀ m : ℤ, AddCircle.fourierCoeff bvf m = AddCircle.fourierCoeff gf m := fun m ↦ by
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact (fourierCoeff_boundaryLp_nat 1 k f).trans (hf_taylor k)
    · have hm_neg : m < 0 := by omega
      exact (fourierCoeff_boundaryLp_neg 1 hm_neg f).trans (hg_neg m hm_neg).symm
  have hae : bvf =ᵐ[PolydiscHardyCore.unitCircleMeasure] gf := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    exact (integrable_haar_of_lp_one (boundaryLp 1 f)).ae_eq_of_forall_fourierCoeff_eq
      hg_haar hfc_all
  exact ⟨f, Lp.ext hae⟩

/-- Unique preimage formulation of `mem_range_boundaryLp_one_iff`: if all negative Fourier
coefficients of `g` vanish, a unique `f : DiskHardySpace 1` satisfies `boundaryLp 1 f = g`. -/
theorem existsUnique_boundaryLp_one_eq
    {g : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure}
    (hg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n = 0) :
    ∃! f : DiskHardySpace 1, boundaryLp 1 f = g :=
  let ⟨f, hf⟩ := (mem_range_boundaryLp_one_iff g).mpr hg
  ⟨f, hf, fun _ hf' ↦ (boundaryLp 1).injective (hf'.trans hf.symm)⟩

/-- Any almost-everywhere real-valued function in `Set.range (boundaryLp 1)` equals the constant
`Lp` function given by its zeroth Fourier coefficient. -/
theorem eq_const_of_ae_im_eq_zero_of_mem_range_boundaryLp_one
    {g : Lp ℂ (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure}
    (hg : g ∈ Set.range (boundaryLp 1))
    (him : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure, (g θ).im = 0) :
    g = Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure
      (AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) 0) := by
  let gf : AddCircle (1 : ℝ) → ℂ := (g : AddCircle (1 : ℝ) → ℂ)
  have hg_neg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff gf n = 0 :=
      (mem_range_boundaryLp_one_iff g).mp hg
  have hconj_ae : ∀ᵐ θ ∂AddCircle.haarAddCircle (T := 1), starRingEnd ℂ (gf θ) = gf θ := by
    rw [← PolydiscHardyCore.unitCircleMeasure_def]
    filter_upwards [him] with θ hθ; apply Complex.ext <;> simp [gf, hθ]
  have hg_pos : ∀ n : ℤ, 0 < n → AddCircle.fourierCoeff gf n = 0 := fun n hn ↦ by
    have hconj_fc : AddCircle.fourierCoeff gf n =
        starRingEnd ℂ (AddCircle.fourierCoeff gf (-n)) := by
      rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj]
      refine integral_congr_ae (hconj_ae.mono fun θ hθ ↦ ?_)
      dsimp only; rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, AddCircle.fourier_neg, hθ]
    rw [hconj_fc, hg_neg (-n) (by omega), map_zero]
  let c : ℂ := AddCircle.fourierCoeff gf 0
  let gc := Lp.const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure c
  let gcf : AddCircle (1 : ℝ) → ℂ := (gc : AddCircle (1 : ℝ) → ℂ)
  have hgc_ae : gcf =ᵐ[AddCircle.haarAddCircle (T := 1)] fun _ : AddCircle (1 : ℝ) ↦ c := by
    rw [← PolydiscHardyCore.unitCircleMeasure_def]
    exact Lp.coeFn_const (ENNReal.ofReal 1) PolydiscHardyCore.unitCircleMeasure c
  have hfc_eq : ∀ n : ℤ, AddCircle.fourierCoeff gf n = AddCircle.fourierCoeff gcf n := fun n ↦ by
    rw [congrFun (AddCircle.fourierCoeff_congr_ae hgc_ae) n, AddCircle.fourierCoeff_const]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hg_neg n hn, Pi.single_eq_of_ne (by omega)]
    · rw [Pi.single_eq_same]
    · rw [hg_pos n hn, Pi.single_eq_of_ne (by omega)]
  have hae : gf =ᵐ[PolydiscHardyCore.unitCircleMeasure] gcf := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    exact (integrable_haar_of_lp_one g).ae_eq_of_forall_fourierCoeff_eq
      (integrable_haar_of_lp_one gc) hfc_eq
  exact Lp.ext hae

end H1BoundaryCharacterization

end Complex.DiskHardySpace
