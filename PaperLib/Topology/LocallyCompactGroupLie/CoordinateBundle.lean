module

public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Coordinate Hilbert Fiber Bundles and Diagonal Multiplication Operators

This module constructs the universe-polymorphic coordinate Hilbert fiber bundle
`MeasureTheory.FiberSpace` over a measurable family of support sets
$E : \mathbb{N} \to \mathrm{Set}\,X$, establishes its canonical orthonormal fundamental measurable
sequence `MeasureTheory.fiberBasis`, identifies `MeasureTheory.DirectIntegralL2` isometrically with
the closed subspace `MeasureTheory.fiberLpSubspace` of $\ell^2(\mathbb{N}, L^2(X, \nu))$ (yielding
completeness), and develops diagonal multiplication operators `MeasureTheory.diagMulOp`.

## Main declarations

- `MeasureTheory.fiberSubmodule`, `MeasureTheory.FiberSpace`, `MeasureTheory.fiberBasis`,
  `MeasureTheory.isFundamentalMeasurableSeq_fiberBasis`: coordinate $\ell^2$ Hilbert fiber bundle
  and its orthonormal fundamental measurable sequence.
- `MeasureTheory.fiberLpSubspace`, `MeasureTheory.directIntegralFiberEquivLp`,
  `MeasureTheory.instCompleteSpaceDirectIntegralL2Fiber`: isometric identification of
  `DirectIntegralL2` with a closed $\ell^2$-sum of $L^2(X, \nu)$ spaces and its completeness.
- `MeasureTheory.diagMulField`, `MeasureTheory.diagMulOp`,
  `MeasureTheory.diagMulOp_comm_decomposableOp`: bounded measurable diagonal multiplication
  operators on `DirectIntegralL2`.
-/

@[expose] public section

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

universe u v

namespace MeasureTheory

section FiberBundle

variable {X : Type u}

/-- Closed coordinate subspace of $\ell^2(\mathbb{N}, \mathbb{C})$ supported on
$\{n \in \mathbb{N} \mid x \in E_n\}$. -/
def fiberSubmodule (E : ℕ → Set X) (x : X) : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := { α | ∀ n : ℕ, x ∉ E n → α n = 0 }
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' n _ := by simp
  smul_mem' c _ ha n hn := by simp [ha n hn]

@[simp]
theorem mem_fiberSubmodule {E : ℕ → Set X} {x : X} {α : lp (fun _ : ℕ ↦ ℂ) 2} :
    α ∈ fiberSubmodule E x ↔ ∀ n : ℕ, x ∉ E n → α n = 0 := Iff.rfl

/-- Every coordinate fiber submodule `fiberSubmodule E x` is closed in
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem isClosed_fiberSubmodule (E : ℕ → Set X) (x : X) :
    IsClosed (fiberSubmodule E x : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  have hEq : (fiberSubmodule E x : Set (lp (fun _ : ℕ ↦ ℂ) 2)) =
      ⋂ n : ℕ, { α : lp (fun _ : ℕ ↦ ℂ) 2 | x ∉ E n → α n = 0 } := by
    ext α; simp [mem_fiberSubmodule]
  rw [hEq]
  refine isClosed_iInter fun n ↦ ?_
  by_cases hx : x ∈ E n
  · have hset : { α : lp (fun _ : ℕ ↦ ℂ) 2 | x ∉ E n → α n = 0 } = Set.univ := by
      ext α; simp [hx]
    rw [hset]; exact isClosed_univ
  · have hset : { α : lp (fun _ : ℕ ↦ ℂ) 2 | x ∉ E n → α n = 0 } =
        (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n) ⁻¹' {0} := by
      ext α; simp [hx, lp.evalCLM]
    rw [hset]
    exact isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous

/-- Universe-polymorphic coordinate Hilbert fiber at $x \in X$ associated to support sets
$E : \mathbb{N} \to \mathrm{Set}\,X$. -/
structure FiberSpace {X : Type u} (E : ℕ → Set X) (x : X) : Type v where
  /-- Underlying universe-lifted element of `fiberSubmodule E x`. -/
  toULift : ULift.{v} (fiberSubmodule E x)

namespace FiberSpace

variable {E : ℕ → Set X} {x : X}

/-- Underlying $\ell^2(\mathbb{N}, \mathbb{C})$ sequence of a vector in `FiberSpace E x`. -/
def val (ξ : FiberSpace.{u, v} E x) : lp (fun _ : ℕ ↦ ℂ) 2 := ξ.toULift.down.val

/-- Membership property of the underlying $\ell^2$ sequence of a fiber vector. -/
theorem val_eq_zero_of_not_mem (ξ : FiberSpace.{u, v} E x) {n : ℕ} (hn : x ∉ E n) :
    ξ.val n = 0 := ξ.toULift.down.property n hn

/-- Construct a vector in `FiberSpace E x` from an $\ell^2$ sequence vanishing outside $E_n$. -/
def ofLp (α : lp (fun _ : ℕ ↦ ℂ) 2) (hα : ∀ n : ℕ, x ∉ E n → α n = 0) :
    FiberSpace.{u, v} E x :=
  ⟨ULift.up ⟨α, hα⟩⟩

@[simp]
theorem val_ofLp (α : lp (fun _ : ℕ ↦ ℂ) 2) (hα : ∀ n : ℕ, x ∉ E n → α n = 0) :
    (ofLp.{u, v} α hα).val = α := rfl

@[ext]
theorem ext {ξ η : FiberSpace.{u, v} E x} (h : ξ.val = η.val) : ξ = η := by
  cases ξ with | mk u =>
  cases η with | mk w =>
  cases u with | up u' =>
  cases w with | up w' =>
  congr 2; exact Subtype.ext h

noncomputable instance instZero : Zero (FiberSpace.{u, v} E x) := ⟨⟨ULift.up 0⟩⟩

noncomputable instance instAdd : Add (FiberSpace.{u, v} E x) :=
  ⟨fun ξ η ↦ ⟨ULift.up (ξ.toULift.down + η.toULift.down)⟩⟩

noncomputable instance instNeg : Neg (FiberSpace.{u, v} E x) :=
  ⟨fun ξ ↦ ⟨ULift.up (-ξ.toULift.down)⟩⟩

noncomputable instance instSub : Sub (FiberSpace.{u, v} E x) :=
  ⟨fun ξ η ↦ ⟨ULift.up (ξ.toULift.down - η.toULift.down)⟩⟩

noncomputable instance instSMul : SMul ℂ (FiberSpace.{u, v} E x) :=
  ⟨fun c ξ ↦ ⟨ULift.up (c • ξ.toULift.down)⟩⟩

@[simp] theorem val_zero : (0 : FiberSpace.{u, v} E x).val = 0 := rfl

@[simp] theorem val_add (ξ η : FiberSpace.{u, v} E x) : (ξ + η).val = ξ.val + η.val := rfl

@[simp] theorem val_neg (ξ : FiberSpace.{u, v} E x) : (-ξ).val = -ξ.val := rfl

@[simp] theorem val_sub (ξ η : FiberSpace.{u, v} E x) : (ξ - η).val = ξ.val - η.val := rfl

@[simp] theorem val_smul (c : ℂ) (ξ : FiberSpace.{u, v} E x) : (c • ξ).val = c • ξ.val := rfl

noncomputable instance instAddCommGroup : AddCommGroup (FiberSpace.{u, v} E x) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  add_comm a b := ext (add_comm a.val b.val)

noncomputable instance instModule : Module ℂ (FiberSpace.{u, v} E x) where
  one_smul a := ext (one_smul ℂ a.val)
  mul_smul c₁ c₂ a := ext (mul_smul c₁ c₂ a.val)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.val b.val)
  add_smul c₁ c₂ a := ext (add_smul c₁ c₂ a.val)
  zero_smul a := ext (zero_smul ℂ a.val)

noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℂ (FiberSpace.{u, v} E x) where
  inner ξ η := ⟪ξ.val, η.val⟫_ℂ
  conj_inner_symm ξ η := inner_conj_symm ξ.val η.val
  re_inner_nonneg ξ := inner_self_nonneg (𝕜 := ℂ) (x := ξ.val)
  definite _ h := ext (inner_self_eq_zero.mp h)
  add_left ξ η ζ := inner_add_left ξ.val η.val ζ.val
  smul_left ξ η r := inner_smul_left ξ.val η.val r

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FiberSpace.{u, v} E x) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (FiberSpace.{u, v} E x) :=
  InnerProductSpace.ofCore _

theorem inner_def (ξ η : FiberSpace.{u, v} E x) : ⟪ξ, η⟫_ℂ = ⟪ξ.val, η.val⟫_ℂ := rfl

theorem norm_def (ξ : FiberSpace.{u, v} E x) : ‖ξ‖ = ‖ξ.val‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_def]

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → FiberSpace.{u, v} E x) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Linear isometry equivalence between `FiberSpace.{u, v} E x` and `fiberSubmodule E x`. -/
noncomputable def toSubmodule : FiberSpace.{u, v} E x ≃ₗᵢ[ℂ] fiberSubmodule E x where
  toFun ξ := ξ.toULift.down
  invFun u := ⟨ULift.up u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ξ := (norm_def ξ).symm

noncomputable instance instCompleteSpace : CompleteSpace (FiberSpace.{u, v} E x) := by
  have hcomp : CompleteSpace (fiberSubmodule E x) :=
    (isClosed_fiberSubmodule E x).completeSpace_coe
  exact ((toSubmodule (E := E) (x := x)).isometry.isUniformInducing.completeSpace_congr
    (toSubmodule (E := E) (x := x)).surjective).mpr hcomp

theorem isometry_val : Isometry (val (E := E) (x := x)) := by
  intro ξ η
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← val_sub, ← ofReal_norm, ← ofReal_norm, norm_def]

end FiberSpace

/-- Canonical orthonormal coordinate basis sections of `FiberSpace.{u, v} E`. -/
noncomputable def fiberBasis (E : ℕ → Set X) (n : ℕ) (x : X) : FiberSpace.{u, v} E x :=
  @dite _ (x ∈ E n) (Classical.propDecidable _)
    (fun hx ↦ FiberSpace.ofLp (lp.single 2 n (1 : ℂ)) fun m hm ↦ by
      by_cases hmn : m = n
      · subst hmn; exact absurd hx hm
      · exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 hmn)
    (fun _ ↦ 0)

theorem fiberBasis_eq_zero_of_not_mem {E : ℕ → Set X} {n : ℕ} {x : X} (hx : x ∉ E n) :
    fiberBasis.{u, v} E n x = 0 := by
  classical
  simp [fiberBasis, hx]

@[simp]
theorem fiberBasis_val_apply (E : ℕ → Set X) (n m : ℕ) (x : X) :
    (fiberBasis.{u, v} E n x).val m =
      @ite ℂ (m = n ∧ x ∈ E n) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hx : x ∈ E n
  · simp only [fiberBasis, hx, dite_true, FiberSpace.val_ofLp, and_true]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]
  · simp [fiberBasis, hx]

@[simp]
theorem inner_fiberBasis_left (E : ℕ → Set X) (n : ℕ) (x : X) (ξ : FiberSpace.{u, v} E x) :
    ⟪fiberBasis.{u, v} E n x, ξ⟫_ℂ = ξ.val n := by
  classical
  by_cases hx : x ∈ E n
  · simp only [fiberBasis, hx, dite_true, FiberSpace.inner_def, FiberSpace.val_ofLp,
      lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  · simp [fiberBasis, hx, ξ.val_eq_zero_of_not_mem hx]

@[simp]
theorem inner_fiberBasis_right (E : ℕ → Set X) (n : ℕ) (x : X) (ξ : FiberSpace.{u, v} E x) :
    ⟪ξ, fiberBasis.{u, v} E n x⟫_ℂ = starRingEnd ℂ (ξ.val n) := by
  rw [← inner_conj_symm, inner_fiberBasis_left]

@[simp]
theorem norm_fiberBasis (E : ℕ → Set X) (n : ℕ) (x : X) :
    ‖fiberBasis.{u, v} E n x‖ = @ite ℝ (x ∈ E n) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hx : x ∈ E n
  · simp [fiberBasis, hx, FiberSpace.norm_def, lp.norm_single]
  · simp [fiberBasis, hx]

/-- If $x \in E_n$, then the fiber `FiberSpace E x` is nontrivial. -/
theorem nontrivial_fiberSpace_of_mem {E : ℕ → Set X} {n : ℕ} {x : X} (hx : x ∈ E n) :
    Nontrivial (FiberSpace.{u, v} E x) :=
  ⟨⟨fiberBasis.{u, v} E n x, 0, fun h ↦ by
    have h1 := congrArg (fun ξ : FiberSpace.{u, v} E x ↦ ‖ξ‖) h
    rw [norm_fiberBasis, norm_zero] at h1
    simp [hx] at h1⟩⟩

/-- Coordinate expansion of any fiber vector in the `fiberBasis` orthonormal sequence. -/
theorem hasSum_fiberBasis {E : ℕ → Set X} {x : X} (ξ : FiberSpace.{u, v} E x) :
    HasSum (fun n : ℕ ↦ ξ.val n • fiberBasis.{u, v} E n x) ξ := by
  have hlp := lp.hasSum_single (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ξ.val
  have hterm (n : ℕ) : (ξ.val n • fiberBasis.{u, v} E n x).val = lp.single 2 n (ξ.val n) := by
    ext m
    by_cases hx : x ∈ E n
    · by_cases hmn : m = n
      · subst hmn; simp [hx]
      · simp [hx, hmn]
    · simp [ξ.val_eq_zero_of_not_mem hx]
  have hind := (FiberSpace.isometry_val (E := E) (x := x)).isUniformInducing.isInducing
  rw [HasSum] at hlp ⊢
  rw [hind.tendsto_nhds_iff]
  simpa only [Function.comp_def, FiberSpace.val_sum, hterm] using hlp

/-- Parseval identity for the norm squared of a fiber vector. -/
theorem hasSum_norm_sq_fiberSpace {E : ℕ → Set X} {x : X} (ξ : FiberSpace.{u, v} E x) :
    HasSum (fun n : ℕ ↦ ‖ξ.val n‖ ^ 2) (‖ξ‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) ξ.val
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, FiberSpace.norm_def] using h

/-- Parseval identity in `ℝ≥0∞` for the squared enorm of a fiber vector. -/
theorem tsum_enorm_sq_fiberSpace {E : ℕ → Set X} {x : X} (ξ : FiberSpace.{u, v} E x) :
    ∑' n : ℕ, ‖ξ.val n‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2 := by
  have h := hasSum_norm_sq_fiberSpace ξ
  have heq : (fun n : ℕ ↦ ‖ξ.val n‖ₑ ^ 2) = fun n : ℕ ↦ ENNReal.ofReal (‖ξ.val n‖ ^ 2) := by
    ext n; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable, h.tsum_eq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- When all support sets $E_n$ are measurable, `fiberBasis E` is a fundamental measurable
sequence for the coordinate bundle `FiberSpace E`. -/
theorem isFundamentalMeasurableSeq_fiberBasis [MeasurableSpace X] {E : ℕ → Set X}
    (hE : ∀ n : ℕ, MeasurableSet (E n)) :
    IsFundamentalMeasurableSeq (fiberBasis.{u, v} E) := by
  refine ⟨fun x ξ ↦ ?_, fun m n ↦ ?_⟩
  · have hsum := hasSum_fiberBasis ξ
    have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • fiberBasis.{u, v} E n x)
        atTop (𝓝 ξ) := hsum.tendsto_sum_nat
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · by_cases hmn : m = n
    · subst hmn
      have hfun : (fun x : X ↦ ⟪fiberBasis.{u, v} E m x, fiberBasis.{u, v} E m x⟫_ℂ) =
          (E m).indicator (fun _ ↦ (1 : ℂ)) := by
        ext x
        rw [inner_fiberBasis_left, fiberBasis_val_apply]
        by_cases hx : x ∈ E m <;> simp [hx]
      rw [hfun]; exact measurable_const.indicator (hE m)
    · have hfun : (fun x : X ↦ ⟪fiberBasis.{u, v} E m x, fiberBasis.{u, v} E n x⟫_ℂ) =
          fun _ ↦ 0 := by
        ext x; rw [inner_fiberBasis_left, fiberBasis_val_apply]; simp [hmn]
      rw [hfun]; exact measurable_const

/-- A section of `FiberSpace E` is `fiberBasis E`-measurable iff each coordinate function
$x \mapsto s(x)_n$ is measurable. -/
theorem isMeasurableSection_fiberBasis_iff [MeasurableSpace X] {E : ℕ → Set X}
    (s : ∀ x : X, FiberSpace.{u, v} E x) :
    IsMeasurableSection (fiberBasis.{u, v} E) s ↔
      ∀ n : ℕ, Measurable fun x : X ↦ (s x).val n := by
  simp only [isMeasurableSection_iff, inner_fiberBasis_left]

/-- Closed subspace of $\ell^2(\mathbb{N}, L^2(X, \nu))$ whose $n$-th coordinate vanishes
$\nu$-a.e. outside $E_n$. -/
def fiberLpSubspace [MeasurableSpace X] (E : ℕ → Set X) (ν : Measure X) :
    Submodule ℂ (lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2) where
  carrier := { α | ∀ n : ℕ, ∀ᵐ x ∂ν, x ∉ E n → (α n) x = 0 }
  add_mem' {α β} ha hb n := by
    filter_upwards [ha n, hb n, Lp.coeFn_add (α n) (β n)] with x hax hbx hadd hx
    change ((α n + β n : Lp ℂ 2 ν) : X → ℂ) x = 0
    rw [hadd, Pi.add_apply, hax hx, hbx hx, add_zero]
  zero_mem' n := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx _
    exact hx
  smul_mem' c α ha n := by
    filter_upwards [ha n, Lp.coeFn_smul c (α n)] with x hax hsmul hx
    change ((c • α n : Lp ℂ 2 ν) : X → ℂ) x = 0
    rw [hsmul, Pi.smul_apply, hax hx, smul_zero]

@[simp]
theorem mem_fiberLpSubspace [MeasurableSpace X] {E : ℕ → Set X} {ν : Measure X}
    {α : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2} :
    α ∈ fiberLpSubspace E ν ↔ ∀ n : ℕ, ∀ᵐ x ∂ν, x ∉ E n → (α n) x = 0 := Iff.rfl

/-- `fiberLpSubspace E ν` is closed in $\ell^2(\mathbb{N}, L^2(X, \nu))$. -/
theorem isClosed_fiberLpSubspace [MeasurableSpace X] (E : ℕ → Set X) (ν : Measure X) :
    IsClosed (fiberLpSubspace E ν : Set (lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)) := by
  have hEq : (fiberLpSubspace E ν : Set (lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)) =
      ⋂ n : ℕ, (lp.evalCLM ℂ (fun _ : ℕ ↦ Lp ℂ 2 ν) 2 n) ⁻¹'
        { f : Lp ℂ 2 ν | ∀ᵐ x ∂ν, x ∉ E n → f x = 0 } := by
    ext α; simp [mem_fiberLpSubspace, lp.evalCLM]
  rw [hEq]
  exact isClosed_iInter fun n ↦
    (TauCeti.isClosed_setOf_ae_imp_eq_zero (ν := ν) 2 (fun x ↦ x ∉ E n)).preimage
      (lp.evalCLM ℂ (fun _ : ℕ ↦ Lp ℂ 2 ν) 2 n).continuous

/-- Each coordinate function $x \mapsto s(x)_n$ of a square-integrable section belongs to
$L^2(X, \nu)$. -/
theorem memLp_coord_of_sqInt [MeasurableSpace X] {E : ℕ → Set X} {ν : Measure X}
    {s : ∀ x : X, FiberSpace.{u, v} E x}
    (hs : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s) (n : ℕ) :
    MemLp (fun x : X ↦ (s x).val n) 2 ν := by
  have hm : Measurable fun x : X ↦ (s x).val n :=
    (isMeasurableSection_fiberBasis_iff s).mp hs.1 n
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  have hle : ∫⁻ x, ‖(s x).val n‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ x, ‖s x‖ₑ ^ (2 : ℝ) ∂ν := by
    refine lintegral_mono fun x ↦ ?_
    have hpt : ‖(s x).val n‖ ≤ ‖s x‖ := by
      simpa only [FiberSpace.norm_def] using
        lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) (s x).val n
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpt) (by norm_num)
  have hlt : ∫⁻ x, ‖(s x).val n‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    refine hle.trans_lt ?_
    have hfin : ∫⁻ x, ‖s x‖ₑ ^ (2 : ℝ) ∂ν = ∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂ν := by
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfin]
    have hfi := hs.2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hfi
    exact hfi
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- Squared $L^2$-enorm of the $n$-th coordinate of a square-integrable section. -/
theorem eLpNorm_sq_coord [MeasurableSpace X] {E : ℕ → Set X} {ν : Measure X}
    {s : ∀ x : X, FiberSpace.{u, v} E x}
    (hs : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s) (n : ℕ) :
    ‖(memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)‖ₑ ^ 2 =
      ∫⁻ x, ‖(s x).val n‖ₑ ^ 2 ∂ν := by
  have hnorm : ‖(memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)‖ₑ =
      eLpNorm (fun x ↦ (s x).val n) 2 ν := by
    rw [← ofReal_norm, Lp.norm_toLp,
      ENNReal.ofReal_toReal (memLp_coord_of_sqInt hs n).eLpNorm_ne_top]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (p := 2) (by norm_num)
    ((isMeasurableSection_fiberBasis_iff s).mp hs.1 n).aestronglyMeasurable
  rw [hnorm]
  simpa only [ENNReal.rpow_two, NNReal.coe_ofNat, ENNReal.coe_ofNat] using hpow

/-- The coordinate $L^2(X, \nu)$ functions of a square-integrable section belong to
$\ell^2(\mathbb{N}, L^2(X, \nu))$. -/
theorem memEll2_of_sqInt [MeasurableSpace X] {E : ℕ → Set X} {ν : Measure X}
    {s : ∀ x : X, FiberSpace.{u, v} E x}
    (hs : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s) :
    Memℓp (fun n : ℕ ↦ (memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hmeas (n : ℕ) : Measurable fun x : X ↦ ‖(s x).val n‖ₑ ^ 2 :=
    (((isMeasurableSection_fiberBasis_iff s).mp hs.1 n).eNorm).pow_const 2
  have htsum : ∑' n : ℕ, ‖(memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)‖ₑ ^ 2 =
      ∫⁻ x, ‖s x‖ₑ ^ 2 ∂ν := by
    simp_rw [eLpNorm_sq_coord hs, ← lintegral_tsum fun n ↦ (hmeas n).aemeasurable,
      tsum_enorm_sq_fiberSpace]
  have hlt : ∫⁻ x, ‖s x‖ₑ ^ 2 ∂ν < ⊤ := by
    have hfin : ∫⁻ x, ‖s x‖ₑ ^ 2 ∂ν = ∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂ν := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfin]
    have hfi := hs.2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hfi
    exact hfi
  have hreal : ∑' n : ℕ, ENNReal.ofReal
      (‖(memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)‖ ^ (2 : ℝ)) < ⊤ := by
    have hfun : (fun n : ℕ ↦ ENNReal.ofReal
        (‖(memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)‖ ^ (2 : ℝ))) =
        fun n ↦ ‖(memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n)‖ₑ ^ 2 := by
      ext n
      rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hfun, htsum]; exact hlt
  exact (ENNReal.summable_toReal hreal.ne).congr fun n ↦
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

/-- Linear isometry embedding `DirectIntegralL2` for `FiberSpace E` into `fiberLpSubspace E ν`. -/
noncomputable def directIntegralFiberToLI [MeasurableSpace X] {E : ℕ → Set X}
    (hE : ∀ n : ℕ, MeasurableSet (E n)) (ν : Measure X) :
    DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν →ₗᵢ[ℂ]
      fiberLpSubspace E ν := by
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  let toSubFun : { s : ∀ x : X, FiberSpace.{u, v} E x //
      IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s } → fiberLpSubspace E ν := fun s ↦
    ⟨⟨fun n ↦ (memLp_coord_of_sqInt s.property n).toLp (fun x ↦
        (s.val x).val n), memEll2_of_sqInt s.property⟩,
      fun n ↦ by
        filter_upwards [(memLp_coord_of_sqInt s.property n).coeFn_toLp] with x hx hxnot
        rw [lp.coe_mk, hx]; exact (s.val x).val_eq_zero_of_not_mem hxnot⟩
  have hwd : ∀ s₁ s₂ : { s : ∀ x : X, FiberSpace.{u, v} E x //
        IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s },
      (directIntegralSetoid (fiberBasis.{u, v} E) ν).r s₁ s₂ → toSubFun s₁ = toSubFun s₂ := by
    intro s₁ s₂ h
    refine Subtype.ext (lp.ext (funext fun n ↦ ?_))
    exact MemLp.toLp_congr (memLp_coord_of_sqInt s₁.property n) (memLp_coord_of_sqInt s₂.property n)
      (h.mono fun x hx ↦ congrArg (fun ξ : FiberSpace.{u, v} E x ↦ ξ.val n) hx)
  exact
    { toFun := Quotient.lift toSubFun hwd
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
        refine Subtype.ext (lp.ext (funext fun n ↦ ?_))
        have hadd : (Quotient.lift toSubFun hwd
            (DirectIntegralL2.mk he ν s₁.val s₁.property +
                DirectIntegralL2.mk he ν s₂.val s₂.property)).val n =
            (memLp_coord_of_sqInt (s₁.property.add he s₂.property) n).toLp
              (fun x ↦ (s₁.val x + s₂.val x).val n) := by
          rw [DirectIntegralL2.mk_add]; rfl
        change (Quotient.lift toSubFun hwd
            (DirectIntegralL2.mk he ν s₁.val s₁.property +
                DirectIntegralL2.mk he ν s₂.val s₂.property)).val n =
          (memLp_coord_of_sqInt s₁.property n).toLp (fun x ↦ (s₁.val x).val n) +
            (memLp_coord_of_sqInt s₂.property n).toLp (fun x ↦ (s₂.val x).val n)
        rw [hadd, ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ by simp)
      map_smul' := fun c a ↦ Quotient.inductionOn a fun s ↦ by
        refine Subtype.ext (lp.ext (funext fun n ↦ ?_))
        have hsmul : (Quotient.lift toSubFun hwd
            (c • DirectIntegralL2.mk he ν s.val s.property)).val n =
            (memLp_coord_of_sqInt (s.property.smul c) n).toLp (fun x ↦ (c • s.val x).val n) := by
          rw [DirectIntegralL2.mk_smul]; rfl
        change (Quotient.lift toSubFun hwd (c • DirectIntegralL2.mk he ν s.val s.property)).val n =
          c • (memLp_coord_of_sqInt s.property n).toLp (fun x ↦ (s.val x).val n)
        rw [hsmul, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ by simp)
      norm_map' := fun a ↦ Quotient.inductionOn a fun s ↦ by
        change ‖(toSubFun s : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)‖ =
          ‖DirectIntegralL2.mk he ν s.val s.property‖
        have hsq_lhs : (‖(toSubFun s : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)‖ : ℝ) ^ 2 =
            ∑' n : ℕ, ‖(memLp_coord_of_sqInt s.property n).toLp (fun x ↦ (s.val x).val n)‖ ^ 2 := by
          have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num)
            (toSubFun s : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toSubFun, lp.coe_mk] using h.tsum_eq.symm
        have hmeas (n : ℕ) : Measurable fun x : X ↦ ‖(s.val x).val n‖ₑ ^ 2 :=
          (((isMeasurableSection_fiberBasis_iff s.val).mp s.property.1 n).eNorm).pow_const 2
        have hsum_lhs : Summable fun n : ℕ ↦
            ‖(memLp_coord_of_sqInt s.property n).toLp (fun x ↦ (s.val x).val n)‖ ^ 2 :=
          (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num)
            (toSubFun s : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)).summable.congr fun n ↦ by
              simp only [ENNReal.toReal_ofNat, Real.rpow_two]; rfl
        have hen : ENNReal.ofReal (‖(toSubFun s : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)‖ ^ 2) =
            ENNReal.ofReal (∫ x, ‖s.val x‖ ^ 2 ∂ν) := by
          rw [hsq_lhs, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_lhs]
          have hterm : (fun n : ℕ ↦ ENNReal.ofReal
              (‖(memLp_coord_of_sqInt s.property n).toLp (fun x ↦ (s.val x).val n)‖ ^ 2)) =
              fun n ↦ ‖(memLp_coord_of_sqInt s.property n).toLp (fun x ↦
                  (s.val x).val n)‖ₑ ^ 2 := by
            ext n; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          rw [hterm]
          simp_rw [eLpNorm_sq_coord s.property, ← lintegral_tsum fun n ↦ (hmeas n).aemeasurable,
            tsum_enorm_sq_fiberSpace]
          have hcongr : ∫⁻ x, ‖s.val x‖ₑ ^ 2 ∂ν = ∫⁻ x, ENNReal.ofReal (‖s.val x‖ ^ 2) ∂ν := by
            refine lintegral_congr fun x ↦ ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [hcongr,
            ← ofReal_integral_eq_lintegral_ofReal s.property.2
                (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        have hsq_eq : ‖(toSubFun s : lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2)‖ ^ 2 = ∫ x, ‖s.val x‖ ^ 2 ∂ν :=
          (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mp hen
        rw [norm_mk, ← hsq_eq, Real.sqrt_sq (norm_nonneg _)] }

/-- Isometric identification of `DirectIntegralL2` for the coordinate bundle `FiberSpace E`
with the closed subspace `fiberLpSubspace E ν` of $\ell^2(\mathbb{N}, L^2(X, \nu))$. -/
noncomputable def directIntegralFiberEquivLp [MeasurableSpace X] {E : ℕ → Set X}
    (hE : ∀ n : ℕ, MeasurableSet (E n)) (ν : Measure X) :
    DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν ≃ₗᵢ[ℂ]
      fiberLpSubspace E ν :=
  LinearIsometryEquiv.ofSurjective (directIntegralFiberToLI.{u, v} hE ν) fun α ↦ by
    classical
    let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
    let a₀ : ℕ → X → ℂ := fun n ↦ (Lp.aestronglyMeasurable (α.val n)).mk (α.val n)
    let a : ℕ → X → ℂ := fun n ↦ (E n).indicator (a₀ n)
    have ha_meas (n : ℕ) : Measurable (a n) :=
      ((Lp.aestronglyMeasurable (α.val n)).stronglyMeasurable_mk.measurable).indicator (hE n)
    have ha_ae (n : ℕ) : a n =ᵐ[ν] α.val n := by
      filter_upwards [(Lp.aestronglyMeasurable (α.val n)).ae_eq_mk, α.property n] with x hxmk hx0
      by_cases hx : x ∈ E n
      · simp [a, a₀, Set.indicator_of_mem hx, hxmk]
      · simp [a, Set.indicator_of_notMem hx, hx0 hx]
    have hnorm_a (n : ℕ) : ∫⁻ x, ‖a n x‖ₑ ^ 2 ∂ν = ‖α.val n‖ₑ ^ 2 := by
      have heq : eLpNorm (a n) 2 ν = ‖α.val n‖ₑ := by
        rw [eLpNorm_congr_ae (ha_ae n), ← ofReal_norm, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (p := 2) (by norm_num)
        (ha_meas n).aestronglyMeasurable
      rw [← heq]
      simpa only [ENNReal.rpow_two, NNReal.coe_ofNat, ENNReal.coe_ofNat] using hpow.symm
    have htsum_fin : ∫⁻ x, ∑' n : ℕ, ‖a n x‖ₑ ^ 2 ∂ν < ⊤ := by
      rw [lintegral_tsum fun n ↦ ((ha_meas n).eNorm.pow_const 2).aemeasurable]
      simp_rw [hnorm_a]
      have hlp := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) α.val
      have hfun : (fun n : ℕ ↦ ‖α.val n‖ₑ ^ 2) = fun n ↦ ENNReal.ofReal (‖α.val n‖ ^ 2) := by
        ext n; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hfun, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hlp.summable.congr fun n ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])]
      exact ENNReal.ofReal_lt_top
    let G : Set X := { x : X | ∑' n : ℕ, ‖a n x‖ₑ ^ 2 < ⊤ }
    have hG_meas : MeasurableSet G :=
      measurableSet_lt (Measurable.tsum fun n ↦ (ha_meas n).eNorm.pow_const 2) measurable_const
    have hG_ae : ∀ᵐ x ∂ν, x ∈ G := ae_lt_top
      (Measurable.tsum fun n ↦ (ha_meas n).eNorm.pow_const 2) htsum_fin.ne
    let s : ∀ x : X, FiberSpace.{u, v} E x := fun x ↦
      if hx : x ∈ G then
        FiberSpace.ofLp
          ⟨fun n ↦ a n x, by
            change Memℓp (fun n ↦ a n x) 2
            rw [memℓp_gen_iff (by norm_num)]
            have hreal : ∑' n : ℕ, ENNReal.ofReal (‖a n x‖ ^ (2 : ℝ)) < ⊤ := by
              have hfun : (fun n : ℕ ↦ ENNReal.ofReal (‖a n x‖ ^ (2 : ℝ))) =
                  fun n ↦ ‖a n x‖ₑ ^ 2 := by
                ext n; rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
              rw [hfun]; exact hx
            exact (ENNReal.summable_toReal hreal.ne).congr fun n ↦
              ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)⟩
          (fun n hn ↦ Set.indicator_of_notMem hn _)
      else 0
    have hs_val (n : ℕ) (x : X) : (s x).val n = G.indicator (a n) x := by
      by_cases hx : x ∈ G
      · simp [s, hx]
      · simp [s, hx]
    have hs_meas : IsMeasurableSection (fiberBasis.{u, v} E) s := by
      rw [isMeasurableSection_fiberBasis_iff]
      intro n
      have hfun : (fun x : X ↦ (s x).val n) = G.indicator (a n) := funext (hs_val n)
      rw [hfun]; exact (ha_meas n).indicator hG_meas
    have hs_sq : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s := by
      refine ⟨hs_meas, ?_⟩
      refine ⟨((he.measurable_norm hs_meas).pow_const 2).aestronglyMeasurable, ?_⟩
      have hlt : ∫⁻ x, ‖‖s x‖ ^ 2‖ₑ ∂ν ≤ ∫⁻ x, ∑' n : ℕ, ‖a n x‖ₑ ^ 2 ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← tsum_enorm_sq_fiberSpace]
        refine tsum_le_tsum fun n ↦ ?_
        rw [hs_val n x]
        by_cases hx : x ∈ G
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      exact hlt.trans_lt htsum_fin
    refine ⟨DirectIntegralL2.mk he ν s hs_sq, ?_⟩
    refine Subtype.ext (lp.ext (funext fun n ↦ ?_))
    change (memLp_coord_of_sqInt hs_sq n).toLp (fun x ↦ (s x).val n) = α.val n
    refine Lp.ext ?_
    filter_upwards [(memLp_coord_of_sqInt hs_sq n).coeFn_toLp, ha_ae n, hG_ae] with x hx1 hx2 hxG
    rw [hx1, hs_val n x, Set.indicator_of_mem hxG, hx2]

@[simp]
theorem directIntegralFiberEquivLp_mk_apply [MeasurableSpace X] {E : ℕ → Set X}
    (hE : ∀ n : ℕ, MeasurableSet (E n)) (ν : Measure X)
    (s : ∀ x : X, FiberSpace.{u, v} E x)
    (hs : IsSquareIntegrableSection (fiberBasis.{u, v} E) ν s) (n : ℕ) :
    ((directIntegralFiberEquivLp.{u, v} hE ν
      (DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν s hs)).val n) =
      (memLp_coord_of_sqInt hs n).toLp (fun x ↦ (s x).val n) := by
  have h : directIntegralFiberEquivLp.{u, v} hE ν
      (DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν s hs) =
      directIntegralFiberToLI.{u, v} hE ν
      (DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν s hs) :=
    congrFun (LinearIsometryEquiv.coe_ofSurjective (directIntegralFiberToLI.{u, v} hE ν) _) _
  exact congrArg (fun α : fiberLpSubspace E ν ↦ α.val n) h

/-- `DirectIntegralL2` for the coordinate Hilbert bundle `FiberSpace E` is complete. -/
noncomputable instance instCompleteSpaceDirectIntegralL2Fiber [MeasurableSpace X] {E : ℕ → Set X}
    (hE : ∀ n : ℕ, MeasurableSet (E n)) (ν : Measure X) :
    CompleteSpace (DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν) := by
  have hcomp : CompleteSpace (fiberLpSubspace E ν) :=
    (isClosed_fiberLpSubspace E ν).completeSpace_coe
  exact ((directIntegralFiberEquivLp.{u, v} hE ν).isometry.isUniformInducing.completeSpace_congr
    (directIntegralFiberEquivLp.{u, v} hE ν).surjective).mpr hcomp

end FiberBundle

section DiagMulOp

variable {X : Type u} {H : X → Type v}
  [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- Every element of `DirectIntegralL2` is represented by a square-integrable section. -/
theorem DirectIntegralL2.exists_mk [MeasurableSpace X] {e : ℕ → ∀ x : X, H x}
    {he : IsFundamentalMeasurableSeq e} {ν : Measure X} (a : DirectIntegralL2 he ν) :
    ∃ (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s),
      a = DirectIntegralL2.mk he ν s hs :=
  Quotient.inductionOn a fun s ↦ ⟨s.val, s.property, rfl⟩

/-- Fiberwise scalar multiplication operator field $x \mapsto \varphi(x)\,\mathrm{id}_{H(x)}$. -/
noncomputable def diagMulField (φ : X → ℂ) (x : X) : H x →L[ℂ] H x :=
  φ x • ContinuousLinearMap.id ℂ (H x)

@[simp]
theorem diagMulField_apply (φ : X → ℂ) (x : X) (ξ : H x) :
    diagMulField φ x ξ = φ x • ξ := rfl

variable [MeasurableSpace X]

/-- Any essentially bounded measurable complex function induces a bounded measurable diagonal
operator field. -/
theorem isBoundedMeasurableOpField_diagMulField (e : ℕ → ∀ x : X, H x) (ν : Measure X)
    {φ : X → ℂ} (hφ : Measurable φ) (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) :
    IsBoundedMeasurableOpField e ν (diagMulField (H := H) φ) := by
  obtain ⟨C, hC0, hC⟩ := hbd
  refine ⟨fun s hs ↦ hs.smul hφ, C, hC0, hC.mono fun x hx ↦ ?_⟩
  calc ‖diagMulField (H := H) φ x‖
      = ‖φ x‖ * ‖ContinuousLinearMap.id ℂ (H x)‖ := norm_smul _ _
    _ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ = ‖φ x‖ := mul_one _
    _ ≤ C := hx

/-- Multiplying a square-integrable section by an essentially bounded measurable function preserves
square-integrability. -/
theorem IsSquareIntegrableSection.smul_bounded {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {ν : Measure X} {s : ∀ x : X, H x}
    (hs : IsSquareIntegrableSection e ν s) {φ : X → ℂ} (hφ : Measurable φ)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) :
    IsSquareIntegrableSection e ν (fun x ↦ φ x • s x) :=
  (isBoundedMeasurableOpField_diagMulField e ν hφ hbd).isSquareIntegrableSection_apply he hs

/-- **Diagonal multiplication operator**
$M_\varphi = \int_X^\oplus \varphi(x)\,\mathrm{id}_{H(x)}\,d\nu(x)$ on `DirectIntegralL2`. -/
noncomputable def diagMulOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (φ : X → ℂ) (hφ : Measurable φ)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) :
    DirectIntegralL2 he ν →L[ℂ] DirectIntegralL2 he ν :=
  decomposableOp he ν (diagMulField φ) (isBoundedMeasurableOpField_diagMulField e ν hφ hbd)

@[simp]
theorem diagMulOp_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (s : ∀ x : X, H x) (hs : IsSquareIntegrableSection e ν s) :
    diagMulOp he ν φ hφ hbd (DirectIntegralL2.mk he ν s hs) =
      DirectIntegralL2.mk he ν (fun x ↦ φ x • s x) (hs.smul_bounded he hφ hbd) :=
  rfl

/-- Diagonal multiplication operators commute with every decomposable operator. -/
theorem diagMulOp_comm_decomposableOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (φ : X → ℂ) (hφ : Measurable φ)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (T : ∀ x : X, H x →L[ℂ] H x) (hT : IsBoundedMeasurableOpField e ν T) :
    (diagMulOp he ν φ hφ hbd).comp (decomposableOp he ν T hT) =
      (decomposableOp he ν T hT).comp (diagMulOp he ν φ hφ hbd) := by
  ext a
  obtain ⟨s, hs, rfl⟩ := DirectIntegralL2.exists_mk a
  simp only [ContinuousLinearMap.comp_apply, diagMulOp_mk, decomposableOp_mk]
  rw [DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ ((T x).map_smul (φ x) (s x)).symm

/-- Adjoint inner-product identity for diagonal multiplication operators. -/
theorem inner_diagMulOp_right {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (φ : X → ℂ) (hφ : Measurable φ)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) (a b : DirectIntegralL2 he ν) :
    ⟪a, diagMulOp he ν φ hφ hbd b⟫_ℂ =
      ⟪diagMulOp he ν (star φ) (continuous_star.measurable.comp hφ)
        (by obtain ⟨C, hC0, hC⟩ := hbd; exact ⟨C, hC0, hC.mono fun x hx ↦ by simpa using hx⟩)
        a, b⟫_ℂ := by
  obtain ⟨s₁, hs₁, rfl⟩ := DirectIntegralL2.exists_mk a
  obtain ⟨s₂, hs₂, rfl⟩ := DirectIntegralL2.exists_mk b
  rw [diagMulOp_mk, diagMulOp_mk, inner_mk_mk, inner_mk_mk]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [inner_smul_right, inner_smul_left]

end DiagMulOp

end MeasureTheory
