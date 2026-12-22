/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous

/-!
# Strict Positive Definiteness, Exponential Independence, and Bochner--Wendland Criteria

This file develops strict positive definiteness on finite configurations of pairwise distinct points
for scalar kernels `K : X → X → 𝕜` and translation-invariant functions `F : G → ℂ`: nodal
invertibility, permanence under cone/analytic operations, Schur--Oppenheim Hadamard strictness,
arbitrary-dimension local linear independence of Fourier characters on open balls, Bochner's
open-support strict positivity theorem, and Wendland's $L^1$ strict positive-definiteness theorem.

## Main declarations

* `Matrix.IsStrictlyPosDef`, `TauCeti.IsStrictlyPositiveDefiniteSub`: strict positive definiteness
  for scalar kernels and translation-invariant functions.
* `Matrix.IsStrictlyPosDef.posSemidef`, `Matrix.IsStrictlyPosDef.posDef_submatrix`,
  `Matrix.IsStrictlyPosDef.isUnit_submatrix`, `Matrix.IsStrictlyPosDef.det_submatrix_pos`,
  `Matrix.IsStrictlyPosDef.exp`, `Matrix.isStrictlyPosDef_ofReal_iff`: nodal invertibility and
  algebraic/analytic permanence.
* `Matrix.PosDef.hadamard_posSemidef`, `Matrix.IsStrictlyPosDef.hadamard_posSemidef`,
  `InnerProductSpace.exists_forall_inner_ne_zero`,
  `TauCeti.eq_zero_of_sum_fourierAtom_eq_zero_on_ball`: Schur--Oppenheim Hadamard strictness and
  local exponential linear independence.
* `TauCeti.isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos`,
  `TauCeti.isStrictlyPositiveDefiniteSub_charFun_of_open_pos`,
  `TauCeti.IsPositiveDefiniteSub.isStrictlyPositiveDefiniteSub_of_integrable`: Bochner open-support
  and Wendland $L^1$ strict positive-definiteness theorems.
-/

public section

open Matrix Filter MeasureTheory
open ComplexConjugate
open scoped ComplexOrder Topology InnerProductSpace MatrixOrder FourierTransform ENNReal
/-! ### Strictly positive-definite kernels and functions -/

namespace Matrix
section Defs

variable {X 𝕜 : Type*} [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]

/-- A scalar kernel `K : X → X → 𝕜` is **strictly positive definite** if it is Hermitian and for
every `n : ℕ` and every injective tuple `x : Fin n → X` of pairwise distinct points, the `n × n`
nodal matrix `(i, j) ↦ K (x i) (x j)` is positive definite. -/
def IsStrictlyPosDef (K : X → X → 𝕜) : Prop :=
  (Matrix.of K).IsHermitian ∧ ∀ (n : ℕ) (x : Fin n → X),
    Function.Injective x → (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).PosDef

/-- Definitional equivalence for `Matrix.IsStrictlyPosDef`. -/
@[grind =]
theorem isStrictlyPosDef_iff {K : X → X → 𝕜} :
    IsStrictlyPosDef K ↔ (Matrix.of K).IsHermitian ∧
      ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
        (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).PosDef := Iff.rfl

/-- A strictly positive-definite kernel is Hermitian. -/
theorem IsStrictlyPosDef.isHermitian {K : X → X → 𝕜} (hK : IsStrictlyPosDef K) :
    (Matrix.of K).IsHermitian := hK.1

end Defs
section RCLikeDefs

variable {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜}

private theorem quadForm_im_eq_zero_of_conj_symm {ι : Type*} [Fintype ι]
    (hsymm : ∀ x y : X, conj (K x y) = K y x) (x : ι → X) (c : ι → 𝕜) :
    RCLike.im (∑ i, ∑ j, conj (c i) * K (x i) (x j) * c j) = 0 := by
  let S : 𝕜 := ∑ i, ∑ j, conj (c i) * K (x i) (x j) * c j
  have hconj : conj S = S := by
    simp only [S, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hsymm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact RCLike.conj_eq_iff_im.mp hconj

/-- Quadratic-form characterization of `Matrix.IsStrictlyPosDef` over an `RCLike` scalar field in
the `ComplexOrder` partial order. -/
theorem isStrictlyPosDef_iff_sum_pos : IsStrictlyPosDef K ↔ (∀ x y : X, conj (K x y) = K y x) ∧
    ∀ (n : ℕ) (x : Fin n → X), Function.Injective x → ∀ c : Fin n → 𝕜, c ≠ 0 →
      0 < ∑ i, ∑ j, conj (c i) * K (x i) (x j) * c j := by
  rw [isStrictlyPosDef_iff]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨fun x y ↦ by simpa only [of_apply, RCLike.star_def] using hH.apply y x,
      fun n x hx c hc ↦ ((posDef_iff_dotProduct_mulVec.mp (hpos n x hx)).2 hc).trans_eq ?_⟩
    simp [dotProduct, mulVec, RCLike.star_def, Finset.mul_sum, mul_assoc]
  · rintro ⟨hsymm, hpos⟩
    have hH : (Matrix.of K).IsHermitian := by
      ext x y; simpa only [conjTranspose_apply, of_apply, RCLike.star_def] using hsymm y x
    refine ⟨hH, fun n x hx ↦ posDef_iff_dotProduct_mulVec.mpr ⟨hH.submatrix x, fun c hc ↦ ?_⟩⟩
    refine (hpos n x hx c hc).trans_eq ?_
    simp [dotProduct, mulVec, RCLike.star_def, Finset.mul_sum, mul_assoc]

/-- Real-part quadratic-form characterization of `Matrix.IsStrictlyPosDef` over an `RCLike` scalar
field. -/
theorem isStrictlyPosDef_iff_re_sum_pos : IsStrictlyPosDef K ↔ (∀ x y : X, conj (K x y) = K y x) ∧
    ∀ (n : ℕ) (x : Fin n → X), Function.Injective x → ∀ c : Fin n → 𝕜, c ≠ 0 →
      0 < RCLike.re (∑ i, ∑ j, conj (c i) * K (x i) (x j) * c j) := by
  rw [isStrictlyPosDef_iff_sum_pos]
  refine and_congr_right fun hsymm ↦
    forall_congr' fun _ ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦
      forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [RCLike.pos_iff]
  exact and_iff_left (quadForm_im_eq_zero_of_conj_symm hsymm x c)
end RCLikeDefs
end Matrix

namespace TauCeti
section SubDefs

variable {G : Type*} [AddCommGroup G] {F : G → ℂ}

/-- A complex-valued function `F : G → ℂ` on an additive commutative group `G` is **strictly
difference-positive-definite** if the translation-invariant kernel `(a, b) ↦ F (a - b)` is strictly
positive definite on `G`. -/
def IsStrictlyPositiveDefiniteSub (F : G → ℂ) : Prop :=
  Matrix.IsStrictlyPosDef fun a b : G ↦ F (a - b)

/-- Definitional equivalence for `TauCeti.IsStrictlyPositiveDefiniteSub`. -/
@[grind =]
theorem isStrictlyPositiveDefiniteSub_iff :
    IsStrictlyPositiveDefiniteSub F ↔ Matrix.IsStrictlyPosDef fun a b : G ↦ F (a - b) := Iff.rfl

/-- Quadratic-form characterization of `TauCeti.IsStrictlyPositiveDefiniteSub`. -/
theorem isStrictlyPositiveDefiniteSub_iff_sum_pos : IsStrictlyPositiveDefiniteSub F ↔
    (∀ a b : G, conj (F (a - b)) = F (b - a)) ∧ ∀ (n : ℕ) (x : Fin n → G), Function.Injective x →
      ∀ c : Fin n → ℂ, c ≠ 0 → 0 < ∑ i, ∑ j, conj (c i) * F (x i - x j) * c j :=
  Matrix.isStrictlyPosDef_iff_sum_pos
end SubDefs
end TauCeti
/-! ### Algebraic permanence and nodal invertibility -/

namespace Matrix
namespace IsStrictlyPosDef
section NodalPermanence

variable {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜}

/-- For any finite index type `I` and injective family `x : I → X`, a strictly positive-definite
kernel induces a positive-definite `I × I` nodal matrix. -/
theorem posDef_submatrix {I : Type*} [Finite I] (hK : IsStrictlyPosDef K) {x : I → X}
    (hx : Function.Injective x) :
    (Matrix.of fun i j : I ↦ K (x i) (x j)).PosDef := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hfin := hK.2 (Fintype.card I) (x ∘ e.symm) (hx.comp e.symm.injective)
  have heq : (Matrix.of fun i j : Fin (Fintype.card I) ↦ K (x (e.symm i)) (x (e.symm j))).submatrix
      e e = Matrix.of fun i j : I ↦ K (x i) (x j) := by ext; simp
  exact heq ▸ hfin.submatrix e.injective

/-- Every strictly positive-definite kernel is positive semidefinite via fiberwise grouping of
repeated evaluation points. -/
theorem posSemidef (hK : IsStrictlyPosDef K) : Matrix.PosSemidef K := by
  classical
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ hK.1.apply b a, fun v c ↦ ?_⟩
  let s : Finset X := Finset.univ.image v
  let d : s → 𝕜 := fun u ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ v i = u.val), c i
  have hgroup : (∑ i, ∑ j, star (c i) * K (v i) (v j) * c j) =
      star d ⬝ᵥ ((Matrix.of fun u w : s ↦ K u.val w.val) *ᵥ d) := by
    have h1 : (∑ i, ∑ j, star (c i) * K (v i) (v j) * c j) =
        ∑ u ∈ s, ∑ w ∈ s,
          star (∑ i ∈ Finset.univ.filter (fun i ↦ v i = u), c i) * K u w *
            (∑ j ∈ Finset.univ.filter (fun j ↦ v j = w), c j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := s)
        (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hinner (i : _) (hi : i ∈ Finset.univ.filter (fun i ↦ v i = u)) :
          (∑ j, star (c i) * K (v i) (v j) * c j) =
            ∑ w ∈ s, star (c i) * K u w *
              (∑ j ∈ Finset.univ.filter (fun j ↦ v j = w), c j) := by
        rw [(Finset.mem_filter.mp hi).2,
          ← Finset.sum_fiberwise_of_maps_to (g := v) (t := s)
            (fun j _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ j))]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_sum, Finset.sum_mul]
    rw [h1]
    simp only [dotProduct, mulVec, of_apply, Pi.star_apply, Finset.mul_sum, d,
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hgroup]
  exact (hK.posDef_submatrix Subtype.coe_injective).posSemidef.dotProduct_mulVec_nonneg d

/-- Every diagonal entry `K x x` of a strictly positive-definite kernel is strictly positive. -/
theorem diag_pos (hK : IsStrictlyPosDef K) (x : X) : 0 < K x x := by
  have hinj : Function.Injective (fun _ : Fin 1 ↦ x) := fun i j _ ↦ Subsingleton.elim i j
  simpa using (hK.2 1 (fun _ ↦ x) hinj).diag_pos (i := 0)

/-- Every diagonal entry of a strictly positive-definite kernel has strictly positive real part. -/
theorem re_diag_pos (hK : IsStrictlyPosDef K) (x : X) : 0 < RCLike.re (K x x) :=
  (RCLike.pos_iff.mp (hK.diag_pos x)).1

/-- Every finite injective nodal matrix of `K` is invertible. -/
theorem isUnit_submatrix {I : Type*} [Fintype I] [DecidableEq I] (hK : IsStrictlyPosDef K)
    {x : I → X} (hx : Function.Injective x) : IsUnit (Matrix.of fun i j : I ↦ K (x i) (x j)) :=
  (hK.posDef_submatrix hx).isUnit

/-- Every finite injective nodal matrix of `K` has strictly positive determinant. -/
theorem det_submatrix_pos {I : Type*} [Fintype I] [DecidableEq I] (hK : IsStrictlyPosDef K)
    {x : I → X} (hx : Function.Injective x) : 0 < (Matrix.of fun i j : I ↦ K (x i) (x j)).det := by
  have hpos := hK.posDef_submatrix hx
  rw [hpos.isHermitian.det_eq_prod_eigenvalues]
  simpa only [← RCLike.ofReal_prod, RCLike.ofReal_pos] using
    Finset.prod_pos fun i _ ↦ hpos.eigenvalues_pos i

/-- Every finite injective nodal matrix of `K` has strictly positive real determinant. -/
theorem re_det_submatrix_pos {I : Type*} [Fintype I] [DecidableEq I] (hK : IsStrictlyPosDef K)
    {x : I → X} (hx : Function.Injective x) :
    0 < RCLike.re (Matrix.of fun i j : I ↦ K (x i) (x j)).det :=
  (RCLike.pos_iff.mp (hK.det_submatrix_pos hx)).1

end NodalPermanence
section Operations

variable {X Y 𝕜 : Type*} [RCLike 𝕜] {K M : X → X → 𝕜}

/-- Adding a positive-semidefinite kernel preserves strict positive definiteness. -/
theorem add_posSemidef (hK : IsStrictlyPosDef K) (hM : Matrix.PosSemidef M) :
    IsStrictlyPosDef fun x y ↦ K x y + M x y :=
  ⟨hK.1.add hM.1, fun n x hx ↦ (hK.2 n x hx).add_posSemidef (hM.submatrix x)⟩

/-- The sum of two strictly positive-definite kernels is strictly positive definite. -/
theorem add (hK : IsStrictlyPosDef K) (hM : IsStrictlyPosDef M) :
    IsStrictlyPosDef fun x y ↦ K x y + M x y := hK.add_posSemidef hM.posSemidef

/-- Scaling by a strictly positive real scalar preserves strict positive definiteness. -/
theorem smul_of_pos {c : ℝ} (hc : 0 < c) (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef (c • K) :=
  ⟨IsSelfAdjoint.smul (.of_nonneg hc.le) hK.1,
    fun n x hx ↦ (hK.2 n x hx).smul (RCLike.ofReal_pos.mpr hc)⟩

/-- Multiplying entrywise by a positive real scalar preserves strict positive definiteness. -/
theorem const_mul_of_pos {c : ℝ} (hc : 0 < c) (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef fun x y ↦ (c : 𝕜) * K x y := by
  have heq : (c • K) = fun x y ↦ (c : 𝕜) * K x y := by ext; simp [RCLike.real_smul_eq_coe_mul]
  exact heq ▸ hK.smul_of_pos hc

/-- Entrywise conjugation preserves strict positive definiteness. -/
theorem «conj» (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef fun x y ↦ conj (K x y) := by
  obtain ⟨hsymm, hpos⟩ := isStrictlyPosDef_iff_sum_pos.mp hK
  refine isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ by simpa using congrArg conj (hsymm x y),
    fun n x hx c hc ↦ ?_⟩
  have hc' : (fun i ↦ conj (c i)) ≠ 0 := fun h ↦ hc <| funext fun i ↦ by
    simpa using congrArg conj (congrFun h i)
  have h := hpos n x hx (fun i ↦ conj (c i)) hc'
  rw [Finset.sum_comm]
  refine h.trans_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hsymm (x i) (x j), starRingEnd_self_apply]
  ring

/-- Pulling back along an injective map preserves strict positive definiteness. -/
theorem comp_injective {g : Y → X} (hK : IsStrictlyPosDef K) (hg : Function.Injective g) :
    IsStrictlyPosDef fun y₁ y₂ ↦ K (g y₁) (g y₂) :=
  ⟨hK.1.submatrix g, fun n y hy ↦ hK.2 n (g ∘ y) (hg.comp hy)⟩
end Operations
end IsStrictlyPosDef

/-- Entrywise conjugation preserves and reflects strict positive definiteness. -/
@[simp]
theorem isStrictlyPosDef_conj_iff {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜} :
    IsStrictlyPosDef (fun x y ↦ conj (K x y)) ↔ IsStrictlyPosDef K :=
  ⟨fun h ↦ by simpa using h.conj, IsStrictlyPosDef.conj⟩

/-- A real kernel `M : X → X → ℝ` is strictly positive definite over `ℝ` if and only if its scalar
lift `(x, y) ↦ (M x y : 𝕜)` is strictly positive definite over `𝕜`. -/
@[simp]
theorem isStrictlyPosDef_ofReal_iff {X 𝕜 : Type*} [RCLike 𝕜] {M : X → X → ℝ} :
    IsStrictlyPosDef (fun x y : X ↦ (M x y : 𝕜)) ↔ IsStrictlyPosDef M := by
  rw [isStrictlyPosDef_iff_re_sum_pos, isStrictlyPosDef_iff_re_sum_pos]
  constructor
  · rintro ⟨hsymm, hpos⟩
    refine ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
    · have h := hsymm x y; rw [RCLike.conj_ofReal] at h; simpa using RCLike.ofReal_injective h
    · have hc' : (fun i ↦ (c i : 𝕜)) ≠ 0 := fun h ↦ hc <| funext fun i ↦
        RCLike.ofReal_injective (by simpa using congrFun h i : (c i : 𝕜) = (0 : ℝ))
      simpa [map_sum] using hpos n x hx (fun i ↦ (c i : 𝕜)) hc'
  · rintro ⟨hsymm, hpos⟩
    have hsymm' (a b : X) : M a b = M b a := by simpa using hsymm a b
    refine ⟨fun a b ↦ by simp [hsymm' a b], fun n x hx c hc ↦ ?_⟩
    simp only [map_sum]
    have hterm (i j : Fin n) : RCLike.re (conj (c i) * (M (x i) (x j) : 𝕜) * c j) =
        conj (RCLike.re (c i)) * M (x i) (x j) * RCLike.re (c j) +
          conj (RCLike.im (c i)) * M (x i) (x j) * RCLike.im (c j) := by
      simp [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hpsd : Matrix.PosSemidef M :=
      (isStrictlyPosDef_iff_re_sum_pos.mpr ⟨hsymm, hpos⟩).posSemidef
    have hnn (w : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, conj (w i) * M (x i) (x j) * w j := by
      simpa [RCLike.star_def] using (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x w
    obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc
    have hri : RCLike.re (c i₀) ≠ 0 ∨ RCLike.im (c i₀) ≠ 0 := by
      by_contra! h0; exact hi₀ (RCLike.ext (by simp [h0.1]) (by simp [h0.2]))
    rcases hri with hre | him
    · exact add_pos_of_pos_of_nonneg
        (by simpa using hpos n x hx _ (fun h ↦ hre (congrFun h i₀))) (hnn fun i ↦ RCLike.im (c i))
    · exact add_pos_of_nonneg_of_pos (hnn fun i ↦ RCLike.re (c i))
        (by simpa using hpos n x hx _ (fun h ↦ him (congrFun h i₀)))

namespace IsStrictlyPosDef
section RealPartAndExp

variable {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜}

/-- The scalar-lifted real-part kernel `(x, y) ↦ (RCLike.re (K x y) : 𝕜)` preserves strict positive
definiteness. -/
theorem ofReal_re (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef fun x y ↦ (RCLike.re (K x y) : 𝕜) := by
  have hsum := (hK.add hK.conj).smul_of_pos (c := 2⁻¹) (by positivity)
  have heq : ((2⁻¹ : ℝ) • fun x y ↦ K x y + conj (K x y)) =
      fun x y ↦ (RCLike.re (K x y) : 𝕜) := by
    ext x y; apply RCLike.ext
    · simp [RCLike.smul_re]; ring
    · simp [RCLike.smul_im]
  exact heq ▸ hsum

/-- The real-part kernel `(x, y) ↦ RCLike.re (K x y)` is strictly positive definite over `ℝ`. -/
theorem re (hK : IsStrictlyPosDef K) : IsStrictlyPosDef fun x y ↦ RCLike.re (K x y) :=
  (isStrictlyPosDef_ofReal_iff (𝕜 := 𝕜)).mp hK.ofReal_re

/-- Entrywise `NormedSpace.exp` preserves strict positive definiteness. -/
theorem exp (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef fun x y ↦ NormedSpace.exp (K x y) := by
  have h := hK.add_posSemidef hK.posSemidef.exp_sub_self
  have heq : (fun x y ↦ K x y + (NormedSpace.exp (K x y) - K x y)) =
      fun x y ↦ NormedSpace.exp (K x y) := by ext; abel
  exact heq ▸ h

/-- Entrywise application of `Real.exp` preserves strict positive definiteness of a real kernel. -/
theorem real_exp {K : X → X → ℝ} (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef fun x y ↦ Real.exp (K x y) := by simpa [Real.exp_eq_exp_ℝ] using hK.exp

/-- Entrywise application of `Complex.exp` preserves strict positive definiteness. -/
theorem complex_exp {K : X → X → ℂ} (hK : IsStrictlyPosDef K) :
    IsStrictlyPosDef fun x y ↦ Complex.exp (K x y) := by simpa [Complex.exp_eq_exp_ℂ] using hK.exp
end RealPartAndExp
end IsStrictlyPosDef
section KernelWitnesses

/-- The Kronecker identity kernel `1 : Matrix X X 𝕜` is strictly positive definite. -/
theorem isStrictlyPosDef_one {X 𝕜 : Type*} [DecidableEq X] [RCLike 𝕜] :
    IsStrictlyPosDef (1 : Matrix X X 𝕜) := by
  refine ⟨isHermitian_one, fun n x hx ↦ ?_⟩
  have heq : (Matrix.of fun i j : Fin n ↦ (1 : Matrix X X 𝕜) (x i) (x j)) = 1 := by
    ext i j; simp [Matrix.one_apply, hx.eq_iff]
  exact heq.symm ▸ PosDef.one

/-- On any nontrivial domain `X`, no constant kernel `(x, y) ↦ c` is strictly positive definite. -/
theorem not_isStrictlyPosDef_const {X 𝕜 : Type*} [Nontrivial X] [RCLike 𝕜] (c : 𝕜) :
    ¬ IsStrictlyPosDef (fun _ _ : X ↦ c) := by
  intro h
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hinj : Function.Injective ![x₀, x₁] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hw : (![(1 : 𝕜), -1] : Fin 2 → 𝕜) ≠ 0 := fun hc ↦ one_ne_zero (congrFun hc 0)
  have hpos := (isStrictlyPosDef_iff_sum_pos.mp h).2 2 ![x₀, x₁] hinj ![1, -1] hw
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, map_one, map_neg] at hpos
  have hzero : (1 * c * 1 + 1 * c * (-1)) + ((-1) * c * 1 + (-1) * c * (-1)) = (0 : 𝕜) := by ring
  exact lt_irrefl (0 : 𝕜) (hzero ▸ hpos)
end KernelWitnesses
end Matrix

namespace TauCeti
section SubPermanence

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {F L : G → ℂ}

namespace IsStrictlyPositiveDefiniteSub

/-- Every strictly difference-positive-definite function is difference-positive-definite. -/
theorem isPositiveDefiniteSub (hF : IsStrictlyPositiveDefiniteSub F) : IsPositiveDefiniteSub F :=
  IsPositiveDefiniteSub.of_posSemidef hF.posSemidef

/-- Every strictly difference-positive-definite function has strictly positive real part at `0`. -/
theorem map_zero_re_pos (hF : IsStrictlyPositiveDefiniteSub F) : 0 < (F 0).re := by
  simpa using hF.re_diag_pos (0 : G)

/-- Adding a difference-positive-definite function preserves strict positivity. -/
theorem add_isPositiveDefiniteSub (hF : IsStrictlyPositiveDefiniteSub F)
    (hL : IsPositiveDefiniteSub L) :
    IsStrictlyPositiveDefiniteSub fun x ↦ F x + L x :=
  Matrix.IsStrictlyPosDef.add_posSemidef hF hL.posSemidef

/-- Strict difference-positive-definiteness is closed under addition. -/
theorem add (hF : IsStrictlyPositiveDefiniteSub F) (hL : IsStrictlyPositiveDefiniteSub L) :
    IsStrictlyPositiveDefiniteSub fun x ↦ F x + L x :=
  hF.add_isPositiveDefiniteSub hL.isPositiveDefiniteSub

/-- Positive real scaling preserves strict difference-positive-definiteness. -/
theorem real_smul_of_pos {c : ℝ} (hc : 0 < c) (hF : IsStrictlyPositiveDefiniteSub F) :
    IsStrictlyPositiveDefiniteSub fun x ↦ c • F x := Matrix.IsStrictlyPosDef.smul_of_pos hc hF

/-- Pointwise conjugation preserves strict difference-positive-definiteness. -/
theorem «conj» (hF : IsStrictlyPositiveDefiniteSub F) :
    IsStrictlyPositiveDefiniteSub fun x ↦ conj (F x) := Matrix.IsStrictlyPosDef.conj hF

/-- Taking the real part preserves strict difference-positive-definiteness. -/
theorem re (hF : IsStrictlyPositiveDefiniteSub F) :
    IsStrictlyPositiveDefiniteSub fun x ↦ ((F x).re : ℂ) := Matrix.IsStrictlyPosDef.ofReal_re hF

/-- Composition with `Complex.exp` preserves strict difference-positive-definiteness. -/
theorem exp (hF : IsStrictlyPositiveDefiniteSub F) :
    IsStrictlyPositiveDefiniteSub fun x ↦ Complex.exp (F x) :=
  Matrix.IsStrictlyPosDef.complex_exp hF

/-- Injective additive pullback preserves strict difference-positive-definiteness. -/
theorem comp_injective_addMonoidHom (hF : IsStrictlyPositiveDefiniteSub F)
    (φ : H →+ G) (hφ : Function.Injective φ) :
    IsStrictlyPositiveDefiniteSub fun x ↦ F (φ x) := by
  rw [isStrictlyPositiveDefiniteSub_iff]
  have heq : (fun x y : H ↦ F (φ x - φ y)) = fun x y : H ↦ F (φ (x - y)) := by
    ext x y; rw [map_sub]
  exact heq ▸ Matrix.IsStrictlyPosDef.comp_injective hF hφ

/-- Nonzero scalar rescaling of the argument preserves strict difference-positive-definiteness. -/
theorem comp_smul_of_ne_zero {𝕜 V : Type*} [DivisionRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {F : V → ℂ} (hF : IsStrictlyPositiveDefiniteSub F) {c : 𝕜} (hc : c ≠ 0) :
    IsStrictlyPositiveDefiniteSub fun v ↦ F (c • v) := by
  rw [isStrictlyPositiveDefiniteSub_iff]
  have heq : (fun x y : V ↦ F (c • x - c • y)) = fun x y : V ↦ F (c • (x - y)) := by
    ext x y; rw [smul_sub]
  exact heq ▸ Matrix.IsStrictlyPosDef.comp_injective hF (smul_right_injective V hc)
end IsStrictlyPositiveDefiniteSub

/-- Pointwise conjugation preserves and reflects strict difference-positive-definiteness. -/
@[simp]
theorem isStrictlyPositiveDefiniteSub_conj_iff :
    IsStrictlyPositiveDefiniteSub (fun x ↦ conj (F x)) ↔ IsStrictlyPositiveDefiniteSub F :=
  Matrix.isStrictlyPosDef_conj_iff

/-- The indicator `x ↦ if x = 0 then 1 else 0` is strictly difference-positive-definite. -/
theorem isStrictlyPositiveDefiniteSub_ite_zero [DecidableEq G] :
    IsStrictlyPositiveDefiniteSub (fun x : G ↦ if x = 0 then (1 : ℂ) else 0) := by
  rw [isStrictlyPositiveDefiniteSub_iff]
  have heq : (1 : Matrix G G ℂ) = fun a b : G ↦ if a - b = 0 then (1 : ℂ) else 0 := by
    ext a b; simp [Matrix.one_apply, sub_eq_zero]
  exact heq ▸ Matrix.isStrictlyPosDef_one

/-- On any nontrivial additive commutative group, no constant function is strictly positive. -/
theorem not_isStrictlyPositiveDefiniteSub_const [Nontrivial G] (c : ℂ) :
    ¬ IsStrictlyPositiveDefiniteSub (fun _ : G ↦ c) :=
  Matrix.not_isStrictlyPosDef_const c
end SubPermanence
end TauCeti
/-! ### Schur--Oppenheim Hadamard strictness and local exponential linear independence -/

namespace Matrix

/-- **Schur--Oppenheim Hadamard strictness (matrices).** If `A` is positive definite and `B` is
positive semidefinite with strictly positive diagonal, then `A ⊙ B` is positive definite. -/
theorem PosDef.hadamard_posSemidef {I 𝕜 : Type*} [Finite I] [RCLike 𝕜] {A B : Matrix I I 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) (hdiag : ∀ i, 0 < RCLike.re (B i i)) :
    (A ⊙ B).PosDef := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨W, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  refine PosDef.of_dotProduct_mulVec_pos ((hA.posSemidef.hadamard hB).isHermitian) fun z hz ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
  have hs₀ : ∃ s : I, W s i₀ ≠ 0 := by
    by_contra! hzero
    have hBii : (star W * W) i₀ i₀ = 0 := by
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, hzero]
    have := hdiag i₀; simp [hBii] at this
  obtain ⟨s₀, hs₀⟩ := hs₀
  let u : I → I → 𝕜 := fun s i ↦ W s i * z i
  have hu₀ : u s₀ ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [u, hi₀, hs₀] at this
  have hident : star z ⬝ᵥ ((A ⊙ (star W * W)) *ᵥ z) = ∑ s : I, star (u s) ⬝ᵥ (A *ᵥ u s) := by
    calc star z ⬝ᵥ ((A ⊙ (star W * W)) *ᵥ z)
        = ∑ i, ∑ j, ∑ s, star (z i) * A i j * (conj (W s i) * W s j) * z j := by
          simp only [dotProduct, mulVec, hadamard_apply, Matrix.mul_apply,
            Matrix.star_eq_conjTranspose, conjTranspose_apply, Pi.star_apply, RCLike.star_def,
            Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∑ s, ∑ j, star (z i) * A i j * (conj (W s i) * W s j) * z j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s, ∑ i, ∑ j, star (z i) * A i j * (conj (W s i) * W s j) * z j := Finset.sum_comm
      _ = ∑ s : I, star (u s) ⬝ᵥ (A *ᵥ u s) := Finset.sum_congr rfl fun s _ ↦ by
          simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, u, map_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hident]
  exact Finset.sum_pos' (fun s _ ↦ hA.posSemidef.dotProduct_mulVec_nonneg (u s))
    ⟨s₀, Finset.mem_univ s₀, hA.dotProduct_mulVec_pos hu₀⟩

/-- **Schur--Oppenheim Hadamard strictness (kernels).** Entrywise product of a strictly positive
definite kernel with a positive-semidefinite kernel of positive diagonal is strictly positive. -/
theorem IsStrictlyPosDef.hadamard_posSemidef {X 𝕜 : Type*} [RCLike 𝕜] {K₁ K₂ : X → X → 𝕜}
    (hK₁ : IsStrictlyPosDef K₁) (hK₂ : Matrix.PosSemidef K₂)
    (hdiag : ∀ x, 0 < RCLike.re (K₂ x x)) :
    IsStrictlyPosDef fun x y ↦ K₁ x y * K₂ x y :=
  ⟨hK₁.1.hadamard hK₂.1, fun n x hx ↦
    (hK₁.2 n x hx).hadamard_posSemidef (hK₂.submatrix x) fun i ↦ hdiag (x i)⟩
end Matrix

/-- In any real inner-product space `V`, every finite family of nonzero vectors admits a vector `w`
having nonzero inner product with each member of the family. -/
theorem InnerProductSpace.exists_forall_inner_ne_zero {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Finite I] {u : I → V} (hu : ∀ i, u i ≠ 0) :
    ∃ w : V, ∀ i, ⟪u i, w⟫_ℝ ≠ 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hfin : ∀ n (v : Fin n → V), (∀ k, v k ≠ 0) → ∃ w : V, ∀ k, ⟪v k, w⟫_ℝ ≠ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ ↦ ⟨0, fun k ↦ Fin.elim0 k⟩
    | succ m ih =>
      intro v hv
      obtain ⟨w₀, hw₀⟩ := ih (fun k : Fin m ↦ v k.castSucc) (fun k ↦ hv k.castSucc)
      let bad : Fin (m + 1) → ℝ := fun k ↦ -⟪v k, w₀⟫_ℝ / ⟪v k, v (Fin.last m)⟫_ℝ
      have hcard : ((Finset.univ : Finset (Fin (m + 1))).image bad).card <
          ((Finset.range (m + 2)).image (Nat.cast : ℕ → ℝ)).card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Finset.card_image_le.trans_lt (by simp)
      obtain ⟨t_nat, _, ht_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨w₀ + t_nat • v (Fin.last m), fun k hzero ↦ ?_⟩
      rw [inner_add_right, inner_smul_right] at hzero
      by_cases hsl : ⟪v k, v (Fin.last m)⟫_ℝ = 0
      · rw [hsl, mul_zero, add_zero] at hzero
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · exact hw₀ j hzero
        · exact hv (Fin.last m) (inner_self_eq_zero.mp hsl)
      · exact ht_not_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
          dsimp [bad]; rw [div_eq_iff hsl]; linarith⟩)
  let e := (Fintype.equivFin I).symm
  obtain ⟨w, hw⟩ := hfin (Fintype.card I) (fun k ↦ u (e k)) (fun k ↦ hu (e k))
  exact ⟨w, fun i ↦ by simpa using hw (e.symm i)⟩

namespace TauCeti
section ExponentialLinIndep

private theorem hasDerivAt_sum_cexp {n : ℕ} (α d : Fin n → ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, d i * α i ^ k * Complex.exp (α i * (s : ℂ)))
      (∑ i : Fin n, d i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ))) t := by
  have hterm (i : Fin n) :
      HasDerivAt (fun s : ℝ ↦ d i * α i ^ k * Complex.exp (α i * (s : ℂ)))
        (d i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α i * (s : ℂ)) (α i) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (α i)
    have heq : d i * α i ^ k * (Complex.exp (α i * (t : ℂ)) * α i) =
        d i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ)) := by ring
    exact heq ▸ h1.cexp.const_mul (d i * α i ^ k)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin n, fun s : ℝ ↦ d i * α i ^ k * Complex.exp (α i * (s : ℂ))) =
      fun s : ℝ ↦ ∑ i : Fin n, d i * α i ^ k * Complex.exp (α i * (s : ℂ)) := by
    ext s; simp [Finset.sum_apply]
  exact hfun ▸ hsum

private theorem eq_zero_of_sum_cexp_eq_zero_on_Ioo {n : ℕ} {α : Fin n → ℂ}
    (hα : Function.Injective α) {δ : ℝ} (hδ : 0 < δ) {d : Fin n → ℂ}
    (hsum : ∀ t ∈ Set.Ioo (-δ) δ, ∑ i : Fin n, d i * Complex.exp (α i * (t : ℂ)) = 0) :
    d = 0 := by
  have hk : ∀ (k : ℕ), ∀ t ∈ Set.Ioo (-δ) δ,
      ∑ i : Fin n, d i * α i ^ k * Complex.exp (α i * (t : ℂ)) = 0 := by
    intro k
    induction k with
    | zero => exact fun t ht ↦ by simpa using hsum t ht
    | succ k ih =>
      intro t ht
      have hev : (fun s : ℝ ↦ ∑ i : Fin n, d i * α i ^ k * Complex.exp (α i * (s : ℂ))) =ᶠ[𝓝 t]
          fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact ih s hs
      exact (hasDerivAt_sum_cexp α d k t).deriv.symm.trans (by rw [hev.deriv_eq, deriv_const])
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα fun k ↦ by
    simpa using hk (k : ℕ) 0 ⟨neg_lt_zero.mpr hδ, hδ⟩

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]

/-- **Local exponential linear independence (`fourierAtom` form).** For injective `x : I → V` and
`r > 0`, `∑ i, c i * fourierAtom (x i) q = 0` on `Metric.ball q₀ r` forces `∀ i, c i = 0`. -/
theorem eq_zero_of_sum_fourierAtom_eq_zero_on_ball {x : I → V} (hx : Function.Injective x)
    {q₀ : V} {r : ℝ} (hr : 0 < r) {c : I → ℂ}
    (hsum : ∀ q ∈ Metric.ball q₀ r, ∑ i : I, c i * fourierAtom (x i) q = 0) :
    ∀ i : I, c i = 0 := by
  classical
  let P := {p : I × I // p.1 ≠ p.2}
  obtain ⟨w, hw⟩ := InnerProductSpace.exists_forall_inner_ne_zero
    (u := fun p : P ↦ x p.val.1 - x p.val.2) (fun p ↦ sub_ne_zero.mpr fun h ↦ p.property (hx h))
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let α : Fin (Fintype.card I) → ℂ :=
    fun k ↦ -2 * (Real.pi : ℂ) * Complex.I * (⟪x (e k), w⟫_ℝ : ℂ)
  have hα : Function.Injective α := fun k₁ k₂ hk ↦ by
    by_contra hne
    have h2pi : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hinner_eq : ⟪x (e k₁), w⟫_ℝ = ⟪x (e k₂), w⟫_ℝ :=
      Complex.ofReal_injective (mul_left_cancel₀ h2pi hk)
    exact hw ⟨(e k₁, e k₂), e.injective.ne hne⟩ (by rw [inner_sub_left, hinner_eq, sub_self])
  let δ : ℝ := r / (‖w‖ + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let d : Fin (Fintype.card I) → ℂ := fun k ↦ c (e k) * fourierAtom (x (e k)) q₀
  have hd_sum : ∀ t ∈ Set.Ioo (-δ) δ,
      ∑ k : Fin (Fintype.card I), d k * Complex.exp (α k * (t : ℂ)) = 0 := fun t ht ↦ by
    have hmem : q₀ + t • w ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := by gcongr; linarith
        _ < δ * (‖w‖ + 1) := mul_lt_mul_of_pos_right (abs_lt.mpr ht) (by positivity)
        _ = r := div_mul_cancel₀ r (by positivity)
    have hval := hsum (q₀ + t • w) hmem
    rw [← e.sum_comp (fun i ↦ c i * fourierAtom (x i) (q₀ + t • w))] at hval
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hval
    have hatom : fourierAtom (x (e k)) (q₀ + t • w) =
        fourierAtom (x (e k)) q₀ * Complex.exp (α k * (t : ℂ)) := by
      rw [fourierAtom_add_right, fourierAtom_apply (x (e k)) (t • w)]
      congr 2
      simp only [α, real_inner_comm (x (e k)) w, inner_smul_left, RCLike.conj_to_real,
        Complex.ofReal_mul]
      ring
    dsimp [d]; rw [hatom, mul_assoc]
  have hd0 : d = 0 := eq_zero_of_sum_cexp_eq_zero_on_Ioo hα hδ hd_sum
  intro i
  have hdi := congrFun hd0 (e.symm i)
  simp only [d, Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero] at hdi
  rcases hdi with hci | hatom0
  · exact hci
  · exact absurd (hatom0 ▸ norm_fourierAtom (x i) q₀) (by simp)

/-- **Local exponential linear independence (exponential form).** For injective `x : I → V` and
`r > 0`, `∑ i, c i * exp (-2πi ⟪x i, q⟫_ℝ) = 0` on `Metric.ball q₀ r` forces `∀ i, c i = 0`. -/
theorem eq_zero_of_sum_cexp_neg_two_pi_inner_eq_zero_on_ball {x : I → V} (hx : Function.Injective x)
    {q₀ : V} {r : ℝ} (hr : 0 < r) {c : I → ℂ}
    (hsum : ∀ q ∈ Metric.ball q₀ r,
      ∑ i : I, c i * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (⟪x i, q⟫_ℝ : ℂ)) = 0) :
    ∀ i : I, c i = 0 :=
  eq_zero_of_sum_fourierAtom_eq_zero_on_ball (q₀ := q₀) hx hr fun q hq ↦
    Eq.trans (Finset.sum_congr rfl fun i _ ↦ by rw [fourierAtom_apply, real_inner_comm]) (hsum q hq)
end ExponentialLinIndep
/-! ### Bochner open-support and Wendland $L^1$ strict positive-definiteness theorems -/
section BochnerOpenSupport

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

private theorem fourierAtom_quadForm_eq_integral_norm_sq (μ : Measure V) [IsFiniteMeasure μ]
    {n : ℕ} (x : Fin n → V) (c : Fin n → ℂ) :
    (∑ i, ∑ j, conj (c i) * (∫ q, fourierAtom (x i - x j) q ∂μ) * c j) =
      ((∫ q, ‖∑ j : Fin n, c j * fourierAtom (-x j) q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hint (i j : Fin n) :
      Integrable (fun q ↦ conj (c i) * c j * fourierAtom (x i - x j) q) μ :=
    (integrable_fourierAtom μ (x i - x j)).const_mul _
  have hpoint (q : V) : ((‖∑ j : Fin n, c j * fourierAtom (-x j) q‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (c i) * c j * fourierAtom (x i - x j) q := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj_atom : conj (fourierAtom (-x i) q) * fourierAtom (-x j) q =
        fourierAtom (x i - x j) q := by
      simp only [fourierAtom_apply, inner_neg_right, inner_sub_right, Complex.ofReal_neg,
        Complex.ofReal_sub, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    rw [map_mul]
    calc (c j * fourierAtom (-x j) q) * (conj (c i) * conj (fourierAtom (-x i) q))
        = conj (c i) * c j * (conj (fourierAtom (-x i) q) * fourierAtom (-x j) q) := by ring
      _ = conj (c i) * c j * fourierAtom (x i - x j) q := by rw [hconj_atom]
  rw [← integral_complex_ofReal]
  simp_rw [hpoint, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring

/-- **Bochner open-support theorem (`fourierAtom` form).** If a finite measure `μ` on `V` charges
every nonempty open subset of some nonempty open set `U`, then `v ↦ ∫ q, fourierAtom v q ∂μ` is
strictly difference-positive-definite on `V`. -/
theorem isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos (μ : Measure V)
    [IsFiniteMeasure μ] (hopen_pos : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set V, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0) :
    IsStrictlyPositiveDefiniteSub fun v : V ↦ ∫ q, fourierAtom v q ∂μ := by
  obtain ⟨U, hU_open, ⟨q₀, hq₀⟩, hU_pos⟩ := hopen_pos
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open q₀ hq₀
  have hpsd : Matrix.PosSemidef fun a b : V ↦ ∫ q, fourierAtom (a - b) q ∂μ :=
    posSemidef_fourierConventionCharFun_sub (ν := μ)
  refine isStrictlyPositiveDefiniteSub_iff_sum_pos.mpr
    ⟨fun a b ↦ by simpa only [RCLike.star_def] using hpsd.isHermitian.apply b a,
      fun n x hx c hc ↦ ?_⟩
  rw [fourierAtom_quadForm_eq_integral_norm_sq μ x c]
  refine RCLike.ofReal_pos.mpr ?_
  let Φ : V → ℂ := fun q ↦ ∑ j : Fin n, c j * fourierAtom (-x j) q
  let Ψ : V → ℝ := fun q ↦ ‖Φ q‖ ^ 2
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_fourierAtom (-x j))
  have hΨ_cont : Continuous Ψ := (continuous_norm.comp hΦ_cont).pow 2
  have hΨ_int : Integrable Ψ μ := by
    have hbd : ∀ q : V, ‖Ψ q‖ ≤ (∑ j : Fin n, ‖c j‖) ^ 2 := fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖∑ j : Fin n, c j * fourierAtom (-x j) q‖
          ≤ ∑ j : Fin n, ‖c j * fourierAtom (-x j) q‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖c j‖ := by simp only [norm_mul, norm_fourierAtom, mul_one]
    exact (integrable_const ((∑ j : Fin n, ‖c j‖) ^ 2)).mono' hΨ_cont.aestronglyMeasurable
      (ae_of_all _ hbd)
  have hnot_vanish : ∃ q₁ ∈ Metric.ball q₀ r, Φ q₁ ≠ 0 := by
    by_contra! hall
    exact hc (funext (eq_zero_of_sum_fourierAtom_eq_zero_on_ball (q₀ := q₀)
      (neg_injective.comp hx) hr hall))
  obtain ⟨q₁, hq₁_ball, hq₁_ne⟩ := hnot_vanish
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hΨ_int]
  let W : Set V := U ∩ {q : V | Φ q ≠ 0}
  have hW_open : IsOpen W := hU_open.inter (isOpen_ne_fun hΦ_cont continuous_const)
  have hW_sub : W ⊆ Function.support Ψ := fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hq.2)
  exact lt_of_lt_of_le
    (pos_iff_ne_zero.mpr (hU_pos W hW_open ⟨q₁, hball hq₁_ball, hq₁_ne⟩ Set.inter_subset_left))
    (measure_mono hW_sub)

/-- Bochner open-support theorem (`fourierAtom` form) under `[μ.IsOpenPosMeasure]`. -/
theorem isStrictlyPositiveDefiniteSub_integral_fourierAtom (μ : Measure V) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : IsStrictlyPositiveDefiniteSub fun v : V ↦ ∫ q, fourierAtom v q ∂μ :=
  isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ
    ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ 0⟩, fun _ hW hne _ ↦ hW.measure_ne_zero μ hne⟩

/-- **Bochner open-support theorem (`charFun` form).** If a finite measure `μ` on a real
inner-product space `V` charges every nonempty open subset of some nonempty open set `U ⊆ V`, then
`MeasureTheory.charFun μ` is strictly difference-positive-definite on `V`. -/
theorem isStrictlyPositiveDefiniteSub_charFun_of_open_pos (μ : Measure V) [IsFiniteMeasure μ]
    (hopen_pos : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set V, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0) :
    IsStrictlyPositiveDefiniteSub (MeasureTheory.charFun μ) := by
  have hscaled := (isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ
    hopen_pos).comp_smul_of_ne_zero (inv_ne_zero neg_two_pi_ne_zero)
  have heq : (fun v : V ↦ ∫ q, fourierAtom ((-2 * Real.pi)⁻¹ • v) q ∂μ) =
      MeasureTheory.charFun μ := by
    ext v
    rw [integral_fourierAtom_eq_charFun_neg_two_pi_smul, smul_smul,
      mul_inv_cancel₀ neg_two_pi_ne_zero, one_smul]
  exact heq ▸ hscaled

/-- Bochner open-support theorem (`charFun` form) under `[μ.IsOpenPosMeasure]`. -/
theorem isStrictlyPositiveDefiniteSub_charFun (μ : Measure V) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : IsStrictlyPositiveDefiniteSub (MeasureTheory.charFun μ) :=
  isStrictlyPositiveDefiniteSub_charFun_of_open_pos μ
    ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ 0⟩, fun _ hW hne _ ↦ hW.measure_ne_zero μ hne⟩

end BochnerOpenSupport
section Wendland

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Wendland's $L^1$ theorem.** On a finite-dimensional real inner-product space `V`, every
nonzero continuous integrable difference-positive-definite function is strictly positive. -/
theorem IsPositiveDefiniteSub.isStrictlyPositiveDefiniteSub_of_integrable {F : V → ℂ}
    (hF : IsPositiveDefiniteSub F) (hcont : Continuous F) (hint : Integrable F)
    (hne : ∃ v : V, F v ≠ 0) : IsStrictlyPositiveDefiniteSub F := by
  have hF0_ne : F 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := hne
    exact hv (hF.apply_eq_zero_of_map_zero_re_eq_zero (by simp [h0]) v)
  let ρ : V → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (𝓕⁻ F ξ).re
  let μ : Measure V := volume.withDensity ρ
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal
    (integrable_fourierInv_of_posSemidef F hF.posSemidef hint hcont).re.2
  have hrep : ∀ v : V, ∫ q, fourierAtom v q ∂μ = F v :=
    integral_fourierAtom_withDensity_re_fourierInv F hF.posSemidef hint hcont
  have hnot_zero : ∃ ξ₀ : V, 0 < (𝓕⁻ F ξ₀).re := by
    by_contra! hle
    have hre_nn := fourierInv_re_nonneg_of_posSemidef F hF.posSemidef hcont
    have hμ0 : μ = 0 := by
      simp [μ, ρ, fun ξ ↦ le_antisymm (hle ξ) (hre_nn ξ)]
    have hF0_eq := hrep 0
    rw [hμ0, integral_zero_measure] at hF0_eq
    exact hF0_ne hF0_eq.symm
  obtain ⟨ξ₀, hξ₀⟩ := hnot_zero
  let δ : ℝ := (𝓕⁻ F ξ₀).re / 2
  have hδ : 0 < δ := half_pos hξ₀
  have hopen : IsOpen {ξ : V | δ < (𝓕⁻ F ξ).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hint.continuous_fourierInv)
  have hmem : ξ₀ ∈ {ξ : V | δ < (𝓕⁻ F ξ).re} := by change (𝓕⁻ F ξ₀).re / 2 < (𝓕⁻ F ξ₀).re; linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ξ₀ hmem
  have hopen_pos : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set V, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0 := by
    refine ⟨Metric.ball ξ₀ r, Metric.isOpen_ball, ⟨ξ₀, Metric.mem_ball_self hr⟩,
      fun W hW hW_ne hWU ↦ ?_⟩
    have hle : ENNReal.ofReal δ * volume W ≤ μ W := calc
      ENNReal.ofReal δ * volume W = ∫⁻ _ in W, ENNReal.ofReal δ ∂volume := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ξ in W, ρ ξ ∂volume := setLIntegral_mono' hW.measurableSet fun ξ hξ ↦
        ENNReal.ofReal_le_ofReal (hball (hWU hξ)).le
      _ = μ W := (withDensity_apply ρ hW.measurableSet).symm
    exact pos_iff_ne_zero.mp <| lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' (hW.measure_ne_zero volume hW_ne)) hle
  exact (funext hrep) ▸ isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ hopen_pos
end Wendland
end TauCeti
