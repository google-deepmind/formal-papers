/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.ODE.Frobenius

/-!
# Involutive Vector-Field Distributions and the Frobenius Integrability Theorem

Let `E` be a real normed space and `X : ι → E → E` be an indexed family of vector fields on `E`.
At each point `x : E`, the vectors `X i x` span a linear subspace
`VectorField.distributionSubmodule X x ≤ E`. The family `X` is **involutive** on `U ⊆ E`
(`VectorField.IsInvolutiveOn X U`) if every pairwise Lie bracket `lieBracket ℝ (X i) (X j) x`
belongs to `distributionSubmodule X x` for `x ∈ U`. When `E` is finite-dimensional and `ι` is
finite, `X` is **locally integrable of class `C^(k+1)`** at `x₀`
(`VectorField.IsLocallyIntegrableAt k X x₀`) if near `x₀` there exist
`Module.finrank ℝ E - Fintype.card ι` scalar functions `h a : E → ℝ` of class `C^(k+1)` with
pointwise linearly independent differentials annihilating every generator `X i`.

This module develops the calculus of annihilating differentials, the dimension-counting
identification of common kernels with `distributionSubmodule X x`, the local Frobenius theorem
connecting involutivity and local integrability (built on the total-differential-equation flat
chart theorem `TauCeti.exists_frobenius_flat_coordinate`), transverse separating families of
first integrals for vector fields pointing outside an involutive distribution, and concrete
integrable and non-integrable (contact) 2-frames on `EuclideanSpace ℝ (Fin 3)` under standard
Lean axioms.

## Main declarations

* `VectorField.distributionSubmodule`, `VectorField.IsInvolutiveOn`,
  `VectorField.IsLocallyIntegrableAt`: pointwise span, involutivity on a set, and local
  integrability by independent `C^(k+1)` first integrals.
* `VectorField.lieBracket_sum_smul_mem_distributionSubmodule`: closure of Lie brackets under
  differentiable scalar-function linear combinations.
* `VectorField.fderiv_lieBracket_eq_zero_of_eventually_eq_zero`: any `C²` scalar function whose
  differential annihilates two differentiable vector fields near `x₀` also annihilates their Lie
  bracket at `x₀`.
* `VectorField.ker_iInter_eq_distributionSubmodule`: when `i ↦ X i x` and
  `a ↦ ω a` (`Fin (Module.finrank ℝ E - Fintype.card ι) → E →L[ℝ] ℝ`) are linearly independent
  and `ω a (X i x) = 0`, the joint kernel `{v | ∀ a, ω a v = 0}` equals
  `distributionSubmodule X x`.
* `VectorField.eventually_isInvolutiveOn_of_isLocallyIntegrableAt`,
  `VectorField.isLocallyIntegrableAt_of_isInvolutiveOn`,
  `VectorField.isLocallyIntegrableAt_iff_eventually_isInvolutiveOn`: necessity, sufficiency, and
  full local equivalence of the Frobenius theorem for linearly independent vector-field frames.
* `VectorField.exists_annihilators_ne_zero_of_notMem`,
  `VectorField.exists_annihilator_ne_zero_of_notMem`: transverse separating family of
  independent `C^(k+1)` first integrals (and single-observable corollary) whose differentials
  annihilate `X i` while remaining nonvanishing along a vector field `Z` transverse at `x₀`.
* `VectorField.coordPlaneFrame`, `VectorField.isInvolutiveOn_coordPlaneFrame`,
  `VectorField.isLocallyIntegrableAt_coordPlaneFrame`, `VectorField.contactFrame`,
  `VectorField.not_isInvolutiveOn_contactFrame`,
  `VectorField.not_isLocallyIntegrableAt_contactFrame`: non-degenerate positive and contact-plane
  sharpness witnesses on `EuclideanSpace ℝ (Fin 3)`.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press (1969), Section 10.9.
* S. Lang, *Fundamentals of Differential Geometry*, Springer GTM 191 (1999), Chapter VI, §1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19.
* A. Isidori, *Nonlinear Control Systems*, Springer (1985), Chapter 1, §1.3.
* Darshan Gadginmath, Vishaal Krishnan, Fabio Pasqualetti, *Data-Driven Feedback Linearization
  using the Koopman Generator*, arXiv:2210.05046 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace VectorField

universe u v

/-! ### Pointwise Distributions, Involutivity, and Local Integrability -/

section Basic

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type v}

/-- The **pointwise distribution submodule** spanned at `x : E` by an indexed family of vector
fields `X : ι → E → E`, defined as `Submodule.span ℝ (Set.range fun i ↦ X i x)`. -/
def distributionSubmodule (X : ι → E → E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i ↦ X i x)

/-- Definitional unfolding of `VectorField.distributionSubmodule`. -/
theorem distributionSubmodule_def (X : ι → E → E) (x : E) :
    distributionSubmodule X x = Submodule.span ℝ (Set.range fun i ↦ X i x) := by rfl

@[simp, grind =]
theorem mem_distributionSubmodule_iff {X : ι → E → E} {x v : E} :
    v ∈ distributionSubmodule X x ↔ v ∈ Submodule.span ℝ (Set.range fun i ↦ X i x) := by rfl

/-- Every generator `X i x` belongs to `VectorField.distributionSubmodule X x`. -/
theorem apply_mem_distributionSubmodule (X : ι → E → E) (x : E) (i : ι) :
    X i x ∈ distributionSubmodule X x :=
  Submodule.subset_span ⟨i, rfl⟩

/-- When the vectors `i ↦ X i x` are linearly independent over `ℝ`, the dimension of
`VectorField.distributionSubmodule X x` equals `Fintype.card ι`. -/
theorem finrank_distributionSubmodule_eq_card [Fintype ι] {X : ι → E → E} {x : E}
    (hX : LinearIndependent ℝ (fun i ↦ X i x)) :
    Module.finrank ℝ (distributionSubmodule X x) = Fintype.card ι :=
  finrank_span_eq_card hX

/-- An indexed family of vector fields `X : ι → E → E` is **involutive** on `U : Set E` if at
every `x ∈ U`, all pairwise Lie brackets `lieBracket ℝ (X i) (X j) x` belong to
`distributionSubmodule X x`. -/
def IsInvolutiveOn (X : ι → E → E) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ i j : ι, lieBracket ℝ (X i) (X j) x ∈ distributionSubmodule X x

/-- Definitional unfolding of `VectorField.IsInvolutiveOn`. -/
theorem isInvolutiveOn_def (X : ι → E → E) (U : Set E) :
    IsInvolutiveOn X U =
      (∀ x ∈ U, ∀ i j : ι, lieBracket ℝ (X i) (X j) x ∈ distributionSubmodule X x) := by rfl

@[simp, grind =]
theorem isInvolutiveOn_iff {X : ι → E → E} {U : Set E} :
    IsInvolutiveOn X U ↔
      ∀ x ∈ U, ∀ i j : ι, lieBracket ℝ (X i) (X j) x ∈ distributionSubmodule X x := by rfl

/-- Monotonicity of `VectorField.IsInvolutiveOn` under set inclusion. -/
theorem IsInvolutiveOn.mono {X : ι → E → E} {U V : Set E}
    (h : IsInvolutiveOn X U) (hVU : V ⊆ U) : IsInvolutiveOn X V :=
  fun x hx i j ↦ h x (hVU hx) i j

/-- Any family of vector fields indexed by a subsingleton type is involutive on every set, since
every self-bracket vanishes. -/
theorem isInvolutiveOn_of_subsingleton [Subsingleton ι] (X : ι → E → E) (U : Set E) :
    IsInvolutiveOn X U := by
  intro x _ i j
  rw [Subsingleton.elim j i, lieBracket_self]
  exact Submodule.zero_mem _

private lemma lieBracket_sum_left {α : Type*} (s : Finset α) (V : α → E → E) (W : E → E)
    {x : E} (hV : ∀ a ∈ s, DifferentiableAt ℝ (V a) x) :
    lieBracket ℝ (fun y ↦ ∑ a ∈ s, V a y) W x = ∑ a ∈ s, lieBracket ℝ (V a) W x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change lieBracket ℝ 0 W x = 0
    simp [lieBracket_zero_left]
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (V a) x := hV a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y ↦ ∑ b ∈ s, V b y) x :=
      DifferentiableAt.fun_sum fun b hb ↦ hV b (Finset.mem_insert_of_mem hb)
    have hfun : (fun y ↦ ∑ b ∈ insert a s, V b y) = V a + fun y ↦ ∑ b ∈ s, V b y := by
      ext y
      simp [Finset.sum_insert ha]
    rw [hfun, lieBracket_add_left ha_diff hs_diff,
      ih (fun b hb ↦ hV b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

private lemma lieBracket_sum_right {α : Type*} (s : Finset α) (V : E → E) (W : α → E → E)
    {x : E} (hW : ∀ a ∈ s, DifferentiableAt ℝ (W a) x) :
    lieBracket ℝ V (fun y ↦ ∑ a ∈ s, W a y) x = ∑ a ∈ s, lieBracket ℝ V (W a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change lieBracket ℝ V 0 x = 0
    simp [lieBracket_zero_right]
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (W a) x := hW a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y ↦ ∑ b ∈ s, W b y) x :=
      DifferentiableAt.fun_sum fun b hb ↦ hW b (Finset.mem_insert_of_mem hb)
    have hfun : (fun y ↦ ∑ b ∈ insert a s, W b y) = W a + fun y ↦ ∑ b ∈ s, W b y := by
      ext y
      simp [Finset.sum_insert ha]
    rw [hfun, lieBracket_add_right ha_diff hs_diff,
      ih (fun b hb ↦ hW b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

/-- **Closure of Lie brackets under differentiable linear combinations.** If the pairwise Lie
brackets of a finite family `X : ι → E → E` at `x` lie in `distributionSubmodule X x`, and both
the generators `X i` and scalar coefficient functions `a i, b i : E → ℝ` are differentiable at
`x`, then the Lie bracket `[∑ i, a i • X i, ∑ j, b j • X j]` evaluated at `x` belongs to
`distributionSubmodule X x`. -/
theorem lieBracket_sum_smul_mem_distributionSubmodule [Fintype ι] {X : ι → E → E}
    {a b : ι → E → ℝ} {x : E} (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hb : ∀ i, DifferentiableAt ℝ (b i) x)
    (hbr : ∀ i j, lieBracket ℝ (X i) (X j) x ∈ distributionSubmodule X x) :
    lieBracket ℝ (fun y ↦ ∑ i, a i y • X i y) (fun y ↦ ∑ j, b j y • X j y) x ∈
      distributionSubmodule X x := by
  rw [lieBracket_sum_left Finset.univ (fun i y ↦ a i y • X i y) _
    fun i _ ↦ (ha i).smul (hX i)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [lieBracket_sum_right Finset.univ _ (fun j y ↦ b j y • X j y)
    fun j _ ↦ (hb j).smul (hX j)]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [lieBracket_smul_left (ha i) (hX i), lieBracket_smul_right (hb j) (hX j)]
  refine Submodule.add_mem _ ?_ ?_
  · rw [neg_smul]
    exact Submodule.neg_mem _
      (Submodule.smul_mem _ _ (apply_mem_distributionSubmodule X x i))
  · refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (apply_mem_distributionSubmodule X x j)
    · exact Submodule.smul_mem _ _ (hbr i j)

/-- A finite family of vector fields `X : ι → E → E` is **locally integrable of class `C^(k+1)`**
at `x₀ : E` if there exist an open neighborhood `W` of `x₀` and
`Module.finrank ℝ E - Fintype.card ι` scalar functions `h a : E → ℝ` of class `C^(k+1)` on `W`
whose differentials `fderiv ℝ (h a) x` are linearly independent over `ℝ` and annihilate every
`X i x` on `W`. -/
def IsLocallyIntegrableAt [Fintype ι] (k : ℕ∞) (X : ι → E → E) (x₀ : E) : Prop :=
  ∃ (W : Set E) (h : Fin (Module.finrank ℝ E - Fintype.card ι) → E → ℝ),
    IsOpen W ∧ x₀ ∈ W ∧ (∀ a, ContDiffOn ℝ (k + 1) (h a) W) ∧
      (∀ x ∈ W, LinearIndependent ℝ (fun a ↦ fderiv ℝ (h a) x)) ∧
      ∀ x ∈ W, ∀ a i, fderiv ℝ (h a) x (X i x) = 0

/-- Definitional unfolding of `VectorField.IsLocallyIntegrableAt`. -/
theorem isLocallyIntegrableAt_def [Fintype ι] (k : ℕ∞) (X : ι → E → E) (x₀ : E) :
    IsLocallyIntegrableAt k X x₀ =
      (∃ (W : Set E) (h : Fin (Module.finrank ℝ E - Fintype.card ι) → E → ℝ),
        IsOpen W ∧ x₀ ∈ W ∧ (∀ a, ContDiffOn ℝ (k + 1) (h a) W) ∧
          (∀ x ∈ W, LinearIndependent ℝ (fun a ↦ fderiv ℝ (h a) x)) ∧
          ∀ x ∈ W, ∀ a i, fderiv ℝ (h a) x (X i x) = 0) := by rfl

@[simp, grind =]
theorem isLocallyIntegrableAt_iff [Fintype ι] {k : ℕ∞} {X : ι → E → E} {x₀ : E} :
    IsLocallyIntegrableAt k X x₀ ↔
      ∃ (W : Set E) (h : Fin (Module.finrank ℝ E - Fintype.card ι) → E → ℝ),
        IsOpen W ∧ x₀ ∈ W ∧ (∀ a, ContDiffOn ℝ (k + 1) (h a) W) ∧
          (∀ x ∈ W, LinearIndependent ℝ (fun a ↦ fderiv ℝ (h a) x)) ∧
          ∀ x ∈ W, ∀ a i, fderiv ℝ (h a) x (X i x) = 0 := by rfl

end Basic

/-! ### Annihilating Differentials and Kernel Dimension Counting -/

section Annihilators

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type v}

/-- **Annihilator invariance under the Lie bracket.** If `h : E → ℝ` is `C²` at `x₀` and its
Fréchet derivative `fderiv ℝ h` annihilates two differentiable vector fields `V` and `W` on a
neighborhood of `x₀`, then `fderiv ℝ h x₀` also annihilates `lieBracket ℝ V W x₀`. -/
theorem fderiv_lieBracket_eq_zero_of_eventually_eq_zero {h : E → ℝ} {V W : E → E} {x₀ : E}
    (hh : ContDiffAt ℝ 2 h x₀) (hV : DifferentiableAt ℝ V x₀) (hW : DifferentiableAt ℝ W x₀)
    (hVh : ∀ᶠ x in 𝓝 x₀, fderiv ℝ h x (V x) = 0)
    (hWh : ∀ᶠ x in 𝓝 x₀, fderiv ℝ h x (W x) = 0) :
    fderiv ℝ h x₀ (lieBracket ℝ V W x₀) = 0 := by
  rw [fderiv_apply_lieBracket hh (by simp) hV hW]
  have hW_eq : (fun x ↦ fderiv ℝ h x (W x)) =ᶠ[𝓝 x₀] 0 := hWh
  have hV_eq : (fun x ↦ fderiv ℝ h x (V x)) =ᶠ[𝓝 x₀] 0 := hVh
  rw [hW_eq.fderiv_eq, hV_eq.fderiv_eq]
  simp

private lemma surjective_pi_of_linearIndependent {n : ℕ} {ω : Fin n → E →L[ℝ] ℝ}
    (hω : LinearIndependent ℝ ω) :
    Function.Surjective (LinearMap.pi fun a ↦ (ω a : E →ₗ[ℝ] ℝ)) := by
  classical
  set L : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun a ↦ (ω a : E →ₗ[ℝ] ℝ)
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨C, hCompl⟩ := (LinearMap.range L).exists_isCompl
  have hC_ne : C ≠ ⊥ := by
    intro hC
    have htop := hCompl.sup_eq_top
    rw [hC, sup_bot_eq] at htop
    exact hne htop
  obtain ⟨y, hyC, hy_ne⟩ := (Submodule.ne_bot_iff C).1 hC_ne
  let πC : (Fin n → ℝ) →ₗ[ℝ] C := C.projectionOnto (LinearMap.range L) hCompl.symm
  have hπy : πC y ≠ 0 := by
    change πC (⟨y, hyC⟩ : C) ≠ 0
    rw [Submodule.projectionOnto_apply_left hCompl.symm ⟨y, hyC⟩]
    intro h0
    exact hy_ne (congrArg Subtype.val h0)
  let bC := Module.Basis.ofVectorSpace ℝ C
  have hex : ∃ idx, bC.coord idx (πC y) ≠ 0 := by
    by_contra! hall
    exact hπy (bC.ext_elem fun idx ↦ (hall idx).trans (by simp))
  obtain ⟨idx, hidx⟩ := hex
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (bC.coord idx).comp πC
  have hφ_range : ∀ v : E, φ (L v) = 0 := by
    intro v
    have hπ : πC (L v) = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hCompl.symm).2 (LinearMap.mem_range_self L v)
    simp [φ, hπ]
  have hsum : ∑ a : Fin n, φ (Pi.single a 1) • ω a = 0 := by
    ext v
    have hv : L v = ∑ a : Fin n, ω a v • Pi.single a 1 := by
      ext a
      simp [L, Finset.sum_apply, Pi.single_apply]
    have h0 := hφ_range v
    rw [hv, map_sum] at h0
    simpa [sum_apply, smul_eq_mul, mul_comm] using h0
  have hcoeff : ∀ a : Fin n, φ (Pi.single a 1) = 0 :=
    Fintype.linearIndependent_iff.1 hω (fun a ↦ φ (Pi.single a 1)) hsum
  have hy_eq : y = ∑ a : Fin n, y a • Pi.single a 1 := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  have hφy : φ y = 0 := by
    rw [hy_eq, map_sum]
    simp [hcoeff]
  exact hidx hφy

/-- **Identification of the joint annihilator kernel with `distributionSubmodule`.** On a
finite-dimensional real normed space `E`, if `i ↦ X i x` (`ι` finite) and
`a ↦ ω a` (`Fin (Module.finrank ℝ E - Fintype.card ι) → E →L[ℝ] ℝ`) are linearly independent over
`ℝ` and `ω a (X i x) = 0` for all `a` and `i`, then the common kernel
`{v : E | ∀ a, ω a v = 0}` coincides with `distributionSubmodule X x`. -/
theorem ker_iInter_eq_distributionSubmodule [FiniteDimensional ℝ E] [Fintype ι]
    {X : ι → E → E} {x : E}
    {ω : Fin (Module.finrank ℝ E - Fintype.card ι) → E →L[ℝ] ℝ}
    (hX : LinearIndependent ℝ (fun i ↦ X i x))
    (hω : LinearIndependent ℝ ω)
    (hann : ∀ a i, ω a (X i x) = 0) :
    {v : E | ∀ a, ω a v = 0} = (distributionSubmodule X x : Set E) := by
  let L : E →ₗ[ℝ] (Fin (Module.finrank ℝ E - Fintype.card ι) → ℝ) :=
    LinearMap.pi fun a ↦ (ω a : E →ₗ[ℝ] ℝ)
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ E := by
    rw [← finrank_distributionSubmodule_eq_card hX]
    exact Submodule.finrank_le _
  have hsub : distributionSubmodule X x ≤ LinearMap.ker L := by
    rw [distributionSubmodule_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change X i x ∈ LinearMap.ker L
    rw [LinearMap.mem_ker]
    ext a
    exact hann a i
  have hsurj : LinearMap.range L = ⊤ :=
    LinearMap.range_eq_top.2 (surjective_pi_of_linearIndependent hω)
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = Fintype.card ι := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have heq : distributionSubmodule X x = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hsub
      ((finrank_distributionSubmodule_eq_card hX).trans hker_dim.symm)
  ext v
  rw [heq]
  simp [L, funext_iff]

private lemma lieBracket_conj_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : F ≃L[ℝ] E) {V W : E → E} {p : F}
    (hV : DifferentiableAt ℝ V (Φ p)) (hW : DifferentiableAt ℝ W (Φ p)) :
    lieBracket ℝ (fun q ↦ Φ.symm (V (Φ q))) (fun q ↦ Φ.symm (W (Φ q))) p =
      Φ.symm (lieBracket ℝ V W (Φ p)) := by
  have hVf : HasFDerivAt (fun q ↦ Φ.symm (V (Φ q)))
      ((Φ.symm : E →L[ℝ] F).comp ((fderiv ℝ V (Φ p)).comp (Φ : F →L[ℝ] E))) p :=
    (Φ.symm : E →L[ℝ] F).hasFDerivAt.comp p (hV.hasFDerivAt.comp p (Φ : F →L[ℝ] E).hasFDerivAt)
  have hWf : HasFDerivAt (fun q ↦ Φ.symm (W (Φ q)))
      ((Φ.symm : E →L[ℝ] F).comp ((fderiv ℝ W (Φ p)).comp (Φ : F →L[ℝ] E))) p :=
    (Φ.symm : E →L[ℝ] F).hasFDerivAt.comp p (hW.hasFDerivAt.comp p (Φ : F →L[ℝ] E).hasFDerivAt)
  simp only [lieBracket_eq, hWf.fderiv, hVf.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Φ.apply_symm_apply, map_sub]

end Annihilators

/-! ### The Local Frobenius Theorem and Transverse Separating First Integrals -/

section Frobenius

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type v}

private lemma exists_isOpen_linearIndependent [Finite ι] {U : Set E}
    {X : ι → E → E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX : ∀ i, ContinuousOn (X i) U) (hli : LinearIndependent ℝ (fun i ↦ X i x₀)) :
    ∃ W₂ ⊆ U, IsOpen W₂ ∧ x₀ ∈ W₂ ∧ ∀ x ∈ W₂, LinearIndependent ℝ (fun i ↦ X i x) := by
  classical
  cases nonempty_fintype ι
  set E₀ : Submodule ℝ E := distributionSubmodule X x₀
  obtain ⟨F₀, hCompl⟩ := E₀.exists_isCompl
  let π : E →L[ℝ] E₀ := LinearMap.toContinuousLinearMap (E₀.projectionOnto F₀ hCompl)
  let b : Module.Basis ι ℝ E₀ := Module.Basis.span hli
  let c : ι → E₀ →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  let A : E → E₀ →L[ℝ] E₀ := fun x ↦ ∑ i : ι, (c i).smulRight (π (X i x))
  have hA_contAt : ContinuousAt A x₀ := by
    have hsum_cont : ∀ s : Finset ι,
        ContinuousAt (fun x ↦ ∑ i ∈ s, (c i).smulRight (π (X i x))) x₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert i s hi ih =>
        have hi_c : ContinuousAt (fun x ↦ (c i).smulRight (π (X i x))) x₀ :=
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E₀ E₀ (c i)).continuous.comp
            π.continuous).continuousAt.comp ((hX i).continuousAt (hU.mem_nhds hx₀))
        simpa [Finset.sum_insert hi] using hi_c.fun_add ih
    exact hsum_cont Finset.univ
  have hAx₀ : A x₀ = (ContinuousLinearEquiv.refl ℝ E₀ : E₀ →L[ℝ] E₀) := by
    ext v
    have hb : ∀ i, π (X i x₀) = b i := fun i ↦ by
      have hbi : (b i : E) = X i x₀ := congrArg Subtype.val (Module.Basis.span_apply hli i)
      rw [← hbi]
      exact Submodule.projectionOnto_apply_left hCompl (b i)
    have hcv : ∀ i, c i v = b.repr v i := fun _ ↦ rfl
    simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply, hcv, hb,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
    exact congrArg Subtype.val (b.sum_repr v)
  let Ω : Set (E₀ →L[ℝ] E₀) := Set.range ((↑) : (E₀ ≃L[ℝ] E₀) → (E₀ →L[ℝ] E₀))
  have hmem_nhds : U ∩ A ⁻¹' Ω ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀)
      (hA_contAt.preimage_mem_nhds
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ E₀, hAx₀.symm⟩))
  obtain ⟨W₂, hW₂_prop, hW₂_open, hx₀W₂⟩ :=
    eventually_nhds_iff.1 (eventually_of_mem hmem_nhds fun x hx ↦ hx)
  refine ⟨W₂, fun x hx ↦ (hW₂_prop x hx).1, hW₂_open, hx₀W₂, fun x hx ↦ ?_⟩
  obtain ⟨e, he⟩ := (hW₂_prop x hx).2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hπg : ∑ i : ι, g i • π (X i x) = 0 := by
    simpa [map_sum, map_smul] using congrArg π hg
  let v : E₀ := ∑ j : ι, g j • b j
  have hv_coord : ∀ i, c i v = g i := fun i ↦ by
    change b.repr (∑ j : ι, g j • b j) i = g i
    simp [Finsupp.single_apply]
  have hAv : A x v = 0 := by
    simpa [A, sum_apply, hv_coord] using hπg
  have hev : e v = 0 := by
    have : (e : E₀ →L[ℝ] E₀) v = 0 := he ▸ hAv
    exact this
  have hv0 : v = 0 := e.injective (by simp [hev])
  intro i
  rw [← hv_coord i, hv0, map_zero]

/-- **Necessity in the Frobenius theorem for vector-field distributions.** On a finite-dimensional
real normed space `E`, let `X : ι → E → E` (`ι` finite) be differentiable on an open neighborhood
`U` of `x₀` with linearly independent generators at `x₀`. If `X` is locally integrable of class
`C^(k+1)` at `x₀` with `1 ≤ k`, then `X` is involutive on an open neighborhood `W ⊆ U` of `x₀`. -/
theorem eventually_isInvolutiveOn_of_isLocallyIntegrableAt [Fintype ι] {k : ℕ∞} (hk : 1 ≤ k)
    {U : Set E} {X : ι → E → E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX : ∀ i, DifferentiableOn ℝ (X i) U) (hli : LinearIndependent ℝ (fun i ↦ X i x₀))
    (hint : IsLocallyIntegrableAt k X x₀) :
    ∃ W ⊆ U, IsOpen W ∧ x₀ ∈ W ∧ IsInvolutiveOn X W := by
  obtain ⟨W₁, h, hW₁, hx₀W₁, hh_smooth, hh_li, hh_ann⟩ := hint
  obtain ⟨W₂, hW₂U, hW₂, hx₀W₂, hli_on⟩ :=
    exists_isOpen_linearIndependent hU hx₀ (fun i ↦ (hX i).continuousOn) hli
  refine ⟨W₁ ∩ W₂, Set.inter_subset_right.trans hW₂U, hW₁.inter hW₂, ⟨hx₀W₁, hx₀W₂⟩, ?_⟩
  intro x hx i j
  have hker := ker_iInter_eq_distributionSubmodule (hli_on x hx.2) (hh_li x hx.1) (hh_ann x hx.1)
  have hmem : lieBracket ℝ (X i) (X j) x ∈ {v : E | ∀ a, fderiv ℝ (h a) x v = 0} := by
    intro a
    have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 := by
      change (1 : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) + 1
      exact add_le_add (WithTop.coe_le_coe.2 hk) le_rfl
    have hh_c2 : ContDiffAt ℝ 2 (h a) x :=
      ((hh_smooth a).contDiffAt (hW₁.mem_nhds hx.1)).of_le hk2
    have hxU : x ∈ U := hW₂U hx.2
    have hXi : DifferentiableAt ℝ (X i) x := (hX i).differentiableAt (hU.mem_nhds hxU)
    have hXj : DifferentiableAt ℝ (X j) x := (hX j).differentiableAt (hU.mem_nhds hxU)
    have hVi : ∀ᶠ y in 𝓝 x, fderiv ℝ (h a) y (X i y) = 0 :=
      eventually_of_mem (hW₁.mem_nhds hx.1) fun y hy ↦ hh_ann y hy a i
    have hVj : ∀ᶠ y in 𝓝 x, fderiv ℝ (h a) y (X j y) = 0 :=
      eventually_of_mem (hW₁.mem_nhds hx.1) fun y hy ↦ hh_ann y hy a j
    exact fderiv_lieBracket_eq_zero_of_eventually_eq_zero hh_c2 hXi hXj hVi hVj
  rw [hker] at hmem
  exact hmem

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_graph_isFrobeniusIntegrableAt {E₀ F₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [Finite ι]
    {k : ℕ∞} {U' : Set (E₀ × F₀)} {Y : ι → E₀ × F₀ → E₀ × F₀} {p₀ : E₀ × F₀}
    (b : Module.Basis ι ℝ E₀) (hU' : IsOpen U') (hp₀U' : p₀ ∈ U')
    (hY_smooth : ∀ i, ContDiffOn ℝ (k + 1) (Y i) U') (hY_inv : IsInvolutiveOn Y U')
    (hb : ∀ i, (Y i p₀).1 = b i) :
    ∃ (S : Set (E₀ × F₀)) (f : E₀ × F₀ → E₀ →L[ℝ] F₀),
      IsOpen S ∧ p₀ ∈ S ∧ ContDiffOn ℝ (k + 1) f S ∧
        (∀ p ∈ S, ∀ i, (Y i p).2 = f p (Y i p).1) ∧
        ∀ p ∈ S, TauCeti.IsFrobeniusIntegrableAt f p := by
  classical
  cases nonempty_fintype ι
  let c : ι → E₀ →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  let A : E₀ × F₀ → E₀ →L[ℝ] E₀ := fun p ↦ ∑ i : ι, (c i).smulRight (Y i p).1
  let B : E₀ × F₀ → E₀ →L[ℝ] F₀ := fun p ↦ ∑ i : ι, (c i).smulRight (Y i p).2
  have hA_smooth : ContDiffOn ℝ (k + 1) A U' :=
    ContDiffOn.sum fun i _ ↦
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E₀ E₀ (c i)).contDiff.comp
        (ContinuousLinearMap.fst ℝ E₀ F₀).contDiff).comp_contDiffOn (hY_smooth i)
  have hB_smooth : ContDiffOn ℝ (k + 1) B U' :=
    ContDiffOn.sum fun i _ ↦
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E₀ F₀ (c i)).contDiff.comp
        (ContinuousLinearMap.snd ℝ E₀ F₀).contDiff).comp_contDiffOn (hY_smooth i)
  have hAp₀ : A p₀ = (ContinuousLinearEquiv.refl ℝ E₀ : E₀ →L[ℝ] E₀) := by
    ext v
    have hcv : ∀ i, c i v = b.repr v i := fun _ ↦ rfl
    simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply, hcv, hb,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
    exact b.sum_repr v
  let Ω : Set (E₀ →L[ℝ] E₀) := Set.range ((↑) : (E₀ ≃L[ℝ] E₀) → (E₀ →L[ℝ] E₀))
  let S : Set (E₀ × F₀) := U' ∩ A ⁻¹' Ω
  have hS_open : IsOpen S :=
    hA_smooth.continuousOn.isOpen_inter_preimage hU' ContinuousLinearEquiv.isOpen
  have hp₀S : p₀ ∈ S := ⟨hp₀U', ContinuousLinearEquiv.refl ℝ E₀, hAp₀.symm⟩
  let f : E₀ × F₀ → E₀ →L[ℝ] F₀ := fun p ↦ (B p).comp (A p).inverse
  have hAinv_at : ∀ p ∈ S, ContDiffAt ℝ (k + 1) (fun q ↦ (A q).inverse) p := by
    intro p hp
    obtain ⟨eA, heA⟩ := hp.2
    exact (heA ▸ contDiffAt_map_inverse eA).comp p (hA_smooth.contDiffAt (hU'.mem_nhds hp.1))
  have hf_at : ∀ p ∈ S, ContDiffAt ℝ (k + 1) f p := fun p hp ↦
    (hB_smooth.contDiffAt (hU'.mem_nhds hp.1)).clm_comp (hAinv_at p hp)
  have hf_smooth : ContDiffOn ℝ (k + 1) f S := fun p hp ↦ (hf_at p hp).contDiffWithinAt
  have hA_right : ∀ p ∈ S, ∀ v : E₀, A p ((A p).inverse v) = v := by
    intro p hp v
    obtain ⟨eA, heA⟩ := hp.2
    rw [← heA, ContinuousLinearMap.inverse_equiv]
    exact eA.apply_symm_apply v
  have hA_left : ∀ p ∈ S, ∀ v : E₀, (A p).inverse (A p v) = v := by
    intro p hp v
    obtain ⟨eA, heA⟩ := hp.2
    rw [← heA, ContinuousLinearMap.inverse_equiv]
    exact eA.symm_apply_apply v
  have hcb : ∀ j i, c j (b i) = if j = i then 1 else 0 := fun j i ↦ by
    change b.repr (b i) j = if j = i then 1 else 0
    simp [Finsupp.single_apply]
  have hAb : ∀ p i, A p (b i) = (Y i p).1 := fun p i ↦ by simp [A, sum_apply, hcb]
  have hBb : ∀ p i, B p (b i) = (Y i p).2 := fun p i ↦ by simp [B, sum_apply, hcb]
  have hY_graph : ∀ p ∈ S, ∀ i, (Y i p).2 = f p (Y i p).1 := by
    intro p hp i
    simp only [f, ContinuousLinearMap.comp_apply, ← hAb p i, hA_left p hp (b i), hBb p i]
  have hspan_graph : ∀ p ∈ S, ∀ z ∈ distributionSubmodule Y p, z.2 = f p z.1 := by
    intro p hp z hz
    let gL : (E₀ × F₀) →ₗ[ℝ] F₀ :=
      LinearMap.snd ℝ E₀ F₀ - (f p : E₀ →ₗ[ℝ] F₀).comp (LinearMap.fst ℝ E₀ F₀)
    have hle : distributionSubmodule Y p ≤ LinearMap.ker gL := by
      rw [distributionSubmodule_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [gL, hY_graph p hp i]
    exact sub_eq_zero.1 (hle hz)
  have hgraph_sum : ∀ p ∈ S, ∀ v : E₀,
      ((v, f p v) : E₀ × F₀) = ∑ i : ι, c i ((A p).inverse v) • Y i p := by
    intro p hp v
    ext
    · rw [Prod.fst_sum]
      simpa [A, sum_apply] using (hA_right p hp v).symm
    · rw [Prod.snd_sum]
      simp [f, B, sum_apply]
  refine ⟨S, f, hS_open, hp₀S, hf_smooth, hY_graph, fun p hp ↦ ?_⟩
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro v w
  let V : E₀ × F₀ → E₀ × F₀ := fun q ↦ (v, f q v)
  let Wg : E₀ × F₀ → E₀ × F₀ := fun q ↦ (w, f q w)
  have hAinv_diff : DifferentiableAt ℝ (fun q ↦ (A q).inverse) p :=
    (hAinv_at p hp).differentiableAt (by simp)
  have hYp_diff : ∀ i, DifferentiableAt ℝ (Y i) p := fun i ↦
    ((hY_smooth i).contDiffAt (hU'.mem_nhds hp.1)).differentiableAt (by simp)
  have hav_diff : ∀ i, DifferentiableAt ℝ (fun q ↦ c i ((A q).inverse v)) p := fun i ↦
    (c i).differentiableAt.comp p (hAinv_diff.clm_apply (differentiableAt_const v))
  have haw_diff : ∀ i, DifferentiableAt ℝ (fun q ↦ c i ((A q).inverse w)) p := fun i ↦
    (c i).differentiableAt.comp p (hAinv_diff.clm_apply (differentiableAt_const w))
  have hV_eq : V =ᶠ[𝓝 p] fun q ↦ ∑ i : ι, c i ((A q).inverse v) • Y i q :=
    eventually_of_mem (hS_open.mem_nhds hp) fun q hq ↦ hgraph_sum q hq v
  have hW_eq : Wg =ᶠ[𝓝 p] fun q ↦ ∑ j : ι, c j ((A q).inverse w) • Y j q :=
    eventually_of_mem (hS_open.mem_nhds hp) fun q hq ↦ hgraph_sum q hq w
  have hbr_mem : lieBracket ℝ V Wg p ∈ distributionSubmodule Y p := by
    rw [hV_eq.lieBracket_vectorField_eq hW_eq]
    exact lieBracket_sum_smul_mem_distributionSubmodule hYp_diff hav_diff haw_diff
      (hY_inv p hp.1)
  have hbr_graph := hspan_graph p hp _ hbr_mem
  have hf_diff : DifferentiableAt ℝ f p := (hf_at p hp).differentiableAt (by simp)
  have hfv : HasFDerivAt (fun q ↦ f q v) ((fderiv ℝ f p).flip v) p := by
    simpa using hf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hfw : HasFDerivAt (fun q ↦ f q w) ((fderiv ℝ f p).flip w) p := by
    simpa using hf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have hVf : HasFDerivAt V ((0 : E₀ × F₀ →L[ℝ] E₀).prod ((fderiv ℝ f p).flip v)) p :=
    (hasFDerivAt_const v p).prodMk hfv
  have hWf : HasFDerivAt Wg ((0 : E₀ × F₀ →L[ℝ] E₀).prod ((fderiv ℝ f p).flip w)) p :=
    (hasFDerivAt_const w p).prodMk hfw
  have hfst : (lieBracket ℝ V Wg p).1 = 0 := by
    simp [lieBracket_eq, hVf.fderiv, hWf.fderiv]
  have hsnd : (lieBracket ℝ V Wg p).2 =
      fderiv ℝ f p (v, f p v) w - fderiv ℝ f p (w, f p w) v := by
    simp [lieBracket_eq, hVf.fderiv, hWf.fderiv, V, Wg]
  rw [hfst, map_zero, hsnd] at hbr_graph
  exact sub_eq_zero.1 hbr_graph

/-- **Sufficiency in the Frobenius theorem for vector-field distributions.** On a
finite-dimensional real normed space `E`, if a finite family `X : ι → E → E` is of class `C^(k+1)`
and involutive on an open neighborhood `U` of `x₀` and the generators `i ↦ X i x₀` are linearly
independent over `ℝ`, then `X` is locally integrable of class `C^(k+1)` at `x₀`. -/
theorem isLocallyIntegrableAt_of_isInvolutiveOn [Fintype ι] {k : ℕ∞} {U : Set E}
    {X : ι → E → E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX : ∀ i, ContDiffOn ℝ (k + 1) (X i) U)
    (hli : LinearIndependent ℝ (fun i ↦ X i x₀)) (hinv : IsInvolutiveOn X U) :
    IsLocallyIntegrableAt k X x₀ := by
  classical
  set E₀ : Submodule ℝ E := distributionSubmodule X x₀
  obtain ⟨F₀, hCompl⟩ := E₀.exists_isCompl
  let Φ : (E₀ × F₀) ≃L[ℝ] E := (E₀.prodEquivOfIsCompl F₀ hCompl).toContinuousLinearEquiv
  let p₀ : E₀ × F₀ := Φ.symm x₀
  let U' : Set (E₀ × F₀) := Φ ⁻¹' U
  have hU' : IsOpen U' := hU.preimage Φ.continuous
  have hp₀U' : p₀ ∈ U' := by simp [U', p₀, hx₀]
  let Y : ι → E₀ × F₀ → E₀ × F₀ := fun i p ↦ Φ.symm (X i (Φ p))
  have hY_smooth : ∀ i, ContDiffOn ℝ (k + 1) (Y i) U' := fun i ↦
    Φ.symm.contDiff.comp_contDiffOn ((hX i).comp Φ.contDiff.contDiffOn fun _ hp ↦ hp)
  have hY_inv : IsInvolutiveOn Y U' := by
    intro p hp i j
    have hXp : ∀ l, DifferentiableAt ℝ (X l) (Φ p) := fun l ↦
      ((hX l).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [lieBracket_conj_continuousLinearEquiv Φ (hXp i) (hXp j)]
    have hmem := hinv (Φ p) hp i j
    rw [mem_distributionSubmodule_iff] at hmem
    refine Submodule.span_induction (p := fun w _ ↦ Φ.symm w ∈ distributionSubmodule Y p)
      (fun _ hw ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hmem
    rcases hw with ⟨l, rfl⟩
    exact apply_mem_distributionSubmodule Y p l
  let b : Module.Basis ι ℝ E₀ := Module.Basis.span hli
  have hb : ∀ i, (Y i p₀).1 = b i := fun i ↦ by
    have hbi : (b i : E) = X i x₀ := congrArg Subtype.val (Module.Basis.span_apply hli i)
    have hYi : Y i p₀ = (b i, 0) := by
      simp only [Y, p₀, Φ.apply_symm_apply, ← hbi]
      exact E₀.prodEquivOfIsCompl_symm_apply_left F₀ hCompl (b i)
    exact congrArg Prod.fst hYi
  obtain ⟨S, f, hS_open, hp₀S, hf_smooth, hY_graph, hf_int⟩ :=
    exists_graph_isFrobeniusIntegrableAt b hU' hp₀U' hY_smooth hY_inv hb
  obtain ⟨u, e, hu₀, -, hefun, hesrc, he_smooth, hesymm_smooth, heslice⟩ :=
    TauCeti.exists_frobenius_flat_coordinate (x₀ := p₀.1) (y₀ := p₀.2) hf_smooth
      (hS_open.mem_nhds hp₀S) (eventually_of_mem (hS_open.mem_nhds hp₀S) hf_int)
  have hep₀ : e p₀ = p₀ := by
    rw [hefun]
    exact Prod.ext rfl hu₀
  have hp₀_tgt : p₀ ∈ e.target := hep₀ ▸ e.map_source hesrc
  let T : Set (E₀ × F₀) := e.target ∩ S
  have hT_open : IsOpen T := e.open_target.inter hS_open
  let W : Set E := Φ.symm ⁻¹' T
  have hW_open : IsOpen W := hT_open.preimage Φ.symm.continuous
  have hx₀W : x₀ ∈ W := ⟨hp₀_tgt, hp₀S⟩
  let Ψ : E → F₀ := fun x ↦ (e.symm (Φ.symm x)).2
  have hΨ_smooth : ContDiffOn ℝ (k + 1) Ψ W :=
    (ContinuousLinearMap.snd ℝ E₀ F₀).contDiff.comp_contDiffOn
      (hesymm_smooth.comp Φ.symm.contDiff.contDiffOn fun _ hx ↦ hx.1)
  have hΨ_prop : ∀ x ∈ W, Function.Surjective (fderiv ℝ Ψ x) ∧
      ∀ i, fderiv ℝ Ψ x (X i x) = 0 := by
    intro x hx
    set q : E₀ × F₀ := Φ.symm x
    have hqT : q ∈ T := hx
    set p : E₀ × F₀ := e.symm q
    have hp_src : p ∈ e.source := e.map_target hqT.1
    have hep : e p = q := e.right_inv hqT.1
    have he_diff : DifferentiableAt ℝ e p :=
      (he_smooth.contDiffAt (e.open_source.mem_nhds hp_src)).differentiableAt (by simp)
    have hesymm_diff : DifferentiableAt ℝ e.symm q :=
      (hesymm_smooth.contDiffAt (e.open_target.mem_nhds hqT.1)).differentiableAt (by simp)
    have hcomp_id : (fderiv ℝ e.symm q).comp (fderiv ℝ e p) =
        ContinuousLinearMap.id ℝ (E₀ × F₀) := by
      have hid : (fun r ↦ e.symm (e r)) =ᶠ[𝓝 p] id :=
        eventually_of_mem (e.open_source.mem_nhds hp_src) fun r hr ↦ e.left_inv hr
      have hesymm_ep : HasFDerivAt (e.symm : E₀ × F₀ → E₀ × F₀) (fderiv ℝ e.symm q) (e p) := by
        rw [hep]
        exact hesymm_diff.hasFDerivAt
      have h1 : HasFDerivAt (fun r ↦ e.symm (e r))
          ((fderiv ℝ e.symm q).comp (fderiv ℝ e p)) p :=
        hesymm_ep.comp p he_diff.hasFDerivAt
      exact h1.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hid)
    have hΨ_fderiv : fderiv ℝ Ψ x =
        (ContinuousLinearMap.snd ℝ E₀ F₀).comp
          ((fderiv ℝ e.symm q).comp (Φ.symm : E →L[ℝ] E₀ × F₀)) := by
      have hfΨ : HasFDerivAt Ψ
          ((ContinuousLinearMap.snd ℝ E₀ F₀).comp
            ((fderiv ℝ e.symm q).comp (Φ.symm : E →L[ℝ] E₀ × F₀))) x :=
        (ContinuousLinearMap.snd ℝ E₀ F₀).hasFDerivAt.comp x
          (hesymm_diff.hasFDerivAt.comp x (Φ.symm : E →L[ℝ] E₀ × F₀).hasFDerivAt)
      exact hfΨ.fderiv
    refine ⟨fun w ↦ ?_, fun i ↦ ?_⟩
    · refine ⟨Φ (fderiv ℝ e p (0, w)), ?_⟩
      have hkey := DFunLike.congr_fun hcomp_id (0, w)
      simp only [hΨ_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Φ.symm_apply_apply]
      simpa using congrArg Prod.snd hkey
    · have hslice_eq : (fderiv ℝ e p).comp (ContinuousLinearMap.inl ℝ E₀ F₀) =
          (ContinuousLinearMap.id ℝ E₀).prod (f q) := by
        have hinl : HasFDerivAt (fun z ↦ ((z, p.2) : E₀ × F₀))
            (ContinuousLinearMap.inl ℝ E₀ F₀) p.1 :=
          hasFDerivAt_prodMk_left p.1 p.2
        have h2 := heslice p hp_src
        rw [hep] at h2
        exact (he_diff.hasFDerivAt.comp p.1 hinl).unique h2
      have hYq : Y i q = fderiv ℝ e p ((Y i q).1, 0) := by
        have h3 := DFunLike.congr_fun hslice_eq (Y i q).1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at h3
        have hYi_pair : Y i q = ((Y i q).1, f q (Y i q).1) :=
          Prod.ext rfl (hY_graph q hqT.2 i)
        exact hYi_pair.trans h3.symm
      have hYq_def : Φ.symm (X i x) = Y i q := by simp [Y, q]
      have hkey := DFunLike.congr_fun hcomp_id ((Y i q).1, 0)
      rw [hΨ_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hYq_def, hYq]
      simpa using congrArg Prod.snd hkey
  have hfinrank_F₀ : Module.finrank ℝ F₀ = Module.finrank ℝ E - Fintype.card ι := by
    have hsum : Module.finrank ℝ E₀ + Module.finrank ℝ F₀ = Module.finrank ℝ E := by
      rw [← Module.finrank_prod]
      exact (E₀.prodEquivOfIsCompl F₀ hCompl).finrank_eq
    have hE₀ : Module.finrank ℝ E₀ = Fintype.card ι :=
      finrank_distributionSubmodule_eq_card hli
    omega
  let bF : Module.Basis (Fin (Module.finrank ℝ E - Fintype.card ι)) ℝ F₀ :=
    Module.finBasisOfFinrankEq ℝ F₀ hfinrank_F₀
  let coordF : Fin (Module.finrank ℝ E - Fintype.card ι) → F₀ →L[ℝ] ℝ :=
    fun a ↦ LinearMap.toContinuousLinearMap (bF.coord a)
  let h : Fin (Module.finrank ℝ E - Fintype.card ι) → E → ℝ := fun a x ↦ coordF a (Ψ x)
  have hh_fderiv : ∀ x ∈ W, ∀ a, fderiv ℝ (h a) x = (coordF a).comp (fderiv ℝ Ψ x) := by
    intro x hx a
    have hΨ_diff : DifferentiableAt ℝ Ψ x :=
      (hΨ_smooth.contDiffAt (hW_open.mem_nhds hx)).differentiableAt (by simp)
    exact ((coordF a).hasFDerivAt.comp x hΨ_diff.hasFDerivAt).fderiv
  refine ⟨W, h, hW_open, hx₀W, fun a ↦ (coordF a).contDiff.comp_contDiffOn hΨ_smooth,
    fun x hx ↦ ?_, fun x hx a i ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg a₀
    obtain ⟨v, hv⟩ := (hΨ_prop x hx).1 (bF a₀)
    have hcbF : ∀ a, coordF a (bF a₀) = if a = a₀ then 1 else 0 := fun a ↦ by
      change bF.repr (bF a₀) a = if a = a₀ then 1 else 0
      simp [Finsupp.single_apply]
    have hgv := DFunLike.congr_fun hg v
    simpa [sum_apply, smul_apply, zero_apply, hh_fderiv x hx, hv, hcbF] using hgv
  · rw [hh_fderiv x hx a, ContinuousLinearMap.comp_apply, (hΨ_prop x hx).2 i, map_zero]

/-- **The Frobenius theorem for vector-field distributions.** On a finite-dimensional real normed
space `E`, let `X : ι → E → E` (`ι` finite) be of class `C^(k+1)` (`1 ≤ k`) on an open
neighborhood `U` of `x₀` with `i ↦ X i x₀` linearly independent over `ℝ`. Then `X` is locally
integrable of class `C^(k+1)` at `x₀` if and only if `X` is involutive on some open neighborhood
`W ⊆ U` of `x₀`. -/
theorem isLocallyIntegrableAt_iff_eventually_isInvolutiveOn [Fintype ι] {k : ℕ∞} (hk : 1 ≤ k)
    {U : Set E} {X : ι → E → E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX : ∀ i, ContDiffOn ℝ (k + 1) (X i) U)
    (hli : LinearIndependent ℝ (fun i ↦ X i x₀)) :
    IsLocallyIntegrableAt k X x₀ ↔ ∃ W ⊆ U, IsOpen W ∧ x₀ ∈ W ∧ IsInvolutiveOn X W := by
  refine ⟨eventually_isInvolutiveOn_of_isLocallyIntegrableAt hk hU hx₀
    (fun i ↦ (hX i).differentiableOn (by simp)) hli, ?_⟩
  rintro ⟨W, hWU, hW, hx₀W, hinvW⟩
  exact isLocallyIntegrableAt_of_isInvolutiveOn hW hx₀W (fun i ↦ (hX i).mono hWU) hli hinvW

/-- **Existence of a transverse separating family of first integrals.** If an involutive `C^(k+1)`
frame `X : ι → E → E` on an open neighborhood `U` of `x₀` has linearly independent generators at
`x₀` and a vector field `Z : E → E` continuous at `x₀` satisfies
`Z x₀ ∉ distributionSubmodule X x₀`, then the codimension `Module.finrank ℝ E - Fintype.card ι` is
strictly positive and there exist an open neighborhood `W ⊆ U` of `x₀` and
`Module.finrank ℝ E - Fintype.card ι` functions `h a : E → ℝ` of class `C^(k+1)` on `W` whose
differentials are linearly independent on `W`, annihilate every `X i` on `W`, and satisfy
`fderiv ℝ (h a) x (Z x) ≠ 0` for all `x ∈ W` and all `a`. -/
theorem exists_annihilators_ne_zero_of_notMem [Fintype ι] {k : ℕ∞} {U : Set E} {X : ι → E → E}
    {Z : E → E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX : ∀ i, ContDiffOn ℝ (k + 1) (X i) U)
    (hli : LinearIndependent ℝ (fun i ↦ X i x₀)) (hinv : IsInvolutiveOn X U)
    (hZ_cont : ContinuousAt Z x₀) (hZ_notMem : Z x₀ ∉ distributionSubmodule X x₀) :
    0 < Module.finrank ℝ E - Fintype.card ι ∧
      ∃ (W : Set E) (h : Fin (Module.finrank ℝ E - Fintype.card ι) → E → ℝ),
        W ⊆ U ∧ IsOpen W ∧ x₀ ∈ W ∧ (∀ a, ContDiffOn ℝ (k + 1) (h a) W) ∧
          (∀ x ∈ W, LinearIndependent ℝ (fun a ↦ fderiv ℝ (h a) x)) ∧
          (∀ x ∈ W, ∀ a i, fderiv ℝ (h a) x (X i x) = 0) ∧
          ∀ x ∈ W, ∀ a, fderiv ℝ (h a) x (Z x) ≠ 0 := by
  classical
  obtain ⟨W₀, h₀, hW₀, hx₀W₀, hh₀_smooth, hh₀_li, hh₀_ann⟩ :=
    isLocallyIntegrableAt_of_isInvolutiveOn hU hx₀ hX hli hinv
  have hker := ker_iInter_eq_distributionSubmodule hli (hh₀_li x₀ hx₀W₀) (hh₀_ann x₀ hx₀W₀)
  have hnot_all : ¬ ∀ a, fderiv ℝ (h₀ a) x₀ (Z x₀) = 0 := by
    intro hall
    have hmem : Z x₀ ∈ {v : E | ∀ a, fderiv ℝ (h₀ a) x₀ v = 0} := hall
    rw [hker] at hmem
    exact hZ_notMem hmem
  push Not at hnot_all
  obtain ⟨a₀, ha₀⟩ := hnot_all
  refine ⟨a₀.pos, ?_⟩
  let h : Fin (Module.finrank ℝ E - Fintype.card ι) → E → ℝ := fun a ↦
    if fderiv ℝ (h₀ a) x₀ (Z x₀) = 0 then h₀ a + h₀ a₀ else h₀ a
  have hh_smooth : ∀ a, ContDiffOn ℝ (k + 1) (h a) W₀ := by
    intro a
    dsimp only [h]
    split_ifs
    · exact (hh₀_smooth a).add (hh₀_smooth a₀)
    · exact hh₀_smooth a
  have hh₀_diff : ∀ x ∈ W₀, ∀ a, DifferentiableAt ℝ (h₀ a) x := fun x hx a ↦
    ((hh₀_smooth a).contDiffAt (hW₀.mem_nhds hx)).differentiableAt (by simp)
  have hh_fderiv : ∀ x ∈ W₀, ∀ a, fderiv ℝ (h a) x =
      if fderiv ℝ (h₀ a) x₀ (Z x₀) = 0 then fderiv ℝ (h₀ a) x + fderiv ℝ (h₀ a₀) x
      else fderiv ℝ (h₀ a) x := by
    intro x hx a
    dsimp only [h]
    split_ifs
    · exact fderiv_add (hh₀_diff x hx a) (hh₀_diff x hx a₀)
    · rfl
  have hh_ann : ∀ x ∈ W₀, ∀ a i, fderiv ℝ (h a) x (X i x) = 0 := by
    intro x hx a i
    rw [hh_fderiv x hx a]
    split_ifs
    · simp [hh₀_ann x hx a i, hh₀_ann x hx a₀ i]
    · exact hh₀_ann x hx a i
  have hh_li : ∀ x ∈ W₀, LinearIndependent ℝ (fun a ↦ fderiv ℝ (h a) x) := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let s₀ := Finset.univ.filter fun b ↦ fderiv ℝ (h₀ b) x₀ (Z x₀) = 0
    have ha₀_notMem : a₀ ∉ s₀ := by simp [s₀, ha₀]
    have hrew : ∑ a, g a • fderiv ℝ (h a) x =
        ∑ a, (if a = a₀ then g a₀ + ∑ b ∈ s₀, g b else g a) • fderiv ℝ (h₀ a) x := by
      have hsplit : ∑ a, g a • fderiv ℝ (h a) x =
          ∑ a, g a • fderiv ℝ (h₀ a) x + (∑ b ∈ s₀, g b) • fderiv ℝ (h₀ a₀) x := by
        calc
          ∑ a, g a • fderiv ℝ (h a) x =
              ∑ a, (g a • fderiv ℝ (h₀ a) x +
                if fderiv ℝ (h₀ a) x₀ (Z x₀) = 0 then g a • fderiv ℝ (h₀ a₀) x else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hh_fderiv x hx a]
            split_ifs <;> simp [smul_add]
          _ = ∑ a, g a • fderiv ℝ (h₀ a) x +
              ∑ a, (if fderiv ℝ (h₀ a) x₀ (Z x₀) = 0 then g a • fderiv ℝ (h₀ a₀) x else 0) :=
            Finset.sum_add_distrib
          _ = ∑ a, g a • fderiv ℝ (h₀ a) x + (∑ b ∈ s₀, g b) • fderiv ℝ (h₀ a₀) x := by
            rw [← Finset.sum_filter, Finset.sum_smul]
      rw [hsplit, ← Finset.sum_erase_add _ _ (Finset.mem_univ a₀), add_assoc, ← add_smul]
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne : a ≠ a₀ := Finset.ne_of_mem_erase ha
      simp [hne]
    rw [hrew] at hg
    have hcoeff := Fintype.linearIndependent_iff.1 (hh₀_li x hx) _ hg
    have hother : ∀ b, b ≠ a₀ → g b = 0 := fun b hb ↦ by
      simpa [hb] using hcoeff b
    have hs₀_zero : ∑ b ∈ s₀, g b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ hother b (fun hba ↦ ha₀_notMem (hba ▸ hb))
    intro a
    by_cases ha_eq : a = a₀
    · subst ha_eq
      simpa [hs₀_zero] using hcoeff a
    · exact hother a ha_eq
  have hh_x₀_ne : ∀ a, fderiv ℝ (h a) x₀ (Z x₀) ≠ 0 := by
    intro a
    rw [hh_fderiv x₀ hx₀W₀ a]
    split_ifs with hz0
    · simp [hz0, ha₀]
    · exact hz0
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ a, fderiv ℝ (h a) x (Z x) ≠ 0 := by
    rw [eventually_all]
    intro a
    have hc_h : ContDiffAt ℝ (k + 1) (h a) x₀ :=
      (hh_smooth a).contDiffAt (hW₀.mem_nhds hx₀W₀)
    have hcont_fderiv : ContinuousAt (fderiv ℝ (h a)) x₀ :=
      hc_h.continuousAt_fderiv (by simp)
    have hcont_eval : ContinuousAt (fun x ↦ fderiv ℝ (h a) x (Z x)) x₀ :=
      hcont_fderiv.clm_apply hZ_cont
    exact hcont_eval.eventually_ne (hh_x₀_ne a)
  obtain ⟨W₁, hW₁_prop, hW₁_open, hx₀W₁⟩ := eventually_nhds_iff.1 hev
  let W : Set E := W₀ ∩ U ∩ W₁
  have hWU : W ⊆ U := fun _ hx ↦ hx.1.2
  have hWW₀ : W ⊆ W₀ := fun _ hx ↦ hx.1.1
  refine ⟨W, h, hWU, (hW₀.inter hU).inter hW₁_open, ⟨⟨hx₀W₀, hx₀⟩, hx₀W₁⟩,
    fun a ↦ (hh_smooth a).mono hWW₀,
    fun x hx ↦ hh_li x (hWW₀ hx),
    fun x hx ↦ hh_ann x (hWW₀ hx),
    fun x hx ↦ hW₁_prop x hx.2⟩

/-- **Single-observable separation from an involutive distribution.** Under the hypotheses of
`VectorField.exists_annihilators_ne_zero_of_notMem`, there exist an open neighborhood `W ⊆ U` of
`x₀` and a scalar function `h : E → ℝ` of class `C^(k+1)` on `W` whose differential annihilates
every `X i` on `W` while satisfying `fderiv ℝ h x (Z x) ≠ 0` for all `x ∈ W`. -/
theorem exists_annihilator_ne_zero_of_notMem [Finite ι] {k : ℕ∞} {U : Set E} {X : ι → E → E}
    {Z : E → E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hX : ∀ i, ContDiffOn ℝ (k + 1) (X i) U)
    (hli : LinearIndependent ℝ (fun i ↦ X i x₀)) (hinv : IsInvolutiveOn X U)
    (hZ_cont : ContinuousAt Z x₀) (hZ_notMem : Z x₀ ∉ distributionSubmodule X x₀) :
    ∃ (W : Set E) (h : E → ℝ),
      W ⊆ U ∧ IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ (k + 1) h W ∧
        (∀ x ∈ W, ∀ i, fderiv ℝ h x (X i x) = 0) ∧
        ∀ x ∈ W, fderiv ℝ h x (Z x) ≠ 0 := by
  cases nonempty_fintype ι
  obtain ⟨hq_pos, W, h, hWU, hW, hx₀W, hh_smooth, -, hh_ann, hh_Z⟩ :=
    exists_annihilators_ne_zero_of_notMem hU hx₀ hX hli hinv hZ_cont hZ_notMem
  let a₀ : Fin (Module.finrank ℝ E - Fintype.card ι) := ⟨0, hq_pos⟩
  exact ⟨W, h a₀, hWU, hW, hx₀W, hh_smooth a₀, fun x hx i ↦ hh_ann x hx a₀ i,
    fun x hx ↦ hh_Z x hx a₀⟩

end Frobenius

/-! ### Non-Degenerate Coordinate-Plane and Contact-Plane Witnesses on `ℝ³` -/

section Witnesses

/-- The constant coordinate 2-frame on `EuclideanSpace ℝ (Fin 3)` spanned by the first two
standard basis vectors `e₀` and `e₁`. -/
noncomputable def coordPlaneFrame (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i.castSucc 1

/-- Definitional unfolding of `VectorField.coordPlaneFrame`. -/
theorem coordPlaneFrame_def :
    coordPlaneFrame = fun (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 3)) ↦
      EuclideanSpace.single i.castSucc (1 : ℝ) := by rfl

@[simp, grind =]
theorem coordPlaneFrame_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPlaneFrame i x = EuclideanSpace.single i.castSucc 1 := by rfl

/-- The generators of `VectorField.coordPlaneFrame` are linearly independent at every point of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem linearIndependent_coordPlaneFrame (x : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ coordPlaneFrame i x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i.castSucc) hg
  fin_cases i <;>
    simpa [Fin.sum_univ_two, coordPlaneFrame_apply, EuclideanSpace.single,
      PiLp.single_apply] using hval

/-- **Positive witness (involutive coordinate 2-frame).** `VectorField.coordPlaneFrame` is
involutive on `Set.univ`. -/
theorem isInvolutiveOn_coordPlaneFrame :
    IsInvolutiveOn coordPlaneFrame (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x _ i j
  have hbr : lieBracket ℝ (coordPlaneFrame i) (coordPlaneFrame j) x = 0 := by
    simp [lieBracket_eq, coordPlaneFrame_def]
  rw [hbr]
  exact Submodule.zero_mem _

/-- **Positive witness (local integrability of the coordinate 2-frame).** At every point `x₀` of
`EuclideanSpace ℝ (Fin 3)` and for every smoothness order `k : ℕ∞`, `VectorField.coordPlaneFrame`
is locally integrable of class `C^(k+1)`. -/
theorem isLocallyIntegrableAt_coordPlaneFrame (k : ℕ∞) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLocallyIntegrableAt k coordPlaneFrame x₀ :=
  isLocallyIntegrableAt_of_isInvolutiveOn isOpen_univ (Set.mem_univ x₀)
    (fun _ ↦ contDiffOn_const) (linearIndependent_coordPlaneFrame x₀)
    isInvolutiveOn_coordPlaneFrame

/-- The standard **contact 2-frame** on `EuclideanSpace ℝ (Fin 3)` given by
`X₀(x) = (1, 0, 0)` and `X₁(x) = (0, 1, x₀)`, spanning the kernel of the contact 1-form
`dx₂ - x₀ dx₁`. -/
noncomputable def contactFrame :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ![fun _ ↦ EuclideanSpace.single 0 1,
    fun x ↦ EuclideanSpace.single 1 1 + x 0 • EuclideanSpace.single 2 1]

/-- Definitional unfolding of `VectorField.contactFrame`. -/
theorem contactFrame_def :
    contactFrame =
      ![fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single 0 1,
        fun x : EuclideanSpace ℝ (Fin 3) ↦
          EuclideanSpace.single 1 1 + x 0 • EuclideanSpace.single 2 1] := by rfl

@[simp, grind =]
theorem contactFrame_zero_apply (x : EuclideanSpace ℝ (Fin 3)) :
    contactFrame 0 x = EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem contactFrame_one_apply (x : EuclideanSpace ℝ (Fin 3)) :
    contactFrame 1 x = EuclideanSpace.single 1 1 + x 0 • EuclideanSpace.single 2 1 := by rfl

/-- The contact 2-frame `VectorField.contactFrame` is pointwise linearly independent at every
`x : EuclideanSpace ℝ (Fin 3)`. -/
theorem linearIndependent_contactFrame (x : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ contactFrame i x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    simpa [Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply] using h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    simpa [Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply] using h1

/-- The Lie bracket `[X₀, X₁]` of `VectorField.contactFrame` equals the vertical basis vector
`(0, 0, 1)` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lieBracket_contactFrame (x : EuclideanSpace ℝ (Fin 3)) :
    lieBracket ℝ (contactFrame 0) (contactFrame 1) x = EuclideanSpace.single 2 1 := by
  have h0 : HasFDerivAt (contactFrame 0) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) x := by
    have hfun0 : contactFrame 0 = fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext y j
      simp [contactFrame_zero_apply]
    rw [hfun0]
    exact hasFDerivAt_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
  have h1 : HasFDerivAt (contactFrame 1) L x := by
    have hfun : contactFrame 1 = fun y : EuclideanSpace ℝ (Fin 3) ↦
        EuclideanSpace.single 1 1 + L y := by
      ext y j
      simp [contactFrame_one_apply, L, EuclideanSpace.proj]
    rw [hfun]
    have hadd := (hasFDerivAt_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) x).add L.hasFDerivAt
    rwa [zero_add] at hadd
  rw [lieBracket_eq]
  simp [h0.fderiv, h1.fderiv, L, EuclideanSpace.proj, EuclideanSpace.single]

/-- At every `x : EuclideanSpace ℝ (Fin 3)`, the Lie bracket
`lieBracket ℝ (contactFrame 0) (contactFrame 1) x = (0, 0, 1)` lies outside
`distributionSubmodule contactFrame x`. -/
theorem lieBracket_contactFrame_notMem (x : EuclideanSpace ℝ (Fin 3)) :
    lieBracket ℝ (contactFrame 0) (contactFrame 1) x ∉
      distributionSubmodule contactFrame x := by
  rw [lieBracket_contactFrame]
  intro hmem
  let α : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) -
      x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  have hle : distributionSubmodule contactFrame x ≤ LinearMap.ker α := by
    rw [distributionSubmodule_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      simp [α, LinearMap.mem_ker, EuclideanSpace.proj, EuclideanSpace.single, sub_self]
  have hker := hle hmem
  simp [α, LinearMap.mem_ker, EuclideanSpace.proj, EuclideanSpace.single] at hker

/-- **Sharpness witness (non-involutivity of the contact 2-frame).** `VectorField.contactFrame` is
not involutive on any nonempty subset `U` of `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isInvolutiveOn_contactFrame {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U.Nonempty) : ¬ IsInvolutiveOn contactFrame U := by
  obtain ⟨x, hx⟩ := hU
  intro hinv
  exact lieBracket_contactFrame_notMem x (hinv x hx 0 1)

/-- **Sharpness witness (non-integrability of the contact 2-frame).** For every smoothness order
`1 ≤ k` and every base point `x₀`, `VectorField.contactFrame` is not locally integrable of class
`C^(k+1)` at `x₀`. -/
theorem not_isLocallyIntegrableAt_contactFrame {k : ℕ∞} (hk : 1 ≤ k)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : ¬ IsLocallyIntegrableAt k contactFrame x₀ := by
  intro hint
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
  have hdiff : ∀ i : Fin 2, DifferentiableOn ℝ (contactFrame i) Set.univ := by
    intro i
    fin_cases i
    · change DifferentiableOn ℝ (contactFrame 0) Set.univ
      have hfun0 : contactFrame 0 = fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        ext y j
        simp [contactFrame_zero_apply]
      rw [hfun0]
      exact differentiableOn_const _
    · change DifferentiableOn ℝ (contactFrame 1) Set.univ
      have hfun1 : contactFrame 1 = fun y ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + L y := by
        ext y j
        simp [contactFrame_one_apply, L, EuclideanSpace.proj]
      rw [hfun1]
      exact (differentiableOn_const _).add L.differentiableOn
  obtain ⟨W, -, -, hx₀W, hinvW⟩ :=
    eventually_isInvolutiveOn_of_isLocallyIntegrableAt hk isOpen_univ (Set.mem_univ x₀) hdiff
      (linearIndependent_contactFrame x₀) hint
  exact not_isInvolutiveOn_contactFrame ⟨x₀, hx₀W⟩ hinvW

/-- Specialization at the origin `0` and smoothness order `k = 1`: `VectorField.contactFrame` is
not locally integrable of class `C²` at `0 : EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isLocallyIntegrableAt_one_contactFrame_zero :
    ¬ IsLocallyIntegrableAt 1 contactFrame 0 :=
  not_isLocallyIntegrableAt_contactFrame le_rfl 0

end Witnesses

end VectorField
