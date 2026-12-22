module

public import PaperLib.Algebra.Polynomial.FoldedWronskian
public import PaperLib.Algebra.Polynomial.HasseWronskianChar
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import PaperLib.InformationTheory.Coding.MultiplicityCode
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Strong Subspace Designs and Evaluation-Code Constructions

This module formalizes `(ℓ, A)`-strong subspace designs (`InformationTheory.IsStrongSubspaceDesign`)
in the sense of Guruswami–Kopparty (2016) together with their core algebraic properties and the
explicit polynomial-evaluation constructions from folded Reed–Solomon codes and univariate
multiplicity codes.

## Main declarations

* `InformationTheory.IsStrongSubspaceDesign`: a finite family `H : ι → Submodule F V` of
  subspaces forms an `(ℓ, A)`-strong subspace design if `∑ i, dim_F (H i ∩ W) ≤ A` for every
  finite-dimensional subspace `W ≤ V` of dimension `ℓ`, with unfolding/ergonomics lemmas
  `isStrongSubspaceDesign_def`, `isStrongSubspaceDesign_iff`, `isStrongSubspaceDesign_iff_of_pos`,
  `isStrongSubspaceDesign_iff_of_finite`, `isStrongSubspaceDesign_zero_iff`,
  `IsStrongSubspaceDesign.mono`, `IsStrongSubspaceDesign.sum_finrank_inf_le`,
  `IsStrongSubspaceDesign.sum_finrank_inf_le_of_le`, and `isStrongSubspaceDesign_map_equiv_iff`.
* `InformationTheory.frsKernelSubspace`, `InformationTheory.mem_frsKernelSubspace`,
  `InformationTheory.multKernelSubspace`, `InformationTheory.mem_multKernelSubspace`: coordinate
  evaluation-kernel subspaces inside `Polynomial.degreeLT F k` for folded Reed–Solomon and
  univariate multiplicity codes.
* `InformationTheory.mul_sum_finrank_inf_frsKernelSubspace_le`,
  `InformationTheory.isStrongSubspaceDesign_frsKernelSubspace`,
  `InformationTheory.isStrongSubspaceDesign_frsKernelSubspace_of_isGenerator`: Guruswami–Kopparty
  Theorem 14 establishing that appropriate folded Reed–Solomon kernel subspaces form an
  `(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace design for `ℓ ≤ s` whenever `d ↦ γ ^ d` is
  injective on `Fin k`.
* `InformationTheory.mul_sum_finrank_inf_multKernelSubspace_le`,
  `InformationTheory.isStrongSubspaceDesign_multKernelSubspace`,
  `InformationTheory.isStrongSubspaceDesign_multKernelSubspace_zmod`: Guruswami–Kopparty Theorem 17
  establishing that injective-locus univariate multiplicity kernel subspaces form an
  `(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace design for `ℓ ≤ s` when
  `ringChar F = 0 ∨ k ≤ ringChar F`.
* `InformationTheory.isStrongSubspaceDesign_frsKernelSubspace_zmod_seven`,
  `InformationTheory.isStrongSubspaceDesign_multKernelSubspace_zmod_five`,
  `InformationTheory.not_isStrongSubspaceDesign_frsKernelSubspace_zmod_seven_three`: concrete
  non-vacuity witnesses and sharpness beyond `ℓ ≤ s`.

## References

* V. Guruswami and S. Kopparty, *Explicit subspace designs*, Combinatorica 36 (2016), no. 2,
  161–185.
* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace InformationTheory

/-! ### Strong subspace designs and core API -/

section SubspaceDesignAPI

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- A finite family of subspaces `H : ι → Submodule F V` is an **`(ℓ, A)`-strong subspace
design** over `F` if every finite-dimensional subspace `W ≤ V` of dimension `ℓ` satisfies
`∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A`. Requiring `Module.Finite F W` avoids the
`Module.finrank = 0` totalization trap on infinite-dimensional subspaces at `ℓ = 0`. -/
def IsStrongSubspaceDesign (H : ι → Submodule F V) (ℓ : ℕ) (A : ℝ) : Prop :=
  ∀ W : Submodule F V, Module.Finite F W → Module.finrank F W = ℓ →
    ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A

/-- Definitional expansion of `IsStrongSubspaceDesign`. -/
theorem isStrongSubspaceDesign_def (H : ι → Submodule F V) (ℓ : ℕ) (A : ℝ) :
    IsStrongSubspaceDesign H ℓ A =
      (∀ W : Submodule F V, Module.Finite F W → Module.finrank F W = ℓ →
        ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A) := (rfl)

/-- Unfolding equivalence for `IsStrongSubspaceDesign`. -/
@[simp, grind =]
theorem isStrongSubspaceDesign_iff {H : ι → Submodule F V} {ℓ : ℕ} {A : ℝ} :
    IsStrongSubspaceDesign H ℓ A ↔
      ∀ W : Submodule F V, Module.Finite F W → Module.finrank F W = ℓ →
        ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A :=
  Iff.rfl

/-- For positive target dimension `1 ≤ ℓ`, `Module.finrank F W = ℓ` automatically entails
`Module.Finite F W`, so the finiteness binder is redundant. -/
theorem isStrongSubspaceDesign_iff_of_pos {H : ι → Submodule F V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {A : ℝ} :
    IsStrongSubspaceDesign H ℓ A ↔
      ∀ W : Submodule F V, Module.finrank F W = ℓ →
        ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A := by
  refine ⟨fun h W hW ↦ h W (Module.finite_of_finrank_pos (by omega)) hW,
    fun h W _ hW ↦ h W hW⟩

/-- Inside a finite-dimensional ambient space `V`, every subspace is finite-dimensional, so
`Module.Finite F W` is automatically satisfied. -/
theorem isStrongSubspaceDesign_iff_of_finite [Module.Finite F V]
    {H : ι → Submodule F V} {ℓ : ℕ} {A : ℝ} :
    IsStrongSubspaceDesign H ℓ A ↔
      ∀ W : Submodule F V, Module.finrank F W = ℓ →
        ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A :=
  ⟨fun h W hW ↦ h W inferInstance hW, fun h W _ hW ↦ h W hW⟩

/-- At dimension `ℓ = 0`, `IsStrongSubspaceDesign H 0 A` holds if and only if `0 ≤ A`. -/
theorem isStrongSubspaceDesign_zero_iff {H : ι → Submodule F V} {A : ℝ} :
    IsStrongSubspaceDesign H 0 A ↔ 0 ≤ A := by
  constructor
  · intro h
    have hbot := h ⊥ inferInstance (finrank_bot F V)
    have h0 : ∀ i : ι, (Module.finrank F ↥(H i ⊓ ⊥) : ℝ) = 0 := fun i ↦ by
      simp
    simp_rw [h0, Finset.sum_const_zero] at hbot
    exact hbot
  · intro hA W _ hW
    have hWbot : W = ⊥ := (Submodule.finrank_eq_zero).mp hW
    subst hWbot
    have h0 : ∀ i : ι, (Module.finrank F ↥(H i ⊓ ⊥) : ℝ) = 0 := fun i ↦ by
      simp
    simp_rw [h0, Finset.sum_const_zero]
    exact hA

/-- Relaxing the bound `A₁ ≤ A₂` preserves `(ℓ, A)`-strong subspace designs. -/
theorem IsStrongSubspaceDesign.mono {H : ι → Submodule F V} {ℓ : ℕ} {A₁ A₂ : ℝ}
    (h : IsStrongSubspaceDesign H ℓ A₁) (hA : A₁ ≤ A₂) :
    IsStrongSubspaceDesign H ℓ A₂ :=
  fun W hfin hW ↦ (h W hfin hW).trans hA

/-- Direct application of `IsStrongSubspaceDesign` to a finite-dimensional `ℓ`-dimensional
subspace `W ≤ V`. -/
theorem IsStrongSubspaceDesign.sum_finrank_inf_le {H : ι → Submodule F V} {ℓ : ℕ} {A : ℝ}
    (h : IsStrongSubspaceDesign H ℓ A) (W : Submodule F V)
    [Module.Finite F W] (hW : Module.finrank F W = ℓ) :
    ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A :=
  h W inferInstance hW

private theorem finrank_inf_le_of_le {p q₁ q₂ : Submodule F V} [Module.Finite F q₂]
    (hq : q₁ ≤ q₂) :
    Module.finrank F ↥(p ⊓ q₁) ≤ Module.finrank F ↥(p ⊓ q₂) := by
  have hle : p ⊓ q₁ ≤ p ⊓ q₂ := inf_le_inf_left p hq
  have : Module.Finite F ↥(p ⊓ q₂) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_right : p ⊓ q₂ ≤ q₂))
      (Submodule.inclusion_injective _)
  exact (Submodule.inclusion hle).finrank_le_finrank_of_injective
    (Submodule.inclusion_injective hle)

private theorem exists_le_finrank_eq_of_le [Module.Finite F V]
    (W : Submodule F V) {ℓ : ℕ} (hW : Module.finrank F W ≤ ℓ) (hℓ : ℓ ≤ Module.finrank F V) :
    ∃ U : Submodule F V, W ≤ U ∧ Module.finrank F U = ℓ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hW
  induction d generalizing W with
  | zero => exact ⟨W, le_rfl, by omega⟩
  | succ d ih =>
    have hlt : Module.finrank F W < Module.finrank F V := by omega
    have hWne : W ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hlt
      exact (lt_irrefl _) hlt
    have hex : ∃ x : V, x ∉ W := by
      by_contra hall
      push Not at hall
      exact hWne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨x, hxW⟩ := hex
    have hx0 : x ≠ 0 := fun h0 ↦ hxW (h0 ▸ W.zero_mem)
    let L : Submodule F V := F ∙ x
    have hinf : W ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro y ⟨hyW, hyL⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyL
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        exact hxW (by simpa [hc] using W.smul_mem c⁻¹ hyW)
    have hdimL : Module.finrank F L = 1 := finrank_span_singleton hx0
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W L
    have hinf0 : Module.finrank F ↥(W ⊓ L) = 0 := by
      rw [hinf]
      exact finrank_bot F V
    have hdimSup : Module.finrank F ↥(W ⊔ L) = Module.finrank F W + 1 := by omega
    obtain ⟨U, hWU, hUdim⟩ := ih (W ⊔ L) (by omega) (by omega)
    exact ⟨U, le_sup_left.trans hWU, hUdim⟩

/-- Inside a finite-dimensional space `V` of dimension at least `ℓ`, an `(ℓ, A)`-strong subspace
design upper-bounds `∑ i, dim_F (H i ⊓ W)` for every subspace `W ≤ V` of dimension at most `ℓ`. -/
theorem IsStrongSubspaceDesign.sum_finrank_inf_le_of_le [Module.Finite F V]
    {H : ι → Submodule F V} {ℓ : ℕ} {A : ℝ}
    (h : IsStrongSubspaceDesign H ℓ A) (hℓ : ℓ ≤ Module.finrank F V)
    (W : Submodule F V) (hW : Module.finrank F W ≤ ℓ) :
    ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤ A := by
  obtain ⟨U, hWU, hUdim⟩ := exists_le_finrank_eq_of_le W hW hℓ
  have hle :
      ∑ i : ι, (Module.finrank F ↥(H i ⊓ W) : ℝ) ≤
        ∑ i : ι, (Module.finrank F ↥(H i ⊓ U) : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact_mod_cast finrank_inf_le_of_le (p := H i) hWU
  exact hle.trans (h U inferInstance hUdim)

/-- Transporting a family of subspaces along a linear equivalence preserves `(ℓ, A)`-strong
subspace designs. -/
theorem isStrongSubspaceDesign_map_equiv_iff {V₂ : Type*} [AddCommGroup V₂] [Module F V₂]
    (e : V ≃ₗ[F] V₂) (H : ι → Submodule F V) (ℓ : ℕ) (A : ℝ) :
    IsStrongSubspaceDesign (fun i ↦ (H i).map (e : V →ₗ[F] V₂)) ℓ A ↔
      IsStrongSubspaceDesign H ℓ A := by
  have hmap_inf : ∀ (i : ι) (W : Submodule F V),
      ((H i).map (e : V →ₗ[F] V₂)) ⊓ (W.map (e : V →ₗ[F] V₂)) =
        (H i ⊓ W).map (e : V →ₗ[F] V₂) := fun i W ↦ by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, heq⟩⟩
      obtain rfl : b = a := e.injective heq
      exact ⟨b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  have heq_finrank : ∀ (K : Submodule F V),
      Module.finrank F ↥(K.map (e : V →ₗ[F] V₂)) = Module.finrank F K := fun K ↦
    (e.submoduleMap K).symm.finrank_eq
  constructor
  · intro h W hWfin hWdim
    have hfin' : Module.Finite F ↥(W.map (e : V →ₗ[F] V₂)) :=
      Module.Finite.equiv (e.submoduleMap W)
    have hW' := h (W.map (e : V →ₗ[F] V₂)) hfin' (by rw [heq_finrank, hWdim])
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans_le hW'
    rw [hmap_inf, heq_finrank]
  · intro h W' hW'fin hW'dim
    let W : Submodule F V := W'.map (e.symm : V₂ →ₗ[F] V)
    have hWmap : W.map (e : V →ₗ[F] V₂) = W' := by
      ext x
      simp only [W, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
    have hWfin : Module.Finite F W := Module.Finite.equiv (e.symm.submoduleMap W')
    have hWdim : Module.finrank F W = ℓ := by
      rw [← hW'dim, ← hWmap, heq_finrank]
    have hW := h W hWfin hWdim
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hW
    rw [← hWmap, hmap_inf, heq_finrank]

end SubspaceDesignAPI

/-! ### Coordinate evaluation-kernel subspaces and basis-extension helper -/

section KernelSubspaces

variable {ι F : Type*} [CommSemiring F]

/-- The kernel subspace of `Polynomial.degreeLT F k` consisting of polynomials whose `s`-folded
evaluation at coordinate `i : ι` vanishes identically. -/
def frsKernelSubspace (s : ℕ) (γ : F) (α : ι → F) (k : ℕ) (i : ι) :
    Submodule F (Polynomial.degreeLT F k) :=
  LinearMap.ker ((LinearMap.proj i).comp (frsEvalLinearMap s γ α k))

/-- Membership characterization for `frsKernelSubspace`. -/
@[simp, grind =]
theorem mem_frsKernelSubspace {s : ℕ} {γ : F} {α : ι → F} {k : ℕ} {i : ι}
    {f : Polynomial.degreeLT F k} :
    f ∈ frsKernelSubspace s γ α k i ↔ ∀ j : Fin s, f.val.eval (γ ^ (j : ℕ) * α i) = 0 := by
  simp [frsKernelSubspace, funext_iff]

/-- The kernel subspace of `Polynomial.degreeLT F k` consisting of polynomials whose first `s`
Hasse derivatives all vanish at `α i`. -/
def multKernelSubspace (s : ℕ) (α : ι → F) (k : ℕ) (i : ι) :
    Submodule F (Polynomial.degreeLT F k) :=
  LinearMap.ker ((LinearMap.proj i).comp (multEvalLinearMap s α k))

/-- Membership characterization for `multKernelSubspace`. -/
@[simp, grind =]
theorem mem_multKernelSubspace {s : ℕ} {α : ι → F} {k : ℕ} {i : ι}
    {f : Polynomial.degreeLT F k} :
    f ∈ multKernelSubspace s α k i ↔
      ∀ j : Fin s, (Polynomial.hasseDeriv (j : ℕ) f.val).eval (α i) = 0 := by
  simp [multKernelSubspace, funext_iff]

end KernelSubspaces

section BasisHelper

private lemma finite_degreeLT {F : Type*} [Field F] (k : ℕ) :
    Module.Finite F (Polynomial.degreeLT F k) :=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv F k).toLinearMap
    (Polynomial.degreeLTEquiv F k).injective

/-- Given a finite-dimensional subspace `W ≤ V` with `Fin ℓ`-basis `u` and any submodule `H ≤ V`,
produces a family `v : Fin ℓ → W` together with an index subset `s₀` of size
`dim_F (H ∩ W)` lying in `H` and an invertible transition matrix `A` expressing `v` in terms of
`u`. -/
private lemma exists_det_ne_zero_basis_extending {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    {W H : Submodule F V} [Module.Finite F W] {ℓ : ℕ} (hW : Module.finrank F W = ℓ)
    (u : Module.Basis (Fin ℓ) F W) :
    ∃ (v : Fin ℓ → W) (s₀ : Finset (Fin ℓ)) (A : Matrix (Fin ℓ) (Fin ℓ) F),
      s₀.card = Module.finrank F ↥(H ⊓ W) ∧
      (∀ r ∈ s₀, (v r : V) ∈ H) ∧
      (∀ r, v r = ∑ q, A q r • u q) ∧
      A.det ≠ 0 := by
  let U : Submodule F W := (H ⊓ W).comap W.subtype
  have eU : U ≃ₗ[F] ↥(H ⊓ W) :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdimU : Module.finrank F U = Module.finrank F ↥(H ⊓ W) := eU.finrank_eq
  set t : ℕ := Module.finrank F ↥(H ⊓ W)
  have htℓ : t ≤ ℓ := by
    rw [← hdimU, ← hW]
    exact Submodule.finrank_le U
  obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
  let eProd : (U × U') ≃ₗ[F] W := Submodule.prodEquivOfIsCompl U U' hUU'
  have hdimU' : Module.finrank F U' = ℓ - t := by
    have hsum : Module.finrank F U + Module.finrank F U' = ℓ := by
      rw [← hW, ← eProd.finrank_eq, Module.finrank_prod]
    omega
  let bU : Module.Basis (Fin t) F U := Module.finBasisOfFinrankEq F U hdimU
  let bU' : Module.Basis (Fin (ℓ - t)) F U' := Module.finBasisOfFinrankEq F U' hdimU'
  let bSum : Module.Basis (Fin t ⊕ Fin (ℓ - t)) F W := (bU.prod bU').map eProd
  let eFin : Fin t ⊕ Fin (ℓ - t) ≃ Fin ℓ := finSumFinEquiv.trans (finCongr (by omega))
  let vBasis : Module.Basis (Fin ℓ) F W := bSum.reindex eFin
  let A : Matrix (Fin ℓ) (Fin ℓ) F := Matrix.of fun q r ↦ u.repr (vBasis r) q
  let B : Matrix (Fin ℓ) (Fin ℓ) F := Matrix.of fun p q ↦ vBasis.repr (u q) p
  have hv_lin : ∀ r, vBasis r = ∑ q, A q r • u q := by
    intro r
    simp [A]
  have hBA : B * A = 1 := by
    ext p r
    rw [Matrix.mul_apply, Matrix.one_apply]
    let φ : W →ₗ[F] F := vBasis.coord p
    have hcongr : ∑ q : Fin ℓ, B p q * A q r = φ (∑ q : Fin ℓ, A q r • u q) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [φ, B, mul_comm]
    rw [hcongr, ← hv_lin r]
    simp [φ, Finsupp.single_apply]
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hdet : (B * A).det = (1 : Matrix (Fin ℓ) (Fin ℓ) F).det := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hdet
    exact zero_ne_one hdet
  let s₀ : Finset (Fin ℓ) := Finset.univ.image (eFin ∘ Sum.inl)
  refine ⟨vBasis, s₀, A, ?_, ?_, hv_lin, hAdet⟩
  · dsimp only [s₀]
    rw [Finset.card_image_of_injective _ (eFin.injective.comp Sum.inl_injective),
      Finset.card_univ, Fintype.card_fin]
  · intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    have hv_eq : vBasis (eFin (Sum.inl a)) = (bU a : W) := by
      have h1 : bSum (Sum.inl a) = eProd (bU a, (0 : U')) := by
        simp [bSum]
      have h2 : (eProd (bU a, (0 : U')) : W) = (bU a : W) := by
        simp [eProd]
      simpa [vBasis] using h1.trans h2
    dsimp only [Function.comp_apply]
    rw [hv_eq]
    exact (bU a).property.1

end BasisHelper

/-! ### Folded Reed–Solomon strong subspace design (Guruswami–Kopparty Theorem 14) -/

section FoldedRSSubspaceDesign

/-- **Guruswami–Kopparty Theorem 14 (multiplicative form)**: for `ℓ ≤ s` and an `ℓ`-dimensional
subspace `W ≤ Polynomial.degreeLT F k`, if `d ↦ γ ^ d` is injective on `Fin k` and
`α : ι → F` is appropriate for `(s, γ)`, then
`(s - ℓ + 1) * ∑ i : ι, dim_F (frsKernelSubspace s γ α k i ⊓ W) ≤ ℓ * (k - 1)`. -/
theorem mul_sum_finrank_inf_frsKernelSubspace_le
    {ι F : Type*} [Field F] [Fintype ι]
    {s k : ℕ} {γ : F} {α : ι → F}
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α)
    {W : Submodule F (Polynomial.degreeLT F k)}
    {ℓ : ℕ} (hW : Module.finrank F W = ℓ) (hℓ : ℓ ≤ s) :
    (s - ℓ + 1) * ∑ i : ι, Module.finrank F ↥(frsKernelSubspace s γ α k i ⊓ W) ≤
      ℓ * (k - 1) := by
  classical
  have : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT k
  have : Module.Finite F W := inferInstance
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    subst hWbot
    simp
  let u : Module.Basis (Fin ℓ) F W := Module.finBasisOfFinrankEq F W hW
  let uPoly : Fin ℓ → Polynomial.degreeLT F k := fun q ↦ (u q : Polynomial.degreeLT F k)
  have huLI : LinearIndependent F fun q : Fin ℓ ↦ (uPoly q : F[X]) := by
    have hsub : LinearIndependent F fun q : Fin ℓ ↦ uPoly q :=
      u.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact hsub.map' (Submodule.subtype (Polynomial.degreeLT F k)) (Submodule.ker_subtype _)
  let P : F[X] := foldedWronskian γ fun q ↦ (uPoly q : F[X])
  have hP0 : P ≠ 0 :=
    (linearIndependent_iff_foldedWronskian_ne_zero γ (fun q ↦ (uPoly q).property) hγ).mp huLI
  have hPdeg : P.natDegree ≤ ℓ * (k - 1) :=
    natDegree_foldedWronskian_le_of_degreeLT γ uPoly
  let t : ι → ℕ := fun i ↦ Module.finrank F ↥(frsKernelSubspace s γ α k i ⊓ W)
  have hdvd_pt : ∀ (i : ι) (j : Fin (s - ℓ + 1)),
      (X - C (γ ^ (j : ℕ) * α i)) ^ t i ∣ P := by
    intro i j
    obtain ⟨v, s₀, A, hs₀card, hvH, hv_lin, hAdet⟩ :=
      exists_det_ne_zero_basis_extending (H := frsKernelSubspace s γ α k i) hW u
    let vPoly : Fin ℓ → Polynomial.degreeLT F k := fun r ↦ (v r : Polynomial.degreeLT F k)
    have hW_eq : foldedWronskian γ (fun r ↦ (vPoly r : F[X])) = C A.det * P := by
      have hv_eq : (fun r ↦ (vPoly r : F[X])) = fun r ↦ ∑ q, A q r • (uPoly q : F[X]) := by
        ext1 r
        have hv' := congrArg (fun x : W ↦ ((x : Polynomial.degreeLT F k) : F[X])) (hv_lin r)
        simpa [vPoly, uPoly, map_sum, map_smul] using hv'
      rw [hv_eq, foldedWronskian_mul_matrix]
    have hdvd_v : (X - C (γ ^ (j : ℕ) * α i)) ^ s₀.card ∣
        foldedWronskian γ (fun r ↦ (vPoly r : F[X])) := by
      refine pow_X_sub_C_dvd_foldedWronskian γ _ s₀ (γ ^ (j : ℕ) * α i) ?_
      intro r hr row
      have hmem := mem_frsKernelSubspace.mp (hvH r hr)
      have hidx : (row : ℕ) + (j : ℕ) < s := by
        have h1 : (row : ℕ) ≤ ℓ - 1 := Nat.le_pred_of_lt row.isLt
        have h2 : (j : ℕ) ≤ s - ℓ := Nat.le_pred_of_lt j.isLt
        omega
      have hroot := hmem ⟨(row : ℕ) + (j : ℕ), hidx⟩
      rw [← mul_assoc, ← pow_add]
      simpa [vPoly] using hroot
    rw [hs₀card, hW_eq] at hdvd_v
    exact (IsUnit.dvd_mul_left (isUnit_C.mpr (Ne.isUnit hAdet))).mp hdvd_v
  let pts : ι × Fin (s - ℓ + 1) → F := fun p ↦ γ ^ (p.2 : ℕ) * α p.1
  have hpts_inj : Function.Injective pts := by
    intro p₁ p₂ heq
    have hj1 : (p₁.2 : ℕ) < s := by have := p₁.2.isLt; omega
    have hj2 : (p₂.2 : ℕ) < s := by have := p₂.2.isLt; omega
    have hin := (isAppropriateEvalPoints_iff.mp hα) p₁.1 p₂.1
      ⟨(p₁.2 : ℕ), hj1⟩ ⟨(p₂.2 : ℕ), hj2⟩ heq
    exact Prod.ext hin.1 (Fin.ext (by simpa using congrArg Fin.val hin.2))
  let Q : (ι × Fin (s - ℓ + 1)) → F[X] := fun p ↦ (X - C (pts p)) ^ t p.1
  have hQ_coprime : Pairwise fun p₁ p₂ : ι × Fin (s - ℓ + 1) ↦ IsCoprime (Q p₁) (Q p₂) :=
    fun p₁ p₂ hne ↦ (Polynomial.pairwise_coprime_X_sub_C hpts_inj hne).pow
  have hprod_dvd : (∏ p ∈ (Finset.univ : Finset (ι × Fin (s - ℓ + 1))), Q p) ∣ P :=
    Finset.prod_dvd_of_coprime (fun p₁ _ p₂ _ h ↦ hQ_coprime h)
      fun p _ ↦ hdvd_pt p.1 p.2
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hP0
  have hprod_deg :
      (∏ p ∈ (Finset.univ : Finset (ι × Fin (s - ℓ + 1))), Q p).natDegree =
        (s - ℓ + 1) * ∑ i : ι, t i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun p _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    have hterm : ∀ p : ι × Fin (s - ℓ + 1), (Q p).natDegree = t p.1 := fun p ↦ by
      dsimp only [Q]
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
  rw [hprod_deg] at hdeg_le
  exact hdeg_le.trans hPdeg

/-- For `ℓ ≤ s`, appropriate evaluation points `α : ι → F`, and `γ : F` with `d ↦ γ ^ d`
injective on `Fin k`, the folded Reed–Solomon coordinate kernels form an
`(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong subspace design in `Polynomial.degreeLT F k`. -/
theorem isStrongSubspaceDesign_frsKernelSubspace
    {ι F : Type*} [Field F] [Fintype ι]
    {s k ℓ : ℕ} {γ : F} {α : ι → F}
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesign (frsKernelSubspace s γ α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) := by
  intro W _ hW
  have hmul :
      ((s - ℓ + 1 : ℕ) : ℝ) *
          ∑ i : ι, (Module.finrank F ↥(frsKernelSubspace s γ α k i ⊓ W) : ℝ) ≤
        ((ℓ * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast mul_sum_finrank_inf_frsKernelSubspace_le hγ hα hW hℓ
  have hpos : (0 : ℝ) < ((s - ℓ + 1 : ℕ) : ℝ) := by positivity
  exact (le_div_iff₀' hpos).mpr hmul

/-- Finite-field specialization of `isStrongSubspaceDesign_frsKernelSubspace` for a
multiplicative generator `γ : Fˣ` and `k < Fintype.card F`. -/
theorem isStrongSubspaceDesign_frsKernelSubspace_of_isGenerator
    {ι F : Type*} [Field F] [Fintype F] [Fintype ι]
    {s k ℓ : ℕ} {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) (hk : k < Fintype.card F)
    {α : ι → F} (hα : IsAppropriateEvalPoints s (γ : F) α) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesign (frsKernelSubspace s (γ : F) α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) :=
  isStrongSubspaceDesign_frsKernelSubspace
    (injective_pow_of_zpowers_eq_top hγ hk) hα hℓ

end FoldedRSSubspaceDesign

/-! ### Univariate multiplicity strong subspace design (Guruswami–Kopparty Theorem 17) -/

section MultiplicitySubspaceDesign

/-- **Guruswami–Kopparty Theorem 17 (multiplicative form)**: for `ℓ ≤ s` and an `ℓ`-dimensional
subspace `W ≤ Polynomial.degreeLT F k`, if `α : ι → F` is injective and
`ringChar F = 0 ∨ k ≤ ringChar F`, then
`(s - ℓ + 1) * ∑ i : ι, dim_F (multKernelSubspace s α k i ⊓ W) ≤ ℓ * (k - 1)`. -/
theorem mul_sum_finrank_inf_multKernelSubspace_le
    {ι F : Type*} [Field F] [Fintype ι]
    {s k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    {W : Submodule F (Polynomial.degreeLT F k)}
    {ℓ : ℕ} (hW : Module.finrank F W = ℓ) (hℓ : ℓ ≤ s) :
    (s - ℓ + 1) * ∑ i : ι, Module.finrank F ↥(multKernelSubspace s α k i ⊓ W) ≤
      ℓ * (k - 1) := by
  classical
  have : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT k
  have : Module.Finite F W := inferInstance
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    subst hWbot
    simp
  let u : Module.Basis (Fin ℓ) F W := Module.finBasisOfFinrankEq F W hW
  let uPoly : Fin ℓ → Polynomial.degreeLT F k := fun q ↦ (u q : Polynomial.degreeLT F k)
  have huLI : LinearIndependent F fun q : Fin ℓ ↦ (uPoly q : F[X]) := by
    have hsub : LinearIndependent F fun q : Fin ℓ ↦ uPoly q :=
      u.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact hsub.map' (Submodule.subtype (Polynomial.degreeLT F k)) (Submodule.ker_subtype _)
  let P : F[X] := Polynomial.hasseWronskian fun q ↦ (uPoly q : F[X])
  have hP0 : P ≠ 0 :=
    (Polynomial.linearIndependent_iff_hasseWronskian_ne_zero_of_degreeLT hchar).mp huLI
  have hPdeg : P.natDegree ≤ ℓ * (k - 1) :=
    Polynomial.natDegree_hasseWronskian_le_of_degreeLT uPoly
  let t : ι → ℕ := fun i ↦ Module.finrank F ↥(multKernelSubspace s α k i ⊓ W)
  have hdvd_pt : ∀ i : ι, (X - C (α i)) ^ ((s - ℓ + 1) * t i) ∣ P := by
    intro i
    obtain ⟨v, s₀, A, hs₀card, hvH, hv_lin, hAdet⟩ :=
      exists_det_ne_zero_basis_extending (H := multKernelSubspace s α k i) hW u
    let vPoly : Fin ℓ → Polynomial.degreeLT F k := fun r ↦ (v r : Polynomial.degreeLT F k)
    have hW_eq : Polynomial.hasseWronskian (fun r ↦ (vPoly r : F[X])) = C A.det * P := by
      have hv_eq : (fun r ↦ (vPoly r : F[X])) = fun r ↦ ∑ q, A q r • (uPoly q : F[X]) := by
        ext1 r
        have hv' := congrArg (fun x : W ↦ ((x : Polynomial.degreeLT F k) : F[X])) (hv_lin r)
        simpa [vPoly, uPoly, map_sum, map_smul] using hv'
      rw [hv_eq, Polynomial.hasseWronskian_sum_smul]
    have hdvd_v : (X - C (α i)) ^ ((s - ℓ + 1) * s₀.card) ∣
        Polynomial.hasseWronskian (fun r ↦ (vPoly r : F[X])) := by
      refine Polynomial.pow_X_sub_C_dvd_hasseWronskian ?_
      intro r hr row
      have hmem : ∀ m < s, (Polynomial.hasseDeriv m (vPoly r : F[X])).eval (α i) = 0 :=
        fun m hm ↦ mem_multKernelSubspace.mp (hvH r hr) ⟨m, hm⟩
      have hdiv := pow_X_sub_C_dvd_hasseDeriv hmem (row : ℕ)
      have hpow : s - ℓ + 1 ≤ s - (row : ℕ) := by
        have := Nat.le_pred_of_lt row.isLt
        omega
      exact (pow_dvd_pow (X - C (α i)) hpow).trans hdiv
    rw [hs₀card, hW_eq] at hdvd_v
    exact (IsUnit.dvd_mul_left (isUnit_C.mpr (Ne.isUnit hAdet))).mp hdvd_v
  let Q : ι → F[X] := fun i ↦ (X - C (α i)) ^ ((s - ℓ + 1) * t i)
  have hQ_coprime : Pairwise fun i₁ i₂ : ι ↦ IsCoprime (Q i₁) (Q i₂) :=
    fun i₁ i₂ hne ↦ (Polynomial.pairwise_coprime_X_sub_C hα hne).pow
  have hprod_dvd : (∏ i ∈ (Finset.univ : Finset ι), Q i) ∣ P :=
    Finset.prod_dvd_of_coprime (fun i₁ _ i₂ _ h ↦ hQ_coprime h) fun i _ ↦ hdvd_pt i
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hP0
  have hprod_deg :
      (∏ i ∈ (Finset.univ : Finset ι), Q i).natDegree = (s - ℓ + 1) * ∑ i : ι, t i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    have hterm : ∀ i : ι, (Q i).natDegree = (s - ℓ + 1) * t i := fun i ↦ by
      dsimp only [Q]
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hprod_deg] at hdeg_le
  exact hdeg_le.trans hPdeg

/-- For `ℓ ≤ s`, injective evaluation points `α : ι → F`, and `ringChar F = 0 ∨ k ≤ ringChar F`,
the univariate multiplicity coordinate kernels form an `(ℓ, ℓ * (k - 1) / (s - ℓ + 1))`-strong
subspace design in `Polynomial.degreeLT F k`. -/
theorem isStrongSubspaceDesign_multKernelSubspace
    {ι F : Type*} [Field F] [Fintype ι]
    {s k ℓ : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesign (multKernelSubspace s α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) := by
  intro W _ hW
  have hmul :
      ((s - ℓ + 1 : ℕ) : ℝ) *
          ∑ i : ι, (Module.finrank F ↥(multKernelSubspace s α k i ⊓ W) : ℝ) ≤
        ((ℓ * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast mul_sum_finrank_inf_multKernelSubspace_le hα hchar hW hℓ
  have hpos : (0 : ℝ) < ((s - ℓ + 1 : ℕ) : ℝ) := by positivity
  exact (le_div_iff₀' hpos).mpr hmul

/-- Prime-field `ZMod p` specialization of `isStrongSubspaceDesign_multKernelSubspace` for
`k ≤ p`. -/
theorem isStrongSubspaceDesign_multKernelSubspace_zmod
    {ι : Type*} [Fintype ι] {p s k ℓ : ℕ} [Fact p.Prime]
    {α : ι → ZMod p} (hα : Function.Injective α) (hk : k ≤ p) (hℓ : ℓ ≤ s) :
    IsStrongSubspaceDesign (multKernelSubspace s α k) ℓ
      (((ℓ * (k - 1) : ℕ) : ℝ) / ((s - ℓ + 1 : ℕ) : ℝ)) :=
  isStrongSubspaceDesign_multKernelSubspace hα
    (Or.inr (by simpa [ZMod.ringChar_zmod_n] using hk)) hℓ

end MultiplicitySubspaceDesign

/-! ### Concrete witnesses and boundary sharpness -/

section ConcreteWitnesses

local instance instFactPrimeSevenSubspaceDesign : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance instFactPrimeFiveSubspaceDesign : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity witness: for the `[3, 3, 2]` folded Reed–Solomon code over `ZMod 7` with `s = 2`,
`γ = 3`, `k = 3`, and `α = ![1, 2, 4]`, the evaluation-kernel subspaces form a `(2, 4)`-strong
subspace design in `Polynomial.degreeLT (ZMod 7) 3`. -/
theorem isStrongSubspaceDesign_frsKernelSubspace_zmod_seven :
    IsStrongSubspaceDesign (frsKernelSubspace 2 (3 : ZMod 7) ![1, 2, 4] 3) 2 4 := by
  let γ : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 (by decide)
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    have hpow : u ∈ ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ) := by
      have h6 : (Finset.univ : Finset (ZMod 7)ˣ).card = 6 := by decide
      have hcard : ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ).card = 6 := by
        decide
      have hsub := Finset.eq_univ_of_card _ (hcard.trans h6.symm)
      exact hsub ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
    rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers γ
    · exact pow_mem (Subgroup.mem_zpowers γ) 2
    · exact pow_mem (Subgroup.mem_zpowers γ) 3
    · exact pow_mem (Subgroup.mem_zpowers γ) 4
    · exact pow_mem (Subgroup.mem_zpowers γ) 5
  have h := isStrongSubspaceDesign_frsKernelSubspace_of_isGenerator
    (s := 2) (k := 3) (ℓ := 2) hγ (by simp) isAppropriateEvalPoints_zmod_seven (by omega)
  have hγval : (γ : ZMod 7) = 3 := rfl
  rw [hγval] at h
  simpa using h

/-- Non-vacuity witness: for the `[3, 3, 2]` multiplicity code over `ZMod 5` with `s = 2`,
`k = 3`, and `α = ![0, 1, 2]`, the evaluation-kernel subspaces form a `(2, 4)`-strong subspace
design in `Polynomial.degreeLT (ZMod 5) 3`. -/
theorem isStrongSubspaceDesign_multKernelSubspace_zmod_five :
    IsStrongSubspaceDesign (multKernelSubspace 2 (![0, 1, 2] : Fin 3 → ZMod 5) 3) 2 4 := by
  have hα : Function.Injective (![0, 1, 2] : Fin 3 → ZMod 5) := by
    intro i j h
    revert h
    fin_cases i <;> fin_cases j <;> decide
  have h := isStrongSubspaceDesign_multKernelSubspace_zmod
    (s := 2) (k := 3) (ℓ := 2) hα (by omega) (by omega)
  simpa using h

/-- Boundary sharpness at `ℓ = 3 > 2 = s`: over `ZMod 7`, taking `W = ⊤ ≤ degreeLT (ZMod 7) 3`
gives `∑ i, dim (H_i ⊓ W) = 3`, whereas `frsKernelSubspace 2 3 ![1, 2, 4] 3` satisfies
`IsStrongSubspaceDesign ... 3 3` and fails for any `A < 3` (even though `s - ℓ + 1 = 0`). -/
theorem not_isStrongSubspaceDesign_frsKernelSubspace_zmod_seven_three {A : ℝ} (hA : A < 3) :
    ¬ IsStrongSubspaceDesign (frsKernelSubspace 2 (3 : ZMod 7) ![1, 2, 4] 3) 3 A := by
  intro h
  have : Module.Finite (ZMod 7) (Polynomial.degreeLT (ZMod 7) 3) := finite_degreeLT 3
  let H := frsKernelSubspace 2 (3 : ZMod 7) ![1, 2, 4] 3
  have hWtop : Module.finrank (ZMod 7) (⊤ : Submodule (ZMod 7) (Polynomial.degreeLT (ZMod 7) 3)) =
      3 := by
    rw [finrank_top, (Polynomial.degreeLTEquiv (ZMod 7) 3).finrank_eq, Module.finrank_fin_fun]
  have hbound := h ⊤ inferInstance hWtop
  have h1 : ∀ i : Fin 3, 1 ≤ Module.finrank (ZMod 7) ↥(H i ⊓ ⊤) := by
    intro i
    let α : Fin 3 → ZMod 7 := ![1, 2, 4]
    let q : (ZMod 7)[X] := (X - C (α i)) * (X - C (3 * α i))
    have hqdeg : q ∈ Polynomial.degreeLT (ZMod 7) 3 := by
      rw [Polynomial.mem_degreeLT]
      have hdeg : q.degree ≤ 2 :=
        (Polynomial.degree_mul_le (X - C (α i)) (X - C (3 * α i))).trans
          (add_le_add (Polynomial.degree_X_sub_C_le _) (Polynomial.degree_X_sub_C_le _))
      exact hdeg.trans_lt (by decide)
    have hq0 : q ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hqmem : (⟨q, hqdeg⟩ : Polynomial.degreeLT (ZMod 7) 3) ∈ H i := by
      rw [mem_frsKernelSubspace]
      intro j
      fin_cases j <;> simp [q, α]
    have hne : (⟨q, hqdeg⟩ : Polynomial.degreeLT (ZMod 7) 3) ∈ H i ⊓ ⊤ := ⟨hqmem, trivial⟩
    have hnonzero : (⟨⟨q, hqdeg⟩, hne⟩ : ↥(H i ⊓ ⊤)) ≠ 0 := by
      intro hz
      exact hq0 (congrArg (fun x : ↥(H i ⊓ ⊤) ↦ (x.val : (ZMod 7)[X])) hz)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨⟨q, hqdeg⟩, hne⟩, hnonzero⟩
  have hsum3 : (3 : ℝ) ≤ ∑ i : Fin 3, (Module.finrank (ZMod 7) ↥(H i ⊓ ⊤) : ℝ) := by
    calc
      (3 : ℝ) = ∑ _i : Fin 3, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin 3, (Module.finrank (ZMod 7) ↥(H i ⊓ ⊤) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by exact_mod_cast h1 i
  linarith

end ConcreteWitnesses

end InformationTheory
