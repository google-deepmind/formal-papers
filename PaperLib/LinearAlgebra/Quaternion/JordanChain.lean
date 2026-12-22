module

public import PaperLib.LinearAlgebra.Quaternion.BrennerSchur
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

import PaperLib.LinearAlgebra.Quaternion.QuaternionicMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Conjugate-Linear Halmos Jordan-Chain Decomposition

This module constructs the $\Psi$-equivariant Jordan-chain decomposition on invariant complex
subspaces of $\mathbb{C}^{n \sqcup n} \cong \mathbb{H}^n$ under the conjugate-linear
quaternionic structure map $\Psi(w) = \Phi_n(\Phi_n^{-1}(w)\,\mathbf{j})$, providing the core
algebraic engine for Wiegmann's quaternionic Jordan normal form in
`PaperLib.LinearAlgebra.Quaternion.JordanForm`.

## Main declarations

* `Matrix.quatVecJ`, `Matrix.quatVecJ_apply`, `Matrix.quatToComplex_comm_quatVecJ`,
  `Matrix.vecToComplex_mul_quat`: conjugate-linear involution $\Psi$, commutation with complex
  adjoints, and right quaternion scalar decomposition.
* `Matrix.QuatJordanDecomp`: structure bundling a $\Psi$-doubled Jordan-chain basis of an invariant
  subspace $Z \le \mathbb{C}^{n \sqcup n}$.
* `Matrix.exists_quatJordanDecomp_invariant`: strong-induction construction of a
  `Matrix.QuatJordanDecomp` for any $(f, \Psi)$-invariant complex subspace $Z$.

## References

* Cailing Yao, Bingzhe Hou, Xiaoqi Feng, *Some invariants of $U(1,1;\mathbb{H})$ and
  diagonalization*, arXiv:2306.12052 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Matrix

section QuatJordanChain

open _root_.Module Submodule

private theorem j_mul_coeComplex (z : ℂ) :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex z =
      Quaternion.ofComplex (star z) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
  ext <;> simp

/-- Conjugate-linear involution `Ψ(w) = Φ_n(Φ_n⁻¹(w) · j)` on `Fin n ⊕ Fin n → ℂ`. -/
noncomputable def quatVecJ (n : ℕ) : (Fin n ⊕ Fin n → ℂ) →ₗ⋆[ℂ] (Fin n ⊕ Fin n → ℂ) where
  toFun w := Quaternion.vecToComplex (Fin n)
    (fun r ↦ (Quaternion.vecToComplex (Fin n)).symm w r * ⟨0, 0, 1, 0⟩)
  map_add' w₁ w₂ := by
    have h1 : (fun r ↦ (Quaternion.vecToComplex (Fin n)).symm (w₁ + w₂) r * ⟨0, 0, 1, 0⟩) =
        (fun r ↦ (Quaternion.vecToComplex (Fin n)).symm w₁ r * ⟨0, 0, 1, 0⟩) +
        (fun r ↦ (Quaternion.vecToComplex (Fin n)).symm w₂ r * ⟨0, 0, 1, 0⟩) := by
      ext r <;> simp [add_mul]
    rw [h1, map_add]
  map_smul' z w := by
    have h1 : (Quaternion.vecToComplex (Fin n)).symm (z • w) =
        fun r ↦ (Quaternion.vecToComplex (Fin n)).symm w r * Quaternion.ofComplex z := by
      apply (Quaternion.vecToComplex (Fin n)).injective
      rw [LinearEquiv.apply_symm_apply, Quaternion.vecToComplex_mul_ofComplex,
        LinearEquiv.apply_symm_apply]
    have hj : ∀ q : ℍ[ℝ], (q * Quaternion.ofComplex z) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) =
        (q * (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) * Quaternion.ofComplex (star z) := fun q ↦ by
      have hcomm : Quaternion.ofComplex z * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) =
          (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex (star z) := by
        ext <;> simp
      rw [mul_assoc, hcomm, ← mul_assoc]
    have hfun : (fun r ↦ (Quaternion.vecToComplex (Fin n)).symm (z • w) r * ⟨0, 0, 1, 0⟩) =
        fun r ↦ ((Quaternion.vecToComplex (Fin n)).symm w r * ⟨0, 0, 1, 0⟩) *
          Quaternion.ofComplex (star z) := funext fun r ↦ by
      rw [congrFun h1 r, hj]
    rw [hfun, Quaternion.vecToComplex_mul_ofComplex]
    rfl

/-- Applying `quatVecJ n` to `vecToComplex (Fin n) x` multiplies entries on the right by `j`. -/
theorem quatVecJ_apply (n : ℕ) (x : Fin n → ℍ[ℝ]) :
    quatVecJ n (Quaternion.vecToComplex (Fin n) x) =
      Quaternion.vecToComplex (Fin n) (fun r ↦ x r * ⟨0, 0, 1, 0⟩) := by
  change Quaternion.vecToComplex (Fin n)
    (fun r ↦ (Quaternion.vecToComplex (Fin n)).symm (Quaternion.vecToComplex (Fin n) x) r *
      ⟨0, 0, 1, 0⟩) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem quatVecJ_isQuaternionicMap (n : ℕ) :
    PaperLib.LinearMap.IsQuaternionicMap (quatVecJ n) := by
  intro w
  let x := (Quaternion.vecToComplex (Fin n)).symm w
  have hw : w = Quaternion.vecToComplex (Fin n) x :=
    ((Quaternion.vecToComplex (Fin n)).apply_symm_apply w).symm
  have hj2 : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -1 := by ext <;> simp
  rw [hw, quatVecJ_apply, quatVecJ_apply]
  have hneg : (fun r ↦ (x r * ⟨0, 0, 1, 0⟩) * ⟨0, 0, 1, 0⟩) = -x := funext fun r ↦ by
    rw [mul_assoc, hj2, mul_neg_one]; rfl
  rw [hneg, map_neg]

/-- The complex adjoint linear endomorphism of `A` commutes with `quatVecJ`. -/
theorem quatToComplex_comm_quatVecJ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (w : Fin n ⊕ Fin n → ℂ) :
    Matrix.toLin' A.quatToComplex (quatVecJ n w) =
      quatVecJ n (Matrix.toLin' A.quatToComplex w) := by
  let x := (Quaternion.vecToComplex (Fin n)).symm w
  have hw : w = Quaternion.vecToComplex (Fin n) x :=
    ((Quaternion.vecToComplex (Fin n)).apply_symm_apply w).symm
  rw [hw, quatVecJ_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    ← vecToComplex_mulVec, ← vecToComplex_mulVec, quatVecJ_apply,
    mulVec_mul_right_quat A x ⟨0, 0, 1, 0⟩]

/-- Complex coordinate decomposition of right scalar multiplication by `q : ℍ[ℝ]`. -/
theorem vecToComplex_mul_quat {n : ℕ} (x : Fin n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    Quaternion.vecToComplex (Fin n) (fun r ↦ x r * q) =
      Quaternion.cFst q • Quaternion.vecToComplex (Fin n) x +
        star (Quaternion.cSnd q) • quatVecJ n (Quaternion.vecToComplex (Fin n) x) := by
  have hmul : (fun r ↦ x r * q) =
      (fun r ↦ x r * Quaternion.ofComplex (Quaternion.cFst q)) +
        (fun r ↦ (x r * ⟨0, 0, 1, 0⟩) * Quaternion.ofComplex (star (Quaternion.cSnd q))) := by
    funext r
    have hq : q = Quaternion.ofComplex (Quaternion.cFst q) +
        (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex (star (Quaternion.cSnd q)) := by
      ext <;> simp
    conv_lhs => rw [hq, mul_add, ← mul_assoc]
    rfl
  rw [hmul, map_add, Quaternion.vecToComplex_mul_ofComplex, Quaternion.vecToComplex_mul_ofComplex,
    quatVecJ_apply]

/-- A finite collection of upper-triangular Jordan chains over `ℂ` inside `Z ≤ Fin n ⊕ Fin n → ℂ`
whose `Ψ`-doubled family `(w_{b, p}, Ψ w_{b, p})` forms a `ℂ`-basis of `Z`. -/
structure QuatJordanDecomp {n : ℕ} (f : Module.End ℂ (Fin n ⊕ Fin n → ℂ))
    (Z : Submodule ℂ (Fin n ⊕ Fin n → ℂ)) (ι : Type) where
  /-- Size of Jordan block `b`. -/
  len : ι → ℕ
  /-- Upper-half-plane eigenvalue of Jordan block `b`. -/
  eig : ι → ℂ
  /-- Jordan chain basis vectors for block `b`. -/
  vec : ∀ b : ι, Fin (len b) → (Fin n ⊕ Fin n → ℂ)
  /-- Every Jordan block has positive size. -/
  len_pos : ∀ b : ι, 0 < len b
  /-- Every eigenvalue lies in the closed upper half-plane. -/
  im_nonneg : ∀ b : ι, 0 ≤ (eig b).im
  /-- Every chain vector lies in `Z`. -/
  mem_Z : ∀ b : ι, ∀ p : Fin (len b), vec b p ∈ Z
  /-- Upper-triangular Jordan-chain action of `f`. -/
  apply_vec : ∀ b : ι, ∀ p : Fin (len b),
    f (vec b p) = eig b • vec b p +
      if hp : 0 < p.val then vec b ⟨p.val - 1, by omega⟩ else 0
  /-- The `Ψ`-doubled Jordan-chain family is `ℂ`-linearly independent. -/
  linearIndependent :
    LinearIndependent ℂ (fun p : (Σ b : ι, Fin (len b)) ⊕ (Σ b : ι, Fin (len b)) ↦
      Sum.elim (fun x ↦ vec x.1 x.2) (fun x ↦ quatVecJ n (vec x.1 x.2)) p)
  /-- The `Ψ`-doubled Jordan-chain family spans `Z`. -/
  span_eq :
    Submodule.span ℂ (Set.range (fun p : (Σ b : ι, Fin (len b)) ⊕ (Σ b : ι, Fin (len b)) ↦
      Sum.elim (fun x ↦ vec x.1 x.2) (fun x ↦ quatVecJ n (vec x.1 x.2)) p)) = Z

private theorem exists_quatJordanDecomp_pair_of_ne {n : ℕ}
    (f : Module.End ℂ (Fin n ⊕ Fin n → ℂ))
    {Z₁ Z₂ : Submodule ℂ (Fin n ⊕ Fin n → ℂ)} (hdisj : Disjoint Z₁ Z₂)
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (d₁ : QuatJordanDecomp f Z₁ ι₁) (d₂ : QuatJordanDecomp f Z₂ ι₂) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (QuatJordanDecomp f (Z₁ ⊔ Z₂) ι) := by
  classical
  let len : ι₁ ⊕ ι₂ → ℕ := Sum.elim d₁.len d₂.len
  let eig : ι₁ ⊕ ι₂ → ℂ := Sum.elim d₁.eig d₂.eig
  let vec : ∀ b : ι₁ ⊕ ι₂, Fin (len b) → (Fin n ⊕ Fin n → ℂ) := fun b ↦
    match b with
    | Sum.inl b₁ => d₁.vec b₁
    | Sum.inr b₂ => d₂.vec b₂
  have hmem : ∀ b : ι₁ ⊕ ι₂, ∀ p : Fin (len b), vec b p ∈ Z₁ ⊔ Z₂ := by
    rintro (b₁ | b₂) p
    · exact (le_sup_left : Z₁ ≤ Z₁ ⊔ Z₂) (d₁.mem_Z b₁ p)
    · exact (le_sup_right : Z₂ ≤ Z₁ ⊔ Z₂) (d₂.mem_Z b₂ p)
  have happ : ∀ b : ι₁ ⊕ ι₂, ∀ p : Fin (len b),
      f (vec b p) = eig b • vec b p +
        if hp : 0 < p.val then vec b ⟨p.val - 1, by omega⟩ else 0 := by
    rintro (b₁ | b₂) p
    · exact d₁.apply_vec b₁ p
    · exact d₂.apply_vec b₂ p
  let A₁ := Sigma (fun b : ι₁ ↦ Fin (d₁.len b)) ⊕ Sigma (fun b : ι₁ ↦ Fin (d₁.len b))
  let A₂ := Sigma (fun b : ι₂ ↦ Fin (d₂.len b)) ⊕ Sigma (fun b : ι₂ ↦ Fin (d₂.len b))
  let B := Sigma (fun b : ι₁ ⊕ ι₂ ↦ Fin (len b)) ⊕ Sigma (fun b : ι₁ ⊕ ι₂ ↦ Fin (len b))
  let F₁ : A₁ → (Fin n ⊕ Fin n → ℂ) :=
    Sum.elim (fun x ↦ d₁.vec x.1 x.2) (fun x ↦ quatVecJ n (d₁.vec x.1 x.2))
  let F₂ : A₂ → (Fin n ⊕ Fin n → ℂ) :=
    Sum.elim (fun x ↦ d₂.vec x.1 x.2) (fun x ↦ quatVecJ n (d₂.vec x.1 x.2))
  let F : B → (Fin n ⊕ Fin n → ℂ) :=
    Sum.elim (fun x ↦ vec x.1 x.2) (fun x ↦ quatVecJ n (vec x.1 x.2))
  let eSig : Equiv (Sigma (fun b : ι₁ ⊕ ι₂ ↦ Fin (len b)))
      (Sum (Sigma (fun b₁ : ι₁ ↦ Fin (d₁.len b₁)))
        (Sigma (fun b₂ : ι₂ ↦ Fin (d₂.len b₂)))) :=
    { toFun := fun ⟨b, p⟩ ↦ match b with
        | Sum.inl b₁ => Sum.inl ⟨b₁, p⟩
        | Sum.inr b₂ => Sum.inr ⟨b₂, p⟩
      invFun := Sum.elim (fun x ↦ ⟨Sum.inl x.1, x.2⟩) (fun x ↦ ⟨Sum.inr x.1, x.2⟩)
      left_inv := fun ⟨b, p⟩ ↦ by rcases b with b₁ | b₂ <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨b₁, p⟩ | ⟨b₂, p⟩ <;> rfl }
  let eB : B ≃ A₁ ⊕ A₂ :=
    (Equiv.sumCongr eSig eSig).trans (Equiv.sumSumSumComm _ _ _ _)
  have hF : F = Sum.elim F₁ F₂ ∘ eB := by
    funext x
    rcases x with ⟨b₁ | b₂, p⟩ | ⟨b₁ | b₂, p⟩ <;> rfl
  have hli : LinearIndependent ℂ F := by
    rw [hF, linearIndependent_equiv]
    refine d₁.linearIndependent.sum_type d₂.linearIndependent ?_
    rwa [d₁.span_eq, d₂.span_eq]
  have hsp : Submodule.span ℂ (Set.range F) = Z₁ ⊔ Z₂ := by
    rw [hF, EquivLike.range_comp, Set.Sum.elim_range, Submodule.span_union, d₁.span_eq,
      d₂.span_eq]
  refine ⟨ι₁ ⊕ ι₂, inferInstance, ⟨⟨len, eig, vec, ?_, ?_, hmem, happ, hli, hsp⟩⟩⟩
  · rintro (b₁ | b₂); exacts [d₁.len_pos b₁, d₂.len_pos b₂]
  · rintro (b₁ | b₂); exacts [d₁.im_nonneg b₁, d₂.im_nonneg b₂]

private theorem exists_quatJordanDecomp_of_imag_ne_zero {n : ℕ}
    (f : Module.End ℂ (Fin n ⊕ Fin n → ℂ))
    {E₁ E₂ : Submodule ℂ (Fin n ⊕ Fin n → ℂ)}
    (hE₁_inv : ∀ w ∈ E₁, f w ∈ E₁)
    (hE₂ : E₂ = E₁.map (quatVecJ n))
    (hdisj : Disjoint E₁ E₂)
    {μ : ℂ} (hμ : 0 ≤ μ.im)
    (hnil : IsNilpotent ((f - algebraMap ℂ _ μ).restrict fun _ hw ↦
      E₁.sub_mem (hE₁_inv _ hw) (E₁.smul_mem _ hw))) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (QuatJordanDecomp f (E₁ ⊔ E₂) ι) := by
  classical
  have hN_inv : ∀ w ∈ E₁, (f - algebraMap ℂ _ μ) w ∈ E₁ := fun w hw ↦
    E₁.sub_mem (hE₁_inv w hw) (E₁.smul_mem _ hw)
  obtain ⟨ι, hι_fin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hnil
  let N := (f - algebraMap ℂ _ μ).restrict hN_inv
  let len : ι → ℕ := c.len
  let eig : ι → ℂ := fun _ ↦ μ
  let vec : ∀ b : ι, Fin (len b) → (Fin n ⊕ Fin n → ℂ) :=
    fun b p ↦ (c.basis ⟨b, Fin.rev p⟩ : Fin n ⊕ Fin n → ℂ)
  have hmem : ∀ b : ι, ∀ p : Fin (len b), vec b p ∈ E₁ ⊔ E₂ :=
    fun b p ↦ (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (c.basis ⟨b, Fin.rev p⟩).property
  have happ : ∀ b : ι, ∀ p : Fin (len b),
      f (vec b p) = eig b • vec b p +
        if hp : 0 < p.val then vec b ⟨p.val - 1, by omega⟩ else 0 := by
    intro b p
    let x : E₁ := c.basis ⟨b, Fin.rev p⟩
    have hx_sub : (N x : Fin n ⊕ Fin n → ℂ) = f (x : Fin n ⊕ Fin n → ℂ) - μ • x := by
      change (f - algebraMap ℂ _ μ) (x : Fin n ⊕ Fin n → ℂ) = _
      simp [Module.algebraMap_end_apply]
    have hx_eq : f (vec b p) = μ • vec b p + (N x : Fin n ⊕ Fin n → ℂ) := by
      change f (x : Fin n ⊕ Fin n → ℂ) = μ • (x : Fin n ⊕ Fin n → ℂ) + _
      rw [hx_sub, add_sub_cancel]
    rw [hx_eq]
    congr 1
    have hc := c.apply_basis b (Fin.rev p)
    change N x = _ at hc
    rw [hc]
    have hlen_eq : len b = c.len b := rfl
    have hlt_p : p.val < len b := p.isLt
    have hrev : (Fin.rev p : ℕ) = c.len b - (p.val + 1) := Fin.val_rev p
    split_ifs with hlt hp
    · change (c.basis ⟨b, ⟨(Fin.rev p : ℕ) + 1, hlt⟩⟩ : Fin n ⊕ Fin n → ℂ) =
        (c.basis ⟨b, Fin.rev ⟨p.val - 1, by omega⟩⟩ : Fin n ⊕ Fin n → ℂ)
      have hidx : (⟨(Fin.rev p : ℕ) + 1, hlt⟩ : Fin (c.len b)) =
          Fin.rev ⟨p.val - 1, by omega⟩ := by
        apply Fin.ext
        have hp_rev : ((Fin.rev ⟨p.val - 1, by omega⟩ : Fin (c.len b)) : ℕ) =
            c.len b - ((p.val - 1) + 1) := Fin.val_rev _
        change (Fin.rev p : ℕ) + 1 = ((Fin.rev ⟨p.val - 1, by omega⟩ : Fin (c.len b)) : ℕ)
        rw [hp_rev, hrev]
        omega
      rw [hidx]
    · omega
    · omega
    · rfl
  let F₁ : (Σ b : ι, Fin (len b)) → (Fin n ⊕ Fin n → ℂ) := fun x ↦ vec x.1 x.2
  let F₂ : (Σ b : ι, Fin (len b)) → (Fin n ⊕ Fin n → ℂ) := fun x ↦ quatVecJ n (vec x.1 x.2)
  have hb₁_li : LinearIndependent ℂ F₁ := by
    let eR : (Σ b : ι, Fin (len b)) ≃ (Σ b : ι, Fin (c.len b)) :=
      Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm
    have hF₁ : F₁ = (fun x ↦ (c.basis x : Fin n ⊕ Fin n → ℂ)) ∘ eR := by
      funext ⟨b, p⟩; rfl
    rw [hF₁, linearIndependent_equiv]
    exact c.basis.linearIndependent.map' E₁.subtype (Submodule.ker_subtype E₁)
  have hb₁_sp : Submodule.span ℂ (Set.range F₁) = E₁ := by
    let eR : (Σ b : ι, Fin (len b)) ≃ (Σ b : ι, Fin (c.len b)) :=
      Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm
    have hF₁ : F₁ = (fun x ↦ (c.basis x : Fin n ⊕ Fin n → ℂ)) ∘ eR := by
      funext ⟨b, p⟩; rfl
    rw [hF₁, EquivLike.range_comp]
    have hrg : Set.range (fun x : Σ b : ι, Fin (c.len b) ↦ (c.basis x : Fin n ⊕ Fin n → ℂ)) =
        E₁.subtype '' Set.range c.basis := Set.range_comp E₁.subtype c.basis
    rw [hrg, ← Submodule.map_span, c.basis.span_eq, Submodule.map_subtype_top]
  let eJ := (quatVecJ_isQuaternionicMap n).toLinearEquiv
  have hF₂ : F₂ = eJ ∘ F₁ := by funext x; rfl
  have hb₂_li : LinearIndependent ℂ F₂ := by
    rw [hF₂, Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (quatVecJ n) (∑ x, star (g x) • F₁ x) = 0 := by
      have hsum_eq : (∑ x, g x • (quatVecJ n) (F₁ x)) =
          quatVecJ n (∑ x, star (g x) • F₁ x) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smulₛₗ, starRingEnd_apply, star_star]
      rw [← hsum_eq]
      exact hg
    have hsum0 : ∑ x, star (g x) • F₁ x = 0 :=
      (quatVecJ_isQuaternionicMap n).injective (by simpa using h0)
    have hcoeff := (Fintype.linearIndependent_iff.mp hb₁_li) _ hsum0
    intro x; simpa using congrArg star (hcoeff x)
  have hb₂_sp : Submodule.span ℂ (Set.range F₂) = E₂ := by
    rw [hE₂]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
      exact ⟨F₁ x, hb₁_sp ▸ Submodule.subset_span ⟨x, rfl⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hy' : y ∈ Submodule.span ℂ (Set.range F₁) := hb₁_sp ▸ hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c₀, rfl⟩ := hy'
      have hmap : quatVecJ n (∑ x, c₀ x • F₁ x) = ∑ x, star (c₀ x) • F₂ x := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smulₛₗ, starRingEnd_apply]
      rw [hmap]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have hli : LinearIndependent ℂ (Sum.elim F₁ F₂) := by
    refine hb₁_li.sum_type hb₂_li ?_; rwa [hb₁_sp, hb₂_sp]
  have hsp : Submodule.span ℂ (Set.range (Sum.elim F₁ F₂)) = E₁ ⊔ E₂ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hb₁_sp, hb₂_sp]
  exact ⟨ι, inferInstance, ⟨⟨len, eig, vec, c.len_pos, fun _ ↦ hμ, hmem, happ, hli, hsp⟩⟩⟩

private theorem linearIndependent_quatDual_pow {n m : ℕ}
    {N : Module.End ℂ (Fin n ⊕ Fin n → ℂ)} (φ : Module.Dual ℂ (Fin n ⊕ Fin n → ℂ))
    {v : Fin n ⊕ Fin n → ℂ} (hv : (N ^ m) v = 0)
    (hφ1 : φ ((N ^ (m - 1)) v) ≠ 0) (hφ2 : φ (quatVecJ n ((N ^ (m - 1)) v)) = 0)
    (hNJ : ∀ w, N (quatVecJ n w) = quatVecJ n (N w)) :
    LinearIndependent ℂ
      (Sum.elim
        (fun i : Fin m ↦ Sum.elim (fun j : Fin m ↦ φ ((N ^ j.val) ((N ^ i.val) v)))
          (fun j : Fin m ↦ star (φ (quatVecJ n ((N ^ j.val) ((N ^ i.val) v))))))
        (fun i : Fin m ↦ Sum.elim (fun j : Fin m ↦ φ ((N ^ j.val) ((N ^ i.val) (quatVecJ n v))))
          (fun j : Fin m ↦ star (φ (quatVecJ n ((N ^ j.val) ((N ^ i.val) (quatVecJ n v)))))))) := by
  have hpowJ : ∀ k w, (N ^ k) (quatVecJ n w) = quatVecJ n ((N ^ k) w) := by
    intro k w; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hNJ]
      rfl
  have hpow_ge : ∀ k, m ≤ k → (N ^ k) v = 0 := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, mul_apply_eq_comp, hv, map_zero]
  have hJ2 : ∀ w, quatVecJ n (quatVecJ n w) = -w := (quatVecJ_isQuaternionicMap n).apply_apply
  rw [Fintype.linearIndependent_iff]
  intro a ha
  suffices h : ∀ k : ℕ, ∀ i : Fin m, i.val = k → a (Sum.inl i) = 0 ∧ a (Sum.inr i) = 0 from
    fun x ↦ match x with
    | Sum.inl i => (h i.val i rfl).1
    | Sum.inr i => (h i.val i rfl).2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi; subst hi
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    let j0 : Fin m := ⟨m - 1 - i.val, by omega⟩
    have hj0_val : j0.val = m - 1 - i.val := rfl
    have hsum1 := congrFun ha (Sum.inl j0)
    have hsum2 := congrFun ha (Sum.inr j0)
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Sum.elim_inl, Sum.elim_inr] at hsum1 hsum2
    have hvan1 : ∀ i' : Fin m, i' ≠ i →
        a (Sum.inl i') * φ ((N ^ j0.val) ((N ^ i'.val) v)) = 0 := by
      intro i' hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with hlt | hgt
      · rw [(ih i'.val hlt i' rfl).1, zero_mul]
      · have hle : m ≤ j0.val + i'.val := by omega
        rw [← mul_apply_eq_comp, ← pow_add, hpow_ge _ hle, map_zero, mul_zero]
    have hvan2 : ∀ i' : Fin m, i' ≠ i →
        a (Sum.inr i') * φ ((N ^ j0.val) ((N ^ i'.val) (quatVecJ n v))) = 0 := by
      intro i' hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with hlt | hgt
      · rw [(ih i'.val hlt i' rfl).2, zero_mul]
      · have hle : m ≤ j0.val + i'.val := by omega
        rw [← mul_apply_eq_comp, ← pow_add, hpowJ, hpow_ge _ hle,
          map_zero, map_zero, mul_zero]
    have hvan3 : ∀ i' : Fin m, i' ≠ i →
        a (Sum.inl i') * star (φ (quatVecJ n ((N ^ j0.val) ((N ^ i'.val) v)))) = 0 := by
      intro i' hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with hlt | hgt
      · rw [(ih i'.val hlt i' rfl).1, zero_mul]
      · have hle : m ≤ j0.val + i'.val := by omega
        rw [← mul_apply_eq_comp, ← pow_add, hpow_ge _ hle,
          map_zero, map_zero, star_zero, mul_zero]
    have hvan4 : ∀ i' : Fin m, i' ≠ i →
        a (Sum.inr i') * star (φ (quatVecJ n ((N ^ j0.val) ((N ^ i'.val) (quatVecJ n v))))) =
            0 := by
      intro i' hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with hlt | hgt
      · rw [(ih i'.val hlt i' rfl).2, zero_mul]
      · have hle : m ≤ j0.val + i'.val := by omega
        rw [← mul_apply_eq_comp, ← pow_add, hpowJ, hpow_ge _ hle,
          map_zero, map_zero, map_zero, star_zero, mul_zero]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ hvan1 i' hi') (by simp),
      Finset.sum_eq_single i (fun i' _ hi' ↦ hvan2 i' hi') (by simp)] at hsum1
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ hvan3 i' hi') (by simp),
      Finset.sum_eq_single i (fun i' _ hi' ↦ hvan4 i' hi') (by simp)] at hsum2
    have hexp : j0.val + i.val = m - 1 := by simp only [j0]; omega
    have h1eq : (N ^ j0.val) ((N ^ i.val) v) = (N ^ (m - 1)) v := by
      rw [← mul_apply_eq_comp, ← pow_add, hexp]
    have h2eq : (N ^ j0.val) ((N ^ i.val) (quatVecJ n v)) = quatVecJ n ((N ^ (m - 1)) v) := by
      rw [← mul_apply_eq_comp, ← pow_add, hexp, hpowJ]
    rw [h1eq, h2eq, hφ2, mul_zero, add_zero] at hsum1
    rw [h1eq, h2eq, hJ2, map_neg] at hsum2
    rw [star_neg, mul_neg, hφ2, star_zero, mul_zero, zero_add] at hsum2
    exact ⟨(mul_eq_zero.mp hsum1).resolve_right hφ1,
      (mul_eq_zero.mp (neg_eq_zero.mp hsum2)).resolve_right (star_ne_zero.mpr hφ1)⟩

private theorem restrict_pow_val {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : Module.End ℂ V) (Y : Submodule ℂ V) (hY : ∀ x ∈ Y, g x ∈ Y) (k : ℕ)
    (x : V) (hx : x ∈ Y) :
    ((g.restrict hY ^ k) ⟨x, hx⟩ : V) = (g ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    have h1 : (g.restrict hY ((g.restrict hY ^ k) ⟨x, hx⟩) : V) =
        g ((g.restrict hY ^ k) ⟨x, hx⟩ : V) := rfl
    rw [h1, ih]

private theorem exists_quatJordanDecomp_nilpotent {n : ℕ}
    (f : Module.End ℂ (Fin n ⊕ Fin n → ℂ))
    (hfJ : ∀ w, f (quatVecJ n w) = quatVecJ n (f w))
    (μ : ℝ) (E : Submodule ℂ (Fin n ⊕ Fin n → ℂ))
    (hE_inv : ∀ w ∈ E, f w ∈ E)
    (hE_J : ∀ w ∈ E, quatVecJ n w ∈ E)
    (hnil : IsNilpotent ((f - algebraMap ℂ _ (μ : ℂ)).restrict fun _ hw ↦
      E.sub_mem (hE_inv _ hw) (E.smul_mem _ hw))) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (QuatJordanDecomp f E ι) := by
  classical
  let N : Module.End ℂ (Fin n ⊕ Fin n → ℂ) := f - algebraMap ℂ _ (μ : ℂ)
  have hNJ : ∀ w, N (quatVecJ n w) = quatVecJ n (N w) := fun w ↦ by
    simp only [N, LinearMap.sub_apply, Module.algebraMap_end_apply, hfJ, map_sub,
      map_smulₛₗ, starRingEnd_apply]
    simp
  have hN_powJ : ∀ k w, (N ^ k) (quatVecJ n w) = quatVecJ n ((N ^ k) w) := fun k w ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hNJ]
      rfl
  have hN_inv : ∀ Y : Submodule ℂ (Fin n ⊕ Fin n → ℂ),
      (∀ w ∈ Y, f w ∈ Y) → ∀ w ∈ Y, N w ∈ Y := fun Y hY w hw ↦ by
    simp only [N, LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact Y.sub_mem (hY w hw) (Y.smul_mem _ hw)
  have hE_Nnil : ∃ k, ∀ w ∈ E, (N ^ k) w = 0 := by
    obtain ⟨k, hk⟩ := hnil
    refine ⟨k, fun w hw ↦ ?_⟩
    have h0 := congrArg Subtype.val (LinearMap.congr_fun hk ⟨w, hw⟩)
    rwa [restrict_pow_val _ E (hN_inv E hE_inv) k w hw] at h0
  suffices hmain : ∀ d : ℕ, ∀ Y : Submodule ℂ (Fin n ⊕ Fin n → ℂ),
      Module.finrank ℂ Y = d →
      (∀ w ∈ Y, f w ∈ Y) → (∀ w ∈ Y, quatVecJ n w ∈ Y) →
      (∃ k, ∀ w ∈ Y, (N ^ k) w = 0) →
      ∃ (ι : Type) (_ : Finite ι), Nonempty (QuatJordanDecomp f Y ι) from
    hmain (Module.finrank ℂ E) E rfl hE_inv hE_J hE_Nnil
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Y hYd hYf hYJ hYnil
    have hex : ∃ k : ℕ, ∀ w ∈ Y, (N ^ k) w = 0 := hYnil
    let m : ℕ := Nat.find hex
    have hm_spec : ∀ w ∈ Y, (N ^ m) w = 0 := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hYbot : Y = ⊥ := by
        rw [eq_bot_iff]
        intro w hw; simpa [hm0] using hm_spec w hw
      refine ⟨Empty, inferInstance, ⟨⟨Empty.elim, Empty.elim, fun b ↦ b.elim,
        fun b ↦ b.elim, fun b ↦ b.elim, fun b ↦ b.elim, fun b ↦ b.elim, ?_, ?_⟩⟩⟩
      · rw [Fintype.linearIndependent_iff]
        intro g _ x
        rcases x with ⟨b, _⟩ | ⟨b, _⟩ <;> exact b.elim
      · rw [hYbot, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨⟨b, _⟩ | ⟨b, _⟩, rfl⟩ <;> exact b.elim
    · have hmin : ¬ ∀ w ∈ Y, (N ^ (m - 1)) w = 0 :=
        Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
      push Not at hmin
      obtain ⟨v, hvY, hv_ne⟩ := hmin
      let w₀ : Fin n ⊕ Fin n → ℂ := (N ^ (m - 1)) v
      have hpair : LinearIndependent ℂ ![w₀, quatVecJ n w₀] :=
        (quatVecJ_isQuaternionicMap n).linearIndependent_pair hv_ne
      have hw₀_not : w₀ ∉ Submodule.span ℂ ({quatVecJ n w₀} : Set (Fin n ⊕ Fin n → ℂ)) := by
        intro hmem
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have h0 : (1 : ℂ) • w₀ + (-c) • quatVecJ n w₀ = 0 := by
          rw [one_smul, neg_smul, hc, add_neg_cancel]
        have hli := Fintype.linearIndependent_iff.mp hpair ![1, -c] (by
          simpa [Fin.sum_univ_two] using h0) 0
        simp at hli
      obtain ⟨φ, hφ1, hφker⟩ := Submodule.exists_le_ker_of_notMem hw₀_not
      have hφ2 : φ (quatVecJ n w₀) = 0 :=
        LinearMap.mem_ker.mp (hφker (Submodule.subset_span (Set.mem_singleton _)))
      let Φ₁ : (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
        LinearMap.pi fun j : Fin m ↦ φ ∘ₗ (N ^ j.val)
      let Φ₂ : (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
        { toFun := fun x j ↦ star (φ (quatVecJ n ((N ^ j.val) x)))
          map_add' := fun x y ↦ funext fun j ↦ by simp
          map_smul' := fun c x ↦ funext fun j ↦ by
            simp only [map_smul, map_smulₛₗ, starRingEnd_apply, smul_eq_mul, star_mul,
              star_star, RingHom.id_apply, Pi.smul_apply]
            ring }
      let Φ : (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) × (Fin m → ℂ) := Φ₁.prod Φ₂
      let eProd : ((Fin m → ℂ) × (Fin m → ℂ)) ≃ₗ[ℂ] (Fin m ⊕ Fin m → ℂ) :=
        LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin m) ℂ ℂ |>.symm
      let Ψ : (Fin n ⊕ Fin n → ℂ) →ₗ[ℂ] (Fin m ⊕ Fin m → ℂ) := eProd.toLinearMap ∘ₗ Φ
      let u1 : Fin m → (Fin n ⊕ Fin n → ℂ) := fun i ↦ (N ^ i.val) v
      let u2 : Fin m → (Fin n ⊕ Fin n → ℂ) := fun i ↦ (N ^ i.val) (quatVecJ n v)
      have hΨu : LinearIndependent ℂ (Ψ ∘ Sum.elim u1 u2) := by
        have hcomp : Ψ ∘ Sum.elim u1 u2 =
            Sum.elim
              (fun i : Fin m ↦ Sum.elim (fun j : Fin m ↦ φ ((N ^ j.val) ((N ^ i.val) v)))
                (fun j : Fin m ↦ star (φ (quatVecJ n ((N ^ j.val) ((N ^ i.val) v))))))
              (fun i : Fin m ↦ Sum.elim
                (fun j : Fin m ↦ φ ((N ^ j.val) ((N ^ i.val) (quatVecJ n v))))
                (fun j : Fin m ↦
                  star (φ (quatVecJ n ((N ^ j.val) ((N ^ i.val) (quatVecJ n v))))))) := by
          funext x; rcases x with i | i <;> funext y <;> rcases y with j | j <;> rfl
        rw [hcomp]
        exact linearIndependent_quatDual_pow φ (hm_spec v hvY) hφ1 hφ2 hNJ
      have hu : LinearIndependent ℂ (Sum.elim u1 u2) := hΨu.of_comp Ψ
      let C : Submodule ℂ (Fin n ⊕ Fin n → ℂ) :=
        Submodule.span ℂ (Set.range (Sum.elim u1 u2))
      let Y' : Submodule ℂ (Fin n ⊕ Fin n → ℂ) := Y ⊓ LinearMap.ker Ψ
      have hdisj_ker : Disjoint C (LinearMap.ker Ψ) := Submodule.range_ker_disjoint hΨu
      have hdisj : Disjoint C Y' := hdisj_ker.mono_right inf_le_right
      have hNpow_mem : ∀ k w, w ∈ Y → (N ^ k) w ∈ Y := fun k w hw ↦ by
        induction k with
        | zero => exact hw
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact hN_inv Y hYf _ ih
      have hC_le : C ≤ Y := by
        rw [Submodule.span_le]
        rintro _ ⟨i | i, rfl⟩
        · exact hNpow_mem i.val v hvY
        · exact hNpow_mem i.val (quatVecJ n v) (hYJ v hvY)
      have hC_dim : Module.finrank ℂ C = 2 * m := by
        rw [finrank_span_eq_card hu, Fintype.card_sum, Fintype.card_fin, two_mul]
      have hΨ_range : Module.finrank ℂ (LinearMap.range Ψ) ≤ 2 * m :=
        (Submodule.finrank_le _).trans (by
          rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, two_mul])
      have h1 := Ψ.finrank_range_add_finrank_ker
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.ker Ψ)
      have h3 := Submodule.finrank_le (Y ⊔ LinearMap.ker Ψ)
      have h4 := Submodule.finrank_sup_add_finrank_inf_eq C Y'
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h4
      have hsup : C ⊔ Y' = Y := by
        apply Submodule.eq_of_le_of_finrank_le (sup_le hC_le inf_le_left)
        rw [h4, hC_dim]
        have hY_le : Module.finrank ℂ Y ≤ Module.finrank ℂ Y' + 2 * m := by
          have hker_le : Module.finrank ℂ (Fin n ⊕ Fin n → ℂ) ≤
              Module.finrank ℂ (LinearMap.ker Ψ) + 2 * m := by
            linarith [h1, hΨ_range]
          have hfin : Module.finrank ℂ (↥Y) + Module.finrank ℂ (↥(LinearMap.ker Ψ)) ≤
              Module.finrank ℂ (Fin n ⊕ Fin n → ℂ) + Module.finrank ℂ (↥Y') := by
            have h2' : Module.finrank ℂ (↥(Y ⊔ LinearMap.ker Ψ)) +
                Module.finrank ℂ (↥(Y ⊓ LinearMap.ker Ψ)) =
                Module.finrank ℂ (↥Y) + Module.finrank ℂ (↥(LinearMap.ker Ψ)) := h2
            change Module.finrank ℂ (↥Y) + Module.finrank ℂ (↥(LinearMap.ker Ψ)) ≤
              Module.finrank ℂ (Fin n ⊕ Fin n → ℂ) + Module.finrank ℂ (↥(Y ⊓ LinearMap.ker Ψ))
            linarith [h2', h3]
          linarith [hker_le, hfin]
        omega
      have hY'_dim : Module.finrank ℂ Y' < d := by
        rw [← hYd, ← hsup, h4, hC_dim]; omega
      have hY'_f : ∀ w ∈ Y', f w ∈ Y' := by
        intro w hw
        rw [Submodule.mem_inf, LinearMap.mem_ker] at hw ⊢
        refine ⟨hYf w hw.1, ?_⟩
        have hNw : N w ∈ LinearMap.ker Ψ := by
          rw [LinearMap.mem_ker]
          ext y
          rcases y with j | j
          · change φ ((N ^ j.val) (N w)) = 0
            rw [← mul_apply_eq_comp, ← pow_succ]
            by_cases hj : j.val + 1 < m
            · have hj0 := congrFun hw.2 (Sum.inl ⟨j.val + 1, hj⟩)
              simpa [Ψ, eProd, Φ, Φ₁] using hj0
            · have hjm : j.val + 1 = m := by omega
              rw [hjm, hm_spec w hw.1, map_zero]
          · change star (φ (quatVecJ n ((N ^ j.val) (N w)))) = 0
            rw [← mul_apply_eq_comp, ← pow_succ]
            by_cases hj : j.val + 1 < m
            · have hj0 := congrFun hw.2 (Sum.inr ⟨j.val + 1, hj⟩)
              simpa [Ψ, eProd, Φ, Φ₂] using hj0
            · have hjm : j.val + 1 = m := by omega
              rw [hjm, hm_spec w hw.1, map_zero, map_zero, star_zero]
        have hfw : f w = N w + (μ : ℂ) • w := by
          simp [N, Module.algebraMap_end_apply]
        rw [hfw, map_add, map_smul, LinearMap.mem_ker.mp hNw, LinearMap.mem_ker.mp hw.2,
          smul_zero, add_zero]
      have hY'_J : ∀ w ∈ Y', quatVecJ n w ∈ Y' := by
        intro w hw
        rw [Submodule.mem_inf, LinearMap.mem_ker] at hw ⊢
        refine ⟨hYJ w hw.1, ?_⟩
        ext y
        rcases y with j | j
        · change φ ((N ^ j.val) (quatVecJ n w)) = 0
          rw [hN_powJ]
          have hj0 := congrFun hw.2 (Sum.inr j)
          change star (φ (quatVecJ n ((N ^ j.val) w))) = 0 at hj0
          exact star_eq_zero.mp hj0
        · change star (φ (quatVecJ n ((N ^ j.val) (quatVecJ n w)))) = 0
          rw [hN_powJ, (quatVecJ_isQuaternionicMap n).apply_apply, map_neg, star_neg, neg_eq_zero]
          have hj0 := congrFun hw.2 (Sum.inl j)
          change φ ((N ^ j.val) w) = 0 at hj0
          rw [hj0, star_zero]
      have hY'_nil : ∃ k, ∀ w ∈ Y', (N ^ k) w = 0 := ⟨m, fun w hw ↦ hm_spec w hw.1⟩
      obtain ⟨ι₂, hι₂_fin, ⟨d₂⟩⟩ := ih _ hY'_dim Y' rfl hY'_f hY'_J hY'_nil
      let len₁ : Unit → ℕ := fun _ ↦ m
      let eig₁ : Unit → ℂ := fun _ ↦ (μ : ℂ)
      let vec₁ : ∀ _ : Unit, Fin m → (Fin n ⊕ Fin n → ℂ) :=
        fun _ p ↦ (N ^ (m - 1 - p.val)) v
      have hmem₁ : ∀ b : Unit, ∀ p : Fin m, vec₁ b p ∈ C := by
        intro _ p
        exact Submodule.subset_span ⟨Sum.inl ⟨m - 1 - p.val, by omega⟩, rfl⟩
      have happ₁ : ∀ b : Unit, ∀ p : Fin m,
          f (vec₁ b p) = eig₁ b • vec₁ b p +
            if hp : 0 < p.val then vec₁ b ⟨p.val - 1, by omega⟩ else 0 := by
        intro _ p
        have hfx : f (vec₁ () p) = (μ : ℂ) • vec₁ () p + N (vec₁ () p) := by
          simp [N, Module.algebraMap_end_apply]
        rw [hfx]
        congr 1
        dsimp only [vec₁]
        rw [← mul_apply_eq_comp, ← pow_succ']
        split_ifs with hp
        · congr 2; omega
        · have hp0 : p.val = 0 := by omega
          rw [hp0, Nat.sub_zero, Nat.sub_add_cancel hm_pos, hm_spec v hvY]
      let B₁ := (Σ b : Unit, Fin (len₁ b)) ⊕ (Σ b : Unit, Fin (len₁ b))
      let F₁ : B₁ → (Fin n ⊕ Fin n → ℂ) :=
        Sum.elim (fun x ↦ vec₁ x.1 x.2) (fun x ↦ quatVecJ n (vec₁ x.1 x.2))
      let e₁ : B₁ ≃ Fin m ⊕ Fin m :=
        Equiv.sumCongr
          ((Equiv.uniqueSigma (fun _ : Unit ↦ Fin m)).trans Fin.revPerm)
          ((Equiv.uniqueSigma (fun _ : Unit ↦ Fin m)).trans Fin.revPerm)
      have hF₁ : F₁ = Sum.elim u1 u2 ∘ e₁ := by
        funext x
        rcases x with ⟨_, p⟩ | ⟨_, p⟩
        · have he : e₁ (Sum.inl ⟨(), p⟩) = Sum.inl p.rev := rfl
          have hexp : m - 1 - p.val = m - (p.val + 1) := by omega
          simp [F₁, u1, vec₁, he, hexp]
        · have he : e₁ (Sum.inr ⟨(), p⟩) = Sum.inr p.rev := rfl
          have hexp : m - 1 - p.val = m - (p.val + 1) := by omega
          simp [F₁, u2, vec₁, hN_powJ, he, hexp]
      have hli₁ : LinearIndependent ℂ F₁ := by
        rw [hF₁, linearIndependent_equiv]; exact hu
      have hsp₁ : Submodule.span ℂ (Set.range F₁) = C := by
        have hrg : Set.range F₁ = Set.range (Sum.elim u1 u2) := by
          rw [hF₁]; exact EquivLike.range_comp _ e₁
        rw [hrg]
      let d₁ : QuatJordanDecomp f C Unit :=
        ⟨len₁, eig₁, vec₁, fun _ ↦ hm_pos, fun _ ↦ by simp [eig₁], hmem₁, happ₁, hli₁, hsp₁⟩
      obtain ⟨ι, hι_fin, ⟨dsum⟩⟩ := exists_quatJordanDecomp_pair_of_ne f hdisj d₁ d₂
      exact ⟨ι, hι_fin, ⟨⟨dsum.len, dsum.eig, dsum.vec, dsum.len_pos, dsum.im_nonneg,
        fun b p ↦ hsup ▸ dsum.mem_Z b p, dsum.apply_vec, dsum.linearIndependent,
        dsum.span_eq.trans hsup⟩⟩⟩

/-- Existence of a `quatVecJ`-equivariant Jordan-chain decomposition on every `(f, quatVecJ)`-
invariant complex subspace `Z` of dimension `d`. -/
theorem exists_quatJordanDecomp_invariant {n : ℕ}
    (f : Module.End ℂ (Fin n ⊕ Fin n → ℂ))
    (hfJ : ∀ w, f (quatVecJ n w) = quatVecJ n (f w)) :
    ∀ d : ℕ, ∀ Z : Submodule ℂ (Fin n ⊕ Fin n → ℂ),
      Module.finrank ℂ Z = d →
      (∀ w ∈ Z, f w ∈ Z) →
      (∀ w ∈ Z, quatVecJ n w ∈ Z) →
      ∃ (ι : Type) (_ : Finite ι), Nonempty (QuatJordanDecomp f Z ι) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Z hZd hZf hZJ
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hZbot : Z = ⊥ := Submodule.finrank_eq_zero.mp hZd
      refine ⟨Empty, inferInstance, ⟨⟨Empty.elim, Empty.elim, fun b ↦ b.elim,
        fun b ↦ b.elim, fun b ↦ b.elim, fun b ↦ b.elim, fun b ↦ b.elim, ?_, ?_⟩⟩⟩
      · rw [Fintype.linearIndependent_iff]; intro g _ x
        rcases x with ⟨b, _⟩ | ⟨b, _⟩ <;> exact b.elim
      · rw [hZbot, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨⟨b, _⟩ | ⟨b, _⟩, rfl⟩ <;> exact b.elim
    · have : Nontrivial Z := Module.finrank_pos_iff.mp (hZd ▸ hd_pos)
      let fZ : Module.End ℂ Z := f.restrict hZf
      obtain ⟨lam0, hlam0⟩ := Module.End.exists_eigenvalue fZ
      by_cases him0 : lam0.im = 0
      · let μ : ℝ := lam0.re
        have hlam0_eq : lam0 = (μ : ℂ) := Complex.ext rfl him0
        rw [hlam0_eq] at hlam0
        let T : Module.End ℂ Z := fZ - algebraMap ℂ (Module.End ℂ Z) (μ : ℂ)
        let Esub : Submodule ℂ Z := T.genEigenspace (0 : ℂ) d
        let Rsub : Submodule ℂ Z := T.genEigenrange (0 : ℂ) d
        have hdisj_sub : Disjoint Rsub Esub := by
          have := Module.End.generalized_eigenvec_disjoint_range_ker T 0
          simpa only [hZd] using this
        have hT_sub0 : T - (0 : ℂ) • (1 : Module.End ℂ Z) = T := by ext x; simp
        have hdim_add : Module.finrank ℂ Rsub + Module.finrank ℂ Esub = d := by
          rw [← hZd]
          have h1 : Rsub = LinearMap.range (T ^ d) := by
            simp only [Rsub, Module.End.genEigenrange_nat, hT_sub0]
          have h2 : Esub = LinearMap.ker (T ^ d) := by
            simp only [Esub, Module.End.genEigenspace_nat, hT_sub0]
          rw [h1, h2]
          exact LinearMap.finrank_range_add_finrank_ker (T ^ d)
        have hE_pos : 0 < Module.finrank ℂ Esub := by
          have hT0 : T.HasEigenvalue 0 := by
            rw [Module.End.hasEigenvalue_iff] at hlam0 ⊢
            intro hbot
            apply hlam0
            rw [eq_bot_iff]
            intro z hz
            rw [Module.End.mem_eigenspace_iff] at hz
            have hzT : z ∈ T.eigenspace 0 := by
              rw [Module.End.mem_eigenspace_iff, zero_smul]
              simp only [T, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
              exact hz
            rwa [hbot] at hzT
          have := Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hT0 hd_pos
          simpa [Esub, hZd] using this
        have hsup_sub : Rsub ⊔ Esub = ⊤ :=
          Submodule.eq_top_of_disjoint Rsub Esub (by omega) hdisj_sub
        let E : Submodule ℂ (Fin n ⊕ Fin n → ℂ) := Esub.map Z.subtype
        let R : Submodule ℂ (Fin n ⊕ Fin n → ℂ) := Rsub.map Z.subtype
        have hcomm_Tf : Commute T fZ := by
          rw [commute_iff_eq]
          ext z
          simp [T, fZ, Module.algebraMap_end_apply]
        have hE_f : ∀ w ∈ E, f w ∈ E := by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨fZ z, ?_, rfl⟩
          change fZ z ∈ T.genEigenspace 0 d
          change z ∈ T.genEigenspace 0 d at hz
          exact Module.End.mapsTo_genEigenspace_of_comm hcomm_Tf 0 d hz
        have hR_f : ∀ w ∈ R, f w ∈ R := by
          rintro _ ⟨z, hz, rfl⟩
          have hfZ : fZ z ∈ Rsub := by
            change z ∈ T.genEigenrange 0 d at hz
            change fZ z ∈ T.genEigenrange 0 d
            rw [Module.End.genEigenrange_nat, hT_sub0, LinearMap.mem_range] at hz ⊢
            obtain ⟨y, hy⟩ := hz
            refine ⟨fZ y, ?_⟩
            rw [← mul_apply_eq_comp, (hcomm_Tf.pow_left d).eq, mul_apply_eq_comp, hy]
          exact ⟨fZ z, hfZ, rfl⟩
        have hN_inv : ∀ w ∈ Z,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) w ∈ Z :=
          fun w hw ↦ Z.sub_mem (hZf w hw) (Z.smul_mem _ hw)
        have hT_eq : T =
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)).restrict hN_inv := by
          ext z; simp [T, fZ, Module.algebraMap_end_apply]
        have hNJ : ∀ w,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) (quatVecJ n w) =
              quatVecJ n ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) w) :=
          fun w ↦ by
          rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
            Module.algebraMap_end_apply, hfJ, map_sub, map_smulₛₗ, starRingEnd_apply,
            Complex.star_def, Complex.conj_ofReal]
        have hNpow_J : ∀ (k : ℕ) (w : Fin n ⊕ Fin n → ℂ),
            ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) ^ k)
                (quatVecJ n w) =
              quatVecJ n
                (((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) ^ k) w) := by
          intro k w; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihk, hNJ]
        have hE_J : ∀ w ∈ E, quatVecJ n w ∈ E := by
          rintro _ ⟨z, hz, rfl⟩
          change z ∈ T.genEigenspace 0 d at hz
          rw [Module.End.genEigenspace_nat, hT_sub0, LinearMap.mem_ker] at hz
          let zJ : Z := ⟨quatVecJ n z.val, hZJ z.val z.property⟩
          refine ⟨zJ, ?_, rfl⟩
          change zJ ∈ T.genEigenspace 0 d
          rw [Module.End.genEigenspace_nat, hT_sub0, LinearMap.mem_ker]
          apply Subtype.ext
          rw [hT_eq, restrict_pow_val _ Z hN_inv d zJ.val zJ.property]
          change ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) ^ d)
            (quatVecJ n z.val) = 0
          rw [hNpow_J, ← restrict_pow_val _ Z hN_inv d z.val z.property]
          have hz' := congrArg Subtype.val hz
          rw [hT_eq] at hz'
          rw [hz', Submodule.coe_zero, map_zero]
        have hR_J : ∀ w ∈ R, quatVecJ n w ∈ R := by
          rintro _ ⟨z, hz, rfl⟩
          change z ∈ T.genEigenrange 0 d at hz
          rw [Module.End.genEigenrange_nat, hT_sub0, LinearMap.mem_range] at hz
          obtain ⟨y, hy⟩ := hz
          let yJ : Z := ⟨quatVecJ n y.val, hZJ y.val y.property⟩
          refine ⟨⟨quatVecJ n z.val, hZJ z.val z.property⟩, ?_, rfl⟩
          change (⟨quatVecJ n z.val, hZJ z.val z.property⟩ : Z) ∈ T.genEigenrange 0 d
          rw [Module.End.genEigenrange_nat, hT_sub0, LinearMap.mem_range]
          refine ⟨yJ, Subtype.ext ?_⟩
          have hy' := congrArg Subtype.val hy
          rw [hT_eq, restrict_pow_val _ Z hN_inv d y.val y.property] at hy'
          rw [hT_eq, restrict_pow_val _ Z hN_inv d yJ.val yJ.property]
          change ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) ^ d)
            (quatVecJ n y.val) = _
          rw [hNpow_J, hy']
        have hdisj_ER : Disjoint E R := by
          have hdisj_sub' := hdisj_sub.symm
          rw [Submodule.disjoint_def]
          rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
          have hxy : x = y := Subtype.ext hyx.symm
          subst hxy
          have hm : x ∈ Esub ⊓ Rsub := ⟨hx, hy⟩
          rw [hdisj_sub'.eq_bot, Submodule.mem_bot] at hm
          exact congrArg Subtype.val hm
        have hsup_ER : E ⊔ R = Z := by
          rw [← Submodule.map_sup, sup_comm, hsup_sub, Submodule.map_subtype_top]
        have hEN_inv : ∀ w ∈ E,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)) w ∈ E :=
          fun w hw ↦ E.sub_mem (hE_f w hw) (E.smul_mem _ hw)
        have hEnil : IsNilpotent
            ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (μ : ℂ)).restrict hEN_inv) := by
          refine ⟨d, LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
          obtain ⟨z, hz, rfl⟩ := hw
          have hmem_z : (z : Fin n ⊕ Fin n → ℂ) ∈ E := ⟨z, hz, rfl⟩
          have hstep := restrict_pow_val _ E hEN_inv d z.val hmem_z
          have heq_sub : (⟨(z : Fin n ⊕ Fin n → ℂ), hmem_z⟩ : E) =
              ⟨Z.subtype z, ⟨z, hz, rfl⟩⟩ := rfl
          rw [← heq_sub, hstep]
          change z ∈ T.genEigenspace 0 d at hz
          rw [Module.End.genEigenspace_nat, hT_sub0, LinearMap.mem_ker] at hz
          have hz' := congrArg Subtype.val hz
          rw [hT_eq, restrict_pow_val _ Z hN_inv d z.val z.property] at hz'
          exact hz'
        have hRdim : Module.finrank ℂ R < d := by
          rw [show R = Rsub.map Z.subtype from rfl, Submodule.finrank_map_subtype_eq]
          omega
        obtain ⟨ι₁, hι₁_fin, ⟨d₁⟩⟩ :=
          exists_quatJordanDecomp_nilpotent f hfJ μ E hE_f hE_J hEnil
        obtain ⟨ι₂, hι₂_fin, ⟨d₂⟩⟩ := ih _ hRdim R rfl hR_f hR_J
        obtain ⟨ι, hι_fin, ⟨dsum⟩⟩ := exists_quatJordanDecomp_pair_of_ne f hdisj_ER d₁ d₂
        exact ⟨ι, hι_fin, ⟨⟨dsum.len, dsum.eig, dsum.vec, dsum.len_pos, dsum.im_nonneg,
          fun b p ↦ hsup_ER ▸ dsum.mem_Z b p, dsum.apply_vec, dsum.linearIndependent,
          dsum.span_eq.trans hsup_ER⟩⟩⟩
      · have hlam0_im : lam0.im ≠ 0 := him0
        let μ : ℂ := if 0 ≤ lam0.im then lam0 else star lam0
        have hμ_im : 0 < μ.im := by
          dsimp only [μ]
          split_ifs with h
          · exact lt_of_le_of_ne h hlam0_im.symm
          · push Not at h; simp [h]
        have hμ_ne_star : μ ≠ star μ := by
          intro heq
          have := congrArg Complex.im heq
          simp at this; linarith
        have hμ_eig : fZ.HasEigenvalue μ := by
          dsimp only [μ]
          split_ifs with h
          · exact hlam0
          · rw [Module.End.hasEigenvalue_iff] at hlam0 ⊢
            obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam0
            rw [Module.End.mem_eigenspace_iff] at hz
            let zJ : Z := ⟨quatVecJ n z.val, hZJ z.val z.property⟩
            have hzJ_ne : zJ ≠ 0 := fun h0 ↦
              hz0 (Subtype.ext ((quatVecJ_isQuaternionicMap n).injective
                (by simpa [zJ] using congrArg Subtype.val h0)))
            have hzJ_mem : zJ ∈ fZ.eigenspace (star lam0) := by
              rw [Module.End.mem_eigenspace_iff]
              apply Subtype.ext
              change f (quatVecJ n z.val) = star lam0 • quatVecJ n z.val
              rw [hfJ, show f z.val = lam0 • z.val from congrArg Subtype.val hz, map_smulₛₗ,
                starRingEnd_apply]
            intro hbot
            apply hzJ_ne
            rwa [hbot, Submodule.mem_bot] at hzJ_mem
        let T1 : Module.End ℂ Z := fZ - algebraMap ℂ (Module.End ℂ Z) μ
        let T2 : Module.End ℂ Z := fZ - algebraMap ℂ (Module.End ℂ Z) (star μ)
        let E₁sub : Submodule ℂ Z := T1.genEigenspace (0 : ℂ) d
        let R₁sub : Submodule ℂ Z := T1.genEigenrange (0 : ℂ) d
        let E₂sub : Submodule ℂ Z := T2.genEigenspace (0 : ℂ) d
        let R₂sub : Submodule ℂ Z := T2.genEigenrange (0 : ℂ) d
        have hdisj₁ : Disjoint R₁sub E₁sub := by
          have := Module.End.generalized_eigenvec_disjoint_range_ker T1 0
          simpa only [hZd] using this
        have hT1_sub0 : T1 - (0 : ℂ) • (1 : Module.End ℂ Z) = T1 := by ext x; simp
        have hT2_sub0 : T2 - (0 : ℂ) • (1 : Module.End ℂ Z) = T2 := by ext x; simp
        have hdim₁ : Module.finrank ℂ R₁sub + Module.finrank ℂ E₁sub = d := by
          rw [← hZd]
          have h1 : R₁sub = LinearMap.range (T1 ^ d) := by
            simp only [R₁sub, Module.End.genEigenrange_nat, hT1_sub0]
          have h2 : E₁sub = LinearMap.ker (T1 ^ d) := by
            simp only [E₁sub, Module.End.genEigenspace_nat, hT1_sub0]
          rw [h1, h2]
          exact LinearMap.finrank_range_add_finrank_ker (T1 ^ d)
        have hE₁_pos : 0 < Module.finrank ℂ E₁sub := by
          have hT1 : T1.HasEigenvalue 0 := by
            rw [Module.End.hasEigenvalue_iff] at hμ_eig ⊢
            intro hbot
            apply hμ_eig
            rw [eq_bot_iff]
            intro z hz
            rw [Module.End.mem_eigenspace_iff] at hz
            have hzT : z ∈ T1.eigenspace 0 := by
              rw [Module.End.mem_eigenspace_iff, zero_smul]
              simp only [T1, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
              exact hz
            rwa [hbot] at hzT
          have := Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hT1 hd_pos
          simpa [E₁sub, hZd] using this
        have hsup₁ : R₁sub ⊔ E₁sub = ⊤ :=
          Submodule.eq_top_of_disjoint R₁sub E₁sub (by omega) hdisj₁
        have hdisj₂ : Disjoint R₂sub E₂sub := by
          have := Module.End.generalized_eigenvec_disjoint_range_ker T2 0
          simpa only [hZd] using this
        have hdim₂ : Module.finrank ℂ R₂sub + Module.finrank ℂ E₂sub = d := by
          rw [← hZd]
          have h1 : R₂sub = LinearMap.range (T2 ^ d) := by
            simp only [R₂sub, Module.End.genEigenrange_nat, hT2_sub0]
          have h2 : E₂sub = LinearMap.ker (T2 ^ d) := by
            simp only [E₂sub, Module.End.genEigenspace_nat, hT2_sub0]
          rw [h1, h2]
          exact LinearMap.finrank_range_add_finrank_ker (T2 ^ d)
        have hsup₂ : R₂sub ⊔ E₂sub = ⊤ :=
          Submodule.eq_top_of_disjoint R₂sub E₂sub (by omega) hdisj₂
        have hdisj_E₁E₂ : Disjoint E₁sub E₂sub := by
          have hE₁_eq : E₁sub = fZ.genEigenspace μ d := by
            ext z
            change z ∈ T1.genEigenspace (0 : ℂ) d ↔ z ∈ fZ.genEigenspace μ d
            rw [Module.End.genEigenspace_nat, hT1_sub0, Module.End.genEigenspace_nat,
              LinearMap.mem_ker, LinearMap.mem_ker]
            dsimp only [T1]
            rw [Algebra.algebraMap_eq_smul_one]
          have hE₂_eq : E₂sub = fZ.genEigenspace (star μ) d := by
            ext z
            change z ∈ T2.genEigenspace (0 : ℂ) d ↔ z ∈ fZ.genEigenspace (star μ) d
            rw [Module.End.genEigenspace_nat, hT2_sub0, Module.End.genEigenspace_nat,
              LinearMap.mem_ker, LinearMap.mem_ker]
            dsimp only [T2]
            rw [Algebra.algebraMap_eq_smul_one]
          rw [hE₁_eq, hE₂_eq]
          exact fZ.disjoint_genEigenspace hμ_ne_star d d
        have hcomm_T2T1 : Commute T2 T1 := by
          rw [commute_iff_eq]
          ext z
          simp [T1, T2, fZ, Module.algebraMap_end_apply]
          ring
        have hcomm_T1T2 : Commute T1 T2 := hcomm_T2T1.symm
        have hT1_maps_E₂ : ∀ z ∈ E₂sub, T1 z ∈ E₂sub := fun z hz ↦
          Module.End.mapsTo_genEigenspace_of_comm hcomm_T2T1 0 d hz
        have hE₂_le_R₁ : E₂sub ≤ R₁sub := by
          have hT1_pow : ∀ k z, z ∈ E₂sub → (T1 ^ k) z ∈ E₂sub := fun k z hz ↦ by
            induction k with
            | zero => exact hz
            | succ k ihk =>
              rw [pow_succ', mul_apply_eq_comp]
              exact hT1_maps_E₂ _ ihk
          let φ : E₂sub →ₗ[ℂ] E₂sub := (T1 ^ d).restrict fun z hz ↦ hT1_pow d z hz
          have hφ_inj : Function.Injective φ := by
            rw [injective_iff_map_eq_zero]
            intro ⟨z, hz⟩ h0
            have h0' : (T1 ^ d) z = 0 := congrArg Subtype.val h0
            have hzE₁ : z ∈ E₁sub := by
              change z ∈ T1.genEigenspace 0 d
              rw [Module.End.genEigenspace_nat, hT1_sub0, LinearMap.mem_ker]
              exact h0'
            have hbot : z ∈ E₁sub ⊓ E₂sub := ⟨hzE₁, hz⟩
            rw [hdisj_E₁E₂.eq_bot, Submodule.mem_bot] at hbot
            exact Subtype.ext hbot
          have hφ_surj : Function.Surjective φ :=
            (LinearMap.injective_iff_surjective (K := ℂ) (V := E₂sub) (f := φ)).mp hφ_inj
          intro z hz
          obtain ⟨⟨y, _⟩, hy⟩ := hφ_surj ⟨z, hz⟩
          change z ∈ T1.genEigenrange 0 d
          rw [Module.End.genEigenrange_nat, hT1_sub0, LinearMap.mem_range]
          exact ⟨y, congrArg Subtype.val hy⟩
        have hT2_maps_E₁ : ∀ z ∈ E₁sub, T2 z ∈ E₁sub := fun z hz ↦
          Module.End.mapsTo_genEigenspace_of_comm hcomm_T1T2 0 d hz
        have hE₁_le_R₂ : E₁sub ≤ R₂sub := by
          have hT2_pow : ∀ k z, z ∈ E₁sub → (T2 ^ k) z ∈ E₁sub := fun k z hz ↦ by
            induction k with
            | zero => exact hz
            | succ k ihk =>
              rw [pow_succ', mul_apply_eq_comp]
              exact hT2_maps_E₁ _ ihk
          let φ : E₁sub →ₗ[ℂ] E₁sub := (T2 ^ d).restrict fun z hz ↦ hT2_pow d z hz
          have hφ_inj : Function.Injective φ := by
            rw [injective_iff_map_eq_zero]
            intro ⟨z, hz⟩ h0
            have h0' : (T2 ^ d) z = 0 := congrArg Subtype.val h0
            have hzE₂ : z ∈ E₂sub := by
              change z ∈ T2.genEigenspace 0 d
              rw [Module.End.genEigenspace_nat, hT2_sub0, LinearMap.mem_ker]
              exact h0'
            have hbot : z ∈ E₁sub ⊓ E₂sub := ⟨hz, hzE₂⟩
            rw [hdisj_E₁E₂.eq_bot, Submodule.mem_bot] at hbot
            exact Subtype.ext hbot
          have hφ_surj : Function.Surjective φ :=
            (LinearMap.injective_iff_surjective (K := ℂ) (V := E₁sub) (f := φ)).mp hφ_inj
          intro z hz
          obtain ⟨⟨y, _⟩, hy⟩ := hφ_surj ⟨z, hz⟩
          change z ∈ T2.genEigenrange 0 d
          rw [Module.End.genEigenrange_nat, hT2_sub0, LinearMap.mem_range]
          exact ⟨y, congrArg Subtype.val hy⟩
        let Rsub : Submodule ℂ Z := R₁sub ⊓ R₂sub
        have hdisj_ER_sub : Disjoint (E₁sub ⊔ E₂sub) Rsub := by
          rw [Submodule.disjoint_def]
          rintro x hxE hxR
          rw [Submodule.mem_sup] at hxE
          obtain ⟨e1, he1, e2, he2, rfl⟩ := hxE
          obtain ⟨hxR1, hxR2⟩ := hxR
          have he1_R1 : e1 ∈ R₁sub := by
            have := R₁sub.sub_mem hxR1 (hE₂_le_R₁ he2); simpa using this
          have he2_R2 : e2 ∈ R₂sub := by
            have := R₂sub.sub_mem hxR2 (hE₁_le_R₂ he1); simpa using this
          have he1_0 : e1 = 0 := by
            have hm : e1 ∈ R₁sub ⊓ E₁sub := ⟨he1_R1, he1⟩
            rwa [hdisj₁.eq_bot, Submodule.mem_bot] at hm
          have he2_0 : e2 = 0 := by
            have hm : e2 ∈ R₂sub ⊓ E₂sub := ⟨he2_R2, he2⟩
            rwa [hdisj₂.eq_bot, Submodule.mem_bot] at hm
          simp [he1_0, he2_0]
        have hsup_ER_sub : (E₁sub ⊔ E₂sub) ⊔ Rsub = ⊤ := by
          rw [eq_top_iff]
          intro z _
          have hz1 : z ∈ R₁sub ⊔ E₁sub := hsup₁ ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at hz1
          obtain ⟨r1, hr1, e1, he1, rfl⟩ := hz1
          have hr1' : r1 ∈ R₂sub ⊔ E₂sub := hsup₂ ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at hr1'
          obtain ⟨r2, hr2, e2, he2, hr1eq⟩ := hr1'
          have hr2_R1 : r2 ∈ R₁sub := by
            have heq : r2 = r1 - e2 := eq_sub_of_add_eq hr1eq
            rw [heq]; exact R₁sub.sub_mem hr1 (hE₂_le_R₁ he2)
          have hr2_R : r2 ∈ Rsub := ⟨hr2_R1, hr2⟩
          have heq : r1 + e1 = (e1 + e2) + r2 := by rw [← hr1eq]; abel
          rw [heq]
          exact Submodule.add_mem _
            ((le_sup_left : E₁sub ⊔ E₂sub ≤ (E₁sub ⊔ E₂sub) ⊔ Rsub)
              (Submodule.add_mem _ ((le_sup_left : E₁sub ≤ E₁sub ⊔ E₂sub) he1)
                ((le_sup_right : E₂sub ≤ E₁sub ⊔ E₂sub) he2)))
            ((le_sup_right : Rsub ≤ (E₁sub ⊔ E₂sub) ⊔ Rsub) hr2_R)
        let E₁ : Submodule ℂ (Fin n ⊕ Fin n → ℂ) := E₁sub.map Z.subtype
        let E₂ : Submodule ℂ (Fin n ⊕ Fin n → ℂ) := E₂sub.map Z.subtype
        let R : Submodule ℂ (Fin n ⊕ Fin n → ℂ) := Rsub.map Z.subtype
        have hN1_inv : ∀ w ∈ Z,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ) w ∈ Z :=
          fun w hw ↦ Z.sub_mem (hZf w hw) (Z.smul_mem _ hw)
        have hN2_inv : ∀ w ∈ Z,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (star μ)) w ∈ Z :=
          fun w hw ↦ Z.sub_mem (hZf w hw) (Z.smul_mem _ hw)
        have hT1_eq : T1 =
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ).restrict hN1_inv := by
          ext z; simp [T1, fZ, Module.algebraMap_end_apply]
        have hT2_eq : T2 =
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (star μ)).restrict hN2_inv := by
          ext z; simp [T2, fZ, Module.algebraMap_end_apply]
        have hN1_J : ∀ w,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (star μ)) (quatVecJ n w) =
              quatVecJ n ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ) w) := fun w ↦ by
          rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
            Module.algebraMap_end_apply, hfJ, map_sub, map_smulₛₗ, starRingEnd_apply]
        have hN2_J : ∀ w,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ) (quatVecJ n w) =
              quatVecJ n
                ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (star μ)) w) := fun w ↦ by
          rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
            Module.algebraMap_end_apply, hfJ, map_sub, map_smulₛₗ, starRingEnd_apply, star_star]
        have hN1pow_J : ∀ (k : ℕ) (w : Fin n ⊕ Fin n → ℂ),
            ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (star μ)) ^ k)
                (quatVecJ n w) =
              quatVecJ n
                (((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ) ^ k) w) := by
          intro k; induction k with
          | zero => intro w; rfl
          | succ k ihk =>
            intro w
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ihk, hN1_J]
        have hN2pow_J : ∀ (k : ℕ) (w : Fin n ⊕ Fin n → ℂ),
            ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ) ^ k) (quatVecJ n w) =
              quatVecJ n
                (((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) (star μ)) ^ k) w) := by
          intro k; induction k with
          | zero => intro w; rfl
          | succ k ihk =>
            intro w
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ihk, hN2_J]
        have hE₂_mapJ : E₂ = E₁.map (quatVecJ n) := by
          apply le_antisymm
          · rintro _ ⟨z, hz, rfl⟩
            refine ⟨-quatVecJ n z.val, ?_, by simp [(quatVecJ_isQuaternionicMap n).apply_apply]⟩
            have hzJ : -quatVecJ n z.val ∈ Z := Z.neg_mem (hZJ z.val z.property)
            refine ⟨⟨-quatVecJ n z.val, hzJ⟩, ?_, rfl⟩
            change (⟨-quatVecJ n z.val, hzJ⟩ : Z) ∈ T1.genEigenspace 0 d
            change z ∈ T2.genEigenspace 0 d at hz
            rw [Module.End.genEigenspace_nat, hT2_sub0, LinearMap.mem_ker] at hz
            rw [Module.End.genEigenspace_nat, hT1_sub0, LinearMap.mem_ker]
            apply Subtype.ext
            rw [hT1_eq, restrict_pow_val _ Z hN1_inv d (-quatVecJ n z.val) hzJ, map_neg, hN2pow_J]
            have hz' := congrArg Subtype.val hz
            rw [hT2_eq, restrict_pow_val _ Z hN2_inv d z.val z.property] at hz'
            rw [hz', Submodule.coe_zero, map_zero, neg_zero]
          · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨⟨quatVecJ n z.val, hZJ z.val z.property⟩, ?_, rfl⟩
            change (⟨quatVecJ n z.val, hZJ z.val z.property⟩ : Z) ∈ T2.genEigenspace 0 d
            change z ∈ T1.genEigenspace 0 d at hz
            rw [Module.End.genEigenspace_nat, hT1_sub0, LinearMap.mem_ker] at hz
            rw [Module.End.genEigenspace_nat, hT2_sub0, LinearMap.mem_ker]
            apply Subtype.ext
            rw [hT2_eq, restrict_pow_val _ Z hN2_inv d (quatVecJ n z.val)
                (hZJ z.val z.property), hN1pow_J]
            have hz' := congrArg Subtype.val hz
            rw [hT1_eq, restrict_pow_val _ Z hN1_inv d z.val z.property] at hz'
            rw [hz', Submodule.coe_zero, map_zero]
        have hcomm_T1f : Commute T1 fZ := by
          rw [commute_iff_eq]; ext z; simp [T1, fZ, Module.algebraMap_end_apply]
        have hcomm_T2f : Commute T2 fZ := by
          rw [commute_iff_eq]; ext z; simp [T2, fZ, Module.algebraMap_end_apply]
        have hE₁_f : ∀ w ∈ E₁, f w ∈ E₁ := by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨fZ z, ?_, rfl⟩
          change fZ z ∈ T1.genEigenspace 0 d
          change z ∈ T1.genEigenspace 0 d at hz
          exact Module.End.mapsTo_genEigenspace_of_comm hcomm_T1f 0 d hz
        have hE₁N_inv : ∀ w ∈ E₁,
            (f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ) w ∈ E₁ :=
          fun w hw ↦ E₁.sub_mem (hE₁_f w hw) (E₁.smul_mem _ hw)
        have hE₁_nil : IsNilpotent
            ((f - algebraMap ℂ (Module.End ℂ (Fin n ⊕ Fin n → ℂ)) μ).restrict hE₁N_inv) := by
          refine ⟨d, LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
          obtain ⟨z, hz, rfl⟩ := hw
          have hmem_z : (z : Fin n ⊕ Fin n → ℂ) ∈ E₁ := ⟨z, hz, rfl⟩
          have hstep := restrict_pow_val _ E₁ hE₁N_inv d z.val hmem_z
          have heq_sub : (⟨(z : Fin n ⊕ Fin n → ℂ), hmem_z⟩ : E₁) =
              ⟨Z.subtype z, ⟨z, hz, rfl⟩⟩ := rfl
          rw [← heq_sub, hstep]
          change z ∈ T1.genEigenspace 0 d at hz
          rw [Module.End.genEigenspace_nat, hT1_sub0, LinearMap.mem_ker] at hz
          have hz' := congrArg Subtype.val hz
          rw [hT1_eq, restrict_pow_val _ Z hN1_inv d z.val z.property] at hz'
          exact hz'
        have hdisj_E₁E₂_top : Disjoint E₁ E₂ := by
          rw [Submodule.disjoint_def]
          rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
          have hxy : x = y := Subtype.ext hyx.symm
          subst hxy
          have hm : x ∈ E₁sub ⊓ E₂sub := ⟨hx, hy⟩
          rw [hdisj_E₁E₂.eq_bot, Submodule.mem_bot] at hm
          exact congrArg Subtype.val hm
        have hR_f : ∀ w ∈ R, f w ∈ R := by
          rintro _ ⟨z, hz, rfl⟩
          have h1 : fZ z ∈ R₁sub := by
            have hz1 : z ∈ R₁sub := hz.1
            change z ∈ T1.genEigenrange 0 d at hz1
            change fZ z ∈ T1.genEigenrange 0 d
            rw [Module.End.genEigenrange_nat, hT1_sub0, LinearMap.mem_range] at hz1 ⊢
            obtain ⟨y, hy⟩ := hz1
            refine ⟨fZ y, ?_⟩
            rw [← mul_apply_eq_comp, (hcomm_T1f.pow_left d).eq, mul_apply_eq_comp, hy]
          have h2 : fZ z ∈ R₂sub := by
            have hz2 : z ∈ R₂sub := hz.2
            change z ∈ T2.genEigenrange 0 d at hz2
            change fZ z ∈ T2.genEigenrange 0 d
            rw [Module.End.genEigenrange_nat, hT2_sub0, LinearMap.mem_range] at hz2 ⊢
            obtain ⟨y, hy⟩ := hz2
            refine ⟨fZ y, ?_⟩
            rw [← mul_apply_eq_comp, (hcomm_T2f.pow_left d).eq, mul_apply_eq_comp, hy]
          exact ⟨fZ z, ⟨h1, h2⟩, rfl⟩
        have hR_J : ∀ w ∈ R, quatVecJ n w ∈ R := by
          rintro _ ⟨z, hz, rfl⟩
          have h1 : (⟨quatVecJ n z.val, hZJ z.val z.property⟩ : Z) ∈ R₁sub := by
            have hz2 : z ∈ R₂sub := hz.2
            change z ∈ T2.genEigenrange 0 d at hz2
            change (⟨quatVecJ n z.val, hZJ z.val z.property⟩ : Z) ∈ T1.genEigenrange 0 d
            rw [Module.End.genEigenrange_nat, hT2_sub0, LinearMap.mem_range] at hz2
            rw [Module.End.genEigenrange_nat, hT1_sub0, LinearMap.mem_range]
            obtain ⟨y, hy⟩ := hz2
            refine ⟨⟨quatVecJ n y.val, hZJ y.val y.property⟩, Subtype.ext ?_⟩
            have hy' := congrArg Subtype.val hy
            rw [hT2_eq, restrict_pow_val _ Z hN2_inv d y.val y.property] at hy'
            rw [hT1_eq, restrict_pow_val _ Z hN1_inv d (quatVecJ n y.val)
                (hZJ y.val y.property), hN2pow_J,
              hy']
          have h2 : (⟨quatVecJ n z.val, hZJ z.val z.property⟩ : Z) ∈ R₂sub := by
            have hz1 : z ∈ R₁sub := hz.1
            change z ∈ T1.genEigenrange 0 d at hz1
            change (⟨quatVecJ n z.val, hZJ z.val z.property⟩ : Z) ∈ T2.genEigenrange 0 d
            rw [Module.End.genEigenrange_nat, hT1_sub0, LinearMap.mem_range] at hz1
            rw [Module.End.genEigenrange_nat, hT2_sub0, LinearMap.mem_range]
            obtain ⟨y, hy⟩ := hz1
            refine ⟨⟨quatVecJ n y.val, hZJ y.val y.property⟩, Subtype.ext ?_⟩
            have hy' := congrArg Subtype.val hy
            rw [hT1_eq, restrict_pow_val _ Z hN1_inv d y.val y.property] at hy'
            rw [hT2_eq, restrict_pow_val _ Z hN2_inv d (quatVecJ n y.val)
                (hZJ y.val y.property), hN1pow_J,
              hy']
          exact ⟨⟨quatVecJ n z.val, hZJ z.val z.property⟩, ⟨h1, h2⟩, rfl⟩
        have hdisj_ER_top : Disjoint (E₁ ⊔ E₂) R := by
          rw [Submodule.disjoint_def]
          rintro w hwE ⟨y, hy, rfl⟩
          have hwE' : (y : Fin n ⊕ Fin n → ℂ) ∈ (E₁sub ⊔ E₂sub).map Z.subtype := by
            rwa [Submodule.map_sup]
          obtain ⟨x, hx, hxy⟩ := hwE'
          have hxeq : x = y := Subtype.ext hxy
          subst hxeq
          have hm : x ∈ (E₁sub ⊔ E₂sub) ⊓ Rsub := ⟨hx, hy⟩
          rw [hdisj_ER_sub.eq_bot, Submodule.mem_bot] at hm
          exact congrArg Subtype.val hm
        have hsup_ER_top : (E₁ ⊔ E₂) ⊔ R = Z := by
          rw [← Submodule.map_sup, ← Submodule.map_sup, hsup_ER_sub, Submodule.map_subtype_top]
        have hRdim : Module.finrank ℂ R < d := by
          have h1 : Module.finrank ℂ (↥(E₁sub ⊔ E₂sub)) + Module.finrank ℂ (↥Rsub) =
              Module.finrank ℂ (↥Z) := by
            have := Submodule.finrank_sup_add_finrank_inf_eq (E₁sub ⊔ E₂sub) Rsub
            rw [hdisj_ER_sub.eq_bot, finrank_bot, add_zero, hsup_ER_sub,
              finrank_top] at this
            exact this.symm
          have h2 : 0 < Module.finrank ℂ (↥(E₁sub ⊔ E₂sub)) :=
            lt_of_lt_of_le hE₁_pos (Submodule.finrank_mono le_sup_left)
          rw [show R = Rsub.map Z.subtype from rfl, Submodule.finrank_map_subtype_eq]
          omega
        obtain ⟨ι₁, hι₁_fin, ⟨d₁⟩⟩ := exists_quatJordanDecomp_of_imag_ne_zero f hE₁_f
          hE₂_mapJ hdisj_E₁E₂_top hμ_im.le hE₁_nil
        obtain ⟨ι₂, hι₂_fin, ⟨d₂⟩⟩ := ih _ hRdim R rfl hR_f hR_J
        obtain ⟨ι, hι_fin, ⟨dsum⟩⟩ := exists_quatJordanDecomp_pair_of_ne f hdisj_ER_top d₁ d₂
        exact ⟨ι, hι_fin, ⟨⟨dsum.len, dsum.eig, dsum.vec, dsum.len_pos, dsum.im_nonneg,
          fun b p ↦ hsup_ER_top ▸ dsum.mem_Z b p, dsum.apply_vec, dsum.linearIndependent,
          dsum.span_eq.trans hsup_ER_top⟩⟩⟩

end QuatJordanChain

end Matrix
