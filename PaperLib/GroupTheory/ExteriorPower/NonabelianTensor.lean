module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# The Non-Abelian Tensor Product of Groups

This module develops the **Brown–Loday non-abelian tensor product** $H \otimes K$ of two groups
acting compatibly on one another by automorphisms:

- **Compatible action pairs** (`Group.IsCompatibleActionPair`): given homomorphisms
  $\varphi : H \to_* \mathrm{MulAut}(K)$ and $\psi : K \to_* \mathrm{MulAut}(H)$, compatibility
  requires $\psi(\varphi(h_1)(k))(h_1 h_2 h_1^{-1}) = h_1\,\psi(k)(h_2)\,h_1^{-1}$ and
  $\varphi(\psi(k_1)(h))(k_1 k_2 k_1^{-1}) = k_1\,\varphi(h)(k_2)\,k_1^{-1}$.
- **Universal group presentation** (`Group.IsNonabelianTensorMap`, `Group.NonabelianTensorProduct`,
  `Group.NonabelianTensorProduct.tprod`, `Group.NonabelianTensorProduct.lift`,
  `Group.NonabelianTensorProduct.liftEquiv`): quotient of $\mathrm{FreeGroup}(H \times K)$ by the
  normal closure of the left and right crossed-multiplicativity relators, representing
  crossed-multiplicative pairings $H \to K \to Q$ by group homomorphisms out of $H \otimes K$.
- **Actions, boundaries, and Brown–Loday Peiffer identities**
  (`Group.NonabelianTensorProduct.actionLeft`, `Group.NonabelianTensorProduct.actionRight`,
  `Group.NonabelianTensorProduct.boundaryLeft`, `Group.NonabelianTensorProduct.boundaryRight`,
  `Group.NonabelianTensorProduct.peiffer_actionLeft_boundaryLeft`,
  `Group.NonabelianTensorProduct.peiffer_actionRight_boundaryRight`,
  `Group.NonabelianTensorProduct.tprod_boundaryLeft`,
  `Group.NonabelianTensorProduct.tprod_boundaryRight`): crossed-module structures on both
  boundaries, centrality of their kernels, and centralizer multiplicativity on stabilizers.
- **Ellis finiteness and trivial-action tensor identification**
  (`Group.NonabelianTensorProduct.instFinite`,
  `Group.NonabelianTensorProduct.instCommGroupOfTrivial`,
  `Group.NonabelianTensorProduct.trivialMulEquivTensorProduct`): finiteness of $H \otimes K$ for
  finite $H, K$, and $H \otimes K \simeq_* \mathrm{Multiplicative}(H^{\mathrm{ab}}_{\mathrm{add}}
  \otimes_{\mathbb{Z}} K^{\mathrm{ab}}_{\mathrm{add}})$ when $\varphi = 1$ and $\psi = 1$.

## Main declarations

- `Group.IsCompatibleActionPair`, `Group.IsCompatibleActionPair.symm`,
  `Group.IsCompatibleActionPair.trivial`, `Group.IsCompatibleActionPair.conj`.
- `Group.IsNonabelianTensorMap`, `Group.NonabelianTensorProduct`,
  `Group.NonabelianTensorProduct.tprod`, `Group.NonabelianTensorProduct.lift`,
  `Group.NonabelianTensorProduct.liftEquiv`, `Group.NonabelianTensorProduct.map`.
- `Group.NonabelianTensorProduct.actionLeft`, `Group.NonabelianTensorProduct.actionRight`,
  `Group.NonabelianTensorProduct.boundaryLeft`, `Group.NonabelianTensorProduct.boundaryRight`,
  `Group.NonabelianTensorProduct.peiffer_actionLeft_boundaryLeft`,
  `Group.NonabelianTensorProduct.peiffer_actionRight_boundaryRight`,
  `Group.NonabelianTensorProduct.ker_boundaryLeft_le_center`,
  `Group.NonabelianTensorProduct.ker_boundaryRight_le_center`,
  `Group.NonabelianTensorProduct.tprod_boundaryLeft`,
  `Group.NonabelianTensorProduct.tprod_boundaryRight`,
  `Group.NonabelianTensorProduct.tprod_mul_right_of_fix`,
  `Group.NonabelianTensorProduct.tprod_mul_left_of_fix`.
- `Group.NonabelianTensorProduct.instFinite`,
  `Group.NonabelianTensorProduct.instCommGroupOfTrivial`,
  `Group.NonabelianTensorProduct.trivialMulEquivTensorProduct`.

## References

* Ahmad M. A. Alghamdi, Francesco G. Russo, *Remarks on the tensor degree of finite groups*,
  arXiv:1309.5983 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped TensorProduct commutatorElement

namespace Group

section CompatibleActionPair

/-- A pair of group actions `φ : H →* MulAut K` and `ψ : K →* MulAut H` is *compatible* if
$\psi(\varphi(h_1)(k))(h_1 h_2 h_1^{-1}) = h_1\,\psi(k)(h_2)\,h_1^{-1}$ and
$\varphi(\psi(k_1)(h))(k_1 k_2 k_1^{-1}) = k_1\,\varphi(h)(k_2)\,k_1^{-1}$ for all elements. -/
class IsCompatibleActionPair {H K : Type*} [Group H] [Group K]
    (φ : H →* MulAut K) (ψ : K →* MulAut H) : Prop where
  /-- Compatibility of the $K$-action on $H$ with conjugation in $H$ and the $H$-action on $K$. -/
  compat_left : ∀ (h₁ h₂ : H) (k : K),
    ψ (φ h₁ k) (h₁ * h₂ * h₁⁻¹) = h₁ * ψ k h₂ * h₁⁻¹
  /-- Compatibility of the $H$-action on $K$ with conjugation in $K$ and the $K$-action on $H$. -/
  compat_right : ∀ (k₁ k₂ : K) (h : H),
    φ (ψ k₁ h) (k₁ * k₂ * k₁⁻¹) = k₁ * φ h k₂ * k₁⁻¹

/-- Definitional equality for `IsCompatibleActionPair`. -/
lemma isCompatibleActionPair_def {H K : Type*} [Group H] [Group K]
    (φ : H →* MulAut K) (ψ : K →* MulAut H) :
    IsCompatibleActionPair φ ψ =
      ((∀ (h₁ h₂ : H) (k : K), ψ (φ h₁ k) (h₁ * h₂ * h₁⁻¹) = h₁ * ψ k h₂ * h₁⁻¹) ∧
        (∀ (k₁ k₂ : K) (h : H), φ (ψ k₁ h) (k₁ * k₂ * k₁⁻¹) = k₁ * φ h k₂ * k₁⁻¹)) := by
  refine propext ⟨fun h ↦ ⟨h.compat_left, h.compat_right⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

/-- Equivalence unfolding `IsCompatibleActionPair φ ψ` into its two compatibility laws. -/
@[simp, grind =]
theorem isCompatibleActionPair_iff {H K : Type*} [Group H] [Group K]
    {φ : H →* MulAut K} {ψ : K →* MulAut H} :
    IsCompatibleActionPair φ ψ ↔
      (∀ (h₁ h₂ : H) (k : K), ψ (φ h₁ k) (h₁ * h₂ * h₁⁻¹) = h₁ * ψ k h₂ * h₁⁻¹) ∧
        (∀ (k₁ k₂ : K) (h : H), φ (ψ k₁ h) (k₁ * k₂ * k₁⁻¹) = k₁ * φ h k₂ * k₁⁻¹) :=
  ⟨fun h ↦ ⟨h.compat_left, h.compat_right⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

namespace IsCompatibleActionPair

variable {H K : Type*} [Group H] [Group K] {φ : H →* MulAut K} {ψ : K →* MulAut H}

/-- Alternative inverse-conjugation form of `compat_left`:
$\psi(\varphi(h_1)(k))(h_2) = h_1\,\psi(k)(h_1^{-1} h_2 h_1)\,h_1^{-1}$. -/
theorem compat_left_conj [IsCompatibleActionPair φ ψ] (h₁ h₂ : H) (k : K) :
    ψ (φ h₁ k) h₂ = h₁ * ψ k (h₁⁻¹ * h₂ * h₁) * h₁⁻¹ := by
  have h := compat_left (φ := φ) (ψ := ψ) h₁ (h₁⁻¹ * h₂ * h₁) k
  rwa [show h₁ * (h₁⁻¹ * h₂ * h₁) * h₁⁻¹ = h₂ by group] at h

/-- Alternative inverse-conjugation form of `compat_right`:
$\varphi(\psi(k_1)(h))(k_2) = k_1\,\varphi(h)(k_1^{-1} k_2 k_1)\,k_1^{-1}$. -/
theorem compat_right_conj [IsCompatibleActionPair φ ψ] (k₁ k₂ : K) (h : H) :
    φ (ψ k₁ h) k₂ = k₁ * φ h (k₁⁻¹ * k₂ * k₁) * k₁⁻¹ := by
  have h' := compat_right (φ := φ) (ψ := ψ) k₁ (k₁⁻¹ * k₂ * k₁) h
  rwa [show k₁ * (k₁⁻¹ * k₂ * k₁) * k₁⁻¹ = k₂ by group] at h'

/-- Compatibility of an action pair is symmetric in `(φ, ψ)`. -/
theorem symm [IsCompatibleActionPair φ ψ] : IsCompatibleActionPair ψ φ :=
  ⟨compat_right (φ := φ) (ψ := ψ), compat_left (φ := φ) (ψ := ψ)⟩

/-- Any two groups with trivial actions `1` and `1` form a compatible action pair. -/
instance trivial :
    IsCompatibleActionPair (1 : H →* MulAut K) (1 : K →* MulAut H) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Any group $G$ acting on itself by conjugation on both sides forms a compatible action pair. -/
instance conj (G : Type*) [Group G] :
    IsCompatibleActionPair (MulAut.conj (G := G)) (MulAut.conj (G := G)) :=
  ⟨fun h₁ h₂ k ↦ by simp only [MulAut.conj_apply]; group,
   fun k₁ k₂ h ↦ by simp only [MulAut.conj_apply]; group⟩

end IsCompatibleActionPair

end CompatibleActionPair

section TensorMap

variable {H K Q : Type*} [Group H] [Group K] [Group Q]

/-- A binary map $f : H \to K \to Q$ is a *non-abelian tensor map* with respect to actions
`φ : H →* MulAut K` and `ψ : K →* MulAut H` if it satisfies the crossed-multiplicativity laws
$f(h_1 h_2, k) = f(h_1 h_2 h_1^{-1}, \varphi(h_1)(k))\, f(h_1, k)$ and
$f(h, k_1 k_2) = f(h, k_1)\, f(\psi(k_1)(h), k_1 k_2 k_1^{-1})$. -/
def IsNonabelianTensorMap (φ : H →* MulAut K) (ψ : K →* MulAut H) (f : H → K → Q) : Prop :=
  (∀ h₁ h₂ k, f (h₁ * h₂) k = f (h₁ * h₂ * h₁⁻¹) (φ h₁ k) * f h₁ k) ∧
    (∀ h k₁ k₂, f h (k₁ * k₂) = f h k₁ * f (ψ k₁ h) (k₁ * k₂ * k₁⁻¹))

/-- Definitional equality for `IsNonabelianTensorMap`. -/
lemma isNonabelianTensorMap_def (φ : H →* MulAut K) (ψ : K →* MulAut H) (f : H → K → Q) :
    IsNonabelianTensorMap φ ψ f =
      ((∀ h₁ h₂ k, f (h₁ * h₂) k = f (h₁ * h₂ * h₁⁻¹) (φ h₁ k) * f h₁ k) ∧
        (∀ h k₁ k₂, f h (k₁ * k₂) = f h k₁ * f (ψ k₁ h) (k₁ * k₂ * k₁⁻¹))) :=
  rfl

/-- Unfolding equivalence for `IsNonabelianTensorMap`. -/
@[simp, grind =]
theorem isNonabelianTensorMap_iff {φ : H →* MulAut K} {ψ : K →* MulAut H} {f : H → K → Q} :
    IsNonabelianTensorMap φ ψ f ↔
      (∀ h₁ h₂ k, f (h₁ * h₂) k = f (h₁ * h₂ * h₁⁻¹) (φ h₁ k) * f h₁ k) ∧
        (∀ h k₁ k₂, f h (k₁ * k₂) = f h k₁ * f (ψ k₁ h) (k₁ * k₂ * k₁⁻¹)) :=
  Iff.rfl

namespace IsNonabelianTensorMap

variable {φ : H →* MulAut K} {ψ : K →* MulAut H} {f : H → K → Q}

/-- Left crossed-multiplicativity law of a non-abelian tensor map. -/
theorem map_mul_left (hf : IsNonabelianTensorMap φ ψ f) (h₁ h₂ : H) (k : K) :
    f (h₁ * h₂) k = f (h₁ * h₂ * h₁⁻¹) (φ h₁ k) * f h₁ k :=
  hf.1 h₁ h₂ k

/-- Right crossed-multiplicativity law of a non-abelian tensor map. -/
theorem map_mul_right (hf : IsNonabelianTensorMap φ ψ f) (h : H) (k₁ k₂ : K) :
    f h (k₁ * k₂) = f h k₁ * f (ψ k₁ h) (k₁ * k₂ * k₁⁻¹) :=
  hf.2 h k₁ k₂

/-- Identity annihilation in the first variable: $f(1, k) = 1$. -/
theorem map_one_left (hf : IsNonabelianTensorMap φ ψ f) (k : K) : f 1 k = 1 := by
  have h1 := hf.map_mul_left 1 1 k
  simp only [mul_one, inv_one, map_one, MulAut.one_apply] at h1
  exact left_eq_mul.mp h1

/-- Identity annihilation in the second variable: $f(h, 1) = 1$. -/
theorem map_one_right (hf : IsNonabelianTensorMap φ ψ f) (h : H) : f h 1 = 1 := by
  have h1 := hf.map_mul_right h 1 1
  simp only [mul_one, inv_one, map_one, MulAut.one_apply] at h1
  exact left_eq_mul.mp h1

/-- Left-inverse rule $f(h^{-1}, k) = f(h, \varphi(h^{-1})(k))^{-1}$. -/
theorem map_inv_left (hf : IsNonabelianTensorMap φ ψ f) (h : H) (k : K) :
    f h⁻¹ k = (f h (φ h⁻¹ k))⁻¹ := by
  have h1 := hf.map_mul_left h h⁻¹ (φ h⁻¹ k)
  rw [mul_inv_cancel, hf.map_one_left, one_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, MulAut.one_apply] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- Right-inverse rule $f(h, k^{-1}) = f(\psi(k^{-1})(h), k)^{-1}$. -/
theorem map_inv_right (hf : IsNonabelianTensorMap φ ψ f) (h : H) (k : K) :
    f h k⁻¹ = (f (ψ k⁻¹ h) k)⁻¹ := by
  have h1 := hf.map_mul_right h k⁻¹ k
  rw [inv_mul_cancel, hf.map_one_right, inv_inv, one_mul] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- Post-composition with a group homomorphism preserves `IsNonabelianTensorMap`. -/
theorem comp_monoidHom {Q' : Type*} [Group Q'] (hf : IsNonabelianTensorMap φ ψ f) (g : Q →* Q') :
    IsNonabelianTensorMap φ ψ (fun h k ↦ g (f h k)) :=
  ⟨fun h₁ h₂ k ↦ by dsimp only; rw [hf.map_mul_left, map_mul],
   fun h k₁ k₂ ↦ by dsimp only; rw [hf.map_mul_right, map_mul]⟩

end IsNonabelianTensorMap

end TensorMap

section Presentation

variable {H K : Type*} [Group H] [Group K]

/-- Generating set of relators in $\mathrm{FreeGroup}(H \times K)$ defining the non-abelian tensor
product $H \otimes K$: the left and right crossed-multiplicativity relations. -/
def nonabelianTensorRelSet (φ : H →* MulAut K) (ψ : K →* MulAut H) : Set (FreeGroup (H × K)) :=
  {x | ∃ h₁ h₂ : H, ∃ k : K,
      x = FreeGroup.of (h₁ * h₂, k) *
        (FreeGroup.of (h₁ * h₂ * h₁⁻¹, φ h₁ k) * FreeGroup.of (h₁, k))⁻¹} ∪
    {x | ∃ h : H, ∃ k₁ k₂ : K,
      x = FreeGroup.of (h, k₁ * k₂) *
        (FreeGroup.of (h, k₁) * FreeGroup.of (ψ k₁ h, k₁ * k₂ * k₁⁻¹))⁻¹}

/-- Definitional equality for `nonabelianTensorRelSet`. -/
lemma nonabelianTensorRelSet_def (φ : H →* MulAut K) (ψ : K →* MulAut H) :
    nonabelianTensorRelSet φ ψ =
      ({x | ∃ h₁ h₂ : H, ∃ k : K,
          x = FreeGroup.of (h₁ * h₂, k) *
            (FreeGroup.of (h₁ * h₂ * h₁⁻¹, φ h₁ k) * FreeGroup.of (h₁, k))⁻¹} ∪
        {x | ∃ h : H, ∃ k₁ k₂ : K,
          x = FreeGroup.of (h, k₁ * k₂) *
            (FreeGroup.of (h, k₁) * FreeGroup.of (ψ k₁ h, k₁ * k₂ * k₁⁻¹))⁻¹}) :=
  rfl

/-- Membership characterization for `nonabelianTensorRelSet φ ψ`. -/
@[simp, grind =]
theorem mem_nonabelianTensorRelSet_iff {φ : H →* MulAut K} {ψ : K →* MulAut H}
    {x : FreeGroup (H × K)} :
    x ∈ nonabelianTensorRelSet φ ψ ↔
      (∃ h₁ h₂ : H, ∃ k : K,
        x = FreeGroup.of (h₁ * h₂, k) *
          (FreeGroup.of (h₁ * h₂ * h₁⁻¹, φ h₁ k) * FreeGroup.of (h₁, k))⁻¹) ∨
      (∃ h : H, ∃ k₁ k₂ : K,
        x = FreeGroup.of (h, k₁ * k₂) *
          (FreeGroup.of (h, k₁) * FreeGroup.of (ψ k₁ h, k₁ * k₂ * k₁⁻¹))⁻¹) :=
  Iff.rfl

/-- Normal closure of `nonabelianTensorRelSet φ ψ` in $\mathrm{FreeGroup}(H \times K)$. -/
def nonabelianTensorRelSubgroup (φ : H →* MulAut K) (ψ : K →* MulAut H) :
    Subgroup (FreeGroup (H × K)) :=
  Subgroup.normalClosure (nonabelianTensorRelSet φ ψ)

/-- Definitional equality for `nonabelianTensorRelSubgroup`. -/
lemma nonabelianTensorRelSubgroup_def (φ : H →* MulAut K) (ψ : K →* MulAut H) :
    nonabelianTensorRelSubgroup φ ψ = Subgroup.normalClosure (nonabelianTensorRelSet φ ψ) :=
  rfl

/-- Normality of `nonabelianTensorRelSubgroup φ ψ` in $\mathrm{FreeGroup}(H \times K)$. -/
instance instNormalNonabelianTensorRelSubgroup (φ : H →* MulAut K) (ψ : K →* MulAut H) :
    (nonabelianTensorRelSubgroup φ ψ).Normal :=
  Subgroup.normalClosure_normal

/-- The **Brown–Loday non-abelian tensor product** $H \otimes K$ of two groups equipped with
actions `φ : H →* MulAut K` and `ψ : K →* MulAut H`. -/
def NonabelianTensorProduct (φ : H →* MulAut K) (ψ : K →* MulAut H) : Type _ :=
  FreeGroup (H × K) ⧸ nonabelianTensorRelSubgroup φ ψ
deriving Group

end Presentation

namespace NonabelianTensorProduct

section Universal

variable {H K Q : Type*} [Group H] [Group K] [Group Q]
variable {φ : H →* MulAut K} {ψ : K →* MulAut H}

/-- Canonical quotient homomorphism $\mathrm{FreeGroup}(H \times K) \to_* H \otimes K$. -/
def mkHom (φ : H →* MulAut K) (ψ : K →* MulAut H) :
    FreeGroup (H × K) →* NonabelianTensorProduct φ ψ :=
  QuotientGroup.mk' (nonabelianTensorRelSubgroup φ ψ)

/-- Definitional equality for `mkHom`. -/
lemma mkHom_def :
    mkHom φ ψ = QuotientGroup.mk' (nonabelianTensorRelSubgroup φ ψ) :=
  rfl

/-- Pure tensor generator $h \otimes k \in H \otimes K$. -/
def tprod (φ : H →* MulAut K) (ψ : K →* MulAut H) (h : H) (k : K) :
    NonabelianTensorProduct φ ψ :=
  QuotientGroup.mk (s := nonabelianTensorRelSubgroup φ ψ) (FreeGroup.of (h, k))

/-- Definitional equality for `tprod`. -/
lemma tprod_def (h : H) (k : K) :
    tprod φ ψ h k =
      QuotientGroup.mk (s := nonabelianTensorRelSubgroup φ ψ) (FreeGroup.of (h, k)) :=
  rfl

@[simp, grind =]
theorem mkHom_of (h : H) (k : K) : mkHom φ ψ (FreeGroup.of (h, k)) = tprod φ ψ h k :=
  rfl

/-- Left crossed-multiplicativity in $H \otimes K$:
$(h_1 h_2) \otimes k = ((h_1 h_2 h_1^{-1}) \otimes \varphi(h_1)(k))\,(h_1 \otimes k)$. -/
theorem tprod_mul_left (h₁ h₂ : H) (k : K) :
    tprod φ ψ (h₁ * h₂) k = tprod φ ψ (h₁ * h₂ * h₁⁻¹) (φ h₁ k) * tprod φ ψ h₁ k := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk (s := nonabelianTensorRelSubgroup φ ψ)
    (FreeGroup.of (h₁ * h₂, k) *
      (FreeGroup.of (h₁ * h₂ * h₁⁻¹, φ h₁ k) * FreeGroup.of (h₁, k))⁻¹) = 1
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inl ⟨h₁, h₂, k, rfl⟩))

/-- Right crossed-multiplicativity in $H \otimes K$:
$h \otimes (k_1 k_2) = (h \otimes k_1)\,(\psi(k_1)(h) \otimes (k_1 k_2 k_1^{-1}))$. -/
theorem tprod_mul_right (h : H) (k₁ k₂ : K) :
    tprod φ ψ h (k₁ * k₂) = tprod φ ψ h k₁ * tprod φ ψ (ψ k₁ h) (k₁ * k₂ * k₁⁻¹) := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk (s := nonabelianTensorRelSubgroup φ ψ)
    (FreeGroup.of (h, k₁ * k₂) *
      (FreeGroup.of (h, k₁) * FreeGroup.of (ψ k₁ h, k₁ * k₂ * k₁⁻¹))⁻¹) = 1
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr ⟨h, k₁, k₂, rfl⟩))

/-- The canonical pairing `(h, k) ↦ tprod φ ψ h k` is a non-abelian tensor map. -/
theorem isNonabelianTensorMap_tprod : IsNonabelianTensorMap φ ψ (tprod φ ψ) :=
  ⟨tprod_mul_left, tprod_mul_right⟩

@[simp, grind =]
theorem tprod_one_left (k : K) : tprod φ ψ 1 k = 1 :=
  isNonabelianTensorMap_tprod.map_one_left k

@[simp, grind =]
theorem tprod_one_right (h : H) : tprod φ ψ h 1 = 1 :=
  isNonabelianTensorMap_tprod.map_one_right h

/-- Left-inverse rule in $H \otimes K$:
$h^{-1} \otimes k = (h \otimes \varphi(h^{-1})(k))^{-1}$. -/
theorem tprod_inv_left (h : H) (k : K) :
    tprod φ ψ h⁻¹ k = (tprod φ ψ h (φ h⁻¹ k))⁻¹ :=
  isNonabelianTensorMap_tprod.map_inv_left h k

/-- Right-inverse rule in $H \otimes K$:
$h \otimes k^{-1} = (\psi(k^{-1})(h) \otimes k)^{-1}$. -/
theorem tprod_inv_right (h : H) (k : K) :
    tprod φ ψ h k⁻¹ = (tprod φ ψ (ψ k⁻¹ h) k)⁻¹ :=
  isNonabelianTensorMap_tprod.map_inv_right h k

/-- Every non-abelian tensor map annihilates `nonabelianTensorRelSubgroup φ ψ`. -/
theorem relSubgroup_le_ker_lift {f : H → K → Q} (hf : IsNonabelianTensorMap φ ψ f) :
    nonabelianTensorRelSubgroup φ ψ ≤ (FreeGroup.lift (fun p : H × K ↦ f p.1 p.2)).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro x (⟨h₁, h₂, k, rfl⟩ | ⟨h, k₁, k₂, rfl⟩)
  · change FreeGroup.lift (fun p : H × K ↦ f p.1 p.2) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (hf.map_mul_left h₁ h₂ k)
  · change FreeGroup.lift (fun p : H × K ↦ f p.1 p.2) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (hf.map_mul_right h k₁ k₂)

/-- Universal property of $H \otimes K$: any `IsNonabelianTensorMap φ ψ f` descends to a group
homomorphism `NonabelianTensorProduct φ ψ →* Q`. -/
def lift (f : H → K → Q) (hf : IsNonabelianTensorMap φ ψ f) :
    NonabelianTensorProduct φ ψ →* Q :=
  QuotientGroup.lift (nonabelianTensorRelSubgroup φ ψ)
    (FreeGroup.lift (fun p : H × K ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf)

/-- Definitional equality for `lift`. -/
lemma lift_def (f : H → K → Q) (hf : IsNonabelianTensorMap φ ψ f) :
    lift f hf =
      QuotientGroup.lift (nonabelianTensorRelSubgroup φ ψ)
        (FreeGroup.lift (fun p : H × K ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf) :=
  rfl

/-- Evaluation of `lift f hf` on a pure tensor $h \otimes k$. -/
@[simp, grind =]
theorem lift_tprod (f : H → K → Q) (hf : IsNonabelianTensorMap φ ψ f) (h : H) (k : K) :
    lift f hf (tprod φ ψ h k) = f h k := by
  change QuotientGroup.lift (nonabelianTensorRelSubgroup φ ψ)
    (FreeGroup.lift (fun p : H × K ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf)
    (QuotientGroup.mk (FreeGroup.of (h, k))) = f h k
  rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of $H \otimes K$ agree if they agree on all pure tensors
$h \otimes k$. -/
@[ext]
theorem hom_ext {Φ Ψ : NonabelianTensorProduct φ ψ →* Q}
    (h : ∀ (h₀ : H) (k₀ : K), Φ (tprod φ ψ h₀ k₀) = Ψ (tprod φ ψ h₀ k₀)) : Φ = Ψ := by
  ext x
  refine QuotientGroup.induction_on x fun z ↦ ?_
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (Φ.comp (mkHom φ ψ)) (Ψ.comp (mkHom φ ψ)) fun p ↦ h p.1 p.2) z

/-- Extensionality equivalence for group homomorphisms out of $H \otimes K$. -/
theorem hom_eq_iff {Φ Ψ : NonabelianTensorProduct φ ψ →* Q} :
    Φ = Ψ ↔ ∀ (h : H) (k : K), Φ (tprod φ ψ h k) = Ψ (tprod φ ψ h k) :=
  ⟨fun hxy h k ↦ by rw [hxy], hom_ext⟩

/-- Uniqueness of the universal lift out of $H \otimes K$. -/
theorem lift_unique {f : H → K → Q} (hf : IsNonabelianTensorMap φ ψ f)
    {Φ : NonabelianTensorProduct φ ψ →* Q} (hΦ : ∀ h k, Φ (tprod φ ψ h k) = f h k) :
    Φ = lift f hf :=
  hom_ext fun h k ↦ by rw [hΦ, lift_tprod]

/-- Pre-composing a group homomorphism out of $H \otimes K$ with `tprod` yields a non-abelian
tensor map. -/
theorem isNonabelianTensorMap_comp_tprod (Φ : NonabelianTensorProduct φ ψ →* Q) :
    IsNonabelianTensorMap φ ψ (fun h k ↦ Φ (tprod φ ψ h k)) :=
  isNonabelianTensorMap_tprod.comp_monoidHom Φ

/-- Equivalence between group homomorphisms `(NonabelianTensorProduct φ ψ →* Q)` and
non-abelian tensor maps `H → K → Q`. -/
def liftEquiv :
    (NonabelianTensorProduct φ ψ →* Q) ≃ {f : H → K → Q // IsNonabelianTensorMap φ ψ f} where
  toFun Φ := ⟨fun h k ↦ Φ (tprod φ ψ h k), isNonabelianTensorMap_comp_tprod Φ⟩
  invFun f := lift f.val f.property
  left_inv Φ := (lift_unique (isNonabelianTensorMap_comp_tprod Φ) fun _ _ ↦ rfl).symm
  right_inv f := Subtype.ext <| funext₂ fun h k ↦ lift_tprod f.val f.property h k

@[simp, grind =]
theorem liftEquiv_apply_coe (Φ : NonabelianTensorProduct φ ψ →* Q) (h : H) (k : K) :
    (liftEquiv Φ : H → K → Q) h k = Φ (tprod φ ψ h k) :=
  rfl

/-- Explicit subtype value of `liftEquiv Φ`. -/
theorem liftEquiv_apply (Φ : NonabelianTensorProduct φ ψ →* Q) :
    liftEquiv Φ = ⟨fun h k ↦ Φ (tprod φ ψ h k), isNonabelianTensorMap_comp_tprod Φ⟩ :=
  rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (f : {f : H → K → Q // IsNonabelianTensorMap φ ψ f}) :
    liftEquiv.symm f = lift f.val f.property :=
  rfl

/-- Induction principle on `NonabelianTensorProduct φ ψ` via pure tensors `tprod φ ψ h k`. -/
theorem induction_on {P : NonabelianTensorProduct φ ψ → Prop}
    (x : NonabelianTensorProduct φ ψ)
    (hone : P 1)
    (htprod : ∀ h k, P (tprod φ ψ h k))
    (hinv : ∀ h k, P (tprod φ ψ h k) → P (tprod φ ψ h k)⁻¹)
    (hmul : ∀ x y, P x → P y → P (x * y)) : P x := by
  refine QuotientGroup.induction_on x fun z ↦ ?_
  change P (mkHom φ ψ z)
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]
    exact hone
  · rintro ⟨h, k⟩
    exact htprod h k
  · rintro ⟨h, k⟩ ih
    rw [map_inv]
    exact hinv h k ih
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]
    exact hmul (mkHom φ ψ z₁) (mkHom φ ψ z₂) ih₁ ih₂

/-- Any subgroup of `NonabelianTensorProduct φ ψ` containing all pure tensors `tprod φ ψ h k`
equals `⊤`. -/
theorem eq_top_of_forall_tprod_mem {S : Subgroup (NonabelianTensorProduct φ ψ)}
    (hS : ∀ h k, tprod φ ψ h k ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact induction_on x S.one_mem hS (fun _ _ hx ↦ S.inv_mem hx) fun _ _ hx hy ↦ S.mul_mem hx hy

end Universal

section Functoriality

variable {H₁ K₁ H₂ K₂ : Type*} [Group H₁] [Group K₁] [Group H₂] [Group K₂]
variable {φ₁ : H₁ →* MulAut K₁} {ψ₁ : K₁ →* MulAut H₁}
variable {φ₂ : H₂ →* MulAut K₂} {ψ₂ : K₂ →* MulAut H₂}

/-- Pulling back `tprod` along an equivariant pair of homomorphisms `(α, β)` yields a non-abelian
tensor map $H_1 \to K_1 \to (H_2 \otimes K_2)$. -/
theorem isNonabelianTensorMap_tprod_comp (α : H₁ →* H₂) (β : K₁ →* K₂)
    (hα : ∀ h k, β (φ₁ h k) = φ₂ (α h) (β k))
    (hβ : ∀ k h, α (ψ₁ k h) = ψ₂ (β k) (α h)) :
    IsNonabelianTensorMap φ₁ ψ₁ (fun h k ↦ tprod φ₂ ψ₂ (α h) (β k)) :=
  ⟨fun h₁ h₂ k ↦ by
    dsimp only
    rw [map_mul α h₁ h₂, tprod_mul_left, map_mul α, map_mul α, map_inv α, hα],
   fun h k₁ k₂ ↦ by
    dsimp only
    rw [map_mul β k₁ k₂, tprod_mul_right, hβ, map_mul β, map_mul β, map_inv β]⟩

/-- Functorial group homomorphism $H_1 \otimes K_1 \to_* H_2 \otimes K_2$ induced by an
equivariant pair of homomorphisms $\alpha : H_1 \to_* H_2$ and $\beta : K_1 \to_* K_2$. -/
def map (α : H₁ →* H₂) (β : K₁ →* K₂)
    (hα : ∀ h k, β (φ₁ h k) = φ₂ (α h) (β k))
    (hβ : ∀ k h, α (ψ₁ k h) = ψ₂ (β k) (α h)) :
    NonabelianTensorProduct φ₁ ψ₁ →* NonabelianTensorProduct φ₂ ψ₂ :=
  lift (fun h k ↦ tprod φ₂ ψ₂ (α h) (β k)) (isNonabelianTensorMap_tprod_comp α β hα hβ)

/-- Definitional equality for `map`. -/
lemma map_def (α : H₁ →* H₂) (β : K₁ →* K₂)
    (hα : ∀ h k, β (φ₁ h k) = φ₂ (α h) (β k))
    (hβ : ∀ k h, α (ψ₁ k h) = ψ₂ (β k) (α h)) :
    map α β hα hβ =
      lift (fun h k ↦ tprod φ₂ ψ₂ (α h) (β k)) (isNonabelianTensorMap_tprod_comp α β hα hβ) :=
  rfl

@[simp, grind =]
theorem map_tprod (α : H₁ →* H₂) (β : K₁ →* K₂)
    (hα : ∀ h k, β (φ₁ h k) = φ₂ (α h) (β k))
    (hβ : ∀ k h, α (ψ₁ k h) = ψ₂ (β k) (α h)) (h : H₁) (k : K₁) :
    map α β hα hβ (tprod φ₁ ψ₁ h k) = tprod φ₂ ψ₂ (α h) (β k) :=
  lift_tprod _ _ h k

@[simp]
theorem map_id :
    map (MonoidHom.id H₁) (MonoidHom.id K₁) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) =
      MonoidHom.id (NonabelianTensorProduct φ₁ ψ₁) := by
  ext h k
  simp

/-- Functoriality of `map` with respect to composition of equivariant homomorphism pairs. -/
theorem map_comp {H₃ K₃ : Type*} [Group H₃] [Group K₃]
    {φ₃ : H₃ →* MulAut K₃} {ψ₃ : K₃ →* MulAut H₃}
    (α₂ : H₂ →* H₃) (β₂ : K₂ →* K₃)
    (hα₂ : ∀ h k, β₂ (φ₂ h k) = φ₃ (α₂ h) (β₂ k))
    (hβ₂ : ∀ k h, α₂ (ψ₂ k h) = ψ₃ (β₂ k) (α₂ h))
    (α₁ : H₁ →* H₂) (β₁ : K₁ →* K₂)
    (hα₁ : ∀ h k, β₁ (φ₁ h k) = φ₂ (α₁ h) (β₁ k))
    (hβ₁ : ∀ k h, α₁ (ψ₁ k h) = ψ₂ (β₁ k) (α₁ h)) :
    map (α₂.comp α₁) (β₂.comp β₁)
        (fun h k ↦ by dsimp only [MonoidHom.comp_apply]; rw [hα₁, hα₂])
        (fun k h ↦ by dsimp only [MonoidHom.comp_apply]; rw [hβ₁, hβ₂]) =
      (map α₂ β₂ hα₂ hβ₂).comp (map α₁ β₁ hα₁ hβ₁) := by
  ext h k
  simp

@[simp]
theorem map_comp_apply {H₃ K₃ : Type*} [Group H₃] [Group K₃]
    {φ₃ : H₃ →* MulAut K₃} {ψ₃ : K₃ →* MulAut H₃}
    (α₂ : H₂ →* H₃) (β₂ : K₂ →* K₃)
    (hα₂ : ∀ h k, β₂ (φ₂ h k) = φ₃ (α₂ h) (β₂ k))
    (hβ₂ : ∀ k h, α₂ (ψ₂ k h) = ψ₃ (β₂ k) (α₂ h))
    (α₁ : H₁ →* H₂) (β₁ : K₁ →* K₂)
    (hα₁ : ∀ h k, β₁ (φ₁ h k) = φ₂ (α₁ h) (β₁ k))
    (hβ₁ : ∀ k h, α₁ (ψ₁ k h) = ψ₂ (β₁ k) (α₁ h))
    (x : NonabelianTensorProduct φ₁ ψ₁) :
    map α₂ β₂ hα₂ hβ₂ (map α₁ β₁ hα₁ hβ₁ x) =
      map (α₂.comp α₁) (β₂.comp β₁)
        (fun h k ↦ by dsimp only [MonoidHom.comp_apply]; rw [hα₁, hα₂])
        (fun k h ↦ by dsimp only [MonoidHom.comp_apply]; rw [hβ₁, hβ₂]) x :=
  (DFunLike.congr_fun (map_comp α₂ β₂ hα₂ hβ₂ α₁ β₁ hα₁ hβ₁) x).symm

end Functoriality

section ActionsAndBoundaries

variable {H K : Type*} [Group H] [Group K]

/-- Tensor-map property for the left conjugation action of `h₀ : H` on $H \otimes K$. -/
theorem isNonabelianTensorMap_actionLeft {φ : H →* MulAut K} {ψ : K →* MulAut H}
    [IsCompatibleActionPair φ ψ] (h₀ : H) :
    IsNonabelianTensorMap φ ψ (fun h k ↦ tprod φ ψ (h₀ * h * h₀⁻¹) (φ h₀ k)) :=
  ⟨fun h₁ h₂ k ↦ by
    dsimp only
    have hmul : h₀ * (h₁ * h₂) * h₀⁻¹ = (h₀ * h₁ * h₀⁻¹) * (h₀ * h₂ * h₀⁻¹) := by group
    have hconj : (h₀ * h₁ * h₀⁻¹) * (h₀ * h₂ * h₀⁻¹) * (h₀ * h₁ * h₀⁻¹)⁻¹ =
        h₀ * (h₁ * h₂ * h₁⁻¹) * h₀⁻¹ := by group
    have hact : φ (h₀ * h₁ * h₀⁻¹) (φ h₀ k) = φ (h₀ * h₁) k := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    rw [hmul, tprod_mul_left, hconj, hact, map_mul, MulAut.mul_apply],
   fun h k₁ k₂ ↦ by
    dsimp only
    rw [map_mul (φ h₀), tprod_mul_right, IsCompatibleActionPair.compat_left,
      map_mul (φ h₀), map_mul (φ h₀), map_inv (φ h₀)]⟩

/-- Tensor-map property for the right conjugation action of `k₀ : K` on $H \otimes K$. -/
theorem isNonabelianTensorMap_actionRight {φ : H →* MulAut K} {ψ : K →* MulAut H}
    [IsCompatibleActionPair φ ψ] (k₀ : K) :
    IsNonabelianTensorMap φ ψ (fun h k ↦ tprod φ ψ (ψ k₀ h) (k₀ * k * k₀⁻¹)) :=
  ⟨fun h₁ h₂ k ↦ by
    dsimp only
    rw [map_mul (ψ k₀), tprod_mul_left, IsCompatibleActionPair.compat_right,
      map_mul (ψ k₀), map_mul (ψ k₀), map_inv (ψ k₀)],
   fun h k₁ k₂ ↦ by
    dsimp only
    have hmul : k₀ * (k₁ * k₂) * k₀⁻¹ = (k₀ * k₁ * k₀⁻¹) * (k₀ * k₂ * k₀⁻¹) := by group
    have hconj : (k₀ * k₁ * k₀⁻¹) * (k₀ * k₂ * k₀⁻¹) * (k₀ * k₁ * k₀⁻¹)⁻¹ =
        k₀ * (k₁ * k₂ * k₁⁻¹) * k₀⁻¹ := by group
    have hact : ψ (k₀ * k₁ * k₀⁻¹) (ψ k₀ h) = ψ (k₀ * k₁) h := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    rw [hmul, tprod_mul_right, hconj, hact, map_mul, MulAut.mul_apply]⟩

/-- Left action of $H$ on $H \otimes K$ as a homomorphism $H \to_* \mathrm{MulAut}(H \otimes K)$,
acting on pure tensors by $h_0 \cdot (h \otimes k) = (h_0 h h_0^{-1}) \otimes \varphi(h_0)(k)$. -/
def actionLeft (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ] :
    H →* MulAut (NonabelianTensorProduct φ ψ) where
  toFun h₀ :=
    let act (x : H) := lift (fun h k ↦ tprod φ ψ (x * h * x⁻¹) (φ x k))
      (isNonabelianTensorMap_actionLeft x)
    { toFun := act h₀
      invFun := act h₀⁻¹
      left_inv t := DFunLike.congr_fun (hom_ext (Φ := (act h₀⁻¹).comp (act h₀))
        (Ψ := MonoidHom.id _) fun h k ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, act, lift_tprod,
          ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
        congr 1; group) t
      right_inv t := DFunLike.congr_fun (hom_ext (Φ := (act h₀).comp (act h₀⁻¹))
        (Ψ := MonoidHom.id _) fun h k ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, act, lift_tprod,
          ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        congr 1; group) t
      map_mul' := map_mul (act h₀) }
  map_one' := by
    ext t
    change lift _ (isNonabelianTensorMap_actionLeft 1) t = MonoidHom.id _ t
    exact DFunLike.congr_fun (hom_ext fun h k ↦ by
      simp only [lift_tprod, one_mul, inv_one, mul_one, map_one, MulAut.one_apply,
        MonoidHom.id_apply]) t
  map_mul' h₁ h₂ := by
    ext t
    change lift _ (isNonabelianTensorMap_actionLeft (h₁ * h₂)) t =
      ((lift _ (isNonabelianTensorMap_actionLeft h₁)).comp
        (lift _ (isNonabelianTensorMap_actionLeft h₂))) t
    exact DFunLike.congr_fun (hom_ext fun h k ↦ by
      simp only [MonoidHom.comp_apply, lift_tprod, map_mul, MulAut.mul_apply]
      congr 1; group) t

/-- Definitional equality for `actionLeft` as a monoid homomorphism on $H \otimes K$. -/
lemma actionLeft_def (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ]
    (h₀ : H) :
    (actionLeft φ ψ h₀).toMonoidHom =
      lift (fun h k ↦ tprod φ ψ (h₀ * h * h₀⁻¹) (φ h₀ k)) (isNonabelianTensorMap_actionLeft h₀) :=
  rfl

/-- Right action of $K$ on $H \otimes K$ as a homomorphism $K \to_* \mathrm{MulAut}(H \otimes K)$,
acting on pure tensors by $k_0 \cdot (h \otimes k) = \psi(k_0)(h) \otimes (k_0 k k_0^{-1})$. -/
def actionRight (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ] :
    K →* MulAut (NonabelianTensorProduct φ ψ) where
  toFun k₀ :=
    let act (y : K) := lift (fun h k ↦ tprod φ ψ (ψ y h) (y * k * y⁻¹))
      (isNonabelianTensorMap_actionRight y)
    { toFun := act k₀
      invFun := act k₀⁻¹
      left_inv t := DFunLike.congr_fun (hom_ext (Φ := (act k₀⁻¹).comp (act k₀))
        (Ψ := MonoidHom.id _) fun h k ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, act, lift_tprod,
          ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
        congr 1; group) t
      right_inv t := DFunLike.congr_fun (hom_ext (Φ := (act k₀).comp (act k₀⁻¹))
        (Ψ := MonoidHom.id _) fun h k ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, act, lift_tprod,
          ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        congr 1; group) t
      map_mul' := map_mul (act k₀) }
  map_one' := by
    ext t
    change lift _ (isNonabelianTensorMap_actionRight 1) t = MonoidHom.id _ t
    exact DFunLike.congr_fun (hom_ext fun h k ↦ by
      simp only [lift_tprod, map_one, MulAut.one_apply, one_mul, inv_one, mul_one,
        MonoidHom.id_apply]) t
  map_mul' k₁ k₂ := by
    ext t
    change lift _ (isNonabelianTensorMap_actionRight (k₁ * k₂)) t =
      ((lift _ (isNonabelianTensorMap_actionRight k₁)).comp
        (lift _ (isNonabelianTensorMap_actionRight k₂))) t
    exact DFunLike.congr_fun (hom_ext fun h k ↦ by
      simp only [MonoidHom.comp_apply, lift_tprod, map_mul, MulAut.mul_apply]
      congr 1; group) t

/-- Definitional equality for `actionRight` as a monoid homomorphism on $H \otimes K$. -/
lemma actionRight_def (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ]
    (k₀ : K) :
    (actionRight φ ψ k₀).toMonoidHom =
      lift (fun h k ↦ tprod φ ψ (ψ k₀ h) (k₀ * k * k₀⁻¹))
        (isNonabelianTensorMap_actionRight k₀) :=
  rfl

/-- Tensor-map property for the left boundary map `(h, k) ↦ h * (ψ k h)⁻¹`. -/
theorem isNonabelianTensorMap_boundaryLeft {φ : H →* MulAut K} {ψ : K →* MulAut H}
    [IsCompatibleActionPair φ ψ] :
    IsNonabelianTensorMap φ ψ (fun h k ↦ h * (ψ k h)⁻¹) :=
  ⟨fun h₁ h₂ k ↦ by
    dsimp only
    rw [map_mul (ψ k), IsCompatibleActionPair.compat_left h₁ h₂ k]
    group,
   fun h k₁ k₂ ↦ by
    dsimp only
    rw [map_mul, MulAut.mul_apply]
    have hc : ψ (k₁ * k₂ * k₁⁻¹) (ψ k₁ h) = ψ k₁ (ψ k₂ h) := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
    rw [hc]
    group⟩

/-- Left boundary homomorphism $\partial_H : H \otimes K \to_* H$ sending
$h \otimes k \mapsto h\,\psi(k)(h)^{-1}$. -/
def boundaryLeft (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ] :
    NonabelianTensorProduct φ ψ →* H :=
  lift (fun h k ↦ h * (ψ k h)⁻¹) isNonabelianTensorMap_boundaryLeft

/-- Definitional equality for `boundaryLeft`. -/
lemma boundaryLeft_def (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ] :
    boundaryLeft φ ψ = lift (fun h k ↦ h * (ψ k h)⁻¹) isNonabelianTensorMap_boundaryLeft :=
  rfl

/-- Tensor-map property for the right boundary map `(h, k) ↦ φ h k * k⁻¹`. -/
theorem isNonabelianTensorMap_boundaryRight {φ : H →* MulAut K} {ψ : K →* MulAut H}
    [IsCompatibleActionPair φ ψ] :
    IsNonabelianTensorMap φ ψ (fun h k ↦ φ h k * k⁻¹) :=
  ⟨fun h₁ h₂ k ↦ by
    dsimp only
    have hc : φ (h₁ * h₂ * h₁⁻¹) (φ h₁ k) = φ h₁ (φ h₂ k) := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
    rw [map_mul, MulAut.mul_apply, hc]
    group,
   fun h k₁ k₂ ↦ by
    dsimp only
    rw [map_mul (φ h), IsCompatibleActionPair.compat_right k₁ k₂ h]
    group⟩

/-- Right boundary homomorphism $\partial_K : H \otimes K \to_* K$ sending
$h \otimes k \mapsto \varphi(h)(k)\,k^{-1}$. -/
def boundaryRight (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ] :
    NonabelianTensorProduct φ ψ →* K :=
  lift (fun h k ↦ φ h k * k⁻¹) isNonabelianTensorMap_boundaryRight

/-- Definitional equality for `boundaryRight`. -/
lemma boundaryRight_def (φ : H →* MulAut K) (ψ : K →* MulAut H) [IsCompatibleActionPair φ ψ] :
    boundaryRight φ ψ = lift (fun h k ↦ φ h k * k⁻¹) isNonabelianTensorMap_boundaryRight :=
  rfl

variable {φ : H →* MulAut K} {ψ : K →* MulAut H} [IsCompatibleActionPair φ ψ]

@[simp, grind =]
theorem actionLeft_tprod (h₀ h : H) (k : K) :
    actionLeft φ ψ h₀ (tprod φ ψ h k) = tprod φ ψ (h₀ * h * h₀⁻¹) (φ h₀ k) :=
  (DFunLike.congr_fun (actionLeft_def φ ψ h₀) (tprod φ ψ h k)).trans (lift_tprod _ _ h k)

@[simp, grind =]
theorem actionRight_tprod (k₀ : K) (h : H) (k : K) :
    actionRight φ ψ k₀ (tprod φ ψ h k) = tprod φ ψ (ψ k₀ h) (k₀ * k * k₀⁻¹) :=
  (DFunLike.congr_fun (actionRight_def φ ψ k₀) (tprod φ ψ h k)).trans (lift_tprod _ _ h k)

@[simp, grind =]
theorem boundaryLeft_tprod (h : H) (k : K) :
    boundaryLeft φ ψ (tprod φ ψ h k) = h * (ψ k h)⁻¹ :=
  lift_tprod (φ := φ) (ψ := ψ) (fun h k ↦ h * (ψ k h)⁻¹) _ h k

@[simp, grind =]
theorem boundaryRight_tprod (h : H) (k : K) :
    boundaryRight φ ψ (tprod φ ψ h k) = φ h k * k⁻¹ :=
  lift_tprod (φ := φ) (ψ := ψ) (fun h k ↦ φ h k * k⁻¹) _ h k

/-- Conjugation equivariance of `boundaryLeft` with respect to `actionLeft`. -/
theorem boundaryLeft_actionLeft (h₀ : H) (t : NonabelianTensorProduct φ ψ) :
    boundaryLeft φ ψ (actionLeft φ ψ h₀ t) = h₀ * boundaryLeft φ ψ t * h₀⁻¹ := by
  change (boundaryLeft φ ψ).comp (actionLeft φ ψ h₀).toMonoidHom t =
    (MulAut.conj h₀).toMonoidHom.comp (boundaryLeft φ ψ) t
  congr 1
  ext h k
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change boundaryLeft φ ψ (actionLeft φ ψ h₀ (tprod φ ψ h k)) =
    h₀ * boundaryLeft φ ψ (tprod φ ψ h k) * h₀⁻¹
  rw [actionLeft_tprod, boundaryLeft_tprod, boundaryLeft_tprod,
    IsCompatibleActionPair.compat_left]
  group

/-- Conjugation equivariance of `boundaryRight` with respect to `actionRight`. -/
theorem boundaryRight_actionRight (k₀ : K) (t : NonabelianTensorProduct φ ψ) :
    boundaryRight φ ψ (actionRight φ ψ k₀ t) = k₀ * boundaryRight φ ψ t * k₀⁻¹ := by
  change (boundaryRight φ ψ).comp (actionRight φ ψ k₀).toMonoidHom t =
    (MulAut.conj k₀).toMonoidHom.comp (boundaryRight φ ψ) t
  congr 1
  ext h k
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change boundaryRight φ ψ (actionRight φ ψ k₀ (tprod φ ψ h k)) =
    k₀ * boundaryRight φ ψ (tprod φ ψ h k) * k₀⁻¹
  rw [actionRight_tprod, boundaryRight_tprod, boundaryRight_tprod,
    IsCompatibleActionPair.compat_right]
  group

private lemma actionLeft_actionRight_comm_tprod (h₁ : H) (k₁ : K)
    (w : NonabelianTensorProduct φ ψ) :
    actionLeft φ ψ h₁ (actionRight φ ψ k₁ w) * tprod φ ψ h₁ k₁ =
      tprod φ ψ h₁ k₁ * actionRight φ ψ k₁ (actionLeft φ ψ h₁ w) := by
  have hhom :
      ((actionLeft φ ψ h₁).toMonoidHom.comp (actionRight φ ψ k₁).toMonoidHom) =
        ((MulAut.conj (tprod φ ψ h₁ k₁)).toMonoidHom.comp
          ((actionRight φ ψ k₁).toMonoidHom.comp (actionLeft φ ψ h₁).toMonoidHom)) := by
    refine hom_ext fun a b ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      actionRight_tprod, actionLeft_tprod]
    have h_exp1 :
        tprod φ ψ (h₁ * a) (k₁ * b) =
          tprod φ ψ (h₁ * a * h₁⁻¹) (φ h₁ k₁) *
            (tprod φ ψ (h₁ * ψ k₁ a * h₁⁻¹) (φ h₁ (k₁ * b * k₁⁻¹)) *
            (tprod φ ψ h₁ k₁ * tprod φ ψ (ψ k₁ h₁) (k₁ * b * k₁⁻¹))) := by
      rw [tprod_mul_left h₁ a (k₁ * b), map_mul (φ h₁),
        tprod_mul_right (h₁ * a * h₁⁻¹) (φ h₁ k₁) (φ h₁ b),
        tprod_mul_right h₁ k₁ b, IsCompatibleActionPair.compat_left, map_mul (φ h₁),
        map_mul (φ h₁), map_inv (φ h₁), mul_assoc]
    have h_exp2 :
        tprod φ ψ (h₁ * a) (k₁ * b) =
          tprod φ ψ (h₁ * a * h₁⁻¹) (φ h₁ k₁) *
            ((tprod φ ψ h₁ k₁ * tprod φ ψ (ψ k₁ (h₁ * a * h₁⁻¹)) (k₁ * φ h₁ b * k₁⁻¹)) *
            tprod φ ψ (ψ k₁ h₁) (k₁ * b * k₁⁻¹)) := by
      rw [tprod_mul_right (h₁ * a) k₁ b, tprod_mul_left h₁ a k₁, map_mul (ψ k₁),
        tprod_mul_left (ψ k₁ h₁) (ψ k₁ a) (k₁ * b * k₁⁻¹),
        IsCompatibleActionPair.compat_right]
      have hconj : ψ k₁ h₁ * ψ k₁ a * (ψ k₁ h₁)⁻¹ = ψ k₁ (h₁ * a * h₁⁻¹) := by
        simp only [map_mul, map_inv]
      rw [hconj]
      simp only [mul_assoc]
    have heq :
        tprod φ ψ (h₁ * a * h₁⁻¹) (φ h₁ k₁) *
          (tprod φ ψ (h₁ * ψ k₁ a * h₁⁻¹) (φ h₁ (k₁ * b * k₁⁻¹)) * tprod φ ψ h₁ k₁) *
            tprod φ ψ (ψ k₁ h₁) (k₁ * b * k₁⁻¹) =
        tprod φ ψ (h₁ * a * h₁⁻¹) (φ h₁ k₁) *
          (tprod φ ψ h₁ k₁ * tprod φ ψ (ψ k₁ (h₁ * a * h₁⁻¹)) (k₁ * φ h₁ b * k₁⁻¹)) *
            tprod φ ψ (ψ k₁ h₁) (k₁ * b * k₁⁻¹) := by
      simpa only [mul_assoc] using h_exp1.symm.trans h_exp2
    have heq' := mul_left_cancel (mul_right_cancel heq)
    exact eq_mul_inv_iff_mul_eq.mpr heq'
  have happ := DFunLike.congr_fun hhom w
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at happ
  exact eq_mul_inv_iff_mul_eq.mp happ

private lemma actionLeft_actionRight_actionLeft_inv (h₁ : H) (k₁ : K)
    (w : NonabelianTensorProduct φ ψ) :
    actionLeft φ ψ h₁ (actionRight φ ψ k₁ ((actionLeft φ ψ h₁)⁻¹ w)) =
      actionRight φ ψ (φ h₁ k₁) w := by
  have hhom :
      (actionLeft φ ψ h₁).toMonoidHom.comp
          ((actionRight φ ψ k₁).toMonoidHom.comp ((actionLeft φ ψ h₁)⁻¹).toMonoidHom) =
        (actionRight φ ψ (φ h₁ k₁)).toMonoidHom := by
    refine hom_ext fun a b ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← map_inv (actionLeft φ ψ) h₁, actionLeft_tprod, actionRight_tprod, actionLeft_tprod,
      actionRight_tprod]
    have hφ : φ h₁ (φ h₁⁻¹ b) = b := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have hmid : h₁ * (ψ k₁ (h₁⁻¹ * a * (h₁⁻¹)⁻¹)) * h₁⁻¹ = ψ (φ h₁ k₁) a := by
      rw [inv_inv]
      exact (IsCompatibleActionPair.compat_left_conj (φ := φ) (ψ := ψ) h₁ a k₁).symm
    have hrhs : φ h₁ (k₁ * φ h₁⁻¹ b * k₁⁻¹) = φ h₁ k₁ * b * (φ h₁ k₁)⁻¹ := by
      rw [map_mul (φ h₁), map_mul (φ h₁), hφ, map_inv (φ h₁)]
    rw [hmid, hrhs]
  exact DFunLike.congr_fun hhom w

private lemma actionRight_actionLeft_actionRight_inv (k₁ : K) (h₁ : H)
    (w : NonabelianTensorProduct φ ψ) :
    actionRight φ ψ k₁ (actionLeft φ ψ h₁ ((actionRight φ ψ k₁)⁻¹ w)) =
      actionLeft φ ψ (ψ k₁ h₁) w := by
  have hhom :
      (actionRight φ ψ k₁).toMonoidHom.comp
          ((actionLeft φ ψ h₁).toMonoidHom.comp ((actionRight φ ψ k₁)⁻¹).toMonoidHom) =
        (actionLeft φ ψ (ψ k₁ h₁)).toMonoidHom := by
    refine hom_ext fun a b ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← map_inv (actionRight φ ψ) k₁, actionRight_tprod, actionLeft_tprod, actionRight_tprod,
      actionLeft_tprod]
    have hψ : ψ k₁ (ψ k₁⁻¹ a) = a := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have hmid : k₁ * (φ h₁ (k₁⁻¹ * b * (k₁⁻¹)⁻¹)) * k₁⁻¹ = φ (ψ k₁ h₁) b := by
      rw [inv_inv]
      exact (IsCompatibleActionPair.compat_right_conj (φ := φ) (ψ := ψ) k₁ b h₁).symm
    have hlhs : ψ k₁ (h₁ * ψ k₁⁻¹ a * h₁⁻¹) = ψ k₁ h₁ * a * (ψ k₁ h₁)⁻¹ := by
      rw [map_mul (ψ k₁), map_mul (ψ k₁), hψ, map_inv (ψ k₁)]
    rw [hlhs, hmid]
  exact DFunLike.congr_fun hhom w

/-- Peiffer identity for `actionLeft` and `boundaryLeft`:
`actionLeft φ ψ (boundaryLeft φ ψ t) s = t * s * t⁻¹`. -/
theorem peiffer_actionLeft_boundaryLeft (t s : NonabelianTensorProduct φ ψ) :
    actionLeft φ ψ (boundaryLeft φ ψ t) s = t * s * t⁻¹ := by
  have hhom : (actionLeft φ ψ).comp (boundaryLeft φ ψ) =
      MulAut.conj (G := NonabelianTensorProduct φ ψ) := by
    refine hom_ext fun h₁ k₁ ↦ ?_
    ext x
    simp only [MonoidHom.comp_apply, MulAut.conj_apply]
    rw [boundaryLeft_tprod]
    have h2 : actionRight φ ψ k₁ ((actionRight φ ψ k₁)⁻¹
        ((actionLeft φ ψ (ψ k₁ h₁))⁻¹ x)) = (actionLeft φ ψ (ψ k₁ h₁))⁻¹ x :=
      (actionRight φ ψ k₁).apply_symm_apply _
    have hc' :
        actionLeft φ ψ h₁ ((actionLeft φ ψ (ψ k₁ h₁))⁻¹ x) * tprod φ ψ h₁ k₁ =
          tprod φ ψ h₁ k₁ * x := by
      have hcomm := actionLeft_actionRight_comm_tprod (φ := φ) (ψ := ψ) h₁ k₁
        ((actionRight φ ψ k₁)⁻¹ ((actionLeft φ ψ (ψ k₁ h₁))⁻¹ x))
      rw [h2] at hcomm
      have hrhs : actionRight φ ψ k₁ (actionLeft φ ψ h₁
          ((actionRight φ ψ k₁)⁻¹ ((actionLeft φ ψ (ψ k₁ h₁))⁻¹ x))) = x := by
        rw [actionRight_actionLeft_actionRight_inv]
        exact (actionLeft φ ψ (ψ k₁ h₁)).apply_symm_apply x
      rwa [hrhs] at hcomm
    rw [map_mul, MulAut.mul_apply, map_inv]
    exact eq_mul_inv_iff_mul_eq.mpr hc'
  exact DFunLike.congr_fun (DFunLike.congr_fun hhom t) s

/-- Peiffer identity for `actionRight` and `boundaryRight`:
`actionRight φ ψ (boundaryRight φ ψ t) s = t * s * t⁻¹`. -/
theorem peiffer_actionRight_boundaryRight (t s : NonabelianTensorProduct φ ψ) :
    actionRight φ ψ (boundaryRight φ ψ t) s = t * s * t⁻¹ := by
  have hhom : (actionRight φ ψ).comp (boundaryRight φ ψ) =
      MulAut.conj (G := NonabelianTensorProduct φ ψ) := by
    refine hom_ext fun h₁ k₁ ↦ ?_
    ext x
    simp only [MonoidHom.comp_apply, MulAut.conj_apply]
    rw [boundaryRight_tprod]
    have hcomm := actionLeft_actionRight_comm_tprod (φ := φ) (ψ := ψ) h₁ k₁
      ((actionLeft φ ψ h₁)⁻¹ ((actionRight φ ψ k₁)⁻¹ x))
    have h1 : actionLeft φ ψ h₁ ((actionLeft φ ψ h₁)⁻¹ ((actionRight φ ψ k₁)⁻¹ x)) =
        (actionRight φ ψ k₁)⁻¹ x := (actionLeft φ ψ h₁).apply_symm_apply _
    have hcomm' : tprod φ ψ h₁ k₁ * actionRight φ ψ k₁ ((actionRight φ ψ k₁)⁻¹ x) =
        actionLeft φ ψ h₁ (actionRight φ ψ k₁ ((actionLeft φ ψ h₁)⁻¹
          ((actionRight φ ψ k₁)⁻¹ x))) * tprod φ ψ h₁ k₁ := by
      rw [h1] at hcomm
      exact hcomm.symm
    have h3 : actionLeft φ ψ h₁ (actionRight φ ψ k₁
        ((actionLeft φ ψ h₁)⁻¹ ((actionRight φ ψ k₁)⁻¹ x))) =
        actionRight φ ψ (φ h₁ k₁) ((actionRight φ ψ k₁)⁻¹ x) :=
      actionLeft_actionRight_actionLeft_inv h₁ k₁ _
    have happ : actionRight φ ψ k₁ ((actionRight φ ψ k₁)⁻¹ x) = x :=
      (actionRight φ ψ k₁).apply_symm_apply x
    rw [h3, happ] at hcomm'
    rw [map_mul, MulAut.mul_apply, map_inv]
    exact eq_mul_inv_iff_mul_eq.mpr hcomm'.symm
  exact DFunLike.congr_fun (DFunLike.congr_fun hhom t) s

/-- The kernel of `boundaryLeft` lies in the center of $H \otimes K$. -/
theorem ker_boundaryLeft_le_center :
    (boundaryLeft φ ψ).ker ≤ Subgroup.center (NonabelianTensorProduct φ ψ) := by
  intro t ht
  rw [Subgroup.mem_center_iff]
  intro s
  have h := peiffer_actionLeft_boundaryLeft (φ := φ) (ψ := ψ) t s
  rw [MonoidHom.mem_ker.mp ht, map_one, MulAut.one_apply] at h
  exact eq_mul_inv_iff_mul_eq.mp h

/-- The kernel of `boundaryRight` lies in the center of $H \otimes K$. -/
theorem ker_boundaryRight_le_center :
    (boundaryRight φ ψ).ker ≤ Subgroup.center (NonabelianTensorProduct φ ψ) := by
  intro t ht
  rw [Subgroup.mem_center_iff]
  intro s
  have h := peiffer_actionRight_boundaryRight (φ := φ) (ψ := ψ) t s
  rw [MonoidHom.mem_ker.mp ht, map_one, MulAut.one_apply] at h
  exact eq_mul_inv_iff_mul_eq.mp h

/-- Brown–Loday boundary-tensor identity on the left:
$\partial_H(t) \otimes k = t\,(k \cdot t)^{-1}$. -/
theorem tprod_boundaryLeft (t : NonabelianTensorProduct φ ψ) (k : K) :
    tprod φ ψ (boundaryLeft φ ψ t) k = t * (actionRight φ ψ k t)⁻¹ := by
  refine induction_on t (P := fun x ↦
      tprod φ ψ (boundaryLeft φ ψ x) k = x * (actionRight φ ψ k x)⁻¹) ?_ ?_ ?_ ?_
  · simp
  · intro h₁ k₁
    rw [boundaryLeft_tprod, actionRight_tprod]
    set b := h₁ * (ψ k₁ h₁)⁻¹
    have hmul_b : b * ψ k₁ h₁ = h₁ := inv_mul_cancel_right h₁ (ψ k₁ h₁)
    have hconj_b : b * ψ k₁ h₁ * b⁻¹ = h₁ * b⁻¹ := by rw [hmul_b]
    have hw1 := tprod_mul_right (φ := φ) (ψ := ψ) h₁ k k₁
    have hw2 : tprod φ ψ h₁ (k * k₁) = tprod φ ψ h₁ k₁ * tprod φ ψ (ψ k₁ h₁) k := by
      rw [show k * k₁ = k₁ * (k₁⁻¹ * k * k₁) by group, tprod_mul_right,
        show k₁ * (k₁⁻¹ * k * k₁) * k₁⁻¹ = k by group]
    have h_eq := hw1.symm.trans hw2
    have h_peiffer :
        tprod φ ψ h₁ k₁ * (tprod φ ψ (ψ k₁ h₁) k)⁻¹ * (tprod φ ψ h₁ k₁)⁻¹ =
          (tprod φ ψ (h₁ * b⁻¹) (φ b k))⁻¹ := by
      have hp := peiffer_actionLeft_boundaryLeft (φ := φ) (ψ := ψ)
        (tprod φ ψ h₁ k₁) (tprod φ ψ (ψ k₁ h₁) k)⁻¹
      rw [boundaryLeft_tprod, map_inv, actionLeft_tprod, hconj_b] at hp
      exact hp.symm
    have h_tprod_h1 : tprod φ ψ h₁ k = tprod φ ψ (h₁ * b⁻¹) (φ b k) * tprod φ ψ b k := by
      simpa only [hmul_b, hconj_b] using tprod_mul_left (φ := φ) (ψ := ψ) b (ψ k₁ h₁) k
    have hstep : (tprod φ ψ (ψ k₁ h₁) k)⁻¹ * (tprod φ ψ h₁ k₁)⁻¹ * tprod φ ψ h₁ k =
        (tprod φ ψ (ψ k h₁) (k * k₁ * k⁻¹))⁻¹ := by
      refine (inv_eq_of_mul_eq_one_left ?_).symm
      rw [mul_assoc _ _ (tprod φ ψ (ψ k h₁) (k * k₁ * k⁻¹)),
        mul_assoc (tprod φ ψ (ψ k₁ h₁) k)⁻¹, h_eq]
      group
    rw [eq_inv_mul_of_mul_eq h_tprod_h1.symm, h_peiffer.symm, mul_assoc (tprod φ ψ h₁ k₁),
      mul_assoc (tprod φ ψ h₁ k₁), hstep]
  · intro h₁ k₁ ih
    set x := tprod φ ψ h₁ k₁
    have hm := tprod_mul_left (φ := φ) (ψ := ψ) (boundaryLeft φ ψ x⁻¹) (boundaryLeft φ ψ x) k
    have hlhs : boundaryLeft φ ψ x⁻¹ * boundaryLeft φ ψ x = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have hconj : boundaryLeft φ ψ x⁻¹ * boundaryLeft φ ψ x * (boundaryLeft φ ψ x⁻¹)⁻¹ =
        boundaryLeft φ ψ x := by rw [hlhs, one_mul, map_inv, inv_inv]
    have hm' : (1 : NonabelianTensorProduct φ ψ) =
        actionLeft φ ψ (boundaryLeft φ ψ x⁻¹) (tprod φ ψ (boundaryLeft φ ψ x) k) *
          tprod φ ψ (boundaryLeft φ ψ x⁻¹) k := by
      rw [actionLeft_tprod]
      simpa only [hlhs, tprod_one_left, hconj] using hm
    rw [peiffer_actionLeft_boundaryLeft, ih] at hm'
    have h3 : tprod φ ψ (boundaryLeft φ ψ x⁻¹) k = ((actionRight φ ψ k x)⁻¹ * x)⁻¹ :=
      eq_inv_of_mul_eq_one_right <| by
        calc
          (actionRight φ ψ k x)⁻¹ * x * tprod φ ψ (boundaryLeft φ ψ x⁻¹) k
            = x⁻¹ * (x * (actionRight φ ψ k x)⁻¹) * (x⁻¹)⁻¹ *
                tprod φ ψ (boundaryLeft φ ψ x⁻¹) k := by group
          _ = 1 := hm'.symm
    rw [h3, map_inv, mul_inv_rev, inv_inv]
  · intro x y ihx ihy
    rw [map_mul, map_mul, mul_inv_rev, tprod_mul_left, ← actionLeft_tprod,
      peiffer_actionLeft_boundaryLeft, ihx, ihy]
    group

/-- Brown–Loday boundary-tensor identity on the right:
$h \otimes \partial_K(t) = (h \cdot t)\,t^{-1}$. -/
theorem tprod_boundaryRight (h : H) (t : NonabelianTensorProduct φ ψ) :
    tprod φ ψ h (boundaryRight φ ψ t) = actionLeft φ ψ h t * t⁻¹ := by
  refine induction_on t (P := fun x ↦
      tprod φ ψ h (boundaryRight φ ψ x) = actionLeft φ ψ h x * x⁻¹) ?_ ?_ ?_ ?_
  · simp
  · intro h₁ k₁
    rw [boundaryRight_tprod, actionLeft_tprod]
    set c := φ h₁ k₁ * k₁⁻¹
    have hmul_c : c * k₁ = φ h₁ k₁ := inv_mul_cancel_right (φ h₁ k₁) k₁
    have hconj_c : c * k₁ * c⁻¹ = φ h₁ k₁ * c⁻¹ := by rw [hmul_c]
    have hw1 := tprod_mul_left (φ := φ) (ψ := ψ) h h₁ k₁
    have hw2 : tprod φ ψ (h * h₁) k₁ = tprod φ ψ h (φ h₁ k₁) * tprod φ ψ h₁ k₁ := by
      rw [show h * h₁ = h₁ * (h₁⁻¹ * h * h₁) by group, tprod_mul_left,
        show h₁ * (h₁⁻¹ * h * h₁) * h₁⁻¹ = h by group]
    have h_eq := hw1.symm.trans hw2
    have h_peiffer :
        tprod φ ψ h₁ k₁ * (tprod φ ψ h k₁)⁻¹ * (tprod φ ψ h₁ k₁)⁻¹ =
          (tprod φ ψ (ψ c h) (φ h₁ k₁ * c⁻¹))⁻¹ := by
      have hp := peiffer_actionRight_boundaryRight (φ := φ) (ψ := ψ)
        (tprod φ ψ h₁ k₁) (tprod φ ψ h k₁)⁻¹
      rw [boundaryRight_tprod, map_inv, actionRight_tprod, hconj_c] at hp
      exact hp.symm
    have h_tprod_phi :
        tprod φ ψ h (φ h₁ k₁) = tprod φ ψ h c * tprod φ ψ (ψ c h) (φ h₁ k₁ * c⁻¹) := by
      simpa only [hmul_c, hconj_c] using tprod_mul_right (φ := φ) (ψ := ψ) h c k₁
    have hstep : tprod φ ψ h (φ h₁ k₁) * (tprod φ ψ h₁ k₁ * (tprod φ ψ h k₁)⁻¹) =
        tprod φ ψ (h * h₁ * h⁻¹) (φ h k₁) := by
      rw [← mul_assoc, ← h_eq]; group
    rw [eq_mul_inv_of_mul_eq h_tprod_phi.symm, h_peiffer.symm,
      show tprod φ ψ h (φ h₁ k₁) * (tprod φ ψ h₁ k₁ * (tprod φ ψ h k₁)⁻¹ *
        (tprod φ ψ h₁ k₁)⁻¹) = tprod φ ψ h (φ h₁ k₁) * (tprod φ ψ h₁ k₁ *
          (tprod φ ψ h k₁)⁻¹) * (tprod φ ψ h₁ k₁)⁻¹ by group, hstep]
  · intro h₁ k₁ ih
    set x := tprod φ ψ h₁ k₁
    have hm := tprod_mul_right (φ := φ) (ψ := ψ) h (boundaryRight φ ψ x) (boundaryRight φ ψ x⁻¹)
    have hrhs : boundaryRight φ ψ x * boundaryRight φ ψ x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have hconj : boundaryRight φ ψ x * boundaryRight φ ψ x⁻¹ * (boundaryRight φ ψ x)⁻¹ =
        boundaryRight φ ψ x⁻¹ := by rw [hrhs, one_mul, map_inv]
    have hm' : (1 : NonabelianTensorProduct φ ψ) =
        tprod φ ψ h (boundaryRight φ ψ x) *
          actionRight φ ψ (boundaryRight φ ψ x) (tprod φ ψ h (boundaryRight φ ψ x⁻¹)) := by
      rw [actionRight_tprod]
      simpa only [hrhs, tprod_one_right, hconj] using hm
    rw [peiffer_actionRight_boundaryRight, ih] at hm'
    have h4 : actionLeft φ ψ h x * tprod φ ψ h (boundaryRight φ ψ x⁻¹) = x := by
      calc
        actionLeft φ ψ h x * tprod φ ψ h (boundaryRight φ ψ x⁻¹)
          = ((actionLeft φ ψ h x * x⁻¹) * (x * tprod φ ψ h (boundaryRight φ ψ x⁻¹) * x⁻¹)) *
              x := by group
        _ = x := by rw [← hm', one_mul]
    rw [eq_inv_mul_of_mul_eq h4, map_inv, inv_inv]
  · intro x y ihx ihy
    rw [map_mul, map_mul, mul_inv_rev, tprod_mul_right, ← actionRight_tprod,
      peiffer_actionRight_boundaryRight, ihx, ihy]
    group

/-- If `k₂` fixes `h` under `ψ` (`ψ k₂ h = h`), then `k₀` acts trivially on `tprod φ ψ h k₂`
under `actionRight` for every `k₀ : K`. -/
theorem actionRight_tprod_eq_self_of_fix {h : H} {k₂ : K} (hk₂ : ψ k₂ h = h) (k₀ : K) :
    actionRight φ ψ k₀ (tprod φ ψ h k₂) = tprod φ ψ h k₂ := by
  have hb := tprod_boundaryLeft (φ := φ) (ψ := ψ) (tprod φ ψ h k₂) k₀
  rw [boundaryLeft_tprod, hk₂, mul_inv_cancel, tprod_one_left] at hb
  exact (mul_inv_eq_one.mp hb.symm).symm

/-- If `h₂` fixes `k` under `φ` (`φ h₂ k = k`), then `h₀` acts trivially on `tprod φ ψ h₂ k`
under `actionLeft` for every `h₀ : H`. -/
theorem actionLeft_tprod_eq_self_of_fix {h₂ : H} {k : K} (hh₂ : φ h₂ k = k) (h₀ : H) :
    actionLeft φ ψ h₀ (tprod φ ψ h₂ k) = tprod φ ψ h₂ k := by
  have hb := tprod_boundaryRight (φ := φ) (ψ := ψ) h₀ (tprod φ ψ h₂ k)
  rw [boundaryRight_tprod, hh₂, mul_inv_cancel, tprod_one_right] at hb
  exact mul_inv_eq_one.mp hb.symm

/-- Multiplicativity of `k ↦ tprod φ ψ h k` whenever `ψ k₂ h = h`. In particular, `k ↦ h ⊗ k`
is a group homomorphism on the stabilizer `{k : K | ψ k h = h}`. -/
theorem tprod_mul_right_of_fix {h : H} (k₁ : K) {k₂ : K} (hk₂ : ψ k₂ h = h) :
    tprod φ ψ h (k₁ * k₂) = tprod φ ψ h k₁ * tprod φ ψ h k₂ := by
  rw [tprod_mul_right, ← actionRight_tprod, actionRight_tprod_eq_self_of_fix hk₂ k₁]

/-- Multiplicativity of `h ↦ tprod φ ψ h k` whenever `φ h₂ k = k`. In particular, `h ↦ h ⊗ k`
is a group homomorphism on the stabilizer `{h : H | φ h k = k}`. -/
theorem tprod_mul_left_of_fix (h₁ : H) {h₂ : H} {k : K} (hh₂ : φ h₂ k = k) :
    tprod φ ψ (h₁ * h₂) k = tprod φ ψ h₁ k * tprod φ ψ h₂ k := by
  rw [tprod_mul_left, ← actionLeft_tprod, actionLeft_tprod_eq_self_of_fix hh₂ h₁]
  have hcent : tprod φ ψ h₂ k ∈ Subgroup.center (NonabelianTensorProduct φ ψ) :=
    ker_boundaryRight_le_center
      (MonoidHom.mem_ker.mpr (by rw [boundaryRight_tprod, hh₂, mul_inv_cancel]))
  exact (Subgroup.mem_center_iff.mp hcent (tprod φ ψ h₁ k)).symm

end ActionsAndBoundaries

section Finiteness

variable {H K : Type*} [Group H] [Group K]
variable {φ : H →* MulAut K} {ψ : K →* MulAut H}

private def abActionHom {G T : Type*} [Group G] [Group T] (act : G →* MulAut T) :
    G →* AddMonoid.End (Additive (Group.Abelianization T)) where
  toFun g := MonoidHom.toAdditive (Group.Abelianization.map (act g).toMonoidHom)
  map_one' := AddMonoidHom.ext fun x ↦ by
    change Additive.ofMul (Group.Abelianization.map (act 1).toMonoidHom (Additive.toMul x)) = x
    rw [map_one]
    exact congrArg Additive.ofMul
      (DFunLike.congr_fun Group.Abelianization.map_id (Additive.toMul x))
  map_mul' g₁ g₂ := AddMonoidHom.ext fun x ↦ by
    change Additive.ofMul (Group.Abelianization.map (act (g₁ * g₂)).toMonoidHom (Additive.toMul x))
      =
      Additive.ofMul (Group.Abelianization.map (act g₁).toMonoidHom
        (Group.Abelianization.map (act g₂).toMonoidHom (Additive.toMul x)))
    rw [map_mul]
    change Additive.ofMul (Group.Abelianization.map
      ((act g₁).toMonoidHom.comp (act g₂).toMonoidHom) (Additive.toMul x)) = _
    rw [← Group.Abelianization.map_comp, MonoidHom.comp_apply]

private lemma finite_abelianization_of_finite [IsCompatibleActionPair φ ψ]
    [Finite H] [Finite K] :
    Finite (Group.Abelianization (NonabelianTensorProduct φ ψ)) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype K := Fintype.ofFinite K
  let T := NonabelianTensorProduct φ ψ
  let A := Additive (Group.Abelianization T)
  let v : H → K → A := fun h k ↦ Additive.ofMul (Group.Abelianization.of (tprod φ ψ h k))
  let actR : K →* AddMonoid.End A := abActionHom (actionRight φ ψ)
  let actL : H →* AddMonoid.End A := abActionHom (actionLeft φ ψ)
  have hv_mul_left : ∀ h₁ h₂ k, v (h₁ * h₂) k = actL h₁ (v h₂ k) + v h₁ k := fun h₁ h₂ k ↦ by
    change Additive.ofMul (Group.Abelianization.of (tprod φ ψ (h₁ * h₂) k)) =
      Additive.ofMul (Group.Abelianization.map (actionLeft φ ψ h₁).toMonoidHom
        (Group.Abelianization.of (tprod φ ψ h₂ k))) + v h₁ k
    rw [Group.Abelianization.map_of]
    change Additive.ofMul (Group.Abelianization.of (tprod φ ψ (h₁ * h₂) k)) =
      Additive.ofMul (Group.Abelianization.of (actionLeft φ ψ h₁ (tprod φ ψ h₂ k))) + v h₁ k
    rw [actionLeft_tprod, tprod_mul_left, map_mul, ofMul_mul]
  have hv_mul_right : ∀ h k₁ k₂, v h (k₁ * k₂) = v h k₁ + actR k₁ (v h k₂) := fun h k₁ k₂ ↦ by
    change Additive.ofMul (Group.Abelianization.of (tprod φ ψ h (k₁ * k₂))) =
      v h k₁ + Additive.ofMul (Group.Abelianization.map (actionRight φ ψ k₁).toMonoidHom
        (Group.Abelianization.of (tprod φ ψ h k₂)))
    rw [Group.Abelianization.map_of]
    change Additive.ofMul (Group.Abelianization.of (tprod φ ψ h (k₁ * k₂))) =
      v h k₁ + Additive.ofMul (Group.Abelianization.of (actionRight φ ψ k₁ (tprod φ ψ h k₂)))
    rw [actionRight_tprod, tprod_mul_right, map_mul, ofMul_mul]
  let w : K → A := fun k ↦ ∑ h : H, v h k
  have hactR_w : ∀ k₀ k : K, actR k₀ (w k) = w (k₀ * k * k₀⁻¹) := fun k₀ k ↦ by
    dsimp only [w]
    rw [map_sum]
    refine Fintype.sum_equiv (ψ k₀).toEquiv _ _ fun h ↦ ?_
    change Additive.ofMul (Group.Abelianization.map (actionRight φ ψ k₀).toMonoidHom
      (Group.Abelianization.of (tprod φ ψ h k))) = _
    rw [Group.Abelianization.map_of]
    change Additive.ofMul (Group.Abelianization.of (actionRight φ ψ k₀ (tprod φ ψ h k))) = _
    rw [actionRight_tprod]; rfl
  let S : A := ∑ k : K, w k
  have hactR_S : ∀ k₀ : K, actR k₀ S = S := fun k₀ ↦ by
    dsimp only [S]
    rw [map_sum, Finset.sum_congr rfl fun k _ ↦ hactR_w k₀ k]
    exact Fintype.sum_equiv (MulAut.conj k₀).toEquiv _ _ fun _ ↦ rfl
  have hw_nsmul : ∀ k : K, Fintype.card K • w k = 0 := fun k ↦ by
    have hsum : ∑ y : K, ∑ h : H, v h (k * y) = S :=
      Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun _ ↦ rfl
    have hexp : ∑ y : K, ∑ h : H, v h (k * y) = Fintype.card K • w k + actR k S := by
      calc
        ∑ y : K, ∑ h : H, v h (k * y)
          = ∑ y : K, (w k + actR k (w y)) := Finset.sum_congr rfl fun y _ ↦ by
              simp_rw [hv_mul_right, Finset.sum_add_distrib, ← map_sum]; rfl
        _ = Fintype.card K • w k + actR k S := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum]
    have heq : Fintype.card K • w k + S = S := by
      nth_rw 1 [← hactR_S k]
      rw [← hexp, hsum]
    exact add_right_cancel (heq.trans (zero_add S).symm)
  have hv_nsmul : ∀ (h : H) (k : K), (Fintype.card K * Fintype.card H) • v h k = 0 := fun h k ↦ by
    have hsum : ∑ h₂ : H, v (h * h₂) k = w k :=
      Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
    have hexp : ∑ h₂ : H, v (h * h₂) k = actL h (w k) + Fintype.card H • v h k := by
      simp_rw [hv_mul_left, Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ]
      rfl
    have hK := congrArg (Fintype.card K • ·) (hsum.symm.trans hexp)
    rw [smul_add, ← mul_smul, ← map_nsmul, hw_nsmul k, map_zero, zero_add] at hK
    exact hK.symm
  let N : ℕ := Fintype.card K * Fintype.card H
  let _ : NeZero N := ⟨Nat.ne_of_gt (Nat.mul_pos Fintype.card_pos Fintype.card_pos)⟩
  let genMap : H × K → ℤ →+ A := fun p ↦
    { toFun z := z • v p.1 p.2
      map_zero' := zero_zsmul _
      map_add' z₁ z₂ := add_zsmul (v p.1 p.2) z₁ z₂ }
  let gen : H × K → (ZMod N →+ A) := fun p ↦
    ZMod.lift N ⟨genMap p, by simpa [genMap, natCast_zsmul] using hv_nsmul p.1 p.2⟩
  let Φ : (H × K → ZMod N) →+ A :=
    { toFun f := ∑ p : H × K, gen p (f p)
      map_zero' := by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
      map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective Φ := by
    rw [← AddMonoidHom.range_eq_top, AddSubgroup.eq_top_iff']
    intro x
    obtain ⟨t, ht⟩ : ∃ t : T, Additive.ofMul (Group.Abelianization.of t) = x := by
      obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
      exact ⟨t, congrArg Additive.ofMul ht⟩
    rw [← ht]
    refine induction_on t (P := fun t₀ ↦ Additive.ofMul (Group.Abelianization.of t₀) ∈ Φ.range)
      (by rw [map_one, ofMul_one]; exact Φ.range.zero_mem) ?_
      (fun h k hx ↦ by rw [map_inv, ofMul_inv]; exact Φ.range.neg_mem hx)
      (fun t₁ t₂ ht₁ ht₂ ↦ by rw [map_mul, ofMul_mul]; exact Φ.range.add_mem ht₁ ht₂)
    intro h k
    let f : H × K → ZMod N := Pi.single (h, k) 1
    refine ⟨f, ?_⟩
    change ∑ p : H × K, gen p (f p) = v h k
    rw [Finset.sum_eq_single (h, k) (fun p _ hp ↦ by simp [f, hp])
      (fun hp ↦ absurd (Finset.mem_univ (h, k)) hp)]
    simp only [f, Pi.single_eq_same, gen]
    have hlift := ZMod.lift_coe N
      (⟨genMap (h, k), by simpa [genMap, natCast_zsmul] using hv_nsmul h k⟩ :
        { f : ℤ →+ A // f N = 0 }) 1
    simpa [ZMod.coe_intCast, genMap, one_zsmul] using hlift
  have _ : Finite A := Finite.of_surjective Φ hsurj
  exact Finite.of_equiv A Additive.toMul

/-- **Ellis Finiteness Theorem (1987)**: the non-abelian tensor product $H \otimes K$ of two
finite groups acting compatibly upon one another is finite. -/
instance instFinite [IsCompatibleActionPair φ ψ] [Finite H] [Finite K] :
    Finite (NonabelianTensorProduct φ ψ) := by
  classical
  have hAb : Finite (Group.Abelianization (NonabelianTensorProduct φ ψ)) :=
    finite_abelianization_of_finite (φ := φ) (ψ := ψ)
  have hker_fin : Finite (NonabelianTensorProduct φ ψ ⧸ (boundaryLeft φ ψ).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (boundaryLeft φ ψ))
  have hquot_surj : Function.Surjective
      (QuotientGroup.map (boundaryLeft φ ψ).ker (Subgroup.center (NonabelianTensorProduct φ ψ))
        (MonoidHom.id _) (fun _ hx ↦ ker_boundaryLeft_le_center (φ := φ) (ψ := ψ) hx)) :=
    QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _
  have hcenter_fin : Finite (NonabelianTensorProduct φ ψ ⧸
      Subgroup.center (NonabelianTensorProduct φ ψ)) :=
    Finite.of_surjective _ hquot_surj
  have hcomm_fin : Finite ↥(_root_.commutator (NonabelianTensorProduct φ ψ)) :=
    @Subgroup.instFiniteCommutatorOfFiniteQuotientCenter _ _ hcenter_fin
  let _ : Finite (NonabelianTensorProduct φ ψ ⧸ _root_.commutator (NonabelianTensorProduct φ ψ)) :=
    hAb
  exact _root_.Finite.of_subgroup_quotient (_root_.commutator (NonabelianTensorProduct φ ψ))

end Finiteness

section TrivialAction

variable {H K : Type*} [Group H] [Group K]

/-- Left multiplicativity of `tprod` when both actions are trivial. -/
theorem tprod_mul_left_trivial (h₁ h₂ : H) (k : K) :
    tprod (1 : H →* MulAut K) (1 : K →* MulAut H) (h₁ * h₂) k =
      tprod (1 : H →* MulAut K) (1 : K →* MulAut H) h₁ k *
        tprod (1 : H →* MulAut K) (1 : K →* MulAut H) h₂ k :=
  tprod_mul_left_of_fix (φ := (1 : H →* MulAut K)) (ψ := (1 : K →* MulAut H)) h₁ rfl

/-- Right multiplicativity of `tprod` when both actions are trivial. -/
theorem tprod_mul_right_trivial (h : H) (k₁ k₂ : K) :
    tprod (1 : H →* MulAut K) (1 : K →* MulAut H) h (k₁ * k₂) =
      tprod (1 : H →* MulAut K) (1 : K →* MulAut H) h k₁ *
        tprod (1 : H →* MulAut K) (1 : K →* MulAut H) h k₂ :=
  tprod_mul_right_of_fix (φ := (1 : H →* MulAut K)) (ψ := (1 : K →* MulAut H)) k₁ rfl

/-- When both actions are trivial, `boundaryLeft` is the trivial homomorphism `1`. -/
@[simp]
theorem boundaryLeft_trivial :
    boundaryLeft (1 : H →* MulAut K) (1 : K →* MulAut H) = 1 := by
  refine hom_ext fun h k ↦ ?_
  rw [boundaryLeft_tprod]
  simp

/-- When both actions are trivial, `boundaryRight` is the trivial homomorphism `1`. -/
@[simp]
theorem boundaryRight_trivial :
    boundaryRight (1 : H →* MulAut K) (1 : K →* MulAut H) = 1 := by
  refine hom_ext fun h k ↦ ?_
  rw [boundaryRight_tprod]
  simp

/-- Any two elements of `NonabelianTensorProduct 1 1` commute. -/
theorem mul_comm_of_trivial
    (x y : NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :
    x * y = y * x := by
  have hker : (boundaryLeft (1 : H →* MulAut K) (1 : K →* MulAut H)).ker = ⊤ := by
    rw [boundaryLeft_trivial, MonoidHom.ker_one]
  have hx :
      x ∈ Subgroup.center (NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :=
    ker_boundaryLeft_le_center (hker ▸ Subgroup.mem_top x)
  exact (Subgroup.mem_center_iff.mp hx y).symm

/-- When both actions are trivial, `NonabelianTensorProduct 1 1` is commutative. -/
instance instIsMulCommutativeOfTrivial :
    IsMulCommutative (NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :=
  ⟨⟨mul_comm_of_trivial⟩⟩

/-- Canonical `CommGroup` structure on `NonabelianTensorProduct 1 1`. -/
@[implicit_reducible]
def instCommGroupOfTrivial :
    CommGroup (NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :=
  { (inferInstance : Group (NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H))) with
    mul_comm := mul_comm_of_trivial }

section TrivialTensorEquiv

attribute [local instance] instCommGroupOfTrivial

/-- When both actions are trivial (`φ = 1` and `ψ = 1`), `NonabelianTensorProduct 1 1` is
canonically isomorphic to
`Multiplicative (Additive (Abelianization H) ⊗[ℤ] Additive (Abelianization K))`. -/
def trivialMulEquivTensorProduct :
    NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H) ≃*
      Multiplicative (Additive (Group.Abelianization H) ⊗[ℤ] Additive (Group.Abelianization K)) :=
  let mkRight : H → (K →* NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :=
    fun h ↦
      { toFun := tprod 1 1 h
        map_one' := tprod_one_right h
        map_mul' := tprod_mul_right_trivial h }
  let pair : H →* (Group.Abelianization K →*
      NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :=
    { toFun h := Group.Abelianization.lift (mkRight h)
      map_one' := by
        ext k
        change Group.Abelianization.lift (mkRight 1) (Group.Abelianization.of k) = 1
        rw [Group.Abelianization.lift_apply_of]
        exact tprod_one_left k
      map_mul' h₁ h₂ := by
        ext k
        change Group.Abelianization.lift (mkRight (h₁ * h₂)) (Group.Abelianization.of k) =
          Group.Abelianization.lift (mkRight h₁) (Group.Abelianization.of k) *
            Group.Abelianization.lift (mkRight h₂) (Group.Abelianization.of k)
        rw [Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of,
          Group.Abelianization.lift_apply_of]
        exact tprod_mul_left_trivial h₁ h₂ k }
  let bilin : Additive (Group.Abelianization H) →ₗ[ℤ] Additive (Group.Abelianization K) →ₗ[ℤ]
      Additive (NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H)) :=
    AddMonoidHom.toIntLinearMap
      { toFun a := AddMonoidHom.toIntLinearMap
          (MonoidHom.toAdditive (Group.Abelianization.lift pair (Additive.toMul a)))
        map_zero' := by
          ext b
          change Additive.ofMul (Group.Abelianization.lift pair (1 : Group.Abelianization H)
            (Additive.toMul b)) = 0
          rw [map_one]; rfl
        map_add' a₁ a₂ := by
          ext b
          change Additive.ofMul (Group.Abelianization.lift pair
            (Additive.toMul a₁ * Additive.toMul a₂) (Additive.toMul b)) =
            Additive.ofMul (Group.Abelianization.lift pair (Additive.toMul a₁) (Additive.toMul b)) +
            Additive.ofMul (Group.Abelianization.lift pair (Additive.toMul a₂) (Additive.toMul b))
          rw [map_mul, MonoidHom.mul_apply, ofMul_mul] }
  let fwd : NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H) →*
      Multiplicative (Additive (Group.Abelianization H) ⊗[ℤ] Additive (Group.Abelianization K)) :=
    lift (fun h k ↦ Multiplicative.ofAdd
      ((Additive.ofMul (Group.Abelianization.of h)) ⊗ₜ[ℤ]
        (Additive.ofMul (Group.Abelianization.of k))))
      (isNonabelianTensorMap_iff.mpr ⟨fun h₁ h₂ k ↦ by
        have hc : Group.Abelianization.of (h₁ * h₂ * h₁⁻¹) = Group.Abelianization.of h₂ := by
          rw [map_mul, map_mul, map_inv,
            mul_comm (Group.Abelianization.of h₁ * Group.Abelianization.of h₂),
            ← mul_assoc, inv_mul_cancel, one_mul]
        rw [hc, MonoidHom.one_apply, MulAut.one_apply, ← ofAdd_add, ← TensorProduct.add_tmul,
          map_mul, ofMul_mul, add_comm],
       fun h k₁ k₂ ↦ by
        have hc : Group.Abelianization.of (k₁ * k₂ * k₁⁻¹) = Group.Abelianization.of k₂ := by
          rw [map_mul, map_mul, map_inv,
            mul_comm (Group.Abelianization.of k₁ * Group.Abelianization.of k₂),
            ← mul_assoc, inv_mul_cancel, one_mul]
        rw [hc, MonoidHom.one_apply, MulAut.one_apply, ← ofAdd_add, ← TensorProduct.tmul_add,
          map_mul, ofMul_mul]⟩)
  let inv : Multiplicative (Additive (Group.Abelianization H) ⊗[ℤ]
    Additive (Group.Abelianization K)) →*
      NonabelianTensorProduct (1 : H →* MulAut K) (1 : K →* MulAut H) :=
    AddMonoidHom.toMultiplicativeLeft (TensorProduct.lift bilin).toAddMonoidHom
  have h_inv_tmul : ∀ (h : H) (k : K), inv (Multiplicative.ofAdd
      (Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of k)))
        =
      tprod 1 1 h k := fun h k ↦ by
    dsimp only [inv]
    rw [AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
      LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul]
    change Group.Abelianization.lift pair (Group.Abelianization.of h) (Group.Abelianization.of k) =
      tprod 1 1 h k
    rw [Group.Abelianization.lift_apply_of]
    change Group.Abelianization.lift (mkRight h) (Group.Abelianization.of k) = tprod 1 1 h k
    rw [Group.Abelianization.lift_apply_of]
    rfl
  { toFun := fwd
    invFun := inv
    map_mul' := map_mul fwd
    left_inv x := DFunLike.congr_fun (hom_ext (Φ := inv.comp fwd) (Ψ := MonoidHom.id _)
      fun h k ↦ by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd]
        rw [lift_tprod, h_inv_tmul]) x
    right_inv y := by
      obtain ⟨z, rfl⟩ : ∃ z, Multiplicative.ofAdd z = y := ⟨Multiplicative.toAdd y, rfl⟩
      let fAdd : Additive (Group.Abelianization H) ⊗[ℤ] Additive (Group.Abelianization K) →+
          Additive (Group.Abelianization H) ⊗[ℤ] Additive (Group.Abelianization K) :=
        { toFun w := Multiplicative.toAdd (fwd (inv (Multiplicative.ofAdd w)))
          map_zero' := by rw [ofAdd_zero, map_one, map_one, toAdd_one]
          map_add' w₁ w₂ := by rw [ofAdd_add, map_mul, map_mul, toAdd_mul] }
      have hcomp : fAdd = AddMonoidHom.id _ := by
        apply AddMonoidHom.toIntLinearMap_injective
        refine TensorProduct.ext' fun a b ↦ ?_
        obtain ⟨h, rfl⟩ : ∃ h : H, Additive.ofMul (Group.Abelianization.of h) = a :=
          let ⟨h, hh⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
          ⟨h, congrArg Additive.ofMul hh⟩
        obtain ⟨k, rfl⟩ : ∃ k : K, Additive.ofMul (Group.Abelianization.of k) = b :=
          let ⟨k, hk⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
          ⟨k, congrArg Additive.ofMul hk⟩
        change Multiplicative.toAdd (fwd (inv (Multiplicative.ofAdd
          (Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ]
            Additive.ofMul (Group.Abelianization.of k))))) =
          Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ]
            Additive.ofMul (Group.Abelianization.of k)
        rw [h_inv_tmul]
        dsimp only [fwd]
        rw [lift_tprod, toAdd_ofAdd]
      exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hcomp z) }

@[simp, grind =]
theorem trivialMulEquivTensorProduct_apply_tprod (h : H) (k : K) :
    trivialMulEquivTensorProduct (H := H) (K := K) (tprod 1 1 h k) =
      Multiplicative.ofAdd
        (Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ]
          Additive.ofMul (Group.Abelianization.of k)) := by
  simp only [trivialMulEquivTensorProduct, MulEquiv.coe_mk, Equiv.coe_fn_mk, lift_tprod]

@[simp, grind =]
theorem trivialMulEquivTensorProduct_symm_ofAdd_tmul (h : H) (k : K) :
    (trivialMulEquivTensorProduct (H := H) (K := K)).symm
        (Multiplicative.ofAdd
          (Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ]
            Additive.ofMul (Group.Abelianization.of k))) =
      tprod 1 1 h k := by
  apply (trivialMulEquivTensorProduct (H := H) (K := K)).injective
  rw [MulEquiv.apply_symm_apply, trivialMulEquivTensorProduct_apply_tprod]

end TrivialTensorEquiv

end TrivialAction

end NonabelianTensorProduct

end Group
