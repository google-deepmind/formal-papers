module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.ExteriorPower.MillerIsomorphism
public import PaperLib.GroupTheory.ExteriorPower.NonabelianTensor
public import PaperLib.GroupTheory.ExteriorPower.NonabelianExterior
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Non-Abelian Tensor Square of a Group

This module constructs the **Brown–Loday–Johnson–Robertson non-abelian tensor square**
$G \otimes G$ of an arbitrary group $G$ as the conjugation specialization
`Group.NonabelianTensorProduct (MulAut.conj (G := G)) (MulAut.conj (G := G))`, and connects it to
the exterior square $G \wedge G$ via `Subgroup.NonabelianExterior`:

1. **Crossed-bilinear maps and universal presentation** (`IsCrossedBilinear`,
   `NonabelianTensorSquare`, `NonabelianTensorSquare.tprod`, `NonabelianTensorSquare.lift`,
   `NonabelianTensorSquare.liftEquiv`): specialization of `Group.IsNonabelianTensorMap` and
   `Group.NonabelianTensorProduct` to the self-conjugation compatible action pair, functoriality
   `map`/`mapEquiv`, conjugation automorphisms `conjAut`, and commutator homomorphism
   $\kappa_G : G \otimes G \to_* G$ with image $[G, G]$.
2. **Crossed-module structure, swap involution, and Brown–Johnson–Robertson calculus**:
   $\kappa_G : G \otimes G \to_* G$ is a crossed module with $J_2(G) := \ker(\kappa_G) \le
   Z(G \otimes G)$, the swap involution `swapAut` sending $g \otimes h \mapsto (h \otimes g)^{-1}$
   gives $g \otimes h = 1 \iff h \otimes g = 1$, and the BJR identities
   $[x, h] \otimes y = (x \otimes h)(y \cdot (x \otimes h)^{-1})$,
   $y \otimes [x, h] = (y \cdot (x \otimes h))(x \otimes h)^{-1}$,
   $y \cdot (x \otimes x) = x \otimes x$, $[u, v] = \kappa_G(u) \otimes \kappa_G(v)$, and
   commuting-power multiplicativity $(x^m) \otimes (y^n) = (x \otimes y)^{mn}$ hold
   unconditionally.
3. **Diagonal subgroup $\nabla(G)$, exterior quotient, finiteness, and commutative equivalence**:
   $\nabla(G) := \langle g \otimes g \mid g \in G \rangle \le Z(G \otimes G)$ bridges to
   `(⊤ : Subgroup G).nablaSubgroup ⊤` (`topTopTensorMulEquiv`, `nablaSubgroup_eq_map_top`,
   `quotientNablaEquivTopTop`) and satisfies $(G \otimes G) / \nabla(G) \simeq_* G \wedge G$; if
   $N \trianglelefteq G$ satisfies $n \otimes g = 1$ for all $n \in N, g \in G$ then
   $G \otimes G \to (G/N) \otimes (G/N)$ is an isomorphism; for perfect $G$, $\nabla(G) = 1$,
   $G \otimes G \simeq_* G \wedge G$, and $\kappa_G$ is a universal central extension; for finite
   $G$, $G \otimes G$ is finite (`Group.NonabelianTensorProduct.instFinite`) of order
   $|G \wedge G| \cdot |\nabla(G)|$; and for commutative $G$, $G \otimes G$ is commutative and
   isomorphic to $G_{\mathrm{add}} \otimes_{\mathbb{Z}} G_{\mathrm{add}}$ via
   `Group.NonabelianTensorProduct.trivialMulEquivTensorProduct`.

## Main declarations

- `IsCrossedBilinear`, `IsCrossedAlternating.isCrossedBilinear`, `NonabelianTensorSquare`,
  `NonabelianTensorSquare.tprod`, `NonabelianTensorSquare.lift`,
  `NonabelianTensorSquare.liftEquiv`, `NonabelianTensorSquare.map`,
  `NonabelianTensorSquare.mapEquiv`, `NonabelianTensorSquare.conjAut`,
  `NonabelianTensorSquare.commutatorHom`.
- `NonabelianTensorSquare.instIsCrossedModuleCommutatorHom`,
  `NonabelianTensorSquare.ker_commutatorHom_le_center`,
  `NonabelianTensorSquare.swapAut`, `NonabelianTensorSquare.tprod_eq_one_iff_swap`,
  `NonabelianTensorSquare.tprod_commutatorElement_left`,
  `NonabelianTensorSquare.tprod_commutatorElement_right`,
  `NonabelianTensorSquare.commutatorElement_tprod_tprod`,
  `NonabelianTensorSquare.tprod_commutatorHom_eq_commutatorElement`,
  `NonabelianTensorSquare.tprod_self_mem_commutator_eq_one`,
  `NonabelianTensorSquare.tprod_zpow_zpow_of_commute`.
- `NonabelianTensorSquare.nablaSubgroup`, `NonabelianTensorSquare.topTopTensorMulEquiv`,
  `NonabelianTensorSquare.nablaSubgroup_eq_map_top`,
  `NonabelianTensorSquare.quotientNablaEquivTopTop`,
  `NonabelianTensorSquare.quotientNablaEquivExteriorSquare`,
  `NonabelianTensorSquare.ker_map_quotientMk_of_forall_tprod_eq_one`,
  `NonabelianTensorSquare.nablaSubgroup_eq_bot_of_isPerfect`,
  `NonabelianTensorSquare.isUniversalCentralExtension_commutatorHom`,
  `NonabelianTensorSquare.instFinite`,
  `NonabelianTensorSquare.natCard_eq_mul_nablaSubgroup`,
  `NonabelianTensorSquare.mulEquivTensorProduct`,
  `NonabelianTensorSquare.addEquivTensorProduct`.

## References

* Peyman Niroomand, Francesco G. Russo, *On the tensor degree of finite groups*, arXiv:1303.1364
  (2013) (source licensed under CC BY 3.0).
-/

public section

open Subgroup
open scoped commutatorElement TensorProduct

universe u w

/-! ### 1. Crossed-Bilinear Maps and Universal Presentation -/

section CrossedBilinear

variable {G Q : Type*} [Group G] [Group Q]

/-- A binary map $f : G \to G \to Q$ from a group $G$ into a group $Q$ is *crossed-bilinear* if it
satisfies the conjugated left and right derivation identities
$f(g_1 g_2, h) = f(g_1 g_2 g_1^{-1}, g_1 h g_1^{-1})\, f(g_1, h)$ and
$f(g, h_1 h_2) = f(g, h_1)\, f(h_1 g h_1^{-1}, h_1 h_2 h_1^{-1})$.
This is the specialization of `Group.IsNonabelianTensorMap` to self-conjugation. -/
@[expose]
def IsCrossedBilinear (f : G → G → Q) : Prop :=
  Group.IsNonabelianTensorMap (MulAut.conj (G := G)) (MulAut.conj (G := G)) f

/-- Definitional equality for `IsCrossedBilinear`. -/
lemma isCrossedBilinear_def (f : G → G → Q) :
    IsCrossedBilinear f =
      ((∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
        (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹))) := by
  rfl

/-- Unfolding equivalence characterizing `IsCrossedBilinear f`. -/
@[simp, grind =]
theorem isCrossedBilinear_iff {f : G → G → Q} :
    IsCrossedBilinear f ↔
      (∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
        (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹)) := by
  rfl

/-- Every crossed-alternating map is crossed-bilinear. -/
theorem IsCrossedAlternating.isCrossedBilinear {f : G → G → Q} (hf : IsCrossedAlternating f) :
    IsCrossedBilinear f :=
  ⟨hf.1, hf.2.1⟩

/-- Left conjugated-derivation law for a crossed-bilinear map $f : G \to G \to Q$. -/
theorem IsCrossedBilinear.map_mul_left {f : G → G → Q} (hf : IsCrossedBilinear f)
    (g₁ g₂ h : G) :
    f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h :=
  Group.IsNonabelianTensorMap.map_mul_left hf g₁ g₂ h

/-- Right conjugated-derivation law for a crossed-bilinear map $f : G \to G \to Q$. -/
theorem IsCrossedBilinear.map_mul_right {f : G → G → Q} (hf : IsCrossedBilinear f)
    (g h₁ h₂ : G) :
    f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) :=
  Group.IsNonabelianTensorMap.map_mul_right hf g h₁ h₂

/-- A crossed-bilinear map evaluates to $1$ when its first argument is $1$. -/
theorem IsCrossedBilinear.map_one_left {f : G → G → Q} (hf : IsCrossedBilinear f) (h : G) :
    f 1 h = 1 :=
  Group.IsNonabelianTensorMap.map_one_left hf h

/-- A crossed-bilinear map evaluates to $1$ when its second argument is $1$. -/
theorem IsCrossedBilinear.map_one_right {f : G → G → Q} (hf : IsCrossedBilinear f) (g : G) :
    f g 1 = 1 :=
  Group.IsNonabelianTensorMap.map_one_right hf g

/-- Left-inverse rule $f(g^{-1}, h) = f(g, g^{-1} h g)^{-1}$ for a crossed-bilinear map. -/
theorem IsCrossedBilinear.map_inv_left {f : G → G → Q} (hf : IsCrossedBilinear f) (g h : G) :
    f g⁻¹ h = (f g (g⁻¹ * h * g))⁻¹ := by
  simpa [MulAut.conj_apply] using Group.IsNonabelianTensorMap.map_inv_left hf g h

/-- Right-inverse rule $f(g, h^{-1}) = f(h^{-1} g h, h)^{-1}$ for a crossed-bilinear map. -/
theorem IsCrossedBilinear.map_inv_right {f : G → G → Q} (hf : IsCrossedBilinear f) (g h : G) :
    f g h⁻¹ = (f (h⁻¹ * g * h) h)⁻¹ := by
  simpa [MulAut.conj_apply] using Group.IsNonabelianTensorMap.map_inv_right hf g h

end CrossedBilinear

section Presentation

/-- Generating set of relators in $\mathrm{FreeGroup}(G \times G)$ defining the non-abelian
tensor square $G \otimes G$: left and right crossed-derivation relators. -/
@[expose]
def nonabelianTensorRelSet (G : Type*) [Group G] : Set (FreeGroup (G × G)) :=
  Group.nonabelianTensorRelSet (MulAut.conj (G := G)) (MulAut.conj (G := G))

/-- Definitional equality for `nonabelianTensorRelSet`. -/
lemma nonabelianTensorRelSet_def (G : Type*) [Group G] :
    nonabelianTensorRelSet G =
      ({x | ∃ g₁ g₂ h : G,
          x = FreeGroup.of (g₁ * g₂, h) *
            (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹} ∪
        {x | ∃ g h₁ h₂ : G,
          x = FreeGroup.of (g, h₁ * h₂) *
            (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹}) := by
  rfl

/-- Membership characterization for `nonabelianTensorRelSet G`. -/
@[simp, grind =]
theorem mem_nonabelianTensorRelSet_iff {G : Type*} [Group G] {x : FreeGroup (G × G)} :
    x ∈ nonabelianTensorRelSet G ↔
      (∃ g₁ g₂ h : G,
        x = FreeGroup.of (g₁ * g₂, h) *
          (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹) ∨
      (∃ g h₁ h₂ : G,
        x = FreeGroup.of (g, h₁ * h₂) *
          (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹) := by
  rfl

/-- The normal subgroup of $\mathrm{FreeGroup}(G \times G)$ generated by
`nonabelianTensorRelSet G`. -/
@[expose]
def nonabelianTensorRelSubgroup (G : Type*) [Group G] : Subgroup (FreeGroup (G × G)) :=
  Group.nonabelianTensorRelSubgroup (MulAut.conj (G := G)) (MulAut.conj (G := G))

/-- Definitional equality for `nonabelianTensorRelSubgroup`. -/
lemma nonabelianTensorRelSubgroup_def (G : Type*) [Group G] :
    nonabelianTensorRelSubgroup G = Subgroup.normalClosure (nonabelianTensorRelSet G) := by
  rfl

/-- Normality of `nonabelianTensorRelSubgroup G` in $\mathrm{FreeGroup}(G \times G)$. -/
instance NonabelianTensorSquare.instNormalRelSubgroup (G : Type*) [Group G] :
    (nonabelianTensorRelSubgroup G).Normal :=
  Group.instNormalNonabelianTensorRelSubgroup _ _

/-- The **Brown–Loday–Johnson–Robertson non-abelian tensor square** $G \otimes G$ of a group $G$,
defined as the specialization of `Group.NonabelianTensorProduct` to self-conjugation. -/
abbrev NonabelianTensorSquare (G : Type*) [Group G] : Type _ :=
  Group.NonabelianTensorProduct (MulAut.conj (G := G)) (MulAut.conj (G := G))

end Presentation

namespace NonabelianTensorSquare

open PaperLib
open scoped IsPrecrossedModule IsCrossedModule

section Universal

variable {G Q : Type*} [Group G] [Group Q]

/-- The canonical quotient group homomorphism $\mathrm{FreeGroup}(G \times G) \to_* G \otimes G$.
-/
@[expose]
def mkHom : FreeGroup (G × G) →* NonabelianTensorSquare G :=
  Group.NonabelianTensorProduct.mkHom (MulAut.conj (G := G)) (MulAut.conj (G := G))

/-- Pure tensor generator $g \otimes h \in G \otimes G$ associated to $g, h \in G$. -/
@[expose]
def tprod (g h : G) : NonabelianTensorSquare G :=
  Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)) g h

@[simp, grind =]
theorem mkHom_of (g h : G) : mkHom (FreeGroup.of (g, h)) = tprod g h := by
  rfl

/-- Left crossed-derivation identity $(g_1 g_2) \otimes h =
(g_1 g_2 g_1^{-1} \otimes g_1 h g_1^{-1})\, (g_1 \otimes h)$ in $G \otimes G$. -/
theorem tprod_mul_left (g₁ g₂ h : G) :
    tprod (g₁ * g₂) h = tprod (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * tprod g₁ h :=
  Group.NonabelianTensorProduct.tprod_mul_left g₁ g₂ h

/-- Right crossed-derivation identity $g \otimes (h_1 h_2) =
(g \otimes h_1)\, (h_1 g h_1^{-1} \otimes h_1 h_2 h_1^{-1})$ in $G \otimes G$. -/
theorem tprod_mul_right (g h₁ h₂ : G) :
    tprod g (h₁ * h₂) = tprod g h₁ * tprod (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) :=
  Group.NonabelianTensorProduct.tprod_mul_right g h₁ h₂

/-- The canonical pairing `tprod : G → G → NonabelianTensorSquare G` is crossed-bilinear. -/
theorem isCrossedBilinear_tprod : IsCrossedBilinear (tprod (G := G)) :=
  Group.NonabelianTensorProduct.isNonabelianTensorMap_tprod

@[simp, grind =]
theorem tprod_one_left (h : G) : tprod (1 : G) h = 1 :=
  Group.NonabelianTensorProduct.tprod_one_left h

@[simp, grind =]
theorem tprod_one_right (g : G) : tprod g (1 : G) = 1 :=
  Group.NonabelianTensorProduct.tprod_one_right g

/-- Left-inverse expansion $g^{-1} \otimes h = (g \otimes g^{-1} h g)^{-1}$ in $G \otimes G$. -/
theorem tprod_inv_left (g h : G) : tprod g⁻¹ h = (tprod g (g⁻¹ * h * g))⁻¹ := by
  have ht := Group.NonabelianTensorProduct.tprod_inv_left
    (φ := MulAut.conj (G := G)) (ψ := MulAut.conj (G := G)) g h
  rw [MulAut.conj_apply, inv_inv] at ht
  exact ht

/-- Right-inverse expansion $g \otimes h^{-1} = (h^{-1} g h \otimes h)^{-1}$ in $G \otimes G$. -/
theorem tprod_inv_right (g h : G) : tprod g h⁻¹ = (tprod (h⁻¹ * g * h) h)⁻¹ := by
  have ht := Group.NonabelianTensorProduct.tprod_inv_right
    (φ := MulAut.conj (G := G)) (ψ := MulAut.conj (G := G)) g h
  rw [MulAut.conj_apply, inv_inv] at ht
  exact ht

/-- Universal property of the non-abelian tensor square: any crossed-bilinear map
$f : G \to G \to Q$ descends to a group homomorphism $(G \otimes G) \to_* Q$. -/
@[expose]
def lift (f : G → G → Q) (hf : IsCrossedBilinear f) : NonabelianTensorSquare G →* Q :=
  Group.NonabelianTensorProduct.lift f hf

@[simp, grind =]
theorem lift_tprod (f : G → G → Q) (hf : IsCrossedBilinear f) (g h : G) :
    lift f hf (tprod g h) = f g h :=
  Group.NonabelianTensorProduct.lift_tprod f hf g h

/-- Two group homomorphisms out of $G \otimes G$ are equal if they agree on all generators
$g_1 \otimes g_2$. -/
@[ext]
theorem hom_ext {Φ Ψ : NonabelianTensorSquare G →* Q}
    (h : ∀ g₁ g₂ : G, Φ (tprod g₁ g₂) = Ψ (tprod g₁ g₂)) : Φ = Ψ :=
  Group.NonabelianTensorProduct.hom_ext h

/-- Group homomorphisms out of $G \otimes G$ agree iff they agree on all generators. -/
theorem hom_eq_iff {Φ Ψ : NonabelianTensorSquare G →* Q} :
    Φ = Ψ ↔ ∀ g₁ g₂ : G, Φ (tprod g₁ g₂) = Ψ (tprod g₁ g₂) :=
  Group.NonabelianTensorProduct.hom_eq_iff

/-- Uniqueness in the universal property of $G \otimes G$. -/
theorem lift_unique {f : G → G → Q} (hf : IsCrossedBilinear f)
    {Φ : NonabelianTensorSquare G →* Q} (hΦ : ∀ g h : G, Φ (tprod g h) = f g h) :
    Φ = lift f hf :=
  Group.NonabelianTensorProduct.lift_unique hf hΦ

/-- Equivalence between group homomorphisms $(G \otimes G) \to_* Q$ and crossed-bilinear maps
$G \to G \to Q$. -/
@[expose]
def liftEquiv :
    (NonabelianTensorSquare G →* Q) ≃ {f : G → G → Q // IsCrossedBilinear f} :=
  Group.NonabelianTensorProduct.liftEquiv

@[simp, grind =]
theorem liftEquiv_apply_coe (Φ : NonabelianTensorSquare G →* Q) (g h : G) :
    (liftEquiv Φ : G → G → Q) g h = Φ (tprod g h) := by rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (f : {f : G → G → Q // IsCrossedBilinear f}) :
    liftEquiv.symm f = lift f.val f.property := by rfl

end Universal

section Functoriality

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Functorial group homomorphism $(G \otimes G) \to_* (H \otimes H)$ induced by a group
homomorphism $\varphi : G \to_* H$, sending $g \otimes h \mapsto \varphi(g) \otimes \varphi(h)$.
-/
@[expose]
def map (φ : G →* H) : NonabelianTensorSquare G →* NonabelianTensorSquare H :=
  Group.NonabelianTensorProduct.map φ φ
    (fun _ _ ↦ by simp [MulAut.conj_apply])
    (fun _ _ ↦ by simp [MulAut.conj_apply])

@[simp, grind =]
theorem map_tprod (φ : G →* H) (g h : G) :
    map φ (tprod g h) = tprod (φ g) (φ h) :=
  Group.NonabelianTensorProduct.map_tprod _ _ _ _ g h

@[simp]
theorem map_id :
    map (MonoidHom.id G) = MonoidHom.id (NonabelianTensorSquare G) := by
  ext g h; simp

/-- Functoriality of `map` with respect to composition of group homomorphisms. -/
theorem map_comp (ψ : H →* K) (φ : G →* H) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext g h; simp

@[simp]
theorem map_comp_apply (ψ : H →* K) (φ : G →* H) (x : NonabelianTensorSquare G) :
    map ψ (map φ x) = map (ψ.comp φ) x :=
  (DFunLike.congr_fun (map_comp ψ φ) x).symm

/-- A surjective group homomorphism $\varphi : G \to_* H$ induces a surjective homomorphism
$G \otimes G \to_* H \otimes H$. -/
theorem map_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := by
  rw [← MonoidHom.range_eq_top]
  refine Group.NonabelianTensorProduct.eq_top_of_forall_tprod_mem fun h₁ h₂ ↦ ?_
  obtain ⟨g₁, rfl⟩ := hφ h₁
  obtain ⟨g₂, rfl⟩ := hφ h₂
  exact ⟨tprod g₁ g₂, map_tprod φ g₁ g₂⟩

/-- Group isomorphism $(G \otimes G) \simeq_* (H \otimes H)$ induced by $e : G \simeq_* H$. -/
def mapEquiv (e : G ≃* H) : NonabelianTensorSquare G ≃* NonabelianTensorSquare H :=
  { map e.toMonoidHom with
    invFun := map e.symm.toMonoidHom
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp }

@[simp, grind =]
theorem mapEquiv_apply (e : G ≃* H) (x : NonabelianTensorSquare G) :
    mapEquiv e x = map e.toMonoidHom x := by rfl

@[simp]
theorem mapEquiv_symm (e : G ≃* H) : (mapEquiv e).symm = mapEquiv e.symm := by rfl

@[simp]
theorem mapEquiv_refl :
    mapEquiv (MulEquiv.refl G) = MulEquiv.refl (NonabelianTensorSquare G) := by
  ext x; change map (MonoidHom.id G) x = x; simp

/-- Transitivity of `mapEquiv` under composition of group isomorphisms. -/
theorem mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext x; simp

/-- Left conjugation action of $G$ on $G \otimes G$ as a group homomorphism
$G \to_* \mathrm{MulAut}(G \otimes G)$. -/
@[expose]
def conjAut : G →* MulAut (NonabelianTensorSquare G) :=
  Group.NonabelianTensorProduct.actionLeft (MulAut.conj (G := G)) (MulAut.conj (G := G))

/-- Action of `conjAut x` on a pure generator $g \otimes h$. -/
@[simp, grind =]
theorem conjAut_apply_tprod (x g h : G) :
    conjAut x (tprod g h) = tprod (x * g * x⁻¹) (x * h * x⁻¹) :=
  Group.NonabelianTensorProduct.actionLeft_tprod x g h

end Functoriality

section Commutator

variable {G H : Type*} [Group G] [Group H]

/-- The canonical commutator homomorphism $\kappa_G : (G \otimes G) \to_* G$ sending each
generator $g \otimes h$ to $[g, h] = g h g^{-1} h^{-1}$. -/
@[expose]
def commutatorHom : NonabelianTensorSquare G →* G :=
  Group.NonabelianTensorProduct.boundaryLeft (MulAut.conj (G := G)) (MulAut.conj (G := G))

@[simp, grind =]
theorem commutatorHom_tprod (g h : G) :
    commutatorHom (tprod g h) = ⁅g, h⁆ := by
  rw [commutatorHom, tprod, Group.NonabelianTensorProduct.boundaryLeft_tprod, MulAut.conj_apply,
    commutatorElement_def]
  group

/-- Naturality of `commutatorHom` with respect to any homomorphism $\varphi : G \to_* H$. -/
theorem map_comp_commutatorHom (φ : G →* H) :
    φ.comp commutatorHom = commutatorHom.comp (map φ) := by
  ext g h; simp

/-- The image of $\kappa_G : (G \otimes G) \to_* G$ equals the commutator subgroup $[G, G]$. -/
theorem range_commutatorHom : (commutatorHom (G := G)).range = commutator G := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine Group.NonabelianTensorProduct.induction_on
      (P := fun x ↦ commutatorHom x ∈ commutator G) x ?_ ?_ ?_ ?_
    · rw [map_one]; exact (commutator G).one_mem
    · intro g h
      change commutatorHom (tprod g h) ∈ commutator G
      rw [commutatorHom_tprod, _root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    · intro g h ih
      rw [map_inv]; exact (commutator G).inv_mem ih
    · intro x₁ x₂ ih₁ ih₂
      rw [map_mul]; exact (commutator G).mul_mem ih₁ ih₂
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    rintro g₁ - g₂ -
    exact ⟨tprod g₁ g₂, commutatorHom_tprod g₁ g₂⟩

/-- When $G$ is perfect, $\kappa_G : (G \otimes G) \to_* G$ is surjective. -/
theorem commutatorHom_surjective_of_isPerfect [Group.IsPerfect G] :
    Function.Surjective (commutatorHom (G := G)) := by
  rw [← MonoidHom.range_eq_top, range_commutatorHom, Group.IsPerfect.commutator_eq_top]

end Commutator

/-! ### 2. Crossed Module Structure, Swap Involution, and BJR Calculus -/

section CrossedModuleAndBJR

variable {G : Type*} [Group G]

/-- Canonical conjugation action of $G$ on `NonabelianTensorSquare G` via `conjAut`. -/
instance instMulDistribMulAction : MulDistribMulAction G (NonabelianTensorSquare G) where
  smul g x := conjAut g x
  one_smul x := by change conjAut (1 : G) x = x; rw [map_one, MulAut.one_apply]
  mul_smul g₁ g₂ x := by
    change conjAut (g₁ * g₂) x = conjAut g₁ (conjAut g₂ x); rw [map_mul, MulAut.mul_apply]
  smul_one g := map_one (conjAut g)
  smul_mul g x y := map_mul (conjAut g) x y

/-- Scalar multiplication by $g : G$ on `NonabelianTensorSquare G` is `conjAut g`. -/
theorem smul_def (g : G) (x : NonabelianTensorSquare G) : g • x = conjAut g x := by rfl

/-- Action of $g : G$ on `tprod x y` conjugates both factors by $g$. -/
@[simp, grind =]
theorem smul_tprod (g x y : G) :
    g • tprod x y = tprod (g * x * g⁻¹) (g * y * g⁻¹) :=
  conjAut_apply_tprod g x y

/-- `commutatorHom : NonabelianTensorSquare G →* G` is a precrossed module under conjugation. -/
instance instIsPrecrossedModuleCommutatorHom : IsPrecrossedModule (commutatorHom (G := G)) where
  bdy_smul g t := Group.NonabelianTensorProduct.boundaryLeft_actionLeft g t

/-- Double-conjugation identity in $G \otimes G$:
$((x y) \cdot (a \otimes b))(x \otimes y) = (x \otimes y)((y x) \cdot (a \otimes b))$. -/
theorem smul_tprod_mul_tprod_eq (x y a b : G) :
    ((x * y) • tprod a b) * tprod x y = tprod x y * ((y * x) • tprod a b) := by
  have h1 : x • tprod a (y * b) = (x • tprod a y) * ((x * y) • tprod a b) := by
    rw [tprod_mul_right, smul_mul', ← smul_tprod y a b, smul_smul]
  have h2 : tprod (x * a) y = (x • tprod a y) * tprod x y := by
    rw [tprod_mul_left, smul_tprod]
  have h3 : tprod (x * a) b = (x • tprod a b) * tprod x b := by
    rw [tprod_mul_left, smul_tprod]
  have h4 : tprod x (y * b) = tprod x y * (y • tprod x b) := by
    rw [tprod_mul_right, smul_tprod]
  have h5 : tprod (x * a) (y * b) = tprod (x * a) y * (y • tprod (x * a) b) := by
    rw [tprod_mul_right, smul_tprod]
  refine mul_left_cancel (a := x • tprod a y) (mul_right_cancel (b := y • tprod x b) ?_)
  calc (x • tprod a y) * (((x * y) • tprod a b) * tprod x y) * (y • tprod x b)
      = ((x • tprod a y) * ((x * y) • tprod a b)) * (tprod x y * (y • tprod x b)) := by group
    _ = (x • tprod a (y * b)) * tprod x (y * b) := by rw [← h1, ← h4]
    _ = (x • tprod a (y * b)) * tprod x (y * b) := rfl
    _ = tprod (x * a) (y * b) := by rw [tprod_mul_left, smul_tprod]
    _ = ((x • tprod a y) * tprod x y) * (((y * x) • tprod a b) * (y • tprod x b)) := by
        rw [h5, h2, h3, smul_mul', smul_smul]
    _ = (x • tprod a y) * (tprod x y * ((y * x) • tprod a b)) * (y • tprod x b) := by group

/-- Brown–Loday theorem: `commutatorHom : NonabelianTensorSquare G →* G` is a crossed module. -/
instance instIsCrossedModuleCommutatorHom : IsCrossedModule (commutatorHom (G := G)) where
  peiffer t s := Group.NonabelianTensorProduct.peiffer_actionLeft_boundaryLeft t s

/-- The kernel $J_2(G) = \ker(\kappa_G)$ is central in $G \otimes G$. -/
theorem ker_commutatorHom_le_center :
    (commutatorHom (G := G)).ker ≤ Subgroup.center (NonabelianTensorSquare G) :=
  Group.NonabelianTensorProduct.ker_boundaryLeft_le_center

/-- Canonical isomorphism $\pi_1(\kappa_G) \simeq_* G^{\mathrm{ab}}$. -/
def piOneCommutatorHomMulEquiv :
    IsPrecrossedModule.PiOne (commutatorHom (G := G)) ≃* Group.Abelianization G :=
  QuotientGroup.quotientMulEquivOfEq (range_commutatorHom (G := G))

@[simp, grind =]
theorem piOneCommutatorHomMulEquiv_mk (g : G) :
    piOneCommutatorHomMulEquiv (G := G)
        (QuotientGroup.mk (s := (commutatorHom (G := G)).range) g) =
      Group.Abelianization.of g := by
  dsimp only [piOneCommutatorHomMulEquiv]
  exact QuotientGroup.quotientMulEquivOfEq_mk (range_commutatorHom (G := G)) g

private lemma isCrossedBilinear_swap :
    IsCrossedBilinear (fun g h : G ↦ (tprod h g)⁻¹) :=
  isCrossedBilinear_iff.mpr
    ⟨fun g₁ g₂ h ↦ by rw [tprod_mul_right, mul_inv_rev],
     fun g h₁ h₂ ↦ by rw [tprod_mul_left, mul_inv_rev]⟩

/-- The involutive swap automorphism $\sigma : G \otimes G \xrightarrow{\sim} G \otimes G$
sending $g \otimes h \mapsto (h \otimes g)^{-1}$. -/
def swapAut : NonabelianTensorSquare G ≃* NonabelianTensorSquare G :=
  let φ : NonabelianTensorSquare G →* NonabelianTensorSquare G :=
    lift (fun g h ↦ (tprod h g)⁻¹) isCrossedBilinear_swap
  { φ with
    invFun := φ
    left_inv := fun x ↦ by
      change (φ.comp φ) x = x
      have hid : φ.comp φ = MonoidHom.id (NonabelianTensorSquare G) := by
        ext g h
        dsimp only [φ]
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, lift_tprod, map_inv, lift_tprod, inv_inv]
      exact DFunLike.congr_fun hid x
    right_inv := fun x ↦ by
      change (φ.comp φ) x = x
      have hid : φ.comp φ = MonoidHom.id (NonabelianTensorSquare G) := by
        ext g h
        dsimp only [φ]
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, lift_tprod, map_inv, lift_tprod, inv_inv]
      exact DFunLike.congr_fun hid x }

@[simp, grind =]
theorem swapAut_tprod (g h : G) : swapAut (tprod g h) = (tprod h g)⁻¹ :=
  lift_tprod (fun g h ↦ (tprod h g)⁻¹) isCrossedBilinear_swap g h

/-- Vanishing symmetry in $G \otimes G$: $g \otimes h = 1$ if and only if $h \otimes g = 1$. -/
theorem tprod_eq_one_iff_swap (g h : G) : tprod g h = 1 ↔ tprod h g = 1 := by
  constructor <;> intro eq1
  · have h2 := congrArg swapAut eq1
    simpa [swapAut_tprod] using h2
  · have h2 := congrArg swapAut eq1
    simpa [swapAut_tprod] using h2

/-- BJR inverse rule: $x \cdot (x^{-1} \otimes h) = (x \otimes h)^{-1}$. -/
theorem tprod_inv_left_smul (x h : G) : x • tprod x⁻¹ h = (tprod x h)⁻¹ := by
  have h1 : x * x⁻¹ * x⁻¹ = x⁻¹ := by group
  have h2 : x⁻¹ * (x * h * x⁻¹) * x = h := by group
  rw [smul_tprod, h1, tprod_inv_left, h2]

/-- BJR inverse rule: $h \cdot (x \otimes h^{-1}) = (x \otimes h)^{-1}$. -/
theorem tprod_inv_right_smul (x h : G) : h • tprod x h⁻¹ = (tprod x h)⁻¹ := by
  have h1 : h * h⁻¹ * h⁻¹ = h⁻¹ := by group
  have h2 : h⁻¹ * (h * x * h⁻¹) * h = x := by group
  rw [smul_tprod, h1, tprod_inv_right, h2]

/-- BJR commutator-left rule: $[x, h] \otimes y = (x \otimes h)(y \cdot (x \otimes h)^{-1})$. -/
theorem tprod_commutatorElement_left (x h y : G) :
    tprod ⁅x, h⁆ y = tprod x h * (y • (tprod x h)⁻¹) := by
  have hb := Group.NonabelianTensorProduct.tprod_boundaryLeft
    (φ := MulAut.conj (G := G)) (ψ := MulAut.conj (G := G)) (tprod x h) y
  have hbd : Group.NonabelianTensorProduct.boundaryLeft
      (MulAut.conj (G := G)) (MulAut.conj (G := G)) (tprod x h) = ⁅x, h⁆ :=
    commutatorHom_tprod x h
  have hact : Group.NonabelianTensorProduct.actionRight
      (MulAut.conj (G := G)) (MulAut.conj (G := G)) y (tprod x h) = y • tprod x h := by
    change Group.NonabelianTensorProduct.actionRight
      (MulAut.conj (G := G)) (MulAut.conj (G := G)) y
      (Group.NonabelianTensorProduct.tprod (MulAut.conj (G := G)) (MulAut.conj (G := G)) x h) =
      y • tprod x h
    rw [Group.NonabelianTensorProduct.actionRight_tprod, MulAut.conj_apply]
    exact (smul_tprod y x h).symm
  rw [hbd, hact] at hb
  change tprod ⁅x, h⁆ y = tprod x h * (y • tprod x h)⁻¹ at hb
  rw [hb, smul_inv']

/-- BJR commutator-right rule: $y \otimes [x, h] = (y \cdot (x \otimes h))(x \otimes h)^{-1}$. -/
theorem tprod_commutatorElement_right (y x h : G) :
    tprod y ⁅x, h⁆ = (y • tprod x h) * (tprod x h)⁻¹ := by
  have hb := Group.NonabelianTensorProduct.tprod_boundaryRight
    (φ := MulAut.conj (G := G)) (ψ := MulAut.conj (G := G)) y (tprod x h)
  have hbd : Group.NonabelianTensorProduct.boundaryRight
      (MulAut.conj (G := G)) (MulAut.conj (G := G)) (tprod x h) = ⁅x, h⁆ := by
    rw [tprod, Group.NonabelianTensorProduct.boundaryRight_tprod, MulAut.conj_apply,
      commutatorElement_def]
  have hact : Group.NonabelianTensorProduct.actionLeft
      (MulAut.conj (G := G)) (MulAut.conj (G := G)) y (tprod x h) = y • tprod x h :=
    conjAut_apply_tprod y x h
  rw [hbd, hact] at hb
  exact hb

/-- Diagonal elements $x \otimes x$ are invariant under the conjugation action of $G$. -/
theorem smul_tprod_self (y x : G) : y • tprod x x = tprod x x := by
  have h := tprod_commutatorElement_left x x y
  rw [commutatorElement_self, tprod_one_left] at h
  have hinv : (y • (tprod x x)⁻¹) = (tprod x x)⁻¹ := eq_inv_of_mul_eq_one_right h.symm
  rw [smul_inv'] at hinv
  exact inv_inj.mp hinv

/-- BJR commutator formula on pure generators:
$[x \otimes h, y \otimes k] = [x, h] \otimes [y, k]$. -/
theorem commutatorElement_tprod_tprod (x h y k : G) :
    ⁅tprod x h, tprod y k⁆ = tprod ⁅x, h⁆ ⁅y, k⁆ := by
  have hp := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod x h) (tprod y k)
  rw [commutatorHom_tprod] at hp
  calc ⁅tprod x h, tprod y k⁆
      = (tprod x h * tprod y k * (tprod x h)⁻¹) * (tprod y k)⁻¹ := by
        rw [commutatorElement_def]
    _ = (⁅x, h⁆ • tprod y k) * (tprod y k)⁻¹ := by rw [hp]
    _ = tprod ⁅x, h⁆ ⁅y, k⁆ := (tprod_commutatorElement_right ⁅x, h⁆ y k).symm

/-- For all elements $u, v \in G \otimes G$, $[u, v] = \kappa_G(u) \otimes \kappa_G(v)$. -/
theorem tprod_commutatorHom_eq_commutatorElement (u v : NonabelianTensorSquare G) :
    tprod (commutatorHom u) (commutatorHom v) = ⁅u, v⁆ := by
  have step1 : ∀ (x h : G) (v : NonabelianTensorSquare G),
      tprod (commutatorHom (tprod x h)) (commutatorHom v) = ⁅tprod x h, v⁆ := by
    intro x h v
    refine Group.NonabelianTensorProduct.induction_on
      (P := fun w ↦ tprod (commutatorHom (tprod x h)) (commutatorHom w) = ⁅tprod x h, w⁆)
      v ?_ ?_ ?_ ?_
    · simp
    · intro y k
      change tprod (commutatorHom (tprod x h)) (commutatorHom (tprod y k)) =
        ⁅tprod x h, tprod y k⁆
      rw [commutatorHom_tprod, commutatorHom_tprod, commutatorElement_tprod_tprod]
    · intro y k _
      change tprod (commutatorHom (tprod x h)) (commutatorHom (tprod y k)⁻¹) =
        ⁅tprod x h, (tprod y k)⁻¹⁆
      rw [map_inv, commutatorHom_tprod]
      have hp2 := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod x h) (tprod y k)⁻¹
      rw [commutatorHom_tprod] at hp2
      have hc : ⁅tprod x h, (tprod y k)⁻¹⁆ = (⁅x, h⁆ • (tprod y k)⁻¹) * tprod y k := by
        rw [commutatorElement_def, inv_inv, ← hp2]
      rw [commutatorHom_tprod, hc]
      calc tprod ⁅x, h⁆ ⁅y, k⁆⁻¹
          = (tprod (⁅y, k⁆⁻¹ * ⁅x, h⁆ * ⁅y, k⁆) ⁅y, k⁆)⁻¹ := tprod_inv_right ⁅x, h⁆ ⁅y, k⁆
        _ = (((⁅y, k⁆⁻¹ * ⁅x, h⁆ * ⁅y, k⁆) • tprod y k) * (tprod y k)⁻¹)⁻¹ := by
            rw [tprod_commutatorElement_right]
        _ = tprod y k * ((⁅y, k⁆⁻¹ * ⁅x, h⁆ * ⁅y, k⁆) • tprod y k)⁻¹ := by group
        _ = tprod y k * (⁅y, k⁆⁻¹ • (⁅x, h⁆ • (⁅y, k⁆ • tprod y k))⁻¹) := by
            rw [← smul_inv', ← smul_smul, ← smul_smul, smul_inv', smul_inv']
        _ = tprod y k * (⁅y, k⁆⁻¹ • (⁅x, h⁆ • tprod y k)⁻¹) := by
            have hfix : ⁅y, k⁆ • tprod y k = tprod y k := by
              have hpi := IsCrossedModule.peiffer (bdy := commutatorHom) (tprod y k) (tprod y k)
              rw [commutatorHom_tprod] at hpi
              rw [hpi]; group
            rw [hfix]
        _ = tprod y k * ((tprod y k)⁻¹ * (⁅x, h⁆ • tprod y k)⁻¹ * tprod y k) := by
            have hbi := IsCrossedModule.bdy_inv_smul (bdy := commutatorHom)
              (tprod y k) (⁅x, h⁆ • tprod y k)⁻¹
            rw [commutatorHom_tprod] at hbi
            rw [hbi]
        _ = (⁅x, h⁆ • tprod y k)⁻¹ * tprod y k := by group
        _ = (⁅x, h⁆ • (tprod y k)⁻¹) * tprod y k := by rw [smul_inv']
    · intro z₁ z₂ ih₁ ih₂
      rw [map_mul, tprod_mul_right]
      have hright : tprod (commutatorHom z₁ * commutatorHom (tprod x h) *
            (commutatorHom z₁)⁻¹) (commutatorHom z₁ * commutatorHom z₂ *
            (commutatorHom z₁)⁻¹) =
          commutatorHom z₁ • tprod (commutatorHom (tprod x h)) (commutatorHom z₂) := by
        rw [smul_tprod]
      rw [hright, ih₁, ih₂]
      have hp := IsCrossedModule.peiffer (bdy := commutatorHom) z₁ ⁅tprod x h, z₂⁆
      rw [hp]
      simp only [commutatorElement_def]
      group
  refine Group.NonabelianTensorProduct.induction_on
    (P := fun w ↦ tprod (commutatorHom w) (commutatorHom v) = ⁅w, v⁆) u ?_ ?_ ?_ ?_
  · simp
  · intro x h
    exact step1 x h v
  · intro x h _
    change tprod (commutatorHom (tprod x h)⁻¹) (commutatorHom v) = ⁅(tprod x h)⁻¹, v⁆
    rw [map_inv]
    have hx := step1 x h v
    rw [tprod_inv_left]
    have hpe : (commutatorHom (tprod x h))⁻¹ • ⁅tprod x h, v⁆⁻¹ =
        (tprod x h)⁻¹ * ⁅tprod x h, v⁆⁻¹ * tprod x h :=
      IsCrossedModule.bdy_inv_smul (bdy := commutatorHom) (tprod x h) ⁅tprod x h, v⁆⁻¹
    calc (tprod (commutatorHom (tprod x h))
            ((commutatorHom (tprod x h))⁻¹ * commutatorHom v * commutatorHom (tprod x h)))⁻¹
        = (tprod (commutatorHom (tprod x h))
            (commutatorHom ((commutatorHom (tprod x h))⁻¹ • v)))⁻¹ := by
            rw [IsPrecrossedModule.bdy_inv_smul (bdy := commutatorHom)]
      _ = ((commutatorHom (tprod x h))⁻¹ •
            tprod (commutatorHom (tprod x h)) (commutatorHom v))⁻¹ := by
            rw [IsPrecrossedModule.bdy_inv_smul (bdy := commutatorHom), smul_tprod]
            have hconj1 : (commutatorHom (tprod x h))⁻¹ * commutatorHom (tprod x h) *
                commutatorHom (tprod x h) = commutatorHom (tprod x h) := by group
            rw [inv_inv, hconj1]
      _ = (commutatorHom (tprod x h))⁻¹ • ⁅tprod x h, v⁆⁻¹ := by
            rw [hx, smul_inv']
      _ = (tprod x h)⁻¹ * ⁅tprod x h, v⁆⁻¹ * tprod x h := hpe
      _ = ⁅(tprod x h)⁻¹, v⁆ := by simp only [commutatorElement_def]; group
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul, tprod_mul_left]
    have hleft : tprod (commutatorHom z₁ * commutatorHom z₂ *
          (commutatorHom z₁)⁻¹) (commutatorHom z₁ * commutatorHom v *
          (commutatorHom z₁)⁻¹) =
        commutatorHom z₁ • tprod (commutatorHom z₂) (commutatorHom v) := by
      rw [smul_tprod]
    rw [hleft, ih₂, ih₁]
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom) z₁ ⁅z₂, v⁆
    rw [hp]
    simp only [commutatorElement_def]
    group

/-- Every element in the commutator subgroup $[G, G]$ has trivial diagonal tensor:
$x \in [G, G] \implies x \otimes x = 1$. -/
theorem tprod_self_mem_commutator_eq_one {x : G} (hx : x ∈ commutator G) : tprod x x = 1 := by
  rw [← range_commutatorHom] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [tprod_commutatorHom_eq_commutatorElement, commutatorElement_self]

/-- Left multiplicativity for commuting factors: if $g_1, g_2$ commute with each other and with
$h$, then $(g_1 g_2) \otimes h = (g_1 \otimes h)(g_2 \otimes h)$. -/
theorem tprod_mul_left_of_commute {g₁ g₂ h : G} (h₁₂ : Commute g₁ g₂) (h₁h : Commute g₁ h) :
    tprod (g₁ * g₂) h = tprod g₁ h * tprod g₂ h := by
  rw [tprod_mul_left, h₁₂.eq, mul_inv_cancel_right, h₁h.eq, mul_inv_cancel_right]
  have hcomm : tprod g₂ h * tprod g₁ h = tprod g₁ h * tprod g₂ h := by
    rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_tprod_tprod,
      commutatorElement_eq_one_iff_mul_comm.mpr h₁h.eq, tprod_one_right]
  exact hcomm

/-- Right multiplicativity for commuting factors: if $h_1, h_2$ commute with each other and with
$g$, then $g \otimes (h_1 h_2) = (g \otimes h_1)(g \otimes h_2)$. -/
theorem tprod_mul_right_of_commute {g h₁ h₂ : G} (h₁₂ : Commute h₁ h₂) (hgh : Commute g h₁) :
    tprod g (h₁ * h₂) = tprod g h₁ * tprod g h₂ := by
  rw [tprod_mul_right, hgh.symm.eq, mul_inv_cancel_right, h₁₂.eq, mul_inv_cancel_right]

private lemma tprod_pow_left_of_commute {x y : G} (hxy : Commute x y) (m : ℕ) :
    tprod (x ^ m) y = (tprod x y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, tprod_mul_left_of_commute (Commute.pow_self x m) (hxy.pow_left m), ih]

private lemma tprod_pow_right_of_commute {x y : G} (hxy : Commute x y) (n : ℕ) :
    tprod x (y ^ n) = (tprod x y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ,
      tprod_mul_right_of_commute (Commute.pow_self y n) (hxy.pow_right n), ih]

/-- Commuting-power multiplicativity in $G \otimes G$: if $x$ and $y$ commute, then
$(x^m) \otimes (y^n) = (x \otimes y)^{mn}$ for all $m, n \in \mathbb{N}$. -/
theorem tprod_pow_pow_of_commute {x y : G} (hxy : Commute x y) (m n : ℕ) :
    tprod (x ^ m) (y ^ n) = (tprod x y) ^ (m * n) := by
  rw [tprod_pow_right_of_commute (hxy.pow_left m) n, tprod_pow_left_of_commute hxy m, ← pow_mul]

private lemma tprod_zpow_left_of_commute {x y : G} (hxy : Commute x y) (m : ℤ) :
    tprod (x ^ m) y = (tprod x y) ^ m := by
  cases m with
  | ofNat m => simpa using tprod_pow_left_of_commute hxy m
  | negSucc m =>
    simp only [zpow_negSucc]
    have hc : Commute (x ^ (m + 1)) y := hxy.pow_left (m + 1)
    rw [tprod_inv_left, show (x ^ (m + 1))⁻¹ * y * (x ^ (m + 1)) = y by
      rw [mul_assoc, hc.symm.eq, inv_mul_cancel_left], tprod_pow_left_of_commute hxy (m + 1)]

private lemma tprod_zpow_right_of_commute {x y : G} (hxy : Commute x y) (n : ℤ) :
    tprod x (y ^ n) = (tprod x y) ^ n := by
  cases n with
  | ofNat n => simpa using tprod_pow_right_of_commute hxy n
  | negSucc n =>
    simp only [zpow_negSucc]
    have hc : Commute x (y ^ (n + 1)) := hxy.pow_right (n + 1)
    rw [tprod_inv_right, show (y ^ (n + 1))⁻¹ * x * (y ^ (n + 1)) = x by
      rw [mul_assoc, hc.eq, inv_mul_cancel_left], tprod_pow_right_of_commute hxy (n + 1)]

/-- Commuting-integer-power multiplicativity in $G \otimes G$: if $x$ and $y$ commute, then
$(x^m) \otimes (y^n) = (x \otimes y)^{mn}$ for all $m, n \in \mathbb{Z}$. -/
theorem tprod_zpow_zpow_of_commute {x y : G} (hxy : Commute x y) (m n : ℤ) :
    tprod (x ^ m) (y ^ n) = (tprod x y) ^ (m * n) := by
  rw [tprod_zpow_right_of_commute (hxy.zpow_left m) n, tprod_zpow_left_of_commute hxy m, ← zpow_mul]

end CrossedModuleAndBJR

/-! ### 3. Diagonal Subgroup $\nabla(G)$, Exterior Quotient, Finiteness, and Tensor Product -/

section NablaAndExterior

/-- The diagonal subgroup $\nabla(G) := \langle g \otimes g \mid g \in G \rangle \le G \otimes G$.
-/
def nablaSubgroup (G : Type*) [Group G] : Subgroup (NonabelianTensorSquare G) :=
  Subgroup.closure {t : NonabelianTensorSquare G | ∃ g : G, t = tprod g g}

/-- Definitional unfolding of `NonabelianTensorSquare.nablaSubgroup`. -/
lemma nablaSubgroup_def (G : Type*) [Group G] :
    nablaSubgroup G = Subgroup.closure {t : NonabelianTensorSquare G | ∃ g : G, t = tprod g g} :=
  by rfl

/-- Every diagonal generator $g \otimes g$ belongs to $\nabla(G)$. -/
theorem tprod_self_mem_nablaSubgroup {G : Type*} [Group G] (g : G) :
    tprod g g ∈ nablaSubgroup G :=
  Subgroup.subset_closure ⟨g, rfl⟩

/-- $\nabla(G)$ is contained in $J_2(G) = \ker(\kappa_G)$. -/
theorem nablaSubgroup_le_ker_commutatorHom {G : Type*} [Group G] :
    nablaSubgroup G ≤ (commutatorHom (G := G)).ker := by
  rw [nablaSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨g, rfl⟩
  simp

/-- $\nabla(G)$ is central in $G \otimes G$. -/
theorem nablaSubgroup_le_center {G : Type*} [Group G] :
    nablaSubgroup G ≤ Subgroup.center (NonabelianTensorSquare G) :=
  le_trans nablaSubgroup_le_ker_commutatorHom ker_commutatorHom_le_center

/-- $\nabla(G)$ is a normal subgroup of $G \otimes G$. -/
instance instNormalNablaSubgroup (G : Type*) [Group G] : (nablaSubgroup G).Normal :=
  Subgroup.normal_of_le_center nablaSubgroup_le_center

private def topTopTensorFwd (G : Type*) [Group G] :
    Group.NonabelianTensorProduct
        ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤) →*
      NonabelianTensorSquare G :=
  Group.NonabelianTensorProduct.map Subgroup.topEquiv.toMonoidHom
    Subgroup.topEquiv.toMonoidHom
    (fun h k ↦ by
      simp only [MulEquiv.coe_toMonoidHom, Subgroup.topEquiv_apply,
        Subgroup.coe_conjActionOn_apply, MulAut.conj_apply])
    (fun k h ↦ by
      simp only [MulEquiv.coe_toMonoidHom, Subgroup.topEquiv_apply,
        Subgroup.coe_conjActionOn_apply, MulAut.conj_apply])

private def topTopTensorBwd (G : Type*) [Group G] :
    NonabelianTensorSquare G →*
      Group.NonabelianTensorProduct
        ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤) :=
  Group.NonabelianTensorProduct.map Subgroup.topEquiv.symm.toMonoidHom
    Subgroup.topEquiv.symm.toMonoidHom
    (fun g h ↦ Subtype.ext (by simp [MulAut.conj_apply]))
    (fun h g ↦ Subtype.ext (by simp [MulAut.conj_apply]))

/-- Canonical group isomorphism between the subgroup tensor product
`((⊤ : Subgroup G).conjActionOn ⊤) ⊗ ((⊤ : Subgroup G).conjActionOn ⊤)` and
`NonabelianTensorSquare G`, induced by `Subgroup.topEquiv`. -/
def topTopTensorMulEquiv (G : Type*) [Group G] :
    Group.NonabelianTensorProduct
        ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤) ≃*
      NonabelianTensorSquare G where
  toFun := topTopTensorFwd G
  invFun := topTopTensorBwd G
  map_mul' := (topTopTensorFwd G).map_mul
  left_inv x := by
    have h : (topTopTensorBwd G).comp (topTopTensorFwd G) = MonoidHom.id _ :=
      Group.NonabelianTensorProduct.hom_ext fun h k ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, topTopTensorFwd, topTopTensorBwd,
          Group.NonabelianTensorProduct.map_tprod, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply]
    exact DFunLike.congr_fun h x
  right_inv y := by
    have h : (topTopTensorFwd G).comp (topTopTensorBwd G) = MonoidHom.id _ :=
      Group.NonabelianTensorProduct.hom_ext fun g h ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, topTopTensorFwd, topTopTensorBwd,
          Group.NonabelianTensorProduct.map_tprod, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply]
    exact DFunLike.congr_fun h y

@[simp, grind =]
theorem topTopTensorMulEquiv_tprod {G : Type*} [Group G] (h k : ↥(⊤ : Subgroup G)) :
    topTopTensorMulEquiv G
        (Group.NonabelianTensorProduct.tprod
          ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤) h k) =
      tprod (h : G) (k : G) := by
  change topTopTensorFwd G
    (Group.NonabelianTensorProduct.tprod
      ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤) h k) =
    tprod (h : G) (k : G)
  dsimp only [topTopTensorFwd]
  rw [Group.NonabelianTensorProduct.map_tprod]
  rfl

@[simp, grind =]
theorem topTopTensorMulEquiv_symm_tprod {G : Type*} [Group G] (g h : G) :
    (topTopTensorMulEquiv G).symm (tprod g h) =
      Group.NonabelianTensorProduct.tprod
        ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤)
        ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩ := by
  change topTopTensorBwd G (tprod g h) = _
  dsimp only [topTopTensorBwd, tprod]
  rw [Group.NonabelianTensorProduct.map_tprod]
  rfl

/-- Bridge identifying `NonabelianTensorSquare.nablaSubgroup G` with the image of
`(⊤ : Subgroup G).nablaSubgroup ⊤` under `topTopTensorMulEquiv G`. -/
theorem nablaSubgroup_eq_map_top (G : Type*) [Group G] :
    nablaSubgroup G =
      ((⊤ : Subgroup G).nablaSubgroup ⊤).map (topTopTensorMulEquiv G).toMonoidHom := by
  rw [nablaSubgroup_def, Subgroup.nablaSubgroup_def, MonoidHom.map_closure]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨_, ⟨g, ⟨Subgroup.mem_top g, Subgroup.mem_top g⟩, rfl⟩, ?_⟩
    exact topTopTensorMulEquiv_tprod (⟨g, Subgroup.mem_top g⟩ : ↥(⊤ : Subgroup G))
      ⟨g, Subgroup.mem_top g⟩
  · rintro ⟨s, ⟨x, _, rfl⟩, rfl⟩
    exact ⟨x, topTopTensorMulEquiv_tprod
      (⟨x, Subgroup.mem_top x⟩ : ↥(⊤ : Subgroup G)) ⟨x, Subgroup.mem_top x⟩⟩

private lemma isCrossedBilinear_topTopWedge (G : Type*) [Group G] :
    IsCrossedBilinear (fun g h : G ↦
      Subgroup.NonabelianExterior.wedge
        (⟨g, Subgroup.mem_top g⟩ : ↥(⊤ : Subgroup G)) ⟨h, Subgroup.mem_top h⟩) := by
  refine isCrossedBilinear_iff.mpr ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · have hl := Subgroup.NonabelianExterior.wedge_mul_left
      (⟨g₁, Subgroup.mem_top g₁⟩ : ↥(⊤ : Subgroup G))
      ⟨g₂, Subgroup.mem_top g₂⟩ ⟨h, Subgroup.mem_top h⟩
    have e₀ : (⟨g₁ * g₂, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
        ⟨g₁, Subgroup.mem_top g₁⟩ * ⟨g₂, Subgroup.mem_top g₂⟩ := rfl
    have e₁ : (⟨g₁ * g₂ * g₁⁻¹, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
        ⟨g₁, Subgroup.mem_top g₁⟩ * ⟨g₂, Subgroup.mem_top g₂⟩ *
          (⟨g₁, Subgroup.mem_top g₁⟩)⁻¹ := rfl
    have e₂ : (⟨g₁ * h * g₁⁻¹, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
        (⊤ : Subgroup G).conjActionOn ⊤ ⟨g₁, Subgroup.mem_top g₁⟩
          ⟨h, Subgroup.mem_top h⟩ :=
      Subtype.ext (Subgroup.coe_conjActionOn_apply
        (⟨g₁, Subgroup.mem_top g₁⟩ : ↥(⊤ : Subgroup G)) ⟨h, Subgroup.mem_top h⟩).symm
    rw [e₀, e₁, e₂]
    exact hl
  · have hr := Subgroup.NonabelianExterior.wedge_mul_right
      (⟨g, Subgroup.mem_top g⟩ : ↥(⊤ : Subgroup G))
      ⟨h₁, Subgroup.mem_top h₁⟩ ⟨h₂, Subgroup.mem_top h₂⟩
    have e₀ : (⟨h₁ * h₂, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
        ⟨h₁, Subgroup.mem_top h₁⟩ * ⟨h₂, Subgroup.mem_top h₂⟩ := rfl
    have e₁ : (⟨h₁ * g * h₁⁻¹, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
        (⊤ : Subgroup G).conjActionOn ⊤ ⟨h₁, Subgroup.mem_top h₁⟩
          ⟨g, Subgroup.mem_top g⟩ :=
      Subtype.ext (Subgroup.coe_conjActionOn_apply
        (⟨h₁, Subgroup.mem_top h₁⟩ : ↥(⊤ : Subgroup G)) ⟨g, Subgroup.mem_top g⟩).symm
    have e₂ : (⟨h₁ * h₂ * h₁⁻¹, Subgroup.mem_top _⟩ : ↥(⊤ : Subgroup G)) =
        ⟨h₁, Subgroup.mem_top h₁⟩ * ⟨h₂, Subgroup.mem_top h₂⟩ *
          (⟨h₁, Subgroup.mem_top h₁⟩)⁻¹ := rfl
    rw [e₀, e₁, e₂]
    exact hr

private def quotientNablaTopTopLiftFwd (G : Type*) [Group G] :
    NonabelianTensorSquare G →* (⊤ : Subgroup G).NonabelianExterior ⊤ :=
  lift (fun g h : G ↦ Subgroup.NonabelianExterior.wedge
      (⟨g, Subgroup.mem_top g⟩ : ↥(⊤ : Subgroup G)) ⟨h, Subgroup.mem_top h⟩)
    (isCrossedBilinear_topTopWedge G)

private def quotientNablaTopTopFwd (G : Type*) [Group G] :
    NonabelianTensorSquare G ⧸ nablaSubgroup G →* (⊤ : Subgroup G).NonabelianExterior ⊤ :=
  QuotientGroup.lift (nablaSubgroup G) (quotientNablaTopTopLiftFwd G) (by
    rw [nablaSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, quotientNablaTopTopLiftFwd, lift_tprod]
    exact Subgroup.NonabelianExterior.wedge_self_of_mem_inf g
      ⟨Subgroup.mem_top g, Subgroup.mem_top g⟩)

private def quotientNablaTopTopBwd (G : Type*) [Group G] :
    (⊤ : Subgroup G).NonabelianExterior ⊤ →* NonabelianTensorSquare G ⧸ nablaSubgroup G :=
  Subgroup.NonabelianExterior.lift
    (fun (h k : ↥(⊤ : Subgroup G)) ↦
      QuotientGroup.mk (s := nablaSubgroup G) (tprod (h : G) (k : G)))
    (Group.isNonabelianTensorMap_iff.mpr
      ⟨fun h₁ h₂ k ↦ by
        rw [Subgroup.coe_mul, tprod_mul_left, QuotientGroup.mk_mul]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_conjActionOn_apply],
       fun h k₁ k₂ ↦ by
        rw [Subgroup.coe_mul, tprod_mul_right, QuotientGroup.mk_mul]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_conjActionOn_apply]⟩)
    (fun x _ ↦ (QuotientGroup.eq_one_iff _).mpr (tprod_self_mem_nablaSubgroup x))

/-- Canonical isomorphism `(G ⊗ G) / ∇(G) ≃* (⊤ : Subgroup G).NonabelianExterior ⊤`. -/
def quotientNablaEquivTopTop (G : Type*) [Group G] :
    NonabelianTensorSquare G ⧸ nablaSubgroup G ≃* (⊤ : Subgroup G).NonabelianExterior ⊤ where
  toFun := quotientNablaTopTopFwd G
  invFun := quotientNablaTopTopBwd G
  map_mul' := (quotientNablaTopTopFwd G).map_mul
  left_inv q := by
    have hcomp : ((quotientNablaTopTopBwd G).comp (quotientNablaTopTopFwd G)).comp
        (QuotientGroup.mk' (nablaSubgroup G)) =
        QuotientGroup.mk' (nablaSubgroup G) := by
      refine hom_ext fun g h ↦ ?_
      simp only [MonoidHom.comp_apply, QuotientGroup.coe_mk']
      dsimp only [quotientNablaTopTopFwd]
      rw [QuotientGroup.lift_mk]
      dsimp only [quotientNablaTopTopLiftFwd]
      rw [lift_tprod]
      dsimp only [quotientNablaTopTopBwd]
      rw [Subgroup.NonabelianExterior.lift_wedge]
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (nablaSubgroup G) q
    exact DFunLike.congr_fun hcomp t
  right_inv q := by
    have hcomp : (quotientNablaTopTopFwd G).comp (quotientNablaTopTopBwd G) =
        MonoidHom.id ((⊤ : Subgroup G).NonabelianExterior ⊤) := by
      refine Subgroup.NonabelianExterior.hom_ext fun h k ↦ ?_
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      dsimp only [quotientNablaTopTopBwd]
      rw [Subgroup.NonabelianExterior.lift_wedge]
      dsimp only [quotientNablaTopTopFwd]
      rw [QuotientGroup.lift_mk]
      dsimp only [quotientNablaTopTopLiftFwd]
      rw [lift_tprod]
    exact DFunLike.congr_fun hcomp q

@[simp, grind =]
theorem quotientNablaEquivTopTop_mk_tprod (G : Type*) [Group G] (g h : G) :
    quotientNablaEquivTopTop G (QuotientGroup.mk (s := nablaSubgroup G) (tprod g h)) =
      Subgroup.NonabelianExterior.wedge
        (⟨g, Subgroup.mem_top g⟩ : ↥(⊤ : Subgroup G)) ⟨h, Subgroup.mem_top h⟩ := by
  change quotientNablaTopTopFwd G (QuotientGroup.mk (s := nablaSubgroup G) (tprod g h)) = _
  dsimp only [quotientNablaTopTopFwd]
  rw [QuotientGroup.lift_mk]
  dsimp only [quotientNablaTopTopLiftFwd]
  rw [lift_tprod]

/-- Canonical quotient homomorphism $G \otimes G \to_* G \wedge G$ sending $g \otimes h \mapsto
$g \wedge h$. -/
def toExteriorSquare {G : Type*} [Group G] :
    NonabelianTensorSquare G →* NonabelianExteriorSquare G :=
  lift NonabelianExteriorSquare.wedge
    NonabelianExteriorSquare.isCrossedAlternating_wedge.isCrossedBilinear

@[simp, grind =]
theorem toExteriorSquare_tprod {G : Type*} [Group G] (g h : G) :
    toExteriorSquare (tprod g h) = NonabelianExteriorSquare.wedge g h :=
  lift_tprod _ _ g h

/-- The canonical homomorphism $G \otimes G \to_* G \wedge G$ is surjective. -/
theorem toExteriorSquare_surjective {G : Type*} [Group G] :
    Function.Surjective (toExteriorSquare (G := G)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro y -
  refine QuotientGroup.induction_on y fun z ↦ ?_
  change NonabelianExteriorSquare.mkHom z ∈ (toExteriorSquare (G := G)).range
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]; exact (toExteriorSquare (G := G)).range.one_mem
  · rintro ⟨g, h⟩
    exact ⟨tprod g h, toExteriorSquare_tprod g h⟩
  · rintro ⟨g, h⟩ ih
    rw [map_inv]; exact (toExteriorSquare (G := G)).range.inv_mem ih
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]; exact (toExteriorSquare (G := G)).range.mul_mem ih₁ ih₂

/-- The commutator homomorphisms factor compatibly: $\kappa'_G \circ \mathrm{toExteriorSquare} =
\kappa_G$. -/
theorem commutatorHom_comp_toExteriorSquare {G : Type*} [Group G] :
    (NonabelianExteriorSquare.commutatorHom (G := G)).comp toExteriorSquare = commutatorHom := by
  ext g h; simp

/-- Exactness of $\nabla(G)$: $\ker(G \otimes G \to_* G \wedge G) = \nabla(G)$. -/
theorem ker_toExteriorSquare {G : Type*} [Group G] :
    (toExteriorSquare (G := G)).ker = nablaSubgroup G := by
  apply le_antisymm
  · let q : NonabelianTensorSquare G →* NonabelianTensorSquare G ⧸ nablaSubgroup G :=
      QuotientGroup.mk' (nablaSubgroup G)
    have hf_ca : IsCrossedAlternating (fun g h : G ↦ q (tprod g h)) := by
      refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ ?_⟩
      · dsimp only; rw [tprod_mul_left, map_mul]
      · dsimp only; rw [tprod_mul_right, map_mul]
      · dsimp only
        rw [show q (tprod g g) = QuotientGroup.mk (s := nablaSubgroup G) (tprod g g) from rfl,
          QuotientGroup.eq_one_iff]
        exact tprod_self_mem_nablaSubgroup g
    let ψ : NonabelianExteriorSquare G →* NonabelianTensorSquare G ⧸ nablaSubgroup G :=
      NonabelianExteriorSquare.lift (fun g h ↦ q (tprod g h)) hf_ca
    have hcomp : ψ.comp toExteriorSquare = q := by
      ext g h
      simp [ψ]
    intro x hx
    rw [← QuotientGroup.eq_one_iff]
    change q x = 1
    rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · rw [nablaSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, toExteriorSquare_tprod,
      NonabelianExteriorSquare.wedge_self]

/-- Canonical isomorphism $(G \otimes G) / \nabla(G) \simeq_* G \wedge G$, factored through
`(⊤ : Subgroup G).NonabelianExterior ⊤` via `quotientNablaEquivTopTop` and
`Subgroup.NonabelianExterior.topTopMulEquiv`. -/
def quotientNablaEquivExteriorSquare (G : Type*) [Group G] :
    NonabelianTensorSquare G ⧸ nablaSubgroup G ≃* NonabelianExteriorSquare G :=
  (quotientNablaEquivTopTop G).trans Subgroup.NonabelianExterior.topTopMulEquiv

@[simp, grind =]
theorem quotientNablaEquivExteriorSquare_mk_tprod (G : Type*) [Group G] (g h : G) :
    quotientNablaEquivExteriorSquare G (QuotientGroup.mk (s := nablaSubgroup G) (tprod g h)) =
      NonabelianExteriorSquare.wedge g h := by
  simp [quotientNablaEquivExteriorSquare]

/-- Quotient descent criterion (Ellis, Proposition 16): if $N \trianglelefteq G$ satisfies
$n \otimes g = 1$ for all $n \in N$ and $g \in G$, then `map (QuotientGroup.mk' N)` has trivial
kernel (and is hence a group isomorphism). -/
theorem ker_map_quotientMk_of_forall_tprod_eq_one {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hN : ∀ n ∈ N, ∀ g : G, tprod n g = 1) :
    (map (QuotientGroup.mk' N)).ker = ⊥ := by
  have hN_right : ∀ g : G, ∀ n ∈ N, tprod g n = 1 := fun g n hn ↦
    (tprod_eq_one_iff_swap g n).mpr (hN n hn g)
  have hwell : ∀ {g₁ g₂ h₁ h₂ : G},
      QuotientGroup.mk' N g₁ = QuotientGroup.mk' N g₂ →
      QuotientGroup.mk' N h₁ = QuotientGroup.mk' N h₂ →
      tprod g₁ h₁ = tprod g₂ h₂ := by
    intro g₁ g₂ h₁ h₂ hg hh
    have hng : g₁⁻¹ * g₂ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hg, inv_mul_cancel]
    have hnh : h₁⁻¹ * h₂ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]
    have h1 : tprod g₂ h₁ = tprod g₁ h₁ := by
      have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hg2, tprod_mul_left,
        hN _ ((inferInstance : N.Normal).conj_mem _ hng g₁) _, one_mul]
    have h2 : tprod g₂ h₂ = tprod g₂ h₁ := by
      have hh2 : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
      rw [hh2, tprod_mul_right,
        hN_right _ _ ((inferInstance : N.Normal).conj_mem _ hnh h₁), mul_one]
    exact (h2.trans h1).symm
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  let sec : (G ⧸ N) → G := Function.surjInv hsurj
  have hsec : ∀ q : G ⧸ N, QuotientGroup.mk' N (sec q) = q := Function.surjInv_eq hsurj
  let f : (G ⧸ N) → (G ⧸ N) → NonabelianTensorSquare G := fun q₁ q₂ ↦ tprod (sec q₁) (sec q₂)
  have hf_cb : IsCrossedBilinear f := by
    refine isCrossedBilinear_iff.mpr ⟨fun q₁ q₂ q ↦ ?_, fun q q₁ q₂ ↦ ?_⟩
    · dsimp only [f]
      rw [show tprod (sec (q₁ * q₂)) (sec q) = tprod (sec q₁ * sec q₂) (sec q) from
        hwell (by simp only [map_mul, hsec]) rfl, tprod_mul_left]
      congr 1
      exact hwell (by simp only [map_mul, map_inv, hsec]) (by simp only [map_mul, map_inv, hsec])
    · dsimp only [f]
      rw [show tprod (sec q) (sec (q₁ * q₂)) = tprod (sec q) (sec q₁ * sec q₂) from
        hwell rfl (by simp only [map_mul, hsec]), tprod_mul_right]
      congr 1
      exact hwell (by simp only [map_mul, map_inv, hsec]) (by simp only [map_mul, map_inv, hsec])
  let ψ : NonabelianTensorSquare (G ⧸ N) →* NonabelianTensorSquare G := lift f hf_cb
  have hψ_comp : ψ.comp (map (QuotientGroup.mk' N)) = MonoidHom.id (NonabelianTensorSquare G) := by
    ext g h
    simp only [MonoidHom.comp_apply, map_tprod, MonoidHom.id_apply]
    change f (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) = tprod g h
    exact hwell (hsec _) (hsec _)
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have h1 := DFunLike.congr_fun hψ_comp x
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one, MonoidHom.id_apply] at h1
  exact h1.symm

/-- For any perfect group $G$, the diagonal subgroup $\nabla(G)$ is trivial. -/
theorem nablaSubgroup_eq_bot_of_isPerfect (G : Type*) [Group G] [Group.IsPerfect G] :
    nablaSubgroup G = ⊥ := by
  rw [eq_bot_iff, nablaSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨g, rfl⟩
  exact tprod_self_mem_commutator_eq_one
    (Group.IsPerfect.commutator_eq_top (G := G) ▸ Subgroup.mem_top g)

/-- For any perfect group $G$, the canonical projection $G \otimes G \to_* G \wedge G$ is a
group isomorphism. -/
noncomputable def toExteriorSquareEquivOfIsPerfect (G : Type*) [Group G] [Group.IsPerfect G] :
    NonabelianTensorSquare G ≃* NonabelianExteriorSquare G :=
  MulEquiv.ofBijective toExteriorSquare
    ⟨(MonoidHom.ker_eq_bot_iff _).mp
      (ker_toExteriorSquare.trans (nablaSubgroup_eq_bot_of_isPerfect G)),
     toExteriorSquare_surjective⟩

@[simp, grind =]
theorem toExteriorSquareEquivOfIsPerfect_tprod (G : Type*) [Group G] [Group.IsPerfect G]
    (g h : G) :
    toExteriorSquareEquivOfIsPerfect G (tprod g h) = NonabelianExteriorSquare.wedge g h :=
  toExteriorSquare_tprod g h

/-- For every perfect group $G$, $\kappa_G : G \otimes G \to_* G$ is a universal central
extension of $G$. -/
theorem isUniversalCentralExtension_commutatorHom {G : Type u} [Group G] [Group.IsPerfect G] :
    (commutatorHom (G := G)).IsUniversalCentralExtension.{w} := by
  let e := toExteriorSquareEquivOfIsPerfect G
  have hU := NonabelianExteriorSquare.isUniversalCentralExtension_commutatorHom.{u, w} (G := G)
  refine ⟨⟨commutatorHom_surjective_of_isPerfect, ker_commutatorHom_le_center⟩, fun E' _ q hq ↦ ?_⟩
  obtain ⟨f₀, hf₀, huniq⟩ := hU.existsUnique_comp_eq hq
  refine ⟨f₀.comp e.toMonoidHom, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [← MonoidHom.comp_assoc, hf₀]
    exact commutatorHom_comp_toExteriorSquare
  · have hg' : q.comp (g.comp e.symm.toMonoidHom) =
        NonabelianExteriorSquare.commutatorHom := by
      rw [← MonoidHom.comp_assoc, hg]
      refine NonabelianExteriorSquare.hom_ext fun a b ↦ ?_
      change commutatorHom (e.symm (NonabelianExteriorSquare.wedge a b)) =
        NonabelianExteriorSquare.commutatorHom (NonabelianExteriorSquare.wedge a b)
      have heab : e.symm (NonabelianExteriorSquare.wedge a b) = tprod a b := by
        apply e.injective
        rw [MulEquiv.apply_symm_apply]
        exact toExteriorSquare_tprod a b
      rw [heab, commutatorHom_tprod, NonabelianExteriorSquare.commutatorHom_wedge]
    have hcomp := huniq (g.comp e.symm.toMonoidHom) hg'
    refine MonoidHom.ext fun t ↦ ?_
    have ht := DFunLike.congr_fun hcomp (e t)
    simpa using ht

/-- If $G$ is finite, then its non-abelian tensor square $G \otimes G$ is finite, by
specialization of `Group.NonabelianTensorProduct.instFinite`. -/
instance instFinite (G : Type*) [Group G] [Finite G] : Finite (NonabelianTensorSquare G) :=
  Group.NonabelianTensorProduct.instFinite

/-- Cardinality relation $|G \otimes G| = |G \wedge G| \cdot |\nabla(G)|$ for any group $G$
(in the sense of `Nat.card`). -/
theorem natCard_eq_mul_nablaSubgroup (G : Type*) [Group G] :
    Nat.card (NonabelianTensorSquare G) =
      Nat.card (NonabelianExteriorSquare G) * Nat.card (nablaSubgroup G) := by
  have hcard : (nablaSubgroup G).index = Nat.card (NonabelianExteriorSquare G) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (quotientNablaEquivExteriorSquare G).toEquiv
  rw [← (nablaSubgroup G).card_mul_index, hcard, mul_comm]

private def commToTriv (G : Type*) [CommGroup G] :
    NonabelianTensorSquare G →*
      Group.NonabelianTensorProduct (1 : G →* MulAut G) (1 : G →* MulAut G) :=
  let hconj : MulAut.conj (G := G) = 1 := by
    ext x y
    simp [MulAut.conj_apply]
  Group.NonabelianTensorProduct.map (MonoidHom.id G) (MonoidHom.id G)
    (fun _ _ ↦ by rw [hconj]; rfl) (fun _ _ ↦ by rw [hconj]; rfl)

private def commTrivMulEquiv (G : Type*) [CommGroup G] :
    NonabelianTensorSquare G ≃*
      Group.NonabelianTensorProduct (1 : G →* MulAut G) (1 : G →* MulAut G) :=
  let hconj : MulAut.conj (G := G) = 1 := by
    ext x y
    simp [MulAut.conj_apply]
  let fromTriv :
      Group.NonabelianTensorProduct (1 : G →* MulAut G) (1 : G →* MulAut G) →*
        NonabelianTensorSquare G :=
    Group.NonabelianTensorProduct.map (MonoidHom.id G) (MonoidHom.id G)
      (fun _ _ ↦ by rw [hconj]; rfl) (fun _ _ ↦ by rw [hconj]; rfl)
  { toFun := commToTriv G
    invFun := fromTriv
    map_mul' := (commToTriv G).map_mul
    left_inv x := by
      have h : fromTriv.comp (commToTriv G) = MonoidHom.id _ :=
        Group.NonabelianTensorProduct.hom_ext fun g h ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, commToTriv, fromTriv,
            Group.NonabelianTensorProduct.map_tprod]
      exact DFunLike.congr_fun h x
    right_inv y := by
      have h : (commToTriv G).comp fromTriv = MonoidHom.id _ :=
        Group.NonabelianTensorProduct.hom_ext fun g h ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, commToTriv, fromTriv,
            Group.NonabelianTensorProduct.map_tprod]
      exact DFunLike.congr_fun h y }

private lemma commTrivMulEquiv_tprod (G : Type*) [CommGroup G] (g h : G) :
    commTrivMulEquiv G (tprod g h) =
      Group.NonabelianTensorProduct.tprod (1 : G →* MulAut G) (1 : G →* MulAut G) g h := by
  change commToTriv G (tprod g h) = _
  dsimp only [commToTriv, tprod]
  rw [Group.NonabelianTensorProduct.map_tprod]
  rfl

/-- For any commutative group $G$, $G \otimes G$ is canonically isomorphic to
$\mathrm{Multiplicative}(G_{\mathrm{add}} \otimes_{\mathbb{Z}} G_{\mathrm{add}})$, factored
through `Group.NonabelianTensorProduct.trivialMulEquivTensorProduct`. -/
noncomputable def mulEquivTensorProduct (G : Type*) [CommGroup G] :
    NonabelianTensorSquare G ≃* Multiplicative (Additive G ⊗[ℤ] Additive G) :=
  let eAb : Additive (Group.Abelianization G) ≃ₗ[ℤ] Additive G :=
    (Group.Abelianization.equivOfComm (H := G)).symm.toAdditive.toIntLinearEquiv
  let eTens :
      Multiplicative
          (Additive (Group.Abelianization G) ⊗[ℤ] Additive (Group.Abelianization G)) ≃*
        Multiplicative (Additive G ⊗[ℤ] Additive G) :=
    (TensorProduct.congr eAb eAb).toAddEquiv.toMultiplicative
  ((commTrivMulEquiv G).trans Group.NonabelianTensorProduct.trivialMulEquivTensorProduct).trans
    eTens

@[simp, grind =]
theorem mulEquivTensorProduct_tprod (G : Type*) [CommGroup G] (g h : G) :
    mulEquivTensorProduct G (tprod g h) =
      Multiplicative.ofAdd (Additive.ofMul g ⊗ₜ[ℤ] Additive.ofMul h) := by
  dsimp only [mulEquivTensorProduct, MulEquiv.trans_apply]
  rw [commTrivMulEquiv_tprod,
    Group.NonabelianTensorProduct.trivialMulEquivTensorProduct_apply_tprod]
  change Multiplicative.ofAdd
      (TensorProduct.congr
        ((Group.Abelianization.equivOfComm (H := G)).symm.toAdditive.toIntLinearEquiv)
        ((Group.Abelianization.equivOfComm (H := G)).symm.toAdditive.toIntLinearEquiv)
        (Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ]
          Additive.ofMul (Group.Abelianization.of h))) =
    Multiplicative.ofAdd (Additive.ofMul g ⊗ₜ[ℤ] Additive.ofMul h)
  rw [TensorProduct.congr_tmul]
  rfl

/-- Additive formulation of `mulEquivTensorProduct` for commutative groups:
$(G \otimes G)_{\mathrm{add}} \simeq_+ G_{\mathrm{add}} \otimes_{\mathbb{Z}} G_{\mathrm{add}}$.
-/
noncomputable def addEquivTensorProduct (G : Type*) [CommGroup G] :
    Additive (NonabelianTensorSquare G) ≃+ (Additive G ⊗[ℤ] Additive G) :=
  (mulEquivTensorProduct G).toAdditiveLeft

@[simp, grind =]
theorem addEquivTensorProduct_ofMul_tprod (G : Type*) [CommGroup G] (g h : G) :
    addEquivTensorProduct G (Additive.ofMul (tprod g h)) =
      Additive.ofMul g ⊗ₜ[ℤ] Additive.ofMul h := by
  change Multiplicative.toAdd (mulEquivTensorProduct G (tprod g h)) = _
  rw [mulEquivTensorProduct_tprod, toAdd_ofAdd]

end NablaAndExterior

end NonabelianTensorSquare
