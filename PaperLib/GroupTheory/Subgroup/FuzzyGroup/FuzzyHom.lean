module

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.FuzzyMap
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Fuzzy Homomorphisms, Kernels, and Fuzzy Isomorphisms

This module develops Yao Bingxue's fuzzy homomorphisms and fuzzy isomorphisms between arbitrary
groups over the unit interval $[0, 1]$ (`unitInterval`):

- **Fuzzy homomorphisms** (`PaperLib.IsFuzzyHom`, `PaperLib.FuzzyHom`): fuzzy maps
  $f : G \cdots \to G'$ satisfying
  $f(x_1 x_2, y) = \sup \{ f(x_1, y_1) \wedge f(x_2, y_2) \mid y = y_1 y_2 \}$, with crisp
  embeddings `PaperLib.FuzzyHom.crisp` and composition `PaperLib.FuzzyHom.comp`.
- **Fundamental homomorphism theorems** (`PaperLib.FuzzyHom.toMonoidHom`,
  `PaperLib.FuzzyHom.image_mul`, `PaperLib.FuzzyHom.apply_one_one`, `PaperLib.FuzzyHom.image_inv`,
  `PaperLib.FuzzyHom.apply_inv_inv_eq_one`): every fuzzy homomorphism induces a classical group
  homomorphism `PaperLib.FuzzyHom.toMonoidHom : G →* G'`.
- **Kernels and injectivity** (`PaperLib.FuzzyHom.ker`, `PaperLib.FuzzyHom.ker_normal`,
  `PaperLib.FuzzyHom.isInjective_iff_ker_eq_bot`): the $1$-level kernel
  $\{x \in G \mid f(x, 1) = 1\}$ is a normal subgroup of $G$, and $f$ is one-one iff `f.ker = ⊥`.
- **Fuzzy isomorphisms and inverses** (`PaperLib.IsFuzzyIso`, `PaperLib.FuzzyIso`,
  `PaperLib.FuzzyIso.symm`, `PaperLib.FuzzyIso.toMulEquiv`,
  `PaperLib.FuzzyIso.nonempty_iff_nonempty_mulEquiv`): bijective fuzzy homomorphisms admit an
  inverse fuzzy isomorphism given by the reversed relation $f^{-1}(y, x) = f(x, y)$, and two groups
  are fuzzy isomorphic iff they are classically isomorphic.

## Main declarations

- `PaperLib.IsFuzzyHom`, `PaperLib.FuzzyHom`, `PaperLib.FuzzyHom.toMonoidHom`,
  `PaperLib.FuzzyHom.image_mul`, `PaperLib.FuzzyHom.apply_one_one`, `PaperLib.FuzzyHom.image_inv`,
  `PaperLib.FuzzyHom.apply_inv_inv_eq_one`.
- `PaperLib.FuzzyHom.ker`, `PaperLib.FuzzyHom.mem_ker_iff`, `PaperLib.FuzzyHom.ker_normal`,
  `PaperLib.FuzzyHom.isInjective_iff_ker_eq_bot`, `PaperLib.FuzzyHom.crisp`,
  `PaperLib.FuzzyHom.id`, `PaperLib.FuzzyHom.comp`.
- `PaperLib.IsFuzzyIso`, `PaperLib.FuzzyIso`, `PaperLib.IsFuzzyIsomorphic`,
  `PaperLib.isFuzzyIsomorphic_iff`, `PaperLib.FuzzyIso.toMulEquiv`, `PaperLib.FuzzyIso.crisp`,
  `PaperLib.FuzzyIso.refl`, `PaperLib.FuzzyIso.comp`, `PaperLib.FuzzyIso.inv_comp_isFuzzyHom`,
  `PaperLib.FuzzyIso.symm`, `PaperLib.FuzzyIso.nonempty_iff_nonempty_mulEquiv`.

## References

* Shiv Narain, Sunil Kumar, Sandeep Kumar, Gaurav Mittal, *Fuzzy Generalizations Of Automorphism
  and Inner Automorphism of Groups*, arXiv:1909.11184 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open unitInterval

section FuzzyHomProp

/-- The supremum of `min (f x₁ y₁) (f x₂ y₂)` over factorizations `y = y₁ * y₂` in `G'`. -/
@[expose] noncomputable def FuzzyHom.mulSup {G G' : Type*} [Mul G'] (f : G → G' → unitInterval)
    (x₁ x₂ : G) (y : G') : unitInterval :=
  sSup ((fun p : G' × G' ↦ min (f x₁ p.1) (f x₂ p.2)) '' {p : G' × G' | y = p.1 * p.2})

/-- Definitional unfolding of `FuzzyHom.mulSup`. -/
lemma FuzzyHom.mulSup_def {G G' : Type*} [Mul G'] (f : G → G' → unitInterval)
    (x₁ x₂ : G) (y : G') :
    FuzzyHom.mulSup f x₁ x₂ y =
      sSup ((fun p : G' × G' ↦ min (f x₁ p.1) (f x₂ p.2)) ''
        {p : G' × G' | y = p.1 * p.2}) := rfl

/-- Any factorization `y = y₁ * y₂` bounds `min (f x₁ y₁) (f x₂ y₂)` below `FuzzyHom.mulSup`. -/
theorem FuzzyHom.le_mulSup {G G' : Type*} [Mul G'] (f : G → G' → unitInterval) (x₁ x₂ : G)
    {y y₁ y₂ : G'} (hy : y = y₁ * y₂) : min (f x₁ y₁) (f x₂ y₂) ≤ FuzzyHom.mulSup f x₁ x₂ y :=
  le_sSup ⟨(y₁, y₂), hy, rfl⟩

/-- If `min (f x₁ y₁) (f x₂ y₂) ≤ r` for all factorizations `y = y₁ * y₂`, then
`FuzzyHom.mulSup f x₁ x₂ y ≤ r`. -/
theorem FuzzyHom.mulSup_le {G G' : Type*} [Mul G'] (f : G → G' → unitInterval) (x₁ x₂ : G)
    {y : G'} {r : unitInterval}
    (h : ∀ y₁ y₂ : G', y = y₁ * y₂ → min (f x₁ y₁) (f x₂ y₂) ≤ r) :
    FuzzyHom.mulSup f x₁ x₂ y ≤ r := by
  refine sSup_le ?_
  rintro _ ⟨⟨y₁, y₂⟩, hy, rfl⟩
  exact h y₁ y₂ hy

/-- A fuzzy relation `f : G → G' → unitInterval` is a fuzzy homomorphism if it is a fuzzy map
satisfying `f (x₁ * x₂) y = sSup {min (f x₁ y₁) (f x₂ y₂) | y = y₁ * y₂}`. -/
@[expose] def IsFuzzyHom {G G' : Type*} [Group G] [Group G'] (f : G → G' → unitInterval) : Prop :=
  IsFuzzyMap f ∧ ∀ x₁ x₂ : G, ∀ y : G', f (x₁ * x₂) y = FuzzyHom.mulSup f x₁ x₂ y

/-- Definitional unfolding of `IsFuzzyHom`. -/
@[grind =] lemma isFuzzyHom_iff {G G' : Type*} [Group G] [Group G']
    {f : G → G' → unitInterval} :
    IsFuzzyHom f ↔
      IsFuzzyMap f ∧ ∀ x₁ x₂ : G, ∀ y : G', f (x₁ * x₂) y = FuzzyHom.mulSup f x₁ x₂ y :=
  Iff.rfl

end FuzzyHomProp

/-- A bundled fuzzy homomorphism `f : G ⋯→ G'` between groups `G` and `G'`. -/
@[ext]
structure FuzzyHom (G G' : Type*) [Group G] [Group G'] extends FuzzyMap G G' where
  /-- Multiplicative supremum law for fuzzy homomorphisms. -/
  map_mul' : ∀ x₁ x₂ : G, ∀ y : G',
    memRel (x₁ * x₂) y = FuzzyHom.mulSup memRel x₁ x₂ y

namespace FuzzyHom

section

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- Coercion of a `FuzzyHom G G'` to its underlying relation `G → G' → unitInterval`. -/
instance instCoeFun : CoeFun (FuzzyHom G G') (fun _ ↦ G → G' → unitInterval) where
  coe f := f.toFuzzyMap

/-- Pointwise evaluation of `FuzzyHom.mk`. -/
@[simp] lemma coe_mk (f : FuzzyMap G G')
    (hmul : ∀ x₁ x₂ : G, ∀ y : G', f (x₁ * x₂) y = mulSup f x₁ x₂ y) (x : G) (y : G') :
    (FuzzyHom.mk f hmul : FuzzyHom G G') x y = f x y := rfl

/-- Every bundled `FuzzyHom` satisfies `IsFuzzyHom`. -/
lemma isFuzzyHom (f : FuzzyHom G G') : IsFuzzyHom f :=
  ⟨f.toFuzzyMap.isFuzzyMap, f.map_mul'⟩

/-- Constructs a `FuzzyHom` from a predicate proof `IsFuzzyHom f`. -/
@[expose] def ofIsFuzzyHom (f : G → G' → unitInterval) (hf : IsFuzzyHom f) : FuzzyHom G G' where
  toFuzzyMap := FuzzyMap.ofIsFuzzyMap f hf.1
  map_mul' := hf.2

/-- Pointwise evaluation of `FuzzyHom.ofIsFuzzyHom`. -/
@[simp, grind =] lemma ofIsFuzzyHom_apply (f : G → G' → unitInterval) (hf : IsFuzzyHom f)
    (x : G) (y : G') : ofIsFuzzyHom f hf x y = f x y := rfl

/-- Multiplicative supremum identity for a bundled `FuzzyHom`. -/
lemma apply_mul (f : FuzzyHom G G') (x₁ x₂ : G) (y : G') :
    f (x₁ * x₂) y = mulSup f x₁ x₂ y :=
  f.map_mul' x₁ x₂ y

/-- The fuzzy image of `x₁ * x₂` under a fuzzy homomorphism equals the product of the fuzzy
images of `x₁` and `x₂`. -/
@[simp, grind =] theorem image_mul (f : FuzzyHom G G') (x₁ x₂ : G) :
    f.image (x₁ * x₂) = f.image x₁ * f.image x₂ := by
  have h1 : (1 : unitInterval) ≤ f (x₁ * x₂) (f.image x₁ * f.image x₂) := by
    rw [f.apply_mul]
    have hle := le_mulSup f x₁ x₂ (y := f.image x₁ * f.image x₂) rfl
    simpa [FuzzyMap.apply_image] using hle
  exact (f.toFuzzyMap.eq_image_of_apply_eq_one (le_antisymm unitInterval.le_one' h1)).symm

/-- Classical group homomorphism `G →* G'` induced by `FuzzyHom.image`. -/
@[expose] noncomputable def toMonoidHom (f : FuzzyHom G G') : G →* G' where
  toFun := f.image
  map_one' := by
    have hmul := f.image_mul 1 1
    rw [one_mul] at hmul
    exact mul_left_cancel (a := f.image 1) (by simpa [mul_one] using hmul.symm)
  map_mul' := f.image_mul

/-- Evaluation of `FuzzyHom.toMonoidHom` equals `FuzzyMap.image`. -/
@[simp, grind =] lemma toMonoidHom_apply (f : FuzzyHom G G') (x : G) :
    f.toMonoidHom x = f.image x := rfl

/-- Every fuzzy homomorphism maps identity to identity with grade `1`. -/
@[simp, grind =] theorem apply_one_one (f : FuzzyHom G G') : f 1 1 = 1 := by
  have h1 : f.image 1 = 1 := f.toMonoidHom.map_one
  rw [← h1]
  exact f.toFuzzyMap.apply_image 1

/-- Inversion preservation for fuzzy images: `f.image x⁻¹ = (f.image x)⁻¹`. -/
@[simp, grind =] theorem image_inv (f : FuzzyHom G G') (x : G) :
    f.image x⁻¹ = (f.image x)⁻¹ :=
  f.toMonoidHom.map_inv x

/-- For any fuzzy homomorphism, `f x y = 1` implies `f x⁻¹ y⁻¹ = 1`. -/
theorem apply_inv_inv_eq_one (f : FuzzyHom G G') {x : G} {y : G'} (h : f x y = 1) :
    f x⁻¹ y⁻¹ = 1 := by
  have hy : y = f.image x := f.toFuzzyMap.eq_image_of_apply_eq_one h
  subst hy
  rw [← f.image_inv x]
  exact f.toFuzzyMap.apply_image x⁻¹

/-- The kernel `K = {x : G | f x 1 = 1}` of a fuzzy homomorphism `f : FuzzyHom G G'`, realized
as a subgroup of `G`. -/
@[expose] noncomputable def ker (f : FuzzyHom G G') : Subgroup G :=
  f.toMonoidHom.ker

/-- Definitional unfolding of `FuzzyHom.ker`. -/
lemma ker_def (f : FuzzyHom G G') : f.ker = f.toMonoidHom.ker := rfl

/-- Membership characterization for `FuzzyHom.ker`: `x ∈ f.ker ↔ f x 1 = 1`. -/
@[simp, grind =] theorem mem_ker_iff (f : FuzzyHom G G') {x : G} : x ∈ f.ker ↔ f x 1 = 1 := by
  rw [ker_def, MonoidHom.mem_ker, toMonoidHom_apply, FuzzyMap.apply_eq_one_iff, eq_comm]

/-- The kernel of a fuzzy homomorphism is a normal subgroup of `G`. -/
instance ker_normal (f : FuzzyHom G G') : f.ker.Normal := by
  rw [ker_def]
  infer_instance

/-- A fuzzy homomorphism `f` is one-one (`f.IsInjective`) iff `f.ker = ⊥`. -/
theorem isInjective_iff_ker_eq_bot (f : FuzzyHom G G') : f.IsInjective ↔ f.ker = ⊥ := by
  rw [FuzzyMap.isInjective_iff_injective_image]
  change Function.Injective f.toMonoidHom ↔ f.toMonoidHom.ker = ⊥
  rw [MonoidHom.ker_eq_bot_iff]

/-- Crisp fuzzy homomorphism induced by an ordinary group homomorphism `φ : G →* G'`. -/
@[expose] noncomputable def crisp (φ : G →* G') : FuzzyHom G G' where
  toFuzzyMap := FuzzyMap.crisp φ
  map_mul' x₁ x₂ y := by
    classical
    by_cases hy : y = φ (x₁ * x₂)
    · subst hy
      rw [FuzzyMap.crisp_apply_self]
      refine le_antisymm ?_ unitInterval.le_one'
      have hle := le_mulSup (FuzzyMap.crisp φ) x₁ x₂ (y := φ (x₁ * x₂)) (map_mul φ x₁ x₂)
      simpa using hle
    · rw [FuzzyMap.crisp_apply_of_ne φ hy]
      refine le_antisymm unitInterval.nonneg' ?_
      refine mulSup_le _ _ _ fun y₁ y₂ hy12 ↦ ?_
      have hne : y₁ ≠ φ x₁ ∨ y₂ ≠ φ x₂ := by
        by_contra hboth
        push Not at hboth
        exact hy (hy12.trans (by rw [hboth.1, hboth.2, map_mul]))
      rcases hne with h1 | h2
      · simp [FuzzyMap.crisp_apply_of_ne φ h1]
      · simp [FuzzyMap.crisp_apply_of_ne φ h2]

/-- Definitional unfolding of `FuzzyHom.crisp`. -/
lemma crisp_def (φ : G →* G') : (crisp φ).toFuzzyMap = FuzzyMap.crisp φ := rfl

/-- Evaluation of `FuzzyHom.crisp φ`. -/
@[simp, grind =] lemma crisp_apply (φ : G →* G') (x : G) (y : G') :
    crisp φ x y = FuzzyMap.crisp φ x y := rfl

/-- Fuzzy image under `FuzzyHom.crisp φ`. -/
@[simp, grind =] lemma image_crisp (φ : G →* G') (x : G) : (crisp φ).image x = φ x :=
  FuzzyMap.image_crisp φ x

/-- Composition of fuzzy homomorphisms `f : FuzzyHom G' G''` and `g : FuzzyHom G G'`. -/
@[expose] noncomputable def comp (f : FuzzyHom G' G'') (g : FuzzyHom G G') : FuzzyHom G G'' where
  toFuzzyMap := f.toFuzzyMap.comp g.toFuzzyMap
  map_mul' x₁ x₂ y := by
    rw [FuzzyMap.comp_apply, g.image_mul, f.apply_mul]
    simp [mulSup_def, FuzzyMap.comp_apply]

/-- Underlying `FuzzyMap` of `FuzzyHom.comp f g` is `f.toFuzzyMap.comp g.toFuzzyMap`. -/
lemma toFuzzyMap_comp (f : FuzzyHom G' G'') (g : FuzzyHom G G') :
    (FuzzyHom.comp f g).toFuzzyMap = f.toFuzzyMap.comp g.toFuzzyMap := rfl

/-- Pointwise evaluation of `FuzzyHom.comp`. -/
@[simp, grind =] lemma comp_apply (f : FuzzyHom G' G'') (g : FuzzyHom G G') (x : G) (z : G'') :
    FuzzyHom.comp f g x z = f (g.image x) z :=
  FuzzyMap.comp_apply f.toFuzzyMap g.toFuzzyMap x z

/-- Fuzzy image under `FuzzyHom.comp`. -/
@[simp, grind =] lemma image_comp (f : FuzzyHom G' G'') (g : FuzzyHom G G') (x : G) :
    (FuzzyHom.comp f g).image x = f.image (g.image x) := by
  rw [toFuzzyMap_comp, FuzzyMap.image_comp]

/-- Associativity of fuzzy homomorphism composition. -/
theorem comp_assoc {H : Type*} [Group H] (f : FuzzyHom G'' H) (g : FuzzyHom G' G'')
    (h : FuzzyHom G G') :
    FuzzyHom.comp (FuzzyHom.comp f g) h = FuzzyHom.comp f (FuzzyHom.comp g h) := by
  ext x z
  simp

end

/-- The crisp identity fuzzy homomorphism on `G`. -/
@[expose] noncomputable def id (G : Type*) [Group G] : FuzzyHom G G :=
  crisp (MonoidHom.id G)

/-- Definitional unfolding of `FuzzyHom.id`. -/
lemma id_def (G : Type*) [Group G] : id G = crisp (MonoidHom.id G) := rfl

/-- Pointwise evaluation of `FuzzyHom.id`. -/
@[simp, grind =] lemma id_apply (G : Type*) [Group G] (x y : G) :
    id G x y = FuzzyMap.id G x y := rfl

/-- Fuzzy image under `FuzzyHom.id G` is the identity. -/
@[simp, grind =] lemma image_id (G : Type*) [Group G] (x : G) : (id G).image x = x := by
  rw [id_def, image_crisp, MonoidHom.id_apply]

end FuzzyHom

section FuzzyIsoProp

/-- A fuzzy relation `f : G → G' → unitInterval` is a fuzzy isomorphism if it is a bijective
fuzzy homomorphism. -/
@[expose] def IsFuzzyIso {G G' : Type*} [Group G] [Group G'] (f : G → G' → unitInterval) : Prop :=
  ∃ hf : IsFuzzyHom f, (FuzzyMap.ofIsFuzzyMap f hf.1).IsBijective

/-- Definitional unfolding of `IsFuzzyIso`. -/
@[grind =] lemma isFuzzyIso_iff {G G' : Type*} [Group G] [Group G']
    {f : G → G' → unitInterval} :
    IsFuzzyIso f ↔ ∃ hf : IsFuzzyHom f, (FuzzyMap.ofIsFuzzyMap f hf.1).IsBijective := Iff.rfl

end FuzzyIsoProp

/-- A bundled fuzzy isomorphism `f : G ≃_F G'` is a bijective fuzzy homomorphism between groups. -/
@[ext]
structure FuzzyIso (G G' : Type*) [Group G] [Group G'] extends FuzzyHom G G' where
  /-- Bijectivity of the underlying fuzzy map. -/
  isBijective' : toFuzzyMap.IsBijective

/-- Two groups `G` and `G'` are fuzzy isomorphic (`G ≃_F G'`) if there exists a fuzzy
isomorphism between them. -/
@[expose] def IsFuzzyIsomorphic (G G' : Type*) [Group G] [Group G'] : Prop :=
  Nonempty (FuzzyIso G G')

/-- Definitional unfolding of `IsFuzzyIsomorphic`. -/
lemma isFuzzyIsomorphic_iff (G G' : Type*) [Group G] [Group G'] :
    IsFuzzyIsomorphic G G' ↔ Nonempty (FuzzyIso G G') := Iff.rfl

namespace FuzzyIso

/-- Crisp identity fuzzy isomorphism on `G`. -/
@[expose] noncomputable def refl (G : Type*) [Group G] : FuzzyIso G G where
  toFuzzyHom := FuzzyHom.id G
  isBijective' := by
    rw [FuzzyMap.isBijective_iff_bijective_image]
    have himg : (FuzzyMap.crisp (MonoidHom.id G : G →* G)).image = _root_.id :=
      funext (FuzzyMap.image_crisp _)
    change Function.Bijective (FuzzyMap.crisp (MonoidHom.id G : G →* G)).image
    rw [himg]
    exact Function.bijective_id

section

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- Coercion of a `FuzzyIso G G'` to its underlying relation `G → G' → unitInterval`. -/
instance instCoeFun : CoeFun (FuzzyIso G G') (fun _ ↦ G → G' → unitInterval) where
  coe f := f.toFuzzyMap

/-- Pointwise evaluation of `FuzzyIso.mk`. -/
@[simp] lemma coe_mk (f : FuzzyHom G G') (hf : f.IsBijective) (x : G) (y : G') :
    (FuzzyIso.mk f hf : FuzzyIso G G') x y = f x y := rfl

/-- Every `FuzzyIso` is bijective. -/
lemma isBijective (f : FuzzyIso G G') : f.toFuzzyMap.IsBijective :=
  f.isBijective'

/-- Fuzzy image under `FuzzyIso.refl G` is the identity. -/
@[simp, grind =] lemma refl_image (x : G) : (refl G).image x = x := by
  change (FuzzyMap.crisp (MonoidHom.id G : G →* G)).image x = x
  rw [FuzzyMap.image_crisp, MonoidHom.id_apply]

/-- Characterization of `(FuzzyIso.refl G) x y = 1`. -/
lemma refl_apply_eq_one_iff (x y : G) : refl G x y = 1 ↔ x = y := by
  rw [FuzzyMap.apply_eq_one_iff, refl_image, eq_comm]

/-- Classical group isomorphism `G ≃* G'` induced by `f : FuzzyIso G G'`. -/
@[expose] noncomputable def toMulEquiv (f : FuzzyIso G G') : G ≃* G' :=
  MulEquiv.ofBijective f.toMonoidHom
    ((FuzzyMap.isBijective_iff_bijective_image).mp f.isBijective)

/-- Evaluation of `FuzzyIso.toMulEquiv` equals `FuzzyMap.image`. -/
@[simp, grind =] lemma toMulEquiv_apply (f : FuzzyIso G G') (x : G) :
    f.toMulEquiv x = f.image x := rfl

/-- Inverse evaluation of `FuzzyIso.toMulEquiv` equals the image of `f.toFuzzyMap.inv`. -/
@[simp, grind =] lemma toMulEquiv_symm_apply (f : FuzzyIso G G') (y : G') :
    f.toMulEquiv.symm y = (f.toFuzzyMap.inv f.isBijective).image y := by
  apply f.toMulEquiv.injective
  simp [toMulEquiv_apply]

/-- Crisp fuzzy isomorphism induced by a classical group isomorphism `e : G ≃* G'`. -/
@[expose] noncomputable def crisp (e : G ≃* G') : FuzzyIso G G' where
  toFuzzyHom := FuzzyHom.crisp e.toMonoidHom
  isBijective' := by
    rw [FuzzyMap.isBijective_iff_bijective_image]
    have himg : (FuzzyMap.crisp e.toMonoidHom).image = e := funext (FuzzyMap.image_crisp _)
    change Function.Bijective (FuzzyMap.crisp e.toMonoidHom).image
    rw [himg]
    exact e.bijective

/-- Evaluation of `FuzzyIso.crisp e`. -/
@[simp, grind =] lemma crisp_apply (e : G ≃* G') (x : G) (y : G') :
    crisp e x y = FuzzyMap.crisp e x y := rfl

/-- Fuzzy image under `FuzzyIso.crisp e`. -/
@[simp, grind =] lemma crisp_image (e : G ≃* G') (x : G) : (crisp e).image x = e x := by
  change (FuzzyMap.crisp e.toMonoidHom).image x = e x
  rw [FuzzyMap.image_crisp]
  rfl

/-- `FuzzyIso.toMulEquiv` recovers `e` on `FuzzyIso.crisp e`. -/
@[simp, grind =] lemma toMulEquiv_crisp (e : G ≃* G') : (crisp e).toMulEquiv = e := by
  ext x
  simp

/-- Composition of fuzzy isomorphisms. -/
@[expose] noncomputable def comp (f : FuzzyIso G' G'') (g : FuzzyIso G G') : FuzzyIso G G'' where
  toFuzzyHom := FuzzyHom.comp f.toFuzzyHom g.toFuzzyHom
  isBijective' := f.isBijective.comp g.isBijective

/-- Underlying `FuzzyMap` of `FuzzyIso.comp f g`. -/
lemma toFuzzyMap_comp (f : FuzzyIso G' G'') (g : FuzzyIso G G') :
    (FuzzyIso.comp f g).toFuzzyMap = f.toFuzzyMap.comp g.toFuzzyMap := rfl

/-- Pointwise evaluation of `FuzzyIso.comp`. -/
@[simp, grind =] lemma comp_apply (f : FuzzyIso G' G'') (g : FuzzyIso G G') (x : G) (z : G'') :
    FuzzyIso.comp f g x z = f (g.image x) z :=
  FuzzyHom.comp_apply f.toFuzzyHom g.toFuzzyHom x z

/-- Fuzzy image under `FuzzyIso.comp`. -/
@[simp, grind =] lemma image_comp (f : FuzzyIso G' G'') (g : FuzzyIso G G') (x : G) :
    (FuzzyIso.comp f g).image x = f.image (g.image x) := by
  rw [toFuzzyMap_comp, FuzzyMap.image_comp]

/-- Associativity of fuzzy isomorphism composition. -/
theorem comp_assoc {H : Type*} [Group H] (f : FuzzyIso G'' H) (g : FuzzyIso G' G'')
    (h : FuzzyIso G G') :
    FuzzyIso.comp (FuzzyIso.comp f g) h = FuzzyIso.comp f (FuzzyIso.comp g h) := by
  ext x z
  simp

/-- The composition `(f.toFuzzyMap.inv f.isBijective).comp f.toFuzzyMap` is a fuzzy
homomorphism. -/
theorem inv_comp_isFuzzyHom (f : FuzzyIso G G') :
    IsFuzzyHom ((f.toFuzzyMap.inv f.isBijective).comp f.toFuzzyMap) := by
  let g : FuzzyMap G' G := f.toFuzzyMap.inv f.isBijective
  refine ⟨(g.comp f.toFuzzyMap).isFuzzyMap, fun x₁ x₂ z ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · have hbound := FuzzyHom.le_mulSup (g.comp f.toFuzzyMap) x₁ x₂
      (y := z) (y₁ := x₁) (y₂ := x₁⁻¹ * z) (mul_inv_cancel_left x₁ z).symm
    have hx1 : (g.comp f.toFuzzyMap) x₁ x₁ = 1 := by
      simp [g, FuzzyMap.comp_apply, FuzzyMap.inv_apply]
    rw [hx1, min_eq_right unitInterval.le_one'] at hbound
    refine le_trans ?_ hbound
    rw [FuzzyMap.comp_apply, FuzzyMap.inv_apply, FuzzyMap.comp_apply, FuzzyMap.inv_apply,
      f.image_mul x₁ x₂]
    have hcomp_one : f x₁⁻¹ (f.image x₁)⁻¹ = 1 := f.apply_inv_inv_eq_one (f.apply_image x₁)
    have hright : f.image x₂ = (f.image x₁)⁻¹ * (f.image x₁ * f.image x₂) := by group
    have hsup := FuzzyHom.le_mulSup f x₁⁻¹ z (y := f.image x₂)
      (y₁ := (f.image x₁)⁻¹) (y₂ := f.image x₁ * f.image x₂) hright
    rw [hcomp_one, min_eq_right unitInterval.le_one'] at hsup
    simpa [f.apply_mul] using hsup
  · refine FuzzyHom.mulSup_le _ _ _ fun z₁ z₂ hz ↦ ?_
    subst hz
    simp only [FuzzyMap.comp_apply, FuzzyMap.inv_apply, f.image_mul, f.apply_mul]
    exact FuzzyHom.le_mulSup f z₁ z₂ (y := f.image x₁ * f.image x₂) rfl

/-- The inverse fuzzy isomorphism `f.symm : FuzzyIso G' G` of `f : FuzzyIso G G'`. -/
@[expose] def symm (f : FuzzyIso G G') : FuzzyIso G' G where
  toFuzzyMap := f.toFuzzyMap.inv f.isBijective
  map_mul' y₁ y₂ z := by
    obtain ⟨x₁, hx₁⟩ := (FuzzyMap.isSurjective_iff_surjective_image).mp f.isBijective.2 y₁
    obtain ⟨x₂, hx₂⟩ := (FuzzyMap.isSurjective_iff_surjective_image).mp f.isBijective.2 y₂
    subst hx₁ hx₂
    have hgf := (inv_comp_isFuzzyHom f).2
    let g := f.toFuzzyMap.inv f.isBijective
    change g (f.image x₁ * f.image x₂) z = FuzzyHom.mulSup g (f.image x₁) (f.image x₂) z
    rw [← f.image_mul x₁ x₂]
    have h2 : g (f.image (x₁ * x₂)) z = (g.comp f.toFuzzyMap) (x₁ * x₂) z := by
      simp [g, FuzzyMap.comp_apply]
    rw [h2, hgf x₁ x₂ z]
    simp [g, FuzzyHom.mulSup_def, FuzzyMap.comp_apply]
  isBijective' := f.toFuzzyMap.inv_isBijective f.isBijective

/-- Pointwise evaluation of `FuzzyIso.symm`: `f.symm y x = f x y`. -/
@[simp, grind =] lemma symm_apply (f : FuzzyIso G G') (y : G') (x : G) :
    f.symm y x = f x y := rfl

/-- Fuzzy image under `FuzzyIso.symm`. -/
@[simp, grind =] lemma symm_image (f : FuzzyIso G G') (y : G') :
    f.symm.image y = f.toMulEquiv.symm y :=
  (toMulEquiv_symm_apply f y).symm

/-- `FuzzyIso.symm` preserves `FuzzyMap.Equiv`. -/
theorem symm_congr {f₁ f₂ : FuzzyIso G G'} (h : f₁.toFuzzyMap.Equiv f₂.toFuzzyMap) :
    f₁.symm.toFuzzyMap.Equiv f₂.symm.toFuzzyMap := by
  intro y
  have h1 : f₁.image (f₁.symm.image y) = f₁.image (f₂.symm.image y) := by
    rw [symm_image, symm_image, ← toMulEquiv_apply f₁, f₁.toMulEquiv.apply_symm_apply,
      h (f₂.toMulEquiv.symm y), ← toMulEquiv_apply f₂, f₂.toMulEquiv.apply_symm_apply]
  exact f₁.toMulEquiv.injective h1

/-- Left inverse modulo `FuzzyMap.Equiv` for `FuzzyIso.symm`. -/
theorem symm_comp_equiv (f : FuzzyIso G G') (idMap : FuzzyIso G G)
    (hId : ∀ x₁ x₂ : G, idMap x₁ x₂ = 1 ↔ x₁ = x₂) :
    (f.symm.toFuzzyMap.comp f.toFuzzyMap).Equiv idMap.toFuzzyMap :=
  f.toFuzzyMap.inv_comp_equiv f.isBijective idMap.toFuzzyMap hId

/-- Right inverse modulo `FuzzyMap.Equiv` for `FuzzyIso.symm`. -/
theorem comp_symm_equiv (f : FuzzyIso G G') (idMap : FuzzyIso G' G')
    (hId : ∀ y₁ y₂ : G', idMap y₁ y₂ = 1 ↔ y₁ = y₂) :
    (f.toFuzzyMap.comp f.symm.toFuzzyMap).Equiv idMap.toFuzzyMap :=
  f.toFuzzyMap.comp_inv_equiv f.isBijective idMap.toFuzzyMap hId

/-- Two groups are fuzzy isomorphic (`IsFuzzyIsomorphic G G'`) if and only if they are
classically isomorphic (`Nonempty (G ≃* G')`). -/
theorem nonempty_iff_nonempty_mulEquiv :
    IsFuzzyIsomorphic G G' ↔ Nonempty (G ≃* G') :=
  ⟨fun ⟨f⟩ ↦ ⟨f.toMulEquiv⟩, fun ⟨e⟩ ↦ ⟨crisp e⟩⟩

end

end FuzzyIso

section Witnesses

/-- Positive witness: `Equiv.Perm (Fin 3)` is fuzzy isomorphic to itself via the conjugation
fuzzy isomorphism `FuzzyIso.crisp (MulAut.conj (Equiv.swap 0 1))`. -/
theorem exists_nontrivial_fuzzyIso_perm_fin_three :
    ∃ f : FuzzyIso (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)),
      f.image (Equiv.swap 0 2) ≠ Equiv.swap 0 2 := by
  let φ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
    MulAut.conj (Equiv.swap (0 : Fin 3) 1)
  refine ⟨FuzzyIso.crisp φ, ?_⟩
  change (FuzzyMap.crisp φ.toMonoidHom).image (Equiv.swap 0 2) ≠ Equiv.swap 0 2
  rw [FuzzyMap.image_crisp]
  decide

/-- Negative witness: `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 1)` are not fuzzy isomorphic
because `Equiv.Perm (Fin 1)` is a subsingleton while `Equiv.Perm (Fin 3)` is nontrivial. -/
theorem not_isFuzzyIsomorphic_perm_fin_three_fin_one :
    ¬ IsFuzzyIsomorphic (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 1)) := by
  rw [FuzzyIso.nonempty_iff_nonempty_mulEquiv]
  rintro ⟨e⟩
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  exact hne (e.injective (Subsingleton.elim _ _))

end Witnesses

end PaperLib
