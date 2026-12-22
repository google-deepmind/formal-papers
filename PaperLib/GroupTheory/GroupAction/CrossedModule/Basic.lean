module

public import PaperLib.GroupTheory.ExteriorPower.NonabelianSquare
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Precrossed Modules and Crossed Modules of Groups

This module develops the foundational algebraic theory of **precrossed modules** and **crossed
modules** of groups, introduced by J. H. C. Whitehead (1946, 1949) as algebraic models for
connected homotopy $2$-types and relative homotopy groups $\pi_2(X, A) \to \pi_1(A)$:

- **Precrossed and crossed modules** (`PaperLib.IsPrecrossedModule`, `PaperLib.IsCrossedModule`):
  `Prop`-valued typeclasses on `bdy : T →* G` with `MulDistribMulAction G T`, requiring boundary
  equivariance $\partial(g \cdot t) = g\,\partial(t)\,g^{-1}$ and Peiffer's identity
  $\partial(t) \cdot s = t s t^{-1}$.
- **Morphisms and equivalences** (`PaperLib.CrossedModuleHom`, `PaperLib.CrossedModuleEquiv`):
  equivariant squares with composition, endomorphism `Monoid`, automorphism `Group`,
  `ofBijective`, and invariance.
- **Fundamental exact sequence** (`PaperLib.IsPrecrossedModule.PiOne`,
  `PaperLib.IsCrossedModule.ker_le_center`, `PaperLib.IsCrossedModule.instCommGroupKer`,
  `PaperLib.IsCrossedModule.instMulDistribMulActionPiOneKer`,
  `PaperLib.IsCrossedModule.eq_instMulDistribMulActionPiOneKer`): normality of
  $\mathrm{im}(\partial)$, cokernel $\pi_1(\partial) = G / \mathrm{im}(\partial)$, centrality and
  unique descended $\pi_1(\partial)$-action on $\pi_2(\partial) = \ker(\partial)$, and
  functoriality.
- **Canonical families and witnesses**: normal subgroups (via `TauCeti`'s
  `Subgroup.conjugationAction`), `MulAut.conj`, zero-boundary $G$-modules, surjective central
  extensions, exterior squares $G \wedge G \to G$ with $\pi_1(\kappa_G) \simeq G^{\mathrm{ab}}$,
  and witnesses on $S_3$ and cyclic groups (trivial and alternating inversion actions).

## Main definitions

- `PaperLib.IsPrecrossedModule`, `PaperLib.IsCrossedModule`, `PaperLib.CrossedModuleHom`,
  `PaperLib.CrossedModuleEquiv`.
- `PaperLib.IsPrecrossedModule.PiOne`, `PaperLib.IsPrecrossedModule.mkPiOne`,
  `PaperLib.IsCrossedModule.instCommGroupKer`,
  `PaperLib.IsCrossedModule.instMulDistribMulActionPiOneKer`,
  `PaperLib.CrossedModuleHom.mapKer`, `PaperLib.CrossedModuleHom.mapPiOne`,
  `PaperLib.CrossedModuleEquiv.kerMulEquiv`, `PaperLib.CrossedModuleEquiv.piOneMulEquiv`.
- `PaperLib.Subgroup.Normal.piOneSubtypeMulEquiv`, `PaperLib.Group.conjMulDistribMulAction`,
  `PaperLib.IsPrecrossedModule.kerOneMulEquiv`, `PaperLib.IsPrecrossedModule.piOneOneMulEquiv`,
  `PaperLib.MonoidHom.centralExtMulDistribMulAction`,
  `PaperLib.NonabelianExteriorSquare.piOneCommutatorHomMulEquiv`.

## Main results

- `PaperLib.IsPrecrossedModule.subsingleton_piOne_of_surjective`,
  `PaperLib.IsCrossedModule.ker_le_center`,
  `PaperLib.IsCrossedModule.eq_instMulDistribMulActionPiOneKer`.
- `PaperLib.Subgroup.Normal.isCrossedModule_subtype`, `PaperLib.Group.isCrossedModule_id`,
  `PaperLib.MulAut.instIsCrossedModuleConj`, `PaperLib.IsPrecrossedModule.instOne`,
  `PaperLib.isCrossedModule_one_iff`, `PaperLib.IsCrossedModule.instOne`,
  `PaperLib.MonoidHom.isCrossedModule_of_surjective_of_ker_le_center`,
  `PaperLib.NonabelianExteriorSquare.instIsCrossedModuleCommutatorHom`.

## References

- J. H. C. Whitehead, *Note on a previous paper entitled "On adding relations to homotopy groups"*,
  Ann. of Math. (2) 47 (1946), 806–810, DOI: `10.2307/1969237`.
- J. H. C. Whitehead, *Combinatorial homotopy. II*, Bull. Amer. Math. Soc. 55 (1949), 453–496,
  DOI: `10.1090/s0002-9904-1949-09213-3`.
- R. Brown, P. J. Higgins, and R. Sivera, *Nonabelian Algebraic Topology*, EMS Press (2011),
  DOI: `10.4171/083`.
* Danhua Song, Kai Lou, Ke Wu, Jie Yang, Fuhao Zhang, *3-form Yang-Mills based on 2-crossed
  modules*, arXiv:2108.12852 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace PaperLib

/-! ### 1. Precrossed Modules and Crossed Modules -/

section Defs
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- A group homomorphism `bdy : T →* G` equipped with `MulDistribMulAction G T` is a *precrossed
module* if $\partial(g \cdot t) = g\,\partial(t)\,g^{-1}$ for all $g \in G$ and $t \in T$. -/
class IsPrecrossedModule (bdy : T →* G) : Prop where
  /-- Equivariance of the boundary homomorphism with respect to conjugation in the base group. -/
  bdy_smul (g : G) (t : T) : bdy (g • t) = g * bdy t * g⁻¹

/-- Characterization of `IsPrecrossedModule bdy` by the boundary conjugation identity. -/
theorem isPrecrossedModule_iff {bdy : T →* G} :
    IsPrecrossedModule bdy ↔ ∀ (g : G) (t : T), bdy (g • t) = g * bdy t * g⁻¹ :=
  ⟨fun h ↦ h.bdy_smul, fun h ↦ ⟨h⟩⟩

/-- A group homomorphism `bdy : T →* G` equipped with `MulDistribMulAction G T` is a *crossed
module* if it is a precrossed module and satisfies $\partial(t) \cdot s = t s t^{-1}$. -/
class IsCrossedModule (bdy : T →* G) : Prop extends IsPrecrossedModule bdy where
  /-- The Peiffer identity relating the base action of `bdy t` to conjugation by `t` in `T`. -/
  peiffer (t s : T) : bdy t • s = t * s * t⁻¹

/-- Characterization of `IsCrossedModule bdy` by boundary equivariance and the Peiffer identity. -/
theorem isCrossedModule_iff {bdy : T →* G} :
    IsCrossedModule bdy ↔ (∀ (g : G) (t : T), bdy (g • t) = g * bdy t * g⁻¹) ∧
      (∀ t s : T, bdy t • s = t * s * t⁻¹) :=
  ⟨fun h ↦ ⟨h.bdy_smul, h.peiffer⟩, fun ⟨hb, hp⟩ ↦ { bdy_smul := hb, peiffer := hp }⟩
end Defs

namespace IsPrecrossedModule
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] {bdy : T →* G}
  [IsPrecrossedModule bdy]
/-- Boundary equivariance expressed via `MulAut.conj`. -/
theorem bdy_smul_eq_conj (g : G) (t : T) : bdy (g • t) = MulAut.conj g (bdy t) := bdy_smul g t

/-- Right-multiplied form $\partial(g \cdot t)\,g = g\,\partial(t)$ of boundary equivariance. -/
theorem bdy_smul_mul (g : G) (t : T) : bdy (g • t) * g = g * bdy t := by
  rw [bdy_smul, inv_mul_cancel_right]

/-- Boundary equivariance for inverse base elements. -/
theorem bdy_inv_smul (g : G) (t : T) : bdy (g⁻¹ • t) = g⁻¹ * bdy t * g := by rw [bdy_smul, inv_inv]
end IsPrecrossedModule

namespace IsCrossedModule
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] {bdy : T →* G}
  [IsCrossedModule bdy]
/-- The Peiffer identity expressed via `MulAut.conj`. -/
theorem peiffer_eq_conj (t s : T) : bdy t • s = MulAut.conj t s := peiffer (bdy := bdy) t s

/-- Every element $t \in T$ of a crossed module is fixed by its own boundary image $\partial(t)$. -/
theorem bdy_smul_self (t : T) : bdy t • t = t := by rw [peiffer (bdy := bdy), mul_inv_cancel_right]

/-- Action of $(\partial t)^{-1}$ on $s \in T$ by inverse conjugation $t^{-1} s t$. -/
theorem bdy_inv_smul (t s : T) : (bdy t)⁻¹ • s = t⁻¹ * s * t := by
  rw [← map_inv, peiffer (bdy := bdy), inv_inv]
end IsCrossedModule

/-! ### 2. Morphisms and Equivalences of Precrossed and Crossed Modules -/

/-- A morphism between boundary homomorphisms `bdy₁ : T₁ →* G₁` and `bdy₂ : T₂ →* G₂` consists of
homomorphisms `homTop : T₁ →* T₂` and `homBot : G₁ →* G₂` intertwining boundaries and actions. -/
@[ext]
structure CrossedModuleHom {T₁ G₁ T₂ G₂ : Type*} [Group T₁] [Group G₁]
    [MulDistribMulAction G₁ T₁] [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂]
    (bdy₁ : T₁ →* G₁) (bdy₂ : T₂ →* G₂) where
  /-- The top group homomorphism `T₁ →* T₂`. -/
  homTop : T₁ →* T₂
  /-- The base group homomorphism `G₁ →* G₂`. -/
  homBot : G₁ →* G₂
  /-- Compatibility with the boundary homomorphisms (`CrossedModuleHom.comm_bdy`). -/
  comm_bdy' : ∀ t : T₁, bdy₂ (homTop t) = homBot (bdy₁ t)
  /-- Equivariance with respect to the base actions (`CrossedModuleHom.homTop_smul`). -/
  map_smul' : ∀ (g : G₁) (t : T₁), homTop (g • t) = homBot g • homTop t

namespace CrossedModuleHom
section Basic
variable {T₁ G₁ T₂ G₂ T₃ G₃ : Type*} [Group T₁] [Group G₁] [MulDistribMulAction G₁ T₁]
  [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂] [Group T₃] [Group G₃]
  [MulDistribMulAction G₃ T₃] {bdy₁ : T₁ →* G₁} {bdy₂ : T₂ →* G₂} {bdy₃ : T₃ →* G₃}
/-- Top component of a constructed `CrossedModuleHom`. -/
theorem mk_homTop (α : T₁ →* T₂) (β : G₁ →* G₂) (hc : ∀ t, bdy₂ (α t) = β (bdy₁ t))
    (hs : ∀ g t, α (g • t) = β g • α t) : (CrossedModuleHom.mk α β hc hs).homTop = α := rfl

/-- Base component of a constructed `CrossedModuleHom`. -/
theorem mk_homBot (α : T₁ →* T₂) (β : G₁ →* G₂) (hc : ∀ t, bdy₂ (α t) = β (bdy₁ t))
    (hs : ∀ g t, α (g • t) = β g • α t) : (CrossedModuleHom.mk α β hc hs).homBot = β := rfl

@[simp, grind =] theorem comm_bdy (f : CrossedModuleHom bdy₁ bdy₂) (t : T₁) :
    bdy₂ (f.homTop t) = f.homBot (bdy₁ t) := f.comm_bdy' t

@[simp] theorem bdy_comp_homTop (f : CrossedModuleHom bdy₁ bdy₂) :
    bdy₂.comp f.homTop = f.homBot.comp bdy₁ := by ext t; exact f.comm_bdy t

@[simp, grind =] theorem homTop_smul (f : CrossedModuleHom bdy₁ bdy₂) (g : G₁) (t : T₁) :
    f.homTop (g • t) = f.homBot g • f.homTop t := f.map_smul' g t

/-- The identity morphism on a boundary homomorphism `bdy : T →* G`. -/
@[expose] def id (bdy : T₁ →* G₁) : CrossedModuleHom bdy bdy :=
  ⟨MonoidHom.id T₁, MonoidHom.id G₁, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem id_homTop (bdy : T₁ →* G₁) : (id bdy).homTop = MonoidHom.id T₁ := rfl

@[simp] theorem id_homBot (bdy : T₁ →* G₁) : (id bdy).homBot = MonoidHom.id G₁ := rfl

/-- Composition of morphisms of precrossed or crossed modules. -/
@[expose] def comp (g : CrossedModuleHom bdy₂ bdy₃) (f : CrossedModuleHom bdy₁ bdy₂) :
    CrossedModuleHom bdy₁ bdy₃ :=
  ⟨g.homTop.comp f.homTop, g.homBot.comp f.homBot,
    fun t ↦ by simp only [MonoidHom.comp_apply, comm_bdy],
    fun x t ↦ by simp only [MonoidHom.comp_apply, homTop_smul]⟩

@[simp] theorem comp_homTop (g : CrossedModuleHom bdy₂ bdy₃) (f : CrossedModuleHom bdy₁ bdy₂) :
    (g.comp f).homTop = g.homTop.comp f.homTop := rfl

@[simp] theorem comp_homBot (g : CrossedModuleHom bdy₂ bdy₃) (f : CrossedModuleHom bdy₁ bdy₂) :
    (g.comp f).homBot = g.homBot.comp f.homBot := rfl

@[simp] theorem comp_id (f : CrossedModuleHom bdy₁ bdy₂) : f.comp (id bdy₁) = f := by ext <;> rfl

@[simp] theorem id_comp (f : CrossedModuleHom bdy₁ bdy₂) : (id bdy₂).comp f = f := by ext <;> rfl

/-- Associativity of composition of `CrossedModuleHom`s. -/
theorem comp_assoc {T₄ G₄ : Type*} [Group T₄] [Group G₄] [MulDistribMulAction G₄ T₄]
    {bdy₄ : T₄ →* G₄} (h : CrossedModuleHom bdy₃ bdy₄)
    (g : CrossedModuleHom bdy₂ bdy₃) (f : CrossedModuleHom bdy₁ bdy₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end Basic

section EndMonoid
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] (bdy : T →* G)
/-- Endomorphisms `CrossedModuleHom bdy bdy` form a monoid (`f * g = f.comp g`). -/
instance instMonoid : Monoid (CrossedModuleHom bdy bdy) :=
  { one := id bdy, mul := comp, one_mul := id_comp, mul_one := comp_id
    mul_assoc := fun _ _ _ ↦ rfl }

/-- Inhabited instance on `CrossedModuleHom bdy bdy` via the identity endomorphism. -/
instance instInhabited : Inhabited (CrossedModuleHom bdy bdy) := ⟨1⟩

/-- Definitional equality for `1 : CrossedModuleHom bdy bdy`. -/
lemma one_def : (1 : CrossedModuleHom bdy bdy) = CrossedModuleHom.id bdy := rfl

/-- Definitional equality for multiplication (composition) in `CrossedModuleHom bdy bdy`. -/
lemma mul_def (f g : CrossedModuleHom bdy bdy) : f * g = f.comp g := rfl

@[simp] theorem one_homTop : (1 : CrossedModuleHom bdy bdy).homTop = MonoidHom.id T := rfl

@[simp] theorem one_homBot : (1 : CrossedModuleHom bdy bdy).homBot = MonoidHom.id G := rfl

@[simp] theorem mul_homTop (f g : CrossedModuleHom bdy bdy) :
    (f * g).homTop = f.homTop.comp g.homTop := rfl

@[simp] theorem mul_homBot (f g : CrossedModuleHom bdy bdy) :
    (f * g).homBot = f.homBot.comp g.homBot := rfl
end EndMonoid
end CrossedModuleHom

/-- An equivalence (isomorphism) between `bdy₁ : T₁ →* G₁` and `bdy₂ : T₂ →* G₂` consists of group
isomorphisms `equivTop : T₁ ≃* T₂` and `equivBot : G₁ ≃* G₂` intertwining boundaries and actions. -/
@[ext]
structure CrossedModuleEquiv {T₁ G₁ T₂ G₂ : Type*} [Group T₁] [Group G₁]
    [MulDistribMulAction G₁ T₁] [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂]
    (bdy₁ : T₁ →* G₁) (bdy₂ : T₂ →* G₂) where
  /-- The top group isomorphism `T₁ ≃* T₂`. -/
  equivTop : T₁ ≃* T₂
  /-- The base group isomorphism `G₁ ≃* G₂`. -/
  equivBot : G₁ ≃* G₂
  /-- Compatibility with the boundary homomorphisms (`CrossedModuleEquiv.comm_bdy`). -/
  comm_bdy' : ∀ t : T₁, bdy₂ (equivTop t) = equivBot (bdy₁ t)
  /-- Equivariance with respect to the base actions (`CrossedModuleEquiv.equivTop_smul`). -/
  map_smul' : ∀ (g : G₁) (t : T₁), equivTop (g • t) = equivBot g • equivTop t

namespace CrossedModuleEquiv
section Basic
variable {T₁ G₁ T₂ G₂ T₃ G₃ : Type*} [Group T₁] [Group G₁] [MulDistribMulAction G₁ T₁]
  [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂] [Group T₃] [Group G₃]
  [MulDistribMulAction G₃ T₃] {bdy₁ : T₁ →* G₁} {bdy₂ : T₂ →* G₂} {bdy₃ : T₃ →* G₃}
/-- Top component of a constructed `CrossedModuleEquiv`. -/
theorem mk_equivTop (α : T₁ ≃* T₂) (β : G₁ ≃* G₂) (hc : ∀ t, bdy₂ (α t) = β (bdy₁ t))
    (hs : ∀ g t, α (g • t) = β g • α t) : (CrossedModuleEquiv.mk α β hc hs).equivTop = α := rfl

/-- Base component of a constructed `CrossedModuleEquiv`. -/
theorem mk_equivBot (α : T₁ ≃* T₂) (β : G₁ ≃* G₂) (hc : ∀ t, bdy₂ (α t) = β (bdy₁ t))
    (hs : ∀ g t, α (g • t) = β g • α t) : (CrossedModuleEquiv.mk α β hc hs).equivBot = β := rfl

@[simp, grind =] theorem comm_bdy (e : CrossedModuleEquiv bdy₁ bdy₂) (t : T₁) :
    bdy₂ (e.equivTop t) = e.equivBot (bdy₁ t) := e.comm_bdy' t

@[simp, grind =] theorem equivTop_smul (e : CrossedModuleEquiv bdy₁ bdy₂) (g : G₁) (t : T₁) :
    e.equivTop (g • t) = e.equivBot g • e.equivTop t := e.map_smul' g t

/-- Forgetful conversion of a `CrossedModuleEquiv` into its underlying `CrossedModuleHom`. -/
@[expose] def toCrossedModuleHom (e : CrossedModuleEquiv bdy₁ bdy₂) : CrossedModuleHom bdy₁ bdy₂ :=
  ⟨e.equivTop.toMonoidHom, e.equivBot.toMonoidHom, e.comm_bdy, e.equivTop_smul⟩

@[simp] theorem toCrossedModuleHom_homTop (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.toCrossedModuleHom.homTop = e.equivTop.toMonoidHom := rfl

@[simp] theorem toCrossedModuleHom_homBot (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.toCrossedModuleHom.homBot = e.equivBot.toMonoidHom := rfl

/-- Upgrade a `CrossedModuleHom` with bijective top and base maps to a `CrossedModuleEquiv`. -/
@[expose] noncomputable def ofBijective (f : CrossedModuleHom bdy₁ bdy₂)
    (hTop : Function.Bijective f.homTop) (hBot : Function.Bijective f.homBot) :
    CrossedModuleEquiv bdy₁ bdy₂ :=
  ⟨MulEquiv.ofBijective f.homTop hTop, MulEquiv.ofBijective f.homBot hBot, f.comm_bdy,
    f.homTop_smul⟩

@[simp] theorem ofBijective_equivTop_apply (f : CrossedModuleHom bdy₁ bdy₂)
    (hTop : Function.Bijective f.homTop) (hBot : Function.Bijective f.homBot) (t : T₁) :
    (ofBijective f hTop hBot).equivTop t = f.homTop t := rfl

@[simp] theorem ofBijective_equivBot_apply (f : CrossedModuleHom bdy₁ bdy₂)
    (hTop : Function.Bijective f.homTop) (hBot : Function.Bijective f.homBot) (g : G₁) :
    (ofBijective f hTop hBot).equivBot g = f.homBot g := rfl

/-- Identity equivalence of a boundary homomorphism `bdy : T₁ →* G₁`. -/
@[expose] def refl (bdy : T₁ →* G₁) : CrossedModuleEquiv bdy bdy :=
  ⟨MulEquiv.refl T₁, MulEquiv.refl G₁, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem refl_equivTop (bdy : T₁ →* G₁) : (refl bdy).equivTop = MulEquiv.refl T₁ := rfl

@[simp] theorem refl_equivBot (bdy : T₁ →* G₁) : (refl bdy).equivBot = MulEquiv.refl G₁ := rfl

/-- Inverse equivalence of a `CrossedModuleEquiv`. -/
@[expose] def symm (e : CrossedModuleEquiv bdy₁ bdy₂) : CrossedModuleEquiv bdy₂ bdy₁ :=
  ⟨e.equivTop.symm, e.equivBot.symm,
    fun t₂ ↦ e.equivBot.injective <| by
      rw [← e.comm_bdy, e.equivTop.apply_symm_apply, e.equivBot.apply_symm_apply],
    fun g₂ t₂ ↦ e.equivTop.injective <| by
      rw [e.equivTop_smul, e.equivTop.apply_symm_apply (g₂ • t₂),
        e.equivBot.apply_symm_apply g₂, e.equivTop.apply_symm_apply t₂]⟩

@[simp] theorem symm_equivTop (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.symm.equivTop = e.equivTop.symm := rfl

@[simp] theorem symm_equivBot (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.symm.equivBot = e.equivBot.symm := rfl

/-- Diagrammatic composition of equivalences (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose] def trans (e₁ : CrossedModuleEquiv bdy₁ bdy₂) (e₂ : CrossedModuleEquiv bdy₂ bdy₃) :
    CrossedModuleEquiv bdy₁ bdy₃ :=
  ⟨e₁.equivTop.trans e₂.equivTop, e₁.equivBot.trans e₂.equivBot,
    fun t ↦ by simp only [MulEquiv.trans_apply, comm_bdy],
    fun g t ↦ by simp only [MulEquiv.trans_apply, equivTop_smul]⟩

@[simp] theorem trans_equivTop (e₁ : CrossedModuleEquiv bdy₁ bdy₂)
    (e₂ : CrossedModuleEquiv bdy₂ bdy₃) :
    (e₁.trans e₂).equivTop = e₁.equivTop.trans e₂.equivTop := rfl

@[simp] theorem trans_equivBot (e₁ : CrossedModuleEquiv bdy₁ bdy₂)
    (e₂ : CrossedModuleEquiv bdy₂ bdy₃) :
    (e₁.trans e₂).equivBot = e₁.equivBot.trans e₂.equivBot := rfl

@[simp] theorem symm_symm (e : CrossedModuleEquiv bdy₁ bdy₂) : e.symm.symm = e := rfl

@[simp] theorem refl_symm (bdy : T₁ →* G₁) : (refl bdy).symm = refl bdy := rfl

@[simp] theorem trans_refl (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.trans (refl bdy₂) = e := by ext <;> rfl

@[simp] theorem refl_trans (e : CrossedModuleEquiv bdy₁ bdy₂) :
    (refl bdy₁).trans e = e := by ext <;> rfl

@[simp] theorem self_trans_symm (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.trans e.symm = refl bdy₁ := by ext x <;> simp

@[simp] theorem symm_trans_self (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.symm.trans e = refl bdy₂ := by ext x <;> simp

/-- Associativity of `CrossedModuleEquiv.trans`. -/
theorem trans_assoc {T₄ G₄ : Type*} [Group T₄] [Group G₄] [MulDistribMulAction G₄ T₄]
    {bdy₄ : T₄ →* G₄} (e₁ : CrossedModuleEquiv bdy₁ bdy₂)
    (e₂ : CrossedModuleEquiv bdy₂ bdy₃) (e₃ : CrossedModuleEquiv bdy₃ bdy₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Push `IsPrecrossedModule` forward along a `CrossedModuleEquiv`. -/
theorem isPrecrossedModule (e : CrossedModuleEquiv bdy₁ bdy₂) [IsPrecrossedModule bdy₁] :
    IsPrecrossedModule bdy₂ where
  bdy_smul g₂ t₂ := by
    obtain ⟨g₁, rfl⟩ := e.equivBot.surjective g₂; obtain ⟨t₁, rfl⟩ := e.equivTop.surjective t₂
    rw [← e.equivTop_smul, e.comm_bdy, IsPrecrossedModule.bdy_smul, map_mul, map_mul, map_inv,
      e.comm_bdy]

/-- `IsPrecrossedModule` is invariant under `CrossedModuleEquiv`. -/
theorem isPrecrossedModule_iff (e : CrossedModuleEquiv bdy₁ bdy₂) :
    IsPrecrossedModule bdy₁ ↔ IsPrecrossedModule bdy₂ :=
  ⟨fun _ ↦ e.isPrecrossedModule, fun _ ↦ e.symm.isPrecrossedModule⟩

/-- Push `IsCrossedModule` forward along a `CrossedModuleEquiv`. -/
theorem isCrossedModule (e : CrossedModuleEquiv bdy₁ bdy₂) [IsCrossedModule bdy₁] :
    IsCrossedModule bdy₂ :=
  { e.isPrecrossedModule with
    peiffer := fun t₂ s₂ ↦ by
      obtain ⟨t₁, rfl⟩ := e.equivTop.surjective t₂; obtain ⟨s₁, rfl⟩ := e.equivTop.surjective s₂
      rw [e.comm_bdy, ← e.equivTop_smul, IsCrossedModule.peiffer (bdy := bdy₁), map_mul, map_mul,
        map_inv] }

/-- `IsCrossedModule` is invariant under `CrossedModuleEquiv`. -/
theorem isCrossedModule_iff (e : CrossedModuleEquiv bdy₁ bdy₂) :
    IsCrossedModule bdy₁ ↔ IsCrossedModule bdy₂ :=
  ⟨fun _ ↦ e.isCrossedModule, fun _ ↦ e.symm.isCrossedModule⟩
end Basic

section AutGroup
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] (bdy : T →* G)
/-- Automorphism group structure on `CrossedModuleEquiv bdy bdy` (`e₁ * e₂ = e₂.trans e₁`). -/
instance instGroup : Group (CrossedModuleEquiv bdy bdy) :=
  { one := refl bdy, mul := fun e₁ e₂ ↦ e₂.trans e₁, inv := symm, mul_assoc := fun _ _ _ ↦ rfl,
    one_mul := fun _ ↦ rfl, mul_one := fun _ ↦ rfl, inv_mul_cancel := self_trans_symm }

/-- Inhabited instance on `CrossedModuleEquiv bdy bdy` via the identity automorphism. -/
instance instInhabited : Inhabited (CrossedModuleEquiv bdy bdy) := ⟨1⟩

/-- Definitional equality for `1 : CrossedModuleEquiv bdy bdy`. -/
lemma one_def : (1 : CrossedModuleEquiv bdy bdy) = CrossedModuleEquiv.refl bdy := rfl

/-- Definitional equality for multiplication in `CrossedModuleEquiv bdy bdy`. -/
lemma mul_def (e₁ e₂ : CrossedModuleEquiv bdy bdy) : e₁ * e₂ = e₂.trans e₁ := rfl

/-- Definitional equality for inversion in `CrossedModuleEquiv bdy bdy`. -/
lemma inv_def (e : CrossedModuleEquiv bdy bdy) : e⁻¹ = e.symm := rfl

@[simp] theorem one_equivTop : (1 : CrossedModuleEquiv bdy bdy).equivTop = MulEquiv.refl T := rfl

@[simp] theorem one_equivBot : (1 : CrossedModuleEquiv bdy bdy).equivBot = MulEquiv.refl G := rfl

@[simp] theorem mul_equivTop_apply (e₁ e₂ : CrossedModuleEquiv bdy bdy) (t : T) :
    (e₁ * e₂).equivTop t = e₁.equivTop (e₂.equivTop t) := rfl

@[simp] theorem mul_equivBot_apply (e₁ e₂ : CrossedModuleEquiv bdy bdy) (g : G) :
    (e₁ * e₂).equivBot g = e₁.equivBot (e₂.equivBot g) := rfl

@[simp] theorem inv_equivTop (e : CrossedModuleEquiv bdy bdy) :
    (e⁻¹).equivTop = e.equivTop.symm := rfl

@[simp] theorem inv_equivBot (e : CrossedModuleEquiv bdy bdy) :
    (e⁻¹).equivBot = e.equivBot.symm := rfl
end AutGroup
end CrossedModuleEquiv

/-! ### 3. Fundamental Exact Sequence and Homotopy Invariants -/

namespace IsPrecrossedModule
section Sequence
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
end Sequence
end IsPrecrossedModule

/-- In any precrossed module `bdy : T →* G`, the image `bdy.range` is a normal subgroup of `G`. -/
scoped instance IsPrecrossedModule.rangeNormal {T G : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] {bdy : T →* G} [IsPrecrossedModule bdy] : bdy.range.Normal :=
  ⟨fun _ ⟨t, ht⟩ g ↦ ⟨g • t, by rw [bdy_smul, ht]⟩⟩

namespace IsPrecrossedModule
/-- The fundamental group (cokernel) $\pi_1(\partial) = G / \mathrm{im}(\partial)$ of `bdy`. -/
@[expose]
def PiOne {T G : Type*} [Group T] [Group G] (bdy : T →* G) : Type _ := G ⧸ bdy.range

/-- Definitional equality for `PiOne bdy`. -/
lemma piOne_def {T G : Type*} [Group T] [Group G] (bdy : T →* G) :
    PiOne bdy = (G ⧸ bdy.range) := rfl

section Sequence
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- Group structure on $\pi_1(\partial) = G / \mathrm{im}(\partial)$. -/
instance instGroupPiOne (bdy : T →* G) [IsPrecrossedModule bdy] : Group (PiOne bdy) :=
  QuotientGroup.Quotient.group bdy.range

/-- Inhabited instance on $\pi_1(\partial)$ via $1$. -/
instance instInhabitedPiOne (bdy : T →* G) [IsPrecrossedModule bdy] :
    Inhabited (PiOne bdy) := ⟨1⟩

/-- The canonical quotient homomorphism $G \to_* \pi_1(\partial)$ onto the cokernel of `bdy`. -/
@[expose] def mkPiOne (bdy : T →* G) [IsPrecrossedModule bdy] : G →* PiOne bdy :=
  QuotientGroup.mk' bdy.range

/-- Definitional equality for `mkPiOne bdy`. -/
lemma mkPiOne_def (bdy : T →* G) [IsPrecrossedModule bdy] :
    mkPiOne bdy = QuotientGroup.mk' bdy.range := rfl

/-- Surjectivity of the cokernel projection `mkPiOne bdy : G →* PiOne bdy`. -/
theorem mkPiOne_surjective (bdy : T →* G) [IsPrecrossedModule bdy] :
    Function.Surjective (mkPiOne bdy) := QuotientGroup.mk'_surjective bdy.range

/-- Exactness at $G$: the kernel of `mkPiOne bdy` equals the image `bdy.range`. -/
@[simp] theorem ker_mkPiOne (bdy : T →* G) [IsPrecrossedModule bdy] :
    (mkPiOne bdy).ker = bdy.range := QuotientGroup.ker_mk' bdy.range

theorem mkPiOne_eq_one_iff {bdy : T →* G} [IsPrecrossedModule bdy] {g : G} :
    mkPiOne bdy g = 1 ↔ g ∈ bdy.range := by rw [← MonoidHom.mem_ker, ker_mkPiOne]

/-- Composite vanishing `mkPiOne bdy (bdy t) = 1` along $T \to G \to \pi_1(\partial)$. -/
@[simp, grind =] theorem mkPiOne_bdy {bdy : T →* G} [IsPrecrossedModule bdy] (t : T) :
    mkPiOne bdy (bdy t) = 1 := mkPiOne_eq_one_iff.mpr ⟨t, rfl⟩

/-- Quotient induction principle for `PiOne bdy`. -/
@[elab_as_elim] theorem piOne_induction_on {bdy : T →* G} [IsPrecrossedModule bdy]
    {motive : PiOne bdy → Prop} (x : PiOne bdy) (hm : ∀ g : G, motive (mkPiOne bdy g)) :
    motive x := QuotientGroup.induction_on x hm

/-- When `bdy : T →* G` is surjective, $\pi_1(\partial) = G / \mathrm{im}(\partial)$ is trivial. -/
theorem subsingleton_piOne_of_surjective {bdy : T →* G} [IsPrecrossedModule bdy]
    (hsurj : Function.Surjective bdy) : Subsingleton (PiOne bdy) :=
  ⟨fun x y ↦ piOne_induction_on x fun g₁ ↦ piOne_induction_on y fun g₂ ↦ by
    obtain ⟨t₁, rfl⟩ := hsurj g₁; obtain ⟨t₂, rfl⟩ := hsurj g₂; rw [mkPiOne_bdy, mkPiOne_bdy]⟩

/-- Two homomorphisms out of `PiOne bdy` agree if their composites with `mkPiOne bdy` agree. -/
@[ext] theorem piOne_hom_ext {bdy : T →* G} [IsPrecrossedModule bdy] {M : Type*} [Monoid M]
    {φ ψ : PiOne bdy →* M} (h : φ.comp (mkPiOne bdy) = ψ.comp (mkPiOne bdy)) : φ = ψ :=
  QuotientGroup.monoidHom_ext bdy.range h

/-- Descend $\varphi : G \to_* M$ vanishing on `bdy.range` to $\pi_1(\partial) \to_* M$. -/
@[expose] def liftPiOne {bdy : T →* G} [IsPrecrossedModule bdy] {M : Type*} [Monoid M]
    (φ : G →* M) (hφ : bdy.range ≤ φ.ker) : PiOne bdy →* M := QuotientGroup.lift bdy.range φ hφ

@[simp, grind =] theorem liftPiOne_mkPiOne {bdy : T →* G} [IsPrecrossedModule bdy] {M : Type*}
    [Monoid M] (φ : G →* M) (hφ : bdy.range ≤ φ.ker) (g : G) :
    liftPiOne φ hφ (mkPiOne bdy g) = φ g := rfl

/-- In any precrossed module `bdy : T →* G`, the kernel $\ker(\partial)$ is $G$-invariant. -/
theorem smul_mem_ker {bdy : T →* G} [IsPrecrossedModule bdy] (g : G) {t : T}
    (ht : t ∈ bdy.ker) : g • t ∈ bdy.ker := by
  rw [MonoidHom.mem_ker] at ht ⊢; rw [bdy_smul, ht, mul_one, mul_inv_cancel]
end Sequence
end IsPrecrossedModule

/-- Restricted action of `G` by group automorphisms on $\pi_2(\partial) = \ker(\partial)$. -/
scoped instance IsPrecrossedModule.instMulDistribMulActionKer {T G : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] {bdy : T →* G} [IsPrecrossedModule bdy] :
    MulDistribMulAction G bdy.ker where
  smul g k := ⟨g • (k : T), smul_mem_ker g k.property⟩
  one_smul k := Subtype.ext (one_smul G (k : T))
  mul_smul g₁ g₂ k := Subtype.ext (mul_smul g₁ g₂ (k : T))
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g k₁ k₂ := Subtype.ext (smul_mul' g (k₁ : T) (k₂ : T))

namespace IsPrecrossedModule
section Sequence
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
@[simp, norm_cast] theorem val_smul_ker {bdy : T →* G} [IsPrecrossedModule bdy] (g : G)
    (k : bdy.ker) : ((g • k : bdy.ker) : T) = g • (k : T) := rfl

/-- Formula $\partial((\partial t \cdot s)\, s^{-1}) = [\partial t, \partial s]$. -/
theorem bdy_smul_mul_inv {bdy : T →* G} [IsPrecrossedModule bdy] (t s : T) :
    bdy ((bdy t • s) * s⁻¹) = ⁅bdy t, bdy s⁆ := by
  rw [map_mul, map_inv, bdy_smul, commutatorElement_def]
end Sequence

section CommutatorImage
variable {T G : Type*} [Group T] [Group G]
/-- Boundary compatibility with group commutators: $\partial([t, s]) = [\partial t, \partial s]$. -/
theorem bdy_commutatorElement (bdy : T →* G) (t s : T) :
    bdy ⁅t, s⁆ = ⁅bdy t, bdy s⁆ := map_commutatorElement bdy t s

/-- The image of $[T, T]$ under `bdy` equals $[\mathrm{im}\,\partial, \mathrm{im}\,\partial]$. -/
theorem map_commutator_eq (bdy : T →* G) :
    (commutator T).map bdy = ⁅bdy.range, bdy.range⁆ := by
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top]
end CommutatorImage
end IsPrecrossedModule

open scoped IsPrecrossedModule

namespace IsCrossedModule
section Sequence
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] {bdy : T →* G}
  [IsCrossedModule bdy]
/-- In any crossed module `bdy : T →* G`, $\pi_2(\partial) = \ker(\partial)$ lies in $Z(T)$. -/
theorem ker_le_center : bdy.ker ≤ Subgroup.center T := fun k hk ↦
  Subgroup.mem_center_iff.mpr fun t ↦ by
    have hp := peiffer (bdy := bdy) k t
    rw [MonoidHom.mem_ker.mp hk, one_smul] at hp
    simpa only [eq_mul_inv_iff_mul_eq] using hp

/-- Every element of $\ker(\partial)$ commutes with every element of $T$. -/
theorem commute_of_mem_ker {k : T} (hk : k ∈ bdy.ker) (t : T) : Commute k t :=
  (Subgroup.mem_center_iff.mp (ker_le_center hk) t).symm

/-- Explicit commutativity $k t = t k$ for $k \in \ker(\partial)$ and $t \in T$. -/
theorem mul_comm_of_mem_ker {k : T} (hk : k ∈ bdy.ker) (t : T) : k * t = t * k :=
  (Subgroup.mem_center_iff.mp (ker_le_center hk) t).symm
end Sequence
end IsCrossedModule

/-- Canonical abelian group structure on $\pi_2(\partial) = \ker(\partial)$ for a crossed module. -/
scoped instance IsCrossedModule.instCommGroupKer {T G : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] {bdy : T →* G} [IsCrossedModule bdy] : CommGroup bdy.ker :=
  { (inferInstance : Group bdy.ker) with
    mul_comm := fun a b ↦ Subtype.ext (mul_comm_of_mem_ker a.property (b : T)) }

/-- Multiplicative commutativity typeclass on $\pi_2(\partial) = \ker(\partial)$. -/
scoped instance IsCrossedModule.instIsMulCommutativeKer {T G : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] {bdy : T →* G} [IsCrossedModule bdy] :
    IsMulCommutative bdy.ker := ⟨⟨mul_comm⟩⟩

namespace IsCrossedModule
section Sequence
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T] {bdy : T →* G}
  [IsCrossedModule bdy]
/-- Triviality of the mixed commutator subgroup $[T, \ker(\partial)] = \bot$ in a crossed module. -/
theorem commutator_ker_eq_bot : ⁅(⊤ : Subgroup T), bdy.ker⁆ = ⊥ :=
  Subgroup.commutator_top_left_eq_bot_iff_le_center.mpr ker_le_center

/-- Expressing $[t, s] \in T$ via the base action: $(\partial t \cdot s)\, s^{-1} = [t, s]$. -/
theorem smul_mul_inv_eq_commutator (t s : T) : (bdy t • s) * s⁻¹ = ⁅t, s⁆ := by
  rw [peiffer (bdy := bdy), commutatorElement_def]

/-- Image elements $\partial(t) \in G$ act trivially on $\pi_2(\partial) = \ker(\partial)$. -/
@[simp] theorem bdy_smul_ker (t : T) (k : bdy.ker) : bdy t • k = k := by
  ext; rw [IsPrecrossedModule.val_smul_ker, peiffer (bdy :=
      bdy), ← mul_comm_of_mem_ker k.property t,
    mul_inv_cancel_right]

/-- Descended homomorphism $\pi_1(\partial) \to_* \mathrm{MulAut}(\ker \partial)$. -/
@[expose] def piOneToMulAutKer : IsPrecrossedModule.PiOne bdy →* MulAut bdy.ker :=
  IsPrecrossedModule.liftPiOne (MulDistribMulAction.toMulAut G bdy.ker) <| by
    rintro _ ⟨t, rfl⟩; exact MonoidHom.mem_ker.mpr (MulEquiv.ext fun k ↦ bdy_smul_ker t k)

/-- Induced $\pi_1(\partial)$-module structure on $\pi_2(\partial) = \ker(\partial)$. -/
instance instMulDistribMulActionPiOneKer :
    MulDistribMulAction (IsPrecrossedModule.PiOne bdy) bdy.ker where
  smul x k := piOneToMulAutKer (bdy := bdy) x k
  one_smul k := by change piOneToMulAutKer 1 k = k; rw [map_one, MulAut.one_apply]
  mul_smul x y k := by
    change piOneToMulAutKer (x * y) k = piOneToMulAutKer x (piOneToMulAutKer y k)
    rw [map_mul, MulAut.mul_apply]
  smul_one x := map_one (piOneToMulAutKer x)
  smul_mul x k₁ k₂ := map_mul (piOneToMulAutKer x) k₁ k₂

/-- Evaluation of the induced $\pi_1(\partial)$-action on $\ker(\partial)$ at `mkPiOne bdy g`. -/
@[simp, grind =] theorem mkPiOne_smul_ker (g : G) (k : bdy.ker) :
    IsPrecrossedModule.mkPiOne bdy g • k = g • k := rfl

/-- Uniqueness of the descended `MulDistribMulAction (IsPrecrossedModule.PiOne bdy) bdy.ker`
compatible with the ambient `G`-action on `bdy.ker`. -/
theorem eq_instMulDistribMulActionPiOneKer
    (act : MulDistribMulAction (IsPrecrossedModule.PiOne bdy) bdy.ker)
    (hact : ∀ (g : G) (k : bdy.ker),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ act.toSMul) (IsPrecrossedModule.mkPiOne bdy g) k =
        g • k) :
    act = instMulDistribMulActionPiOneKer (bdy := bdy) :=
  MulDistribMulAction.ext <| funext fun x ↦ IsPrecrossedModule.piOne_induction_on x fun g ↦
    funext fun k ↦ hact g k
end Sequence

/-- Every $G$-invariant subgroup $H \le T$ of a crossed module is automatically normal in $T$. -/
theorem normal_of_forall_smul_mem {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
    (bdy : T →* G) [IsCrossedModule bdy] {H : Subgroup T}
    (hH : ∀ (g : G) (h : T), h ∈ H → g • h ∈ H) : H.Normal :=
  ⟨fun h hh t ↦ by rw [← peiffer (bdy := bdy)]; exact hH (bdy t) h hh⟩
end IsCrossedModule

/-! ### Functoriality on $\pi_2 = \ker(\partial)$ and $\pi_1 = \mathrm{PiOne}(\partial)$ -/

namespace CrossedModuleHom
section Functoriality
variable {T₁ G₁ T₂ G₂ T₃ G₃ : Type*} [Group T₁] [Group G₁] [MulDistribMulAction G₁ T₁]
  [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂] [Group T₃] [Group G₃]
  [MulDistribMulAction G₃ T₃] {bdy₁ : T₁ →* G₁} {bdy₂ : T₂ →* G₂} {bdy₃ : T₃ →* G₃}
/-- Induced homomorphism $\pi_2(f) : \ker(\partial_1) \to_* \ker(\partial_2)$ on kernels. -/
@[expose] def mapKer (f : CrossedModuleHom bdy₁ bdy₂) : bdy₁.ker →* bdy₂.ker :=
  ⟨⟨fun k ↦ ⟨f.homTop (k : T₁), by
      rw [MonoidHom.mem_ker, f.comm_bdy, MonoidHom.mem_ker.mp k.property, map_one]⟩,
    Subtype.ext (map_one f.homTop)⟩, fun k₁ k₂ ↦ Subtype.ext (map_mul f.homTop (k₁ : T₁) (k₂ : T₁))⟩

@[simp, norm_cast] theorem val_mapKer (f : CrossedModuleHom bdy₁ bdy₂) (k : bdy₁.ker) :
    ((f.mapKer k : bdy₂.ker) : T₂) = f.homTop (k : T₁) := rfl

@[simp] theorem mapKer_id (bdy : T₁ →* G₁) : (id bdy).mapKer = MonoidHom.id bdy.ker := by ext; rfl

/-- Functoriality of `mapKer` under composition of `CrossedModuleHom`s. -/
theorem mapKer_comp (g : CrossedModuleHom bdy₂ bdy₃) (f : CrossedModuleHom bdy₁ bdy₂) :
    (g.comp f).mapKer = g.mapKer.comp f.mapKer := by ext; rfl

/-- Base-group equivariance of `mapKer` for precrossed module morphisms. -/
theorem mapKer_smul (f : CrossedModuleHom bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] (g : G₁) (k : bdy₁.ker) :
    f.mapKer (g • k) = f.homBot g • f.mapKer k := Subtype.ext (f.homTop_smul g (k : T₁))

/-- Induced homomorphism $\pi_1(f) : \pi_1(\partial_1) \to_* \pi_1(\partial_2)$ on cokernels. -/
@[expose] def mapPiOne (f : CrossedModuleHom bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] :
    IsPrecrossedModule.PiOne bdy₁ →* IsPrecrossedModule.PiOne bdy₂ :=
  IsPrecrossedModule.liftPiOne ((IsPrecrossedModule.mkPiOne bdy₂).comp f.homBot) <| by
    rintro _ ⟨t, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← f.comm_bdy, IsPrecrossedModule.mkPiOne_bdy]

@[simp, grind =] theorem mapPiOne_mkPiOne (f : CrossedModuleHom bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] (g : G₁) :
    f.mapPiOne (IsPrecrossedModule.mkPiOne bdy₁ g) =
      IsPrecrossedModule.mkPiOne bdy₂ (f.homBot g) := rfl

@[simp] theorem mapPiOne_id (bdy : T₁ →* G₁) [IsPrecrossedModule bdy] :
    (id bdy).mapPiOne = MonoidHom.id (IsPrecrossedModule.PiOne bdy) := by ext g; rfl

/-- Functoriality of `mapPiOne` under composition of precrossed module morphisms. -/
theorem mapPiOne_comp (g : CrossedModuleHom bdy₂ bdy₃) (f : CrossedModuleHom bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] [IsPrecrossedModule bdy₃] :
    (g.comp f).mapPiOne = g.mapPiOne.comp f.mapPiOne := by ext x; rfl

/-- Equivariance of $\pi_2(f)$ along $\pi_1(f)$ for morphisms of crossed modules. -/
theorem mapKer_smul_piOne (f : CrossedModuleHom bdy₁ bdy₂)
    [IsCrossedModule bdy₁] [IsCrossedModule bdy₂]
    (x : IsPrecrossedModule.PiOne bdy₁) (k : bdy₁.ker) :
    f.mapKer (x • k) = f.mapPiOne x • f.mapKer k :=
  IsPrecrossedModule.piOne_induction_on x fun g ↦ by
    rw [IsCrossedModule.mkPiOne_smul_ker, f.mapPiOne_mkPiOne, IsCrossedModule.mkPiOne_smul_ker]
    exact f.mapKer_smul g k
end Functoriality
end CrossedModuleHom

namespace CrossedModuleEquiv
section Functoriality
variable {T₁ G₁ T₂ G₂ : Type*} [Group T₁] [Group G₁] [MulDistribMulAction G₁ T₁]
  [Group T₂] [Group G₂] [MulDistribMulAction G₂ T₂] {bdy₁ : T₁ →* G₁} {bdy₂ : T₂ →* G₂}
/-- Isomorphism $\ker(\partial_1) \simeq_* \ker(\partial_2)$ induced by a `CrossedModuleEquiv`. -/
@[expose] def kerMulEquiv (e : CrossedModuleEquiv bdy₁ bdy₂) : bdy₁.ker ≃* bdy₂.ker :=
  { e.toCrossedModuleHom.mapKer with
    invFun := e.symm.toCrossedModuleHom.mapKer
    left_inv := fun k ↦ Subtype.ext (e.equivTop.symm_apply_apply (k : T₁))
    right_inv := fun k ↦ Subtype.ext (e.equivTop.apply_symm_apply (k : T₂)) }

@[simp, norm_cast] theorem val_kerMulEquiv (e : CrossedModuleEquiv bdy₁ bdy₂) (k : bdy₁.ker) :
    ((e.kerMulEquiv k : bdy₂.ker) : T₂) = e.equivTop (k : T₁) := rfl

@[simp] theorem kerMulEquiv_symm (e : CrossedModuleEquiv bdy₁ bdy₂) :
    e.kerMulEquiv.symm = e.symm.kerMulEquiv := rfl

/-- Isomorphism $\pi_1(\partial_1) \simeq_* \pi_1(\partial_2)$ induced by a `CrossedModuleEquiv`. -/
@[expose] def piOneMulEquiv (e : CrossedModuleEquiv bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] :
    IsPrecrossedModule.PiOne bdy₁ ≃* IsPrecrossedModule.PiOne bdy₂ :=
  { e.toCrossedModuleHom.mapPiOne with
    toFun := e.toCrossedModuleHom.mapPiOne, invFun := e.symm.toCrossedModuleHom.mapPiOne
    left_inv := fun x ↦ IsPrecrossedModule.piOne_induction_on x fun _ ↦ by simp
    right_inv := fun y ↦ IsPrecrossedModule.piOne_induction_on y fun _ ↦ by simp }

@[simp, grind =] theorem piOneMulEquiv_mkPiOne (e : CrossedModuleEquiv bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] (g : G₁) :
    e.piOneMulEquiv (IsPrecrossedModule.mkPiOne bdy₁ g) =
      IsPrecrossedModule.mkPiOne bdy₂ (e.equivBot g) := rfl

@[simp] theorem piOneMulEquiv_symm (e : CrossedModuleEquiv bdy₁ bdy₂)
    [IsPrecrossedModule bdy₁] [IsPrecrossedModule bdy₂] :
    e.piOneMulEquiv.symm = e.symm.piOneMulEquiv := rfl
end Functoriality
end CrossedModuleEquiv

/-! ### 4. Five Canonical Families of Crossed Modules -/

/-! #### 4.1 Injective Precrossed Modules and Normal Subgroups -/

/-- Every injective precrossed module satisfies the Peiffer identity and is a crossed module. -/
theorem IsCrossedModule.of_injective {T G : Type*} [Group T] [Group G]
    [MulDistribMulAction G T] {bdy : T →* G} [IsPrecrossedModule bdy]
    (hinj : Function.Injective bdy) : IsCrossedModule bdy where
  peiffer t s := hinj <| by rw [IsPrecrossedModule.bdy_smul, map_mul, map_mul, map_inv]

/-- For any subgroup `H : Subgroup G`, $\pi_2(\iota_H) = \ker(\iota_H) = \bot$. -/
theorem Subgroup.Normal.ker_subtype_eq_bot {G : Type*} [Group G] (H : Subgroup G) :
    H.subtype.ker = ⊥ := Subgroup.ker_subtype H

section NormalSubgroupCrossedModule
attribute [local instance] Subgroup.conjugationAction
/-- For $H \trianglelefteq G$, the inclusion `H.subtype : H →* G` is a crossed module under
`Subgroup.conjugationAction`. -/
theorem Subgroup.Normal.isCrossedModule_subtype (G : Type*) [Group G] (H : Subgroup G)
    [H.Normal] : IsCrossedModule H.subtype :=
  have : IsPrecrossedModule H.subtype := ⟨Subgroup.coe_conjugationAction_smul H⟩
  IsCrossedModule.of_injective H.subtype_injective
attribute [local instance] Subgroup.Normal.isCrossedModule_subtype
/-- For $H \trianglelefteq G$, $\pi_1(\iota_H)$ is canonically isomorphic to $G / H$. -/
@[expose] def Subgroup.Normal.piOneSubtypeMulEquiv {G : Type*} [Group G] (H : Subgroup G)
    [H.Normal] : IsPrecrossedModule.PiOne H.subtype ≃* (G ⧸ H) :=
  QuotientGroup.quotientMulEquivOfEq (Subgroup.range_subtype H)

@[simp, grind =] theorem Subgroup.Normal.piOneSubtypeMulEquiv_mkPiOne {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (g : G) :
    Subgroup.Normal.piOneSubtypeMulEquiv H (IsPrecrossedModule.mkPiOne H.subtype g) =
      QuotientGroup.mk' H g := rfl

@[simp, grind =] theorem Subgroup.Normal.piOneSubtypeMulEquiv_symm_mk {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (g : G) :
    (Subgroup.Normal.piOneSubtypeMulEquiv H).symm (QuotientGroup.mk (s := H) g) =
      IsPrecrossedModule.mkPiOne H.subtype g := rfl
end NormalSubgroupCrossedModule

/-- Left conjugation action of a group `G` on itself by group automorphisms (`g • x = g * x * g⁻¹`).
Deliberately a `def` rather than a global `instance` to avoid action diamonds. -/
@[expose, instance_reducible]
def Group.conjMulDistribMulAction (G : Type*) [Group G] : MulDistribMulAction G G :=
  MulDistribMulAction.compHom G MulAut.conj

section ConjIdCrossedModule
attribute [local instance] Group.conjMulDistribMulAction
/-- Local high-priority conjugation `SMul` instance overriding `Mul.toSMul` on `G`. -/
@[expose, instance_reducible]
def Group.instSMulConjLocal {G : Type*} [Group G] : SMul G G :=
  (Group.conjMulDistribMulAction G).toSMul

attribute [local instance high] Group.instSMulConjLocal

/-- Explicit formula for `Group.conjMulDistribMulAction`. -/
theorem Group.conjSMul_def {G : Type*} [Group G] (g x : G) : g • x = g * x * g⁻¹ := rfl

/-- Under `Group.conjMulDistribMulAction`, `MonoidHom.id G` is a crossed module. -/
theorem Group.isCrossedModule_id (G : Type*) [Group G] : IsCrossedModule (MonoidHom.id G) :=
  { bdy_smul := fun _ _ ↦ rfl, peiffer := fun _ _ ↦ rfl }
end ConjIdCrossedModule

/-! #### 4.2 Inner Automorphism Crossed Module -/

/-- `MulAut.conj : G →* MulAut G` is a precrossed module under evaluation of `MulAut G` on `G`. -/
instance MulAut.instIsPrecrossedModuleConj {G : Type*} [Group G] :
    IsPrecrossedModule (MulAut.conj (G := G)) where
  bdy_smul φ g := MulEquiv.ext fun x ↦ by
    simp only [MulAut.smul_def, MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply,
      map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- `MulAut.conj : G →* MulAut G` is a crossed module under evaluation of `MulAut G` on `G`. -/
instance MulAut.instIsCrossedModuleConj {G : Type*} [Group G] :
    IsCrossedModule (MulAut.conj (G := G)) where peiffer _ _ := rfl

/-! #### 4.3 Zero-Boundary and $G$-Module Crossed Modules -/

section ZeroBoundaryKer
variable {T G : Type*} [Group T] [Group G]
/-- The second homotopy group $\pi_2(1) = \ker(1 : T \to_* G)$ equals $\top$. -/
theorem IsPrecrossedModule.ker_one_eq_top : (1 : T →* G).ker = ⊤ := MonoidHom.ker_one

/-- Canonical group isomorphism $\pi_2(1) = \ker(1 : T \to_* G) \simeq_* T$. -/
@[expose] def IsPrecrossedModule.kerOneMulEquiv : (1 : T →* G).ker ≃* T :=
  ⟨⟨fun k ↦ (k : T), fun t ↦ ⟨t, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] theorem IsPrecrossedModule.kerOneMulEquiv_apply (k : (1 : T →* G).ker) :
    IsPrecrossedModule.kerOneMulEquiv k = (k : T) := rfl

@[simp, norm_cast] theorem IsPrecrossedModule.val_kerOneMulEquiv_symm (t : T) :
    ((IsPrecrossedModule.kerOneMulEquiv (T := T) (G := G)).symm t : T) = t := rfl
end ZeroBoundaryKer

section ZeroBoundaryAction
variable {T G : Type*} [Group T] [Group G] [MulDistribMulAction G T]
/-- The trivial homomorphism `1 : T →* G` is always a precrossed module. -/
instance IsPrecrossedModule.instOne : IsPrecrossedModule (1 : T →* G) := ⟨fun _ _ ↦ by simp⟩

/-- For `1 : T →* G`, the cokernel $\pi_1(1)$ is canonically isomorphic to $G$. -/
@[expose] def IsPrecrossedModule.piOneOneMulEquiv : IsPrecrossedModule.PiOne (1 : T →* G) ≃* G :=
  ⟨⟨IsPrecrossedModule.liftPiOne (MonoidHom.id G) (by simp),
    IsPrecrossedModule.mkPiOne (1 : T →* G),
    fun x ↦ IsPrecrossedModule.piOne_induction_on x fun _ ↦ rfl, fun _ ↦ rfl⟩, map_mul _⟩

@[simp, grind =] theorem IsPrecrossedModule.piOneOneMulEquiv_mkPiOne (g : G) :
    IsPrecrossedModule.piOneOneMulEquiv (IsPrecrossedModule.mkPiOne (1 : T →* G) g) = g := rfl

@[simp, grind =] theorem IsPrecrossedModule.piOneOneMulEquiv_symm_apply (g : G) :
    (IsPrecrossedModule.piOneOneMulEquiv (T := T) (G := G)).symm g =
      IsPrecrossedModule.mkPiOne (1 : T →* G) g := rfl

/-- The trivial homomorphism `1 : T →* G` is a crossed module if and only if `T` is commutative. -/
theorem isCrossedModule_one_iff : IsCrossedModule (1 : T →* G) ↔ ∀ t s : T, t * s = s * t := by
  rw [isCrossedModule_iff]
  refine ⟨fun ⟨_, hp⟩ t s ↦ ?_, fun hcomm ↦ ⟨IsPrecrossedModule.bdy_smul, fun t s ↦ ?_⟩⟩
  · simpa only [MonoidHom.one_apply, one_smul, eq_mul_inv_iff_mul_eq, eq_comm] using hp t s
  · simp only [MonoidHom.one_apply, one_smul, hcomm t s, mul_inv_cancel_right]
end ZeroBoundaryAction

/-- Any commutative group `M` with `G`-action forms a crossed module via `1 : M →* G`. -/
instance IsCrossedModule.instOne {M G : Type*} [CommGroup M] [Group G] [MulDistribMulAction G M] :
    IsCrossedModule (1 : M →* G) := isCrossedModule_one_iff.mpr mul_comm

/-- For `1 : M →* G`, the induced $\pi_1(1)$-action on $\pi_2(1)$ recovers the given `G`-action. -/
theorem IsCrossedModule.kerOneMulEquiv_smul_piOne {M G : Type*} [CommGroup M] [Group G]
    [MulDistribMulAction G M] (x : IsPrecrossedModule.PiOne (1 : M →* G)) (k : (1 : M →* G).ker) :
    IsPrecrossedModule.kerOneMulEquiv (x • k) =
      IsPrecrossedModule.piOneOneMulEquiv x • IsPrecrossedModule.kerOneMulEquiv k :=
  IsPrecrossedModule.piOne_induction_on x fun _ ↦ rfl

/-! #### 4.4 Surjective Central Extensions -/

section CentralExtension
variable {E G : Type*} [Group E] [Group G]
private lemma conj_eq_of_map_eq_of_ker_le_center {p : E →* G} (hker : p.ker ≤ Subgroup.center E)
    {e₁ e₂ : E} (he : p e₁ = p e₂) (x : E) : e₁ * x * e₁⁻¹ = e₂ * x * e₂⁻¹ := by
  have hz : e₁⁻¹ * e₂ ∈ Subgroup.center E :=
    hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel])
  have hzx : (e₁⁻¹ * e₂) * x * (e₁⁻¹ * e₂)⁻¹ = x := by
    rw [← Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right]
  calc e₁ * x * e₁⁻¹ = e₁ * ((e₁⁻¹ * e₂) * x * (e₁⁻¹ * e₂)⁻¹) * e₁⁻¹ := by rw [hzx]
    _ = e₂ * x * e₂⁻¹ := by group

/-- Given a surjective central extension `p : E →* G`, `G` acts on `E` by conjugation via lifts. -/
@[expose, instance_reducible]
noncomputable def MonoidHom.centralExtMulDistribMulAction (p : E →* G)
    (hsurj : Function.Surjective p) (hker : p.ker ≤ Subgroup.center E) :
    MulDistribMulAction G E where
  smul g x := Function.surjInv hsurj g * x * (Function.surjInv hsurj g)⁻¹
  one_smul x := by
    change Function.surjInv hsurj 1 * x * (Function.surjInv hsurj 1)⁻¹ = x
    rw [conj_eq_of_map_eq_of_ker_le_center hker
      ((Function.surjInv_eq hsurj 1).trans p.map_one.symm) x, one_mul, inv_one, mul_one]
  mul_smul g₁ g₂ x := by
    let s := Function.surjInv hsurj
    change s (g₁ * g₂) * x * (s (g₁ * g₂))⁻¹ = s g₁ * (s g₂ * x * (s g₂)⁻¹) * (s g₁)⁻¹
    have hm : p (s (g₁ * g₂)) = p (s g₁ * s g₂) := by
      simp only [s, Function.surjInv_eq hsurj, map_mul]
    rw [conj_eq_of_map_eq_of_ker_le_center hker hm x]; group
  smul_one g := by change Function.surjInv hsurj g * 1 * (Function.surjInv hsurj g)⁻¹ = 1; group
  smul_mul g x y := by
    let s := Function.surjInv hsurj
    change s g * (x * y) * (s g)⁻¹ = (s g * x * (s g)⁻¹) * (s g * y * (s g)⁻¹); group

/-- Section independence of `MonoidHom.centralExtMulDistribMulAction` for any lift `p e = g`. -/
theorem MonoidHom.centralExtSMul_eq_conj_of_eq (p : E →* G) (hsurj : Function.Surjective p)
    (hker : p.ker ≤ Subgroup.center E) {e : E} {g : G} (he : p e = g) (x : E) :
    @HSMul.hSMul G E E
      (@instHSMul G E (MonoidHom.centralExtMulDistribMulAction p hsurj hker).toSMul) g x =
      e * x * e⁻¹ :=
  conj_eq_of_map_eq_of_ker_le_center hker ((Function.surjInv_eq hsurj g).trans he.symm) x

/-- Every surjective central extension `p : E →* G` forms a crossed module under lifts. -/
theorem MonoidHom.isCrossedModule_of_surjective_of_ker_le_center (p : E →* G)
    (hsurj : Function.Surjective p) (hker : p.ker ≤ Subgroup.center E) :
    @IsCrossedModule E G _ _ (MonoidHom.centralExtMulDistribMulAction p hsurj hker) p := by
  let _ : MulDistribMulAction G E := MonoidHom.centralExtMulDistribMulAction p hsurj hker
  refine { bdy_smul := fun g x ↦ ?_, peiffer := fun t s ↦ ?_ }
  · have he : p (Function.surjInv hsurj g) = g := Function.surjInv_eq hsurj g
    rw [MonoidHom.centralExtSMul_eq_conj_of_eq p hsurj hker he x, map_mul, map_mul, map_inv, he]
  · exact MonoidHom.centralExtSMul_eq_conj_of_eq p hsurj hker rfl s

/-- For any surjective central extension `p : E →* G`, $\pi_1(p)$ is trivial (`Subsingleton`). -/
theorem MonoidHom.subsingleton_piOne_of_surjective_of_ker_le_center (p : E →* G)
    (hsurj : Function.Surjective p) (hker : p.ker ≤ Subgroup.center E) :
    Subsingleton (IsPrecrossedModule.PiOne p) := by
  let _ : MulDistribMulAction G E := MonoidHom.centralExtMulDistribMulAction p hsurj hker
  let _ : IsCrossedModule p :=
    MonoidHom.isCrossedModule_of_surjective_of_ker_le_center p hsurj hker
  exact IsPrecrossedModule.subsingleton_piOne_of_surjective hsurj
end CentralExtension

/-! #### 4.5 Miller–Brown–Loday Non-Abelian Exterior Square -/

namespace NonabelianExteriorSquare
open _root_.NonabelianExteriorSquare
section CrossedModule
variable {G : Type*} [Group G]
/-- Canonical conjugation action of `G` on `NonabelianExteriorSquare G` via `conjAut`. -/
instance instMulDistribMulAction :
    MulDistribMulAction G (_root_.NonabelianExteriorSquare G) where
  smul g x := conjAut g x
  one_smul x := by change conjAut (1 : G) x = x; rw [map_one, MulAut.one_apply]
  mul_smul g₁ g₂ x := by
    change conjAut (g₁ * g₂) x = conjAut g₁ (conjAut g₂ x); rw [map_mul, MulAut.mul_apply]
  smul_one g := map_one (conjAut g)
  smul_mul g x y := map_mul (conjAut g) x y

/-- Scalar multiplication by `g : G` on `NonabelianExteriorSquare G` is `conjAut g`. -/
theorem smul_def (g : G) (x : _root_.NonabelianExteriorSquare G) : g • x = conjAut g x := rfl

/-- Action of `g : G` on `wedge x y` conjugates both factors by `g`. -/
@[simp, grind =] theorem smul_wedge (g x y : G) :
    g • wedge x y = wedge (g * x * g⁻¹) (g * y * g⁻¹) := conjAut_apply_wedge g x y

/-- `commutatorHom : NonabelianExteriorSquare G →* G` is a precrossed module under conjugation. -/
instance instIsPrecrossedModuleCommutatorHom : IsPrecrossedModule (commutatorHom (G := G)) where
  bdy_smul g t := DFunLike.congr_fun (hom_ext fun x y ↦ by
    change commutatorHom (conjAut g (wedge x y)) = g * commutatorHom (wedge x y) * g⁻¹
    rw [conjAut_apply_wedge, commutatorHom_wedge, commutatorHom_wedge,
      conjugate_commutatorElement] :
    commutatorHom.comp (conjAut g).toMonoidHom = (MulAut.conj g).toMonoidHom.comp commutatorHom) t

private lemma wedge_mul_left_smul (g₁ g₂ h : G) :
    wedge (g₁ * g₂) h = (g₁ • wedge g₂ h) * wedge g₁ h := by rw [wedge_mul_left, smul_wedge]

private lemma wedge_mul_right_smul (g h₁ h₂ : G) :
    wedge g (h₁ * h₂) = wedge g h₁ * (h₁ • wedge g h₂) := by rw [wedge_mul_right, smul_wedge]

private lemma smul_wedge_mul_wedge_eq (x y a b : G) :
    ((x * y) • wedge a b) * wedge x y = wedge x y * ((y * x) • wedge a b) := by
  refine mul_left_cancel (a := x • wedge a y) (mul_right_cancel (b := y • wedge x b) ?_)
  calc (x • wedge a y) * (((x * y) • wedge a b) * wedge x y) * (y • wedge x b)
      = ((x • wedge a y) * (x • y • wedge a b)) * (wedge x y * (y • wedge x b)) := by
        rw [mul_smul]; group
    _ = (x • wedge a (y * b)) * wedge x (y * b) := by
        rw [← smul_mul', ← wedge_mul_right_smul a y b, ← wedge_mul_right_smul x y b]
    _ = wedge (x * a) y * (y • wedge (x * a) b) := by
        rw [← wedge_mul_left_smul x a (y * b), wedge_mul_right_smul (x * a) y b]
    _ = ((x • wedge a y) * wedge x y) * (((y * x) • wedge a b) * (y • wedge x b)) := by
        rw [wedge_mul_left_smul x a y, wedge_mul_left_smul x a b, smul_mul', smul_smul]
    _ = (x • wedge a y) * (wedge x y * ((y * x) • wedge a b)) * (y • wedge x b) := by group

private lemma peiffer_wedge_wedge (x y u v : G) :
    commutatorHom (wedge x y) • wedge u v = wedge x y * wedge u v * (wedge x y)⁻¹ := by
  have h1 := smul_wedge_mul_wedge_eq x y ((y * x)⁻¹ * u * (y * x)) ((y * x)⁻¹ * v * (y * x))
  have hw : wedge ((y * x)⁻¹ * u * (y * x)) ((y * x)⁻¹ * v * (y * x)) =
      (y * x)⁻¹ • wedge u v := by rw [smul_wedge, inv_inv]
  have hcomm : (x * y) * (y * x)⁻¹ = commutatorHom (wedge x y) := by
    rw [commutatorHom_wedge, commutatorElement_def]; group
  rw [hw, smul_inv_smul, smul_smul, hcomm] at h1; exact eq_mul_inv_of_mul_eq h1

/-- Miller–Brown–Loday theorem: `commutatorHom` is a crossed module under conjugation. -/
instance instIsCrossedModuleCommutatorHom : IsCrossedModule (commutatorHom (G := G)) where
  peiffer t s := DFunLike.congr_fun (DFunLike.congr_fun
    (hom_ext fun x y ↦ MulEquiv.ext fun w ↦ DFunLike.congr_fun
      (hom_ext (G := G) fun u v ↦ peiffer_wedge_wedge x y u v :
        (conjAut (commutatorHom (wedge x y))).toMonoidHom =
          (MulAut.conj (wedge x y)).toMonoidHom) w :
      conjAut.comp (commutatorHom (G := G)) =
        MulAut.conj (G := _root_.NonabelianExteriorSquare G)) t) s

/-- The kernel $\ker(\kappa_G)$ of `commutatorHom` is central in `NonabelianExteriorSquare G`. -/
theorem ker_commutatorHom_le_center :
    (commutatorHom (G := G)).ker ≤ Subgroup.center (_root_.NonabelianExteriorSquare G) :=
  IsCrossedModule.ker_le_center

/-- Canonical isomorphism $\pi_1(\kappa_G) \simeq_* G^{\mathrm{ab}}$ for `commutatorHom`. -/
@[expose] def piOneCommutatorHomMulEquiv :
    IsPrecrossedModule.PiOne (commutatorHom (G := G)) ≃* Group.Abelianization G :=
  QuotientGroup.quotientMulEquivOfEq (range_commutatorHom (G := G))

@[simp, grind =] theorem piOneCommutatorHomMulEquiv_mkPiOne (g : G) :
    piOneCommutatorHomMulEquiv (IsPrecrossedModule.mkPiOne (commutatorHom (G := G)) g) =
      Group.Abelianization.of g := rfl

@[simp, grind =] theorem piOneCommutatorHomMulEquiv_symm_of (g : G) :
    piOneCommutatorHomMulEquiv.symm (Group.Abelianization.of g) =
      IsPrecrossedModule.mkPiOne (commutatorHom (G := G)) g := rfl
end CrossedModule
end NonabelianExteriorSquare

/-! ### 5. Nontrivial Positive and Negative Separation Witnesses -/

section TrivialActionSeparationWitnesses
attribute [local instance] TauCeti.trivialMulDistribMulAction
/-- Under the trivial action on `Equiv.Perm (Fin 3)`, `1` is a precrossed module. -/
theorem isPrecrossedModule_one_perm_fin3 :
    IsPrecrossedModule (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := inferInstance

/-- Under the trivial action on `Equiv.Perm (Fin 3)`, `1` fails Peiffer and is not crossed. -/
theorem not_isCrossedModule_one_perm_fin3 :
    ¬ IsCrossedModule (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := by
  rw [isCrossedModule_one_iff]
  exact fun h ↦ _root_.NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (commutatorElement_eq_one_iff_mul_comm.mpr (h (Equiv.swap 0 1) (Equiv.swap 1 2)))

/-- Strict separation of `IsCrossedModule` from `IsPrecrossedModule` on `Equiv.Perm (Fin 3)`. -/
theorem exists_isPrecrossedModule_and_not_isCrossedModule_perm_fin3 :
    ∃ bdy : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3),
      IsPrecrossedModule bdy ∧ ¬ IsCrossedModule bdy :=
  ⟨1, isPrecrossedModule_one_perm_fin3, not_isCrossedModule_one_perm_fin3⟩

/-- Under the trivial action on `Equiv.Perm (Fin 3)`, `id` is not a precrossed module. -/
theorem not_isPrecrossedModule_id_perm_fin3 :
    ¬ IsPrecrossedModule (MonoidHom.id (Equiv.Perm (Fin 3))) := fun h ↦ by
  have h1 := h.bdy_smul (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  change Equiv.swap 1 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ at h1
  exact _root_.NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (by rw [commutatorElement_def, ← h1, mul_inv_cancel])

/-- Non-tautology witness for `IsPrecrossedModule` on `Equiv.Perm (Fin 3)`. -/
theorem exists_not_isPrecrossedModule_perm_fin3 :
    ∃ bdy : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3), ¬ IsPrecrossedModule bdy :=
  ⟨MonoidHom.id (Equiv.Perm (Fin 3)), not_isPrecrossedModule_id_perm_fin3⟩

/-- Under the trivial action on `Multiplicative ℤ`, `1` is a crossed module. -/
theorem isCrossedModule_one_trivial_multiplicative_int :
    IsCrossedModule (1 : Multiplicative ℤ →* Multiplicative ℤ) := inferInstance

/-- Under the trivial action on `Multiplicative ℤ`, $\pi_1(1)$ is nontrivial. -/
theorem nontrivial_piOne_one_trivial_multiplicative_int :
    Nontrivial (IsPrecrossedModule.PiOne (1 : Multiplicative ℤ →* Multiplicative ℤ)) :=
  (IsPrecrossedModule.piOneOneMulEquiv (T := Multiplicative ℤ)).symm.injective.nontrivial
end TrivialActionSeparationWitnesses

section ConjPermFin3Witnesses
attribute [local instance high] Group.conjMulDistribMulAction
attribute [local instance] Group.isCrossedModule_id
/-- The identity homomorphism on `Equiv.Perm (Fin 3)` is nontrivial. -/
theorem id_perm_fin3_ne_one : MonoidHom.id (Equiv.Perm (Fin 3)) ≠ 1 := fun h ↦
  absurd (congrArg (· 0) (DFunLike.congr_fun h (Equiv.swap (0 : Fin 3) 1))) (by decide)

/-- Under conjugation, `MonoidHom.id (Equiv.Perm (Fin 3))` is a crossed module. -/
theorem isCrossedModule_id_perm_fin3 :
    IsCrossedModule (MonoidHom.id (Equiv.Perm (Fin 3))) := Group.isCrossedModule_id _

/-- Under conjugation on `Equiv.Perm (Fin 3)`, $\pi_2(\mathrm{id}_{S_3}) = \bot$. -/
theorem ker_id_perm_fin3_eq_bot : (MonoidHom.id (Equiv.Perm (Fin 3))).ker = ⊥ := MonoidHom.ker_id

/-- Under conjugation on `Equiv.Perm (Fin 3)`, $\pi_1(\mathrm{id}_{S_3})$ is `Subsingleton`. -/
theorem subsingleton_piOne_id_perm_fin3 :
    Subsingleton (IsPrecrossedModule.PiOne (MonoidHom.id (Equiv.Perm (Fin 3)))) :=
  IsPrecrossedModule.subsingleton_piOne_of_surjective Function.surjective_id
end ConjPermFin3Witnesses

/-- The kernel $\pi_2(1)$ on `Multiplicative ℤ` is nontrivial. -/
theorem nontrivial_ker_one_multiplicative_int :
    Nontrivial (1 : Multiplicative ℤ →* Multiplicative ℤ).ker :=
  (IsPrecrossedModule.kerOneMulEquiv (G := Multiplicative ℤ)).symm.injective.nontrivial

/-- Alternating inversion action of `Multiplicative ℤ` on itself via `Int.negOnePow`. -/
@[expose, instance_reducible]
def Multiplicative.alternatingInvMulDistribMulAction :
    MulDistribMulAction (Multiplicative ℤ) (Multiplicative ℤ) where
  smul m n := Multiplicative.ofAdd ((m.toAdd.negOnePow : ℤ) * n.toAdd)
  one_smul n := by
    change Multiplicative.ofAdd (((1 : Multiplicative ℤ).toAdd.negOnePow : ℤ) * n.toAdd) = n; simp
  mul_smul m₁ m₂ n := Multiplicative.toAdd.injective <| by
    change ((m₁ * m₂).toAdd.negOnePow : ℤ) * n.toAdd =
      (m₁.toAdd.negOnePow : ℤ) * ((m₂.toAdd.negOnePow : ℤ) * n.toAdd)
    rw [toAdd_mul, Int.negOnePow_add, Units.val_mul, mul_assoc]
  smul_one m := by
    change Multiplicative.ofAdd ((m.toAdd.negOnePow : ℤ) * (1 : Multiplicative ℤ).toAdd) = 1; simp
  smul_mul m n₁ n₂ := Multiplicative.toAdd.injective <| by
    change (m.toAdd.negOnePow : ℤ) * (n₁ * n₂).toAdd =
      (m.toAdd.negOnePow : ℤ) * n₁.toAdd + (m.toAdd.negOnePow : ℤ) * n₂.toAdd
    rw [toAdd_mul, mul_add]

section AlternatingCyclicWitnesses
attribute [local instance] Multiplicative.alternatingInvMulDistribMulAction
/-- Local high-priority alternating `SMul` overriding `Mul.toSMul` on `Multiplicative ℤ`. -/
@[expose, instance_reducible]
def Multiplicative.instSMulAlternatingLocal :
    SMul (Multiplicative ℤ) (Multiplicative ℤ) :=
  Multiplicative.alternatingInvMulDistribMulAction.toSMul

attribute [local instance high] Multiplicative.instSMulAlternatingLocal

/-- Explicit formula for `Multiplicative.alternatingInvMulDistribMulAction`. -/
theorem Multiplicative.alternatingInvSMul_def (m n : Multiplicative ℤ) :
    m • n = Multiplicative.ofAdd ((m.toAdd.negOnePow : ℤ) * n.toAdd) := rfl

@[simp] theorem Multiplicative.toAdd_alternatingInvSMul (m n : Multiplicative ℤ) :
    (m • n).toAdd = (m.toAdd.negOnePow : ℤ) * n.toAdd := rfl

/-- The alternating inversion action on `Multiplicative ℤ` is nontrivial on the generator. -/
theorem Multiplicative.alternatingInvSMul_ofAdd_one_ne :
    Multiplicative.ofAdd (1 : ℤ) • Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd (1 : ℤ) :=
  fun h ↦ by have h1 := congrArg Multiplicative.toAdd h; simp at h1

/-- Under `Multiplicative.alternatingInvMulDistribMulAction`, `1` is a crossed module. -/
theorem isCrossedModule_one_alternating_multiplicative_int :
    @IsCrossedModule (Multiplicative ℤ) (Multiplicative ℤ) _ _
      Multiplicative.alternatingInvMulDistribMulAction
      (1 : Multiplicative ℤ →* Multiplicative ℤ) :=
  inferInstance

/-- Under `Multiplicative.alternatingInvMulDistribMulAction`, $\pi_1(1)$ is nontrivial. -/
theorem nontrivial_piOne_one_alternating_multiplicative_int :
    Nontrivial (IsPrecrossedModule.PiOne (1 : Multiplicative ℤ →* Multiplicative ℤ)) :=
  (IsPrecrossedModule.piOneOneMulEquiv (T := Multiplicative ℤ)).symm.injective.nontrivial
end AlternatingCyclicWitnesses

section PositiveCrossedModuleWitnesses
/-- On `Equiv.Perm (Fin 3)`, conjugation by `(0 1)` is a non-identity automorphism. -/
theorem conj_swap_fin3_ne_one : MulAut.conj (Equiv.swap (0 : Fin 3) 1) ≠ 1 := fun h ↦ by
  have h1 : MulAut.conj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) = Equiv.swap 1 2 := by
    rw [h, MulAut.one_apply]
  rw [MulAut.conj_apply] at h1
  exact _root_.NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (by rw [commutatorElement_def, h1, mul_inv_cancel])

/-- Positive witness: `MulAut.conj` on `Equiv.Perm (Fin 3)` is a nontrivial crossed module. -/
theorem exists_nontrivial_isCrossedModule_conj_perm_fin3 :
    ∃ bdy : Equiv.Perm (Fin 3) →* MulAut (Equiv.Perm (Fin 3)), bdy ≠ 1 ∧ IsCrossedModule bdy :=
  ⟨MulAut.conj, fun h ↦ conj_swap_fin3_ne_one (DFunLike.congr_fun h (Equiv.swap 0 1)),
    inferInstance⟩

/-- On `Equiv.Perm (Fin 3)`, `NonabelianExteriorSquare.commutatorHom` is nontrivial. -/
theorem commutatorHom_perm_fin3_ne_one :
    _root_.NonabelianExteriorSquare.commutatorHom (G := Equiv.Perm (Fin 3)) ≠ 1 := fun h ↦ by
  apply _root_.NonabelianExteriorSquare.commutator_swap_fin3_ne_one
  rw [← _root_.NonabelianExteriorSquare.commutatorHom_wedge, h, MonoidHom.one_apply]

/-- Positive witness: `commutatorHom` on `Equiv.Perm (Fin 3)` is a nontrivial crossed module. -/
theorem exists_nontrivial_isCrossedModule_exteriorSquare_perm_fin3 :
    ∃ bdy : _root_.NonabelianExteriorSquare (Equiv.Perm (Fin 3)) →* Equiv.Perm (Fin 3),
      bdy ≠ 1 ∧ IsCrossedModule bdy :=
  ⟨_root_.NonabelianExteriorSquare.commutatorHom, commutatorHom_perm_fin3_ne_one, inferInstance⟩
end PositiveCrossedModuleWitnesses

end PaperLib
