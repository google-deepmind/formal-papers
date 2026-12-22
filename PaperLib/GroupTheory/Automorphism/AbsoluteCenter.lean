module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Automorphism.QuotientCenter

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound

/-!
# The Absolute Center, Autocommutators, Central and IA-Automorphisms, and Complete Groups

This module develops Hegarty's absolute center $L(G)$ and autocommutator subgroup $K(G)$ of a
group $G$, the normal subgroups $\mathrm{Aut}_{\mathrm{C}}(G)$ and $\mathrm{Aut}_{\mathrm{IA}}(G)$
of central and IA-automorphisms inside $\mathrm{Aut}(G)$, complete groups (`Group.IsComplete`),
coordinate projections and pairwise-coprime direct-product splittings of automorphisms, absolute
centers, and arbitrary subgroups of finite indexed products, exact order formulas for the absolute
center of finite cyclic groups, and concrete separation witnesses on $S_3$,
$\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and $\mathbb{Z}$.

## Main declarations

- **Absolute center**: `Subgroup.absoluteCenter`, `Subgroup.absoluteCenter_def`,
  `Subgroup.mem_absoluteCenter_iff`, `Subgroup.instCharacteristicAbsoluteCenter`,
  `Subgroup.instNormalAbsoluteCenter`, `Subgroup.absoluteCenter_le_center`,
  `Subgroup.instCommGroupAbsoluteCenter`, `Subgroup.absoluteCenter_eq_top_iff`,
  `Subgroup.absoluteCenter_eq_bot_of_subsingleton`, `MulEquiv.map_absoluteCenter`,
  `MulEquiv.absoluteCenterCongr`.
- **Autocommutator subgroup**: `Subgroup.autocommutator`, `Subgroup.autocommutator_def`,
  `Subgroup.inv_mul_apply_mem_autocommutator`, `Subgroup.commutator_le_autocommutator`,
  `Subgroup.instCharacteristicAutocommutator`, `Subgroup.instNormalAutocommutator`,
  `MulAut.mapQuotient_autocommutator_eq_one`, `Subgroup.autocommutator_le_iff_mapQuotient_eq_one`,
  `MulEquiv.map_autocommutator`, `MulEquiv.autocommutatorCongr`.
- **Central and IA-automorphisms**: `MulAut.centralAut`, `MulAut.centralAut_def`,
  `MulAut.mem_centralAut_iff`, `MulAut.instNormalCentralAut`,
  `MulAut.centralAut_eq_top_of_commGroup`, `MulEquiv.map_congr_centralAut`,
  `MulEquiv.centralAutCongr`, `MulAut.iaAut`, `MulAut.iaAut_def`, `MulAut.mem_iaAut_iff`,
  `MulAut.innerAut_le_iaAut`, `MulAut.instNormalIaAut`, `MulAut.iaAut_eq_bot_of_commGroup`,
  `MulEquiv.map_congr_iaAut`, `MulEquiv.iaAutCongr`.
- **Complete groups**: `Group.IsComplete`, `Group.isComplete_iff`,
  `Group.isComplete_iff_center_eq_bot_and_innerAut_eq_top`,
  `Group.isComplete_iff_center_eq_bot_and_subsingleton_outAut`, `Group.IsComplete.center_eq_bot`,
  `Group.IsComplete.absoluteCenter_eq_bot`, `Group.IsComplete.innerAut_eq_top`,
  `Group.conjMulEquiv`, `MulEquiv.isComplete_iff`.
- **Coprime product and indexed product splittings**:
  `Subgroup.fst_mem_absoluteCenter_of_mem_prod`, `Subgroup.snd_mem_absoluteCenter_of_mem_prod`,
  `Subgroup.apply_mem_absoluteCenter_of_mem_pi`, `Subgroup.absoluteCenter_prod_of_coprime`,
  `Subgroup.absoluteCenterProdMulEquiv`, `Subgroup.natCard_absoluteCenter_prod_of_coprime`,
  `MulAut.piMulEquivOfCoprime`, `Subgroup.absoluteCenter_pi_of_coprime`,
  `Subgroup.absoluteCenterPiMulEquiv`, `Subgroup.natCard_absoluteCenter_pi_of_coprime`,
  `Subgroup.eq_pi_map_eval_of_coprime`, `Subgroup.piSubgroupMulEquivOfCoprime`.
- **Abelian two-torsion, cyclic absolute centers, and concrete witnesses**:
  `Subgroup.sq_eq_one_of_mem_absoluteCenter_of_commGroup`,
  `Subgroup.absoluteCenter_eq_bot_of_odd_natCard`, `IsCyclic.natCard_absoluteCenter_of_odd`,
  `IsCyclic.natCard_absoluteCenter_of_even`,
  `IsCyclic.nonempty_absoluteCenter_mulEquiv_zmod_two_of_even`,
  `IsCyclic.natCard_absoluteCenter_dvd_gcd_two`, `Group.isComplete_perm_fin_three`,
  `Group.not_isComplete_multiplicative_zmod_three`,
  `Subgroup.absoluteCenter_multiplicative_zmod_three_eq_bot`,
  `Subgroup.absoluteCenter_lt_center_multiplicative_zmod_four`,
  `Subgroup.absoluteCenter_multiplicative_int_eq_bot`.

## References

* Georgiana Fasolă, Marius Tărnăuceanu, *On groups occurring as absolute centers of finite
  groups*, arXiv:2310.12372 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

/-! ### 1. Hegarty's absolute center $L(G)$ -/

namespace Subgroup

/-- Hegarty's absolute center $L(G) = \{g \in G \mid \forall \alpha \in \mathrm{Aut}(G),\,
\alpha(g) = g\}$ of a group `G`. -/
def absoluteCenter (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∀ α : MulAut G, α g = g}
  one_mem' α := map_one α
  mul_mem' hx hy α := by rw [map_mul, hx α, hy α]
  inv_mem' hx α := by rw [map_inv, hx α]

theorem absoluteCenter_def (G : Type*) [Group G] :
    (absoluteCenter G : Set G) = {g : G | ∀ α : MulAut G, α g = g} := rfl

@[simp, grind =] theorem mem_absoluteCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ absoluteCenter G ↔ ∀ α : MulAut G, α g = g := Iff.rfl

/-- `Subgroup.absoluteCenter G` is a characteristic subgroup of `G`. -/
instance instCharacteristicAbsoluteCenter (G : Type*) [Group G] :
    (absoluteCenter G).Characteristic := by
  refine characteristic_iff_comap_eq.mpr fun φ ↦ ?_
  ext g; simp only [mem_comap, MulEquiv.coe_toMonoidHom, mem_absoluteCenter_iff]
  refine ⟨fun h α ↦ ?_, fun h α ↦ by rw [h φ, h α]⟩
  have hφ : g = φ g := by simpa using h φ⁻¹
  exact (congrArg α hφ).trans ((h α).trans hφ.symm)

/-- `Subgroup.absoluteCenter G` is a normal subgroup of `G`. -/
instance instNormalAbsoluteCenter (G : Type*) [Group G] : (absoluteCenter G).Normal := inferInstance

/-- The absolute center `Subgroup.absoluteCenter G` is contained in `Subgroup.center G`. -/
theorem absoluteCenter_le_center (G : Type*) [Group G] : absoluteCenter G ≤ center G :=
  fun _ hg ↦ mem_center_iff.mpr fun x ↦
    mul_inv_eq_iff_eq_mul.mp (mem_absoluteCenter_iff.mp hg (MulAut.conj x))

/-- Since `Subgroup.absoluteCenter G ≤ Subgroup.center G`, the absolute center is commutative. -/
instance instCommGroupAbsoluteCenter (G : Type*) [Group G] : CommGroup (absoluteCenter G) :=
  { (absoluteCenter G).toGroup with
    mul_comm := fun a b ↦ Subtype.ext (mem_center_iff.mp
        (absoluteCenter_le_center G b.property) a.val) }

/-- The absolute center of `G` equals `⊤` if and only if `MulAut G` is a subsingleton. -/
theorem absoluteCenter_eq_top_iff (G : Type*) [Group G] :
    absoluteCenter G = ⊤ ↔ Subsingleton (MulAut G) := by
  rw [eq_top_iff']
  refine ⟨fun h ↦ ⟨fun α β ↦ MulEquiv.ext fun g ↦ ?_⟩, fun _ g ↦ mem_absoluteCenter_iff.mpr ?_⟩
  · rw [mem_absoluteCenter_iff.mp (h g) α, mem_absoluteCenter_iff.mp (h g) β]
  · intro α; rw [Subsingleton.elim α 1, MulAut.one_apply]

/-- The absolute center of any subsingleton group is trivial. -/
theorem absoluteCenter_eq_bot_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    absoluteCenter G = ⊥ := Subsingleton.elim _ _

end Subgroup

namespace MulEquiv
section AbsoluteCenterCongr
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Any group isomorphism `e : G ≃* H` maps `Subgroup.absoluteCenter G` onto
`Subgroup.absoluteCenter H`. -/
theorem map_absoluteCenter (e : G ≃* H) :
    (Subgroup.absoluteCenter G).map e.toMonoidHom = Subgroup.absoluteCenter H := by
  ext y; rw [Subgroup.mem_map]; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩; refine Subgroup.mem_absoluteCenter_iff.mpr fun β ↦ ?_
    have h := Subgroup.mem_absoluteCenter_iff.mp hx (e.trans (β.trans e.symm))
    exact e.symm.injective (by simpa using h)
  · refine Subgroup.mem_absoluteCenter_iff.mpr fun α ↦ ?_
    have h := Subgroup.mem_absoluteCenter_iff.mp hy (e.symm.trans (α.trans e))
    exact e.injective (by simpa using h)

/-- Group isomorphism `Subgroup.absoluteCenter G ≃* Subgroup.absoluteCenter H` induced by `e`. -/
def absoluteCenterCongr (e : G ≃* H) : Subgroup.absoluteCenter G ≃* Subgroup.absoluteCenter H :=
  (e.subgroupMap (Subgroup.absoluteCenter G)).trans (MulEquiv.subgroupCongr e.map_absoluteCenter)

theorem absoluteCenterCongr_def (e : G ≃* H) :
    e.absoluteCenterCongr = (e.subgroupMap (Subgroup.absoluteCenter G)).trans
      (MulEquiv.subgroupCongr e.map_absoluteCenter) := rfl

@[simp, grind =] theorem coe_absoluteCenterCongr_apply (e : G ≃* H)
    (x : Subgroup.absoluteCenter G) : (e.absoluteCenterCongr x : H) = e x := rfl

@[simp, grind =] theorem coe_absoluteCenterCongr_symm_apply (e : G ≃* H)
    (y : Subgroup.absoluteCenter H) : (e.absoluteCenterCongr.symm y : G) = e.symm y := by
  apply e.injective; rw [← coe_absoluteCenterCongr_apply, apply_symm_apply, apply_symm_apply]

variable (G) in
@[simp] theorem absoluteCenterCongr_refl :
    (MulEquiv.refl G).absoluteCenterCongr = MulEquiv.refl (Subgroup.absoluteCenter G) := by
  ext x; rfl

/-- Symmetry of `MulEquiv.absoluteCenterCongr`. -/
theorem absoluteCenterCongr_symm (e : G ≃* H) :
    e.absoluteCenterCongr.symm = e.symm.absoluteCenterCongr := by ext y; simp

@[simp] theorem absoluteCenterCongr_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    e₁.absoluteCenterCongr.trans e₂.absoluteCenterCongr = (e₁.trans e₂).absoluteCenterCongr := by
  ext x; rfl

end AbsoluteCenterCongr
end MulEquiv

/-! ### 2. Hegarty's autocommutator subgroup $K(G)$ -/

namespace Subgroup

/-- Hegarty's autocommutator subgroup $K(G) = \langle g^{-1}\alpha(g) \mid g \in G,\,
\alpha \in \mathrm{Aut}(G)\rangle$. -/
def autocommutator (G : Type*) [Group G] : Subgroup G :=
  closure {x : G | ∃ (g : G) (α : MulAut G), g⁻¹ * α g = x}

theorem autocommutator_def (G : Type*) [Group G] :
    autocommutator G = closure {x : G | ∃ (g : G) (α : MulAut G), g⁻¹ * α g = x} := rfl

/-- Every autocommutator `g⁻¹ * α g` belongs to `Subgroup.autocommutator G`. -/
theorem inv_mul_apply_mem_autocommutator {G : Type*} [Group G] (g : G) (α : MulAut G) :
    g⁻¹ * α g ∈ autocommutator G := subset_closure ⟨g, α, rfl⟩

/-- The commutator subgroup `_root_.commutator G` is contained in `Subgroup.autocommutator G`. -/
theorem commutator_le_autocommutator (G : Type*) [Group G] :
    _root_.commutator G ≤ autocommutator G := by
  rw [_root_.commutator_def, commutator_le]; rintro x - y -
  simpa [commutatorElement_def, MulAut.conj_apply, mul_assoc] using
    inv_mul_apply_mem_autocommutator x⁻¹ (MulAut.conj y)

/-- `Subgroup.autocommutator G` is a characteristic subgroup of `G`. -/
instance instCharacteristicAutocommutator (G : Type*) [Group G] :
    (autocommutator G).Characteristic := by
  refine characteristic_iff_le_comap.mpr fun φ ↦ ?_
  rw [autocommutator_def, closure_le]; rintro _ ⟨g, α, rfl⟩
  rw [SetLike.mem_coe, mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
    show φ (α g) = (φ * α * φ⁻¹) (φ g) by simp]
  exact inv_mul_apply_mem_autocommutator (φ g) (φ * α * φ⁻¹)

/-- `Subgroup.autocommutator G` is a normal subgroup of `G`. -/
instance instNormalAutocommutator (G : Type*) [Group G] : (autocommutator G).Normal := inferInstance

/-- Universal property of `Subgroup.autocommutator G`: for any characteristic subgroup `N ≤ G`,
`Subgroup.autocommutator G ≤ N` holds iff every automorphism of `G` acts trivially on `G ⧸ N`. -/
theorem autocommutator_le_iff_mapQuotient_eq_one {G : Type*} [Group G]
    (N : Subgroup G) [N.Characteristic] :
    autocommutator G ≤ N ↔ ∀ α : MulAut G, MulAut.mapQuotient N α = 1 := by
  rw [autocommutator_def, closure_le]; refine ⟨fun h α ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← MonoidHom.mem_ker, MulAut.mem_ker_mapQuotient_iff_inv_mul_mem]
    exact fun g ↦ h ⟨g, α, rfl⟩
  · rcases hx with ⟨g, α, rfl⟩
    exact (MulAut.mem_ker_mapQuotient_iff_inv_mul_mem N α).mp (MonoidHom.mem_ker.mpr (h α)) g

end Subgroup

namespace MulAut
/-- Every automorphism of `G` acts trivially on `G ⧸ Subgroup.autocommutator G`. -/
@[simp, grind =] theorem mapQuotient_autocommutator_eq_one {G : Type*} [Group G] (α : MulAut G) :
    mapQuotient (Subgroup.autocommutator G) α = 1 :=
  (Subgroup.autocommutator_le_iff_mapQuotient_eq_one (Subgroup.autocommutator G)).mp le_rfl α
end MulAut

namespace MulEquiv
section AutocommutatorCongr
variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma map_autocommutator_le (e : G ≃* H) :
    (Subgroup.autocommutator G).map e.toMonoidHom ≤ Subgroup.autocommutator H := by
  rw [Subgroup.map_le_iff_le_comap, Subgroup.autocommutator_def, Subgroup.closure_le]
  rintro _ ⟨g, α, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, coe_toMonoidHom, map_mul, map_inv,
    show e (α g) = (e.symm.trans (α.trans e)) (e g) by simp]
  exact Subgroup.inv_mul_apply_mem_autocommutator (e g) (e.symm.trans (α.trans e))

/-- Any group isomorphism `e : G ≃* H` maps `Subgroup.autocommutator G` onto
`Subgroup.autocommutator H`. -/
theorem map_autocommutator (e : G ≃* H) :
    (Subgroup.autocommutator G).map e.toMonoidHom = Subgroup.autocommutator H := by
  refine le_antisymm e.map_autocommutator_le ?_
  calc Subgroup.autocommutator H
      = ((Subgroup.autocommutator H).map e.symm.toMonoidHom).map e.toMonoidHom := by
        rw [Subgroup.map_map]; ext y; simp
    _ ≤ (Subgroup.autocommutator G).map e.toMonoidHom :=
        Subgroup.map_mono e.symm.map_autocommutator_le

/-- Group isomorphism `Subgroup.autocommutator G ≃* Subgroup.autocommutator H` induced by `e`. -/
def autocommutatorCongr (e : G ≃* H) : Subgroup.autocommutator G ≃* Subgroup.autocommutator H :=
  (e.subgroupMap (Subgroup.autocommutator G)).trans (MulEquiv.subgroupCongr e.map_autocommutator)

theorem autocommutatorCongr_def (e : G ≃* H) :
    e.autocommutatorCongr = (e.subgroupMap (Subgroup.autocommutator G)).trans
      (MulEquiv.subgroupCongr e.map_autocommutator) := rfl

@[simp, grind =] theorem coe_autocommutatorCongr_apply (e : G ≃* H)
    (x : Subgroup.autocommutator G) : (e.autocommutatorCongr x : H) = e x := rfl

@[simp, grind =] theorem coe_autocommutatorCongr_symm_apply (e : G ≃* H)
    (y : Subgroup.autocommutator H) : (e.autocommutatorCongr.symm y : G) = e.symm y := by
  apply e.injective; rw [← coe_autocommutatorCongr_apply, apply_symm_apply, apply_symm_apply]

variable (G) in
@[simp] theorem autocommutatorCongr_refl :
    (MulEquiv.refl G).autocommutatorCongr = MulEquiv.refl (Subgroup.autocommutator G) := by
  ext x; rfl

/-- Symmetry of `MulEquiv.autocommutatorCongr`. -/
theorem autocommutatorCongr_symm (e : G ≃* H) :
    e.autocommutatorCongr.symm = e.symm.autocommutatorCongr := by ext y; simp

@[simp] theorem autocommutatorCongr_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    e₁.autocommutatorCongr.trans e₂.autocommutatorCongr = (e₁.trans e₂).autocommutatorCongr := by
  ext x; rfl

end AutocommutatorCongr
end MulEquiv

/-! ### 3. Central automorphisms and IA-automorphisms -/

namespace MulAut

/-- The central automorphism subgroup $\mathrm{Aut}_{\mathrm{C}}(G) =
\ker(\mathrm{Aut}(G) \to \mathrm{Aut}(G / Z(G)))$. -/
def centralAut (G : Type*) [Group G] : Subgroup (MulAut G) := (quotientCenter (G := G)).ker

theorem centralAut_def (G : Type*) [Group G] : centralAut G = (quotientCenter (G := G)).ker := rfl

@[simp, grind =] theorem mem_centralAut_iff {G : Type*} [Group G] {α : MulAut G} :
    α ∈ centralAut G ↔ ∀ g : G, g⁻¹ * α g ∈ Subgroup.center G := mem_ker_quotientCenter_iff α

/-- `MulAut.centralAut G` is a normal subgroup of `MulAut G`. -/
instance instNormalCentralAut (G : Type*) [Group G] : (centralAut G).Normal :=
  (quotientCenter (G := G)).normal_ker

/-- On a commutative group `A`, every automorphism is central (`MulAut.centralAut A = ⊤`). -/
@[simp] theorem centralAut_eq_top_of_commGroup (A : Type*) [CommGroup A] : centralAut A = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_centralAut_iff.mpr fun _ ↦
    CommGroup.center_eq_top (G := A) ▸ Subgroup.mem_top _

/-- The IA-automorphism subgroup $\mathrm{Aut}_{\mathrm{IA}}(G) =
\ker(\mathrm{Aut}(G) \to \mathrm{Aut}(G^{\mathrm{ab}}))$. -/
def iaAut (G : Type*) [Group G] : Subgroup (MulAut G) := (abelianizationHom G).ker

theorem iaAut_def (G : Type*) [Group G] : iaAut G = (abelianizationHom G).ker := rfl

@[simp, grind =] theorem mem_iaAut_iff {G : Type*} [Group G] {α : MulAut G} :
    α ∈ iaAut G ↔ ∀ g : G, g⁻¹ * α g ∈ commutator G := by
  rw [iaAut_def, MonoidHom.mem_ker, abelianizationHom_apply, MulEquiv.ext_iff]
  refine ⟨fun h g ↦ ?_, fun h x ↦ ?_⟩
  · have hg := h (Group.Abelianization.of g); rw [Group.abelianizationCongr_of,
    MulAut.one_apply] at hg
    have h1 : Group.Abelianization.of (g⁻¹ * α g) = 1 := by
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    rwa [← MonoidHom.mem_ker, Group.Abelianization.ker_of] at h1
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change α.abelianizationCongr (Group.Abelianization.of g) = Group.Abelianization.of g
    rw [Group.abelianizationCongr_of]
    have hker : g⁻¹ * α g ∈ (Group.Abelianization.of (G := G)).ker := by
      rw [Group.Abelianization.ker_of]; exact h g
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker; exact hker.symm

/-- Every inner automorphism of `G` is an IA-automorphism (`MulAut.innerAut G ≤ MulAut.iaAut G`). -/
theorem innerAut_le_iaAut (G : Type*) [Group G] : innerAut G ≤ iaAut G :=
  OutAut.innerAut_le_ker_abelianizationHom G

/-- `MulAut.iaAut G` is a normal subgroup of `MulAut G`. -/
instance instNormalIaAut (G : Type*) [Group G] : (iaAut G).Normal :=
  (abelianizationHom G).normal_ker

/-- On a commutative group `A`, the only IA-automorphism is the identity (`MulAut.iaAut A = ⊥`). -/
@[simp] theorem iaAut_eq_bot_of_commGroup (A : Type*) [CommGroup A] : iaAut A = ⊥ := by
  rw [eq_bot_iff]; intro α hα; rw [Subgroup.mem_bot]
  rw [iaAut_def, MonoidHom.mem_ker, abelianizationHom_apply] at hα
  ext g; apply (Group.Abelianization.equivOfComm (H := A)).injective
  change Group.Abelianization.of (α g) = Group.Abelianization.of g
  rw [← Group.abelianizationCongr_of, hα, MulAut.one_apply]

end MulAut

namespace MulEquiv
section CentralAndIaCongr
variable {G H : Type*} [Group G] [Group H]

/-- Transporting `MulAut.centralAut G` along `MulAut.congr e` yields `MulAut.centralAut H`. -/
theorem map_congr_centralAut (e : G ≃* H) :
    (MulAut.centralAut G).map (MulAut.congr e).toMonoidHom = MulAut.centralAut H := by
  ext β; rw [Subgroup.mem_map]
  refine ⟨?_, fun hβ ↦ ⟨MulAut.congr e.symm β, ?_, by ext y; simp [MulAut.congr_apply]⟩⟩
  · rintro ⟨α, hα, rfl⟩; refine MulAut.mem_centralAut_iff.mpr fun y ↦ ?_
    have himg : e ((e.symm y)⁻¹ * α (e.symm y)) ∈ Subgroup.center H := by
      rw [← Subgroup.map_center_eq e]; exact ⟨_, MulAut.mem_centralAut_iff.mp hα (e.symm y), rfl⟩
    simpa [MulAut.congr_apply, map_mul, map_inv] using himg
  · refine MulAut.mem_centralAut_iff.mpr fun x ↦ ?_
    have himg : e.symm ((e x)⁻¹ * β (e x)) ∈ Subgroup.center G := by
      rw [← Subgroup.map_center_eq e.symm]; exact ⟨_, MulAut.mem_centralAut_iff.mp hβ (e x), rfl⟩
    simpa [MulAut.congr_apply, map_mul, map_inv] using himg

/-- Group isomorphism `MulAut.centralAut G ≃* MulAut.centralAut H` induced by `e : G ≃* H`. -/
def centralAutCongr (e : G ≃* H) : MulAut.centralAut G ≃* MulAut.centralAut H :=
  ((MulAut.congr e).subgroupMap (MulAut.centralAut G)).trans
    (MulEquiv.subgroupCongr e.map_congr_centralAut)

theorem centralAutCongr_def (e : G ≃* H) :
    e.centralAutCongr = ((MulAut.congr e).subgroupMap (MulAut.centralAut G)).trans
      (MulEquiv.subgroupCongr e.map_congr_centralAut) := rfl

@[simp, grind =] theorem coe_centralAutCongr_apply (e : G ≃* H) (α : MulAut.centralAut G) :
    (e.centralAutCongr α : MulAut H) = MulAut.congr e α := rfl

@[simp, grind =] theorem coe_centralAutCongr_symm_apply (e : G ≃* H) (β : MulAut.centralAut H) :
    (e.centralAutCongr.symm β : MulAut G) = MulAut.congr e.symm β := by
  apply (MulAut.congr e).injective; rw [← coe_centralAutCongr_apply, apply_symm_apply]
  ext y; simp [MulAut.congr_apply]

private lemma map_commutator_equiv (e : G ≃* H) :
    (_root_.commutator G).map e.toMonoidHom = _root_.commutator H := by
  simp [_root_.commutator, Subgroup.map_commutator]

/-- Transporting `MulAut.iaAut G` along `MulAut.congr e` yields `MulAut.iaAut H`. -/
theorem map_congr_iaAut (e : G ≃* H) :
    (MulAut.iaAut G).map (MulAut.congr e).toMonoidHom = MulAut.iaAut H := by
  ext β; rw [Subgroup.mem_map]
  refine ⟨?_, fun hβ ↦ ⟨MulAut.congr e.symm β, ?_, by ext y; simp [MulAut.congr_apply]⟩⟩
  · rintro ⟨α, hα, rfl⟩; refine MulAut.mem_iaAut_iff.mpr fun y ↦ ?_
    have himg : e ((e.symm y)⁻¹ * α (e.symm y)) ∈ _root_.commutator H := by
      rw [← map_commutator_equiv e]; exact ⟨_, MulAut.mem_iaAut_iff.mp hα (e.symm y), rfl⟩
    simpa [MulAut.congr_apply, map_mul, map_inv] using himg
  · refine MulAut.mem_iaAut_iff.mpr fun x ↦ ?_
    have himg : e.symm ((e x)⁻¹ * β (e x)) ∈ _root_.commutator G := by
      rw [← map_commutator_equiv e.symm]; exact ⟨_, MulAut.mem_iaAut_iff.mp hβ (e x), rfl⟩
    simpa [MulAut.congr_apply, map_mul, map_inv] using himg

/-- Group isomorphism `MulAut.iaAut G ≃* MulAut.iaAut H` induced by `e : G ≃* H`. -/
def iaAutCongr (e : G ≃* H) : MulAut.iaAut G ≃* MulAut.iaAut H :=
  ((MulAut.congr e).subgroupMap (MulAut.iaAut G)).trans
    (MulEquiv.subgroupCongr e.map_congr_iaAut)

theorem iaAutCongr_def (e : G ≃* H) :
    e.iaAutCongr = ((MulAut.congr e).subgroupMap (MulAut.iaAut G)).trans
      (MulEquiv.subgroupCongr e.map_congr_iaAut) := rfl

@[simp, grind =] theorem coe_iaAutCongr_apply (e : G ≃* H) (α : MulAut.iaAut G) :
    (e.iaAutCongr α : MulAut H) = MulAut.congr e α := rfl

@[simp, grind =] theorem coe_iaAutCongr_symm_apply (e : G ≃* H) (β : MulAut.iaAut H) :
    (e.iaAutCongr.symm β : MulAut G) = MulAut.congr e.symm β := by
  apply (MulAut.congr e).injective; rw [← coe_iaAutCongr_apply, apply_symm_apply]
  ext y; simp [MulAut.congr_apply]

end CentralAndIaCongr
end MulEquiv

/-! ### 4. Complete groups (`Group.IsComplete`) -/

namespace Group

/-- A group `G` is *complete* if inner conjugation `MulAut.conj : G →* MulAut G` is bijective. -/
protected class IsComplete (G : Type*) [Group G] : Prop where
  /-- Inner conjugation `MulAut.conj : G →* MulAut G` is bijective. -/
  bijective_conj : Function.Bijective (MulAut.conj (G := G))

@[simp, grind =] theorem isComplete_iff (G : Type*) [Group G] :
    Group.IsComplete G ↔ Function.Bijective (MulAut.conj (G := G)) :=
  ⟨fun h ↦ h.bijective_conj, fun h ↦ ⟨h⟩⟩

/-- A group `G` is complete iff `Subgroup.center G = ⊥` and `MulAut.innerAut G = ⊤`. -/
theorem isComplete_iff_center_eq_bot_and_innerAut_eq_top (G : Type*) [Group G] :
    Group.IsComplete G ↔ Subgroup.center G = ⊥ ∧ MulAut.innerAut G = ⊤ := by
  rw [isComplete_iff, Function.Bijective, ← MonoidHom.ker_eq_bot_iff, MulAut.ker_conj_eq_center,
    ← MonoidHom.range_eq_top, ← MulAut.innerAut_def]

/-- A group `G` is complete iff `Subgroup.center G = ⊥` and `Subsingleton (MulAut.OutAut G)`. -/
theorem isComplete_iff_center_eq_bot_and_subsingleton_outAut (G : Type*) [Group G] :
    Group.IsComplete G ↔ Subgroup.center G = ⊥ ∧ Subsingleton (MulAut.OutAut G) := by
  rw [isComplete_iff_center_eq_bot_and_innerAut_eq_top, QuotientGroup.subsingleton_iff]

/-- Every complete group has trivial center. -/
theorem IsComplete.center_eq_bot {G : Type*} [Group G] [h : Group.IsComplete G] :
    Subgroup.center G = ⊥ := ((isComplete_iff_center_eq_bot_and_innerAut_eq_top G).mp h).1

/-- Every complete group has trivial absolute center. -/
theorem IsComplete.absoluteCenter_eq_bot {G : Type*} [Group G] [Group.IsComplete G] :
    Subgroup.absoluteCenter G = ⊥ :=
  eq_bot_iff.mpr ((Subgroup.absoluteCenter_le_center G).trans IsComplete.center_eq_bot.le)

/-- In a complete group, every automorphism is inner (`MulAut.innerAut G = ⊤`). -/
theorem IsComplete.innerAut_eq_top {G : Type*} [Group G] [h : Group.IsComplete G] :
    MulAut.innerAut G = ⊤ := ((isComplete_iff_center_eq_bot_and_innerAut_eq_top G).mp h).2

/-- Canonical group isomorphism `G ≃* MulAut G` given by `MulAut.conj` on a complete group `G`. -/
noncomputable def conjMulEquiv (G : Type*) [Group G] [h : Group.IsComplete G] : G ≃* MulAut G :=
  MulEquiv.ofBijective (MulAut.conj (G := G)) h.bijective_conj

theorem conjMulEquiv_def (G : Type*) [Group G] [h : Group.IsComplete G] :
    conjMulEquiv G = MulEquiv.ofBijective (MulAut.conj (G := G)) h.bijective_conj := rfl

@[simp, grind =] theorem conjMulEquiv_apply {G : Type*} [Group G] [Group.IsComplete G] (g : G) :
    conjMulEquiv G g = MulAut.conj g := rfl

end Group

namespace MulEquiv
private lemma isComplete_of {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Group.IsComplete G) : Group.IsComplete H := by
  rw [Group.isComplete_iff_center_eq_bot_and_innerAut_eq_top] at hG ⊢
  refine ⟨by rw [← Subgroup.map_center_eq e, hG.1, Subgroup.map_bot], ?_⟩
  rw [← MulAut.OutAut.map_congr_innerAut e, hG.2]
  exact Subgroup.map_top_of_surjective _ (MulAut.congr e).surjective

/-- Completeness of groups is preserved and reflected by group isomorphisms. -/
theorem isComplete_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsComplete G ↔ Group.IsComplete H := ⟨e.isComplete_of, e.symm.isComplete_of⟩
end MulEquiv

/-! ### 5. Coordinate projections, coprime product splittings, and subgroup decomposition -/

section CoprimePiHelpers

private lemma list_prod_eq_single_of_mem {M : Type*} [Monoid M] {α : Type*}
    {l : List α} (hnodup : l.Nodup) {a : α} (ha : a ∈ l) (f : α → M)
    (h1 : ∀ b ∈ l, b ≠ a → f b = 1) : (l.map f).prod = f a := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup; rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · have htail : (tl.map f).prod = 1 := List.prod_eq_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact h1 b (List.mem_cons_of_mem a hb) (fun hba ↦ hnodup.1 (hba ▸ hb))
      rw [htail, mul_one]
    · rw [h1 hd List.mem_cons_self (fun h ↦ hnodup.1 (h ▸ htl)), one_mul]
      exact ih hnodup.2 htl fun b hb hba ↦ h1 b (List.mem_cons_of_mem hd hb) hba

private lemma pi_eq_list_prod_mulSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, Group (H i)] (x : ∀ i, H i) :
    ((Finset.univ : Finset ι).toList.map fun i ↦ Pi.mulSingle i (x i)).prod = x := by
  ext j
  have h1 := map_list_prod (Pi.evalMonoidHom H j)
    ((Finset.univ : Finset ι).toList.map fun i ↦ Pi.mulSingle i (x i))
  rw [List.map_map] at h1
  exact h1.trans ((list_prod_eq_single_of_mem (Finset.nodup_toList _)
    (Finset.mem_toList.mpr (Finset.mem_univ j)) _ fun i _ hij ↦
      Pi.mulSingle_eq_of_ne hij.symm (x i)).trans (Pi.mulSingle_eq_same j (x j)))

private lemma mulAut_pi_mulSingle_eq_one_of_ne {ι : Type*} [DecidableEq ι]
    {H : ι → Type*} [∀ i, Group (H i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (e : MulAut (∀ i, H i)) {i j : ι} (hij : i ≠ j) (y : H i) :
    e (Pi.mulSingle i y) j = 1 := by
  have hdvd_i : orderOf (e (Pi.mulSingle i y) j) ∣ Nat.card (H i) := by
    have h1 : orderOf (e (Pi.mulSingle i y) j) ∣ orderOf (e (Pi.mulSingle i y)) :=
      orderOf_dvd_of_pow_eq_one (by rw [← Pi.pow_apply, pow_orderOf_eq_one, Pi.one_apply])
    have h2 : orderOf (e (Pi.mulSingle i y)) ∣ orderOf (Pi.mulSingle i y) :=
      orderOf_map_dvd e.toMonoidHom _
    have h3 : orderOf (Pi.mulSingle i y) ∣ orderOf y :=
      orderOf_dvd_of_pow_eq_one (by rw [← Pi.mulSingle_pow, pow_orderOf_eq_one, Pi.mulSingle_one])
    exact h1.trans (h2.trans (h3.trans (orderOf_dvd_natCard y)))
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (hcop hij) hdvd_i (orderOf_dvd_natCard _))

private lemma mulAut_pi_mulSingle_eq {ι : Type*} [DecidableEq ι]
    {H : ι → Type*} [∀ i, Group (H i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (e : MulAut (∀ i, H i)) (i : ι) (y : H i) :
    e (Pi.mulSingle i y) = Pi.mulSingle i (e (Pi.mulSingle i y) i) := by
  ext j; by_cases hij : j = i
  · subst hij; simp
  · rw [mulAut_pi_mulSingle_eq_one_of_ne hcop e (Ne.symm hij), Pi.mulSingle_eq_of_ne hij]

private lemma mulAut_pi_apply_eq_mulSingle {ι : Type*} [Finite ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, Group (H i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (e : MulAut (∀ i, H i)) (x : ∀ i, H i) (j : ι) :
    e x j = e (Pi.mulSingle j (x j)) j := by
  let _ := Fintype.ofFinite ι
  conv_lhs => rw [← pi_eq_list_prod_mulSingle x]
  have h1 := map_list_prod ((Pi.evalMonoidHom H j).comp e.toMonoidHom)
    ((Finset.univ : Finset ι).toList.map fun i ↦ Pi.mulSingle i (x i))
  rw [List.map_map] at h1
  exact h1.trans (list_prod_eq_single_of_mem (Finset.nodup_toList _)
    (Finset.mem_toList.mpr (Finset.mem_univ j)) _
    (fun i _ hij ↦ mulAut_pi_mulSingle_eq_one_of_ne hcop e hij (x i)))

end CoprimePiHelpers

namespace MulAut
section CoprimePi
variable {ι : Type*} [Finite ι] {H : ι → Type*} [∀ i, Group (H i)]

/-- **Pairwise-coprime indexed direct-product splitting of automorphism groups**: if `ι` is finite
and the groups `H i` have pairwise coprime natural cardinalities, then
`MulAut (∀ i, H i) ≃* ∀ i, MulAut (H i)` coordinatewise. -/
noncomputable def piMulEquivOfCoprime
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j))) :
    MulAut (∀ i, H i) ≃* ∀ i, MulAut (H i) := by
  classical
  exact
    { toFun := fun e i ↦
        { toFun := fun y ↦ e (Pi.mulSingle i y) i
          invFun := fun y ↦ e.symm (Pi.mulSingle i y) i
          left_inv := fun y ↦ by
            simpa using (congrFun (congrArg e.symm (mulAut_pi_mulSingle_eq hcop e i y)) i).symm
          right_inv := fun y ↦ by
            simpa using (congrFun (congrArg e (mulAut_pi_mulSingle_eq hcop e.symm i y)) i).symm
          map_mul' := fun y₁ y₂ ↦ by rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply] }
      invFun := MulEquiv.piCongrRight
      left_inv := fun e ↦ by ext x j; exact (mulAut_pi_apply_eq_mulSingle hcop e x j).symm
      right_inv := fun f ↦ by ext i y; simp
      map_mul' := fun e₁ e₂ ↦ by
        ext i y; exact mulAut_pi_apply_eq_mulSingle hcop e₁ (e₂ (Pi.mulSingle i y)) i }

@[simp, grind =] theorem piMulEquivOfCoprime_symm_apply
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (f : ∀ i, MulAut (H i)) (x : ∀ i, H i) (i : ι) :
    (piMulEquivOfCoprime hcop).symm f x i = f i (x i) := rfl

/-- Coordinate evaluation of `MulAut.piMulEquivOfCoprime` on `(x i)` without `DecidableEq ι`. -/
theorem piMulEquivOfCoprime_apply_apply
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (e : MulAut (∀ i, H i)) (x : ∀ i, H i) (i : ι) :
    piMulEquivOfCoprime hcop e i (x i) = e x i := by
  have h := congrFun (DFunLike.congr_fun ((piMulEquivOfCoprime hcop).symm_apply_apply e) x) i
  rwa [piMulEquivOfCoprime_symm_apply] at h

@[simp, grind =] theorem piMulEquivOfCoprime_apply [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (e : MulAut (∀ i, H i)) (i : ι) (y : H i) :
    piMulEquivOfCoprime hcop e i y = e (Pi.mulSingle i y) i := by
  simpa using piMulEquivOfCoprime_apply_apply hcop e (Pi.mulSingle i y) i

end CoprimePi
end MulAut

namespace Subgroup
section ProdProjectionsAndCoprime
variable {G H : Type*} [Group G] [Group H]

/-- Unconditional first-coordinate projection of `Subgroup.absoluteCenter (G × H)`. -/
theorem fst_mem_absoluteCenter_of_mem_prod {p : G × H} (hp : p ∈ absoluteCenter (G × H)) :
    p.1 ∈ absoluteCenter G :=
  mem_absoluteCenter_iff.mpr fun α ↦
    congrArg Prod.fst (mem_absoluteCenter_iff.mp hp (α.prodCongr (MulEquiv.refl H)))

/-- Unconditional second-coordinate projection of `Subgroup.absoluteCenter (G × H)`. -/
theorem snd_mem_absoluteCenter_of_mem_prod {p : G × H} (hp : p ∈ absoluteCenter (G × H)) :
    p.2 ∈ absoluteCenter H :=
  mem_absoluteCenter_iff.mpr fun β ↦
    congrArg Prod.snd (mem_absoluteCenter_iff.mp hp ((MulEquiv.refl G).prodCongr β))

/-- **Coprime binary direct-product splitting of absolute centers**: when `Nat.card G` and
`Nat.card H` are coprime, `Subgroup.absoluteCenter (G × H)` splits as `(absoluteCenter G).prod
(absoluteCenter H)`. -/
theorem absoluteCenter_prod_of_coprime (h : Nat.Coprime (Nat.card G) (Nat.card H)) :
    absoluteCenter (G × H) = (absoluteCenter G).prod (absoluteCenter H) := by
  ext p; rw [mem_prod]
  refine ⟨fun hp ↦ ⟨fst_mem_absoluteCenter_of_mem_prod hp,
    snd_mem_absoluteCenter_of_mem_prod hp⟩, ?_⟩
  rintro ⟨hp1, hp2⟩; refine mem_absoluteCenter_iff.mpr fun e ↦ ?_
  conv_lhs => rw [← (MulAut.prodMulEquivOfCoprime h).symm_apply_apply e]
  rw [MulAut.prodMulEquivOfCoprime_symm_apply]
  exact Prod.ext (mem_absoluteCenter_iff.mp hp1 _) (mem_absoluteCenter_iff.mp hp2 _)

/-- Canonical group isomorphism `Subgroup.absoluteCenter (G × H) ≃*
Subgroup.absoluteCenter G × Subgroup.absoluteCenter H` under coprime group cardinalities. -/
def absoluteCenterProdMulEquiv (h : Nat.Coprime (Nat.card G) (Nat.card H)) :
    absoluteCenter (G × H) ≃* absoluteCenter G × absoluteCenter H where
  toFun p := (⟨p.val.1, fst_mem_absoluteCenter_of_mem_prod p.property⟩,
    ⟨p.val.2, snd_mem_absoluteCenter_of_mem_prod p.property⟩)
  invFun q := ⟨(q.1.val, q.2.val), by rw [absoluteCenter_prod_of_coprime h]; exact ⟨q.1.property,
      q.2.property⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_mul' _ _ := rfl

@[simp, grind =] theorem absoluteCenterProdMulEquiv_apply
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (p : absoluteCenter (G × H)) :
    absoluteCenterProdMulEquiv h p =
      (⟨p.val.1, fst_mem_absoluteCenter_of_mem_prod p.property⟩,
        ⟨p.val.2, snd_mem_absoluteCenter_of_mem_prod p.property⟩) := rfl

@[simp, grind =] theorem absoluteCenterProdMulEquiv_symm_apply
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (q : absoluteCenter G × absoluteCenter H) :
    ((absoluteCenterProdMulEquiv h).symm q : G × H) = (q.1.val, q.2.val) := rfl

/-- Multiplicativity of absolute-center cardinality on coprime direct products. -/
theorem natCard_absoluteCenter_prod_of_coprime (h : Nat.Coprime (Nat.card G) (Nat.card H)) :
    Nat.card (absoluteCenter (G × H)) =
      Nat.card (absoluteCenter G) * Nat.card (absoluteCenter H) := by
  rw [Nat.card_congr (absoluteCenterProdMulEquiv h).toEquiv, Nat.card_prod]

end ProdProjectionsAndCoprime

/-- Unconditional `i`-th coordinate projection of `Subgroup.absoluteCenter (∀ i, H i)`. -/
theorem apply_mem_absoluteCenter_of_mem_pi {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    {x : ∀ i, H i} (hx : x ∈ absoluteCenter (∀ i, H i)) (i : ι) :
    x i ∈ absoluteCenter (H i) := by
  classical
  refine mem_absoluteCenter_iff.mpr fun α ↦ ?_
  let Φ : MulAut (∀ j, H j) :=
    MulEquiv.piCongrRight fun j ↦ if hj : j = i then hj ▸ α else MulEquiv.refl (H j)
  simpa [Φ] using congrFun (mem_absoluteCenter_iff.mp hx Φ) i

section CoprimePi
variable {ι : Type*} [Finite ι] {H : ι → Type*} [∀ i, Group (H i)]

/-- **Pairwise-coprime indexed product splitting of absolute centers**: if `ι` is finite and the
groups `H i` have pairwise coprime natural cardinalities, then `Subgroup.absoluteCenter (∀ i, H i)`
equals `Subgroup.pi Set.univ (fun i ↦ Subgroup.absoluteCenter (H i))`. -/
theorem absoluteCenter_pi_of_coprime
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j))) :
    absoluteCenter (∀ i, H i) = pi Set.univ (fun i ↦ absoluteCenter (H i)) := by
  ext x; rw [mem_pi]
  refine ⟨fun hx i _ ↦ apply_mem_absoluteCenter_of_mem_pi hx i,
    fun hx ↦ mem_absoluteCenter_iff.mpr fun e ↦ ?_⟩
  ext i; rw [← MulAut.piMulEquivOfCoprime_apply_apply hcop e x i]
  exact mem_absoluteCenter_iff.mp (hx i (Set.mem_univ i)) (MulAut.piMulEquivOfCoprime hcop e i)

/-- Canonical group isomorphism `Subgroup.absoluteCenter (∀ i, H i) ≃*
∀ i, Subgroup.absoluteCenter (H i)` under pairwise coprime factor cardinalities on a finite `ι`. -/
noncomputable def absoluteCenterPiMulEquiv
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j))) :
    absoluteCenter (∀ i, H i) ≃* ∀ i, absoluteCenter (H i) where
  toFun x i := ⟨x.val i, apply_mem_absoluteCenter_of_mem_pi x.property i⟩
  invFun y := ⟨fun i ↦ (y i).val, by
    rw [absoluteCenter_pi_of_coprime hcop, mem_pi]; exact fun i _ ↦ (y i).property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem coe_absoluteCenterPiMulEquiv_apply
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (x : absoluteCenter (∀ i, H i)) (i : ι) :
    (absoluteCenterPiMulEquiv hcop x i : H i) = x.val i := rfl

@[simp, grind =] theorem coe_absoluteCenterPiMulEquiv_symm_apply
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (y : ∀ i, absoluteCenter (H i)) (i : ι) :
    ((absoluteCenterPiMulEquiv hcop).symm y : ∀ j, H j) i = (y i : H i) := rfl

private lemma mulSingle_apply_mem_of_coprime [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (T : Subgroup (∀ i, H i)) {z : ∀ i, H i} (hz : z ∈ T) (i : ι) :
    Pi.mulSingle i (z i) ∈ T := by
  let _ := Fintype.ofFinite ι
  let n : ℕ := Nat.card (H i)
  let M : ℕ := ∏ j ∈ Finset.univ.erase i, Nat.card (H j)
  have hcopM : Nat.Coprime M n :=
    Nat.Coprime.prod_left fun j hj ↦ hcop (Finset.ne_of_mem_erase hj)
  have hbez : (M : ℤ) * Nat.gcdA M n + (n : ℤ) * Nat.gcdB M n = 1 := by
    have hgcd := (Nat.gcd_eq_gcd_ab M n).symm; rwa [hcopM.gcd_eq_one, Nat.cast_one] at hgcd
  let k : ℤ := (M : ℤ) * Nat.gcdA M n
  have hzk : z ^ k = Pi.mulSingle i (z i) := by
    ext j; change (z j) ^ k = (Pi.mulSingle i (z i)) j
    by_cases hji : j = i
    · subst hji; rw [Pi.mulSingle_eq_same]
      have hpow1 : (z j) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (_root_.orderOf_dvd_natCard (z j))
      have hn1 : (z j) ^ ((n : ℤ) * Nat.gcdB M n) = 1 := by
        rw [zpow_mul, zpow_natCast, hpow1, one_zpow]
      calc (z j) ^ k = (z j) ^ k * (z j) ^ ((n : ℤ) * Nat.gcdB M n) := by rw [hn1, mul_one]
        _ = (z j) ^ (k + (n : ℤ) * Nat.gcdB M n) := (zpow_add (z j) k _).symm
        _ = z j := by rw [hbez, zpow_one]
    · rw [Pi.mulSingle_eq_of_ne hji]
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun r ↦ Nat.card (H r))
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hk_eq : k = (Nat.card (H j) : ℤ) * ((q : ℤ) * Nat.gcdA M n) := by
        dsimp [k, M]; rw [hq]; push_cast; ring
      have hpow1 : (z j) ^ Nat.card (H j) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (_root_.orderOf_dvd_natCard (z j))
      rw [hk_eq, zpow_mul, zpow_natCast, hpow1, one_zpow]
  exact hzk ▸ T.zpow_mem hz k

/-- **Subgroup decomposition in pairwise-coprime finite indexed products**: when `ι` is finite and
the groups `H i` have pairwise coprime natural cardinalities, every subgroup
`T : Subgroup (∀ i, H i)` equals `Subgroup.pi Set.univ (fun i ↦ T.map (Pi.evalMonoidHom H i))`. -/
theorem eq_pi_map_eval_of_coprime
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (T : Subgroup (∀ i, H i)) :
    T = pi Set.univ (fun i ↦ T.map (Pi.evalMonoidHom H i)) := by
  classical
  let _ := Fintype.ofFinite ι
  ext y; rw [mem_pi]; refine ⟨fun hy i _ ↦ ⟨y, hy, rfl⟩, fun hy ↦ ?_⟩
  rw [← pi_eq_list_prod_mulSingle y]
  refine T.list_prod_mem fun w hw ↦ ?_
  rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
  rcases hy i (Set.mem_univ i) with ⟨z, hz, hzy⟩
  exact hzy ▸ mulSingle_apply_mem_of_coprime hcop T hz i

/-- Canonical group isomorphism `↥T ≃* ∀ i, ↥(T.map (Pi.evalMonoidHom H i))` decomposing any
subgroup `T` of a finite pairwise-coprime product into its coordinate projections. -/
def piSubgroupMulEquivOfCoprime
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (T : Subgroup (∀ i, H i)) : T ≃* ∀ i, T.map (Pi.evalMonoidHom H i) where
  toFun x i := ⟨x.val i, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨fun i ↦ (y i).val, by
    have hmem : (fun i ↦ (y i).val) ∈ pi Set.univ (fun i ↦ T.map (Pi.evalMonoidHom H i)) := by
      rw [mem_pi]; exact fun i _ ↦ (y i).property
    rwa [← eq_pi_map_eval_of_coprime hcop T] at hmem⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem coe_piSubgroupMulEquivOfCoprime_apply
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (T : Subgroup (∀ i, H i)) (x : T) (i : ι) :
    (piSubgroupMulEquivOfCoprime hcop T x i : H i) = x.val i := rfl

@[simp, grind =] theorem coe_piSubgroupMulEquivOfCoprime_symm_apply
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (T : Subgroup (∀ i, H i)) (y : ∀ i, T.map (Pi.evalMonoidHom H i)) (i : ι) :
    ((piSubgroupMulEquivOfCoprime hcop T).symm y : ∀ j, H j) i = (y i : H i) := rfl

end CoprimePi

/-- Product cardinality formula for `Subgroup.absoluteCenter (∀ i, H i)` over a `[Fintype ι]` with
pairwise coprime factor cardinalities. -/
theorem natCard_absoluteCenter_pi_of_coprime {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j))) :
    Nat.card (absoluteCenter (∀ i, H i)) = ∏ i, Nat.card (absoluteCenter (H i)) := by
  rw [Nat.card_congr (absoluteCenterPiMulEquiv hcop).toEquiv, Nat.card_pi]

end Subgroup

/-! ### 6. Abelian two-torsion, cyclic absolute centers, and concrete separation witnesses -/

namespace Subgroup

/-- In any commutative group `A`, every element `x ∈ Subgroup.absoluteCenter A` satisfies
`x ^ 2 = 1` (since inversion `y ↦ y⁻¹` is a group automorphism of `A`). -/
theorem sq_eq_one_of_mem_absoluteCenter_of_commGroup {A : Type*} [CommGroup A] {x : A}
    (hx : x ∈ absoluteCenter A) : x ^ 2 = 1 := by
  let invAut : MulAut A :=
    { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' := mul_inv }
  have hinv : x⁻¹ = x := mem_absoluteCenter_iff.mp hx invAut
  calc x ^ 2 = x * x := sq x
    _ = x⁻¹ * x := by nth_rw 1 [← hinv]
    _ = 1 := inv_mul_cancel x

/-- Every commutative group `A` of odd natural cardinality has trivial absolute center. -/
theorem absoluteCenter_eq_bot_of_odd_natCard {A : Type*} [CommGroup A]
    (hodd : Odd (Nat.card A)) : absoluteCenter A = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [mem_bot]
  have h2 : orderOf x ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (sq_eq_one_of_mem_absoluteCenter_of_commGroup hx)
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hodd) h2 (_root_.orderOf_dvd_natCard x))

end Subgroup

namespace IsCyclic

/-- For a cyclic group `G` of odd cardinality, `Nat.card ↥(Subgroup.absoluteCenter G) = 1`. -/
theorem natCard_absoluteCenter_of_odd {G : Type*} [Group G] [IsCyclic G]
    (hodd : Odd (Nat.card G)) : Nat.card (Subgroup.absoluteCenter G) = 1 := by
  let _ : CommGroup G := IsCyclic.commGroup
  rw [Subgroup.absoluteCenter_eq_bot_of_odd_natCard hodd, Subgroup.card_bot]

section FiniteCyclic
variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- For any finite cyclic group `G`, `Nat.card ↥(Subgroup.absoluteCenter G)` divides
`Nat.gcd (Nat.card G) 2`. -/
theorem natCard_absoluteCenter_dvd_gcd_two :
    Nat.card (Subgroup.absoluteCenter G) ∣ Nat.gcd (Nat.card G) 2 := by
  let _ : CommGroup G := IsCyclic.commGroup
  let T2 : Subgroup G := (powMonoidHom 2 : G →* G).ker
  have hle : Subgroup.absoluteCenter G ≤ T2 := fun _ hx ↦
    Subgroup.sq_eq_one_of_mem_absoluteCenter_of_commGroup hx
  have hdvd : Nat.card ((Subgroup.absoluteCenter G).subgroupOf T2) ∣ Nat.card T2 :=
    Subgroup.card_subgroup_dvd_card _
  rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    IsCyclic.card_powMonoidHom_ker G 2] at hdvd

/-- For a finite cyclic group `G` of even cardinality, `Nat.card ↥(Subgroup.absoluteCenter G) = 2`.
-/
theorem natCard_absoluteCenter_of_even (heven : Even (Nat.card G)) :
    Nat.card (Subgroup.absoluteCenter G) = 2 := by
  let _ : CommGroup G := IsCyclic.commGroup
  let T2 : Subgroup G := (powMonoidHom 2 : G →* G).ker
  have hcard_T2 : Nat.card T2 = 2 := by
    rw [IsCyclic.card_powMonoidHom_ker G 2, Nat.gcd_eq_right (even_iff_two_dvd.mp heven)]
  have heq : Subgroup.absoluteCenter G = T2 := by
    refine le_antisymm (fun _ hx ↦ Subgroup.sq_eq_one_of_mem_absoluteCenter_of_commGroup hx)
      fun x hx ↦ Subgroup.mem_absoluteCenter_iff.mpr fun α ↦ ?_
    by_cases hx1 : x = 1
    · rw [hx1, map_one]
    · have hαx : α x ∈ T2 := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow]
        have hx2 : x ^ 2 = 1 := hx; rw [hx2, map_one]
      have hαx1 : α x ≠ 1 := fun h1 ↦ hx1 (α.injective (h1.trans (map_one α).symm))
      let e := Finite.equivFinOfCardEq hcard_T2
      have hfin2 : ∀ a b c : Fin 2, b ≠ a → c ≠ a → c = b := by decide
      have he_eq : e ⟨α x, hαx⟩ = e ⟨x, hx⟩ := hfin2 (e 1) (e ⟨x, hx⟩) (e ⟨α x, hαx⟩)
        (fun h ↦ hx1 (congrArg Subtype.val (e.injective h)))
        (fun h ↦ hαx1 (congrArg Subtype.val (e.injective h)))
      exact congrArg Subtype.val (e.injective he_eq)
  rw [heq, hcard_T2]

/-- For a finite cyclic group `G` of even cardinality, `Subgroup.absoluteCenter G` is isomorphic
to `Multiplicative (ZMod 2)`. -/
theorem nonempty_absoluteCenter_mulEquiv_zmod_two_of_even (heven : Even (Nat.card G)) :
    Nonempty (Subgroup.absoluteCenter G ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨mulEquivOfPrimeCardEq (natCard_absoluteCenter_of_even heven) hcard2⟩

end FiniteCyclic
end IsCyclic

section ConcreteWitnesses
namespace Group

private lemma perm_fin_three_gen_cases (σ : Equiv.Perm (Fin 3)) :
    let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    σ = 1 ∨ σ = s₀ ∨ σ = s₁ ∨ σ = s₀ * s₁ ∨ σ = s₁ * s₀ ∨ σ = s₀ * s₁ * s₀ := by
  revert σ; decide

/-- Concrete positive witness: the symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is complete. -/
theorem isComplete_perm_fin_three : Group.IsComplete (Equiv.Perm (Fin 3)) := by
  rw [isComplete_iff]
  have hinj : Function.Injective (MulAut.conj (G := Equiv.Perm (Fin 3))) := by
    rw [← MonoidHom.ker_eq_bot_iff, MulAut.ker_conj_eq_center, eq_bot_iff]
    intro g hg; rw [Subgroup.mem_center_iff] at hg; rw [Subgroup.mem_bot]; revert hg g; decide
  let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let InvPair := {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
    p.1 ≠ 1 ∧ p.1 * p.1 = 1 ∧ p.2 ≠ 1 ∧ p.2 * p.2 = 1 ∧ p.1 ≠ p.2}
  let evalPair : MulAut (Equiv.Perm (Fin 3)) → InvPair := fun α ↦
    ⟨(α s₀, α s₁),
      fun h ↦ absurd (α.injective (h.trans (map_one α).symm)) (by decide),
      by rw [← map_mul, show s₀ * s₀ = 1 by decide, map_one],
      fun h ↦ absurd (α.injective (h.trans (map_one α).symm)) (by decide),
      by rw [← map_mul, show s₁ * s₁ = 1 by decide, map_one],
      fun h ↦ absurd (α.injective h) (by decide)⟩
  have heval_inj : Function.Injective evalPair := fun α β h ↦ by
    have h0 : α s₀ = β s₀ := congrArg (fun p : InvPair ↦ p.val.1) h
    have h1 : α s₁ = β s₁ := congrArg (fun p : InvPair ↦ p.val.2) h
    apply MulEquiv.ext; intro σ
    rcases perm_fin_three_gen_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact h0
    · exact h1
    · rw [map_mul, map_mul, h0, h1]
    · rw [map_mul, map_mul, h0, h1]
    · rw [map_mul, map_mul, map_mul, map_mul, h0, h1]
  have hcard_pair : Nat.card InvPair = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hcard_s3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hcard_aut : Nat.card (MulAut (Equiv.Perm (Fin 3))) = 6 :=
    le_antisymm (hcard_pair ▸ Nat.card_le_card_of_injective evalPair heval_inj)
      (hcard_s3 ▸ Nat.card_le_card_of_injective _ hinj)
  let eqv := (Finite.equivFinOfCardEq hcard_s3).trans (Finite.equivFinOfCardEq hcard_aut).symm
  have hbij_comp : Function.Bijective (eqv.symm ∘ MulAut.conj (G := Equiv.Perm (Fin 3))) :=
    Finite.injective_iff_bijective.mp (eqv.symm.injective.comp hinj)
  have hcomp_eq : (eqv ∘ (eqv.symm ∘ MulAut.conj (G := Equiv.Perm (Fin 3)))) =
      MulAut.conj (G := Equiv.Perm (Fin 3)) := by funext x; simp
  exact hcomp_eq ▸ eqv.bijective.comp hbij_comp

/-- Typeclass instance witnessing completeness of `Equiv.Perm (Fin 3)`. -/
instance instIsCompletePermFinThree : Group.IsComplete (Equiv.Perm (Fin 3)) :=
  isComplete_perm_fin_three

/-- Concrete negative witness: `Multiplicative (ZMod 3)` is not complete. -/
theorem not_isComplete_multiplicative_zmod_three :
    ¬ Group.IsComplete (Multiplicative (ZMod 3)) := by
  intro h; have hbot : Subgroup.center (Multiplicative (ZMod 3)) = ⊥ := h.center_eq_bot
  rw [CommGroup.center_eq_top] at hbot
  have hmem : Multiplicative.ofAdd (1 : ZMod 3) ∈ (⊤ : Subgroup (Multiplicative (ZMod 3))) :=
    Subgroup.mem_top _
  rw [hbot, Subgroup.mem_bot] at hmem
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

end Group

namespace Subgroup

/-- Separation witness: `Multiplicative (ZMod 3)` has trivial absolute center despite not being
complete. -/
theorem absoluteCenter_multiplicative_zmod_three_eq_bot :
    absoluteCenter (Multiplicative (ZMod 3)) = ⊥ := by
  refine absoluteCenter_eq_bot_of_odd_natCard ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact ⟨1, rfl⟩

/-- Concrete strict-inclusion witness: on `Multiplicative (ZMod 4)`, `absoluteCenter < center`. -/
theorem absoluteCenter_lt_center_multiplicative_zmod_four :
    absoluteCenter (Multiplicative (ZMod 4)) < center (Multiplicative (ZMod 4)) := by
  refine lt_of_le_of_ne (absoluteCenter_le_center _) fun heq ↦ ?_
  have hcardL : Nat.card (absoluteCenter (Multiplicative (ZMod 4))) = 2 := by
    refine IsCyclic.natCard_absoluteCenter_of_even ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact ⟨2, rfl⟩
  have hcardZ : Nat.card (center (Multiplicative (ZMod 4))) = 4 := by
    rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  rw [heq, hcardZ] at hcardL; omega

/-- Concrete infinite cyclic witness: the absolute center of `Multiplicative ℤ` is trivial. -/
theorem absoluteCenter_multiplicative_int_eq_bot :
    absoluteCenter (Multiplicative ℤ) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [mem_bot]
  have hsq := sq_eq_one_of_mem_absoluteCenter_of_commGroup hx
  have hadd : x.toAdd + x.toAdd = 0 := by
    simpa [sq, toAdd_mul, toAdd_one] using congrArg Multiplicative.toAdd hsq
  have hx0 : x.toAdd = 0 := by omega
  exact Multiplicative.toAdd.injective (hx0.trans toAdd_one.symm)

end Subgroup
end ConcreteWitnesses
