module

public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.Foelner

import PaperLib.GroupTheory.Geometric.SubgroupSeparability
import PaperLib.GroupTheory.Sofic.CosetTrace
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.FreeGroup.ResiduallyP

/-!
# Permanence of Sofic Groups, the Elek–Szabó Extension Theorem, and Class Separation

This module establishes the fundamental permanence properties of the class of sofic groups
(`Group.IsSofic`), proves the Elek–Szabó extension theorem for finite-index subgroups and normal
subgroups with Følner or discrete amenable quotients, deduces the Gromov–Weiss theorem that every
group admitting Følner sets and every discrete amenable group (hence every commutative group) is
sofic, and separates the class of sofic groups strictly from both discrete amenable groups and
residually finite groups via $\mathbb{Q}_{\mathrm{mult}} \times F_2$.

## Main declarations

- `Group.IsSofic.of_injective`, `Group.IsSofic.subgroup`, `Subgroup.instIsSofic`,
  `MulEquiv.isSofic`, `MulEquiv.isSofic_iff`, `Group.isSofic_of_forall_fg_subgroup`:
  injective-homomorphism, subgroup, isomorphism, and local finitely-generated subgroup permanence.
- `Group.IsSofic.prod`, `Group.instIsSoficProd`, `Group.IsSofic.pi`, `Group.instIsSoficPi`,
  `Group.isSofic_of_forall_ne_one_exists_monoidHom`:
  binary direct products, finite indexed direct products, and residual soficity.
- `Group.isSofic_of_finite`, `Group.instIsSoficOfFinite`, `Group.isSofic_of_residuallyFinite`,
  `Group.instIsSoficOfResiduallyFinite`, `FreeGroup.instIsSofic`, `IsFreeGroup.isSofic`,
  `Group.instIsSoficOfIsFreeGroup`:
  soficity of finite groups, residually finite groups, and free groups of arbitrary rank.
- `Group.IsSofic.of_finiteIndex`, `Group.isSofic_iff_of_finiteIndex`,
  `Group.isSofic_of_finite_quotient`:
  finite-index subgroup equivalence for soficity without normality assumptions.
- `Group.isSofic_of_normal_hasFoelnerSets_quotient`, `Group.isSofic_of_normal_amenable_quotient`,
  `Group.isSofic_of_shortExact_hasFoelnerSets`, `Group.isSofic_of_shortExact_amenable`,
  `Group.isSofic_of_shortExact_finite`:
  Elek–Szabó quotient and short-exact-sequence extension theorems for Følner, discrete amenable,
  and finite quotients.
- `SemidirectProduct.finiteIndex_range_inl`, `SemidirectProduct.disjoint_range_inl_range_inr`,
  `SemidirectProduct.isSofic_of_hasFoelnerSets`, `SemidirectProduct.isSofic_of_amenable`,
  `SemidirectProduct.isSofic`, `SemidirectProduct.instIsSoficOfFinite`:
  structural subgroup properties and soficity of semidirect products $N \rtimes_\varphi H$.
- `Group.isSofic_of_hasFoelnerSets`, `Group.isSofic_of_amenable`, `Group.instIsSoficOfCommGroup`,
  `Group.isSofic_multiplicative_int`, `Group.isSofic_multiplicative_rat`:
  soficity of groups admitting Følner sets, discrete amenable groups, and commutative groups.
- `Group.isSofic_prod_multiplicative_rat_freeGroup_fin_two`,
  `Group.not_amenable_prod_multiplicative_rat_freeGroup_fin_two`,
  `Group.not_residuallyFinite_prod_multiplicative_rat_freeGroup_fin_two`,
  `Group.exists_isSofic_not_amenable_not_residuallyFinite`:
  strict class separation witnessing a discrete group that is sofic yet neither amenable nor
  residually finite.

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped Pointwise symmDiff

/-! ### Subgroup, product, local, and residual permanence (`thm:sofic-basic-permanence`) -/

namespace Group

section InjectiveAndLocal

/-- Soficity passes along injective group homomorphisms $\iota : G \hookrightarrow H$. -/
theorem IsSofic.of_injective {G H : Type*} [Group G] [Group H] (hH : Group.IsSofic H)
    {ι : G →* H} (hι : Function.Injective ι) : Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff] at hH ⊢
  intro F ε hε
  obtain ⟨n, σ, hσ⟩ := hH (F.image ι) hε
  rw [Group.isSoficApprox_iff] at hσ
  rcases hσ with ⟨hn, h1, hmul, hfree⟩
  refine ⟨n, σ ∘ ι, (Group.isSoficApprox_iff F ε (σ ∘ ι)).mpr ⟨hn, by simp [h1], ?_, ?_⟩⟩
  · intro g hg h hh
    simpa only [Function.comp_apply, map_mul] using
      hmul (ι g) (Finset.mem_image_of_mem ι hg) (ι h) (Finset.mem_image_of_mem ι hh)
  · intro g hg hne
    exact hfree (ι g) (Finset.mem_image_of_mem ι hg)
      (fun h0 ↦ hne (hι (h0.trans ι.map_one.symm)))

/-- Every subgroup of a sofic group is sofic. -/
theorem IsSofic.subgroup {G : Type*} [Group G] (hG : Group.IsSofic G) (K : Subgroup G) :
    Group.IsSofic K :=
  hG.of_injective K.subtype_injective

/-- Local subgroup criterion: if every finitely generated subgroup of $G$ is sofic, then $G$ is
sofic. -/
theorem isSofic_of_forall_fg_subgroup {G : Type*} [Group G]
    (h : ∀ K : Subgroup G, K.FG → Group.IsSofic K) : Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  intro F ε hε
  let K : Subgroup G := Subgroup.closure (F : Set G)
  have hKfg : K.FG := Subgroup.isMulFG_iff.mpr ⟨F, rfl⟩
  have hFK : ∀ g ∈ F, g ∈ K := fun g hg ↦ Subgroup.subset_closure hg
  let emb : {x // x ∈ F} ↪ K :=
    ⟨fun x ↦ ⟨x.val, hFK x.val x.property⟩,
      fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : K → G) hxy)⟩
  let F_K : Finset K := F.attach.map emb
  obtain ⟨n, σ₀, hσ₀⟩ := (Group.isSofic_iff K).mp (h K hKfg) F_K hε
  rw [Group.isSoficApprox_iff] at hσ₀
  rcases hσ₀ with ⟨hn, h1, hmul, hfree⟩
  let σ : G → Equiv.Perm (Fin n) := fun g ↦ if hg : g ∈ K then σ₀ ⟨g, hg⟩ else 1
  have hσ_mem {g : G} (hg : g ∈ K) : σ g = σ₀ ⟨g, hg⟩ := by simp only [σ, hg, ↓reduceDIte]
  have hσ1 : σ 1 = 1 := (hσ_mem K.one_mem).trans h1
  refine ⟨n, σ, (Group.isSoficApprox_iff F ε σ).mpr ⟨hn, hσ1, ?_, ?_⟩⟩
  · intro g hg f hf
    have hgK : g ∈ K := hFK g hg
    have hfK : f ∈ K := hFK f hf
    have hgFK : (⟨g, hgK⟩ : K) ∈ F_K := Finset.mem_map.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
    have hfFK : (⟨f, hfK⟩ : K) ∈ F_K := Finset.mem_map.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩
    rw [hσ_mem hgK, hσ_mem hfK, hσ_mem (K.mul_mem hgK hfK)]
    exact hmul ⟨g, hgK⟩ hgFK ⟨f, hfK⟩ hfFK
  · intro g hg hne
    have hgK : g ∈ K := hFK g hg
    have hgFK : (⟨g, hgK⟩ : K) ∈ F_K := Finset.mem_map.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
    rw [hσ_mem hgK]
    exact hfree ⟨g, hgK⟩ hgFK (fun h0 ↦ hne (congrArg Subtype.val h0))

end InjectiveAndLocal

end Group

namespace Subgroup

/-- Every subgroup $K \le G$ of a sofic group $G$ inherits `Group.IsSofic`. -/
instance instIsSofic {G : Type*} [Group G] [Group.IsSofic G] (K : Subgroup G) :
    Group.IsSofic K :=
  Group.IsSofic.subgroup inferInstance K

end Subgroup

namespace MulEquiv

/-- Soficity pulls back across any group isomorphism $e : G \simeq^* H$. -/
theorem isSofic {G H : Type*} [Group G] [Group H] (e : G ≃* H) (hH : Group.IsSofic H) :
    Group.IsSofic G :=
  hH.of_injective (ι := e.toMonoidHom) e.injective

/-- Isomorphic groups are simultaneously sofic or non-sofic. -/
theorem isSofic_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsSofic G ↔ Group.IsSofic H :=
  ⟨e.symm.isSofic, e.isSofic⟩

end MulEquiv

namespace Group

section ProductsAndFinite

/-- The binary direct product $G \times H$ of two sofic groups is sofic. -/
theorem IsSofic.prod {G H : Type*} [Group G] [Group H]
    (hG : Group.IsSofic G) (hH : Group.IsSofic H) : Group.IsSofic (G × H) := by
  classical
  rw [Group.isSofic_iff] at hG hH ⊢
  intro F ε hε
  let F_G : Finset G := insert 1 (F.image Prod.fst)
  let F_H : Finset H := insert 1 (F.image Prod.snd)
  obtain ⟨m, σG, hσG⟩ := hG F_G (half_pos hε)
  obtain ⟨n, σH, hσH⟩ := hH F_H (half_pos hε)
  rw [Group.isSoficApprox_iff] at hσG hσH
  rcases hσG with ⟨hm, hG1, hGmul, hGfree⟩
  rcases hσH with ⟨hn, hH1, hHmul, hHfree⟩
  let σ : G × H → Equiv.Perm (Fin (m * n)) := fun p ↦ Equiv.Perm.finTensor (σG p.1) (σH p.2)
  have hσ1 : σ 1 = 1 := by simp [σ, hG1, hH1]
  refine ⟨m * n, σ, (Group.isSoficApprox_iff F ε σ).mpr ⟨Nat.mul_pos hm hn, hσ1, ?_, ?_⟩⟩
  · intro p₁ hp₁ p₂ hp₂
    have hp₁G : p₁.1 ∈ F_G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp₁)
    have hp₂G : p₂.1 ∈ F_G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp₂)
    have hp₁H : p₁.2 ∈ F_H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp₁)
    have hp₂H : p₂.2 ∈ F_H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp₂)
    have hcomp :
        (σ p₁ * σ p₂)⁻¹ * σ (p₁ * p₂) =
          Equiv.Perm.finTensor ((σG p₁.1 * σG p₂.1)⁻¹ * σG (p₁.1 * p₂.1))
            ((σH p₁.2 * σH p₂.2)⁻¹ * σH (p₁.2 * p₂.2)) := by
      dsimp only [σ]
      rw [← Equiv.Perm.finTensor_mul, Equiv.Perm.finTensor_inv, ← Equiv.Perm.finTensor_mul]
      rfl
    rw [hcomp, Equiv.Perm.permTrace_finTensor hm hn]
    set a := ((σG p₁.1 * σG p₂.1)⁻¹ * σG (p₁.1 * p₂.1)).permTrace
    set b := ((σH p₁.2 * σH p₂.2)⁻¹ * σH (p₁.2 * p₂.2)).permTrace
    have ha_lt : 1 - a < ε / 2 := hGmul p₁.1 hp₁G p₂.1 hp₂G
    have hb_lt : 1 - b < ε / 2 := hHmul p₁.2 hp₁H p₂.2 hp₂H
    have ha_nn : 0 ≤ a := Equiv.Perm.permTrace_nonneg _
    have ha_le : a ≤ 1 := Equiv.Perm.permTrace_le_one _
    have hb_le : b ≤ 1 := Equiv.Perm.permTrace_le_one _
    nlinarith
  · intro p hp hne
    dsimp only [σ]
    rw [Equiv.Perm.permTrace_finTensor hm hn]
    by_cases h1 : p.1 = 1
    · have h2 : p.2 ≠ 1 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hpH : p.2 ∈ F_H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp)
      have hb : (σH p.2).permTrace < ε / 2 := hHfree p.2 hpH h2
      have ha : (σG p.1).permTrace ≤ 1 := Equiv.Perm.permTrace_le_one _
      have hb_nn : 0 ≤ (σH p.2).permTrace := Equiv.Perm.permTrace_nonneg _
      nlinarith
    · have hpG : p.1 ∈ F_G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp)
      have ha : (σG p.1).permTrace < ε / 2 := hGfree p.1 hpG h1
      have hb : (σH p.2).permTrace ≤ 1 := Equiv.Perm.permTrace_le_one _
      have ha_nn : 0 ≤ (σG p.1).permTrace := Equiv.Perm.permTrace_nonneg _
      have hb_nn : 0 ≤ (σH p.2).permTrace := Equiv.Perm.permTrace_nonneg _
      nlinarith

/-- Binary direct products of sofic groups inherit `Group.IsSofic`. -/
instance instIsSoficProd {G H : Type*} [Group G] [Group H] [Group.IsSofic G] [Group.IsSofic H] :
    Group.IsSofic (G × H) :=
  IsSofic.prod inferInstance inferInstance

/-- Every finite group is sofic, witnessed by its left regular permutation action on itself. -/
theorem isSofic_of_finite.{u} (G : Type u) [Group G] [Finite G] : Group.IsSofic G := by
  classical
  cases nonempty_fintype G
  rw [Group.isSofic_iff_forall_exists_fintype_card_lt.{u, u}]
  intro F ε hε
  let f : G → Equiv.Perm G := MulAction.toPerm
  have hf1 : f 1 = 1 := by ext x; simp [f]
  refine ⟨G, inferInstance, inferInstance, ⟨1⟩, f, hf1, fun g _ h _ ↦ ?_, fun g _ hne ↦ ?_⟩
  · have hempty : (Finset.univ.filter fun x : G ↦ (f g * f h) x ≠ f (g * h) x) = ∅ := by
      ext x; simp [f, mul_assoc]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε
  · have hempty : (Finset.univ.filter fun x : G ↦ f g x = x) = ∅ := by
      ext x; simp [f, hne]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε

/-- Every finite group is an instance of `Group.IsSofic`. -/
instance (priority := 100) instIsSoficOfFinite (G : Type*) [Group G] [Finite G] :
    Group.IsSofic G :=
  isSofic_of_finite G

/-- Any finite indexed direct product $\prod_{i \in \iota} G_i$ of sofic groups is sofic. -/
theorem IsSofic.pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, Group.IsSofic (G i)) : Group.IsSofic (∀ i, G i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, Group.IsSofic (∀ i : s, G i.val) by
    let e : (∀ i, G i) ≃* (∀ i : (Finset.univ : Finset ι), G i.val) :=
      { toFun := fun f i ↦ f i.val
        invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact e.isSofic (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => exact isSofic_of_finite _
  | @insert a s ha ih =>
    let e : (∀ i : (insert a s : Finset ι), G i.val) ≃* G a × (∀ i : s, G i.val) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        invFun := fun p i ↦ if h : i.val = a then h.symm ▸ p.1 else p.2 ⟨i.val,
          (Finset.mem_insert.mp i.property).resolve_left h⟩
        left_inv := fun f ↦ by
          ext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, f⟩ ↦ by
          refine Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ ?_)
          simp [ne_of_mem_of_not_mem hi ha]
        map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
    exact e.isSofic ((hG a).prod ih)

/-- Finite indexed direct products of sofic groups inherit `Group.IsSofic`. -/
instance instIsSoficPi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group.IsSofic (G i)] : Group.IsSofic (∀ i, G i) :=
  IsSofic.pi fun _ ↦ inferInstance

end ProductsAndFinite

section ResidualSoficity

universe u v

/-- **Residual soficity**: if every nontrivial element $g \in G \setminus \{1\}$ has nontrivial
image under some group homomorphism $\psi : G \to Q$ into a sofic group $Q$, then $G$ is sofic. -/
theorem isSofic_of_forall_ne_one_exists_monoidHom {G : Type u} [Group G]
    (h : ∀ g : G, g ≠ 1 →
      ∃ (Q : Type v) (instQ : Group Q), @Group.IsSofic Q instQ ∧ ∃ ψ : G →* Q, ψ g ≠ 1) :
    Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  intro F ε hε
  let S : Finset G := F.erase 1
  choose Q hQ1 using fun x : S ↦ h x.val (Finset.ne_of_mem_erase x.property)
  choose instQ hQ2 using hQ1
  let instQx : ∀ x : S, Group (Q x) := instQ
  have hQsofic : ∀ x : S, Group.IsSofic (Q x) := fun x ↦ (hQ2 x).1
  choose ψ hψ using fun x : S ↦ (hQ2 x).2
  let P : Type (max u v) := ∀ x : S, Q x
  have hPsofic : Group.IsSofic P := IsSofic.pi hQsofic
  let Ψ : G →* P := MonoidHom.pi ψ
  obtain ⟨n, σP, hσP⟩ := (Group.isSofic_iff P).mp hPsofic (F.image Ψ) hε
  rw [Group.isSoficApprox_iff] at hσP
  rcases hσP with ⟨hn, h1, hmul, hfree⟩
  refine ⟨n, σP ∘ Ψ, (Group.isSoficApprox_iff F ε (σP ∘ Ψ)).mpr ⟨hn, by simp [h1], ?_, ?_⟩⟩
  · intro g hg g' hg'
    simpa only [Function.comp_apply, map_mul] using
      hmul (Ψ g) (Finset.mem_image_of_mem Ψ hg) (Ψ g') (Finset.mem_image_of_mem Ψ hg')
  · intro g hg hne
    have hgS : g ∈ S := Finset.mem_erase.mpr ⟨hne, hg⟩
    have hΨne : Ψ g ≠ 1 := fun h0 ↦ hψ ⟨g, hgS⟩ (congrFun h0 ⟨g, hgS⟩)
    exact hfree (Ψ g) (Finset.mem_image_of_mem Ψ hg) hΨne

/-- Every residually finite group is residually sofic and therefore sofic. -/
theorem isSofic_of_residuallyFinite (G : Type u) [Group G] [Group.ResiduallyFinite G] :
    Group.IsSofic G := by
  refine isSofic_of_forall_ne_one_exists_monoidHom.{u, u} fun g hg ↦ ?_
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨G ⧸ N.toSubgroup, inferInstance, isSofic_of_finite _, QuotientGroup.mk' N.toSubgroup, ?_⟩
  rwa [QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]

/-- Every residually finite group is an instance of `Group.IsSofic`. -/
instance (priority := 100) instIsSoficOfResiduallyFinite (G : Type*) [Group G]
    [Group.ResiduallyFinite G] : Group.IsSofic G :=
  isSofic_of_residuallyFinite G

end ResidualSoficity

end Group

namespace FreeGroup

/-- Every free group `FreeGroup α` of arbitrary rank is residually finite and hence sofic. -/
instance instIsSofic (α : Type*) : Group.IsSofic (FreeGroup α) :=
  inferInstance

end FreeGroup

namespace IsFreeGroup

/-- Every group admitting a free group basis (`IsFreeGroup F`) is sofic. -/
theorem isSofic (F : Type*) [Group F] [IsFreeGroup F] : Group.IsSofic F :=
  (IsFreeGroup.toFreeGroup F).isSofic inferInstance

end IsFreeGroup

namespace Group

/-- Every group satisfying `IsFreeGroup` is an instance of `Group.IsSofic`. -/
instance (priority := 100) instIsSoficOfIsFreeGroup (F : Type*) [Group F] [IsFreeGroup F] :
    Group.IsSofic F :=
  IsFreeGroup.isSofic F

end Group

/-! ### Elek–Szabó extension and amenable soficity (`thm:elek-szabo-extension-and-amenable`) -/

namespace Group

section ExtensionHelpers

private lemma card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (R : α × β → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ R (a, b)).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

private lemma sum_le_card_mul {α : Type*} (S : Finset α) {f : α → ℝ} {B : ℝ}
    (hf : ∀ x ∈ S, f x ≤ B) :
    ∑ x ∈ S, f x ≤ (S.card : ℝ) * B := by
  calc
    ∑ x ∈ S, f x ≤ ∑ _x ∈ S, B := Finset.sum_le_sum hf
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma cosetTransversalCocycle_ne_one_of_smul_eq_self {G : Type*} [Group G]
    {N : Subgroup G} {t : G ⧸ N → G} (ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t)
    {g : G} (hne : g ≠ 1) {q : G ⧸ N} (hq : g • q = q) :
    PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q ≠ 1 := by
  intro hc1
  have hval : (t q)⁻¹ * g * t q = 1 :=
    (PaperLib.Subgroup.coe_cosetTransversalCocycle_of_smul_eq_self ht.coe_eq hq).symm.trans
      (congrArg Subtype.val hc1)
  have hmul1 : (t q)⁻¹ * g = (t q)⁻¹ * 1 := by
    calc
      (t q)⁻¹ * g = ((t q)⁻¹ * g * t q) * (t q)⁻¹ := by group
      _ = 1 * (t q)⁻¹ := by rw [hval]
      _ = (t q)⁻¹ * 1 := by group
  exact hne (mul_left_cancel hmul1)

private noncomputable def kerMulEquivOfShortExact {N G Q : Type*} [Group N] [Group G] [Group Q]
    {i : N →* G} {p : G →* Q} (hi : Function.Injective i) (hexact : i.range = p.ker) :
    N ≃* p.ker :=
  MulEquiv.ofBijective (i.codRestrict p.ker fun n ↦ hexact ▸ ⟨n, rfl⟩)
    ⟨fun x y hxy ↦ hi (congrArg Subtype.val hxy), fun ⟨g, hg⟩ ↦ by
      rw [← hexact] at hg
      rcases hg with ⟨n, rfl⟩
      exact ⟨n, rfl⟩⟩

end ExtensionHelpers

section FiniteIndexExtension

/-- **Elek–Szabó finite-index extension**: if $N \le G$ is a finite-index subgroup (not necessarily
normal) and $N$ is sofic, then $G$ is sofic. -/
theorem IsSofic.of_finiteIndex.{u} {G : Type u} [Group G] {N : Subgroup G} [N.FiniteIndex]
    (hN : Group.IsSofic N) : Group.IsSofic G := by
  classical
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  cases nonempty_fintype (G ⧸ N)
  let t : G ⧸ N → G := PaperLib.Subgroup.normalizedCosetTransversal N
  have ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t :=
    PaperLib.Subgroup.isNormalizedCosetTransversal_normalizedCosetTransversal N
  rw [Group.isSofic_iff_forall_exists_fintype_card_lt.{u, u}]
  intro F ε hε
  let F₂ : Finset G := F ∪ F.biUnion fun g ↦ F.image (g * ·)
  let F_N : Finset N :=
    F₂.biUnion fun g ↦ (Finset.univ : Finset (G ⧸ N)).image
      (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g)
  obtain ⟨k, σ₀, hσ₀⟩ := (Group.isSofic_iff N).mp hN F_N hε
  rcases (Group.isSoficApprox_iff F_N ε σ₀).mp hσ₀ with ⟨hk, h1, _, hfree⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmk_pos : (0 : ℝ) < (Fintype.card ((G ⧸ N) × Fin k) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]; positivity
  let f : G → Equiv.Perm ((G ⧸ N) × Fin k) := PaperLib.Subgroup.inducedCosetPerm ht.coe_eq σ₀
  refine ⟨(G ⧸ N) × Fin k, inferInstance, inferInstance, ⟨(((1 : G) : G ⧸ N), ⟨0, hk⟩)⟩, f,
    PaperLib.Subgroup.inducedCosetPerm_one ht.coe_eq h1, fun g hg h hh ↦ ?_, fun g hg hne ↦ ?_⟩
  · rw [div_lt_iff₀ hmk_pos, card_filter_prod_eq_sum, Nat.cast_sum]
    have hgF₂ : g ∈ F₂ := Finset.mem_union_left _ hg
    have hhF₂ : h ∈ F₂ := Finset.mem_union_left _ hh
    have hfiber_lt (q : G ⧸ N) :
        ((Finset.univ.filter fun x : Fin k ↦ (f g * f h) (q, x) ≠ f (g * h) (q, x)).card : ℝ) <
          ε * (k : ℝ) := by
      have hc₁ : PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (h • q) ∈ F_N :=
        Finset.mem_biUnion.mpr ⟨g, hgF₂, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hc₂ : PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q ∈ F_N :=
        Finset.mem_biUnion.mpr ⟨h, hhF₂, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hdist := hσ₀.normHammingDist_lt hc₁ hc₂
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin, div_lt_iff₀ hk_pos]
        at hdist
      have hfilt :
          (Finset.univ.filter fun x : Fin k ↦ (f g * f h) (q, x) ≠ f (g * h) (q, x)) =
            Finset.univ.filter fun x : Fin k ↦
              (σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (h • q)) *
                σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q)) x ≠
                σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (h • q) *
                  PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q) x :=
        Finset.filter_congr fun x _ ↦ by simp [f, mul_smul, Equiv.Perm.mul_apply]
      rwa [hfilt]
    calc
      (∑ q : G ⧸ N,
          ((Finset.univ.filter fun x : Fin k ↦ (f g * f h) (q, x) ≠ f (g * h) (q, x)).card : ℝ)) <
          ∑ _q : G ⧸ N, ε * (k : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hfiber_lt q
      _ = ε * (Fintype.card ((G ⧸ N) × Fin k) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin, Nat.cast_mul]; ring
  · rw [div_lt_iff₀ hmk_pos, card_filter_prod_eq_sum, Nat.cast_sum]
    have hgF₂ : g ∈ F₂ := Finset.mem_union_left _ hg
    have hfiber_fix_lt (q : G ⧸ N) :
        ((Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)).card : ℝ) < ε * (k : ℝ) := by
      by_cases hq : g • q = q
      · have hcard_q :
            (Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)) =
              Finset.univ.filter fun x : Fin k ↦
                σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q) x = x :=
          Finset.filter_congr fun x _ ↦ by simp [f, hq]
        have hc_mem : PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q ∈ F_N :=
          Finset.mem_biUnion.mpr ⟨g, hgF₂, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have htr_lt := hfree (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q) hc_mem
          (cosetTransversalCocycle_ne_one_of_smul_eq_self ht hne hq)
        rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hk, div_lt_iff₀ hk_pos] at htr_lt
        rwa [hcard_q]
      · have hempty : (Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)) = ∅ := by
          ext x; simp [f, hq]
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_pos hε hk_pos
    calc
      (∑ q : G ⧸ N,
          ((Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)).card : ℝ)) <
          ∑ _q : G ⧸ N, ε * (k : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hfiber_fix_lt q
      _ = ε * (Fintype.card ((G ⧸ N) × Fin k) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin, Nat.cast_mul]; ring

/-- For any finite-index subgroup $N \le G$, $G$ is sofic if and only if $N$ is sofic. -/
theorem isSofic_iff_of_finiteIndex {G : Type*} [Group G] (N : Subgroup G) [N.FiniteIndex] :
    Group.IsSofic G ↔ Group.IsSofic N :=
  ⟨fun hG ↦ hG.subgroup N, fun hN ↦ hN.of_finiteIndex⟩

/-- If $N \le G$ has finite left-coset space $G / N$ and $N$ is sofic, then $G$ is sofic. -/
theorem isSofic_of_finite_quotient {G : Type*} [Group G] (N : Subgroup G) [Finite (G ⧸ N)]
    (hN : Group.IsSofic N) : Group.IsSofic G := by
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact hN.of_finiteIndex

end FiniteIndexExtension

section FoelnerQuotientExtension

private noncomputable def elekSzaboExitEquiv {G : Type*} [Group G] {N : Subgroup G}
    [DecidableEq (G ⧸ N)] (A : Finset (G ⧸ N)) (g : G) :
    {q : ↥A // g • q.val ∉ A} ≃ {r : ↥A // g⁻¹ • r.val ∉ A} := by
  let eIn : {q : ↥A // g • q.val ∈ A} ≃ {r : ↥A // g⁻¹ • r.val ∈ A} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨⟨g • q.val, hq⟩, by simp⟩
      invFun := fun ⟨r, hr⟩ ↦ ⟨⟨g⁻¹ • r.val, hr⟩, by simp⟩
      left_inv := fun ⟨q, _⟩ ↦ by ext; simp
      right_inv := fun ⟨r, _⟩ ↦ by ext; simp }
  have hcard :
      Fintype.card {q : ↥A // g • q.val ∉ A} = Fintype.card {r : ↥A // g⁻¹ • r.val ∉ A} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr eIn]
  exact Fintype.equivOfCardEq hcard

private noncomputable def elekSzaboTruncPerm {G : Type*} [Group G] {N : Subgroup G}
    {t : G ⧸ N → G} (ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t)
    [DecidableEq (G ⧸ N)] (A : Finset (G ⧸ N)) {X : Type*} (σ₀ : N → Equiv.Perm X) (g : G) :
    Equiv.Perm (↥A × X) where
  toFun p :=
    if hq : g • p.1.val ∈ A then
      (⟨g • p.1.val, hq⟩, σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g p.1.val) p.2)
    else
      ((elekSzaboExitEquiv A g ⟨p.1, hq⟩).val, p.2)
  invFun p :=
    if hr : g⁻¹ • p.1.val ∈ A then
      (⟨g⁻¹ • p.1.val, hr⟩,
        (σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (g⁻¹ • p.1.val)))⁻¹ p.2)
    else
      (((elekSzaboExitEquiv A g).symm ⟨p.1, hr⟩).val, p.2)
  left_inv := fun ⟨q, x⟩ ↦ by
    by_cases hq : g • q.val ∈ A
    · simp [hq]
    · have hr : g⁻¹ • (elekSzaboExitEquiv A g ⟨q, hq⟩).val.val ∉ A :=
        (elekSzaboExitEquiv A g ⟨q, hq⟩).property
      simp only [hq, hr, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv := fun ⟨r, y⟩ ↦ by
    by_cases hr : g⁻¹ • r.val ∈ A
    · simp [hr]
    · have hq : g • ((elekSzaboExitEquiv A g).symm ⟨r, hr⟩).val.val ∉ A :=
        ((elekSzaboExitEquiv A g).symm ⟨r, hr⟩).property
      simp only [hr, hq, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

private lemma elekSzaboTruncPerm_apply_of_mem {G : Type*} [Group G] {N : Subgroup G}
    {t : G ⧸ N → G} (ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t)
    [DecidableEq (G ⧸ N)] (A : Finset (G ⧸ N)) {X : Type*} (σ₀ : N → Equiv.Perm X) (g : G)
    {q : ↥A} (hq : g • q.val ∈ A) (x : X) :
    elekSzaboTruncPerm ht A σ₀ g (q, x) =
      (⟨g • q.val, hq⟩, σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q.val) x) := by
  simp only [elekSzaboTruncPerm, hq, ↓reduceDIte, Equiv.coe_fn_mk]

private lemma elekSzaboTruncPerm_one {G : Type*} [Group G] {N : Subgroup G}
    {t : G ⧸ N → G} (ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t)
    [DecidableEq (G ⧸ N)] (A : Finset (G ⧸ N)) {X : Type*} {σ₀ : N → Equiv.Perm X}
    (h1 : σ₀ 1 = 1) :
    elekSzaboTruncPerm ht A σ₀ 1 = 1 := by
  ext ⟨q, x⟩
  · have hq : (1 : G) • q.val ∈ A := by simp
    rw [elekSzaboTruncPerm_apply_of_mem ht A σ₀ 1 hq x]; simp
  · have hq : (1 : G) • q.val ∈ A := by simp
    rw [elekSzaboTruncPerm_apply_of_mem ht A σ₀ 1 hq x]; simp [h1]

private lemma card_subtype_exit_eq {G : Type*} [Group G] {N : Subgroup G}
    [DecidableEq (G ⧸ N)] (A : Finset (G ⧸ N)) (g : G) :
    (Finset.univ.filter fun q : ↥A ↦ g • q.val ∉ A).card =
      (A.filter fun q ↦ g • q ∉ A).card := by
  refine Finset.card_bij (fun q _ ↦ q.val)
    (fun q hq ↦ Finset.mem_filter.mpr ⟨q.property, (Finset.mem_filter.mp hq).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)

private lemma elekSzaboTruncPerm_mul_filter_div_lt {G : Type*} [Group G] {N : Subgroup G}
    {t : G ⧸ N → G} (ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t)
    [DecidableEq (G ⧸ N)] {A : Finset (G ⧸ N)} (hAne : A.Nonempty) {k : ℕ} (hk : 0 < k)
    {F_N : Finset N} {ε : ℝ} (hε : 0 < ε) {σ₀ : N → Equiv.Perm (Fin k)}
    (hσ₀ : Group.IsSoficApprox F_N (ε / 2) σ₀) {g h : G}
    (hc₁ : ∀ q ∈ A, PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q ∈ F_N)
    (hc₂ : ∀ q ∈ A, PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q ∈ F_N)
    (hh_exit : ((A.filter fun q ↦ h • q ∉ A).card : ℝ) < (ε / 4) * (A.card : ℝ))
    (hgh_exit : ((A.filter fun q ↦ (g * h) • q ∉ A).card : ℝ) < (ε / 4) * (A.card : ℝ)) :
    (((Finset.univ.filter fun p : ↥A × Fin k ↦
        (elekSzaboTruncPerm ht A σ₀ g * elekSzaboTruncPerm ht A σ₀ h) p ≠
          elekSzaboTruncPerm ht A σ₀ (g * h) p).card : ℝ) /
      (Fintype.card (↥A × Fin k) : ℝ)) < ε := by
  classical
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcard_Ω : (Fintype.card (↥A × Fin k) : ℝ) = (A.card : ℝ) * (k : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  have hΩ_pos : (0 : ℝ) < (Fintype.card (↥A × Fin k) : ℝ) := hcard_Ω ▸ mul_pos hA_pos hk_pos
  let f : G → Equiv.Perm (↥A × Fin k) := elekSzaboTruncPerm ht A σ₀
  rw [div_lt_iff₀ hΩ_pos, card_filter_prod_eq_sum, Nat.cast_sum]
  let d : ↥A → ℝ := fun q ↦
    ((Finset.univ.filter fun x : Fin k ↦ (f g * f h) (q, x) ≠ f (g * h) (q, x)).card : ℝ)
  let G_gh : ↥A → Prop := fun q ↦ h • q.val ∈ A ∧ (g * h) • q.val ∈ A
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥A) G_gh d]
  have hgood : ∑ q ∈ Finset.univ.filter G_gh, d q ≤ (ε / 2) * ((A.card : ℝ) * (k : ℝ)) := by
    have hterm (q : ↥A) (hq : q ∈ Finset.univ.filter G_gh) : d q ≤ (ε / 2) * (k : ℝ) := by
      rcases (Finset.mem_filter.mp hq).2 with ⟨hhq, hghq⟩
      have hg_hq : g • (⟨h • q.val, hhq⟩ : ↥A).val ∈ A := by simpa [mul_smul] using hghq
      have hdist := hσ₀.normHammingDist_lt (hc₁ (h • q.val) hhq) (hc₂ q.val q.property)
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin, div_lt_iff₀ hk_pos]
        at hdist
      have hfilt :
          (Finset.univ.filter fun x : Fin k ↦ (f g * f h) (q, x) ≠ f (g * h) (q, x)) =
            Finset.univ.filter fun x : Fin k ↦
              (σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (h • q.val)) *
                σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q.val)) x ≠
                σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (h • q.val) *
                  PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q.val) x :=
        Finset.filter_congr fun x _ ↦ by
          have hlhs : (f g * f h) (q, x) =
              (⟨g • (h • q.val), hg_hq⟩,
                (σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g (h • q.val)) *
                  σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq h q.val)) x) := by
            simp only [f, Equiv.Perm.mul_apply,
              elekSzaboTruncPerm_apply_of_mem ht A σ₀ h hhq x,
              elekSzaboTruncPerm_apply_of_mem ht A σ₀ g hg_hq]
          have hrhs : f (g * h) (q, x) =
              (⟨(g * h) • q.val, hghq⟩,
                σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq (g * h) q.val) x) :=
            elekSzaboTruncPerm_apply_of_mem ht A σ₀ (g * h) hghq x
          have hfst : (⟨g • (h • q.val), hg_hq⟩ : ↥A) = ⟨(g * h) • q.val, hghq⟩ :=
            Subtype.ext (mul_smul g h q.val).symm
          rw [hlhs, hrhs, hfst, PaperLib.Subgroup.cosetTransversalCocycle_mul ht.coe_eq g h q.val]
          simp
      exact (hfilt ▸ hdist).le
    have hcard_le : ((Finset.univ.filter G_gh).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
    exact (sum_le_card_mul _ hterm).trans
      ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring))
  have hbad :
      ∑ q ∈ Finset.univ.filter (fun q ↦ ¬ G_gh q), d q < (ε / 2) * ((A.card : ℝ) * (k : ℝ)) := by
    have hd_le (q : ↥A) : d q ≤ (k : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
    have hbad_sub :
        Finset.univ.filter (fun q : ↥A ↦ ¬ G_gh q) ⊆
          (Finset.univ.filter fun q : ↥A ↦ h • q.val ∉ A) ∪
            (Finset.univ.filter fun q : ↥A ↦ (g * h) • q.val ∉ A) := fun q hq ↦ by
      have hnot := (Finset.mem_filter.mp hq).2
      by_cases hh_mem : h • q.val ∈ A
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgh_mem ↦ hnot ⟨hh_mem, hgh_mem⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_mem⟩)
    have hle_nat :
        (Finset.univ.filter (fun q : ↥A ↦ ¬ G_gh q)).card ≤
          (A.filter fun q ↦ h • q ∉ A).card +
            (A.filter fun q ↦ (g * h) • q ∉ A).card := by
      calc
        (Finset.univ.filter (fun q : ↥A ↦ ¬ G_gh q)).card ≤
            ((Finset.univ.filter fun q : ↥A ↦ h • q.val ∉ A) ∪
              (Finset.univ.filter fun q : ↥A ↦ (g * h) • q.val ∉ A)).card :=
          Finset.card_le_card hbad_sub
        _ ≤ (Finset.univ.filter fun q : ↥A ↦ h • q.val ∉ A).card +
              (Finset.univ.filter fun q : ↥A ↦ (g * h) • q.val ∉ A).card :=
          Finset.card_union_le _ _
        _ = (A.filter fun q ↦ h • q ∉ A).card +
              (A.filter fun q ↦ (g * h) • q ∉ A).card := by
          rw [card_subtype_exit_eq, card_subtype_exit_eq]
    have hbad_card :
        ((Finset.univ.filter (fun q : ↥A ↦ ¬ G_gh q)).card : ℝ) < (ε / 2) * (A.card : ℝ) := by
      have hle_real :
          ((Finset.univ.filter (fun q : ↥A ↦ ¬ G_gh q)).card : ℝ) ≤
            ((A.filter fun q ↦ h • q ∉ A).card : ℝ) +
              ((A.filter fun q ↦ (g * h) • q ∉ A).card : ℝ) := by exact_mod_cast hle_nat
      have hlt_add := add_lt_add hh_exit hgh_exit
      linarith
    exact (sum_le_card_mul _ fun q _ ↦ hd_le q).trans_lt
      ((mul_lt_mul_of_pos_right hbad_card hk_pos).trans_eq (by ring))
  rw [hcard_Ω]; linarith

/-- **Elek–Szabó extension theorem**: if $N \trianglelefteq G$ is a normal sofic subgroup such that
the quotient group $G / N$ admits Følner sets (`TauCeti.HasFoelnerSets (G ⧸ N)`), then $G$ is
sofic. -/
theorem isSofic_of_normal_hasFoelnerSets_quotient.{u} {G : Type u} [Group G] (N : Subgroup G)
    [N.Normal] (hN : Group.IsSofic N) (hQ : TauCeti.HasFoelnerSets (G ⧸ N)) :
    Group.IsSofic G := by
  classical
  let t : G ⧸ N → G := PaperLib.Subgroup.normalizedCosetTransversal N
  have ht : PaperLib.Subgroup.IsNormalizedCosetTransversal N t :=
    PaperLib.Subgroup.isNormalizedCosetTransversal_normalizedCosetTransversal N
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hsmul_eq (g : G) (q : G ⧸ N) : g • q = π g * q := Quotient.inductionOn q fun _ ↦ rfl
  rw [Group.isSofic_iff_forall_exists_fintype_card_lt.{u, u}]
  intro F ε hε
  let F₂ : Finset G := insert 1 (F ∪ F.biUnion fun g ↦ F.image (g * ·))
  let K : Finset (G ⧸ N) := F₂.image fun g ↦ (π g)⁻¹
  obtain ⟨A, hAne, hAF⟩ := (TauCeti.hasFoelnerSets_iff (G := G ⧸ N)).mp hQ K (ε / 4) (by positivity)
  have hExit_lt {g : G} (hg : g ∈ F₂) :
      ((A.filter fun q ↦ g • q ∉ A).card : ℝ) < (ε / 4) * (A.card : ℝ) := by
    have hsub : A.filter (fun q ↦ g • q ∉ A) ⊆ ((π g)⁻¹ • A) ∆ A := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqA, hqNot⟩
      refine Finset.mem_symmDiff.mpr (Or.inr ⟨hqA, fun hmem ↦ hqNot ?_⟩)
      rcases Finset.mem_smul_finset.mp hmem with ⟨a, ha, rfl⟩
      simpa [hsmul_eq] using ha
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_lt
      (hAF (π g)⁻¹ (Finset.mem_image_of_mem _ hg))
  let F_N : Finset N := insert 1
    (F₂.biUnion fun g ↦ A.image (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g))
  obtain ⟨k, σ₀, hσ₀⟩ := (Group.isSofic_iff N).mp hN F_N (half_pos hε)
  rcases (Group.isSoficApprox_iff F_N (ε / 2) σ₀).mp hσ₀ with ⟨hk, hσ1, _, hfree⟩
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcard_Ω : (Fintype.card (↥A × Fin k) : ℝ) = (A.card : ℝ) * (k : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  have hΩ_pos : (0 : ℝ) < (Fintype.card (↥A × Fin k) : ℝ) := hcard_Ω ▸ mul_pos hA_pos hk_pos
  let f : G → Equiv.Perm (↥A × Fin k) := elekSzaboTruncPerm ht A σ₀
  refine ⟨↥A × Fin k, inferInstance, inferInstance,
    ⟨(⟨hAne.choose, hAne.choose_spec⟩, ⟨0, hk⟩)⟩, f, elekSzaboTruncPerm_one ht A hσ1,
    fun g hg h hh ↦ ?_, fun g hg hne ↦ ?_⟩
  · have hgF₂ : g ∈ F₂ := Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
    have hhF₂ : h ∈ F₂ := Finset.mem_insert_of_mem (Finset.mem_union_left _ hh)
    have hghF₂ : g * h ∈ F₂ := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hh⟩))
    exact elekSzaboTruncPerm_mul_filter_div_lt ht hAne hk hε hσ₀
      (fun q hq ↦ Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨g, hgF₂, Finset.mem_image_of_mem _ hq⟩))
      (fun q hq ↦ Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨h, hhF₂, Finset.mem_image_of_mem _ hq⟩))
      (hExit_lt hhF₂) (hExit_lt hghF₂)
  · rw [div_lt_iff₀ hΩ_pos, card_filter_prod_eq_sum, Nat.cast_sum]
    have hgF₂ : g ∈ F₂ := Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
    let c : ↥A → ℝ := fun q ↦
      ((Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)).card : ℝ)
    let P_g : ↥A → Prop := fun q ↦ g • q.val ∈ A
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥A) P_g c]
    have hgood : ∑ q ∈ Finset.univ.filter P_g, c q ≤ (ε / 2) * ((A.card : ℝ) * (k : ℝ)) := by
      have hterm (q : ↥A) (hq : q ∈ Finset.univ.filter P_g) : c q ≤ (ε / 2) * (k : ℝ) := by
        have hgq : g • q.val ∈ A := (Finset.mem_filter.mp hq).2
        by_cases hfix : g • q.val = q.val
        · have hc_mem :
              PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q.val ∈ F_N :=
            Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨g, hgF₂, Finset.mem_image_of_mem _ q.property⟩)
          have htr_lt :=
            hfree (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q.val) hc_mem
              (cosetTransversalCocycle_ne_one_of_smul_eq_self ht hne hfix)
          rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hk, div_lt_iff₀ hk_pos] at htr_lt
          have hfilt :
              (Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)) =
                Finset.univ.filter fun x : Fin k ↦
                  σ₀ (PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q.val) x = x :=
            Finset.filter_congr fun x _ ↦ by
              have hfst : (⟨g • q.val, hgq⟩ : ↥A) = q := Subtype.ext hfix
              simp only [f, elekSzaboTruncPerm_apply_of_mem ht A σ₀ g hgq x, hfst, Prod.mk.injEq,
                true_and]
          exact (hfilt ▸ htr_lt).le
        · have hempty : (Finset.univ.filter fun x : Fin k ↦ f g (q, x) = (q, x)) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hfix
              (congrArg Subtype.val (congrArg Prod.fst
                ((elekSzaboTruncPerm_apply_of_mem ht A σ₀ g hgq x).symm.trans
                  (Finset.mem_filter.mp hx).2)))
          have hcz : c q = 0 := by simp [c, hempty]
          rw [hcz]; positivity
      have hcard_le : ((Finset.univ.filter P_g).card : ℝ) ≤ (A.card : ℝ) :=
        Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
      exact (sum_le_card_mul _ hterm).trans
        ((mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring))
    have hbad :
        ∑ q ∈ Finset.univ.filter (fun q ↦ ¬ P_g q), c q < (ε / 4) * ((A.card : ℝ) * (k : ℝ)) := by
      have hc_le (q : ↥A) : c q ≤ (k : ℝ) :=
        Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
      have hbad_card :
          ((Finset.univ.filter (fun q : ↥A ↦ ¬ P_g q)).card : ℝ) < (ε / 4) * (A.card : ℝ) := by
        simpa only [P_g, card_subtype_exit_eq] using hExit_lt hgF₂
      exact (sum_le_card_mul _ fun q _ ↦ hc_le q).trans_lt
        ((mul_lt_mul_of_pos_right hbad_card hk_pos).trans_eq (by ring))
    have hpos_prod : 0 < (A.card : ℝ) * (k : ℝ) := mul_pos hA_pos hk_pos
    rw [hcard_Ω]; nlinarith

/-- If $N \trianglelefteq G$ is a normal sofic subgroup and $G / N$ is a discrete amenable group,
then $G$ is sofic. -/
theorem isSofic_of_normal_amenable_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [TopologicalSpace (G ⧸ N)] [IsTopologicalGroup (G ⧸ N)] [DiscreteTopology (G ⧸ N)]
    [TauCeti.Amenable (G ⧸ N)] (hN : Group.IsSofic N) : Group.IsSofic G :=
  isSofic_of_normal_hasFoelnerSets_quotient N hN TauCeti.Amenable.hasFoelnerSets

/-- Short-exact-sequence permanence under Følner quotients: in an exact sequence
$1 \to N \xrightarrow{i} G \xrightarrow{p} Q \to 1$ ($i$ injective, $p$ surjective,
$\mathrm{range}(i) = \ker(p)$) with $N$ sofic and $Q$ admitting Følner sets, $G$ is sofic. -/
theorem isSofic_of_shortExact_hasFoelnerSets {N G Q : Type*} [Group N] [Group G] [Group Q]
    {i : N →* G} {p : G →* Q} (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : i.range = p.ker) (hN : Group.IsSofic N) (hQ : TauCeti.HasFoelnerSets Q) :
    Group.IsSofic G :=
  isSofic_of_normal_hasFoelnerSets_quotient p.ker
    ((kerMulEquivOfShortExact hi hexact).symm.isSofic hN)
    ((QuotientGroup.quotientKerEquivOfSurjective p hp).hasFoelnerSets_iff.mpr hQ)

/-- Short-exact-sequence permanence under discrete amenable quotients: in an exact sequence
$1 \to N \xrightarrow{i} G \xrightarrow{p} Q \to 1$ with $N$ sofic and $Q$ discrete amenable, $G$
is sofic. -/
theorem isSofic_of_shortExact_amenable {N G Q : Type*} [Group N] [Group G] [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [DiscreteTopology Q] [TauCeti.Amenable Q]
    {i : N →* G} {p : G →* Q} (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : i.range = p.ker) (hN : Group.IsSofic N) : Group.IsSofic G :=
  isSofic_of_shortExact_hasFoelnerSets hi hp hexact hN TauCeti.Amenable.hasFoelnerSets

/-- Short-exact-sequence permanence under finite targets: if $i : N \to^* G$ is injective and
$\mathrm{range}(i) = \ker(p)$ for $p : G \to^* Q$ into a finite group $Q$ with $N$ sofic, then $G$
is sofic. -/
theorem isSofic_of_shortExact_finite {N G Q : Type*} [Group N] [Group G] [Group Q] [Finite Q]
    {i : N →* G} {p : G →* Q} (hi : Function.Injective i) (hexact : i.range = p.ker)
    (hN : Group.IsSofic N) : Group.IsSofic G := by
  have : p.ker.FiniteIndex := Subgroup.finiteIndex_ker p
  exact ((kerMulEquivOfShortExact hi hexact).symm.isSofic hN).of_finiteIndex

end FoelnerQuotientExtension

end Group

namespace SemidirectProduct

section SemidirectPermanence

/-- In any semidirect product $N \rtimes_\varphi H$ with $H$ finite, the canonical normal subgroup
$\mathrm{range}(\mathrm{inl}) \le N \rtimes_\varphi H$ has finite index. -/
instance finiteIndex_range_inl {N H : Type*} [Group N] [Group H] [Finite H]
    (φ : H →* MulAut N) :
    (SemidirectProduct.inl : N →* N ⋊[φ] H).range.FiniteIndex := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  exact Subgroup.finiteIndex_ker SemidirectProduct.rightHom

/-- In any semidirect product $N \rtimes_\varphi H$, the canonical subgroups
$\mathrm{range}(\mathrm{inl})$ and $\mathrm{range}(\mathrm{inr})$ intersect trivially. -/
theorem disjoint_range_inl_range_inr {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    Disjoint (SemidirectProduct.inl : N →* N ⋊[φ] H).range
      (SemidirectProduct.inr : H →* N ⋊[φ] H).range := by
  rw [Subgroup.disjoint_def]
  rintro x ⟨n, rfl⟩ ⟨h, hh⟩
  have h1 : h = 1 := by
    simpa using congrArg (SemidirectProduct.rightHom : N ⋊[φ] H →* H) hh
  subst h1
  simpa using hh.symm

/-- For any sofic group $N$, any group $H$ admitting Følner sets, and any action
$\varphi : H \to^* \mathrm{MulAut}(N)$, the semidirect product $N \rtimes_\varphi H$ is sofic. -/
theorem isSofic_of_hasFoelnerSets {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
    (hN : Group.IsSofic N) (hH : TauCeti.HasFoelnerSets H) : Group.IsSofic (N ⋊[φ] H) :=
  Group.isSofic_of_shortExact_hasFoelnerSets SemidirectProduct.inl_injective
    SemidirectProduct.rightHom_surjective SemidirectProduct.range_inl_eq_ker_rightHom hN hH

/-- For any sofic group $N$, any discrete amenable group $H$, and any action
$\varphi : H \to^* \mathrm{MulAut}(N)$, the semidirect product $N \rtimes_\varphi H$ is sofic. -/
theorem isSofic_of_amenable {N H : Type*} [Group N] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [DiscreteTopology H] [TauCeti.Amenable H] (φ : H →* MulAut N)
    (hN : Group.IsSofic N) : Group.IsSofic (N ⋊[φ] H) :=
  isSofic_of_hasFoelnerSets φ hN TauCeti.Amenable.hasFoelnerSets

/-- The semidirect product $N \rtimes_\varphi H$ of a sofic group $N$ by a finite group $H$ is
sofic. -/
theorem isSofic {N H : Type*} [Group N] [Group H] [Finite H] (φ : H →* MulAut N)
    (hN : Group.IsSofic N) : Group.IsSofic (N ⋊[φ] H) :=
  Group.isSofic_of_shortExact_finite SemidirectProduct.inl_injective
    SemidirectProduct.range_inl_eq_ker_rightHom hN

/-- Typeclass instance witnessing soficity of $N \rtimes_\varphi H$ when $N$ is sofic and $H$ is
finite. -/
instance instIsSoficOfFinite {N H : Type*} [Group N] [Group H] [Group.IsSofic N] [Finite H]
    (φ : H →* MulAut N) : Group.IsSofic (N ⋊[φ] H) :=
  isSofic φ inferInstance

end SemidirectPermanence

end SemidirectProduct

namespace Group

section AmenableAndCommutative

/-- **Gromov–Weiss theorem** (Følner formulation): every group admitting Følner sets is sofic. -/
theorem isSofic_of_hasFoelnerSets {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G) :
    Group.IsSofic G :=
  isSofic_of_normal_hasFoelnerSets_quotient (⊥ : Subgroup G) inferInstance
    ((QuotientGroup.quotientBot (G := G)).hasFoelnerSets_iff.mpr hG)

/-- **Gromov–Weiss theorem** (amenable formulation): every discrete amenable group is sofic. -/
theorem isSofic_of_amenable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] [TauCeti.Amenable G] : Group.IsSofic G :=
  isSofic_of_hasFoelnerSets TauCeti.Amenable.hasFoelnerSets

/-- Every commutative group is discrete amenable and therefore an instance of `Group.IsSofic`. -/
instance (priority := 100) instIsSoficOfCommGroup (G : Type*) [CommGroup G] : Group.IsSofic G := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact isSofic_of_amenable G

/-- The infinite cyclic group `Multiplicative ℤ` is sofic. -/
theorem isSofic_multiplicative_int : Group.IsSofic (Multiplicative ℤ) :=
  inferInstance

/-- The divisible rational additive group `Multiplicative ℚ` is sofic. -/
theorem isSofic_multiplicative_rat : Group.IsSofic (Multiplicative ℚ) :=
  inferInstance

end AmenableAndCommutative

/-! ### Strict class separation (`thm:elek-szabo-extension-and-amenable`(4)) -/

section ClassSeparation

/-- The direct product $\mathbb{Q}_{\mathrm{mult}} \times F_2$ of the divisible commutative group
`Multiplicative ℚ` and the non-abelian free group `FreeGroup (Fin 2)` is sofic. -/
theorem isSofic_prod_multiplicative_rat_freeGroup_fin_two :
    Group.IsSofic (Multiplicative ℚ × FreeGroup (Fin 2)) :=
  inferInstance

/-- Equipped with the discrete topology, $\mathbb{Q}_{\mathrm{mult}} \times F_2$ is not amenable. -/
theorem not_amenable_prod_multiplicative_rat_freeGroup_fin_two
    {t : TopologicalSpace (Multiplicative ℚ × FreeGroup (Fin 2))}
    [htg : @IsTopologicalGroup (Multiplicative ℚ × FreeGroup (Fin 2)) t inferInstance]
    [hd : @DiscreteTopology (Multiplicative ℚ × FreeGroup (Fin 2)) t] :
    ¬ @TauCeti.Amenable (Multiplicative ℚ × FreeGroup (Fin 2)) inferInstance t htg := by
  let : TopologicalSpace (Multiplicative ℚ × FreeGroup (Fin 2)) := t
  intro hA
  let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  let π₂ : (Multiplicative ℚ × FreeGroup (Fin 2)) →ₜ* FreeGroup (Fin 2) :=
    ⟨MonoidHom.snd _ _, continuous_of_discreteTopology⟩
  exact TauCeti.not_amenable_freeGroup
    (@TauCeti.Amenable.of_denseRange _ _ _ t htg _ _ _ hA π₂ Prod.snd_surjective.denseRange)

/-- The direct product $\mathbb{Q}_{\mathrm{mult}} \times F_2$ is not residually finite because its
factor `Multiplicative ℚ` is divisible and nontrivial. -/
theorem not_residuallyFinite_prod_multiplicative_rat_freeGroup_fin_two :
    ¬ Group.ResiduallyFinite (Multiplicative ℚ × FreeGroup (Fin 2)) := by
  intro hRF
  refine Group.not_residuallyFinite_multiplicative_rat
    (Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun q hq ↦ ?_)
  have h1 : (q, (1 : FreeGroup (Fin 2))) = 1 :=
    Group.eq_one_of_forall_finiteIndexNormalSubgroup (q, (1 : FreeGroup (Fin 2))) fun K ↦ by
      have hmem := hq (K.comap (MonoidHom.inl (Multiplicative ℚ) (FreeGroup (Fin 2))))
      rwa [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff,
        FiniteIndexNormalSubgroup.toSubgroup_comap, Subgroup.mem_comap,
        FiniteIndexNormalSubgroup.mem_toSubgroup_iff] at hmem
  exact congrArg Prod.fst h1

/-- **Class separation witness**: there exists a discrete topological group that is sofic yet
neither amenable nor residually finite. -/
theorem exists_isSofic_not_amenable_not_residuallyFinite :
    ∃ (G : Type) (instG : Group G) (instTop : TopologicalSpace G)
      (instTopGrp : @IsTopologicalGroup G instTop instG),
      @DiscreteTopology G instTop ∧
        @Group.IsSofic G instG ∧
        ¬ @TauCeti.Amenable G instG instTop instTopGrp ∧
        ¬ @Group.ResiduallyFinite G instG := by
  let G : Type := Multiplicative ℚ × FreeGroup (Fin 2)
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    isSofic_prod_multiplicative_rat_freeGroup_fin_two,
    not_amenable_prod_multiplicative_rat_freeGroup_fin_two,
    not_residuallyFinite_prod_multiplicative_rat_freeGroup_fin_two⟩

end ClassSeparation

end Group
