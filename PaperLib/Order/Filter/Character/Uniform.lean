module

public import PaperLib.Order.Filter.Character.Defs
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.SetTheory.Cardinal.IndependentFamily
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Uniform Filters, Pospíšil's Theorem, and $\mathfrak{p} \le \mathfrak{u}$

This module develops proper uniform filters and uniform ultrafilters
(`PaperLib.Filter.IsProperUniform`, `PaperLib.Ultrafilter.IsUniform`), establishes Pospíšil's
theorem producing a uniform ultrafilter of maximal character $2^{\#\alpha}$ on every infinite type
$\alpha$, proves the transfinite diagonalization lower bound $\#\alpha < \chi(\mathcal{U})$ for
every uniform ultrafilter $\mathcal{U}$ on an infinite type, introduces the countable ultrafilter
character spectrum $\mathrm{Sp}_\chi(\omega)$ (`PaperLib.Ultrafilter.characterSpectrum`), the
ultrafilter number $\mathfrak{u}$ (`PaperLib.Cardinal.ultrafilterNumber`), and the
pseudointersection number $\mathfrak{p}$ (`PaperLib.Cardinal.pseudointersectionNumber`), shows
actual-inclusion and almost-inclusion ($\subseteq^*$) bases give the same character for free
filters on $\mathbb{N}$, and proves $\aleph_1 \le \mathfrak{p} \le \mathfrak{u} \le \mathfrak{c}$.

## Main definitions

- `PaperLib.Filter.IsProperUniform`, `PaperLib.Ultrafilter.IsUniform`: proper uniform filters and
  uniform ultrafilters whose every member has full cardinality $\#\alpha$.
- `PaperLib.Ultrafilter.characterSpectrum`, `PaperLib.Cardinal.ultrafilterNumber`,
  `PaperLib.Filter.IsAlmostBaseFor`, `PaperLib.Set.HasStrongFiniteIntersection`,
  `PaperLib.Set.IsPseudointersection`, `PaperLib.Cardinal.pseudointersectionNumber`: character
  spectrum $\mathrm{Sp}_\chi(\alpha)$, ultrafilter number $\mathfrak{u}$, mod-finite filter
  bases, SFIP, pseudointersections, and pseudointersection number $\mathfrak{p}$.

## Main results

- `PaperLib.Ultrafilter.isUniform_coe_iff`, `PaperLib.Ultrafilter.IsUniform.isFree`,
  `PaperLib.Ultrafilter.isUniform_iff_isFree`: compatibility and equivalence with freeness on
  countably infinite carriers.
- `PaperLib.Ultrafilter.exists_isUniform_character_eq_two_pow`,
  `PaperLib.Cardinal.exists_isUniform_ultrafilter_character_eq_two_pow`: Pospíšil's theorem
  producing a uniform ultrafilter of character $2^{\#\alpha}$ on any infinite type $\alpha$ (and
  $2^\mu$ on $\mu.\mathrm{ord}.\mathrm{ToType}$).
- `PaperLib.Ultrafilter.IsUniform.lt_character`,
  `PaperLib.Cardinal.lt_character_of_isUniform_ord`: strict lower bound
  $\#\alpha < \chi(\mathcal{U})$ for every uniform ultrafilter on an infinite type $\alpha$.
- `PaperLib.Filter.IsFree.character_eq_sInf_isAlmostBaseFor`,
  `PaperLib.Cardinal.aleph_one_le_pseudointersectionNumber`,
  `PaperLib.Cardinal.pseudointersectionNumber_le_ultrafilterNumber`,
  `PaperLib.Cardinal.ultrafilterNumber_le_continuum`,
  `PaperLib.Cardinal.continuum_mem_characterSpectrum_nat`: equivalence of inclusion and mod-finite
  bases on $\mathbb{N}$ and $\aleph_1 \le \mathfrak{p} \le \mathfrak{u} \le \mathfrak{c}$.
- `PaperLib.Filter.isProperUniform_cofinite_nat`, `PaperLib.Filter.character_cofinite_nat`,
  `PaperLib.Filter.isProperUniform_principal_compl_singleton_and_not_isFree_nat`,
  `PaperLib.Ultrafilter.not_isUniform_pure_nat`: positive and negative witnesses on $\mathbb{N}$.

## References

- B. Pospíšil, *Remark on Bicompact Spaces*, Annals of Mathematics **38** (1937), no. 4,
  845–846, DOI `10.2307/1968840`.
- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974,
  DOI `10.1007/978-3-642-65780-1`, ISBN `3-540-06604-7`.
- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*, A K Peters, 1995,
  DOI `10.1201/9781439863466`, ISBN `1-56881-044-X`.
- T. Jech, *Set Theory*, 3rd ed., Springer, 2003, DOI `10.1007/3-540-44761-x`,
  ISBN `978-3-540-44085-7`.
- E. K. van Douwen, *The Integers and Topology*, in *Handbook of Set-Theoretic Topology*,
  North-Holland, 1984, DOI `10.1016/b978-0-444-86580-9.50006-9`.
- A. Blass, *Combinatorial Cardinal Characteristics of the Continuum*, in *Handbook of Set Theory*,
  Springer, 2010, DOI `10.1007/978-1-4020-5764-9_7`.
* Jerzy Kcakol, *Ultrafilter characters and local $π$-bases*, arXiv:2610.12612 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Cardinal Set Filter

universe u

namespace PaperLib

namespace Filter

section UniformFilters

/-- A filter $F$ on $\alpha$ is *proper uniform* if it is proper (`F.NeBot`) and every member of
$F$ has the full cardinality $\#\alpha$. -/
@[expose]
def IsProperUniform {α : Type u} (F : _root_.Filter α) : Prop :=
  F.NeBot ∧ ∀ A ∈ F, #A = #α

/-- Definitional unfolding of `PaperLib.Filter.IsProperUniform`. -/
lemma isProperUniform_def {α : Type u} (F : _root_.Filter α) :
    IsProperUniform F = (F.NeBot ∧ ∀ A ∈ F, #A = #α) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Filter.IsProperUniform`. -/
@[grind =]
lemma isProperUniform_iff {α : Type u} {F : _root_.Filter α} :
    IsProperUniform F ↔ F.NeBot ∧ ∀ A ∈ F, #A = #α :=
  Iff.rfl

lemma IsProperUniform.neBot {α : Type u} {F : _root_.Filter α} (hF : IsProperUniform F) :
    F.NeBot :=
  hF.1

lemma IsProperUniform.card_eq {α : Type u} {F : _root_.Filter α} (hF : IsProperUniform F)
    {A : _root_.Set α} (hA : A ∈ F) : #A = #α :=
  hF.2 A hA

/-- Equivalence transport for `PaperLib.Filter.IsProperUniform`. -/
theorem isProperUniform_map_equiv {α β : Type u} (e : α ≃ β) {F : _root_.Filter α} :
    IsProperUniform (_root_.Filter.map e F) ↔ IsProperUniform F := by
  refine ⟨fun ⟨hne, hcard⟩ ↦ ⟨?_, fun A hA ↦ ?_⟩, fun ⟨hne, hcard⟩ ↦ ⟨?_, fun B hB ↦ ?_⟩⟩
  · exact _root_.Filter.neBot_iff.mpr fun h ↦ hne.ne (by rw [h, _root_.Filter.map_bot])
  · have himg : e '' A ∈ _root_.Filter.map e F := _root_.Filter.image_mem_map hA
    rw [← Cardinal.mk_image_eq e.injective (s := A), hcard (e '' A) himg, Cardinal.mk_congr e]
  · exact @_root_.Filter.map_neBot _ _ F e hne
  · have himg : e '' (e ⁻¹' B) = B := e.image_preimage B
    rw [← himg, Cardinal.mk_image_eq e.injective, ← Cardinal.mk_congr e]
    exact hcard (e ⁻¹' B) hB

end UniformFilters

end Filter

namespace Ultrafilter

section UniformUltrafilters

/-- An ultrafilter $U$ on $\alpha$ is *uniform* if every member of $U$ has cardinality $\#\alpha$.
-/
@[expose]
def IsUniform {α : Type u} (U : _root_.Ultrafilter α) : Prop :=
  ∀ A ∈ U, #A = #α

/-- Definitional unfolding of `PaperLib.Ultrafilter.IsUniform`. -/
lemma isUniform_def {α : Type u} (U : _root_.Ultrafilter α) :
    IsUniform U = (∀ A ∈ U, #A = #α) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Ultrafilter.IsUniform`. -/
@[grind =]
lemma isUniform_iff {α : Type u} {U : _root_.Ultrafilter α} :
    IsUniform U ↔ ∀ A ∈ U, #A = #α :=
  Iff.rfl

/-- Compatibility between `PaperLib.Filter.IsProperUniform` and `PaperLib.Ultrafilter.IsUniform`. -/
theorem isUniform_coe_iff {α : Type u} {U : _root_.Ultrafilter α} :
    Filter.IsProperUniform (U : _root_.Filter α) ↔ IsUniform U :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨U.neBot, h⟩⟩

lemma IsUniform.card_eq {α : Type u} {U : _root_.Ultrafilter α} (hU : IsUniform U)
    {A : _root_.Set α} (hA : A ∈ U) : #A = #α :=
  hU A hA

/-- Equivalence transport for `PaperLib.Ultrafilter.IsUniform`. -/
theorem isUniform_map_equiv {α β : Type u} (e : α ≃ β) {U : _root_.Ultrafilter α} :
    IsUniform (U.map e) ↔ IsUniform U := by
  rw [← isUniform_coe_iff, _root_.Ultrafilter.coe_map, Filter.isProperUniform_map_equiv,
    isUniform_coe_iff]

/-- Every uniform ultrafilter on an infinite type is free. -/
theorem IsUniform.isFree {α : Type u} [Infinite α] {U : _root_.Ultrafilter α}
    (hU : IsUniform U) : U.IsFree := by
  rw [_root_.Ultrafilter.isFree_iff_notMem_of_finite]
  intro s hs hsmem
  have hlt : #s < #α := (mk_lt_aleph0_iff.mpr hs).trans_le (Cardinal.aleph0_le_mk α)
  exact hlt.ne (hU s hsmem)

/-- On any countably infinite type $\alpha$, an ultrafilter is uniform if and only if it is free. -/
theorem isUniform_iff_isFree {α : Type u} [Infinite α] [Countable α] {U : _root_.Ultrafilter α} :
    IsUniform U ↔ U.IsFree := by
  refine ⟨IsUniform.isFree, fun hU A hA ↦ le_antisymm (Cardinal.mk_set_le A) ?_⟩
  have hinf : A.Infinite := fun hfin ↦ by
    have hAc : Aᶜ ∈ U := (_root_.Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU A hfin
    exact U.empty_notMem (_root_.Set.inter_compl_self A ▸ _root_.Filter.inter_mem hA hAc)
  have hAle : Cardinal.aleph0 ≤ #A := Cardinal.infinite_iff.mp hinf.to_subtype
  exact Cardinal.mk_le_aleph0.trans hAle

/-- Bijection invariance of ultrafilter character: $\chi(e_*(U)) = \chi(U)$. -/
theorem character_map_equiv {α β : Type u} (e : α ≃ β) (U : _root_.Ultrafilter α) :
    character (U.map e) = character U := by
  rw [character_def, character_def, _root_.Ultrafilter.coe_map]
  exact Filter.character_congr_of_equiv e (U : _root_.Filter α)

end UniformUltrafilters

section PospisilTheorem

private lemma mk_biUnion_lt_of_finite {α : Type u} [Infinite α] {S : Finset (_root_.Set α)}
    (hS : ∀ X ∈ S, #X < #α) : #(⋃ X ∈ S, X : _root_.Set α) < #α := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, _root_.Set.iUnion_of_empty, _root_.Set.iUnion_empty,
      Cardinal.mk_eq_zero]
    exact pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero α)
  | insert A T _ ih =>
    have hA : #A < #α := hS A (Finset.mem_insert_self A T)
    have hT : #(⋃ X ∈ T, X : _root_.Set α) < #α :=
      ih fun X hXT ↦ hS X (Finset.mem_insert_of_mem hXT)
    have hEq : (⋃ X ∈ insert A T, X : _root_.Set α) = A ∪ ⋃ X ∈ T, X := by
      ext x
      simp [Finset.mem_insert]
    rw [hEq]
    exact (Cardinal.mk_union_le A _).trans_lt
      (Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp ‹Infinite α›) hA hT)

/-- **Pospíšil's Theorem (Type Form)**: on every infinite type $\alpha$, there exists a uniform
ultrafilter $\mathcal{U}$ on $\alpha$ of maximal character $\chi(\mathcal{U}) = 2^{\#\alpha}$. -/
theorem exists_isUniform_character_eq_two_pow (α : Type u) [Infinite α] :
    ∃ U : _root_.Ultrafilter α, IsUniform U ∧ character U = 2 ^ #α := by
  classical
  obtain ⟨ℐ, hℐ_ind, hℐ_card⟩ := _root_.Set.exists_isIndependentFamily_card_two_pow α
  let 𝒮 : _root_.Set (_root_.Set α) :=
    ℐ ∪ {X : _root_.Set α | #(Xᶜ : _root_.Set α) < #α} ∪
      {(⋂ J ∈ 𝒥, J)ᶜ | (𝒥 : _root_.Set (_root_.Set α)) (_ : 𝒥 ⊆ ℐ ∧ 𝒥.Countable ∧ 𝒥.Infinite)}
  let F : _root_.Filter α := _root_.Filter.generate 𝒮
  have hF_neBot : F.NeBot := by
    rw [_root_.Filter.neBot_iff]
    intro hbot
    obtain ⟨t, htsub, htfin, htempty⟩ :=
      _root_.Filter.mem_generate_iff.mp (_root_.Filter.empty_mem_iff_bot.mpr hbot)
    let T : Finset (_root_.Set α) := htfin.toFinset
    let T₁ : Finset (_root_.Set α) := T.filter (· ∈ ℐ)
    let T₂ : Finset (_root_.Set α) := T.filter (fun X ↦ X ∉ ℐ ∧ #(Xᶜ : _root_.Set α) < #α)
    let T₃ : Finset (_root_.Set α) := T.filter (fun X ↦ X ∉ ℐ ∧ ¬ #(Xᶜ : _root_.Set α) < #α)
    have hT₃_ex : ∀ X : T₃, ∃ 𝒥 : _root_.Set (_root_.Set α),
        (𝒥 ⊆ ℐ ∧ 𝒥.Countable ∧ 𝒥.Infinite) ∧ (⋂ J ∈ 𝒥, J)ᶜ = X.val := by
      intro X
      have hXT : X.val ∈ t := htfin.mem_toFinset.mp (Finset.mem_filter.mp X.property).1
      have hXS : X.val ∈ 𝒮 := htsub hXT
      have hProp := (Finset.mem_filter.mp X.property).2
      rcases hXS with (hI | hc) | ⟨𝒥, h𝒥, hEq⟩
      · exact (hProp.1 hI).elim
      · exact (hProp.2 hc).elim
      · exact ⟨𝒥, h𝒥, hEq⟩
    choose 𝒥fam h𝒥_prop h𝒥_eq using hT₃_ex
    have hg_ex : ∀ X : T₃, ∃ J ∈ 𝒥fam X, J ∉ T₁ := by
      intro X
      exact ((h𝒥_prop X).2.2.sdiff T₁.finite_toSet).nonempty
    choose g hg_mem hg_notMem using hg_ex
    let B : Finset (_root_.Set α) := T₃.attach.image g
    have hT₁_sub : (T₁ : _root_.Set (_root_.Set α)) ⊆ ℐ := fun X hX ↦ (Finset.mem_filter.mp hX).2
    have hB_sub : (B : _root_.Set (_root_.Set α)) ⊆ ℐ := by
      rintro J hJ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨X, -, rfl⟩
      exact (h𝒥_prop X).1 (hg_mem X)
    have hDisj : Disjoint T₁ B := by
      rw [Finset.disjoint_right]
      intro J hJB hJT₁
      rcases Finset.mem_image.mp hJB with ⟨X, -, rfl⟩
      exact hg_notMem X hJT₁
    let A : _root_.Set α := (⋂ X ∈ T₁, X) ∩ (⋂ J ∈ B, Jᶜ)
    have hA_card : #A = #α := hℐ_ind T₁ B hT₁_sub hB_sub hDisj
    let R : _root_.Set α := ⋃ X ∈ T₂, (Xᶜ : _root_.Set α)
    have hR_card : #R < #α := by
      have hsub : ∀ X ∈ T₂, #(Xᶜ : _root_.Set α) < #α := fun X hX ↦ (Finset.mem_filter.mp hX).2.2
      simpa only [R] using mk_biUnion_lt_of_finite (S := T₂.image compl) (by
        intro Y hY
        rcases Finset.mem_image.mp hY with ⟨X, hXT₂, rfl⟩
        exact hsub X hXT₂) |>.trans_le' (Cardinal.mk_le_mk_of_subset fun x hx ↦ by
          rcases _root_.Set.mem_iUnion₂.mp hx with ⟨X, hXT₂, hxX⟩
          exact _root_.Set.mem_iUnion₂.mpr ⟨Xᶜ, Finset.mem_image_of_mem compl hXT₂, hxX⟩)
    have hAR_ne : (A \ R).Nonempty := by
      by_contra hEmpty
      rw [_root_.Set.not_nonempty_iff_eq_empty, _root_.Set.sdiff_eq_empty] at hEmpty
      have hle : #α ≤ #R := hA_card ▸ Cardinal.mk_le_mk_of_subset hEmpty
      exact hle.not_gt hR_card
    obtain ⟨x, hxA, hxR⟩ := hAR_ne
    have hxt : x ∈ ⋂₀ t := by
      intro X hXt
      have hXT : X ∈ T := htfin.mem_toFinset.mpr hXt
      by_cases hX₁ : X ∈ ℐ
      · exact _root_.Set.mem_iInter₂.mp hxA.1 X (Finset.mem_filter.mpr ⟨hXT, hX₁⟩)
      · by_cases hX₂ : #(Xᶜ : _root_.Set α) < #α
        · have hXT₂ : X ∈ T₂ := Finset.mem_filter.mpr ⟨hXT, hX₁, hX₂⟩
          by_contra hxXc
          exact hxR (_root_.Set.mem_iUnion₂.mpr ⟨X, hXT₂, hxXc⟩)
        · have hXT₃ : X ∈ T₃ := Finset.mem_filter.mpr ⟨hXT, hX₁, hX₂⟩
          let X' : T₃ := ⟨X, hXT₃⟩
          have hgB : g X' ∈ B := Finset.mem_image_of_mem g (Finset.mem_attach T₃ X')
          have hxg : x ∉ g X' := _root_.Set.mem_iInter₂.mp hxA.2 (g X') hgB
          change x ∈ X'.val
          rw [← h𝒥_eq X']
          intro hxinter
          exact hxg (_root_.Set.mem_iInter₂.mp hxinter (g X') (hg_mem X'))
    exact htempty hxt
  obtain ⟨U, hUF⟩ := _root_.Ultrafilter.exists_le F
  have hU_unif : IsUniform U := by
    intro A hAU
    refine le_antisymm (Cardinal.mk_set_le A) ?_
    by_contra! hAlt
    have hAcS : Aᶜ ∈ 𝒮 :=
      Or.inl (Or.inr (show #((Aᶜ)ᶜ : _root_.Set α) < #α by simpa only [compl_compl] using hAlt))
    have hAcU : Aᶜ ∈ U := hUF (_root_.Filter.mem_generate_of_mem hAcS)
    exact U.empty_notMem (_root_.Set.inter_compl_self A ▸ _root_.Filter.inter_mem hAU hAcU)
  refine ⟨U, hU_unif, le_antisymm (Filter.character_le_two_pow_mk (U : _root_.Filter α)) ?_⟩
  by_contra! hlt
  obtain ⟨ℬ, hℬ_base, hℬ_card⟩ := Filter.exists_isBaseFor_character (U : _root_.Filter α)
  have hℬ_lt : #ℬ < (2 : Cardinal.{u}) ^ #α :=
    (le_max_right Cardinal.aleph0 #ℬ).trans_lt (hℬ_card.trans_lt hlt)
  have hI_mem : ∀ I : ↥ℐ, ∃ B : ↥ℬ, B.val ⊆ I.val := fun I ↦ by
    have hIU : I.val ∈ U := hUF (_root_.Filter.mem_generate_of_mem (Or.inl (Or.inl I.property)))
    obtain ⟨B, hBℬ, hBI⟩ := hℬ_base.2 I.val hIU
    exact ⟨⟨B, hBℬ⟩, hBI⟩
  choose f hf using hI_mem
  have hinf_fiber : ∃ b : ↥ℬ, (f ⁻¹' {b}).Infinite := by
    by_contra! hfin
    have hsum : #↥ℐ = Cardinal.sum (fun b : ↥ℬ ↦ #(f ⁻¹' {b})) := by
      have hEq : ↥ℐ ≃ Σ b : ↥ℬ, (f ⁻¹' {b}) :=
        { toFun := fun I ↦ ⟨f I, ⟨I, rfl⟩⟩
          invFun := fun ⟨_, I⟩ ↦ I.val
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
      rw [Cardinal.mk_congr hEq, Cardinal.mk_sigma]
    have hiSup : (⨆ b : ↥ℬ, #(f ⁻¹' {b})) ≤ Cardinal.aleph0 := by
      refine ciSup_le' fun b ↦ ?_
      have : Finite (f ⁻¹' {b}) := hfin b
      exact (mk_lt_aleph0 _).le
    have hcard_le : #↥ℐ ≤ max Cardinal.aleph0 #ℬ := by
      calc #↥ℐ = Cardinal.sum (fun b : ↥ℬ ↦ #(f ⁻¹' {b})) := hsum
        _ ≤ #↥ℬ * ⨆ b : ↥ℬ, #(f ⁻¹' {b}) := Cardinal.sum_le_mk_mul_iSup _
        _ ≤ #↥ℬ * Cardinal.aleph0 := mul_le_mul_right hiSup #↥ℬ
        _ ≤ max Cardinal.aleph0 #ℬ * max Cardinal.aleph0 #ℬ :=
            mul_le_mul' (le_max_right _ _) (le_max_left _ _)
        _ = max Cardinal.aleph0 #ℬ := Cardinal.mul_eq_self (le_max_left _ _)
    have hmax_lt : max Cardinal.aleph0 #ℬ < (2 : Cardinal.{u}) ^ #α := by
      refine max_lt ?_ hℬ_lt
      exact Cardinal.aleph0_lt_continuum.trans_le
        (Cardinal.two_power_aleph0 ▸ Cardinal.power_le_power_left two_ne_zero
          (Cardinal.aleph0_le_mk α))
    exact (hℐ_card.symm.trans_le hcard_le).not_gt hmax_lt
  obtain ⟨b, hb_inf⟩ := hinf_fiber
  let e : ℕ ↪ (f ⁻¹' {b}) := hb_inf.natEmbedding
  let 𝒥 : _root_.Set (_root_.Set α) := _root_.Set.range (fun n : ℕ ↦ (e n).val.val)
  have h𝒥_sub : 𝒥 ⊆ ℐ := by
    rintro _ ⟨n, rfl⟩
    exact (e n).val.property
  have h𝒥_cnt : 𝒥.Countable := _root_.Set.countable_range _
  have h𝒥_inf : 𝒥.Infinite := _root_.Set.infinite_range_of_injective fun m n hmn ↦
    e.injective (Subtype.ext (Subtype.ext hmn))
  have hc_mem : (⋂ J ∈ 𝒥, J)ᶜ ∈ U :=
    hUF (_root_.Filter.mem_generate_of_mem (Or.inr ⟨𝒥, ⟨h𝒥_sub, h𝒥_cnt, h𝒥_inf⟩, rfl⟩))
  have hb_mem : b.val ∈ U := hℬ_base.1 b.property
  have hsub_inter : b.val ⊆ ⋂ J ∈ 𝒥, J := by
    intro x hxb
    refine _root_.Set.mem_iInter₂.mpr fun J hJ𝒥 ↦ ?_
    rcases hJ𝒥 with ⟨n, rfl⟩
    have hfb : f (e n).val = b := (e n).property
    exact (hfb ▸ hf (e n).val) hxb
  have hbot : (∅ : _root_.Set α) ∈ U := by
    refine _root_.Filter.mem_of_superset (_root_.Filter.inter_mem hb_mem hc_mem)
      fun x ⟨hxb, hxc⟩ ↦ ?_
    exact hxc (hsub_inter hxb)
  exact U.empty_notMem hbot

end PospisilTheorem

end Ultrafilter

/-- **Pospíšil's Theorem (Cardinal Form)**: for every infinite cardinal $\mu \ge \aleph_0$, there
exists a uniform ultrafilter on $\mu.\mathrm{ord}.\mathrm{ToType}$ of character $2^\mu$. -/
theorem Cardinal.exists_isUniform_ultrafilter_character_eq_two_pow
    {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) :
    ∃ U : _root_.Ultrafilter μ.ord.ToType,
      Ultrafilter.IsUniform U ∧ Ultrafilter.character U = 2 ^ μ := by
  have : Infinite μ.ord.ToType := Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_ord_toType])
  obtain ⟨U, hU, hchar⟩ := Ultrafilter.exists_isUniform_character_eq_two_pow μ.ord.ToType
  exact ⟨U, hU, by rwa [Cardinal.mk_ord_toType] at hchar⟩

namespace Ultrafilter

/-- Every infinite type admits at least one uniform ultrafilter. -/
theorem exists_isUniform (α : Type u) [Infinite α] : ∃ U : _root_.Ultrafilter α, IsUniform U :=
  let ⟨U, hU, _⟩ := exists_isUniform_character_eq_two_pow α
  ⟨U, hU⟩

section CharacterLowerBound

private lemma card_Iio_toType_lt (c : Cardinal.{u}) (i : c.ord.ToType) :
    #(_root_.Set.Iio i) < c := by
  let o : Ordinal.{u} := i.toOrd.val
  have ho_lt : o < c.ord := i.toOrd.property
  let φ : _root_.Set.Iio i → o.ToType := fun j ↦
    Ordinal.ToType.mk ⟨j.val.toOrd.val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr j.property⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h
    have h1 := congrArg (fun x ↦ (Ordinal.ToType.mk.symm x).val) h
    simp only [φ, OrderIso.symm_apply_apply] at h1
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))
  exact (Cardinal.mk_le_of_injective hφ_inj).trans_lt <| by
    rw [Cardinal.mk_toType]
    exact Cardinal.lt_ord.mp ho_lt

private lemma exists_pair_sdiff_lt_card {α : Type u} [Infinite α] {B F : _root_.Set α}
    (hB : #B = #α) (hF : #F < #α) :
    ∃ p : α × α, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ∉ F ∧ p.2 ∉ F ∧ p.1 ≠ p.2 := by
  classical
  have hdiff_nontriv : (B \ F).Nontrivial := by
    by_contra hnot
    have hsub : (B \ F).Subsingleton := _root_.Set.not_nontrivial_iff.mp hnot
    have hdiff_lt : #(B \ F : _root_.Set α) < #α :=
      (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub).trans_lt
        (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk α))
    have hunion : B ⊆ (B \ F) ∪ F := fun x hx ↦
      (em (x ∈ F)).elim Or.inr fun hxn ↦ Or.inl ⟨hx, hxn⟩
    have hB_lt : #B < #α :=
      (Cardinal.mk_le_mk_of_subset hunion).trans_lt <|
        (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp ‹Infinite α›) hdiff_lt hF)
    exact hB_lt.ne hB
  obtain ⟨x, ⟨hxB, hxF⟩, y, ⟨hyB, hyF⟩, hxy⟩ := hdiff_nontriv
  exact ⟨(x, y), hxB, hyB, hxF, hyF, hxy⟩

/-- **Uniform Ultrafilter Character Lower Bound**: every uniform ultrafilter $\mathcal{U}$ on an
infinite type $\alpha$ has character strictly greater than $\#\alpha$. -/
theorem IsUniform.lt_character {α : Type u} [Infinite α] {U : _root_.Ultrafilter α}
    (hU : IsUniform U) : #α < character U := by
  classical
  by_contra! hle
  obtain ⟨ℬ, hℬ_base, hℬ_card⟩ := Filter.exists_isBaseFor_card_le_character (U : _root_.Filter α)
  have hle_ord : #ℬ ≤ #((#α).ord.ToType) := by
    rw [Cardinal.mk_ord_toType]
    exact hℬ_card.trans hle
  let emb : ↥ℬ ↪ (#α).ord.ToType := Classical.choice hle_ord
  have hℬ_ne : Nonempty ↥ℬ := hℬ_base.nonempty.coe_sort
  let b : (#α).ord.ToType → ↥ℬ := Function.invFun emb
  have hb_surj : Function.Surjective b := Function.invFun_surjective emb.injective
  let T : (#α).ord.ToType → Type u := fun _ ↦ α × α
  let step : ∀ (i : (#α).ord.ToType), (∀ j, j < i → T j) → T i := fun i prev ↦
    let F : _root_.Set α :=
      _root_.Set.range (fun j : _root_.Set.Iio i ↦ (prev j.val j.property).1) ∪
        _root_.Set.range (fun j : _root_.Set.Iio i ↦ (prev j.val j.property).2)
    have hIio_lt : #(_root_.Set.Iio i) < #α := card_Iio_toType_lt #α i
    have hF_lt : #F < #α := (Cardinal.mk_union_le _ _).trans_lt <|
      Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp ‹Infinite α›)
        (Cardinal.mk_range_le.trans_lt hIio_lt) (Cardinal.mk_range_le.trans_lt hIio_lt)
    Classical.choose (exists_pair_sdiff_lt_card (hU (b i).val (hℬ_base.1 (b i).property)) hF_lt)
  let seq : (#α).ord.ToType → α × α := (wellFounded_lt).fix step
  have hseq_eq : ∀ i, seq i = step i (fun j _ ↦ seq j) := fun i ↦
    WellFounded.fix_eq (wellFounded_lt) step i
  have hseq_prop : ∀ i,
      (seq i).1 ∈ (b i).val ∧ (seq i).2 ∈ (b i).val ∧ (seq i).1 ≠ (seq i).2 ∧
        ∀ j < i, (seq i).1 ≠ (seq j).1 ∧ (seq i).1 ≠ (seq j).2 ∧
          (seq i).2 ≠ (seq j).1 ∧ (seq i).2 ≠ (seq j).2 := by
    intro i
    rw [hseq_eq i]
    dsimp only [step]
    set F : _root_.Set α :=
      _root_.Set.range (fun j : _root_.Set.Iio i ↦ (seq j.val).1) ∪
        _root_.Set.range (fun j : _root_.Set.Iio i ↦ (seq j.val).2)
    have hIio_lt : #(_root_.Set.Iio i) < #α := card_Iio_toType_lt #α i
    have hF_lt : #F < #α := (Cardinal.mk_union_le _ _).trans_lt <|
      Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp ‹Infinite α›)
        (Cardinal.mk_range_le.trans_lt hIio_lt) (Cardinal.mk_range_le.trans_lt hIio_lt)
    have hspec := Classical.choose_spec
      (exists_pair_sdiff_lt_card (hU (b i).val (hℬ_base.1 (b i).property)) hF_lt)
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.2.2, fun j hj ↦ ?_⟩
    refine ⟨fun h ↦ hspec.2.2.1 (Or.inl ⟨⟨j, hj⟩, h.symm⟩),
      fun h ↦ hspec.2.2.1 (Or.inr ⟨⟨j, hj⟩, h.symm⟩),
      fun h ↦ hspec.2.2.2.1 (Or.inl ⟨⟨j, hj⟩, h.symm⟩),
      fun h ↦ hspec.2.2.2.1 (Or.inr ⟨⟨j, hj⟩, h.symm⟩)⟩
  let X : _root_.Set α := _root_.Set.range (fun i ↦ (seq i).1)
  let Y : _root_.Set α := _root_.Set.range (fun i ↦ (seq i).2)
  have hDisj : Disjoint X Y := by
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hseq_prop j).2.2.2 i hij |>.2.2.1 hj
    · exact (hseq_prop i).2.2.1 hj.symm
    · exact (hseq_prop i).2.2.2 j hji |>.2.1 hj.symm
  have hX_mem : X ∈ U := by
    rw [← _root_.Ultrafilter.isPositiveSet_coe_iff,
      _root_.Filter.isPositiveSet_iff_forall_mem_inter_nonempty]
    intro A hAU
    obtain ⟨B, hBℬ, hBA⟩ := hℬ_base.2 A hAU
    obtain ⟨i, hi⟩ := hb_surj ⟨B, hBℬ⟩
    have hxi : (seq i).1 ∈ B := by
      have : (b i).val = B := congrArg Subtype.val hi
      exact this ▸ (hseq_prop i).1
    exact ⟨(seq i).1, hBA hxi, _root_.Set.mem_range_self i⟩
  have hY_mem : Y ∈ U := by
    rw [← _root_.Ultrafilter.isPositiveSet_coe_iff,
      _root_.Filter.isPositiveSet_iff_forall_mem_inter_nonempty]
    intro A hAU
    obtain ⟨B, hBℬ, hBA⟩ := hℬ_base.2 A hAU
    obtain ⟨i, hi⟩ := hb_surj ⟨B, hBℬ⟩
    have hyi : (seq i).2 ∈ B := by
      have : (b i).val = B := congrArg Subtype.val hi
      exact this ▸ (hseq_prop i).2.1
    exact ⟨(seq i).2, hBA hyi, _root_.Set.mem_range_self i⟩
  exact U.empty_notMem (_root_.Set.disjoint_iff_inter_eq_empty.mp hDisj ▸
    _root_.Filter.inter_mem hX_mem hY_mem)

end CharacterLowerBound

end Ultrafilter

/-- Cardinal form of the uniform ultrafilter character lower bound: every uniform ultrafilter on
$\mu.\mathrm{ord}.\mathrm{ToType}$ for $\mu \ge \aleph_0$ satisfies $\mu < \chi(\mathcal{U})$. -/
theorem Cardinal.lt_character_of_isUniform_ord {μ : Cardinal.{u}}
    (hμ : Cardinal.aleph0 ≤ μ) {U : _root_.Ultrafilter μ.ord.ToType}
    (hU : Ultrafilter.IsUniform U) :
    μ < Ultrafilter.character U := by
  have : Infinite μ.ord.ToType := Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_ord_toType])
  simpa only [Cardinal.mk_ord_toType] using hU.lt_character

namespace Ultrafilter

section SpectrumAndCardinalInvariants

/-- The *ultrafilter character spectrum* $\mathrm{Sp}_\chi(\alpha)$: the set of characters
$\chi(\mathcal{U})$ of uniform ultrafilters $\mathcal{U}$ on $\alpha$ (which on $\mathbb{N}$
coincides with the characters of all free ultrafilters). -/
@[expose]
def characterSpectrum (α : Type u) : _root_.Set Cardinal.{u} :=
  {κ : Cardinal.{u} | ∃ U : _root_.Ultrafilter α, IsUniform U ∧ character U = κ}

lemma characterSpectrum_def (α : Type u) :
    characterSpectrum α =
      {κ : Cardinal.{u} | ∃ U : _root_.Ultrafilter α, IsUniform U ∧ character U = κ} :=
  rfl

@[grind =]
lemma mem_characterSpectrum_iff {α : Type u} {κ : Cardinal.{u}} :
    κ ∈ characterSpectrum α ↔ ∃ U : _root_.Ultrafilter α, IsUniform U ∧ character U = κ :=
  Iff.rfl

/-- On $\mathbb{N}$, `PaperLib.Ultrafilter.characterSpectrum ℕ` equals the set of characters of free
ultrafilters on $\mathbb{N}$. -/
theorem characterSpectrum_nat_eq :
    characterSpectrum ℕ =
      {κ : Cardinal.{0} | ∃ U : _root_.Ultrafilter ℕ, U.IsFree ∧ character U = κ} := by
  ext κ
  simp only [mem_characterSpectrum_iff, _root_.Set.mem_ofPred_eq, isUniform_iff_isFree]

end SpectrumAndCardinalInvariants

end Ultrafilter

section AlmostBasesAndPvsU

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\mathbb{N})$ is an *almost-inclusion base*
($\subseteq^*$-base) for a filter $F$ on $\mathbb{N}$ if $\mathcal{B} \subseteq F$ and every
member $A \in F$ almost contains some $B \in \mathcal{B}$ (i.e., $B \setminus A$ is finite). -/
@[expose]
def Filter.IsAlmostBaseFor (F : _root_.Filter ℕ) (ℬ : _root_.Set (_root_.Set ℕ)) : Prop :=
  ℬ ⊆ F.sets ∧ ∀ A ∈ F, ∃ B ∈ ℬ, (B \ A).Finite

lemma Filter.isAlmostBaseFor_def (F : _root_.Filter ℕ) (ℬ : _root_.Set (_root_.Set ℕ)) :
    Filter.IsAlmostBaseFor F ℬ = (ℬ ⊆ F.sets ∧ ∀ A ∈ F, ∃ B ∈ ℬ, (B \ A).Finite) :=
  rfl

@[grind =]
lemma Filter.isAlmostBaseFor_iff {F : _root_.Filter ℕ} {ℬ : _root_.Set (_root_.Set ℕ)} :
    Filter.IsAlmostBaseFor F ℬ ↔ ℬ ⊆ F.sets ∧ ∀ A ∈ F, ∃ B ∈ ℬ, (B \ A).Finite :=
  Iff.rfl

lemma Filter.IsBaseFor.isAlmostBaseFor {F : _root_.Filter ℕ} {ℬ : _root_.Set (_root_.Set ℕ)}
    (hℬ : Filter.IsBaseFor F ℬ) : Filter.IsAlmostBaseFor F ℬ :=
  ⟨hℬ.1, fun A hA ↦
    let ⟨B, hB, hBA⟩ := hℬ.2 A hA
    ⟨B, hB, by simp [_root_.Set.sdiff_eq_empty.mpr hBA]⟩⟩

/-- For every free filter $F$ on $\mathbb{N}$, actual-inclusion bases and almost-inclusion
($\subseteq^*$) bases define the same infinite character $\chi(F)$. -/
theorem Filter.IsFree.character_eq_sInf_isAlmostBaseFor {F : _root_.Filter ℕ} (hF : F.IsFree) :
    Filter.character F =
      sInf {max Cardinal.aleph0 #ℬ |
        (ℬ : _root_.Set (_root_.Set ℕ)) (_ : Filter.IsAlmostBaseFor F ℬ)} := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets, (Filter.isBaseFor_sets F).isAlmostBaseFor, rfl⟩ ?_
    rintro _ ⟨ℬ, hℬ, rfl⟩
    let ℬ' : _root_.Set (_root_.Set ℕ) :=
      (fun p : ↥ℬ × Finset ℕ ↦ p.1.val \ (p.2 : _root_.Set ℕ)) '' _root_.Set.univ
    have hℬ'_base : Filter.IsBaseFor F ℬ' := by
      refine ⟨?_, fun A hAF ↦ ?_⟩
      · rintro _ ⟨⟨B, s⟩, -, rfl⟩
        dsimp only
        rw [_root_.Set.sdiff_eq]
        exact _root_.Filter.inter_mem (hℬ.1 B.property) (hF.compl_mem_of_finite s.finite_toSet)
      · obtain ⟨B, hBℬ, hfin⟩ := hℬ.2 A hAF
        refine ⟨B \ (hfin.toFinset : _root_.Set ℕ),
          ⟨⟨⟨B, hBℬ⟩, hfin.toFinset⟩, _root_.Set.mem_univ _, rfl⟩, fun x hx ↦ ?_⟩
        by_contra hxA
        exact hx.2 (hfin.mem_toFinset.mpr ⟨hx.1, hxA⟩)
    have hℬ'_card : #ℬ' ≤ max Cardinal.aleph0 #ℬ := by
      have hle : #ℬ' ≤ #(↥ℬ × Finset ℕ) :=
        Cardinal.mk_image_le.trans (Cardinal.mk_univ (α := ↥ℬ × Finset ℕ)).le
      have hfin_nat : #(Finset ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      have hmul : #(↥ℬ × Finset ℕ) ≤ max Cardinal.aleph0 #ℬ := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact (mul_le_mul' (le_max_right _ _) (hfin_nat.trans (le_max_left _ _))).trans_eq
          (Cardinal.mul_eq_self (le_max_left _ _))
      exact hle.trans hmul
    exact (Filter.character_le_max_aleph0_of_isBaseFor hℬ'_base).trans
      (max_le (le_max_left _ _) hℬ'_card)
  · refine csInf_le (OrderBot.bddBelow _) ?_
    obtain ⟨ℬ, hℬ, hcard⟩ := Filter.exists_isBaseFor_character F
    exact ⟨ℬ, hℬ.isAlmostBaseFor, hcard⟩

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ has the *strong finite intersection
property* (SFIP) if every finite subfamily has infinite intersection. -/
@[expose]
def Set.HasStrongFiniteIntersection (ℱ : _root_.Set (_root_.Set ℕ)) : Prop :=
  ∀ S : Finset (_root_.Set ℕ), (S : _root_.Set (_root_.Set ℕ)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite

lemma Set.hasStrongFiniteIntersection_def (ℱ : _root_.Set (_root_.Set ℕ)) :
    Set.HasStrongFiniteIntersection ℱ =
      (∀ S : Finset (_root_.Set ℕ), (S : _root_.Set (_root_.Set ℕ)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite) :=
  rfl

@[grind =]
lemma Set.hasStrongFiniteIntersection_iff {ℱ : _root_.Set (_root_.Set ℕ)} :
    Set.HasStrongFiniteIntersection ℱ ↔
      ∀ S : Finset (_root_.Set ℕ), (S : _root_.Set (_root_.Set ℕ)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite :=
  Iff.rfl

/-- A subset $P \subseteq \mathbb{N}$ is a *pseudointersection* of a family
$\mathcal{F} \subseteq \mathcal{P}(\mathbb{N})$ if $P \setminus A$ is finite for every
$A \in \mathcal{F}$. -/
@[expose]
def Set.IsPseudointersection (P : _root_.Set ℕ) (ℱ : _root_.Set (_root_.Set ℕ)) : Prop :=
  ∀ A ∈ ℱ, (P \ A).Finite

lemma Set.isPseudointersection_def (P : _root_.Set ℕ) (ℱ : _root_.Set (_root_.Set ℕ)) :
    Set.IsPseudointersection P ℱ = (∀ A ∈ ℱ, (P \ A).Finite) :=
  rfl

@[grind =]
lemma Set.isPseudointersection_iff {P : _root_.Set ℕ} {ℱ : _root_.Set (_root_.Set ℕ)} :
    Set.IsPseudointersection P ℱ ↔ ∀ A ∈ ℱ, (P \ A).Finite :=
  Iff.rfl

end AlmostBasesAndPvsU

namespace Cardinal

/-- The *ultrafilter number* $\mathfrak{u} = \min \mathrm{Sp}_\chi(\omega)$: the least character of
a free ultrafilter on $\mathbb{N}$. -/
@[expose]
noncomputable def ultrafilterNumber : Cardinal.{0} :=
  sInf (Ultrafilter.characterSpectrum ℕ)

lemma ultrafilterNumber_def :
    ultrafilterNumber = sInf (Ultrafilter.characterSpectrum ℕ) :=
  rfl

/-- The countable ultrafilter character spectrum $\mathrm{Sp}_\chi(\mathbb{N})$ is nonempty. -/
theorem nonempty_characterSpectrum_nat : (Ultrafilter.characterSpectrum ℕ).Nonempty :=
  let ⟨U, hU⟩ := Ultrafilter.exists_isUniform ℕ
  ⟨Ultrafilter.character U, U, hU, rfl⟩

/-- The countable ultrafilter character spectrum $\mathrm{Sp}_\chi(\mathbb{N})$ is bounded below.
-/
theorem bddBelow_characterSpectrum_nat : BddBelow (Ultrafilter.characterSpectrum ℕ) :=
  OrderBot.bddBelow _

/-- The ultrafilter number $\mathfrak{u}$ belongs to $\mathrm{Sp}_\chi(\mathbb{N})$. -/
theorem ultrafilterNumber_mem_characterSpectrum :
    ultrafilterNumber ∈ Ultrafilter.characterSpectrum ℕ :=
  csInf_mem nonempty_characterSpectrum_nat

/-- Every free ultrafilter $U$ on $\mathbb{N}$ satisfies $\mathfrak{u} \le \chi(U)$. -/
theorem ultrafilterNumber_le_character {U : _root_.Ultrafilter ℕ} (hU : U.IsFree) :
    ultrafilterNumber ≤ Ultrafilter.character U :=
  csInf_le bddBelow_characterSpectrum_nat ⟨U, Ultrafilter.isUniform_iff_isFree.mpr hU, rfl⟩

/-- The ultrafilter number satisfies $\aleph_0 < \mathfrak{u}$. -/
theorem aleph0_lt_ultrafilterNumber : Cardinal.aleph0 < ultrafilterNumber := by
  obtain ⟨U, hU, hchar⟩ := ultrafilterNumber_mem_characterSpectrum
  simpa only [hchar, Cardinal.mk_nat] using hU.lt_character

/-- The ultrafilter number satisfies $\mathfrak{u} \le \mathfrak{c}$. -/
theorem ultrafilterNumber_le_continuum : ultrafilterNumber ≤ Cardinal.continuum := by
  obtain ⟨U, hU, hchar⟩ := Ultrafilter.exists_isUniform_character_eq_two_pow ℕ
  exact (csInf_le bddBelow_characterSpectrum_nat ⟨U, hU, rfl⟩).trans_eq
    (by simpa [Cardinal.two_power_aleph0] using hchar)

/-- The continuum $\mathfrak{c}$ belongs to $\mathrm{Sp}_\chi(\mathbb{N})$. -/
theorem continuum_mem_characterSpectrum_nat :
    Cardinal.continuum ∈ Ultrafilter.characterSpectrum ℕ := by
  obtain ⟨U, hU, hchar⟩ := Ultrafilter.exists_isUniform_character_eq_two_pow ℕ
  exact ⟨U, hU, by simpa [Cardinal.two_power_aleph0] using hchar⟩

/-- The *pseudointersection number* $\mathfrak{p}$: the least cardinality of a family of subsets
of $\mathbb{N}$ with the strong finite intersection property that has no infinite
pseudointersection. -/
@[expose]
noncomputable def pseudointersectionNumber : Cardinal.{0} :=
  sInf {#ℱ | (ℱ : _root_.Set (_root_.Set ℕ)) (_ : Set.HasStrongFiniteIntersection ℱ ∧
    ¬ ∃ P : _root_.Set ℕ, P.Infinite ∧ Set.IsPseudointersection P ℱ)}

lemma pseudointersectionNumber_def :
    pseudointersectionNumber =
      sInf {#ℱ | (ℱ : _root_.Set (_root_.Set ℕ)) (_ : Set.HasStrongFiniteIntersection ℱ ∧
        ¬ ∃ P : _root_.Set ℕ, P.Infinite ∧ Set.IsPseudointersection P ℱ)} :=
  rfl

private lemma sfip_and_no_pseudointersection_of_isFree_isBaseFor {U : _root_.Ultrafilter ℕ}
    (hU : U.IsFree) {ℬ : _root_.Set (_root_.Set ℕ)}
    (hℬ : Filter.IsBaseFor (U : _root_.Filter ℕ) ℬ) :
    Set.HasStrongFiniteIntersection ℬ ∧
      ¬ ∃ P : _root_.Set ℕ, P.Infinite ∧ Set.IsPseudointersection P ℬ := by
  refine ⟨fun S hS ↦ ?_, fun ⟨P, hP_inf, hP_pi⟩ ↦ ?_⟩
  · have hmem : (⋂ A ∈ S, A) ∈ U :=
      (_root_.Filter.biInter_finset_mem S).mpr fun A hAS ↦ hℬ.1 (hS hAS)
    exact Filter.IsFree.infinite_of_mem (Ultrafilter.isFree_coe_iff.mpr hU) hmem
  · let e : ℕ ↪ ↥P := hP_inf.natEmbedding
    let P₁ : _root_.Set ℕ := _root_.Set.range fun n : ℕ ↦ (e (2 * n)).val
    let P₂ : _root_.Set ℕ := _root_.Set.range fun n : ℕ ↦ (e (2 * n + 1)).val
    have hP₁_inf : P₁.Infinite := _root_.Set.infinite_range_of_injective fun m n hmn ↦ by
      have := e.injective (Subtype.ext hmn)
      omega
    have hP₂_inf : P₂.Infinite := _root_.Set.infinite_range_of_injective fun m n hmn ↦ by
      have := e.injective (Subtype.ext hmn)
      omega
    have hP₁_sub : P₁ ⊆ P := by
      rintro _ ⟨n, rfl⟩
      exact (e (2 * n)).property
    have hP₂_sub : P₂ ⊆ P := by
      rintro _ ⟨n, rfl⟩
      exact (e (2 * n + 1)).property
    have hDisj : Disjoint P₁ P₂ := by
      rw [_root_.Set.disjoint_left]
      rintro _ ⟨m, rfl⟩ ⟨n, hn⟩
      have heq := e.injective (Subtype.ext hn)
      omega
    rcases U.mem_or_compl_mem P₁ with hP₁U | hP₁cU
    · have hP₂cU : P₂ᶜ ∈ U := _root_.Filter.mem_of_superset hP₁U (_root_.Set.disjoint_left.mp hDisj)
      obtain ⟨B, hBℬ, hBP₂⟩ := hℬ.2 P₂ᶜ hP₂cU
      have hP₂_sub_diff : P₂ ⊆ P \ B := fun x hx ↦ ⟨hP₂_sub hx, fun hxB ↦ hBP₂ hxB hx⟩
      exact hP₂_inf ((hP_pi B hBℬ).subset hP₂_sub_diff)
    · obtain ⟨B, hBℬ, hBP₁⟩ := hℬ.2 P₁ᶜ hP₁cU
      have hP₁_sub_diff : P₁ ⊆ P \ B := fun x hx ↦ ⟨hP₁_sub hx, fun hxB ↦ hBP₁ hxB hx⟩
      exact hP₁_inf ((hP_pi B hBℬ).subset hP₁_sub_diff)

/-- The defining set of cardinalities for `PaperLib.Cardinal.pseudointersectionNumber` is nonempty.
-/
theorem nonempty_pseudointersectionNumber_set :
    {#ℱ | (ℱ : _root_.Set (_root_.Set ℕ)) (_ : Set.HasStrongFiniteIntersection ℱ ∧
      ¬ ∃ P : _root_.Set ℕ, P.Infinite ∧ Set.IsPseudointersection P ℱ)}.Nonempty := by
  let U : _root_.Ultrafilter ℕ := _root_.Filter.hyperfilter ℕ
  have hU : U.IsFree := _root_.Ultrafilter.isFree_hyperfilter ℕ
  exact ⟨#((U : _root_.Filter ℕ).sets), (U : _root_.Filter ℕ).sets,
    sfip_and_no_pseudointersection_of_isFree_isBaseFor hU (Filter.isBaseFor_sets _), rfl⟩

/-- The defining set of cardinalities for `PaperLib.Cardinal.pseudointersectionNumber` is bounded
below. -/
theorem bddBelow_pseudointersectionNumber_set :
    BddBelow {#ℱ | (ℱ : _root_.Set (_root_.Set ℕ)) (_ : Set.HasStrongFiniteIntersection ℱ ∧
      ¬ ∃ P : _root_.Set ℕ, P.Infinite ∧ Set.IsPseudointersection P ℱ)} :=
  OrderBot.bddBelow _

private lemma exists_infinite_pseudointersection_of_countable {ℱ : _root_.Set (_root_.Set ℕ)}
    (hcnt : ℱ.Countable) (hsfip : Set.HasStrongFiniteIntersection ℱ) :
    ∃ P : _root_.Set ℕ, P.Infinite ∧ Set.IsPseudointersection P ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨_root_.Set.univ, _root_.Set.infinite_univ, fun _ h ↦ h.elim⟩
  · obtain ⟨A, hA_eq⟩ := hcnt.exists_eq_range hne
    have hA_mem : ∀ n : ℕ, A n ∈ ℱ := fun n ↦ hA_eq ▸ _root_.Set.mem_range_self n
    have h0_sub : ({A 0} : _root_.Set (_root_.Set ℕ)) ⊆ ℱ := by
      rintro _ h
      rw [_root_.Set.mem_singleton_iff.mp h]
      exact hA_mem 0
    have hF_sub : ∀ n : ℕ, (((Finset.range (n + 2)).image A : Finset (_root_.Set ℕ)) :
        _root_.Set (_root_.Set ℕ)) ⊆ ℱ := by
      intro n _ hX
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨k, _, rfl⟩
      exact hA_mem k
    let pick : ℕ → ℕ := Nat.rec
      (hsfip {A 0} (by simpa using h0_sub)).nonempty.some
      fun n prev ↦
        ((hsfip ((Finset.range (n + 2)).image A) (hF_sub n)).sdiff
          (_root_.Set.finite_le_nat prev)).nonempty.some
    have hpick_strict : StrictMono pick := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      change pick n <
        ((hsfip ((Finset.range (n + 2)).image A) (hF_sub n)).sdiff
          (_root_.Set.finite_le_nat (pick n))).nonempty.some
      have hmem := ((hsfip ((Finset.range (n + 2)).image A) (hF_sub n)).sdiff
        (_root_.Set.finite_le_nat (pick n))).nonempty.some_mem
      exact lt_of_not_ge hmem.2
    have hpick_mem : ∀ n k, k ≤ n → pick n ∈ A k := by
      intro n k hkn
      cases n with
      | zero =>
        have hk0 : k = 0 := Nat.le_zero.mp hkn
        subst hk0
        have hmem := (hsfip {A 0} (by simpa using h0_sub)).nonempty.some_mem
        exact _root_.Set.mem_iInter₂.mp hmem (A 0) (Finset.mem_singleton_self _)
      | succ m =>
        have hmem := (((hsfip ((Finset.range (m + 2)).image A) (hF_sub m)).sdiff
          (_root_.Set.finite_le_nat (pick m))).nonempty.some_mem).1
        exact _root_.Set.mem_iInter₂.mp hmem (A k)
          (Finset.mem_image_of_mem A (Finset.mem_range.mpr (by omega)))
    refine ⟨_root_.Set.range pick, _root_.Set.infinite_range_of_injective hpick_strict.injective,
      fun B hB ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hA_eq ▸ hB
    refine ((Finset.range k).image pick).finite_toSet.subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnA⟩
    have hnk : n < k := by
      by_contra! hkn
      exact hnA (hpick_mem n k hkn)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_range.mpr hnk))

/-- Lower bound on the pseudointersection number: $\aleph_1 \le \mathfrak{p}$. -/
theorem aleph_one_le_pseudointersectionNumber : Cardinal.aleph 1 ≤ pseudointersectionNumber := by
  rw [Cardinal.aleph_one_le_iff]
  refine lt_of_not_ge fun hle ↦ ?_
  obtain ⟨ℱ, ⟨hsfip, hno⟩, hcard⟩ := csInf_mem nonempty_pseudointersectionNumber_set
  have hcnt : ℱ.Countable := Cardinal.mk_le_aleph0_iff.mp (hcard.symm ▸ hle)
  exact hno (exists_infinite_pseudointersection_of_countable hcnt hsfip)

/-- Classical cardinal inequality $\mathfrak{p} \le \mathfrak{u}$. -/
theorem pseudointersectionNumber_le_ultrafilterNumber :
    pseudointersectionNumber ≤ ultrafilterNumber := by
  obtain ⟨U, hU, hchar⟩ := ultrafilterNumber_mem_characterSpectrum
  have hU_free : U.IsFree := Ultrafilter.isUniform_iff_isFree.mp hU
  obtain ⟨ℬ, hℬ_base, hℬ_card⟩ := Filter.exists_isBaseFor_character (U : _root_.Filter ℕ)
  have hℬ_le : #ℬ ≤ ultrafilterNumber :=
    (le_max_right Cardinal.aleph0 #ℬ).trans_eq (hℬ_card.trans (by simp [hchar]))
  have hmem := sfip_and_no_pseudointersection_of_isFree_isBaseFor hU_free hℬ_base
  exact (csInf_le bddBelow_pseudointersectionNumber_set ⟨ℬ, hmem, rfl⟩).trans hℬ_le

/-- Upper bound $\mathfrak{p} \le \mathfrak{c}$. -/
theorem pseudointersectionNumber_le_continuum :
    pseudointersectionNumber ≤ Cardinal.continuum :=
  pseudointersectionNumber_le_ultrafilterNumber.trans ultrafilterNumber_le_continuum

end Cardinal

section Witnesses

/-- Positive witness: `Filter.cofinite` on $\mathbb{N}$ is proper uniform. -/
theorem Filter.isProperUniform_cofinite_nat :
    Filter.IsProperUniform (_root_.Filter.cofinite : _root_.Filter ℕ) := by
  refine ⟨_root_.Filter.cofinite_neBot, fun A hA ↦ le_antisymm (Cardinal.mk_set_le A) ?_⟩
  have hinf : A.Infinite := fun hfin ↦
    _root_.Filter.empty_notMem _ (_root_.Set.inter_compl_self A ▸
      _root_.Filter.inter_mem hA (_root_.Filter.mem_cofinite.mpr (by simpa using hfin)))
  exact Cardinal.mk_nat ▸ Cardinal.infinite_iff.mp hinf.to_subtype

/-- Negative witness: `Filter.cofinite` on $\mathbb{N}$ has countable character $\aleph_0$ (unlike
uniform ultrafilters on $\mathbb{N}$, whose character exceeds $\aleph_0$). -/
theorem Filter.character_cofinite_nat :
    Filter.character (_root_.Filter.cofinite : _root_.Filter ℕ) = Cardinal.aleph0 := by
  refine le_antisymm ?_ (Filter.aleph0_le_character _)
  let ℬ : _root_.Set (_root_.Set ℕ) := _root_.Set.range _root_.Set.Ici
  refine Filter.character_le_of_isBaseFor (ℬ := ℬ) ⟨?_, ?_⟩ le_rfl
    (Cardinal.mk_range_le.trans (by simp))
  · rintro _ ⟨n, rfl⟩
    change _root_.Set.Ici n ∈ (_root_.Filter.cofinite : _root_.Filter ℕ)
    rw [_root_.Filter.mem_cofinite, _root_.Set.compl_Ici]
    exact _root_.Set.finite_lt_nat n
  · intro A hA
    rw [Nat.cofinite_eq_atTop, _root_.Filter.mem_atTop_sets] at hA
    obtain ⟨n, hn⟩ := hA
    exact ⟨_root_.Set.Ici n, _root_.Set.mem_range_self n, fun m hm ↦ hn m hm⟩

/-- Witness separating proper uniform filters from free filters:
`Filter.principal ({0}ᶜ : Set ℕ)` is proper uniform on $\mathbb{N}$ yet not free. -/
theorem Filter.isProperUniform_principal_compl_singleton_and_not_isFree_nat :
    Filter.IsProperUniform (_root_.Filter.principal ({0}ᶜ : _root_.Set ℕ)) ∧
      ¬ (_root_.Filter.principal ({0}ᶜ : _root_.Set ℕ)).IsFree := by
  refine ⟨⟨_root_.Filter.principal_neBot_iff.mpr ⟨1, by simp⟩, fun A hA ↦ ?_⟩, fun hfree ↦ ?_⟩
  · refine le_antisymm (Cardinal.mk_set_le A) ?_
    have hsub : ({0}ᶜ : _root_.Set ℕ) ⊆ A := _root_.Filter.mem_principal.mp hA
    have hinf : ({0}ᶜ : _root_.Set ℕ).Infinite := (_root_.Set.finite_singleton 0).infinite_compl
    exact Cardinal.mk_nat ▸ Cardinal.infinite_iff.mp (hinf.mono hsub).to_subtype
  · have h1 : ({1}ᶜ : _root_.Set ℕ) ∈ _root_.Filter.principal ({0}ᶜ : _root_.Set ℕ) :=
      hfree.compl_mem_of_finite (_root_.Set.finite_singleton 1)
    exact (_root_.Filter.mem_principal.mp h1 (by simp : (1 : ℕ) ∈ ({0}ᶜ : _root_.Set ℕ))) rfl

/-- Negative witness: `pure 0` is not a uniform ultrafilter on $\mathbb{N}$. -/
theorem Ultrafilter.not_isUniform_pure_nat :
    ¬ Ultrafilter.IsUniform (pure (0 : ℕ) : _root_.Ultrafilter ℕ) :=
  fun h ↦ _root_.Ultrafilter.not_isFree_pure 0 h.isFree

end Witnesses

end PaperLib
