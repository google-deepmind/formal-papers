module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# FC-Center, Infinite-Conjugacy-Class (ICC) Groups, and Wreath-Product ICC Characterization

This module introduces the FC-center `Group.fcCenter H`, the infinite-conjugacy-class predicate
`Group.IsICC H`, and the moved-point set `MulAction.movedBy α m` with orbit-stabilizer infiniteness
equivalences, and proves the complete ICC characterization `RestrictedWreathProduct.isICC_iff` for
permutational restricted wreath products `A ≀_I Γ`, together with stabilizer-index, transitive
coset, standard wreath product, degenerate base/index, and lamplighter group `(ℤ/2ℤ) ≀ ℤ`
specializations and domain-authentic `[Nontrivial]` witnesses.

## Main declarations

- `Group.fcCenter`, `Group.fcCenter_normal`, `Group.centralizer_singleton_finiteIndex_iff`,
  `Group.IsICC`, `Group.isICC_iff`, `Group.isICC_iff_fcCenter_eq_bot`, `MulEquiv.isICC_iff`.
- `MulAction.movedBy`, `MulAction.orbit_infinite_iff_not_finiteIndex_stabilizer`,
  `MulAction.orbit_infinite_iff_stabilizer_index_eq_zero`,
  `MulAction.movedBy_infinite_of_forall_orbit_infinite`.
- `RestrictedWreathProduct.conjugatesOf_infinite_of_movedBy_infinite`,
  `RestrictedWreathProduct.isICC_iff`, `RestrictedWreathProduct.isICC_iff_stabilizer_index`,
  `RestrictedWreathProduct.isICC_iff_of_not_isICC`,
  `RestrictedWreathProduct.isICC_of_not_finiteIndex_stabilizer`,
  `RestrictedWreathProduct.coset_isICC_iff`,
  `RestrictedWreathProduct.coset_countable_and_infinite_of_isICC`,
  `RestrictedWreathProduct.isICC_iff_of_subsingleton`,
  `RestrictedWreathProduct.isICC_iff_of_isEmpty`.
- `StandardRestrictedWreathProduct.isICC_iff`,
  `StandardRestrictedWreathProduct.countable_and_infinite_and_isICC`,
  `RestrictedWreathProduct.instIsICCLamplighter`,
  `RestrictedWreathProduct.nontrivial_and_not_isICC_zmodTwo_wreath`,
  `RestrictedWreathProduct.nontrivial_and_not_isICC_multiplicative_int`.

## References

* Guy Salomon, Yotam Svoray, Ariel Yadin, *Completely Syndetic Sets in Discrete Groups*,
  arXiv:2506.18784 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. FC-Center, Infinite-Conjugacy-Class (ICC) Groups, and Moved Sets -/

namespace Group

section FCCenterAndICC

variable (H : Type*) [Group H]

/-- The *FC-center* `Δ(H)` of a group `H`, consisting of all elements whose conjugacy class in `H`
is finite. -/
def fcCenter : Subgroup H where
  carrier := {x : H | (conjugatesOf x).Finite}
  one_mem' := (Set.finite_singleton (1 : H)).subset fun _ hb ↦ by
    rcases isConj_iff.1 hb with ⟨c, rfl⟩; simp
  mul_mem' {x y} hx hy :=
    ((hx.prod hy).image fun p : H × H ↦ p.1 * p.2).subset fun _ hz ↦ by
      rcases isConj_iff.1 hz with ⟨c, rfl⟩
      exact ⟨(c * x * c⁻¹, c * y * c⁻¹), ⟨isConj_iff.2 ⟨c, rfl⟩, isConj_iff.2 ⟨c, rfl⟩⟩, by simp⟩
  inv_mem' {x} hx := (hx.image Inv.inv).subset fun _ hz ↦ by
    rcases isConj_iff.1 hz with ⟨c, rfl⟩
    exact ⟨c * x * c⁻¹, isConj_iff.2 ⟨c, rfl⟩, by simp [mul_assoc]⟩

/-- The FC-center `Δ(H)` is a normal subgroup of `H`. -/
instance fcCenter_normal : (fcCenter H).Normal where
  conj_mem x hx g := by
    change (conjugatesOf (g * x * g⁻¹)).Finite
    rwa [← (isConj_iff.2 ⟨g, rfl⟩ : IsConj x (g * x * g⁻¹)).conjugatesOf_eq]

variable {H}

/-- Carrier characterization of `Group.fcCenter H`. -/
theorem fcCenter_def : (fcCenter H : Set H) = {x : H | (conjugatesOf x).Finite} := by rfl

/-- An element belongs to `Group.fcCenter H` iff its conjugacy class is finite. -/
@[simp, grind =]
theorem mem_fcCenter_iff {x : H} : x ∈ fcCenter H ↔ (conjugatesOf x).Finite := by rfl

/-- The centralizer of `{x}` has finite index in `H` iff `x` has finitely many conjugates in `H`. -/
@[simp]
theorem centralizer_singleton_finiteIndex_iff {x : H} :
    (Subgroup.centralizer ({x} : Set H)).FiniteIndex ↔ (conjugatesOf x).Finite := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_centralizer_eq_ncard]
  exact ⟨Set.finite_of_ncard_ne_zero,
    fun hfin ↦ ((Set.ncard_pos hfin).2 ⟨x, mem_conjugatesOf_self⟩).ne'⟩

/-- An element belongs to `fcCenter H` iff its centralizer has finite index in `H`. -/
theorem mem_fcCenter_iff_centralizer_finiteIndex {x : H} :
    x ∈ fcCenter H ↔ (Subgroup.centralizer ({x} : Set H)).FiniteIndex := by simp

/-- The center of `H` is contained in `fcCenter H`. -/
theorem center_le_fcCenter : Subgroup.center H ≤ fcCenter H := fun x hx ↦
  (Set.finite_singleton x).subset fun _ hy ↦ by
    rcases isConj_iff.1 hy with ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff.1 hx c, mul_inv_cancel_right]; rfl

/-- Every finite group has `fcCenter H = ⊤`. -/
@[simp]
theorem fcCenter_eq_top_of_finite [Finite H] : fcCenter H = ⊤ := by ext x; simp [Set.toFinite]

/-- Every commutative group has `fcCenter A = ⊤`. -/
theorem fcCenter_eq_top_of_commGroup {A : Type*} [CommGroup A] : fcCenter A = ⊤ := by
  rw [eq_top_iff, ← Subgroup.center_eq_top (G := A)]; exact center_le_fcCenter

end FCCenterAndICC

/-- A group `H` is an *infinite-conjugacy-class* (ICC) group if `H` is nontrivial and every
non-identity element of `H` has an infinite conjugacy class. -/
class IsICC (H : Type*) [Group H] : Prop where
  /-- An ICC group is nontrivial. -/
  nontrivial : Nontrivial H
  /-- Every non-identity element has infinitely many conjugates. -/
  infinite_conjugatesOf : ∀ x : H, x ≠ 1 → (conjugatesOf x).Infinite

section IsICC

variable {H : Type*} [Group H]

/-- Explicit characterization of `Group.IsICC H`. -/
theorem isICC_iff : IsICC H ↔ Nontrivial H ∧ ∀ x : H, x ≠ 1 → (conjugatesOf x).Infinite :=
  ⟨fun h ↦ ⟨h.nontrivial, h.infinite_conjugatesOf⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsICC

/-- Every ICC group is nontrivial. -/
instance (priority := 100) instNontrivial [IsICC H] : Nontrivial H := IsICC.nontrivial

/-- Every ICC group is infinite. -/
instance (priority := 100) infinite [IsICC H] : Infinite H := by
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  have : Infinite ↥(conjugatesOf x) := (IsICC.infinite_conjugatesOf x hx).to_subtype
  exact Infinite.of_injective (Subtype.val : ↥(conjugatesOf x) → H) Subtype.val_injective

end IsICC

/-- `H` is ICC iff `H` is nontrivial and `fcCenter H = ⊥`. -/
theorem isICC_iff_nontrivial_and_fcCenter_eq_bot :
    IsICC H ↔ Nontrivial H ∧ fcCenter H = ⊥ := by
  rw [isICC_iff, eq_bot_iff]
  refine and_congr_right' ⟨fun h x hx ↦ ?_, fun h x hx hfin ↦ hx (h hfin)⟩
  by_contra hne; exact h x hne hx

/-- For a nontrivial group `H`, `IsICC H` holds iff `fcCenter H = ⊥`. -/
@[simp]
theorem isICC_iff_fcCenter_eq_bot [Nontrivial H] : IsICC H ↔ fcCenter H = ⊥ := by
  rw [isICC_iff_nontrivial_and_fcCenter_eq_bot, and_iff_right ‹Nontrivial H›]

/-- No finite group is ICC. -/
theorem not_isICC_of_finite [Finite H] : ¬ IsICC H := fun _ ↦ Infinite.not_finite ‹Finite H›

/-- No commutative group is ICC. -/
theorem not_isICC_of_commGroup {A : Type*} [CommGroup A] : ¬ IsICC A := fun h ↦ by
  have : Nontrivial A := h.nontrivial
  have hbot : fcCenter A = ⊥ := isICC_iff_fcCenter_eq_bot.1 h
  rw [fcCenter_eq_top_of_commGroup] at hbot; exact top_ne_bot hbot

end IsICC

end Group

namespace MulEquiv

private lemma mulEquiv_conjugatesOf {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ ≃* G₂)
    (x : G₁) : conjugatesOf (φ x) = φ '' conjugatesOf x := by
  ext y
  change IsConj (φ x) y ↔ y ∈ φ '' conjugatesOf x
  rw [Set.mem_image, isConj_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨φ.symm c * x * (φ.symm c)⁻¹, isConj_iff.2 ⟨φ.symm c, rfl⟩, ?_⟩, ?_⟩
  · simp [← hc]
  · rintro ⟨_, hxz, rfl⟩; rcases isConj_iff.1 hxz with ⟨c, rfl⟩; exact ⟨φ c, by simp⟩

/-- Group isomorphisms preserve the ICC property. -/
theorem isICC_iff {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    Group.IsICC H₁ ↔ Group.IsICC H₂ := by
  simp only [Group.isICC_iff, e.toEquiv.nontrivial_congr]
  refine and_congr_right' ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hinf := (h (e.symm y) (by simpa using hy)).image e.injective.injOn
    rwa [← mulEquiv_conjugatesOf e (e.symm y), e.apply_symm_apply] at hinf
  · have hinf := h (e x) (by simpa using hx)
    rw [mulEquiv_conjugatesOf e x] at hinf; exact hinf.of_image _

end MulEquiv

namespace MulAction

section MovedBy

/-- `movedBy α m` is the set `{x : α | m • x ≠ x}` of points moved by `m`. -/
def movedBy (α : Type*) {M : Type*} [SMul M α] (m : M) : Set α := {x : α | m • x ≠ x}

/-- Definitional characterization of `MulAction.movedBy α m`. -/
theorem movedBy_def (α : Type*) {M : Type*} [SMul M α] (m : M) :
    movedBy α m = {x : α | m • x ≠ x} := by rfl

/-- Membership in `MulAction.movedBy α m` is non-fixity `m • x ≠ x`. -/
@[simp, grind =]
theorem mem_movedBy {α M : Type*} [SMul M α] {m : M} {x : α} :
    x ∈ movedBy α m ↔ m • x ≠ x := by rfl

/-- The moved set `movedBy α m` is the complement of the fixed-point set `fixedBy α m`. -/
theorem movedBy_eq_compl_fixedBy {M : Type*} [Monoid M] (α : Type*) [MulAction M α] (m : M) :
    movedBy α m = (fixedBy α m)ᶜ := by rfl

/-- The identity element moves no points of `α`. -/
@[simp]
theorem movedBy_one {M : Type*} [Monoid M] (α : Type*) [MulAction M α] :
    movedBy α (1 : M) = ∅ := by ext x; simp

/-- An element `γ` moves no point of `I` iff `γ ∈ (toPermHom Γ I).ker`. -/
@[simp]
theorem movedBy_eq_empty_iff_mem_ker {Γ I : Type*} [Group Γ] [MulAction Γ I] {γ : Γ} :
    movedBy I γ = ∅ ↔ γ ∈ (toPermHom Γ I).ker := by
  rw [Set.eq_empty_iff_forall_notMem, MonoidHom.mem_ker, Equiv.Perm.ext_iff]; simp

/-- `movedBy I γ` is nonempty iff `γ ∉ (toPermHom Γ I).ker`. -/
theorem movedBy_nonempty_iff_notMem_ker {Γ I : Type*} [Group Γ] [MulAction Γ I] {γ : Γ} :
    (movedBy I γ).Nonempty ↔ γ ∉ (toPermHom Γ I).ker := by
  rw [← Set.ne_empty_iff_nonempty, not_iff_not, movedBy_eq_empty_iff_mem_ker]

/-- The `Γ`-orbit of `i : I` is infinite iff its stabilizer does not have finite index in `Γ`. -/
theorem orbit_infinite_iff_not_finiteIndex_stabilizer {Γ I : Type*} [Group Γ] [MulAction Γ I]
    (i : I) : (orbit Γ i).Infinite ↔ ¬ (stabilizer Γ i).FiniteIndex := by
  rw [Subgroup.not_finiteIndex_iff, index_stabilizer]
  exact ⟨Set.Infinite.ncard, fun h hfin ↦ ((Set.ncard_pos hfin).2 ⟨i, mem_orbit_self i⟩).ne' h⟩

/-- The `Γ`-orbit of `i : I` is infinite iff `(stabilizer Γ i).index = 0`. -/
theorem orbit_infinite_iff_stabilizer_index_eq_zero {Γ I : Type*} [Group Γ] [MulAction Γ I]
    (i : I) : (orbit Γ i).Infinite ↔ (stabilizer Γ i).index = 0 := by
  rw [orbit_infinite_iff_not_finiteIndex_stabilizer, Subgroup.not_finiteIndex_iff]

/-- If every `Γ`-orbit on `I` is infinite, then every `γ ∈ fcCenter Γ \ ker(toPermHom Γ I)` moves
infinitely many points of `I`. -/
theorem movedBy_infinite_of_forall_orbit_infinite {Γ I : Type*} [Group Γ] [MulAction Γ I]
    (horb : ∀ i : I, (orbit Γ i).Infinite) {γ : Γ} (hfc : γ ∈ Group.fcCenter Γ)
    (hker : γ ∉ (toPermHom Γ I).ker) : (movedBy I γ).Infinite := by
  obtain ⟨i₀, hi₀⟩ := movedBy_nonempty_iff_notMem_ker.2 hker
  let C : Subgroup Γ := Subgroup.centralizer ({γ} : Set Γ)
  have : C.FiniteIndex := Group.centralizer_singleton_finiteIndex_iff.2 hfc
  have hsub : orbit C i₀ ⊆ movedBy I γ := by
    rintro _ ⟨c, rfl⟩; rw [mem_movedBy]; intro hfix
    have hcomm : γ * (c : Γ) = (c : Γ) * γ :=
        (Subgroup.mem_centralizer_singleton_iff.1 c.property).symm
    have h1 : (c : Γ) • (γ • i₀) = (c : Γ) • i₀ := by
      rw [← mul_smul, ← hcomm, mul_smul]; exact hfix
    exact hi₀ (MulAction.injective (c : Γ) h1)
  refine Set.Infinite.mono hsub fun hfin ↦ horb i₀ ?_
  refine (Set.finite_iUnion fun q : Γ ⧸ C ↦ hfin.image (Quotient.out q • ·)).subset ?_
  rintro _ ⟨g, rfl⟩
  let q : Γ ⧸ C := g
  refine Set.mem_iUnion.2 ⟨q, ((Quotient.out q)⁻¹ * g) • i₀,
    ⟨⟨_, QuotientGroup.eq.1 (Quotient.out_eq' q)⟩, rfl⟩, by simp [← mul_smul]⟩

end MovedBy

end MulAction

/-! ### 2. Complete ICC Characterization and Specializations -/

namespace RestrictedWreathProduct

section ICC

variable {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]

/-- If `A` is nontrivial and `x.right` moves infinitely many points of `I`, then `x` has infinitely
many conjugates in `RestrictedWreathProduct A Γ I`. -/
theorem conjugatesOf_infinite_of_movedBy_infinite [Nontrivial A]
    {x : RestrictedWreathProduct A Γ I} (hmov : (MulAction.movedBy I x.right).Infinite) :
    (conjugatesOf x).Infinite := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (1 : A)
  let ψ : I → RestrictedWreathProduct A Γ I := fun j ↦ single j a₀ * x * (single j a₀)⁻¹
  have hψ_mem : ∀ j : I, ψ j ∈ conjugatesOf x := fun j ↦ isConj_iff.2 ⟨single j a₀, rfl⟩
  have hψ_at_self : ∀ {j : I}, j ∈ MulAction.movedBy I x.right →
      ((ψ j).left : I → A) j ≠ (x.left : I → A) j := fun {j} hj ↦ by
    dsimp only [ψ]; rw [single_conj_left]; simp [Ne.symm hj, ha₀]
  have hψ_eq : ∀ {j i : I}, i ≠ j → i ≠ x.right • j →
      ((ψ j).left : I → A) i = (x.left : I → A) i := fun hij hiγj ↦ by
    dsimp only [ψ]; rw [single_conj_left]; simp [hij, hiγj]
  intro hfin
  have himg_fin : (ψ '' MulAction.movedBy I x.right).Finite :=
    hfin.subset (Set.image_subset_iff.2 fun j _ ↦ hψ_mem j)
  have hfib_fin : ∀ y ∈ ψ '' MulAction.movedBy I x.right,
      (MulAction.movedBy I x.right ∩ ψ ⁻¹' {y}).Finite := by
    rintro _ ⟨j₁, _, rfl⟩
    refine ((Set.finite_singleton j₁).insert (x.right • j₁)).subset fun j₂ ⟨hj₂_mov, hj₂_eq⟩ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hj₂_eq
    by_cases hj₂_j₁ : j₂ = j₁
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.2 hj₂_j₁)
    · by_cases hj₂_γ : j₂ = x.right • j₁
      · exact hj₂_γ ▸ Set.mem_insert _ _
      · exfalso
        have heval := congrFun (congrArg (Subtype.val ∘ SemidirectProduct.left) hj₂_eq) j₂
        dsimp only [Function.comp_apply] at heval
        rw [hψ_eq hj₂_j₁ hj₂_γ] at heval; exact hψ_at_self hj₂_mov heval
  exact hmov ((himg_fin.biUnion hfib_fin).subset fun j hj ↦
    Set.mem_biUnion (Set.mem_image_of_mem ψ hj) ⟨hj, rfl⟩)

/-- **Complete ICC Characterization for Permutational Restricted Wreath Products**: for a
nontrivial base group `A` and nonempty index type `I`, `RestrictedWreathProduct A Γ I` is an ICC
group iff `(toPermHom Γ I).ker ⊓ fcCenter Γ = ⊥` and either `A` is ICC or every `Γ`-orbit on `I`
is infinite. -/
theorem isICC_iff [Nontrivial A] [Nonempty I] :
    Group.IsICC (RestrictedWreathProduct A Γ I) ↔
      (MulAction.toPermHom Γ I).ker ⊓ Group.fcCenter Γ = ⊥ ∧
        (Group.IsICC A ∨ ∀ i : I, (MulAction.orbit Γ i).Infinite) := by
  constructor
  · intro hG
    refine ⟨eq_bot_iff.2 fun γ ⟨hker, hfc⟩ ↦ ?_, ?_⟩
    · have hinr_conj :
          conjugatesOf (SemidirectProduct.inr γ : RestrictedWreathProduct A Γ I) ⊆
            SemidirectProduct.inr '' conjugatesOf γ := by
        intro z hz; rcases isConj_iff.1 hz with ⟨u, rfl⟩
        have hker' : u.right * γ * u.right⁻¹ ∈ (MulAction.toPermHom Γ I).ker :=
          (MulAction.toPermHom Γ I).normal_ker.conj_mem γ hker u.right
        have hshift : RestrictedBase.shiftHom A Γ I (u.right * γ * u.right⁻¹) = 1 := by
          ext f : 1; refine RestrictedBase.ext fun i ↦ ?_
          have hfix : (u.right * γ * u.right⁻¹)⁻¹ • i = i :=
            Equiv.Perm.ext_iff.1 (MonoidHom.mem_ker.1 (inv_mem hker')) i
          rw [RestrictedBase.shiftHom_apply_coe, hfix]; rfl
        refine ⟨u.right * γ * u.right⁻¹, isConj_iff.2 ⟨u.right, rfl⟩, ?_⟩
        rw [conj_eq, SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, mul_one,
          hshift, MulAut.one_apply, mul_inv_cancel]; rfl
      have hmem : (SemidirectProduct.inr γ : RestrictedWreathProduct A Γ I) ∈
          Group.fcCenter (RestrictedWreathProduct A Γ I) :=
        (hfc.image SemidirectProduct.inr).subset hinr_conj
      rw [Group.isICC_iff_fcCenter_eq_bot.1 hG, Subgroup.mem_bot] at hmem
      exact SemidirectProduct.inr_injective (hmem.trans (map_one _).symm)
    · by_contra! hnot
      rcases hnot with ⟨hnotA, i₀, horb_fin⟩
      have hfcA_ne : Group.fcCenter A ≠ ⊥ := fun hbot ↦
        hnotA (Group.isICC_iff_fcCenter_eq_bot.2 hbot)
      obtain ⟨a₀, ha₀_fc, ha₀_ne⟩ : ∃ a₀ ∈ Group.fcCenter A, a₀ ≠ 1 := by
        by_contra! hall; exact hfcA_ne (eq_bot_iff.2 fun x hx ↦ Subgroup.mem_bot.2 (hall x hx))
      let g₀ : RestrictedWreathProduct A Γ I := single i₀ a₀
      have hg₀_sub : conjugatesOf g₀ ⊆
          (fun p : I × A ↦ single (Γ := Γ) p.1 p.2) ''
            (MulAction.orbit Γ i₀ ×ˢ conjugatesOf a₀) := by
        intro z hz; rcases isConj_iff.1 hz with ⟨u, rfl⟩; rw [conj_single]
        exact ⟨(u.right • i₀,
            (u.left : I → A) (u.right • i₀) * a₀ * ((u.left : I → A) (u.right • i₀))⁻¹),
          ⟨⟨u.right, rfl⟩, isConj_iff.2 ⟨(u.left : I → A) (u.right • i₀), rfl⟩⟩, rfl⟩
      exact Group.IsICC.infinite_conjugatesOf g₀ (single_eq_one_iff.not.2 ha₀_ne)
        (((horb_fin.prod ha₀_fc).image _).subset hg₀_sub)
  · rintro ⟨hker_fc, hA_or_orb⟩
    refine ⟨inferInstance, fun x hx ↦ ?_⟩
    by_cases hγ_fc : x.right ∈ Group.fcCenter Γ
    · by_cases hγ_one : x.right = 1
      · have hf_ne : x.left ≠ 1 := fun hf ↦ hx (SemidirectProduct.ext hf hγ_one)
        obtain ⟨i₁, hi₁⟩ :=
          Finset.ne_empty_iff_nonempty.1 (RestrictedBase.support_eq_empty_iff.not.2 hf_ne)
        have hfi₁ : (x.left : I → A) i₁ ≠ 1 := RestrictedBase.mem_support_iff.1 hi₁
        rcases hA_or_orb with hA | horb
        · have hsub : conjugatesOf ((x.left : I → A) i₁) ⊆
              (fun w : RestrictedWreathProduct A Γ I ↦ (w.left : I → A) i₁) '' conjugatesOf x := by
            intro b hb; rcases isConj_iff.1 hb with ⟨a, rfl⟩
            refine ⟨single i₁ a * x * (single i₁ a)⁻¹, isConj_iff.2 ⟨single i₁ a, rfl⟩, ?_⟩
            dsimp only; rw [single_conj_left, hγ_one, one_smul]; simp
          exact ((hA.infinite_conjugatesOf _ hfi₁).mono hsub).of_image _
        · have hx_eq : SemidirectProduct.inl x.left = x :=
            SemidirectProduct.ext rfl hγ_one.symm
          let S : Set (RestrictedWreathProduct A Γ I) :=
            Set.range fun η : Γ ↦
              (SemidirectProduct.inl (RestrictedBase.shiftHom A Γ I η x.left) :
                RestrictedWreathProduct A Γ I)
          have hS_sub : S ⊆ conjugatesOf x := by
            rintro _ ⟨η, rfl⟩; dsimp only; rw [← inr_conj_inl, hx_eq]
            exact isConj_iff.2 ⟨SemidirectProduct.inr η, rfl⟩
          intro hfin
          refine horb i₁ (((hfin.subset hS_sub).biUnion
            fun w _ ↦ w.left.support.finite_toSet).subset ?_)
          rintro _ ⟨η, rfl⟩
          exact Set.mem_biUnion ⟨η, rfl⟩ (by simp [inv_smul_smul, hfi₁])
      · have hγ_not_ker : x.right ∉ (MulAction.toPermHom Γ I).ker := fun hmem ↦
          hγ_one (Subgroup.mem_bot.1 (hker_fc ▸ ⟨hmem, hγ_fc⟩))
        rcases hA_or_orb with hA | horb
        · have : Group.IsICC A := hA
          obtain ⟨j, hj⟩ := MulAction.movedBy_nonempty_iff_notMem_ker.2 hγ_not_ker
          let z : A → RestrictedWreathProduct A Γ I := fun a ↦ single j a * x * (single j a)⁻¹
          have hz_inj : Function.Injective z := fun a₁ a₂ hz ↦ by
            have heval := congrFun (congrArg (Subtype.val ∘ SemidirectProduct.left) hz) j
            dsimp only [z, Function.comp_apply] at heval
            simp only [single_conj_left, Subgroup.coe_mul, Pi.mul_apply,
              RestrictedBase.single_apply_self, RestrictedBase.single_apply_of_ne (Ne.symm hj),
              mul_one] at heval
            exact mul_right_cancel heval
          exact (Set.infinite_range_of_injective hz_inj).mono
            (Set.range_subset_iff.2 fun a ↦ isConj_iff.2 ⟨single j a, rfl⟩)
        · exact conjugatesOf_infinite_of_movedBy_infinite
            (MulAction.movedBy_infinite_of_forall_orbit_infinite horb hγ_fc hγ_not_ker)
    · have hsub : conjugatesOf x.right ⊆ SemidirectProduct.right '' conjugatesOf x := by
        intro γ' hγ'; rcases isConj_iff.1 hγ' with ⟨η, rfl⟩
        exact ⟨SemidirectProduct.inr η * x * (SemidirectProduct.inr η)⁻¹,
          isConj_iff.2 ⟨SemidirectProduct.inr η, rfl⟩, rfl⟩
      exact (Set.Infinite.mono hsub hγ_fc).of_image _

/-- Stabilizer-index reformulation of `isICC_iff`. -/
theorem isICC_iff_stabilizer_index [Nontrivial A] [Nonempty I] :
    Group.IsICC (RestrictedWreathProduct A Γ I) ↔
      (MulAction.toPermHom Γ I).ker ⊓ Group.fcCenter Γ = ⊥ ∧
        (Group.IsICC A ∨ ∀ i : I, (MulAction.stabilizer Γ i).index = 0) := by
  simp only [isICC_iff, MulAction.orbit_infinite_iff_stabilizer_index_eq_zero]

/-- Specialization of `isICC_iff` when `A` is nontrivial and not ICC (e.g. finite or abelian). -/
theorem isICC_iff_of_not_isICC [Nontrivial A] [Nonempty I] (hnotA : ¬ Group.IsICC A) :
    Group.IsICC (RestrictedWreathProduct A Γ I) ↔
      (∀ i : I, ¬ (MulAction.stabilizer Γ i).FiniteIndex) ∧
        (MulAction.toPermHom Γ I).ker ⊓ Group.fcCenter Γ = ⊥ := by
  rw [isICC_iff, or_iff_right hnotA, and_comm]
  simp only [MulAction.orbit_infinite_iff_not_finiteIndex_stabilizer]

/-- Sufficient criterion for `RestrictedWreathProduct A Γ I` to be ICC when all point stabilizers
have infinite index and `Γ` either acts faithfully on `I` or is ICC. -/
theorem isICC_of_not_finiteIndex_stabilizer [Nontrivial A] [Nonempty I]
    (hstab : ∀ i : I, ¬ (MulAction.stabilizer Γ i).FiniteIndex)
    (hΓ : FaithfulSMul Γ I ∨ Group.IsICC Γ) :
    Group.IsICC (RestrictedWreathProduct A Γ I) := by
  rw [isICC_iff]
  refine ⟨?_, .inr fun i ↦ (MulAction.orbit_infinite_iff_not_finiteIndex_stabilizer i).2 (hstab i)⟩
  rcases hΓ with hfaith | hicc
  · exact eq_bot_iff.2 fun γ ⟨hker, _⟩ ↦ Subgroup.mem_bot.2 <|
      hfaith.eq_of_smul_eq_smul fun i ↦ by
        simpa using Equiv.Perm.ext_iff.1 (MonoidHom.mem_ker.1 hker) i
  · have : Group.IsICC Γ := hicc
    have hbot : Group.fcCenter Γ = ⊥ := Group.isICC_iff_fcCenter_eq_bot.1 hicc
    simp [hbot]

/-- **Transitive Coset Wreath Product ICC Characterization**: for `K : Subgroup Γ` and nontrivial
`A`, `RestrictedWreathProduct A Γ (Γ ⧸ K)` is ICC iff `K.normalCore ⊓ fcCenter Γ = ⊥` and either
`A` is ICC or `K` has infinite index in `Γ`. -/
theorem coset_isICC_iff [Nontrivial A] (K : Subgroup Γ) :
    Group.IsICC (RestrictedWreathProduct A Γ (Γ ⧸ K)) ↔
      K.normalCore ⊓ Group.fcCenter Γ = ⊥ ∧ (Group.IsICC A ∨ ¬ K.FiniteIndex) := by
  rw [isICC_iff, ← Subgroup.normalCore_eq_ker]
  refine and_congr_right' (or_congr_right ⟨fun h hfi ↦ ?_, fun h q ↦ ?_⟩)
  · have : Finite (Γ ⧸ K) := @Subgroup.finite_quotient_of_finiteIndex _ _ K hfi
    exact h (↑(1 : Γ) : Γ ⧸ K) (Set.toFinite _)
  · rw [MulAction.orbit_eq_univ, Set.infinite_univ_iff]
    rwa [Subgroup.finiteIndex_iff_finite_quotient, not_finite_iff_infinite] at h

/-- When `A` and `Γ` are countable and `RestrictedWreathProduct A Γ (Γ ⧸ K)` is ICC, it is a
countably infinite ICC group. -/
theorem coset_countable_and_infinite_of_isICC [Countable A] [Countable Γ] (K : Subgroup Γ)
    [Group.IsICC (RestrictedWreathProduct A Γ (Γ ⧸ K))] :
    Countable (RestrictedWreathProduct A Γ (Γ ⧸ K)) ∧
      Infinite (RestrictedWreathProduct A Γ (Γ ⧸ K)) := by
  have : Countable (Γ ⧸ K) := Quotient.mk''_surjective.countable
  exact ⟨inferInstance, Group.IsICC.infinite⟩

/-- Degenerate base transfer: when `A` is trivial, `RestrictedWreathProduct A Γ I` is ICC iff `Γ`
is ICC. -/
theorem isICC_iff_of_subsingleton [Subsingleton A] :
    Group.IsICC (RestrictedWreathProduct A Γ I) ↔ Group.IsICC Γ :=
  (subsingletonBaseMulEquiv (A := A) (Γ := Γ) (I := I)).isICC_iff

/-- Degenerate index transfer: when `I` is empty, `RestrictedWreathProduct A Γ I` is ICC iff `Γ`
is ICC. -/
theorem isICC_iff_of_isEmpty [IsEmpty I] :
    Group.IsICC (RestrictedWreathProduct A Γ I) ↔ Group.IsICC Γ :=
  (emptyIndexMulEquiv (A := A) (Γ := Γ) (I := I)).isICC_iff

end ICC

end RestrictedWreathProduct

namespace StandardRestrictedWreathProduct

section Standard

variable {A Γ : Type*} [Group A] [Group Γ]

/-- **Standard Restricted Wreath Product ICC Characterization**: for nontrivial `A`, `A ≀ Γ` is ICC
iff `Γ` is infinite or `A` is ICC. -/
theorem isICC_iff [Nontrivial A] :
    Group.IsICC (StandardRestrictedWreathProduct A Γ) ↔ Infinite Γ ∨ Group.IsICC A := by
  rw [RestrictedWreathProduct.isICC_iff]
  have hker : (MulAction.toPermHom Γ Γ).ker = ⊥ := by
    ext γ; simp only [MonoidHom.mem_ker, Subgroup.mem_bot, Equiv.Perm.ext_iff]
    exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩
  have horb : (∀ x : Γ, (MulAction.orbit Γ x).Infinite) ↔ Infinite Γ :=
    ⟨fun h ↦ Set.infinite_univ_iff.1 (MulAction.orbit_eq_univ Γ (1 : Γ) ▸ h 1),
      fun _ x ↦ MulAction.orbit_eq_univ Γ x ▸ Set.infinite_univ⟩
  rw [hker, bot_inf_eq, horb, or_comm]; simp

/-- For every nontrivial countable group `A` and countably infinite group `Γ`, `A ≀ Γ` is a
countably infinite ICC group. -/
theorem countable_and_infinite_and_isICC [Nontrivial A] [Infinite Γ] [Countable A] [Countable Γ] :
    Countable (StandardRestrictedWreathProduct A Γ) ∧
      Infinite (StandardRestrictedWreathProduct A Γ) ∧
      Group.IsICC (StandardRestrictedWreathProduct A Γ) := by
  have hicc : Group.IsICC (StandardRestrictedWreathProduct A Γ) := isICC_iff.2 (.inl inferInstance)
  exact ⟨inferInstance, hicc.infinite, hicc⟩

end Standard

end StandardRestrictedWreathProduct

/-! ### 3. Domain-Authentic Non-Vacuity Witnesses -/

namespace RestrictedWreathProduct

/-- **Positive ICC witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` is an ICC group. -/
instance instIsICCLamplighter :
    Group.IsICC (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  StandardRestrictedWreathProduct.isICC_iff.2 (.inl inferInstance)

/-- **Negative ICC witness (finite wreath product)**: `(ℤ/2ℤ) ≀ (ℤ/2ℤ)` is nontrivial and not
ICC. -/
theorem nontrivial_and_not_isICC_zmodTwo_wreath :
    Nontrivial
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ∧
      ¬ Group.IsICC
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  ⟨inferInstance, Group.not_isICC_of_finite⟩

/-- **Negative ICC witness (infinite abelian group)**: `Multiplicative ℤ` is nontrivial, infinite,
and not ICC. -/
theorem nontrivial_and_not_isICC_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      ¬ Group.IsICC (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, Group.not_isICC_of_commGroup⟩

end RestrictedWreathProduct
