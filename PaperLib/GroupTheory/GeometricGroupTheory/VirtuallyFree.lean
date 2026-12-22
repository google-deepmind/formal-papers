module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Finite Presentation Criteria and Virtually Free Groups

This module establishes group-presentation criteria for `Group.IsFinitelyPresented` (independent of
Cayley graphs) and develops the theory of virtually free groups (`Group.IsVirtuallyFree`, defined
via `IsFreeGroup` to encompass arbitrary universes and ranks):

1. **Finite presentation generalities**: characterization of `Group.IsFinitelyPresented` via
   `PresentedGroup` over a finite generator type and finite relator set, implication to `Group.FG`,
   the canonical isomorphism `Group.presentedGroupEquivOfKerLeNormalClosure` when relators evaluate
   to `1` and normally generate $\ker(\mathrm{FreeGroup}(S) \to \Gamma)$, and non-finite-generation
   and non-finite-presentability of the uncountable direct product `ℕ → Multiplicative ℤ`.
2. **Virtually free groups (`Group.IsVirtuallyFree`)**: invariance under `MulEquiv`, instances for
   all free groups (`IsFreeGroup`) and all finite groups (including `Multiplicative ℤ`),
   equivalence to containing a finite-index subgroup isomorphic to `FreeGroup (Fin n)` under
   `Group.FG` (via Schreier's lemma and `FreeGroupBasis.finite_of_fg`), closure under finite-index
   extensions, and closure under arbitrary subgroups via finite-index intersection and the
   Nielsen--Schreier theorem (`Subgroup.isFreeGroupOfIsFreeGroup`).
3. **Rank-two free abelian obstruction and non-vacuity witnesses**: finite generation and
   non-virtual-freeness of `Multiplicative (ℤ × ℤ)`, together with `[Nontrivial]` positive and
   negative witnesses.

## Main declarations

* `Group.isFinitelyPresented_iff_exists_fintype_presentedGroup`,
  `Group.fg_of_isFinitelyPresented`, `Group.presentedGroupEquivOfKerLeNormalClosure`,
  `Group.presentedGroupEquivOfKerLeNormalClosure_apply_of`,
  `Group.presentedGroupEquivOfKerLeNormalClosure_symm_apply_coe`,
  `Group.isFinitelyPresented_of_ker_lift_le_normalClosure`,
  `Group.isFinitelyPresented_of_finset_relators`, `Group.not_fg_pi_multiplicative_int`,
  `Group.not_isFinitelyPresented_pi_int`: `PresentedGroup` characterizations and relator-kernel
  criteria for `Group.IsFinitelyPresented`, together with uncountable product obstructions on
  `ℕ → Multiplicative ℤ`.
* `Group.IsVirtuallyFree`, `Group.isVirtuallyFree_iff`, `Group.IsVirtuallyFree.of_mulEquiv`,
  `MulEquiv.isVirtuallyFree_iff`, `Group.isVirtuallyFree_of_isFreeGroup`,
  `Group.isVirtuallyFree_freeGroup`, `Group.isVirtuallyFree_freeGroup_fin`,
  `Group.isVirtuallyFree_of_finite`, `Group.isVirtuallyFree_multiplicative_int`: the `Prop`-valued
  class of virtually free groups, isomorphism invariance, and free and finite instances.
* `Group.isVirtuallyFree_of_exists_mulEquiv_freeGroupFin`,
  `Group.fg_of_exists_mulEquiv_freeGroupFin`,
  `Group.isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin`,
  `Group.fg_and_isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin`: finite-rank free subgroup
  characterizations of finitely generated virtually free groups.
* `Group.IsVirtuallyFree.of_finiteIndex`,
  `Group.isVirtuallyFree_of_finiteIndex_mulEquiv_multiplicative_int`,
  `Group.IsVirtuallyFree.subgroup`, `Subgroup.instIsVirtuallyFree`: upward closure across
  finite-index subgroups and downward heredity to arbitrary subgroups.
* `Group.fg_multiplicative_prod_int`, `Group.not_isVirtuallyFree_multiplicative_prod_int`,
  `Group.exists_nontrivial_isVirtuallyFree`, `Group.exists_nontrivial_not_isVirtuallyFree`:
  non-virtual-freeness of `Multiplicative (ℤ × ℤ)` and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Group

section FinitePresentation

/-- A group $\Gamma$ is finitely presented (`Group.IsFinitelyPresented`) if and only if there exist
a finite generator type $\alpha$ and a finite relator set
$R \subseteq \mathrm{FreeGroup}(\alpha)$
such that `PresentedGroup` on $R$ is isomorphic to $\Gamma$. -/
theorem isFinitelyPresented_iff_exists_fintype_presentedGroup (Γ : Type*) [Group Γ] :
    Group.IsFinitelyPresented Γ ↔
      ∃ (α : Type) (_ : Fintype α) (rels : Finset (FreeGroup α)),
        Nonempty (PresentedGroup (rels : Set (FreeGroup α)) ≃* Γ) := by
  constructor
  · intro _
    obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := Γ)
    refine ⟨Fin n, inferInstance, hs.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    exact ⟨e.symm⟩
  · rintro ⟨α, hα, rels, ⟨e⟩⟩
    have : Finite α := Fintype.finite hα
    have : Finite (rels : Set (FreeGroup α)) := rels.finite_toSet
    exact Group.IsFinitelyPresented.equiv e

/-- Every finitely presented group is finitely generated (`Group.FG`). -/
theorem fg_of_isFinitelyPresented (Γ : Type*) [Group Γ] [Group.IsFinitelyPresented Γ] :
    Group.FG Γ := by
  obtain ⟨n, φ, hsurj, _⟩ := ‹Group.IsFinitelyPresented Γ›
  refine Group.fg_iff.mpr ⟨Set.range (φ ∘ FreeGroup.of), ?_, Set.finite_range _⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hsurj]

/-- Canonical group isomorphism from `PresentedGroup R` onto $\Gamma$ when $S \subseteq \Gamma$
generates $\Gamma$, every word in $R \subseteq \mathrm{FreeGroup}(S)$ evaluates to $1$ in $\Gamma$,
and every word in $\ker(\mathrm{FreeGroup}(S) \to \Gamma)$ lies in the normal closure of $R$. -/
noncomputable def presentedGroupEquivOfKerLeNormalClosure {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGen : Subgroup.closure S = ⊤) {R : Set (FreeGroup S)}
    (hR1 : ∀ r ∈ R, FreeGroup.lift (Subtype.val : S → Γ) r = 1)
    (hKer : ∀ w : FreeGroup S,
      FreeGroup.lift (Subtype.val : S → Γ) w = 1 → w ∈ Subgroup.normalClosure R) :
    PresentedGroup R ≃* Γ := by
  have hcomp_eq : (PresentedGroup.toGroup hR1).comp (PresentedGroup.mk R) =
      FreeGroup.lift (Subtype.val : S → Γ) := by
    ext s
    exact (PresentedGroup.toGroup.of hR1).trans FreeGroup.lift_apply_of.symm
  have hcomp := DFunLike.congr_fun hcomp_eq
  refine MulEquiv.ofBijective (PresentedGroup.toGroup hR1) ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R x
    rw [MonoidHom.mem_ker] at hx
    have hw : FreeGroup.lift (Subtype.val : S → Γ) w = 1 := (hcomp w).symm.trans hx
    exact PresentedGroup.mk_eq_one_iff.mpr (hKer w hw)
  · have hsurj : Function.Surjective (FreeGroup.lift (Subtype.val : S → Γ)) := by
      rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Subtype.range_coe]
      exact hGen
    intro g
    obtain ⟨w, rfl⟩ := hsurj g
    exact ⟨PresentedGroup.mk R w, hcomp w⟩

/-- Forward evaluation of `Group.presentedGroupEquivOfKerLeNormalClosure` on a generator
`PresentedGroup.of s`. -/
@[simp, grind =]
lemma presentedGroupEquivOfKerLeNormalClosure_apply_of {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGen : Subgroup.closure S = ⊤) {R : Set (FreeGroup S)}
    (hR1 : ∀ r ∈ R, FreeGroup.lift (Subtype.val : S → Γ) r = 1)
    (hKer : ∀ w : FreeGroup S,
      FreeGroup.lift (Subtype.val : S → Γ) w = 1 → w ∈ Subgroup.normalClosure R)
    (s : S) :
    presentedGroupEquivOfKerLeNormalClosure hGen hR1 hKer (PresentedGroup.of s) = (s : Γ) :=
  PresentedGroup.toGroup.of hR1

/-- Inverse evaluation of `Group.presentedGroupEquivOfKerLeNormalClosure` on a generator
`(s : Γ)` for $s \in S$. -/
@[simp, grind =]
lemma presentedGroupEquivOfKerLeNormalClosure_symm_apply_coe {Γ : Type*} [Group Γ] {S : Set Γ}
    (hGen : Subgroup.closure S = ⊤) {R : Set (FreeGroup S)}
    (hR1 : ∀ r ∈ R, FreeGroup.lift (Subtype.val : S → Γ) r = 1)
    (hKer : ∀ w : FreeGroup S,
      FreeGroup.lift (Subtype.val : S → Γ) w = 1 → w ∈ Subgroup.normalClosure R)
    (s : S) :
    (presentedGroupEquivOfKerLeNormalClosure hGen hR1 hKer).symm (s : Γ) =
      PresentedGroup.of s :=
  (presentedGroupEquivOfKerLeNormalClosure hGen hR1 hKer).symm_apply_eq.mpr
    (presentedGroupEquivOfKerLeNormalClosure_apply_of hGen hR1 hKer s).symm

/-- If $S \subseteq \Gamma$ is a finite generating set and $R \subseteq \mathrm{FreeGroup}(S)$ is a
finite set of words evaluating to $1$ in $\Gamma$ whose normal closure contains
$\ker(\mathrm{FreeGroup}(S) \to \Gamma)$, then $\Gamma$ is finitely presented. -/
theorem isFinitelyPresented_of_ker_lift_le_normalClosure {Γ : Type*} [Group Γ] {S : Set Γ}
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) {R : Set (FreeGroup S)} (hRFin : R.Finite)
    (hR1 : ∀ r ∈ R, FreeGroup.lift (Subtype.val : S → Γ) r = 1)
    (hKer : ∀ w : FreeGroup S,
      FreeGroup.lift (Subtype.val : S → Γ) w = 1 → w ∈ Subgroup.normalClosure R) :
    Group.IsFinitelyPresented Γ := by
  have : Finite S := hFin.to_subtype
  have : Finite R := hRFin.to_subtype
  have : Group.IsFinitelyPresented (PresentedGroup R) := inferInstance
  exact Group.IsFinitelyPresented.equiv (presentedGroupEquivOfKerLeNormalClosure hGen hR1 hKer)

/-- If $S \subseteq \Gamma$ is a finite generating set and $R$ is a `Finset` of words in
$\mathrm{FreeGroup}(S)$ evaluating to $1$ in $\Gamma$ whose normal closure contains
$\ker(\mathrm{FreeGroup}(S) \to \Gamma)$, then $\Gamma$ is finitely presented. -/
theorem isFinitelyPresented_of_finset_relators {Γ : Type*} [Group Γ] {S : Set Γ}
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (R : Finset (FreeGroup S))
    (hR1 : ∀ r ∈ R, FreeGroup.lift (Subtype.val : S → Γ) r = 1)
    (hKer : ∀ w : FreeGroup S,
      FreeGroup.lift (Subtype.val : S → Γ) w = 1 → w ∈ Subgroup.normalClosure (R : Set _)) :
    Group.IsFinitelyPresented Γ :=
  isFinitelyPresented_of_ker_lift_le_normalClosure hFin hGen R.finite_toSet hR1 hKer

/-- The uncountable direct product $\mathbb{N} \to \mathrm{Multiplicative}\,\mathbb{Z}$ is not
finitely generated (`Group.FG`). -/
theorem not_fg_pi_multiplicative_int : ¬ Group.FG (ℕ → Multiplicative ℤ) := by
  intro hFG
  obtain ⟨S, _ : Finite S, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp hFG
  have : Countable S := Finite.to_countable
  have hmk : Function.Surjective (FreeGroup.mk : List (S × Bool) → FreeGroup S) :=
    Quot.mk_surjective
  have : Countable (FreeGroup S) := hmk.countable
  have : Countable (ℕ → Multiplicative ℤ) := hf.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Multiplicative ℤ)
  refine Function.cantor_surjective (fun n : ℕ ↦ {k : ℕ | g n k = 1}) fun A ↦ ?_
  classical
  obtain ⟨n, hn⟩ :=
    hg (fun k ↦ if k ∈ A then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1)
  refine ⟨n, Set.ext fun k ↦ ?_⟩
  have hk := congr_fun hn k
  simp only [Set.mem_ofPred_eq, hk]
  split_ifs with hkA <;> simp [hkA]

/-- The uncountable direct product $\mathbb{N} \to \mathrm{Multiplicative}\,\mathbb{Z}$ is not
finitely presented (`Group.IsFinitelyPresented`). -/
theorem not_isFinitelyPresented_pi_int :
    ¬ Group.IsFinitelyPresented (ℕ → Multiplicative ℤ) :=
  fun _ ↦ not_fg_pi_multiplicative_int (fg_of_isFinitelyPresented (ℕ → Multiplicative ℤ))

end FinitePresentation

section VirtuallyFree

/-- A group $\Gamma$ is *virtually free* (`Group.IsVirtuallyFree`) if there exists a subgroup
$H \le \Gamma$ of finite index that is a free group (`IsFreeGroup H`). -/
class IsVirtuallyFree (Γ : Type*) [Group Γ] : Prop where
  /-- Existence of a finite-index free subgroup of `Γ`. -/
  exists_finiteIndex_isFreeGroup : ∃ H : Subgroup Γ, H.FiniteIndex ∧ IsFreeGroup H

/-- Unfolding characterization of `Group.IsVirtuallyFree`. -/
@[simp, grind =]
lemma isVirtuallyFree_iff (Γ : Type*) [Group Γ] :
    IsVirtuallyFree Γ ↔ ∃ H : Subgroup Γ, H.FiniteIndex ∧ IsFreeGroup H :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Isomorphism transfer for `Group.IsVirtuallyFree`. -/
theorem IsVirtuallyFree.of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) (h : IsVirtuallyFree Γ₁) : IsVirtuallyFree Γ₂ := by
  obtain ⟨H, hFI, hFree⟩ := h.exists_finiteIndex_isFreeGroup
  have hFI' : (H.map e.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective H (f := e.toMonoidHom) e.surjective
  exact ⟨⟨H.map e.toMonoidHom, hFI',
    IsFreeGroup.ofMulEquiv (H.equivMapOfInjective e.toMonoidHom e.injective)⟩⟩

end VirtuallyFree

end Group

namespace MulEquiv

/-- Group isomorphism invariance of `Group.IsVirtuallyFree`. -/
theorem isVirtuallyFree_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) : Group.IsVirtuallyFree Γ₁ ↔ Group.IsVirtuallyFree Γ₂ :=
  ⟨Group.IsVirtuallyFree.of_mulEquiv e, Group.IsVirtuallyFree.of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

section VirtuallyFree

/-- Every free group (`IsFreeGroup`) is virtually free, witnessed by the whole group `⊤`. -/
instance isVirtuallyFree_of_isFreeGroup (Γ : Type*) [Group Γ] [IsFreeGroup Γ] :
    IsVirtuallyFree Γ :=
  ⟨⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩⟩

/-- Every free group `FreeGroup α` on an arbitrary generator type `α` is virtually free. -/
theorem isVirtuallyFree_freeGroup (α : Type*) :
    IsVirtuallyFree (FreeGroup α) :=
  inferInstance

/-- Every finite-rank free group `FreeGroup (Fin n)` is virtually free. -/
theorem isVirtuallyFree_freeGroup_fin (n : ℕ) :
    IsVirtuallyFree (FreeGroup (Fin n)) :=
  inferInstance

/-- Any group containing a finite-index subgroup isomorphic to `FreeGroup (Fin n)` for some
$n \in \mathbb{N}$ is virtually free. -/
theorem isVirtuallyFree_of_exists_mulEquiv_freeGroupFin {Γ : Type*} [Group Γ]
    (h : ∃ (H : Subgroup Γ) (n : ℕ), H.FiniteIndex ∧ Nonempty (FreeGroup (Fin n) ≃* H)) :
    IsVirtuallyFree Γ := by
  obtain ⟨H, _, hFI, ⟨e⟩⟩ := h
  exact ⟨⟨H, hFI, IsFreeGroup.ofMulEquiv e⟩⟩

/-- Any group containing a finite-index subgroup isomorphic to `FreeGroup (Fin n)` for some
$n \in \mathbb{N}$ is finitely generated (`Group.FG`). -/
theorem fg_of_exists_mulEquiv_freeGroupFin {Γ : Type*} [Group Γ]
    (h : ∃ (H : Subgroup Γ) (n : ℕ), H.FiniteIndex ∧ Nonempty (FreeGroup (Fin n) ≃* H)) :
    Group.FG Γ := by
  obtain ⟨H, n, hFI, ⟨e⟩⟩ := h
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let sec : (Γ ⧸ H) → Γ := Function.surjInv QuotientGroup.mk_surjective
  let genF : Set H := Set.range (e ∘ FreeGroup.of)
  let S : Set Γ := Subtype.val '' genF ∪ Set.range sec
  have hSfin : S.Finite := ((Set.finite_range _).image _).union (Set.finite_range _)
  refine Group.fg_iff.mpr ⟨S, ?_, hSfin⟩
  rw [Subgroup.eq_top_iff']
  intro g
  let r : Γ := sec (QuotientGroup.mk g)
  have hr_mk : (QuotientGroup.mk r : Γ ⧸ H) = QuotientGroup.mk g :=
    Function.surjInv_eq QuotientGroup.mk_surjective _
  have hmemH : r⁻¹ * g ∈ H := QuotientGroup.eq.mp hr_mk
  have hHgen : Subgroup.closure genF = ⊤ := by
    dsimp only [genF]
    rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure e.toMonoidHom,
      FreeGroup.closure_range_of, Subgroup.map_top, MonoidHom.range_eq_top.mpr e.surjective]
  have h_in_gen : (⟨r⁻¹ * g, hmemH⟩ : H) ∈ Subgroup.closure genF := by
    rw [hHgen]
    exact Subgroup.mem_top _
  have h_val_mem : r⁻¹ * g ∈ Subgroup.closure S := by
    have hmap := Subgroup.mem_map_of_mem H.subtype h_in_gen
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono Set.subset_union_left hmap
  have hr_mem : r ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inr ⟨QuotientGroup.mk g, rfl⟩)
  simpa using Subgroup.mul_mem _ hr_mem h_val_mem

/-- A finitely generated group $\Gamma$ is virtually free if and only if $\Gamma$ contains a
finite-index subgroup isomorphic to `FreeGroup (Fin n)` for some $n \in \mathbb{N}$. -/
theorem isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin (Γ : Type*) [Group Γ] [Group.FG Γ] :
    IsVirtuallyFree Γ ↔
      ∃ (H : Subgroup Γ) (n : ℕ), H.FiniteIndex ∧ Nonempty (FreeGroup (Fin n) ≃* H) := by
  refine ⟨?_, isVirtuallyFree_of_exists_mulEquiv_freeGroupFin⟩
  rintro ⟨⟨H, hFI, hFree⟩⟩
  have : Group.FG H := Subgroup.fg_of_index_ne_zero H
  have : Finite (IsFreeGroup.Generators H) := (IsFreeGroup.basis H).finite_of_fg
  cases nonempty_fintype (IsFreeGroup.Generators H)
  refine ⟨H, Fintype.card (IsFreeGroup.Generators H), hFI, ⟨?_⟩⟩
  exact (FreeGroup.freeGroupCongr (Fintype.equivFin (IsFreeGroup.Generators H)).symm).trans
    (IsFreeGroup.toFreeGroup H).symm

/-- A group $\Gamma$ is both finitely generated and virtually free if and only if $\Gamma$ contains
a finite-index subgroup isomorphic to `FreeGroup (Fin n)` for some $n \in \mathbb{N}$. -/
theorem fg_and_isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin (Γ : Type*) [Group Γ] :
    (Group.FG Γ ∧ IsVirtuallyFree Γ) ↔
      ∃ (H : Subgroup Γ) (n : ℕ), H.FiniteIndex ∧ Nonempty (FreeGroup (Fin n) ≃* H) := by
  refine ⟨fun ⟨hFG, hVF⟩ ↦ ?_, fun h ↦
    ⟨fg_of_exists_mulEquiv_freeGroupFin h, isVirtuallyFree_of_exists_mulEquiv_freeGroupFin h⟩⟩
  exact (isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin Γ).mp hVF

/-- Every finite group is virtually free, witnessed by its trivial subgroup `⊥`. -/
instance isVirtuallyFree_of_finite (Γ : Type*) [Group Γ] [Finite Γ] :
    IsVirtuallyFree Γ := by
  refine isVirtuallyFree_of_exists_mulEquiv_freeGroupFin ⟨⊥, 0, inferInstance, ⟨?_⟩⟩
  exact
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun w ↦ Subsingleton.elim _ _
      right_inv := fun x ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (one_mul 1).symm }

/-- The infinite cyclic group `Multiplicative ℤ` is virtually free. -/
instance isVirtuallyFree_multiplicative_int :
    IsVirtuallyFree (Multiplicative ℤ) :=
  (isVirtuallyFree_freeGroup Unit).of_mulEquiv FreeGroup.mulEquivIntOfUnique

/-- If a finite-index subgroup $K \le \Gamma$ is virtually free, then $\Gamma$ is virtually free. -/
theorem IsVirtuallyFree.of_finiteIndex {Γ : Type*} [Group Γ] (K : Subgroup Γ) [K.FiniteIndex]
    (hK : IsVirtuallyFree K) : IsVirtuallyFree Γ := by
  obtain ⟨H, hFI, hFree⟩ := hK.exists_finiteIndex_isFreeGroup
  let H' : Subgroup Γ := H.map K.subtype
  have hsub : H'.subgroupOf K = H := by
    ext x
    simp [H', Subgroup.mem_subgroupOf]
  have hrel : H'.relIndex K ≠ 0 := by
    rw [Subgroup.relIndex, hsub]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hH'FI : H'.FiniteIndex := by
    have hle : H' ≤ K := K.map_subtype_le H
    rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero hrel Subgroup.FiniteIndex.index_ne_zero
  exact ⟨⟨H', hH'FI,
    IsFreeGroup.ofMulEquiv (H.equivMapOfInjective K.subtype Subtype.val_injective)⟩⟩

/-- Every group containing a finite-index subgroup isomorphic to `Multiplicative ℤ` is virtually
free. -/
theorem isVirtuallyFree_of_finiteIndex_mulEquiv_multiplicative_int {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) [H.FiniteIndex] (e : Multiplicative ℤ ≃* H) :
    IsVirtuallyFree Γ :=
  (isVirtuallyFree_multiplicative_int.of_mulEquiv e).of_finiteIndex H

/-- Subgroup heredity of `Group.IsVirtuallyFree`: every subgroup $K \le \Gamma$ of a virtually free
group $\Gamma$ is virtually free. -/
theorem IsVirtuallyFree.subgroup {Γ : Type*} [Group Γ] (hΓ : IsVirtuallyFree Γ)
    (K : Subgroup Γ) : IsVirtuallyFree K := by
  obtain ⟨H, hFI, hFree⟩ := hΓ.exists_finiteIndex_isFreeGroup
  let e : K.subgroupOf H ≃* H.subgroupOf K :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨⟨H.subgroupOf K, inferInstance, IsFreeGroup.ofMulEquiv e⟩⟩

end VirtuallyFree

end Group

namespace Subgroup

/-- Every subgroup of a virtually free group is virtually free. -/
instance instIsVirtuallyFree {Γ : Type*} [Group Γ] [Group.IsVirtuallyFree Γ]
    (K : Subgroup Γ) : Group.IsVirtuallyFree K :=
  (inferInstance : Group.IsVirtuallyFree Γ).subgroup K

end Subgroup

namespace Group

section VirtuallyFree

/-- The rank-two free abelian group `Multiplicative (ℤ × ℤ)` is finitely generated (`Group.FG`). -/
theorem fg_multiplicative_prod_int : Group.FG (Multiplicative (ℤ × ℤ)) := by
  let e₁ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
  let e₂ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
  refine Group.fg_iff.mpr ⟨{e₁, e₂}, (Subgroup.eq_top_iff' _).mpr fun g ↦ ?_, by simp⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have hdecomp : Multiplicative.ofAdd (a, b) = e₁ ^ a * e₂ ^ b := by
    apply Multiplicative.toAdd.injective
    simp [e₁, e₂, toAdd_mul, toAdd_zpow]
  rw [hdecomp]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b)

private lemma le_one_of_comm_freeGroup_fin {n : ℕ}
    (hcomm : ∀ x y : FreeGroup (Fin n), x * y = y * x) : n ≤ 1 := by
  by_contra! hgt
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let f : Fin n → Equiv.Perm (Fin 3) := fun k ↦
    if k = i₀ then Equiv.swap 0 1 else Equiv.swap 1 2
  have heq := congrArg (FreeGroup.lift f) (hcomm (FreeGroup.of i₀) (FreeGroup.of i₁))
  simp only [map_mul, FreeGroup.lift_apply_of] at heq
  have hi₀ : f i₀ = Equiv.swap 0 1 := by simp [f]
  have hi₁ : f i₁ = Equiv.swap 1 2 := by
    have hne : i₁ ≠ i₀ := by simp [i₀, i₁]
    simp [f, hne]
  rw [hi₀, hi₁] at heq
  have hne_perm : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠
      (Equiv.swap 1 2 * Equiv.swap 0 1) := by decide
  exact hne_perm heq

private lemma exists_zpow_generator_of_le_one {n : ℕ} (hn : n ≤ 1) :
    ∃ g₀ : FreeGroup (Fin n), ∀ w : FreeGroup (Fin n), ∃ k : ℤ, g₀ ^ k = w := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact ⟨1, fun w ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · refine ⟨FreeGroup.of 0, fun w ↦ ?_⟩
    refine FreeGroup.induction_on w ⟨0, zpow_zero _⟩ ?_ ?_ ?_
    · intro i
      exact ⟨1, by rw [zpow_one, Subsingleton.elim i 0]⟩
    · rintro i _
      exact ⟨-1, by rw [zpow_neg_one, Subsingleton.elim i 0]⟩
    · rintro x y ⟨kx, rfl⟩ ⟨ky, rfl⟩
      exact ⟨kx + ky, zpow_add _ kx ky⟩

private lemma exists_pos_pow_mem_of_finiteIndex {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [H.FiniteIndex] (x : Γ) : ∃ d : ℕ, 0 < d ∧ x ^ d ∈ H := by
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ (QuotientGroup.mk (x ^ m) : Γ ⧸ H))
  rcases hij.lt_or_gt with hlt | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have hmem : (x ^ i)⁻¹ * x ^ j ∈ H := QuotientGroup.eq.mp heq
    have hmul : x ^ i * x ^ (j - i) = x ^ j := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rwa [← hmul, inv_mul_cancel_left] at hmem
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    have hmem : (x ^ j)⁻¹ * x ^ i ∈ H := QuotientGroup.eq.mp heq.symm
    have hmul : x ^ j * x ^ (i - j) = x ^ i := by rw [← pow_add, Nat.add_sub_of_le hgt.le]
    rwa [← hmul, inv_mul_cancel_left] at hmem

/-- The rank-two free abelian group `Multiplicative (ℤ × ℤ)` is not virtually free. -/
theorem not_isVirtuallyFree_multiplicative_prod_int :
    ¬ IsVirtuallyFree (Multiplicative (ℤ × ℤ)) := by
  intro hVF
  have : Group.FG (Multiplicative (ℤ × ℤ)) := fg_multiplicative_prod_int
  obtain ⟨H, n, hFI, ⟨e⟩⟩ :=
    (isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin (Multiplicative (ℤ × ℤ))).mp hVF
  have hcomm : ∀ x y : FreeGroup (Fin n), x * y = y * x := fun x y ↦
    e.injective (by rw [map_mul, map_mul, mul_comm])
  obtain ⟨g₀, hg₀⟩ := exists_zpow_generator_of_le_one (le_one_of_comm_freeGroup_fin hcomm)
  obtain ⟨d₁, hd₁, hmem₁⟩ :=
    exists_pos_pow_mem_of_finiteIndex H (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
  obtain ⟨d₂, hd₂, hmem₂⟩ :=
    exists_pos_pow_mem_of_finiteIndex H (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))
  obtain ⟨k₁, hk₁⟩ := hg₀ (e.symm ⟨Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ d₁, hmem₁⟩)
  obtain ⟨k₂, hk₂⟩ := hg₀ (e.symm ⟨Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ d₂, hmem₂⟩)
  have he₁ : (e g₀ : Multiplicative (ℤ × ℤ)) ^ k₁ =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ d₁ := by
    have h := congrArg (Subtype.val ∘ e) hk₁
    simpa [map_zpow] using h
  have he₂ : (e g₀ : Multiplicative (ℤ × ℤ)) ^ k₂ =
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ d₂ := by
    have h := congrArg (Subtype.val ∘ e) hk₂
    simpa [map_zpow] using h
  let uv : ℤ × ℤ := Multiplicative.toAdd (e g₀ : Multiplicative (ℤ × ℤ))
  have hp₁ : k₁ • uv = d₁ • ((1 : ℤ), (0 : ℤ)) := by
    simpa [uv, toAdd_zpow, toAdd_pow] using congrArg Multiplicative.toAdd he₁
  have hp₂ : k₂ • uv = d₂ • ((0 : ℤ), (1 : ℤ)) := by
    simpa [uv, toAdd_zpow, toAdd_pow] using congrArg Multiplicative.toAdd he₂
  have hu₁ : k₁ * uv.1 = (d₁ : ℤ) := by simpa using congrArg Prod.fst hp₁
  have hv₁ : k₁ * uv.2 = 0 := by simpa using congrArg Prod.snd hp₁
  have hv₂ : k₂ * uv.2 = (d₂ : ℤ) := by simpa using congrArg Prod.snd hp₂
  have hk₁_ne : k₁ ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at hu₁
    omega
  have huv2 : uv.2 = 0 := (mul_eq_zero.mp hv₁).resolve_left hk₁_ne
  rw [huv2, mul_zero] at hv₂
  omega

/-- Positive witness: there exists a nontrivial virtually free group (`Multiplicative ℤ`). -/
theorem exists_nontrivial_isVirtuallyFree :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ), IsVirtuallyFree Γ :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance⟩

/-- Negative witness: there exists a nontrivial group that is not virtually free
(`Multiplicative (ℤ × ℤ)`). -/
theorem exists_nontrivial_not_isVirtuallyFree :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ), ¬ IsVirtuallyFree Γ :=
  ⟨Multiplicative (ℤ × ℤ), inferInstance, inferInstance,
    not_isVirtuallyFree_multiplicative_prod_int⟩

end VirtuallyFree

end Group

