module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Intrinsic Finitary Sign, the Finitary Alternating Group, and Schreier–Ulam Simplicity

On any index type `ι` (without ordering, countability, or decidable-equality assumptions), every
`σ : Equiv.Perm.finitary ι` restricts to any `F : Finset ι` containing `{i | σ i ≠ i}`. We define
`PaperLib.Equiv.Perm.finitarySign : Equiv.Perm.finitary ι →* ℤˣ`, `PaperLib.FinitaryPerm.sign`,
`PaperLib.Equiv.Perm.finitaryAlternating ι`, and
`PaperLib.Equiv.Perm.finitaryAlternatingSubgroup ι`, and establish finite alternating embeddings,
`3`-cycle generation, commutator and perfection theorems, simplicity, and the Schreier–Ulam
normal-subgroup dichotomy for `Nonempty (Fin 5 ↪ ι)` and `[Infinite ι]`, together with Klein
four-group sharpness on `Fin 4`.

## Main declarations

- `PaperLib.Equiv.Perm.restrictFinset`, `PaperLib.Equiv.Perm.finitarySupport`,
  `PaperLib.Equiv.Perm.sign_restrictFinset_eq`, `PaperLib.Equiv.Perm.finitarySign`,
  `PaperLib.FinitaryPerm.sign`, `PaperLib.Equiv.Perm.finitarySign_conj_perm`,
  `PaperLib.Equiv.Perm.finitarySign_mk_swap`, `PaperLib.Equiv.Perm.finitarySign_blockSwap`.
- `PaperLib.Equiv.Perm.finitaryAlternating`, `PaperLib.Equiv.Perm.finitaryAlternatingSubgroup`,
  `PaperLib.Equiv.Perm.instNormalFinitaryAlternatingSubgroup`,
  `PaperLib.Equiv.Perm.index_finitaryAlternating`, `PaperLib.Equiv.Perm.ofFinsetFinitary`,
  `PaperLib.Equiv.Perm.ofFinsetFinitaryAlternating`.
- `PaperLib.Equiv.Perm.IsFinitaryThreeCycle`,
  `PaperLib.Equiv.Perm.closure_finitary_isFinitaryThreeCycle`,
  `PaperLib.Equiv.Perm.commutator_finitary_eq_finitaryAlternating`,
  `PaperLib.Equiv.Perm.commutator_finitaryAlternating_eq_top`,
  `PaperLib.Equiv.Perm.isSimpleGroup_finitaryAlternating`,
  `PaperLib.Equiv.Perm.instIsSimpleGroupFinitaryAlternating`,
  `PaperLib.Equiv.Perm.normal_subgroup_finitary_eq`,
  `PaperLib.Equiv.Perm.normal_subgroup_le_finitary_eq`.

## References

- J. Schreier and S. Ulam, *Über die Permutationsgruppe der natürlichen Zahlenfolge*,
  Studia Mathematica (1933), DOI `10.4064/sm-4-1-134-141`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer-Verlag, New York, 1996,
  DOI `10.1007/978-1-4612-0731-3`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag, New York, 1982,
  DOI `10.1007/978-1-4684-0128-8`.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, New York, 1964,
  ISBN `978-0-12-749650-4`.
-/

public section

open scoped commutatorElement

namespace PaperLib

namespace Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section RestrictionAndSupport

variable {ι : Type*}

private lemma compl_fixedBy_eq_setOf_ne (σ : Perm ι) :
    (MulAction.fixedBy ι σ)ᶜ = {i : ι | σ i ≠ i} := by
  ext i; simp [MulAction.mem_fixedBy, _root_.Equiv.Perm.smul_def]

private lemma sign_congr_decidableEq {α : Type*} [fα : Fintype α]
    (d₁ d₂ : DecidableEq α) (τ : Perm α) : @sign α d₁ fα τ = @sign α d₂ fα τ :=
  @sign_eq_sign_of_equiv α d₁ α fα d₂ fα τ τ (_root_.Equiv.refl α) fun _ ↦ rfl

/-- Any subset `S` containing `{i | σ i ≠ i}` satisfies `σ i ∈ S ↔ i ∈ S` for all `i : ι`. -/
theorem apply_mem_iff_of_setOf_ne_subset {σ : Perm ι} {S : _root_.Set ι}
    (hS : {i : ι | σ i ≠ i} ⊆ S) (i : ι) : σ i ∈ S ↔ i ∈ S := by
  refine ⟨fun hσi ↦ ?_, fun hi ↦ ?_⟩ <;> by_cases hfix : σ i = i
  · rwa [hfix] at hσi
  · exact hS hfix
  · rwa [hfix]
  · exact hS (σ.injective.ne hfix)

/-- Extending the restriction of `σ` to a superset `S` of `{i | σ i ≠ i}` by `1` recovers `σ`. -/
theorem ofSubtype_subtypePerm_of_setOf_ne_subset {σ : Perm ι} {S : _root_.Set ι}
    [DecidablePred (· ∈ S)] (hS : {i : ι | σ i ≠ i} ⊆ S) :
    ofSubtype (σ.subtypePerm (apply_mem_iff_of_setOf_ne_subset hS)) = σ :=
  ofSubtype_subtypePerm _ fun _ hx ↦ hS hx

/-- Any `Finset` `F` containing `{i | σ i ≠ i}` satisfies `σ i ∈ F ↔ i ∈ F` for all `i : ι`. -/
theorem apply_mem_finset_iff_of_setOf_ne_subset {σ : Perm ι} {F : Finset ι}
    (hF : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) (i : ι) : σ i ∈ F ↔ i ∈ F :=
  apply_mem_iff_of_setOf_ne_subset hF i

/-- Restriction of `σ` to `F : Finset ι` containing `{i | σ i ≠ i}` (decidability-free). -/
def restrictFinset (σ : Perm ι) (F : Finset ι)
    (hF : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) : Perm ↥F :=
  σ.subtypePerm (apply_mem_finset_iff_of_setOf_ne_subset hF)

/-- Definitional unfolding of `PaperLib.Equiv.Perm.restrictFinset`. -/
theorem restrictFinset_def (σ : Perm ι) (F : Finset ι)
    (hF : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) :
    restrictFinset σ F hF = σ.subtypePerm (apply_mem_finset_iff_of_setOf_ne_subset hF) := by rfl

/-- Applying `σ.restrictFinset F hF` to `x : ↥F` and coercing to `ι` yields `σ x`. -/
@[simp, grind =] theorem coe_restrictFinset_apply (σ : Perm ι) (F : Finset ι)
    (hF : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) (x : ↥F) :
    ((restrictFinset σ F hF x : ↥F) : ι) = σ x := by rfl

/-- Restricting the identity permutation to `F` yields `1`. -/
@[simp, grind =] theorem restrictFinset_one (F : Finset ι)
    (hF : {i : ι | (1 : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι) := by simp) :
    restrictFinset (1 : Perm ι) F hF = 1 := by rfl

/-- `restrictFinset` commutes with permutation composition. -/
@[simp, grind =] theorem restrictFinset_mul (σ τ : Perm ι) (F : Finset ι)
    (hσ : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) (hτ : {i : ι | τ i ≠ i} ⊆ (F : _root_.Set ι))
    (hστ : {i : ι | (σ * τ) i ≠ i} ⊆ (F : _root_.Set ι) :=
      (set_support_mul_subset σ τ).trans (_root_.Set.union_subset hσ hτ)) :
    restrictFinset (σ * τ) F hστ = restrictFinset σ F hσ * restrictFinset τ F hτ := by rfl

/-- `restrictFinset` commutes with permutation inversion. -/
@[simp, grind =] theorem restrictFinset_inv (σ : Perm ι) (F : Finset ι)
    (hσ : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι))
    (hσ' : {i : ι | σ⁻¹ i ≠ i} ⊆ (F : _root_.Set ι) := (set_support_symm_eq σ) ▸ hσ) :
    restrictFinset σ⁻¹ F hσ' = (restrictFinset σ F hσ)⁻¹ := by rfl

/-- Extending `σ.restrictFinset F hF` by the identity outside `F` recovers `σ`. -/
@[simp] theorem ofSubtype_restrictFinset [DecidableEq ι] (σ : Perm ι) (F : Finset ι)
    (hF : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) :
    ofSubtype (restrictFinset σ F hF) = σ :=
  ofSubtype_subtypePerm _ fun _ hx ↦ hF hx

/-- Minimal moved-point `Finset` $\{i \in \iota \mid \sigma(i) \neq i\}$ of `σ : finitary ι`. -/
noncomputable def finitarySupport (σ : finitary ι) : Finset ι :=
    (mem_finitary.mp σ.property).toFinset

/-- Definitional unfolding of `finitarySupport`. -/
theorem finitarySupport_def (σ : finitary ι) :
    finitarySupport σ = (mem_finitary.mp σ.property).toFinset := by rfl

/-- Membership in `finitarySupport σ` characterizes moved points `(σ : Perm ι) i ≠ i`. -/
@[simp, grind =] theorem mem_finitarySupport {σ : finitary ι} {i : ι} :
    i ∈ finitarySupport σ ↔ (σ : Perm ι) i ≠ i := by
  rw [finitarySupport_def, _root_.Set.Finite.mem_toFinset, compl_fixedBy_eq_setOf_ne]; rfl

/-- Coercing `finitarySupport σ` to `Set ι` yields the moved-point set
`{i | (σ : Perm ι) i ≠ i}`. -/
@[simp, grind =] theorem coe_finitarySupport (σ : finitary ι) :
    (finitarySupport σ : _root_.Set ι) = {i : ι | (σ : Perm ι) i ≠ i} := by ext i; simp

/-- The moved-point set of `σ` is contained in `finitarySupport σ`. -/
theorem setOf_ne_subset_finitarySupport (σ : finitary ι) :
    {i : ι | (σ : Perm ι) i ≠ i} ⊆ (finitarySupport σ : _root_.Set ι) := by rw [coe_finitarySupport]

/-- The finitary support of the identity permutation is empty. -/
@[simp, grind =] theorem finitarySupport_one : finitarySupport (1 : finitary ι) = ∅ := by
  ext i; simp

/-- Taking the inverse of a finitary permutation preserves its finitary support. -/
@[simp, grind =] theorem finitarySupport_inv (σ : finitary ι) :
    finitarySupport σ⁻¹ = finitarySupport σ := by
  rw [← Finset.coe_inj, coe_finitarySupport, coe_finitarySupport, Subgroup.coe_inv]
  exact set_support_symm_eq (σ : Perm ι)

/-- A finitary permutation has empty support iff it is the identity. -/
@[simp, grind =] theorem finitarySupport_eq_empty_iff {σ : finitary ι} :
    finitarySupport σ = ∅ ↔ σ = 1 := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_finitarySupport, not_ne_iff,
    Subtype.ext_iff, _root_.Equiv.ext_iff, Subgroup.coe_one, one_apply]

/-- On a finite decidable type, `finitarySupport σ` coincides with `Equiv.Perm.support`. -/
@[simp] theorem finitarySupport_eq_support [Fintype ι] [DecidableEq ι] (σ : finitary ι) :
    finitarySupport σ = (σ : Perm ι).supportFinset := by ext i; simp

private lemma sign_restrictFinset_eq_of_subset {σ : Perm ι} {S F : Finset ι}
    [dS : DecidableEq ↥S] [dF : DecidableEq ↥F]
    (hS : {i : ι | σ i ≠ i} ⊆ (S : _root_.Set ι))
    (hF : {i : ι | σ i ≠ i} ⊆ (F : _root_.Set ι)) (hSF : S ⊆ F) :
    sign (restrictFinset σ F hF) = sign (restrictFinset σ S hS) := by
  let dFc : DecidableEq ↥F := Classical.typeDecidableEq ↥F
  let dSc : DecidableEq ↥S := Classical.typeDecidableEq ↥S
  let dPred : DecidablePred (fun x : ↥F ↦ (x : ι) ∈ S) := fun _ ↦ Classical.propDecidable _
  rw [sign_congr_decidableEq dF dFc, sign_congr_decidableEq dS dSc]
  let τ : Perm ↥F := restrictFinset σ F hF
  have hp₁ : ∀ x : ↥F, ((τ x : ↥F) : ι) ∈ S ↔ (x : ι) ∈ S :=
    fun x ↦ apply_mem_finset_iff_of_setOf_ne_subset hS x.val
  have hp₂ : ∀ x : ↥F, τ x ≠ x → (x : ι) ∈ S := fun x hx ↦ hS fun hfix ↦ hx (Subtype.ext hfix)
  let e : {x : ↥F // (x : ι) ∈ S} ≃ ↥S :=
    ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, hSF y.property⟩, y.property⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  exact (@sign_subtypePerm ↥F dFc _ τ _ dPred hp₁ hp₂).symm.trans <|
    @sign_eq_sign_of_equiv _ (@Subtype.instDecidableEq _ _ dFc) ↥S
      (@Subtype.fintype _ _ dPred _) dSc _
        (τ.subtypePerm hp₁) (restrictFinset σ S hS) e fun _ ↦ rfl

/-- **Superset invariance**: for any `F₁, F₂ : Finset ι` containing `{i | σ i ≠ i}`, the signs of
`σ` restricted to `↥F₁` and `↥F₂` coincide. -/
theorem sign_restrictFinset_eq {σ : Perm ι} {F₁ F₂ : Finset ι}
    [d₁ : DecidableEq ↥F₁] [d₂ : DecidableEq ↥F₂]
    (hF₁ : {i : ι | σ i ≠ i} ⊆ (F₁ : _root_.Set ι))
    (hF₂ : {i : ι | σ i ≠ i} ⊆ (F₂ : _root_.Set ι)) :
    sign (restrictFinset σ F₁ hF₁) = sign (restrictFinset σ F₂ hF₂) := by
  let σ₀ : finitary ι :=
    ⟨σ, mem_finitary.mpr ((compl_fixedBy_eq_setOf_ne σ).symm ▸ F₁.finite_toSet.subset hF₁)⟩
  let d₀ : DecidableEq ↥(finitarySupport σ₀) := Classical.typeDecidableEq _
  exact (sign_restrictFinset_eq_of_subset (dS := d₀) (dF := d₁)
    (setOf_ne_subset_finitarySupport σ₀) hF₁ (fun _ hi ↦ hF₁ (mem_finitarySupport.mp hi))).trans
    (sign_restrictFinset_eq_of_subset (dS := d₀) (dF := d₂)
      (setOf_ne_subset_finitarySupport σ₀) hF₂ (fun _ hi ↦ hF₂ (mem_finitarySupport.mp hi))).symm

end RestrictionAndSupport

section FinitarySignAndAlternating

private noncomputable def finitarySignFun (ι : Type*) (σ : finitary ι) : ℤˣ :=
  @sign ↥(finitarySupport σ) (Classical.typeDecidableEq _) _
    (restrictFinset (σ : Perm ι) (finitarySupport σ) (setOf_ne_subset_finitarySupport σ))

private lemma finitarySignFun_eq_sign_restrictFinset {ι : Type*} (σ : finitary ι)
    (F : Finset ι) [dF : DecidableEq ↥F]
    (hF : {i : ι | (σ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι)) :
    finitarySignFun ι σ = sign (restrictFinset (σ : Perm ι) F hF) :=
  sign_restrictFinset_eq (d₁ := Classical.typeDecidableEq _) (d₂ := dF)
    (setOf_ne_subset_finitarySupport σ) hF

/-- **Intrinsic finitary sign** $\varepsilon_\iota \colon \mathrm{Sym}_{\mathrm{fin}}(\iota) \to
\mathbb{Z}^\times$ on an arbitrary index type `ι` (decidability-free). -/
noncomputable def finitarySign (ι : Type*) : finitary ι →* ℤˣ where
  toFun := finitarySignFun ι
  map_one' := by
    let d₀ : DecidableEq ↥(∅ : Finset ι) := Classical.typeDecidableEq _
    rw [finitarySignFun_eq_sign_restrictFinset (1 : finitary ι) ∅ (dF := d₀) (by simp)]
    exact @sign_one ↥(∅ : Finset ι) d₀ _
  map_mul' σ τ := by
    classical
    let F : Finset ι := finitarySupport σ ∪ finitarySupport τ
    have hσ := (setOf_ne_subset_finitarySupport σ).trans (by simp [F] : _ ⊆ (F : _root_.Set ι))
    have hτ := (setOf_ne_subset_finitarySupport τ).trans (by simp [F] : _ ⊆ (F : _root_.Set ι))
    have hστ : {i : ι | ((σ * τ : finitary ι) : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι) :=
      (set_support_mul_subset (σ : Perm ι) (τ : Perm ι)).trans (_root_.Set.union_subset hσ hτ)
    rw [finitarySignFun_eq_sign_restrictFinset (σ * τ) F hστ,
      finitarySignFun_eq_sign_restrictFinset σ F hσ, finitarySignFun_eq_sign_restrictFinset τ F hτ]
    exact sign_mul (restrictFinset (σ : Perm ι) F hσ) (restrictFinset (τ : Perm ι) F hτ)

/-- Evaluation of `finitarySign ι σ` as the finite sign on `finitarySupport σ`. -/
theorem finitarySign_def {ι : Type*} [DecidableEq ι] (σ : finitary ι) :
    finitarySign ι σ =
      sign (restrictFinset (σ : Perm ι) (finitarySupport σ) (setOf_ne_subset_finitarySupport σ)) :=
  finitarySignFun_eq_sign_restrictFinset σ (finitarySupport σ) (setOf_ne_subset_finitarySupport σ)

/-- **Superset invariance of `finitarySign` (`restrictFinset` form)**. -/
theorem finitarySign_eq_sign_restrictFinset {ι : Type*} (σ : finitary ι)
    (F : Finset ι) [DecidableEq ↥F]
    (hF : {i : ι | (σ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι)) :
    finitarySign ι σ = sign (restrictFinset (σ : Perm ι) F hF) :=
  finitarySignFun_eq_sign_restrictFinset σ F hF

/-- **Superset invariance of `finitarySign` (`subtypePerm` form)**. -/
theorem finitarySign_eq_sign_subtypePerm {ι : Type*} (σ : finitary ι)
    (F : Finset ι) [DecidableEq ↥F]
    (hF : {i : ι | (σ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι))
    (hinv : ∀ i, (σ : Perm ι) i ∈ F ↔ i ∈ F := apply_mem_finset_iff_of_setOf_ne_subset hF) :
    finitarySign ι σ = sign ((σ : Perm ι).subtypePerm hinv) :=
  finitarySign_eq_sign_restrictFinset σ F hF

/-- Inversion preserves `finitarySign`. -/
@[simp, grind =] theorem finitarySign_inv {ι : Type*} (σ : finitary ι) :
    finitarySign ι σ⁻¹ = finitarySign ι σ := by rw [map_inv, Int.units_inv_eq_self]

/-- Conjugating a finitary permutation by any ambient `π : Perm ι` stays in `finitary ι`. -/
theorem conj_mem_finitary {ι : Type*} (π : Perm ι) {σ : Perm ι} (hσ : σ ∈ finitary ι) :
    π * σ * π⁻¹ ∈ finitary ι := by
  rw [mem_finitary] at hσ ⊢
  rwa [show π * σ * π⁻¹ = (π⁻¹)⁻¹ * σ * π⁻¹ by simp, TauCeti.finite_compl_fixedBy_conj]

/-- **Ambient conjugation invariance**: conjugating `σ : finitary ι` by `π : Perm ι` preserves
`finitarySign`. -/
@[simp, grind =] theorem finitarySign_conj_perm {ι : Type*} (π : Perm ι) (σ : finitary ι) :
    finitarySign ι ⟨π * (σ : Perm ι) * π⁻¹, conj_mem_finitary π σ.property⟩ = finitarySign ι σ := by
  classical
  let S : Finset ι := finitarySupport σ; let F : Finset ι := S.map π.toEmbedding
  have hS : {i : ι | (σ : Perm ι) i ≠ i} ⊆ (S : _root_.Set ι) := setOf_ne_subset_finitarySupport σ
  have hF : {j : ι | (π * (σ : Perm ι) * π⁻¹) j ≠ j} ⊆ (F : _root_.Set ι) := fun j hj ↦
    Finset.mem_coe.mpr <| Finset.mem_map.mpr
      ⟨π⁻¹ j, mem_finitarySupport.mpr fun hfix ↦ hj <| by
        rw [mul_apply, mul_apply, hfix]; exact π.apply_symm_apply j, by simp⟩
  rw [finitarySign_eq_sign_restrictFinset ⟨π * (σ : Perm ι) * π⁻¹,
    conj_mem_finitary π σ.property⟩ F hF,
    finitarySign_eq_sign_restrictFinset σ S hS]
  let b : ↥S ≃ ↥F :=
    ⟨fun x ↦ ⟨π x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩,
      fun y ↦ ⟨π⁻¹ y.val, by
        rcases Finset.mem_map.mp y.property with ⟨x, hx, hπx⟩
        rwa [show π⁻¹ y.val = x by simp [← hπx]]⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  exact (sign_eq_sign_of_equiv (restrictFinset (σ : Perm ι) S hS)
    (restrictFinset (π * (σ : Perm ι) * π⁻¹) F hF) b
    fun _ ↦ Subtype.ext (by simp [b, mul_apply])).symm

/-- Bundled transposition `Equiv.swap x y` inside `Equiv.Perm.finitary ι`. -/
def finitarySwap {ι : Type*} [DecidableEq ι] (x y : ι) : finitary ι :=
  ⟨_root_.Equiv.swap x y, by
    rw [mem_finitary, compl_fixedBy_eq_setOf_ne]
    refine (({x, y} : _root_.Set ι).toFinite).subset fun z hz ↦ ?_
    by_contra hnot; simp only [_root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
      not_or] at hnot
    exact hz (_root_.Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)⟩

/-- Definitional unfolding of `finitarySwap x y` as `Equiv.swap x y`. -/
theorem finitarySwap_def {ι : Type*} [DecidableEq ι] (x y : ι) :
    (finitarySwap x y : Perm ι) = _root_.Equiv.swap x y := by rfl

/-- Coercing `finitarySwap x y` to `Perm ι` gives `Equiv.swap x y`. -/
@[simp, grind =] theorem coe_finitarySwap {ι : Type*} [DecidableEq ι] (x y : ι) :
    ((finitarySwap x y : finitary ι) : Perm ι) = _root_.Equiv.swap x y := by rfl

/-- Swapping an element with itself in `finitary ι` yields the identity. -/
@[simp, grind =] theorem finitarySwap_self {ι : Type*} [DecidableEq ι] (x : ι) :
    finitarySwap x x = 1 := by ext i; simp

/-- Any transposition `(x y)` with `x ≠ y` in `finitary ι` has finitary sign `-1`. -/
theorem finitarySign_mk_swap {ι : Type*} [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (hmem : _root_.Equiv.swap x y ∈ finitary ι) :
    finitarySign ι ⟨_root_.Equiv.swap x y, hmem⟩ = -1 := by
  let F : Finset ι := {x, y}
  have hF : {i : ι | _root_.Equiv.swap x y i ≠ i} ⊆ (F : _root_.Set ι) := fun z hz ↦ by
    by_contra hnot
    simp only [F, Finset.coe_insert, Finset.coe_singleton, _root_.Set.mem_insert_iff,
      _root_.Set.mem_singleton_iff, not_or] at hnot
    exact hz (_root_.Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  rw [finitarySign_eq_sign_restrictFinset ⟨_root_.Equiv.swap x y, hmem⟩ F hF]
  let x' : ↥F := ⟨x, by simp [F]⟩; let y' : ↥F := ⟨y, by simp [F]⟩
  have hres : restrictFinset (_root_.Equiv.swap x y) F hF = _root_.Equiv.swap x' y' := by
    ext z; rcases Finset.mem_insert.mp z.property with hzx | hzy
    · rw [show z = x' from Subtype.ext hzx]; simp [x', y']
    · rw [show z = y' from Subtype.ext (Finset.mem_singleton.mp hzy)]; simp [x', y']
  rw [hres, sign_swap fun h ↦ hxy (congrArg Subtype.val h)]

/-- The finitary sign of `finitarySwap x y` is `1` if `x = y` and `-1` otherwise. -/
@[simp, grind =] theorem finitarySign_finitarySwap {ι : Type*} [DecidableEq ι] (x y : ι) :
    finitarySign ι (finitarySwap x y) = if x = y then 1 else -1 := by
  split_ifs with hxy
  · subst hxy; simp
  · rw [show finitarySwap x y = ⟨_root_.Equiv.swap x y, (finitarySwap x y).property⟩ by ext i; simp]
    exact finitarySign_mk_swap hxy _

/-- Whenever `ι` has at least two distinct elements, `PaperLib.Equiv.Perm.finitarySign ι` is
surjective. -/
theorem finitarySign_surjective (ι : Type*) [Nontrivial ι] :
    Function.Surjective (finitarySign ι) := by
  classical
  intro u; rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
    exact ⟨finitarySwap x y, by simp [finitarySign_finitarySwap, hxy]⟩

/-- On a finite type `ι`, `Equiv.Perm.finitary ι` is canonically isomorphic to `Equiv.Perm ι`. -/
def finitaryMulEquivPerm (ι : Type*) [Finite ι] : finitary ι ≃* Perm ι :=
  ⟨⟨Subtype.val, fun σ ↦ ⟨σ, mem_finitary.mpr (_root_.Set.toFinite _)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `finitaryMulEquivPerm`. -/
theorem finitaryMulEquivPerm_def (ι : Type*) [Finite ι] (σ : finitary ι) :
    finitaryMulEquivPerm ι σ = (σ : Perm ι) := by rfl

/-- Applying `finitaryMulEquivPerm ι` returns the underlying permutation. -/
@[simp, grind =] theorem finitaryMulEquivPerm_apply {ι : Type*} [Finite ι] (σ : finitary ι) :
    finitaryMulEquivPerm ι σ = (σ : Perm ι) := by rfl

/-- Coercing `(finitaryMulEquivPerm ι).symm σ` to `Perm ι` recovers `σ`. -/
@[simp, grind =] theorem coe_finitaryMulEquivPerm_symm_apply {ι : Type*} [Finite ι] (σ : Perm ι) :
    ((finitaryMulEquivPerm ι).symm σ : Perm ι) = σ := by rfl

/-- On a finite decidable type `ι`, `finitarySign ι σ = sign (σ : Perm ι)`. -/
@[simp] theorem finitarySign_eq_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : finitary ι) :
    finitarySign ι σ = sign (σ : Perm ι) := by
  have hF : {i : ι | (σ : Perm ι) i ≠ i} ⊆ ((Finset.univ : Finset ι) : _root_.Set ι) :=
    fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_univ i)
  rw [finitarySign_eq_sign_restrictFinset σ Finset.univ hF]
  exact sign_eq_sign_of_equiv (restrictFinset (σ : Perm ι) Finset.univ hF) (σ : Perm ι)
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- On a finite decidable type `ι`, `finitarySign ι` composed with `(finitaryMulEquivPerm ι).symm`
equals `sign`. -/
theorem finitarySign_finitaryMulEquivPerm_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Perm ι) : finitarySign ι ((finitaryMulEquivPerm ι).symm σ) = sign σ :=
  finitarySign_eq_sign _

/-- Exchanging `[0, N)` with `[N, 2N)` on `ℕ` via `Nat.blockSwap N` has sign `(-1) ^ N`. -/
@[simp, grind =] theorem finitarySign_blockSwap (N : ℕ) :
    finitarySign ℕ ⟨N.blockSwap, mem_finitary.mpr (Nat.finite_compl_fixedBy_blockSwap N)⟩ =
      (-1 : ℤˣ) ^ N := by
  have hF : {i : ℕ | N.blockSwap i ≠ i} ⊆ (Finset.range (N + N) : _root_.Set ℕ) := fun i hi ↦
    Finset.mem_coe.mpr <| Finset.mem_range.mpr <|
      lt_of_not_ge fun hge ↦ hi (Nat.blockSwap_apply_of_le hge)
  rw [finitarySign_eq_sign_restrictFinset _ (Finset.range (N + N)) hF]
  let e : Bool × Fin N ≃ ↥(Finset.range (N + N)) :=
    ⟨fun p ↦ if p.1 then ⟨N + p.2.val, Finset.mem_range.mpr (by omega)⟩
      else ⟨p.2.val, Finset.mem_range.mpr (by omega)⟩,
      fun x ↦ if h : x.val < N then (false, ⟨x.val, h⟩)
        else (true, ⟨x.val - N, by have := Finset.mem_range.mp x.property; omega⟩),
      fun ⟨b, _⟩ ↦ by cases b <;> simp,
      fun x ↦ by
        by_cases h : x.val < N
        · simp [h]
        · simp only [h, ↓reduceDIte, ↓reduceIte]; ext; simp; omega⟩
  rw [(sign_eq_sign_of_equiv
        (_root_.Equiv.prodCongrLeft fun _ : Fin N ↦ _root_.Equiv.swap false true) _ e
      fun ⟨b, i⟩ ↦ by
        cases b <;> ext <;> simp [e, Nat.blockSwap_apply_of_lt i.isLt,
          Nat.blockSwap_apply_add_of_lt i.isLt]).symm,
    sign_prodCongrLeft]
  simp

/-- **Finitary alternating subgroup** $\mathrm{Alt}_{\mathrm{fin}}(\iota) = \ker(\varepsilon_\iota)$
of `finitary ι`, defined without `[DecidableEq ι]`, `[Countable ι]`, or `[Fintype ι]`. -/
noncomputable def finitaryAlternating (ι : Type*) : Subgroup (finitary ι) := (finitarySign ι).ker

/-- Definitional unfolding of `finitaryAlternating` as `(finitarySign ι).ker`. -/
theorem finitaryAlternating_def (ι : Type*) : finitaryAlternating ι = (finitarySign ι).ker := by rfl

/-- Membership in `finitaryAlternating ι` is characterized by having finitary sign `1`. -/
@[simp, grind =] theorem mem_finitaryAlternating {ι : Type*} {σ : finitary ι} :
    σ ∈ finitaryAlternating ι ↔ finitarySign ι σ = 1 := by
  rw [finitaryAlternating_def, MonoidHom.mem_ker]

/-- `finitaryAlternating ι` is normal in `finitary ι`. -/
instance instNormalFinitaryAlternating (ι : Type*) : (finitaryAlternating ι).Normal := by
  rw [finitaryAlternating_def]; infer_instance

/-- **Ambient finitary alternating subgroup**: image of `finitaryAlternating ι` in `Perm ι`. -/
noncomputable def finitaryAlternatingSubgroup (ι : Type*) : Subgroup (Perm ι) :=
  (finitaryAlternating ι).map (finitary ι).subtype

/-- Definitional unfolding of `finitaryAlternatingSubgroup`. -/
theorem finitaryAlternatingSubgroup_def (ι : Type*) :
    finitaryAlternatingSubgroup ι = (finitaryAlternating ι).map (finitary ι).subtype := by rfl

/-- A permutation `σ : Perm ι` lies in `finitaryAlternatingSubgroup ι` iff it is finitary and has
finitary sign `1`. -/
@[grind =] theorem mem_finitaryAlternatingSubgroup {ι : Type*} {σ : Perm ι} :
    σ ∈ finitaryAlternatingSubgroup ι ↔
      ∃ hσ : σ ∈ finitary ι, finitarySign ι ⟨σ, hσ⟩ = 1 := by
  rw [finitaryAlternatingSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨⟨_, hτ⟩, hker, hEq⟩ ↦ hEq ▸ ⟨hτ, mem_finitaryAlternating.mp hker⟩,
    fun ⟨hσ, hsign⟩ ↦ ⟨⟨σ, hσ⟩, mem_finitaryAlternating.mpr hsign, rfl⟩⟩

/-- `finitaryAlternatingSubgroup ι` is contained in `finitary ι`. -/
theorem finitaryAlternatingSubgroup_le_finitary (ι : Type*) :
    finitaryAlternatingSubgroup ι ≤ finitary ι :=
  fun _ hσ ↦ (mem_finitaryAlternatingSubgroup.mp hσ).1

/-- Pulling `finitaryAlternatingSubgroup ι` back along `(finitary ι).subtype` recovers
`finitaryAlternating ι`. -/
theorem comap_subtype_finitaryAlternatingSubgroup (ι : Type*) :
    (finitaryAlternatingSubgroup ι).comap (finitary ι).subtype = finitaryAlternating ι := by
  rw [finitaryAlternatingSubgroup_def]
  exact Subgroup.comap_map_eq_self_of_injective (finitary ι).subtype_injective _

/-- Canonical isomorphism `finitaryAlternating ι ≃* finitaryAlternatingSubgroup ι`. -/
noncomputable def finitaryAlternatingMulEquivSubgroup (ι : Type*) :
    finitaryAlternating ι ≃* finitaryAlternatingSubgroup ι :=
  ((finitaryAlternating ι).equivMapOfInjective (finitary ι).subtype
    (finitary ι).subtype_injective).trans
    (MulEquiv.subgroupCongr (finitaryAlternatingSubgroup_def ι).symm)

/-- Coercing `finitaryAlternatingMulEquivSubgroup ι σ` to `Perm ι` preserves the underlying
permutation. -/
@[simp, grind =] theorem coe_finitaryAlternatingMulEquivSubgroup_apply {ι : Type*}
    (σ : finitaryAlternating ι) :
    ((finitaryAlternatingMulEquivSubgroup ι σ : finitaryAlternatingSubgroup ι) : Perm ι) =
      ((σ : finitary ι) : Perm ι) := by rfl

/-- Coercing `(finitaryAlternatingMulEquivSubgroup ι).symm σ` to `Perm ι` preserves the underlying
permutation. -/
@[simp, grind =] theorem coe_finitaryAlternatingMulEquivSubgroup_symm_apply {ι : Type*}
    (σ : finitaryAlternatingSubgroup ι) :
    (((finitaryAlternatingMulEquivSubgroup ι).symm σ : finitaryAlternating ι) : Perm ι) =
      (σ : Perm ι) :=
  congrArg Subtype.val ((finitaryAlternatingMulEquivSubgroup ι).apply_symm_apply σ)

/-- **Normality of `finitaryAlternatingSubgroup ι` in `Equiv.Perm ι`**. -/
instance instNormalFinitaryAlternatingSubgroup (ι : Type*) :
    (finitaryAlternatingSubgroup ι).Normal where
  conj_mem σ hσ π := by
    rcases mem_finitaryAlternatingSubgroup.mp hσ with ⟨hfin, hsign⟩
    exact mem_finitaryAlternatingSubgroup.mpr
      ⟨conj_mem_finitary π hfin, (finitarySign_conj_perm π ⟨σ, hfin⟩).trans hsign⟩

/-- When `ι` has at least two elements, `finitaryAlternating ι` has index `2` in `finitary ι`. -/
@[simp] theorem index_finitaryAlternating (ι : Type*) [Nontrivial ι] :
    (finitaryAlternating ι).index = 2 := by
  rw [finitaryAlternating_def, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (finitarySign_surjective ι)]
  simp_rw [Subgroup.mem_top, Nat.card_eq_fintype_card, Fintype.card_subtype_true,
    Fintype.card_units_int]

/-- On a finite decidable type `ι`, `finitaryAlternatingSubgroup ι = alternatingGroup ι`. -/
@[simp]
theorem finitaryAlternatingSubgroup_eq_alternatingGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    finitaryAlternatingSubgroup ι = alternatingGroup ι := by
  ext σ; rw [mem_finitaryAlternatingSubgroup, mem_alternatingGroup]
  have hfin : σ ∈ finitary ι := mem_finitary.mpr (_root_.Set.toFinite _)
  exact ⟨fun ⟨_, hs⟩ ↦ (finitarySign_eq_sign ⟨σ, hfin⟩).symm.trans hs,
    fun hs ↦ ⟨hfin, (finitarySign_eq_sign ⟨σ, hfin⟩).trans hs⟩⟩

end FinitarySignAndAlternating

section FiniteEmbeddingsAndSimplicity

/-- Extending permutations of `↥F` by `1` outside `F` gives `Perm ↥F →* finitary ι`. -/
noncomputable def ofFinsetFinitary {ι : Type*} (F : Finset ι) : Perm ↥F →* finitary ι where
  toFun τ :=
    let d : DecidablePred (· ∈ F) := fun _ ↦ Classical.propDecidable _
    ⟨@ofSubtype ι _ d τ, by
      rw [mem_finitary, compl_fixedBy_eq_setOf_ne]
      refine F.finite_toSet.subset fun i hi ↦ ?_
      by_contra hiF; exact hi (@ofSubtype_apply_of_not_mem ι _ d _ τ hiF)⟩
  map_one' := Subtype.ext <| map_one (@ofSubtype ι (· ∈ F) fun _ ↦ Classical.propDecidable _)
  map_mul' τ₁ τ₂ := Subtype.ext <|
    map_mul (@ofSubtype ι (· ∈ F) fun _ ↦ Classical.propDecidable _) τ₁ τ₂

/-- Inside `F`, `ofFinsetFinitary F τ` acts as `τ`. -/
@[simp, grind =]
theorem ofFinsetFinitary_apply_mem {ι : Type*} (F : Finset ι) (τ : Perm ↥F) {i : ι} (hi : i ∈ F) :
    (ofFinsetFinitary F τ : Perm ι) i = τ ⟨i, hi⟩ :=
  @ofSubtype_apply_of_mem ι _ (fun _ ↦ Classical.propDecidable _) _ τ hi

/-- Applying `ofFinsetFinitary F τ` to a coerced subtype element `x : ↥F` yields `τ x`. -/
@[grind =]
theorem ofFinsetFinitary_apply_coe {ι : Type*} (F : Finset ι) (τ : Perm ↥F) (x : ↥F) :
    (ofFinsetFinitary F τ : Perm ι) x = τ x := ofFinsetFinitary_apply_mem F τ x.property

/-- Outside `F`, `ofFinsetFinitary F τ` acts as the identity. -/
@[simp, grind =]
theorem ofFinsetFinitary_apply_notMem {ι : Type*} (F : Finset ι) (τ : Perm ↥F) {i : ι}
    (hi : i ∉ F) : (ofFinsetFinitary F τ : Perm ι) i = i :=
  @ofSubtype_apply_of_not_mem ι _ (fun _ ↦ Classical.propDecidable _) _ τ hi

/-- On a decidable type, the underlying permutation of `ofFinsetFinitary F τ` is `ofSubtype τ`. -/
theorem coe_ofFinsetFinitary_eq_ofSubtype {ι : Type*} [DecidableEq ι] (F : Finset ι) (τ : Perm ↥F) :
    (ofFinsetFinitary F τ : Perm ι) = ofSubtype τ := by
  ext i; by_cases hi : i ∈ F
  · rw [ofFinsetFinitary_apply_mem F τ hi, ofSubtype_apply_of_mem τ hi]
  · rw [ofFinsetFinitary_apply_notMem F τ hi, ofSubtype_apply_of_not_mem τ hi]

/-- The moved points of `ofFinsetFinitary F τ` are contained in `F`. -/
theorem setOf_ne_ofFinsetFinitary_subset {ι : Type*} (F : Finset ι) (τ : Perm ↥F) :
    {i : ι | (ofFinsetFinitary F τ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι) := by
  intro i hi; by_contra hiF; exact hi (ofFinsetFinitary_apply_notMem F τ hiF)

/-- Restricting `ofFinsetFinitary F τ` back to `F` recovers `τ`. -/
@[simp, grind =] theorem restrictFinset_ofFinsetFinitary {ι : Type*} (F : Finset ι) (τ : Perm ↥F)
    (hF : {i : ι | (ofFinsetFinitary F τ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι) :=
      setOf_ne_ofFinsetFinitary_subset F τ) :
    restrictFinset (ofFinsetFinitary F τ : Perm ι) F hF = τ := by
  ext x; exact ofFinsetFinitary_apply_coe F τ x

/-- Extending the restriction of `σ` to `F` back to `finitary ι` recovers `σ`. -/
@[simp, grind =] theorem ofFinsetFinitary_restrictFinset {ι : Type*} (σ : finitary ι) (F : Finset ι)
    (hF : {i : ι | (σ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι)) :
    ofFinsetFinitary F (restrictFinset (σ : Perm ι) F hF) = σ := by
  ext i; by_cases hi : i ∈ F
  · rw [ofFinsetFinitary_apply_mem F _ hi]; rfl
  · rw [ofFinsetFinitary_apply_notMem F _ hi]; by_contra hne; exact hi (hF (Ne.symm hne))

/-- Extending permutations from `↥F` to `finitary ι` via `ofFinsetFinitary F` is injective. -/
theorem ofFinsetFinitary_injective {ι : Type*} (F : Finset ι) :
    Function.Injective (ofFinsetFinitary F) := fun _ _ h ↦ by
  ext x; simpa only [ofFinsetFinitary_apply_coe, Subtype.coe_inj] using
    congrArg (fun σ : finitary ι ↦ (σ : Perm ι) x) h

/-- Sign compatibility: `finitarySign ι (ofFinsetFinitary F τ) = sign τ`. -/
@[simp, grind =]
theorem finitarySign_ofFinsetFinitary {ι : Type*} (F : Finset ι) [DecidableEq ↥F] (τ : Perm ↥F) :
    finitarySign ι (ofFinsetFinitary F τ) = sign τ := by
  rw [finitarySign_eq_sign_restrictFinset (ofFinsetFinitary F τ) F
    (setOf_ne_ofFinsetFinitary_subset F τ), restrictFinset_ofFinsetFinitary]

/-- Composing `finitarySign ι` with `ofFinsetFinitary F` yields the finite sign homomorphism on
`Perm ↥F`. -/
@[simp] theorem finitarySign_comp_ofFinsetFinitary {ι : Type*} (F : Finset ι) [DecidableEq ↥F] :
    (finitarySign ι).comp (ofFinsetFinitary F) = sign :=
  MonoidHom.ext (finitarySign_ofFinsetFinitary F)

/-- A finitary permutation lies in the range of `ofFinsetFinitary F` iff its finitary support is
contained in `F`. -/
theorem mem_range_ofFinsetFinitary_iff {ι : Type*} (F : Finset ι) {σ : finitary ι} :
    σ ∈ (ofFinsetFinitary F).range ↔ finitarySupport σ ⊆ F := by
  refine ⟨fun ⟨τ, hτ⟩ i hi ↦
    setOf_ne_ofFinsetFinitary_subset F τ (mem_finitarySupport.mp (hτ ▸ hi)),
    fun hsub ↦ ⟨restrictFinset (σ : Perm ι) F fun _ hi ↦ hsub (mem_finitarySupport.mpr hi),
      ofFinsetFinitary_restrictFinset σ F _⟩⟩

/-- Extending even permutations of `↥F` by `1` outside `F` into `finitaryAlternating ι`. -/
noncomputable def ofFinsetFinitaryAlternating {ι : Type*} (F : Finset ι) [DecidableEq ↥F] :
    alternatingGroup ↥F →* finitaryAlternating ι where
  toFun τ := ⟨ofFinsetFinitary F τ.val, by
    rw [mem_finitaryAlternating, finitarySign_ofFinsetFinitary]
    exact mem_alternatingGroup.mp τ.property⟩
  map_one' := Subtype.ext (map_one (ofFinsetFinitary F))
  map_mul' τ₁ τ₂ := Subtype.ext (map_mul (ofFinsetFinitary F) τ₁.val τ₂.val)

/-- Coercing `ofFinsetFinitaryAlternating F τ` to `finitary ι` yields `ofFinsetFinitary F τ`. -/
@[simp, grind =] theorem coe_ofFinsetFinitaryAlternating {ι : Type*} (F : Finset ι) [DecidableEq ↥F]
    (τ : alternatingGroup ↥F) :
    (ofFinsetFinitaryAlternating F τ : finitary ι) = ofFinsetFinitary F (τ : Perm ↥F) := by rfl

/-- Extending finite alternating permutations via `ofFinsetFinitaryAlternating F` is injective. -/
theorem ofFinsetFinitaryAlternating_injective {ι : Type*} (F : Finset ι) [DecidableEq ↥F] :
    Function.Injective (ofFinsetFinitaryAlternating F) := fun _ _ h ↦
  Subtype.ext <| ofFinsetFinitary_injective F (congrArg Subtype.val h)

/-- An element of `finitaryAlternating ι` lies in the range of `ofFinsetFinitaryAlternating F` iff
its finitary support is contained in `F`. -/
theorem mem_range_ofFinsetFinitaryAlternating_iff {ι : Type*} (F : Finset ι) [DecidableEq ↥F]
    {σ : finitaryAlternating ι} :
    σ ∈ (ofFinsetFinitaryAlternating F).range ↔ finitarySupport (σ : finitary ι) ⊆ F := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ (mem_range_ofFinsetFinitary_iff F).mp ⟨τ.val, rfl⟩, fun hsub ↦ ?_⟩
  have hF : {i : ι | ((σ : finitary ι) : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι) :=
    fun _ hi ↦ hsub (mem_finitarySupport.mpr hi)
  refine ⟨⟨restrictFinset ((σ : finitary ι) : Perm ι) F hF, ?_⟩,
    Subtype.ext (ofFinsetFinitary_restrictFinset (σ : finitary ι) F hF)⟩
  rw [mem_alternatingGroup, ← finitarySign_eq_sign_restrictFinset (σ : finitary ι) F hF]
  exact mem_finitaryAlternating.mp σ.property

/-- **Directed-union exhaustion of `finitaryAlternating ι` (`iSup` form)**. -/
theorem iSup_range_ofFinsetFinitaryAlternating (ι : Type*) :
    (⨆ F : Finset ι,
      (@ofFinsetFinitaryAlternating ι F (Classical.typeDecidableEq ↥F)).range) = ⊤ :=
  eq_top_iff.mpr fun σ _ ↦ Subgroup.mem_iSup_of_mem (finitarySupport (σ : finitary ι)) <|
    (@mem_range_ofFinsetFinitaryAlternating_iff ι (finitarySupport (σ : finitary ι))
      (Classical.typeDecidableEq _) σ).mpr Finset.Subset.rfl

/-- **Directed-union exhaustion of `finitaryAlternating ι` (set-theoretic union form)**. -/
theorem iUnion_coe_range_ofFinsetFinitaryAlternating (ι : Type*) :
    (⋃ F : Finset ι,
      ((@ofFinsetFinitaryAlternating ι F (Classical.typeDecidableEq ↥F)).range :
        _root_.Set (finitaryAlternating ι))) = _root_.Set.univ := by
  ext σ; simp only [_root_.Set.mem_iUnion, SetLike.mem_coe, _root_.Set.mem_univ, iff_true]
  exact ⟨finitarySupport (σ : finitary ι),
    (@mem_range_ofFinsetFinitaryAlternating_iff ι (finitarySupport (σ : finitary ι))
      (Classical.typeDecidableEq _) σ).mpr Finset.Subset.rfl⟩

/-- Decidability-free predicate asserting that `σ : Perm ι` is a `3`-cycle `(a b c)`. -/
def IsFinitaryThreeCycle {ι : Type*} (σ : Perm ι) : Prop :=
  ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    σ a = b ∧ σ b = c ∧ σ c = a ∧ ∀ x : ι, x ≠ a → x ≠ b → x ≠ c → σ x = x

/-- Unfolding `IsFinitaryThreeCycle σ` into the existential characterization of a `3`-cycle. -/
@[grind =] theorem isFinitaryThreeCycle_iff {ι : Type*} {σ : Perm ι} :
    IsFinitaryThreeCycle σ ↔
      ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        σ a = b ∧ σ b = c ∧ σ c = a ∧ ∀ x : ι, x ≠ a → x ≠ b → x ≠ c → σ x = x := Iff.rfl

/-- On a decidable type, `IsFinitaryThreeCycle σ` iff `σ = swap a b * swap b c` (`a, b, c` ≠). -/
theorem isFinitaryThreeCycle_iff_exists_swap_mul_swap {ι : Type*} [DecidableEq ι] {σ : Perm ι} :
    IsFinitaryThreeCycle σ ↔
      ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        σ = _root_.Equiv.swap a b * _root_.Equiv.swap b c := by
  refine ⟨fun ⟨a, b, c, hab, hac, hbc, ha, hb, hc, hfix⟩ ↦
    ⟨a, b, c, hab, hac, hbc, _root_.Equiv.ext fun x ↦ ?_⟩,
    fun ⟨a, b, c, hab, hac, hbc, hEq⟩ ↦ hEq ▸ ⟨a, b, c, hab, hac, hbc,
      by rw [mul_apply, _root_.Equiv.swap_apply_of_ne_of_ne hab hac, _root_.Equiv.swap_apply_left],
      by
        rw [mul_apply, _root_.Equiv.swap_apply_left,
          _root_.Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm],
      by rw [mul_apply, _root_.Equiv.swap_apply_right, _root_.Equiv.swap_apply_right],
      fun x hxa hxb hxc ↦ by
        rw [mul_apply, _root_.Equiv.swap_apply_of_ne_of_ne hxb hxc,
          _root_.Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩⟩
  rcases eq_or_ne x a with rfl | hxa
  · rw [ha, mul_apply, _root_.Equiv.swap_apply_of_ne_of_ne hab hac, _root_.Equiv.swap_apply_left]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [hb, mul_apply, _root_.Equiv.swap_apply_left,
        _root_.Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · rcases eq_or_ne x c with rfl | hxc
      · rw [hc, mul_apply, _root_.Equiv.swap_apply_right, _root_.Equiv.swap_apply_right]
      · rw [hfix x hxa hxb hxc, mul_apply, _root_.Equiv.swap_apply_of_ne_of_ne hxb hxc,
          _root_.Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Every `3`-cycle belongs to `Equiv.Perm.finitary ι`. -/
theorem IsFinitaryThreeCycle.mem_finitary {ι : Type*} {σ : Perm ι}
    (h : IsFinitaryThreeCycle σ) : σ ∈ finitary ι := by
  rcases h with ⟨a, b, c, _, _, _, _, _, _, hfix⟩
  rw [_root_.Equiv.Perm.mem_finitary, compl_fixedBy_eq_setOf_ne]
  refine (({a, b, c} : _root_.Set ι).toFinite).subset fun x hx ↦ ?_
  by_contra hnot; simp only [_root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff,
    not_or] at hnot
  exact hx (hfix x hnot.1 hnot.2.1 hnot.2.2)

/-- Every `3`-cycle has finitary sign `1` and belongs to `finitaryAlternatingSubgroup ι`. -/
theorem IsFinitaryThreeCycle.mem_finitaryAlternatingSubgroup {ι : Type*} {σ : Perm ι}
    (h : IsFinitaryThreeCycle σ) : σ ∈ finitaryAlternatingSubgroup ι := by
  classical
  have hfin : σ ∈ finitary ι := h.mem_finitary
  rcases isFinitaryThreeCycle_iff_exists_swap_mul_swap.mp h with ⟨a, b, c, hab, _, hbc, rfl⟩
  refine Equiv.Perm.mem_finitaryAlternatingSubgroup.mpr ⟨hfin, ?_⟩
  rw [show (⟨_root_.Equiv.swap a b * _root_.Equiv.swap b c, hfin⟩ : finitary ι) =
      finitarySwap a b * finitarySwap b c by ext x; simp,
    map_mul, finitarySign_finitarySwap, finitarySign_finitarySwap, ite_eq_right hab,
    ite_eq_right hbc]
  decide

private lemma isFinitaryThreeCycle_ofFinsetFinitary_of_isThreeCycle {ι : Type*} (F : Finset ι)
    [DecidableEq ↥F] {τ : Perm ↥F} (hτ : τ.IsThreeCycle) :
    IsFinitaryThreeCycle (ofFinsetFinitary F τ : Perm ι) := by
  obtain ⟨x, hx⟩ := hτ.isCycle.nonempty_supportFinset
  have hnodup := hτ.nodup_iff_mem_supportFinset.mpr hx
  have heq := hτ.eq_swap_mul_swap_iff_mem_supportFinset.mpr hx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hx1, hx2⟩, hx12, _⟩
  have hcb : τ (τ (τ x)) = x := by
    simpa [pow_succ, mul_apply] using
      show (τ ^ 3) x = x by rw [← hτ.orderOf, pow_orderOf_eq_one, one_apply]
  refine ⟨x.val, (τ x).val, (τ (τ x)).val, fun h ↦ hx1 (Subtype.ext h), fun h ↦ hx2 (Subtype.ext h),
    fun h ↦ hx12 (Subtype.ext h), by simp, by simp, by simpa using congrArg Subtype.val hcb,
    fun y hya hyb hyc ↦ ?_⟩
  by_cases hyF : y ∈ F
  · rw [ofFinsetFinitary_apply_mem F τ hyF]
    refine congrArg Subtype.val (show τ ⟨y, hyF⟩ = ⟨y, hyF⟩ from ?_)
    let y' : ↥F := ⟨y, hyF⟩
    rw [heq, mul_apply,
      _root_.Equiv.swap_apply_of_ne_of_ne
        (show y' ≠ τ x from fun h ↦ hyb (congrArg Subtype.val h))
        (show y' ≠ τ (τ x) from fun h ↦ hyc (congrArg Subtype.val h)),
      _root_.Equiv.swap_apply_of_ne_of_ne
        (show y' ≠ x from fun h ↦ hya (congrArg Subtype.val h))
        (show y' ≠ τ x from fun h ↦ hyb (congrArg Subtype.val h))]
  · exact ofFinsetFinitary_apply_notMem F τ hyF

/-- **Generation of `finitaryAlternating ι` by `3`-cycles**. -/
theorem closure_finitary_isFinitaryThreeCycle (ι : Type*) :
    Subgroup.closure {σ : finitary ι | IsFinitaryThreeCycle (σ : Perm ι)} =
      finitaryAlternating ι := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun σ hσ ↦
    mem_finitaryAlternating.mpr (mem_finitaryAlternatingSubgroup.mp
      hσ.mem_finitaryAlternatingSubgroup).2) fun σ hσ ↦ ?_
  let F : Finset ι := finitarySupport σ
  let dF : DecidableEq ↥F := Classical.typeDecidableEq ↥F
  have hF : {i : ι | (σ : Perm ι) i ≠ i} ⊆ (F : _root_.Set ι) := setOf_ne_subset_finitarySupport σ
  let τ : Perm ↥F := restrictFinset (σ : Perm ι) F hF
  have hτ : τ ∈ @alternatingGroup ↥F _ dF := by
    rw [@mem_alternatingGroup ↥F _ dF, ← @finitarySign_eq_sign_restrictFinset ι σ F dF hF]
    exact mem_finitaryAlternating.mp hσ
  rw [← @closure_three_cycles_eq_alternating ↥F _ dF] at hτ
  have hmap := ((Subgroup.closure_le _).mpr fun _ hρ ↦ Subgroup.subset_closure
    (@isFinitaryThreeCycle_ofFinsetFinitary_of_isThreeCycle ι F dF _ hρ) :
    Subgroup.closure {ρ : Perm ↥F | ρ.IsThreeCycle} ≤
      (Subgroup.closure {σ' : finitary ι | IsFinitaryThreeCycle (σ' : Perm ι)}).comap
        (ofFinsetFinitary F)) hτ
  rwa [Subgroup.mem_comap, ofFinsetFinitary_restrictFinset] at hmap

/-- **Generation of `finitaryAlternating ι` by `3`-cycles (intrinsic `⊤` form)**. -/
theorem closure_isFinitaryThreeCycle_eq_top (ι : Type*) :
    Subgroup.closure
        {σ : finitaryAlternating ι | IsFinitaryThreeCycle ((σ : finitary ι) : Perm ι)} = ⊤ := by
  rw [eq_top_iff]; intro σ _
  have hmem : (σ : finitary ι) ∈
      Subgroup.closure {τ : finitary ι | IsFinitaryThreeCycle (τ : Perm ι)} := by
    rw [closure_finitary_isFinitaryThreeCycle]; exact σ.property
  rcases ((Subgroup.closure_le _).mpr fun τ hτ ↦
    ⟨⟨τ, by rw [← closure_finitary_isFinitaryThreeCycle]; exact Subgroup.subset_closure hτ⟩,
      Subgroup.subset_closure hτ, rfl⟩ :
    Subgroup.closure {τ : finitary ι | IsFinitaryThreeCycle (τ : Perm ι)} ≤
      (Subgroup.closure
        {ρ : finitaryAlternating ι | IsFinitaryThreeCycle ((ρ : finitary ι) : Perm ι)}).map
        (finitaryAlternating ι).subtype) hmem with ⟨ρ, hρ, hρ_eq⟩
  exact Subtype.ext hρ_eq ▸ hρ

/-- **Generation of `finitaryAlternatingSubgroup ι` by ambient `3`-cycles**. -/
theorem closure_perm_isFinitaryThreeCycle (ι : Type*) :
    Subgroup.closure {σ : Perm ι | IsFinitaryThreeCycle σ} = finitaryAlternatingSubgroup ι := by
  rw [finitaryAlternatingSubgroup_def, ← closure_finitary_isFinitaryThreeCycle,
    MonoidHom.map_closure]
  congr 1; ext σ
  exact ⟨fun hσ ↦ ⟨⟨σ, hσ.mem_finitary⟩, hσ, rfl⟩, fun ⟨_, hτ, hEq⟩ ↦ hEq ▸ hτ⟩

/-- Because `ℤˣ` is abelian, `_root_.commutator (finitary ι) ≤ finitaryAlternating ι`. -/
theorem commutator_finitary_le_finitaryAlternating (ι : Type*) :
    _root_.commutator (finitary ι) ≤ finitaryAlternating ι := by
  rw [finitaryAlternating_def, _root_.commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨σ, τ, rfl⟩
  simp [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute,
    Commute.all]

/-- **Derived subgroup of `finitary ι`**: `commutator (finitary ι) = finitaryAlternating ι`. -/
@[simp] theorem commutator_finitary_eq_finitaryAlternating (ι : Type*) :
    _root_.commutator (finitary ι) = finitaryAlternating ι := by
  classical
  refine le_antisymm (commutator_finitary_le_finitaryAlternating ι) ?_
  rw [← closure_finitary_isFinitaryThreeCycle, Subgroup.closure_le]; intro σ hσ
  rcases isFinitaryThreeCycle_iff_exists_swap_mul_swap.mp hσ with ⟨a, b, c, hab, hac, hbc, hEq⟩
  let F : Finset ι := {a, b, c}
  let a' : ↥F := ⟨a, by simp [F]⟩; let b' : ↥F := ⟨b, by simp [F]⟩; let c' : ↥F := ⟨c, by simp [F]⟩
  have hab' : a' ≠ b' := fun h ↦ hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h ↦ hac (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h ↦ hbc (congrArg Subtype.val h)
  have hcommF :
      _root_.Equiv.swap a' b' * _root_.Equiv.swap b' c' =
        ⁅_root_.Equiv.swap a' b', _root_.Equiv.swap a' c'⁆ := by
    ext z; rcases Finset.mem_insert.mp z.property with hza | hzb
    · rw [show z = a' from Subtype.ext hza]
      simp [commutatorElement_def, mul_apply, hab', hac', hac'.symm, hbc'.symm,
        _root_.Equiv.swap_apply_of_ne_of_ne]
    · rcases Finset.mem_insert.mp hzb with hzb' | hzc
      · rw [show z = b' from Subtype.ext hzb']
        simp [commutatorElement_def, mul_apply, hab'.symm, hac'.symm, hbc', hbc'.symm,
          _root_.Equiv.swap_apply_of_ne_of_ne]
      · rw [show z = c' from Subtype.ext (Finset.mem_singleton.mp hzc)]
        simp [commutatorElement_def, mul_apply, hab'.symm, hbc',
          _root_.Equiv.swap_apply_of_ne_of_ne]
  have hσ_eq : σ = ofFinsetFinitary F (_root_.Equiv.swap a' b' * _root_.Equiv.swap b' c') :=
    Subtype.ext <| by
      rw [hEq, coe_ofFinsetFinitary_eq_ofSubtype, map_mul, ofSubtype_swap_eq, ofSubtype_swap_eq]
  rw [hσ_eq, hcommF, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For `Nonempty (Fin 3 ↪ ι)`, `commutator (finitary ι) = finitaryAlternating ι` is nontrivial. -/
theorem commutator_finitary_eq_finitaryAlternating_of_three {ι : Type*}
    (h3 : Nonempty (Fin 3 ↪ ι)) :
    _root_.commutator (finitary ι) = finitaryAlternating ι ∧
      Nontrivial (finitaryAlternating ι) := by
  refine ⟨commutator_finitary_eq_finitaryAlternating ι, ?_⟩
  classical
  rcases h3 with ⟨e⟩; let F : Finset ι := Finset.univ.map e
  have hnt : Nontrivial (alternatingGroup ↥F) :=
    alternatingGroup.nontrivial_of_three_le_card
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; simp [F])
  exact (ofFinsetFinitaryAlternating_injective F).nontrivial

/-- On any infinite type `ι`, `_root_.commutator (finitary ι) = finitaryAlternating ι`. -/
theorem commutator_finitary_eq_finitaryAlternating_of_infinite (ι : Type*) [Infinite ι] :
    _root_.commutator (finitary ι) = finitaryAlternating ι :=
  (commutator_finitary_eq_finitaryAlternating_of_three
    ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding ι)⟩).1

/-- **Perfection**: for `Nonempty (Fin 5 ↪ ι)`, `commutator (finitaryAlternating ι) = ⊤`. -/
theorem commutator_finitaryAlternating_eq_top {ι : Type*} (h5 : Nonempty (Fin 5 ↪ ι)) :
    _root_.commutator (finitaryAlternating ι) = ⊤ := by
  classical
  rcases h5 with ⟨e5⟩; let F₀ : Finset ι := Finset.univ.map e5
  rw [eq_top_iff]; intro σ _
  let F : Finset ι := F₀ ∪ finitarySupport (σ : finitary ι)
  have hcard : 5 ≤ Nat.card ↥F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (by simp [F₀] : 5 = F₀.card).le.trans (Finset.card_le_card Finset.subset_union_left)
  rcases (mem_range_ofFinsetFinitaryAlternating_iff F).mpr Finset.subset_union_right with ⟨τ, hEq⟩
  have hτ : τ ∈ _root_.commutator (alternatingGroup ↥F) := by
    rw [commutator_alternatingGroup_eq_top hcard]; exact Subgroup.mem_top τ
  have hmap : (_root_.commutator (alternatingGroup ↥F)).map (ofFinsetFinitaryAlternating F) ≤
      _root_.commutator (finitaryAlternating ι) := by
    rw [_root_.map_commutator_eq, _root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  rw [← hEq]; exact hmap (Subgroup.mem_map_of_mem (ofFinsetFinitaryAlternating F) hτ)

/-- On any infinite type `ι`, `_root_.commutator (finitaryAlternating ι) = ⊤`. -/
theorem commutator_finitaryAlternating_eq_top_of_infinite (ι : Type*) [Infinite ι] :
    _root_.commutator (finitaryAlternating ι) = ⊤ :=
  commutator_finitaryAlternating_eq_top ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding ι)⟩

/-- **Simplicity**: for `Nonempty (Fin 5 ↪ ι)`, `finitaryAlternating ι` is a simple group. -/
theorem isSimpleGroup_finitaryAlternating {ι : Type*} (h5 : Nonempty (Fin 5 ↪ ι)) :
    IsSimpleGroup (finitaryAlternating ι) := by
  classical
  rcases h5 with ⟨e5⟩; let F₀ : Finset ι := Finset.univ.map e5
  have hnt₀ : Nontrivial (alternatingGroup ↥F₀) :=
    alternatingGroup.nontrivial_of_three_le_card
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; simp [F₀])
  have hnt : Nontrivial (finitaryAlternating ι) :=
    (ofFinsetFinitaryAlternating_injective F₀).nontrivial
  refine { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top_of_normal := fun N hN ↦ ?_ }
  rw [or_iff_not_imp_left]; intro hN_ne_bot
  obtain ⟨σ, hσN, hσ_ne⟩ := (Subgroup.bot_or_exists_ne_one N).resolve_left hN_ne_bot
  rw [eq_top_iff]; intro τ _
  let F : Finset ι := F₀ ∪ finitarySupport (σ : finitary ι) ∪ finitarySupport (τ : finitary ι)
  have hF₀ : F₀ ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have hFσ : finitarySupport (σ : finitary ι) ⊆ F :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hcardF : 5 ≤ Nat.card ↥F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (by simp [F₀] : 5 = F₀.card).le.trans (Finset.card_le_card hF₀)
  obtain ⟨σ₀, hσ₀⟩ := (mem_range_ofFinsetFinitaryAlternating_iff F).mpr hFσ
  obtain ⟨τ₀, hτ₀⟩ :=
    (mem_range_ofFinsetFinitaryAlternating_iff F).mpr (Finset.subset_union_right : _ ⊆ F)
  have hσ₀_ne : σ₀ ≠ 1 := fun h1 ↦ hσ_ne (by rw [← hσ₀, h1, map_one])
  let K : Subgroup (alternatingGroup ↥F) := N.comap (ofFinsetFinitaryAlternating F)
  have hK_norm : K.Normal := hN.comap (ofFinsetFinitaryAlternating F)
  have hsimF : IsSimpleGroup (alternatingGroup ↥F) := alternatingGroup.isSimpleGroup hcardF
  have hK_top : K = ⊤ := hK_norm.eq_bot_or_eq_top.resolve_left fun hK_bot ↦ hσ₀_ne <| by
    have hmemK : σ₀ ∈ K := by change ofFinsetFinitaryAlternating F σ₀ ∈ N; rwa [hσ₀]
    rwa [hK_bot, Subgroup.mem_bot] at hmemK
  have hτ₀_mem : τ₀ ∈ K := hK_top ▸ Subgroup.mem_top τ₀
  change ofFinsetFinitaryAlternating F τ₀ ∈ N at hτ₀_mem; rwa [hτ₀] at hτ₀_mem

/-- **Schreier–Ulam simplicity**: on any infinite `ι`, `finitaryAlternating ι` is simple. -/
instance instIsSimpleGroupFinitaryAlternating (ι : Type*) [Infinite ι] :
    IsSimpleGroup (finitaryAlternating ι) :=
  isSimpleGroup_finitaryAlternating ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding ι)⟩

/-- **Schreier–Ulam normal-subgroup dichotomy**: for `Nonempty (Fin 5 ↪ ι)`, every normal subgroup
of `finitary ι` equals `⊥`, `finitaryAlternating ι`, or `⊤`. -/
theorem normal_subgroup_finitary_eq {ι : Type*} (h5 : Nonempty (Fin 5 ↪ ι))
    (N : Subgroup (finitary ι)) [hN : N.Normal] :
    N = ⊥ ∨ N = finitaryAlternating ι ∨ N = ⊤ := by
  classical
  have hsim : IsSimpleGroup (finitaryAlternating ι) := isSimpleGroup_finitaryAlternating h5
  let K : Subgroup (finitaryAlternating ι) := N.subgroupOf (finitaryAlternating ι)
  have hK_norm : K.Normal := Subgroup.normal_subgroupOf
  rcases hK_norm.eq_bot_or_eq_top with hK_bot | hK_top
  · refine Or.inl (eq_bot_iff.mpr fun n hn ↦ ?_)
    rw [Subgroup.mem_bot]; by_contra hn_ne
    obtain ⟨x, hyx⟩ : ∃ x : ι, (n : Perm ι) x ≠ x := by
      by_contra! hall; exact hn_ne (by ext x; exact hall x)
    set y : ι := (n : Perm ι) x
    rcases h5 with ⟨e5⟩; let S5 : Finset ι := Finset.univ.map e5
    have hone_lt : 1 < (S5 \ ({x, y} : Finset ι)).card := by
      have hcardS5 : S5.card = 5 := by simp [S5]
      have hcardxy : ({x, y} : Finset ι).card ≤ 2 := Finset.card_insert_le x {y}
      have hle := Finset.le_card_sdiff ({x, y} : Finset ι) S5; omega
    obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp hone_lt
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz hw
    let a_perm : Perm ι := _root_.Equiv.swap y z * _root_.Equiv.swap z w
    have ha3 : IsFinitaryThreeCycle a_perm :=
      isFinitaryThreeCycle_iff_exists_swap_mul_swap.mpr
        ⟨y, z, w, Ne.symm hz.2.2, Ne.symm hw.2.2, hzw, rfl⟩
    rcases mem_finitaryAlternatingSubgroup.mp ha3.mem_finitaryAlternatingSubgroup with
      ⟨ha_fin, ha_sign⟩
    let a : finitary ι := ⟨a_perm, ha_fin⟩
    have ha_alt : a ∈ finitaryAlternating ι := mem_finitaryAlternating.mpr ha_sign
    have hcomm_mem_N : ⁅n, a⁆ ∈ N := by
      simpa [commutatorElement_def, mul_assoc] using
        N.mul_mem hn (hN.conj_mem n⁻¹ (N.inv_mem hn) a)
    have hcomm_mem_alt : ⁅n, a⁆ ∈ finitaryAlternating ι := by
      simpa [commutatorElement_def, mul_assoc] using
        (finitaryAlternating ι).mul_mem ((instNormalFinitaryAlternating ι).conj_mem a ha_alt n)
          ((finitaryAlternating ι).inv_mem ha_alt)
    have hcomm_K : (⟨⁅n, a⁆, hcomm_mem_alt⟩ : finitaryAlternating ι) ∈ K := hcomm_mem_N
    rw [hK_bot, Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one,
      commutatorElement_eq_one_iff_commute] at hcomm_K
    have heval := congrArg (fun σ : finitary ι ↦ (σ : Perm ι) x) hcomm_K.symm
    change a_perm y = (n : Perm ι) (a_perm x) at heval
    have hax : a_perm x = x := by
      simp only [a_perm, mul_apply]
      rw [_root_.Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.2.1) (Ne.symm hw.2.1),
        _root_.Equiv.swap_apply_of_ne_of_ne hyx.symm (Ne.symm hz.2.1)]
    have hay : a_perm y = z := by
      simp only [a_perm, mul_apply]
      rw [_root_.Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.2.2) (Ne.symm hw.2.2),
        _root_.Equiv.swap_apply_left]
    rw [hay, hax] at heval; exact hz.2.2 heval
  · have halt_le : finitaryAlternating ι ≤ N := fun σ hσ ↦
      show (⟨σ, hσ⟩ : finitaryAlternating ι) ∈ K from hK_top ▸ Subgroup.mem_top _
    by_cases hN_top : N = ⊤
    · exact Or.inr (Or.inr hN_top)
    · refine Or.inr (Or.inl (le_antisymm ?_ halt_le))
      obtain ⟨g, hgN⟩ : ∃ g : finitary ι, g ∉ N := by
        by_contra! hall; exact hN_top (eq_top_iff.mpr fun g _ ↦ hall g)
      have hg_sign : finitarySign ι g = -1 :=
        (Int.units_eq_one_or (finitarySign ι g)).resolve_left fun h1 ↦
          hgN (halt_le (mem_finitaryAlternating.mpr h1))
      intro σ hσN; rw [mem_finitaryAlternating]
      refine (Int.units_eq_one_or (finitarySign ι σ)).resolve_right fun hm1 ↦ hgN ?_
      have hmul_alt : σ⁻¹ * g ∈ finitaryAlternating ι := by
        rw [mem_finitaryAlternating, map_mul, finitarySign_inv, hm1, hg_sign]; decide
      exact mul_inv_cancel_left σ g ▸ N.mul_mem hσN (halt_le hmul_alt)

/-- On any infinite `ι`, every normal subgroup of `finitary ι` is `⊥`, `finitaryAlternating ι`,
or `⊤`. -/
theorem normal_subgroup_finitary_eq_of_infinite {ι : Type*} [Infinite ι]
    (N : Subgroup (finitary ι)) [N.Normal] :
    N = ⊥ ∨ N = finitaryAlternating ι ∨ N = ⊤ :=
  normal_subgroup_finitary_eq ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding ι)⟩ N

/-- **Ambient Schreier–Ulam dichotomy**: for `Nonempty (Fin 5 ↪ ι)`, every normal `M ≤ finitary ι`
in `Perm ι` equals `⊥`, `finitaryAlternatingSubgroup ι`, or `finitary ι`. -/
theorem normal_subgroup_le_finitary_eq {ι : Type*} (h5 : Nonempty (Fin 5 ↪ ι))
    (M : Subgroup (Perm ι)) [hM_norm : M.Normal] (hM : M ≤ finitary ι) :
    M = ⊥ ∨ M = finitaryAlternatingSubgroup ι ∨ M = finitary ι := by
  let N : Subgroup (finitary ι) := M.comap (finitary ι).subtype
  have hN_norm : N.Normal := hM_norm.comap (finitary ι).subtype
  have hmap : N.map (finitary ι).subtype = M := by
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype]; exact inf_eq_right.mpr hM
  rcases normal_subgroup_finitary_eq h5 N with hbot | halt | htop
  · exact Or.inl (by rw [← hmap, hbot, Subgroup.map_bot])
  · exact Or.inr (Or.inl (by rw [← hmap, halt, ← finitaryAlternatingSubgroup_def]))
  · exact Or.inr (Or.inr (by rw [← hmap, htop, Subgroup.map_top, Subgroup.range_subtype]))

/-- On any infinite `ι`, every normal `M ≤ finitary ι` in `Perm ι` equals `⊥`,
`finitaryAlternatingSubgroup ι`, or `finitary ι`. -/
theorem normal_subgroup_le_finitary_eq_of_infinite {ι : Type*} [Infinite ι]
    (M : Subgroup (Perm ι)) [M.Normal] (hM : M ≤ finitary ι) :
    M = ⊥ ∨ M = finitaryAlternatingSubgroup ι ∨ M = finitary ι :=
  normal_subgroup_le_finitary_eq ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding ι)⟩ M hM

end FiniteEmbeddingsAndSimplicity

section SharpnessAndWitnesses

/-- **Sharpness on `Fin 4`**: `finitaryAlternating (Fin 4)` is not a simple group. -/
theorem not_isSimpleGroup_finitaryAlternating_fin_four :
    ¬ IsSimpleGroup (finitaryAlternating (Fin 4)) := fun hsim ↦ by
  let e : finitaryAlternating (Fin 4) ≃* alternatingGroup (Fin 4) :=
    (finitaryAlternatingMulEquivSubgroup (Fin 4)).trans
      (MulEquiv.subgroupCongr (finitaryAlternatingSubgroup_eq_alternatingGroup (Fin 4)))
  have hsimA4 : IsSimpleGroup (alternatingGroup (Fin 4)) := e.symm.isSimpleGroup
  have hcard4 : Nat.card (Fin 4) = 4 := by simp
  have hnorm : (alternatingGroup.kleinFour (Fin 4)).Normal :=
    alternatingGroup.normal_kleinFour hcard4
  have hcardV4 := alternatingGroup.kleinFour_card_of_card_eq_four hcard4
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · rw [hbot] at hcardV4; simp at hcardV4
  · rw [htop, Subgroup.card_top, alternatingGroup.card_of_card_eq_four hcard4] at hcardV4; omega

/-- **Sharpness on `Fin 4`**: `finitary (Fin 4)` has a normal subgroup (Klein four-group) distinct
from `⊥`, `finitaryAlternating (Fin 4)`, and `⊤`. -/
theorem exists_normal_subgroup_finitary_fin_four :
    ∃ N : Subgroup (finitary (Fin 4)), N.Normal ∧
      N ≠ ⊥ ∧ N ≠ finitaryAlternating (Fin 4) ∧ N ≠ ⊤ := by
  have hcard4 : Nat.card (Fin 4) = 4 := by simp
  have hcharV4 : (alternatingGroup.kleinFour (Fin 4)).Characteristic :=
    alternatingGroup.characteristic_kleinFour hcard4
  let V4_perm : Subgroup (Perm (Fin 4)) :=
    (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype
  have hV4_char_perm : V4_perm.Characteristic :=
    Subgroup.characteristic_of_characteristic_of_characteristic
  let N : Subgroup (finitary (Fin 4)) := V4_perm.comap (finitary (Fin 4)).subtype
  have hN_norm : N.Normal := (Subgroup.normal_of_characteristic V4_perm).comap _
  have hcardV4 : Nat.card V4_perm = 4 := by
    rw [Nat.card_congr ((alternatingGroup.kleinFour (Fin 4)).equivMapOfInjective
      (alternatingGroup (Fin 4)).subtype (alternatingGroup (Fin 4)).subtype_injective).toEquiv.symm,
      alternatingGroup.kleinFour_card_of_card_eq_four hcard4]
  have heq : N.map (finitaryMulEquivPerm (Fin 4)).toMonoidHom = V4_perm := by
    ext σ; simp only [N, Subgroup.mem_map, Subgroup.mem_comap]
    exact ⟨fun ⟨_, hτ, hEq⟩ ↦ hEq ▸ hτ,
      fun hσ ↦ ⟨(finitaryMulEquivPerm (Fin 4)).symm σ, hσ, rfl⟩⟩
  have hN_card : Nat.card N = 4 := by
    rw [Nat.card_congr (N.equivMapOfInjective (finitaryMulEquivPerm (Fin 4)).toMonoidHom
      (finitaryMulEquivPerm (Fin 4)).injective).toEquiv, heq, hcardV4]
  refine ⟨N, hN_norm, fun hbot ↦ ?_, fun halt ↦ ?_, fun htop ↦ ?_⟩
  · rw [hbot] at hN_card; simp at hN_card
  · let e : finitaryAlternating (Fin 4) ≃* alternatingGroup (Fin 4) :=
      (finitaryAlternatingMulEquivSubgroup (Fin 4)).trans
        (MulEquiv.subgroupCongr (finitaryAlternatingSubgroup_eq_alternatingGroup (Fin 4)))
    rw [halt, Nat.card_congr e.toEquiv, alternatingGroup.card_of_card_eq_four hcard4] at hN_card
    omega
  · rw [htop, Subgroup.card_top, Nat.card_congr (finitaryMulEquivPerm (Fin 4)).toEquiv,
      Nat.card_perm, hcard4] at hN_card
    exact absurd hN_card (by decide)

/-- Non-vacuity witness: `(0 1 2)` on `ℕ` is a `3`-cycle in `finitaryAlternatingSubgroup ℕ`. -/
theorem exists_isFinitaryThreeCycle_nat :
    ∃ σ : Perm ℕ, IsFinitaryThreeCycle σ ∧ σ ∈ finitaryAlternatingSubgroup ℕ := by
  have h3 : IsFinitaryThreeCycle (_root_.Equiv.swap (0 : ℕ) 1 * _root_.Equiv.swap 1 2) :=
    isFinitaryThreeCycle_iff_exists_swap_mul_swap.mpr
      ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  exact ⟨_, h3, h3.mem_finitaryAlternatingSubgroup⟩

/-- Non-tautology witness: `swap 0 1 ∈ finitary ℕ` is not a `3`-cycle or even permutation. -/
theorem exists_not_isFinitaryThreeCycle_nat :
    ∃ σ : Perm ℕ, σ ∈ finitary ℕ ∧ ¬ IsFinitaryThreeCycle σ ∧
      σ ∉ finitaryAlternatingSubgroup ℕ := by
  have hnot : _root_.Equiv.swap (0 : ℕ) 1 ∉ finitaryAlternatingSubgroup ℕ := fun hmem ↦ by
    rcases mem_finitaryAlternatingSubgroup.mp hmem with ⟨hfin, hs⟩
    rw [finitarySign_mk_swap (by decide) hfin] at hs; exact absurd hs (by decide)
  exact ⟨_root_.Equiv.swap 0 1, (finitarySwap (0 : ℕ) 1).property,
    fun h3 ↦ hnot h3.mem_finitaryAlternatingSubgroup, hnot⟩

end SharpnessAndWitnesses

end Equiv.Perm

namespace FinitaryPerm

open _root_.TauCeti.FinitaryPerm (equivFinitary ofPerm)

/-- Intrinsic finitary sign homomorphism `TauCeti.FinitaryPerm →* ℤˣ` on `ℕ`. -/
noncomputable def sign : TauCeti.FinitaryPerm →* ℤˣ where
  toFun g := Equiv.Perm.finitarySign ℕ (equivFinitary g)
  map_one' := map_one (Equiv.Perm.finitarySign ℕ)
  map_mul' g h := map_mul (Equiv.Perm.finitarySign ℕ) (equivFinitary g) (equivFinitary h)

/-- Definitional unfolding of `PaperLib.FinitaryPerm.sign` via
`PaperLib.Equiv.Perm.finitarySign ℕ`. -/
theorem sign_def (g : TauCeti.FinitaryPerm) :
    sign g = Equiv.Perm.finitarySign ℕ (equivFinitary g) := by rfl

/-- Evaluating `PaperLib.FinitaryPerm.sign` on a bundled finitary permutation `ofPerm π hπ`. -/
@[simp, grind =] theorem sign_ofPerm (π : _root_.Equiv.Perm ℕ)
    (hπ : (MulAction.fixedBy ℕ π)ᶜ.Finite) :
    sign (ofPerm π hπ) =
      Equiv.Perm.finitarySign ℕ ⟨π, _root_.Equiv.Perm.mem_finitary.mpr hπ⟩ := by rfl

/-- Inversion preserves `PaperLib.FinitaryPerm.sign`. -/
@[simp, grind =] theorem sign_inv (g : TauCeti.FinitaryPerm) : sign g⁻¹ = sign g := by
  rw [map_inv, Int.units_inv_eq_self]

/-- The block swap `Nat.blockSwap N` viewed in `TauCeti.FinitaryPerm` has sign `(-1) ^ N`. -/
@[grind =] theorem sign_blockSwap (N : ℕ) :
    sign (ofPerm N.blockSwap (Nat.finite_compl_fixedBy_blockSwap N)) = (-1 : ℤˣ) ^ N := by
  rw [sign_ofPerm, Equiv.Perm.finitarySign_blockSwap]

/-- `PaperLib.FinitaryPerm.sign` is surjective onto `ℤˣ`. -/
theorem sign_surjective : Function.Surjective sign := fun u ↦ by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.finitarySign_surjective ℕ u
  exact ⟨equivFinitary.symm σ, hσ⟩

end FinitaryPerm

end PaperLib
