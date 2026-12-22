module

public import PaperLib.GroupTheory.Amenable.WreathProduct
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC

import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Finite-Support Exhaustion, Iterated Wreath Products, and Amenable ICC Wreath Groups

Building on the amenability and elementary amenability permanence of restricted wreath products
(`PaperLib.GroupTheory.Amenable.WreathProduct`) and the complete infinite-conjugacy-class (ICC)
characterization (`PaperLib.GroupTheory.Geometric.WreathProduct.ICC`), this module establishes:

1. **Public finite-support filtration and unconditional base-group equivalences**:
   The directed family of finite-support subgroups `RestrictedBase.supportedIn A F`
   (`F : Finset I`), canonical product isomorphisms `RestrictedBase.supportedInEquivPi A F` onto
   `↥F → A`, directed-union exhaustion `⨆ F, RestrictedBase.supportedIn A F = ⊤`, and unconditional
   characterizations `RestrictedBase.hasFoelnerSets_iff` and
   `RestrictedBase.isElementaryAmenable_iff`.
2. **Unconditional wreath-product equivalences, coset actions, and amenable ICC criteria**:
   Complete characterizations `RestrictedWreathProduct.hasFoelnerSets_iff_all` and
   `RestrictedWreathProduct.isElementaryAmenable_iff_all` without `[Nonempty I]` restrictions,
   transitive coset specializations `RestrictedWreathProduct.hasFoelnerSets_quotient_iff` and
   `RestrictedWreathProduct.isElementaryAmenable_quotient_iff`, joint elementary-amenable ICC
   characterizations `RestrictedWreathProduct.isElementaryAmenable_and_isICC_quotient_iff` and
   `StandardRestrictedWreathProduct.countable_infinite_isElementaryAmenable_isICC`, and the base
   negative witness `F_2 ≀ ℤ`.
3. **Iterated standard restricted wreath products `A ≀^(d) Γ`**:
   Recursive construction `IteratedStandardWreathProduct A Γ d`, countability, infiniteness, ICC
   characterization `IteratedStandardWreathProduct.isICC_iff`, Følner and elementary amenability
   characterizations `IteratedStandardWreathProduct.hasFoelnerSets_iff` and
   `IteratedStandardWreathProduct.isElementaryAmenable_iff`, and concrete verification that every
   `W_d = ℤ ≀^(d) ℤ` (`d ≥ 1`) and the lamplighter group `(ℤ/2ℤ) ≀ ℤ` are countably infinite
   elementary amenable ICC groups.

## Main declarations

- `RestrictedBase.supportedIn`, `RestrictedBase.supportedInEquivPi`,
  `RestrictedBase.directed_supportedIn`, `RestrictedBase.iSup_supportedIn`,
  `RestrictedBase.hasFoelnerSets_iff`, `RestrictedBase.isElementaryAmenable_iff`.
- `RestrictedWreathProduct.hasFoelnerSets_iff_all`,
  `RestrictedWreathProduct.isElementaryAmenable_iff_all`,
  `RestrictedWreathProduct.hasFoelnerSets_quotient_iff`,
  `RestrictedWreathProduct.isElementaryAmenable_quotient_iff`,
  `RestrictedWreathProduct.isElementaryAmenable_and_isICC_quotient_iff`,
  `StandardRestrictedWreathProduct.countable_infinite_isElementaryAmenable_isICC`,
  `StandardRestrictedWreathProduct.not_hasFoelnerSets_freeGroup_int`.
- `IteratedStandardWreathProduct`, `IteratedStandardWreathProduct.isICC_iff`,
  `IteratedStandardWreathProduct.hasFoelnerSets_iff`,
  `IteratedStandardWreathProduct.isElementaryAmenable_iff`,
  `IteratedStandardWreathProduct.isElementaryAmenable_int`,
  `IteratedStandardWreathProduct.countable_infinite_isElementaryAmenable_isICC_int`,
  `RestrictedWreathProduct.countable_infinite_isElementaryAmenable_isICC_lamplighter`.
-/

public section

universe u v w

/-! ### 1. Multi-Universe Følner Subgroup Helper -/

private theorem hasFoelnerSets_of_injective_aux {H : Type u} {G : Type v} [Group H] [Group G]
    (hG : TauCeti.HasFoelnerSets G) (φ : H →* G) (hφ : Function.Injective φ) :
    TauCeti.HasFoelnerSets H := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have : TauCeti.Amenable G := TauCeti.Amenable.of_hasFoelnerSets hG
  have : TauCeti.Amenable H := TauCeti.Amenable.of_injective φ hφ
  exact TauCeti.Amenable.hasFoelnerSets

/-! ### 2. Finite-Support Filtration and Base-Group Equivalences -/

namespace RestrictedBase

section SupportedIn

variable (A : Type u) [Group A] {I : Type w}

/-- The subgroup `B_{A, F} ≤ RestrictedBase A I` consisting of elements taking value `1` outside
the finite subset `F : Finset I`. -/
def supportedIn (F : Finset I) : Subgroup (RestrictedBase A I) where
  carrier := {f : RestrictedBase A I | ∀ i : I, i ∉ F → (f : I → A) i = 1}
  one_mem' _ _ := rfl
  mul_mem' {f₁ f₂} hf₁ hf₂ i hi := by simp [hf₁ i hi, hf₂ i hi]
  inv_mem' {f} hf i hi := by simp [hf i hi]

/-- Carrier characterization of `RestrictedBase.supportedIn A F`. -/
theorem supportedIn_def (F : Finset I) :
    (supportedIn A F : Set (RestrictedBase A I)) =
      {f : RestrictedBase A I | ∀ i : I, i ∉ F → (f : I → A) i = 1} := by rfl

variable {A}

/-- Membership in `RestrictedBase.supportedIn A F` means taking value `1` outside `F`. -/
@[simp, grind =]
theorem mem_supportedIn {F : Finset I} {f : RestrictedBase A I} :
    f ∈ supportedIn A F ↔ ∀ i : I, i ∉ F → (f : I → A) i = 1 := by rfl

/-- Equivalence between membership in `supportedIn A F` and `f.support ⊆ F`. -/
theorem mem_supportedIn_iff_support_subset {F : Finset I} {f : RestrictedBase A I} :
    f ∈ supportedIn A F ↔ f.support ⊆ F := by
  rw [mem_supportedIn, Finset.subset_iff]
  refine ⟨fun h i hi ↦ by by_contra hni; exact mem_support_iff.1 hi (h i hni),
    fun h i hni ↦ by by_contra hne; exact hni (h (mem_support_iff.2 hne))⟩

/-- Every `f : RestrictedBase A I` lies in `supportedIn A f.support`. -/
theorem self_mem_supportedIn_support (f : RestrictedBase A I) :
    f ∈ supportedIn A f.support :=
  mem_supportedIn_iff_support_subset.2 Finset.Subset.rfl

/-- Monotonicity of `supportedIn A` with respect to finite-set inclusion. -/
theorem supportedIn_mono {F₁ F₂ : Finset I} (h : F₁ ⊆ F₂) :
    supportedIn A F₁ ≤ supportedIn A F₂ :=
  fun _ hf i hi ↦ mem_supportedIn.1 hf i fun hi₁ ↦ hi (h hi₁)

/-- The family `F ↦ supportedIn A F` indexed by `Finset I` is upward-directed. -/
theorem directed_supportedIn : Directed (· ≤ ·) (supportedIn A : Finset I → _) := by
  classical
  exact fun F₁ F₂ ↦ ⟨F₁ ∪ F₂, supportedIn_mono Finset.subset_union_left,
    supportedIn_mono Finset.subset_union_right⟩

/-- The restricted base group `RestrictedBase A I` is exhausted by the directed union
`⨆ F : Finset I, supportedIn A F = ⊤`. -/
theorem iSup_supportedIn : (⨆ F : Finset I, supportedIn A F) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  exact Subgroup.mem_iSup_of_mem f.support (self_mem_supportedIn_support f)

private noncomputable def extendFromFinset (F : Finset I) (g : ↥F → A) : RestrictedBase A I :=
  ⟨fun i ↦ by classical exact if hi : i ∈ F then g ⟨i, hi⟩ else 1,
    Subgroup.mem_restrictedPi.2 <| F.finite_toSet.subset fun i hi ↦ by
      classical
      rw [Function.mem_mulSupport] at hi
      by_contra hni
      have hni' : i ∉ F := hni
      exact hi (by simp [hni'])⟩

private theorem extendFromFinset_apply_mem (F : Finset I) (g : ↥F → A) {i : I} (hi : i ∈ F) :
    (extendFromFinset F g : I → A) i = g ⟨i, hi⟩ := by
  classical simp [extendFromFinset, hi]

private theorem extendFromFinset_apply_notMem (F : Finset I) (g : ↥F → A) {i : I} (hi : i ∉ F) :
    (extendFromFinset F g : I → A) i = 1 := by
  classical simp [extendFromFinset, hi]

variable (A) in
/-- Canonical group isomorphism `supportedIn A F ≃* (↥F → A)` restricting to `F` and extending by
`1` outside `F`. -/
noncomputable def supportedInEquivPi (F : Finset I) : supportedIn A F ≃* (↥F → A) where
  toFun f j := (f.val : I → A) j.val
  invFun g := ⟨extendFromFinset F g, fun _ hi ↦ extendFromFinset_apply_notMem F g hi⟩
  left_inv f := by
    apply Subtype.ext
    apply RestrictedBase.ext
    intro i
    change (extendFromFinset F (fun j : ↥F ↦ (f.val : I → A) j.val) : I → A) i = (f.val : I → A) i
    by_cases hi : i ∈ F
    · exact extendFromFinset_apply_mem F (fun j : ↥F ↦ (f.val : I → A) j.val) hi
    · exact (extendFromFinset_apply_notMem F (fun j : ↥F ↦ (f.val : I → A) j.val) hi).trans
        (mem_supportedIn.1 f.property i hi).symm
  right_inv g := funext fun ⟨j, hj⟩ ↦ extendFromFinset_apply_mem F g hj
  map_mul' _ _ := rfl

/-- Evaluation of `supportedInEquivPi A F` at `j : ↥F`. -/
@[simp, grind =]
theorem supportedInEquivPi_apply (F : Finset I) (f : supportedIn A F) (j : ↥F) :
    supportedInEquivPi A F f j = (f.val : I → A) j.val := by rfl

/-- Coordinate evaluation of `(supportedInEquivPi A F).symm g` at `i ∈ F`. -/
@[simp]
theorem supportedInEquivPi_symm_apply_mem (F : Finset I) (g : ↥F → A) {i : I} (hi : i ∈ F) :
    (((supportedInEquivPi A F).symm g).val : I → A) i = g ⟨i, hi⟩ :=
  extendFromFinset_apply_mem F g hi

/-- Coordinate evaluation of `(supportedInEquivPi A F).symm g` at `i ∉ F`. -/
@[simp]
theorem supportedInEquivPi_symm_apply_notMem (F : Finset I) (g : ↥F → A) {i : I} (hi : i ∉ F) :
    (((supportedInEquivPi A F).symm g).val : I → A) i = 1 :=
  extendFromFinset_apply_notMem F g hi

end SupportedIn

section Equivalences

/-- Unconditional Følner-set characterization for `RestrictedBase A I` across arbitrary universes:
`RestrictedBase A I` admits counting Følner sets if and only if `I` is empty or `A` admits counting
Følner sets. -/
theorem hasFoelnerSets_iff {A : Type u} {I : Type w} [Group A] :
    TauCeti.HasFoelnerSets (RestrictedBase A I) ↔ IsEmpty I ∨ TauCeti.HasFoelnerSets A := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · by_cases hI : IsEmpty I
    · exact .inl hI
    · obtain ⟨i₀⟩ := not_isEmpty_iff.1 hI
      exact .inr (hasFoelnerSets_of_injective_aux hB (single i₀) (single_injective i₀))
  · rintro (hI | hA)
    · let : TopologicalSpace (RestrictedBase A I) := ⊥
      have : DiscreteTopology (RestrictedBase A I) := ⟨rfl⟩
      exact TauCeti.Amenable.hasFoelnerSets
    · exact TauCeti.HasFoelnerSets.restrictedBase hA

/-- Over a nonempty index type `I`, `RestrictedBase A I` admits counting Følner sets iff `A`
does. -/
theorem hasFoelnerSets_iff_of_nonempty {A : Type u} {I : Type w} [Group A] [Nonempty I] :
    TauCeti.HasFoelnerSets (RestrictedBase A I) ↔ TauCeti.HasFoelnerSets A := by
  rw [hasFoelnerSets_iff]
  exact ⟨fun h ↦ h.resolve_left (not_isEmpty_of_nonempty I), .inr⟩

/-- Unconditional elementary amenability characterization for `RestrictedBase A I`: it is
elementary amenable if and only if `I` is empty or `A` is elementary amenable. -/
theorem isElementaryAmenable_iff {A I : Type u} [Group A] :
    Group.IsElementaryAmenable (RestrictedBase A I) ↔
      IsEmpty I ∨ Group.IsElementaryAmenable A := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · by_cases hI : IsEmpty I
    · exact .inl hI
    · obtain ⟨i₀⟩ := not_isEmpty_iff.1 hI
      exact .inr (hB.of_injective (single i₀) (single_injective i₀))
  · rintro (hI | hA)
    · exact .of_finite (RestrictedBase A I)
    · exact hA.restrictedBase

/-- Over a nonempty index type `I`, `RestrictedBase A I` is elementary amenable iff `A` is. -/
theorem isElementaryAmenable_iff_of_nonempty {A I : Type u} [Group A] [Nonempty I] :
    Group.IsElementaryAmenable (RestrictedBase A I) ↔ Group.IsElementaryAmenable A := by
  rw [isElementaryAmenable_iff]
  exact ⟨fun h ↦ h.resolve_left (not_isEmpty_of_nonempty I), .inr⟩

end Equivalences

end RestrictedBase

/-! ### 3. Unconditional Wreath Equivalences, Coset Actions, and Amenable ICC -/

namespace RestrictedWreathProduct

/-- Complete Følner-set characterization for `RestrictedWreathProduct A Γ I` without `[Nonempty I]`
restriction: `A ≀_I Γ` admits counting Følner sets if and only if `Γ` admits counting Følner sets
and either `I` is empty or `A` admits counting Følner sets. -/
theorem hasFoelnerSets_iff_all {A : Type u} {Γ : Type v} {I : Type w}
    [Group A] [Group Γ] [MulAction Γ I] :
    TauCeti.HasFoelnerSets (RestrictedWreathProduct A Γ I) ↔
      TauCeti.HasFoelnerSets Γ ∧ (IsEmpty I ∨ TauCeti.HasFoelnerSets A) := by
  by_cases hI : IsEmpty I
  · rw [TauCeti.hasFoelnerSets_restrictedWreathProduct_iff_of_isEmpty]
    exact ⟨fun hΓ ↦ ⟨hΓ, .inl hI⟩, fun h ↦ h.1⟩
  · have : Nonempty I := not_isEmpty_iff.1 hI
    rw [TauCeti.hasFoelnerSets_restrictedWreathProduct_iff]
    exact ⟨fun ⟨hA, hΓ⟩ ↦ ⟨hΓ, .inr hA⟩, fun ⟨hΓ, hAI⟩ ↦ ⟨hAI.resolve_left hI, hΓ⟩⟩

/-- Complete elementary amenability characterization for `RestrictedWreathProduct A Γ I` without
`[Nonempty I]` restriction: `A ≀_I Γ` is elementary amenable if and only if `Γ` is elementary
amenable and either `I` is empty or `A` is elementary amenable. -/
theorem isElementaryAmenable_iff_all {A Γ I : Type u}
    [Group A] [Group Γ] [MulAction Γ I] :
    Group.IsElementaryAmenable (RestrictedWreathProduct A Γ I) ↔
      Group.IsElementaryAmenable Γ ∧ (IsEmpty I ∨ Group.IsElementaryAmenable A) := by
  by_cases hI : IsEmpty I
  · let e := emptyIndexMulEquiv (A := A) (Γ := Γ) (I := I)
    refine ⟨fun hW ↦ ⟨.of_mulEquiv e hW, .inl hI⟩, fun ⟨hΓ, _⟩ ↦ .of_mulEquiv e.symm hΓ⟩
  · have : Nonempty I := not_isEmpty_iff.1 hI
    rw [Group.isElementaryAmenable_restrictedWreathProduct_iff]
    exact ⟨fun ⟨hA, hΓ⟩ ↦ ⟨hΓ, .inr hA⟩, fun ⟨hΓ, hAI⟩ ↦ ⟨hAI.resolve_left hI, hΓ⟩⟩

/-- For any subgroup `K ≤ Γ`, the transitive coset permutational wreath product
`RestrictedWreathProduct A Γ (Γ ⧸ K)` admits counting Følner sets if and only if both `A` and `Γ`
admit counting Følner sets. -/
theorem hasFoelnerSets_quotient_iff {A : Type u} {Γ : Type v} [Group A] [Group Γ]
    (K : Subgroup Γ) :
    TauCeti.HasFoelnerSets (RestrictedWreathProduct A Γ (Γ ⧸ K)) ↔
      TauCeti.HasFoelnerSets A ∧ TauCeti.HasFoelnerSets Γ :=
  TauCeti.hasFoelnerSets_restrictedWreathProduct_iff

/-- For any subgroup `K ≤ Γ`, the transitive coset permutational wreath product
`RestrictedWreathProduct A Γ (Γ ⧸ K)` is elementary amenable if and only if both `A` and `Γ` are
elementary amenable. -/
theorem isElementaryAmenable_quotient_iff {A Γ : Type u} [Group A] [Group Γ]
    (K : Subgroup Γ) :
    Group.IsElementaryAmenable (RestrictedWreathProduct A Γ (Γ ⧸ K)) ↔
      Group.IsElementaryAmenable A ∧ Group.IsElementaryAmenable Γ :=
  Group.isElementaryAmenable_restrictedWreathProduct_iff

/-- Joint characterization of elementary amenability and the ICC property for transitive coset
permutational wreath products `RestrictedWreathProduct A Γ (Γ ⧸ K)` with nontrivial base `A`. -/
theorem isElementaryAmenable_and_isICC_quotient_iff {A Γ : Type u}
    [Group A] [Group Γ] [Nontrivial A] (K : Subgroup Γ) :
    (Group.IsElementaryAmenable (RestrictedWreathProduct A Γ (Γ ⧸ K)) ∧
        Group.IsICC (RestrictedWreathProduct A Γ (Γ ⧸ K))) ↔
      Group.IsElementaryAmenable A ∧ Group.IsElementaryAmenable Γ ∧
        K.normalCore ⊓ Group.fcCenter Γ = ⊥ ∧ (Group.IsICC A ∨ ¬ K.FiniteIndex) := by
  rw [isElementaryAmenable_quotient_iff, coset_isICC_iff, and_assoc]

end RestrictedWreathProduct

namespace StandardRestrictedWreathProduct

/-- Whenever `A` is a nontrivial countable elementary amenable group and `Γ` is a countably
infinite elementary amenable group, `StandardRestrictedWreathProduct A Γ` is a countably infinite
elementary amenable (hence Følner-amenable) ICC group. -/
theorem countable_infinite_isElementaryAmenable_isICC {A : Type u} {Γ : Type v}
    [Group A] [Group Γ] [Nontrivial A] [Countable A] [Countable Γ] [Infinite Γ]
    (hA : Group.IsElementaryAmenable A) (hΓ : Group.IsElementaryAmenable Γ) :
    Countable (StandardRestrictedWreathProduct A Γ) ∧
      Infinite (StandardRestrictedWreathProduct A Γ) ∧
      Group.IsElementaryAmenable (StandardRestrictedWreathProduct A Γ) ∧
      TauCeti.HasFoelnerSets (StandardRestrictedWreathProduct A Γ) ∧
      Group.IsICC (StandardRestrictedWreathProduct A Γ) := by
  obtain ⟨hcnt, hinf, hicc⟩ := countable_and_infinite_and_isICC (A := A) (Γ := Γ)
  have helem : Group.IsElementaryAmenable (StandardRestrictedWreathProduct A Γ) :=
    hA.standardRestrictedWreathProduct hΓ
  exact ⟨hcnt, hinf, helem, helem.hasFoelnerSets, hicc⟩

/-- Negative base-group benchmark: `F_2 ≀ ℤ` does not admit counting Følner sets and is not
elementary amenable, since its base group `FreeGroup (Fin 2)` is non-amenable and `ℤ` is
nonempty. -/
theorem not_hasFoelnerSets_freeGroup_int :
    ¬ TauCeti.HasFoelnerSets
        (StandardRestrictedWreathProduct (FreeGroup (Fin 2)) (Multiplicative ℤ)) ∧
      ¬ Group.IsElementaryAmenable
        (StandardRestrictedWreathProduct (FreeGroup (Fin 2)) (Multiplicative ℤ)) := by
  have hnotF : ¬ TauCeti.HasFoelnerSets (FreeGroup (Fin 2)) := fun hF ↦ by
    let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
    have : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
    exact TauCeti.not_amenable_freeGroup (TauCeti.Amenable.of_hasFoelnerSets hF)
  have hnotW : ¬ TauCeti.HasFoelnerSets
      (StandardRestrictedWreathProduct (FreeGroup (Fin 2)) (Multiplicative ℤ)) :=
    fun h ↦ hnotF (TauCeti.hasFoelnerSets_standardRestrictedWreathProduct_iff.1 h).1
  exact ⟨hnotW, fun h ↦ hnotW h.hasFoelnerSets⟩

end StandardRestrictedWreathProduct

/-! ### 4. Iterated Standard Restricted Wreath Products `A ≀^(d) Γ` -/

/-- Recursive carrier-and-group bundle for the `d`-fold iterated standard restricted wreath product
`A ≀^(d) Γ`, defined by `A ≀^(0) Γ = A` and `A ≀^(d + 1) Γ = (A ≀^(d) Γ) ≀ Γ`. -/
@[expose]
noncomputable def iteratedStandardWreathBundle (A Γ : Type u) [Group A] [Group Γ] :
    ℕ → Σ H : Type u, Group H
  | 0 => ⟨A, inferInstance⟩
  | d + 1 =>
    let b := iteratedStandardWreathBundle A Γ d
    ⟨@StandardRestrictedWreathProduct b.1 Γ b.2 _, inferInstance⟩

/-- The `d`-fold iterated standard restricted wreath product `A ≀^(d) Γ`, satisfying
`IteratedStandardWreathProduct A Γ 0 = A` and
`IteratedStandardWreathProduct A Γ (d + 1) = (IteratedStandardWreathProduct A Γ d) ≀ Γ`. -/
abbrev IteratedStandardWreathProduct (A Γ : Type u) [Group A] [Group Γ] (d : ℕ) : Type u :=
  (iteratedStandardWreathBundle A Γ d).1

namespace IteratedStandardWreathProduct

/-- Canonical group structure on `IteratedStandardWreathProduct A Γ d`. -/
noncomputable instance instGroup (A Γ : Type u) [Group A] [Group Γ] (d : ℕ) :
    Group (IteratedStandardWreathProduct A Γ d) :=
  (iteratedStandardWreathBundle A Γ d).2

/-- Countability of `IteratedStandardWreathProduct A Γ d` for countable `A` and `Γ`. -/
instance instCountable (A Γ : Type u) [Group A] [Group Γ] [Countable A] [Countable Γ] :
    ∀ d : ℕ, Countable (IteratedStandardWreathProduct A Γ d)
  | 0 => inferInstanceAs (Countable A)
  | d + 1 => by
    have := instCountable A Γ d
    exact inferInstanceAs
      (Countable (StandardRestrictedWreathProduct (IteratedStandardWreathProduct A Γ d) Γ))

/-- Nontriviality of `IteratedStandardWreathProduct A Γ d` when `A` is nontrivial. -/
instance instNontrivialOfBase (A Γ : Type u) [Group A] [Group Γ] [Nontrivial A] :
    ∀ d : ℕ, Nontrivial (IteratedStandardWreathProduct A Γ d)
  | 0 => inferInstanceAs (Nontrivial A)
  | d + 1 => by
    have := instNontrivialOfBase A Γ d
    exact inferInstanceAs
      (Nontrivial (StandardRestrictedWreathProduct (IteratedStandardWreathProduct A Γ d) Γ))

/-- For `d ≥ 1` and `Infinite Γ`, `IteratedStandardWreathProduct A Γ d` is infinite. -/
theorem infinite_of_pos (A Γ : Type u) [Group A] [Group Γ] [Infinite Γ] {d : ℕ} (hd : 1 ≤ d) :
    Infinite (IteratedStandardWreathProduct A Γ d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact RestrictedWreathProduct.infinite_iff.2 (.inl inferInstance)

/-- For `d ≥ 1` and nontrivial `A`, `IteratedStandardWreathProduct A Γ d` is ICC if and only if
`Γ` is infinite or `A` is ICC. -/
theorem isICC_iff {A Γ : Type u} [Group A] [Group Γ] [Nontrivial A] {d : ℕ} (hd : 1 ≤ d) :
    Group.IsICC (IteratedStandardWreathProduct A Γ d) ↔ Infinite Γ ∨ Group.IsICC A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => exact StandardRestrictedWreathProduct.isICC_iff
  | succ k ih =>
    exact StandardRestrictedWreathProduct.isICC_iff.trans (by rw [ih, ← or_assoc, or_self])

/-- For `d ≥ 1`, `IteratedStandardWreathProduct A Γ d` admits counting Følner sets if and only if
both `A` and `Γ` admit counting Følner sets. -/
theorem hasFoelnerSets_iff {A Γ : Type u} [Group A] [Group Γ] {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.HasFoelnerSets (IteratedStandardWreathProduct A Γ d) ↔
      TauCeti.HasFoelnerSets A ∧ TauCeti.HasFoelnerSets Γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => exact TauCeti.hasFoelnerSets_standardRestrictedWreathProduct_iff
  | succ k ih =>
    exact TauCeti.hasFoelnerSets_standardRestrictedWreathProduct_iff.trans
      (by rw [ih, and_assoc, and_self])

/-- For `d ≥ 1`, `IteratedStandardWreathProduct A Γ d` is elementary amenable if and only if both
`A` and `Γ` are elementary amenable. -/
theorem isElementaryAmenable_iff {A Γ : Type u} [Group A] [Group Γ] {d : ℕ} (hd : 1 ≤ d) :
    Group.IsElementaryAmenable (IteratedStandardWreathProduct A Γ d) ↔
      Group.IsElementaryAmenable A ∧ Group.IsElementaryAmenable Γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => exact Group.isElementaryAmenable_standardRestrictedWreathProduct_iff
  | succ k ih =>
    exact Group.isElementaryAmenable_standardRestrictedWreathProduct_iff.trans
      (by rw [ih, and_assoc, and_self])

/-- Every iterated wreath product `W_d = ℤ ≀^(d) ℤ` (`d : ℕ`) is elementary amenable. -/
theorem isElementaryAmenable_int (d : ℕ) :
    Group.IsElementaryAmenable
      (IteratedStandardWreathProduct (Multiplicative ℤ) (Multiplicative ℤ) d) := by
  cases d with
  | zero => exact Group.IsElementaryAmenable.of_comm (Multiplicative ℤ)
  | succ k =>
    exact (isElementaryAmenable_iff (Nat.succ_pos k)).2
      ⟨.of_comm (Multiplicative ℤ), .of_comm (Multiplicative ℤ)⟩

/-- For every `d ≥ 1`, the iterated wreath product `W_d = ℤ ≀^(d) ℤ` is countably infinite,
elementary amenable, admits counting Følner sets, and is an ICC group. -/
theorem countable_infinite_isElementaryAmenable_isICC_int {d : ℕ} (hd : 1 ≤ d) :
    Countable (IteratedStandardWreathProduct (Multiplicative ℤ) (Multiplicative ℤ) d) ∧
      Infinite (IteratedStandardWreathProduct (Multiplicative ℤ) (Multiplicative ℤ) d) ∧
      Group.IsElementaryAmenable
        (IteratedStandardWreathProduct (Multiplicative ℤ) (Multiplicative ℤ) d) ∧
      TauCeti.HasFoelnerSets
        (IteratedStandardWreathProduct (Multiplicative ℤ) (Multiplicative ℤ) d) ∧
      Group.IsICC (IteratedStandardWreathProduct (Multiplicative ℤ) (Multiplicative ℤ) d) := by
  have : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  have helem := isElementaryAmenable_int d
  exact ⟨inferInstance, infinite_of_pos (Multiplicative ℤ) (Multiplicative ℤ) hd,
    helem, helem.hasFoelnerSets, (isICC_iff hd).2 (.inl inferInstance)⟩

end IteratedStandardWreathProduct

namespace RestrictedWreathProduct

/-- **Positive synthesis witness (lamplighter group)**: `(ℤ/2ℤ) ≀ ℤ` is simultaneously countably
infinite, elementary amenable, Følner-amenable, and an ICC group. -/
theorem countable_infinite_isElementaryAmenable_isICC_lamplighter :
    Countable (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      Infinite (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      Group.IsElementaryAmenable
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      TauCeti.HasFoelnerSets
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ∧
      Group.IsICC
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := by
  have : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  exact StandardRestrictedWreathProduct.countable_infinite_isElementaryAmenable_isICC
    (.of_comm (Multiplicative (ZMod 2))) (.of_comm (Multiplicative ℤ))

end RestrictedWreathProduct
