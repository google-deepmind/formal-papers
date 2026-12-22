module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.Automorphism

import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition

/-!
# Central Subalgebras, Isomorphism Transport, Restriction, and Deflation

This module develops the central-subalgebra duality and functoriality operations for
Diaconis--Isaacs supercharacter theories of a finite group `G`:

1. **Mutual determination**: two supercharacter theories of `G` share the same superclasses if and
   only if they share the same supercharacter blocks.
2. **Hendrickson's central-subalgebra characterization**: a partition `𝒦` of `G` is the superclass
   partition of a (unique) supercharacter theory of `G` if and only if the `ℂ`-span of its subset
   sums `setSum ℂ C` is a unital subalgebra of `Subalgebra.center ℂ (MonoidAlgebra ℂ G)`.
3. **Isomorphism transport**: any group isomorphism `e : G₁ ≃* G₂` induces a bijection
   `SupercharacterTheory.mapEquiv e : SupercharacterTheory G₁ ≃ SupercharacterTheory G₂` compatible
   with `minimal`, `maximal`, and `ofSubgroupAut`.
4. **Supernormal subgroups, restriction, and deflation**: a `𝒯`-supernormal subgroup `N ≤ G` is
   normal in `G` and supports a `G`-conjugation-invariant restricted theory `𝒯.restrict N hN` on
   `N` as well as a deflated theory `𝒯.deflate N hN` on `G ⧸ N`.

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `SupercharacterTheory.superclasses_eq_iff_supercharBlocks_eq`,
  `SupercharacterTheory.superclasses_injective`, `SupercharacterTheory.supercharBlocks_injective`,
  `SupercharacterTheory.ext_superclasses`, `SupercharacterTheory.ext_supercharBlocks`
* `setSum`, `IsCentralSubalgebra`, `SupercharacterTheory.isCentralSubalgebra_span_setSum`,
  `exists_supercharacterTheory_iff_isCentralSubalgebra`,
  `existsUnique_supercharacterTheory_iff_isCentralSubalgebra`,
  `exists_partition_permThree_not_isCentralSubalgebra`
* `SupercharacterTheory.map`, `SupercharacterTheory.mapEquiv`, `SupercharacterTheory.map_minimal`,
  `SupercharacterTheory.map_maximal`, `SupercharacterTheory.ofSubgroupAut_map`
* `SupercharacterTheory.IsSupernormal`, `SupercharacterTheory.normal_of_isSupernormal`,
  `SupercharacterTheory.IsConjInvariant`, `SupercharacterTheory.restrict`,
  `SupercharacterTheory.isConjInvariant_restrict`,
  `SupercharacterTheory.exists_sUnion_preimage_image_mk'_of_isSupernormal`,
  `SupercharacterTheory.deflate`

## References

* P. Diaconis and I. M. Isaacs, *Supercharacters and superclasses for algebra groups*, Trans. Amer.
  Math. Soc. **360** (2008), 2359--2392.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
* I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976.
-/

public section

open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

section PartitionHelpers

private theorem eq_of_mem_partition_of_mem {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) {A B : Set α} (hA : A ∈ P) (hB : B ∈ P) {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  Setoid.eq_of_mem_eqv_class hP.2 hA hxA hB hxB

private theorem isPartition_image_equiv {α β : Type*} (e : α ≃ β) {P : Set (Set α)}
    (hP : Setoid.IsPartition P) : Setoid.IsPartition ((fun S : Set α ↦ e '' S) '' P) := by
  refine ⟨fun ⟨S, hS, hempty⟩ ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Setoid.nonempty_of_mem_partition hP hS
    exact Set.notMem_empty (e a) (hempty ▸ ⟨a, ha, rfl⟩)
  · obtain ⟨S, ⟨hS, hb⟩, huniq⟩ := hP.2 (e.symm b)
    refine ⟨e '' S, ⟨⟨S, hS, rfl⟩, ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩, ?_⟩
    rintro _ ⟨⟨T, hT, rfl⟩, ⟨a, ha, hab⟩⟩
    rw [huniq T ⟨hT, (show a = e.symm b by rw [← hab, e.symm_apply_apply]) ▸ ha⟩]

private def constOnSubalgebra {α : Type*} (P : Set (Set α)) : Subalgebra ℂ (α → ℂ) where
  carrier := {f : α → ℂ | ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, f x = f y}
  mul_mem' {f g} hf hg C hC x hx y hy := by
    rw [Pi.mul_apply, Pi.mul_apply, hf C hC x hx y hy, hg C hC x hx y hy]
  one_mem' _ _ _ _ _ _ := rfl
  add_mem' {f g} hf hg C hC x hx y hy := by
    rw [Pi.add_apply, Pi.add_apply, hf C hC x hx y hy, hg C hC x hx y hy]
  zero_mem' _ _ _ _ _ _ := rfl
  algebraMap_mem' _ _ _ _ _ _ _ := rfl

private theorem indicator_mem_constOnSubalgebra {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) {C : Set α} (hC : C ∈ P) :
    C.indicator (fun _ ↦ (1 : ℂ)) ∈ constOnSubalgebra P := by
  intro D hD x hx y hy
  by_cases hxC : x ∈ C
  · have hDC := eq_of_mem_partition_of_mem hP hD hC hx hxC
    subst hDC
    simp [Set.indicator_of_mem, hx, hy]
  · have hyC : y ∉ C := fun hyC ↦ hxC (eq_of_mem_partition_of_mem hP hC hD hyC hy ▸ hx)
    simp [Set.indicator_of_notMem, hxC, hyC]

private noncomputable def constOnLinearEquiv {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) : constOnSubalgebra P ≃ₗ[ℂ] (P → ℂ) where
  toFun f C := f.val (Setoid.nonempty_of_mem_partition hP C.property).some
  invFun c := ⟨fun x ↦ c ⟨(hP.2 x).choose, (hP.2 x).choose_spec.1.1⟩, fun C hC x hx y hy ↦ by
    have hxC := (hP.2 x).unique (hP.2 x).choose_spec.1 ⟨hC, hx⟩
    have hyC := (hP.2 y).unique (hP.2 y).choose_spec.1 ⟨hC, hy⟩
    exact congrArg c (Subtype.ext (hxC.trans hyC.symm))⟩
  left_inv f := Subtype.ext <| funext fun x ↦ by
    obtain ⟨hC, hx⟩ := (hP.2 x).choose_spec.1
    exact f.property _ hC _ (Setoid.nonempty_of_mem_partition hP hC).some_mem x hx
  right_inv c := funext fun C ↦ congrArg c <| Subtype.ext <|
    (hP.2 _).unique (hP.2 _).choose_spec.1
      ⟨C.property, (Setoid.nonempty_of_mem_partition hP C.property).some_mem⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem constOnSubalgebra_toSubmodule_eq_span {α : Type*} [Finite α] {P : Set (Set α)}
    (hP : Setoid.IsPartition P) :
    (constOnSubalgebra P).toSubmodule =
      Submodule.span ℂ ((fun C : Set α ↦ C.indicator (fun _ ↦ (1 : ℂ))) '' P) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr fun _ ⟨C, hC, hEq⟩ ↦
    hEq ▸ indicator_mem_constOnSubalgebra hP hC)
  have hf_eq : f = ∑ C : P, f (Setoid.nonempty_of_mem_partition hP C.property).some •
      C.val.indicator (fun _ ↦ (1 : ℂ)) := by
    ext x
    obtain ⟨C₀, ⟨hC₀, hx⟩, _⟩ := hP.2 x
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨C₀, hC₀⟩]
    · rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, mul_one]
      exact (hf C₀ hC₀ _ (Setoid.nonempty_of_mem_partition hP hC₀).some_mem x hx).symm
    · intro C _ hC
      have hxC : x ∉ C.val :=
          fun hm ↦ hC (Subtype.ext (eq_of_mem_partition_of_mem hP C.property hC₀ hm hx))
      simp [Set.indicator_of_notMem hxC]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hf_eq]
  exact Submodule.sum_mem _ fun C _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.val, C.property, rfl⟩)

private theorem finrank_constOnSubalgebra {α : Type*} [Finite α] {P : Set (Set α)}
    (hP : Setoid.IsPartition P) :
    Module.finrank ℂ (constOnSubalgebra P) = Nat.card P := by
  let _ : Fintype P := Fintype.ofFinite P
  rw [LinearEquiv.finrank_eq (constOnLinearEquiv hP), Module.finrank_pi_fintype]
  simp

private def levelSetoid {α : Type*} (A : Subalgebra ℂ (α → ℂ)) : Setoid α where
  r x y := ∀ f ∈ A, f x = f y
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h f hf ↦ (h f hf).symm,
    fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩

private theorem constOnSubalgebra_levelSetoid_eq {α : Type*} [Finite α]
    (A : Subalgebra ℂ (α → ℂ)) :
    constOnSubalgebra (levelSetoid A).classes = A := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine le_antisymm ?_ fun f hf C ⟨x₀, hC⟩ x hx y hy ↦ by
    subst hC; exact (hx f hf).trans (hy f hf).symm
  change (constOnSubalgebra (levelSetoid A).classes).toSubmodule ≤ A.toSubmodule
  rw [constOnSubalgebra_toSubmodule_eq_span (Setoid.isPartition_classes (levelSetoid A)),
    Submodule.span_le]
  rintro _ ⟨C, ⟨x₀, rfl⟩, rfl⟩
  have hsep : ∀ y : α, y ∉ {x : α | (levelSetoid A) x x₀} →
      ∃ g ∈ A, (∀ x, (levelSetoid A) x x₀ → g x = 1) ∧ g y = 0 := fun y hy ↦ by
    change ¬ ∀ f ∈ A, f y = f x₀ at hy; push Not at hy
    obtain ⟨f, hf, hne⟩ := hy
    let g : α → ℂ := (f x₀ - f y)⁻¹ • (f - algebraMap ℂ (α → ℂ) (f y))
    exact ⟨g, A.smul_mem (A.sub_mem hf (A.algebraMap_mem (f y))) _,
      fun x hx ↦ by simp [g, hx f hf, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)], by simp [g]⟩
  choose g hgA hg1 hg0 using hsep
  let s : Finset α := Finset.univ.filter fun y ↦ y ∉ {x : α | (levelSetoid A) x x₀}
  have hprod_mem : (∏ y ∈ s, if hy : y ∈ s then g y (Finset.mem_filter.mp hy).2 else 1) ∈ A :=
    A.prod_mem fun y hy ↦ by simp [hy, hgA]
  have h_eq : Set.indicator {x : α | (levelSetoid A) x x₀} (fun _ ↦ (1 : ℂ)) =
      ∏ y ∈ s, if hy : y ∈ s then g y (Finset.mem_filter.mp hy).2 else 1 := by
    ext x; rw [Finset.prod_apply]
    by_cases hx : (levelSetoid A) x x₀
    · rw [Set.indicator_of_mem hx, eq_comm]
      exact Finset.prod_eq_one fun y hy ↦ by simp [hy, hg1 y (Finset.mem_filter.mp hy).2 x hx]
    · rw [Set.indicator_of_notMem hx, eq_comm]
      have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      exact Finset.prod_eq_zero hxs (by simp [hxs, hg0 x hx])
  change Set.indicator {x : α | (levelSetoid A) x x₀} (fun _ ↦ (1 : ℂ)) ∈ A
  exact h_eq.symm ▸ hprod_mem

end PartitionHelpers

section MutualDetermination

namespace SupercharacterTheory

variable {G : Type*} [Group G] [Finite G]

private theorem superclassFunctions_le_of_supercharBlocks_eq
    {𝒯₁ 𝒯₂ : SupercharacterTheory G} (hX : 𝒯₁.supercharBlocks = 𝒯₂.supercharBlocks) :
    𝒯₁.superclassFunctions ≤ 𝒯₂.superclassFunctions := by
  let _ : Fintype 𝒯₁.supercharBlocks := Fintype.ofFinite 𝒯₁.supercharBlocks
  intro f hf
  obtain ⟨c, hc, -⟩ := 𝒯₁.existsUnique_supercharacter_expansion hf
  rw [show f = ∑ X : 𝒯₁.supercharBlocks, c X • supercharacter X.val by ext g; simp [hc g]]
  exact Submodule.sum_mem _ fun X _ ↦ Submodule.smul_mem _ _
    (𝒯₂.supercharacter_mem_superclassFunctions ⟨X.val, hX ▸ X.property⟩)

private theorem subset_supercharBlock_of_superclassFunctions_le
    {𝒯₁ 𝒯₂ : SupercharacterTheory G}
    (hle : 𝒯₁.superclassFunctions ≤ 𝒯₂.superclassFunctions)
    {X Y : Set (Fin (Nat.card (ConjClasses G)))}
    (hX : X ∈ 𝒯₁.supercharBlocks) (hY : Y ∈ 𝒯₂.supercharBlocks)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀X : i₀ ∈ X) (hi₀Y : i₀ ∈ Y) :
    Y ⊆ X := by
  classical
  let _ : Fintype 𝒯₂.supercharBlocks := Fintype.ofFinite 𝒯₂.supercharBlocks
  obtain ⟨c, hc, -⟩ := 𝒯₂.existsUnique_supercharacter_expansion
    (hle (𝒯₁.supercharacter_mem_superclassFunctions ⟨X, hX⟩))
  let blk : Fin (Nat.card (ConjClasses G)) → 𝒯₂.supercharBlocks :=
    fun i ↦ ⟨(𝒯₂.isPartition_supercharBlocks.2 i).choose,
      (𝒯₂.isPartition_supercharBlocks.2 i).choose_spec.1.1⟩
  have hblk_mem : ∀ i, i ∈ (blk i).val :=
    fun i ↦ (𝒯₂.isPartition_supercharBlocks.2 i).choose_spec.1.2
  have hblk_eq : ∀ i (Z : 𝒯₂.supercharBlocks), i ∈ Z.val → blk i = Z := fun i Z hiZ ↦
    Subtype.ext ((𝒯₂.isPartition_supercharBlocks.2 i).unique
      (𝒯₂.isPartition_supercharBlocks.2 i).choose_spec.1 ⟨Z.property, hiZ⟩)
  have hlin : ∑ i : Fin (Nat.card (ConjClasses G)),
      (c (blk i) * (characterDegree ℂ i : ℂ) - (blockMult X i : ℂ)) •
        irreducibleCharacter ℂ i = 0 := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← multCharacter_def, multCharacter_blockMult, hc g,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := blk) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    have hfilt : Finset.univ.filter (fun i ↦ blk i = Z) = Z.val.toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
      exact ⟨fun h ↦ h ▸ hblk_mem i, hblk_eq i Z⟩
    rw [supercharacter_def, Finset.mul_sum, hfilt]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hblk_eq i Z (Set.mem_toFinset.mp hi), mul_assoc]
  have hcoeff := Fintype.linearIndependent_iff.mp
    (linearIndependent_irreducibleCharacter (k := ℂ)) _ hlin
  have hcY : c ⟨Y, hY⟩ = 1 := by
    have h0 := sub_eq_zero.mp (hcoeff i₀)
    rw [hblk_eq i₀ ⟨Y, hY⟩ hi₀Y, blockMult_of_mem hi₀X] at h0
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i₀).ne')
      (h0.trans (one_mul _).symm)
  intro j hjY
  have hj := sub_eq_zero.mp (hcoeff j)
  rw [hblk_eq j ⟨Y, hY⟩ hjY, hcY, one_mul] at hj
  exact blockMult_pos_iff.mp ((Nat.cast_injective hj.symm : blockMult X j = _) ▸
    characterDegree_pos ℂ j)

/-- **Mutual determination of superclasses and supercharacter blocks**: two supercharacter theories
of `G` have the same superclasses if and only if they have the same supercharacter blocks. -/
theorem superclasses_eq_iff_supercharBlocks_eq {𝒯₁ 𝒯₂ : SupercharacterTheory G} :
    𝒯₁.superclasses = 𝒯₂.superclasses ↔ 𝒯₁.supercharBlocks = 𝒯₂.supercharBlocks := by
  constructor
  · intro hK
    have hscf : 𝒯₁.superclassFunctions = 𝒯₂.superclassFunctions := by
      ext f
      simp only [mem_superclassFunctions_iff, hK]
    have hsub : ∀ (𝒮₁ 𝒮₂ : SupercharacterTheory G),
        𝒮₁.superclassFunctions = 𝒮₂.superclassFunctions →
        𝒮₁.supercharBlocks ⊆ 𝒮₂.supercharBlocks := fun 𝒮₁ 𝒮₂ heq X hX ↦ by
      obtain ⟨i₀, hi₀X⟩ := 𝒮₁.nonempty_of_mem_supercharBlocks hX
      obtain ⟨Y, ⟨hY, hi₀Y⟩, -⟩ := 𝒮₂.isPartition_supercharBlocks.2 i₀
      exact le_antisymm
        (subset_supercharBlock_of_superclassFunctions_le heq.ge hY hX hi₀Y hi₀X)
        (subset_supercharBlock_of_superclassFunctions_le heq.le hX hY hi₀X hi₀Y) ▸ hY
    exact le_antisymm (hsub 𝒯₁ 𝒯₂ hscf) (hsub 𝒯₂ 𝒯₁ hscf.symm)
  · intro hX
    have hscf : 𝒯₁.superclassFunctions = 𝒯₂.superclassFunctions :=
      le_antisymm (superclassFunctions_le_of_supercharBlocks_eq hX)
        (superclassFunctions_le_of_supercharBlocks_eq hX.symm)
    have hsub : ∀ (𝒮₁ 𝒮₂ : SupercharacterTheory G),
        𝒮₁.superclassFunctions = 𝒮₂.superclassFunctions →
        𝒮₁.superclasses ⊆ 𝒮₂.superclasses := fun 𝒮₁ 𝒮₂ heq K hK ↦ by
      have hinc : ∀ (𝒜 ℬ : SupercharacterTheory G),
          𝒜.superclassFunctions ≤ ℬ.superclassFunctions →
          ∀ C ∈ 𝒜.superclasses, ∀ D ∈ ℬ.superclasses, (C ∩ D).Nonempty → D ⊆ C := by
        rintro 𝒜 ℬ hle C hC D hD ⟨x, hxC, hxD⟩ y hyD
        have hind : C.indicator (fun _ ↦ (1 : ℂ)) ∈ 𝒜.superclassFunctions :=
          𝒜.mem_superclassFunctions_iff.mpr
            (indicator_mem_constOnSubalgebra 𝒜.isPartition_superclasses hC)
        have hval := ℬ.mem_superclassFunctions_iff.mp (hle hind) D hD y hyD x hxD
        rw [Set.indicator_of_mem hxC] at hval
        by_contra hyC; rw [Set.indicator_of_notMem hyC] at hval; exact zero_ne_one hval
      obtain ⟨x, hxK⟩ := 𝒮₁.nonempty_of_mem_superclasses hK
      obtain ⟨L, ⟨hL, hxL⟩, -⟩ := 𝒮₂.isPartition_superclasses.2 x
      exact le_antisymm (hinc 𝒮₂ 𝒮₁ heq.ge L hL K hK ⟨x, hxL, hxK⟩)
        (hinc 𝒮₁ 𝒮₂ heq.le K hK L hL ⟨x, hxK, hxL⟩) ▸ hL
    exact le_antisymm (hsub 𝒯₁ 𝒯₂ hscf) (hsub 𝒯₂ 𝒯₁ hscf.symm)

/-- The superclass partition uniquely determines a supercharacter theory of `G`. -/
theorem superclasses_injective :
    Function.Injective (SupercharacterTheory.superclasses (G := G)) := fun 𝒯₁ 𝒯₂ hK ↦
  SupercharacterTheory.ext
    (superclasses_eq_iff_supercharBlocks_eq.mp hK : 𝒯₁.supercharBlocks = 𝒯₂.supercharBlocks) hK

/-- The supercharacter block partition uniquely determines a supercharacter theory of `G`. -/
theorem supercharBlocks_injective :
    Function.Injective (SupercharacterTheory.supercharBlocks (G := G)) := fun 𝒯₁ 𝒯₂ hX ↦
  SupercharacterTheory.ext hX
    (superclasses_eq_iff_supercharBlocks_eq.mpr hX : 𝒯₁.superclasses = 𝒯₂.superclasses)

/-- Extensionality of supercharacter theories by their superclass partitions alone. -/
theorem ext_superclasses {𝒯₁ 𝒯₂ : SupercharacterTheory G}
    (h : 𝒯₁.superclasses = 𝒯₂.superclasses) : 𝒯₁ = 𝒯₂ :=
  superclasses_injective h

/-- Extensionality of supercharacter theories by their supercharacter block partitions alone. -/
theorem ext_supercharBlocks {𝒯₁ 𝒯₂ : SupercharacterTheory G}
    (h : 𝒯₁.supercharBlocks = 𝒯₂.supercharBlocks) : 𝒯₁ = 𝒯₂ :=
  supercharBlocks_injective h

end SupercharacterTheory

end MutualDetermination

section SetSumAndCentralSubalgebra

/-- The **subset sum** `∑ g ∈ C, g` of a subset `C ⊆ G` in `MonoidAlgebra k G`. -/
noncomputable def setSum (k : Type*) [Semiring k] {G : Type*} [Group G] [Finite G]
    (C : Set G) : MonoidAlgebra k G :=
  ∑ g ∈ (Set.toFinite C).toFinset, MonoidAlgebra.of k G g

/-- Definitional formula for `setSum` with an arbitrary `Fintype C` instance. -/
theorem setSum_def (k : Type*) [Semiring k] {G : Type*} [Group G] [Finite G]
    (C : Set G) [Fintype C] :
    setSum k C = ∑ g ∈ C.toFinset, MonoidAlgebra.of k G g := by
  unfold setSum
  exact Finset.sum_congr (by ext g; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem setSum_empty (k : Type*) [Semiring k] {G : Type*} [Group G] [Finite G] :
    setSum k (∅ : Set G) = 0 := by
  simp [setSum]

@[simp, grind =]
theorem setSum_singleton (k : Type*) [Semiring k] {G : Type*} [Group G] [Finite G] (g : G) :
    setSum k ({g} : Set G) = MonoidAlgebra.of k G g := by
  classical rw [setSum_def]; simp

/-- The coefficient of `g` in `setSum k C` is `1` if `g ∈ C` and `0` otherwise. -/
theorem coeff_setSum (k : Type*) [Semiring k] {G : Type*} [Group G] [Finite G]
    (C : Set G) (g : G) [Decidable (g ∈ C)] :
    (setSum k C).coeff g = if g ∈ C then 1 else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [setSum_def, MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g ∈ C
  · rw [ite_eq_left hg, Finset.sum_eq_single g]
    · simp
    · exact fun _ _ hxg ↦ ite_eq_right hxg.symm
    · exact fun h ↦ absurd (Set.mem_toFinset.mpr hg) h
  · rw [ite_eq_right hg]
    exact Finset.sum_eq_zero fun x hx ↦
      ite_eq_right fun h : g = x ↦ hg (h.symm ▸ Set.mem_toFinset.mp hx)

/-- Every superclass sum `𝒯.superclassSum k K` coincides with `setSum k K.1`. -/
theorem SupercharacterTheory.superclassSum_eq_setSum {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) (k : Type*) [Semiring k] (K : 𝒯.superclasses) :
    𝒯.superclassSum k K = setSum k K.val := by
  let _ : Fintype K.val := Fintype.ofFinite K.val
  rw [𝒯.superclassSum_def, setSum_def]

/-- A `ℂ`-submodule `V` of `MonoidAlgebra ℂ G` is a **central subalgebra** if it is contained in
`Subalgebra.center ℂ (MonoidAlgebra ℂ G)`, contains `1`, and is closed under multiplication. -/
def IsCentralSubalgebra (G : Type*) [Group G] (V : Submodule ℂ (MonoidAlgebra ℂ G)) : Prop :=
  V ≤ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)).toSubmodule ∧
    (1 : MonoidAlgebra ℂ G) ∈ V ∧
    ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V

/-- Unfolded characterization of `IsCentralSubalgebra`. -/
@[grind =]
theorem isCentralSubalgebra_iff {G : Type*} [Group G]
    {V : Submodule ℂ (MonoidAlgebra ℂ G)} :
    IsCentralSubalgebra G V ↔
      V ≤ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)).toSubmodule ∧
        (1 : MonoidAlgebra ℂ G) ∈ V ∧
        ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V :=
  Iff.rfl

/-- `IsCentralSubalgebra G V` holds if and only if `V` is the image of a unital `ℂ`-subalgebra of
`Subalgebra.center ℂ (MonoidAlgebra ℂ G)`. -/
theorem isCentralSubalgebra_iff_exists_center_subalgebra {G : Type*} [Group G]
    {V : Submodule ℂ (MonoidAlgebra ℂ G)} :
    IsCentralSubalgebra G V ↔
      ∃ B : Subalgebra ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)),
        Submodule.map (Subalgebra.val _).toLinearMap B.toSubmodule = V := by
  constructor
  · rintro ⟨hV, h1, hmul⟩
    refine ⟨{ carrier := {z : Subalgebra.center ℂ (MonoidAlgebra ℂ G) | z.val ∈ V}
              mul_mem' := fun hx hy ↦ hmul _ hx _ hy
              one_mem' := h1
              add_mem' := fun hx hy ↦ V.add_mem hx hy
              zero_mem' := V.zero_mem
              algebraMap_mem' := fun r ↦ by
                change algebraMap ℂ (MonoidAlgebra ℂ G) r ∈ V
                rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem r h1 },
      le_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) (fun x hx ↦ ⟨⟨x, hV hx⟩, hx, rfl⟩)⟩
  · rintro ⟨B, rfl⟩
    exact ⟨by rintro _ ⟨z, _, rfl⟩; exact z.property, ⟨1, B.one_mem, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x * y, B.mul_mem hx hy, rfl⟩⟩

/-- `IsCentralSubalgebra G V` holds if and only if `V` is the underlying submodule of a unital
`ℂ`-subalgebra of `MonoidAlgebra ℂ G` contained in `Subalgebra.center ℂ (MonoidAlgebra ℂ G)`. -/
theorem isCentralSubalgebra_iff_exists_subalgebra {G : Type*} [Group G]
    {V : Submodule ℂ (MonoidAlgebra ℂ G)} :
    IsCentralSubalgebra G V ↔
      ∃ B : Subalgebra ℂ (MonoidAlgebra ℂ G),
        B ≤ Subalgebra.center ℂ (MonoidAlgebra ℂ G) ∧ B.toSubmodule = V := by
  refine ⟨fun ⟨hV, h1, hmul⟩ ↦ ⟨{ carrier := V
                                  mul_mem' := fun hx hy ↦ hmul _ hx _ hy
                                  one_mem' := h1
                                  add_mem' := fun hx hy ↦ V.add_mem hx hy
                                  zero_mem' := V.zero_mem
                                  algebraMap_mem' := fun r ↦ by
                                    rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem r h1 },
    hV, rfl⟩, ?_⟩
  rintro ⟨B, hB, rfl⟩
  exact ⟨hB, B.one_mem, fun _ hx _ hy ↦ B.mul_mem hx hy⟩

section FiniteGroup

variable {G : Type*} [Group G] [Finite G]

private noncomputable def coeffLinearEquivFun : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G → ℂ) :=
  let _ : Fintype G := Fintype.ofFinite G
  { toFun := fun x ↦ x.coeff
    invFun := fun f ↦ ∑ g : G, MonoidAlgebra.single g (f g)
    left_inv := fun x ↦ by
      classical ext g; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    right_inv := fun f ↦ by
      classical
      ext g
      simp [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private theorem map_coeffLinearEquivFun_span_setSum {𝒦 : Set (Set G)}
    (h𝒦 : Setoid.IsPartition 𝒦) :
    Submodule.map (coeffLinearEquivFun (G := G)).toLinearMap
      (Submodule.span ℂ (setSum ℂ '' 𝒦)) = (constOnSubalgebra 𝒦).toSubmodule := by
  rw [Submodule.map_span, ← Set.image_comp, constOnSubalgebra_toSubmodule_eq_span h𝒦]
  congr 2; ext C g; classical change (setSum ℂ C).coeff g = _; rw [coeff_setSum]
  by_cases hg : g ∈ C <;> simp [hg]

private theorem finrank_span_setSum {𝒦 : Set (Set G)} (h𝒦 : Setoid.IsPartition 𝒦) :
    Module.finrank ℂ (Submodule.span ℂ (setSum ℂ '' 𝒦)) = Nat.card 𝒦 := by
  rw [← LinearEquiv.finrank_map_eq (coeffLinearEquivFun (G := G)),
    map_coeffLinearEquivFun_span_setSum h𝒦]
  exact finrank_constOnSubalgebra h𝒦

/-- For any partition `𝒦` of a finite group `G`, an element `x : MonoidAlgebra ℂ G` belongs to
`Submodule.span ℂ (setSum ℂ '' 𝒦)` if and only if its coefficients are constant on every `C ∈ 𝒦`. -/
theorem mem_span_setSum_iff {𝒦 : Set (Set G)} (h𝒦 : Setoid.IsPartition 𝒦)
    {x : MonoidAlgebra ℂ G} :
    x ∈ Submodule.span ℂ (setSum ℂ '' 𝒦) ↔
      ∀ C ∈ 𝒦, ∀ g ∈ C, ∀ h ∈ C, x.coeff g = x.coeff h := by
  let _ : Fintype G := Fintype.ofFinite G
  have hmap := map_coeffLinearEquivFun_span_setSum h𝒦
  constructor
  · intro hx
    have hm : coeffLinearEquivFun x ∈ (constOnSubalgebra 𝒦).toSubmodule :=
      hmap ▸ Submodule.mem_map_of_mem hx
    exact hm
  · intro hx
    have hm : coeffLinearEquivFun x ∈
        Submodule.map (coeffLinearEquivFun (G := G)).toLinearMap
          (Submodule.span ℂ (setSum ℂ '' 𝒦)) := hmap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hm
    exact coeffLinearEquivFun.injective hyx ▸ hy

/-- A subset sum `setSum ℂ C` belongs to `Subalgebra.center ℂ (MonoidAlgebra ℂ G)` if and only if
`C` is closed under conjugation in `G`. -/
theorem setSum_mem_center_iff {C : Set G} :
    setSum ℂ C ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) ↔
      ∀ g ∈ C, ∀ h : G, h * g * h⁻¹ ∈ C := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hc g hg h
    classical
    have hcomm := congrArg (fun z : MonoidAlgebra ℂ G ↦ z.coeff (h * g))
      (hc (MonoidAlgebra.of ℂ G h))
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one, inv_mul_cancel_left] at hcomm
    rw [coeff_setSum, coeff_setSum, ite_eq_left hg] at hcomm
    by_contra hnot; rw [ite_eq_right hnot] at hcomm; exact one_ne_zero hcomm
  · intro hconj a
    induction a using MonoidAlgebra.induction_on with
    | of h =>
      classical
      ext u
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply,
        MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one]
      rw [coeff_setSum, coeff_setSum]
      have hiff : h⁻¹ * u ∈ C ↔ u * h⁻¹ ∈ C :=
        ⟨fun hm ↦ by simpa [mul_assoc] using hconj (h⁻¹ * u) hm h,
         fun hm ↦ by simpa [mul_assoc] using hconj (u * h⁻¹) hm h⁻¹⟩
      by_cases hm : h⁻¹ * u ∈ C
      · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
      · rw [ite_eq_right hm, ite_eq_right (mt hiff.mpr hm)]
    | add _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | smul _ _ hx => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hx]

private noncomputable def centerToIrrFunAlgEquiv :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₐ[ℂ] (Fin (Nat.card (ConjClasses G)) → ℂ) :=
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let ρ := irreducibleRepresentation (G := G) ℂ
  have hind := pairwise_isEmpty_equiv_irreducibleRepresentation (G := G) ℂ
  have hcard : Nat.card (Fin (Nat.card (ConjClasses G))) = Nat.card (ConjClasses G) :=
    Nat.card_fin _
  AlgEquiv.ofBijective
    (AlgHom.pi fun i : Fin (Nat.card (ConjClasses G)) ↦ Representation.centralCharacter (ρ i))
    ⟨fun z₁ z₂ hz ↦ by
      rw [← Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter ρ hind
          hcard z₁,
        ← Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter ρ hind
          hcard z₂]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : Representation.centralCharacter (ρ i) z₁ =
          Representation.centralCharacter (ρ i) z₂ := congrFun hz i
      rw [hi],
     fun f ↦ ⟨∑ i : Fin (Nat.card (ConjClasses G)),
        f i • Representation.primitiveCentralIdempotentCenter (ρ i), by
      ext j
      simp only [AlgHom.pi_apply, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [Representation.centralCharacter_primitiveCentralIdempotentCenter_self, mul_one]
      · intro i _ hij
        rw [Representation.centralCharacter_primitiveCentralIdempotentCenter_eq_zero ρ hind hij,
          mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj⟩⟩

private theorem centerToIrrFunAlgEquiv_apply
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (i : Fin (Nat.card (ConjClasses G))) :
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    centerToIrrFunAlgEquiv z i =
      Representation.centralCharacter (irreducibleRepresentation ℂ i) z :=
  rfl

private theorem coeff_centerToIrrFunAlgEquiv_symm_indicator
    (X : Set (Fin (Nat.card (ConjClasses G)))) (g : G) :
    ((centerToIrrFunAlgEquiv.symm (X.indicator (fun _ ↦ (1 : ℂ)))).val).coeff g =
      (Nat.card G : ℂ)⁻¹ * starRingEnd ℂ (supercharacter X g) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let ρ := irreducibleRepresentation (G := G) ℂ
  have hind := pairwise_isEmpty_equiv_irreducibleRepresentation (G := G) ℂ
  let indX : Fin (Nat.card (ConjClasses G)) → ℂ := X.indicator (fun _ ↦ (1 : ℂ))
  have hsymm : centerToIrrFunAlgEquiv.symm indX =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        indX i • Representation.primitiveCentralIdempotentCenter (ρ i) := by
    apply centerToIrrFunAlgEquiv.injective
    rw [AlgEquiv.apply_symm_apply]; ext j
    rw [centerToIrrFunAlgEquiv_apply, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [Representation.centralCharacter_primitiveCentralIdempotentCenter_self, mul_one]
    · intro i _ hij
      rw [Representation.centralCharacter_primitiveCentralIdempotentCenter_eq_zero ρ hind hij,
        mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  rw [hsymm, AddSubmonoidClass.coe_finsetSum, MonoidAlgebra.coeff_sum, sum_apply,
    conj_supercharacter, supercharacter_def, Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ X.toFinset)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show indX i = 1 from Set.indicator_of_mem (Set.mem_toFinset.mp hi) _, one_smul,
      Representation.primitiveCentralIdempotentCenter_coe,
      Representation.primitiveCentralIdempotent_coeff,
      character_irreducibleRepresentation, irreducibleCharacter_one, mul_assoc]
  · intro i _ hni
    simp [indX, Set.indicator_of_notMem (by simpa using hni)]

/-- For every supercharacter theory `𝒯` of `G`, the `ℂ`-span of its superclass sums is a central
subalgebra of `MonoidAlgebra ℂ G`. -/
theorem SupercharacterTheory.isCentralSubalgebra_span_setSum (𝒯 : SupercharacterTheory G) :
    IsCentralSubalgebra G (Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses)) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [isCentralSubalgebra_iff_exists_center_subalgebra]
  let B : Subalgebra ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :=
    (constOnSubalgebra 𝒯.supercharBlocks).comap centerToIrrFunAlgEquiv.toAlgHom
  have hB_eq : B.toSubmodule = Submodule.map centerToIrrFunAlgEquiv.symm.toLinearMap
      (constOnSubalgebra 𝒯.supercharBlocks).toSubmodule := by ext z; simp [B]
  refine ⟨B, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [hB_eq, constOnSubalgebra_toSubmodule_eq_span 𝒯.isPartition_supercharBlocks,
      Submodule.map_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨X, hX, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_span_setSum_iff 𝒯.isPartition_superclasses]
    intro C hC g hg h hh
    change ((centerToIrrFunAlgEquiv.symm (X.indicator (fun _ ↦ (1 : ℂ)))).val).coeff g =
      ((centerToIrrFunAlgEquiv.symm (X.indicator (fun _ ↦ (1 : ℂ)))).val).coeff h
    rw [coeff_centerToIrrFunAlgEquiv_symm_indicator, coeff_centerToIrrFunAlgEquiv_symm_indicator,
      𝒯.constant_on_superclasses X hX C hC g hg h hh]
  · have hdim1 : Module.finrank ℂ (Submodule.map (Subalgebra.val _).toLinearMap B.toSubmodule) =
        Nat.card 𝒯.supercharBlocks := by
      rw [← (Submodule.equivMapOfInjective (Subalgebra.val _).toLinearMap Subtype.val_injective
          B.toSubmodule).finrank_eq, hB_eq,
        LinearEquiv.finrank_map_eq centerToIrrFunAlgEquiv.symm.toLinearEquiv]
      exact finrank_constOnSubalgebra 𝒯.isPartition_supercharBlocks
    rw [hdim1, 𝒯.card_supercharBlocks_eq_card_superclasses,
      finrank_span_setSum 𝒯.isPartition_superclasses]

/-- **Hendrickson's central-subalgebra characterization of superclass partitions**: a partition
`𝒦` of a finite group `G` is the superclass partition of a supercharacter theory of `G` if and
only if `Submodule.span ℂ (setSum ℂ '' 𝒦)` is a central subalgebra of `MonoidAlgebra ℂ G`. -/
theorem exists_supercharacterTheory_iff_isCentralSubalgebra {𝒦 : Set (Set G)}
    (h𝒦 : Setoid.IsPartition 𝒦) :
    (∃ 𝒯 : SupercharacterTheory G, 𝒯.superclasses = 𝒦) ↔
      IsCentralSubalgebra G (Submodule.span ℂ (setSum ℂ '' 𝒦)) := by
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨fun ⟨𝒯, h𝒯⟩ ↦ h𝒯 ▸ 𝒯.isCentralSubalgebra_span_setSum, fun hCenter ↦ ?_⟩
  have h1 : ({1} : Set G) ∈ 𝒦 := by
    have h1mem := (mem_span_setSum_iff h𝒦).mp hCenter.2.1
    obtain ⟨C, ⟨hC, h1C⟩, -⟩ := h𝒦.2 1
    suffices C = {1} from this ▸ hC
    ext g
    refine ⟨fun hgC ↦ ?_, fun hg ↦ (Set.mem_singleton_iff.mp hg) ▸ h1C⟩
    have hval := h1mem C hC g hgC 1 h1C
    simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hval
    by_contra hg1
    rw [Set.mem_singleton_iff] at hg1
    rw [Finsupp.single_eq_of_ne hg1] at hval
    exact zero_ne_one hval
  obtain ⟨B, hB⟩ := isCentralSubalgebra_iff_exists_center_subalgebra.mp hCenter
  let A : Subalgebra ℂ (Fin (Nat.card (ConjClasses G)) → ℂ) :=
    B.map centerToIrrFunAlgEquiv.toAlgHom
  let 𝒳 : Set (Set (Fin (Nat.card (ConjClasses G)))) := (levelSetoid A).classes
  have h𝒳 : Setoid.IsPartition 𝒳 := Setoid.isPartition_classes (levelSetoid A)
  have hA𝒳 : constOnSubalgebra 𝒳 = A := constOnSubalgebra_levelSetoid_eq A
  have hcard : Nat.card 𝒳 = Nat.card 𝒦 := by
    have hdim_B : Module.finrank ℂ B.toSubmodule =
        Module.finrank ℂ (Submodule.span ℂ (setSum ℂ '' 𝒦)) := by
      rw [← hB]
      exact (Submodule.equivMapOfInjective (Subalgebra.val _).toLinearMap Subtype.val_injective
        B.toSubmodule).finrank_eq
    calc
      Nat.card 𝒳 = Module.finrank ℂ A := by rw [← hA𝒳, finrank_constOnSubalgebra h𝒳]
      _ = Module.finrank ℂ B.toSubmodule :=
        LinearEquiv.finrank_map_eq centerToIrrFunAlgEquiv.toLinearEquiv B.toSubmodule
      _ = Nat.card 𝒦 := hdim_B.trans (finrank_span_setSum h𝒦)
  have hconst : ∀ X ∈ 𝒳, ∀ C ∈ 𝒦, ∀ g ∈ C, ∀ h ∈ C,
      supercharacter X g = supercharacter X h := fun X hX C hC g hg h hh ↦ by
    obtain ⟨z, hzB, hz_eq⟩ := (hA𝒳 ▸ indicator_mem_constOnSubalgebra h𝒳 hX :
      X.indicator (fun _ ↦ (1 : ℂ)) ∈ A)
    have hz_symm : centerToIrrFunAlgEquiv.symm (X.indicator (fun _ ↦ (1 : ℂ))) = z := by
      rw [← hz_eq]; exact centerToIrrFunAlgEquiv.symm_apply_apply z
    have hz_span : z.val ∈ Submodule.span ℂ (setSum ℂ '' 𝒦) := hB ▸ ⟨z, hzB, rfl⟩
    have hcoeff_eq := (mem_span_setSum_iff h𝒦).mp hz_span C hC g hg h hh
    rw [← hz_symm, coeff_centerToIrrFunAlgEquiv_symm_indicator,
      coeff_centerToIrrFunAlgEquiv_symm_indicator] at hcoeff_eq
    exact (RingHom.injective (starRingEnd ℂ))
      (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hcoeff_eq)
  exact ⟨⟨𝒳, 𝒦, h𝒳, h𝒦, h1, hcard, hconst⟩, rfl⟩

/-- Unique-existence form of Hendrickson's central-subalgebra characterization. -/
theorem existsUnique_supercharacterTheory_iff_isCentralSubalgebra {𝒦 : Set (Set G)}
    (h𝒦 : Setoid.IsPartition 𝒦) :
    (∃! 𝒯 : SupercharacterTheory G, 𝒯.superclasses = 𝒦) ↔
      IsCentralSubalgebra G (Submodule.span ℂ (setSum ℂ '' 𝒦)) := by
  rw [← exists_supercharacterTheory_iff_isCentralSubalgebra h𝒦]
  exact ⟨fun ⟨𝒯, h𝒯, _⟩ ↦ ⟨𝒯, h𝒯⟩,
    fun ⟨𝒯, h𝒯⟩ ↦ ⟨𝒯, h𝒯, fun 𝒯' h𝒯' ↦ SupercharacterTheory.ext_superclasses (h𝒯'.trans h𝒯.symm)⟩⟩

end FiniteGroup

/-- Non-vacuity and non-tautology witness on `Equiv.Perm (Fin 3)`: there exists a partition `𝒦`
of `S₃` containing `{1}` whose subset-sum span is not a central subalgebra of
`MonoidAlgebra ℂ (Equiv.Perm (Fin 3))` and therefore admits no supercharacter theory. -/
theorem exists_partition_permThree_not_isCentralSubalgebra :
    ∃ 𝒦 : Set (Set (Equiv.Perm (Fin 3))),
      Setoid.IsPartition 𝒦 ∧
        ({1} : Set (Equiv.Perm (Fin 3))) ∈ 𝒦 ∧
        ¬ IsCentralSubalgebra (Equiv.Perm (Fin 3)) (Submodule.span ℂ (setSum ℂ '' 𝒦)) ∧
        ¬ ∃ 𝒯 : SupercharacterTheory (Equiv.Perm (Fin 3)), 𝒯.superclasses = 𝒦 := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let tag : Equiv.Perm (Fin 3) → Fin 3 := fun g ↦ if g = 1 then 0 else if g = τ then 1 else 2
  let 𝒦 : Set (Set (Equiv.Perm (Fin 3))) := (Setoid.ker tag).classes
  have h𝒦 : Setoid.IsPartition 𝒦 := Setoid.isPartition_classes (Setoid.ker tag)
  have hτ1 : τ ≠ 1 := by decide
  have h1_mem : ({1} : Set (Equiv.Perm (Fin 3))) ∈ 𝒦 :=
    ⟨1, by
      ext g
      rw [Set.mem_singleton_iff]
      change g = 1 ↔ tag g = tag 1
      dsimp only [tag]; split_ifs <;> simp_all⟩
  have hτ_mem : ({τ} : Set (Equiv.Perm (Fin 3))) ∈ 𝒦 :=
    ⟨τ, by
      ext g
      rw [Set.mem_singleton_iff]
      change g = τ ↔ tag g = tag τ
      dsimp only [tag]; split_ifs <;> simp_all [hτ1.symm]⟩
  have hnotCenter : ¬ IsCentralSubalgebra (Equiv.Perm (Fin 3))
      (Submodule.span ℂ (setSum ℂ '' 𝒦)) := fun hc ↦ by
    have hconj := setSum_mem_center_iff.mp
      (hc.1 (Submodule.subset_span ⟨{τ}, hτ_mem, rfl⟩)) τ (Set.mem_singleton τ) σ
    exact (by decide : σ * τ * σ⁻¹ ≠ τ) (Set.mem_singleton_iff.mp hconj)
  exact ⟨𝒦, h𝒦, h1_mem, hnotCenter,
    mt (exists_supercharacterTheory_iff_isCentralSubalgebra h𝒦).mp hnotCenter⟩

end SetSumAndCentralSubalgebra

section IsomorphismTransport

namespace SupercharacterTheory

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] [Group G₃] [Finite G₃]

private theorem domCongr_setSum (e : G₁ ≃* G₂) (C : Set G₁) :
    MonoidAlgebra.domCongr ℂ ℂ e (setSum ℂ C) = setSum ℂ (e '' C) := by
  classical
  ext g₂
  rw [MonoidAlgebra.coeff_domCongr, coeff_setSum, coeff_setSum]
  have hiff : e.symm g₂ ∈ C ↔ g₂ ∈ e '' C :=
    ⟨fun h ↦ ⟨e.symm g₂, h, e.apply_symm_apply g₂⟩,
     fun ⟨x, hx, heq⟩ ↦ heq ▸ (e.symm_apply_apply x).symm ▸ hx⟩
  by_cases hm : e.symm g₂ ∈ C
  · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.mpr hm)]

private theorem exists_map_supercharacterTheory (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    ∃ 𝒯₂ : SupercharacterTheory G₂, 𝒯₂.superclasses = (fun K ↦ e '' K) '' 𝒯.superclasses := by
  have hP₂ : Setoid.IsPartition ((fun K : Set G₁ ↦ e '' K) '' 𝒯.superclasses) :=
    isPartition_image_equiv e.toEquiv 𝒯.isPartition_superclasses
  rw [exists_supercharacterTheory_iff_isCentralSubalgebra hP₂]
  have himg : setSum ℂ '' ((fun K : Set G₁ ↦ e '' K) '' 𝒯.superclasses) =
      (MonoidAlgebra.domCongr ℂ ℂ e).toLinearMap '' (setSum ℂ '' 𝒯.superclasses) := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩; exact ⟨setSum ℂ K, ⟨K, hK, rfl⟩, domCongr_setSum e K⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩; exact ⟨e '' K, ⟨K, hK, rfl⟩, (domCongr_setSum e K).symm⟩
  rw [himg, ← Submodule.map_span]
  have hV := 𝒯.isCentralSubalgebra_span_setSum
  refine ⟨?_, ⟨1, hV.2.1, map_one (MonoidAlgebra.domCongr ℂ ℂ e)⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
    intro y
    let Φ := MonoidAlgebra.domCongr ℂ ℂ e
    have hxc := (Subalgebra.mem_center_iff (R := ℂ)).mp (hV.1 hx) (Φ.symm y)
    have hmap := congrArg Φ hxc
    rwa [map_mul, map_mul, Φ.apply_symm_apply] at hmap
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, hV.2.2 x hx y hy, map_mul (MonoidAlgebra.domCongr ℂ ℂ e) x y⟩

/-- **Transport of a supercharacter theory along a group isomorphism** `e : G₁ ≃* G₂`:
the unique supercharacter theory of `G₂` whose superclasses are `{e '' K | K ∈ 𝒯.superclasses}`. -/
noncomputable def map (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    SupercharacterTheory G₂ :=
  (exists_map_supercharacterTheory e 𝒯).choose

/-- The superclasses of `𝒯.map e` are the images `e '' K` of the superclasses of `𝒯`. -/
@[simp, grind =]
theorem map_superclasses (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    (𝒯.map e).superclasses = (fun K ↦ e '' K) '' 𝒯.superclasses :=
  (exists_map_supercharacterTheory e 𝒯).choose_spec

/-- Membership characterization for the superclasses of `𝒯.map e`. -/
theorem mem_map_superclasses_iff (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) {L : Set G₂} :
    L ∈ (𝒯.map e).superclasses ↔ ∃ K ∈ 𝒯.superclasses, e '' K = L := by
  rw [map_superclasses]; rfl

@[simp]
theorem map_refl (𝒯 : SupercharacterTheory G₁) :
    𝒯.map (MulEquiv.refl G₁) = 𝒯 := by
  apply ext_superclasses; simp

@[simp]
theorem map_trans (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) (𝒯 : SupercharacterTheory G₁) :
    𝒯.map (e₁.trans e₂) = (𝒯.map e₁).map e₂ := by
  apply ext_superclasses; ext L; simp [Set.image_image]

/-- Iterated transport `(𝒯.map e₁).map e₂` equals `𝒯.map (e₁.trans e₂)`. -/
theorem map_map (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) (𝒯 : SupercharacterTheory G₁) :
    (𝒯.map e₁).map e₂ = 𝒯.map (e₁.trans e₂) :=
  (map_trans e₁ e₂ 𝒯).symm

@[simp]
theorem map_symm_map (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    (𝒯.map e).map e.symm = 𝒯 := by
  rw [← map_trans, MulEquiv.self_trans_symm, map_refl]

@[simp]
theorem map_map_symm (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₂) :
    (𝒯.map e.symm).map e = 𝒯 := by
  rw [← map_trans, MulEquiv.symm_trans_self, map_refl]

/-- The bijection `SupercharacterTheory G₁ ≃ SupercharacterTheory G₂` induced by `e : G₁ ≃* G₂`. -/
noncomputable def mapEquiv (e : G₁ ≃* G₂) :
    SupercharacterTheory G₁ ≃ SupercharacterTheory G₂ where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv := map_map_symm e

@[simp]
theorem mapEquiv_apply (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    mapEquiv e 𝒯 = 𝒯.map e :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₂) :
    (mapEquiv e).symm 𝒯 = 𝒯.map e.symm :=
  (rfl)

/-- Any group isomorphism transports `minimal G₁` to `minimal G₂`. -/
@[simp]
theorem map_minimal (e : G₁ ≃* G₂) :
    (minimal G₁).map e = minimal G₂ := by
  apply ext_superclasses
  ext L
  rw [map_superclasses, minimal_superclasses, minimal_superclasses]
  constructor
  · rintro ⟨_, ⟨C, rfl⟩, rfl⟩
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    refine ⟨ConjClasses.mk (e g), ?_⟩
    ext y
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_image]
    exact ⟨fun hy ↦ ⟨e.symm y, by simpa using (MulEquiv.isConj_apply_iff e.symm).mpr hy,
      e.apply_symm_apply y⟩, fun ⟨x, hx, hy⟩ ↦ hy ▸ (MulEquiv.isConj_apply_iff e).mpr hx⟩
  · rintro ⟨D, rfl⟩
    obtain ⟨y, rfl⟩ := ConjClasses.exists_rep D
    refine ⟨(ConjClasses.mk (e.symm y)).carrier, ⟨ConjClasses.mk (e.symm y), rfl⟩, ?_⟩
    ext z
    simp only [Set.mem_image, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    exact ⟨fun ⟨x, hx, hz⟩ ↦ hz ▸ by simpa using (MulEquiv.isConj_apply_iff e).mpr hx,
      fun hz ↦ ⟨e.symm z, (MulEquiv.isConj_apply_iff e.symm).mpr hz, e.apply_symm_apply z⟩⟩

/-- Any group isomorphism transports `maximal G₁` to `maximal G₂`. -/
@[simp]
theorem map_maximal [Nontrivial G₁] [Nontrivial G₂] (e : G₁ ≃* G₂) :
    (maximal G₁).map e = maximal G₂ := by
  apply ext_superclasses
  rw [map_superclasses, maximal_superclasses, maximal_superclasses]
  have h1 : e '' ({1} : Set G₁) = ({1} : Set G₂) := by simp
  have h1c : e '' ({1} : Set G₁)ᶜ = ({1} : Set G₂)ᶜ := by
    ext y; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ fun h ↦ hx (e.injective (h.trans (map_one e).symm)),
      fun hy ↦ ⟨e.symm y, fun h ↦ hy (by rw [← e.apply_symm_apply y, h, map_one]),
        e.apply_symm_apply y⟩⟩
  ext L; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨K, rfl | rfl, rfl⟩; exacts [Or.inl h1, Or.inr h1c],
    by rintro (rfl | rfl); exacts [⟨{1}, Or.inl rfl, h1⟩, ⟨({1} : Set G₁)ᶜ, Or.inr rfl, h1c⟩]⟩

/-- **Compatibility of `ofSubgroupAut` with isomorphism transport**: conjugating
`H : Subgroup (MulAut G₁)` by `e : G₁ ≃* G₂` via `MulAut.congr e` transports `ofSubgroupAut H` to
`(ofSubgroupAut H).map e`. -/
@[simp]
theorem ofSubgroupAut_map (e : G₁ ≃* G₂) (H : Subgroup (MulAut G₁)) :
    ofSubgroupAut (H.map (MulAut.congr e : MulAut G₁ →* MulAut G₂)) =
      (ofSubgroupAut H).map e := by
  have himg : ∀ (g : G₁),
      e '' {g' : G₁ | ∃ φ ∈ H, IsConj (φ g) g'} =
        {y' : G₂ | ∃ ψ ∈ H.map (MulAut.congr e : MulAut G₁ →* MulAut G₂), IsConj (ψ (e g)) y'} := by
    intro g; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map]
    constructor
    · rintro ⟨x, ⟨φ, hφ, hconj⟩, rfl⟩
      refine ⟨MulAut.congr e φ, ⟨φ, hφ, rfl⟩, ?_⟩
      simpa [MulAut.congr_apply] using (MulEquiv.isConj_apply_iff e).mpr hconj
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, hconj⟩
      refine ⟨e.symm z, ⟨φ, hφ, ?_⟩, e.apply_symm_apply z⟩
      simpa [MulAut.congr_apply] using (MulEquiv.isConj_apply_iff e.symm).mpr hconj
  apply ext_superclasses
  ext L
  rw [ofSubgroupAut_superclasses, mem_autSuperclasses_iff, map_superclasses]
  simp only [ofSubgroupAut_superclasses, Set.mem_image, mem_autSuperclasses_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨e.symm y, rfl⟩, by simpa [e.apply_symm_apply] using himg (e.symm y)⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨e g, himg g⟩

/-- Symmetric orientation of `SupercharacterTheory.ofSubgroupAut_map`. -/
theorem map_ofSubgroupAut (e : G₁ ≃* G₂) (H : Subgroup (MulAut G₁)) :
    (ofSubgroupAut H).map e = ofSubgroupAut (H.map (MulAut.congr e).toMonoidHom) :=
  (ofSubgroupAut_map e H).symm

end SupercharacterTheory

end IsomorphismTransport

section SupernormalAndRestrictDeflate

namespace SupercharacterTheory

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup `N : Subgroup G` is **supernormal** (`𝒯`-normal) for `𝒯 : SupercharacterTheory G` if
`(N : Set G)` is a union of superclasses of `𝒯`. -/
def IsSupernormal (𝒯 : SupercharacterTheory G) (N : Subgroup G) : Prop :=
  ∃ S ⊆ 𝒯.superclasses, (N : Set G) = ⋃₀ S

/-- Unfolded characterization of `SupercharacterTheory.IsSupernormal`. -/
@[grind =]
theorem isSupernormal_iff {𝒯 : SupercharacterTheory G} {N : Subgroup G} :
    𝒯.IsSupernormal N ↔ ∃ S ⊆ 𝒯.superclasses, (N : Set G) = ⋃₀ S :=
  Iff.rfl

/-- `N` is supernormal for `𝒯` if and only if every superclass of `𝒯` meeting `N` lies in `N`. -/
theorem isSupernormal_iff_forall_inter_nonempty_subset {𝒯 : SupercharacterTheory G}
    {N : Subgroup G} :
    𝒯.IsSupernormal N ↔
      ∀ K ∈ 𝒯.superclasses, (K ∩ (N : Set G)).Nonempty → K ⊆ (N : Set G) := by
  constructor
  · rintro ⟨S, hS, hN⟩ K hK ⟨g, hgK, hgN⟩
    obtain ⟨K', hK'S, hgK'⟩ := Set.mem_sUnion.mp (hN ▸ hgN)
    exact eq_of_mem_partition_of_mem 𝒯.isPartition_superclasses hK (hS hK'S) hgK hgK' ▸
      hN ▸ Set.subset_sUnion_of_mem hK'S
  · intro h
    refine ⟨{K ∈ 𝒯.superclasses | K ⊆ (N : Set G)}, fun _ hK ↦ hK.1,
      le_antisymm (fun g hg ↦ ?_) (Set.sUnion_subset fun _ hK ↦ hK.2)⟩
    obtain ⟨K, ⟨hK, hgK⟩, -⟩ := 𝒯.isPartition_superclasses.2 g
    exact ⟨K, ⟨hK, h K hK ⟨g, hgK, hg⟩⟩, hgK⟩

/-- Every superclass of `𝒯` is either contained in a `𝒯`-supernormal subgroup `N` or disjoint from
`N`. -/
theorem subset_or_disjoint_of_isSupernormal {𝒯 : SupercharacterTheory G} {N : Subgroup G}
    (hN : 𝒯.IsSupernormal N) {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    K ⊆ (N : Set G) ∨ Disjoint K (N : Set G) :=
  (em (Disjoint K (N : Set G))).symm.imp_left fun hd ↦
    isSupernormal_iff_forall_inter_nonempty_subset.mp hN K hK
      (Set.not_disjoint_iff_nonempty_inter.mp hd)

@[simp]
theorem isSupernormal_bot (𝒯 : SupercharacterTheory G) :
    𝒯.IsSupernormal ⊥ :=
  ⟨{{1}}, Set.singleton_subset_iff.mpr 𝒯.singleton_one_mem_superclasses, by simp⟩

@[simp]
theorem isSupernormal_top (𝒯 : SupercharacterTheory G) :
    𝒯.IsSupernormal ⊤ :=
  isSupernormal_iff_forall_inter_nonempty_subset.mpr fun _ _ _ g _ ↦ Subgroup.mem_top g

/-- **Every supernormal subgroup is normal** in `G`. -/
theorem normal_of_isSupernormal {𝒯 : SupercharacterTheory G} {N : Subgroup G}
    (hN : 𝒯.IsSupernormal N) : N.Normal :=
  ⟨fun n hn g ↦ by
    obtain ⟨K, ⟨hK, hnK⟩, -⟩ := 𝒯.isPartition_superclasses.2 n
    exact isSupernormal_iff_forall_inter_nonempty_subset.mp hN K hK ⟨n, hnK, hn⟩
      (𝒯.isConj_mem_superclass hK hnK (isConj_iff.mpr ⟨g, rfl⟩))⟩

/-- Supernormality is preserved and reflected under transport along a group isomorphism. -/
@[simp]
theorem isSupernormal_map_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) (N : Subgroup G₁) :
    (𝒯.map e).IsSupernormal (N.map (e : G₁ →* G₂)) ↔ 𝒯.IsSupernormal N := by
  rw [isSupernormal_iff_forall_inter_nonempty_subset,
    isSupernormal_iff_forall_inter_nonempty_subset, map_superclasses]
  constructor
  · intro h K hK ⟨x, hxK, hxN⟩ y hyK
    obtain ⟨z, hzN, hze⟩ := h (e '' K) ⟨K, hK, rfl⟩ ⟨e x, ⟨x, hxK, rfl⟩, ⟨x, hxN, rfl⟩⟩
      ⟨y, hyK, rfl⟩
    exact e.injective hze ▸ hzN
  · rintro h _ ⟨K, hK, rfl⟩ ⟨_, ⟨x, hxK, rfl⟩, ⟨z, hzN, hze⟩⟩ _ ⟨y, hyK, rfl⟩
    exact ⟨y, h K hK ⟨x, hxK, e.injective hze ▸ hzN⟩ hyK, rfl⟩

/-- A supercharacter theory `𝒮` of a normal subgroup `M ◁ G` is **`G`-conjugation-invariant** if
every superclass `K ∈ 𝒮.superclasses` satisfies `MulAut.conjNormal g '' K = K` for all `g : G`. -/
def IsConjInvariant {M : Subgroup G} [M.Normal] (𝒮 : SupercharacterTheory M) : Prop :=
  ∀ (g : G), ∀ K ∈ 𝒮.superclasses, MulAut.conjNormal g '' K = K

/-- Unfolded characterization of `SupercharacterTheory.IsConjInvariant`. -/
@[grind =]
theorem isConjInvariant_iff {M : Subgroup G} [M.Normal] {𝒮 : SupercharacterTheory M} :
    𝒮.IsConjInvariant ↔ ∀ (g : G), ∀ K ∈ 𝒮.superclasses, MulAut.conjNormal g '' K = K :=
  Iff.rfl

/-- Elementwise membership characterization of `G`-conjugation invariance. -/
theorem isConjInvariant_iff_mem {M : Subgroup G} [M.Normal] {𝒮 : SupercharacterTheory M} :
    𝒮.IsConjInvariant ↔ ∀ (g : G), ∀ K ∈ 𝒮.superclasses, ∀ m ∈ K, MulAut.conjNormal g m ∈ K := by
  refine ⟨fun h g K hK m hm ↦ h g K hK ▸ ⟨m, hm, rfl⟩, fun h g K hK ↦ Set.ext fun m ↦ ?_⟩
  refine ⟨fun ⟨n, hn, hnm⟩ ↦ hnm ▸ h g K hK n hn, fun hm ↦ ⟨MulAut.conjNormal g⁻¹ m,
    h g⁻¹ K hK m hm, ?_⟩⟩
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- `𝒮` is `G`-conjugation-invariant if and only if `setSum ℂ (Subtype.val '' K)` lies in
`Subalgebra.center ℂ (MonoidAlgebra ℂ G)` for every `K ∈ 𝒮.superclasses`. -/
theorem isConjInvariant_iff_setSum_mem_center {M : Subgroup G} [M.Normal]
    {𝒮 : SupercharacterTheory M} :
    𝒮.IsConjInvariant ↔
      ∀ K ∈ 𝒮.superclasses,
        setSum ℂ ((Subtype.val : M → G) '' K) ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  rw [isConjInvariant_iff_mem]
  constructor
  · intro h K hK
    rw [setSum_mem_center_iff]
    rintro _ ⟨m, hm, rfl⟩ g
    exact ⟨MulAut.conjNormal g m, h g K hK m hm, MulAut.conjNormal_apply g m⟩
  · intro h g K hK m hm
    obtain ⟨n, hnK, hng⟩ := setSum_mem_center_iff.mp (h K hK) m ⟨m, hm, rfl⟩ g
    have hmn : n = MulAut.conjNormal g m :=
      Subtype.ext (hng.trans (MulAut.conjNormal_apply g m).symm)
    exact hmn ▸ hnK

/-- Every `G`-conjugation-invariant supercharacter theory `𝒮` of `M ◁ G` is fixed under
`SupercharacterTheory.map (MulAut.conjNormal g)` for all `g : G`. -/
theorem IsConjInvariant.map_conjNormal {M : Subgroup G} [M.Normal]
    {𝒮 : SupercharacterTheory M} (h : 𝒮.IsConjInvariant) (g : G) :
    𝒮.map (MulAut.conjNormal g) = 𝒮 := by
  apply ext_superclasses
  rw [map_superclasses]
  ext K; simp only [Set.mem_image]
  exact ⟨fun ⟨L, hL, hLK⟩ ↦ by rwa [← hLK, h g L hL], fun hK ↦ ⟨K, hK, h g K hK⟩⟩

/-- Sharpness witness on `Equiv.Perm (Fin 3)` for `M = A₃`: `minimal A₃` satisfies
`∀ g, (minimal A₃).map (MulAut.conjNormal g) = minimal A₃`, yet `minimal A₃` is NOT
`S₃`-conjugation-invariant because odd permutations swap its two 3-cycle singleton superclasses. -/
theorem map_conjNormal_minimal_ker_sign_permThree :
    let M : Subgroup (Equiv.Perm (Fin 3)) := MonoidHom.ker Equiv.Perm.sign
    (∀ g : Equiv.Perm (Fin 3), (minimal M).map (MulAut.conjNormal g) = minimal M) ∧
      ¬ (minimal M).IsConjInvariant := by
  let M : Subgroup (Equiv.Perm (Fin 3)) := MonoidHom.ker Equiv.Perm.sign
  refine ⟨fun g ↦ map_minimal (MulAut.conjNormal g), fun hinv ↦ ?_⟩
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcM : c ∈ M := by decide
  let cm : M := ⟨c, hcM⟩
  have hno : ∀ u : Equiv.Perm (Fin 3), u ∈ MonoidHom.ker Equiv.Perm.sign →
      u * (Equiv.swap 0 1 * c * (Equiv.swap 0 1)⁻¹) * u⁻¹ ≠ c := by decide
  have hconj := isConjInvariant_iff_mem.mp hinv (Equiv.swap 0 1) _
    (by rw [minimal_superclasses]; exact ⟨ConjClasses.mk cm, rfl⟩) cm ConjClasses.mem_carrier_mk
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hconj
  obtain ⟨u, hu⟩ := hconj
  have hval := congrArg Subtype.val hu
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply] at hval
  exact hno u.val u.property hval

/-- Over a commutative finite group `A`, every supercharacter theory of any subgroup `M ≤ A` is
automatically `A`-conjugation-invariant. -/
theorem isConjInvariant_of_commGroup {A : Type*} [CommGroup A] [Finite A]
    {M : Subgroup A} (𝒮 : SupercharacterTheory M) :
    𝒮.IsConjInvariant := by
  rw [isConjInvariant_iff_mem]
  intro g K _ m hm
  have hgm : MulAut.conjNormal g m = m := by ext; rw [MulAut.conjNormal_apply]; simp
  rwa [hgm]

/-! ### Restriction to a supernormal subgroup -/

private theorem isPartition_restrict_superclasses {𝒯 : SupercharacterTheory G} {N : Subgroup G}
    (hN : 𝒯.IsSupernormal N) :
    Setoid.IsPartition {K : Set N | ((Subtype.val : N → G) '' K) ∈ 𝒯.superclasses} := by
  refine ⟨fun hempty ↦ 𝒯.isPartition_superclasses.1 (by simpa using hempty), fun n ↦ ?_⟩
  obtain ⟨C, ⟨hC, hnC⟩, huniq⟩ := 𝒯.isPartition_superclasses.2 (n : G)
  have hCN := isSupernormal_iff_forall_inter_nonempty_subset.mp hN C hC ⟨n, hnC, n.property⟩
  have himg : (Subtype.val : N → G) '' (Subtype.val ⁻¹' C) = C :=
    Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hCN hg⟩, rfl⟩
  refine ⟨Subtype.val ⁻¹' C, ⟨by simpa [Set.mem_ofPred_eq, himg] using hC, hnC⟩, fun K ⟨hK, hnK⟩ ↦
    ?_⟩
  rw [← huniq _ ⟨hK, ⟨n, hnK, rfl⟩⟩, Set.preimage_image_eq K Subtype.val_injective]

omit [Finite G] in
private theorem coeff_mapDomainAlgHom_subtype (N : Subgroup G) (x : MonoidAlgebra ℂ N) (n : N) :
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ N.subtype x).coeff (n : G) = x.coeff n := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of m => simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  | add _ _ hu hv =>
    rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, add_apply,
      add_apply, hu, hv]
  | smul _ _ hu =>
    rw [map_smul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, smul_apply,
      smul_apply, hu]

private theorem mapDomainAlgHom_subtype_setSum (N : Subgroup G) (K : Set N) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ N.subtype (setSum ℂ K) =
      setSum ℂ ((Subtype.val : N → G) '' K) := by
  classical
  ext g
  rw [coeff_setSum]
  by_cases hg : g ∈ N
  · change (MonoidAlgebra.mapDomainAlgHom ℂ ℂ N.subtype (setSum ℂ K)).coeff
      ((⟨g, hg⟩ : N) : G) = _
    rw [coeff_mapDomainAlgHom_subtype, coeff_setSum]
    have hiff : (⟨g, hg⟩ : N) ∈ K ↔ g ∈ (Subtype.val : N → G) '' K :=
      ⟨fun h ↦ ⟨⟨g, hg⟩, h, rfl⟩, fun ⟨n, hn, hng⟩ ↦ (Subtype.ext hng : n = ⟨g, hg⟩) ▸ hn⟩
    by_cases hm : (⟨g, hg⟩ : N) ∈ K
    · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (mt hiff.mpr hm)]
  · rw [ite_eq_right (fun ⟨n, _, hng⟩ ↦ hg (hng ▸ n.property))]
    have hzero : ∀ x : MonoidAlgebra ℂ N,
        (MonoidAlgebra.mapDomainAlgHom ℂ ℂ N.subtype x).coeff g = 0 := fun x ↦ by
      induction x using MonoidAlgebra.induction_on with
      | of m =>
        simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
          show (m : G) ≠ g from fun h ↦ hg (h ▸ m.property)]
      | add _ _ hu hv =>
        rw [map_add, MonoidAlgebra.coeff_add, add_apply, hu, hv, add_zero]
      | smul _ _ hu =>
        rw [map_smul, MonoidAlgebra.coeff_smul, smul_apply, hu, smul_zero]
    exact hzero _

private theorem exists_restrict_supercharacterTheory (𝒯 : SupercharacterTheory G)
    (N : Subgroup G) (hN : 𝒯.IsSupernormal N) :
    ∃ 𝒮 : SupercharacterTheory N,
      𝒮.superclasses = {K : Set N | ((Subtype.val : N → G) '' K) ∈ 𝒯.superclasses} := by
  let 𝒦_N : Set (Set N) := {K : Set N | ((Subtype.val : N → G) '' K) ∈ 𝒯.superclasses}
  have hP : Setoid.IsPartition 𝒦_N := isPartition_restrict_superclasses hN
  rw [exists_supercharacterTheory_iff_isCentralSubalgebra hP]
  have hmap_span : ∀ x ∈ Submodule.span ℂ (setSum ℂ '' 𝒦_N),
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ N.subtype x ∈
        Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨K, hK, rfl⟩ := hz
      rw [mapDomainAlgHom_subtype_setSum]
      exact Submodule.subset_span ⟨Subtype.val '' K, hK, rfl⟩
    | zero => simp
    | add _ _ _ _ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
    | smul c _ _ hx₁ => rw [map_smul]; exact Submodule.smul_mem _ c hx₁
  refine ⟨Submodule.span_le.mpr ?_, ?_, fun x hx y hy ↦ ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    change setSum ℂ K ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ N)
    rw [setSum_mem_center_iff]
    intro m hm n
    obtain ⟨m', hm'K, hm'eq⟩ :=
      𝒯.isConj_mem_superclass hK ⟨m, hm, rfl⟩ (isConj_iff.mpr ⟨(n : G), rfl⟩)
    exact (Subtype.ext hm'eq : m' = n * m * n⁻¹) ▸ hm'K
  · have h1N : ({1} : Set N) ∈ 𝒦_N := by
      change (Subtype.val : N → G) '' ({1} : Set N) ∈ 𝒯.superclasses
      rw [Set.image_singleton, OneMemClass.coe_one]
      exact 𝒯.singleton_one_mem_superclasses
    rw [← map_one (MonoidAlgebra.of ℂ N), ← setSum_singleton ℂ (1 : N)]
    exact Submodule.subset_span ⟨{1}, h1N, rfl⟩
  · have hxyG : MonoidAlgebra.mapDomainAlgHom ℂ ℂ N.subtype (x * y) ∈
        Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
      rw [map_mul]
      exact 𝒯.isCentralSubalgebra_span_setSum.2.2 _ (hmap_span x hx) _ (hmap_span y hy)
    rw [mem_span_setSum_iff 𝒯.isPartition_superclasses] at hxyG
    rw [mem_span_setSum_iff hP]
    intro K hK n₁ hn₁ n₂ hn₂
    rw [← coeff_mapDomainAlgHom_subtype N (x * y) n₁,
      ← coeff_mapDomainAlgHom_subtype N (x * y) n₂]
    exact hxyG (Subtype.val '' K) hK n₁ ⟨n₁, hn₁, rfl⟩ n₂ ⟨n₂, hn₂, rfl⟩

/-- **Restriction of a supercharacter theory** `𝒯` of `G` to a `𝒯`-supernormal subgroup `N ≤ G`. -/
noncomputable def restrict (𝒯 : SupercharacterTheory G) (N : Subgroup G)
    (hN : 𝒯.IsSupernormal N) : SupercharacterTheory N :=
  (exists_restrict_supercharacterTheory 𝒯 N hN).choose

/-- The superclasses of `𝒯.restrict N hN` are `{K ⊆ N | Subtype.val '' K ∈ 𝒯.superclasses}`. -/
@[simp, grind =]
theorem restrict_superclasses (𝒯 : SupercharacterTheory G) (N : Subgroup G)
    (hN : 𝒯.IsSupernormal N) :
    (𝒯.restrict N hN).superclasses =
      {K : Set N | ((Subtype.val : N → G) '' K) ∈ 𝒯.superclasses} :=
  (exists_restrict_supercharacterTheory 𝒯 N hN).choose_spec

/-- Equivalent preimage description of `(𝒯.restrict N hN).superclasses`. -/
theorem restrict_superclasses_eq_preimage (𝒯 : SupercharacterTheory G) (N : Subgroup G)
    (hN : 𝒯.IsSupernormal N) :
    (𝒯.restrict N hN).superclasses =
      (fun C : Set G ↦ (Subtype.val : N → G) ⁻¹' C) ''
        {C ∈ 𝒯.superclasses | C ⊆ (N : Set G)} := by
  rw [restrict_superclasses]
  ext K; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hK ↦ ⟨Subtype.val '' K, ⟨hK, ?_⟩, Set.preimage_image_eq K Subtype.val_injective⟩, ?_⟩
  · rintro _ ⟨n, _, rfl⟩; exact n.property
  · rintro ⟨C, ⟨hC, hCN⟩, rfl⟩
    rwa [Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hCN hg⟩, rfl⟩]

/-- The restricted supercharacter theory `𝒯.restrict N hN` is `G`-conjugation-invariant. -/
theorem isConjInvariant_restrict (𝒯 : SupercharacterTheory G) (N : Subgroup G) [N.Normal]
    (hN : 𝒯.IsSupernormal N) :
    (𝒯.restrict N hN).IsConjInvariant := by
  rw [isConjInvariant_iff_setSum_mem_center, restrict_superclasses]
  intro K hK; rw [setSum_mem_center_iff]
  rintro _ ⟨n, hn, rfl⟩ g
  exact 𝒯.isConj_mem_superclass hK ⟨n, hn, rfl⟩ (isConj_iff.mpr ⟨g, rfl⟩)

/-! ### Deflation to the quotient by a supernormal subgroup -/

private theorem coeff_setSum_mul_ne_zero_iff (A B : Set G) (g : G) :
    (setSum ℂ A * setSum ℂ B).coeff g ≠ 0 ↔ ∃ x ∈ A, ∃ y ∈ B, x * y = g := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hmul : (setSum ℂ A * setSum ℂ B).coeff g =
      (((A.toFinset ×ˢ B.toFinset).filter fun p : G × G ↦ p.1 * p.2 = g).card : ℂ) := by
    rw [setSum_def, setSum_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simpa only [Finset.sum_product, eq_comm (a := g)] using
      (Finset.sum_boole (R := ℂ) (fun p : G × G ↦ p.1 * p.2 = g) (A.toFinset ×ˢ B.toFinset))
  rw [hmul, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_product, Set.mem_toFinset, Prod.forall, not_forall, not_not]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hxy⟩⟩

/-- **Coset-union lemma for supernormal subgroups**: if `N` is `𝒯`-supernormal, then for every
`K ∈ 𝒯.superclasses`, `(QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' K)` is a union of
superclasses of `𝒯`. -/
theorem exists_sUnion_preimage_image_mk'_of_isSupernormal (𝒯 : SupercharacterTheory G)
    (N : Subgroup G) [N.Normal] (hN : 𝒯.IsSupernormal N) {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    ∃ S ⊆ 𝒯.superclasses,
      (QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' K) = ⋃₀ S := by
  let U : Set G := (QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' K)
  have hN_span : setSum ℂ (N : Set G) ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
    rw [mem_span_setSum_iff 𝒯.isPartition_superclasses]
    intro C hC g hg h hh; classical rw [coeff_setSum, coeff_setSum]
    rcases subset_or_disjoint_of_isSupernormal hN hC with hsub | hdisj
    · rw [ite_eq_left (hsub hg), ite_eq_left (hsub hh)]
    · rw [ite_eq_right (Set.disjoint_left.mp hdisj hg),
        ite_eq_right (Set.disjoint_left.mp hdisj hh)]
  have hprod_span := 𝒯.isCentralSubalgebra_span_setSum.2.2 _
    (Submodule.subset_span ⟨K, hK, rfl⟩) _ hN_span
  have hmem_U : ∀ g : G, g ∈ U ↔ (setSum ℂ K * setSum ℂ (N : Set G)).coeff g ≠ 0 := fun g ↦ by
    rw [coeff_setSum_mul_ne_zero_iff]
    simp only [U, Set.mem_preimage, Set.mem_image, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact ⟨fun ⟨x, hxK, hxg⟩ ↦ ⟨x, hxK, x⁻¹ * g, hxg, by group⟩,
      fun ⟨x, hxK, y, hyN, hxy⟩ ↦ hxy ▸ ⟨x, hxK, by simpa using hyN⟩⟩
  refine ⟨{C ∈ 𝒯.superclasses | C ⊆ U}, fun _ hC ↦ hC.1,
    le_antisymm (fun g hg ↦ ?_) (Set.sUnion_subset fun _ hC ↦ hC.2)⟩
  obtain ⟨C, ⟨hC, hgC⟩, -⟩ := 𝒯.isPartition_superclasses.2 g
  refine ⟨C, ⟨hC, fun y hyC ↦ ?_⟩, hgC⟩
  rw [hmem_U, (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hprod_span C hC y hyC g hgC]
  exact (hmem_U g).mp hg

private theorem isPartition_deflate_superclasses {𝒯 : SupercharacterTheory G} {N : Subgroup G}
    [N.Normal] (hN : 𝒯.IsSupernormal N) :
    Setoid.IsPartition ((fun K : Set G ↦ (QuotientGroup.mk' N) '' K) '' 𝒯.superclasses) := by
  let π := QuotientGroup.mk' N
  refine ⟨fun ⟨K, hK, hempty⟩ ↦ 𝒯.isPartition_superclasses.1 (Set.image_eq_empty.mp hempty ▸ hK),
    fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨K, ⟨hK, hgK⟩, -⟩ := 𝒯.isPartition_superclasses.2 g
  refine ⟨π '' K, ⟨⟨K, hK, rfl⟩, ⟨g, hgK, rfl⟩⟩, ?_⟩
  rintro _ ⟨⟨K', hK', rfl⟩, hqK'⟩
  have hsub : ∀ C₁ ∈ 𝒯.superclasses, ∀ C₂ ∈ 𝒯.superclasses,
      (π '' C₁ ∩ π '' C₂).Nonempty → π '' C₁ ⊆ π '' C₂ := by
    rintro C₁ hC₁ C₂ hC₂ ⟨_, ⟨x₁, hx₁, rfl⟩, hx₂⟩ _ ⟨y₁, hy₁, rfl⟩
    obtain ⟨S, hS, hU⟩ := exists_sUnion_preimage_image_mk'_of_isSupernormal 𝒯 N hN hC₂
    have hxU : x₁ ∈ ⋃₀ S := hU ▸ (hx₂ : x₁ ∈ π ⁻¹' (π '' C₂))
    obtain ⟨C', hC'S, hxC'⟩ := Set.mem_sUnion.mp hxU
    have hEq := eq_of_mem_partition_of_mem 𝒯.isPartition_superclasses hC₁ (hS hC'S) hx₁ hxC'
    have hyU : y₁ ∈ π ⁻¹' (π '' C₂) := hU.symm ▸ Set.subset_sUnion_of_mem hC'S (hEq ▸ hy₁)
    exact hyU
  exact le_antisymm (hsub K' hK' K hK ⟨π g, hqK', ⟨g, hgK, rfl⟩⟩)
    (hsub K hK K' hK' ⟨π g, ⟨g, hgK, rfl⟩, hqK'⟩)

omit [Finite G] in
private theorem coeff_mapDomainAlgHom_mk' (N : Subgroup G) [N.Normal] [Fintype N]
    (z : MonoidAlgebra ℂ G) (g : G) :
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N) z).coeff (QuotientGroup.mk' N g) =
      ∑ n : N, z.coeff (g * (n : G)) := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of x =>
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq]
    by_cases hmem : g⁻¹ * x ∈ N
    · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨g⁻¹ * x, hmem⟩]
      · simp [mul_inv_cancel_left]
      · intro n _ hne
        refine ite_eq_right fun heq ↦ hne (Subtype.ext ?_)
        exact (by rw [← heq, inv_mul_cancel_left] : g⁻¹ * x = (n : G)).symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hmem]
      refine (Finset.sum_eq_zero fun n _ ↦ ite_eq_right fun heq ↦ hmem ?_).symm
      rw [← heq, inv_mul_cancel_left]
      exact n.property
  | add _ _ hu hv =>
    rw [map_add, MonoidAlgebra.coeff_add, add_apply, hu, hv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  | smul _ _ hu =>
    rw [map_smul, MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem mapDomainAlgHom_mk'_setSum_preimage (N : Subgroup G) [N.Normal]
    (L : Set (G ⧸ N)) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N)
        (setSum ℂ ((QuotientGroup.mk' N) ⁻¹' L)) =
      (Nat.card N : ℂ) • setSum ℂ L := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [coeff_mapDomainAlgHom_mk', MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum]
  have hterm : ∀ n : N, (setSum ℂ ((QuotientGroup.mk' N) ⁻¹' L)).coeff (g * (n : G)) =
      if QuotientGroup.mk' N g ∈ L then 1 else 0 := fun n ↦ by
    rw [coeff_setSum]
    have hn1 : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff (n : G)).mpr n.property
    have hmk : QuotientGroup.mk' N (g * (n : G)) = QuotientGroup.mk' N g := by
      rw [map_mul, hn1, mul_one]
    have hiff : g * (n : G) ∈ (QuotientGroup.mk' N) ⁻¹' L ↔ QuotientGroup.mk' N g ∈ L := by
      rw [Set.mem_preimage, hmk]
    by_cases hm : QuotientGroup.mk' N g ∈ L
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]

private theorem exists_deflate_supercharacterTheory (𝒯 : SupercharacterTheory G)
    (N : Subgroup G) [N.Normal] (hN : 𝒯.IsSupernormal N) :
    ∃ 𝒬 : SupercharacterTheory (G ⧸ N),
      𝒬.superclasses = (fun K ↦ (QuotientGroup.mk' N) '' K) '' 𝒯.superclasses := by
  let _ : Fintype N := Fintype.ofFinite N
  let π := QuotientGroup.mk' N
  let 𝒦_Q : Set (Set (G ⧸ N)) := (fun K : Set G ↦ π '' K) '' 𝒯.superclasses
  have hP : Setoid.IsPartition 𝒦_Q := isPartition_deflate_superclasses hN
  rw [exists_supercharacterTheory_iff_isCentralSubalgebra hP]
  have hpre_span : ∀ L ∈ 𝒦_Q,
      setSum ℂ (π ⁻¹' L) ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨S, hS, hU⟩ := exists_sUnion_preimage_image_mk'_of_isSupernormal 𝒯 N hN hK
    rw [mem_span_setSum_iff 𝒯.isPartition_superclasses]
    intro C hC g hg h hh; classical rw [coeff_setSum, coeff_setSum]
    by_cases hgU : g ∈ π ⁻¹' (π '' K)
    · obtain ⟨C', hC'S, hgC'⟩ := Set.mem_sUnion.mp (hU ▸ hgU)
      have hEq := eq_of_mem_partition_of_mem 𝒯.isPartition_superclasses hC (hS hC'S) hg hgC'
      rw [ite_eq_left hgU, ite_eq_left (hU ▸ Set.subset_sUnion_of_mem hC'S (hEq ▸ hh))]
    · have hhU : h ∉ π ⁻¹' (π '' K) := fun hhU ↦ by
        obtain ⟨C', hC'S, hhC'⟩ := Set.mem_sUnion.mp (hU ▸ hhU)
        have hEq := eq_of_mem_partition_of_mem 𝒯.isPartition_superclasses hC (hS hC'S) hh hhC'
        exact hgU (hU ▸ Set.subset_sUnion_of_mem hC'S (hEq ▸ hg))
      rw [ite_eq_right hgU, ite_eq_right hhU]
  have hNne : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨Submodule.span_le.mpr ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    change setSum ℂ (π '' K) ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G ⧸ N))
    rw [setSum_mem_center_iff]
    rintro _ ⟨x, hxK, rfl⟩ q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨g * x * g⁻¹, 𝒯.isConj_mem_superclass hK hxK (isConj_iff.mpr ⟨g, rfl⟩),
      by rw [map_mul, map_mul, map_inv]⟩
  · have h1Q : ({1} : Set (G ⧸ N)) ∈ 𝒦_Q :=
      ⟨{1}, 𝒯.singleton_one_mem_superclasses, by dsimp only; rw [Set.image_singleton, map_one]⟩
    rw [← map_one (MonoidAlgebra.of ℂ (G ⧸ N)), ← setSum_singleton ℂ (1 : G ⧸ N)]
    exact Submodule.subset_span ⟨{1}, h1Q, rfl⟩
  · have hmul_gen : ∀ L₁ ∈ 𝒦_Q, ∀ L₂ ∈ 𝒦_Q,
        setSum ℂ L₁ * setSum ℂ L₂ ∈ Submodule.span ℂ (setSum ℂ '' 𝒦_Q) := fun L₁ hL₁ L₂ hL₂ ↦ by
      let z : MonoidAlgebra ℂ G := setSum ℂ (π ⁻¹' L₁) * setSum ℂ (π ⁻¹' L₂)
      have hz_span : z ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
        𝒯.isCentralSubalgebra_span_setSum.2.2 _ (hpre_span L₁ hL₁) _ (hpre_span L₂ hL₂)
      have hz_right : ∀ (g : G) (n : N), z.coeff (g * (n : G)) = z.coeff g := fun g n ↦ by
        have hmul_m : ∀ m : N, setSum ℂ (π ⁻¹' L₂) * MonoidAlgebra.of ℂ G (m : G) =
            setSum ℂ (π ⁻¹' L₂) := fun m ↦ by
          classical
          ext u
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one,
            coeff_setSum, coeff_setSum]
          have hm1 : π (m : G) = 1 := (QuotientGroup.eq_one_iff (m : G)).mpr m.property
          have hmk : π (u * (m : G)⁻¹) = π u := by rw [map_mul, map_inv, hm1, inv_one, mul_one]
          have hiff : u * (m : G)⁻¹ ∈ π ⁻¹' L₂ ↔ u ∈ π ⁻¹' L₂ := by
            rw [Set.mem_preimage, Set.mem_preimage, hmk]
          by_cases hm : u ∈ π ⁻¹' L₂
          · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
          · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
        have hzn : z * MonoidAlgebra.of ℂ G (n : G)⁻¹ = z := by
          change setSum ℂ (π ⁻¹' L₁) * setSum ℂ (π ⁻¹' L₂) *
            MonoidAlgebra.of ℂ G ((n⁻¹ : N) : G) = z
          rw [mul_assoc, hmul_m n⁻¹]
        simpa [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply, inv_inv] using
          congrArg (fun w : MonoidAlgebra ℂ G ↦ w.coeff g) hzn
      have hΦz : MonoidAlgebra.mapDomainAlgHom ℂ ℂ π z =
          ((Nat.card N : ℂ) * (Nat.card N : ℂ)) • (setSum ℂ L₁ * setSum ℂ L₂) := by
        change MonoidAlgebra.mapDomainAlgHom ℂ ℂ π (setSum ℂ (π ⁻¹' L₁) * setSum ℂ (π ⁻¹' L₂)) = _
        rw [map_mul, mapDomainAlgHom_mk'_setSum_preimage N L₁,
          mapDomainAlgHom_mk'_setSum_preimage N L₂, smul_mul_smul_comm]
      have hΦz_span : MonoidAlgebra.mapDomainAlgHom ℂ ℂ π z ∈
          Submodule.span ℂ (setSum ℂ '' 𝒦_Q) := by
        rw [mem_span_setSum_iff hP]
        rintro _ ⟨K, hK, rfl⟩ _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩
        rw [coeff_mapDomainAlgHom_mk', coeff_mapDomainAlgHom_mk']
        simp_rw [hz_right]
        rw [(mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hz_span K hK k₁ hk₁ k₂ hk₂]
      rw [hΦz] at hΦz_span
      have hsmul := Submodule.smul_mem _ ((Nat.card N : ℂ) * (Nat.card N : ℂ))⁻¹ hΦz_span
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hNne hNne), one_smul] at hsmul
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨L₁, hL₁, rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | mem _ hv => obtain ⟨L₂, hL₂, rfl⟩ := hv; exact hmul_gen L₁ hL₁ L₂ hL₂
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
      | smul c _ _ hy₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy₁
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hx₁ hx₂ => rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
    | smul c _ _ hx₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx₁

/-- **Deflation of a supercharacter theory** `𝒯` of `G` across a `𝒯`-supernormal subgroup
`N ◁ G`. -/
noncomputable def deflate (𝒯 : SupercharacterTheory G) (N : Subgroup G) [N.Normal]
    (hN : 𝒯.IsSupernormal N) : SupercharacterTheory (G ⧸ N) :=
  (exists_deflate_supercharacterTheory 𝒯 N hN).choose

/-- The superclasses of `𝒯.deflate N hN` are `{QuotientGroup.mk' N '' K | K ∈ 𝒯.superclasses}`. -/
@[simp, grind =]
theorem deflate_superclasses (𝒯 : SupercharacterTheory G) (N : Subgroup G) [N.Normal]
    (hN : 𝒯.IsSupernormal N) :
    (𝒯.deflate N hN).superclasses =
      (fun K ↦ (QuotientGroup.mk' N) '' K) '' 𝒯.superclasses :=
  (exists_deflate_supercharacterTheory 𝒯 N hN).choose_spec

/-- Decomposition of `(𝒯.deflate N hN).superclasses` into `{1}` together with the images of the
superclasses of `𝒯` not contained in `N`. -/
theorem deflate_superclasses_eq_insert (𝒯 : SupercharacterTheory G) (N : Subgroup G) [N.Normal]
    (hN : 𝒯.IsSupernormal N) :
    (𝒯.deflate N hN).superclasses =
      insert ({1} : Set (G ⧸ N))
        ((fun K ↦ (QuotientGroup.mk' N) '' K) '' {K ∈ 𝒯.superclasses | ¬ K ⊆ (N : Set G)}) := by
  rw [deflate_superclasses]
  ext L; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, hK, rfl⟩
    by_cases hKN : K ⊆ (N : Set G)
    · left
      obtain ⟨g₀, hg₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
      ext q; simp only [Set.mem_image, Set.mem_singleton_iff, QuotientGroup.mk'_apply]
      exact ⟨fun ⟨g, hg, hq⟩ ↦ hq ▸ (QuotientGroup.eq_one_iff g).mpr (hKN hg),
        fun hq ↦ ⟨g₀, hg₀, hq.symm ▸ (QuotientGroup.eq_one_iff g₀).mpr (hKN hg₀)⟩⟩
    · exact Or.inr ⟨K, ⟨hK, hKN⟩, rfl⟩
  · rintro (rfl | ⟨K, ⟨hK, _⟩, rfl⟩)
    · exact ⟨{1}, 𝒯.singleton_one_mem_superclasses, by rw [Set.image_singleton, map_one]⟩
    · exact ⟨K, hK, rfl⟩

end SupercharacterTheory

end SupernormalAndRestrictDeflate

end PaperLib.RepresentationTheory.Rep.Supercharacter
