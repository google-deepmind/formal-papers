module

public import PaperLib.SetTheory.Descriptive.EOne

import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence

/-!
# Borel Saturations and Complete Sections of Hyperfinite Borel Equivalence Relations

This module establishes the Borel-saturation, complete-section, and countable-saturation gluing
permanence theorems for `Setoid.IsHyperfiniteBorel` on standard Borel spaces (Jackson, Kechris, and
Louveau, *Countable Borel equivalence relations*, Proposition 1.3(iv)), together with concrete
witnesses and hypothesis-sharpness counterexamples on `ℤ` and Cantor space `ℕ → Bool`:

1. **Subset monotonicity (`Setoid.IsHyperfiniteBorel.of_subset`)**: restricting a hyperfinite Borel
   subtype equivalence relation `E.comap (Subtype.val : B → X)` along any subset inclusion `A ⊆ B`
   preserves `Setoid.IsHyperfiniteBorel`.
2. **Borel saturation and complete-section permanence
   (`Setoid.IsHyperfiniteBorel.of_measurableSet_saturation`,
   `Setoid.IsHyperfiniteBorel.of_complete_section`,
   `Setoid.IsCountableBorel.isHyperfiniteBorel_iff_of_isCompleteSection`)**: if `E` is a countable
   Borel equivalence relation on a standard Borel space `X`, `A : Set X` is measurable, and `E`
   restricted to `A` is hyperfinite Borel, then the `E`-saturation `{x : X | ∃ a ∈ A, E x a}` is
   measurable and `E` restricted to it is hyperfinite Borel. Consequently, `E` is hyperfinite Borel
   on `X` if and only if `E` is hyperfinite Borel on a measurable complete section.
3. **Countable Borel saturation and complement gluing
   (`Setoid.IsHyperfiniteBorel.of_countable_saturation_and_compl`,
   `Setoid.IsHyperfiniteBorel.of_countable_saturation_cover`)**: if `Z : ℕ → Set X` is a countable
   family of measurable subsets on each of which `E` is hyperfinite Borel, and `E` is also
   hyperfinite Borel on the complement of the union of their `E`-saturations, then `E` is
   hyperfinite Borel on `X`.
4. **Domain-authentic witnesses and sharpness (`Descriptive`)**: singleton complete-section proof of
   `(⊤ : Setoid ℤ).IsHyperfiniteBorel`, countable-set equality saturation and singleton `eZero`
   saturation on Cantor space `ℕ → Bool`, and sharpness showing that dropping `E.IsCountableBorel`
   fails for `(⊤ : Setoid (ℕ → Bool))` over a singleton complete section.

## Main declarations

- `Setoid.IsHyperfiniteBorel.of_subset`: subset inclusion monotonicity for subtype hyperfiniteness.
- `Setoid.IsHyperfiniteBorel.of_measurableSet_saturation`: measurability and hyperfiniteness of the
  `E`-saturation `{x : X | ∃ a ∈ A, E x a}` of a measurable hyperfinite subset `A`.
- `Setoid.IsHyperfiniteBorel.of_complete_section`,
  `Setoid.IsCountableBorel.isHyperfiniteBorel_iff_of_isCompleteSection`: complete-section permanence
  and equivalence for hyperfinite countable Borel equivalence relations.
- `Setoid.IsHyperfiniteBorel.of_countable_saturation_and_compl`,
  `Setoid.IsHyperfiniteBorel.of_countable_saturation_cover`: countable Borel saturation and
  complement gluing for hyperfinite countable Borel equivalence relations.
- `Descriptive.isHyperfiniteBorel_top_int_of_singleton`,
  `Descriptive.isHyperfiniteBorel_bot_saturation_countable_cantor`,
  `Descriptive.isHyperfiniteBorel_eZero_saturation_singleton`,
  `Descriptive.complete_section_top_cantor_not_isHyperfiniteBorel`: concrete `0`-axiom positive and
  sharpness witnesses on `ℤ` and `ℕ → Bool`.

## References

* Ruijun Wang, *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*,
  arXiv:2609.17177 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Descriptive Function MeasureTheory Set

namespace Setoid

section CompleteSectionPermanence

private def saturationStageSetoid {A S : Type*} (H : ℕ → Setoid A) (π : S → A) (idx : S → ℕ)
    (n : ℕ) : Setoid S where
  r x y := x = y ∨ (idx x ≤ n ∧ idx y ≤ n ∧ H n (π x) (π y))
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy, hxy⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx, (H n).symm hxy⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy, hxy⟩) h₂
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hz, hyz⟩
          · exact Or.inr ⟨hx, hy, hxy⟩
          · exact Or.inr ⟨hx, hz, (H n).trans hxy hyz⟩ }

@[simp]
private lemma saturationStageSetoid_rel {A S : Type*} {H : ℕ → Setoid A} {π : S → A}
    {idx : S → ℕ} {n : ℕ} {x y : S} :
    saturationStageSetoid H π idx n x y ↔
      x = y ∨ (idx x ≤ n ∧ idx y ≤ n ∧ H n (π x) (π y)) :=
  Iff.rfl

/-- Monotonicity of subtype hyperfiniteness under subset inclusion: if `A ⊆ B` are subsets of a
measurable space `X` and `E` restricted to `B` is hyperfinite Borel, then `E` restricted to `A` is
hyperfinite Borel. -/
theorem IsHyperfiniteBorel.of_subset.{u} {X : Type u} [MeasurableSpace X] {E : Setoid X}
    {A B : Set X} (hAB : A ⊆ B)
    (hEB : (E.comap (Subtype.val : B → X)).IsHyperfiniteBorel) :
    (E.comap (Subtype.val : A → X)).IsHyperfiniteBorel :=
  IsHyperfiniteBorel.of_injective_borelReduction
    (f := fun x : A ↦ (⟨x.val, hAB x.property⟩ : B))
    (measurable_subtypeVal.subtype_mk)
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → X) h))
    (fun _ _ ↦ Iff.rfl)
    hEB

/-- **Borel saturation / complete-section permanence of hyperfiniteness**: if `E` is a countable
Borel equivalence relation on a standard Borel space `X`, `A : Set X` is measurable, and the
restriction `E.comap (Subtype.val : A → X)` is hyperfinite Borel, then the `E`-saturation
`{x : X | ∃ a ∈ A, E x a}` is measurable and `E` restricted to `{x : X | ∃ a ∈ A, E x a}` is
hyperfinite Borel. -/
theorem IsHyperfiniteBorel.of_measurableSet_saturation.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel)
    {A : Set X} (hA : MeasurableSet A)
    (hEA : (E.comap (Subtype.val : A → X)).IsHyperfiniteBorel) :
    MeasurableSet {x : X | ∃ a ∈ A, E x a} ∧
      (E.comap (Subtype.val : {x : X | ∃ a ∈ A, E x a} → X)).IsHyperfiniteBorel := by
  obtain ⟨g, _, hg_meas, hgen⟩ := hE.exists_measurable_generators_id
  let S : Set X := {x : X | ∃ a ∈ A, E x a}
  have hS_eq : S = ⋃ n : ℕ, g n ⁻¹' A := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨a, haA, hxa⟩
      obtain ⟨n, rfl⟩ := (hgen x a).mp hxa
      exact ⟨n, haA⟩
    · rintro ⟨n, hgn⟩
      exact ⟨g n x, hgn, (hgen x (g n x)).mpr ⟨n, rfl⟩⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion fun n ↦ hg_meas n hA
  refine ⟨hS_meas, ?_⟩
  have hex_hit : ∀ x : S, ∃ n : ℕ, g n x.val ∈ A := fun x ↦ by
    obtain ⟨a, haA, hxa⟩ := x.property
    obtain ⟨n, rfl⟩ := (hgen x.val a).mp hxa
    exact ⟨n, haA⟩
  let m₀ : S → ℕ := fun x ↦ @Nat.find _ (Classical.decPred _) (hex_hit x)
  have hm₀_mem : ∀ x : S, g (m₀ x) x.val ∈ A := fun x ↦
    @Nat.find_spec _ (Classical.decPred _) (hex_hit x)
  have hm₀_meas : Measurable m₀ := by
    classical
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : m₀ ⁻¹' {k} =
        {x : S | g k x.val ∈ A} \ ⋃ j < k, {x : S | g j x.val ∈ A} := by
      ext x
      simp [m₀, Nat.find_eq_iff]
    rw [hpre]
    refine (((hg_meas k).comp measurable_subtypeVal) hA).diff ?_
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      ((hg_meas j).comp measurable_subtypeVal) hA
  let π : S → A := fun x ↦ ⟨g (m₀ x) x.val, hm₀_mem x⟩
  have hπ_meas : Measurable π := by
    refine Measurable.subtype_mk ?_
    intro B hB
    have hpre : (fun x : S ↦ g (m₀ x) x.val) ⁻¹' B =
        ⋃ k : ℕ, (m₀ ⁻¹' {k}) ∩ ((fun x : S ↦ g k x.val) ⁻¹' B) := by
      ext x
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hm₀_meas (measurableSet_singleton k)).inter
        (((hg_meas k).comp measurable_subtypeVal) hB)
  have hπ_rel : ∀ x : S, E x.val (π x).val := fun x ↦
    (hgen x.val (g (m₀ x) x.val)).mpr ⟨m₀ x, rfl⟩
  let idx : S → ℕ := fun x ↦ borelPairIndex g (π x).val x.val
  have hidx_meas : Measurable idx :=
    (measurable_borelPairIndex hg_meas).comp
      ((measurable_subtypeVal.comp hπ_meas).prodMk measurable_subtypeVal)
  have hidx_spec : ∀ x : S, g (idx x) (π x).val = x.val := fun x ↦
    apply_borelPairIndex_eq ((hgen (π x).val x.val).mp (E.symm (hπ_rel x)))
  let code : S → A × ℕ := fun y ↦ (π y, idx y)
  have hcode_inj : Injective code := by
    intro y₁ y₂ heq
    have hπ_eq : (π y₁).val = (π y₂).val := congrArg (fun p : A × ℕ ↦ p.1.val) heq
    have hidx_eq : idx y₁ = idx y₂ := congrArg Prod.snd heq
    apply Subtype.ext
    calc
      y₁.val = g (idx y₁) (π y₁).val := (hidx_spec y₁).symm
      _ = g (idx y₂) (π y₂).val := by rw [hidx_eq, hπ_eq]
      _ = y₂.val := hidx_spec y₂
  obtain ⟨H, hH⟩ := hEA.exists_hasFiniteBorelExhaustion
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel
    (F := saturationStageSetoid H π idx) ?_ ?_ ?_
  · intro n
    rw [isFiniteBorel_iff, isBorel_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · have hdiag : MeasurableSet {p : S × S | p.1 = p.2} := by
        have heq_d : {p : S × S | p.1 = p.2} = {p : S × S | p.1.val = p.2.val} := by
          ext ⟨u, v⟩
          simp [Subtype.ext_iff]
        rw [heq_d]
        exact Measurable.measurableSet_eq_of_standardBorel
          (measurable_subtypeVal.comp measurable_fst)
          (measurable_subtypeVal.comp measurable_snd)
      have hgraph : {p : S × S | saturationStageSetoid H π idx n p.1 p.2} =
          {p : S × S | p.1 = p.2} ∪
            ({p : S × S | idx p.1 ≤ n} ∩
              ({p : S × S | idx p.2 ≤ n} ∩ {p : S × S | H n (π p.1) (π p.2)})) := by
        ext ⟨u, v⟩
        simp
      rw [hgraph]
      refine hdiag.union ?_
      refine ((hidx_meas.comp measurable_fst) measurableSet_Iic).inter ?_
      refine ((hidx_meas.comp measurable_snd) measurableSet_Iic).inter ?_
      exact ((hH.isFiniteBorel n).isBorel.measurableSet_setOf).preimage
        ((hπ_meas.comp measurable_fst).prodMk (hπ_meas.comp measurable_snd))
    · by_cases hx : idx x ≤ n
      · have hfin_prod : ({a : A | H n (π x) a} ×ˢ Iic n).Finite :=
          ((hH.isFiniteBorel n).finite_equivClass (π x)).prod (finite_Iic n)
        refine (hfin_prod.preimage hcode_inj.injOn).subset ?_
        intro y hy
        rcases saturationStageSetoid_rel.mp hy with rfl | ⟨_, hy_le, hHxy⟩
        · exact ⟨(H n).refl (π x), hx⟩
        · exact ⟨hHxy, hy_le⟩
      · refine (finite_singleton x).subset ?_
        intro y hy
        rcases saturationStageSetoid_rel.mp hy with rfl | ⟨hx_le, _, _⟩
        · exact mem_singleton x
        · exact False.elim (hx hx_le)
  · intro n x y hxy
    rcases saturationStageSetoid_rel.mp hxy with rfl | ⟨hx, hy, hHxy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx.trans (Nat.le_succ n), hy.trans (Nat.le_succ n),
        hH.mono (Nat.le_succ n) hHxy⟩
  · intro x y
    constructor
    · intro hxy
      have hπ_xy : (E.comap (Subtype.val : A → X)) (π x) (π y) :=
        E.trans (E.symm (hπ_rel x)) (E.trans hxy (hπ_rel y))
      obtain ⟨n₀, hn₀⟩ := (hH.rel_iff (π x) (π y)).mp hπ_xy
      let N : ℕ := max n₀ (max (idx x) (idx y))
      refine ⟨N, Or.inr ⟨?_, ?_, hH.mono (le_max_left _ _) hn₀⟩⟩
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · rintro ⟨n, hxy⟩
      rcases saturationStageSetoid_rel.mp hxy with rfl | ⟨_, _, hHxy⟩
      · exact E.refl x.val
      · have hπ_xy : E (π x).val (π y).val := (hH.rel_iff (π x) (π y)).mpr ⟨n, hHxy⟩
        exact E.trans (hπ_rel x) (E.trans hπ_xy (E.symm (hπ_rel y)))

/-- **Complete-section permanence of hyperfiniteness (JKL Proposition 1.3(iv))**: if `E` is a
countable Borel equivalence relation on a standard Borel space `X`, `A : Set X` is measurable, every
`x : X` is `E`-equivalent to some element of `A`, and `E` restricted to `A` is hyperfinite Borel,
then `E` is hyperfinite Borel on `X`. -/
theorem IsHyperfiniteBorel.of_complete_section.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel)
    {A : Set X} (hA : MeasurableSet A)
    (hsec : ∀ x : X, ∃ a ∈ A, E x a)
    (hEA : (E.comap (Subtype.val : A → X)).IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel :=
  IsHyperfiniteBorel.of_injective_borelReduction
    (f := fun x : X ↦ (⟨x, hsec x⟩ : {x : X | ∃ a ∈ A, E x a}))
    (measurable_id.subtype_mk)
    (fun _ _ h ↦ congrArg Subtype.val h)
    (fun _ _ ↦ Iff.rfl)
    (IsHyperfiniteBorel.of_measurableSet_saturation hE hA hEA).2

/-- Equivalence form of complete-section permanence using `Setoid.IsCompleteSection`: for a
countable Borel equivalence relation `E` on a standard Borel space `X` and a measurable complete
section `A : Set X`, `E` is hyperfinite Borel on `X` if and only if `E` restricted to `A` is
hyperfinite Borel. -/
theorem IsCountableBorel.isHyperfiniteBorel_iff_of_isCompleteSection.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel)
    {A : Set X} (hA : MeasurableSet A) (hsec : E.IsCompleteSection A) :
    E.IsHyperfiniteBorel ↔ (E.comap (Subtype.val : A → X)).IsHyperfiniteBorel :=
  ⟨fun h ↦ h.subtype A,
    IsHyperfiniteBorel.of_complete_section hE hA (isCompleteSection_iff_exists.mp hsec)⟩

/-- **Countable Borel saturation and complement gluing**: if `E` is a countable Borel equivalence
relation on a standard Borel space `X`, `Z : ℕ → Set X` is a sequence of measurable sets on each
of which `E` is hyperfinite Borel, and `E` is also hyperfinite Borel on the complement of the
union of the `E`-saturations of the `Z k`, then `E` is hyperfinite Borel on `X`. -/
theorem IsHyperfiniteBorel.of_countable_saturation_and_compl.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel)
    {Z : ℕ → Set X} (hZ_meas : ∀ k : ℕ, MeasurableSet (Z k))
    (hZ_hyp : ∀ k : ℕ, (E.comap (Subtype.val : Z k → X)).IsHyperfiniteBorel)
    (h_compl_hyp : (E.comap (Subtype.val :
      ({x : X | ∃ k : ℕ, ∃ z ∈ Z k, E x z}ᶜ : Set X) → X)).IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel := by
  let S : ℕ → Set X := fun k ↦ {x : X | ∃ z ∈ Z k, E x z}
  have hS_sat : ∀ k : ℕ,
      MeasurableSet (S k) ∧ (E.comap (Subtype.val : S k → X)).IsHyperfiniteBorel :=
    fun k ↦ IsHyperfiniteBorel.of_measurableSet_saturation hE (hZ_meas k) (hZ_hyp k)
  have hS_inv : ∀ (k : ℕ) ⦃x y : X⦄, x ∈ S k → E x y → y ∈ S k := by
    rintro k x y ⟨z, hz, hxz⟩ hxy
    exact ⟨z, hz, E.trans (E.symm hxy) hxz⟩
  let U : Set X := {x : X | ∃ k : ℕ, ∃ z ∈ Z k, E x z}
  have hU_eq : U = ⋃ k : ℕ, S k := by
    ext x
    simp [U, S]
  have hU_meas : MeasurableSet U := by
    rw [hU_eq]
    exact MeasurableSet.iUnion fun k ↦ (hS_sat k).1
  let P : Option ℕ → Set X := fun i ↦
    match i with
    | none => Uᶜ
    | some k => {x : X | x ∈ S k ∧ ∀ j < k, x ∉ S j}
  have hP_meas : ∀ i : Option ℕ, MeasurableSet (P i) := by
    rintro (_ | k)
    · exact hU_meas.compl
    · have heq : P (some k) = S k \ ⋃ j < k, S j := by
        ext x
        simp [P]
      rw [heq]
      refine (hS_sat k).1.diff ?_
      exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hS_sat j).1
  have hP_disj : Pairwise (Disjoint on P) := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    cases i₁ with
    | none =>
      cases i₂ with
      | none => exact hne rfl
      | some k₂ =>
        rcases hx₂.1 with ⟨z, hz, hxz⟩
        exact hx₁ ⟨k₂, z, hz, hxz⟩
    | some k₁ =>
      cases i₂ with
      | none =>
        rcases hx₁.1 with ⟨z, hz, hxz⟩
        exact hx₂ ⟨k₁, z, hz, hxz⟩
      | some k₂ =>
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact hx₂.2 k₁ hlt hx₁.1
        · exact hne rfl
        · exact hx₁.2 k₂ hgt hx₂.1
  have hP_cov : ∀ x : X, ∃ i : Option ℕ, x ∈ P i := fun x ↦ by
    by_cases hx : ∃ k : ℕ, x ∈ S k
    · let k₀ : ℕ := @Nat.find _ (Classical.decPred _) hx
      refine ⟨some k₀, @Nat.find_spec _ (Classical.decPred _) hx, fun j hj ↦ ?_⟩
      exact @Nat.find_min _ (Classical.decPred _) hx j hj
    · refine ⟨none, fun ⟨k, z, hz, hxz⟩ ↦ hx ⟨k, z, hz, hxz⟩⟩
  have hP_inv : ∀ (i : Option ℕ) ⦃x y : X⦄, x ∈ P i → E x y → y ∈ P i := by
    rintro (_ | k) x y hx hxy
    · rintro ⟨m, z, hz, hyz⟩
      exact hx ⟨m, z, hz, E.trans hxy hyz⟩
    · refine ⟨hS_inv k hx.1 hxy, fun j hj hyj ↦ ?_⟩
      exact hx.2 j hj (hS_inv j hyj (E.symm hxy))
  refine IsHyperfiniteBorel.of_countable_disjoint_cover hP_meas hP_disj hP_cov hP_inv ?_
  rintro (_ | k)
  · exact h_compl_hyp
  · exact (hS_sat k).2.of_subset fun _ hx ↦ hx.1

/-- **Countable Borel saturation cover permanence**: if `E` is a countable Borel equivalence
relation on a standard Borel space `X` and `Z : ℕ → Set X` is a sequence of measurable sets on each
of which `E` is hyperfinite Borel and whose `E`-saturations cover `X`, then `E` is hyperfinite Borel
on `X`. -/
theorem IsHyperfiniteBorel.of_countable_saturation_cover.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel)
    {Z : ℕ → Set X} (hZ_meas : ∀ k : ℕ, MeasurableSet (Z k))
    (hZ_cov : ∀ x : X, ∃ k : ℕ, ∃ z ∈ Z k, E x z)
    (hZ_hyp : ∀ k : ℕ, (E.comap (Subtype.val : Z k → X)).IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel := by
  refine IsHyperfiniteBorel.of_countable_saturation_and_compl hE hZ_meas hZ_hyp ?_
  let C : Set X := ({x : X | ∃ k : ℕ, ∃ z ∈ Z k, E x z}ᶜ : Set X)
  have hC_empty : IsEmpty C := ⟨fun ⟨x, hx⟩ ↦ hx (hZ_cov x)⟩
  have hC_fin : (E.comap (Subtype.val : C → X)).IsFiniteBorel :=
    ⟨hE.isBorel.subtype C, fun x ↦ isEmptyElim x⟩
  exact hC_fin.isHyperfiniteBorel

end CompleteSectionPermanence

end Setoid

namespace Descriptive

section Witnesses

/-- Positive `[Nontrivial]` witness on `ℤ`: `{0}` is a measurable complete section of
`(⊤ : Setoid ℤ)` on which `(⊤ : Setoid ℤ)` is finite Borel, so
`Setoid.IsHyperfiniteBorel.of_complete_section` directly yields `(⊤ : Setoid ℤ).IsHyperfiniteBorel`.
-/
theorem isHyperfiniteBorel_top_int_of_singleton :
    ((⊤ : Setoid ℤ).comap (Subtype.val : ({0} : Set ℤ) → ℤ)).IsHyperfiniteBorel ∧
      (⊤ : Setoid ℤ).IsHyperfiniteBorel := by
  have htop_cnt : (⊤ : Setoid ℤ).IsCountableBorel :=
    ⟨Setoid.isBorel_top, fun _ ↦ to_countable _⟩
  have h0_fin : ((⊤ : Setoid ℤ).comap (Subtype.val : ({0} : Set ℤ) → ℤ)).IsFiniteBorel :=
    ⟨Setoid.isBorel_top.subtype ({0} : Set ℤ), fun _ ↦ Set.toFinite _⟩
  have h0_hyp : ((⊤ : Setoid ℤ).comap (Subtype.val : ({0} : Set ℤ) → ℤ)).IsHyperfiniteBorel :=
    h0_fin.isHyperfiniteBorel
  refine ⟨h0_hyp, ?_⟩
  exact Setoid.IsHyperfiniteBorel.of_complete_section htop_cnt
    (measurableSet_singleton (0 : ℤ))
    (fun _ ↦ ⟨0, mem_singleton 0, trivial⟩)
    h0_hyp

/-- Positive witness on Cantor space `ℕ → Bool`: for any countable subset `C : Set (ℕ → Bool)`, the
equality saturation `{x : ℕ → Bool | ∃ a ∈ C, (⊥ : Setoid (ℕ → Bool)) x a}` is measurable and
`(⊥ : Setoid (ℕ → Bool))` restricted to it is hyperfinite Borel via
`Setoid.IsHyperfiniteBorel.of_measurableSet_saturation`. -/
theorem isHyperfiniteBorel_bot_saturation_countable_cantor
    {C : Set (ℕ → Bool)} (hC : C.Countable) :
    MeasurableSet {x : ℕ → Bool | ∃ a ∈ C, (⊥ : Setoid (ℕ → Bool)) x a} ∧
      ((⊥ : Setoid (ℕ → Bool)).comap
        (Subtype.val : {x : ℕ → Bool | ∃ a ∈ C, (⊥ : Setoid (ℕ → Bool)) x a} →
          (ℕ → Bool))).IsHyperfiniteBorel :=
  Setoid.IsHyperfiniteBorel.of_measurableSet_saturation
    Setoid.isFiniteBorel_bot.isCountableBorel
    hC.measurableSet
    (Setoid.isFiniteBorel_bot.subtype C).isHyperfiniteBorel

/-- Positive witness on Cantor space `ℕ → Bool`: the `TauCeti.eZero`-saturation of the singleton
`{fun _ : ℕ ↦ false}` (consisting of all finitely supported sequences in `ℕ → Bool`) is measurable
and `TauCeti.eZero` restricted to it is hyperfinite Borel, deduced directly from the `1`-point
restriction via `Setoid.IsHyperfiniteBorel.of_measurableSet_saturation`. -/
theorem isHyperfiniteBorel_eZero_saturation_singleton :
    MeasurableSet
        {x : ℕ → Bool | ∃ a ∈ ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)), TauCeti.eZero x a} ∧
      (TauCeti.eZero.comap
        (Subtype.val :
          {x : ℕ → Bool | ∃ a ∈ ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)), TauCeti.eZero x a} →
            (ℕ → Bool))).IsHyperfiniteBorel := by
  let z₀ : ℕ → Bool := fun _ ↦ false
  have hz₀_fin :
      (TauCeti.eZero.comap
        (Subtype.val : ({z₀} : Set (ℕ → Bool)) → (ℕ → Bool))).IsFiniteBorel :=
    ⟨Setoid.isBorel_eZero.subtype ({z₀} : Set (ℕ → Bool)), fun _ ↦ Set.toFinite _⟩
  exact Setoid.IsHyperfiniteBorel.of_measurableSet_saturation
    TauCeti.instIsCountableBorelEZero
    (measurableSet_singleton z₀)
    hz₀_fin.isHyperfiniteBorel

/-- Sharpness witness on Cantor space `ℕ → Bool` showing that `hE : E.IsCountableBorel` in
`Setoid.IsHyperfiniteBorel.of_measurableSet_saturation` and
`Setoid.IsHyperfiniteBorel.of_complete_section` cannot be weakened to `E.IsBorel`: the singleton
`{fun _ : ℕ ↦ false}` is measurable, is a complete section for `(⊤ : Setoid (ℕ → Bool))`, and the
restriction of `⊤` to `{fun _ : ℕ ↦ false}` is hyperfinite Borel, yet `(⊤ : Setoid (ℕ → Bool))` is
not hyperfinite Borel. -/
theorem complete_section_top_cantor_not_isHyperfiniteBorel :
    MeasurableSet ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) ∧
      (⊤ : Setoid (ℕ → Bool)).IsCompleteSection ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) ∧
      ((⊤ : Setoid (ℕ → Bool)).comap
        (Subtype.val : ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) → (ℕ → Bool))).IsHyperfiniteBorel ∧
      ¬ (⊤ : Setoid (ℕ → Bool)).IsHyperfiniteBorel := by
  let z₀ : ℕ → Bool := fun _ ↦ false
  have hz₀_fin :
      ((⊤ : Setoid (ℕ → Bool)).comap
        (Subtype.val : ({z₀} : Set (ℕ → Bool)) → (ℕ → Bool))).IsFiniteBorel :=
    ⟨Setoid.isBorel_top.subtype ({z₀} : Set (ℕ → Bool)), fun _ ↦ Set.toFinite _⟩
  refine ⟨measurableSet_singleton z₀, ?_, hz₀_fin.isHyperfiniteBorel,
    not_isHyperfiniteBorel_top_cantor⟩
  exact Setoid.isCompleteSection_iff_exists.mpr fun _ ↦ ⟨z₀, mem_singleton z₀, trivial⟩

end Witnesses

end Descriptive
