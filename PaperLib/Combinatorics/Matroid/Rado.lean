module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Data.Finset.Union

import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Intersection
import PaperLib.Combinatorics.Matroid.RotaBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Rado's Matroid Transversal Theorem and Avoidance Dual

This module proves Rado's matroid transversal theorem in full generality (without finiteness,
finite-rank, or ground-inclusion assumptions) via Edmonds' matroid intersection theorem, and
derives its finite-rank `Matroid.rk` and `Finset` specializations, its dual co-nullity avoidance
form, and Hall's marriage theorem on the free matroid.

## Main declarations

- `Matroid.exists_inj_indep_iff_eRk`, `Matroid.exists_inj_indep_iff_eRk'`: full-generality
  `ℕ∞`-rank formulations of Rado's matroid transversal theorem for arbitrary matroids.
- `Matroid.exists_inj_indep_iff_rk`, `Matroid.exists_inj_indep_iff_rk'`: `[M.RankFinite]`-guarded
  natural-number rank versions of Rado's theorem.
- `Matroid.exists_injective_indep_range_iff`,
  `Matroid.exists_injective_indep_range_of_all_card_le_rk`: Rado's theorem for finite families of
  finsets under `M.IsRkFinite`.
- `Matroid.exists_injective_indep_range_notMem_iff`: Rado's avoidance theorem on a finite ground
  set in terms of the dual matroid's nullity (`M✶.nullity`).
- `Matroid.exists_injective_mem_iff_of_rado`,
  `Matroid.exists_injective_notMem_iff`: recovery of Hall's marriage theorem and its complement
  avoidance form from Rado's theorem on the free matroid.

## References

* Mark Saaltink, *A theory of $q$-transversals*, arXiv:2503.12201 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Set Function

namespace Matroid

/-! ### 1. Rado's Matroid Transversal Theorem -/

section Rado

/-- **Rado's Matroid Transversal Theorem (`eRk` form, arbitrary matroids)**: for any matroid
`M : Matroid α`, finite index subset `S : Finset ι`, and family `E : ι → Set α` (with no
finiteness, finite-rank, or `E i ⊆ M.E` assumption), `E` admits an injective `M`-independent
transversal on `S` if and only if `(I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)` for every `I ⊆ S`. -/
theorem exists_inj_indep_iff_eRk {α ι : Type*} (M : Matroid α) (S : Finset ι)
    (E : ι → Set α) :
    (∃ f : S → α, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
      M.Indep (Set.range f)) ↔
      ∀ I ⊆ S, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) := by
  classical
  constructor
  · rintro ⟨f, hf_inj, hf_mem, hf_ind⟩ I hIS
    let J : Set α := f '' {i : S | i.val ∈ I}
    have hJ_sub_rng : J ⊆ Set.range f := image_subset_range _ _
    have hJ_ind : M.Indep J := hf_ind.subset hJ_sub_rng
    have hJ_sub_U : J ⊆ ⋃ i ∈ I, E i := by
      rintro _ ⟨i, hiI, rfl⟩
      exact mem_biUnion hiI (hf_mem i)
    have hJ_card : J.encard = (I.card : ℕ∞) := by
      rw [hf_inj.injOn.encard_image]
      have himg : Subtype.val '' ({i : S | i.val ∈ I} : Set S) = (I : Set ι) := by
        ext j
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
          Finset.mem_coe]
        exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨hIS hj, hj⟩⟩
      rw [← Subtype.val_injective.injOn.encard_image, himg, encard_coe_eq_coe_finsetCard]
    rw [← hJ_card, ← hJ_ind.eRk_eq_encard]
    exact M.eRk_mono hJ_sub_U
  · intro hRado
    have hexJ : ∀ I : S.powerset,
        ∃ J : Set α, J ⊆ (⋃ i ∈ I.val, E i) ∧ M.Indep J ∧ J.encard = I.val.card := fun I ↦
      le_eRk_iff.mp (hRado I.val (Finset.mem_powerset.mp I.property))
    choose J hJ_sub hJ_ind hJ_card using hexJ
    have hJ_fin : ∀ I : S.powerset, (J I).Finite :=
      fun I ↦ finite_of_encard_eq_coe (hJ_card I)
    have hJ_ncard : ∀ I : S.powerset, (J I).ncard = I.val.card := fun I ↦ by
      rw [← Nat.cast_inj (R := ℕ∞), (hJ_fin I).cast_ncard_eq, hJ_card I]
    let F : S → Set α := fun i ↦
      ⋃ (I : S.powerset) (_ : i.val ∈ I.val), J I ∩ E i.val
    have hF_fin : ∀ i : S, (F i).Finite := fun i ↦
      finite_iUnion fun I ↦ finite_iUnion fun _ ↦ (hJ_fin I).inter_of_left _
    have hF_sub : ∀ i : S, F i ⊆ E i.val := fun i x hx ↦ by
      simp only [F, mem_iUnion] at hx
      obtain ⟨_, _, _, hxE⟩ := hx
      exact hxE
    let D : Set (α × S) := colouredUniv F
    have hD_fin : D.Finite := finite_colouredUniv hF_fin
    let M₁ : Matroid (α × S) := M.comapOn D Prod.fst
    have hM₁_fin : M₁.Finite := ⟨hD_fin⟩
    let M₂ : Matroid (α × S) :=
      partitionMatroid D (colouredSlice F) (fun _ ↦ 1) (pairwise_disjoint_colouredSlice F)
    have hM₂_fin : M₂.Finite := ⟨hD_fin⟩
    have hcov : D ⊆ ⋃ i : S, colouredSlice F i := by
      rw [iUnion_colouredSlice]
    have hinter : ∀ X ⊆ M₁.E, S.card ≤ M₁.rk X + M₂.rk (M₁.E \ X) := by
      intro X hXD
      rw [comapOn_ground_eq] at hXD
      let IS : Finset S := Finset.univ.filter fun i : S ↦ ∀ x ∈ F i, (x, i) ∈ X
      let I : Finset ι := IS.image Subtype.val
      have hIS_card : I.card = IS.card :=
        Finset.card_image_of_injective IS Subtype.val_injective
      have hI_mem : I ∈ S.powerset := Finset.mem_powerset.mpr fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact i.property
      let Ip : S.powerset := ⟨I, hI_mem⟩
      have hJ_col : ∀ x : J Ip, ∃ i ∈ IS, x.val ∈ E i.val := fun x ↦ by
        have hmem := hJ_sub Ip x.property
        simp only [mem_iUnion, exists_prop] at hmem
        obtain ⟨j, hjI, hxj⟩ := hmem
        obtain ⟨i, hiIS, rfl⟩ := Finset.mem_image.mp hjI
        exact ⟨i, hiIS, hxj⟩
      choose g hgIS hgE using hJ_col
      let K : Set (α × S) := Set.range fun x : J Ip ↦ (x.val, g x)
      have hK_X : K ⊆ X := by
        rintro _ ⟨x, rfl⟩
        refine (Finset.mem_filter.mp (hgIS x)).2 x.val ?_
        simp only [F, mem_iUnion]
        exact ⟨Ip, Finset.mem_image_of_mem _ (hgIS x), x.property, hgE x⟩
      have hK_fst : Prod.fst '' K = J Ip := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact hx
        · intro hz; exact ⟨(z, g ⟨z, hz⟩), ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      have hK_inj : K.InjOn Prod.fst := by
        rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
        dsimp only at heq
        have : x₁ = x₂ := Subtype.ext heq
        subst this; rfl
      have hK_ind : M₁.Indep K :=
        comapOn_indep_iff.mpr ⟨by rw [hK_fst]; exact hJ_ind Ip, hK_inj, hK_X.trans hXD⟩
      have hK_ncard : K.ncard = IS.card := by
        have hinj : Function.Injective (fun x : J Ip ↦ (x.val, g x)) :=
          fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
        have hJ_card_eq : (J Ip).ncard = IS.card := (hJ_ncard Ip).trans hIS_card
        rw [ncard_range_of_injective hinj, Nat.card_coe_set_eq, hJ_card_eq]
      have hrk₁ : IS.card ≤ M₁.rk X := by
        rw [← hK_ncard, ← hK_ind.rk_eq_ncard]
        exact M₁.rk_mono_of_isRkFinite (M₁.isRkFinite_set X) hK_X
      let ISc : Finset S := Finset.univ \ IS
      have hexY : ∀ i : ISc, ∃ y ∈ F i.val, (y, i.val) ∉ X := fun i ↦ by
        have hnot : ¬ ∀ x ∈ F i.val, (x, i.val) ∈ X := fun hall ↦
          (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        push Not at hnot
        exact hnot
      choose y hyF hyX using hexY
      let L : Set (α × S) := Set.range fun i : ISc ↦ (y i, i.val)
      have hL_compl : L ⊆ D \ X := by
        rintro _ ⟨i, rfl⟩
        exact ⟨mem_colouredUniv_iff.mpr (hyF i), hyX i⟩
      have hL_ind : M₂.Indep L := by
        rw [partitionMatroid_indep_iff_of_subset hcov]
        refine ⟨hL_compl.trans sdiff_subset, fun j ↦ ?_⟩
        rw [Nat.cast_one, encard_le_one_iff]
        rintro _ _ ⟨⟨i₁, rfl⟩, hp₁⟩ ⟨⟨i₂, rfl⟩, hp₂⟩
        have h₁ := (mem_colouredSlice_iff.mp hp₁).2
        have h₂ := (mem_colouredSlice_iff.mp hp₂).2
        have hi : i₁ = i₂ := Subtype.ext (h₁.trans h₂.symm)
        subst hi; rfl
      have hL_ncard : L.ncard = S.card - IS.card := by
        have hinj : Function.Injective (fun i : ISc ↦ (y i, i.val)) :=
          fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2
        rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
      have hrk₂ : S.card - IS.card ≤ M₂.rk (M₁.E \ X) := by
        rw [comapOn_ground_eq, ← hL_ncard, ← hL_ind.rk_eq_ncard]
        exact M₂.rk_mono_of_isRkFinite (M₂.isRkFinite_set _) hL_compl
      omega
    obtain ⟨T, hT₁, hT₂, hTcard⟩ := (exists_common_indep_ncard_eq_iff M₁ M₂ S.card).mpr hinter
    obtain ⟨hT_fst_ind, hT_fst_inj, hT_D⟩ := comapOn_indep_iff.mp hT₁
    obtain ⟨-, hT_cov, hT_cap⟩ := partitionMatroid_indep_iff.mp hT₂
    have hT_fin : T.Finite := hD_fin.subset hT_D
    have hT_slices_eq : ∀ i : S, (T ∩ colouredSlice F i).ncard = 1 := by
      have hdisj : Pairwise (Disjoint on fun i : S ↦ T ∩ colouredSlice F i) :=
        fun _ _ hne ↦ (pairwise_disjoint_colouredSlice F hne).mono inter_subset_right
          inter_subset_right
      have hunion : (⋃ i : S, T ∩ colouredSlice F i) = T := by
        ext p
        simp only [mem_iUnion, mem_inter_iff]
        exact ⟨fun ⟨_, hpT, _⟩ ↦ hpT, fun hpT ↦
          let ⟨i, hi⟩ := mem_iUnion.mp (hT_cov hpT); ⟨i, hpT, hi⟩⟩
      have hsum : (∑ i : S, (T ∩ colouredSlice F i).ncard) = S.card := by
        rw [← finsum_eq_sum_of_fintype,
          ← Set.ncard_iUnion_of_finite (fun i ↦ hT_fin.inter_of_left _) hdisj, hunion, hTcard]
      have hle1 : ∀ i : S, (T ∩ colouredSlice F i).ncard ≤ 1 := fun i ↦ by
        rw [← Nat.cast_le (α := ℕ∞), (hT_fin.inter_of_left _).cast_ncard_eq]
        simpa using hT_cap i
      by_contra! hex
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt : (T ∩ colouredSlice F i₀).ncard = 0 := by have := hle1 i₀; omega
      have hle_sum : ∑ i : S, (T ∩ colouredSlice F i).ncard ≤
          ∑ i ∈ Finset.univ.erase i₀, 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlt, zero_add]
        exact Finset.sum_le_sum fun i _ ↦ hle1 i
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_coe] at hle_sum
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀.val, i₀.property⟩
      omega
    have hex_f : ∀ i : S, ∃ x : α, (x, i) ∈ T ∧ x ∈ F i := fun i ↦ by
      have hne : (T ∩ colouredSlice F i).Nonempty :=
        (ncard_pos (hT_fin.inter_of_left _)).mp (by rw [hT_slices_eq i]; omega)
      obtain ⟨⟨x, j⟩, hpT, hpS⟩ := hne
      obtain ⟨hxF, hj⟩ := mem_colouredSlice_iff.mp hpS
      dsimp only at hj; subst hj
      exact ⟨x, hpT, hxF⟩
    choose f hfT hfF using hex_f
    have hT_range : Set.range (fun i : S ↦ (f i, i)) = T := by
      ext p
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; exact hfT i
      · intro hpT
        obtain ⟨i, hiS⟩ := mem_iUnion.mp (hT_cov hpT)
        have hsub : (T ∩ colouredSlice F i).Subsingleton :=
          encard_le_one_iff_subsingleton.mp (by simpa using hT_cap i)
        have hp_eq : p = (f i, i) :=
          hsub ⟨hpT, hiS⟩ ⟨hfT i, mem_colouredSlice_iff.mpr ⟨hfF i, rfl⟩⟩
        exact ⟨i, hp_eq.symm⟩
    have hf_rng : Set.range f = Prod.fst '' T := by
      rw [← hT_range]
      ext x; simp
    refine ⟨f, fun i₁ i₂ heq ↦ ?_, fun i ↦ hF_sub i (hfF i), by rw [hf_rng]; exact hT_fst_ind⟩
    exact (Prod.mk.inj (hT_fst_inj (hfT i₁) (hfT i₂) heq)).2

/-- **Rado's Matroid Transversal Theorem (`[Finite ι]`, `eRk` form)**: a finite-indexed family
`E : ι → Set α` admits an injective `M`-independent transversal on `ι` if and only if
`(I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)` for every `I : Finset ι`. -/
theorem exists_inj_indep_iff_eRk' {α ι : Type*} [Finite ι] (M : Matroid α) (E : ι → Set α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧ M.Indep (Set.range f)) ↔
      ∀ I : Finset ι, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hrhs : (∀ I : Finset ι, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)) ↔
      ∀ I : Finset ι, I ⊆ (Finset.univ : Finset ι) →
        (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) :=
    ⟨fun h I _ ↦ h I, fun h I ↦ h I (Finset.subset_univ I)⟩
  rw [hrhs, ← exists_inj_indep_iff_eRk M Finset.univ E]
  constructor
  · rintro ⟨f, hf_inj, hf_mem, hf_ind⟩
    let f' : ↥(Finset.univ : Finset ι) → α := fun i ↦ f i.val
    have hf'_rng : Set.range f' = Set.range f := by
      ext x; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, hi⟩⟩
    exact ⟨f', fun _ _ h ↦ Subtype.ext (hf_inj h), fun i ↦ hf_mem i.val,
      by rw [hf'_rng]; exact hf_ind⟩
  · rintro ⟨f, hf_inj, hf_mem, hf_ind⟩
    let f' : ι → α := fun i ↦ f ⟨i, Finset.mem_univ i⟩
    have hf'_rng : Set.range f' = Set.range f := by
      ext x; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩⟩
    exact ⟨f', fun _ _ h ↦ congrArg Subtype.val (hf_inj h),
      fun i ↦ hf_mem ⟨i, Finset.mem_univ i⟩, by rw [hf'_rng]; exact hf_ind⟩

/-- **Rado's Matroid Transversal Theorem (`rk` form for finite-rank matroids)**: when
`M.RankFinite`, `E` admits an injective `M`-independent transversal on `S` iff
`I.card ≤ M.rk (⋃ i ∈ I, E i)` for every `I ⊆ S`. -/
theorem exists_inj_indep_iff_rk {α ι : Type*} (M : Matroid α) [M.RankFinite] (S : Finset ι)
    (E : ι → Set α) :
    (∃ f : S → α, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
      M.Indep (Set.range f)) ↔
      ∀ I ⊆ S, I.card ≤ M.rk (⋃ i ∈ I, E i) := by
  rw [exists_inj_indep_iff_eRk]
  refine forall_congr' fun I ↦ forall_congr' fun _ ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (⋃ i ∈ I, E i)), Nat.cast_le]

/-- **Rado's Matroid Transversal Theorem (`[Finite ι]`, `rk` form for finite-rank matroids)**. -/
theorem exists_inj_indep_iff_rk' {α ι : Type*} [Finite ι] (M : Matroid α) [M.RankFinite]
    (E : ι → Set α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧ M.Indep (Set.range f)) ↔
      ∀ I : Finset ι, I.card ≤ M.rk (⋃ i ∈ I, E i) := by
  rw [exists_inj_indep_iff_eRk']
  refine forall_congr' fun I ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (⋃ i ∈ I, E i)), Nat.cast_le]

/-- **Rado's Matroid Transversal Theorem**: a finite indexed family `A : ι → Finset α` admits an
injective system of representatives `f : ι → α` (`f i ∈ A i`) whose range is independent in a
matroid `M` if and only if `M.rk (⋃ i ∈ J, A i) ≥ J.card` for every `J : Finset ι`. -/
theorem exists_injective_indep_range_iff {α ι : Type*} [Finite ι]
    (M : Matroid α) (A : ι → Finset α)
    (hfin : M.IsRkFinite (⋃ i : ι, (A i : Set α))) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f)) ↔
      ∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α)) := by
  have hiff := exists_inj_indep_iff_eRk' M (fun i ↦ (A i : Set α))
  simp only [Finset.mem_coe] at hiff
  rw [hiff]
  refine forall_congr' fun J ↦ ?_
  have hJfin : M.IsRkFinite (⋃ i ∈ J, (A i : Set α)) :=
    hfin.subset (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion (fun j ↦ (A j : Set α)) i)
  rw [← M.cast_rk_eq hJfin, Nat.cast_le]

/-- Sufficient direction of Rado's theorem: if `J.card ≤ M.rk (⋃ i ∈ J, A i)` for every
`J : Finset ι`, then `A` has an `M`-independent injective system of representatives. -/
theorem exists_injective_indep_range_of_all_card_le_rk {α ι : Type*} [Finite ι]
    (M : Matroid α) (A : ι → Finset α)
    (hfin : M.IsRkFinite (⋃ i : ι, (A i : Set α)))
    (hrado : ∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α))) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f) :=
  (exists_injective_indep_range_iff M A hfin).mpr hrado

end Rado

/-! ### 2. Avoidance Dual and Hall's Marriage Theorem -/

section AvoidanceAndHall

open Finset

variable {α ι : Type*}

/-- **Rado's Avoidance Theorem**: on a finite matroid `M` (`[M.Finite]`) with ground set `M.E`,
a finite family of subsets `X : ι → Set α` admits an injective avoiding transversal
`f : ι → M.E` (`(f i : α) ∉ X i`) whose image is independent in `M` if and only if
`M✶.nullity (M.E ∩ ⋂ i ∈ J, X i) + J.card ≤ M✶.nullity M.E` for every `J : Finset ι`. -/
theorem exists_injective_indep_range_notMem_iff [Finite ι]
    (M : Matroid α) [M.Finite] (X : ι → Set α) :
    (∃ f : ι → M.E, Function.Injective f ∧ (∀ i, (f i : α) ∉ X i) ∧
      M.Indep (Set.range (Subtype.val ∘ f))) ↔
      ∀ J : Finset ι, M✶.nullity (M.E ∩ ⋂ i ∈ J, X i) + J.card ≤ M✶.nullity M.E := by
  classical
  let Efin : Finset α := M.ground_finite.toFinset
  have hEfin : (Efin : Set α) = M.E := Set.Finite.coe_toFinset _
  let A : ι → Finset α := fun i ↦ Efin.filter (fun x ↦ x ∉ X i)
  have hA_union : ∀ J : Finset ι,
      (⋃ i ∈ J, (A i : Set α)) = M.E \ (M.E ∩ ⋂ i ∈ J, X i) := by
    intro J
    ext x
    simp only [A, Finset.coe_filter, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨i, hiJ, hxE, hxXi⟩
      have hxME : x ∈ M.E := hEfin ▸ hxE
      exact ⟨hxME, fun ⟨_, hall⟩ ↦ hxXi (hall i hiJ)⟩
    · rintro ⟨hxME, hnot⟩
      have hex : ∃ i ∈ J, x ∉ X i := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hxME, hall⟩
      obtain ⟨i, hiJ, hxXi⟩ := hex
      have hxE : x ∈ Efin := by rwa [← Finset.mem_coe, hEfin]
      exact ⟨i, hiJ, hxE, hxXi⟩
  have hdual_all : ∀ Y ⊆ M.E, M.rk (M.E \ Y) + M✶.nullity Y = M✶.nullity M.E := by
    intro Y hY
    have h1 := M.dual_nullity_eq_corank_compl hY
    have h2 := M.dual_nullity_eq_corank_compl (subset_refl M.E)
    rw [Set.sdiff_self, corank_empty] at h2
    rw [h1, h2, corank_def]
    have hle : M.rk (M.E \ Y) ≤ M.rank := M.rk_le_rank _
    omega
  have hr := exists_injective_indep_range_iff M A (M.isRkFinite_set _)
  have hrhs : (∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α))) ↔
      ∀ J : Finset ι, M✶.nullity (M.E ∩ ⋂ i ∈ J, X i) + J.card ≤ M✶.nullity M.E := by
    refine forall_congr' fun J ↦ ?_
    rw [hA_union]
    have hd := hdual_all (M.E ∩ ⋂ i ∈ J, X i) Set.inter_subset_left
    omega
  rw [← hrhs, ← hr]
  constructor
  · rintro ⟨f, hinj, hmem, hind⟩
    refine ⟨fun i ↦ (f i : α), Subtype.val_injective.comp hinj, fun i ↦ ?_, hind⟩
    simp only [A, Finset.mem_filter]
    exact ⟨M.ground_finite.mem_toFinset.mpr (f i).property, hmem i⟩
  · rintro ⟨f, hinj, hmem, hind⟩
    have hfE : ∀ i, f i ∈ M.E := fun i ↦ by
      have hm := hmem i
      simp only [A, Finset.mem_filter] at hm
      exact M.ground_finite.mem_toFinset.mp hm.1
    refine ⟨fun i ↦ ⟨f i, hfE i⟩, fun i j h ↦ hinj (congrArg Subtype.val h), fun i ↦ ?_, hind⟩
    have hm := hmem i
    simp only [A, Finset.mem_filter] at hm
    exact hm.2

/-- **Hall's Marriage Theorem** recovered from Rado's theorem on the free matroid
`freeOn Set.univ`. -/
theorem exists_injective_mem_iff_of_rado [Finite ι] [DecidableEq α] (A : ι → Finset α) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i) ↔
      ∀ J : Finset ι, J.card ≤ (J.biUnion A).card := by
  let M0 := freeOn (Set.univ : Set α)
  have hfin : M0.IsRkFinite (⋃ i : ι, (A i : Set α)) :=
    M0.isRkFinite_of_finite (Set.finite_iUnion fun i ↦ (A i).finite_toSet)
  have h := exists_injective_indep_range_iff M0 A hfin
  simp only [M0, freeOn_indep_iff, Set.subset_univ, and_true] at h
  convert h using 3 with J
  have hcoe : ((J.biUnion A : Finset α) : Set α) = ⋃ i ∈ J, (A i : Set α) := by
    ext x
    simp
  have hind : (freeOn (Set.univ : Set α)).Indep ((J.biUnion A : Finset α) : Set α) :=
    freeOn_indep_iff.mpr (Set.subset_univ _)
  rw [← hcoe, hind.rk_eq_ncard, Set.ncard_coe_finset]

/-- **Hall's Avoidance Theorem**: a finite family of subsets `X : ι → Set α` of a finite ambient
set `S : Finset α` admits an injective avoiding transversal `f : ι → S` (`(f i : α) ∉ X i`) if
and only if `((S : Set α) ∩ ⋂ i ∈ J, X i).ncard + J.card ≤ S.card` for every `J : Finset ι`. -/
theorem exists_injective_notMem_iff [Finite ι]
    (S : Finset α) (X : ι → Set α) :
    (∃ f : ι → S, Function.Injective f ∧ ∀ i, (f i : α) ∉ X i) ↔
      ∀ J : Finset ι, ((S : Set α) ∩ ⋂ i ∈ J, X i).ncard + J.card ≤ S.card := by
  classical
  let A : ι → Finset S := fun i ↦ Finset.univ.filter (fun s : S ↦ (s : α) ∉ X i)
  have hhall := exists_injective_mem_iff_of_rado A
  have hmem_iff : (∃ f : ι → S, Function.Injective f ∧ ∀ i, (f i : α) ∉ X i) ↔
      ∃ f : ι → S, Function.Injective f ∧ ∀ i, f i ∈ A i := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hmem_iff, hhall]
  refine forall_congr' fun J ↦ ?_
  have hcompl :
      (J.biUnion A).card +
        (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)).card = S.card := by
    have hdisj : Disjoint (J.biUnion A)
        (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨i, hiJ, hsA⟩ := Finset.mem_biUnion.mp hs1
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hsA hs2
      exact hsA (hs2 i hiJ)
    have hunion : (J.biUnion A) ∪ (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)) =
        Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_biUnion, A, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases hall : ∀ i ∈ J, (s : α) ∈ X i
      · exact Or.inr hall
      · push Not at hall
        obtain ⟨i, hiJ, hnot⟩ := hall
        exact Or.inl ⟨i, hiJ, hnot⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
  have hfilter_eq : (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)).card =
      ((S : Set α) ∩ ⋂ i ∈ J, X i).ncard := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right, Set.mem_inter_iff, Set.mem_iInter]
    exact exists_prop
  omega

end AvoidanceAndHall

end Matroid
