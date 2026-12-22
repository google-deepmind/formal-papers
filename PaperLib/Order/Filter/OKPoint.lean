module

public import PaperLib.Order.Filter.RapidUltrafilter

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# $\kappa$-OK and $\mathfrak{c}$-OK Ultrafilters and Kunen's $\mathrm{ZFC}$ Existence Theorem

This module defines Kunen's $\kappa$-OK and $\mathfrak{c}$-OK ultrafilters on arbitrary types,
establishes their boundary and index-set characterizations, cardinal monotonicity, $\aleph_0$-OK
universality, countable-pseudo-intersection and $p$-point implications, and Rudin–Keisler
equivalence invariance, and proves Kunen's unconditional $\mathrm{ZFC}$ theorem constructing a
$\mathfrak{c}$-OK ultrafilter on $\mathbb{N}$ that is not a $p$-point.

## Main declarations

- `Ultrafilter.IsKappaOK`, `Ultrafilter.IsContinuumOK`: Kunen's $\kappa$-OK and $\mathfrak{c}$-OK
  ultrafilters on arbitrary types $\alpha$.
- `Ultrafilter.isKappaOK_iff_card_sub_one`, `Ultrafilter.isKappaOK_iff_of_card_eq`,
  `Ultrafilter.isKappaOK_iff_exists_type`, `Ultrafilter.IsKappaOK.mono_card`,
  `Ultrafilter.IsFree.isKappaOK_aleph0`,
  `Ultrafilter.IsFree.isKappaOK_of_hasCountablePseudointersections`,
  `Ultrafilter.IsPPoint.isKappaOK`, `Ultrafilter.RudinKeislerEquiv.isKappaOK_iff`,
  `Ultrafilter.RudinKeislerEquiv.isContinuumOK_iff`:
  boundary and index characterizations, cardinal monotonicity, $\aleph_0$-OK universality, $p$-point
  implication, and Rudin–Keisler invariance.
- `Ultrafilter.exists_isContinuumOK_and_not_isPPoint`, `Ultrafilter.exists_isContinuumOK`: Kunen's
  unconditional $\mathrm{ZFC}$ theorem constructing a non-$p$-point $\mathfrak{c}$-OK ultrafilter on
  $\mathbb{N}$.
-/

@[expose] public section

open Cardinal Function Ordinal Set

namespace Ultrafilter

section KappaOKDefs

variable {α β : Type*}

/-- A free ultrafilter $U$ on a type $\alpha$ is *$\kappa$-OK* for a cardinal $\kappa$ if for every
countable sequence $A : \mathbb{N} \to \mathrm{Set}\;\alpha$ of members of $U$, there exists a
$\kappa$-indexed family $B : \kappa.\mathrm{ord.ToType} \to \mathrm{Set}\;\alpha$ in $U$ such that
for every finite subset $F \subseteq \kappa.\mathrm{ord.ToType}$ and every $n < F.\mathrm{card}$,
$\bigl(\bigcap_{i \in F} B(i)\bigr) \setminus A(n)$ is finite. -/
def IsKappaOK (U : Ultrafilter α) (κ : Cardinal) : Prop :=
  U.IsFree ∧
    ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ U) →
      ∃ B : κ.ord.ToType → Set α, (∀ i, B i ∈ U) ∧
        ∀ (F : Finset κ.ord.ToType) (n : ℕ), n < F.card → ((⋂ i ∈ F, B i) \ A n).Finite

/-- Definitional equality characterizing `Ultrafilter.IsKappaOK`. -/
theorem isKappaOK_def (U : Ultrafilter α) (κ : Cardinal) :
    U.IsKappaOK κ =
      (U.IsFree ∧
        ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ U) →
          ∃ B : κ.ord.ToType → Set α, (∀ i, B i ∈ U) ∧
            ∀ (F : Finset κ.ord.ToType) (n : ℕ), n < F.card → ((⋂ i ∈ F, B i) \ A n).Finite) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsKappaOK` in terms of freeness and $\kappa$-indexed
mod-finite refinements of countable sequences in $U$. -/
@[simp, grind =]
theorem isKappaOK_iff {U : Ultrafilter α} {κ : Cardinal} :
    U.IsKappaOK κ ↔
      U.IsFree ∧
        ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ U) →
          ∃ B : κ.ord.ToType → Set α, (∀ i, B i ∈ U) ∧
            ∀ (F : Finset κ.ord.ToType) (n : ℕ), n < F.card → ((⋂ i ∈ F, B i) \ A n).Finite :=
  Iff.rfl

/-- Equivalent boundary formulation of `Ultrafilter.IsKappaOK` testing only $A_{|F| - 1}$ on
nonempty finite subsets $F$. -/
theorem isKappaOK_iff_card_sub_one {U : Ultrafilter α} {κ : Cardinal} :
    U.IsKappaOK κ ↔
      U.IsFree ∧
        ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ U) →
          ∃ B : κ.ord.ToType → Set α, (∀ i, B i ∈ U) ∧
            ∀ F : Finset κ.ord.ToType, F.Nonempty → ((⋂ i ∈ F, B i) \ A (F.card - 1)).Finite := by
  rw [isKappaOK_iff]
  refine and_congr_right fun _ ↦ ⟨fun h A hAU ↦ ?_, fun h A hAU ↦ ?_⟩
  · obtain ⟨B, hBU, hB⟩ := h A hAU
    exact ⟨B, hBU, fun F hFne ↦
      hB F (F.card - 1) (Nat.sub_lt (Finset.card_pos.mpr hFne) Nat.one_pos)⟩
  · let A' : ℕ → Set α := fun m ↦ ⋂ k ≤ m, A k
    have hA'U : ∀ m : ℕ, A' m ∈ U := fun m ↦
      (Filter.biInter_mem (finite_le_nat m)).mpr fun k _ ↦ hAU k
    obtain ⟨B, hBU, hB⟩ := h A' hA'U
    refine ⟨B, hBU, fun F n hn ↦ ?_⟩
    have hFne : F.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hn)
    refine (hB F hFne).subset fun x ⟨hxB, hxnotA⟩ ↦ ⟨hxB, fun hxA' ↦ hxnotA ?_⟩
    exact mem_iInter₂.mp hxA' n (Nat.le_sub_one_of_lt hn)

private lemma exists_ok_family_of_equiv {U : Ultrafilter α} {I J : Type*} (e : J ≃ I)
    {A : ℕ → Set α}
    (h : ∃ B : I → Set α, (∀ i, B i ∈ U) ∧
      ∀ (F : Finset I) (n : ℕ), n < F.card → ((⋂ i ∈ F, B i) \ A n).Finite) :
    ∃ B : J → Set α, (∀ j, B j ∈ U) ∧
      ∀ (F : Finset J) (n : ℕ), n < F.card → ((⋂ j ∈ F, B j) \ A n).Finite := by
  obtain ⟨B, hBU, hB⟩ := h
  refine ⟨fun j ↦ B (e j), fun j ↦ hBU (e j), fun F n hn ↦ ?_⟩
  have hEq : (⋂ i ∈ F.map e.toEmbedding, B i) = ⋂ j ∈ F, B (e j) := by
    ext x
    simp only [mem_iInter, Finset.mem_map_equiv]
    exact ⟨fun hx j hj ↦ hx (e j) (by simpa using hj),
      fun hx i hi ↦ by simpa using hx (e.symm i) hi⟩
  rw [← hEq]
  exact hB (F.map e.toEmbedding) n ((Finset.card_map e.toEmbedding).symm ▸ hn)

/-- Equivalent characterization of `Ultrafilter.IsKappaOK` over any fixed index type $I$ of
cardinality $\kappa$. -/
theorem isKappaOK_iff_of_card_eq.{v} {U : Ultrafilter α} {I : Type v} {κ : Cardinal.{v}}
    (hI : #I = κ) :
    U.IsKappaOK κ ↔
      U.IsFree ∧
        ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ U) →
          ∃ B : I → Set α, (∀ i, B i ∈ U) ∧
            ∀ (F : Finset I) (n : ℕ), n < F.card → ((⋂ i ∈ F, B i) \ A n).Finite := by
  rw [isKappaOK_iff]
  obtain ⟨e⟩ := Cardinal.eq.mp (hI.trans (Cardinal.mk_ord_toType κ).symm)
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨exists_ok_family_of_equiv e, exists_ok_family_of_equiv e.symm⟩

/-- Equivalent characterization of `Ultrafilter.IsKappaOK` allowing any index type $I$ of
cardinality $\kappa$ for each sequence $A$. -/
theorem isKappaOK_iff_exists_type.{v} {U : Ultrafilter α} {κ : Cardinal.{v}} :
    U.IsKappaOK κ ↔
      U.IsFree ∧
        ∀ A : ℕ → Set α, (∀ n : ℕ, A n ∈ U) →
          ∃ (I : Type v) (B : I → Set α), #I = κ ∧ (∀ i, B i ∈ U) ∧
            ∀ (F : Finset I) (n : ℕ), n < F.card → ((⋂ i ∈ F, B i) \ A n).Finite := by
  rw [isKappaOK_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun ⟨B, hBU, hB⟩ ↦ ⟨κ.ord.ToType, B, Cardinal.mk_ord_toType κ, hBU, hB⟩,
      fun ⟨I, B, hI, hBU, hB⟩ ↦ ?_⟩
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hI.symm)
  exact exists_ok_family_of_equiv e ⟨B, hBU, hB⟩

/-- Every $\kappa$-OK ultrafilter on $\alpha$ is free (`Ultrafilter.IsFree`). -/
lemma IsKappaOK.isFree {U : Ultrafilter α} {κ : Cardinal} (h : U.IsKappaOK κ) : U.IsFree := h.1

/-- Every $\kappa$-OK ultrafilter on $\alpha$ refines `Filter.cofinite`. -/
lemma IsKappaOK.le_cofinite {U : Ultrafilter α} {κ : Cardinal} (h : U.IsKappaOK κ) :
    (U : Filter α) ≤ Filter.cofinite := (isFree_iff U).mp h.1

/-- Downward monotonicity of `Ultrafilter.IsKappaOK` in the cardinal $\kappa$. -/
theorem IsKappaOK.mono_card {U : Ultrafilter α} {μ κ : Cardinal} (hμκ : μ ≤ κ)
    (h : U.IsKappaOK κ) : U.IsKappaOK μ := by
  have hcard : #μ.ord.ToType ≤ #κ.ord.ToType := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]; exact hμκ
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hcard
  refine ⟨h.1, fun A hAU ↦ ?_⟩
  obtain ⟨B, hBU, hB⟩ := h.2 A hAU
  refine ⟨fun i ↦ B (emb i), fun i ↦ hBU (emb i), fun F n hn ↦ ?_⟩
  have hEq : (⋂ i ∈ F.map emb, B i) = ⋂ i ∈ F, B (emb i) := by ext x; simp
  rw [← hEq]
  exact hB (F.map emb) n ((Finset.card_map emb).symm ▸ hn)

/-- A free ultrafilter $U$ on a type $\alpha$ is *$\mathfrak{c}$-OK* if it is $\kappa$-OK at the
continuum $\kappa = \mathfrak{c}$ (`Cardinal.continuum`). -/
def IsContinuumOK (U : Ultrafilter α) : Prop := U.IsKappaOK (𝔠 : Cardinal.{0})

/-- Definitional equality characterizing `Ultrafilter.IsContinuumOK` at $\mathfrak{c}$. -/
theorem isContinuumOK_def (U : Ultrafilter α) : U.IsContinuumOK = U.IsKappaOK (𝔠 : Cardinal.{0}) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsContinuumOK` at $\mathfrak{c}$. -/
@[simp, grind =]
theorem isContinuumOK_iff {U : Ultrafilter α} : U.IsContinuumOK ↔ U.IsKappaOK (𝔠 : Cardinal.{0}) :=
  Iff.rfl

/-- Every $\mathfrak{c}$-OK ultrafilter on $\alpha$ is free (`Ultrafilter.IsFree`). -/
lemma IsContinuumOK.isFree {U : Ultrafilter α} (h : U.IsContinuumOK) : U.IsFree :=
  (isContinuumOK_iff.mp h).isFree

/-- Every $\mathfrak{c}$-OK ultrafilter on $\alpha$ refines `Filter.cofinite`. -/
lemma IsContinuumOK.le_cofinite {U : Ultrafilter α} (h : U.IsContinuumOK) :
    (U : Filter α) ≤ Filter.cofinite := (isContinuumOK_iff.mp h).le_cofinite

/-- Every free ultrafilter on any type $\alpha$ is unconditionally $\aleph_0$-OK in $\mathrm{ZFC}$.
-/
theorem IsFree.isKappaOK_aleph0 {U : Ultrafilter α} (hU : U.IsFree) : U.IsKappaOK ℵ₀ := by
  have hcard : #(ULift ℕ) = ℵ₀ := by rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  rw [isKappaOK_iff_of_card_eq hcard]
  refine ⟨hU, fun A hAU ↦ ?_⟩
  let B : ULift ℕ → Set α := fun i ↦ ⋂ k ≤ i.down, A k
  have hBU : ∀ i : ULift ℕ, B i ∈ U := fun i ↦
    (Filter.biInter_mem (finite_le_nat i.down)).mpr fun k _ ↦ hAU k
  refine ⟨B, hBU, fun F n hn ↦ ?_⟩
  let emb : ULift ℕ ↪ ℕ := ⟨ULift.down, ULift.down_injective⟩
  have hFne : (F.map emb).Nonempty :=
    Finset.map_nonempty.mpr (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hn))
  let M : ℕ := (F.map emb).max' hFne
  have hn_le_M : n ≤ M := by
    have hsub : F.map emb ⊆ Finset.range (M + 1) :=
      fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((F.map emb).le_max' x hx))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at hle
    omega
  obtain ⟨i₀, hi₀F, hi₀M⟩ := Finset.mem_map.mp ((F.map emb).max'_mem hFne)
  have hsub_empty : (⋂ i ∈ F, B i) \ A n = ∅ := by
    ext x
    simp only [mem_sdiff, mem_iInter, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hx
    have hei₀ : i₀.down = M := hi₀M
    exact mem_iInter₂.mp (hx i₀ hi₀F) n (hn_le_M.trans_eq hei₀.symm)
  rw [hsub_empty]
  exact finite_empty

/-- Every free ultrafilter on $\alpha$ is $\kappa$-OK for every cardinal $\kappa \le \aleph_0$. -/
theorem IsFree.isKappaOK_of_le_aleph0 {U : Ultrafilter α} {κ : Cardinal} (hU : U.IsFree)
    (hκ : κ ≤ ℵ₀) : U.IsKappaOK κ := hU.isKappaOK_aleph0.mono_card hκ

/-- The free ultrafilter `Filter.hyperfilter` on $\mathbb{N}$ is unconditionally $\aleph_0$-OK in
$\mathrm{ZFC}$. -/
theorem isKappaOK_hyperfilter_aleph0 : (Filter.hyperfilter ℕ).IsKappaOK (ℵ₀ : Cardinal.{0}) :=
  (isFree_hyperfilter ℕ).isKappaOK_aleph0

/-- Every free ultrafilter on $\alpha$ with countable pseudo-intersections is $\kappa$-OK for every
cardinal $\kappa$. -/
theorem IsFree.isKappaOK_of_hasCountablePseudointersections {U : Ultrafilter α} (hU : U.IsFree)
    (hp : (U : Filter α).HasCountablePseudointersections) (κ : Cardinal) : U.IsKappaOK κ := by
  refine ⟨hU, fun A hAU ↦ ?_⟩
  obtain ⟨X, hXU, hfin⟩ := Filter.hasCountablePseudointersections_iff.mp hp A hAU
  refine ⟨fun _ ↦ X, fun _ ↦ hXU, fun F n hn ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hn)
  exact (hfin n).subset fun x ⟨hxB, hxA⟩ ↦ ⟨mem_iInter₂.mp hxB i₀ hi₀, hxA⟩

/-- Every free ultrafilter on $\alpha$ with countable pseudo-intersections is $\mathfrak{c}$-OK. -/
theorem IsFree.isContinuumOK_of_hasCountablePseudointersections {U : Ultrafilter α}
    (hU : U.IsFree) (hp : (U : Filter α).HasCountablePseudointersections) : U.IsContinuumOK :=
  hU.isKappaOK_of_hasCountablePseudointersections hp (𝔠 : Cardinal.{0})

/-- Every $p$-point ultrafilter on $\mathbb{N}$ is $\kappa$-OK for every cardinal $\kappa$. -/
theorem IsPPoint.isKappaOK {U : Ultrafilter ℕ} (hU : U.IsPPoint) (κ : Cardinal) : U.IsKappaOK κ :=
  hU.isFree.isKappaOK_of_hasCountablePseudointersections hU.hasCountablePseudointersections κ

/-- Every $p$-point ultrafilter on $\mathbb{N}$ is $\mathfrak{c}$-OK. -/
theorem IsPPoint.isContinuumOK {U : Ultrafilter ℕ} (hU : U.IsPPoint) : U.IsContinuumOK :=
  hU.isKappaOK (𝔠 : Cardinal.{0})

/-- Under the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, there exists an ultrafilter on
$\mathbb{N}$ that is both $\mathfrak{c}$-OK and a $p$-point. -/
theorem exists_isContinuumOK_and_isPPoint_of_continuum_eq_aleph_one
    (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsContinuumOK ∧ U.IsPPoint :=
  let ⟨U, hU⟩ := exists_isPPoint_of_continuum_eq_aleph_one hCH; ⟨U, hU.isContinuumOK, hU⟩

/-- Under the Continuum Hypothesis $\mathfrak{c} = \aleph_1$, there exists a $\mathfrak{c}$-OK
ultrafilter on $\mathbb{N}$ via $p$-points. -/
theorem exists_isContinuumOK_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, U.IsContinuumOK :=
  let ⟨U, hU, _⟩ := exists_isContinuumOK_and_isPPoint_of_continuum_eq_aleph_one hCH; ⟨U, hU⟩

/-- For any $a \in \alpha$, the principal ultrafilter `pure a` is not $\kappa$-OK for any cardinal
$\kappa$. -/
theorem not_isKappaOK_pure (a : α) (κ : Cardinal) : ¬ (pure a : Ultrafilter α).IsKappaOK κ :=
  fun h ↦ not_isFree_pure a h.isFree

/-- For any $a \in \alpha$, the principal ultrafilter `pure a` is not $\mathfrak{c}$-OK. -/
theorem not_isContinuumOK_pure (a : α) : ¬ (pure a : Ultrafilter α).IsContinuumOK :=
  not_isKappaOK_pure a (𝔠 : Cardinal.{0})

private lemma RudinKeislerEquiv.isKappaOK_of_symm {U : Ultrafilter α} {V : Ultrafilter β}
    {κ : Cardinal} (hEq : U.RudinKeislerEquiv V) (hOK : V.IsKappaOK κ) : U.IsKappaOK κ := by
  rcases rudinKeislerEquiv_iff.mp hEq with ⟨f, Y, hYV, hinj, hmap⟩
  have hU_free : U.IsFree :=
    (isFree_iff U).mpr (hEq.rudinKeislerLe_symm.le_cofinite hOK.le_cofinite)
  refine ⟨hU_free, fun A hAU ↦ ?_⟩
  have hpre : ∀ n : ℕ, f ⁻¹' A n ∈ V := fun n ↦ Ultrafilter.mem_map.mp (hmap ▸ hAU n)
  obtain ⟨B, hBV, hB⟩ := hOK.2 (fun n ↦ f ⁻¹' A n) hpre
  let C : κ.ord.ToType → Set α := fun i ↦ f '' (B i ∩ Y)
  have hCU : ∀ i, C i ∈ U := fun i ↦ by
    rw [← hmap, Ultrafilter.mem_map]
    exact Filter.mem_of_superset (Filter.inter_mem (hBV i) hYV)
      (subset_preimage_image f (B i ∩ Y))
  refine ⟨C, hCU, fun F n hn ↦ ?_⟩
  obtain ⟨i₀, hi₀F⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hn)
  refine ((hB F n hn).image f).subset fun z ⟨hzC, hznotA⟩ ↦ ?_
  obtain ⟨y₀, ⟨hy₀B, hy₀Y⟩, rfl⟩ := mem_iInter₂.mp hzC i₀ hi₀F
  refine ⟨y₀, ⟨mem_iInter₂.mpr fun i hiF ↦ ?_, hznotA⟩, rfl⟩
  obtain ⟨y, ⟨hyB, hyY⟩, hfy⟩ := mem_iInter₂.mp hzC i hiF
  exact (hinj hyY hy₀Y hfy) ▸ hyB

/-- Rudin–Keisler equivalence invariance of `Ultrafilter.IsKappaOK` between arbitrary types. -/
theorem RudinKeislerEquiv.isKappaOK_iff {U : Ultrafilter α} {V : Ultrafilter β} {κ : Cardinal}
    (h : U.RudinKeislerEquiv V) : U.IsKappaOK κ ↔ V.IsKappaOK κ :=
  ⟨fun hU ↦ h.symm.isKappaOK_of_symm hU, fun hV ↦ h.isKappaOK_of_symm hV⟩

/-- Bijection pushforward invariance of `Ultrafilter.IsKappaOK`. -/
theorem isKappaOK_map_equiv_iff (e : α ≃ β) {U : Ultrafilter α} {κ : Cardinal} :
    (Ultrafilter.map e U).IsKappaOK κ ↔ U.IsKappaOK κ :=
  (RudinKeislerEquiv.of_equiv e U).isKappaOK_iff

/-- Rudin–Keisler equivalence invariance of `Ultrafilter.IsContinuumOK` between arbitrary types. -/
theorem RudinKeislerEquiv.isContinuumOK_iff {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerEquiv V) : U.IsContinuumOK ↔ V.IsContinuumOK := by
  simp only [Ultrafilter.isContinuumOK_iff, h.isKappaOK_iff]

/-- Bijection pushforward invariance of `Ultrafilter.IsContinuumOK`. -/
theorem isContinuumOK_map_equiv_iff (e : α ≃ β) {U : Ultrafilter α} :
    (Ultrafilter.map e U).IsContinuumOK ↔ U.IsContinuumOK :=
  (RudinKeislerEquiv.of_equiv e U).isContinuumOK_iff

end KappaOKDefs

section KunenLinkedSystem

private def KunenCode : Type := Σ m : ℕ, Finset (Fin m) → Finset (Finset (Fin m))

private noncomputable def kunenCodeEquiv : ℕ ≃ KunenCode := by
  have : Countable KunenCode := by dsimp only [KunenCode]; infer_instance
  have : Infinite KunenCode := Infinite.of_injective
    (fun m : ℕ ↦ (⟨m, fun _ ↦ ∅⟩ : KunenCode)) fun _ _ h ↦ (Sigma.mk.inj h).1
  have hcard : #ℕ = #KunenCode := Cardinal.mk_nat.trans
    (le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk KunenCode)).symm
  exact Classical.choice (Cardinal.eq.mp hcard)

private noncomputable def kunenPrefixTrace (m : ℕ) (X : Set ℕ) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i : Fin m ↦ (i : ℕ) ∈ X

private lemma exists_sep_kunenPrefixTrace (S : Finset (Set ℕ)) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → InjOn (kunenPrefixTrace m) (S : Set (Set ℕ)) := by
  classical
  refine Finset.induction_on S ⟨0, by simp⟩ fun X T hXT ⟨K₀, hK₀⟩ ↦ ?_
  have hdiff : ∀ Y : T, ∃ a : ℕ, ¬ (a ∈ X ↔ a ∈ Y.val) := fun Y ↦ by
    by_contra! hall; exact hXT ((Set.ext hall) ▸ Y.property)
  choose wit hwit using hdiff
  refine ⟨max K₀ ((Finset.univ.image wit).sup id + 1), fun m hm A hA B hB htr ↦ ?_⟩
  have hm₀ : K₀ ≤ m := (le_max_left _ _).trans hm
  have hm_wit : ∀ Y : T, wit Y < m := fun Y ↦
    lt_of_le_of_lt (Finset.le_sup (f := id) (Finset.mem_image_of_mem wit (Finset.mem_univ Y)))
      (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hm))
  have mem_iff_of_tr : ∀ {C D : Set ℕ} {a : ℕ} (ha : a < m),
      kunenPrefixTrace m C = kunenPrefixTrace m D → (a ∈ C ↔ a ∈ D) := fun ha hEq ↦ by
    simpa [kunenPrefixTrace] using Finset.ext_iff.mp hEq ⟨_, ha⟩
  rcases Finset.mem_insert.mp hA with rfl | hAT <;>
    rcases Finset.mem_insert.mp hB with rfl | hBT
  · rfl
  · exact (hwit ⟨B, hBT⟩ (mem_iff_of_tr (hm_wit ⟨B, hBT⟩) htr)).elim
  · exact (hwit ⟨A, hAT⟩ (mem_iff_of_tr (hm_wit ⟨A, hAT⟩) htr).symm).elim
  · exact hK₀ m hm₀ hAT hBT htr

private lemma finite_kunenCode_fst_lt (K : ℕ) : {y : ℕ | (kunenCodeEquiv y).1 < K}.Finite := by
  classical
  let f : (Σ m : Fin K, (Finset (Fin m.val) → Finset (Finset (Fin m.val)))) → ℕ :=
    fun p ↦ kunenCodeEquiv.symm ⟨p.1.val, p.2⟩
  refine (Set.finite_range f).subset fun y (hy : (kunenCodeEquiv y).1 < K) ↦ ?_
  rcases hcy : kunenCodeEquiv y with ⟨m, Ψ⟩
  have hmK : m < K := by rwa [hcy] at hy
  exact ⟨⟨⟨m, hmK⟩, Ψ⟩, by dsimp only [f]; rw [← hcy, kunenCodeEquiv.symm_apply_apply]⟩

private def kunenFiber (j : ℕ) : Set ℕ := {x : ℕ | (Nat.pairEquiv.symm x).1 = j}

private def kunenLinkedSet (ξ : Set ℕ) (k : ℕ) (γ : Set ℕ) : Set ℕ :=
  {x : ℕ |
    let p := Nat.pairEquiv.symm x
    let c := kunenCodeEquiv p.2
    p.1 ≤ c.1 ∧ (c.2 (kunenPrefixTrace c.1 ξ)).card ≤ k ∧
      kunenPrefixTrace c.1 γ ∈ c.2 (kunenPrefixTrace c.1 ξ)}

private lemma finite_biInter_kunenLinkedSet (ξ : Set ℕ) (k : ℕ) {H : Finset (Set ℕ)}
    (hcard : k + 1 ≤ H.card) : (⋂ γ ∈ H, kunenLinkedSet ξ k γ).Finite := by
  classical
  obtain ⟨H₀, hH₀H, hH₀card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨K, hK⟩ := exists_sep_kunenPrefixTrace H₀
  have hfin_prod : ((Finset.range K : Set ℕ) ×ˢ {y : ℕ | (kunenCodeEquiv y).1 < K}).Finite :=
    (Finset.finite_toSet _).prod (finite_kunenCode_fst_lt K)
  refine (hfin_prod.image Nat.pairEquiv).subset fun x hx ↦ ?_
  have hx₀ : ∀ γ ∈ H₀, x ∈ kunenLinkedSet ξ k γ := fun γ hγ ↦ mem_iInter₂.mp hx γ (hH₀H hγ)
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < H₀.card)
  let p := Nat.pairEquiv.symm x
  let c := kunenCodeEquiv p.2
  rcases (hx₀ γ₀ hγ₀ : p.1 ≤ c.1 ∧ (c.2 (kunenPrefixTrace c.1 ξ)).card ≤ k ∧
    kunenPrefixTrace c.1 γ₀ ∈ c.2 (kunenPrefixTrace c.1 ξ)) with ⟨hle_m, hcard_le, -⟩
  have hm_lt : c.1 < K := by
    by_contra! hm_ge
    have hinj : InjOn (kunenPrefixTrace c.1) (H₀ : Set (Set ℕ)) := hK c.1 hm_ge
    have hsub : H₀.image (kunenPrefixTrace c.1) ⊆ c.2 (kunenPrefixTrace c.1 ξ) := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨γ, hγ, rfl⟩; exact (hx₀ γ hγ).2.2
    have h1 : H₀.card = (H₀.image (kunenPrefixTrace c.1)).card :=
      (Finset.card_image_of_injOn hinj).symm
    have h2 : (H₀.image (kunenPrefixTrace c.1)).card ≤ (c.2 (kunenPrefixTrace c.1 ξ)).card :=
      Finset.card_le_card hsub
    have h3 : (c.2 (kunenPrefixTrace c.1 ξ)).card ≤ k := hcard_le
    omega
  exact ⟨p, ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_le_of_lt hle_m hm_lt)), hm_lt⟩,
    Nat.pairEquiv.apply_symm_apply x⟩

private def kunenAtom (S : Finset (Set ℕ)) (H : Set ℕ → Finset (Set ℕ)) : Set ℕ :=
  ⋂ ξ ∈ S, ⋂ n ∈ Set.Ici ((H ξ).card - 1), ⋂ γ ∈ H ξ, kunenLinkedSet ξ (n + 1) γ

private lemma kunenAtom_union_disjoint {S₁ S₂ : Finset (Set ℕ)} (hdisj : Disjoint S₁ S₂)
    (H₁ H₂ : Set ℕ → Finset (Set ℕ)) :
    ∃ H₁₂ : Set ℕ → Finset (Set ℕ),
      kunenAtom (S₁ ∪ S₂) H₁₂ = kunenAtom S₁ H₁ ∩ kunenAtom S₂ H₂ := by
  classical
  refine ⟨fun ξ ↦ if ξ ∈ S₁ then H₁ ξ else H₂ ξ, ?_⟩
  ext x
  simp only [kunenAtom, Finset.mem_union, mem_inter_iff, mem_iInter, mem_Ici]
  refine ⟨fun h ↦ ⟨fun ξ hξ₁ n hn γ hγ ↦ ?_, fun ξ hξ₂ n hn γ hγ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ξ hξ n hn γ hγ ↦ ?_⟩
  · simpa [hξ₁] using h ξ (Or.inl hξ₁) n (by simpa [hξ₁] using hn) γ (by simpa [hξ₁] using hγ)
  · have hnot₁ : ξ ∉ S₁ := Finset.disjoint_right.mp hdisj hξ₂
    simpa [hnot₁] using h ξ (Or.inr hξ₂) n (by simpa [hnot₁] using hn) γ (by simpa [hnot₁] using hγ)
  · rcases hξ with hξ₁ | hξ₂
    · simpa [hξ₁] using h₁ ξ hξ₁ n (by simpa [hξ₁] using hn) γ (by simpa [hξ₁] using hγ)
    · have hnot₁ : ξ ∉ S₁ := Finset.disjoint_right.mp hdisj hξ₂
      simpa [hnot₁] using h₂ ξ hξ₂ n (by simpa [hnot₁] using hn) γ (by simpa [hnot₁] using hγ)

private lemma infinite_kunenFiber_inter_kunenAtom (j : ℕ) (S : Finset (Set ℕ))
    (H : Set ℕ → Finset (Set ℕ)) : (kunenFiber j ∩ kunenAtom S H).Infinite := by
  classical
  obtain ⟨K₀, hK₀⟩ := exists_sep_kunenPrefixTrace S
  let K : ℕ := max K₀ j
  let Ψ : ∀ m : ℕ, Finset (Fin m) → Finset (Finset (Fin m)) := fun m u ↦
    if hu : ∃ ξ ∈ S, kunenPrefixTrace m ξ = u then (H hu.choose).image (kunenPrefixTrace m) else ∅
  let g : ℕ → ℕ := fun d ↦ Nat.pairEquiv (j, kunenCodeEquiv.symm ⟨K + d, Ψ (K + d)⟩)
  have hg_inj : Injective g := fun d₁ d₂ hEq ↦ by
    have hm : K + d₁ = K + d₂ :=
      (Sigma.mk.inj (kunenCodeEquiv.symm.injective (Prod.mk.inj (Nat.pairEquiv.injective hEq)).2)).1
    omega
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨d, rfl⟩
  let m : ℕ := K + d
  have hinjS : InjOn (kunenPrefixTrace m) (S : Set (Set ℕ)) :=
    hK₀ m ((le_max_left K₀ j).trans (Nat.le_add_right K d))
  have hmj : j ≤ m := (le_max_right K₀ j).trans (Nat.le_add_right K d)
  have hp : Nat.pairEquiv.symm (g d) = (j, kunenCodeEquiv.symm ⟨m, Ψ m⟩) :=
    Nat.pairEquiv.symm_apply_apply _
  have hc : kunenCodeEquiv (Nat.pairEquiv.symm (g d)).2 = ⟨m, Ψ m⟩ := by
    rw [hp]; exact kunenCodeEquiv.apply_symm_apply _
  refine ⟨by dsimp only [kunenFiber]; rw [Set.mem_ofPred, hp], ?_⟩
  simp only [kunenAtom, mem_iInter, mem_Ici]
  intro ξ hξ n hn γ hγ
  have hex : ∃ ξ' ∈ S, kunenPrefixTrace m ξ' = kunenPrefixTrace m ξ := ⟨ξ, hξ, rfl⟩
  have hΨ_eq : Ψ m (kunenPrefixTrace m ξ) = (H ξ).image (kunenPrefixTrace m) := by
    dsimp only [Ψ]; rw [dite_eq_left hex, hinjS hex.choose_spec.1 hξ hex.choose_spec.2]
  dsimp only [kunenLinkedSet]
  rw [Set.mem_ofPred, congrArg Prod.fst hp, hc]
  dsimp only
  rw [hΨ_eq]
  exact ⟨hmj, Finset.card_image_le.trans (by omega),
    Finset.mem_image_of_mem (kunenPrefixTrace m) hγ⟩

private def kunenBaseFilter : Filter ℕ where
  sets := {Z : Set ℕ | {j : ℕ | (kunenFiber j \ Z).Infinite}.Finite}
  univ_sets := by simp
  sets_of_superset hA hAB := hA.subset fun j hj ↦ hj.mono (sdiff_subset_sdiff_right hAB)
  inter_sets {A B} hA hB := by
    refine (hA.union hB).subset fun j (hj : (kunenFiber j \ (A ∩ B)).Infinite) ↦ ?_
    have hEq : kunenFiber j \ (A ∩ B) = (kunenFiber j \ A) ∪ (kunenFiber j \ B) := by
      ext x; simp only [mem_sdiff, mem_inter_iff, mem_union]; tauto
    rwa [hEq, Set.infinite_union] at hj

private lemma mem_kunenBaseFilter_iff {Z : Set ℕ} :
    Z ∈ kunenBaseFilter ↔ {j : ℕ | (kunenFiber j \ Z).Infinite}.Finite := Iff.rfl

private lemma kunenBaseFilter_le_cofinite : kunenBaseFilter ≤ Filter.cofinite := fun _ hZ ↦
  finite_empty.subset fun _ hj ↦ hj ((Filter.mem_cofinite.mp hZ).subset fun _ hx ↦ hx.2)

private lemma compl_kunenFiber_mem_kunenBaseFilter (k : ℕ) : (kunenFiber k)ᶜ ∈ kunenBaseFilter := by
  rw [mem_kunenBaseFilter_iff]
  refine (finite_singleton k).subset fun j (hj : (kunenFiber j \ (kunenFiber k)ᶜ).Infinite) ↦ ?_
  rw [mem_singleton_iff]
  by_contra hjk
  refine hj (finite_empty.subset fun x ⟨hxj, hxk⟩ ↦ ?_)
  rw [mem_compl_iff, Classical.not_not] at hxk
  exact hjk (hxj.symm.trans hxk)

private lemma compl_mem_kunenBaseFilter_of_forall_sdiff_finite {Y : Set ℕ}
    (hY : ∀ k : ℕ, (Y \ (kunenFiber k)ᶜ).Finite) : Yᶜ ∈ kunenBaseFilter := by
  rw [mem_kunenBaseFilter_iff]
  refine finite_empty.subset fun j (hj : (kunenFiber j \ Yᶜ).Infinite) ↦
    hj ((hY j).subset fun x ⟨hxj, hxY⟩ ↦ ?_)
  rw [mem_compl_iff, Classical.not_not] at hxY
  exact ⟨hxY, fun hnot ↦ hnot hxj⟩

private def IsKunenCompatible (F : Filter ℕ) (I : Set (Set ℕ)) : Prop :=
  ∀ X ∈ F, ∀ (S : Finset (Set ℕ)), (S : Set (Set ℕ)) ⊆ I →
    ∀ H : Set ℕ → Finset (Set ℕ), (X ∩ kunenAtom S H).Infinite

private lemma isKunenCompatible_kunenBaseFilter : IsKunenCompatible kunenBaseFilter Set.univ := by
  intro X hX S _ H
  rw [mem_kunenBaseFilter_iff] at hX
  have hnot_univ : {j : ℕ | (kunenFiber j \ X).Infinite} ≠ Set.univ :=
    fun hEq ↦ Set.infinite_univ (hEq ▸ hX)
  obtain ⟨j₀, hj₀⟩ := nonempty_compl.mpr hnot_univ
  refine ((infinite_kunenFiber_inter_kunenAtom j₀ S H).sdiff (not_infinite.mp hj₀)).mono ?_
  rintro x ⟨⟨hxP, hxA⟩, hxnot⟩
  exact ⟨by_contra fun hxX ↦ hxnot ⟨hxP, hxX⟩, hxA⟩

private lemma kunen_single_set_step {F : Filter ℕ} {I : Set (Set ℕ)}
    (hcompat : IsKunenCompatible F I) (Y : Set ℕ) :
    ∃ (G : Set (Set ℕ)) (D : Finset (Set ℕ)),
      (Y ∈ F ⊓ Filter.generate G ∨ Yᶜ ∈ F ⊓ Filter.generate G) ∧
      IsKunenCompatible (F ⊓ Filter.generate G) (I \ (D : Set (Set ℕ))) := by
  classical
  by_cases hall : IsKunenCompatible (F ⊓ Filter.generate {Y}) I
  · exact ⟨{Y}, ∅, Or.inl (Filter.mem_inf_of_right (Filter.mem_generate_of_mem rfl)),
      by simpa using hall⟩
  · dsimp only [IsKunenCompatible] at hall
    push Not at hall
    rcases hall with ⟨W₀, hW₀, S₀, hS₀I, H₀, hfin₀⟩
    rcases Filter.mem_inf_iff.mp hW₀ with ⟨X₀, hX₀F, T₀, hT₀, rfl⟩
    have hYT₀ : Y ⊆ T₀ := by rwa [Filter.generate_singleton] at hT₀
    have hY_sub : X₀ ∩ Y ⊆ X₀ ∩ T₀ := inter_subset_inter_right X₀ hYT₀
    let K₀ : Set ℕ := (X₀ ∩ Y) ∩ kunenAtom S₀ H₀
    have hK₀_fin : K₀.Finite := hfin₀.subset (inter_subset_inter_left _ hY_sub)
    let Z : Set ℕ := (X₀ ∩ kunenAtom S₀ H₀) \ K₀
    have hZYc : Z ⊆ Yᶜ := fun x ⟨⟨hxX₀, hxA₀⟩, hxnotK⟩ hxY ↦ hxnotK ⟨⟨hxX₀, hxY⟩, hxA₀⟩
    refine ⟨{Z}, S₀, Or.inr (Filter.mem_inf_of_right
      (Filter.mem_of_superset (Filter.mem_generate_of_mem rfl) hZYc)), fun W hW S hSI H ↦ ?_⟩
    rcases Filter.mem_inf_iff.mp hW with ⟨X, hXF, T, hT, rfl⟩
    have hZT : Z ⊆ T := by rwa [Filter.generate_singleton] at hT
    have hdisj : Disjoint S₀ S := Finset.disjoint_right.mpr fun ξ hξS hξS₀ ↦ (hSI hξS).2 hξS₀
    obtain ⟨H₁₂, hH₁₂⟩ := kunenAtom_union_disjoint hdisj H₀ H
    have hSU_sub : ((S₀ ∪ S : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ I := by
      rw [Finset.coe_union]; exact union_subset hS₀I (hSI.trans Set.sdiff_subset)
    have hinf := hcompat (X ∩ X₀) (Filter.inter_mem hXF hX₀F) (S₀ ∪ S) hSU_sub H₁₂
    rw [hH₁₂] at hinf
    refine (hinf.sdiff hK₀_fin).mono ?_
    rintro x ⟨⟨⟨hxX, hxX₀⟩, hxA₀, hxA⟩, hxnotK⟩
    exact ⟨⟨hxX, hZT ⟨⟨hxX₀, hxA₀⟩, hxnotK⟩⟩, hxA⟩

private def kunenShrunkSeq (A : ℕ → Set ℕ) (n : ℕ) : Set ℕ := (⋂ k ≤ n, A k) ∩ Set.Ici n

private def kunenDiagSet (A : ℕ → Set ℕ) (ξ γ : Set ℕ) : Set ℕ :=
  ⋃ n : ℕ, (kunenShrunkSeq A n \ kunenShrunkSeq A (n + 1)) ∩ kunenLinkedSet ξ (n + 1) γ

private lemma kunen_ok_step {F : Filter ℕ} {I : Set (Set ℕ)}
    (hcof : F ≤ Filter.cofinite) (hcompat : IsKunenCompatible F I)
    {ξ : Set ℕ} (hξ : ξ ∈ I) {A : ℕ → Set ℕ} (hAF : ∀ n : ℕ, A n ∈ F) :
    let B : Set ℕ → Set ℕ := kunenDiagSet A ξ
    (∀ γ : Set ℕ, B γ ∈ F ⊓ Filter.generate (Set.range B)) ∧
      (∀ (H : Finset (Set ℕ)) (n : ℕ), n < H.card → ((⋂ γ ∈ H, B γ) \ A n).Finite) ∧
      IsKunenCompatible (F ⊓ Filter.generate (Set.range B)) (I \ ({ξ} : Set (Set ℕ))) := by
  classical
  intro B
  let A' : ℕ → Set ℕ := kunenShrunkSeq A
  have hA'F : ∀ n : ℕ, A' n ∈ F := fun n ↦
    Filter.inter_mem ((Filter.biInter_mem (finite_le_nat n)).mpr fun k _ ↦ hAF k)
      (hcof (Filter.mem_cofinite.mpr (by rw [compl_Ici]; exact finite_lt_nat n)))
  have hA'_anti : Antitone A' := fun m n hmn x ⟨hx₁, hx₂⟩ ↦
    ⟨mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx₁ k (hk.trans hmn), hmn.trans hx₂⟩
  have hA'_sub : ∀ n : ℕ, A' n ⊆ A n := fun n x ⟨hx, _⟩ ↦ mem_iInter₂.mp hx n le_rfl
  have hA'_notMem_self : ∀ x : ℕ, x ∉ A' (x + 1) := fun x ⟨_, hx⟩ ↦
    Nat.not_le_of_gt (Nat.lt_succ_self x) hx
  refine ⟨fun γ ↦ Filter.mem_inf_of_right (Filter.mem_generate_of_mem (Set.mem_range_self γ)),
    fun H n hn ↦ ?_, fun W hW S hSI H ↦ ?_⟩
  · have hsub : (⋂ γ ∈ H, B γ) \ A n ⊆
        ⋃ r ∈ Finset.range n, (⋂ γ ∈ H, kunenLinkedSet ξ (r + 1) γ) := by
      intro x ⟨hxB, hxnotA⟩
      have hxnotA' : x ∉ A' n := fun hxA' ↦ hxnotA (hA'_sub n hxA')
      obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hn)
      rcases mem_iUnion.mp (mem_iInter₂.mp hxB γ₀ hγ₀) with ⟨r, ⟨hxr, hxr1⟩, -⟩
      have hr_lt : r < n := by by_contra! hnr; exact hxnotA' (hA'_anti hnr hxr)
      refine mem_biUnion (Finset.mem_range.mpr hr_lt) (mem_iInter₂.mpr fun γ hγ ↦ ?_)
      rcases mem_iUnion.mp (mem_iInter₂.mp hxB γ hγ) with ⟨s, ⟨hxs, hxs1⟩, hxE⟩
      have hrs : s = r := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hxs1 (hA'_anti (Nat.succ_le_of_lt hlt) hxr)
        · exact hxr1 (hA'_anti (Nat.succ_le_of_lt hgt) hxs)
      exact hrs ▸ hxE
    refine ((Finset.range n).finite_toSet.biUnion fun r hr ↦ ?_).subset hsub
    have hr_lt : r < n := Finset.mem_range.mp hr
    exact finite_biInter_kunenLinkedSet ξ (r + 1) (by omega)
  · rcases Filter.mem_inf_iff.mp hW with ⟨X, hXF, T, hTB, rfl⟩
    rcases Filter.mem_generate_iff.mp hTB with ⟨u, hu_sub, hu_fin, huT⟩
    choose idx hidx using fun b : u ↦ hu_sub b.property
    have : Fintype u := hu_fin.fintype
    let H₀ : Finset (Set ℕ) := Finset.univ.image idx
    have hinterB_sub_T : (⋂ γ ∈ H₀, B γ) ⊆ T := fun x hx ↦
      huT (mem_sInter.mpr fun b hb ↦ by
        let bSub : u := ⟨b, hb⟩
        simpa [hidx bSub] using
          mem_iInter₂.mp hx (idx bSub) (Finset.mem_image_of_mem idx (Finset.mem_univ bSub)))
    rcases H₀.eq_empty_or_nonempty with hH₀_emp | hH₀_ne
    · have hT_univ : T = Set.univ := eq_univ_of_forall fun x ↦ hinterB_sub_T (by simp [hH₀_emp])
      simpa [hT_univ] using hcompat X hXF S (hSI.trans Set.sdiff_subset) H
    · let m : ℕ := H₀.card - 1
      have hinc : A' m ∩ kunenAtom {ξ} (fun _ ↦ H₀) ⊆ ⋂ γ ∈ H₀, B γ := by
        intro x ⟨hxA'm, hxAtom⟩
        have hex_r : ∃ r : ℕ, x ∉ A' (r + 1) := ⟨x, hA'_notMem_self x⟩
        let r : ℕ := Nat.find hex_r
        have hnot_succ : x ∉ A' (r + 1) := Nat.find_spec hex_r
        have hxr : x ∈ A' r := by
          cases hr_eq : r with
          | zero => exact hA'_anti (Nat.zero_le m) hxA'm
          | succ d =>
            have hr_def : Nat.find hex_r = d + 1 := hr_eq
            exact Classical.not_not.mp (Nat.find_min hex_r (by omega : d < Nat.find hex_r))
        have hmr : m ≤ r := by
          by_contra! hrm; exact hnot_succ (hA'_anti (Nat.succ_le_of_lt hrm) hxA'm)
        refine mem_iInter₂.mpr fun γ hγ ↦ mem_iUnion.mpr ⟨r, ⟨hxr, hnot_succ⟩, ?_⟩
        simp only [kunenAtom, Finset.mem_singleton, mem_iInter, mem_Ici] at hxAtom
        exact hxAtom ξ rfl r hmr γ hγ
      have hdisj : Disjoint ({ξ} : Finset (Set ℕ)) S :=
        Finset.disjoint_singleton_left.mpr fun hξS ↦ (hSI hξS).2 rfl
      obtain ⟨H₁₂, hH₁₂⟩ := kunenAtom_union_disjoint hdisj (fun _ ↦ H₀) H
      have hSU_sub : (({ξ} ∪ S : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ I := by
        rw [Finset.coe_union, Finset.coe_singleton]
        exact union_subset (singleton_subset_iff.mpr hξ) (hSI.trans Set.sdiff_subset)
      have hinf := hcompat (X ∩ A' m) (Filter.inter_mem hXF (hA'F m)) ({ξ} ∪ S) hSU_sub H₁₂
      rw [hH₁₂] at hinf
      refine hinf.mono ?_
      rintro x ⟨⟨hxX, hxA'⟩, hx₀, hxS⟩
      exact ⟨⟨hxX, hinterB_sub_T (hinc ⟨hxA', hx₀⟩)⟩, hxS⟩

private lemma card_sub_lt_continuum (b : (𝔠 : Cardinal.{0}).ord.ToType) :
    #{s : (𝔠 : Cardinal.{0}).ord.ToType // s < b} < 𝔠 := by
  let o : Ordinal.{0} := (Ordinal.ToType.mk.symm b).val
  have ho : o < (𝔠 : Cardinal.{0}).ord := (Ordinal.ToType.mk.symm b).property
  have hcard : o.card < 𝔠 := Cardinal.lt_ord.mp ho
  have heq : #{s : (𝔠 : Cardinal.{0}).ord.ToType // s < b} = #o.ToType := Cardinal.mk_congr
    { toFun := fun x ↦ Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.val).val,
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.property⟩
      invFun := fun y ↦ ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).val,
        (Ordinal.ToType.mk.symm y).property.trans ho⟩, by
        rw [← Ordinal.ToType.mk.apply_symm_apply b, Ordinal.ToType.mk.lt_iff_lt]
        exact (Ordinal.ToType.mk.symm y).property⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by simp }
  simpa [Cardinal.mk_toType, heq] using hcard

private lemma nonempty_compl_iUnion_finset_of_card_lt {I : Type} (hI : #I < 𝔠)
    (D : I → Finset (Set ℕ)) : (⋃ i : I, (D i : Set (Set ℕ)))ᶜ.Nonempty := by
  by_contra hempty
  rw [Set.nonempty_compl, Classical.not_not] at hempty
  have hsurj : Surjective (fun p : Σ i : I, D i ↦ (p.2 : Set ℕ)) := fun X ↦ by
    rcases mem_iUnion.mp (hempty ▸ mem_univ X) with ⟨i, hi⟩
    exact ⟨⟨i, ⟨X, hi⟩⟩, rfl⟩
  have h1 : #(Set ℕ) ≤ #(Σ i : I, D i) := Cardinal.mk_le_of_surjective hsurj
  have h2 : #(Σ i : I, D i) ≤ max #I ℵ₀ := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun i : I ↦ #(D i)) ≤ Cardinal.sum (fun _ : I ↦ (ℵ₀ : Cardinal.{0})) :=
        Cardinal.sum_le_sum _ _ fun _ ↦ (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le
      _ = #I * ℵ₀ := Cardinal.sum_const' I ℵ₀
      _ ≤ max #I ℵ₀ * max #I ℵ₀ := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = max #I ℵ₀ := Cardinal.mul_eq_self (le_max_right #I ℵ₀)
  have hlt : max #I ℵ₀ < 𝔠 := max_lt hI Cardinal.aleph0_lt_continuum
  have hc : #(Set ℕ) = 𝔠 := by simp
  exact not_lt_of_ge (h1.trans h2) (hc ▸ hlt)

private lemma exists_gt_of_seq_ord_continuum (β : ℕ → (𝔠 : Cardinal.{0}).ord.ToType) :
    ∃ b : (𝔠 : Cardinal.{0}).ord.ToType, ∀ n : ℕ, β n < b := by
  have hcof : #ℕ < (𝔠 : Cardinal.{0}).ord.cof := by
    rw [Cardinal.mk_nat, ← Cardinal.two_power_aleph0]
    exact Cardinal.lt_cof_ord_power le_rfl one_lt_two
  let f : ℕ → Ordinal.{0} := fun n ↦ (Ordinal.ToType.mk.symm (β n)).val
  have hsup : ⨆ n : ℕ, f n + 1 < (𝔠 : Cardinal.{0}).ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hcof fun n ↦ (Ordinal.ToType.mk.symm (β n)).property
  refine ⟨Ordinal.ToType.mk ⟨_, hsup⟩, fun n ↦ ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Subtype.coe_lt_coe.mp
    ((Order.lt_add_one_iff.mpr le_rfl).trans_le (le_ciSup Ordinal.bddAbove_of_small n))

end KunenLinkedSystem

section KunenTransfinite

private abbrev KunenStageIdx : Type := (𝔠 : Cardinal.{0}).ord.ToType

private abbrev KunenTask : Type := Set ℕ ⊕ ((ℕ → Set ℕ) × KunenStageIdx)

private noncomputable def kunenStep (taskEquiv : KunenStageIdx ≃ KunenTask) (t : KunenStageIdx)
    (rec : ∀ s < t, Set (Set ℕ) × Finset (Set ℕ)) : Set (Set ℕ) × Finset (Set ℕ) := by
  classical
  let Gprev : Set (Set ℕ) := ⋃ s : {s : KunenStageIdx // s < t}, (rec s.val s.property).1
  let Fprev : Filter ℕ := kunenBaseFilter ⊓ Filter.generate Gprev
  let Iprev : Set (Set ℕ) :=
    (⋃ s : {s : KunenStageIdx // s < t}, ((rec s.val s.property).2 : Set (Set ℕ)))ᶜ
  exact
    if hcompat : IsKunenCompatible Fprev Iprev then
      match taskEquiv t with
      | Sum.inl Y =>
        let hs := kunen_single_set_step hcompat Y
        (hs.choose, hs.choose_spec.choose)
      | Sum.inr (A, _) =>
        if ∀ n : ℕ, A n ∈ Fprev then
          let hne : Iprev.Nonempty :=
            nonempty_compl_iUnion_finset_of_card_lt (card_sub_lt_continuum t)
              (fun s : {s : KunenStageIdx // s < t} ↦ (rec s.val s.property).2)
          let ξ : Set ℕ := hne.some
          (Set.range (kunenDiagSet A ξ), {ξ})
        else (∅, ∅)
    else (∅, ∅)

private noncomputable def kunenStage (taskEquiv : KunenStageIdx ≃ KunenTask) :
    KunenStageIdx → Set (Set ℕ) × Finset (Set ℕ) :=
  WellFounded.fix
    (IsWellOrder.wf : WellFounded (· < · : KunenStageIdx → KunenStageIdx → Prop))
    (kunenStep taskEquiv)

private def kunenFilterLt (stage : KunenStageIdx → Set (Set ℕ) × Finset (Set ℕ))
    (t : KunenStageIdx) : Filter ℕ :=
  kunenBaseFilter ⊓ Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1)

private def kunenUnusedLt (stage : KunenStageIdx → Set (Set ℕ) × Finset (Set ℕ))
    (t : KunenStageIdx) : Set (Set ℕ) :=
  (⋃ s : {s : KunenStageIdx // s < t}, ((stage s.val).2 : Set (Set ℕ)))ᶜ

private lemma isKunenCompatible_kunenStage (taskEquiv : KunenStageIdx ≃ KunenTask)
    (t : KunenStageIdx) :
    let stage := kunenStage taskEquiv
    IsKunenCompatible (kunenFilterLt stage t) (kunenUnusedLt stage t) ∧
      IsKunenCompatible (kunenFilterLt stage t ⊓ Filter.generate (stage t).1)
        (kunenUnusedLt stage t \ ((stage t).2 : Set (Set ℕ))) := by
  classical
  let stage := kunenStage taskEquiv
  have hstage_eq : ∀ r : KunenStageIdx, stage r = kunenStep taskEquiv r (fun s _ ↦ stage s) :=
    WellFounded.fix_eq
      (IsWellOrder.wf : WellFounded (· < · : KunenStageIdx → KunenStageIdx → Prop))
      (kunenStep taskEquiv)
  refine (IsWellOrder.wf : WellFounded (· < · : KunenStageIdx → KunenStageIdx → Prop)).induction
    (C := fun t ↦
      IsKunenCompatible (kunenFilterLt stage t) (kunenUnusedLt stage t) ∧
        IsKunenCompatible (kunenFilterLt stage t ⊓ Filter.generate (stage t).1)
          (kunenUnusedLt stage t \ ((stage t).2 : Set (Set ℕ)))) t fun t ih ↦ ?_
  have hlt_compat : IsKunenCompatible (kunenFilterLt stage t) (kunenUnusedLt stage t) := by
    intro W hW S hSI H
    rw [kunenFilterLt, Filter.mem_inf_iff] at hW
    rcases hW with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
    rcases Filter.mem_generate_iff.mp hT₀ with ⟨u, hu_sub, hu_fin, huT⟩
    let uF : Finset (Set ℕ) := hu_fin.toFinset
    rcases uF.eq_empty_or_nonempty with hu_emp | ⟨Z₀, hZ₀⟩
    · have hu_empty : u = ∅ := by
        ext Z; simpa [uF, hu_emp] using (hu_fin.mem_toFinset (a := Z)).symm
      have hT₀_univ : T₀ = Set.univ := eq_univ_of_forall fun x ↦ huT (by simp [hu_empty])
      simpa [hT₀_univ] using isKunenCompatible_kunenBaseFilter X₀ hX₀ S (subset_univ _) H
    · choose s_of hs_of using fun Z : uF ↦ mem_iUnion.mp (hu_sub
        (hu_fin.mem_toFinset.mp Z.property))
      let img : Finset {s : KunenStageIdx // s < t} := Finset.univ.image s_of
      have himg_ne : img.Nonempty :=
        ⟨s_of ⟨Z₀, hZ₀⟩, Finset.mem_image_of_mem s_of (Finset.mem_univ _)⟩
      let r : {s : KunenStageIdx // s < t} := img.max' himg_ne
      have hu_le_r : u ⊆ (⋃ s : {s : KunenStageIdx // s < r.val}, (stage s.val).1) ∪
          (stage r.val).1 := by
        intro Z hZu
        let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
        have hs_le : s_of Zsub ≤ r :=
          img.le_max' (s_of Zsub) (Finset.mem_image_of_mem s_of (Finset.mem_univ Zsub))
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hs_le) with hlt | hEq
        · exact Or.inl (mem_iUnion.mpr ⟨⟨(s_of Zsub).val, hlt⟩, hs_of Zsub⟩)
        · exact Or.inr (hEq ▸ hs_of Zsub)
      have hT₀_mem : T₀ ∈ Filter.generate (⋃ s : {s : KunenStageIdx // s < r.val},
          (stage s.val).1) ⊓
          Filter.generate (stage r.val).1 := by
        rw [← Filter.generate_union]
        exact Filter.mem_generate_iff.mpr ⟨u, hu_le_r, hu_fin, huT⟩
      have hW_r : X₀ ∩ T₀ ∈ kunenFilterLt stage r.val ⊓ Filter.generate (stage r.val).1 := by
        rw [kunenFilterLt, inf_assoc]; exact Filter.inter_mem_inf hX₀ hT₀_mem
      have hSI_r : (S : Set (Set ℕ)) ⊆ kunenUnusedLt stage r.val \ ((stage r.val).2 : Set
          (Set ℕ)) := by
        refine hSI.trans fun ξ hξ ↦ ⟨fun hmem ↦ hξ ?_, fun hmem ↦ hξ (mem_iUnion.mpr ⟨r, hmem⟩)⟩
        rcases mem_iUnion.mp hmem with ⟨q, hq⟩
        exact mem_iUnion.mpr ⟨⟨q.val, q.property.trans r.property⟩, hq⟩
      exact (ih r.val r.property).2 (X₀ ∩ T₀) hW_r S hSI_r H
  refine ⟨hlt_compat, ?_⟩
  have hst : stage t = kunenStep taskEquiv t (fun s _ ↦ stage s) := hstage_eq t
  have hlt_c : IsKunenCompatible
      (kunenBaseFilter ⊓ Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1))
      (⋃ s : {s : KunenStageIdx // s < t}, ((stage s.val).2 : Set (Set ℕ)))ᶜ := hlt_compat
  dsimp only [kunenStep] at hst
  rw [dite_eq_left hlt_c] at hst
  cases htask : taskEquiv t with
  | inl Y =>
    rw [htask] at hst; dsimp only at hst
    let hs := kunen_single_set_step hlt_c Y
    rw [congrArg Prod.fst hst, congrArg Prod.snd hst]
    exact hs.choose_spec.choose_spec.2
  | inr p =>
    rcases p with ⟨A, η⟩
    rw [htask] at hst; dsimp only at hst
    by_cases hA : ∀ n : ℕ, A n ∈ kunenFilterLt stage t
    · have hA' : ∀ n : ℕ, A n ∈ kunenBaseFilter ⊓
          Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1) := hA
      rw [ite_eq_left hA'] at hst
      let hne : (kunenUnusedLt stage t).Nonempty :=
        nonempty_compl_iUnion_finset_of_card_lt (card_sub_lt_continuum t)
          (fun s : {s : KunenStageIdx // s < t} ↦ (stage s.val).2)
      have h_ok := kunen_ok_step (inf_le_left.trans kunenBaseFilter_le_cofinite)
        hlt_compat hne.some_mem hA
      rw [congrArg Prod.fst hst, congrArg Prod.snd hst, Finset.coe_singleton]
      exact h_ok.2.2
    · have hA' : ¬ ∀ n : ℕ, A n ∈ kunenBaseFilter ⊓
          Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1) := hA
      rw [ite_eq_right hA'] at hst
      rw [congrArg Prod.fst hst, congrArg Prod.snd hst]
      simpa [Filter.generate_empty] using hlt_compat

/-- **Kunen's Theorem** in $\mathrm{ZFC}$: there exists an ultrafilter $U$ on $\mathbb{N}$ that is
$\mathfrak{c}$-OK and not a $p$-point. -/
theorem exists_isContinuumOK_and_not_isPPoint :
    ∃ U : Ultrafilter ℕ, U.IsContinuumOK ∧ ¬ U.IsPPoint := by
  classical
  have hcard_task : #KunenTask = #KunenStageIdx := by
    have hseq : #(ℕ → Set ℕ) = 𝔠 := by simp [← Cardinal.two_power_aleph0, ← Cardinal.power_mul]
    simp [KunenTask, KunenStageIdx, hseq,
      Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_continuum),
      Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)]
  obtain ⟨taskEquiv⟩ : Nonempty (KunenStageIdx ≃ KunenTask) := Cardinal.eq.mp hcard_task.symm
  let stage := kunenStage taskEquiv
  have hstage_eq : ∀ t : KunenStageIdx, stage t = kunenStep taskEquiv t (fun s _ ↦ stage s) :=
    WellFounded.fix_eq
      (IsWellOrder.wf : WellFounded (· < · : KunenStageIdx → KunenStageIdx → Prop))
      (kunenStep taskEquiv)
  let Fall : Filter ℕ := kunenBaseFilter ⊓ Filter.generate (⋃ t : KunenStageIdx, (stage t).1)
  have hFall_sub_lt : ∀ W ∈ Fall, ∃ b : KunenStageIdx, W ∈ kunenFilterLt stage b := by
    intro W hW
    rcases Filter.mem_inf_iff.mp hW with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
    rcases Filter.mem_generate_iff.mp hT₀ with ⟨u, hu_sub, hu_fin, huT⟩
    let uF : Finset (Set ℕ) := hu_fin.toFinset
    choose t_of ht_of using fun Z : uF ↦ mem_iUnion.mp (hu_sub (hu_fin.mem_toFinset.mp Z.property))
    have : Infinite KunenStageIdx := Cardinal.infinite_iff.mpr (by
      rw [Cardinal.mk_ord_toType]; exact le_of_lt Cardinal.aleph0_lt_continuum)
    obtain ⟨t₀⟩ : Nonempty KunenStageIdx := inferInstance
    let all_t : Finset KunenStageIdx := insert t₀ (Finset.univ.image t_of)
    let tmax : KunenStageIdx := all_t.max' (Finset.insert_nonempty _ _)
    obtain ⟨b, hb_gt⟩ := exists_gt_of_seq_ord_continuum (fun _ ↦ tmax)
    have hu_lt_b : u ⊆ ⋃ s : {s : KunenStageIdx // s < b}, (stage s.val).1 := fun Z hZu ↦ by
      let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
      have ht_le : t_of Zsub ≤ tmax := all_t.le_max' (t_of Zsub)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t_of (Finset.mem_univ Zsub)))
      exact mem_iUnion.mpr ⟨⟨t_of Zsub, lt_of_le_of_lt ht_le (hb_gt 0)⟩, ht_of Zsub⟩
    exact ⟨b, Filter.inter_mem_inf hX₀ (Filter.mem_generate_iff.mpr ⟨u, hu_lt_b, hu_fin, huT⟩)⟩
  have hFall_empty_notMem : (∅ : Set ℕ) ∉ Fall := fun hemp ↦ by
    obtain ⟨b, hb⟩ := hFall_sub_lt ∅ hemp
    have hinf := (isKunenCompatible_kunenStage taskEquiv b).1 ∅ hb ∅ (by simp) (fun _ ↦ ∅)
    simp at hinf
  have hF_le_ge_Fall : ∀ t : KunenStageIdx,
      Fall ≤ kunenFilterLt stage t ⊓ Filter.generate (stage t).1 := fun t ↦ by
    rw [kunenFilterLt, inf_assoc, ← Filter.generate_union]
    refine inf_le_inf_left kunenBaseFilter (Filter.le_generate_iff.mpr ?_)
    rintro X (hXlt | hXeq)
    · rcases mem_iUnion.mp hXlt with ⟨s, hs⟩
      exact Filter.mem_generate_of_mem (mem_iUnion.mpr ⟨s.val, hs⟩)
    · exact Filter.mem_generate_of_mem (mem_iUnion.mpr ⟨t, hXeq⟩)
  have hFall_ultra : ∀ Y : Set ℕ, Y ∈ Fall ∨ Yᶜ ∈ Fall := fun Y ↦ by
    let t : KunenStageIdx := taskEquiv.symm (Sum.inl Y)
    have hst : stage t = kunenStep taskEquiv t (fun s _ ↦ stage s) := hstage_eq t
    have hlt_c : IsKunenCompatible
        (kunenBaseFilter ⊓ Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1))
        (⋃ s : {s : KunenStageIdx // s < t}, ((stage s.val).2 : Set (Set ℕ)))ᶜ :=
      (isKunenCompatible_kunenStage taskEquiv t).1
    dsimp only [kunenStep] at hst
    rw [dite_eq_left hlt_c, taskEquiv.apply_symm_apply] at hst
    dsimp only at hst
    let hs := kunen_single_set_step hlt_c Y
    have hor : Y ∈ kunenFilterLt stage t ⊓ Filter.generate (stage t).1 ∨
        Yᶜ ∈ kunenFilterLt stage t ⊓ Filter.generate (stage t).1 := by
      rw [congrArg Prod.fst hst]; exact hs.choose_spec.choose_spec.1
    exact hor.imp (fun h ↦ hF_le_ge_Fall t h) (fun h ↦ hF_le_ge_Fall t h)
  let U : Ultrafilter ℕ := Ultrafilter.ofComplNotMemIff Fall fun Y ↦
    ⟨fun hYc ↦ (hFall_ultra Y).resolve_right hYc,
      fun hY hYc ↦ hFall_empty_notMem (Set.inter_compl_self Y ▸ Filter.inter_mem hY hYc)⟩
  have hU_le_base : (U : Filter ℕ) ≤ kunenBaseFilter := inf_le_left
  have hU_free : U.IsFree := (isFree_iff U).mpr (hU_le_base.trans kunenBaseFilter_le_cofinite)
  have hU_not_pPoint : ¬ U.IsPPoint := fun hp ↦ by
    have hmem : ∀ k : ℕ, (kunenFiber k)ᶜ ∈ U :=
      fun k ↦ hU_le_base (compl_kunenFiber_mem_kunenBaseFilter k)
    obtain ⟨Y, hYU, hfin⟩ :=
      Filter.hasCountablePseudointersections_iff.mp hp.hasCountablePseudointersections _ hmem
    have hYcU : Yᶜ ∈ U := hU_le_base (compl_mem_kunenBaseFilter_of_forall_sdiff_finite hfin)
    exact U.empty_notMem (Set.inter_compl_self Y ▸ Filter.inter_mem hYU hYcU)
  have hU_OK : U.IsContinuumOK := by
    rw [isContinuumOK_iff, isKappaOK_iff_exists_type]
    refine ⟨hU_free, fun A hAU ↦ ?_⟩
    choose β hβ using fun n ↦ hFall_sub_lt (A n) (hAU n)
    obtain ⟨b, hb⟩ := exists_gt_of_seq_ord_continuum β
    have hex_η : ∃ η : KunenStageIdx, b ≤ taskEquiv.symm (Sum.inr (A, η)) := by
      by_contra! hall_lt
      let emb : KunenStageIdx → {s : KunenStageIdx // s < b} :=
        fun η ↦ ⟨taskEquiv.symm (Sum.inr (A, η)), hall_lt η⟩
      have hinj : Injective emb := fun η₁ η₂ hEq ↦
        (Prod.mk.inj (Sum.inr.inj (taskEquiv.symm.injective (congrArg Subtype.val hEq)))).2
      have hle : #KunenStageIdx ≤ #{s : KunenStageIdx // s < b} := Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_ord_toType] at hle
      exact not_lt_of_ge hle (card_sub_lt_continuum b)
    obtain ⟨η, hη⟩ := hex_η
    let t : KunenStageIdx := taskEquiv.symm (Sum.inr (A, η))
    have hA_lt_t : ∀ n : ℕ, A n ∈ kunenFilterLt stage t := fun n ↦ by
      have hβt : β n < t := lt_of_lt_of_le (hb n) hη
      have hle_filt : kunenFilterLt stage t ≤ kunenFilterLt stage (β n) :=
        inf_le_inf_left kunenBaseFilter (Filter.le_generate_iff.mpr fun Z hZ ↦ by
          rcases mem_iUnion.mp hZ with ⟨s, hs⟩
          exact Filter.mem_generate_of_mem (mem_iUnion.mpr ⟨⟨s.val, s.property.trans hβt⟩, hs⟩))
      exact hle_filt (hβ n)
    have hst : stage t = kunenStep taskEquiv t (fun s _ ↦ stage s) := hstage_eq t
    have hlt_c : IsKunenCompatible
        (kunenBaseFilter ⊓ Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1))
        (⋃ s : {s : KunenStageIdx // s < t}, ((stage s.val).2 : Set (Set ℕ)))ᶜ :=
      (isKunenCompatible_kunenStage taskEquiv t).1
    have hA_c : ∀ n : ℕ, A n ∈ kunenBaseFilter ⊓
        Filter.generate (⋃ s : {s : KunenStageIdx // s < t}, (stage s.val).1) := hA_lt_t
    dsimp only [kunenStep] at hst
    rw [dite_eq_left hlt_c, taskEquiv.apply_symm_apply] at hst
    dsimp only at hst
    rw [ite_eq_left hA_c] at hst
    let hne : (kunenUnusedLt stage t).Nonempty :=
      nonempty_compl_iUnion_finset_of_card_lt (card_sub_lt_continuum t)
        (fun s : {s : KunenStageIdx // s < t} ↦ (stage s.val).2)
    have h_ok := kunen_ok_step (inf_le_left.trans kunenBaseFilter_le_cofinite)
      hlt_c hne.some_mem hA_lt_t
    have hc : #(Set ℕ) = 𝔠 := by simp
    refine ⟨Set ℕ, kunenDiagSet A hne.some, hc, fun γ ↦ hF_le_ge_Fall t ?_, h_ok.2.1⟩
    rw [congrArg Prod.fst hst]; exact h_ok.1 γ
  exact ⟨U, hU_OK, hU_not_pPoint⟩

/-- Unconditional $\mathrm{ZFC}$ existence of a $\mathfrak{c}$-OK ultrafilter on $\mathbb{N}$. -/
theorem exists_isContinuumOK : ∃ U : Ultrafilter ℕ, U.IsContinuumOK :=
  let ⟨U, hOK, _⟩ := exists_isContinuumOK_and_not_isPPoint; ⟨U, hOK⟩

/-- Positive non-vacuity witness: `Ultrafilter.IsKappaOK` at $\mathfrak{c}$ holds on $\mathbb{N}$.
-/
theorem exists_isKappaOK_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ U.IsKappaOK (𝔠 : Cardinal.{0}) :=
  let ⟨U, hU⟩ := exists_isContinuumOK; ⟨ℕ, U, inferInstance, isContinuumOK_iff.mp hU⟩

/-- Negative non-tautology witness: `Ultrafilter.IsKappaOK` fails for `pure 0` on $\mathbb{N}$. -/
theorem exists_not_isKappaOK_nontrivial (κ : Cardinal) :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ ¬ U.IsKappaOK κ :=
  ⟨ℕ, pure 0, inferInstance, not_isKappaOK_pure 0 κ⟩

/-- Positive non-vacuity witness: `Ultrafilter.IsContinuumOK` holds on $\mathbb{N}$. -/
theorem exists_isContinuumOK_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ U.IsContinuumOK :=
  let ⟨U, hU⟩ := exists_isContinuumOK; ⟨ℕ, U, inferInstance, hU⟩

/-- Negative non-tautology witness: `Ultrafilter.IsContinuumOK` fails for `pure 0` on $\mathbb{N}$.
-/
theorem exists_not_isContinuumOK_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ ¬ U.IsContinuumOK :=
  ⟨ℕ, pure 0, inferInstance, not_isContinuumOK_pure 0⟩

end KunenTransfinite

end Ultrafilter
