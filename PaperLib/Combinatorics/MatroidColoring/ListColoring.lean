module

public import PaperLib.Combinatorics.Matroid.BasisExchange

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Matroid Coloring, List Coloring, Common Coloring, and Partition-Matroid Reductions

Proper colorings, chromatic numbers, list colorings, and list chromatic numbers for single
matroids and pairs of matroids on Mathlib's `Matroid α`, together with matroid reductions,
partition and unit-capacity partition matroids, the unit-capacity reduction theorem for finite
colorable partition matroids, and Galvin's list-coloring bridge.

## Main declarations
- Single-matroid: `IsColoring`, `Colorable`, `chromaticNumber`,
  `colorable_iff_exists_isColoring_coe`, `colorable_iff_exists_isColoring`,
  `Loopless.colorable_ncard`, `chromaticNumber_ne_top_iff_loopless`, `IsIso.colorable_iff`,
  `IsIso.chromaticNumber_eq`, `colorable_iff_forall_ncard_le_mul_rk`, `IsListColoring`,
  `IsListColorable`, `IsChoosable`, `listChromaticNumber`, `isChoosable_iff_le`,
  `IsChoosable.isListColorable_of_le`, `IsChoosable.colorable`,
  `chromaticNumber_le_listChromaticNumber`, `listChromaticNumber_le_iff_isChoosable`,
  `IsIso.isChoosable_iff`, `IsIso.listChromaticNumber_eq`, `Loopless.isChoosable_ncard`.
- Common & reductions: `IsCommonColoring`, `CommonColorable`, `commonChromaticNumber`,
  `IsCommonListColoring`, `IsCommonListColorable`, `IsCommonChoosable`,
  `commonListChromaticNumber`, `IsCommonChoosable.isCommonListColorable_of_le`,
  `commonListChromaticNumber_ne_top_iff`, `IsReduction`, `IsPartitionMatroid`,
  `IsUnitPartitionMatroid`, `IsPartitionMatroid.exists_isUnitPartitionMatroid_reduction`,
  `IsUnitPartitionMatroid.isCommonChoosable_of_colorable`,
  `IsUnitPartitionMatroid.commonListChromaticNumber_eq_commonChromaticNumber`,
  `IsUnitPartitionMatroid.commonListChromaticNumber_le_of_isReduction`.

## References

* Bence Garami, *A note on the list chromatic number of two matroids*, arXiv:2610.07318 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matroid

open Set Function

private lemma iInf_enat_le_iff_of_mono {P : ℕ → Prop}
    (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m) {k : ℕ} :
    (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≤ k ↔ P k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ biInf_le (fun m : ℕ ↦ (m : ℕ∞)) hk⟩
  have hex : ∃ m : ℕ, P m := by simpa using (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  rw [← ENat.natCast_sInf hex, Nat.cast_le] at h; exact hmono (Nat.sInf_mem hex) h

private lemma shrink_lists_of_le {α : Type*} (E : Set α) (L : α → Finset ℕ) (k : ℕ)
    (hL : ∀ e ∈ E, k ≤ (L e).card) :
    ∃ L' : α → Finset ℕ, (∀ e ∈ E, L' e ⊆ L e) ∧ (∀ e ∈ E, (L' e).card = k) := by
  classical
  have hex (e : α) : ∃ S ⊆ L e, e ∈ E → S.card = k := by
    by_cases he : e ∈ E
    · obtain ⟨S, hSL, hSc⟩ := Finset.exists_subset_card_eq (hL e he); exact ⟨S, hSL, fun _ ↦ hSc⟩
    · exact ⟨∅, Finset.empty_subset _, fun h ↦ (he h).elim⟩
  exact ⟨fun e ↦ (hex e).choose, fun e _ ↦ (hex e).choose_spec.1,
    fun e he ↦ (hex e).choose_spec.2 he⟩

private lemma exists_injOn_mem_of_card_ge {α : Type*} (S : Finset α) (L : α → Finset ℕ)
    (hL : ∀ e ∈ S, S.card ≤ (L e).card) :
    ∃ c : α → ℕ, (∀ e ∈ S, c e ∈ L e) ∧ Set.InjOn c (S : Set α) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert a s has ih =>
    obtain ⟨c', hc'm, hc'i⟩ := ih fun e he ↦
      (Finset.card_le_card (Finset.subset_insert a s)).trans (hL e (Finset.mem_insert_of_mem he))
    have hlt : (s.image c').card < (L a).card := by
      have h1 := Finset.card_image_le (f := c') (s := s)
      have h2 := Finset.card_insert_of_notMem has
      have h3 := hL a (Finset.mem_insert_self a s); omega
    obtain ⟨y, hy⟩ := Finset.nonempty_of_ne_empty fun hemp ↦
      hlt.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    obtain ⟨hyL, hyu⟩ := Finset.mem_sdiff.mp hy
    refine ⟨Function.update c' a y, fun e he ↦ (Finset.mem_insert.mp he).elim
      (fun h ↦ by simp [h, hyL]) fun h ↦ by
        simpa [show e ≠ a from fun h' ↦ has (h' ▸ h)] using hc'm e h, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | h₁ <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | h₂
    · rfl
    · simp only [Function.update_self, Function.update_of_ne
        (show e₂ ≠ e₁ from fun h ↦ has (h ▸ h₂))] at heq
      exact False.elim (hyu (heq ▸ Finset.mem_image_of_mem c' h₂))
    · simp only [Function.update_self, Function.update_of_ne
        (show e₁ ≠ e₂ from fun h ↦ has (h ▸ h₁))] at heq
      exact False.elim (hyu (heq.symm ▸ Finset.mem_image_of_mem c' h₁))
    · simp only [Function.update_of_ne (show e₁ ≠ a from fun h ↦ has (h ▸ h₁)),
        Function.update_of_ne (show e₂ ≠ a from fun h ↦ has (h ▸ h₂))] at heq
      exact hc'i h₁ h₂ heq

private lemma exists_list_pullback {α γ : Type*} [Nonempty γ] (E : Set α) (hE : E.Finite)
    (L : α → Finset γ) : ∃ (L' : α → Finset ℕ) (pull : (α → ℕ) → (α → γ)),
      (∀ e ∈ E, (L' e).card = (L e).card) ∧ ∀ c' : α → ℕ, (∀ e ∈ E, c' e ∈ L' e) →
        (∀ e ∈ E, pull c' e ∈ L e) ∧
        ∀ g : γ, ∃ g' : ℕ, {e ∈ E | pull c' e = g} ⊆ {e ∈ E | c' e = g'} := by
  classical
  let U : Finset γ := hE.toFinset.biUnion L
  let f : γ → ℕ := fun x ↦ if hx : x ∈ U then (U.equivFin ⟨x, hx⟩).val else 0
  have hfU : Set.InjOn f (U : Set γ) := fun x hx y hy hxy ↦ by
    simp only [f, Finset.mem_coe.mp hx, Finset.mem_coe.mp hy, ↓reduceDIte] at hxy
    exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext hxy))
  let L' : α → Finset ℕ := fun e ↦ (L e).image f
  let pull : (α → ℕ) → (α → γ) := fun c' e ↦ if he : e ∈ E then
    if h : c' e ∈ L' e then (Finset.mem_image.mp h).choose else Classical.arbitrary γ
    else Classical.arbitrary γ
  refine ⟨L', pull, fun e he ↦ Finset.card_image_of_injOn (hfU.mono fun _ hx ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, hE.mem_toFinset.mpr he, hx⟩)),
    fun c' hc' ↦ ⟨fun e he ↦ by simp only [pull, he, hc' e he, ↓reduceDIte]; exact
      (Finset.mem_image.mp (hc' e he)).choose_spec.1, fun g ↦ ⟨f g, fun e ⟨heE, heq⟩ ↦ by
      have hm : c' e ∈ L' e := hc' e heE
      have hv : pull c' e = (Finset.mem_image.mp hm).choose := by simp [pull, heE, hm]
      exact ⟨heE, by rw [← (Finset.mem_image.mp hm).choose_spec.2, ← hv, heq]⟩⟩⟩⟩

private lemma encard_iUnion_fin_le {α : Type*} {n : ℕ} {f : Fin n → Set α}
    (hf : ∀ i, (f i).encard ≤ 1) : (⋃ i, f i).encard ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (⋃ i : Fin (n + 1), f i) = f 0 ∪ ⋃ i : Fin n, f i.succ by
      ext x; simp [Fin.exists_fin_succ], Nat.cast_add, Nat.cast_one]
    exact (encard_union_le _ _).trans
      ((add_le_add (hf 0) (ih fun i ↦ hf i.succ)).trans_eq (add_comm _ _))

private lemma extend_fin_cover {α : Type*} {k m : ℕ} (hkm : k ≤ m) {E : Set α}
    {Is : Fin k → Set α} (hcov : ⋃ i, Is i = E) :
    (⋃ i : Fin m, if hi : i.val < k then Is ⟨i.val, hi⟩ else ∅) = E := by
  rw [← hcov]; ext e; simp only [mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, by simpa [j.isLt]
      using hj⟩⟩
  split_ifs at hi with hik; exacts [⟨⟨i.val, hik⟩, hi⟩, False.elim hi]

/-! ### 1. Single-Matroid Coloring and Chromatic Number -/
section SingleColoring
variable {α β γ δ : Type*} {M N : Matroid α} {c : α → γ} {k m : ℕ}

/-- A map `c : α → γ` is a *coloring* of `M` if every `{e ∈ M.E | c e = g}` is independent. -/
def IsColoring (M : Matroid α) (c : α → γ) : Prop := ∀ g : γ, M.Indep {e ∈ M.E | c e = g}

lemma isColoring_def (M : Matroid α) (c : α → γ) :
    M.IsColoring c ↔ ∀ g : γ, M.Indep {e ∈ M.E | c e = g} := Iff.rfl

theorem isColoring_iff {M : Matroid α} {c : α → γ} :
    M.IsColoring c ↔ ∀ g : γ, M.Indep {e ∈ M.E | c e = g} := Iff.rfl

/-- Every matroid admitting a coloring is loopless. -/
theorem IsColoring.loopless (hc : M.IsColoring c) : M.Loopless :=
  loopless_iff_forall_isNonloop.mpr fun e he ↦ (hc (c e)).isNonloop_of_mem ⟨he, rfl⟩

/-- Post-composing a coloring with an injective map preserves `Matroid.IsColoring`. -/
theorem IsColoring.comp_of_injective (hc : M.IsColoring c) {f : γ → δ} (hf : Injective f) :
    M.IsColoring (f ∘ c) := fun d ↦ by
  by_cases hne : ({e ∈ M.E | (f ∘ c) e = d} : Set α).Nonempty
  · obtain ⟨e₀, _, he₀⟩ := hne
    exact (hc (c e₀)).subset fun e ⟨heE, he⟩ ↦ ⟨heE, hf (he.trans he₀.symm)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact M.empty_indep

private lemma loopless_injOn_isColoring {M : Matroid α} [M.Loopless] {E : Set α}
    (hE : E = M.E) {c : α → ℕ} (hcinj : Set.InjOn c E) : M.IsColoring c := fun _ ↦
  subsingleton_indep (fun _ h₁ _ h₂ ↦ hcinj (hE ▸ h₁.1) (hE ▸ h₂.1) (h₁.2.trans h₂.2.symm))
    fun _ h ↦ h.1

/-- A matroid `M` is *`k`-colorable* if `M.E` is covered by `k` independent sets of `M`. -/
def Colorable (M : Matroid α) (k : ℕ) : Prop :=
  ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E

lemma colorable_def (M : Matroid α) (k : ℕ) :
    M.Colorable k ↔ ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E := Iff.rfl

theorem colorable_iff {M : Matroid α} {k : ℕ} :
    M.Colorable k ↔ ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E := Iff.rfl

/-- Equivalence between `M.Colorable k` and subtype colorings `M.E → Fin k` for all `k : ℕ`. -/
theorem colorable_iff_exists_isColoring_coe (M : Matroid α) (k : ℕ) :
    M.Colorable k ↔ ∃ c : M.E → Fin k, ∀ g, M.Indep {e | ∃ he : e ∈ M.E, c ⟨e, he⟩ = g} := by
  classical
  refine ⟨fun ⟨Is, hIs, hu⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨fun g ↦ {e | ∃ he, c ⟨e, he⟩ = g}, hc, ?_⟩⟩
  · have hex (x : M.E) : ∃ i, (x : α) ∈ Is i := mem_iUnion.mp (hu.symm ▸ x.property)
    exact ⟨fun x ↦ Classical.choose (hex x),
      fun g ↦ (hIs g).subset fun _ ⟨he, hce⟩ ↦ hce ▸ Classical.choose_spec (hex ⟨_, he⟩)⟩
  · ext e; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c ⟨e, he⟩, he, rfl⟩⟩

/-- Any coloring `c : α → Fin k` of `M` witnesses `M.Colorable k`. -/
theorem IsColoring.colorable {c : α → Fin k} (hc : M.IsColoring c) : M.Colorable k :=
  ⟨fun i ↦ {e ∈ M.E | c e = i}, hc, by ext e; simp [mem_iUnion]⟩

/-- For `0 < k`, `M.Colorable k` holds iff there exists `c : α → Fin k` with `M.IsColoring c`. -/
theorem colorable_iff_exists_isColoring (M : Matroid α) {k : ℕ} (hk : 0 < k) :
    M.Colorable k ↔ ∃ c : α → Fin k, M.IsColoring c := by
  classical
  rw [colorable_iff_exists_isColoring_coe]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun e ↦ if he : e ∈ M.E then c ⟨e, he⟩ else ⟨0, hk⟩, fun g ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun x ↦ c x.val, fun g ↦ ?_⟩⟩
  · convert hc g using 1; ext e; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨he, h⟩ ↦ ⟨he, by simpa [he] using h⟩, fun ⟨he, h⟩ ↦ ⟨he, by simpa [he] using h⟩⟩
  · convert hc g using 1; ext e; simp

/-- Upward monotonicity of matroid colorability in the number of colors. -/
theorem Colorable.mono (h : M.Colorable k) (hkm : k ≤ m) : M.Colorable m := by
  classical
  obtain ⟨Is, hIs, hu⟩ := h
  refine ⟨fun i ↦ if hi : i.val < k then Is ⟨i.val, hi⟩ else ∅, fun i ↦ ?_, extend_fin_cover hkm hu⟩
  dsimp only; split_ifs; exacts [hIs _, M.empty_indep]

@[simp] theorem colorable_zero_iff (M : Matroid α) : M.Colorable 0 ↔ M.E = ∅ :=
  ⟨fun ⟨_, _, hu⟩ ↦ by rw [← hu, iUnion_of_empty],
   fun hE ↦ ⟨Fin.elim0, fun i ↦ i.elim0, by rw [hE, iUnion_of_empty]⟩⟩

@[simp] theorem colorable_one_iff (M : Matroid α) : M.Colorable 1 ↔ M.Indep M.E :=
  ⟨fun ⟨Is, hIs, hu⟩ ↦ (show M.E = Is 0 by rw [← hu]; ext x; simp) ▸ hIs 0,
   fun hE ↦ ⟨fun _ ↦ M.E, fun _ ↦ hE, by ext x; simp⟩⟩

/-- Every colorable matroid is loopless. -/
theorem Colorable.loopless (h : M.Colorable k) : M.Loopless :=
  let ⟨_, hIs, hu⟩ := h; loopless_iff_forall_isNonloop.mpr fun _ he ↦
    let ⟨i, hi⟩ := mem_iUnion.mp (hu.symm ▸ he); (hIs i).isNonloop_of_mem hi

/-- Every finite loopless matroid is `M.E.ncard`-colorable. -/
theorem Loopless.colorable_ncard (M : Matroid α) [M.Finite] [M.Loopless] :
    M.Colorable M.E.ncard := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let e : M.E ≃ Fin M.E.ncard := Fintype.equivFinOfCardEq (by rw [ncard_eq_toFinset_card']; simp)
  refine ⟨fun i ↦ {(e.symm i : α)}, fun i ↦ (M.isNonloop_of_loopless (e.symm i).property).indep, ?_⟩
  ext x; simp only [mem_iUnion, mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩

private lemma iso_colorable_mp {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {k : ℕ} (h : M.Colorable k) : N.Colorable k := by
  obtain ⟨Is, hIs, hu⟩ := h
  refine ⟨fun i ↦ e.image (Is i), fun i ↦ (e.indep_image_iff (hIs i).subset_ground).mpr (hIs i), ?_⟩
  ext y; simp only [mem_iUnion, Iso.image_def, mem_image, mem_preimage]
  refine ⟨fun ⟨_, b, _, hby⟩ ↦ hby ▸ b.property, fun hy ↦ ?_⟩
  obtain ⟨⟨a, haM⟩, ha_eq⟩ := e.toEquiv.surjective ⟨y, hy⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hu.symm ▸ haM)
  exact ⟨i, e.toEquiv ⟨a, haM⟩, ⟨⟨a, haM⟩, hi, rfl⟩, congrArg Subtype.val ha_eq⟩

/-- Matroid isomorphism existence (`IsIso`) preserves and reflects `k`-colorability. -/
theorem IsIso.colorable_iff {N : Matroid β} (h : M.IsIso N) (k : ℕ) :
    M.Colorable k ↔ N.Colorable k := h.elim fun e ↦ ⟨iso_colorable_mp e, iso_colorable_mp e.symm⟩

/-- **Edmonds' Matroid Covering Criterion**: a finite matroid `M` is `k`-colorable iff
`X.ncard ≤ k * M.rk X` for every subset `X ⊆ M.E`. -/
theorem colorable_iff_forall_ncard_le_mul_rk (M : Matroid α) [M.Finite] (k : ℕ) :
    M.Colorable k ↔ ∀ X ⊆ M.E, X.ncard ≤ k * M.rk X := exists_indep_iUnion_eq_ground_iff M k

/-- The extended chromatic number `M.chromaticNumber : ℕ∞`. -/
noncomputable def chromaticNumber (M : Matroid α) : ℕ∞ := ⨅ n ∈ Set.ofPred M.Colorable, (n : ℕ∞)

lemma chromaticNumber_def (M : Matroid α) :
    M.chromaticNumber = ⨅ n ∈ Set.ofPred M.Colorable, (n : ℕ∞) := rfl

/-- Any `k`-colorable matroid has chromatic number at most `k`. -/
theorem Colorable.chromaticNumber_le (h : M.Colorable k) : M.chromaticNumber ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- Lower bound characterization for `Matroid.chromaticNumber`. -/
theorem le_chromaticNumber_iff (M : Matroid α) {k : ℕ∞} :
    k ≤ M.chromaticNumber ↔ ∀ n : ℕ, M.Colorable n → k ≤ (n : ℕ∞) := by simp [chromaticNumber_def]

/-- A matroid has chromatic number at most `k : ℕ` if and only if it is `k`-colorable. -/
theorem chromaticNumber_le_iff_colorable (M : Matroid α) {k : ℕ} :
    M.chromaticNumber ≤ k ↔ M.Colorable k := iInf_enat_le_iff_of_mono (fun _ _ h hle ↦ h.mono hle)

/-- A finite matroid has finite chromatic number if and only if it is loopless. -/
theorem chromaticNumber_ne_top_iff_loopless (M : Matroid α) [M.Finite] :
    M.chromaticNumber ≠ ⊤ ↔ M.Loopless :=
  ⟨fun h ↦ (show ∃ n, M.Colorable n by simpa [chromaticNumber_def] using h).choose_spec.loopless,
   fun _ ↦ ((Loopless.colorable_ncard M).chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne⟩

/-- Matroid isomorphism existence (`IsIso`) preserves `Matroid.chromaticNumber`. -/
theorem IsIso.chromaticNumber_eq {N : Matroid β} (h : M.IsIso N) :
    M.chromaticNumber = N.chromaticNumber := by
  simp only [chromaticNumber_def, Set.mem_ofPred_eq, h.colorable_iff]
end SingleColoring

/-! ### 2. Single-Matroid List Coloring and List Chromatic Number -/
section SingleListColoring
variable {α β γ : Type*} {M N : Matroid α} {L L₁ L₂ : α → Finset γ} {c : α → γ} {k m : ℕ}

/-- `c : α → γ` is an *`L`-list coloring* of `M` if `c e ∈ L e` on `M.E` and `IsColoring`. -/
def IsListColoring (M : Matroid α) (L : α → Finset γ) (c : α → γ) : Prop :=
  (∀ e ∈ M.E, c e ∈ L e) ∧ M.IsColoring c

lemma isListColoring_def (M : Matroid α) (L : α → Finset γ) (c : α → γ) :
    M.IsListColoring L c ↔ (∀ e ∈ M.E, c e ∈ L e) ∧ M.IsColoring c := Iff.rfl

theorem isListColoring_iff {M : Matroid α} {L : α → Finset γ} {c : α → γ} :
    M.IsListColoring L c ↔ (∀ e ∈ M.E, c e ∈ L e) ∧ M.IsColoring c := Iff.rfl

/-- Enlarging color lists on `M.E` preserves `Matroid.IsListColoring`. -/
theorem IsListColoring.mono_list (hc : M.IsListColoring L₁ c) (hL : ∀ e ∈ M.E, L₁ e ⊆ L₂ e) :
    M.IsListColoring L₂ c := ⟨fun e he ↦ hL e he (hc.1 e he), hc.2⟩

/-- A matroid `M` is *`L`-list colorable* if it admits an `L`-list coloring. -/
def IsListColorable (M : Matroid α) (L : α → Finset γ) : Prop := ∃ c : α → γ, M.IsListColoring L c

lemma isListColorable_def (M : Matroid α) (L : α → Finset γ) :
    M.IsListColorable L ↔ ∃ c : α → γ, M.IsListColoring L c := Iff.rfl

theorem isListColorable_iff {M : Matroid α} {L : α → Finset γ} :
    M.IsListColorable L ↔ ∃ c : α → γ, M.IsListColoring L c := Iff.rfl

/-- Enlarging color lists on `M.E` preserves `Matroid.IsListColorable`. -/
theorem IsListColorable.mono_list (h : M.IsListColorable L₁) (hL : ∀ e ∈ M.E, L₁ e ⊆ L₂ e) :
    M.IsListColorable L₂ := ⟨h.choose, h.choose_spec.mono_list hL⟩

/-- `M` is *`k`-choosable* if every `k`-uniform `ℕ`-list assignment admits a list coloring. -/
def IsChoosable (M : Matroid α) (k : ℕ) : Prop :=
  ∀ L : α → Finset ℕ, (∀ e ∈ M.E, (L e).card = k) → M.IsListColorable L

lemma isChoosable_def (M : Matroid α) (k : ℕ) :
    M.IsChoosable k ↔ ∀ L : α → Finset ℕ, (∀ e ∈ M.E, (L e).card = k) → M.IsListColorable L :=
  Iff.rfl

theorem isChoosable_iff {M : Matroid α} {k : ℕ} :
    M.IsChoosable k ↔ ∀ L : α → Finset ℕ, (∀ e ∈ M.E, (L e).card = k) → M.IsListColorable L :=
  Iff.rfl

/-- Upward monotonicity of matroid choosability in the list size `k`. -/
theorem IsChoosable.mono (h : M.IsChoosable k) (hkm : k ≤ m) : M.IsChoosable m := fun L hL ↦
  let ⟨L', hsub, hcard⟩ := shrink_lists_of_le M.E L k fun e he ↦ hL e he ▸ hkm
  (h L' hcard).mono_list hsub

/-- Equivalence between `k`-choosability and list colorability for all lists of size `≥ k`. -/
theorem isChoosable_iff_le (M : Matroid α) (k : ℕ) :
    M.IsChoosable k ↔ ∀ L : α → Finset ℕ, (∀ e ∈ M.E, k ≤ (L e).card) → M.IsListColorable L :=
  ⟨fun h L hL ↦ let ⟨L', hsub, hcard⟩ := shrink_lists_of_le M.E L k hL
    (h L' hcard).mono_list hsub, fun h L hL ↦ h L fun e he ↦ (hL e he).ge⟩

/-- Palette reduction to arbitrary nonempty color types on a finite `k`-choosable matroid `M`. -/
theorem IsChoosable.isListColorable_of_le [M.Finite] [Nonempty γ] (h : M.IsChoosable k)
    {L : α → Finset γ} (hL : ∀ e ∈ M.E, k ≤ (L e).card) : M.IsListColorable L := by
  obtain ⟨L', pull, hcard, hpull⟩ := exists_list_pullback M.E M.ground_finite L
  obtain ⟨c', hc'L, hc'col⟩ := (isChoosable_iff_le M k).mp h L' fun e he ↦
    (hcard e he).symm ▸ hL e he
  obtain ⟨hc_mem, hsub⟩ := hpull c' hc'L
  exact ⟨pull c', hc_mem, fun g ↦ (hc'col (hsub g).choose).subset (hsub g).choose_spec⟩

/-- Every `k`-choosable matroid is `k`-colorable. -/
theorem IsChoosable.colorable (h : M.IsChoosable k) : M.Colorable k := by
  obtain ⟨c, hcL, hcCol⟩ := h (fun _ ↦ Finset.range k) fun _ _ ↦ Finset.card_range k
  refine ⟨fun i ↦ {e ∈ M.E | c e = i.val}, fun i ↦ hcCol i.val, ?_⟩
  ext e; simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨⟨c e, Finset.mem_range.mp (hcL e he)⟩, he, rfl⟩⟩

/-- Every `k`-choosable matroid is loopless. -/
theorem IsChoosable.loopless (h : M.IsChoosable k) : M.Loopless := h.colorable.loopless

@[simp] theorem isChoosable_zero_iff (M : Matroid α) : M.IsChoosable 0 ↔ M.E = ∅ :=
  ⟨fun h ↦ (colorable_zero_iff M).mp h.colorable,
   fun hE _ _ ↦ ⟨fun _ ↦ 0, fun _ he ↦ by simp [hE] at he, fun _ ↦ by rw [hE]; simp⟩⟩

@[simp] theorem isChoosable_one_iff (M : Matroid α) : M.IsChoosable 1 ↔ M.Indep M.E := by
  classical
  refine ⟨fun h ↦ (colorable_one_iff M).mp h.colorable, fun hE L hL ↦ ?_⟩
  have hex (e : α) : ∃ x : ℕ, e ∈ M.E → x ∈ L e := by
    by_cases he : e ∈ M.E
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hL e he]; exact Nat.one_pos)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ (he h).elim⟩
  exact ⟨fun e ↦ (hex e).choose, fun e he ↦ (hex e).choose_spec he, fun _ ↦ hE.subset fun _ h ↦ h.1⟩

/-- Every finite loopless matroid is `M.E.ncard`-choosable. -/
theorem Loopless.isChoosable_ncard (M : Matroid α) [M.Finite] [M.Loopless] :
    M.IsChoosable M.E.ncard := fun L hL ↦ by
  classical
  obtain ⟨c, hcL, hcinj⟩ := exists_injOn_mem_of_card_ge M.ground_finite.toFinset L fun e he ↦ by
    rw [← ncard_eq_toFinset_card M.E M.ground_finite, hL e (M.ground_finite.mem_toFinset.mp he)]
  exact ⟨c, fun e he ↦ hcL e (M.ground_finite.mem_toFinset.mpr he),
    loopless_injOn_isColoring M.ground_finite.coe_toFinset hcinj⟩

private lemma iso_isChoosable_mp {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {k : ℕ} (hM : M.IsChoosable k) : N.IsChoosable k := by
  classical
  intro L hL
  let L' : α → Finset ℕ := fun x ↦ if hx : x ∈ M.E then L (e.toEquiv ⟨x, hx⟩).val else ∅
  obtain ⟨c', hc'L, hc'col⟩ := hM L' fun x hx ↦ by
    simp only [L', hx, ↓reduceDIte]; exact hL _ (e.toEquiv ⟨x, hx⟩).property
  let c : β → ℕ := fun y ↦ if hy : y ∈ N.E then c' (e.toEquiv.symm ⟨y, hy⟩).val else 0
  refine ⟨c, fun y hy ↦ ?_, fun g ↦ ?_⟩
  · simp only [c, hy, ↓reduceDIte]
    have hx := (e.toEquiv.symm ⟨y, hy⟩).property
    have hmem := hc'L _ hx; simp only [L', hx, ↓reduceDIte] at hmem
    rwa [congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)] at hmem
  · let I : Set α := {x ∈ M.E | c' x = g}
    have hIE : I ⊆ M.E := fun _ h ↦ h.1
    have himg : e.image I = {y ∈ N.E | c y = g} := by
      ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_ofPred_eq, I]
      refine ⟨fun ⟨b, ⟨a, ⟨_, hcx⟩, hab⟩, hby⟩ ↦ ⟨hby ▸ b.property, ?_⟩, fun ⟨hyN, hcy⟩ ↦ ?_⟩
      · have hb : (⟨y, hby ▸ b.property⟩ : N.E) = b := Subtype.ext hby.symm
        simp only [c, hby ▸ b.property, ↓reduceDIte, hb, ← hab, Equiv.symm_apply_apply]; exact hcx
      · simp only [c, hyN, ↓reduceDIte] at hcy
        exact ⟨⟨y, hyN⟩, ⟨e.toEquiv.symm ⟨y, hyN⟩,
          ⟨(e.toEquiv.symm ⟨y, hyN⟩).property, hcy⟩, e.toEquiv.apply_symm_apply _⟩, rfl⟩
    rw [← himg]; exact (e.indep_image_iff hIE).mpr (hc'col g)

/-- Matroid isomorphism existence (`IsIso`) preserves and reflects `k`-choosability. -/
theorem IsIso.isChoosable_iff {N : Matroid β} (h : M.IsIso N) (k : ℕ) :
    M.IsChoosable k ↔ N.IsChoosable k :=
  h.elim fun e ↦ ⟨iso_isChoosable_mp e, iso_isChoosable_mp e.symm⟩

/-- The extended list chromatic number `M.listChromaticNumber : ℕ∞`. -/
noncomputable def listChromaticNumber (M : Matroid α) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred M.IsChoosable, (n : ℕ∞)

lemma listChromaticNumber_def (M : Matroid α) :
    M.listChromaticNumber = ⨅ n ∈ Set.ofPred M.IsChoosable, (n : ℕ∞) := rfl

/-- Any `k`-choosable matroid has list chromatic number at most `k`. -/
theorem IsChoosable.listChromaticNumber_le (h : M.IsChoosable k) : M.listChromaticNumber ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- A matroid has list chromatic number at most `k : ℕ` if and only if it is `k`-choosable. -/
theorem listChromaticNumber_le_iff_isChoosable (M : Matroid α) {k : ℕ} :
    M.listChromaticNumber ≤ k ↔ M.IsChoosable k :=
  iInf_enat_le_iff_of_mono (fun _ _ h hle ↦ h.mono hle)

/-- For every matroid `M`, `M.chromaticNumber ≤ M.listChromaticNumber`. -/
theorem chromaticNumber_le_listChromaticNumber (M : Matroid α) :
    M.chromaticNumber ≤ M.listChromaticNumber := by
  simp only [listChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hn ↦ hn.colorable.chromaticNumber_le

/-- A finite matroid has finite list chromatic number if and only if it is loopless. -/
theorem listChromaticNumber_ne_top_iff_loopless (M : Matroid α) [M.Finite] :
    M.listChromaticNumber ≠ ⊤ ↔ M.Loopless :=
  ⟨fun h ↦
    (show ∃ n, M.IsChoosable n by simpa [listChromaticNumber_def] using h).choose_spec.loopless,
   fun _ ↦ ((Loopless.isChoosable_ncard M).listChromaticNumber_le.trans_lt
     (ENat.natCast_lt_top _)).ne⟩

/-- Matroid isomorphism existence (`IsIso`) preserves `Matroid.listChromaticNumber`. -/
theorem IsIso.listChromaticNumber_eq {N : Matroid β} (h : M.IsIso N) :
    M.listChromaticNumber = N.listChromaticNumber := by
  simp only [listChromaticNumber_def, Set.mem_ofPred_eq, h.isChoosable_iff]
end SingleListColoring

/-! ### 3. Common Coloring and Common List Coloring of Two Matroids -/
section CommonColoring
variable {α γ : Type*} {M₁ M₂ : Matroid α} {L L₁ L₂ : α → Finset γ} {c : α → γ} {k m : ℕ}

/-- A map `c : α → γ` is a *common coloring* of `M₁` and `M₂` if it is a coloring of both. -/
def IsCommonColoring (M₁ M₂ : Matroid α) (c : α → γ) : Prop := M₁.IsColoring c ∧ M₂.IsColoring c

lemma isCommonColoring_def (M₁ M₂ : Matroid α) (c : α → γ) :
    M₁.IsCommonColoring M₂ c ↔ M₁.IsColoring c ∧ M₂.IsColoring c := Iff.rfl

@[grind =] theorem isCommonColoring_iff {M₁ M₂ : Matroid α} {c : α → γ} :
    M₁.IsCommonColoring M₂ c ↔ M₁.IsColoring c ∧ M₂.IsColoring c := Iff.rfl

/-- Symmetry of `Matroid.IsCommonColoring` in the two matroids. -/
theorem isCommonColoring_comm (M₁ M₂ : Matroid α) (c : α → γ) :
    M₁.IsCommonColoring M₂ c ↔ M₂.IsCommonColoring M₁ c := and_comm

/-- `M₁, M₂` are *commonly `k`-colorable* if `M₁.E = M₂.E` is covered by `k` common indep sets. -/
def CommonColorable (M₁ M₂ : Matroid α) (k : ℕ) : Prop :=
  M₁.E = M₂.E ∧ ∃ Is : Fin k → Set α, (∀ i, M₁.Indep (Is i) ∧ M₂.Indep (Is i)) ∧ ⋃ i, Is i = M₁.E

lemma commonColorable_def (M₁ M₂ : Matroid α) (k : ℕ) : M₁.CommonColorable M₂ k ↔ M₁.E = M₂.E ∧
    ∃ Is : Fin k → Set α, (∀ i, M₁.Indep (Is i) ∧ M₂.Indep (Is i)) ∧ ⋃ i, Is i = M₁.E := Iff.rfl

theorem commonColorable_iff {M₁ M₂ : Matroid α} {k : ℕ} :
    M₁.CommonColorable M₂ k ↔ M₁.E = M₂.E ∧
      ∃ Is : Fin k → Set α, (∀ i, M₁.Indep (Is i) ∧ M₂.Indep (Is i)) ∧ ⋃ i, Is i = M₁.E := Iff.rfl

/-- Symmetry of `Matroid.CommonColorable` in the two matroids. -/
theorem commonColorable_comm (M₁ M₂ : Matroid α) (k : ℕ) :
    M₁.CommonColorable M₂ k ↔ M₂.CommonColorable M₁ k := by
  simp only [commonColorable_def]
  constructor <;> rintro ⟨hE, Is, hIs, hu⟩ <;>
    exact ⟨hE.symm, Is, fun i ↦ (hIs i).symm, hu.trans hE⟩

/-- Upward monotonicity of common colorability in the number of colors. -/
theorem CommonColorable.mono (h : M₁.CommonColorable M₂ k) (hkm : k ≤ m) :
    M₁.CommonColorable M₂ m := by
  classical
  obtain ⟨hE, Is, hIs, hu⟩ := h
  refine ⟨hE, fun i ↦ if hi : i.val < k then Is ⟨i.val, hi⟩ else ∅, fun i ↦ ?_, extend_fin_cover
      hkm hu⟩
  dsimp only; split_ifs; exacts [hIs _, ⟨M₁.empty_indep, M₂.empty_indep⟩]

/-- Common `k`-colorability of `(M₁, M₂)` implies `k`-colorability of `M₁`. -/
theorem CommonColorable.colorable_left (h : M₁.CommonColorable M₂ k) : M₁.Colorable k :=
  ⟨h.2.choose, fun i ↦ (h.2.choose_spec.1 i).1, h.2.choose_spec.2⟩

/-- Common `k`-colorability of `(M₁, M₂)` implies `k`-colorability of `M₂`. -/
theorem CommonColorable.colorable_right (h : M₁.CommonColorable M₂ k) : M₂.Colorable k :=
  ⟨h.2.choose, fun i ↦ (h.2.choose_spec.1 i).2, h.2.choose_spec.2.trans h.1⟩

/-- If `(M₁, M₂)` is commonly `k`-colorable, then `M₁` is loopless. -/
theorem CommonColorable.loopless_left (h : M₁.CommonColorable M₂ k) : M₁.Loopless :=
  h.colorable_left.loopless

/-- If `(M₁, M₂)` is commonly `k`-colorable, then `M₂` is loopless. -/
theorem CommonColorable.loopless_right (h : M₁.CommonColorable M₂ k) : M₂.Loopless :=
  h.colorable_right.loopless

/-- The extended common chromatic number `M₁.commonChromaticNumber M₂ : ℕ∞`. -/
noncomputable def commonChromaticNumber (M₁ M₂ : Matroid α) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (M₁.CommonColorable M₂), (n : ℕ∞)

lemma commonChromaticNumber_def (M₁ M₂ : Matroid α) :
    M₁.commonChromaticNumber M₂ = ⨅ n ∈ Set.ofPred (M₁.CommonColorable M₂), (n : ℕ∞) := rfl

/-- Symmetry of `Matroid.commonChromaticNumber` in the two matroids. -/
theorem commonChromaticNumber_comm (M₁ M₂ : Matroid α) :
    M₁.commonChromaticNumber M₂ = M₂.commonChromaticNumber M₁ := by
  simp only [commonChromaticNumber_def, Set.mem_ofPred_eq, commonColorable_comm]

/-- Any commonly `k`-colorable pair `(M₁, M₂)` has common chromatic number at most `k`. -/
theorem CommonColorable.commonChromaticNumber_le (h : M₁.CommonColorable M₂ k) :
    M₁.commonChromaticNumber M₂ ≤ k := biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- A pair `(M₁, M₂)` has common chromatic number at most `k : ℕ` iff it is commonly `k`-colorable.
-/
theorem commonChromaticNumber_le_iff_commonColorable (M₁ M₂ : Matroid α) {k : ℕ} :
    M₁.commonChromaticNumber M₂ ≤ k ↔ M₁.CommonColorable M₂ k :=
  iInf_enat_le_iff_of_mono (fun _ _ h hle ↦ h.mono hle)

/-- The chromatic number of `M₁` is bounded above by the common chromatic number of `(M₁, M₂)`. -/
theorem chromaticNumber_le_commonChromaticNumber_left (M₁ M₂ : Matroid α) :
    M₁.chromaticNumber ≤ M₁.commonChromaticNumber M₂ := by
  simp only [commonChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hn ↦ hn.colorable_left.chromaticNumber_le

/-- The chromatic number of `M₂` is bounded above by the common chromatic number of `(M₁, M₂)`. -/
theorem chromaticNumber_le_commonChromaticNumber_right (M₁ M₂ : Matroid α) :
    M₂.chromaticNumber ≤ M₁.commonChromaticNumber M₂ := by
  simp only [commonChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hn ↦ hn.colorable_right.chromaticNumber_le

/-- `c` is a *common `L`-list coloring* of `M₁, M₂` if `c e ∈ L e` for all `e ∈ M₁.E` and
`c` is a common coloring of `M₁` and `M₂` (used with `M₁.E = M₂.E` in `IsCommonListColorable`). -/
def IsCommonListColoring (M₁ M₂ : Matroid α) (L : α → Finset γ) (c : α → γ) : Prop :=
  (∀ e ∈ M₁.E, c e ∈ L e) ∧ M₁.IsCommonColoring M₂ c

lemma isCommonListColoring_def (M₁ M₂ : Matroid α) (L : α → Finset γ) (c : α → γ) :
    M₁.IsCommonListColoring M₂ L c ↔ (∀ e ∈ M₁.E, c e ∈ L e) ∧ M₁.IsCommonColoring M₂ c :=
  Iff.rfl

theorem isCommonListColoring_iff {M₁ M₂ : Matroid α} {L : α → Finset γ} {c : α → γ} :
    M₁.IsCommonListColoring M₂ L c ↔ (∀ e ∈ M₁.E, c e ∈ L e) ∧ M₁.IsCommonColoring M₂ c :=
  Iff.rfl

/-- Enlarging color lists on `M₁.E` preserves `Matroid.IsCommonListColoring`. -/
theorem IsCommonListColoring.mono_list (hc : M₁.IsCommonListColoring M₂ L₁ c)
    (hL : ∀ e ∈ M₁.E, L₁ e ⊆ L₂ e) : M₁.IsCommonListColoring M₂ L₂ c :=
  ⟨fun e he ↦ hL e he (hc.1 e he), hc.2⟩

/-- `M₁, M₂` are *commonly `L`-list colorable* if `M₁.E = M₂.E` and a common `L`-coloring exists. -/
def IsCommonListColorable (M₁ M₂ : Matroid α) (L : α → Finset γ) : Prop :=
  M₁.E = M₂.E ∧ ∃ c : α → γ, M₁.IsCommonListColoring M₂ L c

lemma isCommonListColorable_def (M₁ M₂ : Matroid α) (L : α → Finset γ) :
    M₁.IsCommonListColorable M₂ L ↔ M₁.E = M₂.E ∧ ∃ c : α → γ, M₁.IsCommonListColoring M₂ L c :=
  Iff.rfl

theorem isCommonListColorable_iff {M₁ M₂ : Matroid α} {L : α → Finset γ} :
    M₁.IsCommonListColorable M₂ L ↔ M₁.E = M₂.E ∧ ∃ c : α → γ, M₁.IsCommonListColoring M₂ L c :=
  Iff.rfl

/-- Symmetry of `Matroid.IsCommonListColorable` in the two matroids. -/
theorem isCommonListColorable_comm (M₁ M₂ : Matroid α) (L : α → Finset γ) :
    M₁.IsCommonListColorable M₂ L ↔ M₂.IsCommonListColorable M₁ L := by
  simp only [isCommonListColorable_def, isCommonListColoring_def, isCommonColoring_def]
  constructor <;> rintro ⟨hE, c, hcL, hc₁, hc₂⟩ <;>
    exact ⟨hE.symm, c, fun e he ↦ hcL e (by simp_all), hc₂, hc₁⟩

/-- Enlarging color lists on `M₁.E` preserves `Matroid.IsCommonListColorable`. -/
theorem IsCommonListColorable.mono_list (h : M₁.IsCommonListColorable M₂ L₁)
    (hL : ∀ e ∈ M₁.E, L₁ e ⊆ L₂ e) : M₁.IsCommonListColorable M₂ L₂ :=
  ⟨h.1, h.2.choose, h.2.choose_spec.mono_list hL⟩

/-- `M₁, M₂` are *commonly `k`-choosable* if `M₁.E = M₂.E` and every `k`-uniform `ℕ`-list
assignment on `M₁.E` admits a common list coloring. -/
def IsCommonChoosable (M₁ M₂ : Matroid α) (k : ℕ) : Prop :=
  M₁.E = M₂.E ∧ ∀ L : α → Finset ℕ, (∀ e ∈ M₁.E, (L e).card = k) → M₁.IsCommonListColorable M₂ L

lemma isCommonChoosable_def (M₁ M₂ : Matroid α) (k : ℕ) : M₁.IsCommonChoosable M₂ k ↔
    M₁.E = M₂.E ∧ ∀ L : α → Finset ℕ, (∀ e ∈ M₁.E, (L e).card = k) →
      M₁.IsCommonListColorable M₂ L := Iff.rfl

theorem isCommonChoosable_iff {M₁ M₂ : Matroid α} {k : ℕ} :
    M₁.IsCommonChoosable M₂ k ↔ M₁.E = M₂.E ∧
      ∀ L : α → Finset ℕ, (∀ e ∈ M₁.E, (L e).card = k) → M₁.IsCommonListColorable M₂ L := Iff.rfl

/-- Symmetry of `Matroid.IsCommonChoosable` in the two matroids. -/
theorem isCommonChoosable_comm (M₁ M₂ : Matroid α) (k : ℕ) :
    M₁.IsCommonChoosable M₂ k ↔ M₂.IsCommonChoosable M₁ k := by
  simp only [isCommonChoosable_def, isCommonListColorable_comm]
  constructor <;> rintro ⟨hE, h⟩ <;> exact ⟨hE.symm, fun L hL ↦ h L fun e he ↦ hL e (by simp_all)⟩

/-- Upward monotonicity of common choosability in the list size `k`. -/
theorem IsCommonChoosable.mono (h : M₁.IsCommonChoosable M₂ k) (hkm : k ≤ m) :
    M₁.IsCommonChoosable M₂ m := ⟨h.1, fun L hL ↦
  let ⟨L', hsub, hcard⟩ := shrink_lists_of_le M₁.E L k fun e he ↦ hL e he ▸ hkm
  (h.2 L' hcard).mono_list hsub⟩

/-- Equivalence between common `k`-choosability and common list colorability for lists `≥ k`. -/
theorem isCommonChoosable_iff_le (M₁ M₂ : Matroid α) (k : ℕ) :
    M₁.IsCommonChoosable M₂ k ↔ M₁.E = M₂.E ∧
      ∀ L : α → Finset ℕ, (∀ e ∈ M₁.E, k ≤ (L e).card) → M₁.IsCommonListColorable M₂ L :=
  ⟨fun ⟨hE, h⟩ ↦ ⟨hE, fun L hL ↦ let ⟨L', hsub, hcard⟩ := shrink_lists_of_le M₁.E L k hL
    (h L' hcard).mono_list hsub⟩, fun ⟨hE, h⟩ ↦ ⟨hE, fun L hL ↦ h L fun e he ↦ (hL e he).ge⟩⟩

/-- Palette reduction to nonempty color types for common choosability when `M₁` is finite. -/
theorem IsCommonChoosable.isCommonListColorable_of_le [M₁.Finite] [Nonempty γ]
    (h : M₁.IsCommonChoosable M₂ k) {L : α → Finset γ} (hL : ∀ e ∈ M₁.E, k ≤ (L e).card) :
    M₁.IsCommonListColorable M₂ L := by
  obtain ⟨L', pull, hcard, hpull⟩ := exists_list_pullback M₁.E M₁.ground_finite L
  obtain ⟨hE, hch⟩ := (isCommonChoosable_iff_le M₁ M₂ k).mp h
  obtain ⟨_, c', hc'L, hc'₁, hc'₂⟩ := hch L' fun e he ↦ (hcard e he).symm ▸ hL e he
  obtain ⟨hc_mem, hsub⟩ := hpull c' hc'L
  exact ⟨hE, pull c', hc_mem, fun g ↦ (hc'₁ (hsub g).choose).subset (hsub g).choose_spec,
    fun g ↦ (hc'₂ (hsub g).choose).subset (by rw [← hE]; exact (hsub g).choose_spec)⟩

/-- Common `k`-choosability implies common `k`-colorability. -/
theorem IsCommonChoosable.commonColorable (h : M₁.IsCommonChoosable M₂ k) :
    M₁.CommonColorable M₂ k := by
  obtain ⟨hE, hch⟩ := h
  obtain ⟨_, c, hcL, hc₁, hc₂⟩ := hch (fun _ ↦ Finset.range k) fun _ _ ↦ Finset.card_range k
  refine ⟨hE, fun i ↦ {e ∈ M₁.E | c e = i.val}, fun i ↦ ⟨hc₁ i.val, ?_⟩, ?_⟩
  · convert hc₂ i.val using 1; rw [hE]
  · ext e; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨⟨c e, Finset.mem_range.mp (hcL e he)⟩, he, rfl⟩⟩

/-- Every finite pair of loopless matroids on a common ground set is commonly
`M₁.E.ncard`-choosable. -/
theorem Loopless.isCommonChoosable_ncard (M₁ M₂ : Matroid α) (hE : M₁.E = M₂.E)
    [M₁.Finite] [M₁.Loopless] [M₂.Loopless] : M₁.IsCommonChoosable M₂ M₁.E.ncard := by
  classical
  refine ⟨hE, fun L hL ↦ ⟨hE, ?_⟩⟩
  obtain ⟨c, hcL, hcinj⟩ := exists_injOn_mem_of_card_ge M₁.ground_finite.toFinset L fun e he ↦ by
    rw [← ncard_eq_toFinset_card M₁.E M₁.ground_finite, hL e (M₁.ground_finite.mem_toFinset.mp he)]
  exact ⟨c, fun e he ↦ hcL e (M₁.ground_finite.mem_toFinset.mpr he),
    loopless_injOn_isColoring M₁.ground_finite.coe_toFinset hcinj,
    loopless_injOn_isColoring (M₁.ground_finite.coe_toFinset.trans hE) hcinj⟩

/-- Every finite pair of loopless matroids on a common ground set is commonly
`M₁.E.ncard`-colorable. -/
theorem Loopless.commonColorable_ncard (M₁ M₂ : Matroid α) (hE : M₁.E = M₂.E)
    [M₁.Finite] [M₁.Loopless] [M₂.Loopless] : M₁.CommonColorable M₂ M₁.E.ncard :=
  (Loopless.isCommonChoosable_ncard M₁ M₂ hE).commonColorable

/-- The extended common list chromatic number `M₁.commonListChromaticNumber M₂ : ℕ∞`. -/
noncomputable def commonListChromaticNumber (M₁ M₂ : Matroid α) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (M₁.IsCommonChoosable M₂), (n : ℕ∞)

lemma commonListChromaticNumber_def (M₁ M₂ : Matroid α) : M₁.commonListChromaticNumber M₂ =
    ⨅ n ∈ Set.ofPred (M₁.IsCommonChoosable M₂), (n : ℕ∞) := rfl

/-- Symmetry of `Matroid.commonListChromaticNumber` in the two matroids. -/
theorem commonListChromaticNumber_comm (M₁ M₂ : Matroid α) :
    M₁.commonListChromaticNumber M₂ = M₂.commonListChromaticNumber M₁ := by
  simp only [commonListChromaticNumber_def, Set.mem_ofPred_eq, isCommonChoosable_comm]

/-- Any commonly `k`-choosable pair `(M₁, M₂)` has common list chromatic number at most `k`. -/
theorem IsCommonChoosable.commonListChromaticNumber_le (h : M₁.IsCommonChoosable M₂ k) :
    M₁.commonListChromaticNumber M₂ ≤ k := biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- `(M₁, M₂)` has common list chromatic number at most `k : ℕ` iff it is commonly `k`-choosable.
-/
theorem commonListChromaticNumber_le_iff_isCommonChoosable (M₁ M₂ : Matroid α) {k : ℕ} :
    M₁.commonListChromaticNumber M₂ ≤ k ↔ M₁.IsCommonChoosable M₂ k :=
  iInf_enat_le_iff_of_mono (fun _ _ h hle ↦ h.mono hle)

/-- For every pair of matroids `(M₁, M₂)`, common chromatic number is at most common list chromatic
number. -/
theorem commonChromaticNumber_le_commonListChromaticNumber (M₁ M₂ : Matroid α) :
    M₁.commonChromaticNumber M₂ ≤ M₁.commonListChromaticNumber M₂ := by
  simp only [commonListChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hn ↦ hn.commonColorable.commonChromaticNumber_le

/-- The list chromatic number of `M₁` is bounded above by the common list chromatic number of
`(M₁, M₂)`. -/
theorem listChromaticNumber_le_commonListChromaticNumber_left (M₁ M₂ : Matroid α) :
    M₁.listChromaticNumber ≤ M₁.commonListChromaticNumber M₂ := by
  simp only [commonListChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  rintro n ⟨_, hn⟩
  exact IsChoosable.listChromaticNumber_le fun L hL ↦
    let ⟨_, c, hcL, hc₁, _⟩ := hn L hL; ⟨c, hcL, hc₁⟩

/-- The list chromatic number of `M₂` is bounded above by the common list chromatic number of
`(M₁, M₂)`. -/
theorem listChromaticNumber_le_commonListChromaticNumber_right (M₁ M₂ : Matroid α) :
    M₂.listChromaticNumber ≤ M₁.commonListChromaticNumber M₂ := by
  rw [commonListChromaticNumber_comm]
  exact listChromaticNumber_le_commonListChromaticNumber_left M₂ M₁

/-- When `M₁` is finite, `M₁.commonListChromaticNumber M₂ ≠ ⊤` iff `M₁.E = M₂.E` and both are
loopless. -/
theorem commonListChromaticNumber_ne_top_iff (M₁ M₂ : Matroid α) [M₁.Finite] :
    M₁.commonListChromaticNumber M₂ ≠ ⊤ ↔ M₁.E = M₂.E ∧ M₁.Loopless ∧ M₂.Loopless := by
  refine ⟨fun h ↦ ?_, fun ⟨hE, _, _⟩ ↦
    ((Loopless.isCommonChoosable_ncard M₁ M₂ hE).commonListChromaticNumber_le.trans_lt
      (ENat.natCast_lt_top _)).ne⟩
  have hex : ∃ n : ℕ, M₁.IsCommonChoosable M₂ n := by
    simpa [commonListChromaticNumber_def] using h
  exact ⟨hex.choose_spec.1, hex.choose_spec.commonColorable.loopless_left,
    hex.choose_spec.commonColorable.loopless_right⟩
end CommonColoring

/-! ### 4. Reductions, Partition Matroids, and Galvin's Theorem -/
section ReductionAndPartition
variable {α β : Type*} {M N M₁ M₂ N₁ N₂ : Matroid α} {k k₁ k₂ : ℕ}
/-- `N` is a *reduction* of `M` if `N.E = M.E` and every indep set of `N` is indep in `M`. -/
def IsReduction (N M : Matroid α) : Prop := N.E = M.E ∧ ∀ I, N.Indep I → M.Indep I

lemma isReduction_def (N M : Matroid α) :
    N.IsReduction M ↔ N.E = M.E ∧ ∀ I, N.Indep I → M.Indep I := Iff.rfl

theorem isReduction_iff {N M : Matroid α} :
    N.IsReduction M ↔ N.E = M.E ∧ ∀ I, N.Indep I → M.Indep I := Iff.rfl

/-- Every matroid is a reduction of itself. -/
@[refl] theorem isReduction_refl (N : Matroid α) : N.IsReduction N := ⟨rfl, fun _ h ↦ h⟩

/-- Reduction of matroids is transitive. -/
@[trans] theorem IsReduction.trans {N₁ N₂ N₃ : Matroid α}
    (h₁ : N₁.IsReduction N₂) (h₂ : N₂.IsReduction N₃) : N₁.IsReduction N₃ :=
  ⟨h₁.1.trans h₂.1, fun I hI ↦ h₂.2 I (h₁.2 I hI)⟩

/-- If `N` is a `k`-colorable reduction of `M`, then `M` is `k`-colorable. -/
theorem colorable_of_isReduction (h : N.IsReduction M) (hcol : N.Colorable k) : M.Colorable k :=
  ⟨hcol.choose, fun i ↦ h.2 _ (hcol.choose_spec.1 i), hcol.choose_spec.2.trans h.1⟩

/-- Common `k`-colorability transfers upward along matroid reductions `N₁` of `M₁` and `N₂` of `M₂`.
-/
theorem commonColorable_of_isReduction (h₁ : N₁.IsReduction M₁) (h₂ : N₂.IsReduction M₂)
    (hcol : N₁.CommonColorable N₂ k) : M₁.CommonColorable M₂ k :=
  ⟨h₁.1.symm.trans (hcol.1.trans h₂.1), hcol.2.choose,
    fun i ↦ ⟨h₁.2 _ (hcol.2.choose_spec.1 i).1, h₂.2 _ (hcol.2.choose_spec.1 i).2⟩,
    hcol.2.choose_spec.2.trans h₁.1⟩

/-- Common `k`-choosability transfers upward along matroid reductions `N₁` of `M₁` and `N₂` of
`M₂`. -/
theorem isCommonChoosable_of_isReduction (h₁ : N₁.IsReduction M₁) (h₂ : N₂.IsReduction M₂)
    (hch : N₁.IsCommonChoosable N₂ k) : M₁.IsCommonChoosable M₂ k := by
  refine ⟨h₁.1.symm.trans (hch.1.trans h₂.1), fun L hL ↦ ?_⟩
  obtain ⟨_, c, hcL, hc₁, hc₂⟩ := hch.2 L fun e he ↦ hL e (h₁.1 ▸ he)
  refine ⟨h₁.1.symm.trans (hch.1.trans h₂.1), c, fun e he ↦ hcL e (h₁.1 ▸ he),
    fun g ↦ h₁.2 _ (by rw [← h₁.1]; exact hc₁ g), fun g ↦ h₂.2 _ (by rw [← h₂.1]; exact hc₂ g)⟩

/-- For reductions `N₁` of `M₁` and `N₂` of `M₂`,
`M₁.commonListChromaticNumber M₂ ≤ N₁.commonListChromaticNumber N₂`. -/
theorem commonListChromaticNumber_le_of_isReduction (h₁ : N₁.IsReduction M₁)
    (h₂ : N₂.IsReduction M₂) :
    M₁.commonListChromaticNumber M₂ ≤ N₁.commonListChromaticNumber N₂ := by
  simp only [commonListChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hn ↦ (isCommonChoosable_of_isReduction h₁ h₂ hn).commonListChromaticNumber_le

/-- Helper exposing `Pairwise (Disjoint on Subtype.val)` for `IsPartitionMatroid`. -/
lemma pairwiseDisjoint_coe_of_pairwiseDisjoint {S : Set (Set α)} (hS : S.PairwiseDisjoint id) :
    Pairwise (Disjoint on fun B : S ↦ B.val) :=
  fun _ _ hne ↦ hS (Subtype.prop _) (Subtype.prop _) (Subtype.coe_ne_coe.mpr hne)

/-- `M` is a *partition matroid* if it equals `partitionMatroid M.E (fun B : S ↦ B.1) d` for a
pairwise disjoint cover `S : Set (Set α)` of `M.E` and capacities `d : S → ℕ`. -/
def IsPartitionMatroid (M : Matroid α) : Prop :=
  ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id) (d : S → ℕ),
    (∀ B ∈ S, B ⊆ M.E) ∧ ⋃₀ S = M.E ∧
      M = partitionMatroid M.E (fun B : S ↦ B.val) d (pairwiseDisjoint_coe_of_pairwiseDisjoint hS)

lemma isPartitionMatroid_def (M : Matroid α) :
    M.IsPartitionMatroid ↔ ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id) (d : S → ℕ),
      (∀ B ∈ S, B ⊆ M.E) ∧ ⋃₀ S = M.E ∧ M = partitionMatroid M.E (fun B : S ↦ B.val) d
        (pairwiseDisjoint_coe_of_pairwiseDisjoint hS) := Iff.rfl

theorem isPartitionMatroid_iff {M : Matroid α} :
    M.IsPartitionMatroid ↔ ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id) (d : S → ℕ),
      (∀ B ∈ S, B ⊆ M.E) ∧ ⋃₀ S = M.E ∧ M = partitionMatroid M.E (fun B : S ↦ B.val) d
        (pairwiseDisjoint_coe_of_pairwiseDisjoint hS) := Iff.rfl

/-- `M` is a *unit-capacity partition matroid* if all block capacities equal `1`. -/
def IsUnitPartitionMatroid (M : Matroid α) : Prop :=
  ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id), (∀ B ∈ S, B ⊆ M.E) ∧ ⋃₀ S = M.E ∧
    M = partitionMatroid M.E (fun B : S ↦ B.val) (fun _ ↦ 1)
      (pairwiseDisjoint_coe_of_pairwiseDisjoint hS)

lemma isUnitPartitionMatroid_def (M : Matroid α) :
    M.IsUnitPartitionMatroid ↔ ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id),
      (∀ B ∈ S, B ⊆ M.E) ∧ ⋃₀ S = M.E ∧ M = partitionMatroid M.E (fun B : S ↦ B.val) (fun _ ↦ 1)
        (pairwiseDisjoint_coe_of_pairwiseDisjoint hS) := Iff.rfl

theorem isUnitPartitionMatroid_iff {M : Matroid α} :
    M.IsUnitPartitionMatroid ↔ ∃ (S : Set (Set α)) (hS : S.PairwiseDisjoint id),
      (∀ B ∈ S, B ⊆ M.E) ∧ ⋃₀ S = M.E ∧ M = partitionMatroid M.E (fun B : S ↦ B.val) (fun _ ↦ 1)
        (pairwiseDisjoint_coe_of_pairwiseDisjoint hS) := Iff.rfl

/-- Every unit-capacity partition matroid is a partition matroid. -/
theorem IsUnitPartitionMatroid.isPartitionMatroid (h : M.IsUnitPartitionMatroid) :
    M.IsPartitionMatroid := let ⟨S, hS, hsub, hcov, heq⟩ := h; ⟨S, hS, fun _ ↦ 1, hsub, hcov, heq⟩

/-- Every unit-capacity partition matroid is loopless. -/
theorem IsUnitPartitionMatroid.loopless (h : M.IsUnitPartitionMatroid) : M.Loopless := by
  obtain ⟨S, _, _, hcov, hM⟩ := h
  refine loopless_iff_forall_isNonloop.mpr fun e he ↦ ?_
  have hcov' : M.E ⊆ ⋃ B : S, B.val := by rw [← sUnion_eq_iUnion, hcov]
  rw [← indep_singleton, hM, partitionMatroid_indep_iff_of_subset hcov']
  exact ⟨singleton_subset_iff.mpr he, fun _ ↦ (encard_le_encard inter_subset_left).trans (by simp)⟩

private lemma partitionMatroid_eq_blocks {ι : Type*} (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) :
    let S : Set (Set α) := {B | ∃ i : ι, B = E ∩ P i ∧ B.Nonempty}
    ∃ (hS : S.PairwiseDisjoint id) (idx : S → ι), (∀ B ∈ S, B ⊆ E) ∧ ⋃₀ S = E ∧
      partitionMatroid E P d hP = partitionMatroid E (fun B : S ↦ B.val) (fun B ↦ d (idx B))
        (pairwiseDisjoint_coe_of_pairwiseDisjoint hS) := by
  classical
  intro S
  have hS : S.PairwiseDisjoint id := fun _ ⟨i₁, h₁, _⟩ _ ⟨i₂, h₂, _⟩ hne ↦ h₁ ▸ h₂ ▸
    (hP fun h ↦ hne (h₁.trans ((congrArg (E ∩ P ·) h).trans h₂.symm))).mono
      inter_subset_right inter_subset_right
  have hcovS : ⋃₀ S = E := by
    ext e; refine ⟨fun ⟨_, ⟨_, hB, _⟩, he⟩ ↦ (hB ▸ he).1, fun he ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov he); exact ⟨E ∩ P i, ⟨i, rfl, ⟨e, he, hi⟩⟩, he, hi⟩
  let idx : S → ι := fun B ↦ Classical.choose B.property
  have hidx (B : S) : B.val = E ∩ P (idx B) ∧ B.val.Nonempty := Classical.choose_spec B.property
  refine ⟨hS, idx, fun _ ⟨_, hB, _⟩ ↦ hB ▸ inter_subset_left, hcovS,
    ext_indep rfl fun I (hIE : I ⊆ E) ↦ ?_⟩
  rw [partitionMatroid_indep_iff_of_subset hcov,
    partitionMatroid_indep_iff_of_subset (by rw [← sUnion_eq_iUnion, hcovS]),
    and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun h B ↦ (encard_le_encard (inter_subset_inter_right I
    ((hidx B).1.symm ▸ inter_subset_right))).trans (h (idx B)), fun h i ↦ ?_⟩
  by_cases hne : (E ∩ P i).Nonempty
  · let B : S := ⟨E ∩ P i, i, rfl, hne⟩; obtain ⟨y, hyE, hyPi⟩ := hne
    have hyB : y ∈ B.val := ⟨hyE, hyPi⟩; rw [(hidx B).1] at hyB
    have hi_eq : idx B = i := by_contra fun hne_i ↦ (hP hne_i).le_bot ⟨hyB.2, hyPi⟩
    have hinter : I ∩ P i = I ∩ B.val := by
      ext x; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, hIE a, b⟩, fun ⟨a, _, b⟩ ↦ ⟨a, b⟩⟩
    simpa [hinter, hi_eq] using h B
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [show I ∩ P i = ∅ from eq_empty_iff_forall_notMem.mpr fun _ ⟨a, b⟩ ↦ hne.subset ⟨hIE a, b⟩]

/-- Any `partitionMatroid E P d hP` whose blocks cover `E` satisfies `IsPartitionMatroid`. -/
theorem isPartitionMatroid_partitionMatroid {ι : Type*} (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) :
    (partitionMatroid E P d hP).IsPartitionMatroid :=
  let ⟨hS, idx, hsub, hcovS, heq⟩ := partitionMatroid_eq_blocks E P d hP hcov
  ⟨_, hS, fun B ↦ d (idx B), hsub, hcovS, heq⟩

/-- Any unit-capacity `partitionMatroid E P (fun _ ↦ 1) hP` covering `E` is unit-capacity. -/
theorem isUnitPartitionMatroid_partitionMatroid_one {ι : Type*} (E : Set α) (P : ι → Set α)
    (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) :
    (partitionMatroid E P (fun _ ↦ 1) hP).IsUnitPartitionMatroid :=
  let ⟨hS, _, hsub, hcovS, heq⟩ := partitionMatroid_eq_blocks E P (fun _ ↦ 1) hP hcov
  ⟨_, hS, hsub, hcovS, heq⟩

private lemma iso_partitionMatroid_transfer {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {S : Set (Set α)} (hS : S.PairwiseDisjoint id)
    (hsub : ∀ B ∈ S, B ⊆ M.E) (hcov : ⋃₀ S = M.E) (d : S → ℕ)
    (hM : M = partitionMatroid M.E (fun B : S ↦ B.val) d
      (pairwiseDisjoint_coe_of_pairwiseDisjoint hS)) :
    ∃ (S' : Set (Set β)) (hS' : S'.PairwiseDisjoint id) (d' : S' → ℕ),
      (∀ B' ∈ S', B' ⊆ N.E) ∧ ⋃₀ S' = N.E ∧ (∀ B' : S', ∃ B : S, d' B' = d B) ∧
        N = partitionMatroid N.E (fun B' : S' ↦ B'.val) d'
          (pairwiseDisjoint_coe_of_pairwiseDisjoint hS') := by
  let S' : Set (Set β) := e.image '' S
  have hS' : S'.PairwiseDisjoint id := fun _ ⟨B₁, hB₁, h₁⟩ _ ⟨B₂, hB₂, h₂⟩ hne ↦ by
    subst h₁; subst h₂
    have hd : Disjoint B₁ B₂ := hS hB₁ hB₂ fun h ↦ hne (congrArg e.image h)
    change Disjoint (e.image B₁) (e.image B₂)
    rw [disjoint_iff_inter_eq_empty, ← e.image_inter, hd.inter_eq, e.image_empty]
  have hsub' : ∀ B' ∈ S', B' ⊆ N.E := fun _ ⟨_, _, hB⟩ ↦ hB ▸ e.image_subset_ground _
  have hcov' : ⋃₀ S' = N.E := by
    ext y; simp only [S', sUnion_image, mem_iUnion]
    refine ⟨fun ⟨B, _, hy⟩ ↦ e.image_subset_ground B hy, fun hy ↦ ?_⟩
    obtain ⟨⟨x, hxM⟩, hx_eq⟩ := e.toEquiv.surjective ⟨y, hy⟩
    obtain ⟨B, hBS, hxB⟩ := mem_sUnion.mp (hcov.symm ▸ hxM)
    exact ⟨B, hBS, e.toEquiv ⟨x, hxM⟩, ⟨⟨x, hxM⟩, hxB, rfl⟩, congrArg Subtype.val hx_eq⟩
  have hsymm_mem (B' : S') : e.symm.image B'.val ∈ S := by
    obtain ⟨B, hBS, hBeq⟩ := B'.property; rwa [← hBeq, e.symm_image_image (hsub B hBS)]
  let d' : S' → ℕ := fun B' ↦ d ⟨e.symm.image B'.val, hsymm_mem B'⟩
  refine ⟨S', hS', d', hsub', hcov', fun B' ↦ ⟨⟨e.symm.image B'.val, hsymm_mem B'⟩, rfl⟩,
    ext_indep rfl fun J (hJE : J ⊆ N.E) ↦ ?_⟩
  let I := e.symm.image J; have hIE : I ⊆ M.E := e.symm.image_subset_ground J
  rw [← e.image_symm_image hJE, e.indep_image_iff hIE]; conv_lhs => rw [hM]
  rw [partitionMatroid_indep_iff_of_subset (by rw [← sUnion_eq_iUnion, hcov]),
    partitionMatroid_indep_iff_of_subset (by rw [← sUnion_eq_iUnion, hcov']),
    and_iff_right hIE, and_iff_right (e.image_subset_ground I)]
  refine ⟨fun h B' ↦ ?_, fun h B ↦ ?_⟩
  · rw [← e.image_symm_image (hsub' B'.val B'.property), ← e.image_inter,
      e.encard_image (inter_subset_left.trans hIE)]
    exact h ⟨e.symm.image B'.val, hsymm_mem B'⟩
  · have hd_eq : d' ⟨e.image B.val, B, B.property, rfl⟩ = d B := by
      simp only [d']; congr 1; exact Subtype.ext (e.symm_image_image (hsub B.val B.property))
    rw [← hd_eq, ← e.encard_image (inter_subset_left.trans hIE), e.image_inter]
    exact h ⟨e.image B.val, B, B.property, rfl⟩

private lemma iso_isPartitionMatroid_mp {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hM : M.IsPartitionMatroid) : N.IsPartitionMatroid :=
  let ⟨_, hS, d, hsub, hcov, hMeq⟩ := hM
  let ⟨S', hS', d', hsub', hcov', _, hNeq⟩ := iso_partitionMatroid_transfer e hS hsub hcov d hMeq
  ⟨S', hS', d', hsub', hcov', hNeq⟩

private lemma iso_isUnitPartitionMatroid_mp {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hM : M.IsUnitPartitionMatroid) : N.IsUnitPartitionMatroid :=
  let ⟨_, hS, hsub, hcov, hMeq⟩ := hM
  let ⟨S', hS', d', hsub', hcov', hd', hNeq⟩ :=
    iso_partitionMatroid_transfer e hS hsub hcov (fun _ ↦ 1) hMeq
  ⟨S', hS', hsub', hcov', (funext fun B' ↦ (hd' B').choose_spec : d' = _) ▸ hNeq⟩

/-- Matroid isomorphism existence (`IsIso`) preserves and reflects `IsPartitionMatroid`. -/
theorem IsIso.isPartitionMatroid_iff {N : Matroid β} (h : M.IsIso N) :
    M.IsPartitionMatroid ↔ N.IsPartitionMatroid :=
  h.elim fun e ↦ ⟨iso_isPartitionMatroid_mp e, iso_isPartitionMatroid_mp e.symm⟩

/-- Matroid isomorphism existence (`IsIso`) preserves and reflects `IsUnitPartitionMatroid`. -/
theorem IsIso.isUnitPartitionMatroid_iff {N : Matroid β} (h : M.IsIso N) :
    M.IsUnitPartitionMatroid ↔ N.IsUnitPartitionMatroid :=
  h.elim fun e ↦ ⟨iso_isUnitPartitionMatroid_mp e, iso_isUnitPartitionMatroid_mp e.symm⟩

/-- **Unit-Capacity Partition-Matroid Reduction Theorem**: every finite `k`-colorable partition
matroid `M` admits a reduction `N` that is a `k`-colorable unit-capacity partition matroid. -/
theorem IsPartitionMatroid.exists_isUnitPartitionMatroid_reduction [M.Finite]
    (hP : M.IsPartitionMatroid) (hcol : M.Colorable k) :
    ∃ N : Matroid α, N.IsReduction M ∧ N.IsUnitPartitionMatroid ∧ N.Colorable k := by
  classical
  obtain ⟨S, hS, d, hS_sub, hS_cov, hM_eq⟩ := hP
  obtain ⟨c, hc⟩ := (colorable_iff_exists_isColoring_coe M k).mp hcol
  let C : Fin k → Set α := fun i ↦ {e : α | ∃ he : e ∈ M.E, c ⟨e, he⟩ = i}
  have hC_fin (B : S) (i : Fin k) : (C i ∩ B.val).Finite :=
    M.ground_finite.subset (inter_subset_right.trans (hS_sub B.val B.property))
  have hC_ncard_le (B : S) (i : Fin k) : (C i ∩ B.val).ncard ≤ d B := by
    have hind : M.Indep (C i) := hc i; rw [hM_eq, partitionMatroid_indep_iff] at hind
    have henc := hind.2.2 B; rwa [← (hC_fin B i).cast_ncard_eq, Nat.cast_le] at henc
  let σ : (B : S) → (i : Fin k) → ↑(C i ∩ B.val) ≃ Fin (C i ∩ B.val).ncard := fun B i ↦
    let _ : Fintype ↑(C i ∩ B.val) := (hC_fin B i).fintype
    Fintype.equivFinOfCardEq (by rw [ncard_eq_toFinset_card']; simp)
  let P : (Σ B : S, Fin (d B)) → Set α := fun p ↦
    {e : α | ∃ (he : e ∈ M.E) (hB : e ∈ p.1.val), (σ p.1 (c ⟨e, he⟩) ⟨e, ⟨⟨he, rfl⟩, hB⟩⟩).val =
        p.2.val}
  have hP_disj : Pairwise (Disjoint on P) := fun p₁ p₂ hp ↦ disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨_, he₁B, hval₁⟩ := he₁; obtain ⟨_, he₂B, hval₂⟩ := he₂
    have hB_eq : p₁.1 = p₂.1 := Subtype.ext <|
      by_contra fun hne ↦ (hS p₁.1.property p₂.1.property hne).le_bot ⟨he₁B, he₂B⟩
    rcases p₁ with ⟨B₁, t₁⟩; rcases p₂ with ⟨B₂, t₂⟩; dsimp only at hB_eq he₁B he₂B hval₁ hval₂
    subst hB_eq; exact hp (congrArg (Sigma.mk B₁) (Fin.ext (hval₁.symm.trans hval₂)))
  have hP_cov : M.E ⊆ ⋃ p, P p := fun e he ↦ by
    obtain ⟨B, hBS, heB⟩ := mem_sUnion.mp (hS_cov.symm ▸ he)
    have hlt := lt_of_lt_of_le (σ ⟨B, hBS⟩ (c ⟨e, he⟩) ⟨e, ⟨⟨he, rfl⟩, heB⟩⟩).isLt
      (hC_ncard_le ⟨B, hBS⟩ (c ⟨e, he⟩))
    exact mem_iUnion.mpr ⟨⟨⟨B, hBS⟩, ⟨_, hlt⟩⟩, he, heB, rfl⟩
  refine ⟨partitionMatroid M.E P (fun _ ↦ 1) hP_disj, ⟨rfl, fun I hI ↦ ?_⟩,
    isUnitPartitionMatroid_partitionMatroid_one M.E P hP_disj hP_cov, ⟨C, fun i ↦ ?_, ?_⟩⟩
  · rw [partitionMatroid_indep_iff_of_subset hP_cov] at hI
    rw [hM_eq, partitionMatroid_indep_iff_of_subset (by rw [← sUnion_eq_iUnion, hS_cov])]
    refine ⟨hI.1, fun B ↦ (encard_le_encard ?_).trans
      (encard_iUnion_fin_le fun t ↦ by simpa using hI.2 ⟨B, t⟩)⟩
    rintro e ⟨heI, heB⟩; have heE : e ∈ M.E := hI.1 heI
    have hlt := lt_of_lt_of_le (σ B (c ⟨e, heE⟩) ⟨e, ⟨⟨heE, rfl⟩, heB⟩⟩).isLt
      (hC_ncard_le B (c ⟨e, heE⟩))
    have ht : e ∈ I ∩ P ⟨B, ⟨_, hlt⟩⟩ := ⟨heI, heE, heB, rfl⟩; exact mem_iUnion.mpr ⟨⟨_, hlt⟩, ht⟩
  · rw [partitionMatroid_indep_iff_of_subset hP_cov]
    refine ⟨fun _ h ↦ h.1, fun ⟨B, t⟩ ↦ ?_⟩; rw [Nat.cast_one, encard_le_one_iff]
    rintro x₁ x₂ ⟨⟨hx₁E, hx₁c⟩, _, hx₁B, hval₁⟩ ⟨⟨hx₂E, hx₂c⟩, _, hx₂B, hval₂⟩
    have hσ {j : Fin k} (hj : j = i) (x : α) (h1 : x ∈ C j ∩ B.val) (h2 : x ∈ C i ∩ B.val) :
        (σ B j ⟨x, h1⟩).val = (σ B i ⟨x, h2⟩).val := by subst hj; rfl
    have h1 := (hσ hx₁c x₁ ⟨⟨_, rfl⟩, hx₁B⟩ ⟨⟨hx₁E, hx₁c⟩, hx₁B⟩).symm.trans hval₁
    have h2 := (hσ hx₂c x₂ ⟨⟨_, rfl⟩, hx₂B⟩ ⟨⟨hx₂E, hx₂c⟩, hx₂B⟩).symm.trans hval₂
    exact congrArg Subtype.val ((σ B i).injective (Fin.ext (h1.trans h2.symm)))
  · ext e; simp only [C, mem_iUnion, mem_ofPred_eq, partitionMatroid_ground]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c ⟨e, he⟩, he, rfl⟩⟩

private lemma unitPartition_block_card_le {N : Matroid α} {S : Set (Set α)}
    (hS : S.PairwiseDisjoint id) (hcov : ⋃₀ S = N.E)
    (hN : N = partitionMatroid N.E (fun B : S ↦ B.val) (fun _ ↦ 1)
      (pairwiseDisjoint_coe_of_pairwiseDisjoint hS))
    (hcol : N.Colorable k) (Efin : Finset α)
    (p : α → Set α) (hp : ∀ e ∈ Efin, p e ∈ S ∧ e ∈ p e) (e : α) (he : e ∈ Efin) :
    (Digraph.fiber Efin p (p e)).card ≤ k := by
  obtain ⟨Is, hIs, hunion⟩ := hcol; have hpS : p e ∈ S := (hp e he).1
  refine Nat.cast_le.mp <|
    ((encard_coe_eq_coe_finsetCard _).symm.le.trans (encard_le_encard fun x hx ↦
      (Digraph.mem_fiber_iff.mp hx).2 ▸ (hp x (Digraph.mem_fiber_iff.mp hx).1).2)).trans <|
    (encard_le_encard (t := ⋃ i : Fin k, (Is i ∩ p e)) fun x hx ↦
      let ⟨i, hi⟩ := mem_iUnion.mp (hunion.symm ▸ (hcov ▸ subset_sUnion_of_mem hpS) hx)
      mem_iUnion.mpr ⟨i, hi, hx⟩).trans <| encard_iUnion_fin_le fun i ↦ ?_
  have hi := hIs i; rw [hN, partitionMatroid_indep_iff] at hi; simpa using hi.2.2 ⟨p e, hpS⟩

private lemma unitPartition_indep_of_inj {N : Matroid α} {S : Set (Set α)}
    (hS : S.PairwiseDisjoint id) (hcov : ⋃₀ S = N.E)
    (hN : N = partitionMatroid N.E (fun B : S ↦ B.val) (fun _ ↦ 1)
      (pairwiseDisjoint_coe_of_pairwiseDisjoint hS))
    {Efin : Finset α} (hmem : ∀ e, e ∈ N.E → e ∈ Efin) {p : α → Set α}
    (hp : ∀ e ∈ Efin, p e ∈ S ∧ e ∈ p e) {c : α → ℕ}
    (hdiff : ∀ e₁ ∈ Efin, ∀ e₂ ∈ Efin, e₁ ≠ e₂ → p e₁ = p e₂ → c e₁ ≠ c e₂) :
    N.IsColoring c := fun g ↦ by
  rw [hN, partitionMatroid_indep_iff_of_subset (by rw [← sUnion_eq_iUnion, hcov])]
  refine ⟨fun _ h ↦ h.1, fun B ↦ ?_⟩; rw [Nat.cast_one, encard_le_one_iff]
  rintro e₁ e₂ ⟨⟨he₁E, hc₁⟩, he₁B⟩ ⟨⟨he₂E, hc₂⟩, he₂B⟩; by_contra hne
  have hp₁ : p e₁ = B.val := by_contra fun hne_B ↦
    (hS (hp e₁ (hmem e₁ he₁E)).1 B.property hne_B).le_bot ⟨(hp e₁ (hmem e₁ he₁E)).2, he₁B⟩
  have hp₂ : p e₂ = B.val := by_contra fun hne_B ↦
    (hS (hp e₂ (hmem e₂ he₂E)).1 B.property hne_B).le_bot ⟨(hp e₂ (hmem e₂ he₂E)).2, he₂B⟩
  exact hdiff e₁ (hmem e₁ he₁E) e₂ (hmem e₂ he₂E) hne (hp₁.trans hp₂.symm) (hc₁.trans hc₂.symm)

/-- **Galvin's Theorem for Unit-Capacity Partition Matroids**: if `N₁, N₂` are finite unit-capacity
partition matroids on `N₁.E = N₂.E` that are `k₁`- and `k₂`-colorable, then `(N₁, N₂)` is
commonly `max k₁ k₂`-choosable. -/
theorem IsUnitPartitionMatroid.isCommonChoosable_of_colorable [N₁.Finite]
    (hU₁ : N₁.IsUnitPartitionMatroid) (hU₂ : N₂.IsUnitPartitionMatroid)
    (hE : N₁.E = N₂.E) (hcol₁ : N₁.Colorable k₁) (hcol₂ : N₂.Colorable k₂) :
    N₁.IsCommonChoosable N₂ (max k₁ k₂) := by
  classical
  obtain ⟨S₁, hS₁, _, hcov₁, hN₁⟩ := hU₁; obtain ⟨S₂, hS₂, _, hcov₂, hN₂⟩ := hU₂
  refine ⟨hE, fun L hL ↦ ⟨hE, ?_⟩⟩
  let Efin : Finset α := N₁.ground_finite.toFinset
  let p : α → Set α := fun e ↦
    if he : e ∈ N₁.E then Classical.choose (mem_sUnion.mp (hcov₁.symm ▸ he)) else ∅
  let q : α → Set α := fun e ↦
    if he : e ∈ N₂.E then Classical.choose (mem_sUnion.mp (hcov₂.symm ▸ he)) else ∅
  have hp_spec : ∀ e ∈ Efin, p e ∈ S₁ ∧ e ∈ p e := fun e he ↦ by
    have he₁ : e ∈ N₁.E := N₁.ground_finite.mem_toFinset.mp he
    simpa [p, he₁] using Classical.choose_spec (mem_sUnion.mp (hcov₁.symm ▸ he₁))
  have hq_spec : ∀ e ∈ Efin, q e ∈ S₂ ∧ e ∈ q e := fun e he ↦ by
    have he₂ : e ∈ N₂.E := hE ▸ N₁.ground_finite.mem_toFinset.mp he
    simpa [q, he₂] using Classical.choose_spec (mem_sUnion.mp (hcov₂.symm ▸ he₂))
  obtain ⟨c, hcL, hcdiff⟩ := SimpleGraph.exists_bipartite_edge_list_coloring Efin p q L
    fun e he ↦ by
    rw [hL e (N₁.ground_finite.mem_toFinset.mp he)]
    exact max_le
      ((unitPartition_block_card_le hS₁ hcov₁ hN₁ hcol₁ Efin p hp_spec e he).trans
        (le_max_left _ _))
      ((unitPartition_block_card_le hS₂ hcov₂ hN₂ hcol₂ Efin q hq_spec e he).trans
        (le_max_right _ _))
  exact ⟨c, fun e he ↦ hcL e (N₁.ground_finite.mem_toFinset.mpr he),
    unitPartition_indep_of_inj hS₁ hcov₁ hN₁ (fun _ h ↦ N₁.ground_finite.mem_toFinset.mpr h)
      hp_spec (fun e₁ h₁ e₂ h₂ hne hp ↦ hcdiff e₁ h₁ e₂ h₂ hne (Or.inl hp)),
    unitPartition_indep_of_inj hS₂ hcov₂ hN₂ (fun _ h ↦ N₁.ground_finite.mem_toFinset.mpr (hE ▸ h))
      hq_spec (fun e₁ h₁ e₂ h₂ hne hq ↦ hcdiff e₁ h₁ e₂ h₂ hne (Or.inr hq))⟩

/-- For two finite unit-capacity partition matroids `N₁` and `N₂`, their common list chromatic
number equals their common chromatic number. -/
theorem IsUnitPartitionMatroid.commonListChromaticNumber_eq_commonChromaticNumber [N₁.Finite]
    (hU₁ : N₁.IsUnitPartitionMatroid) (hU₂ : N₂.IsUnitPartitionMatroid) :
    N₁.commonListChromaticNumber N₂ = N₁.commonChromaticNumber N₂ := by
  refine le_antisymm ?_ (commonChromaticNumber_le_commonListChromaticNumber N₁ N₂)
  simp only [commonChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  have hch := hU₁.isCommonChoosable_of_colorable hU₂ hk.1 hk.colorable_left hk.colorable_right
  rw [max_self] at hch; exact hch.commonListChromaticNumber_le

/-- Reduction upper bound via Galvin's theorem for `k₁`- and `k₂`-colorable unit-capacity
partition-matroid reductions `N₁, N₂` of `M₁, M₂` on a common ground set. -/
theorem IsUnitPartitionMatroid.commonListChromaticNumber_le_of_isReduction [N₁.Finite]
    (hU₁ : N₁.IsUnitPartitionMatroid) (hU₂ : N₂.IsUnitPartitionMatroid)
    (hr₁ : N₁.IsReduction M₁) (hr₂ : N₂.IsReduction M₂) (hE : M₁.E = M₂.E)
    (hcol₁ : N₁.Colorable k₁) (hcol₂ : N₂.Colorable k₂) :
    M₁.commonListChromaticNumber M₂ ≤ max k₁ k₂ :=
  (isCommonChoosable_of_isReduction hr₁ hr₂
    (hU₁.isCommonChoosable_of_colorable hU₂ (hr₁.1.trans (hE.trans hr₂.1.symm)) hcol₁ hcol₂)
  ).commonListChromaticNumber_le
end ReductionAndPartition

/-! ### 5. Non-Vacuity, Non-Tautology, and Sharpness Witnesses -/
section Witnesses
private lemma unifOn_one_isUnitPartitionMatroid {α : Type*} (E : Set α) :
    (unifOn E 1).IsUnitPartitionMatroid := by
  have hP : Pairwise (Disjoint on fun _ : Unit ↦ E) := fun _ _ h ↦ (h rfl).elim
  have hcov : E ⊆ ⋃ _ : Unit, E := fun x hx ↦ mem_iUnion.mpr ⟨(), hx⟩
  have heq : unifOn E 1 = partitionMatroid E (fun _ : Unit ↦ E) (fun _ ↦ 1) hP := by
    refine ext_indep rfl fun I (hIE : I ⊆ E) ↦ ?_
    rw [unifOn_indep_iff, partitionMatroid_indep_iff_of_subset hcov, and_iff_right hIE,
      and_iff_right hIE]
    exact ⟨fun h _ ↦ by simpa [inter_eq_self_of_subset_left hIE] using h,
      fun h ↦ by simpa [inter_eq_self_of_subset_left hIE] using h ()⟩
  exact heq ▸ isUnitPartitionMatroid_partitionMatroid_one E (fun _ : Unit ↦ E) hP hcov

/-- Concrete benchmark on `unif 1 2`: unit-capacity partition matroid with `chromaticNumber = 2`,
`listChromaticNumber = 2`, and `¬ Colorable 1`. -/
theorem unif_one_two_coloring_witness :
    (unif 1 2).IsUnitPartitionMatroid ∧ (unif 1 2).chromaticNumber = 2 ∧
      (unif 1 2).listChromaticNumber = 2 ∧ ¬ (unif 1 2).Colorable 1 := by
  have hunit : (unif 1 2).IsUnitPartitionMatroid := by
    rw [unif_def]; exact unifOn_one_isUnitPartitionMatroid _
  have hnot1 : ¬ (unif 1 2).Colorable 1 := by
    rw [colorable_one_iff, unif_indep_iff, unif_ground, encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  have _ : (unif 1 2).Loopless := hunit.loopless
  have hch2 : (unif 1 2).IsChoosable 2 := by
    have h := Loopless.isChoosable_ncard (unif 1 2)
    rwa [show (unif 1 2).E.ncard = 2 by simp [unif_ground]] at h
  have hchi_eq : (unif 1 2).chromaticNumber = 2 := by
    refine le_antisymm hch2.colorable.chromaticNumber_le ?_
    refine (le_chromaticNumber_iff _).mpr fun n hn ↦ ?_
    by_contra! hlt; exact hnot1 (hn.mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)))
  exact ⟨hunit, hchi_eq,
    le_antisymm hch2.listChromaticNumber_le (hchi_eq ▸ chromaticNumber_le_listChromaticNumber _),
    hnot1⟩

/-- Non-vacuity and strict reduction witness on any `[Nontrivial α]`. -/
theorem exists_nontrivial_unitPartition_reduction_witness (α : Type*) [Nontrivial α] :
    ∃ N M : Matroid α, N.Finite ∧ M.Finite ∧ N.IsReduction M ∧ ¬ M.IsReduction N ∧
      N.IsUnitPartitionMatroid ∧ N.commonChromaticNumber M = 2 ∧
      N.commonListChromaticNumber M = 2 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}; have hEfin : E.Finite := (finite_singleton b).insert a
  let N : Matroid α := unifOn E 1; let M : Matroid α := freeOn E
  have hnot_red : ¬ M.IsReduction N := fun h ↦ by
    have hle := (unifOn_indep_iff.mp (h.2 E (freeOn_indep Subset.rfl))).2
    rw [encard_pair hab, Nat.cast_one] at hle; exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hle
  have hU_N : N.IsUnitPartitionMatroid := unifOn_one_isUnitPartitionMatroid E
  have hU_M : M.IsUnitPartitionMatroid := by
    let P : Bool → Set α | true => {a} | false => {b}
    have hPM : Pairwise (Disjoint on P) := fun x y hxy ↦ by
      cases x <;> cases y <;> simp [P, Function.onFun, hab, hab.symm] at hxy ⊢
    have hcovM : E ⊆ ⋃ i, P i := fun x hx ↦
      hx.elim (fun hxa ↦ mem_iUnion.mpr ⟨true, hxa ▸ mem_singleton a⟩)
        (fun hxb ↦ mem_iUnion.mpr ⟨false, (mem_singleton_iff.mp hxb) ▸ mem_singleton b⟩)
    have hM_part : M = partitionMatroid E P (fun _ ↦ 1) hPM := by
      refine ext_indep rfl fun I (hIE : I ⊆ E) ↦ ?_
      rw [freeOn_indep_iff, partitionMatroid_indep_iff_of_subset hcovM, and_iff_right hIE]
      exact iff_of_true hIE fun i ↦ by cases i <;>
        exact (encard_le_encard inter_subset_right).trans (by simp [P])
    exact hM_part ▸ isUnitPartitionMatroid_partitionMatroid_one E P hPM hcovM
  have _ : N.Finite := ⟨hEfin⟩; have _ : N.Loopless := hU_N.loopless
  have _ : M.Loopless := hU_M.loopless
  have hch2 : N.IsCommonChoosable M 2 := by
    have h := Loopless.isCommonChoosable_ncard N M rfl
    rwa [show N.E.ncard = 2 from ncard_pair hab] at h
  have hnot1 : ¬ N.CommonColorable M 1 := fun h ↦ by
    have hN1 := h.colorable_left
    rw [colorable_one_iff, unifOn_ground, unifOn_indep_iff, encard_pair hab, Nat.cast_one] at hN1
    exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hN1.2
  have hchi : N.commonChromaticNumber M = 2 := by
    refine le_antisymm hch2.commonColorable.commonChromaticNumber_le ?_
    simp only [commonChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff]
    intro n hn; by_contra! hlt; exact hnot1 (hn.mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)))
  exact ⟨N, M, ⟨hEfin⟩, ⟨hEfin⟩, ⟨rfl, fun _ hI ↦ freeOn_indep (unifOn_indep_iff.mp hI).1⟩,
    hnot_red, hU_N, hchi, (hU_N.commonListChromaticNumber_eq_commonChromaticNumber hU_M).trans hchi⟩

/-- Negative loop witness on any `[Nontrivial α]`: `loopyOn {a}` is a finite nonempty partition
matroid that fails `IsUnitPartitionMatroid`, `Colorable`, and `IsChoosable`. -/
theorem exists_loopyOn_coloring_obstruction (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Finite ∧ M.Nonempty ∧ M.IsPartitionMatroid ∧ ¬ M.IsUnitPartitionMatroid ∧
      (∀ k : ℕ, ¬ M.Colorable k) ∧ (∀ k : ℕ, ¬ M.IsChoosable k) ∧
      M.chromaticNumber = ⊤ ∧ M.listChromaticNumber = ⊤ := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let M : Matroid α := loopyOn {a}; have _ : M.Finite := ⟨finite_singleton a⟩
  have hnot_loop : ¬ M.Loopless := by simp [M, loopyOn_isLoopless_iff]
  have hpart : M.IsPartitionMatroid := by
    have hP : Pairwise (Disjoint on fun _ : Unit ↦ ({a} : Set α)) := fun _ _ h ↦ (h rfl).elim
    have hcov : ({a} : Set α) ⊆ ⋃ _ : Unit, ({a} : Set α) := fun x hx ↦ mem_iUnion.mpr ⟨(), hx⟩
    have heq : M = partitionMatroid {a} (fun _ : Unit ↦ {a}) (fun _ ↦ 0) hP := by
      refine ext_indep rfl fun I (hI : I ⊆ {a}) ↦ ?_
      rw [loopyOn_indep_iff, partitionMatroid_indep_iff_of_subset hcov, and_iff_right hI]
      simp [inter_eq_self_of_subset_left hI]
    exact heq ▸ isPartitionMatroid_partitionMatroid {a} (fun _ : Unit ↦ {a}) (fun _ ↦ 0) hP hcov
  exact ⟨M, ⟨finite_singleton a⟩, ⟨⟨a, mem_singleton a⟩⟩, hpart, fun h ↦ hnot_loop h.loopless,
    fun _ h ↦ hnot_loop h.loopless, fun _ h ↦ hnot_loop h.loopless,
    by_contra fun h ↦ hnot_loop ((chromaticNumber_ne_top_iff_loopless M).mp h),
    by_contra fun h ↦ hnot_loop ((listChromaticNumber_ne_top_iff_loopless M).mp h)⟩
end Witnesses

end Matroid
