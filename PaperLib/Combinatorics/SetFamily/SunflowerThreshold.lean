module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extremal Sunflower Thresholds and Canonical Sunflower Conjectures

This module develops the extremal sunflower thresholds `PaperLib.Finset.sunflowerThreshold` and
`PaperLib.Finset.shiftedSunflowerThreshold`, establishes their ground-set transport, Erdős–Rado
upper bound, partite transversal lower bound, and exact boundary values, states the canonical open
sunflower conjectures under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
records concrete `[Nontrivial]` separation and shadow-equality witnesses:

1. **Extremal sunflower thresholds**:
   `PaperLib.Finset.sunflowerThreshold k s` and `PaperLib.Finset.shiftedSunflowerThreshold k s`
   (the least `m` forcing every, resp. every left-compressed, `k`-uniform family on `Fin n` of
   size strictly exceeding `m` to contain a proper `s`-sunflower), arbitrary ground-type transfer
   via `Finset.equivFin` and `Fintype.orderIsoFinOfCardEq`, the Erdős–Rado upper bound
   `(s - 1) ^ k * k!`, the `k`-partite transversal lower bound `(s - 1) ^ k` (`1 ≤ k`, `1 ≤ s`),
   and exact small evaluations (`s = 0`, `s = 1`, `k = 0`, `s = 2`).
2. **Canonical open sunflower conjectures**:
   `PaperLib.Finset.ErdosRadoSunflowerConjecture` and `PaperLib.Finset.WeakSunflowerConjecture`
   formalized under standard Lean axioms, together with natural-number base and multiplicative-
   constant equivalences.
3. **Concrete `[Nontrivial]` witnesses**:
   attaining equality in the shadow–sunflower inequality on `Fin 4`
   (`PaperLib.Finset.exists_nontrivial_shadow_sunflower_witness_fin_four`) and separating
   `IsProperSunflower` from `IsSunflower` with exact `sunflowerNum` evaluations on `Finset ℤ`
   (`PaperLib.Sunflower.exists_nontrivial_finset_int_proper_sunflower_sep`).

## Main declarations

- `PaperLib.Finset.sunflowerThreshold`, `PaperLib.Finset.sunflowerThreshold_def`,
  `PaperLib.Finset.shiftedSunflowerThreshold`, `PaperLib.Finset.shiftedSunflowerThreshold_def`,
  `PaperLib.Finset.sunflowerThreshold_le_iff`, `PaperLib.Finset.shiftedSunflowerThreshold_le_iff`,
  `PaperLib.Finset.exists_isProperSunflower_of_sunflowerThreshold_lt`,
  `PaperLib.Finset.exists_isProperSunflower_of_shiftedSunflowerThreshold_lt`,
  `PaperLib.Finset.le_sunflowerThreshold_of_not_exists`,
  `PaperLib.Finset.le_shiftedSunflowerThreshold_of_not_exists`,
  `PaperLib.Finset.shiftedSunflowerThreshold_le_sunflowerThreshold`,
  `PaperLib.Finset.sunflowerThreshold_le_factorial_mul_pow`,
  `PaperLib.Finset.pow_le_sunflowerThreshold`, `PaperLib.Finset.sunflowerThreshold_zero_right`,
  `PaperLib.Finset.shiftedSunflowerThreshold_zero_right`,
  `PaperLib.Finset.sunflowerThreshold_one_right`,
  `PaperLib.Finset.shiftedSunflowerThreshold_one_right`,
  `PaperLib.Finset.sunflowerThreshold_zero_left`,
  `PaperLib.Finset.shiftedSunflowerThreshold_zero_left`,
  `PaperLib.Finset.sunflowerThreshold_two_right`: extremal sunflower thresholds, bounds, and exact
  small evaluations.
- `PaperLib.Finset.ErdosRadoSunflowerConjecture`,
  `PaperLib.Finset.erdosRadoSunflowerConjecture_def`,
  `PaperLib.Finset.erdosRadoSunflowerConjecture_iff_nat`,
  `PaperLib.Finset.WeakSunflowerConjecture`, `PaperLib.Finset.weakSunflowerConjecture_def`,
  `PaperLib.Finset.weakSunflowerConjecture_iff_const`: canonical open sunflower conjectures.
- `PaperLib.Finset.exists_nontrivial_shadow_sunflower_witness_fin_four`,
  `PaperLib.Sunflower.exists_nontrivial_finset_int_proper_sunflower_sep`: concrete `[Nontrivial]`
  witnesses.

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. **35**
  (1960), 85–90, doi:10.1112/jlms/s1-35.1.85.
- P. Erdős and E. Szemerédi, *Combinatorial properties of systems of sets*, J. Combin. Theory
  Ser. A **24** (1978), no. 3, 308–313, doi:10.1016/0097-3165(78)90060-2.
- R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*, Annals of
  Mathematics **194** (2021), no. 3, 795–815, doi:10.4007/annals.2021.194.3.5.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
- P. Frankl and N. Tokushige, *Extremal Problems for Finite Sets*, American Mathematical Society,
  2018, doi:10.1090/stml/086.
* Ting-Wei Chao, Zixiang Xu, Chi Hoi Yip, Shengtong Zhang, *Uniform set systems with small
  VC-dimension*, arXiv:2501.13850 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, sunflower threshold, Erdős-Rado conjecture, weak sunflower conjecture
-/

public section

open scoped FinsetFamily

namespace PaperLib

namespace Finset

open _root_.Finset

/-! ### 4. Extremal Sunflower Thresholds, Erdős–Rado Bounds, and Exact Values -/

section Thresholds

/-- The extremal sunflower threshold `f(k, s)`: the least `m : ℕ` such that every `k`-uniform
finite family on `Fin n` with cardinality strictly exceeding `m` contains a proper `s`-sunflower. -/
noncomputable def sunflowerThreshold (k s : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
    (ℱ : Set (Finset (Fin n))).Sized k → m < #ℱ →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n)))}

/-- Definitional equality unfolding `Finset.sunflowerThreshold`. -/
theorem sunflowerThreshold_def (k s : ℕ) :
    sunflowerThreshold k s =
      sInf {m : ℕ | ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        (ℱ : Set (Finset (Fin n))).Sized k → m < #ℱ →
          ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n)))} := by
  rfl

/-- The shifted sunflower threshold `f_sh(k, s)`: the least `m : ℕ` such that every left-compressed
`k`-uniform finite family on `Fin n` with cardinality strictly exceeding `m` contains a proper
`s`-sunflower. -/
noncomputable def shiftedSunflowerThreshold (k s : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
    (ℱ : Set (Finset (Fin n))).Sized k → ℱ.IsLeftCompressed → m < #ℱ →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n)))}

/-- Definitional equality unfolding `Finset.shiftedSunflowerThreshold`. -/
theorem shiftedSunflowerThreshold_def (k s : ℕ) :
    shiftedSunflowerThreshold k s =
      sInf {m : ℕ | ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        (ℱ : Set (Finset (Fin n))).Sized k → ℱ.IsLeftCompressed → m < #ℱ →
          ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n)))} := by
  rfl

private lemma card_le_one_of_sized_zero {α : Type*} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized 0) : #ℱ ≤ 1 := by
  have hsub : ℱ ⊆ {∅} := fun A hA ↦ mem_singleton.mpr (card_eq_zero.mp (hsz hA))
  exact (card_le_card hsub).trans_eq (card_singleton ∅)

private lemma exists_isProperSunflower_of_sized_factorial_mul_pow {α : Type*} [DecidableEq α]
    {k s : ℕ} {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hcard : (s - 1) ^ k * k.factorial < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos s with rfl | _hs
    · exact ⟨∅, empty_subset ℱ, card_empty, by simp⟩
    · have h1 : #ℱ ≤ 1 := card_le_one_of_sized_zero hsz
      simp only [pow_zero, Nat.factorial_zero, mul_one] at hcard
      omega
  · obtain ⟨𝒮, h𝒮ℱ, h𝒮card, h𝒮sun⟩ := exists_sunflower_of_sized_of_card_lt hsz hcard
    exact ⟨𝒮, h𝒮ℱ, h𝒮card,
      (isProperSunflower_iff_isSunflower_of_sized hk (hsz.mono (coe_subset.mpr h𝒮ℱ))).mpr h𝒮sun⟩

private lemma sunflowerThreshold_set_nonempty (k s : ℕ) :
    {m : ℕ | ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
      (ℱ : Set (Finset (Fin n))).Sized k → m < #ℱ →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n)))}.Nonempty :=
  ⟨(s - 1) ^ k * k.factorial, fun _ _ hsz hcard ↦
    exists_isProperSunflower_of_sized_factorial_mul_pow hsz hcard⟩

private lemma shiftedSunflowerThreshold_set_nonempty (k s : ℕ) :
    {m : ℕ | ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
      (ℱ : Set (Finset (Fin n))).Sized k → ℱ.IsLeftCompressed → m < #ℱ →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n)))}.Nonempty :=
  ⟨(s - 1) ^ k * k.factorial, fun _ _ hsz _ hcard ↦
    exists_isProperSunflower_of_sized_factorial_mul_pow hsz hcard⟩

/-- Characterization of `sunflowerThreshold k s ≤ m`: every `k`-uniform family on `Fin n` with
more than `m` members contains a proper `s`-sunflower. -/
theorem sunflowerThreshold_le_iff {k s m : ℕ} :
    sunflowerThreshold k s ≤ m ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        (ℱ : Set (Finset (Fin n))).Sized k → m < #ℱ →
          ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n))) := by
  refine ⟨fun h n ℱ hsz hm ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact Nat.sInf_mem (sunflowerThreshold_set_nonempty k s) n ℱ hsz (h.trans_lt hm)

/-- Characterization of `shiftedSunflowerThreshold k s ≤ m`: every left-compressed `k`-uniform
family on `Fin n` with more than `m` members contains a proper `s`-sunflower. -/
theorem shiftedSunflowerThreshold_le_iff {k s m : ℕ} :
    shiftedSunflowerThreshold k s ≤ m ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        (ℱ : Set (Finset (Fin n))).Sized k → ℱ.IsLeftCompressed → m < #ℱ →
          ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n))) := by
  refine ⟨fun h n ℱ hsz hlc hm ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact Nat.sInf_mem (shiftedSunflowerThreshold_set_nonempty k s) n ℱ hsz hlc (h.trans_lt hm)

private lemma card_subtype_eq_of_subset {α : Type*} [DecidableEq α] {A U : Finset α}
    (hAU : A ⊆ U) : #(A.subtype (· ∈ U)) = #A := by
  rw [← card_map (Function.Embedding.subtype (· ∈ U))]
  congr 1
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAU hx, hx⟩⟩

private lemma transport_finset_biUnion_eq {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (e : ↥(ℱ.biUnion id) ≃ Fin #(ℱ.biUnion id)) :
    let U : Finset α := ℱ.biUnion id
    let g : Fin #U ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let 𝒢 : Finset (Finset (Fin #U)) := ℱ.image fun A ↦ (A.subtype (· ∈ U)).map e.toEmbedding
    𝒢.image (_root_.Finset.map g) = ℱ ∧ #𝒢 = #ℱ ∧ (𝒢 : Set (Finset (Fin #U))).Sized k := by
  intro U g 𝒢
  have hrestore : ∀ A ∈ ℱ, ((A.subtype (· ∈ U)).map e.toEmbedding).map g = A := by
    intro A hA
    ext x
    simp only [g, mem_map, mem_subtype, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype]
    refine ⟨?_, fun hxA ↦ ?_⟩
    · rintro ⟨_, ⟨⟨y, hyU⟩, hyA, rfl⟩, rfl⟩
      simpa using hyA
    · have hxU : x ∈ U := mem_biUnion.mpr ⟨A, hA, hxA⟩
      exact ⟨e ⟨x, hxU⟩, ⟨⟨x, hxU⟩, hxA, rfl⟩, by simp⟩
  have h𝒢_img : 𝒢.image (_root_.Finset.map g) = ℱ := by
    ext A
    simp only [𝒢, mem_image]
    refine ⟨?_, fun hA ↦ ⟨(A.subtype (· ∈ U)).map e.toEmbedding, ⟨A, hA, rfl⟩, hrestore A hA⟩⟩
    rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    rwa [hrestore B hB]
  have h𝒢_card : #𝒢 = #ℱ := by
    rw [← h𝒢_img, card_image_of_injective _ (map_injective g)]
  have h𝒢_sz : (𝒢 : Set (Finset (Fin #U))).Sized k := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [card_map, card_subtype_eq_of_subset (A := A) (U := U)
      (fun x hx ↦ mem_biUnion.mpr ⟨A, hA, hx⟩), hsz hA]
  exact ⟨h𝒢_img, h𝒢_card, h𝒢_sz⟩

/-- Any `k`-uniform family `ℱ : Finset (Finset α)` over an arbitrary `[DecidableEq α]` ground
type satisfying `sunflowerThreshold k s < #ℱ` contains a proper `s`-sunflower. -/
theorem exists_isProperSunflower_of_sunflowerThreshold_lt {α : Type*} [DecidableEq α] {k s : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hcard : sunflowerThreshold k s < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) := by
  let U : Finset α := ℱ.biUnion id
  let e : ↥U ≃ Fin #U := U.equivFin
  let g : Fin #U ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let 𝒢 : Finset (Finset (Fin #U)) := ℱ.image fun A ↦ (A.subtype (· ∈ U)).map e.toEmbedding
  obtain ⟨h𝒢_img, h𝒢_card, h𝒢_sz⟩ := transport_finset_biUnion_eq hsz e
  obtain ⟨𝒮', h𝒮'𝒢, h𝒮'card, h𝒮'prop⟩ :=
    sunflowerThreshold_le_iff.mp le_rfl #U 𝒢 h𝒢_sz (h𝒢_card ▸ hcard)
  refine ⟨𝒮'.image (_root_.Finset.map g), ?_, ?_,
    Sunflower.IsProperSunflower.image_map_embedding h𝒮'prop g⟩
  · calc 𝒮'.image (_root_.Finset.map g)
        ⊆ 𝒢.image (_root_.Finset.map g) := image_subset_image h𝒮'𝒢
      _ = ℱ := h𝒢_img
  · rw [card_image_of_injective _ (map_injective g), h𝒮'card]

/-- Any left-compressed `k`-uniform family `ℱ : Finset (Finset α)` over a linearly ordered ground
type satisfying `shiftedSunflowerThreshold k s < #ℱ` contains a proper `s`-sunflower. -/
theorem exists_isProperSunflower_of_shiftedSunflowerThreshold_lt {α : Type*} [LinearOrder α]
    {k s : ℕ} {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hlc : ℱ.IsLeftCompressed) (hcard : shiftedSunflowerThreshold k s < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) := by
  let U : Finset α := ℱ.biUnion id
  let eIso : ↥U ≃o Fin #U := (Fintype.orderIsoFinOfCardEq (α := ↥U) (Fintype.card_coe U)).symm
  let g : Fin #U ↪ α := eIso.toEquiv.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let 𝒢 : Finset (Finset (Fin #U)) :=
    ℱ.image fun A ↦ (A.subtype (· ∈ U)).map eIso.toEquiv.toEmbedding
  obtain ⟨h𝒢_img, h𝒢_card, h𝒢_sz⟩ := transport_finset_biUnion_eq hsz eIso.toEquiv
  have h𝒢_lc : 𝒢.IsLeftCompressed := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]
    intro i j hij B hB hjB hiB
    have hB_map : B.map g ∈ ℱ := by
      rw [← h𝒢_img]
      exact mem_image_of_mem _ hB
    have hij_α : g i < g j := by
      change (eIso.symm i : α) < (eIso.symm j : α)
      exact eIso.symm.strictMono hij
    have hj_map : g j ∈ B.map g := mem_map_of_mem g hjB
    have hi_map : g i ∉ B.map g := by
      intro hmem
      obtain ⟨i', hi'B, heq⟩ := mem_map.mp hmem
      exact hiB (g.injective heq ▸ hi'B)
    have hshift : insert (g i) ((B.map g).erase (g j)) ∈ ℱ :=
      hlc.insert_erase_mem hij_α hB_map hj_map hi_map
    have himg_eq : (insert i (B.erase j)).map g = insert (g i) ((B.map g).erase (g j)) := by
      rw [map_insert, map_erase]
    have hin_𝒢 : (insert i (B.erase j)).map g ∈ 𝒢.image (_root_.Finset.map g) := by
      rwa [himg_eq, h𝒢_img]
    obtain ⟨B', hB'𝒢, hB'eq⟩ := mem_image.mp hin_𝒢
    exact (map_injective g hB'eq) ▸ hB'𝒢
  obtain ⟨𝒮', h𝒮'𝒢, h𝒮'card, h𝒮'prop⟩ :=
    shiftedSunflowerThreshold_le_iff.mp le_rfl #U 𝒢 h𝒢_sz h𝒢_lc (h𝒢_card ▸ hcard)
  refine ⟨𝒮'.image (_root_.Finset.map g), ?_, ?_,
    Sunflower.IsProperSunflower.image_map_embedding h𝒮'prop g⟩
  · calc 𝒮'.image (_root_.Finset.map g)
        ⊆ 𝒢.image (_root_.Finset.map g) := image_subset_image h𝒮'𝒢
      _ = ℱ := h𝒢_img
  · rw [card_image_of_injective _ (map_injective g), h𝒮'card]

/-- Lower-bound criterion for `Finset.sunflowerThreshold`: any `k`-uniform family `ℱ` of size at
least `m` containing no proper `s`-sunflower witnesses `m ≤ sunflowerThreshold k s`. -/
theorem le_sunflowerThreshold_of_not_exists {α : Type*} [DecidableEq α] {k s m : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (hm : m ≤ #ℱ)
    (hno : ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    m ≤ sunflowerThreshold k s := by
  by_contra! hlt
  exact hno (exists_isProperSunflower_of_sunflowerThreshold_lt hsz (hlt.trans_le hm))

/-- Lower-bound criterion for `Finset.shiftedSunflowerThreshold`: any left-compressed `k`-uniform
family `ℱ` of size at least `m` containing no proper `s`-sunflower witnesses
`m ≤ shiftedSunflowerThreshold k s`. -/
theorem le_shiftedSunflowerThreshold_of_not_exists {α : Type*} [LinearOrder α] {k s m : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (hlc : ℱ.IsLeftCompressed)
    (hm : m ≤ #ℱ) (hno : ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    m ≤ shiftedSunflowerThreshold k s := by
  by_contra! hlt
  exact hno (exists_isProperSunflower_of_shiftedSunflowerThreshold_lt hsz hlc (hlt.trans_le hm))

/-- The shifted sunflower threshold is bounded above by the unrestricted sunflower threshold. -/
theorem shiftedSunflowerThreshold_le_sunflowerThreshold (k s : ℕ) :
    shiftedSunflowerThreshold k s ≤ sunflowerThreshold k s :=
  shiftedSunflowerThreshold_le_iff.mpr fun n ℱ hsz _ hcard ↦
    sunflowerThreshold_le_iff.mp le_rfl n ℱ hsz hcard

/-- **Erdős–Rado Upper Bound**: `sunflowerThreshold k s ≤ (s - 1) ^ k * k!` for all `k, s : ℕ`. -/
theorem sunflowerThreshold_le_factorial_mul_pow (k s : ℕ) :
    sunflowerThreshold k s ≤ (s - 1) ^ k * k.factorial :=
  sunflowerThreshold_le_iff.mpr fun _ _ hsz hcard ↦
    exists_isProperSunflower_of_sized_factorial_mul_pow hsz hcard

/-- **Partite Transversal Lower Bound**: `(s - 1) ^ k ≤ sunflowerThreshold k s` whenever `1 ≤ k`
and `1 ≤ s`. -/
theorem pow_le_sunflowerThreshold {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    (s - 1) ^ k ≤ sunflowerThreshold k s := by
  obtain ⟨ℱ, hsz, hcard, hno⟩ := exists_sized_card_eq_pow_not_exists_sunflower hk hs
  exact le_sunflowerThreshold_of_not_exists hsz hcard.ge
    fun ⟨𝒮, h𝒮ℱ, h𝒮card, h𝒮prop⟩ ↦
      hno ⟨𝒮, h𝒮ℱ, h𝒮card, Sunflower.IsProperSunflower.isSunflower h𝒮prop⟩

/-- Exact threshold at `s = 0`: `sunflowerThreshold k 0 = 0`. -/
@[simp]
theorem sunflowerThreshold_zero_right (k : ℕ) : sunflowerThreshold k 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (sunflowerThreshold_le_iff.mpr fun _ ℱ _ _ ↦ ?_)
  exact ⟨∅, empty_subset ℱ, card_empty, by simp⟩

/-- Exact shifted threshold at `s = 0`: `shiftedSunflowerThreshold k 0 = 0`. -/
@[simp]
theorem shiftedSunflowerThreshold_zero_right (k : ℕ) : shiftedSunflowerThreshold k 0 = 0 :=
  Nat.eq_zero_of_le_zero
    ((shiftedSunflowerThreshold_le_sunflowerThreshold k 0).trans (by simp))

/-- Exact threshold at `s = 1` for `1 ≤ k`: `sunflowerThreshold k 1 = 0`. -/
theorem sunflowerThreshold_one_right {k : ℕ} (hk : 1 ≤ k) : sunflowerThreshold k 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (sunflowerThreshold_le_iff.mpr fun _ ℱ hsz hpos ↦ ?_)
  obtain ⟨A, hA⟩ := card_pos.mp hpos
  have hAne : A ≠ ∅ := by
    rw [ne_empty_iff_nonempty, ← card_pos, hsz hA]
    omega
  refine ⟨{A}, singleton_subset_iff.mpr hA, card_singleton A, ?_⟩
  rw [coe_singleton, Sunflower.isProperSunflower_singleton]
  exact hAne

/-- Exact shifted threshold at `s = 1` for `1 ≤ k`: `shiftedSunflowerThreshold k 1 = 0`. -/
theorem shiftedSunflowerThreshold_one_right {k : ℕ} (hk : 1 ≤ k) :
    shiftedSunflowerThreshold k 1 = 0 :=
  Nat.eq_zero_of_le_zero
    ((shiftedSunflowerThreshold_le_sunflowerThreshold k 1).trans
      (sunflowerThreshold_one_right hk).le)

private lemma singleton_empty_fin_zero_spec {s : ℕ} (hs : 1 ≤ s) :
    let ℱ : Finset (Finset (Fin 0)) := {∅}
    (ℱ : Set (Finset (Fin 0))).Sized 0 ∧ ℱ.IsLeftCompressed ∧ 1 ≤ #ℱ ∧
      ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = s ∧ Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin 0))) := by
  refine ⟨fun A hA ↦ by simp [mem_singleton.mp (mem_coe.mp hA)], fun i ↦ Fin.elim0 i,
    by simp, ?_⟩
  rintro ⟨𝒮, h𝒮ℱ, h𝒮card, h𝒮prop⟩
  have hle : #𝒮 ≤ #({∅} : Finset (Finset (Fin 0))) := card_le_card h𝒮ℱ
  rw [card_singleton] at hle
  obtain ⟨A, rfl⟩ := card_eq_one.mp (by omega : #𝒮 = 1)
  have hA0 : A = ∅ := mem_singleton.mp (h𝒮ℱ (mem_singleton_self A))
  rw [hA0, coe_singleton, Sunflower.isProperSunflower_singleton] at h𝒮prop
  exact h𝒮prop rfl

/-- Exact threshold at `k = 0` for `1 ≤ s`: `sunflowerThreshold 0 s = 1`. -/
theorem sunflowerThreshold_zero_left {s : ℕ} (hs : 1 ≤ s) : sunflowerThreshold 0 s = 1 := by
  refine le_antisymm (by simpa using sunflowerThreshold_le_factorial_mul_pow 0 s) ?_
  obtain ⟨hsz, _, h1, hno⟩ := singleton_empty_fin_zero_spec hs
  exact le_sunflowerThreshold_of_not_exists hsz h1 hno

/-- Exact shifted threshold at `k = 0` for `1 ≤ s`: `shiftedSunflowerThreshold 0 s = 1`. -/
theorem shiftedSunflowerThreshold_zero_left {s : ℕ} (hs : 1 ≤ s) :
    shiftedSunflowerThreshold 0 s = 1 := by
  refine le_antisymm ((shiftedSunflowerThreshold_le_sunflowerThreshold 0 s).trans
    (sunflowerThreshold_zero_left hs).le) ?_
  obtain ⟨hsz, hlc, h1, hno⟩ := singleton_empty_fin_zero_spec hs
  exact le_shiftedSunflowerThreshold_of_not_exists hsz hlc h1 hno

/-- Exact threshold at `s = 2` for `1 ≤ k`: `sunflowerThreshold k 2 = 1`. -/
theorem sunflowerThreshold_two_right {k : ℕ} (hk : 1 ≤ k) : sunflowerThreshold k 2 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sunflowerThreshold_le_iff]
    intro _ ℱ hsz h1
    obtain ⟨A₁, A₂, hA₁, hA₂, hA₁₂⟩ := one_lt_card_iff.mp h1
    refine ⟨{A₁, A₂}, insert_subset hA₁ (singleton_subset_iff.mpr hA₂), card_pair hA₁₂, ?_⟩
    rw [isProperSunflower_iff_isSunflower_of_sized hk
      (hsz.mono (coe_subset.mpr (insert_subset hA₁ (singleton_subset_iff.mpr hA₂)))),
      coe_insert, coe_singleton]
    exact Sunflower.isSunflower_pair A₁ A₂
  · simpa using pow_le_sunflowerThreshold hk (by omega : 1 ≤ 2)

end Thresholds

/-! ### 5. Canonical Open Sunflower Conjectures -/

section Conjectures

/-- **Erdős–Rado Sunflower Conjecture** (P. Erdős and R. Rado, *Intersection theorems for systems
of sets*, J. London Math. Soc. **35** (1960), 85–90): for every integer `s > 2`, there exists a
constant `C : ℝ` (depending only on `s`) such that for every `k ≥ 1`, every `k`-uniform family of
cardinality strictly exceeding `C ^ k` contains a proper `s`-sunflower, i.e.,
`(sunflowerThreshold k s : ℝ) ≤ C ^ k`. -/
def ErdosRadoSunflowerConjecture : Prop :=
  ∀ s : ℕ, 2 < s → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (sunflowerThreshold k s : ℝ) ≤ C ^ k

/-- Definitional unfolding of `Finset.ErdosRadoSunflowerConjecture`. -/
theorem erdosRadoSunflowerConjecture_def :
    ErdosRadoSunflowerConjecture ↔
      ∀ s : ℕ, 2 < s → ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (sunflowerThreshold k s : ℝ) ≤ C ^ k :=
  Iff.rfl

/-- Natural-number base equivalence for `Finset.ErdosRadoSunflowerConjecture`. -/
theorem erdosRadoSunflowerConjecture_iff_nat :
    ErdosRadoSunflowerConjecture ↔
      ∀ s > 2, ∃ C : ℕ, ∀ k ≥ 1, sunflowerThreshold k s ≤ C ^ k := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h s hs
    have hC0 : 0 ≤ C := by
      simpa using (Nat.cast_nonneg (sunflowerThreshold 1 s)).trans (hC 1 le_rfl)
    refine ⟨Nat.ceil C, fun k hk ↦ ?_⟩
    have hle : (sunflowerThreshold k s : ℝ) ≤ ((Nat.ceil C : ℕ) : ℝ) ^ k :=
      (hC k hk).trans (pow_le_pow_left₀ hC0 (Nat.le_ceil C) k)
    exact_mod_cast hle
  · obtain ⟨C, hC⟩ := h s hs
    exact ⟨(C : ℝ), fun k hk ↦ by exact_mod_cast hC k hk⟩

/-- **Weak Sunflower Conjecture** (P. Erdős and E. Szemerédi, *Combinatorial properties of
systems of sets*, J. Combin. Theory Ser. A **24** (1978), 308–313): for every integer `k ≥ 3`,
there exists a base `γ ∈ (0, 2)` and a threshold `N : ℕ` such that every family
`ℱ : Finset (Finset (Fin n))` (`N ≤ n`) containing no proper `k`-sunflower satisfies
`(#ℱ : ℝ) ≤ γ ^ n`. -/
def WeakSunflowerConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ ℱ : Finset (Finset (Fin n)),
      (∀ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n))) → #𝒮 < k) →
      (#ℱ : ℝ) ≤ γ ^ n

/-- Definitional unfolding of `Finset.WeakSunflowerConjecture`. -/
theorem weakSunflowerConjecture_def :
    WeakSunflowerConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ ℱ : Finset (Finset (Fin n)),
          (∀ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n))) → #𝒮 < k) →
          (#ℱ : ℝ) ≤ γ ^ n :=
  Iff.rfl

private lemma one_add_mul_le_pow_real {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc 1 + ((n + 1 : ℕ) : ℝ) * δ
        ≤ (1 + (n : ℝ) * δ) * (1 + δ) := by
          push_cast
          have hsq : 0 ≤ (n : ℝ) * (δ * δ) := by positivity
          linarith
      _ ≤ (1 + δ) ^ n * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (n + 1) := (pow_succ _ _).symm

/-- Multiplicative-constant equivalence for `Finset.WeakSunflowerConjecture`: an asymptotic
`γ ^ n` bound (`n ≥ N`) is equivalent to an all-`n` bound `C * γ' ^ n` with `0 < γ' < 2` and
`0 < C`. -/
theorem weakSunflowerConjecture_iff_const :
    WeakSunflowerConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
          (∀ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset (Fin n))) → #𝒮 < k) →
          (#ℱ : ℝ) ≤ C * γ ^ n := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨γ, hγ0, hγ2, N, hN⟩ := h k hk
    have h1_le : (1 : ℝ) ≤ 2 / γ := (one_le_div hγ0).mpr hγ2.le
    have hC_pos : 0 < (2 / γ) ^ N := by positivity
    have h1_le_C : 1 ≤ (2 / γ) ^ N := one_le_pow₀ h1_le
    refine ⟨γ, hγ0, hγ2, (2 / γ) ^ N, hC_pos, fun n ℱ hno ↦ ?_⟩
    by_cases hn : N ≤ n
    · calc (#ℱ : ℝ) ≤ γ ^ n := hN n hn ℱ hno
        _ = 1 * γ ^ n := (one_mul _).symm
        _ ≤ (2 / γ) ^ N * γ ^ n := mul_le_mul_of_nonneg_right h1_le_C (by positivity)
    · have hn_lt : n ≤ N := by omega
      have hcard_pow : #ℱ ≤ 2 ^ n := by
        simpa [Fintype.card_finset, Fintype.card_fin] using card_le_univ ℱ
      have hcard_real : (#ℱ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard_pow
      have hpow_le : (2 / γ) ^ n ≤ (2 / γ) ^ N := pow_le_pow_right₀ h1_le hn_lt
      calc (#ℱ : ℝ) ≤ (2 : ℝ) ^ n := hcard_real
        _ = (2 / γ) ^ n * γ ^ n := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hγ0.ne')]
        _ ≤ (2 / γ) ^ N * γ ^ n := mul_le_mul_of_nonneg_right hpow_le (by positivity)
  · obtain ⟨γ, hγ0, hγ2, C, _hC0, hC⟩ := h k hk
    let γ' : ℝ := (γ + 2) / 2
    have hγ'0 : 0 < γ' := by dsimp [γ']; linarith
    have hγ'2 : γ' < 2 := by dsimp [γ']; linarith
    have hγγ' : γ < γ' := by dsimp [γ']; linarith
    let δ : ℝ := γ' / γ - 1
    have hδ0 : 0 < δ := by
      dsimp [δ]
      rw [sub_pos, one_lt_div hγ0]
      exact hγγ'
    obtain ⟨N, hN⟩ := exists_nat_ge (C / δ)
    refine ⟨γ', hγ'0, hγ'2, N, fun n hn ℱ hno ↦ ?_⟩
    have hbern : C ≤ (γ' / γ) ^ n := by
      have h1 : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow_real hδ0.le n
      have hC_le : C ≤ (n : ℝ) * δ := by
        have hCn : C / δ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        exact (div_le_iff₀ hδ0).mp hCn
      have hratio : 1 + δ = γ' / γ := by dsimp [δ]; ring
      rw [hratio] at h1
      linarith
    calc (#ℱ : ℝ) ≤ C * γ ^ n := hC n ℱ hno
      _ ≤ (γ' / γ) ^ n * γ ^ n := mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = γ' ^ n := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hγ0.ne')]

end Conjectures

/-! ### 6. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section FinWitness

/-- Concrete `[Nontrivial]` shadow–sunflower inequality witness on `Fin 4`: the complete
`2`-uniform family `ℱ = (univ : Finset (Fin 4)).powersetCard 2` satisfies `#ℱ = 6`,
`#(∂ ℱ) = 4`, `sunflowerNum ℱ = 3`, and achieves equality in
`2 * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ)` and `(#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / 2 * #(∂ ℱ)`. -/
theorem exists_nontrivial_shadow_sunflower_witness_fin_four :
    let ℱ : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 2
    Nontrivial (Fin 4) ∧
      (ℱ : Set (Finset (Fin 4))).Sized 2 ∧
      #ℱ = 6 ∧
      #(∂ ℱ) = 4 ∧
      sunflowerNum ℱ = 3 ∧
      2 * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ) ∧
      (#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / 2 * (#(∂ ℱ) : ℝ) := by
  let ℱ : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 2
  change Nontrivial (Fin 4) ∧
    (ℱ : Set (Finset (Fin 4))).Sized 2 ∧
    #ℱ = 6 ∧
    #(∂ ℱ) = 4 ∧
    sunflowerNum ℱ = 3 ∧
    2 * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ) ∧
    (#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / 2 * (#(∂ ℱ) : ℝ)
  have hsz : (ℱ : Set (Finset (Fin 4))).Sized 2 := _root_.Set.sized_powersetCard univ 2
  have hcard : #ℱ = 6 := by decide
  have hshad : #(∂ ℱ) = 4 := by decide
  have hnum : sunflowerNum ℱ = 3 := by
    refine le_antisymm ?_ ?_
    · rw [sunflowerNum_le_iff]
      intro 𝒮 h𝒮ℱ h𝒮prop
      rw [Sunflower.isProperSunflower_def] at h𝒮prop
      obtain ⟨C, hC⟩ := h𝒮prop
      by_cases h2 : #𝒮 ≤ 1
      · omega
      · obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #𝒮)
        have hcap : A ∩ B = C :=
          Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore hA hB hAB
        have hA2 : #A = 2 := hsz (h𝒮ℱ hA)
        have hC_lt : #C < 2 := by
          obtain ⟨x, hx⟩ := (isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC).2 A hA
          rw [mem_sdiff] at hx
          have hCA : C ⊆ A := hcap ▸ inter_subset_left
          have hss : C ⊂ A := _root_.Finset.ssubset_iff_subset_ne.mpr
            ⟨hCA, fun heq ↦ hx.2 (heq ▸ hx.1)⟩
          exact (card_lt_card hss).trans_eq hA2
        have hC_cases : #C = 0 ∨ #C = 1 := by omega
        rcases hC_cases with hC0 | hC1
        · have hCemp : C = ∅ := card_eq_zero.mp hC0
          have hdisj : (𝒮 : Set (Finset (Fin 4))).PairwiseDisjoint id := by
            intro X hX Y hY hXY
            change Disjoint X Y
            rw [disjoint_iff_inter_eq_empty]
            exact (Sunflower.isSunflowerWithCore_iff.mp
              hC.isSunflowerWithCore hX hY hXY).trans hCemp
          have hsum : #(𝒮.biUnion id) = #𝒮 * 2 := by
            rw [card_biUnion hdisj]
            calc ∑ X ∈ 𝒮, #X = ∑ _X ∈ 𝒮, 2 :=
                  sum_congr rfl fun X hX ↦ hsz (h𝒮ℱ hX)
              _ = #𝒮 * 2 := by simp
          have hle4 : #(𝒮.biUnion id) ≤ 4 :=
            (card_le_univ _).trans_eq (Fintype.card_fin 4)
          omega
        · obtain ⟨x₀, rfl⟩ := card_eq_one.mp hC1
          have hsub : 𝒮 ⊆ ℱ.filter fun X ↦ x₀ ∈ X := by
            intro X hX
            refine mem_filter.mpr ⟨h𝒮ℱ hX, ?_⟩
            have hle : {x₀} ⊆ X :=
              Sunflower.IsSunflowerWithCore.core_le_of_nontrivial hC.isSunflowerWithCore
              ⟨A, hA, B, hB, hAB⟩ hX
            exact hle (mem_singleton_self x₀)
          have hfilt : ∀ y : Fin 4, #(ℱ.filter fun X ↦ y ∈ X) = 3 := by decide
          exact (card_le_card hsub).trans_eq (hfilt x₀)
    · let 𝒮₀ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
      have h𝒮₀_sub : 𝒮₀ ⊆ ℱ := by decide
      have h𝒮₀_prop : Sunflower.IsProperSunflower (𝒮₀ : Set (Finset (Fin 4))) := by
        rw [Sunflower.isProperSunflower_def]
        refine ⟨{0}, isProperSunflowerWithCore_iff_sdiff_nonempty.mpr
          ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, ?_⟩⟩
        · intro X hX Y hY hXY
          rw [mem_coe] at hX hY
          revert X Y hX hY hXY
          decide
        · decide
      have hle := le_sunflowerNum_of_isProperSunflower h𝒮₀_sub h𝒮₀_prop
      have h𝒮₀_card : #𝒮₀ = 3 := by decide
      omega
  refine ⟨inferInstance, hsz, hcard, hshad, hnum,
    mul_card_le_sunflowerNum_mul_card_shadow hsz, ?_⟩
  simpa using card_le_sunflowerNum_div_mul_card_shadow (by omega : 1 ≤ 2) hsz

end FinWitness

end Finset

namespace Sunflower

section IntWitness

/-- Concrete `[Nontrivial]` separation and `sunflowerNum` evaluation on `Finset ℤ`:
1. The nested pair `{{0}, {0, 1}}` is a sunflower (`Sunflower.IsSunflower`) yet not a proper
   sunflower (`¬ Sunflower.IsProperSunflower`), and has `Finset.sunflowerNum {{0}, {0, 1}} = 1`.
2. The `3`-petal family `{{0, 1}, {0, 2}, {0, 3}}` is a proper sunflower with core `{0}` and has
   `Finset.sunflowerNum {{0, 1}, {0, 2}, {0, 3}} = 3`. -/
theorem exists_nontrivial_finset_int_proper_sunflower_sep :
    let 𝒩 : Finset (Finset ℤ) := {{0}, {0, 1}}
    let 𝒬 : Finset (Finset ℤ) := {{0, 1}, {0, 2}, {0, 3}}
    Nontrivial (Finset ℤ) ∧
      IsSunflower (𝒩 : Set (Finset ℤ)) ∧
      ¬ IsProperSunflower (𝒩 : Set (Finset ℤ)) ∧
      Finset.sunflowerNum 𝒩 = 1 ∧
      IsProperSunflowerWithCore {0} (𝒬 : Set (Finset ℤ)) ∧
      IsProperSunflower (𝒬 : Set (Finset ℤ)) ∧
      Finset.sunflowerNum 𝒬 = 3 := by
  dsimp only
  let 𝒩 : Finset (Finset ℤ) := {{0}, {0, 1}}
  let 𝒬 : Finset (Finset ℤ) := {{0, 1}, {0, 2}, {0, 3}}
  have h𝒩_sun : IsSunflower (𝒩 : Set (Finset ℤ)) := by
    rw [_root_.Finset.coe_insert, _root_.Finset.coe_singleton]
    exact Sunflower.isSunflower_pair {0} {0, 1}
  have h𝒩_not_prop : ¬ IsProperSunflower (𝒩 : Set (Finset ℤ)) := by
    intro h
    rw [isProperSunflower_def] at h
    obtain ⟨C, hC⟩ := h
    have h0 : ({0} : Finset ℤ) ∈ 𝒩 := by simp [𝒩]
    have h01 : ({0, 1} : Finset ℤ) ∈ 𝒩 := by simp [𝒩]
    have hcap : ({0} : Finset ℤ) ∩ {0, 1} = C :=
      Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore h0 h01 (by decide)
    have hC0 : C = {0} := by
      have heq : ({0} : Finset ℤ) ∩ {0, 1} = {0} := by decide
      exact hcap.symm.trans heq
    have hsdiff : ({0} : Finset ℤ) \ C = ∅ := by simp [hC0]
    exact hC.2 {0} h0 hsdiff
  have h𝒩_num : Finset.sunflowerNum 𝒩 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sunflowerNum_le_iff]
      intro 𝒮 h𝒮𝒩 h𝒮prop
      have hssub : 𝒮 ⊂ 𝒩 := _root_.Finset.ssubset_iff_subset_ne.mpr
        ⟨h𝒮𝒩, fun heq ↦ h𝒩_not_prop (heq ▸ h𝒮prop)⟩
      have hcard_lt : 𝒮.card < 𝒩.card := _root_.Finset.card_lt_card hssub
      have h𝒩card : 𝒩.card = 2 := by decide
      omega
    · have hsing : IsProperSunflower (({({0} : Finset ℤ)} : Finset (Finset ℤ)) : Set (Finset ℤ)) :=
        by simp
      have hle := Finset.le_sunflowerNum_of_isProperSunflower (ℱ := 𝒩)
        (_root_.Finset.singleton_subset_iff.mpr (_root_.Finset.mem_insert_self {0} {{0, 1}})) hsing
      exact le_trans (by decide) hle
  have h𝒬_core : IsProperSunflowerWithCore {0} (𝒬 : Set (Finset ℤ)) := by
    rw [Finset.isProperSunflowerWithCore_iff_sdiff_nonempty]
    refine ⟨Sunflower.isSunflowerWithCore_int_petals, fun A hA ↦ ?_⟩
    simp only [𝒬, _root_.Finset.mem_insert, _root_.Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  have h𝒬_num : Finset.sunflowerNum 𝒬 = 3 := by
    refine le_antisymm ((Finset.sunflowerNum_le_card 𝒬).trans (by decide)) ?_
    have hle := Finset.le_sunflowerNum_of_isProperSunflower _root_.Finset.Subset.rfl
      (Eq.mpr (isProperSunflower_def _) ⟨{0}, h𝒬_core⟩)
    have hcard3 : 𝒬.card = 3 := by decide
    exact hcard3 ▸ hle
  exact ⟨⟨∅, {0}, by decide⟩, h𝒩_sun, h𝒩_not_prop, h𝒩_num, h𝒬_core,
    (Eq.mpr (isProperSunflower_def _) ⟨{0}, h𝒬_core⟩), h𝒬_num⟩

end IntWitness

end Sunflower

end PaperLib

end
