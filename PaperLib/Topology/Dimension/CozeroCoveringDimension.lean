/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.BaireRegularity
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Compactification.StoneCech

import PaperLib.Topology.Compactification.Realcompact
import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# Cover Order, Shrinking Equivalence, and Cozero Covering Dimension

This module develops the order of a family of subsets, the open-shrinking characterization of
Lebesgue covering dimension across all values in `WithBot ℕ∞` (including `-1 = ⊥`), Katětov–Morita
cozero covering dimension (`cozeroCoveringDim`, $\dim_0 X$), normal-space coincidence
$\dim_0 X = \dim X$, normality from $\dim X \le 0$, and the Stone–Čech identities
$\dim_0 X = \dim_0(\beta X) = \dim(\beta X)$ for arbitrary topological spaces.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `TopologicalSpace.coverOrder`, `TopologicalSpace.setCoverOrder`: the order of an indexed family
  `F : ι → Set X` or set collection `ℱ : Set (Set X)` in `WithBot ℕ∞`.
- `TopologicalSpace.HasCozeroCoveringDimLT`, `TopologicalSpace.HasCozeroCoveringDimLE`,
  `TopologicalSpace.cozeroCoveringDim`, `TopologicalSpace.HasFiniteCozeroCoveringDim`: Katětov–
  Morita cozero covering dimension defined via finite covers by cozero sets.

## Main results

- `TopologicalSpace.coverOrder_eq_bot_iff`, `TopologicalSpace.coverOrder_le_iff`,
  `TopologicalSpace.coverOrder_eq_top_iff`, `TopologicalSpace.coverOrder_eq_iff`,
  `TopologicalSpace.coverOrder_le_iff_forall_ncard_le`,
  `TopologicalSpace.coverOrder_eq_iff_forall_ncard_le`: exact characterizations of family order
  at `⊥`, `(n : ℕ)`, and `⊤`, together with pointwise multiplicity equivalences.
- `TopologicalSpace.coveringDim_le_iff_forall_isOpen_cover_exists_shrinking`,
  `TopologicalSpace.coveringDim_le_iff_forall_isOpen_cover_exists_refinement`,
  `TopologicalSpace.normalSpace_of_coveringDim_le_zero`,
  `TopologicalSpace.normalSpace_of_coveringDim_eq_zero`: shrinking and refinement characterizations
  of `coveringDim` across all `d : WithBot ℕ∞`, and normality at dimension `≤ 0`.
- `TopologicalSpace.hasCozeroCoveringDimLE_iff_forall_cozero_refinement`,
  `TopologicalSpace.cozeroCoveringDim_le_iff_forall_cozero_refinement`: refinement characterizations
  of `cozeroCoveringDim`.
- `TopologicalSpace.cozeroCoveringDim_eq_coveringDim_of_normalSpace`: coincidence
  $\dim_0 X = \dim X$ on normal spaces.
- `TopologicalSpace.cozeroCoveringDim_stoneCech`,
  `TopologicalSpace.cozeroCoveringDim_eq_coveringDim_stoneCech`,
  `TopologicalSpace.coveringDim_stoneCech_eq_cozeroCoveringDim`,
  `TopologicalSpace.cozeroCoveringDim_eq_cozeroCoveringDim_stoneCech_and_coveringDim`: Stone–Čech
  invariance $\dim_0 X = \dim_0(\beta X) = \dim(\beta X)$ for arbitrary topological spaces.
- `TopologicalSpace.cozeroCoveringDim_zeroPointNat`, `TopologicalSpace.cozeroCoveringDim_bool`,
  `TopologicalSpace.cozeroCoveringDim_ne_zero_real`: boundary and separation examples showing
  `cozeroCoveringDim ZeroPointNat = 0` despite `coveringDim ZeroPointNat = ⊤` and non-normality.

## References

- K. Morita, *Čech cohomology and covering dimension for topological spaces*, Fundamenta
  Mathematicae 87 (1975), 31–52, doi:10.4064/fm-87-1-31-52.
- R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics 10,
  Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2.
- A. R. Pears, *Dimension Theory of General Spaces*, Cambridge University Press, Cambridge, 1975,
  ISBN 0-521-20515-8.
- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Graduate Texts in Mathematics 43,
  Springer-Verlag, New York, 1960, doi:10.1007/978-1-4615-7819-2.
- R. C. Walker, *The Stone–Čech Compactification*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 83, Springer-Verlag, Berlin, 1974, Zbl 0292.54001.
* Ol'ga Sipacheva, *The Covering Dimension of the Sorgenfrey Plane*, arXiv:2110.08867 (2021)
  (source licensed under CC BY 4.0).

## Tags

covering dimension, cozero covering dimension, cover order, shrinking lemma, Stone-Cech
compactification, normal space
-/

public section

namespace TopologicalSpace

open Function Order Set Filter Topology unitInterval

section CoverOrder

/-- The *order* $\mathrm{ord}(F) \in \mathrm{WithBot}\,\mathbb{N}_\infty$ of an indexed family of
subsets `F : ι → Set X`, defined as the supremum of `|S| - 1` over nonempty finite subfamilies
`S : Finset ι` with nonempty intersection (`⊥` encodes `-1`, meaning every `F i = ∅`). -/
@[expose] noncomputable def coverOrder {X : Type*} {ι : Type*} (F : ι → Set X) : WithBot ℕ∞ :=
  sSup {d : WithBot ℕ∞ | ∃ S : Finset ι, S.Nonempty ∧ (⋂ j ∈ S, F j).Nonempty ∧
    ((S.card - 1 : ℕ) : WithBot ℕ∞) = d}

/-- Definitional formula for `TopologicalSpace.coverOrder`. -/
theorem coverOrder_def {X : Type*} {ι : Type*} (F : ι → Set X) :
    coverOrder F = sSup {d : WithBot ℕ∞ | ∃ S : Finset ι, S.Nonempty ∧
      (⋂ j ∈ S, F j).Nonempty ∧ ((S.card - 1 : ℕ) : WithBot ℕ∞) = d} :=
  rfl

/-- The *order* $\mathrm{ord}(\mathscr{F}) \in \mathrm{WithBot}\,\mathbb{N}_\infty$ of a
collection of subsets `ℱ : Set (Set X)`. -/
@[expose] noncomputable def setCoverOrder {X : Type*} (ℱ : Set (Set X)) : WithBot ℕ∞ :=
  coverOrder (Subtype.val : ℱ → Set X)

/-- Definitional formula for `TopologicalSpace.setCoverOrder`. -/
theorem setCoverOrder_def {X : Type*} (ℱ : Set (Set X)) :
    setCoverOrder ℱ = coverOrder (Subtype.val : ℱ → Set X) :=
  rfl

/-- `coverOrder F = ⊥` (i.e., order `-1`) if and only if every member `F i` is empty. -/
theorem coverOrder_eq_bot_iff {X : Type*} {ι : Type*} {F : ι → Set X} :
    coverOrder F = ⊥ ↔ ∀ i, F i = ∅ := by
  constructor
  · intro h i
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hmem : ((0 : ℕ) : WithBot ℕ∞) ∈ {d : WithBot ℕ∞ | ∃ S : Finset ι,
        S.Nonempty ∧ (⋂ j ∈ S, F j).Nonempty ∧ ((S.card - 1 : ℕ) : WithBot ℕ∞) = d} :=
      ⟨{i}, Finset.singleton_nonempty i, ⟨x, by simpa using hx⟩, by simp⟩
    have hle : ((0 : ℕ) : WithBot ℕ∞) ≤ ⊥ := h ▸ le_sSup hmem
    exact not_lt_of_ge hle (WithBot.bot_lt_coe (0 : ℕ∞))
  · intro h
    rw [coverOrder_def, le_bot_iff.mp (sSup_le ?_)]
    rintro d ⟨S, ⟨i, hi⟩, ⟨x, hx⟩, rfl⟩
    have hxi : x ∈ F i := mem_iInter₂.mp hx i hi
    rw [h i] at hxi
    exact False.elim hxi

/-- For `n : ℕ`, `coverOrder F ≤ n` holds if and only if `HasCoverOrderLE F n`. -/
theorem coverOrder_le_iff {X : Type*} {ι : Type*} {F : ι → Set X} {n : ℕ} :
    coverOrder F ≤ n ↔ HasCoverOrderLE F n := by
  constructor
  · intro h S hS
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hmem : ((S.card - 1 : ℕ) : WithBot ℕ∞) ∈ {d : WithBot ℕ∞ | ∃ T : Finset ι,
        T.Nonempty ∧ (⋂ j ∈ T, F j).Nonempty ∧ ((T.card - 1 : ℕ) : WithBot ℕ∞) = d} :=
      ⟨S, hSne, ⟨x, hx⟩, rfl⟩
    have hle : ((S.card - 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := (le_sSup hmem).trans h
    have hnat : S.card - 1 ≤ n := by exact_mod_cast hle
    omega
  · intro h
    refine sSup_le ?_
    rintro d ⟨S, -, hne, rfl⟩
    have hle : S.card ≤ n + 1 := by
      by_contra! hlt
      rw [h S hlt] at hne
      exact Set.not_nonempty_empty hne
    have hsub : S.card - 1 ≤ n := by omega
    exact_mod_cast hsub

/-- `coverOrder F = ⊤` if and only if `F` does not satisfy `HasCoverOrderLE F n` for any
`n : ℕ`. -/
theorem coverOrder_eq_top_iff {X : Type*} {ι : Type*} {F : ι → Set X} :
    coverOrder F = ⊤ ↔ ∀ n : ℕ, ¬ HasCoverOrderLE F n := by
  constructor
  · intro h n hn
    have hle : coverOrder F ≤ (n : WithBot ℕ∞) := coverOrder_le_iff.mpr hn
    rw [h] at hle
    exact not_lt_of_ge hle (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  · intro h
    cases hd : coverOrder F using WithBot.recBotCoe with
    | bot =>
      have h0 : coverOrder F ≤ (0 : ℕ) := hd ▸ bot_le
      exact False.elim (h 0 (coverOrder_le_iff.mp h0))
    | coe d =>
      cases d using WithTop.recTopCoe with
      | top => rfl
      | coe n =>
        have hn : coverOrder F ≤ (n : WithBot ℕ∞) := hd.le
        exact False.elim (h n (coverOrder_le_iff.mp hn))

/-- Exact characterization of `coverOrder F = n` for `n : ℕ`. -/
theorem coverOrder_eq_iff {X : Type*} {ι : Type*} {F : ι → Set X} {n : ℕ} :
    coverOrder F = n ↔
      HasCoverOrderLE F n ∧ ∃ S : Finset ι, S.card = n + 1 ∧ (⋂ j ∈ S, F j).Nonempty := by
  constructor
  · intro h
    refine ⟨coverOrder_le_iff.mp h.le, ?_⟩
    by_contra! hno
    cases n with
    | zero =>
      have hbot : coverOrder F = ⊥ := by
        rw [coverOrder_eq_bot_iff]
        intro i
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hmem : x ∈ ⋂ j ∈ ({i} : Finset ι), F j := by simpa using hx
        rw [hno {i} (Finset.card_singleton i)] at hmem
        exact hmem
      rw [hbot] at h
      exact WithBot.bot_ne_coe h
    | succ k =>
      have hk : HasCoverOrderLE F k := by
        intro S hS
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hle_succ : S.card ≤ k + 2 := by
          by_contra! hgt
          have hemp := coverOrder_le_iff.mp h.le S hgt
          rw [hemp] at hx
          exact hx
        have hlt_eq : S.card = k + 2 := by omega
        rw [hno S hlt_eq] at hx
        exact hx
      have hle : coverOrder F ≤ (k : WithBot ℕ∞) := coverOrder_le_iff.mpr hk
      rw [h] at hle
      have hnat : k + 1 ≤ k := by exact_mod_cast hle
      omega
  · rintro ⟨hle, S, hScard, hSne⟩
    refine le_antisymm (coverOrder_le_iff.mpr hle) ?_
    have hSne' : S.Nonempty := Finset.card_pos.mp (by omega)
    refine le_sSup ⟨S, hSne', hSne, ?_⟩
    simp [hScard]

/-- For finite index type `ι` and `n : ℕ`, `coverOrder F ≤ n` holds if and only if every point
`x : X` belongs to at most `n + 1` sets `F i`. -/
theorem coverOrder_le_iff_forall_ncard_le {X : Type*} {ι : Type*} [Finite ι] {F : ι → Set X}
    {n : ℕ} : coverOrder F ≤ n ↔ ∀ x : X, {i : ι | x ∈ F i}.ncard ≤ n + 1 :=
  coverOrder_le_iff.trans hasCoverOrderLE_iff_forall_ncard_le

/-- For finite index type `ι` and `n : ℕ`, `coverOrder F = n` holds if and only if every point
belongs to at most `n + 1` sets `F i` and some point belongs to exactly `n + 1` sets `F i`. -/
theorem coverOrder_eq_iff_forall_ncard_le {X : Type*} {ι : Type*} [Finite ι] {F : ι → Set X}
    {n : ℕ} :
    coverOrder F = n ↔
      (∀ x : X, {i : ι | x ∈ F i}.ncard ≤ n + 1) ∧ ∃ x : X, {i : ι | x ∈ F i}.ncard = n + 1 := by
  classical
  cases nonempty_fintype ι
  rw [coverOrder_eq_iff, hasCoverOrderLE_iff_forall_ncard_le]
  refine and_congr_right fun hle ↦ ⟨?_, ?_⟩
  · rintro ⟨S, hScard, x, hx⟩
    refine ⟨x, le_antisymm (hle x) ?_⟩
    have hsub : (S : Set ι) ⊆ {i : ι | x ∈ F i} := fun i hi ↦ mem_iInter₂.mp hx i hi
    simpa [hScard] using Set.ncard_le_ncard hsub (Set.toFinite _)
  · rintro ⟨x, hx⟩
    let S : Finset ι := Finset.univ.filter fun i ↦ x ∈ F i
    have hc : {i : ι | x ∈ F i}.ncard = S.card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext i
      simp [S]
    refine ⟨S, by omega, x, ?_⟩
    exact mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- `setCoverOrder ℱ = ⊥` if and only if every member of `ℱ` is empty. -/
theorem setCoverOrder_eq_bot_iff {X : Type*} {ℱ : Set (Set X)} :
    setCoverOrder ℱ = ⊥ ↔ ∀ U ∈ ℱ, U = ∅ := by
  simpa [setCoverOrder_def] using coverOrder_eq_bot_iff (F := (Subtype.val : ℱ → Set X))

/-- For `n : ℕ`, `setCoverOrder ℱ ≤ n` holds if and only if every subfamily of size `> n + 1` in
`ℱ` has empty intersection. -/
theorem setCoverOrder_le_iff {X : Type*} {ℱ : Set (Set X)} {n : ℕ} :
    setCoverOrder ℱ ≤ n ↔ ∀ S : Finset ℱ, n + 1 < S.card → (⋂ U ∈ S, (U : Set X)) = ∅ :=
  coverOrder_le_iff

/-- `coverOrder` of a family is at least `setCoverOrder` of its range. -/
theorem setCoverOrder_range_le {X : Type*} {ι : Type*} (F : ι → Set X) :
    setCoverOrder (Set.range F) ≤ coverOrder F := by
  refine sSup_le ?_
  rintro d ⟨S, hSne, ⟨x, hx⟩, rfl⟩
  classical
  let pick : Set.range F → ι := fun U ↦ U.property.choose
  have hpick_eq (U : Set.range F) : F (pick U) = U.val := U.property.choose_spec
  have hpick_inj : Function.Injective pick := fun U₁ U₂ h ↦
    Subtype.ext ((hpick_eq U₁).symm.trans ((congrArg F h).trans (hpick_eq U₂)))
  let T : Finset ι := S.image pick
  have hTcard : T.card = S.card := Finset.card_image_of_injective S hpick_inj
  have hTne : T.Nonempty := hSne.image pick
  have hxT : x ∈ ⋂ i ∈ T, F i := by
    refine mem_iInter₂.mpr fun i hi ↦ ?_
    rcases Finset.mem_image.mp hi with ⟨U, hUS, rfl⟩
    rw [hpick_eq U]
    exact mem_iInter₂.mp hx U hUS
  refine le_sSup ⟨T, hTne, ⟨x, hxT⟩, ?_⟩
  simp [hTcard]

end CoverOrder

section ShrinkingAndNormality

private lemma withBot_enat_cases (d : WithBot ℕ∞) : d = ⊥ ∨ d = ⊤ ∨ ∃ n : ℕ, d = n := by
  cases d using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe a =>
    cases a using ENat.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe n => exact Or.inr (Or.inr ⟨n, rfl⟩)

/-- **Open-shrinking characterization of covering dimension**: for any topological space `X` and
any `d : WithBot ℕ∞`, `coveringDim X ≤ d` if and only if every finite open cover `{U₁, …, Uₖ}`
of `X` has an open shrinking `{V₁, …, Vₖ}` covering `X` with `coverOrder V ≤ d`. -/
theorem coveringDim_le_iff_forall_isOpen_cover_exists_shrinking {X : Type*} [TopologicalSpace X]
    {d : WithBot ℕ∞} :
    coveringDim X ≤ d ↔
      ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
        ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧
          (⋃ i, V i) = univ ∧ coverOrder V ≤ d := by
  rcases withBot_enat_cases d with rfl | rfl | ⟨n, rfl⟩
  · constructor
    · intro hdim k U _ _
      have hX : IsEmpty X := coveringDim_eq_bot_iff.mp (le_bot_iff.mp hdim)
      refine ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ ↦ empty_subset _,
        eq_univ_of_forall fun x ↦ hX.elim x, ?_⟩
      rw [coverOrder_eq_bot_iff.mpr fun _ ↦ rfl]
    · intro h
      have hbot : coveringDim X = ⊥ := by
        rw [coveringDim_eq_bot_iff]
        refine ⟨fun x ↦ ?_⟩
        obtain ⟨V, -, -, hVcov, hVord⟩ :=
          h 1 (fun _ ↦ univ) (fun _ ↦ isOpen_univ) (iUnion_const univ)
        have hVempty : ∀ i, V i = ∅ := coverOrder_eq_bot_iff.mp (le_bot_iff.mp hVord)
        obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
        rw [hVempty i] at hxi
        exact hxi
      exact hbot.le
  · exact ⟨fun _ k U hUo hUc ↦ ⟨U, hUo, fun _ ↦ Subset.rfl, hUc, le_top⟩, fun _ ↦ le_top⟩
  · rw [coveringDim_le_iff]
    refine ⟨fun h k U hUo hUc ↦ ?_, fun h k U hUo hUc ↦ ?_⟩
    · obtain ⟨V, hVo, hVU, hVcov, hVcard⟩ := h k U hUo hUc
      exact ⟨V, hVo, hVU, hVcov, coverOrder_le_iff_forall_ncard_le.mpr hVcard⟩
    · obtain ⟨V, hVo, hVU, hVcov, hVord⟩ := h k U hUo hUc
      exact ⟨V, hVo, hVU, hVcov, coverOrder_le_iff_forall_ncard_le.mp hVord⟩

/-- **Open-refinement characterization of covering dimension**: for any topological space `X` and
any `d : WithBot ℕ∞`, `coveringDim X ≤ d` if and only if every finite open cover of `X` admits a
finite open refinement of `coverOrder ≤ d`. -/
theorem coveringDim_le_iff_forall_isOpen_cover_exists_refinement {X : Type*} [TopologicalSpace X]
    {d : WithBot ℕ∞} :
    coveringDim X ≤ d ↔
      ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
        ∃ (r : ℕ) (V : Fin r → Set X), (∀ j, IsOpen (V j)) ∧ (⋃ j, V j) = univ ∧
          (∀ j, ∃ i, V j ⊆ U i) ∧ coverOrder V ≤ d := by
  rw [coveringDim_le_iff_forall_isOpen_cover_exists_shrinking]
  constructor
  · intro h k U hUo hUc
    obtain ⟨V, hVo, hVU, hVcov, hVord⟩ := h k U hUo hUc
    exact ⟨k, V, hVo, hVcov, fun i ↦ ⟨i, hVU i⟩, hVord⟩
  · intro h k U hUo hUc
    obtain ⟨r, V, hVo, hVcov, href, hVord⟩ := h k U hUo hUc
    rcases withBot_enat_cases d with rfl | rfl | ⟨n, rfl⟩
    · have hVempty : ∀ j, V j = ∅ := coverOrder_eq_bot_iff.mp (le_bot_iff.mp hVord)
      have hX : IsEmpty X := ⟨fun x ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
        rw [hVempty j] at hj
        exact hj⟩
      refine ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ ↦ empty_subset _,
        eq_univ_of_forall fun x ↦ hX.elim x, ?_⟩
      rw [coverOrder_eq_bot_iff.mpr fun _ ↦ rfl]
    · exact ⟨U, hUo, fun _ ↦ Subset.rfl, hUc, le_top⟩
    · obtain ⟨W, hWo, hWU, hWcov, hWcard⟩ :=
        exists_open_shrinking_of_refinement hVo href hVcov
          (coverOrder_le_iff_forall_ncard_le.mp hVord)
      exact ⟨W, hWo, hWU, hWcov, coverOrder_le_iff_forall_ncard_le.mpr hWcard⟩

/-- Any topological space with `coveringDim X ≤ 0` is normal. -/
theorem normalSpace_of_coveringDim_le_zero {X : Type*} [TopologicalSpace X]
    (h : coveringDim X ≤ 0) : NormalSpace X :=
  let _ : UltranormalSpace X := coveringDim_le_zero_iff_ultranormalSpace.mp h
  UltranormalSpace.toNormalSpace

/-- Any topological space with `coveringDim X = 0` is normal. -/
theorem normalSpace_of_coveringDim_eq_zero {X : Type*} [TopologicalSpace X]
    (h : coveringDim X = 0) : NormalSpace X :=
  normalSpace_of_coveringDim_le_zero h.le

end ShrinkingAndNormality

section CozeroCoveringDimension

variable (X : Type*) [TopologicalSpace X]

/-- `X` has Katětov cozero covering dimension strictly less than `m` if every finite cozero
cover of `X` admits a cozero shrinking covering `X` of pointwise multiplicity at most `m`. -/
@[expose] def HasCozeroCoveringDimLT (m : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, U i ∈ cozeroSets X) → (⋃ i, U i) = univ →
    ∃ V : Fin k → Set X, (∀ i, V i ∈ cozeroSets X) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
      ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ m

/-- Definitional characterization of `TopologicalSpace.HasCozeroCoveringDimLT`. -/
theorem hasCozeroCoveringDimLT_def (m : ℕ) :
    HasCozeroCoveringDimLT X m = ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, U i ∈ cozeroSets X) →
      (⋃ i, U i) = univ → ∃ V : Fin k → Set X, (∀ i, V i ∈ cozeroSets X) ∧
        (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧ ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ m :=
  rfl

variable {X} in
/-- Equivalence characterization of `TopologicalSpace.HasCozeroCoveringDimLT`. -/
@[grind =]
theorem hasCozeroCoveringDimLT_iff {m : ℕ} :
    HasCozeroCoveringDimLT X m ↔
      ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, U i ∈ cozeroSets X) → (⋃ i, U i) = univ →
        ∃ V : Fin k → Set X, (∀ i, V i ∈ cozeroSets X) ∧ (∀ i, V i ⊆ U i) ∧
          (⋃ i, V i) = univ ∧ ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ m :=
  Iff.rfl

/-- `X` has Katětov cozero covering dimension at most `n` if `HasCozeroCoveringDimLT X (n + 1)`
holds. -/
abbrev HasCozeroCoveringDimLE (n : ℕ) : Prop :=
  HasCozeroCoveringDimLT X (n + 1)

/-- Katětov's cozero covering dimension $\dim_0 X \in \mathrm{WithBot}\,\mathbb{N}_\infty$. -/
@[expose] noncomputable def cozeroCoveringDim : WithBot ℕ∞ :=
  sInf {n : WithBot ℕ∞ | ∀ i : ℕ, n < i → HasCozeroCoveringDimLT X i}

/-- Definitional formula for `TopologicalSpace.cozeroCoveringDim`. -/
theorem cozeroCoveringDim_def :
    cozeroCoveringDim X = sInf {n : WithBot ℕ∞ | ∀ i : ℕ, n < i → HasCozeroCoveringDimLT X i} :=
  rfl

/-- `X` has finite cozero covering dimension if `HasCozeroCoveringDimLE X n` holds for some
`n : ℕ`. -/
@[expose] def HasFiniteCozeroCoveringDim : Prop :=
  ∃ n : ℕ, HasCozeroCoveringDimLE X n

/-- Definitional characterization of `TopologicalSpace.HasFiniteCozeroCoveringDim`. -/
theorem hasFiniteCozeroCoveringDim_def :
    HasFiniteCozeroCoveringDim X = ∃ n : ℕ, HasCozeroCoveringDimLE X n :=
  rfl

variable {X} in
/-- Equivalence characterization of `TopologicalSpace.HasFiniteCozeroCoveringDim`. -/
@[grind =]
theorem hasFiniteCozeroCoveringDim_iff :
    HasFiniteCozeroCoveringDim X ↔ ∃ n : ℕ, HasCozeroCoveringDimLE X n :=
  Iff.rfl

variable {X} in
/-- `HasCozeroCoveringDimLE X n` implies `HasFiniteCozeroCoveringDim X`. -/
theorem HasCozeroCoveringDimLE.hasFiniteCozeroCoveringDim {n : ℕ}
    (h : HasCozeroCoveringDimLE X n) : HasFiniteCozeroCoveringDim X :=
  ⟨n, h⟩

variable {X} in
/-- `HasCozeroCoveringDimLT X 0` holds if and only if `X` is empty. -/
theorem hasCozeroCoveringDimLT_zero_iff : HasCozeroCoveringDimLT X 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩,
    fun h k U hU hcov ↦ ⟨U, hU, fun _ ↦ Subset.rfl, hcov, h.elim⟩⟩
  obtain ⟨V, -, -, hVcov, hVcard⟩ :=
    h 1 (fun _ ↦ univ) (fun _ ↦ univ_mem_cozeroSets) (iUnion_const univ)
  rcases mem_iUnion.mp (hVcov ▸ mem_univ x) with ⟨i, hxi⟩
  exact Nat.lt_irrefl 0 (((Set.ncard_pos (toFinite _)).mpr ⟨i, hxi⟩).trans_le (hVcard x))

variable {X} in
/-- Monotonicity of `HasCozeroCoveringDimLT` in the multiplicity bound. -/
theorem HasCozeroCoveringDimLT.mono {m n : ℕ} (hmn : m ≤ n) (h : HasCozeroCoveringDimLT X m) :
    HasCozeroCoveringDimLT X n := fun k U hU hcov ↦
  let ⟨V, hVc, hVs, hVcov, hVcard⟩ := h k U hU hcov
  ⟨V, hVc, hVs, hVcov, fun x ↦ (hVcard x).trans hmn⟩

variable {X} in
/-- Monotonicity of `HasCozeroCoveringDimLE` in the dimension bound. -/
theorem HasCozeroCoveringDimLE.mono {m n : ℕ} (hmn : m ≤ n) (h : HasCozeroCoveringDimLE X m) :
    HasCozeroCoveringDimLE X n :=
  HasCozeroCoveringDimLT.mono (Nat.add_le_add_right hmn 1) h

/-- An empty space satisfies `HasCozeroCoveringDimLT X n` for every `n`. -/
theorem hasCozeroCoveringDimLT_of_isEmpty [IsEmpty X] (n : ℕ) : HasCozeroCoveringDimLT X n :=
  (hasCozeroCoveringDimLT_zero_iff.mpr ‹_›).mono (Nat.zero_le n)

variable {X} in
private lemma hasCozeroCoveringDimLT_of_cozeroCoveringDim_lt {n : ℕ}
    (h : cozeroCoveringDim X < n) : HasCozeroCoveringDimLT X n := by
  by_contra hn
  exact h.not_ge (le_sInf fun _ ha ↦ not_lt.mp fun hlt ↦ hn (ha n hlt))

variable {X} in
/-- For `n : ℕ`, `cozeroCoveringDim X ≤ n` if and only if `HasCozeroCoveringDimLE X n` holds. -/
theorem cozeroCoveringDim_le_iff {n : ℕ} : cozeroCoveringDim X ≤ n ↔ HasCozeroCoveringDimLE X n :=
  ⟨fun h ↦ hasCozeroCoveringDimLT_of_cozeroCoveringDim_lt
      (h.trans_lt (by exact_mod_cast n.lt_add_one)),
    fun h ↦ sInf_le fun _ hm ↦ HasCozeroCoveringDimLT.mono (by simpa using hm) h⟩

variable {X} in
/-- For `n : ℕ`, `cozeroCoveringDim X < n` if and only if `HasCozeroCoveringDimLT X n` holds. -/
theorem cozeroCoveringDim_lt_iff {n : ℕ} : cozeroCoveringDim X < n ↔ HasCozeroCoveringDimLT X n :=
  ⟨hasCozeroCoveringDimLT_of_cozeroCoveringDim_lt, fun h ↦ match n with
    | 0 => (show cozeroCoveringDim X ≤ ⊥ from
        sInf_le fun _ _ ↦ h.mono (Nat.zero_le _)).trans_lt (by simp)
    | n + 1 => (cozeroCoveringDim_le_iff.mpr h).trans_lt (by exact_mod_cast n.lt_add_one)⟩

variable {X} in
/-- Exact evaluation of `cozeroCoveringDim X = n` from upper and negated lower bounds. -/
theorem cozeroCoveringDim_eq (n : ℕ) (hle : HasCozeroCoveringDimLE X n)
    (hlt : ¬ HasCozeroCoveringDimLT X n) : cozeroCoveringDim X = n :=
  (cozeroCoveringDim_le_iff.mpr hle).antisymm (not_lt.mp (cozeroCoveringDim_lt_iff.not.mpr hlt))

variable {X} in
/-- The cozero covering dimension of `X` is `⊥` if and only if `X` is empty. -/
@[simp, grind =]
theorem cozeroCoveringDim_eq_bot_iff : cozeroCoveringDim X = ⊥ ↔ IsEmpty X := by
  simp_rw [← hasCozeroCoveringDimLT_zero_iff, ← cozeroCoveringDim_lt_iff,
    WithBot.lt_coe_bot.symm, bot_eq_zero', Nat.cast_zero, WithBot.coe_zero]

/-- The cozero covering dimension of an empty space is `⊥`. -/
@[simp, grind =]
theorem cozeroCoveringDim_of_isEmpty [IsEmpty X] : cozeroCoveringDim X = ⊥ :=
  cozeroCoveringDim_eq_bot_iff.mpr ‹_›

/-- Every nonempty space has nonnegative cozero covering dimension. -/
theorem cozeroCoveringDim_nonneg_of_nonempty [Nonempty X] : 0 ≤ cozeroCoveringDim X :=
  not_lt.mp <| cozeroCoveringDim_lt_iff.not.mpr <|
    hasCozeroCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X)

variable {X} in
/-- If `X` is nonempty and satisfies `HasCozeroCoveringDimLE X 0`, then `cozeroCoveringDim X = 0`.
-/
theorem cozeroCoveringDim_eq_zero_of_hasCozeroCoveringDimLE_zero [Nonempty X]
    (h : HasCozeroCoveringDimLE X 0) : cozeroCoveringDim X = 0 :=
  cozeroCoveringDim_eq 0 h (hasCozeroCoveringDimLT_zero_iff.not.mpr (not_isEmpty_of_nonempty X))

variable {X} in
/-- `cozeroCoveringDim X = ⊤` if and only if `X` does not have finite cozero covering dimension.
-/
theorem cozeroCoveringDim_eq_top_iff :
    cozeroCoveringDim X = ⊤ ↔ ¬ HasFiniteCozeroCoveringDim X := by
  refine ⟨fun h ⟨n, hn⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : cozeroCoveringDim X ≤ n := cozeroCoveringDim_le_iff.mpr hn
    exact not_lt_of_ge (by rwa [h] at hle) (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  · rcases withBot_enat_cases (cozeroCoveringDim X) with hd | hd | ⟨n, hd⟩
    · have h0 : cozeroCoveringDim X ≤ (0 : ℕ) := hd ▸ bot_le
      exact absurd (cozeroCoveringDim_le_iff.mp h0) fun h0' ↦ h ⟨0, h0'⟩
    · exact hd
    · exact absurd (cozeroCoveringDim_le_iff.mp hd.le) fun hn ↦ h ⟨n, hn⟩

private lemma finite_iUnion_mem_cozeroSets {Y ι : Type*} [TopologicalSpace Y] {s : Finset ι}
    {W : ι → Set Y} (hW : ∀ i, W i ∈ cozeroSets Y) : (⋃ i ∈ s, W i) ∈ cozeroSets Y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using empty_mem_cozeroSets (X := Y)
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_cozeroSets (hW a) ih

variable {X} in
/-- Grouping a finite cozero cover `W` refining `U` yields an index-preserving cozero shrinking
without increasing pointwise multiplicity. -/
theorem exists_cozero_shrinking_of_refinement {α β : Type*} [Finite β]
    {U : α → Set X} {W : β → Set X} {m : ℕ} (hW_coz : ∀ j, W j ∈ cozeroSets X)
    (href : ∀ j, ∃ i, W j ⊆ U i) (hW_cov : (⋃ j, W j) = univ)
    (hW_card : ∀ x : X, {j : β | x ∈ W j}.ncard ≤ m) :
    ∃ V : α → Set X, (∀ i, V i ∈ cozeroSets X) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
      ∀ x : X, {i : α | x ∈ V i}.ncard ≤ m := by
  classical
  cases nonempty_fintype β
  choose f hf using href
  let V : α → Set X := fun i ↦ ⋃ j ∈ Finset.univ.filter (fun j ↦ f j = i), W j
  refine ⟨V, fun i ↦ finite_iUnion_mem_cozeroSets hW_coz, ?_, ?_, fun x ↦ ?_⟩
  · intro i x hx
    simp only [V, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at hx
    rcases hx with ⟨j, rfl, hxj⟩
    exact hf j hxj
  · ext x
    simp only [V, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
      mem_univ, iff_true]
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ x)
    exact ⟨f j, j, rfl, hxj⟩
  · have heq : {i : α | x ∈ V i} = f '' {j : β | x ∈ W j} := by
      ext i
      simp only [V, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop, mem_image, and_comm]
    rw [heq]
    exact (Set.ncard_image_le (toFinite _)).trans (hW_card x)

variable {X} in
/-- `HasCozeroCoveringDimLE X n` holds if and only if every finite cozero cover of `X` admits a
finite cozero refinement of `coverOrder ≤ n`. -/
theorem hasCozeroCoveringDimLE_iff_forall_cozero_refinement {n : ℕ} :
    HasCozeroCoveringDimLE X n ↔
      ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, U i ∈ cozeroSets X) → (⋃ i, U i) = univ →
        ∃ (r : ℕ) (V : Fin r → Set X), (∀ j, V j ∈ cozeroSets X) ∧ (⋃ j, V j) = univ ∧
          (∀ j, ∃ i, V j ⊆ U i) ∧ coverOrder V ≤ n := by
  constructor
  · intro h k U hUc hUcov
    obtain ⟨V, hVc, hVU, hVcov, hVcard⟩ := h k U hUc hUcov
    exact ⟨k, V, hVc, hVcov, fun i ↦ ⟨i, hVU i⟩, coverOrder_le_iff_forall_ncard_le.mpr hVcard⟩
  · intro h k U hUc hUcov
    obtain ⟨r, V, hVc, hVcov, href, hVord⟩ := h k U hUc hUcov
    exact exists_cozero_shrinking_of_refinement hVc href hVcov
      (coverOrder_le_iff_forall_ncard_le.mp hVord)

variable {X} in
/-- For any `d : WithBot ℕ∞`, `cozeroCoveringDim X ≤ d` if and only if every finite cozero cover
of `X` admits a finite cozero refinement of `coverOrder ≤ d`. -/
theorem cozeroCoveringDim_le_iff_forall_cozero_refinement {d : WithBot ℕ∞} :
    cozeroCoveringDim X ≤ d ↔
      ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, U i ∈ cozeroSets X) → (⋃ i, U i) = univ →
        ∃ (r : ℕ) (V : Fin r → Set X), (∀ j, V j ∈ cozeroSets X) ∧ (⋃ j, V j) = univ ∧
          (∀ j, ∃ i, V j ⊆ U i) ∧ coverOrder V ≤ d := by
  rcases withBot_enat_cases d with rfl | rfl | ⟨n, rfl⟩
  · constructor
    · intro hdim k U _ _
      have hX : IsEmpty X := cozeroCoveringDim_eq_bot_iff.mp (le_bot_iff.mp hdim)
      refine ⟨k, fun _ ↦ ∅, fun _ ↦ empty_mem_cozeroSets,
        eq_univ_of_forall fun x ↦ hX.elim x, fun j ↦ ⟨j, empty_subset _⟩, ?_⟩
      rw [coverOrder_eq_bot_iff.mpr fun _ ↦ rfl]
    · intro h
      have hbot : cozeroCoveringDim X = ⊥ := by
        rw [cozeroCoveringDim_eq_bot_iff]
        refine ⟨fun x ↦ ?_⟩
        obtain ⟨r, V, -, hVcov, -, hVord⟩ :=
          h 1 (fun _ ↦ univ) (fun _ ↦ univ_mem_cozeroSets) (iUnion_const univ)
        have hVempty : ∀ j, V j = ∅ := coverOrder_eq_bot_iff.mp (le_bot_iff.mp hVord)
        obtain ⟨j, hxj⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
        rw [hVempty j] at hxj
        exact hxj
      exact hbot.le
  · exact ⟨fun _ k U hUc hUcov ↦ ⟨k, U, hUc, hUcov, fun i ↦ ⟨i, Subset.rfl⟩, le_top⟩,
      fun _ ↦ le_top⟩
  · exact cozeroCoveringDim_le_iff.trans hasCozeroCoveringDimLE_iff_forall_cozero_refinement

end CozeroCoveringDimension

section NormalCozeroComparison

/-- Shrinking an arbitrary finite open cover of a normal space yields a cozero cover whose
closures lie inside the original open sets. -/
private lemma exists_cozero_cover_closure_subset_of_normal {Y : Type*} [TopologicalSpace Y]
    [NormalSpace Y] {k : ℕ} {U : Fin k → Set Y} (hUo : ∀ i, IsOpen (U i))
    (hUc : (⋃ i, U i) = univ) :
    ∃ C : Fin k → Set Y, (∀ i, C i ∈ cozeroSets Y) ∧ (⋃ i, C i) = univ ∧
      ∀ i, closure (C i) ⊆ U i := by
  obtain ⟨W, hWsub, -, hWcl⟩ := exists_subset_iUnion_closure_subset isClosed_univ hUo
    (fun _ _ ↦ Set.finite_univ.subset (subset_univ _)) hUc.ge
  have hdisj (i : Fin k) : Disjoint (closure (W i)) (U i)ᶜ :=
    Set.disjoint_left.mpr fun y hyW hyU ↦ hyU (hWcl i hyW)
  choose g hg0 hg1 _ using fun i : Fin k ↦
    exists_continuous_zero_one_of_isClosed isClosed_closure (hUo i).isClosed_compl (hdisj i)
  let hfun (i : Fin k) : C(Y, ℝ) :=
    ⟨fun y ↦ max (1 / 2 - g i y) 0, (continuous_const.sub (g i).continuous).max continuous_const⟩
  let C : Fin k → Set Y := fun i ↦ {y | hfun i y ≠ 0}
  have hCeq (i : Fin k) (y : Y) : y ∈ C i ↔ g i y < 1 / 2 := by
    simp [C, hfun]
  refine ⟨C, fun i ↦ mem_cozeroSets_iff.mpr ⟨hfun i, rfl⟩, eq_univ_of_forall fun y ↦ ?_,
    fun i ↦ ?_⟩
  · obtain ⟨i, hyW⟩ := mem_iUnion.mp (hWsub (mem_univ y))
    refine mem_iUnion.mpr ⟨i, (hCeq i y).mpr ?_⟩
    rw [hg0 i (subset_closure hyW)]
    norm_num
  · refine (closure_minimal (fun y hy ↦ (hCeq i y).mp hy |>.le)
      (isClosed_le (g i).continuous continuous_const)).trans fun y hy ↦ ?_
    by_contra hyU
    have hy1 : g i y = 1 := hg1 i hyU
    have hle : (1 : ℝ) ≤ 1 / 2 := hy1 ▸ hy
    norm_num at hle

/-- In any normal topological space `X`, `HasCozeroCoveringDimLT X m` holds if and only if
`HasCoveringDimLT X m` holds. -/
theorem hasCozeroCoveringDimLT_iff_hasCoveringDimLT_of_normalSpace {X : Type*}
    [TopologicalSpace X] [NormalSpace X] {m : ℕ} :
    HasCozeroCoveringDimLT X m ↔ HasCoveringDimLT X m := by
  constructor
  · intro h k U hUo hUc
    obtain ⟨C, hCc, hCcov, hCcl⟩ := exists_cozero_cover_closure_subset_of_normal hUo hUc
    obtain ⟨V, hVc, hVC, hVcov, hVcard⟩ := h k C hCc hCcov
    exact ⟨V, fun i ↦ isOpen_of_mem_cozeroSets (hVc i),
      fun i ↦ (hVC i).trans (subset_closure.trans (hCcl i)), hVcov, hVcard⟩
  · intro h k U hUc hUcov
    obtain ⟨V, hVo, hVU, hVcov, hVcard⟩ :=
      h k U (fun i ↦ isOpen_of_mem_cozeroSets (hUc i)) hUcov
    obtain ⟨C, hCc, hCcov, hCcl⟩ := exists_cozero_cover_closure_subset_of_normal hVo hVcov
    refine ⟨C, hCc, fun i ↦ (subset_closure.trans (hCcl i)).trans (hVU i), hCcov, fun x ↦ ?_⟩
    exact (Set.ncard_le_ncard (fun i hi ↦ hCcl i (subset_closure hi)) (toFinite _)).trans (hVcard x)

/-- In any normal topological space `X`, `cozeroCoveringDim X = coveringDim X`. -/
theorem cozeroCoveringDim_eq_coveringDim_of_normalSpace (X : Type*) [TopologicalSpace X]
    [NormalSpace X] : cozeroCoveringDim X = coveringDim X := by
  simp_rw [cozeroCoveringDim_def, coveringDim_def,
    hasCozeroCoveringDimLT_iff_hasCoveringDimLT_of_normalSpace]

end NormalCozeroComparison

section StoneCechDimension

universe u

private lemma continuous_sum_fin {Y : Type*} [TopologicalSpace Y] {k : ℕ} (f : Fin k → Y → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous fun y ↦ ∑ i : Fin k, f i y := by
  induction k with
  | zero =>
    simpa using continuous_const
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)

private lemma exists_unitInterval_partition_of_cozero {X : Type*} [TopologicalSpace X]
    {k : ℕ} {U : Fin k → Set X} (hUc : ∀ i, U i ∈ cozeroSets X)
    (hUcov : (⋃ i, U i) = univ) :
    ∃ h : Fin k → C(X, unitInterval),
      (∀ i, {x | h i x ≠ 0} = U i) ∧ ∀ x : X, ∑ i : Fin k, (h i x : ℝ) = 1 := by
  choose f hf using fun i ↦ mem_cozeroSets_iff_exists_unitInterval.mp (hUc i)
  let S : X → ℝ := fun x ↦ ∑ i : Fin k, (f i x : ℝ)
  have hS_cont : Continuous S :=
    continuous_sum_fin _ fun i ↦ continuous_subtypeVal.comp (f i).continuous
  have hS_pos : ∀ x : X, 0 < S x := by
    intro x
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov ▸ mem_univ x)
    have hfix : f i x ≠ 0 := by rw [hf i] at hxi; exact hxi
    have hpos_i : 0 < (f i x : ℝ) :=
      lt_of_le_of_ne (f i x).property.1 (Subtype.coe_ne_coe.mpr hfix).symm
    exact lt_of_lt_of_le hpos_i
      (Finset.single_le_sum (fun j _ ↦ (f j x).property.1) (Finset.mem_univ i))
  let h : Fin k → C(X, unitInterval) := fun i ↦
    ⟨fun x ↦ ⟨(f i x : ℝ) / S x,
      ⟨div_nonneg (f i x).property.1 (hS_pos x).le,
        div_le_one_of_le₀ (Finset.single_le_sum (fun j _ ↦ (f j x).property.1) (Finset.mem_univ i))
          (hS_pos x).le⟩⟩,
      Continuous.subtype_mk
        ((continuous_subtypeVal.comp (f i).continuous).div hS_cont fun x ↦ (hS_pos x).ne') _⟩
  refine ⟨h, fun i ↦ ?_, fun x ↦ ?_⟩
  · ext x
    rw [hf i]
    simp only [mem_ofPred_eq, ← Subtype.coe_ne_coe]
    change (h i x : ℝ) ≠ 0 ↔ (f i x : ℝ) ≠ 0
    have hdiv : (h i x : ℝ) = (f i x : ℝ) / S x := rfl
    rw [hdiv, div_ne_zero_iff]
    exact ⟨fun p ↦ p.1, fun p ↦ ⟨p, (hS_pos x).ne'⟩⟩
  · change (∑ i : Fin k, (f i x : ℝ) / S x) = 1
    rw [← Finset.sum_div, div_self (hS_pos x).ne']

private lemma finset_biInter_mem_zeroSets {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {Z : ι → Set X} (hZ : ∀ i ∈ s, Z i ∈ zeroSets X) : (⋂ i ∈ s, Z i) ∈ zeroSets X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using univ_mem_zeroSets (X := X)
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact inter_mem_zeroSets (hZ a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi))

private lemma iInter_closure_stoneCechUnit_of_zeroSets {X : Type u} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {Z : ι → Set X}
    (hZ : ∀ i ∈ s, Z i ∈ zeroSets X) :
    (⋂ i ∈ s, closure (stoneCechUnit '' Z i)) = closure (stoneCechUnit '' ⋂ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have haZ : Z a ∈ zeroSets X := hZ a (Finset.mem_insert_self a _)
      have hsZ : ∀ i ∈ s, Z i ∈ zeroSets X := fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi)
      have hInterZ : (⋂ i ∈ s, Z i) ∈ zeroSets X := finset_biInter_mem_zeroSets s hsZ
      rw [Finset.set_biInter_insert, Finset.set_biInter_insert, ih hne hsZ,
        ← closure_stoneCechUnit_inter_of_mem_zeroSets haZ hInterZ]

/-- For any topological space `X`, `HasCozeroCoveringDimLT X m` implies
`HasCoveringDimLT (StoneCech X) m`. -/
theorem hasCoveringDimLT_stoneCech_of_hasCozeroCoveringDimLT {X : Type u} [TopologicalSpace X]
    {m : ℕ} (h : HasCozeroCoveringDimLT X m) : HasCoveringDimLT (StoneCech X) m := by
  classical
  intro k Utilde hUo hUcov
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hE : IsEmpty (StoneCech X) := ⟨fun p ↦ by
      have hp := hUcov ▸ mem_univ p
      simp at hp⟩
    exact hasCoveringDimLT_of_isEmpty (StoneCech X) m 0 Utilde hUo hUcov
  · -- Step 1: Shrink `Utilde` to a cozero cover `Ctilde` in normal `βX`, pull back to `X`,
    -- and choose a cozero shrinking `V` of pointwise multiplicity `≤ m`.
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨Ctilde, hCc, hCcov, hCcl⟩ := exists_cozero_cover_closure_subset_of_normal hUo hUcov
    let U : Fin k → Set X := fun i ↦ stoneCechUnit ⁻¹' Ctilde i
    have hUc : ∀ i, U i ∈ cozeroSets X :=
      fun i ↦ preimage_mem_cozeroSets_of_continuous continuous_stoneCechUnit (hCc i)
    have hUc_cov : (⋃ i, U i) = univ := by
      rw [← preimage_iUnion, hCcov, preimage_univ]
    obtain ⟨V, hVc, hVU, hVcov, hVcard⟩ := h k U hUc hUc_cov
    -- Step 2: Lift `V` via `stoneCechOpenExt` and verify inclusion, covering, and multiplicity.
    let Vtilde : Fin k → Set (StoneCech X) := fun i ↦ stoneCechOpenExt (V i)
    refine ⟨Vtilde, fun i ↦ isOpen_stoneCechOpenExt (V i), fun i p hp ↦ hCcl i ?_, ?_, fun p ↦ ?_⟩
    · -- Step 2a: `Vtilde i ⊆ closure (Ctilde i) ⊆ Utilde i` by density of `stoneCechUnit`.
      by_contra hp_not
      have hp_mem : p ∈ closure (stoneCechUnit '' (V i)ᶜ) := by
        rw [mem_closure_iff]
        intro O hOo hpO
        have hne : (O ∩ (closure (Ctilde i))ᶜ).Nonempty := ⟨p, hpO, hp_not⟩
        obtain ⟨_, ⟨hxO, hxC⟩, x, rfl⟩ := denseRange_stoneCechUnit.inter_open_nonempty
          (O ∩ (closure (Ctilde i))ᶜ) (hOo.inter isClosed_closure.isOpen_compl) hne
        have hxV : x ∈ (V i)ᶜ := fun hxV ↦
          hxC (subset_closure (hVU i hxV))
        exact ⟨stoneCechUnit x, hxO, ⟨x, hxV, rfl⟩⟩
      exact hp hp_mem
    · -- Step 2b: `⋃ i, Vtilde i = univ` via finite zero-set closure intersection in `βX`.
      rw [eq_univ_iff_forall]
      intro p
      by_contra hp_not
      simp only [Vtilde, stoneCechOpenExt_def, mem_iUnion, mem_compl_iff, not_exists, not_not]
        at hp_not
      have hp_inter : p ∈ ⋂ i ∈ (Finset.univ : Finset (Fin k)),
          closure (stoneCechUnit '' (V i)ᶜ) :=
        mem_iInter₂.mpr fun i _ ↦ hp_not i
      have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      rw [iInter_closure_stoneCechUnit_of_zeroSets _ hne_fin
        fun i _ ↦ compl_mem_zeroSets_iff.mpr (hVc i)] at hp_inter
      have hemp : (⋂ i ∈ (Finset.univ : Finset (Fin k)), (V i)ᶜ) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
        exact mem_iInter₂.mp hx i (Finset.mem_univ i) hi
      rw [hemp, image_empty, closure_empty] at hp_inter
      exact hp_inter
    · -- Step 2c: Pointwise multiplicity of `Vtilde` is bounded by that of `V` via density.
      let S : Finset (Fin k) := Finset.univ.filter fun i ↦ p ∈ Vtilde i
      have hWo : IsOpen (⋂ i ∈ S, Vtilde i) :=
        isOpen_biInter_finset fun i _ ↦ isOpen_stoneCechOpenExt (V i)
      have hpW : p ∈ ⋂ i ∈ S, Vtilde i :=
        mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      obtain ⟨_, hxW, x, rfl⟩ :=
        denseRange_stoneCechUnit.inter_open_nonempty _ hWo ⟨p, hpW⟩
      have hsub : {i : Fin k | p ∈ Vtilde i} ⊆ {i : Fin k | x ∈ V i} := fun i hi ↦ by
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hxi := mem_iInter₂.mp hxW i hiS
        dsimp only [Vtilde] at hxi
        by_contra hxV
        exact hxi (subset_closure ⟨x, hxV, rfl⟩)
      exact (Set.ncard_le_ncard hsub (toFinite _)).trans (hVcard x)

/-- For any topological space `X`, `HasCozeroCoveringDimLT (StoneCech X) m` implies
`HasCozeroCoveringDimLT X m`. -/
theorem hasCozeroCoveringDimLT_of_hasCozeroCoveringDimLT_stoneCech {X : Type u}
    [TopologicalSpace X] {m : ℕ} (h : HasCozeroCoveringDimLT (StoneCech X) m) :
    HasCozeroCoveringDimLT X m := by
  intro k U hUc hUcov
  rcases Nat.eq_zero_or_pos k with rfl | _
  · have hX : IsEmpty X := ⟨fun x ↦ by
      have hx := hUcov ▸ mem_univ x
      simp at hx⟩
    exact hasCozeroCoveringDimLT_of_isEmpty X m 0 U hUc hUcov
  · -- Step 1: Build a continuous `[0, 1]` partition of unity for `U` and extend it to `βX`.
    obtain ⟨f, hfU, hfsum⟩ := exists_unitInterval_partition_of_cozero hUc hUcov
    let ftilde : Fin k → C(StoneCech X, unitInterval) := fun i ↦
      ⟨stoneCechExtend (β := unitInterval) (f i).continuous,
        continuous_stoneCechExtend (β := unitInterval) (f i).continuous⟩
    let Utilde : Fin k → Set (StoneCech X) := fun i ↦ {p | ftilde i p ≠ 0}
    have hUtilde_coz : ∀ i, Utilde i ∈ cozeroSets (StoneCech X) :=
      fun i ↦ mem_cozeroSets_iff_exists_unitInterval.mpr ⟨ftilde i, rfl⟩
    -- Step 2: Density of `stoneCechUnit` forces `∑ i, ftilde i p = 1`, so `Utilde` covers `βX`.
    have hsum_one : ∀ p : StoneCech X, ∑ i : Fin k, (ftilde i p : ℝ) = 1 := by
      let G : StoneCech X → ℝ := fun p ↦ ∑ i : Fin k, (ftilde i p : ℝ)
      have hGc : Continuous G :=
        continuous_sum_fin _ fun i ↦ continuous_subtypeVal.comp (ftilde i).continuous
      have hGeq : Set.range (stoneCechUnit (α := X)) ⊆ {p | G p = 1} := by
        rintro _ ⟨x, rfl⟩
        change (∑ i : Fin k,
          (stoneCechExtend (β := unitInterval) (f i).continuous (stoneCechUnit x) : ℝ)) = 1
        simp_rw [stoneCechExtend_stoneCechUnit]
        exact hfsum x
      have huniv : Set.univ ⊆ {p | G p = 1} := by
        rw [← denseRange_stoneCechUnit.closure_range]
        exact closure_minimal hGeq (isClosed_eq hGc continuous_const)
      exact fun p ↦ huniv (mem_univ p)
    have hUtilde_cov : (⋃ i, Utilde i) = univ := by
      rw [eq_univ_iff_forall]
      intro p
      by_contra hp
      simp only [Utilde, mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hp
      have h0 : ∑ i : Fin k, (ftilde i p : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hp i]
        rfl
      have h1 := hsum_one p
      linarith
    -- Step 3: Pull back a cozero shrinking on `βX` along `stoneCechUnit`.
    obtain ⟨Vtilde, hVc, hVU, hVcov, hVcard⟩ := h k Utilde hUtilde_coz hUtilde_cov
    refine ⟨fun i ↦ stoneCechUnit ⁻¹' Vtilde i,
      fun i ↦ preimage_mem_cozeroSets_of_continuous continuous_stoneCechUnit (hVc i),
      fun i x hx ↦ ?_, ?_, fun x ↦ hVcard (stoneCechUnit x)⟩
    · rw [← hfU i]
      have hxU : stoneCechUnit x ∈ Utilde i := hVU i hx
      change ftilde i (stoneCechUnit x) ≠ 0 at hxU
      simpa [ftilde, stoneCechExtend_stoneCechUnit] using hxU
    · rw [← preimage_iUnion, hVcov, preimage_univ]

/-- For any topological space `X`, `HasCozeroCoveringDimLT (StoneCech X) m` holds if and only if
`HasCozeroCoveringDimLT X m` holds. -/
theorem hasCozeroCoveringDimLT_stoneCech_iff {X : Type u} [TopologicalSpace X] {m : ℕ} :
    HasCozeroCoveringDimLT (StoneCech X) m ↔ HasCozeroCoveringDimLT X m := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  exact ⟨hasCozeroCoveringDimLT_of_hasCozeroCoveringDimLT_stoneCech, fun h ↦
    hasCozeroCoveringDimLT_iff_hasCoveringDimLT_of_normalSpace.mpr
      (hasCoveringDimLT_stoneCech_of_hasCozeroCoveringDimLT h)⟩

/-- For any topological space `X`, `HasCoveringDimLT (StoneCech X) m` holds if and only if
`HasCozeroCoveringDimLT X m` holds. -/
theorem hasCoveringDimLT_stoneCech_iff {X : Type u} [TopologicalSpace X] {m : ℕ} :
    HasCoveringDimLT (StoneCech X) m ↔ HasCozeroCoveringDimLT X m := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  exact hasCozeroCoveringDimLT_iff_hasCoveringDimLT_of_normalSpace.symm.trans
    hasCozeroCoveringDimLT_stoneCech_iff

/-- For every topological space `X`, $\dim_0(\beta X) = \dim_0 X$. -/
theorem cozeroCoveringDim_stoneCech (X : Type u) [TopologicalSpace X] :
    cozeroCoveringDim (StoneCech X) = cozeroCoveringDim X := by
  simp_rw [cozeroCoveringDim_def, hasCozeroCoveringDimLT_stoneCech_iff]

/-- For every topological space `X`, $\dim_0(\beta X) = \dim(\beta X)$. -/
theorem cozeroCoveringDim_eq_coveringDim_stoneCech (X : Type u) [TopologicalSpace X] :
    cozeroCoveringDim (StoneCech X) = coveringDim (StoneCech X) :=
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  cozeroCoveringDim_eq_coveringDim_of_normalSpace (StoneCech X)

/-- For every topological space `X`, $\dim(\beta X) = \dim_0 X$. -/
theorem coveringDim_stoneCech_eq_cozeroCoveringDim (X : Type u) [TopologicalSpace X] :
    coveringDim (StoneCech X) = cozeroCoveringDim X :=
  (cozeroCoveringDim_eq_coveringDim_stoneCech X).symm.trans (cozeroCoveringDim_stoneCech X)

/-- Combined Čech--Katětov--Stone--Čech equality $\dim_0 X = \dim_0(\beta X) = \dim(\beta X)$. -/
theorem cozeroCoveringDim_eq_cozeroCoveringDim_stoneCech_and_coveringDim (X : Type u)
    [TopologicalSpace X] :
    cozeroCoveringDim X = cozeroCoveringDim (StoneCech X) ∧
      cozeroCoveringDim (StoneCech X) = coveringDim (StoneCech X) :=
  ⟨(cozeroCoveringDim_stoneCech X).symm, cozeroCoveringDim_eq_coveringDim_stoneCech X⟩

end StoneCechDimension

section Witnesses

private lemma continuous_zeroPointNat_const (f : C(ZeroPointNat, ℝ)) (n : ZeroPointNat) :
    f n = f 0 := by
  by_contra hne
  let r : ℝ := |f n - f 0| / 2
  have hr : 0 < r := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) zero_lt_two
  let U : Set ZeroPointNat := f ⁻¹' Metric.ball (f n) r
  have hUo : IsOpen U := Metric.isOpen_ball.preimage f.continuous
  have h0U : (0 : ZeroPointNat) ∈ U := ZeroPointNat.isOpen_iff.mp hUo ⟨n, by simp [U, hr]⟩
  have hdist : |f 0 - f n| < r := by simpa [U, Metric.mem_ball, Real.dist_eq] using h0U
  rw [abs_sub_comm] at hdist
  dsimp only [r] at hdist
  linarith [abs_nonneg (f n - f 0)]

/-- Every cozero subset of `ZeroPointNat` is either empty or `Set.univ`. -/
theorem mem_cozeroSets_zeroPointNat_iff {U : Set ZeroPointNat} :
    U ∈ cozeroSets ZeroPointNat ↔ U = ∅ ∨ U = univ := by
  constructor
  · rintro ⟨f, rfl⟩
    by_cases h0 : f 0 = 0
    · left
      ext n
      simp [continuous_zeroPointNat_const f n, h0]
    · right
      ext n
      simp [continuous_zeroPointNat_const f n, h0]
  · rintro (rfl | rfl)
    · exact empty_mem_cozeroSets
    · exact univ_mem_cozeroSets

/-- Sharpness witness: `cozeroCoveringDim ZeroPointNat = 0`, even though
`coveringDim ZeroPointNat = ⊤` and `ZeroPointNat` is not normal. -/
@[simp]
theorem cozeroCoveringDim_zeroPointNat : cozeroCoveringDim ZeroPointNat = 0 := by
  refine cozeroCoveringDim_eq_zero_of_hasCozeroCoveringDimLE_zero ?_
  intro k U hUc hUcov
  have hex : ∃ i₀ : Fin k, U i₀ = univ := by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov ▸ mem_univ (0 : ZeroPointNat))
    rcases mem_cozeroSets_zeroPointNat_iff.mp (hUc i₀) with h_emp | h_univ
    · rw [h_emp] at hi₀
      exact False.elim hi₀
    · exact ⟨i₀, h_univ⟩
  obtain ⟨i₀, hi₀⟩ := hex
  classical
  let V : Fin k → Set ZeroPointNat := fun i ↦ if i = i₀ then univ else ∅
  refine ⟨V, fun i ↦ ?_, fun i ↦ ?_,
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨i₀, by simp [V]⟩, fun x ↦ ?_⟩
  · dsimp only [V]
    split_ifs
    · exact univ_mem_cozeroSets
    · exact empty_mem_cozeroSets
  · dsimp only [V]
    split_ifs with h
    · exact h ▸ hi₀.ge
    · exact empty_subset _
  · rw [show {i : Fin k | x ∈ V i} = {i₀} by ext i; simp [V], Set.ncard_singleton]

/-- Positive discrete witness: `cozeroCoveringDim Bool = 0`. -/
theorem cozeroCoveringDim_bool : cozeroCoveringDim Bool = 0 := by
  rw [cozeroCoveringDim_eq_coveringDim_of_normalSpace, coveringDim_eq_zero_of_discreteTopology]

/-- Negative witness on `ℝ`: `cozeroCoveringDim ℝ ≠ 0`. -/
theorem cozeroCoveringDim_ne_zero_real : cozeroCoveringDim ℝ ≠ 0 := by
  rw [cozeroCoveringDim_eq_coveringDim_of_normalSpace]
  exact coveringDim_ne_zero_of_preconnectedSpace ℝ

end Witnesses

end TopologicalSpace
