module

public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# Corson's Property `(C)` and Pol's Dual-Ball Characterization

This module develops Corson's property `(C)` (`NormedSpace.HasCorsonProperty`) on real seminormed
and Banach spaces, proving its permanence under continuous linear equivalences and closed subspaces,
sufficient conditions from weak Lindelöfness and norm separability, R. Pol's dual-ball
characterization via the Krein–Šmulian theorem, the countable-tightness criterion on the dual
closed unit ball, and examples and counterexamples on `ℝ`, `Fin n → ℝ`, and `ℓ^∞(ℝ)`.

## Main declarations

* `NormedSpace.HasCorsonProperty`, `NormedSpace.hasCorsonProperty_def`,
  `NormedSpace.hasCorsonProperty_iff`, `NormedSpace.hasCorsonProperty_iff_iInter`,
  `NormedSpace.HasCorsonProperty.exists_countable_biInter_eq_empty`: Corson's property `(C)` in
  set-family and indexed-family forms.
* `NormedSpace.HasCorsonProperty.of_continuousLinearEquiv`,
  `NormedSpace.hasCorsonProperty_iff_of_continuousLinearEquiv`,
  `NormedSpace.HasCorsonProperty.submodule`: invariance under continuous linear equivalences and
  inheritance by closed linear subspaces.
* `NormedSpace.isClosed_preimage_toWeakSpace_of_isClosed_convex`,
  `NormedSpace.hasCorsonProperty_of_lindelofSpace_weakSpace`,
  `NormedSpace.hasCorsonProperty_of_separableSpace`: weak closedness of norm-closed convex sets and
  Corson's property `(C)` for weak-Lindelöf and separable real seminormed spaces.
* `NormedSpace.HasCorsonProperty.exists_countable_subset_closure_dualClosedBall`,
  `NormedSpace.hasCorsonProperty_iff_dualClosedBall_countable_closure`: R. Pol's theorem
  characterizing Corson's property `(C)` of a real Banach space by countable weak-star closure
  tightness of convex subsets of the dual closed unit ball.
* `NormedSpace.hasCorsonProperty_of_isCountablyTight_dualClosedBall`: every real Banach space whose
  dual closed unit ball is weak-star countably tight has Corson's property `(C)`.
* `NormedSpace.hasCorsonProperty_real`, `NormedSpace.hasCorsonProperty_pi_fin`,
  `NormedSpace.not_hasCorsonProperty_lp_real_infty`,
  `NormedSpace.not_isCountablyTight_dualClosedBall_lp_real_infty`,
  `NormedSpace.exists_open_family_sInter_empty_forall_countable_nonempty_real`: examples on `ℝ`
  and `Fin n → ℝ`, failure on `ℓ^∞(ℝ)` and its dual unit ball, and sharpness of the closed-convex
  hypothesis on `ℝ`.

## References

* H. H. Corson, *The weak topology of a Banach space*, Trans. Amer. Math. Soc. **101** (1961),
  1–15.
* R. Pol, *On a question of H. H. Corson and some related problems*, Fund. Math. **109** (1980),
  143–154.
* Gonzalo Martínez-Cervantes, Alejandro Poveda, *On the property (C) of Corson and other
  sequential properties of Banach Spaces*, arXiv:2303.02122 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal

universe u

namespace NormedSpace

section Basic

/-- A real seminormed space `E` has *Corson's property `(C)`* if every family `ℱ` of closed convex
subsets of `E` with empty intersection admits a countable subfamily `𝒢 ⊆ ℱ` with empty
intersection. -/
def HasCorsonProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ℱ : Set (Set E), (∀ F ∈ ℱ, IsClosed F ∧ Convex ℝ F) → ⋂₀ ℱ = ∅ →
    ∃ 𝒢 ⊆ ℱ, 𝒢.Countable ∧ ⋂₀ 𝒢 = ∅

theorem hasCorsonProperty_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasCorsonProperty E =
      ∀ ℱ : Set (Set E), (∀ F ∈ ℱ, IsClosed F ∧ Convex ℝ F) → ⋂₀ ℱ = ∅ →
        ∃ 𝒢 ⊆ ℱ, 𝒢.Countable ∧ ⋂₀ 𝒢 = ∅ := by
  rfl

theorem hasCorsonProperty_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasCorsonProperty E ↔
      ∀ ℱ : Set (Set E), (∀ F ∈ ℱ, IsClosed F ∧ Convex ℝ F) → ⋂₀ ℱ = ∅ →
        ∃ 𝒢 ⊆ ℱ, 𝒢.Countable ∧ ⋂₀ 𝒢 = ∅ := by
  rfl

/-- Direct elimination rule for `NormedSpace.HasCorsonProperty` on a set family of closed convex
subsets with empty intersection. -/
theorem HasCorsonProperty.exists_countable_subset_sInter_eq_empty
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasCorsonProperty E)
    {ℱ : Set (Set E)} (hℱ : ∀ F ∈ ℱ, IsClosed F ∧ Convex ℝ F) (hemp : ⋂₀ ℱ = ∅) :
    ∃ 𝒢 ⊆ ℱ, 𝒢.Countable ∧ ⋂₀ 𝒢 = ∅ :=
  hE ℱ hℱ hemp

/-- Indexed-family elimination for `NormedSpace.HasCorsonProperty` over an arbitrary index type:
every indexed family of closed convex sets with empty intersection admits a countable index set
whose intersection is empty. -/
theorem HasCorsonProperty.exists_countable_biInter_eq_empty
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasCorsonProperty E)
    {ι : Type*} {F : ι → Set E} (hF : ∀ i, IsClosed (F i) ∧ Convex ℝ (F i))
    (hemp : (⋂ i, F i) = ∅) :
    ∃ s : Set ι, s.Countable ∧ (⋂ i ∈ s, F i) = ∅ := by
  classical
  have hrange : ⋂₀ Set.range F = ∅ := by rwa [sInter_range]
  obtain ⟨𝒢, h𝒢sub, h𝒢count, h𝒢emp⟩ := hE (Set.range F)
    (by rintro _ ⟨i, rfl⟩; exact hF i) hrange
  let idx : 𝒢 → ι := fun G ↦ (h𝒢sub G.property).choose
  have hidx (G : 𝒢) : F (idx G) = G.val := (h𝒢sub G.property).choose_spec
  have : Countable 𝒢 := h𝒢count.to_subtype
  refine ⟨Set.range idx, countable_range idx, ?_⟩
  rw [biInter_range]
  convert h𝒢emp using 1
  ext x
  simp [hidx]

/-- Characterization of `NormedSpace.HasCorsonProperty` via indexed intersections over the same
universe level. -/
theorem hasCorsonProperty_iff_iInter
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasCorsonProperty E ↔
      ∀ (ι : Type u) (F : ι → Set E), (∀ i, IsClosed (F i) ∧ Convex ℝ (F i)) →
        (⋂ i, F i) = ∅ → ∃ s : Set ι, s.Countable ∧ (⋂ i ∈ s, F i) = ∅ := by
  refine ⟨fun hE ι F hF hemp ↦ hE.exists_countable_biInter_eq_empty hF hemp, fun h ℱ hℱ hemp ↦ ?_⟩
  obtain ⟨s, hscount, hsemp⟩ :=
      h ℱ Subtype.val (fun F ↦ hℱ F.val F.property) (by rwa [← sInter_eq_iInter])
  refine ⟨Subtype.val '' s, ?_, hscount.image _, ?_⟩
  · rintro _ ⟨F, -, rfl⟩
    exact F.property
  · rwa [sInter_image]

/-- Corson's property `(C)` is preserved along a real continuous linear equivalence. -/
theorem HasCorsonProperty.of_continuousLinearEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : HasCorsonProperty E) (e : E ≃L[ℝ] F) : HasCorsonProperty F := by
  intro ℱ hℱ hemp
  let ℱ' : Set (Set E) := (Set.preimage e) '' ℱ
  have hℱ' : ∀ A ∈ ℱ', IsClosed A ∧ Convex ℝ A := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨(hℱ B hB).1.preimage e.continuous, (hℱ B hB).2.linear_preimage e.toLinearMap⟩
  have hemp' : ⋂₀ ℱ' = ∅ := by
    rw [sInter_image]
    ext x
    simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    have : e x ∈ ⋂₀ ℱ := mem_sInter.2 fun B hB ↦ hx B hB
    rwa [hemp] at this
  obtain ⟨𝒢', h𝒢'sub, h𝒢'count, h𝒢'emp⟩ := hE ℱ' hℱ' hemp'
  refine ⟨(Set.preimage e.symm) '' 𝒢', ?_, h𝒢'count.image _, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨B, hB, rfl⟩ := h𝒢'sub hA
    convert hB using 1
    ext y
    simp
  · rw [sInter_image]
    ext y
    simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
    intro hy
    have : e.symm y ∈ ⋂₀ 𝒢' := mem_sInter.2 fun A hA ↦ hy A hA
    rwa [h𝒢'emp] at this

/-- Real continuous linear equivalences preserve and reflect Corson's property `(C)`. -/
theorem hasCorsonProperty_iff_of_continuousLinearEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) : HasCorsonProperty E ↔ HasCorsonProperty F :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every closed real linear subspace of a space with Corson's property `(C)` again has Corson's
property `(C)`. -/
theorem HasCorsonProperty.submodule
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasCorsonProperty E) (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) :
    HasCorsonProperty S := by
  intro ℱ hℱ hemp
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · simp at hemp
  let ℱ' : Set (Set E) := (Set.image (Subtype.val : S → E)) '' ℱ
  have hSemb : Topology.IsClosedEmbedding (Subtype.val : S → E) := hS.isClosedEmbedding_subtypeVal
  have hℱ' : ∀ A ∈ ℱ', IsClosed A ∧ Convex ℝ A := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨hSemb.isClosedMap B (hℱ B hB).1, (hℱ B hB).2.linear_image S.subtype⟩
  have hemp' : ⋂₀ ℱ' = ∅ := by
    rw [sInter_image]
    ext x
    simp only [mem_iInter, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨B₀, hB₀⟩ := hℱne
    obtain ⟨hxS, -⟩ := hx B₀ hB₀
    have hxB : (⟨x, hxS⟩ : S) ∈ ⋂₀ ℱ := mem_sInter.2 fun B hB ↦ by
      obtain ⟨_, hmem⟩ := hx B hB
      exact hmem
    rwa [hemp] at hxB
  obtain ⟨𝒢', h𝒢'sub, h𝒢'count, h𝒢'emp⟩ := hE ℱ' hℱ' hemp'
  refine ⟨(Set.preimage (Subtype.val : S → E)) '' 𝒢', ?_, h𝒢'count.image _, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨B, hB, rfl⟩ := h𝒢'sub hA
    rwa [preimage_image_eq B Subtype.val_injective]
  · rw [sInter_image]
    ext x
    simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    have : (x : E) ∈ ⋂₀ 𝒢' := mem_sInter.2 fun A hA ↦ hx A hA
    rwa [h𝒢'emp] at this

end Basic

section WeakLindelofAndSeparable

/-- Every norm-closed convex subset of a real seminormed space is closed in the weak topology
`WeakSpace ℝ E`. -/
theorem isClosed_preimage_toWeakSpace_of_isClosed_convex
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hFc : IsClosed F) (hFconv : Convex ℝ F) :
    IsClosed ((toWeakSpace ℝ E).symm ⁻¹' F) := by
  have heq : (toWeakSpace ℝ E).symm ⁻¹' F = toWeakSpace ℝ E '' F := by
    ext x
    constructor
    · intro hx
      exact ⟨(toWeakSpace ℝ E).symm x, hx, (toWeakSpace ℝ E).apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [heq]
  apply isClosed_of_closure_subset
  rw [← hFconv.toWeakSpace_closure ℝ, hFc.closure_eq]

/-- Every real seminormed space whose weak topology `WeakSpace ℝ E` is Lindelöf has Corson's
property `(C)`. -/
theorem hasCorsonProperty_of_lindelofSpace_weakSpace
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [LindelofSpace (WeakSpace ℝ E)] :
    HasCorsonProperty E := by
  rw [hasCorsonProperty_iff_iInter]
  intro ι F hF hemp
  let W : ι → Set (WeakSpace ℝ E) := fun i ↦ (toWeakSpace ℝ E).symm ⁻¹' F i
  have hWclosed : ∀ i, IsClosed (W i) := fun i ↦
    isClosed_preimage_toWeakSpace_of_isClosed_convex (hF i).1 (hF i).2
  have hWcover : Set.univ ⊆ ⋃ i, (W i)ᶜ := by
    intro x _
    rw [← compl_iInter, mem_compl_iff, mem_iInter]
    intro hx
    have : (toWeakSpace ℝ E).symm x ∈ ⋂ i, F i := mem_iInter.2 hx
    rwa [hemp] at this
  obtain ⟨s, hscount, hscover⟩ := isLindelof_univ.elim_countable_subcover
    (fun i ↦ (W i)ᶜ) (fun i ↦ (hWclosed i).isOpen_compl) hWcover
  refine ⟨s, hscount, ?_⟩
  ext x
  simp only [mem_iInter, mem_empty_iff_false, iff_false]
  intro hx
  have hmem := hscover (mem_univ (toWeakSpace ℝ E x))
  rw [mem_iUnion₂] at hmem
  obtain ⟨i, his, hnot⟩ := hmem
  exact hnot (by simpa [W] using hx i his)

/-- Every separable real seminormed space has Corson's property `(C)`. -/
theorem hasCorsonProperty_of_separableSpace
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    HasCorsonProperty E := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have : LindelofSpace (WeakSpace ℝ E) :=
    LindelofSpace.of_continuous_surjective (toWeakSpaceCLM ℝ E).continuous
      (toWeakSpaceCLM_bijective (𝕜 := ℝ) (E := E)).surjective
  exact hasCorsonProperty_of_lindelofSpace_weakSpace E

end WeakLindelofAndSeparable

section PolCharacterization

/-- Rational approximation of nonnegative real weights on `Fin (m + 1)` summing to `1`. -/
private lemma exists_rat_simplex_approx {m : ℕ} (w : Fin (m + 1) → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin (m + 1) → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∀ i, |(q i : ℝ) - w i| ≤ δ := by
  classical
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let η : ℝ := δ / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos hδ hm1
  have hr_ex : ∀ j : Fin (m + 1), ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) ≤ w j ∧ w j - (r : ℝ) ≤ η := by
    intro j
    rcases eq_or_lt_of_le (hw₀ j) with hzj | hpj
    · exact ⟨0, le_rfl, by simp [← hzj], by simp [← hzj, hη.le]⟩
    · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (max_lt hpj (sub_lt_self (w j) hη))
      refine ⟨r, ?_, hr₂.le, ?_⟩
      · exact_mod_cast (le_max_left 0 (w j - η)).trans hr₁.le
      · linarith [le_max_right 0 (w j - η)]
  choose r hr_nonneg hr_le hr_diff using hr_ex
  let s : Finset (Fin (m + 1)) := Finset.univ.erase 0
  let q : Fin (m + 1) → ℚ := fun i ↦ if i = 0 then 1 - ∑ j ∈ s, r j else r i
  have hq0_eq : (q 0 : ℝ) - w 0 = ∑ j ∈ s, (w j - (r j : ℝ)) := by
    have hw_split : w 0 + ∑ j ∈ s, w j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ 0), hw₁]
    simp only [q, ↓reduceIte, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
    linarith [Finset.sum_sub_distrib (s := s) w (fun j ↦ (r j : ℝ))]
  have hsum_nonneg : 0 ≤ ∑ j ∈ s, (w j - (r j : ℝ)) :=
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hr_le j)
  have hsum_le : ∑ j ∈ s, (w j - (r j : ℝ)) ≤ δ := by
    calc ∑ j ∈ s, (w j - (r j : ℝ))
        ≤ ∑ _j ∈ s, η := Finset.sum_le_sum fun j _ ↦ hr_diff j
      _ = (s.card : ℝ) * η := by simp
      _ ≤ ((m : ℝ) + 1) * η := by
          gcongr
          have hcard : s.card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
            Finset.card_le_card (Finset.erase_subset 0 Finset.univ)
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          exact_mod_cast hcard
      _ = δ := mul_div_cancel₀ δ hm1.ne'
  refine ⟨q, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi
      have : 0 ≤ (q 0 : ℝ) := by linarith [hw₀ 0]
      exact_mod_cast this
    · simp [q, hi, hr_nonneg i]
  · have hsplit : q 0 + ∑ j ∈ s, q j = ∑ i, q i :=
      Finset.add_sum_erase _ _ (Finset.mem_univ 0)
    rw [← hsplit]
    have hqs : ∑ j ∈ s, q j = ∑ j ∈ s, r j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [q, Finset.ne_of_mem_erase hj]
    simp [q, hqs]
  · by_cases hi : i = 0
    · subst hi
      rw [hq0_eq, abs_of_nonneg hsum_nonneg]
      exact hsum_le
    · simp only [q, hi, ↓reduceIte]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hr_le i))]
      exact (hr_diff i).trans (div_le_self hδ.le (by linarith))

/-- Every countable subset `D₁` of `WeakDual ℝ E` bounded in norm by `2` admits a countable subset
`D₂ ⊆ convexHull ℝ D₁` whose weak-star closure contains `convexHull ℝ D₁`. -/
private lemma exists_countable_subset_convexHull_subset_closure
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D₁ : Set (WeakDual ℝ E)} (hD₁count : D₁.Countable) (hD₁ne : D₁.Nonempty)
    (hD₁bound : ∀ g ∈ D₁, ‖WeakDual.toStrongDual g‖ ≤ 2) :
    ∃ D₂ ⊆ convexHull ℝ D₁, D₂.Countable ∧ convexHull ℝ D₁ ⊆ closure D₂ := by
  classical
  obtain ⟨u, rfl⟩ := hD₁count.exists_eq_range hD₁ne
  let Idx := Σ m : ℕ, (Fin (m + 1) → ℕ) ×
    {q : Fin (m + 1) → ℚ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
  let combo : Idx → WeakDual ℝ E := fun p ↦
    ∑ i : Fin (p.1 + 1), (p.2.2.val i : ℝ) • u (p.2.1 i)
  refine ⟨Set.range combo, ?_, countable_range combo, ?_⟩
  · rintro _ ⟨⟨m, idx, q, hq₀, hq₁⟩, rfl⟩
    refine mem_convexHull_of_exists_fintype (fun i ↦ (q i : ℝ)) (fun i ↦ u (idx i))
      (fun i ↦ by exact_mod_cast hq₀ i) (by exact_mod_cast hq₁)
      (fun i ↦ mem_range_self _) rfl
  · intro z hz
    rw [convexHull_eq_union_convexHull_finite_subsets] at hz
    simp only [mem_iUnion] at hz
    obtain ⟨t, htsub, hzt⟩ := hz
    have htne : t.Nonempty := by
      by_contra htemp
      rw [Finset.not_nonempty_iff_eq_empty] at htemp
      subst htemp
      simp at hzt
    let m : ℕ := t.card - 1
    have hm : m + 1 = t.card := Nat.sub_add_cancel (Finset.Nonempty.card_pos htne)
    let eFin : Fin (m + 1) ≃ t := (Finset.equivFinOfCardEq hm.symm).symm
    rw [Finset.mem_convexHull'] at hzt
    obtain ⟨w₀, hw₀_nonneg, hw₀_sum, rfl⟩ := hzt
    let w : Fin (m + 1) → ℝ := fun i ↦ w₀ (eFin i).val
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ hw₀_nonneg (eFin i).val (eFin i).property
    have hw_sum : ∑ i, w i = 1 := by
      calc ∑ i, w i = ∑ x : t, w₀ x.val := Equiv.sum_comp eFin (fun x : t ↦ w₀ x.val)
        _ = ∑ y ∈ t, w₀ y := Finset.sum_coe_sort t w₀
        _ = 1 := hw₀_sum
    have hidx_ex : ∀ i : Fin (m + 1), ∃ k : ℕ, u k = (eFin i).val :=
      fun i ↦ htsub (eFin i).property
    choose idx hidx using hidx_ex
    have hz_eq : ∑ y ∈ t, w₀ y • y = ∑ i : Fin (m + 1), w i • u (idx i) := by
      calc ∑ y ∈ t, w₀ y • y
          = ∑ x : t, w₀ x.val • x.val := (Finset.sum_coe_sort t (fun y ↦ w₀ y • y)).symm
        _ = ∑ i : Fin (m + 1), w₀ (eFin i).val • (eFin i).val :=
            (Equiv.sum_comp eFin (fun x : t ↦ w₀ x.val • x.val)).symm
        _ = ∑ i : Fin (m + 1), w i • u (idx i) := by simp [w, hidx]
    rw [hz_eq]
    let zStrong : StrongDual ℝ E :=
      ∑ i : Fin (m + 1), w i • WeakDual.toStrongDual (u (idx i))
    have hz_toWeak : NormedSpace.Dual.continuousLinearMapToWeakDual zStrong =
        ∑ i : Fin (m + 1), w i • u (idx i) := by
      apply DFunLike.ext
      intro x
      simp [zStrong, NormedSpace.Dual.continuousLinearMapToWeakDual]
    rw [← hz_toWeak]
    suffices hStrong : zStrong ∈ closure (WeakDual.toStrongDual '' Set.range combo) by
      have hmem := image_closure_subset_closure_image
        (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := ℝ) (E := E)).continuous
        (mem_image_of_mem _ hStrong)
      have himg_eq : NormedSpace.Dual.continuousLinearMapToWeakDual ''
          (WeakDual.toStrongDual '' Set.range combo) = Set.range combo := by
        ext f
        constructor
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          exact hg
        · intro hf
          exact ⟨WeakDual.toStrongDual f, ⟨f, hf, rfl⟩, rfl⟩
      rwa [himg_eq] at hmem
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * ((m : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨q, hq₀, hq₁, hq_approx⟩ := exists_rat_simplex_approx w hw_nonneg hw_sum hδ
    let p : Idx := ⟨m, idx, ⟨q, hq₀, hq₁⟩⟩
    refine ⟨WeakDual.toStrongDual (combo p), mem_image_of_mem _ (mem_range_self p), ?_⟩
    rw [dist_eq_norm]
    have hdiff : zStrong - WeakDual.toStrongDual (combo p) =
        ∑ i : Fin (m + 1), (w i - (q i : ℝ)) • WeakDual.toStrongDual (u (idx i)) := by
      simp only [zStrong, combo, p, map_sum, map_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (w i) (q i : ℝ) _).symm
    rw [hdiff]
    have hle : ‖∑ i : Fin (m + 1), (w i - (q i : ℝ)) • WeakDual.toStrongDual (u (idx i))‖ ≤
        ε / 2 := by
      calc ‖∑ i : Fin (m + 1), (w i - (q i : ℝ)) • WeakDual.toStrongDual (u (idx i))‖
          ≤ ∑ i : Fin (m + 1), ‖(w i - (q i : ℝ)) • WeakDual.toStrongDual (u (idx i))‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin (m + 1), |w i - (q i : ℝ)| * ‖WeakDual.toStrongDual (u (idx i))‖ := by
            simp [norm_smul]
        _ ≤ ∑ _i : Fin (m + 1), δ * 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_sub_comm]
            exact mul_le_mul (hq_approx i) (hD₁bound _ (mem_range_self _)) (norm_nonneg _) hδ.le
        _ = ε / 2 := by
            simp only [δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hm1]
            ring
    linarith

/-- Forward implication of Pol's dual-ball theorem (valid in every real seminormed space without
completeness): if `E` has Corson's property `(C)`, then for every convex subset `C` of the dual
closed unit ball and every `f₀` in the weak-star closure of `C`, there exists a countable subset
`D ⊆ C` with `f₀ ∈ closure D`. -/
theorem HasCorsonProperty.exists_countable_subset_closure_dualClosedBall
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasCorsonProperty E)
    {C : Set (WeakDual ℝ E)} (hCb : C ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hC : Convex ℝ C) {f₀ : WeakDual ℝ E} (hf₀ : f₀ ∈ closure C) :
    ∃ D ⊆ C, D.Countable ∧ f₀ ∈ closure D := by
  have hf₀b : f₀ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 :=
    closure_minimal hCb (WeakDual.isClosed_closedBall 0 1) hf₀
  let C' : Set (WeakDual ℝ E) := (f₀ + ·) ⁻¹' C
  have hC'conv : Convex ℝ C' := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    rw [mem_preimage]
    convert hC hg₁ hg₂ ha hb hab using 1
    calc f₀ + (a • g₁ + b • g₂)
        = (a + b) • f₀ + (a • g₁ + b • g₂) := by rw [hab, one_smul]
      _ = a • (f₀ + g₁) + b • (f₀ + g₂) := by module
  have h0_closure : (0 : WeakDual ℝ E) ∈ closure C' := by
    rw [mem_closure_iff]
    intro U hU h0U
    have hU' : IsOpen ((f₀ + ·) '' U) := (Homeomorph.addLeft f₀).isOpenMap U hU
    have hf₀U' : f₀ ∈ (f₀ + ·) '' U := ⟨0, h0U, by simp⟩
    obtain ⟨f, hfU', hfC⟩ := mem_closure_iff.1 hf₀ ((f₀ + ·) '' U) hU' hf₀U'
    obtain ⟨g, hgU, rfl⟩ := hfU'
    exact ⟨g, hgU, hfC⟩
  have hC'norm : ∀ g ∈ C', ‖WeakDual.toStrongDual g‖ ≤ 2 := by
    intro g hg
    have hfg : ‖WeakDual.toStrongDual (f₀ + g)‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using hCb hg
    have hf₀_le : ‖WeakDual.toStrongDual f₀‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using hf₀b
    calc ‖WeakDual.toStrongDual g‖
        = ‖WeakDual.toStrongDual (f₀ + g) - WeakDual.toStrongDual f₀‖ := by
          rw [← map_sub, add_sub_cancel_left]
      _ ≤ ‖WeakDual.toStrongDual (f₀ + g)‖ + ‖WeakDual.toStrongDual f₀‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  let H₀ : C' → Set E := fun g ↦ {x : E | 1 ≤ g.val x}
  have hH₀ : ∀ g : C', IsClosed (H₀ g) ∧ Convex ℝ (H₀ g) := by
    intro g
    refine ⟨isClosed_le continuous_const (WeakDual.toStrongDual g.val).continuous, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [H₀, mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hH₀_emp : (⋂ g : C', H₀ g) = ∅ := by
    ext x
    simp only [H₀, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    let U : Set (WeakDual ℝ E) := {g : WeakDual ℝ E | g x < 1}
    have hUopen : IsOpen U :=
      isOpen_lt (WeakDual.continuous_eval continuous_id x) continuous_const
    have h0U : (0 : WeakDual ℝ E) ∈ U := by
      change (0 : ℝ) < 1
      norm_num
    obtain ⟨g, hgU, hgC'⟩ := mem_closure_iff.1 h0_closure U hUopen h0U
    exact (not_le_of_gt hgU) (hx ⟨g, hgC'⟩)
  obtain ⟨s, hscount, hsemp⟩ := hE.exists_countable_biInter_eq_empty hH₀ hH₀_emp
  let D₁ : Set (WeakDual ℝ E) := Subtype.val '' s
  have hD₁sub : D₁ ⊆ C' := by
    rintro _ ⟨g, -, rfl⟩
    exact g.property
  have hD₁count : D₁.Countable := hscount.image _
  have hD₁ne : D₁.Nonempty := by
    by_contra hD₁emp
    rw [not_nonempty_iff_eq_empty, image_eq_empty] at hD₁emp
    subst hD₁emp
    simp at hsemp
  have hD₁bound : ∀ g ∈ D₁, ‖WeakDual.toStrongDual g‖ ≤ 2 :=
    fun g hg ↦ hC'norm g (hD₁sub hg)
  have h0_conv : (0 : WeakDual ℝ E) ∈ closure (convexHull ℝ D₁) := by
    by_contra h0not
    let K : Set (WeakDual ℝ E) := closure (convexHull ℝ D₁)
    have hKconv : Convex ℝ K := (convex_convexHull ℝ D₁).closure
    obtain ⟨l, u, hl0, hlK⟩ := geometric_hahn_banach_point_closed hKconv isClosed_closure h0not
    have hu_pos : 0 < u := by simpa using hl0
    obtain ⟨x₀, hx₀⟩ := WeakDual.exists_forall_apply_eq_apply l
    let x : E := u⁻¹ • x₀
    have hx_mem : x ∈ ⋂ g ∈ s, H₀ g := by
      rw [mem_iInter₂]
      intro g hgs
      have hgK : g.val ∈ K := subset_closure (subset_convexHull ℝ D₁ ⟨g, hgs, rfl⟩)
      have hlu : u < g.val x₀ := by simpa [hx₀] using hlK g.val hgK
      simp only [H₀, mem_ofPred_eq, x, map_smul, smul_eq_mul]
      rw [← div_eq_inv_mul, one_le_div hu_pos]
      exact hlu.le
    rw [hsemp] at hx_mem
    exact hx_mem
  obtain ⟨D₂, hD₂sub, hD₂count, hconv_sub⟩ :=
    exists_countable_subset_convexHull_subset_closure hD₁count hD₁ne hD₁bound
  have hD₂C' : D₂ ⊆ C' :=
    hD₂sub.trans (convexHull_min hD₁sub hC'conv)
  have h0_D₂ : (0 : WeakDual ℝ E) ∈ closure D₂ :=
    closure_minimal hconv_sub isClosed_closure h0_conv
  refine ⟨(f₀ + ·) '' D₂, ?_, hD₂count.image _, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hD₂C' hg
  · have hmem := image_closure_subset_closure_image (continuous_const_add f₀)
      (mem_image_of_mem (f₀ + ·) h0_D₂)
    simpa using hmem

/-- Continuous linear equivalence between `WeakDual ℝ (E × ℝ)` and `WeakDual ℝ E × ℝ`. -/
private noncomputable def weakDualProdRealEquiv
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    WeakDual ℝ (E × ℝ) ≃L[ℝ] WeakDual ℝ E × ℝ where
  toLinearEquiv :=
    { toFun := fun φ ↦
        (StrongDual.toWeakDual
          ((WeakDual.toStrongDual φ).comp (ContinuousLinearMap.inl ℝ E ℝ)),
          φ (0, 1))
      invFun := fun p ↦
        StrongDual.toWeakDual
          ((WeakDual.toStrongDual p.1).comp (ContinuousLinearMap.fst ℝ E ℝ) +
            p.2 • ContinuousLinearMap.snd ℝ E ℝ)
      map_add' := fun _ _ ↦ Prod.ext (DFunLike.ext _ _ fun _ ↦ rfl) rfl
      map_smul' := fun _ _ ↦ Prod.ext (DFunLike.ext _ _ fun _ ↦ rfl) rfl
      left_inv := fun φ ↦ DFunLike.ext _ _ fun ⟨x, t⟩ ↦ by
        dsimp only
        change φ (x, 0) + φ (0, 1) * t = φ (x, t)
        have hdecomp : ((x, t) : E × ℝ) = (x, 0) + t • ((0 : E), (1 : ℝ)) := by
          ext <;> simp
        conv_rhs => rw [hdecomp, map_add, map_smul, smul_eq_mul]
        ring
      right_inv := fun ⟨f, s⟩ ↦ Prod.ext
        (DFunLike.ext _ _ fun x ↦ by
          dsimp only
          change f x + s * (0 : ℝ) = f x
          simp)
        (by
          dsimp only
          change f 0 + s * (1 : ℝ) = s
          simp) }
  continuous_toFun := by
    refine Continuous.prodMk ?_ (WeakDual.continuous_eval continuous_id ((0 : E), (1 : ℝ)))
    exact WeakDual.continuous_of_continuous_eval fun x ↦
      WeakDual.continuous_eval continuous_id (x, (0 : ℝ))
  continuous_invFun := by
    refine WeakDual.continuous_of_continuous_eval fun ⟨x, t⟩ ↦ ?_
    change Continuous fun p : WeakDual ℝ E × ℝ ↦ p.1 x + p.2 * t
    exact (WeakDual.continuous_eval continuous_fst x).add
      (continuous_snd.mul continuous_const)

/-- Product countable-closure lemma on `WeakDual ℝ E × ℝ` over the unit ball of `WeakDual ℝ E`. -/
private lemma exists_countable_subset_closure_prod_real
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hPol : ∀ K : Set (WeakDual ℝ E),
      K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 →
        Convex ℝ K → ∀ g₀ ∈ closure K, ∃ A ⊆ K, A.Countable ∧ g₀ ∈ closure A)
    {C : Set (WeakDual ℝ E × ℝ)}
    (hCb : ∀ p ∈ C, p.1 ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hC : Convex ℝ C) {f₀ : WeakDual ℝ E} {s₀ : ℝ} (hp₀ : (f₀, s₀) ∈ closure C) :
    ∃ D ⊆ C, D.Countable ∧ (f₀, s₀) ∈ closure D := by
  classical
  let J : ℕ → Set ℝ := fun n ↦
    Set.Ioo (s₀ - 1 / ((n : ℝ) + 1)) (s₀ + 1 / ((n : ℝ) + 1))
  let S : ℕ → Set (WeakDual ℝ E × ℝ) := fun n ↦ C ∩ (Set.univ ×ˢ J n)
  let K : ℕ → Set (WeakDual ℝ E) := fun n ↦ Prod.fst '' S n
  have hKb : ∀ n, K n ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    rintro n _ ⟨p, ⟨hpC, -⟩, rfl⟩
    exact hCb p hpC
  have hKconv : ∀ n, Convex ℝ (K n) := fun n ↦
    (hC.inter (convex_univ.prod (convex_Ioo _ _))).linear_image
      (LinearMap.fst ℝ (WeakDual ℝ E) ℝ)
  have hf₀K : ∀ n, f₀ ∈ closure (K n) := by
    intro n
    rw [mem_closure_iff]
    intro U hU hf₀U
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hs₀J : s₀ ∈ J n := ⟨by linarith, by linarith⟩
    obtain ⟨p, ⟨hpU, hpJ⟩, hpC⟩ := mem_closure_iff.1 hp₀ (U ×ˢ J n)
      (hU.prod isOpen_Ioo) ⟨hf₀U, hs₀J⟩
    exact ⟨p.1, hpU, ⟨p, ⟨hpC, trivial, hpJ⟩, rfl⟩⟩
  choose A hAK hAcount hf₀A using fun n ↦ hPol (K n) (hKb n) (hKconv n) f₀ (hf₀K n)
  have hlift_ex : ∀ (n : ℕ) (a : A n), ∃ p : WeakDual ℝ E × ℝ, p ∈ S n ∧ p.1 = a.val :=
    fun n a ↦ hAK n a.property
  choose lift hliftS hlift1 using hlift_ex
  refine ⟨⋃ n : ℕ, Set.range (lift n), ?_, ?_, ?_⟩
  · refine iUnion_subset fun n ↦ ?_
    rintro _ ⟨a, rfl⟩
    exact (hliftS n a).1
  · refine countable_iUnion fun n ↦ ?_
    have : Countable (A n) := (hAcount n).to_subtype
    exact countable_range (lift n)
  · rw [mem_closure_iff_nhds]
    intro W hW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    obtain ⟨U, hU, V, hV, hUV⟩ := hW
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨g, hgU, hgA⟩ := mem_closure_iff_nhds.1 (hf₀A n) U hU
    let p := lift n ⟨g, hgA⟩
    refine ⟨p, hUV ⟨?_, ?_⟩, mem_iUnion.2 ⟨n, ⟨g, hgA⟩, rfl⟩⟩
    · simpa [p, hlift1] using hgU
    · apply hball
      have hpJ : s₀ - 1 / ((n : ℝ) + 1) < p.2 ∧ p.2 < s₀ + 1 / ((n : ℝ) + 1) :=
        (hliftS n ⟨g, hgA⟩).2.2
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hpJ.1], by linarith [hpJ.2]⟩

/-- Unit-ball countable-closure property on `WeakDual ℝ (E × ℝ)` induced by the same property on
`WeakDual ℝ E`. -/
private lemma exists_countable_subset_closure_prod_unitBall
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hPol : ∀ K : Set (WeakDual ℝ E),
      K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 →
        Convex ℝ K → ∀ g₀ ∈ closure K, ∃ A ⊆ K, A.Countable ∧ g₀ ∈ closure A)
    {C : Set (WeakDual ℝ (E × ℝ))}
    (hCb : C ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hC : Convex ℝ C) {p₀ : WeakDual ℝ (E × ℝ)} (hp₀ : p₀ ∈ closure C) :
    ∃ D ⊆ C, D.Countable ∧ p₀ ∈ closure D := by
  let Φ := weakDualProdRealEquiv E
  let C' : Set (WeakDual ℝ E × ℝ) := Φ '' C
  have hC'b : ∀ q ∈ C', q.1 ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    rintro _ ⟨φ, hφC, rfl⟩
    rw [mem_preimage, mem_closedBall_zero_iff]
    have hφ1 : ‖WeakDual.toStrongDual φ‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using hCb hφC
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have heval : (WeakDual.toStrongDual (Φ φ).1) x = (WeakDual.toStrongDual φ) (x, 0) := rfl
    rw [heval]
    calc ‖(WeakDual.toStrongDual φ) (x, 0)‖
        ≤ ‖WeakDual.toStrongDual φ‖ * ‖(x, (0 : ℝ))‖ :=
          (WeakDual.toStrongDual φ).le_opNorm (x, 0)
      _ ≤ 1 * ‖x‖ :=
          mul_le_mul hφ1 (by simp [Prod.norm_def]) (norm_nonneg _) zero_le_one
  have hC'conv : Convex ℝ C' := hC.linear_image Φ.toLinearMap
  have hp₀' : Φ p₀ ∈ closure C' :=
    image_closure_subset_closure_image Φ.continuous (mem_image_of_mem Φ hp₀)
  obtain ⟨D', hD'sub, hD'count, hp₀D'⟩ :=
    exists_countable_subset_closure_prod_real hPol hC'b hC'conv (f₀ := (Φ p₀).1) (s₀ := (Φ p₀).2)
      hp₀'
  refine ⟨Φ.symm '' D', ?_, hD'count.image _, ?_⟩
  · rintro _ ⟨q, hqD', rfl⟩
    obtain ⟨φ, hφC, rfl⟩ := hD'sub hqD'
    simpa using hφC
  · have hmem := image_closure_subset_closure_image Φ.symm.continuous
      (mem_image_of_mem Φ.symm hp₀D')
    simpa using hmem

/-- By Krein–Šmulian on `E × ℝ`, under Pol's dual-ball condition every convex subset `M` of
`WeakDual ℝ (E × ℝ)` closed under closures of countable subsets is weak-star closed. -/
private lemma isClosed_weakDual_prod_of_countable_closure
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hPol : ∀ K : Set (WeakDual ℝ E),
      K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 →
        Convex ℝ K → ∀ g₀ ∈ closure K, ∃ A ⊆ K, A.Countable ∧ g₀ ∈ closure A)
    {M : Set (WeakDual ℝ (E × ℝ))} (hM : Convex ℝ M)
    (hMc : ∀ D ⊆ M, D.Countable → closure D ⊆ M) :
    IsClosed M := by
  rw [hM.isClosed_iff_forall_isClosed_inter_closedBall]
  intro r
  let S : Set (WeakDual ℝ (E × ℝ)) := M ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r
  have hSconv : Convex ℝ S :=
    hM.inter ((convex_closedBall (0 : StrongDual ℝ (E × ℝ)) r).linear_preimage
      WeakDual.toStrongDual.toLinearMap)
  refine isClosed_of_closure_subset fun p₀ hp₀ ↦ ⟨?_,
    closure_minimal inter_subset_right (WeakDual.isClosed_closedBall 0 r) hp₀⟩
  rcases le_or_gt r 1 with hr | hr
  · have hSb : S ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 :=
      inter_subset_right.trans (preimage_mono (Metric.closedBall_subset_closedBall hr))
    obtain ⟨D, hDS, hDcount, hp₀D⟩ :=
      exists_countable_subset_closure_prod_unitBall hPol hSb hSconv hp₀
    exact hMc D (hDS.trans inter_subset_left) hDcount hp₀D
  · have hr_pos : 0 < r := zero_lt_one.trans hr
    let S₁ : Set (WeakDual ℝ (E × ℝ)) := (r⁻¹ • ·) '' S
    have hS₁b : S₁ ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
      rintro _ ⟨φ, ⟨-, hφr⟩, rfl⟩
      rw [mem_preimage, mem_closedBall_zero_iff] at hφr ⊢
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
        inv_mul_le_iff₀ hr_pos, mul_one]
      exact hφr
    have hS₁conv : Convex ℝ S₁ := hSconv.smul r⁻¹
    have hp₀₁ : r⁻¹ • p₀ ∈ closure S₁ :=
      image_closure_subset_closure_image (continuous_const_smul r⁻¹) (mem_image_of_mem _ hp₀)
    obtain ⟨D₁, hD₁S₁, hD₁count, hp₀D₁⟩ :=
      exists_countable_subset_closure_prod_unitBall hPol hS₁b hS₁conv hp₀₁
    let D : Set (WeakDual ℝ (E × ℝ)) := (r • ·) '' D₁
    have hDM : D ⊆ M := by
      rintro _ ⟨_, hqD₁, rfl⟩
      obtain ⟨φ, ⟨hφM, -⟩, rfl⟩ := hD₁S₁ hqD₁
      dsimp only
      rwa [smul_inv_smul₀ hr_pos.ne']
    have hp₀D : p₀ ∈ closure D := by
      have hmem := image_closure_subset_closure_image (continuous_const_smul r)
        (mem_image_of_mem (r • ·) hp₀D₁)
      simpa [D, smul_inv_smul₀ hr_pos.ne'] using hmem
    exact hMc D hDM (hD₁count.image _) hp₀D

/-- **Pol's Characterization Theorem** (R. Pol, 1980): a complete real seminormed space `E` has
Corson's property `(C)` if and only if for every convex subset `C` of the closed unit ball of
`WeakDual ℝ E` and every functional `f₀` in the weak-star closure of `C`, there exists a countable
subset `D ⊆ C` such that `f₀` lies in the weak-star closure of `D`. -/
theorem hasCorsonProperty_iff_dualClosedBall_countable_closure
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HasCorsonProperty E ↔
      ∀ C : Set (WeakDual ℝ E),
        C ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 →
          Convex ℝ C → ∀ f₀ ∈ closure C, ∃ D ⊆ C, D.Countable ∧ f₀ ∈ closure D := by
  refine ⟨fun hE C hCb hC f₀ hf₀ ↦
    hE.exists_countable_subset_closure_dualClosedBall hCb hC hf₀, fun hPol ℱ hℱ hemp ↦ ?_⟩
  classical
  by_contra hno
  push Not at hno
  let SubF := {𝒢 : Set (Set E) // 𝒢 ⊆ ℱ ∧ 𝒢.Countable}
  let M_of : SubF → Set (WeakDual ℝ (E × ℝ)) :=
    fun 𝒢 ↦ {φ : WeakDual ℝ (E × ℝ) | ∀ x ∈ ⋂₀ 𝒢.val, φ (x, 1) ≤ 0}
  let M : Set (WeakDual ℝ (E × ℝ)) := ⋃ 𝒢 : SubF, M_of 𝒢
  have hM_mono : ∀ {𝒢₁ 𝒢₂ : SubF}, 𝒢₁.val ⊆ 𝒢₂.val → M_of 𝒢₁ ⊆ M_of 𝒢₂ :=
    fun hsub φ hφ x hx ↦ hφ x (sInter_subset_sInter hsub hx)
  have hM_closed_slice : ∀ 𝒢 : SubF, IsClosed (M_of 𝒢) := by
    intro 𝒢
    have heq : M_of 𝒢 = ⋂ x ∈ ⋂₀ 𝒢.val, {φ : WeakDual ℝ (E × ℝ) | φ (x, 1) ≤ 0} := by
      ext φ
      simp [M_of]
    rw [heq]
    exact isClosed_biInter fun x _ ↦
      isClosed_le (WeakDual.continuous_eval continuous_id (x, (1 : ℝ))) continuous_const
  have hM_conv : Convex ℝ M := by
    intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb _
    rw [mem_iUnion] at hφ₁ hφ₂ ⊢
    obtain ⟨𝒢₁, hφ₁⟩ := hφ₁
    obtain ⟨𝒢₂, hφ₂⟩ := hφ₂
    let 𝒢₁₂ : SubF :=
        ⟨𝒢₁.val ∪ 𝒢₂.val, union_subset 𝒢₁.property.1 𝒢₂.property.1, 𝒢₁.property.2.union
            𝒢₂.property.2⟩
    refine ⟨𝒢₁₂, fun x hx ↦ ?_⟩
    have h₁ : φ₁ (x, 1) ≤ 0 := hM_mono subset_union_left hφ₁ x hx
    have h₂ : φ₂ (x, 1) ≤ 0 := hM_mono subset_union_right hφ₂ x hx
    change a * φ₁ (x, 1) + b * φ₂ (x, 1) ≤ 0
    nlinarith
  have hM_count : ∀ D ⊆ M, D.Countable → closure D ⊆ M := by
    intro D hDM hDcount
    have hex : ∀ d : D, ∃ 𝒢 : SubF, d.val ∈ M_of 𝒢 := fun d ↦ mem_iUnion.1 (hDM d.property)
    choose gF hgF using hex
    have : Countable D := hDcount.to_subtype
    let 𝒢star : SubF :=
      ⟨⋃ d : D, (gF d).val, iUnion_subset fun d ↦ (gF d).property.1,
        countable_iUnion fun d ↦ (gF d).property.2⟩
    have hD_sub : D ⊆ M_of 𝒢star := by
      intro φ hφ
      exact hM_mono (subset_iUnion (fun d : D ↦ (gF d).val) ⟨φ, hφ⟩) (hgF ⟨φ, hφ⟩)
    exact (closure_minimal hD_sub (hM_closed_slice 𝒢star)).trans (subset_iUnion M_of 𝒢star)
  have hM_closed : IsClosed M :=
    isClosed_weakDual_prod_of_countable_closure hPol hM_conv hM_count
  let φ₀ : WeakDual ℝ (E × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ E ℝ)
  have hφ₀_notMem : φ₀ ∉ M := by
    rw [mem_iUnion]
    rintro ⟨𝒢, h𝒢⟩
    obtain ⟨x, hx⟩ := hno 𝒢.val 𝒢.property.1 𝒢.property.2
    have hle : φ₀ (x, 1) ≤ 0 := h𝒢 x hx
    have heq : φ₀ (x, 1) = 1 := rfl
    linarith
  obtain ⟨l, u, hlM, hlφ₀⟩ := geometric_hahn_banach_closed_point hM_conv hM_closed hφ₀_notMem
  obtain ⟨⟨x₁, t₁⟩, hxt⟩ := WeakDual.exists_forall_apply_eq_apply l
  have h0M : (0 : WeakDual ℝ (E × ℝ)) ∈ M :=
    mem_iUnion.2 ⟨⟨∅, empty_subset _, countable_empty⟩, fun _ _ ↦ le_rfl⟩
  have hu_pos : 0 < u := by
    have hlt := hlM 0 h0M
    rw [hxt 0] at hlt
    exact hlt
  have ht₁_gt : u < t₁ := by
    have : φ₀ (x₁, t₁) = t₁ := rfl
    linarith [hxt φ₀]
  have ht₁_pos : 0 < t₁ := hu_pos.trans ht₁_gt
  have hM_nonpos : ∀ φ ∈ M, φ (x₁, t₁) ≤ 0 := by
    intro φ hφ
    by_contra hpos
    rw [not_le] at hpos
    let c : ℝ := (u + 1) / φ (x₁, t₁)
    have hc_pos : 0 < c := by positivity
    have hcφ_mem : c • φ ∈ M := by
      rw [mem_iUnion] at hφ ⊢
      obtain ⟨𝒢, h𝒢⟩ := hφ
      refine ⟨𝒢, fun x hx ↦ ?_⟩
      change c * φ (x, 1) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (h𝒢 x hx)
    have hlt : (c • φ) (x₁, t₁) < u := by simpa [hxt] using hlM (c • φ) hcφ_mem
    have heval : (c • φ) (x₁, t₁) = u + 1 := by
      change c * φ (x₁, t₁) = u + 1
      exact div_mul_cancel₀ (u + 1) hpos.ne'
    linarith
  let y₀ : E := t₁⁻¹ • x₁
  have hy₀_eval : ∀ φ ∈ M, φ (y₀, 1) ≤ 0 := by
    intro φ hφ
    have hdecomp : ((y₀, (1 : ℝ)) : E × ℝ) = t₁⁻¹ • (x₁, t₁) := by
      ext
      · rfl
      · simp [ht₁_pos.ne']
    rw [hdecomp, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht₁_pos.le) (hM_nonpos φ hφ)
  have hy₀_mem : y₀ ∈ ⋂₀ ℱ := by
    rw [mem_sInter]
    intro F hF
    by_contra hy₀F
    obtain ⟨f, v, hfF, hvy₀⟩ :=
      geometric_hahn_banach_closed_point (hℱ F hF).2 (hℱ F hF).1 hy₀F
    let ψ : WeakDual ℝ (E × ℝ) :=
      StrongDual.toWeakDual
        (f.comp (ContinuousLinearMap.fst ℝ E ℝ) - v • ContinuousLinearMap.snd ℝ E ℝ)
    let 𝒢F : SubF := ⟨{F}, singleton_subset_iff.2 hF, countable_singleton F⟩
    have hψM : ψ ∈ M := by
      refine mem_iUnion.2 ⟨𝒢F, fun x hx ↦ ?_⟩
      rw [sInter_singleton] at hx
      change f x - v * 1 ≤ 0
      linarith [hfF x hx]
    have hψ_le : ψ (y₀, 1) ≤ 0 := hy₀_eval ψ hψM
    change f y₀ - v * 1 ≤ 0 at hψ_le
    linarith
  rw [hemp] at hy₀_mem
  exact hy₀_mem

/-- Every complete real seminormed space whose dual closed unit ball is weak-star countably tight
has Corson's property `(C)`. -/
theorem hasCorsonProperty_of_isCountablyTight_dualClosedBall
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hB : TopologicalSpace.IsCountablyTight
      ↥(WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1)) :
    HasCorsonProperty E := by
  rw [hasCorsonProperty_iff_dualClosedBall_countable_closure]
  intro C hCb _ f₀ hf₀
  let B : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hf₀B : f₀ ∈ B := closure_minimal hCb (WeakDual.isClosed_closedBall 0 1) hf₀
  let CB : Set ↥B := (Subtype.val : ↥B → WeakDual ℝ E) ⁻¹' C
  have himg : (Subtype.val : ↥B → WeakDual ℝ E) '' CB = C :=
    Subtype.coe_image_of_subset hCb
  have hf₀_sub : (⟨f₀, hf₀B⟩ : ↥B) ∈ closure CB := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
    exact hf₀
  obtain ⟨DB, hDBsub, hDBcount, hf₀DB⟩ := hB.exists_countable_subset_closure hf₀_sub
  refine ⟨Subtype.val '' DB, ?_, hDBcount.image _, ?_⟩
  · exact (image_mono hDBsub).trans himg.subset
  · have hmem := image_closure_subset_closure_image continuous_subtypeVal
      (mem_image_of_mem Subtype.val hf₀DB)
    simpa using hmem

end PolCharacterization

section WitnessesAndSharpness

/-- The real line `ℝ` has Corson's property `(C)`. -/
theorem hasCorsonProperty_real : HasCorsonProperty ℝ :=
  hasCorsonProperty_of_separableSpace ℝ

/-- Every finite-dimensional coordinate space `Fin n → ℝ` has Corson's property `(C)`. -/
theorem hasCorsonProperty_pi_fin (n : ℕ) : HasCorsonProperty (Fin n → ℝ) :=
  hasCorsonProperty_of_separableSpace (Fin n → ℝ)

/-- The non-separable Banach space `ℓ^∞(ℝ)` (`lp (fun _ : ℝ ↦ ℝ) ⊤`) does *not* have Corson's
property `(C)`. -/
theorem not_hasCorsonProperty_lp_real_infty :
    ¬ HasCorsonProperty (lp (fun _ : ℝ ↦ ℝ) ⊤) := by
  classical
  intro hC
  let E := lp (fun _ : ℝ ↦ ℝ) ⊤
  let V : Set E := {x : E | (Function.support (x : ℝ → ℝ)).Countable}
  let A : ℝ → Set E := fun t ↦ {x : E | 1 ≤ (x : ℝ → ℝ) t}
  have hV_closed : IsClosed V := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    have hx_uncount : ¬ (Function.support (x : ℝ → ℝ)).Countable := hx
    have hsup_eq : Function.support (x : ℝ → ℝ) =
        ⋃ n : ℕ, {t : ℝ | 1 / ((n : ℝ) + 1) ≤ |(x : ℝ → ℝ) t|} := by
      ext t
      simp only [Function.mem_support, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 ht)
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact abs_pos.1 (hpos.trans_le hn)
    have hex_n : ∃ n : ℕ, ¬ {t : ℝ | 1 / ((n : ℝ) + 1) ≤ |(x : ℝ → ℝ) t|}.Countable := by
      by_contra hall
      push Not at hall
      exact hx_uncount (hsup_eq ▸ countable_iUnion hall)
    obtain ⟨n, hn_uncount⟩ := hex_n
    let r : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    have h2r : 1 / ((n : ℝ) + 1) = 2 * r := by
      dsimp [r]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]
    refine ⟨r, hr_pos, fun y hy hyV ↦ hn_uncount ?_⟩
    refine hyV.mono fun t ht ↦ ?_
    rw [mem_ofPred_eq] at ht
    rw [Function.mem_support]
    have hdist : |(y : ℝ → ℝ) t - (x : ℝ → ℝ) t| ≤ ‖y - x‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (y - x) t
    have hlt : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
    intro hyt
    rw [hyt, zero_sub, abs_neg] at hdist
    linarith
  have hV_conv : Convex ℝ V := by
    intro x hx y hy a b _ _ _
    refine (hx.union hy).mono fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [mem_union, Function.mem_support, Function.mem_support, not_or, not_not, not_not] at hnot
    apply ht
    change a * (x : ℝ → ℝ) t + b * (y : ℝ → ℝ) t = 0
    simp [hnot.1, hnot.2]
  have hA_closed : ∀ t : ℝ, IsClosed (A t) := by
    intro t
    have hcont : Continuous (fun x : E ↦ (x : ℝ → ℝ) t) := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      rw [Real.dist_eq]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (y - x) t).trans_lt
        (by simpa [dist_eq_norm] using hy)
    exact isClosed_le continuous_const hcont
  have hA_conv : ∀ t : ℝ, Convex ℝ (A t) := by
    intro t x hx y hy a b ha hb hab
    simp only [A, mem_ofPred_eq] at hx hy ⊢
    change 1 ≤ a * (x : ℝ → ℝ) t + b * (y : ℝ → ℝ) t
    nlinarith
  let ℱ : Set (Set E) := insert V (Set.range A)
  have hℱ : ∀ F ∈ ℱ, IsClosed F ∧ Convex ℝ F := by
    rintro F (rfl | ⟨t, rfl⟩)
    · exact ⟨hV_closed, hV_conv⟩
    · exact ⟨hA_closed t, hA_conv t⟩
  have hemp : ⋂₀ ℱ = ∅ := by
    ext x
    simp only [ℱ, sInter_insert, sInter_range, mem_inter_iff, mem_iInter, mem_empty_iff_false,
      iff_false, not_and]
    intro hxV hxA
    have huniv : Function.support (x : ℝ → ℝ) = Set.univ := by
      ext t
      simp only [Function.mem_support, mem_univ, iff_true]
      have hxt : 1 ≤ (x : ℝ → ℝ) t := hxA t
      linarith
    exact Cardinal.not_countable_real (huniv ▸ hxV)
  obtain ⟨𝒢, h𝒢sub, h𝒢count, h𝒢emp⟩ := hC ℱ hℱ hemp
  have hA_inj : Function.Injective A := by
    intro t₁ t₂ hEq
    by_contra hne
    let e₁ : E := lp.single ⊤ t₁ (1 : ℝ)
    have he₁ : e₁ ∈ A t₁ := by
      change (1 : ℝ) ≤ (lp.single ⊤ t₁ (1 : ℝ) : ℝ → ℝ) t₁
      simp
    rw [hEq] at he₁
    have he₁' : (1 : ℝ) ≤ (lp.single ⊤ t₁ (1 : ℝ) : ℝ → ℝ) t₂ := he₁
    rw [lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hne)] at he₁'
    linarith
  let T : Set ℝ := A ⁻¹' 𝒢
  have hTcount : T.Countable := h𝒢count.preimage hA_inj
  have hmem_lp : Memℓp (fun t : ℝ ↦ if t ∈ T then (1 : ℝ) else 0) ⊤ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs <;> norm_num
  let x₀ : E := ⟨fun t : ℝ ↦ if t ∈ T then (1 : ℝ) else 0, hmem_lp⟩
  have hx₀ : x₀ ∈ ⋂₀ 𝒢 := by
    rw [mem_sInter]
    intro F hF𝒢
    rcases h𝒢sub hF𝒢 with rfl | ⟨t, rfl⟩
    · refine hTcount.mono fun s hs ↦ ?_
      rw [Function.mem_support] at hs
      by_contra hsT
      apply hs
      change (if s ∈ T then (1 : ℝ) else 0) = 0
      simp [hsT]
    · have htT : t ∈ T := hF𝒢
      change 1 ≤ (if t ∈ T then (1 : ℝ) else 0)
      simp [htT]
  rw [h𝒢emp] at hx₀
  exact hx₀

/-- The closed unit ball of `WeakDual ℝ (ℓ^∞(ℝ))` is *not* weak-star countably tight. -/
theorem not_isCountablyTight_dualClosedBall_lp_real_infty :
    ¬ TopologicalSpace.IsCountablyTight
      ↥(WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℝ ↦ ℝ) ⊤)) 1) :=
  fun hB ↦ not_hasCorsonProperty_lp_real_infty
    (hasCorsonProperty_of_isCountablyTight_dualClosedBall _ hB)

/-- Sharpness of the closed-convexity hypotheses on `ℝ`: the family `{ {x}ᶜ | x : ℝ }` of open
subsets of `ℝ` has empty intersection, yet every countable subfamily has nonempty intersection. -/
theorem exists_open_family_sInter_empty_forall_countable_nonempty_real :
    ∃ ℱ : Set (Set ℝ), (∀ F ∈ ℱ, IsOpen F) ∧ ⋂₀ ℱ = ∅ ∧
      ∀ 𝒢 ⊆ ℱ, 𝒢.Countable → (⋂₀ 𝒢).Nonempty := by
  let C : ℝ → Set ℝ := fun x ↦ ({x} : Set ℝ)ᶜ
  refine ⟨Set.range C, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact isClosed_singleton.isOpen_compl
  · rw [sInter_range]
    ext y
    simp [C]
  · intro 𝒢 h𝒢sub h𝒢count
    have hC_inj : Function.Injective C := fun x₁ x₂ h ↦ by
      have := compl_inj_iff.1 h
      exact singleton_eq_singleton_iff.1 this
    let T : Set ℝ := C ⁻¹' 𝒢
    have hTcount : T.Countable := h𝒢count.preimage hC_inj
    have hne : (Tᶜ : Set ℝ).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
      exact Cardinal.not_countable_real (hemp ▸ hTcount)
    obtain ⟨y, hy⟩ := hne
    refine ⟨y, mem_sInter.2 fun F hF ↦ ?_⟩
    obtain ⟨x, rfl⟩ := h𝒢sub hF
    have hxT : x ∈ T := hF
    have hyx : y ≠ x := fun hEq ↦ hy (hEq ▸ hxT)
    exact hyx

end WitnessesAndSharpness

end NormedSpace
