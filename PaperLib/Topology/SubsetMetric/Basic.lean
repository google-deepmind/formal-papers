module

public import PaperLib.Topology.SubsetMetric.Defs

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Matching Reduction, Monotonicity, and Metric Axioms for the Subset Distance

This module proves the core structural lemmas and metric axioms for `Metric.subsetDist`:
- existence of an optimal injection fixing `A ∩ B` pointwise
  (`Metric.exists_inj_subsetDist_eq_fixing`),
- symmetric-difference reduction `d_S(A, B) = d_S(A \ B, B \ A)` (`Metric.subsetDist_sdiff`),
- single-point insertion monotonicity and subset monotonicity (`Metric.subsetDist_le_insert`,
  `Metric.subsetDist_mono_right`),
- the triangle inequality on `Finset X` (`Metric.subsetDist_triangle`),
- uniform positivity on nontrivial metric spaces (`Metric.exists_pos_le_of_nontrivial`) and exact
  zero-distance separation characterizations (`Metric.subsetDist_eq_zero_iff`,
  `Metric.subsetDist_eq_zero_iff_of_nontrivial`, `Metric.subsetDist_eq_zero_iff_of_nonempty`,
  `Metric.subsetDist_eq_zero_iff_forall_pos`).

## Main declarations

- `Metric.exists_inj_subsetDist_eq_fixing`: optimal injection fixing common elements.
- `Metric.subsetDist_sdiff`: reduction to disjoint differences `A \ B` and `B \ A`.
- `Metric.subsetDist_le_insert`, `Metric.subsetDist_mono_right`: insertion and subset monotonicity.
- `Metric.subsetDist_triangle`: triangle inequality for `Metric.subsetDist`.
- `Metric.div_two_le_of_isSubsetWeight`, `Metric.exists_pos_le_of_nontrivial`: positive lower bound
  `M(x) / 2 ≤ M(y)` on nontrivial spaces.
- `Metric.subsetDist_eq_zero_iff`, `Metric.subsetDist_eq_zero_iff_of_nontrivial`,
  `Metric.subsetDist_eq_zero_iff_of_nonempty`, `Metric.subsetDist_eq_zero_iff_forall_pos`:
  point-separation criteria for `Metric.subsetDist`.

## References

* Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, *On a Subset Metric*,
  arXiv:2302.13433 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

/-! ### Optimal Injection Fixing Common Elements -/

section FixingAndReduction

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def fixedInCommonCount {A B : Finset X} (χ : A ↪ B) : ℕ := by
  classical exact (Finset.univ.filter fun x : A ↦ x.val ∈ B ∧ (χ x).val = x.val).card

private noncomputable def replaceUnhitEmb {A B : Finset X} (χ : A ↪ B) (x₀ : A) (hx₀B : x₀.val ∈ B)
    (hnot : (⟨x₀.val, hx₀B⟩ : B) ∉ Set.range χ) : A ↪ B := by
  classical
  exact ⟨fun x ↦ if x = x₀ then ⟨x₀.val, hx₀B⟩ else χ x, fun x₁ x₂ h ↦ by
    by_cases h1 : x₁ = x₀ <;> by_cases h2 : x₂ = x₀
    · exact h1.trans h2.symm
    · simp only [h1, ↓reduceIte, h2] at h
      exact False.elim (hnot ⟨x₂, h.symm⟩)
    · simp only [h1, ↓reduceIte, h2] at h
      exact False.elim (hnot ⟨x₁, h⟩)
    · simp only [h1, ↓reduceIte, h2] at h
      exact χ.injective h⟩

private lemma injSubsetDist_replaceUnhitEmb_le {M : X → ℝ} (hM : IsSubsetWeight M)
    {A B : Finset X} (χ : A ↪ B) (x₀ : A) (hx₀B : x₀.val ∈ B)
    (hnot : (⟨x₀.val, hx₀B⟩ : B) ∉ Set.range χ) :
    let ν := replaceUnhitEmb χ x₀ hx₀B hnot
    injSubsetDist M ν ≤ injSubsetDist M χ ∧
      (∀ x : A, (x.val ∈ B ∧ (χ x).val = x.val) → x.val ∈ B ∧ (ν x).val = x.val) ∧
      (ν x₀).val = x₀.val := by
  classical
  intro ν
  let y₀ : B := ⟨x₀.val, hx₀B⟩
  have hy₀_ne : χ x₀ ≠ y₀ := fun h ↦ hnot ⟨x₀, h⟩
  have hν_eq : ∀ x : A, ν x = if x = x₀ then y₀ else χ x := fun _ ↦ rfl
  have hsum1 : (∑ x : A, dist x.val (ν x).val) + dist x₀.val (χ x₀).val =
      ∑ x : A, dist x.val (χ x).val := by
    have hν0 : dist x₀.val (ν x₀).val = 0 := by simp [hν_eq, y₀]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hν0, zero_add]
    rw [← Finset.add_sum_erase _ (fun x : A ↦ dist x.val (χ x).val) (Finset.mem_univ x₀), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    simp [hν_eq, hxne]
  have hrange_ν : ∀ y : B, (y ∈ Set.range ν) ↔
      (y = y₀) ∨ (y ∈ Set.range χ ∧ y ≠ χ x₀) := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x = x₀
      · subst hx; exact Or.inl (by simp [hν_eq])
      · refine Or.inr ⟨⟨x, by simp [hν_eq, hx]⟩, fun h ↦ by simp [hν_eq, hx] at h⟩
    · rintro (rfl | ⟨⟨x, rfl⟩, hxne⟩)
      · exact ⟨x₀, by simp [hν_eq]⟩
      · have hx : x ≠ x₀ := fun h ↦ hxne (congrArg χ h)
        exact ⟨x, by simp [hν_eq, hx]⟩
  have hsum2 : (∑ y : B, if y ∈ Set.range ν then (0 : ℝ) else M y.val) + M x₀.val =
      (∑ y : B, if y ∈ Set.range χ then (0 : ℝ) else M y.val) + M (χ x₀).val := by
    have hsplit : ∀ (f : A ↪ B) (b₁ b₂ : B) (_ : b₁ ≠ b₂) (F : B → ℝ),
        (∑ y : B, F y) = F b₁ + F b₂ + ∑ y ∈ (Finset.univ.erase b₁).erase b₂, F y := by
      intro _ b₁ b₂ hne F
      rw [← Finset.add_sum_erase _ F (Finset.mem_univ b₁),
        ← Finset.add_sum_erase _ F (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩)]
      ring
    rw [hsplit ν y₀ (χ x₀) hy₀_ne.symm, hsplit χ y₀ (χ x₀) hy₀_ne.symm]
    have hνy₀ : (if y₀ ∈ Set.range ν then (0 : ℝ) else M y₀.val) = 0 := by
      simp [(hrange_ν y₀).mpr (Or.inl rfl)]
    have hνc : (if χ x₀ ∈ Set.range ν then (0 : ℝ) else M (χ x₀).val) = M (χ x₀).val := by
      have hnot_c : χ x₀ ∉ Set.range ν := by
        rw [hrange_ν]
        rintro (h | ⟨_, h⟩)
        · exact hy₀_ne h
        · exact h rfl
      simp [hnot_c]
    have hχy₀ : (if y₀ ∈ Set.range χ then (0 : ℝ) else M y₀.val) = M x₀.val := by
      simp [hnot, y₀]
    have hχc : (if χ x₀ ∈ Set.range χ then (0 : ℝ) else M (χ x₀).val) = 0 := by
      simp
    have hrest : (∑ y ∈ (Finset.univ.erase y₀).erase (χ x₀),
          if y ∈ Set.range ν then (0 : ℝ) else M y.val) =
        ∑ y ∈ (Finset.univ.erase y₀).erase (χ x₀),
          if y ∈ Set.range χ then (0 : ℝ) else M y.val := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyc : y ≠ χ x₀ := (Finset.mem_erase.mp hy).1
      have hy0 : y ≠ y₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have heq : y ∈ Set.range ν ↔ y ∈ Set.range χ := by
        rw [hrange_ν]
        exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hy0) And.left, fun h ↦ Or.inr ⟨h, hyc⟩⟩
      simp [heq]
    rw [hνy₀, hνc, hχy₀, hχc, hrest]
    ring
  refine ⟨?_, fun x ⟨hxB, hxfix⟩ ↦ ?_, by simp [hν_eq, y₀]⟩
  · have hM_bound : M (χ x₀).val ≤ dist x₀.val (χ x₀).val + M x₀.val := by
      rw [dist_comm]
      exact hM.le_dist_add (χ x₀).val x₀.val
    rw [injSubsetDist_def, injSubsetDist_def]
    linarith
  · have hxne : x ≠ x₀ := fun h ↦ by
      subst h
      exact hy₀_ne (Subtype.ext hxfix)
    exact ⟨hxB, by simpa [hν_eq, hxne] using hxfix⟩

private lemma injSubsetDist_swapHit_le {M : X → ℝ} {A B : Finset X} [DecidableEq ↥A] (χ : A ↪ B)
    (x₀ z : A) (hx₀B : x₀.val ∈ B) (hz : χ z = ⟨x₀.val, hx₀B⟩) :
    injSubsetDist M ((Equiv.swap x₀ z).toEmbedding.trans χ) ≤ injSubsetDist M χ ∧
      (∀ x : A, (x.val ∈ B ∧ (χ x).val = x.val) →
        x.val ∈ B ∧ (((Equiv.swap x₀ z).toEmbedding.trans χ) x).val = x.val) ∧
      (((Equiv.swap x₀ z).toEmbedding.trans χ) x₀).val = x₀.val := by
  classical
  let μ : A ↪ B := (Equiv.swap x₀ z).toEmbedding.trans χ
  have hμ_app : ∀ x : A, μ x = χ (Equiv.swap x₀ z x) := fun _ ↦ rfl
  have hrange : Set.range μ = Set.range χ := by
    ext y
    simp only [Set.mem_range, hμ_app]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨Equiv.swap x₀ z x, hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨Equiv.swap x₀ z x, by simpa using hx⟩⟩
  have hsum2 : (∑ y : B, if y ∈ Set.range μ then (0 : ℝ) else M y.val) =
      ∑ y : B, if y ∈ Set.range χ then (0 : ℝ) else M y.val := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [hrange]
  have hsum1 : (∑ x : A, dist x.val (μ x).val) ≤ ∑ x : A, dist x.val (χ x).val := by
    by_cases hxz : x₀ = z
    · subst hxz
      simp [hμ_app]
    · have hpair : ∀ (F : A → ℝ),
          (∑ x : A, F x) = F x₀ + F z + ∑ x ∈ (Finset.univ.erase x₀).erase z, F x := by
        intro F
        rw [← Finset.add_sum_erase _ F (Finset.mem_univ x₀),
          ← Finset.add_sum_erase _ F (Finset.mem_erase.mpr ⟨Ne.symm hxz, Finset.mem_univ z⟩)]
        ring
      rw [hpair (fun x ↦ dist x.val (μ x).val), hpair (fun x ↦ dist x.val (χ x).val)]
      have hμ0 : dist x₀.val (μ x₀).val = 0 := by
        rw [hμ_app, Equiv.swap_apply_left, hz]
        exact dist_self _
      have hμz : dist z.val (μ z).val = dist z.val (χ x₀).val := by
        rw [hμ_app, Equiv.swap_apply_right]
      have hχz : dist z.val (χ z).val = dist z.val x₀.val := by rw [hz]
      have htri : dist z.val (χ x₀).val ≤ dist x₀.val (χ x₀).val + dist z.val x₀.val :=
        (dist_triangle z.val x₀.val (χ x₀).val).trans_eq (add_comm _ _)
      have hrest : (∑ x ∈ (Finset.univ.erase x₀).erase z, dist x.val (μ x).val) =
          ∑ x ∈ (Finset.univ.erase x₀).erase z, dist x.val (χ x).val := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h1 : x ≠ z := (Finset.mem_erase.mp hx).1
        have h2 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hμ_app, Equiv.swap_apply_of_ne_of_ne h2 h1]
      linarith
  refine ⟨?_, fun x ⟨hxB, hxfix⟩ ↦ ⟨hxB, ?_⟩, ?_⟩
  · change injSubsetDist M μ ≤ injSubsetDist M χ
    rw [injSubsetDist_def, injSubsetDist_def]
    linarith
  · by_cases hx0 : x = x₀
    · subst hx0; change (μ x).val = x.val; rw [hμ_app, Equiv.swap_apply_left, hz]
    · by_cases hxz : x = z
      · subst hxz
        have hcx : (χ x).val = x₀.val := congrArg Subtype.val hz
        exact False.elim (hx0 (Subtype.ext (hxfix.symm.trans hcx)))
      · change (μ x).val = x.val; rw [hμ_app, Equiv.swap_apply_of_ne_of_ne hx0 hxz, hxfix]
  · change (μ x₀).val = x₀.val; rw [hμ_app, Equiv.swap_apply_left, hz]

/-- For any `A, B : Finset X` with `A.card ≤ B.card` and an admissible weight `M`, there exists an
optimal injection `χ₀ : A ↪ B` realizing `subsetDist M A B` that fixes `A ∩ B` pointwise. -/
theorem exists_inj_subsetDist_eq_fixing {M : X → ℝ} (hM : IsSubsetWeight M) {A B : Finset X}
    (hcard : A.card ≤ B.card) :
    ∃ χ₀ : A ↪ B, subsetDist M A B = injSubsetDist M χ₀ ∧
      ∀ x : A, x.val ∈ B → (χ₀ x).val = x.val := by
  classical
  have hSfin : {χ : A ↪ B | subsetDist M A B = injSubsetDist M χ}.Finite := Set.toFinite _
  obtain ⟨χ_init, hχ_init⟩ := exists_inj_subsetDist_eq M hcard
  have hSne : hSfin.toFinset.Nonempty := ⟨χ_init, hSfin.mem_toFinset.mpr hχ_init⟩
  obtain ⟨χ₀, hχ₀_mem, hχ₀_max⟩ := hSfin.toFinset.exists_max_image fixedInCommonCount hSne
  have hχ₀_opt : subsetDist M A B = injSubsetDist M χ₀ := hSfin.mem_toFinset.mp hχ₀_mem
  refine ⟨χ₀, hχ₀_opt, fun x₀ hx₀B ↦ ?_⟩
  by_contra hne
  let y₀ : B := ⟨x₀.val, hx₀B⟩
  have hcard_lt : ∀ (χ' : A ↪ B),
      (∀ x : A, (x.val ∈ B ∧ (χ₀ x).val = x.val) → x.val ∈ B ∧ (χ' x).val = x.val) →
      (χ' x₀).val = x₀.val → fixedInCommonCount χ₀ < fixedInCommonCount χ' := by
    intro χ' hpres hfix0
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀B, hfix0⟩, ?_⟩
      simp [hne]
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hpres x hx.2⟩
  by_cases hhit : y₀ ∈ Set.range χ₀
  · obtain ⟨z, hz⟩ := hhit
    have hstep := injSubsetDist_swapHit_le (M := M) χ₀ x₀ z hx₀B hz
    let μ : A ↪ B := (Equiv.swap x₀ z).toEmbedding.trans χ₀
    have hμ_opt : subsetDist M A B = injSubsetDist M μ :=
      le_antisymm (subsetDist_le_injSubsetDist M μ) (hχ₀_opt ▸ hstep.1)
    have hlt := hcard_lt μ hstep.2.1 hstep.2.2
    have hle := hχ₀_max μ (hSfin.mem_toFinset.mpr hμ_opt)
    omega
  · have hstep := injSubsetDist_replaceUnhitEmb_le hM χ₀ x₀ hx₀B hhit
    let ν : A ↪ B := replaceUnhitEmb χ₀ x₀ hx₀B hhit
    have hν_opt : subsetDist M A B = injSubsetDist M ν :=
      le_antisymm (subsetDist_le_injSubsetDist M ν) (hχ₀_opt ▸ hstep.1)
    have hlt := hcard_lt ν hstep.2.1 hstep.2.2
    have hle := hχ₀_max ν (hSfin.mem_toFinset.mpr hν_opt)
    omega

omit [PseudoMetricSpace X] in
private lemma sdiff_card_le_sdiff_card_iff [DecidableEq X] {A B : Finset X} :
    (A \ B).card ≤ (B \ A).card ↔ A.card ≤ B.card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h2
  omega

private lemma subsetDist_sdiff_of_card_le [DecidableEq X] {M : X → ℝ} (hM : IsSubsetWeight M)
    {A B : Finset X} (hcard : A.card ≤ B.card) :
    subsetDist M A B = subsetDist M (A \ B) (B \ A) := by
  have hsdiff_card : (A \ B).card ≤ (B \ A).card := sdiff_card_le_sdiff_card_iff.mpr hcard
  refine le_antisymm ?_ ?_
  · obtain ⟨ψ, hψ⟩ := exists_inj_subsetDist_eq M hsdiff_card
    let χ : A ↪ B :=
      ⟨fun x ↦ if hx : x.val ∈ B then ⟨x.val, hx⟩
        else ⟨(ψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).val,
          (Finset.mem_sdiff.mp (ψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).property).1⟩,
      fun x₁ x₂ h ↦ by
        by_cases h1 : x₁.val ∈ B <;> by_cases h2 : x₂.val ∈ B
        · simp only [h1, ↓reduceDIte, h2] at h
          exact Subtype.ext (congrArg (Subtype.val : B → X) h)
        · simp only [h1, ↓reduceDIte, h2] at h
          have hmem : x₁.val ∈ B \ A := (congrArg (Subtype.val : B → X) h) ▸
            (ψ ⟨x₂.val, Finset.mem_sdiff.mpr ⟨x₂.property, h2⟩⟩).property
          exact False.elim ((Finset.mem_sdiff.mp hmem).2 x₁.property)
        · simp only [h1, ↓reduceDIte, h2] at h
          have hmem : x₂.val ∈ B \ A := (congrArg (Subtype.val : B → X) h).symm ▸
            (ψ ⟨x₁.val, Finset.mem_sdiff.mpr ⟨x₁.property, h1⟩⟩).property
          exact False.elim ((Finset.mem_sdiff.mp hmem).2 x₂.property)
        · simp only [h1, ↓reduceDIte, h2] at h
          have hψeq : ψ ⟨x₁.val, Finset.mem_sdiff.mpr ⟨x₁.property, h1⟩⟩ =
              ψ ⟨x₂.val, Finset.mem_sdiff.mpr ⟨x₂.property, h2⟩⟩ :=
            Subtype.ext (congrArg (Subtype.val : B → X) h)
          exact Subtype.ext (congrArg (Subtype.val : ↥(A \ B) → X) (ψ.injective hψeq))⟩
    have hχ_pos : ∀ {x : A}, x.val ∈ B → (χ x).val = x.val := fun {x} hx ↦ by
      change (if h : x.val ∈ B then (⟨x.val, h⟩ : B) else _).val = x.val
      split_ifs
      rfl
    have hχ_neg : ∀ {x : A} (hx : x.val ∉ B),
        (χ x).val = (ψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).val := fun {x} hx ↦ by
      change (if h : x.val ∈ B then (⟨x.val, h⟩ : B) else _).val = _
      split_ifs
      rfl
    have hcost : injSubsetDist M χ = injSubsetDist M ψ := by
      rw [injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff]
      have hsum1 : (∑ x : A, dist x.val (χ x).val) = ∑ x : ↥(A \ B), dist x.val (ψ x).val := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset A))
          (fun x : A ↦ x.val ∈ B)]
        have hzero : (∑ x ∈ Finset.univ.filter (fun x : A ↦ x.val ∈ B), dist x.val (χ x).val) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [hχ_pos (Finset.mem_filter.mp hx).2, dist_self]
        rw [hzero, zero_add]
        refine Finset.sum_bij (fun x hx ↦ ⟨x.val, Finset.mem_sdiff.mpr
          ⟨x.property, (Finset.mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(A \ B) → X) h)
        · intro y _
          exact ⟨⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp y.property).2⟩, rfl⟩
        · intro x hx
          rw [hχ_neg (Finset.mem_filter.mp hx).2]
      have hsdiff_eq : B \ (Finset.univ.image fun x : A ↦ (χ x).val) =
          (B \ A) \ (Finset.univ.image fun x : ↥(A \ B) ↦ (ψ x).val) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        constructor
        · rintro ⟨hzB, hzI⟩
          refine ⟨⟨hzB, fun hzA ↦ hzI ⟨z, hzA⟩ (hχ_pos (x := ⟨z, hzA⟩) hzB)⟩, fun x hx ↦ ?_⟩
          have hx1 : x.val ∈ A := (Finset.mem_sdiff.mp x.property).1
          have hx2 : x.val ∉ B := (Finset.mem_sdiff.mp x.property).2
          exact hzI ⟨x.val, hx1⟩ ((hχ_neg hx2).trans hx)
        · rintro ⟨⟨hzB, hzA⟩, hzψ⟩
          refine ⟨hzB, fun x hx ↦ ?_⟩
          by_cases hxB : x.val ∈ B
          · exact hzA (((hχ_pos hxB).symm.trans hx) ▸ x.property)
          · exact hzψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hxB⟩⟩ ((hχ_neg hxB).symm.trans hx)
      rw [hsum1, hsdiff_eq]
    rw [hψ, ← hcost]
    exact subsetDist_le_injSubsetDist M χ
  · obtain ⟨χ₀, hχ₀, hfix⟩ := exists_inj_subsetDist_eq_fixing hM hcard
    have hnotinA : ∀ x : ↥(A \ B), (χ₀ ⟨x.val,
        (Finset.mem_sdiff.mp x.property).1⟩).val ∈ B \ A := by
      intro x
      refine Finset.mem_sdiff.mpr ⟨(χ₀ _).property, fun hmemA ↦ ?_⟩
      have hx' : (⟨(χ₀ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩).val, hmemA⟩ : A).val ∈ B :=
          (χ₀ _).property
      have hfix_eq := hfix ⟨(χ₀ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩).val, hmemA⟩ hx'
      have hinj := χ₀.injective (Subtype.ext hfix_eq.symm)
      have hxeq : x.val = (χ₀ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩).val :=
        congrArg Subtype.val hinj
      exact (Finset.mem_sdiff.mp x.property).2 (hxeq ▸ (χ₀ _).property)
    let ψ : ↥(A \ B) ↪ ↥(B \ A) :=
      ⟨fun x ↦ ⟨(χ₀ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩).val, hnotinA x⟩,
      fun x₁ x₂ h ↦ Subtype.ext (congrArg (Subtype.val : A → X) (χ₀.injective (Subtype.ext
        (congrArg (Subtype.val : ↥(B \ A) → X) h))))⟩
    have hcost : injSubsetDist M ψ = injSubsetDist M χ₀ := by
      rw [injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff]
      have hsum1 : (∑ x : A, dist x.val (χ₀ x).val) = ∑ x : ↥(A \ B), dist x.val (ψ x).val := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset A))
          (fun x : A ↦ x.val ∈ B)]
        have hzero : (∑ x ∈ Finset.univ.filter (fun x : A ↦ x.val ∈ B), dist x.val (χ₀ x).val) =
            0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [hfix x (Finset.mem_filter.mp hx).2, dist_self]
        rw [hzero, zero_add]
        refine Finset.sum_bij (fun x hx ↦ ⟨x.val, Finset.mem_sdiff.mpr
          ⟨x.property, (Finset.mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(A \ B) → X) h)
        · intro y _
          exact ⟨⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp y.property).2⟩, rfl⟩
        · intro _ _; rfl
      have hsdiff_eq : (B \ A) \ (Finset.univ.image fun x : ↥(A \ B) ↦ (ψ x).val) =
          B \ (Finset.univ.image fun x : A ↦ (χ₀ x).val) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        constructor
        · rintro ⟨⟨hzB, hzA⟩, hzψ⟩
          refine ⟨hzB, fun x hx ↦ ?_⟩
          by_cases hxB : x.val ∈ B
          · exact hzA (((hfix x hxB).symm.trans hx) ▸ x.property)
          · exact hzψ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hxB⟩⟩ hx
        · rintro ⟨hzB, hzχ⟩
          refine ⟨⟨hzB, fun hzA ↦ hzχ ⟨z, hzA⟩ (hfix ⟨z, hzA⟩ hzB)⟩, fun x hx ↦ ?_⟩
          exact hzχ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩ hx
      rw [hsum1, hsdiff_eq]
    rw [hχ₀, ← hcost]
    exact subsetDist_le_injSubsetDist M ψ

/-- Removing common elements leaves `Metric.subsetDist` unchanged:
`subsetDist M A B = subsetDist M (A \ B) (B \ A)`. -/
theorem subsetDist_sdiff [DecidableEq X] {M : X → ℝ} (hM : IsSubsetWeight M) (A B : Finset X) :
    subsetDist M A B = subsetDist M (A \ B) (B \ A) := by
  by_cases h : A.card ≤ B.card
  · exact subsetDist_sdiff_of_card_le hM h
  · rw [subsetDist_comm, subsetDist_comm M (A \ B) (B \ A)]
    exact subsetDist_sdiff_of_card_le hM (Nat.le_of_not_ge h)

end FixingAndReduction

/-! ### Monotonicity and Triangle Inequality -/

section MonotonicityAndTriangle

variable {X : Type*} [PseudoMetricSpace X]

/-- Inserting a point into the larger set cannot decrease `Metric.subsetDist`:
if `A.card ≤ B.card`, then `subsetDist M A B ≤ subsetDist M A (insert b B)`. -/
theorem subsetDist_le_insert [DecidableEq X] {M : X → ℝ} (hM : IsSubsetWeight M)
    {A B : Finset X} (hcard : A.card ≤ B.card) (b : X) :
    subsetDist M A B ≤ subsetDist M A (insert b B) := by
  by_cases hb : b ∈ B
  · rw [Finset.insert_eq_of_mem hb]
  · have hcard' : A.card ≤ (insert b B).card :=
      hcard.trans (Finset.card_le_card (Finset.subset_insert b B))
    obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hcard'
    rw [hχ]
    by_cases hsub : ∀ x : A, (χ x).val ∈ B
    · let χ' : A ↪ B := ⟨fun x ↦ ⟨(χ x).val, hsub x⟩,
        fun x₁ x₂ h ↦ χ.injective (Subtype.ext (congrArg (Subtype.val : B → X) h))⟩
      have hcost : injSubsetDist M χ = injSubsetDist M χ' + M b := by
        rw [injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff]
        have hsdiff : (insert b B) \ (Finset.univ.image fun x : A ↦ (χ x).val) =
            insert b (B \ (Finset.univ.image fun x : A ↦ (χ' x).val)) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, not_exists]
          constructor
          · rintro ⟨(rfl | hzB), hnz⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzB, fun x hx ↦ hnz x hx⟩
          · rintro (rfl | ⟨hzB, hnz⟩)
            · refine ⟨Or.inl rfl, fun x hx ↦ hb (hx ▸ hsub x)⟩
            · exact ⟨Or.inr hzB, fun x hx ↦ hnz x hx⟩
        have hbnot : b ∉ B \ (Finset.univ.image fun x : A ↦ (χ' x).val) := fun hmem ↦
          hb (Finset.mem_sdiff.mp hmem).1
        rw [hsdiff, Finset.sum_insert hbnot]
        have hχ'_eq : ∀ x : A, (χ' x).val = (χ x).val := fun _ ↦ rfl
        simp_rw [hχ'_eq]
        ring
      have hle := subsetDist_le_injSubsetDist M χ'
      linarith [hM.nonneg b]
    · push Not at hsub
      obtain ⟨a, ha⟩ := hsub
      have hχab : (χ a).val = b := by
        rcases Finset.mem_insert.mp (χ a).property with heq | hB
        · exact heq
        · exact False.elim (ha hB)
      have hc_ex : (B \ (Finset.univ.image fun x : A ↦ (χ x).val)).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
        have hsub_erase : B ⊆ (Finset.univ.image fun x : A ↦ (χ x).val).erase b :=
          fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzb ↦ hb (hzb ▸ hz), hEmp hz⟩
        have hle1 : B.card ≤ ((Finset.univ.image fun x : A ↦ (χ x).val).erase b).card :=
          Finset.card_le_card hsub_erase
        have hmem_b : b ∈ (Finset.univ.image fun x : A ↦ (χ x).val) :=
          Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hχab⟩
        have hcard_img : (Finset.univ.image fun x : A ↦ (χ x).val).card = A.card := by
          rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ χ.injective (Subtype.ext h)]
          exact Fintype.card_coe A
        have hcard_erase := Finset.card_erase_lt_of_mem hmem_b
        omega
      obtain ⟨c, hc⟩ := hc_ex
      obtain ⟨hcB, hcimg⟩ := Finset.mem_sdiff.mp hc
      have hmemB : ∀ x : A, x ≠ a → (χ x).val ∈ B := by
        intro x hxa
        rcases Finset.mem_insert.mp (χ x).property with heq | hB
        · exact False.elim (hxa (χ.injective (Subtype.ext (heq.trans hχab.symm))))
        · exact hB
      let η : A ↪ B :=
        ⟨fun x ↦ if hx : x = a then ⟨c, hcB⟩ else ⟨(χ x).val, hmemB x hx⟩,
        fun x₁ x₂ h ↦ by
          by_cases h1 : x₁ = a <;> by_cases h2 : x₂ = a
          · exact h1.trans h2.symm
          · simp only [h1, ↓reduceDIte, h2] at h
            exact False.elim (hcimg (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ x₂,
              (congrArg (Subtype.val : B → X) h).symm⟩))
          · simp only [h1, ↓reduceDIte, h2] at h
            exact False.elim (hcimg (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ x₁,
              congrArg (Subtype.val : B → X) h⟩))
          · simp only [h1, ↓reduceDIte, h2] at h
            exact χ.injective (Subtype.ext (congrArg (Subtype.val : B → X) h))⟩
      have hηa : (η a).val = c := by
        change (if hx : a = a then (⟨c, hcB⟩ : B) else _).val = c
        split_ifs
        · rfl
        · contradiction
      have hη_ne : ∀ {x : A}, x ≠ a → (η x).val = (χ x).val := fun {x} hxa ↦ by
        change (if hx : x = a then (⟨c, hcB⟩ : B) else ⟨(χ x).val, hmemB x hx⟩).val = (χ x).val
        split_ifs
        · contradiction
        · rfl
      have hsum1 : (∑ x : A, dist x.val (χ x).val) - dist a.val b =
          (∑ x : A, dist x.val (η x).val) - dist a.val c := by
        rw [← Finset.add_sum_erase _ (fun x : A ↦ dist x.val (χ x).val) (Finset.mem_univ a),
          ← Finset.add_sum_erase _ (fun x : A ↦ dist x.val (η x).val) (Finset.mem_univ a), hχab]
        have hrest : (∑ x ∈ Finset.univ.erase a, dist x.val (χ x).val) =
            ∑ x ∈ Finset.univ.erase a, dist x.val (η x).val := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hη_ne (Finset.mem_erase.mp hx).1]
        rw [hηa, hrest]
        ring
      have hsdiff : (insert b B) \ (Finset.univ.image fun x : A ↦ (χ x).val) =
          insert c (B \ (Finset.univ.image fun x : A ↦ (η x).val)) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, not_exists]
        constructor
        · rintro ⟨(rfl | hzB), hnz⟩
          · exact False.elim (hnz a hχab)
          · by_cases hzc : z = c
            · exact Or.inl hzc
            · refine Or.inr ⟨hzB, fun x hx ↦ ?_⟩
              by_cases hxa : x = a
              · subst hxa; exact hzc ((hηa.symm.trans hx).symm)
              · exact hnz x ((hη_ne hxa).symm.trans hx)
        · rintro (rfl | ⟨hzB, hnz⟩)
          · refine ⟨Or.inr hcB, fun x hx ↦ hcimg (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)⟩
          · refine ⟨Or.inr hzB, fun x hx ↦ ?_⟩
            by_cases hxa : x = a
            · subst hxa; exact hb ((hχab ▸ hx).symm ▸ hzB)
            · exact hnz x ((hη_ne hxa).trans hx)
      have hcnot : c ∉ B \ (Finset.univ.image fun x : A ↦ (η x).val) := fun hmem ↦
        (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hηa⟩)
      have hcost : injSubsetDist M χ =
          injSubsetDist M η + dist a.val b + M c - dist a.val c := by
        rw [injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff, hsdiff, Finset.sum_insert hcnot]
        linarith
      have hMc : dist a.val c ≤ M c := hM.dist_le' a.val c
      have hle := subsetDist_le_injSubsetDist M η
      linarith [dist_nonneg (x := a.val) (y := b)]

/-- Subset monotonicity in the larger set: if `B' ⊆ B` and `A.card ≤ B'.card`, then
`subsetDist M A B' ≤ subsetDist M A B`. -/
theorem subsetDist_mono_right {M : X → ℝ} (hM : IsSubsetWeight M) {A B B' : Finset X}
    (hsub : B' ⊆ B) (hcard : A.card ≤ B'.card) :
    subsetDist M A B' ≤ subsetDist M A B := by
  classical
  have hmain : ∀ (S B : Finset X), B \ B' = S → B' ⊆ B → subsetDist M A B' ≤ subsetDist M A B := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro B hS hsubB
      have hEq : B = B' := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hS) hsubB
      rw [hEq]
    | @insert b S hb ih =>
      intro B hS hsubB
      have hbB : b ∈ B := (Finset.mem_sdiff.mp (hS ▸ Finset.mem_insert_self b S)).1
      have hbB' : b ∉ B' := (Finset.mem_sdiff.mp (hS ▸ Finset.mem_insert_self b S)).2
      have hsub_erase : B' ⊆ B.erase b := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzb ↦ hbB' (hzb ▸ hz), hsubB hz⟩
      have hsdiff_erase : (B.erase b) \ B' = S := by
        rw [Finset.erase_sdiff_comm, hS, Finset.erase_insert hb]
      have hle_step := ih (B.erase b) hsdiff_erase hsub_erase
      have hcard_erase : A.card ≤ (B.erase b).card :=
        hcard.trans (Finset.card_le_card hsub_erase)
      have hins := subsetDist_le_insert hM hcard_erase b
      rw [Finset.insert_erase hbB] at hins
      exact hle_step.trans hins
  exact hmain (B \ B') B rfl hsub

private lemma subsetDist_triangle_case1 {M : X → ℝ} (hM : IsSubsetWeight M) {A B C : Finset X}
    (hAC : A.card ≤ C.card) (hCB : C.card ≤ B.card) :
    subsetDist M A B ≤ subsetDist M A C + subsetDist M C B := by
  classical
  obtain ⟨η, hη⟩ := exists_inj_subsetDist_eq M hAC
  obtain ⟨μ, hμ⟩ := exists_inj_subsetDist_eq M hCB
  let χ : A ↪ B := η.trans μ
  have hle := subsetDist_le_injSubsetDist M χ
  rw [hη, hμ]
  refine hle.trans ?_
  rw [injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff]
  have hsum1 : (∑ x : A, dist x.val (χ x).val) ≤
      (∑ x : A, dist x.val (η x).val) + ∑ x : A, dist (η x).val (μ (η x)).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ dist_triangle x.val (η x).val (μ (η x)).val
  let imgη : Finset C := Finset.univ.image η
  have hsumC : (∑ y : C, dist y.val (μ y).val) =
      (∑ x : A, dist (η x).val (μ (η x)).val) + ∑ y ∈ Finset.univ \ imgη, dist y.val (μ y).val := by
    rw [← Finset.sum_sdiff (Finset.subset_univ imgη), add_comm]
    congr 1
    rw [Finset.sum_image (f := fun y : C ↦ dist y.val (μ y).val) fun x₁ _ x₂ _ h ↦ η.injective h]
  let imgχ : Finset X := Finset.univ.image fun x : A ↦ (χ x).val
  let imgμ : Finset X := Finset.univ.image fun y : C ↦ (μ y).val
  let remμ : Finset X := (Finset.univ \ imgη).image fun y : C ↦ (μ y).val
  have hdisj : Disjoint (B \ imgμ) remμ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨y, _, hyz⟩ := Finset.mem_image.mp hz2
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hyz⟩)
  have hdecomp : B \ imgχ = (B \ imgμ) ∪ remμ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      Finset.mem_sdiff, true_and, not_exists, imgχ, imgμ, remμ, imgη, χ]
    constructor
    · rintro ⟨hzB, hzχ⟩
      by_cases hzμ : ∃ y : C, (μ y).val = z
      · obtain ⟨y, rfl⟩ := hzμ
        refine Or.inr ⟨y, fun x hx ↦ hzχ x (congrArg Subtype.val (congrArg μ hx)), rfl⟩
      · exact Or.inl ⟨hzB, fun y hy ↦ hzμ ⟨y, hy⟩⟩
    · rintro (⟨hzB, hzμ⟩ | ⟨y, hyη, rfl⟩)
      · exact ⟨hzB, fun x hx ↦ hzμ (η x) hx⟩
      · refine ⟨(μ y).property, fun x hx ↦ ?_⟩
        have hyeq : η x = y := μ.injective (Subtype.ext hx)
        exact hyη x hyeq
  have hsumRem : (∑ z ∈ remμ, M z) = ∑ y ∈ Finset.univ \ imgη, M (μ y).val :=
    Finset.sum_image fun y₁ _ y₂ _ h ↦ μ.injective (Subtype.ext h)
  have hsum2 : (∑ z ∈ B \ imgχ, M z) =
      (∑ z ∈ B \ imgμ, M z) + ∑ y ∈ Finset.univ \ imgη, M (μ y).val := by
    rw [hdecomp, Finset.sum_union hdisj, hsumRem]
  have hM_step : (∑ y ∈ Finset.univ \ imgη, M (μ y).val) ≤
      (∑ y ∈ Finset.univ \ imgη, dist y.val (μ y).val) + ∑ y ∈ Finset.univ \ imgη, M y.val := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [dist_comm y.val (μ y).val]
    exact hM.le_dist_add (μ y).val y.val
  have hsum_imgη : (∑ y ∈ C \ (Finset.univ.image fun x : A ↦ (η x).val), M y) =
      ∑ y ∈ Finset.univ \ imgη, M y.val := by
    refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_sdiff.mp hy).1⟩) ?_ ?_ ?_ ?_
    · intro y hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [imgη, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x hx
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr
        ⟨x, Finset.mem_univ x, congrArg Subtype.val hx⟩)
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro y hy
      refine ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, ?_⟩, rfl⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x hx
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr
        ⟨x, Finset.mem_univ x, Subtype.ext hx⟩)
    · intro _ _; rfl
  linarith

private lemma subsetDist_triangle_case2 {M : X → ℝ} (hM : IsSubsetWeight M) {A B C : Finset X}
    (hCA : C.card ≤ A.card) (hAB : A.card ≤ B.card) :
    subsetDist M A B ≤ subsetDist M A C + subsetDist M C B := by
  classical
  rw [subsetDist_comm M A C]
  obtain ⟨η, hη⟩ := exists_inj_subsetDist_eq M hCA
  obtain ⟨μ, hμ⟩ := exists_inj_subsetDist_eq M (hCA.trans hAB)
  let imgη : Finset A := Finset.univ.image η
  let imgμ : Finset B := Finset.univ.image μ
  let A' : Finset A := Finset.univ \ imgη
  let B' : Finset B := Finset.univ \ imgμ
  have hA'card : A'.card = A.card - C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
      Finset.card_image_of_injective _ η.injective, Finset.card_univ, Fintype.card_coe]
  have hB'card : B'.card = B.card - C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
      Finset.card_image_of_injective _ μ.injective, Finset.card_univ, Fintype.card_coe]
  have hcard_rem : Fintype.card A' ≤ Fintype.card B' := by
    simp only [Fintype.card_coe]
    omega
  obtain ⟨θ⟩ := Function.Embedding.nonempty_of_card_le hcard_rem
  let χFun : A → B := fun a ↦
    if h : ∃ c : C, η c = a then μ h.choose
    else (θ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [imgη] using h⟩⟩).val
  let χ : A ↪ B :=
    ⟨χFun, fun a₁ a₂ h ↦ by
      dsimp only [χFun] at h
      by_cases h1 : ∃ c : C, η c = a₁ <;> by_cases h2 : ∃ c : C, η c = a₂
      · simp only [h1, ↓reduceDIte, h2] at h
        rw [← h1.choose_spec, ← h2.choose_spec, μ.injective h]
      · simp only [h1, ↓reduceDIte, h2] at h
        have hmem := (θ ⟨a₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [imgη] using
            h2⟩⟩).property
        exact False.elim ((Finset.mem_sdiff.mp hmem).2 (h ▸ Finset.mem_image.mpr
          ⟨h1.choose, Finset.mem_univ _, rfl⟩))
      · simp only [h1, ↓reduceDIte, h2] at h
        have hmem := (θ ⟨a₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [imgη] using
            h1⟩⟩).property
        exact False.elim ((Finset.mem_sdiff.mp hmem).2 (h.symm ▸ Finset.mem_image.mpr
          ⟨h2.choose, Finset.mem_univ _, rfl⟩))
      · simp only [h1, ↓reduceDIte, h2] at h
        exact congrArg Subtype.val (θ.injective (Subtype.ext h))⟩
  have hχ_pos : ∀ {a : A} (c : C), η c = a → χ a = μ c := fun {a} c hc ↦ by
    change χFun a = μ c
    dsimp only [χFun]
    split_ifs with h'
    · exact congrArg μ (η.injective (h'.choose_spec.trans hc.symm))
    · exact False.elim (h' ⟨c, hc⟩)
  have hχ_neg : ∀ {a : A} (ha : ¬ ∃ c : C, η c = a),
      χ a = (θ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [imgη] using ha⟩⟩).val :=
    fun {a} ha ↦ by
      change χFun a = _
      dsimp only [χFun]
      split_ifs
      rfl
  have hle := subsetDist_le_injSubsetDist M χ
  rw [hη, hμ]
  refine hle.trans ?_
  rw [injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff, injSubsetDist_eq_sdiff]
  have hχ_split : (∑ a : A, dist a.val (χ a).val) =
      (∑ c : C, dist (η c).val (μ c).val) + ∑ a' : A', dist a'.val.val (θ a').val.val := by
    rw [← Finset.sum_sdiff (Finset.subset_univ imgη), add_comm]
    congr 1
    · rw [Finset.sum_image (f := fun a : A ↦ dist a.val (χ a).val) fun c₁ _ c₂ _ h ↦ η.injective h]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hχ_pos c rfl]
    · rw [← Finset.sum_coe_sort A']
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      have hnot : ¬ ∃ c : C, η c = a'.val := by simpa [A', imgη] using a'.property
      have ha'_eq : (⟨a'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          by simpa [imgη] using hnot⟩⟩ : A') = a' := Subtype.ext rfl
      rw [hχ_neg hnot, ha'_eq]
  have htri_C : (∑ c : C, dist (η c).val (μ c).val) ≤
      (∑ c : C, dist c.val (η c).val) + ∑ c : C, dist c.val (μ c).val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ dist_triangle_left (η c).val (μ c).val c.val
  let imgχ : Finset X := Finset.univ.image fun a : A ↦ (χ a).val
  let imgXμ : Finset X := Finset.univ.image fun c : C ↦ (μ c).val
  let imgθ : Finset X := Finset.univ.image fun a' : A' ↦ (θ a').val.val
  have hdisj : Disjoint (B \ imgχ) imgθ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hz2
    have hnot : ¬ ∃ c : C, η c = a'.val := by simpa [A', imgη] using a'.property
    have ha'_eq : (⟨a'.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        by simpa [imgη] using hnot⟩⟩ : A') = a' := Subtype.ext rfl
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_image.mpr ⟨a'.val, Finset.mem_univ _, by
      rw [hχ_neg hnot, ha'_eq]⟩)
  have hdecomp : B \ imgXμ = (B \ imgχ) ∪ imgθ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      not_exists, imgXμ, imgχ, imgθ]
    constructor
    · rintro ⟨hzB, hzμ⟩
      by_cases hzχ : ∃ a : A, (χ a).val = z
      · obtain ⟨a, rfl⟩ := hzχ
        by_cases ha : ∃ c : C, η c = a
        · obtain ⟨c, hc⟩ := ha
          exact False.elim (hzμ c (congrArg Subtype.val (hχ_pos c hc).symm))
        · refine Or.inr ⟨⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [imgη] using ha⟩⟩,
            ?_⟩
          rw [hχ_neg ha]
      · exact Or.inl ⟨hzB, fun x hx ↦ hzχ ⟨x, hx⟩⟩
    · rintro (⟨hzB, hzχ⟩ | ⟨a', rfl⟩)
      · refine ⟨hzB, fun c hc ↦ hzχ (η c) ?_⟩
        rw [hχ_pos c rfl, hc]
      · refine ⟨(θ a').val.property, fun c hc ↦ ?_⟩
        have hmem := (θ a').property
        exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨c, Finset.mem_univ _,
          Subtype.ext hc⟩)
  have hsum_A' : (∑ a' : A', dist a'.val.val (θ a').val.val) ≤
      ∑ a ∈ A \ (Finset.univ.image fun c : C ↦ (η c).val), M a := by
    calc (∑ a' : A', dist a'.val.val (θ a').val.val)
        ≤ ∑ a' : A', M a'.val.val := Finset.sum_le_sum fun a' _ ↦ hM.dist_le _ _
      _ = ∑ a ∈ A \ (Finset.univ.image fun c : C ↦ (η c).val), M a := by
          refine Finset.sum_bij (fun a' _ ↦ a'.val.val) ?_ ?_ ?_ ?_
          · intro a' _
            refine Finset.mem_sdiff.mpr ⟨a'.val.property, ?_⟩
            have hnot : ¬ ∃ c : C, η c = a'.val := by simpa [A', imgη] using a'.property
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro c hc
            exact hnot ⟨c, Subtype.ext hc⟩
          · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.ext h)
          · intro a ha
            obtain ⟨haA, haimg⟩ := Finset.mem_sdiff.mp ha
            refine ⟨⟨⟨a, haA⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
              Finset.mem_univ _, rfl⟩
            simp only [imgη, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro c hc
            exact haimg (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, congrArg Subtype.val hc⟩)
          · intro _ _; rfl
  have hsum_θ_nonneg : 0 ≤ ∑ z ∈ imgθ, M z :=
    Finset.sum_nonneg fun z _ ↦ hM.nonneg z
  have hsum_B : (∑ z ∈ B \ imgχ, M z) + ∑ z ∈ imgθ, M z = ∑ z ∈ B \ imgXμ, M z := by
    rw [hdecomp, Finset.sum_union hdisj]
  linarith

/-- Triangle inequality: `Metric.subsetDist` satisfies the triangle inequality on
`Finset X` for any admissible weight `M`. -/
theorem subsetDist_triangle {M : X → ℝ} (hM : IsSubsetWeight M) (A B C : Finset X) :
    subsetDist M A B ≤ subsetDist M A C + subsetDist M C B := by
  have hof_le : ∀ {P Q R : Finset X}, P.card ≤ Q.card →
      subsetDist M P Q ≤ subsetDist M P R + subsetDist M R Q := by
    intro P Q R hPQ
    rcases le_total R.card P.card with hRP | hPR
    · exact subsetDist_triangle_case2 hM hRP hPQ
    · rcases le_total R.card Q.card with hRQ | hQR
      · exact subsetDist_triangle_case1 hM hPR hRQ
      · obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hQR
        have hstep := subsetDist_triangle_case1 hM (hPQ.trans hR'card.symm.le) hR'card.le
        have h1 := subsetDist_mono_right hM hR'sub (hPQ.trans hR'card.symm.le)
        have h2 := subsetDist_mono_right hM hR'sub hR'card.ge
        rw [subsetDist_comm M Q R', subsetDist_comm M Q R] at h2
        linarith
  by_cases hAB : A.card ≤ B.card
  · exact hof_le hAB
  · have hBA : B.card ≤ A.card := Nat.le_of_not_ge hAB
    rw [subsetDist_comm M A B, subsetDist_comm M A C, subsetDist_comm M C B, add_comm]
    exact hof_le hBA

end MonotonicityAndTriangle

/-! ### Positivity and Point Separation -/

section Separation

variable {X : Type*} [MetricSpace X]

/-- On a nontrivial metric space, for any admissible subset weight `M` and any basepoint
`x : X`, `0 < M x / 2` and `M x / 2 ≤ M y` for all `y : X`. -/
theorem div_two_le_of_isSubsetWeight [Nontrivial X] {M : X → ℝ} (hM : IsSubsetWeight M)
    (x : X) : 0 < M x / 2 ∧ ∀ y : X, M x / 2 ≤ M y := by
  have hle : ∀ y : X, M x / 2 ≤ M y := fun y ↦ by
    have h1 : M x ≤ dist x y + M y := hM.le_dist_add x y
    have h2 : dist x y ≤ M y := hM.dist_le' x y
    linarith
  have hpos : 0 < M x / 2 := by
    by_contra hle0
    have hMx0 : M x = 0 := le_antisymm (by linarith) (hM.nonneg x)
    obtain ⟨y, hy⟩ := exists_ne x
    have hdy : dist x y = 0 := le_antisymm ((hM.dist_le x y).trans_eq hMx0) dist_nonneg
    exact hy (eq_of_dist_eq_zero hdy).symm
  exact ⟨hpos, hle⟩

/-- On a nontrivial metric space, any admissible subset weight `M` is uniformly bounded below by
a positive constant `C > 0`. -/
theorem exists_pos_le_of_nontrivial [Nontrivial X] {M : X → ℝ} (hM : IsSubsetWeight M) :
    ∃ C > 0, ∀ y : X, C ≤ M y := by
  obtain ⟨x⟩ := ‹Nontrivial X›.to_nonempty
  obtain ⟨hpos, hle⟩ := div_two_le_of_isSubsetWeight hM x
  exact ⟨M x / 2, hpos, hle⟩

private lemma subsetDist_eq_zero_core {M : X → ℝ} (hM : IsSubsetWeight M) {A B : Finset X}
    (hle : A.card ≤ B.card) (h0 : subsetDist M A B = 0)
    (hnonzero : ∀ y ∈ B, y ∉ A → M y ≠ 0) : A = B := by
  classical
  obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hle
  rw [hχ, injSubsetDist_eq_sdiff] at h0
  have hsum1_nonneg : 0 ≤ ∑ x : A, dist x.val (χ x).val := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hsum2_nonneg : 0 ≤ ∑ y ∈ B \ (Finset.univ.image fun x : A ↦ (χ x).val), M y :=
    Finset.sum_nonneg fun y _ ↦ hM.nonneg y
  have hsum1_zero : (∑ x : A, dist x.val (χ x).val) = 0 := by linarith
  have hsum2_zero : (∑ y ∈ B \ (Finset.univ.image fun x : A ↦ (χ x).val), M y) = 0 := by linarith
  have hfix : ∀ x : A, (χ x).val = x.val := fun x ↦ by
    have hx0 : dist x.val (χ x).val = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dist_nonneg).mp hsum1_zero x (Finset.mem_univ x)
    exact (eq_of_dist_eq_zero hx0).symm
  have himg_eq_A : (Finset.univ.image fun x : A ↦ (χ x).val) = A := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hfix x ▸ x.property, fun hz ↦ ⟨⟨z, hz⟩, hfix ⟨z, hz⟩⟩⟩
  have hsdiff_empty : B \ (Finset.univ.image fun x : A ↦ (χ x).val) = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hy0 : M y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hM.nonneg z).mp hsum2_zero y hy
    have hyBA := Finset.mem_sdiff.mp (himg_eq_A ▸ hy)
    exact hnonzero y hyBA.1 hyBA.2 hy0
  have hBA : B ⊆ A := himg_eq_A ▸ Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty
  exact (Finset.eq_of_subset_of_card_le hBA hle).symm

/-- If `M` is strictly positive everywhere, then `subsetDist M A B = 0 ↔ A = B`. -/
theorem subsetDist_eq_zero_iff {M : X → ℝ} (hM : IsSubsetWeight M) (hpos : ∀ y : X, 0 < M y)
    (A B : Finset X) : subsetDist M A B = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ subsetDist_self hM.nonneg A⟩
  by_cases hle : A.card ≤ B.card
  · exact subsetDist_eq_zero_core hM hle h0 fun y _ _ ↦ (hpos y).ne'
  · exact (subsetDist_eq_zero_core hM (Nat.le_of_not_ge hle) (by rwa [subsetDist_comm])
      fun y _ _ ↦ (hpos y).ne').symm

/-- On a nontrivial metric space, `subsetDist M A B = 0 ↔ A = B` holds for every admissible
weight `M`. -/
theorem subsetDist_eq_zero_iff_of_nontrivial [Nontrivial X] {M : X → ℝ} (hM : IsSubsetWeight M)
    (A B : Finset X) : subsetDist M A B = 0 ↔ A = B := by
  obtain ⟨C, hCpos, hCle⟩ := exists_pos_le_of_nontrivial hM
  exact subsetDist_eq_zero_iff hM (fun y ↦ hCpos.trans_le (hCle y)) A B

/-- Restricted to nonempty finite subsets, `subsetDist M A B = 0 ↔ A = B` holds unconditionally for
every metric space `X` (including one-point spaces with `M = 0`). -/
theorem subsetDist_eq_zero_iff_of_nonempty {M : X → ℝ} (hM : IsSubsetWeight M)
    {A B : Finset X} (hA : A.Nonempty) (hB : B.Nonempty) :
    subsetDist M A B = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ subsetDist_self hM.nonneg A⟩
  by_cases hle : A.card ≤ B.card
  · exact subsetDist_eq_zero_core hM hle h0 fun y _ hyA hy0 ↦ by
      obtain ⟨x₀, hx₀⟩ := hA
      have hyx₀ : y = x₀ := eq_of_dist_eq_zero (le_antisymm ((hM.dist_le y x₀).trans_eq hy0)
        dist_nonneg)
      exact hyA (hyx₀ ▸ hx₀)
  · exact (subsetDist_eq_zero_core hM (Nat.le_of_not_ge hle) (by rwa [subsetDist_comm])
      fun y _ hyB hy0 ↦ by
        obtain ⟨x₀, hx₀⟩ := hB
        have hyx₀ : y = x₀ := eq_of_dist_eq_zero (le_antisymm ((hM.dist_le y x₀).trans_eq hy0)
          dist_nonneg)
        exact hyB (hyx₀ ▸ hx₀)).symm

/-- Exact characterization of when `subsetDist M` separates all finite subsets (including `∅`):
`subsetDist M` is definite on `Finset X` if and only if `M` is strictly positive everywhere. -/
theorem subsetDist_eq_zero_iff_forall_pos {M : X → ℝ} (hM : IsSubsetWeight M) :
    (∀ A B : Finset X, subsetDist M A B = 0 ↔ A = B) ↔ ∀ y : X, 0 < M y := by
  refine ⟨fun hsep y ↦ ?_, fun hpos ↦ subsetDist_eq_zero_iff hM hpos⟩
  refine lt_of_le_of_ne (hM.nonneg y) ?_
  intro hMy0
  have h0 : subsetDist M ∅ {y} = 0 := by simp [hMy0.symm]
  exact (Finset.singleton_nonempty y).ne_empty ((hsep ∅ {y}).mp h0).symm

end Separation

end Metric
