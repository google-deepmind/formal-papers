module

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# O'Nan Configurations, $s$-Fans, and Classical Hermitian Unitals

This module develops general O'Nan configurations, $s$-fans, subconfiguration and trace-line
restrictions in combinatorial incidence geometry, together with the classical Hermitian polarity,
classical Hermitian unitals $\mathcal{H}_q$ in $\mathrm{PG}(2, q^2)$, exact Steiner $2$-design
parameters, O'Nan's theorem via the $3 \times 3$ Hermitian Gram determinant, prime-power
existence, and concrete positive and negative witnesses.

## Main declarations

- `Configuration.IsONanConfig`, `Configuration.IsFan`, `Configuration.IsFan.existsUnique_center`,
  `Configuration.concurrent_or_isFan_of_not_isONanConfig`: O'Nan configurations, $s$-fans,
  unique fan centers ($s \ge 4$), and the concurrent-or-fan dichotomy.
- `Configuration.PartialLinear.of_injective`, `Configuration.not_isONanConfig_of_injective`,
  `Configuration.Subconfig.partialLinear_subtype`,
  `Configuration.Subconfig.not_isONanConfig_subtype`, `Configuration.traceLine`,
  `Configuration.traceLine_injOn`, `Configuration.Subconfig.partialLinear_trace`,
  `Configuration.Subconfig.not_isONanConfig_trace`,
  `Configuration.Subconfig.partialLinear_image_traceLine`,
  `Configuration.Subconfig.not_isONanConfig_image_traceLine`: subconfiguration and `Finset P`
  trace-line restrictions.
- `Configuration.hermitianForm`, `Configuration.hermitianPolarity`,
  `Configuration.isPolarity_hermitianPolarity`, `Configuration.HermitianUnitalPoint`,
  `Configuration.HermitianUnitalSecant`, `Configuration.partialLinear_hermitianUnital`,
  `Configuration.pointCount_hermitianUnitalSecant`,
  `Configuration.pointCount_hermitianUnitalTangent`, `Configuration.natCard_hermitianUnitalPoint`,
  `Configuration.natCard_hermitianUnitalSecant`, `Configuration.lineCount_hermitianUnitalPoint`,
  `Configuration.instIsSteinerTwoDesignHermitianUnital`: Hermitian polarity and $\mathcal{H}_q$
  Steiner $2$-design parameters.
- `Configuration.not_isONanConfig_hermitianUnital`,
  `Configuration.hermitianUnital_concurrent_or_isFan`,
  `Configuration.exists_quadraticInvolution_of_isPrimePow`,
  `Configuration.exists_hermitianUnital_of_isPrimePow`,
  `Configuration.hermitianUnital_galoisField_two_two_witness`,
  `Configuration.exists_partialLinear_isONanConfig_fin_four`,
  `Configuration.not_existsUnique_center_isFan_three`: O'Nan's theorem, prime-power existence,
  and concrete witnesses.

## References

* Dhruv Mubayi, Jacques Verstraete, *On the order of Erd\H{o}s-Rogers functions*,
  arXiv:2401.02548 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. General O'Nan Configurations and $s$-Fans -/

section ONanAndFans

/-- A `Finset L` of four lines forms an *O'Nan configuration* in `(P, L)` if the four lines
pairwise intersect in `P` and no three are concurrent at a single point of `P`. -/
def IsONanConfig (P : Type*) {L : Type*} [Membership P L] (C : Finset L) : Prop :=
  C.card = 4 ∧
    (∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
    (∀ l₁ ∈ C, ∀ l₂ ∈ C, ∀ l₃ ∈ C,
      l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃)

/-- Definitional unfolding of `Configuration.IsONanConfig`. -/
lemma isONanConfig_def (P : Type*) {L : Type*} [Membership P L] (C : Finset L) :
    IsONanConfig P C =
      (C.card = 4 ∧
        (∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
        (∀ l₁ ∈ C, ∀ l₂ ∈ C, ∀ l₃ ∈ C,
          l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃)) := rfl

/-- Explicit characterization of `Configuration.IsONanConfig`. -/
@[simp, grind =] lemma isONanConfig_iff {P L : Type*} [Membership P L] {C : Finset L} :
    IsONanConfig P C ↔
      C.card = 4 ∧
        (∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
        (∀ l₁ ∈ C, ∀ l₂ ∈ C, ∀ l₃ ∈ C,
          l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃) := Iff.rfl

/-- An $s$-*fan* ($s \ge 3$) in `(P, L)` is a set `F` of `s` pairwise intersecting lines such that
some line `l₀ ∈ F` avoids a point `p : P` lying on all remaining lines of `F`. -/
def IsFan (P : Type*) {L : Type*} [Membership P L] (s : ℕ) (F : Finset L) : Prop :=
  3 ≤ s ∧ F.card = s ∧
    (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
    (∃ l₀ ∈ F, ∃ p : P, p ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p ∈ l)

/-- Definitional unfolding of `Configuration.IsFan`. -/
lemma isFan_def (P : Type*) {L : Type*} [Membership P L] (s : ℕ) (F : Finset L) :
    IsFan P s F =
      (3 ≤ s ∧ F.card = s ∧
        (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
        (∃ l₀ ∈ F, ∃ p : P, p ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p ∈ l)) := rfl

/-- Explicit characterization of `Configuration.IsFan`. -/
@[simp, grind =] lemma isFan_iff {P L : Type*} [Membership P L] {s : ℕ} {F : Finset L} :
    IsFan P s F ↔
      3 ≤ s ∧ F.card = s ∧
        (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
        (∃ l₀ ∈ F, ∃ p : P, p ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p ∈ l) := Iff.rfl

/-- Incidence isomorphisms preserve and reflect O'Nan configurations. -/
lemma Iso.isONanConfig_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) (C : Finset L₁) :
    IsONanConfig P₂ (C.map e.lineEquiv.toEmbedding) ↔ IsONanConfig P₁ C := by
  simp only [Configuration.isONanConfig_iff, Finset.card_map, Finset.mem_map,
    Equiv.toEmbedding_apply, forall_exists_index, and_imp]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h _ l₁ hl₁ e₁ _ l₂ hl₂ e₂ hne ↦ ?_⟩
    · obtain ⟨p, h1, h2⟩ := h _ l₁ hl₁ rfl _ l₂ hl₂ rfl (e.lineEquiv.injective.ne hne)
      exact ⟨e.pointEquiv.symm p, e.mem_lineEquiv_iff.mp h1, e.mem_lineEquiv_iff.mp h2⟩
    · subst e₁ e₂
      obtain ⟨p, h1, h2⟩ := h l₁ hl₁ l₂ hl₂ (fun heq ↦ hne (congrArg e.lineEquiv heq))
      exact ⟨e.pointEquiv p, e.mem_iff.mpr h1, e.mem_iff.mpr h2⟩
  · refine ⟨fun h l₁ hl₁ l₂ hl₂ l₃ hl₃ h₁₂ h₁₃ h₂₃ ⟨p, h1, h2, h3⟩ ↦ ?_,
      fun h _ l₁ hl₁ e₁ _ l₂ hl₂ e₂ _ l₃ hl₃ e₃ h₁₂ h₁₃ h₂₃ ⟨p, h1, h2, h3⟩ ↦ ?_⟩
    · exact h _ l₁ hl₁ rfl _ l₂ hl₂ rfl _ l₃ hl₃ rfl (e.lineEquiv.injective.ne h₁₂)
        (e.lineEquiv.injective.ne h₁₃) (e.lineEquiv.injective.ne h₂₃)
        ⟨e.pointEquiv p, e.mem_iff.mpr h1, e.mem_iff.mpr h2, e.mem_iff.mpr h3⟩
    · subst e₁ e₂ e₃
      exact h l₁ hl₁ l₂ hl₂ l₃ hl₃ (fun heq ↦ h₁₂ (congrArg e.lineEquiv heq))
        (fun heq ↦ h₁₃ (congrArg e.lineEquiv heq)) (fun heq ↦ h₂₃ (congrArg e.lineEquiv heq))
        ⟨e.pointEquiv.symm p, e.mem_lineEquiv_iff.mp h1, e.mem_lineEquiv_iff.mp h2,
          e.mem_lineEquiv_iff.mp h3⟩

/-- Incidence isomorphisms preserve and reflect $s$-fans. -/
lemma Iso.isFan_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) (s : ℕ) (F : Finset L₁) :
    IsFan P₂ s (F.map e.lineEquiv.toEmbedding) ↔ IsFan P₁ s F := by
  simp only [Configuration.isFan_iff, Finset.card_map, Finset.mem_map, Equiv.toEmbedding_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h _ ⟨l₁, hl₁, e₁⟩ _ ⟨l₂, hl₂, e₂⟩ hne ↦ ?_⟩
    · obtain ⟨p, h1, h2⟩ := h _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ (e.lineEquiv.injective.ne hne)
      exact ⟨e.pointEquiv.symm p, e.mem_lineEquiv_iff.mp h1, e.mem_lineEquiv_iff.mp h2⟩
    · subst e₁ e₂
      obtain ⟨p, h1, h2⟩ := h l₁ hl₁ l₂ hl₂ (fun heq ↦ hne (congrArg e.lineEquiv heq))
      exact ⟨e.pointEquiv p, e.mem_iff.mpr h1, e.mem_iff.mpr h2⟩
  · refine ⟨fun ⟨_, ⟨l₀, hl₀, rfl⟩, p, hp₀, hp⟩ ↦ ?_, fun ⟨l₀, hl₀, p, hp₀, hp⟩ ↦ ?_⟩
    · exact ⟨l₀, hl₀, e.pointEquiv.symm p, mt e.mem_lineEquiv_iff.mpr hp₀,
        fun l hl hne ↦ e.mem_lineEquiv_iff.mp (hp _ ⟨l, hl, rfl⟩ (e.lineEquiv.injective.ne hne))⟩
    · exact ⟨e.lineEquiv l₀, ⟨l₀, hl₀, rfl⟩, e.pointEquiv p, mt e.mem_iff.mp hp₀,
        fun _ ⟨l, hl, e'⟩ hne ↦ by
          subst e'; exact e.mem_iff.mpr (hp l hl (fun heq ↦ hne (congrArg e.lineEquiv heq)))⟩

/-- In a partial linear space, every $s$-fan with $s \ge 4$ has a unique point of concurrency. -/
theorem IsFan.existsUnique_center {P L : Type*} [Membership P L] [PartialLinear P L]
    {s : ℕ} {F : Finset L} (hF : IsFan P s F) (hs : 4 ≤ s) :
    ∃! p : P, ∃ l₀ ∈ F, p ∉ l₀ ∧ ∀ l ∈ F, l ≠ l₀ → p ∈ l := by
  classical
  obtain ⟨_, hcard, _, l₀, hl₀, p, hp₀, hp⟩ := hF
  refine ⟨p, ⟨l₀, hl₀, hp₀, hp⟩, fun q ⟨l₁, hl₁, _, hq⟩ ↦ ?_⟩
  have hcard_rem : 1 < ((F.erase l₀).erase l₁).card := by
    have h1 : (F.erase l₀).card = s - 1 := by rw [Finset.card_erase_of_mem hl₀, hcard]
    have h2 : (F.erase l₀).card - 1 ≤ ((F.erase l₀).erase l₁).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨m₁, hm₁, m₂, hm₂, hmne⟩ := Finset.one_lt_card.mp hcard_rem
  have hm₁F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm₁)
  have hm₂F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm₂)
  exact PartialLinear.eq_of_ne_line hmne (hq m₁ hm₁F (Finset.ne_of_mem_erase hm₁))
    (hp m₁ hm₁F (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm₁)))
    (hq m₂ hm₂F (Finset.ne_of_mem_erase hm₂))
    (hp m₂ hm₂F (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm₂)))

private lemma not_concurrent_triple_extract {P L : Type*} [Membership P L]
    (hONan : ∀ C : Finset L, ¬ IsONanConfig P C) {C : Finset L} (hC : C.card = 4)
    (hinter : ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) :
    ∃ l₁ ∈ C, ∃ l₂ ∈ C, ∃ l₃ ∈ C,
      l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ := by
  by_contra hno
  exact hONan C ⟨hC, hinter, fun l₁ hl₁ l₂ hl₂ l₃ hl₃ h₁₂ h₁₃ h₂₃ hcon ↦
    hno ⟨l₁, hl₁, l₂, hl₂, l₃, hl₃, h₁₂, h₁₃, h₂₃, hcon⟩⟩

private lemma not_three_subset_pair {L : Type*} [DecidableEq L] {m₁ m₂ m₃ u v : L}
    (h₁₂ : m₁ ≠ m₂) (h₁₃ : m₁ ≠ m₃) (h₂₃ : m₂ ≠ m₃)
    (hsub : ({m₁, m₂, m₃} : Finset L) ⊆ {u, v}) : False := by
  have hc3 : ({m₁, m₂, m₃} : Finset L).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
  have hle := (hc3 ▸ Finset.card_le_card hsub).trans Finset.card_le_two; omega

private lemma mem_three_of_subset_four {L : Type*} [DecidableEq L] {m₁ m₂ m₃ a b l₀ l : L}
    (h₁₂ : m₁ ≠ m₂) (h₁₃ : m₁ ≠ m₃) (h₂₃ : m₂ ≠ m₃)
    (hsub : ({m₁, m₂, m₃} : Finset L) ⊆ {a, b, l₀, l})
    {P : Type*} [Membership P L] [PartialLinear P L] {p q r : P} (hab : a ≠ b) (hll : l₀ ≠ l)
    (hpa : p ∈ a) (hpb : p ∈ b) (hp₀ : p ∉ l₀) (hpl : p ∉ l) (hq₀ : q ∈ l₀) (hql : q ∈ l)
    (hrM : ∀ x ∈ ({m₁, m₂, m₃} : Finset L), r ∈ x) : q ∈ a ∨ q ∈ b := by
  have hMsub : ∀ x ∈ ({m₁, m₂, m₃} : Finset L), x = a ∨ x = b ∨ x = l₀ ∨ x = l := fun x hx ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hsub hx
  have hr_not_ab : ¬ (r ∈ a ∧ r ∈ b) := fun ⟨hra, hrb⟩ ↦ by
    have hrp : r = p := PartialLinear.eq_of_ne_line hab hra hpa hrb hpb
    refine not_three_subset_pair h₁₂ h₁₃ h₂₃ (u := a) (v := b) fun x hx ↦ ?_
    rcases hMsub x hx with h | h | h | h <;>
      [simp [h]; simp [h]; exact absurd (h ▸ hrp ▸ hrM x hx) hp₀;
        exact absurd (h ▸ hrp ▸ hrM x hx) hpl]
  have hr_mem : ∀ z₁ : L, (∀ x ∈ ({m₁, m₂, m₃} : Finset L), x = a ∨ x = b ∨ x = z₁) → False := by
    intro z₁ hz
    have ha_in : r ∈ a := by
      by_contra ha
      refine not_three_subset_pair h₁₂ h₁₃ h₂₃ (u := b) (v := z₁) fun x hx ↦ ?_
      rcases hz x hx with h | h | h
      · exact absurd (h ▸ hrM x hx) ha
      · simp [h]
      · simp [h]
    have hb_in : r ∈ b := by
      by_contra hb
      refine not_three_subset_pair h₁₂ h₁₃ h₂₃ (u := a) (v := z₁) fun x hx ↦ ?_
      rcases hz x hx with h | h | h
      · simp [h]
      · exact absurd (h ▸ hrM x hx) hb
      · simp [h]
    exact hr_not_ab ⟨ha_in, hb_in⟩
  have hrl₀ : r ∈ l₀ := by
    by_contra h0; exact hr_mem l fun x hx ↦ by
      rcases hMsub x hx with h | h | h | h <;>
        [exact Or.inl h; exact Or.inr (Or.inl h); exact absurd (h ▸ hrM x hx) h0;
          exact Or.inr (Or.inr h)]
  have hrll : r ∈ l := by
    by_contra hl; exact hr_mem l₀ fun x hx ↦ by
      rcases hMsub x hx with h | h | h | h <;>
        [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h);
          exact absurd (h ▸ hrM x hx) hl]
  have hrq : r = q := PartialLinear.eq_of_ne_line hll hrl₀ hq₀ hrll hql
  by_contra hq_no; push Not at hq_no
  refine not_three_subset_pair h₁₂ h₁₃ h₂₃ (u := l₀) (v := l) fun x hx ↦ ?_
  rcases hMsub x hx with h | h | h | h <;>
    [exact absurd (h ▸ hrq ▸ hrM x hx) hq_no.1; exact absurd (h ▸ hrq ▸ hrM x hx) hq_no.2;
      simp [h]; simp [h]]

/-- **Concurrent-or-fan dichotomy**: in an O'Nan-free partial linear configuration `(P, L)`, any
family `F` of `s ≥ 3` pairwise intersecting lines is either concurrent at a single point of `P` or
forms an $s$-fan. -/
theorem concurrent_or_isFan_of_not_isONanConfig {P L : Type*} [Membership P L] [PartialLinear P L]
    (hONan : ∀ C : Finset L, ¬ IsONanConfig P C) {s : ℕ} (hs : 3 ≤ s) {F : Finset L}
    (hcard : F.card = s) (hinter : ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) :
    (∃ p : P, ∀ l ∈ F, p ∈ l) ∨ IsFan P s F := by
  classical
  by_cases hconc : ∃ p : P, ∀ l ∈ F, p ∈ l
  · exact Or.inl hconc
  refine Or.inr ⟨hs, hcard, hinter, ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs4
  · obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    obtain ⟨l₁, l₂, hl₁₂, heq⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hl₀, hcard])
    obtain ⟨p, hp₁, hp₂⟩ := hinter l₁
      (Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_self l₁ {l₂}))
      l₂ (Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l₂)))
      hl₁₂
    have hp_rem : ∀ l ∈ F, l ≠ l₀ → p ∈ l := fun l hl hl0 ↦ by
      have hl' : l ∈ ({l₁, l₂} : Finset L) := heq ▸ Finset.mem_erase.mpr ⟨hl0, hl⟩
      rcases Finset.mem_insert.mp hl' with rfl | hl' <;>
        [exact hp₁; exact (Finset.mem_singleton.mp hl') ▸ hp₂]
    exact ⟨l₀, hl₀, p, fun hp₀ ↦ hconc ⟨p, fun l hl ↦
      if hl0 : l = l₀ then hl0 ▸ hp₀ else hp_rem l hl hl0⟩, hp_rem⟩
  · obtain ⟨C, hCF, hCcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ F.card)
    obtain ⟨l₁, hl₁C, l₂, hl₂C, l₃, hl₃C, h₁₂, h₁₃, h₂₃, p, hp₁, hp₂, hp₃⟩ :=
      not_concurrent_triple_extract hONan hCcard (fun x hx y hy ↦ hinter x (hCF hx) y (hCF hy))
    have hex_miss : ∃ l₀ ∈ F, p ∉ l₀ := by by_contra hall; push Not at hall; exact hconc ⟨p, hall⟩
    obtain ⟨l₀, hl₀F, hp₀⟩ := hex_miss
    refine ⟨l₀, hl₀F, p, hp₀, fun l hlF hll₀ ↦ ?_⟩
    by_contra hpl
    obtain ⟨q, hql₀, hql⟩ := hinter l₀ hl₀F l hlF hll₀.symm
    have hfour_mem : ∀ a b : L, a ∈ F → b ∈ F → a ≠ b → p ∈ a → p ∈ b → q ∈ a ∨ q ∈ b := by
      intro a b haF hbF hab hpa hpb
      let D : Finset L := {a, b, l₀, l}
      have hDcard : D.card = 4 := by
        have hal₀ : a ≠ l₀ := fun h ↦ hp₀ (h ▸ hpa)
        have hal : a ≠ l := fun h ↦ hpl (h ▸ hpa)
        have hbl₀ : b ≠ l₀ := fun h ↦ hp₀ (h ▸ hpb)
        have hbl : b ≠ l := fun h ↦ hpl (h ▸ hpb)
        rw [Finset.card_insert_of_notMem (by simp [hab, hal₀, hal]),
          Finset.card_insert_of_notMem (by simp [hbl₀, hbl]), Finset.card_pair hll₀.symm]
      have hDsub : D ⊆ F := fun x hx ↦ by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, hm₁₂, hm₁₃, hm₂₃, r, hr₁, hr₂, hr₃⟩ :=
        not_concurrent_triple_extract hONan hDcard
          (fun x hx y hy ↦ hinter x (hDsub hx) y (hDsub hy))
      refine mem_three_of_subset_four hm₁₂ hm₁₃ hm₂₃ (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption) hab hll₀.symm hpa hpb hp₀ hpl hql₀ hql
        fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
    rcases hfour_mem l₁ l₂ (hCF hl₁C) (hCF hl₂C) h₁₂ hp₁ hp₂ with hq₁ | hq₂
    · rcases hfour_mem l₂ l₃ (hCF hl₂C) (hCF hl₃C) h₂₃ hp₂ hp₃ with hq₂ | hq₃
      · exact hp₀ ((PartialLinear.eq_of_ne_line h₁₂ hq₁ hp₁ hq₂ hp₂) ▸ hql₀)
      · exact hp₀ ((PartialLinear.eq_of_ne_line h₁₃ hq₁ hp₁ hq₃ hp₃) ▸ hql₀)
    · rcases hfour_mem l₁ l₃ (hCF hl₁C) (hCF hl₃C) h₁₃ hp₁ hp₃ with hq₁ | hq₃
      · exact hp₀ ((PartialLinear.eq_of_ne_line h₁₂ hq₁ hp₁ hq₂ hp₂) ▸ hql₀)
      · exact hp₀ ((PartialLinear.eq_of_ne_line h₂₃ hq₂ hp₂ hq₃ hp₃) ▸ hql₀)

end ONanAndFans

/-! ### 2. Subconfiguration and Trace-Line Restrictions -/

section InjectiveTransport

/-- Partial linearity pulls back along any pair of injective point and line maps preserving and
reflecting incidence. -/
theorem PartialLinear.of_injective {P' L' P L : Type*} [Membership P' L'] [Membership P L]
    [PartialLinear P L] (fP : P' → P) (fL : L' → L)
    (hfP : Function.Injective fP) (hfL : Function.Injective fL)
    (hmem : ∀ {p : P'} {l : L'}, p ∈ l ↔ fP p ∈ fL l) : PartialLinear P' L' where
  eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂ :=
    (PartialLinear.eq_or_eq (hmem.mp h₁₁) (hmem.mp h₂₁) (hmem.mp h₁₂) (hmem.mp h₂₂)).imp
      (fun hp ↦ hfP hp) (fun hl ↦ hfL hl)

/-- Under an injective incidence-preserving/reflecting embedding into an O'Nan-free partial linear
configuration, the source configuration is also O'Nan-free. -/
theorem not_isONanConfig_of_injective {P' L' P L : Type*} [Membership P' L'] [Membership P L]
    [PartialLinear P L] (hONan : ∀ C : Finset L, ¬ IsONanConfig P C)
    (fP : P' → P) (fL : L' → L) (hfL : Function.Injective fL)
    (hmem : ∀ {p : P'} {l : L'}, p ∈ l ↔ fP p ∈ fL l) (C' : Finset L') :
    ¬ IsONanConfig P' C' := by
  rintro ⟨hcard, hinter, hno3⟩
  let C : Finset L := C'.map ⟨fL, hfL⟩
  have hCinter : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → ∃ p : P, p ∈ m₁ ∧ p ∈ m₂ := by
    rintro _ hm₁ _ hm₂ hne
    rcases Finset.mem_map.mp hm₁ with ⟨l₁, hl₁, rfl⟩
    rcases Finset.mem_map.mp hm₂ with ⟨l₂, hl₂, rfl⟩
    obtain ⟨p', hp'₁, hp'₂⟩ := hinter l₁ hl₁ l₂ hl₂ (fun h ↦ hne (congrArg fL h))
    exact ⟨fP p', hmem.mp hp'₁, hmem.mp hp'₂⟩
  obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, hm₁₂, hm₁₃, hm₂₃, p, hp₁, hp₂, hp₃⟩ :=
    not_concurrent_triple_extract hONan (by simp [C, hcard]) hCinter
  rcases Finset.mem_map.mp hm₁ with ⟨l₁, hl₁, rfl⟩
  rcases Finset.mem_map.mp hm₂ with ⟨l₂, hl₂, rfl⟩
  rcases Finset.mem_map.mp hm₃ with ⟨l₃, hl₃, rfl⟩
  have hl₁₂ : l₁ ≠ l₂ := fun h ↦ hm₁₂ (congrArg fL h)
  obtain ⟨q, hq₁, hq₂⟩ := hinter l₁ hl₁ l₂ hl₂ hl₁₂
  have hpq : p = fP q := PartialLinear.eq_of_ne_line hm₁₂ hp₁ (hmem.mp hq₁) hp₂ (hmem.mp hq₂)
  exact hno3 l₁ hl₁ l₂ hl₂ l₃ hl₃ hl₁₂ (fun h ↦ hm₁₃ (congrArg fL h))
    (fun h ↦ hm₂₃ (congrArg fL h)) ⟨q, hq₁, hq₂, hmem.mpr (hpq ▸ hp₃)⟩

/-- Any configuration embedding injectively into an O'Nan-free partial linear configuration
satisfies the concurrent-or-fan dichotomy. -/
theorem concurrent_or_isFan_of_injective {P' L' P L : Type*} [Membership P' L'] [Membership P L]
    [PartialLinear P L] (hONan : ∀ C : Finset L, ¬ IsONanConfig P C)
    (fP : P' → P) (fL : L' → L) (hfP : Function.Injective fP) (hfL : Function.Injective fL)
    (hmem : ∀ {p : P'} {l : L'}, p ∈ l ↔ fP p ∈ fL l) {s : ℕ} (hs : 3 ≤ s) {F : Finset L'}
    (hcard : F.card = s) (hinter : ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P', p ∈ l₁ ∧ p ∈ l₂) :
    (∃ p : P', ∀ l ∈ F, p ∈ l) ∨ IsFan P' s F :=
  have _ : PartialLinear P' L' := PartialLinear.of_injective fP fL hfP hfL hmem
  concurrent_or_isFan_of_not_isONanConfig
    (not_isONanConfig_of_injective hONan fP fL hfL hmem) hs hcard hinter

end InjectiveTransport

/-- Trace of a line `l : L` on a finite point subset `P_sub : Finset P`. -/
noncomputable def traceLine {P L : Type*} [Membership P L] (P_sub : Finset P) (l : L) :
    Finset P := by classical exact P_sub.filter (· ∈ l)

/-- Definitional unfolding of `Configuration.traceLine`. -/
lemma traceLine_def {P L : Type*} [Membership P L] (P_sub : Finset P) (l : L) :
    traceLine P_sub l = @Finset.filter P (· ∈ l) (Classical.decPred _) P_sub := rfl

/-- Membership in `Configuration.traceLine P_sub l` reduces to membership in `P_sub` and
incidence with `l`. -/
@[simp, grind =] lemma mem_traceLine_iff {P L : Type*} [Membership P L] {q : P}
    {P_sub : Finset P} {l : L} : q ∈ traceLine P_sub l ↔ q ∈ P_sub ∧ q ∈ l := by
  classical simp [traceLine_def]

/-- Every trace line `traceLine P_sub l` is a subset of `P_sub`. -/
lemma traceLine_subset {P L : Type*} [Membership P L] (P_sub : Finset P) (l : L) :
    traceLine P_sub l ⊆ P_sub := fun _ hq ↦ (mem_traceLine_iff.mp hq).1

/-- In a partial linear space, `l ↦ traceLine P_sub l` is injective on lines meeting `P_sub`
in at least `2` points. -/
theorem traceLine_injOn {P L : Type*} [Membership P L] [PartialLinear P L]
    {P_sub : Finset P} {L₀ : Set L} (h2 : ∀ l ∈ L₀, 2 ≤ (traceLine P_sub l).card) :
    Set.InjOn (traceLine P_sub) L₀ := fun l₁ hl₁ l₂ hl₂ heq ↦ by
  have hlt : 1 < (traceLine P_sub l₁).card := by have := h2 l₁ hl₁; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hlt
  exact PartialLinear.eq_of_ne_point hne (mem_traceLine_iff.mp hp₁).2
    (mem_traceLine_iff.mp hp₂).2 (mem_traceLine_iff.mp (heq ▸ hp₁)).2
    (mem_traceLine_iff.mp (heq ▸ hp₂)).2

/-- In a partial linear space, if every line meets `P_sub` in at least `2` points, then
`l ↦ traceLine P_sub l` is injective on all of `L`. -/
theorem traceLine_injective {P L : Type*} [Membership P L] [PartialLinear P L]
    {P_sub : Finset P} (h2 : ∀ l : L, 2 ≤ (traceLine P_sub l).card) :
    Function.Injective (traceLine (L := L) P_sub) :=
  Set.injOn_univ.mp (traceLine_injOn (L₀ := Set.univ) fun l _ ↦ h2 l)

/-- If every line in `L₀ : Finset L` meets `P_sub` in at least `2` points, the image
`L₀.image (traceLine P_sub)` has the same cardinality as `L₀`. -/
theorem card_image_traceLine {P L : Type*} [Membership P L] [PartialLinear P L]
    [DecidableEq P] {P_sub : Finset P} {L₀ : Finset L}
    (h2 : ∀ l ∈ L₀, 2 ≤ (traceLine P_sub l).card) :
    (L₀.image (traceLine P_sub)).card = L₀.card :=
  Finset.card_image_of_injOn (traceLine_injOn h2)

namespace Subconfig

/-- Partial linearity restricts to any subconfiguration `(P₀, L₀)`. -/
theorem partialLinear_subtype {P L : Type*} [Membership P L] [PartialLinear P L]
    (P₀ : Set P) (L₀ : Set L) [Membership P₀ L₀]
    (hmem : ∀ {p : P₀} {l : L₀}, p ∈ l ↔ p.val ∈ l.val) : PartialLinear P₀ L₀ :=
  PartialLinear.of_injective Subtype.val Subtype.val Subtype.coe_injective Subtype.coe_injective
    hmem

/-- O'Nan-freeness restricts to any subconfiguration `(P₀, L₀)` of an O'Nan-free partial linear
configuration. -/
theorem not_isONanConfig_subtype {P L : Type*} [Membership P L] [PartialLinear P L]
    (hONan : ∀ C : Finset L, ¬ IsONanConfig P C) (P₀ : Set P) (L₀ : Set L) [Membership P₀ L₀]
    (hmem : ∀ {p : P₀} {l : L₀}, p ∈ l ↔ p.val ∈ l.val) (C : Finset L₀) :
    ¬ IsONanConfig P₀ C :=
  not_isONanConfig_of_injective hONan Subtype.val Subtype.val Subtype.coe_injective hmem C

/-- Concurrent-or-fan dichotomy on any subconfiguration `(P₀, L₀)` of an O'Nan-free partial linear
configuration. -/
theorem concurrent_or_isFan_subtype {P L : Type*} [Membership P L] [PartialLinear P L]
    (hONan : ∀ C : Finset L, ¬ IsONanConfig P C) (P₀ : Set P) (L₀ : Set L) [Membership P₀ L₀]
    (hmem : ∀ {p : P₀} {l : L₀}, p ∈ l ↔ p.val ∈ l.val) {s : ℕ} (hs : 3 ≤ s) {F : Finset L₀}
    (hcard : F.card = s) (hinter : ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P₀, p ∈ l₁ ∧ p ∈ l₂) :
    (∃ p : P₀, ∀ l ∈ F, p ∈ l) ∨ IsFan P₀ s F :=
  concurrent_or_isFan_of_injective hONan Subtype.val Subtype.val Subtype.coe_injective
    Subtype.coe_injective hmem hs hcard hinter

private lemma exists_inj_of_trace {P L : Type*} [Membership P L]
    (P_sub : Finset P) (S : Set (Finset P)) [Membership P_sub S]
    (hmem : ∀ {p : P_sub} {s : S}, p ∈ s ↔ p.val ∈ s.val)
    (htrace : ∀ s ∈ S, ∃ l : L, s = traceLine P_sub l) :
    ∃ fL : S → L, Function.Injective fL ∧ ∀ {p : P_sub} {s : S}, p ∈ s ↔ p.val ∈ fL s := by
  classical
  refine ⟨fun s ↦ Classical.choose
      (htrace s.val s.property), fun s₁ s₂ heq ↦ Subtype.ext ?_, fun {p s} ↦ ?_⟩
  · exact (Classical.choose_spec (htrace s₁.val s₁.property)).trans
      ((congrArg (traceLine P_sub) heq).trans (Classical.choose_spec
          (htrace s₂.val s₂.property)).symm)
  · rw [hmem, Classical.choose_spec
      (htrace s.val s.property), mem_traceLine_iff, and_iff_right p.property]

/-- Partial linearity for a `Finset P`-based family `S : Set (Finset P)` of trace lines on
`P_sub : Finset P`. -/
theorem partialLinear_trace {P L : Type*} [Membership P L] [PartialLinear P L]
    (P_sub : Finset P) (S : Set (Finset P)) [Membership P_sub S]
    (hmem : ∀ {p : P_sub} {s : S}, p ∈ s ↔ p.val ∈ s.val)
    (htrace : ∀ s ∈ S, ∃ l : L, s = traceLine P_sub l) : PartialLinear P_sub S :=
  let ⟨fL, hfL, hmemL⟩ := exists_inj_of_trace P_sub S hmem htrace
  PartialLinear.of_injective Subtype.val fL Subtype.coe_injective hfL hmemL

/-- O'Nan-freeness for a `Finset P`-based family `S : Set (Finset P)` of trace lines on `P_sub`
induced from an O'Nan-free partial linear configuration. -/
theorem not_isONanConfig_trace {P L : Type*} [Membership P L] [PartialLinear P L]
    (hONan : ∀ C : Finset L, ¬ IsONanConfig P C) (P_sub : Finset P) (S : Set (Finset P))
    [Membership P_sub S] (hmem : ∀ {p : P_sub} {s : S}, p ∈ s ↔ p.val ∈ s.val)
    (htrace : ∀ s ∈ S, ∃ l : L, s = traceLine P_sub l) (C : Finset S) : ¬ IsONanConfig P_sub C :=
  let ⟨fL, hfL, hmemL⟩ := exists_inj_of_trace P_sub S hmem htrace
  not_isONanConfig_of_injective hONan Subtype.val fL hfL hmemL C

/-- Concurrent-or-fan dichotomy for a `Finset P`-based trace-line space `(P_sub, S)`. -/
theorem concurrent_or_isFan_trace {P L : Type*} [Membership P L] [PartialLinear P L]
    (hONan : ∀ C : Finset L, ¬ IsONanConfig P C) (P_sub : Finset P) (S : Set (Finset P))
    [Membership P_sub S] (hmem : ∀ {p : P_sub} {s : S}, p ∈ s ↔ p.val ∈ s.val)
    (htrace : ∀ s ∈ S, ∃ l : L, s = traceLine P_sub l) {s : ℕ} (hs : 3 ≤ s) {F : Finset S}
    (hcard : F.card = s) (hinter : ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P_sub, p ∈ l₁ ∧ p ∈ l₂) :
    (∃ p : P_sub, ∀ l ∈ F, p ∈ l) ∨ IsFan P_sub s F :=
  have _ : PartialLinear P_sub S := partialLinear_trace P_sub S hmem htrace
  concurrent_or_isFan_of_not_isONanConfig
    (not_isONanConfig_trace hONan P_sub S hmem htrace) hs hcard hinter

private lemma mem_image_traceLine_spec {P L : Type*} [Membership P L] [DecidableEq P]
    {P_sub : Finset P} {L₀ : Finset L} :
    ∀ s ∈ (L₀.image (traceLine P_sub) : Set (Finset P)), ∃ l : L, s = traceLine P_sub l :=
  fun _ hs ↦ let ⟨l, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs); ⟨l, h.symm⟩

/-- Partial linearity for the `Finset P`-based trace-line space `L₀.image (traceLine P_sub)`. -/
theorem partialLinear_image_traceLine {P L : Type*} [Membership P L] [PartialLinear P L]
    [DecidableEq P] (P_sub : Finset P) (L₀ : Finset L)
    [Membership P_sub (L₀.image (traceLine P_sub) : Set (Finset P))]
    (hmem : ∀ {p : P_sub} {s : (L₀.image (traceLine P_sub) : Set (Finset P))},
      p ∈ s ↔ p.val ∈ s.val) :
    PartialLinear P_sub (L₀.image (traceLine P_sub) : Set (Finset P)) :=
  partialLinear_trace P_sub _ hmem mem_image_traceLine_spec

/-- O'Nan-freeness for the `Finset P`-based trace-line space `L₀.image (traceLine P_sub)`. -/
theorem not_isONanConfig_image_traceLine {P L : Type*} [Membership P L] [PartialLinear P L]
    [DecidableEq P] (hONan : ∀ C : Finset L, ¬ IsONanConfig P C)
    (P_sub : Finset P) (L₀ : Finset L)
    [Membership P_sub (L₀.image (traceLine P_sub) : Set (Finset P))]
    (hmem : ∀ {p : P_sub} {s : (L₀.image (traceLine P_sub) : Set (Finset P))},
      p ∈ s ↔ p.val ∈ s.val)
    (C : Finset (L₀.image (traceLine P_sub) : Set (Finset P))) :
    ¬ IsONanConfig P_sub C :=
  not_isONanConfig_trace hONan P_sub _ hmem mem_image_traceLine_spec C

/-- Concurrent-or-fan dichotomy for `L₀.image (traceLine P_sub)`. -/
theorem concurrent_or_isFan_image_traceLine {P L : Type*} [Membership P L] [PartialLinear P L]
    [DecidableEq P] (hONan : ∀ C : Finset L, ¬ IsONanConfig P C)
    (P_sub : Finset P) (L₀ : Finset L)
    [Membership P_sub (L₀.image (traceLine P_sub) : Set (Finset P))]
    (hmem : ∀ {p : P_sub} {s : (L₀.image (traceLine P_sub) : Set (Finset P))},
      p ∈ s ↔ p.val ∈ s.val)
    {s : ℕ} (hs : 3 ≤ s) {F : Finset (L₀.image (traceLine P_sub) : Set (Finset P))}
    (hcard : F.card = s)
    (hinter : ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P_sub, p ∈ l₁ ∧ p ∈ l₂) :
    (∃ p : P_sub, ∀ l ∈ F, p ∈ l) ∨ IsFan P_sub s F :=
  concurrent_or_isFan_trace hONan P_sub _ hmem mem_image_traceLine_spec hs hcard hinter

end Subconfig

/-! ### 3. Hermitian Form and Hermitian Polarity on $\mathrm{PG}(2, E)$ -/

section HermitianForm

variable {E : Type*} [Field E] (σ : E →+* E)

/-- Standard $\sigma$-Hermitian sesquilinear form $\sum_{i=0}^2 u_i \sigma(v_i)$ on `Fin 3 → E`. -/
def hermitianForm (u v : Fin 3 → E) : E := ∑ i : Fin 3, u i * σ (v i)

/-- Definitional unfolding of `Configuration.hermitianForm`. -/
lemma hermitianForm_def (u v : Fin 3 → E) :
    hermitianForm σ u v = ∑ i : Fin 3, u i * σ (v i) := rfl

/-- Coordinate expansion of `Configuration.hermitianForm`. -/
lemma hermitianForm_apply (u v : Fin 3 → E) :
    hermitianForm σ u v = u 0 * σ (v 0) + u 1 * σ (v 1) + u 2 * σ (v 2) := by
  simp [hermitianForm_def, Fin.sum_univ_three, add_assoc]

/-- `Configuration.hermitianForm` expressed as a dot product `u ⬝ᵥ (σ ∘ v)`. -/
lemma hermitianForm_eq_dotProduct (u v : Fin 3 → E) : hermitianForm σ u v = u ⬝ᵥ (σ ∘ v) := rfl

/-- Left zero evaluation of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_zero_left (v : Fin 3 → E) : hermitianForm σ 0 v = 0 := by
  simp [hermitianForm_def]

/-- Right zero evaluation of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_zero_right (u : Fin 3 → E) : hermitianForm σ u 0 = 0 := by
  simp [hermitianForm_def]

/-- Left additivity of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_add_left (u₁ u₂ v : Fin 3 → E) :
    hermitianForm σ (u₁ + u₂) v = hermitianForm σ u₁ v + hermitianForm σ u₂ v := by
  simp [hermitianForm_def, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_add_right (u v₁ v₂ : Fin 3 → E) :
    hermitianForm σ u (v₁ + v₂) = hermitianForm σ u v₁ + hermitianForm σ u v₂ := by
  simp [hermitianForm_def, mul_add, Finset.sum_add_distrib]

/-- Left homogeneity of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_smul_left (c : E) (u v : Fin 3 → E) :
    hermitianForm σ (c • u) v = c * hermitianForm σ u v := by
  simp [hermitianForm_def, Finset.mul_sum, mul_assoc]

/-- Right $\sigma$-semilinearity of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_smul_right (c : E) (u v : Fin 3 → E) :
    hermitianForm σ u (c • v) = σ c * hermitianForm σ u v := by
  simp only [hermitianForm_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left negation of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_neg_left (u v : Fin 3 → E) :
    hermitianForm σ (-u) v = -hermitianForm σ u v := by
  simpa using hermitianForm_smul_left σ (-1) u v

/-- Right negation of `Configuration.hermitianForm`. -/
@[simp, grind =] lemma hermitianForm_neg_right (u v : Fin 3 → E) :
    hermitianForm σ u (-v) = -hermitianForm σ u v := by
  simpa using hermitianForm_smul_right σ (-1) u v

/-- Left subtraction of `Configuration.hermitianForm`. -/
lemma hermitianForm_sub_left (u₁ u₂ v : Fin 3 → E) :
    hermitianForm σ (u₁ - u₂) v = hermitianForm σ u₁ v - hermitianForm σ u₂ v := by
  rw [sub_eq_add_neg, hermitianForm_add_left, hermitianForm_neg_left, ← sub_eq_add_neg]

/-- Right subtraction of `Configuration.hermitianForm`. -/
lemma hermitianForm_sub_right (u v₁ v₂ : Fin 3 → E) :
    hermitianForm σ u (v₁ - v₂) = hermitianForm σ u v₁ - hermitianForm σ u v₂ := by
  rw [sub_eq_add_neg, hermitianForm_add_right, hermitianForm_neg_right, ← sub_eq_add_neg]

/-- Conjugate symmetry of `Configuration.hermitianForm` for an involutive `σ`. -/
lemma hermitianForm_symm {σ : E →+* E} (hσ : Function.Involutive σ) (u v : Fin 3 → E) :
    hermitianForm σ v u = σ (hermitianForm σ u v) := by
  simp only [hermitianForm_def, map_sum, map_mul, hσ _]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Diagonal values `hermitianForm σ u u` lie in `σ.eqLocusField (RingHom.id E)`. -/
lemma hermitianForm_self_mem_eqLocusField {σ : E →+* E} (hσ : Function.Involutive σ)
    (u : Fin 3 → E) : hermitianForm σ u u ∈ σ.eqLocusField (RingHom.id E) := by
  rw [RingHom.mem_eqLocusField, ← hermitianForm_symm hσ u u, RingHom.id_apply]

/-- Right nondegeneracy of `Configuration.hermitianForm`. -/
theorem eq_zero_of_forall_hermitianForm_eq_zero {u : Fin 3 → E}
    (h : ∀ v : Fin 3 → E, hermitianForm σ u v = 0) : u = 0 := by
  classical ext i; have hi := h (Pi.single i 1); simp only [hermitianForm_def] at hi
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hmem ↦ absurd (Finset.mem_univ i) hmem), Pi.single_eq_same, map_one, mul_one] at hi
  exact hi

/-- Left nondegeneracy of `Configuration.hermitianForm`. -/
theorem eq_zero_of_forall_hermitianForm_left_eq_zero {u : Fin 3 → E}
    (h : ∀ v : Fin 3 → E, hermitianForm σ v u = 0) : u = 0 := by
  classical ext i; have hi := h (Pi.single i 1); simp only [hermitianForm_def] at hi
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hmem ↦ absurd (Finset.mem_univ i) hmem), Pi.single_eq_same, one_mul] at hi
  exact (map_eq_zero_iff σ σ.injective).mp hi

end HermitianForm

section HermitianPolarity

/-- The Hermitian correlation/polarity `π` on `PG(2, E)` sending `[v]` to `[σ ∘ v]`. -/
def hermitianPolarity {E : Type*} [Field E] [Finite E] (σ : E →+* E)
    [hσ : FiniteField.IsQuadraticInvolution σ] :
    Iso (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E))
      (Dual (ℙ E (Fin 3 → E))) (Dual (ℙ E (Fin 3 → E))) :=
  let conjLin : (Fin 3 → E) →ₛₗ[σ] (Fin 3 → E) :=
    ⟨⟨fun v ↦ σ ∘ v, fun _ _ ↦ by ext i; simp⟩, fun _ _ ↦ by ext i; simp⟩
  let hconj_inj : Function.Injective conjLin :=
    fun _ _ h ↦ by ext i; exact σ.injective (congr_fun h i)
  let m : ℙ E (Fin 3 → E) → ℙ E (Fin 3 → E) := Projectivization.map conjLin hconj_inj
  let hm_inv : Function.Involutive m := fun p ↦ by
    induction p with | h v hv =>
    change Projectivization.map conjLin hconj_inj
      (Projectivization.map conjLin hconj_inj (Projectivization.mk E v hv)) = _
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by ext i; rw [one_smul]; exact (hσ.involutive (v i)).symm⟩
  let eqv : ℙ E (Fin 3 → E) ≃ ℙ E (Fin 3 → E) := ⟨m, m, hm_inv, hm_inv⟩
  { pointEquiv := eqv.trans Dual.toDual
    lineEquiv := eqv.trans Dual.toDual
    mem_iff' := fun {p l} ↦ by
      induction p with | h u hu => induction l with | h v hv =>
      have hnv : ∀ {x : Fin 3 → E}, x ≠ 0 → σ ∘ x ≠ 0 :=
        fun hx h ↦ hx (by ext i; exact σ.injective (by simpa using congr_fun h i))
      change Dual.toDual (m (Projectivization.mk E u hu)) ∈
          Dual.toDual (m (Projectivization.mk E v hv)) ↔
        Projectivization.mk E u hu ∈ Projectivization.mk E v hv
      rw [Dual.mem_toDual]
      change Projectivization.mk E (σ ∘ v) (hnv hv) ∈
          Projectivization.mk E (σ ∘ u) (hnv hu) ↔ _
      rw [ofField.mem_iff, ofField.mem_iff, Projectivization.orthogonal_mk,
        Projectivization.orthogonal_mk]
      have hdot : (σ ∘ v) ⬝ᵥ (σ ∘ u) = σ (u ⬝ᵥ v) := by
        simp [dotProduct, map_sum, map_mul, mul_comm]
      rw [hdot, map_eq_zero_iff σ σ.injective] }
section PolarityAPI
variable {E : Type*} [Field E] [Finite E] (σ : E →+* E) [hσ : FiniteField.IsQuadraticInvolution σ]
/-- Action of `hermitianPolarity.pointEquiv` on a projective point `Projectivization.mk E u hu`. -/
@[simp, grind =] lemma hermitianPolarity_pointEquiv_mk (u : Fin 3 → E) (hu : u ≠ 0) :
    Dual.ofDual ((hermitianPolarity σ).pointEquiv (Projectivization.mk E u hu)) =
      Projectivization.mk E (σ ∘ u)
        (fun h ↦ hu (by ext i; exact σ.injective (by simpa using congr_fun h i))) := rfl

/-- Action of `hermitianPolarity.lineEquiv` on a projective line `Projectivization.mk E v hv`. -/
@[simp, grind =] lemma hermitianPolarity_lineEquiv_mk (v : Fin 3 → E) (hv : v ≠ 0) :
    Dual.ofDual ((hermitianPolarity σ).lineEquiv (Projectivization.mk E v hv)) =
      Projectivization.mk E (σ ∘ v)
        (fun h ↦ hv (by ext i; exact σ.injective (by simpa using congr_fun h i))) := rfl

/-- `Configuration.hermitianPolarity` is an involutive polarity on `ℙ E (Fin 3 → E)`. -/
theorem isPolarity_hermitianPolarity : IsPolarity (hermitianPolarity σ) := by
  intro p; induction p with | h v hv =>
  have hp : (hermitianPolarity σ).pointEquiv (Projectivization.mk E v hv) =
      Projectivization.mk E (σ ∘ v)
        (fun h ↦ hv (by ext i; exact σ.injective (by simpa using congr_fun h i))) :=
    hermitianPolarity_pointEquiv_mk σ v hv
  have hl := hermitianPolarity_lineEquiv_mk σ (σ ∘ v)
    (fun h ↦ hv (by ext i; exact σ.injective (by simpa using congr_fun h i)))
  change Dual.ofDual ((hermitianPolarity σ).lineEquiv
    ((hermitianPolarity σ).pointEquiv (Projectivization.mk E v hv))) = _
  rw [hp, hl, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by ext i; rw [one_smul]; exact (hσ.involutive (v i)).symm⟩

/-- A projective point `[u]` is absolute for `hermitianPolarity σ` iff `hermitianForm σ u u = 0`. -/
lemma isAbsolutePoint_hermitianPolarity_mk_iff (u : Fin 3 → E) (hu : u ≠ 0) :
    IsAbsolutePoint (hermitianPolarity σ) (Projectivization.mk E u hu) ↔
      hermitianForm σ u u = 0 := by
  rw [isAbsolutePoint_iff, hermitianPolarity_pointEquiv_mk, ofField.mem_iff,
    Projectivization.orthogonal_mk, hermitianForm_eq_dotProduct]

/-- Coordinate power equation for absolute points of `hermitianPolarity σ`:
`u 0 ^ (q + 1) + u 1 ^ (q + 1) + u 2 ^ (q + 1) = 0`, where `q = |eqLocusField σ|`. -/
lemma isAbsolutePoint_hermitianPolarity_mk_iff_pow (u : Fin 3 → E) (hu : u ≠ 0) :
    IsAbsolutePoint (hermitianPolarity σ) (Projectivization.mk E u hu) ↔
      u 0 ^ (Nat.card (σ.eqLocusField (RingHom.id E)) + 1) +
        u 1 ^ (Nat.card (σ.eqLocusField (RingHom.id E)) + 1) +
        u 2 ^ (Nat.card (σ.eqLocusField (RingHom.id E)) + 1) = 0 := by
  rw [isAbsolutePoint_hermitianPolarity_mk_iff, hermitianForm_apply]
  simp_rw [FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := σ),
    ← pow_succ']

/-- A projective line `[v]` is absolute for `hermitianPolarity σ` iff `hermitianForm σ v v = 0`. -/
lemma isAbsoluteLine_hermitianPolarity_mk_iff (v : Fin 3 → E) (hv : v ≠ 0) :
    IsAbsoluteLine (hermitianPolarity σ) (Projectivization.mk E v hv) ↔
      hermitianForm σ v v = 0 := by
  rw [isAbsoluteLine_iff, hermitianPolarity_lineEquiv_mk, ofField.mem_iff,
    Projectivization.orthogonal_mk, dotProduct_comm, hermitianForm_eq_dotProduct]

end PolarityAPI

end HermitianPolarity

/-! ### 4. Classical Hermitian Unital $\mathcal{H}_q$ and Design Parameters -/

section HermitianUnital

/-- Point carrier of the classical Hermitian unital $\mathcal{H}_q$: absolute points of
`hermitianPolarity σ` in `ℙ E (Fin 3 → E)`. -/
abbrev HermitianUnitalPoint {E : Type*} [Field E] [Finite E] (σ : E →+* E)
    [FiniteField.IsQuadraticInvolution σ] : Type _ :=
  { p : ℙ E (Fin 3 → E) // IsAbsolutePoint (hermitianPolarity σ) p }

/-- Secant-line carrier of the classical Hermitian unital $\mathcal{H}_q$: non-absolute lines of
`hermitianPolarity σ` in `ℙ E (Fin 3 → E)`. -/
abbrev HermitianUnitalSecant {E : Type*} [Field E] [Finite E] (σ : E →+* E)
    [FiniteField.IsQuadraticInvolution σ] : Type _ :=
  { l : ℙ E (Fin 3 → E) // ¬ IsAbsoluteLine (hermitianPolarity σ) l }

/-- Incidence on the classical Hermitian unital `(HermitianUnitalPoint σ, HermitianUnitalSecant σ)`
inherited from `ℙ E (Fin 3 → E)`. -/
instance instMembershipHermitianUnital {E : Type*} [Field E] [Finite E] (σ : E →+* E)
    [FiniteField.IsQuadraticInvolution σ] :
    Membership (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) :=
  ⟨fun l p ↦ p.val ∈ l.val⟩

/-- Incidence in the classical Hermitian unital reduces to incidence in `ℙ E (Fin 3 → E)`. -/
@[simp, grind =] lemma mem_hermitianUnital_iff {E : Type*} [Field E] [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {p : HermitianUnitalPoint σ}
    {l : HermitianUnitalSecant σ} : p ∈ l ↔ p.val ∈ l.val := Iff.rfl

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E) [hσ : FiniteField.IsQuadraticInvolution σ]

/-- The classical Hermitian unital $\mathcal{H}_q$ is partial linear. -/
theorem partialLinear_hermitianUnital :
    PartialLinear (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) :=
  PartialLinear.of_injective Subtype.val Subtype.val Subtype.coe_injective Subtype.coe_injective
    mem_hermitianUnital_iff

private lemma hermitianForm_self_eq_zero_iff_relNorm (u : Fin 3 → E) :
    hermitianForm σ u u = 0 ↔
      σ.relNorm hσ.involutive (u 0) + σ.relNorm hσ.involutive (u 1) +
        σ.relNorm hσ.involutive (u 2) = 0 := by
  have h : hermitianForm σ u u =
      ((σ.relNorm hσ.involutive (u 0) + σ.relNorm hσ.involutive (u 1) +
        σ.relNorm hσ.involutive (u 2) : σ.eqLocusField (RingHom.id E)) : E) := by
    simp [hermitianForm_apply, RingHom.coe_relNorm_apply]
  rw [h, ZeroMemClass.coe_eq_zero]

private lemma snd_ne_zero_of_isotropic_fst_snd_zero {v : Fin 3 → E} (hv : v ≠ 0)
    (hiso : hermitianForm σ v v = 0) (hv2 : v 2 = 0) : v 1 ≠ 0 := by
  intro h1; rw [hermitianForm_self_eq_zero_iff_relNorm] at hiso
  have h0 : σ.relNorm hσ.involutive (v 0) = 0 := by simpa [hv2, h1] using hiso
  rw [RingHom.relNorm_eq_zero_iff] at h0
  exact hv (by ext i; fin_cases i <;> assumption)

/-- The classical Hermitian unital $\mathcal{H}_q$ has exact point cardinality `q ^ 3 + 1`, where
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem natCard_hermitianUnitalPoint :
    Nat.card (HermitianUnitalPoint σ) =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 3 + 1 := by
  classical
  let K := σ.eqLocusField (RingHom.id E)
  let N := σ.relNorm hσ.involutive
  let q := Nat.card K
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite K
  let fromSum : { x : E // N x = -1 } ⊕ { xy : E × E // N xy.1 + N xy.2 = -1 } →
      HermitianUnitalPoint σ := Sum.elim
    (fun x ↦ ⟨Projectivization.mk E ![x.val, 1, 0] (fun h ↦ by simpa using congr_fun h 1),
      by rw [isAbsolutePoint_hermitianPolarity_mk_iff, hermitianForm_self_eq_zero_iff_relNorm]
         have hx : N x.val = -1 := x.property; simp [N] at hx; simp [hx]⟩)
    (fun xy ↦ ⟨Projectivization.mk E ![xy.val.1, xy.val.2, 1]
        (fun h ↦ by simpa using congr_fun h 2),
      by rw [isAbsolutePoint_hermitianPolarity_mk_iff, hermitianForm_self_eq_zero_iff_relNorm]
         have hxy : N xy.val.1 + N xy.val.2 = -1 := xy.property; simp [N] at hxy; simp [hxy]⟩)
  have hbij : Function.Bijective fromSum := by
    constructor
    · rintro (x₁ | xy₁) (x₂ | xy₂) h
      · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp (congrArg Subtype.val h)
        have ht1 : t = 1 := by simpa using congr_fun ht 1
        exact congrArg Sum.inl (Subtype.ext (by simpa [ht1] using (congr_fun ht 0).symm))
      · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp (congrArg Subtype.val h)
        have ht0 : t = 0 := by simpa using congr_fun ht 2
        have h10 : (1 : E) = 0 := by simpa [ht0] using (congr_fun ht 1).symm
        exact absurd h10 one_ne_zero
      · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp (congrArg Subtype.val h)
        have h01 : (0 : E) = 1 := by simpa using congr_fun ht 2
        exact absurd h01 zero_ne_one
      · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp (congrArg Subtype.val h)
        have ht1 : t = 1 := by simpa using congr_fun ht 2
        exact congrArg Sum.inr (Subtype.ext (Prod.ext
          (by simpa [ht1] using (congr_fun ht 0).symm)
          (by simpa [ht1] using (congr_fun ht 1).symm)))
    · rintro ⟨p₁, hp₁⟩
      induction p₁ with | h v hv =>
      have hpv := (isAbsolutePoint_hermitianPolarity_mk_iff σ v hv).mp hp₁
      have hpvN := (hermitianForm_self_eq_zero_iff_relNorm σ v).mp hpv
      by_cases hv2 : v 2 = 0
      · have hv1 := snd_ne_zero_of_isotropic_fst_snd_zero σ hv hpv hv2
        have hnv1 : N (v 1) ≠ 0 := mt (RingHom.relNorm_eq_zero_iff σ hσ.involutive).mp hv1
        have hx : N (v 0 / v 1) = -1 := by
          rw [map_div₀, eq_neg_iff_add_eq_zero, div_add_one hnv1, div_eq_zero_iff]
          exact Or.inl (by simpa [hv2] using hpvN)
        refine ⟨Sum.inl ⟨v 0 / v 1, hx⟩, Subtype.ext ?_⟩
        dsimp only [fromSum, Sum.elim_inl]; rw [Projectivization.mk_eq_mk_iff']
        exact ⟨(v 1)⁻¹, by ext i; fin_cases i <;>
          simp [div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hv1, hv2]⟩
      · have hnv2 : N (v 2) ≠ 0 := mt (RingHom.relNorm_eq_zero_iff σ hσ.involutive).mp hv2
        have hxy : N (v 0 / v 2) + N (v 1 / v 2) = -1 := by
          rw [map_div₀, map_div₀, eq_neg_iff_add_eq_zero, ← add_div, div_add_one hnv2,
            div_eq_zero_iff]
          exact Or.inl hpvN
        refine ⟨Sum.inr ⟨(v 0 / v 2, v 1 / v 2), hxy⟩, Subtype.ext ?_⟩
        dsimp only [fromSum, Sum.elim_inr]; rw [Projectivization.mk_eq_mk_iff']
        exact ⟨(v 2)⁻¹, by ext i; fin_cases i <;>
          simp [div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hv2]⟩
  have hq_gt : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hE : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
  have hneg1_card : Fintype.card { x : E // N x = -1 } = q + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero (σ := σ)
      (neg_ne_zero.mpr one_ne_zero)
  let pairEquiv : { xy : E × E // N xy.1 + N xy.2 = -1 } ≃
      { y : E // N y = -1 } ⊕ (Σ y : { y : E // N y ≠ -1 }, { x : E // N x = -1 - N y.val }) :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦ if hy : N y = -1 then Sum.inl ⟨y, hy⟩
        else Sum.inr ⟨⟨y, hy⟩, ⟨x, eq_sub_of_add_eq hxy⟩⟩
      invFun := Sum.elim (fun y ↦ ⟨(0, y.val), by simp [y.property]⟩)
        (fun ⟨y, x⟩ ↦ ⟨(x.val, y.val), add_eq_of_eq_sub x.property⟩)
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        by_cases hy : N y = -1
        · simp only [hy, ↓reduceDIte, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq, and_true]
          have hx0 : N x = 0 := add_right_cancel (b := (-1 : K)) (by simpa [hy] using hxy)
          exact ((RingHom.relNorm_eq_zero_iff σ hσ.involutive).mp hx0).symm
        · simp [hy]
      right_inv := fun s ↦ by rcases s with y | ⟨y, x⟩ <;> simp [y.property] }
  have hne_neg1_card : Fintype.card { y : E // N y ≠ -1 } = q ^ 2 - (q + 1) := by
    rw [Fintype.card_subtype_compl, hneg1_card, hE]
  have hfib_card : ∀ y : { y : E // N y ≠ -1 },
      Fintype.card { x : E // N x = -1 - N y.val } = q + 1 := fun y ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero (σ := σ)
      (sub_ne_zero.mpr fun h ↦ y.property h.symm)
  have hpair_card : Nat.card { xy : E × E // N xy.1 + N xy.2 = -1 } =
      (q + 1) + (q ^ 2 - (q + 1)) * (q + 1) := by
    rw [Nat.card_congr pairEquiv, Nat.card_eq_fintype_card, Fintype.card_sum, hneg1_card,
      Fintype.card_sigma]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, hne_neg1_card]
  rw [Nat.card_congr (Equiv.ofBijective fromSum hbij).symm, Nat.card_sum,
    Nat.card_eq_fintype_card (α := { x : E // N x = -1 }), hneg1_card, hpair_card]
  have hle : q + 1 ≤ q ^ 2 := by nlinarith
  zify [hle]; ring

omit [Finite E] hσ in
private noncomputable def hermitianKer (v₀ : Fin 3 → E) : Submodule E (Fin 3 → E) :=
  LinearMap.ker (⟨⟨fun u ↦ hermitianForm σ u v₀, fun u₁ u₂ ↦ hermitianForm_add_left σ u₁ u₂ v₀⟩,
    fun c u ↦ by simp⟩ : (Fin 3 → E) →ₗ[E] E)

omit [Finite E] hσ in
private lemma mem_hermitianKer_iff {v₀ u : Fin 3 → E} :
    u ∈ hermitianKer σ v₀ ↔ hermitianForm σ u v₀ = 0 := LinearMap.mem_ker

omit [Finite E] hσ in
private lemma finrank_hermitianKer_eq_two (v₀ : Fin 3 → E) (hv₀ : hermitianForm σ v₀ v₀ ≠ 0) :
    Module.finrank E (hermitianKer σ v₀) = 2 := by
  let f : (Fin 3 → E) →ₗ[E] E := ⟨⟨fun u ↦ hermitianForm σ u v₀,
    fun u₁ u₂ ↦ hermitianForm_add_left σ u₁ u₂ v₀⟩, fun c u ↦ by simp⟩
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun y ↦
    ⟨(y / hermitianForm σ v₀ v₀) • v₀,
      by change hermitianForm σ _ _ = y; simp [div_mul_cancel₀ _ hv₀]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  have hker : LinearMap.ker f = hermitianKer σ v₀ := rfl
  rw [← hker]; omega

private lemma linearIndependent_orthogonal_triple {v₀ a b : Fin 3 → E}
    (hv₀ : hermitianForm σ v₀ v₀ ≠ 0) (ha_ne : hermitianForm σ a a ≠ 0) (hb_nz : b ≠ 0)
    (ha0 : hermitianForm σ a v₀ = 0) (hb0 : hermitianForm σ b v₀ = 0)
    (hba : hermitianForm σ b a = 0) : LinearIndependent E ![v₀, a, b] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hg0 : g 0 • v₀ + g 1 • a + g 2 • b = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hg
  have hg0' : g 0 = 0 := (mul_eq_zero.mp (by
    have h0 := congrArg (fun x ↦ hermitianForm σ x v₀) hg0
    simpa [ha0, hb0] using h0)).resolve_right hv₀
  have hg1' : g 1 = 0 := (mul_eq_zero.mp (by
    have h0 := congrArg (fun x ↦ hermitianForm σ x a) hg0
    have hv₀a : hermitianForm σ v₀ a = 0 := by
      rw [hermitianForm_symm hσ.involutive, ha0, map_zero]
    simpa [hv₀a, hba] using h0)).resolve_right ha_ne
  have hg2' : g 2 = 0 :=
    (smul_eq_zero.mp (by simpa [hg0', hg1'] using hg0 : g 2 • b = 0)).resolve_right hb_nz
  intro i; fin_cases i <;> assumption

private lemma exists_orthogonal_frame_of_secant (v₀ : Fin 3 → E)
    (hv₀ : hermitianForm σ v₀ v₀ ≠ 0) :
    ∃ a b : Fin 3 → E, hermitianForm σ a v₀ = 0 ∧ hermitianForm σ b v₀ = 0 ∧
      hermitianForm σ a b = 0 ∧ hermitianForm σ a a ≠ 0 ∧ hermitianForm σ b b ≠ 0 := by
  have hker_dim := finrank_hermitianKer_eq_two σ v₀ hv₀
  have hex_a : ∃ a : Fin 3 → E, hermitianForm σ a v₀ = 0 ∧ hermitianForm σ a a ≠ 0 := by
    by_contra hall; push Not at hall
    have hker_zero : ∀ a ∈ hermitianKer σ v₀, ∀ b ∈ hermitianKer σ v₀,
        hermitianForm σ a b = 0 := fun a ha b hb ↦ by
      have hsum : ∀ c : E, hermitianForm σ (c • a + b) (c • a + b) = 0 :=
        fun c ↦ hall (c • a + b) (Submodule.add_mem _ (Submodule.smul_mem _ c ha) hb)
      have h1 := hsum 1
      simp only [one_smul, hermitianForm_add_left, hermitianForm_add_right,
        hall a ha, hall b hb, zero_add, add_zero] at h1
      obtain ⟨c, hc⟩ := RingHom.exists_notMem_eqLocusField hσ.ne_id
      have hc_ne : c - σ c ≠ 0 := sub_ne_zero.mpr fun h ↦ hc (RingHom.mem_eqLocusField.mpr h.symm)
      have hc0 := hsum c
      simp only [hermitianForm_add_left, hermitianForm_add_right, hermitianForm_smul_left,
        hermitianForm_smul_right, hall a ha, hall b hb, mul_zero, zero_add, add_zero] at hc0
      exact (mul_eq_zero.mp (by linear_combination hc0 - σ c * h1)).resolve_left hc_ne
    have hker_ne : hermitianKer σ v₀ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_dim; omega
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    exact ha_ne <| eq_zero_of_forall_hermitianForm_eq_zero σ fun x ↦ by
      let t := hermitianForm σ x v₀ / hermitianForm σ v₀ v₀
      have hz : x - t • v₀ ∈ hermitianKer σ v₀ := by
        rw [mem_hermitianKer_iff, hermitianForm_sub_left, hermitianForm_smul_left]
        simp [t, div_mul_cancel₀ _ hv₀]
      have ha_v₀ : hermitianForm σ a v₀ = 0 := (mem_hermitianKer_iff σ).mp ha_mem
      rw [show x = t • v₀ + (x - t • v₀) by simp, hermitianForm_add_right, hermitianForm_smul_right,
        hker_zero a ha_mem (x - t • v₀) hz, ha_v₀, mul_zero, add_zero]
  obtain ⟨a, ha0, ha_ne⟩ := hex_a
  have ha_nz : a ≠ 0 := fun h ↦ ha_ne (by simp [h])
  have hspan_lt : Submodule.span E {a} < hermitianKer σ v₀ :=
    lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha0)) fun heq ↦ by
      have h1 := congrArg (fun S : Submodule E (Fin 3 → E) ↦ Module.finrank E S) heq
      rw [finrank_span_singleton ha_nz, hker_dim] at h1; omega
  obtain ⟨b₀, hb₀_mem, hb₀_not⟩ := exists_mem_notMem_of_lt hspan_lt
  let c := hermitianForm σ b₀ a / hermitianForm σ a a
  let b := b₀ - c • a
  have hb0 : hermitianForm σ b v₀ = 0 := by
    rw [hermitianForm_sub_left, hermitianForm_smul_left,
      (mem_hermitianKer_iff σ).mp hb₀_mem, ha0, mul_zero, sub_zero]
  have hba : hermitianForm σ b a = 0 := by
    rw [hermitianForm_sub_left, hermitianForm_smul_left]; simp [c, div_mul_cancel₀ _ ha_ne]
  have hab : hermitianForm σ a b = 0 := by rw [hermitianForm_symm hσ.involutive, hba, map_zero]
  have hb_nz : b ≠ 0 := fun hb ↦ hb₀_not <| (sub_eq_zero.mp hb) ▸
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton a))
  have hsurj : Function.Surjective (Matrix.of ![v₀, a, b]).vecMul :=
    Matrix.vecMul_surjective_iff_isUnit.mpr (Matrix.linearIndependent_row_iff_isUnit.mp
      (linearIndependent_orthogonal_triple σ hv₀ ha_ne hb_nz ha0 hb0 hba))
  have hb_ne : hermitianForm σ b b ≠ 0 := fun hbb ↦ hb_nz <|
    eq_zero_of_forall_hermitianForm_eq_zero σ fun x ↦ by
      obtain ⟨d, hd⟩ := hsurj x
      have hx : x = d 0 • v₀ + d 1 • a + d 2 • b := by
        rw [← hd]; ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]
      rw [hx, hermitianForm_add_right, hermitianForm_add_right, hermitianForm_smul_right,
        hermitianForm_smul_right, hermitianForm_smul_right, hb0, hba, hbb]
      simp
  exact ⟨a, b, ha0, hb0, hab, ha_ne, hb_ne⟩

/-- Every secant line `l : HermitianUnitalSecant σ` meets `HermitianUnitalPoint σ` in `q + 1`
points, where `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem pointCount_hermitianUnitalSecant (l : HermitianUnitalSecant σ) :
    pointCount (HermitianUnitalPoint σ) l =
      Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  classical
  let w := l.val.rep; have hw : w ≠ 0 := Projectivization.rep_ne_zero l.val
  have hl_mk : Projectivization.mk E w hw = l.val := Projectivization.mk_rep l.val
  let v₀ := σ ∘ w
  have hv₀_eq : σ ∘ v₀ = w := by ext i; exact hσ.involutive (w i)
  have hv₀_ne : hermitianForm σ v₀ v₀ ≠ 0 := fun h0 ↦ l.property <| by
    rw [← hl_mk, isAbsoluteLine_hermitianPolarity_mk_iff]
    have h1 : hermitianForm σ w w = σ (hermitianForm σ v₀ v₀) := by
      simp only [hermitianForm_def, v₀, map_sum, map_mul, Function.comp_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hσ.involutive, mul_comm]
    rw [h0, map_zero] at h1; exact h1
  obtain ⟨a, b, ha0, hb0, hab, ha_ne, hb_ne⟩ := exists_orthogonal_frame_of_secant σ v₀ hv₀_ne
  have hba : hermitianForm σ b a = 0 := by rw [hermitianForm_symm hσ.involutive, hab, map_zero]
  let V : Matrix (Fin 3) (Fin 3) E := Matrix.of ![v₀, a, b]
  have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp (linearIndependent_orthogonal_triple σ hv₀_ne
      ha_ne (fun h ↦ hb_ne (by simp [h])) ha0 hb0 hba))
  have hdecomp : ∀ u : Fin 3 → E,
      u = (Matrix.vecMul u V⁻¹) 0 • v₀ + (Matrix.vecMul u V⁻¹) 1 • a +
        (Matrix.vecMul u V⁻¹) 2 • b := fun u ↦ by
    have hmul : Matrix.vecMul (Matrix.vecMul u V⁻¹) V = u := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul V hV_det, Matrix.vecMul_one]
    conv_lhs => rw [← hmul]
    ext j; simp [V, Matrix.vecMul, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]
  have hbasis_comb : ∀ t : E, Matrix.vecMul (t • a + b) V⁻¹ = ![0, t, 1] := fun t ↦ by
    have hbd : t • a + b = Matrix.vecMul ![0, t, 1] V := by
      ext k; simp [V, Matrix.vecMul, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [hbd, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv V hV_det, Matrix.vecMul_one]
  let K := σ.eqLocusField (RingHom.id E)
  let haaK : K := ⟨hermitianForm σ a a, hermitianForm_self_mem_eqLocusField hσ.involutive a⟩
  let hbbK : K := ⟨hermitianForm σ b b, hermitianForm_self_mem_eqLocusField hσ.involutive b⟩
  let c : K := -hbbK / haaK
  have hc_ne : c ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Subtype.coe_ne_coe.mp hb_ne)) (Subtype.coe_ne_coe.mp ha_ne)
  have hmem_l : ∀ {u : Fin 3 → E} (hu : u ≠ 0),
      Projectivization.mk E u hu ∈ l.val ↔ hermitianForm σ u v₀ = 0 := fun {u} hu ↦ by
    rw [← hl_mk, ofField.mem_iff, Projectivization.orthogonal_mk, ← hv₀_eq,
      ← hermitianForm_eq_dotProduct]
  have hquad : ∀ t : E,
      hermitianForm σ (t • a + b) (t • a + b) = 0 ↔ σ.relNorm hσ.involutive t = c := fun t ↦ by
    have hcalc : hermitianForm σ (t • a + b) (t • a + b) =
        ((σ.relNorm hσ.involutive t * haaK + hbbK : K) : E) := by
      simp only [hermitianForm_add_left, hermitianForm_add_right, hermitianForm_smul_left,
        hermitianForm_smul_right, hab, hba, mul_zero, add_zero, zero_add, Subfield.coe_add,
        Subfield.coe_mul, haaK, hbbK, RingHom.coe_relNorm_apply]
      ring
    rw [hcalc, ZeroMemClass.coe_eq_zero, add_eq_zero_iff_eq_neg,
      (eq_div_iff (Subtype.coe_ne_coe.mp ha_ne)).symm]
  have hnz_ab : ∀ t : E, t • a + b ≠ 0 := fun t h0 ↦ by
    have h20 : (Matrix.vecMul (t • a + b) V⁻¹) 2 = 1 := by simp [hbasis_comb t]
    simp [h0] at h20
  let fromFib : { t : E // σ.relNorm hσ.involutive t = c } →
      { p : HermitianUnitalPoint σ // p ∈ l } := fun t ↦
    ⟨⟨Projectivization.mk E (t.val • a + b) (hnz_ab t.val),
        (isAbsolutePoint_hermitianPolarity_mk_iff σ _ _).mpr ((hquad t.val).mpr t.property)⟩, by
      rw [mem_hermitianUnital_iff, hmem_l, hermitianForm_add_left, hermitianForm_smul_left,
        ha0, hb0, mul_zero, add_zero]⟩
  have hbij : Function.Bijective fromFib := by
    constructor
    · rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
      obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp
        (congrArg (fun x ↦ x.val.val) h)
      have hvec := congrArg (fun x ↦ Matrix.vecMul x V⁻¹) hs
      rw [Matrix.smul_vecMul, hbasis_comb t₁, hbasis_comb t₂] at hvec
      have hs1 : s = 1 := by simpa using congr_fun hvec 2
      have ht : t₁ = t₂ := by simpa [hs1] using (congr_fun hvec 1).symm
      exact Subtype.ext ht
    · rintro ⟨⟨p₁, hp₁⟩, hpl⟩
      induction p₁ with | h u hu =>
      rw [mem_hermitianUnital_iff, hmem_l] at hpl
      have hiso := (isAbsolutePoint_hermitianPolarity_mk_iff σ u hu).mp hp₁
      have h0 : (Matrix.vecMul u V⁻¹) 0 = 0 := by
        have h1 := congrArg (fun x ↦ hermitianForm σ x v₀) (hdecomp u)
        rw [hpl] at h1
        simp only [hermitianForm_add_left, hermitianForm_smul_left, ha0, hb0, mul_zero, add_zero]
          at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hv₀_ne
      have hu_ab : u = (Matrix.vecMul u V⁻¹) 1 • a + (Matrix.vecMul u V⁻¹) 2 • b := by
        have hd := hdecomp u; rwa [h0, zero_smul, zero_add] at hd
      have hu2 : (Matrix.vecMul u V⁻¹) 2 ≠ 0 := fun hu2 ↦ by
        have hu_a : u = (Matrix.vecMul u V⁻¹) 1 • a := by
          rw [hu2, zero_smul, add_zero] at hu_ab; exact hu_ab
        have hu1 : (Matrix.vecMul u V⁻¹) 1 ≠ 0 := fun h1 ↦ hu (by rw [hu_a, h1, zero_smul])
        rw [hu_a, hermitianForm_smul_left, hermitianForm_smul_right, ← mul_assoc] at hiso
        have hmul := (mul_eq_zero.mp hiso).resolve_right ha_ne
        exact hu1 ((mul_eq_zero.mp hmul).elim id fun h ↦ (map_eq_zero_iff σ σ.injective).mp h)
      let t := (Matrix.vecMul u V⁻¹) 1 / (Matrix.vecMul u V⁻¹) 2
      have hu_sc : u = (Matrix.vecMul u V⁻¹) 2 • (t • a + b) := by
        dsimp [t]; rw [smul_add, smul_smul, mul_div_cancel₀ _ hu2]; exact hu_ab
      have ht_iso : hermitianForm σ (t • a + b) (t • a + b) = 0 := by
        rw [hu_sc, hermitianForm_smul_left, hermitianForm_smul_right, ← mul_assoc] at hiso
        exact (mul_eq_zero.mp hiso).resolve_left
          (mul_ne_zero hu2 fun h0 ↦ hu2 ((map_eq_zero_iff σ σ.injective).mp h0))
      have h_inv : ((Matrix.vecMul u V⁻¹) 2)⁻¹ • u = t • a + b := by
        conv_lhs => arg 2; rw [hu_sc]
        rw [inv_smul_smul₀ hu2]
      refine ⟨⟨t, (hquad t).mp ht_iso⟩, Subtype.ext (Subtype.ext ?_)⟩
      dsimp only [fromFib]; rw [Projectivization.mk_eq_mk_iff']
      exact ⟨((Matrix.vecMul u V⁻¹) 2)⁻¹, h_inv⟩
  rw [pointCount, Nat.card_congr (Equiv.ofBijective fromFib hbij).symm]
  exact FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero (σ := σ) hc_ne

/-- Every absolute (tangent) line `l` of `hermitianPolarity σ` meets `HermitianUnitalPoint σ`
in exactly `1` point. -/
theorem pointCount_hermitianUnitalTangent {l : ℙ E (Fin 3 → E)}
    (hl : IsAbsoluteLine (hermitianPolarity σ) l) :
    Nat.card { p : HermitianUnitalPoint σ // p.val ∈ l } = 1 := by
  let _ : PartialLinear (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E)) := inferInstance
  obtain ⟨p₀, ⟨hp₀l, hp₀abs⟩, huniq⟩ :=
    (isPolarity_hermitianPolarity σ).existsUnique_absolutePoint_mem hl
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨⟨p₀, hp₀abs⟩, hp₀l⟩,
    fun ⟨⟨q, hqabs⟩, hql⟩ ↦ Subtype.ext (Subtype.ext (huniq q ⟨hql, hqabs⟩))⟩

/-- In the classical Hermitian unital $\mathcal{H}_q$, there are `q ^ 2 * (q ^ 2 - q + 1)` secant
lines. -/
theorem natCard_hermitianUnitalSecant :
    Nat.card (HermitianUnitalSecant σ) =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 *
        (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 -
          Nat.card (σ.eqLocusField (RingHom.id E)) + 1) := by
  classical
  let q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  let _ := Fintype.ofFinite (ℙ E (Fin 3 → E))
  have hP2 : Fintype.card (ℙ E (Fin 3 → E)) = 1 + q ^ 2 + q ^ 4 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank E (Fin 3 → E) (Module.finrank_fin_fun E),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)]
    ring
  have habs : Fintype.card { l : ℙ E (Fin 3 → E) // IsAbsoluteLine (hermitianPolarity σ) l } =
      q ^ 3 + 1 := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_congr (isPolarity_hermitianPolarity σ).absoluteEquiv]
    exact natCard_hermitianUnitalPoint σ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hP2, habs]
  have hle1 : q ^ 3 + 1 ≤ 1 + q ^ 2 + q ^ 4 := by
    have : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hle2 : Nat.card (σ.eqLocusField (RingHom.id E)) ≤
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 := by change q ≤ q ^ 2; nlinarith
  zify [hle1, hle2]; ring

/-- Every classical Hermitian unital $\mathcal{H}_q$ is a Steiner `2`-design
`S(2, q + 1, q ^ 3 + 1)`. -/
instance instIsSteinerTwoDesignHermitianUnital :
    IsSteinerTwoDesign (HermitianUnitalPoint σ) (HermitianUnitalSecant σ)
      (Nat.card (σ.eqLocusField (RingHom.id E)) + 1) where
  pointCount_eq := pointCount_hermitianUnitalSecant σ
  pairLineCount_eq {p₁ p₂} hne := by
    classical
    let _ : ProjectivePlane (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E)) := inferInstance
    let _ : PartialLinear (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E)) := inferInstance
    have hne' : p₁.val ≠ p₂.val := Subtype.coe_ne_coe.mpr hne
    obtain ⟨l, ⟨hp₁l, hp₂l⟩, huniq⟩ := HasLines.existsUnique_line (P := ℙ E (Fin 3 → E))
      (L := ℙ E (Fin 3 → E)) p₁.val p₂.val hne'
    have hnot_abs : ¬ IsAbsoluteLine (hermitianPolarity σ) l := fun hlabs ↦ by
      obtain ⟨q₀, _, huniq_abs⟩ :=
        (isPolarity_hermitianPolarity σ).existsUnique_absolutePoint_mem hlabs
      exact hne' ((huniq_abs p₁.val ⟨hp₁l, p₁.property⟩).trans
          (huniq_abs p₂.val ⟨hp₂l, p₂.property⟩).symm)
    rw [pairLineCount_def, Nat.card_eq_one_iff_exists]
    exact ⟨⟨⟨l, hnot_abs⟩, hp₁l, hp₂l⟩,
      fun ⟨m, hm₁, hm₂⟩ ↦ Subtype.ext (Subtype.ext (huniq m.val ⟨hm₁, hm₂⟩))⟩
  two_le := by
    have := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    omega

/-- Every point of $\mathcal{H}_q$ lies on exactly `q ^ 2` secant lines. -/
theorem lineCount_hermitianUnitalPoint (p : HermitianUnitalPoint σ) :
    lineCount (HermitianUnitalSecant σ) p =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 := by
  let q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have _ : Finite (HermitianUnitalPoint σ) := inferInstance
  have _ : Finite (HermitianUnitalSecant σ) := inferInstance
  rw [IsBlockDesign.lineCount_eq_replicationNumber (P := HermitianUnitalPoint σ)
      (L := HermitianUnitalSecant σ) (k := q + 1) (m := 1) (by omega) p,
    replicationNumber_def, natCard_hermitianUnitalPoint σ]
  simp only [Nat.add_sub_cancel, mul_one]
  rw [show q ^ 3 = q ^ 2 * q by ring, Nat.mul_div_cancel _ (by omega)]

/-- The point set of $\mathcal{H}_q$ is nonempty. -/
theorem nonempty_hermitianUnitalPoint : Nonempty (HermitianUnitalPoint σ) :=
  (Nat.card_pos_iff.mp (by rw [natCard_hermitianUnitalPoint σ]; exact Nat.succ_pos _)).1

/-- The secant line set of $\mathcal{H}_q$ is nonempty. -/
theorem nonempty_hermitianUnitalSecant : Nonempty (HermitianUnitalSecant σ) :=
  have hq : 1 < Nat.card (σ.eqLocusField (RingHom.id E)) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  (Nat.card_pos_iff.mp
    (by rw [natCard_hermitianUnitalSecant σ]; exact mul_pos (pow_pos (by omega) 2) (by omega))).1

end HermitianUnital

/-! ### 5. O'Nan's Theorem for Hermitian Unitals -/

section ONanTheorem

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E) [hσ : FiniteField.IsQuadraticInvolution σ]

omit [Finite E] hσ in
private lemma skew_gram_det_eq_zero {G : Matrix (Fin 3) (Fin 3) E}
    (hdiag : G 0 0 = 0 ∧ G 1 1 = 0 ∧ G 2 2 = 0) (hsym : ∀ i j, G i j = σ (G j i))
    {a b c : E} (habc : 1 + a * b * c = 0)
    (hq1 : σ a * G 1 2 + a * G 2 1 = 0) (hq2 : σ b * G 2 0 + b * G 0 2 = 0)
    (hq3 : σ c * G 0 1 + c * G 1 0 = 0) : G.det = 0 := by
  let u₁ := a * G 2 1; let u₂ := b * G 0 2; let u₃ := c * G 1 0
  have hu₁ : σ u₁ = -u₁ := eq_neg_of_add_eq_zero_left
    (by simpa only [u₁, map_mul, ← hsym 1 2] using hq1)
  have hu₂ : σ u₂ = -u₂ := eq_neg_of_add_eq_zero_left
    (by simpa only [u₂, map_mul, ← hsym 2 0] using hq2)
  have hu₃ : σ u₃ = -u₃ := eq_neg_of_add_eq_zero_left
    (by simpa only [u₃, map_mul, ← hsym 0 1] using hq3)
  have hterm2 : G 0 2 * G 1 0 * G 2 1 = -(u₁ * u₂ * u₃) := by
    calc G 0 2 * G 1 0 * G 2 1 = -((-1) * (G 0 2 * G 1 0 * G 2 1)) := by ring
      _ = -((a * b * c) * (G 0 2 * G 1 0 * G 2 1)) := by rw [eq_neg_of_add_eq_zero_right habc]
      _ = -(u₁ * u₂ * u₃) := by dsimp only [u₁, u₂, u₃]; ring
  have hterm1 : G 0 1 * G 1 2 * G 2 0 = u₁ * u₂ * u₃ := by
    calc G 0 1 * G 1 2 * G 2 0 = σ (G 1 0) * σ (G 2 1) * σ (G 0 2) := by
          rw [hsym 0 1, hsym 1 2, hsym 2 0]
      _ = σ (G 0 2 * G 1 0 * G 2 1) := by simp only [map_mul]; ring
      _ = σ (-(u₁ * u₂ * u₃)) := by rw [hterm2]
      _ = u₁ * u₂ * u₃ := by simp only [map_neg, map_mul, hu₁, hu₂, hu₃]; ring
  rw [Matrix.det_fin_three]
  simp only [hdiag.1, hdiag.2.1, hdiag.2.2, zero_mul, mul_zero, sub_zero]
  rw [hterm1, hterm2]; ring

private lemma line_coord_ratio {q : HermitianUnitalPoint σ} {u₁ u₂ u₃ m₁ m₂ : Fin 3 → E}
    (hsp : ∀ y : Fin 3 → E, ∃ x : Fin 3 → E, x 0 • u₁ + x 1 • u₂ + x 2 • u₃ = y)
    (hu₂₁ : u₂ ⬝ᵥ m₁ = 0) (hu₃₁ : u₃ ⬝ᵥ m₁ = 0) (hu₁₁ : u₁ ⬝ᵥ m₁ ≠ 0)
    (hu₁₂ : u₁ ⬝ᵥ m₂ = 0) (hu₃₂ : u₃ ⬝ᵥ m₂ = 0) (hqm₁ : q.val.rep ⬝ᵥ m₁ = 0)
    (hqm₂ : q.val.rep ⬝ᵥ m₂ ≠ 0) :
    ∃ α : E, ∃ hnz : u₂ + α • u₃ ≠ 0, Projectivization.mk E (u₂ + α • u₃) hnz = q.val := by
  obtain ⟨x, hx⟩ := hsp q.val.rep
  have hx₀ : x 0 = 0 := by
    have hd := congrArg (· ⬝ᵥ m₁) hx
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hu₂₁, hu₃₁, mul_zero, add_zero] at hd
    exact (mul_eq_zero.mp (hd.trans hqm₁)).resolve_right hu₁₁
  have hx₁ : x 1 ≠ 0 := fun hx1 ↦ hqm₂ <| by
    have hd := congrArg (· ⬝ᵥ m₂) hx
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hu₁₂, hu₃₂, mul_zero,
      add_zero, hx1, zero_mul] at hd
    exact hd.symm
  have hq_comb : q.val.rep = x 1 • (u₂ + (x 2 / x 1) • u₃) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hx₁, ← hx, hx₀, zero_smul, zero_add]
  have hnz : u₂ + (x 2 / x 1) • u₃ ≠ 0 := fun h0 ↦
    Projectivization.rep_ne_zero q.val (by rw [hq_comb, h0, smul_zero])
  refine ⟨x 2 / x 1, hnz, ?_⟩
  rw [← Projectivization.mk_rep q.val, Projectivization.mk_eq_mk_iff']
  exact ⟨(x 1)⁻¹, by rw [hq_comb, inv_smul_smul₀ hx₁]⟩

/-- **O'Nan's Theorem**: the classical Hermitian unital $\mathcal{H}_q$ contains no O'Nan
configuration of four secant lines. -/
theorem not_isONanConfig_hermitianUnital :
    ∀ C : Finset (HermitianUnitalSecant σ), ¬ IsONanConfig (HermitianUnitalPoint σ) C := by
  classical
  rintro C ⟨hcard, hinter, hno3⟩
  let _ : PartialLinear (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) :=
    partialLinear_hermitianUnital σ
  obtain ⟨l₀, l₁, l₂, l₃, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_four.mp hcard
  have mem0 : l₀ ∈ ({l₀, l₁, l₂, l₃} : Finset _) := by simp
  have mem1 : l₁ ∈ ({l₀, l₁, l₂, l₃} : Finset _) := by simp
  have mem2 : l₂ ∈ ({l₀, l₁, l₂, l₃} : Finset _) := by simp
  have mem3 : l₃ ∈ ({l₀, l₁, l₂, l₃} : Finset _) := by simp
  obtain ⟨p₁, hp₁l₂, hp₁l₃⟩ := hinter l₂ mem2 l₃ mem3 h₂₃
  obtain ⟨p₂, hp₂l₁, hp₂l₃⟩ := hinter l₁ mem1 l₃ mem3 h₁₃
  obtain ⟨p₃, hp₃l₁, hp₃l₂⟩ := hinter l₁ mem1 l₂ mem2 h₁₂
  obtain ⟨q₁, hq₁l₀, hq₁l₁⟩ := hinter l₀ mem0 l₁ mem1 h₀₁
  obtain ⟨q₂, hq₂l₀, hq₂l₂⟩ := hinter l₀ mem0 l₂ mem2 h₀₂
  obtain ⟨q₃, hq₃l₀, hq₃l₃⟩ := hinter l₀ mem0 l₃ mem3 h₀₃
  have hnot3 : ∀ {a b c : HermitianUnitalSecant σ}, a ∈ ({l₀, l₁, l₂, l₃} : Finset _) →
      b ∈ ({l₀, l₁, l₂, l₃} : Finset _) → c ∈ ({l₀, l₁, l₂, l₃} : Finset _) →
      a ≠ b → a ≠ c → b ≠ c → ∀ p, p ∈ a → p ∈ b → p ∉ c :=
    fun ha hb hc hab hac hbc p hpa hpb hpc ↦ hno3 _ ha _ hb _ hc hab hac hbc ⟨p, hpa, hpb, hpc⟩
  let v₁ := p₁.val.rep; let v₂ := p₂.val.rep; let v₃ := p₃.val.rep
  let w₀ := l₀.val.rep; let w₁ := l₁.val.rep; let w₂ := l₂.val.rep; let w₃ := l₃.val.rep
  have hw₀ : w₀ ≠ 0 := Projectivization.rep_ne_zero _
  have hdot_mem : ∀ {p : HermitianUnitalPoint σ} {l : HermitianUnitalSecant σ},
      p ∈ l ↔ p.val.rep ⬝ᵥ l.val.rep = 0 := fun {p l} ↦ by
    conv_lhs => rw [mem_hermitianUnital_iff, ← Projectivization.mk_rep p.val,
      ← Projectivization.mk_rep l.val, ofField.mem_iff, Projectivization.orthogonal_mk]
  have hv₁₂ : v₁ ⬝ᵥ w₂ = 0 := hdot_mem.mp hp₁l₂; have hv₁₃ : v₁ ⬝ᵥ w₃ = 0 := hdot_mem.mp hp₁l₃
  have hv₂₁ : v₂ ⬝ᵥ w₁ = 0 := hdot_mem.mp hp₂l₁; have hv₂₃ : v₂ ⬝ᵥ w₃ = 0 := hdot_mem.mp hp₂l₃
  have hv₃₁ : v₃ ⬝ᵥ w₁ = 0 := hdot_mem.mp hp₃l₁; have hv₃₂ : v₃ ⬝ᵥ w₂ = 0 := hdot_mem.mp hp₃l₂
  have hv₁₁ : v₁ ⬝ᵥ w₁ ≠ 0 :=
    mt hdot_mem.mpr (hnot3 mem2 mem3 mem1 h₂₃ h₁₂.symm h₁₃.symm p₁ hp₁l₂ hp₁l₃)
  have hv₂₂ : v₂ ⬝ᵥ w₂ ≠ 0 :=
    mt hdot_mem.mpr (hnot3 mem1 mem3 mem2 h₁₃ h₁₂ h₂₃.symm p₂ hp₂l₁ hp₂l₃)
  have hv₃₃ : v₃ ⬝ᵥ w₃ ≠ 0 :=
    mt hdot_mem.mpr (hnot3 mem1 mem2 mem3 h₁₂ h₁₃ h₂₃ p₃ hp₃l₁ hp₃l₂)
  have hli : LinearIndependent E ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : g 0 • v₁ + g 1 • v₂ + g 2 • v₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hd1 : g 0 * (v₁ ⬝ᵥ w₁) = 0 := by
      simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, hv₂₁, hv₃₁, mul_zero, add_zero,
        zero_dotProduct] using congrArg (· ⬝ᵥ w₁) hg0
    have hd2 : g 1 * (v₂ ⬝ᵥ w₂) = 0 := by
      simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, hv₁₂, hv₃₂, mul_zero, zero_add,
        add_zero, zero_dotProduct] using congrArg (· ⬝ᵥ w₂) hg0
    have hd3 : g 2 * (v₃ ⬝ᵥ w₃) = 0 := by
      simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, hv₁₃, hv₂₃, mul_zero, zero_add,
        zero_dotProduct] using congrArg (· ⬝ᵥ w₃) hg0
    have h0 := (mul_eq_zero.mp hd1).resolve_right hv₁₁
    have h1 := (mul_eq_zero.mp hd2).resolve_right hv₂₂
    have h2 := (mul_eq_zero.mp hd3).resolve_right hv₃₃
    intro i; fin_cases i <;> assumption
  let V : Matrix (Fin 3) (Fin 3) E := Matrix.of ![v₁, v₂, v₃]
  have hunit : IsUnit V := Matrix.linearIndependent_row_iff_isUnit.mp hli
  have hsurj : Function.Surjective V.vecMul := Matrix.vecMul_surjective_iff_isUnit.mpr hunit
  have hsp123 : ∀ y : Fin 3 → E, ∃ x : Fin 3 → E, x 0 • v₁ + x 1 • v₂ + x 2 • v₃ = y := fun y ↦
    let ⟨x, hx⟩ := hsurj y
    ⟨x, by rw [← hx]; ext j; simp [V, Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc]⟩
  have hsp231 : ∀ y : Fin 3 → E, ∃ x : Fin 3 → E, x 0 • v₂ + x 1 • v₃ + x 2 • v₁ = y := fun y ↦
    let ⟨x, hx⟩ := hsp123 y
    ⟨![x 1, x 2, x 0], by simpa [add_assoc, add_comm, add_left_comm] using hx⟩
  have hsp312 : ∀ y : Fin 3 → E, ∃ x : Fin 3 → E, x 0 • v₃ + x 1 • v₁ + x 2 • v₂ = y := fun y ↦
    let ⟨x, hx⟩ := hsp123 y
    ⟨![x 2, x 0, x 1], by simpa [add_assoc, add_comm, add_left_comm] using hx⟩
  obtain ⟨a, ha_nz, ha_mk⟩ := line_coord_ratio σ hsp123 hv₂₁ hv₃₁ hv₁₁ hv₁₂ hv₃₂
    (hdot_mem.mp hq₁l₁) (mt hdot_mem.mpr (hnot3 mem0 mem1 mem2 h₀₁ h₀₂ h₁₂ q₁ hq₁l₀ hq₁l₁))
  obtain ⟨b, hb_nz, hb_mk⟩ := line_coord_ratio σ hsp231 hv₃₂ hv₁₂ hv₂₂ hv₂₃ hv₁₃
    (hdot_mem.mp hq₂l₂) (mt hdot_mem.mpr (hnot3 mem0 mem2 mem3 h₀₂ h₀₃ h₂₃ q₂ hq₂l₀ hq₂l₂))
  obtain ⟨c, hc_nz, hc_mk⟩ := line_coord_ratio σ hsp312 hv₁₃ hv₂₃ hv₃₃ hv₃₁ hv₂₁
    (hdot_mem.mp hq₃l₃) (mt hdot_mem.mpr (hnot3 mem0 mem3 mem1 h₀₃ h₀₁ h₁₃.symm q₃ hq₃l₀ hq₃l₃))
  have hlin1 : v₂ ⬝ᵥ w₀ + a * (v₃ ⬝ᵥ w₀) = 0 := by
    simpa [add_dotProduct, smul_dotProduct, smul_eq_mul] using
      ((Projectivization.orthogonal_mk ha_nz hw₀).mp
        (by rw [← ofField.mem_iff, ha_mk, Projectivization.mk_rep]; exact hq₁l₀))
  have hlin2 : v₃ ⬝ᵥ w₀ + b * (v₁ ⬝ᵥ w₀) = 0 := by
    simpa [add_dotProduct, smul_dotProduct, smul_eq_mul] using
      ((Projectivization.orthogonal_mk hb_nz hw₀).mp
        (by rw [← ofField.mem_iff, hb_mk, Projectivization.mk_rep]; exact hq₂l₀))
  have hlin3 : v₁ ⬝ᵥ w₀ + c * (v₂ ⬝ᵥ w₀) = 0 := by
    simpa [add_dotProduct, smul_dotProduct, smul_eq_mul] using
      ((Projectivization.orthogonal_mk hc_nz hw₀).mp
        (by rw [← ofField.mem_iff, hc_mk, Projectivization.mk_rep]; exact hq₃l₀))
  have hy_ne : v₁ ⬝ᵥ w₀ ≠ 0 ∨ v₂ ⬝ᵥ w₀ ≠ 0 ∨ v₃ ⬝ᵥ w₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hw₀; rw [← dotProduct_eq_zero_iff]; intro y
    obtain ⟨x, hx⟩ := hsp123 y
    rw [dotProduct_comm, ← hx, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, hall.1, hall.2.1, hall.2.2]
    simp
  have habc : 1 + a * b * c = 0 := by
    rcases hy_ne with hy | hy | hy
    · exact (mul_eq_zero.mp (by linear_combination hlin3 - c * hlin1 + a * c * hlin2 :
        (1 + a * b * c) * (v₁ ⬝ᵥ w₀) = 0)).resolve_right hy
    · exact (mul_eq_zero.mp (by linear_combination hlin1 - a * hlin2 + a * b * hlin3 :
        (1 + a * b * c) * (v₂ ⬝ᵥ w₀) = 0)).resolve_right hy
    · exact (mul_eq_zero.mp (by linear_combination hlin2 - b * hlin3 + b * c * hlin1 :
        (1 + a * b * c) * (v₃ ⬝ᵥ w₀) = 0)).resolve_right hy
  let uvec : Fin 3 → (Fin 3 → E) := ![v₁, v₂, v₃]
  let G : Matrix (Fin 3) (Fin 3) E := Matrix.of fun i j ↦ hermitianForm σ (uvec i) (uvec j)
  have hp_self : ∀ p : HermitianUnitalPoint σ, hermitianForm σ p.val.rep p.val.rep = 0 := fun p ↦ by
    have hp := p.property
    rwa [← Projectivization.mk_rep p.val, isAbsolutePoint_hermitianPolarity_mk_iff] at hp
  have hv₁_self := hp_self p₁; have hv₂_self := hp_self p₂; have hv₃_self := hp_self p₃
  have hGdiag : G 0 0 = 0 ∧ G 1 1 = 0 ∧ G 2 2 = 0 := ⟨hv₁_self, hv₂_self, hv₃_self⟩
  have hGsym : ∀ i j, G i j = σ (G j i) := fun i j ↦ by
    dsimp [G]; exact hermitianForm_symm hσ.involutive (uvec j) (uvec i)
  have hGoff : ∀ {i j : Fin 3} {t : E} {q : HermitianUnitalPoint σ} (hnz : uvec i + t • uvec j ≠ 0),
      Projectivization.mk E (uvec i + t • uvec j) hnz = q.val →
      hermitianForm σ (uvec i) (uvec i) = 0 → hermitianForm σ (uvec j) (uvec j) = 0 →
      σ t * G i j + t * G j i = 0 := by
    intro i j t q hnz hmk hii hjj
    have hq := (isAbsolutePoint_hermitianPolarity_mk_iff σ _ hnz).mp (hmk.symm ▸ q.property)
    simp only [hermitianForm_add_left, hermitianForm_add_right, hermitianForm_smul_left,
      hermitianForm_smul_right, hii, hjj, mul_zero, zero_add, add_zero] at hq
    dsimp [G]; linear_combination hq
  have hG12 : σ a * G 1 2 + a * G 2 1 = 0 := hGoff ha_nz ha_mk hv₂_self hv₃_self
  have hG20 : σ b * G 2 0 + b * G 0 2 = 0 := hGoff hb_nz hb_mk hv₃_self hv₁_self
  have hG01 : σ c * G 0 1 + c * G 1 0 = 0 := hGoff hc_nz hc_mk hv₁_self hv₂_self
  have hdet0 := skew_gram_det_eq_zero σ hGdiag hGsym habc hG12 hG20 hG01
  have hGprod : G = V * (V.map σ)ᵀ := by
    ext i j; simp only [G, V, uvec, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, hermitianForm_def]
  have hVdet : V.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det V).mp hunit).ne_zero
  have hdet_ne : G.det ≠ 0 := by
    rw [hGprod, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact mul_ne_zero hVdet ((map_ne_zero_iff σ σ.injective).mpr hVdet)
  exact hdet_ne hdet0

/-- In the classical Hermitian unital $\mathcal{H}_q$, any family `F` of `s ≥ 3` pairwise
intersecting secant lines is either concurrent at a point of $\mathcal{H}_q$ or forms an $s$-fan. -/
theorem hermitianUnital_concurrent_or_isFan {s : ℕ} (hs : 3 ≤ s)
    {F : Finset (HermitianUnitalSecant σ)} (hcard : F.card = s)
    (hinter : ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ →
      ∃ p : HermitianUnitalPoint σ, p ∈ l₁ ∧ p ∈ l₂) :
    (∃ p : HermitianUnitalPoint σ, ∀ l ∈ F, p ∈ l) ∨ IsFan (HermitianUnitalPoint σ) s F :=
  have _ : PartialLinear (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) :=
    partialLinear_hermitianUnital σ
  concurrent_or_isFan_of_not_isONanConfig (not_isONanConfig_hermitianUnital σ) hs hcard hinter

end ONanTheorem

/-! ### 6. Prime-Power Existence and Concrete Positive/Negative Witnesses -/

section ExistenceAndWitnesses
/-- For every prime power `q`, there exists a finite field `E` with a quadratic involution `σ`
whose fixed subfield has exact cardinality `q`. -/
theorem exists_quadraticInvolution_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (σ : E →+* E)
      (_ : FiniteField.IsQuadraticInvolution σ),
      Nat.card (σ.eqLocusField (RingHom.id E)) = q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p (n * 2)
  have hE : Nat.card E = p ^ (n * 2) :=
    GaloisField.card p (n * 2) (Nat.mul_ne_zero hn.ne' two_ne_zero)
  let σ : E →+* E := iterateFrobenius E p n
  let _ : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hE
  refine ⟨E, inferInstance, inferInstance, σ, inferInstance, ?_⟩
  have hsq : Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 = (p ^ n) ^ 2 := by
    rw [← FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ), hE,
      pow_mul]
  exact Nat.pow_left_injective two_ne_zero hsq

/-- For every prime power `q`, there exists a classical Hermitian unital realized as a finite
O'Nan-free Steiner `2`-design `S(2, q + 1, q ^ 3 + 1)` with `q ^ 2 * (q ^ 2 - q + 1)` blocks. -/
theorem exists_hermitianUnital_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L),
      PartialLinear P L ∧ IsSteinerTwoDesign P L (q + 1) ∧
      Nat.card P = q ^ 3 + 1 ∧ Nat.card L = q ^ 2 * (q ^ 2 - q + 1) ∧
      (∀ p : P, lineCount L p = q ^ 2) ∧ (∀ C : Finset L, ¬ IsONanConfig P C) := by
  obtain ⟨E, _, _, σ, _, hcard⟩ := exists_quadraticInvolution_of_isPrimePow hq
  refine ⟨HermitianUnitalPoint σ, HermitianUnitalSecant σ, inferInstance, inferInstance,
    inferInstance, partialLinear_hermitianUnital σ, ?_, ?_, ?_, ?_,
    not_isONanConfig_hermitianUnital σ⟩
  · rw [← hcard]; exact instIsSteinerTwoDesignHermitianUnital σ
  · rw [← hcard]; exact natCard_hermitianUnitalPoint σ
  · rw [← hcard]; exact natCard_hermitianUnitalSecant σ
  · intro p; rw [← hcard]; exact lineCount_hermitianUnitalPoint σ p

private lemma natCard_eqLocusField_galoisField_two_two :
    Nat.card ((iterateFrobenius (GaloisField 2 2) 2 1).eqLocusField
      (RingHom.id (GaloisField 2 2))) = 2 := by
  have hsq : Nat.card ((iterateFrobenius (GaloisField 2 2) 2 1).eqLocusField
      (RingHom.id (GaloisField 2 2))) ^ 2 = 2 ^ 2 := by
    rw [← FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
        (σ := iterateFrobenius (GaloisField 2 2) 2 1),
      GaloisField.card 2 2 two_ne_zero]
  exact Nat.pow_left_injective two_ne_zero hsq

/-- Positive `q = 2` witness on `GaloisField 2 2`: the classical Hermitian unital $\mathcal{H}_2$
has `9` points, `12` secant lines of size `3`, `4` secant lines per point, is a Steiner `2`-design
`S(2, 3, 9)`, and is O'Nan-free. -/
theorem hermitianUnital_galoisField_two_two_witness :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    Nat.card (HermitianUnitalPoint σ) = 9 ∧
      Nat.card (HermitianUnitalSecant σ) = 12 ∧
      (∀ l : HermitianUnitalSecant σ, pointCount (HermitianUnitalPoint σ) l = 3) ∧
      (∀ p : HermitianUnitalPoint σ, lineCount (HermitianUnitalSecant σ) p = 4) ∧
      IsSteinerTwoDesign (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 3 ∧
      (∀ C : Finset (HermitianUnitalSecant σ), ¬ IsONanConfig (HermitianUnitalPoint σ) C) := by
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hq := natCard_eqLocusField_galoisField_two_two
  refine ⟨?_, ?_, ?_, ?_, ?_, not_isONanConfig_hermitianUnital σ⟩
  · rw [natCard_hermitianUnitalPoint σ, hq]; norm_num
  · rw [natCard_hermitianUnitalSecant σ, hq]; norm_num
  · intro l; rw [pointCount_hermitianUnitalSecant σ l, hq]
  · intro p; rw [lineCount_hermitianUnitalPoint σ p, hq]; norm_num
  · have h3 : (3 : ℕ) = Nat.card (σ.eqLocusField (RingHom.id (GaloisField 2 2))) + 1 := by
      rw [hq]
    rw [h3]; exact instIsSteinerTwoDesignHermitianUnital σ

private lemma partialLinear_finsetCardTwo_fin (n : ℕ) :
    @PartialLinear { s : Finset (Fin n) // s.card = 2 } (Fin n) ⟨fun l p ↦ l ∈ p.val⟩ := by
  let m : Membership { s : Finset (Fin n) // s.card = 2 } (Fin n) := ⟨fun l p ↦ l ∈ p.val⟩
  let _ : Membership { s : Finset (Fin n) // s.card = 2 } (Fin n) := m
  refine ⟨fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ ?_⟩
  by_cases hl : l₁ = l₂
  · exact Or.inr hl
  · refine Or.inl (Subtype.ext ?_)
    have hsub : ∀ p : { s : Finset (Fin n) // s.card = 2 },
        m.mem l₁ p → m.mem l₂ p → ({l₁, l₂} : Finset (Fin n)) = p.val := fun p hp₁ hp₂ ↦
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hp₁)
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ hp₂))
        (by rw [Finset.card_pair hl, p.property])
    exact (hsub p₁ h₁₁ h₁₂).symm.trans (hsub p₂ h₂₁ h₂₂)

/-- Concrete negative witness for O'Nan-freeness: the `6`-point, `4`-line complete quadrilateral
configuration (points `{s : Finset (Fin 4) // s.card = 2}`, lines `Fin 4`, `p ∈ l ↔ l ∈ p.1`) is
partial linear yet admits an explicit O'Nan configuration `Finset.univ : Finset (Fin 4)`. -/
theorem exists_partialLinear_isONanConfig_fin_four :
    ∃ (m : Membership { s : Finset (Fin 4) // s.card = 2 } (Fin 4)),
      @PartialLinear { s : Finset (Fin 4) // s.card = 2 } (Fin 4) m ∧
      @IsONanConfig { s : Finset (Fin 4) // s.card = 2 } (Fin 4) m Finset.univ := by
  let m : Membership { s : Finset (Fin 4) // s.card = 2 } (Fin 4) := ⟨fun l p ↦ l ∈ p.val⟩
  let _ : Membership { s : Finset (Fin 4) // s.card = 2 } (Fin 4) := m
  refine ⟨m, partialLinear_finsetCardTwo_fin 4, by decide, fun l₁ _ l₂ _ hne ↦
      ⟨⟨{l₁, l₂}, Finset.card_pair hne⟩, Finset.mem_insert_self l₁ {l₂},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self l₂)⟩, ?_⟩
  rintro l₁ _ l₂ _ l₃ _ h₁₂ h₁₃ h₂₃ ⟨p, hp₁, hp₂, hp₃⟩
  have hsub : ({l₁, l₂, l₃} : Finset (Fin 4)) ⊆ p.val := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({l₁, l₂, l₃} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
  have hle := Finset.card_le_card hsub; rw [hc, p.property] at hle; omega

/-- Sharpness of `4 ≤ s` in `IsFan.existsUnique_center`: on the `3`-point, `3`-line triangle
configuration (points `{s : Finset (Fin 3) // s.card = 2}`, lines `Fin 3`, `p ∈ l ↔ l ∈ p.1`),
`Finset.univ : Finset (Fin 3)` is a partial linear `3`-fan whose center is not unique. -/
theorem not_existsUnique_center_isFan_three :
    ∃ (m : Membership { s : Finset (Fin 3) // s.card = 2 } (Fin 3)),
      @PartialLinear { s : Finset (Fin 3) // s.card = 2 } (Fin 3) m ∧
      @IsFan { s : Finset (Fin 3) // s.card = 2 } (Fin 3) m 3 Finset.univ ∧
      ¬ ∃! p : { s : Finset (Fin 3) // s.card = 2 },
        ∃ l₀ ∈ (Finset.univ : Finset (Fin 3)),
          @Not (m.mem l₀ p) ∧ ∀ l ∈ (Finset.univ : Finset (Fin 3)), l ≠ l₀ → m.mem l p := by
  let m : Membership { s : Finset (Fin 3) // s.card = 2 } (Fin 3) := ⟨fun l p ↦ l ∈ p.val⟩
  let _ : Membership { s : Finset (Fin 3) // s.card = 2 } (Fin 3) := m
  refine ⟨m, partialLinear_finsetCardTwo_fin 3, ?_, ?_⟩
  · refine ⟨le_rfl, by decide, fun l₁ _ l₂ _ hne ↦
      ⟨⟨{l₁, l₂}, Finset.card_pair hne⟩, Finset.mem_insert_self l₁ {l₂},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self l₂)⟩,
      ⟨0, Finset.mem_univ 0, ⟨{1, 2}, by decide⟩,
        by change (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)); decide,
        fun l _ hne ↦ by fin_cases l <;>
          (first | exact absurd rfl hne | (change _ ∈ ({1, 2} : Finset (Fin 3)); decide))⟩⟩
  · rintro ⟨p, -, huniq⟩
    let p₀ : { s : Finset (Fin 3) // s.card = 2 } := ⟨{1, 2}, by decide⟩
    let p₁ : { s : Finset (Fin 3) // s.card = 2 } := ⟨{0, 2}, by decide⟩
    have hp₀ := huniq p₀ ⟨0, Finset.mem_univ 0,
      by change (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)); decide,
      fun l _ hne ↦ by fin_cases l <;>
        (first | exact absurd rfl hne | (change _ ∈ ({1, 2} : Finset (Fin 3)); decide))⟩
    have hp₁ := huniq p₁ ⟨1, Finset.mem_univ 1,
      by change (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)); decide,
      fun l _ hne ↦ by fin_cases l <;>
        (first | exact absurd rfl hne | (change _ ∈ ({0, 2} : Finset (Fin 3)); decide))⟩
    have hmem : (1 : Fin 3) ∈ p₁.val := (congrArg Subtype.val (hp₀.trans hp₁.symm)) ▸
      (by decide : (1 : Fin 3) ∈ p₀.val)
    revert hmem; decide
end ExistenceAndWitnesses
end Configuration

end
