/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Reduction and General-Position Normalization for Langer's Orbifold BMY

Reduces Langer's logarithmic orbifold Bogomolov–Miyaoka–Yau discrepancy inequality for any
admissible rational weight `α ∈ [0, 1]` on a projective line arrangement `𝒜` in `ℙ²(K)` to the
balanced quadratic multiplicity bound `4 |𝒜|² ≤ 3 ∑_{p ∈ Sing(𝒜)} m_𝒜(p)²` (under the hypothesis
`∀ p, 3 m_𝒜(p) ≤ 2 |𝒜|`), and performs a Vandermonde projective coordinate normalization over `ℂ`
moving all singular points off the three coordinate axes `{X = 0}, {Y = 0}, {Z = 0}` and all lines
of `𝒜` off `{Z = 0}`.

## Main declarations

* `Projectivization.langer_discrepancy_nonneg_of_balanced_bound`
* `Projectivization.exists_generalPosition_forms`
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

section CombinatorialReduction

variable {K : Type*} [Field K]

private lemma existsUnique_inter_of_finrank_two_ne {L₁ L₂ : Subspace K (Fin 3 → K)}
    (h₁ : Module.finrank K L₁.submodule = 2) (h₂ : Module.finrank K L₂.submodule = 2)
    (hne : L₁ ≠ L₂) : ∃! p : ℙ K (Fin 3 → K), p ∈ L₁ ∧ p ∈ L₂ := by
  have hlt : L₁.submodule < (L₁ ⊔ L₂).submodule :=
    lt_of_le_of_ne (Subspace.submodule.monotone le_sup_left) fun heq ↦ hne <|
      Subspace.submodule.injective <| (Submodule.eq_of_le_of_finrank_eq
        (heq ▸ Subspace.submodule.monotone le_sup_right) (h₂.trans h₁.symm)).symm
  have hgt : 2 < Module.finrank K (L₁ ⊔ L₂).submodule := h₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank K (L₁ ⊔ L₂).submodule ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L₁ ⊔ L₂).submodule
  have hinf : Module.finrank K (L₁ ⊓ L₂).submodule = 1 := by
    have := Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (L₁ ⊓ L₂).submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hinf; omega)
  refine ⟨mk K v hv0, (Subspace.mem_submodule_iff (L₁ ⊓ L₂) hv0).mp hv, fun q hq ↦ ?_⟩
  induction q using ind with | h w hw =>
  have hspan : K ∙ v = (L₁ ⊓ L₂).submodule := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0, hinf])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ (Subspace.mem_submodule_iff (L₁ ⊓ L₂) hw).mpr hq)
  exact (mk_eq_mk_iff' K w v hw hv0).mpr ⟨c, hc⟩

private lemma langerWeight_ge_quadratic (r : ℕ) (α : ℚ) :
    (α ^ 2 / 4) * (4 * (r : ℚ) - (r : ℚ) ^ 2) ≤
      if (r : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (r : ℚ) - (r : ℚ) ^ 2)
      else 1 - α * (r : ℚ) + α ^ 2 * (r : ℚ) := by
  split_ifs
  · exact le_rfl
  · have hsq : (0 : ℚ) ≤ (1 - (r : ℚ) * α / 2) ^ 2 := sq_nonneg _
    linarith

private lemma pair_incidence_on_finset {ℬ : Finset (Subspace K (Fin 3 → K))}
    (hℬ : ∀ L ∈ ℬ, Module.finrank K L.submodule = 2)
    {T : Finset (ℙ K (Fin 3 → K))}
    (m : ℙ K (Fin 3 → K) → ℕ)
    (hm : ∀ p [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p ∈ L],
      m p = (ℬ.filter fun L ↦ p ∈ L).card)
    (hT : ∀ p, p ∈ T ↔ 2 ≤ m p) :
    ∑ p ∈ T, ((m p : ℚ) ^ 2 - (m p : ℚ)) = (ℬ.card : ℚ) ^ 2 - (ℬ.card : ℚ) := by classical
  let inter : Subspace K (Fin 3 → K) × Subspace K (Fin 3 → K) → ℙ K (Fin 3 → K) := fun pq ↦
    if h : ∃! x : ℙ K (Fin 3 → K), x ∈ pq.1 ∧ x ∈ pq.2 then h.choose else
      mk K ![1, 0, 0] (by intro h0; simpa using congr_fun h0 0)
  have hmaps : ∀ pq ∈ ℬ.offDiag, inter pq ∈ T := by
    rintro ⟨L₁, L₂⟩ hpq; rcases Finset.mem_offDiag.mp hpq with ⟨hL₁, hL₂, hne⟩
    have hu := existsUnique_inter_of_finrank_two_ne (hℬ L₁ hL₁) (hℬ L₂ hL₂) hne
    rw [hT, hm, Nat.succ_le_iff, Finset.one_lt_card_iff]
    refine ⟨L₁, L₂, Finset.mem_filter.mpr ⟨hL₁, ?_⟩, Finset.mem_filter.mpr ⟨hL₂, ?_⟩, hne⟩
    · simp only [inter, hu, ↓reduceDIte]; exact hu.choose_spec.1.1
    · simp only [inter, hu, ↓reduceDIte]; exact hu.choose_spec.1.2
  have hcard_off : ∀ s : Finset (Subspace K (Fin 3 → K)),
      (s.offDiag.card : ℚ) = (s.card : ℚ) ^ 2 - (s.card : ℚ) := fun s ↦ by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self s.card), Nat.cast_mul]; ring
  have hfib : ∀ p ∈ T,
      (ℬ.offDiag.filter fun pq ↦ inter pq = p).card = (ℬ.filter fun L ↦ p ∈ L).offDiag.card := by
    intro p _; congr 1; ext ⟨L₁, L₂⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; constructor
    · rintro ⟨⟨hL₁, hL₂, hne⟩, hinter⟩
      have hu := existsUnique_inter_of_finrank_two_ne (hℬ L₁ hL₁) (hℬ L₂ hL₂) hne
      have hm' : inter (L₁, L₂) ∈ L₁ ∧ inter (L₁, L₂) ∈ L₂ := by
        simp only [inter, hu, ↓reduceDIte]; exact hu.choose_spec.1
      rw [hinter] at hm'; exact ⟨⟨hL₁, hm'.1⟩, ⟨hL₂, hm'.2⟩, hne⟩
    · rintro ⟨⟨hL₁, hp₁⟩, ⟨hL₂, hp₂⟩, hne⟩
      have hu := existsUnique_inter_of_finrank_two_ne (hℬ L₁ hL₁) (hℬ L₂ hL₂) hne
      exact ⟨⟨hL₁, hL₂, hne⟩, by
        simp only [inter, hu, ↓reduceDIte]; exact hu.unique hu.choose_spec.1 ⟨hp₁, hp₂⟩⟩
  rw [← hcard_off ℬ, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hm p]; exact (hcard_off _).symm

private lemma card_prod_pencil_decomp {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : ∀ L ∈ 𝒜, Module.finrank K L.submodule = 2)
    {S : Finset (ℙ K (Fin 3 → K))}
    (m : ℙ K (Fin 3 → K) → ℕ)
    (hm : ∀ p [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p ∈ L],
      m p = (𝒜.filter fun L ↦ p ∈ L).card)
    (hS : ∀ p, p ∈ S ↔ 2 ≤ m p)
    (p₀ : ℙ K (Fin 3 → K))
    [DecidableEq (ℙ K (Fin 3 → K))]
    [∀ q : ℙ K (Fin 3 → K), DecidablePred fun L : Subspace K (Fin 3 → K) ↦ q ∈ L] :
    ((𝒜.filter fun L ↦ p₀ ∈ L).card : ℚ) * ((𝒜.filter fun L ↦ p₀ ∉ L).card : ℚ) =
      ∑ q ∈ S.erase p₀, (((𝒜.filter fun L ↦ p₀ ∈ L).filter fun L ↦ q ∈ L).card : ℚ) *
        (((𝒜.filter fun L ↦ p₀ ∉ L).filter fun L ↦ q ∈ L).card : ℚ) := by classical
  let P := 𝒜.filter fun L ↦ p₀ ∈ L
  let Q := 𝒜.filter fun L ↦ p₀ ∉ L
  let inter : Subspace K (Fin 3 → K) × Subspace K (Fin 3 → K) → ℙ K (Fin 3 → K) := fun pq ↦
    if h : ∃! x : ℙ K (Fin 3 → K), x ∈ pq.1 ∧ x ∈ pq.2 then h.choose else
      mk K ![1, 0, 0] (by intro h0; simpa using congr_fun h0 0)
  have hmaps : ∀ pq ∈ P ×ˢ Q, inter pq ∈ S.erase p₀ := by
    rintro ⟨L₁, L₂⟩ hpq; rcases Finset.mem_product.mp hpq with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨hL₁, hp₁⟩
    rcases Finset.mem_filter.mp h2 with ⟨hL₂, hp₂⟩
    have hne : L₁ ≠ L₂ := fun h ↦ hp₂ (h ▸ hp₁)
    have hu := existsUnique_inter_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne
    have hmem : inter (L₁, L₂) ∈ L₁ ∧ inter (L₁, L₂) ∈ L₂ := by
      simp only [inter, hu, ↓reduceDIte]; exact hu.choose_spec.1
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hp₂ (heq ▸ hmem.2), (hS _).mpr ?_⟩
    rw [hm, Nat.succ_le_iff, Finset.one_lt_card_iff]
    exact ⟨L₁, L₂, Finset.mem_filter.mpr ⟨hL₁, hmem.1⟩, Finset.mem_filter.mpr ⟨hL₂, hmem.2⟩, hne⟩
  have hfib : ∀ q ∈ S.erase p₀,
      ((P ×ˢ Q).filter fun pq ↦ inter pq = q).card =
        (P.filter fun L ↦ q ∈ L).card * (Q.filter fun L ↦ q ∈ L).card := by
    intro q _; rw [← Finset.card_product]; congr 1; ext ⟨L₁, L₂⟩
    simp only [Finset.mem_filter, Finset.mem_product]; constructor
    · rintro ⟨⟨h1, h2⟩, hinter⟩
      have hL₁ := (Finset.mem_filter.mp h1).1; have hL₂ := (Finset.mem_filter.mp h2).1
      have hne : L₁ ≠ L₂ := fun h ↦ (Finset.mem_filter.mp h2).2 (h ▸ (Finset.mem_filter.mp h1).2)
      have hu := existsUnique_inter_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne
      have hmem : inter (L₁, L₂) ∈ L₁ ∧ inter (L₁, L₂) ∈ L₂ := by
        simp only [inter, hu, ↓reduceDIte]; exact hu.choose_spec.1
      rw [hinter] at hmem; exact ⟨⟨h1, hmem.1⟩, ⟨h2, hmem.2⟩⟩
    · rintro ⟨⟨h1, hq₁⟩, ⟨h2, hq₂⟩⟩
      have hL₁ := (Finset.mem_filter.mp h1).1; have hL₂ := (Finset.mem_filter.mp h2).1
      have hne : L₁ ≠ L₂ := fun h ↦ (Finset.mem_filter.mp h2).2 (h ▸ (Finset.mem_filter.mp h1).2)
      have hu := existsUnique_inter_of_finrank_two_ne (h𝒜 L₁ hL₁) (h𝒜 L₂ hL₂) hne
      exact ⟨⟨h1, h2⟩, by
        simp only [inter, hu, ↓reduceDIte]
        exact hu.unique hu.choose_spec.1 ⟨hq₁, hq₂⟩⟩
  have htot := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_product] at htot
  have hq : ((P.card * Q.card : ℕ) : ℚ) =
      ∑ q ∈ S.erase p₀, (((P ×ˢ Q).filter fun pq ↦ inter pq = q).card : ℚ) := by
    exact_mod_cast htot
  rw [Nat.cast_mul] at hq
  rw [hq]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [hfib q hq, Nat.cast_mul]

private lemma case2_rhs_nonneg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {M k : ℕ} (hk1 : 1 ≤ k) (hMgt : 2 * k < M) (hgap₀ : 1 ≤ α * (k : ℚ)) :
    0 ≤ 1 + α * (M : ℚ) * (α * (k : ℚ) - 1) - (3 / 8 : ℚ) * α ^ 2 * (k : ℚ) -
      (5 / 8 : ℚ) * α ^ 2 * (k : ℚ) ^ 2 := by
  rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
  · have hk1_q : (k : ℚ) = 1 := by exact_mod_cast hk_eq.symm
    rw [hk1_q] at hgap₀ ⊢
    have hα_eq : α = 1 := by linarith
    rw [hα_eq]; norm_num
  · have hk2_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hM2k : 2 * (k : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : 2 * k ≤ M)
    have hterm1 : 2 * (α * (k : ℚ)) * (α * (k : ℚ) - 1) ≤
        α * (M : ℚ) * (α * (k : ℚ) - 1) := by
      have : 0 ≤ α * (α * (k : ℚ) - 1) := mul_nonneg hα0 (by linarith)
      nlinarith
    have hterm2 : (3 / 8 : ℚ) * α ^ 2 * (k : ℚ) ≤ (3 / 16 : ℚ) * α ^ 2 * (k : ℚ) ^ 2 := by
      have : 0 ≤ α ^ 2 * (k : ℚ) := by positivity
      nlinarith
    have hsq : 0 ≤ (α * (k : ℚ) - 1) ^ 2 + (3 / 16 : ℚ) * (α * (k : ℚ)) ^ 2 := by positivity
    linarith

private lemma case2_high_mult {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : ∀ L ∈ 𝒜, Module.finrank K L.submodule = 2)
    {S : Finset (ℙ K (Fin 3 → K))}
    (m : ℙ K (Fin 3 → K) → ℕ)
    (hm : ∀ p [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p ∈ L],
      m p = (𝒜.filter fun L ↦ p ∈ L).card)
    (hS : ∀ p, p ∈ S ↔ 2 ≤ m p)
    {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {p₀ : ℙ K (Fin 3 → K)} (hp₀ : 2 * 𝒜.card < 3 * m p₀)
    (hgap₀' : 1 ≤ α * ((𝒜.card : ℚ) - (m p₀ : ℚ))) :
    0 ≤ -α ^ 2 * (𝒜.card : ℚ) +
      ∑ p ∈ S,
        if (m p : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (m p : ℚ) - (m p : ℚ) ^ 2)
        else 1 - α * (m p : ℚ) + α ^ 2 * (m p : ℚ) := by classical
  let P := 𝒜.filter fun L ↦ p₀ ∈ L
  let Q := 𝒜.filter fun L ↦ p₀ ∉ L
  let M : ℕ := P.card
  let k : ℕ := Q.card
  have hM_eq : M = m p₀ := (hm p₀).symm
  have hMk : M + k = 𝒜.card := Finset.card_filter_add_card_filter_not (s := 𝒜) (p₀ ∈ ·)
  have hMk_q : (M : ℚ) + (k : ℚ) = (𝒜.card : ℚ) := by exact_mod_cast hMk
  have hgap₀ : 1 ≤ α * (k : ℚ) := by
    rw [← hM_eq] at hgap₀'
    rw [show (𝒜.card : ℚ) - (M : ℚ) = (k : ℚ) by linarith] at hgap₀'; exact hgap₀'
  have hk_pos : (0 : ℚ) < (k : ℚ) := by
    by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonneg_of_nonpos hα0 hle]
  have hk1 : 1 ≤ k := by
    have : (0 : ℕ) < k := by exact_mod_cast hk_pos
    omega
  have hMgt : 2 * k < M := by omega
  have hp₀S : p₀ ∈ S := (hS p₀).mpr (by omega)
  have hαM_gt : 2 < (m p₀ : ℚ) * α := by
    have hMgt_q : 2 * (k : ℚ) < (M : ℚ) := by exact_mod_cast hMgt
    have hα_pos : 0 < α := by nlinarith
    rw [← hM_eq]; nlinarith
  have hw_p₀ : (if (m p₀ : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (m p₀ : ℚ) - (m p₀ : ℚ) ^ 2)
        else 1 - α * (m p₀ : ℚ) + α ^ 2 * (m p₀ : ℚ)) =
      1 - α * (M : ℚ) + α ^ 2 * (M : ℚ) := by
    simp [not_le.mpr hαM_gt, hM_eq]
  rw [← Finset.add_sum_erase _ _ hp₀S, hw_p₀]
  let a : ℙ K (Fin 3 → K) → ℕ := fun q ↦ (P.filter fun L ↦ q ∈ L).card
  let b : ℙ K (Fin 3 → K) → ℕ := fun q ↦ (Q.filter fun L ↦ q ∈ L).card
  have hm_eq : ∀ q : ℙ K (Fin 3 → K), m q = a q + b q := fun q ↦ by
    rw [hm q]
    have hpart : (𝒜.filter fun L ↦ q ∈ L) =
        (P.filter fun L ↦ q ∈ L) ∪ (Q.filter fun L ↦ q ∈ L) := by
      ext L; simp only [P, Q, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (P.filter fun L ↦ q ∈ L) (Q.filter fun L ↦ q ∈ L) :=
      Finset.disjoint_left.mpr fun L h1 h2 ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have ha_le1 : ∀ q ∈ S.erase p₀, a q ≤ 1 := by
    intro q hq; have hne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
    exact Finset.card_le_one_iff.mpr fun {L₁ L₂} h1 h2 ↦ by
      simp only [P, Finset.mem_filter] at h1 h2; by_contra hLne
      exact hne ((existsUnique_inter_of_finrank_two_ne (h𝒜 L₁ h1.1.1) (h𝒜 L₂ h2.1.1)
        hLne).unique ⟨h1.2, h2.2⟩ ⟨h1.1.2, h2.1.2⟩)
  let S₁ := (S.erase p₀).filter fun q ↦ b q = 1
  let S₂ := (S.erase p₀).filter fun q ↦ 2 ≤ b q
  have hS_part : S.erase p₀ = S₁ ∪ S₂ := by
    ext q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hq
      have h2 : 2 ≤ a q + b q := by rw [← hm_eq q]; exact (hS q).mp (Finset.mem_erase.mp hq).2
      have ha1 := ha_le1 q hq
      by_cases hb1 : b q = 1
      · exact Or.inl ⟨hq, hb1⟩
      · exact Or.inr ⟨hq, by omega⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hS_disj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hS₂_char : ∀ q, q ∈ S₂ ↔ 2 ≤ b q := by
    intro q; simp only [S₂, Finset.mem_filter, Finset.mem_erase]; constructor
    · exact fun h ↦ h.2
    · intro hb2
      refine ⟨⟨fun hqp ↦ ?_, (hS q).mpr (by rw [hm_eq]; omega)⟩, hb2⟩
      subst hqp
      have : b q = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun L hL ↦
        (Finset.mem_filter.mp hL).2)
      omega
  have hpairQ : ∑ q ∈ S₂, ((b q : ℚ) ^ 2 - (b q : ℚ)) = (k : ℚ) ^ 2 - (k : ℚ) :=
    pair_incidence_on_finset (fun L hL ↦ h𝒜 L (Finset.mem_filter.mp hL).1) b
      (fun p _ ↦ by dsimp only [b]; congr 1; ext L; simp [Q]) hS₂_char
  have hprod : (M : ℚ) * (k : ℚ) = (S₁.card : ℚ) + ∑ q ∈ S₂, (a q : ℚ) * (b q : ℚ) := by
    have hp := card_prod_pencil_decomp h𝒜 m hm hS p₀
    change (M : ℚ) * (k : ℚ) = ∑ q ∈ S.erase p₀, (a q : ℚ) * (b q : ℚ) at hp
    rw [hS_part, Finset.sum_union hS_disj] at hp
    have hS₁_sum : ∑ q ∈ S₁, (a q : ℚ) * (b q : ℚ) = (S₁.card : ℚ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℚ)) fun q hq ↦ ?_, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hq' := (Finset.mem_filter.mp hq).1
      have hb1 : b q = 1 := (Finset.mem_filter.mp hq).2
      have h2 : 2 ≤ a q + b q := by rw [← hm_eq q]; exact (hS q).mp (Finset.mem_erase.mp hq').2
      have ha1 : a q ≤ 1 := ha_le1 q hq'
      have : a q = 1 := by omega
      simp [this, hb1]
    linarith
  have hsum_er_ge : ∑ q ∈ S.erase p₀, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2) ≤
      ∑ q ∈ S.erase p₀,
        if (m q : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2)
        else 1 - α * (m q : ℚ) + α ^ 2 * (m q : ℚ) :=
    Finset.sum_le_sum fun q _ ↦ langerWeight_ge_quadratic _ α
  have hS₁_quad : ∑ q ∈ S₁, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2) =
      α ^ 2 * (S₁.card : ℚ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ α ^ 2) fun q hq ↦ ?_, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
    have hq' := (Finset.mem_filter.mp hq).1
    have hb1 : b q = 1 := (Finset.mem_filter.mp hq).2
    have h2 : 2 ≤ a q + b q := by rw [← hm_eq q]; exact (hS q).mp (Finset.mem_erase.mp hq').2
    have ha1 : a q ≤ 1 := ha_le1 q hq'
    have hm2 : m q = 2 := by rw [hm_eq]; omega
    rw [hm2]; norm_num
  have hS₂_bound : -(5 / 8 : ℚ) * α ^ 2 * ((k : ℚ) ^ 2 - (k : ℚ)) ≤
      ∑ q ∈ S₂, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2 - 4 * (a q : ℚ) * (b q : ℚ)) := by
    have hterm : ∀ q ∈ S₂,
        -(5 / 2 : ℚ) * ((b q : ℚ) ^ 2 - (b q : ℚ)) ≤
          4 * (m q : ℚ) - (m q : ℚ) ^ 2 - 4 * (a q : ℚ) * (b q : ℚ) := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).1
      have hb2 : (2 : ℚ) ≤ (b q : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
      have ha1 : a q ≤ 1 := ha_le1 q hq'
      have ha_sq : (a q : ℚ) ^ 2 = (a q : ℚ) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with h0 | h1
        · simp [h0]
        · simp [h1]
      have ha_le1_q : (a q : ℚ) ≤ 1 := by exact_mod_cast ha1
      have hm_q : (m q : ℚ) = (a q : ℚ) + (b q : ℚ) := by exact_mod_cast hm_eq q
      rw [hm_q]
      have h1 : 4 * ((a q : ℚ) + (b q : ℚ)) - ((a q : ℚ) + (b q : ℚ)) ^ 2 -
            4 * (a q : ℚ) * (b q : ℚ) =
          (3 - 6 * (b q : ℚ)) * (a q : ℚ) + 4 * (b q : ℚ) - (b q : ℚ) ^ 2 := by
        linear_combination -ha_sq
      rw [h1]
      have h2 : (3 - 6 * (b q : ℚ)) * 1 ≤ (3 - 6 * (b q : ℚ)) * (a q : ℚ) := by nlinarith
      have h3 : (0 : ℚ) ≤ 3 * ((b q : ℚ) - 1) * ((b q : ℚ) - 2) := by nlinarith
      linarith
    have hsum_le2 := Finset.sum_le_sum fun q hq ↦
      mul_le_mul_of_nonneg_left (hterm q hq) (by positivity : 0 ≤ α ^ 2 / 4)
    have hlhs : ∑ q ∈ S₂, (α ^ 2 / 4) * (-(5 / 2 : ℚ) * ((b q : ℚ) ^ 2 - (b q : ℚ))) =
        -(5 / 8 : ℚ) * α ^ 2 * ((k : ℚ) ^ 2 - (k : ℚ)) := by
      rw [← hpairQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hS₂_split : ∑ q ∈ S₂, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2) =
      (∑ q ∈ S₂, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2 - 4 * (a q : ℚ) * (b q : ℚ))) +
      α ^ 2 * ∑ q ∈ S₂, (a q : ℚ) * (b q : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod_mul : α ^ 2 * (S₁.card : ℚ) + α ^ 2 * ∑ q ∈ S₂, (a q : ℚ) * (b q : ℚ) =
      α ^ 2 * (M : ℚ) * (k : ℚ) := by linear_combination α ^ 2 * hprod.symm
  have hrhs := case2_rhs_nonneg hα0 hα1 hk1 hMgt hgap₀
  have hsplit_er : ∑ q ∈ S.erase p₀, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2) =
      α ^ 2 * (S₁.card : ℚ) + ∑ q ∈ S₂, (α ^ 2 / 4) * (4 * (m q : ℚ) - (m q : ℚ) ^ 2) := by
    rw [hS_part, Finset.sum_union hS_disj, hS₁_quad]
  have halg : -α ^ 2 * (𝒜.card : ℚ) + (1 - α * (M : ℚ) + α ^ 2 * (M : ℚ)) +
        α ^ 2 * (M : ℚ) * (k : ℚ) - (5 / 8 : ℚ) * α ^ 2 * ((k : ℚ) ^ 2 - (k : ℚ)) =
      1 + α * (M : ℚ) * (α * (k : ℚ) - 1) - (3 / 8 : ℚ) * α ^ 2 * (k : ℚ) -
        (5 / 8 : ℚ) * α ^ 2 * (k : ℚ) ^ 2 := by
    linear_combination α ^ 2 * hMk_q
  linarith

/-- **Pure combinatorial reduction of Langer's orbifold BMY inequality**: over any field `K`,
for any line arrangement `𝒜` and admissible weight `α ∈ [0, 1]`, the Langer discrepancy
`-α² |𝒜| + ∑_{p ∈ Sing(𝒜)} w_Langer(m_𝒜(p), α)` is nonnegative provided the balanced quadratic
multiplicity bound `4 |𝒜|² ≤ 3 ∑_{p ∈ Sing(𝒜)} m_𝒜(p)²` holds whenever `∀ p, 3 m_𝒜(p) ≤ 2 |𝒜|`. -/
theorem langer_discrepancy_nonneg_of_balanced_bound
    {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : ∀ L ∈ 𝒜, Module.finrank K L.submodule = 2)
    {S : Finset (ℙ K (Fin 3 → K))}
    (m : ℙ K (Fin 3 → K) → ℕ)
    (hm : ∀ p [DecidablePred fun L : Subspace K (Fin 3 → K) ↦ p ∈ L],
      m p = (𝒜.filter fun L ↦ p ∈ L).card)
    (hS : ∀ p, p ∈ S ↔ 2 ≤ m p)
    {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hgap : ∀ p : ℙ K (Fin 3 → K), 1 ≤ α * ((𝒜.card : ℚ) - (m p : ℚ)))
    (hbal : (∀ p : ℙ K (Fin 3 → K), 3 * m p ≤ 2 * 𝒜.card) →
      4 * (𝒜.card : ℚ) ^ 2 ≤ 3 * ∑ p ∈ S, (m p : ℚ) ^ 2) :
    0 ≤ -α ^ 2 * (𝒜.card : ℚ) +
      ∑ p ∈ S,
        if (m p : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (m p : ℚ) - (m p : ℚ) ^ 2)
        else 1 - α * (m p : ℚ) + α ^ 2 * (m p : ℚ) := by
  by_cases hcond : ∀ p : ℙ K (Fin 3 → K), 3 * m p ≤ 2 * 𝒜.card
  · have hquad := hbal hcond
    have hpair := pair_incidence_on_finset h𝒜 m hm hS
    have hsum_le : ∑ p ∈ S, (α ^ 2 / 4) * (4 * (m p : ℚ) - (m p : ℚ) ^ 2) ≤
        ∑ p ∈ S, if (m p : ℚ) * α ≤ 2 then (α ^ 2 / 4) * (4 * (m p : ℚ) - (m p : ℚ) ^ 2)
          else 1 - α * (m p : ℚ) + α ^ 2 * (m p : ℚ) :=
      Finset.sum_le_sum fun p _ ↦ langerWeight_ge_quadratic _ α
    have hlin : ∑ p ∈ S, (4 * (m p : ℚ) - (m p : ℚ) ^ 2) =
        3 * (∑ p ∈ S, (m p : ℚ) ^ 2) - 4 * (∑ p ∈ S, ((m p : ℚ) ^ 2 - (m p : ℚ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrew : -α ^ 2 * (𝒜.card : ℚ) +
          ∑ p ∈ S, (α ^ 2 / 4) * (4 * (m p : ℚ) - (m p : ℚ) ^ 2) =
        (α ^ 2 / 4) * (3 * (∑ p ∈ S, (m p : ℚ) ^ 2) - 4 * (𝒜.card : ℚ) ^ 2) := by
      rw [← Finset.mul_sum, hlin, hpair]; ring
    have hnn : 0 ≤ (α ^ 2 / 4) * (3 * (∑ p ∈ S, (m p : ℚ) ^ 2) - 4 * (𝒜.card : ℚ) ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · push Not at hcond
    rcases hcond with ⟨p₀, hp₀⟩
    exact case2_high_mult h𝒜 m hm hS hα0 hα1 hp₀ (hgap p₀)

end CombinatorialReduction

section GeneralPosition

private lemma exists_dualVec_of_finrank_two {L : Subspace ℂ (Fin 3 → ℂ)}
    (hL : Module.finrank ℂ L.submodule = 2) :
    ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ ∀ p : ℙ ℂ (Fin 3 → ℂ), p ∈ L ↔ p.rep ⬝ᵥ a = 0 := by
  let b := Module.finBasisOfFinrankEq ℂ L.submodule hL
  have hli : LinearIndependent ℂ ![(b 0 : Fin 3 → ℂ), (b 1 : Fin 3 → ℂ)] := by
    have hcomp : (![(b 0 : Fin 3 → ℂ), (b 1 : Fin 3 → ℂ)] : Fin 2 → Fin 3 → ℂ) = Subtype.val ∘ b :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hcomp]; exact b.linearIndependent.map' L.submodule.subtype (Submodule.ker_subtype _)
  let a : Fin 3 → ℂ := crossProduct (b 0) (b 1)
  have ha0 : a ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hli
  let f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := (· ⬝ᵥ a),
      map_add' := fun u v ↦ add_dotProduct u v a,
      map_smul' := fun c u ↦ by simp [smul_dotProduct] }
  have hle : L.submodule ≤ LinearMap.ker f := fun x hx ↦ by
    have hcomb := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩); dsimp only at hcomb
    rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul] at hcomb
    rw [LinearMap.mem_ker]; change x ⬝ᵥ a = 0
    rw [← hcomb, add_dotProduct, smul_dotProduct, smul_dotProduct]
    change _ • ((b 0 : Fin 3 → ℂ) ⬝ᵥ crossProduct (b 0) (b 1)) +
      _ • ((b 1 : Fin 3 → ℂ) ⬝ᵥ crossProduct (b 0) (b 1)) = 0
    rw [dot_self_cross, dot_cross_self]; simp
  have hsurj : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']; obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0; intro c
    refine ⟨Pi.single i (c * (a i)⁻¹), ?_⟩
    change ∑ j : Fin 3, (Pi.single i (c * (a i)⁻¹) : Fin 3 → ℂ) j * a j = c
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun h ↦ False.elim (h (Finset.mem_univ i)))]; simp [mul_assoc, inv_mul_cancel₀ hi]
  have hker_dim : Module.finrank ℂ (LinearMap.ker f) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn; omega
  have heq : L.submodule = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq hle (hL.trans hker_dim.symm)
  refine ⟨a, ha0, fun p ↦ ?_⟩
  conv_lhs => rw [← p.mk_rep]
  rw [← Subspace.mem_submodule_iff L p.rep_ne_zero, heq, LinearMap.mem_ker]; rfl

private lemma finite_roots_quad (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    {t : ℂ | v 0 + v 1 * t + v 2 * t ^ 2 = 0}.Finite := by
  let P : Polynomial ℂ :=
    Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X + Polynomial.C (v 2) * Polynomial.X ^ 2
  have hP0 : P ≠ 0 := by
    intro hP
    apply hv; ext i; fin_cases i
    · have := congrArg (fun q : Polynomial ℂ ↦ q.coeff 0) hP; simpa [P] using this
    · have := congrArg (fun q : Polynomial ℂ ↦ q.coeff 1) hP; simpa [P] using this
    · have := congrArg (fun q : Polynomial ℂ ↦ q.coeff 2) hP; simpa [P] using this
  refine (P.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
  simpa [P] using ht

private lemma finite_proportional_moment (a : Fin 3 → ℂ) :
    {t : ℂ | ∃ c : ℂ, c • a = ![1, t, t ^ 2]}.Finite := by
  by_cases ha0 : a 0 = 0
  · refine Set.finite_empty.subset fun t ⟨c, hc⟩ ↦ ?_
    have := congr_fun hc 0; simp [ha0] at this
  · refine (Set.finite_singleton (a 1 / a 0)).subset fun t ⟨c, hc⟩ ↦ ?_
    have h0 : c * a 0 = 1 := by simpa using congr_fun hc 0
    have h1 : c * a 1 = t := by simpa using congr_fun hc 1
    rw [Set.mem_singleton_iff, ← h1]
    have hc_eq : c = (a 0)⁻¹ := eq_inv_of_mul_eq_one_left h0
    rw [hc_eq, div_eq_inv_mul]

private lemma vandermonde3_det (t₀ t₁ t₂ : ℂ) :
    (Matrix.of ![![(1 : ℂ), t₀, t₀ ^ 2], ![1, t₁, t₁ ^ 2], ![1, t₂, t₂ ^ 2]]).det =
      (t₁ - t₀) * (t₂ - t₀) * (t₂ - t₁) := by
  simp [Matrix.det_fin_three]; ring

/-- Over `ℂ`, any finite line arrangement `𝒜` with singular locus `S` can be transformed by a
projective change of coordinates in `GL(3, ℂ)` into a family of `|𝒜|` linear forms `ℓ` whose
distinct pairwise intersections all avoid the coordinate axes `{X = 0}, {Y = 0}, {Z = 0}` and
none of whose lines is `{Z = 0}`, while preserving all point multiplicities and `∑ m(p)²`. -/
theorem exists_generalPosition_forms
    {𝒜 : Finset (Subspace ℂ (Fin 3 → ℂ))}
    (h𝒜 : ∀ L ∈ 𝒜, Module.finrank ℂ L.submodule = 2)
    {S : Finset (ℙ ℂ (Fin 3 → ℂ))}
    (m : ℙ ℂ (Fin 3 → ℂ) → ℕ)
    (hm : ∀ p [DecidablePred fun L : Subspace ℂ (Fin 3 → ℂ) ↦ p ∈ L],
      m p = (𝒜.filter fun L ↦ p ∈ L).card)
    (hS : ∀ p, p ∈ S ↔ 2 ≤ m p) :
    ∃ (ℓ : Fin 𝒜.card → (Fin 3 → ℂ)) (pts : Finset (ℙ ℂ (Fin 3 → ℂ))),
      (∀ i, ℓ i ≠ 0) ∧
      (∀ i, ℓ i 0 ≠ 0 ∨ ℓ i 1 ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : ℂ, c • ℓ i ≠ ℓ j) ∧
      (∀ p : ℙ ℂ (Fin 3 → ℂ),
        p ∈ pts ↔ 2 ≤ (Finset.univ.filter fun i ↦ p.rep ⬝ᵥ ℓ i = 0).card) ∧
      (∀ p ∈ pts, p.rep 0 ≠ 0 ∧ p.rep 1 ≠ 0 ∧ p.rep 2 ≠ 0) ∧
      (∀ p : ℙ ℂ (Fin 3 → ℂ), ∃ q : ℙ ℂ (Fin 3 → ℂ),
        (Finset.univ.filter fun i ↦ p.rep ⬝ᵥ ℓ i = 0).card = m q) ∧
      ∑ p ∈ pts, ((Finset.univ.filter fun i ↦ p.rep ⬝ᵥ ℓ i = 0).card : ℚ) ^ 2 =
        ∑ p ∈ S, (m p : ℚ) ^ 2 := by classical
  have hdual : ∀ L : 𝒜, ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ ∀ p : ℙ ℂ (Fin 3 → ℂ), p ∈ L.val ↔
      p.rep ⬝ᵥ a = 0 :=
    fun L ↦ exists_dualVec_of_finrank_two (h𝒜 L.val L.property)
  let aOf : 𝒜 → (Fin 3 → ℂ) := fun L ↦ (hdual L).choose
  have haOf_ne : ∀ L : 𝒜, aOf L ≠ 0 := fun L ↦ (hdual L).choose_spec.1
  have haOf_iff : ∀ (L : 𝒜) (p : ℙ ℂ (Fin 3 → ℂ)), p ∈ L.val ↔ p.rep ⬝ᵥ aOf L = 0 :=
    fun L ↦ (hdual L).choose_spec.2
  let B₁ : Set ℂ := ⋃ p ∈ S, {t : ℂ | p.rep 0 + p.rep 1 * t + p.rep 2 * t ^ 2 = 0}
  let B₂ : Set ℂ := ⋃ L : 𝒜, {t : ℂ | ∃ c : ℂ, c • aOf L = ![1, t, t ^ 2]}
  have hB_fin : (B₁ ∪ B₂).Finite :=
    (S.finite_toSet.biUnion fun p _ ↦ finite_roots_quad p.rep p.rep_ne_zero).union
      (Set.finite_iUnion fun L ↦ finite_proportional_moment (aOf L))
  have hInf : (B₁ ∪ B₂)ᶜ.Infinite := hB_fin.infinite_compl
  obtain ⟨t₀, ht₀⟩ := hInf.nonempty
  obtain ⟨t₁, ht₁, h10⟩ := (hInf.sdiff (Set.finite_singleton t₀)).nonempty
  obtain ⟨t₂, ht₂, h201⟩ := (hInf.sdiff ((Set.finite_singleton t₁).insert t₀)).nonempty
  have h10' : t₁ ≠ t₀ := fun h ↦ h10 (Set.mem_singleton_iff.mpr h)
  have h20' : t₂ ≠ t₀ := fun h ↦ h201 (Set.mem_insert_iff.mpr (Or.inl h))
  have h21' : t₂ ≠ t₁ :=
    fun h ↦ h201 (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, t₀, t₀ ^ 2], ![1, t₁, t₁ ^ 2], ![1, t₂, t₂ ^ 2]]
  have hdet : M.det ≠ 0 := by
    rw [vandermonde3_det]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h10') (sub_ne_zero.mpr h20'))
      (sub_ne_zero.mpr h21')
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let eM : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin M) (Matrix.mulVecLin M⁻¹)
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv M hM_unit, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul M hM_unit, Matrix.mulVecLin_one])
  have heM_apply : ∀ v : Fin 3 → ℂ, eM v = M.mulVec v := fun _ ↦ rfl
  let φ : ℙ ℂ (Fin 3 → ℂ) ≃ ℙ ℂ (Fin 3 → ℂ) :=
    { toFun := map (eM : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) eM.injective,
      invFun := map (eM.symm : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) eM.symm.injective,
      left_inv := fun p ↦ by
        induction p using ind with | h v hv =>
        simp [map_mk]
      right_inv := fun p ↦ by
        induction p using ind with | h v hv =>
        simp [map_mk] }
  let idx : Fin 𝒜.card ≃ 𝒜 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒜)).symm
  let ℓ : Fin 𝒜.card → (Fin 3 → ℂ) := fun i ↦ M⁻¹.transpose.mulVec (aOf (idx i))
  have hdot : ∀ (v : Fin 3 → ℂ) (i : Fin 𝒜.card), (M.mulVec v) ⬝ᵥ ℓ i = v ⬝ᵥ aOf (idx i) := by
    intro v i
    change (M.mulVec v) ⬝ᵥ (M⁻¹.transpose.mulVec (aOf (idx i))) = v ⬝ᵥ aOf (idx i)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  have hrep_map : ∀ p : ℙ ℂ (Fin 3 → ℂ), ∃ c : ℂ, c ≠ 0 ∧ (φ p).rep = c • M.mulVec p.rep := by
    intro p
    have hmk : mk ℂ (φ p).rep (φ p).rep_ne_zero = mk ℂ (M.mulVec p.rep)
        (by rw [← heM_apply]; exact eM.map_ne_zero_iff.mpr p.rep_ne_zero) := by
      rw [mk_rep]
      change map (eM : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) eM.injective p = _
      conv_lhs => rw [← mk_rep p]
      rfl
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    refine ⟨c, ?_, hc.symm⟩
    intro hc0; subst hc0; exact (φ p).rep_ne_zero (by simpa using hc.symm)
  have hdot_rep : ∀ (p : ℙ ℂ (Fin 3 → ℂ)) (i : Fin 𝒜.card),
      (φ p).rep ⬝ᵥ ℓ i = 0 ↔ p ∈ (idx i).val := by
    intro p i
    rcases hrep_map p with ⟨c, hc0, hceq⟩
    rw [hceq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc0, hdot, haOf_iff]
  have hcard_eq : ∀ p : ℙ ℂ (Fin 3 → ℂ),
      (Finset.univ.filter fun i ↦ (φ p).rep ⬝ᵥ ℓ i = 0).card = m p := by
    intro p; rw [hm p]
    refine Finset.card_bij (fun i _ ↦ (idx i).val) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter] at hi ⊢
      exact ⟨(idx i).property, (hdot_rep p i).mp hi.2⟩
    · intro i₁ _ i₂ _ h; exact idx.injective (Subtype.ext h)
    · intro L hL; rw [Finset.mem_filter] at hL
      refine ⟨idx.symm ⟨L, hL.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hdot_rep]; simpa using hL.2
      · simp
  refine ⟨ℓ, S.image φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h0
    apply haOf_ne (idx i)
    have h1 := congrArg (M.transpose.mulVec) h0
    simp only [ℓ, Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul M hM_unit, Matrix.transpose_one, Matrix.one_mulVec] at h1
    exact h1
  · intro i; by_contra hnot; push Not at hnot
    rcases hnot with ⟨h0, h1⟩
    have hmul : M.transpose.mulVec (ℓ i) = aOf (idx i) := by
      simp only [ℓ, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul M hM_unit, Matrix.transpose_one, Matrix.one_mulVec]
    have h2 : ℓ i 2 ≠ 0 := by
      intro h2; apply haOf_ne (idx i); rw [← hmul]
      have hℓ0 : ℓ i = 0 := by ext j; fin_cases j <;> assumption
      rw [hℓ0, Matrix.mulVec_zero]
    have hprop : (ℓ i 2)⁻¹ • aOf (idx i) = ![1, t₂, t₂ ^ 2] := by
      ext j; rw [← hmul]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, h0, h1, mul_zero, zero_add, Matrix.transpose_apply]
      fin_cases j
      · simp [M, inv_mul_cancel₀ h2]
      · simp [M, mul_comm t₂, inv_mul_cancel_left₀ h2]
      · simp [M, mul_comm (t₂ ^ 2), inv_mul_cancel_left₀ h2]
    exact ht₂ (Or.inr (Set.mem_iUnion.mpr ⟨idx i, ⟨(ℓ i 2)⁻¹, hprop⟩⟩))
  · intro i j hij c hc
    have hmul : c • aOf (idx i) = aOf (idx j) := by
      have := congrArg M.transpose.mulVec hc
      simp only [ℓ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul M hM_unit, Matrix.transpose_one, Matrix.one_mulVec] at this
      exact this
    have hc0 : c ≠ 0 := by
      intro hc0; subst hc0; exact haOf_ne (idx j) (by simpa using hmul.symm)
    have hL_eq : (idx i).val = (idx j).val := by
      apply Subspace.ext; ext p
      change p ∈ (idx i).val ↔ p ∈ (idx j).val
      rw [haOf_iff, haOf_iff, ← hmul, dotProduct_smul, smul_eq_mul, mul_eq_zero,
        or_iff_right hc0]
    exact hij (idx.injective (Subtype.ext hL_eq))
  · intro q; obtain ⟨p, rfl⟩ := φ.surjective q; rw [Finset.mem_image]; constructor
    · rintro ⟨p', hp', hpp'⟩
      rw [← φ.injective hpp', hcard_eq p']; exact (hS p').mp hp'
    · intro h2; rw [hcard_eq p] at h2; exact ⟨p, (hS p).mpr h2, rfl⟩
  · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases hrep_map p with ⟨c, hc0, hceq⟩
    have havoid : ∀ t ∈ (B₁ ∪ B₂)ᶜ, p.rep 0 + p.rep 1 * t + p.rep 2 * t ^ 2 ≠ 0 := fun t ht h0 ↦
      ht (Or.inl (Set.mem_biUnion hp h0))
    rw [hceq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M]
      exact mul_ne_zero hc0 (fun h ↦ havoid t₀ ht₀ (by simp at h; linear_combination h))
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M]
      exact mul_ne_zero hc0 (fun h ↦ havoid t₁ ht₁ (by simp at h; linear_combination h))
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M]
      exact mul_ne_zero hc0 (fun h ↦ havoid t₂ ht₂ (by simp at h; linear_combination h))
  · intro q; obtain ⟨p, rfl⟩ := φ.surjective q; exact ⟨p, hcard_eq p⟩
  · rw [Finset.sum_image (fun x _ y _ h ↦ φ.injective h)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hcard_eq p]

end GeneralPosition

end Projectivization
