module

public import PaperLib.Combinatorics.SetFamily.SteinerCoverFree

import PaperLib.Combinatorics.BlockDesign.SteinerTriple
import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Maximum Uniform `2`-Cover-Free Set Families and Steiner System Rigidity

This module proves the full **Erdős–Frankl–Füredi Theorem** (1982) characterizing the maximum
cardinality and extremal configurations of `k`-uniform `2`-cover-free set families (`k ≥ 2`) on a
finite ground set of size `n > k + 1`:

1. **Even-uniformity equality rigidity (`k = 2 * t`, `t ≥ 2`, `2 * t + 1 < n`)**: if a
   `(2 * t)`-uniform `2`-cover-free family `ℱ ⊆ X.powersetCard (2 * t)` on `#X = n` attains
   `#ℱ * (2 * t - 1).choose t = (n - 1).choose t`, then `ℱ` is obtained by adjoining a common apex
   `x ∈ X` to a Steiner system `S(t, 2 * t - 1, n - 1)` on `X.erase x` via the polynomial degree
   equation on `(t - 1)`-subsets and Lovász's Kruskal–Katona shadow rigidity theorem.
2. **Even and odd Erdős–Frankl–Füredi theorems**:
   - Even uniformity `k = 2 * t` (`1 ≤ t`, `n ≥ 2` when `t = 1` and `2 * t + 1 < n` when `2 ≤ t`):
     `#ℱ * (2 * t - 1).choose t ≤ (n - 1).choose t` (equivalently
     `(#ℱ : 𝕜) ≤ ((n - 1).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜)` over any ordered semifield),
     with equality iff `ℱ = 𝒮.image (insert x)` for some `x ∈ X` and Steiner system
     `S(t, 2 * t - 1, n - 1)` on `X.erase x`.
   - Odd uniformity `k = 2 * t - 1` (`1 ≤ t`, `2 * t < n` or `t = 1 ∧ 1 ≤ n`), reduced via
     fresh-element coning: `#ℱ * (2 * t - 1).choose t ≤ n.choose t` (equivalently
     `(#ℱ : 𝕜) ≤ (n.choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜)`), with equality iff `ℱ` is a
     Steiner system `S(t, 2 * t - 1, n)` on `X` (`Finset.IsSteinerSystem t (2 * t - 1) ℱ` on
     `[Fintype α]`).
   - Unified parity-dispatch theorem (`k ≥ 2`, `k + 1 < n`) on both `X : Finset α` and
     `[Fintype α]` (`Set.Sized`), in multiplicative, floor-division, and exact semifield-division
     forms.
3. **Sharpness and threshold counterexample witnesses**:
   - Exact attainment at `(k, n) = (3, 7)` (Fano plane `S(2, 3, 7)`, `#ℱ = 7`) and `(k, n) = (4, 8)`
     (coned Fano plane, `#ℱ = 7`).
   - Threshold necessity witnesses at `(k, n) = (3, 4)` and `(k, n) = (4, 5)`, showing that
     `k + 1 < n` cannot be relaxed to `k + 1 ≤ n` in the Steiner rigidity characterization.

## Main declarations

- `Finset.card_mul_choose_le_of_even_isCoverFree_two`,
  `Finset.card_le_choose_div_of_even_isCoverFree_two`,
  `Finset.cast_card_le_choose_div_of_even_isCoverFree_two`,
  `Finset.card_mul_choose_eq_iff_of_even_isCoverFree_two`,
  `Finset.cast_card_eq_choose_div_iff_of_even_isCoverFree_two`,
  `Finset.card_mul_choose_le_of_sized_even_isCoverFree_two`,
  `Finset.cast_card_le_choose_div_of_sized_even_isCoverFree_two`,
  `Finset.card_mul_choose_eq_iff_of_sized_even_isCoverFree_two`,
  `Finset.cast_card_eq_choose_div_iff_of_sized_even_isCoverFree_two`: even-uniformity
  Erdős–Frankl–Füredi bounds and Steiner-cone equality characterizations (`k = 2 * t`).
- `Finset.card_mul_choose_le_of_odd_isCoverFree_two`,
  `Finset.card_le_choose_div_of_odd_isCoverFree_two`,
  `Finset.cast_card_le_choose_div_of_odd_isCoverFree_two`,
  `Finset.card_mul_choose_eq_iff_of_odd_isCoverFree_two`,
  `Finset.cast_card_eq_choose_div_iff_of_odd_isCoverFree_two`,
  `Finset.card_mul_choose_le_of_sized_odd_isCoverFree_two`,
  `Finset.cast_card_le_choose_div_of_sized_odd_isCoverFree_two`,
  `Finset.card_mul_choose_eq_iff_of_sized_odd_isCoverFree_two`,
  `Finset.cast_card_eq_choose_div_iff_of_sized_odd_isCoverFree_two`: odd-uniformity
  Erdős–Frankl–Füredi bounds and Steiner-system equality characterizations (`k = 2 * t - 1`).
- `Finset.card_mul_choose_le_of_uniform_isCoverFree_two`,
  `Finset.card_le_choose_div_of_uniform_isCoverFree_two`,
  `Finset.cast_card_le_choose_div_of_uniform_isCoverFree_two`,
  `Finset.card_mul_choose_eq_iff_of_uniform_isCoverFree_two`,
  `Finset.cast_card_eq_choose_div_iff_of_uniform_isCoverFree_two`,
  `Finset.card_mul_choose_le_of_sized_isCoverFree_two`,
  `Finset.card_le_choose_div_of_sized_isCoverFree_two`,
  `Finset.cast_card_le_choose_div_of_sized_isCoverFree_two`,
  `Finset.card_mul_choose_eq_iff_of_sized_isCoverFree_two`,
  `Finset.cast_card_eq_choose_div_iff_of_sized_isCoverFree_two`: unified `k`-uniform
  Erdős–Frankl–Füredi theorems (`2 ≤ k`, `k + 1 < n`).
- `Finset.exists_odd_isCoverFree_two_fano_seven`,
  `Finset.exists_even_isCoverFree_two_coned_fano_eight`,
  `Finset.exists_odd_isCoverFree_two_counterexample_fin_four`,
  `Finset.exists_even_isCoverFree_two_counterexample_fin_five`: `[Nontrivial]` attainment and
  threshold-sharpness witnesses.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Equality Rigidity for Even Uniformity (`t ≥ 2`) -/

section EvenRigidity

private def gammaExt {α : Type*} [DecidableEq α] (X : Finset α) (ℱ : Finset (Finset α))
    (B : Finset α) : Finset α :=
  (X \ B).filter (fun e ↦ 1 < #(ℱ.filter (insert e B ⊆ ·)))

private def omegaExt {α : Type*} [DecidableEq α] (X : Finset α) (ℱ : Finset (Finset α))
    (B : Finset α) : Finset α :=
  (X \ B).filter (fun e ↦ #(ℱ.filter (insert e B ⊆ ·)) = 1)

private lemma existsUnique_block_insert_insert {α : Type*} [DecidableEq α]
    {X : Finset α} {t n : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 < n) (hX : #X = n)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t))
    (hA_deg : ∀ A ∈ X.powersetCard t,
      1 ≤ #(ℱ.filter (A ⊆ ·)) ∧ (1 < #(ℱ.filter (A ⊆ ·)) → #(ℱ.filter (A ⊆ ·)) * t = n - t))
    (hint_le : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → #(F₁ ∩ F₂) ≤ t)
    {B : Finset α} (hB : B ∈ X.powersetCard (t - 1))
    {e y : α} (he : e ∈ gammaExt X ℱ B) (hy : y ∈ (X \ B).erase e) :
    ∃! F, F ∈ ℱ ∧ insert e (insert y B) ⊆ F := by
  obtain ⟨hBX, hBc⟩ := mem_powersetCard.mp hB
  obtain ⟨heXB, he_gt⟩ := mem_filter.mp he
  obtain ⟨hye, hyXB⟩ := mem_erase.mp hy
  have hins_mem : insert e B ∈ X.powersetCard t := mem_powersetCard.mpr
    ⟨insert_subset (mem_sdiff.mp heXB).1 hBX,
      by rw [card_insert_of_notMem (mem_sdiff.mp heXB).2, hBc]; omega⟩
  have hXB_card : #(X \ B) = n - t + 1 := by rw [card_sdiff_of_subset hBX, hX, hBc]; omega
  let Se := ℱ.filter (insert e B ⊆ ·)
  have hSe_mul : #Se * t = n - t := (hA_deg _ hins_mem).2 he_gt
  let fib (F : Finset α) : Finset α := (F \ B).erase e
  have hfib_sub : ∀ F ∈ Se, fib F ⊆ (X \ B).erase e ∧ #(fib F) = t := fun F hF ↦ by
    obtain ⟨hFℱ, heBF⟩ := mem_filter.mp hF
    obtain ⟨hFX, hFc⟩ := mem_powersetCard.mp (hsub hFℱ)
    have hBF : B ⊆ F := (subset_insert e B).trans heBF
    have he_mem : e ∈ F \ B := mem_sdiff.mpr ⟨heBF (mem_insert_self e B), (mem_sdiff.mp heXB).2⟩
    exact ⟨erase_subset_erase e (sdiff_subset_sdiff hFX Subset.rfl),
      by rw [card_erase_of_mem he_mem, card_sdiff_of_subset hBF, hFc, hBc]; omega⟩
  have hfib_disj : (Se : Set (Finset α)).PairwiseDisjoint fib := by
    intro F₁ h₁ F₂ h₂ hne; rw [Function.onFun, disjoint_left]; intro z hz₁ hz₂
    obtain ⟨hze, hz₁s⟩ := mem_erase.mp hz₁; obtain ⟨_, hz₂s⟩ := mem_erase.mp hz₂
    obtain ⟨hF₁ℱ, heBF₁⟩ := mem_filter.mp h₁; obtain ⟨hF₂ℱ, heBF₂⟩ := mem_filter.mp h₂
    have hsub_int : insert z (insert e B) ⊆ F₁ ∩ F₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hz₁s).1, (mem_sdiff.mp hz₂s).1⟩)
        (subset_inter heBF₁ heBF₂)
    have hzn_eB : z ∉ insert e B := by
      rw [mem_insert, not_or]; exact ⟨hze, (mem_sdiff.mp hz₁s).2⟩
    have hcard_ins : #(insert z (insert e B)) = t + 1 := by
      rw [card_insert_of_notMem hzn_eB, (mem_powersetCard.mp hins_mem).2]
    have hle := hint_le F₁ hF₁ℱ F₂ hF₂ℱ hne; have := card_le_card hsub_int; omega
  have hbiU_eq : Se.biUnion fib = (X \ B).erase e :=
    eq_of_subset_of_card_le (biUnion_subset.mpr fun F hF ↦ (hfib_sub F hF).1) (by
      rw [card_biUnion hfib_disj, sum_congr rfl (fun F hF ↦ (hfib_sub F hF).2), sum_const,
        smul_eq_mul, hSe_mul, card_erase_of_mem heXB, hXB_card]; omega)
  obtain ⟨F₀, hF₀Se, hy_fib⟩ := mem_biUnion.mp (hbiU_eq.symm ▸ hy)
  obtain ⟨hF₀ℱ, heBF₀⟩ := mem_filter.mp hF₀Se
  have hyF₀ : y ∈ F₀ := (mem_sdiff.mp (mem_of_mem_erase hy_fib)).1
  refine ⟨F₀, ⟨hF₀ℱ, insert_subset (heBF₀ (mem_insert_self e B))
    (insert_subset hyF₀ ((subset_insert e B).trans heBF₀))⟩, fun F₁ ⟨hF₁ℱ, hsub₁⟩ ↦ ?_⟩
  by_contra hne
  have hsub_int : insert e (insert y B) ⊆ F₁ ∩ F₀ :=
    subset_inter hsub₁ (insert_subset (heBF₀ (mem_insert_self e B))
      (insert_subset hyF₀ ((subset_insert e B).trans heBF₀)))
  have hynB : y ∉ B := (mem_sdiff.mp hyXB).2
  have hen_yB : e ∉ insert y B := by
    rw [mem_insert, not_or]; exact ⟨hye.symm, (mem_sdiff.mp heXB).2⟩
  have hc_ins : #(insert e (insert y B)) = t + 1 := by
    rw [card_insert_of_notMem hen_yB, card_insert_of_notMem hynB, hBc]; omega
  have hle := hint_le F₁ hF₁ℱ F₀ hF₀ℱ hne; have := card_le_card hsub_int; omega

private lemma sum_degΓ_pairs_eq {α : Type*} [DecidableEq α] {X : Finset α}
    {ℱ : Finset (Finset α)} {B : Finset α}
    (hcover : ∀ e ∈ gammaExt X ℱ B, ∀ y ∈ (X \ B).erase e,
      ∃! F, F ∈ ℱ ∧ insert e (insert y B) ⊆ F) :
    ∑ F ∈ ℱ.filter (B ⊆ ·), #((F \ B) ∩ gammaExt X ℱ B) * (#((F \ B) ∩ gammaExt X ℱ B) - 1) =
      #(gammaExt X ℱ B) * (#(gammaExt X ℱ B) - 1) := by
  let ΓB := gammaExt X ℱ B
  let ℱB := ℱ.filter (B ⊆ ·)
  have hpair_card : ∀ S : Finset α, #(S.offDiag) = #S * (#S - 1) := fun S ↦ by
    rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [← hpair_card ΓB]
  have hcongr_off : ∑ F ∈ ℱB, #((F \ B) ∩ ΓB) * (#((F \ B) ∩ ΓB) - 1) =
      ∑ F ∈ ℱB, #(((F \ B) ∩ ΓB).offDiag) :=
    sum_congr rfl fun F _ ↦ (hpair_card _).symm
  rw [hcongr_off]
  calc ∑ F ∈ ℱB, #(((F \ B) ∩ ΓB).offDiag)
      = ∑ F ∈ ℱB, ∑ p ∈ ΓB.offDiag, if p.1 ∈ F ∧ p.2 ∈ F then 1 else 0 :=
        sum_congr rfl fun F _ ↦ by
          rw [← card_filter]; congr 1; ext ⟨e₁, e₂⟩
          simp only [mem_filter, mem_offDiag, mem_inter, mem_sdiff]
          exact ⟨fun ⟨⟨⟨h1F, _⟩, h1Γ⟩, ⟨⟨h2F, _⟩, h2Γ⟩, hne⟩ ↦ ⟨⟨h1Γ, h2Γ, hne⟩, h1F, h2F⟩,
            fun ⟨⟨h1Γ, h2Γ, hne⟩, h1F, h2F⟩ ↦
              ⟨⟨⟨h1F, (mem_sdiff.mp (mem_filter.mp h1Γ).1).2⟩, h1Γ⟩,
                ⟨⟨h2F, (mem_sdiff.mp (mem_filter.mp h2Γ).1).2⟩, h2Γ⟩, hne⟩⟩
    _ = ∑ p ∈ ΓB.offDiag, ∑ F ∈ ℱB, if p.1 ∈ F ∧ p.2 ∈ F then 1 else 0 := sum_comm
    _ = ∑ _p ∈ ΓB.offDiag, 1 := sum_congr rfl fun ⟨e₁, e₂⟩ hp ↦ by
          obtain ⟨he₁, he₂, hne⟩ := mem_offDiag.mp hp
          obtain ⟨F₀, ⟨hF₀ℱ, hsub₀⟩, huniq⟩ := hcover e₁ he₁ e₂
            (mem_erase.mpr ⟨hne.symm, (mem_filter.mp he₂).1⟩)
          rw [← card_filter]
          have hsing : ℱB.filter (fun F ↦ e₁ ∈ F ∧ e₂ ∈ F) = {F₀} := by
            ext F; simp only [ℱB, mem_filter, mem_singleton]
            exact ⟨fun ⟨⟨hFℱ, hBF⟩, h1F, h2F⟩ ↦
              huniq F ⟨hFℱ, insert_subset h1F (insert_subset h2F hBF)⟩,
              fun hFF₀ ↦ ⟨⟨hFF₀ ▸ hF₀ℱ,
                ((subset_insert e₂ B).trans (subset_insert e₁ _)).trans (hFF₀ ▸ hsub₀)⟩,
                (hFF₀ ▸ hsub₀) (mem_insert_self _ _),
                (hFF₀ ▸ hsub₀) (mem_insert_of_mem (mem_insert_self _ _))⟩⟩
          rw [hsing, card_singleton]
    _ = #(ΓB.offDiag) := by simp

private lemma gammaExt_card_dichotomy_of_identities {α : Type*} {t n g ω : ℕ}
    (hn : 2 * t + 1 < n) {ℱB : Finset (Finset α)} {degΓ : Finset α → ℕ}
    (hsum_card : g + ω = n - t + 1)
    (hdeg_le_t1 : ∀ F ∈ ℱB, degΓ F ≤ t + 1) (hdeg_le_g : ∀ F ∈ ℱB, degΓ F ≤ g)
    (hsum_Γ_mul : (∑ F ∈ ℱB, degΓ F) * t = g * (n - t))
    (hsum_Ω : ∑ F ∈ ℱB, (t + 1 - degΓ F) = ω)
    (hsum_pairs : ∑ F ∈ ℱB, degΓ F * (degΓ F - 1) = g * (g - 1)) :
    g = 0 ∨ g = 1 ∨ g = n - t + 1 := by
  have hpoly_zero : ∑ F ∈ ℱB, ((degΓ F : ℝ) - (g : ℝ)) * ((t + 1 : ℝ) - (degΓ F : ℝ)) = 0 := by
    have h1_r : (∑ F ∈ ℱB, (degΓ F : ℝ)) * (t : ℝ) = (g : ℝ) * ((n - t : ℕ) : ℝ) :=
      by exact_mod_cast hsum_Γ_mul
    have h2_r : ∑ F ∈ ℱB, ((t + 1 : ℝ) - (degΓ F : ℝ)) = (ω : ℝ) := by
      rw [← hsum_Ω, Nat.cast_sum]
      exact sum_congr rfl fun F hF ↦
        by rw [Nat.cast_sub (hdeg_le_t1 F hF), Nat.cast_add, Nat.cast_one]
    have h3_r : ∑ F ∈ ℱB, (degΓ F : ℝ) * ((degΓ F : ℝ) - 1) = (g : ℝ) * ((g : ℝ) - 1) := by
      have hid_n : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := fun m ↦ by
        rcases m with _ | k
        · simp
        · simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      calc ∑ F ∈ ℱB, (degΓ F : ℝ) * ((degΓ F : ℝ) - 1)
          = ∑ F ∈ ℱB, ((degΓ F * (degΓ F - 1) : ℕ) : ℝ) := sum_congr rfl fun F _ ↦ (hid_n _).symm
        _ = ((g * (g - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_pairs
        _ = (g : ℝ) * ((g : ℝ) - 1) := hid_n g
    have hcard_r : (g : ℝ) + (ω : ℝ) = ((n - t : ℕ) : ℝ) + 1 := by
      have : ((g + ω : ℕ) : ℝ) = ((n - t + 1 : ℕ) : ℝ) := by exact_mod_cast hsum_card
      push_cast at this; exact this
    have hexp : ∑ F ∈ ℱB, ((degΓ F : ℝ) - (g : ℝ)) * ((t + 1 : ℝ) - (degΓ F : ℝ)) =
        (t : ℝ) * (∑ F ∈ ℱB, (degΓ F : ℝ)) -
          (∑ F ∈ ℱB, (degΓ F : ℝ) * ((degΓ F : ℝ) - 1)) -
          (g : ℝ) * (∑ F ∈ ℱB, ((t + 1 : ℝ) - (degΓ F : ℝ))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun F _ ↦ by ring
    rw [hexp, mul_comm (t : ℝ), h1_r, h3_r, h2_r]; nlinarith
  have hnonpos : ∀ F ∈ ℱB,
      ((degΓ F : ℝ) - (g : ℝ)) * ((t + 1 : ℝ) - (degΓ F : ℝ)) ≤ 0 := fun F hF ↦ by
    have h1 : (degΓ F : ℝ) ≤ (g : ℝ) := by exact_mod_cast hdeg_le_g F hF
    have h2 : (degΓ F : ℝ) ≤ (t + 1 : ℝ) := by exact_mod_cast hdeg_le_t1 F hF
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hall_zero : ∀ F ∈ ℱB, degΓ F = g ∨ degΓ F = t + 1 := fun F hF ↦ by
    have hsum_neg : ∑ F ∈ ℱB,
        -(((degΓ F : ℝ) - (g : ℝ)) * ((t + 1 : ℝ) - (degΓ F : ℝ))) = 0 := by
      rw [sum_neg_distrib, hpoly_zero, neg_zero]
    have h0 := (sum_eq_zero_iff_of_nonneg fun G hG ↦ neg_nonneg.mpr (hnonpos G hG)).mp
      hsum_neg F hF
    rcases mul_eq_zero.mp (neg_eq_zero.mp h0) with hA | hB'
    · exact Or.inl (by exact_mod_cast sub_eq_zero.mp hA)
    · exact Or.inr (by exact_mod_cast (sub_eq_zero.mp hB').symm)
  by_cases hge_t1 : t + 1 ≤ g
  · right; right
    have hΩ0 : ω = 0 := by
      rw [← hsum_Ω]; refine sum_eq_zero fun F hF ↦ ?_
      have := hdeg_le_t1 F hF
      rcases hall_zero F hF with hA | hB' <;> omega
    omega
  · by_cases hle1 : g ≤ 1
    · omega
    · exfalso
      have hall_eq_g : ∀ F ∈ ℱB, degΓ F = g := fun F hF ↦ by
        have := hdeg_le_g F hF
        rcases hall_zero F hF with hA | hB' <;> omega
      have hpairs_eq : #ℱB * (g * (g - 1)) = g * (g - 1) := by
        calc #ℱB * (g * (g - 1)) = ∑ _F ∈ ℱB, g * (g - 1) := by simp
          _ = ∑ F ∈ ℱB, degΓ F * (degΓ F - 1) := sum_congr rfl fun F hF ↦ by rw [hall_eq_g F hF]
          _ = g * (g - 1) := hsum_pairs
      have hFB_eq1 : #ℱB = 1 := Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (by omega) (by omega)) (hpairs_eq.trans (one_mul _).symm)
      have hΩ_calc : ω = t + 1 - g := by
        rw [← hsum_Ω, sum_congr rfl (fun F hF ↦ by rw [hall_eq_g F hF]), sum_const,
          hFB_eq1, one_smul]
      omega

private lemma gammaExt_card_dichotomy {α : Type*} [DecidableEq α]
    {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t))
    (hA_deg : ∀ A ∈ X.powersetCard t,
      1 ≤ #(ℱ.filter (A ⊆ ·)) ∧ (1 < #(ℱ.filter (A ⊆ ·)) → #(ℱ.filter (A ⊆ ·)) * t = n - t))
    (hint_le : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → #(F₁ ∩ F₂) ≤ t)
    {B : Finset α} (hB : B ∈ X.powersetCard (t - 1)) :
    #(gammaExt X ℱ B) + #(omegaExt X ℱ B) = n - t + 1 ∧
      (#(gammaExt X ℱ B) = 0 ∨ #(gammaExt X ℱ B) = 1 ∨ #(gammaExt X ℱ B) = n - t + 1) := by
  let ΓB := gammaExt X ℱ B
  let ΩB := omegaExt X ℱ B
  obtain ⟨hBX, hBc⟩ := mem_powersetCard.mp hB
  have hins_mem : ∀ {e}, e ∈ X \ B → insert e B ∈ X.powersetCard t := fun {e} he ↦ by
    obtain ⟨heX, heB⟩ := mem_sdiff.mp he
    exact mem_powersetCard.mpr ⟨insert_subset heX hBX,
      by rw [card_insert_of_notMem heB, hBc]; omega⟩
  have hXB_card : #(X \ B) = n - t + 1 := by rw [card_sdiff_of_subset hBX, hX, hBc]; omega
  have hpart : ΓB ∪ ΩB = X \ B := by
    ext e; simp only [ΓB, ΩB, gammaExt, omegaExt, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
    rcases eq_or_lt_of_le (hA_deg _ (hins_mem he)).1 with heq | hlt
    · exact Or.inr ⟨he, heq.symm⟩
    · exact Or.inl ⟨he, hlt⟩
  have hdisj : Disjoint ΓB ΩB := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hsum_card : #ΓB + #ΩB = n - t + 1 := by
    rw [← card_union_of_disjoint hdisj, hpart, hXB_card]
  let ℱB := ℱ.filter (B ⊆ ·)
  have hFB_sdiff : ∀ F ∈ ℱB, F \ B ⊆ X \ B ∧ #(F \ B) = t + 1 := fun F hF ↦ by
    obtain ⟨hFℱ, hBF⟩ := mem_filter.mp hF
    obtain ⟨hFX, hFc⟩ := mem_powersetCard.mp (hsub hFℱ)
    exact ⟨sdiff_subset_sdiff hFX Subset.rfl,
      by rw [card_sdiff_of_subset hBF, hFc, hBc]; omega⟩
  let degΓ (F : Finset α) : ℕ := #((F \ B) ∩ ΓB)
  have hdeg_split : ∀ F ∈ ℱB, degΓ F + #((F \ B) ∩ ΩB) = t + 1 := fun F hF ↦ by
    have hu : ((F \ B) ∩ ΓB) ∪ ((F \ B) ∩ ΩB) = F \ B := by
      rw [← inter_union_distrib_left, hpart, inter_eq_left.mpr (hFB_sdiff F hF).1]
    have hd : Disjoint ((F \ B) ∩ ΓB) ((F \ B) ∩ ΩB) :=
      hdisj.mono inter_subset_right inter_subset_right
    change #((F \ B) ∩ ΓB) + #((F \ B) ∩ ΩB) = t + 1
    rw [← card_union_of_disjoint hd, hu, (hFB_sdiff F hF).2]
  have hinc_eq : ∀ S ⊆ X \ B,
      ∑ F ∈ ℱB, #((F \ B) ∩ S) = ∑ e ∈ S, #(ℱ.filter (insert e B ⊆ ·)) := fun S hS ↦ by
    calc ∑ F ∈ ℱB, #((F \ B) ∩ S)
        = ∑ F ∈ ℱB, ∑ e ∈ S, if e ∈ F \ B then 1 else 0 :=
          sum_congr rfl fun F _ ↦ by rw [← card_filter]; congr 1; ext e; simp [inter_comm]
      _ = ∑ e ∈ S, ∑ F ∈ ℱB, if e ∈ F \ B then 1 else 0 := sum_comm
      _ = ∑ e ∈ S, #(ℱ.filter (insert e B ⊆ ·)) := sum_congr rfl fun e he ↦ by
          have henB : e ∉ B := (mem_sdiff.mp (hS he)).2
          rw [← card_filter]; congr 1; ext F
          simp only [ℱB, mem_filter, mem_sdiff, insert_subset_iff, henB, not_false_eq_true,
            and_true]; tauto
  have hsum_Γ_mul : (∑ F ∈ ℱB, degΓ F) * t = #ΓB * (n - t) := by
    calc (∑ F ∈ ℱB, degΓ F) * t
        = (∑ e ∈ ΓB, #(ℱ.filter (insert e B ⊆ ·))) * t := by rw [hinc_eq ΓB (filter_subset _ _)]
      _ = ∑ e ∈ ΓB, #(ℱ.filter (insert e B ⊆ ·)) * t := sum_mul _ _ _
      _ = ∑ _e ∈ ΓB, (n - t) := sum_congr rfl fun e he ↦
          (hA_deg _ (hins_mem (mem_filter.mp he).1)).2 (mem_filter.mp he).2
      _ = #ΓB * (n - t) := by simp
  have hsum_Ω : ∑ F ∈ ℱB, (t + 1 - degΓ F) = #ΩB := by
    have hcongr : ∑ F ∈ ℱB, (t + 1 - degΓ F) = ∑ F ∈ ℱB, #((F \ B) ∩ ΩB) :=
      sum_congr rfl fun F hF ↦ by have := hdeg_split F hF; omega
    rw [hcongr, hinc_eq ΩB (filter_subset _ _)]
    calc ∑ e ∈ ΩB, #(ℱ.filter (insert e B ⊆ ·))
        = ∑ _e ∈ ΩB, 1 := sum_congr rfl fun e he ↦ (mem_filter.mp he).2
      _ = #ΩB := by simp
  have hsum_pairs : ∑ F ∈ ℱB, degΓ F * (degΓ F - 1) = #ΓB * (#ΓB - 1) :=
    sum_degΓ_pairs_eq (fun _ he _ hy ↦
      existsUnique_block_insert_insert ht hn hX hsub hA_deg hint_le hB he hy)
  exact ⟨hsum_card, gammaExt_card_dichotomy_of_identities (degΓ := degΓ) hn hsum_card
    (fun F hF ↦ by have := hdeg_split F hF; omega) (fun _ _ ↦ card_le_card inter_subset_right)
    hsum_Γ_mul hsum_Ω hsum_pairs⟩

private lemma sum_card_gammaExt_eq_card_mul {α : Type*} [DecidableEq α]
    {X : Finset α} {t : ℕ} (ht : 2 ≤ t) {ℱ : Finset (Finset α)} :
    ∑ B ∈ X.powersetCard (t - 1), #(gammaExt X ℱ B) =
      #((X.powersetCard t).filter (fun A ↦ 1 < #(ℱ.filter (A ⊆ ·)))) * t := by
  let Γ := (X.powersetCard t).filter (fun A ↦ 1 < #(ℱ.filter (A ⊆ ·)))
  calc ∑ B ∈ X.powersetCard (t - 1), #(gammaExt X ℱ B)
      = ∑ B ∈ X.powersetCard (t - 1), ∑ A ∈ Γ, if B ⊆ A then 1 else 0 :=
        sum_congr rfl fun B hB ↦ by
          obtain ⟨hBX, hBc⟩ := mem_powersetCard.mp hB
          rw [← card_filter]
          refine card_bij (fun e _ ↦ insert e B) (fun e he ↦ ?_) (fun e₁ h₁ e₂ h₂ heq ↦ ?_)
            (fun A hA ↦ ?_)
          · obtain ⟨heXB, hgt⟩ := mem_filter.mp he
            obtain ⟨heX, heB⟩ := mem_sdiff.mp heXB
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
              ⟨insert_subset heX hBX, by rw [card_insert_of_notMem heB, hBc]; omega⟩, hgt⟩,
              subset_insert e B⟩
          · have h1B := (mem_sdiff.mp (mem_filter.mp h₁).1).2
            have h2B := (mem_sdiff.mp (mem_filter.mp h₂).1).2
            have h' := congrArg (fun S : Finset α ↦ S \ B) heq
            simp only [insert_sdiff_of_notMem _ h1B, insert_sdiff_of_notMem _ h2B,
              sdiff_self] at h'
            exact singleton_injective h'
          · obtain ⟨hAΓ, hBA⟩ := mem_filter.mp hA
            obtain ⟨hAt, hgt⟩ := mem_filter.mp hAΓ
            obtain ⟨hAX, hAc⟩ := mem_powersetCard.mp hAt
            obtain ⟨e, he_eq⟩ := card_eq_one.mp
              (by rw [card_sdiff_of_subset hBA, hAc, hBc]; omega : #(A \ B) = 1)
            have heAB : e ∈ A \ B := he_eq ▸ mem_singleton_self e
            have hins : insert e B = A := by
              rw [← singleton_union, ← he_eq, sdiff_union_of_subset hBA]
            exact ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAX (mem_sdiff.mp heAB).1,
              (mem_sdiff.mp heAB).2⟩, hins ▸ hgt⟩, hins⟩
    _ = ∑ A ∈ Γ, ∑ B ∈ X.powersetCard (t - 1), if B ⊆ A then 1 else 0 := sum_comm
    _ = ∑ _A ∈ Γ, t := sum_congr rfl fun A hA ↦ by
          obtain ⟨hAX, hAc⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
          rw [← card_filter]
          have heq : (X.powersetCard (t - 1)).filter (· ⊆ A) = A.powersetCard (t - 1) := by
            ext B; simp only [mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨_, hBc⟩, hBA⟩ ↦ ⟨hBA, hBc⟩,
              fun ⟨hBA, hBc⟩ ↦ ⟨⟨hBA.trans hAX, hBc⟩, hBA⟩⟩
          rw [heq, card_powersetCard, hAc, ← Nat.choose_symm (by omega : t - 1 ≤ t),
            show t - (t - 1) = 1 by omega, Nat.choose_one_right]
    _ = #Γ * t := by simp

private lemma card_shadow_omega_le {α : Type*} [DecidableEq α]
    {X : Finset α} {t n : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 < n) (hX : #X = n)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t))
    (hA_deg : ∀ A ∈ X.powersetCard t,
      1 ≤ #(ℱ.filter (A ⊆ ·)) ∧ (1 < #(ℱ.filter (A ⊆ ·)) → #(ℱ.filter (A ⊆ ·)) * t = n - t))
    (hint_le : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → #(F₁ ∩ F₂) ≤ t)
    (hΓ_card : #((X.powersetCard t).filter (fun A ↦ 1 < #(ℱ.filter (A ⊆ ·)))) =
      (n - 1).choose (t - 1)) :
    #(∂ ((X.powersetCard t).filter (fun A ↦ #(ℱ.filter (A ⊆ ·)) = 1))) ≤
      (n - 1).choose (t - 1) := by
  let Ω := (X.powersetCard t).filter (fun A ↦ #(ℱ.filter (A ⊆ ·)) = 1)
  have hshad_sub : ∂ Ω ⊆ X.powersetCard (t - 1) := by
    intro B hB
    obtain ⟨A, hA, e, heA, rfl⟩ := mem_shadow_iff.mp hB
    obtain ⟨hAX, hAc⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
    exact mem_powersetCard.mpr ⟨(erase_subset e A).trans hAX, by rw [card_erase_of_mem heA, hAc]⟩
  have hshad_Ω_pos : ∀ B ∈ ∂ Ω, 1 ≤ #(omegaExt X ℱ B) := by
    intro B hB
    obtain ⟨A, hA, e, heA, rfl⟩ := mem_shadow_iff.mp hB
    obtain ⟨hAt, hd1⟩ := mem_filter.mp hA
    have heXB : e ∈ X \ A.erase e :=
      mem_sdiff.mpr ⟨(mem_powersetCard.mp hAt).1 heA, notMem_erase e A⟩
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heXB, by rwa [insert_erase heA]⟩⟩
  have hinc_Γ := sum_card_gammaExt_eq_card_mul (X := X) (ℱ := ℱ) ht
  have hsplit_pow : ∑ B ∈ X.powersetCard (t - 1), #(gammaExt X ℱ B) =
      (∑ B ∈ ∂ Ω, #(gammaExt X ℱ B)) + ∑ B ∈ X.powersetCard (t - 1) \ ∂ Ω, #(gammaExt X ℱ B) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hshad_sub]
  have hle_on_shad : ∑ B ∈ ∂ Ω, #(gammaExt X ℱ B) ≤ #(∂ Ω) := by
    calc ∑ B ∈ ∂ Ω, #(gammaExt X ℱ B)
        ≤ ∑ _B ∈ ∂ Ω, 1 := sum_le_sum fun B hB ↦ by
          obtain ⟨hsumB, hdichB⟩ :=
            gammaExt_card_dichotomy ht hn hX hsub hA_deg hint_le (hshad_sub hB)
          have hΩpos : 1 ≤ #(omegaExt X ℱ B) := hshad_Ω_pos B hB
          rcases hdichB with h0 | h1 | hall <;> omega
      _ = #(∂ Ω) := by simp
  have heq_off_shad : ∑ B ∈ X.powersetCard (t - 1) \ ∂ Ω, #(gammaExt X ℱ B) =
      (n.choose (t - 1) - #(∂ Ω)) * (n - t + 1) := by
    have hall_on_comp : ∀ B ∈ X.powersetCard (t - 1) \ ∂ Ω, #(gammaExt X ℱ B) = n - t + 1 := by
      intro B hB
      obtain ⟨hBp, hBn_shad⟩ := mem_sdiff.mp hB
      obtain ⟨hBX, hBc⟩ := mem_powersetCard.mp hBp
      obtain ⟨hsumB, _⟩ := gammaExt_card_dichotomy ht hn hX hsub hA_deg hint_le hBp
      have hΩ0 : #(omegaExt X ℱ B) = 0 := by
        rw [omegaExt, card_eq_zero, filter_eq_empty_iff]
        intro e heXB hd1
        obtain ⟨heX, heB⟩ := mem_sdiff.mp heXB
        have hAΩ : insert e B ∈ Ω := mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨insert_subset heX hBX,
            by rw [card_insert_of_notMem heB, hBc]; omega⟩, hd1⟩
        exact hBn_shad (erase_insert heB ▸ erase_mem_shadow hAΩ (mem_insert_self e B))
      omega
    rw [sum_congr rfl hall_on_comp, sum_const, smul_eq_mul, card_sdiff_of_subset hshad_sub,
      card_powersetCard, hX]
  have habs_id : n.choose (t - 1) * (n - t + 1) = (n - 1).choose (t - 1) * n := by
    have hp := Nat.choose_succ_succ (n - 1) (t - 2)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega,
      show t - 2 + 1 = t - 1 by omega] at hp
    have hm := Nat.choose_succ_right_eq (n - 1) (t - 2)
    rw [show t - 2 + 1 = t - 1 by omega, show n - 1 - (t - 2) = n - t + 1 by omega] at hm
    calc n.choose (t - 1) * (n - t + 1)
        = (n - 1).choose (t - 2) * (n - t + 1) + (n - 1).choose (t - 1) * (n - t + 1) := by
          rw [hp, Nat.add_mul]
      _ = (n - 1).choose (t - 1) * (t - 1) + (n - 1).choose (t - 1) * (n - t + 1) := by rw [hm]
      _ = (n - 1).choose (t - 1) * n := by
          rw [← Nat.mul_add, show t - 1 + (n - t + 1) = n by omega]
  have hshad_le_all : #(∂ Ω) ≤ n.choose (t - 1) :=
    (card_le_card hshad_sub).trans_eq (by rw [card_powersetCard, hX])
  have h1 : (n - 1).choose (t - 1) * t ≤
      #(∂ Ω) + (n.choose (t - 1) - #(∂ Ω)) * (n - t + 1) := by
    calc (n - 1).choose (t - 1) * t
        = #((X.powersetCard t).filter (fun A ↦ 1 < #(ℱ.filter (A ⊆ ·)))) * t := by rw [hΓ_card]
      _ = (∑ B ∈ ∂ Ω, #(gammaExt X ℱ B)) +
            ∑ B ∈ X.powersetCard (t - 1) \ ∂ Ω, #(gammaExt X ℱ B) := by rw [← hinc_Γ, hsplit_pow]
      _ ≤ #(∂ Ω) + (n.choose (t - 1) - #(∂ Ω)) * (n - t + 1) := by
          rw [heq_off_shad]; exact Nat.add_le_add_right hle_on_shad _
  have h2 : #(∂ Ω) + (n.choose (t - 1) - #(∂ Ω)) * (n - t + 1) + #(∂ Ω) * (n - t) =
      (n - 1).choose (t - 1) * t + (n - 1).choose (t - 1) * (n - t) := by
    have hdist : (n.choose (t - 1) - #(∂ Ω)) * (n - t + 1) + #(∂ Ω) * (n - t + 1) =
        n.choose (t - 1) * (n - t + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hshad_le_all]
    have hsplit1 : #(∂ Ω) * (n - t + 1) = #(∂ Ω) * (n - t) + #(∂ Ω) := by ring
    have hsplit2 : (n - 1).choose (t - 1) * n =
        (n - 1).choose (t - 1) * t + (n - 1).choose (t - 1) * (n - t) := by
      rw [← Nat.mul_add, show t + (n - t) = n by omega]
    linarith
  have hmul_le : #(∂ Ω) * (n - t) ≤ (n - 1).choose (t - 1) * (n - t) := by linarith
  exact Nat.le_of_mul_le_mul_right hmul_le (by omega : 0 < n - t)

private lemma shadow_omega_eq_and_apex {α : Type*} {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2)
    (hcard_mul : #ℱ * (2 * t - 1).choose t = (n - 1).choose t) :
    ∃ x ∈ X, ∀ F ∈ ℱ, x ∈ F := by
  classical
  obtain ⟨_, hblocks, hA_deg, hint_le⟩ :=
    (card_mul_choose_le_and_tight_of_even_isCoverFree_two ht hn hX hsub hcf).2 hcard_mul
  let Ω := (X.powersetCard t).filter (fun A ↦ #(ℱ.filter (A ⊆ ·)) = 1)
  let Γ := (X.powersetCard t).filter (fun A ↦ 1 < #(ℱ.filter (A ⊆ ·)))
  let privF (F : Finset α) : Finset (Finset α) :=
    (F.powersetCard t).filter (fun T ↦ #(ℱ.filter (T ⊆ ·)) = 1)
  have hΩ_biUnion : Ω = ℱ.biUnion privF := by
    ext A; simp only [Ω, privF, mem_biUnion, mem_filter, mem_powersetCard]
    refine ⟨fun ⟨⟨_, hAc⟩, hd1⟩ ↦ ?_, fun ⟨F, hF, ⟨hAF, hAc⟩, hd1⟩ ↦
      ⟨⟨hAF.trans (mem_powersetCard.mp (hsub hF)).1, hAc⟩, hd1⟩⟩
    obtain ⟨F, hF⟩ := card_pos.mp (by omega : 0 < #(ℱ.filter (A ⊆ ·)))
    obtain ⟨hFℱ, hAF⟩ := mem_filter.mp hF
    exact ⟨F, hFℱ, ⟨hAF, hAc⟩, hd1⟩
  have hpriv_disj : (ℱ : Set (Finset α)).PairwiseDisjoint privF := by
    intro F₁ h₁ F₂ h₂ hne; rw [Function.onFun, disjoint_left]; intro T hT₁ hT₂
    have hm₁ : F₁ ∈ ℱ.filter (T ⊆ ·) :=
      mem_filter.mpr ⟨h₁, (mem_powersetCard.mp (mem_filter.mp hT₁).1).1⟩
    have hm₂ : F₂ ∈ ℱ.filter (T ⊆ ·) :=
      mem_filter.mpr ⟨h₂, (mem_powersetCard.mp (mem_filter.mp hT₂).1).1⟩
    have hd1 := (mem_filter.mp hT₁).2
    have hle2 : 2 ≤ #(ℱ.filter (T ⊆ ·)) :=
      (card_pair hne).symm ▸ card_le_card (insert_subset hm₁ (singleton_subset_iff.mpr hm₂))
    omega
  have hΩ_card : #Ω = (n - 1).choose t := by
    rw [hΩ_biUnion, card_biUnion hpriv_disj,
      sum_congr rfl (fun F hF ↦ (hblocks F hF).1), sum_const, smul_eq_mul, hcard_mul]
  have hΩ_sized : (Ω : Set (Finset α)).Sized t :=
    fun A hA ↦ (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hshad_Ω_ge : (n - 1).choose (t - 1) ≤ #(∂ Ω) := by
    have hlov := choose_pred_le_card_shadow (by omega : 1 ≤ t)
      (by exact_mod_cast (by omega : t ≤ n - 1) : (t : ℝ) ≤ ((n - 1 : ℕ) : ℝ))
      hΩ_sized (by rw [Ring.choose_natCast, hΩ_card])
    rw [Ring.choose_natCast] at hlov
    exact_mod_cast hlov
  have hΓ_card : #Γ = (n - 1).choose (t - 1) := by
    have hu : Ω ∪ Γ = X.powersetCard t := by
      ext A; simp only [Ω, Γ, mem_union, mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hAt ↦ ?_⟩
      rcases eq_or_lt_of_le (hA_deg A hAt).1 with heq | hlt
      · exact Or.inl ⟨hAt, heq.symm⟩
      · exact Or.inr ⟨hAt, hlt⟩
    have hd : Disjoint Ω Γ := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have htot : #Ω + #Γ = n.choose t := by
      rw [← card_union_of_disjoint hd, hu, card_powersetCard, hX]
    have hp := Nat.choose_succ_succ (n - 1) (t - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega,
      show t - 1 + 1 = t by omega] at hp
    omega
  have hshad_Ω_eq : #(∂ Ω) = (n - 1).choose (t - 1) :=
    le_antisymm (card_shadow_omega_le ht hn hX hsub hA_deg hint_le hΓ_card) hshad_Ω_ge
  obtain ⟨W, hWc, hΩ_pow⟩ := exists_eq_powersetCard_of_card_shadow_eq (by omega : 1 ≤ t)
    (by omega : t ≤ n - 1) hΩ_sized hΩ_card hshad_Ω_eq
  have hWX : W ⊆ X := by
    intro w hw
    obtain ⟨T, hTW, hwT⟩ : ∃ T ∈ W.powersetCard t, w ∈ T := by
      obtain ⟨S, hSW, hSc⟩ := exists_subset_card_eq
        (by rw [card_erase_of_mem hw, hWc]; omega : t - 1 ≤ #(W.erase w))
      exact ⟨insert w S, mem_powersetCard.mpr ⟨insert_subset hw (hSW.trans (erase_subset w W)),
        by rw [card_insert_of_notMem (fun h ↦ notMem_erase w W (hSW h)), hSc]; omega⟩,
        mem_insert_self w S⟩
    rw [← hΩ_pow] at hTW
    exact (mem_powersetCard.mp (mem_filter.mp hTW).1).1 hwT
  obtain ⟨x, hx_eq⟩ :=
    card_eq_one.mp (by rw [card_sdiff_of_subset hWX, hX, hWc]; omega : #(X \ W) = 1)
  have hxXW : x ∈ X \ W := hx_eq ▸ mem_singleton_self x
  obtain ⟨hxX, _⟩ := mem_sdiff.mp hxXW
  refine ⟨x, hxX, fun F hF ↦ ?_⟩
  by_contra hxnF
  obtain ⟨hFX, hFc⟩ := mem_powersetCard.mp (hsub hF)
  have hFW : F ⊆ W := fun z hzF ↦ by
    by_contra hznW
    have hzx : z = x := mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hFX hzF, hznW⟩)
    exact hxnF (hzx ▸ hzF)
  have hpriv_eq_all : privF F = F.powersetCard t := by
    refine Subset.antisymm (filter_subset _ _) fun T hTF ↦ ?_
    have hTW : T ∈ W.powersetCard t := powersetCard_mono hFW hTF
    rw [← hΩ_pow] at hTW
    exact mem_filter.mpr ⟨hTF, (mem_filter.mp hTW).2⟩
  have hpriv_c : #(privF F) = (2 * t - 1).choose t := (hblocks F hF).1
  rw [hpriv_eq_all, card_powersetCard, hFc] at hpriv_c
  have hp := Nat.choose_succ_succ (2 * t - 1) (t - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * t - 1 + 1 = 2 * t by omega,
    show t - 1 + 1 = t by omega] at hp
  have hpos : 0 < (2 * t - 1).choose (t - 1) := Nat.choose_pos (by omega)
  omega

end EvenRigidity

/-! ### 2. The Erdős–Frankl–Füredi Theorem: Even, Odd, and Unified Forms -/

section MainTheorems

variable {α : Type*}

private lemma natCast_le_div_of_mul_le {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m a b : ℕ} (hb : 0 < b) (h : m * b ≤ a) :
    (m : 𝕜) ≤ (a : 𝕜) / (b : 𝕜) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast h

private lemma natCast_eq_div_iff_mul_eq {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {m a b : ℕ} (hb : 0 < b) :
    (m : 𝕜) = (a : 𝕜) / (b : 𝕜) ↔ m * b = a := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')]; exact_mod_cast Iff.rfl

/-- **Erdős–Frankl–Füredi Theorem (Even Uniformity, Multiplicative Bound)**: for `1 ≤ t`, a ground
set `X : Finset α` of cardinality `#X = n` with `2 ≤ n` (when `t = 1`) or `2 * t + 1 < n` (when
`2 ≤ t`), and any `(2 * t)`-uniform `2`-cover-free family `ℱ ⊆ X.powersetCard (2 * t)`,
`#ℱ * (2 * t - 1).choose t ≤ (n - 1).choose t`. -/
theorem card_mul_choose_le_of_even_isCoverFree_two {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < n ∨ (t = 1 ∧ 2 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t ≤ (n - 1).choose t := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hn2 : 2 ≤ n := by rcases hn with h | ⟨_, h⟩ <;> omega
    simpa using (card_le_pred_and_eq_of_two_uniform_isCoverFree_two hX hn2 hsub hcf).1
  · rcases hn with hn' | ⟨rfl, _⟩
    · exact (card_mul_choose_le_and_tight_of_even_isCoverFree_two ht2 hn' hX hsub hcf).1
    · omega

/-- **Erdős–Frankl–Füredi Theorem (Even Uniformity, Floor-Division Bound)**: under the hypotheses
of `card_mul_choose_le_of_even_isCoverFree_two`, `#ℱ ≤ (n - 1).choose t / (2 * t - 1).choose t`. -/
theorem card_le_choose_div_of_even_isCoverFree_two {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < n ∨ (t = 1 ∧ 2 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ ≤ (n - 1).choose t / (2 * t - 1).choose t :=
  Nat.le_div_iff_mul_le (Nat.choose_pos (by omega)) |>.mpr
    (card_mul_choose_le_of_even_isCoverFree_two ht hn hX hsub hcf)

/-- **Erdős–Frankl–Füredi Theorem (Even Uniformity, Exact Semifield Quotient Bound)**: over any
ordered semifield `𝕜`, `(#ℱ : 𝕜) ≤ ((n - 1).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜)`. -/
theorem cast_card_le_choose_div_of_even_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < n ∨ (t = 1 ∧ 2 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) ≤ ((n - 1).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) :=
  natCast_le_div_of_mul_le (Nat.choose_pos (by omega))
    (card_mul_choose_le_of_even_isCoverFree_two ht hn hX hsub hcf)

/-- **Erdős–Frankl–Füredi Equality Characterization (Even Uniformity)**: for `1 ≤ t`, `#X = n`
with `2 * t + 1 < n` (or `t = 1` and `2 ≤ n`), and `ℱ ⊆ X.powersetCard (2 * t)` `2`-cover-free,
`#ℱ * (2 * t - 1).choose t = (n - 1).choose t` holds if and only if `ℱ = 𝒮.image (insert x)` for
some common apex `x ∈ X` and Steiner system `S(t, 2 * t - 1, n - 1)` on `X.erase x`. -/
theorem card_mul_choose_eq_iff_of_even_isCoverFree_two [DecidableEq α] {X : Finset α} {t n : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 < n ∨ (t = 1 ∧ 2 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t = (n - 1).choose t ↔
      ∃ x ∈ X, ∃ 𝒮 : Finset (Finset α),
        IsSteinerSystemOn t (2 * t - 1) (X.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · have hn2 : 2 ≤ n := by rcases hn with h | ⟨_, h⟩ <;> omega
      have heq' : #ℱ = n - 1 := by simpa using heq
      exact (card_le_pred_and_eq_of_two_uniform_isCoverFree_two hX hn2 hsub hcf).2 heq'
    · have hn' : 2 * t + 1 < n := by rcases hn with h | ⟨rfl, _⟩ <;> omega
      obtain ⟨_, _, _, hint_le⟩ :=
        (card_mul_choose_le_and_tight_of_even_isCoverFree_two ht2 hn' hX hsub hcf).2 heq
      obtain ⟨x, hxX, hx_all⟩ := shadow_omega_eq_and_apex ht2 hn' hX hsub hcf heq
      let 𝒮 := ℱ.image (fun F ↦ F.erase x)
      have hℱ_eq : ℱ = 𝒮.image (insert x) := by
        ext F; simp only [𝒮, mem_image]
        refine ⟨fun hF ↦ ⟨F.erase x, ⟨F, hF, rfl⟩, insert_erase (hx_all F hF)⟩, ?_⟩
        rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
        rwa [insert_erase (hx_all G hG)]
      have her_inj : Set.InjOn (fun F : Finset α ↦ F.erase x) (ℱ : Set (Finset α)) := by
        intro F₁ h₁ F₂ h₂ h_eq
        calc F₁ = insert x (F₁.erase x) := (insert_erase (hx_all F₁ h₁)).symm
          _ = insert x (F₂.erase x) := congrArg (insert x) h_eq
          _ = F₂ := insert_erase (hx_all F₂ h₂)
      have h𝒮_card : #𝒮 = #ℱ := card_image_of_injOn her_inj
      have h𝒮_sub : ∀ S ∈ 𝒮, S ⊆ X.erase x ∧ #S = 2 * t - 1 := by
        intro S hS
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hS
        obtain ⟨hFX, hFc⟩ := mem_powersetCard.mp (hsub hF)
        exact ⟨erase_subset_erase x hFX, by rw [card_erase_of_mem (hx_all F hF), hFc]⟩
      have h𝒮_inter : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ≠ S₂ → #(S₁ ∩ S₂) < t := by
        intro S₁ h₁ S₂ h₂ hne
        obtain ⟨F₁, hF₁, rfl⟩ := mem_image.mp h₁
        obtain ⟨F₂, hF₂, rfl⟩ := mem_image.mp h₂
        have hF_ne : F₁ ≠ F₂ := fun h ↦ hne (congrArg (·.erase x) h)
        have hx12 : x ∈ F₁ ∩ F₂ := mem_inter.mpr ⟨hx_all F₁ hF₁, hx_all F₂ hF₂⟩
        have her_int : F₁.erase x ∩ F₂.erase x = (F₁ ∩ F₂).erase x := by
          ext z; simp [and_left_comm]
        rw [her_int, card_erase_of_mem hx12]
        have := hint_le F₁ hF₁ F₂ hF₂ hF_ne; omega
      refine ⟨x, hxX, 𝒮, isSteinerSystemOn_iff.mpr ⟨h𝒮_sub, ?_⟩, hℱ_eq⟩
      have hle_one : ∀ T ∈ (X.erase x).powersetCard t, #(𝒮.filter (T ⊆ ·)) ≤ 1 := by
        intro T hTp
        by_contra! hgt
        obtain ⟨S₁, h₁, S₂, h₂, hne⟩ := one_lt_card.mp hgt
        obtain ⟨hS₁, hTS₁⟩ := mem_filter.mp h₁
        obtain ⟨hS₂, hTS₂⟩ := mem_filter.mp h₂
        have hT_int : T ⊆ S₁ ∩ S₂ := subset_inter hTS₁ hTS₂
        have hTc : #T = t := (mem_powersetCard.mp hTp).2
        have := card_le_card hT_int
        have := h𝒮_inter S₁ hS₁ S₂ hS₂ hne
        omega
      have hsum_eq : ∑ T ∈ (X.erase x).powersetCard t, #(𝒮.filter (T ⊆ ·)) =
          ∑ _T ∈ (X.erase x).powersetCard t, 1 := by
        calc ∑ T ∈ (X.erase x).powersetCard t, #(𝒮.filter (T ⊆ ·))
            = ∑ T ∈ (X.erase x).powersetCard t, ∑ S ∈ 𝒮, if T ⊆ S then 1 else 0 :=
              sum_congr rfl fun _ _ ↦ card_filter _ _
          _ = ∑ S ∈ 𝒮, ∑ T ∈ (X.erase x).powersetCard t, if T ⊆ S then 1 else 0 := sum_comm
          _ = ∑ _S ∈ 𝒮, (2 * t - 1).choose t := sum_congr rfl fun S hS ↦ by
              obtain ⟨hSU, hSc⟩ := h𝒮_sub S hS
              rw [← card_filter]
              have heq_p : ((X.erase x).powersetCard t).filter (· ⊆ S) = S.powersetCard t := by
                ext T; simp only [mem_filter, mem_powersetCard]
                exact ⟨fun ⟨⟨_, hTc⟩, hTS⟩ ↦ ⟨hTS, hTc⟩,
                  fun ⟨hTS, hTc⟩ ↦ ⟨⟨hTS.trans hSU, hTc⟩, hTS⟩⟩
              rw [heq_p, card_powersetCard, hSc]
          _ = #𝒮 * (2 * t - 1).choose t := by simp
          _ = (n - 1).choose t := by rw [h𝒮_card, heq]
          _ = ∑ _T ∈ (X.erase x).powersetCard t, 1 := by
              simp [card_powersetCard, card_erase_of_mem hxX, hX]
      intro T hTU hTc
      exact (sum_eq_sum_iff_of_le hle_one).mp hsum_eq T (mem_powersetCard.mpr ⟨hTU, hTc⟩)
  · rintro ⟨x, hxX, 𝒮, hSt, rfl⟩
    rw [card_image_insert_of_subset_powersetCard (notMem_erase x X) hSt.subset_powersetCard,
      hSt.card_mul_choose_eq, card_erase_of_mem hxX, hX]

/-- Ordered-semifield exact quotient equality characterization for `(2 * t)`-uniform `2`-cover-free
families on `X : Finset α`. -/
theorem cast_card_eq_choose_div_iff_of_even_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α] {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < n ∨ (t = 1 ∧ 2 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) = ((n - 1).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) ↔
      ∃ x ∈ X, ∃ 𝒮 : Finset (Finset α),
        IsSteinerSystemOn t (2 * t - 1) (X.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x) :=
  (natCast_eq_div_iff_mul_eq (Nat.choose_pos (by omega))).trans
    (card_mul_choose_eq_iff_of_even_isCoverFree_two ht hn hX hsub hcf)

private lemma optionCone_props [DecidableEq α] {X : Finset α} {t n : ℕ} (ht : 1 ≤ t) (hX : #X = n)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    (none : Option α) ∉ X.map Function.Embedding.some ∧
      #(insert (none : Option α) (X.map Function.Embedding.some)) = n + 1 ∧
      ℱ.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding ⊆
        (X.map Function.Embedding.some).powersetCard (2 * t - 1) ∧
      (ℱ.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding).image (insert none) ⊆
        (insert (none : Option α) (X.map Function.Embedding.some)).powersetCard (2 * t) ∧
      ((ℱ.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding).image
        (insert none)).IsCoverFree 2 ∧
      #((ℱ.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding).image (insert none)) =
        #ℱ := by
  have hnone : (none : Option α) ∉ X.map Function.Embedding.some := by simp
  have hℱ₁_sub : ℱ.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding ⊆
      (X.map Function.Embedding.some).powersetCard (2 * t - 1) := fun S' hS' ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_map.mp hS'
    obtain ⟨hSX, hSc⟩ := mem_powersetCard.mp (hsub hS)
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr hSX, (card_map _).trans hSc⟩
  refine ⟨hnone, by rw [card_insert_of_notMem hnone, card_map, hX], hℱ₁_sub, ?_, ?_,
    (card_image_insert_of_subset_powersetCard hnone hℱ₁_sub).trans (card_map _)⟩
  · simpa [show 2 * t - 1 + 1 = 2 * t by omega] using
      image_insert_subset_powersetCard_succ hnone hℱ₁_sub
  · exact (isCoverFree_two_image_insert_iff_of_subset_powersetCard (by omega : 1 ≤ 2 * t - 1)
      hnone hℱ₁_sub).mpr ((isCoverFree_map_embedding_iff _).mpr hcf)

/-- **Erdős–Frankl–Füredi Theorem (Odd Uniformity, Multiplicative Bound)**: for `1 ≤ t`, `#X = n`
with `2 * t < n` (or `t = 1` and `1 ≤ n`), and any `(2 * t - 1)`-uniform `2`-cover-free family
`ℱ ⊆ X.powersetCard (2 * t - 1)`, `#ℱ * (2 * t - 1).choose t ≤ n.choose t`. -/
theorem card_mul_choose_le_of_odd_isCoverFree_two {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < n ∨ (t = 1 ∧ 1 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t ≤ n.choose t := by
  classical
  obtain ⟨_, hX'_card, _, hℱ'_sub, hℱ'_cf, hℱ'_card⟩ := optionCone_props ht hX hsub hcf
  have hn' : 2 * t + 1 < n + 1 ∨ (t = 1 ∧ 2 ≤ n + 1) :=
    hn.elim (fun h ↦ Or.inl (by omega)) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega⟩)
  have hle := card_mul_choose_le_of_even_isCoverFree_two ht hn' hX'_card hℱ'_sub hℱ'_cf
  rwa [hℱ'_card, Nat.add_sub_cancel] at hle

/-- **Erdős–Frankl–Füredi Theorem (Odd Uniformity, Floor-Division Bound)**: under the hypotheses of
`card_mul_choose_le_of_odd_isCoverFree_two`, `#ℱ ≤ n.choose t / (2 * t - 1).choose t`. -/
theorem card_le_choose_div_of_odd_isCoverFree_two {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < n ∨ (t = 1 ∧ 1 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ ≤ n.choose t / (2 * t - 1).choose t :=
  Nat.le_div_iff_mul_le (Nat.choose_pos (by omega)) |>.mpr
    (card_mul_choose_le_of_odd_isCoverFree_two ht hn hX hsub hcf)

/-- **Erdős–Frankl–Füredi Theorem (Odd Uniformity, Exact Semifield Quotient Bound)**: over any
ordered semifield `𝕜`, `(#ℱ : 𝕜) ≤ (n.choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜)`. -/
theorem cast_card_le_choose_div_of_odd_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < n ∨ (t = 1 ∧ 1 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) ≤ (n.choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) :=
  natCast_le_div_of_mul_le (Nat.choose_pos (by omega))
    (card_mul_choose_le_of_odd_isCoverFree_two ht hn hX hsub hcf)

/-- **Erdős–Frankl–Füredi Equality Characterization (Odd Uniformity)**: for `1 ≤ t`, `#X = n` with
`2 * t < n` (or `t = 1` and `1 ≤ n`), and `ℱ ⊆ X.powersetCard (2 * t - 1)` `2`-cover-free,
`#ℱ * (2 * t - 1).choose t = n.choose t` holds if and only if `ℱ` is a Steiner system
`S(t, 2 * t - 1, n)` on `X`. -/
theorem card_mul_choose_eq_iff_of_odd_isCoverFree_two {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < n ∨ (t = 1 ∧ 1 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t = n.choose t ↔ IsSteinerSystemOn t (2 * t - 1) X ℱ := by
  classical
  refine ⟨fun heq ↦ ?_, fun hSt ↦ hX ▸ hSt.card_mul_choose_eq⟩
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have heq' : #ℱ = n := by simpa using heq
    have hℱ_eq : ℱ = X.powersetCard 1 :=
      eq_of_subset_of_card_le hsub (by rw [card_powersetCard, hX, Nat.choose_one_right, heq'])
    exact hℱ_eq ▸ isSteinerSystemOn_powersetCard_self 1 X
  · have hn_strict : 2 * t < n := by rcases hn with h | ⟨rfl, _⟩ <;> omega
    obtain ⟨hnone, hX'_card, hℱ₁_sub, hℱ'_sub, hℱ'_cf, hℱ'_card⟩ := optionCone_props ht hX hsub hcf
    set X₀ : Finset (Option α) := X.map Function.Embedding.some
    set X' : Finset (Option α) := insert none X₀
    set ℱ₁ : Finset (Finset (Option α)) :=
      ℱ.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding
    set ℱ' : Finset (Finset (Option α)) := ℱ₁.image (insert none)
    have heq' : #ℱ' * (2 * t - 1).choose t = ((n + 1) - 1).choose t := by
      rw [hℱ'_card, Nat.add_sub_cancel, heq]
    obtain ⟨y, hyX', 𝒮, hSt, hℱ'_eq⟩ :=
      (card_mul_choose_eq_iff_of_even_isCoverFree_two (by omega : 1 ≤ t)
        (Or.inl (by omega : 2 * t + 1 < n + 1)) hX'_card hℱ'_sub hℱ'_cf).mp heq'
    have hy_none : y = none := by
      by_contra hy_ne
      have hnone_ne_y : (none : Option α) ≠ y := Ne.symm hy_ne
      have hnone_mem_𝒮 : ∀ S ∈ 𝒮, none ∈ S := fun S hS ↦ by
        have hins_mem : insert y S ∈ ℱ' := hℱ'_eq.symm ▸ mem_image_of_mem _ hS
        obtain ⟨F₁, _, hF₁_eq⟩ := mem_image.mp hins_mem
        exact (mem_insert.mp (hF₁_eq ▸ mem_insert_self none F₁)).resolve_left hnone_ne_y
      have hcount_none := hSt.card_filter_subset_mul_choose_eq
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨hnone_ne_y, mem_insert_self none X₀⟩))
        (by rw [card_singleton]; omega : #({none} : Finset (Option α)) ≤ t)
      have hfil_all : 𝒮.filter ({none} ⊆ ·) = 𝒮 :=
        filter_eq_self.mpr fun S hS ↦ singleton_subset_iff.mpr (hnone_mem_𝒮 S hS)
      rw [hfil_all, card_singleton, card_erase_of_mem hyX', hX'_card,
        show n + 1 - 1 = n by omega, show 2 * t - 1 - 1 = 2 * t - 2 by omega] at hcount_none
      have htot_𝒮 := hSt.card_mul_choose_eq
      rw [card_erase_of_mem hyX', hX'_card, show n + 1 - 1 = n by omega] at htot_𝒮
      have habs_n : n.choose t * t = n * (n - 1).choose (t - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (t - 1)
        rwa [show n - 1 + 1 = n by omega, show t - 1 + 1 = t by omega, eq_comm] at h
      have habs_2t : (2 * t - 1).choose t * t = (2 * t - 1) * (2 * t - 2).choose (t - 1) := by
        have h := Nat.add_one_mul_choose_eq (2 * t - 2) (t - 1)
        rwa [show 2 * t - 2 + 1 = 2 * t - 1 by omega, show t - 1 + 1 = t by omega,
          eq_comm] at h
      have heq_mul : (2 * t - 1) * (n - 1).choose (t - 1) = n * (n - 1).choose (t - 1) := by
        calc (2 * t - 1) * (n - 1).choose (t - 1)
            = (2 * t - 1) * (#𝒮 * (2 * t - 2).choose (t - 1)) := by rw [hcount_none]
          _ = #𝒮 * ((2 * t - 1) * (2 * t - 2).choose (t - 1)) := by ring
          _ = #𝒮 * ((2 * t - 1).choose t * t) := by rw [habs_2t]
          _ = (#𝒮 * (2 * t - 1).choose t) * t := by ring
          _ = n.choose t * t := by rw [htot_𝒮]
          _ = n * (n - 1).choose (t - 1) := habs_n
      have := Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (by omega)) heq_mul
      omega
    subst hy_none
    rw [erase_insert hnone] at hSt
    have h𝒮_eq_ℱ₁ : 𝒮 = ℱ₁ := by
      have her_img : ∀ 𝒢 : Finset (Finset (Option α)), (∀ G ∈ 𝒢, none ∉ G) →
          (𝒢.image (insert none)).image (·.erase none) = 𝒢 := fun 𝒢 h𝒢 ↦ by
        ext G; simp only [mem_image]
        refine ⟨?_, fun hG ↦ ⟨insert none G, ⟨G, hG, rfl⟩, erase_insert (h𝒢 G hG)⟩⟩
        rintro ⟨_, ⟨H, hH, rfl⟩, rfl⟩
        rwa [erase_insert (h𝒢 H hH)]
      calc 𝒮 = (𝒮.image (insert none)).image (·.erase none) :=
            (her_img 𝒮 fun S' hS' hm ↦ hnone (hSt.subset_ground hS' hm)).symm
        _ = (ℱ₁.image (insert none)).image (·.erase none) := by rw [← hℱ'_eq]
        _ = ℱ₁ := her_img ℱ₁ fun F₁ hF₁ hm ↦ hnone ((mem_powersetCard.mp (hℱ₁_sub hF₁)).1 hm)
    rw [h𝒮_eq_ℱ₁] at hSt
    exact (isSteinerSystemOn_map_embedding_iff Function.Embedding.some).mp hSt

/-- Ordered-semifield exact quotient equality characterization for `(2 * t - 1)`-uniform
`2`-cover-free families on `X : Finset α`. -/
theorem cast_card_eq_choose_div_iff_of_odd_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {X : Finset α} {t n : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < n ∨ (t = 1 ∧ 1 ≤ n)) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) = (n.choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) ↔
      IsSteinerSystemOn t (2 * t - 1) X ℱ :=
  (natCast_eq_div_iff_mul_eq (Nat.choose_pos (by omega))).trans
    (card_mul_choose_eq_iff_of_odd_isCoverFree_two ht hn hX hsub hcf)

/-- `[Fintype α]` multiplicative Erdős–Frankl–Füredi bound for `Set.Sized (2 * t)` `2`-cover-free
families. -/
theorem card_mul_choose_le_of_sized_even_isCoverFree_two [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < Fintype.card α ∨ (t = 1 ∧ 2 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t ≤ (Fintype.card α - 1).choose t :=
  card_mul_choose_le_of_even_isCoverFree_two ht hn card_univ
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` exact semifield quotient bound for `Set.Sized (2 * t)` `2`-cover-free families. -/
theorem cast_card_le_choose_div_of_sized_even_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < Fintype.card α ∨ (t = 1 ∧ 2 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) ≤ ((Fintype.card α - 1).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) :=
  natCast_le_div_of_mul_le (Nat.choose_pos (by omega))
    (card_mul_choose_le_of_sized_even_isCoverFree_two ht hn hℱ hcf)

/-- `[Fintype α]` multiplicative equality characterization for `Set.Sized (2 * t)` `2`-cover-free
families. -/
theorem card_mul_choose_eq_iff_of_sized_even_isCoverFree_two [DecidableEq α] [Fintype α] {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 < Fintype.card α ∨ (t = 1 ∧ 2 ≤ Fintype.card α))
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t = (Fintype.card α - 1).choose t ↔
      ∃ x : α, ∃ 𝒮 : Finset (Finset α),
        IsSteinerSystemOn t (2 * t - 1) (univ.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x) := by
  simpa [mem_univ] using card_mul_choose_eq_iff_of_even_isCoverFree_two ht hn card_univ
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` exact semifield quotient equality characterization for `Set.Sized (2 * t)`
`2`-cover-free families. -/
theorem cast_card_eq_choose_div_iff_of_sized_even_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α] [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t + 1 < Fintype.card α ∨ (t = 1 ∧ 2 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) = ((Fintype.card α - 1).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) ↔
      ∃ x : α, ∃ 𝒮 : Finset (Finset α),
        IsSteinerSystemOn t (2 * t - 1) (univ.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x) :=
  (natCast_eq_div_iff_mul_eq (Nat.choose_pos (by omega))).trans
    (card_mul_choose_eq_iff_of_sized_even_isCoverFree_two ht hn hℱ hcf)

/-- `[Fintype α]` multiplicative Erdős–Frankl–Füredi bound for `Set.Sized (2 * t - 1)`
`2`-cover-free families. -/
theorem card_mul_choose_le_of_sized_odd_isCoverFree_two [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < Fintype.card α ∨ (t = 1 ∧ 1 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t ≤ (Fintype.card α).choose t :=
  card_mul_choose_le_of_odd_isCoverFree_two ht hn card_univ
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` exact semifield quotient bound for `Set.Sized (2 * t - 1)` `2`-cover-free
families. -/
theorem cast_card_le_choose_div_of_sized_odd_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < Fintype.card α ∨ (t = 1 ∧ 1 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) ≤ ((Fintype.card α).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) :=
  natCast_le_div_of_mul_le (Nat.choose_pos (by omega))
    (card_mul_choose_le_of_sized_odd_isCoverFree_two ht hn hℱ hcf)

/-- `[Fintype α]` multiplicative equality characterization for `Set.Sized (2 * t - 1)`
`2`-cover-free families in terms of `Finset.IsSteinerSystem`. -/
theorem card_mul_choose_eq_iff_of_sized_odd_isCoverFree_two [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < Fintype.card α ∨ (t = 1 ∧ 1 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t = (Fintype.card α).choose t ↔
      IsSteinerSystem t (2 * t - 1) ℱ :=
  card_mul_choose_eq_iff_of_odd_isCoverFree_two ht hn card_univ
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` exact semifield quotient equality characterization for `Set.Sized (2 * t - 1)`
`2`-cover-free families in terms of `Finset.IsSteinerSystem`. -/
theorem cast_card_eq_choose_div_iff_of_sized_odd_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t < Fintype.card α ∨ (t = 1 ∧ 1 ≤ Fintype.card α)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (2 * t - 1)) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) = ((Fintype.card α).choose t : 𝕜) / ((2 * t - 1).choose t : 𝕜) ↔
      IsSteinerSystem t (2 * t - 1) ℱ :=
  (natCast_eq_div_iff_mul_eq (Nat.choose_pos (by omega))).trans
    (card_mul_choose_eq_iff_of_sized_odd_isCoverFree_two ht hn hℱ hcf)

/-- **Unified Erdős–Frankl–Füredi Theorem (Multiplicative Bound on `X : Finset α`)**: for `2 ≤ k`,
`k + 1 < n`, `#X = n`, and any `k`-uniform `2`-cover-free family `ℱ ⊆ X.powersetCard k`,
`#ℱ * (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) ≤`
`(if Even k then n - 1 else n).choose ((k + 1) / 2)`. -/
theorem card_mul_choose_le_of_uniform_isCoverFree_two {X : Finset α} {k n : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k)
    (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) ≤
      (if Even k then n - 1 else n).choose ((k + 1) / 2) := by
  by_cases hev : Even k
  · obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hev
    have ht1 : 1 ≤ t := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp only [hev, ↓reduceIte, hdiv]
    exact card_mul_choose_le_of_even_isCoverFree_two ht1 (Or.inl (by omega)) hX hsub hcf
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    let t := m + 1
    have hk_eq : 2 * m + 1 = 2 * t - 1 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = t := by omega
    simp only [hev, ↓reduceIte, hdiv]
    rw [hk_eq] at hsub
    exact card_mul_choose_le_of_odd_isCoverFree_two (by omega) (Or.inl (by omega)) hX hsub hcf

/-- **Unified Erdős–Frankl–Füredi Theorem (Floor-Division Bound on `X : Finset α`)**: for `2 ≤ k`,
`k + 1 < n`, `#X = n`, and any `k`-uniform `2`-cover-free family `ℱ ⊆ X.powersetCard k`,
`#ℱ ≤ (if Even k then n - 1 else n).choose ((k + 1) / 2) /`
`(2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2)`. -/
theorem card_le_choose_div_of_uniform_isCoverFree_two {X : Finset α} {k n : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k)
    (hcf : ℱ.IsCoverFree 2) :
    #ℱ ≤ (if Even k then n - 1 else n).choose ((k + 1) / 2) /
      (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) :=
  Nat.le_div_iff_mul_le (Nat.choose_pos (by omega)) |>.mpr
    (card_mul_choose_le_of_uniform_isCoverFree_two hk hn hX hsub hcf)

/-- **Unified Erdős–Frankl–Füredi Theorem (Exact Semifield Quotient Bound on `X : Finset α`)**. -/
theorem cast_card_le_choose_div_of_uniform_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {X : Finset α} {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 < n)
    (hX : #X = n) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k) (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) ≤ ((if Even k then n - 1 else n).choose ((k + 1) / 2) : 𝕜) /
      ((2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) : 𝕜) :=
  natCast_le_div_of_mul_le (Nat.choose_pos (by omega))
    (card_mul_choose_le_of_uniform_isCoverFree_two hk hn hX hsub hcf)

/-- **Unified Erdős–Frankl–Füredi Equality Characterization on `X : Finset α`**: for `2 ≤ k`,
`k + 1 < n`, `#X = n`, and `ℱ ⊆ X.powersetCard k` `2`-cover-free, equality holds in the
multiplicative Erdős–Frankl–Füredi bound if and only if either `k` is even and `ℱ` is a cone over a
Steiner system `S(k / 2, k - 1, n - 1)` on `X.erase x`, or `k` is odd and `ℱ` is a Steiner system
`S((k + 1) / 2, k, n)` on `X`. -/
theorem card_mul_choose_eq_iff_of_uniform_isCoverFree_two [DecidableEq α] {X : Finset α} {k n : ℕ}
    (hk : 2 ≤ k) (hn : k + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard k) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) =
      (if Even k then n - 1 else n).choose ((k + 1) / 2) ↔
      if Even k then
        ∃ x ∈ X, ∃ 𝒮 : Finset (Finset α),
          IsSteinerSystemOn ((k + 1) / 2) (k - 1) (X.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x)
      else
        IsSteinerSystemOn ((k + 1) / 2) k X ℱ := by
  by_cases hev : Even k
  · obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hev
    have ht1 : 1 ≤ t := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp only [hev, ↓reduceIte, hdiv]
    exact card_mul_choose_eq_iff_of_even_isCoverFree_two ht1 (Or.inl (by omega)) hX hsub hcf
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    let t := m + 1
    have hk_eq : 2 * m + 1 = 2 * t - 1 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = t := by omega
    simp only [hev, ↓reduceIte, hdiv]
    rw [hk_eq] at hsub ⊢
    exact card_mul_choose_eq_iff_of_odd_isCoverFree_two (by omega) (Or.inl (by omega)) hX hsub hcf

/-- **Unified Erdős–Frankl–Füredi Exact Semifield Quotient Equality Characterization on
`X : Finset α`**. -/
theorem cast_card_eq_choose_div_iff_of_uniform_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α] {X : Finset α} {k n : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k)
    (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) = ((if Even k then n - 1 else n).choose ((k + 1) / 2) : 𝕜) /
      ((2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) : 𝕜) ↔
      if Even k then
        ∃ x ∈ X, ∃ 𝒮 : Finset (Finset α),
          IsSteinerSystemOn ((k + 1) / 2) (k - 1) (X.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x)
      else
        IsSteinerSystemOn ((k + 1) / 2) k X ℱ :=
  (natCast_eq_div_iff_mul_eq (Nat.choose_pos (by omega))).trans
    (card_mul_choose_eq_iff_of_uniform_isCoverFree_two hk hn hX hsub hcf)

/-- `[Fintype α]` multiplicative Erdős–Frankl–Füredi bound for `Set.Sized k` `2`-cover-free
families. -/
theorem card_mul_choose_le_of_sized_isCoverFree_two [Fintype α] {k : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < Fintype.card α) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) ≤
      (if Even k then Fintype.card α - 1 else Fintype.card α).choose ((k + 1) / 2) :=
  card_mul_choose_le_of_uniform_isCoverFree_two hk hn card_univ
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` floor-division Erdős–Frankl–Füredi bound for `Set.Sized k` `2`-cover-free
families. -/
theorem card_le_choose_div_of_sized_isCoverFree_two [Fintype α] {k : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < Fintype.card α) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hcf : ℱ.IsCoverFree 2) :
    #ℱ ≤ (if Even k then Fintype.card α - 1 else Fintype.card α).choose ((k + 1) / 2) /
      (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) :=
  card_le_choose_div_of_uniform_isCoverFree_two hk hn card_univ
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` exact semifield quotient Erdős–Frankl–Füredi bound for `Set.Sized k`
`2`-cover-free families. -/
theorem cast_card_le_choose_div_of_sized_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α] {k : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < Fintype.card α) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) ≤
      ((if Even k then Fintype.card α - 1 else Fintype.card α).choose ((k + 1) / 2) : 𝕜) /
        ((2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) : 𝕜) :=
  natCast_le_div_of_mul_le (Nat.choose_pos (by omega))
    (card_mul_choose_le_of_sized_isCoverFree_two hk hn hℱ hcf)

/-- `[Fintype α]` equality characterization in the Erdős–Frankl–Füredi theorem for `Set.Sized k`
`2`-cover-free families. -/
theorem card_mul_choose_eq_iff_of_sized_isCoverFree_two [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 2 ≤ k) (hn : k + 1 < Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) =
      (if Even k then Fintype.card α - 1 else Fintype.card α).choose ((k + 1) / 2) ↔
      if Even k then
        ∃ x : α, ∃ 𝒮 : Finset (Finset α),
          IsSteinerSystemOn ((k + 1) / 2) (k - 1) (univ.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x)
      else
        IsSteinerSystem ((k + 1) / 2) k ℱ := by
  simpa [mem_univ, isSteinerSystem_def] using
    card_mul_choose_eq_iff_of_uniform_isCoverFree_two hk hn card_univ
      (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱ hF⟩) hcf

/-- `[Fintype α]` exact semifield quotient equality characterization in the Erdős–Frankl–Füredi
theorem for `Set.Sized k` `2`-cover-free families. -/
theorem cast_card_eq_choose_div_iff_of_sized_isCoverFree_two (𝕜 : Type*) [Semifield 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α] [Fintype α] {k : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 < Fintype.card α) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hcf : ℱ.IsCoverFree 2) :
    (#ℱ : 𝕜) =
      ((if Even k then Fintype.card α - 1 else Fintype.card α).choose ((k + 1) / 2) : 𝕜) /
        ((2 * ((k + 1) / 2) - 1).choose ((k + 1) / 2) : 𝕜) ↔
      if Even k then
        ∃ x : α, ∃ 𝒮 : Finset (Finset α),
          IsSteinerSystemOn ((k + 1) / 2) (k - 1) (univ.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x)
      else
        IsSteinerSystem ((k + 1) / 2) k ℱ :=
  (natCast_eq_div_iff_mul_eq (Nat.choose_pos (by omega))).trans
    (card_mul_choose_eq_iff_of_sized_isCoverFree_two hk hn hℱ hcf)

end MainTheorems

/-! ### 3. Attainment and Threshold-Sharpness Witnesses -/

section Witnesses

/-- Odd-uniformity attainment witness (`k = 3`, `n = 7`): the Fano plane `SteinerTriple.fanoBlocks`
on `Fin 7` is a `3`-uniform `2`-cover-free family of maximum cardinality `7` and a Steiner system
`S(2, 3, 7)` on `Fin 7`. -/
theorem exists_odd_isCoverFree_two_fano_seven :
    ∃ ℱ : Finset (Finset (Fin 7)),
      ℱ ⊆ univ.powersetCard 3 ∧ ℱ.IsCoverFree 2 ∧ #ℱ = 7 ∧ IsSteinerSystem 2 3 ℱ := by
  have hSt : IsSteinerSystem 2 3 SteinerTriple.fanoBlocks :=
    isSteinerSystem_iff_isTDesign.mpr
      ((isBIBD_def 7 3 1 SteinerTriple.fanoBlocks).mp
        (SteinerTriple.isBIBD SteinerTriple.fanoBlocks))
  exact ⟨SteinerTriple.fanoBlocks, IsSteinerSystemOn.subset_powersetCard hSt,
    hSt.isCoverFree_two (by omega), SteinerTriple.card_fanoBlocks, hSt⟩

/-- Even-uniformity attainment witness (`k = 4`, `n = 8`): coning the Fano plane embedded into
`(univ : Finset (Fin 8)).erase 0` by `0 : Fin 8` yields a `4`-uniform `2`-cover-free family of
maximum cardinality `7 = Nat.choose 7 2 / Nat.choose 3 2`. -/
theorem exists_even_isCoverFree_two_coned_fano_eight :
    ∃ ℱ : Finset (Finset (Fin 8)),
      ℱ ⊆ univ.powersetCard 4 ∧ ℱ.IsCoverFree 2 ∧ #ℱ = 7 ∧
        ∃ x : Fin 8, ∃ 𝒮 : Finset (Finset (Fin 8)),
          IsSteinerSystemOn 2 3 (univ.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x) := by
  let f : Fin 7 ↪ Fin 8 := Fin.succEmb 7
  have hSt7 : IsSteinerSystemOn 2 3 (univ : Finset (Fin 7)) SteinerTriple.fanoBlocks :=
    isSteinerSystemOn_univ_iff.mpr
      ((isBIBD_def 7 3 1 SteinerTriple.fanoBlocks).mp
        (SteinerTriple.isBIBD SteinerTriple.fanoBlocks))
  have hU_eq : map f (univ : Finset (Fin 7)) = (univ : Finset (Fin 8)).erase 0 := by
    ext y; simp only [mem_map, mem_univ, true_and, mem_erase, f]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ Fin.succ_ne_zero i, trivial⟩, fun ⟨hy0, _⟩ ↦
      ⟨y.pred hy0, Fin.succ_pred y hy0⟩⟩
  let 𝒮 : Finset (Finset (Fin 8)) :=
    map (Finset.mapEmbedding f).toEmbedding SteinerTriple.fanoBlocks
  have hSt8 : IsSteinerSystemOn 2 3 ((univ : Finset (Fin 8)).erase 0) 𝒮 :=
    hU_eq ▸ hSt7.map_embedding f
  let ℱ : Finset (Finset (Fin 8)) := 𝒮.image (insert 0)
  have hsub : ℱ ⊆ (univ : Finset (Fin 8)).powersetCard 4 := by
    have h1 := image_insert_subset_powersetCard_succ (notMem_erase (0 : Fin 8) univ)
      hSt8.subset_powersetCard
    rwa [insert_erase (mem_univ (0 : Fin 8))] at h1
  have hcard : #ℱ = 7 := by
    rw [card_image_insert_of_subset_powersetCard (notMem_erase (0 : Fin 8) univ)
      hSt8.subset_powersetCard, card_map, SteinerTriple.card_fanoBlocks]
  exact ⟨ℱ, hsub, hSt8.isCoverFree_two_image_insert (by omega), hcard, 0, 𝒮, hSt8, rfl⟩

/-- Threshold necessity witness for odd uniformity (`k = 3`, `n = 4 = k + 1`): the `2`-element
`3`-uniform family `{{0, 1, 2}, {0, 1, 3}}` on `Fin 4` is `2`-cover-free and satisfies
`#ℱ * Nat.choose 3 2 = Nat.choose 4 2`, yet is not a Steiner system `S(2, 3, 4)`. -/
theorem exists_odd_isCoverFree_two_counterexample_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)),
      ℱ ⊆ univ.powersetCard 3 ∧ ℱ.IsCoverFree 2 ∧
        #ℱ * Nat.choose 3 2 = Nat.choose 4 2 ∧ ¬ IsSteinerSystem 2 3 ℱ := by
  let ℱ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}}
  have hsub : ℱ ⊆ univ.powersetCard 3 := by decide
  have hunif : ∀ F ∈ ℱ, #F = 3 := fun F hF ↦ (mem_powersetCard.mp (hsub hF)).2
  have hcf : ℱ.IsCoverFree 2 := by
    rw [isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 3) hunif]
    decide
  have hcard : #ℱ * Nat.choose 3 2 = Nat.choose 4 2 := by decide
  refine ⟨ℱ, hsub, hcf, hcard, fun hSt ↦ ?_⟩
  have hfil := IsSteinerSystemOn.card_filter_subset_eq hSt
    (subset_univ ({2, 3} : Finset (Fin 4))) (by decide)
  revert hfil; decide

/-- Threshold necessity witness for even uniformity (`k = 4`, `n = 5 = k + 1`): the `2`-element
`4`-uniform family `{{0, 1, 2, 3}, {0, 1, 2, 4}}` on `Fin 5` is `2`-cover-free and satisfies
`#ℱ * Nat.choose 3 2 = Nat.choose (5 - 1) 2`, yet is not a cone over any Steiner system
`S(2, 3, 4)` on `univ.erase x`. -/
theorem exists_even_isCoverFree_two_counterexample_fin_five :
    ∃ ℱ : Finset (Finset (Fin 5)),
      ℱ ⊆ univ.powersetCard 4 ∧ ℱ.IsCoverFree 2 ∧
        #ℱ * Nat.choose 3 2 = Nat.choose (5 - 1) 2 ∧
        ¬ ∃ x : Fin 5, ∃ 𝒮 : Finset (Finset (Fin 5)),
          IsSteinerSystemOn 2 3 (univ.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x) := by
  let ℱ : Finset (Finset (Fin 5)) := {{0, 1, 2, 3}, {0, 1, 2, 4}}
  have hsub : ℱ ⊆ univ.powersetCard 4 := by decide
  have hunif : ∀ F ∈ ℱ, #F = 4 := fun F hF ↦ (mem_powersetCard.mp (hsub hF)).2
  have hcf : ℱ.IsCoverFree 2 := by
    rw [isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 4) hunif]
    decide
  have hcard : #ℱ * Nat.choose 3 2 = Nat.choose (5 - 1) 2 := by decide
  refine ⟨ℱ, hsub, hcf, hcard, ?_⟩
  rintro ⟨x, 𝒮, hSt, _⟩
  obtain ⟨y, hy⟩ := card_pos.mp (by simp : 0 < #((univ : Finset (Fin 5)).erase x))
  have hmul := hSt.card_filter_subset_mul_choose_eq (singleton_subset_iff.mpr hy)
    (by simp : #({y} : Finset (Fin 5)) ≤ 2)
  rw [card_singleton, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hmul
  have hchoose1 : Nat.choose (3 - 1) (2 - 1) = 2 := by decide
  have hchoose2 : Nat.choose (5 - 1 - 1) (2 - 1) = 3 := by decide
  rw [hchoose1, hchoose2] at hmul
  omega

end Witnesses

end Finset
