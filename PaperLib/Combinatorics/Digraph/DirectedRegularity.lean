module

public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Order.Partition.Equipartition

import PaperLib.Combinatorics.Regularity.EnergyIncrement
import Mathlib.Combinatorics.SimpleGraph.Regularity.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Partition.Energy

/-!
# Directed Pair Regularity, Directed Szemerédi Regularity, and Reduced Robust Out-Expanders

This module develops directed pair density and regularity (`Digraph.dirPairDensity`,
`Digraph.IsDirUniform`) with slicing and induced-subdigraph transport, proves a (Lean with standard
axioms) two-graph directed Szemerédi regularity lemma, and constructs a regular equipartition with a
reduced robust out-expander digraph (Taylor Lemma 50 / Kühn–Osthus–Treglown regularity reduction):

1. **Directed pair density, slicing, and induced transport**: `Digraph.dirPairDensity`,
   `Digraph.IsDirUniform`, `Digraph.IsDirUniform.mono`, `Digraph.IsDirUniform.slice`,
   `Digraph.IsDirUniform.slice_of_le_half`, `Digraph.IsDirUniform.slice_two_mul`,
   `Digraph.IsDirUniform.slice_sqrt`, `Digraph.card_filter_in_lt_of_isDirUniform`,
   `Digraph.dirPairDensity_induce_map`, and `Digraph.isDirUniform_induce_map_iff`.
2. **Directed Szemerédi regularity**: `Digraph.directed_szemeredi_regularity_uniform`.
3. **Reduced digraph of a robust out-expander**: `Digraph.exists_regular_reduced_robustOutExpander`.
4. **Non-vacuity and non-tautology witnesses**: explicit `Fin 2` witnesses for
   `Digraph.IsDirUniform` on `⊤` and a non-uniform split digraph.

## Main declarations

* `Digraph.dirPairDensity`, `Digraph.dirPairDensity_def`, `Digraph.dirPairDensity_empty_left`,
  `Digraph.dirPairDensity_empty_right`, `Digraph.dirPairDensity_reverse`
* `Digraph.IsDirUniform`, `Digraph.isDirUniform_def`, `Digraph.isDirUniform_iff`,
  `Digraph.IsDirUniform.mono`, `Digraph.IsDirUniform.slice`,
  `Digraph.IsDirUniform.slice_of_le_half`, `Digraph.IsDirUniform.slice_two_mul`,
  `Digraph.IsDirUniform.slice_sqrt`
* `Digraph.card_filter_in_lt_of_isDirUniform`, `Digraph.dirPairDensity_induce_map`,
  `Digraph.isDirUniform_induce_map_iff`
* `Digraph.directed_szemeredi_regularity_uniform`
* `Digraph.exists_regular_reduced_robustOutExpander`
* `Digraph.isDirUniform_top_fin2`, `Digraph.not_isDirUniform_half_fin2`
-/

@[expose] public section

open Finset Finpartition Fintype SzemerediRegularity

/-! ### Section 1: Directed Pair Density, `IsDirUniform` Slicing, and Induced Transport -/

namespace Digraph

section DirUniformSlicing

variable {V : Type*}

/-- Directed arc density `e_D(A, B) / (|A| |B|)` from `A` to `B`. -/
noncomputable def dirPairDensity (D : Digraph V) (A B : Finset V) : ℝ :=
  (D.arcCountBetween A B : ℝ) / ((#A : ℝ) * (#B : ℝ))

lemma dirPairDensity_def (D : Digraph V) (A B : Finset V) :
    D.dirPairDensity A B = (D.arcCountBetween A B : ℝ) / ((#A : ℝ) * (#B : ℝ)) := rfl

@[simp] theorem dirPairDensity_empty_left (D : Digraph V) (B : Finset V) :
    D.dirPairDensity ∅ B = 0 := by simp [dirPairDensity_def]

@[simp] theorem dirPairDensity_empty_right (D : Digraph V) (A : Finset V) :
    D.dirPairDensity A ∅ = 0 := by simp [dirPairDensity_def]

@[simp] theorem dirPairDensity_reverse (D : Digraph V) (A B : Finset V) :
    D.reverse.dirPairDensity A B = D.dirPairDensity B A := by
  simp [dirPairDensity_def, mul_comm]

/-- Directed `ε`-regularity of the ordered pair `(A, B)` in `D`. -/
def IsDirUniform (D : Digraph V) (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B → (#A : ℝ) * ε ≤ (#A' : ℝ) →
    (#B : ℝ) * ε ≤ (#B' : ℝ) → |D.dirPairDensity A' B' - D.dirPairDensity A B| < ε

lemma isDirUniform_def (D : Digraph V) (ε : ℝ) (A B : Finset V) :
    D.IsDirUniform ε A B =
      (∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B → (#A : ℝ) * ε ≤ (#A' : ℝ) →
        (#B : ℝ) * ε ≤ (#B' : ℝ) → |D.dirPairDensity A' B' - D.dirPairDensity A B| < ε) := rfl

@[simp, grind =] theorem isDirUniform_iff {D : Digraph V} {ε : ℝ} {A B : Finset V} :
    D.IsDirUniform ε A B ↔
      ∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B → (#A : ℝ) * ε ≤ (#A' : ℝ) →
        (#B : ℝ) * ε ≤ (#B' : ℝ) → |D.dirPairDensity A' B' - D.dirPairDensity A B| < ε := .rfl

private lemma arcCountBetween_le_mul (D : Digraph V) (A B : Finset V) :
    (D.arcCountBetween A B : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
  classical
  rw [arcCountBetween_eq_card_filter]
  exact_mod_cast (card_filter_le _ _).trans_eq (card_product A B)

private lemma arcCountBetween_le_mul_of_dirPairDensity_lt (D : Digraph V) {d : ℝ} (A B : Finset V)
    (hlt : D.dirPairDensity A B < d) : (D.arcCountBetween A B : ℝ) ≤ d * (#A : ℝ) * (#B : ℝ) := by
  by_cases h0 : (#A : ℝ) * (#B : ℝ) = 0
  · rcases mul_eq_zero.mp h0 with hA | hB
    · simp [card_eq_zero.mp (Nat.cast_eq_zero.mp hA)]
    · simp [card_eq_zero.mp (Nat.cast_eq_zero.mp hB)]
  · have h1 : 0 < (#A : ℝ) * (#B : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [dirPairDensity_def, div_lt_iff₀ h1] at hlt; linarith

/-- Directed `ε`-uniformity is monotone in `ε`. -/
theorem IsDirUniform.mono {D : Digraph V} {ε₁ ε₂ : ℝ} {A B : Finset V}
    (hU : D.IsDirUniform ε₁ A B) (hε : ε₁ ≤ ε₂) : D.IsDirUniform ε₂ A B := by
  intro A' hA' B' hB' ha hb
  exact (hU hA' hB' ((mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)).trans ha)
    ((mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)).trans hb)).trans_le hε

/-- **Slicing lemma for `IsDirUniform`**: passing to subsets `A' ⊆ A` and `B' ⊆ B` of relative
size at least `δ ≥ ε` preserves directed regularity with parameter `max (2 * ε) (ε / δ)` and
shifts density by less than `ε`. -/
theorem IsDirUniform.slice {D : Digraph V} {ε δ : ℝ} {A B A' B' : Finset V}
    (hU : D.IsDirUniform ε A B) (hε : 0 < ε) (hεδ : ε ≤ δ) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAcard : δ * (#A : ℝ) ≤ (#A' : ℝ)) (hBcard : δ * (#B : ℝ) ≤ (#B' : ℝ)) :
    D.IsDirUniform (max (2 * ε) (ε / δ)) A' B' ∧
      |D.dirPairDensity A' B' - D.dirPairDensity A B| < ε := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have hAB : |D.dirPairDensity A' B' - D.dirPairDensity A B| < ε := hU hA' hB'
    (((mul_le_mul_of_nonneg_left hεδ (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)).trans hAcard)
    (((mul_le_mul_of_nonneg_left hεδ (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)).trans hBcard)
  refine ⟨fun A'' hA'' B'' hB'' ha'' hb'' ↦ ?_, hAB⟩
  have hle_div : ε / δ ≤ max (2 * ε) (ε / δ) := le_max_right _ _
  have ha''_A : (#A : ℝ) * ε ≤ (#A'' : ℝ) := by
    calc (#A : ℝ) * ε = (δ * (#A : ℝ)) * (ε / δ) := by field_simp [hδ.ne']
      _ ≤ (#A' : ℝ) * (ε / δ) := mul_le_mul_of_nonneg_right hAcard (by positivity)
      _ ≤ (#A' : ℝ) * max (2 * ε) (ε / δ) := mul_le_mul_of_nonneg_left hle_div (Nat.cast_nonneg _)
      _ ≤ (#A'' : ℝ) := ha''
  have hb''_B : (#B : ℝ) * ε ≤ (#B'' : ℝ) := by
    calc (#B : ℝ) * ε = (δ * (#B : ℝ)) * (ε / δ) := by field_simp [hδ.ne']
      _ ≤ (#B' : ℝ) * (ε / δ) := mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ ≤ (#B' : ℝ) * max (2 * ε) (ε / δ) := mul_le_mul_of_nonneg_left hle_div (Nat.cast_nonneg _)
      _ ≤ (#B'' : ℝ) := hb''
  have hA''B'' := hU (hA''.trans hA') (hB''.trans hB') ha''_A hb''_B
  calc |D.dirPairDensity A'' B'' - D.dirPairDensity A' B'|
      = |(D.dirPairDensity A'' B'' - D.dirPairDensity A B) -
          (D.dirPairDensity A' B' - D.dirPairDensity A B)| := by ring_nf
    _ ≤ |D.dirPairDensity A'' B'' - D.dirPairDensity A B| +
          |D.dirPairDensity A' B' - D.dirPairDensity A B| := abs_sub _ _
    _ < 2 * ε := by linarith
    _ ≤ max (2 * ε) (ε / δ) := le_max_left _ _

/-- Slicing specialization for `δ ≤ 1 / 2`: yields `IsDirUniform D (ε / δ) A' B'` and
`d - ε ≤ D.dirPairDensity A' B'`. -/
theorem IsDirUniform.slice_of_le_half {D : Digraph V} {ε d δ : ℝ} {A B A' B' : Finset V}
    (hU : D.IsDirUniform ε A B) (hd : d ≤ D.dirPairDensity A B) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (hδ2 : δ ≤ 1 / 2) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAcard : δ * (#A : ℝ) ≤ (#A' : ℝ)) (hBcard : δ * (#B : ℝ) ≤ (#B' : ℝ)) :
    D.IsDirUniform (ε / δ) A' B' ∧ d - ε ≤ D.dirPairDensity A' B' := by
  have hδ : 0 < δ := hε.trans_le hεδ
  obtain ⟨hU', hdens⟩ := hU.slice hε hεδ hA' hB' hAcard hBcard
  rw [max_eq_right ((le_div_iff₀ hδ).mpr (by nlinarith))] at hU'
  exact ⟨hU', by linarith [(abs_lt.mp hdens).1]⟩

/-- Slicing specialization for `1 / 2 ≤ δ`: yields `IsDirUniform D (2 * ε) A' B'` and
`d - ε ≤ D.dirPairDensity A' B'`. -/
theorem IsDirUniform.slice_two_mul {D : Digraph V} {ε d δ : ℝ} {A B A' B' : Finset V}
    (hU : D.IsDirUniform ε A B) (hd : d ≤ D.dirPairDensity A B) (hε : 0 < ε) (hδ2 : 1 / 2 ≤ δ)
    (hε_half : ε ≤ 1 / 2) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAcard : δ * (#A : ℝ) ≤ (#A' : ℝ)) (hBcard : δ * (#B : ℝ) ≤ (#B' : ℝ)) :
    D.IsDirUniform (2 * ε) A' B' ∧ d - ε ≤ D.dirPairDensity A' B' := by
  have hδ : 0 < δ := by linarith
  obtain ⟨hU', hdens⟩ := hU.slice hε (hε_half.trans hδ2) hA' hB' hAcard hBcard
  rw [max_eq_left ((div_le_iff₀ hδ).mpr (by nlinarith))] at hU'
  exact ⟨hU', by linarith [(abs_lt.mp hdens).1]⟩

/-- Slicing specialization to `√ε`-regularity when `ε ≤ 1 / 4` and `√ε ≤ δ`. -/
theorem IsDirUniform.slice_sqrt {D : Digraph V} {ε d δ : ℝ} {A B A' B' : Finset V}
    (hU : D.IsDirUniform ε A B) (hd : d ≤ D.dirPairDensity A B) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hδ : Real.sqrt ε ≤ δ) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAcard : δ * (#A : ℝ) ≤ (#A' : ℝ)) (hBcard : δ * (#B : ℝ) ≤ (#B' : ℝ)) :
    D.IsDirUniform (Real.sqrt ε) A' B' ∧ d - ε ≤ D.dirPairDensity A' B' := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq_eq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hsq_half : Real.sqrt ε ≤ 1 / 2 := by nlinarith
  obtain ⟨hU', hdens⟩ := hU.slice hε ((by nlinarith : ε ≤ Real.sqrt ε).trans hδ)
    hA' hB' hAcard hBcard
  exact ⟨hU'.mono (max_le (by nlinarith) ((div_le_iff₀ (hsq_pos.trans_le hδ)).mpr (by nlinarith))),
    by linarith [(abs_lt.mp hdens).1]⟩

/-- In a directed `ε`-regular pair `(A, B)` of density at least `d`, fewer than `|B| * ε` vertices
in `B` have fewer than `(d - ε) * |S|` in-neighbors in a subset `S ⊆ A` with `|A| * ε ≤ |S|`. -/
theorem card_filter_in_lt_of_isDirUniform (D : Digraph V) [DecidableRel D.Adj]
    {ε d : ℝ} {A B S : Finset V} (hε : 0 < ε) (hU : D.IsDirUniform ε A B)
    (hd : d ≤ D.dirPairDensity A B) (hSA : S ⊆ A) (hS : (#A : ℝ) * ε ≤ (#S : ℝ))
    (hSpos : 0 < #S) (hBpos : 0 < #B) :
    (#(B.filter fun v ↦ (#(S.filter fun u ↦ D.Adj u v) : ℝ) < (d - ε) * (#S : ℝ)) : ℝ) <
      (#B : ℝ) * ε := by
  classical
  set Bad := B.filter fun v ↦ (#(S.filter fun u ↦ D.Adj u v) : ℝ) < (d - ε) * (#S : ℝ)
  by_contra hnot; push Not at hnot
  have hBad_pos : 0 < #Bad := by
    exact_mod_cast lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hBpos) hε) hnot
  have harc_lt : (D.arcCountBetween S Bad : ℝ) < (#Bad : ℝ) * ((d - ε) * (#S : ℝ)) := by
    rw [D.arcCountBetween_eq_sum_inNeighbor]
    have hnc : ∀ v : V, (D.inNeighborSet v ∩ (S : Set V)).ncard = #{u ∈ S | D.Adj u v} := fun v ↦ by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
    simp_rw [hnc, Nat.cast_sum]
    calc ∑ v ∈ Bad, (#(S.filter fun u ↦ D.Adj u v) : ℝ)
        < ∑ _v ∈ Bad, ((d - ε) * (#S : ℝ)) :=
          sum_lt_sum_of_nonempty (Finset.card_pos.mp hBad_pos) fun v hv ↦ (mem_filter.mp hv).2
      _ = (#Bad : ℝ) * ((d - ε) * (#S : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hSB_pos : 0 < (#S : ℝ) * (#Bad : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hSpos) (Nat.cast_pos.mpr hBad_pos)
  have hdens_lt : D.dirPairDensity S Bad < d - ε := by
    rw [dirPairDensity_def, div_lt_iff₀ hSB_pos]; linarith
  linarith [(abs_lt.mp (hU hSA (filter_subset _ B) hS hnot)).1]

private lemma arcCountBetween_induce_map (D : Digraph V) (W : Finset V)
    (A B : Finset ↑((W : Set V)ᶜ)) :
    (D.induce (W : Set V)ᶜ).arcCountBetween A B =
      D.arcCountBetween (A.map ⟨Subtype.val, Subtype.val_injective⟩)
        (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let e : ↑((W : Set V)ᶜ) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [arcCountBetween_eq_sum_outNeighbor, arcCountBetween_eq_sum_outNeighbor, sum_map]
  refine sum_congr rfl fun u _ ↦ ?_
  have h1 : (D.outNeighborSet (e u) ∩ ((B.map e : Finset V) : Set V)) =
      ((D.induce (W : Set V)ᶜ).outNeighborSet u ∩ (B : Set ↑((W : Set V)ᶜ))).image Subtype.val := by
    ext v; simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_coe, mem_map, e,
      Function.Embedding.coeFn_mk, Set.mem_image, induce_adj]
    exact ⟨fun ⟨hadj, w, hwB, hwv⟩ ↦ ⟨w, ⟨hwv ▸ hadj, hwB⟩, hwv⟩,
      fun ⟨w, ⟨hadj, hwB⟩, hwv⟩ ↦ ⟨hwv ▸ hadj, w, hwB, hwv⟩⟩
  rw [h1, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Directed pair density in the induced subdigraph on `(W : Set V)ᶜ` agrees with the ambient
directed pair density of the mapped vertex sets. -/
theorem dirPairDensity_induce_map (D : Digraph V) (W : Finset V)
    (A B : Finset ↑((W : Set V)ᶜ)) :
    (D.induce (W : Set V)ᶜ).dirPairDensity A B =
      D.dirPairDensity (A.map ⟨Subtype.val, Subtype.val_injective⟩)
        (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [dirPairDensity_def, dirPairDensity_def, arcCountBetween_induce_map, card_map, card_map]

/-- Directed `ε`-uniformity in the induced subdigraph on `(W : Set V)ᶜ` is equivalent to directed
`ε`-uniformity of the mapped vertex sets in `D`. -/
theorem isDirUniform_induce_map_iff (D : Digraph V) (W : Finset V) {ε : ℝ}
    (A B : Finset ↑((W : Set V)ᶜ)) :
    (D.induce (W : Set V)ᶜ).IsDirUniform ε A B ↔
      D.IsDirUniform ε (A.map ⟨Subtype.val, Subtype.val_injective⟩)
        (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let e : ↑((W : Set V)ᶜ) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨fun hU A' hA' B' hB' ha hb ↦ ?_, fun hU A' hA' B' hB' ha hb ↦ ?_⟩
  · let A₀ := A.filter fun x ↦ e x ∈ A'
    let B₀ := B.filter fun y ↦ e y ∈ B'
    have hA₀ : A₀.map e = A' := by
      ext v; simp only [mem_map, A₀, mem_filter, e]
      exact ⟨fun ⟨x, ⟨_, hx⟩, hxv⟩ ↦ hxv ▸ hx, fun hv ↦
        let ⟨x, hxA, hxv⟩ := mem_map.mp (hA' hv); ⟨x, ⟨hxA, hxv.symm ▸ hv⟩, hxv⟩⟩
    have hB₀ : B₀.map e = B' := by
      ext v; simp only [mem_map, B₀, mem_filter, e]
      exact ⟨fun ⟨y, ⟨_, hy⟩, hyv⟩ ↦ hyv ▸ hy, fun hv ↦
        let ⟨y, hyB, hyv⟩ := mem_map.mp (hB' hv); ⟨y, ⟨hyB, hyv.symm ▸ hv⟩, hyv⟩⟩
    have hAc : #A₀ = #A' := by rw [← hA₀, card_map]
    have hBc : #B₀ = #B' := by rw [← hB₀, card_map]
    rw [← hA₀, ← hB₀, ← dirPairDensity_induce_map, ← dirPairDensity_induce_map]
    rw [card_map, ← hAc] at ha; rw [card_map, ← hBc] at hb
    exact hU (filter_subset _ A) (filter_subset _ B) ha hb
  · rw [dirPairDensity_induce_map, dirPairDensity_induce_map]
    exact hU (map_subset_map.mpr hA') (map_subset_map.mpr hB')
      (by simpa [card_map] using ha) (by simpa [card_map] using hb)

end DirUniformSlicing

/-! ### Section 2: Directed Szemerédi Regularity for `IsDirUniform` -/

private lemma stepBound_iterate_mono {i j : ℕ} (hij : i ≤ j) (k : ℕ) :
    stepBound^[i] k ≤ stepBound^[j] k := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_stepBound _)

private lemma isDirUniform_iff_isUniform_of_adj_iff {V : Type*} (D : Digraph V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
    (h1 : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w ↔ D.Adj u w) :
    D.IsDirUniform ε A B ↔ G.IsUniform ε A B := by
  classical
  have hdens : ∀ {A' B' : Finset V}, A' ⊆ A → B' ⊆ B →
      D.dirPairDensity A' B' = (G.edgeDensity A' B' : ℝ) := by
    intro A' B' hA' hB'
    have hc : D.arcCountBetween A' B' = #(G.interedges A' B') := by
      rw [arcCountBetween_eq_card_filter]; congr 1; ext ⟨u, w⟩
      simp only [mem_filter, mem_product, SimpleGraph.mem_interedges_iff]
      exact ⟨fun ⟨⟨hu, hw⟩, h⟩ ↦ ⟨hu, hw, (h1 u (hA' hu) w (hB' hw)).mpr h⟩,
        fun ⟨hu, hw, h⟩ ↦ ⟨⟨hu, hw⟩, (h1 u (hA' hu) w (hB' hw)).mp h⟩⟩
    rw [dirPairDensity_def, hc]
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]; push_cast; rfl
  refine ⟨fun hD A' hA' B' hB' ha hb ↦ ?_, fun hG A' hA' B' hB' ha hb ↦ ?_⟩
  · rw [← hdens hA' hB', ← hdens Subset.rfl Subset.rfl]; exact hD hA' hB' ha hb
  · rw [hdens hA' hB', hdens Subset.rfl Subset.rfl]; exact hG hA' hB' ha hb

private def equipartEndpoint (n t₀ i : ℕ) : ℕ :=
  if i ≤ n % t₀ then i * (n / t₀ + 1) else n % t₀ * (n / t₀ + 1) + (i - n % t₀) * (n / t₀)

private lemma equipartEndpoint_step (n t₀ i : ℕ) :
    equipartEndpoint n t₀ (i + 1) =
      equipartEndpoint n t₀ i + if i < n % t₀ then n / t₀ + 1 else n / t₀ := by
  dsimp only [equipartEndpoint]
  by_cases h3 : i < n % t₀
  · have h1 : i + 1 ≤ n % t₀ := h3
    simp only [h3, h1, h3.le, ↓reduceIte]; ring
  · have h1 : ¬ i + 1 ≤ n % t₀ := by omega
    by_cases h4 : i = n % t₀
    · subst h4; simp only [lt_irrefl, le_refl, h1, ↓reduceIte, Nat.add_sub_cancel_left, one_mul]
    · have h2 : ¬ i ≤ n % t₀ := by omega
      simp only [h3, h1, h2, ↓reduceIte]; zify [(show n % t₀ ≤ i by omega),
        (show n % t₀ ≤ i + 1 by omega)]; ring

private lemma equipartEndpoint_mono (n t₀ : ℕ) : Monotone (equipartEndpoint n t₀) :=
  fun _ _ hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => rw [equipartEndpoint_step]; omega

private lemma equipartEndpoint_self (n t₀ : ℕ) (ht : 0 < t₀) :
    equipartEndpoint n t₀ t₀ = n := by
  unfold equipartEndpoint
  have hr : n % t₀ < t₀ := Nat.mod_lt n ht
  simp only [Nat.not_le.mpr hr, ↓reduceIte]
  have h2 := Nat.div_add_mod n t₀
  have : n % t₀ * (n / t₀ + 1) + (t₀ - n % t₀) * (n / t₀) = t₀ * (n / t₀) + n % t₀ := by
    zify [hr.le]; ring
  omega

section DirectedRegularity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_part_bounds {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    {A : Finset V} (hA : A ∈ P.parts) :
    (Fintype.card V : ℝ) / (#P.parts : ℝ) - 1 ≤ (#A : ℝ) ∧
      (#A : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) + 1 := by
  have h1 : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ (#A : ℝ) :=
    Nat.cast_le.mpr (by simpa [card_univ] using hP.average_le_card_part hA)
  have h2 : (#A : ℝ) ≤ ((Fintype.card V / #P.parts : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by simpa [card_univ] using hP.card_part_le_average_add_one hA)
  have hp : 0 < #P.parts := Finset.card_pos.mpr ⟨A, hA⟩
  have hp_r : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr hp
  have hdiv : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) := by
    rw [le_div_iff₀ hp_r]; exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
  have hlt : (Fintype.card V : ℝ) / (#P.parts : ℝ) - 1 < ((Fintype.card V / #P.parts : ℕ) : ℝ) := by
    have h3 : (#P.parts : ℝ) * ((Fintype.card V / #P.parts : ℕ) : ℝ) +
        ((Fintype.card V % #P.parts : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.div_add_mod (Fintype.card V) #P.parts
    have h4 : ((Fintype.card V % #P.parts : ℕ) : ℝ) < (#P.parts : ℝ) :=
      Nat.cast_lt.mpr (Nat.mod_lt _ hp)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_r]; nlinarith
  exact ⟨hlt.le.trans h1, h2.trans (by linarith)⟩

private lemma energy_weightedEnergy_sandwich (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) (h3 : 0 < #P.parts)
    (h5 : #P.parts ≤ Fintype.card V) :
    (P.energy G : ℝ) - 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) ≤ G.weightedEnergy P ∧
      G.weightedEnergy P ≤
        (P.energy G : ℝ) + 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) + 2 / (#P.parts : ℝ) := by
  set k : ℝ := (#P.parts : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr h3
  have hkn : k ≤ n := Nat.cast_le.mpr h5
  have hn : 0 < n := hk.trans_le hkn
  have hoff : |G.offDiagWeightedEnergy P - (P.energy G : ℝ)| ≤ 3 * k / n := by
    rw [G.offDiagWeightedEnergy_def P, Finpartition.coe_energy, sum_div, ← sum_sub_distrib]
    have hc : ∀ uv ∈ P.parts.offDiag,
        |(#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
          (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2| ≤ 3 / (k * n) := fun uv huv ↦ by
      obtain ⟨hu, hv, -⟩ := mem_offDiag.mp huv
      obtain ⟨hn1, hm1⟩ := card_part_bounds hP hu
      obtain ⟨hp1, ho1⟩ := card_part_bounds hP hv
      have h7 : (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 ≤ 1 :=
        pow_le_one₀ (mod_cast G.edgeDensity_nonneg _ _) (mod_cast G.edgeDensity_le_one _ _)
      have hb : (#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
          (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2 =
          (#uv.1 * #uv.2 / n ^ 2 - 1 / k ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := by ring
      rw [hb, abs_mul, abs_of_nonneg (sq_nonneg (G.edgeDensity uv.1 uv.2 : ℝ))]
      have h1nk : (1 : ℝ) ≤ n / k := (one_le_div hk).mpr hkn
      have h9 : (#uv.1 : ℝ) * (#uv.2 : ℝ) ≤ (n / k + 1) ^ 2 := by nlinarith
      have ha : (n / k - 1) ^ 2 ≤ (#uv.1 : ℝ) * (#uv.2 : ℝ) := by nlinarith
      have he : |(#uv.1 : ℝ) * (#uv.2 : ℝ) / n ^ 2 - 1 / k ^ 2| ≤ 3 / (k * n) := by
        have hf : (n / k + 1) ^ 2 / n ^ 2 - 1 / k ^ 2 = 2 / (k * n) + 1 / n ^ 2 := by
          field_simp; ring
        have hj : (n / k - 1) ^ 2 / n ^ 2 - 1 / k ^ 2 = -(2 / (k * n)) + 1 / n ^ 2 := by
          field_simp; ring
        have h1 : 1 / n ^ 2 ≤ 1 / (k * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hi := div_le_div_of_nonneg_right ha (sq_nonneg n)
        have hh := div_le_div_of_nonneg_right h9 (sq_nonneg n)
        have : (0 : ℝ) ≤ 1 / n ^ 2 := by positivity
        have : (0 : ℝ) ≤ 1 / (k * n) := by positivity
        have : 2 / (k * n) + 1 / (k * n) = 3 / (k * n) := by ring
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)).trans (by linarith)
    calc |∑ uv ∈ P.parts.offDiag, _| ≤ ∑ uv ∈ P.parts.offDiag, _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _uv ∈ P.parts.offDiag, (3 / (k * n)) := sum_le_sum hc
      _ = (#P.parts.offDiag : ℝ) * (3 / (k * n)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k ^ 2 * (3 / (k * n)) := mul_le_mul_of_nonneg_right (by
          simpa [k, sq, offDiag_card] using
            Nat.cast_le (α := ℝ).mpr (Nat.sub_le (#P.parts * #P.parts) #P.parts)) (by positivity)
      _ = 3 * k / n := by field_simp
  have hdiag_ub : G.diagWeightedEnergy P ≤ 2 / k := by
    have hm : ∀ A ∈ P.parts, #A ≤ Fintype.card V / #P.parts + 1 := fun A hA ↦ by
      simpa [card_univ] using hP.card_part_le_average_add_one hA
    have h4 : ((Fintype.card V / #P.parts + 1 : ℕ) : ℝ) / n ≤ 2 / k := by
      have ha : ((Fintype.card V / #P.parts : ℕ) : ℝ) * (#P.parts : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
      rw [div_le_div_iff₀ hn hk]; push_cast; nlinarith
    exact (G.diagWeightedEnergy_le_of_card_le P hm).trans h4
  have hb := abs_le.mp hoff
  have hc := G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P
  have h8 := G.diagWeightedEnergy_nonneg P
  exact ⟨by linarith, by linarith⟩

private lemma two_graph_szemeredi_regularity (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {P₀ : Finpartition (univ : Finset V)} (hP₀ : P₀.IsEquipartition) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h7 : 7 ≤ #P₀.parts) (h200 : 200 / ε ^ 5 ≤ (#P₀.parts : ℝ))
    (hV : stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts *
      16 ^ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V),
      P ≤ P₀ ∧ P.IsEquipartition ∧ P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε ∧
        #P.parts ≤ stepBound^[⌊12 / ε ^ 5⌋₊ + 1] #P₀.parts := by
  have hpow4 : ∀ m : ℕ, (m : ℝ) ≤ (4 : ℝ) ^ m := fun m ↦ by
    exact_mod_cast (Nat.rec (by norm_num) (fun n ih ↦ by
      have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega); rw [pow_succ]; omega) m : m ≤ 4 ^ m)
  have hb : 100 ≤ (4 : ℝ) ^ #P₀.parts * ε ^ 5 := by
    have h1 : (200 : ℝ) ≤ (#P₀.parts : ℝ) * ε ^ 5 := (div_le_iff₀ (pow_pos hε 5)).mp h200
    nlinarith [hpow4 #P₀.parts, pow_pos hε 5]
  suffices he : ∀ i : ℕ, ∃ P : Finpartition (univ : Finset V),
      P ≤ P₀ ∧ P.IsEquipartition ∧ #P.parts ≤ stepBound^[i] #P₀.parts ∧
        ((P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε) ∨
          ε ^ 5 / 6 * (i : ℝ) ≤ G₁.weightedEnergy P + G₂.weightedEnergy P) by
    obtain ⟨P, hPP₀, hPeq, hPcard, hPor⟩ := he (⌊12 / ε ^ 5⌋₊ + 1)
    rcases hPor with ⟨hU₁, hU₂⟩ | hE
    · exact ⟨P, hPP₀, hPeq, hU₁, hU₂, hPcard⟩
    · exfalso
      have hle2 : G₁.weightedEnergy P + G₂.weightedEnergy P ≤ 2 := by
        linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]
      have hk : ε ^ 5 / 6 * (12 / ε ^ 5) = 2 := by field_simp [(pow_pos hε 5).ne']; ring
      have hi : 12 / ε ^ 5 < (⌊12 / ε ^ 5⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast at hE; nlinarith [pow_pos hε 5]
  intro i
  induction i with
  | zero =>
    exact ⟨P₀, le_rfl, hP₀, le_rfl, Or.inr (by
      simp only [Nat.cast_zero, mul_zero]
      exact add_nonneg (G₁.weightedEnergy_nonneg P₀) (G₂.weightedEnergy_nonneg P₀))⟩
  | succ i ih =>
    obtain ⟨P, hPP₀, hPeq, hPcard, hPor⟩ := ih
    by_cases hU : P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε
    · exact ⟨P, hPP₀, hPeq,
        (by rw [Function.iterate_succ_apply']; exact hPcard.trans (le_stepBound _)), Or.inl hU⟩
    · have hE := hPor.resolve_left hU
      have h4 : #P₀.parts ≤ #P.parts := Finpartition.card_mono hPP₀
      have h8 : 7 ≤ #P.parts := h7.trans h4
      have h5 : 200 / ε ^ 5 ≤ (#P.parts : ℝ) := h200.trans (Nat.cast_le.mpr h4)
      have h7' : 100 ≤ (4 : ℝ) ^ #P.parts * ε ^ 5 := hb.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) h4) (by positivity))
      have hd : i ≤ ⌊12 / ε ^ 5⌋₊ := Nat.le_floor ((le_div_iff₀ (pow_pos hε 5)).mpr (by
        linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]))
      have h9 : #P.parts ≤ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts :=
        hPcard.trans (stepBound_iterate_mono hd _)
      have h6 : #P.parts * 16 ^ #P.parts ≤ Fintype.card V :=
        (Nat.mul_le_mul h9 (Nat.pow_le_pow_right (by omega) h9)).trans hV
      have hinc_step : ∀ (Ga Gb : SimpleGraph V) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
          ¬ P.IsUniform Ga ε →
          let Q := increment hPeq Ga ε
          Q ≤ P ∧ Q.IsEquipartition ∧ #Q.parts = stepBound #P.parts ∧
            Ga.weightedEnergy P + Gb.weightedEnergy P + ε ^ 5 / 6 ≤
              Ga.weightedEnergy Q + Gb.weightedEnergy Q := fun Ga Gb _ _ hnot ↦ by
        intro Q
        have hQP : Q ≤ P := Finpartition.bind_le _ _
        have hQeq : Q.IsEquipartition := increment_isEquipartition hPeq Ga ε
        have hQcard : #Q.parts = stepBound #P.parts := card_increment h6 hnot
        have hPpos : 0 < #P.parts := by omega
        have hQpos : 0 < #Q.parts := by rw [hQcard]; exact stepBound_pos hPpos
        have hbV : stepBound #P.parts ≤ Fintype.card V :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h6
        have hP_V : #P.parts ≤ Fintype.card V := (le_stepBound _).trans hbV
        have hQ_V : #Q.parts ≤ Fintype.card V := hQcard ▸ hbV
        have hneV : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le hPpos hP_V)
        have hs : (P.energy Ga : ℝ) + ε ^ 5 / 4 ≤ (Q.energy Ga : ℝ) :=
          energy_increment hPeq h8 h7' h6 hnot hε.le hε1
        have hl : Gb.weightedEnergy P ≤ Gb.weightedEnergy Q := Gb.weightedEnergy_mono_of_refines hQP
        have hn := (energy_weightedEnergy_sandwich Ga hPeq hPpos hP_V).2
        have hp := (energy_weightedEnergy_sandwich Ga hQeq hQpos hQ_V).1
        have hPpos_r : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr hPpos
        have hVpos_r : (0 : ℝ) < (Fintype.card V : ℝ) := hPpos_r.trans_le (Nat.cast_le.mpr hP_V)
        have hj : 2 / (#P.parts : ℝ) ≤ ε ^ 5 / 100 := by
          have := (div_le_iff₀ (pow_pos hε 5)).mp h5
          rw [div_le_div_iff₀ hPpos_r (by positivity)]; linarith
        have hQd : 3 * (#Q.parts : ℝ) / (Fintype.card V : ℝ) ≤ 3 * ε ^ 5 / 100 := by
          have hq : (#P.parts : ℝ) * (16 : ℝ) ^ #P.parts ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast h6
          have hh : (#Q.parts : ℝ) = (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts := by
            rw [hQcard, coe_stepBound]
          have hc : (16 : ℝ) ^ #P.parts = (4 : ℝ) ^ #P.parts * (4 : ℝ) ^ #P.parts := by
            rw [← mul_pow]; norm_num
          rw [hh, div_le_div_iff₀ hVpos_r (by positivity)]
          have hu := mul_le_mul_of_nonneg_left h7'
            (by positivity : 0 ≤ (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts)
          nlinarith [pow_pos hε 5,
            show (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts * ((4 : ℝ) ^ #P.parts * ε ^ 5) =
              ((#P.parts : ℝ) * (16 : ℝ) ^ #P.parts) * ε ^ 5 by rw [hc]; ring]
        have hPd : 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) ≤ 3 * ε ^ 5 / 100 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by exact_mod_cast (hQcard ▸ le_stepBound #P.parts))
            (by norm_num)) hVpos_r.le).trans hQd
        exact ⟨hQP, hQeq, hQcard, by linarith [pow_pos hε 5]⟩
      by_cases hU₁ : P.IsUniform G₁ ε
      · obtain ⟨hQP, hQeq, hQcard, hQE⟩ := hinc_step G₂ G₁ (fun h₂ ↦ hU ⟨hU₁, h₂⟩)
        exact ⟨increment hPeq G₂ ε, hQP.trans hPP₀, hQeq,
          (by rw [hQcard, Function.iterate_succ_apply']; exact stepBound_mono hPcard),
          Or.inr (by rw [Nat.cast_succ, mul_add, mul_one]; linarith)⟩
      · obtain ⟨hQP, hQeq, hQcard, hQE⟩ := hinc_step G₁ G₂ hU₁
        exact ⟨increment hPeq G₁ ε, hQP.trans hPP₀, hQeq,
          (by rw [hQcard, Function.iterate_succ_apply']; exact stepBound_mono hPcard),
          Or.inr (by rw [Nat.cast_succ, mul_add, mul_one]; linarith)⟩

private lemma ordered_equipartition {t₀ : ℕ} (ht₀ : 0 < t₀) (hle : t₀ ≤ Fintype.card V)
    (e : V ≃ Fin (Fintype.card V)) :
    ∃ P₀ : Finpartition (univ : Finset V), P₀.IsEquipartition ∧ #P₀.parts = t₀ ∧
      ∀ A ∈ P₀.parts, ∀ B ∈ P₀.parts, A ≠ B →
        (∀ u ∈ A, ∀ w ∈ B, e u < e w) ∨ (∀ u ∈ A, ∀ w ∈ B, e w < e u) := by
  let n := Fintype.card V
  let v1 : Fin t₀ → Finset V := fun i ↦ univ.filter fun v ↦
    equipartEndpoint n t₀ i.val ≤ (e v).val ∧ (e v).val < equipartEndpoint n t₀ (i.val + 1)
  have hcard_v1 : ∀ i : Fin t₀,
      #(v1 i) = if i.val < n % t₀ then n / t₀ + 1 else n / t₀ := fun i ↦ by
    have hl : equipartEndpoint n t₀ (i.val + 1) ≤ n :=
      (equipartEndpoint_mono n t₀ i.isLt).trans_eq (equipartEndpoint_self n t₀ ht₀)
    have hf : #(v1 i) = #(Ico (equipartEndpoint n t₀ i.val) (equipartEndpoint n t₀ (i.val + 1))) :=
      card_bij (fun v _ ↦ (e v).val) (fun v hv ↦ mem_Ico.mpr (mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ e.injective (Fin.ext h))
        (fun k hk ↦ ⟨e.symm ⟨k, lt_of_lt_of_le (mem_Ico.mp hk).2 hl⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa using mem_Ico.mp hk⟩, by simp⟩)
    rw [hf, Nat.card_Ico, equipartEndpoint_step]; omega
  have ht_div : 0 < n / t₀ := Nat.div_pos hle ht₀
  have hne : ∀ i : Fin t₀, v1 i ≠ ∅ := fun i ↦ by
    rw [Finset.ne_empty_iff_nonempty, ← Finset.card_pos, hcard_v1]; split_ifs <;> omega
  have hdisj : ∀ i j : Fin t₀, i ≠ j → Disjoint (v1 i) (v1 j) := fun i j hij ↦ by
    rw [disjoint_left]; intro v hvi hvj
    rcases (mem_filter.mp hvi).2 with ⟨h1, h2⟩; rcases (mem_filter.mp hvj).2 with ⟨h3, h4⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hb : equipartEndpoint n t₀ (i.val + 1) ≤ equipartEndpoint n t₀ j.val :=
        equipartEndpoint_mono n t₀ (Nat.succ_le_of_lt hlt); omega
    · have hb : equipartEndpoint n t₀ (j.val + 1) ≤ equipartEndpoint n t₀ i.val :=
        equipartEndpoint_mono n t₀ (Nat.succ_le_of_lt hgt); omega
  have hinj : Function.Injective v1 := fun i j hij ↦ by_contra fun hp ↦ by
    have hc := hdisj i j hp; rw [hij, disjoint_self] at hc; exact hne i (hij.trans hc)
  have hcov : ∀ v : V, ∃ i : Fin t₀, v ∈ v1 i := fun v ↦ by
    have hlt : (e v).val < equipartEndpoint n t₀ t₀ := by
      rw [equipartEndpoint_self n t₀ ht₀]; exact (e v).isLt
    have hj : ∃ k : ℕ, k < t₀ ∧ equipartEndpoint n t₀ k ≤ (e v).val ∧
        (e v).val < equipartEndpoint n t₀ (k + 1) := by
      let S := (range t₀).filter fun k ↦ equipartEndpoint n t₀ k ≤ (e v).val
      have h7 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr ht₀, by simp [equipartEndpoint]⟩
      let k := S.max' ⟨0, h7⟩
      have hd : k ∈ S := max'_mem S ⟨0, h7⟩
      refine ⟨k, mem_range.mp (mem_filter.mp hd).1, (mem_filter.mp hd).2, ?_⟩
      have hkt : k < t₀ := mem_range.mp (mem_filter.mp hd).1
      by_cases ho : k + 1 = t₀
      · rwa [ho]
      · by_contra hs
        have hr := le_max' S (k + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
        omega
    obtain ⟨k, hk, h1, h2⟩ := hj
    exact ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩
  let P₀ : Finpartition (univ : Finset V) :=
    { parts := univ.image v1
      supIndep := by
        rw [supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
        obtain ⟨i, _, rfl⟩ := mem_image.mp hA; obtain ⟨j, _, rfl⟩ := mem_image.mp hB
        exact hdisj i j (fun h ↦ hAB (congrArg v1 h))
      sup_parts := by
        ext v; simp only [sup_eq_biUnion, mem_biUnion, mem_image, mem_univ, true_and, iff_true]
        obtain ⟨i, hi⟩ := hcov v; exact ⟨v1 i, ⟨i, rfl⟩, hi⟩
      bot_notMem := fun hm ↦ let ⟨i, _, hi⟩ := mem_image.mp hm; hne i hi }
  have h6 : #P₀.parts = t₀ := by
    change #(univ.image v1) = t₀; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hP0eq : P₀.IsEquipartition := by
    rw [Finpartition.isEquipartition_iff_card_parts_eq_average]; intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA; rw [hcard_v1 i, card_univ, h6]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  refine ⟨P₀, hP0eq, h6, fun A hA B hB hAB ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp hA; obtain ⟨j, _, rfl⟩ := mem_image.mp hB
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h ↦ hAB (congrArg v1 h)) with hlt | hgt
  · left; intro u hu w hw
    have hb := equipartEndpoint_mono n t₀ (Nat.succ_le_of_lt hlt)
    exact Fin.lt_def.mpr
      ((lt_of_lt_of_le (mem_filter.mp hu).2.2 hb).trans_le (mem_filter.mp hw).2.1)
  · right; intro u hu w hw
    have hb := equipartEndpoint_mono n t₀ (Nat.succ_le_of_lt hgt)
    exact Fin.lt_def.mpr
      ((lt_of_lt_of_le (mem_filter.mp hw).2.2 hb).trans_le (mem_filter.mp hu).2.1)

/-- **Directed Szemerédi Regularity Lemma** for `Digraph.IsDirUniform`: every sufficiently large
digraph admits an equipartition `P` (`t₀ ≤ #P.parts ≤ stepBound^[⌊12 / (ε/4)^5⌋₊ + 1] t₀`) such
that at most `ε * (#P.parts) ^ 2` ordered pairs of parts fail to be distinct and `ε`-regular. -/
theorem directed_szemeredi_regularity_uniform (D : Digraph V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t₀ : ℕ} (ht7 : 7 ≤ t₀)
    (ht_eps : 4 / (ε / 4) ≤ (t₀ : ℝ)) (ht200 : 200 / (ε / 4) ^ 5 ≤ (t₀ : ℝ))
    (hV : stepBound^[⌊12 / (ε / 4) ^ 5⌋₊] t₀ *
      16 ^ stepBound^[⌊12 / (ε / 4) ^ 5⌋₊] t₀ ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V), P.IsEquipartition ∧ t₀ ≤ #P.parts ∧
      #P.parts ≤ stepBound^[⌊12 / (ε / 4) ^ 5⌋₊ + 1] t₀ ∧
      ∃ bad : Finset (Finset V × Finset V), bad ⊆ P.parts ×ˢ P.parts ∧
        (∀ U ∈ P.parts, ∀ W ∈ P.parts, (U = W ∨ ¬ D.IsDirUniform ε U W) → (U, W) ∈ bad) ∧
        (#bad : ℝ) ≤ ε * (#P.parts : ℝ) ^ 2 := by
  classical
  set ε₀ : ℝ := ε / 4 with hε₀_def
  have hk : 0 < ε₀ := by positivity
  have hL : ε₀ ≤ 1 := by linarith
  have h7 : 0 < t₀ := by omega
  have hH : t₀ ≤ Fintype.card V :=
    (stepBound_iterate_mono (Nat.zero_le _) t₀).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans hV)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨P₀, he, h3, hy⟩ := ordered_equipartition h7 hH e
  let G₁ : SimpleGraph V :=
    { Adj := fun u v ↦ (e u < e v ∧ D.Adj u v) ∨ (e v < e u ∧ D.Adj v u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩ }
  let G₂ : SimpleGraph V :=
    { Adj := fun u v ↦ (e u < e v ∧ D.Adj v u) ∨ (e v < e u ∧ D.Adj u v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩ }
  obtain ⟨P, h5, hd, hs, ht, hv⟩ := two_graph_szemeredi_regularity G₁ G₂ he hk hL (h3 ▸ ht7)
    (h3 ▸ ht200) (h3 ▸ hV)
  have hb : t₀ ≤ #P.parts := h3 ▸ Finpartition.card_mono h5
  have hx : 0 < #P.parts := lt_of_lt_of_le h7 hb
  have hc : #P.parts ≤ stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀ := h3 ▸ hv
  let v1 := (P.parts ×ˢ P.parts).filter fun p ↦ ∃ I ∈ P₀.parts, p.1 ⊆ I ∧ p.2 ⊆ I
  let v2 := (P.parts ×ˢ P.parts).filter fun p ↦ p.1 = p.2 ∨ ¬ D.IsDirUniform ε p.1 p.2
  refine ⟨P, hd, hb, hc, v2, filter_subset _ _, fun U hU W hW hcond ↦
    mem_filter.mpr ⟨mem_product.mpr ⟨hU, hW⟩, hcond⟩, ?_⟩
  have hz : v2 ⊆ v1 ∪ P.nonUniforms G₁ ε₀ ∪ P.nonUniforms G₂ ε₀ := by
    rintro ⟨U, W⟩ hp
    rcases mem_filter.mp hp with ⟨hpProd, hcond⟩
    rcases mem_product.mp hpProd with ⟨hU, hW⟩
    by_cases h9 : ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpProd, h9⟩))
    · have h8 : U ≠ W := by
        rintro rfl; obtain ⟨I, hI, hi⟩ := h5 hU; exact h9 ⟨I, hI, hi, hi⟩
      have hh : ¬ D.IsDirUniform ε U W := hcond.resolve_left h8
      obtain ⟨I, hI, hUI⟩ := h5 hU; obtain ⟨J, hJ, h6⟩ := h5 hW
      have hq : I ≠ J := fun h ↦ h9 ⟨I, hI, hUI, h ▸ h6⟩
      rcases hy I hI J hJ hq with hlt | hgt
      · have hiff : ∀ u ∈ U, ∀ w ∈ W, G₁.Adj u w ↔ D.Adj u w := fun u hu w hw ↦
          ⟨fun h ↦ h.elim (·.2) (fun h2 ↦ (lt_asymm (hlt u (hUI hu) w (h6 hw)) h2.1).elim),
           fun hadj ↦ Or.inl ⟨hlt u (hUI hu) w (h6 hw), hadj⟩⟩
        exact mem_union_left _ (mem_union_right _ ((P.mk_mem_nonUniforms G₁).mpr
          ⟨hU, hW, h8, fun hu ↦ hh ((isDirUniform_iff_isUniform_of_adj_iff D G₁ hiff).mpr
            (hu.mono (by linarith)))⟩))
      · have hiff : ∀ u ∈ U, ∀ w ∈ W, G₂.Adj u w ↔ D.Adj u w := fun u hu w hw ↦
          ⟨fun h ↦ h.elim (fun h1 ↦ (lt_asymm (hgt u (hUI hu) w (h6 hw)) h1.1).elim) (·.2),
           fun hadj ↦ Or.inr ⟨hgt u (hUI hu) w (h6 hw), hadj⟩⟩
        exact mem_union_right _ ((P.mk_mem_nonUniforms G₂).mpr
          ⟨hU, hW, h8, fun hu ↦ hh ((isDirUniform_iff_isUniform_of_adj_iff D G₂ hiff).mpr
            (hu.mono (by linarith)))⟩)
  have hm : 2 * #P.parts ≤ Fintype.card V := by
    set M := stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀
    have hG : stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀ ≤ M * 4 ^ M := by
      rw [Function.iterate_succ_apply', stepBound]
    have hr : 1 ≤ M := lt_of_lt_of_le h7 (stepBound_iterate_mono (Nat.zero_le _) t₀)
    have h4 : 2 * 4 ^ M ≤ 16 ^ M := by
      rw [show 16 ^ M = 4 ^ M * 4 ^ M by rw [← mul_pow]; norm_num]
      exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hr))
    exact (Nat.mul_le_mul_left 2 (hc.trans hG)).trans
      ((by nlinarith : 2 * (M * 4 ^ M) ≤ M * 16 ^ M).trans hV)
  have hv1_le : (#v1 : ℝ) ≤ ε₀ * (#P.parts : ℝ) ^ 2 := by
    have hC : #v1 = ∑ U ∈ P.parts, #(P.parts.filter fun W ↦ ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I) := by
      simp only [v1, card_filter, sum_product]
    have hK : ∀ U ∈ P.parts, (#(P.parts.filter fun W ↦ ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I) : ℝ) ≤
        4 * (#P.parts : ℝ) / (#P₀.parts : ℝ) := fun U hU ↦ by
      obtain ⟨I, hI, hUI⟩ := h5 hU
      have hB : (P.parts.filter fun W ↦ ∃ J ∈ P₀.parts, U ⊆ J ∧ W ⊆ J) ⊆
          P.parts.filter fun W ↦ W ⊆ I := fun W hW ↦ by
        rcases mem_filter.mp hW with ⟨hWp, J, hJ, hUJ, h6⟩
        obtain ⟨x, hj⟩ := P.nonempty_of_mem_parts hU
        exact mem_filter.mpr ⟨hWp, P₀.disjoint.elim_finset hI hJ x (hUI hj) (hUJ hj) ▸ h6⟩
      set S := P.parts.filter fun W ↦ W ⊆ I
      have h9 : ∑ W ∈ S, #W ≤ #I := by
        have h4' : (S : Set (Finset V)).PairwiseDisjoint id := fun A hA B hB hne ↦
          P.disjoint (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
        have h3' : #(S.biUnion id) = ∑ W ∈ S, #W := card_biUnion h4'
        exact h3' ▸ card_le_card (biUnion_subset.mpr fun W hW ↦ (mem_filter.mp hW).2)
      have h5' : #S * (Fintype.card V / #P.parts) ≤ Fintype.card V / #P₀.parts + 1 := by
        have h1' : #S * (Fintype.card V / #P.parts) ≤ ∑ W ∈ S, #W := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun W hW ↦ by
            simpa [card_univ] using hd.average_le_card_part (mem_filter.mp hW).1
        exact h1'.trans (h9.trans (by simpa [card_univ] using he.card_part_le_average_add_one hI))
      have hP₀_pos : 0 < #P₀.parts := h3 ▸ h7
      have h7'' : Fintype.card V ≤ 2 * #P.parts * (Fintype.card V / #P.parts) := by
        have := Nat.div_add_mod (Fintype.card V) #P.parts; have := Nat.mod_lt (Fintype.card V) hx
        have := Nat.div_pos (by omega : #P.parts ≤ Fintype.card V) hx; nlinarith
      have h8'' : #P₀.parts * (Fintype.card V / #P₀.parts + 1) ≤ 2 * Fintype.card V := by
        have := Nat.div_mul_le_self (Fintype.card V) #P₀.parts; nlinarith
      have h6' : #S * #P₀.parts ≤ 4 * #P.parts := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < Fintype.card V by omega)
        calc #S * #P₀.parts * Fintype.card V
            ≤ #S * #P₀.parts * (2 * #P.parts * (Fintype.card V / #P.parts)) :=
              Nat.mul_le_mul_left _ h7''
          _ = 2 * #P.parts * #P₀.parts * (#S * (Fintype.card V / #P.parts)) := by ring
          _ ≤ 2 * #P.parts * #P₀.parts * (Fintype.card V / #P₀.parts + 1) :=
              Nat.mul_le_mul_left _ h5'
          _ = 2 * #P.parts * (#P₀.parts * (Fintype.card V / #P₀.parts + 1)) := by ring
          _ ≤ 2 * #P.parts * (2 * Fintype.card V) := Nat.mul_le_mul_left _ h8''
          _ = 4 * #P.parts * Fintype.card V := by ring
      exact (Nat.cast_le.mpr (card_le_card hB)).trans
        ((le_div_iff₀ (Nat.cast_pos.mpr hP₀_pos)).mpr (by exact_mod_cast h6'))
    have ho : 4 / (t₀ : ℝ) ≤ ε₀ := (div_le_iff₀ (Nat.cast_pos.mpr h7)).mpr
      (by linarith [(div_le_iff₀ hk).mp ht_eps])
    calc (#v1 : ℝ) = ∑ U ∈ P.parts,
            (#(P.parts.filter fun W ↦ ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I) : ℝ) := by
          rw [hC, Nat.cast_sum]
      _ ≤ ∑ _U ∈ P.parts, (4 * (#P.parts : ℝ) / (#P₀.parts : ℝ)) := sum_le_sum hK
      _ = (4 / (t₀ : ℝ)) * (#P.parts : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, h3]; ring
      _ ≤ ε₀ * (#P.parts : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ho (sq_nonneg _)
  have ha : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], P.IsUniform G ε₀ →
      (#(P.nonUniforms G ε₀) : ℝ) ≤ ε₀ * (#P.parts : ℝ) ^ 2 := fun G _ hU ↦ by
    have h1 : (#(P.nonUniforms G ε₀) : ℝ) ≤ ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) * ε₀ := hU
    have h2 : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (#P.parts : ℝ) ^ 2 := by
      simpa [sq] using Nat.cast_le (α := ℝ).mpr (Nat.mul_le_mul_left #P.parts (Nat.sub_le _ _))
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hk.le).trans_eq (mul_comm _ _))
  have hO : (#v2 : ℝ) ≤
      (#v1 : ℝ) + (#(P.nonUniforms G₁ ε₀) : ℝ) + (#(P.nonUniforms G₂ ε₀) : ℝ) := by
    exact_mod_cast (card_le_card hz).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  nlinarith [ha G₁ hs, ha G₂ ht, sq_nonneg (#P.parts : ℝ)]

end DirectedRegularity

/-! ### Section 3: Reduced Digraph of a Robust Out-Expander -/

section ReducedDigraph

private lemma sum_parts_arcCountBetween {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (R : V → V → Prop) [DecidableRel R] (A : Finset V) :
    ∑ W ∈ P.parts, ∑ u ∈ A, #(W.filter fun w ↦ R u w) = ∑ u ∈ A, #(univ.filter fun w ↦ R u w) := by
  rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_
  have h1 : (univ.filter fun w : V ↦ R u w) = P.parts.biUnion fun W ↦ W.filter fun w ↦ R u w := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun h ↦ let ⟨W, hWp, hwW⟩ := P.exists_mem (mem_univ w); ⟨W, hWp, hwW, h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  rw [h1, card_biUnion]
  intro B₁ hB₁ B₂ hB₂ hne
  exact (P.disjoint hB₁ hB₂ hne).mono (filter_subset _ _) (filter_subset _ _)

private lemma reduced_deg_ge {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) {ε₀ d₀ η : ℝ} {m : ℕ}
    (hm4 : 4 ≤ m) (hd₀0 : 0 ≤ d₀) (hd₀ : d₀ ≤ η / 8) (hsqrt : 3 * Real.sqrt ε₀ ≤ η / 16)
    (hPcard : ∀ W ∈ P.parts, m ≤ #W ∧ #W ≤ m + 1)
    (htm : (#P.parts : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (B_bad P_good : Finset (Finset V)) (hPgood : P_good = P.parts \ B_bad)
    (hB_bad : (#B_bad : ℝ) ≤ 2 * Real.sqrt ε₀ * (#P.parts : ℝ))
    (A : Finset V) (hA : A ∈ P_good)
    (cnt : Finset V → ℕ) (badN : Finset (Finset V)) (nbr : Finset P_good) (deg : V → ℕ)
    (hbadN : (#badN : ℝ) ≤ Real.sqrt ε₀ * (#P.parts : ℝ))
    (hsum : ∑ W ∈ P.parts, cnt W = ∑ u ∈ A, deg u)
    (hdeg : ∀ v : V, η * (Fintype.card V : ℝ) ≤ (deg v : ℝ))
    (hc_le : ∀ W ∈ P.parts, (cnt W : ℝ) ≤ (#A : ℝ) * (#W : ℝ))
    (hc_lt : ∀ (W : Finset V) (hW : W ∈ P_good),
      (⟨W, hW⟩ : P_good) ∉ nbr → W ∉ badN → (cnt W : ℝ) ≤ d₀ * (#A : ℝ) * (#W : ℝ)) :
    (η / 2) * (#P_good : ℝ) ≤ (#nbr : ℝ) := by
  classical
  set t : ℕ := #P.parts
  set n : ℕ := Fintype.card V
  have hsub_pg : P_good ⊆ P.parts := by rw [hPgood]; exact sdiff_subset
  have hA_parts : A ∈ P.parts := hsub_pg hA
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨A, hA_parts⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega) (hPcard A hA_parts).1
  have hlow : (#A : ℝ) * (η * (n : ℝ)) ≤ ∑ W ∈ P.parts, (cnt W : ℝ) := by
    rw [← Nat.cast_sum, hsum, Nat.cast_sum]
    calc (#A : ℝ) * (η * (n : ℝ)) = ∑ _u ∈ A, (η * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ A, (deg u : ℝ) := sum_le_sum fun u _ ↦ hdeg u
  let v1 : Finset (Finset V) := nbr.image Subtype.val
  have hv1_card : #v1 = #nbr := card_image_of_injective _ Subtype.val_injective
  let v2 : Finset (Finset V) := v1 ∪ B_bad ∪ badN
  have hup : ∑ W ∈ P.parts, (cnt W : ℝ) ≤
      (#A : ℝ) * (((#v1 : ℝ) + (#B_bad : ℝ) + (#badN : ℝ)) * ((m : ℝ) + 1) + d₀ * (n : ℝ)) := by
    have hpt : ∀ W ∈ P.parts, (cnt W : ℝ) ≤
        (if W ∈ v2 then (#A : ℝ) * ((m : ℝ) + 1) else 0) + d₀ * (#A : ℝ) * (#W : ℝ) :=
      fun W hWp ↦ by
      by_cases hv2 : W ∈ v2
      · simp only [hv2, ↓reduceIte]
        have hW_ub : (#W : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hPcard W hWp).2
        exact (hc_le W hWp).trans ((mul_le_mul_of_nonneg_left hW_ub (Nat.cast_nonneg _)).trans
          (by linarith [show 0 ≤ d₀ * (#A : ℝ) * (#W : ℝ) by positivity]))
      · simp only [hv2, ↓reduceIte, zero_add]
        have hn1 : W ∉ v1 := fun h ↦ hv2 (mem_union_left _ (mem_union_left _ h))
        have hn2 : W ∉ B_bad := fun h ↦ hv2 (mem_union_left _ (mem_union_right _ h))
        have hn3 : W ∉ badN := fun h ↦ hv2 (mem_union_right _ h)
        have hWg : W ∈ P_good := by rw [hPgood]; exact mem_sdiff.mpr ⟨hWp, hn2⟩
        exact hc_lt W hWg (fun h ↦ hn1 (mem_image.mpr ⟨⟨W, hWg⟩, h, rfl⟩)) hn3
    have hK : (∑ W ∈ P.parts, if W ∈ v2 then (#A : ℝ) * ((m : ℝ) + 1) else 0) ≤
        (#v2 : ℝ) * ((#A : ℝ) * ((m : ℝ) + 1)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card fun _ h ↦ (mem_filter.mp h).2)) (by positivity)
    have hL : ∑ W ∈ P.parts, d₀ * (#A : ℝ) * (#W : ℝ) = d₀ * (#A : ℝ) * (n : ℝ) := by
      rw [← mul_sum, ← Nat.cast_sum, P.sum_card_parts, card_univ]
    have hv2_le : (#v2 : ℝ) ≤ (#v1 : ℝ) + (#B_bad : ℝ) + (#badN : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hmul_A := mul_le_mul_of_nonneg_right hv2_le (by positivity : 0 ≤ (#A : ℝ) * ((m : ℝ) + 1))
    calc ∑ W ∈ P.parts, (cnt W : ℝ)
        ≤ ∑ W ∈ P.parts, ((if W ∈ v2 then (#A : ℝ) * ((m : ℝ) + 1) else 0) +
            d₀ * (#A : ℝ) * (#W : ℝ)) := sum_le_sum hpt
      _ = _ := sum_add_distrib
      _ ≤ _ := by linarith
  have hG := le_of_mul_le_mul_left (hlow.trans hup) hA_pos
  have h1 : (η - d₀) * ((t : ℝ) * (m : ℝ)) ≤
      ((#v1 : ℝ) + 3 * Real.sqrt ε₀ * (t : ℝ)) * ((m : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left htm (by linarith : 0 ≤ η - d₀)
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
  have hm4_r : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm4
  have h2 : (η / 2 + 3 * Real.sqrt ε₀) * ((m : ℝ) + 1) ≤ (η - d₀) * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsqrt hm_pos.le
    have := mul_le_mul_of_nonneg_right hd₀ hm_pos.le; nlinarith
  have h3 : (η / 2 + 3 * Real.sqrt ε₀) * (t : ℝ) * ((m : ℝ) + 1) ≤
      ((#v1 : ℝ) + 3 * Real.sqrt ε₀ * (t : ℝ)) * ((m : ℝ) + 1) :=
    calc (η / 2 + 3 * Real.sqrt ε₀) * (t : ℝ) * ((m : ℝ) + 1)
        = (t : ℝ) * ((η / 2 + 3 * Real.sqrt ε₀) * ((m : ℝ) + 1)) := by ring
      _ ≤ (t : ℝ) * ((η - d₀) * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 ht_pos.le
      _ ≤ _ := by linarith
  have h4 := le_of_mul_le_mul_right h3 (by positivity : 0 < (m : ℝ) + 1)
  have hpg_le : (#P_good : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (card_le_card hsub_pg)
  rw [← hv1_card]; nlinarith [show 0 ≤ η by linarith]

private lemma reduced_rem_arc_ub {V : Type*} [Fintype V]
    (D : Digraph V) {ε ε₀ d d₀ : ℝ} {k m t : ℕ} (hm1 : 1 ≤ m) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hε₀ : ε₀ = ε / 2) (hd₀ : d₀ = d + ε₀) (hd0 : 0 ≤ d)
    (htm_ub : (t : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (hkm_ub : (k : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (A_cl U : Fin k → Finset V) (hUcard : ∀ i : Fin k, #(U i) = m)
    (hUsub : ∀ i : Fin k, U i ⊆ A_cl i) (hAcard : ∀ i : Fin k, #(A_cl i) ≤ m + 1)
    (badIn : Fin k → Finset (Fin k))
    (hbadIn_mem : ∀ i j : Fin k, (i = j ∨ ¬ D.IsDirUniform ε₀ (A_cl i) (A_cl j)) → i ∈ badIn j)
    (hbadIn_card : ∀ j : Fin k, (#(badIn j) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ))
    (R : Digraph (Fin k)) [DecidableRel R.Adj]
    (hR_iff : ∀ i j : Fin k, R.Adj i j ↔
      i ≠ j ∧ D.IsDirUniform ε₀ (A_cl i) (A_cl j) ∧ d₀ ≤ D.dirPairDensity (A_cl i) (A_cl j))
    (𝒮 𝒯 : Finset (Fin k)) :
    ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)),
        ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (D.arcCountBetween (U i) (U j) : ℝ) ≤
      (Real.sqrt ε₀ + d + ε) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  set n : ℕ := Fintype.card V
  have hinner : ∀ j ∈ (univ \ 𝒯 : Finset (Fin k)),
      ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (D.arcCountBetween (U i) (U j) : ℝ) ≤
        (Real.sqrt ε₀ * (t : ℝ) + (k : ℝ) * (d + ε)) * (m : ℝ) ^ 2 := fun j _ ↦ by
    have hpt : ∀ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (D.arcCountBetween (U i) (U j) : ℝ) ≤
        (if i ∈ badIn j then (m : ℝ) ^ 2 else 0) + (d + ε) * (m : ℝ) ^ 2 := fun i hi ↦ by
      by_cases hbi : i ∈ badIn j
      · simp only [hbi, ↓reduceIte]
        have h1 : (D.arcCountBetween (U i) (U j) : ℝ) ≤ (m : ℝ) ^ 2 :=
          (arcCountBetween_le_mul D (U i) (U j)).trans_eq (by rw [hUcard i, hUcard j, sq])
        linarith [show 0 ≤ (d + ε) * (m : ℝ) ^ 2 by positivity]
      · simp only [hbi, ↓reduceIte, zero_add]
        have hnot_bad : ¬ (i = j ∨ ¬ D.IsDirUniform ε₀ (A_cl i) (A_cl j)) :=
          fun h ↦ hbi (hbadIn_mem i j h)
        have hUnif : D.IsDirUniform ε₀ (A_cl i) (A_cl j) := not_not.mp (not_or.mp hnot_bad).2
        have hdens_lt : D.dirPairDensity (A_cl i) (A_cl j) < d₀ := by_contra fun hge ↦
          (mem_filter.mp hi).2 ((hR_iff i j).mpr ⟨(not_or.mp hnot_bad).1, hUnif, not_lt.mp hge⟩)
        have hhalf : ∀ a : Fin k, (1 / 2 : ℝ) * (#(A_cl a) : ℝ) ≤ (#(U a) : ℝ) := fun a ↦ by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have : (#(A_cl a) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hAcard a
          rw [hUcard a]; linarith
        have hε₀_pos : 0 < ε₀ := by rw [hε₀]; positivity
        have h1 := (hUnif.slice hε₀_pos (by rw [hε₀]; linarith) (hUsub i) (hUsub j)
          (hhalf i) (hhalf j)).2
        have hlt_de : D.dirPairDensity (U i) (U j) < d + ε := by
          have h2 := (abs_lt.mp h1).2; linarith
        have harc := arcCountBetween_le_mul_of_dirPairDensity_lt D (U i) (U j) hlt_de
        rw [hUcard i, hUcard j] at harc
        linarith [show (d + ε) * (m : ℝ) * (m : ℝ) = (d + ε) * (m : ℝ) ^ 2 by ring]
    have hbad_sum : (∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j),
        if i ∈ badIn j then (m : ℝ) ^ 2 else 0) ≤ Real.sqrt ε₀ * (t : ℝ) * (m : ℝ) ^ 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
        (card_le_card fun _ h ↦ (mem_filter.mp h).2)).trans (hbadIn_card j)) (sq_nonneg _)
    have hgood_sum : ∑ _i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (d + ε) * (m : ℝ) ^ 2 ≤
        (k : ℝ) * (d + ε) * (m : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      have hle : (#(𝒮.filter fun i ↦ ¬ R.Adj i j) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin k)
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
    calc ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (D.arcCountBetween (U i) (U j) : ℝ)
        ≤ ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j),
            ((if i ∈ badIn j then (m : ℝ) ^ 2 else 0) + (d + ε) * (m : ℝ) ^ 2) := sum_le_sum hpt
      _ = _ := sum_add_distrib
      _ ≤ _ := by linarith
  have houter : (#(univ \ 𝒯 : Finset (Fin k)) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin k)
  calc ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)),
          ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (D.arcCountBetween (U i) (U j) : ℝ)
      ≤ ∑ _j ∈ (univ \ 𝒯 : Finset (Fin k)),
          (Real.sqrt ε₀ * (t : ℝ) + (k : ℝ) * (d + ε)) * (m : ℝ) ^ 2 := sum_le_sum hinner
    _ = (#(univ \ 𝒯 : Finset (Fin k)) : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * ((Real.sqrt ε₀ * (t : ℝ) + (k : ℝ) * (d + ε)) * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = Real.sqrt ε₀ * ((k : ℝ) * (m : ℝ)) * ((t : ℝ) * (m : ℝ)) +
          (d + ε) * ((k : ℝ) * (m : ℝ)) ^ 2 := by ring
    _ ≤ Real.sqrt ε₀ * (n : ℝ) * (n : ℝ) + (d + ε) * (n : ℝ) ^ 2 := by
        have h1 : Real.sqrt ε₀ * ((k : ℝ) * (m : ℝ)) * ((t : ℝ) * (m : ℝ)) ≤
            Real.sqrt ε₀ * (n : ℝ) * (n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkm_ub (Real.sqrt_nonneg ε₀)) htm_ub
            (by positivity) (by positivity)
        have h2 : (d + ε) * ((k : ℝ) * (m : ℝ)) ^ 2 ≤ (d + ε) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkm_ub 2) (by positivity)
        linarith
    _ = (Real.sqrt ε₀ + d + ε) * (n : ℝ) ^ 2 := by ring

private lemma reduced_rem_arc_lb {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {ν : ℝ} (hν0 : 0 < ν) {k m : ℕ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (U : Fin k → Finset V)
    (hUdisj : ∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j)) (hUcard : ∀ i : Fin k, #(U i) = m)
    (hkm_ub : (k : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (R : Digraph (Fin k)) [DecidableRel R.Adj] (𝒮 : Finset (Fin k)) :
    let 𝒯 := R.robustOutNeighborhood (ν / 2) 𝒮
    let RN := D.robustOutNeighborhood ν (𝒮.biUnion U)
    let R_rem := RN ∩ (univ \ 𝒯).biUnion U
    (#R_rem : ℝ) * ((ν / 2) * (Fintype.card V : ℝ)) ≤
      ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)),
        ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (D.arcCountBetween (U i) (U j) : ℝ) := by
  classical
  intro 𝒯 RN R_rem
  set n : ℕ := Fintype.card V
  set S : Finset V := 𝒮.biUnion U
  have hpt : ∀ v ∈ R_rem, (ν / 2) * (n : ℝ) ≤
      ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)),
        if v ∈ U j then
          ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (#((U i).filter fun u ↦ D.Adj u v) : ℝ)
        else 0 := fun v hv ↦ by
    rcases mem_inter.mp hv with ⟨hvRN, hvRem⟩
    obtain ⟨j, hjT, hvj⟩ := mem_biUnion.mp hvRem
    have hj_not : j ∉ 𝒯 := (mem_sdiff.mp hjT).2
    have hv_deg : ν * (n : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) :=
      mem_robustOutNeighborhood_iff.mp hvRN
    let 𝒮_R := 𝒮.filter fun i ↦ R.Adj i j
    let 𝒮_O := 𝒮.filter fun i ↦ ¬ R.Adj i j
    have h𝒮_R_lt : (#𝒮_R : ℝ) < (ν / 2) * (k : ℝ) := by
      rw [mem_robustOutNeighborhood_iff, Fintype.card_fin, not_le] at hj_not
      have hnc : (R.inNeighborSet j ∩ (𝒮 : Set (Fin k))).ncard = #𝒮_R := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [𝒮_R, and_comm]
      rwa [hnc] at hj_not
    have hsplit_S : (D.inNeighborSet v ∩ (S : Set V)).ncard =
        ∑ i ∈ 𝒮_R, #((U i).filter fun u ↦ D.Adj u v) +
          ∑ i ∈ 𝒮_O, #((U i).filter fun u ↦ D.Adj u v) := by
      have hncS : (D.inNeighborSet v ∩ (S : Set V)).ncard = #(S.filter fun u ↦ D.Adj u v) := by
        rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
      have hSf : S.filter (fun u ↦ D.Adj u v) =
          𝒮.biUnion fun i ↦ (U i).filter fun u ↦ D.Adj u v := by
        ext u; simp only [mem_filter, S, mem_biUnion]
        exact ⟨fun ⟨⟨i, hi, hui⟩, h⟩ ↦ ⟨i, hi, hui, h⟩, fun ⟨i, hi, hui, h⟩ ↦ ⟨⟨i, hi, hui⟩, h⟩⟩
      rw [hncS, hSf, card_biUnion fun i _ i' _ hii' ↦
        (hUdisj i i' hii').mono (filter_subset _ _) (filter_subset _ _)]
      exact (sum_filter_add_sum_filter_not 𝒮 (fun i ↦ R.Adj i j) _).symm
    have hR_ub : (∑ i ∈ 𝒮_R, (#((U i).filter fun u ↦ D.Adj u v) : ℝ)) ≤ (ν / 2) * (n : ℝ) := by
      calc (∑ i ∈ 𝒮_R, (#((U i).filter fun u ↦ D.Adj u v) : ℝ))
          ≤ ∑ i ∈ 𝒮_R, (#(U i) : ℝ) :=
            sum_le_sum fun i _ ↦ Nat.cast_le.mpr (card_le_card (filter_subset _ _))
        _ = (#𝒮_R : ℝ) * (m : ℝ) := by simp_rw [hUcard, sum_const, nsmul_eq_mul]
        _ ≤ ((ν / 2) * (k : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right h𝒮_R_lt.le hm_pos.le
        _ ≤ (ν / 2) * (n : ℝ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkm_ub (by positivity)
    have hO_lb : (ν / 2) * (n : ℝ) ≤ ∑ i ∈ 𝒮_O, (#((U i).filter fun u ↦ D.Adj u v) : ℝ) := by
      have hcast : ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) =
          ∑ i ∈ 𝒮_R, (#((U i).filter fun u ↦ D.Adj u v) : ℝ) +
            ∑ i ∈ 𝒮_O, (#((U i).filter fun u ↦ D.Adj u v) : ℝ) := by exact_mod_cast hsplit_S
      linarith
    have hflt : (univ \ 𝒯 : Finset (Fin k)).filter (fun j' ↦ v ∈ U j') = {j} := by
      ext j'; simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨_, hvj'⟩ ↦ by_contra fun hne ↦ disjoint_left.mp (hUdisj j' j hne) hvj' hvj,
        fun h ↦ h ▸ ⟨hj_not, hvj⟩⟩
    rwa [← sum_filter, hflt, sum_singleton]
  have harc_sum : ∀ A B : Finset V, (D.arcCountBetween A B : ℝ) =
      ∑ v ∈ B, (#(A.filter fun u ↦ D.Adj u v) : ℝ) := fun A B ↦ by
    rw [D.arcCountBetween_eq_sum_inNeighbor]
    have hnc : ∀ v : V, (D.inNeighborSet v ∩ (A : Set V)).ncard = #{u ∈ A | D.Adj u v} := fun v ↦ by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
    simp_rw [hnc, Nat.cast_sum]
  calc (#R_rem : ℝ) * ((ν / 2) * (n : ℝ))
      = ∑ _v ∈ R_rem, ((ν / 2) * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ R_rem, ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)),
          (if v ∈ U j then ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j),
            (#((U i).filter fun u ↦ D.Adj u v) : ℝ) else 0) := sum_le_sum hpt
    _ = ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)), ∑ v ∈ R_rem,
          (if v ∈ U j then ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j),
            (#((U i).filter fun u ↦ D.Adj u v) : ℝ) else 0) := sum_comm
    _ ≤ ∑ j ∈ (univ \ 𝒯 : Finset (Fin k)), ∑ v ∈ U j,
          ∑ i ∈ (𝒮.filter fun i ↦ ¬ R.Adj i j), (#((U i).filter fun u ↦ D.Adj u v) : ℝ) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun _ hv ↦ (mem_filter.mp hv).2)
          (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = _ := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]; exact sum_congr rfl fun i _ ↦ (harc_sum (U i) (U j)).symm

private lemma reduced_robustOutExpander {V : Type*} [Fintype V]
    (D : Digraph V) {ε ε₀ d d₀ ν τ : ℝ} {k m t : ℕ} (hm4 : 4 ≤ m) (hk0 : 0 < k)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hε₀ : ε₀ = ε / 2) (hd₀ : d₀ = d + ε₀) (hd0 : 0 ≤ d)
    (hν0 : 0 < ν) (hτ0 : 0 ≤ τ) (hsqrt : Real.sqrt ε ≤ ν / 16) (h4sq : 4 * Real.sqrt ε ≤ 1 / 2)
    (hd_ub : d + ε + 2 * Real.sqrt ε ≤ ν ^ 2 / 8)
    (htm_ub : (t : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (A_cl U : Fin k → Finset V) (hUdisj : ∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j))
    (hUcard : ∀ i : Fin k, #(U i) = m) (hUsub : ∀ i : Fin k, U i ⊆ A_cl i)
    (hAcard : ∀ i : Fin k, #(A_cl i) ≤ m + 1)
    (hmiss : (Fintype.card V : ℝ) - (k : ℝ) * (m : ℝ) ≤ 4 * Real.sqrt ε * (Fintype.card V : ℝ))
    (hkm_ub : (k : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (badIn : Fin k → Finset (Fin k))
    (hbadIn_mem : ∀ i j : Fin k, (i = j ∨ ¬ D.IsDirUniform ε₀ (A_cl i) (A_cl j)) → i ∈ badIn j)
    (hbadIn_card : ∀ j : Fin k, (#(badIn j) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ))
    (R : Digraph (Fin k))
    (hR_iff : ∀ i j : Fin k, R.Adj i j ↔
      i ≠ j ∧ D.IsDirUniform ε₀ (A_cl i) (A_cl j) ∧ d₀ ≤ D.dirPairDensity (A_cl i) (A_cl j))
    (hD : D.IsRobustOutExpander ν τ) :
    R.IsRobustOutExpander (ν / 2) (2 * τ) := by
  classical
  set n : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (mul_pos hk_pos hm_pos) hkm_ub
  have h2km : (n : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by nlinarith
  rw [isRobustOutExpander_iff]
  intro 𝒮 h𝒮_low h𝒮_high
  rw [Fintype.card_fin] at h𝒮_low h𝒮_high
  set 𝒯 : Finset (Fin k) := R.robustOutNeighborhood (ν / 2) 𝒮
  let S : Finset V := 𝒮.biUnion U
  have hScard_r : (#S : ℝ) = (#𝒮 : ℝ) * (m : ℝ) := by
    have hc : #S = #𝒮 * m := by
      rw [card_biUnion (fun i _ j _ hij ↦ hUdisj i j hij)]; simp_rw [hUcard, sum_const, smul_eq_mul]
    exact_mod_cast hc
  have hS_low : τ * (n : ℝ) ≤ (#S : ℝ) := by
    rw [hScard_r]
    exact (by nlinarith : τ * (n : ℝ) ≤ (2 * τ * (k : ℝ)) * (m : ℝ)).trans
      (mul_le_mul_of_nonneg_right h𝒮_low hm_pos.le)
  have hS_high : (#S : ℝ) ≤ (1 - τ) * (n : ℝ) := by
    have h12τ : 0 ≤ 1 - 2 * τ := by
      have : (0 : ℝ) ≤ (#𝒮 : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [hScard_r]
    exact (mul_le_mul_of_nonneg_right h𝒮_high hm_pos.le).trans (by nlinarith)
  set RN : Finset V := D.robustOutNeighborhood ν S
  have hexp : (#S : ℝ) + ν * (n : ℝ) ≤ (#RN : ℝ) := isRobustOutExpander_iff.mp hD S hS_low hS_high
  let V_miss : Finset V := univ \ (univ.biUnion U)
  let V_T : Finset V := 𝒯.biUnion U
  let R_rem : Finset V := RN ∩ ((univ \ 𝒯).biUnion U)
  have hRN_sub : RN ⊆ V_T ∪ V_miss ∪ R_rem := fun v hv ↦ by
    by_cases hvU : v ∈ (univ : Finset (Fin k)).biUnion U
    · obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hvU
      by_cases hjT : j ∈ 𝒯
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j, hjT, hvj⟩))
      · exact mem_union_right _
          (mem_inter.mpr ⟨hv, mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, hjT⟩, hvj⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hvU⟩))
  have hVT_card : (#V_T : ℝ) = (#𝒯 : ℝ) * (m : ℝ) := by
    have hc : #V_T = #𝒯 * m := by
      rw [card_biUnion (fun i _ j _ hij ↦ hUdisj i j hij)]; simp_rw [hUcard, sum_const, smul_eq_mul]
    exact_mod_cast hc
  have hVmiss_card : (#V_miss : ℝ) ≤ 4 * Real.sqrt ε * (n : ℝ) := by
    have hbi : #(univ.biUnion U : Finset V) = k * m := by
      rw [card_biUnion (fun i _ j _ hij ↦ hUdisj i j hij)]
      simp_rw [hUcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hkm_nat : k * m ≤ n := by exact_mod_cast hkm_ub
    have hsd : #V_miss + k * m = n := by
      have h1 := card_sdiff_add_card_inter (univ : Finset V) (univ.biUnion U)
      rwa [univ_inter, hbi, card_univ] at h1
    have hs_r : (#V_miss : ℝ) + (k : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hsd
    linarith
  have hRN_split : (#RN : ℝ) ≤ (#V_T : ℝ) + (#V_miss : ℝ) + (#R_rem : ℝ) := by
    exact_mod_cast (card_le_card hRN_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have harc_lb := reduced_rem_arc_lb D hν0 hm_pos U hUdisj hUcard hkm_ub R 𝒮
  have harc_ub := reduced_rem_arc_ub D (by omega) hε0 hε_half hε₀ hd₀ hd0 htm_ub hkm_ub A_cl U
    hUcard hUsub hAcard badIn hbadIn_mem hbadIn_card R hR_iff 𝒮 𝒯
  have hRrem_ub : (#R_rem : ℝ) ≤ (ν / 4) * (n : ℝ) := by
    have hsq_le : Real.sqrt ε₀ ≤ 2 * Real.sqrt ε := by
      linarith [Real.sqrt_le_sqrt (show ε₀ ≤ ε by rw [hε₀]; linarith), Real.sqrt_nonneg ε]
    have hprod : (Real.sqrt ε₀ + d + ε) * (n : ℝ) ^ 2 ≤ (ν ^ 2 / 8) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h1 : (#R_rem : ℝ) * ((ν / 2) * (n : ℝ)) ≤ ((ν / 4) * (n : ℝ)) * ((ν / 2) * (n : ℝ)) := by
      have : ((ν / 4) * (n : ℝ)) * ((ν / 2) * (n : ℝ)) = (ν ^ 2 / 8) * (n : ℝ) ^ 2 := by ring
      linarith [harc_lb.trans harc_ub]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h4sq_ub : 4 * Real.sqrt ε * (n : ℝ) ≤ (ν / 4) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
  have hT_m : (#S : ℝ) + (ν / 2) * (n : ℝ) ≤ (#𝒯 : ℝ) * (m : ℝ) := by linarith
  have hkm_n : (ν / 2) * ((k : ℝ) * (m : ℝ)) ≤ (ν / 2) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hkm_ub (by positivity)
  have hmul_m : ((#𝒮 : ℝ) + (ν / 2) * (k : ℝ)) * (m : ℝ) ≤ (#𝒯 : ℝ) * (m : ℝ) := by
    rw [hScard_r] at hT_m; linarith
  change (#𝒮 : ℝ) + (ν / 2) * (Fintype.card (Fin k) : ℝ) ≤ (#𝒯 : ℝ)
  rw [Fintype.card_fin]
  exact le_of_mul_le_mul_right hmul_m hm_pos

private lemma card_bij_reduced_nbr {V : Type*} {k : ℕ} {P_good : Finset (Finset V)}
    (e : Fin k ≃ P_good) (P_adj : Fin k → Prop) [DecidablePred P_adj]
    (Q_adj : P_good → Prop) [DecidablePred Q_adj] (hiff : ∀ j : Fin k, P_adj j ↔ Q_adj (e j)) :
    #(univ.filter P_adj) = #(univ.filter Q_adj) :=
  card_bij (fun j _ ↦ e j)
    (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, (hiff j).mp (mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun B hB ↦ ⟨e.symm B, mem_filter.mpr ⟨mem_univ _,
      (hiff (e.symm B)).mpr (by simpa using (mem_filter.mp hB).2)⟩, e.apply_symm_apply B⟩)

/-- **Reduced digraph of a robust out-expander**: given `ε, d, ν, τ, η` with
`ε ≪ d ≪ ν ≤ τ ≪ η` and `t₀ : ℕ`, there exist `N₀, T_max` (depending only on `ε, t₀`) such that
every robust `(ν, τ)`-out-expander `D` on `n ≥ N₀` vertices with `δ^0(D) ≥ η * n` admits
`k` (`t₀ ≤ k ≤ T_max`, `0 < k`), `m ≥ 4`, pairwise-disjoint clusters `U : Fin k → Finset V` of
equal size `m` covering all but at most `4 * √ε * n` vertices, and a loopless reduced digraph
`R : Digraph (Fin k)` whose arcs `(i, j)` have `D.IsDirUniform ε (U i) (U j)` and density at least
`d`, satisfying `R.IsRobustOutExpander (ν / 2) (2 * τ)` and
`R.outDegree i, R.inDegree i ≥ (η / 2) * k`. -/
theorem exists_regular_reduced_robustOutExpander.{u}
    {ε d ν τ η : ℝ} (t₀ : ℕ)
    (hε0 : 0 < ε) (hd0 : 0 < d) (hν0 : 0 < ν) (hντ : ν ≤ τ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsqrt : Real.sqrt ε ≤ min (ν / 16) (η / 48))
    (hd_ub : d + ε + 2 * Real.sqrt ε ≤ min (η / 8) (ν ^ 2 / 8)) :
    ∃ (N₀ T_max : ℕ), 0 < T_max ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        N₀ ≤ Fintype.card V →
        D.IsRobustOutExpander ν τ →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∃ (k m : ℕ) (U : Fin k → Finset V) (R : Digraph (Fin k)),
          t₀ ≤ k ∧ 0 < k ∧ k ≤ T_max ∧ 4 ≤ m ∧
          (∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j)) ∧
          (∀ i : Fin k, #(U i) = m) ∧
          ((Fintype.card V : ℝ) - (k : ℝ) * (m : ℝ) ≤ 4 * Real.sqrt ε * (Fintype.card V : ℝ)) ∧
          R.IsLoopless ∧
          (∀ i j : Fin k, R.Adj i j →
            D.IsDirUniform ε (U i) (U j) ∧ d ≤ D.dirPairDensity (U i) (U j)) ∧
          R.IsRobustOutExpander (ν / 2) (2 * τ) ∧
          (∀ i : Fin k, (η / 2) * (k : ℝ) ≤ (R.outDegree i : ℝ) ∧
            (η / 2) * (k : ℝ) ≤ (R.inDegree i : ℝ)) := by
  let ε₀ : ℝ := ε / 2
  have hε₀0 : 0 < ε₀ := by positivity
  have hsqrt_η : Real.sqrt ε ≤ η / 48 := hsqrt.trans (min_le_right _ _)
  have hsqrt_ν : Real.sqrt ε ≤ ν / 16 := hsqrt.trans (min_le_left _ _)
  have h4sq : 4 * Real.sqrt ε ≤ 1 / 2 := by linarith
  have hε_half : ε ≤ 1 / 2 := by
    have hsq : Real.sqrt ε ≤ 1 / 8 := by linarith
    have : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
    nlinarith [Real.sqrt_nonneg ε]
  have hε₀1 : ε₀ ≤ 1 := by dsimp [ε₀]; linarith
  let t₀' : ℕ := max (max (2 * t₀) 7)
    (max (Nat.ceil (200 / (ε₀ / 4) ^ 5)) (Nat.ceil (4 / (ε₀ / 4))))
  let T_max : ℕ := SzemerediRegularity.stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊ + 1] t₀'
  let m_min : ℕ := max 4 (Nat.ceil (1 / Real.sqrt ε))
  let N₀ : ℕ := max (SzemerediRegularity.stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊] t₀' *
    16 ^ SzemerediRegularity.stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊] t₀') (T_max * m_min)
  have hT_pos : 0 < T_max := by
    have ht7 : 7 ≤ t₀' := by simp only [t₀']; omega
    have hle : t₀' ≤ T_max := stepBound_iterate_mono (Nat.zero_le _) t₀'
    omega
  refine ⟨N₀, T_max, hT_pos, fun {V} _ D hV hD hdeg ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hV1 := (le_max_left _ _).trans hV
  have hV2 : T_max * m_min ≤ n := (le_max_right _ _).trans hV
  have ht7 : 7 ≤ t₀' := by simp only [t₀']; omega
  have ht_eps : 4 / (ε₀ / 4) ≤ (t₀' : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀']; omega))
  have ht200 : 200 / (ε₀ / 4) ^ 5 ≤ (t₀' : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀']; omega))
  obtain ⟨P, hPeq, ht₀', ht_ub, bad, _, hbad_mem, hbad_card⟩ :=
    directed_szemeredi_regularity_uniform D hε₀0 hε₀1 ht7 ht_eps ht200 hV1
  set t : ℕ := #P.parts
  set m : ℕ := n / t
  have ht_pos_n : 0 < t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos_n
  have hm_min : m_min ≤ m := (Nat.le_div_iff_mul_le ht_pos_n).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right m_min ht_ub).trans hV2)
  have hm4 : 4 ≤ m := le_trans (by simp only [m_min]; omega) hm_min
  have hm_sq : 1 / Real.sqrt ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (by simp only [m_min]; omega) hm_min))
  have hPcard : ∀ W ∈ P.parts, m ≤ #W ∧ #W ≤ m + 1 := fun W hW ↦
    ⟨by simpa [card_univ] using hPeq.average_le_card_part hW,
     by simpa [card_univ] using hPeq.card_part_le_average_add_one hW⟩
  have htm_ub : (t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n t
  let v_out : Finset V → Finset (Finset V) := fun A ↦
    P.parts.filter fun B ↦ A = B ∨ ¬ D.IsDirUniform ε₀ A B
  let v_in : Finset V → Finset (Finset V) := fun B ↦
    P.parts.filter fun A ↦ A = B ∨ ¬ D.IsDirUniform ε₀ A B
  let B_bad : Finset (Finset V) :=
    P.parts.filter fun A ↦ Real.sqrt ε₀ * (t : ℝ) < (#(v_out A) : ℝ) + (#(v_in A) : ℝ)
  have hsum_bad : ∑ A ∈ P.parts, ((#(v_out A) : ℝ) + (#(v_in A) : ℝ)) ≤ 2 * ε₀ * (t : ℝ) ^ 2 := by
    set BP := (P.parts ×ˢ P.parts).filter fun p ↦ p.1 = p.2 ∨ ¬ D.IsDirUniform ε₀ p.1 p.2
    have hBP_le : (#BP : ℝ) ≤ (#bad : ℝ) := Nat.cast_le.mpr (card_le_card fun p hp ↦
      let ⟨hpP, hcond⟩ := mem_filter.mp hp; let ⟨h1, h2⟩ := mem_product.mp hpP
      hbad_mem p.1 h1 p.2 h2 hcond)
    have h1 : ∑ A ∈ P.parts, #(v_out A) = #BP := by simp only [v_out, BP, card_filter, sum_product]
    have h2 : ∑ B ∈ P.parts, #(v_in B) = #BP := by
      simp only [v_in, BP, card_filter, sum_product_right]
    rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2]; linarith [hbad_card, hBP_le]
  have hB_bad_le : (#B_bad : ℝ) ≤ 2 * Real.sqrt ε₀ * (t : ℝ) := by
    have hmul : (#B_bad : ℝ) * (Real.sqrt ε₀ * (t : ℝ)) ≤ 2 * ε₀ * (t : ℝ) ^ 2 :=
      calc (#B_bad : ℝ) * (Real.sqrt ε₀ * (t : ℝ))
          = ∑ _A ∈ B_bad, (Real.sqrt ε₀ * (t : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ B_bad, ((#(v_out A) : ℝ) + (#(v_in A) : ℝ)) :=
            sum_le_sum fun A hA ↦ (mem_filter.mp hA).2.le
        _ ≤ ∑ A ∈ P.parts, ((#(v_out A) : ℝ) + (#(v_in A) : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
        _ ≤ 2 * ε₀ * (t : ℝ) ^ 2 := hsum_bad
    have hpos : 0 < Real.sqrt ε₀ * (t : ℝ) := mul_pos (Real.sqrt_pos.mpr hε₀0) ht_pos
    have hrhs : 2 * ε₀ * (t : ℝ) ^ 2 = (2 * Real.sqrt ε₀ * (t : ℝ)) * (Real.sqrt ε₀ * (t : ℝ)) := by
      have hsq := Real.mul_self_sqrt hε₀0.le
      calc 2 * ε₀ * (t : ℝ) ^ 2 = 2 * (Real.sqrt ε₀ * Real.sqrt ε₀) * (t : ℝ) ^ 2 := by rw [hsq]
        _ = (2 * Real.sqrt ε₀ * (t : ℝ)) * (Real.sqrt ε₀ * (t : ℝ)) := by ring
    exact le_of_mul_le_mul_right (hrhs ▸ hmul) hpos
  let P_good : Finset (Finset V) := P.parts \ B_bad
  have hPgood_card : #P_good + #B_bad = t := by
    have hsd := card_sdiff_add_card_inter P.parts B_bad
    rwa [inter_eq_right.mpr (filter_subset _ _)] at hsd
  have hPgood_ge : (1 - 2 * Real.sqrt ε₀) * (t : ℝ) ≤ (#P_good : ℝ) := by
    have hcast : (#P_good : ℝ) + (#B_bad : ℝ) = (t : ℝ) := by exact_mod_cast hPgood_card
    linarith
  have hbad_pt : ∀ A ∈ P_good, (#(v_out A) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) ∧
      (#(v_in A) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) := fun A hA ↦ by
    have hnot : ¬ Real.sqrt ε₀ * (t : ℝ) < (#(v_out A) : ℝ) + (#(v_in A) : ℝ) := fun h ↦
      (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨(mem_sdiff.mp hA).1, h⟩)
    push Not at hnot
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) #(v_in A)],
      by linarith [Nat.cast_nonneg (α := ℝ) #(v_out A)]⟩
  set k : ℕ := #P_good
  have hsq₀_le : Real.sqrt ε₀ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by dsimp [ε₀]; linarith)
  have hk_ge_half : (t : ℝ) / 2 ≤ (k : ℝ) := by
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * Real.sqrt ε₀ := by linarith
    exact (by ring : (t : ℝ) / 2 = (1 / 2 : ℝ) * (t : ℝ)).le.trans
      ((mul_le_mul_of_nonneg_right h12 ht_pos.le).trans hPgood_ge)
  have hkt₀ : t₀ ≤ k := by
    have : (2 * t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (by simp only [t₀']; omega) ht₀'
    exact_mod_cast (by linarith : (t₀ : ℝ) ≤ (k : ℝ))
  have hk0 : 0 < k := by
    have : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (ht7.trans ht₀')
    exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hkT : k ≤ T_max := (card_le_card sdiff_subset).trans ht_ub
  let e : Fin k ≃ P_good :=
    (finCongr (Fintype.card_coe P_good).symm).trans (Fintype.equivFin P_good).symm
  have hU_ex : ∀ i : Fin k, ∃ S ⊆ (e i).val, #S = m := fun i ↦
    exists_subset_card_eq (hPcard (e i).val (sdiff_subset (e i).property)).1
  choose U hUsub hUcard using hU_ex
  have hUdisj : ∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j) := fun i j hij ↦
    (P.disjoint (sdiff_subset (e i).property) (sdiff_subset (e j).property)
      (Subtype.coe_ne_coe.mpr (e.injective.ne hij))).mono (hUsub i) (hUsub j)
  have hkm_ub : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
      (Nat.cast_nonneg _)).trans htm_ub
  have hmiss : (n : ℝ) - (k : ℝ) * (m : ℝ) ≤ 4 * Real.sqrt ε * (n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have ht_le_sq : (t : ℝ) ≤ Real.sqrt ε * (n : ℝ) := by
      have h1 : (t : ℝ) / Real.sqrt ε ≤ (n : ℝ) :=
        calc (t : ℝ) / Real.sqrt ε = (t : ℝ) * (1 / Real.sqrt ε) := by ring
          _ ≤ (t : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_sq ht_pos.le
          _ ≤ (n : ℝ) := htm_ub
      exact ((div_le_iff₀ hsq_pos).mp h1).trans_eq (mul_comm _ _)
    have hmod : (n : ℝ) - (t : ℝ) * (m : ℝ) ≤ (t : ℝ) := by
      have hnat : n < t * m + t := by
        have h1 := Nat.div_add_mod n t; have h2 := Nat.mod_lt n ht_pos_n
        change t * m + n % t = n at h1; omega
      have hr : (n : ℝ) < (t : ℝ) * (m : ℝ) + (t : ℝ) := by exact_mod_cast hnat
      linarith
    have htk : (t : ℝ) - (k : ℝ) = (#B_bad : ℝ) := by
      have hcast : (k : ℝ) + (#B_bad : ℝ) = (t : ℝ) := by exact_mod_cast hPgood_card
      linarith
    have hB_m : (#B_bad : ℝ) * (m : ℝ) ≤ 2 * Real.sqrt ε * (n : ℝ) :=
      calc (#B_bad : ℝ) * (m : ℝ)
          ≤ (2 * Real.sqrt ε₀ * (t : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hB_bad_le (Nat.cast_nonneg _)
        _ ≤ (2 * Real.sqrt ε * (t : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) ht_pos.le) (Nat.cast_nonneg _)
        _ = 2 * Real.sqrt ε * ((t : ℝ) * (m : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt ε * (n : ℝ) := mul_le_mul_of_nonneg_left htm_ub (by positivity)
    linarith [show (n : ℝ) - (k : ℝ) * (m : ℝ) =
      ((n : ℝ) - (t : ℝ) * (m : ℝ)) + (#B_bad : ℝ) * (m : ℝ) by rw [← htk]; ring]
  let d₀ : ℝ := d + ε₀
  let R : Digraph (Fin k) :=
    { Adj := fun i j ↦ i ≠ j ∧ D.IsDirUniform ε₀ (e i).val (e j).val ∧
        d₀ ≤ D.dirPairDensity (e i).val (e j).val }
  have hR_pairs : ∀ i j : Fin k, R.Adj i j →
      D.IsDirUniform ε (U i) (U j) ∧ d ≤ D.dirPairDensity (U i) (U j) := fun i j hij ↦ by
    have hhalf : ∀ a : Fin k, (1 / 2 : ℝ) * (#((e a).val) : ℝ) ≤ (#(U a) : ℝ) := fun a ↦ by
      have : (#((e a).val) : ℝ) ≤ (m : ℝ) + 1 := by
          exact_mod_cast (hPcard _ (sdiff_subset (e a).property)).2
      have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm4
      rw [hUcard a]; linarith
    have hslice := hij.2.1.slice_two_mul hij.2.2 hε₀0 le_rfl (by dsimp [ε₀]; linarith)
      (hUsub i) (hUsub j) (hhalf i) (hhalf j)
    rw [show 2 * ε₀ = ε by dsimp [ε₀]; ring, show d₀ - ε₀ = d by dsimp [d₀]; ring] at hslice
    exact hslice
  have hn_ne : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by omega)
    (le_trans (Nat.mul_pos (by omega : 0 < T_max) (by omega : 0 < m_min)) hV2))
  have hdeg_pt := real_le_minSemidegree_iff.mp hdeg
  have hR_deg : ∀ i : Fin k, (η / 2) * (k : ℝ) ≤ (R.outDegree i : ℝ) ∧
      (η / 2) * (k : ℝ) ≤ (R.inDegree i : ℝ) := fun i ↦ by
    have hd₀0 : 0 ≤ d₀ := by dsimp [d₀]; positivity
    have hd₀_ub : d₀ ≤ η / 8 := by
      have := hd_ub.trans (min_le_left _ _); dsimp [d₀, ε₀]; linarith [Real.sqrt_nonneg ε]
    have hsq_ub : 3 * Real.sqrt ε₀ ≤ η / 16 := by linarith
    let nbrOut : Finset P_good := univ.filter fun B ↦
      (e i).val ≠ B.val ∧ D.IsDirUniform ε₀ (e i).val B.val ∧ d₀ ≤ D.dirPairDensity (e i).val B.val
    let nbrIn : Finset P_good := univ.filter fun A ↦
      A.val ≠ (e i).val ∧ D.IsDirUniform ε₀ A.val (e i).val ∧ d₀ ≤ D.dirPairDensity A.val (e i).val
    have hout_eq : R.outDegree i = #nbrOut := by
      rw [outDegree_eq_card_filter]
      exact card_bij_reduced_nbr e (fun j ↦ R.Adj i j) _ fun j ↦
        ⟨fun ⟨hne, h⟩ ↦ ⟨Subtype.coe_ne_coe.mpr (e.injective.ne hne), h⟩,
         fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg (fun x ↦ x.val) (congrArg e heq)), h⟩⟩
    have hin_eq : R.inDegree i = #nbrIn := by
      rw [inDegree_eq_card_filter]
      exact card_bij_reduced_nbr e (fun j ↦ R.Adj j i) _ fun j ↦
        ⟨fun ⟨hne, h⟩ ↦ ⟨Subtype.coe_ne_coe.mpr (e.injective.ne hne), h⟩,
         fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg (fun x ↦ x.val) (congrArg e heq)), h⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hout_eq, show (k : ℝ) = (#P_good : ℝ) from rfl]
      refine reduced_deg_ge P hm4 hd₀0 hd₀_ub hsq_ub hPcard htm_ub B_bad P_good rfl hB_bad_le
        (e i).val (e i).property (fun W ↦ D.arcCountBetween (e i).val W) (v_out
            (e i).val) nbrOut D.outDegree
        (hbad_pt (e i).val (e i).property).1 ?_ (fun v ↦ (hdeg_pt v).1)
        (fun W _ ↦ arcCountBetween_le_mul D (e i).val W) fun W hW hnn hnb ↦ ?_
      · have hnc : ∀ A B : Finset V,
            D.arcCountBetween A B = ∑ u ∈ A, #(B.filter fun w ↦ D.Adj u w) := by
          intro A B; rw [D.arcCountBetween_eq_sum_outNeighbor]
          refine sum_congr rfl fun u _ ↦ ?_
          rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
        simp_rw [hnc, D.outDegree_eq_card_filter]
        exact sum_parts_arcCountBetween P D.Adj (e i).val
      · have hnot : ¬ ((e i).val = W ∨ ¬ D.IsDirUniform ε₀ (e i).val W) := fun h ↦
          hnb (mem_filter.mpr ⟨sdiff_subset hW, h⟩)
        exact arcCountBetween_le_mul_of_dirPairDensity_lt D (e i).val W (by_contra fun hge ↦
          hnn (mem_filter.mpr ⟨mem_univ _, (not_or.mp hnot).1,
            not_not.mp (not_or.mp hnot).2, not_lt.mp hge⟩))
    · rw [hin_eq, show (k : ℝ) = (#P_good : ℝ) from rfl]
      refine reduced_deg_ge P hm4 hd₀0 hd₀_ub hsq_ub hPcard htm_ub B_bad P_good rfl hB_bad_le
        (e i).val (e i).property (fun W ↦ D.arcCountBetween W (e i).val) (v_in
            (e i).val) nbrIn D.inDegree
        (hbad_pt (e i).val (e i).property).2 ?_ (fun v ↦ (hdeg_pt v).2)
        (fun W _ ↦ (arcCountBetween_le_mul D W (e i).val).trans_eq (mul_comm _ _))
        fun W hW hnn hnb ↦ ?_
      · have hnc : ∀ A B : Finset V,
            D.arcCountBetween B A = ∑ u ∈ A, #(B.filter fun w ↦ D.Adj w u) := by
          intro A B; rw [D.arcCountBetween_eq_sum_inNeighbor]
          refine sum_congr rfl fun u _ ↦ ?_
          rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
        simp_rw [hnc, D.inDegree_eq_card_filter]
        exact sum_parts_arcCountBetween P (fun u w ↦ D.Adj w u) (e i).val
      · have hnot : ¬ (W = (e i).val ∨ ¬ D.IsDirUniform ε₀ W (e i).val) := fun h ↦
          hnb (mem_filter.mpr ⟨sdiff_subset hW, h⟩)
        exact (arcCountBetween_le_mul_of_dirPairDensity_lt D W (e i).val (by_contra fun hge ↦
          hnn (mem_filter.mpr ⟨mem_univ _, (not_or.mp hnot).1,
            not_not.mp (not_or.mp hnot).2, not_lt.mp hge⟩))).trans_eq (by ring)
  let badIn : Fin k → Finset (Fin k) := fun j ↦
    univ.filter fun i ↦ (e i).val ∈ v_in (e j).val
  have hbadIn_mem : ∀ i j : Fin k,
      (i = j ∨ ¬ D.IsDirUniform ε₀ (e i).val (e j).val) → i ∈ badIn j := fun i j h ↦
    mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨sdiff_subset (e i).property,
      h.imp (fun hij ↦ by rw [hij]) id⟩⟩
  have hbadIn_card : ∀ j : Fin k, (#(badIn j) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) := fun j ↦ by
    have hle : #(badIn j) ≤ #(v_in (e j).val) := card_le_card_of_injOn (fun i ↦ (e i).val)
      (fun i hi ↦ (mem_filter.mp hi).2) (fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq))
    exact (Nat.cast_le.mpr hle).trans (hbad_pt (e j).val (e j).property).2
  have hR_exp : R.IsRobustOutExpander (ν / 2) (2 * τ) :=
    reduced_robustOutExpander D hm4 hk0 hε0 hε_half rfl rfl hd0.le hν0 (hν0.le.trans hντ)
      hsqrt_ν h4sq (hd_ub.trans (min_le_right _ _)) htm_ub (fun i ↦ (e i).val) U hUdisj hUcard
      hUsub (fun i ↦ (hPcard _ (sdiff_subset (e i).property)).2) hmiss hkm_ub badIn hbadIn_mem
      hbadIn_card R (fun _ _ ↦ Iff.rfl) hD
  exact ⟨k, m, U, R, hkt₀, hk0, hkT, hm4, hUdisj, hUcard, hmiss,
    (fun _ h ↦ h.1 rfl), hR_pairs, hR_exp, hR_deg⟩

end ReducedDigraph

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: the complete digraph `(⊤ : Digraph (Fin 2))` is
directed `(1 / 4)`-uniform on `(univ, univ)` (every nonempty subpair has density `1`). -/
theorem isDirUniform_top_fin2 :
    (⊤ : Digraph (Fin 2)).IsDirUniform (1 / 4) univ univ := by
  intro A' _ B' _ ha hb
  have hA'pos : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (by norm_num) ha
  have hB'pos : (0 : ℝ) < (#B' : ℝ) := lt_of_lt_of_le (by norm_num) hb
  have hdens : ∀ X Y : Finset (Fin 2), 0 < (#X : ℝ) → 0 < (#Y : ℝ) →
      (⊤ : Digraph (Fin 2)).dirPairDensity X Y = 1 := fun X Y hX hY ↦ by
    rw [dirPairDensity_def, arcCountBetween_eq_card_filter]
    have hf : (X ×ˢ Y).filter (fun p : Fin 2 × Fin 2 ↦ (⊤ : Digraph (Fin 2)).Adj p.1 p.2) =
        X ×ˢ Y := by ext ⟨u, v⟩; simp
    rw [hf, card_product, Nat.cast_mul, div_self (mul_pos hX hY).ne']
  rw [hdens A' B' hA'pos hB'pos, hdens univ univ (by norm_num) (by norm_num), sub_self, abs_zero]
  norm_num

/-- Negative non-tautology witness on `Fin 2`: the digraph with arcs from `0` to `univ` and no
arcs from `1` is not directed `(1 / 4)`-uniform on `(univ, univ)`. -/
theorem not_isDirUniform_half_fin2 :
    ¬ ({ Adj := fun u _ ↦ u = 0 } : Digraph (Fin 2)).IsDirUniform (1 / 4) univ univ := by
  intro hU
  let D : Digraph (Fin 2) := { Adj := fun u _ ↦ u = 0 }
  have h01 : D.dirPairDensity {0} univ = 1 := by
    rw [dirPairDensity_def, arcCountBetween_eq_card_filter]
    have hf : (({0} : Finset (Fin 2)) ×ˢ univ).filter (fun p ↦ D.Adj p.1 p.2) = {0} ×ˢ univ := by
      ext ⟨u, v⟩; simp [D, eq_comm]
    rw [hf, card_product]; norm_num
  have hall : D.dirPairDensity univ univ = 1 / 2 := by
    rw [dirPairDensity_def, arcCountBetween_eq_card_filter]
    have hf : ((univ : Finset (Fin 2)) ×ˢ univ).filter (fun p ↦ D.Adj p.1 p.2) = {0} ×ˢ univ := by
      ext ⟨u, v⟩; simp [D, eq_comm]
    rw [hf, card_product]; norm_num
  have hlt := hU (subset_univ {0}) Subset.rfl (by norm_num) (by norm_num)
  change |D.dirPairDensity {0} univ - D.dirPairDensity univ univ| < 1 / 4 at hlt
  rw [h01, hall] at hlt
  norm_num at hlt

end Witnesses

end Digraph
