module
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import PaperLib.Combinatorics.Regularity.EnergyIncrement
import Mathlib.Combinatorics.SimpleGraph.Regularity.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Partition.Energy
public section
open Finset Finpartition Fintype SzemerediRegularity
namespace Digraph
section TwoGraphRegularity
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma l1 {P : Finpartition (univ : Finset V)}
  (hP : P.IsEquipartition) {A : Finset V} (hA : A ∈ P.parts) :
  (Fintype.card V : ℝ) / (#P.parts : ℝ) - 1 ≤ (#A : ℝ) ∧
   (#A : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) + 1 := by
 have h6 : Fintype.card V / #P.parts ≤ #A := by
  simpa [card_univ] using hP.average_le_card_part hA
 have h4 : #A ≤ Fintype.card V / #P.parts + 1 := by
  simpa [card_univ] using hP.card_part_le_average_add_one hA
 have h7 : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr h6
 have h5 : (#A : ℝ) ≤ ((Fintype.card V / #P.parts : ℕ) : ℝ) + 1 := by exact_mod_cast h4
 by_cases h1 : #P.parts = 0
 ·rw [card_eq_zero.mp h1] at hA; simp at hA
 ·have h2 : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
  have ha : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) := by
   rw [le_div_iff₀ h2]
   exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
  have h8 : (Fintype.card V : ℝ) / (#P.parts : ℝ) - 1 < ((Fintype.card V / #P.parts : ℕ) : ℝ) := by
   have h3 := Nat.div_add_mod (Fintype.card V) #P.parts
   have h9 : Fintype.card V % #P.parts < #P.parts := Nat.mod_lt _ (Nat.pos_of_ne_zero h1)
   have hb : (#P.parts : ℝ) * ((Fintype.card V / #P.parts : ℕ) : ℝ) +
     ((Fintype.card V % #P.parts : ℕ) : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h3
   have hc : ((Fintype.card V % #P.parts : ℕ) : ℝ) < (#P.parts : ℝ) := Nat.cast_lt.mpr h9
   rw [sub_lt_iff_lt_add, div_lt_iff₀ h2]
   nlinarith
  exact ⟨h8.le.trans h7, h5.trans (by linarith)⟩

private lemma l2 (G : SimpleGraph V) [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) (hd : 0 < #P.parts)
  (hg : #P.parts ≤ Fintype.card V) :
  |G.offDiagWeightedEnergy P - (P.energy G : ℝ)| ≤ 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) := by
 set k : ℝ := (#P.parts : ℝ)
 set n : ℝ := (Fintype.card V : ℝ)
 have h3 : 0 < k := Nat.cast_pos.mpr hd
 have h2 : k ≤ n := Nat.cast_le.mpr hg
 have hl : 0 < n := h3.trans_le h2
 rw [G.offDiagWeightedEnergy_def P, Finpartition.coe_energy, sum_div, ← sum_sub_distrib]
 have hc : ∀ uv ∈ P.parts.offDiag,
   |(#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
    (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2| ≤ 3 / (k * n) := by
  intro uv huv
  obtain ⟨hu, hv, -⟩ := mem_offDiag.mp huv
  obtain ⟨hn, hm⟩ := l1 hP hu
  obtain ⟨hp, ho⟩ := l1 hP hv
  have h5 : (0 : ℝ) ≤ (G.edgeDensity uv.1 uv.2 : ℝ) := mod_cast G.edgeDensity_nonneg _ _
  have h6 : (G.edgeDensity uv.1 uv.2 : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one _ _
  have h7 : (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ h5 h6
  have hb : (#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
    (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2 =
    (#uv.1 * #uv.2 / n ^ 2 - 1 / k ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := by ring
  rw [hb, abs_mul, abs_of_nonneg (sq_nonneg (G.edgeDensity uv.1 uv.2 : ℝ))]
  have hk : (1 : ℝ) ≤ n / k := (one_le_div h3).mpr h2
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
 calc |∑ uv ∈ P.parts.offDiag, ((#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
     (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2)|
   ≤ ∑ uv ∈ P.parts.offDiag,
     |(#uv.1 * #uv.2 / n ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 -
      (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 / k ^ 2| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ _uv ∈ P.parts.offDiag, (3 / (k * n)) := sum_le_sum hc
  _ = (#P.parts.offDiag : ℝ) * (3 / (k * n)) := by rw [sum_const, nsmul_eq_mul]
  _ ≤ k ^ 2 * (3 / (k * n)) := by
    have h4 : (#P.parts.offDiag : ℝ) ≤ k ^ 2 := by
     have h8 : #P.parts.offDiag ≤ #P.parts * #P.parts := by
      rw [offDiag_card]; exact Nat.sub_le _ _
     simpa [k, sq] using (Nat.cast_le (α := ℝ).mpr h8)
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  _ = 3 * k / n := by field_simp

private lemma l3 (G : SimpleGraph V) [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) (h3 : 0 < #P.parts)
  (h5 : #P.parts ≤ Fintype.card V) :
  (P.energy G : ℝ) - 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) ≤ G.weightedEnergy P ∧
   G.weightedEnergy P ≤
    (P.energy G : ℝ) + 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) + 2 / (#P.parts : ℝ) := by
 have hb := abs_le.mp (l2 G hP h3 h5)
 have hc := G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P
 have h8 := G.diagWeightedEnergy_nonneg P
 have h9 : G.diagWeightedEnergy P ≤ 2 / (#P.parts : ℝ) := by
  have hm : ∀ A ∈ P.parts, #A ≤ Fintype.card V / #P.parts + 1 := fun A hA ↦ by
   simpa [card_univ] using hP.card_part_le_average_add_one hA
  have h1 := G.diagWeightedEnergy_le_of_card_le P hm
  have h2 : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr h3
  have h6 : (#P.parts : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr h5
  have h7 : (0 : ℝ) < (Fintype.card V : ℝ) := h2.trans_le h6
  have h4 : ((Fintype.card V / #P.parts + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
    2 / (#P.parts : ℝ) := by
   have ha : ((Fintype.card V / #P.parts : ℕ) : ℝ) * (#P.parts : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
   rw [div_le_div_iff₀ h7 h2]
   push_cast
   nlinarith
  exact h1.trans h4
 exact ⟨by linarith, by linarith⟩

private lemma l4 (k : ℕ) : k ≤ 4 ^ k := by
 induction k with
 | zero => simp
 | succ n ih =>
   have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega)
   rw [pow_succ]
   omega

private lemma l5 {i j : ℕ} (h1 : i ≤ j) (k : ℕ) :
  stepBound^[i] k ≤ stepBound^[j] k := by
 induction h1 with
 | refl => exact le_rfl
 | step _ ih =>
   rw [Function.iterate_succ_apply']
   exact ih.trans (le_stepBound _)

private lemma l6 {G₁ G₂ : SimpleGraph V}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) {ε : ℝ}
  (h4 : 0 < ε) (hv : ε ≤ 1) (ho : 7 ≤ #P.parts)
  (hf : 100 ≤ (4 : ℝ) ^ #P.parts * ε ^ 5)
  (hm : 200 / ε ^ 5 ≤ (#P.parts : ℝ))
  (h3 : #P.parts * 16 ^ #P.parts ≤ Fintype.card V)
  (h5 : ¬ P.IsUniform G₁ ε) :
  let Q := increment hP G₁ ε
  Q ≤ P ∧ Q.IsEquipartition ∧ #Q.parts = stepBound #P.parts ∧
   G₁.weightedEnergy P + G₂.weightedEnergy P + ε ^ 5 / 6 ≤
    G₁.weightedEnergy Q + G₂.weightedEnergy Q := by
 intro Q
 have h7 : Q ≤ P := Finpartition.bind_le _ _
 have h8 : Q.IsEquipartition := increment_isEquipartition hP G₁ ε
 have h1 : #Q.parts = stepBound #P.parts := card_increment h3 h5
 have h2 : 0 < #P.parts := by omega
 have hi : 0 < #Q.parts := by rw [h1]; exact stepBound_pos h2
 have hr : Nonempty V := by
  obtain ⟨A, hA⟩ := nonempty_of_not_uniform h5
  obtain ⟨x, -⟩ := P.nonempty_of_mem_parts hA
  exact ⟨x⟩
 have hb : stepBound #P.parts ≤ Fintype.card V := by
  have he : 4 ^ #P.parts ≤ 16 ^ #P.parts := Nat.pow_le_pow_left (by omega) _
  exact (Nat.mul_le_mul_left #P.parts he).trans h3
 have h6 : #P.parts ≤ Fintype.card V := (le_stepBound #P.parts).trans hb
 have hg : #Q.parts ≤ Fintype.card V := h1 ▸ hb
 have hs : (P.energy G₁ : ℝ) + ε ^ 5 / 4 ≤ (Q.energy G₁ : ℝ) :=
  energy_increment hP ho hf h3 h5 h4.le hv
 have hl : G₂.weightedEnergy P ≤ G₂.weightedEnergy Q := G₂.weightedEnergy_mono_of_refines h7
 have hn := (l3 G₁ hP h2 h6).2
 have hp := (l3 G₁ h8 hi hg).1
 have h9 : (0 : ℝ) < (#P.parts : ℝ) := Nat.cast_pos.mpr h2
 have ha : (0 : ℝ) < (Fintype.card V : ℝ) := h9.trans_le (Nat.cast_le.mpr h6)
 have hj : 2 / (#P.parts : ℝ) ≤ ε ^ 5 / 100 := by
  have := (div_le_iff₀ (pow_pos h4 5)).mp hm
  rw [div_le_div_iff₀ h9 (by positivity)]; linarith
 have hd : 3 * (#Q.parts : ℝ) / (Fintype.card V : ℝ) ≤ 3 * ε ^ 5 / 100 := by
  have hq : (#P.parts : ℝ) * (16 : ℝ) ^ #P.parts ≤ (Fintype.card V : ℝ) := by
   exact_mod_cast h3
  have hh : (#Q.parts : ℝ) = (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts := by
   rw [h1, coe_stepBound]
  have hc : (16 : ℝ) ^ #P.parts = (4 : ℝ) ^ #P.parts * (4 : ℝ) ^ #P.parts := by
   rw [← mul_pow]; norm_num
  rw [hh, div_le_div_iff₀ ha (by positivity)]
  have hu : (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts * 100 ≤
    (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts * ((4 : ℝ) ^ #P.parts * ε ^ 5) :=
   mul_le_mul_of_nonneg_left hf (by positivity)
  have ht : (#P.parts : ℝ) * (4 : ℝ) ^ #P.parts * ((4 : ℝ) ^ #P.parts * ε ^ 5) =
    ((#P.parts : ℝ) * (16 : ℝ) ^ #P.parts) * ε ^ 5 := by rw [hc]; ring
  nlinarith [pow_pos h4 5]
 have hk : 3 * (#P.parts : ℝ) / (Fintype.card V : ℝ) ≤ 3 * ε ^ 5 / 100 :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
   (by exact_mod_cast (h1 ▸ le_stepBound #P.parts)) (by norm_num)) ha.le).trans hd
 exact ⟨h7, h8, h1, by linarith [pow_pos h4 5]⟩

private lemma l7 (G₁ G₂ : SimpleGraph V)
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  {P₀ : Finpartition (univ : Finset V)} (hg : P₀.IsEquipartition) {ε : ℝ}
  (h3 : 0 < ε) (hf : ε ≤ 1) (hh : 7 ≤ #P₀.parts)
  (ha : 200 / ε ^ 5 ≤ (#P₀.parts : ℝ))
  (hV : stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts *
   16 ^ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts ≤ Fintype.card V) :
  ∃ P : Finpartition (univ : Finset V),
   P ≤ P₀ ∧ P.IsEquipartition ∧ P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε ∧
    #P.parts ≤ stepBound^[⌊12 / ε ^ 5⌋₊ + 1] #P₀.parts := by
 have hb : 100 ≤ (4 : ℝ) ^ #P₀.parts * ε ^ 5 := by
  have h1 : (200 : ℝ) ≤ (#P₀.parts : ℝ) * ε ^ 5 := (div_le_iff₀ (pow_pos h3 5)).mp ha
  have h2 : (#P₀.parts : ℝ) ≤ (4 : ℝ) ^ #P₀.parts := by exact_mod_cast l4 #P₀.parts
  nlinarith [pow_pos h3 5]
 suffices he : ∀ i : ℕ, ∃ P : Finpartition (univ : Finset V),
   P ≤ P₀ ∧ P.IsEquipartition ∧ #P.parts ≤ stepBound^[i] #P₀.parts ∧
    ((P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε) ∨
     ε ^ 5 / 6 * (i : ℝ) ≤ G₁.weightedEnergy P + G₂.weightedEnergy P) by
  obtain ⟨P, hPP₀, hPeq, hPcard, hPor⟩ := he (⌊12 / ε ^ 5⌋₊ + 1)
  rcases hPor with ⟨hU₁, hU₂⟩ | hE
  ·exact ⟨P, hPP₀, hPeq, hU₁, hU₂, hPcard⟩
  ·exfalso
   have hle2 : G₁.weightedEnergy P + G₂.weightedEnergy P ≤ 2 := by
    linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]
   have hj : (2 : ℝ) < ε ^ 5 / 6 * ((⌊12 / ε ^ 5⌋₊ + 1 : ℕ) : ℝ) := by
    have hi : 12 / ε ^ 5 < (⌊12 / ε ^ 5⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk : ε ^ 5 / 6 * (12 / ε ^ 5) = 2 := by
     have hl : ε ^ 5 ≠ 0 := (pow_pos h3 5).ne'
     field_simp; ring
    push_cast
    nlinarith [pow_pos h3 5]
   linarith
 intro i
 induction i with
 | zero =>
   refine ⟨P₀, le_rfl, hg, le_rfl, Or.inr ?_⟩
   simp only [Nat.cast_zero, mul_zero]
   exact add_nonneg (G₁.weightedEnergy_nonneg P₀) (G₂.weightedEnergy_nonneg P₀)
 | succ i ih =>
   obtain ⟨P, hPP₀, hPeq, hPcard, hPor⟩ := ih
   by_cases hU : P.IsUniform G₁ ε ∧ P.IsUniform G₂ ε
   ·refine ⟨P, hPP₀, hPeq, ?_, Or.inl hU⟩
    rw [Function.iterate_succ_apply']
    exact hPcard.trans (le_stepBound _)
   ·have hE : ε ^ 5 / 6 * (i : ℝ) ≤ G₁.weightedEnergy P + G₂.weightedEnergy P :=
     hPor.resolve_left hU
    have h4 : #P₀.parts ≤ #P.parts := Finpartition.card_mono hPP₀
    have h8 : 7 ≤ #P.parts := hh.trans h4
    have h5 : 200 / ε ^ 5 ≤ (#P.parts : ℝ) := ha.trans (Nat.cast_le.mpr h4)
    have h7 : 100 ≤ (4 : ℝ) ^ #P.parts * ε ^ 5 := hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) h4) (by positivity))
    have hd : i ≤ ⌊12 / ε ^ 5⌋₊ := by
     have hle2 : G₁.weightedEnergy P + G₂.weightedEnergy P ≤ 2 := by
      linarith [G₁.weightedEnergy_le_one P, G₂.weightedEnergy_le_one P]
     have hc : (i : ℝ) ≤ 12 / ε ^ 5 := by
      rw [le_div_iff₀ (pow_pos h3 5)]
      linarith
     exact Nat.le_floor hc
    have h9 : #P.parts ≤ stepBound^[⌊12 / ε ^ 5⌋₊] #P₀.parts :=
     hPcard.trans (l5 hd #P₀.parts)
    have h6 : #P.parts * 16 ^ #P.parts ≤ Fintype.card V :=
     (Nat.mul_le_mul h9 (Nat.pow_le_pow_right (by omega) h9)).trans hV
    by_cases hU₁ : P.IsUniform G₁ ε
    ·have hU₂ : ¬ P.IsUniform G₂ ε := fun h₂ ↦ hU ⟨hU₁, h₂⟩
     obtain ⟨hQP, hQeq, hQcard, hQE⟩ :=
      l6 (G₁ := G₂) (G₂ := G₁) hPeq h3 hf h8 h7 h5 h6 hU₂
     refine ⟨increment hPeq G₂ ε, hQP.trans hPP₀, hQeq, ?_, Or.inr ?_⟩
     ·rw [hQcard, Function.iterate_succ_apply']
      exact stepBound_mono hPcard
     ·rw [Nat.cast_succ, mul_add, mul_one]; linarith
    ·obtain ⟨hQP, hQeq, hQcard, hQE⟩ :=
      l6 (G₁ := G₁) (G₂ := G₂) hPeq h3 hf h8 h7 h5 h6 hU₁
     refine ⟨increment hPeq G₁ ε, hQP.trans hPP₀, hQeq, ?_, Or.inr ?_⟩
     ·rw [hQcard, Function.iterate_succ_apply']
      exact stepBound_mono hPcard
     ·rw [Nat.cast_succ, mul_add, mul_one]; linarith
end TwoGraphRegularity
section DirectedRegularityLemma
section DirDensityAPI
variable {V : Type*}
/-- Directed arc count from `A` to `B`. -/
def dirArcCount (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) : ℕ :=
 #((A ×ˢ B).filter fun p ↦ D.Adj p.1 p.2)

/-- Directed arc density from `A` to `B`. -/
noncomputable def dirDensity (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) : ℝ :=
 (dirArcCount D A B : ℝ) / ((#A : ℝ) * (#B : ℝ))

/-- `ε`-regularity of directed arcs from `A` to `B`. -/
def DirUniform (D : Digraph V) [DecidableRel D.Adj] (ε : ℝ) (A B : Finset V) : Prop :=
 ∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B → (#A : ℝ) * ε ≤ (#A' : ℝ) →
  (#B : ℝ) * ε ≤ (#B' : ℝ) → |dirDensity D A' B' - dirDensity D A B| < ε

@[simp] theorem dirArcCount_empty_left (D : Digraph V) [DecidableRel D.Adj] (B : Finset V) :
  dirArcCount D ∅ B = 0 := by simp [dirArcCount]

@[simp] theorem dirDensity_empty_left (D : Digraph V) [DecidableRel D.Adj] (B : Finset V) :
  dirDensity D ∅ B = 0 := by simp [dirDensity]

theorem dirArcCount_eq_sum_out (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) :
  dirArcCount D A B = ∑ u ∈ A, #(B.filter fun w ↦ D.Adj u w) := by
 simp only [dirArcCount, card_filter, sum_product]

theorem dirArcCount_eq_sum_in (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) :
  dirArcCount D A B = ∑ w ∈ B, #(A.filter fun u ↦ D.Adj u w) := by
 simp only [dirArcCount, card_filter, sum_product_right]

theorem dirArcCount_le_mul (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) :
  (dirArcCount D A B : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
 exact_mod_cast (card_filter_le _ _).trans_eq (card_product A B)

theorem dirArcCount_le_mul_of_dirDensity_lt (D : Digraph V) [DecidableRel D.Adj]
  {d : ℝ} (A B : Finset V) (hlt : dirDensity D A B < d) :
  (dirArcCount D A B : ℝ) ≤ d * (#A : ℝ) * (#B : ℝ) := by
 by_cases h0 : (#A : ℝ) * (#B : ℝ) = 0
 ·rcases mul_eq_zero.mp h0 with hA | hB
  ·simp [card_eq_zero.mp (Nat.cast_eq_zero.mp hA)]
  ·simp [card_eq_zero.mp (Nat.cast_eq_zero.mp hB), dirArcCount]
 ·have h1 : 0 < (#A : ℝ) * (#B : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  unfold dirDensity at hlt
  linarith [(div_lt_iff₀ h1).mp hlt]

private lemma l8 (D : Digraph V) [DecidableRel D.Adj]
  (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
  (h1 : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w ↔ D.Adj u w) :
  dirArcCount D A B = #(G.interedges A B) := by
 unfold dirArcCount; congr 1; ext ⟨u, w⟩
 simp only [mem_filter, mem_product, SimpleGraph.mem_interedges_iff]
 exact ⟨fun ⟨⟨hu, hw⟩, h⟩ ↦ ⟨hu, hw, (h1 u hu w hw).mpr h⟩,
  fun ⟨hu, hw, h⟩ ↦ ⟨⟨hu, hw⟩, (h1 u hu w hw).mp h⟩⟩

private lemma l9 (D : Digraph V) [DecidableRel D.Adj]
  (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
  (h1 : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w ↔ D.Adj u w) :
  dirDensity D A B = (G.edgeDensity A B : ℝ) := by
 unfold dirDensity; rw [l8 D G h1]
 simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]; push_cast; rfl

private lemma l10 (D : Digraph V) [DecidableRel D.Adj]
  (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
  (h1 : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w ↔ D.Adj u w) :
  DirUniform D ε A B ↔ G.IsUniform ε A B := by
 have h : ∀ {A' B'}, A' ⊆ A → B' ⊆ B → dirDensity D A' B' - dirDensity D A B =
    (G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ) := fun hA' hB' ↦ by
  rw [l9 D G h1,
   l9 D G fun u hu w hw ↦ h1 u (hA' hu) w (hB' hw)]
 exact ⟨fun hD A' hA' B' hB' ha hb ↦ h hA' hB' ▸ hD hA' hB' ha hb,
  fun hG A' hA' B' hB' ha hb ↦ (h hA' hB').symm ▸ hG hA' hB' ha hb⟩
end DirDensityAPI
private def l11 (n t₀ i : ℕ) : ℕ :=
 let q := n / t₀
 let r := n % t₀
 if i ≤ r then i * (q + 1) else r * (q + 1) + (i - r) * q

private lemma l12 (n t₀ : ℕ) : l11 n t₀ 0 = 0 := by
 simp [l11]

private lemma l13 (n t₀ : ℕ) (ht : 0 < t₀) :
  l11 n t₀ t₀ = n := by
 unfold l11
 have hr : n % t₀ < t₀ := Nat.mod_lt n ht
 have h1 : ¬ t₀ ≤ n % t₀ := Nat.not_le.mpr hr
 simp only [h1, ↓reduceIte]
 have h2 := Nat.div_add_mod n t₀
 have : n % t₀ * (n / t₀ + 1) + (t₀ - n % t₀) * (n / t₀) = t₀ * (n / t₀) + n % t₀ := by
  zify [hr.le]; ring
 omega

private lemma l14 (n t₀ i : ℕ) :
  l11 n t₀ (i + 1) =
   l11 n t₀ i + (if i < n % t₀ then n / t₀ + 1 else n / t₀) := by
 dsimp only [l11]
 by_cases h3 : i < n % t₀
 ·have h1 : i + 1 ≤ n % t₀ := h3
  have h2 : i ≤ n % t₀ := h3.le
  simp only [h3, h1, h2, ↓reduceIte]
  ring
 ·have h1 : ¬ i + 1 ≤ n % t₀ := by omega
  by_cases h4 : i = n % t₀
  ·subst h4
   simp only [lt_irrefl, le_refl, h1, ↓reduceIte, Nat.add_sub_cancel_left, one_mul]
  ·have h2 : ¬ i ≤ n % t₀ := by omega
   have h5 : n % t₀ ≤ i := by omega
   simp only [h3, h1, h2, ↓reduceIte]
   zify [h5, (show n % t₀ ≤ i + 1 by omega)]
   ring

private lemma l15 (n t₀ : ℕ) : Monotone (l11 n t₀) := by
 intro a b hab
 induction hab with
 | refl => exact le_rfl
 | step _ ih =>
   rw [l14]
   omega
section DirectedRegularityMain
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma l16 (e : V ≃ Fin (Fintype.card V))
  {t₀ : ℕ} (h5 : 0 < t₀) (hx : t₀ ≤ Fintype.card V) :
  ∃ P₀ : Finpartition (univ : Finset V), P₀.IsEquipartition ∧ #P₀.parts = t₀ ∧
   ∀ A ∈ P₀.parts, ∀ B ∈ P₀.parts, A ≠ B →
    (∀ u ∈ A, ∀ w ∈ B, e u < e w) ∨ (∀ u ∈ A, ∀ w ∈ B, e w < e u) := by
 let n := Fintype.card V
 let v1 : Fin t₀ → Finset V := fun i ↦ univ.filter fun v ↦
   l11 n t₀ i.val ≤ (e v).val ∧ (e v).val < l11 n t₀ (i.val + 1)
 have h8 : ∀ i : Fin t₀, #(v1 i) = if i.val < n % t₀ then n / t₀ + 1 else n / t₀ := by
  intro i
  have hl : l11 n t₀ (i.val + 1) ≤ n :=
   (l15 n t₀ i.isLt).trans_eq (l13 n t₀ h5)
  have hf : #(v1 i) = #(Ico (l11 n t₀ i.val) (l11 n t₀ (i.val + 1))) :=
   card_bij (fun v _ ↦ (e v).val)
    (fun v hv ↦ mem_Ico.mpr (mem_filter.mp hv).2)
    (fun u _ w _ heq ↦ e.injective (Fin.ext heq))
    (fun k hk ↦ ⟨e.symm ⟨k, lt_of_lt_of_le (mem_Ico.mp hk).2 hl⟩,
     mem_filter.mpr ⟨mem_univ _, by simpa using mem_Ico.mp hk⟩, by simp⟩)
  rw [hf, Nat.card_Ico, l14]
  omega
 have ht : 0 < n / t₀ := Nat.div_pos hx h5
 have ha : ∀ i : Fin t₀, v1 i ≠ ∅ := by
  intro i
  rw [Finset.ne_empty_iff_nonempty, ← Finset.card_pos, h8]
  split_ifs <;> omega
 have h9 : ∀ i j : Fin t₀, i ≠ j → Disjoint (v1 i) (v1 j) := by
  intro i j hij
  rw [disjoint_left]
  intro v hvi hvj
  rcases (mem_filter.mp hvi).2 with ⟨h1, h2⟩
  rcases (mem_filter.mp hvj).2 with ⟨h3, h4⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  ·have hb : l11 n t₀ (i.val + 1) ≤ l11 n t₀ j.val :=
    l15 n t₀ (Nat.succ_le_of_lt hlt)
   omega
  ·have hb : l11 n t₀ (j.val + 1) ≤ l11 n t₀ i.val :=
    l15 n t₀ (Nat.succ_le_of_lt hgt)
   omega
 have hg : Function.Injective v1 := by
  intro i j hij
  by_contra hp
  have hq := ha i
  have hc := h9 i j hp
  rw [hij, disjoint_self] at hc
  exact hq (hij.trans hc)
 have hh : ∀ v : V, ∃ i : Fin t₀, v ∈ v1 i := by
  intro v
  have hlt : (e v).val < l11 n t₀ t₀ := by
   rw [l13 n t₀ h5]; exact (e v).isLt
  have hj : ∃ k : ℕ, k < t₀ ∧ l11 n t₀ k ≤ (e v).val ∧
    (e v).val < l11 n t₀ (k + 1) := by
   let S := (range t₀).filter fun k ↦ l11 n t₀ k ≤ (e v).val
   have h7 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr h5, by rw [l12]; omega⟩
   let k := S.max' ⟨0, h7⟩
   have hd : k ∈ S := max'_mem S ⟨0, h7⟩
   have hn : k < t₀ := mem_range.mp (mem_filter.mp hd).1
   have hm : l11 n t₀ k ≤ (e v).val := (mem_filter.mp hd).2
   refine ⟨k, hn, hm, ?_⟩
   by_cases ho : k + 1 = t₀
   ·rwa [ho]
   ·by_contra hs
    have hmem : k + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    have hr := le_max' S (k + 1) hmem
    omega
  obtain ⟨k, hk, h1, h2⟩ := hj
  exact ⟨⟨k, hk⟩, mem_filter.mpr ⟨mem_univ v, h1, h2⟩⟩
 let P₀ : Finpartition (univ : Finset V) :=
  {parts := univ.image v1
   supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact h9 i j (fun h ↦ hAB (congrArg v1 h))
   sup_parts := by
    ext v
    simp only [sup_eq_biUnion, mem_biUnion, mem_image, mem_univ, true_and, iff_true]
    obtain ⟨i, hi⟩ := hh v
    exact ⟨v1 i, ⟨i, rfl⟩, hi⟩
   bot_notMem := by
    intro hmem
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    exact ha i hi }
 have h6 : #P₀.parts = t₀ := by
  change #(univ.image v1) = t₀
  rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
 have he : P₀.IsEquipartition := by
  rw [Finpartition.isEquipartition_iff_card_parts_eq_average]
  intro A hA
  obtain ⟨i, _, rfl⟩ := mem_image.mp hA
  rw [h8 i, card_univ, h6]
  split_ifs
  ·exact Or.inr rfl
  ·exact Or.inl rfl
 refine ⟨P₀, he, h6, fun A hA B hB hAB ↦ ?_⟩
 obtain ⟨i, _, rfl⟩ := mem_image.mp hA
 obtain ⟨j, _, rfl⟩ := mem_image.mp hB
 have hij : i ≠ j := fun h ↦ hAB (congrArg v1 h)
 rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
 ·left
  intro u hu w hw
  have hb : l11 n t₀ (i.val + 1) ≤ l11 n t₀ j.val :=
   l15 n t₀ (Nat.succ_le_of_lt hlt)
  have h1 := (mem_filter.mp hu).2.2
  have h2 := (mem_filter.mp hw).2.1
  exact Fin.lt_def.mpr (by omega)
 ·right
  intro u hu w hw
  have hb : l11 n t₀ (j.val + 1) ≤ l11 n t₀ i.val :=
   l15 n t₀ (Nat.succ_le_of_lt hgt)
  have h1 := (mem_filter.mp hu).2.1
  have h2 := (mem_filter.mp hw).2.2
  exact Fin.lt_def.mpr (by omega)

private def l17 (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) : SimpleGraph V where
 Adj u v := (e u < e v ∧ D.Adj u v) ∨ (e v < e u ∧ D.Adj v u)
 symm := ⟨fun _ _ h ↦ h.symm⟩
 loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

private def l18 (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) : SimpleGraph V where
 Adj u v := (e u < e v ∧ D.Adj v u) ∨ (e v < e u ∧ D.Adj u v)
 symm := ⟨fun _ _ h ↦ h.symm⟩
 loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

private lemma l19 {P P₀ : Finpartition (univ : Finset V)}
  (ha : P ≤ P₀) (hP : P.IsEquipartition) (hb : P₀.IsEquipartition)
  (hd : 0 < #P₀.parts) (h2 : 0 < #P.parts)
  (he : 2 * #P.parts ≤ Fintype.card V) (I : Finset V) (hI : I ∈ P₀.parts) :
  (#(P.parts.filter fun W ↦ W ⊆ I) : ℝ) ≤ 4 * (#P.parts : ℝ) / (#P₀.parts : ℝ) := by
 set S := P.parts.filter fun W ↦ W ⊆ I
 have h9 : ∑ W ∈ S, #W ≤ #I := by
  have h4 : (S : Set (Finset V)).PairwiseDisjoint id := fun A hA B hB hne ↦
   P.disjoint (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
  have h3 : #(S.biUnion id) = ∑ W ∈ S, #W := card_biUnion h4
  exact h3 ▸ card_le_card (biUnion_subset.mpr fun W hW ↦ (mem_filter.mp hW).2)
 have h5 : #S * (Fintype.card V / #P.parts) ≤ Fintype.card V / #P₀.parts + 1 := by
  have h1 : #S * (Fintype.card V / #P.parts) ≤ ∑ W ∈ S, #W := by
   rw [← smul_eq_mul, ← sum_const]
   exact sum_le_sum fun W hW ↦ by
    simpa [card_univ] using hP.average_le_card_part (mem_filter.mp hW).1
  exact h1.trans (h9.trans (by simpa [card_univ] using hb.card_part_le_average_add_one hI))
 have hc : #P₀.parts ≤ #P.parts := Finpartition.card_mono ha
 have h7 : Fintype.card V ≤ 2 * #P.parts * (Fintype.card V / #P.parts) := by
  have := Nat.div_add_mod (Fintype.card V) #P.parts
  have := Nat.mod_lt (Fintype.card V) h2
  have : 1 ≤ Fintype.card V / #P.parts := Nat.div_pos (by omega) h2
  nlinarith
 have h8 : #P₀.parts * (Fintype.card V / #P₀.parts + 1) ≤ 2 * Fintype.card V := by
  have := Nat.div_mul_le_self (Fintype.card V) #P₀.parts
  nlinarith
 have h6 : #S * #P₀.parts ≤ 4 * #P.parts := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < Fintype.card V by omega)
  calc #S * #P₀.parts * Fintype.card V
    ≤ #S * #P₀.parts * (2 * #P.parts * (Fintype.card V / #P.parts)) := Nat.mul_le_mul_left _ h7
   _ = 2 * #P.parts * #P₀.parts * (#S * (Fintype.card V / #P.parts)) := by ring
   _ ≤ 2 * #P.parts * #P₀.parts * (Fintype.card V / #P₀.parts + 1) := Nat.mul_le_mul_left _ h5
   _ = 2 * #P.parts * (#P₀.parts * (Fintype.card V / #P₀.parts + 1)) := by ring
   _ ≤ 2 * #P.parts * (2 * Fintype.card V) := Nat.mul_le_mul_left _ h8
   _ = 4 * #P.parts * Fintype.card V := by ring
 rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
 exact_mod_cast h6

theorem directed_szemeredi_regularity (D : Digraph V) [DecidableRel D.Adj]
  {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t₀ : ℕ} (ht₇ : 7 ≤ t₀)
  (ht_eps : 4 / (ε / 4) ≤ (t₀ : ℝ)) (ht200 : 200 / (ε / 4) ^ 5 ≤ (t₀ : ℝ))
  (hV : stepBound^[⌊12 / (ε / 4) ^ 5⌋₊] t₀ *
   16 ^ stepBound^[⌊12 / (ε / 4) ^ 5⌋₊] t₀ ≤ Fintype.card V) :
  ∃ P : Finpartition (univ : Finset V), P.IsEquipartition ∧ t₀ ≤ #P.parts ∧
   #P.parts ≤ stepBound^[⌊12 / (ε / 4) ^ 5⌋₊ + 1] t₀ ∧
   ∃ bad : Finset (Finset V × Finset V), bad ⊆ P.parts ×ˢ P.parts ∧
    (∀ U ∈ P.parts, ∀ W ∈ P.parts, (U = W ∨ ¬ DirUniform D ε U W) → (U, W) ∈ bad) ∧
    (#bad : ℝ) ≤ ε * (#P.parts : ℝ) ^ 2 := by
 classical
 set ε₀ : ℝ := ε / 4 with hε₀_def
 have hk : 0 < ε₀ := by positivity
 have hL : ε₀ ≤ 1 := by linarith
 have h7 : 0 < t₀ := by omega
 have hH : t₀ ≤ Fintype.card V := by
  have h1 : t₀ ≤ stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ := l5 (Nat.zero_le _) t₀
  exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity) |>.trans hV)
 let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
 obtain ⟨P₀, he, h3, hy⟩ := l16 e h7 hH
 let G₁ := l17 D e
 let G₂ := l18 D e
 obtain ⟨P, h5, hd, hs, ht, hv⟩ := l7 G₁ G₂ he hk hL (h3 ▸ ht₇)
   (h3 ▸ ht200) (h3 ▸ hV)
 have hb : t₀ ≤ #P.parts := h3 ▸ Finpartition.card_mono h5
 have hx : 0 < #P.parts := lt_of_lt_of_le h7 hb
 have hc : #P.parts ≤ stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀ := h3 ▸ hv
 let v1 : Finset (Finset V × Finset V) :=
  (P.parts ×ˢ P.parts).filter fun p ↦ ∃ I ∈ P₀.parts, p.1 ⊆ I ∧ p.2 ⊆ I
 let v2 : Finset (Finset V × Finset V) :=
  (P.parts ×ˢ P.parts).filter fun p ↦ p.1 = p.2 ∨ ¬ DirUniform D ε p.1 p.2
 refine ⟨P, hd, hb, hc, v2, filter_subset _ _, fun U hU W hW hcond ↦
  mem_filter.mpr ⟨mem_product.mpr ⟨hU, hW⟩, hcond⟩, ?_⟩
 have hz : v2 ⊆ v1 ∪ P.nonUniforms G₁ ε₀ ∪ P.nonUniforms G₂ ε₀ := by
  rintro ⟨U, W⟩ hp
  rcases mem_filter.mp hp with ⟨hpProd, hcond⟩
  rcases mem_product.mp hpProd with ⟨hU, hW⟩
  by_cases h9 : ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I
  ·exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpProd, h9⟩))
  ·have h8 : U ≠ W := by
    rintro rfl
    obtain ⟨I, hI, hi⟩ := h5 hU
    exact h9 ⟨I, hI, hi, hi⟩
   have hh : ¬ DirUniform D ε U W := hcond.resolve_left h8
   obtain ⟨I, hI, hUI⟩ := h5 hU
   obtain ⟨J, hJ, h6⟩ := h5 hW
   have hq : I ≠ J := fun h ↦ h9 ⟨I, hI, hUI, h ▸ h6⟩
   rcases hy I hI J hJ hq with hlt | hgt
   ·have hiff : ∀ u ∈ U, ∀ w ∈ W, G₁.Adj u w ↔ D.Adj u w := by
     intro u hu w hw
     have hg := hlt u (hUI hu) w (h6 hw)
     simp only [G₁, l17]
     exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ (lt_asymm hg h2.1).elim),
      fun hadj ↦ Or.inl ⟨hg, hadj⟩⟩
    have hE : ¬ G₁.IsUniform ε₀ U W := by
     intro hunif
     have hunif' : G₁.IsUniform ε U W := hunif.mono (by linarith)
     exact hh ((l10 D G₁ hiff).mpr hunif')
    exact mem_union_left _ (mem_union_right _
     ((P.mk_mem_nonUniforms G₁).mpr ⟨hU, hW, h8, hE⟩))
   ·have hiff : ∀ u ∈ U, ∀ w ∈ W, G₂.Adj u w ↔ D.Adj u w := by
     intro u hu w hw
     have hf := hgt u (hUI hu) w (h6 hw)
     simp only [G₂, l18]
     exact ⟨fun h ↦ h.elim (fun h1 ↦ (lt_asymm hf h1.1).elim) (fun h2 ↦ h2.2),
      fun hadj ↦ Or.inr ⟨hf, hadj⟩⟩
    have hF : ¬ G₂.IsUniform ε₀ U W := by
     intro hunif
     have hunif' : G₂.IsUniform ε U W := hunif.mono (by linarith)
     exact hh ((l10 D G₂ hiff).mpr hunif')
    exact mem_union_right _ ((P.mk_mem_nonUniforms G₂).mpr ⟨hU, hW, h8, hF⟩)
 have hm : 2 * #P.parts ≤ Fintype.card V := by
  have hG : stepBound^[⌊12 / ε₀ ^ 5⌋₊ + 1] t₀ ≤
    stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ * 4 ^ stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ := by
   rw [Function.iterate_succ_apply', stepBound]
  have hA : 2 * (stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ * 4 ^ stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀) ≤
    stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ * 16 ^ stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀ := by
   set M := stepBound^[⌊12 / ε₀ ^ 5⌋₊] t₀
   have hr : 1 ≤ M := lt_of_lt_of_le h7 (l5 (Nat.zero_le _) t₀)
   have h4 : 2 * 4 ^ M ≤ 16 ^ M := by
    have hl : 16 ^ M = 4 ^ M * 4 ^ M := by rw [← mul_pow]; norm_num
    rw [hl]
    have hn : 2 ≤ 4 ^ M := by
     calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ M := Nat.pow_le_pow_right (by omega) hr
    exact Nat.mul_le_mul_right _ hn
   calc 2 * (M * 4 ^ M) = M * (2 * 4 ^ M) := by ring
    _ ≤ M * 16 ^ M := Nat.mul_le_mul_left M h4
  exact (Nat.mul_le_mul_left 2 (hc.trans hG)).trans (hA.trans hV)
 have hP : (#v1 : ℝ) ≤ ε₀ * (#P.parts : ℝ) ^ 2 := by
  have hC : #v1 = ∑ U ∈ P.parts, #(P.parts.filter fun W ↦ ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I) := by
   simp only [v1, card_filter, sum_product]
  have hK : ∀ U ∈ P.parts, (#(P.parts.filter fun W ↦ ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I) : ℝ) ≤
     4 * (#P.parts : ℝ) / (#P₀.parts : ℝ) := by
   intro U hU
   obtain ⟨I, hI, hUI⟩ := h5 hU
   have hB : (P.parts.filter fun W ↦ ∃ J ∈ P₀.parts, U ⊆ J ∧ W ⊆ J) ⊆
     P.parts.filter fun W ↦ W ⊆ I := by
    intro W hW
    rcases mem_filter.mp hW with ⟨hWp, J, hJ, hUJ, h6⟩
    obtain ⟨x, hj⟩ := P.nonempty_of_mem_parts hU
    exact mem_filter.mpr ⟨hWp, P₀.disjoint.elim_finset hI hJ x (hUI hj) (hUJ hj) ▸ h6⟩
   exact (Nat.cast_le.mpr (card_le_card hB)).trans
    (l19 h5 hd he (h3 ▸ h7) hx hm I hI)
  have ho : 4 / (t₀ : ℝ) ≤ ε₀ := by
   rw [div_le_iff₀ (Nat.cast_pos.mpr h7)]
   linarith [(div_le_iff₀ hk).mp ht_eps]
  calc (#v1 : ℝ) = ∑ U ∈ P.parts,
     (#(P.parts.filter fun W ↦ ∃ I ∈ P₀.parts, U ⊆ I ∧ W ⊆ I) : ℝ) := by
        rw [hC, Nat.cast_sum]
   _ ≤ ∑ _U ∈ P.parts, (4 * (#P.parts : ℝ) / (#P₀.parts : ℝ)) := sum_le_sum hK
   _ = (4 / (t₀ : ℝ)) * (#P.parts : ℝ) ^ 2 := by
     rw [sum_const, nsmul_eq_mul, h3]; ring
   _ ≤ ε₀ * (#P.parts : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ho (sq_nonneg _)
 have ha : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], P.IsUniform G ε₀ →
   (#(P.nonUniforms G ε₀) : ℝ) ≤ ε₀ * (#P.parts : ℝ) ^ 2 := by
  intro G _ hU
  have h1 : (#(P.nonUniforms G ε₀) : ℝ) ≤ ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) * ε₀ := hU
  have h2 : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (#P.parts : ℝ) ^ 2 := by
   simpa [sq] using (Nat.cast_le (α := ℝ).mpr (Nat.mul_le_mul_left #P.parts (Nat.sub_le _ _)))
  nlinarith
 have hM := ha G₁ hs
 have hN := ha G₂ ht
 have hO : (#v2 : ℝ) ≤ (#v1 : ℝ) + (#(P.nonUniforms G₁ ε₀) : ℝ) + (#(P.nonUniforms G₂ ε₀) : ℝ) := by
  have hD : #v2 ≤ #v1 + #(P.nonUniforms G₁ ε₀) + #(P.nonUniforms G₂ ε₀) := (card_le_card hz).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast hD
 nlinarith [sq_nonneg (#P.parts : ℝ)]
end DirectedRegularityMain
end DirectedRegularityLemma
section RegularCyclePathCover
private lemma l20 {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
  {ε d : ℝ} {A B Y : Finset V} (ha : 0 < ε) (hU : DirUniform D ε A B)
  (hd : d ≤ dirDensity D A B) (h5 : Y ⊆ B) (hY : (#B : ℝ) * ε ≤ (#Y : ℝ))
  (h4 : 0 < #A) (h6 : 0 < #Y) :
  (#(A.filter fun u ↦ (#(Y.filter fun w ↦ D.Adj u w) : ℝ) < (d - ε) * (#Y : ℝ)) : ℝ) <
   (#A : ℝ) * ε := by
 set v1 := A.filter fun u ↦ (#(Y.filter fun w ↦ D.Adj u w) : ℝ) < (d - ε) * (#Y : ℝ)
 by_contra h1
 push Not at h1
 have h3 := hU (filter_subset _ A) h5 h1 hY
 have h2 : 0 < #v1 := by
  have hpos : (0 : ℝ) < (#v1 : ℝ) := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr h4) ha) h1
  exact_mod_cast hpos
 have h8 : (dirArcCount D v1 Y : ℝ) < (#v1 : ℝ) * ((d - ε) * (#Y : ℝ)) := by
  rw [dirArcCount_eq_sum_out, Nat.cast_sum]
  calc ∑ u ∈ v1, (#(Y.filter fun w ↦ D.Adj u w) : ℝ)
    < ∑ _u ∈ v1, ((d - ε) * (#Y : ℝ)) :=
     sum_lt_sum_of_nonempty (Finset.card_pos.mp h2) fun u hu ↦ (mem_filter.mp hu).2
   _ = (#v1 : ℝ) * ((d - ε) * (#Y : ℝ)) := by rw [sum_const, nsmul_eq_mul]
 have h9 : dirDensity D v1 Y < d - ε := by
  unfold dirDensity
  have hpos : (0 : ℝ) < (#v1 : ℝ) * (#Y : ℝ) := mul_pos (Nat.cast_pos.mpr h2) (Nat.cast_pos.mpr h6)
  rw [div_lt_iff₀ hpos]
  linarith
 have h7 := abs_lt.mp h3
 linarith

theorem exists_regular_cycle_path {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
  {s m : ℕ} (hs : 2 ≤ s) {ε d : ℝ} (hε0 : 0 < ε) (h4εd : 4 * ε ≤ d) (hd1 : d ≤ 1)
  (h4εdm : 4 * ε / d ≤ 1 / 2) (hm_big : 10 / ε ≤ (m : ℝ))
  (W : Fin s → Finset V)
  (hWdisj : ∀ i j : Fin s, i ≠ j → Disjoint (W i) (W j))
  (hWcard : ∀ i : Fin s, m ≤ #(W i) ∧ #(W i) ≤ m + 1)
  (hWreg : ∀ i : Fin s, DirUniform D ε (W i) (W ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩) ∧
    d ≤ dirDensity D (W i) (W ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩)) :
  ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj ∧ (∀ v ∈ p, v ∈ univ.biUnion W) ∧
   ((#(univ.biUnion W) : ℝ) - (p.length : ℝ) ≤ (5 * ε / d) * (#(univ.biUnion W) : ℝ)) := by
 have h5 : 0 < d := by linarith
 let v2 : Fin s → Fin s := fun i ↦ ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩
 have hh : ∀ i : Fin s, v2 i ≠ i := by
  intro i heq
  have h8 := congrArg Fin.val heq
  dsimp [v2] at h8
  by_cases hlast : i.val + 1 = s
  ·rw [hlast, Nat.mod_self] at h8; omega
  ·rw [Nat.mod_eq_of_lt (by omega)] at h8; omega
 have hi : ∀ r : ℕ,
   v2 ⟨r % s, Nat.mod_lt _ (by omega)⟩ = ⟨(r + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
  intro r; apply Fin.ext; dsimp [v2]; rw [Nat.mod_add_mod]
 let v1 : ℕ := Nat.ceil ((4 * ε / d) * ((m : ℝ) + 1)) + 1
 have hm10 : (10 : ℝ) ≤ (m : ℝ) := by
  have : (10 : ℝ) ≤ 10 / ε := by rw [le_div_iff₀ hε0]; linarith
  linarith
 have h7 : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
 have hg : (v1 : ℝ) < (4 * ε / d) * ((m : ℝ) + 1) + 2 := by
  simp only [v1]; push_cast
  linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (4 * ε / d) * ((m : ℝ) + 1) by positivity)]
 have hV : v1 ≤ m := by
  have : (4 * ε / d) * ((m : ℝ) + 1) + 2 ≤ (m : ℝ) := by nlinarith
  exact_mod_cast hg.le.trans this
 let v4 : ℕ := m - v1
 have hn : ∀ (r : ℕ) (p : List V), r < s * v4 → (∀ j : Fin s, #(W j ∩ p.toFinset) ≤ r / s + 1) →
   ∀ j : Fin s, (4 * ε / d) * (#(W j) : ℝ) ≤ (#(W j \ p.toFinset) : ℝ) ∧
    0 < #(W j \ p.toFinset) := by
  intro r p hr hcnt j
  have h1m : r / s < v4 := Nat.div_lt_of_lt_mul hr
  have h1q : #(W j ∩ p.toFinset) ≤ v4 := (hcnt j).trans (by omega)
  have hsd : #(W j \ p.toFinset) + #(W j ∩ p.toFinset) = #(W j) :=
   card_sdiff_add_card_inter (W j) p.toFinset
  have hN : v1 ≤ #(W j \ p.toFinset) := by
   have := (hWcard j).1; omega
  have hO : (v1 : ℝ) ≤ (#(W j \ p.toFinset) : ℝ) := Nat.cast_le.mpr hN
  have hD : (#(W j) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hWcard j).2
  have hJ : (4 * ε / d) * ((m : ℝ) + 1) ≤ (v1 : ℝ) := by
   simp only [v1]; push_cast
   linarith [Nat.le_ceil ((4 * ε / d) * ((m : ℝ) + 1))]
  have hZ : (4 * ε / d) * (#(W j) : ℝ) ≤ (4 * ε / d) * ((m : ℝ) + 1) :=
   mul_le_mul_of_nonneg_left hD (by positivity)
  exact ⟨hZ.trans (hJ.trans hO), by omega⟩
 have hI : ∀ r : ℕ, r ≤ s * v4 →
   ∃ p : List V, ∃ hp : p ≠ [], p.Nodup ∧ p.IsChain D.Adj ∧ p.length = r + 1 ∧
    (∀ v ∈ p, v ∈ univ.biUnion W) ∧
    p.getLast hp ∈ W ⟨r % s, Nat.mod_lt _ (by omega)⟩ ∧
    (∀ j : Fin s, #(W j ∩ p.toFinset) = r / s + if j.val ≤ r % s then 1 else 0) ∧
    ((r = s * v4) ∨ (d - ε) * (#(W (v2 ⟨r % s, Nat.mod_lt _ (by omega)⟩) \ p.toFinset) : ℝ) ≤
      (#((W (v2 ⟨r % s, Nat.mod_lt _ (by omega)⟩) \ p.toFinset).filter
       fun w ↦ D.Adj (p.getLast hp) w) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro _
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := v2 i0
    have hf : 0 < #(W i0) := lt_of_lt_of_le h7 (hWcard i0).1
    have hi1_pos : 0 < #(W i1) := lt_of_lt_of_le h7 (hWcard i1).1
    have hBad := l20 D hε0 (hWreg i0).1 (hWreg i0).2
     (subset_refl (W i1)) (by nlinarith [Nat.cast_nonneg (α := ℝ) #(W i1)]) hf hi1_pos
    set v6 := (W i0).filter fun u ↦
     (#((W i1).filter fun w ↦ D.Adj u w) : ℝ) < (d - ε) * (#(W i1) : ℝ)
    have hu : 0 < #(W i0 \ v6) := by
     have hsd := card_sdiff_add_card_inter (W i0) v6
     have h13 : v6 ⊆ W i0 := filter_subset _ _
     rw [inter_eq_right.mpr h13] at hsd
     have h1i : (0 : ℝ) < (#(W i0) : ℝ) := Nat.cast_pos.mpr hf
     have h1u : ε < 1 := by linarith
     have ht : (#v6 : ℝ) < (#(W i0) : ℝ) := by nlinarith
     have h1g : #v6 < #(W i0) := by exact_mod_cast ht
     omega
    obtain ⟨v₀, h15⟩ := Finset.card_pos.mp hu
    rcases mem_sdiff.mp h15 with ⟨hv₀W, hv₀nBad⟩
    have h17 : (d - ε) * (#(W i1) : ℝ) ≤ (#((W i1).filter fun w ↦ D.Adj v₀ w) : ℝ) := by
     by_contra hlt
     push Not at hlt
     exact hv₀nBad (mem_filter.mpr ⟨hv₀W, hlt⟩)
    have h16 : v₀ ∉ W i1 := fun hmem ↦ disjoint_left.mp (hWdisj i0 i1 (hh i0).symm) hv₀W hmem
    have hC : W i1 \ {v₀} = W i1 := by
     rw [sdiff_singleton_eq_erase, erase_eq_of_notMem h16]
    refine ⟨[v₀], List.cons_ne_nil _ _, List.nodup_singleton v₀, List.IsChain.singleton v₀,
     rfl, ?_, ?_, ?_, Or.inr ?_⟩
    ·intro v hv
     rw [List.mem_singleton.mp hv]
     exact mem_biUnion.mpr ⟨i0, mem_univ _, hv₀W⟩
    ·simpa [i0] using hv₀W
    ·intro j
     simp only [Nat.zero_div, Nat.zero_mod, Nat.le_zero, zero_add,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
     by_cases hj : j.val = 0
     ·have hS : j = i0 := Fin.ext hj
      rw [hS, inter_singleton_of_mem hv₀W, card_singleton]
      simp [i0]
     ·simp only [hj, ↓reduceIte]
      have hT : j ≠ i0 := fun h ↦ hj (congrArg Fin.val h)
      have h14 : v₀ ∉ W j := fun hmem ↦ disjoint_left.mp (hWdisj i0 j hT.symm) hv₀W hmem
      rw [inter_singleton_of_notMem h14, Finset.card_empty]
    ·simp only [Nat.zero_mod, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      List.getLast_singleton]
     change (d - ε) * (#(W i1 \ {v₀}) : ℝ) ≤ (#((W i1 \ {v₀}).filter fun w ↦ D.Adj v₀ w) : ℝ)
     rw [hC]
     exact h17
  | succ r ih =>
    intro hr_le
    have hk : r < s * v4 := by omega
    obtain ⟨p, hp, hnodup, hchain, hlen, hmem, hlast, hcnt, hQ⟩ := ih (by omega)
    have hP := hQ.resolve_left (by omega)
    let i0 : Fin s := ⟨r % s, Nat.mod_lt _ (by omega)⟩
    let i1 : Fin s := v2 i0
    let i2 : Fin s := v2 i1
    have hc : ∀ j : Fin s, #(W j ∩ p.toFinset) ≤ r / s + 1 := fun j ↦ by
     rw [hcnt j]; split_ifs <;> omega
    obtain ⟨hE, h1k⟩ := hn r p hk hc i1
    obtain ⟨h1l, hH⟩ := hn r p hk hc i2
    have hF : (#(W i2) : ℝ) * ε ≤ (#(W i2 \ p.toFinset) : ℝ) := by
     have h1 : ε ≤ 4 * ε / d := by
      rw [le_div_iff₀ h5]; nlinarith
     nlinarith [Nat.cast_nonneg (α := ℝ) #(W i2)]
    have hi1_pos : 0 < #(W i1) := lt_of_lt_of_le h7 (hWcard i1).1
    have hBad := l20 D hε0 (hWreg i1).1 (hWreg i1).2
     sdiff_subset hF hi1_pos hH
    set X1 := W i1 \ p.toFinset
    set X2 := W i2 \ p.toFinset
    set v5 := (W i1).filter fun w ↦ (#(X2.filter fun z ↦ D.Adj w z) : ℝ) < (d - ε) * (#X2 : ℝ)
    set v3 := X1.filter fun w ↦ D.Adj (p.getLast hp) w
    have h1h : 2 * ε * (#(W i1) : ℝ) ≤ (#v3 : ℝ) := by
     have h1 : (d - ε) * (#X1 : ℝ) ≤ (#v3 : ℝ) := hP
     have h2 : d / 2 ≤ d - ε := by linarith
     have h3 : d / 2 * ((4 * ε / d) * (#(W i1) : ℝ)) = 2 * ε * (#(W i1) : ℝ) := by
      field_simp; ring
     have h4 : d / 2 * ((4 * ε / d) * (#(W i1) : ℝ)) ≤ (d - ε) * (#X1 : ℝ) :=
      mul_le_mul h2 hE (by positivity) (by linarith)
     linarith
    have h12 : 0 < #(v3 \ v5) := by
     have hsd := card_sdiff_add_card_inter v3 v5
     have h1o : #(v3 ∩ v5) ≤ #v5 := card_le_card inter_subset_right
     have h1j : (0 : ℝ) < (#(W i1) : ℝ) := Nat.cast_pos.mpr hi1_pos
     have hlt : (#v5 : ℝ) < (#v3 : ℝ) := by nlinarith
     have h1s : #v5 < #v3 := by exact_mod_cast hlt
     omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h12
    rcases mem_sdiff.mp hw with ⟨hwGN, hwnBad⟩
    rcases mem_filter.mp hwGN with ⟨hwX1, hadj_uw⟩
    rcases mem_sdiff.mp hwX1 with ⟨hwW1, hwnp⟩
    have h1a : w ∉ p := by simpa using hwnp
    let p' := p ++ [w]
    have h6 : p' ≠ [] := by simp [p']
    have h10 : p'.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton w,
      fun a ha b hb hab ↦ h1a (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
    have hK : p'.IsChain D.Adj := by
     rw [List.isChain_append]
     refine ⟨hchain, List.IsChain.singleton w, fun x hx y hy ↦ ?_⟩
     have h1b : x = p.getLast hp := by
      rw [List.getLast?_eq_getLast_of_ne_nil hp, Option.mem_some_iff] at hx
      exact hx.symm
     have h1c : y = w := by simpa [eq_comm] using hy
     rw [h1b, h1c]
     exact hadj_uw
    have hX : p'.length = (r + 1) + 1 := by simp [p', hlen]
    have hY : ∀ v ∈ p', v ∈ univ.biUnion W := by
     intro v hv
     rcases List.mem_append.mp hv with hvp | hvw
     ·exact hmem v hvp
     ·rw [List.mem_singleton.mp hvw]; exact mem_biUnion.mpr ⟨i1, mem_univ _, hwW1⟩
    have hW : p'.getLast h6 ∈ W ⟨(r + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
     have hl : p'.getLast h6 = w := by simp [p']
     rw [hl, ← hi r]
     exact hwW1
    have hL : ∀ j : Fin s,
      #(W j ∩ p'.toFinset) = (r + 1) / s + if j.val ≤ (r + 1) % s then 1 else 0 := by
     have he : ((r + 1) / s = r / s + 1 ∧ (r + 1) % s = 0 ∧ r % s + 1 = s) ∨
       ((r + 1) / s = r / s ∧ (r + 1) % s = r % s + 1 ∧ r % s + 1 < s) := by
      have := Nat.mod_lt r (by omega : 0 < s)
      have := Nat.div_add_mod r s; have := Nat.div_add_mod (r + 1) s
      by_cases hw : r % s + 1 = s
      ·have hm : (r + 1) % s = 0 := by rw [← Nat.mod_add_mod, hw, Nat.mod_self]
       exact Or.inl ⟨Nat.eq_of_mul_eq_mul_left (show 0 < s by omega) (by linarith), hm, hw⟩
      ·have hm : (r + 1) % s = r % s + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
       exact Or.inr
        ⟨Nat.eq_of_mul_eq_mul_left (show 0 < s by omega) (by linarith), hm, by omega⟩
     intro j
     have h11 : p'.toFinset = insert w p.toFinset := by ext x; simp [p']
     rw [h11]
     by_cases hj : j = i1
     ·rw [hj, inter_insert_of_mem hwW1,
       card_insert_of_notMem (fun hm ↦ hwnp (mem_inter.mp hm).2), hcnt i1]
      have hR : i1.val = (r + 1) % s := by
       change (r % s + 1) % s = (r + 1) % s; rw [Nat.mod_add_mod]
      rw [hR]
      rcases he with ⟨hd, hm, hw⟩ | ⟨hd, hm, hw⟩ <;> rw [hd, hm] <;> split_ifs <;> omega
     ·have h19 : w ∉ W j := fun hm ↦ disjoint_left.mp (hWdisj i1 j (Ne.symm hj)) hwW1 hm
      rw [inter_insert_of_notMem h19, hcnt j]
      have h1p : j.val ≠ (r + 1) % s := fun h ↦ hj (Fin.ext (by
       rw [h]; change (r + 1) % s = (r % s + 1) % s; rw [Nat.mod_add_mod]))
      have := j.isLt
      rcases he with ⟨hd, hm, hw⟩ | ⟨hd, hm, hw⟩ <;> rw [hd, hm] <;> split_ifs <;> omega
    refine ⟨p', h6, h10, hK, hX, hY, hW, hL, Or.inr ?_⟩
    have hG : W (v2 ⟨(r + 1) % s, Nat.mod_lt _ (by omega)⟩) \ p'.toFinset = X2 := by
     have h1 : v2 ⟨(r + 1) % s, Nat.mod_lt _ (by omega)⟩ = i2 := by
      rw [← hi r]
     rw [h1]
     have h18 : w ∉ W i2 := fun hm ↦ disjoint_left.mp (hWdisj i1 i2 (hh i1).symm) hwW1 hm
     ext x
     simp only [X2, mem_sdiff, List.mem_toFinset, p', List.mem_append, List.mem_singleton,
      not_or, and_congr_right_iff]
     intro hx2
     exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxw ↦ h18 (hxw ▸ hx2)⟩⟩
    rw [hG]
    have hl : p'.getLast h6 = w := by simp [p']
    rw [hl]
    by_contra hlt
    push Not at hlt
    exact hwnBad (mem_filter.mpr ⟨hwW1, hlt⟩)
 obtain ⟨p, hp, hnodup, hchain, hlen, hmem, -, -, -⟩ := hI (s * v4) le_rfl
 refine ⟨p, hp, hnodup, hchain, hmem, ?_⟩
 have h9 : #(univ.biUnion W) = ∑ i : Fin s, #(W i) := card_biUnion fun i _ j _ hij ↦ hWdisj i j hij
 have hA : s * m ≤ #(univ.biUnion W) := by
  rw [h9]
  calc s * m = ∑ _i : Fin s, m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
   _ ≤ ∑ i : Fin s, #(W i) := sum_le_sum fun i _ ↦ (hWcard i).1
 have hz : #(univ.biUnion W) ≤ s * (m + 1) := by
  rw [h9]
  calc ∑ i : Fin s, #(W i) ≤ ∑ _i : Fin s, (m + 1) := sum_le_sum fun i _ ↦ (hWcard i).2
   _ = s * (m + 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
 have hM : (#(univ.biUnion W) : ℝ) - (p.length : ℝ) ≤ (s : ℝ) * ((v1 : ℝ) + 1) := by
  have h1n : (#(univ.biUnion W) : ℝ) ≤ (s : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hz
  have h1r : (p.length : ℝ) = (s : ℝ) * ((m : ℝ) - (v1 : ℝ)) + 1 := by
   rw [hlen]; push_cast; rw [Nat.cast_sub hV]
  linarith
 have hU : (v1 : ℝ) + 1 ≤ (5 * ε / d) * (m : ℝ) := by
  have h1 : 4 * ε / d + 3 ≤ (ε / d) * (m : ℝ) := by
   have hm10 : (10 : ℝ) / ε ≤ (m : ℝ) := hm_big
   have h1e : 3 ≤ 6 / d := by
    rw [le_div_iff₀ h5]; linarith
   have h1d : 10 / d ≤ (ε / d) * (m : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h5]
    linarith [(div_le_iff₀ hε0).mp hm10]
   have h1f : 4 * ε / d ≤ 4 / d := by
    rw [div_le_div_iff_of_pos_right h5]; linarith
   have h1t : (4 : ℝ) / d + 6 / d = 10 / d := by ring
   linarith
  have ho : (4 * ε / d) * ((m : ℝ) + 1) + 2 + 1 = (4 * ε / d) * (m : ℝ) + (4 * ε / d + 3) := by
   ring
  have hq : (4 * ε / d) * (m : ℝ) + (ε / d) * (m : ℝ) = (5 * ε / d) * (m : ℝ) := by ring
  linarith [hg, h1, ho, hq]
 have hB : (s : ℝ) * (m : ℝ) ≤ (#(univ.biUnion W) : ℝ) := by exact_mod_cast hA
 calc (#(univ.biUnion W) : ℝ) - (p.length : ℝ)
   ≤ (s : ℝ) * ((v1 : ℝ) + 1) := hM
  _ ≤ (s : ℝ) * ((5 * ε / d) * (m : ℝ)) := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
  _ = (5 * ε / d) * ((s : ℝ) * (m : ℝ)) := by ring
  _ ≤ (5 * ε / d) * (#(univ.biUnion W) : ℝ) := mul_le_mul_of_nonneg_left hB (by positivity)

theorem exists_perm_cycle_decomp {α : Type*} [Fintype α]
  (π : Equiv.Perm α) (hfix : ∀ x : α, π x ≠ x) :
  ∃ (cycles : List (Σ s : ℕ, Fin s → α)), cycles.length ≤ Fintype.card α / 2 ∧
   (∀ c ∈ cycles, 2 ≤ c.1 ∧ Function.Injective c.2 ∧ ∀ i : Fin c.1,
     π (c.2 i) = c.2 ⟨(i.val + 1) % c.1, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
   (cycles.Pairwise fun c₁ c₂ ↦ ∀ i j, c₁.2 i ≠ c₂.2 j) ∧
   (∀ x : α, ∃ c ∈ cycles, ∃ i : Fin c.1, c.2 i = x) := by
 classical
 have hl : ∀ (S : Finset α), (∀ x ∈ S, π x ∈ S) → ∃ (cycles : List (Σ s : ℕ, Fin s → α)),
    cycles.length ≤ #S / 2 ∧
    (∀ c ∈ cycles, 2 ≤ c.1 ∧ Function.Injective c.2 ∧ (∀ i : Fin c.1, c.2 i ∈ S) ∧ ∀ i : Fin c.1,
      π (c.2 i) = c.2 ⟨(i.val + 1) % c.1, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
    (cycles.Pairwise fun c₁ c₂ ↦ ∀ i j, c₁.2 i ≠ c₂.2 j) ∧
    (∀ x ∈ S, ∃ c ∈ cycles, ∃ i : Fin c.1, c.2 i = x) := by
  intro S
  induction hcard : #S using Nat.strong_induction_on generalizing S with
  | ind k ih =>
   intro hclosed
   rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
   ·exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp⟩
   ·have h7 : ∀ t : ℕ, π^[t] x₀ ∈ S := fun t ↦ by
     induction t with
     | zero => exact hx₀
     | succ t iht => rw [Function.iterate_succ_apply']; exact hclosed _ iht
    have h5 : ∀ {a b : ℕ}, a < b → π^[a] x₀ = π^[b] x₀ → π^[b - a] x₀ = x₀ :=
     fun hlt h ↦ (π.injective.iterate _)
      (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, ← h])
    have h6 : ∃ t : ℕ, 0 < t ∧ π^[t] x₀ = x₀ := by
     have hq : ¬ Function.Injective
       (fun t : Fin (#S + 1) ↦ (⟨π^[t.val] x₀, h7 t.val⟩ : S)) := fun hinj ↦ by
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, Fintype.card_coe] at this; omega
     obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hq
     have hg : π^[a.val] x₀ = π^[b.val] x₀ := congrArg Subtype.val hab
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
     ·exact ⟨b.val - a.val, by omega, h5 hlt hg⟩
     ·exact ⟨a.val - b.val, by omega, h5 hgt hg.symm⟩
    let s : ℕ := Nat.find h6
    have hf : 0 < s ∧ π^[s] x₀ = x₀ := Nat.find_spec h6
    have hw : 2 ≤ s := by
     by_contra hD
     have h1 := hf.2
     rw [show s = 1 by omega, Function.iterate_one] at h1
     exact hfix x₀ h1
    let f : Fin s → α := fun i ↦ π^[i.val] x₀
    have h8 : Function.Injective f := by
     intro a b hab
     by_contra hne
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
     ·exact Nat.find_min h6 (show b.val - a.val < s by omega)
       ⟨by omega, h5 hlt hab⟩
     ·exact Nat.find_min h6 (show a.val - b.val < s by omega)
       ⟨by omega, h5 hgt hab.symm⟩
    have h9 : ∀ i : Fin s, π (f i) = f ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
     intro i
     dsimp [f]
     rw [← Function.iterate_succ_apply' π i.val x₀]
     by_cases ha : i.val + 1 = s
     ·rw [ha, Nat.mod_self, Function.iterate_zero_apply]
      have hA : i.val.succ = s := ha
      rw [hA]; exact hf.2
     ·rw [Nat.mod_eq_of_lt (by omega)]
    let v2 : Finset α := univ.image f
    have hb : #v2 = s := by
     rw [card_image_of_injective _ h8, card_univ, Fintype.card_fin]
    have hd : v2 ⊆ S := by
     intro y hy
     obtain ⟨i, _, rfl⟩ := mem_image.mp hy
     exact h7 i.val
    let S' := S \ v2
    have hk : ∀ x ∈ S', π x ∈ S' := by
     intro x hx
     rcases mem_sdiff.mp hx with ⟨hxS, hxn⟩
     refine mem_sdiff.mpr ⟨hclosed x hxS, fun hmem ↦ ?_⟩
     obtain ⟨j, _, hj⟩ := mem_image.mp hmem
     let v1 : Fin s := ⟨(j.val + s - 1) % s, Nat.mod_lt _ (by omega)⟩
     have hz := h9 v1
     have hp : (v1.val + 1) % s = j.val := by
      dsimp [v1]
      rw [Nat.mod_add_mod]
      have : j.val + s - 1 + 1 = j.val + s := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
     have hs : π (f v1) = f j := by
      rw [hz]; exact congrArg f (Fin.ext hp)
     have hB : x = f v1 := π.injective (hj.symm.trans hs.symm)
     exact hxn (hB ▸ mem_image_of_mem f (mem_univ v1))
    have hC : #S' = k - s := by
     rw [card_sdiff_of_subset hd, hcard, hb]
    have hF : s ≤ k := by rw [← hb, ← hcard]; exact card_le_card hd
    obtain ⟨v3, hE, he, hv, hu⟩ := ih #S' (by omega) S' rfl hk
    refine ⟨⟨s, f⟩ :: v3, ?_, ?_, ?_, ?_⟩
    ·simp only [List.length_cons]
     omega
    ·intro c hc
     rcases List.mem_cons.mp hc with rfl | hcr
     ·exact ⟨hw, h8, fun i ↦ h7 i.val, h9⟩
     ·obtain ⟨h1, h2, h3, h4⟩ := he c hcr
      exact ⟨h1, h2, fun i ↦ (mem_sdiff.mp (h3 i)).1, h4⟩
    ·refine List.pairwise_cons.mpr ⟨fun c hcr i j heq ↦ ?_, hv⟩
     have hm := (he c hcr).2.2.1 j
     exact (mem_sdiff.mp hm).2 (heq ▸ mem_image_of_mem f (mem_univ i))
    ·intro x hxS
     by_cases hh : x ∈ v2
     ·obtain ⟨i, _, hi⟩ := mem_image.mp hh
      exact ⟨⟨s, f⟩, List.mem_cons_self .., i, hi⟩
     ·obtain ⟨c, hcr, i, hi⟩ := hu x (mem_sdiff.mpr ⟨hxS, hh⟩)
      exact ⟨c, List.mem_cons_of_mem _ hcr, i, hi⟩
 obtain ⟨cycles, ho, hr, ht, hn⟩ := hl univ (fun _ _ ↦ mem_univ _)
 exact ⟨cycles, by simpa using ho, fun c hc ↦ let ⟨h1, h2, _, h4⟩ := hr c hc; ⟨h1, h2, h4⟩,
  ht, fun x ↦ hn x (mem_univ x)⟩
end RegularCyclePathCover
end Digraph
