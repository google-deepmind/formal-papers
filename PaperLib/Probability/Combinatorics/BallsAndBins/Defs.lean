module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Probability.UniformOn

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Balls-and-Bins Occupancy Distribution, Surjection Expansion, and Compression Sandwich

This module develops the finite-sample combinatorial probability API for the occupied-bin count
in the multinomial balls-and-bins model, where `N` distinguishable balls are assigned independently
and uniformly at random to `M` distinguishable bins:

1. **Occupied-bin count (`ProbabilityTheory.occupiedBinCount`)**: image cardinality
   `(Finset.univ.image f).card` for `f : Fin N → Fin M`, invariance under equivalences on balls and
   bins, cardinality bounds (`≤ M`, `≤ N`), positivity and surjectivity characterizations, and
   `Fin.cons` / `Fin.tail` inequalities.
2. **Multinomial occupancy probabilities (`ProbabilityTheory.ballsBinsLeProb`,
   `ProbabilityTheory.ballsBinsEqProb`)**: cumulative (`occupiedBinCount f ≤ K`) and exact
   (`occupiedBinCount f = K`) probabilities under `uniformOn (Set.univ : Set (Fin N → Fin M))`,
   including `[0, 1]` bounds, monotonicity in `K`, anti-monotonicity in `N`, boundary values, and
   cumulative-to-exact sum decomposition.
3. **Surjection expansion, binomial ratio monotonicity, and compression sandwich**: exact fiber
   expansion of `ballsBinsEqProb` and `ballsBinsLeProb` in terms of `M.choose i`, `(i / M) ^ N`,
   and the surjection probability `ballsBinsEqProb N i i = (i! * N.stirlingSecond i) / i ^ N`,
   monotonicity of `M.choose i / M₀.choose i` for `i ≤ j ≤ M₀ ≤ M`, and the finite-sample upper
   and lower compression sandwich comparing `M` bins to `M₀ ≤ M` bins.
4. **Non-vacuity witness**: exact evaluation `ballsBinsLeProb 2 2 1 = 1 / 2` together with a
   strictly active compression sandwich instance.

## Main declarations

- `ProbabilityTheory.occupiedBinCount`, `ProbabilityTheory.occupiedBinCount_def`,
  `ProbabilityTheory.occupiedBinCount_comp_equiv`, `ProbabilityTheory.occupiedBinCount_equiv_comp`,
  `ProbabilityTheory.occupiedBinCount_le_bins`, `ProbabilityTheory.occupiedBinCount_le_balls`,
  `ProbabilityTheory.occupiedBinCount_eq_bins_iff_surjective`.
- `ProbabilityTheory.ballsBinsLeProb`, `ProbabilityTheory.ballsBinsLeProb_def`,
  `ProbabilityTheory.ballsBinsEqProb`, `ProbabilityTheory.ballsBinsEqProb_def`,
  `ProbabilityTheory.ballsBinsLeProb_nonneg`, `ProbabilityTheory.ballsBinsLeProb_le_one`,
  `ProbabilityTheory.ballsBinsLeProb_mono`, `ProbabilityTheory.ballsBinsLeProb_antitone_balls`,
  `ProbabilityTheory.ballsBinsLeProb_eq_sum_ballsBinsEqProb`.
- `ProbabilityTheory.ballsBinsEqProb_eq_choose_mul_div_pow_mul_self`,
  `ProbabilityTheory.ballsBinsLeProb_eq_sum_choose_mul_div_pow_mul_self`,
  `ProbabilityTheory.choose_div_choose_le_of_le`,
  `ProbabilityTheory.ballsBinsLeProb_le_choose_div_choose_mul_pow`,
  `ProbabilityTheory.choose_div_choose_mul_pow_mul_sub_le_ballsBinsLeProb`.
- `ProbabilityTheory.ballsBinsLeProb_two_two_one`.

## References

* Yan Hao Ling, Jonathan Scarlett, *Exact Error Exponents of Concatenated Codes for DNA
  Storage*, arXiv:2409.01223 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped BigOperators Finset ENNReal

/-! ### 1. Occupied-bin count for finite ball-to-bin assignments -/

section OccupiedBinCount

/-- The number of occupied (nonempty) bins for an assignment `f : Fin N → Fin M` of `N`
labelled balls to `M` labelled bins, defined as the cardinality of the image of `f`. -/
def occupiedBinCount {N M : ℕ} (f : Fin N → Fin M) : ℕ :=
  (Finset.univ.image f).card

/-- Definitional unfolding of `ProbabilityTheory.occupiedBinCount`. -/
theorem occupiedBinCount_def {N M : ℕ} (f : Fin N → Fin M) :
    occupiedBinCount f = (Finset.univ.image f).card := by rfl

/-- An empty ball configuration (`N = 0`) occupies zero bins. -/
@[simp, grind =]
theorem occupiedBinCount_zero_balls {M : ℕ} (f : Fin 0 → Fin M) :
    occupiedBinCount f = 0 := by
  rw [occupiedBinCount_def, Finset.univ_eq_empty, Finset.image_empty, Finset.card_empty]

/-- Permuting the ball indices via an equivalence `e : Fin N' ≃ Fin N` preserves the
occupied-bin count. -/
@[simp, grind =]
theorem occupiedBinCount_comp_equiv {N N' M : ℕ} (e : Fin N' ≃ Fin N) (f : Fin N → Fin M) :
    occupiedBinCount (f ∘ e) = occupiedBinCount f := by
  rw [occupiedBinCount_def, occupiedBinCount_def]
  congr 1
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩⟩

/-- Relabelling the bin indices via an equivalence `e : Fin M ≃ Fin M'` preserves the
occupied-bin count. -/
@[simp, grind =]
theorem occupiedBinCount_equiv_comp {N M M' : ℕ} (e : Fin M ≃ Fin M') (f : Fin N → Fin M) :
    occupiedBinCount (e ∘ f) = occupiedBinCount f := by
  rw [occupiedBinCount_def, occupiedBinCount_def, ← Finset.image_image,
    Finset.card_image_of_injective _ e.injective]

/-- Simultaneous equivalence invariance of `ProbabilityTheory.occupiedBinCount` under relabellings
of both balls and bins. -/
theorem occupiedBinCount_congr {N N' M M' : ℕ} (e₁ : Fin N' ≃ Fin N) (e₂ : Fin M ≃ Fin M')
    (f : Fin N → Fin M) :
    occupiedBinCount (e₂ ∘ f ∘ e₁) = occupiedBinCount f := by
  rw [← Function.comp_assoc, occupiedBinCount_comp_equiv, occupiedBinCount_equiv_comp]

/-- The occupied-bin count cannot exceed the total number of bins `M`. -/
theorem occupiedBinCount_le_bins {N M : ℕ} (f : Fin N → Fin M) :
    occupiedBinCount f ≤ M := by
  rw [occupiedBinCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

/-- The occupied-bin count cannot exceed the total number of balls `N`. -/
theorem occupiedBinCount_le_balls {N M : ℕ} (f : Fin N → Fin M) :
    occupiedBinCount f ≤ N := by
  rw [occupiedBinCount_def]
  exact Finset.card_image_le.trans_eq (by simp)

/-- At least one bin is occupied if and only if at least one ball is thrown (`0 < N`). -/
theorem occupiedBinCount_pos_iff {N M : ℕ} (f : Fin N → Fin M) :
    0 < occupiedBinCount f ↔ 0 < N := by
  constructor
  · intro hpos
    by_contra hN
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hpos
  · intro hN
    rw [occupiedBinCount_def, Finset.card_pos]
    exact ⟨f ⟨0, hN⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩

/-- Zero bins are occupied if and only if zero balls are thrown (`N = 0`). -/
theorem occupiedBinCount_eq_zero_iff {N M : ℕ} (f : Fin N → Fin M) :
    occupiedBinCount f = 0 ↔ N = 0 := by
  have h := occupiedBinCount_pos_iff f
  omega

/-- All `M` bins are occupied if and only if the assignment `f : Fin N → Fin M` is surjective. -/
theorem occupiedBinCount_eq_bins_iff_surjective {N M : ℕ} (f : Fin N → Fin M) :
    occupiedBinCount f = M ↔ Function.Surjective f := by
  have hcard : (Finset.univ.image f).card = M ↔ Finset.univ.image f = Finset.univ := by
    simpa using Finset.card_eq_iff_eq_univ (Finset.univ.image f)
  rw [occupiedBinCount_def, hcard, Finset.eq_univ_iff_forall]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rfl

/-- Adding one ball via `Fin.cons` increases the occupied-bin count by at most `1`. -/
theorem occupiedBinCount_finCons_le {n M : ℕ} (a : Fin M) (g : Fin n → Fin M) :
    occupiedBinCount (Fin.cons a g) ≤ occupiedBinCount g + 1 := by
  rw [occupiedBinCount_def, occupiedBinCount_def]
  have himg : Finset.univ.image (Fin.cons a g) = insert a (Finset.univ.image g) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  rw [himg]
  exact Finset.card_insert_le a _

/-- Adding a ball into an already occupied bin leaves the occupied-bin count unchanged. -/
theorem occupiedBinCount_finCons_eq_of_mem {n M : ℕ} {a : Fin M} {g : Fin n → Fin M}
    (ha : a ∈ Finset.univ.image g) :
    occupiedBinCount (Fin.cons a g) = occupiedBinCount g := by
  rw [occupiedBinCount_def, occupiedBinCount_def]
  congr 1
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using ha
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩

/-- Dropping the first ball via `Fin.tail` cannot increase the occupied-bin count. -/
theorem occupiedBinCount_tail_le {n M : ℕ} (f : Fin (n + 1) → Fin M) :
    occupiedBinCount (Fin.tail f) ≤ occupiedBinCount f := by
  rw [occupiedBinCount_def, occupiedBinCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image_of_mem f (Finset.mem_univ j.succ)

end OccupiedBinCount

/-! ### 2. Multinomial occupancy probabilities and basic API -/

section OccupancyProbs

/-- The cumulative probability that `N` balls thrown independently and uniformly at random into `M`
bins occupy at most `K` bins. When `M = 0` and `N > 0`, the sample space is empty and Mathlib's
`uniformOn` convention assigns value `0`. -/
noncomputable def ballsBinsLeProb (N M K : ℕ) : ℝ :=
  (uniformOn (Set.univ : Set (Fin N → Fin M)) {f | occupiedBinCount f ≤ K}).toReal

/-- Definitional unfolding of `ProbabilityTheory.ballsBinsLeProb`. -/
theorem ballsBinsLeProb_def (N M K : ℕ) :
    ballsBinsLeProb N M K =
      (uniformOn (Set.univ : Set (Fin N → Fin M)) {f | occupiedBinCount f ≤ K}).toReal := by rfl

/-- The probability that `N` balls thrown independently and uniformly at random into `M` bins
occupy exactly `K` bins. When `M = 0` and `N > 0`, the value is `0`. -/
noncomputable def ballsBinsEqProb (N M K : ℕ) : ℝ :=
  (uniformOn (Set.univ : Set (Fin N → Fin M)) {f | occupiedBinCount f = K}).toReal

/-- Definitional unfolding of `ProbabilityTheory.ballsBinsEqProb`. -/
theorem ballsBinsEqProb_def (N M K : ℕ) :
    ballsBinsEqProb N M K =
      (uniformOn (Set.univ : Set (Fin N → Fin M)) {f | occupiedBinCount f = K}).toReal := by rfl

/-- For `0 < M`, `ballsBinsLeProb N M K` equals the number of assignments occupying at most `K`
bins divided by `M ^ N`. -/
theorem ballsBinsLeProb_eq_card_div {N M K : ℕ} (hM : 0 < M) :
    ballsBinsLeProb N M K =
      (#{f : Fin N → Fin M | occupiedBinCount f ≤ K} : ℝ) / (M : ℝ) ^ N := by
  classical
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [ballsBinsLeProb_def, ← measureReal_def]
  have hset : {f : Fin N → Fin M | occupiedBinCount f ≤ K} =
      ((Finset.univ.filter fun f : Fin N → Fin M ↦ occupiedBinCount f ≤ K :
        Finset (Fin N → Fin M)) : Set (Fin N → Fin M)) := by
    ext f
    simp
  rw [hset, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]

/-- For `0 < M`, `ballsBinsEqProb N M K` equals the number of assignments occupying exactly `K`
bins divided by `M ^ N`. -/
theorem ballsBinsEqProb_eq_card_div {N M K : ℕ} (hM : 0 < M) :
    ballsBinsEqProb N M K =
      (#{f : Fin N → Fin M | occupiedBinCount f = K} : ℝ) / (M : ℝ) ^ N := by
  classical
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [ballsBinsEqProb_def, ← measureReal_def]
  have hset : {f : Fin N → Fin M | occupiedBinCount f = K} =
      ((Finset.univ.filter fun f : Fin N → Fin M ↦ occupiedBinCount f = K :
        Finset (Fin N → Fin M)) : Set (Fin N → Fin M)) := by
    ext f
    simp
  rw [hset, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]

/-- `ballsBinsLeProb N M K` is nonnegative. -/
theorem ballsBinsLeProb_nonneg (N M K : ℕ) : 0 ≤ ballsBinsLeProb N M K := by
  rw [ballsBinsLeProb_def]
  exact ENNReal.toReal_nonneg

/-- `ballsBinsLeProb N M K` is at most `1`. -/
theorem ballsBinsLeProb_le_one (N M K : ℕ) : ballsBinsLeProb N M K ≤ 1 := by
  rw [ballsBinsLeProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- `ballsBinsEqProb N M K` is nonnegative. -/
theorem ballsBinsEqProb_nonneg (N M K : ℕ) : 0 ≤ ballsBinsEqProb N M K := by
  rw [ballsBinsEqProb_def]
  exact ENNReal.toReal_nonneg

/-- `ballsBinsEqProb N M K` is at most `1`. -/
theorem ballsBinsEqProb_le_one (N M K : ℕ) : ballsBinsEqProb N M K ≤ 1 := by
  rw [ballsBinsEqProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- `ballsBinsLeProb N M K` is nondecreasing in the bin threshold `K`. -/
theorem ballsBinsLeProb_mono {N M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    ballsBinsLeProb N M K₁ ≤ ballsBinsLeProb N M K₂ := by
  rw [ballsBinsLeProb_def, ballsBinsLeProb_def]
  have hsub : {f : Fin N → Fin M | occupiedBinCount f ≤ K₁} ⊆
      {f : Fin N → Fin M | occupiedBinCount f ≤ K₂} := fun _ hf ↦ le_trans hf hK
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- `ballsBinsLeProb N M K` is nonincreasing in the number of balls `N`. -/
theorem ballsBinsLeProb_antitone_balls {N₁ N₂ M K : ℕ} (hN : N₁ ≤ N₂) :
    ballsBinsLeProb N₂ M K ≤ ballsBinsLeProb N₁ M K := by
  suffices hstep : ∀ n : ℕ, ballsBinsLeProb (n + 1) M K ≤ ballsBinsLeProb n M K by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    clear hN
    induction d with
    | zero => simp
    | succ d ih => exact (hstep (N₁ + d)).trans ih
  intro n
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [ballsBinsLeProb_def]
    have hE : IsEmpty (Fin (n + 1) → Fin 0) :=
      ⟨fun f ↦ Fin.elim0 (f 0)⟩
    rw [Set.univ_eq_empty_iff.mpr hE, uniformOn_empty_meas]
    simp [ENNReal.toReal_nonneg]
  · rw [ballsBinsLeProb_eq_card_div hM, ballsBinsLeProb_eq_card_div hM]
    classical
    let S := Finset.univ.filter fun g : Fin n → Fin M ↦ occupiedBinCount g ≤ K
    let T := Finset.univ.filter fun f : Fin (n + 1) → Fin M ↦ occupiedBinCount f ≤ K
    let φ : (Fin (n + 1) → Fin M) ≃ (Fin M × (Fin n → Fin M)) :=
      { toFun := fun f ↦ (f 0, Fin.tail f)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          funext i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simp
          · rfl
        right_inv := fun ⟨b, g⟩ ↦ Prod.ext (by simp) (by funext j; simp) }
    have hcard : T.card ≤ M * S.card := by
      have hsub : T.image φ ⊆ Finset.univ ×ˢ S := by
        intro p hp
        obtain ⟨f, hfT, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ?_⟩⟩
        exact (occupiedBinCount_tail_le f).trans (Finset.mem_filter.mp hfT).2
      calc
        T.card = (T.image φ).card := (Finset.card_image_of_injective T φ.injective).symm
        _ ≤ (Finset.univ ×ˢ S).card := Finset.card_le_card hsub
        _ = M * S.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcardR : (T.card : ℝ) ≤ (M : ℝ) * (S.card : ℝ) := by exact_mod_cast hcard
    nlinarith [pow_pos hMpos n]

/-- With zero balls (`N = 0`), every threshold `K` holds with probability `1`. -/
@[simp, grind =]
theorem ballsBinsLeProb_zero_left (M K : ℕ) : ballsBinsLeProb 0 M K = 1 := by
  rw [ballsBinsLeProb_def]
  have hset : {f : Fin 0 → Fin M | occupiedBinCount f ≤ K} = Set.univ := by
    ext f
    simp
  rw [hset, uniformOn_self Set.finite_univ Set.univ_nonempty]
  simp

/-- With zero bins and at least one ball (`N + 1`), the sample space is empty so the cumulative
occupancy probability is `0`. -/
@[simp, grind =]
theorem ballsBinsLeProb_succ_zero (N K : ℕ) : ballsBinsLeProb (N + 1) 0 K = 0 := by
  rw [ballsBinsLeProb_def]
  have hE : IsEmpty (Fin (N + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
  rw [Set.univ_eq_empty_iff.mpr hE, uniformOn_empty_meas]
  simp

/-- With at least one ball (`N + 1`), the probability of occupying `0` bins is `0`. -/
@[simp, grind =]
theorem ballsBinsLeProb_succ_right (N M : ℕ) : ballsBinsLeProb (N + 1) M 0 = 0 := by
  rw [ballsBinsLeProb_def]
  have hset : {f : Fin (N + 1) → Fin M | occupiedBinCount f ≤ 0} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Nat.le_zero, occupiedBinCount_eq_zero_iff,
      Set.mem_empty_iff_false, iff_false]
    exact Nat.succ_ne_zero N
  rw [hset, measure_empty]
  simp

/-- With zero bins and `0 < N`, the cumulative occupancy probability is `0`. -/
theorem ballsBinsLeProb_zero_bins {N : ℕ} (hN : 0 < N) (K : ℕ) :
    ballsBinsLeProb N 0 K = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact ballsBinsLeProb_succ_zero n K

/-- With `0 < N`, the probability of occupying at most `0` bins is `0`. -/
theorem ballsBinsLeProb_zero_right {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ballsBinsLeProb N M 0 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact ballsBinsLeProb_succ_right n M

/-- When `0 < M` and `M ≤ K`, all assignments occupy at most `K` bins, so `ballsBinsLeProb = 1`. -/
theorem ballsBinsLeProb_eq_one_of_bins_le {N M K : ℕ} (hM : 0 < M) (hMK : M ≤ K) :
    ballsBinsLeProb N M K = 1 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [ballsBinsLeProb_def]
  have hset : {f : Fin N → Fin M | occupiedBinCount f ≤ K} = Set.univ := by
    ext f
    simp [(occupiedBinCount_le_bins f).trans hMK]
  rw [hset, uniformOn_self Set.finite_univ Set.univ_nonempty]
  simp

/-- When `0 < M` and `N ≤ K`, all assignments occupy at most `K` bins, so `ballsBinsLeProb = 1`. -/
theorem ballsBinsLeProb_eq_one_of_balls_le {N M K : ℕ} (hM : 0 < M) (hNK : N ≤ K) :
    ballsBinsLeProb N M K = 1 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [ballsBinsLeProb_def]
  have hset : {f : Fin N → Fin M | occupiedBinCount f ≤ K} = Set.univ := by
    ext f
    simp [(occupiedBinCount_le_balls f).trans hNK]
  rw [hset, uniformOn_self Set.finite_univ Set.univ_nonempty]
  simp

/-- With zero balls (`N = 0`), zero bins are occupied with probability `1`. -/
@[simp, grind =]
theorem ballsBinsEqProb_zero_left_zero (M : ℕ) : ballsBinsEqProb 0 M 0 = 1 := by
  rw [ballsBinsEqProb_def]
  have hset : {f : Fin 0 → Fin M | occupiedBinCount f = 0} = Set.univ := by
    ext f
    simp
  rw [hset, uniformOn_self Set.finite_univ Set.univ_nonempty]
  simp

/-- With zero balls (`N = 0`), occupying `K + 1` bins has probability `0`. -/
@[simp, grind =]
theorem ballsBinsEqProb_zero_left_succ (M K : ℕ) : ballsBinsEqProb 0 M (K + 1) = 0 := by
  rw [ballsBinsEqProb_def]
  have hset : {f : Fin 0 → Fin M | occupiedBinCount f = K + 1} = ∅ := by
    ext f
    simp
  rw [hset, measure_empty]
  simp

/-- With zero bins and `N + 1` balls, `ballsBinsEqProb (N + 1) 0 K = 0`. -/
@[simp, grind =]
theorem ballsBinsEqProb_succ_zero (N K : ℕ) : ballsBinsEqProb (N + 1) 0 K = 0 := by
  rw [ballsBinsEqProb_def]
  have hE : IsEmpty (Fin (N + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
  rw [Set.univ_eq_empty_iff.mpr hE, uniformOn_empty_meas]
  simp

/-- With `N + 1` balls, occupying `0` bins has probability `0`. -/
@[simp, grind =]
theorem ballsBinsEqProb_succ_right (N M : ℕ) : ballsBinsEqProb (N + 1) M 0 = 0 := by
  rw [ballsBinsEqProb_def]
  have hset : {f : Fin (N + 1) → Fin M | occupiedBinCount f = 0} = ∅ := by
    ext f
    simp [occupiedBinCount_eq_zero_iff]
  rw [hset, measure_empty]
  simp

/-- Occupying strictly more than `M` bins has probability `0`. -/
theorem ballsBinsEqProb_eq_zero_of_bins_lt {N M K : ℕ} (hMK : M < K) :
    ballsBinsEqProb N M K = 0 := by
  rw [ballsBinsEqProb_def]
  have hset : {f : Fin N → Fin M | occupiedBinCount f = K} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle := occupiedBinCount_le_bins f
    omega
  rw [hset, measure_empty]
  simp

/-- Occupying strictly more than `N` bins has probability `0`. -/
theorem ballsBinsEqProb_eq_zero_of_balls_lt {N M K : ℕ} (hNK : N < K) :
    ballsBinsEqProb N M K = 0 := by
  rw [ballsBinsEqProb_def]
  have hset : {f : Fin N → Fin M | occupiedBinCount f = K} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle := occupiedBinCount_le_balls f
    omega
  rw [hset, measure_empty]
  simp

/-- The cumulative occupancy probability decomposes as the sum of exact occupancy probabilities
over `i ≤ K`. -/
theorem ballsBinsLeProb_eq_sum_ballsBinsEqProb (N M K : ℕ) :
    ballsBinsLeProb N M K = ∑ i ∈ Finset.range (K + 1), ballsBinsEqProb N M i := by
  rw [ballsBinsLeProb_def]
  have hunion : {f : Fin N → Fin M | occupiedBinCount f ≤ K} =
      ⋃ i ∈ Finset.range (K + 1), {f : Fin N → Fin M | occupiedBinCount f = i} := by
    ext f
    simp
  rw [hunion, measure_biUnion_finset]
  · simp only [ballsBinsEqProb_def]
    exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro f hfi hfj
    exact hij (hfi.symm.trans hfj)
  · intro _ _
    exact MeasurableSet.of_discrete

/-- For `K' ≤ K`, the interval occupancy probability
`ballsBinsLeProb N M K - ballsBinsLeProb N M K'` equals the sum of `ballsBinsEqProb N M i` over
`i ∈ Finset.Ico (K' + 1) (K + 1)`. -/
theorem ballsBinsLeProb_sub_eq_sum_ballsBinsEqProb {N M K' K : ℕ} (hK : K' ≤ K) :
    ballsBinsLeProb N M K - ballsBinsLeProb N M K' =
      ∑ i ∈ Finset.Ico (K' + 1) (K + 1), ballsBinsEqProb N M i := by
  rw [ballsBinsLeProb_eq_sum_ballsBinsEqProb, ballsBinsLeProb_eq_sum_ballsBinsEqProb,
    ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hK 1)]
  ring

end OccupancyProbs

/-! ### 3. Surjection expansion, binomial ratio monotonicity, and compression sandwich -/

section SurjectionAndSandwich

/-- Multiplying the all-bins-occupied probability `ballsBinsEqProb N i i` by `(i : ℝ) ^ N` yields
the exact number of surjective assignments `Fin N → Fin i`. -/
theorem ballsBinsEqProb_self_eq_card_surjective (N i : ℕ) :
    (i : ℝ) ^ N * ballsBinsEqProb N i i =
      (#{f : Fin N → Fin i | Function.Surjective f} : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · cases N with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, ballsBinsEqProb_zero_left_zero, mul_one]
      have huniv : Finset.univ.filter (fun f : Fin 0 → Fin 0 ↦ Function.Surjective f) =
          Finset.univ := by
        ext f
        simp [Function.Surjective]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ n =>
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero n), ballsBinsEqProb_succ_zero, mul_zero]
      have hempty : Finset.univ.filter (fun f : Fin (n + 1) → Fin 0 ↦ Function.Surjective f) =
          ∅ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact Fin.elim0 (f 0)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · rw [ballsBinsEqProb_eq_card_div hi]
    have hpow : (i : ℝ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hi.ne')
    rw [mul_div_cancel₀ _ hpow]
    congr 2
    ext f
    simp [occupiedBinCount_eq_bins_iff_surjective]

/-- The all-bins-occupied probability `ballsBinsEqProb N i i` equals
`(i! * N.stirlingSecond i) / i ^ N`. -/
theorem ballsBinsEqProb_self_eq_factorial_mul_stirlingSecond (N i : ℕ) :
    ballsBinsEqProb N i i = (i.factorial * N.stirlingSecond i : ℝ) / (i : ℝ) ^ N := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · cases N with
    | zero => simp
    | succ n => simp [Nat.stirlingSecond_succ_zero]
  · have hpow : (i : ℝ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hi.ne')
    have hcard := ballsBinsEqProb_self_eq_card_surjective N i
    rw [Finset.card_filter_surjective, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hcard
    exact eq_div_of_mul_eq hpow (by simpa [mul_comm] using hcard)

/-- Exact surjection formula for `ballsBinsEqProb N M i`:
`ballsBinsEqProb N M i = (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i`. -/
theorem ballsBinsEqProb_eq_choose_mul_div_pow_mul_self (N M i : ℕ) :
    ballsBinsEqProb N M i =
      (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · cases i with
    | zero =>
      cases N with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    | succ k => cases N <;> simp [Nat.choose_zero_succ]
  · rcases lt_or_ge M i with hMi | hiM
    · rw [ballsBinsEqProb_eq_zero_of_bins_lt hMi, Nat.choose_eq_zero_of_lt hMi]
      simp
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · cases N with
        | zero => simp
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
      · rw [ballsBinsEqProb_eq_card_div hM]
        let F := Finset.univ.filter fun f : Fin N → Fin M ↦ occupiedBinCount f = i
        let P := (Finset.univ : Finset (Fin M)).powersetCard i
        have hmaps : ∀ f ∈ F, Finset.univ.image f ∈ P := fun f hf ↦ by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
        have hfiber : ∀ s ∈ P,
            #(F.filter fun f ↦ Finset.univ.image f = s) =
              #{g : Fin N → Fin i | Function.Surjective g} := by
          intro s hs
          have hscard : s.card = i := (Finset.mem_powersetCard.mp hs).2
          let iso : Fin i ≃ s := (s.orderIsoOfFin hscard).toEquiv
          refine Finset.card_bij
            (fun f hf ↦ fun a ↦ iso.symm ⟨f a, by
              have him : Finset.univ.image f = s := (Finset.mem_filter.mp hf).2
              rw [← him]
              exact Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
            ?_ ?_ ?_
          · intro f hf
            have him : Finset.univ.image f = s := (Finset.mem_filter.mp hf).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun b ↦ ?_⟩
            have hmem : (iso b : Fin M) ∈ Finset.univ.image f := by
              rw [him]
              exact (iso b).property
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
            refine ⟨a, ?_⟩
            rw [iso.symm_apply_eq]
            exact Subtype.ext ha
          · intro f₁ hf₁ f₂ hf₂ hEq
            funext a
            have hEq_a := congrArg (fun g : Fin N → Fin i ↦ (iso (g a) : Fin M)) hEq
            simpa only [Equiv.apply_symm_apply] using hEq_a
          · intro g hg
            have hgsurj : Function.Surjective g := (Finset.mem_filter.mp hg).2
            refine ⟨fun a ↦ (iso (g a) : Fin M), ?_, ?_⟩
            · have himg : Finset.univ.image (fun a ↦ (iso (g a) : Fin M)) = s := by
                ext b
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨a, rfl⟩
                  exact (iso (g a)).property
                · intro hb
                  obtain ⟨a, ha⟩ := hgsurj (iso.symm ⟨b, hb⟩)
                  exact ⟨a, by simpa using congrArg Subtype.val (congrArg iso ha)⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, himg⟩
              rw [occupiedBinCount_def, himg, hscard]
            · funext a
              simp
        have hFcard : F.card = M.choose i * #{g : Fin N → Fin i | Function.Surjective g} := by
          rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
            Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have hFR : (F.card : ℝ) =
            (M.choose i : ℝ) * ((i : ℝ) ^ N * ballsBinsEqProb N i i) := by
          rw [hFcard, Nat.cast_mul, ballsBinsEqProb_self_eq_card_surjective]
        change (F.card : ℝ) / (M : ℝ) ^ N =
          (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i
        rw [hFR, div_pow]
        ring

/-- Surjection expansion of `ballsBinsLeProb N M K`:
`ballsBinsLeProb N M K` equals
`∑ i ∈ Finset.range (K + 1), (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i`. -/
theorem ballsBinsLeProb_eq_sum_choose_mul_div_pow_mul_self (N M K : ℕ) :
    ballsBinsLeProb N M K =
      ∑ i ∈ Finset.range (K + 1),
        (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i := by
  rw [ballsBinsLeProb_eq_sum_ballsBinsEqProb]
  exact Finset.sum_congr rfl fun i _ ↦ ballsBinsEqProb_eq_choose_mul_div_pow_mul_self N M i

/-- Binomial ratio monotonicity: for `i ≤ j ≤ M₀ ≤ M`,
`(M.choose i : ℝ) / (M₀.choose i : ℝ) ≤ (M.choose j : ℝ) / (M₀.choose j : ℝ)`. -/
theorem choose_div_choose_le_of_le {i j M₀ M : ℕ} (hij : i ≤ j) (hj : j ≤ M₀) (hM : M₀ ≤ M) :
    (M.choose i : ℝ) / (M₀.choose i : ℝ) ≤ (M.choose j : ℝ) / (M₀.choose j : ℝ) := by
  suffices hstep : ∀ k : ℕ, k < M₀ →
      (M.choose k : ℝ) / (M₀.choose k : ℝ) ≤
        (M.choose (k + 1) : ℝ) / (M₀.choose (k + 1) : ℝ) by
    suffices hadd : ∀ d : ℕ, i + d ≤ M₀ →
        (M.choose i : ℝ) / (M₀.choose i : ℝ) ≤
          (M.choose (i + d) : ℝ) / (M₀.choose (i + d) : ℝ) by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact hadd d hj
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hstep (i + d) (by omega))
  intro k hk
  have hden0 : (0 : ℝ) < M₀.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  have hden1 : (0 : ℝ) < M₀.choose (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [div_le_div_iff₀ hden0 hden1]
  have hnat : M.choose k * M₀.choose (k + 1) ≤ M.choose (k + 1) * M₀.choose k := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    have hM0_id := Nat.choose_succ_right_eq M₀ k
    have hM_id := Nat.choose_succ_right_eq M k
    calc
      (k + 1) * (M.choose k * M₀.choose (k + 1))
        = M.choose k * (M₀.choose (k + 1) * (k + 1)) := by ring
      _ = M.choose k * (M₀.choose k * (M₀ - k)) := by rw [hM0_id]
      _ ≤ M.choose k * (M₀.choose k * (M - k)) := by
          gcongr
      _ = (M.choose k * (M - k)) * M₀.choose k := by ring
      _ = (M.choose (k + 1) * (k + 1)) * M₀.choose k := by rw [hM_id]
      _ = (k + 1) * (M.choose (k + 1) * M₀.choose k) := by ring
  exact_mod_cast hnat

/-- Upper compression sandwich comparing `M` bins to `M₀ ≤ M` bins (`1 ≤ M₀`, `K ≤ M₀`):
`ballsBinsLeProb N M K` is at most
`((M.choose K : ℝ) / (M₀.choose K : ℝ)) * ((M₀ : ℝ) / M) ^ N * ballsBinsLeProb N M₀ K`. -/
theorem ballsBinsLeProb_le_choose_div_choose_mul_pow {N M M₀ K : ℕ} (hM₀ : 1 ≤ M₀)
    (hK : K ≤ M₀) (hM : M₀ ≤ M) :
    ballsBinsLeProb N M K ≤
      ((M.choose K : ℝ) / (M₀.choose K : ℝ)) * ((M₀ : ℝ) / M) ^ N * ballsBinsLeProb N M₀ K := by
  rw [ballsBinsLeProb_eq_sum_choose_mul_div_pow_mul_self N M K,
    ballsBinsLeProb_eq_sum_choose_mul_div_pow_mul_self N M₀ K, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hM₀ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : (M.choose i : ℝ) / (M₀.choose i : ℝ) ≤ (M.choose K : ℝ) / (M₀.choose K : ℝ) :=
    choose_div_choose_le_of_le hiK hK hM
  have hden : (0 : ℝ) < M₀.choose i := Nat.cast_pos.mpr (Nat.choose_pos (hiK.trans hK))
  have hchoose : (M.choose i : ℝ) ≤ ((M.choose K : ℝ) / (M₀.choose K : ℝ)) * (M₀.choose i : ℝ) :=
    (div_le_iff₀ hden).mp hratio
  have hpow : ((M₀ : ℝ) / M) ^ N * ((i : ℝ) / M₀) ^ N = ((i : ℝ) / M) ^ N := by
    rw [← mul_pow, mul_comm ((M₀ : ℝ) / M), div_mul_div_cancel₀ hM₀ne]
  have hnonneg : 0 ≤ ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i :=
    mul_nonneg (pow_nonneg (by positivity) N) (ballsBinsEqProb_nonneg N i i)
  calc
    (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i
      = (M.choose i : ℝ) * (((i : ℝ) / M) ^ N * ballsBinsEqProb N i i) := by ring
    _ ≤ ((M.choose K : ℝ) / (M₀.choose K : ℝ)) * (M₀.choose i : ℝ) *
          (((i : ℝ) / M) ^ N * ballsBinsEqProb N i i) :=
        mul_le_mul_of_nonneg_right hchoose hnonneg
    _ = ((M.choose K : ℝ) / (M₀.choose K : ℝ)) * ((M₀ : ℝ) / M) ^ N *
          ((M₀.choose i : ℝ) * ((i : ℝ) / M₀) ^ N * ballsBinsEqProb N i i) := by
        rw [← hpow]
        ring

/-- Simplified upper compression sandwich dropping `ballsBinsLeProb N M₀ K ≤ 1`. -/
theorem ballsBinsLeProb_le_choose_div_choose_mul_pow_one {N M M₀ K : ℕ} (hM₀ : 1 ≤ M₀)
    (hK : K ≤ M₀) (hM : M₀ ≤ M) :
    ballsBinsLeProb N M K ≤ ((M.choose K : ℝ) / (M₀.choose K : ℝ)) * ((M₀ : ℝ) / M) ^ N := by
  refine (ballsBinsLeProb_le_choose_div_choose_mul_pow hM₀ hK hM).trans ?_
  exact mul_le_of_le_one_right (by positivity) (ballsBinsLeProb_le_one N M₀ K)

/-- Lower compression sandwich comparing `M` bins to `M₀ ≤ M` bins for `K' ≤ K ≤ M₀ ≤ M`
(`1 ≤ M₀`): `ballsBinsLeProb N M K` is at least
`((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * ((M₀ : ℝ) / M) ^ N *`
`(ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K')`. -/
theorem choose_div_choose_mul_pow_mul_sub_le_ballsBinsLeProb {N M M₀ K' K : ℕ} (hM₀ : 1 ≤ M₀)
    (hK' : K' ≤ K) (hK : K ≤ M₀) (hM : M₀ ≤ M) :
    ((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * ((M₀ : ℝ) / M) ^ N *
        (ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K') ≤
      ballsBinsLeProb N M K := by
  rw [ballsBinsLeProb_sub_eq_sum_ballsBinsEqProb hK', Finset.mul_sum]
  have hsub_sum :
      ∑ i ∈ Finset.Ico (K' + 1) (K + 1),
          ((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * ((M₀ : ℝ) / M) ^ N *
            ballsBinsEqProb N M₀ i ≤
        ∑ i ∈ Finset.Ico (K' + 1) (K + 1), ballsBinsEqProb N M i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hK'i : K' ≤ i := by omega
    have hiM₀ : i ≤ M₀ := (Nat.lt_succ_iff.mp hi.2).trans hK
    have hM₀ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hratio : (M.choose K' : ℝ) / (M₀.choose K' : ℝ) ≤ (M.choose i : ℝ) / (M₀.choose i : ℝ) :=
      choose_div_choose_le_of_le hK'i hiM₀ hM
    have hden : (0 : ℝ) < M₀.choose i := Nat.cast_pos.mpr (Nat.choose_pos hiM₀)
    have hchoose :
        ((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * (M₀.choose i : ℝ) ≤ (M.choose i : ℝ) :=
      (le_div_iff₀ hden).mp hratio
    have hpow : ((M₀ : ℝ) / M) ^ N * ((i : ℝ) / M₀) ^ N = ((i : ℝ) / M) ^ N := by
      rw [← mul_pow, mul_comm ((M₀ : ℝ) / M), div_mul_div_cancel₀ hM₀ne]
    have hnonneg : 0 ≤ ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i :=
      mul_nonneg (pow_nonneg (by positivity) N) (ballsBinsEqProb_nonneg N i i)
    rw [ballsBinsEqProb_eq_choose_mul_div_pow_mul_self N M₀ i,
      ballsBinsEqProb_eq_choose_mul_div_pow_mul_self N M i]
    calc
      ((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * ((M₀ : ℝ) / M) ^ N *
          ((M₀.choose i : ℝ) * ((i : ℝ) / M₀) ^ N * ballsBinsEqProb N i i)
        = (((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * (M₀.choose i : ℝ)) *
            (((M₀ : ℝ) / M) ^ N * ((i : ℝ) / M₀) ^ N * ballsBinsEqProb N i i) := by ring
      _ = (((M.choose K' : ℝ) / (M₀.choose K' : ℝ)) * (M₀.choose i : ℝ)) *
            (((i : ℝ) / M) ^ N * ballsBinsEqProb N i i) := by rw [← mul_assoc, hpow, mul_assoc]
      _ ≤ (M.choose i : ℝ) * (((i : ℝ) / M) ^ N * ballsBinsEqProb N i i) :=
          mul_le_mul_of_nonneg_right hchoose hnonneg
      _ = (M.choose i : ℝ) * ((i : ℝ) / M) ^ N * ballsBinsEqProb N i i := by ring
  refine hsub_sum.trans ?_
  rw [ballsBinsLeProb_eq_sum_ballsBinsEqProb]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    fun i _ _ ↦ ballsBinsEqProb_nonneg N M i

end SurjectionAndSandwich

/-! ### 4. Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness: throwing `2` balls into `2` bins leaves at most `1` bin
occupied with exact probability `1 / 2`. -/
theorem ballsBinsLeProb_two_two_one : ballsBinsLeProb 2 2 1 = 1 / 2 := by
  rw [ballsBinsLeProb_eq_sum_choose_mul_div_pow_mul_self, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : ballsBinsEqProb 2 1 1 = 1 := by
    rw [ballsBinsEqProb_self_eq_factorial_mul_stirlingSecond]
    norm_num [Nat.stirlingSecond_succ_succ]
  norm_num [h1]

end Witness

end ProbabilityTheory
