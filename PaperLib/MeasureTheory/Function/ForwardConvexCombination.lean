module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Delbaen–Schachermayer Forward Convex-Combination Compactness in `L⁰` and `L¹`

Unlike reflexive `Lᵖ(μ)` spaces (`1 < p < ∞`), `L¹(μ)` is non-reflexive and `L⁰₊(μ)` carries no
locally convex topology on atomless spaces, so norm-bounded sequences in `L¹(μ)` need not admit
almost-everywhere convergent subsequences. Delbaen and Schachermayer (*Math. Ann.* 300 (1994),
463–520, Lemma A1.1) proved an elementary truncation-free Komlós-type substitute: every sequence of
`μ`-a.e. nonnegative measurable functions on a σ-finite measure space admits *forward convex
combinations* converging `μ`-a.e. in `EReal`, and every uniformly `L¹`-bounded sequence of
integrable functions admits forward convex combinations converging `μ`-a.e. to an `L¹` limit
satisfying the same `L¹` bound.

## Main declarations

* `MeasureTheory.IsForwardConvexWeightSeq`, `MeasureTheory.forwardConvexComb`,
  `MeasureTheory.IsForwardConvexCombination`: weight sequences, operator, and relation.
* `MeasureTheory.isForwardConvexWeightSeq_singleton_zero`, `MeasureTheory.subseqForwardConvexSupp`,
  `MeasureTheory.subseqForwardConvexWeight`, `MeasureTheory.IsForwardConvexWeightSeq.subseq`,
  `MeasureTheory.forwardConvexComb_subseq`, `MeasureTheory.compForwardConvexSupp`,
  `MeasureTheory.compForwardConvexWeight`, `MeasureTheory.IsForwardConvexWeightSeq.comp`,
  `MeasureTheory.forwardConvexComb_comp`: identity, subsequence shift, and universal composition.
* `MeasureTheory.IsForwardConvexWeightSeq.forwardConvexComb_const`,
  `MeasureTheory.forwardConvexComb_add`, `MeasureTheory.forwardConvexComb_sub`,
  `MeasureTheory.IsForwardConvexWeightSeq.forwardConvexComb_le_apply`,
  `MeasureTheory.IsForwardConvexWeightSeq.convexOn_forwardConvexComb`,
  `MeasureTheory.continuous_forwardConvexComb`, `MeasureTheory.measurable_forwardConvexComb`,
  `MeasureTheory.aestronglyMeasurable_forwardConvexComb`,
  `MeasureTheory.integrable_forwardConvexComb`,
  `MeasureTheory.IsForwardConvexWeightSeq.integral_abs_forwardConvexComb_le`,
  `MeasureTheory.IsForwardConvexWeightSeq.tendsto`,
  `MeasureTheory.IsForwardConvexWeightSeq.tendsto_ereal`.
* `MeasureTheory.exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_ae_nonneg`,
  `MeasureTheory.exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_nonneg`,
  `MeasureTheory.exists_forwardConvexWeightSeq_ae_tendsto_of_ae_nonneg_l1_bounded`,
  `MeasureTheory.exists_forwardConvexWeightSeq_ae_tendsto_of_nonneg_l1_bounded`,
  `MeasureTheory.exists_forwardConvexWeightSeq_ae_tendsto_of_l1_bounded`,
  `MeasureTheory.exists_forwardConvexWeightSeq_ae_tendsto_pair_of_l1_bounded`.
* `MeasureTheory.oscillatingUnitIntervalSeq`,
  `MeasureTheory.not_ae_exists_tendsto_oscillatingUnitIntervalSeq`,
  `MeasureTheory.forwardConvexComb_pair_half_oscillatingUnitIntervalSeq`,
  `MeasureTheory.not_tendsto_forwardConvexComb_natCast`,
  `MeasureTheory.not_ae_exists_tendsto_forwardConvexComb_natCast`.

## References

* Tongseok Lim, *Optimal exercise decision of American options under model uncertainty*,
  arXiv:2310.14473 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Forward convex-combination weight sequences and operator -/

/-- A pair `(s, w)` of finite forward-shift supports `s : ℕ → Finset ℕ` and weights `w : ℕ → ℕ → ℝ`
is a *forward convex-combination weight sequence* if `0 ≤ w n i` on `s n` and `∑ i ∈ s n, w n i = 1`
for every `n : ℕ`. -/
def IsForwardConvexWeightSeq (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ n i, i ∈ s n → 0 ≤ w n i) ∧ ∀ n, ∑ i ∈ s n, w n i = 1

/-- Explicit definitional formula for `MeasureTheory.IsForwardConvexWeightSeq`. -/
lemma isForwardConvexWeightSeq_def (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) :
    IsForwardConvexWeightSeq s w =
      ((∀ n i, i ∈ s n → 0 ≤ w n i) ∧ ∀ n, ∑ i ∈ s n, w n i = 1) := by rfl

@[simp, grind =]
lemma isForwardConvexWeightSeq_iff {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} :
    IsForwardConvexWeightSeq s w ↔
      (∀ n i, i ∈ s n → 0 ≤ w n i) ∧ ∀ n, ∑ i ∈ s n, w n i = 1 := by rfl

section WeightBasic

variable {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

/-- Every active weight in a forward convex-combination weight sequence is nonnegative. -/
lemma IsForwardConvexWeightSeq.nonneg (hw : IsForwardConvexWeightSeq s w) {n i : ℕ}
    (hi : i ∈ s n) : 0 ≤ w n i := hw.1 n i hi

/-- The weights in a forward convex-combination weight sequence sum to `1` at every index `n`. -/
lemma IsForwardConvexWeightSeq.sum_eq_one (hw : IsForwardConvexWeightSeq s w) (n : ℕ) :
    ∑ i ∈ s n, w n i = 1 := hw.2 n

/-- Every support `s n` in a forward convex-combination weight sequence is nonempty. -/
lemma IsForwardConvexWeightSeq.nonempty (hw : IsForwardConvexWeightSeq s w) (n : ℕ) :
    (s n).Nonempty := by
  refine Finset.ne_empty_iff_nonempty.mp fun h ↦ ?_
  have hsum := hw.sum_eq_one n; rw [h, Finset.sum_empty] at hsum; linarith

/-- Every active weight in a forward convex-combination weight sequence is at most `1`. -/
lemma IsForwardConvexWeightSeq.le_one (hw : IsForwardConvexWeightSeq s w) {n i : ℕ}
    (hi : i ∈ s n) : w n i ≤ 1 :=
  hw.sum_eq_one n ▸ Finset.single_le_sum (fun _ hj ↦ hw.nonneg hj) hi

end WeightBasic

/-- The *forward convex-combination sequence* `n ↦ ∑ i ∈ s n, w n i • f (n + i)` in a real
module. -/
def forwardConvexComb {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ s n, w n i • f (n + i)

/-- Explicit definitional formula for `MeasureTheory.forwardConvexComb`. -/
lemma forwardConvexComb_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    forwardConvexComb s w f n = ∑ i ∈ s n, w n i • f (n + i) := by rfl

@[simp, grind =]
lemma forwardConvexComb_apply {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → α → F) (n : ℕ) (x : α) :
    forwardConvexComb s w f n x = ∑ i ∈ s n, w n i • f (n + i) x := by
  rw [forwardConvexComb_def, Finset.sum_apply]; rfl

private lemma forwardConvexComb_eval_eq {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → α → F) (n : ℕ) (x : α) :
    forwardConvexComb s w f n x = forwardConvexComb s w (fun k ↦ f k x) n := by
  rw [forwardConvexComb_apply, forwardConvexComb_def]

/-- `g : ℕ → E` is a *forward convex combination* of `f : ℕ → E` if `g = forwardConvexComb s w f`
for some forward convex-combination weight sequence `(s, w)`. -/
def IsForwardConvexCombination {E : Type*} [AddCommMonoid E] [Module ℝ E] (f g : ℕ → E) : Prop :=
  ∃ s w, IsForwardConvexWeightSeq s w ∧ g = forwardConvexComb s w f

/-- Explicit definitional formula for `MeasureTheory.IsForwardConvexCombination`. -/
lemma isForwardConvexCombination_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (f g : ℕ → E) :
    IsForwardConvexCombination f g =
      (∃ s w, IsForwardConvexWeightSeq s w ∧ g = forwardConvexComb s w f) := by rfl

@[simp, grind =]
lemma isForwardConvexCombination_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : ℕ → E} :
    IsForwardConvexCombination f g ↔
      ∃ s w, IsForwardConvexWeightSeq s w ∧ g = forwardConvexComb s w f := by rfl

/-! ### Identity weights, subsequence shifts, and universal composition -/

/-- The singleton weight sequence `s n = {0}`, `w n i = 1` is a valid weight sequence. -/
theorem isForwardConvexWeightSeq_singleton_zero :
    IsForwardConvexWeightSeq (fun _ ↦ {0}) (fun _ _ ↦ 1) :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ ↦ Finset.sum_singleton _ _⟩

/-- Shifted forward support along `φ : ℕ → ℕ`, translating `s (φ k)` by `φ k - k`. -/
def subseqForwardConvexSupp (φ : ℕ → ℕ) (s : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ :=
  (s (φ k)).image fun i ↦ (φ k - k) + i

/-- Explicit definitional formula for `MeasureTheory.subseqForwardConvexSupp`. -/
lemma subseqForwardConvexSupp_def (φ : ℕ → ℕ) (s : ℕ → Finset ℕ) (k : ℕ) :
    subseqForwardConvexSupp φ s k = (s (φ k)).image fun i ↦ (φ k - k) + i := by rfl

/-- Shifted forward weights along `φ : ℕ → ℕ`, reading `w (φ k)` at `j - (φ k - k)`. -/
def subseqForwardConvexWeight (φ : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  w (φ k) (j - (φ k - k))

/-- Explicit definitional formula for `MeasureTheory.subseqForwardConvexWeight`. -/
lemma subseqForwardConvexWeight_def (φ : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (k j : ℕ) :
    subseqForwardConvexWeight φ w k j = w (φ k) (j - (φ k - k)) := by rfl

/-- Shifting a forward convex-combination weight sequence along `φ : ℕ → ℕ` yields a valid weight
sequence. -/
theorem IsForwardConvexWeightSeq.subseq {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : IsForwardConvexWeightSeq s w) (φ : ℕ → ℕ) :
    IsForwardConvexWeightSeq (subseqForwardConvexSupp φ s) (subseqForwardConvexWeight φ w) := by
  refine ⟨fun k j hj ↦ ?_, fun k ↦ ?_⟩
  · rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    simpa [subseqForwardConvexWeight_def] using hw.nonneg hi
  · rw [subseqForwardConvexSupp_def, Finset.sum_image fun a _ b _ hab ↦ add_left_cancel hab]
    simpa [subseqForwardConvexWeight_def] using hw.sum_eq_one (φ k)

/-- Composed shift support for applying `(s₂, w₂)` after `(s₁, w₁)`. -/
def compForwardConvexSupp (s₂ s₁ : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ :=
  ((s₂ n).sigma fun j ↦ s₁ (n + j)).image fun p ↦ p.1 + p.2

/-- Explicit definitional formula for `MeasureTheory.compForwardConvexSupp`. -/
lemma compForwardConvexSupp_def (s₂ s₁ : ℕ → Finset ℕ) (n : ℕ) :
    compForwardConvexSupp s₂ s₁ n =
      ((s₂ n).sigma fun j ↦ s₁ (n + j)).image fun p ↦ p.1 + p.2 := by rfl

/-- Composed weights for applying `(s₂, w₂)` after `(s₁, w₁)`. -/
def compForwardConvexWeight (s₂ : ℕ → Finset ℕ) (w₂ : ℕ → ℕ → ℝ)
    (s₁ : ℕ → Finset ℕ) (w₁ : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∑ p ∈ ((s₂ n).sigma fun j ↦ s₁ (n + j)) with p.1 + p.2 = i, w₂ n p.1 * w₁ (n + p.1) p.2

/-- Explicit definitional formula for `MeasureTheory.compForwardConvexWeight`. -/
lemma compForwardConvexWeight_def (s₂ : ℕ → Finset ℕ) (w₂ : ℕ → ℕ → ℝ)
    (s₁ : ℕ → Finset ℕ) (w₁ : ℕ → ℕ → ℝ) (n i : ℕ) :
    compForwardConvexWeight s₂ w₂ s₁ w₁ n i =
      ∑ p ∈ ((s₂ n).sigma fun j ↦ s₁ (n + j)) with p.1 + p.2 = i,
        w₂ n p.1 * w₁ (n + p.1) p.2 := by rfl

/-- Composition of two forward convex-combination weight sequences is a valid weight sequence. -/
theorem IsForwardConvexWeightSeq.comp {s₂ s₁ : ℕ → Finset ℕ} {w₂ w₁ : ℕ → ℕ → ℝ}
    (hw₂ : IsForwardConvexWeightSeq s₂ w₂) (hw₁ : IsForwardConvexWeightSeq s₁ w₁) :
    IsForwardConvexWeightSeq (compForwardConvexSupp s₂ s₁)
      (compForwardConvexWeight s₂ w₂ s₁ w₁) := by
  refine ⟨fun n i _ ↦ ?_, fun n ↦ ?_⟩
  · rw [compForwardConvexWeight_def]; refine Finset.sum_nonneg fun p hp ↦ ?_
    rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1 with ⟨hj, hk⟩
    exact mul_nonneg (hw₂.nonneg hj) (hw₁.nonneg hk)
  · simp only [compForwardConvexSupp_def, compForwardConvexWeight_def]
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp), Finset.sum_sigma]
    calc ∑ j ∈ s₂ n, ∑ k ∈ s₁ (n + j), w₂ n j * w₁ (n + j) k
        = ∑ j ∈ s₂ n, w₂ n j * ∑ k ∈ s₁ (n + j), w₁ (n + j) k :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j ∈ s₂ n, w₂ n j := Finset.sum_congr rfl fun j _ ↦ by rw [hw₁.sum_eq_one, mul_one]
      _ = 1 := hw₂.sum_eq_one n

section ModuleAlgebra

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

@[simp, grind =]
lemma forwardConvexComb_singleton_zero (f : ℕ → E) :
    forwardConvexComb (fun _ ↦ {0}) (fun _ _ ↦ 1) f = f := by ext n; simp [forwardConvexComb_def]

/-- Reflexivity of `MeasureTheory.IsForwardConvexCombination`. -/
theorem IsForwardConvexCombination.refl (f : ℕ → E) : IsForwardConvexCombination f f :=
  ⟨fun _ ↦ {0}, fun _ _ ↦ 1, isForwardConvexWeightSeq_singleton_zero,
    (forwardConvexComb_singleton_zero f).symm⟩

/-- Whenever `k ≤ φ k`, shifting `(s, w)` along `φ` realizes `(forwardConvexComb s w f) ∘ φ`. -/
theorem forwardConvexComb_subseq_of_id_le {φ : ℕ → ℕ} (hφ : ∀ k, k ≤ φ k)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → E) :
    forwardConvexComb (subseqForwardConvexSupp φ s) (subseqForwardConvexWeight φ w) f =
      forwardConvexComb s w f ∘ φ := by
  ext k; rw [Function.comp_apply, forwardConvexComb_def, forwardConvexComb_def,
    subseqForwardConvexSupp_def, Finset.sum_image fun a _ b _ hab ↦ add_left_cancel hab]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk : k + ((φ k - k) + i) = φ k + i := by have := hφ k; omega
  rw [subseqForwardConvexWeight_def, Nat.add_sub_cancel_left, hk]

/-- Extracting a `StrictMono` subsequence of a forward convex combination is realized by the
shifted weights. -/
theorem forwardConvexComb_subseq {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → E) :
    forwardConvexComb (subseqForwardConvexSupp φ s) (subseqForwardConvexWeight φ w) f =
      forwardConvexComb s w f ∘ φ := forwardConvexComb_subseq_of_id_le hφ.id_le s w f

/-- Every `StrictMono` subsequence of a forward convex combination of `f` is a forward convex
combination of `f`. -/
theorem IsForwardConvexCombination.comp_strictMono {f g : ℕ → E}
    (hfg : IsForwardConvexCombination f g) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsForwardConvexCombination f (g ∘ φ) := by
  rcases hfg with ⟨s, w, hw, rfl⟩
  exact ⟨_, _, hw.subseq φ, (forwardConvexComb_subseq hφ s w f).symm⟩

/-- Universal composition identity for `MeasureTheory.forwardConvexComb`. -/
@[simp, grind =]
theorem forwardConvexComb_comp (s₂ : ℕ → Finset ℕ) (w₂ : ℕ → ℕ → ℝ)
    (s₁ : ℕ → Finset ℕ) (w₁ : ℕ → ℕ → ℝ) (f : ℕ → E) :
    forwardConvexComb (compForwardConvexSupp s₂ s₁) (compForwardConvexWeight s₂ w₂ s₁ w₁) f =
      forwardConvexComb s₂ w₂ (forwardConvexComb s₁ w₁ f) := by
  ext n; simp only [forwardConvexComb_def, compForwardConvexSupp_def, compForwardConvexWeight_def]
  have h1 : ∑ i ∈ ((s₂ n).sigma fun j ↦ s₁ (n + j)).image (fun p ↦ p.1 + p.2),
        (∑ p ∈ (s₂ n).sigma (fun j ↦ s₁ (n + j)) with p.1 + p.2 = i,
          w₂ n p.1 * w₁ (n + p.1) p.2) • f (n + i) =
      ∑ i ∈ ((s₂ n).sigma fun j ↦ s₁ (n + j)).image (fun p ↦ p.1 + p.2),
        ∑ p ∈ (s₂ n).sigma (fun j ↦ s₁ (n + j)) with p.1 + p.2 = i,
          (w₂ n p.1 * w₁ (n + p.1) p.2) • f (n + (p.1 + p.2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [h1, Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp),
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul, add_assoc]

/-- Transitivity of `MeasureTheory.IsForwardConvexCombination`. -/
theorem IsForwardConvexCombination.trans {f g h : ℕ → E}
    (hfg : IsForwardConvexCombination f g) (hgh : IsForwardConvexCombination g h) :
    IsForwardConvexCombination f h := by
  rcases hfg with ⟨s₁, w₁, hw₁, rfl⟩; rcases hgh with ⟨s₂, w₂, hw₂, rfl⟩
  exact ⟨_, _, hw₂.comp hw₁, (forwardConvexComb_comp s₂ w₂ s₁ w₁ f).symm⟩

@[simp, grind =]
lemma forwardConvexComb_zero (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) :
    forwardConvexComb s w (0 : ℕ → E) = 0 := by ext n; simp [forwardConvexComb_def]

/-- A forward convex-combination weight sequence fixes every constant sequence. -/
theorem IsForwardConvexWeightSeq.forwardConvexComb_const {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : IsForwardConvexWeightSeq s w) (c : E) :
    forwardConvexComb s w (fun _ ↦ c) = fun _ ↦ c := by
  ext n; rw [forwardConvexComb_def, ← Finset.sum_smul, hw.sum_eq_one n, one_smul]

/-- Additivity of `MeasureTheory.forwardConvexComb` in the input sequence. -/
theorem forwardConvexComb_add (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f₁ f₂ : ℕ → E) :
    forwardConvexComb s w (f₁ + f₂) = forwardConvexComb s w f₁ + forwardConvexComb s w f₂ := by
  ext n; simp [forwardConvexComb_def, smul_add, Finset.sum_add_distrib]

/-- Real scalar-multiplication equivariance of `MeasureTheory.forwardConvexComb`. -/
theorem forwardConvexComb_smul (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (c : ℝ) (f : ℕ → E) :
    forwardConvexComb s w (c • f) = c • forwardConvexComb s w f := by
  ext n; simp only [Pi.smul_apply, forwardConvexComb_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, smul_smul, mul_comm]

end ModuleAlgebra

section GroupAndConvexity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

/-- Negation equivariance of `MeasureTheory.forwardConvexComb`. -/
theorem forwardConvexComb_neg (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → E) :
    forwardConvexComb s w (-f) = -forwardConvexComb s w f := by ext n; simp [forwardConvexComb_def]

/-- Subtraction linearity of `MeasureTheory.forwardConvexComb`. -/
theorem forwardConvexComb_sub (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (f₁ f₂ : ℕ → E) :
    forwardConvexComb s w (f₁ - f₂) = forwardConvexComb s w f₁ - forwardConvexComb s w f₂ := by
  rw [sub_eq_add_neg, forwardConvexComb_add, forwardConvexComb_neg, ← sub_eq_add_neg]

/-- Forward convex combinations of elements in a convex set `S ⊆ E` remain in `S`. -/
theorem IsForwardConvexWeightSeq.forwardConvexComb_mem_convex (hw : IsForwardConvexWeightSeq s w)
    {S : Set E} (hS : Convex ℝ S) {f : ℕ → E} (hf : ∀ k, f k ∈ S) (n : ℕ) :
    forwardConvexComb s w f n ∈ S :=
  hS.sum_mem (fun _ hi ↦ hw.nonneg hi) (hw.sum_eq_one n) fun i _ ↦ hf (n + i)

/-- Jensen's inequality for `MeasureTheory.forwardConvexComb` and a convex function `φ : E → ℝ`. -/
theorem IsForwardConvexWeightSeq.map_forwardConvexComb_le (hw : IsForwardConvexWeightSeq s w)
    {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ) {f : ℕ → E} (hf : ∀ k, f k ∈ S) (n : ℕ) :
    φ (forwardConvexComb s w f n) ≤ forwardConvexComb s w (φ ∘ f) n := by
  simpa [forwardConvexComb_def] using
    hφ.map_sum_le (fun _ hi ↦ hw.nonneg hi) (hw.sum_eq_one n) fun i _ ↦ hf (n + i)

/-- Preservation of `ConvexOn ℝ S` for families `f : ℕ → E → ℝ` under `forwardConvexComb`. -/
theorem IsForwardConvexWeightSeq.convexOn_forwardConvexComb (hw : IsForwardConvexWeightSeq s w)
    {S : Set E} (hS : Convex ℝ S) {f : ℕ → E → ℝ} (hf : ∀ k, ConvexOn ℝ S (f k)) (n : ℕ) :
    ConvexOn ℝ S (forwardConvexComb s w f n) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [forwardConvexComb_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hconv := (hf (n + i)).2 hx hy ha hb hab; simp only [smul_eq_mul] at hconv
  nlinarith [hconv, hw.nonneg hi]

end GroupAndConvexity

/-! ### Order, regularity, integrability, and limit preservation -/

section OrderedModule

variable {E : Type*} [AddCommMonoid E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

/-- Monotonicity of `MeasureTheory.forwardConvexComb` in an ordered real module. -/
theorem IsForwardConvexWeightSeq.forwardConvexComb_mono (hw : IsForwardConvexWeightSeq s w)
    {f₁ f₂ : ℕ → E} (h : ∀ k, f₁ k ≤ f₂ k) (n : ℕ) :
    forwardConvexComb s w f₁ n ≤ forwardConvexComb s w f₂ n :=
  Finset.sum_le_sum fun i hi ↦ smul_le_smul_of_nonneg_left (h (n + i)) (hw.nonneg hi)

/-- Nonnegativity preservation under `MeasureTheory.forwardConvexComb`. -/
theorem IsForwardConvexWeightSeq.forwardConvexComb_nonneg (hw : IsForwardConvexWeightSeq s w)
    {f : ℕ → E} (h : ∀ k, 0 ≤ f k) (n : ℕ) : 0 ≤ forwardConvexComb s w f n :=
  Finset.sum_nonneg fun i hi ↦ smul_nonneg (hw.nonneg hi) (h (n + i))

end OrderedModule

/-- Pointwise inequality preservation for real-valued function sequences. -/
theorem IsForwardConvexWeightSeq.forwardConvexComb_le_apply {α : Type*}
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    {f₁ f₂ : ℕ → α → ℝ} {x : α} (h : ∀ k, f₁ k x ≤ f₂ k x) (n : ℕ) :
    forwardConvexComb s w f₁ n x ≤ forwardConvexComb s w f₂ n x := by
  rw [forwardConvexComb_apply, forwardConvexComb_apply]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h (n + i)) (hw.nonneg hi)

private lemma forwardConvexComb_apply_nonneg {α : Type*} {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : IsForwardConvexWeightSeq s w) {f : ℕ → α → ℝ} {x : α} (h : ∀ k, 0 ≤ f k x) (n : ℕ) :
    0 ≤ forwardConvexComb s w f n x := by
  rw [forwardConvexComb_apply]; exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw.nonneg hi) (h _)

/-- Preservation of `μ`-almost-everywhere nonnegativity under `MeasureTheory.forwardConvexComb`. -/
theorem IsForwardConvexWeightSeq.forwardConvexComb_ae_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    {f : ℕ → α → ℝ} (h : ∀ k, 0 ≤ᵐ[μ] f k) (n : ℕ) : 0 ≤ᵐ[μ] forwardConvexComb s w f n := by
  filter_upwards [ae_all_iff.mpr h] with x hx using forwardConvexComb_apply_nonneg hw hx n

/-- Preservation of continuity under `MeasureTheory.forwardConvexComb`. -/
theorem continuous_forwardConvexComb {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {f : ℕ → X → E} (hf : ∀ k, Continuous (f k)) (n : ℕ) :
    Continuous (forwardConvexComb s w f n) := by
  rw [forwardConvexComb_def]
  exact Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    continuous_zero fun i _ ↦ (hf (n + i)).const_smul (w n i)

/-- Preservation of measurability for real-valued functions under `forwardConvexComb`. -/
theorem measurable_forwardConvexComb {α : Type*} [MeasurableSpace α]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {f : ℕ → α → ℝ} (hf : ∀ k, Measurable (f k)) (n : ℕ) :
    Measurable (forwardConvexComb s w f n) := by
  rw [forwardConvexComb_def]
  exact Finset.sum_induction _ (fun g ↦ Measurable g) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    measurable_const fun i _ ↦ (hf (n + i)).const_smul (w n i)

section SeminormAndLimits

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

/-- Seminorm convexity bound for `MeasureTheory.forwardConvexComb` in a real seminormed space. -/
theorem IsForwardConvexWeightSeq.norm_forwardConvexComb_le (hw : IsForwardConvexWeightSeq s w)
    (f : ℕ → E) (n : ℕ) :
    ‖forwardConvexComb s w f n‖ ≤ forwardConvexComb s w (fun k ↦ ‖f k‖) n := by
  rw [forwardConvexComb_def, forwardConvexComb_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw.nonneg hi), smul_eq_mul]

/-- Uniform seminorm bound preservation under `MeasureTheory.forwardConvexComb`. -/
theorem IsForwardConvexWeightSeq.norm_forwardConvexComb_le_of_le (hw : IsForwardConvexWeightSeq s w)
    {f : ℕ → E} {C : ℝ} (hC : ∀ k, ‖f k‖ ≤ C) (n : ℕ) : ‖forwardConvexComb s w f n‖ ≤ C :=
  (hw.norm_forwardConvexComb_le f n).trans
    ((hw.forwardConvexComb_mono hC n).trans (congrFun (hw.forwardConvexComb_const C) n).le)

/-- Forward convex combinations preserve sequential limits in any real seminormed space. -/
theorem IsForwardConvexWeightSeq.tendsto (hw : IsForwardConvexWeightSeq s w)
    {u : ℕ → E} {L : E} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (forwardConvexComb s w u) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff : forwardConvexComb s w u n - L = forwardConvexComb s w (fun k ↦ u k - L) n := by
    conv_lhs => rw [(congrFun (hw.forwardConvexComb_const L) n).symm]
    exact (congrFun (forwardConvexComb_sub s w u (fun _ ↦ L)) n).symm
  rw [dist_eq_norm, hdiff]
  calc ‖forwardConvexComb s w (fun k ↦ u k - L) n‖
      ≤ ∑ i ∈ s n, w n i * ‖u (n + i) - L‖ := by
        simpa [forwardConvexComb_def] using hw.norm_forwardConvexComb_le (fun k ↦ u k - L) n
    _ ≤ ∑ i ∈ s n, w n i * (ε / 2) := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact (hN (n + i) (Nat.le_add_right_of_le hn)).le) (hw.nonneg hi)
    _ = ε / 2 := by rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul]
    _ < ε := half_lt_self hε

end SeminormAndLimits

section BochnerIntegration

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Preservation of `AEStronglyMeasurable` into a normed space under `forwardConvexComb`. -/
theorem aestronglyMeasurable_forwardConvexComb (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {f : ℕ → α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (n : ℕ) :
    AEStronglyMeasurable (forwardConvexComb s w f n) μ := by
  rw [forwardConvexComb_def]; exact Finset.aestronglyMeasurable_sum _ fun _ _ ↦ (hf _).const_smul _

/-- Preservation of Bochner `Integrable` under `MeasureTheory.forwardConvexComb`. -/
theorem integrable_forwardConvexComb (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {f : ℕ → α → E}
    (hf : ∀ k, Integrable (f k) μ) (n : ℕ) : Integrable (forwardConvexComb s w f n) μ := by
  rw [forwardConvexComb_def]; exact integrable_finsetSum' _ fun i _ ↦ (hf (n + i)).smul (w n i)

/-- Bochner integration commutes with `MeasureTheory.forwardConvexComb`. -/
theorem integral_forwardConvexComb (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {f : ℕ → α → E}
    (hf : ∀ k, Integrable (f k) μ) (n : ℕ) :
    ∫ x, forwardConvexComb s w f n x ∂μ = forwardConvexComb s w (fun k ↦ ∫ x, f k x ∂μ) n := by
  simp only [forwardConvexComb_apply, forwardConvexComb_def]
  change ∫ x, ∑ i ∈ s n, (w n i • f (n + i)) x ∂μ = _
  rw [integral_finsetSum _ fun i _ ↦ (hf (n + i)).smul (w n i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_smul (w n i) (f (n + i))

/-- Preservation of uniform `L¹` norm bounds `∫ x, ‖f k x‖ ∂μ ≤ C` under `forwardConvexComb`. -/
theorem IsForwardConvexWeightSeq.integral_norm_forwardConvexComb_le
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    {f : ℕ → α → E} (hf : ∀ k, Integrable (f k) μ) {C : ℝ}
    (hC : ∀ k, ∫ x, ‖f k x‖ ∂μ ≤ C) (n : ℕ) : ∫ x, ‖forwardConvexComb s w f n x‖ ∂μ ≤ C := by
  have hle : ∀ x, ‖forwardConvexComb s w f n x‖ ≤
      forwardConvexComb s w (fun k y ↦ ‖f k y‖) n x := fun x ↦ by
    rw [forwardConvexComb_eval_eq, forwardConvexComb_eval_eq]
    exact hw.norm_forwardConvexComb_le (fun k ↦ f k x) n
  calc ∫ x, ‖forwardConvexComb s w f n x‖ ∂μ
      ≤ ∫ x, forwardConvexComb s w (fun k y ↦ ‖f k y‖) n x ∂μ :=
        integral_mono (integrable_forwardConvexComb s w hf n).norm
          (integrable_forwardConvexComb s w (fun k ↦ (hf k).norm) n) hle
    _ = forwardConvexComb s w (fun k ↦ ∫ x, ‖f k x‖ ∂μ) n :=
        integral_forwardConvexComb s w (fun k ↦ (hf k).norm) n
    _ ≤ C := (hw.forwardConvexComb_mono hC n).trans (congrFun (hw.forwardConvexComb_const C) n).le

end BochnerIntegration

/-- Preservation of uniform `L¹` bounds `∫ x, |f k x| ∂μ ≤ C` under `forwardConvexComb`. -/
theorem IsForwardConvexWeightSeq.integral_abs_forwardConvexComb_le {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : IsForwardConvexWeightSeq s w) {f : ℕ → α → ℝ} (hf : ∀ k, Integrable (f k) μ) {C : ℝ}
    (hC : ∀ k, ∫ x, |f k x| ∂μ ≤ C) (n : ℕ) : ∫ x, |forwardConvexComb s w f n x| ∂μ ≤ C := by
  simpa only [Real.norm_eq_abs] using hw.integral_norm_forwardConvexComb_le hf hC n

/-- Forward convex combinations preserve extended-real limits `(u · : EReal) → L`. -/
theorem IsForwardConvexWeightSeq.tendsto_ereal {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : IsForwardConvexWeightSeq s w) {u : ℕ → ℝ} {L : EReal}
    (hu : Tendsto (fun k ↦ (u k : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ((forwardConvexComb s w u n : ℝ) : EReal)) atTop (𝓝 L) := by
  induction L using EReal.rec with
  | bot =>
    rw [EReal.tendsto_nhds_bot_iff_real] at hu ⊢; intro M
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (M - 1))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ EReal.coe_lt_coe_iff.mpr ?_⟩
    have hle : forwardConvexComb s w u n ≤ ∑ i ∈ s n, w n i * (M - 1) := by
      rw [forwardConvexComb_def]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (EReal.coe_lt_coe_iff.mp (hN (n + i) (Nat.le_add_right_of_le hn))).le (hw.nonneg hi)
    rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul] at hle; linarith
  | coe r => rw [EReal.tendsto_coe] at hu ⊢; exact hw.tendsto hu
  | top =>
    rw [EReal.tendsto_nhds_top_iff_real] at hu ⊢; intro M
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (M + 1))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ EReal.coe_lt_coe_iff.mpr ?_⟩
    have hge : ∑ i ∈ s n, w n i * (M + 1) ≤ forwardConvexComb s w u n := by
      rw [forwardConvexComb_def]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (EReal.coe_lt_coe_iff.mp (hN (n + i) (Nat.le_add_right_of_le hn))).le (hw.nonneg hi)
    rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul] at hge; linarith

/-! ### Private rational-compression engine for Delbaen–Schachermayer Lemma A1.1 -/

private noncomputable def dsCompress (u : ℝ) : ℝ := max u 0 / (1 + max u 0)

private lemma dsCompress_of_nonneg {u : ℝ} (hu : 0 ≤ u) : dsCompress u = u / (1 + u) := by
  simp [dsCompress, max_eq_left hu]

private lemma dsCompress_nonneg (u : ℝ) : 0 ≤ dsCompress u := by unfold dsCompress; positivity

private lemma dsCompress_lt_one (u : ℝ) : dsCompress u < 1 := by
  unfold dsCompress; rw [div_lt_one (by positivity)]; linarith

private lemma continuous_dsCompress : Continuous dsCompress := by
  unfold dsCompress
  exact (continuous_id.max continuous_const).div
    (continuous_const.add (continuous_id.max continuous_const)) fun _ ↦ by positivity

private lemma sq_sub_dsCompress_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (dsCompress u - dsCompress v) ^ 2 ≤
      4 * (dsCompress ((u + v) / 2) - (dsCompress u + dsCompress v) / 2) := by
  rw [dsCompress_of_nonneg hu, dsCompress_of_nonneg hv, dsCompress_of_nonneg (by positivity),
    ← sub_nonneg]
  have h1 : 0 < 1 + u := by positivity
  have h2 : 0 < 1 + v := by positivity
  have h3 : 0 < 1 + (u + v) / 2 := by positivity
  have hident : 4 * (((u + v) / 2) / (1 + (u + v) / 2) - (u / (1 + u) + v / (1 + v)) / 2) -
      (u / (1 + u) - v / (1 + v)) ^ 2 =
      (u - v) ^ 2 * (u + v + 2 * u * v) / ((2 + u + v) * (1 + u) ^ 2 * (1 + v) ^ 2) := by
    field_simp; ring
  rw [hident]; exact div_nonneg (by positivity) (by positivity)

private lemma isForwardConvexWeightSeq_midpoint {s₁ s₂ : ℕ → Finset ℕ} {w₁ w₂ : ℕ → ℕ → ℝ}
    (h₁ : IsForwardConvexWeightSeq s₁ w₁) (h₂ : IsForwardConvexWeightSeq s₂ w₂) :
    IsForwardConvexWeightSeq (fun n ↦ s₁ n ∪ s₂ n)
      (fun n i ↦ ((if i ∈ s₁ n then w₁ n i else 0) + (if i ∈ s₂ n then w₂ n i else 0)) / 2) := by
  refine ⟨fun n i _ ↦ ?_, fun n ↦ ?_⟩
  · have ha : 0 ≤ if i ∈ s₁ n then w₁ n i else 0 := by
      split_ifs with hi <;> [exact h₁.nonneg hi; exact le_rfl]
    have hb : 0 ≤ if i ∈ s₂ n then w₂ n i else 0 := by
      split_ifs with hi <;> [exact h₂.nonneg hi; exact le_rfl]
    positivity
  · have hs₁ : ∑ i ∈ s₁ n ∪ s₂ n, (if i ∈ s₁ n then w₁ n i else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
      exact h₁.sum_eq_one n
    have hs₂ : ∑ i ∈ s₁ n ∪ s₂ n, (if i ∈ s₂ n then w₂ n i else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
      exact h₂.sum_eq_one n
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hs₁, hs₂]; norm_num

private lemma forwardConvexComb_midpoint {α : Type*} (f : ℕ → α → ℝ)
    (s₁ s₂ : ℕ → Finset ℕ) (w₁ w₂ : ℕ → ℕ → ℝ) (n : ℕ) (x : α) :
    forwardConvexComb (fun k ↦ s₁ k ∪ s₂ k)
      (fun k i ↦ ((if i ∈ s₁ k then w₁ k i else 0) + (if i ∈ s₂ k then w₂ k i else 0)) / 2)
      f n x = (forwardConvexComb s₁ w₁ f n x + forwardConvexComb s₂ w₂ f n x) / 2 := by
  simp only [forwardConvexComb_apply, smul_eq_mul]
  have hsum : ∀ (u t : Finset ℕ) (c : ℕ → ℝ), t ⊆ u →
      ∑ i ∈ u, (if i ∈ t then c i else 0) * f (n + i) x = ∑ i ∈ t, c i * f (n + i) x := by
    intro u t c htu
    have hc : ∀ i ∈ u, (if i ∈ t then c i else 0) * f (n + i) x =
        if i ∈ t then c i * f (n + i) x else 0 := fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr htu]
  have hsplit : ∑ i ∈ s₁ n ∪ s₂ n,
      (((if i ∈ s₁ n then w₁ n i else 0) + (if i ∈ s₂ n then w₂ n i else 0)) / 2) * f (n + i) x =
      ∑ i ∈ s₁ n ∪ s₂ n, ((if i ∈ s₁ n then w₁ n i else 0) * f (n + i) x +
        (if i ∈ s₂ n then w₂ n i else 0) * f (n + i) x) / 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib,
    hsum _ _ _ Finset.subset_union_left, hsum _ _ _ Finset.subset_union_right]

private lemma integrable_dsCompress_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun x ↦ dsCompress (g x)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_dsCompress.measurable.comp hg).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (dsCompress_nonneg (g x))]; exact (dsCompress_lt_one (g x)).le

private lemma integrable_sub_dsCompress_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g₁ g₂ : α → ℝ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) :
    Integrable (fun x ↦ (dsCompress (g₁ x) - dsCompress (g₂ x)) ^ 2) μ := by
  refine (integrable_const (4 : ℝ)).mono'
    (((continuous_dsCompress.measurable.comp h₁).sub
      (continuous_dsCompress.measurable.comp h₂)).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [dsCompress_nonneg (g₁ x), (dsCompress_lt_one (g₁ x)).le,
    dsCompress_nonneg (g₂ x), (dsCompress_lt_one (g₂ x)).le]

private lemma abs_le_dyadic_sq (d : ℝ) (k : ℕ) :
    |d| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k + (1 / 2 : ℝ) * (4 : ℝ) ^ k * d ^ 2 := by
  have hp : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hexp : ((2 : ℝ) ^ k * |d| - (1 / 2 : ℝ) ^ k) ^ 2 =
      (4 : ℝ) ^ k * d ^ 2 - 2 * |d| + (1 / 4 : ℝ) ^ k := by
    calc ((2 : ℝ) ^ k * |d| - (1 / 2 : ℝ) ^ k) ^ 2
        = ((2 : ℝ) ^ k) ^ 2 * |d| ^ 2 - 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * |d| +
            ((1 / 2 : ℝ) ^ k) ^ 2 := by ring
      _ = (4 : ℝ) ^ k * d ^ 2 - 2 * |d| + (1 / 4 : ℝ) ^ k := by rw [h2, sq_abs, hp, mul_one, h4]
  linarith [sq_nonneg ((2 : ℝ) ^ k * |d| - (1 / 2 : ℝ) ^ k), hexp]

private lemma tendsto_ereal_of_dsCompress {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) {y : ℝ}
    (hy : Tendsto (fun k ↦ dsCompress (v k)) atTop (𝓝 y)) :
    ∃ L : EReal, 0 ≤ L ∧ Tendsto (fun k ↦ (v k : EReal)) atTop (𝓝 L) := by
  have hy_le : y ≤ 1 := le_of_tendsto hy (Eventually.of_forall fun k ↦ (dsCompress_lt_one (v k)).le)
  have hy_nn : 0 ≤ y := ge_of_tendsto hy (Eventually.of_forall fun k ↦ dsCompress_nonneg (v k))
  by_cases hlt : y < 1
  · refine ⟨((y / (1 - y) : ℝ) : EReal),
      EReal.coe_nonneg.mpr (div_nonneg hy_nn (sub_nonneg.mpr hlt.le)), ?_⟩
    rw [EReal.tendsto_coe]
    have hcont : ContinuousAt (fun z : ℝ ↦ z / (1 - z)) y :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hlt.ne')
    refine (hcont.tendsto.comp hy).congr fun k ↦ ?_
    simp only [Function.comp_apply, dsCompress_of_nonneg (hv k)]
    have hpos : 1 + v k ≠ 0 := by linarith [hv k]
    field_simp [hpos]; ring
  · rw [le_antisymm hy_le (not_lt.mp hlt)] at hy
    refine ⟨⊤, le_top, EReal.tendsto_nhds_top_iff_real.mpr fun M ↦ ?_⟩
    set B : ℝ := max M 0 + 1
    have hB_pos : 0 < B + 1 := by positivity
    have hε : 0 < 1 / (B + 1) := div_pos zero_lt_one hB_pos
    filter_upwards [hy (Ioi_mem_nhds (by linarith : 1 - 1 / (B + 1) < 1))] with k hk
    change 1 - 1 / (B + 1) < dsCompress (v k) at hk
    rw [dsCompress_of_nonneg (hv k), lt_div_iff₀ (by linarith [hv k])] at hk
    have hmul : (1 - 1 / (B + 1)) * (B + 1) = B := by field_simp; ring
    have hgt : B < v k := by nlinarith [mul_lt_mul_of_pos_right hk hB_pos, hmul]
    exact EReal.coe_lt_coe_iff.mpr ((by linarith [le_max_left M 0] : M < B).trans hgt)

private lemma exists_forwardConvexWeightSeq_dsCompress_l2_geom
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) (hnn : ∀ n x, 0 ≤ f n x) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ), IsForwardConvexWeightSeq s w ∧
      ∀ k : ℕ, ∫ x, (dsCompress (forwardConvexComb s w f (k + 1) x) -
        dsCompress (forwardConvexComb s w f k x)) ^ 2 ∂μ ≤ (1 / 8 : ℝ) ^ k := by
  let V : ℕ → Set ℝ := fun n ↦ {r : ℝ | ∃ s w,
    IsForwardConvexWeightSeq s w ∧ r = ∫ x, dsCompress (forwardConvexComb s w f n x) ∂μ}
  have hV_ne : ∀ n, (V n).Nonempty := fun _ ↦
    ⟨_, _, _, isForwardConvexWeightSeq_singleton_zero, rfl⟩
  have hV_bdd : ∀ n, BddAbove (V n) := fun n ↦ ⟨μ.real Set.univ, by
    rintro r ⟨s, w, -, rfl⟩
    refine (integral_mono (integrable_dsCompress_comp (measurable_forwardConvexComb s w hf n))
      (integrable_const 1) fun _ ↦ (dsCompress_lt_one _).le).trans (by simp)⟩
  have hV_anti : ∀ {n m : ℕ}, n ≤ m → V m ⊆ V n := by
    rintro n m hnm r ⟨s, w, hw, rfl⟩
    let ψ : ℕ → ℕ := fun k ↦ k + (m - n)
    refine ⟨subseqForwardConvexSupp ψ s, subseqForwardConvexWeight ψ w, hw.subseq ψ, ?_⟩
    rw [forwardConvexComb_subseq_of_id_le (fun k ↦ Nat.le_add_right k _) s w f]
    simp [Nat.add_sub_of_le hnm]
  let S : ℕ → ℝ := fun n ↦ sSup (V n)
  have hS_anti : Antitone S := fun n m hnm ↦ csSup_le_csSup (hV_bdd n) (hV_ne m) (hV_anti hnm)
  have hS_bddBelow : BddBelow (Set.range S) := ⟨0, by
    rintro _ ⟨n, rfl⟩; rcases hV_ne n with ⟨r, s, w, hw, rfl⟩
    exact (integral_nonneg fun _ ↦ dsCompress_nonneg _).trans (le_csSup (hV_bdd n) ⟨s, w, hw, rfl⟩)⟩
  let S_star : ℝ := ⨅ n, S n
  have hS_tendsto : Tendsto S atTop (𝓝 S_star) := tendsto_atTop_ciInf hS_anti hS_bddBelow
  have hex : ∀ n : ℕ, ∃ p : (ℕ → Finset ℕ) × (ℕ → ℕ → ℝ), IsForwardConvexWeightSeq p.1 p.2 ∧
      S n - 1 / (n + 1 : ℝ) < ∫ x, dsCompress (forwardConvexComb p.1 p.2 f n x) ∂μ := fun n ↦ by
    have hlt : S n - 1 / (n + 1 : ℝ) < sSup (V n) := by
      have : 0 < 1 / (n + 1 : ℝ) := by positivity
      linarith
    rcases exists_lt_of_lt_csSup (hV_ne n) hlt with ⟨r, ⟨s, w, hw, rfl⟩, hr⟩; exact ⟨(s, w), hw, hr⟩
  let s₀ : ℕ → Finset ℕ := fun n ↦ (Classical.choose (hex n)).1 n
  let w₀ : ℕ → ℕ → ℝ := fun n ↦ (Classical.choose (hex n)).2 n
  have hw₀ : IsForwardConvexWeightSeq s₀ w₀ :=
    ⟨fun n _ hi ↦ (Classical.choose_spec (hex n)).1.nonneg hi,
      fun n ↦ (Classical.choose_spec (hex n)).1.sum_eq_one n⟩
  let g : ℕ → α → ℝ := forwardConvexComb s₀ w₀ f
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ measurable_forwardConvexComb s₀ w₀ hf n
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x ↦ forwardConvexComb_apply_nonneg hw₀ (fun k ↦ hnn k x) n
  have hg_tendsto : Tendsto (fun n ↦ ∫ x, dsCompress (g n x) ∂μ) atTop (𝓝 S_star) := by
    have hlow : Tendsto (fun n : ℕ ↦ S n - 1 / (n + 1 : ℝ)) atTop (𝓝 S_star) := by
      simpa using hS_tendsto.sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hS_tendsto
      (fun n ↦ (Classical.choose_spec (hex n)).2.le)
      (fun n ↦ le_csSup (hV_bdd n) ⟨s₀, w₀, hw₀, rfl⟩)
  have hl2 : ∀ n m : ℕ, ∫ x, (dsCompress (g n x) - dsCompress (g m x)) ^ 2 ∂μ ≤
      4 * (S (min n m) - (∫ x, dsCompress (g n x) ∂μ + ∫ x, dsCompress (g m x) ∂μ) / 2) := by
    intro n m
    have hmid_mem : (∫ x, dsCompress ((g n x + g m x) / 2) ∂μ) ∈ V (min n m) := by
      let ψ₁ : ℕ → ℕ := fun k ↦ k + (n - min n m)
      let ψ₂ : ℕ → ℕ := fun k ↦ k + (m - min n m)
      refine ⟨_, _, isForwardConvexWeightSeq_midpoint (hw₀.subseq ψ₁) (hw₀.subseq ψ₂), ?_⟩
      congr 1; ext x; rw [forwardConvexComb_midpoint]
      have h1 : forwardConvexComb (subseqForwardConvexSupp ψ₁ s₀)
          (subseqForwardConvexWeight ψ₁ w₀) f (min n m) x = g n x := by
        rw [forwardConvexComb_subseq_of_id_le (φ := ψ₁) (fun k ↦ Nat.le_add_right k _) s₀ w₀ f]
        simp [ψ₁, g, Nat.add_sub_of_le (min_le_left n m)]
      have h2 : forwardConvexComb (subseqForwardConvexSupp ψ₂ s₀)
          (subseqForwardConvexWeight ψ₂ w₀) f (min n m) x = g m x := by
        rw [forwardConvexComb_subseq_of_id_le (φ := ψ₂) (fun k ↦ Nat.le_add_right k _) s₀ w₀ f]
        simp [ψ₂, g, Nat.add_sub_of_le (min_le_right n m)]
      rw [h1, h2]
    have hint_mid : Integrable (fun x ↦ dsCompress ((g n x + g m x) / 2)) μ :=
      integrable_dsCompress_comp (((hg_meas n).add (hg_meas m)).div_const 2)
    have hint_n : Integrable (fun x ↦ dsCompress (g n x)) μ :=
      integrable_dsCompress_comp (hg_meas n)
    have hint_m : Integrable (fun x ↦ dsCompress (g m x)) μ :=
      integrable_dsCompress_comp (hg_meas m)
    have hint_avg : Integrable (fun x ↦ (dsCompress (g n x) + dsCompress (g m x)) / 2) μ :=
      (hint_n.add hint_m).div_const 2
    have hint_rhs : Integrable (fun x ↦ 4 * (dsCompress ((g n x + g m x) / 2) -
        (dsCompress (g n x) + dsCompress (g m x)) / 2)) μ := (hint_mid.sub hint_avg).const_mul 4
    have hstep1 := integral_mono (integrable_sub_dsCompress_sq (hg_meas n) (hg_meas m))
      hint_rhs fun x ↦ sq_sub_dsCompress_le (hg_nn n x) (hg_nn m x)
    have hstep2 : ∫ x, 4 * (dsCompress ((g n x + g m x) / 2) -
        (dsCompress (g n x) + dsCompress (g m x)) / 2) ∂μ =
        4 * (∫ x, dsCompress ((g n x + g m x) / 2) ∂μ -
          (∫ x, dsCompress (g n x) ∂μ + ∫ x, dsCompress (g m x) ∂μ) / 2) := by
      rw [integral_const_mul, integral_sub hint_mid hint_avg, integral_div,
        integral_add hint_n hint_m]
    linarith [hstep1, hstep2, le_csSup (hV_bdd (min n m)) hmid_mem]
  have hex_N : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, |S n - S_star| ≤ (1 / 8 : ℝ) ^ k / 8 ∧
      |∫ x, dsCompress (g n x) ∂μ - S_star| ≤ (1 / 8 : ℝ) ^ k / 8 := fun k ↦ by
    have hε : 0 < (1 / 8 : ℝ) ^ k / 8 := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hS_tendsto) _ hε
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hg_tendsto) _ hε
    refine ⟨max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
    · simpa [Real.dist_eq] using (hN₁ n ((le_max_left _ _).trans hn)).le
    · simpa [Real.dist_eq] using (hN₂ n ((le_max_right _ _).trans hn)).le
  let Nseq : ℕ → ℕ := fun k ↦ Classical.choose (hex_N k)
  let φ : ℕ → ℕ := Nat.rec (Nseq 0) fun k prev ↦ max (prev + 1) (Nseq (k + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_ge : ∀ k, Nseq k ≤ φ k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  refine ⟨subseqForwardConvexSupp φ s₀, subseqForwardConvexWeight φ w₀, hw₀.subseq φ, fun k ↦ ?_⟩
  simp_rw [forwardConvexComb_subseq hφ_mono s₀ w₀ f, Function.comp_apply]
  have hk0 : Nseq k ≤ φ k := hφ_ge k
  have hk1 : Nseq k ≤ φ (k + 1) := hk0.trans (hφ_mono (Nat.lt_succ_self k)).le
  have hA := (Classical.choose_spec (hex_N k) _ (le_min hk1 hk0)).1
  have hB := (Classical.choose_spec (hex_N k) _ hk1).2
  have hC := (Classical.choose_spec (hex_N k) _ hk0).2
  have hle := hl2 (φ (k + 1)) (φ k); rw [abs_le] at hA hB hC; linarith

private lemma ae_tendsto_ereal_of_dsCompress_l2_geom
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hh_meas : ∀ k, Measurable (h k)) (hh_nn : ∀ k x, 0 ≤ h k x)
    (hl2 : ∀ k : ℕ, ∫ x, (dsCompress (h (k + 1) x) - dsCompress (h k x)) ^ 2 ∂μ ≤ (1 / 8 : ℝ) ^ k) :
    ∃ fLim : α → EReal, Measurable fLim ∧ (∀ x, 0 ≤ fLim x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ (h k x : EReal)) atTop (𝓝 (fLim x)) := by
  let u : ℕ → α → ℝ := fun k x ↦ dsCompress (h k x)
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦ continuous_dsCompress.measurable.comp (hh_meas k)
  let d : ℕ → α → ℝ := fun k x ↦ |u (k + 1) x - u k x|
  have hd_meas : ∀ k, Measurable (d k) := fun k ↦
    continuous_abs.measurable.comp ((hu_meas (k + 1)).sub (hu_meas k))
  have hd_int : ∀ k, Integrable (d k) μ := fun k ↦ by
    refine (integrable_const (2 : ℝ)).mono' (hd_meas k).aestronglyMeasurable ?_
    filter_upwards with x; rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]; dsimp [u]
    exact ⟨by linarith [dsCompress_nonneg (h (k + 1) x), (dsCompress_lt_one (h k x)).le],
      by linarith [(dsCompress_lt_one (h (k + 1) x)).le, dsCompress_nonneg (h k x)]⟩
  let B : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * μ.real Set.univ * (1 / 4 : ℝ) ^ k + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
  have hd_bound : ∀ k : ℕ, ∫ x, d k x ∂μ ≤ B k := fun k ↦ by
    have hint_sq := integrable_sub_dsCompress_sq (μ := μ) (hh_meas (k + 1)) (hh_meas k)
    have hint_rhs : Integrable (fun x ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k +
        (1 / 2 : ℝ) * (4 : ℝ) ^ k * (u (k + 1) x - u k x) ^ 2) μ :=
      (integrable_const _).add (hint_sq.const_mul _)
    have hstep1 := integral_mono (hd_int k) hint_rhs fun x ↦
      abs_le_dyadic_sq (u (k + 1) x - u k x) k
    have hstep2 : ∫ x, ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k +
        (1 / 2 : ℝ) * (4 : ℝ) ^ k * (u (k + 1) x - u k x) ^ 2) ∂μ =
        (1 / 2 : ℝ) * μ.real Set.univ * (1 / 4 : ℝ) ^ k +
          (1 / 2 : ℝ) * (4 : ℝ) ^ k * ∫ x, (u (k + 1) x - u k x) ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const,
        integral_const_mul, smul_eq_mul]; ring
    dsimp only [u] at hstep2
    have hpow : (1 / 2 : ℝ) * (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [mul_assoc, ← mul_pow]; norm_num
    have hpos : 0 ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ k := by positivity
    dsimp [B]; linarith [hstep1, hstep2, mul_le_mul_of_nonneg_left (hl2 k) hpos, hpow]
  have hB_summable : Summable B :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hlin_lt_top : ∫⁻ x, (∑' k, ENNReal.ofReal (d k x)) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (f := fun k x ↦ ENNReal.ofReal (d k x))
      fun k ↦ (ENNReal.measurable_ofReal.comp (hd_meas k)).aemeasurable]
    have hle : (∑' k, ∫⁻ x, ENNReal.ofReal (d k x) ∂μ) ≤ ∑' k, ENNReal.ofReal (B k) := by
      refine tsum_le_tsum fun k ↦ ?_
      have hae_nn : 0 ≤ᵐ[μ] d k := Eventually.of_forall fun _ ↦ abs_nonneg _
      rw [← ofReal_integral_eq_lintegral_ofReal (hd_int k) hae_nn]
      exact ENNReal.ofReal_le_ofReal (hd_bound k)
    have hfin : (∑' k, ENNReal.ofReal (B k)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [B]; positivity) hB_summable]
      exact ENNReal.ofReal_lt_top
    exact (hle.trans_lt hfin).ne
  have hmeas_sum : Measurable fun x ↦ ∑' k, ENNReal.ofReal (d k x) :=
    Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (hd_meas k)
  let fLim : α → EReal := fun x ↦ limsup (fun k ↦ (h k x : EReal)) atTop
  have hfLim_meas : Measurable fLim := Measurable.limsup fun k ↦ (hh_meas k).coe_real_ereal
  have hfLim_nn : ∀ x, 0 ≤ fLim x := fun x ↦ by
    have h0 : (0 : EReal) = limsup (fun _ : ℕ ↦ (0 : EReal)) atTop :=
      (limsup_const (0 : EReal)).symm
    rw [h0]
    exact limsup_le_limsup (Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr (hh_nn k x))
      (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
  refine ⟨fLim, hfLim_meas, hfLim_nn, ?_⟩
  filter_upwards [ae_lt_top hmeas_sum hlin_lt_top] with x hx
  have hsum_d : Summable fun k ↦ d k x :=
    (ENNReal.summable_toReal hx.ne).congr fun _ ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  have hcauchy : CauchySeq fun k ↦ u k x :=
    cauchySeq_of_dist_le_of_summable (fun k ↦ d k x)
      (fun _ ↦ by rw [Real.dist_eq, abs_sub_comm]) hsum_d
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨L, -, hL⟩ := tendsto_ereal_of_dsCompress (fun k ↦ hh_nn k x) hy
  have hlim_eq : fLim x = L := hL.limsup_eq; rwa [hlim_eq]

private lemma lintegral_toENNReal_le_of_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : ℕ → α → ℝ} {fLim : α → EReal} {C : ℝ} (hh_int : ∀ n, Integrable (h n) μ)
    (hh_nn : ∀ n, 0 ≤ᵐ[μ] h n) (hh_C : ∀ n, ∫ x, h n x ∂μ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (h n x : EReal)) atTop (𝓝 (fLim x))) :
    ∫⁻ x, (fLim x).toENNReal ∂μ ≤ ENNReal.ofReal C := by
  have hae_liminf : ∀ᵐ x ∂μ,
      liminf (fun n ↦ ENNReal.ofReal (h n x)) atTop = (fLim x).toENNReal := by
    filter_upwards [hae] with x hx
    have hcont : Tendsto (fun n ↦ ((h n x : EReal)).toENNReal) atTop (𝓝 (fLim x).toENNReal) :=
      EReal.continuous_toENNReal.continuousAt.tendsto.comp hx
    have heq : (fun n ↦ ((h n x : EReal)).toENNReal) = fun n ↦ ENNReal.ofReal (h n x) := by
      ext n; rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [heq] at hcont; exact hcont.liminf_eq
  calc ∫⁻ x, (fLim x).toENNReal ∂μ
      = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (h n x)) atTop ∂μ :=
        lintegral_congr_ae (hae_liminf.mono fun _ hx ↦ hx.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (h n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hh_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' <| Frequently.of_forall fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hh_int n) (hh_nn n)]
        exact ENNReal.ofReal_le_ofReal (hh_C n)

/-! ### Delbaen–Schachermayer Lemma A1.1 (`L⁰₊` and `L¹` forward convex-combination compactness) -/

/-- **Delbaen–Schachermayer nonnegative `L⁰` compactness (`μ`-a.e. nonnegative form).** -/
theorem exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_ae_nonneg
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : ℕ → α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hnn : ∀ n, 0 ≤ᵐ[μ] f n) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (fLim : α → EReal),
      IsForwardConvexWeightSeq s w ∧ Measurable fLim ∧ (∀ x, 0 ≤ fLim x) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ (forwardConvexComb s w f n x : EReal)) atTop (𝓝 (fLim x)) := by
  let f' : ℕ → α → ℝ := fun n x ↦ max ((hf n).mk (f n) x) 0
  have hf'_meas : ∀ n, Measurable (f' n) := fun n ↦ (hf n).measurable_mk.max measurable_const
  have hf'_nn : ∀ n x, 0 ≤ f' n x := fun _ _ ↦ le_max_right _ _
  have hf_ae_eq : ∀ᵐ x ∂μ, ∀ n, f n x = f' n x := ae_all_iff.mpr fun n ↦ by
    filter_upwards [(hf n).ae_eq_mk, hnn n] with x hmk hxnn
    simp [f', hmk, max_eq_left (hmk ▸ hxnn : 0 ≤ (hf n).mk (f n) x)]
  obtain ⟨g, hg_pos, hg_meas, hg_int⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  let ν : Measure α := μ.withDensity fun x ↦ (g x : ℝ≥0∞)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity hg_int.ne_top
  obtain ⟨s, w, hw, hl2⟩ :=
    @exists_forwardConvexWeightSeq_dsCompress_l2_geom α _ ν hν_fin f' hf'_meas hf'_nn
  obtain ⟨fLim, hfLim_meas, hfLim_nn, hae_ν⟩ :=
    @ae_tendsto_ereal_of_dsCompress_l2_geom α _ ν hν_fin (forwardConvexComb s w f')
      (fun k ↦ measurable_forwardConvexComb s w hf'_meas k)
      (fun k x ↦ forwardConvexComb_apply_nonneg hw (fun m ↦ hf'_nn m x) k) hl2
  have hae_μ := (ae_withDensity_iff (μ := μ) hg_meas.coe_nnreal_ennreal
    (p := fun x ↦ Tendsto (fun n ↦ (forwardConvexComb s w f' n x : EReal))
      atTop (𝓝 (fLim x)))).mp hae_ν
  refine ⟨s, w, fLim, hw, hfLim_meas, hfLim_nn, ?_⟩
  filter_upwards [hae_μ, hf_ae_eq] with x hx heq
  refine (hx (ENNReal.coe_ne_zero.mpr (hg_pos x).ne')).congr fun n ↦ ?_
  congr 1; simp only [forwardConvexComb_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heq (n + i)]

/-- **Delbaen–Schachermayer nonnegative `L⁰` compactness (pointwise nonnegative form).** -/
theorem exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_nonneg
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : ℕ → α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hnn : ∀ n x, 0 ≤ f n x) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (fLim : α → EReal),
      IsForwardConvexWeightSeq s w ∧ Measurable fLim ∧ (∀ x, 0 ≤ fLim x) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ (forwardConvexComb s w f n x : EReal)) atTop (𝓝 (fLim x)) :=
  exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_ae_nonneg hf
    fun n ↦ Eventually.of_forall (hnn n)

/-- **Delbaen–Schachermayer nonnegative `L¹`-bounded compactness (`μ`-a.e. nonnegative form).** -/
theorem exists_forwardConvexWeightSeq_ae_tendsto_of_ae_nonneg_l1_bounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : ℕ → α → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] f n) (hC : ∀ n, ∫ x, f n x ∂μ ≤ C) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (fLim : α → EReal),
      IsForwardConvexWeightSeq s w ∧ Measurable fLim ∧ (∀ x, 0 ≤ fLim x) ∧
        (∀ᵐ x ∂μ, fLim x ≠ ⊤) ∧ Integrable (fun x ↦ (fLim x).toReal) μ ∧
        ∫ x, (fLim x).toReal ∂μ ≤ C ∧
        (∀ᵐ x ∂μ, Tendsto (fun n ↦ (forwardConvexComb s w f n x : EReal)) atTop (𝓝 (fLim x))) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ forwardConvexComb s w f n x) atTop (𝓝 (fLim x).toReal) := by
  have hC_nn : 0 ≤ C := (integral_nonneg_of_ae (hnn 0)).trans (hC 0)
  obtain ⟨s, w, fLim, hw, hfLim_meas, hfLim_nn, hae_ereal⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_ae_nonneg
      (fun n ↦ (hf n).aestronglyMeasurable) hnn
  let h : ℕ → α → ℝ := forwardConvexComb s w f
  have hh_bound : ∀ n, ∫ x, h n x ∂μ ≤ C := fun n ↦ by
    rw [integral_forwardConvexComb s w hf n]
    exact (hw.forwardConvexComb_mono hC n).trans (congrFun (hw.forwardConvexComb_const C) n).le
  have hfatou := lintegral_toENNReal_le_of_ae_tendsto
    (fun n ↦ integrable_forwardConvexComb s w hf n)
    (fun n ↦ hw.forwardConvexComb_ae_nonneg hnn n) hh_bound hae_ereal
  have hae_ne_top : ∀ᵐ x ∂μ, fLim x ≠ ⊤ := by
    filter_upwards [ae_lt_top hfLim_meas.ereal_toENNReal
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne] with x hx htop
    rw [htop, EReal.toENNReal_top] at hx; exact hx.false
  have hnbot : ∀ x, fLim x ≠ ⊥ := fun x hbot ↦ not_lt_of_ge (hbot ▸ hfLim_nn x) EReal.bot_lt_zero
  have htoReal_nn : ∀ x, 0 ≤ (fLim x).toReal := fun x ↦ EReal.toReal_nonneg (hfLim_nn x)
  have hofReal_le : ∀ x, ENNReal.ofReal (fLim x).toReal ≤ (fLim x).toENNReal := fun x ↦ by
    rcases eq_or_ne (fLim x) ⊤ with htop | hntop
    · simp [htop]
    · rw [EReal.toENNReal_of_ne_top hntop]
  have hint_toReal : Integrable (fun x ↦ (fLim x).toReal) μ :=
    ⟨hfLim_meas.ereal_toReal.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall htoReal_nn)).mpr
        ((lintegral_mono hofReal_le).trans_lt (hfatou.trans_lt ENNReal.ofReal_lt_top))⟩
  have hint_bound : ∫ x, (fLim x).toReal ∂μ ≤ C := by
    refine (ENNReal.ofReal_le_ofReal_iff hC_nn).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_toReal (Eventually.of_forall htoReal_nn)]
    exact (lintegral_mono hofReal_le).trans hfatou
  have hae_real : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (fLim x).toReal) := by
    filter_upwards [hae_ereal, hae_ne_top] with x hx hntop
    have hcoe : (((fLim x).toReal : ℝ) : EReal) = fLim x := EReal.coe_toReal hntop (hnbot x)
    rw [← hcoe, EReal.tendsto_coe] at hx; exact hx
  exact ⟨s, w, fLim, hw, hfLim_meas, hfLim_nn, hae_ne_top, hint_toReal, hint_bound,
    hae_ereal, hae_real⟩

/-- **Delbaen–Schachermayer nonnegative `L¹`-bounded compactness (pointwise nonnegative form).** -/
theorem exists_forwardConvexWeightSeq_ae_tendsto_of_nonneg_l1_bounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : ℕ → α → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hnn : ∀ n x, 0 ≤ f n x) (hC : ∀ n, ∫ x, f n x ∂μ ≤ C) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (fLim : α → EReal),
      IsForwardConvexWeightSeq s w ∧ Measurable fLim ∧ (∀ x, 0 ≤ fLim x) ∧
        (∀ᵐ x ∂μ, fLim x ≠ ⊤) ∧ Integrable (fun x ↦ (fLim x).toReal) μ ∧
        ∫ x, (fLim x).toReal ∂μ ≤ C ∧
        (∀ᵐ x ∂μ, Tendsto (fun n ↦ (forwardConvexComb s w f n x : EReal)) atTop (𝓝 (fLim x))) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ forwardConvexComb s w f n x) atTop (𝓝 (fLim x).toReal) :=
  exists_forwardConvexWeightSeq_ae_tendsto_of_ae_nonneg_l1_bounded hf
    (fun n ↦ Eventually.of_forall (hnn n)) hC

/-- **Delbaen–Schachermayer signed `L¹`-bounded forward convex-combination compactness.** -/
theorem exists_forwardConvexWeightSeq_ae_tendsto_of_l1_bounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : ℕ → α → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n) μ) (hC : ∀ n, ∫ x, |f n x| ∂μ ≤ C) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (fLim : α → ℝ),
      IsForwardConvexWeightSeq s w ∧ Measurable fLim ∧ Integrable fLim μ ∧
        ∫ x, |fLim x| ∂μ ≤ C ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ forwardConvexComb s w f n x) atTop (𝓝 (fLim x)) := by
  have hC_nn : 0 ≤ C := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hC 0)
  let fPos : ℕ → α → ℝ := fun n x ↦ max (f n x) 0
  let fNeg : ℕ → α → ℝ := fun n x ↦ max (-f n x) 0
  have hfPos_int : ∀ n, Integrable (fPos n) μ := fun n ↦ (hf n).sup (integrable_zero α ℝ μ)
  have hfNeg_int : ∀ n, Integrable (fNeg n) μ := fun n ↦ (hf n).neg.sup (integrable_zero α ℝ μ)
  have hfPos_C : ∀ n, ∫ x, fPos n x ∂μ ≤ C := fun n ↦
    (integral_mono (hfPos_int n) (hf n).abs
      fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)).trans (hC n)
  have hfNeg_C : ∀ n, ∫ x, fNeg n x ∂μ ≤ C := fun n ↦
    (integral_mono (hfNeg_int n) (hf n).abs
      fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)).trans (hC n)
  obtain ⟨s₁, w₁, fLim₁, hw₁, hfLim₁_meas, -, -, hfLim₁_int, -, -, hae₁⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_of_nonneg_l1_bounded
      hfPos_int (fun _ _ ↦ le_max_right _ _) hfPos_C
  let q : ℕ → α → ℝ := forwardConvexComb s₁ w₁ fNeg
  have hq_C : ∀ n, ∫ x, q n x ∂μ ≤ C := fun n ↦ by
    rw [integral_forwardConvexComb s₁ w₁ hfNeg_int n]
    exact (hw₁.forwardConvexComb_mono hfNeg_C n).trans
      (congrFun (hw₁.forwardConvexComb_const C) n).le
  obtain ⟨s₂, w₂, fLim₂, hw₂, hfLim₂_meas, -, -, hfLim₂_int, -, -, hae₂⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_of_nonneg_l1_bounded
      (fun n ↦ integrable_forwardConvexComb s₁ w₁ hfNeg_int n)
      (fun n _ ↦ forwardConvexComb_apply_nonneg hw₁ (f := fNeg) (fun _ ↦ le_max_right _ _) n) hq_C
  let s := compForwardConvexSupp s₂ s₁
  let w := compForwardConvexWeight s₂ w₂ s₁ w₁
  have hw : IsForwardConvexWeightSeq s w := hw₂.comp hw₁
  let fLim : α → ℝ := fun x ↦ (fLim₁ x).toReal - (fLim₂ x).toReal
  have hfLim_int : Integrable fLim μ := hfLim₁_int.sub hfLim₂_int
  have hf_decomp : f = fPos - fNeg := by
    ext n x; simp only [Pi.sub_apply, fPos, fNeg]
    rcases le_total 0 (f n x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hae_conv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ forwardConvexComb s w f n x) atTop (𝓝 (fLim x)) := by
    filter_upwards [hae₁, hae₂] with x hx₁ hx₂
    refine ((hw₂.tendsto hx₁).sub hx₂).congr fun n ↦ ?_
    have heq : forwardConvexComb s w f =
        forwardConvexComb s₂ w₂ (forwardConvexComb s₁ w₁ fPos) - forwardConvexComb s₂ w₂ q := by
      rw [hf_decomp, forwardConvexComb_comp, forwardConvexComb_sub, forwardConvexComb_sub]
    rw [heq, Pi.sub_apply, Pi.sub_apply, forwardConvexComb_eval_eq, forwardConvexComb_eval_eq]
  have hl1_lim : ∫ x, |fLim x| ∂μ ≤ C := by
    have hfatou := lintegral_toENNReal_le_of_ae_tendsto
      (h := fun n x ↦ |forwardConvexComb s w f n x|) (fLim := fun x ↦ Real.toEReal |fLim x|)
      (fun n ↦ (integrable_forwardConvexComb s w hf n).abs)
      (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _)
      (fun n ↦ hw.integral_abs_forwardConvexComb_le hf hC n)
      (hae_conv.mono fun _ hx ↦ EReal.tendsto_coe.mpr hx.abs)
    have hcoe : (fun x ↦ (Real.toEReal |fLim x|).toENNReal) = fun x ↦ ENNReal.ofReal |fLim x| := by
      ext x; rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal hfLim_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hfatou
  exact ⟨s, w, fLim, hw, hfLim₁_meas.ereal_toReal.sub hfLim₂_meas.ereal_toReal,
    hfLim_int, hl1_lim, hae_conv⟩

/-- **Simultaneous two-space `L¹`-bounded forward convex-combination compactness.** -/
theorem exists_forwardConvexWeightSeq_ae_tendsto_pair_of_l1_bounded
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : ℕ → α → ℝ} {g : ℕ → β → ℝ} {C₁ C₂ : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hfC : ∀ n, ∫ x, |f n x| ∂μ ≤ C₁)
    (hg : ∀ n, Integrable (g n) ν) (hgC : ∀ n, ∫ y, |g n y| ∂ν ≤ C₂) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (fLim : α → ℝ) (gLim : β → ℝ),
      IsForwardConvexWeightSeq s w ∧
        Measurable fLim ∧ Integrable fLim μ ∧ ∫ x, |fLim x| ∂μ ≤ C₁ ∧
        Measurable gLim ∧ Integrable gLim ν ∧ ∫ y, |gLim y| ∂ν ≤ C₂ ∧
        (∀ᵐ x ∂μ, Tendsto (fun n ↦ forwardConvexComb s w f n x) atTop (𝓝 (fLim x))) ∧
        ∀ᵐ y ∂ν, Tendsto (fun n ↦ forwardConvexComb s w g n y) atTop (𝓝 (gLim y)) := by
  obtain ⟨s₁, w₁, fLim, hw₁, hfLim_meas, hfLim_int, hfLim_C, hae_f⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_of_l1_bounded hf hfC
  obtain ⟨s₂, w₂, gLim, hw₂, hgLim_meas, hgLim_int, hgLim_C, hae_g⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_of_l1_bounded
      (fun n ↦ integrable_forwardConvexComb s₁ w₁ hg n)
      (fun n ↦ hw₁.integral_abs_forwardConvexComb_le hg hgC n)
  refine ⟨compForwardConvexSupp s₂ s₁, compForwardConvexWeight s₂ w₂ s₁ w₁, fLim, gLim,
    hw₂.comp hw₁, hfLim_meas, hfLim_int, hfLim_C, hgLim_meas, hgLim_int, hgLim_C, ?_, ?_⟩
  · filter_upwards [hae_f] with x hx
    exact (hw₂.tendsto hx).congr fun n ↦ by rw [forwardConvexComb_comp, forwardConvexComb_eval_eq]
  · filter_upwards [hae_g] with y hy
    exact hy.congr fun n ↦ by rw [forwardConvexComb_comp]

/-! ### Oscillation-smoothing and `L¹`-unboundedness sharpness witnesses -/

/-- Bounded nonnegative oscillating sequence `f_n(x) = (1 + (-1)^n) max(x, 0)` on `ℝ`. -/
def oscillatingUnitIntervalSeq (n : ℕ) (x : ℝ) : ℝ := (1 + (-1 : ℝ) ^ n) * max x 0

/-- Explicit definitional formula for `MeasureTheory.oscillatingUnitIntervalSeq`. -/
lemma oscillatingUnitIntervalSeq_def (n : ℕ) (x : ℝ) :
    oscillatingUnitIntervalSeq n x = (1 + (-1 : ℝ) ^ n) * max x 0 := by rfl

private lemma neg_one_pow_bounds (n : ℕ) : -1 ≤ (-1 : ℝ) ^ n ∧ (-1 : ℝ) ^ n ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp [pow_add, pow_mul]

/-- `MeasureTheory.oscillatingUnitIntervalSeq` is nonnegative everywhere. -/
theorem oscillatingUnitIntervalSeq_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ oscillatingUnitIntervalSeq n x := by
  rw [oscillatingUnitIntervalSeq_def]
  exact mul_nonneg (by linarith [(neg_one_pow_bounds n).1]) (le_max_right x 0)

/-- `MeasureTheory.oscillatingUnitIntervalSeq n` is continuous on `ℝ`. -/
theorem continuous_oscillatingUnitIntervalSeq (n : ℕ) :
    Continuous (oscillatingUnitIntervalSeq n) :=
  continuous_const.mul (continuous_id.max continuous_const)

/-- `oscillatingUnitIntervalSeq n` is integrable on `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem integrable_oscillatingUnitIntervalSeq (n : ℕ) :
    Integrable (oscillatingUnitIntervalSeq n) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine (integrable_const (2 : ℝ)).mono'
    (continuous_oscillatingUnitIntervalSeq n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (oscillatingUnitIntervalSeq_nonneg n x), oscillatingUnitIntervalSeq_def,
    max_eq_left hx.1]
  nlinarith [(neg_one_pow_bounds n).2, hx.1, hx.2]

/-- Uniform `L¹` bound `∫ |oscillatingUnitIntervalSeq n| ≤ 2` on `Set.Icc (0 : ℝ) 1`. -/
theorem integral_abs_oscillatingUnitIntervalSeq_le (n : ℕ) :
    ∫ x, |oscillatingUnitIntervalSeq n x| ∂volume.restrict (Set.Icc (0 : ℝ) 1) ≤ 2 := by
  have hle : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), |oscillatingUnitIntervalSeq n x| ≤ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [abs_of_nonneg (oscillatingUnitIntervalSeq_nonneg n x), oscillatingUnitIntervalSeq_def,
      max_eq_left hx.1]
    nlinarith [(neg_one_pow_bounds n).2, hx.1, hx.2]
  refine (integral_mono_ae (integrable_oscillatingUnitIntervalSeq n).abs
    (integrable_const 2) hle).trans_eq ?_
  simp [Real.volume_real_Icc_of_le (zero_le_one' ℝ)]

/-- `oscillatingUnitIntervalSeq` fails to converge in `ℝ` at every `x > 0`. -/
theorem not_tendsto_oscillatingUnitIntervalSeq_of_pos {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ¬ Tendsto (fun n ↦ oscillatingUnitIntervalSeq n x) atTop (𝓝 r) := by
  intro h
  have heven : Tendsto (fun k : ℕ ↦ oscillatingUnitIntervalSeq (2 * k) x) atTop (𝓝 r) :=
    h.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hodd : Tendsto (fun k : ℕ ↦ oscillatingUnitIntervalSeq (2 * k + 1) x) atTop (𝓝 r) :=
    h.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have heven_eq : (fun k : ℕ ↦ oscillatingUnitIntervalSeq (2 * k) x) = fun _ ↦ 2 * x := by
    ext k; simp only [oscillatingUnitIntervalSeq_def, pow_mul, max_eq_left hx.le]; norm_num
  have hodd_eq : (fun k : ℕ ↦ oscillatingUnitIntervalSeq (2 * k + 1) x) = fun _ ↦ 0 := by
    ext k; simp only [oscillatingUnitIntervalSeq_def, pow_add, pow_one, pow_mul, max_eq_left hx.le]
    norm_num
  rw [heven_eq] at heven; rw [hodd_eq] at hodd
  have hr1 : r = 2 * x := tendsto_nhds_unique heven tendsto_const_nhds
  have hr2 : r = 0 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

/-- `oscillatingUnitIntervalSeq` fails to converge a.e. on `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem not_ae_exists_tendsto_oscillatingUnitIntervalSeq :
    ¬ ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ∃ r : ℝ, Tendsto (fun n ↦ oscillatingUnitIntervalSeq n x) atTop (𝓝 r) := by
  intro hae
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆
      {x : ℝ | ∃ r : ℝ, Tendsto (fun n ↦ oscillatingUnitIntervalSeq n x) atTop (𝓝 r)}ᶜ := by
    rintro x ⟨hx0, -⟩ ⟨r, hr⟩
    exact not_tendsto_oscillatingUnitIntervalSeq_of_pos hx0 r hr
  have h0 := measure_mono_null hIoo_sub (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo] at h0
  norm_num at h0

/-- The adjacent two-point average `s n = {0, 1}`, `w n i = 1 / 2` is a valid weight sequence. -/
theorem isForwardConvexWeightSeq_pair_half :
    IsForwardConvexWeightSeq (fun _ ↦ {0, 1}) (fun _ _ ↦ 1 / 2) :=
  ⟨fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Adjacent pair averaging eliminates the oscillation of `oscillatingUnitIntervalSeq`. -/
theorem forwardConvexComb_pair_half_oscillatingUnitIntervalSeq (n : ℕ) (x : ℝ) :
    forwardConvexComb (fun _ ↦ {0, 1}) (fun _ _ ↦ 1 / 2) oscillatingUnitIntervalSeq n x =
      max x 0 := by
  rw [forwardConvexComb_apply, Finset.sum_pair zero_ne_one]
  simp only [smul_eq_mul, add_zero, oscillatingUnitIntervalSeq_def, pow_add, pow_one]; ring

/-- Adjacent forward convex combinations of `oscillatingUnitIntervalSeq` converge on `[0, 1]`. -/
theorem tendsto_forwardConvexComb_pair_half_oscillatingUnitIntervalSeq {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ forwardConvexComb (fun _ ↦ {0, 1}) (fun _ _ ↦ 1 / 2)
      oscillatingUnitIntervalSeq n x) atTop (𝓝 x) := by
  simp only [forwardConvexComb_pair_half_oscillatingUnitIntervalSeq, max_eq_left hx.1]
  exact tendsto_const_nhds

/-- Every forward convex combination of `f n x = (n : ℝ)` is bounded below by `(n : ℝ)`. -/
theorem natCast_le_forwardConvexComb_natCast {α : Type*}
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w) (n : ℕ) (x : α) :
    (n : ℝ) ≤ forwardConvexComb s w (fun k (_ : α) ↦ (k : ℝ)) n x := by
  calc (n : ℝ) = ∑ i ∈ s n, w n i * (n : ℝ) := by rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul]
    _ ≤ forwardConvexComb s w (fun k (_ : α) ↦ (k : ℝ)) n x := by
          rw [forwardConvexComb_apply]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right n i)) (hw.nonneg hi)

/-- Every forward convex combination of `f n x = (n : ℝ)` diverges to `⊤ : EReal` everywhere. -/
theorem tendsto_ereal_forwardConvexComb_natCast_top {α : Type*}
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w) (x : α) :
    Tendsto (fun n ↦ (forwardConvexComb s w (fun k (_ : α) ↦ (k : ℝ)) n x : EReal))
      atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro M
  refine eventually_atTop.mpr ⟨Nat.ceil (max M 0) + 1, fun n hn ↦ EReal.coe_lt_coe_iff.mpr ?_⟩
  have h3 : ((Nat.ceil (max M 0) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  push_cast at h3
  linarith [le_max_left M 0, Nat.le_ceil (max M 0), h3, natCast_le_forwardConvexComb_natCast hw n x]

/-- Sharpness of `L¹`-boundedness: `f n x = (n : ℝ)` has no real-convergent forward convex
combination at any point. -/
theorem not_tendsto_forwardConvexComb_natCast {α : Type*}
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (hw : IsForwardConvexWeightSeq s w) (x : α) (r : ℝ) :
    ¬ Tendsto (fun n ↦ forwardConvexComb s w (fun k (_ : α) ↦ (k : ℝ)) n x) atTop (𝓝 r) :=
  fun h ↦ EReal.coe_ne_top r (tendsto_nhds_unique (EReal.tendsto_coe.mpr h)
    (tendsto_ereal_forwardConvexComb_natCast_top hw x))

/-- On any probability space `(α, μ)`, `f n x = (n : ℝ)` violates uniform `L¹(μ)`-boundedness. -/
theorem not_bdd_l1_natCast_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ∫ _ : α, |(n : ℝ)| ∂μ ≤ C := by
  rintro ⟨C, hC⟩
  let n : ℕ := Nat.ceil (max C 0) + 1
  have hn := hC n
  have hprob : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [integral_const, hprob, one_smul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hn
  have h3 : (n : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [n]
  linarith [le_max_left C 0, Nat.le_ceil (max C 0), h3]

/-- On any probability space `(α, μ)`, `f n x = (n : ℝ)` has no `μ`-a.e. real-convergent forward
convex combination. -/
theorem not_ae_exists_tendsto_forwardConvexComb_natCast {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (hw : IsForwardConvexWeightSeq s w) :
    ¬ ∀ᵐ x ∂μ, ∃ r : ℝ,
      Tendsto (fun n ↦ forwardConvexComb s w (fun k (_ : α) ↦ (k : ℝ)) n x) atTop (𝓝 r) := by
  intro hae
  have hbot : ∀ᵐ x ∂μ, False := by
    filter_upwards [hae] with x ⟨r, hr⟩ using not_tendsto_forwardConvexComb_natCast s w hw x r hr
  have h0 : μ Set.univ = 0 := by simpa using ae_iff.mp hbot
  rw [measure_univ] at h0; exact one_ne_zero h0

end MeasureTheory
