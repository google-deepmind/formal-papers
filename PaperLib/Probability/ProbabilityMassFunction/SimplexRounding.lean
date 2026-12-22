module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Simplex Grid Rounding, Pooled Mediant Interpolation, and Total Variation Discretization

This module formalizes lower and upper mediant inequalities over linearly ordered fields,
$\delta$-grid probability distributions (`ProbabilityTheory.IsGridProbDist`) on finite types,
simplex grid rounding of probability distributions (`ProbabilityTheory.roundProbDist`) and
probability mass functions (`ProbabilityTheory.roundPMF`) to multiples of $1 / N$ within uniform
coordinate error $1 / N$, pooled $(N_1 + N_2)$-grid mediant interpolation
(`ProbabilityTheory.pooledRoundProbDist`), normalized discrete total variation distance
(`ProbabilityTheory.finTvDist`) bridged to `MeasureTheory.tvDist` via
`TauCeti.MeasureTheory.Measure.TotalVariation.Countable`, and discretized $(1 / K)$-grid bucketing
error bounds (`ProbabilityTheory.priorGridBucket`).

## Main declarations

- `div_le_mediant`, `mediant_le_div`: lower and upper mediant inequalities over linearly ordered
  fields.
- `ProbabilityTheory.IsGridProbDist`, `ProbabilityTheory.roundRemainderSet`,
  `ProbabilityTheory.roundCounts`, `ProbabilityTheory.roundProbDist`,
  `ProbabilityTheory.roundPMF`, `ProbabilityTheory.pooledRoundProbDist`: $\delta$-grid probability
  distributions, simplex grid rounding, `PMF` rounding, and pooled $(N_1 + N_2)$-grid
  distributions.
- `ProbabilityTheory.sum_roundCounts`, `ProbabilityTheory.abs_roundCounts_sub_mul_le_one`,
  `ProbabilityTheory.isProbDist_roundProbDist`, `ProbabilityTheory.isGridProbDist_roundProbDist`,
  `ProbabilityTheory.abs_roundProbDist_sub_le`,
  `ProbabilityTheory.isGridProbDist_pooledRoundProbDist`,
  `ProbabilityTheory.roundProbDist_le_pooledRoundProbDist`,
  `ProbabilityTheory.pooledRoundProbDist_le_roundProbDist`: validity, uniform entrywise accuracy,
  and pooled mediant interpolation bounds.
- `ProbabilityTheory.finTvDist`, `PMF.tvDist_toMeasure_eq_two_mul_finTvDist`,
  `ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist`: normalized discrete total variation
  distance on finite spaces and its exact factor-of-$2$ bridge to `MeasureTheory.tvDist`.
- `ProbabilityTheory.priorGridBucket`, `ProbabilityTheory.finTvDist_roundProbDist_le`,
  `ProbabilityTheory.tvDist_toMeasure_roundPMF_le`,
  `ProbabilityTheory.finTvDist_le_of_priorGridBucket_eq`: discretized $(1 / K)$-grid count buckets
  and total variation discretization bounds.

## References

* Noel Teku, Sudarshan Adiga, Ravi Tandon, *Latency-Distortion Tradeoffs in Communicating
  Classification Results over Noisy Channels*, arXiv:2404.14586 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal

section MediantInequality

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Lower mediant inequality: for elements $a, b, c, d$ of a linearly ordered field $K$ with
$0 < b$, $0 < d$, and $a / b \le c / d$, one has $a / b \le (a + c) / (b + d)$. -/
lemma div_le_mediant {a b c d : K} (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) :
    a / b ≤ (a + c) / (b + d) := by
  have hbd : 0 < b + d := add_pos hb hd
  rw [div_le_div_iff₀ hb hbd]
  have h1 : a * d ≤ c * b := (div_le_div_iff₀ hb hd).mp h
  calc
    a * (b + d) = a * b + a * d := mul_add a b d
    _ ≤ a * b + c * b := add_le_add_right h1 (a * b)
    _ = (a + c) * b := (add_mul a c b).symm

/-- Upper mediant inequality: for elements $a, b, c, d$ of a linearly ordered field $K$ with
$0 < b$, $0 < d$, and $a / b \le c / d$, one has $(a + c) / (b + d) \le c / d$. -/
lemma mediant_le_div {a b c d : K} (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) :
    (a + c) / (b + d) ≤ c / d := by
  have hbd : 0 < b + d := add_pos hb hd
  rw [div_le_div_iff₀ hbd hd]
  have h1 : a * d ≤ c * b := (div_le_div_iff₀ hb hd).mp h
  calc
    (a + c) * d = a * d + c * d := add_mul a c d
    _ ≤ c * b + c * d := add_le_add_left h1 (c * d)
    _ = c * (b + d) := (mul_add c b d).symm

end MediantInequality

namespace ProbabilityTheory

section SimplexGridRounding

variable {S : Type*} [Fintype S]

/-- A function $p : S \to \mathbb{R}$ on a finite type $S$ is a $\delta$-grid probability
distribution if it is a probability distribution on $S$ and every entry $p(s)$ is a
natural-number multiple of $\delta$. -/
def IsGridProbDist (δ : ℝ) (p : S → ℝ) : Prop :=
  IsProbDist p ∧ ∀ s : S, ∃ k : ℕ, p s = (k : ℝ) * δ

/-- Unfolding formula for `ProbabilityTheory.IsGridProbDist`. -/
lemma isGridProbDist_def (δ : ℝ) (p : S → ℝ) :
    IsGridProbDist δ p = (IsProbDist p ∧ ∀ s : S, ∃ k : ℕ, p s = (k : ℝ) * δ) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsGridProbDist` as a probability distribution whose
entries are natural-number multiples of $\delta$. -/
@[simp, grind =]
lemma isGridProbDist_iff {δ : ℝ} {p : S → ℝ} :
    IsGridProbDist δ p ↔ IsProbDist p ∧ ∀ s : S, ∃ k : ℕ, p s = (k : ℝ) * δ :=
  Iff.rfl

/-- Every $\delta$-grid probability distribution on a finite type $S$ is a probability
distribution on $S$. -/
lemma IsGridProbDist.isProbDist {δ : ℝ} {p : S → ℝ} (hp : IsGridProbDist δ p) :
    IsProbDist p :=
  hp.1

/-- Every entry of a $\delta$-grid probability distribution on a finite type $S$ is a
natural-number multiple of $\delta$. -/
lemma IsGridProbDist.exists_nat_mul {δ : ℝ} {p : S → ℝ} (hp : IsGridProbDist δ p) (s : S) :
    ∃ k : ℕ, p s = (k : ℝ) * δ :=
  hp.2 s

/-- Precomposing a $\delta$-grid probability distribution on a finite type $S$ with an equivalence
$e : T \simeq S$ yields a $\delta$-grid probability distribution on $T$. -/
lemma IsGridProbDist.comp_equiv {T : Type*} [Fintype T] {δ : ℝ} {p : S → ℝ}
    (hp : IsGridProbDist δ p) (e : T ≃ S) : IsGridProbDist δ (p ∘ e) :=
  ⟨hp.isProbDist.comp_equiv e, fun t ↦ hp.exists_nat_mul (e t)⟩

/-- For any equivalence $e : T \simeq S$ between finite types, $p \circ e$ is a $\delta$-grid
probability distribution on $T$ if and only if $p$ is a $\delta$-grid probability distribution on
$S$. -/
lemma isGridProbDist_comp_equiv_iff {T : Type*} [Fintype T] {δ : ℝ} {p : S → ℝ} (e : T ≃ S) :
    IsGridProbDist δ (p ∘ e) ↔ IsGridProbDist δ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  have h' := h.comp_equiv e.symm
  convert h' using 1
  ext s
  simp

/-- On any finite type $S$ and for any step size $\delta \in \mathbb{R}$, the identically zero
function $0 : S \to \mathbb{R}$ is not a $\delta$-grid probability distribution. -/
lemma not_isGridProbDist_zero (δ : ℝ) : ¬ IsGridProbDist δ (0 : S → ℝ) :=
  fun h ↦ not_isProbDist_zero h.isProbDist

/-- For any probability distribution $p$ on a finite type $S$ and $N \in \mathbb{N}$, the sum of
the floored scaled probabilities $\sum_{s \in S} \lfloor N p(s) \rfloor$ is at most $N$. -/
lemma sum_floor_mul_le (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    (∑ s : S, ⌊(N : ℝ) * p s⌋₊) ≤ N := by
  have hcast : ((∑ s : S, ⌊(N : ℝ) * p s⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc
      (∑ s : S, (⌊(N : ℝ) * p s⌋₊ : ℝ)) ≤ ∑ s : S, (N : ℝ) * p s := by
        gcongr with s
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hp.nonneg s))
      _ = (N : ℝ) * ∑ s : S, p s := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) := by rw [hp.sum_eq_one, mul_one]
  exact Nat.cast_le.mp hcast

/-- For any probability distribution $p$ on a finite type $S$ and $N \in \mathbb{N}$, the rounding
deficit $N - \sum_{s \in S} \lfloor N p(s) \rfloor$ does not exceed $|S|$. -/
lemma sub_sum_floor_mul_le_card (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    N - (∑ s : S, ⌊(N : ℝ) * p s⌋₊) ≤ Fintype.card S := by
  have hle := sum_floor_mul_le N hp
  have hcast :
      ((N - ∑ s : S, ⌊(N : ℝ) * p s⌋₊ : ℕ) : ℝ) ≤ (Fintype.card S : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_sum]
    have hdiff :
        (N : ℝ) - ∑ s : S, (⌊(N : ℝ) * p s⌋₊ : ℝ) =
          ∑ s : S, ((N : ℝ) * p s - (⌊(N : ℝ) * p s⌋₊ : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
    rw [hdiff]
    calc
      (∑ s : S, ((N : ℝ) * p s - (⌊(N : ℝ) * p s⌋₊ : ℝ))) ≤ ∑ _ : S, (1 : ℝ) := by
        gcongr with s
        linarith [Nat.lt_floor_add_one ((N : ℝ) * p s)]
      _ = (Fintype.card S : ℝ) := by simp
  exact Nat.cast_le.mp hcast

/-- For any probability distribution $p$ on a finite type $S$ and $N \in \mathbb{N}$, there exists
a subset $U \subseteq S$ of cardinality equal to the rounding deficit
$N - \sum_{s \in S} \lfloor N p(s) \rfloor$. -/
lemma exists_roundRemainderSet (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    ∃ U : Finset S, U.card = N - ∑ s : S, ⌊(N : ℝ) * p s⌋₊ := by
  have hcard : N - (∑ s : S, ⌊(N : ℝ) * p s⌋₊) ≤ (Finset.univ : Finset S).card := by
    simpa using sub_sum_floor_mul_le_card N hp
  obtain ⟨U, _, hU⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨U, hU⟩

/-- A chosen subset $U_{N, p} \subseteq S$ of cardinality
$N - \sum_{s \in S} \lfloor N p(s) \rfloor$ receiving the $+1$ remainder adjustment when rounding
a probability distribution $p$ on $S$ to multiples of $1 / N$. -/
noncomputable def roundRemainderSet (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) : Finset S :=
  (exists_roundRemainderSet N hp).choose

/-- Unfolding formula for `ProbabilityTheory.roundRemainderSet`. -/
lemma roundRemainderSet_def (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    roundRemainderSet N hp = (exists_roundRemainderSet N hp).choose :=
  rfl

/-- The cardinality of the remainder subset $U_{N, p} \subseteq S$ equals the rounding deficit
$N - \sum_{s \in S} \lfloor N p(s) \rfloor$. -/
lemma card_roundRemainderSet (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    (roundRemainderSet N hp).card = N - ∑ s : S, ⌊(N : ℝ) * p s⌋₊ :=
  (exists_roundRemainderSet N hp).choose_spec

/-- The rounded integer numerators $k_{N, p}(s) \in \mathbb{N}$ of a probability distribution $p$
on a finite type $S$ at grid resolution $N$, defined by adding the indicator of the remainder
subset $U_{N, p}$ to $\lfloor N p(s) \rfloor$. -/
noncomputable def roundCounts (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) (s : S) : ℕ :=
  ⌊(N : ℝ) * p s⌋₊ + (roundRemainderSet N hp : Set S).indicator 1 s

/-- Unfolding formula for `ProbabilityTheory.roundCounts`. -/
lemma roundCounts_def (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    roundCounts N hp s = ⌊(N : ℝ) * p s⌋₊ + (roundRemainderSet N hp : Set S).indicator 1 s :=
  rfl

/-- On the remainder subset $U_{N, p}$, the rounded numerator $k_{N, p}(s)$ equals
$\lfloor N p(s) \rfloor + 1$. -/
lemma roundCounts_of_mem {N : ℕ} {p : S → ℝ} {hp : IsProbDist p} {s : S}
    (hs : s ∈ roundRemainderSet N hp) :
    roundCounts N hp s = ⌊(N : ℝ) * p s⌋₊ + 1 := by
  rw [roundCounts_def, Set.indicator_of_mem (Finset.mem_coe.mpr hs), Pi.one_apply]

/-- Outside the remainder subset $U_{N, p}$, the rounded numerator $k_{N, p}(s)$ equals
$\lfloor N p(s) \rfloor$. -/
lemma roundCounts_of_notMem {N : ℕ} {p : S → ℝ} {hp : IsProbDist p} {s : S}
    (hs : s ∉ roundRemainderSet N hp) :
    roundCounts N hp s = ⌊(N : ℝ) * p s⌋₊ := by
  rw [roundCounts_def, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hs), add_zero]

/-- For any probability distribution $p$ on a finite type $S$, resolution $N \in \mathbb{N}$, and
subset $U \subseteq S$ of cardinality $N - \sum_{s \in S} \lfloor N p(s) \rfloor$, the adjusted
integer numerators $\lfloor N p(s) \rfloor + \mathbf{1}_U(s)$ sum to $N$ over $s \in S$. -/
lemma sum_floor_add_indicator_eq (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) {U : Finset S}
    (hU : U.card = N - ∑ s : S, ⌊(N : ℝ) * p s⌋₊) :
    ∑ s : S, (⌊(N : ℝ) * p s⌋₊ + (U : Set S).indicator (1 : S → ℕ) s) = N := by
  classical
  rw [Finset.sum_add_distrib]
  have hcard : ∑ s : S, (U : Set S).indicator (1 : S → ℕ) s = U.card := by
    simp [Set.indicator_apply]
  rw [hcard, hU]
  exact Nat.add_sub_of_le (sum_floor_mul_le N hp)

/-- For any probability distribution $p$ on a finite type $S$, resolution $N \in \mathbb{N}$, and
subset $U \subseteq S$ of cardinality $N - \sum_{s \in S} \lfloor N p(s) \rfloor$, every adjusted
integer numerator $\lfloor N p(s) \rfloor + \mathbf{1}_U(s)$ is at most $N$. -/
lemma floor_add_indicator_le (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) {U : Finset S}
    (hU : U.card = N - ∑ s : S, ⌊(N : ℝ) * p s⌋₊) (s : S) :
    ⌊(N : ℝ) * p s⌋₊ + (U : Set S).indicator (1 : S → ℕ) s ≤ N :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans_eq
    (sum_floor_add_indicator_eq N hp hU)

/-- For any probability distribution $p$ on a finite type $S$, resolution $N \in \mathbb{N}$, and
arbitrary subset $U \subseteq S$, every adjusted integer numerator
$\lfloor N p(s) \rfloor + \mathbf{1}_U(s)$ lies within $1$ of $N p(s)$. -/
lemma abs_floor_add_indicator_sub_mul_le_one (N : ℕ) {p : S → ℝ} (hp : IsProbDist p)
    (U : Finset S) (s : S) :
    |((⌊(N : ℝ) * p s⌋₊ + (U : Set S).indicator (1 : S → ℕ) s : ℕ) : ℝ) - (N : ℝ) * p s| ≤ 1 := by
  have hlo : (⌊(N : ℝ) * p s⌋₊ : ℝ) ≤ (N : ℝ) * p s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hp.nonneg s))
  have hhi : (N : ℝ) * p s < (⌊(N : ℝ) * p s⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one ((N : ℝ) * p s)
  by_cases hs : s ∈ U
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hs), Pi.one_apply, Nat.cast_add, Nat.cast_one,
      abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hs), add_zero, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩

/-- For any probability distribution $p$ on a finite type $S$ and $N \in \mathbb{N}$, the rounded
integer numerators $k_{N, p}(s)$ sum to $N$ over $s \in S$. -/
lemma sum_roundCounts (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    ∑ s : S, roundCounts N hp s = N :=
  sum_floor_add_indicator_eq N hp (card_roundRemainderSet N hp)

/-- For any probability distribution $p$ on a finite type $S$ and $N \in \mathbb{N}$, every
rounded integer numerator satisfies $k_{N, p}(s) \le N$. -/
lemma roundCounts_le (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    roundCounts N hp s ≤ N :=
  floor_add_indicator_le N hp (card_roundRemainderSet N hp) s

/-- Every rounded integer numerator $k_{N, p}(s)$ of a probability distribution $p$ on a finite
type $S$ is within $1$ of the exact scaled value $N p(s)$. -/
lemma abs_roundCounts_sub_mul_le_one (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    |(roundCounts N hp s : ℝ) - (N : ℝ) * p s| ≤ 1 :=
  abs_floor_add_indicator_sub_mul_le_one N hp (roundRemainderSet N hp) s

/-- The $(1 / N)$-grid probability distribution $\hat{p}_N(s) = k_{N, p}(s) \cdot (1 / N)$ obtained
by rounding a probability distribution $p : S \to \mathbb{R}$ at resolution $N \in \mathbb{N}$. -/
noncomputable def roundProbDist (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) (s : S) : ℝ :=
  (roundCounts N hp s : ℝ) * (1 / (N : ℝ))

/-- Unfolding formula for `ProbabilityTheory.roundProbDist`. -/
lemma roundProbDist_def (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) :
    roundProbDist N hp = fun s ↦ (roundCounts N hp s : ℝ) * (1 / (N : ℝ)) :=
  rfl

/-- At each $s \in S$, the rounded grid distribution $\hat{p}_N(s)$ equals
$k_{N, p}(s) \cdot (1 / N)$. -/
@[simp, grind =]
lemma roundProbDist_apply (N : ℕ) {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    roundProbDist N hp s = (roundCounts N hp s : ℝ) * (1 / (N : ℝ)) :=
  rfl

/-- For $N > 0$ and any probability distribution $p$ on a finite type $S$, the rounded distribution
$\hat{p}_N$ is a valid probability distribution on $S$. -/
lemma isProbDist_roundProbDist {N : ℕ} (hN : 0 < N) {p : S → ℝ} (hp : IsProbDist p) :
    IsProbDist (roundProbDist N hp) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine isProbDist_iff.mpr ⟨fun s ↦
    mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hNpos.le), ?_⟩
  simp_rw [roundProbDist_apply, ← Finset.sum_mul, ← Nat.cast_sum, sum_roundCounts N hp]
  exact mul_one_div_cancel (ne_of_gt hNpos)

/-- For $N > 0$ and any probability distribution $p$ on a finite type $S$, the rounded distribution
$\hat{p}_N$ is a $(1 / N)$-grid probability distribution on $S$. -/
lemma isGridProbDist_roundProbDist {N : ℕ} (hN : 0 < N) {p : S → ℝ} (hp : IsProbDist p) :
    IsGridProbDist (1 / (N : ℝ)) (roundProbDist N hp) :=
  ⟨isProbDist_roundProbDist hN hp, fun s ↦ ⟨roundCounts N hp s, rfl⟩⟩

/-- For $N > 0$ and any probability distribution $p$ on a finite type $S$, every entry of the
rounded distribution $\hat{p}_N(s)$ differs from $p(s)$ by at most $1 / N$. -/
lemma abs_roundProbDist_sub_le {N : ℕ} (hN : 0 < N) {p : S → ℝ} (hp : IsProbDist p) (s : S) :
    |roundProbDist N hp s - p s| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrew :
      roundProbDist N hp s - p s =
        ((roundCounts N hp s : ℝ) - (N : ℝ) * p s) * (1 / (N : ℝ)) := by
    rw [roundProbDist_apply]
    field_simp
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  simpa using mul_le_mul_of_nonneg_right
    (abs_roundCounts_sub_mul_le_one N hp s) (one_div_nonneg.mpr hNpos.le)

/-- The rounded $(1 / N)$-grid probability mass function on a finite type $S$ associated to a
probability mass function $P$ on $S$ at positive resolution $N > 0$. -/
noncomputable def roundPMF {N : ℕ} (hN : 0 < N) (P : PMF S) : PMF S :=
  (isProbDist_roundProbDist hN P.isProbDist_toProbDist).toPMF

/-- Unfolding formula for `ProbabilityTheory.roundPMF`. -/
lemma roundPMF_def {N : ℕ} (hN : 0 < N) (P : PMF S) :
    roundPMF hN P = (isProbDist_roundProbDist hN P.isProbDist_toProbDist).toPMF :=
  rfl

/-- At each $s \in S$, the rounded probability mass function evaluates to
$\mathrm{ofReal}(\widehat{(P.\mathrm{toProbDist})}_N(s))$. -/
@[simp, grind =]
lemma roundPMF_apply {N : ℕ} (hN : 0 < N) (P : PMF S) (s : S) :
    roundPMF hN P s = ENNReal.ofReal (roundProbDist N P.isProbDist_toProbDist s) :=
  (isProbDist_roundProbDist hN P.isProbDist_toProbDist).toPMF_apply s

/-- The real-valued probability distribution of the rounded probability mass function coincides
with the rounded grid distribution of $P.\mathrm{toProbDist}$. -/
@[simp, grind =]
lemma toProbDist_roundPMF {N : ℕ} (hN : 0 < N) (P : PMF S) :
    (roundPMF hN P).toProbDist = roundProbDist N P.isProbDist_toProbDist :=
  (isProbDist_roundProbDist hN P.isProbDist_toProbDist).toProbDist_toPMF

/-- For $N > 0$ and any probability mass function $P$ on a finite type $S$, the real-valued
probabilities of the rounded probability mass function form a $(1 / N)$-grid probability
distribution on $S$. -/
lemma isGridProbDist_toProbDist_roundPMF {N : ℕ} (hN : 0 < N) (P : PMF S) :
    IsGridProbDist (1 / (N : ℝ)) (roundPMF hN P).toProbDist := by
  rw [toProbDist_roundPMF]
  exact isGridProbDist_roundProbDist hN P.isProbDist_toProbDist

/-- For $N > 0$ and any probability mass function $P$ on a finite type $S$, every real probability
of the rounded probability mass function is within $1 / N$ of $(P(s)).\mathrm{toReal}$. -/
lemma abs_toProbDist_roundPMF_sub_le {N : ℕ} (hN : 0 < N) (P : PMF S) (s : S) :
    |(roundPMF hN P).toProbDist s - P.toProbDist s| ≤ 1 / (N : ℝ) := by
  rw [toProbDist_roundPMF]
  exact abs_roundProbDist_sub_le hN P.isProbDist_toProbDist s

/-- The pooled rounded grid distribution
$\hat{p}_{N_1, N_2}(s) = (k_{N_1, p}(s) + k_{N_2, q}(s)) \cdot (1 / (N_1 + N_2))$ combining the
rounded numerators of probability distributions $p, q$ on $S$ at resolutions $N_1, N_2$. -/
noncomputable def pooledRoundProbDist (N₁ N₂ : ℕ) {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (s : S) : ℝ :=
  ((roundCounts N₁ hp s + roundCounts N₂ hq s : ℕ) : ℝ) * (1 / ((N₁ + N₂ : ℕ) : ℝ))

/-- Unfolding formula for `ProbabilityTheory.pooledRoundProbDist`. -/
lemma pooledRoundProbDist_def (N₁ N₂ : ℕ) {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    pooledRoundProbDist N₁ N₂ hp hq =
      fun s ↦ ((roundCounts N₁ hp s + roundCounts N₂ hq s : ℕ) : ℝ) * (1 / ((N₁ + N₂ : ℕ) : ℝ)) :=
  rfl

/-- At each $s \in S$, the pooled rounded grid distribution evaluates to
$(k_{N_1, p}(s) + k_{N_2, q}(s)) \cdot (1 / (N_1 + N_2))$. -/
@[simp, grind =]
lemma pooledRoundProbDist_apply (N₁ N₂ : ℕ) {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (s : S) :
    pooledRoundProbDist N₁ N₂ hp hq s =
      ((roundCounts N₁ hp s + roundCounts N₂ hq s : ℕ) : ℝ) * (1 / ((N₁ + N₂ : ℕ) : ℝ)) :=
  rfl

/-- Whenever $N_1 + N_2 > 0$, the pooled rounded distribution of two probability distributions
$p, q$ on $S$ is a probability distribution on $S$. -/
lemma isProbDist_pooledRoundProbDist {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    IsProbDist (pooledRoundProbDist N₁ N₂ hp hq) := by
  have hsum_pos : (0 : ℝ) < ((N₁ + N₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  refine isProbDist_iff.mpr ⟨fun s ↦
    mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hsum_pos.le), ?_⟩
  simp_rw [pooledRoundProbDist_apply, ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_add_distrib,
    sum_roundCounts N₁ hp, sum_roundCounts N₂ hq]
  exact mul_one_div_cancel (ne_of_gt hsum_pos)

/-- Whenever $N_1 + N_2 > 0$, the pooled rounded distribution is a $(1 / (N_1 + N_2))$-grid
probability distribution on $S$. -/
lemma isGridProbDist_pooledRoundProbDist {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂)
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    IsGridProbDist (1 / ((N₁ + N₂ : ℕ) : ℝ)) (pooledRoundProbDist N₁ N₂ hp hq) :=
  ⟨isProbDist_pooledRoundProbDist hN hp hq,
    fun s ↦ ⟨roundCounts N₁ hp s + roundCounts N₂ hq s, rfl⟩⟩

private lemma div_le_div_of_roundProbDist_le {N₁ N₂ : ℕ} {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {s : S}
    (hle : roundProbDist N₁ hp s ≤ roundProbDist N₂ hq s) :
    (roundCounts N₁ hp s : ℝ) / (N₁ : ℝ) ≤ (roundCounts N₂ hq s : ℝ) / (N₂ : ℝ) := by
  rwa [roundProbDist_apply, roundProbDist_apply, ← div_eq_mul_one_div,
    ← div_eq_mul_one_div] at hle

/-- Lower mediant bound for pooled rounded grid distributions: if $N_1 > 0$, $N_2 > 0$, and
$\hat{p}_{N_1}(s) \le \hat{q}_{N_2}(s)$, then $\hat{p}_{N_1}(s) \le \hat{p}_{N_1, N_2}(s)$. -/
lemma roundProbDist_le_pooledRoundProbDist {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) {s : S}
    (hle : roundProbDist N₁ hp s ≤ roundProbDist N₂ hq s) :
    roundProbDist N₁ hp s ≤ pooledRoundProbDist N₁ N₂ hp hq s := by
  have hmed := div_le_mediant (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₂)
    (div_le_div_of_roundProbDist_le hp hq hle)
  rwa [roundProbDist_apply, pooledRoundProbDist_apply, Nat.cast_add, Nat.cast_add,
    ← div_eq_mul_one_div, ← div_eq_mul_one_div]

/-- Upper mediant bound for pooled rounded grid distributions: if $N_1 > 0$, $N_2 > 0$, and
$\hat{p}_{N_1}(s) \le \hat{q}_{N_2}(s)$, then $\hat{p}_{N_1, N_2}(s) \le \hat{q}_{N_2}(s)$. -/
lemma pooledRoundProbDist_le_roundProbDist {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) {s : S}
    (hle : roundProbDist N₁ hp s ≤ roundProbDist N₂ hq s) :
    pooledRoundProbDist N₁ N₂ hp hq s ≤ roundProbDist N₂ hq s := by
  have hmed := mediant_le_div (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₂)
    (div_le_div_of_roundProbDist_le hp hq hle)
  rwa [pooledRoundProbDist_apply, roundProbDist_apply, Nat.cast_add, Nat.cast_add,
    ← div_eq_mul_one_div, ← div_eq_mul_one_div]

end SimplexGridRounding

section GridWitnesses

/-- On the two-element type $\mathrm{Fin}\,2$, the uniform distribution assigning probability
$1 / 2$ to each element is a $(1 / 2)$-grid probability distribution. -/
lemma isGridProbDist_const_one_half :
    IsGridProbDist (1 / 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩, fun _ ↦ ⟨1, by norm_num⟩⟩

/-- The uniform binary prior $\theta^{(1 / 2)} = (1 / 2, 1 / 2)$ on $\mathrm{Fin}\,2$ is a
$(1 / 2)$-grid probability distribution. -/
lemma isGridProbDist_binaryPrior_one_half :
    IsGridProbDist (1 / 2) (binaryPrior (1 / 2)) := by
  have heq : binaryPrior (1 / 2) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext ω
    fin_cases ω
    · simp
    · simp only [Fin.mk_one, binaryPrior_one]
      norm_num
  rw [heq]
  exact isGridProbDist_const_one_half

/-- The binary prior $\theta^{(1 / 3)} = (1 / 3, 2 / 3)$ is a probability distribution on
$\mathrm{Fin}\,2$. -/
lemma isProbDist_binaryPrior_one_third :
    IsProbDist (binaryPrior (1 / 3)) :=
  isProbDist_binaryPrior (by norm_num) (by norm_num)

/-- The binary prior $\theta^{(1 / 3)} = (1 / 3, 2 / 3)$ on $\mathrm{Fin}\,2$ is not a
$(1 / 2)$-grid probability distribution. -/
lemma not_isGridProbDist_binaryPrior_one_third :
    ¬ IsGridProbDist (1 / 2) (binaryPrior (1 / 3)) := by
  rintro ⟨_, hmul⟩
  obtain ⟨k, hk⟩ := hmul 0
  rw [binaryPrior_zero] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · norm_num at hk
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    linarith

/-- Positive witness on $\mathrm{Fin}\,2$: there exists a $(1 / 2)$-grid probability distribution
on $\mathrm{Fin}\,2$. -/
lemma exists_isGridProbDist_fin_two :
    ∃ p : Fin 2 → ℝ, IsGridProbDist (1 / 2) p :=
  ⟨fun _ ↦ 1 / 2, isGridProbDist_const_one_half⟩

/-- Negative witness on $\mathrm{Fin}\,2$: there exists a probability distribution on
$\mathrm{Fin}\,2$ that is not a $(1 / 2)$-grid probability distribution. -/
lemma exists_not_isGridProbDist_fin_two :
    ∃ p : Fin 2 → ℝ, ¬ IsGridProbDist (1 / 2) p :=
  ⟨binaryPrior (1 / 3), not_isGridProbDist_binaryPrior_one_third⟩

/-- Nontrivial positive witness: there exists a finite nontrivial type carrying a $(1 / 2)$-grid
probability distribution. -/
lemma exists_nontrivial_isGridProbDist :
    ∃ (S : Type) (_ : Fintype S) (_ : Nontrivial S) (p : S → ℝ), IsGridProbDist (1 / 2) p :=
  ⟨Fin 2, inferInstance, inferInstance, fun _ ↦ 1 / 2, isGridProbDist_const_one_half⟩

/-- Nontrivial negative witness: there exists a finite nontrivial type carrying a real-valued
function that is not a $(1 / 2)$-grid probability distribution. -/
lemma exists_nontrivial_not_isGridProbDist :
    ∃ (S : Type) (_ : Fintype S) (_ : Nontrivial S) (p : S → ℝ), ¬ IsGridProbDist (1 / 2) p :=
  ⟨Fin 2, inferInstance, inferInstance, binaryPrior (1 / 3),
    not_isGridProbDist_binaryPrior_one_third⟩

end GridWitnesses

section TotalVariationAndPriorGrid

variable {Ω : Type*} [Fintype Ω]

/-- Normalized discrete total variation distance
$d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_{\omega \in \Omega} |p(\omega) - q(\omega)|$ between two
real-valued functions $p, q : \Omega \to \mathbb{R}$ on a finite state space $\Omega$. -/
noncomputable def finTvDist (p q : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω : Ω, |p ω - q ω|

/-- Unfolding formula for `ProbabilityTheory.finTvDist`. -/
lemma finTvDist_def :
    finTvDist (Ω := Ω) = fun p q ↦ (1 / 2 : ℝ) * ∑ ω : Ω, |p ω - q ω| :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.finTvDist`. -/
@[grind =]
lemma finTvDist_apply (p q : Ω → ℝ) :
    finTvDist p q = (1 / 2 : ℝ) * ∑ ω : Ω, |p ω - q ω| :=
  rfl

/-- Normalized discrete total variation distance is nonnegative. -/
lemma finTvDist_nonneg (p q : Ω → ℝ) : 0 ≤ finTvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun ω _ ↦ abs_nonneg (p ω - q ω))

/-- Normalized discrete total variation distance vanishes on the diagonal. -/
@[simp]
lemma finTvDist_self (p : Ω → ℝ) : finTvDist p p = 0 := by
  simp [finTvDist_apply]

/-- Normalized discrete total variation distance is symmetric. -/
lemma finTvDist_comm (p q : Ω → ℝ) : finTvDist p q = finTvDist q p := by
  simp_rw [finTvDist_apply, abs_sub_comm]

/-- Triangle inequality for normalized discrete total variation distance on a finite space. -/
lemma finTvDist_triangle (p q r : Ω → ℝ) :
    finTvDist p r ≤ finTvDist p q + finTvDist q r := by
  rw [finTvDist_apply, finTvDist_apply, finTvDist_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ω _ ↦ abs_sub_le (p ω) (q ω) (r ω)) (by norm_num)

/-- Normalized discrete total variation distance vanishes if and only if the two functions are
equal. -/
@[simp]
lemma finTvDist_eq_zero_iff {p q : Ω → ℝ} : finTvDist p q = 0 ↔ p = q := by
  rw [finTvDist_apply, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by simp [h])⟩
  rcases h with hhalf | hsum
  · norm_num at hhalf
  · ext ω
    have hω := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦ abs_nonneg (p ω' - q ω')).mp hsum
      ω (Finset.mem_univ ω)
    exact sub_eq_zero.mp (abs_eq_zero.mp hω)

/-- For functions $p, q : \Omega \to \mathbb{R}$ on a finite state space $\Omega$, if
$d_{\mathrm{TV}}(p, q) \le 0$, then $p = q$. -/
lemma eq_of_finTvDist_le_zero {p q : Ω → ℝ} (h : finTvDist p q ≤ 0) : p = q :=
  finTvDist_eq_zero_iff.mp (le_antisymm h (finTvDist_nonneg p q))

/-- On a finite measurable space with measurable singletons, Mathlib's total variation distance
`MeasureTheory.tvDist` between the measures of two `PMF`s equals twice the normalized discrete
total variation distance `ProbabilityTheory.finTvDist` between their real point-mass functions. -/
theorem _root_.PMF.tvDist_toMeasure_eq_two_mul_finTvDist
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P Q : PMF Ω) :
    MeasureTheory.tvDist P.toMeasure Q.toMeasure = 2 * finTvDist P.toProbDist Q.toProbDist := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, finTvDist_apply]
  have hreal (R : PMF Ω) (ω : Ω) : R.toMeasure.real {ω} = R.toProbDist ω := by
    rw [MeasureTheory.measureReal_def, R.toMeasure_apply_singleton ω (measurableSet_singleton ω),
      PMF.toProbDist_apply]
  simp_rw [hreal]
  ring

/-- On a finite measurable space with measurable singletons, the normalized discrete total
variation distance `ProbabilityTheory.finTvDist` between the real point-mass functions of two
`PMF`s equals one half of `MeasureTheory.tvDist` between their associated measures. -/
theorem finTvDist_toProbDist_eq_half_tvDist
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P Q : PMF Ω) :
    finTvDist P.toProbDist Q.toProbDist =
      (1 / 2 : ℝ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure := by
  rw [P.tvDist_toMeasure_eq_two_mul_finTvDist Q]
  ring

/-- Every coordinate difference $|p(\omega) - q(\omega)|$ on a finite state space $\Omega$ is at
most $2 \, d_{\mathrm{TV}}(p, q)$. -/
lemma abs_sub_le_two_mul_finTvDist (p q : Ω → ℝ) (ω : Ω) :
    |p ω - q ω| ≤ 2 * finTvDist p q := by
  have hle : |p ω - q ω| ≤ ∑ ω' : Ω, |p ω' - q ω'| :=
    Finset.single_le_sum (fun ω' _ ↦ abs_nonneg (p ω' - q ω')) (Finset.mem_univ ω)
  rw [finTvDist_apply]
  linarith

/-- If two functions $p, q : \Omega \to \mathbb{R}$ on a finite state space $\Omega$ have the same
total sum $\sum_{\omega \in \Omega} p(\omega) = \sum_{\omega \in \Omega} q(\omega)$, then
$|p(\omega) - q(\omega)| \le d_{\mathrm{TV}}(p, q)$ for every $\omega \in \Omega$. -/
lemma abs_sub_le_finTvDist_of_sum_eq {p q : Ω → ℝ}
    (hsum : ∑ ω : Ω, p ω = ∑ ω : Ω, q ω) (ω : Ω) :
    |p ω - q ω| ≤ finTvDist p q := by
  classical
  have hcompl :
      p ω - q ω = - ∑ ω' ∈ Finset.univ.erase ω, (p ω' - q ω') := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun ω' ↦ p ω' - q ω') (Finset.mem_univ ω)
    have hzero : ∑ ω' : Ω, (p ω' - q ω') = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    linarith
  have habs : |p ω - q ω| ≤ ∑ ω' ∈ Finset.univ.erase ω, |p ω' - q ω'| := by
    calc
      |p ω - q ω| = |- ∑ ω' ∈ Finset.univ.erase ω, (p ω' - q ω')| := by rw [hcompl]
      _ = |∑ ω' ∈ Finset.univ.erase ω, (p ω' - q ω')| := abs_neg _
      _ ≤ ∑ ω' ∈ Finset.univ.erase ω, |p ω' - q ω'| := Finset.abs_sum_le_sum_abs _ _
  have htot := Finset.add_sum_erase Finset.univ (fun ω' ↦ |p ω' - q ω'|) (Finset.mem_univ ω)
  rw [finTvDist_apply]
  linarith

/-- For any two probability distributions $p, q$ on a finite state space $\Omega$, every coordinate
difference satisfies $|p(\omega) - q(\omega)| \le d_{\mathrm{TV}}(p, q)$. -/
lemma IsProbDist.abs_sub_le_finTvDist {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (ω : Ω) :
    |p ω - q ω| ≤ finTvDist p q :=
  abs_sub_le_finTvDist_of_sum_eq (hp.sum_eq_one.trans hq.sum_eq_one.symm) ω

/-- For any function $f : \Omega \to \mathbb{R}$ on a finite state space $\Omega$ satisfying
$|f(\omega)| \le 1$ for all $\omega \in \Omega$, the expectation difference between $p$ and $q$
satisfies $|\sum_{\omega} p(\omega) f(\omega) - \sum_{\omega} q(\omega) f(\omega)| \le
2 \, d_{\mathrm{TV}}(p, q)$. -/
lemma abs_sum_sub_le_two_mul_finTvDist_of_bounded (p q : Ω → ℝ) {f : Ω → ℝ}
    (hf : ∀ ω, |f ω| ≤ 1) :
    |(∑ ω : Ω, p ω * f ω) - ∑ ω : Ω, q ω * f ω| ≤ 2 * finTvDist p q := by
  have hsum : |(∑ ω : Ω, p ω * f ω) - ∑ ω : Ω, q ω * f ω| ≤ ∑ ω : Ω, |p ω - q ω| := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ ω : Ω, (p ω * f ω - q ω * f ω)| ≤ ∑ ω : Ω, |p ω * f ω - q ω * f ω| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω, |p ω - q ω| := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        rw [← sub_mul, abs_mul]
        calc
          |p ω - q ω| * |f ω| ≤ |p ω - q ω| * 1 :=
            mul_le_mul_of_nonneg_left (hf ω) (abs_nonneg _)
          _ = |p ω - q ω| := mul_one _
  rw [finTvDist_apply]
  linarith

/-- For any function $f : \Omega \to \mathbb{R}$ on a finite state space $\Omega$ satisfying
$|f(\omega)| \le 1$ for all $\omega \in \Omega$, one has
$\sum_{\omega} q(\omega) f(\omega) - 2 \, d_{\mathrm{TV}}(p, q) \le
\sum_{\omega} p(\omega) f(\omega)$. -/
lemma sum_ge_sub_two_mul_finTvDist_of_bounded (p q : Ω → ℝ) {f : Ω → ℝ}
    (hf : ∀ ω, |f ω| ≤ 1) :
    (∑ ω : Ω, q ω * f ω) - 2 * finTvDist p q ≤ ∑ ω : Ω, p ω * f ω := by
  have h := (abs_sub_le_iff.mp (abs_sum_sub_le_two_mul_finTvDist_of_bounded p q hf)).2
  linarith

/-- For a probability distribution $p$ on a finite state space $\Omega$ and grid resolution $K > 0$,
the rounded $(1 / K)$-grid distribution $\hat{p}_K$ satisfies
$d_{\mathrm{TV}}(p, \hat{p}_K) \le |\Omega| / (2 K)$. -/
lemma finTvDist_roundProbDist_le {p : Ω → ℝ} (hp : IsProbDist p) {K : ℕ} (hK : 0 < K) :
    finTvDist p (roundProbDist K hp) ≤ (Fintype.card Ω : ℝ) / (2 * (K : ℝ)) := by
  rw [finTvDist_apply]
  have hsum : (∑ ω : Ω, |p ω - roundProbDist K hp ω|) ≤ (Fintype.card Ω : ℝ) * (1 / (K : ℝ)) := by
    calc
      (∑ ω : Ω, |p ω - roundProbDist K hp ω|) ≤ ∑ _ : Ω, (1 / (K : ℝ)) := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        rw [abs_sub_comm]
        exact abs_roundProbDist_sub_le hK hp ω
      _ = (Fintype.card Ω : ℝ) * (1 / (K : ℝ)) := by simp
  have hhalf :
      (1 / 2 : ℝ) * ((Fintype.card Ω : ℝ) * (1 / (K : ℝ))) =
        (Fintype.card Ω : ℝ) / (2 * (K : ℝ)) := by
    ring
  linarith

/-- For a probability mass function $P$ on a finite measurable space $\Omega$ with measurable
singletons and grid resolution $K > 0$, the rounded `PMF` satisfies
`MeasureTheory.tvDist P.toMeasure (roundPMF hK P).toMeasure ≤ |Ω| / K`. -/
lemma tvDist_toMeasure_roundPMF_le [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : PMF Ω) {K : ℕ} (hK : 0 < K) :
    MeasureTheory.tvDist P.toMeasure (roundPMF hK P).toMeasure ≤
      (Fintype.card Ω : ℝ) / (K : ℝ) := by
  rw [P.tvDist_toMeasure_eq_two_mul_finTvDist (roundPMF hK P), toProbDist_roundPMF]
  have h := finTvDist_roundProbDist_le P.isProbDist_toProbDist hK
  have hmul : 2 * ((Fintype.card Ω : ℝ) / (2 * (K : ℝ))) = (Fintype.card Ω : ℝ) / (K : ℝ) := by
    ring
  linarith

/-- For a finite state space $\Omega$ and resolution $K \in \mathbb{N}$, the cardinality of the
discretized count-vector space $\Omega \to \{0, 1, \dots, K\}$ is $(K + 1)^{|\Omega|}$. -/
lemma card_priorGrid (K : ℕ) :
    Nat.card (Ω → Fin (K + 1)) = (K + 1) ^ Fintype.card Ω := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Map a probability distribution $p : \Omega \to \mathbb{R}$ on a finite state space $\Omega$ to
its discretized $(1 / K)$-grid count vector assigning to each $\omega \in \Omega$ the bounded
integer numerator $k_{K, p}(\omega) \in \{0, 1, \dots, K\}$. -/
noncomputable def priorGridBucket (K : ℕ) {p : Ω → ℝ} (hp : IsProbDist p) : Ω → Fin (K + 1) :=
  fun ω ↦ ⟨roundCounts K hp ω, Nat.lt_succ_of_le (roundCounts_le K hp ω)⟩

/-- Unfolding formula for `ProbabilityTheory.priorGridBucket`. -/
lemma priorGridBucket_def (K : ℕ) {p : Ω → ℝ} (hp : IsProbDist p) :
    priorGridBucket K hp =
      fun ω ↦ ⟨roundCounts K hp ω, Nat.lt_succ_of_le (roundCounts_le K hp ω)⟩ :=
  rfl

/-- The $\omega$-th coordinate of the discretized $(1 / K)$-grid count vector of a probability
distribution $p$ equals its rounded integer numerator $k_{K, p}(\omega)$. -/
@[simp, grind =]
lemma priorGridBucket_coe (K : ℕ) {p : Ω → ℝ} (hp : IsProbDist p) (ω : Ω) :
    (priorGridBucket K hp ω : ℕ) = roundCounts K hp ω :=
  rfl

/-- If two probability distributions $p, q$ on a finite state space $\Omega$ have the same
discretized $(1 / K)$-grid count vector, then their rounded $(1 / K)$-grid distributions
coincide. -/
lemma roundProbDist_eq_of_priorGridBucket_eq {K : ℕ} {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (h : priorGridBucket K hp = priorGridBucket K hq) :
    roundProbDist K hp = roundProbDist K hq := by
  ext ω
  have hω : (priorGridBucket K hp ω : ℕ) = (priorGridBucket K hq ω : ℕ) :=
    congr_arg (fun f : Ω → Fin (K + 1) ↦ (f ω : ℕ)) h
  rw [priorGridBucket_coe, priorGridBucket_coe] at hω
  simp [roundProbDist_apply, hω]

/-- Any two probability distributions $p, q$ on a finite state space $\Omega$ that have the same
discretized $(1 / K)$-grid count vector for $K > 0$ satisfy
$d_{\mathrm{TV}}(p, q) \le |\Omega| / K$. -/
lemma finTvDist_le_of_priorGridBucket_eq {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {K : ℕ} (hK : 0 < K)
    (h : priorGridBucket K hp = priorGridBucket K hq) :
    finTvDist p q ≤ (Fintype.card Ω : ℝ) / (K : ℝ) := by
  have heq := roundProbDist_eq_of_priorGridBucket_eq hp hq h
  have htri := finTvDist_triangle p (roundProbDist K hp) q
  have h1 := finTvDist_roundProbDist_le hp hK
  have h2 := finTvDist_roundProbDist_le hq hK
  rw [heq, finTvDist_comm (roundProbDist K hq) q] at htri
  rw [heq] at h1
  have hsum :
      (Fintype.card Ω : ℝ) / (2 * (K : ℝ)) + (Fintype.card Ω : ℝ) / (2 * (K : ℝ)) =
        (Fintype.card Ω : ℝ) / (K : ℝ) := by
    ring
  linarith

end TotalVariationAndPriorGrid

end ProbabilityTheory
