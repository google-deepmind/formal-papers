module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.PSeries

/-!
# Irrational Unit Interval, Exponent of Convergence, and Hirst's Upper Bound

Develops the irrational unit interval $\mathbb{I} = (0, 1) \setminus \mathbb{Q}$, the restricted
divergent partial-quotient set $E(B)$, the exponent of convergence $\tau(B)$ of $B \subseteq
\mathbb{N}$, and Hirst's Hausdorff dimension upper bound $\dim_H E(B) \le \tau(B) / 2$:

1. **Irrational unit interval (`irrationalUnitInterval`)**: Borel measurability, invariance under
   the Gauss map `gaussMap` and its iterates, positivity `1 ≤ cfDigit x n`, and membership of
   infinite continued fractions `infEvalInt 0 a`.
2. **Restricted divergent set (`divergentPartialQuotientSet`)**: membership characterization,
   monotonicity in `B`, `1`-shift invariance `B ∩ Set.Ici 1`, emptiness for finite `B`, and
   nonemptiness for infinite `B`.
3. **Exponent of convergence (`exponentOfConvergence`)**: bounds `0 ≤ τ(B) ≤ 1`, monotonicity,
   vanishing on finite sets, `Ici`-tail invariance, summability above `τ(B)` and tail vanishing,
   divergence below `τ(B)` (including finite `Finset.Ico` lower-bound extraction), and exact
   evaluations for `Set.Ici 1`, `{k ^ b}`, `{k ^ 2}`, and `{2 ^ k}`.
4. **Hirst's upper bound (`hausdorffMeasure_divergentPartialQuotientSet_eq_zero`,
   `dimH_divergentPartialQuotientSet_le`)**: countable tail decomposition and cylinder product
   summation yielding `μH[s] (divergentPartialQuotientSet B) = 0` for all `τ(B) / 2 < s` and
   `dimH (divergentPartialQuotientSet B) ≤ ENNReal.ofReal (τ(B) / 2)`, with specializations to
   `Set.Ici 1`, `{k ^ b}`, `{k ^ 2}`, `{2 ^ k}`, and non-vacuity / sharpness witnesses.

## Main declarations

- `irrationalUnitInterval`, `irrationalUnitInterval_def`, `mem_irrationalUnitInterval_iff`,
  `irrationalUnitInterval_subset_Ioo`, `irrationalUnitInterval_subset_Ico`,
  `measurableSet_irrationalUnitInterval`, `gaussMap_mem_irrationalUnitInterval`,
  `iterate_gaussMap_mem_irrationalUnitInterval`, `one_le_cfDigit_of_mem_irrationalUnitInterval`,
  `infEvalInt_zero_mem_irrationalUnitInterval`.
- `divergentPartialQuotientSet`, `divergentPartialQuotientSet_def`,
  `mem_divergentPartialQuotientSet_iff`,
  `divergentPartialQuotientSet_subset_irrationalUnitInterval`, `divergentPartialQuotientSet_mono`,
  `divergentPartialQuotientSet_inter_Ici`, `divergentPartialQuotientSet_eq_empty_of_finite`,
  `divergentPartialQuotientSet_empty`, `divergentPartialQuotientSet_nonempty_of_infinite`.
- `exponentOfConvergence`, `exponentOfConvergence_def`, `exponentOfConvergence_nonneg`,
  `exponentOfConvergence_le_one`, `exponentOfConvergence_le_of_summable`,
  `exponentOfConvergence_mono`, `exponentOfConvergence_of_finite`, `exponentOfConvergence_empty`,
  `infinite_of_exponentOfConvergence_pos`, `exponentOfConvergence_inter_Ici`,
  `summable_rpow_neg_of_exponentOfConvergence_lt`,
  `tendsto_tsum_tail_rpow_neg_of_exponentOfConvergence_lt`, `exists_tsum_tail_rpow_neg_le`,
  `not_summable_rpow_neg_of_lt_exponentOfConvergence`,
  `not_summable_tail_rpow_neg_of_lt_exponentOfConvergence`,
  `exists_finset_sum_rpow_neg_ge_of_lt_exponentOfConvergence`, `exponentOfConvergence_Ici_one`,
  `exponentOfConvergence_univ`, `exponentOfConvergence_pow`, `exponentOfConvergence_sq`,
  `exponentOfConvergence_two_pow`.
- `hausdorffMeasure_divergentPartialQuotientSet_eq_zero`, `dimH_divergentPartialQuotientSet_le`,
  `dimH_divergentPartialQuotientSet_Ici_one_le`, `dimH_divergentPartialQuotientSet_pow_le`,
  `dimH_divergentPartialQuotientSet_sq_le`, `dimH_divergentPartialQuotientSet_two_pow`,
  `golden_ratio_not_mem_divergentPartialQuotientSet`.

## References

* Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing partial
  quotients*, arXiv:2111.02694 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set GenContFract
open scoped MeasureTheory ENNReal NNReal Topology

namespace PaperLib.GenContFract

/-! ### Irrational Unit Interval -/

section IrrationalUnitInterval

/-- The irrational unit interval $\mathbb{I} = (0, 1) \setminus \mathbb{Q}$. -/
def irrationalUnitInterval : Set ℝ :=
  {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x}

/-- Definitional unfolding of `irrationalUnitInterval`. -/
theorem irrationalUnitInterval_def :
    irrationalUnitInterval = {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x} := by rfl

/-- Membership characterization for `irrationalUnitInterval`. -/
@[simp, grind =]
theorem mem_irrationalUnitInterval_iff {x : ℝ} :
    x ∈ irrationalUnitInterval ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x := by
  exact Iff.rfl

/-- Inclusion of `irrationalUnitInterval` into `(0, 1)`. -/
theorem irrationalUnitInterval_subset_Ioo : irrationalUnitInterval ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Inclusion of `irrationalUnitInterval` into `[0, 1)`. -/
theorem irrationalUnitInterval_subset_Ico : irrationalUnitInterval ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hx ↦ Ioo_subset_Ico_self hx.1

/-- Borel measurability of `irrationalUnitInterval`. -/
theorem measurableSet_irrationalUnitInterval : MeasurableSet irrationalUnitInterval := by
  have hirr : {x : ℝ | Irrational x} = (Set.range (Rat.cast : ℚ → ℝ))ᶜ := by
    ext x; exact ⟨fun hx hm ↦ hx hm, fun hx hm ↦ hx hm⟩
  have hset : irrationalUnitInterval = Set.Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x} := by
    ext x; simp only [mem_irrationalUnitInterval_iff, mem_inter_iff, mem_ofPred_eq]
  rw [hset, hirr]
  exact measurableSet_Ioo.inter (countable_range _).measurableSet.compl

/-- The Gauss map `gaussMap` preserves `irrationalUnitInterval`. -/
theorem gaussMap_mem_irrationalUnitInterval {x : ℝ} (hx : x ∈ irrationalUnitInterval) :
    gaussMap x ∈ irrationalUnitInterval := by
  have hirr : _root_.Irrational (gaussMap x) := GenContFract.Irrational.gaussMap hx.2
  have hico := gaussMap_mem_Ico x
  exact ⟨⟨lt_of_le_of_ne hico.1 hirr.ne_zero.symm, hico.2⟩, hirr⟩

/-- Iterates of the Gauss map preserve `irrationalUnitInterval`. -/
theorem iterate_gaussMap_mem_irrationalUnitInterval {x : ℝ} (hx : x ∈ irrationalUnitInterval)
    (k : ℕ) : gaussMap^[k] x ∈ irrationalUnitInterval := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact gaussMap_mem_irrationalUnitInterval ih

/-- Every `n`-th partial quotient (`n ≥ 1`) of `x ∈ irrationalUnitInterval` is at least `1`. -/
theorem one_le_cfDigit_of_mem_irrationalUnitInterval {x : ℝ} (hx : x ∈ irrationalUnitInterval)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cfDigit x n :=
  (irrational_iff_forall_one_le_cfDigit (irrationalUnitInterval_subset_Ico hx)).mp hx.2 n hn

/-- Every infinite regular continued fraction `infEvalInt 0 a` lies in `irrationalUnitInterval`. -/
theorem infEvalInt_zero_mem_irrationalUnitInterval {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    infEvalInt 0 a ∈ irrationalUnitInterval :=
  ⟨⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩, irrational_infEvalInt 0 ha⟩

end IrrationalUnitInterval

/-! ### Restricted Divergent Partial-Quotient Set -/

section DivergentPartialQuotientSet

/-- The restricted divergent partial-quotient set $E(B)$ consisting of irrational numbers
$x \in (0, 1) \setminus \mathbb{Q}$ with $a_n(x) \in B$ for all $n \ge 1$ and
$\lim_{n \to \infty} a_n(x) = \infty$. -/
def divergentPartialQuotientSet (B : Set ℕ) : Set ℝ :=
  {x ∈ irrationalUnitInterval |
    (∀ n, 1 ≤ n → cfDigit x n ∈ B) ∧ Filter.Tendsto (cfDigit x) Filter.atTop Filter.atTop}

/-- Definitional unfolding of `divergentPartialQuotientSet`. -/
theorem divergentPartialQuotientSet_def (B : Set ℕ) :
    divergentPartialQuotientSet B = {x ∈ irrationalUnitInterval |
      (∀ n, 1 ≤ n → cfDigit x n ∈ B) ∧ Filter.Tendsto (cfDigit x) Filter.atTop Filter.atTop} := by
  rfl

/-- Membership characterization for `divergentPartialQuotientSet`. -/
@[grind =]
theorem mem_divergentPartialQuotientSet_iff {B : Set ℕ} {x : ℝ} :
    x ∈ divergentPartialQuotientSet B ↔ x ∈ irrationalUnitInterval ∧
      (∀ n, 1 ≤ n → cfDigit x n ∈ B) ∧ Filter.Tendsto (cfDigit x) Filter.atTop Filter.atTop := by
  exact Iff.rfl

/-- Inclusion of `divergentPartialQuotientSet B` into `irrationalUnitInterval`. -/
theorem divergentPartialQuotientSet_subset_irrationalUnitInterval (B : Set ℕ) :
    divergentPartialQuotientSet B ⊆ irrationalUnitInterval :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `divergentPartialQuotientSet` under set inclusion `B₁ ⊆ B₂`. -/
@[gcongr, mono]
theorem divergentPartialQuotientSet_mono {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) :
    divergentPartialQuotientSet B₁ ⊆ divergentPartialQuotientSet B₂ :=
  fun _ ⟨hx, hB, ht⟩ ↦ ⟨hx, fun n hn ↦ h (hB n hn), ht⟩

/-- Intersecting `B` with `Set.Ici 1` leaves `divergentPartialQuotientSet B` unchanged. -/
theorem divergentPartialQuotientSet_inter_Ici (B : Set ℕ) :
    divergentPartialQuotientSet (B ∩ Set.Ici 1) = divergentPartialQuotientSet B := by
  refine Subset.antisymm (divergentPartialQuotientSet_mono inter_subset_left) ?_
  intro x ⟨hx, hB, ht⟩
  exact ⟨hx, fun n hn ↦ ⟨hB n hn, one_le_cfDigit_of_mem_irrationalUnitInterval hx hn⟩, ht⟩

/-- If `B` is finite, then `divergentPartialQuotientSet B = ∅`. -/
theorem divergentPartialQuotientSet_eq_empty_of_finite {B : Set ℕ} (hB : B.Finite) :
    divergentPartialQuotientSet B = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x ⟨_, hmem, htend⟩
  obtain ⟨M, hM⟩ := hB.bddAbove
  obtain ⟨n, hn⟩ := ((htend.eventually_ge_atTop (M + 1)).and (eventually_ge_atTop 1)).exists
  have hle : cfDigit x n ≤ M := hM (hmem n hn.2)
  omega

/-- The restricted divergent set of `∅` is empty. -/
@[simp]
theorem divergentPartialQuotientSet_empty : divergentPartialQuotientSet ∅ = ∅ :=
  divergentPartialQuotientSet_eq_empty_of_finite finite_empty

/-- For any infinite subset `B ⊆ ℕ`, `divergentPartialQuotientSet B` is nonempty. -/
theorem divergentPartialQuotientSet_nonempty_of_infinite {B : Set ℕ} (hB : B.Infinite) :
    (divergentPartialQuotientSet B).Nonempty := by
  have hBdiff : (B \ {k : ℕ | k < 1}).Infinite := hB.sdiff (finite_lt_nat 1)
  have hsub : B \ {k : ℕ | k < 1} ⊆ B ∩ Set.Ici 1 :=
    fun n hn ↦ ⟨hn.1, Nat.not_lt.mp hn.2⟩
  have hB1 : (B ∩ Set.Ici 1).Infinite := hBdiff.mono hsub
  have hex : ∀ m : ℕ, ∃ k ∈ B ∩ Set.Ici 1, m < k := fun m ↦ hB1.exists_gt m
  choose next hnext_mem hnext_gt using hex
  let a : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  have ha_mem : ∀ n, a n ∈ B ∩ Set.Ici 1 := fun n ↦ by
    induction n with
    | zero => exact hnext_mem 0
    | succ n _ => exact hnext_mem (a n)
  have ha1 : ∀ i, 1 ≤ i → 1 ≤ a i := fun i _ ↦ (ha_mem i).2
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (a n)
  refine ⟨infEvalInt 0 a, infEvalInt_zero_mem_irrationalUnitInterval ha1, fun n hn ↦ ?_, ?_⟩
  · rw [cfDigit_infEvalInt_zero ha1 hn]
    exact (ha_mem n).1
  · refine ha_strict.tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (cfDigit_infEvalInt_zero ha1 hn).symm

end DivergentPartialQuotientSet

/-! ### Exponent of Convergence -/

section ExponentOfConvergence

/-- The exponent of convergence $\tau(B) = \inf\{s \ge 0 : \sum_{k \in B} k^{-s} < \infty\}$
of a subset $B \subseteq \mathbb{N}$. -/
noncomputable def exponentOfConvergence (B : Set ℕ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)}

/-- Definitional unfolding of `exponentOfConvergence`. -/
theorem exponentOfConvergence_def (B : Set ℕ) :
    exponentOfConvergence B = sInf {s : ℝ | 0 ≤ s ∧ Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)} := by
  rfl

private abbrev convSet (B : Set ℕ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)}

private lemma convSet_bddBelow (B : Set ℕ) : BddBelow (convSet B) :=
  ⟨0, fun _ hs ↦ hs.1⟩

private lemma mem_convSet_of_one_lt (B : Set ℕ) {s : ℝ} (hs : 1 < s) : s ∈ convSet B := by
  refine ⟨by linarith, ?_⟩
  have hsNat : Summable fun k : ℕ ↦ (k : ℝ) ^ (-s) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact hsNat.comp_injective Subtype.coe_injective

private lemma convSet_nonempty (B : Set ℕ) : (convSet B).Nonempty :=
  ⟨2, mem_convSet_of_one_lt B (by norm_num)⟩

private lemma rpow_neg_antitone_on_nat (k : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    (k : ℝ) ^ (-s₂) ≤ (k : ℝ) ^ (-s₁) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero]
    rcases eq_or_lt_of_le hs₁ with rfl | hs1pos
    · rw [neg_zero, Real.rpow_zero]
      by_cases h2 : -s₂ = 0 <;> simp [Real.zero_rpow, h2]
    · have h2pos : 0 < s₂ := lt_of_lt_of_le hs1pos hs
      simp [Real.zero_rpow (neg_ne_zero.mpr hs1pos.ne'),
        Real.zero_rpow (neg_ne_zero.mpr h2pos.ne')]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hk) (by linarith)

/-- Nonnegativity `0 ≤ exponentOfConvergence B`. -/
theorem exponentOfConvergence_nonneg (B : Set ℕ) : 0 ≤ exponentOfConvergence B :=
  le_csInf (convSet_nonempty B) fun _ hs ↦ hs.1

/-- Universal upper bound `exponentOfConvergence B ≤ 1`. -/
theorem exponentOfConvergence_le_one (B : Set ℕ) : exponentOfConvergence B ≤ 1 :=
  le_of_forall_gt_imp_ge_of_dense fun _ hs ↦
    csInf_le (convSet_bddBelow B) (mem_convSet_of_one_lt B hs)

/-- Upper bound `exponentOfConvergence B ≤ s` from explicit summability at `0 ≤ s`. -/
theorem exponentOfConvergence_le_of_summable {B : Set ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)) : exponentOfConvergence B ≤ s :=
  csInf_le (convSet_bddBelow B) ⟨hs0, hs⟩

private lemma summable_rpow_neg_subset {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) {s : ℝ}
    (hs : Summable fun k : B₂ ↦ ((k : ℕ) : ℝ) ^ (-s)) :
    Summable fun k : B₁ ↦ ((k : ℕ) : ℝ) ^ (-s) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-s)
  have h2 : Summable (B₂.indicator f) :=
    (summable_subtype_iff_indicator (s := B₂) (f := f)).mp hs
  have h1 : Summable (B₁.indicator f) :=
    Summable.of_nonneg_of_le
      (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) k)
      (fun k ↦ Set.indicator_le_indicator_of_subset h
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) k)
      h2
  exact (summable_subtype_iff_indicator (s := B₁) (f := f)).mpr h1

/-- Monotonicity of `exponentOfConvergence` under set inclusion `B₁ ⊆ B₂`. -/
@[gcongr, mono]
theorem exponentOfConvergence_mono {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) :
    exponentOfConvergence B₁ ≤ exponentOfConvergence B₂ := by
  rw [exponentOfConvergence_def, exponentOfConvergence_def]
  refine le_csInf (convSet_nonempty B₂) fun s hs ↦ ?_
  exact csInf_le (convSet_bddBelow B₁) ⟨hs.1, summable_rpow_neg_subset h hs.2⟩

/-- Every finite subset `B ⊆ ℕ` has `exponentOfConvergence B = 0`. -/
theorem exponentOfConvergence_of_finite {B : Set ℕ} (hB : B.Finite) :
    exponentOfConvergence B = 0 := by
  have hfin : Finite B := hB
  exact le_antisymm
    (exponentOfConvergence_le_of_summable le_rfl (Summable.of_finite))
    (exponentOfConvergence_nonneg B)

/-- The empty set has `exponentOfConvergence ∅ = 0`. -/
@[simp]
theorem exponentOfConvergence_empty : exponentOfConvergence ∅ = 0 :=
  exponentOfConvergence_of_finite finite_empty

/-- Positive exponent of convergence implies `B` is infinite. -/
theorem infinite_of_exponentOfConvergence_pos {B : Set ℕ} (hB : 0 < exponentOfConvergence B) :
    B.Infinite := by
  intro hfin
  rw [exponentOfConvergence_of_finite hfin] at hB
  exact lt_irrefl 0 hB

private lemma summable_rpow_neg_inter_Ici_iff (B : Set ℕ) (M : ℕ) (s : ℝ) :
    (Summable fun k : ↥(B ∩ Set.Ici M) ↦ ((k : ℕ) : ℝ) ^ (-s)) ↔
      Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s) := by
  refine ⟨fun h ↦ ?_, fun h ↦ summable_rpow_neg_subset inter_subset_left h⟩
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-s)
  have hind : Summable ((B ∩ Set.Ici M).indicator f) := by
    rw [← summable_subtype_iff_indicator]; exact h
  have hfin_sub : B \ (B ∩ Set.Ici M) ⊆ {k : ℕ | k < M} :=
    fun k hk ↦ (lt_of_not_ge fun (hge : M ≤ k) ↦ hk.2 ⟨hk.1, hge⟩)
  have hfin : (B \ (B ∩ Set.Ici M)).Finite := (finite_lt_nat M).subset hfin_sub
  have hfin_coe : Finite ↥(B \ (B ∩ Set.Ici M)) := hfin
  have hdiff : Summable ((B \ (B ∩ Set.Ici M)).indicator f) := by
    rw [← summable_subtype_iff_indicator]; exact Summable.of_finite
  have hunion : (B ∩ Set.Ici M) ∪ (B \ (B ∩ Set.Ici M)) = B := union_sdiff_cancel inter_subset_left
  have hdisj : Disjoint (B ∩ Set.Ici M) (B \ (B ∩ Set.Ici M)) := disjoint_sdiff_self_right
  have hsumB : Summable (B.indicator f) := by
    rw [← hunion, Set.indicator_union_of_disjoint hdisj f]
    exact hind.add hdiff
  exact (summable_subtype_iff_indicator (s := B) (f := f)).mpr hsumB

/-- Tail-truncation invariance `exponentOfConvergence (B ∩ Set.Ici M) = exponentOfConvergence B`. -/
theorem exponentOfConvergence_inter_Ici (B : Set ℕ) (M : ℕ) :
    exponentOfConvergence (B ∩ Set.Ici M) = exponentOfConvergence B := by
  have hset : convSet (B ∩ Set.Ici M) = convSet B := by
    ext s
    simp only [convSet, mem_ofPred_eq, summable_rpow_neg_inter_Ici_iff]
  rw [exponentOfConvergence_def, exponentOfConvergence_def]
  exact congrArg sInf hset

/-- Summability of `∑_{k ∈ B} k ^ (-s)` for all `s > exponentOfConvergence B`. -/
theorem summable_rpow_neg_of_exponentOfConvergence_lt {B : Set ℕ} {s : ℝ}
    (hs : exponentOfConvergence B < s) : Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s) := by
  obtain ⟨s₀, hs₀, hs₀s⟩ := exists_lt_of_csInf_lt (convSet_nonempty B) hs
  exact Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun k ↦ rpow_neg_antitone_on_nat k.val hs₀.1 hs₀s.le)
    hs₀.2

private lemma tsum_subtype_inter_Ici_eq_tsum_nat_add (B : Set ℕ) (s : ℝ) (M : ℕ) :
    (∑' k : {n : ℕ // n ∈ B ∧ M ≤ n}, (k.val : ℝ) ^ (-s)) =
      ∑' k : ℕ, (B.indicator (fun n : ℕ ↦ (n : ℝ) ^ (-s))) (k + M) := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-s)
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    ⟨fun k ↦ ⟨k + M, Nat.le_add_left M k⟩, fun n ↦ n.val - M,
      fun k ↦ Nat.add_sub_cancel k M, fun n ↦ Subtype.ext (Nat.sub_add_cancel n.property)⟩
  have h1 : (∑' k : {n : ℕ // n ∈ B ∧ M ≤ n}, (k.val : ℝ) ^ (-s)) =
      ∑' n : {n : ℕ // M ≤ n}, (B.indicator f) n.val := by
    change (∑' k : ↥(B ∩ Set.Ici M), f k.val) = ∑' n : ↥(Set.Ici M), (B.indicator f) n.val
    rw [tsum_subtype (B ∩ Set.Ici M) f, tsum_subtype (Set.Ici M) (B.indicator f),
      Set.indicator_indicator, Set.inter_comm]
  rw [h1, ← e.tsum_eq]
  rfl

/-- Tail sums `∑_{k ∈ B, k ≥ M} k ^ (-s)` tend to `0` as `M → ∞` whenever
`exponentOfConvergence B < s`. -/
theorem tendsto_tsum_tail_rpow_neg_of_exponentOfConvergence_lt {B : Set ℕ} {s : ℝ}
    (hs : exponentOfConvergence B < s) :
    Tendsto (fun M : ℕ ↦ ∑' k : {n : ℕ // n ∈ B ∧ M ≤ n}, (k.val : ℝ) ^ (-s))
      atTop (𝓝 0) := by
  let f : ℕ → ℝ := B.indicator fun n : ℕ ↦ (n : ℝ) ^ (-s)
  have hsum : Summable f :=
    (summable_subtype_iff_indicator (s := B) (f := fun n : ℕ ↦ (n : ℝ) ^ (-s))).mp
      (summable_rpow_neg_of_exponentOfConvergence_lt hs)
  have hfun : (fun M : ℕ ↦ ∑' k : {n : ℕ // n ∈ B ∧ M ≤ n}, (k.val : ℝ) ^ (-s)) =
      fun M : ℕ ↦ (∑' i, f i) - ∑ i ∈ Finset.range M, f i := by
    ext M
    rw [tsum_subtype_inter_Ici_eq_tsum_nat_add B s M]
    exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add M)
  rw [hfun]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, f i)).sub hsum.tendsto_sum_tsum_nat

/-- For `exponentOfConvergence B < s` and `ε > 0`, there exists `M ≥ 2` such that the tail sum
`∑_{k ∈ B, k ≥ M} k ^ (-s)` is at most `ε`. -/
theorem exists_tsum_tail_rpow_neg_le {B : Set ℕ} {s ε : ℝ}
    (hs : exponentOfConvergence B < s) (hε : 0 < ε) :
    ∃ M ≥ 2, ∑' k : {n : ℕ // n ∈ B ∧ M ≤ n}, (k.val : ℝ) ^ (-s) ≤ ε := by
  have ht := (tendsto_tsum_tail_rpow_neg_of_exponentOfConvergence_lt hs).eventually
    (Iic_mem_nhds hε)
  obtain ⟨M, hMe, hM2⟩ := (ht.and (eventually_ge_atTop 2)).exists
  exact ⟨M, hM2, hMe⟩

/-- Divergence of `∑_{k ∈ B} k ^ (-s)` whenever `0 ≤ s < exponentOfConvergence B`. -/
theorem not_summable_rpow_neg_of_lt_exponentOfConvergence {B : Set ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < exponentOfConvergence B) : ¬ Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s) :=
  fun hsum ↦ (not_le_of_gt hs) (exponentOfConvergence_le_of_summable hs0 hsum)

/-- Divergence of every tail `∑_{k ∈ B, k ≥ M} k ^ (-s)` whenever
`0 ≤ s < exponentOfConvergence B`. -/
theorem not_summable_tail_rpow_neg_of_lt_exponentOfConvergence {B : Set ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < exponentOfConvergence B) (M : ℕ) :
    ¬ Summable fun k : {n : ℕ // n ∈ B ∧ M ≤ n} ↦ (k.val : ℝ) ^ (-s) := by
  rw [← exponentOfConvergence_inter_Ici B M] at hs
  exact not_summable_rpow_neg_of_lt_exponentOfConvergence hs0 hs

/-- Finite-block extraction below the exponent of convergence: for
`0 ≤ s < exponentOfConvergence B`, every `m : ℕ`, and every threshold `C : ℝ`, there exists
`N ∈ B` with `m < N` such that `C ≤ ∑ k ∈ (Finset.Ico m N).filter (· ∈ B), (k : ℝ) ^ (-s)`. -/
theorem exists_finset_sum_rpow_neg_ge_of_lt_exponentOfConvergence {B : Set ℕ}
    [DecidablePred (· ∈ B)] {s : ℝ} (hs0 : 0 ≤ s) (hs : s < exponentOfConvergence B)
    (m : ℕ) (C : ℝ) :
    ∃ N ∈ B, m < N ∧ C ≤ ∑ k ∈ (Finset.Ico m N).filter (· ∈ B), (k : ℝ) ^ (-s) := by
  have hBinf : B.Infinite := infinite_of_exponentOfConvergence_pos (lt_of_le_of_lt hs0 hs)
  let f : ℕ → ℝ := (B ∩ Set.Ici m).indicator fun k : ℕ ↦ (k : ℝ) ^ (-s)
  have hns : ¬ Summable f := by
    intro hsum
    exact not_summable_tail_rpow_neg_of_lt_exponentOfConvergence hs0 hs m
      ((summable_subtype_iff_indicator (s := B ∩ Set.Ici m)
        (f := fun k : ℕ ↦ (k : ℝ) ^ (-s))).mpr hsum)
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦
    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) k
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nn).mp hns
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop C)
  obtain ⟨N, hNB, hNgt⟩ := hBinf.exists_gt (max m n₀)
  have hmN : m < N := lt_of_le_of_lt (le_max_left m n₀) hNgt
  have hn₀N : n₀ ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right m n₀) hNgt)
  refine ⟨N, hNB, hmN, (hn₀ N hn₀N).trans_eq ?_⟩
  rw [Finset.sum_filter]
  have hrange : ∑ k ∈ Finset.range N, f k =
      ∑ k ∈ Finset.Ico 0 N, if k ∈ B then (if m ≤ k then (k : ℝ) ^ (-s) else 0) else 0 := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkB : k ∈ B <;> by_cases hkm : m ≤ k <;>
      simp [f, mem_inter_iff, mem_Ici, hkB, hkm]
  rw [hrange, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmN.le]
  have hzero : ∑ k ∈ Finset.Ico 0 m,
      (if k ∈ B then (if m ≤ k then (k : ℝ) ^ (-s) else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkm : k < m := (Finset.mem_Ico.mp hk).2
      simp [not_le.mpr hkm]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
  simp [hmk]

/-- Concrete evaluation: `exponentOfConvergence (Set.Ici 1) = 1`. -/
theorem exponentOfConvergence_Ici_one : exponentOfConvergence (Set.Ici 1) = 1 := by
  refine le_antisymm (exponentOfConvergence_le_one _) (le_csInf (convSet_nonempty _) fun s hs ↦ ?_)
  have hs_nat : Summable fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
    have hs1 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) := by
      let e : ℕ ≃ ↥(Set.Ici (1 : ℕ)) :=
        ⟨fun k ↦ ⟨k + 1, Nat.le_add_left 1 k⟩, fun n ↦ n.val - 1,
          fun k ↦ Nat.add_sub_cancel k 1, fun n ↦ Subtype.ext (Nat.sub_add_cancel n.property)⟩
      exact (e.summable_iff).mpr hs.2
    exact (_root_.summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-s)) 1).mp hs1
  rw [Real.summable_nat_rpow] at hs_nat
  linarith

/-- Concrete evaluation: `exponentOfConvergence Set.univ = 1`. -/
theorem exponentOfConvergence_univ : exponentOfConvergence Set.univ = 1 := by
  rw [← exponentOfConvergence_inter_Ici Set.univ 1, univ_inter, exponentOfConvergence_Ici_one]

/-- Concrete evaluation: for any `b ≥ 1`, `exponentOfConvergence ((· ^ b) '' Set.Ici 1) = 1 / b`. -/
theorem exponentOfConvergence_pow {b : ℕ} (hb : 1 ≤ b) :
    exponentOfConvergence ((fun k : ℕ ↦ k ^ b) '' Set.Ici 1) = 1 / (b : ℝ) := by
  let B : Set ℕ := (fun k : ℕ ↦ k ^ b) '' Set.Ici 1
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hstrict : StrictMono (fun k : ℕ ↦ k ^ b) := fun _ _ hmn ↦ Nat.pow_lt_pow_left hmn (by omega)
  let f : ℕ → B := fun k ↦ ⟨(k + 1) ^ b, k + 1, Nat.le_add_left 1 k, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have heq := hstrict.injective (Subtype.ext_iff.mp hij)
      omega
    · rintro ⟨m, k, hk, hmk⟩
      dsimp only at hmk
      refine ⟨k - 1, Subtype.ext ?_⟩
      simp [f, Nat.sub_add_cancel hk, hmk]
  let e : ℕ ≃ B := Equiv.ofBijective f hbij
  have hsum_iff : ∀ s : ℝ,
      (Summable fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)) ↔ 1 / (b : ℝ) < s := fun s ↦ by
    rw [← e.summable_iff (f := fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s))]
    have hcomp : ((fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)) ∘ e) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-((b : ℝ) * s)) := by
      ext k
      simp only [Function.comp_apply, e, Equiv.ofBijective_apply, f, Nat.cast_pow]
      rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) b, ← Real.rpow_mul (Nat.cast_nonneg _), mul_neg]
    rw [hcomp, _root_.summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-((b : ℝ) * s))) 1,
      Real.summable_nat_rpow]
    constructor
    · intro hlt
      exact (div_lt_iff₀' hbpos).mpr (by linarith)
    · intro hlt
      have hmul : 1 < (b : ℝ) * s := (div_lt_iff₀' hbpos).mp hlt
      linarith
  refine le_antisymm ?_ (le_csInf (convSet_nonempty B) fun s hs ↦ ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
    exact exponentOfConvergence_le_of_summable hs0 ((hsum_iff s).mpr hs)
  · exact ((hsum_iff s).mp hs.2).le

/-- Concrete evaluation: `exponentOfConvergence ((· ^ 2) '' Set.Ici 1) = 1 / 2`. -/
theorem exponentOfConvergence_sq :
    exponentOfConvergence ((fun k : ℕ ↦ k ^ 2) '' Set.Ici 1) = 1 / 2 := by
  simpa using exponentOfConvergence_pow (b := 2) (by omega)

/-- Concrete evaluation: `exponentOfConvergence ((2 ^ ·) '' Set.Ici 1) = 0`. -/
theorem exponentOfConvergence_two_pow :
    exponentOfConvergence ((fun k : ℕ ↦ 2 ^ k) '' Set.Ici 1) = 0 := by
  let B : Set ℕ := (fun k : ℕ ↦ 2 ^ k) '' Set.Ici 1
  have hstrict : StrictMono (fun k : ℕ ↦ 2 ^ k) := pow_right_strictMono₀ one_lt_two
  let f : ℕ → B := fun k ↦ ⟨2 ^ (k + 1), k + 1, Nat.le_add_left 1 k, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have heq := hstrict.injective (Subtype.ext_iff.mp hij)
      omega
    · rintro ⟨m, k, hk, hmk⟩
      dsimp only at hmk
      refine ⟨k - 1, Subtype.ext ?_⟩
      simp [f, Nat.sub_add_cancel hk, hmk]
  let e : ℕ ≃ B := Equiv.ofBijective f hbij
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_)
    (exponentOfConvergence_nonneg B)
  refine exponentOfConvergence_le_of_summable hs.le ?_
  rw [← e.summable_iff (f := fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s))]
  have hcomp : ((fun k : B ↦ ((k : ℕ) : ℝ) ^ (-s)) ∘ e) =
      fun k : ℕ ↦ (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ (-s)) ^ k := by
    ext k
    simp only [Function.comp_apply, e, Equiv.ofBijective_apply, f, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_natCast, pow_succ']
  rw [hcomp]
  have hlt1 : (2 : ℝ) ^ (-s) < 1 :=
    (Real.rpow_lt_one_iff_of_pos zero_lt_two).mpr (Or.inl ⟨one_lt_two, neg_lt_zero.mpr hs⟩)
  have hnorm : ‖(2 : ℝ) ^ (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]; exact hlt1
  exact (summable_geometric_of_norm_lt_one hnorm).mul_left _

end ExponentOfConvergence

/-! ### Hirst's Hausdorff Dimension Upper Bound -/

section HirstUpperBound

private def concatSeq {N m : ℕ} (w : Fin N → ℕ) (b : Fin m → ℕ) (k : ℕ) : ℕ :=
  if h1 : 1 ≤ k ∧ k ≤ N then w ⟨k - 1, by omega⟩
  else if h2 : N < k ∧ k ≤ N + m then b ⟨k - N - 1, by omega⟩
  else 1

private lemma one_le_concatSeq {N m : ℕ} {w : Fin N → ℕ} {b : Fin m → ℕ}
    (hw : ∀ i, 1 ≤ w i) (hb : ∀ j, 1 ≤ b j) (k : ℕ) : 1 ≤ concatSeq w b k := by
  unfold concatSeq
  split_ifs
  · exact hw _
  · exact hb _
  · exact le_rfl

private lemma concatSeq_prefix {N m : ℕ} (w : Fin N → ℕ) (b : Fin m → ℕ) (i : Fin N) :
    concatSeq w b (i.val + 1) = w i := by
  unfold concatSeq
  split_ifs with h1 h2
  · congr 1
  · omega
  · exfalso; exact h1 ⟨Nat.succ_pos i.val, i.isLt⟩

private lemma concatSeq_suffix {N m : ℕ} (w : Fin N → ℕ) (b : Fin m → ℕ) (j : Fin m) :
    concatSeq w b (N + j.val + 1) = b j := by
  unfold concatSeq
  split_ifs with h1 h2
  · omega
  · congr 1; ext; simp; omega
  · omega

private lemma prod_le_cfDenSeq_concatSeq {N m : ℕ} {w : Fin N → ℕ} {b : Fin m → ℕ}
    (hw : ∀ i, 1 ≤ w i) (hb : ∀ j, 1 ≤ b j) :
    ∏ j : Fin m, b j ≤ cfDenSeq (concatSeq w b) (N + m) := by
  have hprod := prod_le_cfDen (b := fun i ↦ concatSeq w b (i + 1)) (n := N + m)
    fun _ _ ↦ Nat.zero_le _
  rw [← cfDenSeq_def] at hprod
  refine le_trans ?_ hprod
  rw [Finset.prod_range_add]
  have h1 : 1 ≤ ∏ i ∈ Finset.range N, concatSeq w b (i + 1) :=
    Finset.one_le_prod fun i _ ↦ one_le_concatSeq hw hb (i + 1)
  have h2 : ∏ j ∈ Finset.range m, concatSeq w b (N + j + 1) = ∏ j : Fin m, b j := by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ concatSeq w b (N + j + 1))]
    exact Finset.prod_congr rfl fun j _ ↦ concatSeq_suffix w b j
  rw [h2]
  exact Nat.le_mul_of_pos_left _ h1

private lemma tsum_prod_fin_ennreal {α : Type*} (g : α → ℝ≥0∞) (n : ℕ) :
    ∑' b : Fin n → α, ∏ j : Fin n, g (b j) = (∑' a : α, g a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) := Fin.consEquiv (fun _ ↦ α)
    rw [← e.tsum_eq]
    have hprod : ∀ p : α × (Fin n → α),
        (∏ j : Fin (n + 1), g (e p j)) = g p.1 * ∏ j : Fin n, g (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hprod]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, pow_succ']

private lemma ediam_cylinder_concat_rpow_le {N m : ℕ} {w : Fin N → ℕ} {b : Fin m → ℕ}
    (hw : ∀ i, 1 ≤ w i) (hb : ∀ j, 1 ≤ b j) {s : ℝ} (hs0 : 0 ≤ s) :
    Metric.ediam (cylinder (concatSeq w b) (N + m)) ^ s ≤
      ∏ j : Fin m, ENNReal.ofReal ((b j : ℝ) ^ (-(2 * s))) := by
  have ha : ∀ j, 1 ≤ j → j ≤ N + m → 1 ≤ concatSeq w b j :=
    fun j _ _ ↦ one_le_concatSeq hw hb j
  have hed : Metric.ediam (cylinder (concatSeq w b) (N + m)) =
      ENNReal.ofReal (Metric.diam (cylinder (concatSeq w b) (N + m))) := by
    rw [ediam_cylinder ha, ← diam_cylinder ha]
  have hprod_pos : (0 : ℝ) < ∏ j : Fin m, (b j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb j)
  have hden_le : ∏ j : Fin m, (b j : ℝ) ≤ (cfDenSeq (concatSeq w b) (N + m) : ℝ) := by
    exact_mod_cast prod_le_cfDenSeq_concatSeq hw hb
  have hdiam_le : Metric.diam (cylinder (concatSeq w b) (N + m)) ≤
      ∏ j : Fin m, (((b j : ℝ) ^ 2)⁻¹) := by
    refine (diam_cylinder_le_one_div_sq ha).trans ?_
    rw [one_div, Finset.prod_inv_distrib, Finset.prod_pow]
    exact inv_anti₀ (pow_pos hprod_pos 2) (pow_le_pow_left₀ hprod_pos.le hden_le 2)
  rw [hed]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiam_le) hs0).trans ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity, ← ENNReal.prod_rpow_of_nonneg hs0]
  refine Finset.prod_le_prod fun j _ ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0]
  have hbj : (0 : ℝ) < (b j : ℝ) := Nat.cast_pos.mpr (hb j)
  have heq : (((b j : ℝ) ^ 2)⁻¹) ^ s = (b j : ℝ) ^ (-(2 * s)) := by
    rw [← Real.rpow_natCast (b j : ℝ) 2, ← Real.rpow_neg hbj.le,
      ← Real.rpow_mul hbj.le, Nat.cast_ofNat, neg_mul]
  rw [heq]

private lemma ediam_cylinder_concat_le_inv_pow {N m : ℕ} {w : Fin N → ℕ} {b : Fin m → ℕ} {M : ℕ}
    (hw : ∀ i, 1 ≤ w i) (hM : 2 ≤ M) (hb : ∀ j, M ≤ b j) :
    Metric.ediam (cylinder (concatSeq w b) (N + m)) ≤ ENNReal.ofReal (((M : ℝ) ^ 2)⁻¹ ^ m) := by
  have hb1 : ∀ j, 1 ≤ b j := fun j ↦ le_trans (by omega) (hb j)
  have ha : ∀ j, 1 ≤ j → j ≤ N + m → 1 ≤ concatSeq w b j :=
    fun j _ _ ↦ one_le_concatSeq hw hb1 j
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpow : (M : ℝ) ^ m ≤ (cfDenSeq (concatSeq w b) (N + m) : ℝ) := by
    have h1 : (M : ℝ) ^ m = ∏ _j : Fin m, (M : ℝ) := by simp
    have h2 : ∏ _j : Fin m, (M : ℝ) ≤ ∏ j : Fin m, (b j : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hMpos.le) fun j _ ↦ Nat.cast_le.mpr (hb j)
    have h3 : ∏ j : Fin m, (b j : ℝ) ≤ (cfDenSeq (concatSeq w b) (N + m) : ℝ) := by
      exact_mod_cast prod_le_cfDenSeq_concatSeq hw hb1
    exact (h1.trans_le h2).trans h3
  have hdiam_le : Metric.diam (cylinder (concatSeq w b) (N + m)) ≤ ((M : ℝ) ^ 2)⁻¹ ^ m := by
    refine (diam_cylinder_le_one_div_sq ha).trans ?_
    have hpow_eq : ((M : ℝ) ^ 2)⁻¹ ^ m = 1 / ((M : ℝ) ^ m) ^ 2 := by
      rw [one_div, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
    rw [hpow_eq]
    exact one_div_le_one_div_of_le (pow_pos (pow_pos hMpos m) 2)
      (pow_le_pow_left₀ (pow_nonneg hMpos.le m) hMpow 2)
  rw [ediam_cylinder ha, ← diam_cylinder ha]
  exact ENNReal.ofReal_le_ofReal hdiam_le

/-- **Hirst's Hausdorff measure nullity**: for any `B : Set ℕ` and any
`s > exponentOfConvergence B / 2`, the `s`-dimensional Hausdorff measure of
`divergentPartialQuotientSet B` is `0`. -/
theorem hausdorffMeasure_divergentPartialQuotientSet_eq_zero (B : Set ℕ) {s : ℝ}
    (hs : exponentOfConvergence B / 2 < s) : μH[s] (divergentPartialQuotientSet B) = 0 := by
  have hs0 : 0 < s := lt_of_le_of_lt (div_nonneg (exponentOfConvergence_nonneg B) zero_le_two) hs
  have h2s : exponentOfConvergence B < 2 * s := by linarith
  obtain ⟨M, hM2, hMtail⟩ := exists_tsum_tail_rpow_neg_le h2s (by norm_num : (0 : ℝ) < 1 / 2)
  let Bpos : Set ℕ := B ∩ Set.Ici 1
  let BM : Set ℕ := B ∩ Set.Ici M
  have hsumBM : Summable fun k : BM ↦ ((k : ℕ) : ℝ) ^ (-(2 * s)) := by
    have hsBM : exponentOfConvergence BM < 2 * s := by
      rwa [exponentOfConvergence_inter_Ici B M]
    exact summable_rpow_neg_of_exponentOfConvergence_lt hsBM
  let piece : (N : ℕ) → (Fin N → Bpos) → Set ℝ := fun N w ↦
    {x ∈ irrationalUnitInterval |
      (∀ i : Fin N, cfDigit x (i.val + 1) = (w i).val) ∧ ∀ n, N < n → cfDigit x n ∈ BM}
  have hcov : divergentPartialQuotientSet B ⊆ ⋃ p : (Σ N : ℕ, Fin N → Bpos), piece p.1 p.2 := by
    intro x ⟨hx, hB, htend⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_ge_atTop M)
    let w : Fin N → Bpos := fun i ↦
      ⟨cfDigit x (i.val + 1), hB (i.val + 1) (by omega),
        one_le_cfDigit_of_mem_irrationalUnitInterval hx (by omega)⟩
    refine mem_iUnion.mpr ⟨⟨N, w⟩, hx, fun i ↦ rfl, fun n hn ↦ ?_⟩
    dsimp only at hn
    exact ⟨hB n (by omega), hN n (by omega)⟩
  refine measure_mono_null hcov (measure_iUnion_null fun p ↦ ?_)
  rcases p with ⟨N, w⟩
  let ι : ℕ → Type := fun m ↦ Fin (m + 1) → BM
  let r : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (((M : ℝ) ^ 2)⁻¹ ^ (m + 1))
  let t : ∀ m : ℕ, ι m → Set ℝ := fun m b ↦
    cylinder (concatSeq (fun i ↦ (w i).val) (fun j ↦ (b j).val)) (N + (m + 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hbase0 : 0 ≤ ((M : ℝ) ^ 2)⁻¹ := by positivity
    have hbase1 : ((M : ℝ) ^ 2)⁻¹ < 1 := by
      have hMreal : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      rw [inv_lt_one_iff₀]
      right; nlinarith
    have hr_real : Tendsto (fun m : ℕ ↦ ((M : ℝ) ^ 2)⁻¹ ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase1).comp (tendsto_add_atTop_nat 1)
    have hr_enn := (ENNReal.continuous_ofReal.tendsto 0).comp hr_real
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hr_enn
  have hdiam : ∀ᶠ m in atTop, ∀ b : ι m, Metric.ediam (t m b) ≤ r m := by
    refine Eventually.of_forall fun m b ↦ ?_
    exact ediam_cylinder_concat_le_inv_pow (fun i ↦ (w i).property.2) hM2 fun j ↦ (b j).property.2
  have hpiece_cov : ∀ᶠ m in atTop, piece N w ⊆ ⋃ b : ι m, t m b := by
    refine Eventually.of_forall fun m x ⟨hx, hxw, hxtail⟩ ↦ ?_
    let b : ι m := fun j ↦ ⟨cfDigit x (N + j.val + 1), hxtail (N + j.val + 1) (by omega)⟩
    refine mem_iUnion.mpr ⟨b, ?_⟩
    have ha : ∀ j, 1 ≤ j → j ≤ N + (m + 1) →
        1 ≤ concatSeq (fun i ↦ (w i).val) (fun j ↦ (b j).val) j :=
      fun j _ _ ↦ one_le_concatSeq (fun i ↦ (w i).property.2)
        (fun j ↦ le_trans (by omega) (b j).property.2) j
    rw [mem_cylinder_iff_of_irrational (irrationalUnitInterval_subset_Ico hx) hx.2 ha]
    intro k hk1 hklen
    by_cases hkN : k ≤ N
    · let i0 : Fin N := ⟨k - 1, by omega⟩
      have hpref := concatSeq_prefix (fun i ↦ (w i).val) (fun j ↦ (b j).val) i0
      have hsub : i0.val + 1 = k := by simp [i0]; omega
      rw [hsub] at hpref
      rw [hpref, ← hxw i0, hsub]
    · let j0 : Fin (m + 1) := ⟨k - N - 1, by omega⟩
      have hsuf := concatSeq_suffix (fun i ↦ (w i).val) (fun j ↦ (b j).val) j0
      have hsub : N + j0.val + 1 = k := by simp [j0]; omega
      rw [hsub] at hsuf
      rw [hsuf]
      dsimp only [b]; rw [hsub]
  have hliminf := Measure.hausdorffMeasure_le_liminf_tsum s (piece N w) r hr t hdiam hpiece_cov
  have hsum_bound : ∀ m : ℕ, ∑' b : ι m, Metric.ediam (t m b) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
    intro m
    calc ∑' b : ι m, Metric.ediam (t m b) ^ s
        ≤ ∑' b : ι m, ∏ j : Fin (m + 1), ENNReal.ofReal (((b j).val : ℝ) ^ (-(2 * s))) :=
          tsum_le_tsum fun b ↦ ediam_cylinder_concat_rpow_le (fun i ↦ (w i).property.2)
            (fun j ↦ le_trans (by omega) (b j).property.2) hs0.le
      _ = (∑' k : BM, ENNReal.ofReal ((k.val : ℝ) ^ (-(2 * s)))) ^ (m + 1) :=
          tsum_prod_fin_ennreal (fun k : BM ↦ ENNReal.ofReal ((k.val : ℝ) ^ (-(2 * s)))) (m + 1)
      _ = (ENNReal.ofReal (∑' k : BM, (k.val : ℝ) ^ (-(2 * s)))) ^ (m + 1) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hsumBM]
      _ ≤ (ENNReal.ofReal (1 / 2)) ^ (m + 1) :=
          pow_le_pow_left (ENNReal.ofReal_le_ofReal hMtail) (m + 1)
      _ = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hpow0 : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (m + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hle0 : liminf (fun m : ℕ ↦ ∑' b : ι m, Metric.ediam (t m b) ^ s) atTop ≤ 0 := by
    have h1 : liminf (fun m : ℕ ↦ ∑' b : ι m, Metric.ediam (t m b) ^ s) atTop ≤
        liminf (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (m + 1)) atTop :=
      liminf_le_liminf (Eventually.of_forall hsum_bound)
    rw [hpow0.liminf_eq] at h1
    exact h1
  exact nonpos_iff_eq_zero.mp (hliminf.trans hle0)

/-- **Hirst's Hausdorff dimension upper bound**: for any subset `B : Set ℕ`,
`dimH (divergentPartialQuotientSet B) ≤ ENNReal.ofReal (exponentOfConvergence B / 2)`. -/
theorem dimH_divergentPartialQuotientSet_le (B : Set ℕ) :
    dimH (divergentPartialQuotientSet B) ≤ ENNReal.ofReal (exponentOfConvergence B / 2) := by
  refine dimH_le fun d hd ↦ ?_
  by_contra! hlt
  have hlt_real : exponentOfConvergence B / 2 < (d : ℝ) := by
    by_contra! hle
    have hbad : (d : ℝ≥0∞) ≤ ENNReal.ofReal (exponentOfConvergence B / 2) := by
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle
    exact (not_le_of_gt hlt) hbad
  have h0 := hausdorffMeasure_divergentPartialQuotientSet_eq_zero B hlt_real
  rw [h0] at hd
  exact ENNReal.zero_ne_top hd

/-- Good's upper bound: `dimH (divergentPartialQuotientSet (Set.Ici 1)) ≤ 1 / 2`. -/
theorem dimH_divergentPartialQuotientSet_Ici_one_le :
    dimH (divergentPartialQuotientSet (Set.Ici 1)) ≤ 1 / 2 := by
  have h := dimH_divergentPartialQuotientSet_le (Set.Ici 1)
  rw [exponentOfConvergence_Ici_one] at h
  simpa [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two] using h

/-- Power-set upper bound: for `1 ≤ b`,
`dimH (divergentPartialQuotientSet ((· ^ b) '' Set.Ici 1)) ≤ ENNReal.ofReal (1 / (2 * b))`. -/
theorem dimH_divergentPartialQuotientSet_pow_le {b : ℕ} (hb : 1 ≤ b) :
    dimH (divergentPartialQuotientSet ((fun k : ℕ ↦ k ^ b) '' Set.Ici 1)) ≤
      ENNReal.ofReal (1 / (2 * (b : ℝ))) := by
  have h := dimH_divergentPartialQuotientSet_le ((fun k : ℕ ↦ k ^ b) '' Set.Ici 1)
  rw [exponentOfConvergence_pow hb] at h
  rwa [show (1 / (b : ℝ)) / 2 = 1 / (2 * (b : ℝ)) by ring] at h

/-- Square partial-quotient upper bound:
`dimH (divergentPartialQuotientSet ((· ^ 2) '' Set.Ici 1)) ≤ 1 / 4`. -/
theorem dimH_divergentPartialQuotientSet_sq_le :
    dimH (divergentPartialQuotientSet ((fun k : ℕ ↦ k ^ 2) '' Set.Ici 1)) ≤ 1 / 4 := by
  have h := dimH_divergentPartialQuotientSet_pow_le (b := 2) (by omega)
  refine h.trans_eq ?_
  norm_num [ENNReal.ofReal_div_of_pos]

/-- Zero Hausdorff dimension for dyadic partial quotients:
`dimH (divergentPartialQuotientSet ((2 ^ ·) '' Set.Ici 1)) = 0`. -/
theorem dimH_divergentPartialQuotientSet_two_pow :
    dimH (divergentPartialQuotientSet ((fun k : ℕ ↦ 2 ^ k) '' Set.Ici 1)) = 0 := by
  have h := dimH_divergentPartialQuotientSet_le ((fun k : ℕ ↦ 2 ^ k) '' Set.Ici 1)
  rw [exponentOfConvergence_two_pow, zero_div, ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.mp h

end HirstUpperBound

/-! ### Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The golden ratio `(√5 - 1) / 2` lies in `irrationalUnitInterval` yet outside
`divergentPartialQuotientSet (Set.Ici 1)`, and `divergentPartialQuotientSet` is nonempty for
`Set.Ici 1` and powers of `2`. -/
theorem golden_ratio_not_mem_divergentPartialQuotientSet :
    (√5 - 1) / 2 ∈ irrationalUnitInterval ∧
      (√5 - 1) / 2 ∉ divergentPartialQuotientSet (Set.Ici 1) ∧
      (divergentPartialQuotientSet (Set.Ici 1)).Nonempty ∧
      (divergentPartialQuotientSet ((fun k : ℕ ↦ 2 ^ k) '' Set.Ici 1)).Nonempty := by
  obtain ⟨heq, _, hlo, hhi, hirr0, hdig⟩ := golden_ratio_infEval_witness
  have hmemI : (√5 - 1) / 2 ∈ irrationalUnitInterval :=
    ⟨⟨by linarith, by linarith⟩, heq ▸ hirr0⟩
  have hnot : (√5 - 1) / 2 ∉ divergentPartialQuotientSet (Set.Ici 1) := fun ⟨_, _, ht⟩ ↦ by
    obtain ⟨n, hn1, hn2⟩ := ((ht.eventually_ge_atTop 2).and (eventually_ge_atTop 1)).exists
    rw [hdig n hn2] at hn1
    omega
  have hinf1 : (Set.Ici (1 : ℕ)).Infinite := Set.Ici_infinite 1
  have hinf2 : ((fun k : ℕ ↦ 2 ^ k) '' Set.Ici 1).Infinite :=
    (Set.Ici_infinite 1).image (pow_right_strictMono₀ (by omega : 1 < 2)).injective.injOn
  exact ⟨hmemI, hnot, divergentPartialQuotientSet_nonempty_of_infinite hinf1,
    divergentPartialQuotientSet_nonempty_of_infinite hinf2⟩

/-- Sharpness of `0 ≤ s` in `not_summable_rpow_neg_of_lt_exponentOfConvergence`: for finite
`B = ∅`, `exponentOfConvergence B = 0`, yet `Summable` holds at `s = -1 < 0`. -/
private theorem exponentOfConvergence_neg_sharpness_witness :
    (-1 : ℝ) < exponentOfConvergence ∅ ∧
      Summable fun k : (∅ : Set ℕ) ↦ ((k : ℕ) : ℝ) ^ (-(-1 : ℝ)) := by
  rw [exponentOfConvergence_empty]
  exact ⟨by norm_num, Summable.of_finite⟩

end Witnesses

end PaperLib.GenContFract
