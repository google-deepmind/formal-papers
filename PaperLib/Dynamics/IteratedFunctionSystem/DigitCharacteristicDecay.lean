/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.MeasureTheory.Geometric.FourierDimension
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

/-!
# Digit Characteristic Function Decay and Multiscale Linearization

One-step characteristic-function estimates and multiscale $C^2$ linearization bounds for the
Fourier transform of homogeneous self-similar Bernoulli measures $\mu = \pi_* \nu_p$ on
$\mathbb{R}$ associated with constant contraction ratio $a \in (0, 1)$, translations
$t : \iota \to \mathbb{R}$, and probability weights $p : \iota \to \mathbb{R}$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.homogCodingPrefix`, `Dynamics.homogFinPrefix`, `Dynamics.homogFinTrunc`: finite coding
  prefixes and truncated finite-word prefixes for homogeneous affine similarity systems.
- `Dynamics.mergePrefix`: concatenation map `(Fin k → ι) × (ℕ → ι) → (ℕ → ι)` preserving the
  i.i.d. Bernoulli product measure.
- `Dynamics.digitChar`: one-step digit characteristic function
  $\eta \mapsto \sum_i p_i \exp(-2\pi i \eta t_i)$.

## Main results

- `Dynamics.abs_homogCodingPrefix_le`, `Dynamics.abs_affineSimCodingMap_const_le`,
  `Dynamics.affineSimCodingMap_const_eq_prefix_add_shift`, `Dynamics.abs_homogFinTrunc_le`,
  `Dynamics.abs_homogFinPrefix_sub_homogFinTrunc_le`: geometric-series amplitude, prefix-shift,
  and tail-truncation bounds for homogeneous coding prefixes.
- `Dynamics.measurable_mergePrefix`, `Dynamics.map_mergePrefix_eq_bernoulliSymMeasure`:
  measurability and Bernoulli product invariance of prefix-tail concatenation.
- `Dynamics.norm_digitChar_le_one`, `Dynamics.norm_digitChar_sub_le`,
  `Dynamics.distInt_either_ge`, `Dynamics.norm_digitChar_le_of_distInt`: unit, Lipschitz, and
  nearest-integer separation decay bounds for `Dynamics.digitChar`.
- `Dynamics.norm_realMeasureFourier_bernoulliSelfSimilarMeasure_le_prod`: product upper bound
  for the Fourier transform of a homogeneous self-similar Bernoulli measure.
- `Dynamics.norm_realMeasureFourier_map_bernoulliSelfSimilarMeasure_linearization`: multiscale
  $C^2$ linearization inequality for nonlinear pushforwards $F_* \mu$.

## References

- P. Erdős, *On the smoothness properties of a family of Bernoulli convolutions*,
  Amer. J. Math. **62** (1940), 180–186, `doi:10.2307/2371446`.
- J.-P. Kahane, *Sur la distribution de certaines séries aléatoires*,
  Mém. Soc. Math. France **25** (1971), 107–114, `doi:10.24033/msmf.42`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press, 1995, `doi:10.1017/cbo9780511623813`.
- B. Solomyak, *Fourier decay for self-similar measures*,
  Proc. Amer. Math. Soc. **149** (2021), 3277–3291, `doi:10.1090/proc/15515`.
- B. Bárány, K. Simon, and B. Solomyak, *Self-similar and Self-affine Sets and Measures*,
  Mathematical Surveys and Monographs, Vol. 276, AMS, 2023, `doi:10.1090/surv/276`.
* Ralf Stephan, *Isaac's Condition (TU) is false*, arXiv:2610.21899 (2026) (source licensed
  under CC0 1.0).
* Related companion mechanization (arXiv:2610.21899): https://github.com/rwst/lean-code.
-/

public section

namespace Dynamics

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Homogeneous Coding Prefixes and Finite-Word Truncations -/

/-- Length-$d$ homogeneous coding prefix $\sum_{n < d} t_{\omega_n} a^n$ of an infinite
sequence $\omega : \mathbb{N} \to \iota$. -/
@[expose] noncomputable def homogCodingPrefix {ι : Type*} (t : ι → ℝ) (a : ℝ) (d : ℕ)
    (ω : ℕ → ι) : ℝ :=
  ∑ n ∈ Finset.range d, t (ω n) * a ^ n

/-- Definitional equality for `Dynamics.homogCodingPrefix`. -/
theorem homogCodingPrefix_def {ι : Type*} (t : ι → ℝ) (a : ℝ) (d : ℕ) (ω : ℕ → ι) :
    homogCodingPrefix t a d ω = ∑ n ∈ Finset.range d, t (ω n) * a ^ n := rfl

/-- The length-$0$ homogeneous coding prefix vanishes. -/
@[simp] theorem homogCodingPrefix_zero {ι : Type*} (t : ι → ℝ) (a : ℝ) (ω : ℕ → ι) :
    homogCodingPrefix t a 0 ω = 0 := by
  simp [homogCodingPrefix_def]

/-- Homogeneous coding prefix $\sum_{j < k} t_{w_j} a^j$ of a finite word
$w : \mathrm{Fin}\,k \to \iota$. -/
@[expose] noncomputable def homogFinPrefix {ι : Type*} (t : ι → ℝ) (a : ℝ) (k : ℕ)
    (w : Fin k → ι) : ℝ :=
  ∑ j : Fin k, t (w j) * a ^ (j : ℕ)

/-- Definitional equality for `Dynamics.homogFinPrefix`. -/
theorem homogFinPrefix_def {ι : Type*} (t : ι → ℝ) (a : ℝ) (k : ℕ) (w : Fin k → ι) :
    homogFinPrefix t a k w = ∑ j : Fin k, t (w j) * a ^ (j : ℕ) := rfl

/-- The length-$0$ finite-word homogeneous coding prefix vanishes. -/
@[simp] theorem homogFinPrefix_zero {ι : Type*} (t : ι → ℝ) (a : ℝ) (w : Fin 0 → ι) :
    homogFinPrefix t a 0 w = 0 := by
  simp [homogFinPrefix_def]

/-- Depth-$d$ truncation $\sum_{j < k,\, j < d} t_{w_j} a^j$ of a finite word
$w : \mathrm{Fin}\,k \to \iota$. -/
@[expose] noncomputable def homogFinTrunc {ι : Type*} (t : ι → ℝ) (a : ℝ) {k : ℕ} (d : ℕ)
    (w : Fin k → ι) : ℝ :=
  ∑ j : Fin k, if (j : ℕ) < d then t (w j) * a ^ (j : ℕ) else 0

/-- Definitional equality for `Dynamics.homogFinTrunc`. -/
theorem homogFinTrunc_def {ι : Type*} (t : ι → ℝ) (a : ℝ) {k : ℕ} (d : ℕ)
    (w : Fin k → ι) :
    homogFinTrunc t a d w =
      ∑ j : Fin k, if (j : ℕ) < d then t (w j) * a ^ (j : ℕ) else 0 := rfl

/-- The depth-$0$ truncation of a finite-word homogeneous coding prefix vanishes. -/
@[simp] theorem homogFinTrunc_zero {ι : Type*} (t : ι → ℝ) (a : ℝ) {k : ℕ} (w : Fin k → ι) :
    homogFinTrunc t a 0 w = 0 := by
  simp [homogFinTrunc_def]

/-- When $k \le d$, the depth-$d$ truncation agrees with the full finite-word prefix. -/
theorem homogFinPrefix_eq_homogFinTrunc {ι : Type*} {t : ι → ℝ} {a : ℝ} {k d : ℕ}
    (hkd : k ≤ d) (w : Fin k → ι) :
    homogFinPrefix t a k w = homogFinTrunc t a d w := by
  rw [homogFinPrefix_def, homogFinTrunc_def]
  exact Finset.sum_congr rfl fun j _ ↦
    (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le j.isLt hkd) h).symm

private lemma geom_sum_range_le {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (d : ℕ) :
    ∑ n ∈ Finset.range d, a ^ n ≤ 1 / (1 - a) := by
  rw [geom_sum_eq (ne_of_lt ha₁), ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg ha₀.le d)) (sub_pos.mpr ha₁).le

private lemma abs_sum_ite_mul_pow_le {α ι : Type*} [Fintype ι] (s : Finset α) (P : α → Prop)
    [DecidablePred P] (c : α → ι) (g : α → ℕ) (t : ι → ℝ) {a : ℝ} (ha₀ : 0 < a) :
    |∑ x ∈ s, if P x then t (c x) * a ^ (g x) else 0| ≤
      (∑ i : ι, |t i|) * ∑ x ∈ s, (if P x then a ^ (g x) else 0) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs
  · rw [abs_mul, abs_of_pos (pow_pos ha₀ (g x))]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (t i)) (Finset.mem_univ (c x)))
      (pow_nonneg ha₀.le (g x))
  · simp

/-- Geometric series bound for `Dynamics.homogCodingPrefix`. -/
theorem abs_homogCodingPrefix_le {ι : Type*} [Fintype ι] {t : ι → ℝ} {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (d : ℕ) (ω : ℕ → ι) :
    |homogCodingPrefix t a d ω| ≤ (∑ i : ι, |t i|) / (1 - a) := by
  rw [homogCodingPrefix_def]
  have h1 : |∑ n ∈ Finset.range d, t (ω n) * a ^ n| ≤
      (∑ i : ι, |t i|) * ∑ n ∈ Finset.range d, a ^ n := by
    simpa only [↓reduceIte, id_eq] using
      abs_sum_ite_mul_pow_le (Finset.range d) (fun _ ↦ True) ω id t ha₀
  have hnn : 0 ≤ ∑ i : ι, |t i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)
  exact h1.trans ((mul_le_mul_of_nonneg_left (geom_sum_range_le ha₀ ha₁ d) hnn).trans_eq
    (by ring))

private lemma wordMap_const_seqRestrict_zero {ι : Type*} (t : ι → ℝ) (a : ℝ) (ω : ℕ → ι)
    (d : ℕ) :
    wordMap (affineSimIFS (fun _ ↦ a) t) (seqRestrict ω d) 0 = homogCodingPrefix t a d ω := by
  induction d generalizing ω with
  | zero => simp [homogCodingPrefix_def]
  | succ d ih =>
    rw [seqRestrict_succ, wordMap_cons, Function.comp_apply, affineSimIFS_apply, ih,
      homogCodingPrefix_def, homogCodingPrefix_def, Finset.sum_range_succ', pow_zero, mul_one,
      Finset.mul_sum]
    refine congrArg (· + t (ω 0)) (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [seqShift_apply, pow_succ']; ring

/-- Global amplitude bound $|\pi(\omega)| \le (1 - a)^{-1} \sum_i |t_i|$ for the homogeneous
coding map. -/
theorem abs_affineSimCodingMap_const_le {ι : Type*} [Fintype ι] {t : ι → ℝ} {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (ω : ℕ → ι) :
    |affineSimCodingMap (fun _ ↦ a) t ω| ≤ (∑ i : ι, |t i|) / (1 - a) := by
  have h0 := tendsto_wordMap_zero_affineSimCodingMap (t := t) (fun _ ↦ ha₀) (fun _ ↦ ha₁) ω
  simp_rw [wordMap_const_seqRestrict_zero] at h0
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp h0)
    (Eventually.of_forall fun d ↦ abs_homogCodingPrefix_le ha₀ ha₁ d ω)

/-- Prefix-plus-shift decomposition of the homogeneous coding map at depth $k$. -/
theorem affineSimCodingMap_const_eq_prefix_add_shift {ι : Type*} [Finite ι]
    {t : ι → ℝ} {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (k : ℕ) (ω : ℕ → ι) :
    affineSimCodingMap (fun _ ↦ a) t ω =
      homogCodingPrefix t a k ω + a ^ k * affineSimCodingMap (fun _ ↦ a) t (fun n ↦ ω (n + k)) := by
  have hsumm := summable_affineSimCoding_term (t := t) (fun _ ↦ ha₀) (fun _ ↦ ha₁) ω
  simp_rw [Finset.prod_const, Finset.card_range] at hsumm
  rw [affineSimCodingMap_def]
  simp_rw [Finset.prod_const, Finset.card_range]
  rw [← hsumm.sum_add_tsum_nat_add k, homogCodingPrefix_def, affineSimCodingMap_def,
    ← tsum_mul_left]
  refine congrArg (_ + ·) (tsum_congr fun n ↦ ?_)
  simp only [Finset.prod_const, Finset.card_range]
  rw [add_comm n k, pow_add]; ring

/-- Geometric series bound for `Dynamics.homogFinTrunc`. -/
theorem abs_homogFinTrunc_le {ι : Type*} [Fintype ι] {t : ι → ℝ} {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) {k : ℕ} (d : ℕ) (w : Fin k → ι) :
    |homogFinTrunc t a d w| ≤ (∑ i : ι, |t i|) / (1 - a) := by
  rw [homogFinTrunc_def]
  have h1 := abs_sum_ite_mul_pow_le Finset.univ (fun j : Fin k ↦ (j : ℕ) < d) w Fin.val t ha₀
  have hgeom : (∑ j : Fin k, if (j : ℕ) < d then a ^ (j : ℕ) else 0) ≤ 1 / (1 - a) := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if n < d then a ^ n else 0) k]
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (geom_sum_range_le ha₀ ha₁ k)
    split_ifs <;> [exact le_rfl; exact pow_nonneg ha₀.le n]
  have hnn : 0 ≤ ∑ i : ι, |t i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)
  exact h1.trans ((mul_le_mul_of_nonneg_left hgeom hnn).trans_eq (by ring))

/-- Tail approximation bound between `Dynamics.homogFinPrefix` and `Dynamics.homogFinTrunc`. -/
theorem abs_homogFinPrefix_sub_homogFinTrunc_le {ι : Type*} [Fintype ι] {t : ι → ℝ} {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) {k : ℕ} (d : ℕ) (w : Fin k → ι) :
    |homogFinPrefix t a k w - homogFinTrunc t a d w| ≤ (∑ i : ι, |t i|) * a ^ d / (1 - a) := by
  rw [homogFinPrefix_def, homogFinTrunc_def, ← Finset.sum_sub_distrib]
  have hdiff : (∑ j : Fin k, (t (w j) * a ^ (j : ℕ) -
      if (j : ℕ) < d then t (w j) * a ^ (j : ℕ) else 0)) =
      ∑ j : Fin k, if d ≤ (j : ℕ) then t (w j) * a ^ (j : ℕ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | omega | ring
  rw [hdiff]
  have h1 := abs_sum_ite_mul_pow_le Finset.univ (fun j : Fin k ↦ d ≤ (j : ℕ)) w Fin.val t ha₀
  have htail : (∑ j : Fin k, if d ≤ (j : ℕ) then a ^ (j : ℕ) else 0) ≤ a ^ d / (1 - a) := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if d ≤ n then a ^ n else 0) k, ← Finset.sum_filter]
    have hsub : (∑ n ∈ (Finset.range k).filter (d ≤ ·), a ^ n) =
        ∑ m ∈ Finset.range (k - d), a ^ (m + d) :=
      Finset.sum_nbij (· - d)
        (fun n hn ↦ Finset.mem_range.mpr
          (Nat.sub_lt_sub_right (Finset.mem_filter.mp hn).2
            (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)))
        (fun n₁ hn₁ n₂ hn₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hn₁).2; have h2 := (Finset.mem_filter.mp hn₂).2
          dsimp at h1 h2 h; omega)
        (fun m hm ↦ ⟨m + d, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hm)),
            Nat.le_add_left d m⟩, Nat.add_sub_cancel m d⟩)
        (fun n hn ↦ by rw [Nat.sub_add_cancel (Finset.mem_filter.mp hn).2])
    rw [hsub]
    calc (∑ m ∈ Finset.range (k - d), a ^ (m + d))
        = a ^ d * ∑ m ∈ Finset.range (k - d), a ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m d, pow_add]
      _ ≤ a ^ d * (1 / (1 - a)) :=
          mul_le_mul_of_nonneg_left (geom_sum_range_le ha₀ ha₁ (k - d)) (pow_nonneg ha₀.le d)
      _ = a ^ d / (1 - a) := by ring
  have hnn : 0 ≤ ∑ i : ι, |t i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)
  exact h1.trans ((mul_le_mul_of_nonneg_left htail hnn).trans_eq (by ring))

/-! ### Section 2: Prefix-Tail Concatenation and Bernoulli Product Invariance -/

/-- Concatenation of a finite prefix `q.1 : Fin k → ι` with an infinite tail `q.2 : ℕ → ι`. -/
@[expose] def mergePrefix {ι : Type*} (k : ℕ) (q : (Fin k → ι) × (ℕ → ι)) (n : ℕ) : ι :=
  if hn : n < k then q.1 ⟨n, hn⟩ else q.2 (n - k)

/-- Definitional equality for `Dynamics.mergePrefix`. -/
theorem mergePrefix_def {ι : Type*} (k : ℕ) (q : (Fin k → ι) × (ℕ → ι)) (n : ℕ) :
    mergePrefix k q n = if hn : n < k then q.1 ⟨n, hn⟩ else q.2 (n - k) := rfl

/-- Evaluating `Dynamics.mergePrefix` at an index `n < k` selects from the finite prefix. -/
@[simp] theorem mergePrefix_apply_lt {ι : Type*} (k : ℕ) (q : (Fin k → ι) × (ℕ → ι)) {n : ℕ}
    (hn : n < k) : mergePrefix k q n = q.1 ⟨n, hn⟩ := by
  rw [mergePrefix_def]; split_ifs; rfl

/-- Evaluating `Dynamics.mergePrefix` at an index `k ≤ n` selects from the infinite tail. -/
@[simp] theorem mergePrefix_apply_ge {ι : Type*} (k : ℕ) (q : (Fin k → ι) × (ℕ → ι)) {n : ℕ}
    (hn : k ≤ n) : mergePrefix k q n = q.2 (n - k) := by
  have hnot : ¬ n < k := not_lt.mpr hn
  rw [mergePrefix_def]; split_ifs; rfl

/-- Measurability of `Dynamics.mergePrefix`. -/
theorem measurable_mergePrefix {ι : Type*} [MeasurableSpace ι] (k : ℕ) :
    Measurable (mergePrefix k : (Fin k → ι) × (ℕ → ι) → ℕ → ι) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  by_cases hn : n < k
  · have heq : (fun q : (Fin k → ι) × (ℕ → ι) ↦ mergePrefix k q n) =
        fun q ↦ q.1 ⟨n, hn⟩ := funext fun q ↦ mergePrefix_apply_lt k q hn
    rw [heq]; exact (measurable_pi_apply (⟨n, hn⟩ : Fin k)).comp measurable_fst
  · have heq : (fun q : (Fin k → ι) × (ℕ → ι) ↦ mergePrefix k q n) =
        fun q ↦ q.2 (n - k) := funext fun q ↦ mergePrefix_apply_ge k q (not_lt.mp hn)
    rw [heq]; exact (measurable_pi_apply (n - k)).comp measurable_snd

private lemma isProbabilityMeasure_discreteWeights {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
  ⟨by
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp₀ i), hp₁]⟩

private lemma isProbabilityMeasure_bernoulliSymMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliSymMeasure p) := by
  have _ : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
    isProbabilityMeasure_discreteWeights hp₀ hp₁
  rw [bernoulliSymMeasure_def]
  infer_instance

private lemma isProbabilityMeasure_bernoulliSelfSimilarMeasure
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {p t : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    IsProbabilityMeasure (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p) := by
  have _ : IsProbabilityMeasure (bernoulliSymMeasure p) :=
    isProbabilityMeasure_bernoulliSymMeasure hp₀ hp₁
  have hφ : Measurable (affineSimCodingMap (fun _ ↦ a) t) :=
    measurable_affineSimCodingMap (fun _ ↦ ha₀) (fun _ ↦ ha₁)
  rw [bernoulliSelfSimilarMeasure_def, Measure.isProbabilityMeasure_map_iff hφ.aemeasurable]
  infer_instance

/-- Pushing forward the product of the $k$-fold discrete product measure and
`Dynamics.bernoulliSymMeasure p` along `Dynamics.mergePrefix k` recovers
`Dynamics.bernoulliSymMeasure p`. -/
theorem map_mergePrefix_eq_bernoulliSymMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (k : ℕ) :
    ((Measure.pi fun _ : Fin k ↦ ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i).prod
      (bernoulliSymMeasure p)).map (mergePrefix k) = bernoulliSymMeasure p := by
  classical
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_discreteWeights hp₀ hp₁
  rw [bernoulliSymMeasure_def]
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  rw [Measure.map_apply (measurable_mergePrefix k)
    (MeasurableSet.pi s.countable_toSet fun n hn ↦ hu n hn)]
  let t₁ : Fin k → Set ι := fun j ↦ if (j : ℕ) ∈ s then u (j : ℕ) else Set.univ
  let A : Set (Fin k → ι) := Set.univ.pi t₁
  let s₂ : Finset ℕ := (s.filter (fun n ↦ ¬ n < k)).image (fun n ↦ n - k)
  let B : Set (ℕ → ι) := Set.pi (s₂ : Set ℕ) (fun m ↦ u (m + k))
  have hs₂_mem : ∀ m : ℕ, m ∈ s₂ ↔ m + k ∈ s := fun m ↦ by
    simp only [s₂, Finset.mem_image, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨n, ⟨hns, hkn⟩, e⟩ ↦ e ▸ (Nat.sub_add_cancel hkn).symm ▸ hns,
      fun hm ↦ ⟨m + k, ⟨hm, Nat.le_add_left k m⟩, Nat.add_sub_cancel m k⟩⟩
  have hpre : mergePrefix k ⁻¹' Set.pi (s : Set ℕ) u = A ×ˢ B := by
    ext ⟨w, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      forall_true_left, hs₂_mem, A, B, t₁]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun m hm ↦ ?_⟩, fun ⟨hw, hω⟩ n hn ↦ ?_⟩
    · split_ifs with hj
      · simpa [mergePrefix_def, j.isLt] using h (j : ℕ) hj
      · exact Set.mem_univ _
    · have hnot : ¬ (m + k < k) := by omega
      simpa [mergePrefix_def, hnot, Nat.add_sub_cancel] using h (m + k) hm
    · by_cases hnk : n < k
      · have hwj := hw ⟨n, hnk⟩; simp only [hn, ↓reduceIte] at hwj
        simpa [mergePrefix_def, hnk] using hwj
      · have hsub : n - k + k = n := Nat.sub_add_cancel (not_lt.mp hnk)
        have hωm := hω (n - k) (by rwa [hsub]); rw [hsub] at hωm
        simpa [mergePrefix_def, hnk] using hωm
  have hA : (Measure.pi fun _ : Fin k ↦ μ₀) A = ∏ n ∈ s.filter (· < k), μ₀ (u n) := by
    rw [Measure.pi_pi]
    have hprod_fin : (∏ j : Fin k, μ₀ (t₁ j)) =
        ∏ n ∈ Finset.range k, (if n ∈ s then μ₀ (u n) else 1) := by
      trans ∏ j : Fin k, (if (j : ℕ) ∈ s then μ₀ (u (j : ℕ)) else 1)
      · exact Finset.prod_congr rfl fun j _ ↦ by dsimp [t₁]; split_ifs <;> simp
      · exact Fin.prod_univ_eq_prod_range (fun n ↦ if n ∈ s then μ₀ (u n) else 1) k
    rw [hprod_fin, ← Finset.prod_filter (p := fun n ↦ n ∈ s)]
    exact Finset.prod_congr (by ext n; simp [Finset.mem_filter, Finset.mem_range, and_comm])
      fun _ _ ↦ rfl
  have hB : Measure.infinitePi (fun _ : ℕ ↦ μ₀) B =
      ∏ n ∈ s.filter (fun n ↦ ¬ n < k), μ₀ (u n) := by
    rw [Measure.infinitePi_pi _ fun m hm ↦ hu (m + k) ((hs₂_mem m).mp hm)]
    refine Finset.prod_nbij (· + k)
      (fun m hm ↦ Finset.mem_filter.mpr ⟨(hs₂_mem m).mp hm, by omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun n hn ↦ ⟨n - k, (hs₂_mem (n - k)).mpr (by
        rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hn).2)]
        exact (Finset.mem_filter.mp hn).1),
        Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hn).2)⟩)
      (fun _ _ ↦ rfl)
  rw [hpre, Measure.prod_prod, hA, hB, Finset.prod_filter_mul_prod_filter_not]

/-! ### Section 3: Digit Characteristic Function and Product Bound -/

/-- One-step digit characteristic function
$\eta \mapsto \sum_{i \in \iota} p_i \exp(-2\pi \sqrt{-1}\, \eta t_i)$. -/
@[expose] noncomputable def digitChar {ι : Type*} [Fintype ι] (p t : ι → ℝ) (η : ℝ) : ℂ :=
  ∑ i : ι, (p i : ℂ) * Complex.exp (-2 * Real.pi * η * t i * Complex.I)

/-- Definitional equality for `Dynamics.digitChar`. -/
theorem digitChar_def {ι : Type*} [Fintype ι] (p t : ι → ℝ) (η : ℝ) :
    digitChar p t η = ∑ i : ι, (p i : ℂ) * Complex.exp (-2 * Real.pi * η * t i * Complex.I) := rfl

/-- Evaluating `Dynamics.digitChar` at frequency $0$ yields the sum of the weights. -/
@[simp] theorem digitChar_zero_freq {ι : Type*} [Fintype ι] (p t : ι → ℝ) :
    digitChar p t 0 = ∑ i : ι, (p i : ℂ) := by
  simp [digitChar_def]

private lemma exp_neg_two_pi_mul_eq (x ξ : ℝ) :
    Complex.exp (-((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) =
      CircleMethod.stdExp (-(x * ξ)) := by
  rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring

private lemma norm_exp_neg_two_pi_mul_I (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * x * Complex.I)‖ = 1 := by
  rw [show (-2 * Real.pi * x * Complex.I : ℂ) =
    -((2 * Real.pi * x * 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    exp_neg_two_pi_mul_eq, CircleMethod.norm_stdExp]

private lemma norm_exp_neg_two_pi_mul_mul_I (x y : ℝ) :
    ‖Complex.exp (-2 * Real.pi * x * y * Complex.I)‖ = 1 := by
  rw [show (-2 * Real.pi * x * y * Complex.I : ℂ) = -2 * Real.pi * (x * y : ℝ) * Complex.I by
    push_cast; ring, norm_exp_neg_two_pi_mul_I]

/-- Unit upper bound $\|\phi_{p,t}(\eta)\| \le 1$ on the digit characteristic function. -/
theorem norm_digitChar_le_one {ι : Type*} [Fintype ι] {p t : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (η : ℝ) :
    ‖digitChar p t η‖ ≤ 1 := by
  rw [digitChar_def]
  refine (norm_sum_le _ _).trans_eq ((Finset.sum_congr rfl fun i _ ↦ ?_).trans hp₁)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀ i),
    norm_exp_neg_two_pi_mul_mul_I, mul_one]

/-- Global Lipschitz bound for `Dynamics.digitChar`. -/
theorem norm_digitChar_sub_le {ι : Type*} [Fintype ι] {p t : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (η₁ η₂ : ℝ) :
    ‖digitChar p t η₁ - digitChar p t η₂‖ ≤ 2 * Real.pi * (∑ i : ι, |t i|) * |η₁ - η₂| := by
  rw [digitChar_def, digitChar_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : ι, ‖(p i : ℂ) * Complex.exp (-2 * Real.pi * η₁ * t i * Complex.I) -
          (p i : ℂ) * Complex.exp (-2 * Real.pi * η₂ * t i * Complex.I)‖
      ≤ ∑ i : ι, p i * (2 * Real.pi * (∑ j : ι, |t j|) * |η₁ - η₂|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀ i)]
        refine mul_le_mul_of_nonneg_left ?_ (hp₀ i)
        have h := CircleMethod.norm_stdExp_sub_stdExp_le (-η₁ * t i) (-η₂ * t i)
        rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def,
          show 2 * Real.pi * Complex.I * ((-η₁ * t i : ℝ) : ℂ) =
            -2 * Real.pi * η₁ * t i * Complex.I by push_cast; ring,
          show 2 * Real.pi * Complex.I * ((-η₂ * t i : ℝ) : ℂ) =
            -2 * Real.pi * η₂ * t i * Complex.I by push_cast; ring] at h
        refine h.trans ?_
        rw [show (-η₁ * t i) - (-η₂ * t i) = -t i * (η₁ - η₂) by ring, abs_mul, abs_neg]
        calc 2 * Real.pi * (|t i| * |η₁ - η₂|)
            = (2 * Real.pi * |η₁ - η₂|) * |t i| := by ring
          _ ≤ (2 * Real.pi * |η₁ - η₂|) * (∑ j : ι, |t j|) := mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i))
              (by positivity)
          _ = 2 * Real.pi * (∑ j : ι, |t j|) * |η₁ - η₂| := by ring
    _ = 2 * Real.pi * (∑ i : ι, |t i|) * |η₁ - η₂| := by rw [← Finset.sum_mul, hp₁, one_mul]

private lemma homogCodingPrefix_mergePrefix {ι : Type*} (t : ι → ℝ) (a : ℝ) (k : ℕ)
    (w : Fin k → ι) (ω : ℕ → ι) :
    homogCodingPrefix t a k (mergePrefix k (w, ω)) = homogFinPrefix t a k w := by
  rw [homogCodingPrefix_def, homogFinPrefix_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mergePrefix_apply_lt k (w, ω) j.isLt]

private lemma shift_mergePrefix {ι : Type*} (k : ℕ) (w : Fin k → ι) (ω : ℕ → ι) :
    (fun n : ℕ ↦ mergePrefix k (w, ω) (n + k)) = ω := by
  ext n; rw [mergePrefix_apply_ge k (w, ω) (Nat.le_add_left k n), Nat.add_sub_cancel]

private lemma integrable_stdExp_comp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun x ↦ CircleMethod.stdExp (g x)) μ :=
  Integrable.of_bound (CircleMethod.continuous_stdExp.measurable.comp hg).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [CircleMethod.norm_stdExp])

private lemma realMeasureFourier_bernoulliSelfSimilarMeasure_eq_range_prod
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {p t : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (k : ℕ) (ξ : ℝ) :
    MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p) ξ =
      (∏ n ∈ Finset.range k, digitChar p t (a ^ n * ξ)) *
        MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
          (a ^ k * ξ) := by
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_discreteWeights hp₀ hp₁
  set μ_fin : Measure (Fin k → ι) := Measure.pi fun _ : Fin k ↦ μ₀
  set ν : Measure (ℕ → ι) := bernoulliSymMeasure p
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliSymMeasure hp₀ hp₁
  set φ : (ℕ → ι) → ℝ := affineSimCodingMap (fun _ ↦ a) t
  have hφ : Measurable φ := measurable_affineSimCodingMap (fun _ ↦ ha₀) (fun _ ↦ ha₁)
  have hcont_exp : Continuous fun x : ℝ ↦ CircleMethod.stdExp (-(x * ξ)) :=
    CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const).neg
  have haesm_comp : AEStronglyMeasurable
      (fun y : ℕ → ι ↦ CircleMethod.stdExp (-(φ y * ξ)))
      ((μ_fin.prod ν).map (mergePrefix k)) :=
    (hcont_exp.measurable.comp hφ).aestronglyMeasurable
  conv_lhs => rw [MeasureTheory.realMeasureFourier_def, bernoulliSelfSimilarMeasure_def]
  simp_rw [exp_neg_two_pi_mul_eq]
  rw [integral_map hφ.aemeasurable hcont_exp.aestronglyMeasurable,
    ← map_mergePrefix_eq_bernoulliSymMeasure hp₀ hp₁ k,
    integral_map (measurable_mergePrefix k).aemeasurable haesm_comp]
  have hint_prod : Integrable (fun q : (Fin k → ι) × (ℕ → ι) ↦
      CircleMethod.stdExp (-(φ (mergePrefix k q) * ξ)))
      (μ_fin.prod ν) :=
    integrable_stdExp_comp _ ((hφ.comp (measurable_mergePrefix k)).mul_const ξ).neg
  rw [integral_prod _ hint_prod]
  have hsplit : ∀ (w : Fin k → ι) (ω : ℕ → ι),
      CircleMethod.stdExp (-(φ (mergePrefix k (w, ω)) * ξ)) =
        Complex.exp (-((2 * Real.pi * homogFinPrefix t a k w * ξ : ℝ) : ℂ) * Complex.I) *
          CircleMethod.stdExp (-(φ ω * (a ^ k * ξ))) := by
    intro w ω; dsimp [φ]
    rw [← exp_neg_two_pi_mul_eq, ← exp_neg_two_pi_mul_eq,
      affineSimCodingMap_const_eq_prefix_add_shift ha₀ ha₁ k (mergePrefix k (w, ω)),
      homogCodingPrefix_mergePrefix, shift_mergePrefix, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hsplit, integral_const_mul, integral_mul_const]
  congr 1
  · have hprod_exp : ∀ w : Fin k → ι,
        Complex.exp (-((2 * Real.pi * homogFinPrefix t a k w * ξ : ℝ) : ℂ) * Complex.I) =
          ∏ j : Fin k, Complex.exp (-2 * Real.pi * (a ^ (j : ℕ) * ξ) * t (w j) * Complex.I) := by
      intro w
      rw [homogFinPrefix_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul,
        ← Complex.exp_sum]
      exact congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ by push_cast; ring)
    simp_rw [hprod_exp]
    rw [integral_fintype_prod_eq_prod (fun (j : Fin k) (x : ι) ↦
      Complex.exp (-2 * Real.pi * (a ^ (j : ℕ) * ξ) * t x * Complex.I)),
      ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hint_j : Integrable (fun x : ι ↦
        Complex.exp (-2 * Real.pi * (a ^ (j : ℕ) * ξ) * t x * Complex.I))
        (Measure.sum fun i : ι ↦ ENNReal.ofReal (p i) • Measure.dirac i) := by
      rw [Measure.sum_fintype]
      exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul] using
            (norm_exp_neg_two_pi_mul_mul_I (a ^ (j : ℕ) * ξ) (t x)).le)
    dsimp [μ₀]
    rw [← Measure.sum_fintype, integral_sum_measure hint_j, tsum_fintype, digitChar_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp₀ i), Complex.real_smul]
    congr 2; push_cast; ring
  · rw [MeasureTheory.realMeasureFourier_def, bernoulliSelfSimilarMeasure_def]
    simp_rw [exp_neg_two_pi_mul_eq]
    have hcont_k : Continuous fun x : ℝ ↦ CircleMethod.stdExp (-(x * (a ^ k * ξ))) :=
      CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const).neg
    exact (integral_map hφ.aemeasurable hcont_k.aestronglyMeasurable).symm

/-- Product upper bound for the Fourier transform of a homogeneous self-similar Bernoulli
measure over any finite set of frequencies $s \subset \mathbb{N}$. -/
theorem norm_realMeasureFourier_bernoulliSelfSimilarMeasure_le_prod
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {p t : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (s : Finset ℕ) (ξ : ℝ) :
    ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p) ξ‖ ≤
      ∏ n ∈ s, ‖digitChar p t (a ^ n * ξ)‖ := by
  have _ : IsProbabilityMeasure (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p) :=
    isProbabilityMeasure_bernoulliSelfSimilarMeasure hp₀ hp₁ ha₀ ha₁
  let k : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range k := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  rw [realMeasureFourier_bernoulliSelfSimilarMeasure_eq_range_prod hp₀ hp₁ ha₀ ha₁ k ξ,
    norm_mul, norm_prod]
  have hrange_le :
      (∏ n ∈ Finset.range k, ‖digitChar p t (a ^ n * ξ)‖) ≤
        ∏ n ∈ s, ‖digitChar p t (a ^ n * ξ)‖ := by
    rw [← Finset.prod_sdiff hsub]
    refine (mul_le_mul_of_nonneg_right
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_digitChar_le_one hp₀ hp₁ _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans (one_mul _).le
  exact ((mul_le_mul_of_nonneg_left (MeasureTheory.norm_realMeasureFourier_le_one _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_one _)).trans hrange_le

/-! ### Section 4: Nearest-Integer Separation and Characteristic-Function Decay -/

/-- If two real numbers satisfy $2\delta_0 \le |v_2 - v_1| \le 1 - 2\delta_0$, at least one lies
at distance $\ge \delta_0$ from the integers. -/
theorem distInt_either_ge {v₁ v₂ δ₀ : ℝ}
    (h₁ : 2 * δ₀ ≤ |v₂ - v₁|) (h₂ : |v₂ - v₁| ≤ 1 - 2 * δ₀) :
    δ₀ ≤ Real.distInt v₁ ∨ δ₀ ≤ Real.distInt v₂ := by
  by_contra h
  obtain ⟨hm₁, hm₂⟩ := not_or.mp h
  rw [not_le, Real.distInt_def] at hm₁ hm₂
  by_cases hm : round v₁ = round v₂
  · have htri : |v₂ - v₁| ≤ |v₂ - (round v₂ : ℤ)| + |v₁ - (round v₁ : ℤ)| := by
      rw [hm, show v₂ - v₁ = (v₂ - (round v₂ : ℤ)) - (v₁ - (round v₂ : ℤ)) by ring]
      exact abs_sub _ _
    linarith
  · have hm_ge : (1 : ℝ) ≤ |((round v₂ : ℤ) : ℝ) - (round v₁ : ℤ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
    have htri : |((round v₂ : ℤ) : ℝ) - (round v₁ : ℤ)| ≤
        |v₂ - v₁| + |v₂ - (round v₂ : ℤ)| + |v₁ - (round v₁ : ℤ)| := by
      rw [show ((round v₂ : ℤ) : ℝ) - (round v₁ : ℤ) =
        (v₂ - v₁) - (v₂ - (round v₂ : ℤ)) + (v₁ - (round v₁ : ℤ)) by ring]
      linarith [abs_sub (v₂ - v₁) (v₂ - (round v₂ : ℤ)),
        abs_add_le ((v₂ - v₁) - (v₂ - (round v₂ : ℤ))) (v₁ - (round v₁ : ℤ))]
    linarith

private lemma sin_sq_pi_ge_of_distInt {β δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdist : δ₀ ≤ Real.distInt β) :
    Real.sin (Real.pi * δ₀) ^ 2 ≤ Real.sin (Real.pi * β) ^ 2 := by
  set k : ℤ := round β
  have hk_eq : |β - k| = Real.distInt β := (Real.distInt_def β).symm
  have hk_half : |β - k| ≤ 1 / 2 := hk_eq ▸ Real.distInt_le_half β
  have hk_ge : δ₀ ≤ |β - k| := hk_eq ▸ hdist
  have hpow1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hsin_shift : Real.sin (Real.pi * β) ^ 2 = Real.sin (Real.pi * |β - k|) ^ 2 := by
    rw [show Real.pi * β = Real.pi * (β - k) + k * Real.pi by ring, Real.sin_add_int_mul_pi]
    rcases le_total 0 (β - k) with h | h
    · rw [mul_pow, hpow1, one_mul, abs_of_nonneg h]
    · rw [mul_pow, hpow1, one_mul, abs_of_nonpos h, mul_neg, Real.sin_neg, neg_sq]
  rw [hsin_shift]
  have hpi₀ : 0 ≤ Real.pi * δ₀ := mul_nonneg Real.pi_pos.le hδ₀.le
  have hpi₁ : Real.pi * δ₀ ≤ Real.pi * |β - k| := mul_le_mul_of_nonneg_left hk_ge Real.pi_pos.le
  have hpi₂ : Real.pi * |β - k| ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left hk_half Real.pi_pos.le).trans_eq (by ring)
  have hpi_half : 0 ≤ Real.pi / 2 := by positivity
  exact pow_le_pow_left₀
    (Real.sin_nonneg_of_nonneg_of_le_pi hpi₀
      (hpi₁.trans (hpi₂.trans (half_le_self Real.pi_pos.le))))
    (Real.strictMonoOn_sin.monotoneOn
      ⟨(neg_nonpos.mpr hpi_half).trans hpi₀, hpi₁.trans hpi₂⟩
      ⟨(neg_nonpos.mpr hpi_half).trans (hpi₀.trans hpi₁), hpi₂⟩ hpi₁) 2

private lemma norm_pair_char_le {p₁ p₂ β δ₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp12 : p₁ + p₂ ≤ 1) (hδ₀ : 0 < δ₀) (hdist : δ₀ ≤ Real.distInt β) :
    ‖(p₁ : ℂ) + (p₂ : ℂ) * Complex.exp (-2 * Real.pi * β * Complex.I)‖ ≤
      p₁ + p₂ - 2 * (min p₁ p₂) ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 := by
  set w : ℂ := (p₁ : ℂ) + (p₂ : ℂ) * Complex.exp (-2 * Real.pi * β * Complex.I)
  have hexp : Complex.exp (-2 * Real.pi * β * Complex.I) =
      (Real.cos (2 * Real.pi * β) : ℂ) - (Real.sin (2 * Real.pi * β) : ℂ) * Complex.I := by
    rw [show (-2 * Real.pi * β * Complex.I : ℂ) = (-(2 * Real.pi * β) : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hw_re : w.re = p₁ + p₂ * Real.cos (2 * Real.pi * β) := by
    dsimp [w]; rw [hexp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hw_im : w.im = -p₂ * Real.sin (2 * Real.pi * β) := by
    dsimp [w]; rw [hexp]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hnorm_sq : ‖w‖ ^ 2 = (p₁ + p₂) ^ 2 - 4 * p₁ * p₂ * Real.sin (Real.pi * β) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
    have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * β)
    have hcos2 : Real.cos (2 * Real.pi * β) = 1 - 2 * Real.sin (Real.pi * β) ^ 2 := by
      rw [show 2 * Real.pi * β = 2 * (Real.pi * β) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    linear_combination p₂ ^ 2 * htrig + 2 * p₁ * p₂ * hcos2
  set m : ℝ := min p₁ p₂
  set S : ℝ := p₁ + p₂
  set A : ℝ := m ^ 2 * Real.sin (Real.pi * δ₀) ^ 2
  have hm₀ : 0 ≤ m := le_min hp₁ hp₂
  have hm_sq : m ^ 2 ≤ p₁ * p₂ := by nlinarith [min_le_left p₁ p₂, min_le_right p₁ p₂]
  have h4A_le : 4 * A ≤ 4 * p₁ * p₂ * Real.sin (Real.pi * β) ^ 2 := by
    calc 4 * A = (4 * m ^ 2) * Real.sin (Real.pi * δ₀) ^ 2 := by dsimp [A]; ring
      _ ≤ (4 * (p₁ * p₂)) * Real.sin (Real.pi * β) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_sq (by norm_num))
            (sin_sq_pi_ge_of_distInt hδ₀ hdist) (sq_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg hp₁ hp₂))
      _ = 4 * p₁ * p₂ * Real.sin (Real.pi * β) ^ 2 := by ring
  have hA₀ : 0 ≤ A := mul_nonneg (sq_nonneg m) (sq_nonneg _)
  have h2m_le : 2 * m ≤ S := by linarith [min_le_left p₁ p₂, min_le_right p₁ p₂]
  have hA_le_m2 : A ≤ m ^ 2 := mul_le_of_le_one_right (sq_nonneg m) (Real.sin_sq_le_one _)
  have h2A_le_S : 2 * A ≤ S := by nlinarith [hm₀, h2m_le, hA_le_m2, hp12]
  have hsq_le : ‖w‖ ^ 2 ≤ (S - 2 * A) ^ 2 := by nlinarith [hnorm_sq, h4A_le, hA₀, hp12]
  rw [show S - 2 * m ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 = S - 2 * A by dsimp [A]; ring]
  exact (abs_le_of_sq_le_sq' hsq_le (sub_nonneg.mpr h2A_le_S)).2

/-- Quantitative decay of `Dynamics.digitChar` when $\eta (t_{i_2} - t_{i_1})$ is bounded
away from $\mathbb{Z}$ by $\delta_0 > 0$. -/
theorem norm_digitChar_le_of_distInt {ι : Type*} [Fintype ι] {p t : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {i₁ i₂ : ι} (hi₁₂ : i₁ ≠ i₂) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η : ℝ} (hdist : δ₀ ≤ Real.distInt (η * (t i₂ - t i₁))) :
    ‖digitChar p t η‖ ≤ 1 - 2 * (min (p i₁) (p i₂)) ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 := by
  classical
  let z : ι → ℂ := fun i ↦ Complex.exp (-2 * Real.pi * η * t i * Complex.I)
  let s' : Finset ι := (Finset.univ.erase i₁).erase i₂
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩
  have hsum_p : p i₁ + p i₂ + ∑ i ∈ s', p i = 1 := by
    rw [add_assoc, Finset.add_sum_erase _ p hi₂_mem, Finset.add_sum_erase _ p (Finset.mem_univ i₁)]
    exact hp₁
  have hsum_c : digitChar p t η = ((p i₁ : ℂ) * z i₁ + (p i₂ : ℂ) * z i₂) +
      ∑ i ∈ s', (p i : ℂ) * z i := by
    rw [digitChar_def, add_assoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ hi₂_mem]
  have hpair_eq : (p i₁ : ℂ) * z i₁ + (p i₂ : ℂ) * z i₂ =
      z i₁ * ((p i₁ : ℂ) + (p i₂ : ℂ) *
        Complex.exp (-2 * Real.pi * (η * (t i₂ - t i₁)) * Complex.I)) := by
    rw [mul_add, mul_comm (z i₁) (p i₁ : ℂ), mul_left_comm (z i₁) (p i₂ : ℂ)]
    congr 2; dsimp [z]; rw [← Complex.exp_add]; congr 1; ring
  have hnorm_pair : ‖(p i₁ : ℂ) * z i₁ + (p i₂ : ℂ) * z i₂‖ ≤
      p i₁ + p i₂ - 2 * (min (p i₁) (p i₂)) ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 := by
    rw [hpair_eq, norm_mul, show ‖z i₁‖ = 1 from norm_exp_neg_two_pi_mul_mul_I η (t i₁), one_mul]
    have hp12 : p i₁ + p i₂ ≤ 1 := by
      have hs'_nn : 0 ≤ ∑ i ∈ s', p i := Finset.sum_nonneg fun i _ ↦ hp₀ i
      linarith
    rw [show (-2 * Real.pi * (η * (t i₂ - t i₁)) * Complex.I : ℂ) =
      -2 * Real.pi * ((η * (t i₂ - t i₁) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact norm_pair_char_le (hp₀ i₁) (hp₀ i₂) hp12 hδ₀ hdist
  have hnorm_rest : ‖∑ i ∈ s', (p i : ℂ) * z i‖ ≤ ∑ i ∈ s', p i := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀ i),
      show ‖z i‖ = 1 from norm_exp_neg_two_pi_mul_mul_I η (t i), mul_one]
  calc ‖digitChar p t η‖
      = ‖((p i₁ : ℂ) * z i₁ + (p i₂ : ℂ) * z i₂) + ∑ i ∈ s', (p i : ℂ) * z i‖ := by
        rw [hsum_c]
    _ ≤ ‖(p i₁ : ℂ) * z i₁ + (p i₂ : ℂ) * z i₂‖ + ‖∑ i ∈ s', (p i : ℂ) * z i‖ :=
        norm_add_le _ _
    _ ≤ (p i₁ + p i₂ - 2 * (min (p i₁) (p i₂)) ^ 2 * Real.sin (Real.pi * δ₀) ^ 2) +
          ∑ i ∈ s', p i := add_le_add hnorm_pair hnorm_rest
    _ = 1 - 2 * (min (p i₁) (p i₂)) ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 := by linarith

/-! ### Section 5: Multiscale $C^2$ Linearization for Nonlinear Pushforwards -/

private lemma abs_sub_linear_le_of_deriv_le {F : ℝ → ℝ}
    (hDiffF : Differentiable ℝ F) (hDiffF' : Differentiable ℝ (deriv F))
    {R C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hF'' : ∀ z ∈ Set.Icc (-R) R, |deriv (deriv F) z| ≤ C₂)
    {x h : ℝ} (hx : x ∈ Set.Icc (-R) R) (hxh : x + h ∈ Set.Icc (-R) R) :
    |F (x + h) - F x - deriv F x * h| ≤ C₂ * h ^ 2 := by
  have hderiv_lip : ∀ ξ ∈ Set.Icc (-R) R, |deriv F ξ - deriv F x| ≤ C₂ * |ξ - x| := fun ξ hξ ↦ by
    simpa [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hDiffF' z) (fun z hz ↦ by simpa [Real.norm_eq_abs] using hF'' z hz) hx hξ
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hex : ∃ ξ ∈ Set.Icc (-R) R, F (x + h) - F x = deriv F ξ * h ∧ |ξ - x| ≤ |h| := by
      rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F)
          (a := x + h) (b := x) (by linarith) hDiffF.continuous.continuousOn
          (fun z _ ↦ (hDiffF z).hasDerivAt)
        have hne : x - (x + h) ≠ 0 := by linarith
        have hs := hslope.symm; rw [div_eq_iff hne] at hs
        refine ⟨ξ, ⟨hxh.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩, by linarith, ?_⟩
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.2), abs_of_neg hh_neg]; linarith [hξ.1]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F)
          (a := x) (b := x + h) (by linarith) hDiffF.continuous.continuousOn
          (fun z _ ↦ (hDiffF z).hasDerivAt)
        have hne : (x + h) - x ≠ 0 := by linarith
        have hs := hslope.symm; rw [div_eq_iff hne] at hs
        refine ⟨ξ, ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hxh.2⟩, by linarith, ?_⟩
        rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos hh_pos]; linarith [hξ.2]
    obtain ⟨ξ, hξ_mem, hF1, hξx_le⟩ := hex
    rw [hF1, ← sub_mul, abs_mul]
    calc |deriv F ξ - deriv F x| * |h|
        ≤ (C₂ * |ξ - x|) * |h| := mul_le_mul_of_nonneg_right (hderiv_lip ξ hξ_mem) (abs_nonneg h)
      _ ≤ (C₂ * |h|) * |h| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξx_le hC₂) (abs_nonneg h)
      _ = C₂ * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma norm_stdExp_linearization_err_le {ι : Type*} [Fintype ι] {t : ι → ℝ}
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    {F : ℝ → ℝ} (hDiffF : Differentiable ℝ F) (hDiffF' : Differentiable ℝ (deriv F))
    {M : ℝ} (hM : M = 1 + (∑ i : ι, |t i|) / (1 - a))
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hF''_le : ∀ z ∈ Set.Icc (-2 * M) (2 * M), |deriv (deriv F) z| ≤ C₂)
    (k : ℕ) (u : ℝ) (w : Fin k → ι) (ω : ℕ → ι) :
    ‖CircleMethod.stdExp
        (-(u * F (homogFinPrefix t a k w + a ^ k * affineSimCodingMap (fun _ ↦ a) t ω))) -
      CircleMethod.stdExp (-(u * (F (homogFinPrefix t a k w) +
        deriv F (homogFinPrefix t a k w) * (a ^ k * affineSimCodingMap (fun _ ↦ a) t ω))))‖ ≤
      2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) := by
  set φ : (ℕ → ι) → ℝ := affineSimCodingMap (fun _ ↦ a) t
  set x : ℝ := homogFinPrefix t a k w
  set h : ℝ := a ^ k * φ ω
  have hdiv_le_M : (∑ i : ι, |t i|) / (1 - a) ≤ M := by linarith
  have hF''_neg : ∀ z ∈ Set.Icc (-(2 * M)) (2 * M), |deriv (deriv F) z| ≤ C₂ := by
    simpa [neg_mul] using hF''_le
  have hx_abs : |x| ≤ M := by
    rw [show x = homogFinTrunc t a k w from homogFinPrefix_eq_homogFinTrunc le_rfl w]
    exact (abs_homogFinTrunc_le ha₀ ha₁ k w).trans hdiv_le_M
  have hy_abs : |φ ω| ≤ M := (abs_affineSimCodingMap_const_le ha₀ ha₁ ω).trans hdiv_le_M
  have hh_abs : |h| ≤ M := by
    rw [show h = a ^ k * φ ω from rfl, abs_mul, abs_of_pos (pow_pos ha₀ k)]
    exact (mul_le_mul (pow_le_one₀ ha₀.le ha₁.le) hy_abs (abs_nonneg _) zero_le_one).trans_eq
      (one_mul M)
  have hM₀ : 0 ≤ M := (abs_nonneg x).trans hx_abs
  have hx_mem : x ∈ Set.Icc (-(2 * M)) (2 * M) :=
    Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hx_abs).1, hM₀],
      by linarith [(abs_le.mp hx_abs).2, hM₀]⟩
  have hxh_mem : x + h ∈ Set.Icc (-(2 * M)) (2 * M) :=
    Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hx_abs).1, (abs_le.mp hh_abs).1],
      by linarith [(abs_le.mp hx_abs).2, (abs_le.mp hh_abs).2]⟩
  have htaylor : |F (x + h) - F x - deriv F x * h| ≤ C₂ * h ^ 2 :=
    abs_sub_linear_le_of_deriv_le hDiffF hDiffF' hC₂ hF''_neg hx_mem hxh_mem
  have hh2_le : h ^ 2 ≤ M ^ 2 * a ^ (2 * k) := by
    have hsq : h ^ 2 = (φ ω) ^ 2 * a ^ (2 * k) := by
      dsimp [h]; rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_abs 2)
      (pow_nonneg ha₀.le (2 * k))
  refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
  rw [show -(u * F (x + h)) - -(u * (F x + deriv F x * h)) =
    -u * (F (x + h) - F x - deriv F x * h) by ring, abs_mul, abs_neg]
  calc 2 * Real.pi * (|u| * |F (x + h) - F x - deriv F x * h|)
      ≤ 2 * Real.pi * (|u| * (C₂ * h ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htaylor (abs_nonneg u))
          (by positivity)
    _ ≤ 2 * Real.pi * (|u| * (C₂ * (M ^ 2 * a ^ (2 * k)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh2_le hC₂) (abs_nonneg u))
          (by positivity)
    _ = 2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) := by ring

/-- Multiscale $C^2$ linearization estimate for the Fourier transform of the pushforward
$F_* \mu$ of a homogeneous self-similar Bernoulli measure at scale $k$. -/
theorem norm_realMeasureFourier_map_bernoulliSelfSimilarMeasure_linearization
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {p t : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    {F : ℝ → ℝ} (hDiffF : Differentiable ℝ F) (hDiffF' : Differentiable ℝ (deriv F))
    {M : ℝ} (hM : M = 1 + (∑ i : ι, |t i|) / (1 - a))
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hF''_le : ∀ z ∈ Set.Icc (-2 * M) (2 * M), |deriv (deriv F) z| ≤ C₂)
    (k : ℕ) (u : ℝ) :
    ‖MeasureTheory.realMeasureFourier ((bernoulliSelfSimilarMeasure (fun _ ↦ a) t p).map F) u‖ ≤
      (∫ w : Fin k → ι,
        ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
          (u * a ^ k * deriv F (homogFinPrefix t a k w))‖
        ∂Measure.pi (fun _ : Fin k ↦ ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i)) +
      2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) := by
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_discreteWeights hp₀ hp₁
  set μ_fin : Measure (Fin k → ι) := Measure.pi fun _ : Fin k ↦ μ₀
  set ν : Measure (ℕ → ι) := bernoulliSymMeasure p
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliSymMeasure hp₀ hp₁
  set φ : (ℕ → ι) → ℝ := affineSimCodingMap (fun _ ↦ a) t
  have hφ : Measurable φ := measurable_affineSimCodingMap (fun _ ↦ ha₀) (fun _ ↦ ha₁)
  have hF_meas : Measurable F := hDiffF.continuous.measurable
  -- Step 1: Disintegrate the pushforward Fourier integral over prefixes `w` and tails `ω`.
  have hcont_exp_u : Continuous fun y : ℝ ↦ CircleMethod.stdExp (-(y * u)) :=
    CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const).neg
  have hcont_exp_Fu : Continuous fun x : ℝ ↦ CircleMethod.stdExp (-(F x * u)) :=
    CircleMethod.continuous_stdExp.comp (hDiffF.continuous.mul continuous_const).neg
  have haesm_Fu : AEStronglyMeasurable (fun y : ℕ → ι ↦ CircleMethod.stdExp (-(F (φ y) * u)))
      ((μ_fin.prod ν).map (mergePrefix k)) :=
    (hcont_exp_Fu.measurable.comp hφ).aestronglyMeasurable
  have hf_eq : MeasureTheory.realMeasureFourier
      ((bernoulliSelfSimilarMeasure (fun _ ↦ a) t p).map F) u =
      ∫ w : Fin k → ι, (∫ ω : ℕ → ι,
        CircleMethod.stdExp (-(u * F (homogFinPrefix t a k w + a ^ k * φ ω))) ∂ν) ∂μ_fin := by
    rw [MeasureTheory.realMeasureFourier_def, bernoulliSelfSimilarMeasure_def]
    simp_rw [exp_neg_two_pi_mul_eq]
    have hint_F : Integrable (fun q : (Fin k → ι) × (ℕ → ι) ↦
        CircleMethod.stdExp (-(F (φ (mergePrefix k q)) * u))) (μ_fin.prod ν) :=
      integrable_stdExp_comp _
        ((hF_meas.comp (hφ.comp (measurable_mergePrefix k))).mul_const u).neg
    rw [integral_map hF_meas.aemeasurable hcont_exp_u.aestronglyMeasurable,
      integral_map hφ.aemeasurable hcont_exp_Fu.aestronglyMeasurable,
      ← map_mergePrefix_eq_bernoulliSymMeasure hp₀ hp₁ k,
      integral_map (measurable_mergePrefix k).aemeasurable haesm_Fu,
      integral_prod _ hint_F]
    refine integral_congr_ae (Eventually.of_forall fun w ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
    dsimp [φ]
    rw [affineSimCodingMap_const_eq_prefix_add_shift ha₀ ha₁ k (mergePrefix k (w, ω)),
      homogCodingPrefix_mergePrefix, shift_mergePrefix, mul_comm u]
  -- Step 2: Linearize the inner tail integral at each finite prefix `w`.
  have hinner_le : ∀ w : Fin k → ι,
      ‖∫ ω : ℕ → ι,
        CircleMethod.stdExp (-(u * F (homogFinPrefix t a k w + a ^ k * φ ω))) ∂ν‖ ≤
        ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
          (u * a ^ k * deriv F (homogFinPrefix t a k w))‖ +
        2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) := by
    intro w
    set x : ℝ := homogFinPrefix t a k w
    let g_main : (ℕ → ι) → ℂ := fun ω ↦
      CircleMethod.stdExp (-(u * (F x + deriv F x * (a ^ k * φ ω))))
    let g_err : (ℕ → ι) → ℂ := fun ω ↦
      CircleMethod.stdExp (-(u * F (x + a ^ k * φ ω))) - g_main ω
    have hint_main : Integrable g_main ν :=
      integrable_stdExp_comp ν (((hφ.const_mul (a ^ k)).const_mul (deriv F x)).const_add
        (F x) |>.const_mul u).neg
    have hint_lhs : Integrable (fun ω : ℕ → ι ↦
        CircleMethod.stdExp (-(u * F (x + a ^ k * φ ω)))) ν :=
      integrable_stdExp_comp ν ((hF_meas.comp ((hφ.const_mul (a ^ k)).const_add x)).const_mul u).neg
    have hint_err : Integrable g_err ν := hint_lhs.sub hint_main
    have hsplit_int : (∫ ω : ℕ → ι, CircleMethod.stdExp (-(u * F (x + a ^ k * φ ω))) ∂ν) =
        (∫ ω, g_main ω ∂ν) + ∫ ω, g_err ω ∂ν := by
      rw [← integral_add hint_main hint_err]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [g_main, g_err]; ring)
    have hnorm_main : ‖∫ ω, g_main ω ∂ν‖ =
        ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
          (u * a ^ k * deriv F x)‖ := by
      have hfac : ∀ ω : ℕ → ι, g_main ω =
          CircleMethod.stdExp (-(u * F x)) *
            CircleMethod.stdExp (-(φ ω * (u * a ^ k * deriv F x))) := by
        intro ω; dsimp [g_main]; rw [← CircleMethod.stdExp_add]; congr 1; ring
      simp_rw [hfac, integral_const_mul, norm_mul, CircleMethod.norm_stdExp, one_mul,
        MeasureTheory.realMeasureFourier_def, bernoulliSelfSimilarMeasure_def,
        exp_neg_two_pi_mul_eq]
      have hcont_m : Continuous fun y : ℝ ↦
          CircleMethod.stdExp (-(y * (u * a ^ k * deriv F x))) :=
        CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const).neg
      rw [integral_map hφ.aemeasurable hcont_m.aestronglyMeasurable]
    have hnorm_err : ‖∫ ω, g_err ω ∂ν‖ ≤ 2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono hint_err.norm (integrable_const _)
          (norm_stdExp_linearization_err_le ha₀ ha₁ hDiffF hDiffF' hM hC₂ hF''_le k u w)).trans_eq
          (by simp))
    rw [hsplit_int]
    exact (norm_add_le _ _).trans (add_le_add hnorm_main.le hnorm_err)
  -- Step 3: Verify integrability of the outer linearized norm integrand and average over `μ_fin`.
  have hint_outer : Integrable (fun w : Fin k → ι ↦
      ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
        (u * a ^ k * deriv F (homogFinPrefix t a k w))‖) μ_fin := by
    have _ : IsProbabilityMeasure (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p) :=
      isProbabilityMeasure_bernoulliSelfSimilarMeasure hp₀ hp₁ ha₀ ha₁
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact MeasureTheory.norm_realMeasureFourier_le_one _ _
  calc ‖MeasureTheory.realMeasureFourier
          ((bernoulliSelfSimilarMeasure (fun _ ↦ a) t p).map F) u‖
      = ‖∫ w : Fin k → ι, (∫ ω : ℕ → ι,
          CircleMethod.stdExp (-(u * F (homogFinPrefix t a k w + a ^ k * φ ω))) ∂ν) ∂μ_fin‖ := by
        rw [hf_eq]
    _ ≤ ∫ w : Fin k → ι, ‖∫ ω : ℕ → ι,
          CircleMethod.stdExp (-(u * F (homogFinPrefix t a k w + a ^ k * φ ω))) ∂ν‖ ∂μ_fin :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : Fin k → ι,
          (‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
            (u * a ^ k * deriv F (homogFinPrefix t a k w))‖ +
          2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k)) ∂μ_fin :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_outer.add (integrable_const _)) (Eventually.of_forall hinner_le)
    _ = (∫ w : Fin k → ι,
          ‖MeasureTheory.realMeasureFourier (bernoulliSelfSimilarMeasure (fun _ ↦ a) t p)
            (u * a ^ k * deriv F (homogFinPrefix t a k w))‖ ∂μ_fin) +
        2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) := by
        rw [integral_add hint_outer (integrable_const _), integral_const]; simp

end Dynamics
