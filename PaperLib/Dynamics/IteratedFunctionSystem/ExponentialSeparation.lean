module

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Tile
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Exponential Separation, Dyadic $L^q$-Dimension, and Self-Similar Measures for 1D IFS

One-dimensional affine similarity iterated function systems, Strong Separation (`SatisfiesSSC`),
Moran's similarity dimension (`similarityDim`), Hochman's Exponential Separation Condition
(`SatisfiesESC`), exact overlaps (`HasExactOverlap`), dyadic $L^q$-dimension (`lqDim`), Bernoulli
self-similar measures (`IsAffineSelfSimilarMeasure`, `bernoulliSelfSimilarMeasure`), Shmerkin's
$L^q$-spectrum exponent (`shmerkinTau`), and the 3-branch homogeneous translation family
(`threeBranchTrans`).

## Main declarations

- `MeasureTheory.dyadicInterval`, `MeasureTheory.dyadicLqSum`, `MeasureTheory.lqDim`,
  `Dynamics.SatisfiesSSC`, `Dynamics.affineSimIFS`, `Dynamics.affineSimCodingMap`,
  `Dynamics.isCodingMap_affineSimCodingMap`, `Dynamics.dist_affineSimCodingMap_le`,
  `Dynamics.exists_antiLipschitz_affineSimCodingMap_of_ssc`.
- `Dynamics.similarityDim`, `Dynamics.wordSepDist`, `Dynamics.escSeparation`,
  `Dynamics.SatisfiesESC`, `Dynamics.HasExactOverlap`,
  `Dynamics.not_satisfiesESC_of_hasExactOverlap`, `Dynamics.IsAffineSelfSimilarMeasure`,
  `Dynamics.bernoulliSymMeasure`, `Dynamics.bernoulliSelfSimilarMeasure`, `Dynamics.shmerkinTau`,
  `Dynamics.threeBranchTrans`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Section 1: Dyadic Intervals and Dyadic $L^q$-Dimension -/
namespace MeasureTheory

/-- The $k$-th dyadic interval $[k \cdot 2^{-m}, (k + 1) \cdot 2^{-m})$ at scale $2^{-m}$. -/
noncomputable def dyadicInterval (m : ℕ) (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ)⁻¹ ^ m) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)

lemma dyadicInterval_def (m : ℕ) (k : ℤ) :
    dyadicInterval m k = Set.Ico ((k : ℝ) * (2 : ℝ)⁻¹ ^ m) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) := rfl

@[simp, grind =] lemma mem_dyadicInterval_iff {m : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ dyadicInterval m k ↔ (k : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x ∧ x < ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m :=
  Iff.rfl

/-- Every dyadic interval is Borel measurable. -/
lemma measurableSet_dyadicInterval (m : ℕ) (k : ℤ) : MeasurableSet (dyadicInterval m k) :=
  measurableSet_Ico

/-- Dyadic intervals at a fixed level $m$ are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicInterval (m : ℕ) :
    Pairwise fun j k : ℤ ↦ Disjoint (dyadicInterval m j) (dyadicInterval m k) := by
  intro j k hjk; rw [Set.disjoint_left]; intro x hxj hxk
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right hle hpos.le, hxj.2, hxk.1]
  · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    linarith [mul_le_mul_of_nonneg_right hle hpos.le, hxk.2, hxj.1]

/-- The dyadic intervals at level $m$ partition $\mathbb{R}$. -/
theorem iUnion_dyadicInterval (m : ℕ) : (⋃ k : ℤ, dyadicInterval m k) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hc : (x * (2 : ℝ) ^ m) * (2 : ℝ)⁻¹ ^ m = x := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
  exact ⟨⌊x * (2 : ℝ) ^ m⌋, (mul_le_mul_of_nonneg_right (Int.floor_le _) hpos.le).trans_eq hc,
    hc.symm.trans_lt (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpos)⟩

/-- The level-$m$ dyadic $L^q$-moment sum $\sum_{k \in \mathbb{Z}} \mu(I_{m, k})^q$. -/
noncomputable def dyadicLqSum (μ : Measure ℝ) (q : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∑' k : ℤ, (μ (dyadicInterval m k)) ^ q

lemma dyadicLqSum_def (μ : Measure ℝ) (q : ℝ) (m : ℕ) :
    dyadicLqSum μ q m = ∑' k : ℤ, (μ (dyadicInterval m k)) ^ q := rfl

/-- For a probability measure $\mu$ on $\mathbb{R}$ and $q \ge 1$, `dyadicLqSum μ q m ≤ 1`. -/
theorem dyadicLqSum_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    (m : ℕ) : dyadicLqSum μ q m ≤ 1 :=
  calc dyadicLqSum μ q m ≤ ∑' k : ℤ, μ (dyadicInterval m k) :=
        tsum_le_tsum fun _ ↦ by simpa using ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one hq
    _ = μ (⋃ k : ℤ, dyadicInterval m k) :=
        (measure_iUnion (pairwise_disjoint_dyadicInterval m) (measurableSet_dyadicInterval m)).symm
    _ = 1 := by rw [iUnion_dyadicInterval, measure_univ]

/-- The lower dyadic $L^q$-dimension $\underline{D}_q(\mu)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def lqDim (μ : Measure ℝ) (q : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun m : ℕ ↦
    ENNReal.ofReal (-Real.log (dyadicLqSum μ q m).toReal / ((q - 1) * (m : ℝ) * Real.log 2)))
    Filter.atTop

lemma lqDim_def (μ : Measure ℝ) (q : ℝ) :
    lqDim μ q = Filter.liminf (fun m : ℕ ↦
      ENNReal.ofReal (-Real.log (dyadicLqSum μ q m).toReal / ((q - 1) * (m : ℝ) * Real.log 2)))
      Filter.atTop := rfl

end MeasureTheory

namespace Dynamics

/-! ### Section 2: Strong Separation Condition (`SatisfiesSSC`) -/
section StrongSeparationCondition
variable {ι X : Type*}

/-- Strong Separation Condition (SSC): $K$ is compact and nonempty, $K = \bigcup_i w_i(K)$, and
the branch images $w_i(K)$ are pairwise disjoint. -/
def SatisfiesSSC [TopologicalSpace X] (w : ι → X → X) (K : Set X) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ (⋃ i : ι, w i '' K) = K ∧
    Pairwise fun i j : ι ↦ Disjoint (w i '' K) (w j '' K)

lemma satisfiesSSC_def [TopologicalSpace X] (w : ι → X → X) (K : Set X) :
    SatisfiesSSC w K = (IsCompact K ∧ K.Nonempty ∧ (⋃ i : ι, w i '' K) = K ∧
      Pairwise fun i j : ι ↦ Disjoint (w i '' K) (w j '' K)) := rfl

@[simp, grind =] lemma satisfiesSSC_iff [TopologicalSpace X] {w : ι → X → X} {K : Set X} :
    SatisfiesSSC w K ↔ IsCompact K ∧ K.Nonempty ∧ (⋃ i : ι, w i '' K) = K ∧
      Pairwise fun i j : ι ↦ Disjoint (w i '' K) (w j '' K) := Iff.rfl

lemma SatisfiesSSC.isCompact [TopologicalSpace X] {w : ι → X → X} {K : Set X}
    (h : SatisfiesSSC w K) : IsCompact K := h.1

lemma SatisfiesSSC.nonempty [TopologicalSpace X] {w : ι → X → X} {K : Set X}
    (h : SatisfiesSSC w K) : K.Nonempty := h.2.1

lemma SatisfiesSSC.iUnion_image_eq [TopologicalSpace X] {w : ι → X → X} {K : Set X}
    (h : SatisfiesSSC w K) : (⋃ i : ι, w i '' K) = K := h.2.2.1

lemma SatisfiesSSC.pairwise_disjoint [TopologicalSpace X] {w : ι → X → X} {K : Set X}
    (h : SatisfiesSSC w K) : Pairwise fun i j : ι ↦ Disjoint (w i '' K) (w j '' K) := h.2.2.2
end StrongSeparationCondition

/-! ### Section 3: 1D Affine Similarity IFS and Symbolic Coding Map -/
section AffineSimIFS
variable {ι : Type*}

/-- The one-dimensional affine similarity IFS $f_i(x) = r_i x + t_i$ on $\mathbb{R}$. -/
def affineSimIFS (r t : ι → ℝ) (i : ι) (x : ℝ) : ℝ := r i * x + t i

lemma affineSimIFS_def (r t : ι → ℝ) : affineSimIFS r t = fun i x ↦ r i * x + t i := rfl

@[simp, grind =] lemma affineSimIFS_apply (r t : ι → ℝ) (i : ι) (x : ℝ) :
    affineSimIFS r t i x = r i * x + t i := rfl

/-- Each branch of `Dynamics.affineSimIFS r t` with $0 < r_i < 1$ is a contracting similarity. -/
theorem isContractingSimilarity_affineSimIFS {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (i : ι) :
    IsContractingSimilarity (r i) (affineSimIFS r t i) :=
  ⟨hr0 i, hr1 i, fun x y ↦ by
    rw [affineSimIFS_apply, affineSimIFS_apply, Real.dist_eq, Real.dist_eq,
      show r i * x + t i - (r i * y + t i) = r i * (x - y) by ring, abs_mul, abs_of_pos (hr0 i)]⟩

/-- A finite 1D affine similarity IFS with $0 < r_i < 1$ is hyperbolic. -/
theorem isHyperbolicIFSWith_affineSimIFS [Fintype ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    IsHyperbolicIFSWith (Finset.univ.sup fun i ↦ Real.toNNReal (r i)) (affineSimIFS r t) :=
  isHyperbolicIFSWith_of_isContractingSimilarity (isContractingSimilarity_affineSimIFS hr0 hr1)

/-- Affine expansion of a finite word composition: $f_w(x) = r_w x + f_w(0)$. -/
theorem wordMap_affineSimIFS (r t : ι → ℝ) (w : Word ι) (x : ℝ) :
    wordMap (affineSimIFS r t) w x = wordProd r w * x + wordMap (affineSimIFS r t) w 0 := by
  induction w with
  | nil => simp
  | cons i u ih =>
      simp only [wordMap_cons, Function.comp_apply, affineSimIFS_apply, wordProd_cons, ih]; ring

/-- Exact distance scaling under a finite word composition of `Dynamics.affineSimIFS`. -/
theorem dist_wordMap_affineSimIFS (r t : ι → ℝ) (w : Word ι) (x y : ℝ) :
    dist (wordMap (affineSimIFS r t) w x) (wordMap (affineSimIFS r t) w y) =
      |wordProd r w| * dist x y := by
  rw [wordMap_affineSimIFS r t w x, wordMap_affineSimIFS r t w y, Real.dist_eq, Real.dist_eq,
    show wordProd r w * x + wordMap (affineSimIFS r t) w 0 -
      (wordProd r w * y + wordMap (affineSimIFS r t) w 0) = wordProd r w * (x - y) by ring,
    abs_mul]

/-- Series coding map
$\pi(\omega) = \sum_{n = 0}^{\infty} t_{\omega_n} \prod_{k < n} r_{\omega_k}$. -/
noncomputable def affineSimCodingMap (r t : ι → ℝ) (ω : ℕ → ι) : ℝ :=
  ∑' n : ℕ, t (ω n) * ∏ k ∈ Finset.range n, r (ω k)

lemma affineSimCodingMap_def (r t : ι → ℝ) (ω : ℕ → ι) :
    affineSimCodingMap r t ω = ∑' n : ℕ, t (ω n) * ∏ k ∈ Finset.range n, r (ω k) := rfl

private lemma wordProd_seqRestrict (r : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordProd r (seqRestrict ω n) = ∏ k ∈ Finset.range n, r (ω k) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih => rw [seqRestrict_succ, wordProd_cons, ih, Finset.prod_range_succ']; simp [mul_comm]

private lemma wordMap_affineSimIFS_seqRestrict_zero (r t : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordMap (affineSimIFS r t) (seqRestrict ω n) 0 =
      ∑ k ∈ Finset.range n, t (ω k) * ∏ j ∈ Finset.range k, r (ω j) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ, wordMap_cons, Function.comp_apply, affineSimIFS_apply, ih,
      Finset.sum_range_succ', Finset.prod_range_zero, mul_one, Finset.mul_sum]
    exact congrArg (· + t (ω 0)) (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.prod_range_succ']; simp only [seqShift_apply]; ring)

private lemma seqRestrict_eq_of_forall_eq {x y : ℕ → ι} {n : ℕ} (h : ∀ k < n, x k = y k) :
    seqRestrict x n = seqRestrict y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [seqRestrict_succ, seqRestrict_succ, h 0 (Nat.zero_lt_succ n),
      ih (x := seqShift x) (y := seqShift y) fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]

private lemma norm_affineSimCoding_term_le [Fintype ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (ω : ℕ → ι) (n : ℕ) :
    ‖t (ω n) * ∏ k ∈ Finset.range n, r (ω k)‖ ≤
      (∑ i : ι, |t i|) * ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ) ^ n := by
  set ρ : ℝ := ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  have hle_ρ : ∀ i : ι, r i ≤ ρ := fun i ↦ (Real.coe_toNNReal _ (hr0 i).le).symm.trans_le
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ Real.toNNReal (r j)) (Finset.mem_univ i)))
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range n, r (ω k) := Finset.prod_nonneg fun k _ ↦ (hr0 (ω k)).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn]
  exact mul_le_mul (Finset.single_le_sum (fun i _ ↦ abs_nonneg (t i)) (Finset.mem_univ (ω n)))
    ((Finset.prod_le_prod₀ (fun k _ ↦ (hr0 (ω k)).le) (fun k _ ↦ hle_ρ (ω k))).trans_eq (by simp))
    hprod_nn (Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i))

private lemma sup_toNNReal_lt_one [Fintype ι] {r : ι → ℝ} (hr1 : ∀ i, r i < 1) :
    ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ) < 1 :=
  NNReal.coe_lt_one.mpr <| (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr
    fun i _ ↦ Real.toNNReal_lt_one.mpr (hr1 i)

/-- The coding series for a finite contracting 1D affine similarity IFS is summable. -/
theorem summable_affineSimCoding_term [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (ω : ℕ → ι) :
    Summable (fun n : ℕ ↦ t (ω n) * ∏ k ∈ Finset.range n, r (ω k)) := by
  cases nonempty_fintype ι
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (NNReal.coe_nonneg _) (sup_toNNReal_lt_one hr1)).mul_left _)
    (norm_affineSimCoding_term_le hr0 ω)

/-- Symbolic equivariance: $\pi(i \omega) = f_i(\pi(\omega))$. -/
theorem affineSimCodingMap_seqPrepend [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (i : ι) (ω : ℕ → ι) :
    affineSimCodingMap r t (seqPrepend i ω) = affineSimIFS r t i (affineSimCodingMap r t ω) := by
  rw [affineSimCodingMap_def,
    (summable_affineSimCoding_term hr0 hr1 (seqPrepend i ω)).tsum_eq_zero_add]
  simp only [seqPrepend_zero, seqPrepend_succ, Finset.prod_range_zero, mul_one, affineSimIFS_apply]
  rw [show (∑' n : ℕ, t (ω n) * ∏ k ∈ Finset.range (n + 1), r (seqPrepend i ω k)) =
      r i * affineSimCodingMap r t ω by
    rw [affineSimCodingMap_def, ← tsum_mul_left]; congr 1; ext n
    rw [Finset.prod_range_succ']; simp only [seqPrepend_zero, seqPrepend_succ]; ring, add_comm]

/-- Word equivariance: $\pi(w \omega) = f_w(\pi(\omega))$. -/
theorem affineSimCodingMap_seqAppendWord [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (w : Word ι) (ω : ℕ → ι) :
    affineSimCodingMap r t (seqAppendWord w ω) =
      wordMap (affineSimIFS r t) w (affineSimCodingMap r t ω) := by
  induction w with | nil => rfl | cons i u ih => simp [affineSimCodingMap_seqPrepend hr0 hr1, ih]

/-- Finite-word images of $0$ converge to the coding map: $f_{[\omega]_n}(0) \to \pi(\omega)$. -/
theorem tendsto_wordMap_zero_affineSimCodingMap [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap (affineSimIFS r t) (seqRestrict ω n) 0) atTop
      (𝓝 (affineSimCodingMap r t ω)) := by
  simp_rw [wordMap_affineSimIFS_seqRestrict_zero]
  exact (summable_affineSimCoding_term hr0 hr1 ω).hasSum.tendsto_sum_nat

/-- Continuity of `Dynamics.affineSimCodingMap` on the discrete product space. -/
theorem continuous_affineSimCodingMap [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Continuous (affineSimCodingMap r t) := by
  cases nonempty_fintype ι
  exact continuous_tsum (fun n ↦ (continuous_of_discreteTopology.comp (continuous_apply n)).mul
    (continuous_finsetProd _ fun k _ ↦ continuous_of_discreteTopology.comp (continuous_apply k)))
    ((summable_geometric_of_lt_one (NNReal.coe_nonneg _) (sup_toNNReal_lt_one hr1)).mul_left _)
    (fun n ω ↦ norm_affineSimCoding_term_le hr0 ω n)

/-- The range of `Dynamics.affineSimCodingMap` is compact. -/
theorem isCompact_range_affineSimCodingMap [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    IsCompact (Set.range (affineSimCodingMap r t)) := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  exact isCompact_range (continuous_affineSimCodingMap hr0 hr1)

/-- Self-similarity of the coded attractor:
$\bigcup_i f_i(\mathrm{range}(\pi)) = \mathrm{range}(\pi)$. -/
theorem iUnion_image_range_affineSimCodingMap [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    (⋃ i : ι, affineSimIFS r t i '' Set.range (affineSimCodingMap r t)) =
      Set.range (affineSimCodingMap r t) := by
  ext x; simp only [mem_iUnion, mem_image, mem_range]; constructor
  · rintro ⟨i, _, ⟨ω, rfl⟩, rfl⟩; exact ⟨seqPrepend i ω, affineSimCodingMap_seqPrepend hr0 hr1 i ω⟩
  · rintro ⟨ω, rfl⟩; exact ⟨ω 0, _, ⟨seqShift ω, rfl⟩,
      by rw [← affineSimCodingMap_seqPrepend hr0 hr1, seqPrepend_zero_seqShift]⟩

/-- `Dynamics.affineSimCodingMap` satisfies `Dynamics.IsCodingMap` onto its range. -/
theorem isCodingMap_affineSimCodingMap [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    IsCodingMap (affineSimIFS r t) (Set.range (affineSimCodingMap r t))
      (affineSimCodingMap r t) := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · exact ⟨rfl, fun i _ ↦ (IsEmpty.false i).elim, fun ω ↦ (IsEmpty.false (ω 0)).elim⟩
  have hhyp := isHyperbolicIFSWith_affineSimIFS (t := t) hr0 hr1
  have hK := isCompact_range_affineSimCodingMap (t := t) hr0 hr1
  have hmem : ∀ ω n, affineSimCodingMap r t ω ∈
      ifsCell (affineSimIFS r t) (Set.range (affineSimCodingMap r t)) (seqRestrict ω n) :=
    fun ω n ↦ ⟨affineSimCodingMap r t (seqShift^[n] ω), mem_range_self _,
      by rw [← affineSimCodingMap_seqAppendWord hr0 hr1, seqAppendWord_seqRestrict_seqShift]⟩
  refine ⟨rfl, affineSimCodingMap_seqPrepend hr0 hr1, fun ω ↦ Set.Subset.antisymm (fun x hx ↦
    mem_singleton_iff.mpr (dist_le_zero.mp (ge_of_tendsto'
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
        (sup_toNNReal_lt_one hr1)).mul_const (Metric.diam (Set.range (affineSimCodingMap r t))))
      fun n ↦ (Metric.dist_le_diam_of_mem (isCompact_ifsCell hhyp.continuous hK _).isBounded
        (mem_iInter.mp hx n) (hmem ω n)).trans
        (by simpa using diam_ifsCell_le hhyp hK.isBounded (seqRestrict ω n)))))
    (fun _ h ↦ h ▸ mem_iInter.mpr (hmem ω))⟩

/-- Lipschitz upper bound for `Dynamics.affineSimCodingMap` in terms of `PiNat.firstDiff x y`. -/
theorem dist_affineSimCodingMap_le [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (x y : ℕ → ι) :
    dist (affineSimCodingMap r t x) (affineSimCodingMap r t y) ≤
      Metric.diam (Set.range (affineSimCodingMap r t)) *
        ∏ k ∈ Finset.range (PiNat.firstDiff x y), r (x k) := by
  let n := PiNat.firstDiff x y; let w := seqRestrict x n
  have hwy : seqRestrict y n = w :=
    seqRestrict_eq_of_forall_eq fun k hk ↦ (PiNat.apply_eq_of_lt_firstDiff hk).symm
  conv_lhs =>
    rw [← seqAppendWord_seqRestrict_seqShift x n, ← seqAppendWord_seqRestrict_seqShift y n,
      hwy, affineSimCodingMap_seqAppendWord hr0 hr1, affineSimCodingMap_seqAppendWord hr0 hr1,
      dist_wordMap_affineSimIFS, abs_of_pos (wordProd_pos hr0 w), wordProd_seqRestrict, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Metric.dist_le_diam_of_mem (isCompact_range_affineSimCodingMap hr0 hr1).isBounded
      (mem_range_self _) (mem_range_self _)) (Finset.prod_nonneg fun k _ ↦ (hr0 (x k)).le)

/-- Anti-Lipschitz lower bound for `Dynamics.affineSimCodingMap` under SSC. -/
theorem exists_antiLipschitz_affineSimCodingMap_of_ssc [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hssc : SatisfiesSSC (affineSimIFS r t) (Set.range (affineSimCodingMap r t))) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℕ → ι, x ≠ y →
      c * (∏ k ∈ Finset.range (PiNat.firstDiff x y), r (x k)) ≤
        dist (affineSimCodingMap r t x) (affineSimCodingMap r t y) := by
  cases nonempty_fintype ι; classical
  set K := Set.range (affineSimCodingMap r t)
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ affineSimIFS r t p.1 '' K, ∀ b ∈ affineSimIFS r t p.2 '' K, δ ≤ dist a b := by
    intro p hp
    have hc : ∀ i, IsCompact (affineSimIFS r t i '' K) := fun i ↦
      hssc.isCompact.image (isContractingSimilarity_affineSimIFS (t := t) hr0 hr1 i).continuous
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := ((hc p.1).prod (hc p.2)).exists_isMinOn
      ((hssc.nonempty.image _).prod (hssc.nonempty.image _)) continuous_dist.continuousOn
    exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦ Set.disjoint_left.mp (hssc.pairwise_disjoint hp) ha₀
      (h ▸ hb₀), fun a ha b hb ↦ hmin (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦
      hpair p.val (Finset.mem_filter.mp p.property).2
    let c : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) δ
    refine ⟨c, (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p, fun x y hxy ↦ ?_⟩
    let n := PiNat.firstDiff x y; let w := seqRestrict x n
    have hwy : seqRestrict y n = w :=
      seqRestrict_eq_of_forall_eq fun k hk ↦ (PiNat.apply_eq_of_lt_firstDiff hk).symm
    have hmem : ∀ z : ℕ → ι, affineSimCodingMap r t (seqShift^[n] z) ∈
        affineSimIFS r t (z n) '' K := fun z ↦
      ⟨affineSimCodingMap r t (seqShift (seqShift^[n] z)), mem_range_self _, by
        rw [← affineSimCodingMap_seqPrepend hr0 hr1]; congr 1
        rw [← show (seqShift^[n] z) 0 = z n by simp, seqPrepend_zero_seqShift]⟩
    have hpS : (x n, y n) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, PiNat.apply_firstDiff_ne hxy⟩
    have hc_le : c ≤ dist (affineSimCodingMap r t (seqShift^[n] x))
        (affineSimCodingMap r t (seqShift^[n] y)) :=
      (Finset.inf'_le δ (Finset.mem_attach S ⟨(x n, y n), hpS⟩)).trans
        (hδ_le ⟨(x n, y n), hpS⟩ _ (hmem x) _ (hmem y))
    conv_rhs =>
      rw [← seqAppendWord_seqRestrict_seqShift x n, ← seqAppendWord_seqRestrict_seqShift y n, hwy,
        affineSimCodingMap_seqAppendWord hr0 hr1, affineSimCodingMap_seqAppendWord hr0 hr1,
        dist_wordMap_affineSimIFS, abs_of_pos (wordProd_pos hr0 w), wordProd_seqRestrict]
    exact (mul_comm c _).le.trans
      (mul_le_mul_of_nonneg_left hc_le (Finset.prod_nonneg fun k _ ↦ (hr0 (x k)).le))
  · exact ⟨1, zero_lt_one, fun x y hxy ↦ (hS ⟨(x (PiNat.firstDiff x y), y (PiNat.firstDiff x y)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, PiNat.apply_firstDiff_ne hxy⟩⟩).elim⟩

/-- Positive witness: the middle-third Cantor IFS satisfies `Dynamics.SatisfiesSSC`. -/
theorem satisfiesSSC_cantorIFS :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
    SatisfiesSSC (affineSimIFS r t) (Set.range (affineSimCodingMap r t)) := by
  intro r t
  have hr0 : ∀ i : Fin 2, 0 < r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 2, r i < 1 := fun _ ↦ by norm_num [r]
  have ht0 : ∀ i : Fin 2, 0 ≤ t i := fun i ↦ by fin_cases i <;> norm_num [t]
  have ht2 : ∀ i : Fin 2, t i ≤ 2 / 3 := fun i ↦ by fin_cases i <;> norm_num [t]
  have hsub : Set.range (affineSimCodingMap r t) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨ω, rfl⟩
    refine ⟨tsum_nonneg fun n ↦ mul_nonneg (ht0 (ω n))
      (Finset.prod_nonneg fun _ _ ↦ by norm_num [r]), ?_⟩
    have hle := (summable_affineSimCoding_term hr0 hr1 ω).tsum_le_tsum (fun n ↦ by
      rw [show ∏ _k ∈ Finset.range n, r (ω _k) = (1 / 3 : ℝ) ^ n by
        simp [r, Finset.prod_const, Finset.card_range]]
      exact mul_le_mul_of_nonneg_right (ht2 (ω n)) (by positivity))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    exact hle.trans (by norm_num)
  refine ⟨isCompact_range_affineSimCodingMap hr0 hr1, Set.range_nonempty _,
    iUnion_image_range_affineSimCodingMap hr0 hr1, fun i j hij ↦ ?_⟩
  dsimp only; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨hx0, hx1⟩ := hsub hx; obtain ⟨hy0, hy1⟩ := hsub hy
  simp only [affineSimIFS_apply, r, t] at hxy; fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Negative witness: `Dynamics.halfContractionIFS` fails `Dynamics.SatisfiesSSC` on every $K$. -/
theorem not_satisfiesSSC_halfContractionIFS (K : Set ℝ) : ¬ SatisfiesSSC halfContractionIFS K := by
  intro h
  let B : TopologicalSpace.NonemptyCompacts ℝ := ⟨⟨K, h.isCompact⟩, h.nonempty⟩
  let I02 : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨Set.Icc (0 : ℝ) 2, isCompact_Icc⟩, nonempty_Icc.mpr (by norm_num)⟩
  have hI02 : (⋃ i : Fin 2, halfContractionIFS i '' (I02 : Set ℝ)) = (I02 : Set ℝ) := by
    ext x; simp only [I02, TopologicalSpace.NonemptyCompacts.coe_mk,
      TopologicalSpace.Compacts.coe_mk, mem_iUnion, mem_image, mem_Icc, halfContractionIFS_apply]
    exact ⟨fun ⟨i, y, ⟨hy0, hy2⟩, hyx⟩ ↦ by
        fin_cases i <;> norm_num at hyx <;> constructor <;> linarith,
      fun ⟨hx0, hx2⟩ ↦ if hx1 : x ≤ 1 then ⟨0, 2 * x, ⟨by linarith, by linarith⟩, by norm_num; ring⟩
        else ⟨1, 2 * x - 2, ⟨by linarith, by linarith⟩, by norm_num; ring⟩⟩
  have hK : K = Set.Icc (0 : ℝ) 2 := congr_arg SetLike.coe <|
    (eq_attractor_of_iUnion_image_eq (B := B) isHyperbolicIFS_halfContractionIFS
      h.iUnion_image_eq).trans
      (eq_attractor_of_iUnion_image_eq (B := I02) isHyperbolicIFS_halfContractionIFS hI02).symm
  exact (Set.disjoint_left.mp (h.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1))) (a := (1 : ℝ))
    ⟨2, hK ▸ right_mem_Icc.mpr (by norm_num), by norm_num [halfContractionIFS_apply]⟩
    ⟨0, hK ▸ left_mem_Icc.mpr (by norm_num), by norm_num [halfContractionIFS_apply]⟩

/-- Positive existential witness for `Dynamics.SatisfiesSSC` on $\mathbb{R}$. -/
theorem exists_satisfiesSSC : ∃ (w : Fin 2 → ℝ → ℝ) (K : Set ℝ), SatisfiesSSC w K :=
  ⟨_, _, satisfiesSSC_cantorIFS⟩

/-- Negative existential witness for `Dynamics.SatisfiesSSC` on $\mathbb{R}$. -/
theorem exists_not_satisfiesSSC : ∃ (w : Fin 2 → ℝ → ℝ) (K : Set ℝ), ¬ SatisfiesSSC w K :=
  ⟨halfContractionIFS, Set.Icc 0 2, not_satisfiesSSC_halfContractionIFS (Set.Icc 0 2)⟩
end AffineSimIFS

/-! ### Section 4: Similarity Dimension (`similarityDim`) -/
section SimilarityDim
variable {ι : Type*}

/-- Moran's similarity dimension $s \ge 0$ solving $\sum_{i \in \iota} r_i^s = 1$, defaulting to $0$
outside the contracting regime. -/
noncomputable def similarityDim [Fintype ι] (r : ι → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset ι).Nonempty ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < 1) then
    (existsUnique_similarityPressure_eq_one h.1 (fun i _ ↦ h.2.1 i) (fun i _ ↦ h.2.2 i)).choose
  else 0

lemma similarityDim_def [Fintype ι] (r : ι → ℝ) :
    similarityDim r = by
      classical
      exact if h : (Finset.univ : Finset ι).Nonempty ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < 1) then
        (existsUnique_similarityPressure_eq_one h.1
          (fun i _ ↦ h.2.1 i) (fun i _ ↦ h.2.2 i)).choose
      else 0 := rfl

/-- `Dynamics.similarityDim` is always nonnegative. -/
theorem similarityDim_nonneg [Fintype ι] (r : ι → ℝ) : 0 ≤ similarityDim r := by
  classical rw [similarityDim_def]; split_ifs with h
  · exact (existsUnique_similarityPressure_eq_one h.1
      (fun i _ ↦ h.2.1 i) (fun i _ ↦ h.2.2 i)).choose_spec.1.1
  · exact le_rfl

/-- Moran's defining identity $\sum_{i \in \iota} r_i^{s} = 1$ for
$s = \mathrm{similarityDim}(r)$. -/
theorem sum_rpow_similarityDim_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) : ∑ i : ι, (r i) ^ similarityDim r = 1 := by
  classical rw [similarityDim_def, dite_eq_left ⟨Finset.univ_nonempty, hr0, hr1⟩]
  simpa [similarityPressure_apply] using (existsUnique_similarityPressure_eq_one
    Finset.univ_nonempty (fun i _ ↦ hr0 i) (fun i _ ↦ hr1 i)).choose_spec.1.2

/-- Uniqueness of `Dynamics.similarityDim`: any $s \ge 0$ with $\sum_i r_i^s = 1$ equals it. -/
theorem eq_similarityDim_of_sum_rpow_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s = 1) : s = similarityDim r := by
  classical rw [similarityDim_def, dite_eq_left ⟨Finset.univ_nonempty, hr0, hr1⟩]
  exact (existsUnique_similarityPressure_eq_one Finset.univ_nonempty
    (fun i _ ↦ hr0 i) (fun i _ ↦ hr1 i)).choose_spec.2 s ⟨hs0, hsum⟩

/-- Strict positivity of `Dynamics.similarityDim` whenever $|\iota| \ge 2$ and $0 < r_i < 1$. -/
theorem similarityDim_pos [Fintype ι] {r : ι → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) : 0 < similarityDim r := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine lt_of_le_of_ne (similarityDim_nonneg r) fun h0 ↦ ?_
  have hsum := sum_rpow_similarityDim_eq_one hr0 hr1
  rw [← h0] at hsum; simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hsum
  linarith [show (2 : ℝ) ≤ (Fintype.card ι : ℝ) by exact_mod_cast hcard]

/-- Closed-form similarity dimension $\log |\iota| / (-\log \rho)$ for homogeneous
$\rho \in (0, 1)$. -/
theorem similarityDim_const [Fintype ι] [Nonempty ι] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    similarityDim (fun _ : ι ↦ ρ) = Real.log (Fintype.card ι : ℝ) / (-Real.log ρ) := by
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (eq_similarityDim_of_sum_rpow_eq_one (fun _ ↦ hρ0) (fun _ ↦ hρ1)
    (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) (neg_pos.mpr hlog_neg).le)
    ?_).symm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.rpow_def_of_pos hρ0,
    show Real.log ρ * (Real.log (Fintype.card ι : ℝ) / (-Real.log ρ)) =
      -Real.log (Fintype.card ι : ℝ) by field_simp [hlog_neg.ne],
    Real.exp_neg, Real.exp_log hcard_pos, mul_inv_cancel₀ hcard_pos.ne']
end SimilarityDim

/-! ### Section 5: Exponential Separation Condition (`SatisfiesESC`) and Exact Overlaps -/
section ExponentialSeparation
variable {ι : Type*}

/-- Pairwise word separation distance: $|f_u(0) - f_v(0)|$ if $r_u = r_v$, and $\infty$
otherwise. -/
noncomputable def wordSepDist (r t : ι → ℝ) (u v : Word ι) : ℝ≥0∞ := by
  classical exact if wordProd r u = wordProd r v then
    ENNReal.ofReal |wordMap (affineSimIFS r t) u 0 - wordMap (affineSimIFS r t) v 0| else ⊤

lemma wordSepDist_def (r t : ι → ℝ) (u v : Word ι) :
    wordSepDist r t u v = by
      classical exact if wordProd r u = wordProd r v then
        ENNReal.ofReal |wordMap (affineSimIFS r t) u 0 - wordMap (affineSimIFS r t) v 0|
      else ⊤ := rfl

@[simp, grind =] lemma wordSepDist_self (r t : ι → ℝ) (u : Word ι) : wordSepDist r t u u = 0 := by
  classical simp [wordSepDist_def]

lemma wordSepDist_comm (r t : ι → ℝ) (u v : Word ι) :
    wordSepDist r t u v = wordSepDist r t v u := by
  classical simp only [wordSepDist_def, eq_comm, abs_sub_comm]

/-- The level-$n$ separation $\Delta_n = \inf \{ d(u, v) : |u| = |v| = n,\, u \ne v \}$. -/
noncomputable def escSeparation (r t : ι → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (u : Word ι) (_ : u.length = n) (v : Word ι) (_ : v.length = n) (_ : u ≠ v),
    wordSepDist r t u v

lemma escSeparation_def (r t : ι → ℝ) (n : ℕ) :
    escSeparation r t n =
      ⨅ (u : Word ι) (_ : u.length = n) (v : Word ι) (_ : v.length = n) (_ : u ≠ v),
        wordSepDist r t u v := rfl

lemma escSeparation_le_wordSepDist {r t : ι → ℝ} {n : ℕ} {u v : Word ι}
    (hu : u.length = n) (hv : v.length = n) (hne : u ≠ v) :
    escSeparation r t n ≤ wordSepDist r t u v :=
  iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hne le_rfl))))

/-- Hochman's Exponential Separation Condition (ESC): $\Delta_n \ge C^n$ infinitely often. -/
def SatisfiesESC (r t : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ n ≥ N, ENNReal.ofReal (C ^ n) ≤ escSeparation r t n

lemma satisfiesESC_def (r t : ι → ℝ) :
    SatisfiesESC r t = (∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∃ n ≥ N, ENNReal.ofReal (C ^ n) ≤ escSeparation r t n) := rfl

@[simp, grind =] lemma satisfiesESC_iff {r t : ι → ℝ} :
    SatisfiesESC r t ↔ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∃ n ≥ N, ENNReal.ofReal (C ^ n) ≤ escSeparation r t n := Iff.rfl

/-- Exact overlap: distinct equal-length words $u \ne v$ ($|u| \ge 1$) with $r_u = r_v$ and
$f_u(0) = f_v(0)$. -/
def HasExactOverlap (r t : ι → ℝ) : Prop :=
  ∃ (n : ℕ) (u v : Word ι), 1 ≤ n ∧ u.length = n ∧ v.length = n ∧ u ≠ v ∧
    wordProd r u = wordProd r v ∧ wordMap (affineSimIFS r t) u 0 = wordMap (affineSimIFS r t) v 0

lemma hasExactOverlap_def (r t : ι → ℝ) :
    HasExactOverlap r t = (∃ (n : ℕ) (u v : Word ι), 1 ≤ n ∧ u.length = n ∧ v.length = n ∧
      u ≠ v ∧ wordProd r u = wordProd r v ∧
      wordMap (affineSimIFS r t) u 0 = wordMap (affineSimIFS r t) v 0) := rfl

@[simp, grind =] lemma hasExactOverlap_iff {r t : ι → ℝ} :
    HasExactOverlap r t ↔ ∃ (n : ℕ) (u v : Word ι), 1 ≤ n ∧ u.length = n ∧ v.length = n ∧
      u ≠ v ∧ wordProd r u = wordProd r v ∧
      wordMap (affineSimIFS r t) u 0 = wordMap (affineSimIFS r t) v 0 := Iff.rfl

/-- Any exact overlap precludes Hochman's Exponential Separation Condition. -/
theorem not_satisfiesESC_of_hasExactOverlap [Nonempty ι] {r t : ι → ℝ}
    (h : HasExactOverlap r t) : ¬ SatisfiesESC r t := by
  classical
  rcases h with ⟨n₀, u, v, _, hu, hv, hne, hprod, hmap⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›
  rintro ⟨C, hC, hESC⟩; obtain ⟨n, hn, hle⟩ := hESC n₀
  let w : Word ι := List.replicate (n - n₀) i₀
  have hmap' : wordMap (affineSimIFS r t) (u ++ w) 0 = wordMap (affineSimIFS r t) (v ++ w) 0 := by
    rw [wordMap_append, Function.comp_apply, wordMap_append, Function.comp_apply,
      wordMap_affineSimIFS r t u, wordMap_affineSimIFS r t v, hprod, hmap]
  have huw : (u ++ w).length = n := by
    dsimp only [w]; rw [List.length_append, hu, List.length_replicate]; omega
  have hvw : (v ++ w).length = n := by
    dsimp only [w]; rw [List.length_append, hv, List.length_replicate]; omega
  exact (ENNReal.ofReal_pos.mpr (pow_pos hC n)).not_ge <| hle.trans <|
    (escSeparation_le_wordSepDist huw hvw (fun heq ↦ hne (List.append_cancel_right heq))).trans_eq
      (by simp only [wordSepDist_def, wordProd_append, hprod, ↓reduceIte, hmap', sub_self,
        abs_zero, ENNReal.ofReal_zero])
end ExponentialSeparation

/-! ### Section 6: Self-Similar Measures, Bernoulli Construction, and Shmerkin's $\tau(q)$ -/
section SelfSimilarMeasuresAndTau
variable {ι : Type*}

/-- Affine self-similar probability measure for $(r, t, p)$: $p_i > 0$, $\sum_i p_i = 1$, and
$\mu = \sum_i p_i (f_i)_* \mu$. -/
def IsAffineSelfSimilarMeasure [Fintype ι] (r t p : ι → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
    μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i)

lemma isAffineSelfSimilarMeasure_def [Fintype ι] (r t p : ι → ℝ) (μ : Measure ℝ) :
    IsAffineSelfSimilarMeasure r t p μ =
      (IsProbabilityMeasure μ ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i)) := rfl

@[simp, grind =] lemma isAffineSelfSimilarMeasure_iff [Fintype ι] {r t p : ι → ℝ} {μ : Measure ℝ} :
    IsAffineSelfSimilarMeasure r t p μ ↔
      IsProbabilityMeasure μ ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i) := Iff.rfl

lemma IsAffineSelfSimilarMeasure.isProbabilityMeasure [Fintype ι]
    {r t p : ι → ℝ} {μ : Measure ℝ} (h : IsAffineSelfSimilarMeasure r t p μ) :
    IsProbabilityMeasure μ := h.1

lemma IsAffineSelfSimilarMeasure.pos [Fintype ι] {r t p : ι → ℝ} {μ : Measure ℝ}
    (h : IsAffineSelfSimilarMeasure r t p μ) (i : ι) : 0 < p i := h.2.1 i

lemma IsAffineSelfSimilarMeasure.sum_eq_one [Fintype ι] {r t p : ι → ℝ} {μ : Measure ℝ}
    (h : IsAffineSelfSimilarMeasure r t p μ) : ∑ i, p i = 1 := h.2.2.1

lemma IsAffineSelfSimilarMeasure.eq_sum_map [Fintype ι] {r t p : ι → ℝ} {μ : Measure ℝ}
    (h : IsAffineSelfSimilarMeasure r t p μ) :
    μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i) := h.2.2.2

/-- The i.i.d. Bernoulli product measure on $\mathbb{N} \to \iota$ with weights $p$. -/
noncomputable def bernoulliSymMeasure [Fintype ι] [MeasurableSpace ι] (p : ι → ℝ) :
    Measure (ℕ → ι) :=
  Measure.infinitePi fun _ : ℕ ↦ ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i

lemma bernoulliSymMeasure_def [Fintype ι] [MeasurableSpace ι] (p : ι → ℝ) :
    bernoulliSymMeasure p =
      Measure.infinitePi fun _ : ℕ ↦ ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i := rfl

/-- Pushforward of `Dynamics.bernoulliSymMeasure p` under `Dynamics.affineSimCodingMap r t`. -/
noncomputable def bernoulliSelfSimilarMeasure [Fintype ι] [MeasurableSpace ι]
    (r t p : ι → ℝ) : Measure ℝ :=
  (bernoulliSymMeasure p).map (affineSimCodingMap r t)

lemma bernoulliSelfSimilarMeasure_def [Fintype ι] [MeasurableSpace ι] (r t p : ι → ℝ) :
    bernoulliSelfSimilarMeasure r t p = (bernoulliSymMeasure p).map (affineSimCodingMap r t) := rfl

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma isProbabilityMeasure_discreteWeights [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
  ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩

private lemma discreteWeights_singleton [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : ι → ℝ) (a : ι) :
    (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) ({a} : Set ι) = ENNReal.ofReal (p a) := by
  classical
  rw [finset_sum_measure_apply]
  have hterm : ∀ i : ι, (ENNReal.ofReal (p i) • Measure.dirac i) ({a} : Set ι) =
      if i = a then ENNReal.ofReal (p i) else 0 := fun i ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet ({a} : Set ι))]
    split_ifs with h <;> simp [h]
  simp_rw [hterm]; simp

private lemma prod_getElem?_eq_wordProd (p : ι → ℝ) (w : Word ι) :
    ∏ n ∈ Finset.range w.length, (w[n]?.map p).getD 1 = wordProd p w := by
  induction w with
  | nil => simp
  | cons a u ih =>
      rw [List.length_cons, Finset.prod_range_succ', wordProd_cons, mul_comm]; simp [ih]

/-- Exact cylinder mass identity for `Dynamics.bernoulliSymMeasure`. -/
theorem bernoulliSymMeasure_wordCylinder [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (w : Word ι) :
    bernoulliSymMeasure p (PiNat.wordCylinder w) = ENNReal.ofReal (wordProd p w) := by
  have _ := isProbabilityMeasure_discreteWeights hp0 hp1
  let tset : ℕ → Set ι := fun n ↦ (w[n]?.map fun a ↦ ({a} : Set ι)).getD Set.univ
  have hcyl : PiNat.wordCylinder w = Set.pi (Finset.range w.length : Set ℕ) tset := by
    ext x
    simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, tset]
    exact ⟨fun hx n hn ↦ by simp [List.getElem?_eq_getElem hn, hx n hn],
      fun hx n hn ↦ by simpa [List.getElem?_eq_getElem hn] using hx n hn⟩
  rw [hcyl, bernoulliSymMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  trans ∏ n ∈ Finset.range w.length, ENNReal.ofReal ((w[n]?.map p).getD 1)
  · exact Finset.prod_congr rfl fun n hn ↦ by
      simp only [tset, List.getElem?_eq_getElem (Finset.mem_range.mp hn), Option.map_some,
        Option.getD_some, discreteWeights_singleton]
  · rw [← ENNReal.ofReal_prod_of_nonneg fun n _ ↦ by
        cases w[n]? with | none => simp | some a => simpa using hp0 a,
      prod_getElem?_eq_wordProd]

private lemma measurable_seqPrepend [MeasurableSpace ι] (i : ι) :
    Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simp [seqPrepend]
    | succ k => simpa [seqPrepend] using measurable_pi_apply k

/-- Measurability of `Dynamics.affineSimCodingMap` on the discrete product measurable space. -/
theorem measurable_affineSimCodingMap [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Measurable (affineSimCodingMap r t) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ wordMap (affineSimIFS r t) (seqRestrict ω n) 0) (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_wordMap_zero_affineSimCodingMap hr0 hr1 ω)
  simp_rw [wordMap_affineSimIFS_seqRestrict_zero]
  exact Finset.measurable_sum _ fun k _ ↦ (Measurable.of_discrete.comp (measurable_pi_apply k)).mul
    (Finset.measurable_prod _ fun j _ ↦ Measurable.of_discrete.comp (measurable_pi_apply j))

private lemma bernoulliSymMeasure_eq_sum_map_seqPrepend [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSymMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  classical
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_discreteWeights hp0 hp1
  symm; refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  let s' : Finset ℕ := (Finset.range (s.sup id)).filter fun k ↦ k + 1 ∈ s
  have hs'_mem : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k ↦ by
    simp only [s', Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hk ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := id) hk)
  have hpre : ∀ i : ι, seqPrepend i ⁻¹' Set.pi (s : Set ℕ) u =
      if 0 ∈ s then if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅
      else Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) := fun i ↦ by
    ext ω; by_cases h0 : 0 ∈ s
    · by_cases hi : i ∈ u 0
      · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
        exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
          cases n with | zero => simpa using hi | succ k => exact h k hn⟩
      · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe,
          mem_empty_iff_false, iff_false, not_forall]; exact ⟨0, h0, by simpa using hi⟩
    · simp only [h0, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
      exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
        cases n with | zero => exact (h0 hn).elim | succ k => exact h k hn⟩
  have hprod_s' : ∏ k ∈ s', μ₀ (u (k + 1)) = ∏ n ∈ s.erase 0, μ₀ (u n) :=
    Finset.prod_nbij (· + 1) (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
      (hs'_mem k).mp hk⟩) (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ by
        obtain ⟨hn0, hns⟩ := Finset.mem_erase.mp hn
        cases n with | zero => exact (hn0 rfl).elim | succ k => exact ⟨k, (hs'_mem k).mpr hns, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]
  simp_rw [Measure.map_apply (measurable_seqPrepend _)
    (MeasurableSet.pi s.countable_toSet fun n hn ↦ hu n hn), hpre]
  by_cases h0 : 0 ∈ s
  · simp only [h0, ↓reduceIte]
    have hterm : ∀ i : ι, ENNReal.ofReal (p i) * bernoulliSymMeasure p
          (if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅) =
        (ENNReal.ofReal (p i) * (if i ∈ u 0 then 1 else 0)) * ∏ k ∈ s', μ₀ (u (k + 1)) := fun i ↦ by
      split_ifs with hi
      · rw [mul_one, bernoulliSymMeasure_def,
          Measure.infinitePi_pi _ (fun k hk ↦ hu (k + 1) ((hs'_mem k).mp hk))]
      · simp
    simp_rw [hterm, ← Finset.sum_mul, hprod_s']
    rw [show (∑ i : ι, ENNReal.ofReal (p i) * if i ∈ u 0 then (1 : ℝ≥0∞) else 0) = μ₀ (u 0) by
        change _ = (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) (u 0)
        rw [finset_sum_measure_apply]
        simp [Measure.dirac_apply' _ (hu 0 h0), Set.indicator_apply],
      Finset.mul_prod_erase s (fun n ↦ μ₀ (u n)) h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_mul, show (∑ i : ι, ENNReal.ofReal (p i)) = 1 by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one],
      one_mul, bernoulliSymMeasure_def,
      Measure.infinitePi_pi _ (fun k hk ↦ hu (k + 1) ((hs'_mem k).mp hk)), hprod_s',
      Finset.erase_eq_of_notMem h0]

/-- The Bernoulli pushforward measure is an affine self-similar probability measure. -/
theorem isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    IsAffineSelfSimilarMeasure r t p (bernoulliSelfSimilarMeasure r t p) := by
  have _ := isProbabilityMeasure_discreteWeights (fun i ↦ (hp0 i).le) hp1
  have hmeas : Measurable (affineSimCodingMap r t) := measurable_affineSimCodingMap hr0 hr1
  have hprob : IsProbabilityMeasure (bernoulliSelfSimilarMeasure r t p) := by
    rw [bernoulliSelfSimilarMeasure_def, Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable,
      bernoulliSymMeasure_def]; infer_instance
  refine ⟨hprob, hp0, hp1, ?_⟩
  ext s hs
  rw [bernoulliSelfSimilarMeasure_def, Measure.map_apply hmeas hs, finset_sum_measure_apply,
    show bernoulliSymMeasure p (affineSimCodingMap r t ⁻¹' s) = ∑ i : ι, ENNReal.ofReal (p i) *
        (bernoulliSymMeasure p).map (seqPrepend i) (affineSimCodingMap r t ⁻¹' s) by
      conv_lhs => rw [bernoulliSymMeasure_eq_sum_map_seqPrepend (fun i ↦ (hp0 i).le) hp1]
      rw [finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : Measurable (affineSimIFS r t i) :=
    (isContractingSimilarity_affineSimIFS hr0 hr1 i).continuous.measurable
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_seqPrepend i) (hmeas hs), Measure.map_apply hf hs,
    Measure.map_apply hmeas (hf hs)]
  congr 2; ext ω; simp [affineSimCodingMap_seqPrepend hr0 hr1 i ω]

/-- `Dynamics.bernoulliSelfSimilarMeasure` is supported on `Set.range (affineSimCodingMap r t)`. -/
theorem bernoulliSelfSimilarMeasure_support [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    bernoulliSelfSimilarMeasure r t p (Set.range (affineSimCodingMap r t))ᶜ = 0 := by
  rw [bernoulliSelfSimilarMeasure_def, Measure.map_apply (measurable_affineSimCodingMap hr0 hr1)
    (isCompact_range_affineSimCodingMap hr0 hr1).isClosed.measurableSet.compl,
    show affineSimCodingMap r t ⁻¹' (Set.range (affineSimCodingMap r t))ᶜ = ∅ by ext ω; simp,
    measure_empty]

/-- Existence and uniqueness of Shmerkin's $\tau(q) \ge 0$ solving
$\sum_i p_i^q r_i^{-\tau} = 1$. -/
theorem existsUnique_shmerkinTau [Fintype ι] [Nonempty ι] {r p : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {q : ℝ} (hq : 1 < q) :
    ∃! τ : ℝ, 0 ≤ τ ∧ ∑ i : ι, (p i) ^ q * (r i) ^ (-τ) = 1 := by
  let g : ℝ → ℝ := fun τ ↦ ∑ i : ι, (p i) ^ q * (r i) ^ (-τ)
  have hg_cont : Continuous g := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_const.rpow continuous_neg fun _ ↦ Or.inl (hr0 i).ne')
  have hg_mono : StrictMono g := fun a b hab ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt (hr0 i) (hr1 i) (neg_lt_neg hab))
        (Real.rpow_pos_of_pos (hp0 i) q)
  have hg0 : g 0 ≤ 1 := by
    have hp_le : ∀ i : ι, p i ≤ 1 := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ (hp0 j).le) (Finset.mem_univ i)).trans_eq hp1
    calc g 0 = ∑ i : ι, (p i) ^ q := by simp [g]
      _ ≤ ∑ i : ι, p i := Finset.sum_le_sum fun i _ ↦ by
            simpa using Real.rpow_le_rpow_of_exponent_ge (hp0 i) (hp_le i) hq.le
      _ = 1 := hp1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have htend : Tendsto (fun τ : ℝ ↦ (p i₀) ^ q * (r i₀) ^ (-τ)) atTop atTop := by
    rw [show (fun τ : ℝ ↦ (p i₀) ^ q * (r i₀) ^ (-τ)) = fun τ ↦ (p i₀) ^ q * ((r i₀)⁻¹) ^ τ by
      ext τ; rw [Real.inv_rpow (hr0 i₀).le, Real.rpow_neg (hr0 i₀).le]]
    exact (tendsto_rpow_atTop_of_base_gt_one _
      ((one_lt_inv₀ (hr0 i₀)).mpr (hr1 i₀))).const_mul_atTop (Real.rpow_pos_of_pos (hp0 i₀) q)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (1 : ℝ))
  have hgB : 1 ≤ g (max 0 B) := (hB _ (le_max_right 0 B)).trans <| Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (Real.rpow_pos_of_pos (hp0 i) q).le (Real.rpow_pos_of_pos (hr0 i) _).le)
    (Finset.mem_univ i₀)
  obtain ⟨τ, ⟨hτ0, _⟩, hτ_eq⟩ :=
    intermediate_value_Icc (le_max_left 0 B) hg_cont.continuousOn ⟨hg0, hgB⟩
  exact ⟨τ, ⟨hτ0, hτ_eq⟩, fun τ' ⟨_, hτ'⟩ ↦ hg_mono.injective (hτ'.trans hτ_eq.symm)⟩

/-- Shmerkin's $L^q$-scaling exponent $\tau(q) \ge 0$ solving $\sum_i p_i^q r_i^{-\tau(q)} = 1$,
defaulting to $0$ outside the self-similar $q > 1$ regime. -/
noncomputable def shmerkinTau [Fintype ι] (r p : ι → ℝ) (q : ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < 1) ∧
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ 1 < q then
    let _ : Nonempty ι := h.1
    (existsUnique_shmerkinTau h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose
  else 0

lemma shmerkinTau_def [Fintype ι] (r p : ι → ℝ) (q : ℝ) :
    shmerkinTau r p q = by
      classical
      exact if h : Nonempty ι ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < 1) ∧
          (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ 1 < q then
        let _ : Nonempty ι := h.1
        (existsUnique_shmerkinTau h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose
      else 0 := rfl

/-- `Dynamics.shmerkinTau` is always nonnegative. -/
theorem shmerkinTau_nonneg [Fintype ι] (r p : ι → ℝ) (q : ℝ) : 0 ≤ shmerkinTau r p q := by
  classical rw [shmerkinTau_def]; split_ifs with h
  · let _ : Nonempty ι := h.1
    exact (existsUnique_shmerkinTau h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose_spec.1.1
  · exact le_rfl

/-- Defining pressure identity $\sum_i p_i^q r_i^{-\tau(q)} = 1$ for `Dynamics.shmerkinTau`. -/
theorem sum_rpow_shmerkinTau_eq_one [Fintype ι] [Nonempty ι] {r p : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {q : ℝ} (hq : 1 < q) : ∑ i : ι, (p i) ^ q * (r i) ^ (-shmerkinTau r p q) = 1 := by
  classical rw [shmerkinTau_def, dite_eq_left ⟨‹_›, hr0, hr1, hp0, hp1, hq⟩]
  exact (existsUnique_shmerkinTau hr0 hr1 hp0 hp1 hq).choose_spec.1.2

/-- Uniqueness of `Dynamics.shmerkinTau`. -/
theorem eq_shmerkinTau_of_sum_eq_one [Fintype ι] [Nonempty ι] {r p : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {q τ : ℝ} (hq : 1 < q) (hτ0 : 0 ≤ τ) (hsum : ∑ i : ι, (p i) ^ q * (r i) ^ (-τ) = 1) :
    τ = shmerkinTau r p q := by
  classical rw [shmerkinTau_def, dite_eq_left ⟨‹_›, hr0, hr1, hp0, hp1, hq⟩]
  exact (existsUnique_shmerkinTau hr0 hr1 hp0 hp1 hq).choose_spec.2 τ ⟨hτ0, hsum⟩

/-- Strict positivity of `Dynamics.shmerkinTau` whenever $|\iota| \ge 2$ and $q > 1$. -/
theorem shmerkinTau_pos [Fintype ι] {r p : ι → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {q : ℝ} (hq : 1 < q) : 0 < shmerkinTau r p q := by
  classical
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine lt_of_le_of_ne (shmerkinTau_nonneg r p q) fun h0 ↦ ?_
  have hsum := sum_rpow_shmerkinTau_eq_one hr0 hr1 hp0 hp1 hq
  rw [← h0, neg_zero] at hsum; simp only [Real.rpow_zero, mul_one] at hsum
  have hlt : ∀ i : ι, p i < 1 := fun i ↦ by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
    obtain ⟨j, hji⟩ : ∃ j : ι, j ≠ i :=
      if hai : a = i then ⟨b, fun h ↦ hab (hai.trans h.symm)⟩ else ⟨a, hai⟩
    have hle : p i + p j ≤ ∑ k : ι, p k := by
      simpa [Finset.sum_pair hji.symm] using Finset.sum_le_sum_of_subset_of_nonneg
        (s := {i, j}) (t := Finset.univ) (Finset.subset_univ _) (fun k _ _ ↦ (hp0 k).le)
    linarith [hp0 j]
  linarith [Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    show (p i) ^ q < p i by simpa using Real.rpow_lt_rpow_of_exponent_gt (hp0 i) (hlt i) hq]

/-- For similarity weights $p_i = r_i^s$ ($\sum_i r_i^s = 1$), $\tau(q) = s (q - 1)$. -/
theorem shmerkinTau_of_similarityWeights [Fintype ι] [Nonempty ι] {r p : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hsum : ∑ i : ι, (r i) ^ s = 1) (hp : ∀ i, p i = (r i) ^ s) {q : ℝ} (hq : 1 < q) :
    shmerkinTau r p q = s * (q - 1) := by
  refine (eq_shmerkinTau_of_sum_eq_one hr0 hr1 (fun i ↦ hp i ▸ Real.rpow_pos_of_pos (hr0 i) s)
    (by simpa [hp] using hsum) hq (mul_nonneg hs0 (sub_nonneg.mpr hq.le)) ?_).symm
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [hp i, ← Real.rpow_mul (hr0 i).le, ← Real.rpow_add (hr0 i)]; congr 1; ring).trans hsum

/-- The 3-branch homogeneous translation family $(0, u, 1 - \rho)$ on $\mathrm{Fin}\,3$. -/
def threeBranchTrans (ρ u : ℝ) : Fin 3 → ℝ | 0 => 0 | 1 => u | 2 => 1 - ρ

lemma threeBranchTrans_def (ρ u : ℝ) :
    threeBranchTrans ρ u = fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => u | 2 => 1 - ρ := rfl

@[simp, grind =] lemma threeBranchTrans_zero (ρ u : ℝ) : threeBranchTrans ρ u 0 = 0 := rfl

@[simp, grind =] lemma threeBranchTrans_one (ρ u : ℝ) : threeBranchTrans ρ u 1 = u := rfl

@[simp, grind =] lemma threeBranchTrans_two (ρ u : ℝ) : threeBranchTrans ρ u 2 = 1 - ρ := rfl
end SelfSimilarMeasuresAndTau

end Dynamics
