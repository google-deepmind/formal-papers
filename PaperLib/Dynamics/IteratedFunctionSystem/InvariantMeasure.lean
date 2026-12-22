module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Hutchinson--Barnsley Invariant Borel Probability Measures

This module develops the general Hutchinson--Barnsley measure-theoretic framework for hyperbolic
iterated function systems $w : \iota \to X \to X$ on an arbitrary nonempty complete metric space
$X$ over a finite nonempty alphabet $\iota$:
1. **Symbolic coding map for hyperbolic IFS**: canonical coding map `Dynamics.ifsCodingMap`
   onto the Hutchinson--Barnsley attractor `hr.attractor`, together with its defining
   `Dynamics.IsCodingMap` characterization, range equality, shift/word equivariance
   (`Dynamics.ifsCodingMap_seqPrepend`, `Dynamics.ifsCodingMap_seqAppendWord`), continuity on the
   discrete product topology (`Dynamics.continuous_ifsCodingMap`), and Borel measurability
   (`Dynamics.measurable_ifsCodingMap`).
2. **Hutchinson--Barnsley invariant measure, existence, and uniqueness**: pushforward
   `Dynamics.ifsInvariantMeasure` of the i.i.d. Bernoulli product measure
   `Dynamics.bernoulliSymMeasure p` along `Dynamics.ifsCodingMap hr`, probability-measure and
   attractor/invariant-set concentration (`Dynamics.isProbabilityMeasure_ifsInvariantMeasure`,
   `Dynamics.ifsInvariantMeasure_attractor_compl`, `Dynamics.ifsInvariantMeasure_subset_compl`),
   self-similarity identity `Dynamics.ifsInvariantMeasure_eq_sum_map`, and general uniqueness
   `Dynamics.eq_ifsInvariantMeasure_of_eq_sum_map` on any Borel complete metric space (without
   second-countability or properness hypotheses, proved via bounded Lipschitz test functions and
   distance-thickened indicator approximations of closed sets).
3. **Topological support and concrete witnesses on $\mathbb{R}$**: support inclusion
   `Dynamics.support_ifsInvariantMeasure_subset`, full-attractor support equality
   `Dynamics.support_ifsInvariantMeasure_eq` for strictly positive weights $p_i > 0$, agreement
   with `Dynamics.bernoulliSelfSimilarMeasure` on 1D affine similarity systems, and concrete
   positive and degenerate-weight sharpness witnesses for `Dynamics.halfContractionIFS` on
   $\mathbb{R}$.
4. **Markov transfer operator and $W_1$-Wasserstein convergence**: the Markov transfer operator
   `Dynamics.ifsMarkovOp`, probability-measure preservation, weighted and uniform $W_1$-Wasserstein
   contraction inequalities, finite first moment of `Dynamics.ifsInvariantMeasure`, and geometric
   $W_1$ convergence of iterates `M_{w, p}^n \nu \to \mu_{w, p}`.

## Main declarations

- `Dynamics.ifsCodingMap`, `Dynamics.ifsCodingMap_def`, `Dynamics.isCodingMap_ifsCodingMap`,
  `Dynamics.range_ifsCodingMap_eq_attractor`, `Dynamics.ifsCodingMap_seqPrepend`,
  `Dynamics.ifsCodingMap_seqAppendWord`, `Dynamics.ifsCodingMap_eq_of_isCodingMap`,
  `Dynamics.continuous_ifsCodingMap_of_discrete`, `Dynamics.continuous_ifsCodingMap`,
  `Dynamics.measurable_ifsCodingMap_of_discrete`, `Dynamics.measurable_ifsCodingMap`.
- `Dynamics.ifsInvariantMeasure`, `Dynamics.ifsInvariantMeasure_def`,
  `Dynamics.isProbabilityMeasure_ifsInvariantMeasure`,
  `Dynamics.ifsInvariantMeasure_attractor_compl`, `Dynamics.ifsInvariantMeasure_attractor`,
  `Dynamics.ifsInvariantMeasure_subset_compl`, `Dynamics.measure_eq_sum_wordsOfLength`,
  `Dynamics.ifsInvariantMeasure_eq_sum_wordsOfLength`, `Dynamics.ifsInvariantMeasure_eq_sum_map`,
  `Dynamics.eq_ifsInvariantMeasure_of_eq_sum_map`, `Dynamics.existsUnique_ifsInvariantMeasure`,
  `Dynamics.ifsInvariantMeasure_affineSimIFS`.
- `Dynamics.support_ifsInvariantMeasure_subset`, `Dynamics.support_ifsInvariantMeasure_eq`,
  `Dynamics.attractor_isHyperbolicIFSWith_halfContractionIFS`,
  `Dynamics.support_ifsInvariantMeasure_halfContractionIFS_uniform`,
  `Dynamics.exists_support_ifsInvariantMeasure_eq_attractor`,
  `Dynamics.ifsInvariantMeasure_halfContractionIFS_degenerate`,
  `Dynamics.support_ifsInvariantMeasure_halfContractionIFS_degenerate`,
  `Dynamics.support_ifsInvariantMeasure_halfContractionIFS_degenerate_ssubset`,
  `Dynamics.exists_support_ifsInvariantMeasure_ne_attractor`.
- `Dynamics.ifsMarkovOp`, `Dynamics.ifsMarkovOp_def`,
  `Dynamics.isProbabilityMeasure_ifsMarkovOp`,
  `Dynamics.isProbabilityMeasure_iterate_ifsMarkovOp`,
  `Dynamics.wassersteinEDist_one_ifsMarkovOp_le`,
  `Dynamics.wassersteinEDist_one_ifsMarkovOp_le_of_lipschitzWith`,
  `Dynamics.ifsMarkovOp_ifsInvariantMeasure`, `Dynamics.eq_ifsInvariantMeasure_of_ifsMarkovOp_eq`,
  `Dynamics.hasFiniteMoment_ifsInvariantMeasure`,
  `Dynamics.wassersteinEDist_one_iterate_ifsMarkovOp_le`,
  `Dynamics.tendsto_wassersteinEDist_one_iterate_ifsMarkovOp`.

## References

* Kiran Rani, Rattan Lal, *Some Analytical Properties of Multivariate Fractal Functions in
  Lebesgue Spaces*, arXiv:2504.06117 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Symbolic Coding Map for Hyperbolic Iterated Function Systems -/

section Helpers

private lemma seqRestrict_getElem' {α : Type*} (x : ℕ → α) (m k : ℕ) (hk : k < m) :
    (seqRestrict x m)[k]'(by simp [hk]) = x k := by
  induction m generalizing x k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k => simp [seqRestrict_succ, ih (seqShift x) k (Nat.succ_lt_succ_iff.mp hk)]

private lemma seqRestrict_eq_ofFn {α : Type*} (x : ℕ → α) (n : ℕ) :
    seqRestrict x n = List.ofFn fun k : Fin n ↦ x k := by
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  have hk' : k < n := by simpa [length_seqRestrict] using hk₁
  simp [seqRestrict_getElem' x n k hk']

private lemma mem_wordCylinder_seqRestrict {α : Type*} (ω : ℕ → α) (n : ℕ) :
    ω ∈ PiNat.wordCylinder (seqRestrict ω n) :=
  PiNat.mem_wordCylinder_iff.mpr fun k hk ↦
    (seqRestrict_getElem' ω n k (by simpa [length_seqRestrict] using hk)).symm

private lemma seqRestrict_eq_of_mem_wordCylinder {α : Type*} {ω τ : ℕ → α} {N : ℕ}
    (hτ : τ ∈ PiNat.wordCylinder (seqRestrict ω N)) :
    seqRestrict τ N = seqRestrict ω N := by
  have hmem := PiNat.mem_wordCylinder_iff.mp hτ
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  have hk' : k < N := by simpa [length_seqRestrict] using hk₁
  exact (seqRestrict_getElem' τ N k hk').trans (hmem k (by simpa [length_seqRestrict] using hk'))

private lemma finset_sum_measure_apply' {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma measurable_seqPrepend'' {α : Type*} [MeasurableSpace α] (i : α) :
    Measurable (seqPrepend i : (ℕ → α) → ℕ → α) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simp [seqPrepend]
    | succ k => simpa [seqPrepend] using measurable_pi_apply k

private lemma sum_wordsOfLengthFinset_succ' {α M : Type*} [Fintype α] [AddCommMonoid M]
    (n : ℕ) (f : Word α → M) :
    ∑ u ∈ wordsOfLengthFinset α (n + 1), f u =
      ∑ i : α, ∑ v ∈ wordsOfLengthFinset α n, f (i :: v) := by
  classical
  let g : α × Word α → Word α := fun q ↦ q.1 :: q.2
  have hg_inj : Set.InjOn g
      (((Finset.univ : Finset α) ×ˢ wordsOfLengthFinset α n : Finset _) : Set (α × Word α)) := by
    rintro ⟨i₁, v₁⟩ _ ⟨i₂, v₂⟩ _ h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  have himg : ((Finset.univ : Finset α) ×ˢ wordsOfLengthFinset α n).image g =
      wordsOfLengthFinset α (n + 1) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      mem_wordsOfLengthFinset_iff, g]
    constructor
    · rintro ⟨⟨i, v⟩, hv, rfl⟩; simp [hv]
    · intro hu
      cases u with
      | nil => simp at hu
      | cons i v => exact ⟨⟨i, v⟩, Nat.succ.inj hu, rfl⟩
  rw [← himg, Finset.sum_image hg_inj, Finset.sum_product]

end Helpers

section CodingMap

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- The unique symbolic coding map $\pi_w : (\mathbb{N} \to \iota) \to X$ onto the
Hutchinson--Barnsley attractor `hr.attractor` of a hyperbolic iterated function system
$w : \iota \to X \to X$ on a nonempty complete metric space $X$. -/
@[expose] noncomputable def ifsCodingMap {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    (ℕ → ι) → X :=
  (existsUnique_codingMap hr).choose

/-- Definitional equality for `Dynamics.ifsCodingMap`. -/
lemma ifsCodingMap_def {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    ifsCodingMap hr = (existsUnique_codingMap hr).choose :=
  rfl

/-- `Dynamics.ifsCodingMap hr` satisfies `Dynamics.IsCodingMap` onto `hr.attractor`. -/
theorem isCodingMap_ifsCodingMap {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    IsCodingMap w (hr.attractor : Set X) (ifsCodingMap hr) :=
  (existsUnique_codingMap hr).choose_spec.1

/-- The range of `Dynamics.ifsCodingMap hr` equals the Hutchinson--Barnsley attractor
`hr.attractor`. -/
@[simp, grind =]
theorem range_ifsCodingMap_eq_attractor {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) :
    Set.range (ifsCodingMap hr) = (hr.attractor : Set X) :=
  (isCodingMap_ifsCodingMap hr).range_eq

/-- Prepending equivariance for `Dynamics.ifsCodingMap`: $\pi_w(i\omega) = w_i(\pi_w(\omega))$. -/
@[simp, grind =]
theorem ifsCodingMap_seqPrepend {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    (i : ι) (ω : ℕ → ι) :
    ifsCodingMap hr (seqPrepend i ω) = w i (ifsCodingMap hr ω) :=
  (isCodingMap_ifsCodingMap hr).map_seqPrepend i ω

/-- Finite-word equivariance for `Dynamics.ifsCodingMap`:
$\pi_w(u\omega) = w_u(\pi_w(\omega))$. -/
@[simp, grind =]
theorem ifsCodingMap_seqAppendWord {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    (u : Word ι) (ω : ℕ → ι) :
    ifsCodingMap hr (seqAppendWord u ω) = wordMap w u (ifsCodingMap hr ω) :=
  (isCodingMap_ifsCodingMap hr).map_seqAppendWord u ω

/-- Any symbolic coding map $\pi : (\mathbb{N} \to \iota) \to X$ for $(w, \mathrm{attractor}(w))$
coincides with `Dynamics.ifsCodingMap hr`. -/
theorem ifsCodingMap_eq_of_isCodingMap {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {π : (ℕ → ι) → X} (hπ : IsCodingMap w (hr.attractor : Set X) π) :
    π = ifsCodingMap hr :=
  hπ.eq_of_isCodingMap (isCodingMap_ifsCodingMap hr)

private lemma dist_ifsCodingMap_le_of_mem_wordCylinder {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) {ω τ : ℕ → ι} {N : ℕ}
    (hτ : τ ∈ PiNat.wordCylinder (seqRestrict ω N)) :
    dist (ifsCodingMap hr τ) (ifsCodingMap hr ω) ≤
      (r : ℝ) ^ N * Metric.diam (hr.attractor : Set X) := by
  have hπ := isCodingMap_ifsCodingMap hr
  have hdist := Metric.dist_le_diam_of_mem
    (isCompact_ifsCell hr.continuous hr.attractor.isCompact (seqRestrict ω N)).isBounded
    (seqRestrict_eq_of_mem_wordCylinder hτ ▸ hπ.mem_ifsCell_seqRestrict τ N)
    (hπ.mem_ifsCell_seqRestrict ω N)
  exact hdist.trans ((diam_ifsCell_le hr hr.attractor.isCompact.isBounded
    (seqRestrict ω N)).trans_eq (by rw [length_seqRestrict]))

/-- Continuity of `Dynamics.ifsCodingMap hr` when the finite alphabet $\iota$ carries any
discrete topology. -/
theorem continuous_ifsCodingMap_of_discrete [TopologicalSpace ι] [DiscreteTopology ι]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    Continuous (ifsCodingMap hr) := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have htend :
      Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam (hr.attractor : Set X)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam (hr.attractor : Set X))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  exact Filter.mem_of_superset
    ((PiNat.isOpen_wordCylinder (seqRestrict ω N)).mem_nhds (mem_wordCylinder_seqRestrict ω N))
    fun τ hτ ↦ (dist_ifsCodingMap_le_of_mem_wordCylinder hr hτ).trans_lt (hN N le_rfl)

/-- Continuity of `Dynamics.ifsCodingMap hr` on $\mathbb{N} \to \iota$ with the discrete
topology `⊥` on $\iota$. -/
theorem continuous_ifsCodingMap {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    let _ : TopologicalSpace ι := ⊥
    Continuous (ifsCodingMap hr) := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  exact continuous_ifsCodingMap_of_discrete hr

/-- Measurability of `Dynamics.ifsCodingMap hr` when $\iota$ carries a discrete measurable space
and $X$ is a Borel metric space. -/
theorem measurable_ifsCodingMap_of_discrete [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace X] [BorelSpace X] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) :
    Measurable (ifsCodingMap hr) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hy₀⟩ := hr.attractor.nonempty
  have hπ := isCodingMap_ifsCodingMap hr
  have htend : Tendsto (fun n : ℕ ↦ fun ω : ℕ → ι ↦ wordMap w (seqRestrict ω n) x₀) atTop
      (𝓝 (ifsCodingMap hr)) := by
    refine tendsto_pi_nhds.mpr fun ω ↦ tendsto_iff_dist_tendsto_zero.mpr ?_
    have hbd : ∀ n : ℕ, dist (wordMap w (seqRestrict ω n) x₀) (ifsCodingMap hr ω) ≤
        (r : ℝ) ^ n * (dist x₀ y₀ + Metric.diam (hr.attractor : Set X)) := fun n ↦ by
      rcases hπ.mem_ifsCell_seqRestrict ω n with ⟨y, hyK, hy_eq⟩
      rw [← hy_eq]
      have hlip := (lipschitzWith_wordMap hr.lipschitzWith (seqRestrict ω n)).dist_le_mul x₀ y
      rw [NNReal.coe_pow, length_seqRestrict] at hlip
      have hdy : dist x₀ y ≤ dist x₀ y₀ + Metric.diam (hr.attractor : Set X) :=
        (dist_triangle x₀ y₀ y).trans (by
          gcongr; exact Metric.dist_le_diam_of_mem hr.attractor.isCompact.isBounded hy₀ hyK)
      exact hlip.trans (mul_le_mul_of_nonneg_left hdy (pow_nonneg r.coe_nonneg n))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const _)
      (fun _ ↦ dist_nonneg) hbd
  refine measurable_of_tendsto_metrizable (fun n ↦ ?_) htend
  simp_rw [seqRestrict_eq_ofFn]
  have hm₁ : Measurable fun (ω : ℕ → ι) (k : Fin n) ↦ ω k :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  have _ : MeasurableSingletonClass (Fin n → ι) := ⟨fun f ↦ by
    rw [show ({f} : Set (Fin n → ι)) = ⋂ k : Fin n, (fun g ↦ g k) ⁻¹' {f k} by
      ext g; simp [funext_iff]]
    exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) MeasurableSet.of_discrete⟩
  exact (Measurable.of_discrete (f := fun f : Fin n → ι ↦ wordMap w (List.ofFn f) x₀)).comp hm₁

/-- Measurability of `Dynamics.ifsCodingMap hr` on $\mathbb{N} \to \iota$ equipped with the
discrete measurable space `⊤` on $\iota$. -/
theorem measurable_ifsCodingMap [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) :
    let _ : MeasurableSpace ι := ⊤
    Measurable (ifsCodingMap hr) := by
  let _ : MeasurableSpace ι := ⊤
  exact measurable_ifsCodingMap_of_discrete hr

end CodingMap

/-! ### Section 2: Hutchinson--Barnsley Invariant Borel Probability Measures -/

section IteratedMeasure

variable {ι X : Type*} [MetricSpace X] [Fintype ι]

/-- Iterated level-$n$ self-similarity expansion for any measure $m$ satisfying
$m = \sum_{i \in \iota} p_i (w_i)_* m$:
$m = \sum_{|u| = n} p_u (w_u)_* m$. -/
theorem measure_eq_sum_wordsOfLength [MeasurableSpace X] [BorelSpace X]
    {w : ι → X → X} (hw : ∀ i, Continuous (w i)) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {m : Measure X} (hm : m = ∑ i : ι, ENNReal.ofReal (p i) • m.map (w i)) (n : ℕ) :
    m = ∑ u ∈ wordsOfLengthFinset ι n,
      ENNReal.ofReal (wordProd p u) • m.map (wordMap w u) := by
  induction n with
  | zero =>
    rw [wordsOfLengthFinset_zero, Finset.sum_singleton, wordProd_nil, ENNReal.ofReal_one,
      one_smul]
    have hid : (wordMap w ([] : Word ι) : X → X) = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  | succ n ih =>
    conv_lhs => rw [hm]
    rw [sum_wordsOfLengthFinset_succ']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [ih]
    ext A hA
    have hi : Measurable (w i) := (hw i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hi hA, finset_sum_measure_apply',
      finset_sum_measure_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_wordMap hw v).measurable (hi hA),
      Measure.map_apply (continuous_wordMap hw (i :: v)).measurable hA, wordProd_cons,
      ENNReal.ofReal_mul (hp0 i), mul_assoc,
      show wordMap w v ⁻¹' (w i ⁻¹' A) = wordMap w (i :: v) ⁻¹' A by
        ext x; simp [wordMap_cons]]

end IteratedMeasure

section InvariantMeasure

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι] [Nonempty ι]

/-- The Hutchinson--Barnsley invariant Borel probability measure
$\mu_{w, p} = (\pi_w)_* \mathbb{P}_p$ on $X$, defined as the pushforward of the i.i.d.
Bernoulli product measure `Dynamics.bernoulliSymMeasure p` (with discrete measurable space `⊤`
on $\iota$) along `Dynamics.ifsCodingMap hr`. -/
@[expose] noncomputable def ifsInvariantMeasure [MeasurableSpace X] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) (p : ι → ℝ) : Measure X :=
  let _ : MeasurableSpace ι := ⊤
  (bernoulliSymMeasure p).map (ifsCodingMap hr)

/-- Definitional equality for `Dynamics.ifsInvariantMeasure`. -/
lemma ifsInvariantMeasure_def [MeasurableSpace X] {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) (p : ι → ℝ) :
    ifsInvariantMeasure hr p =
      let _ : MeasurableSpace ι := ⊤
      (bernoulliSymMeasure p).map (ifsCodingMap hr) :=
  rfl

omit [Nonempty ι] in
private lemma bernoulliSymMeasure_eq_sum_map_seqPrepend' [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSymMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  classical
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [finset_sum_measure_apply']
        simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
  symm
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  let s' : Finset ℕ := (Finset.range (s.sup id)).filter fun k ↦ k + 1 ∈ s
  have hs'_mem : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k ↦
    ⟨fun hk ↦ (Finset.mem_filter.mp hk).2, fun hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := id) hk)),
        hk⟩⟩
  have hpre : ∀ i : ι, seqPrepend i ⁻¹' Set.pi (s : Set ℕ) u =
      if 0 ∈ s then if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅
      else Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) := fun i ↦ by
    ext ω
    by_cases h0 : 0 ∈ s <;> [by_cases hi : i ∈ u 0; skip]
    · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
      exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
        cases n with | zero => simpa using hi | succ k => exact h k hn⟩
    · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe,
        mem_empty_iff_false, iff_false, not_forall]
      exact ⟨0, h0, by simpa using hi⟩
    · simp only [h0, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
      exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
        cases n with | zero => exact (h0 hn).elim | succ k => exact h k hn⟩
  have hprod_s' : ∏ k ∈ s', μ₀ (u (k + 1)) = ∏ n ∈ s.erase 0, μ₀ (u n) :=
    Finset.prod_nbij (· + 1) (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
      (hs'_mem k).mp hk⟩) (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ by
        obtain ⟨hn0, hns⟩ := Finset.mem_erase.mp hn
        cases n with | zero => exact (hn0 rfl).elim | succ k => exact ⟨k, (hs'_mem k).mpr hns, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [finset_sum_measure_apply']
  simp only [smul_apply, smul_eq_mul]
  simp_rw [Measure.map_apply (measurable_seqPrepend'' _)
    (MeasurableSet.pi s.countable_toSet fun n hn ↦ hu n hn), hpre]
  by_cases h0 : 0 ∈ s
  · simp only [h0, ↓reduceIte]
    have hterm : ∀ i : ι, ENNReal.ofReal (p i) * bernoulliSymMeasure p
          (if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅) =
        (ENNReal.ofReal (p i) * (if i ∈ u 0 then 1 else 0)) * ∏ k ∈ s', μ₀ (u (k + 1)) :=
      fun i ↦ by
        split_ifs
        · rw [mul_one, bernoulliSymMeasure_def,
            Measure.infinitePi_pi _ fun k hk ↦ hu (k + 1) ((hs'_mem k).mp hk)]
        · simp
    simp_rw [hterm, ← Finset.sum_mul, hprod_s']
    rw [show (∑ i : ι, ENNReal.ofReal (p i) * if i ∈ u 0 then (1 : ℝ≥0∞) else 0) = μ₀ (u 0) by
        change _ = (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) (u 0)
        rw [finset_sum_measure_apply']
        simp [Measure.dirac_apply' _ (hu 0 h0), Set.indicator_apply],
      Finset.mul_prod_erase s (fun n ↦ μ₀ (u n)) h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_mul, show (∑ i : ι, ENNReal.ofReal (p i)) = 1 by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one],
      one_mul, bernoulliSymMeasure_def,
      Measure.infinitePi_pi _ (fun k hk ↦ hu (k + 1) ((hs'_mem k).mp hk)), hprod_s',
      Finset.erase_eq_of_notMem h0]

/-- `Dynamics.ifsInvariantMeasure hr p` is a Borel probability measure on $X$ whenever
$p_i \ge 0$ for all $i \in \iota$ and $\sum_{i \in \iota} p_i = 1$. -/
theorem isProbabilityMeasure_ifsInvariantMeasure [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (ifsInvariantMeasure hr p) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
    ⟨by rw [finset_sum_measure_apply']
        simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
  rw [ifsInvariantMeasure_def,
    Measure.isProbabilityMeasure_map_iff (measurable_ifsCodingMap hr).aemeasurable,
    bernoulliSymMeasure_def]
  infer_instance

/-- `Dynamics.ifsInvariantMeasure hr p` assigns measure zero to the complement of the
Hutchinson--Barnsley attractor `hr.attractor`. -/
theorem ifsInvariantMeasure_attractor_compl [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) (p : ι → ℝ) :
    ifsInvariantMeasure hr p (hr.attractor : Set X)ᶜ = 0 := by
  let _ : MeasurableSpace ι := ⊤
  rw [ifsInvariantMeasure_def,
    Measure.map_apply (measurable_ifsCodingMap hr)
      hr.attractor.isCompact.isClosed.measurableSet.compl,
    ← range_ifsCodingMap_eq_attractor hr,
    show ifsCodingMap hr ⁻¹' (Set.range (ifsCodingMap hr))ᶜ = ∅ by
      ext ω
      simp only [mem_preimage, mem_compl_iff, mem_range, exists_apply_eq_apply,
        not_true_eq_false, mem_empty_iff_false],
    measure_empty]

/-- For nonnegative weights $p : \iota \to \mathbb{R}$ summing to $1$,
`Dynamics.ifsInvariantMeasure hr p` assigns full measure $1$ to the attractor `hr.attractor`. -/
theorem ifsInvariantMeasure_attractor [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ifsInvariantMeasure hr p (hr.attractor : Set X) = 1 := by
  have _ := isProbabilityMeasure_ifsInvariantMeasure hr hp0 hp1
  have hadd := measure_add_measure_compl hr.attractor.isCompact.isClosed.measurableSet
    (μ := ifsInvariantMeasure hr p)
  rw [ifsInvariantMeasure_attractor_compl hr p, add_zero, measure_univ] at hadd
  exact hadd

/-- If $S \subseteq X$ is a nonempty closed set mapped into itself by every branch $w_i$, then
`Dynamics.ifsInvariantMeasure hr p` assigns measure zero to $S^c$. -/
theorem ifsInvariantMeasure_subset_compl [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) (p : ι → ℝ)
    {S : Set X} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hmaps : ∀ i : ι, MapsTo (w i) S S) :
    ifsInvariantMeasure hr p Sᶜ = 0 := by
  have hsub : (hr.attractor : Set X) ⊆ S := by
    rw [hr.attractor_eq]
    exact attractor_subset_of_mapsTo hr.isHyperbolicIFS hS_closed hS_ne hmaps
  exact measure_mono_null (compl_subset_compl.mpr hsub) (ifsInvariantMeasure_attractor_compl hr p)

/-- Self-similarity (invariance) equation for `Dynamics.ifsInvariantMeasure`:
$\mu_{w, p} = \sum_{i \in \iota} p_i (w_i)_* \mu_{w, p}$ whenever $p_i \ge 0$ and
$\sum_{i \in \iota} p_i = 1$. -/
theorem ifsInvariantMeasure_eq_sum_map [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ifsInvariantMeasure hr p =
      ∑ i : ι, ENNReal.ofReal (p i) • (ifsInvariantMeasure hr p).map (w i) := by
  let _ : MeasurableSpace ι := ⊤
  have hmeas : Measurable (ifsCodingMap hr) := measurable_ifsCodingMap hr
  ext A hA
  rw [ifsInvariantMeasure_def, Measure.map_apply hmeas hA, finset_sum_measure_apply',
    show bernoulliSymMeasure p (ifsCodingMap hr ⁻¹' A) =
        ∑ i : ι, ENNReal.ofReal (p i) *
          (bernoulliSymMeasure p).map (seqPrepend i) (ifsCodingMap hr ⁻¹' A) by
      conv_lhs => rw [bernoulliSymMeasure_eq_sum_map_seqPrepend' hp0 hp1]
      rw [finset_sum_measure_apply']
      simp only [smul_apply, smul_eq_mul]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi : Measurable (w i) := (hr.continuous i).measurable
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_seqPrepend'' i) (hmeas hA), Measure.map_apply hwi hA,
    Measure.map_apply hmeas (hwi hA),
    show seqPrepend i ⁻¹' (ifsCodingMap hr ⁻¹' A) = ifsCodingMap hr ⁻¹' (w i ⁻¹' A) by
      ext ω; simp [ifsCodingMap_seqPrepend hr i ω]]

/-- Iterated level-$n$ self-similarity decomposition for `Dynamics.ifsInvariantMeasure`. -/
theorem ifsInvariantMeasure_eq_sum_wordsOfLength [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) :
    ifsInvariantMeasure hr p = ∑ u ∈ wordsOfLengthFinset ι n,
      ENNReal.ofReal (wordProd p u) • (ifsInvariantMeasure hr p).map (wordMap w u) :=
  measure_eq_sum_wordsOfLength hr.continuous hp0 (ifsInvariantMeasure_eq_sum_map hr hp0 hp1) n

omit [CompleteSpace X] [Nonempty ι] in
private lemma integral_bounded_lipschitz_eq_of_eq_sum_map [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (w i))
    (hμ : μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (w i))
    {L : ℝ≥0} {f : X → ℝ} (hfL : LipschitzWith L f) (hfb : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂ν = ∫ x, f x ∂μ := by
  have hf_cont : Continuous f := hfL.continuous
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let h : ℕ → X → ℝ := fun n x ↦ min (2 : ℝ) ((L : ℝ) * (r : ℝ) ^ n * dist x x₀)
  have hh_cont : ∀ n : ℕ, Continuous (h n) := fun n ↦
    continuous_const.min (continuous_const.mul (continuous_id.dist continuous_const))
  have hh_bd : ∀ (n : ℕ) (x : X), ‖h n x‖ ≤ 2 := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by positivity))]
    exact min_le_left _ _
  have happrox : ∀ (m : Measure X) [IsProbabilityMeasure m],
      m = ∑ i : ι, ENNReal.ofReal (p i) • m.map (w i) → ∀ n : ℕ,
        |∫ x, f x ∂m - ∑ u ∈ wordsOfLengthFinset ι n,
          wordProd p u * f (wordMap w u x₀)| ≤ ∫ x, h n x ∂m := by
    intro m _ hm n
    have hsplit : ∫ x, f x ∂m =
        ∑ u ∈ wordsOfLengthFinset ι n, wordProd p u * ∫ x, f (wordMap w u x) ∂m := by
      conv_lhs => rw [measure_eq_sum_wordsOfLength hr.continuous hp0 hm n]
      rw [integral_finsetSum_measure fun u _ ↦ (Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)).smul_measure
        ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (wordProd_nonneg hp0 u), smul_eq_mul,
        integral_map (continuous_wordMap hr.continuous u).aemeasurable
          hf_cont.aestronglyMeasurable]
    rw [hsplit, ← Finset.sum_sub_distrib]
    have hh_int : Integrable (h n) m :=
      Integrable.of_bound (hh_cont n).aestronglyMeasurable 2 (Eventually.of_forall (hh_bd n))
    have hterm : ∀ u ∈ wordsOfLengthFinset ι n,
        |wordProd p u * ∫ x, f (wordMap w u x) ∂m - wordProd p u * f (wordMap w u x₀)| ≤
          wordProd p u * ∫ x, h n x ∂m := fun u hu ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (wordProd_nonneg hp0 u)]
      refine mul_le_mul_of_nonneg_left ?_ (wordProd_nonneg hp0 u)
      have hint_u : Integrable (fun x ↦ f (wordMap w u x)) m := Integrable.of_bound
        (hf_cont.comp (continuous_wordMap hr.continuous u)).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb _)
      rw [show ∫ x, f (wordMap w u x) ∂m - f (wordMap w u x₀) =
          ∫ x, (f (wordMap w u x) - f (wordMap w u x₀)) ∂m by
        rw [integral_sub hint_u (integrable_const _), integral_const, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_smul]]
      refine abs_integral_le_integral_abs.trans
        (integral_mono (hint_u.sub (integrable_const _)).abs hh_int fun x ↦ le_min
          ((abs_sub _ _).trans ((add_le_add (hfb _) (hfb _)).trans (by norm_num))) ?_)
      have h1 : |f (wordMap w u x) - f (wordMap w u x₀)| ≤
          (L : ℝ) * dist (wordMap w u x) (wordMap w u x₀) := by
        simpa [Real.dist_eq] using hfL.dist_le_mul (wordMap w u x) (wordMap w u x₀)
      have h2 : dist (wordMap w u x) (wordMap w u x₀) ≤ (r : ℝ) ^ n * dist x x₀ := by
        have hlip := (lipschitzWith_wordMap hr.lipschitzWith u).dist_le_mul x x₀
        rwa [NNReal.coe_pow, mem_wordsOfLengthFinset_iff.mp hu] at hlip
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans_eq (by ring))
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq <| by
      rw [← Finset.sum_mul, sum_wordsOfLengthFinset_wordProd, hp1, one_pow, one_mul])
  have htend0 : ∀ (m : Measure X) [IsProbabilityMeasure m],
      Tendsto (fun n : ℕ ↦ ∫ x, h n x ∂m) atTop (𝓝 0) := fun m _ ↦ by
    rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂m by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun n ↦ (hh_cont n).aestronglyMeasurable) (integrable_const 2)
      (fun n ↦ Eventually.of_forall (hh_bd n)) (Eventually.of_forall fun x ↦ ?_)
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).const_mul (L : ℝ)).mul_const (dist x x₀)
    rw [mul_zero, zero_mul] at ht
    simpa [h, min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
      (tendsto_const_nhds (x := (2 : ℝ))).min ht
  refine sub_eq_zero.mp <| abs_nonpos_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (htend0 ν).add (htend0 μ)) fun n ↦ ?_
  set S := ∑ u ∈ wordsOfLengthFinset ι n, wordProd p u * f (wordMap w u x₀)
  calc |∫ x, f x ∂ν - ∫ x, f x ∂μ|
      = |(∫ x, f x ∂ν - S) - (∫ x, f x ∂μ - S)| := by ring_nf
    _ ≤ |∫ x, f x ∂ν - S| + |∫ x, f x ∂μ - S| := abs_sub _ _
    _ ≤ ∫ x, h n x ∂ν + ∫ x, h n x ∂μ := add_le_add (happrox ν hν n) (happrox μ hμ n)

/-- **Uniqueness of the Hutchinson--Barnsley invariant Borel probability measure**: on any
nonempty complete metric space $X$ equipped with its Borel $\sigma$-algebra, any Borel probability
measure $\nu$ satisfying $\nu = \sum_{i \in \iota} p_i (w_i)_* \nu$ for nonnegative weights $p$
with $\sum_{i \in \iota} p_i = 1$ coincides with `Dynamics.ifsInvariantMeasure hr p`. -/
theorem eq_ifsInvariantMeasure_of_eq_sum_map [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (w i)) :
    ν = ifsInvariantMeasure hr p := by
  let μ := ifsInvariantMeasure hr p
  have hμ_prob := isProbabilityMeasure_ifsInvariantMeasure hr hp0 hp1
  have hμ_eq := ifsInvariantMeasure_eq_sum_map hr hp0 hp1
  refine ext_of_generate_finite {s : Set X | IsClosed s}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (fun s hs ↦ ?_) (by rw [measure_univ, measure_univ])
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  let g : ℕ → X → ℝ := fun k x ↦ max 0 (1 - (k : ℝ) * Metric.infDist x s)
  have hg_lip : ∀ k : ℕ, LipschitzWith k (g k) := fun k ↦
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq (1 - _),
        show 1 - (k : ℝ) * Metric.infDist x s - (1 - (k : ℝ) * Metric.infDist y s) =
          -(k : ℝ) * (Metric.infDist x s - Metric.infDist y s) by ring,
        abs_mul, abs_neg, Nat.abs_cast, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt s).dist_le_mul x y)
        (Nat.cast_nonneg k)).const_max (0 : ℝ)
  have hg_bd : ∀ k x, |g k x| ≤ 1 := fun k x ↦ abs_le.mpr
    ⟨by linarith [le_max_left (0 : ℝ) (1 - (k : ℝ) * Metric.infDist x s)],
      max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg))⟩
  have hg_tend : ∀ x : X, Tendsto (fun k : ℕ ↦ g k x) atTop
      (𝓝 (s.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact tendsto_const_nhds.congr fun k ↦ by simp [g, (hs.mem_iff_infDist_zero hs_ne).mp hx]
    · rw [indicator_of_notMem hx]
      have hpos : 0 < Metric.infDist x s := (hs.notMem_iff_infDist_pos hs_ne).mp hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x s)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_gt : 1 < (k : ℝ) * Metric.infDist x s :=
        (div_lt_iff₀ hpos).mp (hN.trans_le (Nat.cast_le.mpr hk))
      exact max_eq_left (by linarith)
  have hg_int_tend : ∀ (m : Measure X) [IsProbabilityMeasure m],
      Tendsto (fun k : ℕ ↦ ∫ x, g k x ∂m) atTop (𝓝 (m.real s)) := fun m _ ↦ by
    rw [show m.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂m by
      simp [integral_indicator hs.measurableSet, Measure.real_def]]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hg_lip k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd k x)
      (Eventually.of_forall hg_tend)
  have hreal_eq : ν.real s = μ.real s := tendsto_nhds_unique (hg_int_tend ν) <| by
    simpa only [fun k ↦ integral_bounded_lipschitz_eq_of_eq_sum_map hr hp0 hp1 hν hμ_eq
      (hg_lip k) (hg_bd k)] using hg_int_tend μ
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν s),
    ← ENNReal.ofReal_toReal (measure_ne_top μ s)]
  exact congrArg ENNReal.ofReal hreal_eq

/-- Existence and uniqueness of the Hutchinson--Barnsley invariant Borel probability measure:
for any hyperbolic IFS $w$ on a nonempty complete metric space $X$ and nonnegative weights
$p : \iota \to \mathbb{R}$ summing to $1$, there exists a unique Borel probability measure $\mu$
on $X$ satisfying $\mu = \sum_{i \in \iota} p_i (w_i)_* \mu$. -/
theorem existsUnique_ifsInvariantMeasure [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∃! μ : Measure X,
      IsProbabilityMeasure μ ∧ μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (w i) :=
  ⟨ifsInvariantMeasure hr p,
    ⟨isProbabilityMeasure_ifsInvariantMeasure hr hp0 hp1,
      ifsInvariantMeasure_eq_sum_map hr hp0 hp1⟩,
    fun _ ⟨hprob, hν⟩ ↦ @eq_ifsInvariantMeasure_of_eq_sum_map ι X _ _ _ _ _ _ _ r w hr p
      hp0 hp1 _ hprob hν⟩

/-- Agreement between `Dynamics.ifsInvariantMeasure` and `Dynamics.bernoulliSelfSimilarMeasure` on
1D contracting affine similarity iterated function systems. -/
theorem ifsInvariantMeasure_affineSimIFS [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (p : ι → ℝ) :
    ifsInvariantMeasure (isHyperbolicIFSWith_affineSimIFS (t := t) hr0 hr1) p =
      bernoulliSelfSimilarMeasure r t p := by
  have htop : (‹MeasurableSpace ι›) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ MeasurableSet.of_discrete
  have hhyp := isHyperbolicIFSWith_affineSimIFS (t := t) hr0 hr1
  have hK : Set.range (affineSimCodingMap r t) = (hhyp.attractor : Set ℝ) := by
    rw [hhyp.attractor_eq]
    exact congr_arg SetLike.coe (eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS
      (B := ⟨⟨Set.range (affineSimCodingMap r t), isCompact_range_affineSimCodingMap hr0 hr1⟩,
        Set.range_nonempty _⟩)
      (iUnion_image_range_affineSimCodingMap hr0 hr1))
  have hcod : affineSimCodingMap r t = ifsCodingMap hhyp :=
    ifsCodingMap_eq_of_isCodingMap hhyp (hK ▸ isCodingMap_affineSimCodingMap hr0 hr1)
  rw [ifsInvariantMeasure_def, bernoulliSelfSimilarMeasure_def, hcod]
  exact congrArg (fun (m : MeasurableSpace ι) ↦
    (@bernoulliSymMeasure ι _ m p).map (ifsCodingMap hhyp)) htop.symm

end InvariantMeasure

/-! ### Section 3: Topological Support and Concrete Witnesses on $\mathbb{R}$ -/

section SupportAndWitnesses

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι] [Nonempty ι]

/-- The topological support of `Dynamics.ifsInvariantMeasure hr p` is always contained in the
Hutchinson--Barnsley attractor `hr.attractor`. -/
theorem support_ifsInvariantMeasure_subset [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) (p : ι → ℝ) :
    (ifsInvariantMeasure hr p).support ⊆ (hr.attractor : Set X) :=
  Measure.support_subset_of_isClosed hr.attractor.isCompact.isClosed
    (ifsInvariantMeasure_attractor_compl hr p)

/-- When all probability weights are strictly positive ($p_i > 0$ for every $i \in \iota$ and
$\sum_{i \in \iota} p_i = 1$), the topological support of `Dynamics.ifsInvariantMeasure hr p`
equals the full Hutchinson--Barnsley attractor `hr.attractor`. -/
theorem support_ifsInvariantMeasure_eq [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (ifsInvariantMeasure hr p).support = (hr.attractor : Set X) := by
  refine Subset.antisymm (support_ifsInvariantMeasure_subset hr p) fun x hx ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ω, rfl⟩ := (range_ifsCodingMap_eq_attractor hr).symm ▸ hx
  have htend :
      Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam (hr.attractor : Set X)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam (hr.attractor : Set X))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let u : Word ι := seqRestrict ω N
  have hcyl_sub : PiNat.wordCylinder u ⊆ (ifsCodingMap hr) ⁻¹' interior U := fun τ hτ ↦
    interior_maximal hball isOpen_ball
      ((dist_ifsCodingMap_le_of_mem_wordCylinder hr hτ).trans_lt (hN N le_rfl))
  let _ : MeasurableSpace ι := ⊤
  have hmeas : Measurable (ifsCodingMap hr) := measurable_ifsCodingMap hr
  calc (0 : ℝ≥0∞)
      < bernoulliSymMeasure p (PiNat.wordCylinder u) := by
        rw [bernoulliSymMeasure_wordCylinder (fun i ↦ (hp0 i).le) hp1 u]
        exact ENNReal.ofReal_pos.mpr (wordProd_pos hp0 u)
    _ ≤ bernoulliSymMeasure p ((ifsCodingMap hr) ⁻¹' interior U) := measure_mono hcyl_sub
    _ = ifsInvariantMeasure hr p (interior U) := by
        rw [ifsInvariantMeasure_def, Measure.map_apply hmeas isOpen_interior.measurableSet]
    _ ≤ ifsInvariantMeasure hr p U := measure_mono interior_subset

/-- The Hutchinson--Barnsley attractor of `Dynamics.halfContractionIFS` on $\mathbb{R}$ is
$[0, 2]$. -/
theorem attractor_isHyperbolicIFSWith_halfContractionIFS :
    (isHyperbolicIFSWith_halfContractionIFS.attractor : Set ℝ) = Set.Icc (0 : ℝ) 2 := by
  let B : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨Set.Icc (0 : ℝ) 2, isCompact_Icc⟩, nonempty_Icc.mpr (by norm_num)⟩
  have hB : (⋃ i : Fin 2, halfContractionIFS i '' (B : Set ℝ)) = (B : Set ℝ) := by
    ext x
    simp only [B, TopologicalSpace.NonemptyCompacts.coe_mk, TopologicalSpace.Compacts.coe_mk,
      mem_iUnion, mem_image, mem_Icc, halfContractionIFS_apply]
    exact ⟨fun ⟨i, y, ⟨hy0, hy2⟩, hyx⟩ ↦ by
        fin_cases i <;> norm_num at hyx <;> constructor <;> linarith,
      fun ⟨hx0, hx2⟩ ↦ if hx1 : x ≤ 1 then ⟨0, 2 * x, ⟨by linarith, by linarith⟩, by norm_num; ring⟩
        else ⟨1, 2 * x - 2, ⟨by linarith, by linarith⟩, by norm_num; ring⟩⟩
  rw [isHyperbolicIFSWith_halfContractionIFS.attractor_eq]
  exact congr_arg SetLike.coe
    (eq_attractor_of_iUnion_image_eq isHyperbolicIFS_halfContractionIFS hB).symm

/-- Positive witness on $\mathbb{R}$: for `Dynamics.halfContractionIFS` with strictly positive
uniform weights $(1/2, 1/2)$, the topological support of `Dynamics.ifsInvariantMeasure` equals the
full attractor $[0, 2]$. -/
theorem support_ifsInvariantMeasure_halfContractionIFS_uniform :
    (ifsInvariantMeasure isHyperbolicIFSWith_halfContractionIFS
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ))).support =
      (isHyperbolicIFSWith_halfContractionIFS.attractor : Set ℝ) :=
  support_ifsInvariantMeasure_eq isHyperbolicIFSWith_halfContractionIFS
    (p := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by rw [Fin.sum_univ_two]; norm_num)

/-- Positive existential witness: there exists a hyperbolic IFS on $\mathbb{R}$ with strictly
positive weights summing to $1$ whose invariant measure support equals its attractor. -/
theorem exists_support_ifsInvariantMeasure_eq_attractor :
    ∃ (r : ℝ≥0) (w : Fin 2 → ℝ → ℝ) (hr : IsHyperbolicIFSWith r w) (p : Fin 2 → ℝ),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        (ifsInvariantMeasure hr p).support = (hr.attractor : Set ℝ) :=
  ⟨1 / 2, halfContractionIFS, isHyperbolicIFSWith_halfContractionIFS, fun _ ↦ 1 / 2,
    fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num,
    support_ifsInvariantMeasure_halfContractionIFS_uniform⟩

/-- For `Dynamics.halfContractionIFS` with degenerate weights $(1, 0)$, the unique invariant Borel
probability measure is the Dirac mass $\delta_0$. -/
theorem ifsInvariantMeasure_halfContractionIFS_degenerate :
    ifsInvariantMeasure isHyperbolicIFSWith_halfContractionIFS
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = Measure.dirac (0 : ℝ) := by
  symm
  refine eq_ifsInvariantMeasure_of_eq_sum_map isHyperbolicIFSWith_halfContractionIFS
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) ?_
  rw [Fin.sum_univ_two]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [↓reduceIte, h10, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul,
    add_zero]
  rw [Measure.map_dirac' (isHyperbolicIFSWith_halfContractionIFS.continuous 0).measurable]
  norm_num [halfContractionIFS_apply]

/-- For `Dynamics.halfContractionIFS` with degenerate weights $(1, 0)$, the topological support of
the invariant measure is $\{0\}$. -/
theorem support_ifsInvariantMeasure_halfContractionIFS_degenerate :
    (ifsInvariantMeasure isHyperbolicIFSWith_halfContractionIFS
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)).support = {(0 : ℝ)} := by
  rw [ifsInvariantMeasure_halfContractionIFS_degenerate]
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_singleton (by simp))
    fun x hx ↦ ?_
  obtain rfl : x = 0 := mem_singleton_iff.mp hx
  rw [Measure.mem_support_iff_forall]
  intro U hU
  calc (0 : ℝ≥0∞)
      < (Measure.dirac (0 : ℝ)) (interior U) := by
        rw [Measure.dirac_apply' _ isOpen_interior.measurableSet,
          Set.indicator_of_mem (mem_interior_iff_mem_nhds.mpr hU)]
        exact zero_lt_one
    _ ≤ (Measure.dirac (0 : ℝ)) U := measure_mono interior_subset

/-- For `Dynamics.halfContractionIFS` with degenerate weights $(1, 0)$, the support $\{0\}$ of
the invariant measure is a proper subset of the attractor $[0, 2]$. -/
theorem support_ifsInvariantMeasure_halfContractionIFS_degenerate_ssubset :
    (ifsInvariantMeasure isHyperbolicIFSWith_halfContractionIFS
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)).support ⊂
      (isHyperbolicIFSWith_halfContractionIFS.attractor : Set ℝ) := by
  rw [support_ifsInvariantMeasure_halfContractionIFS_degenerate,
    attractor_isHyperbolicIFSWith_halfContractionIFS,
    Set.ssubset_iff_of_subset (singleton_subset_iff.mpr (by norm_num))]
  exact ⟨2, by norm_num, by norm_num⟩

/-- Sharpness witness showing that strict positivity $p_i > 0$ in
`Dynamics.support_ifsInvariantMeasure_eq` cannot be relaxed to $p_i \ge 0$: there exist a
hyperbolic IFS on $\mathbb{R}$ and nonnegative weights summing to $1$ whose invariant measure
support is unequal to (strictly contained in) its attractor. -/
theorem exists_support_ifsInvariantMeasure_ne_attractor :
    ∃ (r : ℝ≥0) (w : Fin 2 → ℝ → ℝ) (hr : IsHyperbolicIFSWith r w) (p : Fin 2 → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (ifsInvariantMeasure hr p).support ≠ (hr.attractor : Set ℝ) :=
  ⟨1 / 2, halfContractionIFS, isHyperbolicIFSWith_halfContractionIFS,
    fun i ↦ if i = 0 then 1 else 0,
    fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.sum_univ_two]; norm_num,
    support_ifsInvariantMeasure_halfContractionIFS_degenerate_ssubset.ne⟩

end SupportAndWitnesses

/-! ### Section 4: Markov Transfer Operator and $W_1$-Wasserstein Convergence -/

section MarkovOperator

open TauCeti

/-- The Hutchinson--Barnsley Markov transfer operator on measures:
$M_{w, p}(\nu) = \sum_{i \in \iota} \max(p_i, 0)\, (w_i)_* \nu$. -/
@[expose] noncomputable def ifsMarkovOp {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (w : ι → X → X) (p : ι → ℝ) (ν : Measure X) : Measure X :=
  ∑ i : ι, ENNReal.ofReal (p i) • ν.map (w i)

/-- Definitional equality for `Dynamics.ifsMarkovOp`. -/
lemma ifsMarkovOp_def {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (w : ι → X → X) (p : ι → ℝ) (ν : Measure X) :
    ifsMarkovOp w p ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (w i) :=
  rfl

/-- Nonnegative probability weights preserve probability measures under `Dynamics.ifsMarkovOp`. -/
theorem isProbabilityMeasure_ifsMarkovOp {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {w : ι → X → X} (hw : ∀ i, Measurable (w i)) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ifsMarkovOp w p ν) := by
  refine ⟨?_⟩
  rw [ifsMarkovOp_def, finset_sum_measure_apply']
  have hterm (i : ι) :
      (ENNReal.ofReal (p i) • ν.map (w i)) Set.univ = ENNReal.ofReal (p i) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (hw i) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one]

/-- Iterates of `Dynamics.ifsMarkovOp` preserve probability measures for weights `p ≥ 0`,
`∑ p = 1`. -/
theorem isProbabilityMeasure_iterate_ifsMarkovOp {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {w : ι → X → X} (hw : ∀ i, Measurable (w i)) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure ((ifsMarkovOp w p)^[n] ν) := by
  induction n with
  | zero => simpa
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact isProbabilityMeasure_ifsMarkovOp hw hp0 hp1 _

/-- **Weighted $W_1$-Wasserstein contraction**: for $r_i$-Lipschitz branch maps $w_i$ on a
second-countable Borel metric space $X$,
$W_1(M_{w, p} \mu, M_{w, p} \nu) \le \bigl(\sum_i \max(p_i, 0)\, r_i\bigr)\, W_1(\mu, \nu)$. -/
theorem wassersteinEDist_one_ifsMarkovOp_le {ι X : Type*} [Fintype ι] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {r : ι → ℝ≥0} {w : ι → X → X} (hw : ∀ i, LipschitzWith (r i) (w i))
    (p : ι → ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist 1 (ifsMarkovOp w p μ) (ifsMarkovOp w p ν) ≤
      (∑ i : ι, ENNReal.ofReal (p i) * (r i : ℝ≥0∞)) * wassersteinEDist 1 μ ν := by
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist
  have hmeas (i : ι) : Measurable (w i) := (hw i).continuous.measurable
  set c : ℝ≥0∞ := ∑ i : ι, ENNReal.ofReal (p i) * (r i : ℝ≥0∞)
  have hstep (π : Measure (X × X)) (hπ : IsCoupling π μ ν) :
      wassersteinEDist 1 (ifsMarkovOp w p μ) (ifsMarkovOp w p ν) ≤
        c * ∫⁻ z, edist z.1 z.2 ∂π := by
    let π' := ∑ i : ι, ENNReal.ofReal (p i) • π.map (Prod.map (w i) (w i))
    have hπ' : IsCoupling π' (ifsMarkovOp w p μ) (ifsMarkovOp w p ν) := by
      have hsum := IsCoupling.sum fun i : ι ↦
        (hπ.map (hmeas i) (hmeas i)).smul (ENNReal.ofReal (p i))
      simpa only [Measure.sum_fintype, ifsMarkovOp_def, π'] using hsum
    rw [wassersteinEDist_one_eq_transportCost hd]
    calc transportCost (fun z : X × X ↦ edist z.1 z.2)
            (ifsMarkovOp w p μ) (ifsMarkovOp w p ν)
          ≤ ∫⁻ z, edist z.1 z.2 ∂π' := transportCost_le_lintegral hπ' _
      _ = ∑ i : ι, ENNReal.ofReal (p i) *
            ∫⁻ z, edist z.1 z.2 ∂(π.map (Prod.map (w i) (w i))) := by
          rw [lintegral_finsetSum_measure]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∑ i : ι, ENNReal.ofReal (p i) * ∫⁻ z, edist (w i z.1) (w i z.2) ∂π :=
          Finset.sum_congr rfl fun i _ ↦
            congrArg _ (lintegral_map hd ((hmeas i).prodMap (hmeas i)))
      _ ≤ ∑ i : ι, ENNReal.ofReal (p i) * ((r i : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂π) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((lintegral_mono fun z : X × X ↦ hw i z.1 z.2).trans_eq
              (lintegral_const_mul _ hd)) zero_le
      _ = c * ∫⁻ z, edist z.1 z.2 ∂π := by simp only [c, Finset.sum_mul, mul_assoc]
  by_cases hc0 : c = 0
  · simpa [hc0] using hstep (μ.prod ν) (isCoupling_prod μ ν)
  · have hctop : c ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
    rw [wassersteinEDist_one_eq_transportCost hd μ ν, mul_comm c,
      ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop)]
    refine le_transportCost fun π hπ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm _ c]
    exact hstep π hπ

/-- **Uniform $W_1$-Wasserstein contraction** for `Dynamics.ifsMarkovOp` when every branch $w_i$
is $r_0$-Lipschitz and $p_i \ge 0$, $\sum_{i \in \iota} p_i = 1$. -/
theorem wassersteinEDist_one_ifsMarkovOp_le_of_lipschitzWith {ι X : Type*} [Fintype ι]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {r₀ : ℝ≥0} {w : ι → X → X} (hw : ∀ i, LipschitzWith r₀ (w i))
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist 1 (ifsMarkovOp w p μ) (ifsMarkovOp w p ν) ≤
      (r₀ : ℝ≥0∞) * wassersteinEDist 1 μ ν := by
  refine (wassersteinEDist_one_ifsMarkovOp_le hw p μ ν).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1,
    ENNReal.ofReal_one, one_mul]

/-- `Dynamics.ifsInvariantMeasure hr p` is a fixed point of `Dynamics.ifsMarkovOp w p`. -/
theorem ifsMarkovOp_ifsInvariantMeasure {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ifsMarkovOp w p (ifsInvariantMeasure hr p) = ifsInvariantMeasure hr p :=
  (ifsInvariantMeasure_eq_sum_map hr hp0 hp1).symm

/-- Any Borel probability measure fixed by `Dynamics.ifsMarkovOp w p` coincides with
`Dynamics.ifsInvariantMeasure hr p`. -/
theorem eq_ifsInvariantMeasure_of_ifsMarkovOp_eq {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ifsMarkovOp w p ν = ν) :
    ν = ifsInvariantMeasure hr p :=
  eq_ifsInvariantMeasure_of_eq_sum_map hr hp0 hp1 hν.symm

/-- Supported on the compact attractor `hr.attractor`, `Dynamics.ifsInvariantMeasure hr p` has
finite first moment. -/
theorem hasFiniteMoment_ifsInvariantMeasure {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    HasFiniteMoment 1 (ifsInvariantMeasure hr p) := by
  have _ : IsProbabilityMeasure (ifsInvariantMeasure hr p) :=
    isProbabilityMeasure_ifsInvariantMeasure hr hp0 hp1
  obtain ⟨x₀, _⟩ := hr.attractor.nonempty
  refine hasFiniteMoment_of_ae_mem_of_isBounded x₀ hr.attractor.isCompact.isBounded ?_
  rw [ae_iff]
  exact ifsInvariantMeasure_attractor_compl hr p

/-- **Geometric $W_1$-Wasserstein convergence** of iterates of `Dynamics.ifsMarkovOp`:
$W_1(M_{w, p}^n \nu, \mu) \le r_0^n \, W_1(\nu, \mu)$. -/
theorem wassersteinEDist_one_iterate_ifsMarkovOp_le {ι X : Type*} [Fintype ι] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {r₀ : ℝ≥0} {w : ι → X → X} (hw : ∀ i, LipschitzWith r₀ (w i))
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hμ : ifsMarkovOp w p μ = μ) (n : ℕ) :
    wassersteinEDist 1 ((ifsMarkovOp w p)^[n] ν) μ ≤
      (r₀ : ℝ≥0∞) ^ n * wassersteinEDist 1 ν μ := by
  have hmeas (i : ι) : Measurable (w i) := (hw i).continuous.measurable
  induction n with
  | zero => simp
  | succ n ih =>
    have _ : IsProbabilityMeasure ((ifsMarkovOp w p)^[n] ν) :=
      isProbabilityMeasure_iterate_ifsMarkovOp hmeas hp0 hp1 ν n
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc wassersteinEDist 1 (ifsMarkovOp w p ((ifsMarkovOp w p)^[n] ν)) μ
        = wassersteinEDist 1 (ifsMarkovOp w p ((ifsMarkovOp w p)^[n] ν))
            (ifsMarkovOp w p μ) := by rw [hμ]
      _ ≤ (r₀ : ℝ≥0∞) * wassersteinEDist 1 ((ifsMarkovOp w p)^[n] ν) μ :=
          wassersteinEDist_one_ifsMarkovOp_le_of_lipschitzWith hw hp0 hp1 _ μ
      _ ≤ (r₀ : ℝ≥0∞) * ((r₀ : ℝ≥0∞) ^ n * wassersteinEDist 1 ν μ) :=
          mul_le_mul_of_nonneg_left ih zero_le

/-- For any Borel probability measure $\nu$ with finite first moment on a second-countable complete
metric space, $W_1(M_{w, p}^n \nu, \mu_{w, p}) \to 0$ as $n \to \infty$. -/
theorem tendsto_wassersteinEDist_one_iterate_ifsMarkovOp {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {r₀ : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r₀ w)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ν : Measure X) [IsProbabilityMeasure ν] (hν : HasFiniteMoment 1 ν) :
    Tendsto (fun n ↦ wassersteinEDist 1 ((ifsMarkovOp w p)^[n] ν)
      (ifsInvariantMeasure hr p)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (ifsInvariantMeasure hr p) :=
    isProbabilityMeasure_ifsInvariantMeasure hr hp0 hp1
  have hfin : wassersteinEDist 1 ν (ifsInvariantMeasure hr p) ≠ ⊤ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hν).mp (hasFiniteMoment_ifsInvariantMeasure hr hp0 hp1)
  have hzero : Tendsto (fun n ↦ (r₀ : ℝ≥0∞) ^ n *
      wassersteinEDist 1 ν (ifsInvariantMeasure hr p)) atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.coe_lt_one_iff.mpr hr.lt_one)) (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ ↦ bot_le)
    fun n ↦ wassersteinEDist_one_iterate_ifsMarkovOp_le hr.lipschitzWith hp0 hp1 ν
      (ifsInvariantMeasure hr p) (ifsMarkovOp_ifsInvariantMeasure hr hp0 hp1) n

end MarkovOperator

end Dynamics
