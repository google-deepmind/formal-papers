module

public import PaperLib.Dynamics.IntervalMap.GaussMap.Lyapunov
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Continued-Fraction Bernoulli Measures and Typical Cylinders

Develops the symbolic coding, Bernoulli measures, and typical-cylinder equipartition theory of
the classical Gauss map `GenContFract.gaussMap` on finitely supported subshifts
$K_{B_0} \subseteq \mathbb{I} = (0, 1) \setminus \mathbb{Q}$:

1. **Continued-fraction coding map and limit set (`cfCodingMap`, `cfCodingLimitSet`)**: continuous
   injective embedding $\pi \colon B_0^{\mathbb{N}} \to \mathbb{I}$ satisfying
   $T \circ \pi = \pi \circ \sigma$ and identifying $\pi(B_0^{\mathbb{N}})$ with the compact
   invariant set $K_{B_0} = \{x \in \mathbb{I} : a_n(x) \in B_0 \;\forall n \ge 1\}$.
2. **Continued-fraction Bernoulli measures (`cfBernoulliMeasure`)**: pushforward
   $\mu = \pi_*(p^{\mathbb{N}})$, product formula on cylinders, $T$-invariance, ergodicity, and
   exact Kolmogorov–Sinai entropy $h(\mu) = -\sum_{k \in B_0} p(\{k\}) \log p(\{k\})$.
3. **Typical cylinders (`exists_typical_cylinders_of_ergodic`)**: Shannon–McMillan–Breiman,
   Birkhoff's ergodic theorem, and bounded distortion yield a finite family $A \subseteq B_0^\ell$
   of length-$\ell$ cylinders whose cardinality rate and iterated derivative rate approximate
   $h(\mu)$ and $\chi(\mu)$ within any $\delta > 0$.

## Main declarations

- `seqOfCode`, `extendFinWord`, `cfCodingMap`, `cfCodingMap_def`,
  `cfCodingMap_mem_irrationalUnitInterval`, `cfDigit_cfCodingMap`,
  `cfCodingMap_mem_openCylinder`, `cfCodingMap_mem_cylinder`, `gaussMap_cfCodingMap`,
  `semiconj_cfCodingMap`, `cfCodingMap_injective`, `continuous_cfCodingMap`, `cfCodingLimitSet`,
  `cfCodingLimitSet_def`, `isCompact_cfCodingLimitSet`, `cfCodingLimitSet_eq`.
- `cfBernoulliMeasure`, `cfBernoulliMeasure_def`, `isProbabilityMeasure_cfBernoulliMeasure`,
  `cfBernoulliMeasure_cfCodingLimitSet_eq_one`, `cfBernoulliMeasure_irrationalUnitInterval_eq_one`,
  `cfBernoulliMeasure_union_cylinders_eq_one`, `cfBernoulliMeasure_cylinder_of_mem`,
  `cfBernoulliMeasure_cylinder_of_not_forall`, `cfBernoulliMeasure_cylinder_one`,
  `measurePreserving_gaussMap_cfBernoulliMeasure`, `ergodic_gaussMap_cfBernoulliMeasure`,
  `kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure`,
  `toReal_kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure`.
- `exists_typical_cylinders_of_ergodic`.

## References

* Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing partial
  quotients*, arXiv:2111.02694 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology GenContFract
open scoped ENNReal MeasureTheory NNReal Topology symmDiff

namespace PaperLib.GenContFract

/-! ### Helper Sequence Embeddings and Measurability -/

section Helpers

/-- Embeds a `0`-indexed symbolic code `ω : ℕ → B₀` as a `1`-indexed continued-fraction digit
sequence (`0 ↦ 1`, `k + 1 ↦ (ω k).1`). -/
@[simp]
def seqOfCode {B₀ : Finset ℕ} (ω : ℕ → B₀) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (ω k).val

/-- Extends a finite length-`n` word `w : Fin n → ℕ` to a `1`-indexed sequence (`k ↦ w (k - 1)`
for `1 ≤ k ≤ n`, and `1` elsewhere). -/
def extendFinWord {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then w ⟨k - 1, by omega⟩ else 1

private lemma one_le_seqOfCode {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) (ω : ℕ → B₀) (i : ℕ) :
    1 ≤ seqOfCode ω i := by
  cases i with
  | zero => exact le_rfl
  | succ k => exact hB₀ (ω k).val (ω k).property

private lemma infEvalInt_congr_pos (a₀ : ℤ) {a b : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (h : ∀ i, 1 ≤ i → a i = b i) : infEvalInt a₀ a = infEvalInt a₀ b := by
  refine tendsto_nhds_unique (tendsto_finEvalInt a₀ ha) ?_
  have hfn : finEvalInt a₀ a = finEvalInt a₀ b := by
    ext n
    simp only [finEvalInt_def]
    congr 1
    exact List.map_congr_left fun i _ ↦ h (i + 1) (by omega)
  rw [hfn]
  exact tendsto_finEvalInt a₀ hb

private lemma one_le_extendFinWord {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (k : ℕ) :
    1 ≤ extendFinWord w k := by
  unfold extendFinWord; split_ifs
  · exact hw _
  · exact le_rfl

/-- Evaluating `extendFinWord w` at a valid `1`-indexed position `i.1 + 1` recovers `w i`. -/
@[simp]
theorem extendFinWord_apply {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    extendFinWord w (i.val + 1) = w i := by
  unfold extendFinWord; split_ifs with h
  · congr 1
  · exfalso; exact h ⟨Nat.succ_pos i.val, i.isLt⟩

private lemma cfDigit_iterate_gaussMap (x : ℝ) (j m : ℕ) :
    cfDigit (gaussMap^[j] x) (m + 1) = cfDigit x (j + m + 1) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (gaussMap x), cfDigit_gaussMap]; congr 1; omega

private lemma measurable_gaussMap_real : Measurable (gaussMap : ℝ → ℝ) := by
  rw [funext gaussMap_eq_fract_inv]; exact Measurable.fract measurable_id.inv

private lemma measurable_gaussDigit_real : Measurable (gaussDigit : ℝ → ℤ) := by
  rw [funext gaussDigit_eq_floor_inv]; exact Measurable.floor measurable_id.inv

private lemma measurable_cfDigit_pos : ∀ {n : ℕ}, 1 ≤ n → Measurable (fun x : ℝ ↦ cfDigit x n)
  | 0, hn => by omega
  | 1, _ => by
    have heq : (fun x : ℝ ↦ cfDigit x 1) = fun x : ℝ ↦ (gaussDigit x).toNat := by ext x; simp
    rw [heq]; exact (measurable_of_countable Int.toNat).comp measurable_gaussDigit_real
  | k + 2, _ => by
    have heq : (fun x : ℝ ↦ cfDigit x (k + 2)) = (fun x : ℝ ↦ cfDigit x (k + 1)) ∘ gaussMap := by
      ext x; exact (cfDigit_gaussMap x k).symm
    rw [heq]; exact (measurable_cfDigit_pos (by omega)).comp measurable_gaussMap_real

private noncomputable def gaussDigitFiber (B₀ : Finset ℕ) (x : ℝ) : Option B₀ := by
  classical
  exact if hx : x ∈ irrationalUnitInterval ∧ cfDigit x 1 ∈ B₀ then
    some ⟨cfDigit x 1, hx.2⟩
  else none

private lemma measurable_gaussDigitFiber (B₀ : Finset ℕ) :
    @Measurable ℝ (Option B₀) Real.measurableSpace ⊤ (gaussDigitFiber B₀) := by
  classical
  let _ : MeasurableSpace (Option B₀) := ⊤
  let s : Set ℝ := {x : ℝ | x ∈ irrationalUnitInterval ∧ cfDigit x 1 ∈ B₀}
  have hpred : MeasurableSet s :=
    measurableSet_irrationalUnitInterval.inter ((measurable_cfDigit_pos le_rfl) B₀.measurableSet)
  have hthen : Measurable (fun y : s ↦ (some ⟨cfDigit y.val 1, y.property.2⟩ : Option B₀)) :=
    (measurable_of_countable some).comp
      (((measurable_cfDigit_pos le_rfl).comp measurable_subtypeVal).subtype_mk)
  have heq : gaussDigitFiber B₀ =
      fun x ↦ if hx : x ∈ s then (some ⟨cfDigit x 1, hx.2⟩ : Option B₀) else none := by
    ext x; rfl
  rw [heq]
  exact Measurable.dite hthen measurable_const hpred

private noncomputable def gaussDigitPartition (B₀ : Finset ℕ) : Finpartition (Set.univ : Set ℝ) :=
  Finpartition.ofFibers (gaussDigitFiber B₀)

private lemma measurableSet_of_mem_gaussDigitPartition (B₀ : Finset ℕ) {A : Set ℝ}
    (hA : A ∈ (gaussDigitPartition B₀).parts) : MeasurableSet A := by
  let _ : MeasurableSpace (Option B₀) := ⊤
  exact Finpartition.measurableSet_of_mem_ofFibers (measurable_gaussDigitFiber B₀) hA

end Helpers

/-! ### Continued-Fraction Coding Map and Limit Set -/

section SymbolicCoding

/-- The continued-fraction coding map $\pi \colon B_0^{\mathbb{N}} \to \mathbb{I}$ sending
$\omega = (\omega_0, \omega_1, \dots)$ to $[0; \omega_0, \omega_1, \dots]$. -/
noncomputable def cfCodingMap (B₀ : Finset ℕ) (ω : ℕ → B₀) : ℝ :=
  infEvalInt 0 (seqOfCode ω)

/-- Definitional unfolding of `cfCodingMap`. -/
theorem cfCodingMap_def (B₀ : Finset ℕ) (ω : ℕ → B₀) :
    cfCodingMap B₀ ω = infEvalInt 0 (seqOfCode ω) := by rfl

/-- Every point in the image of `cfCodingMap B₀` lies in `irrationalUnitInterval`. -/
theorem cfCodingMap_mem_irrationalUnitInterval {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (ω : ℕ → B₀) : cfCodingMap B₀ ω ∈ irrationalUnitInterval := by
  exact infEvalInt_zero_mem_irrationalUnitInterval (fun i _ ↦ one_le_seqOfCode hB₀ ω i)

/-- For `1 ≤ n`, the `n`-th partial quotient of `cfCodingMap B₀ ω` is `(ω (n - 1)).1`. -/
theorem cfDigit_cfCodingMap {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (ω : ℕ → B₀) {n : ℕ} (hn : 1 ≤ n) :
    cfDigit (cfCodingMap B₀ ω) n = (ω (n - 1)).val := by
  rw [cfCodingMap_def, cfDigit_infEvalInt_zero (fun i _ ↦ one_le_seqOfCode hB₀ ω i) hn]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- `cfCodingMap B₀ ω` lies in the open `n`-cylinder determined by `(ω 0, …, ω (n - 1))`. -/
theorem cfCodingMap_mem_openCylinder {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (ω : ℕ → B₀) (n : ℕ) : cfCodingMap B₀ ω ∈ openCylinder (seqOfCode ω) n := by
  exact infEvalInt_zero_mem_openCylinder (fun i _ ↦ one_le_seqOfCode hB₀ ω i) n

/-- `cfCodingMap B₀ ω` lies in the half-open `n`-cylinder determined by `(ω 0, …, ω (n - 1))`. -/
theorem cfCodingMap_mem_cylinder {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (ω : ℕ → B₀) (n : ℕ) : cfCodingMap B₀ ω ∈ cylinder (seqOfCode ω) n :=
  openCylinder_subset_cylinder _ n (cfCodingMap_mem_openCylinder hB₀ ω n)

/-- Topological semiconjugacy `gaussMap (cfCodingMap B₀ ω) = cfCodingMap B₀ (shift B₀ ω)`. -/
theorem gaussMap_cfCodingMap {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) (ω : ℕ → B₀) :
    gaussMap (cfCodingMap B₀ ω) = cfCodingMap B₀ (TauCeti.Probability.shift B₀ ω) := by
  rw [cfCodingMap_def, gaussMap_infEvalInt_zero (fun i _ ↦ one_le_seqOfCode hB₀ ω i),
    cfCodingMap_def]
  exact infEvalInt_congr_pos 0
    (fun i _ ↦ one_le_seqOfCode hB₀ ω (i + 1))
    (fun i _ ↦ one_le_seqOfCode hB₀ (TauCeti.Probability.shift B₀ ω) i)
    (fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rfl)

/-- Semiconjugacy form `Function.Semiconj (cfCodingMap B₀) (shift B₀) gaussMap`. -/
theorem semiconj_cfCodingMap {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) :
    Function.Semiconj (cfCodingMap B₀) (TauCeti.Probability.shift B₀) gaussMap :=
  fun ω ↦ (gaussMap_cfCodingMap hB₀ ω).symm

/-- Injectivity of `cfCodingMap B₀`. -/
theorem cfCodingMap_injective {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) :
    Function.Injective (cfCodingMap B₀) := by
  intro ω₁ ω₂ heq
  ext k
  have hd1 := cfDigit_cfCodingMap hB₀ ω₁ (n := k + 1) (by omega)
  have hd2 := cfDigit_cfCodingMap hB₀ ω₂ (n := k + 1) (by omega)
  rw [heq] at hd1
  simpa using hd1.symm.trans hd2

/-- Continuity of `cfCodingMap B₀` on the product space `ℕ → B₀`. -/
theorem continuous_cfCodingMap {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) :
    Continuous (cfCodingMap B₀) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{η : ℕ → B₀ | ∀ k < n + 1, η k = ω k}, ?_, ?_⟩
  · rw [mem_nhds_iff]
    refine ⟨{η : ℕ → B₀ | ∀ k < n + 1, η k = ω k}, Subset.rfl, ?_, fun _ _ ↦ rfl⟩
    have heq : {η : ℕ → B₀ | ∀ k < n + 1, η k = ω k} =
        ⋂ k ∈ Finset.range (n + 1), (fun η : ℕ → B₀ ↦ η k) ⁻¹' ({ω k} : Set B₀) := by
      ext η; simp [Finset.mem_range]
    rw [heq]
    exact isOpen_biInter_finset fun k _ ↦
      (continuous_apply (A := fun _ : ℕ ↦ B₀) k).isOpen_preimage
        ({ω k} : Set B₀) (isOpen_discrete _)
  · intro η hη
    have hcongr : ∀ j, 1 ≤ j → j ≤ n + 1 → seqOfCode η j = seqOfCode ω j := by
      intro j hj1 hj2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      exact congrArg Subtype.val (hη k (by omega))
    have hω_mem : cfCodingMap B₀ ω ∈ closedCylinder (seqOfCode ω) (n + 1) :=
      openCylinder_subset_closedCylinder _ _ (cfCodingMap_mem_openCylinder hB₀ ω (n + 1))
    have hη_mem : cfCodingMap B₀ η ∈ closedCylinder (seqOfCode ω) (n + 1) := by
      rw [← closedCylinder_congr hcongr]
      exact openCylinder_subset_closedCylinder _ _ (cfCodingMap_mem_openCylinder hB₀ η (n + 1))
    have hdist_le : dist (cfCodingMap B₀ η) (cfCodingMap B₀ ω) ≤
        Metric.diam (closedCylinder (seqOfCode ω) (n + 1)) :=
      Metric.dist_le_diam_of_mem (isCompact_closedCylinder _ _).isBounded hη_mem hω_mem
    have hdiam_le : Metric.diam (closedCylinder (seqOfCode ω) (n + 1)) ≤
        1 / ((n : ℝ) + 1) ^ 2 := by
      refine (diam_closedCylinder_le_one_div_sq
        (fun j _ _ ↦ one_le_seqOfCode hB₀ ω j)).trans ?_
      have hden : ((n : ℝ) + 1) ≤ (cfDenSeq (seqOfCode ω) (n + 1) : ℝ) := by
        exact_mod_cast le_cfDenSeq (a := seqOfCode ω) (n := n + 1)
          (fun j _ _ ↦ one_le_seqOfCode hB₀ ω j)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsq_le : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (hdist_le.trans (hdiam_le.trans hsq_le)) hn

/-- The symbolic limit set $K_{B_0} = \pi(B_0^{\mathbb{N}}) \subseteq \mathbb{I}$. -/
noncomputable def cfCodingLimitSet (B₀ : Finset ℕ) : Set ℝ :=
  Set.range (cfCodingMap B₀)

/-- Definitional unfolding of `cfCodingLimitSet`. -/
theorem cfCodingLimitSet_def (B₀ : Finset ℕ) :
    cfCodingLimitSet B₀ = Set.range (cfCodingMap B₀) := by rfl

/-- Compactness of `cfCodingLimitSet B₀`. -/
theorem isCompact_cfCodingLimitSet {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) :
    IsCompact (cfCodingLimitSet B₀) := by
  exact isCompact_range (continuous_cfCodingMap hB₀)

/-- Exact digit characterization
`cfCodingLimitSet B₀ = {x ∈ irrationalUnitInterval | ∀ n, 1 ≤ n → cfDigit x n ∈ B₀}`. -/
theorem cfCodingLimitSet_eq {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k) :
    cfCodingLimitSet B₀ = {x ∈ irrationalUnitInterval | ∀ n : ℕ, 1 ≤ n → cfDigit x n ∈ B₀} := by
  ext x
  simp only [cfCodingLimitSet_def, Set.mem_range, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, rfl⟩
    refine ⟨cfCodingMap_mem_irrationalUnitInterval hB₀ ω, fun n hn ↦ ?_⟩
    rw [cfDigit_cfCodingMap hB₀ ω hn]
    exact (ω (n - 1)).property
  · rintro ⟨hx, hxB⟩
    let ω : ℕ → B₀ := fun k ↦ ⟨cfDigit x (k + 1), hxB (k + 1) (by omega)⟩
    refine ⟨ω, ?_⟩
    have hx_eq : x = infEvalInt 0 (cfDigit x) :=
      eq_infEvalInt_of_one_le_cfDigit (irrationalUnitInterval_subset_Ico hx)
        (fun n hn ↦ one_le_cfDigit_of_mem_irrationalUnitInterval hx hn)
    rw [cfCodingMap_def, hx_eq]
    exact infEvalInt_congr_pos 0
      (fun i _ ↦ one_le_seqOfCode hB₀ ω i)
      (fun i hi ↦ one_le_cfDigit_of_mem_irrationalUnitInterval hx hi)
      (fun i hi ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; rfl)

end SymbolicCoding

/-! ### Continued-Fraction Bernoulli Measures -/

section BernoulliMeasures

/-- The continued-fraction Bernoulli measure $\mu = \pi_*(p^{\mathbb{N}})$ on $\mathbb{R}$
associated with a probability measure $p$ on a finite alphabet $B_0 \subseteq \mathbb{N}_+$. -/
noncomputable def cfBernoulliMeasure (B₀ : Finset ℕ) (p : Measure B₀) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ p).map (cfCodingMap B₀)

/-- Definitional unfolding of `cfBernoulliMeasure`. -/
theorem cfBernoulliMeasure_def (B₀ : Finset ℕ) (p : Measure B₀) :
    cfBernoulliMeasure B₀ p = (Measure.infinitePi fun _ : ℕ ↦ p).map (cfCodingMap B₀) := by rfl

/-- `cfBernoulliMeasure B₀ p` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cfBernoulliMeasure {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (cfBernoulliMeasure B₀ p) := by
  refine ⟨?_⟩
  rw [cfBernoulliMeasure_def,
    Measure.map_apply (continuous_cfCodingMap hB₀).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- `cfBernoulliMeasure B₀ p` assigns full mass `1` to `cfCodingLimitSet B₀`. -/
theorem cfBernoulliMeasure_cfCodingLimitSet_eq_one {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] :
    cfBernoulliMeasure B₀ p (cfCodingLimitSet B₀) = 1 := by
  rw [cfBernoulliMeasure_def,
    Measure.map_apply (continuous_cfCodingMap hB₀).measurable
      (isCompact_cfCodingLimitSet hB₀).measurableSet,
    cfCodingLimitSet_def, Set.preimage_range, measure_univ]

/-- `cfBernoulliMeasure B₀ p` assigns full mass `1` to `irrationalUnitInterval`. -/
theorem cfBernoulliMeasure_irrationalUnitInterval_eq_one {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] :
    cfBernoulliMeasure B₀ p irrationalUnitInterval = 1 := by
  have := isProbabilityMeasure_cfBernoulliMeasure hB₀ p
  have hsub : cfCodingLimitSet B₀ ⊆ irrationalUnitInterval := by
    rw [cfCodingLimitSet_eq hB₀]; exact fun _ hx ↦ hx.1
  exact le_antisymm prob_le_one
    ((cfBernoulliMeasure_cfCodingLimitSet_eq_one hB₀ p) ▸ measure_mono hsub)

/-- `cfBernoulliMeasure B₀ p` is supported on
`⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval`. -/
theorem cfBernoulliMeasure_union_cylinders_eq_one {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] :
    cfBernoulliMeasure B₀ p (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1 := by
  have := isProbabilityMeasure_cfBernoulliMeasure hB₀ p
  have hsub : cfCodingLimitSet B₀ ⊆
      ⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval := by
    rw [cfCodingLimitSet_eq hB₀]
    intro x ⟨hx, hxB⟩
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp hx
    refine Set.mem_iUnion₂.mpr ⟨cfDigit x 1, hxB 1 le_rfl, ?_, hx⟩
    rw [mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
      (fun _ _ _ ↦ hB₀ _ (hxB 1 le_rfl))]
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this; rfl
  exact le_antisymm prob_le_one
    ((cfBernoulliMeasure_cfCodingLimitSet_eq_one hB₀ p) ▸ measure_mono hsub)

/-- Product formula for the measure of an `n`-cylinder `cylinder w n` under
`cfBernoulliMeasure B₀ p` when `w j ∈ B₀` for `1 ≤ j ≤ n`. -/
theorem cfBernoulliMeasure_cylinder_of_mem {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] {n : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j, 1 ≤ j → j ≤ n → w j ∈ B₀) :
    cfBernoulliMeasure B₀ p (cylinder w n) =
      ∏ j : Fin n, p {⟨w (j.val + 1), hw (j.val + 1) (by omega) j.isLt⟩} := by
  rw [cfBernoulliMeasure_def,
    Measure.map_apply (continuous_cfCodingMap hB₀).measurable (measurableSet_cylinder w n)]
  have hw1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ w j := fun j h1 h2 ↦ hB₀ (w j) (hw j h1 h2)
  have hpre : cfCodingMap B₀ ⁻¹' cylinder w n =
      (Finset.range n : Set ℕ).pi fun j ↦
        if h : j < n then ({⟨w (j + 1), hw (j + 1) (by omega) h⟩} : Set B₀)
        else Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp
      (cfCodingMap_mem_irrationalUnitInterval hB₀ ω)
    rw [mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr hw1]
    constructor
    · intro h j hj
      rw [dite_eq_left hj, Set.mem_singleton_iff]
      apply Subtype.ext
      have hdj := h (j + 1) (by omega) (by omega)
      rwa [cfDigit_cfCodingMap hB₀ ω (by omega)] at hdj
    · intro h k hk1 hkn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hlt : r < n := by omega
      have hr := h r hlt
      rw [dite_eq_left hlt, Set.mem_singleton_iff] at hr
      rw [cfDigit_cfCodingMap hB₀ ω (by omega)]
      simpa using congrArg Subtype.val hr
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ p) (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left j.isLt]

/-- If `w : ℕ → ℕ` has `1 ≤ w j` for `1 ≤ j ≤ n` but some digit lies outside `B₀`, then
`cfBernoulliMeasure B₀ p (cylinder w n) = 0`. -/
theorem cfBernoulliMeasure_cylinder_of_not_forall {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) {n : ℕ} {w : ℕ → ℕ}
    (hw1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ w j)
    (hw : ¬ ∀ j, 1 ≤ j → j ≤ n → w j ∈ B₀) :
    cfBernoulliMeasure B₀ p (cylinder w n) = 0 := by
  rw [cfBernoulliMeasure_def,
    Measure.map_apply (continuous_cfCodingMap hB₀).measurable (measurableSet_cylinder w n)]
  have hpre : cfCodingMap B₀ ⁻¹' cylinder w n = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hmem
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp
      (cfCodingMap_mem_irrationalUnitInterval hB₀ ω)
    have hdig := (mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr hw1).mp hmem
    refine hw fun j hj1 hjn ↦ ?_
    have hdj := hdig j hj1 hjn
    rw [cfDigit_cfCodingMap hB₀ ω hj1] at hdj
    exact hdj ▸ (ω (j - 1)).property
  rw [hpre, measure_empty]

/-- Measure of a `1`-cylinder `cylinder (fun _ ↦ k) 1` for `k ∈ B₀`. -/
theorem cfBernoulliMeasure_cylinder_one {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] (k : B₀) :
    cfBernoulliMeasure B₀ p (cylinder (fun _ ↦ k.val) 1) = p {k} := by
  have h := cfBernoulliMeasure_cylinder_of_mem hB₀ p (n := 1) (w := fun _ ↦ k.val)
    (fun _ _ _ ↦ k.property)
  simpa using h

/-- `cfBernoulliMeasure B₀ p` is `gaussMap`-invariant. -/
theorem measurePreserving_gaussMap_cfBernoulliMeasure {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] :
    MeasurePreserving gaussMap (cfBernoulliMeasure B₀ p) (cfBernoulliMeasure B₀ p) := by
  have hπ : Measurable (cfCodingMap B₀) := (continuous_cfCodingMap hB₀).measurable
  have hshift := measurePreserving_shift_infinitePi p
  refine ⟨measurable_gaussMap_real, ?_⟩
  rw [cfBernoulliMeasure_def, Measure.map_map measurable_gaussMap_real hπ,
    ← (semiconj_cfCodingMap hB₀).comp_eq, ← Measure.map_map hπ hshift.measurable, hshift.map_eq]

/-- `cfBernoulliMeasure B₀ p` is ergodic under `gaussMap`. -/
theorem ergodic_gaussMap_cfBernoulliMeasure {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    (p : Measure B₀) [IsProbabilityMeasure p] :
    Ergodic gaussMap (cfBernoulliMeasure B₀ p) := by
  have := isProbabilityMeasure_cfBernoulliMeasure hB₀ p
  have hmp := measurePreserving_gaussMap_cfBernoulliMeasure hB₀ p
  have herg_shift := Measure.ergodic_shift_infinitePi_const p
  have hπ : Measurable (cfCodingMap B₀) := (continuous_cfCodingMap hB₀).measurable
  refine Ergodic.of_preimage_eq hmp fun s hs hs_inv ↦ ?_
  have hpre_inv : TauCeti.Probability.shift B₀ ⁻¹' (cfCodingMap B₀ ⁻¹' s) =ᵐ[
      Measure.infinitePi fun _ : ℕ ↦ p] cfCodingMap B₀ ⁻¹' s :=
    Filter.Eventually.of_forall fun ω ↦ by
      have h1 : TauCeti.Probability.shift B₀ ⁻¹' (cfCodingMap B₀ ⁻¹' s) =
          cfCodingMap B₀ ⁻¹' s := by
        rw [← Set.preimage_comp, (semiconj_cfCodingMap hB₀).comp_eq, Set.preimage_comp, hs_inv]
      exact Set.ext_iff.mp h1 ω
  rcases herg_shift.ae_empty_or_univ (hπ hs).nullMeasurableSet hpre_inv with h0 | h1
  · have hμ0 : cfBernoulliMeasure B₀ p s = 0 := by
      rw [cfBernoulliMeasure_def, Measure.map_apply hπ hs]
      exact measure_mono_null (fun _ hx ↦ by simpa using hx) (ae_iff.mp h0)
    exact eventuallyEmptyOrUniv_iff.2 (Or.inr (ae_iff.mpr (by simpa using hμ0)))
  · have hμ1 : cfBernoulliMeasure B₀ p s = 1 := by
      rw [cfBernoulliMeasure_def, Measure.map_apply hπ hs]
      exact (prob_compl_eq_zero_iff (hπ hs)).mp
        (measure_mono_null (fun _ hx ↦ by simpa using hx) (ae_iff.mp h1))
    exact eventuallyEmptyOrUniv_iff.2 (Or.inl ((mem_ae_iff_prob_eq_one hs).2 hμ1))

/-- Exact Kolmogorov–Sinai entropy of `gaussMap` with respect to `cfBernoulliMeasure B₀ p`:
`kolmogorovSinaiEntropy gaussMap (cfBernoulliMeasure B₀ p) =
ENNReal.ofReal (∑ k : B₀, Real.negMulLog (p.real {k}))`. -/
theorem kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure {B₀ : Finset ℕ}
    (hB₀ : ∀ k ∈ B₀, 1 ≤ k) (p : Measure B₀) [IsProbabilityMeasure p] [Nonempty B₀] :
    kolmogorovSinaiEntropy gaussMap (cfBernoulliMeasure B₀ p) =
      ENNReal.ofReal (∑ k : B₀, Real.negMulLog (p.real {k})) := by
  have := isProbabilityMeasure_cfBernoulliMeasure hB₀ p
  let μ₀ : Measure (ℕ → B₀) := Measure.infinitePi fun _ : ℕ ↦ p
  let μ : Measure ℝ := cfBernoulliMeasure B₀ p
  have hπ : Measurable (cfCodingMap B₀) := (continuous_cfCodingMap hB₀).measurable
  have hmp_π : MeasurePreserving (cfCodingMap B₀) μ₀ μ := ⟨hπ, rfl⟩
  have hmp_shift : MeasurePreserving (TauCeti.Probability.shift B₀) μ₀ μ₀ :=
    measurePreserving_shift_infinitePi p
  have hmp_gauss : MeasurePreserving gaussMap μ μ :=
    measurePreserving_gaussMap_cfBernoulliMeasure hB₀ p
  have hup : kolmogorovSinaiEntropy gaussMap μ ≤
      ENNReal.ofReal (∑ k : B₀, Real.negMulLog (p.real {k})) := by
    rw [← kolmogorovSinaiEntropy_shift_infinitePi p]
    exact hmp_gauss.kolmogorovSinaiEntropy_le_of_semiconj hmp_π (semiconj_cfCodingMap hB₀)
  let P : Finpartition (Set.univ : Set ℝ) := gaussDigitPartition B₀
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ hA ↦ measurableSet_of_mem_gaussDigitPartition B₀ hA
  let Q₀ : Finpartition (Set.univ : Set (ℕ → B₀)) :=
    Finpartition.ofFibers fun ω : ℕ → B₀ ↦ (some (ω 0) : Option B₀)
  have hpre_eq : P.preimage (cfCodingMap B₀) = Q₀ := by
    have hcomp : ∀ ω : ℕ → B₀, gaussDigitFiber B₀ (cfCodingMap B₀ ω) = some (ω 0) := by
      intro ω
      have hx := cfCodingMap_mem_irrationalUnitInterval hB₀ ω
      have hd := cfDigit_cfCodingMap hB₀ ω (n := 1) le_rfl
      have hd0 : cfDigit (cfCodingMap B₀ ω) 1 = (ω 0).val := by simpa using hd
      simp only [gaussDigitFiber]
      rw [dite_eq_left ⟨hx, hd0 ▸ (ω 0).property⟩, Option.some.injEq]
      exact Subtype.ext hd0
    ext B
    simp only [Finpartition.mem_parts_preimage_iff, P, Q₀, gaussDigitPartition,
      Finpartition.mem_ofFibers_parts]
    refine ⟨?_, ?_⟩
    · rintro ⟨hBne, -, ⟨x, rfl⟩, rfl⟩
      obtain ⟨ω, hω⟩ := Set.ne_empty_iff_nonempty.mp hBne
      refine ⟨ω, ?_⟩
      ext η
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
      rw [hcomp η]
      rw [hcomp ω] at hω
      exact hω ▸ Iff.rfl
    · rintro ⟨ω, rfl⟩
      refine ⟨Set.ne_empty_iff_nonempty.mpr ⟨ω, rfl⟩,
        gaussDigitFiber B₀ ⁻¹' {gaussDigitFiber B₀ (cfCodingMap B₀ ω)},
        ⟨cfCodingMap B₀ ω, rfl⟩, ?_⟩
      ext η
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hcomp η, hcomp ω]
  have hQ₀_eq : Q₀ = Finpartition.ofFibers fun ω : ℕ → B₀ ↦ ω 0 := by
    ext B
    simp only [Q₀, Finpartition.mem_ofFibers_parts]
    refine exists_congr fun ω ↦ ?_
    rw [show ((fun η : ℕ → B₀ ↦ (some (η 0) : Option B₀)) ⁻¹' {some (ω 0)}) =
      ((fun η : ℕ → B₀ ↦ η 0) ⁻¹' {ω 0}) by ext η; simp]
  have hlow : ENNReal.ofReal (∑ k : B₀, Real.negMulLog (p.real {k})) ≤
      kolmogorovSinaiEntropy gaussMap μ := by
    have hsemi := hmp_gauss.dynamicalPartitionEntropy_semiconj
      hmp_π (semiconj_cfCodingMap hB₀) hP_meas
    rw [hpre_eq, hQ₀_eq] at hsemi
    have hKS_shift : kolmogorovSinaiEntropy (TauCeti.Probability.shift B₀) μ₀ =
        ENNReal.ofReal (dynamicalPartitionEntropy (TauCeti.Probability.shift B₀) μ₀
          (Finpartition.ofFibers fun ω : ℕ → B₀ ↦ ω 0)) := by
      refine hmp_shift.kolmogorovSinaiEntropy_eq_of_generateFrom_eq ?_
      let R : Finpartition (Set.univ : Set (ℕ → B₀)) := Finpartition.ofFibers fun ω : ℕ → B₀ ↦ ω 0
      have hRj (j : ℕ) : R.preimage ((TauCeti.Probability.shift B₀)^[j]) =
          Finpartition.ofFibers fun ω : ℕ → B₀ ↦ ω j := by
        ext B
        simp only [Finpartition.mem_parts_preimage_iff, R, Finpartition.mem_ofFibers_parts]
        refine ⟨?_, ?_⟩
        · rintro ⟨hBne, -, ⟨ω₀, rfl⟩, rfl⟩
          obtain ⟨ω, hω⟩ := Set.ne_empty_iff_nonempty.mp hBne
          refine ⟨ω, ?_⟩
          ext η
          simp only [Set.mem_preimage, Set.mem_singleton_iff,
            TauCeti.Probability.shift_iterate_apply, zero_add] at hω ⊢
          exact hω ▸ Iff.rfl
        · rintro ⟨ω, rfl⟩
          refine ⟨Set.ne_empty_iff_nonempty.mpr ⟨ω, rfl⟩,
            (fun η : ℕ → B₀ ↦ η 0) ⁻¹' {ω j}, ⟨fun _ ↦ ω j, rfl⟩, ?_⟩
          ext η
          simp [TauCeti.Probability.shift_iterate_apply]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
      · refine iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_
        rw [← hS, show (fun ω : ℕ → B₀ ↦ ω j) ⁻¹' S =
          ⋃ a ∈ S, (fun ω : ℕ → B₀ ↦ ω j) ⁻¹' {a} by ext; simp]
        refine (Set.toFinite S).measurableSet_biUnion fun a _ ↦
          MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        rw [hRj j, Finset.mem_coe, Finpartition.mem_ofFibers_parts]
        exact ⟨fun _ ↦ a, rfl⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
        exact Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply j) (hRj j ▸ hj)
    have hdyn_eq : dynamicalPartitionEntropy gaussMap μ P =
        ∑ k : B₀, Real.negMulLog (p.real {k}) := by
      have heq1 : ENNReal.ofReal (dynamicalPartitionEntropy gaussMap μ P) =
          ENNReal.ofReal (∑ k : B₀, Real.negMulLog (p.real {k})) := by
        rw [hsemi, ← hKS_shift, kolmogorovSinaiEntropy_shift_infinitePi p]
      exact (ENNReal.ofReal_eq_ofReal_iff (dynamicalPartitionEntropy_nonneg gaussMap P)
        (Finset.sum_nonneg fun k _ ↦ Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))).mp heq1
    rw [← hdyn_eq, kolmogorovSinaiEntropy_def]
    exact le_iSup₂ (f := fun Q (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy gaussMap μ Q)) P hP_meas
  exact le_antisymm hup hlow

/-- Real-valued Shannon entropy formula for `cfBernoulliMeasure B₀ p`. -/
theorem toReal_kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure {B₀ : Finset ℕ}
    (hB₀ : ∀ k ∈ B₀, 1 ≤ k) (p : Measure B₀) [IsProbabilityMeasure p] [Nonempty B₀] :
    (kolmogorovSinaiEntropy gaussMap (cfBernoulliMeasure B₀ p)).toReal =
      ∑ k : B₀, Real.negMulLog (p.real {k}) := by
  rw [kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure hB₀ p,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))]

end BernoulliMeasures

/-! ### Typical Cylinders for Finitely Supported Ergodic Gauss Measures -/

section TypicalCylinders

private noncomputable def fiberAtomOfWord {B₀ : Finset ℕ} (n : ℕ) (w : Fin n → B₀) : Set ℝ :=
  ⋂ j : Fin n, (gaussMap^[j.val]) ⁻¹' (gaussDigitFiber B₀ ⁻¹' {some (w j)})

private lemma mem_fiberAtomOfWord_iff {B₀ : Finset ℕ} {n : ℕ} {w : Fin n → B₀} {x : ℝ} :
    x ∈ fiberAtomOfWord n w ↔
      ∀ j : Fin n, gaussDigitFiber B₀ (gaussMap^[j.val] x) = some (w j) := by
  simp [fiberAtomOfWord]

private lemma fiberAtomOfWord_mem_dynamicalRefinement {B₀ : Finset ℕ} :
    ∀ {n : ℕ} {w : Fin n → B₀}, (fiberAtomOfWord n w).Nonempty →
      fiberAtomOfWord n w ∈ ((gaussDigitPartition B₀).dynamicalRefinement gaussMap n).parts
  | 0, w, ⟨x₀, _⟩ => by
    have hatom : fiberAtomOfWord 0 w = Set.univ := by ext x; simp [fiberAtomOfWord]
    rw [hatom, Finpartition.dynamicalRefinement_zero,
      Finpartition.parts_top (Set.ne_empty_iff_nonempty.mpr ⟨x₀, Set.mem_univ x₀⟩)]
    exact Finset.mem_singleton_self _
  | n + 1, w, ⟨x₀, hx₀⟩ => by
    let wTail : Fin n → B₀ := fun j ↦ w j.succ
    have hsplit : fiberAtomOfWord (n + 1) w =
        (gaussDigitFiber B₀ ⁻¹' {some (w 0)}) ∩ gaussMap ⁻¹' (fiberAtomOfWord n wTail) := by
      ext x
      simp only [mem_fiberAtomOfWord_iff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, wTail]
      refine ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ ?_⟩, fun ⟨h0, htail⟩ j ↦ ?_⟩
      · simpa [Function.iterate_succ_apply] using h j.succ
      · refine Fin.cases (by simpa using h0) (fun j ↦ ?_) j
        simpa [Function.iterate_succ_apply] using htail j
    have hx₀_split : x₀ ∈ (gaussDigitFiber B₀ ⁻¹' {some (w 0)}) ∩
        gaussMap ⁻¹' (fiberAtomOfWord n wTail) := hsplit ▸ hx₀
    have ih := fiberAtomOfWord_mem_dynamicalRefinement (w := wTail) ⟨gaussMap x₀, hx₀_split.2⟩
    have hhead_part : gaussDigitFiber B₀ ⁻¹' {some (w 0)} ∈ (gaussDigitPartition B₀).parts := by
      refine Finpartition.mem_ofFibers_parts.mpr ⟨x₀, ?_⟩
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have hx₀0 : gaussDigitFiber B₀ x₀ = some (w 0) := by simpa using hx₀_split.1
      rw [hx₀0]
    have htail_part : gaussMap ⁻¹' (fiberAtomOfWord n wTail) ∈
        (((gaussDigitPartition B₀).dynamicalRefinement gaussMap n).preimage gaussMap).parts :=
      Finpartition.mem_parts_preimage_iff.mpr
        ⟨Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀_split.2⟩, fiberAtomOfWord n wTail, ih, rfl⟩
    rw [hsplit, Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf,
      Finset.mem_erase, Finset.mem_image]
    exact ⟨Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀_split⟩,
      (gaussDigitFiber B₀ ⁻¹' {some (w 0)}, gaussMap ⁻¹' (fiberAtomOfWord n wTail)),
      Finset.mem_product.mpr ⟨hhead_part, htail_part⟩, rfl⟩

/-- **Typical cylinders for finitely supported ergodic Gauss measures**: if $B_0 \subseteq
\mathbb{N}_+$ is finite and $\mu$ is an ergodic `gaussMap`-invariant probability measure supported
on $\bigcup_{k \in B_0} (I(k) \cap \mathbb{I})$, then for every $\delta > 0$ there exist an
integer $\ell \ge 1$ and a nonempty finite family $A \subseteq B_0^\ell$ such that
$\bigl|\frac{1}{\ell} \log \#A - h(\mu)\bigr| \le \delta$ and
$\bigl|\frac{1}{\ell} \log |(T^\ell)'(x)| - \chi(\mu)\bigr| \le \delta$ for all $\omega \in A$
and $x \in I^\circ(\omega)$. -/
theorem exists_typical_cylinders_of_ergodic {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hErg : Ergodic gaussMap μ)
    (hsupp : μ (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ : ℕ, ∃ A : Finset (Fin ℓ → ℕ),
      1 ≤ ℓ ∧ A.Nonempty ∧
      (∀ ω ∈ A, ∀ i : Fin ℓ, ω i ∈ B₀) ∧
      |(1 / (ℓ : ℝ)) * Real.log (A.card : ℝ) - (kolmogorovSinaiEntropy gaussMap μ).toReal| ≤ δ ∧
      ∀ ω ∈ A, ∀ x ∈ openCylinder (extendFinWord ω) ℓ,
        |(1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) x| -
          (gaussLyapunovExponent μ).toReal| ≤ δ := by
  let U : Set ℝ := ⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion B₀ fun k _ ↦
      (measurableSet_cylinder _ 1).inter measurableSet_irrationalUnitInterval
  have hsub_irr : U ⊆ irrationalUnitInterval :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  let K : Set ℝ := ⋂ j : ℕ, (gaussMap^[j]) ⁻¹' U
  have hK_meas : MeasurableSet K :=
    MeasurableSet.iInter fun j ↦ (measurable_gaussMap_real.iterate j) hU_meas
  have hK_one : μ K = 1 := by
    have hcompl_null : μ Kᶜ = 0 := by
      rw [Set.compl_iInter]
      refine measure_iUnion_null fun j ↦ ?_
      have hj_one : μ ((gaussMap^[j]) ⁻¹' U) = 1 := by
        rw [(hErg.toMeasurePreserving.iterate j).measure_preimage hU_meas.nullMeasurableSet]
        exact hsupp
      exact (prob_compl_eq_zero_iff ((measurable_gaussMap_real.iterate j) hU_meas)).mpr hj_one
    exact (prob_compl_eq_zero_iff hK_meas).mp hcompl_null
  have hK_compl : μ Kᶜ = 0 := (prob_compl_eq_zero_iff hK_meas).mpr hK_one
  have hK_irr : ∀ x ∈ K, x ∈ irrationalUnitInterval := fun x hx ↦
    hsub_irr (Set.mem_iInter.mp hx 0)
  have hK_dig : ∀ x ∈ K, ∀ m : ℕ, 1 ≤ m → cfDigit x m ∈ B₀ := by
    intro x hx m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨k, hkB, hcyl, hirr⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx j)
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp hirr
    have hd1 : cfDigit (gaussMap^[j] x) 1 = k :=
      (mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
        (fun _ _ _ ↦ hB₀ k hkB)).mp hcyl 1 le_rfl le_rfl
    have hshift_dig : cfDigit (gaussMap^[j] x) 1 = cfDigit x (j + 1) :=
      cfDigit_iterate_gaussMap x j 0
    rwa [← hshift_dig, hd1]
  have hK_pos : ∀ x ∈ K, ∀ m : ℕ, 1 ≤ m → 1 ≤ cfDigit x m := fun x hx m hm ↦
    hB₀ _ (hK_dig x hx m hm)
  have hatom_inter_K : ∀ (n : ℕ) (w : Fin n → B₀),
      fiberAtomOfWord n w ∩ K = cylinder (extendFinWord fun i ↦ (w i).val) n ∩ K := by
    intro n w
    ext x
    simp only [Set.mem_inter_iff, mem_fiberAtomOfWord_iff]
    refine ⟨fun ⟨hatom, hxK⟩ ↦ ⟨?_, hxK⟩, fun ⟨hcyl, hxK⟩ ↦ ⟨?_, hxK⟩⟩
    · obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
      rw [mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
        (fun _ _ _ ↦ one_le_extendFinWord (fun i ↦ hB₀ (w i).val (w i).property) _)]
      intro m hm1 hmn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      have hj_eq := hatom ⟨j, by omega⟩
      have hjK : gaussMap^[j] x ∈ K := Set.mem_iInter.mpr fun r ↦ by
        have := Set.mem_iInter.mp hxK (r + j)
        simp only [Set.mem_preimage, Function.iterate_add_apply] at this
        exact this
      have hj_fiber : gaussDigitFiber B₀ (gaussMap^[j] x) =
          some ⟨cfDigit (gaussMap^[j] x) 1, hK_dig _ hjK 1 le_rfl⟩ := by
        simp only [gaussDigitFiber]
        rw [dite_eq_left ⟨hK_irr _ hjK, hK_dig _ hjK 1 le_rfl⟩]
      rw [hj_fiber, Option.some.injEq, Subtype.ext_iff] at hj_eq
      have hj_eq' : cfDigit (gaussMap^[j] x) 1 = (w ⟨j, by omega⟩).val := hj_eq
      have hdig_shift : cfDigit (gaussMap^[j] x) 1 = cfDigit x (j + 1) :=
        cfDigit_iterate_gaussMap x j 0
      rw [← hdig_shift, hj_eq', ← extendFinWord_apply (fun i ↦ (w i).val) ⟨j, by omega⟩]
    · intro j
      obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
      have hjK : gaussMap^[j.val] x ∈ K := Set.mem_iInter.mpr fun r ↦ by
        have := Set.mem_iInter.mp hxK (r + j.val)
        simp only [Set.mem_preimage, Function.iterate_add_apply] at this
        exact this
      have hdig := (mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
        (fun _ _ _ ↦ one_le_extendFinWord (fun i ↦ hB₀ (w i).val (w i).property) _)).mp hcyl
        (j.val + 1) (by omega) j.isLt
      rw [extendFinWord_apply (fun i ↦ (w i).val) j] at hdig
      have hdig_shift : cfDigit (gaussMap^[j.val] x) 1 = (w j).val := by
        have h0 : cfDigit (gaussMap^[j.val] x) 1 = cfDigit x (j.val + 1) :=
          cfDigit_iterate_gaussMap x j.val 0
        exact h0.trans hdig
      simp only [gaussDigitFiber]
      rw [dite_eq_left ⟨hK_irr _ hjK, hK_dig _ hjK 1 le_rfl⟩, Option.some.injEq]
      exact Subtype.ext hdig_shift
  have hmeas_atom_eq : ∀ (n : ℕ) (w : Fin n → B₀),
      μ.real (fiberAtomOfWord n w) = μ.real (cylinder (extendFinWord fun i ↦ (w i).val) n) := by
    intro n w
    have h1 : μ (fiberAtomOfWord n w) = μ (fiberAtomOfWord n w ∩ K) :=
      (measure_inter_add_sdiff (fiberAtomOfWord n w) hK_meas).symm.trans <| by
        rw [measure_mono_null (Set.sdiff_subset_compl _ _) hK_compl, add_zero]
    have h2 : μ (cylinder (extendFinWord fun i ↦ (w i).val) n) =
        μ (cylinder (extendFinWord fun i ↦ (w i).val) n ∩ K) :=
      (measure_inter_add_sdiff _ hK_meas).symm.trans <| by
        rw [measure_mono_null (Set.sdiff_subset_compl _ _) hK_compl, add_zero]
    simp only [Measure.real, h1, h2, hatom_inter_K]
  let P : Finpartition (Set.univ : Set ℝ) := gaussDigitPartition B₀
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ hA ↦ measurableSet_of_mem_gaussDigitPartition B₀ hA
  let mGen (m : ℕ) : MeasurableSpace ℝ :=
    MeasurableSpace.generateFrom ((P.dynamicalRefinement gaussMap m).parts : Set (Set ℝ))
  have hdyn_anti : Antitone (P.dynamicalRefinement gaussMap) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
      exact inf_le_left
  have hm_mono : Monotone mGen := fun _ _ hm ↦
    MeasurableSpace.generateFrom_le fun A hA ↦
      @Finpartition.measurableSet_of_mem_of_le ℝ
        (MeasurableSpace.generateFrom ((P.dynamicalRefinement gaussMap _).parts : Set (Set ℝ)))
        (Set.univ : Set ℝ) _ _
        (fun _ h ↦ MeasurableSpace.measurableSet_generateFrom h) (hdyn_anti hm) A hA
  have hdyn_meas (m : ℕ) : ∀ B ∈ (P.dynamicalRefinement gaussMap m).parts,
      @MeasurableSet ℝ Real.measurableSpace B :=
    fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP_meas measurable_gaussMap_real m
  have hatom_meas_mGen (n : ℕ) (w : Fin n → B₀) :
      MeasurableSet[mGen n] (fiberAtomOfWord n w) := by
    by_cases hne : (fiberAtomOfWord n w).Nonempty
    · exact MeasurableSpace.measurableSet_generateFrom
        (fiberAtomOfWord_mem_dynamicalRefinement hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact @MeasurableSet.empty ℝ (mGen n)
  have hborel_approx : ∀ ⦃B : Set ℝ⦄, @MeasurableSet ℝ Real.measurableSpace B →
      ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε → ∃ m ≥ 1, ∃ A : Set ℝ, MeasurableSet[mGen m] A ∧ μ (B ∆ A) < ε := by
    let mGenInf : MeasurableSpace ℝ := ⨆ m : ℕ, mGen m
    have hmGenInf_le : mGenInf ≤ Real.measurableSpace :=
      iSup_le fun m ↦ MeasurableSpace.generateFrom_le fun B hB ↦ hdyn_meas m B hB
    let C : Set (Set ℝ) := ⋃ m ∈ Set.Ici 1, {A : Set ℝ | MeasurableSet[mGen m] A}
    have hop {op : Set ℝ → Set ℝ → Set ℝ}
        (h : ∀ m s t, MeasurableSet[mGen m] s → MeasurableSet[mGen m] t →
          MeasurableSet[mGen m] (op s t)) ⦃s t : Set ℝ⦄ (hs : s ∈ C) (ht : t ∈ C) :
        op s t ∈ C := by
      obtain ⟨m₁, hm₁, hs₁⟩ := Set.mem_iUnion₂.mp hs
      obtain ⟨m₂, _, ht₂⟩ := Set.mem_iUnion₂.mp ht
      exact Set.mem_iUnion₂.mpr ⟨max m₁ m₂, Set.mem_Ici.mpr (hm₁.trans (le_max_left _ _)),
        h _ _ _ (hm_mono (le_max_left m₁ m₂) s hs₁) (hm_mono (le_max_right m₁ m₂) t ht₂)⟩
    have hC_ring : IsSetRing C :=
      { empty_mem :=
          Set.mem_iUnion₂.mpr ⟨1, Set.mem_Ici.mpr le_rfl, @MeasurableSet.empty ℝ (mGen 1)⟩
        union_mem := hop fun m _ _ ↦ @MeasurableSet.union ℝ (mGen m) _ _
        sdiff_mem := hop fun m _ _ ↦ @MeasurableSet.diff ℝ (mGen m) _ _ }
    let μ' : @Measure ℝ mGenInf := μ.trim hmGenInf_le
    have hμ'_fin : @IsFiniteMeasure ℝ mGenInf μ' :=
      ⟨by rw [trim_measurableSet_eq hmGenInf_le MeasurableSet.univ]; exact measure_lt_top μ _⟩
    have hC_cov : ∃ D : Set (Set ℝ), D.Countable ∧ D ⊆ C ∧ μ' (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
        (Set.mem_iUnion₂.mpr ⟨1, Set.mem_Ici.mpr le_rfl, @MeasurableSet.univ ℝ (mGen 1)⟩), by simp⟩
    have hIoo_in_mGenInf : ∀ a b : ℝ, ∃ B' : Set ℝ,
        MeasurableSet[mGenInf] B' ∧ μ ((Ioo a b) ∆ B') = 0 := by
      intro a b
      let piece (m : ℕ) : Set ℝ :=
        ⋃ (w : Fin (m + 1) → B₀) (_ : cylinder (extendFinWord fun i ↦ (w i).val) (m + 1) ⊆ Ioo a b),
          fiberAtomOfWord (m + 1) w
      have hpiece_meas (m : ℕ) : MeasurableSet[mGenInf] (piece m) := by
        refine @MeasurableSet.iUnion ℝ _ mGenInf _ _ fun w ↦
          @MeasurableSet.iUnion ℝ _ mGenInf _ _ fun _ ↦ ?_
        exact (le_iSup mGen (m + 1)) _ (hatom_meas_mGen (m + 1) w)
      refine ⟨⋃ m : ℕ, piece m, @MeasurableSet.iUnion ℝ _ mGenInf _ _ hpiece_meas, ?_⟩
      have hsymm_sub : ((Ioo a b) ∆ (⋃ m : ℕ, piece m)) ⊆ Kᶜ := by
        intro x hx
        by_contra hxK
        rw [Set.mem_compl_iff, not_not] at hxK
        obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
        have hiff : x ∈ Ioo a b ↔ x ∈ ⋃ m : ℕ, piece m := by
          refine ⟨fun hxab ↦ ?_, fun hxU ↦ ?_⟩
          · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hxab
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
            let w : Fin (m + 1) → B₀ := fun i ↦
              ⟨cfDigit x (i.val + 1), hK_dig x hxK (i.val + 1) (by omega)⟩
            have hcongr : ∀ j, 1 ≤ j → j ≤ m + 1 →
                extendFinWord (fun i ↦ (w i).val) j = cfDigit x j := by
              intro j hj1 hjn
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
              exact extendFinWord_apply (fun i ↦ (w i).val) ⟨k, by omega⟩
            have hw_pos : ∀ j, 1 ≤ j → j ≤ m + 1 →
                1 ≤ extendFinWord (fun i ↦ (w i).val) j :=
              fun j h1 h2 ↦ (hcongr j h1 h2) ▸ hK_pos x hxK j h1
            have hx_cyl : x ∈ cylinder (extendFinWord fun i ↦ (w i).val) (m + 1) := by
              rw [cylinder_congr hcongr,
                mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
                  (fun j h1 _ ↦ hK_pos x hxK j h1)]
              intro _ _ _; rfl
            have hcyl_sub : cylinder (extendFinWord fun i ↦ (w i).val) (m + 1) ⊆ Ioo a b := by
              intro y hy
              refine hr_ball ?_
              rw [Metric.mem_ball]
              have hdist : dist y x ≤
                  Metric.diam (cylinder (extendFinWord fun i ↦ (w i).val) (m + 1)) :=
                Metric.dist_le_diam_of_mem (isBounded_cylinder _ _) hy hx_cyl
              have hdiam : Metric.diam (cylinder (extendFinWord fun i ↦ (w i).val) (m + 1)) ≤
                  1 / ((m : ℝ) + 1) ^ 2 := by
                refine (diam_cylinder_le_one_div_sq hw_pos).trans ?_
                have hden :
                    ((m : ℝ) + 1) ≤ (cfDenSeq (extendFinWord fun i ↦ (w i).val) (m + 1) : ℝ) := by
                  exact_mod_cast le_cfDenSeq hw_pos
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
              have hsq : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
              exact lt_of_le_of_lt (hdist.trans (hdiam.trans hsq)) hm
            refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨w, hcyl_sub, ?_⟩⟩
            have hx_inter : x ∈ cylinder (extendFinWord fun i ↦ (w i).val) (m + 1) ∩ K :=
              ⟨hx_cyl, hxK⟩
            rw [← hatom_inter_K (m + 1) w] at hx_inter
            exact hx_inter.1
          · obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
            obtain ⟨w, hsub_ab, hx_atom⟩ := Set.mem_iUnion₂.mp hxm
            have hx_inter : x ∈ fiberAtomOfWord (m + 1) w ∩ K := ⟨hx_atom, hxK⟩
            rw [hatom_inter_K (m + 1) w] at hx_inter
            exact hsub_ab hx_inter.1
        rw [Set.mem_symmDiff] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hiff.mp h1)
        · exact h2 (hiff.mpr h1)
      exact measure_mono_null hsymm_sub hK_compl
    let ℳ : MeasurableSpace ℝ :=
      { MeasurableSet' := fun B ↦ @MeasurableSet ℝ Real.measurableSpace B ∧
          ∃ B' : Set ℝ, MeasurableSet[mGenInf] B' ∧ μ (B ∆ B') = 0
        measurableSet_empty :=
          ⟨@MeasurableSet.empty ℝ Real.measurableSpace, ∅, @MeasurableSet.empty ℝ mGenInf, by simp⟩
        measurableSet_compl := fun B ⟨hB, B', hB', hnull⟩ ↦
          ⟨@MeasurableSet.compl ℝ B Real.measurableSpace hB, B'ᶜ,
            @MeasurableSet.compl ℝ B' mGenInf hB', by rwa [compl_symmDiff_compl]⟩
        measurableSet_iUnion := fun f hf ↦ by
          choose g hg_meas hg_null using fun n ↦ (hf n).2
          refine ⟨@MeasurableSet.iUnion ℝ _ Real.measurableSpace _ _ fun n ↦ (hf n).1,
            ⋃ n, g n, @MeasurableSet.iUnion ℝ _ mGenInf _ _ hg_meas, ?_⟩
          refine measure_mono_null Set.iUnion_symmDiff_iUnion_subset ?_
          exact measure_iUnion_null hg_null }
    have hborel_le : Real.measurableSpace ≤ ℳ := by
      rw [show Real.measurableSpace = borel ℝ from rfl, Real.borel_eq_generateFrom_Ioo_rat]
      refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
      obtain ⟨a, b, _, rfl⟩ := hs
      exact ⟨measurableSet_Ioo, hIoo_in_mGenInf a b⟩
    intro B hB ε hε
    obtain ⟨B', hB'inf, hBB'⟩ := (hborel_le B hB).2
    have hmGenInf_C : mGenInf = MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
      · refine iSup_le fun m ↦ MeasurableSpace.generateFrom_le fun A hA ↦ ?_
        exact MeasurableSpace.measurableSet_generateFrom
          (Set.mem_iUnion₂.mpr ⟨m + 1, Set.mem_Ici.mpr (Nat.le_add_left 1 m),
            hm_mono (Nat.le_add_right m 1) A (MeasurableSpace.measurableSet_generateFrom hA)⟩)
      · obtain ⟨m, _, hAm⟩ := Set.mem_iUnion₂.mp hA
        exact (le_iSup mGen m) A hAm
    obtain ⟨A, hAC, hB'A⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      ℝ mGenInf μ' hμ'_fin C hC_ring hC_cov hmGenInf_C B' hB'inf ε hε
    obtain ⟨m, hm, hAm⟩ := Set.mem_iUnion₂.mp hAC
    have hAinf : MeasurableSet[mGenInf] A := (le_iSup mGen m) A hAm
    have hB'A_μ : μ (B' ∆ A) < ε := by
      rwa [← trim_measurableSet_eq hmGenInf_le (hB'inf.symmDiff hAinf), symmDiff_comm]
    refine ⟨m, Set.mem_Ici.mp hm, A, hAm, ?_⟩
    calc μ (B ∆ A) ≤ μ (B ∆ B' ∪ B' ∆ A) := measure_mono (symmDiff_triangle B B' A)
      _ ≤ μ (B ∆ B') + μ (B' ∆ A) := measure_union_le _ _
      _ < ε := by rw [hBB', zero_add]; exact hB'A_μ
  have hgen : MeasureTheory.IsOneSidedGenerator gaussMap μ P :=
    fun _ hB _ hε ↦ hborel_approx hB hε
  have hKS_eq :
      (kolmogorovSinaiEntropy gaussMap μ).toReal = dynamicalPartitionEntropy gaussMap μ P := by
    rw [hErg.toMeasurePreserving.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator hP_meas hgen,
      ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg gaussMap P)]
  obtain ⟨hint_deriv, hintegral_deriv⟩ := integrable_log_abs_deriv_gaussMap hB₀ hsupp
  have hae_smb := hErg.ae_tendsto_infoFun_dynamicalRefinement_div hP_meas
  have hae_birk := hErg.ae_tendsto_birkhoffAverage_integral hint_deriv
  have hae_pos_cyl : ∀ᵐ x ∂μ, ∀ n : ℕ, 1 ≤ n →
      0 < μ.real (cylinder (cfDigit x) n) := by
    have hcount : ∀ᵐ x ∂μ, ∀ p : (Σ n : ℕ, Fin n → B₀),
        μ.real (cylinder (extendFinWord fun i ↦ (p.2 i).val) p.1) = 0 →
          x ∉ cylinder (extendFinWord fun i ↦ (p.2 i).val) p.1 := by
      rw [ae_all_iff]
      intro p
      by_cases h0 : μ.real (cylinder (extendFinWord fun i ↦ (p.2 i).val) p.1) = 0
      · have hmeas0 : μ (cylinder (extendFinWord fun i ↦ (p.2 i).val) p.1) = 0 :=
          (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
        filter_upwards [compl_mem_ae_iff.mpr hmeas0] with x hx _ using hx
      · exact Eventually.of_forall fun _ hfalse ↦ absurd hfalse h0
    have hK_ae : ∀ᵐ x ∂μ, x ∈ K := (mem_ae_iff_prob_eq_one hK_meas).mpr hK_one
    filter_upwards [hK_ae, hcount] with x hxK hcnt n hn
    have hne0 : μ.real (cylinder (cfDigit x) n) ≠ 0 := by
      intro h0
      let w : Fin n → B₀ := fun i ↦ ⟨cfDigit x (i.val + 1), hK_dig x hxK (i.val + 1) (by omega)⟩
      have hcongr : ∀ j, 1 ≤ j → j ≤ n → extendFinWord (fun i ↦ (w i).val) j = cfDigit x j := by
        intro j hj1 hjn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        exact extendFinWord_apply (fun i ↦ (w i).val) ⟨k, by omega⟩
      have h0' : μ.real (cylinder (extendFinWord fun i ↦ (w i).val) n) = 0 := by
        rwa [cylinder_congr hcongr]
      have hx_in : x ∈ cylinder (extendFinWord fun i ↦ (w i).val) n := by
        obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
        rw [cylinder_congr hcongr,
          mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
            (fun j h1 _ ↦ hK_pos x hxK j h1)]
        intro _ _ _; rfl
      exact hcnt ⟨n, w⟩ h0' hx_in
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne0)
  let h : ℝ := (kolmogorovSinaiEntropy gaussMap μ).toReal
  let χ : ℝ := (gaussLyapunovExponent μ).toReal
  let birkLog (n : ℕ) (x : ℝ) : ℝ :=
    ∑ k ∈ Finset.range n, -2 * Real.log (gaussMap^[k] x)
  have hbirkLog_eq : ∀ {n : ℕ} {x : ℝ}, x ∈ K →
      Real.log |deriv (gaussMap^[n]) x| = birkLog n x := by
    intro n x hxK
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
    have hx_open : x ∈ openCylinder (cfDigit x) n :=
      (mem_openCylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
        (fun j h1 _ ↦ hK_pos x hxK j h1)).mpr fun _ _ _ ↦ rfl
    rw [log_abs_deriv_iterate_gaussMap_eq_birkhoffSum (fun j h1 _ ↦ hK_pos x hxK j h1) hx_open,
      birkhoffSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem : gaussMap^[k] x ∈ U := Set.mem_iInter.mp hxK k
    obtain ⟨hk01, hkirr⟩ := mem_irrationalUnitInterval_iff.mp (hsub_irr hk_mem)
    exact log_abs_deriv_gaussMap_of_irrational hk01 hkirr
  let G : ℕ → Set ℝ := fun n ↦
    {x ∈ K | 0 < μ.real (cylinder (cfDigit x) n) ∧
      |-(1 / (n : ℝ)) * Real.log (μ.real (cylinder (cfDigit x) n)) - h| ≤ δ / 2 ∧
      |(1 / (n : ℝ)) * birkLog n x - χ| ≤ δ / 2}
  have hG_meas : ∀ n : ℕ, MeasurableSet (G n) := by
    intro n
    have hmeas_cyl : Measurable (fun x : ℝ ↦ μ.real (cylinder (cfDigit x) n)) := by
      classical
      let f_fin : (Fin n → ℕ) → ℝ := fun w ↦ μ.real (cylinder (extendFinWord w) n)
      have hf_fin : Measurable f_fin := measurable_of_countable f_fin
      have heq : (fun x : ℝ ↦ μ.real (cylinder (cfDigit x) n)) =
          fun x : ℝ ↦ f_fin (fun i : Fin n ↦ cfDigit x (i.val + 1)) := by
        ext x
        dsimp only [f_fin]
        congr 1
        refine cylinder_congr fun j hj1 hjn ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        exact (extendFinWord_apply (fun i : Fin n ↦ cfDigit x (i.val + 1)) ⟨k, by omega⟩).symm
      rw [heq]
      exact hf_fin.comp (Measurable.of_eval fun i ↦ measurable_cfDigit_pos (by omega))
    have hmeas_birk : Measurable (birkLog n) :=
      Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (Real.measurable_log.comp (measurable_gaussMap_real.iterate k))
    have h1 : MeasurableSet {x : ℝ | 0 < μ.real (cylinder (cfDigit x) n)} :=
      hmeas_cyl measurableSet_Ioi
    have h2 : MeasurableSet {x : ℝ |
        |-(1 / (n : ℝ)) * Real.log (μ.real (cylinder (cfDigit x) n)) - h| ≤ δ / 2} :=
      (((measurable_const.mul (Real.measurable_log.comp hmeas_cyl)).sub measurable_const).norm)
        measurableSet_Iic
    have h3 : MeasurableSet {x : ℝ |
        |(1 / (n : ℝ)) * birkLog n x - χ| ≤ δ / 2} :=
      (((measurable_const.mul hmeas_birk).sub measurable_const).norm) measurableSet_Iic
    convert ((hK_meas.inter h1).inter h2).inter h3 using 1
    ext x
    simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hK_ae2 : ∀ᵐ x ∂μ, x ∈ K := (mem_ae_iff_prob_eq_one hK_meas).mpr hK_one
  have hae_ev_G : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∈ G n := by
    filter_upwards [hK_ae2, hae_smb, hae_birk, hae_pos_cyl]
      with x hxK hsmb hbirk hpos
    have hsmb' : Tendsto (fun n : ℕ ↦
        -(1 / (n : ℝ)) * Real.log (μ.real (cylinder (cfDigit x) n))) atTop (𝓝 h) := by
      dsimp only [h]
      rw [hKS_eq]
      refine hsmb.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      let w : Fin n → B₀ := fun i ↦ ⟨cfDigit x (i.val + 1), hK_dig x hxK (i.val + 1) (by omega)⟩
      have hcongr : ∀ j, 1 ≤ j → j ≤ n → extendFinWord (fun i ↦ (w i).val) j = cfDigit x j := by
        intro j hj1 hjn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        exact extendFinWord_apply (fun i ↦ (w i).val) ⟨k, by omega⟩
      have hx_atom : x ∈ fiberAtomOfWord n w := by
        have hx_inter : x ∈ cylinder (extendFinWord fun i ↦ (w i).val) n ∩ K := by
          obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
          refine ⟨?_, hxK⟩
          rw [cylinder_congr hcongr,
            mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
              (fun j h1 _ ↦ hK_pos x hxK j h1)]
          intro _ _ _; rfl
        rw [← hatom_inter_K n w] at hx_inter
        exact hx_inter.1
      have hpart : fiberAtomOfWord n w ∈ (P.dynamicalRefinement gaussMap n).parts :=
        fiberAtomOfWord_mem_dynamicalRefinement ⟨x, hx_atom⟩
      rw [infoFun_apply_of_mem μ hpart hx_atom, hmeas_atom_eq n w, cylinder_congr hcongr]
      ring
    have hbirk' : Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * birkLog n x) atTop (𝓝 χ) := by
      dsimp only [χ]
      rw [← hintegral_deriv]
      refine hbirk.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      rw [birkhoffAverage, smul_eq_mul,
        ← log_abs_deriv_iterate_gaussMap_eq_birkhoffSum (fun j h1 _ ↦ hK_pos x hxK j h1)
          ((mem_openCylinder_iff_of_irrational
            (Ioo_subset_Ico_self (mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)).1)
            (mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)).2
            (fun j h1 _ ↦ hK_pos x hxK j h1)).mpr fun _ _ _ ↦ rfl),
        hbirkLog_eq hxK]
      simp [one_div]
    have h1 := hsmb'.eventually (Metric.closedBall_mem_nhds h (half_pos hδ))
    have h2 := hbirk'.eventually (Metric.closedBall_mem_nhds χ (half_pos hδ))
    filter_upwards [eventually_ge_atTop 1, h1, h2] with n hn h1n h2n
    rw [Real.dist_eq] at h1n h2n
    exact ⟨hxK, hpos n hn, h1n, h2n⟩
  let F : ℕ → Set ℝ := fun N ↦ ⋂ n ≥ N, G n
  have hF_mono : Monotone F := fun M N hMN x hx ↦
    Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hx n (hMN.trans hn)
  have hF_union_one : μ (⋃ N : ℕ, F N) = 1 := by
    have heq_ev : (⋃ N : ℕ, F N) = {x : ℝ | ∀ᶠ n : ℕ in atTop, x ∈ G n} := by
      ext x
      simp [F, eventually_atTop]
    have hunion_meas : MeasurableSet (⋃ N : ℕ, F N) :=
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
        MeasurableSet.iInter fun _ ↦ hG_meas n
    rw [heq_ev] at hunion_meas ⊢
    exact (prob_compl_eq_zero_iff hunion_meas).mp hae_ev_G
  have htend_F : Tendsto (fun N : ℕ ↦ μ (F N)) atTop (𝓝 1) := by
    rw [← hF_union_one]
    exact tendsto_measure_iUnion_atTop hF_mono
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend_F.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log 4 / (δ / 2))
  let ℓ : ℕ := max (max N₀ N₁) 1
  have hℓ1 : 1 ≤ ℓ := le_max_right _ _
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  have hlog4_le : Real.log 4 / (ℓ : ℝ) ≤ δ / 2 := by
    have hN1_lt : Real.log 4 / (δ / 2) < (ℓ : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_right N₀ N₁).trans (le_max_left _ 1))
    rw [div_le_iff₀ hℓ_pos]
    have hmul := (div_lt_iff₀ (half_pos hδ)).mp hN1_lt
    linarith
  have hlog2_le : Real.log 2 / (ℓ : ℝ) ≤ δ / 2 := by
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log zero_lt_two (by norm_num)
    exact (div_le_div_of_nonneg_right h24 hℓ_pos.le).trans hlog4_le
  have hGℓ_ge : (1 / 2 : ℝ≥0∞) ≤ μ (G ℓ) := by
    have hF_sub : F ℓ ⊆ G ℓ := fun x hx ↦ Set.mem_iInter₂.mp hx ℓ le_rfl
    exact (hN₀ ℓ ((le_max_left N₀ N₁).trans (le_max_left _ 1))).le.trans (measure_mono hF_sub)
  classical
  let allWords : Finset (Fin ℓ → ℕ) :=
    (Finset.univ : Finset (Fin ℓ → B₀)).image fun w i ↦ (w i).val
  let A : Finset (Fin ℓ → ℕ) :=
    allWords.filter fun w ↦ (cylinder (extendFinWord w) ℓ ∩ G ℓ).Nonempty
  have hA_in_B₀ : ∀ w ∈ A, ∀ i : Fin ℓ, w i ∈ B₀ := by
    intro w hw i
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    exact (w' i).property
  have hA_pos : ∀ w ∈ A, ∀ j, 1 ≤ j → j ≤ ℓ → 1 ≤ extendFinWord w j :=
    fun w hw _ _ _ ↦ one_le_extendFinWord (fun i ↦ hB₀ (w i) (hA_in_B₀ w hw i)) _
  have hGℓ_cov : G ℓ ⊆ ⋃ w ∈ A, cylinder (extendFinWord w) ℓ := by
    intro x hxG
    have hxK : x ∈ K := hxG.1
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr x hxK)
    let w : Fin ℓ → ℕ := fun i ↦ cfDigit x (i.val + 1)
    have hw_all : w ∈ allWords := Finset.mem_image.mpr
      ⟨fun i ↦ ⟨cfDigit x (i.val + 1), hK_dig x hxK (i.val + 1) (by omega)⟩, Finset.mem_univ _, rfl⟩
    have hx_cyl : x ∈ cylinder (extendFinWord w) ℓ := by
      rw [mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
        (fun j h1 _ ↦ one_le_extendFinWord (fun i ↦ hK_pos x hxK (i.val + 1) (by omega)) j)]
      intro m hm1 hmℓ
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      exact (extendFinWord_apply w ⟨k, by omega⟩).symm
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_all, ⟨x, hx_cyl, hxG⟩⟩, hx_cyl⟩
  have hA_disj : (A : Set (Fin ℓ → ℕ)).PairwiseDisjoint (fun w ↦ cylinder (extendFinWord w) ℓ) := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hex : ∃ i : Fin ℓ, w₁ i ≠ w₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine disjoint_cylinder_of_exists_ne (hA_pos w₁ hw₁) (hA_pos w₂ hw₂)
      ⟨i.val + 1, by omega, i.isLt, ?_⟩
    rw [extendFinWord_apply w₁ i, extendFinWord_apply w₂ i]
    exact hi
  have hsum_ge_half : (1 / 2 : ℝ) ≤ ∑ w ∈ A, μ.real (cylinder (extendFinWord w) ℓ) := by
    have h1 : (1 / 2 : ℝ≥0∞) ≤ ∑ w ∈ A, μ (cylinder (extendFinWord w) ℓ) := by
      rw [← measure_biUnion_finset hA_disj fun _ _ ↦ measurableSet_cylinder _ ℓ]
      exact hGℓ_ge.trans (measure_mono hGℓ_cov)
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun w _ ↦ measure_ne_top μ _) h1
    rw [ENNReal.toReal_sum fun w _ ↦ measure_ne_top μ _] at h2
    simpa [Measure.real] using h2
  have hsum_le_one : (∑ w ∈ A, μ.real (cylinder (extendFinWord w) ℓ)) ≤ 1 := by
    have h1 : (∑ w ∈ A, μ (cylinder (extendFinWord w) ℓ)) ≤ 1 := by
      rw [← measure_biUnion_finset hA_disj fun _ _ ↦ measurableSet_cylinder _ ℓ]
      exact prob_le_one
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_sum fun w _ ↦ measure_ne_top μ _] at h2
    simpa [Measure.real] using h2
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_ge_half
    linarith
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  choose xw hxw_cyl hxw_G using fun w (hw : w ∈ A) ↦ (Finset.mem_filter.mp hw).2
  have hxw_bounds : ∀ w ∈ A,
      Real.exp (-(ℓ : ℝ) * (h + δ / 2)) ≤ μ.real (cylinder (extendFinWord w) ℓ) ∧
        μ.real (cylinder (extendFinWord w) ℓ) ≤ Real.exp (-(ℓ : ℝ) * (h - δ / 2)) := by
    intro w hw
    have hxK : xw w hw ∈ K := (hxw_G w hw).1
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr _ hxK)
    have hcyl_eq : cylinder (cfDigit (xw w hw)) ℓ = cylinder (extendFinWord w) ℓ :=
      cylinder_congr fun j hj1 hjℓ ↦
        (mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
          (hA_pos w hw)).mp (hxw_cyl w hw) j hj1 hjℓ
    obtain ⟨hpos_m, hrate_h, _⟩ := (hxw_G w hw).2
    rw [hcyl_eq] at hpos_m hrate_h
    rw [abs_le] at hrate_h
    have hsimpl :
        (ℓ : ℝ) * (-(1 / (ℓ : ℝ)) * Real.log (μ.real (cylinder (extendFinWord w) ℓ)) - h) =
          -Real.log (μ.real (cylinder (extendFinWord w) ℓ)) - (ℓ : ℝ) * h := by
      field_simp [hℓ_pos.ne']
    have hmul1 := mul_le_mul_of_nonneg_left hrate_h.1 hℓ_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hrate_h.2 hℓ_pos.le
    exact ⟨(Real.log_le_log_iff (Real.exp_pos _) hpos_m).mp (by rw [Real.log_exp]; linarith),
      (Real.log_le_iff_le_exp hpos_m).mp (by linarith)⟩
  have hcard_rate : |(1 / (ℓ : ℝ)) * Real.log (A.card : ℝ) - h| ≤ δ := by
    have hsum_lo : (A.card : ℝ) * Real.exp (-(ℓ : ℝ) * (h + δ / 2)) ≤ 1 := by
      calc (A.card : ℝ) * Real.exp (-(ℓ : ℝ) * (h + δ / 2))
          = ∑ _ ∈ A, Real.exp (-(ℓ : ℝ) * (h + δ / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ A, μ.real (cylinder (extendFinWord w) ℓ) :=
              Finset.sum_le_sum fun w hw ↦ (hxw_bounds w hw).1
        _ ≤ 1 := hsum_le_one
    have hsum_hi : (1 / 2 : ℝ) ≤ (A.card : ℝ) * Real.exp (-(ℓ : ℝ) * (h - δ / 2)) := by
      calc (1 / 2 : ℝ) ≤ ∑ w ∈ A, μ.real (cylinder (extendFinWord w) ℓ) := hsum_ge_half
        _ ≤ ∑ _ ∈ A, Real.exp (-(ℓ : ℝ) * (h - δ / 2)) :=
              Finset.sum_le_sum fun w hw ↦ (hxw_bounds w hw).2
        _ = (A.card : ℝ) * Real.exp (-(ℓ : ℝ) * (h - δ / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hlog := Real.log_le_log (by positivity) hsum_hi
      rw [Real.log_mul hcard_pos.ne' (Real.exp_ne_zero _), Real.log_exp, one_div,
        Real.log_inv] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hℓ_pos.le
      have h1 : (-Real.log 2) / (ℓ : ℝ) = -(Real.log 2 / (ℓ : ℝ)) := neg_div _ _
      have h2 : (Real.log (A.card : ℝ) + -(ℓ : ℝ) * (h - δ / 2)) / (ℓ : ℝ) =
          (1 / (ℓ : ℝ)) * Real.log (A.card : ℝ) - (h - δ / 2) := by field_simp [hℓ_pos.ne']; ring
      linarith
    · have hlog := Real.log_le_log (mul_pos hcard_pos (Real.exp_pos _)) hsum_lo
      rw [Real.log_mul hcard_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_one] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hℓ_pos.le
      have h2 : (Real.log (A.card : ℝ) + -(ℓ : ℝ) * (h + δ / 2)) / (ℓ : ℝ) =
          (1 / (ℓ : ℝ)) * Real.log (A.card : ℝ) - (h + δ / 2) := by field_simp [hℓ_pos.ne']; ring
      have h0 : (0 : ℝ) / (ℓ : ℝ) = 0 := zero_div _
      linarith
  refine ⟨ℓ, A, hℓ1, hA_ne, hA_in_B₀, hcard_rate, ?_⟩
  intro w hw x hx
  have hxK : xw w hw ∈ K := (hxw_G w hw).1
  obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp (hK_irr _ hxK)
  have hxw_open : xw w hw ∈ openCylinder (extendFinWord w) ℓ := by
    rw [mem_openCylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr (hA_pos w hw)]
    exact (mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
      (hA_pos w hw)).mp (hxw_cyl w hw)
  have hdistort := abs_log_abs_deriv_iterate_gaussMap_sub_le (hA_pos w hw) hx hxw_open
  have hxw_rate : |(1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) (xw w hw)| - χ| ≤ δ / 2 := by
    rw [hbirkLog_eq hxK]
    exact (hxw_G w hw).2.2.2
  have hdiff_rate : |((1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) x|) -
      ((1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) (xw w hw)|)| ≤ δ / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hℓ_pos.le), one_div, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right hdistort hℓ_pos.le).trans hlog4_le
  calc |(1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) x| - χ|
      ≤ |((1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) x|) -
          ((1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) (xw w hw)|)| +
        |(1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) (xw w hw)| - χ| :=
          abs_sub_le _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hdiff_rate hxw_rate
    _ = δ := add_halves δ

end TypicalCylinders

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the symmetric `{1, 2}`-Bernoulli Gauss measure:
`cfBernoulliMeasure {1, 2} p` (with `p = uniformOn Set.univ`) is an ergodic `gaussMap`-invariant
probability measure with Kolmogorov–Sinai entropy `Real.log 2 > 0`, Lyapunov exponent in
`[Real.log 2, Real.log 6]`, and nonempty typical cylinder families for every `δ > 0`. -/
private theorem gauss_bernoulli_witness :
    let B₀ : Finset ℕ := {1, 2}
    let p : Measure B₀ := ProbabilityTheory.uniformOn Set.univ
    let μ : Measure ℝ := cfBernoulliMeasure B₀ p
    IsProbabilityMeasure μ ∧
      Ergodic gaussMap μ ∧
      kolmogorovSinaiEntropy gaussMap μ = ENNReal.ofReal (Real.log 2) ∧
      Real.log 2 ≤ (gaussLyapunovExponent μ).toReal ∧
      (gaussLyapunovExponent μ).toReal ≤ Real.log 6 ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ ℓ : ℕ, ∃ A : Finset (Fin ℓ → ℕ),
        1 ≤ ℓ ∧ A.Nonempty ∧ (∀ ω ∈ A, ∀ i : Fin ℓ, ω i ∈ B₀) := by
  dsimp only
  let B₀ : Finset ℕ := {1, 2}
  have hB₀ : ∀ k ∈ B₀, 1 ≤ k := by
    intro k hk; simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hk; omega
  have hcard : Fintype.card B₀ = 2 := by simp [B₀]
  have : Nonempty B₀ := Fintype.card_pos_iff.mp (by omega)
  let p : Measure B₀ := ProbabilityTheory.uniformOn Set.univ
  have : IsProbabilityMeasure p :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let μ : Measure ℝ := cfBernoulliMeasure B₀ p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cfBernoulliMeasure hB₀ p
  have hp_pt : ∀ k : B₀, p.real {k} = 1 / 2 := fun k ↦ by
    rw [Measure.real, ProbabilityTheory.uniformOn_univ, Measure.count_singleton k,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, hcard]; norm_num
  have hKS : kolmogorovSinaiEntropy gaussMap μ = ENNReal.ofReal (Real.log 2) := by
    rw [kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure hB₀ p]
    congr 1; simp_rw [hp_pt]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Real.negMulLog, one_div,
      Real.log_inv]; ring
  have hsupp := cfBernoulliMeasure_union_cylinders_eq_one hB₀ p
  have hcyl_pt : ∀ k : B₀, μ.real (cylinder (fun _ ↦ k.val) 1) = 1 / 2 := fun k ↦ by
    rw [Measure.real, cfBernoulliMeasure_cylinder_one hB₀ p k]; exact hp_pt k
  have h1r : μ.real (cylinder (fun _ ↦ 1) 1) = 1 / 2 := hcyl_pt ⟨1, by simp [B₀]⟩
  have h2r : μ.real (cylinder (fun _ ↦ 2) 1) = 1 / 2 := hcyl_pt ⟨2, by simp [B₀]⟩
  have hlyap_lo : Real.log 2 ≤ (gaussLyapunovExponent μ).toReal := by
    have hlo := two_mul_sum_log_le_gaussLyapunovExponent hB₀ hsupp
    have hsum_val : (∑ k ∈ B₀, μ.real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ)) =
        (1 / 2 : ℝ) * Real.log 2 := by simp [B₀, h1r, h2r]
    rw [hsum_val] at hlo; linarith
  have hlyap_hi : (gaussLyapunovExponent μ).toReal ≤ Real.log 6 := by
    have hhi := gaussLyapunovExponent_le_two_mul_sum_log_add_one hB₀ hsupp
    have hlog6 : Real.log 2 + Real.log 3 = Real.log 6 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hsum_val : (∑ k ∈ B₀, μ.real (cylinder (fun _ ↦ k) 1) * Real.log ((k : ℝ) + 1)) =
        (1 / 2 : ℝ) * Real.log 6 := by
      simp only [B₀, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, h1r, h2r, Nat.cast_one, Nat.cast_ofNat]
      norm_num; linarith
    rw [hsum_val] at hhi; linarith
  refine ⟨inferInstance, ergodic_gaussMap_cfBernoulliMeasure hB₀ p, hKS, hlyap_lo, hlyap_hi, ?_⟩
  intro δ hδ
  obtain ⟨ℓ, A, hℓ, hAne, hAB, _, _⟩ := exists_typical_cylinders_of_ergodic hB₀
    (ergodic_gaussMap_cfBernoulliMeasure hB₀ p) hsupp hδ
  exact ⟨ℓ, A, hℓ, hAne, hAB⟩

/-- Sharpness witness for ergodicity: the symmetric convex combination
`ν = (1 / 2) • δ_{[0; 1, 1, …]} + (1 / 2) • δ_{[0; 2, 2, …]}` is a `gaussMap`-invariant
probability measure supported on `⋃ k ∈ {1, 2}, I(k) ∩ 𝕀` with positive Lyapunov exponent
`≥ Real.log 2`, yet `ν` is **not** ergodic (`¬ Ergodic gaussMap ν`) and has zero
Kolmogorov–Sinai entropy (`kolmogorovSinaiEntropy gaussMap ν = 0`). -/
private theorem gauss_bernoulli_nonergodic_sharpness_witness :
    let B₀ : Finset ℕ := {1, 2}
    let x₁ : ℝ := infEvalInt 0 (fun _ ↦ 1)
    let x₂ : ℝ := infEvalInt 0 (fun _ ↦ 2)
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂
    IsProbabilityMeasure ν ∧
      MeasurePreserving gaussMap ν ν ∧
      ν (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1 ∧
      ¬ Ergodic gaussMap ν ∧
      kolmogorovSinaiEntropy gaussMap ν = 0 ∧
      Real.log 2 ≤ (gaussLyapunovExponent ν).toReal := by
  dsimp only
  let B₀ : Finset ℕ := {1, 2}
  have hB₀ : ∀ k ∈ B₀, 1 ≤ k := by
    intro k hk; simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hk; omega
  let x₁ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  let x₂ : ℝ := infEvalInt 0 (fun _ ↦ 2)
  let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂
  have hx₁_irr : x₁ ∈ irrationalUnitInterval :=
    infEvalInt_zero_mem_irrationalUnitInterval fun _ _ ↦ le_rfl
  have hx₂_irr : x₂ ∈ irrationalUnitInterval :=
    infEvalInt_zero_mem_irrationalUnitInterval fun _ _ ↦ by omega
  have hx₁_fix : gaussMap x₁ = x₁ := gaussMap_infEvalInt_zero fun _ _ ↦ le_rfl
  have hx₂_fix : gaussMap x₂ = x₂ := gaussMap_infEvalInt_zero fun _ _ ↦ by omega
  have hx₁_cyl1 : x₁ ∈ cylinder (fun _ ↦ 1) 1 :=
    infEvalInt_zero_mem_cylinder (fun _ _ ↦ le_rfl) 1
  have hx₂_cyl2 : x₂ ∈ cylinder (fun _ ↦ 2) 1 :=
    infEvalInt_zero_mem_cylinder (fun _ _ ↦ by omega) 1
  have hdisj12 : Disjoint (cylinder (fun _ ↦ 1) 1) (cylinder (fun _ ↦ 2) 1) :=
    disjoint_cylinder_of_exists_ne (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by omega)
      ⟨1, le_rfl, le_rfl, by omega⟩
  have hx₁_not_cyl2 : x₁ ∉ cylinder (fun _ ↦ 2) 1 := Set.disjoint_left.mp hdisj12 hx₁_cyl1
  have hx₂_not_cyl1 : x₂ ∉ cylinder (fun _ ↦ 1) 1 := Set.disjoint_right.mp hdisj12 hx₂_cyl2
  have hν_eval : ∀ S : Set ℝ, MeasurableSet S →
      ν S = (1 / 2 : ℝ≥0∞) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₁ +
        (1 / 2 : ℝ≥0∞) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₂ := fun S hS ↦ by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hS, smul_eq_mul]
    rfl
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [hν_eval _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Set.indicator_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1⟩
  have hmp : MeasurePreserving gaussMap ν ν := by
    refine ⟨measurable_gaussMap_real, ?_⟩
    have hae1 : AEMeasurable gaussMap (Measure.dirac x₁) := measurable_gaussMap_real.aemeasurable
    have hae2 : AEMeasurable gaussMap (Measure.dirac x₂) := measurable_gaussMap_real.aemeasurable
    have hdir1 : (Measure.dirac x₁).map gaussMap = Measure.dirac (gaussMap x₁) :=
      Measure.map_dirac' measurable_gaussMap_real x₁
    have hdir2 : (Measure.dirac x₂).map gaussMap = Measure.dirac (gaussMap x₂) :=
      Measure.map_dirac' measurable_gaussMap_real x₂
    rw [Measure.map_add _ _ measurable_gaussMap_real,
      Measure.map_smul (hf := hae1), Measure.map_smul (hf := hae2),
      hdir1, hdir2, hx₁_fix, hx₂_fix]
  let U : Set ℝ := ⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion B₀ fun _ _ ↦
    (measurableSet_cylinder _ 1).inter measurableSet_irrationalUnitInterval
  have hx₁_U : x₁ ∈ U := Set.mem_iUnion₂.mpr ⟨1, by simp [B₀], hx₁_cyl1, hx₁_irr⟩
  have hx₂_U : x₂ ∈ U := Set.mem_iUnion₂.mpr ⟨2, by simp [B₀], hx₂_cyl2, hx₂_irr⟩
  have hsupp : ν U = 1 := by
    rw [hν_eval U hU_meas, Set.indicator_of_mem hx₁_U, Set.indicator_of_mem hx₂_U, mul_one]
    exact ENNReal.add_halves 1
  have hnot_erg : ¬ Ergodic gaussMap ν := by
    intro herg
    let A : Set ℝ := cylinder (fun _ ↦ 1) 1 ∩ irrationalUnitInterval
    have hA_meas : MeasurableSet A :=
      (measurableSet_cylinder _ 1).inter measurableSet_irrationalUnitInterval
    have hx₁_A : x₁ ∈ A := ⟨hx₁_cyl1, hx₁_irr⟩
    have hx₂_nA : x₂ ∉ A := fun h ↦ hx₂_not_cyl1 h.1
    have hA_ae : gaussMap ⁻¹' A =ᵐ[ν] A := by
      have hdiff_meas : MeasurableSet ((gaussMap ⁻¹' A) ∆ A) :=
        (measurable_gaussMap_real hA_meas).symmDiff hA_meas
      have hdiff_null : ν ((gaussMap ⁻¹' A) ∆ A) = 0 := by
        rw [hν_eval _ hdiff_meas,
          Set.indicator_of_notMem (by simp [Set.mem_symmDiff, hx₁_fix, hx₁_A]),
          Set.indicator_of_notMem (by simp [Set.mem_symmDiff, hx₂_fix, hx₂_nA]),
          mul_zero, add_zero]
      exact ae_eq_set.mpr ⟨measure_mono_null (fun _ hx ↦ Or.inl hx) hdiff_null,
        measure_mono_null (fun _ hx ↦ Or.inr hx) hdiff_null⟩
    rcases herg.ae_empty_or_univ hA_meas.nullMeasurableSet hA_ae with h0 | h1
    · have hνA : ν A = 0 := measure_mono_null (fun _ hx ↦ by simpa using hx) (ae_iff.mp h0)
      rw [hν_eval A hA_meas, Set.indicator_of_mem hx₁_A, Set.indicator_of_notMem hx₂_nA,
        mul_one, mul_zero, add_zero] at hνA
      norm_num at hνA
    · have hνAc : ν Aᶜ = 0 := measure_mono_null (fun _ hx ↦ by simpa using hx) (ae_iff.mp h1)
      rw [hν_eval Aᶜ hA_meas.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁_A),
        Set.indicator_of_mem (Set.mem_compl hx₂_nA), mul_zero, mul_one, zero_add] at hνAc
      norm_num at hνAc
  have hKS_zero : kolmogorovSinaiEntropy gaussMap ν = 0 := by
    let pBool : Measure Bool := ProbabilityTheory.uniformOn Set.univ
    have : IsProbabilityMeasure pBool :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let φ : Bool → ℝ := fun b ↦ bif b then x₁ else x₂
    have hφ_meas : Measurable φ := measurable_of_countable φ
    have hp_eval : ∀ b : Bool, pBool {b} = 1 / 2 := fun b ↦ by
      rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton b]; norm_num
    have hmap : pBool.map φ = ν := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply hφ_meas hs, hν_eval s hs]
      by_cases h1 : x₁ ∈ s <;> by_cases h2 : x₂ ∈ s
      · have hpre : φ ⁻¹' s = Set.univ := by ext b; cases b <;> simp [φ, h1, h2]
        rw [hpre, measure_univ, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
        exact (ENNReal.add_halves 1).symm
      · have hpre : φ ⁻¹' s = {true} := by ext b; cases b <;> simp [φ, h1, h2]
        rw [hpre, hp_eval true, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          mul_one, mul_zero, add_zero]
      · have hpre : φ ⁻¹' s = {false} := by ext b; cases b <;> simp [φ, h1, h2]
        rw [hpre, hp_eval false, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          mul_zero, mul_one, zero_add]
      · have hpre : φ ⁻¹' s = ∅ := by ext b; cases b <;> simp [φ, h1, h2]
        rw [hpre, measure_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          mul_zero, add_zero]
    have hconj : Function.Semiconj φ id gaussMap := fun b ↦ by
      cases b <;> simp [φ, hx₁_fix, hx₂_fix]
    have hle := hmp.kolmogorovSinaiEntropy_le_of_semiconj
      (MeasurePreserving.mk hφ_meas hmap) hconj
    rw [kolmogorovSinaiEntropy_id] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨hprob, hmp, hsupp, hnot_erg, hKS_zero, ?_⟩
  have hlo := two_mul_sum_log_le_gaussLyapunovExponent hB₀ hsupp
  have hc1 : ν.real (cylinder (fun _ ↦ 1) 1) = 1 / 2 := by
    rw [Measure.real, hν_eval _ (measurableSet_cylinder _ 1),
      Set.indicator_of_mem hx₁_cyl1, Set.indicator_of_notMem hx₂_not_cyl1,
      mul_one, mul_zero, add_zero]; norm_num
  have hc2 : ν.real (cylinder (fun _ ↦ 2) 1) = 1 / 2 := by
    rw [Measure.real, hν_eval _ (measurableSet_cylinder _ 1),
      Set.indicator_of_notMem hx₁_not_cyl2, Set.indicator_of_mem hx₂_cyl2,
      mul_zero, mul_one, zero_add]; norm_num
  have hsum_val : (∑ k ∈ B₀, ν.real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ)) =
      (1 / 2 : ℝ) * Real.log 2 := by simp [B₀, hc1, hc2]
  rw [hsum_val] at hlo; linarith

end Witnesses

end PaperLib.GenContFract
