module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Kaufman's Continued-Fraction Block Alphabet, Partition Function, and Measure

This module constructs Kaufman's random continued-fraction probability measure supported on
compact subsets of `[0, 1] ∩ {α : ℝ | TauCeti.BadlyApproximable α}` and establishes its uniform
partition-function lower bound `kaufmanPartitionFn ℓ ≥ 1 / 162`, using only standard Lean axioms.

For a block half-length parameter `ℓ ≥ 2`, `CFBlock ℓ` is the finite alphabet of length-`2 * ℓ`
continued-fraction digit blocks with entries in `{1, …, max 2 (4 * ℓ)}` and boundary digits `2` at
both the initial and terminal positions. Weighing each block `b` by `(q_{2 ℓ}(b)) ^ (-2)` yields a
partition function `kaufmanPartitionFn ℓ ≥ 1 / 162`, a probability mass function
`kaufmanBlockPMF ℓ`, an infinite product measure `kaufmanPathMeasure ℓ` on `ℕ → CFBlock ℓ`, and its
pushforward `kaufmanMeasure ℓ` along infinite continued-fraction evaluation `kaufmanEval ℓ`.

## Main definitions

- `PaperLib.DiophantineApproximation.CFBlock`: finite alphabet of length-`2 * ℓ`
  continued-fraction digit blocks with boundary digits `2`.
- `PaperLib.DiophantineApproximation.kaufmanBlockSeq`,
  `PaperLib.DiophantineApproximation.kaufmanBlockDen`,
  `PaperLib.DiophantineApproximation.kaufmanBlockWeight`,
  `PaperLib.DiophantineApproximation.kaufmanPartitionFn`: block digit sequences, continuant
  denominators, quadratic weights, and partition function.
- `PaperLib.DiophantineApproximation.kaufmanBlockPMF`,
  `PaperLib.DiophantineApproximation.kaufmanPathMeasure`,
  `PaperLib.DiophantineApproximation.kaufmanFlattenDigits`,
  `PaperLib.DiophantineApproximation.kaufmanEval`,
  `PaperLib.DiophantineApproximation.kaufmanSupport`,
  `PaperLib.DiophantineApproximation.kaufmanMeasure`: infinite product measure, continuous
  evaluation map, compact badly approximable support, and pushforward probability measure.

## Main results

- `PaperLib.DiophantineApproximation.one_div_162_le_kaufmanPartitionFn`: uniform lower bound
  `1 / 162 ≤ kaufmanPartitionFn ℓ` for all `ℓ ≥ 2`.
- `PaperLib.DiophantineApproximation.continuous_kaufmanEval`,
  `PaperLib.DiophantineApproximation.isCompact_kaufmanSupport`,
  `PaperLib.DiophantineApproximation.kaufmanSupport_subset_Icc_inter_badlyApproximable`:
  continuity of evaluation and compactness of support inside `[0, 1] ∩ Bad`.
- `PaperLib.DiophantineApproximation.isProbabilityMeasure_kaufmanMeasure`,
  `PaperLib.DiophantineApproximation.kaufmanMeasure_compl_kaufmanSupport`: Borel probability
  measure supported on `kaufmanSupport ℓ`.

## References

- R. Kaufman, *Continued fractions and Fourier transforms*, Mathematika **27** (1980), no. 2,
  262–267. DOI: `10.1112/s0025579300010147`.
- W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in Math.
  **1467**, Springer, 1991. DOI: `10.1007/bfb0098246`.
* Eduard Stefanescu, *The dispersion of dilated lacunary sequences, with applications in
  multiplicative Diophantine approximation*, arXiv:2406.19802 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Finset Function GenContFract MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal

namespace PaperLib.DiophantineApproximation

/-! ### Finite Continued-Fraction Block Alphabet -/

/-- Finite alphabet of length-`2 * ℓ` continued-fraction digit blocks with entries in
`{1, …, max 2 (4 * ℓ)}` and boundary digits `2` at the first and last positions. -/
@[expose]
def CFBlock (ℓ : ℕ) : Type :=
  { b : Fin (2 * ℓ) → Fin (max 2 (4 * ℓ) + 1) //
      (∀ i : Fin (2 * ℓ), 1 ≤ (b i).val) ∧
      (∀ i : Fin (2 * ℓ), i.val = 0 → (b i).val = 2) ∧
      (∀ i : Fin (2 * ℓ), i.val + 1 = 2 * ℓ → (b i).val = 2) }

/-- Finite-type instance on `CFBlock ℓ`. -/
instance instFintypeCFBlock (ℓ : ℕ) : Fintype (CFBlock ℓ) :=
  Subtype.fintype _

/-- Decidable equality on `CFBlock ℓ`. -/
instance instDecidableEqCFBlock (ℓ : ℕ) : DecidableEq (CFBlock ℓ) :=
  inferInstanceAs (DecidableEq { _b : Fin (2 * ℓ) → Fin (max 2 (4 * ℓ) + 1) // _ })

/-- Canonical constant-`2` block inhabiting `CFBlock ℓ` for every `ℓ : ℕ`. -/
instance instInhabitedCFBlock (ℓ : ℕ) : Inhabited (CFBlock ℓ) :=
  ⟨⟨fun _ ↦ ⟨2, by omega⟩, ⟨fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩⟩

/-- Discrete topology on `CFBlock ℓ`. -/
instance instTopologicalSpaceCFBlock (ℓ : ℕ) : TopologicalSpace (CFBlock ℓ) := ⊥

/-- `CFBlock ℓ` carries the discrete topology. -/
instance instDiscreteTopologyCFBlock (ℓ : ℕ) : DiscreteTopology (CFBlock ℓ) := ⟨rfl⟩

/-- Discrete measurable space on `CFBlock ℓ`. -/
instance instMeasurableSpaceCFBlock (ℓ : ℕ) : MeasurableSpace (CFBlock ℓ) := ⊤

/-- Singleton measurability on `CFBlock ℓ`. -/
instance instMeasurableSingletonClassCFBlock (ℓ : ℕ) : MeasurableSingletonClass (CFBlock ℓ) :=
  ⟨fun _ ↦ trivial⟩

/-- Borel compatibility of the discrete topology and measurable space on `CFBlock ℓ`. -/
instance instBorelSpaceCFBlock (ℓ : ℕ) : BorelSpace (CFBlock ℓ) :=
  ⟨borel_eq_top_of_discrete.symm⟩

/-- `i`-th partial quotient digit (`0`-indexed within `Fin (2 * ℓ)`) of `b : CFBlock ℓ`. -/
def CFBlock.digit {ℓ : ℕ} (b : CFBlock ℓ) (i : Fin (2 * ℓ)) : ℕ :=
  (b.val i).val

theorem CFBlock.digit_def {ℓ : ℕ} (b : CFBlock ℓ) (i : Fin (2 * ℓ)) :
    b.digit i = (b.val i).val := by rfl

@[ext]
theorem CFBlock.ext {ℓ : ℕ} {b₁ b₂ : CFBlock ℓ} (h : ∀ i : Fin (2 * ℓ), b₁.digit i = b₂.digit i) :
    b₁ = b₂ := by
  exact Subtype.ext (funext fun i ↦ Fin.ext (h i))

theorem CFBlock.one_le_digit {ℓ : ℕ} (b : CFBlock ℓ) (i : Fin (2 * ℓ)) : 1 ≤ b.digit i := by
  exact b.property.1 i

theorem CFBlock.digit_le_max {ℓ : ℕ} (b : CFBlock ℓ) (i : Fin (2 * ℓ)) :
    b.digit i ≤ max 2 (4 * ℓ) := by
  exact Nat.lt_succ_iff.mp (b.val i).isLt

theorem CFBlock.digit_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : CFBlock ℓ) (i : Fin (2 * ℓ)) :
    b.digit i ≤ 4 * ℓ := by
  have hmax : max 2 (4 * ℓ) = 4 * ℓ := by omega
  exact hmax ▸ b.digit_le_max i

theorem CFBlock.digit_eq_two_of_val_zero {ℓ : ℕ} (b : CFBlock ℓ) {i : Fin (2 * ℓ)}
    (hi : i.val = 0) : b.digit i = 2 := by
  exact b.property.2.1 i hi

theorem CFBlock.digit_eq_two_of_succ_eq {ℓ : ℕ} (b : CFBlock ℓ) {i : Fin (2 * ℓ)}
    (hi : i.val + 1 = 2 * ℓ) : b.digit i = 2 := by
  exact b.property.2.2 i hi

/-- For `ℓ ≥ 2`, `CFBlock ℓ` contains at least two distinct blocks (differing at index `1`). -/
theorem nontrivial_cfBlock {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Nontrivial (CFBlock ℓ) := by
  have hmax : max 2 (4 * ℓ) = 4 * ℓ := max_eq_right (by omega)
  let b₁ : CFBlock ℓ := default
  let b₂ : CFBlock ℓ := ⟨fun i ↦ ⟨if i.val = 1 then 1 else 2, by split_ifs <;> rw [hmax] <;> omega⟩,
    ⟨fun i ↦ by dsimp only; split_ifs <;> decide,
     fun i hi ↦ by dsimp only; rw [ite_eq_right (by omega)],
     fun i hi ↦ by dsimp only; rw [ite_eq_right (by omega)]⟩⟩
  refine ⟨⟨b₁, b₂, fun h ↦ ?_⟩⟩
  have hdig := congrArg (fun b ↦ CFBlock.digit b ⟨1, by omega⟩) h
  change 2 = 1 at hdig
  omega

/-! ### Block Sequences, Continuant Weights, and Partition Function Lower Bound -/

/-- `1`-indexed continued-fraction sequence extending `b : CFBlock ℓ` by `2` beyond `2 * ℓ`. -/
def kaufmanBlockSeq {ℓ : ℕ} (b : CFBlock ℓ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < 2 * ℓ then b.digit ⟨j, h⟩ else 2

theorem kaufmanBlockSeq_def {ℓ : ℕ} (b : CFBlock ℓ) (n : ℕ) :
    kaufmanBlockSeq b n =
      match n with | 0 => 0 | j + 1 => if h : j < 2 * ℓ then b.digit ⟨j, h⟩ else 2 := by
  cases n <;> rfl

@[simp, grind =]
theorem kaufmanBlockSeq_zero {ℓ : ℕ} (b : CFBlock ℓ) : kaufmanBlockSeq b 0 = 0 := by rfl

@[simp, grind =]
theorem kaufmanBlockSeq_succ {ℓ : ℕ} (b : CFBlock ℓ) (j : ℕ) :
    kaufmanBlockSeq b (j + 1) = if h : j < 2 * ℓ then b.digit ⟨j, h⟩ else 2 := by rfl

/-- Within the block length `j < 2 * ℓ`, `kaufmanBlockSeq b (j + 1)` evaluates to
`b.digit ⟨j, hj⟩`. -/
@[grind =]
theorem kaufmanBlockSeq_succ_of_lt {ℓ : ℕ} (b : CFBlock ℓ) {j : ℕ} (hj : j < 2 * ℓ) :
    kaufmanBlockSeq b (j + 1) = b.digit ⟨j, hj⟩ := by
  rw [kaufmanBlockSeq_succ, dite_eq_left hj]

theorem kaufmanBlockSeq_one_le {ℓ : ℕ} (b : CFBlock ℓ) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ kaufmanBlockSeq b j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [kaufmanBlockSeq_succ]
  split_ifs with hk
  · exact b.one_le_digit ⟨k, hk⟩
  · decide

theorem kaufmanBlockSeq_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : CFBlock ℓ) (j : ℕ) :
    kaufmanBlockSeq b j ≤ 4 * ℓ := by
  cases j with
  | zero => simp
  | succ k =>
    rw [kaufmanBlockSeq_succ]
    split_ifs with hk
    · exact b.digit_le hℓ ⟨k, hk⟩
    · omega

/-- Continuant denominator `q_{2 ℓ}(b)` of `b : CFBlock ℓ`. -/
def kaufmanBlockDen {ℓ : ℕ} (b : CFBlock ℓ) : ℕ :=
  cfDenSeq (kaufmanBlockSeq b) (2 * ℓ)

theorem kaufmanBlockDen_def {ℓ : ℕ} (b : CFBlock ℓ) :
    kaufmanBlockDen b = cfDenSeq (kaufmanBlockSeq b) (2 * ℓ) := by rfl

theorem two_mul_le_kaufmanBlockDen {ℓ : ℕ} (b : CFBlock ℓ) :
    2 * ℓ ≤ kaufmanBlockDen b :=
  le_cfDenSeq (fun _ hj _ ↦ kaufmanBlockSeq_one_le b hj)

theorem kaufmanBlockDen_pos {ℓ : ℕ} (b : CFBlock ℓ) : 0 < kaufmanBlockDen b :=
  cfDenSeq_pos (fun _ hj _ ↦ kaufmanBlockSeq_one_le b hj)

theorem kaufmanBlockDen_le_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : CFBlock ℓ) :
    kaufmanBlockDen b ≤ (4 * ℓ + 1) ^ (2 * ℓ) := by
  rw [kaufmanBlockDen_def, cfDenSeq_def]
  refine (cfDen_le_prod_add_one (fun _ _ ↦ Nat.zero_le _)).trans ?_
  calc ∏ i ∈ Finset.range (2 * ℓ), (kaufmanBlockSeq b (i + 1) + 1)
      ≤ ∏ _i ∈ Finset.range (2 * ℓ), (4 * ℓ + 1) :=
        Finset.prod_le_prod fun i _ ↦ Nat.add_le_add_right (kaufmanBlockSeq_le hℓ b (i + 1)) 1
    _ = (4 * ℓ + 1) ^ (2 * ℓ) := by simp

/-- Quadratic continuant weight `(q_{2 ℓ}(b) : ℝ) ^ (-2)` of `b : CFBlock ℓ`. -/
noncomputable def kaufmanBlockWeight {ℓ : ℕ} (b : CFBlock ℓ) : ℝ :=
  ((kaufmanBlockDen b : ℝ) ^ 2)⁻¹

theorem kaufmanBlockWeight_def {ℓ : ℕ} (b : CFBlock ℓ) :
    kaufmanBlockWeight b = ((kaufmanBlockDen b : ℝ) ^ 2)⁻¹ := by rfl

@[simp, grind =]
theorem kaufmanBlockWeight_apply {ℓ : ℕ} (b : CFBlock ℓ) :
    kaufmanBlockWeight b = ((cfDenSeq (kaufmanBlockSeq b) (2 * ℓ) : ℝ) ^ 2)⁻¹ := by rfl

theorem kaufmanBlockWeight_pos {ℓ : ℕ} (b : CFBlock ℓ) : 0 < kaufmanBlockWeight b := by
  rw [kaufmanBlockWeight_def]
  have hq : (0 : ℝ) < kaufmanBlockDen b := Nat.cast_pos.mpr (kaufmanBlockDen_pos b)
  positivity

/-- Partition function `∑ b : CFBlock ℓ, kaufmanBlockWeight b`. -/
noncomputable def kaufmanPartitionFn (ℓ : ℕ) : ℝ :=
  ∑ b : CFBlock ℓ, kaufmanBlockWeight b

theorem kaufmanPartitionFn_def (ℓ : ℕ) :
    kaufmanPartitionFn ℓ = ∑ b : CFBlock ℓ, kaufmanBlockWeight b := by rfl

theorem kaufmanPartitionFn_pos (ℓ : ℕ) : 0 < kaufmanPartitionFn ℓ :=
  Finset.sum_pos (fun b _ ↦ kaufmanBlockWeight_pos b) Finset.univ_nonempty

private lemma toReal_volume_cylinder_le_blockWeight {ℓ : ℕ} (b : CFBlock ℓ) :
    (volume (GenContFract.cylinder (kaufmanBlockSeq b) (2 * ℓ))).toReal ≤
      kaufmanBlockWeight b := by
  have ha : ∀ j, 1 ≤ j → j ≤ 2 * ℓ → 1 ≤ kaufmanBlockSeq b j :=
    fun _ hj _ ↦ kaufmanBlockSeq_one_le b hj
  rw [toReal_volume_cylinder ha, kaufmanBlockWeight_def, kaufmanBlockDen_def, one_div]
  have hq : (0 : ℝ) < cfDenSeq (kaufmanBlockSeq b) (2 * ℓ) :=
    Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have : (0 : ℝ) ≤ cfDenPrev (kaufmanBlockSeq b) (2 * ℓ) := Nat.cast_nonneg _
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma sum_children_volume_cylinder_ge {a : ℕ → ℕ} {k M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hM : 1 ≤ M) :
    ((M : ℝ) / ((M : ℝ) + 2)) * (volume (GenContFract.cylinder a k)).toReal ≤
      ∑ m ∈ Finset.Icc 1 M,
        (volume (GenContFract.cylinder (Function.update a (k + 1) m) (k + 1))).toReal := by
  let S : Set ℝ := ⋃ m ∈ Finset.Icc 1 M,
    GenContFract.cylinder (Function.update a (k + 1) m) (k + 1)
  let T : Set ℝ := cylinderTailUnion a k (M + 1)
  have hT_meas : MeasurableSet T := measurableSet_cylinderTailUnion a k (M + 1)
  have hdisj_ST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro x hxS hxT
    rw [Set.mem_iUnion₂] at hxS
    obtain ⟨m₁, hm₁, hxm₁⟩ := hxS
    dsimp only [T] at hxT
    rw [cylinderTailUnion_def, Set.mem_iUnion₂] at hxT
    obtain ⟨m₂, hm₂, hxm₂⟩ := hxT
    have hm₁_b : 1 ≤ m₁ ∧ m₁ ≤ M := Finset.mem_Icc.mp hm₁
    have hdisj := pairwise_disjoint_cylinder_update ha hm₁_b.1 (by omega : 1 ≤ m₂) (by omega)
    exact Set.disjoint_left.mp hdisj hxm₁ hxm₂
  have hunion : S ∪ T = cylinderTailUnion a k 1 := by
    ext x
    simp only [S, T, cylinderTailUnion_def, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc,
      exists_prop]
    constructor
    · rintro (⟨m, ⟨h1, _⟩, hx⟩ | ⟨m, hm, hx⟩)
      · exact ⟨m, h1, hx⟩
      · exact ⟨m, by omega, hx⟩
    · rintro ⟨m, h1, hx⟩
      by_cases hm : m ≤ M
      · exact Or.inl ⟨m, ⟨h1, hm⟩, hx⟩
      · exact Or.inr ⟨m, by omega, hx⟩
  have hfin_cyl : volume (GenContFract.cylinder a k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono ((cylinder_subset_closedCylinder a k).trans
        (closedCylinder_subset_Icc_zero_one ha)))
  have hvol_eq : volume S + volume T = volume (GenContFract.cylinder a k) := by
    rw [← measure_union hdisj_ST hT_meas, hunion, volume_cylinderTailUnion_one ha]
  have hfin_S : volume S ≠ ⊤ := fun htop ↦ hfin_cyl (by simp [← hvol_eq, htop])
  have hfin_T : volume T ≠ ⊤ := fun htop ↦ hfin_cyl (by simp [← hvol_eq, htop])
  have htoReal_add : (volume S).toReal + (volume T).toReal =
      (volume (GenContFract.cylinder a k)).toReal := by
    rw [← ENNReal.toReal_add hfin_S hfin_T, hvol_eq]
  have hS_sum : (volume S).toReal = ∑ m ∈ Finset.Icc 1 M,
      (volume (GenContFract.cylinder (Function.update a (k + 1) m) (k + 1))).toReal := by
    have hpdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint
        (fun m ↦ GenContFract.cylinder (Function.update a (k + 1) m) (k + 1)) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦ pairwise_disjoint_cylinder_update ha
        (Finset.mem_Icc.mp hm₁).1 (Finset.mem_Icc.mp hm₂).1 hne
    dsimp only [S]
    rw [measure_biUnion_finset hpdisj (fun _ _ ↦ measurableSet_cylinder _ _),
      ENNReal.toReal_sum]
    intro m hm
    refine ne_top_of_le_ne_top hfin_S (measure_mono ?_)
    exact subset_biUnion_of_mem (u := fun m ↦
      GenContFract.cylinder (Function.update a (k + 1) m) (k + 1)) hm
  have hT_le : (volume T).toReal ≤
      (2 / ((M : ℝ) + 2)) * (volume (GenContFract.cylinder a k)).toReal := by
    dsimp only [T]
    rw [toReal_volume_cylinderTailUnion_eq_mul ha (by omega : 1 ≤ M + 1)]
    have htb := (tail_ratio_bounds ha (M := M + 1) (by omega)).2
    have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by push_cast; ring
    rw [hcast] at htb
    exact mul_le_mul_of_nonneg_right htb ENNReal.toReal_nonneg
  rw [← hS_sum]
  have hlin : (volume S).toReal =
      (volume (GenContFract.cylinder a k)).toReal - (volume T).toReal := by linarith
  rw [hlin]
  have hcoef : 1 - 2 / ((M : ℝ) + 2) = (M : ℝ) / ((M : ℝ) + 2) := by
    have : (0 : ℝ) < (M : ℝ) + 2 := by positivity
    field_simp; ring
  nlinarith [ENNReal.toReal_nonneg (a := volume (GenContFract.cylinder a k))]

private def listSeq (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => l.getD j 2

private def prefixListSet (M : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[2]}
  | k + 1 => (prefixListSet M k).biUnion fun l ↦
      (Finset.Icc 1 M).image fun m ↦ l ++ [m]

private lemma prefixListSet_prop {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, ∀ l ∈ prefixListSet M k,
      l.length = k + 1 ∧ listSeq l 1 = 2 ∧
        ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ listSeq l j ∧ listSeq l j ≤ M
  | 0, l, hl => by
    rw [prefixListSet, Finset.mem_singleton] at hl
    subst hl
    exact ⟨rfl, rfl, fun j hj1 hj2 ↦ by
      have : j = 1 := by omega
      subst this
      exact ⟨by decide, hM⟩⟩
  | k + 1, l', hl' => by
    rw [prefixListSet, Finset.mem_biUnion] at hl'
    obtain ⟨l, hl, hm⟩ := hl'
    rw [Finset.mem_image] at hm
    obtain ⟨m, hmI, rfl⟩ := hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨hlen, hl1, hlb⟩ := prefixListSet_prop hM k l hl
    refine ⟨by simp [hlen], ?_, fun j hj1 hj2 ↦ ?_⟩
    · simp only [listSeq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [listSeq, List.getD_eq_getElem?_getD] using hl1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simp only [listSeq, List.getD_eq_getElem?_getD]
      by_cases hik : i < k + 1
      · rw [List.getElem?_append_left (by omega)]
        simpa [listSeq, List.getD_eq_getElem?_getD] using hlb (i + 1) (by omega) (by omega)
      · have hi_eq : i = k + 1 := by omega
        subst hi_eq
        rw [List.getElem?_append_right (by omega)]
        simp [hlen, hm1, hmM]

private lemma sum_prefixListSet_volume_ge {M : ℕ} (hM : 2 ≤ M) :
    ∀ k : ℕ, (1 / 6 : ℝ) * ((M : ℝ) / ((M : ℝ) + 2)) ^ k ≤
      ∑ l ∈ prefixListSet M k, (volume (GenContFract.cylinder (listSeq l) (k + 1))).toReal
  | 0 => by
    rw [prefixListSet, Finset.sum_singleton, pow_zero, mul_one]
    have ha : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ listSeq [2] j := fun j hj1 hj2 ↦ by
      have : j = 1 := by omega
      subst this; decide
    rw [toReal_volume_cylinder ha]
    simp only [cfDenSeq_one, cfDenPrev_one, listSeq]
    norm_num
  | k + 1 => by
    have ih := sum_prefixListSet_volume_ge hM k
    rw [prefixListSet, Finset.sum_biUnion]
    · calc (1 / 6 : ℝ) * ((M : ℝ) / ((M : ℝ) + 2)) ^ (k + 1)
          = ((M : ℝ) / ((M : ℝ) + 2)) * ((1 / 6 : ℝ) * ((M : ℝ) / ((M : ℝ) + 2)) ^ k) := by ring
        _ ≤ ((M : ℝ) / ((M : ℝ) + 2)) *
              ∑ l ∈ prefixListSet M k,
                (volume (GenContFract.cylinder (listSeq l) (k + 1))).toReal :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ∑ l ∈ prefixListSet M k,
              ((M : ℝ) / ((M : ℝ) + 2)) *
                (volume (GenContFract.cylinder (listSeq l) (k + 1))).toReal :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ l ∈ prefixListSet M k,
              ∑ b ∈ (Finset.Icc 1 M).image (fun m ↦ l ++ [m]),
                (volume (GenContFract.cylinder (listSeq b) (k + 2))).toReal := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            obtain ⟨hlen, _, hlb⟩ := prefixListSet_prop hM k l hl
            have ha_pos : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ listSeq l j :=
              fun j hj1 hj2 ↦ (hlb j hj1 hj2).1
            have hstep := sum_children_volume_cylinder_ge ha_pos (by omega : 1 ≤ M)
            rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ by simpa using h)]
            refine hstep.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
            congr 2
            refine cylinder_congr fun j hj1 hj2 ↦ ?_
            obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
            by_cases hik : i < k + 1
            · rw [Function.update_of_ne (by omega)]
              simp only [listSeq, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by omega)]
            · have hi_eq : i = k + 1 := by omega
              subst hi_eq
              simp [listSeq, List.getD_eq_getElem?_getD, hlen]
    · intro l₁ _ l₂ _ hne
      change Disjoint ((Finset.Icc 1 M).image fun m ↦ l₁ ++ [m])
        ((Finset.Icc 1 M).image fun m ↦ l₂ ++ [m])
      rw [Finset.disjoint_left]
      rintro l' hb₁ hb₂
      rw [Finset.mem_image] at hb₁ hb₂
      obtain ⟨m₁, _, rfl⟩ := hb₁
      obtain ⟨m₂, _, heq⟩ := hb₂
      exact hne (List.append_inj_left' heq.symm (by simp))

private lemma pow_ratio_ge_one_third {L : ℕ} (hL : 2 ≤ L) :
    (1 / 3 : ℝ) ≤ ((2 * L : ℝ) / ((2 * L : ℝ) + 2)) ^ (L - 2) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hbase_eq : (2 * L : ℝ) / ((2 * L : ℝ) + 2) = (1 + 1 / (L : ℝ))⁻¹ := by
    field_simp
  rw [hbase_eq, inv_pow]
  have h1 : (1 + 1 / (L : ℝ)) ^ (L - 2) ≤ Real.exp 1 := by
    calc (1 + 1 / (L : ℝ)) ^ (L - 2)
        ≤ (Real.exp (1 / (L : ℝ))) ^ (L - 2) := by
          gcongr
          linarith [Real.add_one_le_exp (1 / (L : ℝ))]
      _ = Real.exp (((L - 2 : ℕ) : ℝ) * (1 / (L : ℝ))) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_one_div, div_le_one hLpos]
          exact_mod_cast Nat.sub_le L 2
  have h3 : (1 + 1 / (L : ℝ)) ^ (L - 2) ≤ 3 := h1.trans Real.exp_one_lt_three.le
  rw [one_div]
  exact inv_anti₀ (by positivity) h3

/-- **Uniform partition-function lower bound**: for every `ℓ ≥ 2`,
`1 / 162 ≤ kaufmanPartitionFn ℓ`. -/
theorem one_div_162_le_kaufmanPartitionFn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 / 162 : ℝ) ≤ kaufmanPartitionFn ℓ := by
  set L : ℕ := 2 * ℓ
  set M : ℕ := 4 * ℓ
  have : 4 ≤ L := by omega
  have hM : 2 ≤ M := by omega
  have hM_eq : (M : ℝ) = 2 * (L : ℝ) := by simp [M, L]; ring
  have hLsub : L - 2 + 1 = L - 1 := by omega
  have hLsub2 : (L - 1) + 1 = L := by omega
  have hmaxM : max 2 (4 * ℓ) = M := by
    have : 2 ≤ 4 * ℓ := by omega
    exact max_eq_right this
  let toBlock : (l : List ℕ) → l ∈ prefixListSet M (L - 2) → CFBlock ℓ := fun l hl ↦
    ⟨fun i ↦ ⟨if i.val + 1 = L then 2 else listSeq l (i.val + 1), by
        have hiL : i.val < L := i.isLt
        split_ifs with hi
        · rw [hmaxM]; omega
        · have hb := (prefixListSet_prop hM (L - 2) l hl).2.2 (i.val + 1) (by omega) (by omega)
          rw [hmaxM]; omega⟩,
     ⟨fun i ↦ by
        have hiL : i.val < L := i.isLt
        dsimp only; split_ifs with hi
        · decide
        · exact ((prefixListSet_prop hM (L - 2) l hl).2.2 (i.val + 1) (by omega) (by omega)).1,
      fun i hi ↦ by
        dsimp only
        rw [ite_eq_right (by omega), hi]
        exact (prefixListSet_prop hM (L - 2) l hl).2.1,
      fun i hi ↦ by
        dsimp only
        rw [ite_eq_left hi]⟩⟩
  have htoBlock_digit : ∀ l (hl : l ∈ prefixListSet M (L - 2)) (i : Fin L),
      (toBlock l hl).digit i = if i.val + 1 = L then 2 else listSeq l (i.val + 1) :=
    fun _ _ _ ↦ rfl
  have htoBlock_inj : ∀ l₁ (hl₁ : l₁ ∈ prefixListSet M (L - 2))
      l₂ (hl₂ : l₂ ∈ prefixListSet M (L - 2)),
      toBlock l₁ hl₁ = toBlock l₂ hl₂ → l₁ = l₂ := fun l₁ hl₁ l₂ hl₂ heq ↦ by
    have hlen₁ := (prefixListSet_prop hM (L - 2) l₁ hl₁).1
    have hlen₂ := (prefixListSet_prop hM (L - 2) l₂ hl₂).1
    refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
    have hiL : i < L := by omega
    have hine : ¬ (i + 1 = L) := by omega
    have hd := congrArg (fun b ↦ CFBlock.digit b ⟨i, hiL⟩) heq
    rw [htoBlock_digit l₁ hl₁, htoBlock_digit l₂ hl₂] at hd
    simp only [hine, ↓reduceIte] at hd
    simpa only [listSeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.getD_some] using hd
  have hchild_le : ∀ l (hl : l ∈ prefixListSet M (L - 2)),
      (1 / 9 : ℝ) * (volume (GenContFract.cylinder (listSeq l) (L - 1))).toReal ≤
        kaufmanBlockWeight (toBlock l hl) := fun l hl ↦ by
    refine le_trans ?_ (toReal_volume_cylinder_le_blockWeight (toBlock l hl))
    let a' : ℕ → ℕ := Function.update (listSeq l) L 2
    have hcyl_eq : GenContFract.cylinder (kaufmanBlockSeq (toBlock l hl)) L =
        GenContFract.cylinder a' L := by
      refine cylinder_congr fun j hj1 hj2 ↦ ?_
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have hiL : i < L := by omega
      rw [kaufmanBlockSeq_succ_of_lt _ hiL, htoBlock_digit l hl]
      by_cases hi_last : i + 1 = L
      · simp [hi_last, a']
      · simp [hi_last, a']
    rw [hcyl_eq]
    have hmem := (prefixListSet_prop hM (L - 2) l hl).2.2
    have ha'_pos : ∀ j, 1 ≤ j → j ≤ L → 1 ≤ a' j := fun j hj1 hj2 ↦ by
      by_cases hjL : j = L
      · subst hjL; simp [a']
      · simp only [a', Function.update_of_ne hjL]
        exact (hmem j hj1 (by omega)).1
    have ha_pos : ∀ j, 1 ≤ j → j ≤ L - 1 → 1 ≤ listSeq l j :=
      fun j hj1 hj2 ↦ (hmem j hj1 (by omega)).1
    have ha'_prev : GenContFract.cylinder a' (L - 1) = GenContFract.cylinder (listSeq l) (L - 1) :=
      cylinder_congr fun j _ hj2 ↦ by
        have hjne : j ≠ L := by omega
        exact Function.update_of_ne hjne _ _
    have hrat := one_div_add_one_sq_le_diam_cylinder_succ_div (a := a') (n := L - 1)
      (by rwa [hLsub2])
    rw [hLsub2, diam_cylinder ha'_pos,
      diam_cylinder (fun j h1 h2 ↦ ha'_pos j h1 (by omega)),
      ← toReal_volume_cylinder ha'_pos,
      ← toReal_volume_cylinder (fun j h1 h2 ↦ ha'_pos j h1 (by omega)), ha'_prev] at hrat
    have ha'L : a' L = 2 := by simp [a']
    rw [ha'L] at hrat
    have hvol_pos : 0 < (volume (GenContFract.cylinder (listSeq l) (L - 1))).toReal := by
      rw [toReal_volume_cylinder ha_pos]
      have hq : (0 : ℝ) < cfDenSeq (listSeq l) (L - 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha_pos)
      have : (0 : ℝ) ≤ cfDenPrev (listSeq l) (L - 1) := Nat.cast_nonneg _
      positivity
    rw [le_div_iff₀ hvol_pos] at hrat
    linarith
  calc (1 / 162 : ℝ)
      = (1 / 9 : ℝ) * ((1 / 6 : ℝ) * (1 / 3 : ℝ)) := by norm_num
    _ ≤ (1 / 9 : ℝ) * ((1 / 6 : ℝ) * ((M : ℝ) / ((M : ℝ) + 2)) ^ (L - 2)) := by
        gcongr
        rw [hM_eq]
        exact pow_ratio_ge_one_third (by omega)
    _ ≤ (1 / 9 : ℝ) *
          ∑ l ∈ prefixListSet M (L - 2),
            (volume (GenContFract.cylinder (listSeq l) (L - 1))).toReal := by
        gcongr
        rw [← hLsub]
        exact sum_prefixListSet_volume_ge hM (L - 2)
    _ = ∑ l ∈ prefixListSet M (L - 2),
          (1 / 9 : ℝ) * (volume (GenContFract.cylinder (listSeq l) (L - 1))).toReal :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ (prefixListSet M (L - 2)).attach, kaufmanBlockWeight (toBlock l.val l.property) := by
        rw [← Finset.sum_attach (prefixListSet M (L - 2))]
        exact Finset.sum_le_sum fun l _ ↦ hchild_le l.val l.property
    _ ≤ kaufmanPartitionFn ℓ := by
        rw [kaufmanPartitionFn_def]
        let emb : {l // l ∈ prefixListSet M (L - 2)} ↪ CFBlock ℓ :=
          ⟨fun l ↦ toBlock l.val l.property, fun l₁ l₂ h ↦ Subtype.ext
              (htoBlock_inj l₁.val l₁.property l₂.val l₂.property h)⟩
        have hmap : ∑ l ∈ (prefixListSet M (L -
            2)).attach, kaufmanBlockWeight (toBlock l.val l.property) =
            ∑ b ∈ (prefixListSet M (L - 2)).attach.map emb, kaufmanBlockWeight b :=
          (Finset.sum_map (prefixListSet M (L - 2)).attach emb kaufmanBlockWeight).symm
        rw [hmap]
        exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ (kaufmanBlockWeight_pos b).le

/-! ### Product Probability Space, Evaluation Map, and Badly Approximable Support -/

/-- Probability mass function on `CFBlock ℓ` proportional to `kaufmanBlockWeight`. -/
noncomputable def kaufmanBlockPMF (ℓ : ℕ) : PMF (CFBlock ℓ) :=
  PMF.ofFintype
    (fun b ↦ ENNReal.ofReal (kaufmanBlockWeight b / kaufmanPartitionFn ℓ))
    (by
      have hZ : 0 < kaufmanPartitionFn ℓ := kaufmanPartitionFn_pos ℓ
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ div_nonneg (kaufmanBlockWeight_pos b).le hZ.le)]
      rw [← Finset.sum_div, ← kaufmanPartitionFn_def, div_self hZ.ne', ENNReal.ofReal_one])

theorem kaufmanBlockPMF_apply {ℓ : ℕ} (b : CFBlock ℓ) :
    kaufmanBlockPMF ℓ b = ENNReal.ofReal (kaufmanBlockWeight b / kaufmanPartitionFn ℓ) := by rfl

/-- Infinite product probability measure on block paths `ℕ → CFBlock ℓ`. -/
noncomputable def kaufmanPathMeasure (ℓ : ℕ) : Measure (ℕ → CFBlock ℓ) :=
  Measure.infinitePi fun _ : ℕ ↦ (kaufmanBlockPMF ℓ).toMeasure

theorem kaufmanPathMeasure_def (ℓ : ℕ) :
    kaufmanPathMeasure ℓ = Measure.infinitePi fun _ : ℕ ↦ (kaufmanBlockPMF ℓ).toMeasure := by rfl

/-- `kaufmanPathMeasure ℓ` is a probability measure. -/
instance instIsProbabilityMeasureKaufmanPathMeasure (ℓ : ℕ) :
    IsProbabilityMeasure (kaufmanPathMeasure ℓ) := by
  rw [kaufmanPathMeasure_def]
  infer_instance

/-- Flattened `1`-indexed continued-fraction digit sequence of a block path `ω : ℕ → CFBlock ℓ`. -/
def kaufmanFlattenDigits {ℓ : ℕ} (ω : ℕ → CFBlock ℓ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      if hℓ : 0 < 2 * ℓ then
        (ω (j / (2 * ℓ))).digit ⟨j % (2 * ℓ), Nat.mod_lt j hℓ⟩
      else 2

theorem kaufmanFlattenDigits_def {ℓ : ℕ} (ω : ℕ → CFBlock ℓ) (n : ℕ) :
    kaufmanFlattenDigits ω n =
      match n with
      | 0 => 0
      | j + 1 =>
          if hℓ : 0 < 2 * ℓ then
            (ω (j / (2 * ℓ))).digit ⟨j % (2 * ℓ), Nat.mod_lt j hℓ⟩
          else 2 := by
  cases n <;> rfl

@[simp, grind =]
theorem kaufmanFlattenDigits_zero {ℓ : ℕ} (ω : ℕ → CFBlock ℓ) :
    kaufmanFlattenDigits ω 0 = 0 := by rfl

@[simp, grind =]
theorem kaufmanFlattenDigits_succ {ℓ : ℕ} (ω : ℕ → CFBlock ℓ) (j : ℕ) :
    kaufmanFlattenDigits ω (j + 1) =
      if hℓ : 0 < 2 * ℓ then
        (ω (j / (2 * ℓ))).digit ⟨j % (2 * ℓ), Nat.mod_lt j hℓ⟩
      else 2 := by rfl

theorem kaufmanFlattenDigits_one_le {ℓ : ℕ} (ω : ℕ → CFBlock ℓ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ kaufmanFlattenDigits ω n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [kaufmanFlattenDigits_succ]
  split_ifs with hℓ
  · exact (ω _).one_le_digit _
  · decide

theorem kaufmanFlattenDigits_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : ℕ → CFBlock ℓ) (n : ℕ) :
    kaufmanFlattenDigits ω n ≤ 4 * ℓ := by
  cases n with
  | zero => simp
  | succ j =>
    have hpos : 0 < 2 * ℓ := by omega
    rw [kaufmanFlattenDigits_succ, dite_eq_left hpos]
    exact (ω _).digit_le hℓ _

theorem kaufmanFlattenDigits_shift {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : ℕ → CFBlock ℓ) (m : ℕ)
    {i : ℕ} (hi : 1 ≤ i) :
    kaufmanFlattenDigits ω (m * (2 * ℓ) + i) = kaufmanFlattenDigits (fun k ↦ ω (m + k)) i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hpos : 0 < 2 * ℓ := by omega
  have hadd : m * (2 * ℓ) + (j + 1) = (m * (2 * ℓ) + j) + 1 := by omega
  rw [hadd, kaufmanFlattenDigits_succ, kaufmanFlattenDigits_succ,
    dite_eq_left hpos, dite_eq_left hpos]
  have hdiv : (m * (2 * ℓ) + j) / (2 * ℓ) = m + j / (2 * ℓ) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have hmod : (m * (2 * ℓ) + j) % (2 * ℓ) = j % (2 * ℓ) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  congr 1
  · rw [hdiv]
  · exact Fin.ext hmod

/-- Infinite continued-fraction evaluation map `[0; kaufmanFlattenDigits ω]` on `ℕ → CFBlock ℓ`. -/
noncomputable def kaufmanEval (ℓ : ℕ) (ω : ℕ → CFBlock ℓ) : ℝ :=
  infEvalInt 0 (kaufmanFlattenDigits ω)

theorem kaufmanEval_def (ℓ : ℕ) (ω : ℕ → CFBlock ℓ) :
    kaufmanEval ℓ ω = infEvalInt 0 (kaufmanFlattenDigits ω) := by rfl

private lemma infEvalInt_zero_congr {a b : ℕ → ℕ} (h : ∀ i, 1 ≤ i → a i = b i) :
    infEvalInt 0 a = infEvalInt 0 b := by
  have hfin : finEvalInt 0 a = finEvalInt 0 b := funext fun n ↦ by
    rw [finEvalInt_def, finEvalInt_def]
    congr 1
    exact List.map_congr_left fun i _ ↦ h (i + 1) (by omega)
  rw [infEvalInt_def, infEvalInt_def, hfin]

theorem kaufmanEval_eq_cylinderParamEval_shift {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : ℕ → CFBlock ℓ) (m : ℕ) :
    kaufmanEval ℓ ω =
      cylinderParamEval (kaufmanFlattenDigits ω) (m * (2 * ℓ))
        (kaufmanEval ℓ (fun k ↦ ω (m + k))) := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ kaufmanFlattenDigits ω i := fun _ hi ↦ kaufmanFlattenDigits_one_le ω hi
  have ha_sh : ∀ i, 1 ≤ i → 1 ≤ kaufmanFlattenDigits (fun k ↦ ω (m + k)) i :=
    fun _ hi ↦ kaufmanFlattenDigits_one_le _ hi
  rw [kaufmanEval_def, kaufmanEval_def, infEvalInt_zero_eq_foldr ha (m * (2 * ℓ)),
    infEvalInt_zero_congr (fun i hi ↦ kaufmanFlattenDigits_shift hℓ ω m hi),
    cylinderParamEval_eq_foldr (fun j hj _ ↦ ha j hj) (infEvalInt_zero_pos ha_sh).le]

/-- `kaufmanEval ℓ` is continuous on the compact Cantor path space `ℕ → CFBlock ℓ`. -/
theorem continuous_kaufmanEval {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Continuous (kaufmanEval ℓ) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  let m : ℕ := M + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos M
  let U : Set (ℕ → CFBlock ℓ) := (Finset.range m : Set ℕ).pi fun j ↦ {ω j}
  have hU_open : IsOpen U :=
    isOpen_set_pi (Finset.range m).finite_toSet fun _ _ ↦ isOpen_discrete _
  have hωU : ω ∈ U := fun _ _ ↦ rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hωU) fun ω' hmemU ↦ ?_
  have hdig_eq : ∀ j, 1 ≤ j → j ≤ m * (2 * ℓ) →
      kaufmanFlattenDigits ω' j = kaufmanFlattenDigits ω j := fun j hj1 hj2 ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hpos : 0 < 2 * ℓ := by omega
    have hk_div : k / (2 * ℓ) < m :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    rw [kaufmanFlattenDigits_succ, kaufmanFlattenDigits_succ,
      dite_eq_left hpos, dite_eq_left hpos]
    have hω_eq : ω' (k / (2 * ℓ)) = ω (k / (2 * ℓ)) :=
      hmemU (k / (2 * ℓ)) (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_div))
    rw [hω_eq]
  have ha : ∀ i, 1 ≤ i → 1 ≤ kaufmanFlattenDigits ω i := fun _ hi ↦ kaufmanFlattenDigits_one_le ω hi
  have ha' : ∀ i, 1 ≤ i → 1 ≤ kaufmanFlattenDigits ω' i :=
    fun _ hi ↦ kaufmanFlattenDigits_one_le ω' hi
  have hx_mem : kaufmanEval ℓ ω ∈ closedCylinder (kaufmanFlattenDigits ω) (m * (2 * ℓ)) :=
    infEvalInt_zero_mem_closedCylinder ha (m * (2 * ℓ))
  have hx'_mem : kaufmanEval ℓ ω' ∈ closedCylinder (kaufmanFlattenDigits ω) (m * (2 * ℓ)) := by
    rw [← closedCylinder_congr hdig_eq]
    exact infEvalInt_zero_mem_closedCylinder ha' (m * (2 * ℓ))
  have hdist : dist (kaufmanEval ℓ ω') (kaufmanEval ℓ ω) ≤
      Metric.diam (closedCylinder (kaufmanFlattenDigits ω) (m * (2 * ℓ))) :=
    Metric.dist_le_diam_of_mem (isCompact_closedCylinder _ _).isBounded hx'_mem hx_mem
  have hqn : (m : ℝ) ≤ cfDenSeq (kaufmanFlattenDigits ω) (m * (2 * ℓ)) := by
    have h1 : m ≤ m * (2 * ℓ) := Nat.le_mul_of_pos_right m (by omega)
    have h2 : m * (2 * ℓ) ≤ cfDenSeq (kaufmanFlattenDigits ω) (m * (2 * ℓ)) :=
      le_cfDenSeq (fun j hj _ ↦ ha j hj)
    exact_mod_cast h1.trans h2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  calc dist (kaufmanEval ℓ ω') (kaufmanEval ℓ ω)
      ≤ 1 / (cfDenSeq (kaufmanFlattenDigits ω) (m * (2 * ℓ)) : ℝ) ^ 2 :=
        hdist.trans (diam_closedCylinder_le_one_div_sq (fun j hj _ ↦ ha j hj))
    _ ≤ 1 / ((M : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : ((M : ℝ) + 1) = (m : ℝ) := by simp [m]
        rw [this]
        nlinarith
    _ < ε := hM

/-- `kaufmanEval ℓ` is measurable for `ℓ ≥ 1`. -/
theorem measurable_kaufmanEval {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Measurable (kaufmanEval ℓ) :=
  (continuous_kaufmanEval hℓ).measurable

/-- Compact Cantor-like image `Set.range (kaufmanEval ℓ)` supporting `kaufmanMeasure ℓ`. -/
noncomputable def kaufmanSupport (ℓ : ℕ) : Set ℝ :=
  Set.range (kaufmanEval ℓ)

theorem kaufmanSupport_def (ℓ : ℕ) : kaufmanSupport ℓ = Set.range (kaufmanEval ℓ) := by rfl

/-- `kaufmanSupport ℓ` is compact for `ℓ ≥ 1`. -/
theorem isCompact_kaufmanSupport {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : IsCompact (kaufmanSupport ℓ) :=
  isCompact_range (continuous_kaufmanEval hℓ)

/-- `kaufmanSupport ℓ` lies inside `[0, 1] ∩ {α : ℝ | TauCeti.BadlyApproximable α}`. -/
theorem kaufmanSupport_subset_Icc_inter_badlyApproximable {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    kaufmanSupport ℓ ⊆ Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | BadlyApproximable α} := by
  rintro α ⟨ω, rfl⟩
  have ha : ∀ i, 1 ≤ i → 1 ≤ kaufmanFlattenDigits ω i := fun _ hi ↦ kaufmanFlattenDigits_one_le ω hi
  have hpos : 0 < kaufmanEval ℓ ω := infEvalInt_zero_pos ha
  have hlt1 : kaufmanEval ℓ ω < 1 := infEvalInt_zero_lt_one ha
  have hirr : Irrational (kaufmanEval ℓ ω) := irrational_infEvalInt 0 ha
  refine ⟨⟨hpos.le, hlt1.le⟩, ?_⟩
  rw [Set.mem_ofPred_eq, badlyApproximable_iff_hasBoundedPartialQuotients,
    Real.hasBoundedPartialQuotients_iff]
  refine ⟨hirr, 4 * ℓ, fun k ↦ ?_⟩
  have hnot_term : ¬ (GenContFract.of (kaufmanEval ℓ ω)).TerminatedAt k :=
    hirr.not_of_terminatedAt k
  have hget := of_partDens_get?_eq_cfDigit ⟨hpos.le, hlt1⟩ hnot_term
  have hcast := Real.cast_partialQuotient_of_not_terminatedAt hnot_term
  rw [hget, Option.getD_some] at hcast
  have hpq_eq : (kaufmanEval ℓ ω).partialQuotient k = cfDigit (kaufmanEval ℓ ω) (k + 1) :=
    Nat.cast_inj (R := ℝ).mp hcast
  rw [hpq_eq, kaufmanEval_def, cfDigit_infEvalInt_zero ha (Nat.succ_pos k)]
  exact kaufmanFlattenDigits_le hℓ ω (k + 1)

/-- Kaufman's pushforward probability measure `(kaufmanPathMeasure ℓ).map (kaufmanEval ℓ)` on
`ℝ`. -/
noncomputable def kaufmanMeasure (ℓ : ℕ) : Measure ℝ :=
  (kaufmanPathMeasure ℓ).map (kaufmanEval ℓ)

theorem kaufmanMeasure_def (ℓ : ℕ) :
    kaufmanMeasure ℓ = (kaufmanPathMeasure ℓ).map (kaufmanEval ℓ) := by rfl

/-- For `ℓ ≥ 1`, `kaufmanMeasure ℓ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_kaufmanMeasure {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsProbabilityMeasure (kaufmanMeasure ℓ) :=
  ⟨by rw [kaufmanMeasure_def, Measure.map_apply (measurable_kaufmanEval hℓ) .univ,
        Set.preimage_univ, measure_univ]⟩

/-- `kaufmanMeasure ℓ` assigns mass `0` to `(kaufmanSupport ℓ)ᶜ`. -/
theorem kaufmanMeasure_compl_kaufmanSupport {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    kaufmanMeasure ℓ (kaufmanSupport ℓ)ᶜ = 0 := by
  rw [kaufmanMeasure_def, Measure.map_apply (measurable_kaufmanEval hℓ)
    (isCompact_kaufmanSupport hℓ).isClosed.measurableSet.compl, kaufmanSupport_def]
  simp

/-- `kaufmanMeasure ℓ` assigns mass `0` to `(Set.Icc 0 1)ᶜ`. -/
theorem kaufmanMeasure_compl_Icc {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    kaufmanMeasure ℓ (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null
    (Set.compl_subset_compl.mpr fun _ hx ↦
      (kaufmanSupport_subset_Icc_inter_badlyApproximable hℓ hx).1)
    (kaufmanMeasure_compl_kaufmanSupport hℓ)

end PaperLib.DiophantineApproximation
