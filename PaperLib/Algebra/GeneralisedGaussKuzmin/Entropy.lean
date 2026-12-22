module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Levy
public import PaperLib.Algebra.GeneralisedGaussKuzmin.NakadaErgodicity
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic

import PaperLib.Algebra.ContinuedFractions.Cylinders
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.FiniteFactorEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rohlin and Nakada Entropy Formulas for Continued-Fraction Dynamics

This module establishes **Rohlin's entropy formula** (1961) for the classical Gauss
continued-fraction system `(GenContFract.gaussMap, GenContFract.gaussMeasure)` and **Nakada's
natural extension** (1981) `(GenContFract.nakadaMap, GenContFract.nakadaMeasure)` under standard
Lean axioms:

- **Truncated-partition lower bound**: for each `M ≥ 1`, conditioning the finite digit partition
  `{A_1, …, A_M, R_M}` (`A_d = (1 / (d + 1), 1 / d]`) against any pullback partition
  `R.preimage gaussMap` via inverse-branch Jacobians and Jensen's inequality for `Real.negMulLog`,
  iterating along `Finpartition.dynamicalRefinement`, and letting `M → ∞` against
  `GenContFract.integral_log_gaussMeasure` yields
  `ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) ≤ kolmogorovSinaiEntropy gaussMap gaussMeasure`.
- **Factor monotonicity**: `Prod.fst` semiconjugates `(nakadaMap, nakadaMeasure)` onto
  `(gaussMap, gaussMeasure)`, giving
  `kolmogorovSinaiEntropy gaussMap gaussMeasure ≤ kolmogorovSinaiEntropy nakadaMap nakadaMeasure`.
- **Katok cover upper bound**: restricting `(nakadaMap, nakadaMeasure)` to the full-measure
  invariant compact metric square `[0, 1] × [0, 1]` and combining Katok's upper scale entropy
  formula (`δ = 1 / 2`) with Egorov's theorem for `ae_tendsto_log_cfDenSeq_div_gaussMeasure`,
  disjoint open cylinder volume bounds, and contraction along inverse Möbius branches yields
  `kolmogorovSinaiEntropy nakadaMap nakadaMeasure ≤`
  `ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2))`.
- **Consequences and witnesses**: exact entropies of `gaussMap`, `nakadaMap`, and `nakadaInvMap`,
  metric-entropy forms of Lévy's First and Second Theorems, numerical brackets `2 < h < 3`,
  iterate scaling `h(T^2) = h(T̂^2) = π^2 / (3 log 2)`, and non-existence of one-sided generating
  partitions of cardinality at most `7`.

## Main declarations

- `GenContFract.kolmogorovSinaiEntropy_gaussMap`,
  `GenContFract.kolmogorovSinaiEntropy_gaussMap_toReal`: Rohlin's formula
  `h_{gaussMeasure}(gaussMap) = π^2 / (6 * log 2)`.
- `GenContFract.kolmogorovSinaiEntropy_nakadaMap`,
  `GenContFract.kolmogorovSinaiEntropy_nakadaMap_toReal`,
  `GenContFract.kolmogorovSinaiEntropy_nakadaInvMap`,
  `GenContFract.kolmogorovSinaiEntropy_nakadaInvMap_toReal`: Kolmogorov–Sinai entropy of Nakada's
  planar natural extension and its symmetric inverse map.
- `GenContFract.ae_tendsto_log_cfDenSeq_div_eq_half_entropy`,
  `GenContFract.ae_tendsto_log_abs_sub_convergent_div_eq_neg_entropy`: Lévy's asymptotic laws for
  continued-fraction denominators and convergent errors expressed via metric entropy.
- `GenContFract.gaussMap_entropy_bounds_witness`,
  `GenContFract.nakadaMap_iterate_entropy_witness`,
  `GenContFract.not_isOneSidedGenerator_gaussMap_of_card_le_seven`: numerical brackets, Abramov
  iterate witnesses, and small-alphabet generator obstruction.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Dynamics ExpGrowth Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### Step 1: Truncated-Partition Conditional Entropy Lower Bound -/

section LowerBound

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    rw [← h12, disjoint_self, Set.bot_eq_empty] at hd
    exact h₁.2 hd
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

private lemma sum_parts_inf_eq {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← Finset.sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma sum_parts_preimage_eq {X Y M : Type*} [AddCommMonoid M]
    (R : Finpartition (Set.univ : Set Y)) (f : X → Y) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (R.preimage f).parts, g B = ∑ C ∈ R.parts, g (f ⁻¹' C) :=
  sum_erase_empty_image R.parts (f ⁻¹' ·)
    (fun _ h₁ _ h₂ hne ↦ (R.disjoint h₁ h₂ hne).preimage f) g hg

private noncomputable def gaussDigitCell (d : ℕ) : Set ℝ :=
  Set.Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ))

private lemma measurableSet_gaussDigitCell (d : ℕ) : MeasurableSet (gaussDigitCell d) :=
  measurableSet_Ioc

private lemma gaussDigitCell_subset_Ioc {d M : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    gaussDigitCell d ⊆ Set.Ioc (1 / ((M : ℝ) + 1)) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hdM 1)) hx.1,
    hx.2.trans ((div_le_one (Nat.cast_pos.mpr hd1)).mpr (by exact_mod_cast hd1))⟩

private lemma gaussDigitCell_subset_Icc {d : ℕ} (hd1 : 1 ≤ d) :
    gaussDigitCell d ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨le_trans (by positivity) (gaussDigitCell_subset_Ioc hd1 le_rfl hx).1.le,
    (gaussDigitCell_subset_Ioc hd1 le_rfl hx).2⟩

private lemma pairwiseDisjoint_gaussDigitCell :
    (Set.Ici (1 : ℕ)).PairwiseDisjoint gaussDigitCell := fun d₁ hd₁ d₂ hd₂ hne ↦ by
  have aux : ∀ a b : ℕ, 1 ≤ a → a < b → Disjoint (gaussDigitCell a) (gaussDigitCell b) :=
    fun a b _ hab ↦ Set.disjoint_left.mpr fun _ hxa hxb ↦ by
      have := one_div_le_one_div_of_le (a := (a : ℝ) + 1) (b := (b : ℝ)) (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt hab)
      linarith [hxa.1, hxb.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux d₁ d₂ hd₁ hlt
  · exact (aux d₂ d₁ hd₂ hgt).symm

private lemma biUnion_gaussDigitCell {M : ℕ} (hM : 1 ≤ M) :
    (⋃ d ∈ Finset.Icc 1 M, gaussDigitCell d) = Set.Ioc (1 / ((M : ℝ) + 1)) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  induction k with
  | zero => simp [gaussDigitCell]
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.set_biUnion_insert, ih (by omega), gaussDigitCell]
    have h1 : (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k + 1 + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
    rw [h2]
    exact Set.Ioc_union_Ioc_eq_Ioc (h2 ▸ h1) ((div_le_one (by positivity)).mpr (by linarith))

private noncomputable def gaussTruncPart (M d : ℕ) : Set ℝ :=
  if d = 0 then (Set.Ioc (1 / ((M : ℝ) + 1)) 1)ᶜ else gaussDigitCell d

private lemma pairwiseDisjoint_gaussTruncPart {M : ℕ} :
    (↑(Finset.range (M + 1)) : Set ℕ).PairwiseDisjoint (gaussTruncPart M) :=
  fun i hi j hj hij ↦ by
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change Disjoint (gaussTruncPart M i) (gaussTruncPart M j)
    rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd rfl hij
    · simp only [gaussTruncPart, ↓reduceIte, hj0]
      exact disjoint_compl_left.mono_right (gaussDigitCell_subset_Ioc (by omega) hj')
    · simp only [gaussTruncPart, hi0, ↓reduceIte]
      exact disjoint_compl_right.mono_left (gaussDigitCell_subset_Ioc (by omega) hi')
    · simp only [gaussTruncPart, hi0, hj0, ↓reduceIte]
      exact pairwiseDisjoint_gaussDigitCell
        (Set.mem_Ici.mpr (Nat.pos_of_ne_zero hi0))
        (Set.mem_Ici.mpr (Nat.pos_of_ne_zero hj0)) hij

private lemma range_succ_eq_insert_Icc (M : ℕ) :
    Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
  ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private noncomputable def gaussTruncPartition (M : ℕ) (hM : 1 ≤ M) :
    Finpartition (Set.univ : Set ℝ) :=
  Finpartition.ofErase ((Finset.range (M + 1)).image (gaussTruncPart M))
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact pairwiseDisjoint_gaussTruncPart hi hj fun h ↦ huv (congrArg _ h))
    (by
      rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Set.sUnion_image,
        range_succ_eq_insert_Icc, Finset.coe_insert, Set.biUnion_insert]
      have hcongr : (⋃ d ∈ Finset.Icc 1 M, gaussTruncPart M d) =
          ⋃ d ∈ Finset.Icc 1 M, gaussDigitCell d :=
        Set.iUnion₂_congr fun d hd ↦ by
          have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          simp only [gaussTruncPart, hd0, ↓reduceIte]
      change gaussTruncPart M 0 ∪ (⋃ d ∈ Finset.Icc 1 M, gaussTruncPart M d) = Set.univ
      rw [hcongr, biUnion_gaussDigitCell hM]
      simp only [gaussTruncPart, ↓reduceIte, compl_union_self])

private lemma measurableSet_gaussTruncPartition {M : ℕ} (hM : 1 ≤ M) {A : Set ℝ}
    (hA : A ∈ (gaussTruncPartition M hM).parts) : MeasurableSet A := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
  unfold gaussTruncPart; split_ifs
  · exact measurableSet_Ioc.compl
  · exact measurableSet_gaussDigitCell d

private lemma sum_parts_gaussTruncPartition {M : ℕ} (hM : 1 ≤ M) (g : Set ℝ → ℝ) (hg0 : g ∅ = 0) :
    ∑ A ∈ (gaussTruncPartition M hM).parts, g A =
      g (gaussTruncPart M 0) + ∑ d ∈ Finset.Icc 1 M, g (gaussDigitCell d) := by
  change ∑ A ∈ (((Finset.range (M + 1)).image (gaussTruncPart M)).erase ∅), g A = _
  rw [sum_erase_empty_image _ _ pairwiseDisjoint_gaussTruncPart g hg0, range_succ_eq_insert_Icc,
    Finset.sum_insert (by simp)]
  refine congrArg (g (gaussTruncPart M 0) + ·) (Finset.sum_congr rfl fun d hd ↦ ?_)
  have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
  simp only [gaussTruncPart, hd0, ↓reduceIte]

private noncomputable def gaussBranchProb (d : ℕ) (y : ℝ) : ℝ :=
  if y ∈ Set.Icc (0 : ℝ) 1 then (1 + y) / (((d : ℝ) + y) * ((d : ℝ) + 1 + y)) else 0

private lemma gaussBranchProb_nonneg (d : ℕ) (y : ℝ) : 0 ≤ gaussBranchProb d y := by
  unfold gaussBranchProb; split_ifs with hy
  · have := hy.1; positivity
  · exact le_rfl

private lemma gaussBranchProb_le_one {d : ℕ} (hd : 1 ≤ d) (y : ℝ) : gaussBranchProb d y ≤ 1 := by
  unfold gaussBranchProb; split_ifs with hy
  · have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [div_le_one (by nlinarith [hy.1])]; nlinarith [hy.1]
  · norm_num

private lemma measurable_gaussBranchProb (d : ℕ) : Measurable (gaussBranchProb d) := by
  unfold gaussBranchProb
  exact Measurable.ite measurableSet_Icc ((measurable_const.add measurable_id).div
    ((measurable_const.add measurable_id).mul (measurable_const.add measurable_id)))
    measurable_const

private lemma integrable_gaussBranchProb {d : ℕ} (hd : 1 ≤ d) :
    Integrable (gaussBranchProb d) gaussMeasure :=
  Integrable.of_bound (measurable_gaussBranchProb d).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussBranchProb_nonneg d y)]
      exact gaussBranchProb_le_one hd y)

private lemma integrable_negMulLog_gaussBranchProb {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun y ↦ Real.negMulLog (gaussBranchProb d y)) gaussMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) Real.continuous_negMulLog.continuousOn
  exact Integrable.of_bound
    (Real.continuous_negMulLog.measurable.comp (measurable_gaussBranchProb d)).aestronglyMeasurable
    C (Eventually.of_forall fun y ↦
      hC (gaussBranchProb d y) ⟨gaussBranchProb_nonneg d y, gaussBranchProb_le_one hd y⟩)

private lemma gaussMeasure_Ioo_compl : gaussMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ ({0} ∪ {1}) := fun y hy ↦ by
    by_cases hIcc : y ∈ Set.Icc (0 : ℝ) 1
    · right
      rcases eq_or_lt_of_le hIcc.1 with rfl | hy0; · exact Or.inl rfl
      rcases eq_or_lt_of_le hIcc.2 with rfl | hy1; · exact Or.inr rfl
      exact absurd ⟨hy0, hy1⟩ hy
    · exact Or.inl hIcc
  exact measure_mono_null hsub (measure_union_null gaussMeasure_compl_Icc
    (measure_union_null (gaussMeasure_singleton 0) (gaussMeasure_singleton 1)))

private lemma ae_mem_Ioo_gaussMeasure : ∀ᵐ y ∂gaussMeasure, y ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_iff.mpr gaussMeasure_Ioo_compl

private lemma setIntegral_gaussDigitCell_gaussMeasure {d : ℕ} (hd : 1 ≤ d) (g : ℝ → ℝ) :
    ∫ x in gaussDigitCell d, g x ∂gaussMeasure =
      ∫ y, g (1 / ((d : ℝ) + y)) * gaussBranchProb d y ∂gaussMeasure := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlhs : ∫ x in gaussDigitCell d, g x ∂gaussMeasure =
      ∫ x in Set.Ioo (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)), g x * gaussDensity x := by
    rw [gaussMeasure_def, setIntegral_genGaussMeasure_real zero_lt_one
      (measurableSet_gaussDigitCell d) g, Set.inter_eq_left.mpr (gaussDigitCell_subset_Icc hd)]
    simp only [gaussDigitCell, gaussDensity_def]
    exact MeasureTheory.integral_Ioc_eq_integral_Ioo
  have himg : genGaussBranch (1 : ℝ) (d : ℝ) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) := image_genGaussBranch_Ioo zero_lt_one hd_pos
  have hinj : Set.InjOn (genGaussBranch (1 : ℝ) (d : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    ((strictAntiOn_genGaussBranch zero_lt_one hd_pos).mono Ioo_subset_Icc_self).injOn
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (genGaussBranch (1 : ℝ) (d : ℝ))
      (-(1 / ((d : ℝ) + y) ^ 2)) (Set.Ioo (0 : ℝ) 1) y := fun y hy ↦ by
    have hden : (d : ℝ) + y ≠ 0 := by linarith [hy.1]
    convert (((hasDerivAt_id' y).const_add (d : ℝ)).inv hden).hasDerivWithinAt using 1
    · ext t; simp [genGaussBranch_def, one_div]
    · ring
  have heq_on : Set.EqOn
      (fun y ↦ |-(1 / ((d : ℝ) + y) ^ 2)| •
        (g (genGaussBranch (1 : ℝ) (d : ℝ) y) * gaussDensity (genGaussBranch (1 : ℝ) (d : ℝ) y)))
      (fun y ↦ (g (1 / ((d : ℝ) + y)) * gaussBranchProb d y) * gaussDensity y)
      (Set.Ioo (0 : ℝ) 1) := fun y hy ↦ by
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hdy : 0 < (d : ℝ) + y := by linarith [hy.1]
    have hdy1 : 0 < (d : ℝ) + 1 + y := by linarith [hy.1]
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    dsimp only
    simp only [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / ((d : ℝ) + y) ^ 2),
      genGaussBranch_def, gaussBranchProb, hy_mem, ↓reduceIte, gaussDensity_eq_one_div]
    field_simp [hdy.ne', hdy1.ne', hy1.ne', hlog2]; ring
  rw [hlhs, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioo heq_on, setIntegral_congr_set Ioo_ae_eq_Icc,
    ← integral_gaussMeasure_real]

private lemma gaussMeasure_real_cell_inter_preimage {d : ℕ} (hd : 1 ≤ d) {C : Set ℝ}
    (hC : MeasurableSet C) :
    gaussMeasure.real (gaussDigitCell d ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) =
      ∫ y in C, gaussBranchProb d y ∂gaussMeasure := by
  have h1 := setIntegral_gaussDigitCell_gaussMeasure hd
    (fun x ↦ C.indicator (fun _ ↦ (1 : ℝ)) (gaussMap x))
  have hlhs : ∫ x in gaussDigitCell d, C.indicator (fun _ ↦ (1 : ℝ)) (gaussMap x) ∂gaussMeasure =
      gaussMeasure.real (gaussDigitCell d ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) := by
    change ∫ x in gaussDigitCell d,
      ((gaussMap : ℝ → ℝ) ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) x ∂gaussMeasure = _
    rw [setIntegral_indicator (measurePreserving_gaussMap.measurable hC), Set.inter_comm,
      setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : ∫ y, C.indicator (fun _ ↦ (1 : ℝ)) (gaussMap (1 / ((d : ℝ) + y))) *
      gaussBranchProb d y ∂gaussMeasure = ∫ y in C, gaussBranchProb d y ∂gaussMeasure := by
    rw [← integral_indicator hC]; refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
    have hgm : gaussMap (1 / ((d : ℝ) + y)) = y := by
      simpa [gaussBranch_def, genGaussBranch_def, Int.cast_natCast] using
        gaussMap_gaussBranch (d : ℤ) hy.1.le hy.2
    rw [hgm]; by_cases hyC : y ∈ C <;> simp [hyC]
  linarith

private lemma integral_negMulLog_gaussBranchProb_eq {d : ℕ} (hd : 1 ≤ d) :
    ∫ y, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure =
      ∫ x in gaussDigitCell d,
        (-2 * Real.log x + Real.log (1 + x) - Real.log (1 + gaussMap x)) ∂gaussMeasure := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (gaussBranchProb d (gaussMap x))
  have hcov := setIntegral_gaussDigitCell_gaussMeasure hd g
  have hrhs : ∫ y, g (1 / ((d : ℝ) + y)) * gaussBranchProb d y ∂gaussMeasure =
      ∫ y, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
    have hgm : gaussMap (1 / ((d : ℝ) + y)) = y := by
      simpa [gaussBranch_def, genGaussBranch_def, Int.cast_natCast] using
        gaussMap_gaussBranch (d : ℤ) hy.1.le hy.2
    simp only [g, hgm, Real.negMulLog]; ring
  rw [← hrhs, ← hcov]
  have hae_cell : (Set.Ioo (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) : Set ℝ) =ᵐ[gaussMeasure]
      gaussDigitCell d := by
    have hdiff : gaussDigitCell d \ Set.Ioo (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) ⊆ {1 / (d : ℝ)} :=
      fun x ⟨hx1, hx2⟩ ↦ by
        rcases eq_or_lt_of_le hx1.2 with rfl | hlt; · rfl
        exact absurd ⟨hx1.1, hlt⟩ hx2
    exact ae_eq_set.mpr
      ⟨by dsimp only [gaussDigitCell]
          rw [Set.sdiff_eq_empty.mpr Ioo_subset_Ioc_self, measure_empty],
       measure_mono_null hdiff (gaussMeasure_singleton _)⟩
  rw [← setIntegral_congr_set hae_cell, ← setIntegral_congr_set hae_cell]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx_pos : 0 < x := lt_trans (by positivity) hx.1
  have h1x_pos : 0 < 1 + x := by linarith
  have hgm_eq : gaussMap x = 1 / x - (d : ℝ) := by
    have h := (genGaussMap_eq_on_Ioo (α := (1 : ℝ)) zero_lt_one (k := (d : ℤ))
      (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) (by simpa [Int.cast_natCast] using hx)).2
    simpa [gaussMap_def, Int.cast_natCast] using h
  have hgm_mem : gaussMap x ∈ Set.Icc (0 : ℝ) 1 := Ico_subset_Icc_self (gaussMap_mem_Ico x)
  have h1gm_pos : 0 < 1 + gaussMap x := by linarith [hgm_mem.1]
  have hp_eq : gaussBranchProb d (gaussMap x) = x ^ 2 * (1 + gaussMap x) / (1 + x) := by
    simp only [gaussBranchProb, hgm_mem, ↓reduceIte]
    have hd_gm : (d : ℝ) + gaussMap x = 1 / x := by linarith
    have hd1_gm : (d : ℝ) + 1 + gaussMap x = (1 + x) / x := by
      rw [show (d : ℝ) + 1 + gaussMap x = ((d : ℝ) + gaussMap x) + 1 by ring, hd_gm]
      field_simp [hx_pos.ne']
    rw [hd_gm, hd1_gm]; field_simp [hx_pos.ne', h1x_pos.ne']
  dsimp only [g]
  rw [hp_eq, Real.log_div (mul_pos (sq_pos_of_pos hx_pos) h1gm_pos).ne' h1x_pos.ne',
    Real.log_mul (sq_pos_of_pos hx_pos).ne' h1gm_pos.ne', Real.log_pow]
  push_cast; ring

private lemma sum_measureReal_inter_parts_eq {P : Finpartition (Set.univ : Set ℝ)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, gaussMeasure.real (A ∩ B) = gaussMeasure.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := gaussMeasure) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private lemma condPartitionEntropy_gaussTruncPartition_ge {M : ℕ} (hM : 1 ≤ M)
    {R : Finpartition (Set.univ : Set ℝ)} (hR : ∀ C ∈ R.parts, MeasurableSet C) :
    (∑ d ∈ Finset.Icc 1 M, ∫ x in gaussDigitCell d,
        (-2 * Real.log x + Real.log (1 + x) - Real.log (1 + gaussMap x)) ∂gaussMeasure) ≤
      condPartitionEntropy gaussMeasure (gaussTruncPartition M hM)
        (R.preimage (gaussMap : ℝ → ℝ)) := by
  let P := gaussTruncPartition M hM
  let Q := R.preimage (gaussMap : ℝ → ℝ)
  have hP : ∀ A ∈ P.parts, MeasurableSet A := fun _ ↦ measurableSet_gaussTruncPartition hM
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf_eq P Q _ (by simp), Finset.sum_comm,
    sum_parts_preimage_eq R (gaussMap : ℝ → ℝ)
      (fun B ↦ ∑ A ∈ P.parts, Real.negMulLog (gaussMeasure.real (A ∩ B))) (by simp),
    sum_parts_preimage_eq R (gaussMap : ℝ → ℝ) _ (by simp), ← Finset.sum_sub_distrib]
  have hC_bound : ∀ C ∈ R.parts,
      (∑ d ∈ Finset.Icc 1 M, ∫ y in C, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure) ≤
        (∑ A ∈ P.parts, Real.negMulLog (gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C))) -
          Real.negMulLog (gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C)) := fun C hC ↦ by
    have hCm : MeasurableSet C := hR C hC
    have hBm : MeasurableSet ((gaussMap : ℝ → ℝ) ⁻¹' C) :=
      measurePreserving_gaussMap.measurable hCm
    have hmp_real : gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C) = gaussMeasure.real C := by
      simp only [Measure.real, measurePreserving_gaussMap.measure_preimage hCm.nullMeasurableSet]
    by_cases hC0 : gaussMeasure C = 0
    · have hCr0 : gaussMeasure.real C = 0 := by simp [Measure.real, hC0]
      have hBr0 : gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C) = 0 := hmp_real.trans hCr0
      have hAB0 : ∀ A : Set ℝ, gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) = 0 := fun A ↦
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hBr0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun d _ ↦ by
          rw [Measure.restrict_eq_zero.mpr hC0, integral_zero_measure],
        Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero],
        hBr0, Real.negMulLog_zero, sub_zero]
    · have hCr_pos : 0 < gaussMeasure.real C :=
        ENNReal.toReal_pos hC0 (measure_ne_top gaussMeasure C)
      have hBr_ne : gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C) ≠ 0 := hmp_real ▸ hCr_pos.ne'
      have hexp : ∀ A ∈ P.parts,
          Real.negMulLog (gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C)) =
            (gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) /
                gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C)) *
              Real.negMulLog (gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C)) +
            gaussMeasure.real C * Real.negMulLog
              (gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) / gaussMeasure.real C) :=
        fun A _ ↦ by
          conv_lhs =>
            rw [show gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) =
                gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C) *
                  (gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) /
                    gaussMeasure.real ((gaussMap : ℝ → ℝ) ⁻¹' C)) from
              (mul_div_cancel₀ _ hBr_ne).symm]
          rw [Real.negMulLog_mul, hmp_real]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts_eq hP hBm, div_self hBr_ne, one_mul, add_sub_cancel_left]
      let term : Set ℝ → ℝ := fun A ↦ gaussMeasure.real C *
        Real.negMulLog (gaussMeasure.real (A ∩ (gaussMap : ℝ → ℝ) ⁻¹' C) / gaussMeasure.real C)
      change _ ≤ ∑ A ∈ P.parts, term A
      rw [sum_parts_gaussTruncPartition hM term (by simp [term])]
      have h0_nonneg : 0 ≤ term (gaussTruncPart M 0) :=
        mul_nonneg hCr_pos.le (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg hCr_pos.le)
          ((div_le_one hCr_pos).mpr (hmp_real ▸ measureReal_mono Set.inter_subset_right)))
      refine le_trans (Finset.sum_le_sum fun d hd ↦ ?_) (le_add_of_nonneg_left h0_nonneg)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      dsimp only [term]
      rw [gaussMeasure_real_cell_inter_preimage hd1 hCm]
      have hj := Real.concaveOn_negMulLog.le_map_set_average
        Real.continuous_negMulLog.continuousOn isClosed_Ici hC0 (measure_ne_top gaussMeasure C)
        (Eventually.of_forall fun y ↦ gaussBranchProb_nonneg d y)
        (integrable_gaussBranchProb hd1).integrableOn
        (integrable_negMulLog_gaussBranchProb hd1).integrableOn
      rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, smul_eq_mul, smul_eq_mul,
        inv_mul_eq_div, inv_mul_eq_div] at hj
      exact (div_le_iff₀' hCr_pos).mp hj
  have hsum_R : ∀ d ∈ Finset.Icc 1 M,
      ∑ C ∈ R.parts, ∫ y in C, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure =
        ∫ y, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure := fun d hd ↦ by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsup : (⋃ C ∈ R.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
    rw [← integral_biUnion_finset R.parts hR (fun _ h₁ _ h₂ hne ↦ R.disjoint h₁ h₂ hne)
      (fun _ _ ↦ (integrable_negMulLog_gaussBranchProb hd1).integrableOn), hsup,
      Measure.restrict_univ]
  calc (∑ d ∈ Finset.Icc 1 M, ∫ x in gaussDigitCell d,
        (-2 * Real.log x + Real.log (1 + x) - Real.log (1 + gaussMap x)) ∂gaussMeasure)
      = ∑ d ∈ Finset.Icc 1 M, ∫ y, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure :=
        Finset.sum_congr rfl fun d hd ↦
          (integral_negMulLog_gaussBranchProb_eq (Finset.mem_Icc.mp hd).1).symm
    _ = ∑ d ∈ Finset.Icc 1 M,
          ∑ C ∈ R.parts, ∫ y in C, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure :=
        Finset.sum_congr rfl fun d hd ↦ (hsum_R d hd).symm
    _ = ∑ C ∈ R.parts,
          ∑ d ∈ Finset.Icc 1 M, ∫ y in C, Real.negMulLog (gaussBranchProb d y) ∂gaussMeasure :=
        Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hC_bound

private lemma dynamicalPartitionEntropy_gaussTruncPartition_ge {M : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ Finset.Icc 1 M, ∫ x in gaussDigitCell d,
        (-2 * Real.log x + Real.log (1 + x) - Real.log (1 + gaussMap x)) ∂gaussMeasure) ≤
      dynamicalPartitionEntropy (gaussMap : ℝ → ℝ) gaussMeasure (gaussTruncPartition M hM) := by
  let P := gaussTruncPartition M hM
  let I_M := ∑ d ∈ Finset.Icc 1 M, ∫ x in gaussDigitCell d,
    (-2 * Real.log x + Real.log (1 + x) - Real.log (1 + gaussMap x)) ∂gaussMeasure
  have hP : ∀ A ∈ P.parts, MeasurableSet A := fun _ ↦ measurableSet_gaussTruncPartition hM
  have hn_bound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * I_M ≤
      partitionEntropy gaussMeasure (P.dynamicalRefinement (gaussMap : ℝ → ℝ) n) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one, one_mul, Finpartition.dynamicalRefinement_one]
      have htop : ∀ C ∈ (⊤ : Finpartition (Set.univ : Set ℝ)).parts, MeasurableSet C :=
        fun C hC ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸ .univ
      have hc := condPartitionEntropy_gaussTruncPartition_ge hM htop
      rwa [Finpartition.preimage_top, condPartitionEntropy_def, inf_top_eq, partitionEntropy_top,
        sub_zero] at hc
    | succ k ih =>
      let R := P.dynamicalRefinement (gaussMap : ℝ → ℝ) (k + 1)
      have hR : ∀ C ∈ R.parts, MeasurableSet C := fun _ ↦
        P.measurableSet_of_mem_dynamicalRefinement hP measurePreserving_gaussMap.measurable (k + 1)
      rw [Finpartition.dynamicalRefinement_succ, partitionEntropy_inf_eq_add_condPartitionEntropy,
        measurePreserving_gaussMap.partitionEntropy_preimage hR, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      exact add_le_add (ih (Nat.succ_pos k)) (condPartitionEntropy_gaussTruncPartition_ge hM hR)
  rw [dynamicalPartitionEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact hn_bound n hn

private theorem ofReal_le_kolmogorovSinaiEntropy_gaussMap :
    ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) ≤
      kolmogorovSinaiEntropy (gaussMap : ℝ → ℝ) gaussMeasure := by
  let ψ : ℝ → ℝ := fun x ↦ -2 * Real.log x + Real.log (1 + x) - Real.log (1 + gaussMap x)
  have hlog1_cont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).log fun x hx ↦ by dsimp; linarith [hx.1]
  have hlog1_int : Integrable (fun x : ℝ ↦ Real.log (1 + x)) gaussMeasure := by
    rw [gaussMeasure_def]; exact integrable_genGaussMeasure_of_continuousOn zero_lt_one hlog1_cont
  have hlog1_meas : Measurable (fun x : ℝ ↦ Real.log (1 + x)) :=
    Real.measurable_log.comp (measurable_const.add measurable_id)
  have hlog1_gm_int : Integrable (fun x : ℝ ↦ Real.log (1 + gaussMap x)) gaussMeasure :=
    (measurePreserving_gaussMap.integrable_comp hlog1_meas.aestronglyMeasurable).mpr hlog1_int
  have hint12 : Integrable (fun x ↦ -2 * Real.log x + Real.log (1 + x)) gaussMeasure :=
    (integrable_log_gaussMeasure.const_mul (-2)).add hlog1_int
  have hψ_int : Integrable ψ gaussMeasure := hint12.sub hlog1_gm_int
  have hψ_integral : ∫ x, ψ x ∂gaussMeasure = Real.pi ^ 2 / (6 * Real.log 2) := by
    have h1 : ∫ x, (-2 * Real.log x + Real.log (1 + x)) ∂gaussMeasure =
        -2 * (∫ x, Real.log x ∂gaussMeasure) + ∫ x, Real.log (1 + x) ∂gaussMeasure := by
      rw [integral_add (integrable_log_gaussMeasure.const_mul (-2)) hlog1_int, integral_const_mul]
    have h2 : ∫ x, Real.log (1 + gaussMap x) ∂gaussMeasure =
        ∫ x, Real.log (1 + x) ∂gaussMeasure := by
      have hm := integral_map (μ := gaussMeasure) (f := fun y : ℝ ↦ Real.log (1 + y))
        measurePreserving_gaussMap.measurable.aemeasurable hlog1_meas.aestronglyMeasurable
      rw [measurePreserving_gaussMap.map_eq] at hm
      exact hm.symm
    dsimp only [ψ]
    rw [integral_sub hint12 hlog1_gm_int, h1, h2, integral_log_gaussMeasure]; ring
  let I : ℕ → ℝ := fun M ↦ ∫ x, (Set.Ioc (1 / ((M : ℝ) + 1)) 1).indicator ψ x ∂gaussMeasure
  have hI_tendsto : Tendsto I atTop (𝓝 (Real.pi ^ 2 / (6 * Real.log 2))) := by
    rw [← hψ_integral]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖)
      (fun _ ↦ hψ_int.aestronglyMeasurable.indicator measurableSet_Ioc) hψ_int.norm
      (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self ψ x) ?_
    filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
    have hlim0 : Tendsto (fun M : ℕ ↦ 1 / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hlim0).2 x hx.1] with M hM
    have hx_mem : x ∈ Set.Ioc (1 / ((M : ℝ) + 1)) 1 := ⟨hM, hx.2.le⟩
    exact (Set.indicator_of_mem hx_mem ψ).symm
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hI_tendsto) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hsum_eq : I M = ∑ d ∈ Finset.Icc 1 M, ∫ x in gaussDigitCell d, ψ x ∂gaussMeasure := by
    dsimp only [I]
    rw [integral_indicator measurableSet_Ioc, ← biUnion_gaussDigitCell hM,
      integral_biUnion_finset (Finset.Icc 1 M) (fun d _ ↦ measurableSet_gaussDigitCell d)
        (fun _ h₁ _ h₂ hne ↦
          pairwiseDisjoint_gaussDigitCell (Finset.mem_Icc.mp h₁).1 (Finset.mem_Icc.mp h₂).1 hne)
        (fun _ _ ↦ hψ_int.integrableOn)]
  dsimp only [Function.comp_apply]; rw [hsum_eq]
  exact (ENNReal.ofReal_le_ofReal (dynamicalPartitionEntropy_gaussTruncPartition_ge hM)).trans
    (le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set ℝ)) (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy (gaussMap : ℝ → ℝ) gaussMeasure P))
      (gaussTruncPartition M hM) (fun _ ↦ measurableSet_gaussTruncPartition hM))

end LowerBound

/-! ### Step 2: Factor Monotonicity from `gaussMap` to `nakadaMap` -/

private theorem kolmogorovSinaiEntropy_gaussMap_le_nakadaMap :
    kolmogorovSinaiEntropy (gaussMap : ℝ → ℝ) gaussMeasure ≤
      kolmogorovSinaiEntropy nakadaMap nakadaMeasure :=
  MeasurePreserving.kolmogorovSinaiEntropy_le_of_semiconj measurePreserving_gaussMap
    measurePreserving_fst_nakadaMeasure nakadaMap_fst

/-! ### Step 3: Katok Dynamical Cover Upper Bound on `[0, 1] × [0, 1]` -/

section UpperBound

private def nakadaSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma measurableSet_nakadaSquare : MeasurableSet nakadaSquare :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma nakadaMeasure_compl_nakadaSquare : nakadaMeasure nakadaSquareᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr nakadaDomain_subset_Icc_prod_Icc)
    nakadaMeasure_compl_nakadaDomain

private lemma mapsTo_nakadaMap_nakadaSquare {z : ℝ × ℝ} (hz : z ∈ nakadaSquare) :
    nakadaMap z ∈ nakadaSquare := by
  rw [nakadaMap_def]; split_ifs with hz0
  · exact hz
  · have hx_pos : 0 < z.1 := lt_of_le_of_ne hz.1.1 (Ne.symm hz0)
    have hd_ge1 : (1 : ℤ) ≤ gaussDigit z.1 := by
      rw [gaussDigit_eq_floor_inv, Int.le_floor, Int.cast_one]
      exact (one_le_inv₀ hx_pos).mpr hz.1.2
    have hd_real : (1 : ℝ) ≤ gaussDigit z.1 := by exact_mod_cast hd_ge1
    exact ⟨Ico_subset_Icc_self (gaussMap_mem_Ico z.1),
      ⟨inv_nonneg.mpr (by linarith [hz.2.1]), inv_le_one_of_one_le₀ (by linarith [hz.2.1])⟩⟩

private noncomputable def nakadaSquareMap (p : nakadaSquare) : nakadaSquare :=
  ⟨nakadaMap p.val, mapsTo_nakadaMap_nakadaSquare p.property⟩

private noncomputable def nakadaSquareMeasure : Measure nakadaSquare :=
  nakadaMeasure.comap Subtype.val

private lemma iterate_nakadaSquareMap_val (k : ℕ) (p : nakadaSquare) :
    ((nakadaSquareMap^[k] p) : ℝ × ℝ) = nakadaMap^[k] p.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg nakadaMap ih

private lemma nakadaSquareMeasure_apply (A : Set nakadaSquare) :
    nakadaSquareMeasure A = nakadaMeasure (Subtype.val '' A) :=
  (MeasurableEmbedding.subtypeVal measurableSet_nakadaSquare).comap_apply nakadaMeasure A

private lemma nakadaMeasure_inter_nakadaSquare (E : Set (ℝ × ℝ)) :
    nakadaMeasure (nakadaSquare ∩ E) = nakadaMeasure E := by
  classical
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc nakadaMeasure E ≤ nakadaMeasure (nakadaSquare ∩ E ∪ nakadaSquareᶜ) :=
        measure_mono fun z hz ↦ if hzS : z ∈ nakadaSquare then Or.inl ⟨hzS, hz⟩ else Or.inr hzS
    _ ≤ nakadaMeasure (nakadaSquare ∩ E) + nakadaMeasure nakadaSquareᶜ := measure_union_le _ _
    _ = nakadaMeasure (nakadaSquare ∩ E) := by rw [nakadaMeasure_compl_nakadaSquare, add_zero]

private lemma isProbabilityMeasure_nakadaSquareMeasure :
    IsProbabilityMeasure nakadaSquareMeasure :=
  ⟨by rw [nakadaSquareMeasure_apply, Subtype.coe_image_univ, ← Set.inter_univ nakadaSquare,
    nakadaMeasure_inter_nakadaSquare, measure_univ]⟩

private lemma ergodic_nakadaSquareMap : Ergodic nakadaSquareMap nakadaSquareMeasure := by
  have hemb := MeasurableEmbedding.subtypeVal measurableSet_nakadaSquare
  have hmeas : Measurable nakadaSquareMap :=
    (measurable_nakadaMap.comp measurable_subtypeVal).subtype_mk
  have hmp : MeasurePreserving nakadaSquareMap nakadaSquareMeasure nakadaSquareMeasure := by
    refine ⟨hmeas, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hmeas hA, nakadaSquareMeasure_apply, nakadaSquareMeasure_apply]
    have hA_img : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
    have himg : Subtype.val '' (nakadaSquareMap ⁻¹' A) =
        nakadaSquare ∩ nakadaMap ⁻¹' (Subtype.val '' A) := by
      ext z
      refine ⟨fun ⟨p, hp, hpz⟩ ↦ hpz ▸ ⟨p.property, nakadaSquareMap p, hp, rfl⟩,
        fun ⟨hzS, q, hq, hqz⟩ ↦ ⟨⟨z, hzS⟩, ?_, rfl⟩⟩
      have hEq : nakadaSquareMap ⟨z, hzS⟩ = q := Subtype.ext hqz.symm
      rwa [Set.mem_preimage, hEq]
    rw [himg, nakadaMeasure_inter_nakadaSquare,
      measurePreserving_nakadaMap.measure_preimage hA_img.nullMeasurableSet]
  refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  let B : Set (ℝ × ℝ) := Subtype.val '' A
  have hBm : MeasurableSet B := hemb.measurableSet_image.mpr hA
  have hB_inv : nakadaMap ⁻¹' B =ᵐ[nakadaMeasure] B := by
    have hfull : ∀ᵐ z ∂nakadaMeasure, z ∈ nakadaSquare :=
      ae_iff.mpr nakadaMeasure_compl_nakadaSquare
    filter_upwards [hfull] with z hzS
    refine ⟨fun ⟨q, hq, hqz⟩ ↦ ?_, fun ⟨p, hp, hpz⟩ ↦ ?_⟩
    · have hpA : (⟨z, hzS⟩ : nakadaSquare) ∈ nakadaSquareMap ⁻¹' A := by
        have hEq : nakadaSquareMap ⟨z, hzS⟩ = q := Subtype.ext hqz.symm
        rwa [Set.mem_preimage, hEq]
      rw [hinv] at hpA; exact ⟨⟨z, hzS⟩, hpA, rfl⟩
    · have hp_eq : p = ⟨z, hzS⟩ := Subtype.ext hpz
      rw [hp_eq, ← hinv] at hp; exact ⟨nakadaSquareMap ⟨z, hzS⟩, hp, rfl⟩
  rcases ergodic_nakadaMap.ae_empty_or_univ hBm.nullMeasurableSet hB_inv with h0 | huniv
  · left; rw [ae_eq_empty, nakadaSquareMeasure_apply]
    exact (measure_congr h0).trans measure_empty
  · right; rw [ae_eq_univ, nakadaSquareMeasure_apply]
    have hsub : Subtype.val '' Aᶜ ⊆ Bᶜ := by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩; exact hp (Subtype.ext hqp ▸ hq)
    exact measure_mono_null hsub (ae_eq_univ.mp huniv)

private lemma measurable_cfDenSeq_cfDigit (N : ℕ) :
    Measurable (fun x : ℝ ↦ cfDenSeq (cfDigit x) N) := by
  have hm_digit : ∀ k : ℕ, Measurable (fun x : ℝ ↦ cfDigit x k) := fun k ↦ by
    cases k with
    | zero =>
      have h0 : (fun x : ℝ ↦ cfDigit x 0) = fun _ ↦ 0 := funext cfDigit_zero
      rw [h0]; exact measurable_const
    | succ m =>
      have hm : (fun x : ℝ ↦ cfDigit x (m + 1)) =
          Int.toNat ∘ (gaussDigit : ℝ → ℤ) ∘ (gaussMap : ℝ → ℝ)^[m] :=
        funext fun x ↦ cfDigit_succ x m
      rw [hm]
      exact measurable_from_top.comp
        (measurable_gaussDigit.comp (measurePreserving_gaussMap.measurable.iterate m))
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · have h0 : (fun x : ℝ ↦ cfDenSeq (cfDigit x) 0) = fun _ ↦ 1 :=
        funext fun x ↦ cfDenSeq_zero (cfDigit x)
      rw [h0]; exact measurable_const
    · have h1 : (fun x : ℝ ↦ cfDenSeq (cfDigit x) 1) = fun x ↦ cfDigit x 1 :=
        funext fun x ↦ cfDenSeq_one (cfDigit x)
      rw [h1]; exact hm_digit 1
    · have h2 : (fun x : ℝ ↦ cfDenSeq (cfDigit x) (k + 2)) =
          fun x ↦ cfDigit x (k + 2) * cfDenSeq (cfDigit x) (k + 1) + cfDenSeq (cfDigit x) k :=
        funext fun x ↦ cfDenSeq_add_two (cfDigit x) k
      rw [h2]; exact ((hm_digit (k + 2)).mul (ih (k + 1) (by omega))).add (ih k (by omega))

private lemma le_cfDenSeq_of_mem {a : ℕ → ℕ} {N j : ℕ} (ha : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ a i)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) : a j ≤ cfDenSeq a N := by
  refine le_trans ?_ (cfDenSeq_mono ha hjN)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  cases k with
  | zero => simp only [Nat.zero_add, cfDenSeq_one, le_rfl]
  | succ m =>
    rw [cfDenSeq_add_two]
    have hq1 : 1 ≤ cfDenSeq a (m + 1) := one_le_cfDenSeq fun i hi1 _ ↦ ha i hi1 (by omega)
    nlinarith

private def wordExtend {N : ℕ} (w : Fin N → ℕ) (j : ℕ) : ℕ :=
  if hj : 1 ≤ j ∧ j ≤ N then w ⟨j - 1, by omega⟩ else 1

private lemma wordExtend_apply {N : ℕ} (w : Fin N → ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ N) :
    wordExtend w j = w ⟨j - 1, by omega⟩ := dite_eq_left ⟨h1, h2⟩

private lemma wordExtend_pos_of_mem {N B : ℕ} {w : Fin N → ℕ}
    (hw : w ∈ Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 B) :
    ∀ j, 1 ≤ j → j ≤ N → 1 ≤ wordExtend w j := fun j hj1 hj2 ↦ by
  rw [wordExtend_apply w hj1 hj2]
  exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw ⟨j - 1, by omega⟩)).1

private lemma cylinderParamEval_add_eq {a : ℕ → ℕ} (k r : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k + r → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ cylinderParamEval (fun i ↦ a (k + i)) r t) :
    cylinderParamEval a (k + r) t =
      cylinderParamEval a k (cylinderParamEval (fun i ↦ a (k + i)) r t) := by
  rw [cylinderParamEval_eq_foldr ha ht,
    cylinderParamEval_eq_foldr (fun j h1 _ ↦ ha j h1 (by omega)) hs,
    cylinderParamEval_eq_foldr (fun j _ _ ↦ ha (k + j) (by omega) (by omega)) ht,
    List.range_add, List.map_append, List.foldr_append]
  congr 2; rw [List.map_map]
  exact List.map_congr_left fun _ _ ↦ rfl

private lemma iterate_gaussMap_mem_shifted_openCylinder {a : ℕ → ℕ} {n m k : ℕ}
    (hm : 1 ≤ m) (hk : k ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n + m → 1 ≤ a j)
    {x : ℝ} (hx : x ∈ openCylinder a (n + m)) :
    gaussMap^[k] x ∈ openCylinder (fun i ↦ a (k + i)) m ∧ cfDigit x (k + 1) = a (k + 1) := by
  rw [openCylinder_eq_image ha] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  let r : ℕ := n - k + m
  have hr_ge_m : m ≤ r := by omega
  have hkr : k + r = n + m := by omega
  let a' : ℕ → ℕ := fun i ↦ a (k + i)
  have ha'_r : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ a' j :=
    fun j _ _ ↦ ha (k + j) (by omega) (by omega)
  have hak : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j hj1 _ ↦ ha j hj1 (by omega)
  let s : ℝ := cylinderParamEval a' r t
  have hs_cyl_m : s ∈ openCylinder a' m :=
    openCylinder_mono_subset hr_ge_m ha'_r
      ((openCylinder_eq_image ha'_r).symm ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
    openCylinder_subset_Ioo_zero_one (fun j hj1 hj2 ↦ ha'_r j hj1 (hj2.trans hr_ge_m)) hs_cyl_m
  have hgm_k : gaussMap^[k] (cylinderParamEval a (n + m) t) = s := by
    rw [← hkr, cylinderParamEval_add_eq k r (hkr.symm ▸ ha) ht0.le hs_Ioo.1.le]
    exact (cfDigit_eq_of_cylinderParamEval hak hs_Ioo.1.le hs_Ioo.2 (Or.inr (Or.inl hs_Ioo.1))).1
  let r1 : ℕ := n - k + m - 1
  have hkr1 : (k + 1) + r1 = n + m := by omega
  let a1 : ℕ → ℕ := fun i ↦ a (k + 1 + i)
  have ha1 : ∀ j, 1 ≤ j → j ≤ r1 → 1 ≤ a1 j := fun j _ _ ↦ ha (k + 1 + j) (by omega) (by omega)
  have hak1 : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ a j := fun j hj1 _ ↦ ha j hj1 (by omega)
  let s1 : ℝ := cylinderParamEval a1 r1 t
  have hs1_Ioo : s1 ∈ Set.Ioo (0 : ℝ) 1 :=
    openCylinder_subset_Ioo_zero_one ha1 ((openCylinder_eq_image ha1).symm ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  have hdig_k1 : cfDigit (cylinderParamEval a (n + m) t) (k + 1) = a (k + 1) := by
    rw [← hkr1, cylinderParamEval_add_eq (k + 1) r1 (hkr1.symm ▸ ha) ht0.le hs1_Ioo.1.le]
    exact (cfDigit_eq_of_cylinderParamEval hak1 hs1_Ioo.1.le hs1_Ioo.2
      (Or.inr (Or.inl hs1_Ioo.1))).2 (k + 1) (by omega) le_rfl
  exact ⟨hgm_k ▸ hs_cyl_m, hdig_k1⟩

private lemma abs_inv_add_sub_le {b u v : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(b + u)⁻¹ - (b + v)⁻¹| ≤ |u - v| := by
  have hdiff : (b + u)⁻¹ - (b + v)⁻¹ = (v - u) / ((b + u) * (b + v)) := by
    field_simp [(by linarith : b + u ≠ 0), (by linarith : b + v ≠ 0)]; ring
  rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (by nlinarith : 0 < (b + u) * (b + v))]
  exact div_le_self (abs_nonneg _) (by nlinarith)

private lemma snd_iterate_nakadaMap_sub_le {a : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m)
    (ha : ∀ j, 1 ≤ j → j ≤ n + m → 1 ≤ a j) {p q : nakadaSquare}
    (hp : p.val.1 ∈ openCylinder a (n + m)) (hq : q.val.1 ∈ openCylinder a (n + m)) :
    ∀ k ≤ n, |(nakadaMap^[k] p.val).2 - (nakadaMap^[k] q.val).2| ≤ |p.val.2 - q.val.2| := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := by omega
    obtain ⟨hp_cyl, hp_dig⟩ := iterate_gaussMap_mem_shifted_openCylinder hm hk_le ha hp
    obtain ⟨hq_cyl, hq_dig⟩ := iterate_gaussMap_mem_shifted_openCylinder hm hk_le ha hq
    have ha_sh : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a (k + j) := fun j _ _ ↦ ha (k + j) (by omega) (by omega)
    have hp_Ioo := openCylinder_subset_Ioo_zero_one ha_sh hp_cyl
    have hq_Ioo := openCylinder_subset_Ioo_zero_one ha_sh hq_cyl
    have hp01 : p.val.1 ∈ Set.Ico (0 : ℝ) 1 :=
      Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha hp)
    have hq01 : q.val.1 ∈ Set.Ico (0 : ℝ) 1 :=
      Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha hq)
    have hp_gd : (gaussDigit ((nakadaMap^[k] p.val).1) : ℝ) = (a (k + 1) : ℝ) := by
      rw [iterate_nakadaMap_fst, ← cfDigit_succ_cast_real hp01 k, hp_dig]
    have hq_gd : (gaussDigit ((nakadaMap^[k] q.val).1) : ℝ) = (a (k + 1) : ℝ) := by
      rw [iterate_nakadaMap_fst, ← cfDigit_succ_cast_real hq01 k, hq_dig]
    have hp_ne : (nakadaMap^[k] p.val).1 ≠ 0 := by rw [iterate_nakadaMap_fst]; exact hp_Ioo.1.ne'
    have hq_ne : (nakadaMap^[k] q.val).1 ≠ 0 := by rw [iterate_nakadaMap_fst]; exact hq_Ioo.1.ne'
    have hp_nn : 0 ≤ (nakadaMap^[k] p.val).2 := by
      rw [← iterate_nakadaSquareMap_val]; exact (nakadaSquareMap^[k] p).property.2.1
    have hq_nn : 0 ≤ (nakadaMap^[k] q.val).2 := by
      rw [← iterate_nakadaSquareMap_val]; exact (nakadaSquareMap^[k] q).property.2.1
    have ha_k1 : (1 : ℝ) ≤ a (k + 1) := Nat.one_le_cast.mpr (ha (k + 1) (by omega) (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      nakadaMap_def (nakadaMap^[k] p.val), nakadaMap_def (nakadaMap^[k] q.val)]
    simp only [hp_ne, hq_ne, ↓reduceIte, hp_gd, hq_gd]
    exact (abs_inv_add_sub_le ha_k1 hp_nn hq_nn).trans (ih hk_le)

private lemma gaussMeasure_irrational_Ioo_compl :
    gaussMeasure {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x}ᶜ = 0 := by
  have hsub : {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x}ᶜ ⊆
      (Set.Ioo (0 : ℝ) 1)ᶜ ∪ Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦
    if hxI : x ∈ Set.Ioo (0 : ℝ) 1 then Or.inr (by by_contra hnr; exact hx ⟨hxI, hnr⟩)
    else Or.inl hxI
  have hrat : gaussMeasure (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
    rw [show Set.range (Rat.cast : ℚ → ℝ) = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) by ext; simp]
    exact measure_iUnion_null fun q ↦ gaussMeasure_singleton (q : ℝ)
  exact measure_mono_null hsub (measure_union_null gaussMeasure_Ioo_compl hrat)

private lemma expGrowthSup_le_of_eventually_le_exp {u : ℕ → ℕ∞} {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ᶠ n : ℕ in atTop, (u n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n))) :
    (expGrowthSup fun n ↦ (u n : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal c := by
  have hle : expGrowthSup (fun n ↦ (u n : ℝ≥0∞)) ≤ (c : EReal) :=
    Eventually.expGrowthSup_le <| hev.mono fun n hn ↦ hn.trans_eq <| by
      rw [show (c : EReal) * (n : EReal) = ((c * (n : ℝ) : ℝ) : EReal) by norm_cast, EReal.exp_coe]
  refine (EReal.toENNReal_le_toENNReal hle).trans_eq ?_
  rw [show (c : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc], EReal.toENNReal_coe]

private lemma card_goodWords_le_two_mul_exp {N B_N : ℕ} {E : Set ℝ} {α : ℝ}
    (hq_E : ∀ x ∈ E, (cfDenSeq (cfDigit x) N : ℝ) ≤ Real.exp (α * N / 2))
    (W_N : Finset (Fin N → ℕ))
    (hW_sub : ∀ w ∈ W_N, w ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 1 B_N) ∧
      (E ∩ openCylinder (wordExtend w) N).Nonempty) :
    (W_N.card : ℝ) ≤ 2 * Real.exp (α * N) := by
  have hdisj : (↑W_N : Set (Fin N → ℕ)).PairwiseDisjoint
      (fun w ↦ openCylinder (wordExtend w) N) := fun w₁ hw₁ w₂ hw₂ hne ↦ by
    have hex : ∃ i : Fin N, w₁ i ≠ w₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi_lt : i.val < N := i.isLt
    refine disjoint_openCylinder_of_exists_ne (wordExtend_pos_of_mem (hW_sub w₁ hw₁).1)
      (wordExtend_pos_of_mem (hW_sub w₂ hw₂).1) ⟨i.val + 1, by omega, by omega, ?_⟩
    rw [wordExtend_apply w₁ (by omega) (by omega), wordExtend_apply w₂ (by omega) (by omega)]
    simpa [Nat.add_sub_cancel] using hi
  have hvol_sum : ∑ w ∈ W_N, (volume (openCylinder (wordExtend w) N)).toReal ≤ 1 := by
    have hunion_sub : (⋃ w ∈ W_N, openCylinder (wordExtend w) N) ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.iUnion₂_subset fun w hw ↦
        openCylinder_subset_Ioo_zero_one (wordExtend_pos_of_mem (hW_sub w hw).1)
    have hle_vol : (∑ w ∈ W_N, volume (openCylinder (wordExtend w) N)) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_openCylinder _ _)]
      exact (measure_mono hunion_sub).trans_eq (by simp [Real.volume_Ioo])
    have hne_top : ∀ w ∈ W_N, volume (openCylinder (wordExtend w) N) ≠ ⊤ := fun w hw ↦ by
      rw [volume_openCylinder (wordExtend_pos_of_mem (hW_sub w hw).1)]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.toReal_sum hne_top]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle_vol)
  have hvol_lo : ∀ w ∈ W_N,
      1 / (2 * Real.exp (α * N)) ≤ (volume (openCylinder (wordExtend w) N)).toReal := fun w hw ↦ by
    have hw_pos := wordExtend_pos_of_mem (hW_sub w hw).1
    have hq_pos : (0 : ℝ) < cfDenSeq (wordExtend w) N := Nat.cast_pos.mpr (cfDenSeq_pos hw_pos)
    obtain ⟨x, hxE, hxcyl⟩ := (hW_sub w hw).2
    have hq_le : (cfDenSeq (wordExtend w) N : ℝ) ≤ Real.exp (α * N / 2) := by
      rw [(cfDenSeq_congr (cfDigit_eq_of_mem_openCylinder hw_pos hxcyl).2).symm]; exact hq_E x hxE
    have hprev_le : (cfDenPrev (wordExtend w) N : ℝ) ≤ cfDenSeq (wordExtend w) N := by
      exact_mod_cast cfDenPrev_le_cfDenSeq hw_pos
    have hden_le : (cfDenSeq (wordExtend w) N : ℝ) *
        ((cfDenSeq (wordExtend w) N : ℝ) + cfDenPrev (wordExtend w) N) ≤
        2 * Real.exp (α * N) := calc
      (cfDenSeq (wordExtend w) N : ℝ) *
            ((cfDenSeq (wordExtend w) N : ℝ) + cfDenPrev (wordExtend w) N)
          ≤ 2 * (cfDenSeq (wordExtend w) N : ℝ) ^ 2 := by nlinarith
      _ ≤ 2 * (Real.exp (α * N / 2)) ^ 2 := by gcongr
      _ = 2 * Real.exp (α * N) := by rw [sq, ← Real.exp_add]; congr 2; ring
    rw [volume_openCylinder hw_pos, ENNReal.toReal_ofReal (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  have hsum_ge : (W_N.card : ℝ) * (1 / (2 * Real.exp (α * N))) ≤
      ∑ w ∈ W_N, (volume (openCylinder (wordExtend w) N)).toReal := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hvol_lo
  have hle1 : (W_N.card : ℝ) * (1 / (2 * Real.exp (α * N))) ≤ 1 := hsum_ge.trans hvol_sum
  have hexp_pos : 0 < 2 * Real.exp (α * N) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle1 hexp_pos.le
  rw [mul_assoc, one_div_mul_cancel hexp_pos.ne', mul_one, one_mul] at hmul
  exact hmul

private lemma katokUpperScaleEntropy_nakadaSquareMap_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    katokUpperScaleEntropy nakadaSquareMeasure nakadaSquareMap ε (ENNReal.ofReal (1 / 2)) ≤
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2) + η) := by
  classical
  let h : ℝ := Real.pi ^ 2 / (6 * Real.log 2)
  have hh_pos : 0 < h :=
    div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  let r : ℕ := Nat.ceil (2 / ε) + 1
  let m : ℕ := 2 * r + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_diam : ∀ (b : ℕ → ℕ), (∀ j, 1 ≤ j → j ≤ m → 1 ≤ b j) →
      ∀ u ∈ openCylinder b m, ∀ v ∈ openCylinder b m, |u - v| ≤ ε / 2 := by
    intro b hb u hu v hv
    rw [openCylinder_def] at hu hv
    have hdiff : |u - v| ≤ cylinderRight b m - cylinderLeft b m :=
      abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hv.2, hu.1]⟩
    have hr_lt : r < cfDenSeq b m :=
      lt_of_lt_of_le Nat.lt_two_pow_self (by simpa [m] using two_pow_div_two_le_cfDenSeq hb)
    have hq_pos : (0 : ℝ) < cfDenSeq b m := Nat.cast_pos.mpr (by omega)
    have hq2 : 2 / ε < (cfDenSeq b m : ℝ) ^ 2 := by
      have hr_gt : 2 / ε < (r : ℝ) := by dsimp only [r]; push_cast; linarith [Nat.le_ceil (2 / ε)]
      have h1 : (r : ℝ) < cfDenSeq b m := by exact_mod_cast hr_lt
      have h2 : (1 : ℝ) ≤ cfDenSeq b m := by exact_mod_cast (by omega : 1 ≤ cfDenSeq b m)
      nlinarith
    refine hdiff.trans ?_
    rw [cylinderRight_sub_cylinderLeft hb]
    have hqp : (0 : ℝ) ≤ cfDenPrev b m := Nat.cast_nonneg _
    calc 1 / ((cfDenSeq b m : ℝ) * ((cfDenSeq b m : ℝ) + cfDenPrev b m))
        ≤ 1 / (cfDenSeq b m : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) (by nlinarith)
      _ ≤ 1 / (2 / ε) := one_div_le_one_div_of_le (by positivity) hq2.le
      _ = ε / 2 := by field_simp
  let F : ℕ → ℝ → ℝ := fun N x ↦ Real.log (cfDenSeq (cfDigit x) N : ℝ) / (N : ℝ)
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) gaussMeasure := fun N ↦
    ((Real.measurable_log.comp
      (measurable_from_top.comp (measurable_cfDenSeq_cfDigit N))).div
      measurable_const).aestronglyMeasurable
  obtain ⟨t_bad, ht_meas, ht_le, ht_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto' (μ := gaussMeasure) hF_meas
      (g := fun _ ↦ Real.pi ^ 2 / (12 * Real.log 2)) ae_tendsto_log_cfDenSeq_div_gaussMeasure
      (ε := ENNReal.ofReal (1 / 4)) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff] at ht_unif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_unif (η / 4) (by positivity))
  let Irr01 : Set ℝ := {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x}
  have hIrr_meas : MeasurableSet Irr01 :=
    measurableSet_Ioo.inter (Set.countable_range (Rat.cast : ℚ → ℝ)).measurableSet.compl
  let E : Set ℝ := t_badᶜ ∩ Irr01
  have hE_meas : MeasurableSet E := ht_meas.compl.inter hIrr_meas
  have hE_gt_half : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) < gaussMeasure E := by
    have hEc : Eᶜ = t_bad ∪ Irr01ᶜ := (compl_inter t_badᶜ Irr01).trans (by rw [compl_compl])
    have hEc_le : gaussMeasure Eᶜ ≤ ENNReal.ofReal (1 / 4) := by
      rw [hEc]
      calc gaussMeasure (t_bad ∪ Irr01ᶜ)
          ≤ gaussMeasure t_bad + gaussMeasure Irr01ᶜ := measure_union_le _ _
        _ = gaussMeasure t_bad := by rw [gaussMeasure_irrational_Ioo_compl, add_zero]
        _ ≤ ENNReal.ofReal (1 / 4) := ht_le
    have hEc_real : gaussMeasure.real Eᶜ ≤ 1 / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hEc_le
    have hsum_real : gaussMeasure.real E + gaussMeasure.real Eᶜ = 1 := by
      have h1 : gaussMeasure E + gaussMeasure Eᶜ = 1 :=
        (measure_add_measure_compl hE_meas).trans measure_univ
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    have hE_real_ge : (3 / 4 : ℝ) ≤ (gaussMeasure E).toReal := by
      change (3 / 4 : ℝ) ≤ gaussMeasure.real E; linarith
    have hhalf_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    rw [hhalf_eq, ← ENNReal.ofReal_toReal (measure_ne_top gaussMeasure E)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hE_real_ge])).mpr (by linarith [hE_real_ge])
  let E_S : Set nakadaSquare := {p : nakadaSquare | p.val.1 ∈ E}
  have hES_meas_eq : nakadaSquareMeasure E_S = gaussMeasure E := by
    rw [nakadaSquareMeasure_apply]
    have himg : Subtype.val '' E_S = nakadaSquare ∩ Prod.fst ⁻¹' E := by
      ext z; exact ⟨fun ⟨p, hp, hpz⟩ ↦ hpz ▸ ⟨p.property, hp⟩, fun ⟨hzS, hzE⟩ ↦ ⟨⟨z, hzS⟩, hzE,
          rfl⟩⟩
    rw [himg, nakadaMeasure_inter_nakadaSquare,
      measurePreserving_fst_nakadaMeasure.measure_preimage hE_meas.nullMeasurableSet]
  have hq_bound_E : ∀ {N : ℕ}, max N₀ 1 ≤ N → ∀ x ∈ E,
      (cfDenSeq (cfDigit x) N : ℝ) ≤ Real.exp ((h + η / 2) * N / 2) := by
    intro N hN x hx
    have hdist := hN₀ N (le_trans (le_max_left _ _) hN) x hx.1
    rw [Real.dist_eq, show Real.pi ^ 2 / (12 * Real.log 2) = h / 2 by dsimp only [h]; ring] at hdist
    have hF_le : F N x ≤ h / 2 + η / 4 := by linarith [(abs_lt.mp hdist).1]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hN)
    have hlog_le : Real.log (cfDenSeq (cfDigit x) N : ℝ) ≤ (h + η / 2) * N / 2 := by
      have := (div_le_iff₀ hN_pos).mp hF_le; linarith
    have hd_all : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k :=
      (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx.2.1)).mp hx.2.2
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) N :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk1 _ ↦ hd_all k hk1)
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr hlog_le
  let K : ℕ := Nat.ceil (2 / ε) + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_inv_le : 1 / (K : ℝ) ≤ ε / 2 := by
    have hgt : 2 / ε ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil (2 / ε)]
    calc 1 / (K : ℝ) ≤ 1 / (2 / ε) := one_div_le_one_div_of_le (by positivity) hgt
      _ = ε / 2 := by field_simp
  let C_const : ℝ := 2 * (K : ℝ) * Real.exp ((h + η / 2) * m)
  have hC_pos : 0 < C_const := by positivity
  let n_abs : ℕ := Nat.ceil (Real.log C_const / (η / 2)) + 1
  rw [katokUpperScaleEntropy_def]
  refine expGrowthSup_le_of_eventually_le_exp (by linarith) ?_
  filter_upwards [eventually_ge_atTop (max (max N₀ 1) n_abs + 1)] with n hn
  have hn1 : 1 ≤ n := by omega
  let N : ℕ := n + m
  have hN_ge : max N₀ 1 ≤ N := by omega
  let B_N : ℕ := Nat.floor (Real.exp ((h + η / 2) * N / 2))
  let W_N : Finset (Fin N → ℕ) :=
    (Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 B_N).filter fun w ↦
      (E ∩ openCylinder (wordExtend w) N).Nonempty
  have hW_card : (W_N.card : ℝ) ≤ 2 * Real.exp ((h + η / 2) * N) :=
    card_goodWords_le_two_mul_exp (hq_bound_E hN_ge) W_N fun _ hw ↦ Finset.mem_filter.mp hw
  let piece : (Fin N → ℕ) × ℕ → Set nakadaSquare := fun wj ↦
    {p : nakadaSquare | p.val.1 ∈ openCylinder (wordExtend wj.1) N ∧
      p.val.2 ∈ Set.Icc ((wj.2 : ℝ) / K) (((wj.2 : ℝ) + 1) / K)}
  let 𝒜 : Finset (Set nakadaSquare) := (W_N ×ˢ Finset.range K).image piece
  have hdiam_𝒜 : ∀ A ∈ 𝒜, ∀ p ∈ A, ∀ q ∈ A, bowenDist nakadaSquareMap n p q ≤ ε / 2 := by
    intro A hA p hp q hq
    obtain ⟨⟨w, j⟩, hwj, rfl⟩ := Finset.mem_image.mp hA
    have hw_pos := wordExtend_pos_of_mem (Finset.mem_filter.mp (Finset.mem_product.mp hwj).1).1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [bowenDist_succ, Finset.sup'_le_iff]
    intro ⟨k, hk⟩ _
    have hk_le : k ≤ m' + 1 := by omega
    rw [Subtype.dist_eq, iterate_nakadaSquareMap_val, iterate_nakadaSquareMap_val, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, iterate_nakadaMap_fst, iterate_nakadaMap_fst]
      have hp_sh := (iterate_gaussMap_mem_shifted_openCylinder hm_pos hk_le hw_pos hp.1).1
      have hq_sh := (iterate_gaussMap_mem_shifted_openCylinder hm_pos hk_le hw_pos hq.1).1
      exact hm_diam (fun i ↦ wordExtend w (k + i))
        (fun i hi1 hi2 ↦ hw_pos (k + i) (by omega) (by dsimp only [N]; omega)) _ hp_sh _ hq_sh
    · rw [Real.dist_eq]
      have hsnd := snd_iterate_nakadaMap_sub_le hm_pos hw_pos hp.1 hq.1 k hk_le
      have hy_diff : |p.val.2 - q.val.2| ≤ 1 / (K : ℝ) :=
        abs_sub_le_iff.mpr
          ⟨by linarith [hp.2.2, hq.2.1, show ((j : ℝ) + 1) / K - (j : ℝ) / K = 1 / K by ring],
            by linarith [hq.2.2, hp.2.1, show ((j : ℝ) + 1) / K - (j : ℝ) / K = 1 / K by ring]⟩
      exact hsnd.trans (hy_diff.trans hK_inv_le)
  have hcov_𝒜 : E_S ⊆ ⋃ A ∈ 𝒜, A := fun p hpE ↦ by
    have hxE : p.val.1 ∈ E := hpE
    have hx01 : p.val.1 ∈ Set.Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hxE.2.1
    have hd_all : ∀ k, 1 ≤ k → 1 ≤ cfDigit p.val.1 k :=
      (irrational_iff_forall_one_le_cfDigit hx01).mp hxE.2.2
    let w : Fin N → ℕ := fun i ↦ cfDigit p.val.1 (i.val + 1)
    have hw_ext : ∀ k, 1 ≤ k → k ≤ N → cfDigit p.val.1 k = wordExtend w k := fun k hk1 hk2 ↦ by
      dsimp only [wordExtend, w]; split_ifs with hcond
      · exact congrArg (cfDigit p.val.1) (Nat.sub_add_cancel hk1).symm
      · exact absurd ⟨hk1, hk2⟩ hcond
    have hx_cyl : p.val.1 ∈ openCylinder (wordExtend w) N :=
      (mem_openCylinder_iff_of_irrational hx01 hxE.2.2
        (fun k hk1 hk2 ↦ hw_ext k hk1 hk2 ▸ hd_all k hk1)).mpr hw_ext
    have hw_mem : w ∈ W_N := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        ⟨p.val.1, hxE, hx_cyl⟩⟩
      · exact hd_all (i.val + 1) (by omega)
      · have hi_lt : i.val < N := i.isLt
        exact le_trans (le_cfDenSeq_of_mem (fun k hk1 _ ↦ hd_all k hk1) (by omega) (by omega))
          (Nat.le_floor (hq_bound_E hN_ge p.val.1 hxE))
    let j : ℕ := min (Nat.floor (p.val.2 * K)) (K - 1)
    have hj_lt : j < K := by dsimp only [j, K]; omega
    have hy_mem : p.val.2 ∈ Set.Icc ((j : ℝ) / K) (((j : ℝ) + 1) / K) := by
      have hy0 : 0 ≤ p.val.2 := p.property.2.1
      have hy1 : p.val.2 ≤ 1 := p.property.2.2
      by_cases hfl : Nat.floor (p.val.2 * K) ≤ K - 1
      · rw [show j = Nat.floor (p.val.2 * K) from min_eq_left hfl]
        exact ⟨(div_le_iff₀ hK_pos).mpr (Nat.floor_le (by positivity)),
          (le_div_iff₀ hK_pos).mpr (Nat.lt_floor_add_one (p.val.2 * K)).le⟩
      · push Not at hfl
        have hj_eq : j = K - 1 := min_eq_right hfl.le
        have hge_K : (K : ℝ) ≤ p.val.2 * K :=
          le_trans (by exact_mod_cast (by omega : K ≤ Nat.floor (p.val.2 * K)))
            (Nat.floor_le (by positivity))
        have hy_eq1 : p.val.2 = 1 :=
          le_antisymm hy1 ((le_mul_iff_one_le_left hK_pos).mp (by linarith))
        have hj1_eq : (j : ℝ) + 1 = K := by
          rw [hj_eq, Nat.cast_sub (by dsimp only [K]; omega), Nat.cast_one, sub_add_cancel]
        rw [hy_eq1, hj1_eq, div_self hK_pos.ne']
        exact ⟨(div_le_one hK_pos).mpr (by linarith), le_rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨piece (w, j),
      Finset.mem_image_of_mem piece (Finset.mem_product.mpr ⟨hw_mem, Finset.mem_range.mpr hj_lt⟩),
      ⟨hx_cyl, hy_mem⟩⟩
  have hcov_meas : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) < nakadaSquareMeasure (⋃ A ∈ 𝒜, A) :=
    lt_of_lt_of_le (hES_meas_eq.symm ▸ hE_gt_half) (measure_mono hcov_𝒜)
  have hball_le : katokBallMincard nakadaSquareMeasure nakadaSquareMap n ε
      (ENNReal.ofReal (1 / 2)) ≤ W_N.card * K := calc
    katokBallMincard nakadaSquareMeasure nakadaSquareMap n ε (ENNReal.ofReal (1 / 2))
      ≤ katokDiamMincard nakadaSquareMeasure nakadaSquareMap n (ε / 2) (ENNReal.ofReal (1 / 2)) :=
        katokBallMincard_lt_le_katokDiamMincard _ _ n (half_lt_self hε) _
    _ ≤ 𝒜.card := katokDiamMincard_le_card hdiam_𝒜 hcov_meas
    _ ≤ (W_N ×ˢ Finset.range K).card := Nat.cast_le.mpr Finset.card_image_le
    _ = W_N.card * K := by simp
  have hC_le_exp : C_const ≤ Real.exp ((η / 2) * n) := by
    have hn_abs_le : n_abs ≤ n := by omega
    have h1 : Real.log C_const / (η / 2) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [n_abs] at hn_abs_le; omega))
    have hlogC : Real.log C_const ≤ (η / 2) * n := by
      have := (div_le_iff₀ (by positivity : 0 < η / 2)).mp h1; linarith
    rw [← Real.exp_log hC_pos]; exact Real.exp_le_exp.mpr hlogC
  have hcard_real : ((W_N.card * K : ℕ) : ℝ) ≤ Real.exp ((h + η) * n) := by
    push_cast
    calc (W_N.card : ℝ) * K
        ≤ (2 * Real.exp ((h + η / 2) * N)) * K :=
          mul_le_mul_of_nonneg_right hW_card (Nat.cast_nonneg K)
      _ = C_const * Real.exp ((h + η / 2) * n) := by
          dsimp only [C_const, N]; push_cast; rw [mul_add, Real.exp_add]; ring
      _ ≤ Real.exp ((η / 2) * n) * Real.exp ((h + η / 2) * n) :=
          mul_le_mul_of_nonneg_right hC_le_exp (Real.exp_pos _).le
      _ = Real.exp ((h + η) * n) := by rw [← Real.exp_add]; congr 1; ring
  calc (katokBallMincard nakadaSquareMeasure nakadaSquareMap n ε (ENNReal.ofReal (1 / 2)) : ℝ≥0∞)
      ≤ ((W_N.card * K : ℕ) : ℝ≥0∞) := by exact_mod_cast hball_le
    _ = ENNReal.ofReal ((W_N.card * K : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (Real.exp ((h + η) * n)) := ENNReal.ofReal_le_ofReal hcard_real

private theorem kolmogorovSinaiEntropy_nakadaMap_le_ofReal :
    kolmogorovSinaiEntropy nakadaMap nakadaMeasure ≤
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) := by
  let _ : CompactSpace nakadaSquare :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let _ : IsProbabilityMeasure nakadaSquareMeasure := isProbabilityMeasure_nakadaSquareMeasure
  rw [← kolmogorovSinaiEntropy_restrict_subtype measurableSet_nakadaSquare
    nakadaMeasure_compl_nakadaSquare measurePreserving_nakadaMap
    (fun _ hz ↦ mapsTo_nakadaMap_nakadaSquare hz)]
  change kolmogorovSinaiEntropy nakadaSquareMap nakadaSquareMeasure ≤ _
  let h : ℝ := Real.pi ^ 2 / (6 * Real.log 2)
  have hh_nn : 0 ≤ h :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))
  refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_
  let η : ℝ := (η_nn : ℝ)
  have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
  have hδ1 : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have htend := MeasureTheory.tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy
    ergodic_nakadaSquareMap (δ := ENNReal.ofReal (1 / 2)) (by positivity) hδ1
  have hle : kolmogorovSinaiEntropy nakadaSquareMap nakadaSquareMeasure ≤
      ENNReal.ofReal (h + η) := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact katokUpperScaleEntropy_nakadaSquareMap_le hε hη
  calc kolmogorovSinaiEntropy nakadaSquareMap nakadaSquareMeasure
      ≤ ENNReal.ofReal (h + η) := hle
    _ = ENNReal.ofReal h + ENNReal.ofReal η := ENNReal.ofReal_add hh_nn hη.le
    _ = ENNReal.ofReal h + η_nn := by rw [ENNReal.ofReal_coe_nnreal]

end UpperBound

/-! ### Main Theorems: Rohlin's Formula, Nakada's Natural Extension, and Lévy's Laws -/

/-- **Rohlin's Entropy Formula (1961)**: the Kolmogorov–Sinai metric entropy of the classical
Gauss continued-fraction map `gaussMap` with respect to `gaussMeasure` equals
`ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2))`. -/
theorem kolmogorovSinaiEntropy_gaussMap :
    MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure =
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) :=
  le_antisymm
    (kolmogorovSinaiEntropy_gaussMap_le_nakadaMap.trans kolmogorovSinaiEntropy_nakadaMap_le_ofReal)
    ofReal_le_kolmogorovSinaiEntropy_gaussMap

/-- Real-valued form of Rohlin's entropy formula:
`(kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal = Real.pi ^ 2 / (6 * Real.log 2)`. -/
theorem kolmogorovSinaiEntropy_gaussMap_toReal :
    (MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal =
      Real.pi ^ 2 / (6 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [kolmogorovSinaiEntropy_gaussMap, ENNReal.toReal_ofReal (by positivity)]

/-- **Entropy of Nakada's Natural Extension**: the Kolmogorov–Sinai metric entropy of
`(nakadaMap, nakadaMeasure)` equals `ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2))`. -/
theorem kolmogorovSinaiEntropy_nakadaMap :
    MeasureTheory.kolmogorovSinaiEntropy nakadaMap nakadaMeasure =
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) :=
  le_antisymm kolmogorovSinaiEntropy_nakadaMap_le_ofReal
    (ofReal_le_kolmogorovSinaiEntropy_gaussMap.trans kolmogorovSinaiEntropy_gaussMap_le_nakadaMap)

/-- Real-valued form of the Kolmogorov–Sinai entropy of `(nakadaMap, nakadaMeasure)`. -/
theorem kolmogorovSinaiEntropy_nakadaMap_toReal :
    (MeasureTheory.kolmogorovSinaiEntropy nakadaMap nakadaMeasure).toReal =
      Real.pi ^ 2 / (6 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [kolmogorovSinaiEntropy_nakadaMap, ENNReal.toReal_ofReal (by positivity)]

private lemma nakadaMeasure_inter_nakadaIrrDomain (E : Set (ℝ × ℝ)) :
    nakadaMeasure (E ∩ nakadaIrrDomain) = nakadaMeasure E := by
  classical
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc nakadaMeasure E ≤ nakadaMeasure (E ∩ nakadaIrrDomain ∪ nakadaIrrDomainᶜ) :=
        measure_mono fun z hz ↦ if h : z ∈ nakadaIrrDomain then Or.inl ⟨hz, h⟩ else Or.inr h
    _ ≤ nakadaMeasure (E ∩ nakadaIrrDomain) + nakadaMeasure nakadaIrrDomainᶜ := measure_union_le _ _
    _ = nakadaMeasure (E ∩ nakadaIrrDomain) := by rw [nakadaMeasure_nakadaIrrDomain_compl, add_zero]

private lemma measurePreserving_prodComm_nakadaMeasure :
    MeasurePreserving MeasurableEquiv.prodComm nakadaMeasure nakadaMeasure := by
  refine ⟨MeasurableEquiv.prodComm.measurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply MeasurableEquiv.prodComm.measurable hB,
    ← nakadaMeasure_inter_nakadaIrrDomain (MeasurableEquiv.prodComm ⁻¹' B),
    ← nakadaMeasure_inter_nakadaIrrDomain B]
  have hBm : MeasurableSet ((MeasurableEquiv.prodComm ⁻¹' B) ∩ nakadaIrrDomain) :=
    (MeasurableEquiv.prodComm.measurable hB).inter measurableSet_nakadaIrrDomain
  have hBn : MeasurableSet (B ∩ nakadaIrrDomain) := hB.inter measurableSet_nakadaIrrDomain
  rw [nakadaMeasure_apply hBm, nakadaMeasure_apply hBn,
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans nakadaIrrDomain_subset_nakadaDomain),
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans nakadaIrrDomain_subset_nakadaDomain)]
  congr 1
  have hpre : Prod.swap ⁻¹' (B ∩ nakadaIrrDomain) =
      (MeasurableEquiv.prodComm ⁻¹' B) ∩ nakadaIrrDomain := by
    ext ⟨x, y⟩
    change (y, x) ∈ B ∧ (y, x) ∈ nakadaIrrDomain ↔ (y, x) ∈ B ∧ (x, y) ∈ nakadaIrrDomain
    rw [nakadaIrrDomain_def]; simp only [Set.mem_ofPred_eq]; tauto
  rw [← hpre]
  refine (setIntegral_congr_fun (MeasurableEquiv.prodComm.measurable hBn) fun ⟨x, y⟩ _ ↦ ?_).trans
    (Measure.measurePreserving_swap.setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding nakadaDensity (B ∩ nakadaIrrDomain))
  change nakadaDensity (x, y) = nakadaDensity (y, x)
  simp only [nakadaDensity_def, mul_comm]

/-- **Entropy of Nakada's Symmetric Inverse Natural Extension**: `nakadaInvMap` has the same
Kolmogorov–Sinai metric entropy `ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2))` as `nakadaMap`. -/
theorem kolmogorovSinaiEntropy_nakadaInvMap :
    MeasureTheory.kolmogorovSinaiEntropy nakadaInvMap nakadaMeasure =
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) := by
  rw [← kolmogorovSinaiEntropy_nakadaMap]
  refine MeasurePreserving.kolmogorovSinaiEntropy_congr_equiv
    measurePreserving_nakadaInvMap measurePreserving_nakadaMap
    measurePreserving_prodComm_nakadaMeasure fun z ↦ ?_
  rw [nakadaInvMap_def]; rfl

/-- Real-valued form of the Kolmogorov–Sinai entropy of `(nakadaInvMap, nakadaMeasure)`. -/
theorem kolmogorovSinaiEntropy_nakadaInvMap_toReal :
    (MeasureTheory.kolmogorovSinaiEntropy nakadaInvMap nakadaMeasure).toReal =
      Real.pi ^ 2 / (6 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [kolmogorovSinaiEntropy_nakadaInvMap, ENNReal.toReal_ofReal (by positivity)]

/-- **Lévy's First Theorem in Metric-Entropy Form**: for Lebesgue-almost every `x ∈ [0, 1)`, the
logarithmic growth rate `Real.log (cfDenSeq (cfDigit x) n : ℝ) / n` of the continued-fraction
denominators converges to `(1 / 2) * (kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal`. -/
theorem ae_tendsto_log_cfDenSeq_div_eq_half_entropy :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1),
      Filter.Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / n) Filter.atTop
        (nhds ((1 / 2) *
          (MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal)) := by
  have heq : (1 / 2) * (MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal =
      Real.pi ^ 2 / (12 * Real.log 2) := by
    rw [kolmogorovSinaiEntropy_gaussMap_toReal]; ring
  rw [heq]; exact ae_tendsto_log_cfDenSeq_div

/-- **Lévy's Second Theorem in Metric-Entropy Form**: for Lebesgue-almost every `x ∈ [0, 1)`, the
logarithmic convergent approximation error converges to
`-(kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal`. -/
theorem ae_tendsto_log_abs_sub_convergent_div_eq_neg_entropy :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1),
      Filter.Tendsto
        (fun n : ℕ ↦ Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / n)
        Filter.atTop
        (nhds (-(MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal)) := by
  rw [kolmogorovSinaiEntropy_gaussMap_toReal]
  exact ae_tendsto_log_abs_sub_convergent_div

/-! ### Domain-Authentic Witnesses -/

/-- Numerical bracket and finiteness witness: the metric entropy of `(gaussMap, gaussMeasure)` is
finite and strictly bracketed between `2` and `3` (`h ≈ 2.3731`). -/
theorem gaussMap_entropy_bounds_witness :
    2 < (MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal ∧
      (MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal < 3 ∧
      MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure ≠ ⊤ := by
  rw [kolmogorovSinaiEntropy_gaussMap_toReal, kolmogorovSinaiEntropy_gaussMap]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hden_pos : 0 < 6 * Real.log 2 := by linarith
  refine ⟨?_, ?_, ENNReal.ofReal_ne_top⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Concrete iterate-scaling and zero-entropy separation witness: squaring either `nakadaMap` or
`gaussMap` doubles its metric entropy to `π^2 / (3 * log 2)`, while `nakadaInvMap` has entropy
`π^2 / (6 * log 2)` and `id` has entropy `0`. -/
theorem nakadaMap_iterate_entropy_witness :
    MeasureTheory.kolmogorovSinaiEntropy (nakadaMap^[2]) nakadaMeasure =
        ENNReal.ofReal (Real.pi ^ 2 / (3 * Real.log 2)) ∧
      MeasureTheory.kolmogorovSinaiEntropy (gaussMap^[2]) gaussMeasure =
        ENNReal.ofReal (Real.pi ^ 2 / (3 * Real.log 2)) ∧
      MeasureTheory.kolmogorovSinaiEntropy nakadaInvMap nakadaMeasure =
        ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) ∧
      MeasureTheory.kolmogorovSinaiEntropy (id : ℝ × ℝ → ℝ × ℝ) nakadaMeasure = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htwo : (2 : ℕ) • ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) =
      ENNReal.ofReal (Real.pi ^ 2 / (3 * Real.log 2)) := by
    rw [two_smul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine ⟨?_, ?_, kolmogorovSinaiEntropy_nakadaInvMap, kolmogorovSinaiEntropy_id⟩
  · rw [measurePreserving_nakadaMap.kolmogorovSinaiEntropy_iterate 2,
      kolmogorovSinaiEntropy_nakadaMap, htwo]
  · rw [measurePreserving_gaussMap.kolmogorovSinaiEntropy_iterate 2,
      kolmogorovSinaiEntropy_gaussMap, htwo]

/-- Small-alphabet generator obstruction witness: no finite measurable partition `P` of `ℝ` with
at most `7` atoms can be a one-sided generator for `(gaussMap, gaussMeasure)` (since
`log 7 < 2 < π^2 / (6 * log 2)`). -/
theorem not_isOneSidedGenerator_gaussMap_of_card_le_seven {P : Finpartition (Set.univ : Set ℝ)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hcard : P.parts.card ≤ 7) :
    ¬ MeasureTheory.IsOneSidedGenerator gaussMap gaussMeasure P := by
  intro hgen
  have heq := measurePreserving_gaussMap.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator hP hgen
  have htoReal : (MeasureTheory.kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal =
      dynamicalPartitionEntropy gaussMap gaussMeasure P := by
    rw [heq, ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ P)]
  have hgt2 : 2 < dynamicalPartitionEntropy gaussMap gaussMeasure P :=
    htoReal ▸ gaussMap_entropy_bounds_witness.1
  have hle_part : dynamicalPartitionEntropy gaussMap gaussMeasure P ≤ Real.log P.parts.card :=
    (measurePreserving_gaussMap.dynamicalPartitionEntropy_le_partitionEntropy hP).trans
      (partitionEntropy_le_log_card hP)
  have hcard_pos : 0 < (P.parts.card : ℝ) :=
    Nat.cast_pos.mpr (P.parts_nonempty (by simp)).card_pos
  have hlog_le7 : Real.log P.parts.card ≤ Real.log 7 :=
    Real.log_le_log hcard_pos (by exact_mod_cast hcard)
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith
  have hlog7_lt2 : Real.log 7 < 2 := by
    have := Real.log_lt_log (by norm_num) hexp2; rwa [Real.log_exp] at this
  linarith

end GenContFract
