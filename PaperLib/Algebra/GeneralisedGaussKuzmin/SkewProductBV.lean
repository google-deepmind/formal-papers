module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.BoundedVariation
public import PaperLib.Algebra.GeneralisedGaussKuzmin.ModuloState

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Skew-Product Gauss–Kuzmin BV Operator and Spectral Gap

This module defines the skew-product Gauss–Kuzmin Markov operator `kestenMarkovCLM v` on the
bounded-variation fiber space
`{p : Fin v × Fin v // p ∈ admissibleModPairs v} → BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`
and establishes its exponential BV spectral gap via Birkhoff projective cone contraction:

1. **Skew-product BV Markov operator (`GenContFract.kestenMarkovCLM`)**: proves constant unit
   family preservation (`kestenMarkovCLM_unit`), pointwise nonnegativity (`kestenMarkovCLM_nonneg`),
   and normalized joint expectation invariance (`kestenJointIntegral_kestenMarkovCLM`) under
   `Dynamics.restrictIcoMeasure gaussMeasure`.
2. **Joint Lasota–Yorke inequality (`GenContFract.sum_variation_kestenMarkovCLM_le`)**: obtains
   the contraction factor `19 / 24` across the finite fiber sum by reindexing over the
   bijections `continuantModStep v (j + 1)`.
3. **Uniform covering lower bound and BV spectral gap** (in `SkewSpectralGap`):
   combines continued-fraction cylinder embedding with five-step transitivity on
   `admissibleModPairs v` and Hilbert projective metric contraction on an invariant pointed BV
   cone.

## Main declarations

- `GenContFract.kestenMarkovFun`, `GenContFract.kestenMarkovCLM`, `GenContFract.kestenUnitFamily`,
  `GenContFract.kestenJointIntegral`: skew-product Markov operator, constant unit family, and
  normalized joint expectation functional.
- `GenContFract.kestenMarkovCLM_unit`, `GenContFract.kestenMarkovCLM_nonneg`,
  `GenContFract.kestenJointIntegral_unit`, `GenContFract.kestenJointIntegral_kestenMarkovCLM`:
  Markov preservation and expectation invariance.
- `GenContFract.sum_variation_kestenMarkovCLM_le`: joint Lasota–Yorke inequality (`ρ = 19 / 24`).
- `GenContFract.kestenMarkovCLM_ge_single_branch`: single-branch positive lower bound for
  `kestenMarkovCLM v`.

## References

* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation
open scoped ENNReal NNReal

namespace GenContFract

/-! ### 3. Skew-Product Gauss–Kuzmin Markov Operator and BV Spectral Gap -/

section SkewProductBV

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

private lemma gaussMeasure_compl_Ico : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {1} := by
    intro x hx; by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩
  exact measure_mono_null hsub
    (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))

private lemma isProbabilityMeasure_restrictIco_gauss :
    IsProbabilityMeasure (Dynamics.restrictIcoMeasure gaussMeasure) :=
  Dynamics.isProbabilityMeasure_restrictIcoMeasure gaussMeasure_compl_Ico

private noncomputable def gaussWeight (j : ℕ) (x : ℝ) : ℝ :=
  (1 + x) / ((1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x))

private noncomputable def gaussBranchPt (j : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + (j : ℝ) + x)

private noncomputable def gaussWeightSup (j : ℕ) : ℝ :=
  if j = 0 then 1 / 2 else if j = 1 then 2 / 9 else 1 / 10

private noncomputable def gaussWeightVar (j : ℕ) : ℝ :=
  if j < 2 then 1 / 6 else 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))

private lemma gaussWeight_nonneg (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ gaussWeight j x := by
  rw [gaussWeight]
  have : 0 ≤ x := hx.1; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; positivity

private lemma antitoneOn_gaussBranchPt (j : ℕ) : AntitoneOn (gaussBranchPt j) (Icc 0 1) := by
  intro x hx y _ hxy; rw [gaussBranchPt, gaussBranchPt]
  exact one_div_le_one_div_of_le (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]) (by linarith)

private lemma mapsTo_gaussBranchPt (j : ℕ) :
    MapsTo (gaussBranchPt j) (Icc 0 1) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
  intro x hx; rw [gaussBranchPt, mem_Icc]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact ⟨one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2]),
    one_div_le_one_div_of_le (by linarith) (by linarith [hx.1])⟩

private lemma gaussWeight_zero_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussWeight 0 x = 1 / (2 + x) := by
  rw [gaussWeight, Nat.cast_zero, add_zero]
  have h1 : 1 + x ≠ 0 := by linarith [hx.1]
  field_simp [h1]; ring

private lemma gaussWeight_one_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussWeight 1 x = 1 / (3 + x) - 1 / ((2 + x) * (3 + x)) := by
  rw [gaussWeight, Nat.cast_one]
  have h2 : (1 : ℝ) + 1 + x ≠ 0 := by linarith [hx.1]
  have h3 : (1 : ℝ) + 1 + 1 + x ≠ 0 := by linarith [hx.1]
  have h2' : 2 + x ≠ 0 := by linarith [hx.1]
  have h3' : 3 + x ≠ 0 := by linarith [hx.1]
  field_simp [h2, h3, h2', h3']; ring

private lemma monotoneOn_gaussWeight_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    MonotoneOn (gaussWeight j) (Icc 0 1) := by
  intro x hx y hy hxy
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hdenx : 0 < (1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x) := by nlinarith [hx.1]
  have hdeny : 0 < (1 + (j : ℝ) + y) * (1 + (j : ℝ) + 1 + y) := by nlinarith [hy.1]
  rw [gaussWeight, gaussWeight, div_le_div_iff₀ hdenx hdeny]
  have hdiff : (1 + y) * ((1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x)) -
      (1 + x) * ((1 + (j : ℝ) + y) * (1 + (j : ℝ) + 1 + y)) =
      (y - x) * ((j : ℝ) * ((j : ℝ) + 1) - (1 + x) * (1 + y)) := by ring
  have hpos1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hpos2 : 0 ≤ (j : ℝ) * ((j : ℝ) + 1) - (1 + x) * (1 + y) := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  linarith [mul_nonneg hpos1 hpos2]

private lemma gaussWeight_le_sup (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussWeight j x ≤ gaussWeightSup j := by
  rcases j with _ | _ | k
  · simp only [gaussWeightSup, ↓reduceIte]
    rw [gaussWeight_zero_eq x hx]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hx.1])
  · simp only [gaussWeightSup, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    rw [gaussWeight, Nat.cast_one, div_le_div_iff₀ (by nlinarith [hx.1]) (by norm_num)]
    nlinarith [hx.1, hx.2]
  · simp only [gaussWeightSup, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte]
    have hle := monotoneOn_gaussWeight_of_two_le (j := k + 2) (by omega) hx
      ⟨zero_le_one, le_rfl⟩ hx.2
    have hjr : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    rw [gaussWeight] at hle
    have h10 : (1 + (1 : ℝ)) / ((1 + ((k + 2 : ℕ) : ℝ) + 1) *
        (1 + ((k + 2 : ℕ) : ℝ) + 1 + 1)) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact hle.trans h10

private lemma gaussWeightSup_add_var_le (j : ℕ) :
    gaussWeightSup j + gaussWeightVar j ≤ 2 / 3 := by
  rcases j with _ | _ | k
  · norm_num [gaussWeightSup, gaussWeightVar]
  · norm_num [gaussWeightSup, gaussWeightVar]
  · simp only [gaussWeightSup, gaussWeightVar, show k + 2 ≠ 0 by omega,
      show k + 2 ≠ 1 by omega, show ¬ k + 2 < 2 by omega, ↓reduceIte]
    have h1 : 1 / ((((k + 2 : ℕ) : ℝ) + 2) * (((k + 2 : ℕ) : ℝ) + 3)) ≤ 1 / 20 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; nlinarith
    linarith

private lemma gaussWeightSup_le_two_thirds (j : ℕ) : gaussWeightSup j ≤ 2 / 3 := by
  have hnn : 0 ≤ gaussWeightVar j := by dsimp only [gaussWeightVar]; split_ifs <;> positivity
  linarith [gaussWeightSup_add_var_le j]

private lemma eVariationOn_antitoneOn_Icc {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1)) :
    eVariationOn f (Icc 0 1) = ENNReal.ofReal (f 0 - f 1) := by
  have hneg : MonotoneOn (-f) (Icc 0 1) := fun x hx y hy hxy ↦ neg_le_neg (hf hx hy hxy)
  have heq := hneg.eVariationOn_eq (a := (0 : ℝ)) (b := 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [inter_self, eVariationOn.neg] at heq
  simpa [sub_eq_add_neg, add_comm] using heq

private lemma eVariationOn_gaussWeight_le (j : ℕ) :
    eVariationOn (gaussWeight j) (Icc 0 1) ≤ ENNReal.ofReal (gaussWeightVar j) := by
  rcases j with _ | _ | k
  · have hanti : AntitoneOn (fun x : ℝ ↦ 1 / (2 + x)) (Icc 0 1) := fun x hx _ _ hxy ↦
      one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)
    rw [eVariationOn.congr gaussWeight_zero_eq, eVariationOn_antitoneOn_Icc hanti]
    norm_num [gaussWeightVar]
  · have hanti1 : AntitoneOn (fun x : ℝ ↦ 1 / (3 + x)) (Icc 0 1) := fun x hx _ _ hxy ↦
      one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)
    have hanti2 : AntitoneOn (fun x : ℝ ↦ 1 / ((2 + x) * (3 + x))) (Icc 0 1) :=
      fun x hx _ _ hxy ↦ one_div_le_one_div_of_le (by nlinarith [hx.1]) (by nlinarith [hx.1])
    rw [eVariationOn.congr gaussWeight_one_eq]
    refine eVariationOn.sub_le.trans ?_
    rw [eVariationOn_antitoneOn_Icc hanti1, eVariationOn_antitoneOn_Icc hanti2,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [gaussWeightVar]
  · have heq := (monotoneOn_gaussWeight_of_two_le (j := k + 2) (by omega)).eVariationOn_eq
      (a := (0 : ℝ)) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [inter_self] at heq; rw [heq]; apply ENNReal.ofReal_le_ofReal
    simp only [gaussWeightVar, show ¬ k + 2 < 2 by omega, ↓reduceIte, gaussWeight]
    have hj : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hsub : (1 + (1 : ℝ)) / ((1 + ((k + 2 : ℕ) : ℝ) + 1) *
        (1 + ((k + 2 : ℕ) : ℝ) + 1 + 1)) -
        (1 + (0 : ℝ)) / ((1 + ((k + 2 : ℕ) : ℝ) + 0) *
          (1 + ((k + 2 : ℕ) : ℝ) + 1 + 0)) =
        (((k + 2 : ℕ) : ℝ) - 1) / ((((k + 2 : ℕ) : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) + 2) *
          (((k + 2 : ℕ) : ℝ) + 3)) := by
      field_simp [(by linarith : ((k + 2 : ℕ) : ℝ) + 1 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 2 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 3 ≠ 0)]; ring
    have hrhs : 1 / ((((k + 2 : ℕ) : ℝ) + 2) * (((k + 2 : ℕ) : ℝ) + 3)) =
        (((k + 2 : ℕ) : ℝ) + 1) / ((((k + 2 : ℕ) : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) + 2) *
          (((k + 2 : ℕ) : ℝ) + 3)) := by
      field_simp [(by linarith : ((k + 2 : ℕ) : ℝ) + 1 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 2 ≠ 0),
        (by linarith : ((k + 2 : ℕ) : ℝ) + 3 ≠ 0)]
    rw [hsub, hrhs]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma sum_eVariationOn_Icc_branches_le (u : ℝ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) ≤
      eVariationOn u (Icc 0 1) := by
  induction M with
  | zero => simp
  | succ M _ =>
    have hsplit : ∀ k : ℕ, 1 ≤ k →
        ∑ j ∈ Finset.range k, eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
          eVariationOn u (Icc (1 / ((k : ℝ) + 1)) 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · simp; norm_num
        · rw [Finset.sum_range_succ, ih (Nat.succ_pos k)]
          have h1 : (1 : ℝ) / ((k + 1 + 1 : ℕ) + 1 : ℝ) ≤ 1 / ((k + 1 : ℕ) + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
          have h2 : (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; push_cast; linarith
          have hadd := eVariationOn.Icc_add_Icc u h1 h2 (mem_univ (1 / (((k + 1 : ℕ) : ℝ) + 1)))
          simp only [univ_inter] at hadd
          have hcast : ((k + 1 : ℕ) : ℝ) + 2 = ((k + 1 + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [add_comm, hcast, hadd]
    rw [hsplit (M + 1) (Nat.succ_pos M)]
    exact eVariationOn.mono u (Icc_subset_Icc (by positivity) le_rfl)

private lemma gaussMeasure_Ico_branch_pos (j : ℕ) :
    0 < (Dynamics.restrictIcoMeasure gaussMeasure
      (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by
  have hm : MeasurableSet (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) :
      Set Ico01) := measurableSet_Ico.preimage measurable_subtypeVal
  rw [Dynamics.restrictIcoMeasure_apply _ hm]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have himg : (Subtype.val : Ico01 → ℝ) ''
      (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
      Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) := by
    rw [Subtype.image_preimage_coe]
    refine inter_eq_right.mpr (Ico_subset_Ico (by positivity) ?_)
    rw [div_le_one (by positivity)]; linarith
  rw [himg, ← measureReal_def]
  have hIco : gaussMeasure.real (Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) =
      gaussMeasure.real (Set.Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
    have hdiff1 : Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) =
        Set.Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) \ {1 / ((j : ℝ) + 1)} := by
      ext x; simp only [mem_Ico, mem_sdiff_singleton, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
    have hdiff2 : Set.Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) =
        Set.Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) \ {1 / ((j : ℝ) + 2)} := by
      ext x; simp only [mem_Ioc, mem_sdiff_singleton, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩,
        fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 hne.symm, h2⟩⟩
    rw [hdiff1, hdiff2, measureReal_def, measureReal_def,
      measure_sdiff_null (gaussMeasure_singleton _),
      measure_sdiff_null (gaussMeasure_singleton _)]
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by linarith
  rw [hIco, gaussMeasure_def, genGaussMeasure_real_Ioc zero_lt_one (by positivity)
    (one_div_le_one_div_of_le hj1 (by linarith))
    (by rw [div_le_one hj1]; linarith)]
  have hlt : 1 / ((j : ℝ) + 2) < 1 / ((j : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hj1 (by linarith)
  exact sub_pos.mpr (strictMonoOn_genGaussCDF_Ici zero_lt_one
    (by rw [mem_Ici]; positivity) (by rw [mem_Ici]; positivity) hlt)

private lemma sum_gaussWeightVar_tail_le (M : ℕ) :
    ∑ j ∈ Finset.range M, (if 6 ≤ j then gaussWeightVar j else 0) ≤ 1 / 8 := by
  rcases le_or_gt M 6 with hM6 | hM6
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have : j < 6 := lt_of_lt_of_le (Finset.mem_range.mp hj) hM6
      simp [show ¬ 6 ≤ j by omega]]
    norm_num
  · have hsub : ∀ j : ℕ, 6 ≤ j →
        gaussWeightVar j = 1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3) := fun j hj ↦ by
      simp only [gaussWeightVar, show ¬ j < 2 by omega, ↓reduceIte]
      have h1 : (j : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (j : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [← Finset.sum_filter, show (Finset.range M).filter (fun j ↦ 6 ≤ j) = Finset.Ico 6 M by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    calc ∑ j ∈ Finset.Ico 6 M, gaussWeightVar j
        = ∑ j ∈ Finset.Ico 6 M, (1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3)) :=
          Finset.sum_congr rfl fun j hj ↦ hsub j (Finset.mem_Ico.mp hj).1
      _ = ∑ k ∈ Finset.range (M - 6),
            (1 / ((k : ℝ) + 8) - 1 / (((k + 1 : ℕ) : ℝ) + 8)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast; ring_nf
      _ = 1 / ((0 : ℝ) + 8) - 1 / (((M - 6 : ℕ) : ℝ) + 8) := by
          simpa only [Nat.cast_zero] using
            Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 8)) (M - 6)
      _ ≤ 1 / 8 := by
          have : (0 : ℝ) < 1 / (((M - 6 : ℕ) : ℝ) + 8) := by positivity
          linarith

private lemma sup_branch_extIccGauss_le (w : BV01) (j : ℕ) {y : ℝ}
    (hy : y ∈ Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :
    |extIccGauss w y| ≤
      (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
        (1 / (Dynamics.restrictIcoMeasure gaussMeasure
          (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
          ∫ x, |w x| ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let J : Set Ico01 := Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))
  have hJ_meas : MeasurableSet J := measurableSet_Ico.preimage measurable_subtypeVal
  have hJ_pos : 0 < (ν J).toReal := gaussMeasure_Ico_branch_pos j
  have hbvJ : BoundedVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :=
    (boundedVariationOn_extIccGauss_Icc w).mono
      (Icc_subset_Icc (by positivity) (by rw [div_le_one (by positivity)]; linarith))
  have hpt : ∀ z ∈ J, |extIccGauss w y| ≤ |w z| +
      (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by
    intro z hz
    have hd := hbvJ.dist_le hy (Ico_subset_Icc_self hz)
    rw [Real.dist_eq, extIccGauss_of_mem_Ico w z.property] at hd
    have htri : |extIccGauss w y| ≤ |w z| + |extIccGauss w y - w z| := by
      simpa using abs_add_le (w z) (extIccGauss w y - w z)
    linarith
  have hint : (ν J).toReal * |extIccGauss w y| ≤
      ∫ z in J, |w z| ∂ν +
        (ν J).toReal *
          (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal := by
    set Vj : ℝ :=
      (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal
    have h1 := setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
      ((integrable_boundedVariationFun w).abs.add (integrable_const Vj)).integrableOn hJ_meas hpt
    have hadd := integral_add (μ := ν.restrict J)
      (integrable_boundedVariationFun w).abs.integrableOn
      (integrableOn_const (C := Vj) (measure_ne_top ν _))
    change ∫ z in J, |extIccGauss w y| ∂ν ≤ ∫ z in J, (|w z| + Vj) ∂ν at h1
    rw [hadd, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h1
    simp only [Measure.real_def] at h1; exact h1
  have hint_le : ∫ z in J, |w z| ∂ν ≤ ∫ z, |w z| ∂ν :=
    setIntegral_le_integral (integrable_boundedVariationFun w).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)
  calc |extIccGauss w y|
      ≤ (∫ z in J, |w z| ∂ν + (ν J).toReal *
          (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) /
          (ν J).toReal := (le_div_iff₀' hJ_pos).mpr hint
    _ = (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
          (1 / (ν J).toReal) * ∫ z in J, |w z| ∂ν := by field_simp [hJ_pos.ne']; ring
    _ ≤ _ := by gcongr

private lemma eVariationOn_gaussWeight_mul_branch_le (w : BV01) (j : ℕ) :
    eVariationOn (fun x ↦ gaussWeight j x * extIccGauss w (gaussBranchPt j x)) (Icc 0 1) ≤
      ENNReal.ofReal (gaussWeightSup j) *
          eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) +
        ENNReal.ofReal (if j < 6 then
            (eVariationOn (extIccGauss w) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
              (1 / (Dynamics.restrictIcoMeasure gaussMeasure
                (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
                ∫ x, |w x| ∂(Dynamics.restrictIcoMeasure gaussMeasure)
          else w.supNorm) * eVariationOn (gaussWeight j) (Icc 0 1) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  let u := extIccGauss w
  let S_j : ℝ := if j < 6 then
      (eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
        (1 / (ν (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
          ∫ x, |w x| ∂ν
    else w.supNorm
  have hS_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ‖u (gaussBranchPt j x)‖ₑ ≤ ENNReal.ofReal S_j := by
    intro x hx; rw [Real.eNorm_eq_ofReal_abs]; apply ENNReal.ofReal_le_ofReal
    have hy := mapsTo_gaussBranchPt j hx
    dsimp only [S_j]; split_ifs
    · exact sup_branch_extIccGauss_le w j hy
    · exact abs_extIccGauss_le_supNorm w (gaussBranchPt j x)
  have hw_bdd : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖gaussWeight j x‖ₑ ≤ ENNReal.ofReal (gaussWeightSup j) := fun x hx ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gaussWeight_nonneg j hx)]
    exact ENNReal.ofReal_le_ofReal (gaussWeight_le_sup j hx)
  have hmul := eVariation_mul_le (f := gaussWeight j) (g := fun x ↦ u (gaussBranchPt j x))
    hw_bdd hS_bdd
  have hcomp : eVariationOn (fun x ↦ u (gaussBranchPt j x)) (Icc 0 1) ≤
      eVariationOn u (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) :=
    eVariationOn.comp_le_of_antitoneOn u (gaussBranchPt j) (antitoneOn_gaussBranchPt j)
      (mapsTo_gaussBranchPt j)
  exact hmul.trans (add_le_add (by gcongr) le_rfl)

/-- Pointwise skew-product Gauss–Kuzmin Markov operator on families `W : G_v → BV([0, 1))`. -/
noncomputable def kestenMarkovFun {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : ℝ) : ℝ :=
  ∑' j : ℕ, gaussWeight j x *
    extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) (gaussBranchPt j x)

/-- Definitional formula for `GenContFract.kestenMarkovFun`. -/
theorem kestenMarkovFun_def {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : ℝ) :
    kestenMarkovFun W g x =
      ∑' j : ℕ, ((1 + x) / ((1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x))) *
        extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g))
          (1 / (1 + (j : ℝ) + x)) := by rfl

private lemma summable_kestenMarkovFun_term {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Summable fun j : ℕ ↦ gaussWeight j x *
      extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) (gaussBranchPt j x) := by
  let M : ℝ := ‖W‖
  have hMaj : Summable fun j : ℕ ↦ gaussWeight j x * M := by
    have h := (summable_genGaussMarkovWeight (N := 1) le_rfl hx).mul_right M
    simpa only [gaussWeight, Nat.cast_one] using h
  refine Summable.of_norm_bounded hMaj fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussWeight_nonneg j hx)]
  have h1 : |extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) (gaussBranchPt j x)| ≤
      (W ((continuantModStep v ((j : ℤ) + 1)).symm g)).supNorm :=
    abs_extIccGauss_le_supNorm _ _
  have h2 : (W ((continuantModStep v ((j : ℤ) + 1)).symm g)).supNorm ≤
      ‖W ((continuantModStep v ((j : ℤ) + 1)).symm g)‖ :=
    BoundedVariationFun.supNorm_le_norm _
  have h3 : ‖W ((continuantModStep v ((j : ℤ) + 1)).symm g)‖ ≤ ‖W‖ :=
    norm_le_pi_norm W _
  exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (gaussWeight_nonneg j hx)

private lemma abs_kestenMarkovFun_le {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kestenMarkovFun W g x| ≤ ‖W‖ := by
  have hsum := summable_kestenMarkovFun_term W g hx
  have hw := hasSum_genGaussMarkovWeight (N := 1) le_rfl hx
  have hpt : ∀ j : ℕ, |gaussWeight j x *
      extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) (gaussBranchPt j x)| ≤
      gaussWeight j x * ‖W‖ := fun j ↦ by
    rw [abs_mul, abs_of_nonneg (gaussWeight_nonneg j hx)]
    exact mul_le_mul_of_nonneg_left
      ((abs_extIccGauss_le_supNorm _ _).trans
        ((BoundedVariationFun.supNorm_le_norm _).trans (norm_le_pi_norm W _)))
      (gaussWeight_nonneg j hx)
  have hw_sum : Summable fun j : ℕ ↦ gaussWeight j x * ‖W‖ := by
    simpa only [gaussWeight, Nat.cast_one] using hw.summable.mul_right ‖W‖
  calc |kestenMarkovFun W g x|
      ≤ ∑' j : ℕ, |gaussWeight j x *
          extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) (gaussBranchPt j x)| :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' j : ℕ, gaussWeight j x * ‖W‖ :=
        hsum.norm.tsum_le_tsum hpt hw_sum
    _ = ‖W‖ := by rw [tsum_mul_right, show (∑' j : ℕ, gaussWeight j x) = 1 from by
        simpa only [gaussWeight, Nat.cast_one] using hw.tsum_eq, one_mul]

private lemma eVariationOn_kestenMarkovFun_term_le {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01) (j : ℕ) :
    ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
      eVariationOn (fun x ↦ gaussWeight j x *
        extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) (gaussBranchPt j x))
        (Icc 0 1) ≤
      ∑ h : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
        (ENNReal.ofReal (gaussWeightSup j) *
            eVariationOn (extIccGauss (W h)) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) +
          ENNReal.ofReal (if j < 6 then
              (eVariationOn (extIccGauss (W h))
                (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
                (1 / (Dynamics.restrictIcoMeasure gaussMeasure
                  (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
                  ∫ x, |W h x| ∂(Dynamics.restrictIcoMeasure gaussMeasure)
            else (W h).supNorm) * eVariationOn (gaussWeight j) (Icc 0 1)) := by
  have h1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) ↦
    eVariationOn_gaussWeight_mul_branch_le (W ((continuantModStep v ((j : ℤ) + 1)).symm g)) j
  refine h1.trans_eq ?_
  exact Equiv.sum_comp (continuantModStep v ((j : ℤ) + 1)).symm fun h ↦
    ENNReal.ofReal (gaussWeightSup j) *
        eVariationOn (extIccGauss (W h)) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) +
      ENNReal.ofReal (if j < 6 then
          (eVariationOn (extIccGauss (W h))
            (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal +
            (1 / (Dynamics.restrictIcoMeasure gaussMeasure
              (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal) *
              ∫ x, |W h x| ∂(Dynamics.restrictIcoMeasure gaussMeasure)
        else (W h).supNorm) * eVariationOn (gaussWeight j) (Icc 0 1)

private lemma ennreal_sum_le_of_eventually_le {ι : Type*} [Fintype ι]
    {val : ι → ℝ≥0∞} {F_var : ℕ → ι → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hlsc : ∀ i : ι, ∀ u < val i, ∀ᶠ M in atTop, u < F_var M i)
    (hsum : ∀ M : ℕ, ∑ i : ι, F_var M i ≤ B) :
    ∑ i : ι, val i ≤ B := by
  classical
  by_contra hgt; push Not at hgt
  have hex : ∃ u : ι → ℝ≥0∞,
      (∀ i : ι, (u i = 0 ∧ val i = 0) ∨ u i < val i) ∧ B < ∑ i : ι, u i := by
    by_cases htop : ∃ i₀ : ι, val i₀ = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      refine ⟨fun i ↦ if i = i₀ then B + 1 else 0, fun i ↦ ?_, ?_⟩
      · dsimp only
        by_cases h : i = i₀
        · right; rw [ite_eq_left h, h, hi₀]
          exact ENNReal.add_lt_top.mpr ⟨hB.lt_top, ENNReal.one_lt_top⟩
        · rw [ite_eq_right h]
          by_cases hv0 : val i = 0
          · exact Or.inl ⟨rfl, hv0⟩
          · exact Or.inr (pos_iff_ne_zero.mpr hv0)
      · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀)]
        exact ENNReal.lt_add_right hB one_ne_zero
    · push Not at htop
      let valR : ι → ℝ := fun i ↦ (val i).toReal
      let BR : ℝ := B.toReal
      have hB_eq : B = ENNReal.ofReal BR := (ENNReal.ofReal_toReal hB).symm
      have hval_eq : ∀ i : ι, val i = ENNReal.ofReal (valR i) := fun i ↦
        (ENNReal.ofReal_toReal (htop i)).symm
      have hS_R : BR < ∑ i : ι, valR i := by
        rw [← ENNReal.toReal_sum fun i _ ↦ htop i]
        exact ENNReal.toReal_strict_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ htop i) hgt
      let Spos : Finset ι := Finset.univ.filter fun i ↦ 0 < valR i
      have hSpos_ne : Spos.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : ∀ i : ι, valR i = 0 := fun i ↦ by
          have h1 : i ∉ Spos := hemp ▸ Finset.notMem_empty i
          rw [Finset.mem_filter] at h1
          exact le_antisymm (not_lt.mp fun h ↦ h1 ⟨Finset.mem_univ i, h⟩) ENNReal.toReal_nonneg
        have hB0 : 0 ≤ BR := ENNReal.toReal_nonneg
        have hsum0 : ∑ i : ι, valR i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
        linarith
      set δ : ℝ := ((∑ i : ι, valR i) - BR) / (2 * (Spos.card : ℝ))
      have hδ_pos : 0 < δ := by
        have hc : (0 : ℝ) < Spos.card := Nat.cast_pos.mpr hSpos_ne.card_pos
        exact div_pos (sub_pos.mpr hS_R) (mul_pos two_pos hc)
      let uR : ι → ℝ := fun i ↦ if i ∈ Spos then max 0 (valR i - δ) else 0
      have hsum_ge : BR < ∑ i : ι, uR i := by
        have hval_sum : ∑ i : ι, valR i = ∑ i ∈ Spos, valR i := by
          rw [← Finset.sum_subset (Finset.subset_univ Spos)]
          intro i _ hi
          exact le_antisymm (not_lt.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            ENNReal.toReal_nonneg
        have hu_sum : ∑ i : ι, uR i = ∑ i ∈ Spos, max 0 (valR i - δ) := by
          have h1 : ∑ i : ι, uR i = ∑ i ∈ Spos, uR i := by
            rw [← Finset.sum_subset (Finset.subset_univ Spos)]
            intro i _ hi; dsimp only [uR]; exact ite_eq_right hi
          rw [h1]
          exact Finset.sum_congr rfl fun i hi ↦ by dsimp only [uR]; exact ite_eq_left hi
        have hle_sum : ∑ i : ι, valR i - (Spos.card : ℝ) * δ ≤ ∑ i : ι, uR i := by
          rw [hval_sum, hu_sum]
          calc ∑ i ∈ Spos, valR i - (Spos.card : ℝ) * δ
              = ∑ i ∈ Spos, (valR i - δ) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ Spos, max 0 (valR i - δ) :=
                Finset.sum_le_sum fun i _ ↦ le_max_right _ _
        have hδ_eq : (Spos.card : ℝ) * δ = ((∑ i : ι, valR i) - BR) / 2 := by
          have hc : (Spos.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hSpos_ne.card_pos).ne'
          dsimp only [δ]; field_simp [hc]
        linarith
      refine ⟨fun i ↦ ENNReal.ofReal (uR i), fun i ↦ ?_, ?_⟩
      · dsimp only [uR]
        by_cases hi : i ∈ Spos
        · right; rw [ite_eq_left hi, hval_eq i]
          have hpos : 0 < valR i := (Finset.mem_filter.mp hi).2
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (max_lt hpos (by linarith))
        · rw [ite_eq_right hi]
          have hv0 : valR i = 0 := le_antisymm
            (not_lt.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            ENNReal.toReal_nonneg
          left; exact ⟨ENNReal.ofReal_zero, by rw [hval_eq i, hv0, ENNReal.ofReal_zero]⟩
      · have hu_nn : ∀ i : ι, 0 ≤ uR i := fun i ↦ by
          dsimp only [uR]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
        rw [hB_eq, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hu_nn i]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hsum_ge)).mpr hsum_ge
  obtain ⟨u, hu_lt, hu_sum⟩ := hex
  have hev_i : ∀ i : ι, ∀ᶠ M in atTop, u i ≤ F_var M i := fun i ↦ by
    rcases hu_lt i with ⟨hu0, _⟩ | hlt
    · exact Eventually.of_forall fun _ ↦ by rw [hu0]; exact bot_le
    · exact (hlsc i (u i) hlt).mono fun _ h ↦ h.le
  have hev_all : ∀ᶠ M in atTop, ∀ i : ι, u i ≤ F_var M i :=
    Filter.eventually_all.mpr hev_i
  obtain ⟨M₀, hM₀⟩ := hev_all.exists
  have hsum_le : ∑ i : ι, u i ≤ ∑ i : ι, F_var M₀ i :=
    Finset.sum_le_sum fun i _ ↦ hM₀ i
  exact absurd (hu_sum.trans_le (hsum_le.trans (hsum M₀))) (lt_irrefl _)

private lemma sum_eVariationOn_kestenMarkovFun_Icc_le {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01) :
    ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
      eVariationOn (kestenMarkovFun W g) (Icc 0 1) ≤
        ENNReal.ofReal ((19 / 24 : ℝ) * (∑ h, (W h).variation) +
          gaussMarkovLasotaYorkeConst *
            ∑ h, ∫ x, |W h x| ∂(Dynamics.restrictIcoMeasure gaussMeasure)) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  let T : G → ℕ → ℝ → ℝ := fun g j x ↦
    gaussWeight j x * extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g))
      (gaussBranchPt j x)
  let F : G → ℕ → ℝ → ℝ := fun g M x ↦ ∑ j ∈ Finset.range M, T g j x
  have hF_lim : ∀ g : G, ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun M ↦ F g M x) atTop (𝓝 (kestenMarkovFun W g x)) := fun g x hx ↦ by
    change Tendsto (fun M ↦ ∑ j ∈ Finset.range M, T g j x) atTop (𝓝 (∑' j : ℕ, T g j x))
    exact (summable_kestenMarkovFun_term W g hx).hasSum.tendsto_sum_nat
  let V : G → ℕ → ℝ := fun h j ↦
    (eVariationOn (extIccGauss (W h)) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal
  have hV_fin : ∀ (h : G) (j : ℕ),
      eVariationOn (extIccGauss (W h)) (Icc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) ≠ ⊤ :=
    fun h j ↦ ne_top_of_le_ne_top (boundedVariationOn_extIccGauss_Icc (W h))
      (eVariationOn.mono _ (Icc_subset_Icc (by positivity)
        (by rw [div_le_one (by positivity)]; linarith)))
  have hV_sum : ∀ (h : G) (M : ℕ), ∑ j ∈ Finset.range M, V h j ≤ (W h).variation := fun h M ↦ by
    have h1 := sum_eVariationOn_Icc_branches_le (extIccGauss (W h)) M
    rw [← ENNReal.toReal_sum (fun j _ ↦ hV_fin h j)]
    exact (ENNReal.toReal_mono (boundedVariationOn_extIccGauss_Icc (W h)) h1).trans_eq
      (congrArg ENNReal.toReal (eVariationOn_extIccGauss_Icc (W h)))
  have hW_nn : ∀ j : ℕ, 0 ≤ gaussWeightVar j := fun j ↦ by
    dsimp only [gaussWeightVar]; split_ifs <;> positivity
  have hSup_nn : ∀ j : ℕ, 0 ≤ gaussWeightSup j := fun j ↦ by
    dsimp only [gaussWeightSup]; split_ifs <;> norm_num
  let μJ : ℕ → ℝ := fun j ↦
    (ν (Subtype.val ⁻¹' Set.Ico (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)))).toReal
  let S : G → ℕ → ℝ := fun h j ↦
    if j < 6 then V h j + (1 / μJ j) * ∫ x, |W h x| ∂ν else (W h).supNorm
  let term : G → ℕ → ℝ := fun h j ↦ gaussWeightSup j * V h j + S h j * gaussWeightVar j
  have hS_nn : ∀ h j, 0 ≤ S h j := fun h j ↦ by
    dsimp only [S]; split_ifs
    · exact add_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (one_div_nonneg.mpr (gaussMeasure_Ico_branch_pos j).le)
          (integral_nonneg fun _ ↦ abs_nonneg _))
    · exact (W h).supNorm_nonneg
  have hterm_nn : ∀ h j, 0 ≤ term h j := fun h j ↦
    add_nonneg (mul_nonneg (hSup_nn j) ENNReal.toReal_nonneg) (mul_nonneg (hS_nn h j) (hW_nn j))
  have hF_sum : ∀ M : ℕ, ∑ g : G, eVariationOn (F g M) (Icc 0 1) ≤
      ENNReal.ofReal ((19 / 24 : ℝ) * (∑ h : G, (W h).variation) +
        gaussMarkovLasotaYorkeConst * ∑ h : G, ∫ x, |W h x| ∂ν) := fun M ↦ by
    have h1 : ∀ g : G, eVariationOn (F g M) (Icc 0 1) ≤
        ∑ j ∈ Finset.range M, eVariationOn (T g j) (Icc 0 1) := by
      intro g; induction M with
      | zero =>
        have h0 : F g 0 = fun _ ↦ (0 : ℝ) := by ext x; simp [F]
        rw [h0, eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2)]
        simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have heq : F g (M + 1) = F g M + T g M := by ext x; simp [F, Finset.sum_range_succ]
        rw [heq]; exact eVariationOn.add_le.trans (add_le_add ih le_rfl)
    have h2 : ∑ g : G, eVariationOn (F g M) (Icc 0 1) ≤
        ∑ j ∈ Finset.range M, ∑ g : G, eVariationOn (T g j) (Icc 0 1) :=
      (Finset.sum_le_sum fun g _ ↦ h1 g).trans_eq Finset.sum_comm
    have h3 : ∀ j : ℕ, ∑ g : G, eVariationOn (T g j) (Icc 0 1) ≤
        ∑ h : G, ENNReal.ofReal (term h j) := fun j ↦ by
      refine (eVariationOn_kestenMarkovFun_term_le W j).trans (Finset.sum_le_sum fun h _ ↦ ?_)
      rw [ENNReal.ofReal_add (mul_nonneg (hSup_nn j) ENNReal.toReal_nonneg)
          (mul_nonneg (hS_nn h j) (hW_nn j)),
        ENNReal.ofReal_mul (hSup_nn j), ENNReal.ofReal_mul (hS_nn h j),
        ENNReal.ofReal_toReal (hV_fin h j)]
      exact add_le_add le_rfl (by gcongr; exact eVariationOn_gaussWeight_le j)
    refine h2.trans ((Finset.sum_le_sum fun j _ ↦ h3 j).trans ?_)
    rw [Finset.sum_comm]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hterm_nn _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn h j)]
    apply ENNReal.ofReal_le_ofReal
    have hper : ∀ h : G, ∑ j ∈ Finset.range M, term h j ≤
        (19 / 24 : ℝ) * (W h).variation +
          gaussMarkovLasotaYorkeConst * ∫ x, |W h x| ∂ν := fun h ↦ by
      have hIabs_nn : 0 ≤ ∫ x, |W h x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
      have hsup_le : (W h).supNorm ≤ (W h).variation + ∫ x, |W h x| ∂ν :=
        supNorm_le_variation_add_integral_abs (ν := ν) (W h)
      have hsplit : ∀ j : ℕ, term h j ≤
          (2 / 3) * V h j + (if j < 6 then (gaussWeightVar j / μJ j) * ∫ x, |W h x| ∂ν else 0) +
            (if 6 ≤ j then gaussWeightVar j else 0) * ((W h).variation + ∫ x, |W h x| ∂ν) :=
        fun j ↦ by
        dsimp only [term, S]
        by_cases hj6 : j < 6
        · simp only [hj6, ↓reduceIte, show ¬ 6 ≤ j by omega, zero_mul, add_zero]
          have h1' : gaussWeightSup j * V h j + V h j * gaussWeightVar j =
              (gaussWeightSup j + gaussWeightVar j) * V h j := by ring
          have h2' : (gaussWeightSup j + gaussWeightVar j) * V h j ≤ (2 / 3) * V h j :=
            mul_le_mul_of_nonneg_right (gaussWeightSup_add_var_le j) ENNReal.toReal_nonneg
          have h3' : ((1 / μJ j) * ∫ x, |W h x| ∂ν) * gaussWeightVar j =
              (gaussWeightVar j / μJ j) * ∫ x, |W h x| ∂ν := by ring
          linarith [add_mul (V h j) ((1 / μJ j) * ∫ x, |W h x| ∂ν) (gaussWeightVar j)]
        · simp only [hj6, ↓reduceIte, show 6 ≤ j by omega]
          have h1' : gaussWeightSup j * V h j ≤ (2 / 3) * V h j :=
            mul_le_mul_of_nonneg_right (gaussWeightSup_le_two_thirds j) ENNReal.toReal_nonneg
          have h2' : (W h).supNorm * gaussWeightVar j ≤
              gaussWeightVar j * ((W h).variation + ∫ x, |W h x| ∂ν) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsup_le (hW_nn j)
          linarith
      have hsum_term := Finset.sum_le_sum fun j (_ : j ∈ Finset.range M) ↦ hsplit j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_term
      have hfactor :
          (∑ j ∈ Finset.range M,
              if j < 6 then (gaussWeightVar j / μJ j) * ∫ x, |W h x| ∂ν else 0) =
            (∑ j ∈ Finset.range M, if j < 6 then gaussWeightVar j / μJ j else 0) *
              ∫ x, |W h x| ∂ν := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hfactor] at hsum_term
      have hfirst : (2 / 3 : ℝ) * ∑ j ∈ Finset.range M, V h j ≤ (2 / 3) * (W h).variation :=
        mul_le_mul_of_nonneg_left (hV_sum h M) (by norm_num)
      have hB_sum : ∑ j ∈ Finset.range M, (if j < 6 then gaussWeightVar j / μJ j else 0) ≤
          gaussMarkovLasotaYorkeConst - 1 / 8 := by
        have hB_eq : gaussMarkovLasotaYorkeConst - 1 / 8 =
            ∑ j ∈ Finset.range 6, gaussWeightVar j / μJ j := by
          rw [gaussMarkovLasotaYorkeConst_def, add_sub_cancel_left]; rfl
        rw [hB_eq, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_range]; exact hj.2
        · exact div_nonneg (hW_nn j) (gaussMeasure_Ico_branch_pos j).le
      have hB_part : (∑ j ∈ Finset.range M, (if j < 6 then gaussWeightVar j / μJ j else 0)) *
          ∫ x, |W h x| ∂ν ≤ (gaussMarkovLasotaYorkeConst - 1 / 8) * ∫ x, |W h x| ∂ν :=
        mul_le_mul_of_nonneg_right hB_sum hIabs_nn
      have htail_mul := mul_le_mul_of_nonneg_right (sum_gaussWeightVar_tail_le M)
        (add_nonneg (W h).variation_nonneg hIabs_nn)
      have h_var_coeff : (2 / 3 : ℝ) * (W h).variation + (1 / 8) * (W h).variation =
          (19 / 24 : ℝ) * (W h).variation := by ring
      linarith [hsum_term, hfirst, hB_part, htail_mul, h_var_coeff]
    calc ∑ h : G, ∑ j ∈ Finset.range M, term h j
        ≤ ∑ h : G, ((19 / 24 : ℝ) * (W h).variation +
            gaussMarkovLasotaYorkeConst * ∫ x, |W h x| ∂ν) := Finset.sum_le_sum fun h _ ↦ hper h
      _ = (19 / 24 : ℝ) * (∑ h : G, (W h).variation) +
            gaussMarkovLasotaYorkeConst * ∑ h : G, ∫ x, |W h x| ∂ν := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact ennreal_sum_le_of_eventually_le ENNReal.ofReal_ne_top
    (fun g u hu ↦ eVariationOn.lowerSemicontinuous_aux (hF_lim g) hu) hF_sum

private lemma boundedVariationOn_kestenMarkovFun_Ico {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    BoundedVariationOn (fun x : Ico01 ↦ kestenMarkovFun W g x.val) univ := by
  have h1 := sum_eVariationOn_kestenMarkovFun_Icc_le W
  have h2 : eVariationOn (kestenMarkovFun W g) (Icc 0 1) ≤
      ∑ h, eVariationOn (kestenMarkovFun W h) (Icc 0 1) :=
    Finset.single_le_sum (f := fun h ↦ eVariationOn (kestenMarkovFun W h) (Icc 0 1))
      (fun _ _ ↦ bot_le) (Finset.mem_univ g)
  have hsub : eVariationOn (fun x : Ico01 ↦ kestenMarkovFun W g x.val) univ ≤
      eVariationOn (kestenMarkovFun W g) (Icc 0 1) := by
    rw [eVariationOn_subtype_eq]; exact eVariationOn.mono _ Ico_subset_Icc_self
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub.trans (h2.trans h1))

/-- The skew-product Gauss–Kuzmin Markov operator `kestenMarkovCLM v` acting on
`({p // p ∈ admissibleModPairs v} → BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)`. -/
noncomputable def kestenMarkovCLM (v : ℕ) :
    ({p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) →L[ℝ]
      ({p : Fin v × Fin v // p ∈ admissibleModPairs v} →
        BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun W g ↦ ⟨fun x ↦ kestenMarkovFun W g x.val,
        boundedVariationOn_kestenMarkovFun_Ico W g⟩
      map_add' := fun W₁ W₂ ↦ by
        ext g x
        simp only [BoundedVariationFun.mk_apply, Pi.add_apply, BoundedVariationFun.add_apply]
        change kestenMarkovFun (W₁ + W₂) g x.val =
            kestenMarkovFun W₁ g x.val + kestenMarkovFun W₂ g x.val
        have hs₁ := summable_kestenMarkovFun_term W₁ g (Ico_subset_Icc_self x.property)
        have hs₂ := summable_kestenMarkovFun_term W₂ g (Ico_subset_Icc_self x.property)
        unfold kestenMarkovFun
        rw [← (hs₁.hasSum.add hs₂.hasSum).tsum_eq]
        refine tsum_congr fun j ↦ ?_
        rw [Pi.add_apply, extIccGauss_add, mul_add]
      map_smul' := fun c W ↦ by
        ext g x
        simp only [BoundedVariationFun.mk_apply, Pi.smul_apply, BoundedVariationFun.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        change kestenMarkovFun (c • W) g x.val = c * kestenMarkovFun W g x.val
        unfold kestenMarkovFun
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [Pi.smul_apply, extIccGauss_smul]; ring }
    (1 + (admissibleModPairCard v : ℝ) * ((19 / 24 : ℝ) + gaussMarkovLasotaYorkeConst))
    fun W ↦ by
      let ν := Dynamics.restrictIcoMeasure gaussMeasure
      have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
      let PW : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01 :=
        fun g ↦ ⟨fun x ↦ kestenMarkovFun W g x.val, boundedVariationOn_kestenMarkovFun_Ico W g⟩
      change ‖PW‖ ≤
        (1 + (admissibleModPairCard v : ℝ) * ((19 / 24 : ℝ) + gaussMarkovLasotaYorkeConst)) * ‖W‖
      rw [pi_norm_le_iff_of_nonneg (by
        have hB : 0 ≤ gaussMarkovLasotaYorkeConst := gaussMarkovLasotaYorkeConst_pos.le
        positivity)]
      intro g
      have hsup : (PW g).supNorm ≤ ‖W‖ :=
        (BoundedVariationFun.supNorm_le_iff (norm_nonneg W)).mpr fun x ↦ by
          simpa only [Real.norm_eq_abs, PW, BoundedVariationFun.mk_apply] using
            abs_kestenMarkovFun_le W g (Ico_subset_Icc_self x.property)
      have hvar_sub :
          eVariationOn (PW g) univ ≤ eVariationOn (kestenMarkovFun W g) (Icc 0 1) := by
        change eVariationOn (fun x : Ico01 ↦ kestenMarkovFun W g x.val) univ ≤ _
        rw [eVariationOn_subtype_eq]; exact eVariationOn.mono _ Ico_subset_Icc_self
      have hsum_var : ∑ h, (W h).variation ≤ (admissibleModPairCard v : ℝ) * ‖W‖ := by
        calc ∑ h, (W h).variation ≤ ∑ _h : {p : Fin v × Fin v // p ∈ admissibleModPairs v}, ‖W‖ :=
              Finset.sum_le_sum fun h _ ↦ (W h).variation_le_norm.trans (norm_le_pi_norm W h)
          _ = (admissibleModPairCard v : ℝ) * ‖W‖ := by
              rw [Finset.sum_const, Finset.card_univ, fintypeCard_admissibleModPairs, nsmul_eq_mul]
      have hsum_L1 : ∑ h, ∫ x, |W h x| ∂ν ≤ (admissibleModPairCard v : ℝ) * ‖W‖ := by
        calc ∑ h, ∫ x, |W h x| ∂ν ≤ ∑ _h : {p : Fin v × Fin v // p ∈ admissibleModPairs v}, ‖W‖ :=
              Finset.sum_le_sum fun h _ ↦ by
                calc ∫ x, |W h x| ∂ν ≤ ∫ _, (W h).supNorm ∂ν :=
                      integral_mono (integrable_boundedVariationFun (W h)).norm
                        (integrable_const _) fun x ↦ by
                        simpa only [Real.norm_eq_abs] using (W h).norm_apply_le_supNorm x
                  _ = (W h).supNorm := by rw [integral_const, probReal_univ, one_smul]
                  _ ≤ ‖W h‖ := (W h).supNorm_le_norm
                  _ ≤ ‖W‖ := norm_le_pi_norm W h
          _ = (admissibleModPairCard v : ℝ) * ‖W‖ := by
              rw [Finset.sum_const, Finset.card_univ, fintypeCard_admissibleModPairs, nsmul_eq_mul]
      have hIabs_nn : 0 ≤ ∑ h, ∫ x, |W h x| ∂ν :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
      have hvar_nn : 0 ≤ ∑ h, (W h).variation :=
        Finset.sum_nonneg fun _ _ ↦ BoundedVariationFun.variation_nonneg _
      have hvar : (PW g).variation ≤ (19 / 24 : ℝ) * (∑ h, (W h).variation) +
          gaussMarkovLasotaYorkeConst * ∑ h, ∫ x, |W h x| ∂ν := by
        rw [BoundedVariationFun.variation_def]
        refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg (by norm_num) hvar_nn)
          (mul_nonneg gaussMarkovLasotaYorkeConst_pos.le hIabs_nn)) ?_
        exact hvar_sub.trans
          ((Finset.single_le_sum (f := fun h ↦ eVariationOn (kestenMarkovFun W h) (Icc 0 1))
            (fun _ _ ↦ bot_le) (Finset.mem_univ g)).trans
            (sum_eVariationOn_kestenMarkovFun_Icc_le W))
      rw [(PW g).norm_def]
      have hB0 : 0 ≤ gaussMarkovLasotaYorkeConst := gaussMarkovLasotaYorkeConst_pos.le
      nlinarith

/-- Definitional formula for `GenContFract.kestenMarkovCLM`. -/
theorem kestenMarkovCLM_def (v : ℕ)
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : Set.Ico (0 : ℝ) 1) :
    kestenMarkovCLM v W g x = kestenMarkovFun W g x.val := by rfl

@[simp, grind =]
theorem kestenMarkovCLM_apply (v : ℕ)
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : Set.Ico (0 : ℝ) 1) :
    kestenMarkovCLM v W g x = kestenMarkovFun W g x.val := by rfl

/-- Constant unit family `1` on `G_v → BV([0, 1))`. -/
noncomputable def kestenUnitFamily (v : ℕ) :
    {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
  fun _ ↦ BoundedVariationFun.const 1

/-- Definitional formula for `GenContFract.kestenUnitFamily`. -/
theorem kestenUnitFamily_def (v : ℕ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) :
    kestenUnitFamily v g = BoundedVariationFun.const 1 := by rfl

@[simp, grind =]
theorem kestenUnitFamily_apply (v : ℕ)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (x : Set.Ico (0 : ℝ) 1) :
    kestenUnitFamily v g x = 1 := by rfl

/-- `kestenMarkovCLM v` fixes the constant unit family `kestenUnitFamily v`. -/
theorem kestenMarkovCLM_unit (v : ℕ) :
    kestenMarkovCLM v (kestenUnitFamily v) = kestenUnitFamily v := by
  ext g x
  rw [kestenMarkovCLM_apply, kestenUnitFamily_apply, kestenMarkovFun_def]
  have hw := hasSum_genGaussMarkovWeight (N := 1) le_rfl (Ico_subset_Icc_self x.property)
  have hcongr : (fun j : ℕ ↦ ((1 + x.val) / ((1 + (j : ℝ) + x.val) * (1 + (j : ℝ) + 1 + x.val))) *
      extIccGauss (kestenUnitFamily v ((continuantModStep v ((j : ℤ) + 1)).symm g))
        (1 / (1 + (j : ℝ) + x.val))) =
      fun j : ℕ ↦ ((1 + x.val) / ((1 + (j : ℝ) + x.val) * (1 + (j : ℝ) + 1 + x.val))) := by
    ext j
    have hy : 1 / (1 + (j : ℝ) + x.val) ∈ Icc (0 : ℝ) 1 := by
      have h := mapsTo_gaussBranchPt j (Ico_subset_Icc_self x.property)
      rw [gaussBranchPt] at h
      exact ⟨(by positivity : 0 ≤ 1 / ((j : ℝ) + 2)).trans h.1,
        h.2.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
    rw [kestenUnitFamily_def, extIccGauss_const 1 hy, mul_one]
  rw [hcongr]
  simpa only [Nat.cast_one] using hw.tsum_eq

/-- `kestenMarkovCLM v` preserves pointwise nonnegativity across all fibers. -/
theorem kestenMarkovCLM_nonneg {v : ℕ}
    {W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ}
    (hW : ∀ g x, 0 ≤ W g x) (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v})
    (x : Set.Ico (0 : ℝ) 1) : 0 ≤ kestenMarkovCLM v W g x := by
  rw [kestenMarkovCLM_apply, kestenMarkovFun_def]
  exact tsum_nonneg fun j ↦
    mul_nonneg (gaussWeight_nonneg j (Ico_subset_Icc_self x.property)) (extIccGauss_nonneg (hW _) _)

/-- Normalized joint expectation `I_v(W) = (1 / k(v)) * ∑_{g ∈ G_v} ∫ W_g dν₁` on
`G_v → BV([0, 1))`. -/
noncomputable def kestenJointIntegral (v : ℕ) :
    ({p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) →L[ℝ] ℝ :=
  have : IsProbabilityMeasure (Dynamics.restrictIcoMeasure gaussMeasure) :=
    isProbabilityMeasure_restrictIco_gauss
  ((admissibleModPairCard v : ℝ)⁻¹) •
    ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
      (bvIntegralCLM (Dynamics.restrictIcoMeasure gaussMeasure)).comp
        (ContinuousLinearMap.proj g)

/-- Definitional formula for `GenContFract.kestenJointIntegral`. -/
theorem kestenJointIntegral_def (v : ℕ)
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    kestenJointIntegral v W =
      (admissibleModPairCard v : ℝ)⁻¹ *
        ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
          ∫ x, W g x ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  have : IsProbabilityMeasure (Dynamics.restrictIcoMeasure gaussMeasure) :=
    isProbabilityMeasure_restrictIco_gauss
  simp only [kestenJointIntegral, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    bvIntegralCLM_apply, smul_eq_mul]

/-- `kestenJointIntegral v` evaluates to `1` on `kestenUnitFamily v` for `v ≥ 2`. -/
theorem kestenJointIntegral_unit {v : ℕ} (hv : 2 ≤ v) :
    kestenJointIntegral v (kestenUnitFamily v) = 1 := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  have hpos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  rw [kestenJointIntegral_def]
  have hsum : ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
      ∫ x, kestenUnitFamily v g x ∂ν = (admissibleModPairCard v : ℝ) := by
    simp [kestenUnitFamily_apply, probReal_univ]
  rw [hsum, inv_mul_cancel₀ hpos.ne']


/-- **Joint Lasota–Yorke inequality** for `GenContFract.kestenMarkovCLM v` with contraction
factor `19 / 24`. -/
theorem sum_variation_kestenMarkovCLM_le (v : ℕ)
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}, (kestenMarkovCLM v W g).variation ≤
      (19 / 24 : ℝ) * ∑ h : {p : Fin v × Fin v // p ∈ admissibleModPairs v}, (W h).variation +
        gaussMarkovLasotaYorkeConst *
          ∑ h : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
            ∫ x, |W h x| ∂(Dynamics.restrictIcoMeasure gaussMeasure) := by
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hIabs_nn : 0 ≤ ∑ h : G, ∫ x, |W h x| ∂ν :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hvar_nn : 0 ≤ ∑ h : G, (W h).variation :=
    Finset.sum_nonneg fun _ _ ↦ BoundedVariationFun.variation_nonneg _
  have hsub : ∀ g : G, eVariationOn (kestenMarkovCLM v W g) univ ≤
      eVariationOn (kestenMarkovFun W g) (Icc 0 1) := fun g ↦ by
    rw [eVariationOn.congr (f := ⇑(kestenMarkovCLM v W g))
      (g := fun x : Ico01 ↦ kestenMarkovFun W g x.val)
      (fun x _ ↦ kestenMarkovCLM_apply v W g x), eVariationOn_subtype_eq]
    exact eVariationOn.mono _ Ico_subset_Icc_self
  have hfin : ∀ g : G, eVariationOn (kestenMarkovCLM v W g) univ ≠ ⊤ :=
    fun g ↦ (kestenMarkovCLM v W g).eVariationOn_ne_top
  calc ∑ g : G, (kestenMarkovCLM v W g).variation
      = (∑ g : G, eVariationOn (kestenMarkovCLM v W g) univ).toReal := by
        simp_rw [BoundedVariationFun.variation_def]
        exact (ENNReal.toReal_sum fun g _ ↦ hfin g).symm
    _ ≤ (∑ g : G, eVariationOn (kestenMarkovFun W g) (Icc 0 1)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (sum_eVariationOn_kestenMarkovFun_Icc_le W)) (Finset.sum_le_sum fun g _ ↦ hsub g)
    _ ≤ (19 / 24 : ℝ) * ∑ h : G, (W h).variation +
          gaussMarkovLasotaYorkeConst * ∑ h : G, ∫ x, |W h x| ∂ν :=
        ENNReal.toReal_le_of_le_ofReal
          (add_nonneg (mul_nonneg (by norm_num) hvar_nn)
            (mul_nonneg gaussMarkovLasotaYorkeConst_pos.le hIabs_nn))
          (sum_eVariationOn_kestenMarkovFun_Icc_le W)


/-- Single-branch lower bound for `GenContFract.kestenMarkovCLM v` on nonnegative families. -/
theorem kestenMarkovCLM_ge_single_branch {v : ℕ} (d : ℕ) (hd : 1 ≤ d)
    {W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ}
    (hW : ∀ g y, 0 ≤ W g y)
    (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v})
    {x : Set.Ico (0 : ℝ) 1} (hx : 0 < x.val ∨ 2 ≤ d) :
    ∃ (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1),
      y = gaussBranch (d : ℝ) x.val ∧ 0 < y ∧
      (1 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) *
        W ((continuantModStep v (d : ℤ)).symm g) ⟨y, hy⟩ ≤ kestenMarkovCLM v W g x := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdx_pos : 0 < (d : ℝ) + x.val := by linarith [x.property.1]
  have hy_pos : 0 < gaussBranch (d : ℝ) x.val := by
    rw [gaussBranch_eq_inv]; exact inv_pos.mpr hdx_pos
  have hy_lt1 : gaussBranch (d : ℝ) x.val < 1 := by
    rw [gaussBranch_eq_inv]
    refine inv_lt_one_of_one_lt₀ ?_
    rcases hx with hx0 | hd2
    · linarith
    · have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith [x.property.1]
  have hy_mem : gaussBranch (d : ℝ) x.val ∈ Set.Ico (0 : ℝ) 1 := ⟨hy_pos.le, hy_lt1⟩
  refine ⟨gaussBranch (d : ℝ) x.val, hy_mem, rfl, hy_pos, ?_⟩
  rw [kestenMarkovCLM_apply, kestenMarkovFun_def]
  have hsum : Summable fun j : ℕ ↦
      ((1 + x.val) / ((1 + (j : ℝ) + x.val) * (1 + (j : ℝ) + 1 + x.val))) *
        extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm g))
          (1 / (1 + (j : ℝ) + x.val)) :=
    summable_kestenMarkovFun_term W g (Ico_subset_Icc_self x.property)
  have hterm_ge := hsum.le_tsum (d - 1) fun j _ ↦
    mul_nonneg (gaussWeight_nonneg j (Ico_subset_Icc_self x.property)) (extIccGauss_nonneg (hW _) _)
  have hsub : 1 + ((d - 1 : ℕ) : ℝ) + x.val = (d : ℝ) + x.val := by
    rw [Nat.cast_sub hd, Nat.cast_one]; linarith
  have hstep_idx : (((d - 1 : ℕ) : ℤ) + 1) = (d : ℤ) := by omega
  have hbr : (1 : ℝ) / (1 + ((d - 1 : ℕ) : ℝ) + x.val) = gaussBranch (d : ℝ) x.val := by
    rw [hsub, gaussBranch_def, genGaussBranch_def, one_div]
  have hw_ge : 1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) ≤ gaussWeight (d - 1) x.val := by
    rw [gaussWeight, hsub]
    have h1 : 1 + ((d - 1 : ℕ) : ℝ) + 1 + x.val = (d : ℝ) + 1 + x.val := by linarith
    rw [h1, div_le_div_iff₀ (by positivity) (by nlinarith [x.property.1])]
    have hden_le : ((d : ℝ) + x.val) * ((d : ℝ) + 1 + x.val) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 2) :=
      mul_le_mul (by linarith [x.property.2]) (by linarith [x.property.2])
          (by linarith [x.property.1]) (by linarith)
    have hpos_prod : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 2) := by positivity
    nlinarith [x.property.1, hden_le, hpos_prod]
  have hext : extIccGauss (W ((continuantModStep v (((d - 1 : ℕ) : ℤ) + 1)).symm g))
      (1 / (1 + ((d - 1 : ℕ) : ℝ) + x.val)) =
      W ((continuantModStep v (d : ℤ)).symm g) ⟨gaussBranch (d : ℝ) x.val, hy_mem⟩ := by
    rw [hstep_idx, hbr, extIccGauss_of_mem_Ico _ hy_mem]
  rw [hext] at hterm_ge
  exact (mul_le_mul_of_nonneg_right hw_ge (hW _ _)).trans hterm_ge

private lemma integrableOn_Icc_of_bdd_meas {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    IntegrableOn f (Icc 0 1) :=
  ⟨hf_meas.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded (C := M) measure_Icc_lt_top
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hf_bdd x hx)⟩

private lemma kesten_branch_term_summable_bound {v : ℕ}
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01)
    {Mφ : ℝ} (hM0 : 0 ≤ Mφ) :
    Summable (fun j : ℕ ↦
      2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1)))) ∧
    (∀ (h : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) (ψ : ℝ → ℝ),
      Measurable ψ → (∀ y ∈ Icc (0 : ℝ) 1, |ψ y| ≤ Mφ) → ∀ j : ℕ,
      AEStronglyMeasurable
        (fun y : ℝ ↦ (gaussWeight j y * extIccGauss (W h) (gaussBranchPt j y)) *
          ψ y * gaussKernel y)
        (volume.restrict (Icc 0 1)) ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        |(gaussWeight j y * extIccGauss (W h) (gaussBranchPt j y)) * ψ y * gaussKernel y| ≤
          2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))))) := by
  refine ⟨?_, fun h ψ hψ_meas hψ_bdd j ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · have h0 := (hasSum_genGaussMarkovWeight (N := 1) le_rfl
      ⟨le_rfl, zero_le_one⟩).summable.mul_left (2 * (‖W‖ * Mφ))
    exact h0.congr fun j ↦ by simp only [Nat.cast_one, add_zero]
  · have hw_cont : ContinuousOn (gaussWeight j) (Icc 0 1) := by
      unfold gaussWeight
      exact (continuousOn_const.add continuousOn_id).div
        ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id))
        fun y hy ↦ by positivity [hy.1]
    have hbr_meas : Measurable (gaussBranchPt j) := by
      unfold gaussBranchPt; exact measurable_const.div (measurable_const.add measurable_id)
    have hker_meas : Measurable gaussKernel := by
      have hk : (gaussKernel : ℝ → ℝ) = fun x ↦ (1 + x)⁻¹ := funext gaussKernel_eq_inv
      rw [hk]; exact (measurable_const.add measurable_id).inv
    exact (((hw_cont.aestronglyMeasurable measurableSet_Icc).mul
      ((measurable_extIccGauss _).comp hbr_meas).aestronglyMeasurable).mul
        hψ_meas.aestronglyMeasurable).mul hker_meas.aestronglyMeasurable
  · have hw_nn := gaussWeight_nonneg j hy
    have hw_le : gaussWeight j y ≤ 2 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1)) := by
      rw [gaussWeight]
      have hden_le : (1 + (j : ℝ)) * (1 + (j : ℝ) + 1) ≤
          (1 + (j : ℝ) + y) * (1 + (j : ℝ) + 1 + y) :=
        mul_le_mul (by linarith [hy.1]) (by linarith [hy.1]) (by positivity) (by linarith [hy.1])
      exact (div_le_div_of_nonneg_right (by linarith [hy.2]) (by positivity [hy.1])).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le)
    have hW_le : |extIccGauss (W h) (gaussBranchPt j y)| ≤ ‖W‖ :=
      (abs_extIccGauss_le_supNorm _ _).trans ((W h).supNorm_le_norm.trans (norm_le_pi_norm W h))
    have hψ_le := hψ_bdd y hy
    have hk_le : |gaussKernel y| ≤ 1 := by
      rw [gaussKernel_def, abs_of_pos (genGaussKernel_pos zero_lt_one hy.1)]
      simpa only [inv_one] using genGaussKernel_le_inv zero_lt_one hy.1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw_nn]
    calc gaussWeight j y * |extIccGauss (W h) (gaussBranchPt j y)| * |ψ y| * |gaussKernel y|
        ≤ ((2 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) * ‖W‖ * Mφ) * 1 := by gcongr
      _ = 2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) := by ring

/-- **One-step skew-product Koopman duality** for `GenContFract.kestenMarkovCLM v` with respect to
`gaussMeasure`. -/
theorem kestenMarkovCLM_koopman_step {v : ℕ} (hv : 2 ≤ v)
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    {φ : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → ℝ → ℝ}
    (hφ_meas : ∀ g, Measurable (φ g))
    (hφ_bdd : ∃ M : ℝ, ∀ g, ∀ x ∈ Icc (0 : ℝ) 1, |φ g x| ≤ M) :
    ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
      ∫ x, extIccGauss (W g) x *
        φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x) ∂gaussMeasure =
      ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
        ∫ x, extIccGauss (kestenMarkovCLM v W g) x * φ g x ∂gaussMeasure := by
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  obtain ⟨Mφ, hMφ⟩ := hφ_bdd
  have hg0 : G := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have hM0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ hg0 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hbound_sum, hterm_props⟩ := kesten_branch_term_summable_bound W hM0
  have hker : ∀ y, gaussDensity y = genGaussNormConst 1 * gaussKernel y := fun y ↦ by
    rw [gaussDensity_def, genGaussDensity_def, gaussKernel_def, genGaussKernel_def, div_eq_mul_inv]
  have hker_meas : Measurable gaussKernel := by
    have h : (gaussKernel : ℝ → ℝ) = fun x ↦ (1 + x)⁻¹ := funext gaussKernel_eq_inv
    rw [h]; exact (measurable_const.add measurable_id).inv
  have hL_each : ∀ g : G,
      ∫ x, extIccGauss (W g) x *
          φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x) ∂gaussMeasure =
        genGaussNormConst 1 *
          ∑' j : ℕ, ∫ x in Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)),
            (extIccGauss (W g) x * gaussKernel x) *
              φ (continuantModStep v ((j : ℤ) + 1) g) (gaussMap x) := fun g ↦ by
    rw [integral_gaussMeasure_real]
    have hcongr_Icc :
        (fun x : ℝ ↦ extIccGauss (W g) x *
            φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x) * gaussDensity x) =
          fun x : ℝ ↦ genGaussNormConst 1 *
            (extIccGauss (W g) x * gaussKernel x *
              φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)) := by
      ext x; rw [hker]; ring
    rw [hcongr_Icc, integral_const_mul, ← setIntegral_congr_set Ioc_ae_eq_Icc]
    congr 1
    have hset_eq : ∀ j : ℕ,
        Ioc ((1 : ℝ) / ((1 : ℝ) + (j : ℝ) + 1)) ((1 : ℝ) / ((1 : ℝ) + (j : ℝ))) =
          Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) := fun j ↦ by
      congr 2 <;> ring
    have hU : (⋃ j : ℕ, Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) = Ioc (0 : ℝ) 1 := by
      have h0 := iUnion_Ioc_genGauss_eq_Ioc (K := ℝ) (N := 1) le_rfl
      simpa only [Nat.cast_one, hset_eq] using h0
    have hdisj :
        Pairwise (Disjoint on fun j : ℕ ↦ Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
      have h0 := pairwiseDisjoint_Ioc_genGauss (K := ℝ) 1
      simpa only [Nat.cast_one, hset_eq] using h0
    have h_meas_φstep : Measurable (fun x : ℝ ↦
        φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)) := by
      have hfin : (fun x : ℝ ↦ φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)) =
          fun x ↦ ∑ h : G,
            Set.indicator {y : ℝ | continuantModStep v (cfDigit y 1 : ℤ) g = h}
              (fun y ↦ φ h (gaussMap y)) x := by
        ext x; simp only [Set.indicator, Set.mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      rw [hfin]
      refine Finset.measurable_sum _ fun h _ ↦
        Measurable.indicator ((hφ_meas h).comp measurable_gaussMap) ?_
      exact (measurableSet_singleton h).preimage
        ((Measurable.of_discrete (f := fun n : ℕ ↦ continuantModStep v (n : ℤ) g)).comp
          (measurable_cfDigit 1))
    have h_meas_F : Measurable (fun x : ℝ ↦
        extIccGauss (W g) x * gaussKernel x *
          φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)) :=
      ((measurable_extIccGauss _).mul hker_meas).mul h_meas_φstep
    have h_bdd_F : ∀ x ∈ Icc (0 : ℝ) 1,
        |extIccGauss (W g) x * gaussKernel x *
          φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)| ≤ ‖W‖ * Mφ := fun x hx ↦ by
      have h1 : |extIccGauss (W g) x| ≤ ‖W‖ :=
        (abs_extIccGauss_le_supNorm _ _).trans ((W g).supNorm_le_norm.trans (norm_le_pi_norm W g))
      have h2 : |gaussKernel x| ≤ 1 := by
        rw [gaussKernel_def, abs_of_pos (genGaussKernel_pos zero_lt_one hx.1)]
        simpa only [inv_one] using genGaussKernel_le_inv zero_lt_one hx.1
      have h3 := hMφ (continuantModStep v (cfDigit x 1 : ℤ) g) _ (gaussMap_mem_Icc x)
      rw [abs_mul, abs_mul]
      calc |extIccGauss (W g) x| * |gaussKernel x| *
              |φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x)|
          ≤ (‖W‖ * 1) * Mφ :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg W)) h3 (abs_nonneg _)
              (mul_nonneg (norm_nonneg W) zero_le_one)
        _ = ‖W‖ * Mφ := by ring
    have hInt_Ioc : IntegrableOn (fun x : ℝ ↦
        extIccGauss (W g) x * gaussKernel x *
          φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x))
        (⋃ j : ℕ, Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1))) := by
      rw [hU]; exact (integrableOn_Icc_of_bdd_meas h_meas_F h_bdd_F).mono_set Ioc_subset_Icc_self
    rw [← hU, integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hInt_Ioc]
    refine tsum_congr fun j ↦ setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hdig : cfDigit x 1 = j + 1 := by
      rw [cfDigit_succ, Function.iterate_zero_apply]
      have hfl : gaussDigit x = ((j : ℤ) + 1) := by
        rw [gaussDigit_def]
        refine (genGaussDigit_eq_iff_mem_Ioc hx_pos (by omega : (1 : ℤ) ≤ (j : ℤ) + 1)).mpr ?_
        convert hx using 2 <;> push_cast <;> ring
      rw [hfl]; omega
    rw [hdig, Nat.cast_add, Nat.cast_one]
  have hbranch_pull : ∀ (g : G) (j : ℕ),
      (∫ x in Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)),
          (extIccGauss (W g) x * gaussKernel x) *
            φ (continuantModStep v ((j : ℤ) + 1) g) (gaussMap x)) =
        ∫ y in Icc (0 : ℝ) 1,
          (gaussWeight j y * extIccGauss (W g) (gaussBranchPt j y)) *
            φ (continuantModStep v ((j : ℤ) + 1) g) y * gaussKernel y := fun g j ↦ by
    have himg : genGaussBranch (1 : ℝ) (1 + (j : ℝ)) '' Ioo 0 1 =
        Ioo (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) := by
      rw [image_genGaussBranch_Ioo (K := ℝ) zero_lt_one (by positivity : (0 : ℝ) < 1 + (j : ℝ))]
      congr 2 <;> ring
    have hinj : InjOn (genGaussBranch (1 : ℝ) (1 + (j : ℝ))) (Ioo 0 1) :=
      ((strictAntiOn_genGaussBranch (K := ℝ) zero_lt_one
        (by positivity : (0 : ℝ) < 1 + (j : ℝ))).mono Ioo_subset_Icc_self).injOn
    have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (genGaussBranch (1 : ℝ) (1 + (j : ℝ)))
          (-(1 / ((1 : ℝ) + (j : ℝ) + y) ^ 2)) (Ioo 0 1) y := fun y hy ↦ by
      have hden : (1 : ℝ) + (j : ℝ) + y ≠ 0 := by linarith [hy.1]
      have hfun : genGaussBranch (1 : ℝ) (1 + (j : ℝ)) =
          fun t : ℝ ↦ 1 / ((1 : ℝ) + (j : ℝ) + t) := funext fun t ↦ by
        rw [genGaussBranch_def]
      rw [hfun]
      have hd := (hasDerivAt_const y (1 : ℝ)).div
        ((hasDerivAt_const y ((1 : ℝ) + (j : ℝ))).add (hasDerivAt_id' y)) hden
      convert hd.hasDerivWithinAt using 1
      dsimp only [Pi.add_apply]; ring
    rw [integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← setIntegral_congr_set Ioo_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hmap : gaussMap (genGaussBranch (1 : ℝ) (1 + (j : ℝ)) y) = y := by
      rw [gaussMap_def, show (1 + (j : ℝ) : ℝ) = (((1 : ℤ) + (j : ℤ) : ℤ) : ℝ) by simp]
      exact genGaussMap_genGaussBranch_of_pos zero_lt_one ((1 : ℤ) + j) ⟨hy.1.le, hy.2⟩
    have hbr : genGaussBranch (1 : ℝ) (1 + (j : ℝ)) y = gaussBranchPt j y := by
      rw [genGaussBranch_def, gaussBranchPt]
    have hjac : |-(1 / ((1 : ℝ) + (j : ℝ) + y) ^ 2)| = 1 / (1 + (j : ℝ) + y) ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hy1 : (1 : ℝ) + y ≠ 0 := by linarith [hy.1]
    have hy2 : (1 : ℝ) + (j : ℝ) + y ≠ 0 := by linarith [hy.1]
    have hy3 : (1 : ℝ) + (j : ℝ) + 1 + y ≠ 0 := by linarith [hy.1]
    have hk_y : gaussKernel y = 1 / (1 + y) := by rw [gaussKernel_eq_inv, one_div]
    have hk_br : gaussKernel (gaussBranchPt j y) =
        (1 + (j : ℝ) + y) / (1 + (j : ℝ) + 1 + y) := by
      rw [gaussBranchPt, gaussKernel_eq_inv, one_add_div hy2, inv_div]
      congr 1; ring
    rw [smul_eq_mul, hjac, hmap, hbr, hk_y, hk_br, gaussWeight]
    field_simp [hy1, hy2, hy3]
  have hint_summable : ∀ (h₀ : G) (ψ : ℝ → ℝ),
      Measurable ψ → (∀ y ∈ Icc (0 : ℝ) 1, |ψ y| ≤ Mφ) →
      Summable fun j : ℕ ↦ ∫ y in Icc (0 : ℝ) 1,
        (gaussWeight j y * extIccGauss (W h₀) (gaussBranchPt j y)) * ψ y * gaussKernel y :=
    fun h₀ ψ hψ_m hψ_b ↦ Summable.of_norm_bounded hbound_sum fun j ↦ by
      obtain ⟨hae, hbdd_j⟩ := hterm_props h₀ ψ hψ_m hψ_b j
      calc ‖∫ y in Icc (0 : ℝ) 1,
              (gaussWeight j y * extIccGauss (W h₀) (gaussBranchPt j y)) * ψ y * gaussKernel y‖
          ≤ ∫ y in Icc (0 : ℝ) 1,
              |(gaussWeight j y * extIccGauss (W h₀) (gaussBranchPt j y)) * ψ y * gaussKernel y| :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Icc (0 : ℝ) 1,
              2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) :=
            setIntegral_mono_on
              ⟨hae.norm, .restrict_of_bounded
                (C := 2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))))
                measure_Icc_lt_top (by
                  rw [ae_restrict_iff' measurableSet_Icc]
                  exact Eventually.of_forall fun y hy ↦ by
                    simpa only [Real.norm_eq_abs, abs_abs] using hbdd_j y hy)⟩
              (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hbdd_j
        _ = 2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one,
              sub_zero, one_mul]
  have hsum_L :
      ∑ g : G, ∫ x, extIccGauss (W g) x *
          φ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x) ∂gaussMeasure =
        genGaussNormConst 1 *
          ∑' j : ℕ, ∑ g : G, ∫ y in Icc (0 : ℝ) 1,
            (gaussWeight j y * extIccGauss (W g) (gaussBranchPt j y)) *
              φ (continuantModStep v ((j : ℤ) + 1) g) y * gaussKernel y := by
    have h0 : ∀ g : G, HasSum (fun j : ℕ ↦ ∫ y in Icc (0 : ℝ) 1,
        (gaussWeight j y * extIccGauss (W g) (gaussBranchPt j y)) *
          φ (continuantModStep v ((j : ℤ) + 1) g) y * gaussKernel y)
        (∑' j : ℕ, ∫ x in Ioc (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)),
          (extIccGauss (W g) x * gaussKernel x) *
            φ (continuantModStep v ((j : ℤ) + 1) g) (gaussMap x)) := fun g ↦ by
      have hsumm : Summable fun j : ℕ ↦ ∫ y in Icc (0 : ℝ) 1,
          (gaussWeight j y * extIccGauss (W g) (gaussBranchPt j y)) *
            φ (continuantModStep v ((j : ℤ) + 1) g) y * gaussKernel y := by
        refine Summable.of_norm_bounded hbound_sum fun j ↦ ?_
        obtain ⟨hae, hbdd_j⟩ := hterm_props g (φ (continuantModStep v ((j : ℤ) + 1) g))
          (hφ_meas _) (hMφ _) j
        calc ‖∫ y in Icc (0 : ℝ) 1,
                (gaussWeight j y * extIccGauss (W g) (gaussBranchPt j y)) *
                  φ (continuantModStep v ((j : ℤ) + 1) g) y * gaussKernel y‖
            ≤ ∫ _ in Icc (0 : ℝ) 1,
                2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) :=
              (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
                ⟨hae.norm, .restrict_of_bounded
                  (C := 2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))))
                  measure_Icc_lt_top (by
                    rw [ae_restrict_iff' measurableSet_Icc]
                    exact Eventually.of_forall fun y hy ↦ by
                      simpa only [Real.norm_eq_abs, abs_abs] using hbdd_j y hy)⟩
                (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hbdd_j)
          _ = 2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one,
                sub_zero, one_mul]
      simpa only [hbranch_pull g] using hsumm.hasSum
    rw [Finset.sum_congr rfl fun g _ ↦ hL_each g, ← Finset.mul_sum,
      (hasSum_sum fun g _ ↦ h0 g).tsum_eq]
  have hsum_R :
      ∑ g : G, ∫ x, extIccGauss (kestenMarkovCLM v W g) x * φ g x ∂gaussMeasure =
        genGaussNormConst 1 *
          ∑' j : ℕ, ∑ h : G, ∫ y in Icc (0 : ℝ) 1,
            (gaussWeight j y *
              extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm h)) (gaussBranchPt j y)) *
              φ h y * gaussKernel y := by
    have hR_each : ∀ h : G, HasSum (fun j : ℕ ↦ ∫ y in Icc (0 : ℝ) 1,
        (gaussWeight j y *
          extIccGauss (W ((continuantModStep v ((j : ℤ) + 1)).symm h)) (gaussBranchPt j y)) *
          φ h y * gaussKernel y)
        (∫ y in Icc (0 : ℝ) 1, kestenMarkovFun W h y * φ h y * gaussKernel y) := fun h ↦ by
      refine hasSum_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 1))
        (fun j _ ↦ 2 * (‖W‖ * Mφ) * (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1))))
        (fun j ↦ (hterm_props _ (φ h) (hφ_meas h) (hMφ h) j).1)
        (fun j ↦ ?_) (Eventually.of_forall fun _ ↦ hbound_sum)
        (integrableOn_const (C := ∑' j : ℕ, 2 * (‖W‖ * Mφ) *
          (1 / ((1 + (j : ℝ)) * (1 + (j : ℝ) + 1)))) measure_Icc_lt_top.ne) ?_
      · rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun y hy ↦ by
          simpa only [Real.norm_eq_abs] using (hterm_props _ (φ h) (hφ_meas h) (hMφ h) j).2 y hy
      · rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun y hy ↦
          ((summable_kestenMarkovFun_term W h hy).hasSum.mul_right (φ h y)).mul_right
            (gaussKernel y)
    have hcongr_R : ∀ h : G,
        ∫ x, extIccGauss (kestenMarkovCLM v W h) x * φ h x ∂gaussMeasure =
          genGaussNormConst 1 *
            ∫ y in Icc (0 : ℝ) 1, kestenMarkovFun W h y * φ h y * gaussKernel y := fun h ↦ by
      rw [integral_gaussMeasure_real, ← setIntegral_congr_set Ico_ae_eq_Icc, ← integral_const_mul]
      have h1 :
          ∫ y in Ico (0 : ℝ) 1, extIccGauss (kestenMarkovCLM v W h) y * φ h y * gaussDensity y =
            ∫ y in Ico (0 : ℝ) 1,
              genGaussNormConst 1 * (kestenMarkovFun W h y * φ h y * gaussKernel y) :=
        setIntegral_congr_fun measurableSet_Ico fun y hy ↦ by
          rw [extIccGauss_of_mem_Ico _ hy, kestenMarkovCLM_apply, hker]; ring
      rw [h1, setIntegral_congr_set Ico_ae_eq_Icc]
    rw [Finset.sum_congr rfl fun h _ ↦ hcongr_R h, ← Finset.mul_sum,
      (hasSum_sum fun h _ ↦ hR_each h).tsum_eq]
  rw [hsum_L, hsum_R]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hcomp := Equiv.sum_comp (continuantModStep v ((j : ℤ) + 1)).symm fun g ↦
    ∫ y in Icc (0 : ℝ) 1,
      (gaussWeight j y * extIccGauss (W g) (gaussBranchPt j y)) *
        φ (continuantModStep v ((j : ℤ) + 1) g) y * gaussKernel y
  simpa only [Equiv.apply_symm_apply] using hcomp.symm

/-- **Iterated skew-product Koopman duality** for `(kestenMarkovCLM v ^ p)` with respect to
`gaussMeasure`. -/
theorem kestenMarkovCLM_koopman_iterate {v : ℕ} (hv : 2 ≤ v) :
    ∀ (p : ℕ) (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
        BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
      {φ : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → ℝ → ℝ},
      (∀ g, Measurable (φ g)) →
      (∃ M : ℝ, ∀ g, ∀ x ∈ Icc (0 : ℝ) 1, |φ g x| ≤ M) →
      ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
        ∫ x, extIccGauss (W g) x *
          φ (skewModStep hv p g x) (gaussMap^[p] x) ∂gaussMeasure =
        ∑ g : {p : Fin v × Fin v // p ∈ admissibleModPairs v},
          ∫ x, extIccGauss ((kestenMarkovCLM v ^ p) W g) x * φ g x ∂gaussMeasure
  | 0, W, φ, _, _ => by
    simp only [skewModStep_zero, Function.iterate_zero_apply, pow_zero, one_apply_eq_self]
  | p + 1, W, φ, hφ_meas, hφ_bdd => by
    let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
    obtain ⟨Mφ, hMφ⟩ := hφ_bdd
    let ψ : G → ℝ → ℝ := fun g x ↦ φ (skewModStep hv p g x) (gaussMap^[p] x)
    have hψ_meas : ∀ g : G, Measurable (ψ g) := fun g ↦ by
      have hfin : ψ g = fun x ↦ ∑ h : G,
          Set.indicator {y : ℝ | skewModStep hv p g y = h} (fun y ↦ φ h (gaussMap^[p] y)) x := by
        ext x; simp only [ψ, Set.indicator, Set.mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      rw [hfin]
      refine Finset.measurable_sum _ fun h _ ↦
        Measurable.indicator ((hφ_meas h).comp (measurable_gaussMap.iterate p)) ?_
      exact (measurableSet_singleton h).preimage (measurable_skewModStep hv p g)
    have hψ_bdd : ∃ M : ℝ, ∀ g, ∀ x ∈ Icc (0 : ℝ) 1, |ψ g x| ≤ M := ⟨Mφ, fun g x hx ↦ by
      dsimp only [ψ]
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [skewModStep_zero, Function.iterate_zero_apply]; exact hMφ g x hx
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
        rw [Function.iterate_succ_apply']
        exact hMφ _ _ (gaussMap_mem_Icc _)⟩
    have h1 := kestenMarkovCLM_koopman_step hv W hψ_meas hψ_bdd
    have h2 := kestenMarkovCLM_koopman_iterate hv p (kestenMarkovCLM v W) hφ_meas ⟨Mφ, hMφ⟩
    have hL : (∑ g : G, ∫ x, extIccGauss (W g) x *
          φ (skewModStep hv (p + 1) g x) (gaussMap^[p + 1] x) ∂gaussMeasure) =
        ∑ g : G, ∫ x, extIccGauss (W g) x *
          ψ (continuantModStep v (cfDigit x 1 : ℤ) g) (gaussMap x) ∂gaussMeasure := by
      refine Finset.sum_congr rfl fun g _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [ψ, skewModStep_succ_left, Function.iterate_succ_apply]
    have hR : (∑ g : G, ∫ x, extIccGauss ((kestenMarkovCLM v ^ p) (kestenMarkovCLM v W) g) x *
          φ g x ∂gaussMeasure) =
        ∑ g : G, ∫ x, extIccGauss ((kestenMarkovCLM v ^ (p + 1)) W g) x * φ g x ∂gaussMeasure := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [hL, h1, h2, hR]

/-- Joint expectation invariance: `I_v (kestenMarkovCLM v W) = I_v W`. -/
theorem kestenJointIntegral_kestenMarkovCLM (v : ℕ)
    (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} →
      BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    kestenJointIntegral v (kestenMarkovCLM v W) = kestenJointIntegral v W := by
  rcases lt_or_ge v 2 with hv2 | hv
  · interval_cases v
    · simp [kestenJointIntegral_def]
    · suffices h : ∀ U : {p : Fin 1 × Fin 1 // p ∈ admissibleModPairs 1} → BV01,
          (∑ g, ∫ x, U g x ∂(Dynamics.restrictIcoMeasure gaussMeasure)) =
            ∫ x, U ⟨(0, 0), by simp⟩ x ∂(Dynamics.restrictIcoMeasure gaussMeasure) by
        have huniq : ∀ g : {p : Fin 1 × Fin 1 // p ∈ admissibleModPairs 1},
            g = ⟨(0, 0), by simp⟩ := fun g ↦ by
          apply Subtype.ext; apply Prod.ext <;> exact Subsingleton.elim _ _
        have hfun : ∀ x, kestenMarkovCLM 1 W ⟨(0, 0), by simp⟩ x =
            gaussMarkovCLM (W ⟨(0, 0), by simp⟩) x := fun x ↦ by
          rw [kestenMarkovCLM_apply, gaussMarkovCLM_apply, kestenMarkovFun_def, gaussMarkovOp_apply]
          refine tsum_congr fun j ↦ ?_
          rw [huniq ((continuantModStep 1 ((j : ℤ) + 1)).symm ⟨(0, 0), by simp⟩)]
        have hclm : kestenMarkovCLM 1 W ⟨(0, 0), by simp⟩ =
            gaussMarkovCLM (W ⟨(0, 0), by simp⟩) := BoundedVariationFun.ext hfun
        rw [kestenJointIntegral_def, kestenJointIntegral_def, h, h, hclm,
          integral_gaussMarkovCLM_restrictIcoMeasure]
      intro U
      have hcard : (Finset.univ : Finset {p : Fin 1 × Fin 1 // p ∈ admissibleModPairs 1}) =
          {⟨(0, 0), by simp⟩} := by
        ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Subtype.ext; apply Prod.ext <;> exact Subsingleton.elim _ _
      rw [hcard, Finset.sum_singleton]
  · let ν := Dynamics.restrictIcoMeasure gaussMeasure
    have : IsProbabilityMeasure ν := isProbabilityMeasure_restrictIco_gauss
    have hlift : Measure.map Subtype.val ν = gaussMeasure :=
      Dynamics.liftIcoMeasure_restrictIcoMeasure gaussMeasure_compl_Ico
    have hmap : ∀ U : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01,
        (∑ g, ∫ x, U g x ∂ν) = ∑ g, ∫ y, extIccGauss (U g) y * 1 ∂gaussMeasure := fun U ↦
      Finset.sum_congr rfl fun g _ ↦ by
        simp only [mul_one]
        rw [← hlift, integral_map measurable_subtypeVal.aemeasurable
          (by rw [hlift]; exact (measurable_extIccGauss _).aestronglyMeasurable)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ (extIccGauss_of_mem_Ico _ x.property).symm)
    rw [kestenJointIntegral_def, kestenJointIntegral_def, hmap, hmap,
      (kestenMarkovCLM_koopman_step hv W (φ := fun _ _ ↦ 1)
        (fun _ ↦ measurable_const) ⟨1, fun _ _ _ ↦ by norm_num⟩).symm]

end SkewProductBV

end GenContFract
