module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.RandomMatrix.SemicircleLaw
import PaperLib.Probability.RandomMatrix.SpectralConcentration

/-!
# Semicircle First Absolute Moment and Coupled Wigner Limit for Binomial Random Graphs

This module develops the probabilistic and random-matrix foundations connecting the Erdős–Rényi
binomial random graph `SimpleGraph.binomialRandom` (`G(V, p)`) to Wigner's semicircle law under
standard Lean axioms: (1) first absolute moment of `semicircleMeasure` and `semicircleReal 0 v`;
(2) decidable-free Bernoulli edge-indicator marginals and mutual independence on `Fin n`; and
(3) McClelland's `n ^ (3 / 2)` bound and the coupled almost-sure energy limit under
`SimpleGraph.binomialRandom ℕ p`.

## Main declarations

- `ProbabilityTheory.integral_abs_semicircleMeasure`,
  `ProbabilityTheory.integral_abs_semicircleReal_zero`.
- `SimpleGraph.hasLaw_decide_adj_binomialRandom`, `SimpleGraph.hasLaw_adjMatrix_binomialRandom`,
  `SimpleGraph.binomialRandom_real_adj`, `SimpleGraph.binomialRandom_real_not_adj`,
  `SimpleGraph.iIndepFun_decide_adj_binomialRandom`.
- `SimpleGraph.energy_le_card_rpow_three_halves`,
  `SimpleGraph.ae_tendsto_comap_energy_div_rpow_binomialRandom`.

## References

* Alexander Guterman, Shib Sankar Saha, *Characterizing uniform hypergraphs via Seidel matrix
  and Seidel energy*, arXiv:2606.17817 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. First Absolute Moment of the Wigner Semicircle Law -/

namespace ProbabilityTheory

section SemicircleAbsMoment

open TauCeti.Probability

private lemma hasDerivAt_semicircleAntideriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 3 : ℝ) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))
      (Real.sqrt (1 - x ^ 2) * x) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).congr_deriv (by push_cast; ring)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := HasDerivAt.sqrt hpoly hpos.ne'
  refine ((hpoly.mul hsqrt).const_mul (-(1 / 3 : ℝ))).congr_deriv ?_
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]; rw [hsq]; ring

private lemma intervalIntegral_sqrt_one_sub_sq_mul_zero_one :
    ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * x = 1 / 3 := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 3 : ℝ) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
  have hcont : Continuous F := by fun_prop
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * x) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * x).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn (fun x hx ↦ hasDerivAt_semicircleAntideriv ⟨by linarith [hx.1], hx.2⟩) hint]
  dsimp only [F]; norm_num

/-- The first absolute moment of the unit-radius Wigner semicircle law `semicircleMeasure` equals
`4 / (3 * π)`. -/
theorem integral_abs_semicircleMeasure :
    ∫ x : ℝ, |x| ∂semicircleMeasure = 4 / (3 * Real.pi) := by
  rw [integral_semicircleMeasure_eq_intervalIntegral, smul_eq_mul]
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) • |x|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable (μ := volume) 0 1)]
  have hpos : (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) • |x|) = 1 / 3 := by
    have heq : EqOn (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) • |x|)
        (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * x) (uIcc 0 1) := fun x hx ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx; simp [smul_eq_mul, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr heq, intervalIntegral_sqrt_one_sub_sq_mul_zero_one]
  have hneg : (∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2) • |x|) = 1 / 3 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) • |x|) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, neg_sq, abs_neg] at hcomp; rw [← hcomp, hpos]
  rw [hneg, hpos]; ring

/-- The first absolute moment of the centered Wigner semicircle law `semicircleReal 0 v` of
variance `v : ℝ≥0` equals `(8 / (3 * π)) * √v`. -/
theorem integral_abs_semicircleReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, |x| ∂semicircleReal 0 v = (8 / (3 * Real.pi)) * Real.sqrt v := by
  rw [semicircleReal_def, integral_map (by fun_prop) (by fun_prop)]
  have hpt : (fun x : ℝ ↦ |0 + 2 * Real.sqrt v * x|) = fun x ↦ (2 * Real.sqrt v) * |x| := by
    ext x; rw [zero_add, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt v)]
  rw [hpt, integral_const_mul, integral_abs_semicircleMeasure]; ring

end SemicircleAbsMoment

end ProbabilityTheory

/-! ### 2. Coupled Upper-Triangular Space and Edge-Indicator Independence -/

namespace SimpleGraph

section CoupledSpaceAndEdges

private abbrev CoupledSpace := TauCeti.StrictUpper → Bool

private noncomputable def coupledMeasure (p : unitInterval) : Measure CoupledSpace :=
  Measure.infinitePi fun _ : TauCeti.StrictUpper ↦
    ProbabilityTheory.bernoulliMeasure true false p

private instance instIsProbabilityMeasureCoupledMeasure (p : unitInterval) :
    IsProbabilityMeasure (coupledMeasure p) := by
  dsimp only [coupledMeasure]; infer_instance

private def strictUpperToSym2 (ij : TauCeti.StrictUpper) : Sym2 ℕ := s(ij.val.1, ij.val.2)

private lemma strictUpperToSym2_injective : Function.Injective strictUpperToSym2 := fun a b h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exact False.elim (lt_asymm a.property (h1 ▸ h2 ▸ b.property))

private lemma image_strictUpperToSym2_univ :
    strictUpperToSym2 '' (Set.univ : Set TauCeti.StrictUpper) = Sym2.diagSetᶜ := by
  ext e; induction e using Sym2.ind with | _ i j =>
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_compl_iff]
  change (∃ a : TauCeti.StrictUpper, strictUpperToSym2 a = s(i, j)) ↔ ¬ s(i, j).IsDiag
  rw [Sym2.mk_isDiag_iff]
  refine ⟨fun ⟨ij, hij⟩ ↦ ?_, fun hne ↦ ?_⟩
  · rcases Sym2.eq_iff.mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ij.property.ne
    · exact ij.property.ne'
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨(i, j), hlt⟩, rfl⟩
    · exact ⟨⟨(j, i), hgt⟩, Sym2.eq_swap⟩

private def toStrictUpperSet (ω : CoupledSpace) : Set TauCeti.StrictUpper := {ij | ω ij = true}

private lemma measurable_toStrictUpperProp :
    Measurable (fun (ω : CoupledSpace) (ij : TauCeti.StrictUpper) ↦ ω ij = true) :=
  Measurable.of_eval fun ij ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp
      (measurable_pi_apply (X := fun _ : TauCeti.StrictUpper ↦ Bool) ij)

private lemma measurable_toStrictUpperSet : Measurable toStrictUpperSet :=
  measurable_setOfPred.comp measurable_toStrictUpperProp

private lemma map_toStrictUpperSet_eq_setBernoulli (p : unitInterval) :
    (coupledMeasure p).map toStrictUpperSet =
      ProbabilityTheory.setBernoulli (Set.univ : Set TauCeti.StrictUpper) p := by
  have hcomp : toStrictUpperSet =
      (fun q : TauCeti.StrictUpper → Prop ↦ {ij | q ij}) ∘
        fun (ω : CoupledSpace) ij ↦ ω ij = true := rfl
  rw [ProbabilityTheory.setBernoulli_eq_map, hcomp,
    ← Measure.map_map measurable_setOfPred measurable_toStrictUpperProp, coupledMeasure,
    Measure.infinitePi_map_pi _ (f := fun _ (b : Bool) ↦ b = true)
      (fun _ ↦ Measurable.of_discrete)]
  congr 2 with ij
  rw [ProbabilityTheory.map_bernoulliMeasure' true false Measurable.of_discrete p]
  simp

private def coupledGraphNat (ω : CoupledSpace) : SimpleGraph ℕ :=
  fromEdgeSet (strictUpperToSym2 '' toStrictUpperSet ω)

private lemma measurable_coupledGraphNat : Measurable coupledGraphNat :=
  measurable_fromEdgeSet.comp
    ((ProbabilityTheory.measurable_image_set_of_injective strictUpperToSym2_injective).comp
      measurable_toStrictUpperSet)

private lemma map_coupledGraphNat_eq_binomialRandom (p : unitInterval) :
    (coupledMeasure p).map coupledGraphNat = binomialRandom ℕ p := by
  have hm_img := ProbabilityTheory.measurable_image_set_of_injective strictUpperToSym2_injective
  have hcomp : coupledGraphNat =
      fromEdgeSet ∘ Set.image strictUpperToSym2 ∘ toStrictUpperSet := rfl
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (hm_img.comp measurable_toStrictUpperSet),
    ← Measure.map_map hm_img measurable_toStrictUpperSet, map_toStrictUpperSet_eq_setBernoulli,
    ProbabilityTheory.map_image_setBernoulli_of_injective strictUpperToSym2_injective,
    image_strictUpperToSym2_univ, ← binomialRandom_eq_map]

private abbrev coupledGraph (n : ℕ) (ω : CoupledSpace) : SimpleGraph (Fin n) :=
  (coupledGraphNat ω).comap Fin.val

private lemma measurable_coupledGraph (n : ℕ) : Measurable (coupledGraph n) :=
  (measurable_comap Fin.val).comp measurable_coupledGraphNat

private lemma map_coupledGraph_eq_binomialRandom (n : ℕ) (p : unitInterval) :
    (coupledMeasure p).map (coupledGraph n) = binomialRandom (Fin n) p := by
  rw [show coupledGraph n = SimpleGraph.comap Fin.val ∘ coupledGraphNat from rfl,
    ← Measure.map_map (measurable_comap Fin.val) measurable_coupledGraphNat,
    map_coupledGraphNat_eq_binomialRandom, map_comap_binomialRandom Fin.val_injective]

private lemma coupledGraph_adj_of_lt {m : ℕ} (ω : CoupledSpace) {i j : Fin m}
    (h : i.val < j.val) : (coupledGraph m ω).Adj i j ↔ ω ⟨(i.val, j.val), h⟩ = true := by
  change (fromEdgeSet (strictUpperToSym2 '' toStrictUpperSet ω)).Adj i.val j.val ↔ _
  rw [fromEdgeSet_adj, and_iff_left h.ne]
  exact strictUpperToSym2_injective.mem_set_image (a := ⟨(i.val, j.val), h⟩)

private lemma coupledGraph_adj_of_gt {m : ℕ} (ω : CoupledSpace) {i j : Fin m}
    (h : j.val < i.val) : (coupledGraph m ω).Adj i j ↔ ω ⟨(j.val, i.val), h⟩ = true := by
  rw [adj_comm, coupledGraph_adj_of_lt ω h]

private def strictUpperFinToStrictUpper (n : ℕ) (q : {q : Fin n × Fin n // q.1 < q.2}) :
    TauCeti.StrictUpper := ⟨(q.val.1.val, q.val.2.val), q.property⟩

private lemma strictUpperFinToStrictUpper_injective (n : ℕ) :
    Function.Injective (strictUpperFinToStrictUpper n) := by
  rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ h
  simp only [strictUpperFinToStrictUpper, Subtype.mk.injEq, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

private lemma measurable_decide_adj {n : ℕ} (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦
      @decide (G.Adj i j) (Classical.decRel G.Adj i j)) :=
  fun s _ ↦ (Set.toFinite (_ ⁻¹' s)).measurableSet

/-- For any distinct vertices `i ≠ j` in `Fin n`, the Boolean edge indicator
`G ↦ decide (G.Adj i j)` follows `bernoulliMeasure true false p` under
`binomialRandom (Fin n) p`. -/
theorem hasLaw_decide_adj_binomialRandom {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph (Fin n) ↦ @decide (G.Adj i j) (Classical.decRel G.Adj i j))
      (ProbabilityTheory.bernoulliMeasure true false p) (binomialRandom (Fin n) p) := by
  have hf_meas := measurable_decide_adj i j
  let ij : TauCeti.StrictUpper :=
    if h : i.val < j.val then ⟨(i.val, j.val), h⟩
    else ⟨(j.val, i.val), lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hij.symm)⟩
  have hcomp : (fun G : SimpleGraph (Fin n) ↦
      @decide (G.Adj i j) (Classical.decRel G.Adj i j)) ∘ coupledGraph n =
      fun ω : CoupledSpace ↦ ω ij := by
    ext ω; dsimp only [Function.comp_apply, ij]; split_ifs with h
    · rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.decRel _ _ _),
        coupledGraph_adj_of_lt ω h]
    · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hij.symm)
      rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.decRel _ _ _),
        coupledGraph_adj_of_gt ω hgt]
  have hcoord : ProbabilityTheory.HasLaw (fun ω : CoupledSpace ↦ ω ij)
      (ProbabilityTheory.bernoulliMeasure true false p) (coupledMeasure p) :=
    (measurePreserving_eval_infinitePi
      (fun _ : TauCeti.StrictUpper ↦ ProbabilityTheory.bernoulliMeasure true false p) ij).hasLaw
  exact ⟨hf_meas.aemeasurable, by rw [← map_coupledGraph_eq_binomialRandom n p,
    Measure.map_map hf_meas (measurable_coupledGraph n), hcomp, hcoord.map_eq]⟩

/-- For any distinct vertices `i ≠ j` in `Fin n`, the `(i, j)` real adjacency matrix entry of
`G ~ binomialRandom (Fin n) p` has the `{0, 1}`-valued Bernoulli law of parameter `p`. -/
theorem hasLaw_adjMatrix_binomialRandom {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    ProbabilityTheory.HasLaw
      (fun G : SimpleGraph (Fin n) ↦
        @SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ i j)
      ((ProbabilityTheory.bernoulliMeasure true false p).map
        (fun b : Bool ↦ if b then (1 : ℝ) else 0)) (binomialRandom (Fin n) p) := by
  have hlaw := hasLaw_decide_adj_binomialRandom p hij
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hφ : Measurable φ := Measurable.of_discrete
  have heq : (fun G : SimpleGraph (Fin n) ↦
      @SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ i j) =
      φ ∘ fun G : SimpleGraph (Fin n) ↦ @decide (G.Adj i j) (Classical.decRel G.Adj i j) := by
    ext G; dsimp only [Function.comp_apply, φ]
    rw [@SimpleGraph.adjMatrix_apply ℝ (Fin n) G (Classical.decRel G.Adj) i j]
    by_cases h : G.Adj i j <;> simp [h]
  rw [heq]
  exact ⟨hφ.comp_aemeasurable hlaw.aemeasurable,
    by rw [← Measure.map_map hφ (measurable_decide_adj i j), hlaw.map_eq]⟩

/-- For any distinct vertices `i ≠ j` in `Fin n`, the event `{G | G.Adj i j}` has real probability
`p` under `binomialRandom (Fin n) p`. -/
theorem binomialRandom_real_adj {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    (binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | G.Adj i j} = (p : ℝ) := by
  have heq : {G : SimpleGraph (Fin n) | G.Adj i j} =
      (fun G : SimpleGraph (Fin n) ↦ @decide (G.Adj i j) (Classical.decRel G.Adj i j)) ⁻¹'
        ({true} : Set Bool) := by ext G; simp
  rw [heq, ← map_measureReal_apply (measurable_decide_adj i j) (measurableSet_singleton true),
    (hasLaw_decide_adj_binomialRandom p hij).map_eq]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
    (measurableSet_singleton true) rfl (by decide)

/-- For any distinct vertices `i ≠ j` in `Fin n`, the event `{G | ¬ G.Adj i j}` has real
probability `1 - p` under `binomialRandom (Fin n) p`. -/
theorem binomialRandom_real_not_adj {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    (binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ G.Adj i j} = 1 - (p : ℝ) := by
  have heq : {G : SimpleGraph (Fin n) | ¬ G.Adj i j} =
      (fun G : SimpleGraph (Fin n) ↦ @decide (G.Adj i j) (Classical.decRel G.Adj i j)) ⁻¹'
        ({false} : Set Bool) := by ext G; simp
  rw [heq, ← map_measureReal_apply (measurable_decide_adj i j) (measurableSet_singleton false),
    (hasLaw_decide_adj_binomialRandom p hij).map_eq]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
    (measurableSet_singleton false) (by decide) rfl

/-- Under `binomialRandom (Fin n) p`, the Boolean edge indicators across all strict
upper-triangular vertex pairs `{q : Fin n × Fin n // q.1 < q.2}` are mutually independent. -/
theorem iIndepFun_decide_adj_binomialRandom (n : ℕ) (p : unitInterval) :
    ProbabilityTheory.iIndepFun
      (fun (q : {q : Fin n × Fin n // q.1 < q.2}) (G : SimpleGraph (Fin n)) ↦
        @decide (G.Adj q.val.1 q.val.2) (Classical.decRel G.Adj q.val.1 q.val.2))
      (binomialRandom (Fin n) p) := by
  let f (q : {q : Fin n × Fin n // q.1 < q.2}) (G : SimpleGraph (Fin n)) : Bool :=
    @decide (G.Adj q.val.1 q.val.2) (Classical.decRel G.Adj q.val.1 q.val.2)
  have hf (q : {q : Fin n × Fin n // q.1 < q.2}) : Measurable (f q) :=
    measurable_decide_adj q.val.1 q.val.2
  have hcoord : ProbabilityTheory.iIndepFun
      (fun (ij : TauCeti.StrictUpper) (ω : CoupledSpace) ↦ ω ij) (coupledMeasure p) :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hcomp_eq : (fun (q : {q : Fin n × Fin n // q.1 < q.2}) (ω : CoupledSpace) ↦
      f q (coupledGraph n ω)) = fun q ω ↦ ω (strictUpperFinToStrictUpper n q) := by
    ext q ω; dsimp only [f, strictUpperFinToStrictUpper]
    rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.decRel _ _ _),
      coupledGraph_adj_of_lt ω q.property]
  have hind_coupled : ProbabilityTheory.iIndepFun
      (fun q ↦ f q ∘ coupledGraph n) (coupledMeasure p) := by
    simpa only [Function.comp_def, hcomp_eq] using
      hcoord.precomp (strictUpperFinToStrictUpper_injective n)
  rw [← map_coupledGraph_eq_binomialRandom n p, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas_inter : MeasurableSet (⋂ q ∈ S, f q ⁻¹' sets q) :=
    Finset.measurableSet_biInter S fun q hq ↦ hf q (hsets q hq)
  rw [Measure.map_apply (measurable_coupledGraph n) hmeas_inter, Set.preimage_iInter₂]
  simp_rw [← Set.preimage_comp]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_coupled S hsets]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [Measure.map_apply (measurable_coupledGraph n) (hf q (hsets q hq)), Set.preimage_comp]

end CoupledSpaceAndEdges

/-! ### 3. Centered Wigner Perturbation and Coupled Almost-Sure Energy Limit -/

section WignerPerturbation

private def centeredEntry (p : unitInterval) (ij : TauCeti.StrictUpper) (ω : CoupledSpace) : ℂ :=
  if ω ij then ((1 - (p : ℝ) : ℝ) : ℂ) else (-(p : ℝ) : ℂ)

private def wignerBlock : TauCeti.StrictUpper ⊕ ℕ → Finset TauCeti.StrictUpper
  | .inl ij => {ij}
  | .inr _ => ∅

private lemma pairwise_disjoint_wignerBlock : Pairwise (Disjoint on wignerBlock) := by
  rintro (ij₁ | i₁) (ij₂ | i₂) hne
  · rw [Function.onFun, wignerBlock, wignerBlock, Finset.disjoint_singleton]
    exact fun h ↦ hne (congrArg Sum.inl h)
  all_goals simp [Function.onFun, wignerBlock]

private lemma norm_centeredEntry_le_one (p : unitInterval) (ij : TauCeti.StrictUpper)
    (ω : CoupledSpace) : ‖centeredEntry p ij ω‖ ≤ 1 := by
  dsimp only [centeredEntry]; split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.property.2)]
    linarith [p.property.1]
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.property.1]; exact
      p.property.2

private lemma wigner_bernoulli_moments (p : unitInterval) :
    let P := coupledMeasure p
    let ξ := centeredEntry p
    let η : ℕ → CoupledSpace → ℝ := 0
    let v : ℝ≥0 := ⟨(p : ℝ) * (1 - (p : ℝ)), mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)⟩
    iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P ∧
      (∀ ij, MemLp (ξ ij) 4 P) ∧ (∀ ij, ∫ ω, ξ ij ω ∂P = 0) ∧
      (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = (v : ℝ)) ∧ (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ 1) ∧
      (∀ i, MemLp (η i) 2 P) ∧ (∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ 0) := by
  intro P ξ η v
  have hcoord : iIndepFun (fun (ij : TauCeti.StrictUpper) (ω : CoupledSpace) ↦ ω ij) P :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hlaw (ij : TauCeti.StrictUpper) :
      HasLaw (fun ω : CoupledSpace ↦ ω ij)
        (ProbabilityTheory.bernoulliMeasure true false p) P :=
    (measurePreserving_eval_infinitePi
      (fun _ : TauCeti.StrictUpper ↦ ProbabilityTheory.bernoulliMeasure true false p) ij).hasLaw
  have hblk := ProbabilityTheory.iIndepFun.finsets_comp (fun ij ↦ (hlaw ij).aemeasurable) hcoord
    wignerBlock pairwise_disjoint_wignerBlock
  let φ : (k : TauCeti.StrictUpper ⊕ ℕ) → (wignerBlock k → Bool) → ℂ
    | .inl ij => fun u ↦
        if u ⟨ij, Finset.mem_singleton_self ij⟩ then ((1 - (p : ℝ) : ℝ) : ℂ) else (-(p : ℝ) : ℂ)
    | .inr _ => fun _ ↦ 0
  have hφ : ∀ k, Measurable (φ k) := by
    rintro (ij | i)
    · exact Measurable.of_discrete
    · exact measurable_const
  have hindep :
      iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P :=
    (hblk.comp φ hφ).congr fun k ↦ .of_forall fun ω ↦ by cases k <;> simp [φ, ξ, η, centeredEntry]
  have hξ_meas (ij : TauCeti.StrictUpper) : Measurable (ξ ij) :=
    (Measurable.of_discrete (f := fun b : Bool ↦
      if b then ((1 - (p : ℝ) : ℝ) : ℂ) else (-(p : ℝ) : ℂ))).comp (measurable_pi_apply ij)
  have hξ_mem (ij : TauCeti.StrictUpper) : MemLp (ξ ij) 4 P :=
    MemLp.of_bound (hξ_meas ij).aestronglyMeasurable 1
      (.of_forall fun ω ↦ norm_centeredEntry_le_one p ij ω)
  have hξ_mean (ij : TauCeti.StrictUpper) : ∫ ω, ξ ij ω ∂P = 0 := by
    let g : Bool → ℂ := fun b ↦ if b then ((1 - (p : ℝ) : ℝ) : ℂ) else (-(p : ℝ) : ℂ)
    change ∫ ω, (g ∘ fun ω' : CoupledSpace ↦ ω' ij) ω ∂P = 0
    rw [(hlaw ij).integral_comp Measurable.of_discrete.aestronglyMeasurable,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp only [g, ↓reduceIte, Bool.false_eq_true, Complex.real_smul]; push_cast; ring
  have hξ_var (ij : TauCeti.StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = (v : ℝ) := by
    let g : Bool → ℝ := fun b ↦ ‖if b then ((1 - (p : ℝ) : ℝ) : ℂ) else (-(p : ℝ) : ℂ)‖ ^ 2
    change ∫ ω, (g ∘ fun ω' : CoupledSpace ↦ ω' ij) ω ∂P = (v : ℝ)
    rw [(hlaw ij).integral_comp Measurable.of_discrete.aestronglyMeasurable,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp only [g, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, Complex.norm_real, norm_neg,
      Real.norm_eq_abs, sq_abs]
    rw [show (v : ℝ) = (p : ℝ) * (1 - (p : ℝ)) from NNReal.coe_mk _ _]; ring
  have hξ_m4 (ij : TauCeti.StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ 1 := by
    have hle := integral_mono_of_nonneg (f := fun ω : CoupledSpace ↦ ‖ξ ij ω‖ ^ 4)
      (.of_forall fun _ ↦ by positivity) (integrable_const (μ := P) (1 : ℝ))
      (.of_forall fun ω ↦ pow_le_one₀ (norm_nonneg _) (norm_centeredEntry_le_one p ij ω))
    simpa [P] using hle
  exact ⟨hindep, hξ_mem, hξ_mean, hξ_var, hξ_m4, fun _ ↦ MemLp.zero, fun _ ↦ by simp [η]⟩

private lemma sum_eigenvalues_map_ofReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hMr : M.IsHermitian) (hMc : (M.map Complex.ofRealHom).IsHermitian)
    (g : ℝ → ℝ) : ∑ k : ι, g (hMc.eigenvalues k) = ∑ k : ι, g (hMr.eigenvalues k) := by
  have hsplits : M.charpoly.Splits := by
    rw [hMr.charpoly_eq]; exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C _
  have hroots : (M.map Complex.ofRealHom).charpoly.roots =
      M.charpoly.roots.map Complex.ofRealHom := by
    rw [Matrix.charpoly_map, hsplits.roots_map_of_injective Complex.ofReal_injective]
  have hms : Finset.univ.val.map hMc.eigenvalues = Finset.univ.val.map hMr.eigenvalues := by
    apply Multiset.map_injective Complex.ofReal_injective
    have hc := hMc.roots_charpoly_eq_eigenvalues
    have hr := congrArg (Multiset.map Complex.ofRealHom) hMr.roots_charpoly_eq_eigenvalues
    rw [RCLike.ofReal_eq_complex_ofReal] at hc
    rw [RCLike.ofReal_real_eq_id, Function.id_comp, ← hroots, hc] at hr
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofRealHom_eq_coe] using hr
  simpa only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] using
    congrArg (fun s : Multiset ℝ ↦ (s.map g).sum) hms

private noncomputable def centeredAdjReal (p : unitInterval) (m : ℕ) (ω : CoupledSpace) :
    Matrix (Fin m) (Fin m) ℝ :=
  @SimpleGraph.adjMatrix ℝ (Fin m) (coupledGraph m ω) (Classical.decRel _) _ _ -
    (p : ℝ) • (⊤ : SimpleGraph (Fin m)).adjMatrix ℝ

private lemma isSymm_centeredAdjReal (p : unitInterval) (m : ℕ) (ω : CoupledSpace) :
    (centeredAdjReal p m ω).IsSymm :=
  (@SimpleGraph.isSymm_adjMatrix ℝ (Fin m) (coupledGraph m ω) (Classical.decRel _) _ _).sub
    ((⊤ : SimpleGraph (Fin m)).isSymm_adjMatrix.smul _)

private lemma wignerMatrix_eq_map_smul_centeredAdjReal (p : unitInterval) (m : ℕ)
    (ω : CoupledSpace) :
    TauCeti.wignerMatrix (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) m ω =
      (((Real.sqrt (m : ℝ))⁻¹ • centeredAdjReal p m ω).map Complex.ofRealHom) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
    centeredAdjReal, Matrix.sub_apply,
    @SimpleGraph.adjMatrix_apply ℝ (Fin m) (coupledGraph m ω) (Classical.decRel _) i j,
    adjMatrix_apply, top_adj]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ h]
    simp only [Fin.ne_of_lt h, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
    split_ifs with h1
    · simp [(coupledGraph_adj_of_lt ω h).mp h1, centeredEntry]
    · simp [mt (coupledGraph_adj_of_lt ω h).mpr h1, centeredEntry]
  · obtain rfl := Fin.ext h; simp
  · rw [TauCeti.wignerMatrix_apply_of_gt _ _ _ h]
    simp only [Fin.ne_of_gt h, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
    split_ifs with h1
    · simp [(coupledGraph_adj_of_gt ω h).mp h1, centeredEntry, Complex.conj_ofReal]
    · simp [mt (coupledGraph_adj_of_gt ω h).mpr h1, centeredEntry, Complex.conj_ofReal]

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma nuclearNorm_top_adjMatrix_le (m : ℕ) :
    Matrix.nuclearNorm ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ) ≤ 2 * (m : ℝ) := by
  have hdecomp : (⊤ : SimpleGraph (Fin m)).adjMatrix ℝ =
      Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ)) -
        Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [adjMatrix_apply, Matrix.vecMulVec_apply, Matrix.diagonal, hij]
  have h1 : Matrix.nuclearNorm
      (Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) = (m : ℝ) := by
    rw [Matrix.nuclearNorm_vecMulVec, EuclideanSpace.norm_eq]; simp
  rw [hdecomp, sub_eq_add_neg]
  calc Matrix.nuclearNorm _
      ≤ Matrix.nuclearNorm (Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))) +
          Matrix.nuclearNorm (-Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ))) :=
        Matrix.nuclearNorm_add_le _ _
    _ = 2 * (m : ℝ) := by rw [Matrix.nuclearNorm_neg, Matrix.nuclearNorm_diagonal, h1]; simp; ring

private lemma abs_coupledGraph_energy_sub_sum_abs_wigner_le
    (p : unitInterval) (n : ℕ) (ω : CoupledSpace) :
    |@SimpleGraph.energy (Fin (n + 1)) _ _ (coupledGraph (n + 1) ω) (Classical.decRel _) /
          (n + 1 : ℝ) ^ ((3 : ℝ) / 2) -
        (n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1),
          (|(TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω
            (n + 1)).eigenvalues k|)| ≤ 2 / Real.sqrt (n + 1 : ℝ) := by
  set m := n + 1
  classical
  rw [Subsingleton.elim (Classical.decRel (coupledGraph m ω).Adj) inferInstance]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrpow : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * Real.sqrt (m : ℝ) :=
    rpow_three_halves_eq hm_pos.le
  let Hr : Matrix (Fin m) (Fin m) ℝ := (Real.sqrt (m : ℝ))⁻¹ • centeredAdjReal p m ω
  have hHr_symm : Hr.IsSymm := (isSymm_centeredAdjReal p m ω).smul _
  have hHr : Hr.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hHr_symm
  have hW_eq := wignerMatrix_eq_map_smul_centeredAdjReal p m ω
  have hsum_eq : ∑ k : Fin m,
      |(TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω
        m).eigenvalues k| = Matrix.nuclearNorm Hr := by
    have hMc : (Hr.map Complex.ofRealHom).IsHermitian :=
      hW_eq ▸ TauCeti.wignerMatrix_isHermitian (centeredEntry p) 0 ω m
    have heig : (TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω
        m).eigenvalues = hMc.eigenvalues :=
      (TauCeti.wignerMatrix_isHermitian _ _ _ _).eigenvalues_eq_eigenvalues_iff hMc |>.mpr
        (congrArg Matrix.charpoly hW_eq)
    rw [heig, sum_eigenvalues_map_ofReal_eq hHr hMc abs,
      ← hHr_symm.nuclearNorm_eq_sum_abs_eigenvalues]
  have hHr_nn : (m : ℝ)⁻¹ * Matrix.nuclearNorm Hr =
      Matrix.nuclearNorm (centeredAdjReal p m ω) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Matrix.nuclearNorm_smul, abs_of_pos (inv_pos.mpr hsqrt_pos), hrpow]
    field_simp [hm_pos.ne', hsqrt_pos.ne']
  have hG_energy : (coupledGraph m ω).energy =
      Matrix.nuclearNorm ((coupledGraph m ω).adjMatrix ℝ) := by
    rw [(coupledGraph m ω).energy_eq_isHermitian_energy, Matrix.IsHermitian.energy_def,
      (coupledGraph m ω).isSymm_adjMatrix.nuclearNorm_eq_sum_abs_eigenvalues]
  have hdiff_nn : |Matrix.nuclearNorm ((coupledGraph m ω).adjMatrix ℝ) -
      Matrix.nuclearNorm (centeredAdjReal p m ω)| ≤ 2 * (m : ℝ) := by
    calc _ ≤ Matrix.nuclearNorm (((coupledGraph m ω).adjMatrix ℝ) - centeredAdjReal p m ω) :=
          Matrix.abs_nuclearNorm_sub_nuclearNorm_le _ _
      _ = |(p : ℝ)| * Matrix.nuclearNorm ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ) := by
          rw [centeredAdjReal, Subsingleton.elim (Classical.decRel (coupledGraph m ω).Adj) _,
            sub_sub_cancel, Matrix.nuclearNorm_smul]
      _ ≤ 2 * (m : ℝ) := by
          simpa using mul_le_mul (by rw [abs_of_nonneg p.property.1]; exact p.property.2)
            (nuclearNorm_top_adjMatrix_le m) (Matrix.nuclearNorm_nonneg _) zero_le_one
  rw [show ((n : ℝ) + 1) = (m : ℝ) by simp [m], hsum_eq, hHr_nn, hG_energy, ← sub_div, abs_div,
    hrpow, abs_of_pos (mul_pos hm_pos hsqrt_pos)]
  exact (div_le_div_of_nonneg_right hdiff_nn (by positivity)).trans_eq
    (by field_simp [hm_pos.ne', hsqrt_pos.ne'])

private lemma sum_sq_eigenvalues_wigner_le (p : unitInterval) (n : ℕ) (ω : CoupledSpace) :
    (n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1),
      ((TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω
        (n + 1)).eigenvalues k) ^ 2 ≤ 1 := by
  set m := n + 1
  let W := TauCeti.wignerMatrix (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) m ω
  have hW := TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω m
  have htr : ∑ k : Fin m, (hW.eigenvalues k) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖W i j‖ ^ 2 := by
    have h1 := congrArg Complex.re (hW.trace_pow_eq_sum_eigenvalues_pow 2)
    have h2 := congrArg Complex.re hW.trace_mul_self_eq_sum_norm_sq
    rw [sq] at h1
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1 h2
    exact h1.symm.trans h2
  have hentry (i j : Fin m) : ‖W i j‖ ^ 2 ≤ (m : ℝ)⁻¹ := by
    have hinv : ‖((Real.sqrt (m : ℝ)) : ℂ)⁻¹‖ ^ 2 = (m : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    rcases lt_trichotomy i.val j.val with h | h | h
    · dsimp only [W]; rw [TauCeti.wignerMatrix_apply_of_lt _ _ _ h, norm_mul, mul_pow, hinv]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (norm_centeredEntry_le_one p _ ω))
    · obtain rfl := Fin.ext h; dsimp only [W]; simp
    · dsimp only [W]
      rw [TauCeti.wignerMatrix_apply_of_gt _ _ _ h, norm_mul, norm_star, mul_pow, hinv]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (norm_centeredEntry_le_one p _ ω))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [show ((n : ℝ) + 1) = (m : ℝ) by simp [m], htr]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖W i j‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, ∑ _j : Fin m, (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j) (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']

private noncomputable def truncAbsBCF (M : ℝ) (hM : 0 ≤ M) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ min |x| M)
    (continuous_abs.min continuous_const) M fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg x) hM)]; exact min_le_right |x| M

private lemma abs_sub_min_le_sq_div {M : ℝ} (hM : 0 < M) (x : ℝ) :
    0 ≤ |x| - min |x| M ∧ |x| - min |x| M ≤ x ^ 2 / M := by
  refine ⟨sub_nonneg.mpr (min_le_left |x| M), ?_⟩
  by_cases hx : |x| ≤ M
  · rw [min_eq_left hx, sub_self]; positivity
  · push Not at hx; rw [min_eq_right hx.le]
    have hle : |x| ≤ x ^ 2 / M := by
      rw [le_div_iff₀ hM, ← sq_abs, sq]; exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)
    linarith

private lemma integral_truncAbsBCF_semicircleReal (p : unitInterval) {M : ℝ} (hM1 : 1 ≤ M) :
    let v : ℝ≥0 := ⟨(p : ℝ) * (1 - (p : ℝ)), mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)⟩
    ∫ x, truncAbsBCF M (by linarith) x ∂TauCeti.Probability.semicircleReal 0 v =
      (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) := by
  intro v
  have hv_le : (v : ℝ) ≤ 1 / 4 := by
    change (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4; nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have h2sqrt : 2 * Real.sqrt (v : ℝ) ≤ 1 := by
    have hle := Real.sqrt_le_sqrt hv_le
    rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hle
    linarith
  have hae : (fun x : ℝ ↦ truncAbsBCF M (by linarith) x) =ᵐ[TauCeti.Probability.semicircleReal 0 v]
      fun x : ℝ ↦ |x| := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 v] with x hx
    simp only [truncAbsBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact min_eq_left (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [integral_congr_ae hae, ProbabilityTheory.integral_abs_semicircleReal_zero]; rfl

/-- Deterministic order upper bound on graph energy from McClelland's inequality: for any finite
simple graph `G` on `V`, `E(G) ≤ |V| ^ (3 / 2)`. -/
theorem energy_le_card_rpow_three_halves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  have htop : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  have hedges_nat : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
    have hle : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
      rw [← Set.ncard_coe_finset, G.coe_edgeFinset, ← htop]
      exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)
    calc 2 * G.edgeFinset.card ≤ 2 * (Fintype.card V).choose 2 := Nat.mul_le_mul_left 2 hle
      _ = 2 * (Fintype.card V * (Fintype.card V - 1) / 2) := by rw [Nat.choose_two_right]
      _ ≤ Fintype.card V * (Fintype.card V - 1) := Nat.mul_div_le _ 2
      _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  have hedges : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hedges_nat
  set m : ℝ := (Fintype.card V : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  calc G.energy ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * m) :=
        G.energy_le_sqrt_two_mul_card_edgeFinset_mul_card
    _ ≤ Real.sqrt ((m * Real.sqrt m) ^ 2) := Real.sqrt_le_sqrt <| by
        calc 2 * (G.edgeFinset.card : ℝ) * m ≤ (m * m) * m := mul_le_mul_of_nonneg_right hedges hm
          _ = (m * Real.sqrt m) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm]; ring
    _ = m ^ ((3 : ℝ) / 2) := by rw [Real.sqrt_sq (by positivity), rpow_three_halves_eq hm]

/-- **Coupled almost-sure random graph energy law**: under the infinite Erdős–Rényi measure
`binomialRandom ℕ p`, almost surely as `n → ∞`, the normalized energy of the induced `n`-vertex
subgraph `G.comap Fin.val : SimpleGraph (Fin n)` converges to
`(8 / (3 * π)) * √(p * (1 - p))`. -/
theorem ae_tendsto_comap_energy_div_rpow_binomialRandom (p : unitInterval) :
    ∀ᵐ G ∂binomialRandom ℕ p,
      Tendsto (fun n : ℕ ↦
        @SimpleGraph.energy (Fin n) _ _ (G.comap (Fin.val : Fin n → ℕ)) (Classical.decRel _) /
          (n : ℝ) ^ ((3 : ℝ) / 2))
        atTop (𝓝 ((8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))) := by
  set c : ℝ := (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  let g (n : ℕ) (G : SimpleGraph ℕ) : ℝ :=
    @SimpleGraph.energy (Fin n) _ _ (G.comap (Fin.val : Fin n → ℕ)) (Classical.decRel _) /
      (n : ℝ) ^ ((3 : ℝ) / 2)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (show Measurable fun H : SimpleGraph (Fin n) ↦
        @SimpleGraph.energy (Fin n) _ _ H (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) from
      fun s _ ↦ (Set.toFinite (_ ⁻¹' s)).measurableSet).comp (measurable_comap Fin.val)
  have hset : MeasurableSet {G : SimpleGraph ℕ | Tendsto (fun n : ℕ ↦ g n G) atTop (𝓝 c)} :=
    measurableSet_tendsto (𝓝 c) hg_meas
  change ∀ᵐ G ∂binomialRandom ℕ p, Tendsto (fun n : ℕ ↦ g n G) atTop (𝓝 c)
  rw [← map_coupledGraphNat_eq_binomialRandom p,
    ae_map_iff measurable_coupledGraphNat.aemeasurable hset]
  obtain ⟨hindep, hξ_mem, hξ_mean, hξ_var, hξ_m4, hη_mem, hη_m2⟩ := wigner_bernoulli_moments p
  have hae_all : ∀ᵐ ω ∂coupledMeasure p, ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1),
        truncAbsBCF ((k : ℝ) + 1) (by positivity)
          ((TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω
            (n + 1)).eigenvalues j)) atTop (𝓝 c) := by
    rw [ae_all_iff]; intro k
    have h := TauCeti.Probability.ae_tendsto_sum_eigenvalues_wignerMatrix_bcf
      hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2
      (truncAbsBCF ((k : ℝ) + 1) (by positivity))
    rwa [integral_truncAbsBCF_semicircleReal p (by linarith : 1 ≤ (k : ℝ) + 1)] at h
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))).const_mul 2
  filter_upwards [hae_all] with ω hω
  rw [← Filter.tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (4 / ε)
  let M : ℝ := (k : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hinvM : 1 / M ≤ ε / 4 := by
    rw [div_le_iff₀ hM_pos]
    have := mul_le_mul_of_nonneg_left (by linarith : 4 / ε ≤ M) (by positivity : 0 ≤ ε / 4)
    have hsimp : ε / 4 * (4 / ε) = 1 := by field_simp [hε.ne']
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hω k) (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsqrt_tendsto (ε / 4) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let ev := (TauCeti.wignerMatrix_isHermitian (centeredEntry p) (0 : ℕ → CoupledSpace → ℝ) ω
    (n + 1)).eigenvalues
  let S_abs : ℝ := (n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), |ev j|
  let S_M : ℝ := (n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), truncAbsBCF M (by positivity) (ev j)
  have h_bcf : |S_M - c| < ε / 4 := by
    simpa only [Real.dist_eq, S_M, ev, M] using hN₁ n (le_of_max_le_left hn)
  have h_sq : 2 / Real.sqrt (n + 1 : ℝ) < ε / 4 := by
    have h0 := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  have hdiff1 := abs_coupledGraph_energy_sub_sum_abs_wigner_le p n ω
  have hdiff2_nonneg : 0 ≤ S_abs - S_M := by
    dsimp only [S_abs, S_M]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
      (abs_sub_min_le_sq_div hM_pos (ev j)).1)
  have hdiff2_le : S_abs - S_M ≤ 1 / M := by
    calc S_abs - S_M = (n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), (|ev j| - min |ev j| M) := by
            dsimp only [S_abs, S_M, truncAbsBCF]; rw [← mul_sub, ← Finset.sum_sub_distrib]; rfl
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), (ev j) ^ 2 / M := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ (abs_sub_min_le_sq_div hM_pos (ev j)).2) (by positivity)
      _ = ((n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), (ev j) ^ 2) * (1 / M) := by
            rw [← Finset.sum_div]; ring
      _ ≤ 1 / M := by
            simpa using mul_le_mul_of_nonneg_right (sum_sq_eigenvalues_wigner_le p n ω)
              (by positivity : 0 ≤ 1 / M)
  have hdiff2 : |S_abs - S_M| ≤ ε / 4 :=
    (abs_of_nonneg hdiff2_nonneg).trans_le (hdiff2_le.trans hinvM)
  let E_n : ℝ := @SimpleGraph.energy (Fin (n + 1)) _ _ (coupledGraph (n + 1) ω)
    (Classical.decRel _) / (n + 1 : ℝ) ^ ((3 : ℝ) / 2)
  have hE_eq : g (n + 1) (coupledGraphNat ω) = E_n := by
    dsimp only [g, E_n]
    rw [Nat.cast_add, Nat.cast_one]
  rw [Real.dist_eq, hE_eq]
  calc |E_n - c| = |(E_n - S_abs) + (S_abs - S_M) + (S_M - c)| := by ring_nf
    _ ≤ |E_n - S_abs| + |S_abs - S_M| + |S_M - c| := abs_add_three _ _ _
    _ < ε := by linarith

end WignerPerturbation

end SimpleGraph
