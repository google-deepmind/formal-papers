module

public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Conditional Cross-Entropy Gibbs Bound, Independent Super-Additivity, and Lookup Fano Bounds

Conditional cross-entropy in `[0, ∞]` and `ℝ` with Gibbs' lower bound and equality
characterization (`condCrossEntropyRV`, `condCrossEntropyRVReal`,
`ofReal_condEntropyRVReal_le_condCrossEntropyRV`), super-additivity of mutual information over
independent sources (`sum_toReal_mutualInfoRV_le_shannonEntropyRVReal`), and Fano-type bounds for
uniform random-index lookup channels (`condEntropyRVReal_eval_index_ge`,
`fano_eval_index_entropy_error_ge`).

## References

* Wenhui Chen, Jianlin Chen, Ziyao Lin, Chi Man Vong, *The Capability Convergence Hypothesis:
  Capability from Access Structure, Not Scale*, arXiv:2607.14144 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Conditional cross-entropy and Gibbs' lower bound -/

section CondCrossEntropy
variable {Ω X Y : Type*}

private lemma singleton_eq_zero_of_snd_zero [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ρ : Measure (X × Y)} {y : Y} (hy : ρ.snd {y} = 0) (x : X) :
    ρ {(x, y)} = 0 :=
  nonpos_iff_eq_zero.mp <| ((measure_mono (Set.singleton_subset_iff.mpr rfl)).trans_eq
    (Measure.snd_apply (measurableSet_singleton y)).symm).trans_eq hy

section FiberHelpers
variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
  [MeasurableSingletonClass Y]
private lemma snd_apply_singleton_eq_sum (ρ : Measure (X × Y)) (y : Y) :
    ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ {y} : Finset (X × Y)) : Set (X × Y)) by ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]

private def fiberPMF (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) (hy : ρ.snd {y} ≠ 0) :
    PMF X := PMF.ofFintype (fun x ↦ ρ {(x, y)} * (ρ.snd {y})⁻¹) (by
  rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum ρ y,
    ENNReal.mul_inv_cancel hy (measure_ne_top _ _)])

private lemma fiber_condEntropy_eq_mul (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] {y : Y}
    (hy : ρ.snd {y} ≠ 0) :
    (∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) =
      ρ.snd.real {y} * pmfShannonEntropyReal (fiberPMF ρ y hy) := by
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : ρ {(x, y)} = 0
  · simp [Measure.real, hxy, fiberPMF]
  · have hxp : 0 < ρ.real {(x, y)} := ENNReal.toReal_pos hxy (measure_ne_top _ _)
    have hyp : 0 < ρ.snd.real {y} := ENNReal.toReal_pos hy (measure_ne_top _ _)
    rw [show (fiberPMF ρ y hy x).toReal = ρ.real {(x, y)} / ρ.snd.real {y} by
      simp [fiberPMF, Measure.real, div_eq_mul_inv], Real.negMulLog,
      Real.log_div hxp.ne' hyp.ne', Real.log_div hyp.ne' hxp.ne']
    have := hyp.ne'; field_simp; ring

private lemma fiber_condEntropy_ofReal_eq (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] {y : Y}
    (hy : ρ.snd {y} ≠ 0) :
    ENNReal.ofReal (∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) =
      ρ.snd {y} * pmfShannonEntropy (fiberPMF ρ y hy) := by
  rw [fiber_condEntropy_eq_mul ρ hy, ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]

private lemma fiber_condCrossEntropy_eq_mul (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (q : Y → PMF X) {y : Y} (hy : ρ.snd {y} ≠ 0) :
    (∑ x : X, ρ {(x, y)} * (-ENNReal.log (q y x)).toENNReal) =
      ρ.snd {y} * pmfCrossEntropy (fiberPMF ρ y hy) (q y) := by
  rw [pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [fiberPMF, PMF.ofFintype_apply]; rw [← mul_assoc, mul_left_comm (ρ.snd {y}),
    ENNReal.mul_inv_cancel hy (measure_ne_top _ _), mul_one]

private lemma fiber_condEntropy_nonneg (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) :
    0 ≤ ∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := by
  by_cases hy : ρ.snd {y} = 0
  · simp [Measure.real, singleton_eq_zero_of_snd_zero hy]
  · rw [fiber_condEntropy_eq_mul ρ hy]
    exact mul_nonneg measureReal_nonneg (pmfShannonEntropyReal_nonneg _)

private lemma fiber_gibbs_le (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (q : Y → PMF X) (y : Y) :
    ENNReal.ofReal (∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) ≤
      ∑ x : X, ρ {(x, y)} * (-ENNReal.log (q y x)).toENNReal := by
  by_cases hy : ρ.snd {y} = 0
  · simp [Measure.real, singleton_eq_zero_of_snd_zero hy]
  · rw [fiber_condEntropy_ofReal_eq ρ hy, fiber_condCrossEntropy_eq_mul ρ q hy]
    exact mul_le_mul' le_rfl (pmfShannonEntropy_le_pmfCrossEntropy _ _)
end FiberHelpers

private lemma mul_neg_log_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (q : Y → PMF X) (x : X) (y : Y) :
    0 ≤ ρ.real {(x, y)} * (-Real.log (q y x).toReal) :=
  mul_nonneg measureReal_nonneg (neg_nonneg.mpr <| Real.log_nonpos ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top ((q y).coe_le_one x)))

section FiniteAlphabets
variable [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- Extended-nonnegative conditional cross-entropy of `ρ` relative to `q : Y → PMF X`. -/
def condCrossEntropy (ρ : Measure (X × Y)) (q : Y → PMF X) : ℝ≥0∞ :=
  ∑ y : Y, ∑ x : X, ρ {(x, y)} * (-ENNReal.log (q y x)).toENNReal

/-- Definitional unfolding of `condCrossEntropy`. -/
theorem condCrossEntropy_def (ρ : Measure (X × Y)) (q : Y → PMF X) : condCrossEntropy ρ q =
    ∑ y : Y, ∑ x : X, ρ {(x, y)} * (-ENNReal.log (q y x)).toENNReal := by rfl

/-- Conditional cross-entropy of the zero measure vanishes. -/
@[simp, grind =] theorem condCrossEntropy_zero (q : Y → PMF X) :
    condCrossEntropy (0 : Measure (X × Y)) q = 0 := by simp [condCrossEntropy_def]

/-- Extended-nonnegative conditional cross-entropy `H_×(U ∣ V; q)` under `P`. -/
def condCrossEntropyRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω) (q : Y → PMF X) : ℝ≥0∞ :=
  condCrossEntropy (P.map fun ω ↦ (U ω, V ω)) q

/-- Definitional unfolding of `condCrossEntropyRV`. -/
theorem condCrossEntropyRV_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) (q : Y → PMF X) :
    condCrossEntropyRV U V P q = condCrossEntropy (P.map fun ω ↦ (U ω, V ω)) q := by rfl

/-- Real-valued conditional cross-entropy of `ρ` relative to `q : Y → PMF X`. -/
def condCrossEntropyReal (ρ : Measure (X × Y)) (q : Y → PMF X) : ℝ :=
  ∑ y : Y, ∑ x : X, ρ.real {(x, y)} * (-Real.log (q y x).toReal)

/-- Definitional unfolding of `condCrossEntropyReal`. -/
theorem condCrossEntropyReal_def (ρ : Measure (X × Y)) (q : Y → PMF X) :
    condCrossEntropyReal ρ q =
      ∑ y : Y, ∑ x : X, ρ.real {(x, y)} * (-Real.log (q y x).toReal) := by rfl

/-- Real-valued conditional cross-entropy of the zero measure vanishes. -/
@[simp, grind =] theorem condCrossEntropyReal_zero (q : Y → PMF X) :
    condCrossEntropyReal (0 : Measure (X × Y)) q = 0 := by simp [condCrossEntropyReal_def]

/-- Real-valued conditional cross-entropy is always nonnegative. -/
theorem condCrossEntropyReal_nonneg (ρ : Measure (X × Y)) (q : Y → PMF X) :
    0 ≤ condCrossEntropyReal ρ q :=
  Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x _ ↦ mul_neg_log_nonneg ρ q x y

/-- Real-valued conditional cross-entropy `H_{×,ℝ}(U ∣ V; q)` under `P`. -/
def condCrossEntropyRVReal (U : Ω → X) (V : Ω → Y) (P : Measure Ω) (q : Y → PMF X) : ℝ :=
  condCrossEntropyReal (P.map fun ω ↦ (U ω, V ω)) q

/-- Definitional unfolding of `condCrossEntropyRVReal`. -/
theorem condCrossEntropyRVReal_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) (q : Y → PMF X) :
    condCrossEntropyRVReal U V P q = condCrossEntropyReal (P.map fun ω ↦ (U ω, V ω)) q := by rfl

/-- Real-valued random-variable conditional cross-entropy is nonnegative. -/
theorem condCrossEntropyRVReal_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω) (q : Y → PMF X) :
    0 ≤ condCrossEntropyRVReal U V P q := condCrossEntropyReal_nonneg _ q

/-- Under `ρ {(x, y)} ≠ 0 → q y x ≠ 0`, `condCrossEntropy` equals `ofReal` of the real value. -/
theorem condCrossEntropy_eq_ofReal_condCrossEntropyReal (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (q : Y → PMF X) (hq : ∀ x y, ρ {(x, y)} ≠ 0 → q y x ≠ 0) :
    condCrossEntropy ρ q = ENNReal.ofReal (condCrossEntropyReal ρ q) := by
  rw [condCrossEntropy_def, condCrossEntropyReal_def, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
    Finset.sum_nonneg fun x _ ↦ mul_neg_log_nonneg ρ q x y]
  refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_neg_log_nonneg ρ q x y).symm
  by_cases hxy : ρ {(x, y)} = 0
  · simp [Measure.real, hxy]
  · rw [ENNReal.log_pos_real (hq x y hxy) ((q y).apply_ne_top x), ← EReal.coe_neg,
      EReal.real_coe_toENNReal, ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ρ _)]

/-- When `(U, V)_# P` supports `q`, `condCrossEntropyRV` equals `ofReal` of the real value. -/
theorem condCrossEntropyRV_eq_ofReal_condCrossEntropyRVReal (U : Ω → X) (V : Ω → Y)
    (P : Measure Ω) [IsFiniteMeasure P] (q : Y → PMF X)
    (hq : ∀ x y, (P.map fun ω ↦ (U ω, V ω)) {(x, y)} ≠ 0 → q y x ≠ 0) :
    condCrossEntropyRV U V P q = ENNReal.ofReal (condCrossEntropyRVReal U V P q) :=
  condCrossEntropy_eq_ofReal_condCrossEntropyReal _ q hq

section Singletons
variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- **Gibbs' conditional cross-entropy lower bound** for a finite joint measure `ρ`. -/
theorem ofReal_condEntropyReal_le_condCrossEntropy (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (q : Y → PMF X) : ENNReal.ofReal (condEntropyReal ρ) ≤ condCrossEntropy ρ q := by
  rw [condEntropyReal_def, condCrossEntropy_def,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ fiber_condEntropy_nonneg ρ y]
  exact Finset.sum_le_sum fun y _ ↦ fiber_gibbs_le ρ q y

/-- **Equality in Gibbs' conditional cross-entropy bound** for a finite joint measure `ρ`. -/
theorem condCrossEntropy_eq_ofReal_condEntropyReal_iff (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (q : Y → PMF X) :
    condCrossEntropy ρ q = ENNReal.ofReal (condEntropyReal ρ) ↔
      ∀ y : Y, ρ.snd {y} ≠ 0 → ∀ x : X, q y x = ρ {(x, y)} * (ρ.snd {y})⁻¹ := by
  classical
  let a (y : Y) :=
    ENNReal.ofReal (∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}))
  let b (y : Y) := ∑ x : X, ρ {(x, y)} * (-ENNReal.log (q y x)).toENNReal
  have heq : condCrossEntropy ρ q = ENNReal.ofReal (condEntropyReal ρ) ↔ ∀ y, b y = a y := by
    rw [condCrossEntropy_def, condEntropyReal_def,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ fiber_condEntropy_nonneg ρ y]
    refine ⟨fun h y ↦ le_antisymm ?_ (fiber_gibbs_le ρ q y),
      fun h ↦ Finset.sum_congr rfl fun y _ ↦ h y⟩
    exact (ENNReal.add_le_add_iff_right (ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.ofReal_lt_top).ne).mp <| (add_le_add le_rfl (Finset.sum_le_sum fun z _ ↦
        fiber_gibbs_le ρ q z)).trans_eq ((Finset.add_sum_erase Finset.univ b
          (Finset.mem_univ y)).trans (h.trans (Finset.add_sum_erase Finset.univ a
            (Finset.mem_univ y)).symm))
  rw [heq]; refine ⟨fun h y hy x ↦ ?_, fun h y ↦ ?_⟩
  · have hy_eq := h y
    rw [show b y = ρ.snd {y} * pmfCrossEntropy (fiberPMF ρ y hy) (q y) from
        fiber_condCrossEntropy_eq_mul ρ q hy, show a y = ρ.snd {y} *
        pmfShannonEntropy (fiberPMF ρ y hy) from fiber_condEntropy_ofReal_eq ρ hy] at hy_eq
    rw [← (pmfCrossEntropy_eq_pmfShannonEntropy_iff
        (pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal (fiberPMF ρ y hy) ▸
          ENNReal.ofReal_ne_top)).mp ((ENNReal.mul_right_inj hy (measure_ne_top _ _)).mp hy_eq),
      fiberPMF, PMF.ofFintype_apply]
  · by_cases hy : ρ.snd {y} = 0
    · dsimp only [a, b]; simp [Measure.real, singleton_eq_zero_of_snd_zero hy]
    · have hq_eq : q y = fiberPMF ρ y hy := PMF.ext fun x ↦ by rw [h y hy x]; rfl
      rw [show b y = ρ.snd {y} * pmfCrossEntropy (fiberPMF ρ y hy) (q y) from
          fiber_condCrossEntropy_eq_mul ρ q hy, hq_eq, pmfCrossEntropy_self,
        ← fiber_condEntropy_ofReal_eq ρ hy]

/-- **Gibbs' conditional cross-entropy lower bound** for random variables `U` and `V`. -/
theorem ofReal_condEntropyRVReal_le_condCrossEntropyRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsFiniteMeasure P] (q : Y → PMF X) : ENNReal.ofReal (condEntropyRVReal U V P) ≤
    condCrossEntropyRV U V P q := ofReal_condEntropyReal_le_condCrossEntropy _ q

/-- **Equality in Gibbs' conditional cross-entropy bound** for random variables `U` and `V`. -/
theorem condCrossEntropyRV_eq_ofReal_condEntropyRVReal_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (q : Y → PMF X) :
    condCrossEntropyRV U V P q = ENNReal.ofReal (condEntropyRVReal U V P) ↔
      ∀ y : Y, (P.map V) {y} ≠ 0 →
        ∀ x : X, q y x = (P.map fun ω ↦ (U ω, V ω)) {(x, y)} * ((P.map V) {y})⁻¹ := by
  rw [condCrossEntropyRV_def, condEntropyRVReal_def,
    condCrossEntropy_eq_ofReal_condEntropyReal_iff, Measure.snd_map_prodMk₀ hU hV]

/-- Real-valued **Gibbs' conditional cross-entropy inequality** for a finite joint measure `ρ`. -/
theorem condEntropyReal_le_condCrossEntropyReal (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (q : Y → PMF X) (hq : ∀ x y, ρ {(x, y)} ≠ 0 → q y x ≠ 0) :
    condEntropyReal ρ ≤ condCrossEntropyReal ρ q :=
  (ENNReal.ofReal_le_ofReal_iff (condCrossEntropyReal_nonneg ρ q)).mp <|
    (ofReal_condEntropyReal_le_condCrossEntropy ρ q).trans_eq
      (condCrossEntropy_eq_ofReal_condCrossEntropyReal ρ q hq)

/-- Real-valued **Gibbs' conditional cross-entropy inequality** for random variables `U`, `V`. -/
theorem condEntropyRVReal_le_condCrossEntropyRVReal (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsFiniteMeasure P] (q : Y → PMF X) (hq : ∀ x y, (P.map fun ω ↦ (U ω, V ω)) {(x, y)} ≠ 0 →
    q y x ≠ 0) : condEntropyRVReal U V P ≤ condCrossEntropyRVReal U V P q :=
  condEntropyReal_le_condCrossEntropyReal _ q hq

/-- Real-valued equality characterization for Gibbs' conditional cross-entropy inequality. -/
theorem condCrossEntropyRVReal_eq_condEntropyRVReal_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (q : Y → PMF X)
    (hq : ∀ x y, (P.map fun ω ↦ (U ω, V ω)) {(x, y)} ≠ 0 → q y x ≠ 0) :
    condCrossEntropyRVReal U V P q = condEntropyRVReal U V P ↔
      ∀ y : Y, (P.map V) {y} ≠ 0 →
        ∀ x : X, q y x = (P.map fun ω ↦ (U ω, V ω)) {(x, y)} * ((P.map V) {y})⁻¹ := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (condCrossEntropyRVReal_nonneg U V P q)
      (show 0 ≤ condEntropyRVReal U V P from
        Finset.sum_nonneg fun y _ ↦ fiber_condEntropy_nonneg _ y),
    ← condCrossEntropyRV_eq_ofReal_condCrossEntropyRVReal U V P q hq,
    condCrossEntropyRV_eq_ofReal_condEntropyRVReal_iff hU hV q]
end Singletons
end FiniteAlphabets
end CondCrossEntropy

/-! ### 2. Super-additivity of mutual information over mutually independent sources -/

section MutualInfoSuperadditive
variable {Ω β : Type*} [MeasurableSpace Ω]

/-- Conditional chain rule subadditivity: `H_{P,ℝ}((V_i)_i ∣ S) ≤ ∑ i, H_{P,ℝ}(V_i ∣ S)`. -/
theorem condEntropyRVReal_pi_le_sum {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {V : ∀ i : Fin N, Ω → α i} {S : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) :
    condEntropyRVReal (fun ω i ↦ V i ω) S P ≤ ∑ i : Fin N, condEntropyRVReal (V i) S P := by
  induction N with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty, show (fun ω (i : Fin 0) ↦ V i ω) =
      fun _ ↦ default by ext ω i; exact i.elim0, condEntropyRVReal_const_left default hS]
  | succ m ih =>
    let e : (∀ i : Fin (m + 1), α i) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hm := AEMeasurable.of_eval fun j : Fin m ↦ hV j.castSucc
    rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hV) hS,
      show e ∘ (fun ω i ↦ V i ω) = fun ω ↦ (V (Fin.last m) ω, fun j : Fin m ↦ V j.castSucc ω) by
        funext ω; ext1 <;> [rfl; (funext j; rfl)],
      condEntropyRVReal_prod_left (hV (Fin.last m)) hm hS, Fin.sum_univ_castSucc]
    linarith [condEntropyRVReal_prod_right_le (hV (Fin.last m)) hm hS, ih fun j ↦ hV j.castSucc]

/-- Joint Shannon entropy of an `iIndepFun` family equals the sum of marginal entropies. -/
theorem shannonEntropyRVReal_pi_eq_sum_of_iIndepFun {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {V : ∀ i : Fin N, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : ∀ i, AEMeasurable (V i) P) (hind : iIndepFun V P) :
    shannonEntropyRVReal (fun ω i ↦ V i ω) P = ∑ i : Fin N, shannonEntropyRVReal (V i) P := by
  let V' := fun i ↦ (hV i).mk (V i); have hV'_ae := fun i ↦ (hV i).ae_eq_mk
  let T : Fin N → Finset (Fin N) := fun r ↦ {r}
  let φ : ∀ r, α r → (∀ j : T r, α j.val) :=
      fun r x j ↦ (Finset.mem_singleton.mp j.property).symm ▸ x
  have hsum := shannonEntropyRVReal_eq_sum_of_iIndepFun (fun i ↦ (hV i).measurable_mk) T
    (fun i j hij ↦ Finset.disjoint_singleton.mpr hij) (by ext i; simp [T]) (by
      rw [show (fun r ↦ coordBlock V' (T r)) = fun r ↦ φ r ∘ V' r by
        funext r ω ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl]
      exact ((iIndepFun_congr hV'_ae).mp hind).comp φ fun _ ↦ Measurable.of_discrete)
  rw [shannonEntropyRVReal_def, Measure.map_congr
      ((ae_all_iff.mpr hV'_ae).mono fun _ h ↦ funext h), ← shannonEntropyRVReal_def, hsum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let e : (∀ j : T r, α j.val) ≃ᵐ α r :=
    ⟨{ toFun := fun f ↦ f ⟨r, Finset.mem_singleton_self r⟩, invFun := φ r,
       left_inv := fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl,
       right_inv := fun _ ↦ rfl }, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [← shannonEntropyRVReal_comp_equiv e (measurable_coordBlock (fun i ↦
    (hV i).measurable_mk) _).aemeasurable, show e ∘ coordBlock V' (T r) = V' r from rfl,
    shannonEntropyRVReal_def, ← Measure.map_congr (hV'_ae r), ← shannonEntropyRVReal_def]

/-- **Super-additivity of mutual information**: `∑ i, (I_P(V_i; S))_ℝ ≤ (I_P((V_i)_i; S))_ℝ`. -/
theorem sum_toReal_mutualInfoRV_le_toReal_mutualInfoRV_pi {N : ℕ} {α : Fin N → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] {V : ∀ i : Fin N, Ω → α i}
    {S : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) (hind : iIndepFun V P) :
    ∑ i : Fin N, (mutualInfoRV (V i) S P).toReal ≤
      (mutualInfoRV (fun ω i ↦ V i ω) S P).toReal := by
  let _ := fun i ↦ Fintype.ofFinite (α i); let _ := Fintype.ofFinite β
  simp_rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hV _) hS]
  rw [Finset.sum_sub_distrib, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (AEMeasurable.of_eval hV) hS, shannonEntropyRVReal_pi_eq_sum_of_iIndepFun hV hind]
  linarith [condEntropyRVReal_pi_le_sum hV hS]

/-- Total mutual information of independent sources `V` with `S` is at most `H_{P,ℝ}(S)`. -/
theorem sum_toReal_mutualInfoRV_le_shannonEntropyRVReal {N : ℕ} {α : Fin N → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {V : ∀ i : Fin N, Ω → α i}
    {S : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) (hind : iIndepFun V P) :
    ∑ i : Fin N, (mutualInfoRV (V i) S P).toReal ≤ shannonEntropyRVReal S P := by
  let _ := fun i ↦ Fintype.ofFinite (α i)
  refine (sum_toReal_mutualInfoRV_le_toReal_mutualInfoRV_pi hV hS hind).trans ?_
  rw [mutualInfoRV_comm (AEMeasurable.of_eval hV) hS,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS (AEMeasurable.of_eval hV)]
  linarith [condEntropyRVReal_nonneg S (fun ω i ↦ V i ω) P]
end MutualInfoSuperadditive

/-! ### 3. Uniform-index random-lookup channel lower bound -/

section EvalIndexBounds
private lemma measure_eq_of_singleton {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  let _ := Fintype.ofFinite X; ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x
variable {Ω α β : Type*} [MeasurableSpace Ω]
private lemma pos_of_map_fin {N : ℕ} (I : Ω → Fin N) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 < N := by obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P; exact Fin.pos (I ω₀)

private lemma indepFun_prod_singleton {γ : Type*} {N : ℕ} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {I : Ω → Fin N} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hI : AEMeasurable I P) (hZ : AEMeasurable Z P)
    (hind : IndepFun I Z P) (z : γ) (i : Fin N) :
    (P.map fun ω ↦ (Z ω, I ω)) {(z, i)} = (P.map I) {i} * (P.map Z) {z} := by
  rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hI) (measurableSet_singleton _),
    show (fun ω ↦ (Z ω, I ω)) ⁻¹' {(z, i)} = (fun ω ↦ (I ω, Z ω)) ⁻¹' {(i, z)} by
      ext ω; simp [and_comm],
    ← Measure.map_apply_of_aemeasurable (hI.prodMk hZ) (measurableSet_singleton _),
    (indepFun_iff_map_prod_eq_prod_map_map hI hZ).mp hind, ← Set.singleton_prod_singleton,
    Measure.prod_prod]

private lemma indepFun_prod_singleton_real {γ : Type*} {N : ℕ} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {I : Ω → Fin N} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hI : AEMeasurable I P) (hZ : AEMeasurable Z P)
    (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹) (hind : IndepFun I Z P) (z : γ)
    (i : Fin N) : (P.map fun ω ↦ (Z ω, I ω)).real {(z, i)} = (N : ℝ)⁻¹ * (P.map Z).real {z} := by
  rw [Measure.real, indepFun_prod_singleton hI hZ hind z i, hI_unif i, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real]
variable [MeasurableSpace α]

/-- Random evaluation `ω ↦ V (I ω) ω` is a.e.-measurable when each `V i` and `I` are. -/
theorem aemeasurable_eval_index {N : ℕ} {V : Fin N → Ω → α} {I : Ω → Fin N} {P : Measure Ω}
    (hV : ∀ i, AEMeasurable (V i) P) (hI : AEMeasurable I P) :
    AEMeasurable (fun ω ↦ V (I ω) ω) P := by
  let V' := fun i ↦ (hV i).mk (V i); let I' := hI.mk I
  refine (show Measurable (fun ω ↦ V' (I' ω) ω) from fun s hs ↦ by
    rw [show (fun ω ↦ V' (I' ω) ω) ⁻¹' s = ⋃ i : Fin N, (I' ⁻¹' {i}) ∩ (V' i ⁻¹' s) by
      ext ω; exact ⟨fun h ↦ mem_iUnion.mpr ⟨I' ω, rfl, h⟩, fun h ↦
        let ⟨i, hm⟩ := mem_iUnion.mp h; mem_preimage.mpr ((mem_singleton_iff.mp hm.1).symm ▸
          mem_preimage.mp hm.2)⟩]
    exact MeasurableSet.iUnion fun i ↦
      (hI.measurable_mk (measurableSet_singleton i)).inter ((hV i).measurable_mk hs)
    ).aemeasurable.congr ?_
  filter_upwards [hI.ae_eq_mk, ae_all_iff.mpr fun i ↦ (hV i).ae_eq_mk] with ω hωI hωV
  dsimp only [V', I']; rw [← hωI, ← hωV (I ω)]

variable [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
  {P : Measure Ω} [IsProbabilityMeasure P]

private lemma indepFun_eval_preimage_eq {N : ℕ} {V : Fin N → Ω → α} {I : Ω → Fin N}
    (hV : ∀ i, AEMeasurable (V i) P) (hI : AEMeasurable I P)
    (hind_I : IndepFun I (fun ω i ↦ V i ω) P) (a : α) (i : Fin N) :
    (P.map fun ω ↦ (V (I ω) ω, I ω)) {(a, i)} = (P.map I) {i} * (P.map (V i)) {a} := by
  rw [Measure.map_apply_of_aemeasurable ((aemeasurable_eval_index hV hI).prodMk hI)
      (measurableSet_singleton _), show (fun ω ↦ (V (I ω) ω, I ω)) ⁻¹' {(a, i)} =
        (fun ω ↦ (V i ω, I ω)) ⁻¹' {(a, i)} by
      ext ω; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩,
    ← Measure.map_apply_of_aemeasurable ((hV i).prodMk hI) (measurableSet_singleton _)]
  exact indepFun_prod_singleton hI (hV i) (hind_I.comp measurable_id (measurable_pi_apply i)) a i

/-- Marginal law of `ω ↦ V (I ω) ω` equals `μ₀` when `I ⟂ᵢ V` and each `V i` has law `μ₀`. -/
theorem map_eval_index_eq {N : ℕ} [Finite α] {V : Fin N → Ω → α} {I : Ω → Fin N} {μ₀ : Measure α}
    (hV : ∀ i, AEMeasurable (V i) P) (hI : AEMeasurable I P) (hV_law : ∀ i, P.map (V i) = μ₀)
    (hind_I : IndepFun I (fun ω i ↦ V i ω) P) : P.map (fun ω ↦ V (I ω) ω) = μ₀ := by
  let _ := Fintype.ofFinite α
  have _ := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  refine measure_eq_of_singleton fun a ↦ ?_
  rw [← Measure.fst_map_prodMk₀ (aemeasurable_eval_index hV hI) hI,
    Measure.fst_apply (measurableSet_singleton a), show Prod.fst ⁻¹' ({a} : Set α) =
      (({a} ×ˢ Finset.univ : Finset (α × Fin N)) : Set (α × Fin N)) by ext ⟨x, y⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton]
  simp_rw [indepFun_eval_preimage_eq hV hI hind_I a, hV_law, ← Finset.sum_mul]
  rw [sum_measure_singleton (s := Finset.univ), Finset.coe_univ, measure_univ, one_mul]

/-- The randomly indexed lookup variable `ω ↦ V (I ω) ω` is independent of the index `I`. -/
theorem indepFun_eval_index {N : ℕ} [Finite α] {V : Fin N → Ω → α} {I : Ω → Fin N}
    {μ₀ : Measure α} (hV : ∀ i, AEMeasurable (V i) P) (hI : AEMeasurable I P)
    (hV_law : ∀ i, P.map (V i) = μ₀) (hind_I : IndepFun I (fun ω i ↦ V i ω) P) :
    IndepFun (fun ω ↦ V (I ω) ω) I P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_eval_index hV hI) hI]
  refine measure_eq_of_singleton fun ⟨a, i⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton,
    indepFun_eval_preimage_eq hV hI hind_I a i, hV_law i,
    map_eval_index_eq hV hI hV_law hind_I, mul_comm]

/-- Exact index-averaging identity: `H_{P,ℝ}(V_I ∣ S, I) = (∑ i, H_{P,ℝ}(V_i ∣ S)) / N`. -/
theorem condEntropyRVReal_eval_index_eq {N : ℕ} [Fintype α] [Fintype β] {V : Fin N → Ω → α}
    {S : Ω → β} {I : Ω → Fin N} (hV : ∀ i, AEMeasurable (V i) P) (hS : AEMeasurable S P)
    (hI : AEMeasurable I P) (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹)
    (hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P) :
    condEntropyRVReal (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P =
      (∑ i : Fin N, condEntropyRVReal (V i) S P) / N := by
  have hVt := aemeasurable_eval_index hV hI
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_map_fin I P).ne'
  rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk₀ hVt (hS.prodMk hI),
    Fintype.sum_prod_type, Finset.sum_comm, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk₀ (hV i) hS]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hj : (P.map fun ω ↦ (V (I ω) ω, (S ω, I ω))).real {(x, (s, i))} =
      (N : ℝ)⁻¹ * (P.map fun ω ↦ (V i ω, S ω)).real {(x, s)} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hVt.prodMk (hS.prodMk hI))
        (measurableSet_singleton _), show (fun ω ↦ (V (I ω) ω, (S ω, I ω))) ⁻¹' {(x, (s, i))} =
          (fun ω ↦ ((V i ω, S ω), I ω)) ⁻¹' {((x, s), i)} by ext ω; simp only
            [mem_preimage, mem_singleton_iff, Prod.mk.injEq]; exact ⟨fun ⟨a, b, c⟩ ↦
            ⟨⟨c ▸ a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ ↦ ⟨c.symm ▸ a, b, c⟩⟩, ←
        Measure.map_apply_of_aemeasurable (((hV i).prodMk hS).prodMk hI)
          (measurableSet_singleton _)]
    exact indepFun_prod_singleton_real hI ((hV i).prodMk hS) hI_unif (hind_I.comp measurable_id
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)) (x, s) i
  rw [hj, indepFun_prod_singleton_real hI hS hI_unif (hind_I.comp measurable_id measurable_snd)]
  by_cases h0 : (P.map fun ω ↦ (V i ω, S ω)).real {(x, s)} = 0
  · simp [h0]
  · rw [mul_div_mul_left _ _ (inv_ne_zero hN_ne)]; ring

/-- Exact index-averaging identity: `(I_P(V_I; S, I))_ℝ = (∑ i, (I_P(V_i; S))_ℝ) / N`. -/
theorem toReal_mutualInfoRV_eval_index_eq {N : ℕ} [Finite α] [Finite β] {V : Fin N → Ω → α}
    {S : Ω → β} {I : Ω → Fin N} {μ₀ : Measure α} (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) (hI : AEMeasurable I P) (hV_law : ∀ i, P.map (V i) = μ₀)
    (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹)
    (hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P) :
    (mutualInfoRV (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P).toReal =
      (∑ i : Fin N, (mutualInfoRV (V i) S P).toReal) / N := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_map_fin I P).ne'
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (aemeasurable_eval_index hV hI) (hS.prodMk hI),
    shannonEntropyRVReal_def, map_eval_index_eq hV hI hV_law
      (hind_I.comp measurable_id measurable_fst), condEntropyRVReal_eval_index_eq hV hS hI
      hI_unif hind_I]
  simp_rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hV _) hS]
  rw [Finset.sum_sub_distrib, sub_div, show ∑ i : Fin N, shannonEntropyRVReal (V i) P =
    N * shannonEntropyReal μ₀ by simp_rw [shannonEntropyRVReal_def, hV_law, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul], mul_div_cancel_left₀ _ hN_ne]

/-- **Random-lookup mutual information bound**: `(I_P(V_I; S, I))_ℝ ≤ H_{P,ℝ}(S) / N`. -/
theorem toReal_mutualInfoRV_eval_index_le {N : ℕ} [Finite α] [Fintype β] {V : Fin N → Ω → α}
    {S : Ω → β} {I : Ω → Fin N} {μ₀ : Measure α} (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) (hI : AEMeasurable I P) (hind_V : iIndepFun V P)
    (hV_law : ∀ i, P.map (V i) = μ₀) (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹)
    (hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P) :
    (mutualInfoRV (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P).toReal ≤
      shannonEntropyRVReal S P / N :=
  (toReal_mutualInfoRV_eval_index_eq hV hS hI hV_law hI_unif hind_I).trans_le <|
    div_le_div_of_nonneg_right (sum_toReal_mutualInfoRV_le_shannonEntropyRVReal hV hS hind_V)
      (Nat.cast_nonneg N)

/-- Random-lookup conditional entropy bound: `H_ℝ(μ₀) - H_{P,ℝ}(S)/N ≤ H_{P,ℝ}(V_I ∣ S, I)`. -/
theorem condEntropyRVReal_eval_index_ge {N : ℕ} [Fintype α] [Fintype β] {V : Fin N → Ω → α}
    {S : Ω → β} {I : Ω → Fin N} {μ₀ : Measure α} (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) (hI : AEMeasurable I P) (hind_V : iIndepFun V P)
    (hV_law : ∀ i, P.map (V i) = μ₀) (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹)
    (hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P) :
    shannonEntropyReal μ₀ - shannonEntropyRVReal S P / N ≤
      condEntropyRVReal (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P := by
  have hmi := toReal_mutualInfoRV_eval_index_le hV hS hI hind_V hV_law hI_unif hind_I
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (aemeasurable_eval_index hV hI) (hS.prodMk hI),
    shannonEntropyRVReal_def, map_eval_index_eq hV hI hV_law
      (hind_I.comp measurable_id measurable_fst)] at hmi; linarith

/-- General Fano error lower bound normalized by `log |α|` for `2 ≤ |α|`. -/
theorem div_log_card_le_error {γ : Type*} [Fintype α] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (hcard : 2 ≤ Fintype.card α) {U : Ω → α} {W : Ω → γ}
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) (g : γ → α) :
    (condEntropyRVReal U W P - Real.log 2) / Real.log (Fintype.card α) ≤
      P.real {ω | g (W ω) ≠ U ω} :=
  have hc_ge : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  (div_le_iff₀ (Real.log_pos (by linarith))).mpr <|
    (condEntropyRVReal_sub_log_two_le_mul_error hcard hU hW
      (gHat := g) (fun _ _ ↦ (Set.toFinite _).measurableSet)).trans <|
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) measureReal_nonneg

/-- **Fano error lower bound for random-lookup decoding**. -/
theorem fano_eval_index_error_ge {N : ℕ} [Fintype α] [Fintype β] {V : Fin N → Ω → α} {S : Ω → β}
    {I : Ω → Fin N} (hcard : 2 ≤ Fintype.card α) (hV : ∀ i, AEMeasurable (V i) P)
    (hS : AEMeasurable S P) (hI : AEMeasurable I P) (g : β × Fin N → α) :
    (condEntropyRVReal (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P - Real.log 2) /
        Real.log (Fintype.card α) ≤ P.real {ω | g (S ω, I ω) ≠ V (I ω) ω} :=
  div_log_card_le_error hcard (aemeasurable_eval_index hV hI) (hS.prodMk hI) g

/-- Combined random-lookup Fano error lower bound in terms of `H_ℝ(μ₀)` and `H_{P,ℝ}(S)`. -/
theorem fano_eval_index_entropy_error_ge {N : ℕ} [Fintype α] [Fintype β] {V : Fin N → Ω → α}
    {S : Ω → β} {I : Ω → Fin N} {μ₀ : Measure α} (hcard : 2 ≤ Fintype.card α)
    (hV : ∀ i, AEMeasurable (V i) P) (hS : AEMeasurable S P) (hI : AEMeasurable I P)
    (hind_V : iIndepFun V P) (hV_law : ∀ i, P.map (V i) = μ₀)
    (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹)
    (hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P) (g : β × Fin N → α) :
    (shannonEntropyReal μ₀ - shannonEntropyRVReal S P / N - Real.log 2) /
        Real.log (Fintype.card α) ≤ P.real {ω | g (S ω, I ω) ≠ V (I ω) ω} :=
  (div_le_div_of_nonneg_right (sub_le_sub_right
      (condEntropyRVReal_eval_index_ge hV hS hI hind_V hV_law hI_unif hind_I) _)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card α))).le).trans
    (fano_eval_index_error_ge hcard hV hS hI g)

/-- Uniform-alphabet random-lookup Fano error lower bound (`1 - (H(S)/N + log 2)/log |α|`). -/
theorem fano_eval_index_unif_error_ge {N : ℕ} [Fintype α] [Fintype β] {V : Fin N → Ω → α}
    {S : Ω → β} {I : Ω → Fin N} {μ₀ : Measure α} (hcard : 2 ≤ Fintype.card α)
    (hV : ∀ i, AEMeasurable (V i) P) (hS : AEMeasurable S P) (hI : AEMeasurable I P)
    (hind_V : iIndepFun V P) (hV_law : ∀ i, P.map (V i) = μ₀)
    (hμ₀_unif : ∀ a : α, μ₀ {a} = (Fintype.card α : ℝ≥0∞)⁻¹)
    (hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹)
    (hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P) (g : β × Fin N → α) :
    1 - (shannonEntropyRVReal S P / N + Real.log 2) / Real.log (Fintype.card α) ≤
      P.real {ω | g (S ω, I ω) ≠ V (I ω) ω} := by
  have _ : IsProbabilityMeasure μ₀ := hV_law ⟨0, pos_of_map_fin I P⟩ ▸
    (Measure.isProbabilityMeasure_map_iff (hV ⟨0, pos_of_map_fin I P⟩)).2 inferInstance
  have hlog_pos : 0 < Real.log (Fintype.card α) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card α))
  have hb := fano_eval_index_entropy_error_ge hcard hV hS hI hind_V hV_law hI_unif hind_I g
  rw [(shannonEntropyReal_eq_log_card_iff μ₀).mpr hμ₀_unif] at hb
  rwa [show 1 - (shannonEntropyRVReal S P / N + Real.log 2) / Real.log (Fintype.card α) =
    (Real.log (Fintype.card α) - shannonEntropyRVReal S P / N - Real.log 2) /
      Real.log (Fintype.card α) by field_simp [hlog_pos.ne']; ring]
end EvalIndexBounds

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Non-vacuity witness on `Fin 2 × (Fin 2 → Bool)` attaining `I = log 2 / 2`, `H = log 2 / 2`. -/
theorem exists_fin_two_bool_eval_index_bounds :
    ∃ (P : Measure (Fin 2 × (Fin 2 → Bool))) (V : Fin 2 → (Fin 2 × (Fin 2 → Bool)) → Bool)
      (S : Fin 2 × (Fin 2 → Bool) → Bool) (I : Fin 2 × (Fin 2 → Bool) → Fin 2),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (V i)) ∧ Measurable S ∧ Measurable I ∧
        iIndepFun V P ∧ (∀ i, P.map (V i) = (PMF.uniformFintype Bool).toMeasure) ∧
        (∀ i, (P.map I) {i} = (2 : ℝ≥0∞)⁻¹) ∧
        IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P ∧
        0 < (mutualInfoRV (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P).toReal ∧
        (mutualInfoRV (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P).toReal = Real.log 2 / 2 ∧
        0 < condEntropyRVReal (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P ∧
        condEntropyRVReal (fun ω ↦ V (I ω) ω) (fun ω ↦ (S ω, I ω)) P = Real.log 2 / 2 := by
  let μI := (PMF.uniformFintype (Fin 2)).toMeasure; let μB := (PMF.uniformFintype Bool).toMeasure
  let P := μI.prod (Measure.pi fun _ : Fin 2 ↦ μB)
  let V : Fin 2 → Fin 2 × (Fin 2 → Bool) → Bool := fun i ω ↦ ω.2 i
  let S : Fin 2 × (Fin 2 → Bool) → Bool := fun ω ↦ ω.2 0
  have hV : ∀ i, Measurable (V i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hS : Measurable S := (measurable_pi_apply 0).comp measurable_snd
  have hsnd : P.map Prod.snd = Measure.pi fun _ : Fin 2 ↦ μB := by
    dsimp only [P]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hV_law : ∀ i, P.map (V i) = μB := fun i ↦ by
    rw [show V i = Function.eval i ∘ Prod.snd from rfl, ← Measure.map_map (measurable_pi_apply i)
      measurable_snd, hsnd, (measurePreserving_eval _ i).map_eq]
  have hind_V : iIndepFun V P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hV i).aemeasurable]
    exact hsnd.trans (congrArg Measure.pi (funext fun i ↦ (hV_law i).symm))
  have hI_unif : ∀ i : Fin 2, (P.map Prod.fst) {i} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [show P.map Prod.fst = μI by dsimp only [P]; rw [Measure.map_fst_prod, measure_univ,
      one_smul], PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      PMF.uniformFintype_apply]; norm_num
  have hind_I : IndepFun Prod.fst (fun ω ↦ (fun i ↦ V i ω, S ω)) P :=
    (indepFun_prod measurable_id measurable_id).comp measurable_id
      (measurable_id.prodMk (measurable_pi_apply 0))
  have hmi : (mutualInfoRV (fun ω ↦ V (Prod.fst ω) ω) (fun ω ↦ (S ω, Prod.fst ω)) P).toReal =
      Real.log 2 / 2 := by
    rw [toReal_mutualInfoRV_eval_index_eq (fun i ↦ (hV i).aemeasurable) hS.aemeasurable
        measurable_fst.aemeasurable hV_law hI_unif hind_I, Fin.sum_univ_two,
      (mutualInfoRV_eq_zero_iff_indepFun (hV 1).aemeasurable hS.aemeasurable).mpr
        (hind_V.indepFun (by decide : (1 : Fin 2) ≠ 0)), ENNReal.toReal_zero, add_zero,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hV 0).aemeasurable hS.aemeasurable,
      show condEntropyRVReal (V 0) S P = 0 from condEntropyRVReal_comp_self (g := id)
        measurable_id hS.aemeasurable, sub_zero, shannonEntropyRVReal_def, hV_law 0,
      shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]; norm_num
  have hce : condEntropyRVReal (fun ω ↦ V (Prod.fst ω) ω) (fun ω ↦ (S ω, Prod.fst ω)) P =
      Real.log 2 / 2 := by
    have hsub := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (aemeasurable_eval_index (P := P)
      (fun i ↦ (hV i).aemeasurable) measurable_fst.aemeasurable)
      (hS.prodMk measurable_fst).aemeasurable
    rw [hmi, shannonEntropyRVReal_def, map_eval_index_eq (fun i ↦ (hV i).aemeasurable)
      measurable_fst.aemeasurable hV_law (hind_I.comp measurable_id measurable_fst),
      shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl] at hsub
    norm_num at hsub; linarith
  have hpos : 0 < Real.log 2 / 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ⟨P, V, S, Prod.fst, inferInstance, hV, hS, measurable_fst, hind_V, hV_law, hI_unif,
    hind_I, hmi ▸ hpos, hmi, hce ▸ hpos, hce⟩

/-- Non-vacuity witness for `condCrossEntropyRV` on `Bool` (exact, finite gap, and `⊤`). -/
theorem exists_bool_condCrossEntropyRV_witness :
    ∃ (P : Measure Bool) (U V : Bool → Bool) (q₀ q₁ q₂ : Bool → PMF Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧
        condCrossEntropyRV U V P q₀ = ENNReal.ofReal (condEntropyRVReal U V P) ∧
        ENNReal.ofReal (condEntropyRVReal U V P) < condCrossEntropyRV U V P q₁ ∧
        condCrossEntropyRV U V P q₁ ≠ ⊤ ∧ condCrossEntropyRV U V P q₂ = ⊤ := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  have hsing : ∀ x y : Bool,
      (P.map fun ω : Bool ↦ (id ω, id ω)) {(x, y)} = if x = y then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro x y; rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    split_ifs with hxy
    · subst hxy; rw [show (fun ω : Bool ↦ (id ω, id ω)) ⁻¹' {(x, x)} = {x} by ext b; simp,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply]
      norm_num
    · rw [show (fun ω : Bool ↦ (id ω, id ω)) ⁻¹' {(x, y)} = ∅ by
          ext b; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, id_eq,
            mem_empty_iff_false, iff_false]; exact fun ⟨h₁, h₂⟩ ↦ hxy (h₁.symm.trans h₂),
        measure_empty]
  have hce0 : condEntropyRVReal id id P = 0 :=
    condEntropyRVReal_comp_self (g := id) measurable_id measurable_id.aemeasurable
  have hc1 : condCrossEntropyRV id id P (fun _ ↦ PMF.uniformFintype Bool) =
      ENNReal.ofReal (Real.log 2) := by
    rw [condCrossEntropyRV_def, condCrossEntropy_def]
    simp_rw [hsing, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Fintype.sum_bool]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, zero_add]
    rw [ENNReal.log_pos_real (by norm_num) (by norm_num), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Real.log_inv, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal,
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨P, id, id, PMF.pure, fun _ ↦ PMF.uniformFintype Bool, fun b ↦ PMF.pure (!b),
    inferInstance, measurable_id, measurable_id,
    by rw [condCrossEntropyRV_def, condCrossEntropy_def, hce0, ENNReal.ofReal_zero]
       simp_rw [hsing, PMF.pure_apply]; simp,
    by rw [hce0, ENNReal.ofReal_zero, hc1, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num),
    by rw [hc1]; exact ENNReal.ofReal_ne_top,
    by rw [condCrossEntropyRV_def, condCrossEntropy_def]
       simp_rw [hsing, PMF.pure_apply]; simp [ENNReal.mul_top]⟩
end Witnesses
end InformationTheory
end
