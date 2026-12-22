module

public import PaperLib.Probability.BranchingProcess.MarkedLeafDepth

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Total Marked-Leaf Depth Sums on Subcritical Binary Galton–Watson Trees

This module defines the total edge-depth sum `ProbabilityTheory.markedLeafDepthSum` of all marked
leaves on a marked binary Galton–Watson tree, establishes its integrability and closed-form
expectation under `ProbabilityTheory.markedBinaryGWMeasure`, and evaluates its set-integrals and
double sums restricted to trees with one or at least two marked leaves under standard Lean axioms.

## Main declarations (in `ProbabilityTheory`)

- `markedLeafDepthSum`, `markedLeafDepthSum_eq_sum`, `markedLeafDepthSum_of_infinite`,
  `measurable_markedLeafDepthSum`, `markedLeafDepthSum_eq_mul_integral_markedLeafKernel`
- `integrable_markedLeafDepthSum_markedBinaryGWMeasure`,
  `integral_markedLeafDepthSum_markedBinaryGWMeasure`
- `setIntegral_markedLeafDepthSum_markedLeafCount_eq`,
  `setIntegral_markedLeafDepthSum_markedLeafCount_eq_one`,
  `setIntegral_markedLeafDepthSum_two_le_markedLeafCount`
- `tsum_two_le_mul_tsum_depth_markedBinaryGWMarkedLeafMeasure`,
  `tsum_depth_mul_tsum_two_le_markedBinaryGWMarkedLeafMeasure`.

## References

* Céline Bonnet, Hélène Leman, *Site frequency spectrum of a rescued population under rare
  resistant mutations*, arXiv:2303.04069 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### Private foundations -/

private lemma clamp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma clamp_mem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma isProbabilityMeasure_binary02 {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (binaryOffspringMeasure (1 - p) 0 p) :=
  isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr hp.2) le_rfl hp.1 (by ring)

private noncomputable def bernoulliInfPi (β : ℝ) : Measure (List ℕ → Bool) :=
  Measure.infinitePi fun _ : List ℕ ↦
    bernoulliMeasure true false ⟨max 0 (min 1 β), clamp_mem β⟩

private lemma isProbabilityMeasure_bernoulliInfPi (β : ℝ) :
    IsProbabilityMeasure (bernoulliInfPi β) := by dsimp [bernoulliInfPi]; infer_instance

private lemma markedBinaryGWMeasure_eq_prod {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    markedBinaryGWMeasure p β =
      (gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)).prod (bernoulliInfPi β) := by
  rw [markedBinaryGWMeasure_def, clamp_eq ⟨hp.1, by linarith [hp.2]⟩]; rfl

private lemma bernoulli_true {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    bernoulliMeasure true false ⟨β, hβ⟩ {true} = ENNReal.ofReal β := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ .of_discrete rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal hβ.1]; rfl

private lemma bernoulliInfPi_singleton_true {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (u : List ℕ) :
    bernoulliInfPi β {m | m u = true} = ENNReal.ofReal β := by
  have hc : (⟨max 0 (min 1 β), clamp_mem β⟩ : unitInterval) = ⟨β, hβ⟩ := Subtype.ext (clamp_eq hβ)
  rw [bernoulliInfPi, show {m : List ℕ → Bool | m u = true} = (fun m ↦ m u) ⁻¹' {true} from rfl,
    ← Measure.map_apply (measurable_pi_apply u) .of_discrete, Measure.infinitePi_map_eval, hc,
    bernoulli_true hβ]

private lemma measurable_ulamHarrisAlive (u : List ℕ) :
    Measurable fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u := by
  induction u with
  | nil => simp only [ulamHarrisAlive_nil]; exact measurable_const
  | cons i v ih =>
    simpa only [Function.comp_def, ulamHarrisAlive_cons] using
      (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp
        (((measurable_of_countable fun k : ℕ ↦ decide (i < k)).comp
          (measurable_pi_apply [])).prodMk (ih.comp (measurable_ulamHarrisShift [i])))

private lemma measurableSet_mem_ulamHarrisLeafSet (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ ulamHarrisLeafSet ω} := by
  rw [show {ω : List ℕ → ℕ | u ∈ ulamHarrisLeafSet ω} =
      (fun ω ↦ ulamHarrisAlive ω u) ⁻¹' {true} ∩ (fun ω ↦ ω u) ⁻¹' {0} by
    ext ω; simp [mem_ulamHarrisLeafSet_iff, mem_ulamHarrisAliveSet_iff]]
  exact (measurable_ulamHarrisAlive u .of_discrete).inter (measurable_pi_apply u .of_discrete)

private lemma measurableSet_mem_markedLeafSet (u : List ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ markedLeafSet ωm} := by
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ markedLeafSet ωm} =
      Prod.fst ⁻¹' {ω | u ∈ ulamHarrisLeafSet ω} ∩
        ((fun f : List ℕ → Bool ↦ f u) ∘ Prod.snd) ⁻¹' {true} by ext; simp]
  exact ((measurableSet_mem_ulamHarrisLeafSet u).preimage measurable_fst).inter
    ((measurable_pi_apply u).comp measurable_snd .of_discrete)

private lemma measurableSet_markedLeafCount_eq (k : ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = k} :=
  measurable_markedLeafCount (measurableSet_singleton k)

private lemma measurableSet_le_markedLeafCount (k : ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | k ≤ markedLeafCount ωm} :=
  measurable_markedLeafCount (measurableSet_Ici (a := k))

private lemma ae_nil_mem_zero_two_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ωm ∂markedBinaryGWMeasure p β, ωm.1 [] = 0 ∨ ωm.1 [] = 2 := by
  have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  have := isProbabilityMeasure_bernoulliInfPi β
  have hm : Measurable (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  rw [ae_iff, show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ (ωm.1 [] = 0 ∨ ωm.1 [] = 2)} =
      (fun ωm ↦ ωm.1 []) ⁻¹' ({0, 2}ᶜ : Set ℕ) by ext; simp [not_or],
    ← Measure.map_apply hm (MeasurableSet.compl (by measurability)),
    show (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) =
      (fun ω : List ℕ → ℕ ↦ ω []) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply []) measurable_fst,
    markedBinaryGWMeasure_eq_prod β hp, Measure.map_fst_prod,
    show bernoulliInfPi β univ = 1 from measure_univ, one_smul,
    gwTreeMeasure_map_eval, binaryOffspringMeasure_apply]; simp

private lemma ae_finite_ulamHarrisAliveSet_gwTree {p : ℝ} (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ ω ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p),
      (ulamHarrisAliveSet ω).Finite := by
  have := isProbabilityMeasure_bernoulliInfPi 0
  have hae := ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure 0 hp
  rw [ae_iff, markedBinaryGWMeasure_eq_prod 0 hp,
    show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ (ulamHarrisAliveSet ωm.1).Finite} =
      {ω | ¬ (ulamHarrisAliveSet ω).Finite} ×ˢ univ by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, mul_one] at hae
  exact ae_iff.mpr hae

private lemma uniformOn_mem_of_finite {s : Set (List ℕ)} (hs : s.Finite) (t : Set (List ℕ)) :
    uniformOn s t = (s.ncard : ℝ≥0∞)⁻¹ * ((s ∩ t).ncard : ℝ≥0∞) := by
  rw [uniformOn, cond_apply .of_discrete, Measure.count_apply_finite _ hs,
    ← Set.ncard_eq_toFinset_card s hs, Measure.count_apply_finite _ (hs.subset inter_subset_left),
    ← Set.ncard_eq_toFinset_card (s ∩ t) (hs.subset inter_subset_left)]

private lemma ulamHarrisLeafKernel_fst (ω : List ℕ → ℕ) (m : List ℕ → Bool) :
    ulamHarrisLeafKernel (ω, m) = ulamHarrisLeafKernel (ω, fun _ ↦ false) := by
  by_cases hfin : (ulamHarrisAliveSet ω).Finite <;>
    simp [ulamHarrisLeafKernel_apply, mem_ofPred_eq, hfin]

private lemma markedBinaryGWLeafMeasure_inter_gen_leafCount {p : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) {E : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hE : MeasurableSet {ωm | E ωm}) (g n : ℕ) (c : ℝ≥0∞)
    (hc : ∀ ω, (ulamHarrisAliveSet ω).Finite → ulamHarrisLeafCount ω = n →
      bernoulliInfPi β {m | E (ω, m)} = c) :
    markedBinaryGWLeafMeasure p β
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ E x.1} =
      c * ∫⁻ ω in {ω | ulamHarrisLeafCount ω = n},
        ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length + 1 = g}
          ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p) := by
  have := isProbabilityMeasure_binary02 ⟨hp.1.le, by linarith [hp.2]⟩
  have := isProbabilityMeasure_bernoulliInfPi β
  let K0 : (List ℕ → ℕ) → ℝ≥0∞ := fun ω ↦
    ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length + 1 = g}
  have hK0 : Measurable K0 :=
    (Kernel.measurable_coe ulamHarrisLeafKernel .of_discrete).comp
      (measurable_id.prodMk measurable_const)
  have hm1 : MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) |
      ulamHarrisLeafCount ωm.1 = n ∧ E ωm} :=
    ((measurable_ulamHarrisLeafCount.comp measurable_fst) (measurableSet_singleton n)).inter hE
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ E x.1} =
      {ωm | ulamHarrisLeafCount ωm.1 = n ∧ E ωm} ×ˢ {u : List ℕ | u.length + 1 = g} by
      ext ⟨⟨_, _⟩, _⟩; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h1, h2, h3⟩⟩,
    markedBinaryGWLeafMeasure_def, Measure.compProd_apply_prod hm1 .of_discrete,
    ← lintegral_indicator hm1, markedBinaryGWMeasure_eq_prod β ⟨hp.1.le, hp.2⟩,
    lintegral_prod _ ((Kernel.measurable_coe ulamHarrisLeafKernel .of_discrete).indicator
      hm1).aemeasurable]
  have hrow : ∀ ω, (∫⁻ m, {ωm' | ulamHarrisLeafCount ωm'.1 = n ∧ E ωm'}.indicator
      (fun ωm' ↦ ulamHarrisLeafKernel ωm' {u : List ℕ | u.length + 1 = g}) (ω, m)
      ∂bernoulliInfPi β) =
      {ω' | ulamHarrisLeafCount ω' = n}.indicator
        (fun ω' ↦ bernoulliInfPi β {m | E (ω', m)} * K0 ω') ω := fun ω ↦ by
    by_cases hn : ulamHarrisLeafCount ω = n
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | ulamHarrisLeafCount ω' = n} from hn),
        show (fun m ↦ {ωm' | ulamHarrisLeafCount ωm'.1 = n ∧ E ωm'}.indicator
          (fun ωm' ↦ ulamHarrisLeafKernel ωm' {u : List ℕ | u.length + 1 = g}) (ω, m)) =
          (Prod.mk ω ⁻¹' {ωm | E ωm}).indicator (fun _ ↦ K0 ω) by
        ext m; by_cases hEm : E (ω, m) <;> simp [hn, hEm, K0, ulamHarrisLeafKernel_fst],
        lintegral_indicator (hE.preimage measurable_prodMk_left), setLIntegral_const, mul_comm]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ulamHarrisLeafCount ω' = n} from hn)]; simp [hn]
  simp_rw [hrow]
  rw [show {ω' : List ℕ → ℕ | ulamHarrisLeafCount ω' = n} = ulamHarrisLeafCount ⁻¹' {n} from rfl,
    lintegral_indicator (measurable_ulamHarrisLeafCount (measurableSet_singleton n))]
  refine (setLIntegral_congr_fun_ae (measurable_ulamHarrisLeafCount (measurableSet_singleton n))
    ?_).trans (lintegral_const_mul c hK0)
  filter_upwards [ae_finite_ulamHarrisAliveSet_gwTree ⟨hp.1.le, hp.2⟩] with ω hfin hn
  rw [hc ω hfin hn]

private lemma markedGenParam_pos {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : β ∈ Icc (0 : ℝ) 1) : 0 < markedGenParam p β := by
  rw [markedGenParam_def]
  have h1 : 4 * p * (1 - p) < 1 := by nlinarith [hp.1, hp.2]
  have h2 : 4 * p * (1 - p) * (1 - β) ≤ 4 * p * (1 - p) :=
    mul_le_of_le_one_right (by nlinarith [hp.1, hp.2]) (by linarith [hβ.1])
  exact Real.sqrt_pos.mpr (by linarith)

/-! ### Total marked-leaf depth sum and multi-marked trees -/

section MarkedLeafDepthSum

/-- The total edge depth sum $\sum_{u \in \mathcal{M}(\omega, m)} |u|$ of all marked leaves on
finite trees (and $0$ when $\mathcal{T}(\omega)$ is infinite). -/
def markedLeafDepthSum (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) : ℕ :=
  {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite}.indicator
    (fun ωm' ↦ ∑ᶠ u : List ℕ, (markedLeafSet ωm').indicator List.length u) ωm

theorem markedLeafDepthSum_def :
    markedLeafDepthSum = fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite}.indicator
        (fun ωm' ↦ ∑ᶠ u : List ℕ, (markedLeafSet ωm').indicator List.length u) ωm := by rfl

/-- On any finite tree $\mathcal{T}(\omega)$, `ProbabilityTheory.markedLeafDepthSum` equals the
finite sum of $|u|$ over $u \in \mathcal{M}(\omega, m)$. -/
theorem markedLeafDepthSum_eq_sum {ωm : (List ℕ → ℕ) × (List ℕ → Bool)}
    (hfin : (ulamHarrisAliveSet ωm.1).Finite) :
    markedLeafDepthSum ωm = ∑ u ∈ (finite_markedLeafSet hfin).toFinset, u.length := by
  have hm : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
      (ulamHarrisAliveSet ωm'.1).Finite} := hfin
  rw [markedLeafDepthSum_def]; dsimp only
  rw [Set.indicator_of_mem hm, finsum_eq_sum_of_support_subset _
    (s := (finite_markedLeafSet hfin).toFinset) fun u hu ↦
      (finite_markedLeafSet hfin).mem_toFinset.mpr
        (by by_contra hnot; exact hu (Set.indicator_of_notMem hnot List.length))]
  exact Finset.sum_congr rfl fun u hu ↦
    Set.indicator_of_mem ((finite_markedLeafSet hfin).mem_toFinset.mp hu) List.length

/-- When $\mathcal{T}(\omega)$ is infinite, `ProbabilityTheory.markedLeafDepthSum` vanishes. -/
theorem markedLeafDepthSum_of_infinite {ωm : (List ℕ → ℕ) × (List ℕ → Bool)}
    (hinf : ¬ (ulamHarrisAliveSet ωm.1).Finite) : markedLeafDepthSum ωm = 0 := by
  have hm : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
      (ulamHarrisAliveSet ωm'.1).Finite} := hinf
  rw [markedLeafDepthSum_def]; dsimp only; rw [Set.indicator_of_notMem hm]

/-- Measurability of `ProbabilityTheory.markedLeafDepthSum`. -/
@[fun_prop]
theorem measurable_markedLeafDepthSum : Measurable markedLeafDepthSum := by
  let A : Set ((List ℕ → ℕ) × (List ℕ → Bool)) := {ωm | (ulamHarrisAliveSet ωm.1).Finite}
  let g : ((List ℕ → ℕ) × (List ℕ → Bool)) → ℝ≥0∞ := fun ωm ↦
    ∑' u : List ℕ, {ωm' | u ∈ markedLeafSet ωm'}.indicator (fun _ ↦ (u.length : ℝ≥0∞)) ωm
  have heq : (fun ωm ↦ (markedLeafDepthSum ωm : ℝ≥0∞)) = A.indicator g := funext fun ωm ↦ by
    by_cases hfin : (ulamHarrisAliveSet ωm.1).Finite
    · rw [Set.indicator_of_mem (show ωm ∈ A from hfin),
        markedLeafDepthSum_eq_sum hfin, Nat.cast_sum]
      dsimp [g]
      rw [tsum_eq_sum (s := (finite_markedLeafSet hfin).toFinset) fun u hu ↦
        Set.indicator_of_notMem (by simpa [(finite_markedLeafSet hfin).mem_toFinset] using hu) _]
      exact Finset.sum_congr rfl fun u hu ↦ (Set.indicator_of_mem (f := fun _ ↦ (u.length : ℝ≥0∞))
        (show ωm ∈ {ωm' | u ∈ markedLeafSet ωm'} from
          (finite_markedLeafSet hfin).mem_toFinset.mp hu)).symm
    · rw [Set.indicator_of_notMem (show ωm ∉ A from hfin),
        markedLeafDepthSum_of_infinite hfin, Nat.cast_zero]
  refine measurable_to_countable' fun k ↦ ?_
  rw [show markedLeafDepthSum ⁻¹' {k} = (A.indicator g) ⁻¹' {(k : ℝ≥0∞)} by ext ωm; simp [← heq]]
  exact ((Measurable.tsum fun u ↦ measurable_const.indicator
    (measurableSet_mem_markedLeafSet u)).indicator
    (measurableSet_finite_ulamHarrisAliveSet.preimage measurable_fst)) (measurableSet_singleton _)

/-- On any finite tree $\mathcal{T}(\omega)$,
$\mathrm{markedLeafDepthSum}(\omega, m) = K(\omega, m) \int |u|\,\mathrm{d}\kappa_\ast(u \mid
\omega, m)$. -/
theorem markedLeafDepthSum_eq_mul_integral_markedLeafKernel
    {ωm : (List ℕ → ℕ) × (List ℕ → Bool)} (hfin : (ulamHarrisAliveSet ωm.1).Finite) :
    (markedLeafDepthSum ωm : ℝ) =
      (markedLeafCount ωm : ℝ) * ∫ u : List ℕ, (u.length : ℝ) ∂markedLeafKernel ωm := by
  by_cases hne : (markedLeafSet ωm).Nonempty
  · have hmem : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := ⟨hfin, hne⟩
    have hpos : 0 < (markedLeafCount ωm : ℝ) := by
      rw [Nat.cast_pos, markedLeafCount_apply]
      exact (Set.ncard_pos (finite_markedLeafSet hfin)).mpr hne
    have hlin : ∫⁻ u : List ℕ, ENNReal.ofReal (u.length : ℝ) ∂uniformOn (markedLeafSet ωm) =
        ((markedLeafCount ωm : ℝ≥0∞))⁻¹ * (markedLeafDepthSum ωm : ℝ≥0∞) := by
      rw [uniformOn, cond, lintegral_smul_measure, ← lintegral_indicator .of_discrete,
        lintegral_count, Measure.count_apply_finite _ (finite_markedLeafSet hfin),
        ← Set.ncard_eq_toFinset_card _ (finite_markedLeafSet hfin), ← markedLeafCount_apply,
        tsum_eq_sum (s := (finite_markedLeafSet hfin).toFinset) fun u hu ↦
          Set.indicator_of_notMem (by simpa [(finite_markedLeafSet hfin).mem_toFinset] using hu) _,
        markedLeafDepthSum_eq_sum hfin, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun u hu ↦ by
        rw [Set.indicator_of_mem ((finite_markedLeafSet hfin).mem_toFinset.mp hu),
          ENNReal.ofReal_natCast]
    rw [show ∫ u : List ℕ, (u.length : ℝ) ∂markedLeafKernel ωm =
        (markedLeafDepthSum ωm : ℝ) / (markedLeafCount ωm : ℝ) by
      rw [markedLeafKernel_apply, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), add_zero,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
          (measurable_of_countable _).aestronglyMeasurable,
        hlin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, inv_mul_eq_div], mul_div_cancel₀ _ hpos.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [markedLeafDepthSum_eq_sum hfin,
      show (finite_markedLeafSet hfin).toFinset = ∅ by ext u; simp [hne],
      Finset.sum_empty, Nat.cast_zero, markedLeafCount_apply, hne, Set.ncard_empty, Nat.cast_zero,
      zero_mul]

private lemma sum_length_eq_tsum_filter_card (M : Finset (List ℕ)) :
    (∑ u ∈ M, (u.length : ℝ≥0∞)) =
      ∑' d : ℕ, (d : ℝ≥0∞) * ((M.filter fun u ↦ u.length = d).card : ℝ≥0∞) := by
  classical
  let N := M.sup List.length + 1
  rw [tsum_eq_sum (s := Finset.range N) fun d hd ↦ by
    have h0 : M.filter (fun u ↦ u.length = d) = ∅ := Finset.filter_eq_empty_iff.mpr fun u hu _ ↦
      by have := Finset.le_sup (f := List.length) hu; rw [Finset.mem_range, not_lt] at hd; omega
    simp [h0], ← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range N)
      fun u hu ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hu))]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma lintegral_mul_nat_eq_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℕ} (hf : Measurable f) {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (f x : ℝ≥0∞) * g x ∂μ = ∑' n : ℕ, (n : ℝ≥0∞) * ∫⁻ x in f ⁻¹' {n}, g x ∂μ := by
  have h : (fun x ↦ (f x : ℝ≥0∞) * g x) =
      fun x ↦ ∑' n : ℕ, (f ⁻¹' {n}).indicator (fun y ↦ (n : ℝ≥0∞) * g y) x := funext fun x ↦ by
    rw [tsum_eq_single (f x)]; · simp [Set.indicator_of_mem]
    · intro n hn; simp [Set.mem_preimage, Ne.symm hn]
  rw [lintegral_congr fun x ↦ congrFun h x,
    lintegral_tsum (f := fun n x ↦ (f ⁻¹' {n}).indicator (fun y ↦ (n : ℝ≥0∞) * g y) x)
      fun n ↦ ((hg.const_mul (n : ℝ≥0∞)).indicator (hf (measurableSet_singleton n))).aemeasurable]
  exact tsum_congr fun n ↦ by
    rw [lintegral_indicator (hf (measurableSet_singleton n)), lintegral_const_mul _ hg]

private lemma lintegral_markedLeafDepthSum_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∫⁻ ωm, (markedLeafDepthSum ωm : ℝ≥0∞) ∂markedBinaryGWMeasure p β =
      ENNReal.ofReal (max 0 (min 1 β) * (1 - p) * (2 * p) / (1 - 2 * p) ^ 2) := by
  let β₀ := max 0 (min 1 β); have hβ₀ : β₀ ∈ Icc (0 : ℝ) 1 := clamp_mem β
  have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  have := isProbabilityMeasure_bernoulliInfPi β
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · have hmeas2 : (markedBinaryGWMeasure 0 β) {ωm | ωm.1 [] = 2} = 0 := by
      rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 2} = {ω | ω [] = 2} ×ˢ univ by
          ext ⟨_, _⟩; simp, markedBinaryGWMeasure_eq_prod β hp, Measure.prod_prod, measure_univ,
        mul_one, show {ω : List ℕ → ℕ | ω [] = 2} = (fun ω ↦ ω []) ⁻¹' {2} from rfl,
        ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 2),
        gwTreeMeasure_map_eval, binaryOffspringMeasure_apply]; simp
    have hae0 : ∀ᵐ ωm ∂markedBinaryGWMeasure 0 β, (markedLeafDepthSum ωm : ℝ≥0∞) = 0 := by
      filter_upwards [ae_nil_mem_zero_two_markedBinaryGWMeasure β hp,
        ae_iff.mpr (by simpa using hmeas2 : (markedBinaryGWMeasure 0 β) {ωm | ¬ ωm.1 [] ≠ 2} = 0),
        ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp] with ωm h02 hne2 hfin
      rw [markedLeafDepthSum_eq_sum hfin, Finset.sum_eq_zero fun u hu ↦ by
        have hul := markedLeafSet_subset_ulamHarrisLeafSet ωm
          ((finite_markedLeafSet hfin).mem_toFinset.mp hu)
        rw [ulamHarrisLeafSet_of_nil_eq_zero (h02.resolve_right hne2), mem_singleton_iff] at hul
        simp [hul], Nat.cast_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]; simp
  · have hp' : p ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hp0, hp.2⟩
    have hm : Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
        (markedLeafDepthSum ωm : ℝ≥0∞) :=
      (measurable_of_countable fun k : ℕ ↦ (k : ℝ≥0∞)).comp measurable_markedLeafDepthSum
    rw [markedBinaryGWMeasure_eq_prod β hp, lintegral_prod _ hm.aemeasurable]
    have hBeq : bernoulliInfPi β = bernoulliInfPi β₀ := by
      dsimp only [bernoulliInfPi]; congr 2; funext _
      exact congrArg _ (Subtype.ext (clamp_eq hβ₀).symm)
    have hinner : (fun ω ↦ ∫⁻ m, (markedLeafDepthSum (ω, m) : ℝ≥0∞) ∂bernoulliInfPi β) =ᵐ[
        gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)]
        fun ω ↦ ENNReal.ofReal β₀ * ∑' d : ℕ, (d : ℝ≥0∞) * ((ulamHarrisLeafCount ω : ℝ≥0∞) *
          ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length = d}) := by
      filter_upwards [ae_finite_ulamHarrisAliveSet_gwTree hp] with ω hfin
      classical
      set L := (finite_ulamHarrisLeafSet hfin).toFinset
      have hmu : ∀ u : List ℕ, MeasurableSet {m' : List ℕ → Bool | m' u = true} := fun u ↦
        show MeasurableSet ((fun m' : List ℕ → Bool ↦ m' u) ⁻¹' {true}) from
          measurable_pi_apply u .of_discrete
      have hsum_m : ∀ m : List ℕ → Bool, (markedLeafDepthSum (ω, m) : ℝ≥0∞) =
          ∑ u ∈ L, {m' : List ℕ → Bool | m' u = true}.indicator
            (fun _ ↦ (u.length : ℝ≥0∞)) m := fun m ↦ by
        rw [markedLeafDepthSum_eq_sum hfin, Nat.cast_sum,
          show (finite_markedLeafSet hfin).toFinset = L.filter (fun u ↦ m u = true) by
            ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset, mem_markedLeafSet_iff],
          Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : m u = true <;> simp [h]
      simp_rw [hsum_m]
      rw [lintegral_finsetSum L (fun u _ ↦ measurable_const.indicator (hmu u)),
        Finset.sum_congr rfl fun u _ ↦ by rw [lintegral_indicator (hmu u), setLIntegral_const,
          hBeq, bernoulliInfPi_singleton_true hβ₀ u, mul_comm],
        ← Finset.mul_sum, sum_length_eq_tsum_filter_card L]
      congr 1; refine tsum_congr fun d ↦ ?_; congr 1
      have hmem : (ω, fun _ : List ℕ ↦ false) ∈
          {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite} := hfin
      have hc : (ulamHarrisLeafSet ω ∩ {u : List ℕ | u.length = d}).ncard =
          (L.filter fun u ↦ u.length = d).card := by
        rw [Set.ncard_eq_toFinset_card _ ((finite_ulamHarrisLeafSet hfin).subset inter_subset_left)]
        congr 1; ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]
      rw [ulamHarrisLeafKernel_apply, add_apply, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), zero_apply, add_zero,
        uniformOn_mem_of_finite (finite_ulamHarrisLeafSet hfin), hc, ← ulamHarrisLeafCount_apply,
        ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr
          (Nat.one_le_iff_ne_zero.mp (one_le_ulamHarrisLeafCount hfin)))
          (ENNReal.natCast_ne_top _), one_mul]
    have hm_ker : ∀ d : ℕ, Measurable fun ω : List ℕ → ℕ ↦ (ulamHarrisLeafCount ω : ℝ≥0∞) *
        ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length = d} := fun d ↦
      ((measurable_of_countable _).comp measurable_ulamHarrisLeafCount).mul
        ((Kernel.measurable_coe ulamHarrisLeafKernel .of_discrete).comp
          (measurable_id.prodMk measurable_const))
    rw [lintegral_congr_ae hinner, lintegral_const_mul (ENNReal.ofReal β₀)
        (Measurable.tsum fun d ↦ (hm_ker d).const_mul (d : ℝ≥0∞)),
      lintegral_tsum fun d ↦ ((hm_ker d).const_mul (d : ℝ≥0∞)).aemeasurable]
    have hd_val : ∀ d : ℕ, (∫⁻ ω, (d : ℝ≥0∞) * ((ulamHarrisLeafCount ω : ℝ≥0∞) *
          ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length = d})
          ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)) =
        ENNReal.ofReal ((d : ℝ) * ((1 - p) * (2 * p) ^ d)) := fun d ↦ by
      have hK_d : Measurable fun ω : List ℕ → ℕ ↦
          ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length + 1 = d + 1} :=
        (Kernel.measurable_coe ulamHarrisLeafKernel .of_discrete).comp
          (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ (hm_ker d),
        show (fun ω : List ℕ → ℕ ↦ (ulamHarrisLeafCount ω : ℝ≥0∞) *
            ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length = d}) =
          fun ω ↦ (ulamHarrisLeafCount ω : ℝ≥0∞) *
            ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length + 1 = d + 1} by
          ext ω; congr 3; ext u; simp,
        lintegral_mul_nat_eq_tsum _ measurable_ulamHarrisLeafCount hK_d]
      have hterm : ∀ n : ℕ, (n : ℝ≥0∞) * (∫⁻ ω in ulamHarrisLeafCount ⁻¹' {n},
            ulamHarrisLeafKernel (ω, fun _ ↦ false) {u : List ℕ | u.length + 1 = d + 1}
              ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)) =
          ENNReal.ofReal ((n : ℝ) * (1 : ℝ) ^ (n - 1) * (markedBinaryGWLeafMeasure p β).real
            {x | x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = n}) := fun n ↦ by
        have hb := markedBinaryGWLeafMeasure_inter_gen_leafCount β hp' MeasurableSet.univ (d + 1)
          n 1 (fun _ _ _ ↦ measure_univ)
        rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
            x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = n ∧ True} =
            {x | x.2.length + 1 = d + 1 ∧ ulamHarrisLeafCount x.1.1 = n} by ext; simp,
          one_mul] at hb
        rw [show ulamHarrisLeafCount ⁻¹' {n} = {ω | ulamHarrisLeafCount ω = n} from rfl, ← hb,
          Measure.real, one_pow, mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
          (summable_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp'
            ⟨zero_le_one, le_rfl⟩ (d + 1)),
        tsum_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp' ⟨zero_le_one, le_rfl⟩
          (by omega : 1 ≤ d + 1), Nat.add_sub_cancel, conjBinaryProb_one hp.2.le,
        ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    simp_rw [hd_val]
    have hnorm : ‖2 * p‖ < 1 := by rw [Real.norm_of_nonneg (by linarith [hp.1])]; linarith [hp.2]
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (1 - p)
    rw [show (fun i : ℕ ↦ (i : ℝ) * (2 * p) ^ i * (1 - p)) =
        fun d : ℕ ↦ (d : ℝ) * ((1 - p) * (2 * p) ^ d) by ext d; ring,
      show 2 * p / (1 - 2 * p) ^ 2 * (1 - p) = (1 - p) * (2 * p) / (1 - 2 * p) ^ 2 by ring] at hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith [hp.2]) (pow_nonneg (by linarith [hp.1]) _))) hs.summable,
      hs.tsum_eq, ← ENNReal.ofReal_mul hβ₀.1]; congr 1; ring

/-- For $p \in [0, 1/2)$, `ProbabilityTheory.markedLeafDepthSum` is integrable under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$. -/
theorem integrable_markedLeafDepthSum_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    Integrable (fun ωm ↦ (markedLeafDepthSum ωm : ℝ)) (markedBinaryGWMeasure p β) := by
  refine ⟨((measurable_of_countable fun k : ℕ ↦ (k : ℝ)).comp
    measurable_markedLeafDepthSum).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ωm ↦ ‖(markedLeafDepthSum ωm : ℝ)‖ₑ) =
      fun ωm ↦ (markedLeafDepthSum ωm : ℝ≥0∞) by ext ωm; simp [Real.eNorm_natCast],
    lintegral_markedLeafDepthSum_markedBinaryGWMeasure β hp]
  exact ENNReal.ofReal_lt_top

/-- Expected total marked-leaf depth sum under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$
for $p \in [0, 1/2)$ and $\beta \in [0, 1]$:
$\mathbb{E}_{p, \beta}[\mathrm{markedLeafDepthSum}] = 2 p \beta (1 - p) / (1 - 2 p)^2$. -/
theorem integral_markedLeafDepthSum_markedBinaryGWMeasure {p β : ℝ}
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ ωm, (markedLeafDepthSum ωm : ℝ) ∂markedBinaryGWMeasure p β =
      β * (1 - p) * (2 * p) / (1 - 2 * p) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_markedLeafDepthSum_markedBinaryGWMeasure β hp).aestronglyMeasurable,
    show (fun ωm ↦ ENNReal.ofReal (markedLeafDepthSum ωm : ℝ)) =
      fun ωm ↦ (markedLeafDepthSum ωm : ℝ≥0∞) by ext ωm; rw [ENNReal.ofReal_natCast],
    lintegral_markedLeafDepthSum_markedBinaryGWMeasure β hp, clamp_eq hβ,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg hβ.1 (by linarith [hp.2]))
      (by linarith [hp.1])) (sq_nonneg _))]

private lemma toReal_tsum_nat_mul {F : ℕ → ℝ≥0∞}
    (hlt : (∑' n : ℕ, (n : ℝ≥0∞) * F n) ≠ ⊤) :
    (∑' n : ℕ, (n : ℝ≥0∞) * F n).toReal = ∑' n : ℕ, (n : ℝ) * (F n).toReal := by
  rw [ENNReal.tsum_toReal_eq fun n ↦ ne_top_of_le_ne_top hlt (le_tsum _ n)]
  exact tsum_congr fun n ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma setLIntegral_markedLeafDepthSum_markedLeafCount_eq {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (k : ℕ) :
    ∫⁻ ωm in {ωm | markedLeafCount ωm = k}, (markedLeafDepthSum ωm : ℝ≥0∞)
        ∂markedBinaryGWMeasure p β =
      ∑' d : ℕ, (d : ℝ≥0∞) * ((k : ℝ≥0∞) * markedBinaryGWMarkedLeafMeasure p β
        {x | markedLeafCount x.1 = k ∧ x.2.length = d}) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ᵐ ωm ∂(markedBinaryGWMeasure p β).restrict {ωm | markedLeafCount ωm = 0},
        (markedLeafDepthSum ωm : ℝ≥0∞) = 0 := by
      rw [ae_restrict_iff' (measurableSet_markedLeafCount_eq 0)]
      filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp] with ωm hfin hk0
      rw [markedLeafDepthSum_eq_sum hfin, show (finite_markedLeafSet hfin).toFinset = ∅ from
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
          have : 0 < markedLeafCount ωm := by
            rw [markedLeafCount_apply, Set.ncard_pos (finite_markedLeafSet hfin)]
            exact ⟨u, (finite_markedLeafSet hfin).mem_toFinset.mp hu⟩
          omega, Finset.sum_empty, Nat.cast_zero]
    rw [lintegral_congr_ae h0, lintegral_zero]; simp
  · have hae : ∀ᵐ ωm ∂(markedBinaryGWMeasure p β).restrict {ωm | markedLeafCount ωm = k},
        (markedLeafDepthSum ωm : ℝ≥0∞) =
          ∑' d : ℕ, (d : ℝ≥0∞) * ((k : ℝ≥0∞) *
            markedLeafKernel ωm {u : List ℕ | u.length = d}) := by
      rw [ae_restrict_iff' (measurableSet_markedLeafCount_eq k)]
      filter_upwards [ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp] with ωm hfin hk'
      classical
      set M := (finite_markedLeafSet hfin).toFinset
      have hmem : ωm ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
          (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := ⟨hfin,
        (Set.ncard_pos (finite_markedLeafSet hfin)).mp
          (by rw [← markedLeafCount_apply]; exact hk' ▸ hk)⟩
      have hker : ∀ d : ℕ, (k : ℝ≥0∞) * markedLeafKernel ωm {u : List ℕ | u.length = d} =
          ((M.filter fun u ↦ u.length = d).card : ℝ≥0∞) := fun d ↦ by
        have hc : (markedLeafSet ωm ∩ {u : List ℕ | u.length = d}).ncard =
            (M.filter fun u ↦ u.length = d).card := by
          rw [Set.ncard_eq_toFinset_card _ ((finite_markedLeafSet hfin).subset inter_subset_left)]
          congr 1; ext u; simp [M, (finite_markedLeafSet hfin).mem_toFinset]
        rw [markedLeafKernel_apply, Set.indicator_of_mem hmem,
          Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), add_zero,
          uniformOn_mem_of_finite (finite_markedLeafSet hfin), ← markedLeafCount_apply,
          show markedLeafCount ωm = k from hk', hc, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _), one_mul]
      simp_rw [hker, markedLeafDepthSum_eq_sum hfin, Nat.cast_sum]
      exact sum_length_eq_tsum_filter_card M
    have hm_ker : ∀ d : ℕ, Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
        (k : ℝ≥0∞) * markedLeafKernel ωm {u : List ℕ | u.length = d} := fun d ↦
      (Kernel.measurable_coe markedLeafKernel .of_discrete).const_mul (k : ℝ≥0∞)
    rw [lintegral_congr_ae hae, lintegral_tsum fun d ↦ ((hm_ker d).const_mul _).aemeasurable]
    refine tsum_congr fun d ↦ ?_
    rw [lintegral_const_mul _ (hm_ker d),
      lintegral_const_mul _ (Kernel.measurable_coe markedLeafKernel .of_discrete),
      show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
          markedLeafCount x.1 = k ∧ x.2.length = d} =
        {ωm | markedLeafCount ωm = k} ×ˢ {u : List ℕ | u.length = d} by ext ⟨_, _⟩; simp,
      markedBinaryGWMarkedLeafMeasure_def,
      Measure.compProd_apply_prod (measurableSet_markedLeafCount_eq k) .of_discrete]

/-- For every $p \in [0, 1/2)$, $\beta \in \mathbb{R}$, and $k \in \mathbb{N}$,
$\int_{\{K = k\}} \mathrm{markedLeafDepthSum}\,\mathrm{d}\mathbb{P}_{p, \beta} =
k \sum_{d = 0}^\infty d\,\mathbb{P}^{\ast}_{p, \beta}(K = k,\, |L_\ast| = d)$. -/
theorem setIntegral_markedLeafDepthSum_markedLeafCount_eq {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (k : ℕ) :
    ∫ ωm in {ωm | markedLeafCount ωm = k}, (markedLeafDepthSum ωm : ℝ)
        ∂markedBinaryGWMeasure p β =
      (k : ℝ) * ∑' d : ℕ, (d : ℝ) * (markedBinaryGWMarkedLeafMeasure p β).real
        {x | markedLeafCount x.1 = k ∧ x.2.length = d} := by
  have hlt : ∫⁻ ωm in {ωm | markedLeafCount ωm = k}, (markedLeafDepthSum ωm : ℝ≥0∞)
      ∂markedBinaryGWMeasure p β ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [lintegral_markedLeafDepthSum_markedBinaryGWMeasure β hp]; exact ENNReal.ofReal_ne_top)
    (setLIntegral_le_lintegral _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_markedLeafDepthSum_markedBinaryGWMeasure β hp).integrableOn.aestronglyMeasurable,
    show (fun ωm ↦ ENNReal.ofReal (markedLeafDepthSum ωm : ℝ)) =
      fun ωm ↦ (markedLeafDepthSum ωm : ℝ≥0∞) by funext ωm; rw [ENNReal.ofReal_natCast],
    setLIntegral_markedLeafDepthSum_markedLeafCount_eq β hp k]
  rw [setLIntegral_markedLeafDepthSum_markedLeafCount_eq β hp k] at hlt
  rw [toReal_tsum_nat_mul hlt]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real, mul_left_comm _ (k : ℝ)]
  rw [tsum_mul_left]

/-- Expected marked-leaf depth sum restricted to $\{K = 1\}$ under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$:
$\int_{\{K = 1\}} \mathrm{markedLeafDepthSum}\,\mathrm{d}\mathbb{P}_{p, \beta} =
\beta (1 - p)(1 - x_{p, \beta}) / x_{p, \beta}^2$. -/
theorem setIntegral_markedLeafDepthSum_markedLeafCount_eq_one {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ ωm in {ωm | markedLeafCount ωm = 1}, (markedLeafDepthSum ωm : ℝ)
        ∂markedBinaryGWMeasure p β =
      β * (1 - p) * (1 - markedGenParam p β) / markedGenParam p β ^ 2 := by
  rw [setIntegral_markedLeafDepthSum_markedLeafCount_eq β ⟨hp.1.le, hp.2⟩ 1, Nat.cast_one, one_mul]
  have hterm : ∀ d : ℕ, (d : ℝ) * (markedBinaryGWMarkedLeafMeasure p β).real
      {x | markedLeafCount x.1 = 1 ∧ x.2.length = d} =
      (β * (1 - p)) * ((d : ℝ) * (1 - markedGenParam p β) ^ d) := fun d ↦ by
    rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        markedLeafCount x.1 = 1 ∧ x.2.length = d} =
      {x | x.2.length = d ∧ markedLeafCount x.1 = 1} by ext; exact and_comm,
      markedBinaryGWMarkedLeafMeasure_real_markedLeafCount_eq_one_depth hp hβ d]; ring
  simp_rw [hterm, tsum_mul_left]
  have hx0 := markedGenParam_pos hp hβ
  have hx1 : markedGenParam p β ≤ 1 := by
    rw [markedGenParam_def, Real.sqrt_le_one]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp.1.le)
      (by linarith [hp.2] : 0 ≤ 1 - p)) (sub_nonneg.mpr hβ.2)]
  have hnorm : ‖1 - markedGenParam p β‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx1)]; linarith
  rw [(hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq,
    show 1 - (1 - markedGenParam p β) = markedGenParam p β by ring]; ring

/-- Expected total marked-leaf depth sum restricted to $\{K \ge 2\}$ under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$. -/
theorem setIntegral_markedLeafDepthSum_two_le_markedLeafCount {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ ωm in {ωm | 2 ≤ markedLeafCount ωm}, (markedLeafDepthSum ωm : ℝ)
        ∂markedBinaryGWMeasure p β =
      β * (1 - p) *
        (2 * p / (1 - 2 * p) ^ 2 - (1 - markedGenParam p β) / markedGenParam p β ^ 2) := by
  have hint := integrable_markedLeafDepthSum_markedBinaryGWMeasure β ⟨hp.1.le, hp.2⟩
  have h0 : ∫ ωm in {ωm | markedLeafCount ωm = 0}, (markedLeafDepthSum ωm : ℝ)
      ∂markedBinaryGWMeasure p β = 0 := by
    rw [setIntegral_markedLeafDepthSum_markedLeafCount_eq β ⟨hp.1.le, hp.2⟩ 0, Nat.cast_zero,
      zero_mul]
  have hsum := integral_add_compl (measurableSet_le_markedLeafCount 2) hint
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | 2 ≤ markedLeafCount ωm}ᶜ =
        {ωm | markedLeafCount ωm = 0} ∪ {ωm | markedLeafCount ωm = 1} by
      ext ωm; simp only [mem_compl_iff, mem_union, mem_ofPred_eq]; omega,
    setIntegral_union (Set.disjoint_left.mpr fun _ h0 h1 ↦ by
      simp only [mem_ofPred_eq] at h0 h1; omega) (measurableSet_markedLeafCount_eq 1)
      hint.integrableOn hint.integrableOn, h0, zero_add,
    setIntegral_markedLeafDepthSum_markedLeafCount_eq_one hp hβ,
    integral_markedLeafDepthSum_markedBinaryGWMeasure ⟨hp.1.le, hp.2⟩ hβ] at hsum
  linarith [show β * (1 - p) * (2 * p) / (1 - 2 * p) ^ 2 -
      β * (1 - p) * (1 - markedGenParam p β) / markedGenParam p β ^ 2 =
      β * (1 - p) * (2 * p / (1 - 2 * p) ^ 2 -
        (1 - markedGenParam p β) / markedGenParam p β ^ 2) by ring]

private lemma setLIntegral_two_le_markedLeafDepthSum_eq {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∫⁻ ωm in {ωm | 2 ≤ markedLeafCount ωm}, (markedLeafDepthSum ωm : ℝ≥0∞)
        ∂markedBinaryGWMeasure p β =
      ∑' k : ℕ, (k : ℝ≥0∞) * if 2 ≤ k then
        ∑' d : ℕ, (d : ℝ≥0∞) * markedBinaryGWMarkedLeafMeasure p β
          {x | markedLeafCount x.1 = k ∧ x.2.length = d} else 0 := by
  have hunion : {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | 2 ≤ markedLeafCount ωm} =
      ⋃ k : ℕ, if 2 ≤ k then {ωm | markedLeafCount ωm = k} else ∅ := by
    ext ωm; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨markedLeafCount ωm, by simp [h]⟩,
      fun ⟨k, hk⟩ ↦ by by_cases h2 : 2 ≤ k <;> simp_all⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      if 2 ≤ k then {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = k} else ∅) := by
    intro k₁ k₂ hne; by_cases h1 : 2 ≤ k₁ <;> by_cases h2 : 2 ≤ k₂ <;>
      simp only [Function.onFun, h1, h2, ↓reduceIte, disjoint_empty, empty_disjoint]
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb)
  have hm : ∀ k : ℕ, MeasurableSet
      (if 2 ≤ k then {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = k} else ∅) :=
    fun k ↦ by
      by_cases h : 2 ≤ k
      · simp only [h, ↓reduceIte]; exact measurableSet_markedLeafCount_eq k
      · simp [h]
  rw [hunion, lintegral_iUnion hm hdisj]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte, setLIntegral_markedLeafDepthSum_markedLeafCount_eq β hp k,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun d ↦ mul_left_comm (d : ℝ≥0∞) (k : ℝ≥0∞) _
  · simp [hk]

private lemma setLIntegral_two_le_markedLeafDepthSum_val {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (∫⁻ ωm in {ωm | 2 ≤ markedLeafCount ωm}, (markedLeafDepthSum ωm : ℝ≥0∞)
        ∂markedBinaryGWMeasure p β) ≠ ⊤ ∧
      (∫⁻ ωm in {ωm | 2 ≤ markedLeafCount ωm}, (markedLeafDepthSum ωm : ℝ≥0∞)
          ∂markedBinaryGWMeasure p β).toReal =
        β * (1 - p) *
          (2 * p / (1 - 2 * p) ^ 2 - (1 - markedGenParam p β) / markedGenParam p β ^ 2) := by
  refine ⟨ne_top_of_le_ne_top (by
    rw [lintegral_markedLeafDepthSum_markedBinaryGWMeasure β ⟨hp.1.le, hp.2⟩]
    exact ENNReal.ofReal_ne_top) (setLIntegral_le_lintegral _ _), ?_⟩
  rw [← setIntegral_markedLeafDepthSum_two_le_markedLeafCount hp hβ,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_markedLeafDepthSum_markedBinaryGWMeasure β
        ⟨hp.1.le, hp.2⟩).integrableOn.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]

/-- Exact sum over $k \ge 2$ of $k \sum_d d\,\mathbb{P}^{\ast}_{p, \beta}(K = k,\, |L_\ast| = d)$
for $p \in (0, 1/2)$ and $\beta \in [0, 1]$. -/
theorem tsum_two_le_mul_tsum_depth_markedBinaryGWMarkedLeafMeasure {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) * ∑' d : ℕ, (d : ℝ) *
        (markedBinaryGWMarkedLeafMeasure p β).real {x | markedLeafCount x.1 = k ∧ x.2.length = d}
      else 0) =
      β * (1 - p) *
        (2 * p / (1 - 2 * p) ^ 2 - (1 - markedGenParam p β) / markedGenParam p β ^ 2) := by
  obtain ⟨hlt, hlhs⟩ := setLIntegral_two_le_markedLeafDepthSum_val hp hβ
  have hts := setLIntegral_two_le_markedLeafDepthSum_eq β ⟨hp.1.le, hp.2⟩
  rw [hts] at hlt; rw [← hlhs, hts, toReal_tsum_nat_mul hlt]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · have hltk := ne_top_of_le_ne_top hlt (le_tsum _ k); simp only [hk, ↓reduceIte] at hltk ⊢
    rw [toReal_tsum_nat_mul fun htop ↦ hltk (by
      rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))])]; rfl
  · simp [hk]

/-- Exact sum over edge depths $d$ of $d \sum_{k \ge 2} k\,\mathbb{P}^{\ast}_{p, \beta}(K = k,\,
|L_\ast| = d)$ for $p \in (0, 1/2)$ and $\beta \in [0, 1]$. -/
theorem tsum_depth_mul_tsum_two_le_markedBinaryGWMarkedLeafMeasure {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∑' d : ℕ, (d : ℝ) * ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) *
        (markedBinaryGWMarkedLeafMeasure p β).real {x | markedLeafCount x.1 = k ∧ x.2.length = d}
      else 0) =
      β * (1 - p) *
        (2 * p / (1 - 2 * p) ^ 2 - (1 - markedGenParam p β) / markedGenParam p β ^ 2) := by
  obtain ⟨hlt, hlhs⟩ := setLIntegral_two_le_markedLeafDepthSum_val hp hβ
  have hswap : ∫⁻ ωm in {ωm | 2 ≤ markedLeafCount ωm}, (markedLeafDepthSum ωm : ℝ≥0∞)
      ∂markedBinaryGWMeasure p β =
      ∑' d : ℕ, (d : ℝ≥0∞) * ∑' k : ℕ, if 2 ≤ k then (k : ℝ≥0∞) *
        markedBinaryGWMarkedLeafMeasure p β {x | markedLeafCount x.1 = k ∧ x.2.length = d}
      else 0 := by
    rw [setLIntegral_two_le_markedLeafDepthSum_eq β ⟨hp.1.le, hp.2⟩]
    have hite : ∀ k : ℕ, ((k : ℝ≥0∞) * if 2 ≤ k then ∑' d : ℕ, (d : ℝ≥0∞) *
        markedBinaryGWMarkedLeafMeasure p β {x | markedLeafCount x.1 = k ∧ x.2.length = d}
        else 0) =
        ∑' d : ℕ, (d : ℝ≥0∞) * (if 2 ≤ k then (k : ℝ≥0∞) *
          markedBinaryGWMarkedLeafMeasure p β {x | markedLeafCount x.1 = k ∧ x.2.length = d}
          else 0) := fun k ↦ by
      by_cases hk : 2 ≤ k
      · simp only [hk, ↓reduceIte, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun d ↦ mul_left_comm (k : ℝ≥0∞) (d : ℝ≥0∞) _
      · simp [hk]
    simp_rw [hite]; rw [tsum_comm]; exact tsum_congr fun d ↦ by rw [ENNReal.tsum_mul_left]
  rw [hswap] at hlt; rw [← hlhs, hswap, toReal_tsum_nat_mul hlt]
  refine tsum_congr fun d ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hltd := ne_top_of_le_ne_top hlt (le_tsum _ d)
    have hts_k : (∑' k : ℕ, if 2 ≤ k then (k : ℝ≥0∞) *
        markedBinaryGWMarkedLeafMeasure p β {x | markedLeafCount x.1 = k ∧ x.2.length = d}
        else 0) ≠ ⊤ := fun htop ↦ hltd (by
      rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hd.ne')])
    rw [ENNReal.tsum_toReal_eq fun k ↦ ne_top_of_le_ne_top hts_k (le_tsum _ k)]
    congr 1; exact tsum_congr fun k ↦ by
      by_cases hk : 2 ≤ k <;> simp [hk, ENNReal.toReal_mul, Measure.real]

end MarkedLeafDepthSum

end ProbabilityTheory
