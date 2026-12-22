module

public import PaperLib.Probability.BranchingProcess.MarkedLeafGeneration

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Marked-Leaf Depths on Binary Galton–Watson Trees

This module develops marked-leaf exchangeability and conditional leaf-generation and edge-depth
distributions given one or at least one marked leaf on subcritical marked binary Galton–Watson
trees under standard Lean axioms.

## Main declarations (in `ProbabilityTheory`)

- `markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount`
- `markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_one_le_markedLeafCount`
- `markedBinaryGWMeasure_real_markedLeafCount_eq_one_and_nil_eq_two`,
  `markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_gen`,
  `markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_gen`,
  `markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_and_nil_eq_two_depth`
- `markedBinaryGWMeasure_real_one_le_markedLeafCount`,
  `markedBinaryGWMeasure_real_one_le_markedLeafCount_and_nil_eq_two`,
  `markedBinaryGWMarkedLeafMeasure_cond_one_le_gen`,
  `markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth`.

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

private lemma bernoulli_false {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    bernoulliMeasure true false ⟨β, hβ⟩ {false} = ENNReal.ofReal (1 - β) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ .of_discrete (by decide) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hβ.2)]; rfl

private lemma bernoulliInfPi_singleton_true {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (u : List ℕ) :
    bernoulliInfPi β {m | m u = true} = ENNReal.ofReal β := by
  have hc : (⟨max 0 (min 1 β), clamp_mem β⟩ : unitInterval) = ⟨β, hβ⟩ := Subtype.ext (clamp_eq hβ)
  rw [bernoulliInfPi, show {m : List ℕ → Bool | m u = true} = (fun m ↦ m u) ⁻¹' {true} from rfl,
    ← Measure.map_apply (measurable_pi_apply u) .of_discrete, Measure.infinitePi_map_eval, hc,
    bernoulli_true hβ]

private lemma bernoulliInfPi_markedLeafCount_eq_zero {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    bernoulliInfPi β {m | markedLeafCount (ω, m) = 0} =
      ENNReal.ofReal ((1 - β) ^ ulamHarrisLeafCount ω) := by
  classical
  set L := (finite_ulamHarrisLeafSet hfin).toFinset
  have hc : (⟨max 0 (min 1 β), clamp_mem β⟩ : unitInterval) = ⟨β, hβ⟩ := Subtype.ext (clamp_eq hβ)
  have hset : {m : List ℕ → Bool | markedLeafCount (ω, m) = 0} =
      Set.pi (L : Set (List ℕ)) fun _ ↦ ({false} : Set Bool) := by
    ext m
    have hM : ((L.filter fun u ↦ m u = true) : Set (List ℕ)) = markedLeafSet (ω, m) := by
      ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]
    rw [mem_ofPred_eq, markedLeafCount_apply, ← hM, Set.ncard_coe_finset, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    simp only [Set.mem_pi, Finset.mem_coe, mem_singleton_iff, Bool.not_eq_true]
  rw [hset, bernoulliInfPi, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
  simp_rw [hc, bernoulli_false hβ, Finset.prod_const, ← ENNReal.ofReal_pow (sub_nonneg.mpr hβ.2),
    ulamHarrisLeafCount_apply, Set.ncard_eq_toFinset_card _ (finite_ulamHarrisLeafSet hfin), L]

private lemma bernoulliInfPi_markedLeafCount_eq_one {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    bernoulliInfPi β {m | markedLeafCount (ω, m) = 1} =
      (ulamHarrisLeafCount ω : ℝ≥0∞) *
        ENNReal.ofReal (β * (1 - β) ^ (ulamHarrisLeafCount ω - 1)) := by
  classical
  set L := (finite_ulamHarrisLeafSet hfin).toFinset
  have hc : (⟨max 0 (min 1 β), clamp_mem β⟩ : unitInterval) = ⟨β, hβ⟩ := Subtype.ext (clamp_eq hβ)
  have hset : {m : List ℕ → Bool | markedLeafCount (ω, m) = 1} =
      ⋃ u ∈ L, Set.pi (L : Set (List ℕ)) fun v ↦ if v = u then {true} else {false} := by
    ext m
    have hM : ((L.filter fun u ↦ m u = true) : Set (List ℕ)) = markedLeafSet (ω, m) := by
      ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]
    rw [mem_ofPred_eq, markedLeafCount_apply, ← hM, Set.ncard_coe_finset, Finset.card_eq_one]
    simp only [mem_iUnion, Finset.mem_coe, Set.mem_pi, exists_prop]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1,
      fun v hv ↦ ?_⟩, fun ⟨u, huL, hm⟩ ↦ ⟨u, Finset.ext fun w ↦ ?_⟩⟩
    · by_cases hvu : v = u
      · subst hvu; simp [(Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self v)).2]
      · have hnot : v ∉ L.filter (fun w ↦ m w = true) := by rw [hu]; simp [hvu]
        simpa [hvu, hv] using hnot
    · simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hwL, hmw⟩ ↦ by by_contra hwu; have := hm w hwL; simp [hwu, hmw] at this,
        fun hwu ↦ hwu ▸ ⟨huL, by simpa using hm u huL⟩⟩
  have hdisj : Set.PairwiseDisjoint (L : Set (List ℕ)) fun u ↦
      Set.pi (L : Set (List ℕ)) fun v ↦ if v = u then {true} else {false} :=
    fun u hu v _ huv ↦ Set.disjoint_left.mpr fun m hmu hmv ↦
      Bool.false_ne_true ((by simpa [huv] using hmv u hu : m u = false).symm.trans
        (by simpa using hmu u hu : m u = true))
  have hpi : ∀ u ∈ L,
      bernoulliInfPi β (Set.pi (L : Set (List ℕ)) fun v ↦ if v = u then {true} else {false}) =
        ENNReal.ofReal (β * (1 - β) ^ (L.card - 1)) := fun u hu ↦ by
    rw [bernoulliInfPi, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
    simp_rw [hc, apply_ite (bernoulliMeasure true false ⟨β, hβ⟩), bernoulli_true hβ,
      bernoulli_false hβ]
    rw [← Finset.mul_prod_erase L _ hu, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.prod_congr rfl (fun v hv ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_erase.mp hv).1), Finset.prod_const, Finset.card_erase_of_mem hu,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hβ.2), ← ENNReal.ofReal_mul hβ.1]
  rw [hset, measure_biUnion_finset hdisj
      (fun _ _ ↦ MeasurableSet.pi L.countable_toSet fun _ _ ↦ .of_discrete),
    Finset.sum_congr rfl hpi, Finset.sum_const, nsmul_eq_mul,
    show L.card = ulamHarrisLeafCount ω by
      rw [ulamHarrisLeafCount_apply, Set.ncard_eq_toFinset_card _ (finite_ulamHarrisLeafSet hfin)]]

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

private lemma measurableSet_nil_eq (k : ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = k} :=
  show MeasurableSet (((fun ω : List ℕ → ℕ ↦ ω []) ∘ Prod.fst) ⁻¹' {k}) from
    ((measurable_pi_apply []).comp measurable_fst) (measurableSet_singleton k)

private lemma measurableSet_fst_preimage {P : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hP : MeasurableSet {ωm | P ωm}) :
    MeasurableSet {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | P x.1} :=
  hP.preimage measurable_fst

private lemma measurableSet_and_nil_eq_two {P : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hP : MeasurableSet {ωm | P ωm}) : MeasurableSet {ωm | P ωm ∧ ωm.1 [] = 2} :=
  hP.inter (measurableSet_nil_eq 2)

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

private lemma ae_leaf_markedBinaryGWLeafMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ∀ᵐ x ∂markedBinaryGWLeafMeasure p β,
      (ulamHarrisAliveSet x.1.1).Finite ∧ (x.1.1 [] = 0 ∨ x.1.1 [] = 2) ∧
        x.2 ∈ ulamHarrisLeafSet x.1.1 := by
  have h1 := (measurePreserving_fst_markedBinaryGWLeafMeasure p β).quasiMeasurePreserving.ae
    ((ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure β hp).and
      (ae_nil_mem_zero_two_markedBinaryGWMeasure β hp))
  have h2 : ∀ᵐ x ∂markedBinaryGWLeafMeasure p β,
      (ulamHarrisAliveSet x.1.1).Finite → x.2 ∈ ulamHarrisLeafSet x.1.1 := by
    rw [ae_iff]; simp_rw [not_imp]
    rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        (ulamHarrisAliveSet x.1.1).Finite ∧ x.2 ∉ ulamHarrisLeafSet x.1.1} =
        ⋃ u : List ℕ, {x | ((ulamHarrisAliveSet x.1.1).Finite ∧ u ∉ ulamHarrisLeafSet x.1.1) ∧
          x.2 = u} by ext x; simp, measure_iUnion_null_iff]; intro u
    have hP : MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm.1).Finite ∧ u ∉ ulamHarrisLeafSet ωm.1} :=
      (measurableSet_finite_ulamHarrisAliveSet.preimage measurable_fst).inter
        ((measurableSet_mem_ulamHarrisLeafSet u).compl.preimage measurable_fst)
    rw [markedBinaryGWLeafMeasure_apply_fiber p β hP u]
    refine setLIntegral_eq_zero hP fun ωm hωm ↦ ?_
    have h1' : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ u ∈ ulamHarrisLeafSet ωm'.1} := fun h ↦ hωm.2 h.2
    have h2' : ωm ∉ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        ¬ (ulamHarrisAliveSet ωm'.1).Finite ∧ u = []} := fun h ↦ h.1 hωm.1
    rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', add_zero]; rfl
  filter_upwards [h1, h2] with x hx1 hx2; exact ⟨hx1.1, hx1.2, hx2 hx1.1⟩

private lemma cond_real_eq_div {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hs : MeasurableSet s) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, inv_mul_eq_div]

private lemma markedBinaryGWLeafMeasure_real_fst {p β : ℝ}
    {P : ((List ℕ → ℕ) × (List ℕ → Bool)) → Prop} (hP : MeasurableSet {ωm | P ωm}) :
    (markedBinaryGWLeafMeasure p β).real {x | P x.1} =
      (markedBinaryGWMeasure p β).real {ωm | P ωm} := by
  rw [Measure.real, show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | P x.1} =
      Prod.fst ⁻¹' {ωm | P ωm} from rfl, ← Measure.map_apply measurable_fst hP,
    (measurePreserving_fst_markedBinaryGWLeafMeasure p β).map_eq]; rfl

private lemma cond_leaf_nil_eq_two_eq_div {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2))
    {P : (List ℕ → ℕ) × (List ℕ → Bool) → Prop} (hP : MeasurableSet {ωm | P ωm})
    {d : ℕ} (hd : 1 ≤ d) :
    ((markedBinaryGWLeafMeasure p β)[|{x | P x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = d} =
      (markedBinaryGWLeafMeasure p β).real {x | P x.1 ∧ x.2.length = d} /
        (markedBinaryGWMeasure p β).real {ωm | P ωm ∧ ωm.1 [] = 2} := by
  have hae : ({x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      P x.1 ∧ x.1.1 [] = 2 ∧ x.2.length = d} : Set _) =ᵐ[markedBinaryGWLeafMeasure p β]
      {x | P x.1 ∧ x.2.length = d} := by
    filter_upwards [ae_leaf_markedBinaryGWLeafMeasure β hp] with x ⟨_, h02, hxleaf⟩
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h02.resolve_left fun h0 ↦ ?_, h3⟩⟩
    rw [ulamHarrisLeafSet_of_nil_eq_zero h0, mem_singleton_iff] at hxleaf
    rw [hxleaf, List.length_nil] at h3; omega
  have hE := measurableSet_and_nil_eq_two hP
  rw [cond_real_eq_div _ (measurableSet_fst_preimage hE),
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | P x.1 ∧ x.1.1 [] = 2} ∩
        {x | x.2.length = d} = {x | P x.1 ∧ x.1.1 [] = 2 ∧ x.2.length = d} by
      ext ⟨_, _⟩; simp [and_assoc], measureReal_congr hae, markedBinaryGWLeafMeasure_real_fst hE]

private lemma cond_leaf_nil_eq_two_zero {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2))
    {P : (List ℕ → ℕ) × (List ℕ → Bool) → Prop} (hP : MeasurableSet {ωm | P ωm}) :
    ((markedBinaryGWLeafMeasure p β)[|{x | P x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = 0} =
      0 := by
  have hnull : markedBinaryGWLeafMeasure p β
      {x | P x.1 ∧ x.1.1 [] = 2 ∧ x.2.length = 0} = 0 := by
    refine measure_mono_null (t := {x | ¬ ((ulamHarrisAliveSet x.1.1).Finite ∧
        (x.1.1 [] = 0 ∨ x.1.1 [] = 2) ∧ x.2 ∈ ulamHarrisLeafSet x.1.1)}) (fun x hx hok ↦ ?_)
      (ae_iff.mp (ae_leaf_markedBinaryGWLeafMeasure β hp))
    have hmem := hok.2.2; rw [List.length_eq_zero_iff.mp hx.2.2, mem_ulamHarrisLeafSet_iff] at hmem
    exact absurd (hx.2.1.symm.trans hmem.2) (by decide)
  rw [cond_real_eq_div _ (measurableSet_fst_preimage (measurableSet_and_nil_eq_two hP)),
    Measure.real, show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        P x.1 ∧ x.1.1 [] = 2} ∩ {x | x.2.length = 0} =
      {x | P x.1 ∧ x.1.1 [] = 2 ∧ x.2.length = 0} by ext ⟨_, _⟩; simp [and_assoc],
    hnull, ENNReal.toReal_zero, zero_div]

/-! ### 1. Marked-leaf exchangeability -/

section Exchangeability

private lemma uniformOn_mem_of_finite {s : Set (List ℕ)} (hs : s.Finite) (t : Set (List ℕ)) :
    uniformOn s t = (s.ncard : ℝ≥0∞)⁻¹ * ((s ∩ t).ncard : ℝ≥0∞) := by
  rw [uniformOn, cond_apply .of_discrete, Measure.count_apply_finite _ hs,
    ← Set.ncard_eq_toFinset_card s hs, Measure.count_apply_finite _ (hs.subset inter_subset_left),
    ← Set.ncard_eq_toFinset_card (s ∩ t) (hs.subset inter_subset_left)]

private lemma bernoulliInfPi_markedLeafCount_swap {ω : List ℕ → ℕ} (β : ℝ) (k : ℕ)
    {u v : List ℕ} (hu : u ∈ ulamHarrisLeafSet ω) (hv : v ∈ ulamHarrisLeafSet ω) :
    bernoulliInfPi β {m | markedLeafCount (ω, m) = k ∧ m u = true} =
      bernoulliInfPi β {m | markedLeafCount (ω, m) = k ∧ m v = true} := by
  have := isProbabilityMeasure_bernoulliInfPi β
  let σ := Equiv.swap u v
  let f : (List ℕ → Bool) → (List ℕ → Bool) := fun m w ↦ m (σ w)
  have hmp : MeasurePreserving f (bernoulliInfPi β) (bernoulliInfPi β) :=
    ⟨measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (σ w),
      Measure.map_infinitePi_infinitePi_of_inj σ.injective⟩
  have hcard : ∀ m : List ℕ → Bool, markedLeafCount (ω, f m) = markedLeafCount (ω, m) := fun m ↦ by
    have hset : markedLeafSet (ω, f m) = σ ⁻¹' markedLeafSet (ω, m) := by
      ext w; by_cases hwu : w = u <;> by_cases hwv : w = v <;>
        simp [mem_markedLeafSet_iff, f, σ, hwu, hwv, hu, hv, Equiv.swap_apply_of_ne_of_ne]
    rw [markedLeafCount_apply, markedLeafCount_apply, hset, ← Equiv.image_symm_eq_preimage,
      Set.ncard_image_of_injective _ σ.symm.injective]
  have hm_set : MeasurableSet {m : List ℕ → Bool | markedLeafCount (ω, m) = k ∧ m u = true} :=
    ((measurable_markedLeafCount.comp (measurable_prodMk_left (x := ω)))
      (measurableSet_singleton k)).inter
      (show MeasurableSet ((fun m : List ℕ → Bool ↦ m u) ⁻¹' {true}) from
        measurable_pi_apply u .of_discrete)
  rw [show {m : List ℕ → Bool | markedLeafCount (ω, m) = k ∧ m v = true} =
      f ⁻¹' {m | markedLeafCount (ω, m) = k ∧ m u = true} by ext m; simp [hcard m, f, σ],
    hmp.measure_preimage hm_set.nullMeasurableSet]

private lemma setLIntegral_markedLeafKernel_eq_ulamHarrisLeafKernel {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) (β : ℝ) {k : ℕ} (hk : 1 ≤ k) (S : Set (List ℕ)) :
    ∫⁻ m in {m | markedLeafCount (ω, m) = k}, markedLeafKernel (ω, m) S ∂bernoulliInfPi β =
      ∫⁻ m in {m | markedLeafCount (ω, m) = k},
        ulamHarrisLeafKernel (ω, m) S ∂bernoulliInfPi β := by
  classical
  have := isProbabilityMeasure_bernoulliInfPi β
  set L := (finite_ulamHarrisLeafSet hfin).toFinset
  set E : Set (List ℕ → Bool) := {m | markedLeafCount (ω, m) = k}
  have hEm : MeasurableSet E :=
    (measurable_markedLeafCount.comp (measurable_prodMk_left (x := ω)))
      (measurableSet_singleton k)
  have hm_true : ∀ u : List ℕ, MeasurableSet {m : List ℕ → Bool | m u = true} := fun u ↦
    show MeasurableSet ((fun m : List ℕ → Bool ↦ m u) ⁻¹' {true}) from
      measurable_pi_apply u .of_discrete
  have hker : ∀ T : Set (List ℕ), ∀ m ∈ E, markedLeafKernel (ω, m) T =
      ∑ u ∈ L.filter (· ∈ T), {m' : List ℕ → Bool | m' u = true}.indicator
        (fun _ ↦ (k : ℝ≥0∞)⁻¹) m := fun T m hmE ↦ by
    have hne : (markedLeafSet (ω, m)).Nonempty := (Set.ncard_pos (finite_markedLeafSet hfin)).mp
      (by rw [← markedLeafCount_apply]; exact hmE ▸ hk)
    have hmem : (ω, m) ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite ∧ (markedLeafSet ωm').Nonempty} := ⟨hfin, hne⟩
    have hcard : (markedLeafSet (ω, m) ∩ T).ncard =
        ((L.filter (· ∈ T)).filter (fun u ↦ m u = true)).card := by
      rw [Set.ncard_eq_toFinset_card _ ((finite_markedLeafSet hfin).subset inter_subset_left)]
      congr 1; ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]; tauto
    rw [markedLeafKernel_apply, add_apply, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), zero_apply, add_zero,
      uniformOn_mem_of_finite (finite_markedLeafSet hfin), ← markedLeafCount_apply,
      show markedLeafCount (ω, m) = k from hmE, hcard, Finset.card_filter, Nat.cast_sum,
      mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hmu : m u = true <;> simp [hmu]
  have hsum : ∀ T : Set (List ℕ),
      ∫⁻ m in E, markedLeafKernel (ω, m) T ∂bernoulliInfPi β =
        ((ulamHarrisLeafSet ω ∩ T).ncard : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹ *
          bernoulliInfPi β {m | markedLeafCount (ω, m) = k ∧
            m (nonempty_ulamHarrisLeafSet hfin).some = true}) := fun T ↦ by
    rw [setLIntegral_congr_fun hEm (hker T), lintegral_finsetSum (L.filter (· ∈ T))
      fun u _ ↦ measurable_const.indicator (hm_true u)]
    have heach : ∀ u ∈ L.filter (· ∈ T),
        ∫⁻ m in E, {m' : List ℕ → Bool | m' u = true}.indicator (fun _ ↦ (k : ℝ≥0∞)⁻¹) m
          ∂bernoulliInfPi β =
          (k : ℝ≥0∞)⁻¹ * bernoulliInfPi β {m | markedLeafCount (ω, m) = k ∧
            m (nonempty_ulamHarrisLeafSet hfin).some = true} := fun u hu ↦ by
      rw [lintegral_indicator (hm_true u), setLIntegral_const, Measure.restrict_apply (hm_true u),
        inter_comm,
        show E ∩ {m | m u = true} = {m | markedLeafCount (ω, m) = k ∧ m u = true} from rfl,
        bernoulliInfPi_markedLeafCount_swap β k
          ((finite_ulamHarrisLeafSet hfin).mem_toFinset.mp (Finset.mem_filter.mp hu).1)
          (nonempty_ulamHarrisLeafSet hfin).some_mem]
    have hcardT : (ulamHarrisLeafSet ω ∩ T).ncard = (L.filter (· ∈ T)).card := by
      rw [Set.ncard_eq_toFinset_card _ ((finite_ulamHarrisLeafSet hfin).subset inter_subset_left)]
      congr 1; ext u; simp [L, (finite_ulamHarrisLeafSet hfin).mem_toFinset]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, hcardT]
  have huniv := hsum univ
  rw [show ∫⁻ m in E, markedLeafKernel (ω, m) univ ∂bernoulliInfPi β = bernoulliInfPi β E by
      simp only [measure_univ, setLIntegral_one], inter_univ, ← ulamHarrisLeafCount_apply] at huniv
  have hc_eq : (k : ℝ≥0∞)⁻¹ * bernoulliInfPi β
      {m | markedLeafCount (ω, m) = k ∧ m (nonempty_ulamHarrisLeafSet hfin).some = true} =
      (ulamHarrisLeafCount ω : ℝ≥0∞)⁻¹ * bernoulliInfPi β E := by
    rw [huniv, ← mul_assoc, ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (one_le_ulamHarrisLeafCount hfin)))
      (ENNReal.natCast_ne_top _), one_mul]
  rw [hsum S, hc_eq]
  have hRHS_val : ∀ m : List ℕ → Bool, ulamHarrisLeafKernel (ω, m) S =
      (ulamHarrisLeafCount ω : ℝ≥0∞)⁻¹ * ((ulamHarrisLeafSet ω ∩ S).ncard : ℝ≥0∞) := fun m ↦ by
    have hmem : (ω, m) ∈ {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) |
        (ulamHarrisAliveSet ωm'.1).Finite} := hfin
    rw [ulamHarrisLeafKernel_apply, add_apply, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), zero_apply, add_zero,
      uniformOn_mem_of_finite (finite_ulamHarrisLeafSet hfin), ← ulamHarrisLeafCount_apply]
  rw [setLIntegral_congr_fun hEm fun m _ ↦ hRHS_val m, setLIntegral_const]; ring

/-- On any measurable tree event $P(\omega)$ and fixed positive marked-leaf count $K = k \ge 1$,
choosing a uniform marked leaf under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` yields
the same distribution as choosing a uniform leaf under
`ProbabilityTheory.markedBinaryGWLeafMeasure`. -/
theorem markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount
    {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {P : (List ℕ → ℕ) → Prop}
    (hP : MeasurableSet {ω | P ω}) {k : ℕ} (hk : 1 ≤ k) (S : Set (List ℕ)) :
    markedBinaryGWMarkedLeafMeasure p β
        {x | P x.1.1 ∧ markedLeafCount x.1 = k ∧ x.2 ∈ S} =
      markedBinaryGWLeafMeasure p β
        {x | P x.1.1 ∧ markedLeafCount x.1 = k ∧ x.2 ∈ S} := by
  have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  have := isProbabilityMeasure_bernoulliInfPi β
  have hEm : MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) |
      P ωm.1 ∧ markedLeafCount ωm = k} :=
    (hP.preimage measurable_fst).inter (measurableSet_markedLeafCount_eq k)
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      P x.1.1 ∧ markedLeafCount x.1 = k ∧ x.2 ∈ S} =
      {ωm | P ωm.1 ∧ markedLeafCount ωm = k} ×ˢ S by ext ⟨_, _⟩; simp [and_assoc],
    markedBinaryGWMarkedLeafMeasure_def, markedBinaryGWLeafMeasure_def,
    Measure.compProd_apply_prod hEm .of_discrete, Measure.compProd_apply_prod hEm .of_discrete]
  have hto : ∀ κ : Kernel ((List ℕ → ℕ) × (List ℕ → Bool)) (List ℕ),
      ∫⁻ ωm in {ωm | P ωm.1 ∧ markedLeafCount ωm = k}, κ ωm S ∂markedBinaryGWMeasure p β =
        ∫⁻ ω in {ω | P ω}, ∫⁻ m in {m | markedLeafCount (ω, m) = k}, κ (ω, m) S ∂bernoulliInfPi β
          ∂gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p) := fun κ ↦ by
    have hκ : Measurable fun ωm ↦ κ ωm S := Kernel.measurable_coe κ .of_discrete
    have hind : (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
        {ωm' | P ωm'.1 ∧ markedLeafCount ωm' = k}.indicator (fun ωm' ↦ κ ωm' S) ωm) =
        fun ωm ↦ {ω | P ω}.indicator (fun ω ↦ {m | markedLeafCount (ω, m) = k}.indicator
          (fun m ↦ κ (ω, m) S) ωm.2) ωm.1 := funext fun ⟨ω, m⟩ ↦ by
      by_cases h1 : P ω <;> by_cases h2 : markedLeafCount (ω, m) = k <;> simp [h1, h2]
    rw [← lintegral_indicator hEm, hind, markedBinaryGWMeasure_eq_prod β hp,
      lintegral_prod _ (by rw [← hind]; exact (hκ.indicator hEm).aemeasurable),
      ← lintegral_indicator hP]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : P ω
    · simp only [Set.indicator_of_mem hω]
      exact lintegral_indicator ((measurable_markedLeafCount.comp
        (measurable_prodMk_left (x := ω))) (measurableSet_singleton k)) _
    · simp [hω]
  rw [hto markedLeafKernel, hto ulamHarrisLeafKernel]
  refine setLIntegral_congr_fun_ae hP ?_
  filter_upwards [ae_finite_ulamHarrisAliveSet_gwTree hp] with ω hfin _
  exact setLIntegral_markedLeafKernel_eq_ulamHarrisLeafKernel hfin β hk S

/-- On any measurable tree event $P(\omega)$ and $\{1 \le K\}$, choosing a uniform marked leaf
under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` yields the same distribution as
choosing a uniform leaf under `ProbabilityTheory.markedBinaryGWLeafMeasure`. -/
theorem markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_one_le_markedLeafCount
    {p : ℝ} (β : ℝ) (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {P : (List ℕ → ℕ) → Prop}
    (hP : MeasurableSet {ω | P ω}) (S : Set (List ℕ)) :
    markedBinaryGWMarkedLeafMeasure p β
        {x | P x.1.1 ∧ 1 ≤ markedLeafCount x.1 ∧ x.2 ∈ S} =
      markedBinaryGWLeafMeasure p β
        {x | P x.1.1 ∧ 1 ≤ markedLeafCount x.1 ∧ x.2 ∈ S} := by
  have hunion : {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      P x.1.1 ∧ 1 ≤ markedLeafCount x.1 ∧ x.2 ∈ S} =
      ⋃ k : ℕ, {x | P x.1.1 ∧ markedLeafCount x.1 = k + 1 ∧ x.2 ∈ S} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨markedLeafCount x.1 - 1, h1, by omega, h3⟩,
      fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩
  have hdisj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint
      {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        P x.1.1 ∧ markedLeafCount x.1 = k₁ + 1 ∧ x.2 ∈ S}
      {x | P x.1.1 ∧ markedLeafCount x.1 = k₂ + 1 ∧ x.2 ∈ S} := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (by have := h1.2.1.symm.trans h2.2.1; omega)
  have hm : ∀ k : ℕ, MeasurableSet {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      P x.1.1 ∧ markedLeafCount x.1 = k + 1 ∧ x.2 ∈ S} := fun k ↦
    ((hP.preimage measurable_fst).preimage measurable_fst).inter
      (((measurableSet_markedLeafCount_eq (k + 1)).preimage measurable_fst).inter
        (MeasurableSet.of_discrete.preimage measurable_snd))
  rw [hunion, measure_iUnion hdisj hm, measure_iUnion hdisj hm]
  exact tsum_congr fun k ↦
    markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount β hp hP
      (Nat.succ_pos k) S

private lemma cond_markedLeafMeasure_real_eq_leafMeasure {p : ℝ} (β : ℝ)
    {E : (List ℕ → ℕ) × (List ℕ → Bool) → Prop} (hE : MeasurableSet {ωm | E ωm})
    (heq : ∀ S : Set (List ℕ), markedBinaryGWMarkedLeafMeasure p β {x | E x.1 ∧ x.2 ∈ S} =
      markedBinaryGWLeafMeasure p β {x | E x.1 ∧ x.2 ∈ S}) (S : Set (List ℕ)) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | E x.1}]).real {x | x.2 ∈ S} =
      ((markedBinaryGWLeafMeasure p β)[|{x | E x.1}]).real {x | x.2 ∈ S} := by
  rw [cond_real_eq_div _ (measurableSet_fst_preimage hE),
    cond_real_eq_div _ (measurableSet_fst_preimage hE), Measure.real, Measure.real, Measure.real,
    Measure.real, show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | E x.1} ∩
      {x | x.2 ∈ S} = {x | E x.1 ∧ x.2 ∈ S} from rfl, heq S,
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | E x.1} =
      {x | E x.1 ∧ x.2 ∈ (univ : Set (List ℕ))} by ext ⟨_, _⟩; simp, heq univ]

end Exchangeability

/-! ### 2. Conditioning on a unique marked leaf (`K = 1`) -/

section ConditioningOnOneMarkedLeaf

private lemma markedGenParam_pos {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : β ∈ Icc (0 : ℝ) 1) : 0 < markedGenParam p β := by
  rw [markedGenParam_def, Real.sqrt_pos,
    show 1 - 4 * p * (1 - p) * (1 - β) = β + (1 - β) * (1 - 2 * p) ^ 2 by ring]
  rcases eq_or_lt_of_le hβ.1 with rfl | _
  · linarith [sq_pos_of_pos (show 0 < 1 - 2 * p by linarith [hp.2])]
  · linarith [mul_nonneg (sub_nonneg.mpr hβ.2) (sq_nonneg (1 - 2 * p))]

private lemma markedLeafCount_of_nil_eq_zero {ωm : (List ℕ → ℕ) × (List ℕ → Bool)}
    (h0 : ωm.1 [] = 0) : markedLeafCount ωm = if ωm.2 [] = true then 1 else 0 := by
  rw [markedLeafCount_apply, markedLeafSet_of_nil_eq_zero h0]; split_ifs <;> simp

private lemma markedLeafCount_nil_eq_zero_iff {P : ℕ → Prop} (hP0 : ¬ P 0) (hP1 : P 1) :
    {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | P (markedLeafCount ωm) ∧ ωm.1 [] = 0} =
      {ωm | ωm.1 [] = 0 ∧ ωm.2 [] = true} := by
  ext ωm; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hK, h0⟩ ↦ ⟨h0, by
      by_contra hm; simp [markedLeafCount_of_nil_eq_zero h0, hm, hP0] at hK⟩,
    fun ⟨h0, hm⟩ ↦ ⟨by simp [markedLeafCount_of_nil_eq_zero h0, hm, hP1], h0⟩⟩

private lemma markedBinaryGWMeasure_real_nil_eq_zero_and_root_marked {p β : ℝ}
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (markedBinaryGWMeasure p β).real {ωm | ωm.1 [] = 0 ∧ ωm.2 [] = true} = (1 - p) * β := by
  have := isProbabilityMeasure_binary02 ⟨hp.1, by linarith [hp.2]⟩
  have := isProbabilityMeasure_bernoulliInfPi β
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 0 ∧ ωm.2 [] = true} =
      {ω : List ℕ → ℕ | ω [] = 0} ×ˢ {m : List ℕ → Bool | m [] = true} by ext ⟨_, _⟩; simp,
    Measure.real, markedBinaryGWMeasure_eq_prod β hp, Measure.prod_prod,
    show {ω : List ℕ → ℕ | ω [] = 0} = (fun ω ↦ ω []) ⁻¹' {0} from rfl,
    ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 0),
    gwTreeMeasure_map_eval, binaryOffspringMeasure_apply, bernoulliInfPi_singleton_true hβ [],
    ENNReal.toReal_mul]
  simp [ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ 1 - p), ENNReal.toReal_ofReal hβ.1]

private lemma markedBinaryGWMeasure_real_inter_nil_eq_two {p : ℝ} (β : ℝ)
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) {s : Set ((List ℕ → ℕ) × (List ℕ → Bool))}
    (hs : MeasurableSet s) :
    (markedBinaryGWMeasure p β).real (s ∩ {ωm | ωm.1 [] = 2}) =
      (markedBinaryGWMeasure p β).real s -
        (markedBinaryGWMeasure p β).real (s ∩ {ωm | ωm.1 [] = 0}) := by
  have hae : s =ᵐ[markedBinaryGWMeasure p β]
      (s ∩ {ωm | ωm.1 [] = 0}) ∪ (s ∩ {ωm | ωm.1 [] = 2}) := by
    filter_upwards [ae_nil_mem_zero_two_markedBinaryGWMeasure β hp] with ωm h02
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h02.elim (fun h0 ↦ Or.inl ⟨h, h0⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (s ∩ {ωm | ωm.1 [] = 0}) (s ∩ {ωm | ωm.1 [] = 2}) :=
    Set.disjoint_left.mpr fun _ h0 h2 ↦ by simp_all
  rw [measureReal_congr hae, measureReal_union hdisj (hs.inter (measurableSet_nil_eq 2))]; ring

/-- Joint probability of $K = 1$ and $\omega([]) = 2$ under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$:
$\mathbb{P}_{p, \beta}(K = 1,\, \omega([]) = 2) = \beta (1 - p)(1 - x_{p, \beta}) / x_{p, \beta}$.
-/
theorem markedBinaryGWMeasure_real_markedLeafCount_eq_one_and_nil_eq_two {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (markedBinaryGWMeasure p β).real {ωm | markedLeafCount ωm = 1 ∧ ωm.1 [] = 2} =
      β * (1 - p) * (1 - markedGenParam p β) / markedGenParam p β := by
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = 1 ∧ ωm.1 [] = 2} =
      {ωm | markedLeafCount ωm = 1} ∩ {ωm | ωm.1 [] = 2} from rfl,
    markedBinaryGWMeasure_real_inter_nil_eq_two β ⟨hp.1.le, hp.2⟩
      (measurableSet_markedLeafCount_eq 1),
    show {ωm | markedLeafCount ωm = 1} ∩ {ωm | ωm.1 [] = 0} =
      {ωm | markedLeafCount ωm = 1 ∧ ωm.1 [] = 0} from rfl,
    markedLeafCount_nil_eq_zero_iff (P := (· = 1)) (by decide) rfl,
    markedBinaryGWMeasure_real_markedLeafCount_eq_one hp hβ,
    markedBinaryGWMeasure_real_nil_eq_zero_and_root_marked ⟨hp.1.le, hp.2⟩ hβ]
  field_simp [(markedGenParam_pos hp hβ).ne']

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

private lemma markedBinaryGWLeafMeasure_inter_markedCount_gen_eq {p : ℝ} (β : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) {E : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hE : MeasurableSet {ωm | E ωm}) (g n : ℕ) (c : ℝ≥0∞)
    (hc : ∀ ω, (ulamHarrisAliveSet ω).Finite → ulamHarrisLeafCount ω = n →
      bernoulliInfPi β {m | E (ω, m)} = c) :
    markedBinaryGWLeafMeasure p β
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ E x.1} =
      c * markedBinaryGWLeafMeasure p β
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} := by
  have := isProbabilityMeasure_bernoulliInfPi β
  have hbase := markedBinaryGWLeafMeasure_inter_gen_leafCount β hp MeasurableSet.univ g n 1
    (fun _ _ _ ↦ measure_univ)
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ True} =
      {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} by ext; simp, one_mul] at hbase
  rw [markedBinaryGWLeafMeasure_inter_gen_leafCount β hp hE g n c hc, hbase]

private lemma markedBinaryGWLeafMeasure_real_gen_tsum {p : ℝ} (β : ℝ)
    {E : (List ℕ → ℕ) × (List ℕ → Bool) → Prop} (hE : MeasurableSet {ωm | E ωm}) (g : ℕ) :
    (markedBinaryGWLeafMeasure p β).real {x | x.2.length + 1 = g ∧ E x.1} =
      ∑' n : ℕ, (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ E x.1} := by
  have hdisj : Pairwise fun n₁ n₂ : ℕ ↦ Disjoint
      {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n₁ ∧ E x.1}
      {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n₂ ∧ E x.1} := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.1.symm.trans h2.2.1)
  have hm : ∀ n : ℕ, MeasurableSet {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ E x.1} := fun n ↦
    ((MeasurableSet.of_discrete (s := {u : List ℕ | u.length + 1 = g})).preimage
      measurable_snd).inter ((((measurable_ulamHarrisLeafCount.comp measurable_fst)
        (measurableSet_singleton n)).inter hE).preimage measurable_fst)
  rw [Measure.real, show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      x.2.length + 1 = g ∧ E x.1} =
      ⋃ n : ℕ, {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ E x.1} by
      ext x; simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, h1, rfl, h2⟩, fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩,
    measure_iUnion hdisj hm, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl

/-- Joint probability of leaf generation $g \ge 1$ and $K = 1$ under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$:
$\widetilde{\mathbb{P}}_{p, \beta}(|L| + 1 = g,\, K = 1) =
\beta (1 - p)(1 - x_{p, \beta})^{g - 1}$. -/
theorem markedBinaryGWLeafMeasure_real_markedLeafCount_eq_one_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    (markedBinaryGWLeafMeasure p β).real {x | x.2.length + 1 = g ∧ markedLeafCount x.1 = 1} =
      β * (1 - p) * (1 - markedGenParam p β) ^ (g - 1) := by
  rw [markedBinaryGWLeafMeasure_real_gen_tsum β (measurableSet_markedLeafCount_eq 1) g]
  have hterm : ∀ n : ℕ, (markedBinaryGWLeafMeasure p β).real
      {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ markedLeafCount x.1 = 1} =
      β * ((n : ℝ) * (1 - β) ^ (n - 1) *
        (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n}) := fun n ↦ by
    rw [Measure.real, markedBinaryGWLeafMeasure_inter_markedCount_gen_eq β hp
        (measurableSet_markedLeafCount_eq 1) g n
        ((n : ℝ≥0∞) * ENNReal.ofReal (β * (1 - β) ^ (n - 1)))
        (fun ω hfin hn ↦ by rw [bernoulliInfPi_markedLeafCount_eq_one hfin hβ, hn]),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_nonneg hβ.1 (pow_nonneg (sub_nonneg.mpr hβ.2) _)),
      ← Measure.real]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_mul_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp
      ⟨sub_nonneg.mpr hβ.2, by linarith [hβ.1]⟩ hg,
    markedGenParam_eq_one_sub_two_mul_conjBinaryProb]; ring

/-- Joint probability of edge depth $d$ and $K = 1$ under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$:
$\widetilde{\mathbb{P}}_{p, \beta}(|L| = d,\, K = 1) = \beta (1 - p)(1 - x_{p, \beta})^d$. -/
theorem markedBinaryGWLeafMeasure_real_markedLeafCount_eq_one_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) (d : ℕ) :
    (markedBinaryGWLeafMeasure p β).real {x | x.2.length = d ∧ markedLeafCount x.1 = 1} =
      β * (1 - p) * (1 - markedGenParam p β) ^ d := by
  simpa [Nat.succ_inj] using
    markedBinaryGWLeafMeasure_real_markedLeafCount_eq_one_gen hp hβ (g := d + 1) (Nat.succ_pos d)

/-- Joint probability of leaf generation $g \ge 1$ and $K = 1$ under
`ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$:
$\mathbb{P}^{\ast}_{p, \beta}(|L_\ast| + 1 = g,\, K = 1) =
\beta (1 - p)(1 - x_{p, \beta})^{g - 1}$. -/
theorem markedBinaryGWMarkedLeafMeasure_real_markedLeafCount_eq_one_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    (markedBinaryGWMarkedLeafMeasure p β).real
        {x | x.2.length + 1 = g ∧ markedLeafCount x.1 = 1} =
      β * (1 - p) * (1 - markedGenParam p β) ^ (g - 1) := by
  rw [Measure.real, show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        x.2.length + 1 = g ∧ markedLeafCount x.1 = 1} =
      {x | True ∧ markedLeafCount x.1 = 1 ∧ x.2 ∈ {u : List ℕ | u.length + 1 = g}} by
      ext ⟨_, _⟩; simp [and_comm],
    markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount β
      ⟨hp.1.le, hp.2⟩ MeasurableSet.univ (by decide : 1 ≤ 1)]
  simpa [Measure.real, and_comm] using
    markedBinaryGWLeafMeasure_real_markedLeafCount_eq_one_gen hp hβ hg

/-- Joint probability of edge depth $d$ and $K = 1$ under
`ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$:
$\mathbb{P}^{\ast}_{p, \beta}(|L_\ast| = d,\, K = 1) = \beta (1 - p)(1 - x_{p, \beta})^d$. -/
theorem markedBinaryGWMarkedLeafMeasure_real_markedLeafCount_eq_one_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) (d : ℕ) :
    (markedBinaryGWMarkedLeafMeasure p β).real {x | x.2.length = d ∧ markedLeafCount x.1 = 1} =
      β * (1 - p) * (1 - markedGenParam p β) ^ d := by
  simpa [Nat.succ_inj] using
    markedBinaryGWMarkedLeafMeasure_real_markedLeafCount_eq_one_gen hp hβ (g := d + 1)
      (Nat.succ_pos d)

/-- Conditional law of leaf generation $|L| + 1 = g$ ($g \ge 1$) given $K = 1$ under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$:
$\widetilde{\mathbb{P}}_{p, \beta}(|L| + 1 = g \mid K = 1) =
x_{p, \beta}(1 - x_{p, \beta})^{g - 1}$. -/
theorem markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWLeafMeasure p β)[|{x | markedLeafCount x.1 = 1}]).real
        {x | x.2.length + 1 = g} =
      markedGenParam p β * (1 - markedGenParam p β) ^ (g - 1) := by
  rw [cond_real_eq_div _ (measurableSet_fst_preimage (measurableSet_markedLeafCount_eq 1)),
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | markedLeafCount x.1 = 1} ∩
        {x | x.2.length + 1 = g} = {x | x.2.length + 1 = g ∧ markedLeafCount x.1 = 1} by
      ext; exact and_comm,
    markedBinaryGWLeafMeasure_real_markedLeafCount_eq_one_gen hp ⟨hβ.1.le, hβ.2⟩ hg,
    markedBinaryGWLeafMeasure_real_fst (measurableSet_markedLeafCount_eq 1),
    markedBinaryGWMeasure_real_markedLeafCount_eq_one hp ⟨hβ.1.le, hβ.2⟩]
  have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
  field_simp [hβ.1.ne', hp1]

/-- Conditional law of leaf edge depth $|L| = d$ given $K = 1$ under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$:
$\widetilde{\mathbb{P}}_{p, \beta}(|L| = d \mid K = 1) = x_{p, \beta}(1 - x_{p, \beta})^d$. -/
theorem markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) (d : ℕ) :
    ((markedBinaryGWLeafMeasure p β)[|{x | markedLeafCount x.1 = 1}]).real {x | x.2.length = d} =
      markedGenParam p β * (1 - markedGenParam p β) ^ d := by
  simpa [Nat.succ_inj] using
    markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_gen hp hβ (g := d + 1) (Nat.succ_pos d)

/-- Conditional law of marked-leaf generation $|L_\ast| + 1 = g$ ($g \ge 1$) given $K = 1$ under
`ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | markedLeafCount x.1 = 1}]).real
        {x | x.2.length + 1 = g} =
      markedGenParam p β * (1 - markedGenParam p β) ^ (g - 1) := by
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | x.2.length + 1 = g} =
      {x | x.2 ∈ {u : List ℕ | u.length + 1 = g}} from rfl,
    cond_markedLeafMeasure_real_eq_leafMeasure β (measurableSet_markedLeafCount_eq 1) fun S ↦ by
      simpa using markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount
        β ⟨hp.1.le, hp.2⟩ MeasurableSet.univ (by decide : 1 ≤ 1) S]
  exact markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_gen hp hβ hg

/-- Conditional law of marked-leaf edge depth $|L_\ast| = d$ given $K = 1$ under
`ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) (d : ℕ) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | markedLeafCount x.1 = 1}]).real
        {x | x.2.length = d} =
      markedGenParam p β * (1 - markedGenParam p β) ^ d := by
  simpa [Nat.succ_inj] using
    markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_gen hp hβ (g := d + 1)
      (Nat.succ_pos d)

private lemma cond_eq_leaf_nil_eq_two {p : ℝ} (β : ℝ)
    {C : (List ℕ → ℕ) × (List ℕ → Bool) → Prop} (hC : MeasurableSet {ωm | C ωm})
    (heq : ∀ S : Set (List ℕ),
      markedBinaryGWMarkedLeafMeasure p β {x | x.1.1 [] = 2 ∧ C x.1 ∧ x.2 ∈ S} =
        markedBinaryGWLeafMeasure p β {x | x.1.1 [] = 2 ∧ C x.1 ∧ x.2 ∈ S}) (d : ℕ) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | C x.1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = d} =
      ((markedBinaryGWLeafMeasure p β)[|{x | C x.1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = d} := by
  refine cond_markedLeafMeasure_real_eq_leafMeasure β (measurableSet_and_nil_eq_two hC)
    (fun S ↦ ?_) {u | u.length = d}
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | (C x.1 ∧ x.1.1 [] = 2) ∧ x.2 ∈ S} =
      {x | x.1.1 [] = 2 ∧ C x.1 ∧ x.2 ∈ S} by ext ⟨⟨_, _⟩, _⟩; simp only [mem_ofPred_eq]; tauto]
  exact heq S

/-- Conditional law of marked-leaf edge depth $|L_\ast| = d$ ($d \ge 1$) given $K = 1$ and root
division $\omega([]) = 2$ under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_and_nil_eq_two_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioo (0 : ℝ) 1) {d : ℕ} (hd : 1 ≤ d) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | markedLeafCount x.1 = 1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = d} =
      markedGenParam p β * (1 - markedGenParam p β) ^ (d - 1) := by
  rw [cond_eq_leaf_nil_eq_two β (measurableSet_markedLeafCount_eq 1) (fun S ↦
        markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount
          β ⟨hp.1.le, hp.2⟩ (measurable_pi_apply [] (measurableSet_singleton 2)) (by decide) S) d,
    cond_leaf_nil_eq_two_eq_div β ⟨hp.1.le, hp.2⟩ (measurableSet_markedLeafCount_eq 1) hd,
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        markedLeafCount x.1 = 1 ∧ x.2.length = d} =
      {x | x.2.length = d ∧ markedLeafCount x.1 = 1} by ext; exact and_comm,
    markedBinaryGWLeafMeasure_real_markedLeafCount_eq_one_depth hp ⟨hβ.1.le, hβ.2.le⟩ d,
    markedBinaryGWMeasure_real_markedLeafCount_eq_one_and_nil_eq_two hp ⟨hβ.1.le, hβ.2.le⟩]
  have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
  have h1x : 1 - markedGenParam p β ≠ 0 := sub_ne_zero.mpr (markedGenParam_mem_Ioo hp hβ).2.ne'
  have hx0 : markedGenParam p β ≠ 0 := (markedGenParam_mem_Ioo hp hβ).1.ne'
  rw [show (1 - markedGenParam p β) ^ d =
      (1 - markedGenParam p β) * (1 - markedGenParam p β) ^ (d - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hd]]
  field_simp [hβ.1.ne', hp1, h1x, hx0]

/-- At edge depth $0$, the conditional probability given $K = 1$ and $\omega([]) = 2$ under
`ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$ vanishes. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_and_nil_eq_two_depth_zero
    {p β : ℝ} (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | markedLeafCount x.1 = 1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = 0} = 0 := by
  rw [cond_eq_leaf_nil_eq_two β (measurableSet_markedLeafCount_eq 1) (fun S ↦
    markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_markedLeafCount
      β hp (measurable_pi_apply [] (measurableSet_singleton 2)) (by decide) S) 0]
  simpa using cond_leaf_nil_eq_two_zero β hp (measurableSet_markedLeafCount_eq 1)

end ConditioningOnOneMarkedLeaf

/-! ### 3. Conditioning on at least one marked leaf (`K ≥ 1`) -/

section ConditioningOnAtLeastOneMarkedLeaf

/-- Probability that $K \ge 1$ under `ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$:
$\mathbb{P}_{p, \beta}(K \ge 1) = (p - \tilde{p}(1 - \beta)) / p$. -/
theorem markedBinaryGWMeasure_real_one_le_markedLeafCount {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (markedBinaryGWMeasure p β).real {ωm | 1 ≤ markedLeafCount ωm} =
      (p - conjBinaryProb p (1 - β)) / p := by
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | 1 ≤ markedLeafCount ωm} =
      {ωm | markedLeafCount ωm = 0}ᶜ by ext; simp [Nat.one_le_iff_ne_zero],
    measureReal_compl (measurableSet_markedLeafCount_eq 0),
    show (markedBinaryGWMeasure p β).real univ = 1 by simp [Measure.real],
    markedBinaryGWMeasure_real_markedLeafCount_eq_zero hp hβ,
    markedGenParam_eq_one_sub_two_mul_conjBinaryProb]
  field_simp [hp.1.ne']; ring

/-- Joint probability of $K \ge 1$ and $\omega([]) = 2$ under
`ProbabilityTheory.markedBinaryGWMeasure` $p\;\beta$:
$\mathbb{P}_{p, \beta}(K \ge 1,\, \omega([]) = 2) = (p^2 - \tilde{p}(1 - \beta)^2) / p$. -/
theorem markedBinaryGWMeasure_real_one_le_markedLeafCount_and_nil_eq_two {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    (markedBinaryGWMeasure p β).real {ωm | 1 ≤ markedLeafCount ωm ∧ ωm.1 [] = 2} =
      (p ^ 2 - conjBinaryProb p (1 - β) ^ 2) / p := by
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | 1 ≤ markedLeafCount ωm ∧ ωm.1 [] = 2} =
      {ωm | 1 ≤ markedLeafCount ωm} ∩ {ωm | ωm.1 [] = 2} from rfl,
    markedBinaryGWMeasure_real_inter_nil_eq_two β ⟨hp.1.le, hp.2⟩
      (measurableSet_le_markedLeafCount 1),
    show {ωm | 1 ≤ markedLeafCount ωm} ∩ {ωm | ωm.1 [] = 0} =
      {ωm | 1 ≤ markedLeafCount ωm ∧ ωm.1 [] = 0} from rfl,
    markedLeafCount_nil_eq_zero_iff (P := (1 ≤ ·)) (by decide) le_rfl,
    markedBinaryGWMeasure_real_one_le_markedLeafCount hp hβ,
    markedBinaryGWMeasure_real_nil_eq_zero_and_root_marked ⟨hp.1.le, hp.2⟩ hβ]
  have hq := conjBinaryProb_mul_one_sub p (y := 1 - β) ⟨sub_nonneg.mpr hβ.2, by linarith [hβ.1]⟩
  field_simp [hp.1.ne']; linear_combination -hq

/-- Joint probability of at least one marked leaf and generation $|L| + 1 = g$ ($g \ge 1$) under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWLeafMeasure_real_one_le_markedLeafCount_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    (markedBinaryGWLeafMeasure p β).real {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} =
      (2 ^ (g - 1) / p) *
        ((p ^ g - conjBinaryProb p (1 - β) ^ g) / (g : ℝ) -
          2 * (p ^ (g + 1) - conjBinaryProb p (1 - β) ^ (g + 1)) / ((g + 1 : ℕ) : ℝ)) := by
  have hgen : (markedBinaryGWLeafMeasure p β).real {x | x.2.length + 1 = g} =
      ((2 * p) ^ g / (g : ℝ) - (2 * p) ^ (g + 1) / ((g + 1 : ℕ) : ℝ)) / (2 * p) := by
    rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | x.2.length + 1 = g} =
        {x | x.2.length + 1 = g ∧ True} by ext; simp,
      markedBinaryGWLeafMeasure_real_gen_tsum β MeasurableSet.univ g]
    have hsum := tsum_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) hg
    simp only [one_pow, one_mul, conjBinaryProb_one hp.2.le] at hsum; push_cast; simpa using hsum
  have hzero : (markedBinaryGWLeafMeasure p β).real
      {x | x.2.length + 1 = g ∧ markedLeafCount x.1 = 0} =
      ((2 * conjBinaryProb p (1 - β)) ^ g / (g : ℝ) -
        (2 * conjBinaryProb p (1 - β)) ^ (g + 1) / ((g + 1 : ℕ) : ℝ)) / (2 * p) := by
    rw [markedBinaryGWLeafMeasure_real_gen_tsum β (measurableSet_markedLeafCount_eq 0) g]
    have hterm : ∀ n : ℕ, (markedBinaryGWLeafMeasure p β).real
        {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n ∧ markedLeafCount x.1 = 0} =
        (1 - β) ^ n * (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ ulamHarrisLeafCount x.1.1 = n} := fun n ↦ by
      rw [Measure.real, markedBinaryGWLeafMeasure_inter_markedCount_gen_eq β hp
          (measurableSet_markedLeafCount_eq 0) g n (ENNReal.ofReal ((1 - β) ^ n))
          (fun ω hfin hn ↦ by rw [bernoulliInfPi_markedLeafCount_eq_zero hfin hβ, hn]),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hβ.2) _),
        ← Measure.real]
    simp_rw [hterm]
    simpa [Nat.cast_add, Nat.cast_one] using tsum_pow_markedBinaryGWLeafMeasure_gen_leafCount β hp
      ⟨sub_nonneg.mpr hβ.2, by linarith [hβ.1]⟩ hg
  have hdisj : Disjoint
      {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        x.2.length + 1 = g ∧ markedLeafCount x.1 = 0}
      {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} :=
    Set.disjoint_left.mpr fun _ h0 h1 ↦ by simp only [mem_ofPred_eq] at h0 h1; omega
  have hu := measureReal_union (μ := markedBinaryGWLeafMeasure p β) hdisj
    (((measurableSet_le_markedLeafCount 1).preimage measurable_fst).inter
      ((MeasurableSet.of_discrete (s := {u : List ℕ | u.length + 1 = g})).preimage measurable_snd))
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
      x.2.length + 1 = g ∧ markedLeafCount x.1 = 0} ∪
      {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} =
      {x | x.2.length + 1 = g} by ext x; simp only [mem_union, mem_ofPred_eq]; omega] at hu
  have hsplit : (markedBinaryGWLeafMeasure p β).real
      {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} =
      (markedBinaryGWLeafMeasure p β).real {x | x.2.length + 1 = g} -
        (markedBinaryGWLeafMeasure p β).real
          {x | x.2.length + 1 = g ∧ markedLeafCount x.1 = 0} := by linarith
  have h2g : (2 : ℝ) ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
  rw [hsplit, hgen, hzero, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ (2 : ℝ) g, h2g]; push_cast
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg1 : (g : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp.1.ne', hg0, hg1]; ring

/-- Joint probability of at least one marked leaf and generation $|L_\ast| + 1 = g$ ($g \ge 1$)
under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWMarkedLeafMeasure_real_one_le_markedLeafCount_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    (markedBinaryGWMarkedLeafMeasure p β).real
        {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} =
      (2 ^ (g - 1) / p) *
        ((p ^ g - conjBinaryProb p (1 - β) ^ g) / (g : ℝ) -
          2 * (p ^ (g + 1) - conjBinaryProb p (1 - β) ^ (g + 1)) / ((g + 1 : ℕ) : ℝ)) := by
  rw [Measure.real, show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} =
      {x | True ∧ 1 ≤ markedLeafCount x.1 ∧ x.2 ∈ {u : List ℕ | u.length + 1 = g}} by
      ext ⟨_, _⟩; simp,
    markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_one_le_markedLeafCount β
      ⟨hp.1.le, hp.2⟩ MeasurableSet.univ, ← Measure.real]
  simpa using markedBinaryGWLeafMeasure_real_one_le_markedLeafCount_gen hp hβ hg

/-- Conditional distribution of leaf generation $|L| + 1 = g$ ($g \ge 1$) given $K \ge 1$ under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWLeafMeasure_cond_one_le_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWLeafMeasure p β)[|{x | 1 ≤ markedLeafCount x.1}]).real
        {x | x.2.length + 1 = g} =
      (2 ^ (g - 1) / (p - conjBinaryProb p (1 - β))) *
        ((p ^ g - conjBinaryProb p (1 - β) ^ g) / (g : ℝ) -
          2 * (p ^ (g + 1) - conjBinaryProb p (1 - β) ^ (g + 1)) / ((g + 1 : ℕ) : ℝ)) := by
  rw [cond_real_eq_div _ (measurableSet_fst_preimage (measurableSet_le_markedLeafCount 1)),
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | 1 ≤ markedLeafCount x.1} ∩
        {x | x.2.length + 1 = g} = {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g} from rfl,
    markedBinaryGWLeafMeasure_real_one_le_markedLeafCount_gen hp ⟨hβ.1.le, hβ.2⟩ hg,
    markedBinaryGWLeafMeasure_real_fst (measurableSet_le_markedLeafCount 1),
    markedBinaryGWMeasure_real_one_le_markedLeafCount hp ⟨hβ.1.le, hβ.2⟩]
  have hdiff : p - conjBinaryProb p (1 - β) ≠ 0 :=
    sub_ne_zero.mpr (conjBinaryProb_lt_self hp (by linarith [hβ.1])).ne'
  field_simp [hp.1.ne', hdiff]

/-- Conditional distribution of marked-leaf generation $|L_\ast| + 1 = g$ ($g \ge 1$) given
$K \ge 1$ under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_one_le_gen {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | 1 ≤ markedLeafCount x.1}]).real
        {x | x.2.length + 1 = g} =
      (2 ^ (g - 1) / (p - conjBinaryProb p (1 - β))) *
        ((p ^ g - conjBinaryProb p (1 - β) ^ g) / (g : ℝ) -
          2 * (p ^ (g + 1) - conjBinaryProb p (1 - β) ^ (g + 1)) / ((g + 1 : ℕ) : ℝ)) := by
  rw [show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | x.2.length + 1 = g} =
      {x | x.2 ∈ {u : List ℕ | u.length + 1 = g}} from rfl,
    cond_markedLeafMeasure_real_eq_leafMeasure β (measurableSet_le_markedLeafCount 1) fun S ↦ by
      simpa using
        markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_one_le_markedLeafCount
          β ⟨hp.1.le, hp.2⟩ MeasurableSet.univ S]
  exact markedBinaryGWLeafMeasure_cond_one_le_gen hp hβ hg

/-- Conditional distribution of leaf edge depth $|L| = g$ ($g \ge 1$) given $K \ge 1$ and root
division $\omega([]) = 2$ under `ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$. -/
theorem markedBinaryGWLeafMeasure_cond_one_le_and_nil_eq_two_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWLeafMeasure p β)[|{x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = g} =
      (2 ^ g / (p ^ 2 - conjBinaryProb p (1 - β) ^ 2)) *
        ((p ^ (g + 1) - conjBinaryProb p (1 - β) ^ (g + 1)) / ((g + 1 : ℕ) : ℝ) -
          2 * (p ^ (g + 2) - conjBinaryProb p (1 - β) ^ (g + 2)) / ((g + 2 : ℕ) : ℝ)) := by
  rw [cond_leaf_nil_eq_two_eq_div β ⟨hp.1.le, hp.2⟩ (measurableSet_le_markedLeafCount 1) hg,
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ |
        1 ≤ markedLeafCount x.1 ∧ x.2.length = g} =
      {x | 1 ≤ markedLeafCount x.1 ∧ x.2.length + 1 = g + 1} by ext; simp,
    markedBinaryGWLeafMeasure_real_one_le_markedLeafCount_gen hp ⟨hβ.1.le, hβ.2⟩
      (by omega : 1 ≤ g + 1), Nat.add_sub_cancel,
    markedBinaryGWMeasure_real_one_le_markedLeafCount_and_nil_eq_two hp ⟨hβ.1.le, hβ.2⟩]
  have hq0 : 0 ≤ conjBinaryProb p (1 - β) :=
    (conjBinaryProb_mem_Icc ⟨hp.1.le, hp.2.le⟩ ⟨sub_nonneg.mpr hβ.2, by linarith [hβ.1]⟩).1
  have hql : conjBinaryProb p (1 - β) < p := conjBinaryProb_lt_self hp (by linarith [hβ.1])
  have hdiff : p ^ 2 - conjBinaryProb p (1 - β) ^ 2 ≠ 0 := by nlinarith
  field_simp [hp.1.ne', hdiff]

/-- At edge depth $0$, the conditional probability given $K \ge 1$ and $\omega([]) = 2$ under
`ProbabilityTheory.markedBinaryGWLeafMeasure` $p\;\beta$ vanishes. -/
theorem markedBinaryGWLeafMeasure_cond_one_le_and_nil_eq_two_depth_zero {p β : ℝ}
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ((markedBinaryGWLeafMeasure p β)[|{x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = 0} = 0 := by
  simpa using cond_leaf_nil_eq_two_zero β hp (measurableSet_le_markedLeafCount 1)

/-- Conditional distribution of marked-leaf edge depth $|L_\ast| = g$ ($g \ge 1$) given $K \ge 1$
and root division $\omega([]) = 2$ under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure`
$p\;\beta$. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = g} =
      (2 ^ g / (p ^ 2 - conjBinaryProb p (1 - β) ^ 2)) *
        ((p ^ (g + 1) - conjBinaryProb p (1 - β) ^ (g + 1)) / ((g + 1 : ℕ) : ℝ) -
          2 * (p ^ (g + 2) - conjBinaryProb p (1 - β) ^ (g + 2)) / ((g + 2 : ℕ) : ℝ)) := by
  rw [cond_eq_leaf_nil_eq_two β (measurableSet_le_markedLeafCount 1) (fun S ↦
    markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_one_le_markedLeafCount
      β ⟨hp.1.le, hp.2⟩ (measurable_pi_apply [] (measurableSet_singleton 2)) S) g]
  exact markedBinaryGWLeafMeasure_cond_one_le_and_nil_eq_two_depth hp hβ hg

/-- At edge depth $0$, the conditional probability given $K \ge 1$ and $\omega([]) = 2$ under
`ProbabilityTheory.markedBinaryGWMarkedLeafMeasure` $p\;\beta$ vanishes. -/
theorem markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth_zero {p β : ℝ}
    (hp : p ∈ Ico (0 : ℝ) (1 / 2)) :
    ((markedBinaryGWMarkedLeafMeasure p β)[|{x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real
        {x | x.2.length = 0} = 0 := by
  rw [cond_eq_leaf_nil_eq_two β (measurableSet_le_markedLeafCount 1) (fun S ↦
    markedBinaryGWMarkedLeafMeasure_eq_markedBinaryGWLeafMeasure_of_one_le_markedLeafCount
      β hp (measurable_pi_apply [] (measurableSet_singleton 2)) S) 0]
  exact markedBinaryGWLeafMeasure_cond_one_le_and_nil_eq_two_depth_zero hp

end ConditioningOnAtLeastOneMarkedLeaf

end ProbabilityTheory
