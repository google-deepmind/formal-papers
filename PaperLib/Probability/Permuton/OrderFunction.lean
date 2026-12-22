module

public import PaperLib.Probability.Permuton.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Graph Permutons and Continuum Order Level Functions

This module develops **graph permutons**
`graphMeasure φ = unitUniformMeasure.map (fun x ↦ (x, φ x))` and **continuum order level
functions** `orderLevelFun R t = unitUniformMeasure.real {x | R x t}` for measurable binary
relations `R : ℝ → ℝ → Prop`.

Using Hausdorff moment determinacy on `[0, 1]`
(`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`) and finite transitive-tournament
symmetry on `(m + 1)`-tuples, we prove unconditionally under standard Lean axioms that every
almost-everywhere
continuum total order `R` yields a measure-preserving level function `orderLevelFun R` whose graph
measure is a permuton that almost everywhere realizes `R` as the strict inequality
`orderLevelFun R x < orderLevelFun R y`. We also include the standard strict order witness
`(· < ·)` (yielding `Permuton.id`) and the circular rock-paper-scissors tournament counterexample
showing transitivity cannot be dropped.

## Main declarations

* `ProbabilityTheory.graphMeasure`, `ProbabilityTheory.isPermuton_graphMeasure_iff`,
  `ProbabilityTheory.Permuton.ofMeasurePreserving`: graph measures of real functions and
  permutons induced by `unitUniformMeasure`-preserving maps.
* `ProbabilityTheory.orderLevelFun`, `ProbabilityTheory.measurable_orderLevelFun`,
  `ProbabilityTheory.IsAEContinuumTotalOrder`: order level functions and the almost-everywhere
  continuum total-order predicate.
* `ProbabilityTheory.map_orderLevelFun_eq_unitUniformMeasure`,
  `ProbabilityTheory.isPermuton_graphMeasure_orderLevelFun`,
  `ProbabilityTheory.Permuton.ofOrderRel`,
  `ProbabilityTheory.ae_rel_iff_orderLevelFun_lt`,
  `ProbabilityTheory.ae_eq_orderLevelFun_of_ae_iff`,
  `ProbabilityTheory.graphMeasure_orderLevelFun_congr`: Continuum Total-Order Uniformity and
  Order-Isomorphism Theorem.
* `ProbabilityTheory.isAEContinuumTotalOrder_lt`,
  `ProbabilityTheory.graphMeasure_orderLevelFun_lt_eq_id`, `ProbabilityTheory.rpsRel`,
  `ProbabilityTheory.not_isPermuton_graphMeasure_orderLevelFun_rpsRel`:
  standard strict order witness and rock-paper-scissors circular tournament counterexample.

## References

* Balázs Maga, *On the Sampling Entropy of Permutons*, arXiv:2503.18518 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Graph Measures and Measure-Preserving Permutons -/

/-- The **graph measure** `graphMeasure φ` of a function `φ : ℝ → ℝ`, defined as the pushforward
of `unitUniformMeasure` under `x ↦ (x, φ x)`. -/
def graphMeasure (φ : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  unitUniformMeasure.map (fun x ↦ (x, φ x))

/-- Definitional unfolding of `graphMeasure`. -/
theorem graphMeasure_def (φ : ℝ → ℝ) :
    graphMeasure φ = unitUniformMeasure.map (fun x ↦ (x, φ x)) := by rfl

/-- Graph measures of measurable maps are probability measures. -/
theorem isProbabilityMeasure_graphMeasure {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsProbabilityMeasure (graphMeasure φ) := by
  rw [graphMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hφ).aemeasurable).mpr
    inferInstance

/-- The first marginal of `graphMeasure φ` is `unitUniformMeasure` for measurable `φ`. -/
@[simp]
theorem fst_graphMeasure {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (graphMeasure φ).fst = unitUniformMeasure := by
  have hm : Measurable (fun x : ℝ ↦ (x, φ x)) := by fun_prop
  rw [Measure.fst, graphMeasure_def, Measure.map_map measurable_fst hm]
  exact Measure.map_id

/-- The second marginal of `graphMeasure φ` is `unitUniformMeasure.map φ` for measurable `φ`. -/
@[simp]
theorem snd_graphMeasure {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (graphMeasure φ).snd = unitUniformMeasure.map φ := by
  have hm : Measurable (fun x : ℝ ↦ (x, φ x)) := by fun_prop
  rw [Measure.snd, graphMeasure_def, Measure.map_map measurable_snd hm]
  rfl

/-- Characterization of graph permutons: for measurable `φ : ℝ → ℝ`, `graphMeasure φ` is a
permuton if and only if `unitUniformMeasure.map φ = unitUniformMeasure`. -/
theorem isPermuton_graphMeasure_iff {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsPermuton (graphMeasure φ) ↔ unitUniformMeasure.map φ = unitUniformMeasure := by
  rw [isPermuton_iff, fst_graphMeasure hφ, snd_graphMeasure hφ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

namespace Permuton

/-- Construct a `Permuton` from a `unitUniformMeasure`-preserving map `φ : ℝ → ℝ`. -/
def ofMeasurePreserving (φ : ℝ → ℝ)
    (hφ : MeasurePreserving φ unitUniformMeasure unitUniformMeasure) : Permuton where
  toMeasure := graphMeasure φ
  isPermuton' := (isPermuton_graphMeasure_iff hφ.measurable).mpr hφ.map_eq

/-- Definitional unfolding of `Permuton.ofMeasurePreserving`. -/
@[simp, grind =]
theorem toMeasure_ofMeasurePreserving (φ : ℝ → ℝ)
    (hφ : MeasurePreserving φ unitUniformMeasure unitUniformMeasure) :
    (ofMeasurePreserving φ hφ).toMeasure = graphMeasure φ := by rfl

/-- The identity map induces `Permuton.id`. -/
@[simp]
theorem ofMeasurePreserving_id :
    ofMeasurePreserving _root_.id (MeasurePreserving.id unitUniformMeasure) = Permuton.id :=
  Permuton.ext <| by rw [toMeasure_ofMeasurePreserving, graphMeasure_def, Permuton.id_def]; rfl

/-- The reflection `u ↦ 1 - u` induces `Permuton.antiId`. -/
@[simp]
theorem ofMeasurePreserving_one_sub :
    ofMeasurePreserving (fun u : ℝ ↦ 1 - u)
      ⟨by fun_prop, unitUniformMeasure_map_one_sub⟩ = Permuton.antiId :=
  Permuton.ext <| by rw [toMeasure_ofMeasurePreserving, graphMeasure_def, Permuton.antiId_def]

end Permuton

/-! ### 2. Continuum Order Level Functions and Almost-Everywhere Total Orders -/

/-- The **order level function** `orderLevelFun R t = unitUniformMeasure.real {x | R x t}`
measuring the uniform mass of elements strictly preceding `t` under `R`. -/
def orderLevelFun (R : ℝ → ℝ → Prop) (t : ℝ) : ℝ :=
  unitUniformMeasure.real {x : ℝ | R x t}

/-- Definitional unfolding of `orderLevelFun`. -/
theorem orderLevelFun_def (R : ℝ → ℝ → Prop) (t : ℝ) :
    orderLevelFun R t = unitUniformMeasure.real {x : ℝ | R x t} := by rfl

/-- Order level functions take nonnegative values. -/
theorem orderLevelFun_nonneg (R : ℝ → ℝ → Prop) (t : ℝ) : 0 ≤ orderLevelFun R t :=
  measureReal_nonneg

/-- Order level functions are bounded above by `1`. -/
theorem orderLevelFun_le_one (R : ℝ → ℝ → Prop) (t : ℝ) : orderLevelFun R t ≤ 1 := by
  rw [orderLevelFun_def]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Every value of `orderLevelFun R` lies in `[0, 1]`. -/
theorem orderLevelFun_mem_Icc (R : ℝ → ℝ → Prop) (t : ℝ) :
    orderLevelFun R t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨orderLevelFun_nonneg R t, orderLevelFun_le_one R t⟩

/-- If `R` is Borel measurable as a subset of `ℝ × ℝ`, then `orderLevelFun R` is Borel
measurable. -/
theorem measurable_orderLevelFun {R : ℝ → ℝ → Prop}
    (hR : MeasurableSet {p : ℝ × ℝ | R p.1 p.2}) : Measurable (orderLevelFun R) := by
  have hm : Measurable (fun t : ℝ ↦ unitUniformMeasure {x : ℝ | R x t}) :=
    measurable_measure_prodMk_right (μ := unitUniformMeasure) hR
  exact ENNReal.measurable_toReal.comp hm

/-- Predicate asserting that a binary relation `R : ℝ → ℝ → Prop` is an **almost-everywhere
continuum total order** on `ℝ` with respect to `unitUniformMeasure`:
1. `{(x, y) | R x y}` is Borel measurable in `ℝ × ℝ`;
2. for `unitUniformMeasure.prod unitUniformMeasure`-a.e. `(x, y)`, `R` is asymmetric and total;
3. for `((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure)`-a.e. `((x, y), z)`,
   `R x y` and `R y z` imply `R x z`. -/
def IsAEContinuumTotalOrder (R : ℝ → ℝ → Prop) : Prop :=
  MeasurableSet {p : ℝ × ℝ | R p.1 p.2} ∧
  (∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
    (R p.1 p.2 ∧ ¬ R p.2 p.1) ∨ (R p.2 p.1 ∧ ¬ R p.1 p.2)) ∧
  (∀ᵐ t ∂((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure),
    R t.1.1 t.1.2 → R t.1.2 t.2 → R t.1.1 t.2)

/-- Definitional unfolding of `IsAEContinuumTotalOrder`. -/
theorem isAEContinuumTotalOrder_def (R : ℝ → ℝ → Prop) :
    IsAEContinuumTotalOrder R ↔
      MeasurableSet {p : ℝ × ℝ | R p.1 p.2} ∧
      (∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
        (R p.1 p.2 ∧ ¬ R p.2 p.1) ∨ (R p.2 p.1 ∧ ¬ R p.1 p.2)) ∧
      (∀ᵐ t ∂((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure),
        R t.1.1 t.1.2 → R t.1.2 t.2 → R t.1.1 t.2) :=
  Iff.rfl

/-- Measurability of the relation set `{p | R p.1 p.2}` for an a.e. continuum total order. -/
theorem IsAEContinuumTotalOrder.measurableSet {R : ℝ → ℝ → Prop}
    (hR : IsAEContinuumTotalOrder R) : MeasurableSet {p : ℝ × ℝ | R p.1 p.2} := hR.1

/-- Almost-everywhere asymmetry and totality of `R`. -/
theorem IsAEContinuumTotalOrder.ae_total_asym {R : ℝ → ℝ → Prop}
    (hR : IsAEContinuumTotalOrder R) :
    ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      (R p.1 p.2 ∧ ¬ R p.2 p.1) ∨ (R p.2 p.1 ∧ ¬ R p.1 p.2) := hR.2.1

/-- Almost-everywhere transitivity of `R`. -/
theorem IsAEContinuumTotalOrder.ae_trans {R : ℝ → ℝ → Prop}
    (hR : IsAEContinuumTotalOrder R) :
    ∀ᵐ t ∂((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure),
      R t.1.1 t.1.2 → R t.1.2 t.2 → R t.1.1 t.2 := hR.2.2

/-! ### 3. Continuum Total-Order Uniformity and Order-Isomorphism Theorem -/

private lemma exists_max_of_finite_tournament {n : ℕ} (hn : 0 < n) (rel : Fin n → Fin n → Prop)
    (htot : ∀ i j, i ≠ j → (rel i j ∧ ¬ rel j i) ∨ (rel j i ∧ ¬ rel i j))
    (htrans : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → rel i j → rel j k → rel i k) :
    ∃ i : Fin n, ∀ j : Fin n, j ≠ i → rel j i := by
  have hfin : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, j ≠ i → rel j i := by
    intro S
    induction S using Finset.induction with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | insert a S ha ih =>
      intro _
      by_cases hS : S.Nonempty
      · obtain ⟨b, hbS, hmax⟩ := ih hS
        have hab : a ≠ b := fun h ↦ ha (h ▸ hbS)
        rcases htot a b hab with ⟨h1, _⟩ | ⟨h2, _⟩
        · refine ⟨b, Finset.mem_insert_of_mem hbS, fun j hj hjb ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · exact h1
          · exact hmax j hjS hjb
        · refine ⟨a, Finset.mem_insert_self a S, fun j hj hja ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · exact absurd rfl hja
          · by_cases hjb : j = b
            · exact hjb ▸ h2
            · exact htrans j b a hjb hab.symm hja (hmax j hjS hjb) h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨a, Finset.mem_singleton_self a, fun j hj hja ↦
          absurd (Finset.mem_singleton.mp hj) hja⟩
  obtain ⟨i, _, hi⟩ := hfin Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j hj ↦ hi j (Finset.mem_univ j) hj⟩

private lemma ae_map_pair_pi_unitUniform {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)).map (fun u ↦ (u i, u j)) =
      unitUniformMeasure.prod unitUniformMeasure := by
  let μpi := Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)
  have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ unitUniformMeasure)
    (fun _ ↦ measurable_id.aemeasurable)).indepFun hij
  have hm_eval : ∀ r : Fin n, μpi.map (fun u ↦ u r) = unitUniformMeasure := fun r ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) r).map_eq
  have h1 := hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  change μpi.map (fun u ↦ (u i, u j)) = (μpi.map fun u ↦ u i).prod (μpi.map fun u ↦ u j) at h1
  rw [h1, hm_eval i, hm_eval j]

private lemma ae_map_triple_pi_unitUniform {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)).map (fun u ↦ ((u i, u j), u k)) =
      (unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure := by
  let μpi := Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)
  have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ unitUniformMeasure)
    (fun _ ↦ measurable_id.aemeasurable)).indepFun_prodMk
    (fun r ↦ measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) r) i j k hik hjk
  have hm_eval : μpi.map (fun u ↦ u k) = unitUniformMeasure :=
    (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) k).map_eq
  have h1 := hind.map_prod_eq_prod_map_map
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
    (measurable_pi_apply k).aemeasurable
  change μpi.map (fun u ↦ ((u i, u j), u k)) =
    (μpi.map fun u ↦ (u i, u j)).prod (μpi.map fun u ↦ u k) at h1
  rw [h1, ae_map_pair_pi_unitUniform hij, hm_eval]

/-- **Continuum Total-Order Uniformity**: for any almost-everywhere continuum total order `R`,
`orderLevelFun R` pushes `unitUniformMeasure` forward to `unitUniformMeasure`. -/
theorem map_orderLevelFun_eq_unitUniformMeasure {R : ℝ → ℝ → Prop}
    (hR : IsAEContinuumTotalOrder R) :
    unitUniformMeasure.map (orderLevelFun R) = unitUniformMeasure := by
  let φ := orderLevelFun R
  have hφ_meas : Measurable φ := measurable_orderLevelFun hR.measurableSet
  have : IsProbabilityMeasure (unitUniformMeasure.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hsupp_φ : (unitUniformMeasure.map φ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hφ_meas measurableSet_Icc.compl]
    have hemp : φ ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ ht (orderLevelFun_mem_Icc R t)
    rw [hemp, measure_empty]
  have hsupp_unif : unitUniformMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp ae_mem_Icc_unitUniformMeasure
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    hsupp_φ hsupp_unif fun m ↦ ?_
  rw [integral_map hφ_meas.aemeasurable (by fun_prop),
    integral_unitUniformMeasure (f := fun x : ℝ ↦ x ^ m),
    integral_pow, zero_pow (Nat.succ_ne_zero m), one_pow, sub_zero]
  let μpi := Measure.pi (fun _ : Fin (m + 1) ↦ unitUniformMeasure)
  let μm := Measure.pi (fun _ : Fin m ↦ unitUniformMeasure)
  let maxEvent : Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
    fun i ↦ {u | ∀ j : Fin (m + 1), j ≠ i → R (u j) (u i)}
  have hmeas_rel : ∀ a b : Fin (m + 1),
      MeasurableSet {u : Fin (m + 1) → ℝ | R (u a) (u b)} := fun a b ↦
    hR.measurableSet.preimage (by fun_prop : Measurable fun u : Fin (m + 1) → ℝ ↦ (u a, u b))
  have hmeas_max : ∀ i : Fin (m + 1), MeasurableSet (maxEvent i) := fun i ↦ by
    have hset : maxEvent i = ⋂ j : Fin (m + 1),
        if j = i then Set.univ else {u : Fin (m + 1) → ℝ | R (u j) (u i)} := by
      ext u; simp [maxEvent]
    rw [hset]
    exact MeasurableSet.iInter fun j ↦ by
      split_ifs <;> [exact MeasurableSet.univ; exact hmeas_rel j i]
  have hmom_eq : ∫ t, φ t ^ m ∂unitUniformMeasure = μpi.real (maxEvent 0) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he_pres : MeasurePreserving e μpi (unitUniformMeasure.prod μm) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ unitUniformMeasure) 0
    have hpre : e.symm ⁻¹' maxEvent 0 = {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, R (p.2 j) p.1} := by
      ext ⟨t, v⟩
      simp only [mem_preimage, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Set.mem_ofPred_eq, maxEvent]
      constructor
      · intro h j
        have hj := h j.succ (Fin.succ_ne_zero j)
        simpa using hj
      · intro h j hj0
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        simpa using h k
    have hmeas_S : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, R (p.2 j) p.1} := by
      rw [← hpre]; exact (hmeas_max 0).preimage e.symm.measurable
    have hprod_val : μpi (maxEvent 0) = ∫⁻ t, ENNReal.ofReal (φ t ^ m) ∂unitUniformMeasure := by
      calc μpi (maxEvent 0)
          = (unitUniformMeasure.prod μm) (e.symm ⁻¹' maxEvent 0) := by
            rw [← he_pres.symm.measure_preimage (hmeas_max 0).nullMeasurableSet]
        _ = ∫⁻ t, μm (Prod.mk t ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, R (p.2 j) p.1})
              ∂unitUniformMeasure := by
            rw [hpre, Measure.prod_apply hmeas_S]
        _ = ∫⁻ t, ENNReal.ofReal (φ t ^ m) ∂unitUniformMeasure := by
            refine lintegral_congr fun t ↦ ?_
            have hslice : (Prod.mk t ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, R (p.2 j) p.1}) =
                Set.univ.pi (fun _ : Fin m ↦ {x : ℝ | R x t}) := by
              ext v; simp
            rw [hslice, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hφ_ofReal : unitUniformMeasure {x : ℝ | R x t} = ENNReal.ofReal (φ t) := by
              rw [← ofReal_measureReal]; rfl
            rw [hφ_ofReal, ← ENNReal.ofReal_pow (orderLevelFun_nonneg R t)]
    have hint : Integrable (fun t ↦ φ t ^ m) unitUniformMeasure :=
      Integrable.of_bound (hφ_meas.pow_const m).aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (orderLevelFun_nonneg R t) m)]
          exact pow_le_one₀ (orderLevelFun_nonneg R t) (orderLevelFun_le_one R t))
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t ↦ pow_nonneg (orderLevelFun_nonneg R t) m)
    rw [← hprod_val] at hofReal
    have htoReal := congrArg ENNReal.toReal hofReal
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun t ↦ pow_nonneg (orderLevelFun_nonneg R t) m),
      ← measureReal_def] at htoReal
  have hsymm : ∀ i : Fin (m + 1), μpi (maxEvent i) = μpi (maxEvent 0) := fun i ↦ by
    let sw := Equiv.swap (0 : Fin (m + 1)) i
    let esw := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) sw
    have hpres := measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ unitUniformMeasure) sw
    have hpre_sw : esw ⁻¹' maxEvent i = maxEvent 0 := by
      ext u
      simp only [mem_preimage, Set.mem_ofPred_eq, maxEvent, esw, MeasurableEquiv.coe_piCongrLeft]
      have hev : ∀ k : Fin (m + 1), sw.piCongrLeft (fun _ ↦ ℝ) u k = u (sw.symm k) := fun k ↦ by
        have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ ℝ) sw u (sw.symm k)
        simpa [Equiv.apply_symm_apply] using this
      simp_rw [hev]
      constructor
      · intro h j hj0
        have hne : sw j ≠ i :=
          fun heq ↦ hj0 (sw.injective (heq.trans (Equiv.swap_apply_left 0 i).symm))
        have h' := h (sw j) hne
        simpa [sw] using h'
      · intro h k hki
        have hne : sw.symm k ≠ 0 := fun h0 ↦
          hki ((sw.apply_symm_apply k).symm.trans
            ((congrArg sw h0).trans (Equiv.swap_apply_left 0 i)))
        have h' := h (sw.symm k) hne
        simpa [sw] using h'
    rw [← hpre_sw, hpres.measure_preimage (hmeas_max i).nullMeasurableSet]
  have hae_pair_asym : ∀ i j : Fin (m + 1), i ≠ j →
      ∀ᵐ u ∂μpi, (R (u i) (u j) ∧ ¬ R (u j) (u i)) ∨ (R (u j) (u i) ∧ ¬ R (u i) (u j)) := by
    intro i j hij
    have hm : Measurable (fun u : Fin (m + 1) → ℝ ↦ (u i, u j)) := by fun_prop
    have hmeas_good : MeasurableSet
        {p : ℝ × ℝ | (R p.1 p.2 ∧ ¬ R p.2 p.1) ∨ (R p.2 p.1 ∧ ¬ R p.1 p.2)} :=
      (hR.measurableSet.inter (hR.measurableSet.preimage measurable_swap).compl).union
        ((hR.measurableSet.preimage measurable_swap).inter hR.measurableSet.compl)
    refine (ae_map_iff hm.aemeasurable hmeas_good).mp ?_
    rw [ae_map_pair_pi_unitUniform hij]
    exact hR.ae_total_asym
  have hae_triple_trans : ∀ i j k : Fin (m + 1), i ≠ j → j ≠ k → i ≠ k →
      ∀ᵐ u ∂μpi, R (u i) (u j) → R (u j) (u k) → R (u i) (u k) := by
    intro i j k hij hjk hik
    have hm : Measurable (fun u : Fin (m + 1) → ℝ ↦ ((u i, u j), u k)) := by fun_prop
    have hmeas_good : MeasurableSet
        {t : (ℝ × ℝ) × ℝ | R t.1.1 t.1.2 → R t.1.2 t.2 → R t.1.1 t.2} := by
      let A1 : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.1 t.1.2}
      let A2 : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.2 t.2}
      let A3 : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.1 t.2}
      have h1 : MeasurableSet A1 := hR.measurableSet.preimage measurable_fst
      have h2 : MeasurableSet A2 :=
        hR.measurableSet.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have h3 : MeasurableSet A3 :=
        hR.measurableSet.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have heq : {t : (ℝ × ℝ) × ℝ | R t.1.1 t.1.2 → R t.1.2 t.2 → R t.1.1 t.2} =
          A1ᶜ ∪ (A2ᶜ ∪ A3) := by
        ext t
        simp only [A1, A2, A3, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
        tauto
      rw [heq]
      exact (h1.compl).union ((h2.compl).union h3)
    refine (ae_map_iff hm.aemeasurable hmeas_good).mp ?_
    rw [ae_map_triple_pi_unitUniform hij hjk hik]
    exact hR.ae_trans
  have hae_all_pair : ∀ᵐ u ∂μpi, ∀ i j : Fin (m + 1), i ≠ j →
      (R (u i) (u j) ∧ ¬ R (u j) (u i)) ∨ (R (u j) (u i) ∧ ¬ R (u i) (u j)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      if hij : i = j then Eventually.of_forall fun _ h ↦ absurd hij h
      else (hae_pair_asym i j hij).mono fun _ hx _ ↦ hx
  have hae_all_triple : ∀ᵐ u ∂μpi, ∀ i j k : Fin (m + 1), i ≠ j → j ≠ k → i ≠ k →
      R (u i) (u j) → R (u j) (u k) → R (u i) (u k) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
      if h : i ≠ j ∧ j ≠ k ∧ i ≠ k then
        (hae_triple_trans i j k h.1 h.2.1 h.2.2).mono fun _ hx _ _ _ ↦ hx
      else Eventually.of_forall fun _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h
  have hae_union : (⋃ i : Fin (m + 1), maxEvent i) =ᵐ[μpi] Set.univ := by
    refine ae_iff.mpr ?_
    have hae_mem : ∀ᵐ u ∂μpi, u ∈ ⋃ i : Fin (m + 1), maxEvent i := by
      filter_upwards [hae_all_pair, hae_all_triple] with u hp ht
      obtain ⟨i, hi⟩ := exists_max_of_finite_tournament (Nat.succ_pos m)
        (fun a b ↦ R (u a) (u b)) hp ht
      exact mem_iUnion.mpr ⟨i, hi⟩
    rw [← ae_iff]
    filter_upwards [hae_mem] with u hu
    exact ⟨fun _ ↦ mem_univ u, fun _ ↦ hu⟩
  have hdisj : Pairwise (AEDisjoint μpi on maxEvent) := by
    intro i j hij
    change μpi (maxEvent i ∩ maxEvent j) = 0
    have hnull : ∀ᵐ u ∂μpi, u ∉ maxEvent i ∩ maxEvent j := by
      filter_upwards [hae_all_pair] with u hp
      rintro ⟨hi, hj⟩
      rcases hp i j hij with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2 (hi j hij.symm)
      · exact h2 (hj i hij)
    have hset : {u : Fin (m + 1) → ℝ | ¬ u ∉ maxEvent i ∩ maxEvent j} =
        maxEvent i ∩ maxEvent j := by ext u; simp
    rw [← hset]
    exact ae_iff.mp hnull
  have hsum_one : ((m : ℝ≥0∞) + 1) * μpi (maxEvent 0) = 1 := by
    have hu := measure_congr hae_union
    rw [measure_univ, measure_iUnion₀ hdisj (fun i ↦ (hmeas_max i).nullMeasurableSet),
      tsum_fintype] at hu
    simp_rw [hsymm] at hu
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hu
    exact hu
  have hsum_real := congrArg ENNReal.toReal hsum_one
  rw [ENNReal.toReal_mul, ENNReal.toReal_one, ← measureReal_def] at hsum_real
  have hcast : ((m : ℝ≥0∞) + 1).toReal = (m : ℝ) + 1 := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [hcast] at hsum_real
  have hmax_real : μpi.real (maxEvent 0) = ((m : ℝ) + 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linarith)
  rw [hmom_eq, hmax_real, inv_eq_one_div]

/-- For every almost-everywhere continuum total order `R`, `graphMeasure (orderLevelFun R)` is a
permuton. -/
theorem isPermuton_graphMeasure_orderLevelFun {R : ℝ → ℝ → Prop}
    (hR : IsAEContinuumTotalOrder R) :
    IsPermuton (graphMeasure (orderLevelFun R)) :=
  (isPermuton_graphMeasure_iff (measurable_orderLevelFun hR.measurableSet)).mpr
    (map_orderLevelFun_eq_unitUniformMeasure hR)

/-- The canonical permuton `Permuton.ofOrderRel R hR` associated with an almost-everywhere continuum
total order `R`. -/
def Permuton.ofOrderRel (R : ℝ → ℝ → Prop) (hR : IsAEContinuumTotalOrder R) : Permuton :=
  Permuton.ofMeasurePreserving (orderLevelFun R)
    ⟨measurable_orderLevelFun hR.measurableSet, map_orderLevelFun_eq_unitUniformMeasure hR⟩

/-- Definitional unfolding of `Permuton.ofOrderRel`. -/
@[simp, grind =]
theorem Permuton.toMeasure_ofOrderRel (R : ℝ → ℝ → Prop) (hR : IsAEContinuumTotalOrder R) :
    (Permuton.ofOrderRel R hR).toMeasure = graphMeasure (orderLevelFun R) := by rfl

private lemma ae_prod_trans_left {R : ℝ → ℝ → Prop} (hR : IsAEContinuumTotalOrder R) :
    ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      ∀ᵐ z ∂unitUniformMeasure, R z p.1 → R p.1 p.2 → R z p.2 := by
  let μpi3 := Measure.pi (fun _ : Fin 3 ↦ unitUniformMeasure)
  let f : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ := fun u ↦ ((u 0, u 1), u 2)
  let g : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ := fun u ↦ ((u 2, u 0), u 1)
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  let A1 : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.1 t.1.2}
  let A2 : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.2 t.2}
  let A3 : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.1 t.2}
  have h1 : MeasurableSet A1 := hR.measurableSet.preimage measurable_fst
  have h2 : MeasurableSet A2 :=
    hR.measurableSet.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h3 : MeasurableSet A3 :=
    hR.measurableSet.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let S : Set ((ℝ × ℝ) × ℝ) := {t | R t.1.1 t.1.2 → R t.1.2 t.2 → R t.1.1 t.2}
  have hmeas_S : MeasurableSet S := by
    have heq : S = A1ᶜ ∪ (A2ᶜ ∪ A3) := by
      ext t
      simp only [A1, A2, A3, S, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (h1.compl).union ((h2.compl).union h3)
  let S' : Set ((ℝ × ℝ) × ℝ) := {t | R t.2 t.1.1 → R t.1.1 t.1.2 → R t.2 t.1.2}
  have hmeas_S' : MeasurableSet S' := by
    let A1' : Set ((ℝ × ℝ) × ℝ) := {t | R t.2 t.1.1}
    let A3' : Set ((ℝ × ℝ) × ℝ) := {t | R t.2 t.1.2}
    have h1' : MeasurableSet A1' :=
      hR.measurableSet.preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have h3' : MeasurableSet A3' :=
      hR.measurableSet.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have heq : S' = A1'ᶜ ∪ (A1ᶜ ∪ A3') := by
      ext t
      simp only [A1', A1, A3', S', Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (h1'.compl).union ((h1.compl).union h3')
  have hae_g : ∀ᵐ u ∂μpi3, u ∈ g ⁻¹' S := by
    refine (ae_map_iff hg_meas.aemeasurable hmeas_S).mp ?_
    rw [ae_map_triple_pi_unitUniform (by decide) (by decide) (by decide)]
    exact hR.ae_trans
  have hae_S' :
      ∀ᵐ t ∂((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure), t ∈ S' := by
    rw [← ae_map_triple_pi_unitUniform (i := (0 : Fin 3)) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)]
    exact (ae_map_iff hf_meas.aemeasurable hmeas_S').mpr hae_g
  exact Measure.ae_ae_of_ae_prod hae_S'

private lemma ae_sub_ne_unitUniform_prod (c : ℝ) :
    ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), p.1 - p.2 ≠ c := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = c} :=
    (measurable_fst.sub measurable_snd) (measurableSet_singleton c)
  rw [ae_iff]
  have hnot : {p : ℝ × ℝ | ¬ p.1 - p.2 ≠ c} = {p : ℝ × ℝ | p.1 - p.2 = c} := by
    ext p; simp
  rw [hnot, Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable).mpr
    (Eventually.of_forall fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = c} = {x - c} := by
    ext y
    simp only [mem_preimage, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  dsimp only
  rw [hslice, measure_singleton]
  rfl

/-- **Continuum Order-Isomorphism**: for any almost-everywhere continuum total order `R`,
`R x y ↔ orderLevelFun R x < orderLevelFun R y` holds for
`unitUniformMeasure.prod unitUniformMeasure`-a.e. `(x, y)`. -/
theorem ae_rel_iff_orderLevelFun_lt {R : ℝ → ℝ → Prop} (hR : IsAEContinuumTotalOrder R) :
    ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      R p.1 p.2 ↔ orderLevelFun R p.1 < orderLevelFun R p.2 := by
  let φ := orderLevelFun R
  have hφ_meas : Measurable φ := measurable_orderLevelFun hR.measurableSet
  have hae_ne : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), φ p.1 ≠ φ p.2 := by
    have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ≠ q.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
    have hmap : (unitUniformMeasure.prod unitUniformMeasure).map (Prod.map φ φ) =
        unitUniformMeasure.prod unitUniformMeasure := by
      rw [← Measure.map_prod_map unitUniformMeasure unitUniformMeasure hφ_meas hφ_meas,
        map_orderLevelFun_eq_unitUniformMeasure hR]
    change ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      (Prod.map φ φ p).1 ≠ (Prod.map φ φ p).2
    rw [← ae_map_iff (hφ_meas.prodMap hφ_meas).aemeasurable hmeas, hmap]
    filter_upwards [ae_sub_ne_unitUniform_prod 0] with q hq
    exact sub_ne_zero.mp hq
  have hswap : MeasurePreserving Prod.swap
      (unitUniformMeasure.prod unitUniformMeasure)
      (unitUniformMeasure.prod unitUniformMeasure) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have htrans_xy := ae_prod_trans_left hR
  have htrans_yx : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      ∀ᵐ z ∂unitUniformMeasure, R z p.2 → R p.2 p.1 → R z p.1 :=
    hswap.quasiMeasurePreserving.ae htrans_xy
  filter_upwards [hR.ae_total_asym, hae_ne, htrans_xy, htrans_yx] with p hp_tot hp_ne hxy hyx
  constructor
  · intro hp_R
    have hle_set : {z : ℝ | R z p.1} ≤ᵐ[unitUniformMeasure] {z : ℝ | R z p.2} :=
      hxy.mono fun z hz hzx ↦ hz hzx hp_R
    have hle : φ p.1 ≤ φ p.2 :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_set)
    exact lt_of_le_of_ne hle hp_ne
  · intro hp_lt
    by_contra hp_not
    have hp_rev : R p.2 p.1 := by
      rcases hp_tot with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 hp_not
      · exact h2
    have hle_set : {z : ℝ | R z p.2} ≤ᵐ[unitUniformMeasure] {z : ℝ | R z p.1} :=
      hyx.mono fun z hz hzy ↦ hz hzy hp_rev
    have hle : φ p.2 ≤ φ p.1 :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_set)
    exact hp_lt.not_ge hle

/-- Uniqueness of measure-preserving order realization: if `ψ : ℝ → ℝ` preserves
`unitUniformMeasure` and satisfies `R x y ↔ ψ x < ψ y` for a.e. `(x, y)`, then
`ψ = orderLevelFun R` `unitUniformMeasure`-almost everywhere. -/
theorem ae_eq_orderLevelFun_of_ae_iff {R : ℝ → ℝ → Prop} {ψ : ℝ → ℝ}
    (hψ : MeasurePreserving ψ unitUniformMeasure unitUniformMeasure)
    (hiff : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), R p.1 p.2 ↔ ψ p.1 < ψ p.2) :
    ψ =ᵐ[unitUniformMeasure] orderLevelFun R := by
  have hswap : MeasurePreserving Prod.swap
      (unitUniformMeasure.prod unitUniformMeasure)
      (unitUniformMeasure.prod unitUniformMeasure) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h_yx : ∀ᵐ t ∂unitUniformMeasure, ∀ᵐ x ∂unitUniformMeasure, R x t ↔ ψ x < ψ t :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hiff)
  have hψ_mem : ∀ᵐ t ∂unitUniformMeasure, ψ t ∈ Set.Icc (0 : ℝ) 1 :=
    hψ.quasiMeasurePreserving.ae ae_mem_Icc_unitUniformMeasure
  filter_upwards [h_yx, hψ_mem] with t ht ht_mem
  have hae_set : ({x : ℝ | R x t} : Set ℝ) =ᵐ[unitUniformMeasure] {x : ℝ | ψ x < ψ t} :=
    ht.mono fun _ hx ↦ hx
  rw [orderLevelFun_def, measureReal_congr hae_set]
  have hpre : {x : ℝ | ψ x < ψ t} = ψ ⁻¹' Set.Iio (ψ t) := rfl
  rw [hpre, ← map_measureReal_apply hψ.measurable measurableSet_Iio, hψ.map_eq]
  rw [measureReal_congr (Iio_ae_eq_Iic (μ := unitUniformMeasure) (a := ψ t)),
    measureReal_Iic_unitUniformMeasure_of_mem_Icc ht_mem]

/-- If two relations `R₁, R₂` agree almost everywhere under
`unitUniformMeasure.prod unitUniformMeasure`, then their order level functions agree
`unitUniformMeasure`-almost everywhere. -/
theorem ae_eq_orderLevelFun_of_ae_iff_rel {R₁ R₂ : ℝ → ℝ → Prop}
    (hae : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), R₁ p.1 p.2 ↔ R₂ p.1 p.2) :
    orderLevelFun R₁ =ᵐ[unitUniformMeasure] orderLevelFun R₂ := by
  have hswap : MeasurePreserving Prod.swap
      (unitUniformMeasure.prod unitUniformMeasure)
      (unitUniformMeasure.prod unitUniformMeasure) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hae_yx : ∀ᵐ t ∂unitUniformMeasure, ∀ᵐ x ∂unitUniformMeasure, R₁ x t ↔ R₂ x t :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hae)
  filter_upwards [hae_yx] with t ht
  exact measureReal_congr (ht.mono fun _ hx ↦ hx)

/-- If two relations `R₁, R₂` agree almost everywhere under
`unitUniformMeasure.prod unitUniformMeasure`, then they induce the same graph measure. -/
theorem graphMeasure_orderLevelFun_congr {R₁ R₂ : ℝ → ℝ → Prop}
    (hae : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), R₁ p.1 p.2 ↔ R₂ p.1 p.2) :
    graphMeasure (orderLevelFun R₁) = graphMeasure (orderLevelFun R₂) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_eq_orderLevelFun_of_ae_iff_rel hae] with t ht
  simp [ht]

/-! ### 4. Standard Strict Order Witness and Circular Tournament Counterexample -/

/-- The standard strict order `(· < ·)` on `ℝ` is an almost-everywhere continuum total order. -/
theorem isAEContinuumTotalOrder_lt : IsAEContinuumTotalOrder ((· < ·) : ℝ → ℝ → Prop) := by
  refine ⟨(isOpen_lt continuous_fst continuous_snd).measurableSet, ?_,
    Eventually.of_forall fun _ h1 h2 ↦ h1.trans h2⟩
  filter_upwards [ae_sub_ne_unitUniform_prod 0] with p hp
  rcases lt_trichotomy p.1 p.2 with h | heq | h
  · exact Or.inl ⟨h, h.not_gt⟩
  · exact absurd (sub_eq_zero.mpr heq) hp
  · exact Or.inr ⟨h, h.not_gt⟩

/-- On `[0, 1]`, the order level function of `(· < ·)` is the identity `t ↦ t`. -/
theorem orderLevelFun_lt_eq_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    orderLevelFun (· < ·) t = t := by
  rw [orderLevelFun_def]
  change unitUniformMeasure.real (Set.Iio t) = t
  rw [measureReal_congr (Iio_ae_eq_Iic (μ := unitUniformMeasure) (a := t)),
    measureReal_Iic_unitUniformMeasure_of_mem_Icc ht]

/-- The graph measure of `orderLevelFun (· < ·)` is `Permuton.id.toMeasure`. -/
theorem graphMeasure_orderLevelFun_lt_eq_id :
    graphMeasure (orderLevelFun (· < ·)) = Permuton.id.toMeasure := by
  rw [graphMeasure_def, Permuton.id_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
  rw [orderLevelFun_lt_eq_on_Icc ht]

/-- Applying `Permuton.ofOrderRel` to `(· < ·)` recovers `Permuton.id`. -/
@[simp]
theorem Permuton.ofOrderRel_lt :
    Permuton.ofOrderRel (· < ·) isAEContinuumTotalOrder_lt = Permuton.id :=
  Permuton.ext graphMeasure_orderLevelFun_lt_eq_id

/-- Circular rock-paper-scissors tournament relation on `[0, 1]`: `x` precedes `y` when
`0 < y - x < 1 / 2` or `1 / 2 < x - y`. -/
def rpsRel (x y : ℝ) : Prop :=
  (x < y ∧ y - x < 1 / 2) ∨ (y < x ∧ 1 / 2 < x - y)

/-- Definitional unfolding of `rpsRel`. -/
theorem rpsRel_def (x y : ℝ) :
    rpsRel x y ↔ (x < y ∧ y - x < 1 / 2) ∨ (y < x ∧ 1 / 2 < x - y) := Iff.rfl

/-- `rpsRel` is Borel measurable on `ℝ × ℝ`. -/
theorem measurableSet_rpsRel : MeasurableSet {p : ℝ × ℝ | rpsRel p.1 p.2} := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 < 1 / 2} :=
    (isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)
  have h2 : IsOpen {p : ℝ × ℝ | p.2 < p.1 ∧ 1 / 2 < p.1 - p.2} :=
    (isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))
  exact (h1.union h2).measurableSet

/-- `rpsRel` satisfies the almost-everywhere asymmetry and totality condition. -/
theorem ae_total_asym_rpsRel :
    ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      (rpsRel p.1 p.2 ∧ ¬ rpsRel p.2 p.1) ∨ (rpsRel p.2 p.1 ∧ ¬ rpsRel p.1 p.2) := by
  filter_upwards [ae_sub_ne_unitUniform_prod 0, ae_sub_ne_unitUniform_prod (1 / 2),
    ae_sub_ne_unitUniform_prod (-(1 / 2))] with p h0 hpos hneg
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · rcases lt_trichotomy (p.2 - p.1) (1 / 2) with hdiff | hhalf | hdiff
    · exact Or.inl ⟨Or.inl ⟨hlt, hdiff⟩, fun hr ↦ by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact absurd (by linarith) hneg
    · exact Or.inr ⟨Or.inr ⟨hlt, hdiff⟩, fun hr ↦ by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  · exact absurd (sub_eq_zero.mpr heq) h0
  · rcases lt_trichotomy (p.1 - p.2) (1 / 2) with hdiff | hhalf | hdiff
    · exact Or.inr ⟨Or.inl ⟨hgt, hdiff⟩, fun hr ↦ by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact absurd hhalf hpos
    · exact Or.inl ⟨Or.inr ⟨hgt, hdiff⟩, fun hr ↦ by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩

/-- For every `t ∈ [0, 1]`, the rock-paper-scissors level function equals `1 / 2`. -/
theorem orderLevelFun_rpsRel_eq_half {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    orderLevelFun rpsRel t = 1 / 2 := by
  have hm_slice : MeasurableSet {x : ℝ | rpsRel x t} :=
    measurableSet_rpsRel.preimage (measurable_id.prodMk (measurable_const (a := t)))
  rw [orderLevelFun_def, unitUniformMeasure_eq_Ioo, measureReal_def,
    Measure.restrict_apply hm_slice]
  rcases le_or_gt t (1 / 2) with ht_half | ht_half
  · have hinter : {x : ℝ | rpsRel x t} ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo 0 t ∪ Set.Ioo (t + 1 / 2) 1 := by
      ext x
      simp only [mem_inter_iff, Set.mem_ofPred_eq, rpsRel_def, mem_Ioo, mem_union]
      constructor
      · rintro ⟨⟨h1, _⟩ | ⟨h1, h2⟩, hx0, hx1⟩
        · exact Or.inl ⟨hx0, h1⟩
        · exact Or.inr ⟨by linarith, hx1⟩
      · rintro (⟨hx0, hxt⟩ | ⟨hxt, hx1⟩)
        · exact ⟨Or.inl ⟨hxt, by linarith [ht.1]⟩, hx0, hxt.trans_le ht.2⟩
        · exact ⟨Or.inr ⟨by linarith, by linarith⟩, by linarith [ht.1], hx1⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) t) (Set.Ioo (t + 1 / 2) 1) :=
      Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨hx2, _⟩ ↦ by linarith
    rw [hinter, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  · have hinter : {x : ℝ | rpsRel x t} ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1 / 2) t := by
      ext x
      simp only [mem_inter_iff, Set.mem_ofPred_eq, rpsRel_def, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _, hx1⟩
        · exact ⟨by linarith, h1⟩
        · linarith
      · rintro ⟨hx1, hx2⟩
        exact ⟨Or.inl ⟨hx2, by linarith⟩, by linarith, hx2.trans_le ht.2⟩
    rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring

/-- The pushforward of `unitUniformMeasure` by `orderLevelFun rpsRel` is the Dirac mass at
`1 / 2`. -/
theorem map_orderLevelFun_rpsRel_eq_dirac :
    unitUniformMeasure.map (orderLevelFun rpsRel) = Measure.dirac (1 / 2 : ℝ) := by
  have hae : orderLevelFun rpsRel =ᵐ[unitUniformMeasure] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
    exact orderLevelFun_rpsRel_eq_half ht
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- The graph measure of `orderLevelFun rpsRel` is NOT a permuton. -/
theorem not_isPermuton_graphMeasure_orderLevelFun_rpsRel :
    ¬ IsPermuton (graphMeasure (orderLevelFun rpsRel)) := by
  intro hperm
  have hmap :=
    (isPermuton_graphMeasure_iff (measurable_orderLevelFun measurableSet_rpsRel)).mp hperm
  rw [map_orderLevelFun_rpsRel_eq_dirac] at hmap
  have hsing := congrArg (fun μ : Measure ℝ ↦ μ {(1 / 2 : ℝ)}) hmap
  simp only [Measure.dirac_apply_of_mem (mem_singleton _), measure_singleton] at hsing
  exact one_ne_zero hsing

/-- Consequently, `rpsRel` fails to be an almost-everywhere continuum total order (confirming
that transitivity cannot be dropped from `IsAEContinuumTotalOrder`). -/
theorem not_isAEContinuumTotalOrder_rpsRel : ¬ IsAEContinuumTotalOrder rpsRel :=
  fun h ↦
    not_isPermuton_graphMeasure_orderLevelFun_rpsRel (isPermuton_graphMeasure_orderLevelFun h)

end ProbabilityTheory
