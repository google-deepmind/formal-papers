module

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Galton–Watson Product Tree Measures, Second-Moment Survival, and Bounded-Offspring Tail Bounds

Constructs Galton–Watson product probability measures on `List ℕ → ℕ` via
`MeasureTheory.Measure.infinitePi`, bridges them to `PaperLib.Probability.BranchingProcess`,
and proves the second-moment survival lower bound and bounded-offspring exponential Chernoff tails.

## Main declarations

- `ProbabilityTheory.gwTreeMeasure`, `ProbabilityTheory.gwTwoStageTreeMeasure`,
  `ProbabilityTheory.gwTwoStageTreeMeasure_self`, `ProbabilityTheory.iIndepFun_eval_gwTreeMeasure`,
  `ProbabilityTheory.measurePreserving_ulamHarrisShift_gwTreeMeasure`,
  `ProbabilityTheory.gwTreeMeasure_map_truncOffspringConfig`,
  `ProbabilityTheory.gwTreeMeasure_map_shiftOffspringConfig`.
- `ProbabilityTheory.gwTwoStageTreeMeasure_map_root_shift`,
  `ProbabilityTheory.gwTreeMeasure_map_ulamHarrisGenSize`,
  `ProbabilityTheory.gwTreeMeasure_real_hasInfiniteUlamHarrisRay`,
  `ProbabilityTheory.gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay`.
- `ProbabilityTheory.variance_gwDescendantMeasure_succ`,
  `ProbabilityTheory.offspringMean_sq_le_integral_sq_mul_measureReal_Ici_one`,
  `ProbabilityTheory.gwSurvivalProb_ge_second_moment`.
- `ProbabilityTheory.integral_exp_mul_gwDescendantMeasure_le`,
  `ProbabilityTheory.gwTransitionMeasure_real_ge_le_exp`,
  `ProbabilityTheory.gwTreeMeasure_real_ulamHarrisGenSize_ge_le_exp`,
  `ProbabilityTheory.gwTreeMeasure_real_ulamHarrisBallSize_ge_le_exp`.

## References

* Ivan Kryven, Rik Versendaal, *Giant component in the configuration model under geometric
  constraints*, arXiv:2108.04112 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Galton–Watson product tree measures, coordinates, shifts, and couplings -/

section TreeMeasureBasics

private lemma isProbabilityMeasure_twoStageBranch (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (u : List ℕ) : IsProbabilityMeasure (if u = [] then μ₀ else μ) := by
  split_ifs <;> infer_instance

/-- Homogeneous Galton–Watson product measure $\bigotimes_u \mu$ on `List ℕ → ℕ`. -/
def gwTreeMeasure (μ : Measure ℕ) : Measure (List ℕ → ℕ) := Measure.infinitePi (fun _ : List ℕ ↦ μ)

theorem gwTreeMeasure_def (μ : Measure ℕ) :
    gwTreeMeasure μ = Measure.infinitePi (fun _ : List ℕ ↦ μ) := rfl

/-- Two-stage Galton–Watson product measure assigning $\mu_0$ at `[]` and $\mu$ at $u \ne []$. -/
def gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ) : Measure (List ℕ → ℕ) :=
  Measure.infinitePi (fun u : List ℕ ↦ if u = [] then μ₀ else μ)

theorem gwTwoStageTreeMeasure_def (μ₀ μ : Measure ℕ) :
    gwTwoStageTreeMeasure μ₀ μ = Measure.infinitePi (fun u : List ℕ ↦ if u = [] then μ₀ else μ) :=
  rfl

instance instIsProbabilityMeasureGwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gwTreeMeasure μ) := by rw [gwTreeMeasure_def]; infer_instance

instance instIsProbabilityMeasureGwTwoStageTreeMeasure (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gwTwoStageTreeMeasure μ₀ μ) := by
  have := isProbabilityMeasure_twoStageBranch μ₀ μ; rw [gwTwoStageTreeMeasure_def]; infer_instance

@[simp, grind =]
theorem gwTwoStageTreeMeasure_self (μ : Measure ℕ) :
    gwTwoStageTreeMeasure μ μ = gwTreeMeasure μ := by simp [gwTwoStageTreeMeasure, gwTreeMeasure]

/-- Coordinate evaluation $\omega \mapsto \omega(u)$ preserves `ProbabilityTheory.gwTreeMeasure`. -/
theorem measurePreserving_eval_gwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (u : List ℕ) : MeasurePreserving (fun ω : List ℕ → ℕ ↦ ω u) (gwTreeMeasure μ) μ :=
  measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ μ) u

@[simp]
theorem gwTreeMeasure_map_eval (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : List ℕ) :
    (gwTreeMeasure μ).map (fun ω : List ℕ → ℕ ↦ ω u) = μ :=
  (measurePreserving_eval_gwTreeMeasure μ u).map_eq

/-- Coordinate evaluation under `ProbabilityTheory.gwTwoStageTreeMeasure`. -/
theorem measurePreserving_eval_gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (u : List ℕ) :
    MeasurePreserving (fun ω : List ℕ → ℕ ↦ ω u) (gwTwoStageTreeMeasure μ₀ μ)
      (if u = [] then μ₀ else μ) := by
  have := isProbabilityMeasure_twoStageBranch μ₀ μ
  exact measurePreserving_eval_infinitePi (fun w : List ℕ ↦ if w = [] then μ₀ else μ) u

/-- Root evaluation pushes `ProbabilityTheory.gwTwoStageTreeMeasure` $\mu_0\;\mu$ onto $\mu_0$. -/
theorem measurePreserving_eval_gwTwoStageTreeMeasure_nil (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ω : List ℕ → ℕ ↦ ω []) (gwTwoStageTreeMeasure μ₀ μ) μ₀ := by
  simpa using measurePreserving_eval_gwTwoStageTreeMeasure μ₀ μ []

/-- Non-root evaluation pushes `ProbabilityTheory.gwTwoStageTreeMeasure` $\mu_0\;\mu$ onto $\mu$. -/
theorem measurePreserving_eval_gwTwoStageTreeMeasure_of_ne_nil (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] {u : List ℕ} (hu : u ≠ []) :
    MeasurePreserving (fun ω : List ℕ → ℕ ↦ ω u) (gwTwoStageTreeMeasure μ₀ μ) μ := by
  simpa [hu] using measurePreserving_eval_gwTwoStageTreeMeasure μ₀ μ u

@[simp]
theorem gwTwoStageTreeMeasure_map_eval_nil (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] :
    (gwTwoStageTreeMeasure μ₀ μ).map (fun ω : List ℕ → ℕ ↦ ω []) = μ₀ :=
  (measurePreserving_eval_gwTwoStageTreeMeasure_nil μ₀ μ).map_eq

@[simp]
theorem gwTwoStageTreeMeasure_map_eval_of_ne_nil (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] {u : List ℕ} (hu : u ≠ []) :
    (gwTwoStageTreeMeasure μ₀ μ).map (fun ω : List ℕ → ℕ ↦ ω u) = μ :=
  (measurePreserving_eval_gwTwoStageTreeMeasure_of_ne_nil μ₀ μ hu).map_eq

/-- Coordinate evaluations are mutually independent under `ProbabilityTheory.gwTreeMeasure`. -/
theorem iIndepFun_eval_gwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    iIndepFun (fun u (ω : List ℕ → ℕ) ↦ ω u) (gwTreeMeasure μ) :=
  iIndepFun_infinitePi (P := fun _ : List ℕ ↦ μ) (X := fun _ k ↦ k) (fun _ ↦ measurable_id)

/-- Coordinate evaluations are independent under `ProbabilityTheory.gwTwoStageTreeMeasure`. -/
theorem iIndepFun_eval_gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] :
    iIndepFun (fun u (ω : List ℕ → ℕ) ↦ ω u) (gwTwoStageTreeMeasure μ₀ μ) := by
  have := isProbabilityMeasure_twoStageBranch μ₀ μ
  exact iIndepFun_infinitePi (P := fun w : List ℕ ↦ if w = [] then μ₀ else μ)
    (X := fun _ k ↦ k) (fun _ ↦ measurable_id)

/-- Subtree shift invariance of `ProbabilityTheory.gwTreeMeasure`. -/
theorem measurePreserving_ulamHarrisShift_gwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (v : List ℕ) :
    MeasurePreserving (ulamHarrisShift v) (gwTreeMeasure μ) (gwTreeMeasure μ) where
  measurable := measurable_ulamHarrisShift v
  map_eq := by
    rw [show ulamHarrisShift v = fun ω u ↦ ω (v ++ u) from rfl, gwTreeMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ μ)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

@[simp, grind =]
theorem gwTreeMeasure_map_ulamHarrisShift (μ : Measure ℕ) [IsProbabilityMeasure μ] (v : List ℕ) :
    (gwTreeMeasure μ).map (ulamHarrisShift v) = gwTreeMeasure μ :=
  (measurePreserving_ulamHarrisShift_gwTreeMeasure μ v).map_eq

/-- For $v \ne []$, `ProbabilityTheory.ulamHarrisShift` $v$ pushes $\mathrm{GW}(\mu_0, \mu)$ onto
$\mathrm{GW}(\mu)$. -/
theorem measurePreserving_ulamHarrisShift_gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] {v : List ℕ} (hv : v ≠ []) :
    MeasurePreserving (ulamHarrisShift v) (gwTwoStageTreeMeasure μ₀ μ) (gwTreeMeasure μ) where
  measurable := measurable_ulamHarrisShift v
  map_eq := by
    have := isProbabilityMeasure_twoStageBranch μ₀ μ
    have hne : ∀ u : List ℕ, v ++ u ≠ [] := fun u h ↦ hv (List.append_eq_nil_iff.mp h).1
    rw [show ulamHarrisShift v = fun ω u ↦ ω (v ++ u) from rfl, gwTwoStageTreeMeasure_def,
      gwTreeMeasure_def]
    simpa [hne] using Measure.map_infinitePi_infinitePi_of_inj
      (P := fun w : List ℕ ↦ if w = [] then μ₀ else μ) (f := fun u ↦ v ++ u)
      (fun _ _ h ↦ List.append_cancel_left h)

@[simp, grind =]
theorem gwTwoStageTreeMeasure_map_ulamHarrisShift (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] {v : List ℕ} (hv : v ≠ []) :
    (gwTwoStageTreeMeasure μ₀ μ).map (ulamHarrisShift v) = gwTreeMeasure μ :=
  (measurePreserving_ulamHarrisShift_gwTwoStageTreeMeasure μ₀ μ hv).map_eq

@[fun_prop]
theorem measurable_truncOffspringConfig (t : ℕ) : Measurable (truncOffspringConfig t) :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_of_countable (fun k : ℕ ↦ if k ≤ t then k else 0)).comp (measurable_pi_apply u)

@[fun_prop]
theorem measurable_shiftOffspringConfig (m : ℕ) : Measurable (shiftOffspringConfig m) :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_of_countable (fun k : ℕ ↦ k + m)).comp (measurable_pi_apply u)

/-- Pushforward of `ProbabilityTheory.gwTreeMeasure` under `truncOffspringConfig`. -/
@[simp, grind =]
theorem gwTreeMeasure_map_truncOffspringConfig (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : ℕ) :
    (gwTreeMeasure μ).map (truncOffspringConfig t) =
      gwTreeMeasure (μ.map (fun k ↦ if k ≤ t then k else 0)) :=
  Measure.infinitePi_map_pi (fun _ : List ℕ ↦ μ)
    (f := fun _ k ↦ if k ≤ t then k else 0) (fun _ ↦ measurable_of_countable _)

/-- Pushforward of `ProbabilityTheory.gwTreeMeasure` under `shiftOffspringConfig`. -/
@[simp, grind =]
theorem gwTreeMeasure_map_shiftOffspringConfig (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℕ) :
    (gwTreeMeasure μ).map (shiftOffspringConfig m) = gwTreeMeasure (μ.map (· + m)) :=
  Measure.infinitePi_map_pi (fun _ : List ℕ ↦ μ)
    (f := fun _ k ↦ k + m) (fun _ ↦ measurable_of_countable _)

end TreeMeasureBasics

/-! ### 2. Root–subtree disintegration, generation-size bridge, and survival bridge -/

section DisintegrationAndBridges

private def rootSubtreeCons (p : ℕ × (ℕ → List ℕ → ℕ)) : List ℕ → ℕ
  | [] => p.1 | i :: u => p.2 i u

private lemma measurable_rootSubtreeCons : Measurable rootSubtreeCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_rootSubtreeCons_prod_infinitePi (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] :
    (μ₀.prod (Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ))).map rootSubtreeCons =
      gwTwoStageTreeMeasure μ₀ μ := by
  have := isProbabilityMeasure_twoStageBranch μ₀ μ
  rw [gwTwoStageTreeMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set ℕ := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    rintro ⟨w, ⟨hw, hh⟩, rfl⟩
    cases w with
    | nil => simp at hh
    | cons j v => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : rootSubtreeCons ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, rootSubtreeCons] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_rootSubtreeCons
      (MeasurableSet.pi s.countable_toSet fun u hu ↦ ht u hu),
    hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ ↦ MeasurableSet.pi (J i).countable_toSet
      fun u hu ↦ ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu)),
    gwTreeMeasure_def, Finset.prod_congr rfl fun i _ ↦
      Measure.infinitePi_pi (fun _ : List ℕ ↦ μ)
        fun u hu ↦ ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, μ (t (i :: u))) = ∏ w ∈ sC, (if w = [] then μ₀ else μ) (t w) by
    rw [hU, Finset.prod_biUnion hD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp]
  by_cases h0 : [] ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ (if w = [] then μ₀ else μ) (t w)) h0
  · simp [S₀, h0, sC]

/-- Root–subtree disintegration of `ProbabilityTheory.gwTwoStageTreeMeasure`:
$(\omega([]), (\theta_{[i]} \omega)_i) \sim \mu_0 \otimes \bigotimes_i \mathrm{GW}(\mu)$. -/
theorem gwTwoStageTreeMeasure_map_root_shift (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] :
    (gwTwoStageTreeMeasure μ₀ μ).map (fun ω ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) =
      μ₀.prod (Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ)) := by
  have hm : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  rw [← map_rootSubtreeCons_prod_infinitePi μ₀ μ, Measure.map_map hm measurable_rootSubtreeCons,
    show (fun ω : List ℕ → ℕ ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) ∘ rootSubtreeCons = id
      from funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl), Measure.map_id]

/-- Root–subtree disintegration of `ProbabilityTheory.gwTreeMeasure`. -/
theorem gwTreeMeasure_map_root_shift (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwTreeMeasure μ).map (fun ω ↦ (ω [], fun i : ℕ ↦ ulamHarrisShift [i] ω)) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ)) := by
  simpa using gwTwoStageTreeMeasure_map_root_shift μ μ

private lemma gwTwoStageTreeMeasure_map_ulamHarrisGenSize_succ_aux (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (n : ℕ) :
    (gwTwoStageTreeMeasure μ₀ μ).map (fun ω ↦ ulamHarrisGenSize ω (n + 1)) =
      compoundRandomSumMeasure μ₀ ((gwTreeMeasure μ).map (fun ω ↦ ulamHarrisGenSize ω n)) := by
  have h1 : Measurable (fun ω : List ℕ → ℕ ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  have h2 : Measurable (fun (g : ℕ → List ℕ → ℕ) (i : ℕ) ↦ ulamHarrisGenSize (g i) n) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_ulamHarrisGenSize n).comp (measurable_pi_apply i)
  have h3 : Measurable (fun z : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun k ↦
      Finset.measurable_sum (Finset.range k) fun i _ ↦ measurable_pi_apply i
  rw [show (fun ω ↦ ulamHarrisGenSize ω (n + 1)) = (fun z : ℕ × (ℕ → ℕ) ↦
      ∑ i ∈ Finset.range z.1, z.2 i) ∘ (Prod.map id (fun g i ↦ ulamHarrisGenSize (g i) n) ∘
        fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)) from
      funext fun ω ↦ ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift ω n,
    ← Measure.map_map h3 ((measurable_id.prodMap h2).comp h1),
    ← Measure.map_map (measurable_id.prodMap h2) h1, gwTwoStageTreeMeasure_map_root_shift μ₀ μ,
    ← Measure.map_prod_map μ₀ _ measurable_id h2, Measure.map_id,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ gwTreeMeasure μ)
      (f := fun _ ω ↦ ulamHarrisGenSize ω n) (fun _ ↦ measurable_ulamHarrisGenSize n),
    Measure.map_sum_range_prod_infinitePi, compoundRandomSumMeasure_def]

/-- Generation-size bridge: `ulamHarrisGenSize · n` under `gwTreeMeasure μ` has law
`gwDescendantMeasure μ n`. -/
theorem gwTreeMeasure_map_ulamHarrisGenSize (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (gwTreeMeasure μ).map (fun ω ↦ ulamHarrisGenSize ω n) = gwDescendantMeasure μ n := by
  induction n with
  | zero => simp [ulamHarrisGenSize_zero, Measure.map_const, gwDescendantMeasure_zero]
  | succ n ih =>
    have h := gwTwoStageTreeMeasure_map_ulamHarrisGenSize_succ_aux μ μ n
    rwa [gwTwoStageTreeMeasure_self, ih,
      ← gwDescendantMeasure_succ_eq_compoundRandomSumMeasure_left μ n] at h

/-- Two-stage generation-size bridge for `ProbabilityTheory.gwTwoStageTreeMeasure`. -/
theorem gwTwoStageTreeMeasure_map_ulamHarrisGenSize_succ (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (n : ℕ) :
    (gwTwoStageTreeMeasure μ₀ μ).map (fun ω ↦ ulamHarrisGenSize ω (n + 1)) =
      compoundRandomSumMeasure μ₀ (gwDescendantMeasure μ n) := by
  rw [gwTwoStageTreeMeasure_map_ulamHarrisGenSize_succ_aux μ₀ μ n,
    gwTreeMeasure_map_ulamHarrisGenSize μ n]

private lemma tendsto_measureReal_ulamHarrisGenSize_pos (P : Measure (List ℕ → ℕ))
    [IsProbabilityMeasure P] :
    Tendsto (fun n : ℕ ↦ P.real {ω | 0 < ulamHarrisGenSize ω n}) atTop
      (𝓝 (P.real {ω | HasInfiniteUlamHarrisRay ω})) := by
  have hzero : ∀ {ω : List ℕ → ℕ} {m n : ℕ},
      ulamHarrisGenSize ω m = 0 → m ≤ n → ulamHarrisGenSize ω n = 0 := fun hm hmn ↦ by
    induction hmn with
    | refl => exact hm
    | @step k _ ih =>
      rw [Nat.succ_eq_add_one, ulamHarrisGenSize_succ_eq_sum]
      rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at ih; simp [ih]
  have hEq : {ω : List ℕ → ℕ | HasInfiniteUlamHarrisRay ω} =
      ⋂ n : ℕ, {ω : List ℕ → ℕ | 0 < ulamHarrisGenSize ω n} := by
    ext ω; rw [mem_ofPred, mem_iInter]
    exact hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos ω
  have hAnti : Antitone (fun n : ℕ ↦ {ω : List ℕ → ℕ | 0 < ulamHarrisGenSize ω n}) :=
    fun _ _ hmn _ hω ↦ by
      by_contra hnot
      exact (Nat.ne_of_gt hω) (hzero (Nat.eq_zero_of_not_pos hnot) hmn)
  have ht := tendsto_measure_iInter_atTop
    (s := fun n : ℕ ↦ {ω : List ℕ → ℕ | 0 < ulamHarrisGenSize ω n})
    (fun n ↦ ((measurable_ulamHarrisGenSize n) measurableSet_Ioi).nullMeasurableSet)
    hAnti ⟨0, measure_ne_top P _⟩
  rw [← hEq] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht

private lemma measureReal_ulamHarrisGenSize_pos_eq (P : Measure (List ℕ → ℕ)) (n : ℕ) :
    P.real {ω | 0 < ulamHarrisGenSize ω n} =
      (P.map (fun ω ↦ ulamHarrisGenSize ω n)).real (Ici 1) := by
  rw [Measure.real, Measure.real,
    show {ω : List ℕ → ℕ | 0 < ulamHarrisGenSize ω n} =
      (fun ω ↦ ulamHarrisGenSize ω n) ⁻¹' Ici 1 by ext ω; simp; omega,
    ← Measure.map_apply (measurable_ulamHarrisGenSize n) measurableSet_Ici]

/-- Infinite-ray survival probability bridge for `ProbabilityTheory.gwTreeMeasure`. -/
theorem gwTreeMeasure_real_hasInfiniteUlamHarrisRay (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwTreeMeasure μ).real {ω | HasInfiniteUlamHarrisRay ω} = gwSurvivalProb μ := by
  have ht := tendsto_measureReal_ulamHarrisGenSize_pos (gwTreeMeasure μ)
  simp_rw [measureReal_ulamHarrisGenSize_pos_eq, gwTreeMeasure_map_ulamHarrisGenSize μ,
    ← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one μ] at ht
  rw [gwSurvivalProb_def]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.sub (tendsto_iterate_pgf_zero μ))

/-- Two-stage infinite-ray survival probability: $1 - G_{\mu_0}(q_{\mathrm{ext}}(\mu))$. -/
theorem gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    (gwTwoStageTreeMeasure μ₀ μ).real {ω | HasInfiniteUlamHarrisRay ω} =
      1 - TauCeti.Probability.pgf id μ₀ (gwExtinctionProb μ) := by
  have hcompl : ({0} : Set ℕ)ᶜ = Ici 1 := by ext k; simp; omega
  have hmem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hstep : ∀ n : ℕ, (gwTwoStageTreeMeasure μ₀ μ).real {ω | 0 < ulamHarrisGenSize ω (n + 1)} =
      1 - TauCeti.Probability.pgf id μ₀ ((TauCeti.Probability.pgf id μ)^[n] 0) := fun n ↦ by
    rw [measureReal_ulamHarrisGenSize_pos_eq, gwTwoStageTreeMeasure_map_ulamHarrisGenSize_succ,
      ← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0),
      ← TauCeti.Probability.pgf_zero, pgf_compoundRandomSumMeasure μ₀ _ hmem,
      pgf_gwDescendantMeasure μ n hmem]
  have ht := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_measureReal_ulamHarrisGenSize_pos (gwTwoStageTreeMeasure μ₀ μ))
  simp_rw [hstep] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.sub (((TauCeti.Probability.continuousOn_pgf μ₀)
    (gwExtinctionProb μ) (Icc_subset_Icc (by norm_num) le_rfl (gwExtinctionProb_mem_Icc μ))
    ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iterate_pgf_zero μ) (Eventually.of_forall fun n ↦
        Icc_subset_Icc (by norm_num) le_rfl (iterate_pgf_zero_mem_Icc μ n)))))

end DisintegrationAndBridges

/-! ### 3. Second-moment recursion and Paley–Zygmund survival lower bound -/

section SecondMomentSurvival

private lemma integrable_natCast_of_integrable_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

private lemma integral_sub_mean_sq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ =
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - (offspringMean μ) ^ 2 := by
  have hlin : Integrable (fun k : ℕ ↦ 2 * offspringMean μ * (k : ℝ)) μ :=
    (integrable_natCast_of_integrable_sq h2).const_mul _
  have hsub : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * offspringMean μ * (k : ℝ)) μ := h2.sub hlin
  rw [show (fun k : ℕ ↦ ((k : ℝ) - offspringMean μ) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * offspringMean μ * (k : ℝ) + (offspringMean μ) ^ 2 from
        funext fun k ↦ by ring,
    integral_add hsub (integrable_const _), integral_sub h2 hlin, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← offspringMean_def]; ring

private lemma memLp_two_map_natCast (μ : Measure ℕ) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    MemLp id 2 (μ.map (Nat.castAddMonoidHom ℝ)) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    ((integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable).mpr h2)

/-- Closure of finite second moment under additive convolution powers on `ℕ`. -/
theorem integrable_sq_convolutionPower (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (μ.convolutionPower r) := by
  have hf : Measurable (Nat.castAddMonoidHom ℝ) := measurable_of_countable _
  have hpow := Measure.memLp_id_convolutionPower (memLp_two_map_natCast μ h2) r
  rw [← Measure.map_convolutionPower μ _ hf r] at hpow
  exact (integrable_map_measure (by fun_prop) hf.aemeasurable).mp
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hpow)

/-- Second moment of an $r$-fold additive convolution power on $\mathbb{N}$:
$\int k^2\,\mathrm{d}\mu^{\ast r}(k) = r\,\sigma^2(\mu) + (r\,m(\mu))^2$. -/
theorem integral_sq_convolutionPower (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (r : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.convolutionPower r =
      (r : ℝ) * (∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ) +
        ((r : ℝ) * offspringMean μ) ^ 2 := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_integrable_sq h2⟩
  let f : ℕ →+ ℝ := Nat.castAddMonoidHom ℝ
  have hf : Measurable f := measurable_of_countable f
  have hmem := memLp_two_map_natCast μ h2
  have hvar : variance id ((μ.map f).convolutionPower r) = (r : ℝ) * variance id (μ.map f) := by
    simpa [covariance_self aemeasurable_id] using Measure.covariance_convolutionPower (μ.map f)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) hmem hmem r
  rw [variance_eq_sub (Measure.memLp_id_convolutionPower hmem r), variance_eq_sub hmem,
    ← Measure.map_convolutionPower μ f hf r, integral_map hf.aemeasurable (by fun_prop),
    integral_map hf.aemeasurable (by fun_prop), integral_map hf.aemeasurable (by fun_prop),
    integral_map hf.aemeasurable (by fun_prop)] at hvar
  have h1 : (∫ k : ℕ, id (f k) ∂μ.convolutionPower r) = (r : ℝ) * offspringMean μ := by
    simpa [offspringMean_def, f] using offspringMean_convolutionPower μ r
  have h2' := integral_sub_mean_sq μ h2
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.convolutionPower r) -
      (∫ k : ℕ, id (f k) ∂μ.convolutionPower r) ^ 2 =
      (r : ℝ) * ((∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) - (offspringMean μ) ^ 2) at hvar
  rw [h1, ← h2'] at hvar; linarith

/-- Closure of finite second moment under `ProbabilityTheory.compoundRandomSumMeasure`. -/
theorem integrable_sq_compoundRandomSumMeasure (ν μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν)
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (compoundRandomSumMeasure ν μ) := by
  rw [compoundRandomSumMeasure_def, Measure.integrable_bind_iff
    (measurable_of_countable _).aemeasurable (by fun_prop)]
  refine ⟨Eventually.of_forall fun r ↦ integrable_sq_convolutionPower μ hμ2 r, ?_⟩
  have hnorm : (fun r : ℕ ↦ ∫ k : ℕ, ‖(k : ℝ) ^ 2‖ ∂μ.convolutionPower r) =
      fun r : ℕ ↦ (r : ℝ) * (∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ) +
        (r : ℝ) ^ 2 * (offspringMean μ) ^ 2 := funext fun r ↦ by
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), integral_sq_convolutionPower μ hμ2 r]; ring
  rw [hnorm]; exact ((integrable_natCast_of_integrable_sq hν2).mul_const _).add (hν2.mul_const _)

/-- Blackwell–Girshick second-moment identity for `ProbabilityTheory.compoundRandomSumMeasure`. -/
theorem integral_sq_compoundRandomSumMeasure (ν μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν)
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂compoundRandomSumMeasure ν μ =
      offspringMean ν * (∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ) +
        (∫ k : ℕ, (k : ℝ) ^ 2 ∂ν) * (offspringMean μ) ^ 2 := by
  rw [compoundRandomSumMeasure_def, Measure.integral_bind (measurable_of_countable _).aemeasurable
    (integrable_sq_compoundRandomSumMeasure ν μ hν2 hμ2)]
  simp_rw [integral_sq_convolutionPower μ hμ2, mul_pow]
  rw [integral_add ((integrable_natCast_of_integrable_sq hν2).mul_const _) (hν2.mul_const _),
    integral_mul_const, integral_mul_const, ← offspringMean_def]

/-- Closure of finite second moment under `ProbabilityTheory.gwDescendantMeasure`. -/
theorem integrable_sq_gwDescendantMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (gwDescendantMeasure μ n) := by
  induction n with
  | zero => rw [gwDescendantMeasure_zero]; exact integrable_dirac (by simp)
  | succ n ih =>
    rw [gwDescendantMeasure_succ]; exact integrable_sq_compoundRandomSumMeasure _ μ ih h2

/-- Galton–Watson one-step variance recursion for `ProbabilityTheory.gwDescendantMeasure`. -/
theorem variance_gwDescendantMeasure_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (n : ℕ) :
    ∫ k : ℕ, ((k : ℝ) - (offspringMean μ) ^ (n + 1)) ^ 2 ∂gwDescendantMeasure μ (n + 1) =
      (offspringMean μ) ^ n * (∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ) +
        (offspringMean μ) ^ 2 *
          (∫ k : ℕ, ((k : ℝ) - (offspringMean μ) ^ n) ^ 2 ∂gwDescendantMeasure μ n) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_integrable_sq h2⟩
  have h2n := integrable_sq_gwDescendantMeasure μ h2 n
  have hmn := offspringMean_gwDescendantMeasure μ n
  have hms := offspringMean_gwDescendantMeasure μ (n + 1)
  rw [← hmn, ← hms, integral_sub_mean_sq _ (integrable_sq_gwDescendantMeasure μ h2 (n + 1)),
    integral_sub_mean_sq _ h2n, hmn, hms, gwDescendantMeasure_succ,
    integral_sq_compoundRandomSumMeasure _ μ h2n h2, hmn]; ring

private lemma integral_sq_gwDescendantMeasure_div_pow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (hm : 0 < offspringMean μ) (n : ℕ) :
    (∫ k : ℕ, (k : ℝ) ^ 2 ∂gwDescendantMeasure μ n) / (offspringMean μ) ^ (2 * n) =
      1 + (∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ) / (offspringMean μ) ^ 2 *
        ∑ j ∈ Finset.range n, ((offspringMean μ)⁻¹) ^ j := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_integrable_sq h2⟩
  set m := offspringMean μ; set v := ∫ k : ℕ, ((k : ℝ) - m) ^ 2 ∂μ
  induction n with
  | zero => simp [gwDescendantMeasure_zero]
  | succ n ih =>
    rw [gwDescendantMeasure_succ,
      integral_sq_compoundRandomSumMeasure _ μ (integrable_sq_gwDescendantMeasure μ h2 n) h2,
      offspringMean_gwDescendantMeasure μ n, Finset.sum_range_succ,
      show m ^ (2 * (n + 1)) = m ^ (2 * n) * m ^ 2 by rw [Nat.mul_add, pow_add],
      add_div, mul_div_mul_right _ _ (pow_ne_zero 2 hm.ne'), ih,
      show m ^ n * v / (m ^ (2 * n) * m ^ 2) = v / m ^ 2 * (m⁻¹) ^ n by
        rw [inv_pow, two_mul, pow_add]; field_simp [hm.ne']]; ring

/-- **Paley–Zygmund inequality** on $\mathbb{N}$:
$m(\nu)^2 \le \left(\int k^2\,\mathrm{d}\nu(k)\right) \nu_{\mathbb{R}}(\mathbb{N}_{\ge 1})$. -/
theorem offspringMean_sq_le_integral_sq_mul_measureReal_Ici_one (ν : Measure ℕ) [IsFiniteMeasure ν]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    (offspringMean ν) ^ 2 ≤ (∫ k : ℕ, (k : ℝ) ^ 2 ∂ν) * ν.real (Ici 1) := by
  have h1 := integrable_natCast_of_integrable_sq h2
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := Ici (1 : ℕ))) with hp0 | hp_pos
  · have h0 : ν (Ici (1 : ℕ)) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hp0.symm |>.resolve_right (measure_ne_top ν _)
    have hae : ∀ᵐ k : ℕ ∂ν, (k : ℝ) = 0 := by
      rw [ae_iff]; exact measure_mono_null (fun k hk ↦ by simp at hk; rw [mem_Ici]; omega) h0
    rw [offspringMean_def, integral_congr_ae hae, integral_zero, sq, zero_mul, ← hp0, mul_zero]
  · set p := ν.real (Ici (1 : ℕ)); set a := offspringMean ν
    set b := ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν; set t := a / p
    let ind : ℕ → ℝ := (Ici (1 : ℕ)).indicator (fun _ ↦ (1 : ℝ))
    have hlin : Integrable (fun k : ℕ ↦ 2 * t * (k : ℝ)) ν := h1.const_mul _
    have hsub : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * t * (k : ℝ)) ν := h2.sub hlin
    have htsq : Integrable (fun k : ℕ ↦ t ^ 2 * ind k) ν :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _
    have hnn : 0 ≤ ∫ k : ℕ, ((k : ℝ) - t * ind k) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun k : ℕ ↦ ((k : ℝ) - t * ind k) ^ 2) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * t * (k : ℝ) + t ^ 2 * ind k from
          funext fun k ↦ by cases k with | zero => simp [ind] | succ k => simp [ind]; ring,
      integral_add hsub htsq, integral_sub h2 hlin, integral_const_mul, integral_const_mul,
      show ∫ k : ℕ, ind k ∂ν = p by simp [ind, p, integral_indicator_const _ measurableSet_Ici],
      ← offspringMean_def] at hnn
    have hq : b - 2 * t * a + t ^ 2 * p = b - a ^ 2 / p := by
      dsimp [t]; field_simp [hp_pos.ne']; ring
    exact (div_le_iff₀ hp_pos).mp (sub_nonneg.mp (hq ▸ hnn))

/-- **Second-moment Galton–Watson survival lower bound**: for any supercritical $\mu$ on
$\mathbb{N}$ with finite second moment, mean $m > 1$, and variance $\sigma^2$,
$\frac{m(m - 1)}{\sigma^2 + m(m - 1)} \le p_{\mathrm{surv}}(\mu)$. -/
theorem gwSurvivalProb_ge_second_moment (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (hm : 1 < offspringMean μ) :
    offspringMean μ * (offspringMean μ - 1) /
        ((∫ k : ℕ, ((k : ℝ) - offspringMean μ) ^ 2 ∂μ) +
          offspringMean μ * (offspringMean μ - 1)) ≤
      gwSurvivalProb μ := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_integrable_sq h2⟩
  set m := offspringMean μ; set v := ∫ k : ℕ, ((k : ℝ) - m) ^ 2 ∂μ
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hfin : ∀ n : ℕ,
      m * (m - 1) / (v + m * (m - 1)) ≤ (gwDescendantMeasure μ n).real (Ici 1) := fun n ↦ by
    have hpz := offspringMean_sq_le_integral_sq_mul_measureReal_Ici_one
      (gwDescendantMeasure μ n) (integrable_sq_gwDescendantMeasure μ h2 n)
    rw [offspringMean_gwDescendantMeasure μ n,
      show (m ^ n) ^ 2 = m ^ (2 * n) by rw [← pow_mul, mul_comm]] at hpz
    have hinv_lt : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
    have hgeom : ∑ j ∈ Finset.range n, (m⁻¹) ^ j ≤ m / (m - 1) := by
      rw [geom_sum_eq hinv_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      refine (div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg (inv_nonneg.mpr hm_pos.le) n)) (sub_pos.mpr hinv_lt).le).trans_eq
        (by rw [show 1 - m⁻¹ = (m - 1) / m by field_simp [hm_pos.ne'], one_div_div])
    have hs2 : (∫ k : ℕ, (k : ℝ) ^ 2 ∂gwDescendantMeasure μ n) / m ^ (2 * n) ≤
        (v + m * (m - 1)) / (m * (m - 1)) := by
      rw [integral_sq_gwDescendantMeasure_div_pow μ h2 hm_pos n]
      calc 1 + v / m ^ 2 * ∑ j ∈ Finset.range n, (m⁻¹) ^ j ≤ 1 + v / m ^ 2 * (m / (m - 1)) := by
            gcongr
        _ = (v + m * (m - 1)) / (m * (m - 1)) := by field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have h1 : 1 ≤ (∫ k : ℕ, (k : ℝ) ^ 2 ∂gwDescendantMeasure μ n) / m ^ (2 * n) *
        (gwDescendantMeasure μ n).real (Ici 1) := by
      rwa [div_mul_eq_mul_div, one_le_div (pow_pos hm_pos (2 * n))]
    have hmul := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right hs2 measureReal_nonneg)) (mul_pos hm_pos hm1_pos).le
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hm_pos hm1_pos).ne'] at hmul
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ge_of_tendsto (x := atTop) ?_ (Eventually.of_forall hfin)
  simp_rw [← one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one μ]
  rw [gwSurvivalProb_def]; exact tendsto_const_nhds.sub (tendsto_iterate_pgf_zero μ)

end SecondMomentSurvival

/-! ### 4. Bounded-offspring Galton–Watson MGF and exponential Chernoff upper tails -/

section BoundedOffspringTails

private lemma conv_Ioi_add_eq_zero {ν μ : Measure ℕ} [SFinite μ] {A B : ℕ}
    (hν : ν (Ioi A) = 0) (hμ : μ (Ioi B) = 0) : (ν ∗ μ) (Ioi (A + B)) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ioi]
  have hsub : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' Ioi (A + B) ⊆
      (Ioi A ×ˢ univ) ∪ (univ ×ˢ Ioi B) := fun ⟨x, y⟩ hxy ↦ by simp at hxy ⊢; omega
  exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
    (by simp [Measure.prod_prod, hν, hμ])) bot_le

private lemma convolutionPower_Ioi_mul_eq_zero (μ : Measure ℕ) [SFinite μ] {B : ℕ}
    (hB : μ (Ioi B) = 0) (r : ℕ) : (μ.convolutionPower r) (Ioi (r * B)) = 0 := by
  induction r with
  | zero => simp [Measure.dirac_apply' _ measurableSet_Ioi]
  | succ r ih => rw [Measure.convolutionPower_succ, Nat.succ_mul]; exact conv_Ioi_add_eq_zero ih hB

private lemma compoundRandomSumMeasure_Ioi_mul_eq_zero (ρ ν : Measure ℕ) [SFinite ν] {M B : ℕ}
    (hM : ρ (Ioi M) = 0) (hB : ν (Ioi B) = 0) :
    compoundRandomSumMeasure ρ ν (Ioi (M * B)) = 0 := by
  rw [compoundRandomSumMeasure_apply, tsum_eq_zero_iff]
  intro r; by_cases hr : r ≤ M
  · rw [measure_mono_null (Ioi_subset_Ioi (Nat.mul_le_mul_right B hr))
      (convolutionPower_Ioi_mul_eq_zero ν hB r), mul_zero]
  · rw [measure_mono_null (fun x hx ↦ by rw [mem_singleton_iff.mp hx, mem_Ioi]; omega) hM, zero_mul]

/-- Support propagation: if $\mu((M, \infty)) = 0$, then
`ProbabilityTheory.gwDescendantMeasure` $\mu\;k$ is supported on $[0, M^k]$. -/
theorem gwDescendantMeasure_Ioi_pow_eq_zero (μ : Measure ℕ) {M : ℕ}
    (hM : μ (Ioi M) = 0) (k : ℕ) : gwDescendantMeasure μ k (Ioi (M ^ k)) = 0 := by
  induction k with
  | zero => simp [gwDescendantMeasure_zero, Measure.dirac_apply' _ measurableSet_Ioi]
  | succ k ih =>
    rw [gwDescendantMeasure_succ_eq_compoundRandomSumMeasure_left μ k, pow_succ']
    exact compoundRandomSumMeasure_Ioi_mul_eq_zero μ (gwDescendantMeasure μ k) hM ih

private lemma integrable_of_Ioi_eq_zero {ν : Measure ℕ} [IsFiniteMeasure ν] {B : ℕ}
    (hB : ν (Ioi B) = 0) (f : ℕ → ℝ) : Integrable f ν := by
  refine (integrable_const ((Finset.range (B + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos B)⟩ (fun k ↦ ‖f k‖))).mono' (by fun_prop) ?_
  have hae : ∀ᵐ k : ℕ ∂ν, k ≤ B := by
    rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ B} = Ioi B by ext k; simp [mem_Ioi]]
  filter_upwards [hae] with k hk
  exact Finset.le_sup' (f := fun j ↦ ‖f j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Exponential integrability for `ProbabilityTheory.gwDescendantMeasure` under bounded support. -/
theorem integrable_exp_mul_gwDescendantMeasure_of_Ioi_eq_zero (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {M : ℕ} (hM : μ (Ioi M) = 0) (k : ℕ) (s : ℝ) :
    Integrable (fun z : ℕ ↦ Real.exp (s * (z : ℝ))) (gwDescendantMeasure μ k) :=
  integrable_of_Ioi_eq_zero (gwDescendantMeasure_Ioi_pow_eq_zero μ hM k) _

private lemma one_add_inv_pow_le_three {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (1 + 1 / (n : ℝ)) ^ k ≤ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc (1 + 1 / (n : ℝ)) ^ k ≤ (1 + 1 / (n : ℝ)) ^ n :=
        pow_le_pow_right₀ (by linarith [one_div_pos.mpr hn_pos]) hk
    _ ≤ (Real.exp (1 / (n : ℝ))) ^ n := by gcongr; linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    _ = Real.exp 1 := by rw [← Real.exp_natCast_mul, mul_one_div_cancel hn_pos.ne']
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- **Bounded-offspring Galton–Watson MGF bound**: if $\mu((M, \infty)) = 0$ ($M \ge 1$) and
$m(\mu) \le m$ ($m \ge 1$), then for $1 \le n$, $k \le n$, and $0 \le s \le (4 n M m^n)^{-1}$,
$\int \exp(s z)\,\mathrm{d}\nu_k(\mu)(z) \le \exp\bigl((1 + 1/n)^k m^k s\bigr)$. -/
theorem integral_exp_mul_gwDescendantMeasure_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {M n k : ℕ} {m s : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (hk : k ≤ n)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) :
    ∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂gwDescendantMeasure μ k ≤
      Real.exp ((1 + 1 / (n : ℝ)) ^ k * m ^ k * s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < m := by linarith
  have hae_M : ∀ᵐ r : ℕ ∂μ, r ≤ M := by
    rw [ae_iff]; rwa [show {r : ℕ | ¬ r ≤ M} = Ioi M by ext r; simp [mem_Ioi]]
  induction k with
  | zero => simp [gwDescendantMeasure_zero]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    set a : ℝ := (1 + 1 / (n : ℝ)) ^ k * m ^ k
    have ha_nn : 0 ≤ a := by positivity
    have ha_le : a ≤ 3 * m ^ n :=
      mul_le_mul (one_add_inv_pow_le_three hn hk_le) (pow_le_pow_right₀ hm_ge hk_le)
        (pow_nonneg hm_pos.le k) (by norm_num)
    have h_aMs : a * s * (M : ℝ) ≤ 1 / (n : ℝ) :=
      calc a * s * (M : ℝ) ≤ (3 * m ^ n) * (1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) * (M : ℝ) := by
            gcongr
        _ = 3 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne', hM_real.ne', (pow_pos hm_pos n).ne']
        _ ≤ 1 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
    have hint_s := integrable_exp_mul_gwDescendantMeasure_of_Ioi_eq_zero μ hM (k + 1) s
    rw [gwDescendantMeasure_succ_eq_compoundRandomSumMeasure_left μ k,
      compoundRandomSumMeasure_def] at hint_s ⊢
    rw [Measure.integral_bind (measurable_of_countable _).aemeasurable hint_s]
    simp_rw [show ∀ r : ℕ,
      (∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂(gwDescendantMeasure μ k).convolutionPower r) =
        (∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂gwDescendantMeasure μ k) ^ r from fun r ↦ by
      simpa [mgf] using Measure.mgf_addMonoidHom_convolutionPower (gwDescendantMeasure μ k)
        (Nat.castAddMonoidHom ℝ) (measurable_of_countable _) r s]
    refine (integral_mono_ae (g := fun r : ℕ ↦ 1 + (1 + 1 / (n : ℝ)) * a * s * (r : ℝ))
      (integrable_of_Ioi_eq_zero hM _) (integrable_of_Ioi_eq_zero hM _) ?_).trans ?_
    · filter_upwards [hae_M] with r hr
      set u := a * s * (r : ℝ)
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ a * s * (M : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (mul_nonneg ha_nn hs0)
      have hu_abs : |u| ≤ 1 := (abs_of_nonneg hu_nn).trans_le
        (hu_le.trans (h_aMs.trans ((div_le_one hn_pos).mpr (Nat.one_le_cast.mpr hn))))
      have hpow_le : (∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂gwDescendantMeasure μ k) ^ r ≤ Real.exp u :=
        (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (ih hk_le) r).trans_eq
          (by rw [← Real.exp_natCast_mul]; dsimp [u]; ring_nf)
      have hquad := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu_abs)).2
      have hu_sq : u ^ 2 ≤ (1 / (n : ℝ)) * u := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hu_le.trans h_aMs) hu_nn
      linarith [show 1 + u + (1 / (n : ℝ)) * u = 1 + (1 + 1 / (n : ℝ)) * a * s * (r : ℝ) by
        dsimp [u]; ring]
    · rw [integral_add (integrable_const (1 : ℝ)) ((integrable_of_Ioi_eq_zero hM _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, ← offspringMean_def]
      have hmean : (1 + 1 / (n : ℝ)) * a * s * offspringMean μ ≤
          (1 + 1 / (n : ℝ)) ^ (k + 1) * m ^ (k + 1) * s :=
        (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
          (by dsimp [a]; rw [pow_succ, pow_succ]; ring)
      linarith [Real.add_one_le_exp ((1 + 1 / (n : ℝ)) ^ (k + 1) * m ^ (k + 1) * s)]

/-- Bounded-offspring MGF bound for `ProbabilityTheory.gwTransitionMeasure` $\mu\;r\;k$. -/
theorem integral_exp_mul_gwTransitionMeasure_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {M n k : ℕ} {m s : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (hk : k ≤ n)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) (r : ℕ) :
    ∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂gwTransitionMeasure μ r k ≤
      Real.exp ((r : ℝ) * (1 + 1 / (n : ℝ)) ^ k * m ^ k * s) := by
  rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure,
    show (∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂(gwDescendantMeasure μ k).convolutionPower r) =
      (∫ z : ℕ, Real.exp (s * (z : ℝ)) ∂gwDescendantMeasure μ k) ^ r by
        simpa [mgf] using Measure.mgf_addMonoidHom_convolutionPower (gwDescendantMeasure μ k)
          (Nat.castAddMonoidHom ℝ) (measurable_of_countable _) r s]
  exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_exp_mul_gwDescendantMeasure_le μ hM_pos hM hm_ge hm hn hk hs0 hs) r).trans_eq
    (by rw [← Real.exp_natCast_mul]; ring_nf)

/-- Exponential Chernoff upper-tail bound for `ProbabilityTheory.gwTransitionMeasure`. -/
theorem gwTransitionMeasure_real_ge_le_exp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {M n k : ℕ} {m s : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (hk : k ≤ n)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) (r : ℕ) (L : ℝ) :
    (gwTransitionMeasure μ r k).real {z : ℕ | L ≤ (z : ℝ)} ≤
      Real.exp (s * ((r : ℝ) * (1 + 1 / (n : ℝ)) ^ k * m ^ k - L)) := by
  have hint : Integrable (fun z : ℕ ↦ Real.exp (s * (z : ℝ))) (gwTransitionMeasure μ r k) := by
    rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure]
    exact integrable_of_Ioi_eq_zero
      (convolutionPower_Ioi_mul_eq_zero _ (gwDescendantMeasure_Ioi_pow_eq_zero μ hM k) r) _
  refine ((measure_ge_le_exp_mul_mgf (μ := gwTransitionMeasure μ r k)
    (X := fun z : ℕ ↦ (z : ℝ)) (t := s) L hs0 hint).trans (mul_le_mul_of_nonneg_left
    (integral_exp_mul_gwTransitionMeasure_le μ hM_pos hM hm_ge hm hn hk hs0 hs r)
    (Real.exp_pos _).le)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

/-- Concrete-scale Chernoff upper-tail bound for `ProbabilityTheory.gwTransitionMeasure`. -/
theorem gwTransitionMeasure_real_ge_le_exp_of_bounded (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {M n k : ℕ} {m : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (hk : k ≤ n) (r : ℕ) (L : ℝ) :
    (gwTransitionMeasure μ r k).real {z : ℕ | L ≤ (z : ℝ)} ≤
      Real.exp ((3 * (r : ℝ) * m ^ k - L) / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) := by
  have hm0 : 0 ≤ m := by linarith
  have hs0 : 0 ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n) := by positivity
  refine (gwTransitionMeasure_real_ge_le_exp μ hM_pos hM hm_ge hm hn hk hs0 le_rfl r L).trans
    (Real.exp_le_exp.mpr ?_)
  have h1 := mul_le_mul_of_nonneg_left (one_add_inv_pow_le_three hn hk) (Nat.cast_nonneg (α := ℝ) r)
  have h2 : (r : ℝ) * (1 + 1 / (n : ℝ)) ^ k * m ^ k ≤ 3 * (r : ℝ) * m ^ k := by
    linarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hm0 k)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right h2 L) hs0).trans_eq (by ring)

/-- Exponential Chernoff upper-tail bound for `ProbabilityTheory.ulamHarrisGenSize`. -/
theorem gwTreeMeasure_real_ulamHarrisGenSize_ge_le_exp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {M n k : ℕ} {m s : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (hk : k ≤ n)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) (L : ℝ) :
    (gwTreeMeasure μ).real {ω | L ≤ (ulamHarrisGenSize ω k : ℝ)} ≤
      Real.exp (s * ((1 + 1 / (n : ℝ)) ^ k * m ^ k - L)) := by
  rw [Measure.real, show {ω : List ℕ → ℕ | L ≤ (ulamHarrisGenSize ω k : ℝ)} =
      (fun ω ↦ ulamHarrisGenSize ω k) ⁻¹' {z : ℕ | L ≤ (z : ℝ)} from rfl,
    ← Measure.map_apply (measurable_ulamHarrisGenSize k) .of_discrete,
    gwTreeMeasure_map_ulamHarrisGenSize μ k, gwDescendantMeasure_def]
  simpa [Measure.real] using
    gwTransitionMeasure_real_ge_le_exp μ hM_pos hM hm_ge hm hn hk hs0 hs 1 L

/-- Concrete-scale Chernoff upper-tail bound for `ProbabilityTheory.ulamHarrisGenSize`. -/
theorem gwTreeMeasure_real_ulamHarrisGenSize_ge_le_exp_of_bounded (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {M n : ℕ} {m : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (L : ℝ) :
    (gwTreeMeasure μ).real {ω | L ≤ (ulamHarrisGenSize ω n : ℝ)} ≤
      Real.exp ((3 * m ^ n - L) / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) := by
  have hs0 : 0 ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n) := by
    have : 0 ≤ m := le_trans zero_le_one hm_ge; positivity
  refine (gwTreeMeasure_real_ulamHarrisGenSize_ge_le_exp μ hM_pos hM hm_ge hm hn le_rfl hs0
    le_rfl L).trans (Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three hn le_rfl)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ m) n)) L) hs0).trans_eq (by ring))

/-- Exponential Chernoff upper-tail bound for `ProbabilityTheory.ulamHarrisBallSize`. -/
theorem gwTreeMeasure_real_ulamHarrisBallSize_ge_le_exp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {M n : ℕ} {m s : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) (L : ℝ) :
    (gwTreeMeasure μ).real {ω | L ≤ (ulamHarrisBallSize ω n : ℝ)} ≤
      ((n : ℝ) + 1) * Real.exp (s * (3 * m ^ n - L / ((n : ℝ) + 1))) := by
  have hsub : {ω : List ℕ → ℕ | L ≤ (ulamHarrisBallSize ω n : ℝ)} ⊆
      ⋃ k ∈ Finset.range (n + 1),
        {ω : List ℕ → ℕ | L / ((n : ℝ) + 1) ≤ (ulamHarrisGenSize ω k : ℝ)} := by
    intro ω hω; simp only [mem_ofPred, ulamHarrisBallSize_eq_sum, Nat.cast_sum] at hω
    by_contra hnot
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred, not_exists, not_le] at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      fun k hk ↦ hnot k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ,
      mul_div_cancel₀ L (by positivity)] at hlt; linarith
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum
      (g := fun _ ↦ Real.exp (s * (3 * m ^ n - L / ((n : ℝ) + 1)))) fun k hk ↦ ?_))).trans_eq ?_
  · have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (gwTreeMeasure_real_ulamHarrisGenSize_ge_le_exp μ hM_pos hM hm_ge hm hn hk_le
      hs0 hs (L / ((n : ℝ) + 1))).trans (Real.exp_le_exp.mpr ?_)
    have ha := mul_le_mul (one_add_inv_pow_le_three hn hk_le) (pow_le_pow_right₀ hm_ge hk_le)
      (pow_nonneg (by linarith : (0 : ℝ) ≤ m) k) (by norm_num)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ha _) hs0
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Concrete-scale Chernoff upper-tail bound for `ProbabilityTheory.ulamHarrisBallSize`. -/
theorem gwTreeMeasure_real_ulamHarrisBallSize_ge_le_exp_of_bounded (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {M n : ℕ} {m : ℝ} (hM_pos : 1 ≤ M) (hM : μ (Ioi M) = 0)
    (hm_ge : 1 ≤ m) (hm : offspringMean μ ≤ m) (hn : 1 ≤ n) (L : ℝ) :
    (gwTreeMeasure μ).real {ω | L ≤ (ulamHarrisBallSize ω n : ℝ)} ≤
      ((n : ℝ) + 1) *
        Real.exp ((3 * m ^ n - L / ((n : ℝ) + 1)) / (4 * (n : ℝ) * (M : ℝ) * m ^ n)) := by
  have hm0 : 0 ≤ m := by linarith
  have hs0 : 0 ≤ 1 / (4 * (n : ℝ) * (M : ℝ) * m ^ n) := by positivity
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    gwTreeMeasure_real_ulamHarrisBallSize_ge_le_exp μ hM_pos hM hm_ge hm hn hs0 le_rfl L

end BoundedOffspringTails

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive survival witness: $\delta_2$ has infinite-ray probability $1$. -/
theorem gwTreeMeasure_real_hasInfiniteUlamHarrisRay_dirac_two :
    (gwTreeMeasure (Measure.dirac 2)).real {ω | HasInfiniteUlamHarrisRay ω} = 1 := by
  rw [gwTreeMeasure_real_hasInfiniteUlamHarrisRay, gwSurvivalProb_def,
    le_antisymm (gwExtinctionProb_le_of_pgf_le _ ⟨le_rfl, zero_le_one⟩
      (by simp [TauCeti.Probability.pgf_def])) (gwExtinctionProb_mem_Icc _).1, sub_zero]

/-- Extinction witness: $\delta_0$ has infinite-ray probability $0$. -/
theorem gwTreeMeasure_real_hasInfiniteUlamHarrisRay_dirac_zero :
    (gwTreeMeasure (Measure.dirac 0)).real {ω | HasInfiniteUlamHarrisRay ω} = 0 := by
  have : IsSubcriticalOffspring (Measure.dirac 0) := ⟨inferInstance, by simp⟩
  rw [gwTreeMeasure_real_hasInfiniteUlamHarrisRay, gwSurvivalProb_eq_zero_of_isSubcriticalOffspring]

/-- Two-stage supercritical witness: $\mathrm{GW}(\delta_2, \pi_{1/4,0,3/4})$ has survival $8/9$. -/
theorem gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay_binary :
    (gwTwoStageTreeMeasure (Measure.dirac 2) (binaryOffspringMeasure (1 / 4) 0 (3 / 4))).real
      {ω | HasInfiniteUlamHarrisRay ω} = 8 / 9 := by
  have := isProbabilityMeasure_binaryOffspringMeasure (p₀ := 1 / 4) (p₁ := 0) (p₂ := 3 / 4)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [gwTwoStageTreeMeasure_real_hasInfiniteUlamHarrisRay,
    gwExtinctionProb_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)]
  simp only [TauCeti.Probability.pgf_def, integral_dirac, id_eq]; norm_num

/-- Non-vacuity witness for bounded-offspring MGF and Chernoff hypotheses on $\delta_2$. -/
theorem exists_bounded_offspring_witness :
    ∃ (μ : Measure ℕ), IsProbabilityMeasure μ ∧ μ (Ioi 2) = 0 ∧ offspringMean μ ≤ 2 :=
  ⟨Measure.dirac 2, inferInstance, by simp [Measure.dirac_apply' _ measurableSet_Ioi], by simp⟩

end Witnesses

end ProbabilityTheory
