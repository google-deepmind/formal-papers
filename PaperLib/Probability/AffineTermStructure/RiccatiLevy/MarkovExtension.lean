module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.TransitionSemigroup
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Kolmogorov Markov Extension and Exponential Martingales for Conservative CBI Semigroups

This module formalizes,
constructing the finite-dimensional Markov chain laws `cbiChainLaw`, projective family
`cbiProjectiveFamily`, and Kolmogorov path-space measure `cbiRawLaw` on `ℝ≥0 → ℝ≥0` associated with
`cbiKernel P hcons`, and proving cylinder Markov conditioning and discrete Riccati exponential
martingality along arbitrary monotone finite time grids.

## Main declarations

* `ProbabilityTheory.cbiChainLaw`, `ProbabilityTheory.isProbabilityMeasure_cbiChainLaw`,
  `ProbabilityTheory.measurable_cbiChainLaw`.
* `ProbabilityTheory.cbiProjectiveFamily`,
  `ProbabilityTheory.isProbabilityMeasure_cbiProjectiveFamily`,
  `ProbabilityTheory.isProjectiveMeasureFamily_cbiProjectiveFamily`.
* `ProbabilityTheory.cbiRawLaw`, `ProbabilityTheory.isProbabilityMeasure_cbiRawLaw`,
  `ProbabilityTheory.map_restrict_cbiRawLaw`, `ProbabilityTheory.measurable_cbiRawLaw`,
  `ProbabilityTheory.cbiRawLaw_map_eval`, `ProbabilityTheory.cbiRawLaw_ae_eval_zero`.
* `ProbabilityTheory.setIntegral_cylinder_cbiRawLaw_eval_add`,
  `ProbabilityTheory.integral_cbiRawLaw_eval_add`,
  `ProbabilityTheory.cbiGridFiltration`, `ProbabilityTheory.martingale_cbiRawExp_grid`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Dimensional Markov Chain Laws and Projective Consistency -/

/-- Finite-dimensional Markov chain law of `cbiKernel P hcons` starting from `x : ℝ≥0` along an
ordered time tuple `t : Fin m → ℝ≥0`. -/
def cbiChainLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    (m : ℕ) → (Fin m → ℝ≥0) → Measure (Fin m → ℝ≥0)
  | 0, _ => Measure.dirac Fin.elim0
  | 1, t => (cbiKernel P hcons (t 0) x).map (fun y _ ↦ y)
  | m + 2, t =>
      (cbiChainLaw P hcons x (m + 1) (t ∘ Fin.castSucc)).bind fun v ↦
        (cbiKernel P hcons (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))).map
          (Fin.snoc v)

@[simp]
theorem cbiChainLaw_zero (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) (t : Fin 0 → ℝ≥0) :
    cbiChainLaw P hcons x 0 t = Measure.dirac Fin.elim0 := rfl

theorem cbiChainLaw_one (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) (t : Fin 1 → ℝ≥0) :
    cbiChainLaw P hcons x 1 t = (cbiKernel P hcons (t 0) x).map (fun y _ ↦ y) := rfl

theorem cbiChainLaw_succ_succ (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) (m : ℕ)
    (t : Fin (m + 2) → ℝ≥0) :
    cbiChainLaw P hcons x (m + 2) t =
      (cbiChainLaw P hcons x (m + 1) (t ∘ Fin.castSucc)).bind fun v ↦
        (cbiKernel P hcons (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))).map
          (Fin.snoc v) := rfl

private lemma measurable_finSnoc_nnreal {m : ℕ} :
    Measurable fun p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 ↦ Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simpa using measurable_snd
  · intro j
    simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst

private lemma measurable_cbiStepKernel (P : CBIParams) (hcons : P.IsConservative) (Δ : ℝ≥0)
    (m : ℕ) :
    Measurable fun v : Fin (m + 1) → ℝ≥0 ↦
      (cbiKernel P hcons Δ (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v) := by
  let _ := isMarkovKernel_cbiKernel P hcons Δ
  let κ : Kernel (Fin (m + 1) → ℝ≥0) ℝ≥0 :=
    ⟨fun v ↦ cbiKernel P hcons Δ (v (Fin.last m)),
      (cbiKernel P hcons Δ).measurable.comp (measurable_pi_apply (Fin.last m))⟩
  let _ : IsMarkovKernel κ := ⟨fun v ↦ isProbabilityMeasure_cbiKernel P hcons Δ (v (Fin.last m))⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hS : MeasurableSet
      {p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 | Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 p.2 ∈ s} :=
    measurable_finSnoc_nnreal hs
  have hf : Measurable (Set.indicator
      {p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 | Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 p.2 ∈ s}
      (1 : (Fin (m + 1) → ℝ≥0) × ℝ≥0 → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have hl : Measurable fun v : Fin (m + 1) → ℝ≥0 ↦
      ∫⁻ y, Set.indicator {p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 | Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 p.2 ∈ s}
        (1 : (Fin (m + 1) → ℝ≥0) × ℝ≥0 → ℝ≥0∞) (v, y) ∂κ v :=
    hf.lintegral_kernel_prod_right'
  have heq : (fun v : Fin (m + 1) → ℝ≥0 ↦
        ((cbiKernel P hcons Δ (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v)) s) =
      fun v ↦ ∫⁻ y, Set.indicator
        {p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 | Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 p.2 ∈ s}
        (1 : (Fin (m + 1) → ℝ≥0) × ℝ≥0 → ℝ≥0∞) (v, y) ∂κ v := by
    funext v
    have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 2) → ℝ≥0) :=
      measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hsnoc hs, ← lintegral_indicator_one (hsnoc hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : Fin.snoc (α := fun _ ↦ ℝ≥0) v y ∈ s
    · simp [hy]
    · simp [hy]
  rw [heq]
  exact hl

theorem isProbabilityMeasure_cbiChainLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), IsProbabilityMeasure (cbiChainLaw P hcons x m t)
  | 0, _ => by
      rw [cbiChainLaw_zero]
      infer_instance
  | 1, t => by
      rw [cbiChainLaw_one]
      let _ := isProbabilityMeasure_cbiKernel P hcons (t 0) x
      have hm : Measurable (fun y : ℝ≥0 ↦ (fun _ : Fin 1 ↦ y)) :=
        Measurable.of_eval fun _ ↦ measurable_id
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  | m + 2, t => by
      rw [cbiChainLaw_succ_succ]
      let _ := isProbabilityMeasure_cbiChainLaw P hcons x (m + 1) (t ∘ Fin.castSucc)
      refine isProbabilityMeasure_bind
        (measurable_cbiStepKernel P hcons _ m).aemeasurable (.of_forall fun v ↦ ?_)
      let _ := isProbabilityMeasure_cbiKernel P hcons
        (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))
      have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 2) → ℝ≥0) :=
        measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
      exact (Measure.isProbabilityMeasure_map_iff hsnoc.aemeasurable).mpr inferInstance

theorem measurable_cbiChainLaw (P : CBIParams) (hcons : P.IsConservative) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), Measurable (fun x : ℝ≥0 ↦ cbiChainLaw P hcons x m t)
  | 0, _ => by
      simp only [cbiChainLaw_zero]
      exact measurable_const
  | 1, t => by
      simp only [cbiChainLaw_one]
      have hm : Measurable (fun y : ℝ≥0 ↦ (fun _ : Fin 1 ↦ y)) :=
        Measurable.of_eval fun _ ↦ measurable_id
      exact (Measure.measurable_map _ hm).comp (cbiKernel P hcons (t 0)).measurable
  | m + 2, t => by
      simp only [cbiChainLaw_succ_succ]
      exact (Measure.measurable_bind' (measurable_cbiStepKernel P hcons _ m)).comp
        (measurable_cbiChainLaw P hcons (m + 1) (t ∘ Fin.castSucc))

private lemma cbiKernel_bind (P : CBIParams) (hcons : P.IsConservative) (x s t : ℝ≥0) :
    (cbiKernel P hcons s x).bind (cbiKernel P hcons t) = cbiKernel P hcons (s + t) x := by
  rw [← Kernel.comp_apply, ← cbiKernel_add]

private lemma map_succAbove_cbiChainLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0), Monotone t → ∀ k : Fin (m + 1),
      (cbiChainLaw P hcons x (m + 1) t).map (fun v i ↦ v (k.succAbove i)) =
        cbiChainLaw P hcons x m (t ∘ k.succAbove)
  | 0, t, _, k => by
      let _ := isProbabilityMeasure_cbiChainLaw P hcons x 1 t
      rw [cbiChainLaw_zero]
      have hconst : (fun v : Fin 1 → ℝ≥0 ↦ fun i : Fin 0 ↦ v (k.succAbove i)) =
          fun _ ↦ Fin.elim0 := by
        funext v
        ext i
        exact Fin.elim0 i
      rw [hconst, Measure.map_const, measure_univ, one_smul]
  | 1, t, ht, k => by
      have h01 : t 0 ≤ t 1 := ht (Fin.zero_le 1)
      fin_cases k
      · rw [cbiChainLaw_succ_succ, cbiChainLaw_one, cbiChainLaw_one]
        have hproj : Measurable
            (fun v : Fin 2 → ℝ≥0 ↦ fun i : Fin 1 ↦ v ((0 : Fin 2).succAbove i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply _
        change (((cbiKernel P hcons (t 0) x).map (fun y _ ↦ y)).bind
          (fun v : Fin 1 → ℝ≥0 ↦
            (cbiKernel P hcons (t 1 - t 0) (v (Fin.last 0))).map
              (Fin.snoc (α := fun _ ↦ ℝ≥0) v))).map
          (fun v i ↦ v ((0 : Fin 2).succAbove i)) =
          (cbiKernel P hcons (t 1) x).map (fun y _ ↦ y)
        rw [Measure.map_bind (measurable_cbiStepKernel P hcons _ 0).aemeasurable hproj.aemeasurable]
        have hstep : (fun v : Fin 1 → ℝ≥0 ↦
            ((cbiKernel P hcons (t 1 - t 0) (v (Fin.last 0))).map
              (Fin.snoc (α := fun _ ↦ ℝ≥0) v)).map
              (fun w i ↦ w ((0 : Fin 2).succAbove i))) =
            fun v ↦ (cbiKernel P hcons (t 1 - t 0) (v 0)).map (fun y _ ↦ y) := by
          funext v
          have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin 2 → ℝ≥0) :=
            measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hproj hsnoc]
          have hc : ((fun w : Fin 2 → ℝ≥0 ↦ fun i : Fin 1 ↦ w ((0 : Fin 2).succAbove i)) ∘
              Fin.snoc (α := fun _ ↦ ℝ≥0) v) = fun y _ ↦ y := by
            funext y i
            dsimp only [Function.comp_apply]
            have hi : (0 : Fin 2).succAbove i = Fin.last 1 := by
              fin_cases i
              rfl
            rw [hi, Fin.snoc_last]
          rw [hc]
          rfl
        rw [hstep]
        have hm1 : Measurable (fun y : ℝ≥0 ↦ (fun _ : Fin 1 ↦ y)) :=
          Measurable.of_eval fun _ ↦ measurable_id
        have hk : Measurable (fun v : Fin 1 → ℝ≥0 ↦ (cbiKernel P hcons (t 1 - t 0) (v 0)).map
            (fun y _ ↦ y)) :=
          (Measure.measurable_map _ hm1).comp
            ((cbiKernel P hcons (t 1 - t 0)).measurable.comp (measurable_pi_apply 0))
        rw [Measure.bind_map hm1.aemeasurable hk.aemeasurable,
          ← Measure.map_bind (cbiKernel P hcons (t 1 - t 0)).measurable.aemeasurable
            hm1.aemeasurable,
          cbiKernel_bind P hcons x (t 0) (t 1 - t 0), add_tsub_cancel_of_le h01]
      · rw [cbiChainLaw_succ_succ, cbiChainLaw_one, cbiChainLaw_one]
        have hproj : Measurable
            (fun v : Fin 2 → ℝ≥0 ↦ fun i : Fin 1 ↦ v ((1 : Fin 2).succAbove i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply _
        change (((cbiKernel P hcons (t 0) x).map (fun y _ ↦ y)).bind
          (fun v : Fin 1 → ℝ≥0 ↦
            (cbiKernel P hcons (t 1 - t 0) (v (Fin.last 0))).map
              (Fin.snoc (α := fun _ ↦ ℝ≥0) v))).map
          (fun v i ↦ v ((1 : Fin 2).succAbove i)) =
          (cbiKernel P hcons (t 0) x).map (fun y _ ↦ y)
        rw [Measure.map_bind (measurable_cbiStepKernel P hcons _ 0).aemeasurable hproj.aemeasurable]
        have hstep : (fun v : Fin 1 → ℝ≥0 ↦
            ((cbiKernel P hcons (t 1 - t 0) (v (Fin.last 0))).map
              (Fin.snoc (α := fun _ ↦ ℝ≥0) v)).map
              (fun w i ↦ w ((1 : Fin 2).succAbove i))) = Measure.dirac := by
          funext v
          let _ := isProbabilityMeasure_cbiKernel P hcons (t 1 - t 0) (v (Fin.last 0))
          have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin 2 → ℝ≥0) :=
            measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hproj hsnoc]
          have hc : ((fun w : Fin 2 → ℝ≥0 ↦ fun i : Fin 1 ↦ w ((1 : Fin 2).succAbove i)) ∘
              Fin.snoc (α := fun _ ↦ ℝ≥0) v) = fun _ ↦ v := by
            funext y
            ext i
            fin_cases i
            simp
          rw [hc, Measure.map_const, measure_univ, one_smul]
        rw [hstep, Measure.bind_dirac]
  | m + 2, t, ht, k => by
      refine Fin.lastCases ?_ ?_ k
      · have hproj : Measurable (fun v : Fin (m + 3) → ℝ≥0 ↦
            fun i : Fin (m + 2) ↦ v ((Fin.last (m + 2)).succAbove i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply _
        rw [cbiChainLaw_succ_succ,
          Measure.map_bind (measurable_cbiStepKernel P hcons _ (m + 1)).aemeasurable
            hproj.aemeasurable]
        have hstep : (fun v : Fin (m + 2) → ℝ≥0 ↦
            ((cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
              (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v)).map
              (fun w i ↦ w ((Fin.last (m + 2)).succAbove i))) = Measure.dirac := by
          funext v
          let _ := isProbabilityMeasure_cbiKernel P hcons
            (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) (v (Fin.last (m + 1)))
          have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 3) → ℝ≥0) :=
            measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hproj hsnoc]
          have hc : ((fun w : Fin (m + 3) → ℝ≥0 ↦ fun i : Fin (m + 2) ↦
              w ((Fin.last (m + 2)).succAbove i)) ∘
              Fin.snoc (α := fun _ ↦ ℝ≥0) v) = fun _ ↦ v := by
            funext y
            ext i
            simp
          rw [hc, Measure.map_const, measure_univ, one_smul]
        rw [hstep, Measure.bind_dirac]
        congr 1
        funext i
        simp
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · have hproj : Measurable (fun v : Fin (m + 3) → ℝ≥0 ↦
              fun i : Fin (m + 2) ↦ v ((Fin.last (m + 1)).castSucc.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          rw [cbiChainLaw_succ_succ,
            Measure.map_bind (measurable_cbiStepKernel P hcons _ (m + 1)).aemeasurable
              hproj.aemeasurable]
          have hstep1 : (fun v : Fin (m + 2) → ℝ≥0 ↦
              ((cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v)).map
                (fun w i ↦ w ((Fin.last (m + 1)).castSucc.succAbove i))) =
              fun v ↦ (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) (v ∘ Fin.castSucc)) := by
            funext v
            have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 3) → ℝ≥0) :=
              measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_map hproj hsnoc]
            congr 1
            funext y
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro r
              have hlt : r.castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
                Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last r)
              have hsa :
                  (Fin.last (m + 1)).castSucc.succAbove r.castSucc = r.castSucc.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ hlt
              simp [hsa]
          rw [hstep1, cbiChainLaw_succ_succ]
          have hk1 : Measurable (fun v : Fin (m + 2) → ℝ≥0 ↦
              (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) (v ∘ Fin.castSucc))) := by
            let κ : Kernel ((Fin (m + 1) → ℝ≥0) × ℝ≥0) ℝ≥0 :=
              ⟨fun p ↦ cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) p.2,
                (cbiKernel P hcons _).measurable.comp measurable_snd⟩
            let _ : IsMarkovKernel κ := ⟨fun p ↦ isProbabilityMeasure_cbiKernel P hcons _ p.2⟩
            have hcomp : (fun v : Fin (m + 2) → ℝ≥0 ↦
                (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                  (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) (v ∘ Fin.castSucc))) =
                (fun p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 ↦
                  (κ p).map (Fin.snoc (α := fun _ ↦ ℝ≥0) p.1)) ∘
                  fun v : Fin (m + 2) → ℝ≥0 ↦ (v ∘ Fin.castSucc, v (Fin.last (m + 1))) := rfl
            rw [hcomp]
            refine (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).comp
              ((Measurable.of_eval fun r : Fin (m + 1) ↦
                measurable_pi_apply r.castSucc).prodMk
                (measurable_pi_apply (Fin.last (m + 1)) :
                  Measurable fun v : Fin (m + 2) → ℝ≥0 ↦ v (Fin.last (m + 1))))
            have hS : MeasurableSet {q : ((Fin (m + 1) → ℝ≥0) × ℝ≥0) × ℝ≥0 |
                Fin.snoc (α := fun _ ↦ ℝ≥0) q.1.1 q.2 ∈ s} :=
              (measurable_finSnoc_nnreal.comp ((measurable_fst.comp measurable_fst).prodMk
                measurable_snd)) hs
            have hl : Measurable fun p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 ↦
                ∫⁻ y, Set.indicator {q : ((Fin (m + 1) → ℝ≥0) × ℝ≥0) × ℝ≥0 |
                  Fin.snoc (α := fun _ ↦ ℝ≥0) q.1.1 q.2 ∈ s}
                  (1 : ((Fin (m + 1) → ℝ≥0) × ℝ≥0) × ℝ≥0 → ℝ≥0∞) (p, y) ∂κ p :=
              (measurable_const.indicator hS).lintegral_kernel_prod_right'
            have heq : (fun p : (Fin (m + 1) → ℝ≥0) × ℝ≥0 ↦
                  ((κ p).map (Fin.snoc (α := fun _ ↦ ℝ≥0) p.1)) s) =
                fun p ↦ ∫⁻ y, Set.indicator {q : ((Fin (m + 1) → ℝ≥0) × ℝ≥0) × ℝ≥0 |
                  Fin.snoc (α := fun _ ↦ ℝ≥0) q.1.1 q.2 ∈ s}
                  (1 : ((Fin (m + 1) → ℝ≥0) × ℝ≥0) × ℝ≥0 → ℝ≥0∞) (p, y) ∂κ p := by
              funext p
              have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 : ℝ≥0 → Fin (m + 2) → ℝ≥0) :=
                measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
              rw [Measure.map_apply hsnoc hs, ← lintegral_indicator_one (hsnoc hs)]
              refine lintegral_congr fun y ↦ ?_
              by_cases hy : Fin.snoc (α := fun _ ↦ ℝ≥0) p.1 y ∈ s
              · simp [hy]
              · simp [hy]
            rw [heq]
            exact hl
          rw [Measure.bind_bind (measurable_cbiStepKernel P hcons _ m).aemeasurable
            hk1.aemeasurable]
          have hmerge : (fun u : Fin (m + 1) → ℝ≥0 ↦
              ((cbiKernel P hcons ((t ∘ Fin.castSucc) (Fin.last (m + 1)) -
                (t ∘ Fin.castSucc) (Fin.last m).castSucc)
                (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) u)).bind fun v ↦
                  (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                    (v (Fin.last (m + 1)))).map
                    (Fin.snoc (α := fun _ ↦ ℝ≥0) (v ∘ Fin.castSucc))) =
              fun u ↦ (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last m).castSucc.castSucc)
                (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) u) := by
            funext u
            have hsnoc_u : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) u : ℝ≥0 → Fin (m + 2) → ℝ≥0) :=
              measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
            rw [Measure.bind_map hsnoc_u.aemeasurable hk1.aemeasurable]
            have hsimp : (fun y : ℝ≥0 ↦
                (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                  (Fin.snoc (α := fun _ ↦ ℝ≥0) u y (Fin.last (m + 1)))).map
                    (Fin.snoc (α := fun _ ↦ ℝ≥0)
                      (Fin.snoc (α := fun _ ↦ ℝ≥0) u y ∘ Fin.castSucc))) =
                fun y : ℝ≥0 ↦
                  (cbiKernel P hcons
                    (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) y).map
                    (Fin.snoc (α := fun _ ↦ ℝ≥0) u) := by
              funext y
              simp only [Fin.snoc_last]
              congr 2
              funext r
              simp
            rw [hsimp, ← Measure.map_bind (cbiKernel P hcons _).measurable.aemeasurable
              hsnoc_u.aemeasurable]
            have hle1 : t (Fin.last m).castSucc.castSucc ≤ t (Fin.last (m + 1)).castSucc :=
              ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
            have hle2 : t (Fin.last (m + 1)).castSucc ≤ t (Fin.last (m + 2)) :=
              ht (Fin.le_last _)
            have hadd : ((t ∘ Fin.castSucc) (Fin.last (m + 1)) -
                (t ∘ Fin.castSucc) (Fin.last m).castSucc) +
                (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) =
                t (Fin.last (m + 2)) - t (Fin.last m).castSucc.castSucc := by
              apply NNReal.eq
              simp only [Function.comp_apply, NNReal.coe_add, NNReal.coe_sub hle1,
                NNReal.coe_sub hle2, NNReal.coe_sub (hle1.trans hle2)]
              ring
            rw [cbiKernel_bind P hcons (u (Fin.last m)), hadd]
          rw [hmerge, cbiChainLaw_succ_succ]
          have ht1 : (t ∘ (Fin.last (m + 1)).castSucc.succAbove) ∘ Fin.castSucc =
              (t ∘ Fin.castSucc) ∘ Fin.castSucc := by
            funext r
            have hlt : r.castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last r)
            have hsa : (Fin.last (m + 1)).castSucc.succAbove r.castSucc = r.castSucc.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ hlt
            simp [hsa]
          have ht2 : (t ∘ (Fin.last (m + 1)).castSucc.succAbove) (Fin.last (m + 1)) =
              t (Fin.last (m + 2)) := by simp
          have ht3 : (t ∘ (Fin.last (m + 1)).castSucc.succAbove) (Fin.last m).castSucc =
              t (Fin.last m).castSucc.castSucc := by
            have hlt : (Fin.last m).castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _)
            have hsa : (Fin.last (m + 1)).castSucc.succAbove (Fin.last m).castSucc =
                (Fin.last m).castSucc.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
            simp [hsa]
          rw [ht1, ht2, ht3]
        · intro r
          have hproj : Measurable (fun v : Fin (m + 3) → ℝ≥0 ↦
              fun i : Fin (m + 2) ↦ v (r.castSucc.castSucc.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          have hproj_r : Measurable (fun v : Fin (m + 2) → ℝ≥0 ↦
              fun i : Fin (m + 1) ↦ v (r.castSucc.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          rw [cbiChainLaw_succ_succ,
            Measure.map_bind (measurable_cbiStepKernel P hcons _ (m + 1)).aemeasurable
              hproj.aemeasurable]
          have hstep : (fun v : Fin (m + 2) → ℝ≥0 ↦
              ((cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v)).map
                (fun w i ↦ w (r.castSucc.castSucc.succAbove i))) =
              (fun u : Fin (m + 1) → ℝ≥0 ↦
                (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                  (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) u)) ∘
                fun v i ↦ v (r.castSucc.succAbove i) := by
            funext v
            have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 3) → ℝ≥0) :=
              measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_map hproj hsnoc]
            have hlast : r.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
              rw [Fin.succAbove_of_le_castSucc]
              · simp
              · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r)
            dsimp only [Function.comp_def]
            rw [hlast]
            congr 1
            funext y
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro q
              have hcast : r.castSucc.castSucc.succAbove q.castSucc =
                  (r.castSucc.succAbove q).castSucc := by
                rcases lt_or_ge q.castSucc r.castSucc with hlt | hge
                · rw [Fin.succAbove_of_castSucc_lt _ _ hlt,
                    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
                · rw [Fin.succAbove_of_le_castSucc _ _ hge,
                    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge)]
                  rfl
              simp [hcast]
          have hstep' : (fun v : Fin (m + 2) → ℝ≥0 ↦
              ((cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v)).map
                (fun w i ↦ w (r.castSucc.castSucc.succAbove i))) =
              fun v ↦ (cbiKernel P hcons (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                ((fun i ↦ v (r.castSucc.succAbove i)) (Fin.last m))).map
                  (Fin.snoc (α := fun _ ↦ ℝ≥0) (fun i ↦ v (r.castSucc.succAbove i))) := hstep
          rw [hstep', ← Measure.bind_map hproj_r.aemeasurable
            (measurable_cbiStepKernel P hcons _ m).aemeasurable]
          have hmono' : Monotone (t ∘ Fin.castSucc) := ht.comp (Fin.strictMono_castSucc).monotone
          rw [map_succAbove_cbiChainLaw P hcons x (t ∘ Fin.castSucc) hmono' r.castSucc,
            cbiChainLaw_succ_succ]
          have ht1 : (t ∘ r.castSucc.castSucc.succAbove) ∘ Fin.castSucc =
              (t ∘ Fin.castSucc) ∘ r.castSucc.succAbove := by
            funext q
            change t (r.castSucc.castSucc.succAbove q.castSucc) =
              t (r.castSucc.succAbove q).castSucc
            congr 1
            rcases lt_or_ge q.castSucc r.castSucc with hlt | hge
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt,
                Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
            · rw [Fin.succAbove_of_le_castSucc _ _ hge,
                Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge)]
              rfl
          have ht2 : (t ∘ r.castSucc.castSucc.succAbove) (Fin.last (m + 1)) =
              t (Fin.last (m + 2)) := by simp
          have ht3 : (t ∘ r.castSucc.castSucc.succAbove) (Fin.last m).castSucc =
              t (Fin.last (m + 1)).castSucc := by
            have hle : r.castSucc.castSucc ≤ (Fin.last m).castSucc.castSucc :=
              Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r))
            change t (r.castSucc.castSucc.succAbove (Fin.last m).castSucc) =
              t (Fin.last (m + 1)).castSucc
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            rfl
          rw [ht1, ht2, ht3]

theorem map_strictMono_cbiChainLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    ∀ {n m : ℕ} (t : Fin n → ℝ≥0) (f : Fin m ↪o Fin n), Monotone t →
      (cbiChainLaw P hcons x n t).map (fun v i ↦ v (f i)) = cbiChainLaw P hcons x m (t ∘ f)
  | n, m, t, f, ht => by
      by_cases hmn : m = n
      · subst hmn
        have hf_eq : (f : Fin m → Fin m) = id := by
          have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
          let e : Fin m ≃o Fin m := OrderIso.ofRelIsoLT
            ⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, fun {a b} ↦ f.lt_iff_lt⟩
          have hid : e = OrderIso.refl (Fin m) := Subsingleton.elim e (OrderIso.refl (Fin m))
          funext i
          exact congrFun (congrArg DFunLike.coe hid) i
        have hcomp : (fun v : Fin m → ℝ≥0 ↦ fun i : Fin m ↦ v (f i)) = id := by
          funext v i
          simp [hf_eq]
        rw [hcomp, Measure.map_id]
        congr 1
        funext i
        simp [hf_eq]
      · have hle : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
        have hnot_surj : ¬ Function.Surjective f := by
          intro hs
          have hcard := Fintype.card_le_of_surjective f hs
          simp only [Fintype.card_fin] at hcard
          omega
        obtain ⟨k, hk⟩ : ∃ k : Fin n, ∀ i : Fin m, f i ≠ k := by
          simpa [Function.Surjective] using hnot_surj
        cases n with
        | zero => omega
        | succ n' =>
          have hfactor : ∃ g : Fin m ↪o Fin n', ∀ i : Fin m, k.succAbove (g i) = f i := by
            have hex (i : Fin m) : ∃ j : Fin n', k.succAbove j = f i :=
              Fin.exists_succAbove_eq (hk i)
            choose gfun hgf using hex
            refine ⟨OrderEmbedding.ofStrictMono gfun ?_, hgf⟩
            intro a b hab
            have hlt_f : f a < f b := f.strictMono hab
            rw [← hgf a, ← hgf b] at hlt_f
            exact (Fin.succAbove_lt_succAbove_iff (p := k)).mp hlt_f
          obtain ⟨g, hg⟩ := hfactor
          have hmeas1 : Measurable
              (fun v : Fin (n' + 1) → ℝ≥0 ↦ fun i : Fin n' ↦ v (k.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          have hmeas2 : Measurable (fun v : Fin n' → ℝ≥0 ↦ fun i : Fin m ↦ v (g i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          have hcomp : (fun v : Fin (n' + 1) → ℝ≥0 ↦ fun i : Fin m ↦ v (f i)) =
              (fun w : Fin n' → ℝ≥0 ↦ fun i : Fin m ↦ w (g i)) ∘
                fun v i ↦ v (k.succAbove i) := by
            funext v i
            simp [hg]
          rw [hcomp, ← Measure.map_map hmeas2 hmeas1,
            map_succAbove_cbiChainLaw P hcons x t ht k,
            map_strictMono_cbiChainLaw P hcons x (t ∘ k.succAbove) g
              (ht.comp (Fin.strictMono_succAbove k).monotone)]
          congr 1
          funext i
          simp [hg]

/-! ### 2. Projective Family and Kolmogorov Path-Space Law on `ℝ≥0 → ℝ≥0` -/

/-- Projective family of finite-dimensional conservative CBI laws indexed by `I : Finset ℝ≥0`. -/
def cbiProjectiveFamily (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0)
    (I : Finset ℝ≥0) : Measure (∀ _ : I, ℝ≥0) :=
  (cbiChainLaw P hcons x I.card (I.orderEmbOfFin rfl)).map
    (fun v (t : I) ↦ v ((I.orderIsoOfFin rfl).symm t))

theorem cbiProjectiveFamily_def (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0)
    (I : Finset ℝ≥0) :
    cbiProjectiveFamily P hcons x I =
      (cbiChainLaw P hcons x I.card (I.orderEmbOfFin rfl)).map
        (fun v (t : I) ↦ v ((I.orderIsoOfFin rfl).symm t)) := rfl

theorem isProbabilityMeasure_cbiProjectiveFamily (P : CBIParams) (hcons : P.IsConservative)
    (x : ℝ≥0) (I : Finset ℝ≥0) :
    IsProbabilityMeasure (cbiProjectiveFamily P hcons x I) := by
  rw [cbiProjectiveFamily_def]
  let _ := isProbabilityMeasure_cbiChainLaw P hcons x I.card (I.orderEmbOfFin rfl)
  have hm : Measurable
      (fun v : Fin I.card → ℝ≥0 ↦ fun t : I ↦ v ((I.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

theorem isProjectiveMeasureFamily_cbiProjectiveFamily (P : CBIParams) (hcons : P.IsConservative)
    (x : ℝ≥0) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ ℝ≥0) (cbiProjectiveFamily P hcons x) := by
  intro I J hJI
  rw [cbiProjectiveFamily_def, cbiProjectiveFamily_def]
  have hmI : Measurable
      (fun v : Fin I.card → ℝ≥0 ↦ fun t : I ↦ v ((I.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hmJ : Measurable
      (fun v : Fin J.card → ℝ≥0 ↦ fun t : J ↦ v ((J.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  symm
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ ℝ≥0) hJI) hmI]
  let f : Fin J.card ↪o Fin I.card :=
    OrderEmbedding.ofStrictMono
      (fun k ↦ (I.orderIsoOfFin rfl).symm
        ⟨(J.orderIsoOfFin rfl k).val, hJI (J.orderIsoOfFin rfl k).property⟩)
      (fun a b hab ↦ by
        rw [OrderIso.lt_iff_lt]
        exact Subtype.mk_lt_mk.mpr
          (Subtype.coe_lt_coe.mpr ((J.orderIsoOfFin rfl).strictMono hab)))
  have hcomp : ((Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0) hJI) ∘
      fun (v : Fin I.card → ℝ≥0) (t : I) ↦ v ((I.orderIsoOfFin rfl).symm t)) =
      (fun (w : Fin J.card → ℝ≥0) (t : J) ↦ w ((J.orderIsoOfFin rfl).symm t)) ∘
        fun (v : Fin I.card → ℝ≥0) (k : Fin J.card) ↦ v (f k) := by
    funext v t
    change v ((I.orderIsoOfFin rfl).symm ⟨t.val, hJI t.property⟩) =
      v ((I.orderIsoOfFin rfl).symm
        ⟨((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm t)).val, _⟩)
    congr 2
    exact Subtype.ext
      (congrArg (fun a : J ↦ a.val) ((J.orderIsoOfFin rfl).apply_symm_apply t).symm)
  have hf_meas : Measurable (fun v : Fin I.card → ℝ≥0 ↦ fun k : Fin J.card ↦ v (f k)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [hcomp, ← Measure.map_map hmJ hf_meas,
    map_strictMono_cbiChainLaw P hcons x (I.orderEmbOfFin rfl) f (I.orderEmbOfFin rfl).monotone]
  congr 2
  funext k
  have hval : ((I.orderIsoOfFin rfl) (f k) : ℝ≥0) = (J.orderIsoOfFin rfl k : ℝ≥0) := by
    simp [f]
  exact hval

/-- Kolmogorov projective limit measure of `cbiProjectiveFamily P hcons x` on `ℝ≥0 → ℝ≥0`. -/
def cbiRawLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) : Measure (ℝ≥0 → ℝ≥0) :=
  let _ : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (cbiProjectiveFamily P hcons x I) :=
    isProbabilityMeasure_cbiProjectiveFamily P hcons x
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ ℝ≥0) (cbiProjectiveFamily P hcons x)
    (isProjectiveMeasureFamily_cbiProjectiveFamily P hcons x)

theorem isProbabilityMeasure_cbiRawLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    IsProbabilityMeasure (cbiRawLaw P hcons x) := by
  let _ : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (cbiProjectiveFamily P hcons x I) :=
    isProbabilityMeasure_cbiProjectiveFamily P hcons x
  dsimp only [cbiRawLaw]
  infer_instance

theorem map_restrict_cbiRawLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0)
    (I : Finset ℝ≥0) :
    (cbiRawLaw P hcons x).map I.restrict = cbiProjectiveFamily P hcons x I := by
  let _ : ∀ J : Finset ℝ≥0, IsProbabilityMeasure (cbiProjectiveFamily P hcons x J) :=
    isProbabilityMeasure_cbiProjectiveFamily P hcons x
  dsimp only [cbiRawLaw]
  exact map_restrict_projectiveLimit _ _ I

theorem measurable_cbiRawLaw (P : CBIParams) (hcons : P.IsConservative) :
    Measurable (cbiRawLaw P hcons) := by
  let _ : ∀ (x : ℝ≥0), IsProbabilityMeasure (cbiRawLaw P hcons x) :=
    isProbabilityMeasure_cbiRawLaw P hcons
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun s hs ↦ ?_
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hmI : Measurable
      (fun v : Fin I.card → ℝ≥0 ↦ fun t : I ↦ v ((I.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have heq : (fun x : ℝ≥0 ↦ cbiRawLaw P hcons x (cylinder I S)) =
      fun x : ℝ≥0 ↦ cbiChainLaw P hcons x I.card (I.orderEmbOfFin rfl)
        ((fun v : Fin I.card → ℝ≥0 ↦ fun t : I ↦ v ((I.orderIsoOfFin rfl).symm t)) ⁻¹' S) := by
    funext x
    let _ : ∀ J : Finset ℝ≥0, IsProbabilityMeasure (cbiProjectiveFamily P hcons x J) :=
      isProbabilityMeasure_cbiProjectiveFamily P hcons x
    dsimp only [cbiRawLaw]
    rw [projectiveLimit_cylinder _ _ I hS, cbiProjectiveFamily_def, Measure.map_apply hmI hS]
  rw [heq]
  exact (Measure.measurable_coe (hmI hS)).comp
    (measurable_cbiChainLaw P hcons I.card (I.orderEmbOfFin rfl))

theorem cbiRawLaw_map_eval (P : CBIParams) (hcons : P.IsConservative) (x t : ℝ≥0) :
    (cbiRawLaw P hcons x).map (fun ω : ℝ≥0 → ℝ≥0 ↦ ω t) = cbiKernel P hcons t x := by
  have hm_pt : Measurable (fun v : ({t} : Finset ℝ≥0) → ℝ≥0 ↦
      v ⟨t, Finset.mem_singleton_self t⟩) := measurable_pi_apply _
  have hmap_eq : (cbiRawLaw P hcons x).map (fun ω : ℝ≥0 → ℝ≥0 ↦ ω t) =
      ((cbiRawLaw P hcons x).map ({t} : Finset ℝ≥0).restrict).map
        (fun v : ({t} : Finset ℝ≥0) → ℝ≥0 ↦ v ⟨t, Finset.mem_singleton_self t⟩) := by
    rw [Measure.map_map hm_pt (Finset.measurable_restrict {t})]
    rfl
  rw [hmap_eq, map_restrict_cbiRawLaw P hcons x {t}, cbiProjectiveFamily_def]
  have hm1 : Measurable (fun v : Fin ({t} : Finset ℝ≥0).card → ℝ≥0 ↦
      fun s : ({t} : Finset ℝ≥0) ↦ v ((({t} : Finset ℝ≥0).orderIsoOfFin rfl).symm s)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [Measure.map_map hm_pt hm1]
  have hcard : ({t} : Finset ℝ≥0).card = 1 := Finset.card_singleton t
  let f : Fin 1 ↪o Fin ({t} : Finset ℝ≥0).card :=
    { toFun := fun i ↦ ⟨i.val, by
        rw [hcard]
        exact i.isLt⟩
      inj' := fun a b h ↦ Fin.ext (congrArg Fin.val h)
      map_rel_iff' := Iff.rfl }
  have hidx : (({t} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨t, Finset.mem_singleton_self t⟩ = f 0 := by
    apply Fin.ext
    have hlt := ((({t} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨t, Finset.mem_singleton_self t⟩).isLt
    change ((({t} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨t, Finset.mem_singleton_self t⟩).val = 0
    omega
  have hf_eq : ((fun v : ({t} : Finset ℝ≥0) → ℝ≥0 ↦ v ⟨t, Finset.mem_singleton_self t⟩) ∘
      fun (v : Fin ({t} : Finset ℝ≥0).card → ℝ≥0) (s : ({t} : Finset ℝ≥0)) ↦
        v ((({t} : Finset ℝ≥0).orderIsoOfFin rfl).symm s)) =
      (fun w : Fin 1 → ℝ≥0 ↦ w 0) ∘ fun (v : Fin ({t} : Finset ℝ≥0).card → ℝ≥0) (i : Fin 1) ↦
        v (f i) := by
    funext v
    simp [hidx]
  have hf_meas : Measurable (fun v : Fin ({t} : Finset ℝ≥0).card → ℝ≥0 ↦
      fun i : Fin 1 ↦ v (f i)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [hf_eq, ← Measure.map_map (measurable_pi_apply 0) hf_meas,
    map_strictMono_cbiChainLaw P hcons x _ f (Finset.orderEmbOfFin _ _).monotone,
    cbiChainLaw_one]
  have ht0 : ((({t} : Finset ℝ≥0).orderEmbOfFin rfl) ∘ f) 0 = t :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
  have hm_const : Measurable (fun (y : ℝ≥0) (_ : Fin 1) ↦ y) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_map (measurable_pi_apply 0) hm_const]
  have hid : ((fun w : Fin 1 → ℝ≥0 ↦ w 0) ∘ fun (y : ℝ≥0) (_ : Fin 1) ↦ y) = id := rfl
  rw [hid, Measure.map_id, ht0]

theorem cbiRawLaw_ae_eval_zero (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    ∀ᵐ ω ∂(cbiRawLaw P hcons x), ω 0 = x := by
  rw [ae_iff, show {ω : ℝ≥0 → ℝ≥0 | ¬ ω 0 = x} =
      (fun ω : ℝ≥0 → ℝ≥0 ↦ ω 0) ⁻¹' ({x} : Set ℝ≥0)ᶜ from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x).compl,
    cbiRawLaw_map_eval P hcons x 0, cbiKernel_zero_apply P hcons x,
    Measure.dirac_apply' x (measurableSet_singleton x).compl]
  simp

/-! ### 3. Cylinder Markov Conditioning and Discrete Riccati Martingales -/

private lemma cbiChainLaw_cast {P : CBIParams} {hcons : P.IsConservative} {x : ℝ≥0}
    {m n : ℕ} (hmn : m = n) (t : Fin n → ℝ≥0) :
    cbiChainLaw P hcons x m (t ∘ Fin.castOrderIso hmn) =
      (cbiChainLaw P hcons x n t).map (fun v i ↦ v (Fin.castOrderIso hmn i)) := by
  subst hmn
  simp

theorem setIntegral_cylinder_cbiRawLaw_eval_add (P : CBIParams) (hcons : P.IsConservative)
    (x s t : ℝ≥0) {J : Finset ℝ≥0} (hJ : ∀ r ∈ J, r ≤ s)
    {B : Set (∀ _ : J, ℝ≥0)} (hB : MeasurableSet B)
    {h : ℝ≥0 → ℝ} (hh_meas : Measurable h) {M : ℝ} (hh_bd : ∀ y, |h y| ≤ M) :
    ∫ ω in cylinder J B, h (ω (s + t)) ∂(cbiRawLaw P hcons x) =
      ∫ ω in cylinder J B, (∫ y, h y ∂(cbiKernel P hcons t (ω s))) ∂(cbiRawLaw P hcons x) := by
  let _ := isProbabilityMeasure_cbiRawLaw P hcons x
  let _ := isMarkovKernel_cbiKernel P hcons t
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp_rw [add_zero, cbiKernel_zero_apply P hcons, integral_dirac]
  · have hlt_st : s < s + t := lt_add_of_pos_right s ht_pos
    let J₁ : Finset ℝ≥0 := insert s J
    have hs_mem : s ∈ J₁ := Finset.mem_insert_self s J
    have hJ₁_le : ∀ r ∈ J₁, r ≤ s := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hrJ
      · exact le_rfl
      · exact hJ r hrJ
    let B₁ : Set (∀ _ : J₁, ℝ≥0) :=
      Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0) (J.subset_insert s) ⁻¹' B
    have hB₁ : MeasurableSet B₁ := (Finset.measurable_restrict₂ (J.subset_insert s)) hB
    have hcyl_eq : cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J B =
        cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁ := by
      ext ω
      rfl
    rw [hcyl_eq]
    have hcard_pos : 0 < J₁.card := Finset.card_pos.mpr ⟨s, hs_mem⟩
    let m : ℕ := J₁.card - 1
    have hm1 : J₁.card = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
    let I : Finset ℝ≥0 := insert (s + t) J₁
    have hst_notMem : s + t ∉ J₁ := fun hmem ↦ (hJ₁_le (s + t) hmem).not_gt hlt_st
    have hst_mem : s + t ∈ I := Finset.mem_insert_self (s + t) J₁
    have hI_card : I.card = m + 2 := by
      rw [Finset.card_insert_of_notMem hst_notMem, hm1]
    let e₁ : Fin (m + 1) ≃o J₁ := (Fin.castOrderIso hm1.symm).trans (J₁.orderIsoOfFin rfl)
    let e₂ : Fin (m + 2) ≃o I := (Fin.castOrderIso hI_card.symm).trans (I.orderIsoOfFin rfl)
    have he₁_last : (e₁ (Fin.last m)).val = s := by
      refine le_antisymm (hJ₁_le _ (e₁ (Fin.last m)).property) ?_
      have hle : e₁.symm ⟨s, hs_mem⟩ ≤ Fin.last m := Fin.le_last _
      exact Subtype.coe_le_coe.mpr
        ((e₁.apply_symm_apply ⟨s, hs_mem⟩).symm.trans_le (e₁.monotone hle))
    have he₂_last : (e₂ (Fin.last (m + 1))).val = s + t := by
      have hge : s + t ≤ (e₂ (Fin.last (m + 1))).val := by
        have hle : e₂.symm ⟨s + t, hst_mem⟩ ≤ Fin.last (m + 1) := Fin.le_last _
        exact Subtype.coe_le_coe.mpr
          ((e₂.apply_symm_apply ⟨s + t, hst_mem⟩).symm.trans_le (e₂.monotone hle))
      rcases Finset.mem_insert.mp (e₂ (Fin.last (m + 1))).property with heq | hmem
      · exact heq
      · exact False.elim ((hJ₁_le _ hmem).not_gt (hlt_st.trans_le hge))
    have he₂_cast_mem : ∀ i : Fin (m + 1), (e₂ i.castSucc).val ∈ J₁ := fun i ↦ by
      have hlt : (e₂ i.castSucc).val < s + t := by
        rw [← he₂_last]
        exact Subtype.coe_lt_coe.mpr (e₂.strictMono (Fin.castSucc_lt_last i))
      rcases Finset.mem_insert.mp (e₂ i.castSucc).property with heq | hmem
      · exact False.elim (hlt.ne heq)
      · exact hmem
    have he₂_cast_eq : ∀ i : Fin (m + 1), (e₂ i.castSucc).val = (e₁ i).val := by
      let gfun : Fin (m + 1) → J₁ := fun i ↦ ⟨(e₂ i.castSucc).val, he₂_cast_mem i⟩
      have hg_strict : StrictMono gfun := fun a b hab ↦
        Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr
          (e₂.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab)))
      have hcard_eq : Fintype.card (Fin (m + 1)) = Fintype.card J₁ := by
        rw [Fintype.card_fin, Fintype.card_coe, hm1]
      have hg_bij : Function.Bijective gfun :=
        (Fintype.bijective_iff_injective_and_card gfun).mpr ⟨hg_strict.injective, hcard_eq⟩
      let gIso : Fin (m + 1) ≃o J₁ := OrderIso.ofRelIsoLT
        ⟨Equiv.ofBijective gfun hg_bij, fun {a b} ↦ hg_strict.lt_iff_lt⟩
      have hcomp_refl : gIso.trans e₁.symm = OrderIso.refl (Fin (m + 1)) :=
        Subsingleton.elim _ _
      intro i
      have hi : e₁.symm (gIso i) = i :=
        congrFun (congrArg DFunLike.coe hcomp_refl) i
      have happ := congrArg e₁ hi
      rw [e₁.apply_symm_apply] at happ
      exact congrArg Subtype.val happ
    let k : ℝ≥0 → ℝ := fun y ↦ ∫ z, h z ∂(cbiKernel P hcons t y)
    have hk_meas : Measurable k := hh_meas.stronglyMeasurable.integral_kernel.measurable
    let M₀ : ℝ := max M 0
    have hk_bd : ∀ y : ℝ≥0, |k y| ≤ M₀ := fun y ↦ by
      let _ := isProbabilityMeasure_cbiKernel P hcons t y
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := M₀)
        (Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_eq_abs]
      exact (hh_bd z).trans (le_max_left M 0)
    let φ₁ : (Fin (m + 1) → ℝ≥0) → (∀ _ : J₁, ℝ≥0) := fun v r ↦ v (e₁.symm r)
    have hφ₁_meas : Measurable φ₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let B_vec : Set (Fin (m + 1) → ℝ≥0) := φ₁ ⁻¹' B₁
    have hB_vec : MeasurableSet B_vec := hφ₁_meas hB₁
    have hind_pre : ∀ u : Fin (m + 1) → ℝ≥0,
        B_vec.indicator (fun _ ↦ (1 : ℝ)) u = B₁.indicator (fun _ ↦ (1 : ℝ)) (φ₁ u) := fun u ↦ by
      by_cases hu : φ₁ u ∈ B₁
      · rw [Set.indicator_of_mem (show u ∈ B_vec from hu), Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem (show u ∉ B_vec from hu), Set.indicator_of_notMem hu]
    have hcyl_m : MeasurableSet (cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁) := by
      rw [← generateFrom_measurableCylinders]
      exact MeasurableSpace.measurableSet_generateFrom
        (cylinder_mem_measurableCylinders (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁ hB₁)
    have hRHS : ∫ ω in cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁, k (ω s) ∂(cbiRawLaw P hcons x) =
        ∫ v : Fin (m + 1) → ℝ≥0, B_vec.indicator (fun _ ↦ (1 : ℝ)) v * k (v (Fin.last m))
          ∂(cbiChainLaw P hcons x (m + 1) (fun i ↦ (e₁ i).val)) := by
      have hind_eq :
          ∫ ω in cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁, k (ω s) ∂(cbiRawLaw P hcons x) =
            ∫ ω, B₁.indicator (fun _ ↦ (1 : ℝ)) (J₁.restrict ω) *
              k ((J₁.restrict ω) ⟨s, hs_mem⟩) ∂(cbiRawLaw P hcons x) := by
        rw [← integral_indicator hcyl_m]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem : J₁.restrict ω ∈ B₁
        · have hc : ω ∈ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁ := hmem
          simp [hc, hmem]
        · have hc : ω ∉ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁ := hmem
          simp [hc, hmem]
      rw [hind_eq]
      let F₁ : (∀ _ : J₁, ℝ≥0) → ℝ := fun u ↦ B₁.indicator (fun _ ↦ (1 : ℝ)) u * k (u ⟨s, hs_mem⟩)
      have hF₁_meas : Measurable F₁ :=
        (measurable_const.indicator hB₁).mul (hk_meas.comp (measurable_pi_apply _))
      change ∫ ω, F₁ (J₁.restrict ω) ∂(cbiRawLaw P hcons x) = _
      rw [← integral_map (Finset.measurable_restrict J₁).aemeasurable hF₁_meas.aestronglyMeasurable,
        map_restrict_cbiRawLaw P hcons x J₁, cbiProjectiveFamily_def]
      have hm_j1 : Measurable
          (fun v : Fin J₁.card → ℝ≥0 ↦ fun r : J₁ ↦ v ((J₁.orderIsoOfFin rfl).symm r)) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      rw [integral_map hm_j1.aemeasurable hF₁_meas.aestronglyMeasurable]
      have hcast_law := cbiChainLaw_cast (P := P) (hcons := hcons) (x := x) hm1.symm
        (J₁.orderEmbOfFin rfl)
      have hfn_t1 : (J₁.orderEmbOfFin rfl ∘ Fin.castOrderIso hm1.symm) = fun i ↦ (e₁ i).val := rfl
      rw [hfn_t1] at hcast_law
      rw [hcast_law]
      have hm_cast : Measurable (fun v : Fin J₁.card → ℝ≥0 ↦
          fun i : Fin (m + 1) ↦ v (Fin.castOrderIso hm1.symm i)) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hG₁_meas : Measurable (fun v : Fin (m + 1) → ℝ≥0 ↦
          B_vec.indicator (fun _ ↦ (1 : ℝ)) v * k (v (Fin.last m))) :=
        (measurable_const.indicator hB_vec).mul (hk_meas.comp (measurable_pi_apply _))
      rw [integral_map hm_cast.aemeasurable hG₁_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      have hφ_eq : φ₁ (fun i ↦ v (Fin.castOrderIso hm1.symm i)) =
          fun r : J₁ ↦ v ((J₁.orderIsoOfFin rfl).symm r) := by
        ext r
        dsimp only [φ₁, e₁]
        simp
      have hs_idx : Fin.castOrderIso hm1.symm (Fin.last m) =
          (J₁.orderIsoOfFin rfl).symm ⟨s, hs_mem⟩ := by
        have h1 : e₁ (Fin.last m) = ⟨s, hs_mem⟩ := Subtype.ext he₁_last
        have h2 := congrArg (J₁.orderIsoOfFin rfl).symm h1
        exact ((J₁.orderIsoOfFin rfl).symm_apply_apply _).symm.trans h2
      dsimp only [F₁]
      rw [hind_pre, hφ_eq, hs_idx]
    have hLHS :
        ∫ ω in cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁, h (ω (s + t)) ∂(cbiRawLaw P hcons x) =
          ∫ w : Fin (m + 2) → ℝ≥0, B_vec.indicator (fun _ ↦ (1 : ℝ)) (w ∘ Fin.castSucc) *
            h (w (Fin.last (m + 1)))
            ∂(cbiChainLaw P hcons x (m + 2) (fun i ↦ (e₂ i).val)) := by
      have hind_eq :
          ∫ ω in cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁, h (ω (s + t)) ∂(cbiRawLaw P hcons x) =
            ∫ ω, B₁.indicator (fun _ ↦ (1 : ℝ))
                (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0)
                  (J₁.subset_insert (s + t)) (I.restrict ω)) *
              h ((I.restrict ω) ⟨s + t, hst_mem⟩) ∂(cbiRawLaw P hcons x) := by
        rw [← integral_indicator hcyl_m]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        have hr_eq : Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0)
            (J₁.subset_insert (s + t)) (I.restrict ω) = J₁.restrict ω := rfl
        rw [hr_eq]
        by_cases hmem : J₁.restrict ω ∈ B₁
        · have hc : ω ∈ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁ := hmem
          simp [hc, hmem]
        · have hc : ω ∉ cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J₁ B₁ := hmem
          simp [hc, hmem]
      rw [hind_eq]
      let F₂ : (∀ _ : I, ℝ≥0) → ℝ := fun u ↦
        B₁.indicator (fun _ ↦ (1 : ℝ))
          (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0) (J₁.subset_insert (s + t)) u) *
          h (u ⟨s + t, hst_mem⟩)
      have hF₂_meas : Measurable F₂ :=
        ((measurable_const.indicator hB₁).comp
          (Finset.measurable_restrict₂ (J₁.subset_insert (s + t)))).mul
          (hh_meas.comp (measurable_pi_apply _))
      change ∫ ω, F₂ (I.restrict ω) ∂(cbiRawLaw P hcons x) = _
      rw [← integral_map (Finset.measurable_restrict I).aemeasurable hF₂_meas.aestronglyMeasurable,
        map_restrict_cbiRawLaw P hcons x I, cbiProjectiveFamily_def]
      have hm_i : Measurable
          (fun w : Fin I.card → ℝ≥0 ↦ fun r : I ↦ w ((I.orderIsoOfFin rfl).symm r)) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      rw [integral_map hm_i.aemeasurable hF₂_meas.aestronglyMeasurable]
      have hcast_law := cbiChainLaw_cast (P := P) (hcons := hcons) (x := x) hI_card.symm
        (I.orderEmbOfFin rfl)
      have hfn_t2 : (I.orderEmbOfFin rfl ∘ Fin.castOrderIso hI_card.symm) =
          fun i ↦ (e₂ i).val := rfl
      rw [hfn_t2] at hcast_law
      rw [hcast_law]
      have hm_cast : Measurable (fun w : Fin I.card → ℝ≥0 ↦
          fun i : Fin (m + 2) ↦ w (Fin.castOrderIso hI_card.symm i)) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hm_cs : Measurable (fun w : Fin (m + 2) → ℝ≥0 ↦ w ∘ Fin.castSucc) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
      have hG₂_meas : Measurable (fun w : Fin (m + 2) → ℝ≥0 ↦
          B_vec.indicator (fun _ ↦ (1 : ℝ)) (w ∘ Fin.castSucc) * h (w (Fin.last (m + 1)))) :=
        ((measurable_const.indicator hB_vec).comp hm_cs).mul
          (hh_meas.comp (measurable_pi_apply _))
      rw [integral_map hm_cast.aemeasurable hG₂_meas.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      have hφ_cs : φ₁ ((fun i ↦ w (Fin.castOrderIso hI_card.symm i)) ∘ Fin.castSucc) =
          Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0) (J₁.subset_insert (s + t))
            (fun r : I ↦ w ((I.orderIsoOfFin rfl).symm r)) := by
        funext r
        dsimp only [φ₁, Finset.restrict₂_def, Function.comp_apply]
        have he_eq : e₂ (e₁.symm r).castSucc = ⟨r.val, J₁.subset_insert (s + t) r.property⟩ := by
          apply Subtype.ext
          rw [he₂_cast_eq (e₁.symm r), e₁.apply_symm_apply]
        have hsym := congrArg (I.orderIsoOfFin rfl).symm he_eq
        exact congrArg w (((I.orderIsoOfFin rfl).symm_apply_apply _).symm.trans hsym)
      have hst_idx : Fin.castOrderIso hI_card.symm (Fin.last (m + 1)) =
          (I.orderIsoOfFin rfl).symm ⟨s + t, hst_mem⟩ := by
        have h1 : e₂ (Fin.last (m + 1)) = ⟨s + t, hst_mem⟩ := Subtype.ext he₂_last
        exact ((I.orderIsoOfFin rfl).symm_apply_apply _).symm.trans
          (congrArg (I.orderIsoOfFin rfl).symm h1)
      dsimp only [F₂]
      rw [hind_pre, hφ_cs, hst_idx]
    rw [hLHS, hRHS, cbiChainLaw_succ_succ]
    have ht_cs : (fun i : Fin (m + 2) ↦ (e₂ i).val) ∘ Fin.castSucc =
        fun i : Fin (m + 1) ↦ (e₁ i).val :=
      funext he₂_cast_eq
    have ht_diff : (e₂ (Fin.last (m + 1))).val - (e₂ (Fin.last m).castSucc).val = t := by
      rw [he₂_last, he₂_cast_eq (Fin.last m), he₁_last, add_tsub_cancel_left]
    rw [ht_cs, ht_diff]
    let μ₁ := cbiChainLaw P hcons x (m + 1) (fun i ↦ (e₁ i).val)
    let _ := isProbabilityMeasure_cbiChainLaw P hcons x (m + 1) (fun i ↦ (e₁ i).val)
    let K_step : (Fin (m + 1) → ℝ≥0) → Measure (Fin (m + 2) → ℝ≥0) := fun v ↦
      (cbiKernel P hcons t (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ≥0) v)
    have hK_meas : Measurable K_step := measurable_cbiStepKernel P hcons t m
    have hm_cs : Measurable (fun w : Fin (m + 2) → ℝ≥0 ↦ w ∘ Fin.castSucc) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    let G₂ : (Fin (m + 2) → ℝ≥0) → ℝ := fun w ↦
      B_vec.indicator (fun _ ↦ (1 : ℝ)) (w ∘ Fin.castSucc) * h (w (Fin.last (m + 1)))
    have hG₂_meas : Measurable G₂ :=
      ((measurable_const.indicator hB_vec).comp hm_cs).mul
        (hh_meas.comp (measurable_pi_apply _))
    have _ : IsProbabilityMeasure (μ₁.bind K_step) :=
      isProbabilityMeasure_bind hK_meas.aemeasurable (.of_forall fun v ↦ by
        let _ := isProbabilityMeasure_cbiKernel P hcons t (v (Fin.last m))
        have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 2) → ℝ≥0) :=
          measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
        exact (Measure.isProbabilityMeasure_map_iff hsnoc.aemeasurable).mpr inferInstance)
    have hG₂_int : Integrable G₂ (μ₁.bind K_step) :=
      Integrable.of_bound hG₂_meas.aestronglyMeasurable M₀ (Eventually.of_forall fun w ↦ by
        dsimp only [G₂]
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hw : w ∘ Fin.castSucc ∈ B_vec
        · simp only [Set.indicator_of_mem hw, abs_one, one_mul]
          exact (hh_bd _).trans (le_max_left M 0)
        · simp only [Set.indicator_of_notMem hw, abs_zero, zero_mul]
          exact le_max_right M 0)
    rw [Measure.integral_bind hK_meas.aemeasurable hG₂_int]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ≥0) v : ℝ≥0 → Fin (m + 2) → ℝ≥0) :=
      measurable_finSnoc_nnreal.comp (measurable_const.prodMk measurable_id)
    dsimp only [K_step]
    rw [integral_map hsnoc.aemeasurable hG₂_meas.aestronglyMeasurable]
    have hsimp_in : (fun y : ℝ≥0 ↦ G₂ (Fin.snoc (α := fun _ ↦ ℝ≥0) v y)) =
        fun y : ℝ≥0 ↦ B_vec.indicator (fun _ ↦ (1 : ℝ)) v * h y := by
      funext y
      dsimp only [G₂]
      have hcs : Fin.snoc (α := fun _ ↦ ℝ≥0) v y ∘ Fin.castSucc = v := by
        funext i
        simp
      rw [hcs, Fin.snoc_last]
    rw [hsimp_in, integral_const_mul]

theorem integral_cbiRawLaw_eval_add (P : CBIParams) (hcons : P.IsConservative)
    (x s t : ℝ≥0) {h : ℝ≥0 → ℝ} (hh_meas : Measurable h) {M : ℝ} (hh_bd : ∀ y, |h y| ≤ M) :
    ∫ ω, h (ω (s + t)) ∂(cbiRawLaw P hcons x) =
      ∫ ω, (∫ y, h y ∂(cbiKernel P hcons t (ω s))) ∂(cbiRawLaw P hcons x) := by
  have h1 := setIntegral_cylinder_cbiRawLaw_eval_add P hcons x s t
    (J := ∅) (fun _ hr ↦ (Finset.notMem_empty _ hr).elim) MeasurableSet.univ hh_meas hh_bd
  simpa [cylinder] using h1

/-- Discrete coordinate filtration generated by a monotone sequence `τ : ℕ → ℝ≥0` on
`ℝ≥0 → ℝ≥0`. -/
def cbiGridFiltration (τ : ℕ → ℝ≥0) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℝ≥0 → ℝ≥0)) where
  seq j := MeasurableSpace.comap
    (Finset.restrict (π := fun _ : ℝ≥0 ↦ ℝ≥0) ((Finset.range (j + 1)).image τ)) inferInstance
  mono' i j hij := by
    dsimp only
    have hsub : (Finset.range (i + 1)).image τ ⊆ (Finset.range (j + 1)).image τ :=
      Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1))
    have hcomp : Finset.restrict (π := fun _ : ℝ≥0 ↦ ℝ≥0) ((Finset.range (i + 1)).image τ) =
        (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ≥0) hsub) ∘
          Finset.restrict (π := fun _ : ℝ≥0 ↦ ℝ≥0) ((Finset.range (j + 1)).image τ) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ hsub).comap_le
  le' j := (Finset.measurable_restrict _).comap_le

private lemma cbiGridFiltration_apply (τ : ℕ → ℝ≥0) (j : ℕ) :
    cbiGridFiltration τ j = MeasurableSpace.comap
      (Finset.restrict (π := fun _ : ℝ≥0 ↦ ℝ≥0) ((Finset.range (j + 1)).image τ))
      inferInstance := rfl

/-- Along any monotone sequence `τ : ℕ → ℝ≥0` bounded by `N : ℝ≥0`, the exponential Riccati
observable `j ↦ exp(-cbiPhi(N - τ j, lam) - ω(τ j) * cbiPsi(N - τ j, lam))` (`0 ≤ lam`) is a
martingale under `(cbiGridFiltration τ, cbiRawLaw P hcons x)`. -/
theorem martingale_cbiRawExp_grid (P : CBIParams) (hcons : P.IsConservative) (x N : ℝ≥0)
    {lam : ℝ} (hlam : 0 ≤ lam) {τ : ℕ → ℝ≥0} (hτ_mono : Monotone τ) (hτ_le : ∀ j, τ j ≤ N) :
    Martingale
      (fun j (ω : ℝ≥0 → ℝ≥0) ↦
        Real.exp (-cbiPhi P hcons (N - τ j) lam - (ω (τ j) : ℝ) * cbiPsi P hcons (N - τ j) lam))
      (cbiGridFiltration τ) (cbiRawLaw P hcons x) := by
  let _ := isProbabilityMeasure_cbiRawLaw P hcons x
  let M_proc : ℕ → (ℝ≥0 → ℝ≥0) → ℝ := fun j ω ↦
    Real.exp (-cbiPhi P hcons (N - τ j) lam - (ω (τ j) : ℝ) * cbiPsi P hcons (N - τ j) lam)
  have hM_meas_j : ∀ j : ℕ, Measurable[cbiGridFiltration τ j] (M_proc j) := fun j ↦ by
    let J_j : Finset ℝ≥0 := (Finset.range (j + 1)).image τ
    have hmem : τ j ∈ J_j := Finset.mem_image_of_mem τ (Finset.mem_range.mpr (Nat.lt_succ_self j))
    let g_j : (∀ _ : J_j, ℝ≥0) → ℝ := fun u ↦
      Real.exp (-cbiPhi P hcons (N - τ j) lam -
        (u ⟨τ j, hmem⟩ : ℝ) * cbiPsi P hcons (N - τ j) lam)
    have hg_meas : Measurable g_j := by
      dsimp only [g_j]
      fun_prop
    have heq : M_proc j = g_j ∘ J_j.restrict := rfl
    rw [heq]
    exact hg_meas.comp (Measurable.of_comap_le (by rw [cbiGridFiltration_apply]))
  have hM_adp : StronglyAdapted (cbiGridFiltration τ) M_proc :=
    fun j ↦ (hM_meas_j j).stronglyMeasurable
  have hM_int : ∀ j : ℕ, Integrable (M_proc j) (cbiRawLaw P hcons x) := fun j ↦
    Integrable.of_bound ((hM_adp j).mono ((cbiGridFiltration τ).le j)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        dsimp only [M_proc]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (by nlinarith [cbiPhi_nonneg P hcons (N - τ j) lam,
            cbiPsi_nonneg P hcons (N - τ j) lam, (ω (τ j)).coe_nonneg]))
  refine ⟨hM_adp, fun {i j} hij ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((cbiGridFiltration τ).le i) (hM_int j)
    (fun s _ _ ↦ (hM_int i).integrableOn) (fun A hA _ ↦ ?_)
    (hM_adp i).aestronglyMeasurable).symm
  have hA_meas : MeasurableSet A := ((cbiGridFiltration τ).le i) A hA
  have hA' : MeasurableSet[MeasurableSpace.comap
      ((Finset.range (i + 1)).image τ).restrict inferInstance] A := by
    rwa [← cbiGridFiltration_apply]
  obtain ⟨B, hB, rfl⟩ := hA'
  let J_i : Finset ℝ≥0 := (Finset.range (i + 1)).image τ
  have hJi_le : ∀ r ∈ J_i, r ≤ τ i := fun r hr ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact hτ_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
  let h_j : ℝ≥0 → ℝ := fun y ↦
    Real.exp (-cbiPhi P hcons (N - τ j) lam - (y : ℝ) * cbiPsi P hcons (N - τ j) lam)
  have hh_meas : Measurable h_j := by
    dsimp only [h_j]
    fun_prop
  have hh_bd : ∀ y : ℝ≥0, |h_j y| ≤ 1 := fun y ↦ by
    dsimp only [h_j]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (by nlinarith [cbiPhi_nonneg P hcons (N - τ j) lam,
        cbiPsi_nonneg P hcons (N - τ j) lam, y.coe_nonneg])
  have hadd_ij : τ i + (τ j - τ i) = τ j := add_tsub_cancel_of_le (hτ_mono hij)
  have hcyl := setIntegral_cylinder_cbiRawLaw_eval_add P hcons x (τ i) (τ j - τ i)
    hJi_le hB hh_meas hh_bd
  change ∫ ω in cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J_i B, M_proc i ω ∂(cbiRawLaw P hcons x) =
    ∫ ω in cylinder (α := fun _ : ℝ≥0 ↦ ℝ≥0) J_i B, M_proc j ω ∂(cbiRawLaw P hcons x)
  have hrhs_eq : (fun ω : ℝ≥0 → ℝ≥0 ↦ M_proc j ω) = fun ω ↦ h_j (ω (τ i + (τ j - τ i))) := by
    funext ω
    dsimp only [M_proc, h_j]
    rw [hadd_ij]
  rw [hrhs_eq, hcyl]
  refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
  have hinner : ∫ y : ℝ≥0, h_j y ∂(cbiKernel P hcons (τ j - τ i) (ω (τ i))) = M_proc i ω := by
    have hsplit : h_j = fun y : ℝ≥0 ↦ Real.exp (-cbiPhi P hcons (N - τ j) lam) *
        Real.exp (-cbiPsi P hcons (N - τ j) lam * (y : ℝ)) := funext fun y ↦ by
      dsimp only [h_j]
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [hsplit, integral_const_mul,
      integral_exp_neg_mul_cbiKernel P hcons (τ j - τ i) (ω (τ i))
        (cbiPsi_nonneg P hcons (N - τ j) lam),
      ← Real.exp_add]
    have htime_add : (N - τ j) + (τ j - τ i) = N - τ i := by
      apply NNReal.eq
      rw [NNReal.coe_add, NNReal.coe_sub (hτ_le j), NNReal.coe_sub (hτ_mono hij),
        NNReal.coe_sub (hτ_le i)]
      ring
    dsimp only [M_proc]
    rw [← htime_add, cbiPhi_add P hcons (N - τ j) (τ j - τ i) hlam,
      cbiPsi_add P hcons (N - τ j) (τ j - τ i) hlam]
    exact congrArg Real.exp (by ring)
  exact hinner.symm

end ProbabilityTheory

end
