/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.FiltrationEnlargement.Basic
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.Girsanov

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.Sup

/-!
# Girsanov's Theorem Under Enlarged Filtrations and Initial Independence

This module extends Girsanov's change-of-measure theorem
(`PaperLib.Probability.StochasticCalculus.Girsanov`) to enlarged filtrations via independent
filtration joins (`PaperLib.Probability.FiltrationEnlargement.Basic`) and establishes
initial-$\sigma$-algebra invariance and process decoupling under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Constant-filtration helpers** (`PaperLib.MeasureTheory.Filtration.const_def`,
   `PaperLib.MeasureTheory.Filtration.iSup_const_eq`,
   `PaperLib.MeasureTheory.Filtration.indep_iSup_const_iff`):
   API bridging Mathlib's `MeasureTheory.Filtration.const` with independent filtration joins.
2. **Brownian invariance under independent enlargement**
   (`PaperLib.IsFilteredPreBrownianReal.sup_of_indep`,
   `PaperLib.IsFilteredPreBrownianReal.sup_const_of_indep`):
   a filtered pre-Brownian motion `(ℱ, W, P)` remains a filtered pre-Brownian motion under any
   independent join `ℱ ⊔ ℋ` and, in particular, under an independent initial enlargement
   `ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀`, proved via complex Lévy exponential martingales.
3. **Full-process independence from `ℱ 0`**
   (`PaperLib.IsFilteredPreBrownianReal.indep_eval_zero`,
   `PaperLib.IsFilteredPreBrownianReal.indep_comap_fin_of_monotone`,
   `PaperLib.IsFilteredPreBrownianReal.indep_comap_fin`,
   `PaperLib.IsFilteredPreBrownianReal.indep_process_zero`,
   `PaperLib.IsFilteredPreBrownianReal.indepFun_process_of_measurable_zero`):
   every filtered pre-Brownian process `ω ↦ (t ↦ W t ω)` is independent of `ℱ 0` and of any
   `ℱ 0`-measurable random variable.
4. **Initial-$\sigma$-algebra invariance and Girsanov decoupling**
   (`PaperLib.IsFilteredPreBrownianReal.girsanovMeasure_eq_on_zero`,
   `PaperLib.IsFilteredPreBrownianReal.girsanovMeasure_trim_zero_eq`,
   `PaperLib.IsFilteredPreBrownianReal.map_girsanovMeasure_eq_of_measurable_zero`,
   `PaperLib.IsFilteredPreBrownianReal.integrable_girsanovMeasure_iff_of_stronglyMeasurable_zero`,
   `PaperLib.IsFilteredPreBrownianReal.integral_girsanovMeasure_eq_of_stronglyMeasurable_zero`,
   `PaperLib.IsFilteredPreBrownianReal.isPreBrownianReal_girsanovMeasure_of_measurable_zero`,
   `PaperLib.IsFilteredPreBrownianReal.isBrownianReal_girsanovMeasure_of_measurable_zero`,
   `PaperLib.IsFilteredPreBrownianReal.indep_process_girsanovDrift_zero`,
   `PaperLib.IsFilteredPreBrownianReal.indepFun_process_girsanovDrift_of_measurable_zero`,
   `PaperLib.IsFilteredPreBrownianReal.initialEnlarge_girsanov_of_bdd_on_Ioc`):
   when `Z_{· ∧ T}` is an `(ℱ, P)`-martingale, `Q = girsanovMeasure P (hW.stochasticExp H) T`
   agrees identically with `P` on `ℱ 0`, preserves laws and Bochner integrals of `ℱ 0`-measurable
   observables (as well as the pre-Brownian / Brownian property of `ℱ 0`-measurable processes), and
   renders the entire drift-compensated Brownian path `W^H` independent of `ℱ 0` under `Q`.
5. **Sharpness counterexample**
   (`PaperLib.ProbabilityTheory.exists_not_isFilteredPreBrownianReal_enlarged_filtration`):
   on `SingleWienerSpace`, enlarging `singleWienerFiltration` by the non-independent `ℱ 1` breaks
   `IsFilteredPreBrownianReal` (complemented by a private two-Wiener decoupling witness).

## Main results

* `PaperLib.MeasureTheory.Filtration.const_def`,
  `PaperLib.MeasureTheory.Filtration.iSup_const_eq`,
  `PaperLib.MeasureTheory.Filtration.indep_iSup_const_iff`
* `PaperLib.IsFilteredPreBrownianReal.sup_of_indep`,
  `PaperLib.IsFilteredPreBrownianReal.sup_const_of_indep`
* `PaperLib.IsFilteredPreBrownianReal.indep_eval_zero`,
  `PaperLib.IsFilteredPreBrownianReal.indep_comap_fin_of_monotone`,
  `PaperLib.IsFilteredPreBrownianReal.indep_comap_fin`,
  `PaperLib.IsFilteredPreBrownianReal.indep_process_zero`,
  `PaperLib.IsFilteredPreBrownianReal.indepFun_process_of_measurable_zero`
* `PaperLib.IsFilteredPreBrownianReal.girsanovMeasure_eq_on_zero`,
  `PaperLib.IsFilteredPreBrownianReal.girsanovMeasure_trim_zero_eq`,
  `PaperLib.IsFilteredPreBrownianReal.map_girsanovMeasure_eq_of_measurable_zero`,
  `PaperLib.IsFilteredPreBrownianReal.integrable_girsanovMeasure_iff_of_stronglyMeasurable_zero`,
  `PaperLib.IsFilteredPreBrownianReal.integral_girsanovMeasure_eq_of_stronglyMeasurable_zero`,
  `PaperLib.IsFilteredPreBrownianReal.isPreBrownianReal_girsanovMeasure_of_measurable_zero`,
  `PaperLib.IsFilteredPreBrownianReal.isBrownianReal_girsanovMeasure_of_measurable_zero`,
  `PaperLib.IsFilteredPreBrownianReal.indep_process_girsanovDrift_zero`,
  `PaperLib.IsFilteredPreBrownianReal.indepFun_process_girsanovDrift_of_measurable_zero`,
  `PaperLib.IsFilteredPreBrownianReal.initialEnlarge_girsanov_of_bdd_on_Ioc`
* `PaperLib.ProbabilityTheory.exists_not_isFilteredPreBrownianReal_enlarged_filtration`

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd edition, Grundlehren der
  mathematischen Wissenschaften 293, Springer, Berlin, 1999 (`doi:10.1007/978-3-662-06400-9`).
* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Stochastic
  Modelling and Applied Probability 21, Springer, Berlin, 2005 (`doi:10.1007/978-3-662-10061-5`).
* I. V. Girsanov, *On Transforming a Certain Class of Stochastic Processes by Absolutely Continuous
  Substitution of Measures*, *Theory of Probability and Its Applications* 5 (1960), 285–301
  (`doi:10.1137/1105027`).
* C. Doléans-Dade, *Quelques applications de la formule de changement de variables pour les
  semimartingales*, *Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete* 16 (1970),
  181–194 (`doi:10.1007/bf00534595`).
* Alberto Lanconelli, Ramiro Scorolli, *A small time approximation for the solution to the Zakai
  Equation*, arXiv:2105.12416 (2021) (source licensed under CC BY 4.0).

## Tags

Girsanov theorem, filtration enlargement, Brownian motion, initial independence
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib

/-! ### 1. Constant-Filtration and Initial-Enlargement Helpers -/

namespace MeasureTheory.Filtration

section ConstFiltration

/-- Definitional characterization of Mathlib's constant filtration `Filtration.const`. -/
theorem const_def {Ω : Type*} (I : Type*) [Preorder I] (m₀ : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ) :
    Filtration.const I m₀ hm₀ = ⟨fun _ ↦ m₀, monotone_const, fun _ ↦ hm₀⟩ := rfl

variable {Ω I : Type*} {m₀ mΩ : MeasurableSpace Ω}

/-- Over a nonempty index type, the supremum of the constant filtration equals `m₀`. -/
theorem iSup_const_eq [Preorder I] [Nonempty I] (hm₀ : m₀ ≤ mΩ) :
    (⨆ s : I, Filtration.const I m₀ hm₀ s) = m₀ := by
  simp

/-- Independence from `⨆ s, Filtration.const I m₀ hm₀ s` reduces to independence from `m₀`. -/
theorem indep_iSup_const_iff [Preorder I] [Nonempty I] {ℱ : Filtration I mΩ}
    (hm₀ : m₀ ≤ mΩ) {P : Measure Ω} :
    Indep (⨆ s, ℱ s) (⨆ s, Filtration.const I m₀ hm₀ s) P ↔ Indep (⨆ s, ℱ s) m₀ P := by
  rw [iSup_const_eq]

end ConstFiltration

end MeasureTheory.Filtration

/-! ### 2. Brownian Invariance Under Independent Enlargement and Process Independence -/

namespace IsFilteredPreBrownianReal

section EnlargementAndProcessIndep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- A filtered pre-Brownian motion `(ℱ, W, P)` remains a filtered pre-Brownian motion under any
independent filtration join `ℱ ⊔ ℋ`. -/
theorem sup_of_indep (hW : IsFilteredPreBrownianReal ℱ W P) {ℋ : Filtration ℝ≥0 mΩ}
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) :
    IsFilteredPreBrownianReal (ℱ ⊔ ℋ) W P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadp : Adapted (ℱ ⊔ ℋ) W := fun t ↦
    (hW.adapted t).mono (le_sup_left (a := ℱ) (b := ℋ) t) le_rfl
  refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp
    hW.eval_zero_ae_eq_zero).mpr fun θ ↦ ?_
  exact (hW.martingale_levyComplexExp θ).sup_left_of_indep hInd

/-- A filtered pre-Brownian motion `(ℱ, W, P)` remains a filtered pre-Brownian motion under initial
enlargement by any sub-$\sigma$-algebra `m₀` independent of `⨆ s, ℱ s`. -/
theorem sup_const_of_indep {m₀ : MeasurableSpace Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hm₀ : m₀ ≤ mΩ) (hInd : Indep (⨆ s, ℱ s) m₀ P) :
    IsFilteredPreBrownianReal (ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀) W P :=
  sup_of_indep hW ((MeasureTheory.Filtration.indep_iSup_const_iff hm₀).mpr hInd)

private lemma indep_comap_comp_of_indep {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {P : Measure Ω}
    {m₀ : MeasurableSpace Ω} {f : Ω → α} {g : α → β} (hg : Measurable g)
    (hind : Indep (MeasurableSpace.comap f mα) m₀ P) :
    Indep (MeasurableSpace.comap (g ∘ f) mβ) m₀ P := by
  refine indep_of_indep_of_le_left hind ?_
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

private lemma comap_finset_mono {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {F G : Finset ℝ≥0}
    (hFG : F ⊆ G) :
    MeasurableSpace.comap (fun ω (t : F) ↦ W t.val ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : G) ↦ W t.val ω) inferInstance := by
  have hcomp : (fun ω (t : F) ↦ W t.val ω) =
      (fun (x : G → ℝ) (t : F) ↦ x ⟨t.val, hFG t.property⟩) ∘ (fun ω (t : G) ↦ W t.val ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comap_le

/-- Each fixed-time value `W t` of a filtered pre-Brownian motion is independent of `ℱ 0`. -/
theorem indep_eval_zero (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (W t) inferInstance) (ℱ 0) P := by
  have h0 := hW.eval_zero_ae_eq_zero
  have hind := hW.indep_sub (zero_le : (0 : ℝ≥0) ≤ t)
  rw [Indep_iff] at hind ⊢
  rintro _ A ⟨B, hB, rfl⟩ hA
  have hae : (W t ⁻¹' B : Set Ω) =ᵐ[P] ((W t - W 0) ⁻¹' B : Set Ω) :=
    h0.mono fun ω hω ↦ by simp [hω]
  have hae_inter : ((W t ⁻¹' B) ∩ A : Set Ω) =ᵐ[P] (((W t - W 0) ⁻¹' B) ∩ A : Set Ω) :=
    h0.mono fun ω hω ↦ by simp [hω]
  rw [measure_congr hae_inter, measure_congr hae]
  exact hind ((W t - W 0) ⁻¹' B) A ⟨B, hB, rfl⟩ hA

/-- Any monotone finite-time tuple `ω ↦ (W (t i) ω)_{i : Fin n}` is independent of `ℱ 0`. -/
theorem indep_comap_fin_of_monotone (hW : IsFilteredPreBrownianReal ℱ W P) :
    ∀ {n : ℕ} {t : Fin n → ℝ≥0}, Monotone t →
      Indep (MeasurableSpace.comap (fun ω i ↦ W (t i) ω) inferInstance) (ℱ 0) P
  | 0, t, _ => by
    have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
    have hconst : (fun ω (i : Fin 0) ↦ W (t i) ω) = fun _ i ↦ Fin.elim0 i := by
      ext ω i; exact Fin.elim0 i
    rw [hconst, MeasurableSpace.comap_const]
    exact indep_bot_left (ℱ 0)
  | 1, t, _ => by
    have hcomp : (fun ω (i : Fin 1) ↦ W (t i) ω) = (fun x (_ : Fin 1) ↦ x) ∘ W (t 0) := by
      ext ω i; rw [Fin.eq_zero i]; rfl
    rw [hcomp]
    exact indep_comap_comp_of_indep (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (indep_eval_zero hW (t 0))
  | k + 2, t, ht => by
    have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
    -- Step 1: Apply the inductive hypothesis to the prefix `t'`.
    let t' : Fin (k + 1) → ℝ≥0 := fun i ↦ t i.castSucc
    have ht' : Monotone t' := fun i j hij ↦ ht hij
    have ih := indep_comap_fin_of_monotone hW ht'
    let s : ℝ≥0 := t (Fin.last k).castSucc
    let u : ℝ≥0 := t (Fin.last (k + 1))
    have hsu : s ≤ u := ht (Fin.le_last _)
    -- Step 2: Combine `σ(W(t' ·))` with the independent increment `W u - W s`.
    have hm₁_Fs : MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ≤ ℱ s := by
      refine @Measurable.comap_le Ω (Fin (k + 1) → ℝ) (ℱ s) inferInstance _ ?_
      rw [@measurable_pi_iff Ω (Fin (k + 1)) (fun _ ↦ ℝ) (ℱ s) inferInstance]
      intro i
      exact (hW.adapted (t' i)).mono (ℱ.mono (ht' (Fin.le_last i))) le_rfl
    have hm₁_mΩ : MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ≤ mΩ :=
      hm₁_Fs.trans (ℱ.le s)
    have hWus : Measurable[mΩ] (W u - W s) :=
      ((hW.adapted u).mono (ℱ.le u) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
    have hWus_ind : Indep (MeasurableSpace.comap (W u - W s) inferInstance)
        (MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ⊔ ℱ 0) P :=
      indep_of_indep_of_le_right (hW.indep_sub hsu)
        (sup_le hm₁_Fs (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)))
    have hsup : Indep (MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ⊔
        MeasurableSpace.comap (W u - W s) inferInstance) (ℱ 0) P :=
      ih.sup_left hWus_ind hm₁_mΩ hWus.comap_le (ℱ.le 0)
    -- Step 3: Recover `W(t ·)` measurability relative to `σ(W(t' ·)) ⊔ σ(W u - W s)`.
    refine indep_of_indep_of_le_left hsup
      (@Measurable.comap_le Ω (Fin (k + 2) → ℝ)
        (MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ⊔
          MeasurableSpace.comap (W u - W s) inferInstance) inferInstance _ ?_)
    rw [@measurable_pi_iff Ω (Fin (k + 2)) (fun _ ↦ ℝ)
      (MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ⊔
        MeasurableSpace.comap (W u - W s) inferInstance) inferInstance]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have heq : (fun ω ↦ W (t (Fin.last (k + 1))) ω) =
          fun ω ↦ (W u ω - W s ω) + W (t' (Fin.last k)) ω := by
        ext ω; simp [s, u, t']
      rw [heq]
      have hsub_m : Measurable[MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ⊔
          MeasurableSpace.comap (W u - W s) inferInstance] (fun ω ↦ W u ω - W s ω) :=
        (comap_measurable (W u - W s)).mono le_sup_right le_rfl
      have hlast_m : Measurable[MeasurableSpace.comap (fun ω i ↦ W (t' i) ω) inferInstance ⊔
          MeasurableSpace.comap (W u - W s) inferInstance] (fun ω ↦ W (t' (Fin.last k)) ω) :=
        ((measurable_pi_apply (Fin.last k)).comp
          (comap_measurable (fun ω l ↦ W (t' l) ω))).mono le_sup_left le_rfl
      exact hsub_m.add hlast_m
    · exact ((measurable_pi_apply j).comp
        (comap_measurable (fun ω l ↦ W (t' l) ω))).mono le_sup_left le_rfl

/-- Every finite-time tuple `ω ↦ (W (t i) ω)_{i : Fin n}` of a filtered pre-Brownian motion is
independent of `ℱ 0`. -/
theorem indep_comap_fin (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} (t : Fin n → ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω i ↦ W (t i) ω) inferInstance) (ℱ 0) P := by
  let σ := Tuple.sort t
  have hind := indep_comap_fin_of_monotone hW (Tuple.monotone_sort t)
  have hcomp : (fun ω i ↦ W (t i) ω) =
      (fun (x : Fin n → ℝ) i ↦ x (σ.symm i)) ∘ (fun ω i ↦ W ((t ∘ σ) i) ω) := by
    ext ω i; simp [Function.comp_apply]
  rw [hcomp]
  exact indep_comap_comp_of_indep
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hind

/-- The entire path process `ω ↦ (t ↦ W t ω)` of a filtered pre-Brownian motion is independent of
`ℱ 0`. -/
theorem indep_process_zero (hW : IsFilteredPreBrownianReal ℱ W P) :
    Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W t ω) inferInstance) (ℱ 0) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let mFin (F : Finset ℝ≥0) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (t : F) ↦ W t.val ω) inferInstance
  -- Step 1: Express the path σ-algebra as the directed supremum of finite restrictions.
  have hsup : (⨆ F : Finset ℝ≥0, mFin F) =
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W t ω) inferInstance := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun F ↦ ?_
      have hcomp : (fun ω (t : F) ↦ W t.val ω) = F.restrict ∘ (fun ω (t : ℝ≥0) ↦ W t ω) := rfl
      dsimp only [mFin]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Finset.measurable_restrict F).comap_le
    · rw [MeasurableSpace.comap_process_pi]
      refine iSup_le fun t ↦ le_trans ?_ (le_iSup mFin {t})
      have hcomp : W t =
          (fun (x : ({t} : Finset ℝ≥0) → ℝ) ↦ x ⟨t, Finset.mem_singleton_self t⟩) ∘
            (fun ω (u : ({t} : Finset ℝ≥0)) ↦ W u.val ω) := rfl
      dsimp only [mFin]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  -- Step 2: Lift independence from finite restrictions to the directed supremum.
  rw [← hsup]
  refine indep_iSup_of_directed_le (fun F ↦ ?_) (fun F ↦ ?_) (ℱ.le 0) fun F₁ F₂ ↦ ?_
  · let e : F ≃ Fin F.card := F.equivFin
    have hcomp : (fun ω (t : F) ↦ W t.val ω) =
        (fun (x : Fin F.card → ℝ) t ↦ x (e t)) ∘ (fun ω i ↦ W (e.symm i).val ω) := by
      ext ω t; simp
    rw [show mFin F = MeasurableSpace.comap (fun ω (t : F) ↦ W t.val ω) inferInstance from rfl,
      hcomp]
    exact indep_comap_comp_of_indep
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      (indep_comap_fin hW (fun i ↦ (e.symm i).val))
  · exact Measurable.comap_le
      (measurable_pi_iff.mpr fun t ↦ (hW.adapted t.val).mono (ℱ.le t.val) le_rfl)
  · exact ⟨F₁ ∪ F₂, comap_finset_mono W Finset.subset_union_left,
      comap_finset_mono W Finset.subset_union_right⟩

/-- The entire path process `ω ↦ (t ↦ W t ω)` of a filtered pre-Brownian motion is independent of
every `ℱ 0`-measurable random variable `ξ`. -/
theorem indepFun_process_of_measurable_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) :
    IndepFun (fun ω (t : ℝ≥0) ↦ W t ω) ξ P :=
  (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right (indep_process_zero hW) hξ.comap_le)

end EnlargementAndProcessIndep

/-! ### 3. Girsanov Initial-σ-Algebra Invariance and Decoupling -/

section GirsanovZeroAgreementAndDecoupling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H : ℝ≥0 → Ω → ℝ}

/-- Whenever `t ↦ hW.stochasticExp H (min t T)` is an `(ℱ, P)`-martingale, the Girsanov measure
`girsanovMeasure P (hW.stochasticExp H) T` agrees identically with `P` on `ℱ 0`. -/
theorem girsanovMeasure_eq_on_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    girsanovMeasure P (hW.stochasticExp H) T A = P A := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z := hW.stochasticExp H
  have hAm : MeasurableSet A := ℱ.le 0 A hA
  have hZT_int : Integrable (Z T) P := by
    dsimp only [Z]
    simpa only [min_self] using hZ_mart.integrable T
  have hZT_nn : ∀ᵐ ω ∂P, 0 ≤ Z T ω := .of_forall fun ω ↦ (hW.stochasticExp_pos H T ω).le
  have hmart_eq : ∫ ω in A, Z T ω ∂P = ∫ ω in A, Z 0 ω ∂P := by
    have heq := hZ_mart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) hA
    dsimp only [Z]
    simpa only [min_self, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)] using heq.symm
  have hint_eq : ∫ ω in A, Z T ω ∂P = P.real A := by
    rw [hmart_eq, setIntegral_congr_ae hAm ((hW.stochasticExp_zero_time_ae_eq hc hH).mono
      fun ω hω _ ↦ hω)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rw [girsanovMeasure_apply P Z T hAm,
    ← ofReal_integral_eq_lintegral_ofReal hZT_int.integrableOn (ae_restrict_of_ae hZT_nn),
    hint_eq, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P A)]

/-- The restriction (`Measure.trim`) of `girsanovMeasure P (hW.stochasticExp H) T` to `ℱ 0` equals
`P.trim (ℱ.le 0)`. -/
theorem girsanovMeasure_trim_zero_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P) :
    (girsanovMeasure P (hW.stochasticExp H) T).trim (ℱ.le 0) = P.trim (ℱ.le 0) := by
  refine @Measure.ext Ω (ℱ 0) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq (ℱ.le 0) hA, trim_measurableSet_eq (ℱ.le 0) hA,
    girsanovMeasure_eq_on_zero hW hc hH hZ_mart hA]

/-- Every `ℱ 0`-measurable random variable `ξ` has the same law under
`girsanovMeasure P (hW.stochasticExp H) T` as under `P`. -/
theorem map_girsanovMeasure_eq_of_measurable_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) :
    (girsanovMeasure P (hW.stochasticExp H) T).map ξ = P.map ξ := by
  have hξm : Measurable ξ := hξ.mono (ℱ.le 0) le_rfl
  ext s hs
  rw [Measure.map_apply hξm hs, Measure.map_apply hξm hs,
    girsanovMeasure_eq_on_zero hW hc hH hZ_mart (hξ hs)]

/-- `ℱ 0`-strongly measurable functions are integrable under
`girsanovMeasure P (hW.stochasticExp H) T` if and only if they are integrable under `P`. -/
theorem integrable_girsanovMeasure_iff_of_stronglyMeasurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : StronglyMeasurable[ℱ 0] f) :
    Integrable f (girsanovMeasure P (hW.stochasticExp H) T) ↔ Integrable f P := by
  have htrim := girsanovMeasure_trim_zero_eq hW hc hH hZ_mart
  have hfa : StronglyMeasurable f := hf.mono (ℱ.le 0)
  have hnorm_m : Measurable[ℱ 0] (fun ω ↦ ‖f ω‖ₑ) := hf.eNorm
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ∂(girsanovMeasure P (hW.stochasticExp H) T) = ∫⁻ ω, ‖f ω‖ₑ ∂P := by
    rw [← lintegral_trim (ℱ.le 0) hnorm_m, htrim, lintegral_trim (ℱ.le 0) hnorm_m]
  rw [Integrable, Integrable, HasFiniteIntegral, HasFiniteIntegral, hlint]
  simp only [hfa.aestronglyMeasurable, true_and]

/-- Bochner integrals of `ℱ 0`-strongly measurable functions agree under
`girsanovMeasure P (hW.stochasticExp H) T` and `P`. -/
theorem integral_girsanovMeasure_eq_of_stronglyMeasurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    (hf : StronglyMeasurable[ℱ 0] f) :
    ∫ ω, f ω ∂(girsanovMeasure P (hW.stochasticExp H) T) = ∫ ω, f ω ∂P := by
  rw [integral_trim (ℱ.le 0) hf, girsanovMeasure_trim_zero_eq hW hc hH hZ_mart,
    ← integral_trim (ℱ.le 0) hf]

/-- Any `ℱ 0`-measurable pre-Brownian motion `B` under `P` remains pre-Brownian under
`girsanovMeasure P (hW.stochasticExp H) T`. -/
theorem isPreBrownianReal_girsanovMeasure_of_measurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable[ℱ 0] (B t)) :
    IsPreBrownianReal B (girsanovMeasure P (hW.stochasticExp H) T) where
  hasLaw I := by
    let ξ : Ω → (I → ℝ) := fun ω ↦ I.restrict (B · ω)
    have hξ : Measurable[ℱ 0] ξ :=
      (@measurable_pi_iff Ω I (fun _ ↦ ℝ) (ℱ 0) inferInstance ξ).mpr fun i ↦ hBm i.val
    have hξm : Measurable ξ := hξ.mono (ℱ.le 0) le_rfl
    refine ⟨hξm.aemeasurable, ?_⟩
    rw [map_girsanovMeasure_eq_of_measurable_zero hW hc hH hZ_mart hξ, (hB.hasLaw I).map_eq]

/-- Any `ℱ 0`-measurable Brownian motion `B` under `P` remains a Brownian motion under
`girsanovMeasure P (hW.stochasticExp H) T`. -/
theorem isBrownianReal_girsanovMeasure_of_measurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable[ℱ 0] (B t)) :
    IsBrownianReal B (girsanovMeasure P (hW.stochasticExp H) T) :=
  ⟨isPreBrownianReal_girsanovMeasure_of_measurable_zero hW hc hH hZ_mart hB.toIsPreBrownianReal hBm,
    girsanovMeasure_absolutelyContinuous P (hW.stochasticExp H) T hB.cont⟩

/-- Under `girsanovMeasure P (hW.stochasticExp H) T`, the entire Girsanov-drifted Brownian path
`ω ↦ (t ↦ girsanovDrift W H T t ω)` is independent of `ℱ 0`. -/
theorem indep_process_girsanovDrift_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P) :
    Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ girsanovDrift W H T t ω) inferInstance)
      (ℱ 0) (girsanovMeasure P (hW.stochasticExp H) T) := by
  obtain ⟨_, _, _, hW_q⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart
  exact indep_process_zero hW_q

/-- Under `girsanovMeasure P (hW.stochasticExp H) T`, the entire Girsanov-drifted Brownian path
`ω ↦ (t ↦ girsanovDrift W H T t ω)` is independent of every `ℱ 0`-measurable random variable `ξ`. -/
theorem indepFun_process_girsanovDrift_of_measurable_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    {E : Type*} [MeasurableSpace E] {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) :
    IndepFun (fun ω (t : ℝ≥0) ↦ girsanovDrift W H T t ω) ξ
      (girsanovMeasure P (hW.stochasticExp H) T) := by
  obtain ⟨_, _, _, hW_q⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart
  exact indepFun_process_of_measurable_zero hW_q hξ

end GirsanovZeroAgreementAndDecoupling

section InitialEnlargementSpecialization

/-- **Bounded-Drift Initial-Enlargement Girsanov Theorem**: given a continuous filtered Brownian
motion `(ℱ, W, P)`, an independent sub-$\sigma$-algebra `m₀ ≤ mΩ` with `Indep (⨆ s, ℱ s) m₀ P`,
and a drift `H` locally Brownian-integrable for the enlarged filtration
`ℱ' := ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀` and uniformly bounded by `K` on `(0, T] × Ω`, the
Girsanov measure `Q` is a probability measure mutually absolutely continuous with `P` under which:
1. `W' := girsanovDrift W H T` is a continuous `ℱ'`-Brownian motion (`IsFilteredPreBrownianReal`
   and `IsBrownianReal`),
2. `Q` agrees identically with `P` on `m₀`,
3. every `m₀`-measurable random variable `ξ` preserves its law (`Q.map ξ = P.map ξ`) and is
   independent of the full drifted Brownian path `W'` under `Q`, and
4. `MeasurableSpace.comap (fun ω t ↦ W' t ω) inferInstance` is independent of `m₀` under `Q`. -/
theorem initialEnlarge_girsanov_of_bdd_on_Ioc
    {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hm₀ : m₀ ≤ mΩ) (hInd : Indep (⨆ s, ℱ s) m₀ P)
    {H : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hH : LocallyBrownianIntegrable (ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀) P H)
    {K : ℝ} (hbdd : ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H s ω| ≤ K) :
    let ℱ' := ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀
    let Q := girsanovMeasure P ((sup_const_of_indep hW hm₀ hInd).stochasticExp H) T
    let W' := girsanovDrift W H T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ' W' Q ∧ IsBrownianReal W' Q ∧
      (∀ A, MeasurableSet[m₀] A → Q A = P A) ∧
      (∀ {E : Type*} [MeasurableSpace E] (ξ : Ω → E), Measurable[m₀] ξ →
        Q.map ξ = P.map ξ ∧ IndepFun (fun ω (t : ℝ≥0) ↦ W' t ω) ξ Q) ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W' t ω) inferInstance) m₀ Q := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ℱ' := ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀
  have hW' : IsFilteredPreBrownianReal ℱ' W P := sup_const_of_indep hW hm₀ hInd
  let Q := girsanovMeasure P (hW'.stochasticExp H) T
  let W' := girsanovDrift W H T
  -- Step 1: Establish martingale property and unit normalization of the stochastic exponential.
  have hZ_mart : Martingale (fun t ↦ hW'.stochasticExp H (min t T)) ℱ' P :=
    (hW'.martingale_stochasticExp_of_bdd_on_Ioc hc hH T hbdd).2.2.1
  have hZ_int : Integrable (hW'.stochasticExp H T) P := by
    simpa only [min_self] using hZ_mart.integrable T
  have hZ_one : ∫ ω, hW'.stochasticExp H T ω ∂P = 1 := by
    have hZ_mart_eq := hZ_mart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [setIntegral_univ, min_self, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)] at hZ_mart_eq
    rw [← hZ_mart_eq, integral_congr_ae (hW'.stochasticExp_zero_time_ae_eq hc hH)]
    simp
  -- Step 2: Deduce mutual absolute continuity, probability measure, and Girsanov Brownian property.
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_girsanovMeasure hZ_int
      (.of_forall fun ω ↦ (hW'.stochasticExp_pos H T ω).le) hZ_one
  have hQP : Q ≪ P := girsanovMeasure_absolutelyContinuous P (hW'.stochasticExp H) T
  have hPQ : P ≪ Q :=
    absolutelyContinuous_girsanovMeasure
      ((hW'.stronglyAdapted_stochasticExp hH.isStronglyPredictable T).mono
        (ℱ'.le T)).measurable.aemeasurable
      (.of_forall fun ω ↦ hW'.stochasticExp_pos H T ω)
  have hW'_filt : IsFilteredPreBrownianReal ℱ' W' Q :=
    (hW'.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart).2.2.2
  have hW'_bm : IsBrownianReal W' Q :=
    ⟨hW'_filt.toIsPreBrownianReal, hQP (ae_continuous_girsanovDrift hc hH T)⟩
  -- Step 3: Specialize `ℱ' 0`-invariance and decoupling to `m₀ ≤ ℱ' 0`.
  have hm₀_le : m₀ ≤ ℱ' 0 := le_sup_right
  refine ⟨hQ_prob, hQP, hPQ, hW'_filt, hW'_bm,
    fun A hA ↦ girsanovMeasure_eq_on_zero hW' hc hH hZ_mart (hm₀_le A hA),
    fun ξ hξ ↦ ⟨map_girsanovMeasure_eq_of_measurable_zero hW' hc hH hZ_mart
      (hξ.mono hm₀_le le_rfl),
      indepFun_process_girsanovDrift_of_measurable_zero hW' hc hH hZ_mart
        (hξ.mono hm₀_le le_rfl)⟩,
    indep_of_indep_of_le_right (indep_process_girsanovDrift_zero hW' hc hH hZ_mart) hm₀_le⟩

end InitialEnlargementSpecialization

end IsFilteredPreBrownianReal

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses and Sharpness Counterexample -/

namespace ProbabilityTheory

private lemma clamp_neg_one_one_odd (x : ℝ) :
    max (-1 : ℝ) (min 1 (-x)) = -max (-1 : ℝ) (min 1 x) := by
  by_cases h_neg1 : x ≤ -1 <;> by_cases h_one : x ≤ 1 <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Private two-Wiener witness on `MultiWienerSpace (Fin 2)` with `W = multiWienerCoord 0`,
`B = multiWienerCoord 1`, initial σ-algebra `m₀ = ⨆ s, natural B s`, and bounded `m₀`-measurable
drift `H s ω = max (-1) (min 1 (B 1 ω))` over `[0, 1]`. -/
private theorem exists_multiWiener_fin2_girsanovEnlargement_witness :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    let P := multiWienerMeasure (Fin 2)
    let W : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := multiWienerCoord 0
    let B : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := multiWienerCoord 1
    let hmW : ∀ t, StronglyMeasurable (W t) := fun t ↦
      ((measurable_gluedWienerProcess t).comp (measurable_pi_apply (0 : Fin 2))).stronglyMeasurable
    let hmB : ∀ t, StronglyMeasurable (B t) := fun t ↦
      ((measurable_gluedWienerProcess t).comp (measurable_pi_apply (1 : Fin 2))).stronglyMeasurable
    let ℱ := Filtration.natural W hmW
    let 𝒢 := Filtration.natural B hmB
    let H : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun _ ω ↦ max (-1) (min 1 (B 1 ω))
    ∃ (hm₀ : (⨆ s, 𝒢 s) ≤ MeasurableSpace.pi)
      (hW' : IsFilteredPreBrownianReal (ℱ ⊔ Filtration.const ℝ≥0 (⨆ s, 𝒢 s) hm₀) W P),
      let Q := girsanovMeasure P (hW'.stochasticExp H) 1
      let W' := girsanovDrift W H 1
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
        IsFilteredPreBrownianReal (ℱ ⊔ Filtration.const ℝ≥0 (⨆ s, 𝒢 s) hm₀) W' Q ∧
        IsBrownianReal W' Q ∧ IsBrownianReal B Q ∧
        Q.map (fun ω (t : ℝ≥0) ↦ B t ω) = P.map (fun ω (t : ℝ≥0) ↦ B t ω) ∧
        IndepFun (fun ω (t : ℝ≥0) ↦ W' t ω) (fun ω (t : ℝ≥0) ↦ B t ω) Q ∧
        ¬ IndepFun (W' 1) (B 1) P := by
  -- Step 1: Set up the two-coordinate Wiener space and prove filtration independence.
  let P := multiWienerMeasure (Fin 2)
  let W : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := multiWienerCoord 0
  let B : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := multiWienerCoord 1
  let hmW : ∀ t, StronglyMeasurable (W t) := fun t ↦
    ((measurable_gluedWienerProcess t).comp (measurable_pi_apply (0 : Fin 2))).stronglyMeasurable
  let hmB : ∀ t, StronglyMeasurable (B t) := fun t ↦
    ((measurable_gluedWienerProcess t).comp (measurable_pi_apply (1 : Fin 2))).stronglyMeasurable
  let ℱ := Filtration.natural W hmW
  let 𝒢 := Filtration.natural B hmB
  have hm₀ : (⨆ s, 𝒢 s) ≤ MeasurableSpace.pi := iSup_le 𝒢.le
  let H : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun _ ω ↦ max (-1) (min 1 (B 1 ω))
  have hnt : Nontrivial (MultiWienerSpace (Fin 2)) :=
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
      fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
        have h01 := congrArg (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0 0 0) h; norm_num at h01⟩
  have hW_pre : IsPreBrownianReal W P :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) 0).toIsPreBrownianReal
  have hB_pre : IsPreBrownianReal B P :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) 1).toIsPreBrownianReal
  have hW : IsFilteredPreBrownianReal ℱ W P := hW_pre.isFilteredPreBrownianReal_natural hmW
  have hInd_coord : Indep (MeasurableSpace.comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0)
      inferInstance) (MeasurableSpace.comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω 1) inferInstance)
      P := by
    have hi : iIndepFun (fun k (ω : MultiWienerSpace (Fin 2)) ↦ ω k) P := by
      dsimp only [P]
      rw [multiWienerMeasure_def]
      exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact (IndepFun_iff_Indep _ _ _).mp (hi.indepFun (show (0 : Fin 2) ≠ 1 by decide))
  have hℱ_le : (⨆ s, ℱ s) ≤
      MeasurableSpace.comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0) inferInstance :=
    iSup_le fun s ↦ iSup₂_le fun u _ ↦ by
      have hcomp : W u = gluedWienerProcess u ∘ fun ω : MultiWienerSpace (Fin 2) ↦ ω 0 := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_gluedWienerProcess u).comap_le
  have hm₀_le : (⨆ s, 𝒢 s) ≤
      MeasurableSpace.comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω 1) inferInstance :=
    iSup_le fun s ↦ iSup₂_le fun u _ ↦ by
      have hcomp : B u = gluedWienerProcess u ∘ fun ω : MultiWienerSpace (Fin 2) ↦ ω 1 := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_gluedWienerProcess u).comap_le
  have hInd : Indep (⨆ s, ℱ s) (⨆ s, 𝒢 s) P := indep_of_indep_of_le hInd_coord hℱ_le hm₀_le
  -- Step 2: Apply bounded-drift initial-enlargement Girsanov theorem for `Q`-decoupling.
  let ℱ' := ℱ ⊔ Filtration.const ℝ≥0 (⨆ s, 𝒢 s) hm₀
  have hW' : IsFilteredPreBrownianReal ℱ' W P :=
    IsFilteredPreBrownianReal.sup_const_of_indep hW hm₀ hInd
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall (continuous_multiWienerCoord 0)
  have hB_m₀ (t : ℝ≥0) : Measurable[⨆ s, 𝒢 s] (B t) :=
    ((Filtration.stronglyAdapted_natural hmB t).measurable).mono (le_iSup 𝒢 t) le_rfl
  have hH_m₀ : StronglyMeasurable[⨆ s, 𝒢 s] (fun ω ↦ max (-1 : ℝ) (min 1 (B 1 ω))) :=
    (continuous_const.max (continuous_const.min continuous_id)).stronglyMeasurable.comp_measurable
      (hB_m₀ 1)
  have hH_sm (t : ℝ≥0) : StronglyMeasurable[ℱ' t] (H t) :=
    hH_m₀.mono (le_sup_right : (⨆ s, 𝒢 s) ≤ ℱ' t)
  have hH_pred : IsStronglyPredictable ℱ' H :=
    StronglyAdapted.isStronglyPredictable_of_continuous hH_sm fun _ ↦ continuous_const
  have hH_bdd : ∀ s ω, |H s ω| ≤ 1 := fun _ ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hH_loc : LocallyBrownianIntegrable ℱ' P H :=
    (brownianIntegrable_of_local_bound hH_pred fun _ ↦ ⟨1, fun s _ ω ↦ by
      simpa only [Real.norm_eq_abs] using hH_bdd s ω⟩).locallyBrownianIntegrable
  have hmain := IsFilteredPreBrownianReal.initialEnlarge_girsanov_of_bdd_on_Ioc hW hcW hm₀ hInd
    hH_loc (T := 1) (K := 1) (fun s _ ω ↦ hH_bdd s ω)
  obtain ⟨hQ_prob, hQP, hPQ, hW'_filt, hW'_bm, _, hξ_all, _⟩ := hmain
  have hZ_mart : Martingale (fun t ↦ hW'.stochasticExp H (min t 1)) ℱ' P :=
    (hW'.martingale_stochasticExp_of_bdd_on_Ioc hcW hH_loc 1 (fun s _ ω ↦ hH_bdd s ω)).2.2.1
  have hB_Q : IsBrownianReal B (girsanovMeasure P (hW'.stochasticExp H) 1) :=
    IsFilteredPreBrownianReal.isBrownianReal_girsanovMeasure_of_measurable_zero hW' hcW hH_loc
      hZ_mart ⟨hB_pre, .of_forall (continuous_multiWienerCoord 1)⟩
      (fun t ↦ (hB_m₀ t).mono (le_sup_right : (⨆ s, 𝒢 s) ≤ ℱ' 0) le_rfl)
  have hB_proc_m₀ : Measurable[⨆ s, 𝒢 s] (fun ω (t : ℝ≥0) ↦ B t ω) :=
    (@measurable_pi_iff (MultiWienerSpace (Fin 2)) ℝ≥0 (fun _ ↦ ℝ) (⨆ s, 𝒢 s)
      inferInstance _).mpr hB_m₀
  obtain ⟨hB_map, hW'B_ind⟩ := hξ_all (fun ω (t : ℝ≥0) ↦ B t ω) hB_proc_m₀
  -- Step 3: Show `W' 1` and `B 1` are not independent under the original measure `P`.
  have hnot_ind_P : ¬ IndepFun (girsanovDrift W H 1 1) (B 1) P := by
    intro hind_WB
    let φ : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
    have hφ_cont : Continuous φ := continuous_const.max (continuous_const.min continuous_id)
    have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hφ_meas : Measurable φ := hφ_cont.measurable
    have hind_Wφ : IndepFun (girsanovDrift W H 1 1) (φ ∘ B 1) P :=
      hind_WB.comp measurable_id hφ_meas
    have hW'_eq : girsanovDrift W H 1 1 = fun ω ↦ W 1 ω - φ (B 1 ω) := by
      ext ω
      rw [girsanovDrift_apply, min_self, setIntegral_const, smul_eq_mul, Measure.real_def,
        nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, NNReal.coe_one, one_mul]
    have hW1_int : Integrable (W 1) P := hW_pre.integrable_eval 1
    have hφB_int : Integrable (fun ω ↦ φ (B 1 ω)) P :=
      Integrable.of_bound (hφ_meas.comp (hmB 1).measurable).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd (B 1 ω))
    have hW'_int : Integrable (girsanovDrift W H 1 1) P := by
      rw [hW'_eq]; exact hW1_int.sub hφB_int
    have hprod_eq : ∫ ω, girsanovDrift W H 1 1 ω * φ (B 1 ω) ∂P =
        (∫ ω, girsanovDrift W H 1 1 ω ∂P) * ∫ ω, φ (B 1 ω) ∂P :=
      hind_Wφ.integral_fun_mul_eq_mul_integral hW'_int.aestronglyMeasurable
        hφB_int.aestronglyMeasurable
    have hB1_law : HasLaw (B 1) (gaussianReal 0 1) P := hB_pre.hasLaw_eval 1
    have hφB_mean : ∫ ω, φ (B 1 ω) ∂P = 0 := by
      rw [← integral_map hB1_law.aemeasurable hφ_meas.aestronglyMeasurable, hB1_law.map_eq]
      have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      have hneg : ∫ x, φ x ∂(gaussianReal 0 1) = -∫ x, φ x ∂(gaussianReal 0 1) := by
        conv_lhs => rw [← hsym, integral_map (by fun_prop) hφ_meas.aestronglyMeasurable]
        dsimp only [φ]
        simp_rw [clamp_neg_one_one_odd]
        exact integral_neg _
      linarith
    have hind_W1_B1 : IndepFun (W 1) (φ ∘ B 1) P := by
      have hW1_m : Measurable[⨆ s, ℱ s] (W 1) :=
        (hW.adapted 1).mono (le_iSup ℱ 1) le_rfl
      have hφB_m : Measurable[⨆ s, 𝒢 s] (φ ∘ B 1) := hφ_meas.comp (hB_m₀ 1)
      exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le hInd hW1_m.comap_le hφB_m.comap_le)
    have hW1_mul_φB : ∫ ω, W 1 ω * φ (B 1 ω) ∂P = 0 := by
      change ∫ ω, W 1 ω * (φ ∘ B 1) ω ∂P = 0
      rw [hind_W1_B1.integral_fun_mul_eq_mul_integral hW1_int.aestronglyMeasurable
        hφB_int.aestronglyMeasurable, hW_pre.integral_eval 1, zero_mul]
    have hφB2_int : Integrable (fun ω ↦ (φ (B 1 ω)) ^ 2) P :=
      Integrable.of_bound ((hφ_meas.pow_const 2).comp (hmB 1).measurable).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hφ_bdd (B 1 ω)))
    have hsq_zero : ∫ ω, (φ (B 1 ω)) ^ 2 ∂P = 0 := by
      have hmul_sub : (fun ω ↦ girsanovDrift W H 1 1 ω * φ (B 1 ω)) =
          fun ω ↦ W 1 ω * φ (B 1 ω) - (φ (B 1 ω)) ^ 2 := by
        ext ω; rw [hW'_eq]; ring
      have hW1φB_int : Integrable (fun ω ↦ W 1 ω * φ (B 1 ω)) P := by
        simpa only [mul_comm] using hW1_int.bdd_mul hφB_int.aestronglyMeasurable
          (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd (B 1 ω))
      rw [hmul_sub, integral_sub hW1φB_int hφB2_int, hW1_mul_φB, zero_sub, hφB_mean,
        mul_zero] at hprod_eq
      linarith
    have hae_sq : ∀ᵐ ω ∂P, (φ (B 1 ω)) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hφB2_int).mp hsq_zero
    have hzero_gauss : (gaussianReal 0 1) {x : ℝ | φ x ≠ 0} = 0 := by
      have hset : {x : ℝ | φ x ≠ 0} = (φ ⁻¹' ({0} : Set ℝ))ᶜ := by ext x; simp
      rw [← hB1_law.map_eq, hset,
        Measure.map_apply (hmB 1).measurable (hφ_meas (measurableSet_singleton 0)).compl]
      rw [ae_iff] at hae_sq
      convert hae_sq using 2
      ext ω
      simp
    have hvol_zero : volume {x : ℝ | φ x ≠ 0} = 0 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero_gauss
    have hsub : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | φ x ≠ 0} := fun x hx ↦ by
      change max (-1 : ℝ) (min 1 x) ≠ 0
      exact ne_of_gt (lt_max_of_lt_right (lt_min zero_lt_one hx))
    have hIoi_zero : volume (Set.Ioi (0 : ℝ)) = 0 :=
      measure_mono_null hsub hvol_zero
    rw [Real.volume_Ioi] at hIoi_zero
    exact ENNReal.top_ne_zero hIoi_zero
  exact ⟨hnt, hm₀, hW', hQ_prob, hQP, hPQ, hW'_filt, hW'_bm, hB_Q, hB_map, hW'B_ind, hnot_ind_P⟩

private lemma false_of_indepFun_self_gluedWiener_one
    (hind_self : IndepFun (gluedWienerProcess 1) (gluedWienerProcess 1) stdWienerInfinitePi) :
    False := by
  have hW := isFilteredPreBrownianReal_singleGluedWiener
  have hW1_law : HasLaw (gluedWienerProcess 1) (gaussianReal 0 1) stdWienerInfinitePi :=
    hW.toIsPreBrownianReal.hasLaw_eval 1
  have hW1_mean : ∫ ω, gluedWienerProcess 1 ω ∂stdWienerInfinitePi = 0 :=
    hW.toIsPreBrownianReal.integral_eval 1
  have hW1_sq : ∫ ω, (gluedWienerProcess 1 ω) ^ 2 ∂stdWienerInfinitePi = 1 := by
    have hsq_gauss : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      rw [TauCeti.Probability.integral_sq_gaussianReal 0 1]
      norm_num
    rw [← hsq_gauss, ← hW1_law.map_eq,
      integral_map hW1_law.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)]
  have hW1_int : Integrable (gluedWienerProcess 1) stdWienerInfinitePi :=
    hW.toIsPreBrownianReal.integrable_eval 1
  have heq := hind_self.integral_fun_mul_eq_mul_integral
    hW1_int.aestronglyMeasurable hW1_int.aestronglyMeasurable
  simp_rw [← sq] at heq
  rw [hW1_sq, hW1_mean] at heq
  norm_num at heq

/-- **Sharpness Counterexample**: dropping the independence assumption `Indep (⨆ s, ℱ s) m₀ P`
invalidates `IsFilteredPreBrownianReal (ℱ ⊔ Filtration.const ℝ≥0 m₀ hm₀) W P`.
On `SingleWienerSpace` with `ℱ = singleWienerFiltration`, taking `m₀ = ℱ 1` produces a
non-independent enlargement under which `gluedWienerProcess` fails to be a filtered pre-Brownian
motion. -/
theorem exists_not_isFilteredPreBrownianReal_enlarged_filtration :
    ∃ hm₀ : singleWienerFiltration 1 ≤ MeasurableSpace.pi,
      Nontrivial SingleWienerSpace ∧
        IsFilteredPreBrownianReal singleWienerFiltration gluedWienerProcess stdWienerInfinitePi ∧
        ¬ Indep (⨆ s, singleWienerFiltration s) (singleWienerFiltration 1) stdWienerInfinitePi ∧
        ¬ IsFilteredPreBrownianReal
          (singleWienerFiltration ⊔ Filtration.const ℝ≥0 (singleWienerFiltration 1) hm₀)
          gluedWienerProcess stdWienerInfinitePi := by
  have hm₀ : singleWienerFiltration 1 ≤ MeasurableSpace.pi := singleWienerFiltration.le 1
  have hnt : Nontrivial SingleWienerSpace :=
    ⟨fun _ ↦ ContinuousMap.const unitInterval 0,
      fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩
  have hW := isFilteredPreBrownianReal_singleGluedWiener
  have hnot_indep :
      ¬ Indep (⨆ s, singleWienerFiltration s) (singleWienerFiltration 1) stdWienerInfinitePi := by
    intro hInd
    have hW1_sup : Measurable[⨆ s, singleWienerFiltration s] (gluedWienerProcess 1) :=
      (hW.adapted 1).mono (le_iSup singleWienerFiltration 1) le_rfl
    have hW1_m0 : Measurable[singleWienerFiltration 1] (gluedWienerProcess 1) := hW.adapted 1
    exact false_of_indepFun_self_gluedWiener_one
      ((IndepFun_iff_Indep _ _ _).mpr
        (indep_of_indep_of_le hInd hW1_sup.comap_le hW1_m0.comap_le))
  have hnot_bm : ¬ IsFilteredPreBrownianReal
      (singleWienerFiltration ⊔ Filtration.const ℝ≥0 (singleWienerFiltration 1) hm₀)
      gluedWienerProcess stdWienerInfinitePi := by
    intro hBad
    have hsub_ind := hBad.indep_sub (zero_le_one : (0 : ℝ≥0) ≤ 1)
    have hsub_eq : gluedWienerProcess 1 - gluedWienerProcess 0 = gluedWienerProcess 1 := by
      ext ω; simp [gluedWienerProcess_zero]
    rw [hsub_eq] at hsub_ind
    have hW1_m0 : Measurable[(singleWienerFiltration ⊔
        Filtration.const ℝ≥0 (singleWienerFiltration 1) hm₀) 0]
        (gluedWienerProcess 1) :=
      (hW.adapted 1).mono
        (le_sup_right : singleWienerFiltration 1 ≤ (singleWienerFiltration ⊔ _) 0) le_rfl
    exact false_of_indepFun_self_gluedWiener_one
      ((IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right hsub_ind hW1_m0.comap_le))
  exact ⟨hm₀, hnt, hW, hnot_indep, hnot_bm⟩

end ProbabilityTheory

end PaperLib

end
