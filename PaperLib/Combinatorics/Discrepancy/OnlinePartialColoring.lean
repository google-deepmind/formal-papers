module

public import PaperLib.Combinatorics.Discrepancy.CosineGroundMeasure
public import PaperLib.Combinatorics.Discrepancy.FisherPartialColoring
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Online Fisher Partial Coloring via Cosine Ground-State Metropolis--Hastings

Unconditional proof of `Discrepancy.OnlineFisherPartialColoring` via the tensorized Dirichlet
cosine ground-state measure on $[-T/2, T/2]^D$, the $L^2$ total-variation shift bound
(`PaperLib.Combinatorics.Discrepancy.CosineGroundMeasure`), and a Metropolis--Hastings
online sign-accepting Markov walk.

## Main definitions

* `PaperLib.Discrepancy.acceptPred`, `PaperLib.Discrepancy.metropolisStep`,
  `PaperLib.Discrepancy.walkState`:
  Metropolis--Hastings acceptance rule, transition step, and online walk.

## Main results

* `PaperLib.Discrepancy.cosineCubeMeasure_map_metropolisStep`,
  `PaperLib.Discrepancy.metropolis_reject_prob_le`,
  `PaperLib.Discrepancy.onlineFisherPartialColoring`: stationarity, rejection bound, and main
  theorem.

## References

* Smirnov, G. and Vershynin, R. (2026), *Discrepancy and Fisher information*.
* Gleb Smirnov, Roman Vershynin, *Random sets are close to low-discrepancy sets*,
  arXiv:2607.12263 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal

open Discrepancy

namespace PaperLib.Discrepancy

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

private lemma dite_true_eq {α : Type*} {P : Prop} [d : Decidable P] (h : P) (t : P → α)
    (e : ¬ P → α) : dite P t e = t h :=
  match d with | isTrue _ => rfl | isFalse hn => False.elim (hn h)

private lemma dite_false_eq {α : Type*} {P : Prop} [d : Decidable P] (h : ¬ P) (t : P → α)
    (e : ¬ P → α) : dite P t e = e h :=
  match d with | isTrue hp => False.elim (h hp) | isFalse _ => rfl

section MetropolisWalk

local instance instDiscreteMeasurableSpaceUnitsIntOPC : DiscreteMeasurableSpace ℤˣ where
  forall_measurableSet s := ⟨Units.val '' s, trivial, preimage_image_eq s Units.val_injective⟩

local instance instDiscreteMeasurableSpacePiUnitsIntOPC (m : ℕ) :
    DiscreteMeasurableSpace (Fin m → ℤˣ) where
  forall_measurableSet s := by
    rw [show s = ⋃ ε ∈ s, ({ε} : Set (Fin m → ℤˣ)) by ext ε; simp]
    exact s.toFinite.measurableSet_biUnion fun ε _ ↦ measurableSet_singleton ε

/-- The Metropolis--Hastings acceptance predicate for proposal $w$ at $x$ with draw $u$. -/
@[expose] def acceptPred (D : ℕ) (L : ℝ) (w x : Fin D → ℝ) (u : ℝ) : Prop :=
  0 < cosineCubeDensity D L x ∧ u * cosineCubeDensity D L x < cosineCubeDensity D L (x + w)

/-- The Metropolis--Hastings transition step. -/
@[expose] noncomputable def metropolisStep (D : ℕ) (L : ℝ) (w x : Fin D → ℝ) (u : ℝ) :
    Fin D → ℝ :=
  @ite _ (acceptPred D L w x u) (Classical.propDecidable _) (x + w) x

/-- Unfolding characterization for `PaperLib.Discrepancy.acceptPred`. -/
theorem acceptPred_iff (D : ℕ) (L : ℝ) (w x : Fin D → ℝ) (u : ℝ) :
    acceptPred D L w x u ↔ 0 < cosineCubeDensity D L x ∧
      u * cosineCubeDensity D L x < cosineCubeDensity D L (x + w) := Iff.rfl

/-- Unfolding formula for `PaperLib.Discrepancy.metropolisStep`. -/
theorem metropolisStep_apply (D : ℕ) (L : ℝ) (w x : Fin D → ℝ) (u : ℝ)
    [Decidable (acceptPred D L w x u)] :
    metropolisStep D L w x u = if acceptPred D L w x u then x + w else x := by
  dsimp only [metropolisStep]; by_cases h : acceptPred D L w x u <;> simp [h]

private lemma uniformMeasure_zero_one_eq :
    uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

private lemma ae_uniformMeasure_zero_one_nonneg : ∀ᵐ u ∂uniformMeasure 0 1, 0 ≤ u := by
  rw [uniformMeasure_zero_one_eq]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hu.1.le

private lemma uniformMeasure_zero_one_Iio (q : ℝ) :
    uniformMeasure 0 1 (Iio q) = ENNReal.ofReal (min 1 q) := by
  by_cases hq1 : q ≤ 1
  · rw [uniformMeasure_Iio zero_lt_one hq1, min_eq_right hq1]
    simp only [sub_zero, div_one]
  · have h1q : 1 < q := lt_of_not_ge hq1
    have hIio1 : uniformMeasure 0 1 (Iio 1) = 1 := by
      rw [uniformMeasure_Iio zero_lt_one le_rfl]
      simp only [sub_zero, div_one, ENNReal.ofReal_one]
    rw [min_eq_left h1q.le, ENNReal.ofReal_one]
    exact le_antisymm ((measure_mono (subset_univ (Iio q))).trans_eq measure_univ)
      (hIio1.symm.trans_le (measure_mono fun _ h ↦ h.trans h1q))

private lemma ofReal_density_mul_uniformMeasure_acceptPred {D : ℕ} (L : ℝ) (w x : Fin D → ℝ) :
    ENNReal.ofReal (cosineCubeDensity D L x) * uniformMeasure 0 1 {u : ℝ | acceptPred D L w x u} =
      ENNReal.ofReal (min (cosineCubeDensity D L x) (cosineCubeDensity D L (x + w))) := by
  by_cases hρ : 0 < cosineCubeDensity D L x
  · rw [show {u : ℝ | acceptPred D L w x u} =
        Iio (cosineCubeDensity D L (x + w) / cosineCubeDensity D L x) by
        ext u; rw [mem_ofPred_eq, mem_Iio, acceptPred_iff, lt_div_iff₀ hρ]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩, uniformMeasure_zero_one_Iio,
      ← ENNReal.ofReal_mul hρ.le, mul_min_of_nonneg _ _ hρ.le, mul_one, mul_div_cancel₀ _ hρ.ne']
  · rw [le_antisymm (not_lt.mp hρ) (cosineCubeDensity_nonneg D L x), ENNReal.ofReal_zero,
      zero_mul, min_eq_left (cosineCubeDensity_nonneg D L _), ENNReal.ofReal_zero]

private lemma isOpen_acceptPred {D : ℕ} {L : ℝ} (hL : 0 < L) :
    IsOpen {q : (Fin D → ℝ) × (Fin D → ℝ) × ℝ | 0 < cosineCubeDensity D L q.1 ∧
      q.2.2 * cosineCubeDensity D L q.1 < cosineCubeDensity D L (q.1 + q.2.1)} :=
  (isOpen_lt continuous_const ((continuous_cosineCubeDensity D hL).comp continuous_fst)).inter
    (isOpen_lt ((continuous_snd.comp continuous_snd).mul
      ((continuous_cosineCubeDensity D hL).comp continuous_fst))
      ((continuous_cosineCubeDensity D hL).comp
        (continuous_fst.add (continuous_fst.comp continuous_snd))))

private lemma measurableSet_acceptPred_comp {α : Type*} [MeasurableSpace α]
    {D : ℕ} {L : ℝ} (hL : 0 < L) {w x : α → Fin D → ℝ} {u : α → ℝ}
    (hw : Measurable w) (hx : Measurable x) (hu : Measurable u) :
    MeasurableSet {a : α | acceptPred D L (w a) (x a) (u a)} := by
  rw [show {a : α | acceptPred D L (w a) (x a) (u a)} = (fun a ↦ (x a, w a, u a)) ⁻¹'
      {q : (Fin D → ℝ) × (Fin D → ℝ) × ℝ | 0 < cosineCubeDensity D L q.1 ∧
        q.2.2 * cosineCubeDensity D L q.1 < cosineCubeDensity D L (q.1 + q.2.1)} from
    by ext a; exact acceptPred_iff D L (w a) (x a) (u a)]
  exact (isOpen_acceptPred hL).measurableSet.preimage (hx.prodMk (hw.prodMk hu))

private lemma measurableSet_acceptPred_pair {D : ℕ} {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ) :
    MeasurableSet {p : (Fin D → ℝ) × ℝ | acceptPred D L w p.1 p.2} :=
  measurableSet_acceptPred_comp hL measurable_const measurable_fst measurable_snd

private lemma measurable_metropolisStep_pair {D : ℕ} {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ) :
    Measurable (fun p : (Fin D → ℝ) × ℝ ↦ metropolisStep D L w p.1 p.2) := by
  classical
  simp_rw [metropolisStep_apply]
  exact Measurable.ite (measurableSet_acceptPred_pair hL w) (measurable_fst.add measurable_const)
    measurable_fst

private lemma units_one_smul {D : ℕ} (w : Fin D → ℝ) : (((1 : ℤˣ) : ℤ) : ℝ) • w = w := by
  rw [Units.val_one, Int.cast_one, one_smul]

private lemma units_neg_one_smul {D : ℕ} (w : Fin D → ℝ) : ((((-1 : ℤˣ) : ℤ) : ℝ) • w) = -w := by
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]

private abbrev StepTriple (D : ℕ) := (Fin D → ℝ) × ℤˣ × ℝ

private noncomputable abbrev stepLaw (D : ℕ) (L : ℝ) : Measure (StepTriple D) :=
  (cosineCubeMeasure D L).prod (rademacherUnitsMeasure.prod (uniformMeasure 0 1))

private lemma measurableSet_rademacher_triple {D : ℕ} {E₁ E₂ : Set ((Fin D → ℝ) × ℝ)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) {E : Set (StepTriple D)}
    (hE1 : ∀ x u, (x, (1 : ℤˣ), u) ∈ E ↔ (x, u) ∈ E₁)
    (hE2 : ∀ x u, (x, (-1 : ℤˣ), u) ∈ E ↔ (x, u) ∈ E₂) : MeasurableSet E := by
  rw [show E = ((Prod.fst ∘ Prod.snd) ⁻¹' {(1 : ℤˣ)} ∩ (fun p ↦ (p.1, p.2.2)) ⁻¹' E₁) ∪
      ((Prod.fst ∘ Prod.snd) ⁻¹' {(-1 : ℤˣ)} ∩ (fun p ↦ (p.1, p.2.2)) ⁻¹' E₂) by
      ext ⟨x, sgn, u⟩; rcases Int.units_eq_one_or sgn with rfl | rfl
      · exact ⟨fun h ↦ Or.inl ⟨rfl, (hE1 x u).mp h⟩, fun h ↦ h.elim (fun h1 ↦ (hE1 x u).mpr h1.2)
          (fun h2 ↦ absurd h2.1 (by decide : (1 : ℤˣ) ≠ -1))⟩
      · exact ⟨fun h ↦ Or.inr ⟨rfl, (hE2 x u).mp h⟩, fun h ↦ h.elim
          (fun h1 ↦ absurd h1.1 (by decide : (-1 : ℤˣ) ≠ 1)) (fun h2 ↦ (hE2 x u).mpr h2.2)⟩]
  exact (((measurableSet_singleton (1 : ℤˣ)).preimage (measurable_fst.comp measurable_snd)).inter
    (hE₁.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).union
    (((measurableSet_singleton (-1 : ℤˣ)).preimage (measurable_fst.comp measurable_snd)).inter
      (hE₂.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

private lemma prod_rademacher_measure_eval {D : ℕ} {L : ℝ} (hL : 0 < L)
    (E₁ E₂ : Set ((Fin D → ℝ) × ℝ)) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (E : Set (StepTriple D)) (hE1 : ∀ x u, (x, (1 : ℤˣ), u) ∈ E ↔ (x, u) ∈ E₁)
    (hE2 : ∀ x u, (x, (-1 : ℤˣ), u) ∈ E ↔ (x, u) ∈ E₂) : stepLaw D L E =
      (1 / 2 : ℝ≥0∞) * ((cosineCubeMeasure D L).prod (uniformMeasure 0 1)) E₁ +
      (1 / 2 : ℝ≥0∞) * ((cosineCubeMeasure D L).prod (uniformMeasure 0 1)) E₂ := by
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  have hE := measurableSet_rademacher_triple hE₁ hE₂ hE1 hE2; rw [stepLaw, Measure.prod_apply hE]
  simp_rw [show ∀ x : Fin D → ℝ, (rademacherUnitsMeasure.prod (uniformMeasure 0 1))
      (Prod.mk x ⁻¹' E) = (1 / 2 : ℝ≥0∞) * (uniformMeasure 0 1) (Prod.mk x ⁻¹' E₁) +
      (1 / 2 : ℝ≥0∞) * (uniformMeasure 0 1) (Prod.mk x ⁻¹' E₂) from fun x ↦ by
    rw [Measure.prod_apply (hE.preimage measurable_prodMk_left), rademacherUnitsMeasure_def,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, show Prod.mk (1 : ℤˣ) ⁻¹' (Prod.mk x ⁻¹' E) = Prod.mk x ⁻¹' E₁ from
        ext (hE1 x), show Prod.mk (-1 : ℤˣ) ⁻¹' (Prod.mk x ⁻¹' E) = Prod.mk x ⁻¹' E₂ from
        ext (hE2 x)]; simp only [smul_eq_mul]]
  rw [lintegral_add_left ((measurable_measure_prodMk_left hE₁).const_mul _),
    lintegral_const_mul _ (measurable_measure_prodMk_left hE₁),
    lintegral_const_mul _ (measurable_measure_prodMk_left hE₂),
    ← Measure.prod_apply hE₁, ← Measure.prod_apply hE₂]

private lemma cosineCube_prod_unitUniform_slice {D : ℕ} {L : ℝ} (hL : 0 < L)
    {P : (Fin D → ℝ) → Prop} (hP : MeasurableSet {x | P x})
    {A E : Set ((Fin D → ℝ) × ℝ)} (hA : MeasurableSet A) (hE_eq : E = {p | p ∈ A ∧ P p.1}) :
    ((cosineCubeMeasure D L).prod (uniformMeasure 0 1)) E =
      ∫⁻ x : Fin D → ℝ, {x | P x}.indicator (fun x ↦
        ENNReal.ofReal (cosineCubeDensity D L x) * uniformMeasure 0 1 (Prod.mk x ⁻¹' A)) x := by
  classical
  have hE : MeasurableSet E := hE_eq ▸ hA.inter (hP.preimage measurable_fst)
  rw [Measure.prod_apply hE]
  simp_rw [show ∀ x : Fin D → ℝ, Prod.mk x ⁻¹' E = if P x then Prod.mk x ⁻¹' A else ∅ from
    fun x ↦ by ext u; rw [hE_eq]; by_cases hx : P x <;> simp [hx]]
  have hmg : Measurable (fun x : Fin D → ℝ ↦
      uniformMeasure 0 1 (if P x then Prod.mk x ⁻¹' A else ∅)) := by
    rw [show (fun x : Fin D → ℝ ↦ uniformMeasure 0 1 (if P x then Prod.mk x ⁻¹' A else ∅)) =
        fun x ↦ if P x then uniformMeasure 0 1 (Prod.mk x ⁻¹' A) else 0 from
      funext fun x ↦ by by_cases hx : P x <;> simp [hx]]
    exact Measurable.ite hP (measurable_measure_prodMk_left hA) measurable_const
  rw [cosineCubeMeasure_def, lintegral_withDensity_eq_lintegral_mul _
    (continuous_cosineCubeDensity D hL).measurable.ennreal_ofReal hmg]
  refine lintegral_congr fun x ↦ ?_; by_cases hx : P x <;> simp [hx]

private lemma metropolis_accept_measure_eq {D : ℕ} {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ)
    {s : Set (Fin D → ℝ)} (hs : MeasurableSet s) :
    ((cosineCubeMeasure D L).prod (uniformMeasure 0 1))
        {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2 ∧ p.1 + v ∈ s} =
      ∫⁻ y : Fin D → ℝ, s.indicator (fun y ↦ ENNReal.ofReal
        (min (cosineCubeDensity D L (y - v)) (cosineCubeDensity D L y))) y := by
  have hslice := cosineCube_prod_unitUniform_slice hL (P := fun x : Fin D → ℝ ↦ x + v ∈ s)
    (hs.preimage (measurable_id.add measurable_const))
    (A := {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2})
    (E := {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2 ∧ p.1 + v ∈ s})
    (measurableSet_acceptPred_pair hL v) (by ext p; simp only [mem_ofPred_eq])
  rw [hslice, ← lintegral_add_right_eq_self (fun y : Fin D → ℝ ↦
      s.indicator (fun y ↦ ENNReal.ofReal
        (min (cosineCubeDensity D L (y - v)) (cosineCubeDensity D L y))) y) v]
  refine lintegral_congr fun x ↦ ?_; by_cases hxv : x + v ∈ s
  · have hx1 : x ∈ {y : Fin D → ℝ | y + v ∈ s} := hxv
    rw [indicator_of_mem hx1, indicator_of_mem hxv, add_sub_cancel_right]
    exact ofReal_density_mul_uniformMeasure_acceptPred L v x
  · have hx1 : x ∉ {y : Fin D → ℝ | y + v ∈ s} := hxv
    rw [indicator_of_notMem hx1, indicator_of_notMem hxv]

private lemma metropolis_reject_add_accept_eq {D : ℕ} {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ)
    {s : Set (Fin D → ℝ)} (hs : MeasurableSet s) :
    ((cosineCubeMeasure D L).prod (uniformMeasure 0 1))
        {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L v p.1 p.2 ∧ p.1 ∈ s} +
      ∫⁻ y : Fin D → ℝ, s.indicator (fun y ↦ ENNReal.ofReal
        (min (cosineCubeDensity D L (y - (-v))) (cosineCubeDensity D L y))) y =
      cosineCubeMeasure D L s := by
  have hslice := cosineCube_prod_unitUniform_slice hL (P := fun x : Fin D → ℝ ↦ x ∈ s) hs
    (A := {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2}ᶜ)
    (E := {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L v p.1 p.2 ∧ p.1 ∈ s})
    (measurableSet_acceptPred_pair hL v).compl
    (by ext p; simp only [mem_ofPred_eq, mem_compl_iff])
  rw [show {x : Fin D → ℝ | x ∈ s} = s from by ext x; simp only [mem_ofPred_eq]] at hslice
  rw [hslice]; have hm_ind : Measurable (s.indicator fun x : Fin D → ℝ ↦
      ENNReal.ofReal (cosineCubeDensity D L x) *
        uniformMeasure 0 1 (Prod.mk x ⁻¹' {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2}ᶜ)) :=
    ((continuous_cosineCubeDensity D hL).measurable.ennreal_ofReal.mul
      (measurable_measure_prodMk_left (measurableSet_acceptPred_pair hL v).compl)).indicator hs
  rw [← lintegral_add_left hm_ind, cosineCubeMeasure_def, withDensity_apply _ hs,
    ← lintegral_indicator hs]; refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, sub_neg_eq_add, min_comm,
      ← ofReal_density_mul_uniformMeasure_acceptPred L v x]
    change ENNReal.ofReal (cosineCubeDensity D L x) * uniformMeasure 0 1
      ({u : ℝ | acceptPred D L v x u}ᶜ) + ENNReal.ofReal (cosineCubeDensity D L x) *
      uniformMeasure 0 1 {u : ℝ | acceptPred D L v x u} = ENNReal.ofReal (cosineCubeDensity D L x)
    rw [← mul_add, measure_compl (s := {u : ℝ | acceptPred D L v x u})
      ((measurableSet_acceptPred_pair hL v).preimage measurable_prodMk_left)
      (measure_ne_top _ _), measure_univ, tsub_add_cancel_of_le prob_le_one, mul_one]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]

private lemma measurable_metropolisStep_triple {D : ℕ} {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ) :
    Measurable (fun p : StepTriple D ↦ metropolisStep D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2) := by
  classical
  rw [show (fun p : StepTriple D ↦ metropolisStep D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2) =
      fun p ↦ if p.2.1 = 1 then metropolisStep D L w p.1 p.2.2
        else metropolisStep D L (-w) p.1 p.2.2 from funext fun p ↦ by
      rcases Int.units_eq_one_or p.2.1 with h1 | h1
      · rw [h1, units_one_smul, ite_true_eq rfl]
      · rw [h1, units_neg_one_smul, ite_false_eq (by decide : (-1 : ℤˣ) ≠ 1)]]
  have hm1 : Measurable (fun p : StepTriple D ↦ metropolisStep D L w p.1 p.2.2) := by
    simp_rw [metropolisStep_apply]
    exact Measurable.ite (measurableSet_acceptPred_comp hL measurable_const measurable_fst
      (measurable_snd.comp measurable_snd)) (measurable_fst.add measurable_const) measurable_fst
  have hm2 : Measurable (fun p : StepTriple D ↦ metropolisStep D L (-w) p.1 p.2.2) := by
    simp_rw [metropolisStep_apply]
    exact Measurable.ite (measurableSet_acceptPred_comp hL measurable_const measurable_fst
      (measurable_snd.comp measurable_snd)) (measurable_fst.add measurable_const) measurable_fst
  exact Measurable.ite
    ((measurableSet_singleton (1 : ℤˣ)).preimage (measurable_fst.comp measurable_snd)) hm1 hm2

/-- Invariance of `PaperLib.Discrepancy.cosineCubeMeasure D L` under one randomized Rademacher
Metropolis--Hastings step. -/
theorem cosineCubeMeasure_map_metropolisStep (D : ℕ) {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ) :
    ((cosineCubeMeasure D L).prod (rademacherUnitsMeasure.prod (uniformMeasure 0 1))).map
      (fun p ↦ metropolisStep D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2) = cosineCubeMeasure D L := by
  classical
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  ext s hs; rw [Measure.map_apply (measurable_metropolisStep_triple hL w) hs]
  let P : (Fin D → ℝ) → ℝ≥0∞ := fun v ↦ ((cosineCubeMeasure D L).prod (uniformMeasure 0 1))
    {p : (Fin D → ℝ) × ℝ | metropolisStep D L v p.1 p.2 ∈ s}
  let a : (Fin D → ℝ) → ℝ≥0∞ := fun v ↦ ∫⁻ y : Fin D → ℝ, s.indicator
    (fun y ↦ ENNReal.ofReal (min (cosineCubeDensity D L (y - v)) (cosineCubeDensity D L y))) y
  have hP_rel : ∀ v : Fin D → ℝ, P v + a (-v) = a v + cosineCubeMeasure D L s := fun v ↦ by
    have hsplit : {p : (Fin D → ℝ) × ℝ | metropolisStep D L v p.1 p.2 ∈ s} =
        {p | acceptPred D L v p.1 p.2 ∧ p.1 + v ∈ s} ∪
          {p | ¬ acceptPred D L v p.1 p.2 ∧ p.1 ∈ s} := by
      ext p; by_cases hp : acceptPred D L v p.1 p.2 <;> simp [metropolisStep_apply, hp]
    have hdisj : Disjoint {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2 ∧ p.1 + v ∈ s}
        {p | ¬ acceptPred D L v p.1 p.2 ∧ p.1 ∈ s} := disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [mem_ofPred_eq] at h1 h2; exact h2.1 h1.1
    have hP_eq : P v = ((cosineCubeMeasure D L).prod (uniformMeasure 0 1))
          {p | acceptPred D L v p.1 p.2 ∧ p.1 + v ∈ s} +
        ((cosineCubeMeasure D L).prod (uniformMeasure 0 1))
          {p | ¬ acceptPred D L v p.1 p.2 ∧ p.1 ∈ s} := by
      dsimp only [P]; rw [hsplit, measure_union hdisj
        ((measurableSet_acceptPred_pair hL v).compl.inter (hs.preimage measurable_fst))]
    rw [hP_eq, add_assoc, metropolis_reject_add_accept_eq hL v hs,
      metropolis_accept_measure_eq hL v hs]
  have ha_ne_top : ∀ v : Fin D → ℝ, a v ≠ ⊤ := fun v ↦
    ne_top_of_le_ne_top (measure_ne_top (cosineCubeMeasure D L) univ) <| by
      rw [cosineCubeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lintegral_mono fun y ↦ ?_; by_cases hy : y ∈ s
      · rw [indicator_of_mem hy]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      · rw [indicator_of_notMem hy]; exact bot_le
  have hsum_P : P w + P (-w) = cosineCubeMeasure D L s + cosineCubeMeasure D L s := by
    have h1 := hP_rel w; have h2 := hP_rel (-w); rw [neg_neg] at h2
    exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨ha_ne_top (-w), ha_ne_top w⟩)).mp (by
      calc (P w + P (-w)) + (a (-w) + a w) = (P w + a (-w)) + (P (-w) + a w) := by ring
        _ = (a w + cosineCubeMeasure D L s) + (a (-w) + cosineCubeMeasure D L s) := by rw [h1, h2]
        _ = (cosineCubeMeasure D L s + cosineCubeMeasure D L s) + (a (-w) + a w) := by ring)
  change (stepLaw D L) _ = _; rw [prod_rademacher_measure_eval hL
      {p : (Fin D → ℝ) × ℝ | metropolisStep D L w p.1 p.2 ∈ s}
      {p : (Fin D → ℝ) × ℝ | metropolisStep D L (-w) p.1 p.2 ∈ s}
      (hs.preimage (measurable_metropolisStep_pair hL w))
      (hs.preimage (measurable_metropolisStep_pair hL (-w)))
      ((fun p : StepTriple D ↦ metropolisStep D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2) ⁻¹' s)
      (fun _ _ ↦ by rw [mem_preimage, units_one_smul]; rfl)
      (fun _ _ ↦ by rw [mem_preimage, units_neg_one_smul]; rfl),
    ← mul_add, hsum_P, mul_add, ← add_mul]; simp_rw [one_div]
  rw [ENNReal.inv_two_add_inv_two, one_mul]

private lemma metropolis_reject_pair_real {D : ℕ} {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ) :
    ((cosineCubeMeasure D L).prod (uniformMeasure 0 1)).real
        {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L v p.1 p.2} =
      (1 / 2 : ℝ) * ∫ x : Fin D → ℝ, |cosineCubeDensity D L x - cosineCubeDensity D L (x - v)| := by
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  have hacc := metropolis_accept_measure_eq hL v MeasurableSet.univ
  simp_rw [mem_univ, and_true, indicator_univ] at hacc
  have hint1 := integrable_cosineCubeDensity D hL; have hint2 := hint1.comp_sub_right v
  have hmin_eq : (fun x : Fin D → ℝ ↦
      min (cosineCubeDensity D L (x - v)) (cosineCubeDensity D L x)) = fun x ↦
      (cosineCubeDensity D L (x - v) + cosineCubeDensity D L x -
        |cosineCubeDensity D L (x - v) - cosineCubeDensity D L x|) / 2 :=
    funext fun x ↦ by
      rcases le_total (cosineCubeDensity D L (x - v)) (cosineCubeDensity D L x) with h | h <;>
        [rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)];
         rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]] <;> ring
  have hint_sum : Integrable (fun x : Fin D → ℝ ↦
      cosineCubeDensity D L (x - v) + cosineCubeDensity D L x) := hint2.add hint1
  have hint_abs : Integrable (fun x : Fin D → ℝ ↦
      |cosineCubeDensity D L (x - v) - cosineCubeDensity D L x|) := (hint2.sub hint1).abs
  have hmin_nn : ∀ x : Fin D → ℝ,
      0 ≤ min (cosineCubeDensity D L (x - v)) (cosineCubeDensity D L x) :=
    fun x ↦ le_min (cosineCubeDensity_nonneg D L _) (cosineCubeDensity_nonneg D L _)
  rw [← ofReal_integral_eq_lintegral_ofReal (by
        rw [hmin_eq]; exact (hint_sum.sub hint_abs).div_const 2)
      (Filter.Eventually.of_forall hmin_nn)] at hacc
  rw [show {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L v p.1 p.2} =
      {p : (Fin D → ℝ) × ℝ | acceptPred D L v p.1 p.2}ᶜ from rfl,
    measureReal_compl (measurableSet_acceptPred_pair hL v), measureReal_def, measure_univ,
    ENNReal.toReal_one, measureReal_def, hacc, ENNReal.toReal_ofReal (integral_nonneg hmin_nn),
    hmin_eq, integral_div, integral_sub hint_sum hint_abs, integral_add hint2 hint1,
    integral_sub_right_eq_self (cosineCubeDensity D L) v, integral_cosineCubeDensity D hL,
    show ∫ x : Fin D → ℝ, |cosineCubeDensity D L (x - v) - cosineCubeDensity D L x| =
      ∫ x : Fin D → ℝ, |cosineCubeDensity D L x - cosineCubeDensity D L (x - v)| from
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ abs_sub_comm _ _)]; ring

/-- Rejection probability bound for one randomized Rademacher Metropolis--Hastings step. -/
theorem metropolis_reject_prob_le (D : ℕ) {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ) :
    ((cosineCubeMeasure D L).prod (rademacherUnitsMeasure.prod (uniformMeasure 0 1))).real
        {p | ¬ acceptPred D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2} ≤
      (Real.pi / (2 * L)) * Real.sqrt (∑ j : Fin D, (w j) ^ 2) := by
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  have hprod := prod_rademacher_measure_eval hL {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L w p.1 p.2}
    {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L (-w) p.1 p.2}
    (measurableSet_acceptPred_pair hL w).compl (measurableSet_acceptPred_pair hL (-w)).compl
    {p : StepTriple D | ¬ acceptPred D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2}
    (fun _ _ ↦ by rw [mem_ofPred_eq, units_one_smul]; rfl)
    (fun _ _ ↦ by rw [mem_ofPred_eq, units_neg_one_smul]; rfl)
  have hreal : (stepLaw D L).real {p | ¬ acceptPred D L (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2} =
      (1 / 2 : ℝ) * ((cosineCubeMeasure D L).prod (uniformMeasure 0 1)).real
        {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L w p.1 p.2} + (1 / 2 : ℝ) *
        ((cosineCubeMeasure D L).prod (uniformMeasure 0 1)).real
        {p : (Fin D → ℝ) × ℝ | ¬ acceptPred D L (-w) p.1 p.2} := by
    rw [measureReal_def, stepLaw] at *; rw [hprod, ENNReal.toReal_add
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (ENNReal.mul_ne_top (by simp)
      (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul, measureReal_def,
      measureReal_def]; simp_rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hsymm : ∫ x : Fin D → ℝ, |cosineCubeDensity D L x - cosineCubeDensity D L (x - (-w))| =
      ∫ x : Fin D → ℝ, |cosineCubeDensity D L x - cosineCubeDensity D L (x - w)| := by
    simp_rw [sub_neg_eq_add]; rw [← integral_sub_right_eq_self
      (fun x : Fin D → ℝ ↦ |cosineCubeDensity D L x - cosineCubeDensity D L (x + w)|) w]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [sub_add_cancel, abs_sub_comm])
  change (stepLaw D L).real _ ≤ _
  rw [hreal, metropolis_reject_pair_real hL w, metropolis_reject_pair_real hL (-w), hsymm]
  linarith [tv_shift_cosineCubeDensity_le D hL w]

/-- The online Metropolis--Hastings partial-coloring walk state `(S_r, A_r)` after $r$ steps. -/
@[expose] noncomputable def walkState {m D : ℕ} (L : ℝ) (v : Fin m → Fin D → ℝ) (ε : Fin m → ℤˣ)
    (Z : Fin D → ℝ) (U : Fin m → ℝ) : ℕ → (Fin D → ℝ) × Finset (Fin m)
  | 0 => (Z, ∅)
  | r + 1 => let st := walkState L v ε Z U r; if h : r < m then
      let i : Fin m := ⟨r, h⟩; let w : Fin D → ℝ := ((ε i : ℤ) : ℝ) • v i
      @ite _ (acceptPred D L w st.1 (U i)) (Classical.propDecidable _)
        (st.1 + w, insert i st.2) st else st

/-- Base case of `PaperLib.Discrepancy.walkState` at step `0`. -/
@[simp] theorem walkState_zero {m D : ℕ} (L : ℝ) (v : Fin m → Fin D → ℝ)
    (ε : Fin m → ℤˣ) (Z : Fin D → ℝ) (U : Fin m → ℝ) : walkState L v ε Z U 0 = (Z, ∅) := rfl

/-- Step recurrence of `PaperLib.Discrepancy.walkState`. -/
theorem walkState_succ {m D : ℕ} (L : ℝ) (v : Fin m → Fin D → ℝ)
    (ε : Fin m → ℤˣ) (Z : Fin D → ℝ) (U : Fin m → ℝ) (r : ℕ)
    [∀ i : Fin m, Decidable (acceptPred D L (((ε i : ℤ) : ℝ) • v i)
      (walkState L v ε Z U r).1 (U i))] :
    walkState L v ε Z U (r + 1) = let st := walkState L v ε Z U r; if h : r < m then
      let i : Fin m := ⟨r, h⟩; let w : Fin D → ℝ := ((ε i : ℤ) : ℝ) • v i
      if acceptPred D L w st.1 (U i) then (st.1 + w, insert i st.2) else st else st :=
  dite_congr rfl (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)) (fun _ ↦ rfl)

section
variable {m D : ℕ} (L : ℝ) (v : Fin m → Fin D → ℝ) (ε : Fin m → ℤˣ) (Z : Fin D → ℝ) (U : Fin m → ℝ)

private lemma walkState_succ_lt {r : ℕ} (hr : r < m)
    [Decidable (acceptPred D L (((ε ⟨r, hr⟩ : ℤ) : ℝ) • v ⟨r, hr⟩)
      (walkState L v ε Z U r).1 (U ⟨r, hr⟩))] : walkState L v ε Z U (r + 1) =
    let st := walkState L v ε Z U r; let i : Fin m := ⟨r, hr⟩
    if acceptPred D L (((ε i : ℤ) : ℝ) • v i) st.1 (U i) then
      (st.1 + ((ε i : ℤ) : ℝ) • v i, insert i st.2) else st := by
  dsimp only [walkState]; rw [dite_true_eq hr]; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma walkState_succ_not_lt {r : ℕ} (hr : ¬ r < m) :
    walkState L v ε Z U (r + 1) = walkState L v ε Z U r := by
  classical
  rw [walkState_succ]; exact dite_false_eq hr _ _

private lemma walkState_snd_lt (r : ℕ) : ∀ i ∈ (walkState L v ε Z U r).2, i.val < r := by
  classical
  induction r with
  | zero => intro i hi; rw [walkState_zero] at hi; exact False.elim (Finset.notMem_empty i hi)
  | succ r ih =>
    intro i hi; by_cases hr : r < m
    · rw [walkState_succ_lt L v ε Z U hr] at hi; dsimp only at hi; split_ifs at hi
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Nat.lt_succ_self r
        · exact (ih i hi').trans (Nat.lt_succ_self r)
      · exact (ih i hi).trans (Nat.lt_succ_self r)
    · rw [walkState_succ_not_lt L v ε Z U hr] at hi; exact (ih i hi).trans (Nat.lt_succ_self r)

private lemma walkState_fst_eq_add_sum {r : ℕ} (hr : r ≤ m) :
    (walkState L v ε Z U r).1 = Z + ∑ i ∈ (walkState L v ε Z U r).2, ((ε i : ℤ) : ℝ) • v i := by
  classical
  induction r with
  | zero => rw [walkState_zero]; simp
  | succ r ih =>
    have hr' := Nat.lt_of_succ_le hr; have ih' := ih hr'.le
    rw [walkState_succ_lt L v ε Z U hr']; dsimp only
    have hnot : (⟨r, hr'⟩ : Fin m) ∉ (walkState L v ε Z U r).2 := fun hm ↦
      Nat.lt_irrefl r (walkState_snd_lt L v ε Z U r ⟨r, hr'⟩ hm)
    split_ifs; · rw [Finset.sum_insert hnot, ih', add_right_comm, add_assoc]
    · exact ih'

private lemma walkState_snd_filter {r k : ℕ} (hrk : r ≤ k) :
    (walkState L v ε Z U k).2.filter (fun i : Fin m ↦ i.val < r) = (walkState L v ε Z U r).2 := by
  classical
  induction k, hrk using Nat.le_induction with
  | base => exact Finset.filter_true_of_mem fun i hi ↦ walkState_snd_lt L v ε Z U r i hi
  | succ k hk ih =>
    by_cases hkm : k < m
    · rw [walkState_succ_lt L v ε Z U hkm]; dsimp only; split_ifs
      · rw [Finset.filter_insert, ite_false_eq (not_lt.mpr hk : ¬ (⟨k, hkm⟩ : Fin m).val < r), ih]
      · exact ih
    · rw [walkState_succ_not_lt L v ε Z U hkm]; exact ih

private lemma walkState_mem_snd_iff {r : ℕ} (hr : r < m) : (⟨r, hr⟩ : Fin m) ∈
    (walkState L v ε Z U m).2 ↔ acceptPred D L (((ε ⟨r, hr⟩ : ℤ) : ℝ) • v ⟨r, hr⟩)
      (walkState L v ε Z U r).1 (U ⟨r, hr⟩) := by
  classical
  rw [show (⟨r, hr⟩ : Fin m) ∈ (walkState L v ε Z U m).2 ↔ (⟨r, hr⟩ : Fin m) ∈
      (walkState L v ε Z U (r + 1)).2 by simp only [← walkState_snd_filter L v ε Z U
        (r := r + 1) (k := m) hr, Finset.mem_filter, Nat.lt_succ_self, and_true],
    walkState_succ_lt L v ε Z U hr]; dsimp only
  have hnot : (⟨r, hr⟩ : Fin m) ∉ (walkState L v ε Z U r).2 := fun hm ↦
    Nat.lt_irrefl r (walkState_snd_lt L v ε Z U r ⟨r, hr⟩ hm)
  split_ifs with hacc <;> simp [hnot, hacc]

end

private lemma walkState_fst_pos {m D : ℕ} {L : ℝ} (v : Fin m → Fin D → ℝ) (ε : Fin m → ℤˣ)
    {Z : Fin D → ℝ} (hZ : 0 < cosineCubeDensity D L Z) {U : Fin m → ℝ} (hU : ∀ i, 0 ≤ U i)
    (r : ℕ) : 0 < cosineCubeDensity D L (walkState L v ε Z U r).1 := by
  classical
  induction r with | zero => rwa [walkState_zero] | succ r ih =>
    by_cases hr : r < m
    · rw [walkState_succ_lt L v ε Z U hr]; dsimp only; split_ifs with hacc
      · exact lt_of_le_of_lt (mul_nonneg (hU ⟨r, hr⟩) ih.le) hacc.2
      · exact ih
    · rw [walkState_succ_not_lt L v ε Z U hr]; exact ih

private abbrev WalkTriple (m D : ℕ) := (Fin D → ℝ) × (Fin m → ℤˣ) × (Fin m → ℝ)

private abbrev WalkSample (m : ℕ) := (Fin m → ℤˣ) × (Fin m → ℝ)

private noncomputable abbrev unitUniformPi (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ ↦ uniformMeasure 0 1)

private noncomputable abbrev walkMeasure (m D : ℕ) (L : ℝ) : Measure (WalkTriple m D) :=
  (cosineCubeMeasure D L).prod ((rademacherUnitsPi m).prod (unitUniformPi m))

private lemma measurable_walkState_triple {m D : ℕ} {L : ℝ} (hL : 0 < L)
    (v : Fin m → Fin D → ℝ) (r : ℕ) :
    Measurable (fun p : WalkTriple m D ↦ walkState L v p.2.1 p.1 p.2.2 r) := by
  classical
  induction r with | zero => exact measurable_fst.prodMk measurable_const | succ r ih =>
    by_cases hr : r < m
    · let i : Fin m := ⟨r, hr⟩
      rw [show (fun p : WalkTriple m D ↦ walkState L v p.2.1 p.1 p.2.2 (r + 1)) = fun p ↦
          if acceptPred D L (((p.2.1 i : ℤ) : ℝ) • v i) (walkState L v p.2.1 p.1 p.2.2 r).1
            (p.2.2 i) then ((walkState L v p.2.1 p.1 p.2.2 r).1 + ((p.2.1 i : ℤ) : ℝ) • v i,
            insert i (walkState L v p.2.1 p.1 p.2.2 r).2) else walkState L v p.2.1 p.1 p.2.2 r
        from funext fun p ↦ walkState_succ_lt L v p.2.1 p.1 p.2.2 hr]
      have hst1 := measurable_fst.comp ih
      have hw : Measurable (fun p : WalkTriple m D ↦ ((p.2.1 i : ℤ) : ℝ) • v i) :=
        (Measurable.of_discrete (f := fun ε : Fin m → ℤˣ ↦ ((ε i : ℤ) : ℝ) • v i)).comp
          (measurable_fst.comp measurable_snd)
      have hm_acc := measurableSet_acceptPred_comp hL hw hst1
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      exact Measurable.ite hm_acc ((hst1.add hw).prodMk ((Measurable.of_discrete
        (f := fun s : Finset (Fin m) ↦ insert i s)).comp (measurable_snd.comp ih))) ih
    · rw [show (fun p : WalkTriple m D ↦ walkState L v p.2.1 p.1 p.2.2 (r + 1)) = fun p ↦
          walkState L v p.2.1 p.1 p.2.2 r from funext fun p ↦ walkState_succ_not_lt L v p.2.1 p.1
          p.2.2 hr]; exact ih

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β)
    (ν₁ : Measure γ) (ν₂ : Measure δ) [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) :=
  (MeasurePreserving.symm .prodAssoc (measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂))).comp <|
    ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)).comp <|
    ((MeasurePreserving.id μ₁).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id
      ν₂))).comp <| ((MeasurePreserving.id μ₁).prod (MeasurePreserving.symm .prodAssoc
      (measurePreserving_prodAssoc μ₂ ν₁ ν₂))).comp <|
      measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)

private noncomputable def walkSplice {m : ℕ} {α : Type} (r : ℕ) (a' a : Fin m → α) : Fin m → α :=
  fun k ↦ if k.val < r then a' k else a k

private lemma walkSplice_succ_eq_update {m : ℕ} {α : Type} {r : ℕ} (hr : r < m) (a' a : Fin m → α) :
    walkSplice (r + 1) a' a = Function.update (walkSplice r a' a) ⟨r, hr⟩ (a' ⟨r, hr⟩) := by
  ext k; by_cases hk : k = ⟨r, hr⟩
  · subst hk; rw [Function.update_self, walkSplice, ite_true_eq (Nat.lt_succ_self r)]
  · rw [Function.update_of_ne hk]; by_cases hlt : k.val < r
    · rw [walkSplice, walkSplice, ite_true_eq (hlt.trans (Nat.lt_succ_self r)), ite_true_eq hlt]
    · rw [walkSplice, walkSplice, ite_false_eq hlt, ite_false_eq (fun h ↦ hlt
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun heq ↦ hk (Fin.ext heq)))]

private lemma measurable_walkSplice {m : ℕ} {α : Type} [MeasurableSpace α] (r : ℕ) :
    Measurable (fun q : (Fin m → α) × (Fin m → α) ↦ walkSplice r q.1 q.2) := by
  rw [measurable_pi_iff]; intro j; by_cases hj : j.val < r
  · rw [show (fun q : (Fin m → α) × (Fin m → α) ↦ walkSplice r q.1 q.2 j) = fun q ↦ q.1 j from
      funext fun q ↦ ite_true_eq hj _ _]; exact (measurable_pi_apply j).comp measurable_fst
  · rw [show (fun q : (Fin m → α) × (Fin m → α) ↦ walkSplice r q.1 q.2 j) = fun q ↦ q.2 j from
      funext fun q ↦ ite_false_eq hj _ _]; exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_fun_update {m : ℕ} {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    {f : X → Fin m → α} (hf : Measurable f) (i : Fin m) {g : X → α} (hg : Measurable g) :
    Measurable (fun x ↦ Function.update (f x) i (g x)) := by
  rw [measurable_pi_iff]; intro k; by_cases hk : k = i
  · subst hk; rw [show (fun x ↦ Function.update (f x) k (g x) k) = g from funext fun _ ↦
      Function.update_self _ _ _]; exact hg
  · rw [show (fun x ↦ Function.update (f x) i (g x) k) = fun x ↦ f x k from funext fun _ ↦
      Function.update_of_ne hk _ _]; exact (measurable_pi_apply k).comp hf

private noncomputable abbrev piFinEquiv (α : Type) [MeasurableSpace α] {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) i

private noncomputable def sampleSplit {n : ℕ} (i : Fin (n + 1)) :
    WalkSample (n + 1) → (ℤˣ × ℝ) × WalkSample n := fun s ↦
  (((piFinEquiv ℤˣ i s.1).1, (piFinEquiv ℝ i s.2).1),
    ((piFinEquiv ℤˣ i s.1).2, (piFinEquiv ℝ i s.2).2))

private lemma measurePreserving_sampleSplit {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (sampleSplit i) ((rademacherUnitsPi (n + 1)).prod (unitUniformPi (n + 1)))
      ((rademacherUnitsMeasure.prod (uniformMeasure 0 1)).prod
        ((rademacherUnitsPi n).prod (unitUniformPi n))) :=
  (measurePreserving_prodProdProdComm rademacherUnitsMeasure (rademacherUnitsPi n)
      (uniformMeasure 0 1) (unitUniformPi n)).comp <|
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacherUnitsMeasure) i).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1) i)

private lemma piFinSuccAbove_symm_update {n : ℕ} {α : Type} [MeasurableSpace α] (i : Fin (n + 1))
    (c : α) (a : Fin (n + 1) → α) :
    let e := piFinEquiv α i; Function.update a i c = e.symm (c, (e a).2) := by
  intro e; apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext (Function.update_self _ _ _)
    (funext fun j ↦ Function.update_of_ne (Fin.succAbove_ne i j) _ _)

private lemma walkSplice_piFinSuccAbove_symm {n : ℕ} {α : Type} [MeasurableSpace α] {r : ℕ}
    (hr : r < n + 1) (c : α) (a' a : Fin (n + 1) → α) : let i : Fin (n + 1) := ⟨r, hr⟩
    let e := piFinEquiv α i; walkSplice r a' a = walkSplice r (e.symm (c, (e a').2)) a := by
  intro i e; ext k; by_cases hk : k.val < r
  · rw [walkSplice, walkSplice, ite_true_eq hk, ite_true_eq hk]
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show k ≠ i from fun h ↦
      Nat.lt_irrefl r (by subst h; exact hk))
    rw [← hj]; exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (c, (e a').2))) j).symm
  · rw [walkSplice, walkSplice, ite_false_eq hk, ite_false_eq hk]

private def walkProj {n D : ℕ} (i : Fin (n + 1)) (q : WalkTriple (n + 1) D) : StepTriple D :=
  (q.1, (q.2.1 i, q.2.2 i))

private lemma measurable_walkProj {n D : ℕ} (i : Fin (n + 1)) : Measurable (walkProj (D := D) i) :=
  measurable_fst.prodMk (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))

private noncomputable def walkMarginalProj {n D : ℕ} (L : ℝ) (v : Fin (n + 1) → Fin D → ℝ)
    (i : Fin (n + 1)) (q : WalkTriple (n + 1) D) : StepTriple D :=
  ((walkState L v q.2.1 q.1 q.2.2 i.val).1, (q.2.1 i, q.2.2 i))

private lemma measurable_walkMarginalProj {n D : ℕ} {L : ℝ} (hL : 0 < L)
    (v : Fin (n + 1) → Fin D → ℝ) (i : Fin (n + 1)) : Measurable (walkMarginalProj L v i) :=
  (measurable_fst.comp (measurable_walkState_triple hL v i.val)).prodMk
    (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))

private noncomputable def walkUpdateStep {n D : ℕ} (L : ℝ) (w : Fin D → ℝ) (i : Fin (n + 1))
    (q : WalkTriple (n + 1) D × (ℤˣ × ℝ)) : WalkTriple (n + 1) D :=
  (metropolisStep D L (((q.1.2.1 i : ℤ) : ℝ) • w) q.1.1 (q.1.2.2 i),
    (Function.update q.1.2.1 i q.2.1, Function.update q.1.2.2 i q.2.2))

private lemma measurable_walkUpdateStep {n D : ℕ} {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ)
    (i : Fin (n + 1)) : Measurable (walkUpdateStep L w i) :=
  ((measurable_metropolisStep_triple hL w).comp ((measurable_walkProj i).comp
    measurable_fst)).prodMk ((measurable_fun_update (measurable_fst.comp (measurable_snd.comp
    measurable_fst)) i (measurable_fst.comp measurable_snd)).prodMk (measurable_fun_update
    (measurable_snd.comp (measurable_snd.comp measurable_fst)) i (measurable_snd.comp
    measurable_snd)))

private lemma metropolisStep_update_law {n D : ℕ} {L : ℝ} (hL : 0 < L) (w : Fin D → ℝ)
    (i : Fin (n + 1)) :
    ((walkMeasure (n + 1) D L).prod (rademacherUnitsMeasure.prod (uniformMeasure 0 1))).map
      (walkUpdateStep L w i) = walkMeasure (n + 1) D L := by
  let μ := cosineCubeMeasure D L; let ν := walkMeasure (n + 1) D L; let π₁ := stepLaw D L
  let S_n := (rademacherUnitsPi n).prod (unitUniformPi n); let U₁ := rademacherUnitsMeasure.prod
    (uniformMeasure 0 1); let e₁ := piFinEquiv ℤˣ i; let e₂ := piFinEquiv ℝ i
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  have hmp₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ rademacherUnitsMeasure) i
  have hmp₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1) i
  let ψ₂ : WalkTriple (n + 1) D × (ℤˣ × ℝ) → StepTriple D × ((ℤˣ × (Fin n → ℤˣ)) ×
      (ℝ × (Fin n → ℝ))) := fun q ↦ (walkProj i q.1, ((q.2.1, (e₁ q.1.2.1).2), (q.2.2,
      (e₂ q.1.2.2).2)))
  have hmp_ψ₂ : MeasurePreserving ψ₂ (ν.prod U₁) (π₁.prod ((rademacherUnitsMeasure.prod
      (rademacherUnitsPi n)).prod ((uniformMeasure 0 1).prod (unitUniformPi n)))) :=
    ((MeasurePreserving.id π₁).prod (measurePreserving_prodProdProdComm rademacherUnitsMeasure
      (uniformMeasure 0 1) (rademacherUnitsPi n) (unitUniformPi n))).comp <| ((MeasurePreserving.id
      π₁).prod Measure.measurePreserving_swap).comp <| (measurePreserving_prodAssoc π₁ S_n
      U₁).comp <| ((MeasurePreserving.symm .prodAssoc (measurePreserving_prodAssoc μ U₁
      S_n)).prod (MeasurePreserving.id U₁)).comp <| (((MeasurePreserving.id μ).prod
      (measurePreserving_sampleSplit i)).prod (MeasurePreserving.id U₁))
  rw [show walkUpdateStep L w i = Prod.map (fun p : StepTriple D ↦ metropolisStep D L
        (((p.2.1 : ℤ) : ℝ) • w) p.1 p.2.2) (Prod.map e₁.symm e₂.symm) ∘ ψ₂ from funext fun q ↦
      Prod.ext rfl (Prod.ext (piFinSuccAbove_symm_update i q.2.1 q.1.2.1)
        (piFinSuccAbove_symm_update i q.2.2 q.1.2.2)), ← Measure.map_map
      ((measurable_metropolisStep_triple hL w).prodMap (e₁.symm.measurable.prodMap
      e₂.symm.measurable)) hmp_ψ₂.measurable, hmp_ψ₂.map_eq, ← Measure.map_prod_map _ _
      (measurable_metropolisStep_triple hL w) (e₁.symm.measurable.prodMap e₂.symm.measurable),
    cosineCubeMeasure_map_metropolisStep D hL w, ← Measure.map_prod_map _ _ e₁.symm.measurable
      e₂.symm.measurable, rademacherUnitsPi_def]
  dsimp only [unitUniformPi, walkMeasure]; rw [rademacherUnitsPi_def,
    (MeasurePreserving.symm e₁ hmp₁).map_eq, (MeasurePreserving.symm e₂ hmp₂).map_eq]

private lemma measurable_walkState_splice {n D : ℕ} {L : ℝ} (hL : 0 < L)
    (v : Fin (n + 1) → Fin D → ℝ) (r : ℕ) : Measurable (fun p : WalkTriple (n + 1) D ×
      WalkSample (n + 1) ↦ ((walkState L v p.1.2.1 p.1.1 p.1.2.2 r).1,
      (walkSplice r p.2.1 p.1.2.1, walkSplice r p.2.2 p.1.2.2))) :=
  (measurable_fst.comp ((measurable_walkState_triple hL v r).comp measurable_fst)).prodMk
    (((measurable_walkSplice r).comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
      ((measurable_walkSplice r).comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))))

private lemma walkState_law_induction {n D : ℕ} {L : ℝ} (hL : 0 < L)
    (v : Fin (n + 1) → Fin D → ℝ) (r : ℕ) (hr : r ≤ n + 1) :
    ((walkMeasure (n + 1) D L).prod ((rademacherUnitsPi (n + 1)).prod (unitUniformPi (n + 1)))).map
      (fun p ↦ ((walkState L v p.1.2.1 p.1.1 p.1.2.2 r).1,
        (walkSplice r p.2.1 p.1.2.1, walkSplice r p.2.2 p.1.2.2))) = walkMeasure (n + 1) D L := by
  classical
  let ν := walkMeasure (n + 1) D L; let S_n := (rademacherUnitsPi n).prod (unitUniformPi n)
  have := isProbabilityMeasure_cosineCubeMeasure D hL; induction r with
  | zero =>
    rw [show (fun p : WalkTriple (n + 1) D × WalkSample (n + 1) ↦ ((walkState L v p.1.2.1 p.1.1
        p.1.2.2 0).1, (walkSplice 0 p.2.1 p.1.2.1, walkSplice 0 p.2.2 p.1.2.2))) = Prod.fst from
      funext fun p ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ by simp [walkSplice])
        (funext fun _ ↦ by simp [walkSplice])), measurePreserving_fst.map_eq]
  | succ r ih =>
    have hr' := Nat.lt_of_succ_le hr; have ihr := ih hr'.le; let i : Fin (n + 1) := ⟨r, hr'⟩
    let e₁ := piFinEquiv ℤˣ i; let e₂ := piFinEquiv ℝ i
    let F_r : WalkTriple (n + 1) D × WalkSample (n + 1) → WalkTriple (n + 1) D := fun p ↦
      ((walkState L v p.1.2.1 p.1.1 p.1.2.2 r).1,
        (walkSplice r p.2.1 p.1.2.1, walkSplice r p.2.2 p.1.2.2))
    have hFr1_eq : (fun p ↦ ((walkState L v p.1.2.1 p.1.1 p.1.2.2 (r + 1)).1,
        (walkSplice (r + 1) p.2.1 p.1.2.1, walkSplice (r + 1) p.2.2 p.1.2.2))) =
        fun p ↦ walkUpdateStep L (v i) i (F_r p, (p.2.1 i, p.2.2 i)) := funext fun p ↦ Prod.ext (by
      dsimp only [walkUpdateStep, F_r, walkSplice, i]
      rw [walkState_succ_lt L v p.1.2.1 p.1.1 p.1.2.2 hr']; dsimp only
      rw [ite_false_eq (Nat.lt_irrefl r : ¬ i.val < r), ite_false_eq
          (Nat.lt_irrefl r : ¬ i.val < r),
        metropolisStep_apply]
      by_cases hacc : acceptPred D L (((p.1.2.1 i : ℤ) : ℝ) • v i)
          (walkState L v p.1.2.1 p.1.1 p.1.2.2 r).1 (p.1.2.2 i)
      · rw [ite_true_eq hacc, ite_true_eq hacc]
      · rw [ite_false_eq hacc, ite_false_eq hacc])
      (Prod.ext (walkSplice_succ_eq_update hr' p.2.1 p.1.2.1)
        (walkSplice_succ_eq_update hr' p.2.2 p.1.2.2))
    have hpair_law : (ν.prod ((rademacherUnitsPi (n + 1)).prod (unitUniformPi (n + 1)))).map
        (fun p ↦ (F_r p, (p.2.1 i, p.2.2 i))) =
        ν.prod (rademacherUnitsMeasure.prod (uniformMeasure 0 1)) := by
      let ψ₁ : WalkTriple (n + 1) D × WalkSample (n + 1) → (WalkTriple (n + 1) D × WalkSample n) ×
          (ℤˣ × ℝ) := fun p ↦ ((p.1, (sampleSplit i p.2).2), (sampleSplit i p.2).1)
      have hmp_ψ₁ : MeasurePreserving ψ₁ (ν.prod ((rademacherUnitsPi (n + 1)).prod (unitUniformPi
          (n + 1)))) ((ν.prod S_n).prod (rademacherUnitsMeasure.prod (uniformMeasure 0 1))) :=
        (MeasurePreserving.symm .prodAssoc (measurePreserving_prodAssoc ν S_n _)).comp <|
          ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap.comp
            (measurePreserving_sampleSplit i)))
      let f_base : WalkTriple (n + 1) D × WalkSample n → WalkTriple (n + 1) D :=
        fun q ↦ F_r (q.1, (e₁.symm (1, q.2.1), e₂.symm (0, q.2.2)))
      have hf_base_meas : Measurable f_base := (measurable_walkState_splice hL v r).comp
        (measurable_fst.prodMk ((e₁.symm.measurable.comp (measurable_const.prodMk
          (measurable_fst.comp measurable_snd))).prodMk (e₂.symm.measurable.comp
          (measurable_const.prodMk (measurable_snd.comp measurable_snd)))))
      have hFr_eq : ∀ p, F_r p = f_base (ψ₁ p).1 := fun p ↦ by
        dsimp only [f_base, F_r, ψ₁, sampleSplit]; exact Prod.ext rfl (Prod.ext
          (walkSplice_piFinSuccAbove_symm hr' 1 p.2.1 p.1.2.1)
          (walkSplice_piFinSuccAbove_symm hr' 0 p.2.2 p.1.2.2))
      have hbase_law : (ν.prod S_n).map f_base = ν := by
        have hlift : (ν.prod S_n).map f_base = ((ν.prod S_n).prod (rademacherUnitsMeasure.prod
            (uniformMeasure 0 1))).map (f_base ∘ Prod.fst) := by
          rw [← Measure.map_map hf_base_meas measurable_fst, measurePreserving_fst.map_eq]
        rw [hlift, ← hmp_ψ₁.map_eq, Measure.map_map (hf_base_meas.comp measurable_fst)
          hmp_ψ₁.measurable, show (f_base ∘ Prod.fst) ∘ ψ₁ = F_r from
            funext fun p ↦ (hFr_eq p).symm]; exact ihr
      rw [show (fun p ↦ (F_r p, (p.2.1 i, p.2.2 i))) = Prod.map f_base id ∘ ψ₁ from
          funext fun p ↦ Prod.ext (hFr_eq p) rfl, ← Measure.map_map
          (hf_base_meas.prodMap measurable_id) hmp_ψ₁.measurable, hmp_ψ₁.map_eq,
        ← Measure.map_prod_map _ _ hf_base_meas measurable_id, hbase_law, Measure.map_id]
    have hcomp : (fun p : WalkTriple (n + 1) D × WalkSample (n + 1) ↦ walkUpdateStep L (v i) i
        (F_r p, (p.2.1 i, p.2.2 i))) = walkUpdateStep L (v i) i ∘ fun p ↦
        (F_r p, (p.2.1 i, p.2.2 i)) := rfl
    have hm_pair : Measurable (fun p : WalkTriple (n + 1) D × WalkSample (n + 1) ↦
        (F_r p, (p.2.1 i, p.2.2 i))) := (measurable_walkState_splice hL v r).prodMk
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    rw [hFr1_eq, hcomp, ← Measure.map_map (measurable_walkUpdateStep hL (v i) i) hm_pair,
      hpair_law, metropolisStep_update_law hL (v i) i]

private lemma walkState_marginal_law {n D : ℕ} {L : ℝ} (hL : 0 < L)
    (v : Fin (n + 1) → Fin D → ℝ) (i : Fin (n + 1)) :
    (walkMeasure (n + 1) D L).map (walkMarginalProj L v i) = stepLaw D L := by
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  have hmap_proj : (walkMeasure (n + 1) D L).map (walkProj i) = stepLaw D L := by
    have hmp₁ := measurePreserving_eval (fun _ : Fin (n + 1) ↦ rademacherUnitsMeasure) i
    have hmp₂ := measurePreserving_eval (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1) i
    change (walkMeasure (n + 1) D L).map
      (Prod.map id (Prod.map (Function.eval i) (Function.eval i))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (hmp₁.measurable.prodMap hmp₂.measurable),
      Measure.map_id, ← Measure.map_prod_map _ _ hmp₁.measurable hmp₂.measurable,
      rademacherUnitsPi_def]
    dsimp only [unitUniformPi, stepLaw]
    rw [hmp₁.map_eq, hmp₂.map_eq]
  have hmap_lhs :=
      congrArg (Measure.map (walkProj i)) (walkState_law_induction hL v i.val i.isLt.le)
  rw [Measure.map_map (measurable_walkProj i) (measurable_walkState_splice hL v i.val),
    show walkProj i ∘ (fun p : WalkTriple (n + 1) D × WalkSample (n + 1) ↦ ((walkState L v p.1.2.1
      p.1.1 p.1.2.2 i.val).1, (walkSplice i.val p.2.1 p.1.2.1, walkSplice i.val p.2.2 p.1.2.2))) =
        walkMarginalProj L v i ∘ Prod.fst from funext fun p ↦ Prod.ext rfl (Prod.ext
      (ite_false_eq (Nat.lt_irrefl i.val) _ _) (ite_false_eq (Nat.lt_irrefl i.val) _ _)),
    ← Measure.map_map (measurable_walkMarginalProj hL v i) measurable_fst,
    measurePreserving_fst.map_eq, hmap_proj] at hmap_lhs; exact hmap_lhs

/-- Unconditional proof of `Discrepancy.OnlineFisherPartialColoring` under standard Lean axioms. -/
theorem onlineFisherPartialColoring : OnlineFisherPartialColoring := by
  intro m D v T hT; rcases m with _ | n
  · exact onlineFisherPartialColoring_zero_left D v hT
  let L : ℝ := T / 2; have hL : 0 < L := half_pos hT
  let v' : Fin (n + 1) → Fin D → ℝ := fun i j ↦ v i j
  let μ := cosineCubeMeasure D L; let U_pi := unitUniformPi (n + 1)
  have := isProbabilityMeasure_cosineCubeMeasure D hL
  let κ : Kernel (Fin (n + 1) → ℤˣ) (Finset (Fin (n + 1))) :=
    { toFun := fun ε ↦ (μ.prod U_pi).map (fun p ↦ (walkState L v' ε p.1 p.2 (n + 1)).2)
      measurable' := Measurable.of_discrete }
  have hmw : ∀ ε, Measurable (fun p : (Fin D → ℝ) × (Fin (n + 1) → ℝ) ↦
      (walkState L v' ε p.1 p.2 (n + 1)).2) := fun ε ↦ measurable_snd.comp
    ((measurable_walkState_triple hL v' (n + 1)).comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd)))
  have hκ_mk : IsMarkovKernel κ :=
    ⟨fun ε ↦ (Measure.isProbabilityMeasure_map_iff (hmw ε).aemeasurable).mpr inferInstance⟩
  refine ⟨κ, hκ_mk, ?_, ?_⟩
  · intro ε; have hZ_ae : ∀ᵐ Z ∂μ, 0 < cosineCubeDensity D L Z := by
      have hs : MeasurableSet {Z : Fin D → ℝ | ¬ 0 < cosineCubeDensity D L Z} :=
        (measurableSet_lt measurable_const (continuous_cosineCubeDensity D hL).measurable).compl
      rw [ae_iff, show μ = cosineCubeMeasure D L from rfl, cosineCubeMeasure_def,
        withDensity_apply _ hs, setLIntegral_eq_zero_iff hs
          (continuous_cosineCubeDensity D hL).measurable.ennreal_ofReal]
      exact Filter.Eventually.of_forall fun Z hZ ↦ ENNReal.ofReal_eq_zero.mpr (not_lt.mp hZ)
    have hU_ae : ∀ᵐ U ∂U_pi, ∀ i : Fin (n + 1), 0 ≤ U i := by
      rw [ae_all_iff]; intro i
      rw [ae_iff, show {U : Fin (n + 1) → ℝ | ¬ 0 ≤ U i} = (Function.eval i) ⁻¹' (Ici (0 : ℝ))ᶜ
          from rfl, (measurePreserving_eval (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)
          i).measure_preimage measurableSet_Ici.compl.nullMeasurableSet,
        show (Ici (0 : ℝ))ᶜ = {u : ℝ | ¬ 0 ≤ u} from rfl, ← ae_iff]
      exact ae_uniformMeasure_zero_one_nonneg
    have hm_ZU : MeasurableSet {p : (Fin D → ℝ) × (Fin (n + 1) → ℝ) |
        0 < cosineCubeDensity D L p.1 ∧ ∀ i : Fin (n + 1), 0 ≤ p.2 i} :=
      (measurableSet_lt measurable_const ((continuous_cosineCubeDensity D hL).measurable.comp
        measurable_fst)).inter ((MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ici).preimage
        measurable_snd)
    have hZU_ae : ∀ᵐ p ∂(μ.prod U_pi), 0 < cosineCubeDensity D L p.1 ∧ ∀ i : Fin (n + 1),
        0 ≤ p.2 i := (Measure.ae_prod_iff_ae_ae hm_ZU).mpr
      (hZ_ae.mono fun _ hZ ↦ hU_ae.mono fun _ hU ↦ ⟨hZ, hU⟩)
    change ∀ᵐ A ∂((μ.prod U_pi).map _), _; rw [ae_map_iff (hmw ε).aemeasurable .of_discrete]
    filter_upwards [hZU_ae] with ⟨Z, U⟩ ⟨hZ, hU⟩ r hr j
    have hsum_eq : ∑ i ∈ (walkState L v' ε Z U (n + 1)).2.filter (fun i : Fin (n + 1) ↦ i.val < r),
        ((ε i : ℤ) : ℝ) * v i j = (walkState L v' ε Z U r).1 j - Z j := by
      rw [walkState_snd_filter L v' ε Z U hr, walkState_fst_eq_add_sum L v' ε Z U hr,
        Pi.add_apply, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
      exact (add_sub_cancel_left (Z j) _).symm
    rw [hsum_eq]; exact (abs_sub _ _).trans ((add_le_add ((cosineCubeDensity_pos_iff D hL).mp
      (walkState_fst_pos v' ε hZ hU r) j).le ((cosineCubeDensity_pos_iff D hL).mp hZ j).le
      ).trans_eq (by dsimp only [L]; ring))
  · intro i
    have hacc_eq : {q : WalkTriple (n + 1) D | i ∉ (walkState L v' q.2.1 q.1 q.2.2 (n + 1)).2} =
        (walkMarginalProj L v' i) ⁻¹' {p : StepTriple D |
          ¬ acceptPred D L (((p.2.1 : ℤ) : ℝ) • v' i) p.1 p.2.2} := by
      ext q; exact not_congr (walkState_mem_snd_iff L v' q.2.1 q.1 q.2.2 i.isLt)
    have hm_rej : MeasurableSet {p : StepTriple D |
        ¬ acceptPred D L (((p.2.1 : ℤ) : ℝ) • v' i) p.1 p.2.2} :=
      measurableSet_rademacher_triple (measurableSet_acceptPred_pair hL (v' i)).compl
        (measurableSet_acceptPred_pair hL (-v' i)).compl
        (fun _ _ ↦ by rw [mem_ofPred_eq, units_one_smul]; rfl)
        (fun _ _ ↦ by rw [mem_ofPred_eq, units_neg_one_smul]; rfl)
    have hm_walk : MeasurableSet {q : WalkTriple (n + 1) D |
        i ∉ (walkState L v' q.2.1 q.1 q.2.2 (n + 1)).2} :=
      hacc_eq ▸ hm_rej.preimage (measurable_walkMarginalProj hL v' i)
    have hcomp_eq : (rademacherUnitsPi (n + 1) ⊗ₘ κ) {p | i ∉ p.2} =
        (walkMeasure (n + 1) D L) {q | i ∉ (walkState L v' q.2.1 q.1 q.2.2 (n + 1)).2} := by
      rw [Measure.compProd_apply (s := {p | i ∉ p.2})
        ((measurableSet_notMem_finset i).preimage measurable_snd)]
      simp_rw [show ∀ ε : Fin (n + 1) → ℤˣ, (κ ε) (Prod.mk ε ⁻¹' {p | i ∉ p.2}) = (μ.prod U_pi)
          {p | i ∉ (walkState L v' ε p.1 p.2 (n + 1)).2} from fun ε ↦ by
        change ((μ.prod U_pi).map (fun p ↦ (walkState L v' ε p.1 p.2 (n + 1)).2))
          {s : Finset (Fin (n + 1)) | i ∉ s} = _
        rw [Measure.map_apply (hmw ε) (measurableSet_notMem_finset i)]; rfl]
      let ψ_s : (Fin (n + 1) → ℤˣ) × ((Fin D → ℝ) × (Fin (n + 1) → ℝ)) → WalkTriple (n + 1) D :=
        fun p ↦ (p.2.1, (p.1, p.2.2))
      have hmp_s : MeasurePreserving ψ_s ((rademacherUnitsPi (n + 1)).prod (μ.prod U_pi))
          (walkMeasure (n + 1) D L) := (measurePreserving_prodAssoc _ _ _).comp
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id U_pi)).comp
          (MeasurePreserving.symm .prodAssoc (measurePreserving_prodAssoc _ _ _)))
      rw [← hmp_s.measure_preimage hm_walk.nullMeasurableSet,
        Measure.prod_apply (hm_walk.preimage hmp_s.measurable)]; rfl
    rw [show (rademacherUnitsPi (n + 1) ⊗ₘ κ).real {p | i ∉ p.2} = (stepLaw D L).real {p |
        ¬ acceptPred D L (((p.2.1 : ℤ) : ℝ) • v' i) p.1 p.2.2} by
      rw [measureReal_def, measureReal_def, hcomp_eq, hacc_eq, ← Measure.map_apply
        (measurable_walkMarginalProj hL v' i) hm_rej, walkState_marginal_law hL v' i]]
    exact (metropolis_reject_prob_le D hL (v' i)).trans_eq (by
      rw [show 2 * L = T by dsimp only [L]; ring, ← EuclideanSpace.real_norm_sq_eq (v i),
        Real.sqrt_sq (norm_nonneg _)])

end MetropolisWalk

example : let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ∃ (κ : Kernel (Fin 2 → ℤˣ) (Finset (Fin 2))), IsMarkovKernel κ ∧
      (∀ ε : Fin 2 → ℤˣ, ∀ᵐ A ∂(κ ε), ∀ r ≤ 2, ∀ j : Fin 2,
        |∑ i ∈ A.filter (fun i ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ 4) ∧
      (∀ i : Fin 2, (rademacherUnitsPi 2 ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / 4 * ‖v i‖) :=
  onlineFisherPartialColoring 2 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 4 (by positivity)

end PaperLib.Discrepancy
