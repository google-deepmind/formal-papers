/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant

/-!
# Generalized Hölder Inequality, Chatterjee–Diaconis, and Lubetzky–Zhao Theorems

This module establishes three foundational variational results for graphons and their
homomorphism densities under standard Lean axioms:

1. **Finite-product Hölder inequality and Finner's bound**:
   `DenseGraphLimits.lintegral_prod_le_prod_lintegral_rpow`,
   `DenseGraphLimits.homDensity_le_integral_rpow_of_maxDegree_le`, and
   `DenseGraphLimits.homDensity_le_integral_pow_maxDegree` prove Finner's generalized
   Hölder bound `t(F, W) ≤ (∫ W^r)^{e(F)/r}` whenever every vertex degree of `F` is at most `r`.

2. **AM–GM edge-power bound and Chatterjee–Diaconis replica symmetry**:
   `DenseGraphLimits.homDensity_le_integral_pow_edges`,
   `DenseGraphLimits.ae_eq_const_of_homDensity_eq_integral_pow_edges`,
   `DenseGraphLimits.chatterjeeDiaconis_le_sSup`, `DenseGraphLimits.chatterjeeDiaconis_sup_eq`,
   and `DenseGraphLimits.chatterjeeDiaconis_eq_const_of_isMax` show that for `θ ≥ 0` and
   `p ∈ (0, 1)`, the exponential random graph variational problem reduces to constant graphons,
   with every maximizer equal to a constant graphon class.

3. **Lubetzky–Zhao replica-symmetry criterion**:
   `DenseGraphLimits.monotoneOn_Icc_of_convexOn_of_le`,
   `DenseGraphLimits.monotoneOn_Icc_of_convexOn_zero_nonneg`,
   `DenseGraphLimits.lubetzkyZhao_graphonRate_ge`,
   `DenseGraphLimits.lubetzkyZhao_graphonRateOnSpace_ge`,
   `DenseGraphLimits.lubetzkyZhao_unique_minimizer`, and
   `DenseGraphLimits.lubetzkyZhao_unique_minimizer_of_strict` show that whenever a continuous
   convex minorant of `x ↦ I_p(x^{1/Δ(F)})` agrees with `I_p(T^{1/e(F)})` at `T^{Δ(F)/e(F)}`,
   the minimum entropy rate subject to `t(F, W) ≥ T` is achieved by the constant graphon
   `T^{1/e(F)}`, uniquely when supported by a positive-slope line meeting the curve in at most
   two points with `T^{Δ(F)/e(F)}` as an endpoint.

## References

* H. Finner, *A generalization of Hölder's inequality and some probability inequalities*,
  Ann. Probab. 20 (1992), 1893–1901.
* S. Chatterjee and P. Diaconis, *Estimating and understanding exponential random graph models*,
  Ann. Statist. 41 (2013), 2428–2461.
* E. Lubetzky and Y. Zhao, *On replica symmetry of large deviations in random graphs*,
  Random Structures Algorithms 47 (2015), 109–146.
* Frank den Hollander, Maarten Markering, *Breaking of ensemble equivalence for dense random
  graphs under a single constraint*, arXiv:2107.04351 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped unitInterval ENNReal Topology

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### Measure-Preserving Marginal and Integrability Helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem finset_prod_rpow_ennreal {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private theorem measurePreserving_comp_embedding {ι V : Type*} [Fintype ι] [Fintype V]
    (f : ι ↪ V) :
    MeasurePreserving (fun x : V → Ω ↦ x ∘ f)
      (Measure.pi fun _ : V ↦ μ) (Measure.pi fun _ : ι ↦ μ) := by
  classical
  have hmeas : Measurable (fun x : V → Ω ↦ x ∘ f) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let S : V → Set Ω := fun v ↦
    if hv : ∃ i : ι, f i = v then s (Classical.choose hv) else Set.univ
  have hS : ∀ i : ι, S (f i) = s i := fun i ↦ by
    have hmem : ∃ j : ι, f j = f i := ⟨i, rfl⟩
    simp only [S, hmem, ↓reduceDIte]
    rw [f.injective (Classical.choose_spec hmem)]
  have hpre : (fun x : V → Ω ↦ x ∘ f) ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Function.comp_apply]
    refine ⟨fun hx v ↦ ?_, fun hx i ↦ by simpa [hS i] using hx (f i)⟩
    by_cases hv : ∃ i : ι, f i = v
    · obtain ⟨i, rfl⟩ := hv; rw [hS i]; exact hx i
    · simp [S, hv]
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ v : V, μ (S v)) = ∏ v ∈ Finset.univ.image f, μ (S v) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    have hnot : ¬ ∃ i : ι, f i = v := fun ⟨i, hi⟩ ↦
      hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp [S, hnot]
  rw [hprod, Finset.prod_image (fun i _ j _ hij ↦ f.injective hij)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hS i]

private theorem measurePreserving_eval_pair {V : Type*} [Fintype V] {a b : V} (hab : a ≠ b) :
    MeasurePreserving (fun x : V → Ω ↦ (x a, x b))
      (Measure.pi fun _ : V ↦ μ) (μ.prod μ) := by
  let f : Fin 2 ↪ V := ⟨![a, b], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩
  convert (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)).comp
    (measurePreserving_comp_embedding (μ := μ) f) using 1
  ext x <;> rfl

private theorem measurePreserving_eval_triple {V : Type*} [Fintype V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    MeasurePreserving (fun x : V → Ω ↦ (x a, (x b, x c)))
      (Measure.pi fun _ : V ↦ μ) (μ.prod (μ.prod μ)) := by
  let f : Fin 3 ↪ V := ⟨![a, b, c], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm]⟩
  convert ((MeasurePreserving.id μ).prod (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ))).comp
    ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0).comp
      (measurePreserving_comp_embedding (μ := μ) f)) using 1
  ext x <;> rfl

private theorem measurePreserving_eval_quad {V : Type*} [Fintype V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    MeasurePreserving (fun x : V → Ω ↦ ((x a, x b), (x c, x d)))
      (Measure.pi fun _ : V ↦ μ) ((μ.prod μ).prod (μ.prod μ)) := by
  let f : Fin 4 ↪ V := ⟨![a, b, c, d], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]⟩
  let e : (Fin 4 → Ω) ≃ᵐ (Ω × Ω) × (Ω × Ω) :=
    { toFun := fun g ↦ ((g 0, g 1), (g 2, g 3))
      invFun := fun pq ↦ ![pq.1.1, pq.1.2, pq.2.1, pq.2.2]
      left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
        ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  have he_symm : MeasurePreserving e.symm ((μ.prod μ).prod (μ.prod μ))
      (Measure.pi fun _ : Fin 4 ↦ μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
      ext ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
      refine ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2, h 3⟩, fun ⟨⟨h0, h1⟩, h2, h3⟩ i ↦ ?_⟩
      fin_cases i <;> assumption
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    ring
  convert he_symm.symm.comp (measurePreserving_comp_embedding (μ := μ) f) using 1
  ext x <;> rfl

private theorem ae_of_measurePreserving_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν₁ : Measure α} {ν₂ : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ ν₁ ν₂) {P : β → Prop} (hP : MeasurableSet {y : β | P y})
    (h : ∀ᵐ x ∂ν₁, P (φ x)) : ∀ᵐ y ∂ν₂, P y := by
  rw [ae_iff] at h ⊢
  have hset : {a : β | ¬ P a} = {y : β | P y}ᶜ := rfl
  rw [hset, ← hφ.measure_preimage hP.compl.nullMeasurableSet]
  exact h

private theorem graphon_pow_mem_Icc (W : Graphon Ω μ) (d : ℕ) (z : Ω × Ω) :
    (W z.1 z.2) ^ d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (W.nonneg z.1 z.2) d, pow_le_one₀ (W.nonneg z.1 z.2) (W.le_one z.1 z.2)⟩

private theorem integrable_graphon_rpow (W : Graphon Ω μ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : Ω × Ω ↦ (W p.1 p.2) ^ r) (μ.prod μ) :=
  Integrable.mono' (integrable_const (1 : ℝ)) (W.measurable.pow_const r).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (W.nonneg _ _) r)]
      exact Real.rpow_le_one (W.nonneg _ _) (W.le_one _ _) hr.le)

private theorem integrable_graphon_pow (W : Graphon Ω μ) (k : ℕ) :
    Integrable (fun p : Ω × Ω ↦ (W p.1 p.2) ^ k) (μ.prod μ) :=
  Integrable.mono' (integrable_const (1 : ℝ)) (W.measurable.pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (W.nonneg _ _) k)]
      exact pow_le_one₀ (W.nonneg _ _) (W.le_one _ _))

private theorem integral_edgeFactor_pow {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (W : Graphon Ω μ) {e : Sym2 V} (he : e ∈ F.edgeFinset) (k : ℕ) :
    ∫ x : V → Ω, (edgeFactor W x e) ^ k ∂(Measure.pi fun _ : V ↦ μ) =
      ∫ p : Ω × Ω, (W p.1 p.2) ^ k ∂(μ.prod μ) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hmp := measurePreserving_eval_pair (μ := μ) (F.ne_of_adj (by simpa using he))
    have h := integral_map (μ := Measure.pi fun _ : V ↦ μ) hmp.measurable.aemeasurable
      (f := fun p : Ω × Ω ↦ (W p.1 p.2) ^ k) (W.measurable.pow_const k).aestronglyMeasurable
    rw [hmp.map_eq] at h
    simpa only [edgeFactor_mk] using h.symm

private theorem integrable_edgeFactor_pow_term {V : Type*} [Fintype V] (W : Graphon Ω μ)
    (c : ℝ) (e : Sym2 V) (k : ℕ) :
    Integrable (fun x : V → Ω ↦ c * (edgeFactor W x e) ^ k) (Measure.pi fun _ : V ↦ μ) :=
  (Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_edgeFactor W e).pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (edgeFactor_nonneg W x e) k)]
      exact pow_le_one₀ (edgeFactor_nonneg W x e) (edgeFactor_le_one W x e))).const_mul c

private theorem integral_avg_edgeFactor_pow {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (W : Graphon Ω μ) (hk : 1 ≤ F.edgeFinset.card) :
    ∫ x : V → Ω, ∑ e ∈ F.edgeFinset,
        ((F.edgeFinset.card : ℝ)⁻¹ * (edgeFactor W x e) ^ F.edgeFinset.card)
        ∂(Measure.pi fun _ : V ↦ μ) =
      ∫ p : Ω × Ω, (W p.1 p.2) ^ F.edgeFinset.card ∂(μ.prod μ) := by
  set k : ℕ := F.edgeFinset.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_finsetSum F.edgeFinset fun e _ ↦ integrable_edgeFactor_pow_term W _ e k]
  have hcongr :
      (∑ e ∈ F.edgeFinset,
          ∫ x : V → Ω, (k : ℝ)⁻¹ * (edgeFactor W x e) ^ k ∂(Measure.pi fun _ : V ↦ μ)) =
        ∑ _e ∈ F.edgeFinset, (k : ℝ)⁻¹ * ∫ p : Ω × Ω, (W p.1 p.2) ^ k ∂(μ.prod μ) :=
    Finset.sum_congr rfl fun e he ↦ by
      rw [integral_const_mul, integral_edgeFactor_pow F W he k]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]

private theorem rpow_nat_inv_cancel {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hn_pos.ne', Real.rpow_one]

end Helpers

/-! ### 1. Finite-Product Hölder Inequality & Finner's Graph Homomorphism Bound -/

section Finner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Finite-product Hölder inequality** on a probability space `(Ω, μ)`:
for any finite family of measurable `ℝ≥0∞`-valued functions indexed by `s` and any exponent
`p ≥ s.card` with `0 < p`,
`∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p)`. -/
theorem lintegral_prod_le_prod_lintegral_rpow {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) {p : ℝ} (hp : 0 < p) (hcard : (s.card : ℝ) ≤ p) :
    ∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤ ∏ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
  classical
  induction s using Finset.induction_on generalizing f p with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    by_cases ht : t = ∅
    · subst ht
      simp only [Finset.prod_insert ha, Finset.prod_empty, mul_one,
        Finset.card_insert_of_notMem ha, Finset.card_empty, zero_add, Nat.cast_one] at hcard ⊢
      rcases eq_or_lt_of_le hcard with hp1 | hp1
      · rw [← hp1]; simp
      · simpa [ENNReal.one_rpow] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ
          (Real.HolderConjugate.conjExponent hp1) hfa.aemeasurable
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    · have ht_pos : (1 : ℝ) ≤ (t.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp ht)
      have hcard' : (t.card : ℝ) + 1 ≤ p := by
        simpa [Finset.card_insert_of_notMem ha] using hcard
      have hp1 : 1 < p := by linarith
      have hconj := Real.HolderConjugate.conjExponent hp1
      set q : ℝ := p.conjExponent
      have hq_pos : 0 < q := hconj.symm.pos
      have hdiv_eq : p / q = p - 1 := by
        have h1 : p⁻¹ + q⁻¹ = 1 := hconj.inv_add_inv_eq_one
        have hp0 : p ≠ 0 := hp.ne'
        have hq0 : q ≠ 0 := hq_pos.ne'
        field_simp at h1 ⊢; linarith
      have hstep1 :
          ∫⁻ x, ∏ i ∈ insert a t, f i x ∂μ ≤
            (∫⁻ x, f a x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q) := by
        have hmul : (fun x : Ω ↦ ∏ i ∈ insert a t, f i x) =
            (f a) * (fun x : Ω ↦ ∏ i ∈ t, f i x) := funext fun x ↦ Finset.prod_insert ha
        rw [hmul]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hfa.aemeasurable
          (Finset.measurable_prod t hft).aemeasurable
      have hstep2 :
          ∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ ≤
            ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / (p / q)) := by
        have hrew : (fun x : Ω ↦ (∏ i ∈ t, f i x) ^ q) = fun x : Ω ↦ ∏ i ∈ t, f i x ^ q :=
          funext fun x ↦ finset_prod_rpow_ennreal t (fun i ↦ f i x) hq_pos.le
        rw [hrew]
        refine (ih (f := fun i x ↦ f i x ^ q) (p := p / q) (fun i hi ↦ (hft i hi).pow_const q)
          (by rw [hdiv_eq]; linarith) (by rw [hdiv_eq]; linarith)).trans_eq ?_
        refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ _) <| lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne']
      have hstep3 :
          (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q) ≤
            ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
        calc (∫⁻ x, (∏ i ∈ t, f i x) ^ q ∂μ) ^ (1 / q)
            ≤ (∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / (p / q))) ^ (1 / q) :=
              ENNReal.rpow_le_rpow hstep2 (by positivity)
          _ = ∏ i ∈ t, ((∫⁻ x, f i x ^ p ∂μ) ^ (1 / (p / q))) ^ (1 / q) :=
              finset_prod_rpow_ennreal t _ (by positivity)
          _ = ∏ i ∈ t, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) :=
              Finset.prod_congr rfl fun i _ ↦ by
                rw [← ENNReal.rpow_mul]
                have hp0 : p ≠ 0 := hp.ne'
                have hq0 : q ≠ 0 := hq_pos.ne'
                congr 1; field_simp
      rw [Finset.prod_insert ha]
      exact hstep1.trans (mul_le_mul_right hstep3 _)

private def mergeAssign {V : Type*} [DecidableEq V] (S : Finset V) (x : V → Ω) (y : S → Ω) :
    V → Ω :=
  fun v ↦ if hv : v ∈ S then y ⟨v, hv⟩ else x v

private theorem measurable_mergeAssign {V : Type*} [DecidableEq V] (S : Finset V) (x : V → Ω) :
    Measurable (mergeAssign S x) :=
  measurable_pi_iff.mpr fun v ↦ by
    by_cases hv : v ∈ S
    · have h : (fun y : ↥S → Ω ↦ mergeAssign S x y v) = fun y ↦ y ⟨v, hv⟩ :=
        funext fun y ↦ by simp [mergeAssign, hv]
      rw [h]; exact measurable_pi_apply (⟨v, hv⟩ : ↥S)
    · have h : (fun y : ↥S → Ω ↦ mergeAssign S x y v) = fun _ ↦ x v :=
        funext fun y ↦ by simp [mergeAssign, hv]
      rw [h]; exact measurable_const

private theorem measurable_update_pair {V : Type*} [DecidableEq V] (v₀ : V) :
    Measurable (fun wa : (V → Ω) × Ω ↦ Function.update wa.1 v₀ wa.2) :=
  measurable_pi_iff.mpr fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; simpa [Function.update] using measurable_snd
    · have h : (fun wa : (V → Ω) × Ω ↦ Function.update wa.1 v₀ wa.2 v) =
          (fun f : V → Ω ↦ f v) ∘ Prod.fst := funext fun wa ↦ by simp [Function.update, hv]
      rw [h]; exact (measurable_pi_apply v).comp measurable_fst

private def piInsertEquiv {V : Type*} [DecidableEq V] (v₀ : V) (T : Finset V) (hv₀ : v₀ ∉ T) :
    (↥(insert v₀ T) → Ω) ≃ᵐ Ω × (↥T → Ω) where
  toFun y := (y ⟨v₀, Finset.mem_insert_self v₀ T⟩, fun u ↦ y ⟨u.val, Finset.mem_insert_of_mem
      u.property⟩)
  invFun az u :=
    if h : u.val = v₀ then az.1 else az.2 ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left h⟩
  left_inv y := by
    ext ⟨u, hu⟩; by_cases h : u = v₀
    · subst h; simp
    · simp [h]
  right_inv az := by
    ext
    · simp
    · rename_i u; simp [show u.val ≠ v₀ from fun heq ↦ hv₀ (heq ▸ u.property)]
  measurable_toFun :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun u ↦ by
    by_cases h : u.val = v₀
    · simpa [h] using measurable_fst
    · change Measurable fun az : Ω × (↥T → Ω) ↦
        if h' : u.val =
            v₀ then az.1 else az.2 ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left h'⟩
      have hfn :
          (fun az : Ω × (↥T → Ω) ↦
            if h' : u.val = v₀ then az.1
            else az.2 ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left h'⟩) =
          (fun z : ↥T → Ω ↦ z ⟨u.val,
              (Finset.mem_insert.mp u.property).resolve_left h⟩) ∘ Prod.snd :=
        funext fun az ↦ by simp [h]
      rw [hfn]; exact (measurable_pi_apply _).comp measurable_snd

private theorem measurePreserving_piInsertEquiv {V : Type*} [DecidableEq V]
    (v₀ : V) (T : Finset V) (hv₀ : v₀ ∉ T) :
    MeasurePreserving (piInsertEquiv (Ω := Ω) v₀ T hv₀)
      (Measure.pi fun _ : ↥(insert v₀ T) ↦ μ)
      (μ.prod (Measure.pi fun _ : ↥T ↦ μ)) := by
  have hsymm :
      MeasurePreserving (piInsertEquiv (Ω := Ω) v₀ T hv₀).symm
        (μ.prod (Measure.pi fun _ : ↥T ↦ μ))
        (Measure.pi fun _ : ↥(insert v₀ T) ↦ μ) := by
    refine ⟨(piInsertEquiv v₀ T hv₀).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (piInsertEquiv v₀ T hv₀).symm.measurable (MeasurableSet.univ_pi hs)]
    let sT : ↥T → Set Ω := fun u ↦ s ⟨u.val, Finset.mem_insert_of_mem u.property⟩
    have hpre : (piInsertEquiv (Ω := Ω) v₀ T hv₀).symm ⁻¹' Set.univ.pi s =
        s ⟨v₀, Finset.mem_insert_self v₀ T⟩ ×ˢ Set.univ.pi sT := by
      ext ⟨a, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
        piInsertEquiv, sT]
      refine ⟨fun h ↦ ⟨by simpa using h ⟨v₀, Finset.mem_insert_self v₀ T⟩, fun u ↦ ?_⟩, ?_⟩
      · simpa [show u.val ≠ v₀ from fun heq ↦ hv₀ (heq ▸ u.property)] using
          h ⟨u.val, Finset.mem_insert_of_mem u.property⟩
      · rintro ⟨ha, hz⟩ ⟨u, hu⟩
        by_cases h : u = v₀
        · subst h; simpa using ha
        · simp [h, hz ⟨u, (Finset.mem_insert.mp hu).resolve_left h⟩]
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    let g : V → ℝ≥0∞ := fun v ↦ if hv : v ∈ insert v₀ T then μ (s ⟨v, hv⟩) else 1
    have h1 : (∏ u : ↥(insert v₀ T), μ (s u)) = ∏ v ∈ insert v₀ T, g v := by
      rw [← Finset.prod_coe_sort (insert v₀ T) g]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      change μ (s u) = if hv : u.val ∈ insert v₀ T then μ (s ⟨u.val, hv⟩) else 1
      split_ifs with hv
      · rfl
      · exact absurd u.property hv
    have h2 : (∏ u : ↥T, μ (sT u)) = ∏ v ∈ T, g v := by
      rw [← Finset.prod_coe_sort T g]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hu : u.val ∈ insert v₀ T := Finset.mem_insert_of_mem u.property
      change μ (s ⟨u.val, hu⟩) = if hv : u.val ∈ insert v₀ T then μ (s ⟨u.val, hv⟩) else 1
      split_ifs; rfl
    rw [h1, h2, Finset.prod_insert hv₀]
    simp [g]
  exact hsymm.symm

private theorem mergeAssign_insert_eq_update {V : Type*} [DecidableEq V]
    (v₀ : V) (T : Finset V) (hv₀ : v₀ ∉ T) (x : V → Ω) (a : Ω) (z : ↥T → Ω) :
    mergeAssign (insert v₀ T) x ((piInsertEquiv v₀ T hv₀).symm (a, z)) =
      Function.update (mergeAssign T x z) v₀ a := by
  ext v
  by_cases hv : v = v₀
  · subst hv; simp [mergeAssign, piInsertEquiv]
  · by_cases hvT : v ∈ T
    · simp [mergeAssign, piInsertEquiv, hv, hvT, Finset.mem_insert_of_mem hvT]
    · simp [mergeAssign, hv, hvT]

private theorem finner_lintegral_induction {V ι : Type*} [DecidableEq V]
    (E : Finset ι) (A : ι → Finset V) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v : V, ((E.filter fun e ↦ v ∈ A e).card : ℝ) ≤ r) (S : Finset V) :
    ∀ (h : ι → (V → Ω) → ℝ≥0∞), (∀ e ∈ E, Measurable (h e)) →
      (∀ e ∈ E, ∀ x y : V → Ω, (∀ v ∈ A e, x v = y v) → h e x = h e y) →
      ∀ x : V → Ω,
        ∫⁻ y : ↥S → Ω, ∏ e ∈ E, h e (mergeAssign S x y) ∂(Measure.pi fun _ : ↥S ↦ μ) ≤
          ∏ e ∈ E, (∫⁻ y : ↥S → Ω, h e (mergeAssign S x y) ^ r
            ∂(Measure.pi fun _ : ↥S ↦ μ)) ^ (1 / r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h _ _ x
    have hmerge : ∀ y : ↥(∅ : Finset V) → Ω, mergeAssign (∅ : Finset V) x y = x :=
      fun _ ↦ funext fun v ↦ by simp [mergeAssign]
    simp only [hmerge, lintegral_const, measure_univ, mul_one]
    exact le_of_eq <| Finset.prod_congr rfl fun e _ ↦ by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  | insert v₀ T hv₀ ih =>
    intro h hmeas hdep x
    let g : ι → (V → Ω) → ℝ≥0∞ := fun e w ↦
      (∫⁻ a : Ω, h e (Function.update w v₀ a) ^ r ∂μ) ^ (1 / r)
    have hg_meas : ∀ e ∈ E, Measurable (g e) := fun e he ↦
      (Measurable.lintegral_prod_right'
        (((hmeas e he).comp (measurable_update_pair v₀)).pow_const r)).pow_const (1 / r)
    have hg_dep : ∀ e ∈ E, ∀ w₁ w₂ : V → Ω, (∀ v ∈ A e, w₁ v = w₂ v) → g e w₁ = g e w₂ :=
      fun e he w₁ w₂ hw ↦ congrArg (· ^ _) <| lintegral_congr fun a ↦ congrArg (· ^ r) <|
        hdep e he _ _ fun v hv ↦ by
          by_cases hvv₀ : v = v₀
          · subst hvv₀; simp
          · simp [hvv₀, hw v hv]
    have hinner : ∀ w : V → Ω,
        ∫⁻ a : Ω, ∏ e ∈ E, h e (Function.update w v₀ a) ∂μ ≤ ∏ e ∈ E, g e w := by
      intro w
      let E₁ := E.filter fun e ↦ v₀ ∈ A e
      let E₂ := E.filter fun e ↦ v₀ ∉ A e
      have hE₂_const : ∀ e ∈ E₂, ∀ a : Ω, h e (Function.update w v₀ a) = h e w := fun e he a ↦
        hdep e (Finset.mem_filter.mp he).1 _ _ fun v hv ↦ by
          simp [show v ≠ v₀ from fun heq ↦ (Finset.mem_filter.mp he).2 (heq ▸ hv)]
      have hE₂_eq : ∀ e ∈ E₂, h e w = g e w := fun e he ↦ by
        simp only [g, hE₂_const e he, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
          mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      have hmeas_E₁ : ∀ e ∈ E₁, Measurable fun a : Ω ↦ h e (Function.update w v₀ a) := fun e he ↦
        (hmeas e (Finset.mem_filter.mp he).1).comp
          ((measurable_update_pair v₀).comp (measurable_const.prodMk measurable_id))
      have hsplit : ∀ a : Ω, (∏ e ∈ E, h e (Function.update w v₀ a)) =
          (∏ e ∈ E₂, h e w) * (∏ e ∈ E₁, h e (Function.update w v₀ a)) := fun a ↦ by
        rw [← Finset.prod_filter_mul_prod_filter_not E (fun e ↦ v₀ ∈ A e), mul_comm]
        exact congrArg (· * _) (Finset.prod_congr rfl fun e he ↦ hE₂_const e he a)
      calc ∫⁻ a : Ω, ∏ e ∈ E, h e (Function.update w v₀ a) ∂μ
          = (∏ e ∈ E₂, h e w) * ∫⁻ a : Ω, ∏ e ∈ E₁, h e (Function.update w v₀ a) ∂μ := by
            rw [lintegral_congr hsplit,
              lintegral_const_mul _ (Finset.measurable_prod E₁ hmeas_E₁)]
        _ ≤ (∏ e ∈ E₂, h e w) * ∏ e ∈ E₁, g e w := mul_le_mul_right
            (lintegral_prod_le_prod_lintegral_rpow (μ := μ) E₁ hmeas_E₁ hr (hdeg v₀)) _
        _ = ∏ e ∈ E, g e w := by
            rw [Finset.prod_congr rfl hE₂_eq, mul_comm]
            exact Finset.prod_filter_mul_prod_filter_not E (fun e ↦ v₀ ∈ A e) _
    have hmp := measurePreserving_piInsertEquiv (μ := μ) v₀ T hv₀
    have hupd_meas : Measurable fun az : Ω × (↥T → Ω) ↦
        Function.update (mergeAssign T x az.2) v₀ az.1 :=
      (measurable_update_pair v₀).comp
        (((measurable_mergeAssign T x).comp measurable_snd).prodMk measurable_fst)
    have htonelli : ∀ (φ : (V → Ω) → ℝ≥0∞), Measurable φ →
        ∫⁻ y : ↥(insert v₀ T) → Ω, φ (mergeAssign (insert v₀ T) x y)
            ∂(Measure.pi fun _ : ↥(insert v₀ T) ↦ μ) =
          ∫⁻ z : ↥T → Ω, ∫⁻ a : Ω, φ (Function.update (mergeAssign T x z) v₀ a) ∂μ
            ∂(Measure.pi fun _ : ↥T ↦ μ) := fun φ hφ ↦ by
      rw [← hmp.symm.lintegral_comp_emb (piInsertEquiv v₀ T hv₀).symm.measurableEmbedding]
      have hrew : (fun az : Ω × (↥T → Ω) ↦
            φ (mergeAssign (insert v₀ T) x ((piInsertEquiv v₀ T hv₀).symm az))) =
          fun az : Ω × (↥T → Ω) ↦ φ (Function.update (mergeAssign T x az.2) v₀ az.1) :=
        funext fun ⟨a, z⟩ ↦ congrArg φ (mergeAssign_insert_eq_update v₀ T hv₀ x a z)
      rw [hrew]
      exact lintegral_prod_symm
        (fun az : Ω × (↥T → Ω) ↦ φ (Function.update (mergeAssign T x az.2) v₀ az.1))
        (hφ.comp hupd_meas).aemeasurable
    calc ∫⁻ y : ↥(insert v₀ T) → Ω, ∏ e ∈ E, h e (mergeAssign (insert v₀ T) x y)
            ∂(Measure.pi fun _ : ↥(insert v₀ T) ↦ μ)
        = ∫⁻ z : ↥T → Ω, ∫⁻ a : Ω, ∏ e ∈ E, h e (Function.update (mergeAssign T x z) v₀ a) ∂μ
            ∂(Measure.pi fun _ : ↥T ↦ μ) := htonelli _ (Finset.measurable_prod E hmeas)
      _ ≤ ∫⁻ z : ↥T → Ω, ∏ e ∈ E, g e (mergeAssign T x z) ∂(Measure.pi fun _ : ↥T ↦ μ) :=
          lintegral_mono fun z ↦ hinner (mergeAssign T x z)
      _ ≤ ∏ e ∈ E, (∫⁻ z : ↥T → Ω, g e (mergeAssign T x z) ^ r
            ∂(Measure.pi fun _ : ↥T ↦ μ)) ^ (1 / r) := ih g hg_meas hg_dep x
      _ = ∏ e ∈ E, (∫⁻ y : ↥(insert v₀ T) → Ω, h e (mergeAssign (insert v₀ T) x y) ^ r
            ∂(Measure.pi fun _ : ↥(insert v₀ T) ↦ μ)) ^ (1 / r) :=
          Finset.prod_congr rfl fun e he ↦ congrArg (· ^ _) <| by
            rw [htonelli _ ((hmeas e he).pow_const r)]
            exact lintegral_congr fun z ↦ by
              simp only [g, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- **Finner's generalized Hölder inequality for graphon homomorphism densities**:
if `F` is a finite simple graph with every vertex degree at most `r > 0`, then for every
graphon `W`,
`homDensity F W ≤ (∫ p, (W p.1 p.2) ^ r ∂(μ.prod μ)) ^ (F.edgeFinset.card / r)`. -/
theorem homDensity_le_integral_rpow_of_maxDegree_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v : V, (F.degree v : ℝ) ≤ r) :
    homDensity F W ≤
      (∫ p : Ω × Ω, (W p.1 p.2) ^ r ∂(μ.prod μ)) ^ ((F.edgeFinset.card : ℝ) / r) := by
  classical
  have hnonempty : Nonempty Ω := by
    by_contra hempty
    have : IsEmpty Ω := not_nonempty_iff.mp hempty
    have h0 : μ (Set.univ : Set Ω) = 0 := by simp [Set.eq_empty_of_isEmpty]
    simp at h0
  obtain ⟨ω₀⟩ := hnonempty
  let A : Sym2 V → Finset V := fun e ↦ Finset.univ.filter fun v ↦ v ∈ e
  have hdeg' : ∀ v : V, ((F.edgeFinset.filter fun e ↦ v ∈ A e).card : ℝ) ≤ r := fun v ↦ by
    have hfilt : (F.edgeFinset.filter fun e ↦ v ∈ A e) = F.incidenceFinset v := by
      ext e; simp [A, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    rw [hfilt, SimpleGraph.card_incidenceFinset_eq_degree]; exact hdeg v
  let h : Sym2 V → (V → Ω) → ℝ≥0∞ := fun e x ↦ ENNReal.ofReal (edgeFactor W x e)
  have hfinner := finner_lintegral_induction (μ := μ) F.edgeFinset A hr hdeg' Finset.univ
    h (fun e _ ↦ ENNReal.measurable_ofReal.comp (measurable_edgeFactor W e))
    (fun e _ x y hxy ↦ congrArg ENNReal.ofReal <| edgeFactor_congr W fun v hv ↦
      hxy v (by simp [A, hv])) (fun _ ↦ ω₀)
  let eUniv : (↥(Finset.univ : Finset V) → Ω) ≃ᵐ (V → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ : V ↦ Ω) (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hmp_univ := measurePreserving_piCongrLeft (fun _ : V ↦ μ)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hmerge_univ : ∀ y : ↥(Finset.univ : Finset V) → Ω,
      mergeAssign Finset.univ (fun _ ↦ ω₀) y = eUniv y := fun y ↦ funext fun v ↦ by
    simp [mergeAssign, eUniv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hfinner' :
      ∫⁻ x : V → Ω, ∏ e ∈ F.edgeFinset, h e x ∂(Measure.pi fun _ : V ↦ μ) ≤
        ∏ e ∈ F.edgeFinset, (∫⁻ x : V → Ω, h e x ^ r ∂(Measure.pi fun _ : V ↦ μ)) ^ (1 / r) := by
    have hlhs := hmp_univ.lintegral_comp_emb eUniv.measurableEmbedding
      (fun x : V → Ω ↦ ∏ e ∈ F.edgeFinset, h e x)
    have hfinner_e :
        ∫⁻ y : ↥(Finset.univ : Finset V) → Ω, ∏ e ∈ F.edgeFinset, h e (eUniv y)
            ∂(Measure.pi fun _ : ↥(Finset.univ : Finset V) ↦ μ) ≤
          ∏ e ∈ F.edgeFinset, (∫⁻ y : ↥(Finset.univ : Finset V) → Ω, h e (eUniv y) ^ r
            ∂(Measure.pi fun _ : ↥(Finset.univ : Finset V) ↦ μ)) ^ (1 / r) := by
      simpa only [hmerge_univ] using hfinner
    rw [← hlhs]
    refine hfinner_e.trans_eq (Finset.prod_congr rfl fun e _ ↦ congrArg (· ^ _) ?_)
    exact hmp_univ.lintegral_comp_emb eUniv.measurableEmbedding (fun x : V → Ω ↦ h e x ^ r)
  have hI_nonneg : 0 ≤ ∫ p : Ω × Ω, (W p.1 p.2) ^ r ∂(μ.prod μ) :=
    integral_nonneg fun p ↦ Real.rpow_nonneg (W.nonneg _ _) r
  have h_edge_int : ∀ e ∈ F.edgeFinset,
      ∫⁻ x : V → Ω, h e x ^ r ∂(Measure.pi fun _ : V ↦ μ) =
        ENNReal.ofReal (∫ p : Ω × Ω, (W p.1 p.2) ^ r ∂(μ.prod μ)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hmp := measurePreserving_eval_pair (μ := μ) (F.ne_of_adj (by simpa using he))
      have hmap := lintegral_map (μ := Measure.pi fun _ : V ↦ μ)
        (f := fun p : Ω × Ω ↦ ENNReal.ofReal ((W p.1 p.2) ^ r))
        (ENNReal.measurable_ofReal.comp (W.measurable.pow_const r)) hmp.measurable
      rw [hmp.map_eq] at hmap
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_graphon_rpow W hr)
        (Eventually.of_forall fun p ↦ Real.rpow_nonneg (W.nonneg _ _) r), hmap]
      exact lintegral_congr fun x ↦ by
        simp only [h, edgeFactor_mk, ENNReal.ofReal_rpow_of_nonneg (W.nonneg _ _) hr.le]
  have hlhs_lint : ENNReal.ofReal (homDensity F W) =
      ∫⁻ x : V → Ω, ∏ e ∈ F.edgeFinset, h e x ∂(Measure.pi fun _ : V ↦ μ) := by
    rw [homDensity_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_prod_edgeFactor F.edgeFinset fun _ ↦ W)
      (Eventually.of_forall fun x ↦ prod_edgeFactor_nonneg F.edgeFinset (fun _ ↦ W) x)]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_prod_of_nonneg fun e _ ↦ edgeFactor_nonneg W x e
  have hrhs_eq :
      (∏ e ∈ F.edgeFinset, (∫⁻ x : V → Ω, h e x ^ r ∂(Measure.pi fun _ : V ↦ μ)) ^ (1 / r)) =
        ENNReal.ofReal
          ((∫ p : Ω × Ω, (W p.1 p.2) ^ r ∂(μ.prod μ)) ^ ((F.edgeFinset.card : ℝ) / r)) := by
    have hprod : (∏ e ∈ F.edgeFinset,
          (∫⁻ x : V → Ω, h e x ^ r ∂(Measure.pi fun _ : V ↦ μ)) ^ (1 / r)) =
        (ENNReal.ofReal (∫ p : Ω × Ω, (W p.1 p.2) ^ r ∂(μ.prod μ)) ^ (1 / r)) ^
          F.edgeFinset.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he ↦ by rw [h_edge_int e he]
    rw [hprod, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_eq_div,
      ENNReal.ofReal_rpow_of_nonneg hI_nonneg (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI_nonneg _)).mp
    (by rw [hlhs_lint, ← hrhs_eq]; exact hfinner')

/-- **Finner's maximum-degree bound for graphon homomorphism densities**:
if `F` has positive maximum degree `Δ = F.maxDegree > 0`, then for every graphon `W`,
`homDensity F W ≤ (∫ p, (W p.1 p.2) ^ Δ ∂(μ.prod μ)) ^ (F.edgeFinset.card / Δ)`. -/
theorem homDensity_le_integral_pow_maxDegree {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) (hd : 0 < F.maxDegree) :
    homDensity F W ≤
      (∫ p : Ω × Ω, (W p.1 p.2) ^ F.maxDegree ∂(μ.prod μ)) ^
        ((F.edgeFinset.card : ℝ) / (F.maxDegree : ℝ)) := by
  simpa only [Real.rpow_natCast] using
    homDensity_le_integral_rpow_of_maxDegree_le F W (r := (F.maxDegree : ℝ))
      (Nat.cast_pos.mpr hd) (fun v ↦ Nat.cast_le.mpr (F.degree_le_maxDegree v))

end Finner

/-! ### 2. AM–GM Edge-Power Bound & Chatterjee–Diaconis Replica Symmetry -/

section ChatterjeeDiaconis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem edgeFactor_prod_le_avg_pow {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (W : Graphon Ω μ) (hk : 1 ≤ F.edgeFinset.card) (x : V → Ω) :
    ∏ e ∈ F.edgeFinset, edgeFactor W x e ≤
      ∑ e ∈ F.edgeFinset,
        ((F.edgeFinset.card : ℝ)⁻¹ * (edgeFactor W x e) ^ F.edgeFinset.card) := by
  set k : ℕ := F.edgeFinset.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_sum : ∑ _e ∈ F.edgeFinset, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted F.edgeFinset
    (fun _ ↦ (k : ℝ)⁻¹) (fun e ↦ (edgeFactor W x e) ^ k)
    (fun _ _ ↦ by positivity) hw_sum (fun e _ ↦ pow_nonneg (edgeFactor_nonneg W x e) k)
  refine le_trans (le_of_eq <| Finset.prod_congr rfl fun e _ ↦ ?_) hamgm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (edgeFactor_nonneg W x e),
    mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]

/-- **AM–GM edge-power bound** (`[CD13, Thm 4.1]`):
for any finite simple graph `F` with at least one edge and any graphon `W`,
`homDensity F W ≤ ∫ p, (W p.1 p.2) ^ F.edgeFinset.card ∂(μ.prod μ)`. -/
theorem homDensity_le_integral_pow_edges {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (W : Graphon Ω μ) (hk : 1 ≤ F.edgeFinset.card) :
    homDensity F W ≤ ∫ p : Ω × Ω, (W p.1 p.2) ^ F.edgeFinset.card ∂(μ.prod μ) := by
  rw [homDensity_def, ← integral_avg_edgeFactor_pow F W hk]
  exact integral_mono (integrable_prod_edgeFactor F.edgeFinset fun _ ↦ W)
    (integrable_finsetSum F.edgeFinset fun e _ ↦ integrable_edgeFactor_pow_term W _ e _)
    (edgeFactor_prod_le_avg_pow F W hk)

/-- **Equality rigidity for the AM–GM edge-power bound**:
if `F` has at least two edges and `homDensity F W = ∫ p, (W p.1 p.2) ^ F.edgeFinset.card`,
then `W` is almost everywhere equal to a constant graphon. -/
theorem ae_eq_const_of_homDensity_eq_integral_pow_edges {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) (hk : 2 ≤ F.edgeFinset.card)
    (heq : homDensity F W = ∫ p : Ω × Ω, (W p.1 p.2) ^ F.edgeFinset.card ∂(μ.prod μ)) :
    ∃ c : I, (fun p : Ω × Ω ↦ W p.1 p.2) =ᵐ[μ.prod μ] fun _ ↦ (c : ℝ) := by
  classical
  set k : ℕ := F.edgeFinset.card
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_sum := integrable_finsetSum F.edgeFinset
    fun e _ ↦ integrable_edgeFactor_pow_term W (k : ℝ)⁻¹ e k
  let diff : (V → Ω) → ℝ := fun x ↦
    (∑ e ∈ F.edgeFinset, (k : ℝ)⁻¹ * (edgeFactor W x e) ^ k) -
      ∏ e ∈ F.edgeFinset, edgeFactor W x e
  have hdiff_zero : ∫ x : V → Ω, diff x ∂(Measure.pi fun _ : V ↦ μ) = 0 := by
    rw [integral_sub hint_sum (integrable_prod_edgeFactor F.edgeFinset fun _ ↦ W),
      integral_avg_edgeFactor_pow F W hk1, ← homDensity_def, heq, sub_self]
  have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ sub_nonneg.mpr (edgeFactor_prod_le_avg_pow F W hk1 x))
    (hint_sum.sub (integrable_prod_edgeFactor F.edgeFinset fun _ ↦ W))).mp hdiff_zero
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.edgeFinset.card)
  have hae_eq : ∀ᵐ x : V → Ω ∂(Measure.pi fun _ : V ↦ μ),
      edgeFactor W x e₁ = edgeFactor W x e₂ := by
    filter_upwards [hdiff_ae] with x hx
    have hxeq : ∏ e ∈ F.edgeFinset, ((edgeFactor W x e) ^ k) ^ (k : ℝ)⁻¹ =
        ∑ e ∈ F.edgeFinset, (k : ℝ)⁻¹ * (edgeFactor W x e) ^ k := by
      have hprod : (∏ e ∈ F.edgeFinset, ((edgeFactor W x e) ^ k) ^ (k : ℝ)⁻¹) =
          ∏ e ∈ F.edgeFinset, edgeFactor W x e :=
        Finset.prod_congr rfl fun e _ ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (edgeFactor_nonneg W x e),
            mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
      rw [hprod]; exact (sub_eq_zero.mp hx).symm
    have hw_sum : ∑ _e ∈ F.edgeFinset, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' F.edgeFinset
      (fun _ ↦ (k : ℝ)⁻¹) (fun e ↦ (edgeFactor W x e) ^ k)
      (fun _ _ ↦ by positivity) hw_sum
      (fun e _ ↦ pow_nonneg (edgeFactor_nonneg W x e) k)).mp hxeq
    have hpow_eq := (hall e₁ he₁ (inv_ne_zero hk_pos.ne')).trans
      (hall e₂ he₂ (inv_ne_zero hk_pos.ne')).symm
    exact (pow_left_inj₀ (edgeFactor_nonneg W x e₁) (edgeFactor_nonneg W x e₂)
      (by omega : k ≠ 0)).mp hpow_eq
  revert hae_eq hne he₁ he₂
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      intro he₁ he₂ hne hae_eq
      have hab : a ≠ b := F.ne_of_adj (by simpa using he₁)
      have hcd : c ≠ d := F.ne_of_adj (by simpa using he₂)
      have hae_W : ∀ᵐ x : V → Ω ∂(Measure.pi fun _ : V ↦ μ), W (x a) (x b) = W (x c) (x d) := by
        simpa only [edgeFactor_mk] using hae_eq
      have hconst_of_triple : ∀ {u v w : V}, u ≠ v → u ≠ w → v ≠ w →
          (∀ᵐ x : V → Ω ∂(Measure.pi fun _ : V ↦ μ), W (x u) (x v) = W (x u) (x w)) →
          ∃ c : I, (fun p : Ω × Ω ↦ W p.1 p.2) =ᵐ[μ.prod μ] fun _ ↦ (c : ℝ) := by
        intro u v w huv huw hvw htr
        have hmp := measurePreserving_eval_triple (μ := μ) huw.symm hvw.symm huv
        have hmeas_set : MeasurableSet {t : Ω × (Ω × Ω) | W t.2.1 t.2.2 = W t.2.1 t.1} :=
          measurableSet_eq_fun (W.measurable.comp measurable_snd)
            (W.measurable.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
        obtain ⟨z₀, hz₀⟩ := (Measure.ae_ae_of_ae_prod
          (ae_of_measurePreserving_measurable hmp hmeas_set htr)).exists
        have hswap : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), W p.1 p.2 = W p.2 z₀ := by
          have h1 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
            hz₀
          filter_upwards [h1] with p hp; simpa [Prod.swap, W.symm] using hp
        have hsame : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), W p.1 z₀ = W p.2 z₀ := by
          filter_upwards [hz₀, hswap] with p hp1 hp2; exact hp1.symm.trans hp2
        obtain ⟨a₀, ha₀⟩ := (Measure.ae_ae_of_ae_prod hsame).exists
        have hfst : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), W p.1 z₀ = W a₀ z₀ :=
          ((measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae ha₀).mono
            fun _ hp ↦ hp.symm
        refine ⟨⟨W a₀ z₀, W.mem_Icc a₀ z₀⟩, ?_⟩
        filter_upwards [hz₀, hfst] with p hp1 hp2; exact hp1.trans hp2
      by_cases hac : a = c
      · subst hac; exact hconst_of_triple hab hcd (fun hbd ↦ hne (by rw [hbd])) hae_W
      · by_cases had : a = d
        · subst had
          exact hconst_of_triple hab hcd.symm (fun hbc ↦ hne (by rw [hbc, Sym2.eq_swap]))
            (hae_W.mono fun x hx ↦ hx.trans (W.symm _ _))
        · by_cases hbc : b = c
          · subst hbc
            exact hconst_of_triple hab.symm hcd had
              (hae_W.mono fun x hx ↦ (W.symm _ _).trans hx)
          · by_cases hbd : b = d
            · subst hbd
              exact hconst_of_triple hab.symm hcd.symm hac
                (hae_W.mono fun x hx ↦ (W.symm _ _).trans (hx.trans (W.symm _ _)))
            · have hmp := measurePreserving_eval_quad (μ := μ) hab hac had hbc hbd hcd
              have hmeas_set :
                  MeasurableSet {pq : (Ω × Ω) × (Ω × Ω) | W pq.1.1 pq.1.2 = W pq.2.1 pq.2.2} :=
                measurableSet_eq_fun (W.measurable.comp measurable_fst)
                  (W.measurable.comp measurable_snd)
              obtain ⟨p₀, hp₀⟩ := (Measure.ae_ae_of_ae_prod
                (ae_of_measurePreserving_measurable hmp hmeas_set hae_W)).exists
              exact ⟨⟨W p₀.1 p₀.2, W.mem_Icc p₀.1 p₀.2⟩, hp₀.mono fun _ hq ↦ hq.symm⟩

private theorem bddAbove_chatterjeeDiaconis_scalar {θ p : ℝ} (hθ : 0 ≤ θ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    BddAbove (Set.range fun u : I ↦ θ * (u : ℝ) ^ k - bernoulliRate p (u : ℝ)) :=
  ⟨θ, by
    rintro _ ⟨u, rfl⟩
    have h1 : (u : ℝ) ^ k ≤ 1 := pow_le_one₀ u.property.1 u.property.2
    have h2 : 0 ≤ bernoulliRate p (u : ℝ) := bernoulliRate_nonneg hp u.property
    nlinarith⟩

private theorem chatterjeeDiaconis_integral_le_sSup {θ p : ℝ} (hθ : 0 ≤ θ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (W : Graphon Ω μ) :
    θ * (∫ z : Ω × Ω, (W z.1 z.2) ^ k ∂(μ.prod μ)) - graphonRate p W ≤
      ⨆ u : I, (θ * (u : ℝ) ^ k - bernoulliRate p (u : ℝ)) := by
  set M : ℝ := ⨆ u : I, (θ * (u : ℝ) ^ k - bernoulliRate p (u : ℝ))
  have hbdd := bddAbove_chatterjeeDiaconis_scalar hθ hp k
  rw [graphonRate_def, ← integral_const_mul,
    ← integral_sub ((integrable_graphon_pow W k).const_mul θ)
      (integrable_bernoulliRate_graphon p W)]
  calc ∫ z : Ω × Ω, (θ * (W z.1 z.2) ^ k - bernoulliRate p (W z.1 z.2)) ∂(μ.prod μ)
      ≤ ∫ _z : Ω × Ω, M ∂(μ.prod μ) :=
        integral_mono (((integrable_graphon_pow W k).const_mul θ).sub
          (integrable_bernoulliRate_graphon p W)) (integrable_const M) fun z ↦
          le_ciSup hbdd ⟨W z.1 z.2, W.mem_Icc z.1 z.2⟩
    _ = M := by simp

/-- **Chatterjee–Diaconis variational upper bound** (`[CD13, Thm 4.1]`):
for `θ ≥ 0`, `p ∈ (0, 1)`, and any finite simple graph `F` with at least one edge,
`θ * homDensityOnSpace F x - graphonRateOnSpace p x` is bounded above by the scalar
supremum over constant graphons `u ∈ [0, 1]`. -/
theorem chatterjeeDiaconis_le_sSup {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {θ p : ℝ} (hθ : 0 ≤ θ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) (x : GraphonSpace Ω μ) :
    θ * homDensityOnSpace F x - graphonRateOnSpace p x ≤
      ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate p (u : ℝ)) := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [homDensityOnSpace_mk, graphonRateOnSpace_mk]
  exact (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (homDensity_le_integral_pow_edges F W hk) hθ) _).trans
    (chatterjeeDiaconis_integral_le_sSup hθ hp F.edgeFinset.card W)

/-- **Chatterjee–Diaconis variational identity** (`[CD13, Thm 4.1]`):
for `θ ≥ 0`, `p ∈ (0, 1)`, and any finite simple graph `F` with at least one edge, the
supremum of `θ * homDensityOnSpace F x - graphonRateOnSpace p x` over `GraphonSpace Ω μ`
equals the scalar supremum over constant graphons `u ∈ [0, 1]`. -/
theorem chatterjeeDiaconis_sup_eq {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {θ p : ℝ} (hθ : 0 ≤ θ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) :
    (⨆ x : GraphonSpace Ω μ, (θ * homDensityOnSpace F x - graphonRateOnSpace p x)) =
      ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate p (u : ℝ)) := by
  have : Nonempty (GraphonSpace Ω μ) := ⟨SeparationQuotient.mk (Graphon.const μ 0)⟩
  have hbdd : BddAbove (Set.range fun x : GraphonSpace Ω μ ↦
      θ * homDensityOnSpace F x - graphonRateOnSpace p x) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact chatterjeeDiaconis_le_sSup F hθ hp hk x⟩
  refine le_antisymm (ciSup_le fun x ↦ chatterjeeDiaconis_le_sSup F hθ hp hk x)
    (ciSup_le fun u ↦ ?_)
  have hval : θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate p (u : ℝ) =
      θ * homDensityOnSpace F (SeparationQuotient.mk (Graphon.const μ u)) -
        graphonRateOnSpace p (SeparationQuotient.mk (Graphon.const μ u)) := by
    rw [homDensityOnSpace_mk, graphonRateOnSpace_mk, homDensity_const, graphonRate_const]
  rw [hval]
  exact le_ciSup hbdd (SeparationQuotient.mk (Graphon.const μ u))

/-- **Chatterjee–Diaconis maximizer rigidity** (`[CD13, Thm 4.1]`):
for `θ ≥ 0`, `p ∈ (0, 1)`, and any finite simple graph `F` with at least one edge, every
graphon class `x : GraphonSpace Ω μ` achieving the variational supremum equals the class
of a constant graphon `Graphon.const μ u` maximizing the scalar problem. -/
theorem chatterjeeDiaconis_eq_const_of_isMax {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {θ p : ℝ} (hθ : 0 ≤ θ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) {x : GraphonSpace Ω μ}
    (hx : θ * homDensityOnSpace F x - graphonRateOnSpace p x =
      ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate p (u : ℝ))) :
    ∃ u : I, x = SeparationQuotient.mk (Graphon.const μ u) ∧
      θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate p (u : ℝ) =
        ⨆ v : I, (θ * (v : ℝ) ^ F.edgeFinset.card - bernoulliRate p (v : ℝ)) := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  set k : ℕ := F.edgeFinset.card
  set M : ℝ := ⨆ u : I, (θ * (u : ℝ) ^ k - bernoulliRate p (u : ℝ))
  have hae_const : ∃ u : I, (fun z : Ω × Ω ↦ W z.1 z.2) =ᵐ[μ.prod μ] fun _ ↦ (u : ℝ) := by
    by_cases hθ0 : θ = 0
    · subst hθ0
      have hM0 : M = 0 := le_antisymm
        (ciSup_le fun u ↦ by simpa using bernoulliRate_nonneg hp u.property)
        (by
          have hle : (0 : ℝ) * p ^ k - bernoulliRate p p ≤ M :=
            le_ciSup (bddAbove_chatterjeeDiaconis_scalar le_rfl hp k) ⟨p, hp.1.le, hp.2.le⟩
          simpa [bernoulliRate_self hp] using hle)
      have hrate0 : graphonRate p W = 0 := by
        rw [homDensityOnSpace_mk, graphonRateOnSpace_mk] at hx; linarith
      exact ⟨⟨p, hp.1.le, hp.2.le⟩, (graphonRate_eq_zero_iff hp W).mp hrate0⟩
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ0)
      by_cases hk2 : 2 ≤ k
      · have hint_le := chatterjeeDiaconis_integral_le_sSup hθ hp k W
        have hhom_le := homDensity_le_integral_pow_edges F W hk
        have hhom_eq : homDensity F W = ∫ z : Ω × Ω, (W z.1 z.2) ^ k ∂(μ.prod μ) := by
          rw [homDensityOnSpace_mk, graphonRateOnSpace_mk] at hx; nlinarith
        exact ae_eq_const_of_homDensity_eq_integral_pow_edges F W hk2 hhom_eq
      · have hk1 : k = 1 := by omega
        let ψ : ℝ → ℝ := fun u ↦ θ * u - bernoulliRate p u
        have hψ_cont : Continuous fun u : I ↦ ψ (u : ℝ) :=
          (continuous_const.mul continuous_subtypeVal).sub
            ((continuous_bernoulliRate p).comp continuous_subtypeVal)
        obtain ⟨u₀, -, hu₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          hψ_cont.continuousOn
        have hM_eq : M = ψ (u₀ : ℝ) := le_antisymm
          (ciSup_le fun u ↦ by
            have h1 : ψ (u : ℝ) ≤ ψ (u₀ : ℝ) := hu₀_max (Set.mem_univ u)
            simpa [ψ, hk1] using h1)
          (by
            have h1 : θ * (u₀ : ℝ) ^ k - bernoulliRate p (u₀ : ℝ) ≤ M :=
              le_ciSup (bddAbove_chatterjeeDiaconis_scalar hθ hp k) u₀
            simpa [ψ, hk1] using h1)
        have hψ_uniq : ∀ v : I, ψ (v : ℝ) = M → (v : ℝ) = (u₀ : ℝ) := fun v hv ↦ by
          by_contra hne
          have hmid_mem : (1 / 2 : ℝ) * (v : ℝ) + (1 / 2 : ℝ) * (u₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [v.property.1, u₀.property.1], by linarith [v.property.2, u₀.property.2]⟩
          have hsc := (strictConvexOn_bernoulliRate p).2 v.property u₀.property hne
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          simp only [smul_eq_mul] at hsc
          have hmid_le : ψ ((1 / 2 : ℝ) * (v : ℝ) + (1 / 2 : ℝ) * (u₀ : ℝ)) ≤ M := by
            rw [hM_eq]; exact hu₀_max (Set.mem_univ ⟨_, hmid_mem⟩)
          simp only [ψ] at hv hM_eq hmid_le; linarith
        have hhom_one : homDensity F W = ∫ z : Ω × Ω, W z.1 z.2 ∂(μ.prod μ) := by
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp hk1
          rw [homDensity_def, he]
          simp only [Finset.prod_singleton]
          simpa using integral_edgeFactor_pow F W (by simp [he]) 1
        have hW_int : Integrable (fun z : Ω × Ω ↦ θ * W z.1 z.2) (μ.prod μ) :=
          ((integrable_graphon_pow W 1).congr (Eventually.of_forall fun _ ↦ by simp)).const_mul θ
        have hψ_int : Integrable (fun z : Ω × Ω ↦ ψ (W z.1 z.2)) (μ.prod μ) :=
          hW_int.sub (integrable_bernoulliRate_graphon p W)
        have hdiff_zero : ∫ z : Ω × Ω, (M - ψ (W z.1 z.2)) ∂(μ.prod μ) = 0 := by
          rw [integral_sub (integrable_const M) hψ_int, integral_const]
          have hψ_val : ∫ z : Ω × Ω, ψ (W z.1 z.2) ∂(μ.prod μ) =
              θ * homDensity F W - graphonRate p W := by
            simp only [ψ]
            rw [integral_sub hW_int (integrable_bernoulliRate_graphon p W), integral_const_mul,
              ← hhom_one, ← graphonRate_def]
          rw [homDensityOnSpace_mk, graphonRateOnSpace_mk] at hx
          rw [hψ_val, hx]; simp
        have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun z ↦ sub_nonneg.mpr <| by
            rw [hM_eq]; exact hu₀_max (Set.mem_univ ⟨W z.1 z.2, W.mem_Icc z.1 z.2⟩))
          ((integrable_const M).sub hψ_int)).mp hdiff_zero
        exact ⟨u₀, hdiff_ae.mono fun z hz ↦
          hψ_uniq ⟨W z.1 z.2, W.mem_Icc z.1 z.2⟩ (sub_eq_zero.mp hz).symm⟩
  obtain ⟨u, hu⟩ := hae_const
  have hmk : SeparationQuotient.mk W = SeparationQuotient.mk (Graphon.const μ u) :=
    (graphonSpace_mk_eq_mk_iff W (Graphon.const μ u)).2
      (cutDist_eq_zero_of_aeEq (hu.mono fun _ hz ↦ by simpa using hz))
  refine ⟨u, hmk, ?_⟩
  rw [hmk, homDensityOnSpace_mk, graphonRateOnSpace_mk, homDensity_const, graphonRate_const] at hx
  exact hx

end ChatterjeeDiaconis

/-! ### 3. Lubetzky–Zhao Replica-Symmetry Theorem -/

section LubetzkyZhao

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Any convex function on `[a, b]` whose value at `c ∈ [a, b]` is a minimum on `[c, b]`
is automatically monotone nondecreasing on `[c, b]`. -/
theorem monotoneOn_Icc_of_convexOn_of_le {a b c : ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc a b) g) (hc : c ∈ Set.Icc a b)
    (hmin : ∀ x ∈ Set.Icc c b, g c ≤ g x) :
    MonotoneOn g (Set.Icc c b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · exact hmin y hy
    · set t : ℝ := (x - c) / (y - c)
      have hden : 0 < y - c := by linarith
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hcomb : (1 - t) • c + t • y = x := by
        simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
      have hconv := hg.2 hc ⟨hc.1.trans hy.1, hy.2⟩ (sub_nonneg.mpr ht1)
        (by positivity : 0 ≤ t) (sub_add_cancel 1 t)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
      have hcy : g c ≤ g y := hmin y hy
      nlinarith

/-- Any nonnegative convex function on `[a, b]` vanishing at `c ∈ [a, b]` is automatically
monotone nondecreasing on `[c, b]`. -/
theorem monotoneOn_Icc_of_convexOn_zero_nonneg {a b c : ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc a b) g) (hc : c ∈ Set.Icc a b)
    (hzero : g c = 0) (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x) :
    MonotoneOn g (Set.Icc c b) :=
  monotoneOn_Icc_of_convexOn_of_le hg hc fun x hx ↦
    hzero.le.trans (hnonneg x ⟨hc.1.trans hx.1, hx.2⟩)

private theorem integrable_comp_continuousOn_Icc {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (W : Graphon Ω μ) (d : ℕ) :
    Integrable (fun z : Ω × Ω ↦ g ((W z.1 z.2) ^ d)) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hφ : Measurable (fun z : Ω × Ω ↦
      (⟨(W z.1 z.2) ^ d, graphon_pow_mem_Icc W d z⟩ : Set.Icc (0 : ℝ) 1)) :=
    (W.measurable.pow_const d).subtype_mk
  exact Integrable.mono' (integrable_const C)
    ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp hφ).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ hC _ (graphon_pow_mem_Icc W d z))

private theorem rpow_div_le_integral_pow_maxDegree {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (W : Graphon Ω μ) {T : ℝ} (hT : 0 ≤ T) (hk : 1 ≤ F.edgeFinset.card)
    (hd : 1 ≤ F.maxDegree) (hW : T ≤ homDensity F W) :
    T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ)) ≤
      ∫ z : Ω × Ω, (W z.1 z.2) ^ F.maxDegree ∂(μ.prod μ) := by
  have hk_pos : (0 : ℝ) < (F.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (F.maxDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_nonneg : 0 ≤ ∫ z : Ω × Ω, (W z.1 z.2) ^ F.maxDegree ∂(μ.prod μ) :=
    integral_nonneg fun z ↦ pow_nonneg (W.nonneg _ _) _
  have hr := Real.rpow_le_rpow hT (hW.trans (homDensity_le_integral_pow_maxDegree F W (by omega)))
    (by positivity : (0 : ℝ) ≤ (F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))
  rwa [← Real.rpow_mul hm_nonneg, div_mul_div_cancel₀ hd_pos.ne',
    div_self hk_pos.ne', Real.rpow_one] at hr

/-- **Lubetzky–Zhao replica-symmetry lower bound on graphons** (`[LZ15, Lemma 3.3 / Thm 1.1]`):
for `p ∈ (0, 1)`, a finite simple graph `F` with `k = e(F) ≥ 1` and `d = Δ(F) ≥ 1`, and
`T ∈ [p^k, 1]`, if `g` is a continuous convex minorant on `[0, 1]` of
`x ↦ bernoulliRate p (x ^ (1 / d))` agreeing with `bernoulliRate p (T ^ (1 / k))` at
`T ^ (d / k)`, then every graphon `W` with `T ≤ homDensity F W` satisfies
`bernoulliRate p (T ^ (1 / k)) ≤ graphonRate p W`. -/
theorem lubetzkyZhao_graphonRate_ge {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {p T : ℝ} {g : ℝ → ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) (hd : 1 ≤ F.maxDegree)
    (hT : T ∈ Set.Icc (p ^ F.edgeFinset.card) 1)
    (hg : Convex.IsConvexMinorantOn (Set.Icc (0 : ℝ) 1)
      (fun x ↦ bernoulliRate p (x ^ (1 / (F.maxDegree : ℝ)))) g)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmatch : g (T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) =
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))))
    (W : Graphon Ω μ) (hW : T ≤ homDensity F W) :
    bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) ≤ graphonRate p W := by
  set k : ℕ := F.edgeFinset.card
  set d : ℕ := F.maxDegree
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hT.1 with hTeq | hT_gt
  · rw [← hTeq, rpow_nat_inv_cancel hp.1.le (by omega), bernoulliRate_self hp]
    exact graphonRate_nonneg hp W
  · have hT_pos : 0 < T := lt_of_le_of_lt (pow_nonneg hp.1.le k) hT_gt
    set x₀ : ℝ := T ^ ((d : ℝ) / (k : ℝ))
    set x₁ : ℝ := ∫ z : Ω × Ω, (W z.1 z.2) ^ d ∂(μ.prod μ)
    have hpd_mem : p ^ d ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hp.1.le d, pow_le_one₀ hp.1.le hp.2.le⟩
    have hpd_lt_x₀ : p ^ d < x₀ := by
      have h1 : (p ^ k) ^ ((d : ℝ) / (k : ℝ)) = p ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.1.le, mul_div_cancel₀ _ hk_pos.ne',
          Real.rpow_natCast]
      rw [← h1]
      exact Real.rpow_lt_rpow (pow_nonneg hp.1.le k) hT_gt (by positivity)
    have hx₁_mem : x₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨integral_nonneg fun z ↦ pow_nonneg (W.nonneg _ _) d,
      by calc x₁ ≤ ∫ _z : Ω × Ω, (1 : ℝ) ∂(μ.prod μ) :=
                integral_mono (integrable_graphon_pow W d) (integrable_const 1) fun z ↦
                  (graphon_pow_mem_Icc W d z).2
            _ = 1 := by simp⟩
    have hx₀_le_x₁ : x₀ ≤ x₁ := rpow_div_le_integral_pow_maxDegree F W hT_pos.le hk hd hW
    have hgx₀_nonneg : 0 ≤ g x₀ := by
      rw [hmatch]
      exact bernoulliRate_nonneg hp
        ⟨Real.rpow_nonneg hT_pos.le _, Real.rpow_le_one hT_pos.le hT.2 (by positivity)⟩
    have hgx₀_le_gx₁ : g x₀ ≤ g x₁ := by
      rcases eq_or_lt_of_le hx₀_le_x₁ with heq | hlt
      · rw [heq]
      · set t : ℝ := (x₀ - p ^ d) / (x₁ - p ^ d)
        have hden : 0 < x₁ - p ^ d := by linarith
        have ht_pos : 0 < t := div_pos (by linarith) hden
        have ht_le : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hcomb : (1 - t) • (p ^ d) + t • x₁ = x₀ := by
          simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
        have hconv := hg.convexOn.2 hpd_mem hx₁_mem (sub_nonneg.mpr ht_le) ht_pos.le
          (sub_add_cancel 1 t)
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
        have hgpd : g (p ^ d) ≤ 0 := by
          have h1 := hg.le_of_mem hpd_mem
          rwa [rpow_nat_inv_cancel hp.1.le (by omega), bernoulliRate_self hp] at h1
        have hgx₁_nonneg : 0 ≤ g x₁ := by nlinarith
        nlinarith
    have hjensen : g x₁ ≤ ∫ z : Ω × Ω, g ((W z.1 z.2) ^ d) ∂(μ.prod μ) :=
      hg.convexOn.map_integral_le hcont isClosed_Icc
        (Eventually.of_forall (graphon_pow_mem_Icc W d))
        (integrable_graphon_pow W d) (integrable_comp_continuousOn_Icc hcont W d)
    have hmin_int : ∫ z : Ω × Ω, g ((W z.1 z.2) ^ d) ∂(μ.prod μ) ≤ graphonRate p W := by
      rw [graphonRate_def]
      refine integral_mono (integrable_comp_continuousOn_Icc hcont W d)
        (integrable_bernoulliRate_graphon p W) fun z ↦ ?_
      have h1 := hg.le_of_mem (graphon_pow_mem_Icc W d z)
      rwa [rpow_nat_inv_cancel (W.nonneg z.1 z.2) (by omega)] at h1
    rw [← hmatch]
    exact hgx₀_le_gx₁.trans (hjensen.trans hmin_int)

/-- **Lubetzky–Zhao replica-symmetry lower bound on `GraphonSpace Ω μ`**:
quotient-space version of `DenseGraphLimits.lubetzkyZhao_graphonRate_ge`. -/
theorem lubetzkyZhao_graphonRateOnSpace_ge {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {p T : ℝ} {g : ℝ → ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) (hd : 1 ≤ F.maxDegree)
    (hT : T ∈ Set.Icc (p ^ F.edgeFinset.card) 1)
    (hg : Convex.IsConvexMinorantOn (Set.Icc (0 : ℝ) 1)
      (fun x ↦ bernoulliRate p (x ^ (1 / (F.maxDegree : ℝ)))) g)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmatch : g (T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) =
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))))
    (x : GraphonSpace Ω μ) (hx : T ≤ homDensityOnSpace F x) :
    bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) ≤ graphonRateOnSpace p x := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [homDensityOnSpace_mk] at hx; rw [graphonRateOnSpace_mk]
  exact lubetzkyZhao_graphonRate_ge F hp hk hd hT hg hcont hmatch W hx

private theorem ae_eq_const_of_ae_mem_pair_of_integral_eq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν) {x₀ x₁ : ℝ}
    (hpair : ∀ᵐ z ∂ν, f z = x₀ ∨ f z = x₁) (hint : ∫ z, f z ∂ν = x₀) :
    ∀ᵐ z ∂ν, f z = x₀ := by
  rcases le_total x₀ x₁ with hle | hle
  · have hnonneg : 0 ≤ᵐ[ν] fun z ↦ f z - x₀ := hpair.mono fun _ hz ↦ by
      change 0 ≤ _ - _; rcases hz with h0 | h1 <;> linarith
    have hint0 : ∫ z, (f z - x₀) ∂ν = 0 := by
      rw [integral_sub hf (integrable_const x₀), integral_const, hint]; simp
    exact ((integral_eq_zero_iff_of_nonneg_ae hnonneg
      (hf.sub (integrable_const x₀))).mp hint0).mono fun _ hz ↦ sub_eq_zero.mp hz
  · have hnonneg : 0 ≤ᵐ[ν] fun z ↦ x₀ - f z := hpair.mono fun _ hz ↦ by
      change 0 ≤ _ - _; rcases hz with h0 | h1 <;> linarith
    have hint0 : ∫ z, (x₀ - f z) ∂ν = 0 := by
      rw [integral_sub (integrable_const x₀) hf, integral_const, hint]; simp
    exact ((integral_eq_zero_iff_of_nonneg_ae hnonneg
      ((integrable_const x₀).sub hf)).mp hint0).mono fun _ hz ↦ (sub_eq_zero.mp hz).symm

/-- **Lubetzky–Zhao minimizer uniqueness** (`[LZ15, Lemma 3.3 / Thm 1.1]`):
if a positive-slope supporting line through `(T ^ (d / k), bernoulliRate p (T ^ (1 / k)))`
lies below `y ↦ bernoulliRate p (y ^ (1 / d))` on `[0, 1]` and touches it only in
`{T ^ (d / k), x₁}`, then every minimizer `x : GraphonSpace Ω μ` with
`T ≤ homDensityOnSpace F x` and `graphonRateOnSpace p x = bernoulliRate p (T ^ (1 / k))`
is uniquely the class of the constant graphon `T ^ (1 / k)`. -/
theorem lubetzkyZhao_unique_minimizer {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {p T s x₁ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) (hd : 1 ≤ F.maxDegree)
    (hT : T ∈ Set.Icc (p ^ F.edgeFinset.card) 1) (hs : 0 < s)
    (hsupp : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) +
        s * (y - T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) ≤
          bernoulliRate p (y ^ (1 / (F.maxDegree : ℝ))))
    (huniq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) +
        s * (y - T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) =
          bernoulliRate p (y ^ (1 / (F.maxDegree : ℝ))) →
        y = T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ)) ∨ y = x₁)
    {x : GraphonSpace Ω μ} (hxT : T ≤ homDensityOnSpace F x)
    (hxmin : graphonRateOnSpace p x =
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ)))) :
    x = SeparationQuotient.mk (Graphon.const μ
      ⟨T ^ (1 / (F.edgeFinset.card : ℝ)),
        Real.rpow_nonneg (le_trans (pow_nonneg hp.1.le _) hT.1) _,
        Real.rpow_le_one (le_trans (pow_nonneg hp.1.le _) hT.1) hT.2 (by positivity)⟩) := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [homDensityOnSpace_mk] at hxT; rw [graphonRateOnSpace_mk] at hxmin
  set k : ℕ := F.edgeFinset.card
  set d : ℕ := F.maxDegree
  have hT_nonneg : 0 ≤ T := le_trans (pow_nonneg hp.1.le k) hT.1
  set c : ℝ := T ^ (1 / (k : ℝ))
  set x₀ : ℝ := T ^ ((d : ℝ) / (k : ℝ))
  set m : ℝ := ∫ z : Ω × Ω, (W z.1 z.2) ^ d ∂(μ.prod μ)
  have hx₀_le_m : x₀ ≤ m := rpow_div_le_integral_pow_maxDegree F W hT_nonneg hk hd hxT
  let line : Ω × Ω → ℝ := fun z ↦ bernoulliRate p c + s * ((W z.1 z.2) ^ d - x₀)
  have hsub_int : Integrable (fun z : Ω × Ω ↦ (W z.1 z.2) ^ d - x₀) (μ.prod μ) :=
    (integrable_graphon_pow W d).sub (integrable_const x₀)
  have hline_int : Integrable line (μ.prod μ) := (integrable_const _).add (hsub_int.const_mul s)
  have hline_integral : ∫ z : Ω × Ω, line z ∂(μ.prod μ) = bernoulliRate p c + s * (m - x₀) := by
    change ∫ z : Ω × Ω, (bernoulliRate p c + s * ((W z.1 z.2) ^ d - x₀)) ∂(μ.prod μ) = _
    rw [integral_add (integrable_const _) (hsub_int.const_mul s), integral_const,
      integral_const_mul, integral_sub (integrable_graphon_pow W d) (integrable_const x₀),
      integral_const]
    simp [m]
  have hline_le : ∀ z : Ω × Ω, line z ≤ bernoulliRate p (W z.1 z.2) := fun z ↦ by
    have h1 := hsupp ((W z.1 z.2) ^ d) (graphon_pow_mem_Icc W d z)
    rwa [rpow_nat_inv_cancel (W.nonneg z.1 z.2) (by omega)] at h1
  have hsupp_int_le : bernoulliRate p c + s * (m - x₀) ≤ bernoulliRate p c := by
    rw [← hline_integral, ← hxmin, graphonRate_def]
    exact integral_mono hline_int (integrable_bernoulliRate_graphon p W) hline_le
  have hm_eq : m = x₀ := by nlinarith
  have hdiff_zero :
      ∫ z : Ω × Ω, (bernoulliRate p (W z.1 z.2) - line z) ∂(μ.prod μ) = 0 := by
    rw [integral_sub (integrable_bernoulliRate_graphon p W) hline_int,
      ← graphonRate_def, hxmin, hline_integral, hm_eq]; ring
  have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z ↦ sub_nonneg.mpr (hline_le z))
    ((integrable_bernoulliRate_graphon p W).sub hline_int)).mp hdiff_zero
  have hae_two : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), (W z.1 z.2) ^ d = x₀ ∨ (W z.1 z.2) ^ d = x₁ :=
    hdiff_ae.mono fun z hz ↦ huniq ((W z.1 z.2) ^ d) (graphon_pow_mem_Icc W d z) <| by
      rw [rpow_nat_inv_cancel (W.nonneg z.1 z.2) (by omega)]; exact (sub_eq_zero.mp hz).symm
  have hae_pow := ae_eq_const_of_ae_mem_pair_of_integral_eq (integrable_graphon_pow W d)
    hae_two hm_eq
  have hc_pow : c ^ d = x₀ := by
    simp only [c, x₀, ← Real.rpow_natCast, ← Real.rpow_mul hT_nonneg, one_div_mul_eq_div]
  refine (graphonSpace_mk_eq_mk_iff W _).2 (cutDist_eq_zero_of_aeEq ?_)
  filter_upwards [hae_pow] with z hz
  rw [Graphon.const_apply]
  exact (pow_left_inj₀ (W.nonneg _ _) (Real.rpow_nonneg hT_nonneg _) (by omega : d ≠ 0)).mp
    (hz.trans hc_pow.symm)

/-- Strict-support specialization of `DenseGraphLimits.lubetzkyZhao_unique_minimizer`:
when the positive-slope supporting line meets `y ↦ bernoulliRate p (y ^ (1 / d))` on
`[0, 1]` only at `y = T ^ (d / k)`, the constant graphon `T ^ (1 / k)` is the unique
minimizer. -/
theorem lubetzkyZhao_unique_minimizer_of_strict {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {p T s : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hk : 1 ≤ F.edgeFinset.card) (hd : 1 ≤ F.maxDegree)
    (hT : T ∈ Set.Icc (p ^ F.edgeFinset.card) 1) (hs : 0 < s)
    (hsupp : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) +
        s * (y - T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) ≤
          bernoulliRate p (y ^ (1 / (F.maxDegree : ℝ))))
    (huniq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) +
        s * (y - T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) =
          bernoulliRate p (y ^ (1 / (F.maxDegree : ℝ))) →
        y = T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ)))
    {x : GraphonSpace Ω μ} (hxT : T ≤ homDensityOnSpace F x)
    (hxmin : graphonRateOnSpace p x =
      bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ)))) :
    x = SeparationQuotient.mk (Graphon.const μ
      ⟨T ^ (1 / (F.edgeFinset.card : ℝ)),
        Real.rpow_nonneg (le_trans (pow_nonneg hp.1.le _) hT.1) _,
        Real.rpow_le_one (le_trans (pow_nonneg hp.1.le _) hT.1) hT.2 (by positivity)⟩) :=
  lubetzkyZhao_unique_minimizer F (x₁ := T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ)))
    hp hk hd hT hs hsupp (fun y hy heq ↦ Or.inl (huniq y hy heq)) hxT hxmin

end LubetzkyZhao

/-! ### 4. Concrete Non-Vacuity Examples (`K₂` and `K₃`) -/

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Non-vacuity check on `K₂ = (⊤ : SimpleGraph (Fin 2))`: for `p = 1 / 2` and
`T ∈ [1 / 2, 1]`, every graphon `W` with edge density at least `T` satisfies
`bernoulliRate (1 / 2) T ≤ graphonRate (1 / 2) W`. -/
theorem lubetzkyZhao_edge_half {T : ℝ} (hT : T ∈ Set.Icc (1 / 2 : ℝ) 1) (W : Graphon Ω μ)
    (hW : T ≤ homDensity (⊤ : SimpleGraph (Fin 2)) W) :
    bernoulliRate (1 / 2 : ℝ) T ≤ graphonRate (1 / 2 : ℝ) W := by
  have hk : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have hd : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  have hg : Convex.IsConvexMinorantOn (Set.Icc (0 : ℝ) 1)
      (fun x ↦ bernoulliRate (1 / 2 : ℝ) (x ^ (1 / ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ))))
      (bernoulliRate (1 / 2 : ℝ)) := by
    rw [Convex.isConvexMinorantOn_def]
    exact ⟨convexOn_bernoulliRate _, fun x _ ↦ by rw [hd]; simp⟩
  have h := lubetzkyZhao_graphonRate_ge (⊤ : SimpleGraph (Fin 2))
    (p := (1 / 2 : ℝ)) (T := T) (g := bernoulliRate (1 / 2 : ℝ))
    (by norm_num) (by omega) (by omega) (by rw [hk, pow_one]; exact hT)
    hg (continuousOn_bernoulliRate _) (by rw [hk, hd]; simp) W hW
  rw [hk] at h; simpa using h

/-- Non-vacuity check on `K₃ = (⊤ : SimpleGraph (Fin 3))`: Finner's maximum-degree bound
and the AM–GM edge-power bound specialize cleanly to the triangle graph. -/
theorem homDensity_top_fin_three_bounds (W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 3)) W ≤
        (∫ p : Ω × Ω, (W p.1 p.2) ^ 2 ∂(μ.prod μ)) ^ ((3 : ℝ) / 2) ∧
      homDensity (⊤ : SimpleGraph (Fin 3)) W ≤
        ∫ p : Ω × Ω, (W p.1 p.2) ^ 3 ∂(μ.prod μ) := by
  have hk : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hd : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by decide
  refine ⟨?_, ?_⟩
  · have h := homDensity_le_integral_pow_maxDegree (⊤ : SimpleGraph (Fin 3)) W (by omega)
    rw [hk, hd] at h; norm_num at h; exact h
  · have h := homDensity_le_integral_pow_edges (⊤ : SimpleGraph (Fin 3)) W (by omega)
    rw [hk] at h; exact h

end Examples

end DenseGraphLimits
