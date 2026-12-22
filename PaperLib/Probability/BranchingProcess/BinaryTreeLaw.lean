module

public import PaperLib.Probability.BranchingProcess.ContinuousBinaryTree
public import PaperLib.Probability.BranchingProcess.Extinction

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Single-Time Population Law and Riccati PGF of Continuous-Time Binary Trees

Proves non-explosion, exact first moment, the closed-form Bellman–Harris Riccati probability
generating function, and Harris's exact supercritical transition distribution for the
continuous-time binary birth–death tree `ProbabilityTheory.ctBinaryTreeMeasure` under standard
Lean axioms:

1. **Genealogical birth-time disintegration**:
   `ProbabilityTheory.lintegral_ctBinaryAlive_birthTime_shift` and
   `ProbabilityTheory.measure_ctBinaryAlive_and`, expressing the joint law of $(B(\omega, u),
   \theta_u \omega)$ on $\{A(\omega, u) = \mathrm{true}\}$ in terms of gamma birth times and
   subtree shift invariance.
2. **Non-explosion, first moment, and Bellman–Harris Riccati PGF**:
   almost sure finiteness `ProbabilityTheory.ae_finite_ctBornSet`, born-set integrability and
   moment bound `ProbabilityTheory.integrable_ncard_ctBornSet` and
   `ProbabilityTheory.integral_ncard_ctBornSet_le`, population integrability and mean
   `ProbabilityTheory.integrable_ctPopSize` and `ProbabilityTheory.integral_ctPopSize`, and
   generating function `ProbabilityTheory.integral_pow_ctPopSize` on $[-1, 1]$.
3. **Harris's supercritical transition masses**:
   extinction mass `ProbabilityTheory.ctBinaryTreeMeasure_real_ctPopSize_eq_zero` and exact
   positive-state masses `ProbabilityTheory.ctBinaryTreeMeasure_real_ctPopSize_eq` for $0 \le d <
   b$.

## Main declarations

- `ProbabilityTheory.lintegral_ctBinaryAlive_birthTime_shift`,
  `ProbabilityTheory.measure_ctBinaryAlive_and`.
- `ProbabilityTheory.ae_finite_ctBornSet`, `ProbabilityTheory.integrable_ncard_ctBornSet`,
  `ProbabilityTheory.integral_ncard_ctBornSet_le`, `ProbabilityTheory.integrable_ctPopSize`,
  `ProbabilityTheory.integral_ctPopSize`, `ProbabilityTheory.integral_pow_ctPopSize`.
- `ProbabilityTheory.ctBinaryTreeMeasure_real_ctPopSize_eq_zero`,
  `ProbabilityTheory.ctBinaryTreeMeasure_real_ctPopSize_eq`.

## References

* Céline Bonnet, Hélène Leman, *Site frequency spectrum of a rescued population under rare
  resistant mutations*, arXiv:2303.04069 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

private lemma measurableSet_ctAliveAt (t : ℝ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℝ × Bool × ℕ | ctAliveAt ω t u} := by
  simp only [ctAliveAt_iff, Set.ofPred_and]
  exact (measurable_ctBinaryAlive u (measurableSet_singleton true)).inter
    ((measurableSet_le (measurable_ctBirthTime u) measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_ctBirthTime u).add (measurable_ctHoldingTime u))))

private lemma measurableSet_mem_ctBornSet (t : ℝ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℝ × Bool × ℕ | u ∈ ctBornSet ω t} := by
  simp only [mem_ctBornSet_iff, Set.ofPred_and]
  exact (measurable_ctBinaryAlive u (measurableSet_singleton true)).inter
    (measurableSet_le (measurable_ctBirthTime u) measurable_const)

private lemma tsum_indicator_one_eq_top_of_infinite {S : Set (List ℕ)} (hS : S.Infinite) :
    (∑' u : List ℕ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
  obtain ⟨F, hFS, hcard⟩ := hS.exists_subset_card_eq k
  have hsum : (k : ℝ≥0∞) = ∑ u ∈ F, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
    rw [Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hFS hu) _, Finset.sum_const,
      hcard, nsmul_one]
  have hrk : (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk.le
  exact hrk.trans (hsum ▸ sum_le_tsum F)

private lemma tsum_indicator_one_of_finite {S : Set (List ℕ)} (hS : S.Finite) :
    (∑' u : List ℕ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) = (S.ncard : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := hS.toFinset) fun u hu ↦
    Set.indicator_of_notMem (by simpa using hu) _,
    Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hS.mem_toFinset.mp hu) _,
    Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card S hS]

private lemma indicator_pred_apply {Ω : Type*} (Q : Ω → List ℕ → Prop) (ω : Ω) :
    (fun u : List ℕ ↦ {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      {u | Q ω u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
  ext u
  by_cases h : Q ω u
  · have h1 : ω ∈ {ω' | Q ω' u} := h
    have h2 : u ∈ {u' | Q ω u'} := h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : ω ∉ {ω' | Q ω' u} := h
    have h2 : u ∉ {u' | Q ω u'} := h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma measurable_ncard_of_measurablePred {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → List ℕ → Prop} (hQ : ∀ u, MeasurableSet {ω | Q ω u}) :
    Measurable (fun ω ↦ {u : List ℕ | Q ω u}.ncard) := by
  let g : Ω → ℝ≥0∞ := fun ω ↦ ∑' u : List ℕ, {ω' | Q ω' u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hg : Measurable g := Measurable.tsum fun u ↦ measurable_const.indicator (hQ u)
  have heq : (fun ω ↦ {u : List ℕ | Q ω u}.ncard) = fun ω ↦ ⌊(g ω).toReal⌋₊ := by
    ext ω
    simp only [g, indicator_pred_apply]
    by_cases hfin : {u : List ℕ | Q ω u}.Finite
    · simp [tsum_indicator_one_of_finite hfin]
    · have hinf : {u : List ℕ | Q ω u}.Infinite := hfin
      simp [tsum_indicator_one_eq_top_of_infinite hinf, hinf.ncard]
  exact heq ▸ Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp hg)

private lemma ctBinaryTreeMeasure_map_root_singleChild {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {i : ℕ} (hi : i < 2) :
    (ctBinaryTreeMeasure b d ν).map (fun ω ↦ (ω [], ctBinaryShift [i] ω)) =
      ((expMeasure (b + d)).prod
        ((bernoulliMeasure true false
          ⟨b / (b + d), Set.mem_Icc.mpr ⟨div_nonneg hb.le (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩⟩).prod ν)).prod
        (ctBinaryTreeMeasure b d ν) := by
  have hbd : 0 < b + d := by linarith
  have := isProbabilityMeasure_expMeasure hbd
  let p_b : unitInterval :=
    ⟨b / (b + d), Set.mem_Icc.mpr ⟨div_nonneg hb.le hbd.le, (div_le_one hbd).mpr (by linarith)⟩⟩
  let μ_root := (expMeasure (b + d)).prod ((bernoulliMeasure true false p_b).prod ν)
  let P := ctBinaryTreeMeasure b d ν
  have hm_triple : Measurable fun ω : List ℕ → ℝ × Bool × ℕ ↦
      (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) :=
    (measurable_pi_apply []).prodMk
      ((measurable_ctBinaryShift [0]).prodMk (measurable_ctBinaryShift [1]))
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hm_proj : Measurable
        (fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [show (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], ctBinaryShift [0] ω)) =
        (fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          (q.1, q.2.1)) ∘ fun ω ↦ (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) from rfl,
      ← Measure.map_map hm_proj hm_triple, ctBinaryTreeMeasure_map_root_children hb hd ν]
    change (μ_root.prod (P.prod P)).map (Prod.map id Prod.fst) = μ_root.prod P
    rw [← Measure.map_prod_map μ_root (P.prod P) measurable_id measurable_fst,
      Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]
  · have hm_proj : Measurable
        (fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [show (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], ctBinaryShift [1] ω)) =
        (fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          (q.1, q.2.2)) ∘ fun ω ↦ (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) from rfl,
      ← Measure.map_map hm_proj hm_triple, ctBinaryTreeMeasure_map_root_children hb hd ν]
    change (μ_root.prod (P.prod P)).map (Prod.map id Prod.snd) = μ_root.prod P
    rw [← Measure.map_prod_map μ_root (P.prod P) measurable_id measurable_snd,
      Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]

private def binaryWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (binaryWords m).image (0 :: ·) ∪ (binaryWords m).image (1 :: ·)

private lemma mem_binaryWords_iff {m : ℕ} {u : List ℕ} :
    u ∈ binaryWords m ↔ u.length = m ∧ ∀ j ∈ u, j < 2 := by
  induction m generalizing u with
  | zero =>
    simp only [binaryWords, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [binaryWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨w, ⟨hl, hw⟩, rfl⟩ | ⟨w, ⟨hl, hw⟩, rfl⟩) <;>
        exact ⟨by simp [hl], fun j hj ↦ by
          rcases List.mem_cons.mp hj with rfl | hj'
          · omega
          · exact hw j hj'⟩
    · rintro ⟨hl, hu⟩
      cases u with
      | nil => simp at hl
      | cons j w =>
        have hj : j < 2 := hu j List.mem_cons_self
        have hw : ∀ k ∈ w, k < 2 := fun k hk ↦ hu k (List.mem_cons_of_mem j hk)
        have hlw : w.length = m := by simpa using hl
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact Or.inl ⟨w, ⟨hlw, hw⟩, rfl⟩
        · exact Or.inr ⟨w, ⟨hlw, hw⟩, rfl⟩

private lemma card_binaryWords (m : ℕ) : (binaryWords m).card = 2 ^ m := by
  induction m with
  | zero => simp [binaryWords]
  | succ m ih =>
    rw [binaryWords, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2,
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2, ih, pow_succ]
    · ring
    · refine Finset.disjoint_left.mpr fun u h0 h1 ↦ ?_
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      cases heq

private lemma tsum_ennreal_binaryWords {f : List ℕ → ℝ≥0∞}
    (hzero : ∀ u, ¬ (∀ j ∈ u, j < 2) → f u = 0) :
    (∑' u : List ℕ, f u) = ∑' m : ℕ, ∑ u ∈ binaryWords m, f u := by
  let e : (Σ m : ℕ, {u // u ∈ binaryWords m}) → List ℕ := fun x ↦ x.2.val
  have hinj : Function.Injective e := by
    rintro ⟨m₁, u₁, hu₁⟩ ⟨m₂, u₂, hu₂⟩ (heq : u₁ = u₂)
    subst heq
    have hm : m₁ = m₂ :=
      (mem_binaryWords_iff.mp hu₁).1.symm.trans (mem_binaryWords_iff.mp hu₂).1
    subst hm; rfl
  have heq : ∑' u : List ℕ, f u = ∑' x : Σ m : ℕ, {u // u ∈ binaryWords m}, f (e x) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ e x.val) ?_ ?_ (fun _ ↦ rfl)
    · intro x y hxy; exact Subtype.ext (hinj hxy)
    · intro u hu
      have hbin : ∀ j ∈ u, j < 2 := by by_contra hnb; exact hu (hzero u hnb)
      have hx_ne : f (e ⟨u.length, u, mem_binaryWords_iff.mpr ⟨rfl, hbin⟩⟩) ≠ 0 := hu
      exact ⟨⟨⟨u.length, u, mem_binaryWords_iff.mpr ⟨rfl, hbin⟩⟩, hx_ne⟩, rfl⟩
  rw [heq, tsum_sigma']
  congr 1; ext m
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (binaryWords m) f

private def ctBirthLaw (r : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | m + 1 => gammaMeasure ((m + 1 : ℕ) : ℝ) r

private lemma ctBirthLaw_eq_ite (r : ℝ) (m : ℕ) :
    ctBirthLaw r m = if m = 0 then Measure.dirac 0 else gammaMeasure (m : ℝ) r := by
  cases m <;> rfl

private lemma isProbabilityMeasure_ctBirthLaw {r : ℝ} (hr : 0 < r) (m : ℕ) :
    IsProbabilityMeasure (ctBirthLaw r m) := by
  cases m with
  | zero => dsimp [ctBirthLaw]; infer_instance
  | succ k => dsimp [ctBirthLaw]; exact isProbabilityMeasure_gammaMeasure (by positivity) hr

private lemma expMeasure_conv_ctBirthLaw {r : ℝ} (hr : 0 < r) (m : ℕ) :
    expMeasure r ∗ ctBirthLaw r m = ctBirthLaw r (m + 1) := by
  rw [expMeasure]
  cases m with
  | zero =>
    dsimp [ctBirthLaw]
    have := isProbabilityMeasure_gammaMeasure zero_lt_one hr
    simp [Measure.conv_dirac]
  | succ k =>
    dsimp [ctBirthLaw]
    rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure zero_lt_one (by positivity) hr]
    congr 1; push_cast; ring

private lemma integral_indicator_Iic_gammaMeasure_nat {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (k : ℕ)
    {g : ℝ → ℝ} (_hg : Continuous g) :
    ∫ x, (Iic t).indicator g x ∂gammaMeasure ((k + 1 : ℕ) : ℝ) r =
      ∫ x in (0 : ℝ)..t,
        r ^ (k + 1) / (k.factorial : ℝ) * x ^ k * Real.exp (-(r * x)) * g x := by
  have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [TauCeti.Probability.integral_gammaMeasure_eq ha hr]
  let h1 : ℝ → ℝ := fun x ↦ gammaPDFReal ((k + 1 : ℕ) : ℝ) r x * (Iic t).indicator g x
  have hh1_supp : ∀ x ∉ Icc (0 : ℝ) t, h1 x = 0 := fun x hx ↦ by
    rcases not_and_or.mp hx with hx0 | hxt
    · dsimp [h1]
      rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hx0 h).elim, zero_mul]
    · simp [h1, Set.indicator_of_notMem (show x ∉ Iic t from hxt)]
  have hh1_eq : ∫ x, h1 x = ∫ x in Icc (0 : ℝ) t, h1 x := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (0 : ℝ) t <;> simp [hx, hh1_supp x]
  simp only [smul_eq_mul]
  change ∫ x, h1 x = _
  rw [hh1_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
  rw [uIoc_of_le ht] at hx
  dsimp [h1]
  rw [Set.indicator_of_mem hx.2,
    TauCeti.Probability.gammaPDFReal_nat_eq (Nat.le_add_left 1 k) hx.1.le]
  simp

private lemma lintegral_ctBinaryAlive_birthTime_shift_aux {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {u : List ℕ} (hu : ∀ j ∈ u, j < 2)
    {F : ℝ × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, (if ctBinaryAlive ω u = true then
        F (ctBirthTime ω u, ctBinaryShift u ω) else 0) ∂ctBinaryTreeMeasure b d ν) =
      ENNReal.ofReal ((b / (b + d)) ^ u.length) *
        ∫⁻ z, F z ∂(ctBirthLaw (b + d) u.length).prod (ctBinaryTreeMeasure b d ν) := by
  have hbd : 0 < b + d := by linarith
  induction u generalizing F with
  | nil =>
    simp only [ctBinaryAlive_nil, ↓reduceIte, ctBirthTime_nil, ctBinaryShift_nil,
      List.length_nil, pow_zero, ENNReal.ofReal_one, one_mul, ctBirthLaw]
    rw [lintegral_prod _ hF.aemeasurable, lintegral_dirac]
  | cons i w ih =>
    have hi : i < 2 := hu i List.mem_cons_self
    have hw : ∀ j ∈ w, j < 2 := fun j hj ↦ hu j (List.mem_cons_of_mem i hj)
    let P := ctBinaryTreeMeasure b d ν
    have := isProbabilityMeasure_ctBirthLaw hbd w.length
    have := isProbabilityMeasure_expMeasure hbd
    let p_b : unitInterval :=
      ⟨b / (b + d), Set.mem_Icc.mpr ⟨div_nonneg hb.le hbd.le, (div_le_one hbd).mpr (by linarith)⟩⟩
    let G : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞ := fun q ↦
      if q.1.2.1 = true then
        if ctBinaryAlive q.2 w = true then
          F (max 0 q.1.1 + ctBirthTime q.2 w, ctBinaryShift w q.2)
        else 0
      else 0
    have hG : Measurable G := by
      have hm1 : Measurable fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          (max 0 q.1.1 + ctBirthTime q.2 w, ctBinaryShift w q.2) :=
        ((measurable_const.max (measurable_fst.comp measurable_fst)).add
          ((measurable_ctBirthTime w).comp measurable_snd)).prodMk
          ((measurable_ctBinaryShift w).comp measurable_snd)
      refine Measurable.ite ?_ (Measurable.ite ?_ (hF.comp hm1) measurable_const) measurable_const
      · exact measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_const
      · exact measurableSet_eq_fun ((measurable_ctBinaryAlive w).comp measurable_snd)
          measurable_const
    have hcongr : (fun ω ↦ if ctBinaryAlive ω (i :: w) = true then
        F (ctBirthTime ω (i :: w), ctBinaryShift (i :: w) ω) else 0) =
        fun ω ↦ G (ω [], ctBinaryShift [i] ω) := by
      ext ω
      have hshift : ctBinaryShift (i :: w) ω = ctBinaryShift w (ctBinaryShift [i] ω) := by
        rw [← List.singleton_append, ctBinaryShift_append]
      simp only [ctBinaryAlive_cons, decide_eq_true_eq.mpr hi, Bool.true_and, ctBirthTime_cons,
        ctHoldingTime_def, hshift, G]
      cases (ω []).2.1 <;> simp
    have hm_pair : Measurable fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω [], ctBinaryShift [i] ω) :=
      (measurable_pi_apply []).prodMk (measurable_ctBinaryShift [i])
    rw [hcongr, ← lintegral_map hG hm_pair, ctBinaryTreeMeasure_map_root_singleChild hb hd ν hi,
      lintegral_prod G hG.aemeasurable]
    have hinner : ∀ x : ℝ × Bool × ℕ, (∫⁻ ω', G (x, ω') ∂ctBinaryTreeMeasure b d ν) =
        if x.2.1 = true then
          ENNReal.ofReal ((b / (b + d)) ^ w.length) *
            ∫⁻ z, F (max 0 x.1 + z.1, z.2) ∂(ctBirthLaw (b + d) w.length).prod P
        else 0 := fun x ↦ by
      by_cases hx : x.2.1 = true
      · simpa [G, hx] using
          ih hw (hF.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
      · simp [G, hx]
    rw [lintegral_congr_ae (Eventually.of_forall hinner)]
    let H : ℝ → ℝ≥0∞ := fun τ ↦
      ∫⁻ z, F (max 0 τ + z.1, z.2) ∂(ctBirthLaw (b + d) w.length).prod P
    have hH : Measurable H :=
      (hF.comp (((measurable_const.max measurable_fst).add
        (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))).lintegral_prod_right'
    have hm_outer : Measurable fun a : ℝ × Bool × ℕ ↦
        if a.2.1 = true then ENNReal.ofReal ((b / (b + d)) ^ w.length) * H a.1 else 0 :=
      Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
        (measurable_const.mul (hH.comp measurable_fst)) measurable_const
    change (∫⁻ a : ℝ × Bool × ℕ,
        (if a.2.1 = true then ENNReal.ofReal ((b / (b + d)) ^ w.length) * H a.1 else 0)
        ∂(expMeasure (b + d)).prod ((bernoulliMeasure true false p_b).prod ν)) = _
    rw [lintegral_prod _ hm_outer.aemeasurable]
    have hber : ∀ τ : ℝ, (∫⁻ y : Bool × ℕ,
        (if y.1 = true then ENNReal.ofReal ((b / (b + d)) ^ w.length) * H τ else 0)
        ∂(bernoulliMeasure true false p_b).prod ν) =
        ENNReal.ofReal (b / (b + d)) *
          (ENNReal.ofReal ((b / (b + d)) ^ w.length) * H τ) := fun τ ↦ by
      rw [lintegral_prod _ (by fun_prop)]
      have hconst : ∀ ξ : Bool, (∫⁻ _ : ℕ,
          (if ξ = true then ENNReal.ofReal ((b / (b + d)) ^ w.length) * H τ else 0) ∂ν) =
          if ξ = true then ENNReal.ofReal ((b / (b + d)) ^ w.length) * H τ else 0 :=
        fun _ ↦ by simp
      simp_rw [hconst]
      have hind : (fun ξ : Bool ↦ if ξ = true then
          ENNReal.ofReal ((b / (b + d)) ^ w.length) * H τ else 0) =
          ({true} : Set Bool).indicator
            (fun _ ↦ ENNReal.ofReal ((b / (b + d)) ^ w.length) * H τ) := by
        ext ξ; cases ξ <;> simp
      have hcoe : (unitInterval.toNNReal p_b : ℝ≥0∞) = ENNReal.ofReal (b / (b + d)) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (div_nonneg hb.le hbd.le)]; rfl
      rw [hind, lintegral_indicator_const (measurableSet_singleton true),
        bernoulliMeasure_apply_of_mem_of_notMem p_b (measurableSet_singleton true) rfl
          (by decide),
        hcoe, mul_comm]
    simp_rw [hber]
    have hH' : Measurable fun x : ℝ ↦ ENNReal.ofReal ((b / (b + d)) ^ w.length) * H x :=
      measurable_const.mul hH
    rw [lintegral_const_mul _ hH', lintegral_const_mul _ hH, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hb.le hbd.le), ← pow_succ', List.length_cons]
    congr 1
    have hae_pos : ∀ᵐ τ ∂expMeasure (b + d), max 0 τ = τ := by
      rw [expMeasure]
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 (b + d)] with τ hτ
      exact max_eq_right hτ.le
    let K : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ ω'', F (x, ω'') ∂P
    have hK : Measurable K := hF.lintegral_prod_right'
    have hH_ae : H =ᵐ[expMeasure (b + d)] fun τ ↦
        ∫⁻ a, K (τ + a) ∂ctBirthLaw (b + d) w.length := by
      filter_upwards [hae_pos] with τ hτ
      dsimp [H, K]
      have hFτ : Measurable fun z : ℝ × (List ℕ → ℝ × Bool × ℕ) ↦ F (τ + z.1, z.2) :=
        hF.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
      rw [hτ, lintegral_prod _ hFτ.aemeasurable]
    rw [lintegral_congr_ae hH_ae, ← Measure.lintegral_conv hK,
      expMeasure_conv_ctBirthLaw hbd w.length, ← lintegral_prod _ hF.aemeasurable]

/-- Genealogical birth-time and subtree-shift disintegration along an alive binary word
$u \in \{0, 1\}^*$: conditioning on $A(\omega, u) = \mathrm{true}$ extracts the fission
probability $(b / (b + d))^{\lvert u\rvert}$ and distributes $(B(\omega, u), \theta_u \omega)$ as
$(\delta_0 \text{ or } \mathrm{Gamma}(\lvert u\rvert, b + d)) \otimes \mathbb{Q}_{b, d, \nu}$.
-/
theorem lintegral_ctBinaryAlive_birthTime_shift {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {u : List ℕ} (hu : ∀ j ∈ u, j < 2)
    {F : ℝ × (List ℕ → ℝ × Bool × ℕ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, (if ctBinaryAlive ω u = true then
        F (ctBirthTime ω u, ctBinaryShift u ω) else 0) ∂ctBinaryTreeMeasure b d ν) =
      ENNReal.ofReal ((b / (b + d)) ^ u.length) *
        ∫⁻ z, F z ∂(if u.length = 0 then Measure.dirac 0
          else gammaMeasure (u.length : ℝ) (b + d)).prod (ctBinaryTreeMeasure b d ν) := by
  rw [← ctBirthLaw_eq_ite]
  exact lintegral_ctBinaryAlive_birthTime_shift_aux hb hd ν hu hF

/-- Joint birth-time and subtree-shift event probability on $\{A(\omega, u) = \mathrm{true}\}$ for
a binary word $u \in \{0, 1\}^*$. -/
theorem measure_ctBinaryAlive_and {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {u : List ℕ} (hu : ∀ j ∈ u, j < 2)
    {S : Set (ℝ × (List ℕ → ℝ × Bool × ℕ))} (hS : MeasurableSet S) :
    (ctBinaryTreeMeasure b d ν)
        {ω | ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ S} =
      ENNReal.ofReal ((b / (b + d)) ^ u.length) *
        ((if u.length = 0 then Measure.dirac 0
          else gammaMeasure (u.length : ℝ) (b + d)).prod (ctBinaryTreeMeasure b d ν)) S := by
  have hm_ev : MeasurableSet
      {ω : List ℕ → ℝ × Bool × ℕ |
        ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ S} := by
    rw [Set.ofPred_and]
    exact (measurable_ctBinaryAlive u (measurableSet_singleton true)).inter
      (((measurable_ctBirthTime u).prodMk (measurable_ctBinaryShift u)) hS)
  rw [← one_mul ((ctBinaryTreeMeasure b d ν) _), ← lintegral_indicator_const hm_ev (1 : ℝ≥0∞)]
  have hcongr : ({ω : List ℕ → ℝ × Bool × ℕ |
      ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ S}).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) =
      fun ω ↦ if ctBinaryAlive ω u = true then
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ctBirthTime ω u, ctBinaryShift u ω) else 0 := by
    ext ω
    by_cases ha : ctBinaryAlive ω u = true <;>
      by_cases hs : (ctBirthTime ω u, ctBinaryShift u ω) ∈ S <;>
      simp [ha, hs]
  rw [hcongr, lintegral_ctBinaryAlive_birthTime_shift hb hd ν hu (measurable_const.indicator hS),
    lintegral_indicator_const hS, one_mul]

private lemma measure_mem_ctBornSet_le {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) {m : ℕ} {u : List ℕ}
    (hu : u ∈ binaryWords m) :
    (ctBinaryTreeMeasure b d ν) {ω | u ∈ ctBornSet ω t} ≤
      ENNReal.ofReal (((b + d) * t) ^ m / m.factorial) := by
  rcases mem_binaryWords_iff.mp hu with ⟨hlen, hbin⟩
  have hbd : 0 < b + d := by linarith
  have hset : {ω : List ℕ → ℝ × Bool × ℕ | u ∈ ctBornSet ω t} =
      {ω | ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ Iic t ×ˢ univ} := by
    ext ω; simp [mem_ctBornSet_iff]
  rw [hset, measure_ctBinaryAlive_and hb hd ν hbin (measurableSet_Iic.prod MeasurableSet.univ),
    Measure.prod_prod, measure_univ, mul_one, hlen]
  cases m with
  | zero => simp [ht]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    have hprob : (b / (b + d)) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg hb.le hbd.le) ((div_le_one hbd).mpr (by linarith))
    have hgam_le : gammaMeasure ((k + 1 : ℕ) : ℝ) (b + d) (Iic t) ≤
        ENNReal.ofReal (((b + d) * t) ^ (k + 1) / (k + 1).factorial) := by
      have := isProbabilityMeasure_gammaMeasure (a := ((k + 1 : ℕ) : ℝ)) (by positivity) hbd
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Iic t))]
      refine ENNReal.ofReal_le_ofReal ?_
      change (gammaMeasure ((k + 1 : ℕ) : ℝ) (b + d)).real (Iic t) ≤ _
      have hind1 : (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := rfl
      rw [← integral_indicator_one measurableSet_Iic, hind1,
        integral_indicator_Iic_gammaMeasure_nat hbd ht k continuous_const]
      calc
        ∫ x in (0 : ℝ)..t,
            (b + d) ^ (k + 1) / (k.factorial : ℝ) * x ^ k * Real.exp (-((b + d) * x)) * 1
          ≤ ∫ x in (0 : ℝ)..t, (b + d) ^ (k + 1) / (k.factorial : ℝ) * x ^ k :=
            intervalIntegral.integral_mono_on ht
              ((by fun_prop : Continuous _).intervalIntegrable 0 t)
              ((by fun_prop : Continuous _).intervalIntegrable 0 t) fun x ⟨hx0, _⟩ ↦ by
                rw [mul_one]
                exact mul_le_of_le_one_right (by positivity)
                  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hbd.le hx0)))
        _ = (b + d) ^ (k + 1) / (k.factorial : ℝ) * (t ^ (k + 1) / (k + 1 : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
              sub_zero]
        _ = ((b + d) * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; field_simp
    simpa only [Nat.cast_add, Nat.cast_one] using
      (mul_le_mul' (ENNReal.ofReal_le_one.mpr hprob) hgam_le).trans_eq (one_mul _)

private lemma lintegral_born_indicator_le {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, (∑' u : List ℕ, {ω' | u ∈ ctBornSet ω' t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)
        ∂ctBinaryTreeMeasure b d ν) ≤
      ENNReal.ofReal (Real.exp (2 * (b + d) * t)) := by
  let P := ctBinaryTreeMeasure b d ν
  rw [lintegral_tsum fun u ↦
    (measurable_const.indicator (measurableSet_mem_ctBornSet t u)).aemeasurable]
  have h1 : ∀ u, (∫⁻ ω, {ω' | u ∈ ctBornSet ω' t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) =
      P {ω | u ∈ ctBornSet ω t} := fun u ↦ by
    rw [lintegral_indicator_const (measurableSet_mem_ctBornSet t u), one_mul]
  rw [tsum_congr h1]
  have hzero_nonbin : ∀ u : List ℕ, ¬ (∀ j ∈ u, j < 2) → P {ω | u ∈ ctBornSet ω t} = 0 :=
    fun u hnb ↦ measure_mono_null
      (fun ω hω ↦ hnb (lt_two_of_ctBinaryAlive (mem_ctBornSet_iff.mp hω).1)) measure_empty
  let bound : List ℕ → ℝ≥0∞ := fun u ↦
    if ∀ j ∈ u, j < 2 then ENNReal.ofReal (((b + d) * t) ^ u.length / u.length.factorial) else 0
  have hle : ∀ u, P {ω | u ∈ ctBornSet ω t} ≤ bound u := fun u ↦ by
    by_cases hbin : ∀ j ∈ u, j < 2
    · have hmem := measure_mem_ctBornSet_le hb hd ν ht (mem_binaryWords_iff.mpr ⟨rfl, hbin⟩)
      exact hmem.trans_eq (ite_eq_left_iff.mpr fun h ↦ (h hbin).elim).symm
    · exact (hzero_nonbin u hbin).le.trans_eq (ite_eq_right_iff.mpr fun h ↦ (hbin h).elim).symm
  calc
    ∑' u : List ℕ, P {ω | u ∈ ctBornSet ω t}
      ≤ ∑' u : List ℕ, bound u := tsum_le_tsum hle
    _ = ∑' m : ℕ, ∑ u ∈ binaryWords m, bound u :=
        tsum_ennreal_binaryWords fun u hnb ↦ by
          dsimp [bound]; exact ite_eq_right_iff.mpr fun h ↦ (hnb h).elim
    _ = ∑' m : ℕ, ENNReal.ofReal ((2 * (b + d) * t) ^ m / m.factorial) := by
        congr 1; ext m
        have hcongr : ∀ u ∈ binaryWords m,
            bound u = ENNReal.ofReal (((b + d) * t) ^ m / m.factorial) := fun u hu ↦ by
          rcases mem_binaryWords_iff.mp hu with ⟨hl, hbin⟩
          dsimp [bound]; rw [hl]; exact ite_eq_left_iff.mpr fun h ↦ (h hbin).elim
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_binaryWords, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; field_simp; rw [← mul_pow]; ring
    _ = ENNReal.ofReal (Real.exp (2 * (b + d) * t)) := by
        have hsum_exp := Real.summable_pow_div_factorial (2 * (b + d) * t)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_exp,
          Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Almost sure non-explosion of the continuous-time binary birth–death tree: for every
$b > 0$, $d \ge 0$, probability measure $\nu$, and time $t \in \mathbb{R}$, `ctBornSet ω t` is
almost surely finite under `ctBinaryTreeMeasure b d ν`. -/
theorem ae_finite_ctBornSet {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (t : ℝ) :
    ∀ᵐ ω ∂ctBinaryTreeMeasure b d ν, (ctBornSet ω t).Finite := by
  rcases lt_or_ge t 0 with ht | ht
  · refine Eventually.of_forall fun ω ↦ ?_
    have hemp : ctBornSet ω t = ∅ := by
      ext u; simp only [mem_ctBornSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _; linarith [ctBirthTime_nonneg ω u]
    exact hemp ▸ finite_empty
  · have hlt_top : (∫⁻ ω,
        (∑' u : List ℕ, {ω' | u ∈ ctBornSet ω' t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)
        ∂ctBinaryTreeMeasure b d ν) < ⊤ :=
      (lintegral_born_indicator_le hb hd ν ht).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum fun u ↦
      measurable_const.indicator (measurableSet_mem_ctBornSet t u)) hlt_top.ne] with ω hω
    by_contra hinf
    rw [indicator_pred_apply (fun ω' u ↦ u ∈ ctBornSet ω' t) ω, Set.ofPred_mem_eq,
      tsum_indicator_one_eq_top_of_infinite hinf] at hω
    exact lt_irrefl ⊤ hω

private lemma ae_ofReal_ncard_ctBornSet {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (t : ℝ) :
    (fun ω ↦ ENNReal.ofReal ((ctBornSet ω t).ncard : ℝ)) =ᵐ[ctBinaryTreeMeasure b d ν]
      fun ω ↦ ∑' u : List ℕ, {ω' | u ∈ ctBornSet ω' t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  filter_upwards [ae_finite_ctBornSet hb hd ν t] with ω hfin
  rw [indicator_pred_apply (fun ω' u ↦ u ∈ ctBornSet ω' t) ω, Set.ofPred_mem_eq,
    tsum_indicator_one_of_finite hfin, ENNReal.ofReal_natCast]

/-- Integrability of the born-set cardinality up to time $t \ge 0$. -/
theorem integrable_ncard_ctBornSet {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ((ctBornSet ω t).ncard : ℝ)) (ctBinaryTreeMeasure b d ν) := by
  refine ⟨(measurable_from_nat.comp
      (measurable_ncard_of_measurablePred
        (measurableSet_mem_ctBornSet t))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    lintegral_congr_ae (ae_ofReal_ncard_ctBornSet hb hd ν t)]
  exact (lintegral_born_indicator_le hb hd ν ht).trans_lt ENNReal.ofReal_lt_top

/-- Exponential upper bound $\mathbb{E}[\lvert\mathrm{ctBornSet}(\omega, t)\rvert] \le
e^{2(b + d)t}$ for $t \ge 0$. -/
theorem integral_ncard_ctBornSet_le {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ((ctBornSet ω t).ncard : ℝ) ∂ctBinaryTreeMeasure b d ν ≤
      Real.exp (2 * (b + d) * t) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (integrable_ncard_ctBornSet hb hd ν ht)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    lintegral_congr_ae (ae_ofReal_ncard_ctBornSet hb hd ν t)]
  exact lintegral_born_indicator_le hb hd ν ht

/-- Integrability of the population size $Z(t)$ for $t \ge 0$. -/
theorem integrable_ctPopSize {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (ctPopSize ω t : ℝ)) (ctBinaryTreeMeasure b d ν) := by
  refine (integrable_ncard_ctBornSet hb hd ν ht).mono'
    (measurable_from_nat.comp (measurable_ctPopSize t)).aestronglyMeasurable ?_
  filter_upwards [ae_finite_ctBornSet hb hd ν t] with ω hfin
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ctPopSize_def]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (ctAliveSet_subset_ctBornSet ω t) hfin)

private lemma measurePreserving_tau_nil {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω []).1)
      (ctBinaryTreeMeasure b d ν) (expMeasure (b + d)) where
  measurable := measurable_fst.comp (measurable_pi_apply [])
  map_eq := by
    have hbd : 0 < b + d := by linarith
    have := isProbabilityMeasure_expMeasure hbd
    rw [show (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (ω []).1) = Prod.fst ∘ (fun ω ↦ ω []) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply []),
      ctBinaryTreeMeasure_map_eval hb hd ν [], Measure.map_fst_prod, measure_univ, one_smul]

private lemma measure_ctHoldingTime_nil_gt {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 ≤ r) :
    (ctBinaryTreeMeasure b d ν) {ω | r < ctHoldingTime ω []} =
      ENNReal.ofReal (Real.exp (-((b + d) * r))) := by
  have hbd : 0 < b + d := by linarith
  have := isProbabilityMeasure_expMeasure hbd
  have hmp := measurePreserving_tau_nil hb hd ν
  have hset : {ω : List ℕ → ℝ × Bool × ℕ | r < ctHoldingTime ω []} =
      (fun ω ↦ (ω []).1) ⁻¹' Ioi r := by
    ext ω; simp [ctHoldingTime_def, hr]
  rw [hset, hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (expMeasure (b + d)).real (Ioi r) = _
  rw [← compl_compl (Ioi r), probReal_compl_eq_one_sub measurableSet_Ioi.compl, compl_Ioi,
    ← cdf_eq_real, cdf_expMeasure_eq hbd r, ite_eq_left_iff.mpr fun h ↦ (h hr).elim,
    sub_sub_cancel]

private lemma measure_mem_ctAliveSet_eq {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) {m : ℕ} {u : List ℕ}
    (hu : u ∈ binaryWords m) :
    (ctBinaryTreeMeasure b d ν) {ω | u ∈ ctAliveSet ω t} =
      ENNReal.ofReal ((b * t) ^ m / m.factorial * Real.exp (-((b + d) * t))) := by
  rcases mem_binaryWords_iff.mp hu with ⟨hlen, hbin⟩
  have hbd : 0 < b + d := by linarith
  let S : Set (ℝ × (List ℕ → ℝ × Bool × ℕ)) :=
    {z | z.1 ≤ t ∧ t - z.1 < ctHoldingTime z.2 []}
  have hS : MeasurableSet S := by
    dsimp [S]
    rw [Set.ofPred_and]
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst)
        ((measurable_ctHoldingTime []).comp measurable_snd))
  have hset : {ω : List ℕ → ℝ × Bool × ℕ | u ∈ ctAliveSet ω t} =
      {ω | ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ S} := by
    ext ω
    simp only [mem_ctAliveSet_iff, ctAliveAt_iff, Set.mem_ofPred_eq, S, ctHoldingTime_shift,
      List.append_nil]
    exact ⟨fun ⟨ha, hle, hlt⟩ ↦ ⟨ha, hle, by linarith⟩,
      fun ⟨ha, hle, hlt⟩ ↦ ⟨ha, hle, by linarith⟩⟩
  have hind_S : ((if m = 0 then Measure.dirac 0
      else gammaMeasure (m : ℝ) (b + d)).prod (ctBinaryTreeMeasure b d ν)) S =
      ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z
        ∂(if m = 0 then Measure.dirac 0
          else gammaMeasure (m : ℝ) (b + d)).prod (ctBinaryTreeMeasure b d ν) := by
    rw [lintegral_indicator_const hS, one_mul]
  rw [hset, measure_ctBinaryAlive_and hb hd ν hbin hS, hlen, hind_S,
    lintegral_prod (S.indicator fun _ ↦ (1 : ℝ≥0∞))
      (measurable_const.indicator hS).aemeasurable]
  have hinner : ∀ a : ℝ, (∫⁻ ω', S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ω')
      ∂ctBinaryTreeMeasure b d ν) =
      ENNReal.ofReal ((Iic t).indicator (fun x ↦ Real.exp (-((b + d) * (t - x)))) a) := fun a ↦ by
    by_cases ha : a ≤ t
    · have hind : (fun ω' : List ℕ → ℝ × Bool × ℕ ↦
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ω')) =
          {ω' | t - a < ctHoldingTime ω' []}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ω'
        by_cases h : t - a < ctHoldingTime ω' []
        · have hm : (a, ω') ∈ S := ⟨ha, h⟩
          have hm' : ω' ∈ {ω'' | t - a < ctHoldingTime ω'' []} := h
          simp [hm, hm']
        · have hm : (a, ω') ∉ S := fun hc ↦ h hc.2
          have hm' : ω' ∉ {ω'' | t - a < ctHoldingTime ω'' []} := h
          simp [hm, hm']
      rw [Set.indicator_of_mem ha, hind,
        lintegral_indicator_const
          (measurableSet_lt measurable_const (measurable_ctHoldingTime [])),
        one_mul, measure_ctHoldingTime_nil_gt hb hd ν (sub_nonneg.mpr ha)]
    · have hind0 : ∀ ω', S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ω') = 0 := fun ω' ↦
        Set.indicator_of_notMem (fun hc : (a, ω') ∈ S ↦ ha hc.1) _
      simp [ha, hind0]
  simp_rw [hinner]
  cases m with
  | zero => simp [ht]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    have := isProbabilityMeasure_gammaMeasure (a := ((k + 1 : ℕ) : ℝ)) (by positivity) hbd
    have hint_ind : Integrable
        ((Iic t).indicator fun x ↦ Real.exp (-((b + d) * (t - x))))
        (gammaMeasure ((k + 1 : ℕ) : ℝ) (b + d)) := by
      refine (integrable_const (1 : ℝ)).mono'
        (((Continuous.measurable (by fun_prop)).indicator measurableSet_Iic).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hxt : x ≤ t
      · rw [Set.indicator_of_mem hxt, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hbd.le (sub_nonneg.mpr hxt)))
      · simp [hxt]
    rw [show gammaMeasure ((k : ℝ) + 1) (b + d) = gammaMeasure ((k + 1 : ℕ) : ℝ) (b + d) by
        push_cast; rfl,
      ← ofReal_integral_eq_lintegral_ofReal hint_ind
        (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x),
      integral_indicator_Iic_gammaMeasure_nat hbd ht k (by fun_prop),
      ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hb.le hbd.le) _)]
    congr 1
    have hcongr_int : (∫ x in (0 : ℝ)..t,
        (b + d) ^ (k + 1) / (k.factorial : ℝ) * x ^ k * Real.exp (-((b + d) * x)) *
          Real.exp (-((b + d) * (t - x)))) =
        ((b + d) ^ (k + 1) / (k.factorial : ℝ) * Real.exp (-((b + d) * t))) *
          ∫ x in (0 : ℝ)..t, x ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hexp : Real.exp (-((b + d) * x)) * Real.exp (-((b + d) * (t - x))) =
          Real.exp (-((b + d) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (b + d) ^ (k + 1) / (k.factorial : ℝ) * x ^ k * Real.exp (-((b + d) * x)) *
            Real.exp (-((b + d) * (t - x)))
          = (b + d) ^ (k + 1) / (k.factorial : ℝ) * x ^ k *
              (Real.exp (-((b + d) * x)) * Real.exp (-((b + d) * (t - x)))) := by ring
        _ = ((b + d) ^ (k + 1) / (k.factorial : ℝ) * Real.exp (-((b + d) * t))) * x ^ k := by
            rw [hexp]; ring
    rw [hcongr_int, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, div_pow, mul_pow]
    have hbd_ne : (b + d) ^ (k + 1) ≠ 0 := pow_ne_zero _ hbd.ne'
    push_cast; field_simp [hbd_ne]

/-- Exact first moment $\mathbb{E}[Z(t)] = e^{(b - d)t}$ of the population size at time $t \ge 0$.
-/
theorem integral_ctPopSize {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (ctPopSize ω t : ℝ) ∂ctBinaryTreeMeasure b d ν = Real.exp ((b - d) * t) := by
  let P := ctBinaryTreeMeasure b d ν
  have hint := integrable_ctPopSize hb hd ν ht
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  have hae : (fun ω ↦ ENNReal.ofReal (ctPopSize ω t : ℝ)) =ᵐ[P]
      fun ω ↦ ∑' u : List ℕ, {ω' | ctAliveAt ω' t u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    filter_upwards [ae_finite_ctBornSet hb hd ν t] with ω hfin
    have hfin_alive : (ctAliveSet ω t).Finite := hfin.subset (ctAliveSet_subset_ctBornSet ω t)
    rw [indicator_pred_apply (fun ω' u ↦ ctAliveAt ω' t u) ω,
      show ({u | ctAliveAt ω t u} : Set (List ℕ)) = ctAliveSet ω t by
        ext u; simp [mem_ctAliveSet_iff],
      tsum_indicator_one_of_finite hfin_alive, ctPopSize_def, ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae hae, lintegral_tsum fun u ↦
    (measurable_const.indicator (measurableSet_ctAliveAt t u)).aemeasurable]
  have h1 : ∀ u, (∫⁻ ω, {ω' | ctAliveAt ω' t u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) =
      P {ω | u ∈ ctAliveSet ω t} := fun u ↦ by
    have heq_set : {ω | ctAliveAt ω t u} = {ω | u ∈ ctAliveSet ω t} := by
      ext ω; simp [mem_ctAliveSet_iff]
    rw [← heq_set, lintegral_indicator_const (measurableSet_ctAliveAt t u), one_mul]
  rw [tsum_congr h1]
  have hzero_nonbin : ∀ u : List ℕ, ¬ (∀ j ∈ u, j < 2) → P {ω | u ∈ ctAliveSet ω t} = 0 :=
    fun u hnb ↦ measure_mono_null
      (fun ω hω ↦ hnb (lt_two_of_ctBinaryAlive (ctAliveAt_iff.mp (mem_ctAliveSet_iff.mp hω)).1))
      measure_empty
  rw [tsum_ennreal_binaryWords hzero_nonbin]
  have hlevel : ∀ m : ℕ, (∑ u ∈ binaryWords m, P {ω | u ∈ ctAliveSet ω t}) =
      ENNReal.ofReal ((2 * b * t) ^ m / m.factorial * Real.exp (-((b + d) * t))) := fun m ↦ by
    rw [Finset.sum_congr rfl fun u hu ↦ measure_mem_ctAliveSet_eq hb hd ν ht hu,
      Finset.sum_const, card_binaryWords, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; field_simp; rw [← mul_pow]; ring
  simp_rw [hlevel]
  have hsum_exp := (Real.summable_pow_div_factorial (2 * b * t)).mul_right
    (Real.exp (-((b + d) * t)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_exp, tsum_mul_right,
    show Real.exp ((b - d) * t) = Real.exp (2 * b * t) * Real.exp (-((b + d) * t)) by
      rw [← Real.exp_add]; congr 1; ring,
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma measure_ctBirthTime_eq_zero {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {u : List ℕ} (hne : u ≠ []) (r : ℝ) :
    (ctBinaryTreeMeasure b d ν) {ω | ctBinaryAlive ω u = true ∧ ctBirthTime ω u = r} = 0 := by
  by_cases hbin : ∀ j ∈ u, j < 2
  · have hset : {ω : List ℕ → ℝ × Bool × ℕ | ctBinaryAlive ω u = true ∧ ctBirthTime ω u = r} =
        {ω | ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ {r} ×ˢ univ} := by
      ext ω; simp
    obtain ⟨k, hk⟩ : ∃ k : ℕ, u.length = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.mp hne)
    rw [hset, measure_ctBinaryAlive_and hb hd ν hbin
        ((measurableSet_singleton r).prod MeasurableSet.univ),
      Measure.prod_prod, hk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, measure_singleton,
      zero_mul, mul_zero]
  · exact measure_mono_null (fun ω hω ↦ hbin (lt_two_of_ctBinaryAlive hω.1)) measure_empty

private lemma measure_ctDeathTime_eq_zero {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (u : List ℕ) (r : ℝ) :
    (ctBinaryTreeMeasure b d ν)
      {ω | ctBinaryAlive ω u = true ∧ ctBirthTime ω u + ctHoldingTime ω u = r} = 0 := by
  by_cases hbin : ∀ j ∈ u, j < 2
  · let S : Set (ℝ × (List ℕ → ℝ × Bool × ℕ)) := {z | z.1 + ctHoldingTime z.2 [] = r}
    have hS : MeasurableSet S := measurableSet_eq_fun
      (measurable_fst.add ((measurable_ctHoldingTime []).comp measurable_snd)) measurable_const
    have hset : {ω : List ℕ → ℝ × Bool × ℕ |
        ctBinaryAlive ω u = true ∧ ctBirthTime ω u + ctHoldingTime ω u = r} =
        {ω | ctBinaryAlive ω u = true ∧ (ctBirthTime ω u, ctBinaryShift u ω) ∈ S} := by
      ext ω; simp [S]
    have hind_S : ((if u.length = 0 then Measure.dirac 0
        else gammaMeasure (u.length : ℝ) (b + d)).prod (ctBinaryTreeMeasure b d ν)) S =
        ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z
          ∂(if u.length = 0 then Measure.dirac 0
            else gammaMeasure (u.length : ℝ) (b + d)).prod (ctBinaryTreeMeasure b d ν) := by
      rw [lintegral_indicator_const hS, one_mul]
    rw [hset, measure_ctBinaryAlive_and hb hd ν hbin hS, hind_S,
      lintegral_prod (S.indicator fun _ ↦ (1 : ℝ≥0∞))
        (measurable_const.indicator hS).aemeasurable]
    have hinner : ∀ a : ℝ, (∫⁻ ω', S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ω')
        ∂ctBinaryTreeMeasure b d ν) = 0 := fun a ↦ by
      have hind : (fun ω' : List ℕ → ℝ × Bool × ℕ ↦
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ω')) =
          {ω' | ctHoldingTime ω' [] = r - a}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ω'
        by_cases h : ctHoldingTime ω' [] = r - a
        · have hm : (a, ω') ∈ S := by dsimp [S]; linarith
          have hm' : ω' ∈ {ω'' | ctHoldingTime ω'' [] = r - a} := h
          simp [hm, hm']
        · have hm : (a, ω') ∉ S := fun hc : a + ctHoldingTime ω' [] = r ↦ h (by linarith)
          have hm' : ω' ∉ {ω'' | ctHoldingTime ω'' [] = r - a} := h
          simp [hm, hm']
      rw [hind, lintegral_indicator_const
        (measurableSet_eq_fun (measurable_ctHoldingTime []) measurable_const), one_mul]
      have hmp := measurePreserving_tau_nil hb hd ν
      have hsub : {ω' : List ℕ → ℝ × Bool × ℕ | ctHoldingTime ω' [] = r - a} ⊆
          (fun ω' ↦ (ω' []).1) ⁻¹' (Iic 0 ∪ {r - a}) := fun ω' hω' ↦ by
        simp only [Set.mem_ofPred_eq, ctHoldingTime_def] at hω'
        rcases le_or_gt ((ω' []).1) 0 with hle | hgt
        · exact Or.inl hle
        · exact Or.inr (by rwa [max_eq_right hgt.le] at hω')
      refine measure_mono_null hsub ?_
      rw [hmp.measure_preimage
        (measurableSet_Iic.union (measurableSet_singleton _)).nullMeasurableSet, expMeasure]
      refine measure_union_null ?_ (measure_singleton _)
      exact measure_mono_null (s := Iic (0 : ℝ)) (t := {x | ¬ 0 < x})
        (fun x (hx : x ∈ Iic (0 : ℝ)) ↦
          Set.mem_ofPred_eq.mpr (not_lt.mpr (Set.mem_Iic.mp hx)))
        (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure 1 (b + d)))
    simp [hinner]
  · exact measure_mono_null (fun ω hω ↦ hbin (lt_two_of_ctBinaryAlive hω.1)) measure_empty

private lemma continuousOn_integral_pow_ctPopSize {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ContinuousOn (fun t : ℝ ↦ ∫ ω, s ^ ctPopSize ω t ∂ctBinaryTreeMeasure b d ν) (Ici 0) := by
  let P := ctBinaryTreeMeasure b d ν
  have habs : |s| ≤ 1 := abs_le.mpr hs
  intro t₀ (ht₀ : 0 ≤ t₀)
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun t ↦ (Continuous.measurable (by fun_prop)
      |>.comp (measurable_ctPopSize t)).aestronglyMeasurable)
    ⟨1, Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg s) habs⟩ ?_
  have hae_birth : ∀ᵐ ω ∂P, ∀ u : List ℕ, u ≠ [] →
      ctBinaryAlive ω u = true → ctBirthTime ω u ≠ t₀ := by
    rw [ae_all_iff]; intro u
    by_cases hne : u = []
    · simp [hne]
    · filter_upwards [compl_mem_ae_iff.mpr (measure_ctBirthTime_eq_zero hb hd ν hne t₀)]
        with ω hω _ ha hc
      exact hω ⟨ha, hc⟩
  have hae_death : ∀ᵐ ω ∂P, ∀ u : List ℕ,
      ctBinaryAlive ω u = true → ctBirthTime ω u + ctHoldingTime ω u ≠ t₀ := by
    rw [ae_all_iff]; intro u
    filter_upwards [compl_mem_ae_iff.mpr (measure_ctDeathTime_eq_zero hb hd ν u t₀)]
      with ω hω ha hc
    exact hω ⟨ha, hc⟩
  filter_upwards [ae_finite_ctBornSet hb hd ν (t₀ + 1), hae_birth, hae_death]
    with ω hfin hbirth hdeath
  refine tendsto_const_nhds.congr' ?_
  let B := hfin.toFinset
  let fb : List ℕ → ℝ := fun u ↦ if ctBirthTime ω u = t₀ then 1 else |ctBirthTime ω u - t₀|
  let fd : List ℕ → ℝ := fun u ↦ |ctBirthTime ω u + ctHoldingTime ω u - t₀|
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (B.image fb ∪ B.image fd)
  have hpos_gaps : ∀ δ ∈ gaps, 0 < δ := fun δ hδ ↦ by
    rcases Finset.mem_insert.mp hδ with rfl | hmem
    · norm_num
    · rcases Finset.mem_union.mp hmem with hm1 | hm2
      · rcases Finset.mem_image.mp hm1 with ⟨u, _, rfl⟩
        dsimp [fb]; split_ifs with heq
        · norm_num
        · exact abs_pos.mpr (sub_ne_zero.mpr heq)
      · rcases Finset.mem_image.mp hm2 with ⟨u, huB, rfl⟩
        exact abs_pos.mpr
          (sub_ne_zero.mpr (hdeath u (mem_ctBornSet_iff.mp (hfin.mem_toFinset.mp huB)).1))
  let δ₀ : ℝ := gaps.min' (Finset.insert_nonempty _ _)
  have hδ₀_pos : 0 < δ₀ := hpos_gaps δ₀ (Finset.min'_mem _ _)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := Finset.min'_le _ (1 / 2) (Finset.mem_insert_self _ _)
  rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ₀, hδ₀_pos, fun t ht_dist (ht_nonneg : 0 ≤ t) ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist
  have hsub_B : ∀ {r : ℝ}, r ≤ t₀ + 1 / 2 → ctAliveSet ω r ⊆ (B : Set (List ℕ)) :=
    fun {r} hr u hu ↦ by
      dsimp [B]
      rw [Finset.mem_coe, hfin.mem_toFinset, mem_ctBornSet_iff]
      rcases ctAliveAt_iff.mp (mem_ctAliveSet_iff.mp hu) with ⟨halive, hbirth_le, _⟩
      exact ⟨halive, hbirth_le.trans (by linarith)⟩
  have hsame : ctAliveSet ω t = ctAliveSet ω t₀ := by
    ext u
    have ht_le : t ≤ t₀ + 1 / 2 := by linarith [(abs_lt.mp ht_dist).2]
    by_cases huB : u ∈ B
    · rcases mem_ctBornSet_iff.mp (hfin.mem_toFinset.mp huB) with ⟨halive, _⟩
      have hd_gap : δ₀ ≤ fd u := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem fd huB)))
      have hb_iff : ctBirthTime ω u ≤ t ↔ ctBirthTime ω u ≤ t₀ := by
        by_cases hnil : u = []
        · subst hnil; simp [ht_nonneg, ht₀]
        · have hne_b : ctBirthTime ω u ≠ t₀ := hbirth u hnil halive
          have hb_gap : δ₀ ≤ |ctBirthTime ω u - t₀| := by
            have hm := Finset.min'_le gaps (fb u) (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_image_of_mem fb huB)))
            simpa only [fb, hne_b, ↓reduceIte] using hm
          rcases lt_or_gt_of_ne hne_b with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt)] at hb_gap
            exact ⟨fun _ ↦ hlt.le, fun _ ↦ by linarith [(abs_lt.mp ht_dist).1]⟩
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hb_gap
            exact ⟨fun h ↦ by linarith [(abs_lt.mp ht_dist).2], fun h ↦ by linarith⟩
      have hd_iff : t < ctBirthTime ω u + ctHoldingTime ω u ↔
          t₀ < ctBirthTime ω u + ctHoldingTime ω u := by
        rcases lt_or_gt_of_ne (hdeath u halive) with hlt | hgt
        · dsimp [fd] at hd_gap
          rw [abs_of_neg (sub_neg.mpr hlt)] at hd_gap
          exact ⟨fun h ↦ by linarith [(abs_lt.mp ht_dist).1], fun h ↦ by linarith⟩
        · dsimp [fd] at hd_gap
          rw [abs_of_pos (sub_pos.mpr hgt)] at hd_gap
          exact ⟨fun _ ↦ hgt, fun _ ↦ by linarith [(abs_lt.mp ht_dist).2]⟩
      simp [mem_ctAliveSet_iff, ctAliveAt_iff, halive, hb_iff, hd_iff]
    · exact ⟨fun h ↦ (huB (hsub_B ht_le h)).elim, fun h ↦ (huB (hsub_B (by linarith) h)).elim⟩
  simp [ctPopSize_def, hsame]

private lemma abs_integral_pow_ctPopSize_le_one {b d : ℝ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {s : ℝ} (hs : |s| ≤ 1) (r : ℝ) :
    |∫ ω, s ^ ctPopSize ω r ∂ctBinaryTreeMeasure b d ν| ≤ 1 := by
  have hint := norm_integral_le_of_norm_le_const (μ := ctBinaryTreeMeasure b d ν)
    (f := fun ω ↦ s ^ ctPopSize ω r) (C := 1) (Eventually.of_forall fun ω ↦ by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg s) hs)
  rw [← Real.norm_eq_abs]
  exact hint.trans_eq (by simp)

private lemma measurable_uncurry_ctPopSize :
    Measurable fun p : ℝ × (List ℕ → ℝ × Bool × ℕ) ↦ ctPopSize p.2 p.1 := by
  have heq : (fun p : ℝ × (List ℕ → ℝ × Bool × ℕ) ↦ ctPopSize p.2 p.1) =
      fun p ↦ {u : List ℕ | ctAliveAt p.2 p.1 u}.ncard := by
    ext p; rw [ctPopSize_def, ctAliveSet_def]
  rw [heq]
  refine measurable_ncard_of_measurablePred
    (Ω := ℝ × (List ℕ → ℝ × Bool × ℕ)) (Q := fun p u ↦ ctAliveAt p.2 p.1 u) fun u ↦ ?_
  simp only [ctAliveAt_iff, Set.ofPred_and]
  exact (((measurable_ctBinaryAlive u).comp measurable_snd) (measurableSet_singleton true)).inter
    ((measurableSet_le ((measurable_ctBirthTime u).comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst
        (((measurable_ctBirthTime u).add (measurable_ctHoldingTime u)).comp measurable_snd)))

private lemma bellmanHarris_integral_eq {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((b + d) * t) * (∫ ω, s ^ ctPopSize ω t ∂ctBinaryTreeMeasure b d ν) =
      s + ∫ v in (0 : ℝ)..t,
        Real.exp ((b + d) * v) *
          (d + b * (∫ ω, s ^ ctPopSize ω v ∂ctBinaryTreeMeasure b d ν) ^ 2) := by
  let P := ctBinaryTreeMeasure b d ν
  let G : ℝ → ℝ := fun r ↦ ∫ ω, s ^ ctPopSize ω r ∂P
  have habs : |s| ≤ 1 := abs_le.mpr hs
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_integral_pow_ctPopSize hb hd ν hs
  have hbd : 0 < b + d := by linarith
  have := isProbabilityMeasure_expMeasure hbd
  let Φ : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) → ℝ :=
    fun q ↦ if t < max 0 q.1.1 then s
      else if q.1.2.1 = true then
        s ^ ctPopSize q.2.1 (t - max 0 q.1.1) * s ^ ctPopSize q.2.2 (t - max 0 q.1.1)
      else 1
  have hΦ_meas : Measurable Φ := by
    have hm_pow : ∀ (proj : ((List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ)) →
        (List ℕ → ℝ × Bool × ℕ)), Measurable proj →
        Measurable fun q : (ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) × (List ℕ → ℝ × Bool × ℕ) ↦
          s ^ ctPopSize (proj q.2) (t - max 0 q.1.1) := fun proj hproj ↦
      (Continuous.measurable (by fun_prop)).comp (measurable_uncurry_ctPopSize.comp
        ((measurable_const.sub (measurable_const.max (measurable_fst.comp measurable_fst))).prodMk
          (hproj.comp measurable_snd)))
    refine Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.max (measurable_fst.comp measurable_fst))) measurable_const ?_
    exact Measurable.ite (measurableSet_eq_fun
      (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_const)
      ((hm_pow Prod.fst measurable_fst).mul (hm_pow Prod.snd measurable_snd)) measurable_const
  have hae_decomp : (fun ω ↦ s ^ ctPopSize ω t) =ᵐ[P]
      fun ω ↦ Φ (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) := by
    filter_upwards [ae_finite_ctBornSet hb hd ν t] with ω hfin
    dsimp [Φ]
    rw [← ctHoldingTime_def]
    by_cases hlt : t < ctHoldingTime ω []
    · simp only [hlt, ↓reduceIte]
      have heq_alive : ctAliveSet ω t = {[]} := by
        ext u; cases u with
        | nil => simp [mem_ctAliveSet_iff, ht, hlt]
        | cons i w =>
          simp only [mem_ctAliveSet_iff, ctAliveAt_iff, mem_singleton_iff,
            reduceCtorEq, iff_false, not_and]
          intro _ hle _
          linarith [ctBirthTime_cons ω i w, ctBirthTime_nonneg (ctBinaryShift [i] ω) w]
      simp [ctPopSize_def, heq_alive]
    · simp only [hlt, ↓reduceIte]
      have hge : ctHoldingTime ω [] ≤ t := not_lt.mp hlt
      by_cases hξ : (ω []).2.1 = true
      · simp only [hξ, ↓reduceIte]
        let S₀ := (0 :: ·) '' ctAliveSet (ctBinaryShift [0] ω) (t - ctHoldingTime ω [])
        let S₁ := (1 :: ·) '' ctAliveSet (ctBinaryShift [1] ω) (t - ctHoldingTime ω [])
        have hunion : ctAliveSet ω t = S₀ ∪ S₁ := by
          ext u; cases u with
          | nil =>
            simp only [mem_ctAliveSet_iff, ctAliveAt_nil, S₀, S₁, mem_union, mem_image,
              reduceCtorEq, and_false, exists_false, or_self, iff_false, not_and]
            intro _; exact not_lt_of_ge hge
          | cons i w =>
            simp only [mem_ctAliveSet_iff, ctAliveAt_cons, hξ, true_and, S₀, S₁, mem_union,
              mem_image, List.cons.injEq]
            constructor
            · rintro ⟨hi, hw⟩
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
              · exact Or.inl ⟨w, hw, rfl, rfl⟩
              · exact Or.inr ⟨w, hw, rfl, rfl⟩
            · rintro (⟨w', hw', rfl, rfl⟩ | ⟨w', hw', rfl, rfl⟩)
              · exact ⟨by omega, hw'⟩
              · exact ⟨by omega, hw'⟩
        have hfin_alive : (ctAliveSet ω t).Finite := hfin.subset (ctAliveSet_subset_ctBornSet ω t)
        have hfin₀ : S₀.Finite := hfin_alive.subset (hunion ▸ subset_union_left)
        have hfin₁ : S₁.Finite := hfin_alive.subset (hunion ▸ subset_union_right)
        have hdisj : Disjoint S₀ S₁ := disjoint_left.mpr fun u h0 h1 ↦ by
          rcases h0 with ⟨_, _, rfl⟩; rcases h1 with ⟨_, _, heq⟩; cases heq
        rw [ctPopSize_def, hunion, Set.ncard_union_eq hdisj hfin₀ hfin₁,
          Set.ncard_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2,
          Set.ncard_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2,
          ← ctPopSize_def, ← ctPopSize_def, pow_add]
      · simp only [hξ]
        have heq_empty : ctAliveSet ω t = ∅ := by
          ext u; cases u with
          | nil =>
            simp only [mem_ctAliveSet_iff, ctAliveAt_nil, mem_empty_iff_false, iff_false, not_and]
            intro _; exact not_lt_of_ge hge
          | cons i w => simp [mem_ctAliveSet_iff, hξ]
        simp [ctPopSize_def, heq_empty]
  have hm_triple : Measurable fun ω : List ℕ → ℝ × Bool × ℕ ↦
      (ω [], ctBinaryShift [0] ω, ctBinaryShift [1] ω) :=
    (measurable_pi_apply []).prodMk
      ((measurable_ctBinaryShift [0]).prodMk (measurable_ctBinaryShift [1]))
  have hΦ_bdd : ∀ q, ‖Φ q‖ ≤ 1 := fun q ↦ by
    have hle : |Φ q| ≤ 1 := by
      dsimp [Φ]
      split_ifs
      · exact habs
      · rw [abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul (pow_le_one₀ (abs_nonneg s) habs) (pow_le_one₀ (abs_nonneg s) habs)
          (pow_nonneg (abs_nonneg s) _) zero_le_one).trans_eq (one_mul 1)
      · norm_num
    exact (Real.norm_eq_abs _).trans_le hle
  let p_b : unitInterval :=
    ⟨b / (b + d), Set.mem_Icc.mpr ⟨div_nonneg hb.le hbd.le, (div_le_one hbd).mpr (by linarith)⟩⟩
  let μ_root := (expMeasure (b + d)).prod ((bernoulliMeasure true false p_b).prod ν)
  have hG_eq : G t = ∫ q, Φ q ∂μ_root.prod (P.prod P) := by
    dsimp [G]
    rw [integral_congr_ae hae_decomp,
      ← integral_map hm_triple.aemeasurable hΦ_meas.aestronglyMeasurable,
      ctBinaryTreeMeasure_map_root_children hb hd ν]
  have hint_Φ : Integrable Φ (μ_root.prod (P.prod P)) :=
    (integrable_const (1 : ℝ)).mono' hΦ_meas.aestronglyMeasurable (Eventually.of_forall hΦ_bdd)
  change Real.exp ((b + d) * t) * G t = _
  rw [hG_eq, integral_prod Φ hint_Φ]
  have hinner_children : ∀ x : ℝ × Bool × ℕ,
      (∫ y, Φ (x, y) ∂P.prod P) =
        if t < max 0 x.1 then s else if x.2.1 = true then G (t - max 0 x.1) ^ 2 else 1 :=
    fun x ↦ by
      by_cases hlt : t < max 0 x.1
      · dsimp [Φ]
        simp only [hlt, ↓reduceIte, integral_const, probReal_univ, one_smul]
      · by_cases hξ : x.2.1 = true
        · simp only [Φ, hlt, ↓reduceIte, hξ]
          rw [integral_prod_mul (f := fun ω₀ : List ℕ → ℝ × Bool × ℕ ↦
              s ^ ctPopSize ω₀ (t - max 0 x.1))
            (g := fun ω₁ : List ℕ → ℝ × Bool × ℕ ↦
              s ^ ctPopSize ω₁ (t - max 0 x.1)), sq]
        · dsimp [Φ]
          simp only [hlt, hξ, Bool.false_eq_true, ↓reduceIte, integral_const, probReal_univ,
            one_smul]
  simp_rw [hinner_children]
  let ψ : ℝ × Bool × ℕ → ℝ := fun x ↦
    if t < max 0 x.1 then s else if x.2.1 = true then G (t - max 0 x.1) ^ 2 else 1
  have hint_ψ : Integrable ψ μ_root := by
    simpa [ψ, hinner_children] using hint_Φ.integral_prod_left
  change Real.exp ((b + d) * t) * ∫ x, ψ x ∂μ_root = _
  rw [integral_prod ψ hint_ψ]
  have hinner_ber : ∀ τ : ℝ,
      (∫ y : Bool × ℕ, ψ (τ, y) ∂(bernoulliMeasure true false p_b).prod ν) =
        if t < max 0 τ then s else (d + b * G (t - max 0 τ) ^ 2) / (b + d) := fun τ ↦ by
    by_cases hlt : t < max 0 τ
    · dsimp [ψ]
      simp only [hlt, ↓reduceIte, integral_const, probReal_univ, one_smul]
    · have hint_ber : Integrable (fun y : Bool × ℕ ↦ ψ (τ, y))
          ((bernoulliMeasure true false p_b).prod ν) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
        · have heq_y : (fun y : Bool × ℕ ↦ ψ (τ, y)) =
              fun y : Bool × ℕ ↦ if y.1 = true then G (t - max 0 τ) ^ 2 else 1 :=
            funext fun y ↦ by dsimp [ψ]; simp only [hlt, ↓reduceIte]
          rw [heq_y]
          exact (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
            measurable_const measurable_const).aestronglyMeasurable
        · have hle : |ψ (τ, y)| ≤ 1 := by
            dsimp [ψ]; simp only [hlt, ↓reduceIte]; split_ifs
            · rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) (abs_integral_pow_ctPopSize_le_one ν habs _)
            · norm_num
          exact (Real.norm_eq_abs _).trans_le hle
      simp only [hlt, ↓reduceIte]
      rw [integral_prod _ hint_ber]
      simp only [ψ, hlt, ↓reduceIte, integral_const, probReal_univ, one_smul]
      rw [integral_bernoulliMeasure true false p_b]
      simp only [p_b, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one]
      have hbd_ne : b + d ≠ 0 := hbd.ne'
      field_simp; ring
  simp_rw [hinner_ber]
  rw [expMeasure, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one hbd]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
    smul_eq_mul]
  let f_tot : ℝ → ℝ := fun τ ↦
    (b + d) * Real.exp (-((b + d) * τ)) *
      if t < max 0 τ then s else (d + b * G (t - max 0 τ) ^ 2) / (b + d)
  have hf_int : IntegrableOn f_tot (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 hbd).const_mul ((b + d) * 1)).mono' ?_ ?_
    · have hm_G_on : Measurable fun τ : ℝ ↦
          if t < max 0 τ then s else (d + b * G (t - max 0 τ) ^ 2) / (b + d) := by
        have hcont_branch : Continuous fun τ : ℝ ↦
            (d + b * G (max 0 (t - max 0 τ)) ^ 2) / (b + d) :=
          ((continuous_const.add (continuous_const.mul
            ((hG_cont.comp_continuous (continuous_const.max
              (continuous_const.sub (continuous_const.max continuous_id)))
              fun _ ↦ le_max_left _ _).pow 2))).div_const _)
        have hEq_G : (fun τ : ℝ ↦ if t < max 0 τ then s
            else (d + b * G (max 0 (t - max 0 τ)) ^ 2) / (b + d)) =
            fun τ : ℝ ↦
              if t < max 0 τ then s else (d + b * G (t - max 0 τ) ^ 2) / (b + d) := by
          ext τ
          by_cases hlt : t < max 0 τ
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte, max_eq_right (sub_nonneg.mpr (not_lt.mp hlt))]
        rw [← hEq_G]
        exact Measurable.ite (measurableSet_lt measurable_const
          (measurable_const.max measurable_id)) measurable_const hcont_branch.measurable
      exact ((Continuous.measurable (by fun_prop)).mul hm_G_on).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have hle : |f_tot τ| ≤ (b + d) * 1 * Real.exp (-(b + d) * τ) := by
        dsimp [f_tot]
        rw [abs_mul, abs_of_nonneg (by positivity), neg_mul_eq_neg_mul]
        refine (mul_le_mul_of_nonneg_left (c := 1) ?_ (by positivity)).trans_eq (by ring)
        split_ifs with hlt
        · exact habs
        · have hG_le : |G (t - max 0 τ)| ≤ 1 := abs_integral_pow_ctPopSize_le_one ν habs _
          have hsq : G (t - max 0 τ) ^ 2 ≤ 1 := by
            nlinarith [(abs_le.mp hG_le).1, (abs_le.mp hG_le).2]
          rw [abs_of_nonneg (div_nonneg (by positivity) hbd.le)]
          exact (div_le_one hbd).mpr (by nlinarith)
      exact (Real.norm_eq_abs _).trans_le hle
  have hsplit : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht).symm
  change Real.exp ((b + d) * t) * ∫ τ in Ioi (0 : ℝ), f_tot τ = _
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi ht)), mul_add]
  have htail : ∫ τ in Ioi t, f_tot τ = s * Real.exp (-((b + d) * t)) := by
    have hcongr_tail : EqOn f_tot (fun τ ↦ ((b + d) * s) * Real.exp (-(b + d) * τ)) (Ioi t) :=
      fun τ (hτ : t < τ) ↦ by
        have hτ0 : 0 ≤ τ := ht.trans hτ.le
        simp only [f_tot, max_eq_right hτ0, hτ, ↓reduceIte]
        ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_tail, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hbd) t]
    field_simp [hbd.ne']
  have hbody : ∫ τ in Ioc (0 : ℝ) t, f_tot τ =
      Real.exp (-((b + d) * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp ((b + d) * v) * (d + b * G v ^ 2) := by
    have hcongr_body : EqOn f_tot
        (fun τ ↦ Real.exp (-((b + d) * τ)) * (d + b * G (t - τ) ^ 2)) (Ioc 0 t) :=
      fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := hτ.1.le
        have hnot : ¬ (t < τ) := not_lt.mpr hτ.2
        simp only [f_tot, max_eq_right hτ0, hnot, ↓reduceIte]
        field_simp [hbd.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_body,
      ← intervalIntegral.integral_of_le ht]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun v ↦ Real.exp (-((b + d) * (t - v))) * (d + b * G v ^ 2)) t (a := 0) (b := t)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [htail, hbody]
  have hexp_cancel : Real.exp ((b + d) * t) * Real.exp (-((b + d) * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (s + ∫ v in (0 : ℝ)..t, Real.exp ((b + d) * v) * (d + b * G v ^ 2)) *
    hexp_cancel

private lemma binaryGWDriftFactor_nonneg {lam beta r : ℝ} (hr : 0 ≤ r) :
    0 ≤ binaryGWDriftFactor lam beta r := by
  rw [binaryGWDriftFactor_def]
  split_ifs with h
  · exact hr
  · rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hlt | hgt
    · exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le hr)))
        hlt.le
    · exact div_nonneg
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hgt.le hr))) hgt.le

private lemma exp_eq_one_add_mul_binaryGWDriftFactor (lam beta r : ℝ) :
    Real.exp ((beta - lam) * r) = 1 + (beta - lam) * binaryGWDriftFactor lam beta r := by
  rw [binaryGWDriftFactor_def]
  split_ifs with h
  · simp [h]
  · have hne : beta - lam ≠ 0 := sub_ne_zero.mpr h
    field_simp; ring

private lemma binaryGWRiccatiPGF_denom_pos {b d r s : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hs : s ≤ 1) :
    0 < 1 + b * binaryGWDriftFactor d b r * (1 - s) := by
  have h1 : 0 ≤ binaryGWDriftFactor d b r := binaryGWDriftFactor_nonneg hr
  have h2 : 0 ≤ 1 - s := sub_nonneg.mpr hs
  positivity

private lemma binaryGWRiccatiPGF_mem_Icc {b d r s : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    binaryGWRiccatiPGF d b r s ∈ Icc (-1 : ℝ) 1 := by
  have hD : 0 < 1 + b * binaryGWDriftFactor d b r * (1 - s) :=
    binaryGWRiccatiPGF_denom_pos hb hr hs.2
  have hΦ : 0 ≤ binaryGWDriftFactor d b r := binaryGWDriftFactor_nonneg hr
  have hu0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rw [binaryGWRiccatiPGF_def]
  refine ⟨?_, sub_le_self 1 (div_nonneg (mul_nonneg (Real.exp_pos _).le hu0) hD.le)⟩
  have hle2 : Real.exp ((b - d) * r) * (1 - s) /
      (1 + b * binaryGWDriftFactor d b r * (1 - s)) ≤ 2 := by
    rw [div_le_iff₀ hD, exp_eq_one_add_mul_binaryGWDriftFactor]
    have hbd_prod : 0 ≤ (b + d) * (binaryGWDriftFactor d b r * (1 - s)) :=
      mul_nonneg (add_nonneg hb.le hd) (mul_nonneg hΦ hu0)
    nlinarith [hs.1, hbd_prod]
  linarith

/-- Closed-form Bellman–Harris Riccati generating function: for all $b > 0$, $d \ge 0$, $t \ge 0$,
and $s \in [-1, 1]$, $\mathbb{E}_{b, d, \nu}[s^{Z(t)}] = U_{d, b}(t, s)$. -/
theorem integral_pow_ctPopSize {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, s ^ ctPopSize ω t ∂ctBinaryTreeMeasure b d ν = binaryGWRiccatiPGF d b t s := by
  let P := ctBinaryTreeMeasure b d ν
  let G : ℝ → ℝ := fun r ↦ ∫ ω, s ^ ctPopSize ω r ∂P
  have habs : |s| ≤ 1 := abs_le.mpr hs
  have hG0 : G 0 = s := by
    have hbh := bellmanHarris_integral_eq hb hd ν hs le_rfl
    simpa [G] using hbh
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [G] using hG0
  · have hG_cont : ContinuousOn G (Ici 0) := continuousOn_integral_pow_ctPopSize hb hd ν hs
    let h_ext : ℝ → ℝ := fun u ↦
      Real.exp ((b + d) * max 0 u) * (d + b * G (max 0 u) ^ 2)
    have hh_cont : Continuous h_ext :=
      (Continuous.rexp (continuous_const.mul (continuous_const.max continuous_id))).mul
        (continuous_const.add (continuous_const.mul
          ((hG_cont.comp_continuous (continuous_const.max continuous_id)
            fun _ ↦ le_max_left _ _).pow 2)))
    let vec : ℝ → ℝ → ℝ := fun _ x ↦ b * x ^ 2 - (b + d) * x + d
    have hG_deriv : ∀ r ∈ Ico (0 : ℝ) t, HasDerivWithinAt G (vec r (G r)) (Ici r) r := by
      intro r hr
      have hd_int : HasDerivAt (fun x ↦ s + ∫ u in (0 : ℝ)..x, h_ext u) (h_ext r) r := by
        simpa using (intervalIntegral.integral_hasDerivAt_right
          (hh_cont.intervalIntegrable 0 r) (hh_cont.stronglyMeasurableAtFilter _ _)
          hh_cont.continuousAt).const_add s
      have hd_exp : HasDerivAt (fun x ↦ Real.exp (-((b + d) * x)))
          (-(b + d) * Real.exp (-((b + d) * r))) r :=
        (((hasDerivAt_id r).const_mul (b + d)).neg.exp).congr_deriv (by dsimp; ring)
      have hd_prod := (hd_exp.mul hd_int).hasDerivWithinAt (s := Ici r)
      have heq_on : EqOn
          (fun x ↦ Real.exp (-((b + d) * x)) * (s + ∫ u in (0 : ℝ)..x, h_ext u))
          G (Ici r) := fun x (hx : r ≤ x) ↦ by
        have hx0 : 0 ≤ x := hr.1.trans hx
        have hint_eq : ∫ u in (0 : ℝ)..x, h_ext u =
            ∫ u in (0 : ℝ)..x, Real.exp ((b + d) * u) * (d + b * G u ^ 2) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le hx0] at hu
            simp [h_ext, max_eq_right hu.1]
        dsimp only
        rw [hint_eq, ← bellmanHarris_integral_eq hb hd ν hs hx0, ← mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul]
      refine (hd_prod.congr (fun x hx ↦ (heq_on hx).symm)
        (heq_on (le_rfl : r ∈ Ici r)).symm).congr_deriv ?_
      have hbh_r := bellmanHarris_integral_eq hb hd ν hs hr.1
      have hint_r : ∫ u in (0 : ℝ)..r, h_ext u =
          Real.exp ((b + d) * r) * G r - s := by
        have hint_eq : ∫ u in (0 : ℝ)..r, h_ext u =
            ∫ u in (0 : ℝ)..r, Real.exp ((b + d) * u) * (d + b * G u ^ 2) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le hr.1] at hu
            simp [h_ext, max_eq_right hu.1]
        linarith
      have hexp_r : Real.exp (-((b + d) * r)) * Real.exp ((b + d) * r) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp [h_ext, vec]
      rw [max_eq_right hr.1, hint_r]
      linear_combination (b * G r ^ 2 - (b + d) * G r + d) * hexp_r
    let U : ℝ → ℝ := fun r ↦ binaryGWRiccatiPGF d b r s
    have hU_deriv : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt U (vec r (U r)) r := fun r hr ↦
      hasDerivAt_binaryGWRiccatiPGF (binaryGWRiccatiPGF_denom_pos hb hr.1 hs.2).ne'
    have hU_cont : ContinuousOn U (Icc 0 t) :=
      fun r hr ↦ (hU_deriv r hr).continuousAt.continuousWithinAt
    let K : NNReal := ⟨3 * b + d, by positivity⟩
    have hlip : ∀ r ∈ Ico (0 : ℝ) t, LipschitzOnWith K (vec r) (Icc (-1 : ℝ) 1) :=
      fun r _ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        have hdiff : vec r x - vec r y = (b * (x + y) - (b + d)) * (x - y) := by
          dsimp [vec]; ring
        rw [hdiff, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        change |b * (x + y) - (b + d)| ≤ 3 * b + d
        rw [abs_le]
        exact ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
    have hG_mem : ∀ r ∈ Ico (0 : ℝ) t, G r ∈ Icc (-1 : ℝ) 1 := fun r _ ↦
      abs_le.mp (abs_integral_pow_ctPopSize_le_one ν habs r)
    have hU_mem : ∀ r ∈ Ico (0 : ℝ) t, U r ∈ Icc (-1 : ℝ) 1 :=
      fun r hr ↦ binaryGWRiccatiPGF_mem_Icc hb hd hr.1 hs
    have hdist0 : dist (G 0) (U 0) ≤ 0 := by
      simp [U, hG0]
    have hgron := dist_le_of_trajectories_ODE_of_mem hlip
      (hG_cont.mono Icc_subset_Ici_self) hG_deriv hG_mem hU_cont
      (fun r hr ↦ (hU_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) hU_mem hdist0 t
      ⟨ht_pos.le, le_rfl⟩
    rw [zero_mul] at hgron
    exact dist_le_zero.mp hgron

/-- Harris's supercritical extinction probability at time $t \ge 0$ ($0 \le d < b$):
$\mathbb{Q}_{b, d, \nu}(Z(t) = 0) = \frac{d(e^{(b - d)t} - 1)}{b e^{(b - d)t} - d}$. -/
theorem ctBinaryTreeMeasure_real_ctPopSize_eq_zero {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    (ctBinaryTreeMeasure b d ν).real {ω | ctPopSize ω t = 0} =
      d * (Real.exp ((b - d) * t) - 1) / (b * Real.exp ((b - d) * t) - d) := by
  have hb : 0 < b := lt_of_le_of_lt hd hdb
  have hpgf := integral_pow_ctPopSize hb hd ν ht (s := 0) ⟨by norm_num, by norm_num⟩
  have hlhs : (∫ ω, (0 : ℝ) ^ ctPopSize ω t ∂ctBinaryTreeMeasure b d ν) =
      (ctBinaryTreeMeasure b d ν).real {ω | ctPopSize ω t = 0} := by
    have hind : (fun ω : List ℕ → ℝ × Bool × ℕ ↦ (0 : ℝ) ^ ctPopSize ω t) =
        {ω | ctPopSize ω t = 0}.indicator 1 := by
      ext ω; cases h : ctPopSize ω t <;> simp [h]
    rw [hind, integral_indicator_one
      (measurableSet_eq_fun (measurable_ctPopSize t) measurable_const)]
  rw [← hlhs, hpgf, binaryGWRiccatiPGF_def, binaryGWDriftFactor_def]
  simp only [hdb.ne', ↓reduceIte]
  have hlam : b - d ≠ 0 := (sub_pos.mpr hdb).ne'
  have hE : 1 ≤ Real.exp ((b - d) * t) :=
    Real.one_le_exp (mul_nonneg (sub_pos.mpr hdb).le ht)
  have hD : b * Real.exp ((b - d) * t) - d ≠ 0 := by nlinarith
  have hD' : 1 + b * ((Real.exp ((b - d) * t) - 1) / (b - d)) * (1 - 0) ≠ 0 := by
    have heq : 1 + b * ((Real.exp ((b - d) * t) - 1) / (b - d)) * (1 - 0) =
        (b * Real.exp ((b - d) * t) - d) / (b - d) := by field_simp; ring
    rw [heq]; exact div_ne_zero hD hlam
  field_simp; ring

/-- Harris's supercritical exact population transition law at time $t \ge 0$ ($0 \le d < b$,
$i \ge 1$):
$\mathbb{Q}_{b, d, \nu}(Z(t) = i) =
\frac{(b - d)^2 e^{-(b - d)t}(1 - e^{-(b - d)t})^{i - 1}}{b^2(1 - \frac{d}{b}e^{-(b - d)t})^{i +
1}}$. -/
theorem ctBinaryTreeMeasure_real_ctPopSize_eq {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    (ctBinaryTreeMeasure b d ν).real {ω | ctPopSize ω t = i} =
      (b - d) ^ 2 * Real.exp (-((b - d) * t)) * (1 - Real.exp (-((b - d) * t))) ^ (i - 1) /
        (b ^ 2 * (1 - (d / b) * Real.exp (-((b - d) * t))) ^ (i + 1)) := by
  have hb : 0 < b := lt_of_le_of_lt hd hdb
  have hlam : 0 < b - d := sub_pos.mpr hdb
  let P := ctBinaryTreeMeasure b d ν
  let μ_Z : Measure ℕ := P.map (fun ω ↦ ctPopSize ω t)
  have : IsProbabilityMeasure μ_Z :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ctPopSize t).aemeasurable).mpr inferInstance
  let E := Real.exp ((b - d) * t)
  let e_neg := Real.exp (-((b - d) * t))
  have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg hlam.le ht)
  have hEe : E * e_neg = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let D₀ := b * E - d
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; nlinarith
  let r := b * (E - 1) / D₀
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hE_ge)) hD₀_pos.le
  have hr_lt_one : r < 1 := (div_lt_one hD₀_pos).mpr (by dsimp [D₀]; linarith)
  let A := (b - d) ^ 2 * E / D₀ ^ 2
  let c : ℕ → ℝ := fun k ↦ if k = 0 then d * (E - 1) / D₀ else A * r ^ (k - 1)
  have hseries : ∀ z ∈ Ioo (-1 : ℝ) 1, HasSum (fun k : ℕ ↦ z ^ k * c k)
      (TauCeti.Probability.pgf id μ_Z z) := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have hrz_abs : |r * z| < 1 := by
      rw [abs_mul, abs_of_nonneg hr_nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg z) hr_lt_one.le).trans_lt hz_abs
    have hgeom : HasSum (fun j : ℕ ↦ A * z * (r * z) ^ j) (A * z * (1 - r * z)⁻¹) :=
      (hasSum_geometric_of_abs_lt_one hrz_abs).mul_left (A * z)
    have hsucc : HasSum (fun j : ℕ ↦ z ^ (j + 1) * c (j + 1)) (A * z * (1 - r * z)⁻¹) :=
      hgeom.congr_fun fun j ↦ by
        simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [mul_pow]; ring
    have hfull : HasSum (fun k : ℕ ↦ z ^ k * c k) (c 0 + A * z * (1 - r * z)⁻¹) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one] using hsucc
    have hpgf_z : TauCeti.Probability.pgf id μ_Z z = binaryGWRiccatiPGF d b t z := by
      rw [TauCeti.Probability.pgf_def, integral_map (measurable_ctPopSize t).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      exact integral_pow_ctPopSize hb hd ν ht ⟨hz.1.le, hz.2.le⟩
    have hD₀_ne : b * E - d ≠ 0 := hD₀_pos.ne'
    have hDrz : D₀ * (1 - r * z) = b * E - d - b * (E - 1) * z := by
      dsimp [r, D₀]; field_simp [hD₀_ne]
    have heq_pgf : c 0 + A * z * (1 - r * z)⁻¹ = binaryGWRiccatiPGF d b t z := by
      rw [binaryGWRiccatiPGF_def, binaryGWDriftFactor_def]
      simp only [hdb.ne', ↓reduceIte]
      have h1rz : 1 - r * z ≠ 0 := sub_ne_zero.mpr (fun hc ↦ (ne_of_lt (by
        calc r * z ≤ |r * z| := le_abs_self _
          _ < 1 := hrz_abs)) hc.symm)
      have hden_z : 1 + b * ((E - 1) / (b - d)) * (1 - z) = D₀ * (1 - r * z) / (b - d) := by
        rw [hDrz]; field_simp [hlam.ne']; ring
      change c 0 + A * z * (1 - r * z)⁻¹ =
        1 - E * (1 - z) / (1 + b * ((E - 1) / (b - d)) * (1 - z))
      rw [hden_z]
      have hc0 : c 0 = d * (E - 1) / D₀ := rfl
      have hr_def : r = b * (E - 1) / D₀ := rfl
      rw [hc0]
      dsimp [A]
      have h1zr : 1 - z * r ≠ 0 := by rw [mul_comm]; exact h1rz
      field_simp [hD₀_pos.ne', h1rz, h1zr, hlam.ne']
      rw [hr_def]
      field_simp [hD₀_pos.ne']
      dsimp [D₀]; ring
    rw [hpgf_z, ← heq_pgf]
    exact hfull
  have hfp₁ : HasFPowerSeriesAt (TauCeti.Probability.pgf id μ_Z)
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ μ_Z.real {k}) 0 :=
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf μ_Z).hasFPowerSeriesAt
  have hfp₂ : HasFPowerSeriesAt (TauCeti.Probability.pgf id μ_Z)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with z hz
    simpa [zero_add, smul_eq_mul] using hseries z hz
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff i)
    (HasFPowerSeriesAt.eq_formalMultilinearSeries hfp₁ hfp₂)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hμZ_i : P.real {ω | ctPopSize ω t = i} = μ_Z.real {i} := by
    rw [Measure.real, Measure.real, Measure.map_apply (measurable_ctPopSize t)
      (measurableSet_singleton i)]; rfl
  rw [hμZ_i, hcoeff]
  have hi_ne : i ≠ 0 := by omega
  simp only [c, hi_ne, ↓reduceIte]
  have he_ne : e_neg ≠ 0 := (Real.exp_pos _).ne'
  have hD₀_eq : D₀ * e_neg = b * (1 - (d / b) * e_neg) := by
    calc D₀ * e_neg = b * (E * e_neg) - d * e_neg := by dsimp [D₀]; ring
      _ = b * 1 - d * e_neg := by rw [hEe]
      _ = b * (1 - (d / b) * e_neg) := by field_simp [hb.ne']
  have h1de_pos : 0 < 1 - (d / b) * e_neg := by
    have := mul_pos hD₀_pos (Real.exp_pos (-((b - d) * t)))
    rw [hD₀_eq] at this
    exact pos_of_mul_pos_right this hb.le
  have hr_eq : r = (1 - e_neg) / (1 - (d / b) * e_neg) := by
    calc r = (b * (E - 1) * e_neg) / (D₀ * e_neg) := by
          dsimp [r]; field_simp [he_ne]
      _ = (b * (E * e_neg - e_neg)) / (b * (1 - (d / b) * e_neg)) := by rw [hD₀_eq]; ring_nf
      _ = (1 - e_neg) / (1 - (d / b) * e_neg) := by rw [hEe]; field_simp [hb.ne']
  have hA_eq : A = (b - d) ^ 2 * e_neg / (b ^ 2 * (1 - (d / b) * e_neg) ^ 2) := by
    calc A = (b - d) ^ 2 * (E * e_neg) * e_neg / (D₀ * e_neg) ^ 2 := by
          dsimp [A]; field_simp [he_ne]
      _ = (b - d) ^ 2 * e_neg / (b ^ 2 * (1 - (d / b) * e_neg) ^ 2) := by
          rw [hEe, hD₀_eq]; ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := Nat.exists_eq_succ_of_ne_zero hi_ne
  simp only [Nat.add_sub_cancel]
  rw [hA_eq, hr_eq, div_pow, div_mul_div_comm, mul_assoc (b ^ 2),
    ← pow_add (1 - (d / b) * e_neg) 2 m, show 2 + m = m + 1 + 1 by omega]

end ProbabilityTheory
