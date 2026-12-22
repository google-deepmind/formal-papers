module

public import PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Product KL Divergence Additivity and Stein-Regime Data-Processing Converse

Product Kullback–Leibler divergence additivity on i.i.d. block distributions and the operational
Stein-regime converse upper bound:

- `PaperLib.InformationTheory.klDiv_iidBlockPMF`: establishes
  $D(P^n \Vert Q^n) = n D(P \Vert Q)$ in $[0, \infty]$ for finite-alphabet joint PMFs.
- `PaperLib.InformationTheory.maxExponent_le_klDiv`: establishes the data-processing converse
  $E(R) \le D(P \Vert Q)$ for every communication rate $R \in \mathbb{R}$.

## Main declarations

- `PaperLib.InformationTheory.klDiv_iidBlockPMF`
- `PaperLib.InformationTheory.maxExponent_le_klDiv`

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

section ConverseAndProductKL

variable {X Y : Type*}

private lemma pmf_ac_iff_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support :=
  ⟨fun hac a ha ↦ (q.mem_support_iff a).2 fun hqa ↦ (p.mem_support_iff a).1 ha <| by
    have h0 := hac (by rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa])
    rwa [p.toMeasure_apply_singleton a (measurableSet_singleton a)] at h0,
   fun hsub ↦ pmf_absolutelyContinuous_of_support_subset fun a ha ↦
    (q.mem_support_iff a).1 (hsub ((p.mem_support_iff a).2 ha))⟩

private lemma klDiv_pmf_of_not_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : ¬ p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ∞ :=
  klDiv_of_not_ac fun hac ↦ hsub ((pmf_ac_iff_support_subset p q).1 hac)

private lemma iidBlockPMF_zero_eq {α β : Type*} (P Q : PMF (α × β)) :
    iidBlockPMF P 0 = iidBlockPMF Q 0 := by
  ext ⟨x, y⟩
  have hx : x = fun i : Fin 0 ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  have hy : y = fun i : Fin 0 ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  simp [hx, hy]

/-- Additivity of Kullback–Leibler divergence on i.i.d. product block distributions:
`klDiv (iidBlockPMF P n).toMeasure (iidBlockPMF Q n).toMeasure` equals
`(n : ℝ≥0∞) * klDiv P.toMeasure Q.toMeasure`. -/
theorem klDiv_iidBlockPMF [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (n : ℕ) :
    klDiv (iidBlockPMF P n).toMeasure (iidBlockPMF Q n).toMeasure =
      (n : ℝ≥0∞) * klDiv P.toMeasure Q.toMeasure := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  by_cases hsub : P.support ⊆ Q.support
  · induction n with
    | zero =>
      rw [iidBlockPMF_zero_eq P Q, klDiv_self, Nat.cast_zero, zero_mul]
    | succ m ih =>
      have hPQ_fn : ∀ k : ℕ, ∀ z : (Fin k → X) × (Fin k → Y),
          iidBlockPMF P k z ≠ 0 → iidBlockPMF Q k z ≠ 0 := fun k ⟨x, y⟩ hp ↦ by
        rw [iidBlockPMF_apply, Finset.prod_ne_zero_iff] at hp ⊢
        intro i hi
        exact (Q.mem_support_iff (x i, y i)).1
          (hsub ((P.mem_support_iff (x i, y i)).2 (hp i hi)))
      have hkl_m := klDiv_pmf_eq_ofReal_sum (hPQ_fn m)
      have hkl_s := klDiv_pmf_eq_ofReal_sum (hPQ_fn (m + 1))
      have hkl_1 := klDiv_pmf_eq_ofReal_sum
        (fun z hz ↦ (Q.mem_support_iff z).1 (hsub ((P.mem_support_iff z).2 hz)))
      have hnn_1 :
          0 ≤ ∑ z : X × Y, (P z).toReal * Real.log ((P z).toReal / (Q z).toReal) := by
        have := toReal_klDiv_pmf
          (fun z hz ↦ (Q.mem_support_iff z).1 (hsub ((P.mem_support_iff z).2 hz)))
        rw [hkl_1, ENNReal.toReal_ofReal_eq_iff] at this
        exact this
      have hnn_m : 0 ≤ ∑ z : (Fin m → X) × (Fin m → Y),
          (iidBlockPMF P m z).toReal *
            Real.log ((iidBlockPMF P m z).toReal / (iidBlockPMF Q m z).toReal) := by
        have := toReal_klDiv_pmf (hPQ_fn m)
        rw [hkl_m, ENNReal.toReal_ofReal_eq_iff] at this
        exact this
      have hstep : klDiv (iidBlockPMF P (m + 1)).toMeasure (iidBlockPMF Q (m + 1)).toMeasure =
          klDiv P.toMeasure Q.toMeasure +
            klDiv (iidBlockPMF P m).toMeasure (iidBlockPMF Q m).toMeasure := by
        rw [hkl_s, hkl_1, hkl_m, ← ENNReal.ofReal_add hnn_1 hnn_m]
        congr 1
        let e : (X × Y) × ((Fin m → X) × (Fin m → Y)) ≃
            (Fin (m + 1) → X) × (Fin (m + 1) → Y) :=
          { toFun := fun ⟨⟨x0, y0⟩, ⟨x', y'⟩⟩ ↦ (Fin.cons x0 x', Fin.cons y0 y')
            invFun := fun ⟨x, y⟩ ↦
              ((x 0, y 0), (fun i ↦ x i.succ, fun i ↦ y i.succ))
            left_inv := fun ⟨⟨x0, y0⟩, ⟨x', y'⟩⟩ ↦ by ext i <;> simp
            right_inv := fun ⟨x, y⟩ ↦ by
              ext i <;> refine Fin.cases rfl (fun _ ↦ rfl) i }
        rw [← e.sum_comp]
        have hterm : ∀ w : (X × Y) × ((Fin m → X) × (Fin m → Y)),
            (iidBlockPMF P (m + 1) (e w)).toReal *
                Real.log ((iidBlockPMF P (m + 1) (e w)).toReal /
                  (iidBlockPMF Q (m + 1) (e w)).toReal) =
              (iidBlockPMF P m w.2).toReal *
                  ((P w.1).toReal * Real.log ((P w.1).toReal / (Q w.1).toReal)) +
                (P w.1).toReal *
                  ((iidBlockPMF P m w.2).toReal *
                    Real.log ((iidBlockPMF P m w.2).toReal / (iidBlockPMF Q m w.2).toReal)) := by
          rintro ⟨⟨x0, y0⟩, ⟨x', y'⟩⟩
          have hp_fac : iidBlockPMF P (m + 1) (Fin.cons x0 x', Fin.cons y0 y') =
              P (x0, y0) * iidBlockPMF P m (x', y') := by
            rw [iidBlockPMF_apply, Fin.prod_univ_succ, iidBlockPMF_apply]; rfl
          have hq_fac : iidBlockPMF Q (m + 1) (Fin.cons x0 x', Fin.cons y0 y') =
              Q (x0, y0) * iidBlockPMF Q m (x', y') := by
            rw [iidBlockPMF_apply, Fin.prod_univ_succ, iidBlockPMF_apply]; rfl
          dsimp [e]
          rw [hp_fac, hq_fac, ENNReal.toReal_mul, ENNReal.toReal_mul]
          by_cases hp1 : P (x0, y0) = 0
          · simp [hp1]
          · by_cases hp2 : iidBlockPMF P m (x', y') = 0
            · simp [hp2]
            · have hq1 : Q (x0, y0) ≠ 0 :=
                (Q.mem_support_iff (x0, y0)).1 (hsub ((P.mem_support_iff (x0, y0)).2 hp1))
              have hq2 : iidBlockPMF Q m (x', y') ≠ 0 := hPQ_fn m (x', y') hp2
              have hp1_pos : (P (x0, y0)).toReal ≠ 0 :=
                (ENNReal.toReal_pos hp1 (P.apply_ne_top _)).ne'
              have hp2_pos : (iidBlockPMF P m (x', y')).toReal ≠ 0 :=
                (ENNReal.toReal_pos hp2 (PMF.apply_ne_top _ _)).ne'
              have hq1_pos : (Q (x0, y0)).toReal ≠ 0 :=
                (ENNReal.toReal_pos hq1 (Q.apply_ne_top _)).ne'
              have hq2_pos : (iidBlockPMF Q m (x', y')).toReal ≠ 0 :=
                (ENNReal.toReal_pos hq2 (PMF.apply_ne_top _ _)).ne'
              rw [show ((P (x0, y0)).toReal * (iidBlockPMF P m (x', y')).toReal) /
                  ((Q (x0, y0)).toReal * (iidBlockPMF Q m (x', y')).toReal) =
                  ((P (x0, y0)).toReal / (Q (x0, y0)).toReal) *
                    ((iidBlockPMF P m (x', y')).toReal / (iidBlockPMF Q m (x', y')).toReal) by
                  field_simp,
                Real.log_mul (div_ne_zero hp1_pos hq1_pos) (div_ne_zero hp2_pos hq2_pos)]
              ring
        simp_rw [hterm, Finset.sum_add_distrib, Fintype.sum_prod_type]
        have hsum1 :
            (∑ x : X × Y, ∑ y : (Fin m → X) × (Fin m → Y),
              (iidBlockPMF P m y).toReal *
                ((P x).toReal * Real.log ((P x).toReal / (Q x).toReal))) =
            ∑ x : X × Y, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_mul, (iidBlockPMF P m).sum_toReal_eq_one, one_mul]
        have hsum2 :
            (∑ x : X × Y, ∑ y : (Fin m → X) × (Fin m → Y),
              (P x).toReal * ((iidBlockPMF P m y).toReal *
                Real.log ((iidBlockPMF P m y).toReal / (iidBlockPMF Q m y).toReal))) =
            ∑ y : (Fin m → X) × (Fin m → Y), (iidBlockPMF P m y).toReal *
              Real.log ((iidBlockPMF P m y).toReal / (iidBlockPMF Q m y).toReal) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
        simp_rw [Fintype.sum_prod_type] at hsum1 hsum2
        rw [hsum1, hsum2]
      rw [hstep, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  · rw [klDiv_pmf_of_not_support hsub]
    rcases n with _ | m
    · rw [iidBlockPMF_zero_eq P Q, klDiv_self, Nat.cast_zero, zero_mul]
    · obtain ⟨⟨x0, y0⟩, hP0, hQ0⟩ := Set.not_subset.mp hsub
      rw [PMF.mem_support_iff] at hP0 hQ0
      push Not at hQ0
      have hnsub_m : ¬ (iidBlockPMF P (m + 1)).support ⊆ (iidBlockPMF Q (m + 1)).support := by
        intro hsub_m
        have hmem : (fun _ : Fin (m + 1) ↦ x0, fun _ : Fin (m + 1) ↦ y0) ∈
            (iidBlockPMF P (m + 1)).support := by
          rw [PMF.mem_support_iff, iidBlockPMF_apply]
          exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hP0
        have hq := ((iidBlockPMF Q (m + 1)).mem_support_iff _).1 (hsub_m hmem)
        rw [iidBlockPMF_apply, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) hQ0] at hq
        exact hq rfl
      rw [klDiv_pmf_of_not_support hnsub_m,
        ENNReal.mul_top (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

private lemma bool_pmf_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ x : Bool, ENNReal.ofReal (if x then a else b) = 1 := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma klDiv_bool_lower_bound {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {D : ℝ} (hD0 : 0 ≤ D) {n : ℕ} (hn : 0 < n)
    (hkl : klDiv
      ((PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - α else α))
        (bool_pmf_sum (by linarith) hα0 (by ring))).toMeasure)
      ((PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then β else 1 - β))
        (bool_pmf_sum hβ0 (by linarith) (by ring))).toMeasure) ≤
      ENNReal.ofReal ((n : ℝ) * D)) :
    negDivLog n β ≤ ENNReal.ofReal
      ((D + (Real.negMulLog α + Real.negMulLog (1 - α)) / (n : ℝ)) / (1 - α)) := by
  let pB : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - α else α))
      (bool_pmf_sum (by linarith) hα0 (by ring))
  let qB : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then β else 1 - β))
      (bool_pmf_sum hβ0 (by linarith) (by ring))
  have hp_true : pB true ≠ 0 := by simp [pB]; linarith
  have hq_true : qB true ≠ 0 := by
    by_contra hq0
    have hnsub : ¬ pB.support ⊆ qB.support := fun hsub ↦
      ((qB.mem_support_iff true).1 (hsub ((pB.mem_support_iff true).2 hp_true))) hq0
    have htop := klDiv_pmf_of_not_support hnsub
    change klDiv pB.toMeasure qB.toMeasure ≤ _ at hkl
    rw [htop, top_le_iff] at hkl
    exact ENNReal.ofReal_ne_top hkl
  have hβ_pos : 0 < β := by
    by_contra hle; push Not at hle
    have hβ0' : β = 0 := le_antisymm hle hβ0
    apply hq_true; simp [qB, hβ0']
  rcases hβ1.eq_or_lt with rfl | hβ_lt
  · rw [negDivLog_one]; exact bot_le
  · have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ_lt
    have h1mα_pos : 0 < 1 - α := by linarith
    have hsupp : ∀ b : Bool, pB b ≠ 0 → qB b ≠ 0 := by
      intro b _
      cases b
      · simp only [qB, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
        exact (ENNReal.ofReal_pos.mpr h1mβ_pos).ne'
      · exact hq_true
    have hreal : (klDiv pB.toMeasure qB.toMeasure).toReal ≤ (n : ℝ) * D := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
      rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hD0)] at this
    rw [toReal_klDiv_pmf hsupp, Fintype.sum_bool] at hreal
    have hp_t : (pB true).toReal = 1 - α := by simp [pB, ENNReal.toReal_ofReal h1mα_pos.le]
    have hp_f : (pB false).toReal = α := by simp [pB, ENNReal.toReal_ofReal hα0]
    have hq_t : (qB true).toReal = β := by simp [qB, ENNReal.toReal_ofReal hβ0]
    have hq_f : (qB false).toReal = 1 - β := by simp [qB, ENNReal.toReal_ofReal h1mβ_pos.le]
    rw [hp_t, hp_f, hq_t, hq_f] at hreal
    have hterm1 : (1 - α) * Real.log ((1 - α) / β) =
        -Real.negMulLog (1 - α) - (1 - α) * Real.log β := by
      rw [Real.log_div h1mα_pos.ne' hβ_pos.ne', Real.negMulLog]; ring
    have hterm2 : -Real.negMulLog α ≤ α * Real.log (α / (1 - β)) := by
      rcases hα0.eq_or_lt with rfl | hα_pos
      · simp
      · rw [Real.negMulLog, Real.log_div hα_pos.ne' h1mβ_pos.ne']
        have hlog_neg : Real.log (1 - β) ≤ 0 := Real.log_nonpos h1mβ_pos.le (by linarith)
        have hmul : α * Real.log (1 - β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hlog_neg
        linarith
    have hbound1 : -(1 - α) * Real.log β ≤
        (n : ℝ) * D + Real.negMulLog α + Real.negMulLog (1 - α) := by
      linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv_le : -Real.log β / (n : ℝ) ≤
        (D + (Real.negMulLog α + Real.negMulLog (1 - α)) / (n : ℝ)) / (1 - α) := by
      rw [le_div_iff₀ h1mα_pos, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have heq1 : (D + (Real.negMulLog α + Real.negMulLog (1 - α)) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * D + Real.negMulLog α + Real.negMulLog (1 - α) := by
        have := hn_pos.ne'; field_simp; ring
      have heq2 : -Real.log β * (1 - α) = -(1 - α) * Real.log β := by ring
      linarith
    rw [negDivLog_of_pos n hβ_pos]
    exact ENNReal.ofReal_le_ofReal hdiv_le

/-- **Data-processing converse**: for every communication rate `R`, the Stein-regime maximum
exponent never exceeds the single-letter Kullback–Leibler divergence $D(P \Vert Q)$. -/
theorem maxExponent_le_klDiv [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (R : ℝ) :
    maxExponent P Q R ≤ klDiv P.toMeasure Q.toMeasure := by
  by_cases htop : klDiv P.toMeasure Q.toMeasure = ∞
  · rw [htop]; exact le_top
  · refine sSup_le fun E ⟨_, S, _, h1, h2⟩ ↦ h2.trans ?_
    set D : ℝ := (klDiv P.toMeasure Q.toMeasure).toReal
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have hD_eq : klDiv P.toMeasure Q.toMeasure = ENNReal.ofReal D :=
      (ENNReal.ofReal_toReal htop).symm
    let U : ℕ → ℝ := fun n ↦
      (D + (Real.negMulLog (typeIErrorProb (iidBlockPMF P n) (S.scheme n)) +
        Real.negMulLog (1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n))) / (n : ℝ)) /
        (1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n))
    have hU_ev : ∀ᶠ n in Filter.atTop,
        negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)) ≤
          ENNReal.ofReal (U n) := by
      have h1_lt : ∀ᶠ n in Filter.atTop,
          typeIErrorProb (iidBlockPMF P n) (S.scheme n) < 1 / 2 :=
        h1.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [eventually_ge_atTop 1, h1_lt] with n hn hα_lt
      set α := typeIErrorProb (iidBlockPMF P n) (S.scheme n)
      set β := typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)
      let g : (Fin n → X) × (Fin n → Y) → Bool := fun z ↦
        (S.scheme n).decode ((S.scheme n).encode z.1) z.2
      have hg_meas : Measurable g := fun s _ ↦ (Set.toFinite _).measurableSet
      have hdpi :
          klDiv ((iidBlockPMF P n).toMeasure.map g) ((iidBlockPMF Q n).toMeasure.map g) ≤
            klDiv (iidBlockPMF P n).toMeasure (iidBlockPMF Q n).toMeasure :=
        klDiv_map_le (iidBlockPMF P n).toMeasure (iidBlockPMF Q n).toMeasure hg_meas
      rw [klDiv_iidBlockPMF, hD_eq, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hdpi
      have hmeas_top (μ : PMF ((Fin n → X) × (Fin n → Y)))
          (s : Set ((Fin n → X) × (Fin n → Y))) :
          μ.toMeasure s = (@PMF.toMeasure _ ⊤ μ) s :=
        (μ.toMeasure_apply (Set.toFinite s).measurableSet).trans
          (@PMF.toMeasure_apply _ ⊤ μ (s := s) trivial).symm
      have hα_real : α = (iidBlockPMF P n).toMeasure.real (rejectSet (S.scheme n)) := by
        dsimp only [α]
        rw [typeIErrorProb_def, Measure.real, Measure.real, hmeas_top]
      have h1mα_real : 1 - α = (iidBlockPMF P n).toMeasure.real (acceptSet (S.scheme n)) := by
        dsimp only [α]
        rw [one_sub_typeIErrorProb, typeIIErrorProb_def, Measure.real, Measure.real, hmeas_top]
      have hβ_real : β = (iidBlockPMF Q n).toMeasure.real (acceptSet (S.scheme n)) := by
        dsimp only [β]
        rw [typeIIErrorProb_def, Measure.real, Measure.real, hmeas_top]
      have h1mβ_real : 1 - β = (iidBlockPMF Q n).toMeasure.real (rejectSet (S.scheme n)) := by
        dsimp only [β]
        have h := one_sub_typeIErrorProb (iidBlockPMF Q n) (S.scheme n)
        rw [typeIErrorProb_def, typeIIErrorProb_def, Measure.real, Measure.real,
          ← hmeas_top, ← hmeas_top] at h
        rw [typeIIErrorProb_def, Measure.real, Measure.real, ← hmeas_top]
        linarith
      have hp_map : (iidBlockPMF P n).toMeasure.map g =
          (PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - α else α))
            (bool_pmf_sum (by linarith) (typeIErrorProb_nonneg _ _) (by ring))).toMeasure := by
        refine (PMF.toMeasure_map (p := iidBlockPMF P n) (f := g) hg_meas).trans
          (congrArg PMF.toMeasure (PMF.ext fun b ↦ ?_))
        rw [← PMF.toMeasure_apply_singleton ((iidBlockPMF P n).map g) b (measurableSet_singleton b),
          ← PMF.toMeasure_map (p := iidBlockPMF P n) (f := g) hg_meas,
          Measure.map_apply hg_meas (measurableSet_singleton b)]
        cases b
        · simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
          rw [hα_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          congr 1
        · simp only [PMF.ofFintype_apply, ↓reduceIte]
          rw [h1mα_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          congr 1
      have hq_map : (iidBlockPMF Q n).toMeasure.map g =
          (PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then β else 1 - β))
            (bool_pmf_sum (typeIIErrorProb_nonneg _ _)
              (by linarith [typeIIErrorProb_le_one (iidBlockPMF Q n) (S.scheme n)])
              (by ring))).toMeasure := by
        refine (PMF.toMeasure_map (p := iidBlockPMF Q n) (f := g) hg_meas).trans
          (congrArg PMF.toMeasure (PMF.ext fun b ↦ ?_))
        rw [← PMF.toMeasure_apply_singleton ((iidBlockPMF Q n).map g) b (measurableSet_singleton b),
          ← PMF.toMeasure_map (p := iidBlockPMF Q n) (f := g) hg_meas,
          Measure.map_apply hg_meas (measurableSet_singleton b)]
        cases b
        · simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
          rw [h1mβ_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          congr 1
        · simp only [PMF.ofFintype_apply, ↓reduceIte]
          rw [hβ_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          congr 1
      rw [hp_map, hq_map] at hdpi
      exact klDiv_bool_lower_bound (typeIErrorProb_nonneg _ _) hα_lt
        (typeIIErrorProb_nonneg _ _) (typeIIErrorProb_le_one _ _) hD0 hn hdpi
    have hU_lim : Filter.Tendsto (fun n ↦ ENNReal.ofReal (U n)) Filter.atTop
        (nhds (ENNReal.ofReal D)) := by
      have h_num1 : Filter.Tendsto
          (fun n ↦ Real.negMulLog (typeIErrorProb (iidBlockPMF P n) (S.scheme n)))
          Filter.atTop (nhds 0) :=
        Real.negMulLog_zero ▸ (Real.continuous_negMulLog.tendsto 0).comp h1
      have h_num2 : Filter.Tendsto
          (fun n ↦ Real.negMulLog (1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n)))
          Filter.atTop (nhds 0) :=
        Real.negMulLog_one ▸ (Real.continuous_negMulLog.tendsto 1).comp
          (by simpa using tendsto_const_nhds.sub h1)
      have h_div_n : Filter.Tendsto
          (fun n ↦ (Real.negMulLog (typeIErrorProb (iidBlockPMF P n) (S.scheme n)) +
            Real.negMulLog (1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n))) / (n : ℝ))
          Filter.atTop (nhds 0) := by
        simpa using (h_num1.add h_num2).div_atTop tendsto_natCast_atTop_atTop
      have h_den : Filter.Tendsto
          (fun n ↦ 1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub h1
      have hU_real : Filter.Tendsto U Filter.atTop (nhds D) := by
        have hlim : Filter.Tendsto
            (fun n ↦ (D + (Real.negMulLog (typeIErrorProb (iidBlockPMF P n) (S.scheme n)) +
              Real.negMulLog (1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n))) / (n : ℝ)) /
              (1 - typeIErrorProb (iidBlockPMF P n) (S.scheme n)))
            Filter.atTop (nhds ((D + 0) / 1)) :=
          (tendsto_const_nhds.add h_div_n).div h_den one_ne_zero
        simpa [U] using hlim
      exact (ENNReal.continuous_ofReal.tendsto D).comp hU_real
    rw [← hD_eq] at hU_lim
    exact (Filter.liminf_le_liminf hU_ev).trans_eq hU_lim.liminf_eq

end ConverseAndProductKL

end PaperLib.InformationTheory

end
