module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Loomis–Whitney and Multilinear Kakeya Inequalities

This module proves the Loomis–Whitney inequality and Guth's elementary induction-on-scales proof
of the multilinear Kakeya inequality with $S^\varepsilon$ loss on `EuclideanSpace ℝ (Fin d)` for
every dimension $d \ge 2$.

## Main declarations

- `MeasureTheory.loomisWhitney_pi`: Loomis–Whitney inequality on `Fin (n + 2) → ℝ` with sharp
  constant $1$.
- `MeasureTheory.axisTube`, `MeasureTheory.axisBox`, `MeasureTheory.multilinearKakeya_axis`:
  axis-aligned small-angle multilinear Kakeya inequality on `Fin (n + 2) → ℝ` via Guth's
  $L$-cube tiling and rescaling recursion.
- `MeasureTheory.euclidTube`, `MeasureTheory.dirMatrix`, `MeasureTheory.multilinearKakeya_euclid`,
  `MeasureTheory.multilinearKakeya_euclid_radius`: general $\nu$-transverse multilinear Kakeya
  inequality on `EuclideanSpace ℝ (Fin d)` for $d \ge 2$.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal BigOperators RealInnerProductSpace

section GeneralizedHolderAndLoomisWhitney

/-- Generalized Hölder inequality for a finite product of `m + 1` measurable `ℝ≥0∞`-valued
functions raised to `1 / (m + 1)`. -/
lemma lintegral_fin_prod_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ (m : ℕ) (f : Fin (m + 1) → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i : Fin (m + 1), (f i x) ^ (1 / ((m : ℝ) + 1)) ∂μ ≤
        ∏ i : Fin (m + 1), (∫⁻ x, f i x ∂μ) ^ (1 / ((m : ℝ) + 1))
  | 0, f, _ => by simp
  | m + 1, f, hf => by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    set p : ℝ := (m : ℝ) + 2
    set q : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      exact ⟨by linarith, by dsimp only [p, q]; field_simp; ring⟩
    set g₀ : α → ℝ≥0∞ := fun x ↦ (f 0 x) ^ (1 / p)
    set g₁ : α → ℝ≥0∞ := fun x ↦
      (∏ j : Fin (m + 1), (f j.succ x) ^ (1 / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / p)
    have hg₀ : Measurable g₀ := (hf 0).pow_const _
    have hg₁ : Measurable g₁ :=
      (Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).pow_const _).pow_const _
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = p := by push_cast; ring
    have hrewrite : ∀ x, ∏ i : Fin (m + 2), (f i x) ^ (1 / (((m + 1 : ℕ) : ℝ) + 1)) =
        g₀ x * g₁ x := by
      intro x
      dsimp only [g₀, g₁]
      rw [Fin.prod_univ_succ, hcast]
      congr 1
      rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1; field_simp
    simp_rw [hrewrite]
    calc ∫⁻ x, g₀ x * g₁ x ∂μ
        ≤ (∫⁻ x, g₀ x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g₁ x ^ q ∂μ) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg₀.aemeasurable hg₁.aemeasurable
      _ = (∫⁻ x, f 0 x ∂μ) ^ (1 / p) *
            (∫⁻ x, ∏ j : Fin (m + 1),
              (f j.succ x) ^ (1 / ((m : ℝ) + 1)) ∂μ) ^ (1 / q) := by
          congr 1
          · congr 1
            refine lintegral_congr fun x ↦ ?_
            dsimp only [g₀]
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hm2.ne', ENNReal.rpow_one]
          · congr 1
            refine lintegral_congr fun x ↦ ?_
            dsimp only [g₁]
            rw [← ENNReal.rpow_mul,
              show ((m : ℝ) + 1) / p * q = 1 by dsimp only [p, q]; field_simp,
              ENNReal.rpow_one]
      _ ≤ (∫⁻ x, f 0 x ∂μ) ^ (1 / p) *
            (∏ j : Fin (m + 1),
              (∫⁻ x, f j.succ x ∂μ) ^ (1 / ((m : ℝ) + 1))) ^ (1 / q) := by
          gcongr
          exact lintegral_fin_prod_rpow_le μ m (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
      _ = ∏ i : Fin (m + 2), (∫⁻ x, f i x ∂μ) ^ (1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
          symm
          rw [Fin.prod_univ_succ, hcast]
          congr 1
          symm
          rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← ENNReal.rpow_mul]; congr 1; dsimp only [p, q]; field_simp

private lemma removeNth_cons_succ {m : ℕ} (t : ℝ) (y : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    Fin.removeNth j.succ (Fin.cons (α := fun _ ↦ ℝ) t y) =
      Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth j y) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [Fin.removeNth]
  · intro i; simp [Fin.removeNth, Fin.succ_succAbove_succ]

private lemma measurable_removeNth {m : ℕ} (j : Fin (m + 1)) :
    Measurable (Fin.removeNth j : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (j.succAbove k)

private lemma measurable_cons {m : ℕ} :
    Measurable (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  Measurable.of_eval fun k ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) k

/-- **Loomis–Whitney inequality** on `Fin (n + 2) → ℝ` ($d = n + 2 \ge 2$) with sharp constant
$1$. -/
theorem loomisWhitney_pi : ∀ (n : ℕ) (f : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞),
    (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin (n + 2) → ℝ, ∏ j : Fin (n + 2),
          (f j (Fin.removeNth j x)) ^ (1 / ((n : ℝ) + 1)) ∂volume ≤
        ∏ j : Fin (n + 2),
          (∫⁻ y : Fin (n + 1) → ℝ, f j y ∂volume) ^ (1 / ((n : ℝ) + 1))
  | 0, f, hf => by
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
    have hmp1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm
    have hstep : ∫⁻ x : Fin (0 + 2) → ℝ,
          ∏ j : Fin (0 + 2), (f j (Fin.removeNth j x)) ^ (1 / (((0 : ℕ) : ℝ) + 1)) ∂volume =
        ∫⁻ p : ℝ × (Fin 1 → ℝ), f 0 p.2 * f 1 (fun _ ↦ p.1) ∂(volume.prod volume) := by
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm.measurableEmbedding]
      rw [Measure.volume_eq_prod]
      refine lintegral_congr fun p ↦ ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_one]
      simp only [Nat.cast_zero, zero_add, div_one, ENNReal.rpow_one,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine congrArg₂ (· * ·) (congrArg (f 0) ?_) (congrArg (f 1) ?_)
      · ext i; fin_cases i; simp [Fin.removeNth]
      · ext i; fin_cases i; simp [Fin.removeNth]
    have hmeas1 : Measurable (fun x : ℝ ↦ f 1 (fun _ : Fin 1 ↦ x)) :=
      (hf 1).comp (Measurable.of_eval fun _ ↦ measurable_id)
    rw [hstep,
      lintegral_prod (f := fun p : ℝ × (Fin 1 → ℝ) ↦ f 0 p.2 * f 1 (fun _ ↦ p.1))
        (((hf 0).comp measurable_snd).mul (hmeas1.comp measurable_fst)).aemeasurable]
    simp_rw [lintegral_mul_const _ (hf 0)]
    rw [lintegral_const_mul _ hmeas1, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [Nat.cast_zero, zero_add, div_one, ENNReal.rpow_one]
    have h1eq : ∫⁻ x : ℝ, f 1 (fun _ : Fin 1 ↦ x) ∂volume =
        ∫⁻ y : Fin 1 → ℝ, f 1 y ∂volume := by
      rw [← hmp1.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm.measurableEmbedding,
        Measure.volume_eq_prod,
        lintegral_prod
          (f := fun p : ℝ × (Fin 0 → ℝ) ↦
            f 1 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm p))
          ((hf 1).comp (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin 1 ↦ ℝ) 0).symm.measurable).aemeasurable]
      refine lintegral_congr fun t ↦ ?_
      have hconst : (fun u : Fin 0 → ℝ ↦
          f 1 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm (t, u))) =
          fun _ ↦ f 1 (fun _ ↦ t) := by
        ext u; congr 1; ext i; fin_cases i; simp
      have huniv0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by ext; simp,
          volume_pi_pi]
        simp
      rw [hconst, lintegral_const, huniv0, mul_one]
    rw [h1eq]
    exact le_rfl
  | n + 1, f, hf => by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    set p : ℝ := (n : ℝ) + 2
    set q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      exact ⟨by linarith, by dsimp only [p, q]; field_simp; ring⟩
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 3) ↦ ℝ) 0).symm
    have hmp' := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0).symm
    let F : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
      fun i u ↦ ∫⁻ t : ℝ, f i.succ (Fin.cons (α := fun _ ↦ ℝ) t u) ∂volume
    have hF_meas : ∀ i, Measurable (F i) := fun i ↦
      ((hf i.succ).comp
        (measurable_cons.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'
    have hF_int : ∀ i, ∫⁻ u : Fin (n + 1) → ℝ, F i u ∂volume =
        ∫⁻ y : Fin (n + 2) → ℝ, f i.succ y ∂volume := by
      intro i
      rw [← hmp'.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0).symm.measurableEmbedding,
        Measure.volume_eq_prod,
        lintegral_prod_symm
          (f := fun p : ℝ × (Fin (n + 1) → ℝ) ↦
            f i.succ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0).symm p))
          ((hf i.succ).comp (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 2) ↦ ℝ) 0).symm.measurable).aemeasurable]
      refine lintegral_congr fun u ↦ lintegral_congr fun t ↦ ?_
      congr 1; ext k; refine Fin.cases ?_ ?_ k <;> simp
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = p := by push_cast; ring
    have hsplit : ∫⁻ x : Fin (n + 3) → ℝ,
          ∏ j : Fin (n + 3),
            (f j (Fin.removeNth j x)) ^ (1 / (((n + 1 : ℕ) : ℝ) + 1)) ∂volume =
        ∫⁻ y : Fin (n + 2) → ℝ, (f 0 y) ^ (1 / p) *
          ∫⁻ t : ℝ, ∏ i : Fin (n + 2),
            (f i.succ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth i y))) ^ (1 / p)
              ∂volume ∂volume := by
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) ↦ ℝ) 0).symm.measurableEmbedding,
        Measure.volume_eq_prod]
      rw [lintegral_prod_symm]
      · refine lintegral_congr fun y ↦ ?_
        have hmt : Measurable (fun t : ℝ ↦
            ∏ i : Fin (n + 2),
              (f i.succ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth i y))) ^ (1 / p)) :=
          Finset.measurable_prod Finset.univ fun i _ ↦
            ((hf i.succ).comp
              (measurable_cons.comp (measurable_id.prodMk measurable_const))).pow_const _
        rw [← lintegral_const_mul _ hmt]
        refine lintegral_congr fun t ↦ ?_
        rw [Fin.prod_univ_succ, hcast]
        have hcons : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) ↦ ℝ) 0).symm (t, y) =
            Fin.cons (α := fun _ ↦ ℝ) t y := by
          ext k; refine Fin.cases ?_ ?_ k <;> simp
        rw [hcons]
        refine congrArg₂ (· * ·) (congrArg (fun u ↦ (f 0 u) ^ (1 / p)) (by ext k; simp)) ?_
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [removeNth_cons_succ]
      · refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).aemeasurable
        exact ((hf j).comp ((measurable_removeNth j).comp (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 3) ↦ ℝ) 0).symm.measurable)).pow_const _
    rw [hsplit]
    have hinner : ∀ y : Fin (n + 2) → ℝ,
        ∫⁻ t : ℝ, ∏ i : Fin (n + 2),
          (f i.succ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth i y))) ^ (1 / p) ∂volume ≤
          (∏ i : Fin (n + 2), (F i (Fin.removeNth i y)) ^ (1 / ((n : ℝ) + 1))) ^
            (((n : ℝ) + 1) / p) := by
      intro y
      have hhold := lintegral_fin_prod_rpow_le (volume : Measure ℝ) (n + 1)
        (fun i t ↦ f i.succ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth i y)))
        (fun i ↦ (hf i.succ).comp
          (measurable_cons.comp (measurable_id.prodMk measurable_const)))
      rw [hcast] at hhold
      refine hhold.trans_eq ?_
      rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1; field_simp
    have hmeas_rhs : Measurable (fun y : Fin (n + 2) → ℝ ↦
        (∏ i : Fin (n + 2), (F i (Fin.removeNth i y)) ^ (1 / ((n : ℝ) + 1))) ^
          (((n : ℝ) + 1) / p)) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        ((hF_meas i).comp (measurable_removeNth i)).pow_const _).pow_const _
    calc ∫⁻ y : Fin (n + 2) → ℝ, (f 0 y) ^ (1 / p) *
            ∫⁻ t : ℝ, ∏ i : Fin (n + 2),
              (f i.succ (Fin.cons t (Fin.removeNth i y))) ^ (1 / p) ∂volume ∂volume
        ≤ ∫⁻ y : Fin (n + 2) → ℝ, (f 0 y) ^ (1 / p) *
            (∏ i : Fin (n + 2), (F i (Fin.removeNth i y)) ^ (1 / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / p) ∂volume :=
          lintegral_mono fun y ↦ by gcongr; exact hinner y
      _ ≤ (∫⁻ y : Fin (n + 2) → ℝ, ((f 0 y) ^ (1 / p)) ^ p ∂volume) ^ (1 / p) *
            (∫⁻ y : Fin (n + 2) → ℝ,
              ((∏ i : Fin (n + 2), (F i (Fin.removeNth i y)) ^ (1 / ((n : ℝ) + 1))) ^
                (((n : ℝ) + 1) / p)) ^ q ∂volume) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
            ((hf 0).pow_const _).aemeasurable hmeas_rhs.aemeasurable
      _ = (∫⁻ y : Fin (n + 2) → ℝ, f 0 y ∂volume) ^ (1 / p) *
            (∫⁻ y : Fin (n + 2) → ℝ,
              ∏ i : Fin (n + 2), (F i (Fin.removeNth i y)) ^ (1 / ((n : ℝ) + 1)) ∂volume) ^
              (1 / q) := by
          congr 1
          · congr 1
            refine lintegral_congr fun y ↦ ?_
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hn2.ne', ENNReal.rpow_one]
          · congr 1
            refine lintegral_congr fun y ↦ ?_
            rw [← ENNReal.rpow_mul,
              show ((n : ℝ) + 1) / p * q = 1 by dsimp only [p, q]; field_simp, ENNReal.rpow_one]
      _ ≤ (∫⁻ y : Fin (n + 2) → ℝ, f 0 y ∂volume) ^ (1 / p) *
            (∏ i : Fin (n + 2), (∫⁻ u : Fin (n + 1) → ℝ, F i u ∂volume) ^
              (1 / ((n : ℝ) + 1))) ^ (1 / q) := by
          gcongr
          exact loomisWhitney_pi n F hF_meas
      _ = ∏ j : Fin (n + 3), (∫⁻ y : Fin (n + 2) → ℝ, f j y ∂volume) ^
            (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
          symm
          rw [Fin.prod_univ_succ, hcast]
          congr 1
          symm
          rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hF_int i, ← ENNReal.rpow_mul]; congr 1; dsimp only [p, q]; field_simp

end GeneralizedHolderAndLoomisWhitney

section LinearChangeOfVariables

/-- Lebesgue `lintegral` change of variables along a linear equivalence `e : E ≃ₗ[ℝ] E`. -/
lemma lintegral_comp_linearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (e : E ≃ₗ[ℝ] E) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ =
      ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| * ∫⁻ y, f (e y) ∂μ := by
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := e.isUnit_det'.ne_zero
  have hdet_symm : LinearMap.det (e.symm : E →ₗ[ℝ] E) =
      (LinearMap.det (e : E →ₗ[ℝ] E))⁻¹ := by
    have hcomp : (e : E →ₗ[ℝ] E).comp (e.symm : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x; simp
    have hmul := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hmeas : Measurable (e : E → E) := e.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measure.map e μ =
      (ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)|)⁻¹ • μ := by
    ext s hs
    rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_linearEquiv μ e s, hdet_symm, abs_inv,
      ENNReal.ofReal_inv_of_pos (abs_pos.mpr hdet)]
  have hcomp := lintegral_map_equiv (μ := μ) f
    e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  change ∫⁻ x, f x ∂Measure.map e μ = ∫⁻ y, f (e y) ∂μ at hcomp
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hcomp
  have hpos : ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
  calc ∫⁻ x, f x ∂μ
      = ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| *
          ((ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)|)⁻¹ * ∫⁻ x, f x ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| * ∫⁻ y, f (e y) ∂μ := by
        rw [hcomp]

/-- Lebesgue `lintegral` scaling change of variables `x = c • y` for `c > 0`. -/
lemma lintegral_comp_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ =
      ENNReal.ofReal (c ^ Module.finrank ℝ E) * ∫⁻ y, f (c • y) ∂μ := by
  let e : E ≃ₗ[ℝ] E :=
    { toFun := (c • ·)
      invFun := (c⁻¹ • ·)
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ by simp [smul_comm c r x]
      left_inv := fun x ↦ inv_smul_smul₀ hc.ne' x
      right_inv := fun x ↦ smul_inv_smul₀ hc.ne' x }
  have h := lintegral_comp_linearEquiv (μ := μ) e f
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) = c ^ Module.finrank ℝ E := by
    have hlin : (e : E →ₗ[ℝ] E) = c • LinearMap.id := by ext x; simp [e]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  simpa [e, hdet, abs_of_pos (pow_pos hc _)] using h

end LinearChangeOfVariables

section AxisMultilinearKakeya

/-- Axis-aligned $\ell^\infty$-tube in direction $j$ with basepoint $a$, slope vector $v$ (with
$v_j = 1$ understood), and transverse radius $r$. -/
def axisTube (d : ℕ) (j : Fin d) (a v : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ k : Fin d, k ≠ j → |x k - (a k + (x j - a j) * v k)| ≤ r}

@[simp]
lemma mem_axisTube_iff {d : ℕ} {j : Fin d} {a v x : Fin d → ℝ} {r : ℝ} :
    x ∈ axisTube d j a v r ↔ ∀ k : Fin d, k ≠ j → |x k - (a k + (x j - a j) * v k)| ≤ r :=
  Iff.rfl

/-- Axis-parallel closed cube $\prod_k [b_k, b_k + S]$ in $\mathbb{R}^d$. -/
def axisBox (d : ℕ) (b : Fin d → ℝ) (S : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (b k) (b k + S)}

@[simp]
lemma mem_axisBox_iff {d : ℕ} {b x : Fin d → ℝ} {S : ℝ} :
    x ∈ axisBox d b S ↔ ∀ k : Fin d, x k ∈ Set.Icc (b k) (b k + S) := Iff.rfl

private lemma measurableSet_axisBox (d : ℕ) (b : Fin d → ℝ) (S : ℝ) :
    MeasurableSet (axisBox d b S) := by
  have h : axisBox d b S = Set.univ.pi fun k ↦ Set.Icc (b k) (b k + S) := by
    ext x; simp only [axisBox, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [h]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_axisBox (d : ℕ) (b : Fin d → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    volume (axisBox d b S) = ENNReal.ofReal (S ^ d) := by
  have h : axisBox d b S = Set.univ.pi fun k ↦ Set.Icc (b k) (b k + S) := by
    ext x; simp only [axisBox, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [h, volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hS]

/-- Single-cube Loomis–Whitney bound for axis tubes with slope $\le (4K)^{-1}$ on a box of side
$S \le 4K$, outputting a bound over an arbitrary superset `t j` of the tubes hitting the box. -/
private lemma axisKakeya_single_box (n : ℕ) {K S : ℝ} (hK : 1 ≤ K) (hS : S ≤ 4 * K)
    (b : Fin (n + 2) → ℝ) {ι : Type*} (s t : Fin (n + 2) → Finset ι)
    (a v : Fin (n + 2) → ι → Fin (n + 2) → ℝ) (c : Fin (n + 2) → ι → ℝ≥0∞)
    (hv : ∀ j, ∀ i ∈ s j, ∀ k, k ≠ j → |v j i k| ≤ 1 / (4 * K))
    (ht : ∀ j, ∀ i ∈ s j,
      (axisTube (n + 2) j (a j i) (v j i) 1 ∩ axisBox (n + 2) b S).Nonempty → i ∈ t j) :
    ∫⁻ x in axisBox (n + 2) b S,
        ∏ j : Fin (n + 2),
          (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
            (1 / ((n : ℝ) + 1)) ∂volume ≤
      (4 : ℝ≥0∞) ^ (n + 2) *
        ∏ j : Fin (n + 2), (∑ i ∈ t j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
  let mid : Fin (n + 2) → ℝ := fun k ↦ b k + S / 2
  let slab : Fin (n + 2) → ι → Set (Fin (n + 1) → ℝ) := fun j i ↦
    Set.univ.pi fun m : Fin (n + 1) ↦
      let k := j.succAbove m
      Set.Icc (a j i k + (mid j - a j i j) * v j i k - 2)
        (a j i k + (mid j - a j i j) * v j i k + 2)
  let F : Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun j u ↦
    ∑ i ∈ t j, c j i * (slab j i).indicator 1 u
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_const.indicator
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
  have hpt : ∀ x ∈ axisBox (n + 2) b S,
      ∏ j : Fin (n + 2),
        (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
          (1 / ((n : ℝ) + 1)) ≤
      ∏ j : Fin (n + 2), (F j (Fin.removeNth j x)) ^ (1 / ((n : ℝ) + 1)) := by
    intro x hx
    refine Finset.prod_le_prod fun j _ ↦
      ENNReal.rpow_le_rpow ?_ (by positivity)
    classical
    calc ∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x
        = ∑ i ∈ (s j).filter (fun i ↦ x ∈ axisTube (n + 2) j (a j i) (v j i) 1),
            c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hxt <;> simp [hxt]
      _ ≤ ∑ i ∈ (s j).filter (fun i ↦ x ∈ axisTube (n + 2) j (a j i) (v j i) 1),
            c j i * (slab j i).indicator 1 (Fin.removeNth j x) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨his, hxt⟩ := Finset.mem_filter.mp hi
          have hslab : Fin.removeNth j x ∈ slab j i := by
            intro m _
            set k := j.succAbove m
            have hkj : k ≠ j := Fin.succAbove_ne j m
            have h1 : |x k - (a j i k + (x j - a j i j) * v j i k)| ≤ 1 := hxt k hkj
            have h2 : |x j - mid j| ≤ 2 * K := by
              have hxj := hx j
              rw [abs_le]
              exact ⟨by dsimp only [mid]; linarith [hxj.1, hS],
                by dsimp only [mid]; linarith [hxj.2, hS]⟩
            have h4 : |(x j - mid j) * v j i k| ≤ 1 / 2 := by
              rw [abs_mul]
              calc |x j - mid j| * |v j i k| ≤ (2 * K) * (1 / (4 * K)) :=
                    mul_le_mul h2 (hv j i his k hkj) (abs_nonneg _) (by positivity)
                _ = 1 / 2 := by field_simp; ring
            have htri : |x k - (a j i k + (mid j - a j i j) * v j i k)| ≤ 2 := by
              have heq : x k - (a j i k + (mid j - a j i j) * v j i k) =
                  (x k - (a j i k + (x j - a j i j) * v j i k)) + (x j - mid j) * v j i k := by
                ring
              rw [heq]
              linarith [abs_add_le (x k - (a j i k + (x j - a j i j) * v j i k))
                ((x j - mid j) * v j i k)]
            rw [abs_le] at htri
            simpa [Fin.removeNth, k] using ⟨by linarith [htri.1], by linarith [htri.2]⟩
          simp [hxt, hslab]
      _ ≤ ∑ i ∈ t j, c j i * (slab j i).indicator 1 (Fin.removeNth j x) := by
          refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
          obtain ⟨his, hxt⟩ := Finset.mem_filter.mp hi
          exact ht j i his ⟨x, hxt, hx⟩
  have hF_int : ∀ j, ∫⁻ u : Fin (n + 1) → ℝ, F j u ∂volume =
      (4 : ℝ≥0∞) ^ (n + 1) * ∑ i ∈ t j, c j i := by
    intro j
    have hmeas_slab : ∀ i, Measurable (fun u ↦ c j i * (slab j i).indicator 1 u) := fun i ↦
      measurable_const.mul (measurable_const.indicator
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
    dsimp only [F]
    rw [lintegral_finsetSum _ fun i _ ↦ hmeas_slab i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hslab_meas : MeasurableSet (slab j i) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have h1m : Measurable ((slab j i).indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator hslab_meas
    rw [lintegral_const_mul _ h1m, lintegral_indicator_one hslab_meas]
    dsimp only [slab]
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, add_sub_sub_cancel, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [mul_comm]
    norm_num
  calc ∫⁻ x in axisBox (n + 2) b S,
        ∏ j : Fin (n + 2),
          (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
            (1 / ((n : ℝ) + 1)) ∂volume
      ≤ ∫⁻ x in axisBox (n + 2) b S,
          ∏ j : Fin (n + 2), (F j (Fin.removeNth j x)) ^ (1 / ((n : ℝ) + 1)) ∂volume :=
        setLIntegral_mono_ae' (measurableSet_axisBox (n + 2) b S) (Filter.Eventually.of_forall hpt)
    _ ≤ ∫⁻ x : Fin (n + 2) → ℝ,
          ∏ j : Fin (n + 2), (F j (Fin.removeNth j x)) ^ (1 / ((n : ℝ) + 1)) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∏ j : Fin (n + 2),
          (∫⁻ u : Fin (n + 1) → ℝ, F j u ∂volume) ^ (1 / ((n : ℝ) + 1)) :=
        loomisWhitney_pi n F hF_meas
    _ = (4 : ℝ≥0∞) ^ (n + 2) *
          ∏ j : Fin (n + 2), (∑ i ∈ t j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
        simp_rw [hF_int]
        rw [Finset.prod_congr rfl fun j _ ↦
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        rw [Finset.prod_mul_distrib]
        congr 1
        have h4 : ((4 : ℝ≥0∞) ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) = 4 := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show (((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) = 1 by push_cast; field_simp,
            ENNReal.rpow_one]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h4]

/-- Tiling a grid of `M^d` axis-parallel cubes of side `L` equals the big cube of side `M * L`
up to a null set. -/
private lemma setLIntegral_axisBox_tile (d : ℕ) (b : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (M : ℕ) (f : (Fin d → ℝ) → ℝ≥0∞) :
    ∑ m : Fin d → Fin M,
        ∫⁻ x in axisBox d (fun k ↦ b k + (m k : ℝ) * L) L, f x ∂volume =
      ∫⁻ x in axisBox d b ((M : ℝ) * L), f x ∂volume := by
  let hbox : (Fin d → Fin M) → Set (Fin d → ℝ) := fun m ↦
    Set.univ.pi fun k ↦ Set.Ico (b k + (m k : ℝ) * L) (b k + ((m k : ℝ) + 1) * L)
  let bigHbox : Set (Fin d → ℝ) := Set.univ.pi fun k ↦ Set.Ico (b k) (b k + (M : ℝ) * L)
  have hae_sub : ∀ m, axisBox d (fun k ↦ b k + (m k : ℝ) * L) L =ᵐ[volume] hbox m := by
    intro m
    have heq : axisBox d (fun k ↦ b k + (m k : ℝ) * L) L =
        Set.univ.pi fun k ↦ Set.Icc (b k + (m k : ℝ) * L) (b k + ((m k : ℝ) + 1) * L) := by
      ext x; simp only [axisBox, Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine forall_congr' fun k ↦ ?_
      rw [show b k + (m k : ℝ) * L + L = b k + ((m k : ℝ) + 1) * L by ring]
    rw [heq]
    exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Icc.symm
  have hae_big : axisBox d b ((M : ℝ) * L) =ᵐ[volume] bigHbox := by
    have heq : axisBox d b ((M : ℝ) * L) =
        Set.univ.pi fun k ↦ Set.Icc (b k) (b k + (M : ℝ) * L) := by
      ext x; simp only [axisBox, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [heq]
    exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Icc.symm
  have hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (hbox m₁) (hbox m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne; ext k
    have h1 := hx₁ k trivial; have h2 := hx₂ k trivial
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : ((m₁ k : ℕ) : ℝ) + 1 ≤ (m₂ k : ℝ) := by exact_mod_cast hlt
      nlinarith [h1.2, h2.1]
    · have : ((m₂ k : ℕ) : ℝ) + 1 ≤ (m₁ k : ℝ) := by exact_mod_cast hgt
      nlinarith [h2.2, h1.1]
  have hunion : ⋃ m : Fin d → Fin M, hbox m = bigHbox := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ_pi, hbox, bigHbox, Set.mem_Ico]
    constructor
    · rintro ⟨m, hm⟩ k
      have hk := hm k
      have hm_lt : ((m k : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (m k).isLt
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (m k : ℕ)], by nlinarith⟩
    · intro hx
      refine ⟨fun k ↦ ⟨Nat.floor ((x k - b k) / L), ?_⟩, fun k ↦ ?_⟩
      · have hnn : 0 ≤ (x k - b k) / L := div_nonneg (by linarith [(hx k).1]) hL.le
        exact (Nat.floor_lt hnn).mpr ((div_lt_iff₀ hL).mpr (by linarith [(hx k).2]))
      · have hnn : 0 ≤ (x k - b k) / L := div_nonneg (by linarith [(hx k).1]) hL.le
        have hle := (le_div_iff₀ hL).mp (Nat.floor_le hnn)
        have hlt := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((x k - b k) / L))
        exact ⟨by linarith, by linarith⟩
  calc ∑ m : Fin d → Fin M,
        ∫⁻ x in axisBox d (fun k ↦ b k + (m k : ℝ) * L) L, f x ∂volume
      = ∑ m : Fin d → Fin M, ∫⁻ x in hbox m, f x ∂volume :=
        Finset.sum_congr rfl fun m _ ↦ setLIntegral_congr (hae_sub m)
    _ = ∫⁻ x in ⋃ m : Fin d → Fin M, hbox m, f x ∂volume := by
        rw [lintegral_iUnion (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hdisj,
          tsum_fintype]
    _ = ∫⁻ x in bigHbox, f x ∂volume := by rw [hunion]
    _ = ∫⁻ x in axisBox d b ((M : ℝ) * L), f x ∂volume := setLIntegral_congr hae_big.symm

/-- Guth's induction-on-scales recursion for axis-aligned small-angle multilinear Kakeya on
`Fin (n + 2) → ℝ`. -/
private lemma axisKakeya_iter (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ (m : ℕ) (S : ℝ) (b : Fin (n + 2) → ℝ) {ι : Type*} (s : Fin (n + 2) → Finset ι)
      (a v : Fin (n + 2) → ι → Fin (n + 2) → ℝ) (c : Fin (n + 2) → ι → ℝ≥0∞),
      0 < S → S ≤ 4 * K * (2 * K) ^ m →
      (∀ j, ∀ i ∈ s j, ∀ k, k ≠ j → |v j i k| ≤ 1 / (4 * K)) →
      ∫⁻ x in axisBox (n + 2) b S,
          ∏ j : Fin (n + 2),
            (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
              (1 / ((n : ℝ) + 1)) ∂volume ≤
        (4 : ℝ≥0∞) ^ (n + 2) * ((8 : ℝ≥0∞) ^ (n + 2)) ^ m *
          ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1))
  | 0, S, b, _, s, a, v, c, _, hS, hv => by
    simp only [pow_zero, mul_one] at hS ⊢
    exact axisKakeya_single_box n hK hS b s s a v c hv fun _ _ hi _ ↦ hi
  | m + 1, S, b, ι, s, a, v, c, hS0, hS, hv => by
    by_cases hsmall : S ≤ 4 * K
    · refine (axisKakeya_single_box n hK hsmall b s s a v c hv fun _ _ hi _ ↦ hi).trans ?_
      have h1 : (1 : ℝ≥0∞) ≤ ((8 : ℝ≥0∞) ^ (n + 2)) ^ (m + 1) :=
        one_le_pow₀ (one_le_pow₀ (by norm_num))
      set P := ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1))
      calc (4 : ℝ≥0∞) ^ (n + 2) * P
          = (4 : ℝ≥0∞) ^ (n + 2) * 1 * P := by rw [mul_one]
        _ ≤ (4 : ℝ≥0∞) ^ (n + 2) * ((8 : ℝ≥0∞) ^ (n + 2)) ^ (m + 1) * P := by gcongr
    · push Not at hsmall
      set L : ℝ := 2 * K
      have hL : 0 < L := by positivity
      set M : ℕ := Nat.ceil (S / L)
      have hML_ge : S ≤ (M : ℝ) * L := (div_le_iff₀ hL).mp (Nat.le_ceil (S / L))
      have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos hS0 hL)
      have hS'_pos : 0 < (M : ℝ) / 2 := by positivity
      have hS'_le : (M : ℝ) / 2 ≤ 4 * K * (2 * K) ^ m := by
        have hceil_lt : (M : ℝ) < S / L + 1 := Nat.ceil_lt_add_one (div_nonneg hS0.le hL.le)
        have hgt2 : 2 < S / L := (lt_div_iff₀ hL).mpr (by linarith)
        have hM_lt : (M : ℝ) / 2 ≤ S / L := by linarith
        have hpow : 4 * K * (2 * K) ^ (m + 1) = (4 * K * (2 * K) ^ m) * L := by
          dsimp only [L]; ring
        exact hM_lt.trans ((div_le_iff₀ hL).mpr (hpow ▸ hS))
      have hsub_box : axisBox (n + 2) b S ⊆ axisBox (n + 2) b ((M : ℝ) * L) :=
        fun x hx k ↦ ⟨(hx k).1, (hx k).2.trans (by linarith)⟩
      have hQ_bound : ∀ q : Fin (n + 2) → Fin M,
          ∫⁻ x in axisBox (n + 2) (fun k ↦ b k + (q k : ℝ) * L) L,
              ∏ j : Fin (n + 2),
                (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
                  (1 / ((n : ℝ) + 1)) ∂volume ≤
            (4 : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
              ∫⁻ y in axisBox (n + 2) (fun k ↦ b k + (q k : ℝ) * L) L,
                ∏ j : Fin (n + 2),
                  (∑ i ∈ s j,
                    c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y) ^
                    (1 / ((n : ℝ) + 1)) ∂volume := by
        classical
        intro q
        set bq : Fin (n + 2) → ℝ := fun k ↦ b k + (q k : ℝ) * L
        let tq : Fin (n + 2) → Finset ι := fun j ↦
          (s j).filter (fun i ↦
            (axisTube (n + 2) j (a j i) (v j i) 1 ∩ axisBox (n + 2) bq L).Nonempty)
        have hlw := axisKakeya_single_box n hK (by dsimp only [L]; linarith) bq s tq a v c hv
          (fun j i hi hne ↦ Finset.mem_filter.mpr ⟨hi, hne⟩)
        have hthick : ∀ y ∈ axisBox (n + 2) bq L,
            ∏ j : Fin (n + 2), (∑ i ∈ tq j, c j i) ^ (1 / ((n : ℝ) + 1)) ≤
            ∏ j : Fin (n + 2),
              (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y) ^
                (1 / ((n : ℝ) + 1)) := by
          intro y hy
          refine Finset.prod_le_prod fun j _ ↦
            ENNReal.rpow_le_rpow ?_ (by positivity)
          calc ∑ i ∈ tq j, c j i
              ≤ ∑ i ∈ tq j,
                  c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                obtain ⟨his, x, hxt, hxb⟩ := Finset.mem_filter.mp hi
                have hy_mem : y ∈ axisTube (n + 2) j (a j i) (v j i) (2 * L) := by
                  intro k hkj
                  have h1 := hxt k hkj
                  have hdk : |y k - x k| ≤ L := abs_le.mpr
                    ⟨by linarith [(hy k).1, (hxb k).2], by linarith [(hy k).2, (hxb k).1]⟩
                  have hdj : |y j - x j| ≤ L := abs_le.mpr
                    ⟨by linarith [(hy j).1, (hxb j).2], by linarith [(hy j).2, (hxb j).1]⟩
                  have hmul : |(y j - x j) * v j i k| ≤ 1 / 2 := by
                    rw [abs_mul]
                    calc |y j - x j| * |v j i k| ≤ L * (1 / (4 * K)) :=
                          mul_le_mul hdj (hv j i his k hkj) (abs_nonneg _) hL.le
                      _ = 1 / 2 := by dsimp only [L]; field_simp; ring
                  have heq : y k - (a j i k + (y j - a j i j) * v j i k) =
                      (y k - x k) + (x k - (a j i k + (x j - a j i j) * v j i k)) -
                        (y j - x j) * v j i k := by ring
                  rw [heq]
                  have htri1 := abs_sub
                    ((y k - x k) + (x k - (a j i k + (x j - a j i j) * v j i k)))
                    ((y j - x j) * v j i k)
                  have htri2 := abs_add_le (y k - x k)
                    (x k - (a j i k + (x j - a j i j) * v j i k))
                  dsimp only [L] at hdk ⊢; linarith
                simp [hy_mem]
            _ ≤ ∑ i ∈ s j,
                  c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hvol_pos : ENNReal.ofReal (L ^ (n + 2)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (pow_pos hL _)).ne'
        have hle := setLIntegral_mono_ae' (μ := volume) (measurableSet_axisBox (n + 2) bq L)
          (Filter.Eventually.of_forall hthick)
        rw [setLIntegral_const, volume_axisBox (n + 2) bq hL.le] at hle
        have hconst_int : ∏ j : Fin (n + 2), (∑ i ∈ tq j, c j i) ^ (1 / ((n : ℝ) + 1)) ≤
            (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
              ∫⁻ y in axisBox (n + 2) bq L,
                ∏ j : Fin (n + 2),
                  (∑ i ∈ s j,
                    c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y) ^
                    (1 / ((n : ℝ) + 1)) ∂volume := by
          calc _ = (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
                ((∏ j : Fin (n + 2), (∑ i ∈ tq j, c j i) ^ (1 / ((n : ℝ) + 1))) *
                  ENNReal.ofReal (L ^ (n + 2))) := by
                rw [mul_comm _ (ENNReal.ofReal _), ← mul_assoc,
                  ENNReal.inv_mul_cancel hvol_pos ENNReal.ofReal_ne_top, one_mul]
            _ ≤ _ := by gcongr
        calc _ ≤ (4 : ℝ≥0∞) ^ (n + 2) * _ := hlw
          _ ≤ (4 : ℝ≥0∞) ^ (n + 2) * ((ENNReal.ofReal (L ^ (n + 2)))⁻¹ * _) := by gcongr
          _ = _ := by rw [← mul_assoc]
      have hscale :
          ∫⁻ y in axisBox (n + 2) b ((M : ℝ) * L),
              ∏ j : Fin (n + 2),
                (∑ i ∈ s j,
                  c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y) ^
                  (1 / ((n : ℝ) + 1)) ∂volume =
            ENNReal.ofReal ((2 * L) ^ (n + 2)) *
              ∫⁻ z in axisBox (n + 2) ((2 * L)⁻¹ • b) ((M : ℝ) / 2),
                ∏ j : Fin (n + 2),
                  (∑ i ∈ s j, c j i *
                    (axisTube (n + 2) j ((2 * L)⁻¹ • a j i) (v j i) 1).indicator 1 z) ^
                    (1 / ((n : ℝ) + 1)) ∂volume := by
        have h2L : 0 < 2 * L := by positivity
        rw [← lintegral_indicator (measurableSet_axisBox (n + 2) b ((M : ℝ) * L)),
          ← lintegral_indicator
            (measurableSet_axisBox (n + 2) ((2 * L)⁻¹ • b) ((M : ℝ) / 2)),
          lintegral_comp_smul_pos h2L]
        simp only [Module.finrank_fin_fun]
        congr 1
        refine lintegral_congr fun z ↦ ?_
        have hbox_iff : (2 * L) • z ∈ axisBox (n + 2) b ((M : ℝ) * L) ↔
            z ∈ axisBox (n + 2) ((2 * L)⁻¹ • b) ((M : ℝ) / 2) := by
          simp only [axisBox, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
          refine forall_congr' fun k ↦ ?_
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor
          · calc (2 * L)⁻¹ * b k ≤ (2 * L)⁻¹ * ((2 * L) * z k) :=
                  mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2L.le)
              _ = z k := inv_mul_cancel_left₀ h2L.ne' _
          · calc z k = (2 * L)⁻¹ * ((2 * L) * z k) := (inv_mul_cancel_left₀ h2L.ne' _).symm
              _ ≤ (2 * L)⁻¹ * (b k + (M : ℝ) * L) :=
                    mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h2L.le)
              _ = (2 * L)⁻¹ * b k + (M : ℝ) / 2 := by field_simp
          · calc b k = (2 * L) * ((2 * L)⁻¹ * b k) := (mul_inv_cancel_left₀ h2L.ne' _).symm
              _ ≤ (2 * L) * z k := mul_le_mul_of_nonneg_left h1 h2L.le
          · calc (2 * L) * z k ≤ (2 * L) * ((2 * L)⁻¹ * b k + (M : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left h2 h2L.le
              _ = b k + (M : ℝ) * L := by field_simp
        have htube_iff : ∀ j i, (2 * L) • z ∈ axisTube (n + 2) j (a j i) (v j i) (2 * L) ↔
            z ∈ axisTube (n + 2) j ((2 * L)⁻¹ • a j i) (v j i) 1 := by
          intro j i
          simp only [axisTube, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
          refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
          have heq : (2 * L) * z k - (a j i k + ((2 * L) * z j - a j i j) * v j i k) =
              (2 * L) * (z k -
                ((2 * L)⁻¹ * a j i k + (z j - (2 * L)⁻¹ * a j i j) * v j i k)) := by
            field_simp
          rw [heq, abs_mul, abs_of_pos h2L]
          exact ⟨fun h ↦ (mul_le_iff_le_one_right h2L).mp h,
            fun h ↦ (mul_le_iff_le_one_right h2L).mpr h⟩
        by_cases hz : z ∈ axisBox (n + 2) ((2 * L)⁻¹ • b) ((M : ℝ) / 2)
        · rw [Set.indicator_of_mem (hbox_iff.mpr hz), Set.indicator_of_mem hz]
          refine Finset.prod_congr rfl fun j _ ↦
            congrArg (· ^ _) <| Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases ht : z ∈ axisTube (n + 2) j ((2 * L)⁻¹ • a j i) (v j i) 1
          · rw [Set.indicator_of_mem ((htube_iff j i).mpr ht), Set.indicator_of_mem ht]; rfl
          · rw [Set.indicator_of_notMem (mt (htube_iff j i).mp ht), Set.indicator_of_notMem ht]
        · rw [Set.indicator_of_notMem (mt hbox_iff.mp hz), Set.indicator_of_notMem hz]
      have hfactor : (4 : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
            ENNReal.ofReal ((2 * L) ^ (n + 2)) = (8 : ℝ≥0∞) ^ (n + 2) := by
        have hL_pos : ENNReal.ofReal (L ^ (n + 2)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (pow_pos hL _)).ne'
        have h2pow : ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) = (2 : ℝ≥0∞) ^ (n + 2) := by
          rw [ENNReal.ofReal_pow (by positivity)]; norm_num
        calc (4 : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
              ENNReal.ofReal ((2 * L) ^ (n + 2))
            = (4 : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
                ((2 : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal (L ^ (n + 2))) := by
              rw [mul_pow 2 L (n + 2), ENNReal.ofReal_mul (by positivity), h2pow]
          _ = ((4 : ℝ≥0∞) ^ (n + 2) * (2 : ℝ≥0∞) ^ (n + 2)) *
                ((ENNReal.ofReal (L ^ (n + 2)))⁻¹ * ENNReal.ofReal (L ^ (n + 2))) := by ring
          _ = (8 : ℝ≥0∞) ^ (n + 2) := by
              rw [ENNReal.inv_mul_cancel hL_pos ENNReal.ofReal_ne_top, mul_one, ← mul_pow]
              norm_num
      have hih := axisKakeya_iter n hK m ((M : ℝ) / 2) ((2 * L)⁻¹ • b) s
        (fun j i ↦ (2 * L)⁻¹ • a j i) v c hS'_pos hS'_le hv
      calc ∫⁻ x in axisBox (n + 2) b S,
            ∏ j : Fin (n + 2),
              (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((n : ℝ) + 1)) ∂volume
          ≤ ∫⁻ x in axisBox (n + 2) b ((M : ℝ) * L),
              ∏ j : Fin (n + 2),
                (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
                  (1 / ((n : ℝ) + 1)) ∂volume :=
            lintegral_mono_set hsub_box
        _ = ∑ q : Fin (n + 2) → Fin M,
              ∫⁻ x in axisBox (n + 2) (fun k ↦ b k + (q k : ℝ) * L) L,
                ∏ j : Fin (n + 2),
                  (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
                    (1 / ((n : ℝ) + 1)) ∂volume :=
            (setLIntegral_axisBox_tile (n + 2) b hL M _).symm
        _ ≤ ∑ q : Fin (n + 2) → Fin M,
              (4 : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
                ∫⁻ y in axisBox (n + 2) (fun k ↦ b k + (q k : ℝ) * L) L,
                  ∏ j : Fin (n + 2),
                    (∑ i ∈ s j,
                      c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y) ^
                      (1 / ((n : ℝ) + 1)) ∂volume :=
            Finset.sum_le_sum fun q _ ↦ hQ_bound q
        _ = (4 : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (L ^ (n + 2)))⁻¹ *
              ∫⁻ y in axisBox (n + 2) b ((M : ℝ) * L),
                ∏ j : Fin (n + 2),
                  (∑ i ∈ s j,
                    c j i * (axisTube (n + 2) j (a j i) (v j i) (2 * L)).indicator 1 y) ^
                    (1 / ((n : ℝ) + 1)) ∂volume := by
            rw [← Finset.mul_sum, setLIntegral_axisBox_tile (n + 2) b hL M _]
        _ = (8 : ℝ≥0∞) ^ (n + 2) *
              ∫⁻ z in axisBox (n + 2) ((2 * L)⁻¹ • b) ((M : ℝ) / 2),
                ∏ j : Fin (n + 2),
                  (∑ i ∈ s j, c j i *
                    (axisTube (n + 2) j ((2 * L)⁻¹ • a j i) (v j i) 1).indicator 1 z) ^
                    (1 / ((n : ℝ) + 1)) ∂volume := by
            rw [hscale, ← mul_assoc, hfactor]
        _ ≤ (8 : ℝ≥0∞) ^ (n + 2) *
              ((4 : ℝ≥0∞) ^ (n + 2) * ((8 : ℝ≥0∞) ^ (n + 2)) ^ m *
              ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1))) := by gcongr
        _ = (4 : ℝ≥0∞) ^ (n + 2) * ((8 : ℝ≥0∞) ^ (n + 2)) ^ (m + 1) *
              ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
            rw [pow_succ]; ring

/-- **Axis-aligned small-angle multilinear Kakeya inequality** on `Fin (n + 2) → ℝ` with
$S^\varepsilon$ loss. -/
theorem multilinearKakeya_axis (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ (S : ℝ), 1 ≤ S →
      ∀ (b : Fin (n + 2) → ℝ) {ι : Type*} (s : Fin (n + 2) → Finset ι)
        (a v : Fin (n + 2) → ι → Fin (n + 2) → ℝ) (c : Fin (n + 2) → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ∀ k, k ≠ j → |v j i k| ≤ 1 / (4 * K)) →
        ∫⁻ x in axisBox (n + 2) b S,
            ∏ j : Fin (n + 2),
              (∑ i ∈ s j, c j i * (axisTube (n + 2) j (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((n : ℝ) + 1)) ∂volume ≤
          ENNReal.ofReal (C * S ^ ε) *
            ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
  let K : ℝ := max 1 ((8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / ε))
  have hK : 1 ≤ K := le_max_left _ _
  have h2K_gt1 : 1 < 2 * K := by linarith
  have h8_le : (8 : ℝ) ^ (n + 2) ≤ (2 * K) ^ ε := by
    have hK2 : (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / ε) ≤ 2 * K := by
      linarith [le_max_right 1 ((8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / ε))]
    have hpow := Real.rpow_le_rpow (by positivity) hK2 hε.le
    rwa [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hε.ne', Real.rpow_natCast] at hpow
  refine ⟨K, hK, (4 : ℝ) ^ (n + 2) * (8 : ℝ) ^ (n + 2), by positivity,
    fun S hS b ι s a v c hv ↦ ?_⟩
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  let m : ℕ := Nat.ceil (Real.log S / Real.log (2 * K))
  have hlog2K : 0 < Real.log (2 * K) := Real.log_pos h2K_gt1
  have hS_le : S ≤ 4 * K * (2 * K) ^ m := by
    have hm_ge : Real.log S ≤ (m : ℝ) * Real.log (2 * K) :=
      (div_le_iff₀ hlog2K).mp (Nat.le_ceil _)
    have hexp : S ≤ (2 * K) ^ m := by
      rw [← Real.exp_log hS0, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 * K by positivity) m]
  refine (axisKakeya_iter n hK m S b s a v c hS0 hS_le hv).trans ?_
  gcongr
  have hratio_nn : 0 ≤ Real.log S / Real.log (2 * K) :=
    div_nonneg (Real.log_nonneg hS) hlog2K.le
  have hm_lt : (m : ℝ) ≤ Real.log S / Real.log (2 * K) + 1 :=
    (Nat.ceil_lt_add_one hratio_nn).le
  have h8m : ((8 : ℝ) ^ (n + 2)) ^ m ≤ (8 : ℝ) ^ (n + 2) * S ^ ε := by
    rw [← Real.rpow_natCast ((8 : ℝ) ^ (n + 2)) m]
    calc ((8 : ℝ) ^ (n + 2)) ^ (m : ℝ)
        ≤ ((8 : ℝ) ^ (n + 2)) ^ (Real.log S / Real.log (2 * K) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hm_lt
      _ = ((8 : ℝ) ^ (n + 2)) ^ (Real.log S / Real.log (2 * K)) * (8 : ℝ) ^ (n + 2) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ ((2 * K) ^ ε) ^ (Real.log S / Real.log (2 * K)) * (8 : ℝ) ^ (n + 2) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) h8_le hratio_nn) (by positivity)
      _ = S ^ ε * (8 : ℝ) ^ (n + 2) := by
          congr 1
          rw [← Real.rpow_mul (by positivity),
            Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hS0]
          congr 1; field_simp
      _ = (8 : ℝ) ^ (n + 2) * S ^ ε := mul_comm _ _
  have hcast : (4 : ℝ≥0∞) ^ (n + 2) * ((8 : ℝ≥0∞) ^ (n + 2)) ^ m =
      ENNReal.ofReal ((4 : ℝ) ^ (n + 2) * ((8 : ℝ) ^ (n + 2)) ^ m) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
    norm_num
  rw [hcast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (4 : ℝ) ^ (n + 2) * ((8 : ℝ) ^ (n + 2)) ^ m
      ≤ (4 : ℝ) ^ (n + 2) * ((8 : ℝ) ^ (n + 2) * S ^ ε) := by gcongr
    _ = (4 : ℝ) ^ (n + 2) * (8 : ℝ) ^ (n + 2) * S ^ ε := by ring

end AxisMultilinearKakeya

section GeneralMultilinearKakeya

/-- Euclidean cylinder tube of radius `r` around the line through `a` in direction `v`. -/
def euclidTube {d : ℕ} (a v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖(x - a) - inner ℝ (x - a) v • v‖ ≤ r}

@[simp]
lemma mem_euclidTube_iff {d : ℕ} {a v x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    x ∈ euclidTube a v r ↔ ‖(x - a) - inner ℝ (x - a) v • v‖ ≤ r := Iff.rfl

/-- Matrix whose columns are the vectors `v 0, ..., v (d - 1)`. -/
def dirMatrix {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ v j i

@[simp]
lemma dirMatrix_apply {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    dirMatrix v i j = v j i := rfl

private lemma abs_det_le_factorial {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ (d.factorial : ℝ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i : Fin d, |A (σ i) i|
            ≤ ∏ _i : Fin d, (1 : ℝ) := by gcongr with i _; exact hA (σ i) i
          _ = 1 := by simp
    _ = (d.factorial : ℝ) := by simp [Fintype.card_perm]

private lemma abs_inv_entry_le {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (hν : 0 < ν) (hv : ∀ j, ‖v j‖ = 1) (hdet : ν ≤ |(dirMatrix v).det|) (i j : Fin d) :
    |(dirMatrix v)⁻¹ i j| ≤ (d.factorial : ℝ) / ν := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv,
    Matrix.adjugate_apply]
  have hEntry : ∀ r s, |((dirMatrix v).updateRow j (Pi.single i 1)) r s| ≤ 1 := by
    intro r s
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self, Pi.single_apply]; split_ifs <;> norm_num
    · simp only [Matrix.updateRow_ne hr, dirMatrix]
      have hle : |v s r| ≤ ‖v s‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v s) r
      linarith [hv s]
  rw [div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hν hdet) (abs_det_le_factorial _ hEntry) (abs_nonneg _)
    (inv_nonneg.mpr hν.le)

private lemma mulVec_inv_entry_le {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (hν : 0 < ν) (hv : ∀ j, ‖v j‖ = 1) (hdet : ν ≤ |(dirMatrix v).det|)
    (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |((dirMatrix v)⁻¹.mulVec u.ofLp) k| ≤
      ((d : ℝ) * (d.factorial : ℝ) / ν) * ‖u‖ := by
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin d, (dirMatrix v)⁻¹ k j * u j|
      ≤ ∑ j : Fin d, |(dirMatrix v)⁻¹ k j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ((d.factorial : ℝ) / ν) * ‖u‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hu : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
        exact mul_le_mul (abs_inv_entry_le hν hv hdet k j) hu (abs_nonneg _) (by positivity)
    _ = ((d : ℝ) * (d.factorial : ℝ) / ν) * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Single transverse angular cluster bound via linear change of variables `x = (dirMatrix v₀) y`
and `multilinearKakeya_axis`. -/
private lemma multilinearKakeya_cluster (n : ℕ) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (S : ℝ), 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 2)))
        (v₀ : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)))
        {ι : Type*} (s : Fin (n + 2) → Finset ι)
        (a v : Fin (n + 2) → ι → EuclideanSpace ℝ (Fin (n + 2)))
        (c : Fin (n + 2) → ι → ℝ≥0∞),
        (∀ j, ‖v₀ j‖ = 1) →
        ν ≤ |(dirMatrix v₀).det| →
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1 ∧ ‖v j i - v₀ j‖ ≤ β) →
        ∫⁻ x in Metric.closedBall x₀ S,
            ∏ j : Fin (n + 2),
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((n : ℝ) + 1)) ∂volume ≤
          ENNReal.ofReal (C * S ^ ε) *
            ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
  obtain ⟨K, hK, C₀, hC₀, haxis⟩ := multilinearKakeya_axis n hε
  set d : ℕ := n + 2
  set L₀ : ℝ := (d : ℝ) * (d.factorial : ℝ) / ν
  have hL₀ : 0 < L₀ := by positivity
  set R₀ : ℝ := 2 * L₀
  have hR₀ : 0 < R₀ := by positivity
  set β : ℝ := 1 / (8 * K * L₀)
  set C : ℝ := (d.factorial : ℝ) * R₀ ^ d * C₀
  refine ⟨β, by positivity, C, by positivity,
    fun S hS x₀ v₀ ι s a v c hv₀ hdet hv ↦ ?_⟩
  let M : Matrix (Fin d) (Fin d) ℝ := dirMatrix v₀
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, abs_zero] at hdet; linarith
  let eM : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap M.mulVecLin M⁻¹.mulVecLin
      (LinearMap.ext fun x ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit])
      (LinearMap.ext fun x ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit])
  have hdet_eM :
      |LinearMap.det (eM : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| ≤ (d.factorial : ℝ) := by
    have hdeq : LinearMap.det (eM : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = M.det :=
      Matrix.det_mulVecLin M
    rw [hdeq]
    exact abs_det_le_factorial M fun r col ↦ by
      have hle : |v₀ col r| ≤ ‖v₀ col‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v₀ col) r
      rw [hv₀ col] at hle; exact hle
  let a' : Fin d → ι → Fin d → ℝ := fun j i ↦ R₀⁻¹ • (M⁻¹.mulVec (a j i).ofLp)
  let uvec : Fin d → ι → Fin d → ℝ := fun j i ↦ M⁻¹.mulVec (v j i).ofLp
  let v' : Fin d → ι → Fin d → ℝ := fun j i ↦ (uvec j i j)⁻¹ • uvec j i
  have hM_ej : ∀ j : Fin d, M⁻¹.mulVec (v₀ j).ofLp = Pi.single j (1 : ℝ) := by
    intro j
    have h1 : M.mulVec (Pi.single j (1 : ℝ)) = (v₀ j).ofLp := by
      ext k
      simp only [M, dirMatrix, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  have hu_coord : ∀ j, ∀ i ∈ s j, ∀ r,
      |uvec j i r - (Pi.single j (1 : ℝ) : Fin d → ℝ) r| ≤ 1 / (8 * K) := by
    intro j i hi r
    have hdiff : uvec j i - Pi.single j (1 : ℝ) = M⁻¹.mulVec (v j i - v₀ j).ofLp := by
      rw [← hM_ej j]; ext m; simp [uvec, Matrix.mulVec_sub]
    have h1 := mulVec_inv_entry_le hν hv₀ hdet (v j i - v₀ j) r
    have h2 : uvec j i r - (Pi.single j (1 : ℝ) : Fin d → ℝ) r =
        (M⁻¹.mulVec (v j i - v₀ j).ofLp) r :=
      congr_fun hdiff r
    rw [h2]
    calc |(M⁻¹.mulVec (v j i - v₀ j).ofLp) r| ≤ L₀ * ‖v j i - v₀ j‖ := h1
      _ ≤ L₀ * β := mul_le_mul_of_nonneg_left (hv j i hi).2 hL₀.le
      _ = 1 / (8 * K) := by dsimp only [β]; field_simp
  have huj_ge : ∀ j, ∀ i ∈ s j, 1 / 2 ≤ uvec j i j := by
    intro j i hi
    have h := abs_le.mp (hu_coord j i hi j)
    simp only [Pi.single_eq_same] at h
    have hK8 : 1 / (8 * K) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [h.1]
  have hv'_slope : ∀ j, ∀ i ∈ s j, ∀ k, k ≠ j → |v' j i k| ≤ 1 / (4 * K) := by
    intro j i hi k hkj
    have huj := huj_ge j i hi
    have huk : |uvec j i k| ≤ 1 / (8 * K) := by
      simpa [Pi.single_eq_of_ne hkj] using hu_coord j i hi k
    simp only [v', Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos (by linarith : 0 < uvec j i j)]
    calc (uvec j i j)⁻¹ * |uvec j i k| ≤ 2 * (1 / (8 * K)) := by
          refine mul_le_mul ((inv_le_comm₀ (by linarith) (by positivity)).mpr (by linarith))
            huk (abs_nonneg _) (by positivity)
      _ = 1 / (4 * K) := by ring
  let b : Fin d → ℝ := fun k ↦ R₀⁻¹ * (M⁻¹.mulVec x₀.ofLp) k - S / 2
  have hbox_incl : ∀ z : Fin d → ℝ,
      WithLp.toLp 2 (M.mulVec (R₀ • z)) ∈ Metric.closedBall x₀ S →
      z ∈ axisBox d b S := by
    intro z hz k
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hdiff : R₀ • z - M⁻¹.mulVec x₀.ofLp =
        M⁻¹.mulVec (WithLp.toLp 2 (M.mulVec (R₀ • z)) - x₀).ofLp := by
      have h1 : M⁻¹.mulVec (M.mulVec (R₀ • z)) = R₀ • z := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      ext r
      change (R₀ • z) r - (M⁻¹.mulVec x₀.ofLp) r =
        (M⁻¹.mulVec (M.mulVec (R₀ • z) - x₀.ofLp)) r
      rw [Matrix.mulVec_sub, Pi.sub_apply, h1]
    have h2 : |R₀ * z k - (M⁻¹.mulVec x₀.ofLp) k| ≤ L₀ * S := by
      have hrew : R₀ * z k - (M⁻¹.mulVec x₀.ofLp) k = (R₀ • z - M⁻¹.mulVec x₀.ofLp) k := rfl
      rw [hrew, hdiff]
      exact (mulVec_inv_entry_le hν hv₀ hdet _ k).trans (mul_le_mul_of_nonneg_left hz hL₀.le)
    have hdiv : |z k - R₀⁻¹ * (M⁻¹.mulVec x₀.ofLp) k| ≤ S / 2 := by
      have h4 : R₀ * (z k - R₀⁻¹ * (M⁻¹.mulVec x₀.ofLp) k) =
          R₀ * z k - (M⁻¹.mulVec x₀.ofLp) k := by field_simp
      rw [← h4, abs_mul, abs_of_pos hR₀] at h2
      dsimp only [R₀] at h2 ⊢; nlinarith
    rw [abs_le] at hdiv
    exact ⟨by dsimp only [b]; linarith [hdiv.1], by dsimp only [b]; linarith [hdiv.2]⟩
  have htube_incl : ∀ j, ∀ i ∈ s j, ∀ z : Fin d → ℝ,
      WithLp.toLp 2 (M.mulVec (R₀ • z)) ∈ euclidTube (a j i) (v j i) 1 →
      z ∈ axisTube d j (a' j i) (v' j i) 1 := by
    intro j i hi z hz k hkj
    set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M.mulVec (R₀ • z))
    set t : ℝ := inner ℝ (x - a j i) (v j i)
    set r : EuclideanSpace ℝ (Fin d) := (x - a j i) - t • v j i
    have hr : ‖r‖ ≤ 1 := hz
    have hdecomp : x - a j i = t • v j i + r := by dsimp only [r]; abel
    have hy : R₀ • z - M⁻¹.mulVec (a j i).ofLp = t • uvec j i + M⁻¹.mulVec r.ofLp := by
      have h1 : M⁻¹.mulVec (x - a j i).ofLp = R₀ • z - M⁻¹.mulVec (a j i).ofLp := by
        change M⁻¹.mulVec (M.mulVec (R₀ • z) - (a j i).ofLp) = _
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit,
          Matrix.one_mulVec]
      rw [← h1, hdecomp]
      change M⁻¹.mulVec (t • (v j i).ofLp + r.ofLp) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hdiff_j := congr_fun hy j; have hdiff_k := congr_fun hy k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdiff_j hdiff_k
    have hvk_le : |v' j i k| ≤ 1 := (hv'_slope j i hi k hkj).trans
      ((div_le_one (by positivity)).mpr (by linarith))
    have huj_ne : uvec j i j ≠ 0 := by linarith [huj_ge j i hi]
    have hrel : R₀ * (z k - (a' j i k + (z j - a' j i j) * v' j i k)) =
        (M⁻¹.mulVec r.ofLp) k - (M⁻¹.mulVec r.ofLp) j * v' j i k := by
      have ha'_k : R₀ * a' j i k = (M⁻¹.mulVec (a j i).ofLp) k := by
        dsimp only [a']; simp [mul_inv_cancel_left₀ hR₀.ne']
      have ha'_j : R₀ * a' j i j = (M⁻¹.mulVec (a j i).ofLp) j := by
        dsimp only [a']; simp [mul_inv_cancel_left₀ hR₀.ne']
      calc R₀ * (z k - (a' j i k + (z j - a' j i j) * v' j i k))
          = (R₀ * z k - R₀ * a' j i k) - (R₀ * z j - R₀ * a' j i j) * v' j i k := by ring
        _ = (t * uvec j i k + (M⁻¹.mulVec r.ofLp) k) -
              (t * uvec j i j + (M⁻¹.mulVec r.ofLp) j) * ((uvec j i j)⁻¹ * uvec j i k) := by
            rw [ha'_k, ha'_j, hdiff_k, hdiff_j]; rfl
        _ = (M⁻¹.mulVec r.ofLp) k - (M⁻¹.mulVec r.ofLp) j * v' j i k := by
            change _ = (M⁻¹.mulVec r.ofLp) k -
              (M⁻¹.mulVec r.ofLp) j * ((uvec j i j)⁻¹ * uvec j i k)
            field_simp; ring
    have hrk : |(M⁻¹.mulVec r.ofLp) k| ≤ L₀ :=
      (mulVec_inv_entry_le hν hv₀ hdet r k).trans (by nlinarith)
    have hrj : |(M⁻¹.mulVec r.ofLp) j| ≤ L₀ :=
      (mulVec_inv_entry_le hν hv₀ hdet r j).trans (by nlinarith)
    have hbound : R₀ * |z k - (a' j i k + (z j - a' j i j) * v' j i k)| ≤ R₀ := by
      conv_lhs => rw [← abs_of_pos hR₀, ← abs_mul, hrel]
      have htri := abs_sub ((M⁻¹.mulVec r.ofLp) k) ((M⁻¹.mulVec r.ofLp) j * v' j i k)
      rw [abs_mul] at htri
      have hprod : |(M⁻¹.mulVec r.ofLp) j| * |v' j i k| ≤ L₀ * 1 :=
        mul_le_mul hrj hvk_le (abs_nonneg _) hL₀.le
      dsimp only [R₀]; linarith
    exact (mul_le_iff_le_one_right hR₀).mp hbound
  have hvol_equiv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← lintegral_indicator measurableSet_closedBall,
    ← hvol_equiv.symm.lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding,
    lintegral_comp_linearEquiv eM, lintegral_comp_smul_pos hR₀]
  simp only [Module.finrank_fin_fun]
  have hle_axis :
      ∫⁻ z : Fin d → ℝ,
        (Metric.closedBall x₀ S).indicator
          (fun x ↦ ∏ j : Fin d,
            (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
              (1 / ((n : ℝ) + 1)))
          (WithLp.toLp 2 (M.mulVec (R₀ • z))) ∂volume ≤
      ∫⁻ z in axisBox d b S,
        ∏ j : Fin d,
          (∑ i ∈ s j, c j i * (axisTube d j (a' j i) (v' j i) 1).indicator 1 z) ^
            (1 / ((n : ℝ) + 1)) ∂volume := by
    rw [← lintegral_indicator (measurableSet_axisBox d b S)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : WithLp.toLp 2 (M.mulVec (R₀ • z)) ∈ Metric.closedBall x₀ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hbox_incl z hz)]
      refine Finset.prod_le_prod fun j _ ↦
        ENNReal.rpow_le_rpow ?_ (by positivity)
      refine Finset.sum_le_sum fun i hi ↦ ?_
      by_cases ht : WithLp.toLp 2 (M.mulVec (R₀ • z)) ∈ euclidTube (a j i) (v j i) 1
      · simp [ht, htube_incl j i hi z ht]
      · simp [ht]
    · simp [hz]
  calc ENNReal.ofReal |LinearMap.det (eM : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| *
        (ENNReal.ofReal (R₀ ^ d) *
          ∫⁻ z : Fin d → ℝ, (Metric.closedBall x₀ S).indicator _
            (WithLp.toLp 2 (M.mulVec (R₀ • z))) ∂volume)
      ≤ ENNReal.ofReal (d.factorial : ℝ) *
          (ENNReal.ofReal (R₀ ^ d) *
            ∫⁻ z in axisBox d b S,
              ∏ j : Fin d,
                (∑ i ∈ s j, c j i * (axisTube d j (a' j i) (v' j i) 1).indicator 1 z) ^
                  (1 / ((n : ℝ) + 1)) ∂volume) := by gcongr
    _ ≤ ENNReal.ofReal (d.factorial : ℝ) *
          (ENNReal.ofReal (R₀ ^ d) *
            (ENNReal.ofReal (C₀ * S ^ ε) *
              ∏ j : Fin d, (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)))) := by
        gcongr
        exact haxis S hS b s a' v' c hv'_slope
    _ = ENNReal.ofReal (C * S ^ ε) *
          ∏ j : Fin d, (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C]; ring

/-- Subadditivity of `x ↦ x ^ r` on `ℝ≥0∞` for `0 < r ≤ 1` over finite sums. -/
private lemma rpow_finset_sum_le_sum_rpow {α : Type*} (s : Finset α) (f : α → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add_right ih _)

/-- **General $\nu$-transverse multilinear Kakeya inequality** on `EuclideanSpace ℝ (Fin d)` for
every $d \ge 2$, $\nu > 0$, and $\varepsilon > 0$. -/
theorem multilinearKakeya_euclid {d : ℕ} (hd : 2 ≤ d) {ν ε : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (S : ℝ), 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Fin d → Finset ι)
        (a v : Fin d → ι → EuclideanSpace ℝ (Fin d)) (c : Fin d → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1) →
        (∀ f : Fin d → ι, (∀ j, f j ∈ s j) →
          ν ≤ |(dirMatrix (fun j ↦ v j (f j))).det|) →
        ∫⁻ x in Metric.closedBall x₀ S,
            ∏ j : Fin d,
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((d : ℝ) - 1)) ∂volume ≤
          ENNReal.ofReal (C * S ^ ε) *
            ∏ j : Fin d, (∑ i ∈ s j, c j i) ^ (1 / ((d : ℝ) - 1)) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hcast : (((n + 2 : ℕ) : ℝ) - 1) = (n : ℝ) + 1 := by push_cast; ring
  simp_rw [hcast]
  obtain ⟨β, hβ, C₀, hC₀, hcluster⟩ := multilinearKakeya_cluster n hν hε
  set N : ℕ := max 1 (Nat.ceil (2 * Real.sqrt ((n + 2 : ℕ) : ℝ) / β))
  have hN_pos : 0 < N := by omega
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge : 2 * Real.sqrt ((n + 2 : ℕ) : ℝ) / β ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  let cell : EuclideanSpace ℝ (Fin (n + 2)) → (Fin (n + 2) → Fin N) := fun u k ↦
    ⟨min (N - 1) (Nat.floor (((u k + 1) / 2) * (N : ℝ))), by omega⟩
  have hcell_dist : ∀ u w : EuclideanSpace ℝ (Fin (n + 2)),
      ‖u‖ = 1 → ‖w‖ = 1 → cell u = cell w → ‖u - w‖ ≤ β := by
    intro u w hu hw hcw
    have hcoord : ∀ k, |u k - w k| ≤ 2 / (N : ℝ) := by
      intro k
      have hk := congr_fun hcw k
      simp only [cell, Fin.mk.injEq] at hk
      have hu_bnd : |u k| ≤ 1 := by simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u k
      have hw_bnd : |w k| ≤ 1 := by simpa [Real.norm_eq_abs, hw] using PiLp.norm_apply_le w k
      have hru0 : 0 ≤ ((u k + 1) / 2) * (N : ℝ) := by
        have := (abs_le.mp hu_bnd).1; nlinarith
      have hrw0 : 0 ≤ ((w k + 1) / 2) * (N : ℝ) := by
        have := (abs_le.mp hw_bnd).1; nlinarith
      have hruN : ((u k + 1) / 2) * (N : ℝ) ≤ (N : ℝ) := by
        have := (abs_le.mp hu_bnd).2; nlinarith
      have hrwN : ((w k + 1) / 2) * (N : ℝ) ≤ (N : ℝ) := by
        have := (abs_le.mp hw_bnd).2; nlinarith
      set m : ℕ := min (N - 1) (Nat.floor (((u k + 1) / 2) * (N : ℝ)))
      have hbox_mem : ∀ x : ℝ, 0 ≤ x → x ≤ (N : ℝ) → m = min (N - 1) (Nat.floor x) →
          (m : ℝ) ≤ x ∧ x ≤ (m : ℝ) + 1 := by
        intro x hx0 hxN hm
        rcases lt_or_ge (Nat.floor x) (N - 1) with hlt | hge
        · have hm' : m = Nat.floor x := hm.trans (min_eq_right hlt.le)
          rw [hm']; exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
        · have hm' : m = N - 1 := hm.trans (min_eq_left hge)
          have hfl : ((N - 1 : ℕ) : ℝ) ≤ x :=
            (by exact_mod_cast hge : ((N - 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le hx0)
          rw [hm', Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hfl
          exact ⟨hfl, by linarith⟩
      have hmu := hbox_mem _ hru0 hruN rfl
      have hmw := hbox_mem _ hrw0 hrwN hk
      have hdiff : |((u k + 1) / 2) * (N : ℝ) - ((w k + 1) / 2) * (N : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hmu.1, hmw.2], by linarith [hmu.2, hmw.1]⟩
      have hrew : ((u k + 1) / 2) * (N : ℝ) - ((w k + 1) / 2) * (N : ℝ) =
          (u k - w k) * ((N : ℝ) / 2) := by ring
      rw [hrew, abs_mul, abs_of_pos (show 0 < (N : ℝ) / 2 by positivity)] at hdiff
      calc |u k - w k| = (|u k - w k| * ((N : ℝ) / 2)) * (2 / (N : ℝ)) := by field_simp
        _ ≤ 1 * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = 2 / (N : ℝ) := one_mul _
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin (n + 2), ‖(u - w) k‖ ^ 2 ≤ β ^ 2 := by
      calc ∑ k : Fin (n + 2), ‖(u - w) k‖ ^ 2
          ≤ ∑ _k : Fin (n + 2), (2 / (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            simpa [Real.norm_eq_abs] using sq_le_sq'
              (by linarith [hcoord k, abs_nonneg (u k - w k)]) (hcoord k)
        _ = ((n + 2 : ℕ) : ℝ) * (2 / (N : ℝ)) ^ 2 := by simp
        _ ≤ β ^ 2 := by
            have h1 : 2 * Real.sqrt ((n + 2 : ℕ) : ℝ) / (N : ℝ) ≤ β :=
              (div_le_iff₀ hN_r).mpr (by linarith [(div_le_iff₀ hβ).mp hN_ge])
            have h2 := sq_le_sq' (by
              have hnn : 0 ≤ 2 * Real.sqrt ((n + 2 : ℕ) : ℝ) / (N : ℝ) := by positivity
              linarith) h1
            have h3 : (2 * Real.sqrt ((n + 2 : ℕ) : ℝ) / (N : ℝ)) ^ 2 =
                ((n + 2 : ℕ) : ℝ) * (2 / (N : ℝ)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
            linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hβ.le)
  let G := Fin (n + 2) → Fin N
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (n + 2) → G) : ℝ) := by
    simp only [G, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ,
      Nat.cast_pow]
    positivity
  refine ⟨(Fintype.card (Fin (n + 2) → G) : ℝ) * C₀, mul_pos hcard_pos hC₀,
    fun S hS x₀ ι s a v c hv hdet ↦ ?_⟩
  let sub : Fin (n + 2) → G → Finset ι :=
    fun j ω ↦ (s j).filter (fun i ↦ cell (v j i) = ω)
  have hpt : ∀ x,
      ∏ j : Fin (n + 2),
        (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
          (1 / ((n : ℝ) + 1)) ≤
      ∑ Ω : Fin (n + 2) → G,
        ∏ j : Fin (n + 2),
          (∑ i ∈ sub j (Ω j), c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
            (1 / ((n : ℝ) + 1)) := by
    intro x
    calc _ ≤ ∏ j : Fin (n + 2), ∑ ω : G,
            (∑ i ∈ sub j ω, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
              (1 / ((n : ℝ) + 1)) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ cell (v j i))
            (fun _ _ ↦ Finset.mem_univ _)]
          exact rpow_finset_sum_le_sum_rpow Finset.univ _ (by positivity)
            (div_le_one_of_le₀ (by linarith) (by positivity))
      _ = ∑ Ω : Fin (n + 2) → G, _ := Fintype.prod_sum _
  have hterm : ∀ Ω : Fin (n + 2) → G,
      ∫⁻ x in Metric.closedBall x₀ S,
        ∏ j : Fin (n + 2),
          (∑ i ∈ sub j (Ω j), c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
            (1 / ((n : ℝ) + 1)) ∂volume ≤
      ENNReal.ofReal (C₀ * S ^ ε) *
        ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
    intro Ω
    by_cases hne : ∀ j, (sub j (Ω j)).Nonempty
    · choose f hf using hne
      let v₀ : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) := fun j ↦ v j (f j)
      have hv₀ : ∀ j, ‖v₀ j‖ = 1 := fun j ↦ hv j (f j) (Finset.mem_filter.mp (hf j)).1
      have hdet₀ : ν ≤ |(dirMatrix v₀).det| :=
        hdet f fun j ↦ (Finset.mem_filter.mp (hf j)).1
      have hclose :
          ∀ j, ∀ i ∈ sub j (Ω j), ‖v j i‖ = 1 ∧ ‖v j i - v₀ j‖ ≤ β := by
        intro j i hi
        have hi' := Finset.mem_filter.mp hi; have hfj := Finset.mem_filter.mp (hf j)
        exact ⟨hv j i hi'.1,
          hcell_dist _ _ (hv j i hi'.1) (hv j (f j) hfj.1) (hi'.2.trans hfj.2.symm)⟩
      refine (hcluster S hS x₀ v₀ (fun j ↦ sub j (Ω j)) a v c hv₀ hdet₀ hclose).trans ?_
      gcongr with j _
      exact Finset.filter_subset _ _
    · push Not at hne
      obtain ⟨j₀, hj₀⟩ := hne
      have hzero : ∀ x,
          ∏ j : Fin (n + 2),
            (∑ i ∈ sub j (Ω j), c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
              (1 / ((n : ℝ) + 1)) = 0 := by
        intro x
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [hj₀, Finset.sum_empty, ENNReal.zero_rpow_of_pos (by positivity)]
      rw [lintegral_congr hzero, lintegral_zero]
      exact bot_le
  calc ∫⁻ x in Metric.closedBall x₀ S,
        ∏ j : Fin (n + 2),
          (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
            (1 / ((n : ℝ) + 1)) ∂volume
      ≤ ∫⁻ x in Metric.closedBall x₀ S,
          ∑ Ω : Fin (n + 2) → G,
            ∏ j : Fin (n + 2),
              (∑ i ∈ sub j (Ω j), c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((n : ℝ) + 1)) ∂volume := lintegral_mono hpt
    _ = ∑ Ω : Fin (n + 2) → G,
          ∫⁻ x in Metric.closedBall x₀ S,
            ∏ j : Fin (n + 2),
              (∑ i ∈ sub j (Ω j), c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((n : ℝ) + 1)) ∂volume := by
        refine lintegral_finsetSum _ fun Ω _ ↦ ?_
        refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
        refine (Finset.measurable_sum _ fun i _ ↦ ?_).pow_const _
        refine measurable_const.mul (measurable_const.indicator ?_)
        exact (isClosed_le (by fun_prop) continuous_const).measurableSet
    _ ≤ ∑ _Ω : Fin (n + 2) → G,
          ENNReal.ofReal (C₀ * S ^ ε) *
            ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) :=
        Finset.sum_le_sum fun Ω _ ↦ hterm Ω
    _ = ENNReal.ofReal (((Fintype.card (Fin (n + 2) → G) : ℝ) * C₀) * S ^ ε) *
          ∏ j : Fin (n + 2), (∑ i ∈ s j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_assoc (Fintype.card (Fin (n + 2) → G) : ℝ),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Rescaled $\nu$-transverse multilinear Kakeya inequality for tubes of uniform radius $r > 0$
inside a ball of radius $r \cdot S$. -/
theorem multilinearKakeya_euclid_radius {d : ℕ} (hd : 2 ≤ d) {ν ε : ℝ} (hν : 0 < ν)
    (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (r S : ℝ), 0 < r → 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Fin d → Finset ι)
        (a v : Fin d → ι → EuclideanSpace ℝ (Fin d)) (c : Fin d → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1) →
        (∀ f : Fin d → ι, (∀ j, f j ∈ s j) →
          ν ≤ |(dirMatrix (fun j ↦ v j (f j))).det|) →
        ∫⁻ x in Metric.closedBall x₀ (r * S),
            ∏ j : Fin d,
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) r).indicator 1 x) ^
                (1 / ((d : ℝ) - 1)) ∂volume ≤
          ENNReal.ofReal (r ^ d * C * S ^ ε) *
            ∏ j : Fin d, (∑ i ∈ s j, c j i) ^ (1 / ((d : ℝ) - 1)) := by
  obtain ⟨C, hC, hmk⟩ := multilinearKakeya_euclid hd hν hε
  refine ⟨C, hC, fun r S hr hS x₀ ι s a v c hv hdet ↦ ?_⟩
  rw [← lintegral_indicator measurableSet_closedBall, lintegral_comp_smul_pos hr]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hcongr :
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (Metric.closedBall x₀ (r * S)).indicator
          (fun x ↦ ∏ j : Fin d,
            (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) r).indicator 1 x) ^
              (1 / ((d : ℝ) - 1))) (r • y) ∂volume =
      ∫⁻ y in Metric.closedBall (r⁻¹ • x₀) S,
        ∏ j : Fin d,
          (∑ i ∈ s j, c j i * (euclidTube (r⁻¹ • a j i) (v j i) 1).indicator 1 y) ^
            (1 / ((d : ℝ) - 1)) ∂volume := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    have hball : r • y ∈ Metric.closedBall x₀ (r * S) ↔
        y ∈ Metric.closedBall (r⁻¹ • x₀) S := by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      have hsub : r • y - x₀ = r • (y - r⁻¹ • x₀) := by
        rw [smul_sub, smul_inv_smul₀ hr.ne']
      rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_iff_right₀ hr
    have htube : ∀ j i, r • y ∈ euclidTube (a j i) (v j i) r ↔
        y ∈ euclidTube (r⁻¹ • a j i) (v j i) 1 := by
      intro j i
      simp only [euclidTube, Set.mem_ofPred_eq]
      have h1 : r • y - a j i = r • (y - r⁻¹ • a j i) := by
        rw [smul_sub, smul_inv_smul₀ hr.ne']
      have hsub : (r • y - a j i) - inner ℝ (r • y - a j i) (v j i) • v j i =
          r • ((y - r⁻¹ • a j i) - inner ℝ (y - r⁻¹ • a j i) (v j i) • v j i) := by
        rw [h1, real_inner_smul_left, mul_smul, ← smul_sub]
      rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]
      exact ⟨fun h ↦ (mul_le_iff_le_one_right hr).mp h,
        fun h ↦ (mul_le_iff_le_one_right hr).mpr h⟩
    by_cases hy : y ∈ Metric.closedBall (r⁻¹ • x₀) S
    · rw [Set.indicator_of_mem (hball.mpr hy), Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun j _ ↦
        congrArg (· ^ _) <| Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases ht : y ∈ euclidTube (r⁻¹ • a j i) (v j i) 1
      · rw [Set.indicator_of_mem ((htube j i).mpr ht), Set.indicator_of_mem ht]; rfl
      · rw [Set.indicator_of_notMem (mt (htube j i).mp ht), Set.indicator_of_notMem ht]
    · rw [Set.indicator_of_notMem (mt hball.mp hy), Set.indicator_of_notMem hy]
  rw [hcongr]
  calc ENNReal.ofReal (r ^ d) * _
      ≤ ENNReal.ofReal (r ^ d) *
          (ENNReal.ofReal (C * S ^ ε) *
            ∏ j : Fin d, (∑ i ∈ s j, c j i) ^ (1 / ((d : ℝ) - 1))) := by
        gcongr
        exact hmk S hS (r⁻¹ • x₀) s (fun j i ↦ r⁻¹ • a j i) v c hv hdet
    _ = ENNReal.ofReal (r ^ d * C * S ^ ε) *
          ∏ j : Fin d, (∑ i ∈ s j, c j i) ^ (1 / ((d : ℝ) - 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end GeneralMultilinearKakeya

end MeasureTheory
