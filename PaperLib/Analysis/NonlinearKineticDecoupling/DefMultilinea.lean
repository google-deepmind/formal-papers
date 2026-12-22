module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Continuous Loomis–Whitney and Multilinear Kakeya Inequalities

Pure-proof under standard Lean axioms of the continuous Loomis–Whitney projection inequality on
$\mathbb{R}^n$
($n = k + 2 \ge 2$) via Fubini and iterated Hölder inequalities, Guth's (2015) scale-induction
proof of the $R^\varepsilon$ coordinate-aligned multilinear Kakeya inequality, and its extension
to $\nu$-transverse families of paraboloid normal tubes in $\mathbb{R}^{m + 1}$ via angular
partitioning and linear change of variables.

## Main declarations

* `MeasureTheory.def_linteg_prod_rpow_le`: equal-exponent multilinear Hölder inequality in `ℝ≥0∞`.
* `MeasureTheory.lintegral_loomisWhitney`: continuous Loomis–Whitney bound on `Fin (k + 2) → ℝ`.
* `MeasureTheory.coordTube`, `MeasureTheory.piHalfOpenCube`,
  `MeasureTheory.lintegral_coordTube_prod_le_pow`, `MeasureTheory.lintegral_coordTube_prod_le_rpow`:
  Guth's scale-induction and $R^\varepsilon$ coordinate-aligned multilinear Kakeya inequalities.
* `MeasureTheory.paraboloidNormalDir`, `MeasureTheory.paraboloidNormalMatrix`,
  `MeasureTheory.paraboloidNormalTube`, `MeasureTheory.lintegral_paraboloidNormalTube_prod_le`:
  $\nu$-transverse multilinear Kakeya inequality for paraboloid normal tubes on
  `EuclideanSpace ℝ (Fin (m + 1))`.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal BigOperators

section LoomisWhitney

/-- Equal-exponent multilinear Hölder inequality on a measure space `(X, μ)`: for `m + 1`
a.e.-measurable functions `f : Fin (m + 1) → X → ℝ≥0∞`,
`∫⁻ x, (∏ i, f i x) ^ (1 / (m + 1)) ∂μ ≤ (∏ i, ∫⁻ x, f i x ∂μ) ^ (1 / (m + 1))`. -/
theorem def_linteg_prod_rpow_le {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∀ {m : ℕ} (f : Fin (m + 1) → X → ℝ≥0∞), (∀ i, AEMeasurable (f i) μ) →
      ∫⁻ x, (∏ i : Fin (m + 1), f i x) ^ (1 / ((m + 1 : ℕ) : ℝ)) ∂μ ≤
        (∏ i : Fin (m + 1), ∫⁻ x, f i x ∂μ) ^ (1 / ((m + 1 : ℕ) : ℝ))
  | 0, f, _ => by simp
  | m + 1, f, hf => by
    let p : ℝ := ((m + 2 : ℕ) : ℝ)
    let q : ℝ := ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < p := by dsimp [p]; positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨by dsimp [p]; push_cast; linarith, by
        dsimp [p, q]; field_simp [hp_pos.ne', hm1_pos.ne']; push_cast; ring⟩
    let g₁ : X → ℝ≥0∞ := fun x ↦ f 0 x ^ (1 / p)
    let g₂ : X → ℝ≥0∞ := fun x ↦ (∏ i : Fin (m + 1), f i.succ x) ^ (1 / p)
    have hg₁ : AEMeasurable g₁ μ := (hf 0).pow_const _
    have hg₂ : AEMeasurable g₂ μ :=
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ hf i.succ).pow_const _
    have hsplit : ∀ x, (∏ i : Fin (m + 2), f i x) ^ (1 / p) = g₁ x * g₂ x := fun x ↦ by
      rw [Fin.prod_univ_succ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    simp_rw [show ((m + 1 + 1 : ℕ) : ℝ) = p from rfl, hsplit]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg₁ hg₂
    have h1 : (∫⁻ x, g₁ x ^ p ∂μ) ^ (1 / p) = (∫⁻ x, f 0 x ∂μ) ^ (1 / p) := by
      congr 1; exact lintegral_congr fun x ↦ by
        dsimp [g₁]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hq_exp : (1 / p) * q = 1 / ((m + 1 : ℕ) : ℝ) := by
      dsimp [p, q]; field_simp [hp_pos.ne', hm1_pos.ne']
    have h2 : ∫⁻ x, g₂ x ^ q ∂μ ≤
        (∏ i : Fin (m + 1), ∫⁻ x, f i.succ x ∂μ) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
      have heq : ∀ x, g₂ x ^ q =
          (∏ i : Fin (m + 1), f i.succ x) ^ (1 / ((m + 1 : ℕ) : ℝ)) := fun x ↦ by
        dsimp [g₂]; rw [← ENNReal.rpow_mul, hq_exp]
      simp_rw [heq]; exact def_linteg_prod_rpow_le μ (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have h2_pow : (∫⁻ x, g₂ x ^ q ∂μ) ^ (1 / q) ≤
        (∏ i : Fin (m + 1), ∫⁻ x, f i.succ x ∂μ) ^ (1 / p) := by
      have hq_inv_nn : (0 : ℝ) ≤ 1 / q := by dsimp [q]; positivity
      refine (ENNReal.rpow_le_rpow h2 hq_inv_nn).trans_eq ?_
      rw [← ENNReal.rpow_mul]; congr 1; dsimp [p, q]; field_simp [hp_pos.ne', hm1_pos.ne']
    calc ∫⁻ x, g₁ x * g₂ x ∂μ
        ≤ (∫⁻ x, g₁ x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g₂ x ^ q ∂μ) ^ (1 / q) := hhold
      _ ≤ (∫⁻ x, f 0 x ∂μ) ^ (1 / p) *
            (∏ i : Fin (m + 1), ∫⁻ x, f i.succ x ∂μ) ^ (1 / p) := by
          rw [h1]; exact mul_le_mul_right h2_pow _
      _ = (∏ i : Fin (m + 2), ∫⁻ x, f i x ∂μ) ^ (1 / p) := by
          conv_rhs => rw [Fin.prod_univ_succ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Measurability of `Fin.removeNth j` on `Fin (n + 1) → ℝ`. -/
private lemma measurable_fin_removeNth {n : ℕ} (j : Fin (n + 1)) :
    Measurable (Fin.removeNth (α := fun _ : Fin (n + 1) ↦ ℝ) j) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (j.succAbove i)

/-- Measurability of `Fin.cons` as a map `ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ)`. -/
private lemma measurable_fin_cons {n : ℕ} :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) p.1 p.2) :=
  Measurable.of_eval fun i ↦ Fin.cases measurable_fst
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

/-- Fubini factorization for `Fin (n + 1) → ℝ` splitting off the `0`-th coordinate. -/
private lemma lintegral_pi_fin_succ {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x : Fin (n + 1) → ℝ, g x ∂volume =
      ∫⁻ y : Fin n → ℝ, ∫⁻ t : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) t y) ∂volume ∂volume := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h1 : ∫⁻ x : Fin (n + 1) → ℝ, g x ∂volume =
      ∫⁻ p : ℝ × (Fin n → ℝ), g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) ∂volume := by
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun x ↦ ?_; congr 1; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [h1, Measure.volume_eq_prod]
  exact lintegral_prod_symm
    (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
    (hg.comp measurable_fin_cons).aemeasurable

/-- Continuous **Loomis–Whitney inequality** on `Fin (k + 2) → ℝ` (`n = k + 2 ≥ 2`):
`∫⁻ x, (∏ j, f j (Fin.removeNth j x)) ^ (1 / (k + 1)) ≤ (∏ j, ∫⁻ y, f j y) ^ (1 / (k + 1))`. -/
theorem lintegral_loomisWhitney :
    ∀ {k : ℕ} (f : Fin (k + 2) → (Fin (k + 1) → ℝ) → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin (k + 2) → ℝ,
          (∏ j : Fin (k + 2), f j (Fin.removeNth j x)) ^ (1 / ((k + 1 : ℕ) : ℝ)) ∂volume ≤
        (∏ j : Fin (k + 2), ∫⁻ y : Fin (k + 1) → ℝ, f j y ∂volume) ^ (1 / ((k + 1 : ℕ) : ℝ))
  | 0, f, hf => by
    simp only [zero_add, Nat.cast_one, div_one, ENNReal.rpow_one]
    have hmeas : Measurable (fun x : Fin 2 → ℝ ↦ ∏ j : Fin 2, f j (Fin.removeNth j x)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j).comp (measurable_fin_removeNth j)
    rw [lintegral_pi_fin_succ _ hmeas]
    have hcons : ∀ (y : Fin 1 → ℝ) (t : ℝ),
        (∏ j : Fin 2, f j (Fin.removeNth j (Fin.cons (α := fun _ ↦ ℝ) t y))) =
          f 0 y * f 1 (fun _ ↦ t) := fun y t ↦ by
      rw [Fin.prod_univ_two]; congr 1
      exact congrArg (f 1) (funext fun i ↦ by fin_cases i; rfl)
    simp_rw [hcons]
    have h1 : ∫⁻ t : ℝ, f 1 (fun _ ↦ t) ∂volume = ∫⁻ y : Fin 1 → ℝ, f 1 y ∂volume := by
      have hmp1 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      rw [← hmp1.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
      exact lintegral_congr fun y ↦ congrArg (f 1) (funext fun i ↦ by fin_cases i; rfl)
    have hf1m : Measurable (fun t : ℝ ↦ f 1 (fun _ ↦ t)) :=
      (hf 1).comp (Measurable.of_eval fun _ ↦ measurable_id)
    simp_rw [lintegral_const_mul _ hf1m, h1]; rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_two]
  | k + 1, f, hf => by
    let p : ℝ := ((k + 2 : ℕ) : ℝ)
    let q : ℝ := ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < p := by dsimp [p]; positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨by dsimp [p]; push_cast; linarith, by
        dsimp [p, q]; field_simp [hp_pos.ne', hk1_pos.ne']; push_cast; ring⟩
    have hmeas_all : Measurable (fun x : Fin (k + 3) → ℝ ↦
        (∏ j : Fin (k + 3), f j (Fin.removeNth j x)) ^ (1 / p)) :=
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (hf j).comp (measurable_fin_removeNth j)).pow_const _
    rw [show ((k + 1 + 1 : ℕ) : ℝ) = p from rfl, lintegral_pi_fin_succ _ hmeas_all]
    let G : Fin (k + 2) → (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
      fun i u ↦ ∫⁻ t : ℝ, f i.succ (Fin.cons (α := fun _ ↦ ℝ) t u) ∂volume
    have hG_meas : ∀ i, Measurable (G i) := fun i ↦
      ((hf i.succ).comp measurable_fin_cons).lintegral_prod_left'
    have hinner : ∀ y : Fin (k + 2) → ℝ,
        ∫⁻ t : ℝ, (∏ j : Fin (k + 3),
          f j (Fin.removeNth j (Fin.cons (α := fun _ ↦ ℝ) t y))) ^ (1 / p) ∂volume ≤
          f 0 y ^ (1 / p) * (∏ i : Fin (k + 2), G i (Fin.removeNth i y)) ^ (1 / p) := by
      intro y
      have heq : ∀ t : ℝ,
          (∏ j : Fin (k + 3),
            f j (Fin.removeNth j (Fin.cons (α := fun _ ↦ ℝ) t y))) ^ (1 / p) =
          f 0 y ^ (1 / p) *
            (∏ i : Fin (k + 2),
              f i.succ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth i y))) ^ (1 / p) := fun t ↦ by
        rw [Fin.prod_univ_succ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; congr 2
        exact Finset.prod_congr rfl fun i _ ↦ congrArg (f i.succ)
          (Fin.cons_comp_succ_succAbove t y i)
      simp_rw [heq]
      rw [lintegral_const_mul _ ((Finset.measurable_prod Finset.univ fun i _ ↦
        (hf i.succ).comp (measurable_fin_cons.comp
          (measurable_id.prodMk measurable_const))).pow_const _)]
      exact mul_le_mul_right (def_linteg_prod_rpow_le volume
        (fun i t ↦ f i.succ (Fin.cons (α := fun _ ↦ ℝ) t (Fin.removeNth i y)))
        (fun i ↦ ((hf i.succ).comp (measurable_fin_cons.comp
          (measurable_id.prodMk measurable_const))).aemeasurable)) _
    have hstep1 := lintegral_mono (μ := (volume : Measure (Fin (k + 2) → ℝ))) hinner
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      ((hf 0).pow_const (1 / p)).aemeasurable
      ((Finset.measurable_prod Finset.univ fun i _ ↦
        (hG_meas i).comp (measurable_fin_removeNth i)).pow_const (1 / p)).aemeasurable
    have hpart1 : (∫⁻ y, (f 0 y ^ (1 / p)) ^ p ∂volume) ^ (1 / p) =
        (∫⁻ y, f 0 y ∂volume) ^ (1 / p) := by
      congr 1; exact lintegral_congr fun y ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hq_exp : (1 / p) * q = 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp [p, q]; field_simp [hp_pos.ne', hk1_pos.ne']
    have hIH := lintegral_loomisWhitney G hG_meas
    have hpart2 : (∫⁻ y : Fin (k + 2) → ℝ,
          ((∏ i : Fin (k + 2), G i (Fin.removeNth i y)) ^ (1 / p)) ^ q ∂volume) ^ (1 / q) ≤
        (∏ i : Fin (k + 2), ∫⁻ y : Fin (k + 2) → ℝ, f i.succ y ∂volume) ^ (1 / p) := by
      have heq : ∀ y : Fin (k + 2) → ℝ,
          ((∏ i : Fin (k + 2), G i (Fin.removeNth i y)) ^ (1 / p)) ^ q =
          (∏ i : Fin (k + 2), G i (Fin.removeNth i y)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := fun y ↦ by
        rw [← ENNReal.rpow_mul, hq_exp]
      simp_rw [heq]
      refine (ENNReal.rpow_le_rpow hIH (by dsimp [q]; positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul,
        show (1 / ((k + 1 : ℕ) : ℝ)) * (1 / q) = 1 / p by
          dsimp [p, q]; field_simp [hp_pos.ne', hk1_pos.ne']]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (lintegral_pi_fin_succ (f i.succ) (hf i.succ)).symm
    calc ∫⁻ y : Fin (k + 2) → ℝ, ∫⁻ t, (∏ j : Fin (k + 3),
            f j (Fin.removeNth j (Fin.cons (α := fun _ ↦ ℝ) t y))) ^ (1 / p) ∂volume ∂volume
        ≤ ∫⁻ y : Fin (k + 2) → ℝ,
            f 0 y ^ (1 / p) * (∏ i : Fin (k + 2), G i (Fin.removeNth i y)) ^ (1 / p) ∂volume :=
          hstep1
      _ ≤ (∫⁻ y : Fin (k + 2) → ℝ, (f 0 y ^ (1 / p)) ^ p ∂volume) ^ (1 / p) *
            (∫⁻ y : Fin (k + 2) → ℝ,
              ((∏ i : Fin (k + 2), G i (Fin.removeNth i y)) ^ (1 / p)) ^ q ∂volume) ^ (1 / q) :=
          hhold
      _ ≤ (∫⁻ y, f 0 y ∂volume) ^ (1 / p) *
            (∏ i : Fin (k + 2), ∫⁻ y, f i.succ y ∂volume) ^ (1 / p) := by
          rw [hpart1]; exact mul_le_mul_right hpart2 _
      _ = (∏ j : Fin (k + 3), ∫⁻ y, f j y ∂volume) ^ (1 / p) := by
          conv_rhs => rw [Fin.prod_univ_succ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

end LoomisWhitney

section CoordTubeKakeya

/-- Coordinate-aligned infinite tube in `Fin n → ℝ` centered along the line
`x i = a i + v i * x j` (`i ≠ j`) with transverse `ℓ^∞` radius `r`. -/
def coordTube {n : ℕ} (j : Fin n) (a v : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, i ≠ j → |x i - (a i + v i * x j)| ≤ r}

/-- Definitional unfolding of `coordTube`. -/
lemma coordTube_def {n : ℕ} (j : Fin n) (a v : Fin n → ℝ) (r : ℝ) :
    coordTube j a v r = {x | ∀ i : Fin n, i ≠ j → |x i - (a i + v i * x j)| ≤ r} := rfl

/-- Membership characterization for `coordTube`. -/
@[simp, grind =]
lemma mem_coordTube_iff {n : ℕ} {j : Fin n} {a v x : Fin n → ℝ} {r : ℝ} :
    x ∈ coordTube j a v r ↔ ∀ i : Fin n, i ≠ j → |x i - (a i + v i * x j)| ≤ r := Iff.rfl

/-- Every coordinate-aligned tube `coordTube j a v r` is measurable. -/
lemma measurableSet_coordTube {n : ℕ} (j : Fin n) (a v : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (coordTube j a v r) := by
  rw [show coordTube j a v r =
    ⋂ i : Fin n, ⋂ (_ : i ≠ j), {x : Fin n → ℝ | |x i - (a i + v i * x j)| ≤ r} by
      ext x; simp [coordTube]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (isClosed_le
    ((continuous_apply i).sub (continuous_const.add (continuous_const.mul
      (continuous_apply j)))).abs continuous_const).measurableSet

/-- Half-open axis-parallel box `∏ i, [origin i, origin i + side)` in `Fin n → ℝ`. -/
def piHalfOpenCube {n : ℕ} (origin : Fin n → ℝ) (side : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i : Fin n ↦ Set.Ico (origin i) (origin i + side)

/-- Definitional unfolding of `piHalfOpenCube`. -/
lemma piHalfOpenCube_def {n : ℕ} (origin : Fin n → ℝ) (side : ℝ) :
    piHalfOpenCube origin side =
      Set.univ.pi fun i : Fin n ↦ Set.Ico (origin i) (origin i + side) := rfl

/-- Membership characterization for `piHalfOpenCube`. -/
@[simp, grind =]
lemma mem_piHalfOpenCube_iff {n : ℕ} {origin x : Fin n → ℝ} {side : ℝ} :
    x ∈ piHalfOpenCube origin side ↔ ∀ i : Fin n, origin i ≤ x i ∧ x i < origin i + side := by
  simp [piHalfOpenCube, Set.mem_pi, Set.mem_Ico]

/-- Every half-open coordinate box `piHalfOpenCube origin side` is measurable. -/
lemma measurableSet_piHalfOpenCube {n : ℕ} (origin : Fin n → ℝ) (side : ℝ) :
    MeasurableSet (piHalfOpenCube origin side) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Lebesgue volume of `piHalfOpenCube origin side` for `0 ≤ side`. -/
lemma volume_piHalfOpenCube {n : ℕ} (origin : Fin n → ℝ) {side : ℝ} (hs : 0 ≤ side) :
    volume (piHalfOpenCube origin side) = ENNReal.ofReal (side ^ n) := by
  rw [piHalfOpenCube, volume_pi_pi]; simp [ENNReal.ofReal_pow hs]

/-- On a cube `Q` of side `side ≤ M`, any coordinate tube of radius `1` with slope `|v i| ≤ M⁻¹`
lies inside a `Fin.removeNth j`-cylinder of radius `2`. -/
private lemma coordTube_subset_removeNth_box {n : ℕ} {j : Fin (n + 1)}
    {a v origin : Fin (n + 1) → ℝ} {M side : ℝ} (hM : 0 < M) (hside : side ≤ M)
    (hv : ∀ i, i ≠ j → |v i| ≤ M⁻¹) {x : Fin (n + 1) → ℝ} (hxQ : x ∈ piHalfOpenCube origin side)
    (hxT : x ∈ coordTube j a v 1) :
    Fin.removeNth j x ∈
      Set.univ.pi fun i : Fin n ↦
        Set.Icc (a (j.succAbove i) + v (j.succAbove i) * origin j - 2)
          (a (j.succAbove i) + v (j.succAbove i) * origin j + 2) := by
  intro i _
  have hne : j.succAbove i ≠ j := Fin.succAbove_ne j i
  have ht := hxT (j.succAbove i) hne
  have hxj := (mem_piHalfOpenCube_iff.mp hxQ) j
  have hdx : |x j - origin j| ≤ M := by rw [abs_of_nonneg (by linarith [hxj.1])]; linarith [hxj.2]
  have hslope : |v (j.succAbove i) * (x j - origin j)| ≤ 1 := by
    rw [abs_mul]
    calc |v (j.succAbove i)| * |x j - origin j| ≤ M⁻¹ * M :=
          mul_le_mul (hv _ hne) hdx (abs_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hdiff : |x (j.succAbove i) - (a (j.succAbove i) + v (j.succAbove i) * origin j)| ≤ 2 := by
    have hsplit : x (j.succAbove i) - (a (j.succAbove i) + v (j.succAbove i) * origin j) =
        (x (j.succAbove i) - (a (j.succAbove i) + v (j.succAbove i) * x j)) +
          v (j.succAbove i) * (x j - origin j) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
  simp only [Fin.removeNth_apply, Set.mem_Icc]
  have habs := abs_le.mp hdiff; exact ⟨by linarith, by linarith⟩

/-- If a unit-radius coordinate tube with slope `≤ M⁻¹` meets a cube `Q` of side `M ≥ 1`, then the
entire cube `Q` lies inside the concentric tube of radius `3 * M`. -/
private lemma piHalfOpenCube_subset_coordTube_three_mul {n : ℕ} {j : Fin n}
    {a v origin : Fin n → ℝ} {M : ℝ} (hM : 1 ≤ M) (hv : ∀ i, i ≠ j → |v i| ≤ M⁻¹)
    (hinter : (coordTube j a v 1 ∩ piHalfOpenCube origin M).Nonempty) :
    piHalfOpenCube origin M ⊆ coordTube j a v (3 * M) := by
  rcases hinter with ⟨x₀, hx₀T, hx₀Q⟩
  intro y hyQ i hi
  have hxi := (mem_piHalfOpenCube_iff.mp hx₀Q) i; have hyi := (mem_piHalfOpenCube_iff.mp hyQ) i
  have hxj := (mem_piHalfOpenCube_iff.mp hx₀Q) j; have hyj := (mem_piHalfOpenCube_iff.mp hyQ) j
  have hdyi : |y i - x₀ i| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdyj : |y j - x₀ j| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hM0 : 0 < M := by linarith
  have hslope : |v i * (y j - x₀ j)| ≤ 1 := by
    rw [abs_mul]
    calc |v i| * |y j - x₀ j| ≤ M⁻¹ * M :=
          mul_le_mul (hv i hi) hdyj (abs_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ hM0.ne'
  have hsplit : y i - (a i + v i * y j) =
      (y i - x₀ i) + (x₀ i - (a i + v i * x₀ j)) - v i * (y j - x₀ j) := by ring
  rw [hsplit]
  have h1 := abs_sub ((y i - x₀ i) + (x₀ i - (a i + v i * x₀ j))) (v i * (y j - x₀ j))
  have h2 := abs_add_le (y i - x₀ i) (x₀ i - (a i + v i * x₀ j))
  have h3 := hx₀T i hi; linarith

/-- Helper factoring a constant `(a ^ (k + 1))` out of a `(k + 2)`-fold product raised to
`1 / (k + 1)`. -/
private lemma prod_ofReal_pow_rpow_eq {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (f : Fin (k + 2) → ℝ≥0∞) :
    (∏ j : Fin (k + 2), ENNReal.ofReal (a ^ (k + 1)) * f j) ^ (1 / ((k + 1 : ℕ) : ℝ)) =
      ENNReal.ofReal (a ^ (k + 2)) * (∏ j : Fin (k + 2), f j) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1; rw [← ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1; rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, show ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) =
    ((k + 2 : ℕ) : ℝ) by field_simp [hk1], Real.rpow_natCast]

/-- Local Loomis–Whitney bound on a single cube of side `side ≤ M`: bounds the multilinear
coordinate-tube integral by `4 ^ (k + 2)` times the product of total weights of intersecting
tubes. -/
private lemma lintegral_coordTube_on_small_cube {k : ℕ} {M side : ℝ} (hM : 0 < M)
    (hside : side ≤ M) {ι : Fin (k + 2) → Type*} (s : ∀ j, Finset (ι j))
    (c : ∀ j, ι j → ℝ≥0∞) (a v : ∀ j, ι j → Fin (k + 2) → ℝ)
    (hv : ∀ j, ∀ t ∈ s j, ∀ i, i ≠ j → |v j t i| ≤ M⁻¹) (origin : Fin (k + 2) → ℝ) :
    ∫⁻ x in piHalfOpenCube origin side,
        (∏ j : Fin (k + 2), ∑ t ∈ s j,
          c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
        ∂volume ≤
      ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) *
        (∏ j : Fin (k + 2), ∑ t ∈ s j,
          ({t | (coordTube j (a j t) (v j t) 1 ∩ piHalfOpenCube origin side).Nonempty}).indicator
            (c j) t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  let B : ∀ j : Fin (k + 2), ι j → Set (Fin (k + 1) → ℝ) := fun j t ↦
    Set.univ.pi fun i : Fin (k + 1) ↦
      Set.Icc (a j t (j.succAbove i) + v j t (j.succAbove i) * origin j - 2)
        (a j t (j.succAbove i) + v j t (j.succAbove i) * origin j + 2)
  let g : Fin (k + 2) → (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun j u ↦
    ∑ t ∈ s j,
      ({t | (coordTube j (a j t) (v j t) 1 ∩ piHalfOpenCube origin side).Nonempty}).indicator
        (c j) t * (B j t).indicator 1 u
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    Finset.measurable_sum (s j) fun t _ ↦ measurable_const.mul
      (measurable_const.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
  have hpt : ∀ x ∈ piHalfOpenCube origin side,
      (∏ j : Fin (k + 2), ∑ t ∈ s j,
        c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
      (∏ j : Fin (k + 2), g j (Fin.removeNth j x)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro x hxQ
    refine ENNReal.rpow_le_rpow
      (Finset.prod_le_prod fun j _ ↦ Finset.sum_le_sum fun t ht ↦ ?_) (by positivity)
    by_cases hxT : x ∈ coordTube j (a j t) (v j t) 1
    · have hne : (coordTube j (a j t) (v j t) 1 ∩ piHalfOpenCube origin side).Nonempty :=
        ⟨x, hxT, hxQ⟩
      have hB : Fin.removeNth j x ∈ B j t :=
        coordTube_subset_removeNth_box hM hside (hv j t ht) hxQ hxT
      rw [Set.indicator_of_mem hxT, Set.indicator_of_mem hne, Set.indicator_of_mem hB,
        Pi.one_apply, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hxT, mul_zero]; exact zero_le
  have hvol_B : ∀ j t, volume (B j t) = ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) := fun j t ↦ by
    rw [show B j t = Set.univ.pi _ from rfl, volume_pi_pi]
    simp [show ∀ r : ℝ, r + 2 - (r - 2) = 4 from fun _ ↦ by ring,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 4)]
  have hg_int : ∀ j, ∫⁻ u : Fin (k + 1) → ℝ, g j u ∂volume =
      ENNReal.ofReal ((4 : ℝ) ^ (k + 1)) *
        ∑ t ∈ s j,
          ({t | (coordTube j (a j t) (v j t) 1 ∩ piHalfOpenCube origin side).Nonempty}).indicator
            (c j) t := fun j ↦ by
    dsimp only [g]
    rw [lintegral_finsetSum (s j) (f := fun t u ↦
      ({t | (coordTube j (a j t) (v j t) 1 ∩ piHalfOpenCube origin side).Nonempty}).indicator
        (c j) t * (B j t).indicator 1 u)
      (fun t _ ↦ measurable_const.mul
        (measurable_const.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hB_meas : MeasurableSet (B j t) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [lintegral_const_mul _ (measurable_one.indicator hB_meas),
      lintegral_indicator_one hB_meas, hvol_B, mul_comm]
  calc ∫⁻ x in piHalfOpenCube origin side,
          (∏ j : Fin (k + 2), ∑ t ∈ s j,
            c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ∂volume
      ≤ ∫⁻ x in piHalfOpenCube origin side,
          (∏ j : Fin (k + 2), g j (Fin.removeNth j x)) ^ (1 / ((k + 1 : ℕ) : ℝ)) ∂volume :=
        setLIntegral_mono' (measurableSet_piHalfOpenCube origin side) hpt
    _ ≤ ∫⁻ x : Fin (k + 2) → ℝ,
          (∏ j : Fin (k + 2), g j (Fin.removeNth j x)) ^ (1 / ((k + 1 : ℕ) : ℝ)) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ ≤ (∏ j : Fin (k + 2), ∫⁻ u : Fin (k + 1) → ℝ, g j u ∂volume) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        lintegral_loomisWhitney g hg_meas
    _ = ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j,
            ({t | (coordTube j (a j t) (v j t) 1 ∩ piHalfOpenCube origin side).Nonempty}).indicator
              (c j) t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
        simp_rw [hg_int]
        exact prod_ofReal_pow_rpow_eq (by positivity) _

/-- Covering a radius-`3 * M` coordinate tube by `3 ^ (k + 1)` translates of radius-`M` tubes
with the same slope `v`. -/
private lemma coordTube_three_mul_subset_iUnion {k : ℕ} (j : Fin (k + 2)) (a v : Fin (k + 2) → ℝ)
    {M : ℝ} :
    coordTube j a v (3 * M) ⊆
      ⋃ σ : Fin (k + 1) → Fin 3,
        coordTube j (fun i ↦ a i + Fin.insertNth (α := fun _ : Fin (k + 2) ↦ ℝ) j (0 : ℝ)
          (fun l ↦ (2 * ((σ l : ℝ) - 1)) * M) i) v M := by
  intro x hx
  have hchoose : ∀ l : Fin (k + 1), ∃ d : Fin 3,
      |x (j.succAbove l) - (a (j.succAbove l) + 2 * ((d : ℝ) - 1) * M +
        v (j.succAbove l) * x j)| ≤ M := by
    intro l
    set u := x (j.succAbove l) - (a (j.succAbove l) + v (j.succAbove l) * x j)
    have hu : |u| ≤ 3 * M := hx (j.succAbove l) (Fin.succAbove_ne j l)
    have habs := abs_le.mp hu
    by_cases h1 : u ≤ -M
    · refine ⟨0, ?_⟩
      have heq : x (j.succAbove l) - (a (j.succAbove l) + 2 * (((0 : Fin 3) : ℝ) - 1) * M +
          v (j.succAbove l) * x j) = u + 2 * M := by dsimp [u]; simp; ring
      rw [heq, abs_le]; exact ⟨by linarith, by linarith⟩
    · by_cases h2 : u ≤ M
      · refine ⟨1, ?_⟩
        have heq : x (j.succAbove l) - (a (j.succAbove l) + 2 * (((1 : Fin 3) : ℝ) - 1) * M +
            v (j.succAbove l) * x j) = u := by dsimp [u]; simp
        rw [heq, abs_le]; exact ⟨by linarith, by linarith⟩
      · refine ⟨2, ?_⟩
        have heq : x (j.succAbove l) - (a (j.succAbove l) + 2 * (((2 : Fin 3) : ℝ) - 1) * M +
            v (j.succAbove l) * x j) = u - 2 * M := by
          dsimp [u]; norm_num; ring
        rw [heq, abs_le]; exact ⟨by linarith, by linarith⟩
  choose σ hσ using hchoose
  refine Set.mem_iUnion.mpr ⟨σ, fun i hi ↦ ?_⟩
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
  simpa [Fin.insertNth_apply_succAbove] using hσ l

/-- Disjoint grid partition of `piHalfOpenCube origin (N * M)` into `N ^ n` subcubes of side
`M`. -/
private lemma piHalfOpenCube_eq_iUnion_grid {n : ℕ} (origin : Fin n → ℝ) {M : ℝ} (hM : 0 < M)
    (N : ℕ) :
    piHalfOpenCube origin ((N : ℝ) * M) =
      ⋃ b : Fin n → Fin N,
        piHalfOpenCube (fun i ↦ origin i + (b i : ℝ) * M) M := by
  ext x
  simp only [mem_piHalfOpenCube_iff, Set.mem_iUnion]
  constructor
  · intro hx
    have hchoose : ∀ i : Fin n, ∃ bi : Fin N,
        origin i + (bi : ℝ) * M ≤ x i ∧ x i < origin i + (bi : ℝ) * M + M := by
      intro i
      have h0 : 0 ≤ (x i - origin i) / M := div_nonneg (by linarith [(hx i).1]) hM.le
      have hlt : (x i - origin i) / M < (N : ℝ) := (div_lt_iff₀ hM).mpr (by linarith [(hx i).2])
      have hfl_lt : ⌊(x i - origin i) / M⌋₊ < N := (Nat.floor_lt h0).mpr hlt
      refine ⟨⟨⌊(x i - origin i) / M⌋₊, hfl_lt⟩, ?_, ?_⟩
      · have hle := (le_div_iff₀ hM).mp (Nat.floor_le h0); linarith
      · have hgt := (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one ((x i - origin i) / M)); linarith
    choose b hb using hchoose
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩ i
    have hbi_ge : (0 : ℝ) ≤ (b i : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM.le
    have hbi_le : ((b i : ℝ) + 1) * M ≤ (N : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (b i).isLt) hM.le
    exact ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩

private lemma pairwiseDisjoint_piHalfOpenCube_grid {n : ℕ} (origin : Fin n → ℝ) {M : ℝ}
    (hM : 0 < M) (N : ℕ) :
    Pairwise fun b₁ b₂ : Fin n → Fin N ↦
      Disjoint (piHalfOpenCube (fun i ↦ origin i + (b₁ i : ℝ) * M) M)
        (piHalfOpenCube (fun i ↦ origin i + (b₂ i : ℝ) * M) M) := by
  intro b₁ b₂ hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have h1 := (mem_piHalfOpenCube_iff.mp hx₁) i
  have h2 := (mem_piHalfOpenCube_iff.mp hx₂) i
  rcases (Fin.val_ne_of_ne hi).lt_or_gt with hlt | hgt
  · have hle : ((b₁ i : ℝ) + 1) * M ≤ (b₂ i : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hM.le
    linarith
  · have hle : ((b₂ i : ℝ) + 1) * M ≤ (b₁ i : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hM.le
    linarith

/-- Change of variables `y = M • z` on `Fin n → ℝ` for `setLIntegral`. -/
private lemma lintegral_piHalfOpenCube_smul {n : ℕ} (origin : Fin n → ℝ) {M side : ℝ}
    (hM : 0 < M) (F : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ y in piHalfOpenCube origin (side * M), F y ∂volume =
      ENNReal.ofReal (M ^ n) *
        ∫⁻ z in piHalfOpenCube (fun i ↦ M⁻¹ * origin i) side, F (fun i ↦ M * z i) ∂volume := by
  let S : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero M hM.ne').toMeasurableEquiv
  have hS : ∀ z i, S z i = M * z i := fun _ _ ↦ rfl
  have hmap : Measure.map S (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal (M⁻¹ ^ n) • volume := by
    have hsm : (S : (Fin n → ℝ) → (Fin n → ℝ)) =
        (LinearMap.lsmul ℝ (Fin n → ℝ) M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl
    have hdet : LinearMap.det (LinearMap.lsmul ℝ (Fin n → ℝ) M) = M ^ n := by
      rw [show LinearMap.lsmul ℝ (Fin n → ℝ) M = M • LinearMap.id by ext; simp,
        LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
    have hne : LinearMap.det (LinearMap.lsmul ℝ (Fin n → ℝ) M) ≠ 0 := by rw [hdet]; positivity
    rw [hsm, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hne, hdet,
      abs_inv, abs_of_pos (pow_pos hM n), inv_pow]
  have hpre : S ⁻¹' piHalfOpenCube origin (side * M) =
      piHalfOpenCube (fun i ↦ M⁻¹ * origin i) side := by
    ext z; simp only [Set.mem_preimage, mem_piHalfOpenCube_iff, hS]
    refine forall_congr' fun i ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
      have h2' := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hM)
      rw [inv_mul_cancel_left₀ hM.ne'] at h1' h2'
      rw [mul_add, mul_comm side M, inv_mul_cancel_left₀ hM.ne'] at h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' := mul_le_mul_of_nonneg_left h1 hM.le
      have h2' := mul_lt_mul_of_pos_left h2 hM
      rw [mul_inv_cancel_left₀ hM.ne'] at h1'
      rw [mul_add, mul_inv_cancel_left₀ hM.ne', mul_comm M side] at h2'
      exact ⟨h1', h2'⟩
  have h1 : ∫⁻ z in piHalfOpenCube (fun i ↦ M⁻¹ * origin i) side, F (S z) ∂volume =
      ENNReal.ofReal (M⁻¹ ^ n) * ∫⁻ y in piHalfOpenCube origin (side * M), F y ∂volume := by
    rw [← hpre, ← lintegral_map_equiv F S,
      ← Measure.restrict_map S.measurable (measurableSet_piHalfOpenCube _ _), hmap,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [show (fun z ↦ F (fun i ↦ M * z i)) = (fun z ↦ F (S z)) from rfl, h1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hM.ne', one_pow,
    ENNReal.ofReal_one, one_mul]

/-- **Guth's (2015) scale-induction Multilinear Kakeya inequality** on `Fin (k + 2) → ℝ`:
for every `M ≥ 1` and `step : ℕ`, if every tube in family `j` has radius `1` and slope bounded by
`M⁻¹` relative to coordinate axis `j`, then on any cube of side `M ^ step`,
`∫⁻ (∏_j ∑_t c_{j,t} 1_{T_{j,t}})^{1/(k+1)} ≤ 12^{(k+2)(step+1)} (∏_j ∑_t c_{j,t})^{1/(k+1)}`. -/
theorem lintegral_coordTube_prod_le_pow {k : ℕ} {M : ℕ} (hM : 1 ≤ M) :
    ∀ (step : ℕ) {ι : Fin (k + 2) → Type*} (s : ∀ j, Finset (ι j))
      (c : ∀ j, ι j → ℝ≥0∞) (a v : ∀ j, ι j → Fin (k + 2) → ℝ),
      (∀ j, ∀ t ∈ s j, ∀ i, i ≠ j → |v j t i| ≤ (M : ℝ)⁻¹) →
      ∀ (origin : Fin (k + 2) → ℝ),
      ∫⁻ x in piHalfOpenCube origin ((M : ℝ) ^ step),
          (∏ j : Fin (k + 2), ∑ t ∈ s j,
            c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ∂volume ≤
        ENNReal.ofReal ((12 : ℝ) ^ ((k + 2) * (step + 1))) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ))
  | 0, ι, s, c, a, v, hv, origin => by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
    rw [pow_zero]
    have hloc := lintegral_coordTube_on_small_cube hM0 hM1 s c a v hv origin
    refine hloc.trans (mul_le_mul' ?_ ?_)
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [zero_add, mul_one]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    · refine ENNReal.rpow_le_rpow
        (Finset.prod_le_prod fun j _ ↦ Finset.sum_le_sum fun t _ ↦
          Set.indicator_le_self _ _ t)
        (by positivity)
  | step + 1, ι, s, c, a, v, hv, origin => by
    classical
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
    let N : ℕ := M ^ step
    have hside_eq : (M : ℝ) ^ (step + 1) = (N : ℝ) * (M : ℝ) := by
      dsimp [N]; push_cast; rw [pow_succ]
    let Q : (Fin (k + 2) → Fin N) → Set (Fin (k + 2) → ℝ) :=
      fun b ↦ piHalfOpenCube (fun i ↦ origin i + (b i : ℝ) * (M : ℝ)) (M : ℝ)
    let F₁ : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun x ↦
      (∏ j : Fin (k + 2), ∑ t ∈ s j,
        c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
    let F₃ : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun x ↦
      (∏ j : Fin (k + 2), ∑ t ∈ s j,
        c j t * (coordTube j (a j t) (v j t) (3 * (M : ℝ))).indicator 1 x) ^
          (1 / ((k + 1 : ℕ) : ℝ))
    have hpart : piHalfOpenCube origin ((M : ℝ) ^ (step + 1)) = ⋃ b : Fin (k + 2) → Fin N, Q b := by
      rw [hside_eq]; exact piHalfOpenCube_eq_iUnion_grid origin hM0 N
    have hdisj : Pairwise fun b₁ b₂ ↦ Disjoint (Q b₁) (Q b₂) :=
      pairwiseDisjoint_piHalfOpenCube_grid origin hM0 N
    have hQ_meas : ∀ b, MeasurableSet (Q b) := fun b ↦ measurableSet_piHalfOpenCube _ _
    have hstep_b : ∀ b : Fin (k + 2) → Fin N,
        ∫⁻ x in Q b, F₁ x ∂volume ≤
          ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) * ENNReal.ofReal (((M : ℝ) ^ (k + 2))⁻¹) *
            ∫⁻ y in Q b, F₃ y ∂volume := by
      intro b
      have hloc := lintegral_coordTube_on_small_cube hM0 le_rfl s c a v hv
        (fun i ↦ origin i + (b i : ℝ) * (M : ℝ))
      let C_b : ℝ≥0∞ :=
        (∏ j : Fin (k + 2), ∑ t ∈ s j,
          ({t | (coordTube j (a j t) (v j t) 1 ∩ Q b).Nonempty}).indicator (c j) t) ^
            (1 / ((k + 1 : ℕ) : ℝ))
      have hconst_le : ∀ y ∈ Q b, C_b ≤ F₃ y := by
        intro y hy
        refine ENNReal.rpow_le_rpow
          (Finset.prod_le_prod fun j _ ↦ Finset.sum_le_sum fun t ht ↦ ?_) (by positivity)
        by_cases hinter : (coordTube j (a j t) (v j t) 1 ∩ Q b).Nonempty
        · have hy3 : y ∈ coordTube j (a j t) (v j t) (3 * (M : ℝ)) :=
            piHalfOpenCube_subset_coordTube_three_mul hM1 (hv j t ht) hinter hy
          rw [Set.indicator_of_mem hinter, Set.indicator_of_mem hy3, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hinter]; exact zero_le
      have hvol : volume (Q b) = ENNReal.ofReal ((M : ℝ) ^ (k + 2)) :=
        volume_piHalfOpenCube _ hM0.le
      have hCb_int : ENNReal.ofReal ((M : ℝ) ^ (k + 2)) * C_b ≤ ∫⁻ y in Q b, F₃ y ∂volume := by
        calc ENNReal.ofReal ((M : ℝ) ^ (k + 2)) * C_b
            = ∫⁻ _ in Q b, C_b ∂volume := by rw [setLIntegral_const, hvol, mul_comm]
          _ ≤ ∫⁻ y in Q b, F₃ y ∂volume := setLIntegral_mono' (hQ_meas b) hconst_le
      have hCb_le : C_b ≤ ENNReal.ofReal (((M : ℝ) ^ (k + 2))⁻¹) * ∫⁻ y in Q b, F₃ y ∂volume := by
        have hmul := mul_le_mul_right hCb_int (ENNReal.ofReal (((M : ℝ) ^ (k + 2))⁻¹))
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul] at hmul
      exact hloc.trans ((mul_le_mul_right hCb_le _).trans_eq (mul_assoc _ _ _).symm)
    have hsum_Q : ∫⁻ x in piHalfOpenCube origin ((M : ℝ) ^ (step + 1)), F₁ x ∂volume ≤
        ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) * ENNReal.ofReal (((M : ℝ) ^ (k + 2))⁻¹) *
          ∫⁻ y in piHalfOpenCube origin ((M : ℝ) ^ (step + 1)), F₃ y ∂volume := by
      rw [hpart, lintegral_iUnion hQ_meas hdisj, lintegral_iUnion hQ_meas hdisj,
        ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hstep_b
    let shift : ∀ j : Fin (k + 2), (Fin (k + 1) → Fin 3) → Fin (k + 2) → ℝ :=
      fun j σ i ↦ Fin.insertNth (α := fun _ : Fin (k + 2) ↦ ℝ) j (0 : ℝ)
        (fun l ↦ 2 * ((σ l : ℝ) - 1) * (M : ℝ)) i
    let ι' : Fin (k + 2) → Type _ := fun j ↦ ι j × (Fin (k + 1) → Fin 3)
    let s' : ∀ j, Finset (ι' j) := fun j ↦ s j ×ˢ Finset.univ
    let c' : ∀ j, ι' j → ℝ≥0∞ := fun j p ↦ c j p.1
    let a' : ∀ j, ι' j → Fin (k + 2) → ℝ := fun j p i ↦ (M : ℝ)⁻¹ * (a j p.1 i + shift j p.2 i)
    let v' : ∀ j, ι' j → Fin (k + 2) → ℝ := fun j p ↦ v j p.1
    have hF3_le : ∀ y : Fin (k + 2) → ℝ, F₃ y ≤
        (∏ j : Fin (k + 2), ∑ p ∈ s' j,
          c' j p * (coordTube j (fun i ↦ a j p.1 i + shift j p.2 i) (v j p.1) (M : ℝ)).indicator
            1 y) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      intro y
      refine ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ ?_) (by positivity)
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hy : y ∈ coordTube j (a j t) (v j t) (3 * (M : ℝ))
      · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp
          (coordTube_three_mul_subset_iUnion j (a j t) (v j t) hy)
        have hsingle := Finset.single_le_sum (f := fun σ' : Fin (k + 1) → Fin 3 ↦
            c j t * (coordTube j (fun i ↦ a j t i + shift j σ' i) (v j t) (M : ℝ)).indicator 1 y)
          (fun _ _ ↦ zero_le) (Finset.mem_univ σ)
        simpa [hy, hσ, c', shift] using hsingle
      · simp [hy]
    have hrescale : ∀ (z : Fin (k + 2) → ℝ) (j : Fin (k + 2)) (p : ι' j),
        (fun i ↦ (M : ℝ) * z i) ∈
            coordTube j (fun i ↦ a j p.1 i + shift j p.2 i) (v j p.1) (M : ℝ) ↔
          z ∈ coordTube j (a' j p) (v' j p) 1 := by
      intro z j p
      simp only [mem_coordTube_iff, a', v']
      refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
      have hfactor : (M : ℝ) * z i - (a j p.1 i + shift j p.2 i + v j p.1 i * ((M : ℝ) * z j)) =
          (M : ℝ) * (z i - ((M : ℝ)⁻¹ * (a j p.1 i + shift j p.2 i) + v j p.1 i * z j)) := by
        field_simp [hM0.ne']
      rw [hfactor, abs_mul, abs_of_pos hM0]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hint3 : ∫⁻ y in piHalfOpenCube origin ((M : ℝ) ^ (step + 1)), F₃ y ∂volume ≤
        ENNReal.ofReal ((M : ℝ) ^ (k + 2)) *
          ∫⁻ z in piHalfOpenCube (fun i ↦ (M : ℝ)⁻¹ * origin i) ((M : ℝ) ^ step),
            (∏ j : Fin (k + 2), ∑ p ∈ s' j,
              c' j p * (coordTube j (a' j p) (v' j p) 1).indicator 1 z) ^
                (1 / ((k + 1 : ℕ) : ℝ)) ∂volume := by
      rw [pow_succ, lintegral_piHalfOpenCube_smul origin hM0 F₃]
      refine mul_le_mul_right (setLIntegral_mono' (measurableSet_piHalfOpenCube _ _) fun z _ ↦ ?_) _
      refine (hF3_le (fun i ↦ (M : ℝ) * z i)).trans_eq ?_
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hz : z ∈ coordTube j (a' j p) (v' j p) 1
      · simp [hz, (hrescale z j p).mpr hz]
      · simp [hz, mt (hrescale z j p).mp hz]
    have hIH := lintegral_coordTube_prod_le_pow hM step s' c' a' v'
      (fun j p hp i hi ↦ hv j p.1 (Finset.mem_product.mp hp).1 i hi)
      (fun i ↦ (M : ℝ)⁻¹ * origin i)
    have hsum_c' : ∀ j : Fin (k + 2), ∑ p ∈ s' j, c' j p =
        ENNReal.ofReal ((3 : ℝ) ^ (k + 1)) * ∑ t ∈ s j, c j t := fun j ↦ by
      dsimp only [s', c']
      rw [Finset.sum_product]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hprod_c' : (∏ j : Fin (k + 2), ∑ p ∈ s' j, c' j p) ^ (1 / ((k + 1 : ℕ) : ℝ)) =
        ENNReal.ofReal ((3 : ℝ) ^ (k + 2)) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      simp_rw [hsum_c']
      exact prod_ofReal_pow_rpow_eq (by positivity) _
    have hcancel : ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) * ENNReal.ofReal (((M : ℝ) ^ (k + 2))⁻¹) *
        ENNReal.ofReal ((M : ℝ) ^ (k + 2)) = ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) := by
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    have h12 : ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) *
        (ENNReal.ofReal ((12 : ℝ) ^ ((k + 2) * (step + 1))) * ENNReal.ofReal ((3 : ℝ) ^ (k + 2))) =
        ENNReal.ofReal ((12 : ℝ) ^ ((k + 2) * (step + 1 + 1))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h12_eq : (4 : ℝ) ^ (k + 2) * (3 : ℝ) ^ (k + 2) = (12 : ℝ) ^ (k + 2) := by
        rw [← mul_pow]; norm_num
      rw [show (k + 2) * (step + 1 + 1) = (k + 2) * (step + 1) + (k + 2) by ring,
        pow_add (12 : ℝ), ← h12_eq]
      ring
    calc ∫⁻ x in piHalfOpenCube origin ((M : ℝ) ^ (step + 1)), F₁ x ∂volume
        ≤ ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) * ENNReal.ofReal (((M : ℝ) ^ (k + 2))⁻¹) *
            (ENNReal.ofReal ((M : ℝ) ^ (k + 2)) *
              ∫⁻ z in piHalfOpenCube (fun i ↦ (M : ℝ)⁻¹ * origin i) ((M : ℝ) ^ step),
                (∏ j : Fin (k + 2), ∑ p ∈ s' j,
                  c' j p * (coordTube j (a' j p) (v' j p) 1).indicator 1 z) ^
                    (1 / ((k + 1 : ℕ) : ℝ)) ∂volume) :=
          hsum_Q.trans (mul_le_mul_right hint3 _)
      _ = ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) *
            ∫⁻ z in piHalfOpenCube (fun i ↦ (M : ℝ)⁻¹ * origin i) ((M : ℝ) ^ step),
              (∏ j : Fin (k + 2), ∑ p ∈ s' j,
                c' j p * (coordTube j (a' j p) (v' j p) 1).indicator 1 z) ^
                  (1 / ((k + 1 : ℕ) : ℝ)) ∂volume := by
          rw [← mul_assoc, hcancel]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (k + 2)) *
            (ENNReal.ofReal ((12 : ℝ) ^ ((k + 2) * (step + 1))) *
              (ENNReal.ofReal ((3 : ℝ) ^ (k + 2)) *
                (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ)))) := by
          refine mul_le_mul_right ?_ _; rwa [hprod_c'] at hIH
      _ = ENNReal.ofReal ((12 : ℝ) ^ ((k + 2) * (step + 1 + 1))) *
            (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal ((4 : ℝ) ^ (k + 2))), h12]

/-- **`R^ε` Coordinate-Aligned Multilinear Kakeya Inequality**: for every dimension `k + 2 ≥ 2`
and `ε > 0`, there exist `M ≥ 2` and `C > 0` such that for every `R ≥ 1` and every family of
unit-radius coordinate tubes with slopes `≤ M⁻¹`,
`∫⁻ (∏_j ∑_t c_{j,t} 1_{T_{j,t}})^{1/(k+1)} ≤ C R^ε (∏_j ∑_t c_{j,t})^{1/(k+1)}`. -/
theorem lintegral_coordTube_prod_le_rpow {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (C : ℝ), 2 ≤ M ∧ 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ {ι : Fin (k + 2) → Type*} (s : ∀ j, Finset (ι j))
        (c : ∀ j, ι j → ℝ≥0∞) (a v : ∀ j, ι j → Fin (k + 2) → ℝ),
        (∀ j, ∀ t ∈ s j, ∀ i, i ≠ j → |v j t i| ≤ (M : ℝ)⁻¹) →
        ∀ (origin : Fin (k + 2) → ℝ),
        ∫⁻ x in piHalfOpenCube origin R,
            (∏ j : Fin (k + 2), ∑ t ∈ s j,
              c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
            ∂volume ≤
          ENNReal.ofReal (C * R ^ ε) *
            (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  let M : ℕ := max 2 ⌈(12 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / ε)⌉₊
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_ge : (12 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / ε) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have h12_le_M : (12 : ℝ) ^ (k + 2) ≤ (M : ℝ) ^ ε := by
    have hpow := Real.rpow_le_rpow (by positivity) hM_ge hε.le
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hε.ne', Real.rpow_natCast] at hpow
    exact hpow
  refine ⟨M, (12 : ℝ) ^ (2 * (k + 2)), hM2, by positivity, fun {R} hR ι s c a v hv origin ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let step : ℕ := ⌈Real.log R / Real.log (M : ℝ)⌉₊
  have hstep_ge : Real.log R / Real.log (M : ℝ) ≤ (step : ℝ) := Nat.le_ceil _
  have hR_le : R ≤ (M : ℝ) ^ step := by
    rw [← Real.rpow_natCast]
    calc R = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
      _ ≤ Real.exp ((step : ℝ) * Real.log (M : ℝ)) :=
          Real.exp_le_exp.mpr ((div_le_iff₀ hlogM_pos).mp hstep_ge)
      _ = (M : ℝ) ^ (step : ℝ) := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  have hstep_le : (step : ℝ) ≤ Real.log R / Real.log (M : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hR) hlogM_pos.le)).le
  have h12_pow_le : (12 : ℝ) ^ ((k + 2) * (step + 1)) ≤ (12 : ℝ) ^ (2 * (k + 2)) * R ^ ε := by
    have hlog12_le : Real.log ((12 : ℝ) ^ (k + 2)) ≤ ε * Real.log (M : ℝ) := by
      have h := Real.log_le_log (by positivity) h12_le_M
      rwa [Real.log_rpow (by linarith)] at h
    have h12_log : (step : ℝ) * Real.log ((12 : ℝ) ^ (k + 2)) ≤
        ε * Real.log R + Real.log ((12 : ℝ) ^ (k + 2)) := by
      have h1 : (step : ℝ) * Real.log ((12 : ℝ) ^ (k + 2)) ≤
          (Real.log R / Real.log (M : ℝ) + 1) * Real.log ((12 : ℝ) ^ (k + 2)) :=
        mul_le_mul_of_nonneg_right hstep_le
          (Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 12)))
      have h2 : (Real.log R / Real.log (M : ℝ)) * Real.log ((12 : ℝ) ^ (k + 2)) ≤
          ε * Real.log R := by
        calc (Real.log R / Real.log (M : ℝ)) * Real.log ((12 : ℝ) ^ (k + 2))
            ≤ (Real.log R / Real.log (M : ℝ)) * (ε * Real.log (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog12_le
                (div_nonneg (Real.log_nonneg hR) hlogM_pos.le)
          _ = ε * Real.log R := by field_simp [hlogM_pos.ne']
      linarith
    have hexp : ((12 : ℝ) ^ (k + 2)) ^ step ≤ (12 : ℝ) ^ (k + 2) * R ^ ε := by
      calc ((12 : ℝ) ^ (k + 2)) ^ step
          = Real.exp ((step : ℝ) * Real.log ((12 : ℝ) ^ (k + 2))) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
        _ ≤ Real.exp (ε * Real.log R + Real.log ((12 : ℝ) ^ (k + 2))) :=
              Real.exp_le_exp.mpr h12_log
        _ = R ^ ε * (12 : ℝ) ^ (k + 2) := by
              rw [Real.exp_add, Real.exp_log (by positivity),
                Real.rpow_def_of_pos hR_pos, mul_comm ε]
        _ = (12 : ℝ) ^ (k + 2) * R ^ ε := mul_comm _ _
    calc (12 : ℝ) ^ ((k + 2) * (step + 1))
        = (12 : ℝ) ^ (k + 2) * ((12 : ℝ) ^ (k + 2)) ^ step := by
            rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
      _ ≤ (12 : ℝ) ^ (k + 2) * ((12 : ℝ) ^ (k + 2) * R ^ ε) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (12 : ℝ) ^ (2 * (k + 2)) * R ^ ε := by
          rw [← mul_assoc, ← pow_add, ← two_mul]
  have hsub : piHalfOpenCube origin R ⊆ piHalfOpenCube origin ((M : ℝ) ^ step) := by
    intro x hx; rw [mem_piHalfOpenCube_iff] at hx ⊢
    intro i; exact ⟨(hx i).1, (hx i).2.trans_le (by linarith)⟩
  calc ∫⁻ x in piHalfOpenCube origin R,
          (∏ j : Fin (k + 2), ∑ t ∈ s j,
            c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ∂volume
      ≤ ∫⁻ x in piHalfOpenCube origin ((M : ℝ) ^ step),
          (∏ j : Fin (k + 2), ∑ t ∈ s j,
            c j t * (coordTube j (a j t) (v j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ∂volume := lintegral_mono_set hsub
    _ ≤ ENNReal.ofReal ((12 : ℝ) ^ ((k + 2) * (step + 1))) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        lintegral_coordTube_prod_le_pow (by omega : 1 ≤ M) step s c a v hv origin
    _ ≤ ENNReal.ofReal ((12 : ℝ) ^ (2 * (k + 2)) * R ^ ε) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j, c j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal h12_pow_le) _

end CoordTubeKakeya

section ParaboloidNormalKakeya

/-- Paraboloid normal direction `(-c, 1) ∈ ℝ^{m + 1}` for a horizontal cap center `c ∈ ℝ^m`. -/
noncomputable def paraboloidNormalDir {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (1 : ℝ) fun i : Fin m ↦ -c i)

/-- Definitional unfolding of `paraboloidNormalDir`. -/
lemma paraboloidNormalDir_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    paraboloidNormalDir c = WithLp.toLp 2 (Fin.lastCases (1 : ℝ) fun i : Fin m ↦ -c i) := rfl

/-- Horizontal coordinate `i.castSucc` of `paraboloidNormalDir c` equals `-c i`. -/
@[simp, grind =] lemma paraboloidNormalDir_castSucc {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : paraboloidNormalDir c i.castSucc = -c i := by simp [paraboloidNormalDir]

/-- Vertical coordinate `Fin.last m` of `paraboloidNormalDir c` equals `1`. -/
@[simp, grind =] lemma paraboloidNormalDir_last {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    paraboloidNormalDir c (Fin.last m) = 1 := by simp [paraboloidNormalDir]

/-- `(m + 1) × (m + 1)` matrix whose `j`-th column is `paraboloidNormalDir (c j)`. -/
noncomputable def paraboloidNormalMatrix {m : ℕ}
    (c : Fin (m + 1) → EuclideanSpace ℝ (Fin m)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ paraboloidNormalDir (c j) i

/-- Definitional unfolding of `paraboloidNormalMatrix`. -/
lemma paraboloidNormalMatrix_def {m : ℕ} (c : Fin (m + 1) → EuclideanSpace ℝ (Fin m)) :
    paraboloidNormalMatrix c = Matrix.of fun i j ↦ paraboloidNormalDir (c j) i := rfl

/-- Entry evaluation `(i, j)` of `paraboloidNormalMatrix c`. -/
@[simp, grind =] lemma paraboloidNormalMatrix_apply {m : ℕ}
    (c : Fin (m + 1) → EuclideanSpace ℝ (Fin m)) (i j : Fin (m + 1)) :
    paraboloidNormalMatrix c i j = paraboloidNormalDir (c j) i := rfl

/-- Paraboloid dual tube in `ℝ^{m + 1}` of transverse `ℓ^∞` radius `r` along `p + ℝ(-c, 1)`. -/
def paraboloidNormalTube {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | ∀ i : Fin m, |(x i.castSucc - p i.castSucc) + c i * (x (Fin.last m) - p (Fin.last m))| ≤ r}

/-- Definitional unfolding of `paraboloidNormalTube`. -/
lemma paraboloidNormalTube_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    paraboloidNormalTube c p r = {x | ∀ i : Fin m,
      |(x i.castSucc - p i.castSucc) + c i * (x (Fin.last m) - p (Fin.last m))| ≤ r} := rfl

/-- Membership characterization for `paraboloidNormalTube`. -/
@[simp, grind =] lemma mem_paraboloidNormalTube_iff {m : ℕ} {c : EuclideanSpace ℝ (Fin m)}
    {p x : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} :
    x ∈ paraboloidNormalTube c p r ↔
      ∀ i : Fin m, |(x i.castSucc - p i.castSucc) + c i * (x (Fin.last m) - p (Fin.last m))| ≤ r :=
  Iff.rfl

private lemma measurableSet_euclidBox {n : ℕ} (origin : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, origin i ≤ x i ∧ x i < origin i + R} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, origin i ≤ x i ∧ x i < origin i + R} =
    ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ico (origin i) (origin i + R)
    by ext x; simp]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- Elementary entrywise determinant bound: if all entries of an `n × n` real matrix have absolute
value at most `B`, then `|A.det| ≤ n! * B ^ n`. -/
lemma abs_det_le_factorial_mul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {B : ℝ}
    (hA : ∀ i j, |A i j| ≤ B) : |A.det| ≤ (Nat.factorial n : ℝ) * B ^ n := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod,
          show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hA (σ i) i).trans_eq
          (by simp)
    _ = (Nat.factorial n : ℝ) * B ^ n := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]

/-- Entrywise bound on the inverse of a nonsingular `(m + 1) × (m + 1)` matrix with entries
bounded by `B` and `|det A| ≥ ν > 0`. -/
lemma abs_inv_matrix_entry_le {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {B ν : ℝ} (hν : 0 < ν) (hA : ∀ i j, |A i j| ≤ B) (hdet : ν ≤ |A.det|)
    (i j : Fin (m + 1)) : |A⁻¹ i j| ≤ (Nat.factorial m : ℝ) * B ^ m / ν := by
  have hinv : A⁻¹ = (A.det)⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, Matrix.adjugate_apply]
  have hcof : |(A.updateRow j (Pi.single i 1)).det| ≤ (Nat.factorial m : ℝ) * B ^ m := by
    rw [Matrix.det_succ_row (A.updateRow j (Pi.single i 1)) j]
    have hsingle : ∀ l : Fin (m + 1),
        (-1 : ℝ) ^ ((j : ℕ) + (l : ℕ)) * (A.updateRow j (Pi.single i 1)) j l *
          ((A.updateRow j (Pi.single i 1)).submatrix j.succAbove l.succAbove).det =
        if l = i then (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) *
          (A.submatrix j.succAbove i.succAbove).det else 0 := by
      intro l
      simp only [Matrix.updateRow_self]
      by_cases hli : l = i
      · subst hli
        simp only [Pi.single_eq_same, mul_one, ↓reduceIte]
        congr 2; ext a b; simp [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_ne]
      · simp [hli]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
    exact abs_det_le_factorial_mul_pow (A.submatrix j.succAbove i.succAbove) fun a b ↦
      hA (j.succAbove a) (i.succAbove b)
  rw [div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hν hdet) hcof (abs_nonneg _) (inv_nonneg.mpr hν.le)

/-- Covering a coordinate tube of radius `r` by `(2 * ⌈r⌉₊ + 1) ^ (k + 1)` translates
of radius `1` tubes with the same slope `v`. -/
private lemma coordTube_radius_subset_iUnion {k : ℕ} (j : Fin (k + 2)) (a v : Fin (k + 2) → ℝ)
    {r : ℝ} :
    coordTube j a v r ⊆
      ⋃ σ : Fin (k + 1) → Fin (2 * ⌈r⌉₊ + 1),
        coordTube j (fun i ↦ a i + Fin.insertNth (α := fun _ : Fin (k + 2) ↦ ℝ) j (0 : ℝ)
          (fun l ↦ (σ l : ℝ) - (⌈r⌉₊ : ℝ)) i) v 1 := by
  let N : ℕ := ⌈r⌉₊
  have hrN : r ≤ (N : ℝ) := Nat.le_ceil r
  intro x hx
  have hchoose : ∀ l : Fin (k + 1), ∃ d : Fin (2 * N + 1),
      |x (j.succAbove l) - (a (j.succAbove l) + ((d : ℝ) - (N : ℝ)) +
        v (j.succAbove l) * x j)| ≤ 1 := by
    intro l
    set u := x (j.succAbove l) - (a (j.succAbove l) + v (j.succAbove l) * x j)
    have hu : |u| ≤ (N : ℝ) := (hx (j.succAbove l) (Fin.succAbove_ne j l)).trans hrN
    have habs := abs_le.mp hu
    have hnn : 0 ≤ u + (N : ℝ) := by linarith
    let m0 : ℕ := min (2 * N) ⌊u + (N : ℝ)⌋₊
    refine ⟨⟨m0, by omega⟩, ?_⟩
    have heq : x (j.succAbove l) - (a (j.succAbove l) + ((m0 : ℝ) - (N : ℝ)) +
        v (j.succAbove l) * x j) = u + (N : ℝ) - (m0 : ℝ) := by dsimp [u]; ring
    rw [heq, abs_le]
    rcases le_or_gt ⌊u + (N : ℝ)⌋₊ (2 * N) with hle | hgt
    · have hm0 : m0 = ⌊u + (N : ℝ)⌋₊ := min_eq_right hle
      rw [hm0]
      exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (u + (N : ℝ))]⟩
    · have hm0 : m0 = 2 * N := min_eq_left hgt.le
      have hge : (2 * N : ℝ) ≤ u + (N : ℝ) := by
        have h1 : (2 * N : ℝ) ≤ (⌊u + (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hgt.le
        exact h1.trans (Nat.floor_le hnn)
      rw [hm0, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨by linarith, by linarith⟩
  choose σ hσ using hchoose
  refine Set.mem_iUnion.mpr ⟨σ, fun i hi ↦ ?_⟩
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
  simpa [Fin.insertNth_apply_succAbove, N] using hσ l

/-- Pullback of a paraboloid normal tube under `A = paraboloidNormalMatrix c₀` into a
coordinate-aligned tube with slope bounded by `M⁻¹`. -/
private lemma pullback_paraboloidNormalTube_subset_coordTube {k : ℕ}
    {c₀ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1))} {C_inv M : ℝ} (hC_inv : 0 < C_inv)
    (hM : 2 ≤ M) (hdet : (paraboloidNormalMatrix c₀).det ≠ 0)
    (hA_inv : ∀ i j, |(paraboloidNormalMatrix c₀)⁻¹ i j| ≤ C_inv)
    (j : Fin (k + 2)) {c : EuclideanSpace ℝ (Fin (k + 1))}
    (hc : ∀ i : Fin (k + 1), |c i - c₀ j i| ≤ (4 * ((k + 1 : ℕ) : ℝ) * C_inv * M)⁻¹)
    (p : EuclideanSpace ℝ (Fin (k + 2))) :
    let A := paraboloidNormalMatrix c₀
    let w := A⁻¹.mulVec (WithLp.ofLp (paraboloidNormalDir c))
    let yp := A⁻¹.mulVec (WithLp.ofLp p)
    let v : Fin (k + 2) → ℝ := fun l ↦ w l / w j
    let a : Fin (k + 2) → ℝ := fun l ↦ yp l - v l * yp j
    (∀ l : Fin (k + 2), l ≠ j → |v l| ≤ M⁻¹) ∧
      ∀ y : Fin (k + 2) → ℝ,
        WithLp.toLp 2 (A.mulVec y) ∈ paraboloidNormalTube c p 1 →
        y ∈ coordTube j a v (2 * ((k + 1 : ℕ) : ℝ) * C_inv + 1) := by
  intro A w yp v a
  have hM0 : 0 < M := by linarith
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hA_col : A.mulVec (Pi.single (M := fun _ : Fin (k + 2) ↦ ℝ) j (1 : ℝ)) =
      WithLp.ofLp (paraboloidNormalDir (c₀ j)) := by
    ext i; simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hw_diff : ∀ l : Fin (k + 2),
      |w l - (Pi.single (M := fun _ : Fin (k + 2) ↦ ℝ) j (1 : ℝ)) l| ≤ (4 * M)⁻¹ := by
    intro l
    have hdiff_vec : w - Pi.single (M := fun _ : Fin (k + 2) ↦ ℝ) j (1 : ℝ) =
        A⁻¹.mulVec (WithLp.ofLp (paraboloidNormalDir c) -
          WithLp.ofLp (paraboloidNormalDir (c₀ j))) := by
      rw [Matrix.mulVec_sub, ← hA_col, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have hl := congrFun hdiff_vec l
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at hl
    rw [hl, Fin.sum_univ_castSucc]
    have hlast : (WithLp.ofLp (paraboloidNormalDir c) (Fin.last (k + 1)) -
        WithLp.ofLp (paraboloidNormalDir (c₀ j)) (Fin.last (k + 1))) = 0 := by
      simp [paraboloidNormalDir_last]
    rw [hlast, mul_zero, add_zero]
    calc |∑ i : Fin (k + 1), A⁻¹ l i.castSucc *
            (WithLp.ofLp (paraboloidNormalDir c) i.castSucc -
              WithLp.ofLp (paraboloidNormalDir (c₀ j)) i.castSucc)|
        ≤ ∑ i : Fin (k + 1), |A⁻¹ l i.castSucc *
            (WithLp.ofLp (paraboloidNormalDir c) i.castSucc -
              WithLp.ofLp (paraboloidNormalDir (c₀ j)) i.castSucc)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (k + 1), C_inv * (4 * ((k + 1 : ℕ) : ℝ) * C_inv * M)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have hci : |WithLp.ofLp (paraboloidNormalDir c) i.castSucc -
              WithLp.ofLp (paraboloidNormalDir (c₀ j)) i.castSucc| = |c i - c₀ j i| := by
            rw [paraboloidNormalDir_castSucc, paraboloidNormalDir_castSucc,
              show -c i - (-c₀ j i) = -(c i - c₀ j i) by ring, abs_neg]
          rw [hci]
          exact mul_le_mul (hA_inv l i.castSucc) (hc i) (abs_nonneg _) hC_inv.le
      _ = (4 * M)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hC_inv.ne', hM0.ne', hk1_pos.ne']
  have hwj_ge : (3 / 4 : ℝ) ≤ w j := by
    have h := abs_le.mp (hw_diff j)
    simp only [Pi.single_eq_same] at h
    have h4M : (4 * M)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hwj_pos : 0 < w j := by linarith
  have hv_le : ∀ l : Fin (k + 2), l ≠ j → |v l| ≤ M⁻¹ := by
    intro l hl
    have hwl : |w l| ≤ (4 * M)⁻¹ := by simpa [Pi.single_eq_of_ne hl] using hw_diff l
    dsimp [v]
    rw [abs_div, abs_of_pos hwj_pos]
    calc |w l| / w j ≤ (4 * M)⁻¹ / (3 / 4) :=
          div_le_div₀ (by positivity) hwl (by positivity) hwj_ge
      _ ≤ M⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div, div_div, one_div_le_one_div (by positivity) hM0]
          linarith
  refine ⟨hv_le, fun y hy l hl ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 (A.mulVec y)
  let s_last : ℝ := x (Fin.last (k + 1)) - p (Fin.last (k + 1))
  let u : Fin (k + 2) → ℝ := WithLp.ofLp x - WithLp.ofLp p -
    s_last • WithLp.ofLp (paraboloidNormalDir c)
  have hu_last : u (Fin.last (k + 1)) = 0 := by
    simp [u, s_last, paraboloidNormalDir_last]
  have hu_cast : ∀ i : Fin (k + 1), |u i.castSucc| ≤ 1 := fun i ↦ by
    have h1 := hy i
    have h2 : u i.castSucc = (x i.castSucc - p i.castSucc) + c i * s_last := by
      simp [u, s_last, paraboloidNormalDir_castSucc]; ring
    simpa [h2, s_last] using h1
  have hAu_bound : ∀ r : Fin (k + 2), |(A⁻¹.mulVec u) r| ≤ ((k + 1 : ℕ) : ℝ) * C_inv := by
    intro r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hu_last, mul_zero, add_zero]
    calc |∑ i : Fin (k + 1), A⁻¹ r i.castSucc * u i.castSucc|
        ≤ ∑ i : Fin (k + 1), |A⁻¹ r i.castSucc * u i.castSucc| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (k + 1), C_inv * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hA_inv r i.castSucc) (hu_cast i) (abs_nonneg _) hC_inv.le
      _ = ((k + 1 : ℕ) : ℝ) * C_inv := by simp [Finset.sum_const, nsmul_eq_mul]
  have hy_sub : y - yp = s_last • w + A⁻¹.mulVec u := by
    have h1 : WithLp.ofLp x - WithLp.ofLp p =
        s_last • WithLp.ofLp (paraboloidNormalDir c) + u := by
      dsimp [u]; abel
    have hy_eq : y = A⁻¹.mulVec (WithLp.ofLp x) := by
      change y = A⁻¹.mulVec (A.mulVec y)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [hy_eq]; dsimp [yp, w]
    rw [← Matrix.mulVec_sub, h1, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hy_j : y j - yp j = s_last * w j + (A⁻¹.mulVec u) j := by
    simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hy_sub j
  have hy_l : y l - yp l = s_last * w l + (A⁻¹.mulVec u) l := by
    simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hy_sub l
  have hvl_le1 : |v l| ≤ 1 := (hv_le l hl).trans (inv_le_one_of_one_le₀ (by linarith))
  have hdecomp : y l - (a l + v l * y j) = (A⁻¹.mulVec u) l - v l * (A⁻¹.mulVec u) j := by
    dsimp [a, v]
    have hmul := congrArg (fun t ↦ (w l / w j) * t) hy_j
    have hsw : (w l / w j) * (s_last * w j) = s_last * w l := by field_simp [hwj_pos.ne']
    linarith [hy_l, hmul, hsw]
  rw [hdecomp]
  calc |(A⁻¹.mulVec u) l - v l * (A⁻¹.mulVec u) j|
      ≤ |(A⁻¹.mulVec u) l| + |v l * (A⁻¹.mulVec u) j| := abs_sub _ _
    _ = |(A⁻¹.mulVec u) l| + |v l| * |(A⁻¹.mulVec u) j| := by rw [abs_mul]
    _ ≤ ((k + 1 : ℕ) : ℝ) * C_inv + 1 * (((k + 1 : ℕ) : ℝ) * C_inv) :=
        add_le_add (hAu_bound l) (mul_le_mul hvl_le1 (hAu_bound j) (abs_nonneg _) zero_le_one)
    _ ≤ 2 * ((k + 1 : ℕ) : ℝ) * C_inv + 1 := by linarith

/-- Small-angular-spread `ν`-transverse Multilinear Kakeya inequality on
`EuclideanSpace ℝ (Fin (m + 1))`. -/
private lemma lintegral_paraboloidNormalTube_small_angular {m : ℕ} (hm : 1 ≤ m)
    {ε B ν : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) (hν : 0 < ν) :
    ∃ (η C_ang : ℝ), 0 < η ∧ 0 < C_ang ∧
      ∀ (c₀ : Fin (m + 1) → EuclideanSpace ℝ (Fin m)),
        (∀ j i, |c₀ j i| ≤ B) → ν ≤ |(paraboloidNormalMatrix c₀).det| →
        ∀ {R : ℝ}, 1 ≤ R → ∀ (origin : EuclideanSpace ℝ (Fin (m + 1))),
        ∀ {ι : Fin (m + 1) → Type*} (s : ∀ j, Finset (ι j))
          (w : ∀ j, ι j → ℝ≥0∞)
          (c : ∀ j, ι j → EuclideanSpace ℝ (Fin m))
          (p : ∀ j, ι j → EuclideanSpace ℝ (Fin (m + 1))),
          (∀ j, ∀ t ∈ s j, ∀ i, |c j t i - c₀ j i| ≤ η) →
          ∫⁻ x in {x : EuclideanSpace ℝ (Fin (m + 1)) |
              ∀ i, origin i ≤ x i ∧ x i < origin i + R},
            (∏ j : Fin (m + 1), ∑ t ∈ s j,
              w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^
                (1 / (m : ℝ)) ∂volume ≤
            ENNReal.ofReal (C_ang * R ^ ε) *
              (∏ j : Fin (m + 1), ∑ t ∈ s j, w j t) ^ (1 / (m : ℝ)) := by
  classical
  rcases m with _ | k
  · omega
  obtain ⟨M, C_k, hM2, hC_k, hKakeya⟩ := lintegral_coordTube_prod_le_rpow (k := k) hε
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  let C_inv : ℝ := (Nat.factorial (k + 1) : ℝ) * B ^ (k + 1) / ν
  have hC_inv_pos : 0 < C_inv := by dsimp [C_inv]; positivity
  let η : ℝ := (4 * ((k + 1 : ℕ) : ℝ) * C_inv * (M : ℝ))⁻¹
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let r_rad : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * C_inv + 1
  have hr_rad_pos : 0 < r_rad := by dsimp [r_rad]; positivity
  let N_cov : ℕ := 2 * ⌈r_rad⌉₊ + 1
  let R_mult : ℝ := ((k + 2 : ℕ) : ℝ) * C_inv + 1
  have hR_mult_ge : 1 ≤ R_mult := by
    dsimp [R_mult]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k + 2 : ℕ)) hC_inv_pos.le]
  let det_max : ℝ := (Nat.factorial (k + 2) : ℝ) * B ^ (k + 2)
  have hdet_max_pos : 0 < det_max := by dsimp [det_max]; positivity
  let C_ang : ℝ := det_max * C_k * R_mult ^ ε * (N_cov : ℝ) ^ (k + 2)
  have hC_ang_pos : 0 < C_ang := by dsimp [C_ang, N_cov]; positivity
  refine ⟨η, C_ang, hη_pos, hC_ang_pos, fun c₀ hc₀B hdet {R} hR origin ι s w c p hc_close ↦ ?_⟩
  let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := paraboloidNormalMatrix c₀
  have hA_ent : ∀ i j, |A i j| ≤ B := fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [A, hB]
    · simp [A, hc₀B j i']
  have hA_inv_ent : ∀ i j, |A⁻¹ i j| ≤ C_inv := fun i j ↦
    abs_inv_matrix_entry_le A hν hA_ent hdet i j
  have hdet_ne : A.det ≠ 0 := abs_pos.mp (hν.trans_le hdet)
  have hdet_le : |A.det| ≤ det_max := abs_det_le_factorial_mul_pow A hA_ent
  let L_lin : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ) := A.mulVecLin
  have hL_det : LinearMap.det L_lin = A.det := Matrix.det_mulVecLin A
  have hL_det_ne : LinearMap.det L_lin ≠ 0 := by rw [hL_det]; exact hdet_ne
  let L_equiv : (Fin (k + 2) → ℝ) ≃ₗ[ℝ] (Fin (k + 2) → ℝ) :=
    LinearEquiv.ofLinearMap L_lin A⁻¹.mulVecLin
      (LinearMap.ext fun v ↦ by
        change A.mulVec (A⁻¹.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        change A⁻¹.mulVec (A.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec])
  let Φ : (Fin (k + 2) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k + 2)) :=
    (L_equiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).trans
      (MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ))
  have hΦ_apply : ∀ y, Φ y = WithLp.toLp 2 (A.mulVec y) := fun _ ↦ rfl
  have hmap : Measure.map Φ (volume : Measure (Fin (k + 2) → ℝ)) =
      ENNReal.ofReal |A.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))) := by
    have hmap1 : Measure.map L_equiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
        (volume : Measure (Fin (k + 2) → ℝ)) = ENNReal.ofReal |A.det|⁻¹ • volume := by
      simpa [L_equiv, hL_det] using
        Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hL_det_ne volume
    rw [show Φ = (MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)) ∘
        L_equiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv from rfl,
      ← Measure.map_map (MeasurableEquiv.toLp 2 _).measurable
        L_equiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurable,
      hmap1, Measure.map_smul,
      show ⇑(MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)) = WithLp.toLp 2 from rfl,
      (PiLp.volume_preserving_toLp (Fin (k + 2))).map_eq]
    exact (MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).measurable.aemeasurable
  let box_x : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
    {x | ∀ i, origin i ≤ x i ∧ x i < origin i + R}
  have hmeas_box_x : MeasurableSet box_x := measurableSet_euclidBox origin R
  let mid_x : Fin (k + 2) → ℝ := fun i ↦ origin i + R / 2
  let y_mid : Fin (k + 2) → ℝ := A⁻¹.mulVec mid_x
  let R' : ℝ := R_mult * R
  have hR'_ge1 : 1 ≤ R' := by dsimp [R']; nlinarith
  let origin_y : Fin (k + 2) → ℝ := fun i ↦ y_mid i - ((k + 2 : ℕ) : ℝ) * C_inv * (R / 2)
  have hbox_sub : Φ ⁻¹' box_x ⊆ piHalfOpenCube origin_y R' := by
    intro y hy
    rw [mem_piHalfOpenCube_iff]
    intro l
    have hyl : y l - y_mid l = ∑ i : Fin (k + 2), A⁻¹ l i * ((Φ y) i - mid_x i) := by
      have hy_eq : y = A⁻¹.mulVec (WithLp.ofLp (Φ y)) := by
        rw [hΦ_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
      conv_lhs => rw [hy_eq]
      dsimp [y_mid]; simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hdiff : |y l - y_mid l| ≤ ((k + 2 : ℕ) : ℝ) * C_inv * (R / 2) := by
      rw [hyl]
      calc |∑ i : Fin (k + 2), A⁻¹ l i * ((Φ y) i - mid_x i)|
          ≤ ∑ i : Fin (k + 2), |A⁻¹ l i * ((Φ y) i - mid_x i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (k + 2), C_inv * (R / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hxi := hy i
            have hdx : |(Φ y) i - mid_x i| ≤ R / 2 := by
              dsimp [mid_x]; rw [abs_le]; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
            exact mul_le_mul (hA_inv_ent l i) hdx (abs_nonneg _) hC_inv_pos.le
        _ = ((k + 2 : ℕ) : ℝ) * C_inv * (R / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have habs := abs_le.mp hdiff
    dsimp [origin_y, R', R_mult]
    exact ⟨by linarith, by linarith⟩
  let w_vec : ∀ j : Fin (k + 2), ι j → Fin (k + 2) → ℝ :=
    fun j t ↦ A⁻¹.mulVec (WithLp.ofLp (paraboloidNormalDir (c j t)))
  let v_sl : ∀ j : Fin (k + 2), ι j → Fin (k + 2) → ℝ :=
    fun j t l ↦ w_vec j t l / w_vec j t j
  let a_sh : ∀ j : Fin (k + 2), ι j → Fin (k + 2) → ℝ := fun j t l ↦
    (A⁻¹.mulVec (WithLp.ofLp (p j t))) l - v_sl j t l * (A⁻¹.mulVec (WithLp.ofLp (p j t))) j
  let ι' : Fin (k + 2) → Type _ := fun j ↦ ι j × (Fin (k + 1) → Fin N_cov)
  let s' : ∀ j, Finset (ι' j) := fun j ↦ s j ×ˢ Finset.univ
  let w' : ∀ j, ι' j → ℝ≥0∞ := fun j q ↦ w j q.1
  let a' : ∀ j, ι' j → Fin (k + 2) → ℝ := fun j q i ↦
    a_sh j q.1 i + Fin.insertNth (α := fun _ : Fin (k + 2) ↦ ℝ) j (0 : ℝ)
      (fun l ↦ (q.2 l : ℝ) - (⌈r_rad⌉₊ : ℝ)) i
  let v' : ∀ j, ι' j → Fin (k + 2) → ℝ := fun j q ↦ v_sl j q.1
  have hv'_le : ∀ j, ∀ q ∈ s' j, ∀ i, i ≠ j → |v' j q i| ≤ (M : ℝ)⁻¹ := by
    intro j q hq i hi
    have hpb := pullback_paraboloidNormalTube_subset_coordTube hC_inv_pos hM2_r hdet_ne hA_inv_ent
      j (hc_close j q.1 (Finset.mem_product.mp hq).1) (p j q.1)
    exact hpb.1 i hi
  let F_x : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ := fun x ↦
    (∏ j : Fin (k + 2), ∑ t ∈ s j,
      w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / ((k + 1 : ℕ) : ℝ))
  have hpull_pt : ∀ y : Fin (k + 2) → ℝ, F_x (Φ y) ≤
      (∏ j : Fin (k + 2), ∑ q ∈ s' j,
        w' j q * (coordTube j (a' j q) (v' j q) 1).indicator 1 y) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro y
    refine ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ ?_) (by positivity)
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    by_cases hy : Φ y ∈ paraboloidNormalTube (c j t) (p j t) 1
    · have hpb := pullback_paraboloidNormalTube_subset_coordTube hC_inv_pos hM2_r hdet_ne hA_inv_ent
        j (hc_close j t ht) (p j t)
      have hy_r : y ∈ coordTube j (a_sh j t) (v_sl j t) r_rad := hpb.2 y hy
      obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp
        (coordTube_radius_subset_iUnion j (a_sh j t) (v_sl j t) hy_r)
      have hsingle := Finset.single_le_sum (f := fun σ' : Fin (k + 1) → Fin N_cov ↦
          w j t * (coordTube j (a' j (t, σ')) (v' j (t, σ')) 1).indicator 1 y)
        (fun _ _ ↦ zero_le) (Finset.mem_univ σ)
      simpa [hy, hσ, a', v', w'] using hsingle
    · simp [hy]
  have hchg : ∫⁻ x in box_x, F_x x ∂volume =
      ENNReal.ofReal |A.det| * ∫⁻ y in Φ ⁻¹' box_x, F_x (Φ y) ∂volume := by
    have h1 : ∫⁻ y in Φ ⁻¹' box_x, F_x (Φ y) ∂volume =
        ENNReal.ofReal |A.det|⁻¹ * ∫⁻ x in box_x, F_x x ∂volume := by
      rw [← lintegral_map_equiv F_x Φ, ← Measure.restrict_map Φ.measurable hmeas_box_x, hmap,
        Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_pos.mpr hdet_ne).ne', ENNReal.ofReal_one, one_mul]
  have hsum_w' : ∀ j : Fin (k + 2), ∑ q ∈ s' j, w' j q =
      ENNReal.ofReal ((N_cov : ℝ) ^ (k + 1)) * ∑ t ∈ s j, w j t := fun j ↦ by
    dsimp only [s', w']
    rw [Finset.sum_product]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  have hprod_w' : (∏ j : Fin (k + 2), ∑ q ∈ s' j, w' j q) ^ (1 / ((k + 1 : ℕ) : ℝ)) =
      ENNReal.ofReal ((N_cov : ℝ) ^ (k + 2)) *
        (∏ j : Fin (k + 2), ∑ t ∈ s j, w j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
    simp_rw [hsum_w']
    exact prod_ofReal_pow_rpow_eq (Nat.cast_nonneg _) _
  have hK := hKakeya hR'_ge1 s' w' a' v' hv'_le origin_y
  rw [hprod_w'] at hK
  have hconst_le : |A.det| * (C_k * R' ^ ε) * (N_cov : ℝ) ^ (k + 2) ≤ C_ang * R ^ ε := by
    have hR'_pow : R' ^ ε = R_mult ^ ε * R ^ ε :=
      Real.mul_rpow (by linarith) (by linarith)
    rw [hR'_pow]; dsimp [C_ang]
    calc |A.det| * (C_k * (R_mult ^ ε * R ^ ε)) * (N_cov : ℝ) ^ (k + 2)
        = |A.det| * (C_k * R_mult ^ ε * (N_cov : ℝ) ^ (k + 2) * R ^ ε) := by ring
      _ ≤ det_max * (C_k * R_mult ^ ε * (N_cov : ℝ) ^ (k + 2) * R ^ ε) :=
          mul_le_mul_of_nonneg_right hdet_le (by positivity)
      _ = det_max * C_k * R_mult ^ ε * (N_cov : ℝ) ^ (k + 2) * R ^ ε := by ring
  calc ∫⁻ x in box_x, F_x x ∂volume
      = ENNReal.ofReal |A.det| * ∫⁻ y in Φ ⁻¹' box_x, F_x (Φ y) ∂volume := hchg
    _ ≤ ENNReal.ofReal |A.det| * ∫⁻ y in piHalfOpenCube origin_y R', F_x (Φ y) ∂volume :=
        mul_le_mul_right (lintegral_mono_set hbox_sub) _
    _ ≤ ENNReal.ofReal |A.det| *
          ∫⁻ y in piHalfOpenCube origin_y R',
            (∏ j : Fin (k + 2), ∑ q ∈ s' j,
              w' j q * (coordTube j (a' j q) (v' j q) 1).indicator 1 y) ^
                (1 / ((k + 1 : ℕ) : ℝ)) ∂volume :=
        mul_le_mul_right (setLIntegral_mono' (measurableSet_piHalfOpenCube _ _) fun y _ ↦
          hpull_pt y) _
    _ ≤ ENNReal.ofReal |A.det| *
          (ENNReal.ofReal (C_k * R' ^ ε) *
            (ENNReal.ofReal ((N_cov : ℝ) ^ (k + 2)) *
              (∏ j : Fin (k + 2), ∑ t ∈ s j, w j t) ^ (1 / ((k + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_right hK _
    _ = ENNReal.ofReal (|A.det| * (C_k * R' ^ ε) * (N_cov : ℝ) ^ (k + 2)) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j, w j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C_ang * R ^ ε) *
          (∏ j : Fin (k + 2), ∑ t ∈ s j, w j t) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst_le) _

/-- Subadditivity of `x ↦ x ^ r` on finite sums in `ℝ≥0∞` when `0 < r ≤ 1`. -/
lemma rpow_sum_le_sum_rpow_of_le_one {α : Type*} (s : Finset α) (a : α → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ENNReal.rpow_add_le_add_rpow (a x) (∑ i ∈ s, a i) hr0.le hr1).trans
      (add_le_add le_rfl ih)

/-- **`ν`-Transverse Multilinear Kakeya Inequality for Paraboloid Normal Tubes**:
for every dimension `m ≥ 1`, `ε > 0`, `B ≥ 1`, and transversality parameter `ν > 0`, there exists
`C > 0` such that for every `R ≥ 1`, every origin in `ℝ^{m + 1}`, and `m + 1` finite weighted
families of unit-radius paraboloid normal tubes whose cap centers lie in `[-B, B]^m` and satisfy
uniform `ν`-transversality `ν ≤ |det(paraboloidNormalMatrix c)|` for all cross-family tuples,
`∫⁻_{origin + [0, R)^{m+1}} (∏_j ∑_t w_{j,t} 1_{T_{j,t}})^{1/m} ≤ C R^ε (∏_j ∑_t w_{j,t})^{1/m}`. -/
theorem lintegral_paraboloidNormalTube_prod_le {m : ℕ} (hm : 1 ≤ m)
    {ε B ν : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ (origin : EuclideanSpace ℝ (Fin (m + 1))),
      ∀ {ι : Fin (m + 1) → Type*} (s : ∀ j, Finset (ι j))
        (w : ∀ j, ι j → ℝ≥0∞)
        (c : ∀ j, ι j → EuclideanSpace ℝ (Fin m))
        (p : ∀ j, ι j → EuclideanSpace ℝ (Fin (m + 1))),
        (∀ j, ∀ t ∈ s j, ∀ i : Fin m, |c j t i| ≤ B) →
        (∀ t : ∀ j : Fin (m + 1), ι j, (∀ j, t j ∈ s j) →
          ν ≤ |(paraboloidNormalMatrix (fun j ↦ c j (t j))).det|) →
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin (m + 1)) |
            ∀ i, origin i ≤ x i ∧ x i < origin i + R},
          (∏ j : Fin (m + 1), ∑ t ∈ s j,
            w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^
              (1 / (m : ℝ)) ∂volume ≤
          ENNReal.ofReal (C * R ^ ε) *
            (∏ j : Fin (m + 1), ∑ t ∈ s j, w j t) ^ (1 / (m : ℝ)) := by
  classical
  obtain ⟨η, C_ang, hη_pos, hC_ang_pos, hSmall⟩ :=
    lintegral_paraboloidNormalTube_small_angular hm hε hB hν
  let Q_num : ℕ := ⌈2 * B / η⌉₊ + 1
  have hQ_pos : 0 < Q_num := Nat.succ_pos _
  let Grid := Fin m → Fin Q_num
  let C : ℝ := ((Q_num : ℝ) ^ (m * (m + 1))) * C_ang
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {R} hR origin ι s w c p hcB htrans ↦ ?_⟩
  let cell : EuclideanSpace ℝ (Fin m) → Grid := fun u i ↦
    ⟨min (Q_num - 1) ⌊(u i + B) / η⌋₊, by omega⟩
  have hcell_close : ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin m)},
      (∀ i, |u₁ i| ≤ B) → (∀ i, |u₂ i| ≤ B) → cell u₁ = cell u₂ →
      ∀ i : Fin m, |u₁ i - u₂ i| ≤ η := fun {u₁ u₂} hu₁ hu₂ hceq i ↦ by
    have hval : min (Q_num - 1) ⌊(u₁ i + B) / η⌋₊ = min (Q_num - 1) ⌊(u₂ i + B) / η⌋₊ :=
      congrArg Fin.val (congrFun hceq i)
    have hfl : ∀ {u : EuclideanSpace ℝ (Fin m)}, (∀ j, |u j| ≤ B) →
        ⌊(u i + B) / η⌋₊ ≤ Q_num - 1 ∧ 0 ≤ (u i + B) / η := fun {u} hu ↦
      ⟨Nat.floor_le_of_le (by
        rw [show Q_num - 1 = ⌈2 * B / η⌉₊ by omega]
        exact (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hu i)).2]) hη_pos.le).trans
          (Nat.le_ceil _)),
        div_nonneg (by linarith [(abs_le.mp (hu i)).1]) hη_pos.le⟩
    obtain ⟨h1, hnn1⟩ := hfl hu₁; obtain ⟨h2, hnn2⟩ := hfl hu₂
    rw [min_eq_right h1, min_eq_right h2] at hval
    have hlo1 := (le_div_iff₀ hη_pos).mp (Nat.floor_le hnn1)
    have hhi1 := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one ((u₁ i + B) / η))
    have hlo2 := (le_div_iff₀ hη_pos).mp (Nat.floor_le hnn2)
    have hhi2 := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one ((u₂ i + B) / η))
    rw [hval] at hlo1 hhi1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  let sub : ∀ j : Fin (m + 1), Grid → Finset (ι j) :=
    fun j g ↦ (s j).filter (fun t ↦ cell (c j t) = g)
  have hsum_split : ∀ (j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
      ∑ t ∈ s j, w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x =
        ∑ g : Grid, ∑ t ∈ sub j g,
          w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x := by
    intro j x
    rw [Finset.sum_fiberwise_of_maps_to (fun t _ ↦ Finset.mem_univ (cell (c j t)))]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinv_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hinv_le1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
  let box_x : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x | ∀ i, origin i ≤ x i ∧ x i < origin i + R}
  have hpt : ∀ x,
      (∏ j : Fin (m + 1), ∑ t ∈ s j,
        w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ)) ≤
      ∑ b : Fin (m + 1) → Grid,
        (∏ j : Fin (m + 1), ∑ t ∈ sub j (b j),
          w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ)) := by
    intro x
    simp_rw [hsum_split]
    rw [Fintype.prod_sum]
    exact rpow_sum_le_sum_rpow_of_le_one Finset.univ _ hinv_pos hinv_le1
  have hterm : ∀ b : Fin (m + 1) → Grid,
      ∫⁻ x in box_x,
        (∏ j : Fin (m + 1), ∑ t ∈ sub j (b j),
          w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ))
        ∂volume ≤
      ENNReal.ofReal (C_ang * R ^ ε) *
        (∏ j : Fin (m + 1), ∑ t ∈ s j, w j t) ^ (1 / (m : ℝ)) := by
    intro b
    by_cases hall : ∀ j : Fin (m + 1), (sub j (b j)).Nonempty
    · choose t₀ ht₀ using hall
      have ht₀_mem : ∀ j, t₀ j ∈ s j := fun j ↦ (Finset.mem_filter.mp (ht₀ j)).1
      have ht₀_cell : ∀ j, cell (c j (t₀ j)) = b j := fun j ↦ (Finset.mem_filter.mp (ht₀ j)).2
      let c₀ : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun j ↦ c j (t₀ j)
      have hc₀B : ∀ j i, |c₀ j i| ≤ B := fun j i ↦ hcB j (t₀ j) (ht₀_mem j) i
      have hdet₀ : ν ≤ |(paraboloidNormalMatrix c₀).det| := htrans t₀ ht₀_mem
      have hclose : ∀ j, ∀ t ∈ sub j (b j), ∀ i, |c j t i - c₀ j i| ≤ η := fun j t ht i ↦ by
        have htm := (Finset.mem_filter.mp ht).1
        have htc := (Finset.mem_filter.mp ht).2
        exact hcell_close (hcB j t htm) (hcB j (t₀ j) (ht₀_mem j)) (htc.trans (ht₀_cell j).symm) i
      have hbound := hSmall c₀ hc₀B hdet₀ hR origin (fun j ↦ sub j (b j)) w c p hclose
      refine hbound.trans (mul_le_mul_right ?_ _)
      exact ENNReal.rpow_le_rpow
        (Finset.prod_le_prod fun j _ ↦
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        hinv_pos.le
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hzero : ∀ x, (∏ j : Fin (m + 1), ∑ t ∈ sub j (b j),
          w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ)) = 0 := by
        intro x
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]),
          ENNReal.zero_rpow_of_pos hinv_pos]
      simp_rw [hzero]; simp
  have hcard : (Fintype.card (Fin (m + 1) → Grid) : ℝ) = (Q_num : ℝ) ^ (m * (m + 1)) := by
    simp only [Fintype.card_fun, Grid, Fintype.card_fin]
    push_cast; rw [← pow_mul]
  have hmeas_box : MeasurableSet box_x := measurableSet_euclidBox origin R
  have hmeas_term : ∀ b : Fin (m + 1) → Grid, Measurable fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (∏ j : Fin (m + 1), ∑ t ∈ sub j (b j),
        w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ)) := by
    intro b
    refine (Finset.measurable_prod Finset.univ fun j _ ↦
      Finset.measurable_sum (sub j (b j)) fun t _ ↦ measurable_const.mul
        (measurable_const.indicator ?_)).pow_const _
    have htset : paraboloidNormalTube (c j t) (p j t) 1 =
        ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin (m + 1)) |
          |(x i.castSucc - p j t i.castSucc) +
            c j t i * (x (Fin.last m) - p j t (Fin.last m))| ≤ 1} := by
      ext x; simp [paraboloidNormalTube]
    rw [htset]
    refine MeasurableSet.iInter fun i ↦ (isClosed_le ?_ continuous_const).measurableSet
    exact ((((PiLp.continuous_apply 2 _ i.castSucc).sub continuous_const).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ (Fin.last m)).sub continuous_const))).abs)
  calc ∫⁻ x in box_x,
          (∏ j : Fin (m + 1), ∑ t ∈ s j,
            w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ))
          ∂volume
      ≤ ∫⁻ x in box_x, ∑ b : Fin (m + 1) → Grid,
          (∏ j : Fin (m + 1), ∑ t ∈ sub j (b j),
            w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ))
          ∂volume := setLIntegral_mono' hmeas_box fun x _ ↦ hpt x
    _ = ∑ b : Fin (m + 1) → Grid, ∫⁻ x in box_x,
          (∏ j : Fin (m + 1), ∑ t ∈ sub j (b j),
            w j t * (paraboloidNormalTube (c j t) (p j t) 1).indicator 1 x) ^ (1 / (m : ℝ))
          ∂volume := lintegral_finsetSum Finset.univ fun b _ ↦ hmeas_term b
    _ ≤ ∑ _b : Fin (m + 1) → Grid,
          ENNReal.ofReal (C_ang * R ^ ε) *
            (∏ j : Fin (m + 1), ∑ t ∈ s j, w j t) ^ (1 / (m : ℝ)) :=
        Finset.sum_le_sum fun b _ ↦ hterm b
    _ = ENNReal.ofReal (C * R ^ ε) *
          (∏ j : Fin (m + 1), ∑ t ∈ s j, w j t) ^ (1 / (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [C]; ring

end ParaboloidNormalKakeya

end MeasureTheory
