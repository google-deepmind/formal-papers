module

public import PaperLib.NumberTheory.Discrepancy.RothLowerBound
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Nat.ChineseRemainder

/-!
# Sequence Discrepancy, Uniform Distribution, van Aardenne-Ehrenfest, and Halton Sequences

Discrepancy theory for infinite sequences $\omega : \mathbb{N} \to \mathbb{R}^d$ ($1$-indexed via
`seqPrefix`), normalized $L_\infty$ star and extreme sequence discrepancies, uniform distribution
in $[0, 1]^d$, $L_2 \le L_\infty$ domination and Roth's normalized $L_\infty$ lower bounds, van
Aardenne-Ehrenfest's theorem, and Halton low-discrepancy sequences in all dimensions $d$.

## Main declarations

* `NumberTheory.Discrepancy.seqPrefix`, `NumberTheory.Discrepancy.pointCount_seqPrefix_eq_card_Icc`,
  `NumberTheory.Discrepancy.seqStarDiscrepancy`, `NumberTheory.Discrepancy.seqExtremeDiscrepancy`.
* `NumberTheory.Discrepancy.IsUniformlyDistributedCube`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_tfae`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_openBox`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff`.
* `NumberTheory.Discrepancy.l2StarDiscrepancy_le_linfStarDiscrepancy`,
  `NumberTheory.Discrepancy.l2ExtremeDiscrepancy_le_linfExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.roth_lower_bound_seqStarDiscrepancy`,
  `NumberTheory.Discrepancy.roth_lower_bound_seqExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.van_aardenne_ehrenfest_seqStarDiscrepancy`,
  `NumberTheory.Discrepancy.van_aardenne_ehrenfest_seqExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.not_bddAbove_mul_seqStarDiscrepancy`,
  `NumberTheory.Discrepancy.not_bddAbove_mul_seqExtremeDiscrepancy`.
* `NumberTheory.Discrepancy.radicalInverse`, `NumberTheory.Discrepancy.haltonSeq`,
  `NumberTheory.Discrepancy.abs_localDiscrepancy_haltonSeq_elementary_le_one`,
  `NumberTheory.Discrepancy.exists_seqExtremeDiscrepancy_haltonSeq_le`,
  `NumberTheory.Discrepancy.exists_seqStarDiscrepancy_haltonSeq_le`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq`.

## References

* Manuel Hauke, Agamemnon Zafeiropoulos, *Weak Poissonian Correlations*, arXiv:2112.11813 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Sequence Prefixes, Supremum Guards, and Normalized Discrepancies -/

/-- The $1$-indexed $N$-point prefix $k \mapsto \omega(k + 1)$ of $\omega$. -/
def seqPrefix {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : Fin N → Fin d → ℝ := fun k ↦ ω (k.val + 1)

theorem seqPrefix_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqPrefix ω N = fun k ↦ ω (k.val + 1) := rfl

@[simp, grind =] theorem seqPrefix_apply {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) (k : Fin N) :
    seqPrefix ω N k = ω (k.val + 1) := rfl

/-- Point count of `seqPrefix ω N` equals the filtered cardinality on `Finset.Icc 1 N`. -/
theorem pointCount_seqPrefix_eq_card_Icc {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ)
    (B : Set (Fin d → ℝ)) [DecidablePred fun j : ℕ ↦ ω j ∈ B] :
    pointCount (seqPrefix ω N) B = ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ B).card := by
  let _ : DecidablePred fun k : Fin N ↦ seqPrefix ω N k ∈ B :=
    fun k ↦ inferInstanceAs (Decidable (ω (k.val + 1) ∈ B))
  rw [pointCount_eq_card_filter]
  refine Finset.card_bij (fun (k : Fin N) _ ↦ k.val + 1)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) fun j hj ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [seqPrefix_apply, show j - 1 + 1 = j by omega] using hj.2⟩, by simp; omega⟩

private lemma abs_localDiscrepancy_axisBox_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) : |localDiscrepancy P (axisBox x y)| ≤ (N : ℝ) :=
  abs_localDiscrepancy_le P (by
    rw [volume_real_axisBox hxy]
    exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hxy i)) fun i _ ↦ by
      have h0 : 0 ≤ x i := hx.1 i; have h1 : y i ≤ 1 := hy.2 i; linarith)

/-- Boundedness above of the supremum set defining `linfStarDiscrepancy`. -/
theorem bddAbove_abs_localDiscrepancy_star {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    BddAbove ((fun t ↦ |localDiscrepancy P (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨t, ht, rfl⟩
  exact abs_localDiscrepancy_axisBox_le_card P ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht (fun i ↦ ht.1 i)

/-- Boundedness above of the supremum set defining `linfExtremeDiscrepancy`. -/
theorem bddAbove_abs_localDiscrepancy_extreme {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |localDiscrepancy P (axisBox x y)|} := by
  refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact abs_localDiscrepancy_axisBox_le_card P hx hy hxy

/-- Unnormalized $L_\infty$ star discrepancy is bounded above by $N$. -/
theorem linfStarDiscrepancy_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfStarDiscrepancy P ≤ (N : ℝ) := by
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_localDiscrepancy_axisBox_le_card P ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht (fun i ↦ ht.1 i)

/-- Unnormalized $L_\infty$ extreme discrepancy is bounded above by $N$. -/
theorem linfExtremeDiscrepancy_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfExtremeDiscrepancy P ≤ (N : ℝ) := by
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩; exact abs_localDiscrepancy_axisBox_le_card P hx hy hxy

/-- Normalized $L_\infty$ star discrepancy $D_N^*(\omega) = N^{-1} D_N^*(\omega_1, \dots,
\omega_N)$. -/
noncomputable def seqStarDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  linfStarDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqStarDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqStarDiscrepancy ω N = linfStarDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

/-- Normalized $L_\infty$ extreme discrepancy $D_N(\omega) = N^{-1} D_N(\omega_1, \dots,
\omega_N)$. -/
noncomputable def seqExtremeDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  linfExtremeDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqExtremeDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqExtremeDiscrepancy ω N = linfExtremeDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

@[simp, grind =] theorem seqStarDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqStarDiscrepancy ω 0 = 0 := by simp [seqStarDiscrepancy_def]

@[simp, grind =] theorem seqExtremeDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqExtremeDiscrepancy ω 0 = 0 := by simp [seqExtremeDiscrepancy_def]

/-- Nonnegativity of `seqStarDiscrepancy`. -/
theorem seqStarDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqStarDiscrepancy ω N := div_nonneg (linfStarDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Nonnegativity of `seqExtremeDiscrepancy`. -/
theorem seqExtremeDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqExtremeDiscrepancy ω N :=
  div_nonneg (linfExtremeDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Upper bound `seqStarDiscrepancy ω N ≤ 1`. -/
theorem seqStarDiscrepancy_le_one {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqStarDiscrepancy ω N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (div_le_one (by positivity)).mpr (linfStarDiscrepancy_le_card _)

/-- Upper bound `seqExtremeDiscrepancy ω N ≤ 1`. -/
theorem seqExtremeDiscrepancy_le_one {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqExtremeDiscrepancy ω N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (div_le_one (by positivity)).mpr (linfExtremeDiscrepancy_le_card _)

/-- Star discrepancy never exceeds extreme discrepancy for any sequence prefix. -/
theorem seqStarDiscrepancy_le_extreme {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqStarDiscrepancy ω N ≤ seqExtremeDiscrepancy ω N :=
  div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme _) (Nat.cast_nonneg N)

/-- Extreme discrepancy is bounded by $2^d$ times star discrepancy for any sequence prefix. -/
theorem seqExtremeDiscrepancy_le_two_pow_mul_star {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqExtremeDiscrepancy ω N ≤ (2 : ℝ) ^ d * seqStarDiscrepancy ω N := by
  rw [seqExtremeDiscrepancy_def, seqStarDiscrepancy_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (linfExtremeDiscrepancy_le_two_pow_mul_star _)
    (Nat.cast_nonneg N)

/-- Pointwise box frequency error is bounded by `seqExtremeDiscrepancy ω N` for $N \ge 1$. -/
theorem abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) {N : ℕ} (hN : 1 ≤ N) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) [DecidablePred fun j : ℕ ↦ ω j ∈ axisBox x y] :
    |(((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox x y).card : ℝ) / (N : ℝ) -
        volume.real (axisBox x y)| ≤ seqExtremeDiscrepancy ω N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← pointCount_seqPrefix_eq_card_Icc, seqExtremeDiscrepancy_def,
    show (pointCount (seqPrefix ω N) (axisBox x y) : ℝ) / (N : ℝ) - volume.real (axisBox x y) =
      localDiscrepancy (seqPrefix ω N) (axisBox x y) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right
    (abs_localDiscrepancy_le_linfExtremeDiscrepancy _ hx hy hxy) hNpos.le

/-- Pointwise anchored-box frequency error is bounded by `seqStarDiscrepancy ω N` for $N \ge 1$. -/
theorem abs_div_card_filter_axisBox_zero_sub_volume_le_seqStarDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) {N : ℕ} (hN : 1 ≤ N) {t : Fin d → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) [DecidablePred fun j : ℕ ↦ ω j ∈ axisBox 0 t] :
    |(((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox 0 t).card : ℝ) / (N : ℝ) -
        volume.real (axisBox 0 t)| ≤ seqStarDiscrepancy ω N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← pointCount_seqPrefix_eq_card_Icc, seqStarDiscrepancy_def,
    show (pointCount (seqPrefix ω N) (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t) =
      localDiscrepancy (seqPrefix ω N) (axisBox 0 t) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right (abs_localDiscrepancy_le_linfStarDiscrepancy _ ht) hNpos.le

/-! ### 2. Uniform Distribution on $[0, 1]^d$ -/

/-- A sequence $\omega : \mathbb{N} \to \mathbb{R}^d$ is uniformly distributed in $[0, 1]^d$ if for
every axis-aligned half-open box $[x, y)$ ($x, y \in [0, 1]^d$, $x_i \le y_i$), the proportion of
$j \in \{1, \dots, N\}$ with $\omega_j \in [x, y)$ tends to $\lambda([x, y))$. -/
def IsUniformlyDistributedCube {d : ℕ} (ω : ℕ → Fin d → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1, (∀ i, x i ≤ y i) →
    Filter.Tendsto (fun N : ℕ ↦ (@Finset.filter ℕ (fun j ↦ ω j ∈ axisBox x y)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card / (N : ℝ))
      Filter.atTop (nhds (volume.real (axisBox x y)))

theorem isUniformlyDistributedCube_def {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω =
      (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1, (∀ i, x i ≤ y i) →
        Filter.Tendsto (fun N : ℕ ↦ (@Finset.filter ℕ (fun j ↦ ω j ∈ axisBox x y)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card / (N : ℝ))
          Filter.atTop (nhds (volume.real (axisBox x y)))) := rfl

@[simp, grind =] theorem isUniformlyDistributedCube_iff {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1, (∀ i, x i ≤ y i) →
        Filter.Tendsto (fun N : ℕ ↦ (pointCount (seqPrefix ω N) (axisBox x y) : ℝ) / (N : ℝ))
          Filter.atTop (nhds (volume.real (axisBox x y))) := by
  rw [isUniformlyDistributedCube_def]; refine forall₅_congr fun _ _ _ _ _ ↦ ?_
  simp_rw [@pointCount_seqPrefix_eq_card_Icc _ ω _ _ (fun _ ↦ Classical.propDecidable _)]

private lemma prod_sub_prod_le_sum_sub {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb : ∀ i ∈ s, b i ≤ 1) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha_s := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hab_s := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hb_s := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    nlinarith [Finset.prod_le_one₀ (fun j hj ↦ (ha_s j hj).trans (hab_s j hj)) hb_s,
      Finset.prod_le_prod₀ ha_s hab_s, ha i (Finset.mem_insert_self i s),
      hab i (Finset.mem_insert_self i s), hb i (Finset.mem_insert_self i s), ih ha_s hab_s hb_s]

private lemma pointCount_mono_set {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) : pointCount P A ≤ pointCount P B := by
  classical
  rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hAB (Finset.mem_filter.mp hk).2⟩

private lemma abs_localDiscrepancy_sandwich {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {u t v : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) (hut : ∀ i, u i ≤ t i) (htv : ∀ i, t i ≤ v i) :
    |localDiscrepancy P (axisBox 0 t)| ≤
      max |localDiscrepancy P (axisBox 0 u)| |localDiscrepancy P (axisBox 0 v)| +
        (N : ℝ) * (volume.real (axisBox 0 v) - volume.real (axisBox 0 u)) := by
  set M := max |localDiscrepancy P (axisBox 0 u)| |localDiscrepancy P (axisBox 0 v)|
  have hcnt1 : (pointCount P (axisBox 0 u) : ℝ) ≤ pointCount P (axisBox 0 t) :=
    Nat.cast_le.mpr (pointCount_mono_set P fun _ hz ↦
      mem_axisBox.mpr fun i ↦ ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.trans_le (hut i)⟩)
  have hcnt2 : (pointCount P (axisBox 0 t) : ℝ) ≤ pointCount P (axisBox 0 v) :=
    Nat.cast_le.mpr (pointCount_mono_set P fun _ hz ↦
      mem_axisBox.mpr fun i ↦ ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.trans_le (htv i)⟩)
  have hvol {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
      (N : ℝ) * volume.real (axisBox 0 a) ≤ (N : ℝ) * volume.real (axisBox 0 b) :=
    mul_le_mul_of_nonneg_left (by
      rw [volume_real_axisBox_zero ha, volume_real_axisBox_zero (fun i ↦ (ha i).trans (hab i))]
      exact Finset.prod_le_prod₀ (fun i _ ↦ ha i) (fun i _ ↦ hab i)) (Nat.cast_nonneg N)
  have hlu : -M ≤ localDiscrepancy P (axisBox 0 u) := (abs_le.mp (le_max_left _ _)).1
  have hrv : localDiscrepancy P (axisBox 0 v) ≤ M := (abs_le.mp (le_max_right _ _)).2
  rw [localDiscrepancy_def] at hlu hrv ⊢
  exact abs_le.mpr
    ⟨by linarith [hvol (fun i ↦ (hu i).trans (hut i)) htv], by linarith [hvol hu hut]⟩

private lemma exists_mesh_sandwich {d : ℕ} {B : Fin d → ℕ} (hB : ∀ i, 1 ≤ B i)
    {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    ∃ K₁ K₂ : Fin d → ℕ, (∀ i, K₁ i ≤ B i ∧ K₂ i ≤ B i) ∧
      (∀ i, (K₁ i : ℝ) / (B i : ℝ) ≤ t i ∧ t i ≤ (K₂ i : ℝ) / (B i : ℝ)) ∧
      volume.real (axisBox 0 fun i ↦ (K₂ i : ℝ) / (B i : ℝ)) -
        volume.real (axisBox 0 fun i ↦ (K₁ i : ℝ) / (B i : ℝ)) ≤ ∑ i : Fin d, (1 / (B i : ℝ)) := by
  let K₁ (i : Fin d) : ℕ := ⌊t i * (B i : ℝ)⌋₊
  let K₂ (i : Fin d) : ℕ := min (K₁ i + 1) (B i)
  have hBpos (i : Fin d) : (0 : ℝ) < (B i : ℝ) := by exact_mod_cast hB i
  have hK₁_le (i : Fin d) : K₁ i ≤ B i := by
    have hfl : ⌊((B i : ℕ) : ℝ)⌋₊ = B i := Nat.floor_natCast (B i)
    rw [← hfl]; exact Nat.floor_mono (by have h1 : t i ≤ 1 := ht.2 i; nlinarith [hBpos i])
  have hsand (i : Fin d) : (K₁ i : ℝ) / (B i : ℝ) ≤ t i ∧ t i ≤ (K₂ i : ℝ) / (B i : ℝ) := by
    refine ⟨(div_le_iff₀ (hBpos i)).mpr (Nat.floor_le (mul_nonneg (ht.1 i) (hBpos i).le)),
      (le_div_iff₀ (hBpos i)).mpr ?_⟩
    dsimp only [K₂, K₁]; by_cases hlt : ⌊t i * (B i : ℝ)⌋₊ < B i
    · rw [min_eq_left hlt, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (t i * (B i : ℝ))).le
    · rw [min_eq_right (by omega)]; have h1 : t i ≤ 1 := ht.2 i; nlinarith [hBpos i]
  refine ⟨K₁, K₂, fun i ↦ ⟨hK₁_le i, min_le_right _ _⟩, hsand, ?_⟩
  rw [volume_real_axisBox_zero (fun i ↦ div_nonneg (Nat.cast_nonneg _) (hBpos i).le),
    volume_real_axisBox_zero (fun i ↦ div_nonneg (Nat.cast_nonneg _) (hBpos i).le)]
  exact (prod_sub_prod_le_sum_sub Finset.univ
    (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (hBpos i).le)
    (fun i _ ↦ (hsand i).1.trans (hsand i).2)
    (fun i _ ↦ (div_le_one (hBpos i)).mpr (by exact_mod_cast min_le_right _ _))).trans
    (Finset.sum_le_sum fun i _ ↦ by
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ (hBpos i).le
      have : ((K₂ i : ℕ) : ℝ) ≤ (K₁ i : ℝ) + 1 := by exact_mod_cast min_le_left (K₁ i + 1) (B i)
      linarith)

private lemma tendsto_of_approx_bounds {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ (lo hi : ℕ → ℝ) (a b : ℝ), L - ε / 2 < a ∧ b < L + ε / 2 ∧
      (∀ᶠ N in Filter.atTop, lo N ≤ f N ∧ f N ≤ hi N) ∧
      Filter.Tendsto lo Filter.atTop (nhds a) ∧ Filter.Tendsto hi Filter.atTop (nhds b)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨lo, hi, a, b, ha, hb, hsand, hlo, hhi⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsand.and
    ((Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlo (ε / 2) (by positivity))).and
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hhi (ε / 2) (by positivity)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hN₀ N hN; rw [Real.dist_eq] at h3 h4 ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h4).2]⟩

private lemma tendsto_seqStarDiscrepancy_of_ud {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsUniformlyDistributedCube ω) :
    Filter.Tendsto (seqStarDiscrepancy ω) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((3 * (d : ℝ)) / ε)
  have hM1 : 1 ≤ M := by
    by_contra h; obtain rfl : M = 0 := by omega
    linarith [show (0 : ℝ) ≤ 3 * (d : ℝ) / ε by positivity]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hdM : (d : ℝ) / (M : ℝ) < ε / 3 := (div_lt_iff₀ hMpos).mpr
    (by have := mul_lt_mul_of_pos_right hM hε; rw [div_mul_cancel₀ _ hε.ne'] at this; linarith)
  let gridPt (g : Fin d → Fin (M + 1)) : Fin d → ℝ := fun i ↦ ((g i).val : ℝ) / (M : ℝ)
  have hgrid_mem (g : Fin d → Fin (M + 1)) : gridPt g ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hMpos.le,
     fun i ↦ (div_le_one hMpos).mpr (by exact_mod_cast Nat.le_of_lt_succ (g i).isLt)⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
    (Filter.eventually_all.mpr fun g ↦ Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp
      ((isUniformlyDistributedCube_iff ω).mp hω 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩ (gridPt g)
        (hgrid_mem g) (fun i ↦ (hgrid_mem g).1 i)) (ε / 3) (by positivity))))
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN1, hgridN⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqStarDiscrepancy_nonneg ω N), seqStarDiscrepancy_def]
  have hlinf : linfStarDiscrepancy (seqPrefix ω N) ≤ (N : ℝ) * (2 * ε / 3) := by
    rw [linfStarDiscrepancy_def]
    refine csSup_le ⟨|localDiscrepancy (seqPrefix ω N) (axisBox 0 0)|, 0,
      ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨K₁, K₂, hK, hsand, hvol⟩ := exists_mesh_sandwich (B := fun _ ↦ M) (fun _ ↦ hM1) ht
    have hloc_g (g : Fin d → Fin (M + 1)) :
        |localDiscrepancy (seqPrefix ω N) (axisBox 0 (gridPt g))| ≤ (N : ℝ) * (ε / 3) := by
      have hg := hgridN g; rw [Real.dist_eq] at hg
      rw [show localDiscrepancy (seqPrefix ω N) (axisBox 0 (gridPt g)) =
          (N : ℝ) * ((pointCount (seqPrefix ω N) (axisBox 0 (gridPt g)) : ℝ) / (N : ℝ) -
            volume.real (axisBox 0 (gridPt g))) by
          rw [localDiscrepancy_def]; field_simp [hNpos.ne'], abs_mul, abs_of_pos hNpos]
      exact mul_le_mul_of_nonneg_left hg.le hNpos.le
    let g₁ : Fin d → Fin (M + 1) := fun i ↦ ⟨K₁ i, Nat.lt_succ_of_le (hK i).1⟩
    let g₂ : Fin d → Fin (M + 1) := fun i ↦ ⟨K₂ i, Nat.lt_succ_of_le (hK i).2⟩
    have hvol' : volume.real (axisBox 0 (gridPt g₂)) - volume.real (axisBox 0 (gridPt g₁)) ≤
        (d : ℝ) / (M : ℝ) := by simpa [gridPt, g₁, g₂, div_eq_mul_inv] using hvol
    dsimp only
    exact (abs_localDiscrepancy_sandwich _ (fun i ↦ (hgrid_mem g₁).1 i)
      (fun i ↦ (hsand i).1) (fun i ↦ (hsand i).2)).trans
      ((add_le_add (max_le (hloc_g g₁) (hloc_g g₂))
        (mul_le_mul_of_nonneg_left hvol' hNpos.le)).trans (by nlinarith))
  exact ((div_le_div_of_nonneg_right hlinf hNpos.le).trans_eq
    (mul_div_cancel_left₀ _ hNpos.ne')).trans_lt (by linarith)

/-- Unconditional three-way equivalence between uniform distribution in $[0, 1]^d$, vanishing
extreme discrepancy, and vanishing star discrepancy. -/
theorem isUniformlyDistributedCube_tfae {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    List.TFAE
      [IsUniformlyDistributedCube ω,
       Filter.Tendsto (seqExtremeDiscrepancy ω) Filter.atTop (nhds 0),
       Filter.Tendsto (seqStarDiscrepancy ω) Filter.atTop (nhds 0)] := by
  tfae_have 1 → 3 := tendsto_seqStarDiscrepancy_of_ud
  tfae_have 3 → 2 := fun h ↦
    squeeze_zero (seqExtremeDiscrepancy_nonneg ω) (seqExtremeDiscrepancy_le_two_pow_mul_star ω)
      (by simpa using h.const_mul ((2 : ℝ) ^ d))
  tfae_have 2 → 1 := fun h ↦ by
    classical
    rw [isUniformlyDistributedCube_iff]; intro x hx y hy hxy
    rw [Metric.tendsto_atTop] at h ⊢; intro ε hε
    obtain ⟨N₀, hN₀⟩ := h ε hε; refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hlt := hN₀ N ((le_max_left N₀ 1).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqExtremeDiscrepancy_nonneg ω N)] at hlt
    rw [Real.dist_eq, pointCount_seqPrefix_eq_card_Icc]
    exact (abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy ω
      ((le_max_right N₀ 1).trans hN) hx hy hxy).trans_lt hlt
  tfae_finish

/-- Uniform distribution in $[0, 1]^d$ is equivalent to $D_N(\omega) \to 0$. -/
theorem isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      Filter.Tendsto (seqExtremeDiscrepancy ω) Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_tfae ω).out 1 2

/-- Uniform distribution in $[0, 1]^d$ is equivalent to $D_N^*(\omega) \to 0$. -/
theorem isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      Filter.Tendsto (seqStarDiscrepancy ω) Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_tfae ω).out 1 3

/-- Vanishing extreme discrepancy is equivalent to vanishing star discrepancy. -/
theorem tendsto_seqExtremeDiscrepancy_iff_tendsto_seqStarDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    Filter.Tendsto (seqExtremeDiscrepancy ω) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (seqStarDiscrepancy ω) Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_tfae ω).out 2 3

/-- Open-box characterization of uniform distribution in $[0, 1]^d$. -/
theorem isUniformlyDistributedCube_iff_openBox {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1, (∀ i, x i ≤ y i) →
        Filter.Tendsto (fun N : ℕ ↦
          (@Finset.filter ℕ (fun j ↦ ω j ∈ Set.pi Set.univ fun i ↦ Set.Ioo (x i) (y i))
            (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card / (N : ℝ))
          Filter.atTop (nhds (volume.real (axisBox x y))) := by
  classical
  let openBox (x y : Fin d → ℝ) : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (x i) (y i)
  have hrew (B : Set (Fin d → ℝ)) (N : ℕ) :
      ((@Finset.filter ℕ (fun j ↦ ω j ∈ B) (fun _ ↦ Classical.propDecidable _)
        (Finset.Icc 1 N)).card : ℝ) / (N : ℝ) = (pointCount (seqPrefix ω N) B : ℝ) / (N : ℝ) := by
    rw [@pointCount_seqPrefix_eq_card_Icc _ ω N B (fun _ ↦ Classical.propDecidable _)]
  have hfreq_mono {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) (N : ℕ) :
      (pointCount (seqPrefix ω N) A : ℝ) / (N : ℝ) ≤
        (pointCount (seqPrefix ω N) B : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono_set _ hAB)) (Nat.cast_nonneg N)
  have hopen_sub (x y : Fin d → ℝ) : openBox x y ⊆ axisBox x y := fun _ hz ↦
    mem_axisBox.mpr fun i ↦ ⟨(hz i (Set.mem_univ i)).1.le, (hz i (Set.mem_univ i)).2⟩
  have hvol_diff {a b y : Fin d → ℝ} {δ : ℝ} (ha0 : ∀ i, 0 ≤ a i) (hy1 : ∀ i, y i ≤ 1)
      (hab : ∀ i, a i ≤ b i) (hby : ∀ i, b i ≤ y i) (hδ : ∀ i, b i - a i ≤ δ) :
      volume.real (axisBox a y) - volume.real (axisBox b y) ≤ (d : ℝ) * δ := by
    rw [volume_real_axisBox (fun i ↦ (hab i).trans (hby i)), volume_real_axisBox hby]
    calc ∏ i : Fin d, (y i - a i) - ∏ i : Fin d, (y i - b i)
        ≤ ∑ i : Fin d, ((y i - a i) - (y i - b i)) :=
          prod_sub_prod_le_sum_sub Finset.univ (fun i _ ↦ sub_nonneg.mpr (hby i))
            (fun i _ ↦ by linarith [hab i]) (fun i _ ↦ by linarith [ha0 i, hy1 i])
      _ ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ ↦ by linarith [hδ i]
      _ = (d : ℝ) * δ := by simp
  simp_rw [hrew, isUniformlyDistributedCube_iff]; constructor
  · intro hω x hx y hy hxy
    by_cases hstrict : ∀ i, x i < y i
    · refine tendsto_of_approx_bounds fun ε hε ↦ ?_
      let S : Finset ℝ := insert (ε / (2 * ((d : ℝ) + 1)))
        (Finset.univ.image fun i : Fin d ↦ (y i - x i) / 2)
      let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
      have hδ_pos : 0 < δ := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr
        · positivity
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; linarith [hstrict i]
      let u : Fin d → ℝ := fun i ↦ x i + δ
      have hu_lt (i : Fin d) : u i < y i := by
        have := Finset.min'_le S _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        dsimp only [u]; linarith [hstrict i]
      have hu_mem : u ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
        ⟨fun i ↦ by have : 0 ≤ x i := hx.1 i; change 0 ≤ x i + δ; linarith,
         fun i ↦ (hu_lt i).le.trans (hy.2 i)⟩
      have hdδ : (d : ℝ) * δ < ε / 2 := by
        have hden : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
        have hle := Finset.min'_le S _ (Finset.mem_insert_self _ _)
        exact ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_lt
          (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))).trans_eq
          (by field_simp [hden.ne'])
      have hvd := (hvol_diff hx.1 hy.2 (fun i ↦ by dsimp only [u]; linarith)
        (fun i ↦ (hu_lt i).le) (fun i ↦ by dsimp only [u]; linarith)).trans_lt hdδ
      have hsub_in : axisBox u y ⊆ openBox x y := fun _ hz i _ ↦
        ⟨by have := (mem_axisBox.mp hz i).1; dsimp only [u] at this; linarith,
          (mem_axisBox.mp hz i).2⟩
      exact ⟨_, _, volume.real (axisBox u y), volume.real (axisBox x y), by linarith, by linarith,
        Filter.Eventually.of_forall fun N ↦ ⟨hfreq_mono hsub_in N, hfreq_mono (hopen_sub x y) N⟩,
        hω u hu_mem y hy (fun i ↦ (hu_lt i).le), hω x hx y hy hxy⟩
    · push Not at hstrict; obtain ⟨i₀, hi₀⟩ := hstrict
      have hempty : openBox x y = ∅ := by
        ext z; simp only [openBox, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies,
          Set.mem_empty_iff_false, iff_false]; intro hz; linarith [(hz i₀).1, (hz i₀).2]
      rw [volume_real_axisBox hxy, Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith [hxy i₀])]
      simp_rw [show (Set.pi Set.univ fun i ↦ Set.Ioo (x i) (y i)) = ∅ from hempty,
        pointCount_empty, Nat.cast_zero, zero_div]; exact tendsto_const_nhds
  · intro hopen x hx y hy hxy
    refine tendsto_of_approx_bounds fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * ((d : ℝ) + 1)); have hδ_pos : 0 < δ := by positivity
    let u : Fin d → ℝ := fun i ↦ max 0 (x i - δ)
    have hu_le_x (i : Fin d) : u i ≤ x i := max_le (hx.1 i) (by linarith)
    have hu_mem : u ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun _ ↦ le_max_left _ _, fun i ↦ (hu_le_x i).trans (hx.2 i)⟩
    have hu_le_y (i : Fin d) : u i ≤ y i := (hu_le_x i).trans (hxy i)
    have hden : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    have hdδ : (d : ℝ) * δ < ε / 2 := (mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos).trans_eq
      (by dsimp only [δ]; field_simp [hden.ne'])
    have hvd : volume.real (axisBox u y) - volume.real (axisBox x y) < ε / 2 :=
      (hvol_diff hu_mem.1 hy.2 hu_le_x hxy fun i ↦ by linarith [le_max_right 0 (x i - δ)]).trans_lt
        hdδ
    have hvol01 : volume.real (axisBox (0 : Fin d → ℝ) 1) = 1 := by
      rw [volume_real_axisBox_zero (t := (1 : Fin d → ℝ)) (fun _ ↦ zero_le_one)]; simp
    refine ⟨_, fun N ↦ (pointCount (seqPrefix ω N) (openBox u y) : ℝ) / (N : ℝ) +
        (1 - (pointCount (seqPrefix ω N) (openBox 0 1) : ℝ) / (N : ℝ)),
      volume.real (axisBox x y), volume.real (axisBox u y) + (1 - 1),
      by linarith, by linarith, (Filter.eventually_ge_atTop 1).mono fun N hN1 ↦ ?_,
      hopen x hx y hy hxy, (hopen u hu_mem y hy hu_le_y).add
        (tendsto_const_nhds.sub (hvol01 ▸ hopen 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩ 1
          ⟨fun _ ↦ zero_le_one, le_rfl⟩ (fun _ ↦ zero_le_one)))⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    refine ⟨hfreq_mono (hopen_sub x y) N, ?_⟩; simp_rw [pointCount_seqPrefix_eq_card_Icc]
    have hcard_hi : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox x y).card ≤
        ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox u y).card +
          ((Finset.Icc 1 N).filter fun j ↦ ω j ∉ openBox 0 1).card := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_filter] at hj; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h0 : ω j ∈ openBox 0 1
      · exact Or.inl ⟨hj.1, fun i _ ↦ ⟨max_lt (h0 i (Set.mem_univ i)).1
          (by linarith [(mem_axisBox.mp hj.2 i).1]), (mem_axisBox.mp hj.2 i).2⟩⟩
      · exact Or.inr ⟨hj.1, h0⟩
    have hcomp : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox 0 1).card +
        ((Finset.Icc 1 N).filter fun j ↦ ω j ∉ openBox 0 1).card = N := by
      simpa [Nat.card_Icc] using Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 N) (p := fun j ↦ ω j ∈ openBox 0 1)
    have h1' : (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox x y).card : ℝ) ≤
        (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox u y).card : ℝ) +
          (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ openBox 0 1).card : ℝ) := by
      exact_mod_cast hcard_hi
    have h2' : (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox 0 1).card : ℝ) +
        (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ openBox 0 1).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcomp
    calc (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox x y).card : ℝ) / (N : ℝ)
        ≤ ((((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox u y).card : ℝ) +
            ((N : ℝ) - (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ openBox 0 1).card : ℝ))) /
            (N : ℝ) := div_le_div_of_nonneg_right (by linarith) hNpos.le
      _ = _ := by field_simp [hNpos.ne']

/-- One-dimensional bridge: uniform distribution in $[0, 1]^1$ of `j ↦ fun _ ↦ Int.fract (s j)` is
equivalent to `Real.IsEquidistributedModOne s`. -/
theorem isUniformlyDistributedCube_finOne_fract_iff (s : ℕ → ℝ) :
    IsUniformlyDistributedCube (fun j (_ : Fin 1) ↦ Int.fract (s j)) ↔
      Real.IsEquidistributedModOne s := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract (s j)
  have hmem (a b : ℝ) (j : ℕ) : ω j ∈ axisBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ↔
      a ≤ Int.fract (s j) ∧ Int.fract (s j) < b := by simp [ω, mem_axisBox, Set.mem_Ico]
  have hvol {a b : ℝ} (hab : a ≤ b) :
      volume.real (axisBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) = b - a := by
    rw [volume_real_axisBox (fun _ ↦ hab)]; simp
  have hcnt_le {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ j, p j → q j) (N : ℕ) :
      (((Finset.Icc 1 N).filter p).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter q).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, h j (Finset.mem_filter.mp hj).2⟩))
      (Nat.cast_nonneg N)
  constructor
  · intro hω; rw [Real.isEquidistributedModOne_iff]; intro a b ha hab hb
    have hbox (c : ℝ) (hac : a ≤ c) (hc : c ≤ 1) := hvol hac ▸
      (isUniformlyDistributedCube_iff ω).mp hω (fun _ ↦ a) ⟨fun _ ↦ ha, fun _ ↦ hac.trans hc⟩
        (fun _ ↦ c) ⟨fun _ ↦ ha.trans hac, fun _ ↦ hc⟩ (fun _ ↦ hac)
    by_cases hb1 : b = 1
    · subst hb1; refine (hbox 1 hab.le le_rfl).congr fun N ↦ ?_
      rw [pointCount_seqPrefix_eq_card_Icc]
      have hf : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ axisBox (fun _ ↦ a) (fun _ ↦ 1)) =
          (Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ 1 :=
        Finset.filter_congr fun j _ ↦ by
          rw [hmem]; exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, Int.fract_lt_one (s j)⟩⟩
      rw [hf]
    · refine tendsto_of_approx_bounds fun ε hε ↦ ?_
      let b' : ℝ := min 1 (b + ε / 4)
      have hb_lt : b < b' := lt_min (lt_of_le_of_ne hb hb1) (by linarith)
      refine ⟨_, _, b - a, b' - a, by linarith, by linarith [min_le_right 1 (b + ε / 4)],
        Filter.Eventually.of_forall fun N ↦ ?_, hbox b hab.le hb,
        hbox b' (hab.le.trans hb_lt.le) (min_le_left _ _)⟩
      rw [pointCount_seqPrefix_eq_card_Icc, pointCount_seqPrefix_eq_card_Icc]
      exact ⟨hcnt_le (fun j hj ↦ by rw [hmem] at hj; exact ⟨hj.1, hj.2.le⟩) N,
        hcnt_le (fun j hj ↦ by rw [hmem]; exact ⟨hj.1, hj.2.trans_lt hb_lt⟩) N⟩
  · intro hs; rw [isUniformlyDistributedCube_iff]; intro x hx y hy hxy
    rw [show x = fun _ ↦ x 0 from funext fun i ↦ congrArg x (Subsingleton.elim i 0),
      show y = fun _ ↦ y 0 from funext fun i ↦ congrArg y (Subsingleton.elim i 0),
      hvol (hxy 0)]
    set a := x 0; set b := y 0
    by_cases hlt : a < b
    · refine tendsto_of_approx_bounds fun ε hε ↦ ?_
      let b' : ℝ := max ((a + b) / 2) (b - ε / 4)
      have hab' : a < b' := lt_max_of_lt_left (by linarith)
      have hb'_lt : b' < b := max_lt (by linarith) (by linarith)
      refine ⟨_, _, b' - a, b - a, by linarith [le_max_right ((a + b) / 2) (b - ε / 4)],
        by linarith, Filter.Eventually.of_forall fun N ↦ ?_,
        hs a b' (hx.1 0) hab' (hb'_lt.le.trans (hy.2 0)), hs a b (hx.1 0) hlt (hy.2 0)⟩
      rw [pointCount_seqPrefix_eq_card_Icc]
      exact ⟨hcnt_le (fun j hj ↦ by rw [hmem]; exact ⟨hj.1, hj.2.trans_lt hb'_lt⟩) N,
        hcnt_le (fun j hj ↦ by rw [hmem] at hj; exact ⟨hj.1, hj.2.le⟩) N⟩
    · have heq : a = b := le_antisymm (hxy 0) (not_lt.mp hlt)
      simp_rw [show axisBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) = ∅ by
        ext z; simp [mem_axisBox, heq], pointCount_empty, Nat.cast_zero, zero_div, heq, sub_self]
      exact tendsto_const_nhds

/-! ### 3. $L_2 \le L_\infty$, Roth's $L_\infty$ Lower Bound, and van Aardenne-Ehrenfest -/

private lemma setIntegral_le_const_of_vol_le_one {d : ℕ} {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) (hvol : volume s ≤ 1) {f : (Fin d → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ s, f x ≤ C) : ∫ x in s, f x ≤ C := by
  by_cases hint : IntegrableOn f s volume
  · have hfin : volume s ≠ ⊤ := (hvol.trans_lt ENNReal.one_lt_top).ne
    have hvr : volume.real s ≤ 1 := by
      rw [measureReal_def]; exact (ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top).mpr hvol
    exact ((setIntegral_mono_on hint (integrableOn_const hfin) hs hf).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans (by nlinarith)
  · rw [integral_undef hint]; exact hC

/-- The $L_2$ star discrepancy never exceeds the $L_\infty$ star discrepancy. -/
theorem l2StarDiscrepancy_le_linfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2StarDiscrepancy P ≤ linfStarDiscrepancy P := by
  rw [l2StarDiscrepancy_def]
  refine Real.sqrt_le_iff.mpr ⟨linfStarDiscrepancy_nonneg P, ?_⟩; rw [l2StarDiscrepancySq_def]
  exact setIntegral_le_const_of_vol_le_one (measurableSet_unitCube d) (by rw [volume_unitCube])
    (sq_nonneg _) fun t ht ↦ sq_le_sq.mpr ((abs_localDiscrepancy_le_linfStarDiscrepancy P
      ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩).trans
      (le_abs_self _))

/-- The $L_2$ extreme discrepancy never exceeds the $L_\infty$ extreme discrepancy. -/
theorem l2ExtremeDiscrepancy_le_linfExtremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2ExtremeDiscrepancy P ≤ linfExtremeDiscrepancy P := by
  rw [l2ExtremeDiscrepancy_def]
  refine Real.sqrt_le_iff.mpr ⟨linfExtremeDiscrepancy_nonneg P, ?_⟩; rw [l2ExtremeDiscrepancySq_def]
  refine setIntegral_le_const_of_vol_le_one (measurableSet_unitCube d) (by rw [volume_unitCube])
    (sq_nonneg _) fun x hx ↦ ?_
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (x i) 1
  have hS : S ⊆ unitCube d := fun y hy ↦ mem_unitCube.mpr fun i ↦
    ⟨(mem_unitCube.mp hx i).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  exact setIntegral_le_const_of_vol_le_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    ((measure_mono hS).trans (by rw [volume_unitCube])) (sq_nonneg _) fun y hy ↦
    sq_le_sq.mpr ((abs_localDiscrepancy_le_linfExtremeDiscrepancy P
      ⟨fun i ↦ (mem_unitCube.mp hx i).1, fun i ↦ (mem_unitCube.mp hx i).2.le⟩
      ⟨fun i ↦ (mem_unitCube.mp (hS hy) i).1, fun i ↦ (mem_unitCube.mp (hS hy) i).2.le⟩
      (fun i ↦ (hy i (Set.mem_univ i)).1.le)).trans (le_abs_self _))

/-- Roth's normalized $L_\infty$ star discrepancy lower bound in dimension $d \ge 1$. -/
theorem roth_lower_bound_seqStarDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ω : ℕ → Fin d → ℝ) (N : ℕ), 1 ≤ N →
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) ≤ seqStarDiscrepancy ω N := by
  obtain ⟨c, hc, hroth⟩ := roth_lower_bound_l2StarDiscrepancy d hd
  exact ⟨c, hc, fun ω N hN ↦ div_le_div_of_nonneg_right
    ((hroth N hN (seqPrefix ω N)).trans (l2StarDiscrepancy_le_linfStarDiscrepancy _))
    (Nat.cast_nonneg N)⟩

/-- Roth's normalized $L_\infty$ extreme discrepancy lower bound in dimension $d \ge 1$. -/
theorem roth_lower_bound_seqExtremeDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ω : ℕ → Fin d → ℝ) (N : ℕ), 1 ≤ N →
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) ≤
        seqExtremeDiscrepancy ω N := by
  obtain ⟨c, hc, hroth⟩ := roth_lower_bound_seqStarDiscrepancy d hd
  exact ⟨c, hc, fun ω N hN ↦ (hroth ω N hN).trans (seqStarDiscrepancy_le_extreme ω N)⟩

private lemma linfExtremeDiscrepancy_lift2D_le {u : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M) {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ N : ℕ, 1 ≤ N → N ≤ M →
      linfStarDiscrepancy (seqPrefix (fun j (_ : Fin 1) ↦ u j) N) ≤ C) :
    linfExtremeDiscrepancy (fun k : Fin M ↦ ![u (k.val + 1), (k.val : ℝ) / (M : ℝ)]) ≤
      4 * C + 1 := by
  classical
  let P : Fin M → Fin 2 → ℝ := fun k ↦ ![u (k.val + 1), (k.val : ℝ) / (M : ℝ)]
  let ω₁ : ℕ → Fin 1 → ℝ := fun j _ ↦ u j
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  let a : ℕ := ⌈(M : ℝ) * x 1⌉₊; let b : ℕ := ⌈(M : ℝ) * y 1⌉₊
  have hab : a ≤ b := Nat.ceil_mono (mul_le_mul_of_nonneg_left (hxy 1) hMpos.le)
  have hbM : b ≤ M := Nat.ceil_le.mpr (by have hy1 : y 1 ≤ 1 := hy.2 1; nlinarith)
  let B₁ : Set (Fin 1 → ℝ) := axisBox (fun _ ↦ x 0) (fun _ ↦ y 0)
  have hcnt_eq : (pointCount P (axisBox x y) : ℝ) =
      (pointCount (seqPrefix ω₁ b) B₁ : ℝ) - (pointCount (seqPrefix ω₁ a) B₁ : ℝ) := by
    rw [pointCount_seqPrefix_eq_card_Icc, pointCount_seqPrefix_eq_card_Icc,
      pointCount_eq_card_filter]
    have hsub : (Finset.Icc 1 a).filter (fun j ↦ ω₁ j ∈ B₁) ⊆
        (Finset.Icc 1 b).filter (fun j ↦ ω₁ j ∈ B₁) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)
    have hsdiff : (Finset.univ.filter fun k : Fin M ↦ P k ∈ axisBox x y).card =
        (((Finset.Icc 1 b).filter fun j ↦ ω₁ j ∈ B₁) \
          ((Finset.Icc 1 a).filter fun j ↦ ω₁ j ∈ B₁)).card := by
      refine Finset.card_bij (fun (k : Fin M) _ ↦ k.val + 1) ?_
        (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_axisBox, Set.mem_Ico] at hk
        have hk0 := hk 0; have hk1 := hk 1
        simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk0 hk1
        have hka : a ≤ k.val := Nat.ceil_le.mpr (by linarith [(le_div_iff₀ hMpos).mp hk1.1])
        have hkb : k.val < b := Nat.lt_ceil.mpr (by linarith [(div_lt_iff₀ hMpos).mp hk1.2])
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mem_axisBox.mpr fun _ ↦ hk0⟩,
          fun h ↦ by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega⟩
      · intro j hj; rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hj
        have hj1 := Finset.mem_Icc.mp hj.1.1
        have hja : a < j := by
          by_contra h; exact hj.2 ⟨Finset.mem_Icc.mpr ⟨hj1.1, by omega⟩, hj.1.2⟩
        refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_axisBox.mpr fun i ↦ ?_⟩, by simp; omega⟩
        fin_cases i
        · simpa [P, ω₁, B₁, show j - 1 + 1 = j by omega] using mem_axisBox.mp hj.1.2 0
        · simp only [P, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Ico]
          exact ⟨by rw [le_div_iff₀ hMpos, mul_comm]; exact Nat.ceil_le.mp (by omega : a ≤ j - 1),
            by rw [div_lt_iff₀ hMpos, mul_comm]; exact Nat.lt_ceil.mp (by omega : j - 1 < b)⟩
    have hcast : ((Finset.univ.filter fun k : Fin M ↦ P k ∈ axisBox x y).card : ℝ) +
        (((Finset.Icc 1 a).filter fun j ↦ ω₁ j ∈ B₁).card : ℝ) =
        (((Finset.Icc 1 b).filter fun j ↦ ω₁ j ∈ B₁).card : ℝ) := by
      exact_mod_cast (hsdiff ▸ Finset.card_sdiff_add_card_eq_card hsub)
    linarith
  have hbound_1d (n : ℕ) (hn : n ≤ M) : |localDiscrepancy (seqPrefix ω₁ n) B₁| ≤ 2 * C := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [localDiscrepancy_def, pointCount_seqPrefix_eq_card_Icc]; simp; linarith
    · exact (abs_localDiscrepancy_le_linfExtremeDiscrepancy _
        ⟨fun _ ↦ hx.1 0, fun _ ↦ hx.2 0⟩ ⟨fun _ ↦ hy.1 0, fun _ ↦ hy.2 0⟩
        (fun _ ↦ hxy 0)).trans ((linfExtremeDiscrepancy_le_two_pow_mul_star _).trans
        (by rw [pow_one]; linarith [hbound n (by omega) hn]))
  have hrem : |(y 0 - x 0) * (((b : ℝ) - (M : ℝ) * y 1) - ((a : ℝ) - (M : ℝ) * x 1))| ≤ 1 := by
    have hdiff : |((b : ℝ) - (M : ℝ) * y 1) - ((a : ℝ) - (M : ℝ) * x 1)| ≤ 1 := abs_le.mpr
      ⟨by linarith [sub_nonneg.mpr (Nat.le_ceil ((M : ℝ) * y 1)),
            Nat.ceil_lt_add_one (mul_nonneg hMpos.le (hx.1 1))],
       by linarith [sub_nonneg.mpr (Nat.le_ceil ((M : ℝ) * x 1)),
            Nat.ceil_lt_add_one (mul_nonneg hMpos.le (hy.1 1))]⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hxy 0))]
    have hx0 : 0 ≤ x 0 := hx.1 0; have hy0 : y 0 ≤ 1 := hy.2 0
    nlinarith [hxy 0, abs_nonneg (((b : ℝ) - (M : ℝ) * y 1) - ((a : ℝ) - (M : ℝ) * x 1))]
  rw [show localDiscrepancy P (axisBox x y) =
      localDiscrepancy (seqPrefix ω₁ b) B₁ - localDiscrepancy (seqPrefix ω₁ a) B₁ +
      (y 0 - x 0) * (((b : ℝ) - (M : ℝ) * y 1) - ((a : ℝ) - (M : ℝ) * x 1)) by
    rw [localDiscrepancy_def, localDiscrepancy_def, localDiscrepancy_def, hcnt_eq,
      volume_real_axisBox hxy, Fin.prod_univ_two, volume_real_axisBox (fun _ ↦ hxy 0)]
    simp; ring]
  have hsub_abs := abs_sub (localDiscrepancy (seqPrefix ω₁ b) B₁)
    (localDiscrepancy (seqPrefix ω₁ a) B₁)
  linarith [abs_add_le (localDiscrepancy (seqPrefix ω₁ b) B₁ -
      localDiscrepancy (seqPrefix ω₁ a) B₁)
    ((y 0 - x 0) * (((b : ℝ) - (M : ℝ) * y 1) - ((a : ℝ) - (M : ℝ) * x 1))),
    hbound_1d b hbM, hbound_1d a (hab.trans hbM)]

private lemma van_aardenne_ehrenfest_one (u : ℕ → ℝ) (C : ℝ) :
    ∃ᶠ (N : ℕ) in Filter.atTop,
      C < (N : ℝ) * seqStarDiscrepancy (fun j (_ : Fin 1) ↦ u j) N := by
  let ω₁ : ℕ → Fin 1 → ℝ := fun j _ ↦ u j
  by_contra hnot; rw [Filter.not_frequently] at hnot
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hnot
  let K : ℝ := max (max C 0) (N₀ : ℝ)
  have hK0 : 0 ≤ K := (le_max_right C 0).trans (le_max_left _ _)
  have hglob : ∀ N : ℕ, 1 ≤ N → linfStarDiscrepancy (seqPrefix ω₁ N) ≤ K := fun N hN ↦ by
    by_cases hge : N₀ ≤ N
    · have hle := not_lt.mp (hN₀ N hge)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [seqStarDiscrepancy_def, mul_div_cancel₀ _ hNpos.ne'] at hle
      exact hle.trans ((le_max_left C 0).trans (le_max_left _ _))
    · exact (linfStarDiscrepancy_le_card _).trans
        ((by exact_mod_cast (show N ≤ N₀ by omega) : (N : ℝ) ≤ N₀).trans (le_max_right _ _))
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 : ℝ) ^ 21 * (4 * K + 1) ^ 2)
  let M : ℕ := 2 ^ m; have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  let P : Fin M → Fin 2 → ℝ := fun k ↦ ![u (k.val + 1), (k.val : ℝ) / (M : ℝ)]
  have hl2 : l2ExtremeDiscrepancySq P ≤ (4 * K + 1) ^ 2 := by
    rw [← l2ExtremeDiscrepancy_sq]
    exact pow_le_pow_left₀ (l2ExtremeDiscrepancy_nonneg P)
      ((l2ExtremeDiscrepancy_le_linfExtremeDiscrepancy P).trans
        (linfExtremeDiscrepancy_lift2D_le hM1 hK0 (fun N hN _ ↦ hglob N hN))) 2
  have hroth := roth_lower_bound_l2ExtremeDiscrepancySq_two hM1 P
  rw [show Real.logb 2 (M : ℝ) = (m : ℝ) by
    simp only [M, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]] at hroth
  have h21 : (0 : ℝ) < (2 : ℝ) ^ 21 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hroth.trans hl2) h21.le
  rw [← mul_assoc, mul_one_div_cancel h21.ne', one_mul] at hmul; linarith

private lemma volume_real_axisBox_update_one {d : ℕ} (i₀ : Fin d) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    volume.real (axisBox 0 (Function.update (1 : Fin d → ℝ) i₀ t₀)) = t₀ := by
  have h0 : ∀ i, 0 ≤ Function.update (1 : Fin d → ℝ) i₀ t₀ i := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa
    · simp [hi]
  rw [volume_real_axisBox_zero h0, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    Function.update_self, Finset.prod_eq_one fun i hi ↦ by
      simp [(Finset.mem_erase.mp hi).1], mul_one]

/-- Van Aardenne-Ehrenfest's theorem (star discrepancy): in every dimension $d \ge 1$ and for
every sequence $\omega : \mathbb{N} \to \mathbb{R}^d$, $N D_N^*(\omega) > C$ infinitely often. -/
theorem van_aardenne_ehrenfest_seqStarDiscrepancy {d : ℕ} (hd : 1 ≤ d)
    (ω : ℕ → Fin d → ℝ) (C : ℝ) :
    ∃ᶠ (N : ℕ) in Filter.atTop, C < (N : ℝ) * seqStarDiscrepancy ω N := by
  classical
  by_cases hinf : ∃ᶠ j in Filter.atTop, ω j ∉ unitCube d
  · have hgrow : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        k ≤ ((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card := fun k ↦ by
      induction k with
      | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨j, hj_ge, hj_out⟩ := Filter.frequently_atTop.mp hinf (max N₁ 1 + 1)
        refine ⟨j, fun N hN ↦ Nat.succ_le_of_lt ((hN₁ N₁ le_rfl).trans_lt (Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _
            (Finset.Icc_subset_Icc_right (by omega)), fun heq ↦ ?_⟩)))⟩
        have hmem : j ∈ (Finset.Icc 1 N).filter (fun m ↦ ω m ∉ unitCube d) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, hj_out⟩
        rw [← heq, Finset.mem_filter, Finset.mem_Icc] at hmem; omega
    obtain ⟨K, hK⟩ := exists_nat_gt C; obtain ⟨N₀, hN₀⟩ := hgrow K
    refine Filter.frequently_atTop.mpr fun (M : ℕ) ↦ ?_
    let N : ℕ := max (max M N₀) 1
    refine ⟨N, (le_max_left M N₀).trans (le_max_left _ _), ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_max_right (max M N₀) 1 : 1 ≤ N)
    have hcompN : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card +
        ((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card = N := by
      simpa [Nat.card_Icc] using Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 N) (p := fun j ↦ ω j ∈ unitCube d)
    have hcomp : (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) +
        (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcompN
    have hloc : |localDiscrepancy (seqPrefix ω N) (axisBox 0 1)| =
        (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card : ℝ) := by
      rw [localDiscrepancy_def, pointCount_seqPrefix_eq_card_Icc,
        volume_real_axisBox_zero (t := (1 : Fin d → ℝ)) (fun _ ↦ zero_le_one),
        show axisBox (0 : Fin d → ℝ) 1 = unitCube d by ext z; simp [mem_axisBox, mem_unitCube]]
      simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
      rw [show (((Finset.Icc 1 N).filter fun j ↦ ω j ∈ unitCube d).card : ℝ) - (N : ℝ) =
          -(((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card : ℝ) by linarith,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hgeK : (K : ℝ) ≤ (((Finset.Icc 1 N).filter fun j ↦ ω j ∉ unitCube d).card : ℝ) := by
      exact_mod_cast hN₀ N ((le_max_right M N₀).trans (le_max_left _ _))
    rw [seqStarDiscrepancy_def, mul_div_cancel₀ _ hNpos.ne']
    exact hK.trans_le (hgeK.trans (hloc ▸ abs_localDiscrepancy_le_linfStarDiscrepancy _
      ⟨fun _ ↦ zero_le_one, le_rfl⟩))
  · rw [Filter.not_frequently] at hinf; obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hinf
    let i₀ : Fin d := ⟨0, hd⟩; let u : ℕ → ℝ := fun j ↦ ω (j + J₀) i₀
    let ω₁ : ℕ → Fin 1 → ℝ := fun j _ ↦ u j
    refine Filter.frequently_atTop.mpr fun (M : ℕ) ↦ ?_
    obtain ⟨N, hN_ge, hN_gt⟩ := Filter.frequently_atTop.mp
      (van_aardenne_ehrenfest_one u (C + (J₀ : ℝ))) (max M 1)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_max_right M 1).trans hN_ge
    have hNJpos : (0 : ℝ) < ((N + J₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + J₀ by omega)
    refine ⟨N + J₀, by omega, ?_⟩
    rw [seqStarDiscrepancy_def, mul_div_cancel₀ _ hNpos.ne'] at hN_gt
    rw [seqStarDiscrepancy_def, mul_div_cancel₀ _ hNJpos.ne']
    have hproj : linfStarDiscrepancy (seqPrefix ω₁ N) ≤
        linfStarDiscrepancy (seqPrefix ω (N + J₀)) + (J₀ : ℝ) := by
      rw [linfStarDiscrepancy_def]
      refine csSup_le ⟨|localDiscrepancy (seqPrefix ω₁ N) (axisBox 0 0)|, 0,
        ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      let t₀ : ℝ := s 0; let t : Fin d → ℝ := Function.update 1 i₀ t₀
      have ht_mem : t ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · rcases eq_or_ne i i₀ with rfl | hi
          · simpa [t, t₀] using hs.1 0
          · simp [t, hi]
        · rcases eq_or_ne i i₀ with rfl | hi
          · simpa [t, t₀] using hs.2 0
          · simp [t, hi]
      have hsplit : pointCount (seqPrefix ω (N + J₀)) (axisBox 0 t) =
          ((Finset.Icc 1 J₀).filter fun j ↦ ω j ∈ axisBox 0 t).card +
            pointCount (seqPrefix ω₁ N) (axisBox 0 s) := by
        have htail : ((Finset.Icc (J₀ + 1) (N + J₀)).filter fun j ↦ ω j ∈ axisBox 0 t).card =
            pointCount (seqPrefix ω₁ N) (axisBox 0 s) := by
          rw [pointCount_seqPrefix_eq_card_Icc]
          refine Finset.card_bij (fun j _ ↦ j - J₀) ?_ (fun j₁ h₁ j₂ h₂ h ↦ by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).1
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).1; omega) ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              mem_axisBox.mpr fun i ↦ ?_⟩
            rw [Subsingleton.elim i 0]
            simpa [ω₁, u, t, t₀, show j - J₀ + J₀ = j by omega] using mem_axisBox.mp hj.2 i₀
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            refine ⟨k + J₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              mem_axisBox.mpr fun i ↦ ?_⟩, by omega⟩
            have hmem_u : ω (k + J₀) ∈ unitCube d := not_not.mp (hJ₀ (k + J₀) (by omega))
            rcases eq_or_ne i i₀ with rfl | hi
            · simpa [t, t₀, ω₁, u] using mem_axisBox.mp hk.2 0
            · simpa [t, hi] using mem_unitCube.mp hmem_u i
        rw [pointCount_seqPrefix_eq_card_Icc, ← htail, ← Finset.card_union_of_disjoint]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ if h : j ≤ J₀ then Or.inl ⟨⟨h1, h⟩, h3⟩
            else Or.inr ⟨⟨by omega, h2⟩, h3⟩,
            by rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> exact ⟨⟨by omega, by omega⟩, h3⟩⟩
        · rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      set head := ((Finset.Icc 1 J₀).filter fun j ↦ ω j ∈ axisBox 0 t).card
      have hhead_le : (head : ℝ) ≤ (J₀ : ℝ) := by
        have hle : head ≤ (Finset.Icc 1 J₀).card := Finset.card_filter_le _ _
        simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr hle
      have hdiff_abs : |localDiscrepancy (seqPrefix ω (N + J₀)) (axisBox 0 t) -
          localDiscrepancy (seqPrefix ω₁ N) (axisBox 0 s)| ≤ (J₀ : ℝ) := by
        rw [show localDiscrepancy (seqPrefix ω (N + J₀)) (axisBox 0 t) -
            localDiscrepancy (seqPrefix ω₁ N) (axisBox 0 s) = (head : ℝ) - (J₀ : ℝ) * t₀ by
            rw [localDiscrepancy_def, localDiscrepancy_def, hsplit,
              volume_real_axisBox_update_one i₀ (hs.1 0),
              volume_real_axisBox_zero (fun i ↦ hs.1 i)]
            simp [t₀]; ring, abs_le]
        have hs0 : 0 ≤ t₀ := hs.1 0; have hs1 : t₀ ≤ 1 := hs.2 0
        exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) head], by nlinarith⟩
      have htri := abs_sub_abs_le_abs_sub (localDiscrepancy (seqPrefix ω₁ N) (axisBox 0 s))
        (localDiscrepancy (seqPrefix ω (N + J₀)) (axisBox 0 t))
      rw [abs_sub_comm] at htri; dsimp only
      linarith [abs_localDiscrepancy_le_linfStarDiscrepancy (seqPrefix ω (N + J₀)) ht_mem]
    linarith

/-- Van Aardenne-Ehrenfest's theorem (extreme discrepancy): in every dimension $d \ge 1$ and for
every sequence $\omega : \mathbb{N} \to \mathbb{R}^d$, $N D_N(\omega) > C$ infinitely often. -/
theorem van_aardenne_ehrenfest_seqExtremeDiscrepancy {d : ℕ} (hd : 1 ≤ d)
    (ω : ℕ → Fin d → ℝ) (C : ℝ) :
    ∃ᶠ (N : ℕ) in Filter.atTop, C < (N : ℝ) * seqExtremeDiscrepancy ω N :=
  (van_aardenne_ehrenfest_seqStarDiscrepancy hd ω C).mono fun N hN ↦
    hN.trans_le (mul_le_mul_of_nonneg_left (seqStarDiscrepancy_le_extreme ω N) (Nat.cast_nonneg N))

/-- The sequence $N \mapsto N D_N^*(\omega)$ is unbounded above in every dimension $d \ge 1$. -/
theorem not_bddAbove_mul_seqStarDiscrepancy {d : ℕ} (hd : 1 ≤ d) (ω : ℕ → Fin d → ℝ) :
    ¬ BddAbove (Set.range fun N : ℕ ↦ (N : ℝ) * seqStarDiscrepancy ω N) := fun ⟨C, hC⟩ ↦
  let ⟨N, _, hlt⟩ := Filter.frequently_atTop.mp
    (van_aardenne_ehrenfest_seqStarDiscrepancy hd ω C) 0
  hlt.not_ge (hC ⟨N, rfl⟩)

/-- The sequence $N \mapsto N D_N(\omega)$ is unbounded above in every dimension $d \ge 1$. -/
theorem not_bddAbove_mul_seqExtremeDiscrepancy {d : ℕ} (hd : 1 ≤ d) (ω : ℕ → Fin d → ℝ) :
    ¬ BddAbove (Set.range fun N : ℕ ↦ (N : ℝ) * seqExtremeDiscrepancy ω N) := fun ⟨C, hC⟩ ↦
  let ⟨N, _, hlt⟩ := Filter.frequently_atTop.mp
    (van_aardenne_ehrenfest_seqExtremeDiscrepancy hd ω C) 0
  hlt.not_ge (hC ⟨N, rfl⟩)

/-! ### 4. Radical Inverse and Halton Low-Discrepancy Sequences -/

/-- The base-$b$ van der Corput radical inverse $\phi_b(n) \in [0, 1)$, returning $0$ when
$b \le 1$ or $n = 0$, and $((n \bmod b) + \phi_b(\lfloor n / b \rfloor)) / b$ for $b \ge 2$. -/
noncomputable def radicalInverse (b n : ℕ) : ℝ :=
  if b ≤ 1 then 0 else if n = 0 then 0
  else (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) / (b : ℝ)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by omega)

theorem radicalInverse_of_le_one {b : ℕ} (hb : b ≤ 1) (n : ℕ) : radicalInverse b n = 0 := by
  rw [radicalInverse]; simp [hb]

@[simp, grind =] theorem radicalInverse_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  rw [radicalInverse]; by_cases hb : b ≤ 1 <;> simp [hb]

/-- Recurrence relation for `radicalInverse` in base $b > 1$ (valid for all $n \in \mathbb{N}$). -/
theorem radicalInverse_rec {b : ℕ} (hb : 1 < b) (n : ℕ) :
    radicalInverse b n = (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) / (b : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [radicalInverse_zero]
  · rw [radicalInverse]; simp [show ¬ b ≤ 1 by omega, hn]

/-- Every radical-inverse value lies in $[0, 1)$. -/
theorem radicalInverse_mem_Ico (b n : ℕ) : radicalInverse b n ∈ Set.Ico (0 : ℝ) 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hb : b ≤ 1
    · simp [radicalInverse_of_le_one hb]
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · obtain ⟨h0, h1⟩ := ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))
        have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
        have hrem : ((n % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
          exact_mod_cast (Nat.mod_lt n (by omega) : n % b + 1 ≤ b)
        rw [Set.mem_Ico, radicalInverse_rec (by omega), div_lt_one hbpos]
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) h0) hbpos.le, by linarith⟩

/-- Nonnegativity of `radicalInverse`. -/
theorem radicalInverse_nonneg (b n : ℕ) : 0 ≤ radicalInverse b n := (radicalInverse_mem_Ico b n).1

/-- Strict upper bound `radicalInverse b n < 1`. -/
theorem radicalInverse_lt_one (b n : ℕ) : radicalInverse b n < 1 := (radicalInverse_mem_Ico b n).2

/-- The $d$-dimensional Halton sequence $j \mapsto (\phi_{p_0}(j), \dots, \phi_{p_{d-1}}(j))$,
where $p_i$ is the $i$-th prime (`Nat.nth Nat.Prime i`). -/
noncomputable def haltonSeq (d : ℕ) : ℕ → Fin d → ℝ :=
  fun j i ↦ radicalInverse (Nat.nth Nat.Prime i.val) j

theorem haltonSeq_def (d : ℕ) :
    haltonSeq d = fun j i ↦ radicalInverse (Nat.nth Nat.Prime i.val) j := rfl

@[simp, grind =] theorem haltonSeq_apply (d : ℕ) (j : ℕ) (i : Fin d) :
    haltonSeq d j i = radicalInverse (Nat.nth Nat.Prime i.val) j := rfl

/-- Every point of `haltonSeq d` lies in the half-open unit cube $[0, 1)^d$. -/
theorem haltonSeq_mem_unitCube (d j : ℕ) : haltonSeq d j ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ radicalInverse_mem_Ico _ j

private def revDigits (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e + 1, n => (n % b) * b ^ e + revDigits b e (n / b)

private lemma revDigits_lt {b : ℕ} (hb : 1 < b) : ∀ e n, revDigits b e n < b ^ e
  | 0, _ => by simp [revDigits]
  | e + 1, n => by
    simp only [revDigits]
    have h1 := revDigits_lt hb e (n / b); have h2 : n % b + 1 ≤ b := Nat.mod_lt n (by omega)
    calc (n % b) * b ^ e + revDigits b e (n / b) < (n % b + 1) * b ^ e := by nlinarith
      _ ≤ b * b ^ e := Nat.mul_le_mul_right _ h2
      _ = b ^ (e + 1) := by rw [pow_succ']

private lemma revDigits_mod {b : ℕ} (hb : 1 < b) :
    ∀ e n, revDigits b e (n % b ^ e) = revDigits b e n
  | 0, _ => rfl
  | e + 1, n => by
    simp only [revDigits]
    rw [show (n % b ^ (e + 1)) % b = n % b by rw [pow_succ, Nat.mod_mul_left_mod],
      show (n % b ^ (e + 1)) / b = (n / b) % b ^ e by rw [pow_succ', Nat.mod_mul_right_div_self],
      revDigits_mod hb e (n / b)]

private lemma revDigits_injOn {b : ℕ} (hb : 1 < b) :
    ∀ e {m n : ℕ}, m < b ^ e → n < b ^ e → revDigits b e m = revDigits b e n → m = n
  | 0, m, n, hm, hn, _ => by simp at hm hn; omega
  | e + 1, m, n, hm, hn, h => by
    simp only [revDigits] at h
    have hbe : 0 < b ^ e := pow_pos (by omega) e
    have hrm := revDigits_lt hb e (m / b); have hrn := revDigits_lt hb e (n / b)
    have hmod : m % b = n % b := by
      have hdiv := congrArg (· / b ^ e) h
      rwa [Nat.mul_comm (m % b), Nat.mul_comm (n % b), Nat.mul_add_div hbe, Nat.mul_add_div hbe,
        Nat.div_eq_of_lt hrm, Nat.div_eq_of_lt hrn, add_zero, add_zero] at hdiv
    have hrem : revDigits b e (m / b) = revDigits b e (n / b) := by
      have hmod' := congrArg (· % b ^ e) h
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hrm, Nat.mod_eq_of_lt hrn] at hmod'
    have hdiv_eq := revDigits_injOn hb e (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
      (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])) hrem
    have h1 := Nat.div_add_mod m b; have h2 := Nat.div_add_mod n b
    rw [hdiv_eq, hmod] at h1; omega

private lemma radicalInverse_eq_revDigits_add {b : ℕ} (hb : 1 < b) :
    ∀ e n, radicalInverse b n =
      ((revDigits b e n : ℝ) + radicalInverse b (n / b ^ e)) / (b : ℝ) ^ e
  | 0, n => by simp [revDigits]
  | e + 1, n => by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hbe : (0 : ℝ) < (b : ℝ) ^ e := pow_pos hbpos e
    rw [radicalInverse_rec hb n, radicalInverse_eq_revDigits_add hb e (n / b)]
    simp only [revDigits, Nat.div_div_eq_div_mul, ← pow_succ']
    push_cast; field_simp [hbpos.ne', hbe.ne']; rw [pow_succ']; ring

private lemma radicalInverse_mem_elementary_iff_modEq {b e a : ℕ} (hb : 1 < b) (ha : a < b ^ e) :
    ∃ r < b ^ e, ∀ n : ℕ,
      radicalInverse b n ∈ Set.Ico ((a : ℝ) / (b : ℝ) ^ e) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ e) ↔
        n ≡ r [MOD b ^ e] := by
  have hf_surj : Function.Surjective
      (fun x : Fin (b ^ e) ↦ (⟨revDigits b e x.val, revDigits_lt hb e x.val⟩ : Fin (b ^ e))) :=
    Finite.injective_iff_surjective.mp fun x y hxy ↦
      Fin.ext (revDigits_injOn hb e x.isLt y.isLt (congrArg Fin.val hxy))
  obtain ⟨r, hr⟩ := hf_surj ⟨a, ha⟩
  have hr_eq : revDigits b e r.val = a := congrArg Fin.val hr
  refine ⟨r.val, r.isLt, fun n ↦ ?_⟩
  have hbe_pos : (0 : ℝ) < (b : ℝ) ^ e := by positivity
  rw [Set.mem_Ico, radicalInverse_eq_revDigits_add hb e n,
    div_le_div_iff_of_pos_right hbe_pos, div_lt_div_iff_of_pos_right hbe_pos]
  obtain ⟨h0, h1⟩ := radicalInverse_mem_Ico b (n / b ^ e)
  have hiff1 : (a : ℝ) ≤ (revDigits b e n : ℝ) + radicalInverse b (n / b ^ e) ∧
      (revDigits b e n : ℝ) + radicalInverse b (n / b ^ e) < ((a + 1 : ℕ) : ℝ) ↔
      revDigits b e n = a := by
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun heq ↦ by rw [heq]; push_cast; exact ⟨by linarith, by linarith⟩⟩
    have hlo' : a < revDigits b e n + 1 := by
      exact_mod_cast (show (a : ℝ) < ((revDigits b e n + 1 : ℕ) : ℝ) by push_cast; linarith)
    have hhi' : revDigits b e n < a + 1 := by
      exact_mod_cast (show (revDigits b e n : ℝ) < ((a + 1 : ℕ) : ℝ) by linarith)
    omega
  rw [hiff1, ← hr_eq, ← revDigits_mod hb e n]
  exact ⟨fun h ↦ Eq.trans (revDigits_injOn hb e (Nat.mod_lt n (pow_pos (by omega) e)) r.isLt h)
      (Nat.mod_eq_of_lt r.isLt).symm,
    fun h ↦ by rw [show n % b ^ e = r.val from Eq.trans h (Nat.mod_eq_of_lt r.isLt)]⟩

private lemma card_filter_mod_Icc_bounds {M R : ℕ} (hM : 1 ≤ M) (hR : R < M) (N : ℕ) :
    N / M ≤ ((Finset.Icc 1 N).filter fun j ↦ j % M = R).card ∧
      ((Finset.Icc 1 N).filter fun j ↦ j % M = R).card ≤ N / M + 1 := by
  let r₀ := if R = 0 then M else R
  have hr₀ : 1 ≤ r₀ ∧ r₀ ≤ M ∧ r₀ % M = R := by
    rcases eq_or_ne R 0 with rfl | h0
    · simp [r₀, hM]
    · exact ⟨by simp [r₀, h0]; omega, by simp [r₀, h0, hR.le],
        by simp [r₀, h0, Nat.mod_eq_of_lt hR]⟩
  have hlo_card : N / M ≤ ((Finset.Icc 1 N).filter fun j ↦ j % M = R).card := by
    simpa using Finset.card_le_card_of_injOn (fun k ↦ k * M + r₀)
      (s := Finset.range (N / M)) (t := (Finset.Icc 1 N).filter fun j ↦ j % M = R)
      (fun k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have hle : k * M + M ≤ (N / M) * M := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right M hk
        have hmul := Nat.div_mul_le_self N M; have hr1 := hr₀.1; have hr2 := hr₀.2.1
        dsimp only; exact ⟨⟨by omega, by omega⟩,
          by rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hr₀.2.2]⟩)
      (fun k₁ _ k₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hM (by dsimp only at h; omega))
  have hhi_card : ((Finset.Icc 1 N).filter fun j ↦ j % M = R).card ≤ N / M + 1 := by
    simpa using Finset.card_le_card_of_injOn (fun j ↦ j / M)
      (s := (Finset.Icc 1 N).filter fun j ↦ j % M = R) (t := Finset.range (N / M + 1))
      (fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2))))
      (fun j₁ hj₁ j₂ hj₂ hdiv ↦ by
        dsimp only at hdiv
        have hm1 := (Finset.mem_filter.mp hj₁).2; have hm2 := (Finset.mem_filter.mp hj₂).2
        have h1 := Nat.div_add_mod j₁ M; have h2 := Nat.div_add_mod j₂ M
        rw [hdiv, hm1, ← hm2] at h1; omega)
  exact ⟨hlo_card, hhi_card⟩

/-- Every elementary prime-adic box has local discrepancy at most $1$ with respect to every prefix
of the $d$-dimensional Halton sequence. -/
theorem abs_localDiscrepancy_haltonSeq_elementary_le_one (d N : ℕ) (e a : Fin d → ℕ)
    (ha : ∀ i, a i < (Nat.nth Nat.Prime i.val) ^ (e i)) :
    |localDiscrepancy (seqPrefix (haltonSeq d) N)
      (axisBox (fun i ↦ (a i : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) ^ (e i)))
        (fun i ↦ (((a i + 1 : ℕ) : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) ^ (e i)))))| ≤ 1 := by
  classical
  let p (i : Fin d) : ℕ := Nat.nth Nat.Prime i.val
  have hp_prime (i : Fin d) : Nat.Prime (p i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  let m (i : Fin d) : ℕ := (p i) ^ (e i)
  have hm_pos (i : Fin d) : 0 < m i := pow_pos (hp_prime i).pos (e i)
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin d)) (Function.onFun Nat.Coprime m) :=
    fun i _ j _ hij ↦ ((Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr
      fun h ↦ hij (hp_inj h)).pow _ _
  choose r _ hr_iff using fun i : Fin d ↦
    radicalInverse_mem_elementary_iff_modEq (hp_prime i).one_lt (ha i)
  let M : ℕ := ∏ i : Fin d, m i
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun i _ ↦ hm_pos i
  let crt := Nat.chineseRemainderOfFinset r m Finset.univ (fun i _ ↦ (hm_pos i).ne') hcop
  let R : ℕ := crt.val
  have hR_lt : R < M := Nat.chineseRemainderOfFinset_lt_prod r m (fun i _ ↦ (hm_pos i).ne') hcop
  have hR_mod : ∀ i : Fin d, R ≡ r i [MOD m i] := fun i ↦ crt.property i (Finset.mem_univ i)
  let B := axisBox (fun i ↦ (a i : ℝ) / ((p i : ℝ) ^ (e i)))
    (fun i ↦ (((a i + 1 : ℕ) : ℝ) / ((p i : ℝ) ^ (e i))))
  have hmem_iff (j : ℕ) : haltonSeq d j ∈ B ↔ j % M = R := by
    rw [mem_axisBox, show (∀ i : Fin d, haltonSeq d j i ∈
        Set.Ico ((a i : ℝ) / (p i : ℝ) ^ (e i)) (((a i + 1 : ℕ) : ℝ) / (p i : ℝ) ^ (e i))) ↔
      ∀ i : Fin d, j ≡ R [MOD m i] from forall_congr' fun i ↦ by
        rw [haltonSeq_apply, hr_iff i j]
        exact ⟨fun h ↦ h.trans (hR_mod i).symm, fun h ↦ h.trans (hR_mod i)⟩]
    refine ⟨fun hall ↦ ?_, fun hmod i ↦ ?_⟩
    · have hmodEq : j ≡ R [MOD M] := Nat.modEq_iff_dvd.mpr (by
        simpa [M] using Finset.prod_dvd_of_coprime
          (fun i hi j hj hij ↦ Nat.isCoprime_iff_coprime.mpr (hcop hi hj hij))
          (fun i _ ↦ Nat.modEq_iff_dvd.mp (hall i)))
      exact Eq.trans hmodEq (Nat.mod_eq_of_lt hR_lt)
    · have hmodEq : j ≡ R [MOD M] := Eq.trans hmod (Nat.mod_eq_of_lt hR_lt).symm
      exact hmodEq.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  have hvol : volume.real B = 1 / (M : ℝ) := by
    rw [volume_real_axisBox (fun i ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ (a i)) (by positivity))]
    have hfac (i : Fin d) : (((a i + 1 : ℕ) : ℝ) / (p i : ℝ) ^ (e i) -
        (a i : ℝ) / (p i : ℝ) ^ (e i)) = ((m i : ℕ) : ℝ)⁻¹ := by
      simp only [m, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [← sub_div, add_sub_cancel_left, one_div]
    simp_rw [hfac]; rw [Finset.prod_inv_distrib, ← Nat.cast_prod, inv_eq_one_div]
  rw [localDiscrepancy_def, pointCount_seqPrefix_eq_card_Icc, hvol,
    Finset.filter_congr fun j _ ↦ hmem_iff j]
  obtain ⟨hlo, hhi⟩ := card_filter_mod_Icc_bounds hM_pos hR_lt N
  have hMpos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hq_lo : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (M : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hMpos_r]; exact_mod_cast Nat.div_mul_le_self N M
  have hq_hi : (N : ℝ) * (1 / (M : ℝ)) ≤ ((N / M : ℕ) : ℝ) + 1 := by
    rw [mul_one_div, div_le_iff₀ hMpos_r]
    exact_mod_cast (show N ≤ (N / M + 1) * M by
      have := Nat.div_add_mod N M; have := Nat.mod_lt N hM_pos; nlinarith)
  have hlo_r : ((N / M : ℕ) : ℝ) ≤
      (((Finset.Icc 1 N).filter fun j ↦ j % M = R).card : ℝ) := by exact_mod_cast hlo
  have hhi_r : (((Finset.Icc 1 N).filter fun j ↦ j % M = R).card : ℝ) ≤
      ((N / M : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_elementary_decomp {b : ℕ} (hb : 1 < b) (L K : ℕ) (hK : K ≤ b ^ L) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ L * (b - 1) + 1 ∧ (∀ x ∈ F, x.2 < b ^ x.1) ∧
      (F : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun x ↦ Set.Ico ((x.2 : ℝ) / (b : ℝ) ^ x.1) (((x.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ x.1)) ∧
      (⋃ x ∈ F, Set.Ico ((x.2 : ℝ) / (b : ℝ) ^ x.1) (((x.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ x.1)) =
        Set.Ico (0 : ℝ) ((K : ℝ) / (b : ℝ) ^ L) := by
  classical
  have hlt_case : ∀ l k : ℕ, k < b ^ l → ∃ F : Finset (ℕ × ℕ), F.card ≤ l * (b - 1) ∧
      (∀ x ∈ F, x.2 < b ^ x.1) ∧
      (F : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun x ↦ Set.Ico ((x.2 : ℝ) / (b : ℝ) ^ x.1) (((x.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ x.1)) ∧
      (⋃ x ∈ F, Set.Ico ((x.2 : ℝ) / (b : ℝ) ^ x.1) (((x.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ x.1)) =
        Set.Ico (0 : ℝ) ((k : ℝ) / (b : ℝ) ^ l) := by
    intro l; induction l with
    | zero => intro k hk; have hk0 : k = 0 := by simpa using hk
              subst hk0; exact ⟨∅, by simp, by simp, by simp, by simp⟩
    | succ l ih =>
      intro k hk; let q := k / b; let r := k % b
      obtain ⟨F₀, hcard₀, hlt₀, hdisj₀, hunion₀⟩ :=
        ih q (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
      let F₁ : Finset (ℕ × ℕ) := (Finset.range r).image fun c ↦ (l + 1, q * b + c)
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hpos : (0 : ℝ) < (b : ℝ) ^ (l + 1) := by positivity
      have hr_lt : r < b := Nat.mod_lt k (by omega)
      have hq_eq : (q : ℝ) / (b : ℝ) ^ l = ((q * b : ℕ) : ℝ) / (b : ℝ) ^ (l + 1) := by
        rw [pow_succ, Nat.cast_mul]; field_simp [hbpos.ne']
      have hdisj_elem : ∀ x ∈ F₀, ∀ y ∈ F₁,
          Disjoint (Set.Ico ((x.2 : ℝ) / (b : ℝ) ^ x.1) (((x.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ x.1))
            (Set.Ico ((y.2 : ℝ) / (b : ℝ) ^ y.1) (((y.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ y.1)) := by
        intro x hx y hy; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
        refine Set.disjoint_left.mpr fun t htx hty ↦ ?_
        have ht_lt : t < (q : ℝ) / (b : ℝ) ^ l :=
          (hunion₀ ▸ Set.mem_biUnion hx htx : t ∈ Set.Ico 0 _).2
        linarith [hq_eq ▸ (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_add_right (q * b) c) hpos.le).trans hty.1]
      refine ⟨F₀ ∪ F₁, ?_, ?_, ?_, ?_⟩
      · calc (F₀ ∪ F₁).card ≤ F₀.card + F₁.card := Finset.card_union_le _ _
          _ ≤ l * (b - 1) + r := Nat.add_le_add hcard₀ (Finset.card_image_le.trans (by simp))
          _ ≤ l * (b - 1) + (b - 1) := Nat.add_le_add_left (by omega) _
          _ = (l + 1) * (b - 1) := by ring
      · intro x hx; rcases Finset.mem_union.mp hx with hx | hx
        · exact hlt₀ x hx
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          have hc' := Finset.mem_range.mp hc
          have hk_eq : q * b + r = k := by rw [mul_comm, Nat.div_add_mod]
          dsimp only; omega
      · intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
        · exact hdisj₀ hx hy hxy
        · exact hdisj_elem x hx y hy
        · exact (hdisj_elem y hy x hx).symm
        · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hy
          refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
          rcases lt_or_gt_of_ne (fun h : c₁ = c₂ ↦ hxy (by rw [h])) with h | h
          · have hle : ((q * b + c₁ + 1 : ℕ) : ℝ) ≤ ((q * b + c₂ : ℕ) : ℝ) := by
              exact_mod_cast (by omega : q * b + c₁ + 1 ≤ q * b + c₂)
            linarith [ht1.2, ht2.1, div_le_div_of_nonneg_right hle hpos.le]
          · have hle : ((q * b + c₂ + 1 : ℕ) : ℝ) ≤ ((q * b + c₁ : ℕ) : ℝ) := by
              exact_mod_cast (by omega : q * b + c₂ + 1 ≤ q * b + c₁)
            linarith [ht1.1, ht2.2, div_le_div_of_nonneg_right hle hpos.le]
      · ext t; simp only [Finset.mem_union, Set.mem_iUnion, exists_prop]
        have hk_eq : q * b + r = k := by rw [mul_comm, Nat.div_add_mod]
        refine ⟨?_, fun ht ↦ ?_⟩
        · rintro ⟨x, hx | hx, htx⟩
          · have hmem : t ∈ Set.Ico (0 : ℝ) ((q : ℝ) / (b : ℝ) ^ l) :=
              hunion₀ ▸ Set.mem_biUnion hx htx
            exact ⟨hmem.1, hmem.2.trans_le (hq_eq ▸ div_le_div_of_nonneg_right
              (by exact_mod_cast (by omega : q * b ≤ k)) hpos.le)⟩
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx; have := Finset.mem_range.mp hc
            exact ⟨(div_nonneg (Nat.cast_nonneg _) hpos.le).trans htx.1,
              htx.2.trans_le (div_le_div_of_nonneg_right
                (by exact_mod_cast (by omega : q * b + c + 1 ≤ k)) hpos.le)⟩
        · by_cases hlt : t < (q : ℝ) / (b : ℝ) ^ l
          · have hmem : t ∈ ⋃ x ∈ F₀, Set.Ico ((x.2 : ℝ) / (b : ℝ) ^ x.1)
                (((x.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ x.1) := hunion₀.symm ▸ ⟨ht.1, hlt⟩
            obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp hmem; exact ⟨x, Or.inl hx, htx⟩
          · push Not at hlt; let m := ⌊t * (b : ℝ) ^ (l + 1)⌋₊
            have hm_ge : q * b ≤ m := Nat.le_floor ((div_le_iff₀ hpos).mp (hq_eq ▸ hlt))
            have hm_lt : m < k :=
              (Nat.floor_lt (mul_nonneg ht.1 hpos.le)).mpr ((lt_div_iff₀ hpos).mp ht.2)
            refine ⟨(l + 1, q * b + (m - q * b)), Or.inr (Finset.mem_image.mpr
              ⟨m - q * b, Finset.mem_range.mpr (by omega), rfl⟩), ?_⟩
            rw [show q * b + (m - q * b) = m by omega, Set.mem_Ico,
              div_le_iff₀ hpos, lt_div_iff₀ hpos]
            exact ⟨Nat.floor_le (mul_nonneg ht.1 hpos.le),
              by push_cast; exact Nat.lt_floor_add_one _⟩
  rcases eq_or_lt_of_le hK with rfl | hlt
  · have hpos : (0 : ℝ) < (b : ℝ) ^ L := by
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      positivity
    exact ⟨{(0, 0)}, by simp, by simp, by simp, by rw [Nat.cast_pow, div_self hpos.ne']; simp⟩
  · obtain ⟨F, h1, h2, h3, h4⟩ := hlt_case L K hlt
    exact ⟨F, h1.trans (Nat.le_succ _), h2, h3, h4⟩

private lemma abs_localDiscrepancy_haltonSeq_grid_le (d N L : ℕ) (K : Fin d → ℕ)
    (hK : ∀ i, K i ≤ (Nat.nth Nat.Prime i.val) ^ L) :
    |localDiscrepancy (seqPrefix (haltonSeq d) N)
      (axisBox 0 fun i ↦ (K i : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) ^ L))| ≤
      ∏ i : Fin d, ((L * (Nat.nth Nat.Prime i.val - 1) + 1 : ℕ) : ℝ) := by
  classical
  let p (i : Fin d) : ℕ := Nat.nth Nat.Prime i.val
  have hp_gt1 (i : Fin d) : 1 < p i :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val).one_lt
  choose F hF_card hF_lt hF_disj hF_union using fun i : Fin d ↦
    exists_elementary_decomp (hp_gt1 i) L (K i) (hK i)
  let G : Finset (Fin d → ℕ × ℕ) := Fintype.piFinset F
  let elemBox (f : Fin d → ℕ × ℕ) : Set (Fin d → ℝ) :=
    axisBox (fun i ↦ ((f i).2 : ℝ) / (p i : ℝ) ^ (f i).1)
      (fun i ↦ (((f i).2 + 1 : ℕ) : ℝ) / (p i : ℝ) ^ (f i).1)
  let W : Set (Fin d → ℝ) := axisBox 0 (fun i ↦ (K i : ℝ) / (p i : ℝ) ^ L)
  have hG_disj : (G : Set (Fin d → ℕ × ℕ)).PairwiseDisjoint elemBox := fun f hf g hg hfg ↦ by
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by by_contra h; push Not at h; exact hfg (funext h)
    exact Set.disjoint_left.mpr fun z hzf hzg ↦ Set.disjoint_left.mp
      (hF_disj i (Fintype.mem_piFinset.mp hf i) (Fintype.mem_piFinset.mp hg i) hi)
      (mem_axisBox.mp hzf i) (mem_axisBox.mp hzg i)
  have hG_union : (⋃ f ∈ G, elemBox f) = W := by
    ext z; simp only [Set.mem_iUnion, exists_prop, W, mem_axisBox, elemBox]
    refine ⟨fun ⟨f, hf, hzf⟩ i ↦
        hF_union i ▸ Set.mem_biUnion (Fintype.mem_piFinset.mp hf i) (hzf i), fun hz ↦ ?_⟩
    choose f hf hzf using fun i ↦ Set.mem_iUnion₂.mp ((hF_union i).symm ▸ hz i)
    exact ⟨f, Fintype.mem_piFinset.mpr hf, hzf⟩
  have hcnt_sum : (pointCount (seqPrefix (haltonSeq d) N) W : ℝ) =
      ∑ f ∈ G, (pointCount (seqPrefix (haltonSeq d) N) (elemBox f) : ℝ) := by
    simp_rw [cast_pointCount_eq_sum_indicator]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← hG_union]
    by_cases hk : seqPrefix (haltonSeq d) N k ∈ ⋃ f ∈ G, elemBox f
    · obtain ⟨f₀, hf₀, hk₀⟩ := Set.mem_iUnion₂.mp hk
      rw [Set.indicator_of_mem hk, Finset.sum_eq_single f₀
        (fun f hf hne ↦ Set.indicator_of_notMem
          (fun hkf ↦ Set.disjoint_left.mp (hG_disj hf hf₀ hne) hkf hk₀) _)
        (fun h ↦ (h hf₀).elim)]
      exact (Set.indicator_of_mem hk₀ _).symm
    · rw [Set.indicator_of_notMem hk, Finset.sum_eq_zero]
      exact fun f hf ↦ Set.indicator_of_notMem (fun hkf ↦ hk (Set.mem_biUnion hf hkf)) _
  have hvol_sum : volume.real W = ∑ f ∈ G, volume.real (elemBox f) := by
    have hW_lt : volume W < ⊤ := (measure_mono (show W ⊆ unitCube d from fun z hz ↦
      mem_unitCube.mpr fun i ↦ ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.trans_le
        ((div_le_one (by
          have : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp_gt1 i; omega)
          positivity)).mpr (by exact_mod_cast hK i))⟩)).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    rw [← hG_union, measureReal_def, measure_biUnion_finset hG_disj
      (fun _ _ ↦ measurableSet_axisBox _ _), ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · exact fun f hf ↦
        ((measure_mono (fun _ hz ↦ hG_union ▸ Set.mem_biUnion hf hz)).trans_lt hW_lt).ne
  rw [show localDiscrepancy (seqPrefix (haltonSeq d) N) W =
      ∑ f ∈ G, localDiscrepancy (seqPrefix (haltonSeq d) N) (elemBox f) by
    rw [localDiscrepancy_def, hcnt_sum, hvol_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun f hf ↦
    abs_localDiscrepancy_haltonSeq_elementary_le_one d N (fun i ↦ (f i).1) (fun i ↦ (f i).2)
      (fun i ↦ hF_lt i (f i) (Fintype.mem_piFinset.mp hf i))).trans
    ((by simp [G, Fintype.card_piFinset, Nat.cast_prod] :
      ∑ _f ∈ G, (1 : ℝ) = ∏ i : Fin d, ((F i).card : ℝ)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by exact_mod_cast hF_card i)))

/-- Halton's upper bound for extreme discrepancy: in every dimension $d$, there exists $C > 0$
such that $D_N(\mathrm{Halton}_d) \le C (\log N)^d / N$ for all $N \ge 2$. -/
theorem exists_seqExtremeDiscrepancy_haltonSeq_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      seqExtremeDiscrepancy (haltonSeq d) N ≤ C * (Real.log (N : ℝ)) ^ d / (N : ℝ) := by
  let p (i : Fin d) : ℕ := Nat.nth Nat.Prime i.val
  have hp_gt1 (i : Fin d) : 1 < p i :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val).one_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₀ : ℝ := (∏ i : Fin d, (2 * (p i : ℝ) / Real.log 2)) + (d : ℝ) / (Real.log 2) ^ d
  have hC₀_pos : 0 < C₀ := add_pos_of_pos_of_nonneg (Finset.prod_pos fun i _ ↦ by
    have : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (show 0 < p i by have := hp_gt1 i; omega)
    positivity) (by positivity)
  refine ⟨(2 : ℝ) ^ d * C₀, by positivity, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let L : ℕ := Nat.log 2 N + 1
  have hN_lt_2L : N < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two N
  have h1_le : 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
  have hL_le : (L : ℝ) ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
    have hlog_nat : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    simp only [L, Nat.cast_add, Nat.cast_one]; linarith
  have hstar_linf : linfStarDiscrepancy (seqPrefix (haltonSeq d) N) ≤
      C₀ * (Real.log (N : ℝ)) ^ d := by
    rw [linfStarDiscrepancy_def]
    refine csSup_le ⟨|localDiscrepancy (seqPrefix (haltonSeq d) N) (axisBox 0 0)|, 0,
      ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨K₁, K₂, hK, hsand, hvol⟩ := exists_mesh_sandwich (B := fun i ↦ (p i) ^ L)
      (fun i ↦ Nat.one_le_pow _ _ (by have := hp_gt1 i; omega)) ht
    have hvol_diff : (N : ℝ) * (volume.real (axisBox 0 fun i ↦ (K₂ i : ℝ) / (p i : ℝ) ^ L) -
        volume.real (axisBox 0 fun i ↦ (K₁ i : ℝ) / (p i : ℝ) ^ L)) ≤ (d : ℝ) := by
      have hsum : ∑ i : Fin d, (1 / ((p i : ℝ) ^ L)) ≤ (d : ℝ) / (N : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ one_div_le_one_div_of_le hNpos
          (by exact_mod_cast hN_lt_2L.le.trans (Nat.pow_le_pow_left (hp_gt1 i) L))).trans_eq
          (by simp [div_eq_mul_inv])
      have hvol' : volume.real (axisBox 0 fun i ↦ (K₂ i : ℝ) / (p i : ℝ) ^ L) -
          volume.real (axisBox 0 fun i ↦ (K₁ i : ℝ) / (p i : ℝ) ^ L) ≤ (d : ℝ) / (N : ℝ) := by
        simpa [Nat.cast_pow] using hvol.trans (by simpa [Nat.cast_pow] using hsum)
      exact (mul_le_mul_of_nonneg_left hvol' hNpos.le).trans_eq (mul_div_cancel₀ _ hNpos.ne')
    have hprod_bound : (∏ i : Fin d, ((L * (p i - 1) + 1 : ℕ) : ℝ)) ≤
        (∏ i : Fin d, (2 * (p i : ℝ) / Real.log 2)) * (Real.log (N : ℝ)) ^ d := by
      calc ∏ i : Fin d, ((L * (p i - 1) + 1 : ℕ) : ℝ)
          ≤ ∏ i : Fin d, ((2 * (p i : ℝ) / Real.log 2) * Real.log (N : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by
              have hp1 : 1 ≤ p i := (hp_gt1 i).le
              have hpi1 : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp1
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one,
                show (2 * (p i : ℝ) / Real.log 2) * Real.log (N : ℝ) =
                  2 * (p i : ℝ) * (Real.log (N : ℝ) / Real.log 2) by ring]
              nlinarith
        _ = (∏ i : Fin d, (2 * (p i : ℝ) / Real.log 2)) * (Real.log (N : ℝ)) ^ d := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hd_bound : (d : ℝ) ≤ ((d : ℝ) / (Real.log 2) ^ d) * (Real.log (N : ℝ)) ^ d := by
      have h1pow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ d / (Real.log 2) ^ d := by
        simpa [div_pow] using one_le_pow₀ (n := d) h1_le
      exact ((mul_one (d : ℝ)).symm.trans_le
        (mul_le_mul_of_nonneg_left h1pow (Nat.cast_nonneg d))).trans_eq (by ring)
    dsimp only
    exact (abs_localDiscrepancy_sandwich _ (fun _ ↦ by positivity)
      (fun i ↦ by simpa [Nat.cast_pow] using (hsand i).1)
      (fun i ↦ by simpa [Nat.cast_pow] using (hsand i).2)).trans
      ((add_le_add (max_le (abs_localDiscrepancy_haltonSeq_grid_le d N L K₁ fun i ↦ (hK i).1)
        (abs_localDiscrepancy_haltonSeq_grid_le d N L K₂ fun i ↦ (hK i).2)) hvol_diff).trans
        (by dsimp only [C₀]; linarith))
  rw [show ((2 : ℝ) ^ d * C₀) * (Real.log (N : ℝ)) ^ d / (N : ℝ) =
      (2 : ℝ) ^ d * ((C₀ * (Real.log (N : ℝ)) ^ d) / (N : ℝ)) by ring]
  exact (seqExtremeDiscrepancy_le_two_pow_mul_star _ _).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstar_linf hNpos.le) (by positivity))

/-- Halton's upper bound for star discrepancy: in every dimension $d$, there exists $C > 0$ such
that $D_N^*(\mathrm{Halton}_d) \le C (\log N)^d / N$ for all $N \ge 2$. -/
theorem exists_seqStarDiscrepancy_haltonSeq_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      seqStarDiscrepancy (haltonSeq d) N ≤ C * (Real.log (N : ℝ)) ^ d / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_seqExtremeDiscrepancy_haltonSeq_le d
  exact ⟨C, hC, fun N hN ↦ (seqStarDiscrepancy_le_extreme _ N).trans (hbound N hN)⟩

/-- The $d$-dimensional Halton sequence is uniformly distributed in $[0, 1]^d$ for every
$d \in \mathbb{N}$. -/
theorem isUniformlyDistributedCube_haltonSeq (d : ℕ) :
    IsUniformlyDistributedCube (haltonSeq d) := by
  rw [isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy]
  obtain ⟨C, _, hbound⟩ := exists_seqExtremeDiscrepancy_haltonSeq_le d
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Filter.Eventually.of_forall (seqExtremeDiscrepancy_nonneg _))
    ((Filter.eventually_ge_atTop 2).mono hbound)
    (by simpa [one_mul, add_zero, mul_div_assoc] using h0.const_mul C)

/-- Positive witness: uniformly distributed sequences in $[0, 1]^d$ exist in every dimension $d$. -/
theorem exists_isUniformlyDistributedCube (d : ℕ) :
    ∃ ω : ℕ → Fin d → ℝ, IsUniformlyDistributedCube ω :=
  ⟨haltonSeq d, isUniformlyDistributedCube_haltonSeq d⟩

/-- Negative witness: no constant sequence in $\mathbb{R}^d$ is uniformly distributed in $[0, 1]^d$
when $d \ge 1$. -/
theorem not_isUniformlyDistributedCube_const {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) :
    ¬ IsUniformlyDistributedCube (fun _ ↦ c) := by
  classical
  intro h; let i₀ : Fin d := ⟨0, hd⟩; let y : Fin d → ℝ := Function.update 1 i₀ (1 / 2)
  have hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · norm_num [y]
      · simp [y, hi]
    · rcases eq_or_ne i i₀ with rfl | hi
      · norm_num [y]
      · simp [y, hi]
  have ht := volume_real_axisBox_update_one i₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
    (isUniformlyDistributedCube_iff (fun _ ↦ c)).mp h 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩ y hy
      (fun i ↦ hy.1 i)
  by_cases hc : c ∈ axisBox 0 y
  · have hev : (fun N : ℕ ↦ (pointCount (seqPrefix (fun _ ↦ c) N) (axisBox 0 y) : ℝ) / (N : ℝ))
        =ᶠ[Filter.atTop] fun _ ↦ (1 : ℝ) := (Filter.eventually_ge_atTop 1).mono fun N hN ↦ by
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      dsimp only; rw [pointCount_seqPrefix_eq_card_Icc]; simp [hc, Nat.card_Icc, hNne]
    exact absurd (tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds) (by norm_num)
  · have hzero : (fun N : ℕ ↦ (pointCount (seqPrefix (fun _ ↦ c) N) (axisBox 0 y) : ℝ) / (N : ℝ)) =
        fun _ ↦ (0 : ℝ) := by ext N; rw [pointCount_seqPrefix_eq_card_Icc]; simp [hc]
    exact absurd (tendsto_nhds_unique (hzero ▸ ht) tendsto_const_nhds) (by norm_num)

/-- Negative witness: sequences failing uniform distribution in $[0, 1]^d$ exist in every
dimension $d \ge 1$. -/
theorem exists_not_isUniformlyDistributedCube (d : ℕ) (hd : 1 ≤ d) :
    ∃ ω : ℕ → Fin d → ℝ, ¬ IsUniformlyDistributedCube ω :=
  ⟨fun _ ↦ 0, not_isUniformlyDistributedCube_const hd 0⟩

end NumberTheory.Discrepancy
