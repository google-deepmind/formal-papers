module

public import PaperLib.NumberTheory.Discrepancy.SchmidtLowerBound

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Chen's Discrepancy Lower Bound for Absolutely Continuous Planar Measures

Unconditional two-dimensional discrepancy lower bounds for arbitrary absolutely continuous
probability measures supported on $[0, 1]^2$, proved under standard Lean axioms. Using Lebesgue's
differentiation theorem on $\mathbb{R}^2$ to select an interior subsquare on which the
Radon–Nikodym density $\frac{d\mu}{d\lambda}$ has positive value and small $L^1$ oscillation,
combined with Fubini's theorem for two-dimensional Haar inner products of cumulative density errors
and Bessel's inequality over empty dyadic boxes, we prove that every $N$-point configuration in
$\mathbb{R}^2$ ($N \ge 1$) has a closed anchored box $[0, t_1] \times [0, t_2] \subseteq [0, 1]^2$
on which the normalized $\mu$-discrepancy is at least $c_\mu \sqrt{\log N} / N$.

## Main declarations

* `NumberTheory.Discrepancy.chen_lower_bound_closedBox_two`,
  `NumberTheory.Discrepancy.chen_lower_bound_measureStarDiscrepancy_two_lt`,
  `NumberTheory.Discrepancy.chen_lower_bound_measureStarDiscrepancy_two`,
  `NumberTheory.Discrepancy.chen_lower_bound_measureRectDiscrepancy_two`:
  for every probability measure $\mu \ll \lambda$ on $\mathbb{R}^2$ with $\mu(([0, 1]^2)^c) = 0$,
  there exists $c > 0$ such that for every $N \ge 1$ and every $P : \mathrm{Fin}\, N \to
  \mathbb{R}^2$, $D^*(\mu_{\mathcal{P}}, \mu) > \frac{c \sqrt{\log N}}{N}$ (and some $t \in
  [0, 1]^2$ achieves closed-box discrepancy $\ge \frac{c \sqrt{\log N}}{N}$).

## References

* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Pointwise

namespace NumberTheory.Discrepancy

/-! ### 1. Closed-Box Inclusion-Exclusion and Affine Rescaling in $\mathbb{R}^2$ -/

private lemma abs_halfOpen_discrepancy_le_of_closedBox {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] {B : ℝ} (hB : 0 ≤ B)
    (hclosed : ∀ t ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
        μ.real (Set.Icc 0 t)| ≤ B)
    {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |(pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - μ.real (axisBox 0 t)| ≤ B := by
  classical
  by_cases hpos : ∀ i, 0 < t i
  · let u (m : ℕ) : Fin d → ℝ := fun i ↦ max 0 (t i - 1 / ((m : ℝ) + 1))
    let C (m : ℕ) : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) (u m)
    have hC_mono : Monotone C := fun m₁ m₂ hm z hz ↦
      ⟨hz.1, fun i ↦ (hz.2 i).trans (max_le_max_left 0 (by
        have : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        linarith))⟩
    have hUnion : (⋃ m : ℕ, C m) = axisBox 0 t := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun m z hz ↦ mem_axisBox.mpr fun i ↦
        ⟨hz.1 i, (hz.2 i).trans_lt (max_lt (hpos i) (sub_lt_self _ (by positivity)))⟩) ?_
      intro z hz; rw [mem_axisBox] at hz
      choose m_of hm_of using fun i : Fin d ↦ exists_nat_one_div_lt (sub_pos.mpr (hz i).2)
      let M : ℕ := Finset.univ.sup m_of
      refine Set.mem_iUnion.mpr ⟨M, fun i ↦ (hz i).1, fun i ↦ ?_⟩
      have hdiv : 1 / ((M : ℝ) + 1) ≤ 1 / ((m_of i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 1)
      exact le_trans (by linarith [hm_of i]) (le_max_right 0 _)
    have htend (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν] :
        Filter.Tendsto (fun m ↦ ν.real (C m)) Filter.atTop (nhds (ν.real (axisBox 0 t))) := by
      have hm := hUnion ▸ MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hC_mono
      exact ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hm).congr fun _ ↦ rfl
    rw [pointCount_eq_card_filter, ← empiricalPointMeasure_real_apply P (measurableSet_axisBox 0 t)]
    refine le_of_tendsto' ((htend (empiricalPointMeasure P)).sub (htend μ)).abs fun m ↦ ?_
    change |(empiricalPointMeasure P).real (C m) - μ.real (C m)| ≤ B
    rw [empiricalPointMeasure_real_apply P isClosed_Icc.measurableSet]
    refine hclosed (u m) ⟨fun _ ↦ le_max_left 0 _, fun i ↦ ?_⟩
    change max 0 (t i - 1 / ((m : ℝ) + 1)) ≤ 1
    refine max_le zero_le_one ?_
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have hti : t i ≤ 1 := ht.2 i
    linarith
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    have hzero : t i₀ = 0 := le_antisymm hi₀ (ht.1 i₀)
    have hempty : axisBox 0 t = ∅ := by
      ext z; simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, Set.mem_empty_iff_false, iff_false]
      intro hz; linarith [(hz i₀).1, (hz i₀).2, hzero]
    rw [hempty, pointCount_empty, Nat.cast_zero, zero_div, measureReal_empty, sub_self, abs_zero]
    exact hB

private lemma indicator_axisBox_two_eq_four_corners {x y : Fin 2 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (z : Fin 2 → ℝ) :
    (axisBox x y).indicator (1 : (Fin 2 → ℝ) → ℝ) z =
      (axisBox 0 ![y 0, y 1]).indicator 1 z -
        (axisBox 0 ![x 0, y 1]).indicator 1 z -
        (axisBox 0 ![y 0, x 1]).indicator 1 z +
        (axisBox 0 ![x 0, x 1]).indicator 1 z := by
  have h1d (a b u : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      (Set.Ico a b).indicator (1 : ℝ → ℝ) u =
        (Set.Ico 0 b).indicator 1 u - (Set.Ico 0 a).indicator 1 u := by
    by_cases h0 : 0 ≤ u
    · by_cases h1 : u < a
      · simp [Set.mem_Ico, h0, h1, h1.trans_le hab, not_le.mpr h1]
      · push Not at h1
        by_cases h2 : u < b <;> simp [Set.mem_Ico, h0, h1, h2, not_lt.mpr h1]
    · simp [Set.mem_Ico, h0, show ¬ a ≤ u from fun h ↦ h0 (ha.trans h)]
  have hprod (u v : Fin 2 → ℝ) :
      (axisBox u v).indicator (1 : (Fin 2 → ℝ) → ℝ) z =
        (Set.Ico (u 0) (v 0)).indicator (1 : ℝ → ℝ) (z 0) *
          (Set.Ico (u 1) (v 1)).indicator (1 : ℝ → ℝ) (z 1) := by
    by_cases hz : z ∈ axisBox u v
    · rw [Set.indicator_of_mem hz, Pi.one_apply,
        Set.indicator_of_mem (mem_axisBox.mp hz 0), Pi.one_apply,
        Set.indicator_of_mem (mem_axisBox.mp hz 1), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hz, mem_axisBox, Fin.forall_fin_two] at *
      by_cases hz0 : z 0 ∈ Set.Ico (u 0) (v 0)
      · have hz1 : z 1 ∉ Set.Ico (u 1) (v 1) := fun h1 ↦ hz ⟨hz0, h1⟩
        rw [Set.indicator_of_notMem hz1, mul_zero]
      · rw [Set.indicator_of_notMem hz0, zero_mul]
  simp only [hprod, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [h1d (x 0) (y 0) (z 0) (hx 0) (hxy 0), h1d (x 1) (y 1) (z 1) (hx 1) (hxy 1)]
  ring

private lemma abs_axisBox_discrepancy_le_four_mul_closedBox {N : ℕ} (P : Fin N → Fin 2 → ℝ)
    (μ : Measure (Fin 2 → ℝ)) [IsFiniteMeasure μ] {B : ℝ} (hB : 0 ≤ B)
    (hclosed : ∀ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
        μ.real (Set.Icc 0 t)| ≤ B)
    {x y : Fin 2 → ℝ} (hx : x ∈ Set.Icc (0 : Fin 2 → ℝ) 1)
    (hy : y ∈ Set.Icc (0 : Fin 2 → ℝ) 1) (hxy : ∀ i, x i ≤ y i) :
    |(pointCount P (axisBox x y) : ℝ) / (N : ℝ) - μ.real (axisBox x y)| ≤ 4 * B := by
  have hcnt : (pointCount P (axisBox x y) : ℝ) =
      (pointCount P (axisBox 0 ![y 0, y 1]) : ℝ) -
        (pointCount P (axisBox 0 ![x 0, y 1]) : ℝ) -
        (pointCount P (axisBox 0 ![y 0, x 1]) : ℝ) +
        (pointCount P (axisBox 0 ![x 0, x 1]) : ℝ) := by
    simp only [cast_pointCount_eq_sum_indicator]
    simp_rw [indicator_axisBox_two_eq_four_corners hx.1 hxy]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hint (u v : Fin 2 → ℝ) :
      Integrable ((axisBox u v).indicator (1 : (Fin 2 → ℝ) → ℝ)) μ :=
    (integrableOn_const (measure_ne_top μ _)).integrable_indicator (measurableSet_axisBox u v)
  have hmeas : μ.real (axisBox x y) =
      μ.real (axisBox 0 ![y 0, y 1]) - μ.real (axisBox 0 ![x 0, y 1]) -
        μ.real (axisBox 0 ![y 0, x 1]) + μ.real (axisBox 0 ![x 0, x 1]) := by
    let f₁ : (Fin 2 → ℝ) → ℝ := (axisBox 0 ![y 0, y 1]).indicator 1
    let f₂ : (Fin 2 → ℝ) → ℝ := (axisBox 0 ![x 0, y 1]).indicator 1
    let f₃ : (Fin 2 → ℝ) → ℝ := (axisBox 0 ![y 0, x 1]).indicator 1
    let f₄ : (Fin 2 → ℝ) → ℝ := (axisBox 0 ![x 0, x 1]).indicator 1
    have hfun : (axisBox x y).indicator (1 : (Fin 2 → ℝ) → ℝ) = ((f₁ - f₂) - f₃) + f₄ :=
      funext (indicator_axisBox_two_eq_four_corners hx.1 hxy)
    have hf₁ : Integrable f₁ μ := hint _ _
    have hf₂ : Integrable f₂ μ := hint _ _
    have hf₃ : Integrable f₃ μ := hint _ _
    have hf₄ : Integrable f₄ μ := hint _ _
    calc μ.real (axisBox x y)
        = ∫ z, (axisBox x y).indicator (1 : (Fin 2 → ℝ) → ℝ) z ∂μ :=
          (integral_indicator_one (measurableSet_axisBox x y)).symm
      _ = ∫ z, (((f₁ - f₂) - f₃) + f₄) z ∂μ := by rw [hfun]
      _ = (∫ z, ((f₁ - f₂) - f₃) z ∂μ) + ∫ z, f₄ z ∂μ :=
          integral_add ((hf₁.sub hf₂).sub hf₃) hf₄
      _ = ((∫ z, (f₁ - f₂) z ∂μ) - ∫ z, f₃ z ∂μ) + ∫ z, f₄ z ∂μ :=
          congr_arg₂ (· + ·) (integral_sub (hf₁.sub hf₂) hf₃) rfl
      _ = (((∫ z, f₁ z ∂μ) - ∫ z, f₂ z ∂μ) - ∫ z, f₃ z ∂μ) + ∫ z, f₄ z ∂μ :=
          congr_arg₂ (· + ·) (congr_arg₂ (· - ·) (integral_sub hf₁ hf₂) rfl) rfl
      _ = _ := by
          dsimp only [f₁, f₂, f₃, f₄]
          simp [integral_indicator_one, measurableSet_axisBox]
  have hmem (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
      ![a, b] ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨Fin.forall_fin_two.mpr ⟨ha0, hb0⟩, Fin.forall_fin_two.mpr ⟨ha1, hb1⟩⟩
  have h_yy := abs_halfOpen_discrepancy_le_of_closedBox P μ hB hclosed
    (hmem (y 0) (y 1) (hy.1 0) (hy.2 0) (hy.1 1) (hy.2 1))
  have h_xy := abs_halfOpen_discrepancy_le_of_closedBox P μ hB hclosed
    (hmem (x 0) (y 1) (hx.1 0) (hx.2 0) (hy.1 1) (hy.2 1))
  have h_yx := abs_halfOpen_discrepancy_le_of_closedBox P μ hB hclosed
    (hmem (y 0) (x 1) (hy.1 0) (hy.2 0) (hx.1 1) (hx.2 1))
  have h_xx := abs_halfOpen_discrepancy_le_of_closedBox P μ hB hclosed
    (hmem (x 0) (x 1) (hx.1 0) (hx.2 0) (hx.1 1) (hx.2 1))
  have hsplit : (pointCount P (axisBox x y) : ℝ) / (N : ℝ) - μ.real (axisBox x y) =
      ((pointCount P (axisBox 0 ![y 0, y 1]) : ℝ) / (N : ℝ) - μ.real (axisBox 0 ![y 0, y 1])) -
      ((pointCount P (axisBox 0 ![x 0, y 1]) : ℝ) / (N : ℝ) - μ.real (axisBox 0 ![x 0, y 1])) -
      ((pointCount P (axisBox 0 ![y 0, x 1]) : ℝ) / (N : ℝ) - μ.real (axisBox 0 ![y 0, x 1])) +
      ((pointCount P (axisBox 0 ![x 0, x 1]) : ℝ) / (N : ℝ) - μ.real (axisBox 0 ![x 0, x 1])) := by
    rw [hcnt, hmeas]; ring
  rw [hsplit, abs_le]
  constructor <;> linarith [abs_le.mp h_yy, abs_le.mp h_xy, abs_le.mp h_yx, abs_le.mp h_xx]

private lemma setIntegral_axisBox_affine_two (x₀ : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a b : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    (∫ u in axisBox a b, g (fun i ↦ x₀ i + δ * u i)) =
      δ⁻¹ ^ 2 * ∫ y in axisBox (fun i ↦ x₀ i + δ * a i) (fun i ↦ x₀ i + δ * b i), g y := by
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin 2 → ℝ))
    (fun v ↦ g (x₀ + v)) (axisBox a b) hδ
  have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hfin, smul_eq_mul, ← inv_pow] at h1
  have hsmul_set : δ • axisBox a b = axisBox (fun i ↦ δ * a i) (fun i ↦ δ * b i) := by
    ext v; simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hδ.ne', mem_axisBox,
      Pi.smul_apply, smul_eq_mul, Set.mem_Ico]
    refine forall_congr' fun i ↦ ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · exact ⟨by
        have := mul_le_mul_of_nonneg_left h0 hδ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this, by
        have := mul_lt_mul_of_pos_left h1 hδ
        rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this⟩
    · exact ⟨(le_inv_mul_iff₀ hδ).mpr h0, (inv_mul_lt_iff₀ hδ).mpr h1⟩
  rw [hsmul_set] at h1
  have hmp := measurePreserving_add_left (volume : Measure (Fin 2 → ℝ)) x₀
  have hemb : MeasurableEmbedding (fun v : Fin 2 → ℝ ↦ x₀ + v) := measurableEmbedding_addLeft x₀
  have himg : (fun v : Fin 2 → ℝ ↦ x₀ + v) '' axisBox (fun i ↦ δ * a i) (fun i ↦ δ * b i) =
      axisBox (fun i ↦ x₀ i + δ * a i) (fun i ↦ x₀ i + δ * b i) := by
    ext y; simp only [Set.mem_image, mem_axisBox, Set.mem_Ico]
    refine ⟨fun ⟨v, hv, hy⟩ ↦ ?_, fun hy ↦ ⟨y - x₀, fun i ↦ ?_, add_sub_cancel _ _⟩⟩
    · subst hy; exact fun i ↦ ⟨by dsimp; linarith [(hv i).1], by dsimp; linarith [(hv i).2]⟩
    · exact ⟨by dsimp; linarith [(hy i).1], by dsimp; linarith [(hy i).2]⟩
  have h2 := hmp.setIntegral_image_emb hemb g (axisBox (fun i ↦ δ * a i) (fun i ↦ δ * b i))
  rw [himg] at h2
  have hfun : (fun u : Fin 2 → ℝ ↦ g (fun i ↦ x₀ i + δ * u i)) =
      fun u ↦ g (x₀ + δ • u) := rfl
  rw [hfun, h1, h2]

/-! ### 2. Haar Inner Products of Cumulative $L^1$ Functions via Fubini's Theorem -/

private lemma haar1D_tail_integral_eq_zero_of_notMem {s p : ℕ} (hp : p < 2 ^ s) {v : ℝ}
    (hv : v ∉ dyadicInterval1D (s : ℤ) (p : ℤ)) :
    ∫ u in Set.Ico (0 : ℝ) 1,
      (Set.Ico (0 : ℝ) u).indicator (1 : ℝ → ℝ) v * haar1D (s + 1) p u = 0 := by
  by_cases hleft : 0 ≤ v ∧ v < (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ))
  · have hcongr : Set.EqOn
        (fun u ↦ (Set.Ico (0 : ℝ) u).indicator (1 : ℝ → ℝ) v * haar1D (s + 1) p u)
        (haar1D (s + 1) p) (Set.Ico (0 : ℝ) 1) := fun u _ ↦ by
      dsimp only
      by_cases hu : u ∈ dyadicInterval1D (s : ℤ) (p : ℤ)
      · have hmem : v ∈ Set.Ico (0 : ℝ) u :=
          ⟨hleft.1, hleft.2.trans_le (mem_dyadicInterval1D.mp hu).1⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
      · rw [haar1D_succ_eq_zero_of_notMem hu, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr]
    exact setIntegral_Ico_haar1D_eq_zero (Nat.succ_pos s) (by simpa using hp)
  · refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ dyadicInterval1D (s : ℤ) (p : ℤ)
    · have hnot : v ∉ Set.Ico (0 : ℝ) u := fun hmem ↦ by
        have hlt_top : v < ((p : ℝ) + 1) * (2 : ℝ) ^ (-(s : ℤ)) :=
          hmem.2.trans (mem_dyadicInterval1D.mp hu).2
        have hge_bot : (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) ≤ v := by
          by_contra hlt; push Not at hlt; exact hleft ⟨hmem.1, hlt⟩
        exact hv (mem_dyadicInterval1D.mpr ⟨hge_bot, hlt_top⟩)
      rw [Set.indicator_of_notMem hnot, zero_mul]
    · rw [haar1D_succ_eq_zero_of_notMem hu, mul_zero]

private lemma abs_haar1D_tail_integral_le {s p : ℕ} (v : ℝ) :
    |∫ u in Set.Ico (0 : ℝ) 1,
      (Set.Ico (0 : ℝ) u).indicator (1 : ℝ → ℝ) v * haar1D (s + 1) p u| ≤
        (2 : ℝ) ^ (-(s : ℤ)) := by
  let I : Set ℝ := dyadicInterval1D (s : ℤ) (p : ℤ)
  let g (u : ℝ) : ℝ := (Set.Ico (0 : ℝ) u).indicator (1 : ℝ → ℝ) v * haar1D (s + 1) p u
  have hsupp : ∀ u ∉ I, g u = 0 := fun u hu ↦ by
    dsimp only [g]; rw [haar1D_succ_eq_zero_of_notMem hu, mul_zero]
  have hg_eq : g = I.indicator g := by
    ext u; by_cases hu : u ∈ I <;> simp [hu, hsupp]
  have hg_abs (u : ℝ) : |g u| ≤ 1 := by
    dsimp only [g]; rw [abs_mul]
    have h1 : |(Set.Ico (0 : ℝ) u).indicator (1 : ℝ → ℝ) v| ≤ 1 := by
      by_cases h : v ∈ Set.Ico (0 : ℝ) u <;> simp [h]
    exact (mul_le_mul h1 (abs_haar1D_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hI_meas : MeasurableSet I := measurableSet_dyadicInterval1D _ _
  have hI_vol : volume.real I = (2 : ℝ) ^ (-(s : ℤ)) := volume_real_dyadicInterval1D _ _
  have hI_fin : volume (I ∩ Set.Ico (0 : ℝ) 1) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (by rw [Real.volume_Ico]; simp)
  change |∫ u in Set.Ico (0 : ℝ) 1, g u| ≤ _
  rw [hg_eq, setIntegral_indicator hI_meas, Set.inter_comm]
  calc |∫ u in I ∩ Set.Ico (0 : ℝ) 1, g u|
      ≤ 1 * volume.real (I ∩ Set.Ico (0 : ℝ) 1) := by
        rw [← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const_ae hI_fin
          (Filter.Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hg_abs u)
    _ ≤ volume.real I := by
        rw [one_mul]
        exact measureReal_mono Set.inter_subset_left
          (by rw [volume_dyadicInterval1D]; exact ENNReal.ofReal_ne_top)
    _ = (2 : ℝ) ^ (-(s : ℤ)) := hI_vol

private lemma measurable_indAxisBox_pair :
    Measurable fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      (axisBox 0 z.1).indicator (1 : (Fin 2 → ℝ) → ℝ) z.2 := by
  have hrew : (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      (axisBox 0 z.1).indicator (1 : (Fin 2 → ℝ) → ℝ) z.2) =
    fun z ↦ ∏ i : Fin 2, (Set.Ico (0 : ℝ) (z.1 i)).indicator (1 : ℝ → ℝ) (z.2 i) := by
    ext z; rw [axisBox_def]
    by_cases hz : z.2 ∈ Set.pi Set.univ fun i ↦ Set.Ico (0 : ℝ) (z.1 i)
    · simp only [Pi.zero_apply] at *; rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (hz i (Set.mem_univ i)), Pi.one_apply]).symm
    · simp only [Pi.zero_apply] at *; rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hrew]; refine Finset.measurable_prod _ fun i _ ↦ ?_
  have heq : (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      (Set.Ico (0 : ℝ) (z.1 i)).indicator (1 : ℝ → ℝ) (z.2 i)) =
    ({z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | 0 ≤ z.2 i ∧ z.2 i < z.1 i}).indicator (fun _ ↦ 1) := by
    ext z; by_cases h : 0 ≤ z.2 i ∧ z.2 i < z.1 i <;> simp [Set.mem_Ico, h]
  rw [heq]; refine measurable_const.indicator ?_
  exact (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst))

private lemma abs_haarInner_cumulative_le {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : IntegrableOn φ (unitCube 2) volume) {s p : Fin 2 → ℕ} (hp : ∀ i, p i < 2 ^ (s i)) :
    |haarInner (fun u ↦ ∫ v in axisBox 0 u, φ v) ⟨fun i ↦ s i + 1, p⟩| ≤
      (2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)) *
        ∫ v in (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet, |φ v| := by
  let μQ := (volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)
  have hμQ_fin : IsFiniteMeasure μQ :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
  let H : HaarIndex 2 := ⟨fun i ↦ s i + 1, p⟩
  let B : DyadicBox 2 := ⟨s, fun i ↦ (p i : ℤ)⟩
  have hB_sub : B.toSet ⊆ unitCube 2 :=
    B.toSet_subset_unitCube fun i ↦ ⟨Nat.cast_nonneg _, by
      change (p i : ℤ) < (2 : ℤ) ^ (s i); exact_mod_cast hp i⟩
  have hB_meas : MeasurableSet B.toSet := B.measurableSet_toSet
  have hcum_eq : ∀ u ∈ unitCube 2,
      (∫ v in axisBox 0 u, φ v) =
        ∫ v, (axisBox 0 u).indicator (1 : (Fin 2 → ℝ) → ℝ) v * φ v ∂μQ := by
    intro u hu
    have hsub : axisBox 0 u ⊆ unitCube 2 := by
      intro v hv; rw [mem_unitCube]; intro i
      exact ⟨(mem_axisBox.mp hv i).1, (mem_axisBox.mp hv i).2.trans (mem_unitCube.mp hu i).2⟩
    have hind : (fun v ↦ (axisBox 0 u).indicator (1 : (Fin 2 → ℝ) → ℝ) v * φ v) =
        (axisBox 0 u).indicator φ := by
      ext v; by_cases hv : v ∈ axisBox 0 u <;> simp [hv]
    rw [hind, setIntegral_indicator (measurableSet_axisBox 0 u), Set.inter_eq_right.mpr hsub]
  let W (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
    (axisBox 0 z.1).indicator (1 : (Fin 2 → ℝ) → ℝ) z.2 * H.haarFun z.1
  have hW_meas : Measurable W :=
    measurable_indAxisBox_pair.mul (H.measurable_haarFun.comp measurable_fst)
  let K (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ := W z * φ z.2
  have hK_meas : AEStronglyMeasurable K (μQ.prod μQ) :=
    hW_meas.aestronglyMeasurable.mul (hφ.aestronglyMeasurable.comp_snd)
  have hK_int : Integrable K (μQ.prod μQ) := by
    have hdom : Integrable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ |φ z.2|) (μQ.prod μQ) :=
      hφ.abs.comp_snd (μ := μQ)
    refine hdom.mono' hK_meas (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [K, W]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |(axisBox 0 z.1).indicator (1 : (Fin 2 → ℝ) → ℝ) z.2| ≤ 1 := by
      by_cases h : z.2 ∈ axisBox 0 z.1 <;> simp [h]
    have h2 : |(axisBox 0 z.1).indicator (1 : (Fin 2 → ℝ) → ℝ) z.2| * |H.haarFun z.1| ≤ 1 :=
      (mul_le_mul h1 (H.abs_haarFun_le_one z.1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq (one_mul _)
  have hinner_eq : haarInner (fun u ↦ ∫ v in axisBox 0 u, φ v) H =
      ∫ v, φ v * (∫ u, W (u, v) ∂μQ) ∂μQ := by
    rw [haarInner_def]
    have hcongr : ∫ u in unitCube 2, (∫ v in axisBox 0 u, φ v) * H.haarFun u =
        ∫ u, (∫ v, K (u, v) ∂μQ) ∂μQ := by
      refine setIntegral_congr_fun (measurableSet_unitCube 2) fun u hu ↦ ?_
      dsimp only [K, W]; rw [hcum_eq u hu, ← integral_mul_const]
      congr 1; ext v; ring
    rw [hcongr, integral_integral_swap hK_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [K]; rw [integral_mul_const, mul_comm]
  have hu_prod (v : Fin 2 → ℝ) :
      ∫ u, W (u, v) ∂μQ =
        ∏ i : Fin 2, ∫ t in Set.Ico (0 : ℝ) 1,
          (Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (v i) * haar1D (s i + 1) (p i) t := by
    have hmeas_pi : μQ =
        Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      dsimp only [μQ]; rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
    let g_fac (i : Fin 2) (t : ℝ) : ℝ :=
      (Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (v i) * haar1D (s i + 1) (p i) t
    have hfun : (fun u : Fin 2 → ℝ ↦ W (u, v)) = fun u ↦ ∏ i : Fin 2, g_fac i (u i) := by
      ext u; dsimp only [W, g_fac, H]
      have hind_v : (axisBox 0 u).indicator (1 : (Fin 2 → ℝ) → ℝ) v =
          ∏ i : Fin 2, (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (v i) := by
        rw [axisBox_def]
        by_cases hv : v ∈ Set.pi Set.univ fun i ↦ Set.Ico (0 : ℝ) (u i)
        · simp only [Pi.zero_apply] at *; rw [Set.indicator_of_mem hv, Pi.one_apply]
          exact (Finset.prod_eq_one fun i _ ↦ by
            rw [Set.indicator_of_mem (hv i (Set.mem_univ i)), Pi.one_apply]).symm
        · simp only [Pi.zero_apply] at *; rw [Set.indicator_of_notMem hv]
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hv
          obtain ⟨i, hi⟩ := hv
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      rw [hind_v, HaarIndex.haarFun_def]
      dsimp only
      rw [← Finset.prod_mul_distrib]
    rw [hfun, hmeas_pi, integral_fintype_prod_eq_prod]
  let Ψ (v : Fin 2 → ℝ) : ℝ := ∫ u, W (u, v) ∂μQ
  have hΨ_meas : StronglyMeasurable Ψ :=
    hW_meas.stronglyMeasurable.integral_prod_left' (μ := μQ)
  have hΨ_zero : ∀ v ∉ B.toSet, Ψ v = 0 := fun v hv ↦ by
    dsimp only [Ψ]; rw [hu_prod v]
    rw [DyadicBox.mem_toSet, not_forall] at hv; obtain ⟨i, hi⟩ := hv
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (haar1D_tail_integral_eq_zero_of_notMem (hp i) hi)
  have hΨ_le (v : Fin 2 → ℝ) : |Ψ v| ≤ (2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)) := by
    dsimp only [Ψ]; rw [hu_prod v, Fin.prod_univ_two, abs_mul]
    calc |∫ t in Set.Ico (0 : ℝ) 1,
            (Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (v 0) * haar1D (s 0 + 1) (p 0) t| *
          |∫ t in Set.Ico (0 : ℝ) 1,
            (Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (v 1) * haar1D (s 1 + 1) (p 1) t|
        ≤ (2 : ℝ) ^ (-(s 0 : ℤ)) * (2 : ℝ) ^ (-(s 1 : ℤ)) :=
          mul_le_mul (abs_haar1D_tail_integral_le _) (abs_haar1D_tail_integral_le _)
            (abs_nonneg _) (zpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have hind_B : (fun v ↦ φ v * Ψ v) = B.toSet.indicator (fun v ↦ φ v * Ψ v) := by
    ext v; by_cases hv : v ∈ B.toSet <;> simp [hv, hΨ_zero]
  rw [hinner_eq]
  change |∫ v in unitCube 2, φ v * Ψ v| ≤ _
  rw [hind_B, setIntegral_indicator hB_meas, Set.inter_eq_right.mpr hB_sub]
  have hφB : IntegrableOn φ B.toSet volume := hφ.mono_set hB_sub
  have hprod_int : IntegrableOn (fun v ↦ φ v * Ψ v) B.toSet volume := by
    refine (hφB.abs.const_mul ((2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)))).mono'
      (hφB.aestronglyMeasurable.mul hΨ_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΨ_le v) (abs_nonneg _)
  calc |∫ v in B.toSet, φ v * Ψ v|
      ≤ ∫ v in B.toSet, ‖φ v * Ψ v‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ v in B.toSet, (2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)) * |φ v| := by
        refine setIntegral_mono_on hprod_int.norm
          (hφB.abs.const_mul _) hB_meas fun v _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hΨ_le v) (abs_nonneg _)
    _ = (2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)) * ∫ v in B.toSet, |φ v| := integral_const_mul _ _

/-! ### 3. Lebesgue Differentiation Subsquare and Empty-Box Bessel Lower Bound -/

private def allPositionsLocal {d : ℕ} (s : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.range (2 ^ (s i))

private noncomputable def emptyPositionsLocal {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (s : Fin d → ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (allPositionsLocal s).filter fun p ↦
    ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet

private lemma mem_emptyPositionsLocal {d N : ℕ} {P : Fin N → Fin d → ℝ} {s p : Fin d → ℕ} :
    p ∈ emptyPositionsLocal P s ↔
      p ∈ allPositionsLocal s ∧
        ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet := by
  classical simp [emptyPositionsLocal]

private lemma emptyPositionsLocal_card_add_ge {d N : ℕ} (P : Fin N → Fin d → ℝ) (s : Fin d → ℕ) :
    2 ^ (∑ i : Fin d, s i) ≤ (emptyPositionsLocal P s).card + N := by
  classical
  let pred (p : Fin d → ℕ) : Prop :=
    ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet
  have hempty_eq : emptyPositionsLocal P s = (allPositionsLocal s).filter pred := by
    ext p; simp [mem_emptyPositionsLocal, pred]
  let hitPos := (allPositionsLocal s).filter fun p ↦ ¬ pred p
  have hpart : (emptyPositionsLocal P s).card + hitPos.card = (allPositionsLocal s).card := by
    rw [hempty_eq]; exact Finset.card_filter_add_card_filter_not pred
  have hhit_le : hitPos.card ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hempty_hit : hitPos = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by simp [hitPos, pred] at hp
      simp [hempty_hit]
    · let pick (p : Fin d → ℕ) : Fin N :=
        if h : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet then
          Classical.choose h
        else ⟨0, hNpos⟩
      have hinj : Set.InjOn pick (hitPos : Set (Fin d → ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        have h1 : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p₁ i : ℤ)⟩ : DyadicBox d).toSet := by
          have := (Finset.mem_filter.mp hp₁).2; dsimp only [pred] at this; push Not at this
          exact this
        have h2 : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p₂ i : ℤ)⟩ : DyadicBox d).toSet := by
          have := (Finset.mem_filter.mp hp₂).2; dsimp only [pred] at this; push Not at this
          exact this
        have hk1 : P (pick p₁) ∈ (⟨s, fun i ↦ (p₁ i : ℤ)⟩ : DyadicBox d).toSet := by
          simpa only [pick, h1, ↓reduceDIte] using Classical.choose_spec h1
        have hk2 : P (pick p₂) ∈ (⟨s, fun i ↦ (p₂ i : ℤ)⟩ : DyadicBox d).toSet := by
          simpa only [pick, h2, ↓reduceDIte] using Classical.choose_spec h2
        rw [← hEq] at hk2
        ext i; by_contra hne
        exact Set.disjoint_left.mp
          (disjoint_dyadicInterval1D_of_ne (ℓ := (s i : ℤ))
            (show (p₁ i : ℤ) ≠ (p₂ i : ℤ) from by exact_mod_cast hne))
          (DyadicBox.mem_toSet.mp hk1 i) (DyadicBox.mem_toSet.mp hk2 i)
      simpa using Finset.card_le_card_of_injOn pick (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcard_all : (allPositionsLocal s).card = 2 ^ (∑ i : Fin d, s i) := by
    simp [allPositionsLocal, Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum]
  rw [hcard_all] at hpart; omega

private lemma measureReal_eq_one_of_subset_Icc {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume)
    {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ Set.Icc (0 : Fin 2 → ℝ) 1)
    (hvol : volume s = 1) : μ.real s = 1 := by
  have hdiff_vol : volume (Set.Icc (0 : Fin 2 → ℝ) 1 \ s) = 0 := by
    have hIcc_vol : (volume : Measure (Fin 2 → ℝ)) (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
      have hpi : Set.Icc (0 : Fin 2 → ℝ) 1 = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
        ext z; simp [Pi.le_def]
      rw [hpi, volume_pi_pi]; simp [Real.volume_Icc]
    rw [measure_sdiff hsub hs.nullMeasurableSet (by rw [hvol]; exact ENNReal.one_ne_top),
      hIcc_vol, hvol, tsub_self]
  have hsub_c : sᶜ ⊆ (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ ∪ (Set.Icc (0 : Fin 2 → ℝ) 1 \ s) :=
    fun z hz ↦ if hI : z ∈ Set.Icc (0 : Fin 2 → ℝ) 1 then Or.inr ⟨hI, hz⟩ else Or.inl hI
  have hs_compl_μ : μ sᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub_c).trans ((measure_union_le _ _).trans_eq
      (by rw [hsupp, hac hdiff_vol, add_zero])))
  have hs_compl_real : μ.real sᶜ = 0 := by simp [measureReal_def, hs_compl_μ]
  have hprob := probReal_univ (μ := μ)
  rwa [← Set.union_compl_self s,
    measureReal_union disjoint_compl_right hs.compl (measure_ne_top μ _) (measure_ne_top μ _),
    hs_compl_real, add_zero] at hprob

private lemma exists_good_subsquare_of_density {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume) :
    ∃ (x₀ : Fin 2 → ℝ) (δ m₀ : ℝ) (φ : (Fin 2 → ℝ) → ℝ),
      0 < δ ∧ 0 < m₀ ∧ (∀ i : Fin 2, 0 ≤ x₀ i) ∧ (∀ i : Fin 2, x₀ i + δ ≤ 1) ∧
      IntegrableOn φ (unitCube 2) volume ∧
      (∫ v in unitCube 2, |φ v| ≤ (m₀ / 512) * δ ^ 2) ∧
      ∀ u ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
        μ.real (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) - m₀ * δ ^ 2 * (u 0 * u 1) =
          ∫ v in axisBox 0 u, φ v := by
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ (μ.rnDeriv volume z).toReal
  have hf_int : Integrable f volume :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hμ_set (s : Set (Fin 2 → ℝ)) : μ.real s = ∫ z in s, f z := by
    rw [measureReal_def, ← Measure.setLIntegral_rnDeriv hac s,
      integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable.restrict
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top μ volume))]
  let U : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hU_vol : volume U = 1 := by simp [U, volume_pi_pi, Real.volume_Ioo]
  have hf_U_one : ∫ z in U, f z = 1 := by
    rw [← hμ_set U]
    exact measureReal_eq_one_of_subset_Icc hsupp hac hU_meas
      (fun z hz ↦ ⟨fun i ↦ (hz i (Set.mem_univ i)).1.le, fun i ↦ (hz i (Set.mem_univ i)).2.le⟩)
      hU_vol
  have hdiff_ae := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (Fin 2 → ℝ))) hf_int.locallyIntegrable 1
  have ⟨z₀, hz₀U, hf_pos, hz₀_leb⟩ :
      ∃ z₀ ∈ U, 0 < f z₀ ∧
        ∀ (w : ℕ → Fin 2 → ℝ) (r : ℕ → ℝ),
          Filter.Tendsto r Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
          (∀ᶠ j in Filter.atTop, z₀ ∈ Metric.closedBall (w j) (1 * r j)) →
          Filter.Tendsto (fun j ↦ ⨍ y in Metric.closedBall (w j) (r j), ‖f y - f z₀‖)
            Filter.atTop (nhds 0) := by
    by_contra hnone; push Not at hnone
    have hae_zero : ∀ᵐ z ∂(volume.restrict U), f z = 0 := by
      rw [ae_restrict_iff' hU_meas]
      filter_upwards [hdiff_ae] with z hz hzU
      by_contra hne
      obtain ⟨w, r, hr, hmem, hnot⟩ :=
        hnone z hzU (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
      exact hnot (hz w r hr hmem)
    have hzero_int : ∫ z in U, f z = 0 := integral_eq_zero_of_ae hae_zero
    linarith
  let rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hrad_pos (n : ℕ) : 0 < rad n := by dsimp only [rad]; positivity
  have hrad_tendsto : Filter.Tendsto rad Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall hrad_pos⟩
  have hz₀_avg := hz₀_leb (fun _ ↦ z₀) rad hrad_tendsto
    (Filter.Eventually.of_forall fun n ↦ Metric.mem_closedBall_self (by linarith [hrad_pos n]))
  set m₀ : ℝ := f z₀
  let r_bnd : ℝ := min (min (z₀ 0) (1 - z₀ 0)) (min (z₀ 1) (1 - z₀ 1)) / 2
  have hr_bnd_pos : 0 < r_bnd := by
    have h0 := hz₀U 0 (Set.mem_univ 0); have h1 := hz₀U 1 (Set.mem_univ 1)
    exact half_pos (lt_min (lt_min h0.1 (by linarith [h0.2])) (lt_min h1.1 (by linarith [h1.2])))
  obtain ⟨n₀, hn_small, hn_avg⟩ :=
    (((tendsto_nhdsWithin_iff.mp hrad_tendsto).1.eventually (gt_mem_nhds hr_bnd_pos)).and
      (hz₀_avg.eventually (gt_mem_nhds (show 0 < m₀ / 512 by positivity)))).exists
  set r₀ : ℝ := rad n₀
  have hr₀_pos : 0 < r₀ := hrad_pos n₀
  let x₀ : Fin 2 → ℝ := fun i ↦ z₀ i - r₀
  let δ : ℝ := 2 * r₀
  have hδ_pos : 0 < δ := by positivity
  have hx₀_ge (i : Fin 2) : 0 ≤ x₀ i := by
    fin_cases i
    · have hle : r_bnd ≤ z₀ 0 / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
      change 0 ≤ z₀ 0 - r₀; linarith [(hz₀U 0 (Set.mem_univ 0)).1]
    · have hle : r_bnd ≤ z₀ 1 / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
      change 0 ≤ z₀ 1 - r₀; linarith [(hz₀U 1 (Set.mem_univ 1)).1]
  have hx₀_le (i : Fin 2) : x₀ i + δ ≤ 1 := by
    fin_cases i
    · have hle : r_bnd ≤ (1 - z₀ 0) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
      change z₀ 0 - r₀ + 2 * r₀ ≤ 1; linarith [(hz₀U 0 (Set.mem_univ 0)).2]
    · have hle : r_bnd ≤ (1 - z₀ 1) / 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two
      change z₀ 1 - r₀ + 2 * r₀ ≤ 1; linarith [(hz₀U 1 (Set.mem_univ 1)).2]
  have hball_eq : Metric.closedBall z₀ r₀ =
      Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (x₀ i) (x₀ i + δ) := by
    rw [closedBall_pi _ hr₀_pos.le]
    refine Set.pi_congr rfl fun i _ ↦ ?_
    rw [Real.closedBall_eq_Icc]; congr 1; dsimp only [x₀, δ]; ring
  have hball_vol : volume.real (Metric.closedBall z₀ r₀) = δ ^ 2 := by
    rw [hball_eq, measureReal_def, volume_pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hδ_pos.le]; ring
  have hball_fin : volume (Metric.closedBall z₀ r₀) ≠ ⊤ := by
    rw [hball_eq, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hL1_ball : ∫ z in Metric.closedBall z₀ r₀, ‖f z - m₀‖ ≤ (m₀ / 512) * δ ^ 2 := by
    have hsmul := measure_smul_setAverage (μ := volume) (fun z ↦ ‖f z - m₀‖) hball_fin
    rw [smul_eq_mul, hball_vol] at hsmul
    rw [← hsmul, mul_comm]
    exact mul_le_mul_of_nonneg_right hn_avg.le (sq_nonneg δ)
  let φ (v : Fin 2 → ℝ) : ℝ := δ ^ 2 * (f (fun i ↦ x₀ i + δ * v i) - m₀)
  have hB₀_sub_ball : axisBox x₀ (fun i ↦ x₀ i + δ) ⊆ Metric.closedBall z₀ r₀ := by
    rw [hball_eq]; intro z hz i _
    exact ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.le⟩
  have hφ_int : IntegrableOn φ (unitCube 2) volume := by
    have hf_shift : Integrable (fun v : Fin 2 → ℝ ↦ f (x₀ + v)) volume :=
      ((measurePreserving_add_left volume x₀).integrable_comp_emb
        (measurableEmbedding_addLeft x₀)).mpr hf_int
    have hf_aff : IntegrableOn (fun v : Fin 2 → ℝ ↦ f (fun i ↦ x₀ i + δ * v i))
        (unitCube 2) volume :=
      (hf_shift.comp_smul hδ_pos.ne').integrableOn
    exact (hf_aff.sub (integrableOn_const
      (by rw [volume_unitCube]; exact ENNReal.one_ne_top))).const_mul (δ ^ 2)
  have hunit_eq : unitCube 2 = axisBox 0 (fun _ ↦ 1) := by
    ext z; simp [mem_unitCube, mem_axisBox]
  have hφ_L1 : ∫ v in unitCube 2, |φ v| ≤ (m₀ / 512) * δ ^ 2 := by
    have hfun : (fun v : Fin 2 → ℝ ↦ |φ v|) =
        fun v ↦ δ ^ 2 * ‖f (fun i ↦ x₀ i + δ * v i) - m₀‖ := by
      ext v; dsimp only [φ]; rw [abs_mul, abs_of_pos (by positivity), Real.norm_eq_abs]
    have haff := setIntegral_axisBox_affine_two x₀ hδ_pos 0 (fun _ ↦ 1) (fun z ↦ ‖f z - m₀‖)
    simp only [Pi.zero_apply, mul_zero, add_zero, mul_one] at haff
    rw [hfun, integral_const_mul, hunit_eq, haff, ← mul_assoc,
      show δ ^ 2 * δ⁻¹ ^ 2 = 1 by field_simp [hδ_pos.ne'], one_mul]
    have hnorm_int : IntegrableOn (fun z ↦ ‖f z - m₀‖) (Metric.closedBall z₀ r₀) volume :=
      (hf_int.integrableOn.sub (integrableOn_const hball_fin)).norm
    exact (setIntegral_mono_set hnorm_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hB₀_sub_ball.eventuallySubset).trans hL1_ball
  refine ⟨x₀, δ, m₀, φ, hδ_pos, hf_pos, hx₀_ge, hx₀_le, hφ_int, hφ_L1, fun u hu ↦ ?_⟩
  let yu : Fin 2 → ℝ := fun i ↦ x₀ i + δ * u i
  have hyu_sub : axisBox x₀ yu ⊆ Metric.closedBall z₀ r₀ := by
    rw [hball_eq]; intro z hz i _
    have hu1 : u i ≤ 1 := hu.2 i
    exact ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.le.trans (by dsimp [yu]; nlinarith)⟩
  have hyu_fin : volume (axisBox x₀ yu) ≠ ⊤ :=
    ((measure_mono hyu_sub).trans_lt hball_fin.lt_top).ne
  have hvol_yu : volume.real (axisBox x₀ yu) = δ ^ 2 * (u 0 * u 1) := by
    have hle : ∀ i, x₀ i ≤ yu i := fun i ↦ by
      have hu0 : 0 ≤ u i := hu.1 i
      dsimp [yu]; nlinarith
    rw [volume_real_axisBox hle, Fin.prod_univ_two]; dsimp [yu]; ring
  have hconst_eq : m₀ * δ ^ 2 * (u 0 * u 1) = ∫ _z in axisBox x₀ yu, m₀ := by
    rw [setIntegral_const, smul_eq_mul, hvol_yu]; ring
  rw [hμ_set (axisBox x₀ yu), hconst_eq,
    ← integral_sub hf_int.integrableOn (integrableOn_const hyu_fin)]
  dsimp only [φ]
  have haff_u := setIntegral_axisBox_affine_two x₀ hδ_pos 0 u (fun z ↦ f z - m₀)
  simp only [Pi.zero_apply, mul_zero, add_zero] at haff_u
  rw [integral_const_mul, haff_u, ← mul_assoc,
    show δ ^ 2 * δ⁻¹ ^ 2 = 1 by field_simp [hδ_pos.ne'], one_mul]

private noncomputable def linProxy {M : ℕ} (Q : Fin M → Fin 2 → ℝ) (β : ℝ)
    (u : Fin 2 → ℝ) : ℝ :=
  (∑ j : Fin M, ∏ i : Fin 2, (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (Q j i)) -
    β * (u 0 * u 1)

private lemma linProxy_eq_on_unitCube {M : ℕ} (Q : Fin M → Fin 2 → ℝ) (β : ℝ)
    {u : Fin 2 → ℝ} (hu : u ∈ unitCube 2) :
    linProxy Q β u = localDiscrepancy Q (axisBox 0 u) + ((M : ℝ) - β) * (u 0 * u 1) := by
  dsimp only [linProxy]
  rw [localDiscrepancy_def,
    volume_real_axisBox_zero (fun i ↦ (mem_unitCube.mp hu i).1), Fin.prod_univ_two,
    cast_pointCount_eq_sum_indicator, axisBox_def]
  have hsum_eq : (∑ j : Fin M,
      (Set.pi Set.univ fun i ↦ Set.Ico (0 : ℝ) (u i)).indicator
        (1 : (Fin 2 → ℝ) → ℝ) (Q j)) =
    ∑ j : Fin M, ∏ i : Fin 2, (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (Q j i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : Q j ∈ Set.pi Set.univ fun i ↦ Set.Ico (0 : ℝ) (u i)
    · rw [Set.indicator_of_mem hj, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (hj i (Set.mem_univ i)), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hj]; simp only [Set.mem_pi, Set.mem_univ, true_implies,
        not_forall] at hj; obtain ⟨i, hi⟩ := hj
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp only [Pi.zero_apply]; rw [hsum_eq]; ring

private lemma measurable_linProxy {M : ℕ} {Q : Fin M → Fin 2 → ℝ}
    (hQ_in : ∀ j, Q j ∈ unitCube 2) (β : ℝ) : Measurable (linProxy Q β) := by
  refine (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_prod _ fun i _ ↦ ?_).sub
    (measurable_const.mul ((measurable_pi_apply 0).mul (measurable_pi_apply 1)))
  have h0 : 0 ≤ Q j i := (mem_unitCube.mp (hQ_in j) i).1
  have hf1 : (fun u : Fin 2 → ℝ ↦ (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (Q j i)) =
      ((Set.Ioi (Q j i)).indicator (fun _ : ℝ ↦ (1 : ℝ))) ∘ (fun u ↦ u i) := by
    ext u; dsimp only [Function.comp_apply]
    by_cases hlt : Q j i < u i <;> simp [Set.mem_Ico, Set.mem_Ioi, h0, hlt]
  rw [hf1]; exact (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i)

private lemma level_sum_haarInner_sq_ge {N M r : ℕ} {α B : ℝ}
    (hα_pos : 0 < α) (hN_pos : (0 : ℝ) < (N : ℝ)) (hB_nonneg : 0 ≤ B)
    (h2r_le : (2 : ℝ) ^ r ≤ 5 * α * (N : ℝ)) (hM_lt_pow : M < 2 ^ r)
    (Q : Fin M → Fin 2 → ℝ) (hQ_in : ∀ j, Q j ∈ unitCube 2)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ_int : IntegrableOn φ (unitCube 2) volume)
    (hφ_L1 : ∫ v in unitCube 2, |φ v| ≤ (α / 512))
    {G : (Fin 2 → ℝ) → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (unitCube 2)))
    (hG_abs : ∀ u ∈ unitCube 2, |G u| ≤ 4 * (N : ℝ) * B)
    (hG_decomp : ∀ u ∈ unitCube 2, G u = linProxy Q (α * (N : ℝ)) u -
      (N : ℝ) * ∫ v in axisBox 0 u, φ v)
    {s : Fin 2 → ℕ} (hs01 : s 0 + s 1 = r + 1) :
    (1 / 409600 : ℝ) ≤
      ∑ H ∈ (emptyPositionsLocal Q s).image (fun p ↦ (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2)),
        (haarInner G H) ^ 2 / haarNormSq H := by
  classical
  let wave (p : Fin 2 → ℕ) : HaarIndex 2 := ⟨fun i ↦ s i + 1, p⟩
  let H_lin : (Fin 2 → ℝ) → ℝ := linProxy Q (α * (N : ℝ))
  let E_cum (u : Fin 2 → ℝ) : ℝ := (N : ℝ) * ∫ v in axisBox 0 u, φ v
  have hH_lin_eq : ∀ u ∈ unitCube 2,
      H_lin u = localDiscrepancy Q (axisBox 0 u) + ((M : ℝ) - α * (N : ℝ)) * (u 0 * u 1) :=
    fun _ hu ↦ linProxy_eq_on_unitCube Q (α * (N : ℝ)) hu
  have hH_meas : Measurable H_lin := measurable_linProxy hQ_in (α * (N : ℝ))
  have hu01_le_one : ∀ u ∈ unitCube 2, |u 0 * u 1| ≤ 1 := by
    intro u hu
    have hu0 := mem_unitCube.mp hu 0; have hu1 := mem_unitCube.mp hu 1
    rw [abs_mul, abs_of_nonneg hu0.1, abs_of_nonneg hu1.1]
    exact (mul_le_mul hu0.2.le hu1.2.le hu1.1 zero_le_one).trans_eq (one_mul 1)
  have hH_int_wave (W : HaarIndex 2) :
      IntegrableOn (fun u ↦ H_lin u * W.haarFun u) (unitCube 2) volume := by
    refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      (hH_meas.mul W.measurable_haarFun).aestronglyMeasurable ((M : ℝ) + α * (N : ℝ)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    have hsum_le : |∑ j : Fin M, ∏ i : Fin 2,
        (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (Q j i)| ≤ (M : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin M, |∏ i : Fin 2, (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (Q j i)|
          ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [Finset.abs_prod]
            exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
              by_cases hm : Q j i ∈ Set.Ico (0 : ℝ) (u i) <;> simp [hm]
        _ = (M : ℝ) := by simp
    have hu01 := hu01_le_one u hu
    have hprod_le : |(α * (N : ℝ)) * (u 0 * u 1)| ≤ α * (N : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hu01
    have h1 : |H_lin u| ≤ (M : ℝ) + α * (N : ℝ) := by
      dsimp only [H_lin, linProxy]
      linarith [abs_sub (∑ j : Fin M, ∏ i : Fin 2,
        (Set.Ico (0 : ℝ) (u i)).indicator (1 : ℝ → ℝ) (Q j i)) ((α * (N : ℝ)) * (u 0 * u 1))]
    exact (mul_le_mul h1 (W.abs_haarFun_le_one u) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hpoly_int_wave (W : HaarIndex 2) :
      IntegrableOn (fun u ↦ ((u 0 * u 1) * W.haarFun u)) (unitCube 2) volume := by
    refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      (((measurable_pi_apply 0).mul (measurable_pi_apply 1)).mul
        W.measurable_haarFun).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hu01_le_one u hu) (W.abs_haarFun_le_one u) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hpow_s : (2 : ℝ) ^ (-2 * (s 0 : ℤ) - 2) * (2 : ℝ) ^ (-2 * (s 1 : ℤ) - 2) =
      (1 / 16 : ℝ) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero,
      show (-2 : ℤ) * (s 0 : ℤ) - 2 + (-2 * (s 1 : ℤ) - 2) =
        (-4 : ℤ) + (-2 * ((r + 1 : ℕ) : ℤ)) by
        have : (s 0 : ℤ) + (s 1 : ℤ) = ((r + 1 : ℕ) : ℤ) := by exact_mod_cast hs01
        linarith,
      zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]
  have hH_inner : ∀ p ∈ emptyPositionsLocal Q s,
      haarInner H_lin (wave p) = -((α * (N : ℝ) / 16) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) := by
    intro p hp
    have hp_mem := mem_emptyPositionsLocal.mp hp
    have hp_lt (i : Fin 2) : p i < 2 ^ (s i) :=
      Finset.mem_range.mp (Fintype.mem_piFinset.mp hp_mem.1 i)
    have hx0 (i : Fin 2) : (0 : ℝ) ≤ (p i : ℝ) * (2 : ℝ) ^ (-(s i : ℤ)) :=
      mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)
    let P_neg : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ -1
    have hneg_empty : ∀ j : Fin 1,
        P_neg j ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet := by
      intro j hj; have h0 := mem_dyadicInterval1D.mp (DyadicBox.mem_toSet.mp hj 0)
      dsimp only [P_neg] at h0; push_cast at h0; linarith [hx0 0, h0.1]
    have hxy_inner : ∫ u in unitCube 2, (u 0 * u 1) * (wave p).haarFun u =
        (1 / 16 : ℝ) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)) := by
      have h1 := haarInner_localDiscrepancy_axisBox_eq P_neg 0 hp_lt hx0 hneg_empty
      rw [haarInner_def, Fin.prod_univ_two, hpow_s] at h1
      have hcongr : Set.EqOn
          (fun u : Fin 2 → ℝ ↦ localDiscrepancy P_neg (axisBox 0 u) * (wave p).haarFun u)
          (fun u ↦ -((u 0 * u 1) * (wave p).haarFun u)) (unitCube 2) := by
        intro u hu
        change localDiscrepancy P_neg (axisBox 0 u) * (wave p).haarFun u =
          -((u 0 * u 1) * (wave p).haarFun u)
        have hcnt0 : pointCount P_neg (axisBox 0 u) = 0 := by
          rw [pointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hj; have h0 := (mem_axisBox.mp hj 0).1
          change (0 : ℝ) ≤ -1 at h0; linarith
        rw [localDiscrepancy_def, hcnt0,
          volume_real_axisBox_zero (fun i ↦ (mem_unitCube.mp hu i).1), Fin.prod_univ_two]
        push_cast; ring
      have h1' : ∫ u in unitCube 2, -((u 0 * u 1) * (wave p).haarFun u) =
          -((1 / 16 : ℝ) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) := by
        rw [← setIntegral_congr_fun (measurableSet_unitCube 2) hcongr]
        change ∫ x in unitCube 2,
          localDiscrepancy P_neg (axisBox 0 x) * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun x = _
        rw [h1]; ring
      rw [integral_neg] at h1'; linarith
    have hQ_inner := haarInner_localDiscrepancy_axisBox_eq Q 0 hp_lt hx0 hp_mem.2
    rw [Fin.prod_univ_two, hpow_s] at hQ_inner
    have hpoly_c : IntegrableOn
        (fun u ↦ ((M : ℝ) - α * (N : ℝ)) * ((u 0 * u 1) * (wave p).haarFun u))
        (unitCube 2) volume :=
      (hpoly_int_wave (wave p)).const_mul ((M : ℝ) - α * (N : ℝ))
    have hint_ΔQ : IntegrableOn
        (fun u ↦ localDiscrepancy Q (axisBox 0 u) * (wave p).haarFun u) (unitCube 2) volume :=
      ((hH_int_wave (wave p)).sub hpoly_c).congr_fun
        (fun u hu ↦ by change H_lin u * _ - _ = _; rw [hH_lin_eq u hu]; ring)
        (measurableSet_unitCube 2)
    rw [haarInner_def, setIntegral_congr_fun (measurableSet_unitCube 2)
      (g := fun u ↦ localDiscrepancy Q (axisBox 0 u) * (wave p).haarFun u +
        ((M : ℝ) - α * (N : ℝ)) * ((u 0 * u 1) * (wave p).haarFun u))
      (fun u hu ↦ by dsimp only; rw [hH_lin_eq u hu]; ring),
      integral_add hint_ΔQ hpoly_c, integral_const_mul, hxy_inner]
    rw [← haarInner_def]
    change haarInner (fun y ↦ localDiscrepancy Q (axisBox 0 y)) ⟨fun i ↦ s i + 1, p⟩ + _ = _
    rw [hQ_inner]; norm_num; ring
  have hG_inner_sub : ∀ p ∈ emptyPositionsLocal Q s,
      haarInner G (wave p) = haarInner H_lin (wave p) - haarInner E_cum (wave p) := by
    intro p _
    have hH_int := hH_int_wave (wave p)
    have hG_int_p : IntegrableOn (fun u ↦ G u * (wave p).haarFun u) (unitCube 2) volume := by
      refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        (hG_meas.mul (HaarIndex.measurable_haarFun _).aestronglyMeasurable)
        (4 * (N : ℝ) * B) ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hG_abs u hu) (HaarIndex.abs_haarFun_le_one _ u)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hG_on : ∀ u ∈ unitCube 2, G u = H_lin u - E_cum u := fun u hu ↦ hG_decomp u hu
    have hE_int_p : IntegrableOn (fun u ↦ E_cum u * (wave p).haarFun u) (unitCube 2) volume :=
      (hH_int.sub hG_int_p).congr_fun
        (fun u hu ↦ by change H_lin u * _ - G u * _ = _; rw [hG_on u hu]; ring)
        (measurableSet_unitCube 2)
    rw [haarInner_def, haarInner_def, haarInner_def, ← integral_sub hH_int hE_int_p]
    exact setIntegral_congr_fun (measurableSet_unitCube 2) fun u hu ↦ by
      change G u * _ = H_lin u * _ - E_cum u * _; rw [hG_on u hu]; ring
  have hE_sum_le : ∑ p ∈ emptyPositionsLocal Q s, |haarInner E_cum (wave p)| ≤
      (α * (N : ℝ) / 1024) * (2 : ℝ) ^ (-(r : ℤ)) := by
    have hterm_E : ∀ p ∈ emptyPositionsLocal Q s,
        |haarInner E_cum (wave p)| ≤
          (N : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
            ∫ v in (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet, |φ v| := by
      intro p hp
      have hp_lt (i : Fin 2) : p i < 2 ^ (s i) :=
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (mem_emptyPositionsLocal.mp hp).1 i)
      have hE_eq : haarInner E_cum (wave p) =
          (N : ℝ) * haarInner (fun u ↦ ∫ v in axisBox 0 u, φ v) (wave p) := by
        dsimp only [E_cum]; rw [haarInner_def, haarInner_def, ← integral_const_mul]
        exact setIntegral_congr_fun (measurableSet_unitCube 2) fun u _ ↦ by ring
      rw [hE_eq, abs_mul, abs_of_pos hN_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      have hbd := abs_haarInner_cumulative_le hφ_int hp_lt
      rw [hs01] at hbd; exact hbd
    have hdisj_boxes : Set.PairwiseDisjoint
        (emptyPositionsLocal Q s : Set (Fin 2 → ℕ))
        (fun p ↦ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet) := by
      intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
      intro z hz1 hz2
      have ⟨i, hi⟩ : ∃ i, p₁ i ≠ p₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact Set.disjoint_left.mp
        (disjoint_dyadicInterval1D_of_ne (ℓ := (s i : ℤ))
          (show (p₁ i : ℤ) ≠ (p₂ i : ℤ) from by exact_mod_cast hi))
        (DyadicBox.mem_toSet.mp hz1 i) (DyadicBox.mem_toSet.mp hz2 i)
    have hbox_sub (p : Fin 2 → ℕ) (hp : p ∈ emptyPositionsLocal Q s) :
        (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet ⊆ unitCube 2 := by
      refine DyadicBox.toSet_subset_unitCube fun i ↦ ⟨Nat.cast_nonneg _, ?_⟩
      have hp_lt := Finset.mem_range.mp
        (Fintype.mem_piFinset.mp (mem_emptyPositionsLocal.mp hp).1 i)
      change (p i : ℤ) < (2 : ℤ) ^ (s i); exact_mod_cast hp_lt
    have hbiUnion_sub : (⋃ p ∈ emptyPositionsLocal Q s,
        (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet) ⊆ unitCube 2 :=
      Set.iUnion₂_subset hbox_sub
    have hφ_abs_int : IntegrableOn (fun v ↦ |φ v|) (unitCube 2) volume := hφ_int.abs
    have hsum_int_le : ∑ p ∈ emptyPositionsLocal Q s,
        (∫ v in (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet, |φ v|) ≤
          ∫ v in unitCube 2, |φ v| := by
      rw [← integral_biUnion_finset (emptyPositionsLocal Q s)
        (fun p _ ↦ DyadicBox.measurableSet_toSet _) hdisj_boxes
        (fun p hp ↦ hφ_abs_int.mono_set (hbox_sub p hp))]
      exact setIntegral_mono_set hφ_abs_int
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbiUnion_sub.eventuallySubset
    calc ∑ p ∈ emptyPositionsLocal Q s, |haarInner E_cum (wave p)|
        ≤ ∑ p ∈ emptyPositionsLocal Q s,
            (N : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
              ∫ v in (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet, |φ v| :=
          Finset.sum_le_sum hterm_E
      _ = (N : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) *
            ∑ p ∈ emptyPositionsLocal Q s,
              ∫ v in (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox 2).toSet, |φ v| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) * (α / 512) :=
          mul_le_mul_of_nonneg_left (hsum_int_le.trans hφ_L1) (by positivity)
      _ = (α * (N : ℝ) / 1024) * (2 : ℝ) ^ (-(r : ℤ)) := by
          have hz : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
            rw [show -((r + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(r : ℤ) by push_cast; ring,
              zpow_add₀ two_ne_zero]; norm_num
          rw [hz]; ring
  have hcard_ge : 2 ^ r ≤ (emptyPositionsLocal Q s).card := by
    have h1 := emptyPositionsLocal_card_add_ge Q s
    have hsum2 : (∑ i : Fin 2, s i) = r + 1 := by rw [Fin.sum_univ_two]; exact hs01
    rw [hsum2, pow_succ] at h1; omega
  have hcard_le : (emptyPositionsLocal Q s).card ≤ 2 ^ (r + 1) :=
    (Finset.card_le_card fun _ hp ↦ (mem_emptyPositionsLocal.mp hp).1).trans_eq (by
      simp [allPositionsLocal, Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_two, hs01])
  have hG_sum_ge :
      (α * (N : ℝ) / 128) * (2 : ℝ) ^ (-(r : ℤ)) ≤
        ∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)| := by
    have hH_sum : ∑ p ∈ emptyPositionsLocal Q s, (-haarInner H_lin (wave p)) =
        ((emptyPositionsLocal Q s).card : ℝ) *
          ((α * (N : ℝ) / 16) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) := by
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hH_inner p hp, neg_neg],
        Finset.sum_const, nsmul_eq_mul]
    have hH_sum_ge : (α * (N : ℝ) / 64) * (2 : ℝ) ^ (-(r : ℤ)) ≤
        ∑ p ∈ emptyPositionsLocal Q s, (-haarInner H_lin (wave p)) := by
      rw [hH_sum]
      have hcard_cast : (2 : ℝ) ^ r ≤ ((emptyPositionsLocal Q s).card : ℝ) := by
        exact_mod_cast hcard_ge
      have hz_pow : (2 : ℝ) ^ r * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero,
          show (r : ℤ) + -2 * ((r + 1 : ℕ) : ℤ) = (-2 : ℤ) + -(r : ℤ) by push_cast; ring,
          zpow_add₀ two_ne_zero]; norm_num
      calc (α * (N : ℝ) / 64) * (2 : ℝ) ^ (-(r : ℤ))
          = (α * (N : ℝ) / 16) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by ring
        _ = (α * (N : ℝ) / 16) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) := by
            rw [hz_pow]
        _ = (2 : ℝ) ^ r * ((α * (N : ℝ) / 16) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) := by ring
        _ ≤ ((emptyPositionsLocal Q s).card : ℝ) *
              ((α * (N : ℝ) / 16) * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right hcard_cast (by positivity)
    have htri : ∑ p ∈ emptyPositionsLocal Q s, (-haarInner H_lin (wave p)) ≤
        (∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)|) +
          (∑ p ∈ emptyPositionsLocal Q s, |haarInner E_cum (wave p)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hsub := hG_inner_sub p hp
      have h1 := le_abs_self (-haarInner G (wave p)); rw [abs_neg] at h1
      linarith [neg_le_abs (haarInner E_cum (wave p))]
    have hdiff_γ :
        (α * (N : ℝ) / 128) * (2 : ℝ) ^ (-(r : ℤ)) ≤
          (α * (N : ℝ) / 64) * (2 : ℝ) ^ (-(r : ℤ)) -
            (α * (N : ℝ) / 1024) * (2 : ℝ) ^ (-(r : ℤ)) := by
      have hEq : (α * (N : ℝ) / 64) * (2 : ℝ) ^ (-(r : ℤ)) -
          (α * (N : ℝ) / 1024) * (2 : ℝ) ^ (-(r : ℤ)) -
          (α * (N : ℝ) / 128) * (2 : ℝ) ^ (-(r : ℤ)) =
        (7 / 1024 : ℝ) * (α * (N : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by ring
      have hpos : 0 ≤ (7 / 1024 : ℝ) * (α * (N : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by positivity
      linarith
    linarith
  have hinj_wave : Set.InjOn wave (emptyPositionsLocal Q s : Set (Fin 2 → ℕ)) :=
    fun _ _ _ _ h ↦ (HaarIndex.mk.inj h).2
  have hcs : (∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)|) ^ 2 ≤
      ((emptyPositionsLocal Q s).card : ℝ) *
        ∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)| ^ 2 := by
    set S := emptyPositionsLocal Q s
    let g (p : Fin 2 → ℕ) : ℝ := |haarInner G (wave p)|
    have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 =
        2 * ((S.card : ℝ) * ∑ x ∈ S, (g x) ^ 2 - (∑ x ∈ S, g x) ^ 2) := by
      have h1 : ∀ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 =
          (S.card : ℝ) * (g x) ^ 2 - 2 * g x * (∑ y ∈ S, g y) + ∑ y ∈ S, (g y) ^ 2 := fun x _ ↦ by
        have hsq : ∑ y ∈ S, (g x - g y) ^ 2 =
            ∑ y ∈ S, ((g x) ^ 2 - 2 * g x * g y + (g y) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ x ∈ S, 2 * g x * (∑ y ∈ S, g y) = 2 * (∑ x ∈ S, g x) ^ 2 := by
        rw [← Finset.sum_mul, show (∑ x ∈ S, 2 * g x) = 2 * ∑ x ∈ S, g x from
          (Finset.mul_sum S g 2).symm]; ring
      rw [hmid]; ring
    linarith
  have hnorm_eq : ∀ p ∈ emptyPositionsLocal Q s,
      haarNormSq (wave p) = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
    intro p hp
    have hp_lt (i : Fin 2) : p i < haarPosBound (s i + 1) := by
      rw [haarPosBound_succ]
      exact Finset.mem_range.mp (Fintype.mem_piFinset.mp (mem_emptyPositionsLocal.mp hp).1 i)
    rw [haarNormSq_eq_prod]
    calc ∏ i : Fin 2, ∫ t in Set.Ico (0 : ℝ) 1,
            haar1D (s i + 1) (p i) t * haar1D (s i + 1) (p i) t
        = ∏ i : Fin 2, (2 : ℝ) ^ (-(s i : ℤ)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [setIntegral_Ico_haar1D_mul_haar1D_self (hp_lt i)]; simp
      _ = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
          rw [Fin.prod_univ_two, ← zpow_add₀ two_ne_zero]; congr 1
          have : (s 0 : ℤ) + (s 1 : ℤ) = ((r + 1 : ℕ) : ℤ) := by exact_mod_cast hs01
          linarith
  rw [Finset.sum_image hinj_wave, show (∑ p ∈ emptyPositionsLocal Q s,
      (haarInner G (wave p)) ^ 2 / haarNormSq (wave p)) =
    (2 : ℝ) ^ (r + 1) *
      ∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)| ^ 2 from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hnorm_eq p hp, sq_abs, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]]
  have hcard_cast_le : ((emptyPositionsLocal Q s).card : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast hcard_le
  have hbase_ge : (1 / 640 : ℝ) ≤ (α * (N : ℝ) / 128) * (2 : ℝ) ^ (-(r : ℤ)) := by
    have hz_cancel : (2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
    calc (1 / 640 : ℝ)
        = (((1 / 5 : ℝ) * (2 : ℝ) ^ r) / 128) * (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [show (((1 / 5 : ℝ) * (2 : ℝ) ^ r) / 128) * (2 : ℝ) ^ (-(r : ℤ)) =
            (1 / 640 : ℝ) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ))) by ring, hz_cancel, mul_one]
      _ ≤ (α * (N : ℝ) / 128) * (2 : ℝ) ^ (-(r : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg zero_le_two _)
  calc (1 / 409600 : ℝ)
      = (1 / 640 : ℝ) ^ 2 := by norm_num
    _ ≤ ((α * (N : ℝ) / 128) * (2 : ℝ) ^ (-(r : ℤ))) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hbase_ge 2
    _ ≤ (∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hG_sum_ge 2
    _ ≤ ((emptyPositionsLocal Q s).card : ℝ) *
          ∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)| ^ 2 := hcs
    _ ≤ (2 : ℝ) ^ (r + 1) *
          ∑ p ∈ emptyPositionsLocal Q s, |haarInner G (wave p)| ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_cast_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma exists_closedBox_discrepancy_ge_inv_sixteen_mul {μ : Measure (Fin 2 → ℝ)}
    [IsProbabilityMeasure μ] (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume)
    {N : ℕ} (hN : 1 ≤ N) (P : Fin N → Fin 2 → ℝ) :
    ∃ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      1 / (16 * (N : ℝ)) ≤
        |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
          μ.real (Set.Icc 0 t)| := by
  classical
  by_contra hcontra; push Not at hcontra
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set B₀ : ℝ := 1 / (16 * (N : ℝ))
  have hB₀_nonneg : 0 ≤ B₀ := by positivity
  have hclosed : ∀ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
        μ.real (Set.Icc 0 t)| ≤ B₀ := fun t ht ↦ (hcontra t ht).le
  have hbox_bound := fun {x y : Fin 2 → ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
      (hxy : ∀ i, x i ≤ y i) ↦
    abs_axisBox_discrepancy_le_four_mul_closedBox P μ hB₀_nonneg hclosed hx hy hxy
  have h4B₀ : 4 * B₀ = 1 / (4 * (N : ℝ)) := by dsimp only [B₀]; ring
  let one_pt : Fin 2 → ℝ := fun _ ↦ 1
  have hone_mem : one_pt ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  have hQ_eq : axisBox 0 one_pt = unitCube 2 := by
    ext z; simp [mem_axisBox, mem_unitCube, one_pt]
  have hQ_μ_one : μ.real (axisBox 0 one_pt) = 1 := by
    rw [hQ_eq]
    exact measureReal_eq_one_of_subset_Icc hsupp hac (measurableSet_unitCube 2)
      (fun z hz ↦ ⟨fun i ↦ (mem_unitCube.mp hz i).1, fun i ↦ (mem_unitCube.mp hz i).2.le⟩)
      (volume_unitCube 2)
  rcases Nat.eq_zero_or_pos (pointCount P (axisBox 0 one_pt)) with hcnt0 | hcnt_pos
  · have hb := hbox_bound ⟨le_rfl, fun _ ↦ zero_le_one⟩ hone_mem (fun _ ↦ zero_le_one)
    rw [hcnt0, Nat.cast_zero, zero_div, hQ_μ_one, zero_sub, abs_neg, abs_one, h4B₀] at hb
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : 1 / (4 * (N : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · rw [pointCount_eq_card_filter] at hcnt_pos
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hcnt_pos
    have hp_in : P k₀ ∈ axisBox 0 one_pt := (Finset.mem_filter.mp hk₀).2
    let u (m : ℕ) : Fin 2 → ℝ := fun i ↦ min 1 (P k₀ i + 1 / ((m : ℝ) + 1))
    have hu_ge (m : ℕ) (i : Fin 2) : P k₀ i ≤ u m i :=
      le_min (mem_axisBox.mp hp_in i).2.le (le_add_of_nonneg_right (by positivity))
    have hu_mem (m : ℕ) : u m ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun i ↦ ((mem_axisBox.mp hp_in i).1).trans (hu_ge m i), fun _ ↦ min_le_left _ _⟩
    have hp_mem_Icc : P k₀ ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun i ↦ (mem_axisBox.mp hp_in i).1, fun i ↦ (mem_axisBox.mp hp_in i).2.le⟩
    have hp_in_um (m : ℕ) : P k₀ ∈ axisBox (P k₀) (u m) := by
      rw [mem_axisBox]; intro i
      refine ⟨le_rfl, lt_min (mem_axisBox.mp hp_in i).2 ?_⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    have hanti : Antitone (fun m : ℕ ↦ axisBox (P k₀) (u m)) := by
      intro m₁ m₂ hm z hz; rw [mem_axisBox] at hz ⊢; intro i
      refine ⟨(hz i).1, (hz i).2.trans_le (min_le_min_left _ ?_)⟩
      have : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      linarith
    have hiInter_sub : (⋂ m : ℕ, axisBox (P k₀) (u m)) ⊆ {P k₀} := by
      intro z hz; rw [Set.mem_singleton_iff]; ext i
      have hall := fun m ↦ mem_axisBox.mp (Set.mem_iInter.mp hz m) i
      apply le_antisymm _ (hall 0).1
      by_contra hgt; push Not at hgt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      linarith [((hall m).2).trans_le (min_le_right _ _)]
    have hvol_single : (volume : Measure (Fin 2 → ℝ)) {P k₀} = 0 := by
      have hpi : ({P k₀} : Set (Fin 2 → ℝ)) = Set.pi Set.univ fun i ↦ {P k₀ i} := by
        ext z; simp [funext_iff]
      rw [hpi, volume_pi_pi]; simp
    have htend_zero : Filter.Tendsto (fun m : ℕ ↦ μ (axisBox (P k₀) (u m)))
        Filter.atTop (nhds 0) := by
      have hμ_iInter : μ (⋂ m : ℕ, axisBox (P k₀) (u m)) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono hiInter_sub).trans_eq (hac hvol_single))
      rw [← hμ_iInter]
      exact MeasureTheory.tendsto_measure_iInter_atTop
        (fun _ ↦ (measurableSet_axisBox _ _).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    have htend_real : Filter.Tendsto (fun m : ℕ ↦ μ.real (axisBox (P k₀) (u m)))
        Filter.atTop (nhds 0) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_zero
      rw [ENNReal.toReal_zero] at hcomp
      exact hcomp.congr fun m ↦ rfl
    obtain ⟨m, hm⟩ := (htend_real.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity))).exists
    have hcnt_ge1 : (1 : ℝ) ≤ (pointCount P (axisBox (P k₀) (u m)) : ℝ) := by
      exact_mod_cast (Finset.one_le_card.mpr
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hp_in_um m⟩⟩ :
          1 ≤ (Finset.univ.filter fun k ↦ P k ∈ axisBox (P k₀) (u m)).card).trans_eq
        (pointCount_eq_card_filter P _).symm
    have hb := hbox_bound hp_mem_Icc (hu_mem m) (hu_ge m)
    rw [h4B₀] at hb
    have hdiv_ge : 1 / (N : ℝ) ≤ (pointCount P (axisBox (P k₀) (u m)) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcnt_ge1 hN_pos.le
    have h12_sub : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by ring
    have h14_lt : 1 / (4 * (N : ℝ)) < 1 / (2 * (N : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [(abs_le.mp hb).2]

/-- Chen's two-dimensional discrepancy lower bound for arbitrary absolutely continuous probability
measures supported on $[0, 1]^2$: for every probability measure $\mu \ll \lambda$ on $\mathbb{R}^2$
with $\mu(([0, 1]^2)^c) = 0$, there exists $c_\mu > 0$ such that every $N$-point configuration
($N \ge 1$) has a closed anchored box $[0, t_1] \times [0, t_2]$ ($t \in [0, 1]^2$) with normalized
discrepancy at least $c_\mu \sqrt{\log N} / N$. -/
theorem chen_lower_bound_closedBox_two (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      ∃ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
        c * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) ≤
          |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
            μ.real (Set.Icc 0 t)| := by
  classical
  obtain ⟨x₀, δ, m₀, φ, hδ, hm₀, hx₀_ge, hx₀_le, hφ_int, hφ_L1, hφ_cum⟩ :=
    exists_good_subsquare_of_density hsupp hac
  let y₀ : Fin 2 → ℝ := fun i ↦ x₀ i + δ
  have hx₀_mem : x₀ ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨hx₀_ge, fun i ↦ by change x₀ i ≤ 1; linarith [hx₀_le i]⟩
  have hy₀_mem : y₀ ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨fun i ↦ by change 0 ≤ x₀ i + δ; linarith [hx₀_ge i], hx₀_le⟩
  have hxy₀ : ∀ i : Fin 2, x₀ i ≤ y₀ i := fun i ↦ by dsimp [y₀]; linarith
  let α : ℝ := m₀ * δ ^ 2
  have hα_pos : 0 < α := by positivity
  let N₁ : ℕ := max 4 (max (⌈4 / α⌉₊ + 1) (⌈1 / α ^ 2⌉₊ + 1))
  have hN₁_ge4 : 4 ≤ N₁ := le_max_left _ _
  have hlog_N₁_pos : 0 < Real.log (N₁ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  let c₁ : ℝ := min (1 / (16 * Real.sqrt (Real.log (N₁ : ℝ))))
    (min (α / 8192) (1 / 8192))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  refine ⟨c₁, hc₁_pos, fun N hN P ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hsmall : N ≤ N₁
  · obtain ⟨t, ht, ht_ge⟩ := exists_closedBox_discrepancy_ge_inv_sixteen_mul hsupp hac hN P
    rw [show (1 : ℝ) / (16 * (N : ℝ)) = (1 / 16 : ℝ) / (N : ℝ) by ring] at ht_ge
    have hc_le : c₁ * Real.sqrt (Real.log (N : ℝ)) ≤ 1 / 16 := by
      have hc₁_le : c₁ ≤ 1 / (16 * Real.sqrt (Real.log (N₁ : ℝ))) := min_le_left _ _
      have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (N₁ : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hN_pos (by exact_mod_cast hsmall))
      calc c₁ * Real.sqrt (Real.log (N : ℝ))
          ≤ (1 / (16 * Real.sqrt (Real.log (N₁ : ℝ)))) * Real.sqrt (Real.log (N₁ : ℝ)) :=
            mul_le_mul hc₁_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = 1 / 16 := by
            have hne : Real.sqrt (Real.log (N₁ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_N₁_pos).ne'
            field_simp [hne]
    exact ⟨t, ht, (div_le_div_of_nonneg_right hc_le hN_pos.le).trans ht_ge⟩
  · by_contra hcontra; push Not at hcontra
    set B : ℝ := c₁ * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ)
    have hB_nonneg : 0 ≤ B := div_nonneg (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)) hN_pos.le
    have hclosed : ∀ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
        |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
          μ.real (Set.Icc 0 t)| ≤ B := fun t ht ↦ (hcontra t ht).le
    have hbox_bound := fun {x y : Fin 2 → ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
        (hxy : ∀ i, x i ≤ y i) ↦
      abs_axisBox_discrepancy_le_four_mul_closedBox P μ hB_nonneg hclosed hx hy hxy
    push Not at hsmall
    have hαN_gt : 4 < α * (N : ℝ) := by
      have hceil_lt : ⌈4 / α⌉₊ < N :=
        lt_of_lt_of_le (Nat.lt_succ_self _)
          (((le_max_left _ _).trans (le_max_right _ _)).trans hsmall.le)
      have hcast_lt : (⌈4 / α⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hceil_lt
      have hlt' : 4 < (N : ℝ) * α :=
        (div_lt_iff₀ hα_pos).mp ((Nat.le_ceil (4 / α)).trans_lt hcast_lt)
      linarith
    have hα2N_gt : 1 < α ^ 2 * (N : ℝ) := by
      have hceil_lt : ⌈1 / α ^ 2⌉₊ < N :=
        lt_of_lt_of_le (Nat.lt_succ_self _)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hsmall.le)
      have hcast_lt : (⌈1 / α ^ 2⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast hceil_lt
      have hlt' : 1 < (N : ℝ) * α ^ 2 :=
        (div_lt_iff₀ (by positivity)).mp ((Nat.le_ceil (1 / α ^ 2)).trans_lt hcast_lt)
      linarith
    let idxList : List (Fin N) :=
      (Finset.univ.filter fun k ↦ P k ∈ axisBox x₀ y₀).toList
    let M : ℕ := idxList.length
    let Q (j : Fin M) : Fin 2 → ℝ := fun i ↦ (P (idxList.get j) i - x₀ i) / δ
    have hQ_in (j : Fin M) : Q j ∈ unitCube 2 := by
      have hk : P (idxList.get j) ∈ axisBox x₀ y₀ :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem idxList j))).2
      rw [mem_unitCube]; intro i
      have hki := mem_axisBox.mp hk i
      have hlt_y : P (idxList.get j) i < x₀ i + δ := hki.2
      exact ⟨div_nonneg (sub_nonneg.mpr hki.1) hδ.le, (div_lt_one hδ).mpr (by linarith)⟩
    have hcount_eq : ∀ u ∈ unitCube 2,
        pointCount P (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) = pointCount Q (axisBox 0 u) := by
      intro u hu
      rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
      have hinj_get : Function.Injective idxList.get :=
        List.nodup_iff_injective_get.mp (Finset.nodup_toList _)
      symm
      refine Finset.card_bij (fun j _ ↦ idxList.get j) ?_ (fun _ _ _ _ h ↦ hinj_get h) ?_
      · intro j hj
        have hQj := mem_axisBox.mp (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_axisBox.mpr fun i ↦ ?_⟩
        have hQi := hQj i; dsimp only [Q, Pi.zero_apply] at hQi
        have hsub_nn : 0 ≤ P (idxList.get j) i - x₀ i := by
          have := mul_nonneg hQi.1 hδ.le
          rwa [div_mul_cancel₀ _ hδ.ne'] at this
        exact ⟨by linarith, by have := (div_lt_iff₀ hδ).mp hQi.2; linarith⟩
      · intro k hk
        have hPk := mem_axisBox.mp (Finset.mem_filter.mp hk).2
        have hk_B₀ : P k ∈ axisBox x₀ y₀ := mem_axisBox.mpr fun i ↦
          ⟨(hPk i).1, (hPk i).2.trans_le (by dsimp [y₀]; nlinarith [(mem_unitCube.mp hu i).2])⟩
        have hk_mem : k ∈ idxList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_B₀⟩)
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hk_mem
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, mem_axisBox.mpr fun i ↦ ?_⟩, rfl⟩
        dsimp only [Q, Pi.zero_apply]
        exact ⟨div_nonneg (sub_nonneg.mpr (hPk i).1) hδ.le,
          (div_lt_iff₀ hδ).mpr (by linarith [(hPk i).2])⟩
    have hμ_B₀_le : μ.real (axisBox x₀ y₀) ≤ (513 / 512 : ℝ) * α := by
      have hcum1 := hφ_cum 1 ⟨fun _ ↦ zero_le_one, le_rfl⟩
      have hy₀_eq : (fun i : Fin 2 ↦ x₀ i + δ * (1 : Fin 2 → ℝ) i) = y₀ := by
        ext i; simp [y₀]
      have hbox1 : axisBox 0 (1 : Fin 2 → ℝ) = unitCube 2 := by
        ext z; simp [mem_axisBox, mem_unitCube]
      rw [hy₀_eq, hbox1] at hcum1
      simp only [Pi.one_apply, mul_one] at hcum1
      have hint_le : ∫ v in unitCube 2, φ v ≤ (m₀ / 512) * δ ^ 2 := by
        calc ∫ v in unitCube 2, φ v
            ≤ ∫ v in unitCube 2, ‖φ v‖ :=
              (le_abs_self _).trans
                (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
          _ = ∫ v in unitCube 2, |φ v| := by simp_rw [Real.norm_eq_abs]
          _ ≤ (m₀ / 512) * δ ^ 2 := hφ_L1
      dsimp only [α] at *; linarith
    have h4B_le_α : 4 * B ≤ α / 4 := by
      have hc₁_α : c₁ ≤ α / 8192 := (min_le_right _ _).trans (min_le_left _ _)
      have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
        (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
      have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ (N : ℝ) :=
        (Real.sqrt_le_sqrt hlog_le).trans (Real.sqrt_le_iff.mpr ⟨hN_pos.le, by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith⟩)
      dsimp only [B]
      have hnum : 4 * (c₁ * Real.sqrt (Real.log (N : ℝ))) ≤ (α / 2048) * (N : ℝ) := by
        nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ))]
      rw [← mul_div_assoc, div_le_iff₀ hN_pos]; linarith
    have hM_eq_cnt : M = pointCount P (axisBox x₀ y₀) := by
      dsimp only [M, idxList]; rw [Finset.length_toList, pointCount_eq_card_filter]
    have hM_le : (M : ℝ) ≤ (3 / 2 : ℝ) * α * (N : ℝ) := by
      have hb0 := (abs_le.mp (hbox_bound hx₀_mem hy₀_mem hxy₀)).2
      rw [← hM_eq_cnt] at hb0
      exact (div_le_iff₀ hN_pos).mp (by linarith)
    let K_scale : ℕ := ⌈4 * α * (N : ℝ)⌉₊
    have hK_ge17 : 17 ≤ K_scale := by
      have hlt : (16 : ℕ) < K_scale := by
        exact_mod_cast lt_of_lt_of_le (by linarith : (16 : ℝ) < 4 * α * (N : ℝ)) (Nat.le_ceil _)
      omega
    set r : ℕ := Nat.log 2 K_scale
    have hr_ge4 : 4 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hr_le : 2 ^ r ≤ K_scale := Nat.pow_log_le_self 2 (by omega)
    have hr_lt : K_scale < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) K_scale
    have h2r_le : (2 : ℝ) ^ r ≤ 5 * α * (N : ℝ) := by
      have hceil_le : (K_scale : ℝ) ≤ 4 * α * (N : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hcast : (2 : ℝ) ^ r ≤ (K_scale : ℝ) := by exact_mod_cast hr_le
      linarith
    have h2r1_gt : 4 * α * (N : ℝ) < (2 : ℝ) ^ (r + 1) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hr_lt)
    have hM_lt_pow : M < 2 ^ r := by
      have hM_lt_real : (M : ℝ) < (2 : ℝ) ^ r := by rw [pow_succ] at h2r1_gt; linarith
      exact_mod_cast hM_lt_real
    have hlog_le_4r : Real.log (N : ℝ) ≤ 4 * (r : ℝ) := by
      have hN_le_pow : (N : ℝ) ≤ ((2 : ℝ) ^ (r + 1)) ^ 2 := by
        have h1 : 16 * (α ^ 2 * (N : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (r + 1)) ^ 2 := by
          nlinarith [sq_nonneg ((2 : ℝ) ^ (r + 1) - 4 * α * (N : ℝ))]
        have h2 : (N : ℝ) ≤ (α ^ 2 * (N : ℝ)) * (N : ℝ) :=
          le_mul_of_one_le_left hN_pos.le hα2N_gt.le
        linarith
      calc Real.log (N : ℝ)
          ≤ Real.log (((2 : ℝ) ^ (r + 1)) ^ 2) := Real.log_le_log hN_pos hN_le_pow
        _ = 2 * ((r + 1 : ℕ) * Real.log 2) := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
        _ ≤ 2 * ((r + 1 : ℕ) * (1 : ℝ)) := by
            have hlog2 : Real.log 2 ≤ 1 :=
              (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)) zero_le_two
        _ ≤ 4 * (r : ℝ) := by
            have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge4
            push_cast; linarith
    let H_lin : (Fin 2 → ℝ) → ℝ := linProxy Q (α * (N : ℝ))
    let E_cum (u : Fin 2 → ℝ) : ℝ := (N : ℝ) * ∫ v in axisBox 0 u, φ v
    let G (u : Fin 2 → ℝ) : ℝ := H_lin u - E_cum u
    have hG_decomp : ∀ u ∈ unitCube 2,
        G u = linProxy Q (α * (N : ℝ)) u - (N : ℝ) * ∫ v in axisBox 0 u, φ v :=
      fun _ _ ↦ rfl
    have hG_eq_disc : ∀ u ∈ unitCube 2,
        G u = (pointCount P (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) : ℝ) -
          (N : ℝ) * μ.real (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) := by
      intro u hu
      have hu_Icc : u ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
        ⟨fun i ↦ (mem_unitCube.mp hu i).1, fun i ↦ (mem_unitCube.mp hu i).2.le⟩
      rw [hG_decomp u hu, linProxy_eq_on_unitCube Q (α * (N : ℝ)) hu, localDiscrepancy_def,
        volume_real_axisBox_zero (fun i ↦ (mem_unitCube.mp hu i).1), Fin.prod_univ_two,
        ← hcount_eq u hu, ← hφ_cum u hu_Icc]
      dsimp only [α]; ring
    have hG_abs : ∀ u ∈ unitCube 2, |G u| ≤ 4 * (N : ℝ) * B := by
      intro u hu; rw [hG_eq_disc u hu]
      have hyu_mem : (fun i ↦ x₀ i + δ * u i) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
        ⟨fun i ↦ by dsimp; nlinarith [hx₀_ge i, (mem_unitCube.mp hu i).1],
         fun i ↦ by dsimp; nlinarith [hx₀_le i, (mem_unitCube.mp hu i).2]⟩
      have hb := hbox_bound hx₀_mem hyu_mem (fun i ↦ by nlinarith [(mem_unitCube.mp hu i).1])
      have hrew : (pointCount P (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) : ℝ) -
          (N : ℝ) * μ.real (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) =
        (N : ℝ) * ((pointCount P (axisBox x₀ (fun i ↦ x₀ i + δ * u i)) : ℝ) / (N : ℝ) -
          μ.real (axisBox x₀ (fun i ↦ x₀ i + δ * u i))) := by field_simp [hN_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hN_pos]
      exact (mul_le_mul_of_nonneg_left hb hN_pos.le).trans_eq (by ring)
    have hE_meas : AEStronglyMeasurable E_cum (volume.restrict (unitCube 2)) := by
      let μQ := (volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)
      have hμQ_fin : IsFiniteMeasure μQ :=
        ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
      let indPair (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
        (axisBox 0 z.1).indicator (1 : (Fin 2 → ℝ) → ℝ) z.2
      have hprod_ae : AEStronglyMeasurable
          (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ indPair z * φ z.2) (μQ.prod μQ) :=
        measurable_indAxisBox_pair.aestronglyMeasurable.mul (hφ_int.aestronglyMeasurable.comp_snd)
      have hcum_ae : AEStronglyMeasurable (fun u ↦ ∫ v, indPair (u, v) * φ v ∂μQ) μQ :=
        hprod_ae.integral_prod_right'
      refine (hcum_ae.const_mul (N : ℝ)).congr
        ((ae_restrict_mem (measurableSet_unitCube 2)).mono fun u hu ↦ ?_)
      dsimp only [E_cum, indPair]
      congr 1
      have hsub : axisBox 0 u ⊆ unitCube 2 := fun v hv ↦ mem_unitCube.mpr fun i ↦
        ⟨(mem_axisBox.mp hv i).1, (mem_axisBox.mp hv i).2.trans (mem_unitCube.mp hu i).2⟩
      have hind : (fun v ↦ (axisBox 0 u).indicator (1 : (Fin 2 → ℝ) → ℝ) v * φ v) =
          (axisBox 0 u).indicator φ := by
        ext v; by_cases hv : v ∈ axisBox 0 u <;> simp [hv]
      rw [hind, setIntegral_indicator (measurableSet_axisBox 0 u), Set.inter_eq_right.mpr hsub]
    have hG_meas : AEStronglyMeasurable G (volume.restrict (unitCube 2)) :=
      (measurable_linProxy hQ_in (α * (N : ℝ))).aestronglyMeasurable.sub hE_meas
    have hG_sq_int : IntegrableOn (fun u ↦ (G u) ^ 2) (unitCube 2) volume := by
      refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        (hG_meas.pow 2) ((4 * (N : ℝ) * B) ^ 2) ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with u hu
      rw [Real.norm_eq_abs, abs_pow, sq_le_sq, abs_abs,
        abs_of_nonneg (by positivity : 0 ≤ 4 * (N : ℝ) * B)]
      exact hG_abs u hu
    let s_of (k : ℕ) : Fin 2 → ℕ := fun i ↦ if i = 0 then k else r + 1 - k
    let F_k (k : ℕ) : Finset (HaarIndex 2) :=
      (emptyPositionsLocal Q (s_of k)).image
        (fun p ↦ (⟨fun i ↦ s_of k i + 1, p⟩ : HaarIndex 2))
    let F : Finset (HaarIndex 2) := (Finset.Icc 1 r).biUnion F_k
    have hF_unit : ∀ H ∈ F, H.InUnitCube := by
      intro H hH
      simp only [F, F_k, Finset.mem_biUnion, Finset.mem_image] at hH
      rcases hH with ⟨k, _, p, hp, rfl⟩
      intro i; change p i < haarPosBound (s_of k i + 1); rw [haarPosBound_succ]
      exact Finset.mem_range.mp (Fintype.mem_piFinset.mp (mem_emptyPositionsLocal.mp hp).1 i)
    have hFk_disj : Set.PairwiseDisjoint (Finset.Icc 1 r : Set ℕ) F_k := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro H h1 h2; simp only [F_k, Finset.mem_image] at h1 h2
      rcases h1 with ⟨p₁, _, rfl⟩; rcases h2 with ⟨p₂, _, hEq⟩
      have h0 := congr_fun (HaarIndex.mk.inj hEq).1 0
      dsimp [s_of] at h0; omega
    have hφ_L1' : ∫ v in unitCube 2, |φ v| ≤ α / 512 := by
      have hEq : (m₀ / 512) * δ ^ 2 = α / 512 := by dsimp [α]; ring
      linarith
    have hlevel_ge : ∀ k ∈ Finset.Icc 1 r,
        (1 / 409600 : ℝ) ≤ ∑ H ∈ F_k k, (haarInner G H) ^ 2 / haarNormSq H := by
      intro k hk
      have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2
      have hs01 : s_of k 0 + s_of k 1 = r + 1 := by
        change k + (r + 1 - k) = r + 1; omega
      exact level_sum_haarInner_sq_ge hα_pos hN_pos hB_nonneg h2r_le hM_lt_pow Q hQ_in
        hφ_int hφ_L1' hG_meas hG_abs hG_decomp hs01
    have hbessel := haar_bessel_inequality hF_unit hG_sq_int hG_meas
    have hsum_F_ge : (r : ℝ) / 409600 ≤ ∑ H ∈ F, (haarInner G H) ^ 2 / haarNormSq H := by
      dsimp only [F]; rw [Finset.sum_biUnion hFk_disj]
      calc (r : ℝ) / 409600
          = ∑ _k ∈ Finset.Icc 1 r, (1 / 409600 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hlevel_ge
    have hG_int_le : ∫ u in unitCube 2, (G u) ^ 2 ≤ (4 * (N : ℝ) * B) ^ 2 := by
      calc ∫ u in unitCube 2, (G u) ^ 2
          ≤ ∫ _u in unitCube 2, (4 * (N : ℝ) * B) ^ 2 := by
            refine setIntegral_mono_on hG_sq_int
              (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
              (measurableSet_unitCube 2) fun u hu ↦ ?_
            rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 4 * (N : ℝ) * B)]
            exact hG_abs u hu
        _ = (4 * (N : ℝ) * B) ^ 2 := by
            rw [setIntegral_const, volume_real_unitCube, smul_eq_mul, one_mul]
    have hNB_sq : (4 * (N : ℝ) * B) ^ 2 ≤ (r : ℝ) / 1048576 := by
      have hNB_eq : 4 * (N : ℝ) * B = 4 * c₁ * Real.sqrt (Real.log (N : ℝ)) := by
        dsimp only [B]; field_simp [hN_pos.ne']
      have hc₁_num : c₁ ≤ 1 / 8192 := (min_le_right _ _).trans (min_le_right _ _)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      rw [hNB_eq, mul_pow, Real.sq_sqrt hlog_nn]
      have hsq_c : (4 * c₁) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc (4 * c₁) ^ 2 * Real.log (N : ℝ)
          ≤ (1 / 2048 : ℝ) ^ 2 * (4 * (r : ℝ)) :=
            mul_le_mul hsq_c hlog_le_4r hlog_nn (by norm_num)
        _ = (r : ℝ) / 1048576 := by ring
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith

/-- **Chen's strict closed-box measure star discrepancy lower bound**: for every probability measure
$\mu \ll \lambda$ on $\mathbb{R}^2$ supported on $[0, 1]^2$, there exists $c > 0$ such that for
every $N \ge 1$ and every $N$-point configuration $P : \mathrm{Fin}\, N \to \mathbb{R}^2$,
$c \sqrt{\log N} / N < D^*(\mu_{\mathcal{P}}, \mu)$. -/
theorem chen_lower_bound_measureStarDiscrepancy_two_lt (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) <
        measureStarDiscrepancy (empiricalPointMeasure P) μ := by
  classical
  obtain ⟨c₀, hc₀, hchen⟩ := chen_lower_bound_closedBox_two μ hsupp hac
  refine ⟨c₀ / 2, by positivity, fun N hN P ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · obtain ⟨t, ht, ht_ge⟩ :=
      exists_closedBox_discrepancy_ge_inv_sixteen_mul hsupp hac (le_rfl : 1 ≤ 1) P
    rw [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero, zero_div]
    rw [← empiricalPointMeasure_real_apply P isClosed_Icc.measurableSet, Nat.cast_one] at ht_ge
    exact (by norm_num : (0 : ℝ) < 1 / (16 * (1 : ℝ))).trans_le
      (ht_ge.trans (abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy _ _ ht))
  · obtain ⟨t, ht, ht_ge⟩ := hchen N hN P
    rw [← empiricalPointMeasure_real_apply P isClosed_Icc.measurableSet] at ht_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hN2))
    have hstrict : (c₀ / 2) * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) <
        c₀ * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) :=
      div_lt_div_of_pos_right (by nlinarith) hN_pos
    exact hstrict.trans_le
      (ht_ge.trans (abs_measureReal_Icc_zero_sub_le_measureStarDiscrepancy _ _ ht))

/-- Weak-inequality form of `chen_lower_bound_measureStarDiscrepancy_two_lt`. -/
theorem chen_lower_bound_measureStarDiscrepancy_two (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) ≤
        measureStarDiscrepancy (empiricalPointMeasure P) μ := by
  obtain ⟨c, hc, hlt⟩ := chen_lower_bound_measureStarDiscrepancy_two_lt μ hsupp hac
  exact ⟨c, hc, fun N hN P ↦ (hlt N hN P).le⟩

/-- **Chen's lower bound for closed-box rectangular discrepancy** of absolutely continuous
probability measures supported on $[0, 1]^2$. -/
theorem chen_lower_bound_measureRectDiscrepancy_two (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] (hsupp : μ ((Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ) = 0) (hac : μ ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) <
        measureRectDiscrepancy (empiricalPointMeasure P) μ := by
  obtain ⟨c, hc, hlt⟩ := chen_lower_bound_measureStarDiscrepancy_two_lt μ hsupp hac
  exact ⟨c, hc, fun N hN P ↦
    (hlt N hN P).trans_le (measureStarDiscrepancy_le_measureRectDiscrepancy _ _)⟩

end NumberTheory.Discrepancy
