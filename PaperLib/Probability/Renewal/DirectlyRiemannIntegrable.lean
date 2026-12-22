module

public import PaperLib.Analysis.BoxIntegral.Hierarchy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Directly Riemann Integrable Functions and Periodic Lattice Sums

This module develops one-dimensional Riemann integrability on finite intervals
(`MeasureTheory.IsRiemannIntegrableOn`), unit-interval supremum summability
(`MeasureTheory.SummableUnitIntervalSup`), periodic lattice sums
(`MeasureTheory.periodicLatticeSum`), and directly Riemann integrable functions on $\mathbb{R}$
(`MeasureTheory.IsDirectlyRiemannIntegrable`).

1. **Riemann integrability on finite intervals**: built on `BoxIntegral.Integrable` with
   `BoxIntegral.IntegrationParams.Riemann` and `TauCeti.BoxIntegral.intervalBox`, establishing
   pointwise congruence, subinterval restriction, algebraic and Lipschitz closure (`|·|`),
   a Darboux step-function sandwich (`IsRiemannIntegrableOn.exists_step_sandwich`), automatic
   Lebesgue integrability (`IsRiemannIntegrableOn.integrableOn_Ioc`,
   `IsRiemannIntegrableOn.intervalIntegrable`) with integral agreement, and criteria for
   continuous, bounded almost-everywhere continuous, monotone/antitone, and zero-frontier indicator
   functions.
2. **Unit-interval suprema and lattice summability**: `unitIntervalSup f k` records
   $\sup_{x \in (k, k + 1]} |f(x)|$, and `SummableUnitIntervalSup f` packages local boundedness on
   every $(k, k + 1]$ with summability over $\mathbb{Z}$ (without assuming Riemann integrability,
   as needed in discrete lattice renewal theorems).
3. **Periodic lattice sums for all periods $T > 0$**: bucket counting bounds the translates
   $x + k T$ in each $(m, m + 1]$ by $\lceil T^{-1} \rceil$, giving absolute summability of
   `periodicLatticeSum f T x`, exact $T$-periodicity, uniform boundedness, and uniform two-sided
   and one-sided truncation bounds for every $T > 0$.
4. **Directly Riemann integrable functions and witnesses**: `IsDirectlyRiemannIntegrable` combines
   finite-interval Riemann integrability with `SummableUnitIntervalSup`, implying global boundedness
   and Lebesgue integrability on $\mathbb{R}$ with
   $\int_{\mathbb{R}} f = \sum_{k \in \mathbb{Z}} \int_k^{k + 1} f$. Positive and negative witnesses
   separate `IsDirectlyRiemannIntegrable` from boundedness, global Lebesgue integrability, and pure
   lattice summability.

## Main declarations

- `MeasureTheory.IsRiemannIntegrableOn`, `LipschitzWith.isRiemannIntegrableOn_comp`,
  `MeasureTheory.IsRiemannIntegrableOn.abs`,
  `MeasureTheory.IsRiemannIntegrableOn.exists_step_sandwich`,
  `MeasureTheory.IsRiemannIntegrableOn.integrableOn_Ioc`,
  `MeasureTheory.IsRiemannIntegrableOn.intervalIntegrable`,
  `MeasureTheory.IsRiemannIntegrableOn.boxIntegral_eq_intervalIntegral`,
  `MeasureTheory.isRiemannIntegrableOn_of_continuousOn`,
  `MeasureTheory.isRiemannIntegrableOn_of_bdd_ae_continuousAt`,
  `MeasureTheory.isRiemannIntegrableOn_of_monotoneOn`,
  `MeasureTheory.isRiemannIntegrableOn_of_antitoneOn`,
  `MeasureTheory.isRiemannIntegrableOn_indicator_of_measure_frontier_zero`,
  `MeasureTheory.isRiemannIntegrableOn_indicator_Ico`.
- `MeasureTheory.unitIntervalSup`, `MeasureTheory.SummableUnitIntervalSup`,
  `MeasureTheory.summableUnitIntervalSup_of_exp_decay`,
  `MeasureTheory.periodicLatticeSum`, `MeasureTheory.periodicLatticeSum_periodic`,
  `MeasureTheory.SummableUnitIntervalSup.summable_abs_shift`,
  `MeasureTheory.SummableUnitIntervalSup.abs_periodicLatticeSum_le`,
  `MeasureTheory.SummableUnitIntervalSup.exists_uniform_tail_lt`,
  `MeasureTheory.SummableUnitIntervalSup.exists_uniform_right_tail_lt`.
- `MeasureTheory.IsDirectlyRiemannIntegrable`,
  `MeasureTheory.IsDirectlyRiemannIntegrable.integrable`,
  `MeasureTheory.IsDirectlyRiemannIntegrable.integral_eq_tsum_intervalIntegral`,
  `MeasureTheory.isDirectlyRiemannIntegrable_of_exp_decay`.
- `MeasureTheory.isDirectlyRiemannIntegrable_indicator_Ico_zero_two`,
  `MeasureTheory.periodicLatticeSum_indicator_Ico_zero_two`,
  `MeasureTheory.not_isDirectlyRiemannIntegrable_const_one`,
  `MeasureTheory.dirichletUnitInterval`, `MeasureTheory.integrable_dirichletUnitInterval`,
  `MeasureTheory.summableUnitIntervalSup_dirichletUnitInterval`,
  `MeasureTheory.not_isDirectlyRiemannIntegrable_dirichletUnitInterval`.

## References

* Ferenc Cole Thierrin, Fady Alajaji, Tamás Linder, *On the R\'{e}nyi Cross-Entropy*,
  arXiv:2206.14329 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter Metric Finset BoxIntegral Function
open scoped NNReal ENNReal Topology BoxIntegral

namespace MeasureTheory

/-! ### One-dimensional Riemann integrability on finite intervals -/

section RiemannIntegrable

/-- A function `f : ℝ → ℝ` is Riemann integrable on `[a, b]` if whenever `a < b`, its pullback
`x ↦ f (x 0)` is `BoxIntegral.IntegrationParams.Riemann`-integrable on
`TauCeti.BoxIntegral.intervalBox a b hab` with respect to Lebesgue volume. -/
def IsRiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ hab : a < b,
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
      IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume

@[simp, grind =]
theorem isRiemannIntegrableOn_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsRiemannIntegrableOn f a b ↔
      ∀ hab : a < b,
        BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
          IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume :=
  Iff.rfl

/-- Every function is vacuously Riemann integrable on `[a, b]` when `b ≤ a`. -/
theorem isRiemannIntegrableOn_of_le (f : ℝ → ℝ) {a b : ℝ} (hba : b ≤ a) :
    IsRiemannIntegrableOn f a b :=
  fun hab ↦ (not_lt_of_ge hba hab).elim

/-- Re-tag `π₀.toPrepartition` on boxes `J ∈ π₀` with Henstock tags `u J ∈ Box.Icc J`. -/
private def retagPartition {ι : Type*} {I : Box ι} (π₀ : TaggedPrepartition I)
    (u : Box ι → (ι → ℝ)) (hu : ∀ J ∈ π₀, u J ∈ Box.Icc J) : TaggedPrepartition I := by
  classical
  exact ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then u J else I.upper, fun J ↦ by
    split_ifs with hJ
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hu J hJ)
    · exact I.upper_mem_Icc⟩

private lemma retagPartition_memBaseSet {ι : Type*} [Fintype ι] {I : Box ι} {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (ι → ℝ) → Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : TaggedPrepartition I} (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {u : Box ι → (ι → ℝ)} (hu : ∀ J ∈ π₀, u J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I 0 r₀ (retagPartition π₀ u hu) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ π₀ := hJ
    simp only [retagPartition, ite_eq_left hmem, Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (u J) (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ (hu J hJ))
    linarith [dist_triangle_right z (u J) (π₀.tag J)]
  · have hmem : J ∈ π₀ := hJ
    simp only [retagPartition, ite_eq_left hmem]
    exact hu J hJ

/-- Two functions agreeing on `Box.Icc I` agree in box integrability on `I`. -/
private lemma boxIntegrable_congr_Icc {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Box ι} {l : IntegrationParams} {vol : ι →ᵇᵃ E →L[ℝ] E}
    {f g : (ι → ℝ) → E} (hfg : ∀ x ∈ Box.Icc I, f x = g x)
    (hf : BoxIntegral.Integrable I l f vol) : BoxIntegral.Integrable I l g vol := by
  obtain ⟨Y, hY⟩ := hf
  refine ⟨Y, hasIntegral_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp hY ε hε
  refine ⟨r, hr_cond, fun c π hπ hπp ↦ ?_⟩
  have hEq : integralSum g vol π = integralSum f vol π :=
    Finset.sum_congr rfl fun J _ ↦ by rw [hfg _ (π.tag_mem_Icc J)]
  rw [hEq]; exact hr c π hπ hπp

/-- Riemann integrability on `[a, b]` is preserved under pointwise agreement on `Set.Icc a b`. -/
theorem IsRiemannIntegrableOn.congr {f g : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) : IsRiemannIntegrableOn g a b :=
  fun hab ↦ boxIntegrable_congr_Icc
    (fun x hx ↦ hfg (x 0) (TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx)) (hf hab)

/-- Every Riemann integrable function on `[a, b]` (`a < b`) is bounded on `Set.Icc a b`. -/
theorem IsRiemannIntegrableOn.exists_bound_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) : ∃ C ≥ 0, ∀ x ∈ Set.Icc a b, |f x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (hf hab).bddAbove_norm_Icc_of_riemann
  exact ⟨C, hC0, fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using
      hC (fun _ ↦ x) (TauCeti.BoxIntegral.mem_Icc_intervalBox.mpr hx)⟩

/-- Every Riemann integrable function on `[a, b]` (`a < b`) has `|f|` bounded above on
`Set.Ioc a b`. -/
theorem IsRiemannIntegrableOn.bddAbove_abs_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) : BddAbove ((fun x ↦ |f x|) '' Set.Ioc a b) := by
  obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc hab
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x (Set.Ioc_subset_Icc_self hx)⟩

/-- Riemann integrability restricts to any subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsRiemannIntegrableOn.mono {f : ℝ → ℝ} {a b c d : ℝ} (hf : IsRiemannIntegrableOn f a b)
    (hac : a ≤ c) (hdb : d ≤ b) : IsRiemannIntegrableOn f c d := fun hcd ↦
  (hf (lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb))).to_subbox
    ((TauCeti.BoxIntegral.intervalBox_le_intervalBox_iff _ hcd).mpr ⟨hac, hdb⟩)

/-- The constant function is Riemann integrable on every finite interval `[a, b]`. -/
theorem isRiemannIntegrableOn_const (c a b : ℝ) : IsRiemannIntegrableOn (fun _ ↦ c) a b :=
  fun _ ↦ BoxIntegral.integrable_const c

/-- The zero function is Riemann integrable on every finite interval `[a, b]`. -/
theorem isRiemannIntegrableOn_zero (a b : ℝ) : IsRiemannIntegrableOn (0 : ℝ → ℝ) a b :=
  isRiemannIntegrableOn_const 0 a b

/-- Negation preserves Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.neg {f : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b) :
    IsRiemannIntegrableOn (fun x ↦ -f x) a b := fun hab ↦ (hf hab).neg

/-- Scalar multiplication preserves Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.smul {f : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : IsRiemannIntegrableOn f a b) : IsRiemannIntegrableOn (fun x ↦ c * f x) a b :=
  fun hab ↦ by simpa only [Pi.smul_def, smul_eq_mul] using (hf hab).smul c

/-- Pointwise addition preserves Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.add {f g : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b)
    (hg : IsRiemannIntegrableOn g a b) : IsRiemannIntegrableOn (fun x ↦ f x + g x) a b :=
  fun hab ↦ (hf hab).add (hg hab)

/-- Pointwise subtraction preserves Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.sub {f g : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b)
    (hg : IsRiemannIntegrableOn g a b) : IsRiemannIntegrableOn (fun x ↦ f x - g x) a b :=
  fun hab ↦ (hf hab).sub (hg hab)

/-- Postcomposing a Riemann-integrable real function on a box `I` with any `K`-Lipschitz map
`Φ : ℝ → F` into a real Banach space `F` preserves Riemann integrability over any nonnegative
scalar box-additive volume `v`. -/
private lemma integrable_riemann_comp_lipschitz {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {K : ℝ≥0} {Φ : ℝ → F} (hΦ : LipschitzWith K Φ)
    {f : (ι → ℝ) → ℝ} (hf : BoxIntegral.Integrable I IntegrationParams.Riemann f v.toSMul)
    (hv : ∀ J, 0 ≤ v J) :
    BoxIntegral.Integrable I IntegrationParams.Riemann (fun x ↦ Φ (f x)) v.toSMul := by
  classical
  refine integrable_iff_cauchy_basis.mpr fun ε hε ↦ ?_
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  set δ : ℝ := ε / (2 * ((K : ℝ) + 1))
  obtain ⟨r₀, hr₀_cond, hr₀⟩ := integrable_iff_cauchy_basis.mp hf δ (div_pos hε (by positivity))
  set ρ : ℝ := (r₀ 0 0 : ℝ)
  have hρ : 0 < ρ := (r₀ 0 0).property
  have hr₀_eq (x : ι → ℝ) : (r₀ 0 x : ℝ) = ρ := congr_arg Subtype.val (hr₀_cond 0 rfl x)
  have h_retag (π : TaggedPrepartition I) (hπp : π.IsPartition) (p : Prepartition I)
      (hp : p.IsPartition) (hπ_sub : π.IsSubordinate (fun _ ↦ ⟨ρ / 2, half_pos hρ⟩))
      (hπ_hen : π.IsHenstock) :
      ∑ B ∈ (π.toPrepartition ⊓ p).boxes,
        v B * |f ((π.infPrepartition p).tag B) - f B.upper| ≤ δ := by
    let S (A : Box ι) : Finset (ι → ℝ) :=
      insert (π.tag A) ((p.restrict A).boxes.image fun B ↦ B.upper)
    have hS_Icc (A : Box ι) (hA : A ∈ π) {z : ι → ℝ} (hz : z ∈ S A) : z ∈ Box.Icc A := by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hπ_hen A hA
      · rcases Finset.mem_image.mp hz' with ⟨B, hB, rfl⟩
        exact Box.le_iff_Icc.mp ((p.restrict A).le_of_mem hB) B.upper_mem_Icc
    choose u hu_mem hu_max using
      fun A ↦ Finset.exists_max_image (S A) f (Finset.insert_nonempty _ _)
    choose w hw_mem hw_min using
      fun A ↦ Finset.exists_min_image (S A) f (Finset.insert_nonempty _ _)
    let πMax := retagPartition π u fun A hA ↦ hS_Icc A hA (hu_mem A)
    let πMin := retagPartition π w fun A hA ↦ hS_Icc A hA (hw_mem A)
    have h_diff_le : ∑ A ∈ π.boxes, v A * (f (u A) - f (w A)) ≤ δ := by
      have hEq : ∑ A ∈ π.boxes, v A * (f (u A) - f (w A)) =
          integralSum f v.toSMul πMax - integralSum f v.toSMul πMin := by
        simp only [integralSum, πMax, πMin, retagPartition, BoxAdditiveMap.toSMul_apply,
          smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun A hA ↦ by
          have hmem : A ∈ π := hA; simp only [ite_eq_left hmem]
      rw [hEq]
      exact (le_abs_self _).trans (by
        simpa only [Real.dist_eq] using hr₀ 0 0 πMax πMin
          (retagPartition_memBaseSet hρ hr₀_eq hπ_sub _) hπp
          (retagPartition_memBaseSet hρ hr₀_eq hπ_sub _) hπp)
    calc
      ∑ B ∈ (π.toPrepartition ⊓ p).boxes,
          v B * |f ((π.infPrepartition p).tag B) - f B.upper|
        = ∑ A ∈ π.boxes, ∑ B ∈ (p.restrict A).boxes,
            v B * |f ((π.infPrepartition p).tag B) - f B.upper| := by
            rw [Prepartition.inf_def, Prepartition.biUnion_boxes,
              π.toPrepartition.sum_biUnion_boxes]
      _ ≤ ∑ A ∈ π.boxes, ∑ B ∈ (p.restrict A).boxes, v B * (f (u A) - f (w A)) := by
            refine Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun B hB ↦ ?_
            have hA' : A ∈ π := hA; have hB' : B ∈ p.restrict A := hB
            rw [π.infPrepartition_tag_of_mem hA' hB']
            refine mul_le_mul_of_nonneg_left ?_ (hv B)
            have h1 : π.tag A ∈ S A := Finset.mem_insert_self _ _
            have h2 : B.upper ∈ S A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB)
            exact abs_sub_le_iff.mpr
              ⟨by linarith [hu_max A _ h1, hw_min A _ h2],
               by linarith [hu_max A _ h2, hw_min A _ h1]⟩
      _ = ∑ A ∈ π.boxes, v A * (f (u A) - f (w A)) :=
            Finset.sum_congr rfl fun A hA ↦ by
              rw [← Finset.sum_mul, v.sum_partition_boxes le_top (hp.restrict (π.le_of_mem hA))]
      _ ≤ δ := h_diff_le
  refine ⟨fun _ _ ↦ ⟨ρ / 2, half_pos hρ⟩, fun _ _ _ ↦ rfl,
    fun c₁ c₂ π₁ π₂ h₁ h₁p h₂ h₂p ↦ ?_⟩
  let q : Prepartition I := π₁.toPrepartition ⊓ π₂.toPrepartition
  let t₁ := (π₁.infPrepartition π₂.toPrepartition).tag
  let t₂ := (π₂.infPrepartition π₁.toPrepartition).tag
  have hB1 := h_retag π₁ h₁p π₂.toPrepartition h₂p h₁.isSubordinate (h₁.isHenstock rfl)
  have hB2 : ∑ B ∈ q.boxes, v B * |f (t₂ B) - f B.upper| ≤ δ := by
    rw [show q = π₂.toPrepartition ⊓ π₁.toPrepartition from inf_comm _ _]
    exact h_retag π₂ h₂p π₁.toPrepartition h₁p h₂.isSubordinate (h₂.isHenstock rfl)
  have hSumAbs : ∑ B ∈ q.boxes, v B * |f (t₁ B) - f (t₂ B)| ≤ 2 * δ := by
    have htri : ∑ B ∈ q.boxes, v B * |f (t₁ B) - f (t₂ B)| ≤
        ∑ B ∈ q.boxes, (v B * |f (t₁ B) - f B.upper| + v B * |f (t₂ B) - f B.upper|) :=
      Finset.sum_le_sum fun B _ ↦ by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hv B)
        simpa only [sub_sub_sub_cancel_right] using
          abs_sub (f (t₁ B) - f B.upper) (f (t₂ B) - f B.upper)
    rw [Finset.sum_add_distrib] at htri; linarith
  rw [dist_eq_norm, integralSum_sub_partitions _ _ h₁p h₂p]
  calc
    ‖∑ B ∈ q.boxes, (v.toSMul B (Φ (f (t₁ B))) - v.toSMul B (Φ (f (t₂ B))))‖
      ≤ ∑ B ∈ q.boxes, ‖v.toSMul B (Φ (f (t₁ B))) - v.toSMul B (Φ (f (t₂ B)))‖ := norm_sum_le _ _
    _ ≤ ∑ B ∈ q.boxes, v B * ((K : ℝ) * |f (t₁ B) - f (t₂ B)|) :=
        Finset.sum_le_sum fun B _ ↦ by
          rw [BoxAdditiveMap.toSMul_apply, BoxAdditiveMap.toSMul_apply, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (hv B)]
          exact mul_le_mul_of_nonneg_left (by
            simpa only [dist_eq_norm, Real.norm_eq_abs] using hΦ.dist_le_mul (f (t₁ B)) (f (t₂ B)))
            (hv B)
    _ = (K : ℝ) * ∑ B ∈ q.boxes, v B * |f (t₁ B) - f (t₂ B)| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by ring
    _ ≤ ((K : ℝ) + 1) * (2 * δ) := by
        have := mul_le_mul_of_nonneg_left hSumAbs K.coe_nonneg
        have hnn : 0 ≤ 2 * δ := by positivity
        nlinarith
    _ = ε := by dsimp only [δ]; field_simp [hK1.ne']

/-- Postcomposing a Riemann integrable function on `[a, b]` with any Lipschitz map `Φ : ℝ → ℝ`
preserves Riemann integrability on `[a, b]`. -/
theorem _root_.LipschitzWith.isRiemannIntegrableOn_comp {K : ℝ≥0} {Φ : ℝ → ℝ}
    (hΦ : LipschitzWith K Φ) {f : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b) :
    IsRiemannIntegrableOn (fun x ↦ Φ (f x)) a b :=
  fun hab ↦ integrable_riemann_comp_lipschitz hΦ (hf hab) (fun _ ↦ measureReal_nonneg)

/-- Pointwise absolute value preserves Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.abs {f : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b) :
    IsRiemannIntegrableOn (fun x ↦ |f x|) a b := by
  have hLip : LipschitzWith 1 (fun r : ℝ ↦ |r|) := by
    simpa only [Real.dist_eq, sub_zero] using LipschitzWith.dist_left (0 : ℝ)
  exact hLip.isRiemannIntegrableOn_comp hf

/-- Extract a finite partition `π₀` of `(a, b]` whose Darboux oscillation sum is at most `ε`. -/
private lemma exists_darboux_partition_osc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ π₀ : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox a b hab), π₀.IsPartition ∧
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) *
        (sSup (f '' Set.Icc (J.lower 0) (J.upper 0)) -
          sInf (f '' Set.Icc (J.lower 0) (J.upper 0))) ≤ ε := by
  classical
  obtain ⟨Y, hY⟩ := hf hab
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  obtain ⟨r, hr_cond, hr⟩ := hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ); have hδ : 0 < δ := (r 0 0).property
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hba : 0 < b - a := sub_pos.mpr hab
  set η : ℝ := ε / (4 * (b - a)); have hη : 0 < η := div_pos hε (by positivity)
  let m (J : Box (Fin 1)) : ℝ := sInf (f '' Set.Icc (J.lower 0) (J.upper 0))
  let M (J : Box (Fin 1)) : ℝ := sSup (f '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : Box (Fin 1)) : (f '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_pick_hi (J : Box (Fin 1)) : ∃ u ∈ Box.Icc J, J ∈ π₀ → M J - η < f (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_pick_lo (J : Box (Fin 1)) : ∃ v ∈ Box.Icc J, J ∈ π₀ → f (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_pick_hi; choose v hv_Icc hv_lt using h_pick_lo
  let πHi := retagPartition π₀ u fun J _ ↦ hu_Icc J
  let πLo := retagPartition π₀ v fun J _ ↦ hv_Icc J
  have hVolJ (J : Box (Fin 1)) :
      (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = J.upper 0 - J.lower 0 := by
    rw [measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = b - a := by
    calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
          Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hπ₀p.iUnion_eq]
      _ = b - a := by rw [hVolJ I]; simp [I]
  have hDist : integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi -
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo ≤ ε / 2 := by
    have h1 := hr 0 πHi (retagPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have h2 := hr 0 πLo (retagPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have htri := dist_triangle_right (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi)
      (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi -
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo)]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) =
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi -
        integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo := by
    simp only [integralSum, πHi, πLo, retagPartition, BoxAdditiveMap.volume,
      BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ; simp only [hVolJ J, ite_eq_left hmem]
  refine ⟨π₀, hπ₀p, ?_⟩
  calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
      ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0) + 2 * η) :=
        Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
          (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
    _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) +
          (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ε / 2 + (b - a) * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
    _ = ε := by dsimp only [η]; field_simp [hba.ne']; ring

/-- **Darboux step-function sandwich**: for every Riemann integrable function `f` on `[a, b]`
(`a < b`) and every `ε > 0`, there exist Borel-measurable, bounded, interval-integrable step
functions `sLo sHi : ℝ → ℝ` bracketing `f` pointwise on `Set.Ioc a b` whose interval integral
difference is at most `ε`. -/
theorem IsRiemannIntegrableOn.exists_step_sandwich {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ sLo sHi : ℝ → ℝ, Measurable sLo ∧ Measurable sHi ∧
      IntervalIntegrable sLo volume a b ∧ IntervalIntegrable sHi volume a b ∧
      (∀ x ∈ Set.Ioc a b, sLo x ≤ f x ∧ f x ≤ sHi x) ∧
      (∃ B ≥ 0, ∀ x, |sLo x| ≤ B ∧ |sHi x| ≤ B) ∧
      ∫ x in a..b, (sHi x - sLo x) ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound_Icc hab
  obtain ⟨π₀, hπ₀p, hSumOsc⟩ := exists_darboux_partition_osc hab hf hε
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  let m (J : Box (Fin 1)) : ℝ := sInf (f '' Set.Icc (J.lower 0) (J.upper 0))
  let M (J : Box (Fin 1)) : ℝ := sSup (f '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : Box (Fin 1)) : (f '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have hJ_memIcc (J : Box (Fin 1)) (hJ : J ∈ π₀) {x : ℝ}
      (hx : x ∈ Set.Icc (J.lower 0) (J.upper 0)) : x ∈ Set.Icc a b :=
    TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ)
      ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩)
  have hJ_bddAbove (J : Box (Fin 1)) (hJ : J ∈ π₀) :
      BddAbove (f '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hC x (hJ_memIcc J hJ hx))⟩
  have hJ_bddBelow (J : Box (Fin 1)) (hJ : J ∈ π₀) :
      BddBelow (f '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨-C, by rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x (hJ_memIcc J hJ hx)]⟩
  let sLo : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) x
  let sHi : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J) x
  have hIntIndGlob (J : Box (Fin 1)) (c : ℝ) :
      Integrable (Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c)) volume := by
    have hfin : volume (Set.Ioc (J.lower 0) (J.upper 0)) < ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (C := c) (hs := hfin.ne)).integrable_indicator measurableSet_Ioc
  have hDisjVal {x : ℝ} (hx : x ∈ Set.Ioc a b) :
      ∃ J₀ ∈ π₀.boxes, x ∈ Set.Ioc (J₀.lower 0) (J₀.upper 0) ∧ sLo x = m J₀ ∧ sHi x = M J₀ := by
    have hxI : (fun _ : Fin 1 ↦ x) ∈ (I : Set (Fin 1 → ℝ)) :=
      TauCeti.BoxIntegral.mem_intervalBox.mpr hx
    rw [← hπ₀p.iUnion_eq, Prepartition.mem_iUnion] at hxI
    obtain ⟨J₀, hJ₀, hxJ₀⟩ := hxI
    have hdisj (J : Box (Fin 1)) (hJ : J ∈ π₀.boxes) (hne : J ≠ J₀) :
        x ∉ Set.Ioc (J.lower 0) (J.upper 0) := fun hxJ ↦
      Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ hJ₀ hne) (fun i ↦ Fin.eq_zero i ▸ hxJ) hxJ₀
    refine ⟨J₀, hJ₀, hxJ₀ 0, ?_, ?_⟩
    · dsimp only [sLo]
      rw [Finset.sum_eq_single J₀ (fun J hJ hne ↦ Set.indicator_of_notMem (hdisj J hJ hne) _)
        (fun h ↦ absurd hJ₀ h)]
      exact Set.indicator_of_mem (hxJ₀ 0) _
    · dsimp only [sHi]
      rw [Finset.sum_eq_single J₀ (fun J hJ hne ↦ Set.indicator_of_notMem (hdisj J hJ hne) _)
        (fun h ↦ absurd hJ₀ h)]
      exact Set.indicator_of_mem (hxJ₀ 0) _
  have hBdd : ∀ x : ℝ, |sLo x| ≤ C ∧ |sHi x| ≤ C := fun x ↦ by
    by_cases hx : x ∈ Set.Ioc a b
    · obtain ⟨J₀, hJ₀, hxJ₀, hLo, hHi⟩ := hDisjVal hx; rw [hLo, hHi]
      have hmem : J₀ ∈ π₀ := hJ₀
      have hMle : M J₀ ≤ C := csSup_le (hJ_ne J₀) (by
        rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hC y (hJ_memIcc J₀ hmem hy)))
      have hmge : -C ≤ m J₀ := le_csInf (hJ_ne J₀) (by
        rintro _ ⟨y, hy, rfl⟩; linarith [neg_abs_le (f y), hC y (hJ_memIcc J₀ hmem hy)])
      have hmleM : m J₀ ≤ M J₀ :=
        (csInf_le (hJ_bddBelow J₀ hmem) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩).trans
          (le_csSup (hJ_bddAbove J₀ hmem) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩)
      exact ⟨abs_le.mpr ⟨hmge, hmleM.trans hMle⟩, abs_le.mpr ⟨hmge.trans hmleM, hMle⟩⟩
    · have hzero (J : Box (Fin 1)) (hJ : J ∈ π₀.boxes) : x ∉ Set.Ioc (J.lower 0) (J.upper 0) :=
        fun hxJ ↦ hx (TauCeti.BoxIntegral.mem_intervalBox.mp
          (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ hxJ)))
      have h0Lo : sLo x = 0 := Finset.sum_eq_zero fun J hJ ↦ Set.indicator_of_notMem (hzero J hJ) _
      have h0Hi : sHi x = 0 := Finset.sum_eq_zero fun J hJ ↦ Set.indicator_of_notMem (hzero J hJ) _
      rw [h0Lo, h0Hi, abs_zero]; exact ⟨hC0, hC0⟩
  refine ⟨sLo, sHi,
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc,
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc,
    (integrable_finsetSum π₀.boxes fun J _ ↦ hIntIndGlob J (m J)).intervalIntegrable,
    (integrable_finsetSum π₀.boxes fun J _ ↦ hIntIndGlob J (M J)).intervalIntegrable,
    fun x hx ↦ ?_, ⟨C, hC0, hBdd⟩, ?_⟩
  · obtain ⟨J₀, hJ₀, hxJ₀, hLo, hHi⟩ := hDisjVal hx; rw [hLo, hHi]
    exact ⟨csInf_le (hJ_bddBelow J₀ hJ₀) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩,
      le_csSup (hJ_bddAbove J₀ hJ₀) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩⟩
  · have hSubEq : (fun x ↦ sHi x - sLo x) = fun x ↦ ∑ J ∈ π₀.boxes,
        Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J - m J) x := by
      ext x; simp only [sHi, sLo, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun J _ ↦ by
        by_cases hxJ : x ∈ Set.Ioc (J.lower 0) (J.upper 0) <;> simp [hxJ]
    rw [hSubEq, intervalIntegral.integral_of_le hab.le,
      integral_finsetSum π₀.boxes fun J _ ↦ (hIntIndGlob J (M J - m J)).integrableOn]
    have hTerm (J : Box (Fin 1)) (hJ : J ∈ π₀.boxes) :
        ∫ x in Set.Ioc a b,
            Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J - m J) x =
          (J.upper 0 - J.lower 0) * (M J - m J) := by
      have hsub : Set.Ioc (J.lower 0) (J.upper 0) ⊆ Set.Ioc a b := fun x hx ↦
        TauCeti.BoxIntegral.mem_intervalBox.mp (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ hx))
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
    rw [Finset.sum_congr rfl hTerm]; exact hSumOsc

/-- Every Riemann integrable function on `[a, b]` (`a < b`) is almost-everywhere strongly
measurable on `Set.Ioc a b` with respect to Lebesgue measure. -/
theorem IsRiemannIntegrableOn.aestronglyMeasurable_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) := by
  choose sLo sHi hMeasLo hMeasHi hIntLo hIntHi hBracket hBdd hDiff using
    fun n : ℕ ↦ hf.exists_step_sandwich hab (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  let U : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, sHi n x
  let L : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, sLo n x
  have hBddLo (x : ℝ) (hx : x ∈ Set.Ioc a b) : BddBelow (Set.range fun n : ℕ ↦ sHi n x) :=
    ⟨f x, by rintro _ ⟨n, rfl⟩; exact (hBracket n x hx).2⟩
  have hBddHi (x : ℝ) (hx : x ∈ Set.Ioc a b) : BddAbove (Set.range fun n : ℕ ↦ sLo n x) :=
    ⟨f x, by rintro _ ⟨n, rfl⟩; exact (hBracket n x hx).1⟩
  have hLU (x : ℝ) (hx : x ∈ Set.Ioc a b) : L x ≤ f x ∧ f x ≤ U x :=
    ⟨ciSup_le fun n ↦ (hBracket n x hx).1, le_ciInf fun n ↦ (hBracket n x hx).2⟩
  have hfin : volume (Set.Ioc a b) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  obtain ⟨B0, _, hB0⟩ := hBdd 0
  have hIntUL : IntegrableOn (fun x ↦ U x - L x) (Set.Ioc a b) volume := by
    refine Integrable.of_bound ((Measurable.iInf hMeasHi).sub
      (Measurable.iSup hMeasLo)).aestronglyMeasurable (2 * B0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hUle : U x ≤ B0 := (ciInf_le (hBddLo x hx) 0).trans ((le_abs_self _).trans (hB0 x).2)
    have hLge : -B0 ≤ L x :=
      (by linarith [neg_abs_le (sLo 0 x), (hB0 x).1] : -B0 ≤ sLo 0 x).trans
        (le_ciSup (hBddHi x hx) 0)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((hLU x hx).1.trans (hLU x hx).2))]; linarith
  have hIntZero : ∫ x in Set.Ioc a b, (U x - L x) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (setIntegral_nonneg measurableSet_Ioc fun x hx ↦
        sub_nonneg.mpr ((hLU x hx).1.trans (hLU x hx).2))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h_le_n : ∫ x in Set.Ioc a b, (U x - L x) ≤ ∫ x in Set.Ioc a b, (sHi n x - sLo n x) :=
      setIntegral_mono_on hIntUL ((hIntHi n).sub (hIntLo n)).1 measurableSet_Ioc fun x hx ↦
        sub_le_sub (ciInf_le (hBddLo x hx) n) (le_ciSup (hBddHi x hx) n)
    have hDiff' : ∫ x in Set.Ioc a b, (sHi n x - sLo n x) ≤ 1 / ((n : ℝ) + 1) := by
      simpa only [intervalIntegral.integral_of_le hab.le] using hDiff n
    linarith [h_le_n.trans hDiff', hn]
  have hae_sub : (fun x ↦ U x - L x) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hIntUL).mp hIntZero
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr ((hLU x hx).1.trans (hLU x hx).2)
  have hae_eq : L =ᵐ[volume.restrict (Set.Ioc a b)] f := by
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioc] with x hx0 hx
    linarith [sub_eq_zero.mp hx0, (hLU x hx).1, (hLU x hx).2]
  exact (Measurable.iSup hMeasLo).aestronglyMeasurable.congr hae_eq

/-- Every Riemann integrable function on `[a, b]` is Lebesgue integrable on `Set.Ioc a b`. -/
theorem IsRiemannIntegrableOn.integrableOn_Ioc {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsRiemannIntegrableOn f a b) : IntegrableOn f (Set.Ioc a b) volume := by
  by_cases hab : a < b
  · obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc hab
    have hfin : volume (Set.Ioc a b) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine Integrable.of_bound (hf.aestronglyMeasurable_Ioc hab) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]; exact hC x (Set.Ioc_subset_Icc_self hx)
  · simp [Set.Ioc_eq_empty_of_le (not_lt.mp hab)]

/-- Every Riemann integrable function on `[a, b]` with `a ≤ b` is Lebesgue interval integrable on
`a..b`. -/
theorem IsRiemannIntegrableOn.intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsRiemannIntegrableOn f a b) : IntervalIntegrable f volume a b :=
  ⟨hf.integrableOn_Ioc, by simp [Set.Ioc_eq_empty_of_le hab]⟩

/-- For any Riemann integrable function `f` on `[a, b]` (`a < b`), its Riemann box integral equals
its Lebesgue interval integral `∫ x in a..b, f x`. -/
theorem IsRiemannIntegrableOn.boxIntegral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) :
    BoxIntegral.integral (TauCeti.BoxIntegral.intervalBox a b hab) IntegrationParams.Riemann
        (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume =
      ∫ x in a..b, f x :=
  ((hf hab).hasIntegral.mono IntegrationParams.henstock_le_riemann).unique
    ((hf.intervalIntegrable hab.le).hasBoxIntegral hab IntegrationParams.Henstock rfl)

/-! #### Sufficient criteria for Riemann integrability on finite intervals -/

/-- Every function continuous on `Set.Icc a b` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IsRiemannIntegrableOn f a b := fun _ ↦
  BoxIntegral.integrable_of_continuousOn IntegrationParams.Riemann
    (hf.comp (continuous_apply 0).continuousOn fun _ hx ↦
      TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx) volume

/-- Every bounded function on `Set.Icc a b` that is Lebesgue almost everywhere continuous on `ℝ` is
Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_of_bdd_ae_continuousAt {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ C) (hc : ∀ᵐ x ∂volume, ContinuousAt f x) :
    IsRiemannIntegrableOn f a b := fun hab ↦ by
  obtain ⟨C, hC⟩ := hb
  have hb' : ∃ C : ℝ, ∀ x ∈ Box.Icc (TauCeti.BoxIntegral.intervalBox a b hab), ‖f (x 0)‖ ≤ C :=
    ⟨C, fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hC (x 0) (TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx)⟩
  have hc' : ∀ᵐ x : Fin 1 → ℝ ∂volume, ContinuousAt (fun y : Fin 1 → ℝ ↦ f (y 0)) x := by
    filter_upwards [(volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).quasiMeasurePreserving.ae hc]
      with x hx
    exact hx.comp (continuous_apply 0).continuousAt
  exact BoxIntegral.integrable_of_bounded_and_ae_continuous IntegrationParams.Riemann hb' volume hc'

/-- Every bounded function on `Set.Icc a b` with at most countably many discontinuities is Riemann
integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_of_bdd_countable_not_continuousAt {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ C)
    (hc : {x : ℝ | ¬ ContinuousAt f x}.Countable) : IsRiemannIntegrableOn f a b := by
  refine isRiemannIntegrableOn_of_bdd_ae_continuousAt hb ?_
  rw [ae_iff]; simpa only [not_not] using hc.measure_zero volume

/-- Every monotone function on `Set.Icc a b` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Set.Icc a b)) : IsRiemannIntegrableOn f a b := by
  by_cases hab : a < b
  · let g : ℝ → ℝ := fun x ↦ f (max a (min b x))
    have hg_mono : Monotone g := fun _ _ hxy ↦
      hf ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
        ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
        (max_le_max_left a (min_le_min_left b hxy))
    have hg_eq : ∀ x ∈ Set.Icc a b, g x = f x := fun x hx ↦ by
      dsimp only [g]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hg_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ C := by
      refine ⟨max |f a| |f b|, fun x hx ↦ ?_⟩
      rw [hg_eq x hx]
      exact abs_le.mpr
        ⟨by linarith [hf ⟨le_rfl, hab.le⟩ hx hx.1, neg_abs_le (f a), le_max_left |f a| |f b|],
         (hf hx ⟨hab.le, le_rfl⟩ hx.2).trans ((le_abs_self _).trans (le_max_right |f a| |f b|))⟩
    exact (isRiemannIntegrableOn_of_bdd_countable_not_continuousAt hg_bdd
      hg_mono.countable_not_continuousAt).congr hg_eq
  · exact isRiemannIntegrableOn_of_le f (not_lt.mp hab)

/-- Every antitone function on `Set.Icc a b` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : AntitoneOn f (Set.Icc a b)) : IsRiemannIntegrableOn f a b := by
  have hneg : MonotoneOn (fun x ↦ -f x) (Set.Icc a b) :=
    fun _ hx _ hy hxy ↦ neg_le_neg (hf hx hy hxy)
  simpa only [neg_neg] using (isRiemannIntegrableOn_of_monotoneOn hneg).neg

/-- If `s ⊆ ℝ` has Lebesgue-null topological frontier and `g : ℝ → ℝ` is bounded on `Set.Icc a b`
and almost everywhere continuous, then `s.indicator g` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_indicator_of_measure_frontier_zero {s : Set ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hs : volume (frontier s) = 0) (hb : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ C)
    (hc : ∀ᵐ x ∂volume, ContinuousAt g x) : IsRiemannIntegrableOn (s.indicator g) a b := by
  obtain ⟨C, hC⟩ := hb
  refine isRiemannIntegrableOn_of_bdd_ae_continuousAt ⟨max C 0, fun x hx ↦ ?_⟩ ?_
  · by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]; exact (hC x hx).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hxs, abs_zero]; exact le_max_right _ _
  · have hnotfr : ∀ᵐ x ∂volume, x ∉ frontier s := by rw [ae_iff]; simp only [not_not]; exact hs
    filter_upwards [hc, hnotfr] with x hgx hxfr
    by_cases hxs : x ∈ interior s
    · have hev : s.indicator g =ᶠ[𝓝 x] g :=
        Filter.eventually_of_mem (isOpen_interior.mem_nhds hxs) fun y hy ↦
          Set.indicator_of_mem (interior_subset hy) g
      exact hgx.congr hev.symm
    · have hnotcl : x ∉ closure s := fun hcl ↦ hxfr ⟨hcl, hxs⟩
      have hev : s.indicator g =ᶠ[𝓝 x] (0 : ℝ → ℝ) :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnotcl) fun y hy ↦
          Set.indicator_of_notMem (fun hys ↦ hy (subset_closure hys)) g
      exact continuousAt_const.congr hev.symm

/-- The indicator of any half-open interval `Set.Ico c d` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_indicator_Ico (c d a b : ℝ) :
    IsRiemannIntegrableOn (Set.indicator (Set.Ico c d) (fun _ ↦ (1 : ℝ))) a b := by
  by_cases hcd : c < d
  · have hfr : volume (frontier (Set.Ico c d)) = 0 := by
      rw [frontier_Ico hcd]
      exact (Set.toFinite ({c, d} : Set ℝ)).countable.measure_zero volume
    exact isRiemannIntegrableOn_indicator_of_measure_frontier_zero hfr
      ⟨1, fun _ _ ↦ by norm_num⟩ (Eventually.of_forall fun _ ↦ continuousAt_const)
  · rw [Set.Ico_eq_empty hcd, Set.indicator_empty]
    exact isRiemannIntegrableOn_zero a b

end RiemannIntegrable

/-! ### Unit-interval suprema and pure lattice summability -/

section UnitIntervalSup

/-- The supremum of `|f|` on the half-open unit interval `(k, k + 1]` for an integer `k : ℤ`. -/
def unitIntervalSup (f : ℝ → ℝ) (k : ℤ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))

/-- Unfolded definition of `unitIntervalSup`. -/
theorem unitIntervalSup_def (f : ℝ → ℝ) (k : ℤ) :
    unitIntervalSup f k = sSup ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := rfl

/-- `unitIntervalSup f k` is always nonnegative. -/
theorem unitIntervalSup_nonneg (f : ℝ → ℝ) (k : ℤ) : 0 ≤ unitIntervalSup f k :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (f x))

/-- Pointwise bound `|f x| ≤ unitIntervalSup f k` on `(k, k + 1]` under boundedness above. -/
theorem abs_le_unitIntervalSup {f : ℝ → ℝ} {k : ℤ}
    (hb : BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))) {x : ℝ}
    (hx : x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) : |f x| ≤ unitIntervalSup f k :=
  le_csSup hb ⟨x, hx, rfl⟩

/-- Upper bound for `unitIntervalSup f k` from a uniform pointwise bound on `(k, k + 1]`. -/
theorem unitIntervalSup_le {f : ℝ → ℝ} {k : ℤ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1), |f x| ≤ M) : unitIntervalSup f k ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hM

@[simp, grind =]
theorem unitIntervalSup_zero (k : ℤ) : unitIntervalSup (0 : ℝ → ℝ) k = 0 :=
  le_antisymm (unitIntervalSup_le le_rfl fun _ _ ↦ by simp) (unitIntervalSup_nonneg _ k)

@[simp]
theorem unitIntervalSup_neg (f : ℝ → ℝ) (k : ℤ) :
    unitIntervalSup (fun x ↦ -f x) k = unitIntervalSup f k := by
  simp only [unitIntervalSup_def, abs_neg]

@[simp]
theorem unitIntervalSup_abs (f : ℝ → ℝ) (k : ℤ) :
    unitIntervalSup (fun x ↦ |f x|) k = unitIntervalSup f k := by
  simp only [unitIntervalSup_def, abs_abs]

/-- Homogeneity of `unitIntervalSup` under scalar multiplication, assuming local boundedness. -/
theorem unitIntervalSup_smul (c : ℝ) {f : ℝ → ℝ} {k : ℤ}
    (hb : BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))) :
    unitIntervalSup (fun x ↦ c * f x) k = |c| * unitIntervalSup f k := by
  refine le_antisymm ?_ ?_
  · refine unitIntervalSup_le (mul_nonneg (abs_nonneg c) (unitIntervalSup_nonneg f k)) fun x hx ↦ ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_unitIntervalSup hb hx) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, unitIntervalSup_nonneg]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine unitIntervalSup_le (div_nonneg (unitIntervalSup_nonneg _ k) hcpos.le) fun x hx ↦ ?_
      rw [le_div_iff₀' hcpos, ← abs_mul]
      obtain ⟨M, hM⟩ := hb
      have hb' : BddAbove ((fun y ↦ |c * f y|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1)) :=
        ⟨|c| * max M 0, by
          rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)) hcpos.le⟩
      exact abs_le_unitIntervalSup hb' hx

/-- Subadditivity of `unitIntervalSup`, assuming local boundedness of both summands. -/
theorem unitIntervalSup_add_le {f g : ℝ → ℝ} {k : ℤ}
    (hbf : BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1)))
    (hbg : BddAbove ((fun x ↦ |g x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))) :
    unitIntervalSup (fun x ↦ f x + g x) k ≤ unitIntervalSup f k + unitIntervalSup g k :=
  unitIntervalSup_le (add_nonneg (unitIntervalSup_nonneg f k) (unitIntervalSup_nonneg g k))
    fun _ hx ↦ (abs_add_le _ _).trans
      (add_le_add (abs_le_unitIntervalSup hbf hx) (abs_le_unitIntervalSup hbg hx))

/-- Pure lattice-summability predicate: `|f|` is bounded above on every half-open unit interval
`(k, k + 1]` (`k : ℤ`) and `∑' k : ℤ, unitIntervalSup f k` converges. No Riemann integrability is
assumed, making this the natural hypothesis for discrete lattice renewal theorems. -/
def SummableUnitIntervalSup (f : ℝ → ℝ) : Prop :=
  (∀ k : ℤ, BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))) ∧
    Summable (unitIntervalSup f)

@[simp, grind =]
theorem summableUnitIntervalSup_iff {f : ℝ → ℝ} :
    SummableUnitIntervalSup f ↔
      (∀ k : ℤ, BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))) ∧
        Summable (unitIntervalSup f) := Iff.rfl

private lemma mem_Ioc_ceil_sub_one (y : ℝ) :
    y ∈ Set.Ioc ((⌈y⌉ - 1 : ℤ) : ℝ) (((⌈y⌉ - 1 : ℤ) : ℝ) + 1) := by
  push_cast; exact ⟨by linarith [Int.ceil_lt_add_one y], by linarith [Int.le_ceil y]⟩

/-- Local boundedness on `(k, k + 1]` from `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.bddAbove_Ioc {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    (k : ℤ) : BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := hf.1 k

/-- Summability of `unitIntervalSup f` from `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.summable {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f) :
    Summable (unitIntervalSup f) := hf.2

/-- Pointwise bound by `unitIntervalSup` from `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.abs_le_unitIntervalSup {f : ℝ → ℝ}
    (hf : SummableUnitIntervalSup f) {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) : |f x| ≤ unitIntervalSup f k :=
  MeasureTheory.abs_le_unitIntervalSup (hf.bddAbove_Ioc k) hx

/-- Global pointwise bound `|f x| ≤ ∑' k : ℤ, unitIntervalSup f k`. -/
theorem SummableUnitIntervalSup.abs_le_tsum {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    (x : ℝ) : |f x| ≤ ∑' k : ℤ, unitIntervalSup f k :=
  (hf.abs_le_unitIntervalSup (mem_Ioc_ceil_sub_one x)).trans
    (hf.summable.le_tsum (⌈x⌉ - 1) fun k _ ↦ unitIntervalSup_nonneg f k)

/-- Every function with `SummableUnitIntervalSup` is globally bounded on `ℝ`. -/
theorem SummableUnitIntervalSup.exists_bound {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f) :
    ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M :=
  ⟨∑' k : ℤ, unitIntervalSup f k, tsum_nonneg fun k ↦ unitIntervalSup_nonneg f k, hf.abs_le_tsum⟩

/-- The zero function satisfies `SummableUnitIntervalSup`. -/
theorem summableUnitIntervalSup_zero : SummableUnitIntervalSup (0 : ℝ → ℝ) :=
  ⟨fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    by rw [show unitIntervalSup (0 : ℝ → ℝ) = 0 from funext unitIntervalSup_zero]
       exact summable_zero⟩

/-- Negation preserves `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.neg {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f) :
    SummableUnitIntervalSup (fun x ↦ -f x) :=
  ⟨fun k ↦ by simpa only [abs_neg] using hf.1 k,
    by rw [show unitIntervalSup (fun x ↦ -f x) = unitIntervalSup f from
         funext (unitIntervalSup_neg f)]; exact hf.2⟩

/-- Absolute value preserves `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.abs {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f) :
    SummableUnitIntervalSup (fun x ↦ |f x|) :=
  ⟨fun k ↦ by simpa only [abs_abs] using hf.1 k,
    by rw [show unitIntervalSup (fun x ↦ |f x|) = unitIntervalSup f from
         funext (unitIntervalSup_abs f)]; exact hf.2⟩

/-- Scalar multiplication preserves `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.smul (c : ℝ) {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f) :
    SummableUnitIntervalSup (fun x ↦ c * f x) :=
  ⟨fun k ↦ ⟨|c| * unitIntervalSup f k, by
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf.abs_le_unitIntervalSup hx) (abs_nonneg c)⟩,
    by rw [show unitIntervalSup (fun x ↦ c * f x) = fun k ↦ |c| * unitIntervalSup f k from
         funext fun k ↦ unitIntervalSup_smul c (hf.1 k)]
       exact hf.2.mul_left |c|⟩

/-- Pointwise addition preserves `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.add {f g : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    (hg : SummableUnitIntervalSup g) : SummableUnitIntervalSup (fun x ↦ f x + g x) :=
  ⟨fun k ↦ ⟨unitIntervalSup f k + unitIntervalSup g k, by
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_add_le _ _).trans
        (add_le_add (hf.abs_le_unitIntervalSup hx) (hg.abs_le_unitIntervalSup hx))⟩,
    Summable.of_nonneg_of_le (fun k ↦ unitIntervalSup_nonneg _ k)
      (fun k ↦ unitIntervalSup_add_le (hf.1 k) (hg.1 k)) (hf.2.add hg.2)⟩

/-- Pointwise subtraction preserves `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.sub {f g : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    (hg : SummableUnitIntervalSup g) : SummableUnitIntervalSup (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Domination preserves `SummableUnitIntervalSup`. -/
theorem SummableUnitIntervalSup.mono {f g : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    (h : ∀ x : ℝ, |g x| ≤ |f x|) : SummableUnitIntervalSup g :=
  ⟨fun k ↦ ⟨unitIntervalSup f k, by
      rintro _ ⟨x, hx, rfl⟩; exact (h x).trans (hf.abs_le_unitIntervalSup hx)⟩,
    Summable.of_nonneg_of_le (fun k ↦ unitIntervalSup_nonneg g k)
      (fun k ↦ unitIntervalSup_le (unitIntervalSup_nonneg f k) fun x hx ↦
        (h x).trans (hf.abs_le_unitIntervalSup hx)) hf.2⟩

/-- Translation invariance of `SummableUnitIntervalSup` under arbitrary real shifts. -/
theorem SummableUnitIntervalSup.comp_add_right {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    (c : ℝ) : SummableUnitIntervalSup (fun x ↦ f (x + c)) := by
  have hle (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) :
      |f (x + c)| ≤ unitIntervalSup f (k + ⌊c⌋) + unitIntervalSup f (k + ⌊c⌋ + 1) := by
    have hfl := Int.floor_le c; have hfl1 := Int.lt_floor_add_one c
    by_cases hxc : x + c ≤ ((k + ⌊c⌋ : ℤ) : ℝ) + 1
    · have hmem : x + c ∈ Set.Ioc ((k + ⌊c⌋ : ℤ) : ℝ) (((k + ⌊c⌋ : ℤ) : ℝ) + 1) := by
        push_cast at hxc ⊢; exact ⟨by linarith [hx.1], hxc⟩
      exact (hf.abs_le_unitIntervalSup hmem).trans
        (le_add_of_nonneg_right (unitIntervalSup_nonneg f _))
    · have hmem : x + c ∈ Set.Ioc ((k + ⌊c⌋ + 1 : ℤ) : ℝ) (((k + ⌊c⌋ + 1 : ℤ) : ℝ) + 1) := by
        push_cast at hxc ⊢; exact ⟨by linarith, by linarith [hx.2]⟩
      exact (hf.abs_le_unitIntervalSup hmem).trans
        (le_add_of_nonneg_left (unitIntervalSup_nonneg f _))
  refine ⟨fun k ↦ ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hle k hx⟩, ?_⟩
  exact Summable.of_nonneg_of_le (fun k ↦ unitIntervalSup_nonneg _ k)
    (fun k ↦ unitIntervalSup_le
      (add_nonneg (unitIntervalSup_nonneg f _) (unitIntervalSup_nonneg f _)) (fun _ hx ↦ hle k hx))
    ((hf.2.comp_injective (add_left_injective ⌊c⌋)).add
      (hf.2.comp_injective fun _ _ h ↦ by omega))

/-- Any function bounded on `Set.Icc a b` and vanishing outside it satisfies
`SummableUnitIntervalSup`. -/
theorem summableUnitIntervalSup_of_bdd_support_Icc {f : ℝ → ℝ} {a b C : ℝ}
    (hb : ∀ x ∈ Set.Icc a b, |f x| ≤ C) (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    SummableUnitIntervalSup f := by
  refine ⟨fun _ ↦ ⟨max C 0, by
      rintro _ ⟨x, _, rfl⟩
      by_cases hx : x ∈ Set.Icc a b
      · exact (hb x hx).trans (le_max_left _ _)
      · dsimp only; rw [hsupp x hx, abs_zero]; exact le_max_right _ _⟩, ?_⟩
  refine summable_of_ne_finset_zero (s := Finset.Icc (⌊a⌋ - 1) ⌈b⌉) fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  refine le_antisymm (unitIntervalSup_le le_rfl fun x hx ↦ ?_) (unitIntervalSup_nonneg f k)
  have hxnot : x ∉ Set.Icc a b := fun ⟨hax, hxb⟩ ↦ by
    rcases hk with hlt | hgt
    · have hk_le : (k : ℝ) + 1 ≤ (⌊a⌋ : ℝ) - 1 := by exact_mod_cast (show k + 1 ≤ ⌊a⌋ - 1 by omega)
      linarith [Int.floor_le a, hx.2]
    · have hk_ge : (⌈b⌉ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌈b⌉ + 1 ≤ k by omega)
      linarith [Int.le_ceil b, hx.1]
  rw [hsupp x hxnot, abs_zero]

/-- Any function vanishing on `(-∞, t₀)` with exponential decay `|f t| ≤ C * exp (-d * t)` (`d > 0`)
on `[t₀, ∞)` satisfies `SummableUnitIntervalSup`. -/
theorem summableUnitIntervalSup_of_exp_decay {f : ℝ → ℝ} {t₀ C d : ℝ} (hd : 0 < d)
    (hvan : ∀ t < t₀, f t = 0) (hdec : ∀ t ≥ t₀, |f t| ≤ C * Real.exp (-d * t)) :
    SummableUnitIntervalSup f := by
  let k₀ : ℤ := ⌊t₀⌋ - 1
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right C 0
  have hbound (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) :
      |f x| ≤ if k < k₀ then 0 else B * Real.exp (-d * (k : ℝ)) := by
    split_ifs with hk
    · have hk_le : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk)
      have hk0 : (k₀ : ℝ) = (⌊t₀⌋ : ℝ) - 1 := by simp [k₀]
      rw [hvan x (by linarith [Int.floor_le t₀, hx.2]), abs_zero]
    · by_cases hxt0 : x < t₀
      · rw [hvan x hxt0, abs_zero]; exact mul_nonneg hB (Real.exp_pos _).le
      · push Not at hxt0
        exact ((hdec x hxt0).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1])) hB)
  refine ⟨fun k ↦ ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hbound k hx⟩, ?_⟩
  have hshift : Summable (fun n : ℕ ↦ B * Real.exp (-d * ((k₀ + (n : ℤ) : ℤ) : ℝ))) := by
    have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-d)).le
      (Real.exp_lt_one_iff.mpr (by linarith))
    have hEq : (fun n : ℕ ↦ B * Real.exp (-d * ((k₀ + (n : ℤ) : ℤ) : ℝ))) =
        fun n : ℕ ↦ (B * Real.exp (-d * (k₀ : ℝ))) * (Real.exp (-d)) ^ n := by
      ext n; rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    rw [hEq]; exact hgeom.mul_left _
  have hcomp : Summable (fun m : ℤ ↦ if m < 0 then 0 else B * Real.exp (-d * ((k₀ + m : ℤ) : ℝ))) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Nat.cast_nonneg, not_lt.mpr, ↓reduceIte] using hshift,
       summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
         have hne : n ≠ 0 := Finset.notMem_singleton.mp hn
         exact ite_eq_left (by omega)⟩
  have hsum_maj : Summable (fun k : ℤ ↦ if k < k₀ then 0 else B * Real.exp (-d * (k : ℝ))) := by
    have hEq' : (fun k : ℤ ↦ if k < k₀ then 0 else B * Real.exp (-d * (k : ℝ))) =
        fun k : ℤ ↦ if k - k₀ < 0 then 0 else B * Real.exp (-d * ((k₀ + (k - k₀) : ℤ) : ℝ)) := by
      ext k
      by_cases hk : k < k₀
      · rw [ite_eq_left hk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk, ite_eq_right (by omega), add_sub_cancel]
    rw [hEq']; exact hcomp.comp_injective fun _ _ h ↦ by omega
  refine Summable.of_nonneg_of_le (fun k ↦ unitIntervalSup_nonneg f k) (fun k ↦ ?_) hsum_maj
  refine unitIntervalSup_le ?_ (fun _ hx ↦ hbound k hx)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hB (Real.exp_pos _).le

end UnitIntervalSup

/-! ### Periodic lattice sums for all periods `T > 0` -/

section PeriodicLatticeSum

/-- The `T`-periodic lattice sum `∑' k : ℤ, f (x + k * T)` of a function `f : ℝ → ℝ`. -/
def periodicLatticeSum (f : ℝ → ℝ) (T : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, f (x + (k : ℝ) * T)

/-- Unfolded definition of `periodicLatticeSum`. -/
theorem periodicLatticeSum_def (f : ℝ → ℝ) (T : ℝ) (x : ℝ) :
    periodicLatticeSum f T x = ∑' k : ℤ, f (x + (k : ℝ) * T) := rfl

/-- `periodicLatticeSum f T` is unconditionally `T`-periodic for every `f : ℝ → ℝ` and `T : ℝ`. -/
theorem periodicLatticeSum_periodic (f : ℝ → ℝ) (T : ℝ) :
    Function.Periodic (periodicLatticeSum f T) T := fun x ↦ by
  rw [periodicLatticeSum_def, periodicLatticeSum_def]
  have hEq : (fun k : ℤ ↦ f (x + T + (k : ℝ) * T)) =
      fun k : ℤ ↦ f (x + ((k + 1 : ℤ) : ℝ) * T) := by ext k; push_cast; ring_nf
  rw [hEq]; exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ f (x + (k : ℝ) * T))

/-- Integer-multiple shift invariance of `periodicLatticeSum f T`. -/
theorem periodicLatticeSum_add_int_mul (f : ℝ → ℝ) (T x : ℝ) (n : ℤ) :
    periodicLatticeSum f T (x + (n : ℝ) * T) = periodicLatticeSum f T x := by
  simpa only [zsmul_eq_mul] using (periodicLatticeSum_periodic f T).int_mul n x

/-- Bucket counting: for `T > 0`, at most `⌈T⁻¹⌉₊` integers `k` map into any unit bucket `m`. -/
private lemma card_filter_bucket_le {T : ℝ} (hT : 0 < T) (x : ℝ) (m : ℤ) (S : Finset ℤ) :
    (S.filter fun k : ℤ ↦ ⌈x + (k : ℝ) * T⌉ - 1 = m).card ≤ ⌈T⁻¹⌉₊ := by
  set a : ℝ := ((m : ℝ) - x) / T
  let B : Finset ℤ := Finset.Icc (⌊a⌋ + 1) (⌊a⌋ + (⌈T⁻¹⌉₊ : ℤ))
  have hsub : S.filter (fun k : ℤ ↦ ⌈x + (k : ℝ) * T⌉ - 1 = m) ⊆ B := fun k hk ↦ by
    have hmem := mem_Ioc_ceil_sub_one (x + (k : ℝ) * T)
    rw [(Finset.mem_filter.mp hk).2] at hmem
    have hlo : a < (k : ℝ) := (div_lt_iff₀ hT).mpr (by linarith [hmem.1])
    have hhi : (k : ℝ) ≤ a + T⁻¹ := by
      have hdiv : (k : ℝ) ≤ ((m : ℝ) + 1 - x) / T := (le_div_iff₀ hT).mpr (by linarith [hmem.2])
      have ha_add : ((m : ℝ) + 1 - x) / T = a + T⁻¹ := by dsimp only [a]; field_simp [hT.ne']; ring
      rwa [ha_add] at hdiv
    rw [Finset.mem_Icc]
    have h1 : ⌊a⌋ < k := by exact_mod_cast (Int.floor_le a).trans_lt hlo
    have h2 : k < ⌊a⌋ + (⌈T⁻¹⌉₊ : ℤ) + 1 := by
      exact_mod_cast (show (k : ℝ) < ((⌊a⌋ + (⌈T⁻¹⌉₊ : ℤ) + 1 : ℤ) : ℝ) by
        push_cast; linarith [Int.lt_floor_add_one a, Nat.le_ceil T⁻¹])
    omega
  exact (Finset.card_le_card hsub).trans_eq (by dsimp only [B]; rw [Int.card_Icc]; omega)

/-- Bucket-sum inequality for filtered lattice sums over any `T > 0`. -/
private lemma sum_abs_shift_filter_le {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f) {T : ℝ}
    (hT : 0 < T) (P : ℤ → Prop) [DecidablePred P] (x : ℝ) (S : Finset ℤ) :
    ∑ k ∈ S, (if P (⌈x + (k : ℝ) * T⌉ - 1) then |f (x + (k : ℝ) * T)| else 0) ≤
      (⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, if P m then unitIntervalSup f m else 0 := by
  classical
  let bucket (k : ℤ) : ℤ := ⌈x + (k : ℝ) * T⌉ - 1
  have hP_nn (m : ℤ) : 0 ≤ if P m then unitIntervalSup f m else 0 := by
    split_ifs
    · exact unitIntervalSup_nonneg f m
    · exact le_rfl
  have hsumP : Summable (fun m : ℤ ↦ if P m then unitIntervalSup f m else 0) :=
    Summable.of_nonneg_of_le hP_nn (fun m ↦ by
      split_ifs
      · exact le_rfl
      · exact unitIntervalSup_nonneg f m) hf.2
  calc
    ∑ k ∈ S, (if P (bucket k) then |f (x + (k : ℝ) * T)| else 0)
      = ∑ m ∈ S.image bucket, ∑ k ∈ S.filter (fun k ↦ bucket k = m),
          (if P (bucket k) then |f (x + (k : ℝ) * T)| else 0) :=
        (Finset.sum_fiberwise_of_maps_to (fun k hk ↦ Finset.mem_image_of_mem bucket hk) _).symm
    _ ≤ ∑ m ∈ S.image bucket, (⌈T⁻¹⌉₊ : ℝ) * (if P m then unitIntervalSup f m else 0) :=
        Finset.sum_le_sum fun m _ ↦ calc
          ∑ k ∈ S.filter (fun k ↦ bucket k = m),
              (if P (bucket k) then |f (x + (k : ℝ) * T)| else 0)
            ≤ ∑ _k ∈ S.filter (fun k ↦ bucket k = m), (if P m then unitIntervalSup f m else 0) :=
              Finset.sum_le_sum fun k hk ↦ by
                have hbm : bucket k = m := (Finset.mem_filter.mp hk).2
                rw [hbm]
                split_ifs
                · exact hf.abs_le_unitIntervalSup (hbm ▸ mem_Ioc_ceil_sub_one (x + (k : ℝ) * T))
                · exact le_rfl
          _ = ((S.filter (fun k ↦ bucket k = m)).card : ℝ) *
                (if P m then unitIntervalSup f m else 0) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (⌈T⁻¹⌉₊ : ℝ) * (if P m then unitIntervalSup f m else 0) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (card_filter_bucket_le hT x m S)) (hP_nn m)
    _ = (⌈T⁻¹⌉₊ : ℝ) * ∑ m ∈ S.image bucket, (if P m then unitIntervalSup f m else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, (if P m then unitIntervalSup f m else 0) :=
        mul_le_mul_of_nonneg_left (hsumP.sum_le_tsum _ fun m _ ↦ hP_nn m) (Nat.cast_nonneg _)

/-- Absolute summability of the `T`-periodic lattice sum for **all** `T > 0`. -/
theorem SummableUnitIntervalSup.summable_abs_shift {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    {T : ℝ} (hT : 0 < T) (x : ℝ) : Summable (fun k : ℤ ↦ |f (x + (k : ℝ) * T)|) := by
  refine summable_of_sum_le (c := (⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup f m)
    (fun _ ↦ abs_nonneg _) fun S ↦ ?_
  simpa only [↓reduceIte] using sum_abs_shift_filter_le hf hT (fun _ ↦ True) x S

/-- Summability of the `T`-periodic lattice sum for **all** `T > 0`. -/
theorem SummableUnitIntervalSup.summable_shift {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    {T : ℝ} (hT : 0 < T) (x : ℝ) : Summable (fun k : ℤ ↦ f (x + (k : ℝ) * T)) :=
  (hf.summable_abs_shift hT x).of_abs

/-- Quantitative uniform bound on the absolute `T`-periodic lattice sum for all `T > 0`. -/
theorem SummableUnitIntervalSup.tsum_abs_shift_le {f : ℝ → ℝ} (hf : SummableUnitIntervalSup f)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∑' k : ℤ, |f (x + (k : ℝ) * T)| ≤ (⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup f m := by
  refine le_of_tendsto (hf.summable_abs_shift hT x).hasSum (Eventually.of_forall fun S ↦ ?_)
  simpa only [↓reduceIte] using sum_abs_shift_filter_le hf hT (fun _ ↦ True) x S

/-- Quantitative uniform bound on `|periodicLatticeSum f T x|` for all `T > 0`. -/
theorem SummableUnitIntervalSup.abs_periodicLatticeSum_le {f : ℝ → ℝ}
    (hf : SummableUnitIntervalSup f) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |periodicLatticeSum f T x| ≤ (⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup f m := by
  rw [periodicLatticeSum_def]
  have hnorm : Summable (fun k : ℤ ↦ ‖f (x + (k : ℝ) * T)‖) := by
    simpa only [Real.norm_eq_abs] using hf.summable_abs_shift hT x
  have h1 : |∑' k : ℤ, f (x + (k : ℝ) * T)| ≤ ∑' k : ℤ, |f (x + (k : ℝ) * T)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  exact h1.trans (hf.tsum_abs_shift_le hT x)

/-- Uniform boundedness of `periodicLatticeSum f T` on `ℝ` for every `T > 0`. -/
theorem SummableUnitIntervalSup.exists_bound_periodicLatticeSum {f : ℝ → ℝ}
    (hf : SummableUnitIntervalSup f) {T : ℝ} (hT : 0 < T) :
    ∃ M ≥ 0, ∀ x : ℝ, |periodicLatticeSum f T x| ≤ M :=
  ⟨(⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup f m,
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun m ↦ unitIntervalSup_nonneg f m),
    hf.abs_periodicLatticeSum_le hT⟩

/-- **Uniform two-sided tail truncation**: for any `SummableUnitIntervalSup f`, any `T > 0`, and
any `ε > 0`, there exists `N > 0` such that the tail of `∑' k : ℤ, |f (x + k * T)|` over
`|x + k * T| > N` is uniformly `< ε` for all `x : ℝ`. -/
theorem SummableUnitIntervalSup.exists_uniform_tail_lt {f : ℝ → ℝ}
    (hf : SummableUnitIntervalSup f) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ x : ℝ,
      (∑' k : ℤ, if N < |x + (k : ℝ) * T| then |f (x + (k : ℝ) * T)| else 0) < ε := by
  classical
  have hCpos : (0 : ℝ) < (⌈T⁻¹⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (inv_pos.mpr hT))
  have hη : 0 < ε / (2 * (⌈T⁻¹⌉₊ : ℝ)) := div_pos hε (mul_pos two_pos hCpos)
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hf.2.hasSum (ε / (2 * (⌈T⁻¹⌉₊ : ℝ))) hη
  let K : ℕ := F.sup (fun m : ℤ ↦ m.natAbs) + 1
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hFsub : F ⊆ I := fun m hm ↦ Finset.mem_Icc.mpr <| by
    have hle : m.natAbs ≤ K := (Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hm).trans (Nat.le_succ _)
    omega
  let P (m : ℤ) : Prop := m ∉ I
  have hP_nn (m : ℤ) : 0 ≤ if P m then unitIntervalSup f m else 0 := by
    split_ifs
    · exact unitIntervalSup_nonneg f m
    · exact le_rfl
  have htail_unit :
      (∑' m : ℤ, if P m then unitIntervalSup f m else 0) ≤ ε / (2 * (⌈T⁻¹⌉₊ : ℝ)) := by
    have hdist := hF I hFsub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hf.2.sum_le_tsum _ fun m _ ↦
      unitIntervalSup_nonneg f m)), neg_sub] at hdist
    have h1 : Summable (fun m : ℤ ↦ if m ∈ I then unitIntervalSup f m else 0) :=
      summable_of_ne_finset_zero (s := I) fun m hm ↦ by simp [hm]
    have h2 : Summable (fun m : ℤ ↦ if P m then unitIntervalSup f m else 0) :=
      Summable.of_nonneg_of_le hP_nn (fun m ↦ by
        split_ifs
        · exact le_rfl
        · exact unitIntervalSup_nonneg f m) hf.2
    have hadd := h1.tsum_add h2
    have hEq : (fun m : ℤ ↦ (if m ∈ I then unitIntervalSup f m else 0) +
        (if P m then unitIntervalSup f m else 0)) = unitIntervalSup f := by
      ext m; by_cases hm : m ∈ I <;> simp [P, hm]
    have hfin_sum : (∑' m : ℤ, if m ∈ I then unitIntervalSup f m else 0) =
        ∑ m ∈ I, unitIntervalSup f m := by
      rw [tsum_eq_sum (s := I) (fun m hm ↦ by simp [hm])]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
    rw [hEq, hfin_sum] at hadd; linarith
  refine ⟨(K : ℝ) + 1, by positivity, fun x ↦ ?_⟩
  have hpoint (k : ℤ) :
      (if (K : ℝ) + 1 < |x + (k : ℝ) * T| then |f (x + (k : ℝ) * T)| else 0) ≤
        if P (⌈x + (k : ℝ) * T⌉ - 1) then |f (x + (k : ℝ) * T)| else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      dsimp only [P, I] at h2; push Not at h2; rw [Finset.mem_Icc] at h2
      have hmem := mem_Ioc_ceil_sub_one (x + (k : ℝ) * T)
      have hlo_z : (-(K : ℤ) : ℝ) ≤ ((⌈x + (k : ℝ) * T⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast h2.1
      have hhi_z : ((⌈x + (k : ℝ) * T⌉ - 1 : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2.2
      have hmem1 := hmem.1; have hmem2 := hmem.2
      push_cast at hlo_z hhi_z hmem1 hmem2
      have habs : |x + (k : ℝ) * T| ≤ (K : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · exact abs_nonneg _
    · exact le_rfl
  have hsum1 : Summable (fun k : ℤ ↦
      if (K : ℝ) + 1 < |x + (k : ℝ) * T| then |f (x + (k : ℝ) * T)| else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (hf.summable_abs_shift hT x)
  have hsum2 : Summable (fun k : ℤ ↦
      if P (⌈x + (k : ℝ) * T⌉ - 1) then |f (x + (k : ℝ) * T)| else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (hf.summable_abs_shift hT x)
  calc
    (∑' k : ℤ, if (K : ℝ) + 1 < |x + (k : ℝ) * T| then |f (x + (k : ℝ) * T)| else 0)
      ≤ ∑' k : ℤ, if P (⌈x + (k : ℝ) * T⌉ - 1) then |f (x + (k : ℝ) * T)| else 0 :=
        hsum1.tsum_le_tsum hpoint hsum2
    _ ≤ (⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, if P m then unitIntervalSup f m else 0 :=
        le_of_tendsto hsum2.hasSum
          (Eventually.of_forall fun S ↦ sum_abs_shift_filter_le hf hT P x S)
    _ ≤ (⌈T⁻¹⌉₊ : ℝ) * (ε / (2 * (⌈T⁻¹⌉₊ : ℝ))) := mul_le_mul_of_nonneg_left htail_unit hCpos.le
    _ = ε / 2 := by field_simp [hCpos.ne']
    _ < ε := half_lt_self hε

/-- **Uniform one-sided truncation error** for functions vanishing on `(-∞, 0)`: truncating
`periodicLatticeSum f T x` to `0 ≤ x + k * T ≤ N` incurs error `< ε` uniformly in `x : ℝ`. -/
theorem SummableUnitIntervalSup.exists_uniform_right_tail_lt {f : ℝ → ℝ}
    (hf : SummableUnitIntervalSup f) (hvan : ∀ t < 0, f t = 0) {T : ℝ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ x : ℝ,
      |periodicLatticeSum f T x -
          ∑' k : ℤ,
            if 0 ≤ x + (k : ℝ) * T ∧ x + (k : ℝ) * T ≤ N then f (x + (k : ℝ) * T) else 0| <
        ε := by
  classical
  obtain ⟨N, hN, htail⟩ := hf.exists_uniform_tail_lt hT hε
  refine ⟨N, hN, fun x ↦ ?_⟩
  have hsum_trunc : Summable (fun k : ℤ ↦
      if 0 ≤ x + (k : ℝ) * T ∧ x + (k : ℝ) * T ≤ N then f (x + (k : ℝ) * T) else 0) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; simp]) (hf.summable_abs_shift hT x)).of_abs
  have hdiff :
      periodicLatticeSum f T x -
          (∑' k : ℤ,
            if 0 ≤ x + (k : ℝ) * T ∧ x + (k : ℝ) * T ≤ N then f (x + (k : ℝ) * T) else 0) =
        ∑' k : ℤ, if N < x + (k : ℝ) * T then f (x + (k : ℝ) * T) else 0 := by
    rw [periodicLatticeSum_def, ← (hf.summable_shift hT x).tsum_sub hsum_trunc]
    congr 1; ext k
    by_cases h0 : 0 ≤ x + (k : ℝ) * T
    · by_cases hle : x + (k : ℝ) * T ≤ N
      · simp [h0, hle, not_lt.mpr hle]
      · simp [h0, hle, not_le.mp hle]
    · have hlt0 : x + (k : ℝ) * T < 0 := not_le.mp h0
      simp [h0, show ¬ N < x + (k : ℝ) * T by linarith, hvan _ hlt0]
  rw [hdiff]
  have hsum_right_abs : Summable (fun k : ℤ ↦
      |if N < x + (k : ℝ) * T then f (x + (k : ℝ) * T) else 0|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; simp]) (hf.summable_abs_shift hT x)
  have hsum_two : Summable (fun k : ℤ ↦
      if N < |x + (k : ℝ) * T| then |f (x + (k : ℝ) * T)| else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (hf.summable_abs_shift hT x)
  have hnorm : Summable (fun k : ℤ ↦
      ‖if N < x + (k : ℝ) * T then f (x + (k : ℝ) * T) else 0‖) := by
    simpa only [Real.norm_eq_abs] using hsum_right_abs
  have h1 : |∑' k : ℤ, if N < x + (k : ℝ) * T then f (x + (k : ℝ) * T) else 0| ≤
      ∑' k : ℤ, |if N < x + (k : ℝ) * T then f (x + (k : ℝ) * T) else 0| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have h2 := hsum_right_abs.tsum_le_tsum (fun k ↦ by
      split_ifs with hlt hlt'
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le hlt (le_abs_self _)) hlt'
      · simp [abs_nonneg]
      · simp) hsum_two
  exact (h1.trans h2).trans_lt (htail x)

end PeriodicLatticeSum

/-! ### Directly Riemann integrable functions on `ℝ` -/

section DirectlyRiemannIntegrable

/-- A function `f : ℝ → ℝ` is directly Riemann integrable if it is Riemann integrable on every
finite interval `[a, b]`, bounded on every unit interval `(k, k + 1]`, and satisfies
`∑' k : ℤ, sup_{x ∈ (k, k + 1]} |f x| < ∞`. -/
def IsDirectlyRiemannIntegrable (f : ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, IsRiemannIntegrableOn f a b) ∧
    (∀ k : ℤ, BddAbove ((fun x ↦ |f x|) '' Set.Ioc (k : ℝ) ((k : ℝ) + 1))) ∧
    Summable (unitIntervalSup f)

@[simp, grind =]
theorem isDirectlyRiemannIntegrable_iff {f : ℝ → ℝ} :
    IsDirectlyRiemannIntegrable f ↔
      (∀ a b : ℝ, IsRiemannIntegrableOn f a b) ∧ SummableUnitIntervalSup f := Iff.rfl

/-- Since Riemann integrability on `[k, k + 1]` implies local boundedness on `(k, k + 1]`, direct
Riemann integrability is equivalent to finite-interval Riemann integrability together with
`Summable (unitIntervalSup f)`. -/
theorem isDirectlyRiemannIntegrable_iff_riemann_and_summable {f : ℝ → ℝ} :
    IsDirectlyRiemannIntegrable f ↔
      (∀ a b : ℝ, IsRiemannIntegrableOn f a b) ∧ Summable (unitIntervalSup f) :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩,
   fun ⟨hR, hS⟩ ↦ ⟨hR, fun k ↦ (hR (k : ℝ) ((k : ℝ) + 1)).bddAbove_abs_Ioc (lt_add_one _), hS⟩⟩

/-- Extract finite-interval Riemann integrability from `IsDirectlyRiemannIntegrable`. -/
theorem IsDirectlyRiemannIntegrable.isRiemannIntegrableOn {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) (a b : ℝ) : IsRiemannIntegrableOn f a b := hf.1 a b

/-- Extract pure lattice summability from `IsDirectlyRiemannIntegrable`. -/
theorem IsDirectlyRiemannIntegrable.summableUnitIntervalSup {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) : SummableUnitIntervalSup f := hf.2

/-- The zero function is directly Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_zero : IsDirectlyRiemannIntegrable (0 : ℝ → ℝ) :=
  ⟨fun a b ↦ isRiemannIntegrableOn_zero a b, summableUnitIntervalSup_zero⟩

/-- Negation preserves direct Riemann integrability. -/
theorem IsDirectlyRiemannIntegrable.neg {f : ℝ → ℝ} (hf : IsDirectlyRiemannIntegrable f) :
    IsDirectlyRiemannIntegrable (fun x ↦ -f x) :=
  ⟨fun a b ↦ (hf.1 a b).neg, hf.summableUnitIntervalSup.neg⟩

/-- Scalar multiplication preserves direct Riemann integrability. -/
theorem IsDirectlyRiemannIntegrable.smul (c : ℝ) {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) : IsDirectlyRiemannIntegrable (fun x ↦ c * f x) :=
  ⟨fun a b ↦ (hf.1 a b).smul c, hf.summableUnitIntervalSup.smul c⟩

/-- Pointwise addition preserves direct Riemann integrability. -/
theorem IsDirectlyRiemannIntegrable.add {f g : ℝ → ℝ} (hf : IsDirectlyRiemannIntegrable f)
    (hg : IsDirectlyRiemannIntegrable g) : IsDirectlyRiemannIntegrable (fun x ↦ f x + g x) :=
  ⟨fun a b ↦ (hf.1 a b).add (hg.1 a b), hf.summableUnitIntervalSup.add hg.summableUnitIntervalSup⟩

/-- Pointwise subtraction preserves direct Riemann integrability. -/
theorem IsDirectlyRiemannIntegrable.sub {f g : ℝ → ℝ} (hf : IsDirectlyRiemannIntegrable f)
    (hg : IsDirectlyRiemannIntegrable g) : IsDirectlyRiemannIntegrable (fun x ↦ f x - g x) :=
  ⟨fun a b ↦ (hf.1 a b).sub (hg.1 a b), hf.summableUnitIntervalSup.sub hg.summableUnitIntervalSup⟩

/-- Pointwise absolute value preserves direct Riemann integrability. -/
theorem IsDirectlyRiemannIntegrable.abs {f : ℝ → ℝ} (hf : IsDirectlyRiemannIntegrable f) :
    IsDirectlyRiemannIntegrable (fun x ↦ |f x|) :=
  ⟨fun a b ↦ (hf.1 a b).abs, hf.summableUnitIntervalSup.abs⟩

/-- Every directly Riemann integrable function is globally bounded on `ℝ`. -/
theorem IsDirectlyRiemannIntegrable.exists_bound {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) : ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M :=
  hf.summableUnitIntervalSup.exists_bound

/-- Every directly Riemann integrable function is Lebesgue interval integrable on every `a..b`. -/
theorem IsDirectlyRiemannIntegrable.intervalIntegrable {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  ⟨(hf.1 a b).integrableOn_Ioc, (hf.1 b a).integrableOn_Ioc⟩

/-- Every directly Riemann integrable function is globally Lebesgue integrable on `ℝ`. -/
theorem IsDirectlyRiemannIntegrable.integrable {f : ℝ → ℝ} (hf : IsDirectlyRiemannIntegrable f) :
    Integrable f volume := by
  have hcov : (⋃ k : ℤ, Set.Ioc (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
    simpa only [zero_add] using iUnion_Ioc_add_intCast (0 : ℝ)
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ hij <| by
      have h1 : i < j + 1 := by exact_mod_cast hxi.1.trans_le hxj.2
      have h2 : j < i + 1 := by exact_mod_cast hxj.1.trans_le hxi.2
      omega
  have hmeas : AEStronglyMeasurable f volume := by
    rw [← Measure.restrict_univ (μ := volume), ← hcov]
    exact aestronglyMeasurable_iUnion_iff.mpr fun k ↦
      (hf.1 (k : ℝ) ((k : ℝ) + 1)).aestronglyMeasurable_Ioc (lt_add_one (k : ℝ))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, ← setLIntegral_univ, ← hcov,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
  have hterm (k : ℤ) :
      ∫⁻ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1), ‖f x‖ₑ ≤ ENNReal.ofReal (unitIntervalSup f k) := by
    calc
      ∫⁻ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1), ‖f x‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (k : ℝ) ((k : ℝ) + 1), ENNReal.ofReal (unitIntervalSup f k) := by
          refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun x hx ↦ ?_)
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hf.summableUnitIntervalSup.abs_le_unitIntervalSup hx)
      _ = ENNReal.ofReal (unitIntervalSup f k) := by
          rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  calc
    ∑' k : ℤ, ∫⁻ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1), ‖f x‖ₑ
      ≤ ∑' k : ℤ, ENNReal.ofReal (unitIntervalSup f k) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℤ, unitIntervalSup f k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ unitIntervalSup_nonneg f k) hf.2.2).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- The global Lebesgue integral of a directly Riemann integrable function equals the sum of its
unit-interval integrals. -/
theorem IsDirectlyRiemannIntegrable.integral_eq_tsum_intervalIntegral {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) :
    ∫ x, f x = ∑' k : ℤ, ∫ x in (k : ℝ)..((k : ℝ) + 1), f x := by
  simpa only [zero_add] using (hf.integrable.hasSum_intervalIntegral 0).tsum_eq.symm

/-- Absolute summability of the `T`-periodic lattice sum of a directly Riemann integrable function
for every `T > 0`. -/
theorem IsDirectlyRiemannIntegrable.summable_periodicLatticeSum {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Summable (fun k : ℤ ↦ |f (x + (k : ℝ) * T)|) :=
  hf.summableUnitIntervalSup.summable_abs_shift hT x

/-- Uniform boundedness of the `T`-periodic lattice sum of a directly Riemann integrable function
for every `T > 0`. -/
theorem IsDirectlyRiemannIntegrable.exists_bound_periodicLatticeSum {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) {T : ℝ} (hT : 0 < T) :
    ∃ M ≥ 0, ∀ x : ℝ, |periodicLatticeSum f T x| ≤ M :=
  hf.summableUnitIntervalSup.exists_bound_periodicLatticeSum hT

/-- Uniform two-sided tail truncation for a directly Riemann integrable function for every
`T > 0`. -/
theorem IsDirectlyRiemannIntegrable.exists_uniform_tail_lt {f : ℝ → ℝ}
    (hf : IsDirectlyRiemannIntegrable f) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ x : ℝ,
      (∑' k : ℤ, if N < |x + (k : ℝ) * T| then |f (x + (k : ℝ) * T)| else 0) < ε :=
  hf.summableUnitIntervalSup.exists_uniform_tail_lt hT hε

/-- **Exponential-decay DRI criterion**: any function that is Riemann integrable on every finite
interval, vanishes on `(-∞, t₀)`, and satisfies `|f t| ≤ C * exp (-d * t)` (`d > 0`) for `t ≥ t₀`
is directly Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_exp_decay {f : ℝ → ℝ} {t₀ C d : ℝ} (hd : 0 < d)
    (hR : ∀ a b : ℝ, IsRiemannIntegrableOn f a b) (hvan : ∀ t < t₀, f t = 0)
    (hdec : ∀ t ≥ t₀, |f t| ≤ C * Real.exp (-d * t)) : IsDirectlyRiemannIntegrable f :=
  ⟨hR, summableUnitIntervalSup_of_exp_decay hd hvan hdec⟩

/-- Any continuous function vanishing on `(-∞, t₀)` with exponential decay on `[t₀, ∞)` is directly
Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_continuous_exp_decay {f : ℝ → ℝ} {t₀ C d : ℝ} (hd : 0 < d)
    (hc : Continuous f) (hvan : ∀ t < t₀, f t = 0)
    (hdec : ∀ t ≥ t₀, |f t| ≤ C * Real.exp (-d * t)) : IsDirectlyRiemannIntegrable f :=
  isDirectlyRiemannIntegrable_of_exp_decay hd
    (fun _ _ ↦ isRiemannIntegrableOn_of_continuousOn hc.continuousOn) hvan hdec

/-- The indicator of any half-open interval `Set.Ico c d` is directly Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_indicator_Ico (c d : ℝ) :
    IsDirectlyRiemannIntegrable (Set.indicator (Set.Ico c d) (fun _ ↦ (1 : ℝ))) :=
  ⟨fun a b ↦ isRiemannIntegrableOn_indicator_Ico c d a b,
   summableUnitIntervalSup_of_bdd_support_Icc (a := c) (b := d) (C := 1)
     (fun x _ ↦ by by_cases h : x ∈ Set.Ico c d <;> simp [h])
     (fun _ hx ↦ Set.indicator_of_notMem (fun h ↦ hx (Set.Ico_subset_Icc_self h)) _)⟩

end DirectlyRiemannIntegrable

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: `Set.indicator (Set.Ico 0 2) 1` is directly Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_indicator_Ico_zero_two :
    IsDirectlyRiemannIntegrable (Set.indicator (Set.Ico (0 : ℝ) 2) (fun _ ↦ (1 : ℝ))) :=
  isDirectlyRiemannIntegrable_indicator_Ico 0 2

/-- Positive witness: the period-`2` lattice sum of `Set.indicator (Set.Ico 0 2) 1` is identically
`1` on `ℝ`. -/
theorem periodicLatticeSum_indicator_Ico_zero_two (x : ℝ) :
    periodicLatticeSum (Set.indicator (Set.Ico (0 : ℝ) 2) (fun _ ↦ (1 : ℝ))) 2 x = 1 := by
  rw [periodicLatticeSum_def]
  let n : ℤ := -⌊x / 2⌋
  have hfl := Int.floor_le (x / 2); have hfl1 := Int.lt_floor_add_one (x / 2)
  have hmem : x + (n : ℝ) * 2 ∈ Set.Ico (0 : ℝ) 2 := by
    dsimp only [n]; push_cast; exact ⟨by linarith, by linarith⟩
  rw [tsum_eq_single n]
  · exact Set.indicator_of_mem hmem _
  · intro k hkn
    refine Set.indicator_of_notMem (fun hk ↦ hkn ?_) _
    have h1 : n - 1 < k := by
      exact_mod_cast (show (n : ℝ) - 1 < (k : ℝ) by dsimp only [n]; push_cast; linarith [hk.1])
    have h2 : k < n + 1 := by
      exact_mod_cast (show (k : ℝ) < (n : ℝ) + 1 by dsimp only [n]; push_cast; linarith [hk.2])
    omega

/-- Non-vacuity witness for `IsDirectlyRiemannIntegrable`. -/
theorem exists_isDirectlyRiemannIntegrable : ∃ f : ℝ → ℝ, IsDirectlyRiemannIntegrable f :=
  ⟨_, isDirectlyRiemannIntegrable_indicator_Ico_zero_two⟩

/-- Negative witness: the constant function `1` fails `SummableUnitIntervalSup`. -/
theorem not_summableUnitIntervalSup_const_one :
    ¬ SummableUnitIntervalSup (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have hEq : unitIntervalSup (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext k
    refine le_antisymm (unitIntervalSup_le zero_le_one fun _ _ ↦ by norm_num) ?_
    simpa only [abs_one] using
      h.abs_le_unitIntervalSup (⟨lt_add_one (k : ℝ), le_rfl⟩ : (k : ℝ) + 1 ∈ Set.Ioc _ _)
  have hlt : ∀ᶠ _ : ℤ in Filter.cofinite, |(1 : ℝ) - 0| < 1 :=
    Metric.tendsto_nhds.mp ((hEq ▸ h.2).tendsto_cofinite_zero) 1 zero_lt_one
  obtain ⟨_, hk⟩ := (Filter.cofinite_neBot (α := ℤ)).nonempty_of_mem hlt
  norm_num at hk

/-- Negative witness: the constant function `1` is not directly Riemann integrable. -/
theorem not_isDirectlyRiemannIntegrable_const_one :
    ¬ IsDirectlyRiemannIntegrable (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ not_summableUnitIntervalSup_const_one h.summableUnitIntervalSup

/-- Dirichlet's rational indicator restricted to `[0, 1]`, equal to `1` on `ℚ ∩ [0, 1]` and `0`
elsewhere. -/
def dirichletUnitInterval : ℝ → ℝ :=
  Set.indicator {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ x ∈ Set.Icc (0 : ℝ) 1} (fun _ ↦ (1 : ℝ))

/-- Unfolded definition of `dirichletUnitInterval`. -/
theorem dirichletUnitInterval_def :
    dirichletUnitInterval =
      Set.indicator {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ x ∈ Set.Icc (0 : ℝ) 1} (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- `dirichletUnitInterval` is globally Lebesgue integrable on `ℝ` (vanishing almost everywhere). -/
theorem integrable_dirichletUnitInterval : Integrable dirichletUnitInterval volume := by
  have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  have hae : dirichletUnitInterval =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [Set.mem_ofPred_eq, dirichletUnitInterval_def] at hx
    obtain ⟨q, hqx, _⟩ := (Set.indicator_apply_ne_zero.mp hx).1
    exact ⟨q, hqx⟩
  exact (integrable_zero ℝ ℝ volume).congr hae.symm

/-- `dirichletUnitInterval` satisfies `SummableUnitIntervalSup`. -/
theorem summableUnitIntervalSup_dirichletUnitInterval :
    SummableUnitIntervalSup dirichletUnitInterval := by
  refine summableUnitIntervalSup_of_bdd_support_Icc (a := 0) (b := 1) (C := 1)
    (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · rw [dirichletUnitInterval_def]
    by_cases h : x ∈ {y : ℝ | ∃ q : ℚ, (q : ℝ) = y ∧ y ∈ Set.Icc (0 : ℝ) 1}
    · rw [Set.indicator_of_mem h]; norm_num
    · rw [Set.indicator_of_notMem h]; norm_num
  · rw [dirichletUnitInterval_def]
    exact Set.indicator_of_notMem (fun h ↦ by
      obtain ⟨_, _, hmem⟩ := Set.mem_ofPred_eq.mp h; exact hx hmem) _

/-- Separation witness: `dirichletUnitInterval` is **not** directly Riemann integrable, even though
it is globally Lebesgue integrable and satisfies `SummableUnitIntervalSup`. -/
theorem not_isDirectlyRiemannIntegrable_dirichletUnitInterval :
    ¬ IsDirectlyRiemannIntegrable dirichletUnitInterval := by
  intro hDRI
  have hEq : ∀ x ∈ Box.Icc (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one),
      dirichletUnitInterval (x 0) = BoxIntegral.dirichletBoxFun x := by
    intro x hx
    have hxIcc : x 0 ∈ Set.Icc (0 : ℝ) 1 := TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx
    rw [dirichletUnitInterval_def]
    by_cases hq : ∃ q : ℚ, (q : ℝ) = x 0
    · obtain ⟨q, hqx⟩ := hq
      rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨q, hqx, hxIcc⟩),
        BoxIntegral.dirichletBoxFun_apply_of_rat hqx]
    · rw [Set.indicator_of_notMem (fun h ↦ by
            obtain ⟨q, hqx, _⟩ := Set.mem_ofPred_eq.mp h; exact hq ⟨q, hqx⟩),
        BoxIntegral.dirichletBoxFun_apply_of_irrational hq]
  exact BoxIntegral.not_integrable_riemann_dirichletBoxFun
    (boxIntegrable_congr_Icc hEq (hDRI.1 0 1 zero_lt_one))

/-- Strict separation witness between global Lebesgue integrability (plus `SummableUnitIntervalSup`)
and direct Riemann integrability. -/
theorem exists_integrable_not_isDirectlyRiemannIntegrable :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ SummableUnitIntervalSup f ∧
      ¬ IsDirectlyRiemannIntegrable f :=
  ⟨dirichletUnitInterval, integrable_dirichletUnitInterval,
    summableUnitIntervalSup_dirichletUnitInterval,
    not_isDirectlyRiemannIntegrable_dirichletUnitInterval⟩

end Witnesses

end MeasureTheory
