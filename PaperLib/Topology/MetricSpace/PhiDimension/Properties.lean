module

public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Basic
public import PaperLib.Topology.MetricSpace.LowerSpectrum
public import PaperLib.Topology.MetricSpace.PhiDimension.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Assouad-like $\Phi$-Dimensions: Properties and Comparisons

This module establishes the foundational order properties, comparison hierarchies, and asymptotic
limits of upper and lower $\Phi$-dimensions of sets and measures:

- **Monotonicity in $\Phi$**: `Metric.upperPhiDimSet_anti`, `Metric.lowerPhiDimSet_mono`,
  `Metric.upperPhiDimMeasure_anti`, and `Metric.lowerPhiDimMeasure_mono`.
- **Set hierarchy**: `Metric.lowerDim_le_lowerPhiDimSet`, `Metric.lowerPhiDimSet_le_lowerBoxDim`,
  `Metric.upperBoxDim_le_upperPhiDimSet`, `Metric.upperBoxDim_le_upperPhiDimSet_of_isBounded`,
  `Metric.upperPhiDimSet_le_assouadDim`, `Metric.dimH_le_upperPhiDimSet`, and
  `Metric.dimH_le_upperPhiDimSet_of_isBounded`.
- **Measure--support and Hausdorff comparisons**:
  `Metric.lowerAssouadDimMeasure_le_lowerPhiDimMeasure`,
  `Metric.upperPhiDimMeasure_le_upperAssouadDimMeasure`,
  `Metric.upperPhiDimSet_support_le_upperPhiDimMeasure`,
  `Metric.lowerPhiDimMeasure_le_lowerPhiDimSet_support`,
  `Metric.lowerPhiDimMeasure_le_dimH_support`, and
  `Metric.dimH_support_le_upperPhiDimMeasure`.
- **Quasi-Assouad and upper box-dimension limits**: `Metric.lowerPhiDimSet_le_quasiLowerDimSet`,
  `Metric.quasiAssouadDim_le_upperPhiDimSet`,
  `Metric.quasiAssouadDim_le_upperPhiDimSet_of_isBounded`,
  `Metric.lowerPhiDimMeasure_le_quasiLowerDimMeasure`,
  `Metric.quasiAssouadDimMeasure_le_upperPhiDimMeasure`,
  `Metric.upperPhiDimSet_eq_upperBoxDim_of_tendsto_atTop`, and
  `Metric.upperPhiDimSet_eq_upperBoxDim_of_isBounded_of_tendsto_atTop`.
- **Concrete witnesses on $[0, 1]$**: `Metric.upperPhiDimSet_Icc_zero_one`,
  `Metric.lowerPhiDimSet_Icc_zero_one`, `Metric.upperPhiDimMeasure_volume_restrict_Icc`, and
  `Metric.lowerPhiDimMeasure_volume_restrict_Icc`.

## References

* Kathryn E. Hare, Franklin Mendivil, *The attainable almost sure large dimensions*,
  arXiv:2604.09899 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Auxiliary Helpers -/

section Helpers

private lemma ennreal_mul_div_rpow_eq {C : ℝ} (hC : 0 ≤ C) {r R : ℝ≥0} (hr : 0 < r) (d : ℝ≥0) :
    ENNReal.ofReal C * ((R : ℝ≥0∞) / r) ^ (d : ℝ) =
      ENNReal.ofReal (C * ((R : ℝ) / r) ^ (d : ℝ)) := by
  rw [ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg R.coe_nonneg r.coe_nonneg) d.coe_nonneg,
    ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hr), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

private lemma nnreal_rpow_one_add_le_self {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    {R : ℝ≥0} (hR0 : 0 < R) (hR1 : (R : ℝ) < 1) : (R : ℝ) ^ (1 + Φ R) ≤ R :=
  hΦ.rpow_le_self ⟨NNReal.coe_pos.mpr hR0, hR1⟩

private lemma rpow_one_add_le_rpow_one_add {Φ Ψ : ℝ → ℝ}
    (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t) {R : ℝ≥0} (hR0 : 0 < R) (hR1 : (R : ℝ) < 1) :
    (R : ℝ) ^ (1 + Ψ R) ≤ (R : ℝ) ^ (1 + Φ R) :=
  Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1.le
    (add_le_add_right (hΦΨ R ⟨NNReal.coe_pos.mpr hR0, hR1⟩) 1)

private lemma toENNReal_finset_sum_enat {ι : Type*} (F : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ F, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ F, (f i : ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]

private lemma exists_mem_Ioo_lt_min {C : ℝ} (hC : 0 < C) :
    ∃ R₀ : ℝ≥0, 0 < R₀ ∧ (R₀ : ℝ) < min C 1 := by
  let x : ℝ := min C 1 / 2
  have hx0 : 0 < x := half_pos (lt_min hC zero_lt_one)
  refine ⟨Real.toNNReal x, Real.toNNReal_pos.mpr hx0, ?_⟩
  rw [Real.coe_toNNReal x hx0.le]
  exact half_lt_self (lt_min hC zero_lt_one)

private lemma totallyBounded_exists_finset_ball_centers {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : TotallyBounded E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Finset X, (∀ x ∈ F, x ∈ E) ∧ E ⊆ ⋃ x ∈ F, ball x ρ := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hE (ρ / 2) (half_pos hρ)
  let t' : Finset X := ht_fin.toFinset.filter fun y ↦ (E ∩ ball y (ρ / 2)).Nonempty
  have hchoose : ∀ y : t', ∃ z : X, z ∈ E ∩ ball y.val (ρ / 2) := fun y ↦
    (Finset.mem_filter.mp y.property).2
  choose g hg using hchoose
  refine ⟨t'.attach.image g, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact (hg y).1
  · intro z hzE
    rcases mem_iUnion₂.mp (ht_cov hzE) with ⟨y, hyt, hzy⟩
    have hy_mem : y ∈ t' :=
      Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hyt, ⟨z, hzE, hzy⟩⟩
    let y' : t' := ⟨y, hy_mem⟩
    refine mem_iUnion₂.mpr ⟨g y', Finset.mem_image_of_mem g (Finset.mem_attach t' y'), ?_⟩
    rw [mem_ball] at hzy ⊢
    have hgy : dist (g y') y < ρ / 2 := (hg y').2
    calc
      dist z (g y') ≤ dist z y + dist y (g y') := dist_triangle z y (g y')
      _ = dist z y + dist (g y') y := by rw [dist_comm y (g y')]
      _ < ρ / 2 + ρ / 2 := add_lt_add hzy hgy
      _ = ρ := add_halves ρ

private lemma packingNumber_le_of_finset_bound {X : Type*} [PseudoMetricSpace X]
    {ε : ℝ≥0} {S : Set X} {M : ℕ}
    (h : ∀ F : Finset X, (F : Set X) ⊆ S → IsSeparated (ε : ℝ≥0∞) (F : Set X) → F.card ≤ M) :
    packingNumber ε S ≤ M := by
  refine iSup₂_le fun C hCS ↦ iSup_le fun hCsep ↦ ?_
  by_contra! hgt
  have hM1 : ((M + 1 : ℕ) : ℕ∞) ≤ C.encard := Order.add_one_le_of_lt hgt
  obtain ⟨t, htC, ht_card⟩ := Set.exists_subset_encard_eq hM1
  have ht_fin : t.Finite := Set.encard_lt_top_iff.mp (by rw [ht_card]; exact ENat.natCast_lt_top _)
  let F : Finset X := ht_fin.toFinset
  have hFC : (F : Set X) ⊆ C := by simpa [F] using htC
  have hFcard : F.card = M + 1 := by
    have h1 : (F.card : ℕ∞) = ((M + 1 : ℕ) : ℕ∞) := by
      simpa [F, ht_fin.encard_eq_coe_toFinset_card] using ht_card
    exact_mod_cast h1
  have hle := h F (hFC.trans hCS) (hCsep.mono hFC)
  omega

private lemma isSupportDoubling_pow {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D r₀ : ℝ} (hD : 0 < D)
    (hdoub : ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal D * μ (ball x r))
    {x : X} (hx : x ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (k : ℕ)
    (hrk : (2 : ℝ) ^ k * r < r₀) :
    μ (ball x ((2 : ℝ) ^ k * r)) ≤ ENNReal.ofReal (D ^ k) * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : (2 : ℝ) ^ k * r < r₀ := by
      have : (2 : ℝ) ^ k * r ≤ (2 : ℝ) ^ (k + 1) * r := by
        rw [pow_succ']
        have hpos : 0 < (2 : ℝ) ^ k * r := by positivity
        linarith
      exact this.trans_lt hrk
    have hstep : μ (ball x ((2 : ℝ) ^ (k + 1) * r)) ≤
        ENNReal.ofReal D * μ (ball x ((2 : ℝ) ^ k * r)) := by
      rw [pow_succ', mul_assoc]
      exact hdoub hx (by positivity) hprev
    calc
      μ (ball x ((2 : ℝ) ^ (k + 1) * r))
          ≤ ENNReal.ofReal D * μ (ball x ((2 : ℝ) ^ k * r)) := hstep
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (D ^ k) * μ (ball x r)) :=
          mul_le_mul_of_nonneg_left (ih hprev) zero_le
      _ = ENNReal.ofReal (D ^ (k + 1)) * μ (ball x r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, pow_succ']

end Helpers

/-! ### Monotonicity in $\Phi$ (Proposition 1) -/

section PhiMonotonicity

variable {X : Type*} [PseudoMetricSpace X]

/-- Upper $\Phi$-dimension of a set is antitone in $\Phi$: if $\Phi(t) \le \Psi(t)$ on $(0, 1)$,
then $\overline{\dim}_{\Psi}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem upperPhiDimSet_anti {Φ Ψ : ℝ → ℝ} (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t) (E : Set X) :
    upperPhiDimSet Ψ E ≤ upperPhiDimSet Φ E := by
  refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, h⟩ ↦
    upperPhiDimSet_le_of_hasUpperPhiDimSet ⟨C₁, hC₁, C₂, hC₂, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right C₁ 1)
  exact h hz hr hR (hrR.trans (rpow_one_add_le_rpow_one_add hΦΨ hR hR1)) hRC

/-- Lower $\Phi$-dimension of a set is monotone in $\Phi$: if $\Phi(t) \le \Psi(t)$ on $(0, 1)$,
then $\underline{\dim}_{\Phi}(E) \le \underline{\dim}_{\Psi}(E)$. -/
theorem lowerPhiDimSet_mono {Φ Ψ : ℝ → ℝ} (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t) (E : Set X) :
    lowerPhiDimSet Φ E ≤ lowerPhiDimSet Ψ E := by
  refine iSup₂_le fun d ⟨hE, C₁, hC₁, C₂, hC₂, h⟩ ↦
    le_lowerPhiDimSet_of_hasLowerPhiDimSet ⟨hE, C₁, hC₁, C₂, hC₂, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right C₁ 1)
  exact h hz hr hR (hrR.trans (rpow_one_add_le_rpow_one_add hΦΨ hR hR1)) hRC

variable [MeasurableSpace X]

/-- Upper $\Phi$-dimension of a measure is antitone in $\Phi$: if $\Phi(t) \le \Psi(t)$ on
$(0, 1)$, then $\overline{\dim}_{\Psi}(\mu) \le \overline{\dim}_{\Phi}(\mu)$. -/
theorem upperPhiDimMeasure_anti {Φ Ψ : ℝ → ℝ} (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t)
    (μ : Measure X) : upperPhiDimMeasure Ψ μ ≤ upperPhiDimMeasure Φ μ := by
  refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, h⟩ ↦
    upperPhiDimMeasure_le_of_hasUpperPhiDimMeasure
      ⟨C₁, hC₁, C₂, hC₂, fun x hx r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right C₁ 1)
  exact h hx hr hR (hrR.trans (rpow_one_add_le_rpow_one_add hΦΨ hR hR1)) hRC

/-- Lower $\Phi$-dimension of a measure is monotone in $\Phi$: if $\Phi(t) \le \Psi(t)$ on
$(0, 1)$, then $\underline{\dim}_{\Phi}(\mu) \le \underline{\dim}_{\Psi}(\mu)$. -/
theorem lowerPhiDimMeasure_mono {Φ Ψ : ℝ → ℝ} (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t)
    (μ : Measure X) : lowerPhiDimMeasure Φ μ ≤ lowerPhiDimMeasure Ψ μ := by
  refine iSup₂_le fun d ⟨hμ, C₁, hC₁, C₂, hC₂, h⟩ ↦
    le_lowerPhiDimMeasure_of_hasLowerPhiDimMeasure
      ⟨hμ, C₁, hC₁, C₂, hC₂, fun x hx r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right C₁ 1)
  exact h hx hr hR (hrR.trans (rpow_one_add_le_rpow_one_add hΦΨ hR hR1)) hRC

/-- For any dimension function $\Phi$,
$\dim_{\mathrm{L}}(\mu) \le \underline{\dim}_{\Phi}(\mu)$. -/
theorem lowerAssouadDimMeasure_le_lowerPhiDimMeasure {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    (μ : Measure X) : lowerAssouadDimMeasure μ ≤ lowerPhiDimMeasure Φ μ :=
  lowerPhiDimMeasure_mono (fun _ ht ↦ hΦ.nonneg ht) μ

/-- For any dimension function $\Phi$,
$\overline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{A}}(\mu)$. -/
theorem upperPhiDimMeasure_le_upperAssouadDimMeasure {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    (μ : Measure X) : upperPhiDimMeasure Φ μ ≤ upperAssouadDimMeasure μ :=
  upperPhiDimMeasure_anti (fun _ ht ↦ hΦ.nonneg ht) μ

end PhiMonotonicity

/-! ### Set Dimension Hierarchy (Proposition 2(i) for Sets) -/

section SetHierarchy

variable {X : Type*} [PseudoMetricSpace X]

/-- For every dimension function $\Phi$ and every subset $E \subseteq X$,
$\dim_{\mathrm{L}}(E) \le \underline{\dim}_{\Phi}(E)$. -/
theorem lowerDim_le_lowerPhiDimSet {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) (E : Set X) :
    lowerDim E ≤ lowerPhiDimSet Φ E := by
  refine iSup₂_le fun s ⟨c, hE, hc, hlow⟩ ↦
    le_lowerPhiDimSet_of_hasLowerPhiDimSet ⟨hE, 1, zero_lt_one, min (c : ℝ) 1,
      lt_min (NNReal.coe_pos.mpr hc) zero_lt_one, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right 1 1)
  have hR1_nn : R < 1 := by exact_mod_cast hR1
  have hr_le_R : r ≤ R := by
    exact_mod_cast hrR.trans (nnreal_rpow_one_add_le_self hΦ hR hR1)
  by_cases hrlt : r < R
  · let ε : ℝ≥0 := r / R
    have hε0 : 0 < ε := div_pos hr hR
    have hε1 : ε < 1 := (div_lt_one hR).mpr hrlt
    have hεR : ε * R = r := div_mul_cancel₀ _ hR.ne'
    have hε_inv : ε⁻¹ = R / r := inv_div _ _
    have hlow' := hlow hz hε0 hε1 hR hR1_nn
    rw [hεR, hε_inv] at hlow'
    have hconst : ENNReal.ofReal (min (c : ℝ) 1) * ((R : ℝ≥0∞) / r) ^ (s : ℝ) ≤
        ↑(c * (R / r) ^ (s : ℝ)) := by
      rw [ennreal_mul_div_rpow_eq (le_min c.coe_nonneg zero_le_one) hr s,
        ← ENNReal.ofReal_coe_nnreal]
      push_cast
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left (c : ℝ) 1) (by positivity))
    exact hconst.trans (hlow'.trans (ENat.toENNReal_mono
      (externalCoveringNumber_le_openBallCoveringNumber r _)))
  · have hr_eq : r = R := le_antisymm hr_le_R (not_lt.mp hrlt)
    subst hr_eq
    have hne : (E ∩ ball z (r : ℝ)).Nonempty := ⟨z, hz, mem_ball_self (NNReal.coe_pos.mpr hr)⟩
    have h1_le : (1 : ℝ≥0∞) ≤ (openBallCoveringNumber r (E ∩ ball z r) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono
        (Order.one_le_iff_pos.mpr (openBallCoveringNumber_pos_iff.mpr hne))
    have hdiv1 : ((r : ℝ≥0∞) / r) ^ (s : ℝ) = 1 := by
      rw [ENNReal.div_self (ENNReal.coe_ne_zero.mpr hr.ne') ENNReal.coe_ne_top, ENNReal.one_rpow]
    rw [hdiv1, mul_one]
    exact (ENNReal.ofReal_le_one.mpr (min_le_right (c : ℝ) 1)).trans h1_le

/-- For every dimension function $\Phi$ and every subset $E \subseteq X$,
$\underline{\dim}_{\Phi}(E) \le \underline{\dim}_{\mathrm{B}}(E)$. -/
theorem lowerPhiDimSet_le_lowerBoxDim {Φ : ℝ → ℝ} (_hΦ : IsDimFunction Φ) (E : Set X) :
    lowerPhiDimSet Φ E ≤ lowerBoxDim E := by
  refine iSup₂_le fun d ⟨⟨z₀, hz₀⟩, C₁, hC₁, C₂, hC₂, hlow⟩ ↦ le_iInf₂ fun s ⟨C, hbox⟩ ↦ ?_
  by_contra! hsd
  have hds_pos : 0 < (d : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hsd)
  obtain ⟨R₀, hR₀_pos, hR₀_min⟩ := exists_mem_Ioo_lt_min hC₁
  have hR₀_pow_pos : 0 < (R₀ : ℝ) ^ (1 + Φ R₀) :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR₀_pos) _
  let K : ℝ := ((C : ℝ) + 1) * (2 : ℝ) ^ (s : ℝ) / (C₂ * (R₀ : ℝ) ^ (d : ℝ))
  obtain ⟨U, hU⟩ :=
    eventually_atTop.mp ((tendsto_rpow_atTop hds_pos).eventually_gt_atTop K)
  let δ_r : ℝ := min ((R₀ : ℝ) ^ (1 + Φ R₀) / 2) (1 / (2 * max U 1))
  have hδ_pos : 0 < δ_r := lt_min (half_pos hR₀_pow_pos) (by positivity)
  let δ : ℝ≥0 := Real.toNNReal δ_r
  have hδ0 : 0 < δ := Real.toNNReal_pos.mpr hδ_pos
  obtain ⟨ε, hε0, hεδ, hbox_ε⟩ := hbox.2 hδ0
  have hε_le_δr : (ε : ℝ) ≤ δ_r := by
    have h := NNReal.coe_le_coe.mpr hεδ
    rwa [Real.coe_toNNReal δ_r hδ_pos.le] at h
  have h2ε_pos : 0 < 2 * ε := mul_pos zero_lt_two hε0
  have h2ε_le_pow : ((2 * ε : ℝ≥0) : ℝ) ≤ (R₀ : ℝ) ^ (1 + Φ R₀) := by
    push_cast
    linarith [hε_le_δr.trans (min_le_left _ _)]
  have hcov_le : openBallCoveringNumber (2 * ε) (E ∩ ball z₀ R₀) ≤ coveringNumber ε E :=
    (openBallCoveringNumber_le_externalCoveringNumber_half h2ε_pos _).trans <| by
      rw [mul_div_cancel_left₀ ε two_ne_zero]
      exact (externalCoveringNumber_mono_set inter_subset_left).trans
        (externalCoveringNumber_le_coveringNumber ε E)
  have hchain : ENNReal.ofReal C₂ * ((R₀ : ℝ≥0∞) / (2 * ε : ℝ≥0)) ^ (d : ℝ) ≤
      ↑(C * ε⁻¹ ^ (s : ℝ)) :=
    (hlow hz₀ h2ε_pos hR₀_pos h2ε_le_pow hR₀_min).trans
      ((ENat.toENNReal_mono hcov_le).trans hbox_ε)
  rw [ennreal_mul_div_rpow_eq hC₂.le h2ε_pos d, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at hchain
  push_cast at hchain
  let u : ℝ := (2 * (ε : ℝ))⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (by positivity)
  have hu_ge_U : U ≤ u := by
    have h1 : (ε : ℝ) ≤ 1 / (2 * max U 1) := hε_le_δr.trans (min_le_right _ _)
    have hm : (0 : ℝ) < max U 1 := lt_of_lt_of_le zero_lt_one (le_max_right U 1)
    have h1' : 2 * (ε : ℝ) * max U 1 ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have h2 : max U 1 ≤ (2 * (ε : ℝ))⁻¹ :=
      (le_inv_comm₀ (show (0 : ℝ) < 2 * ε by positivity) hm).mp (by
        calc
          2 * (ε : ℝ) ≤ 1 / max U 1 := (le_div_iff₀ hm).mpr h1'
          _ = (max U 1)⁻¹ := one_div _)
    exact (le_max_left U 1).trans h2
  have hgt : K < u ^ ((d : ℝ) - (s : ℝ)) := hU u hu_ge_U
  have hεinv : (ε : ℝ)⁻¹ = 2 * u := by
    dsimp [u]; field_simp [(NNReal.coe_pos.mpr hε0).ne']
  have hlhs_eq : C₂ * ((R₀ : ℝ) / (2 * (ε : ℝ))) ^ (d : ℝ) =
      (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * u ^ (d : ℝ) := by
    dsimp [u]
    rw [div_eq_mul_inv, Real.mul_rpow R₀.coe_nonneg (inv_nonneg.mpr (by positivity)), mul_assoc]
  have hrhs_eq : (C : ℝ) * ((ε : ℝ)⁻¹) ^ (s : ℝ) =
      ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) * u ^ (s : ℝ) := by
    rw [hεinv, Real.mul_rpow zero_le_two hu_pos.le, mul_assoc]
  rw [hlhs_eq, hrhs_eq] at hchain
  have hle_K : u ^ ((d : ℝ) - (s : ℝ)) ≤ K := by
    rw [Real.rpow_sub hu_pos, div_le_iff₀ (Real.rpow_pos_of_pos hu_pos _)]
    have hden_pos : 0 < C₂ * (R₀ : ℝ) ^ (d : ℝ) := by positivity
    have h1 : u ^ (d : ℝ) ≤ ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) / (C₂ * (R₀ : ℝ) ^ (d : ℝ)) *
        u ^ (s : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    have h2 : ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) / (C₂ * (R₀ : ℝ) ^ (d : ℝ)) ≤ K := by
      dsimp [K]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg zero_le_two _)) hden_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu_pos.le _))
  linarith

private lemma upperBoxDim_le_upperPhiDimSet_aux {Φ : ℝ → ℝ} {E : Set X}
    (hE : TotallyBounded E) : upperBoxDim E ≤ upperPhiDimSet Φ E := by
  refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, hup⟩ ↦ ?_
  obtain ⟨R₀, hR₀_pos, hR₀_min⟩ := exists_mem_Ioo_lt_min hC₁
  obtain ⟨F, hFE, hF_cov⟩ :=
    totallyBounded_exists_finset_ball_centers hE (NNReal.coe_pos.mpr hR₀_pos)
  have hR₀_pow_pos : 0 < (R₀ : ℝ) ^ (1 + Φ R₀) :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR₀_pos) _
  let r₀ : ℝ≥0 := Real.toNNReal ((R₀ : ℝ) ^ (1 + Φ R₀))
  have hr₀_pos : 0 < r₀ := Real.toNNReal_pos.mpr hR₀_pow_pos
  have hr₀_coe : (r₀ : ℝ) = (R₀ : ℝ) ^ (1 + Φ R₀) := Real.coe_toNNReal _ hR₀_pow_pos.le
  obtain ⟨F₀, _, hF₀_cov⟩ :=
    totallyBounded_exists_finset_ball_centers hE (NNReal.coe_pos.mpr (half_pos hr₀_pos))
  have hM₀_le : (coveringNumber r₀ E : ℝ≥0∞) ≤ (F₀.card : ℝ≥0∞) := by
    have hcov_r0 : externalCoveringNumber (r₀ / 2) E ≤ F₀.card :=
      (externalCoveringNumber_le_openBallCoveringNumber (r₀ / 2) E).trans <|
        (openBallCoveringNumber_le_encard (D := (F₀ : Set X)) (by
          simpa using hF₀_cov)).trans_eq (Set.encard_coe_eq_coe_finsetCard F₀)
    have hcov_int : coveringNumber r₀ E ≤ externalCoveringNumber (r₀ / 2) E := by
      simpa only [mul_div_cancel₀ r₀ two_ne_zero] using
        coveringNumber_two_mul_le_externalCoveringNumber (r₀ / 2) E
    simpa using ENat.toENNReal_mono (hcov_int.trans hcov_r0)
  let C_small : ℝ≥0 := (F.card : ℝ≥0) * Real.toNNReal C₂ * (2 * R₀) ^ (d : ℝ)
  let C' : ℝ≥0 := max C_small (F₀.card : ℝ≥0)
  refine upperBoxDim_le_of_hasBoxScaling (C := C') ⟨hE.isBounded, fun ε hε0 hε1 ↦ ?_⟩
  by_cases hε_small : ε / 2 ≤ r₀
  · have hε2_pos : 0 < ε / 2 := half_pos hε0
    have hε2_le_pow : ((ε / 2 : ℝ≥0) : ℝ) ≤ (R₀ : ℝ) ^ (1 + Φ R₀) := by
      rw [← hr₀_coe]; exact_mod_cast hε_small
    have hsub_u : E ⊆ ⋃ x ∈ F, E ∩ ball x (R₀ : ℝ) := fun z hzE ↦ by
      rcases mem_iUnion₂.mp (hF_cov hzE) with ⟨x, hxF, hzx⟩
      exact mem_iUnion₂.mpr ⟨x, hxF, hzE, hzx⟩
    have hcov1 : coveringNumber ε E ≤ openBallCoveringNumber (ε / 2) E := by
      have h1 : coveringNumber ε E ≤ externalCoveringNumber (ε / 2) E := by
        simpa only [mul_div_cancel₀ ε two_ne_zero] using
          coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) E
      exact h1.trans (externalCoveringNumber_le_openBallCoveringNumber (ε / 2) E)
    have hcov2 : (openBallCoveringNumber (ε / 2) E : ℝ≥0∞) ≤
        ∑ x ∈ F, (openBallCoveringNumber (ε / 2) (E ∩ ball x R₀) : ℝ≥0∞) := by
      rw [← toENNReal_finset_sum_enat]
      exact ENat.toENNReal_mono ((openBallCoveringNumber_mono_set hsub_u).trans
        (openBallCoveringNumber_biUnion_le (ε / 2) F _))
    have hsum_le : ∑ x ∈ F, (openBallCoveringNumber (ε / 2) (E ∩ ball x R₀) : ℝ≥0∞) ≤
        (F.card : ℝ≥0∞) * (ENNReal.ofReal C₂ * ((R₀ : ℝ≥0∞) / (ε / 2 : ℝ≥0)) ^ (d : ℝ)) := by
      refine (Finset.sum_le_sum fun x hxF ↦
        hup (hFE x hxF) hε2_pos hR₀_pos hε2_le_pow hR₀_min).trans_eq ?_
      simp
    have hscale : (F.card : ℝ≥0∞) *
          (ENNReal.ofReal C₂ * ((R₀ : ℝ≥0∞) / (ε / 2 : ℝ≥0)) ^ (d : ℝ)) =
        ↑(C_small * ε⁻¹ ^ (d : ℝ)) := by
      rw [ennreal_mul_div_rpow_eq hC₂.le hε2_pos d, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal]
      congr 1
      dsimp [C_small]
      push_cast
      rw [max_eq_left hC₂.le,
        (by rw [div_eq_mul_inv, inv_div]; ring :
          (R₀ : ℝ) / ((ε : ℝ) / 2) = (2 * (R₀ : ℝ)) * (ε : ℝ)⁻¹),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr ε.coe_nonneg)]
      ring
    exact ((ENat.toENNReal_mono hcov1).trans (hcov2.trans hsum_le)).trans <| by
      rw [hscale]
      exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left C_small _) zero_le)
  · push Not at hε_small
    have hcov_r0 : (coveringNumber ε E : ℝ≥0∞) ≤ (F₀.card : ℝ≥0∞) :=
      (ENat.toENNReal_mono (coveringNumber_anti (hε_small.le.trans (NNReal.half_le_self ε)))).trans
        hM₀_le
    have h1_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (d : ℝ) :=
      NNReal.one_le_rpow ((one_le_inv₀ hε0).mpr hε1) d.coe_nonneg
    refine hcov_r0.trans ?_
    rw [← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.mpr <|
      ((le_max_right C_small (F₀.card : ℝ≥0)).trans_eq (mul_one _).symm).trans
        (mul_le_mul_of_nonneg_left h1_le zero_le)

/-- For every totally bounded subset $E \subseteq X$ and every dimension function $\Phi$,
$\overline{\dim}_{\mathrm{B}}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem upperBoxDim_le_upperPhiDimSet {Φ : ℝ → ℝ} (_hΦ : IsDimFunction Φ) {E : Set X}
    (hE : TotallyBounded E) : upperBoxDim E ≤ upperPhiDimSet Φ E :=
  upperBoxDim_le_upperPhiDimSet_aux hE

/-- On any doubling pseudometric space, every bounded subset $E \subseteq X$ satisfies
$\overline{\dim}_{\mathrm{B}}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem upperBoxDim_le_upperPhiDimSet_of_isBounded [IsDoubling X] {Φ : ℝ → ℝ}
    (hΦ : IsDimFunction Φ) {E : Set X} (hE : Bornology.IsBounded E) :
    upperBoxDim E ≤ upperPhiDimSet Φ E :=
  upperBoxDim_le_upperPhiDimSet hΦ (Metric.IsBounded.totallyBounded_of_isDoubling hE)

/-- For every dimension function $\Phi$ and every subset $E \subseteq X$,
$\overline{\dim}_{\Phi}(E) \le \dim_{\mathrm{A}}(E)$. -/
theorem upperPhiDimSet_le_assouadDim {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) (E : Set X) :
    upperPhiDimSet Φ E ≤ assouadDim E := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦
    upperPhiDimSet_le_of_hasUpperPhiDimSet ⟨1, zero_lt_one, ((C : ℝ) + 1) * (2 : ℝ) ^ (s : ℝ),
      by positivity, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right 1 1)
  have hr_le_R : r ≤ R := by
    exact_mod_cast hrR.trans (nnreal_rpow_one_add_le_self hΦ hR hR1)
  have hcov : openBallCoveringNumber r (E ∩ ball z R) ≤
      externalCoveringNumber (r / 2) (E ∩ closedBall z R) :=
    (openBallCoveringNumber_le_externalCoveringNumber_half hr _).trans
      (externalCoveringNumber_mono_set (inter_subset_inter_right E ball_subset_closedBall))
  have hbd := hC hz (half_pos hr) ((NNReal.half_le_self r).trans hr_le_R)
  refine (ENat.toENNReal_mono hcov).trans (hbd.trans ?_)
  rw [ennreal_mul_div_rpow_eq (by positivity) hr s, ← ENNReal.ofReal_coe_nnreal]
  push_cast
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : (R : ℝ) / ((r : ℝ) / 2) = 2 * ((R : ℝ) / r) := by ring
  rw [hdiv, Real.mul_rpow zero_le_two (div_nonneg R.coe_nonneg r.coe_nonneg)]
  have h1 : (C : ℝ) * ((2 : ℝ) ^ (s : ℝ) * ((R : ℝ) / r) ^ (s : ℝ)) =
      ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) * ((R : ℝ) / r) ^ (s : ℝ) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg zero_le_two _)) (by positivity)

/-- For every totally bounded subset $E$ of a metric space and every dimension function $\Phi$,
$\dim_{\mathrm{H}}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem dimH_le_upperPhiDimSet {Y : Type*} [MetricSpace Y] {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    {E : Set Y} (hE : TotallyBounded E) : dimH E ≤ upperPhiDimSet Φ E :=
  (dimH_le_lowerBoxDim E).trans ((lowerBoxDim_le_upperBoxDim E).trans
    (upperBoxDim_le_upperPhiDimSet hΦ hE))

/-- On any doubling metric space, every bounded subset $E$ satisfies
$\dim_{\mathrm{H}}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem dimH_le_upperPhiDimSet_of_isBounded {Y : Type*} [MetricSpace Y] [IsDoubling Y]
    {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {E : Set Y} (hE : Bornology.IsBounded E) :
    dimH E ≤ upperPhiDimSet Φ E :=
  dimH_le_upperPhiDimSet hΦ (Metric.IsBounded.totallyBounded_of_isDoubling hE)

end SetHierarchy

/-! ### Measure--Support and Hausdorff Comparisons (Proposition 2(i)--(ii)) -/

section MeasureComparisons

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Proposition 2(i) (measure-to-support upper bound): for a finite Borel measure $\mu$ and a
dimension function $\Phi$,
$\overline{\dim}_{\Phi}(\mathrm{supp} \mu) \le \overline{\dim}_{\Phi}(\mu)$. -/
theorem upperPhiDimSet_support_le_upperPhiDimMeasure [OpensMeasurableSpace X] {Φ : ℝ → ℝ}
    (hΦ : IsDimFunction Φ) (μ : Measure X) [IsFiniteMeasure μ] :
    upperPhiDimSet Φ μ.support ≤ upperPhiDimMeasure Φ μ := by
  refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, hup⟩ ↦ ?_
  let C₁' : ℝ := min (C₁ / 3) (1 / 3)
  have hC₁' : 0 < C₁' := lt_min (by positivity) (by norm_num)
  refine upperPhiDimSet_le_of_hasUpperPhiDimSet
    ⟨C₁', hC₁', C₂ * (12 : ℝ) ^ (d : ℝ), by positivity, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right _ 1)
  have h3R_lt : ((3 * R : ℝ≥0) : ℝ) < min C₁ 1 := by
    push_cast
    have hlt := hRC.trans_le (min_le_left C₁' 1)
    exact lt_min (by linarith [min_le_left (C₁ / 3) (1 / 3)])
      (by linarith [min_le_right (C₁ / 3) (1 / 3)])
  have h3R1 : ((3 * R : ℝ≥0) : ℝ) < 1 := h3R_lt.trans_le (min_le_right C₁ 1)
  have h3R_pos : 0 < 3 * R := mul_pos (by norm_num) hR
  have hr4_pos : 0 < r / 4 := div_pos hr (by norm_num)
  have hr4_le_3R_pow : ((r / 4 : ℝ≥0) : ℝ) ≤ ((3 * R : ℝ≥0) : ℝ) ^ (1 + Φ (3 * R)) := by
    have hmono : (R : ℝ) ^ (1 + Φ R) ≤ (3 * (R : ℝ)) ^ (1 + Φ (3 * (R : ℝ))) :=
      hΦ.monotoneOn ⟨NNReal.coe_pos.mpr hR, hR1⟩
        ⟨by positivity, by simpa using h3R1⟩ (by linarith [R.coe_nonneg])
    have hr4_le : ((r / 4 : ℝ≥0) : ℝ) ≤ r := by
      push_cast; linarith [r.coe_nonneg]
    exact (hr4_le.trans hrR).trans (by simpa using hmono)
  have hμ_pos : 0 < μ (ball z ((2 * R : ℝ≥0) : ℝ)) :=
    (Measure.mem_support_iff_forall z).mp hz _ (Metric.ball_mem_nhds z (by positivity))
  have hμ_ne_top : μ (ball z ((2 * R : ℝ≥0) : ℝ)) ≠ ⊤ := measure_ne_top μ _
  let B : ℝ := C₂ * (12 : ℝ) ^ (d : ℝ) * ((R : ℝ) / r) ^ (d : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hF_card : ∀ F : Finset X, (F : Set X) ⊆ μ.support ∩ ball z (R : ℝ) →
      IsSeparated ((r / 2 : ℝ≥0) : ℝ≥0∞) (F : Set X) → (F.card : ℝ) ≤ B := by
    intro F hFsub hFsep
    have hdisj : (F : Set X).PairwiseDisjoint (fun x ↦ ball x ((r / 4 : ℝ≥0) : ℝ)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro w hwx hwy
      have hsep_xy : ((r / 2 : ℝ≥0) : ℝ≥0∞) < edist x y := hFsep hx hy hxy
      have hdist_gt : ((r / 2 : ℝ≥0) : ℝ) < dist x y := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep_xy
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).mp hsep_xy
      rw [mem_ball, NNReal.coe_div, NNReal.coe_ofNat] at hwx hwy
      rw [NNReal.coe_div, NNReal.coe_ofNat] at hdist_gt
      have htri := dist_triangle x w y
      rw [dist_comm x w] at htri
      linarith
    have hsub_2R : ⋃ x ∈ F, ball x ((r / 4 : ℝ≥0) : ℝ) ⊆ ball z ((2 * R : ℝ≥0) : ℝ) := by
      intro w hw
      rcases mem_iUnion₂.mp hw with ⟨x, hxF, hwx⟩
      have hx_ball : dist x z < R := (hFsub hxF).2
      have hwx' : dist w x < (r : ℝ) / 4 := by simpa [mem_ball] using hwx
      have hr_le_R : (r : ℝ) ≤ R := hrR.trans (nnreal_rpow_one_add_le_self hΦ hR hR1)
      have hr_lt_4R : (r : ℝ) / 4 < R := by linarith [NNReal.coe_pos.mpr hR]
      rw [mem_ball, NNReal.coe_mul, NNReal.coe_ofNat]
      linarith [dist_triangle w x z]
    have hsum_le : ∑ x ∈ F, μ (ball x ((r / 4 : ℝ≥0) : ℝ)) ≤
        μ (ball z ((2 * R : ℝ≥0) : ℝ)) := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      exact measure_mono hsub_2R
    have hterm : ∀ x ∈ F, μ (ball z ((2 * R : ℝ≥0) : ℝ)) ≤
        ENNReal.ofReal B * μ (ball x ((r / 4 : ℝ≥0) : ℝ)) := by
      intro x hxF
      have hsub_3R : ball z ((2 * R : ℝ≥0) : ℝ) ⊆ ball x ((3 * R : ℝ≥0) : ℝ) := by
        intro w hw
        have hx_ball : dist x z < R := (hFsub hxF).2
        rw [mem_ball, NNReal.coe_mul, NNReal.coe_ofNat] at hw ⊢
        linarith [dist_triangle w z x, dist_comm z x]
      have hup_x := hup (hFsub hxF).1 hr4_pos h3R_pos hr4_le_3R_pow h3R_lt
      have hscale_B : ENNReal.ofReal C₂ * (((3 * R : ℝ≥0) : ℝ≥0∞) / (r / 4 : ℝ≥0)) ^ (d : ℝ) =
          ENNReal.ofReal B := by
        rw [ennreal_mul_div_rpow_eq hC₂.le hr4_pos d]
        congr 1
        dsimp [B]
        have hdiv : ((3 * R : ℝ≥0) : ℝ) / ((r / 4 : ℝ≥0) : ℝ) = 12 * ((R : ℝ) / r) := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_ofNat]
          ring
        rw [show (3 * (R : ℝ)) / ((r : ℝ) / 4) = ((3 * R : ℝ≥0) : ℝ) / ((r / 4 : ℝ≥0) : ℝ) by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_ofNat]]
        rw [hdiv, Real.mul_rpow (by norm_num) (div_nonneg R.coe_nonneg r.coe_nonneg)]
        ring
      rw [hscale_B] at hup_x
      exact (measure_mono hsub_3R).trans hup_x
    have hmul_le : (F.card : ℝ≥0∞) * μ (ball z ((2 * R : ℝ≥0) : ℝ)) ≤
        ENNReal.ofReal B * μ (ball z ((2 * R : ℝ≥0) : ℝ)) := by
      calc
        (F.card : ℝ≥0∞) * μ (ball z ((2 * R : ℝ≥0) : ℝ))
            = ∑ _x ∈ F, μ (ball z ((2 * R : ℝ≥0) : ℝ)) := by simp
        _ ≤ ∑ x ∈ F, ENNReal.ofReal B * μ (ball x ((r / 4 : ℝ≥0) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal B * ∑ x ∈ F, μ (ball x ((r / 4 : ℝ≥0) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal B * μ (ball z ((2 * R : ℝ≥0) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le zero_le
    have hcard_enn : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal B :=
      (ENNReal.mul_le_mul_iff_left hμ_pos.ne' hμ_ne_top).mp hmul_le
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hB_nonneg] at hcard_enn
    exact hcard_enn
  have hpack_le : packingNumber (r / 2) (μ.support ∩ ball z R) ≤ (⌊B⌋₊ : ℕ) :=
    packingNumber_le_of_finset_bound fun F hFsub hFsep ↦
      Nat.le_floor (hF_card F hFsub hFsep)
  have hcov_le : openBallCoveringNumber r (μ.support ∩ ball z R) ≤
      packingNumber (r / 2) (μ.support ∩ ball z R) :=
    (openBallCoveringNumber_le_externalCoveringNumber_half hr _).trans
      ((externalCoveringNumber_le_coveringNumber (r / 2) _).trans
        (coveringNumber_le_packingNumber (r / 2) _))
  have hfloor_le : ((⌊B⌋₊ : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le hB_nonneg)
  have hB_enn : ENNReal.ofReal B =
      ENNReal.ofReal (C₂ * (12 : ℝ) ^ (d : ℝ)) * ((R : ℝ≥0∞) / r) ^ (d : ℝ) := by
    rw [ennreal_mul_div_rpow_eq (by positivity) hr d]
  exact ((ENat.toENNReal_mono (hcov_le.trans hpack_le)).trans (by
    simpa using hfloor_le)).trans_eq hB_enn

/-- Proposition 2(ii): if $\mu$ is a finite measure that is locally doubling on its support with
conull support ($\mu((\mathrm{supp} \mu)^c) = 0$) and $\Phi$ is a dimension function, then
$\underline{\dim}_{\Phi}(\mu) \le \underline{\dim}_{\Phi}(\mathrm{supp} \mu)$. -/
theorem lowerPhiDimMeasure_le_lowerPhiDimSet_support {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    {μ : Measure X} [IsFiniteMeasure μ] (hdoub : IsSupportDoubling μ)
    (hcompl : μ μ.supportᶜ = 0) :
    lowerPhiDimMeasure Φ μ ≤ lowerPhiDimSet Φ μ.support := by
  rcases hdoub with ⟨D, hD, r₀, hr₀, hdoub⟩
  refine iSup₂_le fun d ⟨hμ_ne, C₁, hC₁, C₂, hC₂, hlow⟩ ↦ ?_
  let C₁' : ℝ := min (min (C₁ / 2) (r₀ / 4)) (1 / 2)
  have hC₁' : 0 < C₁' := lt_min (lt_min (half_pos hC₁) (by positivity)) (by norm_num)
  refine le_lowerPhiDimSet_of_hasLowerPhiDimSet
    ⟨hμ_ne, C₁', hC₁', C₂ / D ^ 3, by positivity, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  by_cases hcov_top : openBallCoveringNumber r (μ.support ∩ ball z R) = ⊤
  · simp [hcov_top]
  obtain ⟨S, hS_fin, hS_cov, hS_card⟩ := exists_set_encard_eq_openBallCoveringNumber hcov_top
  classical
  let F : Finset X :=
    hS_fin.toFinset.filter fun y ↦ (μ.support ∩ ball z (R : ℝ) ∩ ball y r).Nonempty
  have hchoose : ∀ y : F, ∃ w : X, w ∈ μ.support ∩ ball z (R : ℝ) ∩ ball y.val r := fun y ↦
    (Finset.mem_filter.mp y.property).2
  choose g hg using hchoose
  have hR_lt_C₁' : (R : ℝ) < C₁' := hRC.trans_le (min_le_left C₁' 1)
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right C₁' 1)
  have h2R_lt : ((2 * R : ℝ≥0) : ℝ) < min C₁ 1 := by
    push_cast
    exact lt_min
      (by linarith [min_le_left (min (C₁ / 2) (r₀ / 4)) (1 / 2), min_le_left (C₁ / 2) (r₀ / 4)])
      (by linarith [min_le_right (min (C₁ / 2) (r₀ / 4)) (1 / 2)])
  have h2R1 : ((2 * R : ℝ≥0) : ℝ) < 1 := h2R_lt.trans_le (min_le_right C₁ 1)
  have h2R_pos : 0 < 2 * R := mul_pos zero_lt_two hR
  have hr_le_R : (r : ℝ) ≤ R := hrR.trans (nnreal_rpow_one_add_le_self hΦ hR hR1)
  have hr_le_2R_pow : (r : ℝ) ≤ ((2 * R : ℝ≥0) : ℝ) ^ (1 + Φ (2 * R)) := by
    have hmono : (R : ℝ) ^ (1 + Φ R) ≤ (2 * (R : ℝ)) ^ (1 + Φ (2 * (R : ℝ))) :=
      hΦ.monotoneOn ⟨NNReal.coe_pos.mpr hR, hR1⟩
        ⟨by positivity, by simpa using h2R1⟩ (by linarith [R.coe_nonneg])
    exact hrR.trans (by simpa using hmono)
  have hball_sub : μ.support ∩ ball z (R : ℝ) ⊆ ⋃ y ∈ F.attach, ball (g y) (2 * (r : ℝ)) := by
    intro w ⟨hw_supp, hw_ball⟩
    rcases mem_iUnion₂.mp (hS_cov ⟨hw_supp, hw_ball⟩) with ⟨y, hyS, hwy⟩
    have hyF : y ∈ F := Finset.mem_filter.mpr
      ⟨hS_fin.mem_toFinset.mpr hyS, ⟨w, ⟨hw_supp, hw_ball⟩, hwy⟩⟩
    let y' : F := ⟨y, hyF⟩
    refine mem_iUnion₂.mpr ⟨y', Finset.mem_attach F y', ?_⟩
    rw [mem_ball] at hwy ⊢
    have hgy : dist (g y') y < r := (hg y').2
    calc
      dist w (g y') ≤ dist w y + dist y (g y') := dist_triangle w y (g y')
      _ = dist w y + dist (g y') y := by rw [dist_comm y (g y')]
      _ < (r : ℝ) + r := add_lt_add hwy hgy
      _ = 2 * r := (two_mul (r : ℝ)).symm
  have hμ_ball_z_eq : μ (ball z (R : ℝ)) ≤ μ (μ.support ∩ ball z (R : ℝ)) := by
    have hsub : ball z (R : ℝ) ⊆ (μ.support ∩ ball z (R : ℝ)) ∪ μ.supportᶜ := fun w hw ↦
      if hws : w ∈ μ.support then Or.inl ⟨hws, hw⟩ else Or.inr hws
    calc
      μ (ball z (R : ℝ)) ≤ μ ((μ.support ∩ ball z (R : ℝ)) ∪ μ.supportᶜ) := measure_mono hsub
      _ ≤ μ (μ.support ∩ ball z (R : ℝ)) + μ μ.supportᶜ := measure_union_le _ _
      _ = μ (μ.support ∩ ball z (R : ℝ)) := by rw [hcompl, add_zero]
  have hμ_le_sum : μ (ball z (R : ℝ)) ≤ ∑ y ∈ F.attach, μ (ball (g y) (2 * (r : ℝ))) :=
    hμ_ball_z_eq.trans ((measure_mono hball_sub).trans (measure_biUnion_finset_le _ _))
  have h4R_lt_r0 : (2 : ℝ) ^ 2 * (R : ℝ) < r₀ := by
    have : (R : ℝ) < r₀ / 4 := lt_of_lt_of_le hR_lt_C₁'
      ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hr_lt_r0 : (r : ℝ) < r₀ := by linarith [R.coe_nonneg]
  have hdoub_z : μ (ball z ((2 : ℝ) ^ 2 * (R : ℝ))) ≤
      ENNReal.ofReal (D ^ 2) * μ (ball z (R : ℝ)) :=
    isSupportDoubling_pow hD hdoub hz (NNReal.coe_pos.mpr hR) 2 h4R_lt_r0
  let A : ℝ≥0∞ := ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ)
  have hterm_le : ∀ y ∈ F.attach,
      A * μ (ball (g y) (2 * (r : ℝ))) ≤ ENNReal.ofReal (D ^ 3) * μ (ball z (R : ℝ)) := by
    intro y _
    have hgy_supp : g y ∈ μ.support := (hg y).1.1
    have hgy_ball : dist (g y) z < R := (hg y).1.2
    have hsub_ball : ball (g y) ((2 * R : ℝ≥0) : ℝ) ⊆ ball z ((2 : ℝ) ^ 2 * (R : ℝ)) := by
      intro w hw
      rw [mem_ball, NNReal.coe_mul, NNReal.coe_ofNat] at hw
      rw [mem_ball]
      have h4R : 3 * (R : ℝ) ≤ (2 : ℝ) ^ 2 * (R : ℝ) := by linarith [R.coe_nonneg]
      linarith [dist_triangle w (g y) z]
    have hdoub_r : μ (ball (g y) (2 * (r : ℝ))) ≤ ENNReal.ofReal D * μ (ball (g y) (r : ℝ)) :=
      hdoub hgy_supp (NNReal.coe_pos.mpr hr) hr_lt_r0
    have hA_le : A ≤ ENNReal.ofReal C₂ * (((2 * R : ℝ≥0) : ℝ≥0∞) / r) ^ (d : ℝ) := by
      dsimp [A]
      refine mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ?_ _) d.coe_nonneg) zero_le
      exact ENNReal.coe_le_coe.mpr (show R ≤ 2 * R by
        calc R = 1 * R := (one_mul R).symm
        _ ≤ 2 * R := mul_le_mul_of_nonneg_right one_le_two zero_le)
    have hlow_y := hlow hgy_supp hr h2R_pos hr_le_2R_pow h2R_lt
    calc
      A * μ (ball (g y) (2 * (r : ℝ)))
          ≤ A * (ENNReal.ofReal D * μ (ball (g y) (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hdoub_r zero_le
      _ = ENNReal.ofReal D * (A * μ (ball (g y) (r : ℝ))) := by ring
      _ ≤ ENNReal.ofReal D *
            (ENNReal.ofReal C₂ * (((2 * R : ℝ≥0) : ℝ≥0∞) / r) ^ (d : ℝ) *
              μ (ball (g y) (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le zero_le) zero_le
      _ ≤ ENNReal.ofReal D * μ (ball (g y) ((2 * R : ℝ≥0) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlow_y zero_le
      _ ≤ ENNReal.ofReal D * μ (ball z ((2 : ℝ) ^ 2 * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_ball) zero_le
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (D ^ 2) * μ (ball z (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hdoub_z zero_le
      _ = ENNReal.ofReal (D ^ 3) * μ (ball z (R : ℝ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le,
              show D * D ^ 2 = D ^ 3 by ring]
  have hmul_chain : A * μ (ball z (R : ℝ)) ≤
      (F.card : ℝ≥0∞) * (ENNReal.ofReal (D ^ 3) * μ (ball z (R : ℝ))) := by
    calc
      A * μ (ball z (R : ℝ))
          ≤ A * ∑ y ∈ F.attach, μ (ball (g y) (2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hμ_le_sum zero_le
      _ = ∑ y ∈ F.attach, A * μ (ball (g y) (2 * (r : ℝ))) := Finset.mul_sum _ _ _
      _ ≤ ∑ _y ∈ F.attach, (ENNReal.ofReal (D ^ 3) * μ (ball z (R : ℝ))) :=
            Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ≥0∞) * (ENNReal.ofReal (D ^ 3) * μ (ball z (R : ℝ))) := by
            simp [Finset.card_attach]
  have hμ_pos : 0 < μ (ball z (R : ℝ)) :=
    (Measure.mem_support_iff_forall z).mp hz _ (Metric.ball_mem_nhds z (NNReal.coe_pos.mpr hR))
  have hμ_ne_top : μ (ball z (R : ℝ)) ≠ ⊤ := measure_ne_top μ _
  have hA_le_card : A ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (D ^ 3) := by
    rw [← mul_assoc] at hmul_chain
    exact (ENNReal.mul_le_mul_iff_left hμ_pos.ne' hμ_ne_top).mp hmul_chain
  have hF_le_cov : (F.card : ℝ≥0∞) ≤ (openBallCoveringNumber r (μ.support ∩ ball z R) : ℝ≥0∞) := by
    have h1 : F.card ≤ hS_fin.toFinset.card := Finset.card_filter_le _ _
    have h2 : (hS_fin.toFinset.card : ℕ∞) = openBallCoveringNumber r (μ.support ∩ ball z R) :=
      hS_fin.encard_eq_coe_toFinset_card.symm.trans hS_card
    calc
      (F.card : ℝ≥0∞) ≤ (hS_fin.toFinset.card : ℝ≥0∞) := Nat.cast_le.mpr h1
      _ = (openBallCoveringNumber r (μ.support ∩ ball z R) : ℝ≥0∞) := by
        simpa using congrArg ENat.toENNReal h2
  have hD3_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (D ^ 3) := ENNReal.ofReal_pos.mpr (by positivity)
  have hD3_ne_top : ENNReal.ofReal (D ^ 3) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv_le : ENNReal.ofReal (C₂ / D ^ 3) * ((R : ℝ≥0∞) / r) ^ (d : ℝ) ≤ (F.card : ℝ≥0∞) := by
    refine (ENNReal.mul_le_mul_iff_left hD3_pos.ne' hD3_ne_top).mp ?_
    calc
      ENNReal.ofReal (C₂ / D ^ 3) * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * ENNReal.ofReal (D ^ 3)
          = (ENNReal.ofReal (C₂ / D ^ 3) * ENNReal.ofReal (D ^ 3)) * ((R : ℝ≥0∞) / r) ^ (d : ℝ) :=
            by ring
      _ = A := by
            rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ C₂ (by positivity)]
      _ ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (D ^ 3) := hA_le_card
  exact hdiv_le.trans hF_le_cov

/-- Proposition 2(i) (Hausdorff lower bound for measures): for a finite Borel measure $\mu$ on a
metric space with $\mu((\mathrm{supp} \mu)^c) = 0$ (automatic in a hereditarily Lindelöf /
second-countable space) and any dimension function $\Phi$,
$\underline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{H}}(\mathrm{supp} \mu)$. -/
theorem lowerPhiDimMeasure_le_dimH_support {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {Φ : ℝ → ℝ} (_hΦ : IsDimFunction Φ) {μ : Measure Y} [IsFiniteMeasure μ]
    (hcompl : μ μ.supportᶜ = 0) :
    lowerPhiDimMeasure Φ μ ≤ dimH μ.support := by
  refine iSup₂_le fun d ⟨⟨x₀, hx₀⟩, C₁, hC₁, C₂, hC₂, hlow⟩ ↦ ?_
  have hμ_supp_ne : μ μ.support ≠ 0 := by
    intro h0
    have hμ_univ : μ univ = 0 := by
      have hsub : (univ : Set Y) ⊆ μ.support ∪ μ.supportᶜ := fun y _ ↦ em (y ∈ μ.support)
      exact le_antisymm
        ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, hcompl, add_zero])))
        zero_le
    have hpos : 0 < μ (ball x₀ 1) :=
      (Measure.mem_support_iff_forall x₀).mp hx₀ _ (Metric.ball_mem_nhds x₀ zero_lt_one)
    exact hpos.ne' (le_antisymm ((measure_mono (subset_univ _)).trans hμ_univ.le) zero_le)
  obtain ⟨R₀, hR₀_pos, hR₀_min⟩ := exists_mem_Ioo_lt_min hC₁
  have hR₀_pow_pos : 0 < (R₀ : ℝ) ^ (1 + Φ R₀) :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR₀_pos) _
  have hball_bound : ∀ x ∈ μ.support, ∃ K > 0,
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), μ (ball x r) ≤ ENNReal.ofReal (K * r ^ (d : ℝ)) := by
    intro x hx
    let M : ℝ := (μ univ).toReal + 1
    let K : ℝ := M / (C₂ * (R₀ : ℝ) ^ (d : ℝ))
    refine ⟨K, by positivity, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR₀_pow_pos] with r ⟨hr0, hr_lt⟩
    let r_nn : ℝ≥0 := Real.toNNReal r
    have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hr0
    have hr_nn_coe : (r_nn : ℝ) = r := Real.coe_toNNReal r hr0.le
    have hlow_x := hlow hx hr_nn_pos hR₀_pos (by rw [hr_nn_coe]; exact hr_lt.le) hR₀_min
    rw [hr_nn_coe] at hlow_x
    have hμ_le_M : μ (ball x (R₀ : ℝ)) ≤ ENNReal.ofReal M := by
      calc
        μ (ball x (R₀ : ℝ)) ≤ μ univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
    have hcoeff : ENNReal.ofReal C₂ * ((R₀ : ℝ≥0∞) / r_nn) ^ (d : ℝ) =
        ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) := by
      rw [ennreal_mul_div_rpow_eq hC₂.le hr_nn_pos d, hr_nn_coe]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow R₀.coe_nonneg (inv_nonneg.mpr hr0.le),
        Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, mul_assoc]
    rw [hcoeff] at hlow_x
    have hpos_c : 0 < C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) := by positivity
    have hmul_le : ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) * μ (ball x r) ≤
        ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) *
          ENNReal.ofReal (K * r ^ (d : ℝ)) := by
      refine hlow_x.trans (hμ_le_M.trans_eq ?_)
      rw [← ENNReal.ofReal_mul hpos_c.le]
      congr 1
      dsimp [K]
      have hr_cancel : r ^ (-(d : ℝ)) * r ^ (d : ℝ) = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      have hden_ne : C₂ * (R₀ : ℝ) ^ (d : ℝ) ≠ 0 := by positivity
      calc
        M = (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * (M / (C₂ * (R₀ : ℝ) ^ (d : ℝ))) * 1 := by
              field_simp [hden_ne]
        _ = (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * (M / (C₂ * (R₀ : ℝ) ^ (d : ℝ))) *
              (r ^ (-(d : ℝ)) * r ^ (d : ℝ)) := by rw [hr_cancel]
        _ = C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) *
              (M / (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * r ^ (d : ℝ)) := by ring
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos_c).ne'
      ENNReal.ofReal_ne_top).mp hmul_le
  simpa only [ENNReal.ofReal_coe_nnreal] using
    MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμ_supp_ne hball_bound

/-- Proposition 2(i) (Hausdorff upper bound via upper $\Phi$-dimension of a measure): for a finite
Borel measure $\mu$ on a metric space with totally bounded support and any dimension function
$\Phi$, $\dim_{\mathrm{H}}(\mathrm{supp} \mu) \le \overline{\dim}_{\Phi}(\mu)$. -/
theorem dimH_support_le_upperPhiDimMeasure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {μ : Measure Y}
    [IsFiniteMeasure μ] (hsupp : TotallyBounded μ.support) :
    dimH μ.support ≤ upperPhiDimMeasure Φ μ :=
  (dimH_le_upperPhiDimSet hΦ hsupp).trans (upperPhiDimSet_support_le_upperPhiDimMeasure hΦ μ)

end MeasureComparisons

/-! ### Quasi-Assouad and Upper Box-Dimension Limits (Proposition 2(iii)--(iv)) -/

section QuasiAndBoxLimits

variable {X : Type*} [PseudoMetricSpace X]

private lemma rpow_one_add_inv_sub_one_le_of_tendsto_zero {Φ : ℝ → ℝ}
    {θ δ C₁ : ℝ} {R : ℝ≥0} (hR : 0 < R)
    (hδ : Ioc 0 δ ⊆ {x | Φ x < 1 / θ - 1}) (hRC : (R : ℝ) < min (min C₁ δ) 1) :
    (R : ℝ) ^ (1 + (1 / θ - 1)) ≤ (R : ℝ) ^ (1 + Φ R) ∧ (R : ℝ) < min C₁ 1 := by
  have hR_le_δ : (R : ℝ) ≤ δ := ((hRC.trans_le (min_le_left _ 1)).trans_le (min_le_right C₁ δ)).le
  have hΦ_le : Φ R ≤ 1 / θ - 1 := (hδ ⟨NNReal.coe_pos.mpr hR, hR_le_δ⟩).le
  have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right _ 1)
  have hpow : (R : ℝ) ^ (1 + (1 / θ - 1)) ≤ (R : ℝ) ^ (1 + Φ R) :=
    Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR) hR1.le (add_le_add_right hΦ_le 1)
  have hRC₁ : (R : ℝ) < min C₁ 1 :=
    lt_min ((hRC.trans_le (min_le_left _ 1)).trans_le (min_le_left C₁ δ)) hR1
  exact ⟨hpow, hRC₁⟩

/-- Helper: if $\Phi(t) \to 0$ as $t \to 0^+$, then for every $\theta \in (0, 1)$,
$\underline{\dim}_{\Phi}(E) \le \underline{\dim}_{1/\theta - 1}(E)$. -/
private lemma lowerPhiDimSet_le_const_of_tendsto_zero {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (E : Set X) :
    lowerPhiDimSet Φ E ≤ lowerPhiDimSet (fun _ ↦ 1 / θ - 1) E := by
  have hc_pos : 0 < 1 / θ - 1 := sub_pos.mpr (by rw [one_div]; exact (one_lt_inv₀ hθ.1).mpr hθ.2)
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (gt_mem_nhds hc_pos))
  refine iSup₂_le fun d ⟨hE, C₁, hC₁, C₂, hC₂, hlow⟩ ↦
    le_lowerPhiDimSet_of_hasLowerPhiDimSet
      ⟨hE, min C₁ δ, lt_min hC₁ hδ0, C₂, hC₂, fun z hz r R hr hR hrR hRC ↦ ?_⟩
  obtain ⟨hpow, hRC₁⟩ := rpow_one_add_inv_sub_one_le_of_tendsto_zero hR hδ hRC
  exact hlow hz hr hR (hrR.trans hpow) hRC₁

/-- Proposition 2(iii) (lower set case): if $\Phi(t) \to 0$ as $t \to 0^+$, then
$\underline{\dim}_{\Phi}(E) \le \dim_{\mathrm{qL}}(E)$. -/
theorem lowerPhiDimSet_le_quasiLowerDimSet {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0))
    (E : Set X) : lowerPhiDimSet Φ E ≤ quasiLowerDimSet E :=
  le_quasiLowerDimSet_iff.mpr fun _ hθ ↦ lowerPhiDimSet_le_const_of_tendsto_zero hlim hθ E

/-- Helper: for a totally bounded set $E$, $\theta \in (0, 1)$, and $\Phi$ with $\Phi(t) \to 0$ as
$t \to 0^+$, $\overline{\dim}_{\mathrm{A}}^{\theta}(E) \le \overline{\dim}_{\Phi}(E)$. -/
private lemma upperAssouadSpectrum_le_upperPhiDimSet_of_tendsto_zero {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {E : Set X}
    (hE : TotallyBounded E) : upperAssouadSpectrum θ E ≤ upperPhiDimSet Φ E := by
  have hc_pos : 0 < 1 / θ - 1 := sub_pos.mpr (by rw [one_div]; exact (one_lt_inv₀ hθ.1).mpr hθ.2)
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (gt_mem_nhds hc_pos))
  refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, hup⟩ ↦ ?_
  let η_r : ℝ := min (min (C₁ / 3) (δ / 3)) (1 / 3)
  have hη_pos : 0 < η_r :=
    lt_min (lt_min (div_pos hC₁ (by norm_num)) (div_pos hδ0 (by norm_num))) (by norm_num)
  let η : ℝ≥0 := Real.toNNReal η_r
  have hη0 : 0 < η := Real.toNNReal_pos.mpr hη_pos
  have hη_coe : (η : ℝ) = η_r := Real.coe_toNNReal η_r hη_pos.le
  obtain ⟨F, hFE, hF_cov⟩ := totallyBounded_exists_finset_ball_centers hE (NNReal.coe_pos.mpr hη0)
  have hη_pow0 : 0 < (η : ℝ) ^ θ⁻¹ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hη0) _
  let r₀ : ℝ≥0 := Real.toNNReal ((η : ℝ) ^ θ⁻¹)
  have hr₀0 : 0 < r₀ := Real.toNNReal_pos.mpr hη_pow0
  have hr₀_coe : (r₀ : ℝ) = (η : ℝ) ^ θ⁻¹ := Real.coe_toNNReal _ hη_pow0.le
  obtain ⟨F₀, _, hF₀_cov⟩ := totallyBounded_exists_finset_ball_centers hE (NNReal.coe_pos.mpr hr₀0)
  have hM₀_le : (externalCoveringNumber r₀ E : ℝ≥0∞) ≤ (F₀.card : ℝ≥0∞) := by
    have hcov : externalCoveringNumber r₀ E ≤ F₀.card :=
      (externalCoveringNumber_le_openBallCoveringNumber r₀ E).trans <|
        (openBallCoveringNumber_le_encard (D := (F₀ : Set X)) (by
          simpa using hF₀_cov)).trans_eq (Set.encard_coe_eq_coe_finsetCard F₀)
    simpa using ENat.toENNReal_mono hcov
  let C_loc : ℝ≥0 := Real.toNNReal C₂ * (2 : ℝ≥0) ^ (d : ℝ)
  let C' : ℝ≥0 := max (max C_loc ((F.card : ℝ≥0) * C_loc)) (F₀.card : ℝ≥0)
  have hloc_bound : ∀ ⦃x : X⦄, x ∈ E → ∀ ⦃r R : ℝ≥0⦄,
      0 < r → (r : ℝ) ≤ (R : ℝ) ^ θ⁻¹ → R ≤ η →
      (openBallCoveringNumber r (E ∩ ball x (2 * R : ℝ≥0)) : ℝ≥0∞) ≤
        ↑(C_loc * (R / r) ^ (d : ℝ)) := by
    intro x hx r R hr0 hrR hRη
    have hR0 : 0 < R := pos_iff_ne_zero.mpr fun h0 ↦ by
      subst h0
      rw [NNReal.coe_zero, Real.zero_rpow (inv_ne_zero hθ.1.ne')] at hrR
      exact not_le_of_gt (NNReal.coe_pos.mpr hr0) hrR
    have h2R_pos : 0 < 2 * R := mul_pos zero_lt_two hR0
    have hR_le_ηr : (R : ℝ) ≤ η_r := by rw [← hη_coe]; exact_mod_cast hRη
    have h2R_lt_C₁ : ((2 * R : ℝ≥0) : ℝ) < min C₁ 1 := by
      push_cast
      refine lt_min ?_ ?_
      · have h1 : (R : ℝ) ≤ C₁ / 3 := hR_le_ηr.trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith
      · have h1 : (R : ℝ) ≤ 1 / 3 := hR_le_ηr.trans (min_le_right _ _)
        linarith
    have h2R_le_δ : ((2 * R : ℝ≥0) : ℝ) ≤ δ := by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]
      have h1 : (R : ℝ) ≤ δ / 3 := hR_le_ηr.trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith [show (0 : ℝ) < δ from hδ0]
    have h2R1 : ((2 * R : ℝ≥0) : ℝ) < 1 := h2R_lt_C₁.trans_le (min_le_right C₁ 1)
    have hΦ_le : Φ (2 * R : ℝ≥0) ≤ 1 / θ - 1 := (hδ ⟨NNReal.coe_pos.mpr h2R_pos, h2R_le_δ⟩).le
    have hr_le_2R_pow : (r : ℝ) ≤ ((2 * R : ℝ≥0) : ℝ) ^ (1 + Φ (2 * R : ℝ≥0)) := by
      have h1 : (R : ℝ) ^ θ⁻¹ ≤ ((2 * R : ℝ≥0) : ℝ) ^ θ⁻¹ :=
        Real.rpow_le_rpow R.coe_nonneg (by push_cast; linarith [R.coe_nonneg])
          (inv_nonneg.mpr hθ.1.le)
      have h2 : ((2 * R : ℝ≥0) : ℝ) ^ θ⁻¹ ≤ ((2 * R : ℝ≥0) : ℝ) ^ (1 + Φ (2 * R : ℝ≥0)) :=
        Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr h2R_pos) h2R1.le
          (by rw [one_div] at hΦ_le; linarith)
      exact (hrR.trans h1).trans h2
    have hbd := hup hx hr0 h2R_pos hr_le_2R_pow h2R_lt_C₁
    refine hbd.trans_eq ?_
    rw [ennreal_mul_div_rpow_eq hC₂.le hr0 d, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    dsimp [C_loc]
    rw [max_eq_left hC₂.le, mul_div_assoc,
      Real.mul_rpow zero_le_two (div_nonneg R.coe_nonneg r.coe_nonneg)]
    ring
  refine upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling (C := C')
    ⟨hE.isBounded, fun x hx r R hr0 hrR hR1 ↦ ?_⟩
  have hrR_real : (r : ℝ) ≤ (R : ℝ) ^ θ⁻¹ := by exact_mod_cast hrR
  have hR0 : 0 < R := pos_iff_ne_zero.mpr fun h0 ↦ by
    subst h0
    rw [NNReal.coe_zero, Real.zero_rpow (inv_ne_zero hθ.1.ne')] at hrR_real
    exact not_le_of_gt (NNReal.coe_pos.mpr hr0) hrR_real
  by_cases hRη : R ≤ η
  · have hcov : externalCoveringNumber r (E ∩ closedBall x R) ≤
        openBallCoveringNumber r (E ∩ ball x (2 * R : ℝ≥0)) :=
      (externalCoveringNumber_le_openBallCoveringNumber r _).trans
        (openBallCoveringNumber_mono_set (inter_subset_inter_right E
          (closedBall_subset_ball (by
            rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith [NNReal.coe_pos.mpr hR0]))))
    exact ((ENat.toENNReal_mono hcov).trans (hloc_bound hx hr0 hrR_real hRη)).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) zero_le))
  · push Not at hRη
    by_cases hr_big : r₀ < r
    · have hcov_r0 : (externalCoveringNumber r (E ∩ closedBall x R) : ℝ≥0∞) ≤ (F₀.card : ℝ≥0∞) :=
        (ENat.toENNReal_mono ((externalCoveringNumber_anti hr_big.le).trans
          (externalCoveringNumber_mono_set inter_subset_left))).trans hM₀_le
      have hr_le_R : r ≤ R := by
        exact_mod_cast hrR_real.trans
          ((Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) (by exact_mod_cast hR1)
            ((one_le_inv₀ hθ.1).mpr hθ.2.le)).trans_eq (Real.rpow_one _))
      have h1_le : (1 : ℝ≥0) ≤ (R / r) ^ (d : ℝ) :=
        NNReal.one_le_rpow ((one_le_div hr0).mpr hr_le_R) d.coe_nonneg
      refine hcov_r0.trans ?_
      rw [← ENNReal.coe_natCast]
      exact ENNReal.coe_le_coe.mpr <|
        ((le_max_right _ (F₀.card : ℝ≥0)).trans_eq (mul_one _).symm).trans
          (mul_le_mul_of_nonneg_left h1_le zero_le)
    · push Not at hr_big
      have hr_le_η_pow : (r : ℝ) ≤ (η : ℝ) ^ θ⁻¹ := by rw [← hr₀_coe]; exact_mod_cast hr_big
      have hsub_u : E ∩ closedBall x (R : ℝ) ⊆ ⋃ a ∈ F, E ∩ ball a ((2 * η : ℝ≥0) : ℝ) :=
        fun z ⟨hzE, _⟩ ↦ by
          rcases mem_iUnion₂.mp (hF_cov hzE) with ⟨a, haF, hza⟩
          refine mem_iUnion₂.mpr ⟨a, haF, hzE, ?_⟩
          exact ball_subset_ball (by push_cast; linarith [η.coe_nonneg]) hza
      have hcov_u : (externalCoveringNumber r (E ∩ closedBall x R) : ℝ≥0∞) ≤
          ∑ a ∈ F, (openBallCoveringNumber r (E ∩ ball a (2 * η : ℝ≥0)) : ℝ≥0∞) := by
        rw [← toENNReal_finset_sum_enat]
        exact ENat.toENNReal_mono ((externalCoveringNumber_le_openBallCoveringNumber r _).trans
          ((openBallCoveringNumber_mono_set hsub_u).trans
            (openBallCoveringNumber_biUnion_le r F _)))
      have hsum_le : ∑ a ∈ F, (openBallCoveringNumber r (E ∩ ball a (2 * η : ℝ≥0)) : ℝ≥0∞) ≤
          ↑(((F.card : ℝ≥0) * C_loc) * (η / r) ^ (d : ℝ)) := by
        have h1 : ∑ a ∈ F, (openBallCoveringNumber r (E ∩ ball a (2 * η : ℝ≥0)) : ℝ≥0∞) ≤
            ∑ _a ∈ F, (↑(C_loc * (η / r) ^ (d : ℝ)) : ℝ≥0∞) :=
          Finset.sum_le_sum fun a haF ↦ hloc_bound (hFE a haF) hr0 hr_le_η_pow le_rfl
        refine h1.trans_eq ?_
        simp [mul_assoc, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      have hdiv_mono : (η / r) ^ (d : ℝ) ≤ (R / r) ^ (d : ℝ) :=
        NNReal.rpow_le_rpow (div_le_div_of_nonneg_right hRη.le zero_le) d.coe_nonneg
      exact (hcov_u.trans hsum_le).trans (ENNReal.coe_le_coe.mpr
        (mul_le_mul ((le_max_right C_loc _).trans (le_max_left _ _)) hdiv_mono zero_le zero_le))

/-- Proposition 2(iii) (upper set case): for a totally bounded set $E$ and $\Phi$ with
$\Phi(t) \to 0$ as $t \to 0^+$, $\dim_{\mathrm{qA}}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem quasiAssouadDim_le_upperPhiDimSet {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0))
    {E : Set X} (hE : TotallyBounded E) : quasiAssouadDim E ≤ upperPhiDimSet Φ E :=
  quasiAssouadDim_le_iff.mpr fun _ hθ ↦
    upperAssouadSpectrum_le_upperPhiDimSet_of_tendsto_zero hlim hθ hE

/-- Bounded specialization of `Metric.quasiAssouadDim_le_upperPhiDimSet` on a doubling space. -/
theorem quasiAssouadDim_le_upperPhiDimSet_of_isBounded [IsDoubling X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) {E : Set X} (hE : Bornology.IsBounded E) :
    quasiAssouadDim E ≤ upperPhiDimSet Φ E :=
  quasiAssouadDim_le_upperPhiDimSet hlim (Metric.IsBounded.totallyBounded_of_isDoubling hE)

/-- Proposition 2(iii) (lower measure case): if $\Phi(t) \to 0$ as $t \to 0^+$, then
$\underline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{qL}}(\mu)$. -/
theorem lowerPhiDimMeasure_le_quasiLowerDimMeasure [MeasurableSpace X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (μ : Measure X) :
    lowerPhiDimMeasure Φ μ ≤ quasiLowerDimMeasure μ := by
  refine le_quasiLowerDimMeasure_iff.mpr fun θ hθ ↦ ?_
  have hc_pos : 0 < 1 / θ - 1 := sub_pos.mpr (by rw [one_div]; exact (one_lt_inv₀ hθ.1).mpr hθ.2)
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (gt_mem_nhds hc_pos))
  refine iSup₂_le fun d ⟨hμ, C₁, hC₁, C₂, hC₂, hlow⟩ ↦
    le_lowerPhiDimMeasure_of_hasLowerPhiDimMeasure
      ⟨hμ, min C₁ δ, lt_min hC₁ hδ0, C₂, hC₂, fun x hx r R hr hR hrR hRC ↦ ?_⟩
  obtain ⟨hpow, hRC₁⟩ := rpow_one_add_inv_sub_one_le_of_tendsto_zero hR hδ hRC
  exact hlow hx hr hR (hrR.trans hpow) hRC₁

/-- Proposition 2(iii) (upper measure case): if $\Phi(t) \to 0$ as $t \to 0^+$, then
$\dim_{\mathrm{qA}}(\mu) \le \overline{\dim}_{\Phi}(\mu)$. -/
theorem quasiAssouadDimMeasure_le_upperPhiDimMeasure [MeasurableSpace X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (μ : Measure X) :
    quasiAssouadDimMeasure μ ≤ upperPhiDimMeasure Φ μ := by
  refine quasiAssouadDimMeasure_le_iff.mpr fun θ hθ ↦ ?_
  have hc_pos : 0 < 1 / θ - 1 := sub_pos.mpr (by rw [one_div]; exact (one_lt_inv₀ hθ.1).mpr hθ.2)
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (gt_mem_nhds hc_pos))
  refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, hup⟩ ↦
    upperPhiDimMeasure_le_of_hasUpperPhiDimMeasure
      ⟨min C₁ δ, lt_min hC₁ hδ0, C₂, hC₂, fun x hx r R hr hR hrR hRC ↦ ?_⟩
  obtain ⟨hpow, hRC₁⟩ := rpow_one_add_inv_sub_one_le_of_tendsto_zero hR hδ hRC
  exact hup hx hr hR (hrR.trans hpow) hRC₁

/-- If $\Phi : \mathbb{R} \to \mathbb{R}$ satisfies $\Phi(t) \to \infty$ as $t \to 0^+$ and
$E \subseteq X$ is totally bounded, then
$\overline{\dim}_{\Phi}(E) = \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem upperPhiDimSet_eq_upperBoxDim_of_tendsto_atTop {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) atTop) {E : Set X} (hE : TotallyBounded E) :
    upperPhiDimSet Φ E = upperBoxDim E := by
  refine le_antisymm ?_ (upperBoxDim_le_upperPhiDimSet_aux hE)
  refine le_iInf₂ fun s ⟨C, hbox⟩ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε0 _ ↦ ?_
  let M : ℝ := (s : ℝ) / (ε : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (eventually_ge_atTop M))
  have hupper : HasUpperPhiDimSet Φ (s + ε) E := by
    refine ⟨δ, hδ0, ((C : ℝ) + 1) * (2 : ℝ) ^ (s : ℝ), by positivity,
      fun z _ r R hr hR hrR hRC ↦ ?_⟩
    have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right δ 1)
    have hR_le_δ : (R : ℝ) ≤ δ := (hRC.trans_le (min_le_left δ 1)).le
    have hΦ_ge : M ≤ Φ R := hδ ⟨NNReal.coe_pos.mpr hR, hR_le_δ⟩
    have hr_le_R : (r : ℝ) ≤ R := hrR.trans <|
      (Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR) hR1.le
        (by linarith)).trans_eq (Real.rpow_one _)
    have hr2_pos : 0 < r / 2 := half_pos hr
    have hr2_le1 : r / 2 ≤ 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith [r.coe_nonneg]
    have hcov : openBallCoveringNumber r (E ∩ ball z R) ≤ coveringNumber (r / 2) E :=
      (openBallCoveringNumber_le_externalCoveringNumber_half hr _).trans
        ((externalCoveringNumber_mono_set inter_subset_left).trans
          (externalCoveringNumber_le_coveringNumber (r / 2) E))
    have hbox_bd := hbox.2 hr2_pos hr2_le1
    have hR_pow_le_ratio : ((r : ℝ)⁻¹) ^ (s : ℝ) ≤ ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ)) := by
      have h1 : (r : ℝ) ≤ (R : ℝ) ^ (1 + M) :=
        hrR.trans (Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR) hR1.le
          (add_le_add_right hΦ_ge 1))
      have hdiv_ge1 : (1 : ℝ) ≤ (R : ℝ) / r :=
        (one_le_div (NNReal.coe_pos.mpr hr)).mpr hr_le_R
      have hRinv_M : ((R : ℝ)⁻¹) ^ M ≤ (R : ℝ) / r := by
        rw [Real.inv_rpow R.coe_nonneg, ← Real.rpow_neg R.coe_nonneg,
          le_div_iff₀ (NNReal.coe_pos.mpr hr)]
        calc
          (R : ℝ) ^ (-M) * r ≤ (R : ℝ) ^ (-M) * (R : ℝ) ^ (1 + M) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg R.coe_nonneg _)
          _ = R := by
            rw [← Real.rpow_add (NNReal.coe_pos.mpr hR),
              show (-M + (1 + M) : ℝ) = 1 by ring, Real.rpow_one]
      have hRinv_s : ((R : ℝ)⁻¹) ^ (s : ℝ) ≤ ((R : ℝ) / r) ^ (ε : ℝ) := by
        have hsM : (s : ℝ) / M ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hM_pos]
          dsimp [M]
          have hε_pos_r : (0 : ℝ) < ε := hε0
          have h1' : (ε : ℝ) * ((s : ℝ) / (ε : ℝ) + 1) = (s : ℝ) + (ε : ℝ) := by
            field_simp [hε_pos_r.ne']
          linarith
        calc
          ((R : ℝ)⁻¹) ^ (s : ℝ)
              = (((R : ℝ)⁻¹) ^ M) ^ ((s : ℝ) / M) := by
                rw [← Real.rpow_mul (inv_nonneg.mpr R.coe_nonneg), mul_div_cancel₀ _ hM_pos.ne']
          _ ≤ ((R : ℝ) / r) ^ ((s : ℝ) / M) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr R.coe_nonneg) _) hRinv_M
                  (div_nonneg s.coe_nonneg hM_pos.le)
          _ ≤ ((R : ℝ) / r) ^ (ε : ℝ) := Real.rpow_le_rpow_of_exponent_le hdiv_ge1 hsM
      calc
        ((r : ℝ)⁻¹) ^ (s : ℝ)
            = ((R : ℝ) / r * (R : ℝ)⁻¹) ^ (s : ℝ) := by
              congr 1; field_simp [(NNReal.coe_pos.mpr hR).ne']
        _ = ((R : ℝ) / r) ^ (s : ℝ) * ((R : ℝ)⁻¹) ^ (s : ℝ) :=
              Real.mul_rpow (div_nonneg R.coe_nonneg r.coe_nonneg) (inv_nonneg.mpr R.coe_nonneg)
        _ ≤ ((R : ℝ) / r) ^ (s : ℝ) * ((R : ℝ) / r) ^ (ε : ℝ) :=
              mul_le_mul_of_nonneg_left hRinv_s (Real.rpow_nonneg (by positivity) _)
        _ = ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ)) :=
              (Real.rpow_add (div_pos (NNReal.coe_pos.mpr hR) (NNReal.coe_pos.mpr hr)) _ _).symm
    refine (ENat.toENNReal_mono hcov).trans (hbox_bd.trans ?_)
    rw [ennreal_mul_div_rpow_eq (by positivity) hr (s + ε), ← ENNReal.ofReal_coe_nnreal]
    push_cast
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv2 : ((r : ℝ) / 2)⁻¹ = 2 * (r : ℝ)⁻¹ := by
      rw [inv_div, div_eq_mul_inv]
    rw [hinv2, Real.mul_rpow zero_le_two (inv_nonneg.mpr r.coe_nonneg)]
    calc
      (C : ℝ) * ((2 : ℝ) ^ (s : ℝ) * ((r : ℝ)⁻¹) ^ (s : ℝ))
          = ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) * ((r : ℝ)⁻¹) ^ (s : ℝ) := by ring
      _ ≤ (((C : ℝ) + 1) * (2 : ℝ) ^ (s : ℝ)) * ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg zero_le_two _))
            hR_pow_le_ratio (Real.rpow_nonneg (inv_nonneg.mpr r.coe_nonneg) _) (by positivity)
  simpa only [ENNReal.coe_add] using upperPhiDimSet_le_of_hasUpperPhiDimSet hupper

/-- Bounded specialization of `Metric.upperPhiDimSet_eq_upperBoxDim_of_tendsto_atTop` on a
doubling pseudometric space. -/
theorem upperPhiDimSet_eq_upperBoxDim_of_isBounded_of_tendsto_atTop [IsDoubling X]
    {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) atTop) {E : Set X}
    (hE : Bornology.IsBounded E) : upperPhiDimSet Φ E = upperBoxDim E :=
  upperPhiDimSet_eq_upperBoxDim_of_tendsto_atTop hlim
    (Metric.IsBounded.totallyBounded_of_isDoubling hE)

end QuasiAndBoxLimits

/-! ### Concrete Witnesses on `[0, 1]` -/

section ConcreteWitnesses

/-- The upper $\Phi$-dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$ for every dimension
function $\Phi$. -/
theorem upperPhiDimSet_Icc_zero_one {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    upperPhiDimSet Φ (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm
    ((upperPhiDimSet_le_assouadDim hΦ _).trans_eq assouadDim_Icc_zero_one)
    (upperBoxDim_Icc_zero_one ▸
      upperBoxDim_le_upperPhiDimSet_of_isBounded hΦ (Metric.isBounded_Icc (0 : ℝ) 1))

/-- The lower $\Phi$-dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$ for every dimension
function $\Phi$. -/
theorem lowerPhiDimSet_Icc_zero_one {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    lowerPhiDimSet Φ (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm
    ((lowerPhiDimSet_le_lowerBoxDim hΦ _).trans_eq lowerBoxDim_Icc_zero_one)
    (lowerDim_Icc_zero_one ▸ lowerDim_le_lowerPhiDimSet hΦ _)

/-- The support of Lebesgue measure restricted to $[0, 1]$ is $[0, 1]$. -/
private lemma support_volume_restrict_Icc_zero_one :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).support = Icc (0 : ℝ) 1 := by
  refine subset_antisymm ?_ ?_
  · exact Measure.support_subset_of_isClosed isClosed_Icc
      (ae_restrict_mem measurableSet_Icc)
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hball)
    rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo]
    let a : ℝ := max (x - r) 0
    let b : ℝ := min (x + r) 1
    have hab : a < b := lt_min
      (max_lt (by linarith) (by linarith [hx.1]))
      (max_lt (by linarith [hx.2]) zero_lt_one)
    have hsub : Ioo a b ⊆ Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1 := fun y hy ↦
      ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩,
       ⟨(le_max_right _ _).trans hy.1.le, hy.2.le.trans (min_le_right _ _)⟩⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
      (measure_mono hsub)

/-- Quantitative ball-mass bounds for Lebesgue measure restricted to $[0, 1]$: for every
$x \in [0, 1]$ and $r \in (0, 1]$,
$r / 2 \le (\mathrm{vol}|_{[0,1]})(B(x, r)) \le 2 r$. -/
private lemma volume_restrict_Icc_ball_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r / 2) ≤ (volume.restrict (Icc (0 : ℝ) 1)) (ball x r) ∧
      (volume.restrict (Icc (0 : ℝ) 1)) (ball x r) ≤ ENNReal.ofReal (2 * r) := by
  rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo]
  constructor
  · by_cases hmid : x ≤ 1 / 2
    · have hsub : Ioo x (x + r / 2) ⊆ Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
         ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩⟩
      calc
        ENNReal.ofReal (r / 2) = ENNReal.ofReal ((x + r / 2) - x) := by ring_nf
        _ = volume (Ioo x (x + r / 2)) := Real.volume_Ioo.symm
        _ ≤ volume (Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1) := measure_mono hsub
    · push Not at hmid
      have hsub : Ioo (x - r / 2) x ⊆ Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
         ⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩⟩
      calc
        ENNReal.ofReal (r / 2) = ENNReal.ofReal (x - (x - r / 2)) := by ring_nf
        _ = volume (Ioo (x - r / 2) x) := Real.volume_Ioo.symm
        _ ≤ volume (Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1) := measure_mono hsub
  · calc
      volume (Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1)
          ≤ volume (Ioo (x - r) (x + r)) := measure_mono inter_subset_left
      _ = ENNReal.ofReal ((x + r) - (x - r)) := Real.volume_Ioo
      _ = ENNReal.ofReal (2 * r) := by ring_nf

/-- Lebesgue measure restricted to $[0, 1]$ is finite. -/
private lemma isFiniteMeasure_volume_restrict_Icc :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- Lebesgue measure restricted to $[0, 1]$ is locally doubling on its support. -/
private lemma isSupportDoubling_volume_restrict_Icc :
    IsSupportDoubling ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨8, by norm_num, 1 / 2, by norm_num, fun x hx r hr0 hr1 ↦ ?_⟩
  rw [support_volume_restrict_Icc_zero_one] at hx
  have h1 := (volume_restrict_Icc_ball_bounds hx (by positivity) (by linarith : 2 * r ≤ 1)).2
  have h2 := (volume_restrict_Icc_ball_bounds hx hr0 (by linarith)).1
  calc
    (volume.restrict (Icc (0 : ℝ) 1)) (ball x (2 * r))
        ≤ ENNReal.ofReal (2 * (2 * r)) := h1
    _ = ENNReal.ofReal 8 * ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ ENNReal.ofReal 8 * (volume.restrict (Icc (0 : ℝ) 1)) (ball x r) :=
          mul_le_mul_of_nonneg_left h2 zero_le

/-- The upper $\Phi$-dimension of Lebesgue measure restricted to $[0, 1]$ is $1$ for every
dimension function $\Phi$. -/
theorem upperPhiDimMeasure_volume_restrict_Icc {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    upperPhiDimMeasure Φ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) = 1 := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_volume_restrict_Icc
  refine le_antisymm ?_ ?_
  · suffices h1 : HasUpperPhiDimMeasure Φ 1 ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) by
      simpa only [ENNReal.coe_one] using upperPhiDimMeasure_le_of_hasUpperPhiDimMeasure h1
    refine ⟨1, zero_lt_one, 4, by norm_num, fun x hx r R hr hR hrR hRC ↦ ?_⟩
    rw [support_volume_restrict_Icc_zero_one] at hx
    have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right 1 1)
    have hr1 : (r : ℝ) ≤ 1 := (hrR.trans (nnreal_rpow_one_add_le_self hΦ hR hR1)).trans hR1.le
    have hup := (volume_restrict_Icc_ball_bounds hx (NNReal.coe_pos.mpr hR) hR1.le).2
    have hlo := (volume_restrict_Icc_ball_bounds hx (NNReal.coe_pos.mpr hr) hr1).1
    calc
      (volume.restrict (Icc (0 : ℝ) 1)) (ball x R)
          ≤ ENNReal.ofReal (2 * R) := hup
      _ = ENNReal.ofReal 4 * ((R : ℝ≥0∞) / r) ^ ((1 : ℝ≥0) : ℝ) * ENNReal.ofReal ((r : ℝ) / 2) := by
            rw [ennreal_mul_div_rpow_eq (by norm_num) hr 1, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [NNReal.coe_one, Real.rpow_one]
            field_simp [(NNReal.coe_pos.mpr hr).ne']
            ring
      _ ≤ ENNReal.ofReal 4 * ((R : ℝ≥0∞) / r) ^ ((1 : ℝ≥0) : ℝ) *
            (volume.restrict (Icc (0 : ℝ) 1)) (ball x r) :=
            mul_le_mul_of_nonneg_left hlo zero_le
  · calc
      (1 : ℝ≥0∞) = upperPhiDimSet Φ (Icc (0 : ℝ) 1) := (upperPhiDimSet_Icc_zero_one hΦ).symm
      _ = upperPhiDimSet Φ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).support := by
            rw [support_volume_restrict_Icc_zero_one]
      _ ≤ upperPhiDimMeasure Φ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
            upperPhiDimSet_support_le_upperPhiDimMeasure hΦ _

/-- The lower $\Phi$-dimension of Lebesgue measure restricted to $[0, 1]$ is $1$ for every
dimension function $\Phi$. -/
theorem lowerPhiDimMeasure_volume_restrict_Icc {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    lowerPhiDimMeasure Φ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) = 1 := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_volume_restrict_Icc
  refine le_antisymm ?_ ?_
  · calc
      lowerPhiDimMeasure Φ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
          ≤ lowerPhiDimSet Φ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).support :=
            lowerPhiDimMeasure_le_lowerPhiDimSet_support hΦ isSupportDoubling_volume_restrict_Icc
              Measure.measure_compl_support
      _ = lowerPhiDimSet Φ (Icc (0 : ℝ) 1) := by rw [support_volume_restrict_Icc_zero_one]
      _ = 1 := lowerPhiDimSet_Icc_zero_one hΦ
  · suffices h1 : HasLowerPhiDimMeasure Φ 1 ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) by
      simpa only [ENNReal.coe_one] using le_lowerPhiDimMeasure_of_hasLowerPhiDimMeasure h1
    refine ⟨?_, 1, zero_lt_one, 1 / 4, by norm_num, fun x hx r R hr hR hrR hRC ↦ ?_⟩
    · rw [support_volume_restrict_Icc_zero_one]
      exact ⟨0, left_mem_Icc.mpr zero_le_one⟩
    · rw [support_volume_restrict_Icc_zero_one] at hx
      have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right 1 1)
      have hr1 : (r : ℝ) ≤ 1 := (hrR.trans (nnreal_rpow_one_add_le_self hΦ hR hR1)).trans hR1.le
      have hlo := (volume_restrict_Icc_ball_bounds hx (NNReal.coe_pos.mpr hR) hR1.le).1
      have hup := (volume_restrict_Icc_ball_bounds hx (NNReal.coe_pos.mpr hr) hr1).2
      calc
        ENNReal.ofReal (1 / 4) * ((R : ℝ≥0∞) / r) ^ ((1 : ℝ≥0) : ℝ) *
              (volume.restrict (Icc (0 : ℝ) 1)) (ball x r)
            ≤ ENNReal.ofReal (1 / 4) * ((R : ℝ≥0∞) / r) ^ ((1 : ℝ≥0) : ℝ) *
                ENNReal.ofReal (2 * r) :=
              mul_le_mul_of_nonneg_left hup zero_le
        _ = ENNReal.ofReal ((R : ℝ) / 2) := by
              rw [ennreal_mul_div_rpow_eq (by norm_num) hr 1, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              simp only [NNReal.coe_one, Real.rpow_one]
              field_simp [(NNReal.coe_pos.mpr hr).ne']
              ring
        _ ≤ (volume.restrict (Icc (0 : ℝ) 1)) (ball x R) := hlo

end ConcreteWitnesses

end Metric

