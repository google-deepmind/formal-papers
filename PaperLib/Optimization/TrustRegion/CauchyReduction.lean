module

public import PaperLib.Optimization.TrustRegion.QuadraticModel

/-!
# Cauchy-Point Reduction for Indefinite Quadratic Trust-Region Models

Cauchy decrease condition, closed-form Cauchy point, ray-optimality characterization, general
(possibly non-symmetric and indefinite) operator-norm Cauchy-reduction upper bounds, and symmetric
contractive subspace-projection bounds on arbitrary real inner product spaces.

## Main declarations

- **Cauchy decrease predicate**: `Optimization.IsCauchyDecrease`,
  `Optimization.isCauchyDecrease_def`, `Optimization.isCauchyDecrease_iff`,
  `Optimization.IsCauchyDecrease.norm_le`, `Optimization.IsCauchyDecrease.nonneg`,
  `Optimization.IsCauchyDecrease.le_ray`, `Optimization.IsCauchyDecrease.nonpos`.
- **Cauchy point and evaluation API**: `Optimization.cauchyPoint`,
  `Optimization.cauchyPoint_def`, `Optimization.cauchyPoint_of_nonpos`,
  `Optimization.cauchyPoint_zero_radius`, `Optimization.cauchyPoint_zero_grad`,
  `Optimization.cauchyPoint_of_pos`, `Optimization.cauchyPoint_of_le`,
  `Optimization.cauchyPoint_of_lt`, `Optimization.exists_nonneg_cauchyPoint_eq`.
- **Ray optimality & Cauchy-reduction bounds**: `Optimization.norm_cauchyPoint_le`,
  `Optimization.norm_cauchyPoint_eq_of_lt`, `Optimization.quadraticModel_cauchyPoint_le_ray`,
  `Optimization.isCauchyDecrease_cauchyPoint`,
  `Optimization.isCauchyDecrease_iff_le_cauchyPoint`,
  `Optimization.quadraticModel_le_neg_norm_mul_add_half_opNorm_of_isCauchyDecrease`,
  `Optimization.quadraticModel_proj_le_of_isCauchyDecrease`.
- **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
  `Optimization.cauchyPoint_indefinite_negCurv_witness`,
  `Optimization.cauchyReduction_sharpness_witnesses`,
  `Optimization.cauchyReduction_nonsymmetric_and_proj_witness`.

## References

* Yuchen Fang, Sen Na, Michael W. Mahoney, Mladen Kolar, *Fully Stochastic Trust-Region
  Sequential Quadratic Programming for Equality-Constrained Optimization Problems*,
  arXiv:2211.15943 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

section CauchyDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma quadraticModel_zero_eq (g : E) (B : E →L[ℝ] E) (u : E) :
    quadraticModel 0 g B 0 u = ⟪g, u⟫_ℝ + (1 / 2 : ℝ) * ⟪u, B u⟫_ℝ := by
  rw [quadraticModel_def, sub_zero, zero_add]

private lemma quadraticModel_neg_smul (g : E) (B : E →L[ℝ] E) (t : ℝ) :
    quadraticModel 0 g B 0 ((-t) • g) =
      -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
  rw [quadraticModel_zero_eq, map_smul, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  ring

private lemma norm_neg_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (g : E) :
    ‖(-t) • g‖ = t * ‖g‖ := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg ht]

/-- Cauchy decrease condition for a step `u : E` in the trust-region ball of radius `Δ`:
`‖u‖ ≤ Δ` and `quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-t) • g)` for every
`t ≥ 0` with `‖(-t) • g‖ ≤ Δ`. -/
def IsCauchyDecrease (B : E →L[ℝ] E) (g : E) (Δ : ℝ) (u : E) : Prop :=
  ‖u‖ ≤ Δ ∧ ∀ t : ℝ, 0 ≤ t → ‖(-t) • g‖ ≤ Δ →
    quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-t) • g)

lemma isCauchyDecrease_def (B : E →L[ℝ] E) (g : E) (Δ : ℝ) (u : E) :
    IsCauchyDecrease B g Δ u =
      (‖u‖ ≤ Δ ∧ ∀ t : ℝ, 0 ≤ t → ‖(-t) • g‖ ≤ Δ →
        quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-t) • g)) := rfl

@[simp, grind =]
lemma isCauchyDecrease_iff (B : E →L[ℝ] E) (g : E) (Δ : ℝ) (u : E) :
    IsCauchyDecrease B g Δ u ↔
      ‖u‖ ≤ Δ ∧ ∀ t : ℝ, 0 ≤ t → ‖(-t) • g‖ ≤ Δ →
        quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-t) • g) := Iff.rfl

lemma IsCauchyDecrease.norm_le {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {u : E}
    (h : IsCauchyDecrease B g Δ u) : ‖u‖ ≤ Δ := h.1

lemma IsCauchyDecrease.nonneg {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {u : E}
    (h : IsCauchyDecrease B g Δ u) : 0 ≤ Δ := (norm_nonneg u).trans h.1

lemma IsCauchyDecrease.le_ray {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {u : E}
    (h : IsCauchyDecrease B g Δ u) {t : ℝ} (ht0 : 0 ≤ t) (htΔ : ‖(-t) • g‖ ≤ Δ) :
    quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-t) • g) := h.2 t ht0 htΔ

lemma IsCauchyDecrease.nonpos {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {u : E}
    (h : IsCauchyDecrease B g Δ u) : quadraticModel 0 g B 0 u ≤ 0 := by
  have h0 := h.2 0 le_rfl (by simpa using h.nonneg)
  simpa using h0

/-- The trust-region Cauchy point for operator `B : E →L[ℝ] E`, gradient `g : E`, and
radius `Δ : ℝ`. Minimizes `v ↦ quadraticModel 0 g B 0 v` over the feasible negative-gradient
ray `{(-t) • g | 0 ≤ t ∧ ‖(-t) • g‖ ≤ Δ}` when `0 < Δ` and `g ≠ 0`, and equals `0`
otherwise. -/
noncomputable def cauchyPoint (B : E →L[ℝ] E) (g : E) (Δ : ℝ) : E :=
  @ite E (0 < Δ ∧ g ≠ 0) (Classical.propDecidable _)
    (if ‖g‖ ^ 3 ≤ Δ * ⟪g, B g⟫_ℝ then -(‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) • g else -(Δ / ‖g‖) • g)
    0

lemma cauchyPoint_def (B : E →L[ℝ] E) (g : E) (Δ : ℝ) :
    cauchyPoint B g Δ =
      @ite E (0 < Δ ∧ g ≠ 0) (Classical.propDecidable _)
        (if ‖g‖ ^ 3 ≤ Δ * ⟪g, B g⟫_ℝ then -(‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) • g else -(Δ / ‖g‖) • g)
        0 := rfl

@[simp, grind =]
lemma cauchyPoint_of_nonpos {B : E →L[ℝ] E} {g : E} {Δ : ℝ} (hΔ : Δ ≤ 0) :
    cauchyPoint B g Δ = 0 := by
  rw [cauchyPoint_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hΔ.not_gt h.1)

lemma cauchyPoint_zero_radius (B : E →L[ℝ] E) (g : E) :
    cauchyPoint B g 0 = 0 :=
  cauchyPoint_of_nonpos le_rfl

@[simp, grind =]
lemma cauchyPoint_zero_grad (B : E →L[ℝ] E) (Δ : ℝ) :
    cauchyPoint B 0 Δ = 0 := by
  rw [cauchyPoint_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2 rfl)

lemma cauchyPoint_of_pos {B : E →L[ℝ] E} {g : E} {Δ : ℝ} (hΔ : 0 < Δ) (hg : g ≠ 0) :
    cauchyPoint B g Δ =
      if ‖g‖ ^ 3 ≤ Δ * ⟪g, B g⟫_ℝ then -(‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) • g else -(Δ / ‖g‖) • g := by
  rw [cauchyPoint_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hΔ, hg⟩)

lemma cauchyPoint_of_le {B : E →L[ℝ] E} {g : E} {Δ : ℝ} (hΔ : 0 < Δ) (hg : g ≠ 0)
    (hcurv : ‖g‖ ^ 3 ≤ Δ * ⟪g, B g⟫_ℝ) :
    cauchyPoint B g Δ = -(‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) • g := by
  rw [cauchyPoint_of_pos hΔ hg]
  simp only [hcurv, ↓reduceIte]

lemma cauchyPoint_of_lt {B : E →L[ℝ] E} {g : E} {Δ : ℝ} (hΔ : 0 < Δ) (hg : g ≠ 0)
    (hcurv : Δ * ⟪g, B g⟫_ℝ < ‖g‖ ^ 3) :
    cauchyPoint B g Δ = -(Δ / ‖g‖) • g := by
  rw [cauchyPoint_of_pos hΔ hg]
  simp only [hcurv.not_ge, ↓reduceIte]

/-- Whenever `0 ≤ Δ`, `cauchyPoint B g Δ` lies on the feasible negative-gradient ray
`{(-t) • g | 0 ≤ t ∧ ‖(-t) • g‖ ≤ Δ}`. -/
theorem exists_nonneg_cauchyPoint_eq (B : E →L[ℝ] E) (g : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖(-t) • g‖ ≤ Δ ∧ cauchyPoint B g Δ = (-t) • g := by
  by_cases h : 0 < Δ ∧ g ≠ 0
  · obtain ⟨hΔ_pos, hg⟩ := h
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    by_cases hcurv : ‖g‖ ^ 3 ≤ Δ * ⟪g, B g⟫_ℝ
    · have hprod_pos : 0 < Δ * ⟪g, B g⟫_ℝ := lt_of_lt_of_le (pow_pos hg_pos 3) hcurv
      have hκ_pos : 0 < ⟪g, B g⟫_ℝ := pos_of_mul_pos_right hprod_pos hΔ_pos.le
      refine ⟨‖g‖ ^ 2 / ⟪g, B g⟫_ℝ, by positivity, ?_,
        cauchyPoint_of_le hΔ_pos hg hcurv⟩
      rw [norm_neg_smul_of_nonneg (by positivity) g, div_mul_eq_mul_div,
        show ‖g‖ ^ 2 * ‖g‖ = ‖g‖ ^ 3 by ring]
      exact (div_le_iff₀ hκ_pos).mpr hcurv
    · refine ⟨Δ / ‖g‖, by positivity, ?_,
        cauchyPoint_of_lt hΔ_pos hg (lt_of_not_ge hcurv)⟩
      rw [norm_neg_smul_of_nonneg (by positivity) g, div_mul_cancel₀ Δ hg_pos.ne']
  · refine ⟨0, le_rfl, by simpa using hΔ, ?_⟩
    rw [cauchyPoint_def, ite_eq_right_of_eq_false _ _ (eq_false h), neg_zero, zero_smul]

/-- For `0 ≤ Δ`, the Cauchy point lies inside the closed trust-region ball of radius `Δ`. -/
theorem norm_cauchyPoint_le (B : E →L[ℝ] E) (g : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖cauchyPoint B g Δ‖ ≤ Δ := by
  obtain ⟨t, _, htΔ, hcp⟩ := exists_nonneg_cauchyPoint_eq B g hΔ
  rwa [hcp]

/-- When `0 < Δ`, `g ≠ 0`, and `Δ * ⟪g, B g⟫_ℝ < ‖g‖ ^ 3` (including all nonpositive-curvature
cases), `cauchyPoint B g Δ` attains the trust-region boundary `‖cauchyPoint B g Δ‖ = Δ`. -/
theorem norm_cauchyPoint_eq_of_lt {B : E →L[ℝ] E} {g : E} {Δ : ℝ}
    (hΔ : 0 < Δ) (hg : g ≠ 0) (hcurv : Δ * ⟪g, B g⟫_ℝ < ‖g‖ ^ 3) :
    ‖cauchyPoint B g Δ‖ = Δ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [cauchyPoint_of_lt hΔ hg hcurv, norm_neg_smul_of_nonneg (by positivity) g,
    div_mul_cancel₀ Δ hg_pos.ne']

/-- Ray optimality of `cauchyPoint`: for every `t ≥ 0` with `‖(-t) • g‖ ≤ Δ`, the quadratic
model value at `cauchyPoint B g Δ` is at most its value at `(-t) • g`. -/
theorem quadraticModel_cauchyPoint_le_ray (B : E →L[ℝ] E) (g : E) (Δ : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (htΔ : ‖(-t) • g‖ ≤ Δ) :
    quadraticModel 0 g B 0 (cauchyPoint B g Δ) ≤ quadraticModel 0 g B 0 ((-t) • g) := by
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans htΔ
  by_cases h : 0 < Δ ∧ g ≠ 0
  · obtain ⟨hΔ_pos, hg⟩ := h
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have ht_mul : t * ‖g‖ ≤ Δ := by rwa [norm_neg_smul_of_nonneg ht0 g] at htΔ
    set κ : ℝ := ⟪g, B g⟫_ℝ
    by_cases hcurv : ‖g‖ ^ 3 ≤ Δ * κ
    · have hprod_pos : 0 < Δ * κ := lt_of_lt_of_le (pow_pos hg_pos 3) hcurv
      have hκ_pos : 0 < κ := pos_of_mul_pos_right hprod_pos hΔ_pos.le
      have hκ_ne : κ ≠ 0 := hκ_pos.ne'
      rw [cauchyPoint_of_le hΔ_pos hg hcurv, quadraticModel_neg_smul, quadraticModel_neg_smul]
      have hdiff :
          -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * κ -
            (-(‖g‖ ^ 2 / κ) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * (‖g‖ ^ 2 / κ) ^ 2 * κ) =
          (1 / 2 : ℝ) * κ * (t - ‖g‖ ^ 2 / κ) ^ 2 := by
        field_simp [hκ_ne]
        ring
      have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * κ * (t - ‖g‖ ^ 2 / κ) ^ 2 := by positivity
      linarith
    · have hcurv_lt : Δ * κ < ‖g‖ ^ 3 := lt_of_not_ge hcurv
      rw [cauchyPoint_of_lt hΔ_pos hg hcurv_lt, quadraticModel_neg_smul, quadraticModel_neg_smul]
      set tc : ℝ := Δ / ‖g‖
      have htc_nonneg : 0 ≤ tc := div_nonneg hΔ hg_pos.le
      have hle_tc : t ≤ tc := (le_div_iff₀ hg_pos).mpr ht_mul
      have hdiff :
          -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * κ -
            (-tc * ‖g‖ ^ 2 + (1 / 2 : ℝ) * tc ^ 2 * κ) =
          (tc - t) * (‖g‖ ^ 2 - (1 / 2 : ℝ) * (tc + t) * κ) := by ring
      have hslope : (1 / 2 : ℝ) * (tc + t) * κ ≤ ‖g‖ ^ 2 := by
        by_cases hκ_nonpos : κ ≤ 0
        · have hneg : (1 / 2 : ℝ) * (tc + t) * κ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hκ_nonpos
          exact hneg.trans (sq_nonneg ‖g‖)
        · have hκ_pos : 0 < κ := lt_of_not_ge hκ_nonpos
          have hhalf : (1 / 2 : ℝ) * (tc + t) ≤ tc := by linarith
          have h1 : (1 / 2 : ℝ) * (tc + t) * κ ≤ tc * κ :=
            mul_le_mul_of_nonneg_right hhalf hκ_pos.le
          have h2 : tc * κ < ‖g‖ ^ 2 := by
            have hdiv : (Δ * κ) / ‖g‖ < ‖g‖ ^ 3 / ‖g‖ :=
              div_lt_div_of_pos_right hcurv_lt hg_pos
            have h_eq1 : tc * κ = (Δ * κ) / ‖g‖ := by
              dsimp only [tc]; ring
            have h_eq2 : ‖g‖ ^ 3 / ‖g‖ = ‖g‖ ^ 2 := by
              field_simp [hg_pos.ne']
            linarith
          exact h1.trans h2.le
      have hprod_nonneg : 0 ≤ (tc - t) * (‖g‖ ^ 2 - (1 / 2 : ℝ) * (tc + t) * κ) :=
        mul_nonneg (sub_nonneg.mpr hle_tc) (sub_nonneg.mpr hslope)
      linarith
  · have htg_zero : (-t) • g = 0 := by
      rcases not_and_or.mp h with hΔ_nonpos | hg_not_ne
      · have hΔ_zero : Δ = 0 := le_antisymm (le_of_not_gt hΔ_nonpos) hΔ
        rw [hΔ_zero, norm_le_zero_iff] at htΔ
        exact htΔ
      · rw [not_ne_iff.mp hg_not_ne, smul_zero]
    rw [cauchyPoint_def, ite_eq_right_of_eq_false _ _ (eq_false h), htg_zero]

/-- For `0 ≤ Δ`, `cauchyPoint B g Δ` satisfies the Cauchy decrease condition. -/
theorem isCauchyDecrease_cauchyPoint (B : E →L[ℝ] E) (g : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsCauchyDecrease B g Δ (cauchyPoint B g Δ) :=
  ⟨norm_cauchyPoint_le B g hΔ, fun _ ht0 htΔ ↦ quadraticModel_cauchyPoint_le_ray B g Δ ht0 htΔ⟩

/-- For `0 ≤ Δ`, a step `u : E` satisfies `IsCauchyDecrease B g Δ u` if and only if `‖u‖ ≤ Δ`
and `u` achieves a quadratic model value at least as low as `cauchyPoint B g Δ`. -/
theorem isCauchyDecrease_iff_le_cauchyPoint (B : E →L[ℝ] E) (g : E) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (u : E) :
    IsCauchyDecrease B g Δ u ↔
      ‖u‖ ≤ Δ ∧ quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 (cauchyPoint B g Δ) := by
  constructor
  · intro hu
    obtain ⟨t, ht0, htΔ, hcp⟩ := exists_nonneg_cauchyPoint_eq B g hΔ
    exact ⟨hu.1, hcp ▸ hu.2 t ht0 htΔ⟩
  · rintro ⟨huΔ, hu_le⟩
    exact ⟨huΔ, fun _ ht0 htΔ ↦
      hu_le.trans (quadraticModel_cauchyPoint_le_ray B g Δ ht0 htΔ)⟩

/-- **Cauchy-point reduction bound**: for any bounded linear operator `B : E →L[ℝ] E` (not
assumed symmetric or positive definite), gradient `g : E`, radius `0 ≤ Δ`, and step `u : E`
satisfying `IsCauchyDecrease B g Δ u`,
`quadraticModel 0 g B 0 u ≤ -‖g‖ * Δ + (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2`. -/
theorem quadraticModel_le_neg_norm_mul_add_half_opNorm_of_isCauchyDecrease
    {B : E →L[ℝ] E} {g : E} {Δ : ℝ} (hΔ : 0 ≤ Δ) {u : E}
    (hu : IsCauchyDecrease B g Δ u) :
    quadraticModel 0 g B 0 u ≤ -‖g‖ * Δ + (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2 := by
  by_cases hg : g = 0
  · have h0 : quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-0 : ℝ) • g) :=
      hu.2 0 le_rfl (by simp [hΔ])
    rw [neg_zero, zero_smul, quadraticModel_self] at h0
    have hrhs : 0 ≤ -‖g‖ * Δ + (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2 := by
      rw [hg, norm_zero, neg_zero, zero_mul, zero_add]
      positivity
    exact h0.trans hrhs
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hg_ne : ‖g‖ ≠ 0 := hg_pos.ne'
    have ht0 : 0 ≤ Δ / ‖g‖ := div_nonneg hΔ hg_pos.le
    have htΔ : ‖(-(Δ / ‖g‖)) • g‖ ≤ Δ := by
      rw [norm_neg_smul_of_nonneg ht0 g, div_mul_cancel₀ Δ hg_ne]
    have hray :
        quadraticModel 0 g B 0 u ≤
          -(Δ / ‖g‖) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * ⟪g, B g⟫_ℝ :=
      (hu.2 (Δ / ‖g‖) ht0 htΔ).trans_eq (quadraticModel_neg_smul g B (Δ / ‖g‖))
    have hcurv : ⟪g, B g⟫_ℝ ≤ ‖B‖ * ‖g‖ ^ 2 := by
      calc ⟪g, B g⟫_ℝ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
        _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
        _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := mul_le_mul_of_nonneg_left (B.le_opNorm g) hg_pos.le
        _ = ‖B‖ * ‖g‖ ^ 2 := by ring
    have hquad :
        (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * ⟪g, B g⟫_ℝ ≤ (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2 := by
      have h1 :
          (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * ⟪g, B g⟫_ℝ ≤
            (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * (‖B‖ * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcurv (by positivity)
      have h2 :
          (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * (‖B‖ * ‖g‖ ^ 2) = (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2 := by
        field_simp [hg_ne]
      exact h1.trans_eq h2
    have hlin : -(Δ / ‖g‖) * ‖g‖ ^ 2 = -‖g‖ * Δ := by
      field_simp [hg_ne]
    linarith

/-- **Projected subspace Cauchy-point reduction bound**: if `P : E →L[ℝ] E` is symmetric and
contractive (`‖P‖ ≤ 1`), then any step `u : E` satisfying `IsCauchyDecrease` for the projected
operator `P.comp (B.comp P)` and projected gradient `P g` on radius `Δ` obeys
`(1 / 2 : ℝ) * ⟪u, P (B (P u))⟫_ℝ + ⟪g, P u⟫_ℝ ≤ -‖P g‖ * Δ + (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2`. -/
theorem quadraticModel_proj_le_of_isCauchyDecrease
    {P B : E →L[ℝ] E} (hP_sym : (P : E →ₗ[ℝ] E).IsSymmetric) (hP_norm : ‖P‖ ≤ 1)
    (g : E) {Δ : ℝ} {u : E} (hu : IsCauchyDecrease (P.comp (B.comp P)) (P g) Δ u) :
    (1 / 2 : ℝ) * ⟪u, P (B (P u))⟫_ℝ + ⟪g, P u⟫_ℝ ≤
      -‖P g‖ * Δ + (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2 := by
  have hbase := quadraticModel_le_neg_norm_mul_add_half_opNorm_of_isCauchyDecrease hu.nonneg hu
  have hPg : ⟪P g, u⟫_ℝ = ⟪g, P u⟫_ℝ := hP_sym g u
  rw [quadraticModel_zero_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hPg] at hbase
  have hop : ‖P.comp (B.comp P)‖ ≤ ‖B‖ := by
    calc ‖P.comp (B.comp P)‖ ≤ ‖P‖ * ‖B.comp P‖ :=
          ContinuousLinearMap.opNorm_comp_le P (B.comp P)
      _ ≤ ‖P‖ * (‖B‖ * ‖P‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le B P) (norm_nonneg P)
      _ ≤ 1 * (‖B‖ * 1) :=
          mul_le_mul hP_norm (mul_le_mul_of_nonneg_left hP_norm (norm_nonneg B))
            (by positivity) zero_le_one
      _ = ‖B‖ := by ring
  have hquad :
      (1 / 2 : ℝ) * ‖P.comp (B.comp P)‖ * Δ ^ 2 ≤ (1 / 2 : ℝ) * ‖B‖ * Δ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (by norm_num)) (sq_nonneg Δ)
  linarith

end CauchyDecrease

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def mkVec2 (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma mkVec2_inner (a b c d : ℝ) :
    ⟪mkVec2 a b, mkVec2 c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change c * a + d * b = a * c + b * d
  ring

private lemma mkVec2_norm_sq (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mkVec2_inner]
  ring

private lemma mkVec2_norm_eq {a b c : ℝ} (hc : 0 ≤ c) (hsq : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖mkVec2 a b‖ = c := by
  have h1 : ‖mkVec2 a b‖ ^ 2 = c ^ 2 := by rw [mkVec2_norm_sq, hsq]
  nlinarith [norm_nonneg (mkVec2 a b)]

private noncomputable def diagCLM2 (d₀ d₁ : ℝ) : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkVec2 (d₀ * v 0) (d₁ * v 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring)
      map_smul' := fun t v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring) }

private lemma diagCLM2_apply (d₀ d₁ a b : ℝ) :
    diagCLM2 d₀ d₁ (mkVec2 a b) = mkVec2 (d₀ * a) (d₁ * b) := by
  ext i; fin_cases i <;> simp [diagCLM2, mkVec2]

private lemma diagCLM2_isSymmetric (d₀ d₁ : ℝ) :
    (diagCLM2 d₀ d₁ : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  change v 0 * (d₀ * u 0) + v 1 * (d₁ * u 1) = (d₀ * v 0) * u 0 + (d₁ * v 1) * u 1
  ring

private lemma diagCLM2_opNorm_le {d₀ d₁ C : ℝ} (hC : 0 ≤ C)
    (h0 : d₀ ^ 2 ≤ C ^ 2) (h1 : d₁ ^ 2 ≤ C ^ 2) : ‖diagCLM2 d₀ d₁‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound (diagCLM2 d₀ d₁) hC fun v ↦ ?_
  have hsq : ‖diagCLM2 d₀ d₁ v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq (diagCLM2 d₀ d₁ v),
      ← real_inner_self_eq_norm_sq v,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    change (d₀ * v 0) * (d₀ * v 0) + (d₁ * v 1) * (d₁ * v 1) ≤ C ^ 2 * (v 0 * v 0 + v 1 * v 1)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (diagCLM2 d₀ d₁ v), norm_nonneg v, mul_nonneg hC (norm_nonneg v)]

private lemma diagCLM2_indef_opNorm : ‖diagCLM2 1 (-2)‖ = 2 := by
  refine le_antisymm (diagCLM2_opNorm_le (by norm_num) (by norm_num) (by norm_num)) ?_
  have he1_norm : ‖mkVec2 0 1‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hle := (diagCLM2 1 (-2)).le_opNorm (mkVec2 0 1)
  rw [he1_norm, mul_one, diagCLM2_apply] at hle
  have hnorm : ‖mkVec2 (1 * 0) (-2 * 1)‖ = 2 := mkVec2_norm_eq (by norm_num) (by norm_num)
  linarith

/-- **Indefinite negative-curvature witness on `EuclideanSpace ℝ (Fin 2)`**:
for `B = diag(1, -2)` (having both positive eigenvalue `1` along `e₀` and negative eigenvalue
`-2` along `e₁`, with `‖B‖ = 2`), gradient `g = (3, 4)` (`‖g‖ = 5`, negative directional
curvature `⟪g, B g⟫ = -23 < 0`), and radius `Δ = 1`, `cauchyPoint B g 1 = -(1 / 5) • g` attains
the trust-region boundary (`‖u‖ = 1`), satisfies `IsCauchyDecrease B g 1 u`, achieves quadratic
model value `-273 / 50`, and strictly satisfies the Cauchy-reduction bound
`-273 / 50 ≤ -4 = -‖g‖ * 1 + (1 / 2) * ‖B‖ * 1 ^ 2`. -/
theorem cauchyPoint_indefinite_negCurv_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2)),
      (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      0 < ⟪EuclideanSpace.single 0 (1 : ℝ), B (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ ∧
      ⟪EuclideanSpace.single 1 (1 : ℝ), B (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ < 0 ∧
      ‖B‖ = 2 ∧
      ⟪g, B g⟫_ℝ < 0 ∧
      let u := cauchyPoint B g 1
      u = -(1 / 5 : ℝ) • g ∧
      ‖u‖ = 1 ∧
      IsCauchyDecrease B g 1 u ∧
      quadraticModel 0 g B 0 u = -(273 / 50 : ℝ) ∧
      quadraticModel 0 g B 0 u ≤ -‖g‖ * 1 + (1 / 2 : ℝ) * ‖B‖ * 1 ^ 2 := by
  let B : Vec2 →L[ℝ] Vec2 := diagCLM2 1 (-2)
  let g : Vec2 := mkVec2 3 4
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = mkVec2 1 0 := by
    ext i; fin_cases i <;> simp [mkVec2]
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = mkVec2 0 1 := by
    ext i; fin_cases i <;> simp [mkVec2]
  have hB_e0 : ⟪mkVec2 1 0, B (mkVec2 1 0)⟫_ℝ = 1 := by
    rw [diagCLM2_apply, mkVec2_inner]; norm_num
  have hB_e1 : ⟪mkVec2 0 1, B (mkVec2 0 1)⟫_ℝ = -2 := by
    rw [diagCLM2_apply, mkVec2_inner]; norm_num
  have hg_norm : ‖g‖ = 5 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hg_ne : g ≠ 0 := norm_pos_iff.mp (by rw [hg_norm]; norm_num)
  have hcurv : ⟪g, B g⟫_ℝ = -23 := by
    rw [diagCLM2_apply, mkVec2_inner]; norm_num
  have hlt : (1 : ℝ) * ⟪g, B g⟫_ℝ < ‖g‖ ^ 3 := by
    rw [hcurv, hg_norm]; norm_num
  have hcp : cauchyPoint B g 1 = -(1 / 5 : ℝ) • g := by
    rw [cauchyPoint_of_lt zero_lt_one hg_ne hlt, hg_norm]
  have hnorm_cp : ‖cauchyPoint B g 1‖ = 1 := by
    rw [norm_cauchyPoint_eq_of_lt zero_lt_one hg_ne hlt]
  have hcd : IsCauchyDecrease B g 1 (cauchyPoint B g 1) :=
    isCauchyDecrease_cauchyPoint B g zero_le_one
  have hq : quadraticModel 0 g B 0 (cauchyPoint B g 1) = -(273 / 50 : ℝ) := by
    rw [hcp, quadraticModel_neg_smul, hg_norm, hcurv]
    norm_num
  refine ⟨B, g, diagCLM2_isSymmetric 1 (-2), by rw [he0, hB_e0]; norm_num,
    by rw [he1, hB_e1]; norm_num, diagCLM2_indef_opNorm, by rw [hcurv]; norm_num,
    hcp, hnorm_cp, hcd, hq,
    quadraticModel_le_neg_norm_mul_add_half_opNorm_of_isCauchyDecrease zero_le_one hcd⟩

/-- **Sharpness and equality witnesses on `EuclideanSpace ℝ (Fin 2)`**:
1. *Out-of-ball violation*: for `B = diag(1, -2)`, `g = (1, 0)`, and `Δ = 1`, the step
   `u₁ = (3, 0)` exceeds the ball (`‖u₁‖ = 3 > 1`, so `¬ IsCauchyDecrease B g 1 u₁`) and
   violates the Cauchy-reduction inequality (`15 / 2 > 0`).
2. *In-ball non-Cauchy-decrease violation*: for the same `B`, `g`, `Δ`, the ascent step
   `u₂ = (1, 0)` lies inside the ball (`‖u₂‖ = 1 ≤ 1`) yet fails `IsCauchyDecrease B g 1 u₂`
   and violates the Cauchy-reduction inequality (`3 / 2 > 0`).
3. *Exact equality attainment*: for `B₀ = id`, `g = (1, 0)`, and `Δ = 1`, `u₀ = cauchyPoint B₀ g 1`
   satisfies `IsCauchyDecrease B₀ g 1 u₀` and attains equality
   `quadraticModel 0 g B₀ 0 u₀ = -‖g‖ * 1 + (1 / 2) * ‖B₀‖ * 1 ^ 2 = -1 / 2`. -/
theorem cauchyReduction_sharpness_witnesses :
    ∃ (B B₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g u₁ u₂ : EuclideanSpace ℝ (Fin 2)),
      ‖u₁‖ > 1 ∧
      ¬ IsCauchyDecrease B g 1 u₁ ∧
      quadraticModel 0 g B 0 u₁ > -‖g‖ * 1 + (1 / 2 : ℝ) * ‖B‖ * 1 ^ 2 ∧
      ‖u₂‖ ≤ 1 ∧
      ¬ IsCauchyDecrease B g 1 u₂ ∧
      quadraticModel 0 g B 0 u₂ > -‖g‖ * 1 + (1 / 2 : ℝ) * ‖B‖ * 1 ^ 2 ∧
      IsCauchyDecrease B₀ g 1 (cauchyPoint B₀ g 1) ∧
      quadraticModel 0 g B₀ 0 (cauchyPoint B₀ g 1) =
        -‖g‖ * 1 + (1 / 2 : ℝ) * ‖B₀‖ * 1 ^ 2 := by
  let B : Vec2 →L[ℝ] Vec2 := diagCLM2 1 (-2)
  let B₀ : Vec2 →L[ℝ] Vec2 := ContinuousLinearMap.id ℝ Vec2
  let g : Vec2 := mkVec2 1 0
  let u₁ : Vec2 := mkVec2 3 0
  let u₂ : Vec2 := mkVec2 1 0
  have hg_norm : ‖g‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hg_ne : g ≠ 0 := norm_pos_iff.mp (by rw [hg_norm]; norm_num)
  have hu₁_norm : ‖u₁‖ = 3 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hu₂_norm : ‖u₂‖ = 1 := hg_norm
  have hrhs_B : -‖g‖ * 1 + (1 / 2 : ℝ) * ‖B‖ * 1 ^ 2 = 0 := by
    rw [hg_norm, diagCLM2_indef_opNorm]; norm_num
  have hq_u₁ : quadraticModel 0 g B 0 u₁ = 15 / 2 := by
    rw [quadraticModel_zero_eq, diagCLM2_apply, mkVec2_inner, mkVec2_inner]
    norm_num
  have hq_u₂ : quadraticModel 0 g B 0 u₂ = 3 / 2 := by
    rw [quadraticModel_zero_eq, diagCLM2_apply, mkVec2_inner, mkVec2_inner]
    norm_num
  have hq_ng : quadraticModel 0 g B 0 ((-1 : ℝ) • g) = -(1 / 2 : ℝ) := by
    rw [quadraticModel_neg_smul, hg_norm, diagCLM2_apply, mkVec2_inner]
    norm_num
  have hnot_cd₁ : ¬ IsCauchyDecrease B g 1 u₁ := fun h ↦ by linarith [h.1, hu₁_norm]
  have hnot_cd₂ : ¬ IsCauchyDecrease B g 1 u₂ := fun h ↦ by
    have hle := h.2 1 zero_le_one (by rw [norm_neg_smul_of_nonneg zero_le_one g, hg_norm, mul_one])
    linarith [hq_u₂, hq_ng]
  have hB₀_norm : ‖B₀‖ = 1 := by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound B₀ zero_le_one fun v ↦ by simp [B₀]) ?_
    have hle := B₀.le_opNorm g
    have hBg : B₀ g = g := rfl
    rw [hBg, hg_norm, mul_one] at hle
    exact hle
  have hB₀_curv : ‖g‖ ^ 3 ≤ 1 * ⟪g, B₀ g⟫_ℝ := by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hg_norm]; norm_num
  have hcp₀ : cauchyPoint B₀ g 1 = -(1 : ℝ) • g := by
    rw [cauchyPoint_of_le zero_lt_one hg_ne hB₀_curv, hg_norm, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, hg_norm]
    norm_num
  have hcd₀ : IsCauchyDecrease B₀ g 1 (cauchyPoint B₀ g 1) :=
    isCauchyDecrease_cauchyPoint B₀ g zero_le_one
  have heq₀ :
      quadraticModel 0 g B₀ 0 (cauchyPoint B₀ g 1) =
        -‖g‖ * 1 + (1 / 2 : ℝ) * ‖B₀‖ * 1 ^ 2 := by
    rw [hcp₀, quadraticModel_neg_smul, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, hg_norm, hB₀_norm]
    norm_num
  refine ⟨B, B₀, g, u₁, u₂, by linarith, hnot_cd₁, by linarith, by linarith, hnot_cd₂,
    by linarith, hcd₀, heq₀⟩

/-- **Non-symmetric operator and projected subspace witness on `EuclideanSpace ℝ (Fin 2)`**:
1. *Non-symmetric interior Cauchy point*: for the non-symmetric operator
   `B_ns (v₀, v₁) = (2 v₀ - v₁, v₀ + 2 v₁)`, gradient `g = (1, 0)`, and radius `Δ = 1`,
   `cauchyPoint B_ns g 1 = -(1 / 2) • g` has norm `1 / 2 < 1`, satisfies `IsCauchyDecrease`,
   and obeys `quadraticModel 0 g B_ns 0 u = -1 / 4 ≤ -‖g‖ * 1 + (1 / 2) * ‖B_ns‖ * 1 ^ 2`.
2. *Projected subspace reduction*: for the coordinate projection `P = diag(1, 0)` (symmetric
   with `‖P‖ ≤ 1`), indefinite operator `B = diag(1, -2)`, gradient `g = (3, 4)`, and `Δ = 1`,
   `u = cauchyPoint (P ∘ B ∘ P) (P g) 1` satisfies
   `(1 / 2) * ⟪u, P (B (P u))⟫ + ⟪g, P u⟫ ≤ -‖P g‖ * 1 + (1 / 2) * ‖B‖ * 1 ^ 2`. -/
theorem cauchyReduction_nonsymmetric_and_proj_witness :
    ∃ (B_ns P B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g₁ g₂ : EuclideanSpace ℝ (Fin 2)),
      ¬ (B_ns : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ‖cauchyPoint B_ns g₁ 1‖ = 1 / 2 ∧
      IsCauchyDecrease B_ns g₁ 1 (cauchyPoint B_ns g₁ 1) ∧
      quadraticModel 0 g₁ B_ns 0 (cauchyPoint B_ns g₁ 1) = -(1 / 4 : ℝ) ∧
      quadraticModel 0 g₁ B_ns 0 (cauchyPoint B_ns g₁ 1) ≤
        -‖g₁‖ * 1 + (1 / 2 : ℝ) * ‖B_ns‖ * 1 ^ 2 ∧
      (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ‖P‖ ≤ 1 ∧
      let u := cauchyPoint (P.comp (B.comp P)) (P g₂) 1
      IsCauchyDecrease (P.comp (B.comp P)) (P g₂) 1 u ∧
      (1 / 2 : ℝ) * ⟪u, P (B (P u))⟫_ℝ + ⟪g₂, P u⟫_ℝ ≤
        -‖P g₂‖ * 1 + (1 / 2 : ℝ) * ‖B‖ * 1 ^ 2 := by
  let B_ns : Vec2 →L[ℝ] Vec2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ mkVec2 (2 * v 0 - v 1) (v 0 + 2 * v 1)
        map_add' := fun u v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring)
        map_smul' := fun t v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring) }
  have hB_ns_apply : ∀ a b, B_ns (mkVec2 a b) = mkVec2 (2 * a - b) (a + 2 * b) := fun a b ↦ by
    ext i; fin_cases i <;> simp [B_ns, mkVec2]
  have hB_ns_not_sym : ¬ (B_ns : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := fun hsym ↦ by
    have h := hsym (mkVec2 1 0) (mkVec2 0 1)
    change ⟪B_ns (mkVec2 1 0), mkVec2 0 1⟫_ℝ = ⟪mkVec2 1 0, B_ns (mkVec2 0 1)⟫_ℝ at h
    rw [hB_ns_apply, hB_ns_apply, mkVec2_inner, mkVec2_inner] at h
    norm_num at h
  let g₁ : Vec2 := mkVec2 1 0
  have hg₁_norm : ‖g₁‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hg₁_ne : g₁ ≠ 0 := norm_pos_iff.mp (by rw [hg₁_norm]; norm_num)
  have hcurv₁ : ⟪g₁, B_ns g₁⟫_ℝ = 2 := by
    rw [hB_ns_apply, mkVec2_inner]; norm_num
  have hcp₁ : cauchyPoint B_ns g₁ 1 = -(1 / 2 : ℝ) • g₁ := by
    rw [cauchyPoint_of_le zero_lt_one hg₁_ne (by rw [hg₁_norm, hcurv₁]; norm_num),
      hg₁_norm, hcurv₁]
    norm_num
  have hnorm_cp₁ : ‖cauchyPoint B_ns g₁ 1‖ = 1 / 2 := by
    rw [hcp₁, norm_neg_smul_of_nonneg (by norm_num) g₁, hg₁_norm, mul_one]
  have hcd₁ : IsCauchyDecrease B_ns g₁ 1 (cauchyPoint B_ns g₁ 1) :=
    isCauchyDecrease_cauchyPoint B_ns g₁ zero_le_one
  have hq₁ : quadraticModel 0 g₁ B_ns 0 (cauchyPoint B_ns g₁ 1) = -(1 / 4 : ℝ) := by
    rw [hcp₁, quadraticModel_neg_smul, hg₁_norm, hcurv₁]
    norm_num
  let P : Vec2 →L[ℝ] Vec2 := diagCLM2 1 0
  let B : Vec2 →L[ℝ] Vec2 := diagCLM2 1 (-2)
  let g₂ : Vec2 := mkVec2 3 4
  have hP_norm : ‖P‖ ≤ 1 := diagCLM2_opNorm_le zero_le_one (by norm_num) (by norm_num)
  have hcd₂ : IsCauchyDecrease (P.comp (B.comp P)) (P g₂) 1
      (cauchyPoint (P.comp (B.comp P)) (P g₂) 1) :=
    isCauchyDecrease_cauchyPoint (P.comp (B.comp P)) (P g₂) zero_le_one
  exact ⟨B_ns, P, B, g₁, g₂, hB_ns_not_sym, hnorm_cp₁, hcd₁, hq₁,
    quadraticModel_le_neg_norm_mul_add_half_opNorm_of_isCauchyDecrease zero_le_one hcd₁,
    diagCLM2_isSymmetric 1 0, hP_norm, hcd₂,
    quadraticModel_proj_le_of_isCauchyDecrease (diagCLM2_isSymmetric 1 0) hP_norm g₂ hcd₂⟩

end Witnesses

end Optimization
